module

public import BandGap

@[expose] public section

/-!
# Unshifted class traces

All readings come from one list of eigenstates. The cold reference time
alone normalizes the spectral coordinates. The half time is needed for
the prefactor and the discarded probability estimate.
-/

noncomputable section
namespace TraceOverlap.Band

open Real Detector

structure Raw where
  f : Five
  w : Window
  G : Type
  [finite : Fintype G]
  [decide : DecidableEq G]
  label : f.I → G
  Z : G → ℕ → ℝ
  bill (g : G) (k : ℕ) :
    HasSum (fun i => if label i = g then heat (f.E i) (f.t+k*w.η) else 0) (Z g k)
  tilt : w.η * (log (f.R f.P) / f.P) ≤ 1

attribute [instance] Raw.finite Raw.decide

namespace Raw
variable (r : Raw)

def normalized (g : r.G) (k : ℕ) :=
  heat r.f.shift (r.f.t+k*r.w.η) * r.Z g k

theorem shifted (g : r.G) (k : ℕ) :
    HasSum (fun i => if r.label i = g then
      heat (r.f.E i+r.f.shift) (r.f.t+k*r.w.η) else 0) (r.normalized g k) := by
  refine ((r.bill g k).mul_left (heat r.f.shift (r.f.t+k*r.w.η))).congr_fun fun i => ?_
  by_cases h : r.label i = g
  · simp only [h,ite_true,heat]
    rw [← exp_add]
    congr 1
    ring
  · simp [h]

def toExperiment : Experiment where
  d := r.f.toData
  w := r.w
  G := r.G
  label := r.label
  R := r.normalized
  bill := r.shifted
  tilt := r.tilt

lemma log_cold :
    log (r.f.R r.f.P) / r.f.P = -r.f.shift + log (r.f.Z r.f.P) / r.f.P := by
  rw [Five.R,heat,log_mul (exp_pos _).ne' r.f.pos.ne',log_exp,add_div]
  have hp := r.f.period
  field_simp

theorem coordinate (i : r.f.I) :
    r.toExperiment.X i = exp (-r.w.η*(r.f.E i+log (r.f.Z r.f.P)/r.f.P)) := by
  change exp (-r.w.η*(r.f.E i+r.f.shift)-r.w.η*(log (r.f.R r.f.P)/r.f.P)) = _
  rw [r.log_cold]
  congr 1
  ring

def single (g : r.G) (k : ℕ) :=
  exp (-r.f.t*r.f.shift-k*r.w.η*(log (r.f.Z r.f.P)/r.f.P)) * r.Z g k

theorem measurement (g : r.G) (k : ℕ) :
    r.toExperiment.single g k = r.single g k := by
  change exp (-(k:ℝ)*(r.w.η*(log (r.f.R r.f.P)/r.f.P))) * r.normalized g k = _
  rw [normalized,heat,← mul_assoc,← exp_add,r.log_cold,single]
  congr 2
  ring

def table (a b : ℕ) := ∑ g : r.G, r.single g a * r.single g b

theorem table_eq : r.table = r.toExperiment.table := by
  funext a b
  exact Finset.sum_congr rfl fun g _ => by rw [r.measurement,r.measurement]

theorem finite_read (p : Recipe) {D : ℕ} (hd : p.degree ≤ D)
    (T : Recipe.Table) (hT : ∀ a b, a+b ≤ D → T a b = r.table a b) :
    p.read T 0 0 = r.toExperiment.value p := by
  apply r.toExperiment.finite_table _ hd
  rw [← r.table_eq]
  exact hT

end Raw
end TraceOverlap.Band

#print axioms TraceOverlap.Band.Raw.toExperiment
#print axioms TraceOverlap.Band.Raw.coordinate
#print axioms TraceOverlap.Band.Raw.measurement
#print axioms TraceOverlap.Band.Raw.finite_read
