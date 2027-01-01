module

public import EnergyGate

@[expose] public section

/-!
# Class-resolved real-time-length sums for a thermal band

Use a class partition of a countable transfer spectrum. Only pairs with
matching labels contribute. Degenerate states remain separate indices.
-/

noncomputable section
namespace TraceOverlap.Band
open Finset Real Detector

/-- Traces in each class at the times t + k η on the same energy scale. -/
structure Experiment where
  d : Detector.Data
  w : Window
  G : Type
  [finite : Fintype G]
  [decide : DecidableEq G]
  label : d.I → G
  R : G → ℕ → ℝ
  bill (g : G) (k : ℕ) :
    HasSum (fun i => if label i = g then heat (d.F i) (d.t+k*w.η) else 0) (R g k)
  tilt : w.η * (log d.R / d.P) ≤ 1

attribute [instance] Experiment.finite Experiment.decide

namespace Experiment
variable (e : Experiment)

def β := e.w.η * (log e.d.R / e.d.P)
def X (i : e.d.I) := e.w.x e.β (e.d.F i)
def z (i : e.d.I) := heat (e.d.F i) e.d.t

lemma init (i : e.d.I) : 0 < e.X i := e.w.x_pos ..
lemma pos (i : e.d.I) : 0 < e.z i := exp_pos _

theorem unit (i : e.d.I) : e.X i ≤ 1 := by
  have h₁ := e.d.cold.summable.le_tsum i (fun _ _ => (exp_pos _).le)
  rw [e.d.cold.tsum_eq] at h₁
  have h₂ := log_le_log (exp_pos _) h₁
  rw [log_exp] at h₂
  have h₃ : -e.d.F i ≤ log e.d.R / e.d.P := by
    rw [le_div_iff₀ e.d.period]
    linarith only [h₂]
  refine exp_le_one_iff.mpr ?_
  unfold β
  linarith only [mul_le_mul_of_nonneg_left h₃ e.w.time.le]

def single (g : e.G) (k : ℕ) := exp (-(k:ℝ)*e.β) * e.R g k

theorem single_sum (g : e.G) (k : ℕ) :
    HasSum (fun i => if e.label i = g then e.z i * e.X i^k else 0)
      (e.single g k) := by
  refine ((e.bill g k).mul_left (exp (-(k:ℝ)*e.β))).congr_fun fun i => ?_
  by_cases h : e.label i = g
  · simp only [h,ite_true,z,heat,X,Window.x]
    rw [← exp_nat_mul,← exp_add,← exp_add]
    congr 1
    ring
  · simp [h]

def table (a b : ℕ) := ∑ g : e.G, e.single g a * e.single g b

abbrev Pair := e.d.I × e.d.I

def weight (p : e.Pair) := e.z p.1 * e.z p.2
def kept (p : e.Pair) := if e.label p.1 = e.label p.2 then e.weight p else 0
def leftX (p : e.Pair) := e.X p.1
def rightX (p : e.Pair) := e.X p.2

lemma weight_nn (p : e.Pair) : 0 ≤ e.weight p :=
  mul_nonneg (e.pos p.1).le (e.pos p.2).le

lemma kept_nn (p : e.Pair) : 0 ≤ e.kept p :=
  ite_nonneg (e.weight_nn _) le_rfl

lemma kept_le (p : e.Pair) : e.kept p ≤ e.weight p := by
  unfold kept
  split
  · exact le_rfl
  · exact e.weight_nn _

theorem all_sum : HasSum e.weight (e.d.L^2) := by
  rw [sq]
  exact Detector.product e.d.low e.d.low (fun i => (e.pos i).le) (fun i => (e.pos i).le)

theorem moments : Recipe.Moments e.leftX e.rightX e.kept e.table := by
  intro a b
  let term : e.G → ℕ → e.d.I → ℝ := fun g k i =>
      if e.label i = g then e.z i * e.X i^k else 0
  have hp (g : e.G) (k : ℕ) (i : e.d.I) : 0 ≤ term g k i :=
    ite_nonneg (mul_nonneg (e.pos _).le (pow_nonneg (e.init _).le _)) le_rfl
  have hh : HasSum (fun p : e.Pair => ∑ g : e.G, term g a p.1 * term g b p.2)
      (e.table a b) :=
    hasSum_sum (f := fun g (p : e.Pair) => term g a p.1 * term g b p.2)
      (fun g _ => Detector.product (e.single_sum g a) (e.single_sum g b) (hp g a) (hp g b))
  refine hh.congr_fun fun p => ?_
  rw [sum_eq_single (e.label p.1)]
  · by_cases h : e.label p.1 = e.label p.2
    · simp only [leftX,rightX,term,kept,weight,h,ite_true]
      ring
    · simp [term,kept,h,Ne.symm h]
  · intro g _ h
    simp [term,Ne.symm h]
  · simp

def value (p : Recipe) := p.read e.table 0 0
def pairValue (p : Recipe) (ij : e.Pair) :=
  e.kept ij * p.value (e.leftX ij) (e.rightX ij)

theorem evaluate (p : Recipe) : HasSum (e.pairValue p) (e.value p) :=
  p.total _ _ _ _ e.moments

/-- Even if all the other entries are set to zero, the reading is unchanged. -/
theorem finite_table (p : Recipe) {k : ℕ} (hk : p.degree ≤ k)
    (T : Recipe.Table) (h : ∀ a b, a+b ≤ k → T a b = e.table a b) :
    p.read T 0 0 = e.value p := by
  apply Recipe.restrict
  intro i j hh
  exact h i j (by omega)

end Experiment
end TraceOverlap.Band

#print axioms TraceOverlap.Band.Experiment.unit
#print axioms TraceOverlap.Band.Experiment.moments
#print axioms TraceOverlap.Band.Experiment.evaluate
#print axioms TraceOverlap.Band.Experiment.finite_table
