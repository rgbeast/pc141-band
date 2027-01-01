module

public import Dispersion

@[expose] public section

/-!
# The threshold implication for the contrast-corrected polynomial

A bound on the corrected signal suffices even at a degree chosen only
for accepting the inner band. Choosing the larger degree below gives
a two-sided comparison with a bounded additive error.
-/

noncomputable section
namespace TraceOverlap.Band

open Filter Real

variable {a b m c : ℝ} {r k : ℕ}
variable {ι : Type*} {l : Filter ι} {V : ι → ℝ} {f : ι → Trial a b}

theorem Trial.corrected (u : Trial a b) {j : ℕ} (hj : u.e.room j) :
    (j:ℝ) ≤ 2 * exp 2 * (u.e.signal u.n * exp (u.e.d.t*b)) := by
  have h := u.e.w.accurate (n := u.n) (C := 1) le_rfl (by simpa using u.precision)
  have H := u.e.count h.1 hj
  rw [u.upper] at H
  exact H

def Corrected (l : Filter ι) (V : ι → ℝ) (f : ι → Trial a b) (c : ℝ) (r : ℕ) :=
  Bound l V f c r (fun i => (f i).e.signal (f i).n)

theorem corrected_threshold (w : Corrected l V f c r)
    (u : ((↑(r+k):ℝ)+2)*m < b →
      Nonempty (Patterns.Limit l V (fun i => (f i).e.d.omit) (fun i => (f i).e.room)
        a b (r+k+2)))
    (hm : 0 ≤ m) (hb : 0 ≤ b) (hk : c*b ≤ k) :
    b/((↑(r+k):ℝ)+2) ≤ m :=
  Patterns.at_rest u (Bound.polynomial w hb hk (fun i _ => (f i).corrected)) hm hb

namespace Experiment

variable (e : Experiment)

def degreeIndex := ⌈log (4*max 1 e.spread)/e.w.δ^2⌉₊

theorem sufficient : log (4*max 1 e.spread) ≤ (e.degreeIndex:ℝ)*e.w.δ^2 :=
  (div_le_iff₀ (pow_pos e.w.δ_pos 2)).mp (Nat.le_ceil _)

theorem precision : log 4 ≤ (e.degreeIndex:ℝ)*e.w.δ^2 :=
  (log_le_log (by norm_num : (0:ℝ) < 4) (le_mul_of_one_le_right
    (by norm_num : (0:ℝ) ≤ 4) (le_max_left _ _))).trans e.sufficient

def trial : Trial e.w.a e.w.b where
  e := e
  n := e.degreeIndex
  lower := rfl
  upper := rfl
  precision := e.precision

theorem sandwich :
    e.signal e.degreeIndex ≤ e.w.gain * e.sumBroad + 1/4 ∧
    ∀ j, e.room j → (j:ℝ) ≤ 2 * exp 2 * (e.signal e.degreeIndex * exp (e.d.t*e.w.b)) :=
  e.comparison e.sufficient

end Experiment

/-- Closing the chain if an upper estimate for the broadened sum is available. -/
theorem from_broad (hw : ∀ i, (f i).n = (f i).e.degreeIndex)
    (hy : Bound l V f c r (fun i => (f i).e.w.gain * (f i).e.sumBroad))
    (u : ((↑(r+k):ℝ)+2)*m < b →
      Nonempty (Patterns.Limit l V (fun i => (f i).e.d.omit) (fun i => (f i).e.room)
        a b (r+k+2)))
    (hm : 0 ≤ m) (hb : 0 ≤ b) (hk : c*b ≤ k) :
    b/((↑(r+k):ℝ)+2) ≤ m := by
  apply corrected_threshold _ u hm hb hk
  obtain ⟨C,hC,h⟩ := hy
  refine ⟨C+1,by positivity,?_⟩
  intro L hL
  apply (h (max 1 L) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mono
  rintro i ⟨hv,ht,hf,hs⟩
  refine ⟨(le_max_right _ _).trans_lt hv,(le_max_right _ _).trans_lt ht,hf,?_⟩
  change (f i).e.signal (f i).n ≤ (C+1)*V i^r
  change (f i).e.w.gain * (f i).e.sumBroad ≤ C*V i^r at hs
  rw [hw i]
  have h₁ : 1 ≤ V i := (le_max_left _ _).trans hv.le
  have h₂ : 1 ≤ V i^r := one_le_pow₀ h₁
  exact (f i).e.sandwich.1.trans (by linarith only [hs,h₂])

end TraceOverlap.Band

#print axioms TraceOverlap.Band.corrected_threshold
#print axioms TraceOverlap.Band.Experiment.trial
#print axioms TraceOverlap.Band.Experiment.sandwich
#print axioms TraceOverlap.Band.from_broad
