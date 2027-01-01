module

public import Contrast

@[expose] public section

/-!
# An energy difference test with exact rejection of equal energies

Only the measured three-time dispersion controls leakage. A high
degeneracy of a single energy gives no internal contribution.
-/

noncomputable section
namespace TraceOverlap.Band
open Real Finset

namespace Experiment
variable (e : Experiment)

def spread := e.value e.w.contrast
def signal (n : ℕ) := e.value (e.w.corrected n)
def correctedPair (n : ℕ) (ij : e.Pair) := e.pairValue (e.w.corrected n) ij

theorem three : e.spread = (e.table 2 0 - 2*e.table 1 1 + e.table 0 2)/e.w.scale^2 :=
  e.w.three _

theorem finite_signal (n : ℕ) (T : Recipe.Table)
    (h : ∀ a b, a+b ≤ 2+4*n → T a b = e.table a b) :
    (e.w.corrected n).read T 0 0 = e.signal n :=
  e.finite_table _ (e.w.corrected_degree n) T h

theorem factor (n : ℕ) (ij : e.Pair) :
    e.correctedPair n ij = e.pairValue e.w.contrast ij *
      (e.w.gate n).value (e.leftX ij) (e.rightX ij) := by
  simp only [correctedPair,pairValue,Window.corrected,Recipe.value,mul_assoc]

lemma spread_pos (ij : e.Pair) : 0 ≤ e.pairValue e.w.contrast ij := by
  rw [pairValue,Window.contrast_value]
  exact mul_nonneg (e.kept_nn ij) (sq_nonneg _)

theorem spread_nn : 0 ≤ e.spread :=
  (e.evaluate e.w.contrast).nonneg e.spread_pos

theorem equal_zero (n : ℕ) (ij : e.Pair) (h : e.d.F ij.1 = e.d.F ij.2) :
    e.correctedPair n ij = 0 := by
  rw [factor,pairValue,leftX,rightX,X,X,h,Window.contrast_zero,mul_zero,zero_mul]

theorem nonneg (n : ℕ) (ij : e.Pair) : 0 ≤ e.correctedPair n ij := by
  rw [factor]
  exact mul_nonneg (e.spread_pos _) (e.w.gate_unit
    (e.init _).le (e.unit _) (e.init _).le (e.unit _) n).1

theorem upper (n : ℕ) : e.signal n ≤ e.w.gain * e.sumBroad + error e.w.δ n * e.spread := by
  refine hasSum_le ?_ (e.evaluate (e.w.corrected n)) ((e.broad_sum.mul_left e.w.gain).add
    ((e.evaluate e.w.contrast).mul_left (error e.w.δ n)))
  intro ij
  change e.correctedPair n ij ≤ _
  rw [factor]
  by_cases h : e.w.l < e.delta ij ∧ e.delta ij < e.w.u
  · have hv := (e.w.gate_unit (e.init ij.1).le (e.unit ij.1)
      (e.init ij.2).le (e.unit ij.2) n).2
    have h₂ := e.w.contrast_high (e.unit ij.1) h.1 h.2
    refine (mul_le_of_le_one_right (e.spread_pos ij) hv).trans
      (le_add_of_le_of_nonneg ?_ (mul_nonneg (exp_pos _).le (e.spread_pos _)))
    rw [broad,ite_eq_left h,mul_comm e.w.gain]
    exact mul_le_mul_of_nonneg_left h₂ (e.kept_nn _)
  · rw [broad,ite_eq_right h,mul_zero,zero_add,mul_comm (error _ _)]
    exact mul_le_mul_of_nonneg_left
      (e.w.gate_reject (e.unit ij.1) (e.unit ij.2) h n) (e.spread_pos _)

theorem pay {n : ℕ} (he : error e.w.δ n ≤ 1/4) {ij : e.Pair} (h : e.inner ij) :
    exp (-2-e.d.t*e.w.b)/2 ≤ e.correctedPair n ij := by
  have hh := e.w.contrast_low (e.w.x_low e.d.time e.tilt h.2.1) h.2.2.1
  have h₁ : e.kept ij ≤ e.pairValue e.w.contrast ij :=
    le_mul_of_one_le_right (e.kept_nn _) hh
  rw [factor,div_eq_mul_one_div]
  exact mul_le_mul ((e.floor_weight h).trans h₁) ((e.accepts he).good ij h)
    (by norm_num) (e.spread_pos _)

theorem count {n j : ℕ} (he : error e.w.δ n ≤ 1/4) (h : e.room j) :
    (j:ℝ) ≤ 2 * exp 2 * (e.signal n * exp (e.d.t*e.w.b)) := by
  obtain ⟨s,hs,hi⟩ := h
  have hh := (e.evaluate (e.w.corrected n)).summable.sum_le_tsum s (fun i _ => e.nonneg n i)
  unfold correctedPair at hh
  rw [(e.evaluate (e.w.corrected n)).tsum_eq] at hh
  have h' : (j:ℝ)*(exp (-2-e.d.t*e.w.b)/2) ≤ e.signal n := by
    refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)) ?_
    rw [← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum fun ij hij => e.pay he (hi ij hij)).trans hh
  rw [exp_sub,exp_neg] at h'
  field_simp at h'
  linarith only [h']

theorem comparison {n : ℕ} (hn : log (4*max 1 e.spread) ≤ (n:ℝ)*e.w.δ^2) :
    e.signal n ≤ e.w.gain * e.sumBroad + 1/4 ∧
    ∀ j, e.room j → (j:ℝ) ≤ 2 * exp 2 * (e.signal n * exp (e.d.t*e.w.b)) := by
  have hv : 1 ≤ max 1 e.spread := le_max_left _ _
  have hh := e.w.accurate (n := n) (Real.one_le_sqrt.mpr hv) (by
    rw [Real.sq_sqrt (by linarith : 0 ≤ max 1 e.spread)]
    exact hn)
  rw [Real.sq_sqrt (by linarith : 0 ≤ max 1 e.spread)] at hh
  exact ⟨(e.upper n).trans (add_le_add_right
    ((mul_le_mul_of_nonneg_left (le_max_right _ _) (exp_pos _).le).trans hh.2) _),
    fun _ hj => e.count hh.1 hj⟩

end Experiment
end TraceOverlap.Band

#print axioms TraceOverlap.Band.Experiment.three
#print axioms TraceOverlap.Band.Experiment.finite_signal
#print axioms TraceOverlap.Band.Experiment.spread_nn
#print axioms TraceOverlap.Band.Experiment.equal_zero
#print axioms TraceOverlap.Band.Experiment.comparison
