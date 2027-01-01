module

public import SpectralRead

@[expose] public section

/-!
# A two-sided bound for a prescribed energy-difference interval

The positive detection criterion allows an arbitrary finite decomposition
of the Hilbert space compatible with the relation being counted.
-/

noncomputable section
namespace TraceOverlap.Band

open Finset Real Detector

namespace Experiment
variable (e : Experiment)

def delta (p : e.Pair) := e.d.F p.2 - e.d.F p.1

def inner (p : e.Pair) :=
  e.label p.1 = e.label p.2 ∧ (e.d.t+1)*e.d.F p.1 ≤ 1 ∧ e.w.a < e.delta p ∧ e.delta p < e.w.b

def room (n : ℕ) := ∃ s : Finset e.Pair, n ≤ s.card ∧ ∀ p ∈ s, e.inner p

def broad (p : e.Pair) :=
  if e.w.l < e.delta p ∧ e.delta p < e.w.u then e.kept p else 0

def sumBroad := ∑' p, e.broad p

lemma broad_nn (p : e.Pair) : 0 ≤ e.broad p :=
  ite_nonneg (e.kept_nn _) le_rfl

lemma broad_le (p : e.Pair) : e.broad p ≤ e.weight p := by
  unfold broad
  split
  · exact e.kept_le p
  · exact e.weight_nn p

theorem broad_sum : HasSum e.broad e.sumBroad :=
  (e.all_sum.summable.of_nonneg_of_le e.broad_nn e.broad_le).hasSum

/-- A test can be replaced by any finite recipe with these inequalities. -/
structure Test (p : Recipe) (ε : ℝ) : Prop where
  nonneg : 0 ≤ ε
  unit (ij : e.Pair) :
    0 ≤ p.value (e.leftX ij) (e.rightX ij) ∧ p.value (e.leftX ij) (e.rightX ij) ≤ 1
  good (ij : e.Pair) : e.inner ij → 1/2 ≤ p.value (e.leftX ij) (e.rightX ij)
  bad (ij : e.Pair) : ¬ (e.w.l < e.delta ij ∧ e.delta ij < e.w.u) →
    p.value (e.leftX ij) (e.rightX ij) ≤ ε

theorem accepts {n : ℕ} (he : error e.w.δ n ≤ 1/4) :
    e.Test (e.w.gate n) (error e.w.δ n) where
  nonneg := (exp_pos _).le
  unit _ := e.w.gate_unit (e.init _).le (e.unit _) (e.init _).le (e.unit _) n
  good ij h := e.w.gate_accept (e.w.x_low e.d.time e.tilt h.2.1)
    (e.unit ij.1) (e.unit ij.2) h.2.2.1 h.2.2.2 he
  bad ij h := e.w.gate_reject (e.unit ij.1) (e.unit ij.2) h n

lemma floor_weight {ij : e.Pair} (h : e.inner ij) :
    exp (-2-e.d.t*e.w.b) ≤ e.kept ij := by
  simp only [kept,h.1,ite_true,weight,z,heat]
  rw [← exp_add,exp_le_exp]
  have ht : 0 ≤ e.d.t := le_trans (by norm_num) e.d.time
  have hr := mul_le_mul_of_nonneg_left h.2.2.2.le ht
  unfold delta at hr
  have h₁ : e.d.t*e.d.F ij.1 ≤ 1 := by
    rcases le_total 0 (e.d.F ij.1) with h₁|h₁
    · linarith only [h.2.1,h₁]
    · exact (mul_nonpos_of_nonneg_of_nonpos ht h₁).trans zero_le_one
  linarith only [hr,h₁]

variable {e} {p : Recipe} {ε : ℝ}

theorem Test.positive (h : e.Test p ε) (ij : e.Pair) : 0 ≤ e.pairValue p ij :=
  mul_nonneg (e.kept_nn ij) (h.unit ij).1

theorem Test.low (h : e.Test p ε) {n : ℕ} (hs : e.room n) :
    (n:ℝ)*(exp (-2-e.d.t*e.w.b)/2) ≤ e.value p := by
  obtain ⟨s,hn,hw⟩ := hs
  have hh := (e.evaluate p).summable.sum_le_tsum s (fun i _ => h.positive i)
  rw [(e.evaluate p).tsum_eq] at hh
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity)) ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum ?_).trans hh
  intro ij hi
  have hi' := hw ij hi
  rw [div_eq_mul_one_div]
  exact mul_le_mul (e.floor_weight hi') (h.good ij hi') (by norm_num) (e.kept_nn _)

theorem Test.high (h : e.Test p ε) :
    e.value p ≤ e.sumBroad + ε*e.d.L^2 := by
  refine hasSum_le ?_ (e.evaluate p) (e.broad_sum.add (e.all_sum.mul_left ε))
  intro ij
  have hz := mul_nonneg h.nonneg (e.weight_nn ij)
  by_cases hi : e.w.l < e.delta ij ∧ e.delta ij < e.w.u
  · simp only [broad,hi]
    exact (mul_le_of_le_one_right (e.kept_nn ij) (h.unit ij).2).trans (le_add_of_nonneg_right hz)
  · simp only [broad,hi,ite_false,zero_add]
    rw [mul_comm ε]
    exact mul_le_mul (e.kept_le ij) (h.bad ij hi) (h.unit ij).1 (e.weight_nn ij)

theorem Test.count (h : e.Test p ε) {n : ℕ} (hs : e.room n) :
    (n:ℝ) ≤ 2*exp 2 * (e.value p * exp (e.d.t*e.w.b)) := by
  have hh := h.low hs
  rw [exp_sub,exp_neg] at hh
  field_simp at hh
  linarith only [hh]

variable (e)

def read (n : ℕ) := e.value (e.w.gate n)

/-- Only the values with a+b ≤ 4n are required. -/
theorem finite_read (n : ℕ) (T : Recipe.Table) (h : ∀ a b, a+b ≤ 4*n → T a b = e.table a b) :
    (e.w.gate n).read T 0 0 = e.read n :=
  e.finite_table _ (e.w.gate_degree n) T h

theorem bounds {n : ℕ} {C : ℝ} (hc : 1 ≤ C) (ht : e.d.L^2 ≤ C^2)
    (hn : log (4*C^2) ≤ (n:ℝ)*e.w.δ^2) :
    e.read n ≤ e.sumBroad + 1/4 ∧
      ∀ j, e.room j → (j:ℝ) ≤ 2*exp 2 * (e.read n * exp (e.d.t*e.w.b)) := by
  obtain ⟨h₁,h₂⟩ := e.w.accurate hc hn
  have H := e.accepts h₁
  exact ⟨H.high.trans (add_le_add_right
    ((mul_le_mul_of_nonneg_left ht H.nonneg).trans h₂) _),fun _ hj => H.count hj⟩

end Experiment
end TraceOverlap.Band

#print axioms TraceOverlap.Band.Experiment.finite_read
#print axioms TraceOverlap.Band.Experiment.bounds
