module

public import CorrectedGap

@[expose] public section

/-! # A single antisymmetric square with squared leakage -/
noncomputable section
namespace TraceOverlap.Band
open Real Finset

namespace Recipe

noncomputable def flip : Recipe → Recipe
  | scalar c => scalar c
  | left => right
  | right => left
  | plus p q => plus p.flip q.flip
  | times p q => times p.flip q.flip

theorem flip_value (p : Recipe) (x y : ℝ) : p.flip.value x y = p.value y x := by
  induction p <;> simp_all [flip, value]

theorem flip_degree (p : Recipe) : p.flip.degree = p.degree := by
  induction p <;> simp_all [flip, degree]

end Recipe

namespace Window
variable (w : Window)

def root (n : ℕ) : Recipe :=
  .times (.times (.scalar (1/(2*w.scale))) (.plus .left (.times (.scalar (-1)) .right)))
    (.plus (w.gate n) (w.gate n).flip)

theorem root_value (n : ℕ) (x y : ℝ) :
    (w.root n).value x y = (x-y)/w.scale *
      (((w.gate n).value x y + (w.gate n).value y x)/2) := by
  simp only [root, Recipe.value, Recipe.flip_value]
  ring

theorem antisymmetric (n : ℕ) (x y : ℝ) :
    (w.root n).value x y = -(w.root n).value y x := by
  rw [root_value, root_value]
  ring

theorem square_degree (n : ℕ) : ((w.root n).power 2).degree ≤ 8*n+2 := by
  have h := w.gate_degree n
  simp only [Recipe.degree_power,root,Recipe.degree,Recipe.flip_degree]
  omega

end Window

namespace Experiment
variable (e : Experiment)

def singleValue (n : ℕ) := e.value ((e.w.root n).power 2)
def part (n : ℕ) (i : e.Pair) := (e.w.gate n).value (e.leftX i) (e.rightX i)
def paid (n : ℕ) (i : e.Pair) := e.pairValue ((e.w.root n).power 2) i

theorem paid_eq (n : ℕ) (i : e.Pair) :
    e.paid n i = e.pairValue e.w.contrast i * ((e.part n i + e.part n i.swap)/2)^2 := by
  simp only [paid,pairValue,Recipe.value_power,Window.root_value,mul_pow,
    Window.contrast_value,part,leftX,rightX,Prod.fst_swap,Prod.snd_swap,mul_assoc]

theorem single_count {n j : ℕ} (he : error e.w.δ n ≤ 1/4) (h : e.room j) :
    (j:ℝ)*(exp (-2-e.d.t*e.w.b)/16) ≤ e.singleValue n := by
  obtain ⟨s,hs,hi⟩ := h
  have pos (i : e.Pair) : 0 ≤ e.paid n i := by
    rw [paid_eq]
    exact mul_nonneg (e.spread_pos _) (sq_nonneg _)
  have total : HasSum (e.paid n) (e.singleValue n) := e.evaluate _
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)) ?_
  rw [← nsmul_eq_mul,← sum_const,← total.tsum_eq]
  refine le_trans (sum_le_sum ?_) (total.summable.sum_le_tsum s (fun i _ => pos i))
  intro i hmem
  have a := hi i hmem
  have h₁ := (e.floor_weight a).trans (le_mul_of_one_le_right (e.kept_nn i)
    (e.w.contrast_low (e.w.x_low e.d.time e.tilt a.2.1) a.2.2.1))
  have h₂ : 1/2 ≤ e.part n i := (e.accepts he).good i a
  have h₃ : 0 ≤ e.part n i.swap :=
    (e.w.gate_unit (e.init _).le (e.unit _) (e.init _).le (e.unit _) n).1
  rw [paid_eq,div_eq_mul_one_div]
  refine mul_le_mul h₁ ?_ (by norm_num) (e.spread_pos _)
  exact le_trans (by norm_num : (1:ℝ)/16 ≤ (1/4:ℝ)^2)
    (pow_le_pow_left₀ (by norm_num) (by linarith only [h₂,h₃]) 2)

def cap (n : ℕ) (i : e.Pair) :=
  e.w.gain * e.broad i + (error e.w.δ n)^2 * e.pairValue e.w.contrast i

theorem cap_le (n : ℕ) (i : e.Pair) :
    e.pairValue e.w.contrast i * (e.part n i)^2 ≤ e.cap n i := by
  unfold cap
  by_cases h : e.w.l < e.delta i ∧ e.delta i < e.w.u
  · have hv : (e.part n i)^2 ≤ 1 := by
      have ht := e.w.gate_unit (e.init i.1).le (e.unit i.1) (e.init i.2).le (e.unit i.2) n
      exact (pow_le_pow_left₀ ht.1 ht.2 2).trans (one_pow 2).le
    refine (mul_le_of_le_one_right (e.spread_pos _) hv).trans
      (le_add_of_le_of_nonneg ?_ (mul_nonneg (sq_nonneg _) (e.spread_pos _)))
    rw [broad,ite_eq_left h,mul_comm e.w.gain]
    exact mul_le_mul_of_nonneg_left (e.w.contrast_high (e.unit i.1) h.1 h.2) (e.kept_nn _)
  · rw [broad,ite_eq_right h,mul_zero,zero_add,mul_comm (error _ _ ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (e.w.gate_unit (e.init i.1).le (e.unit i.1) (e.init i.2).le (e.unit i.2) n).1
      (e.w.gate_reject (e.unit i.1) (e.unit i.2) h n) 2) (e.spread_pos _)

theorem single_upper (n : ℕ) :
    e.singleValue n ≤ e.w.gain * e.sumBroad + (error e.w.δ n)^2 * e.spread := by
  let L := e.w.gain * e.sumBroad + (error e.w.δ n)^2 * e.spread
  have h : HasSum (e.cap n) L := (e.broad_sum.mul_left e.w.gain).add
    ((e.evaluate e.w.contrast).mul_left ((error e.w.δ n)^2))
  have hs : HasSum (fun i : e.Pair => e.cap n i.swap) L :=
    (Equiv.prodComm _ _).hasSum_iff.mpr h
  have ht : HasSum (e.paid n) (e.singleValue n) := e.evaluate _
  suffices e.singleValue n + e.singleValue n ≤ L + L by linarith only [this]
  refine hasSum_le ?_ (ht.add ht) (h.add hs)
  intro i
  have eq : e.pairValue e.w.contrast i.swap = e.pairValue e.w.contrast i := by
    simp only [pairValue,kept,weight,leftX,rightX,Prod.fst_swap,Prod.snd_swap,
      Window.contrast_value,(show e.label i.2 = e.label i.1 ↔ e.label i.1 = e.label i.2 from eq_comm)]
    rw [mul_comm (e.z i.2) (e.z i.1)]
    ring
  have h₁ := e.cap_le n i.swap
  rw [eq] at h₁
  simp only [paid_eq]
  linarith only [h₁,e.cap_le n i,
    mul_nonneg (e.spread_pos i) (sq_nonneg (e.part n i - e.part n i.swap))]

end Experiment
end TraceOverlap.Band
namespace TraceOverlap.Band
open Filter Real

variable {a b m c : ℝ} {r k : ℕ}
variable {ι : Type*} {l : Filter ι} {V : ι → ℝ} {f : ι → Trial a b}

theorem Trial.squarePay (u : Trial a b) {j : ℕ} (hj : u.e.room j) :
    (j:ℝ) ≤ 2 * exp 2 * (8 * u.e.singleValue u.n * exp (u.e.d.t*b)) := by
  have h := u.e.w.accurate (n := u.n) (C := 1) le_rfl (by simpa using u.precision)
  have H := u.e.single_count h.1 hj
  rw [u.upper, exp_sub, exp_neg] at H
  field_simp at H
  linarith only [H]

theorem single_threshold (w : Bound l V f c r (fun i => (f i).e.singleValue (f i).n))
    (u : ((↑(r+k):ℝ)+2)*m < b →
      Nonempty (Patterns.Limit l V (fun i => (f i).e.d.omit) (fun i => (f i).e.room)
        a b (r+k+2)))
    (hm : 0 ≤ m) (hb : 0 ≤ b) (hk : c*b ≤ k) :
    b/((↑(r+k):ℝ)+2) ≤ m := by
  have h : Bound l V f c r (fun i => 8 * (f i).e.singleValue (f i).n) := by
    obtain ⟨C,hC,h⟩ := w
    refine ⟨8*C,by positivity,?_⟩
    intro L hL
    apply (h L hL).mono
    rintro i ⟨hv,hr,ht,hd⟩
    exact ⟨hv,hr,ht,by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hd (by norm_num)⟩
  exact Patterns.at_rest u (Bound.polynomial h hb hk (fun i _ => (f i).squarePay)) hm hb

end TraceOverlap.Band
