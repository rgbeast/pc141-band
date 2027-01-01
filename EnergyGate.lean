module

public import Majority

@[expose] public section

/-!
# Two linear forms for an open energy window

The inner interval is (a,b), the outer one (l,u). The step is η.
We only need a lower bound on the initial spectral coordinate inside
the retained set. No trimming is required in the upper comparison.
-/

noncomputable section
namespace TraceOverlap.Band
open Finset Real

structure Window where
  l : ℝ
  a : ℝ
  b : ℝ
  u : ℝ
  η : ℝ
  positive : 0 ≤ l
  gapL : l < a
  interval : a < b
  gapR : b < u
  time : 0 < η
  short : η ≤ 1

namespace Window

variable (w : Window)

def q (s : ℝ) := exp (-w.η*s)
def slopeL := w.q w.l - w.q w.a
def slopeR := w.q w.b - w.q w.u
def δ := exp (-2)*min w.slopeL w.slopeR/4

lemma limits : 0 < w.a ∧ 0 < w.b ∧ 0 < w.u := by
  have ha := w.positive.trans_lt w.gapL
  exact ⟨ha,ha.trans w.interval,ha.trans (w.interval.trans w.gapR)⟩

lemma q_pos (s : ℝ) : 0 < w.q s := exp_pos _

lemma q_one {s : ℝ} (h : 0 ≤ s) : w.q s ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr w.time.le) h)

lemma q_strict {a b : ℝ} (h : a < b) : w.q b < w.q a :=
  exp_lt_exp.mpr (mul_lt_mul_of_neg_left h (neg_lt_zero.mpr w.time))

lemma q_mono {a b : ℝ} (h : a ≤ b) : w.q b ≤ w.q a :=
  exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr w.time.le))

lemma δ_pos : 0 < w.δ := by
  have hl : 0 < w.slopeL := sub_pos.mpr (w.q_strict w.gapL)
  have hr : 0 < w.slopeR := sub_pos.mpr (w.q_strict w.gapR)
  exact div_pos (mul_pos (exp_pos _) (lt_min hl hr)) (by norm_num)

lemma δ_le : w.δ ≤ 1/4 := by
  have hl : w.slopeL ≤ 1 := sub_le_self _ (w.q_pos w.a).le |>.trans (w.q_one w.positive)
  have hh : exp (-2)*min w.slopeL w.slopeR ≤ 1 :=
    (mul_le_of_le_one_right (exp_pos _).le ((min_le_left ..).trans hl)).trans
      (exp_le_one_iff.mpr (by norm_num))
  exact div_le_div_of_nonneg_right hh (by norm_num)

def x (β e : ℝ) := exp (-w.η*e-β)

lemma x_pos (β e : ℝ) : 0 < w.x β e := exp_pos _

lemma x_ratio (β e f : ℝ) : w.x β f = w.x β e*w.q (f-e) := by
  unfold x q
  rw [← exp_add]
  congr 1
  ring

lemma x_low {β e t : ℝ} (ht : 1 ≤ t) (hb : β ≤ 1) (he : (t+1)*e ≤ 1) :
    exp (-2) ≤ w.x β e := by
  have h : e ≤ 1 := by
    by_contra! h
    nlinarith only [he,h,ht]
  have h₁ := mul_le_mul_of_nonneg_left h w.time.le
  apply exp_le_exp.mpr
  linarith only [h₁,w.short,hb]

def norm (v : ℝ) := v/2-w.δ
def L (x y : ℝ) := w.norm (w.q w.l*x-y)
def U (x y : ℝ) := w.norm (y-w.q w.u*x)

theorem norm_mem {s t : ℝ} (hs : 0 ≤ s) (hl : s ≤ 1) (ht : 0 ≤ t) (hu : t ≤ 1) :
    -1 ≤ w.norm (s-t) ∧ w.norm (s-t) ≤ 1 := by
  unfold norm
  constructor <;> linarith only [hs,hl,ht,hu,w.δ_pos,w.δ_le]

theorem both_mem {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    (-1 ≤ w.L x y ∧ w.L x y ≤ 1) ∧ (-1 ≤ w.U x y ∧ w.U x y ≤ 1) := by
  have hp (s : ℝ) (hs : 0 ≤ s) : w.q s*x ≤ 1 :=
    (mul_le_of_le_one_left hx (w.q_one hs)).trans hx'
  exact ⟨w.norm_mem (mul_nonneg (w.q_pos _).le hx) (hp _ w.positive) hy hy',
    w.norm_mem hy hy' (mul_nonneg (w.q_pos _).le hx) (hp _ w.limits.2.2.le)⟩

lemma norm_large {v x : ℝ} (hx : exp (-2) ≤ x) (hv : min w.slopeL w.slopeR ≤ v) :
    w.δ ≤ w.norm (x*v) := by
  have hm : 0 ≤ min w.slopeL w.slopeR :=
    le_min (sub_nonneg.mpr (w.q_mono w.gapL.le)) (sub_nonneg.mpr (w.q_mono w.gapR.le))
  have hh := mul_le_mul hx hv hm ((exp_pos _).le.trans hx)
  unfold norm δ
  linarith only [hh]

lemma inside {β e f : ℝ} (hx : exp (-2) ≤ w.x β e) (ha : w.a < f-e) (hb : f-e < w.b) :
    w.δ ≤ w.L (w.x β e) (w.x β f) ∧ w.δ ≤ w.U (w.x β e) (w.x β f) := by
  rw [w.x_ratio β e f]
  unfold L U
  rw [mul_comm (w.q w.l),mul_comm (w.q w.u),← mul_sub,← mul_sub]
  exact ⟨w.norm_large hx ((min_le_left ..).trans
      (sub_le_sub_left (w.q_mono ha.le) _)),
    w.norm_large hx ((min_le_right ..).trans (sub_le_sub (w.q_mono hb.le) le_rfl))⟩

lemma outside {β e f : ℝ} (h : ¬ (w.l < f-e ∧ f-e < w.u)) :
    w.L (w.x β e) (w.x β f) ≤ -w.δ ∨ w.U (w.x β e) (w.x β f) ≤ -w.δ := by
  rw [w.x_ratio β e f]
  unfold L U norm
  have hx := (w.x_pos β e).le
  by_cases hl : w.l < f-e
  · have hu : w.u ≤ f-e := le_of_not_gt (fun hu => h ⟨hl,hu⟩)
    right
    linarith only [mul_le_mul_of_nonneg_left (w.q_mono hu) hx]
  · left
    linarith only [mul_le_mul_of_nonneg_left (w.q_mono (le_of_not_gt hl)) hx]

open Recipe

def form (p q : ℝ) :=
  plus (times (scalar (1/2)) (plus (times (scalar p) left) (times (scalar q) right)))
    (scalar (-w.δ))

def gate (n : ℕ) :=
  times (win (w.form (w.q w.l) (-1)) n) (win (w.form (-w.q w.u) 1) n)

lemma gate_value (n : ℕ) (x y : ℝ) :
    (w.gate n).value x y = step (w.L x y) n * step (w.U x y) n := by
  rw [gate,value,win_value,win_value]
  have h₁ : (w.form (w.q w.l) (-1)).value x y = w.L x y := by
    simp only [form,value,L,norm]; ring
  have h₂ : (w.form (-w.q w.u) 1).value x y = w.U x y := by
    simp only [form,value,U,norm]; ring
  rw [h₁,h₂]

theorem gate_degree (n : ℕ) : (w.gate n).degree ≤ 4*n := by
  rw [gate,degree]
  refine (Nat.add_le_add (win_degree _ _) (win_degree _ _)).trans ?_
  simp only [form,degree,zero_add,max_self,_root_.max_zero,Nat.mul_one]
  omega

theorem gate_unit {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (n : ℕ) :
    0 ≤ (w.gate n).value x y ∧ (w.gate n).value x y ≤ 1 := by
  obtain ⟨hl,hr⟩ := w.both_mem hx hx' hy hy'
  obtain ⟨ha,hb⟩ := step_unit hl.1 hl.2 n
  obtain ⟨hc,hd⟩ := step_unit hr.1 hr.2 n
  rw [gate_value]
  exact ⟨mul_nonneg ha hc,(mul_le_of_le_one_right ha hd).trans hb⟩

theorem gate_accept {β e f : ℝ} (hx : exp (-2) ≤ w.x β e)
    (hu : w.x β e ≤ 1) (hv : w.x β f ≤ 1)
    (ha : w.a < f-e) (hb : f-e < w.b) {n : ℕ} (he : error w.δ n ≤ 1/4) :
    1/2 ≤ (w.gate n).value (w.x β e) (w.x β f) := by
  obtain ⟨hl,hr⟩ := w.both_mem (w.x_pos _ _).le hu (w.x_pos _ _).le hv
  obtain ⟨h₁,h₂⟩ := w.inside hx ha hb
  have h₃ : 3/4 ≤ 1-error w.δ n := by linarith
  rw [gate_value]
  exact (show (1:ℝ)/2 ≤ 3/4*(3/4) by norm_num).trans
    (mul_le_mul (h₃.trans (accept hl.1 hl.2 w.δ_pos.le h₁ n))
      (h₃.trans (accept hr.1 hr.2 w.δ_pos.le h₂ n))
      (by norm_num) (step_unit hl.1 hl.2 n).1)

theorem gate_reject {β e f : ℝ} (hu : w.x β e ≤ 1) (hv : w.x β f ≤ 1)
    (h : ¬ (w.l < f-e ∧ f-e < w.u)) (n : ℕ) :
    (w.gate n).value (w.x β e) (w.x β f) ≤ error w.δ n := by
  obtain ⟨hl,hr⟩ := w.both_mem (w.x_pos _ _).le hu (w.x_pos _ _).le hv
  obtain ⟨ha,hb⟩ := step_unit hl.1 hl.2 n
  obtain ⟨hc,hd⟩ := step_unit hr.1 hr.2 n
  rw [gate_value]
  rcases w.outside (β := β) h with ht|ht
  · exact (mul_le_of_le_one_right ha hd).trans (reject hl.1 hl.2 w.δ_pos.le ht n)
  · exact (mul_le_of_le_one_left hc hb).trans (reject hr.1 hr.2 w.δ_pos.le ht n)


/-- The gate width loses only a factor η for fixed energy endpoints. -/
lemma slope {a b : ℝ} (hab : a < b) (hb : b ≤ w.u) :
    exp (-w.u)*w.η*(b-a) ≤ w.q a-w.q b := by
  have h : exp (-w.u) ≤ w.q b := by
    refine exp_le_exp.mpr ?_
    have h₁ := mul_le_mul_of_nonneg_left hb w.time.le
    have h₂ := mul_le_mul_of_nonneg_right w.short w.limits.2.2.le
    linarith only [h₁,h₂]
  have h₃ : w.q a = w.q b * exp (w.η*(b-a)) := by
    unfold q
    rw [← exp_add]
    congr 1
    ring
  rw [h₃,mul_assoc]
  have h₄ := mul_le_mul_of_nonneg_right h (mul_nonneg w.time.le (sub_nonneg.mpr hab.le))
  have h₅ := mul_le_mul_of_nonneg_left (add_one_le_exp (w.η*(b-a))) (w.q_pos b).le
  linarith only [h₄,h₅]

def margin := exp (-2)*exp (-w.u)*min (w.a-w.l) (w.u-w.b)/4

theorem margin_pos : 0 < w.margin :=
  div_pos (mul_pos (mul_pos (exp_pos _) (exp_pos _))
    (lt_min (sub_pos.mpr w.gapL) (sub_pos.mpr w.gapR))) (by norm_num)

theorem width : w.margin*w.η ≤ w.δ := by
  have hn := mul_nonneg (exp_pos (-w.u)).le w.time.le
  have hh : exp (-w.u)*w.η*min (w.a-w.l) (w.u-w.b) ≤ min w.slopeL w.slopeR :=
    le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) hn).trans
      (w.slope w.gapL (w.interval.trans w.gapR).le))
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) hn).trans (w.slope w.gapR le_rfl))
  unfold margin δ
  linarith only [mul_le_mul_of_nonneg_left hh (exp_pos (-2)).le]

theorem accurate {n : ℕ} {C : ℝ} (hc : 1 ≤ C)
    (hn : log (4*C^2) ≤ (n:ℝ)*w.δ^2) :
    error w.δ n ≤ 1/4 ∧ error w.δ n * C^2 ≤ 1/4 := by
  have hp : 0 < C := by linarith
  have h : 4*C^2 ≤ exp (n*w.δ^2) :=
    (exp_log (by positivity : 0 < 4*C^2)).symm.le.trans (exp_le_exp.mpr hn)
  have he : error w.δ n * C^2 ≤ 1/4 := by
    rw [error,neg_mul,exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _)]
    linarith only [h]
  have hh : 1 ≤ C^2 := by nlinarith
  exact ⟨(le_mul_of_one_le_right (exp_pos _).le hh).trans he,he⟩

end Window
end TraceOverlap.Band

#print axioms TraceOverlap.Band.Window.gate_degree
#print axioms TraceOverlap.Band.Window.gate_accept
#print axioms TraceOverlap.Band.Window.gate_reject
#print axioms TraceOverlap.Band.Window.gate_unit
#print axioms TraceOverlap.Band.Window.width
#print axioms TraceOverlap.Band.Window.accurate
