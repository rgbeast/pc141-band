module

public import SectorCount

@[expose] public section

/-!
# A normalized thermal determinant at logarithmic time

The energies have already been shifted to make the partition
sums at P and P/2 equal. The two spectral inputs are the sum representation
of these and the three shorter traces, and the moment and placement
conditions of SectorCount. No upper estimate for the Wilson determinant is
assumed to follow from these inputs.
-/

open Filter Topology Real
noncomputable section
namespace TraceOverlap.Detector

open Finset Patterns

section HWeights

variable {I : Type*}

def heat (F s : ℝ) := exp (-s*F)

def term (t x y : ℝ) := heat x t * heat y t * (heat x 1 - heat y 1)^2

def fee (a : ℝ) := exp (-2) * (1-exp (-a))^2

lemma heat_add (x s y : ℝ) : heat x (s+y) = heat x s * heat x y := by
  unfold heat
  rw [← exp_add]
  congr 1
  ring

lemma fee_pos {a : ℝ} (ha : 0 < a) : 0 < fee a :=
  mul_pos (exp_pos _) (pow_pos
    (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))) _)

lemma term_nonneg (t x y : ℝ) : 0 ≤ term t x y :=
  mul_nonneg (mul_nonneg (exp_pos _).le (exp_pos _).le) (sq_nonneg _)

lemma formula (t x y : ℝ) :
    term t x y = exp (-2*((t+1)*x)-t*(y-x)) * (1-exp (-(y-x)))^2 := by
  unfold term heat
  have he : exp (-1*y) = exp (-1*x)*exp (-(y-x)) := by
    rw [← exp_add]
    congr 1
    ring
  rw [he, ← mul_one_sub, mul_pow, ← mul_assoc, ← exp_add, sq, ← exp_add, ← exp_add]
  congr 2
  ring

lemma pay {t x y a b : ℝ} (ht : 0 ≤ t) (hx : (t+1)*x ≤ 1)
    (ha : 0 < a) (hl : a < y-x) (hr : y-x < b) :
    fee a * exp (-(t*b)) ≤ term t x y := by
  rw [formula,fee,mul_right_comm,← exp_add]
  have h₁ : exp (-2 + -(t*b)) ≤ exp (-2*((t+1)*x)-t*(y-x)) := by
    rw [exp_le_exp]
    linarith only [hx,mul_le_mul_of_nonneg_left hr.le ht]
  have h₂ : 0 ≤ 1-exp (-a) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have h₃ : 1-exp (-a) ≤ 1-exp (-(y-x)) :=
    sub_le_sub_left (exp_le_exp.mpr (neg_le_neg hl.le)) _
  exact mul_le_mul h₁ (pow_le_pow_left₀ h₂ h₃ 2) (sq_nonneg _) (exp_pos _).le

end HWeights

section HSums

/-- R is a common partition sum at P and P/2 after one affine change. -/
structure Data where
  I : Type
  F : I → ℝ
  P : ℝ
  t : ℝ
  R : ℝ
  L : ℝ
  M : ℝ
  H : ℝ
  period : 0 < P
  time : 1 ≤ t
  mass : 0 < R
  cold : HasSum (fun i => heat (F i) P) R
  half : HasSum (fun i => heat (F i) (P/2)) R
  low : HasSum (fun i => heat (F i) t) L
  mid : HasSum (fun i => heat (F i) (t+1)) M
  high : HasSum (fun i => heat (F i) (t+2)) H

variable (d : Data)

def Data.det := d.L*d.H-d.M^2
def Data.rate := d.P/(2*(d.t+1))
def Data.omit := (∑' i, if (d.t+1)*d.F i ≤ 1 then 0 else heat (d.F i) d.P)/d.R

theorem Data.outside : d.omit ≤ exp (-d.rate) := by
  rw [Data.omit,div_le_iff₀ d.mass]
  have h := d.half.mul_left (exp (-d.rate))
  have ht := d.time
  have hp := d.period
  have ht' : 0 < d.t+1 := by linarith
  apply Real.tsum_le_of_sum_le
  · intro i
    change (0:ℝ) ≤ if (d.t+1)*d.F i ≤ 1 then 0 else heat (d.F i) d.P
    split
    · exact le_rfl
    · exact (exp_pos _).le
  intro s
  rw [← h.tsum_eq]
  refine le_trans (Finset.sum_le_sum ?_) (h.summable.sum_le_tsum s
    (fun i _ => mul_nonneg (exp_pos _).le (exp_pos _).le))
  intro i _
  split
  · exact mul_nonneg (exp_pos _).le (exp_pos _).le
  next h0 =>
    unfold heat
    rw [← exp_add,exp_le_exp]
    have hr : d.rate ≤ d.P / 2 * d.F i := by
      rw [Data.rate,div_le_iff₀ (by positivity : 0 < 2*(d.t+1))]
      nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h0) hp.le]
    linarith only [hr]

lemma product {I : Type*} {a b : ℝ} {f g : I → ℝ} (hf : HasSum f a)
    (hg : HasSum g b) (hp : ∀ i, 0 ≤ f i) (hq : ∀ i, 0 ≤ g i) :
    HasSum (fun e : I × I => f e.1 * g e.2) (a*b) :=
  hf.mul hg (hf.summable.mul_of_nonneg hg.summable hp hq)

theorem Data.expansion :
    HasSum (fun e : d.I × d.I => term d.t (d.F e.1) (d.F e.2)) (2*d.det) := by
  have hp (s : ℝ) (i : d.I) : 0 ≤ heat (d.F i) s := (exp_pos _).le
  have h₁ := product d.high d.low (hp _) (hp _)
  have h₂ := product d.low d.high (hp _) (hp _)
  have h₃ := product d.mid d.mid (hp _) (hp _)
  have h := (h₁.add h₂).sub (h₃.mul_left 2)
  have he : d.H*d.L+d.L*d.H-2*(d.M*d.M) = 2*d.det := by unfold Data.det; ring
  rw [he] at h
  refine h.congr_fun ?_
  intro e
  simp only [term,heat_add,show (2:ℝ) = 1+1 by norm_num]
  ring

theorem Data.det_nn : 0 ≤ d.det := by
  have he := d.expansion
  have hh : 0 ≤ 2*d.det := by
    rw [← he.tsum_eq]
    exact tsum_nonneg fun _ => term_nonneg ..
  linarith

/-- We can overcount by forgetting all labels on the positive transitions. -/
def Data.room (a b : ℝ) (n : ℕ) :=
  ∃ s : Finset (d.I × d.I), n ≤ s.card ∧
    ∀ e ∈ s, (d.t+1)*d.F e.1 ≤ 1 ∧ a < d.F e.2-d.F e.1 ∧ d.F e.2-d.F e.1 < b

theorem Data.count {a b : ℝ} {n : ℕ} (ha : 0 < a) (he : d.room a b n) :
    (n:ℝ)*fee a ≤ (2*d.det)*exp (d.t*b) := by
  obtain ⟨s,hc,h⟩ := he
  have hu := d.expansion.summable.sum_le_tsum s (fun _ _ => term_nonneg ..)
  rw [d.expansion.tsum_eq] at hu
  have ht := d.time
  have hp := fee_pos ha
  have h' : ∑ _ ∈ s, fee a * exp (-(d.t*b)) ≤ 2*d.det :=
    le_trans (sum_le_sum fun e w => pay (by linarith : 0 ≤ d.t)
      (h e w).1 ha (h e w).2.1 (h e w).2.2) hu
  rw [sum_const, nsmul_eq_mul,← mul_assoc,exp_neg,← div_eq_mul_inv,
      div_le_iff₀ (exp_pos _)] at h'
  exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hp.le) h'

end HSums


section HRate

variable {ι : Type*} {l : Filter ι} {d : ι → Data} {V : ι → ℝ}
    {a b m r c : ℝ} {k n : ℕ}

/-- Both V and the exponent in the omitted-mass estimate must grow
arbitrarily large on the same cofinal tests. -/
def Upper (l : Filter ι) (V : ι → ℝ) (d : ι → Data) (c : ℝ) (n : ℕ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 0 < L → ∃ᶠ i in l,
    L < V i ∧ L < (d i).rate ∧ (d i).t ≤ c*log (V i) ∧ (d i).det ≤ C*V i^n

lemma price {v t : ℝ} (hv : 1 ≤ v) (hb : 0 ≤ b) (ht : t ≤ c*log v)
    (hk : c*b ≤ k) : exp (t*b) ≤ v^k := by
  calc
    exp (t*b) ≤ exp ((k:ℝ)*log v) := exp_le_exp.mpr (by
      have h₁ := mul_le_mul_of_nonneg_right ht hb
      have h₂ := mul_le_mul_of_nonneg_right hk (log_nonneg hv)
      linarith only [h₁,h₂])
    _ = v^k := by rw [exp_nat_mul,exp_log (by linarith : 0 < v)]

theorem Upper.counts (w : Upper l V d c n) (ha : 0 < a) (hb : 0 ≤ b)
    (hk : c*b ≤ k) :
    PolynomialAt l V (fun i => (d i).omit) (fun i => (d i).room a b) (n+k) := by
  obtain ⟨C,hC,hw⟩ := w
  have hp := fee_pos ha
  refine ⟨2*C/fee a,by positivity,?_⟩
  intro L hL ε he
  let B := max L (max 1 (-log ε))
  have h₀ : L ≤ B := le_max_left _ _
  have h₁ : 1 ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have h₂ : -log ε ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
  apply (hw B (hL.trans_le h₀)).mono
  rintro i ⟨hv,hr,ht,hd⟩
  have hv' := h₁.trans hv.le
  refine ⟨h₀.trans_lt hv,(d i).outside.trans ?_,?_⟩
  · exact (exp_le_exp.mpr (show -(d i).rate ≤ log ε by linarith)).trans_eq (exp_log he)
  intro j hj
  have h₃ := (d i).count ha hj
  have hz := (d i).det_nn
  rw [div_mul_eq_mul_div,le_div_iff₀ hp,pow_add]
  refine h₃.trans ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2))
    (price hv' hb ht hk) (exp_pos _).le (by linarith)).trans_eq (by ring)

theorem choose_degree (n : ℕ) (h : c*r < 1) :
    ∃ k : ℕ, c*(((↑(n+k):ℝ)+2)*r) ≤ (k:ℝ) := by
  have he : 0 < 1-c*r := sub_pos.mpr h
  obtain ⟨k,hk⟩ := exists_nat_gt (((n:ℝ)+2)*(c*r)/(1-c*r))
  rw [div_lt_iff₀ he] at hk
  refine ⟨k,?_⟩
  push_cast
  linarith only [hk]

/-- One possible choice of a and b for each integer number of marks. -/
def Readings (l : Filter ι) (V : ι → ℝ) (d : ι → Data) (m : ℝ) :=
  ∀ (j : ℕ) (b : ℝ), ((j:ℝ)+2)*m < b →
    Nonempty (Patterns.Limit l V (fun i => (d i).omit) (fun i => (d i).room (b/2) b)
      (b/2) b (j+2))

theorem threshold (w : Upper l V d c n) (u : Readings l V d m)
    (hc : 0 < c) (hm : 0 ≤ m) : 1/c ≤ m := by
  by_contra! he
  obtain ⟨r,hr,hr'⟩ := exists_between he
  have h0 : c*r < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hc).mp hr'
  obtain ⟨k,hk⟩ := choose_degree n h0
  let b := ((↑(n+k):ℝ)+2)*r
  have hq : 0 < (↑(n+k):ℝ)+2 := by positivity
  have hb : 0 < b := mul_pos hq (hm.trans_lt hr)
  have H := at_rest (u (n+k) b) (w.counts (half_pos hb) hb.le hk) hm hb.le
  rw [div_le_iff₀ hq] at H
  exact (not_lt_of_ge H) (by rw [mul_comm m]; exact mul_lt_mul_of_pos_left hr hq)

end HRate


#print axioms TraceOverlap.Detector.Data.count
#print axioms TraceOverlap.Detector.Data.outside
#print axioms TraceOverlap.Detector.Upper.counts
#print axioms TraceOverlap.Detector.threshold

section HNormalize

/-- Unshifted readings on one and the same spectrum at all five times. -/
structure Five where
  I : Type
  E : I → ℝ
  P : ℝ
  t : ℝ
  Z : ℝ → ℝ
  period : 0 < P
  time : 1 ≤ t
  pos : 0 < Z P
  shorter : 0 < Z (P/2)
  cold : HasSum (fun i => heat (E i) P) (Z P)
  half : HasSum (fun i => heat (E i) (P/2)) (Z (P/2))
  low : HasSum (fun i => heat (E i) t) (Z t)
  mid : HasSum (fun i => heat (E i) (t+1)) (Z (t+1))
  high : HasSum (fun i => heat (E i) (t+2)) (Z (t+2))

variable (w : Five)

def Five.shift := log (w.Z w.P / w.Z (w.P/2)) / (w.P/2)
def Five.R (s : ℝ) := heat w.shift s * w.Z s
def Five.cost :=
  heat w.shift (2*(w.t+1)) * (w.Z w.t*w.Z (w.t+2)-w.Z (w.t+1)^2)

theorem Five.balance : w.R w.P = w.R (w.P/2) := by
  have hp := w.period
  have hz := w.pos
  have he := w.shorter
  have hd : heat w.shift (w.P/2) = w.Z (w.P/2) / w.Z w.P := by
    unfold heat Five.shift
    rw [neg_mul, mul_div_cancel₀ _ (by positivity : w.P/2 ≠ 0),exp_neg,
      exp_log (by positivity),inv_div]
  have hs : heat w.shift w.P = heat w.shift (w.P/2) * heat w.shift (w.P/2) := by
    rw [← heat_add,add_halves]
  unfold Five.R
  rw [hs,hd]
  field_simp

theorem Five.convert {s : ℝ} (h : HasSum (fun i => heat (w.E i) s) (w.Z s)) :
    HasSum (fun i => heat (w.E i+w.shift) s) (w.R s) := by
  refine (h.mul_left (heat w.shift s)).congr_fun fun i => ?_
  unfold heat
  rw [← exp_add]
  congr 1
  ring

def Five.toData : Data where
  I := w.I
  F i := w.E i+w.shift
  P := w.P
  t := w.t
  R := w.R w.P
  L := w.R w.t
  M := w.R (w.t+1)
  H := w.R (w.t+2)
  period := w.period
  time := w.time
  mass := mul_pos (exp_pos _) w.pos
  cold := w.convert w.cold
  half := by rw [w.balance]; exact w.convert w.half
  low := w.convert w.low
  mid := w.convert w.mid
  high := w.convert w.high

theorem Five.det : w.toData.det = w.cost := by
  change w.R w.t * w.R (w.t+2) - w.R (w.t+1)^2 = w.cost
  have h : heat w.shift w.t * heat w.shift (w.t+2) = heat w.shift (2*(w.t+1)) := by
    rw [← heat_add]
    congr 1
    ring
  have g : heat w.shift (w.t+1)^2 = heat w.shift (2*(w.t+1)) := by
    rw [sq, ← heat_add,two_mul]
  unfold Five.R Five.cost
  rw [mul_mul_mul_comm,h,mul_pow,g,mul_sub]

theorem Five.cold_law (i : w.I) :
    heat (w.toData.F i) w.P / w.toData.R = heat (w.E i) w.P / w.Z w.P := by
  change heat (w.E i+w.shift) w.P / (heat w.shift w.P * w.Z w.P) = _
  unfold heat
  rw [mul_add,exp_add,mul_comm (exp _ : ℝ) (exp _ : ℝ),
    mul_div_mul_left _ _ (exp_pos _).ne']

/-- No condition on the absolute location of the energy levels. -/
theorem Five.gap {ι : Type*} {l : Filter ι} {V : ι → ℝ} (f : ι → Five)
    {c m C : ℝ} {n : ℕ} (hc : 0 < c) (hm : 0 ≤ m) (hC : 0 < C)
    (u : Readings l V (fun i => (f i).toData) m)
    (ht : ∀ L : ℝ, 0 < L → ∃ᶠ i in l,
      L < V i ∧ L < (f i).P/(2*((f i).t+1)) ∧
      (f i).t ≤ c*log (V i) ∧ (f i).cost ≤ C*V i^n) :
    1/c ≤ m := by
  refine threshold (n := n) ⟨C,hC,?_⟩ u hc hm
  intro L hL
  apply (ht L hL).mono
  rintro i ⟨hv,hr,hb,hd⟩
  exact ⟨hv,hr,hb,((f i).det.le).trans hd⟩

end HNormalize
end TraceOverlap.Detector

#print axioms TraceOverlap.Detector.Five.toData
#print axioms TraceOverlap.Detector.Five.cold_law
#print axioms TraceOverlap.Detector.Five.gap
