module

public import FromTraces

@[expose] public section

/-!
# Removing all equal-energy pairs exactly

A normalized square makes the error depend on the dispersion within
classes. The comparison cost in a fixed enlarged interval is uniform
in the step size and in the cold normalization.
-/

noncomputable section
namespace TraceOverlap.Band
open Real

namespace Window
variable (w : Window)

def base := exp (-2) * exp (-w.u) * w.a
def gain := (w.u / w.base)^2
def scale := w.base * w.η

lemma base_pos : 0 < w.base :=
  mul_pos (mul_pos (exp_pos _) (exp_pos _)) w.limits.1

lemma scale_pos : 0 < w.scale := mul_pos w.base_pos w.time

def contrast :=
  Recipe.times (.scalar (1/w.scale^2))
    ((Recipe.plus .left (.times (.scalar (-1)) .right)).power 2)

theorem contrast_value (x y : ℝ) :
    w.contrast.value x y = ((x-y)/w.scale)^2 := by
  simp only [contrast,Recipe.value,Recipe.value_power,div_pow]
  ring

theorem contrast_zero (x : ℝ) : w.contrast.value x x = 0 := by
  rw [w.contrast_value,sub_self,zero_div,zero_pow (by decide : 2 ≠ 0)]

theorem contrast_low {β e f : ℝ} (hx : exp (-2) ≤ w.x β e) (ha : w.a < f-e) :
    1 ≤ w.contrast.value (w.x β e) (w.x β f) := by
  have h₁ := w.slope w.limits.1 (w.interval.trans w.gapR).le
  have h₀ : w.q 0 = 1 := by simp [q]
  rw [h₀, sub_zero] at h₁
  have h₂ := h₁.trans (sub_le_sub_left (w.q_mono ha.le) 1)
  have h₃ := mul_le_mul hx h₂ (mul_nonneg
    (mul_nonneg (exp_pos _).le w.time.le) w.limits.1.le) (w.x_pos _ _).le
  rw [contrast_value,w.x_ratio β e f]
  apply one_le_pow₀
  rw [one_le_div w.scale_pos]
  unfold scale base
  linarith only [h₃]

theorem contrast_high {β e f : ℝ} (hx : w.x β e ≤ 1)
    (hl : w.l < f-e) (hu : f-e < w.u) :
    w.contrast.value (w.x β e) (w.x β f) ≤ w.gain := by
  have h₁ := w.q_one (w.positive.trans hl.le)
  have h₂ := add_one_le_exp (-w.η*(f-e))
  have h₃ := mul_le_mul_of_nonneg_left hu.le w.time.le
  have h₄ : 1-w.q (f-e) ≤ w.u*w.η := by unfold q; linarith only [h₂,h₃]
  have h₅ := sub_nonneg.mpr h₁
  have h₆ := mul_le_of_le_one_left h₅ hx
  have h₇ := mul_nonneg (w.x_pos β e).le h₅
  rw [contrast_value,w.x_ratio β e f,gain]
  apply pow_le_pow_left₀ (div_nonneg (by linarith only [h₇]) w.scale_pos.le)
  rw [div_le_div_iff₀ w.scale_pos w.base_pos]
  unfold scale
  linarith only [mul_le_mul_of_nonneg_right (h₆.trans h₄) w.base_pos.le]

def corrected (n : ℕ) := Recipe.times w.contrast (w.gate n)

theorem corrected_degree (n : ℕ) : (w.corrected n).degree ≤ 2+4*n := by
  have h : w.contrast.degree = 2 := by
    simp only [contrast,Recipe.degree,Recipe.degree_power]
    decide
  rw [corrected,Recipe.degree,h]
  exact Nat.add_le_add_left (w.gate_degree n) 2

/-- The dispersion is the same-class three-time determinant. -/
theorem three (T : Recipe.Table) :
    w.contrast.read T 0 0 =
      (T 2 0 - 2*T 1 1 + T 0 2) / w.scale^2 := by
  simp only [contrast,Recipe.power,Recipe.read]
  norm_num
  ring

end Window
end TraceOverlap.Band

#print axioms TraceOverlap.Band.Window.contrast_zero
#print axioms TraceOverlap.Band.Window.contrast_low
#print axioms TraceOverlap.Band.Window.contrast_high
#print axioms TraceOverlap.Band.Window.corrected_degree
#print axioms TraceOverlap.Band.Window.three
