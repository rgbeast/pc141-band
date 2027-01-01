module

public import TraceRecipe

@[expose] public section

/-!
# A positive polynomial with one small tail

A sum of the upper half of the binomial expansion is used directly
on each of two linear forms in the spectral variables. No independence
hypothesis on states or fields enters this estimate.
-/

noncomputable section
namespace TraceOverlap.Band
open Finset Real

section Tail

variable {p q z δ : ℝ} {n k : ℕ}

def atom (p q : ℝ) (n k : ℕ) := p^k*q^(2*n-k)*(↑((2*n).choose k):ℝ)

def pick (p q : ℝ) (n : ℕ) :=
  ∑ k ∈ range (2*n+1), if n ≤ k then atom p q n k else 0

def rest (p q : ℝ) (n : ℕ) :=
  ∑ k ∈ range (2*n+1), if n ≤ k then 0 else atom p q n k

theorem split_sum (p q : ℝ) (n : ℕ) :
    pick p q n + rest p q n = (p+q)^(2*n) := by
  rw [pick,rest,← sum_add_distrib,add_pow]
  apply sum_congr rfl
  intro i _
  by_cases h : n ≤ i <;> simp only [h,ite_true,ite_false,add_zero,zero_add,atom]

theorem pick_nn (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ) : 0 ≤ pick p q n := by
  apply sum_nonneg
  intro i _
  split
  · unfold atom
    positivity
  · exact le_rfl

theorem rest_nn (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ) : 0 ≤ rest p q n := by
  apply sum_nonneg
  intro i _
  split
  · exact le_rfl
  · unfold atom
    positivity

theorem one_tail (hp : 0 ≤ p) (hh : p ≤ q) (hk : n ≤ k) (hl : k ≤ 2*n) :
    p^k*q^(2*n-k) ≤ (p*q)^n := by
  have hq := hp.trans hh
  have h₁ : p^k = p^n*p^(k-n) := by rw [← pow_add,Nat.add_sub_of_le hk]
  rw [h₁,mul_assoc,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h₂ : k-n+(2*n-k) = n := by omega
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hh (k-n))
    (pow_nonneg hq (2*n-k))).trans_eq (by rw [← pow_add,h₂])

theorem rate (p q : ℝ) (n : ℕ) :
    ∑ k ∈ range (2*n+1), (p*q)^n * (↑((2*n).choose k):ℝ) = (4*p*q)^n := by
  have h := add_pow (1:ℝ) 1 (2*n)
  simp only [one_pow,mul_one,one_mul] at h
  rw [← mul_sum,← h,pow_mul,← mul_pow]
  congr 1
  ring

theorem small_pick (hp : 0 ≤ p) (hh : p ≤ q) (n : ℕ) :
    pick p q n ≤ (4*p*q)^n := by
  rw [pick,← rate]
  apply sum_le_sum
  intro k hk
  have hq := hp.trans hh
  split
  next h =>
    exact mul_le_mul_of_nonneg_right (one_tail hp hh h (by have := mem_range.mp hk; omega))
      (Nat.cast_nonneg _)
  · positivity

theorem small_rest (hq : 0 ≤ q) (hh : q ≤ p) (n : ℕ) :
    rest p q n ≤ (4*p*q)^n := by
  rw [rest,← rate]
  apply sum_le_sum
  intro k _
  have hp := hq.trans hh
  split
  · positivity
  next h =>
    have ht := one_tail (k := 2*n-k) (n := n) hq hh (by omega) (by omega)
    rw [show 2*n-(2*n-k) = k by omega,mul_comm (q^_),mul_comm q] at ht
    exact mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)

def pos (z : ℝ) := (1+z)/2
def neg (z : ℝ) := (1-z)/2
def step (z : ℝ) (n : ℕ) := pick (pos z) (neg z) n
def error (δ : ℝ) (n : ℕ) := exp (-(n:ℝ)*δ^2)

lemma pos_nn (hz : -1 ≤ z) : 0 ≤ pos z := by unfold pos; linarith
lemma neg_nn (hz : z ≤ 1) : 0 ≤ neg z := by unfold neg; linarith

theorem complementary (z : ℝ) (n : ℕ) :
    step z n + rest (pos z) (neg z) n = 1 := by
  rw [step, split_sum, show pos z + neg z = 1 by unfold pos neg; ring,one_pow]

theorem step_unit (hl : -1 ≤ z) (hr : z ≤ 1) (n : ℕ) : 0 ≤ step z n ∧ step z n ≤ 1 := by
  have h := rest_nn (pos_nn hl) (neg_nn hr) n
  exact ⟨pick_nn (pos_nn hl) (neg_nn hr) n,by linarith only [h,complementary z n]⟩

theorem rate_le (hl : -1 ≤ z) (hr : z ≤ 1) (h : δ^2 ≤ z^2) (n : ℕ) :
    (4*pos z*neg z)^n ≤ error δ n := by
  have h₁ : 4*pos z*neg z ≤ exp (-δ^2) := by
    unfold pos neg
    linarith only [h,add_one_le_exp (-δ^2)]
  have hp := pos_nn hl
  have hq := neg_nn hr
  refine (pow_le_pow_left₀ (by positivity) h₁ n).trans_eq ?_
  rw [← exp_nat_mul,error]
  congr 1
  ring

theorem reject (hl : -1 ≤ z) (hr : z ≤ 1) (hd : 0 ≤ δ)
    (h : z ≤ -δ) (n : ℕ) : step z n ≤ error δ n := by
  have hp : pos z ≤ neg z := by unfold pos neg; linarith
  have he : δ^2 ≤ z^2 := by
    simpa using pow_le_pow_left₀ hd (show δ ≤ -z by linarith) 2
  exact (small_pick (pos_nn hl) hp n).trans (rate_le hl hr he n)

theorem accept (hl : -1 ≤ z) (hr : z ≤ 1) (hd : 0 ≤ δ)
    (h : δ ≤ z) (n : ℕ) : 1-error δ n ≤ step z n := by
  have hp : neg z ≤ pos z := by unfold pos neg; linarith
  have h₁ := (small_rest (neg_nn hr) hp n).trans
    (rate_le hl hr (pow_le_pow_left₀ hd h 2) n)
  linarith only [h₁,complementary z n]

end Tail

namespace Recipe

def invert (p : Recipe) := plus (scalar 1) (times (scalar (-1)) p)
def chance (p : Recipe) := times (scalar (1/2)) (plus (scalar 1) p)
def win (p : Recipe) (n : ℕ) :=
  addList (fun k => if n ≤ k then
    times (times (power (chance p) k) (power (chance p).invert (2*n-k)))
      (scalar (↑((2*n).choose k):ℝ)) else scalar 0) (2*n+1)

theorem win_value (p : Recipe) (n : ℕ) (x y : ℝ) :
    (win p n).value x y = step (p.value x y) n := by
  have ha : (chance p).value x y = pos (p.value x y) := by
    simp only [chance,value,pos]; ring
  have hb : (chance p).invert.value x y = neg (p.value x y) := by
    simp only [invert,value,ha,pos,neg]; ring
  rw [win,value_addList,step,pick]
  apply sum_congr rfl
  intro k _
  by_cases h : n ≤ k <;> simp [h,value,ha,hb,atom]

theorem win_degree (p : Recipe) (n : ℕ) :
    (win p n).degree ≤ 2*n*p.degree := by
  apply degree_addList
  intro k hk
  split
  · simp only [degree,degree_power,chance,invert,zero_add,zero_max,add_zero]
    rw [← Nat.add_mul,Nat.add_sub_of_le (by omega)]
  · simp [degree]

end Recipe

end TraceOverlap.Band

#print axioms TraceOverlap.Band.accept
#print axioms TraceOverlap.Band.reject
#print axioms TraceOverlap.Band.Recipe.win_value
#print axioms TraceOverlap.Band.Recipe.win_degree
