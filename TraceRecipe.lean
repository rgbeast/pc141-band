module

public import HeatCount

@[expose] public section

/-!
# Real trace readings for polynomials in two spectral variables

Each expression acts on a table of products of thermal traces.
The multiplication rule composes the two shift operators. This avoids
a choice of ordering for a list of possibly cancelling monomials.
-/

open Finset
noncomputable section
namespace TraceOverlap.Band

inductive Recipe where
  | scalar (c : ℝ)
  | left
  | right
  | plus (p q : Recipe)
  | times (p q : Recipe)

namespace Recipe

noncomputable def value : Recipe → ℝ → ℝ → ℝ
  | scalar c, _, _ => c
  | left, x, _ => x
  | right, _, y => y
  | plus p q, x, y => p.value x y + q.value x y
  | times p q, x, y => p.value x y * q.value x y

noncomputable def degree : Recipe → ℕ
  | scalar _ => 0
  | left => 1
  | right => 1
  | plus p q => max p.degree q.degree
  | times p q => p.degree + q.degree

abbrev Table := ℕ → ℕ → ℝ

noncomputable def read : Recipe → Table → Table
  | scalar c, z, a, b => c * z a b
  | left, z, a, b => z (a+1) b
  | right, z, a, b => z a (b+1)
  | plus p q, z, a, b => p.read z a b + q.read z a b
  | times p q, z, a, b => p.read (q.read z) a b

/-- Values at larger times cannot change a reading of a given degree. -/
theorem restrict (p : Recipe) (M N : Table) (a b : ℕ)
    (h : ∀ i j, i+j ≤ a+b+p.degree → M i j = N i j) :
    p.read M a b = p.read N a b := by
  induction p generalizing M N a b with
  | scalar c => simp only [read, h a b (Nat.le_add_right ..)]
  | left => exact h (a+1) b (by simp only [degree]; omega)
  | right => exact h a (b+1) (by simp only [degree]; omega)
  | plus p q hp hq =>
    simp only [read]
    rw [hp M N a b, hq M N a b] <;>
      intro i j w <;> apply h <;> simp only [degree] <;> omega
  | times p q hp hq =>
    apply hp
    intro i j w
    apply hq
    intro u v hu
    apply h
    simp only [degree]
    omega

variable {I : Type*}

/-- The original thermal table can include a sector mask in W. -/
def Moments (X Y W : I → ℝ) (T : Table) :=
  ∀ a b, HasSum (fun i => W i * X i^a * Y i^b) (T a b)

theorem apply_weights (p : Recipe) (X Y W : I → ℝ) (T : Table)
    (h : Moments X Y W T) :
    Moments X Y (fun i => W i * p.value (X i) (Y i)) (p.read T) := by
  induction p generalizing W T with
  | scalar c =>
    intro a b
    refine ((h a b).mul_left c).congr_fun fun i => ?_
    simp only [value]
    ring
  | left =>
    intro a b
    refine (h (a+1) b).congr_fun fun i => ?_
    simp only [value,pow_succ]
    ring
  | right =>
    intro a b
    refine (h a (b+1)).congr_fun fun i => ?_
    simp only [value,pow_succ]
    ring
  | plus p q hp hq =>
    intro a b
    refine ((hp W T h a b).add (hq W T h a b)).congr_fun fun i => ?_
    simp only [value]
    ring
  | times p q hp hq =>
    intro a b
    refine (hp _ _ (hq W T h) a b).congr_fun fun i => ?_
    simp only [value]
    ring

theorem total (p : Recipe) (X Y W : I → ℝ) (T : Table) (h : Moments X Y W T) :
    HasSum (fun i => W i * p.value (X i) (Y i)) (p.read T 0 0) := by
  simpa only [pow_zero,mul_one] using p.apply_weights X Y W T h 0 0

noncomputable def power (p : Recipe) : ℕ → Recipe
  | 0 => scalar 1
  | n+1 => times (power p n) p

noncomputable def addList (p : ℕ → Recipe) : ℕ → Recipe
  | 0 => scalar 0
  | n+1 => plus (addList p n) (p n)

@[simp] theorem value_power (p : Recipe) (n : ℕ) (x y : ℝ) :
    (p.power n).value x y = p.value x y ^ n := by
  induction n <;> simp [power,value,pow_succ, *]

@[simp] theorem degree_power (p : Recipe) (n : ℕ) :
    (p.power n).degree = n*p.degree := by
  induction n <;> simp [power,degree,Nat.succ_mul, *]

@[simp] theorem value_addList (p : ℕ → Recipe) (n : ℕ) (x y : ℝ) :
    (addList p n).value x y = ∑ i ∈ range n, (p i).value x y := by
  induction n <;> simp [addList,value,sum_range_succ, *]

theorem degree_addList (p : ℕ → Recipe) (n d : ℕ)
    (hh : ∀ i, i < n → (p i).degree ≤ d) : (addList p n).degree ≤ d := by
  induction n with
  | zero => simp [addList,degree]
  | succ n ih =>
    rw [addList,degree]
    exact max_le (ih fun i hi => hh i (by omega)) (hh n (Nat.lt_succ_self n))

end Recipe
end TraceOverlap.Band

#print axioms TraceOverlap.Band.Recipe.restrict
#print axioms TraceOverlap.Band.Recipe.total
#print axioms TraceOverlap.Band.Recipe.degree_addList
