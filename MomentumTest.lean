module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Momentum sector tests for the Wilson trajectory

The finite
momentum and weight inequalities are proved here. The analytic packet estimate,
the input from the continuum shell measure and the upper tests are hypotheses.
-/

open Set Filter Topology Real
noncomputable section
namespace TraceOverlap.Packets

/-! ## 1. Fourier row and column bounds -/

section PtMatrix

open Finset

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq G]
    {p : I → G} {M : I → I → ℝ} {K V : ℝ}

def sector (p : I → G) (M : I → I → ℝ) (i : I) (q : G) :=
  ∑ j, if p j = q then M i j else 0

def Bill (p : I → G) (M : I → I → ℝ) (V K : ℝ) :=
  V * (∑ i, ∑ q, sector p M i q ^ 2) ≤ K^2

theorem Bill.shrink (h : Bill p M V K) (hv : 0 ≤ V)
    {m : I → I → ℝ} (hm : ∀ i j, 0 ≤ m i j) (hd : ∀ i j, m i j ≤ M i j) :
    Bill p m V K := by
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) hv) h
  intro i _
  apply sum_le_sum
  intro k _
  apply pow_le_pow_left₀
  · exact sum_nonneg (fun j _ => ite_nonneg (hm i j) le_rfl)
  · apply sum_le_sum
    intro j _
    split
    · exact hd i j
    · exact le_rfl

theorem Bill.fourier [AddCommGroup G] (v : V = Fintype.card G) (hv : 0 < V)
    (hq : ∀ k : G, V^2 * (∑ i, sector p M i (k + p i) ^ 2) ≤ K^2) :
    Bill p M V K := by
  have h := sum_le_sum (s := univ) (fun k _ => hq k)
  rw [← mul_sum, sum_comm, sum_const, card_univ, nsmul_eq_mul, ← v] at h
  have he (i : I) : ∑ k, sector p M i (k+p i) ^ 2 = ∑ k, sector p M i k ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (p i)) (fun k => sector p M i k ^ 2)
  simp_rw [he] at h
  exact (mul_le_mul_iff_right₀ hv).mp (by rw [← mul_assoc, ← sq]; exact h)

def signal (x : I → ℝ) (M : I → I → ℝ) := ∑ i, ∑ j, x i * M i j

theorem signal.equal (x : I → ℝ) (M : I → I → ℝ)
    (H : I → Finset G) (hs : ∀ i j, p j ∉ H i → M i j = 0) :
    signal x M = ∑ i, ∑ k, (if k ∈ H i then x i else 0) * sector p M i k := by
  apply sum_congr rfl
  intro i _
  simp only [sector,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases h : p j ∈ H i
  · simp [mul_ite, h]
  · simp [hs i j h]

theorem Bill.count (h : Bill p M V K) (hv : 0 ≤ V) (x : I → ℝ)
    (H : I → Finset G) (hs : ∀ i j, p j ∉ H i → M i j = 0) :
    V * signal x M ^ 2 ≤ K^2 * ∑ i, x i ^ 2 * (H i).card := by
  have hh := sum_mul_sq_le_sq_mul_sq ((Finset.univ : Finset I) ×ˢ (Finset.univ : Finset G))
    (fun y : I × G => if y.2 ∈ H y.1 then x y.1 else 0)
    (fun y => sector p M y.1 y.2)
  simp only [sum_product] at hh
  rw [← signal.equal x M H hs] at hh
  have he (i : I) : ∑ k : G, (if k ∈ H i then x i else 0)^2 =
      x i ^ 2 * (H i).card := by
    simp [ite_pow, sum_ite_mem, mul_comm]
  simp_rw [he] at hh
  refine (mul_le_mul_of_nonneg_left hh hv).trans ?_
  rw [mul_comm (∑ i, x i ^ 2 * (H i).card), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (sum_nonneg (fun i _ => by positivity))

theorem Bill.all (h : Bill p M V K) (hv : 0 < V) (v : V = Fintype.card G) (x : I → ℝ) :
    signal x M ^ 2 ≤ K^2 * ∑ i, x i ^ 2 := by
  have he := h.count hv.le x (fun _ => Finset.univ) (by simp)
  rw [← sum_mul, Finset.card_univ, ← v, ← mul_assoc, mul_comm _ V] at he
  exact (mul_le_mul_iff_right₀ hv).mp he

theorem Bill.fixed (h : Bill p M V K) (hv : 0 ≤ V) (x : I → ℝ)
    (T : Finset G) (hs : ∀ i j, p j ∉ T → M i j = 0) :
    V * signal x M ^ 2 ≤ K^2 * (∑ i, x i ^ 2) * T.card := by
  rw [mul_assoc, sum_mul]
  exact h.count hv x (fun _ => T) hs

theorem signal_le {m : I → I → ℝ} {x : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hm : ∀ i j, m i j ≤ M i j) : signal x m ≤ signal x M :=
  sum_le_sum (fun i _ => sum_le_sum (fun j _ =>
    mul_le_mul_of_nonneg_left (hm i j) (hx i)))

theorem signal_nonneg {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) (hm : ∀ i j, 0 ≤ M i j) :
    0 ≤ signal x M :=
  sum_nonneg (fun i _ => sum_nonneg (fun j _ => mul_nonneg (hx i) (hm i j)))

end PtMatrix

/-! ## 2. Exact tilt and comparison on two index sets -/

section PtTilt

open Finset

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq G]
    {p : I → G} {M : I → I → ℝ} {K V : ℝ}

def flip (M : I → I → ℝ) (i j : I) := M j i
def missing (p : I → G) (T : Finset G) (x : I → ℝ) (i : I) :=
  if p i ∈ T then 0 else x i

def exclude (p : I → G) (T : Finset G) (x : I → ℝ) :=
  ∑ i, (missing p T x i)^2

def keep (p : I → G) (S T : Finset G) (M : I → I → ℝ) (i j : I) :=
  if p i ∈ S ∧ p j ∉ T then M i j else 0

structure Weights (x l r : I → ℝ) (M : I → I → ℝ) (D : ℝ) : Prop where
  init (i : I) : 0 ≤ x i
  long (i : I) : 0 ≤ l i
  hot (j : I) : 0 ≤ r j
  norm : ∑ i, x i ^ 2 ≤ 1
  other : ∑ i, l i ^ 2 ≤ 1
  pos : 0 ≤ D
  tilt (i j : I) : M i j ≠ 0 → x i ^ 2 ≤ D * (l i * r j)

variable {x l r : I → ℝ} {D : ℝ}

theorem weighted (hx : ∀ i, 0 ≤ x i) (hl : ∀ i, 0 ≤ l i) (hr : ∀ i, 0 ≤ r i)
    (hd : 0 ≤ D) (ht : ∀ i j, M i j ≠ 0 → x i ^ 2 ≤ D * (l i * r j))
    (hn : ∀ i j, 0 ≤ M i j) :
    signal x M ^ 2 ≤ D * (signal l M * signal r (flip M)) := by
  have he : signal x M ≤ ∑ i, ∑ j, √(l i * M i j) * √(D * (r j * M i j)) := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    have hi := hl i
    have hj := hr j
    have hk := hn i j
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
    by_cases h0 : M i j = 0
    · simp [h0]
    exact (mul_le_mul_of_nonneg_right (ht i j h0)
      (sq_nonneg (M i j))).trans (by apply le_of_eq; ring)
  have hh := sum_mul_sq_le_sq_mul_sq ((Finset.univ : Finset I) ×ˢ (Finset.univ : Finset I))
    (fun y => √(l y.1 * M y.1 y.2)) (fun y => √(D * (r y.2 * M y.1 y.2)))
  simp only [sum_product] at hh
  have e1 (i j : I) : √(l i * M i j) ^ 2 = l i * M i j :=
    sq_sqrt (mul_nonneg (hl i) (hn i j))
  have e2 (i j : I) : √(D * (r j * M i j)) ^ 2 = D * (r j * M i j) :=
    sq_sqrt (mul_nonneg hd (mul_nonneg (hr j) (hn i j)))
  simp_rw [e1, e2] at hh
  refine ((pow_le_pow_left₀ (signal_nonneg hx hn) he 2).trans hh).trans ?_
  simp only [← mul_sum]
  rw [sum_comm (f := fun i j => r j * M i j)]
  unfold signal flip
  simp only [← mul_sum]
  exact le_of_eq (by ring)

theorem Weights.mean (h : Weights x l r M D) (hn : ∀ i j, 0 ≤ M i j) :
    signal x M ^ 2 ≤ D * (signal l M * signal r (flip M)) :=
  weighted h.init h.long h.hot h.pos h.tilt hn

omit [Fintype G] in
theorem Weights.reduce (h : Weights x l r M D) (S T : Finset G) :
    Weights x l (missing p T r) (keep p S T M) D := by
  refine ⟨h.init,h.long,?_,h.norm,h.other,h.pos,?_⟩
  · exact fun j => ite_nonneg le_rfl (h.hot j)
  · intro i j h0
    simp only [keep, ne_eq, ite_eq_right_iff, not_forall] at h0
    obtain ⟨⟨_,ht⟩,hn⟩ := h0
    simpa [missing,ht] using h.tilt i j hn

theorem Weights.sharp (h : Weights x l r M D) (hn : ∀ i j, 0 ≤ M i j)
    (hv : 0 < V) (v : V = Fintype.card G) (a : Bill p M V K) (b : Bill p (flip M) V K)
    (S T : Finset G) :
    V * signal x (keep p S T M) ^ 4 ≤ D^2 * K^4 * S.card * exclude p T r := by
  let m := keep p S T M
  have hh (i j : I) : 0 ≤ m i j := ite_nonneg (hn i j) le_rfl
  have hd (i j : I) : m i j ≤ M i j := by
    unfold m keep
    split
    · exact le_rfl
    · exact hn i j
  have H := h.reduce (p := p) S T
  have h1 := ((a.shrink hv.le hh hd).all hv v l).trans
      (mul_le_of_le_one_right (sq_nonneg _) h.other)
  have h2 := (b.shrink hv.le (m := flip m) (fun i j => hh j i) (fun i j => hd j i)).fixed
    hv.le (missing p T r) S (by intro i j hj; simp [flip,m,keep,hj])
  change V * signal x m ^ 4 ≤ _
  have hl := pow_le_pow_left₀ (sq_nonneg _) (H.mean hh) 2
  rw [← pow_mul, mul_pow, mul_pow] at hl
  have ht := mul_le_mul h1 h2 (by positivity) (sq_nonneg _)
  calc
    _ ≤ V * (D^2 * (signal l m^2 * signal (missing p T r) (flip m)^2)) :=
      mul_le_mul_of_nonneg_left hl hv.le
    _ = D^2 * (signal l m^2 * (V * signal (missing p T r) (flip m)^2)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans
      (by unfold exclude; apply le_of_eq; ring)

end PtTilt

/-! ## 3. Selecting initial and destination momenta -/

section PtSelect

open Finset

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq G]
    {p : I → G} {M : I → I → ℝ} {K V : ℝ}

def removed (p : I → G) (T : Finset G) (M : I → I → ℝ) (i j : I) :=
  if p j ∈ T then M i j else 0

variable {x l r : I → ℝ} {D c : ℝ}

omit [Fintype G] in
theorem signal_erase (S T : Finset G) (hx : ∀ i, 0 ≤ x i) (hn : ∀ i j, 0 ≤ M i j) :
    signal x M ≤ signal x (keep p S T M) + signal (missing p S x) M +
      signal x (removed p T M) := by
  simp only [signal, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  by_cases hs : p i ∈ S <;> by_cases ht : p j ∈ T <;>
    simp [keep, missing, removed, hs, ht, mul_nonneg (hx i) (hn i j)]

theorem Bill.erase (a : Bill p M V K) (hv : 0 < V)
    (hn : ∀ i j, 0 ≤ M i j) (hx : ∑ i, x i ^ 2 ≤ 1) (T : Finset G) :
    V * signal x (removed p T M) ^ 2 ≤ K^2 * T.card := by
  have h (i j : I) : 0 ≤ removed p T M i j := ite_nonneg (hn i j) le_rfl
  have hm (i j : I) : removed p T M i j ≤ M i j := by
    unfold removed
    split
    · exact le_rfl
    · exact hn i j
  refine ((a.shrink hv.le h hm).fixed hv.le x T (by intro i j hj; simp [removed,hj])).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) hx) (by positivity)

structure Table (p : I → G) (M : I → I → ℝ) (V K : ℝ) : Prop where
  size : V = Fintype.card G
  pos : 0 < V
  nn (i j : I) : 0 ≤ M i j
  rows : Bill p M V K
  cols : Bill p (flip M) V K

theorem Table.select (h : Table p M V K) (hx : ∀ i, 0 ≤ x i)
    (hx' : ∑ i, x i ^ 2 ≤ 1) (hc : 0 < c) (he : c ≤ signal x M)
    {S T : Finset G} (hs : K^2 * exclude p S x ≤ (c/4)^2)
    (ht : K^2 * T.card ≤ V * (c/4)^2) :
    c/2 ≤ signal x (keep p S T M) := by
  have h1 := le_of_sq_le_sq ((h.rows.all h.pos h.size (missing p S x)).trans hs)
    (by positivity)
  have h2 := le_of_sq_le_sq ((mul_le_mul_iff_right₀ h.pos).mp
    ((h.rows.erase h.pos h.nn hx' T).trans ht)) (by positivity)
  linarith only [signal_erase (p := p) S T hx h.nn,h1,h2,he]

theorem Table.bound (h : Table p M V K) (w : Weights x l r M D)
    (hc : 0 < c) (he : c ≤ signal x M)
    {S T : Finset G} (hs : K^2 * exclude p S x ≤ (c/4)^2)
    (ht : K^2 * T.card ≤ V * (c/4)^2) :
    V * (c/2)^4 ≤ D^2 * K^4 * S.card * exclude p T r :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (h.select w.init w.norm hc he hs ht) 4) h.pos.le).trans
    (w.sharp h.nn h.pos h.size h.rows h.cols S T)

end PtSelect

/-! ## 4. A ratio of unmarked thermal integrals -/

section PtLaw

open Finset

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq G]
    {p : I → G} {M : I → I → ℝ} {K V : ℝ}

/-- Logs of the normalizing traces at P and 2P - s may be chosen
before restricting the list of eigenvectors to any finite set. -/
def root (P U : ℝ) (E : I → ℝ) (i : I) := exp ((-P * E i - U)/2)

def Outside (p : I → G) (T : Finset G) (s U B : ℝ) (E : I → ℝ) :=
  exclude p T (root s (2*U-B) E)

variable {E : I → ℝ} {P s U B b c : ℝ}

omit [Fintype I] in
theorem tilt (i j : I) :
    root P U E i ^ 2 = exp (s*(E j-E i)/2) *
      (root (2*P-s) B E i * root s (2*U-B) E j) := by
  simp only [root, sq, ← exp_add]
  congr 1
  ring

omit [Fintype G] in
theorem outside_ge (p : I → G) (T : Finset G)
    (hn : ∑ i, root (2*P-s) B E i ^ 2 ≤ 1) :
    (exclude p T (root P U E))^2 ≤ Outside p T s U B E := by
  have he (i : I) :
      missing p T (root P U E) i ^ 2 =
        root (2*P-s) B E i * missing p T (root s (2*U-B) E) i := by
    by_cases ht : p i ∈ T
    · simp [missing,ht]
    simpa only [missing,ht, ite_false,sub_self,mul_zero,zero_div,exp_zero,one_mul]
       using (tilt (P := P) (s := s) (B := B) (U := U) (E := E) i i)
  unfold exclude
  simp_rw [he]
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_of_le_one_left (sum_nonneg (fun i _ => sq_nonneg _)) hn)

theorem thermal (hs : 0 ≤ s)
    (hu : ∑ i, root P U E i ^ 2 ≤ 1)
    (hn : ∑ i, root (2*P-s) B E i ^ 2 ≤ 1)
    (hm : ∀ i j, M i j ≠ 0 → E j-E i ≤ b) :
    Weights (root P U E) (root (2*P-s) B E) (root s (2*U-B) E) M (exp (s*b/2)) := by
  refine ⟨fun _ => (exp_pos _).le,fun _ => (exp_pos _).le,fun _ => (exp_pos _).le,
    hu,hn,(exp_pos _).le,?_⟩
  intro i j h0
  rw [tilt (s := s) (B := B) i j]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (exp_pos _).le (exp_pos _).le)
  exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left (hm i j h0) hs])

theorem Table.momentum (h : Table p M V K) (hs : 0 ≤ s)
    (hu : ∑ i, root P U E i ^ 2 ≤ 1)
    (hn : ∑ i, root (2*P-s) B E i ^ 2 ≤ 1)
    (hm : ∀ i j, M i j ≠ 0 → E j-E i ≤ b) (hc : 0 < c) (he : c ≤ signal (root P U E) M)
    {S T : Finset G} (hS : K^2 * exclude p S (root P U E) ≤ (c/4)^2)
    (ht : K^2 * T.card ≤ V * (c/4)^2) :
    V * (c/2)^4 ≤ exp (s*b) * K^4 * S.card * Outside p T s U B E := by
  have hl := h.bound (thermal hs hu hn hm) hc he hS ht
  rw [sq (exp _), ← exp_add,add_halves] at hl
  exact hl

theorem Table.alternative (h : Table p M V K) (hs : 0 ≤ s)
    (hu : ∑ i, root P U E i ^ 2 ≤ 1)
    (hn : ∑ i, root (2*P-s) B E i ^ 2 ≤ 1)
    (hm : ∀ i j, M i j ≠ 0 → E j-E i ≤ b) (hc : 0 < c) (he : c ≤ signal (root P U E) M)
    {T : Finset G} (ht : K^2 * T.card ≤ V * (c/4)^2) :
    (c/4)^4 ≤ K^4 * Outside p T s U B E ∨
    V * (c/2)^4 ≤ exp (s*b) * K^4 * T.card * Outside p T s U B E := by
  by_cases hh : K^2 * exclude p T (root P U E) ≤ (c/4)^2
  · exact Or.inr (h.momentum hs hu hn hm hc he hh ht)
  left
  have hl := pow_le_pow_left₀ (sq_nonneg _) (le_of_not_ge hh) 2
  rw [mul_pow, ← pow_mul, ← pow_mul] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left (outside_ge p T hn) (show 0 ≤ K^4 by positivity))

end PtLaw

/-! ## 5. The number of sectors reached by one source -/

section PtLevels

open Finset

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq G]
    {p : I → G} {M : I → I → ℝ} {K V : ℝ}
variable {x : I → ℝ} {E : I → ℝ} {a b c r s : ℝ}

def levels (E : I → ℝ) (a b : ℝ) (i : I) : Finset I :=
  Finset.univ.filter fun j => a < E j-E i ∧ E j-E i < b

def reach (p : I → G) (E : I → ℝ) (a b : ℝ) (i : I) :=
  (levels E a b i).image p

omit [Fintype G] in
theorem mem_reach (p : I → G) {i j : I} (h : a < E j-E i ∧ E j-E i < b) :
    p j ∈ reach p E a b i :=
  mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ j,h⟩,rfl⟩

/-- The probabilities x_i² need not be renormalized on the finite set. -/
theorem Table.reach (h : Table p M V K)
    (hm : ∀ i j, M i j ≠ 0 → a < E j-E i ∧ E j-E i < b)
    (hc : 0 < c) (he : c ≤ signal x M) :
    V * c^2 ≤ K^2 * ∑ i, x i ^ 2 * (Packets.reach p E a b i).card := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le he 2) h.pos.le).trans
    (h.rows.count h.pos.le x _ ?_)
  exact fun i j h0 => Classical.byContradiction fun ht => h0 (mem_reach p (hm i j ht))

def excited (s : ℝ) (E : I → ℝ) :=
  ∑ j, if 0 < E j then exp (-s * E j) else 0

def tail (E : I → ℝ) (x : I → ℝ) (u : ℝ) :=
  ∑ i, if u < E i then x i ^ 2 else 0

theorem excited_nonneg (s : ℝ) (E : I → ℝ) :
    0 ≤ excited s E :=
  sum_nonneg fun _ _ => ite_nonneg (exp_pos _).le le_rfl

omit [Fintype G] in
theorem reach.upper (p : I → G) (h0 : ∀ i, 0 ≤ E i)
    (ha : 0 ≤ a) (hs : 0 ≤ s) {i : I} (hi : E i ≤ b-r) :
    ((reach p E a r i).card : ℝ) ≤ excited s E * exp (s*b) := by
  have h1 : ((reach p E a r i).card : ℝ) ≤ ((levels E a r i).card : ℝ) := by
    unfold reach
    exact_mod_cast card_image_le
  refine h1.trans ?_
  rw [← nsmul_one, ← sum_const, excited, sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (levels E a r i)) (fun j _ _ =>
      mul_nonneg (ite_nonneg (exp_pos _).le le_rfl) (exp_pos _).le))
  apply sum_le_sum
  intro j hj
  have hh := (mem_filter.mp hj).2
  have hj0 : 0 < E j := by linarith only [h0 i,ha,hh.1]
  have hj1 : 0 ≤ b-E j := by linarith only [hi,hh.2]
  simp only [hj0, ite_true, ← exp_add]
  exact one_le_exp_iff.mpr (by linarith only [mul_nonneg hs hj1])

theorem average (p : I → G) (v : V = Fintype.card G) (h0 : ∀ i, 0 ≤ E i)
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hx : ∑ i, x i ^ 2 ≤ 1) (r b : ℝ) :
    (∑ i, x i ^ 2 * (reach p E a r i).card) ≤
          excited s E * exp (s*b) + V * tail E x (b-r) := by
  have hd := mul_nonneg (excited_nonneg s E) (exp_pos (s*b)).le
  refine le_trans ?_ (add_le_add (mul_le_of_le_one_left hd hx) le_rfl)
  unfold tail
  rw [sum_mul, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split
  next h =>
    refine le_add_of_nonneg_of_le (mul_nonneg (sq_nonneg _) hd) ?_
    rw [mul_comm V, v]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_univ _) (sq_nonneg _)
  next h =>
    rw [mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_left (reach.upper p h0 ha hs (le_of_not_gt h)) (sq_nonneg _)

variable {P U : ℝ}

omit [Fintype I] in
theorem root_sq (E : I → ℝ) (i : I) :
    root P U E i ^ 2 = exp (-P*E i-U) := by
  rw [root, sq, ← exp_add, add_halves]

theorem tail_le (hP : s ≤ P) (hu : 0 ≤ U) (hr : r ≤ b) :
    tail E (root P U E) (b-r) ≤ exp (-((P-s)*(b-r))) * excited s E := by
  unfold tail excited
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have h0 : 0 ≤ exp (-((P-s)*(b-r))) := (exp_pos _).le
  split
  next h =>
    have hi : 0 < E i := by linarith
    simp only [hi,ite_true,root_sq,← exp_add]
    have h1 := mul_nonneg (sub_nonneg.mpr hP) (sub_nonneg.mpr h.le)
    exact exp_le_exp.mpr (by linarith only [hu,h1])
  next _ => exact mul_nonneg h0 (ite_nonneg (exp_pos _).le le_rfl)

theorem total (p : I → G) (v : V = Fintype.card G)
    (hP : s ≤ P) (hu : 0 ≤ U) (hr : r ≤ b)
    (h0 : ∀ i, 0 ≤ E i) (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hx : ∑ i, root P U E i ^ 2 ≤ 1) :
    (∑ i, root P U E i ^ 2 * (reach p E a r i).card) ≤
      excited s E * exp (s*b) * (1+V * exp (-(P*(b-r)+s*r))) := by
  have hv : 0 ≤ V := v.symm ▸ (by positivity : 0 ≤ (Fintype.card G : ℝ))
  refine (average p v h0 ha hs hx r b).trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (tail_le hP hu hr) hv)).trans ?_
  have he : exp (-((P-s)*(b-r))) = exp (s*b)*exp (-(P*(b-r)+s*r)) := by
    rw [← exp_add]
    congr 1
    ring
  rw [he]
  exact le_of_eq (by ring)

theorem Table.activated (h : Table p M V K)
    (hP : s ≤ P) (hu : 0 ≤ U) (hr : r ≤ b)
    (h0 : ∀ i, 0 ≤ E i) (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hx : ∑ i, root P U E i ^ 2 ≤ 1)
    (hm : ∀ i j, M i j ≠ 0 → a < E j-E i ∧ E j-E i < r)
    (hc : 0 < c) (he : c ≤ signal (root P U E) M) :
    V * c^2 ≤ K^2 * (excited s E * exp (s*b) * (1+V * exp (-(P*(b-r)+s*r)))) :=
  (h.reach hm hc he).trans (mul_le_mul_of_nonneg_left
    (total p h.size hP hu hr h0 ha hs hx) (sq_nonneg _))

theorem Table.volume (h : Table p M V K)
    (hP : s ≤ P) (hu : 0 ≤ U) (hr : r ≤ b) (hr' : 0 ≤ r)
    (h0 : ∀ i, 0 ≤ E i) (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hx : ∑ i, root P U E i ^ 2 ≤ 1)
    (hm : ∀ i j, M i j ≠ 0 → a < E j-E i ∧ E j-E i < r)
    (hc : 0 < c) (he : c ≤ signal (root P U E) M) (ht : V ≤ exp (P*(b-r))) :
    V * c^2 * exp (-(s*b)) ≤ 2*K^2 * excited s E := by
  have hh := h.activated hP hu hr h0 ha hs hx hm hc he
  have hd : V * exp (-(P*(b-r)+s*r)) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans ?_
    rw [← exp_add]
    exact exp_le_one_iff.mpr (by linarith only [mul_nonneg hs hr'])
  have ht' : 1+V * exp (-(P*(b-r)+s*r)) ≤ 2 := by linarith only [hd]
  have hz := excited_nonneg s E
  have hw := hh.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ht' (mul_nonneg hz (exp_pos _).le)) (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_right hw (exp_pos _).le).trans ?_
  apply le_of_eq
  rw [exp_neg]
  field_simp

end PtLevels

/-! ## 6. A criterion with excluded momentum sectors -/

section PtThreshold

/-- A finite set witnessing a transition on a possibly countable spectrum.
Y is an upper bound on the unnormalized three-trace cost on the full spectrum.
R bounds the number of sectors removed from that measurement. -/
structure Datum (V s R Y b c K : ℝ) where
  I : Type
  G : Type
  [fin : Fintype I]
  [sectors : Fintype G]
  [dec : DecidableEq G]
  p : I → G
  M : I → I → ℝ
  E : I → ℝ
  P : ℝ
  U : ℝ
  B : ℝ
  T : Finset G
  table : Table p M V K
  time : 0 ≤ s
  init : ∑ i, root P U E i ^ 2 ≤ 1
  long : ∑ i, root (2*P-s) B E i ^ 2 ≤ 1
  support : ∀ i j, M i j ≠ 0 → E j-E i ≤ b
  demand : c ≤ signal (root P U E) M
  count : (T.card : ℝ) ≤ R
  cost : Outside p T s U B E ≤ Y

attribute [local instance] Datum.fin Datum.sectors Datum.dec

variable {V s R Y b c K : ℝ}

theorem Datum.alternative (d : Datum V s R Y b c K) (hc : 0 < c)
    (h : K^2 * R ≤ V * (c/4)^2) :
    (c/4)^4 ≤ K^4*Y ∨ V * (c/2)^4 ≤ K^4 * (exp (s*b) * R * Y) := by
  have hz : 0 ≤ Outside d.p d.T s d.U d.B d.E :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr : 0 ≤ R := (Nat.cast_nonneg _).trans d.count
  have hh := d.table.alternative d.time d.init d.long d.support hc d.demand
    ((mul_le_mul_of_nonneg_left d.count (sq_nonneg _)).trans h)
  rcases hh with ha|ha
  · exact Or.inl (ha.trans (mul_le_mul_of_nonneg_left d.cost (by positivity)))
  right
  exact ha.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left d.count (by positivity)) d.cost hz (by positivity)).trans
    (by apply le_of_eq; ring))

variable {ι : Type*} {l : Filter ι} {v t n y : ι → ℝ} {m δ : ℝ}

/-- At arbitrarily late cutoffs the number of removed sectors is subextensive,
the unscaled cost is small and the cost after multiplication by exp(b t)
per retained momentum fraction is small. -/
def Sparse (l : Filter ι) (v t n y : ι → ℝ) (δ : ℝ) : Prop :=
  ∀ b, 0 < b → b < δ → ∀ ε, 0 < ε →
    ∃ᶠ i in l, n i ≤ v i * ε ∧ y i < ε ∧ exp (t i*b) * n i * y i < v i * ε

def Visible (l : Filter ι) (v t n y : ι → ℝ) (m : ℝ) : Prop :=
  ∀ b, m < b → ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
      ∀ᶠ i in l, Nonempty (Datum (v i) (t i) (n i) (y i) b c K)

theorem gap (hm : 0 ≤ m) (h : Visible l v t n y m) (test : Sparse l v t n y δ) :
    δ ≤ m := by
  by_contra! hs
  obtain ⟨b,hb,hb'⟩ := exists_between hs
  obtain ⟨c,K,hc,hk,hf⟩ := h b hb
  let ε := min ((c/4)^2/K^2) (min ((c/4)^4/K^4) ((c/2)^4/K^4))
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨i,⟨h1,h2,h3⟩,⟨d⟩⟩ :=
    ((test b (hm.trans_lt hb) hb' ε hε).and_eventually hf).exists
  have hi := d.table.pos
  have e1 : ε ≤ (c/4)^2/K^2 := min_le_left _ _
  have e2 : ε ≤ (c/4)^4/K^4 := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : ε ≤ (c/2)^4/K^4 := (min_le_right _ _).trans (min_le_right _ _)
  have ha : K^2 * n i ≤ v i * (c/4)^2 := by
    rw [mul_comm]
    apply (le_div_iff₀ (by positivity : 0 < K^2)).mp
    rw [mul_div_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left e1 hi.le)
  rcases d.alternative hc ha with ht|ht
  · have hu := (lt_div_iff₀ (by positivity : 0 < K^4)).mp (h2.trans_le e2)
    exact (not_lt_of_ge ht) (by rwa [mul_comm] at hu)
  · have hu := h3.trans_le (mul_le_mul_of_nonneg_left e3 hi.le)
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity : 0 < K^4), mul_comm _ (K^4)] at hu
    exact (not_lt_of_ge ht) hu

end PtThreshold

/-! ## 7. Selecting disjoint transitions -/

section PtMatch

open Finset

variable {I : Type*} {x : I → ℝ} {E : I → ℝ}
    {M : I → I → ℝ} {K P U s B b c : ℝ}
    {L : Finset (I × I)}

structure Matching (L : Finset (I × I)) : Prop where
  left : Set.InjOn Prod.fst (L : Set (I × I))
  right : Set.InjOn Prod.snd (L : Set (I × I))

def Covers (x : I → ℝ) (D L : Finset (I × I)) :=
  ∀ e ∈ D, ∃ f ∈ L, e.1 = f.1 ∨ (e.2 = f.2 ∧ x e.1 ≤ x f.1)

theorem greedy (x : I → ℝ) (D : Finset (I × I)) :
    ∃ L ⊆ D, Matching L ∧ Covers x D L := by
  classical
  induction D using Finset.strongInductionOn with
  | _ D step =>
    by_cases h : D.Nonempty
    · obtain ⟨f,hf,hmax⟩ := D.exists_max_image (fun e => x e.1) h
      let Q := D.filter (fun e => e.1 ≠ f.1 ∧ e.2 ≠ f.2)
      have hq : Q ⊆ D := filter_subset _ _
      have hsub : Q ⊂ D := (Finset.ssubset_iff_of_subset hq).mpr ⟨f,hf,by simp [Q]⟩
      obtain ⟨A,ha,hm,hc⟩ := step Q hsub
      have hn (e) (he : e ∈ A) := (mem_filter.mp (ha he)).2
      have hn' : f ∉ (A : Set (I × I)) := fun he => (hn f he).1 rfl
      refine ⟨insert f A,insert_subset hf (ha.trans hq),⟨?_,?_⟩,?_⟩
      · rw [coe_insert, Set.injOn_insert hn']
        exact ⟨hm.left, fun ⟨e,he,heq⟩ => (hn e he).1 heq⟩
      · rw [coe_insert, Set.injOn_insert hn']
        exact ⟨hm.right, fun ⟨e,he,heq⟩ => (hn e he).2 heq⟩
      · intro e he
        by_cases hl : e.1 = f.1
        · exact ⟨f,mem_insert_self _ _,Or.inl hl⟩
        by_cases hr : e.2 = f.2
        · exact ⟨f,mem_insert_self _ _,Or.inr ⟨hr,hmax e he⟩⟩
        obtain ⟨g,hg,hd⟩ := hc e (mem_filter.mpr ⟨he,hl,hr⟩)
        exact ⟨g,mem_insert_of_mem hg,hd⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      exact ⟨∅,Finset.Subset.rfl,⟨by simp,by simp⟩,by simp [Covers]⟩

variable [Fintype I]

def RowNorm (M : I → I → ℝ) (K : ℝ) := ∑ i, (∑ j, M i j)^2 ≤ K^2

def mass (x : I → ℝ) (L : Finset (I × I)) := ∑ e ∈ L, x e.1 ^ 2

theorem sum_of_inj (L : Finset (I × I)) (p : I × I → I)
    (h : Set.InjOn p (L : Set (I × I))) (f : I → ℝ) :
    ∑ e ∈ L, f (p e) ^ 2 ≤ ∑ i, f i ^ 2 := by
  classical
  simpa only [Finset.sum_image h] using
    (sum_le_sum_of_subset_of_nonneg (f := fun i => f i ^ 2) (subset_univ (L.image p))
      (fun _ _ _ => sq_nonneg _))

theorem RowNorm.cost (h : RowNorm M K) (x : I → ℝ)
    (p : I × I → I) (hi : Set.InjOn p (L : Set (I × I))) :
    (∑ e ∈ L, x e.1 * ∑ j, M (p e) j)^2 ≤ mass x L * K^2 :=
  (sum_mul_sq_le_sq_mul_sq L (fun e => x e.1) (fun e => ∑ j, M (p e) j)).trans
    (mul_le_mul_of_nonneg_left ((sum_of_inj L p hi _).trans h)
      (sum_nonneg fun _ _ => sq_nonneg _))

theorem cover_cost [DecidableEq I] (hx : ∀ i, 0 ≤ x i) (h : ∀ i j, 0 ≤ M i j)
    (hc : ∀ i j, M i j ≠ 0 → ∃ f ∈ L, i = f.1 ∨ (j = f.2 ∧ x i ≤ x f.1)) :
    signal x M ≤ (∑ f ∈ L, x f.1 * ∑ j, M f.1 j) +
                  ∑ f ∈ L, x f.1 * ∑ i, M i f.2 := by
  let A (i j : I) (f : I × I) :=
    (if f.1 = i then x f.1 * M i j else 0) + (if f.2 = j then x f.1 * M i j else 0)
  have h0 (i j : I) (f : I × I) : 0 ≤ x f.1 * M i j := mul_nonneg (hx _) (h _ _)
  have h1 (i j : I) (f : I × I) : 0 ≤ A i j f := add_nonneg
    (ite_nonneg (h0 _ _ _) le_rfl) (ite_nonneg (h0 _ _ _) le_rfl)
  have hi (i j : I) : x i * M i j ≤ ∑ f ∈ L, A i j f := by
    by_cases hz : M i j = 0
    · rw [hz, mul_zero]
      exact sum_nonneg (fun _ _ => h1 _ _ _)
    obtain ⟨f,hf,hd⟩ := hc i j hz
    refine le_trans ?_ (single_le_sum (f := A i j) (fun _ _ => h1 _ _ _) hf)
    rcases hd with rfl | ⟨rfl,hx'⟩
    · unfold A
      rw [ite_eq_left rfl]
      exact le_add_of_nonneg_right (ite_nonneg (h0 _ _ _) le_rfl)
    · unfold A
      rw [ite_eq_left rfl]
      exact le_add_of_nonneg_of_le (ite_nonneg (h0 _ _ _) le_rfl)
        (mul_le_mul_of_nonneg_right hx' (h _ _))
  have he (f : I × I) : ∑ i, ∑ j, A i j f =
      x f.1 * (∑ j, M f.1 j) + x f.1 * (∑ i, M i f.2) := by
    simp only [A,sum_add_distrib]
    rw [sum_comm (f := fun i j => if f.1 = i then x f.1 * M i j else 0)]
    simp [mul_sum]
  refine (sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => hi i j))).trans ?_
  simp_rw [sum_comm (s := univ) (t := L)]
  simp_rw [he, sum_add_distrib]
  exact le_rfl

theorem match_large (hx : ∀ i, 0 ≤ x i) (h : ∀ i j, 0 ≤ M i j)
    (hr : RowNorm M K) (hv : RowNorm (flip M) K) (hp : 0 < c)
    (hc : c ≤ signal x M) :
    ∃ L : Finset (I × I), Matching L ∧ (∀ f ∈ L, M f.1 f.2 ≠ 0) ∧
      c^2 ≤ 4*K^2 * mass x L := by
  classical
  obtain ⟨A,ha,hm,hs⟩ :=
    greedy x ((univ : Finset (I × I)).filter fun e => M e.1 e.2 ≠ 0)
  refine ⟨A,hm,fun f hf => (mem_filter.mp (ha hf)).2,?_⟩
  have h1 := hr.cost x _ hm.left
  have h2 := hv.cost x _ hm.right
  simp only [flip] at h2
  have h3 := cover_cost hx h (L := A) (fun i j hn =>
    hs (i,j) (mem_filter.mpr ⟨mem_univ _,hn⟩))
  have h4 := pow_le_pow_left₀ hp.le (hc.trans h3) 2
  nlinarith only [h4,h1,h2,sq_nonneg
    ((∑ f ∈ A, x f.1 * ∑ j, M f.1 j) - ∑ f ∈ A, x f.1 * ∑ i, M i f.2)]

end PtMatch

/-! ## 8. Bounds after grouping any disjoint transitions -/

section PtBins

open Finset

variable {I : Type*} {x : I → ℝ} {E : I → ℝ}
    {M : I → I → ℝ} {K P U s B b c : ℝ}
    {L : Finset (I × I)}

variable [Fintype I] {G : Type*} [Fintype G] [DecidableEq G]
    {l r : I → ℝ} {D : ℝ}

def bucket (p : I → G) (v : I → ℝ) (q : G) (i : I) :=
  if p i = q then v i else 0

def bill (p : I → G) (v : I → ℝ) (q : G) :=
  ∑ i, (bucket p v q i)^2

def affinity (p q : I → G) (l r : I → ℝ) :=
  ∑ t, √(bill p l t * bill q r t)

omit [Fintype G] in
theorem Matching.group (h : Matching L) (p q : I → G) (l r : I → ℝ) (t : G) :
    ∑ e ∈ L, bucket p l t e.1 * bucket q r t e.2 ≤
      √(bill p l t * bill q r t) := by
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  have hl := sum_of_inj L Prod.fst h.left (bucket p l t)
  have hr := sum_of_inj L Prod.snd h.right (bucket q r t)
  have hp : 0 ≤ bill p l t := sum_nonneg (fun _ _ => sq_nonneg _)
  have hq : 0 ≤ bill q r t := sum_nonneg (fun _ _ => sq_nonneg _)
  rw [sq_sqrt (mul_nonneg hp hq)]
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul hl hr
    (sum_nonneg (fun _ _ => sq_nonneg _)) hp)

theorem Matching.affinity_bound (h : Matching L) (p q : I → G)
    (he : ∀ e ∈ L, p e.1 = q e.2) (l r : I → ℝ) :
    ∑ e ∈ L, l e.1 * r e.2 ≤ affinity p q l r := by
  have ht := sum_le_sum (s := univ) (fun t _ => h.group p q l r t)
  rw [sum_comm] at ht
  refine le_trans (le_of_eq (sum_congr rfl ?_)) ht
  intro e hL
  simp [bucket,he e hL,ite_mul,mul_ite]

theorem Matching.weighted (h : Matching L) (p q : I → G)
    (he : ∀ e ∈ L, p e.1 = q e.2) (hd : 0 ≤ D)
    (ht : ∀ e ∈ L, x e.1 ^ 2 ≤ D * (l e.1 * r e.2)) :
    mass x L ≤ D * affinity p q l r := by
  refine (sum_le_sum ht).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (h.affinity_bound p q he l r) hd

def overlap (p q : I → G) (P s U B : ℝ) (E : I → ℝ) :=
  affinity p q (root (2*P-s) B E) (root s (2*U-B) E)

theorem Matching.overlap_bound (h : Matching L) (p q : I → G)
    (he : ∀ e ∈ L, p e.1 = q e.2) (hs : 0 ≤ s)
    (ht : ∀ e ∈ L, E e.2 - E e.1 ≤ b) (P U B : ℝ) :
    mass (root P U E) L ≤ exp (s*b/2) * overlap p q P s U B E := by
  apply h.weighted p q he (exp_pos _).le
  intro e hL
  rw [tilt (s := s) (B := B) _ _]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (exp_pos _).le (exp_pos _).le)
  exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left (ht e hL) hs])

theorem one_mode (p q : I → G) (hx : ∀ i j, 0 ≤ M i j)
    (hr : RowNorm M K) (hv : RowNorm (flip M) K) (hp : 0 < c)
    (hc : c ≤ signal (root P U E) M)
    (he : ∀ i j, M i j ≠ 0 → p i = q j) (hs : 0 ≤ s)
    (ht : ∀ i j, M i j ≠ 0 → E j - E i ≤ b) (B : ℝ) :
    c^2 ≤ 4*K^2 * (exp (s*b/2) * overlap p q P s U B E) := by
  obtain ⟨A,h,hA,hw⟩ := match_large (fun _ => (exp_pos _).le) hx hr hv hp hc
  exact hw.trans (mul_le_mul_of_nonneg_left (h.overlap_bound p q
    (fun e h' => he _ _ (hA e h')) hs (fun e h' => ht _ _ (hA e h')) P U B) (by positivity))

end PtBins

/-! ## 9. One observed spatial frequency and an excluded mass interval -/

section PtMode

/-- Restricted matrices at a single mode. An external bound Y can account for
the full partition sums over a countable transfer spectrum. -/
structure Mode (s Y b c K : ℝ) where
  I : Type
  G : Type
  [fin : Fintype I]
  [sectors : Fintype G]
  [dec : DecidableEq G]
  p : I → G
  q : I → G
  M : I → I → ℝ
  E : I → ℝ
  P : ℝ
  U : ℝ
  B : ℝ
  time : 0 ≤ s
  nn (i j : I) : 0 ≤ M i j
  rows : RowNorm M K
  cols : RowNorm (flip M) K
  phase (i j : I) : M i j ≠ 0 → p i = q j
  support (i j : I) : M i j ≠ 0 → E j - E i ≤ b
  demand : c ≤ signal (root P U E) M
  cost : overlap p q P s U B E ≤ Y

attribute [local instance] Mode.fin Mode.sectors Mode.dec

variable {s Y b c K : ℝ}

theorem Mode.lower (m : Mode s Y b c K) (hc : 0 < c) :
    c^2 ≤ 4*K^2 * (exp (s*b/2) * Y) := by
  exact (one_mode m.p m.q m.nn m.rows m.cols hc m.demand m.phase m.time m.support m.B).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m.cost (exp_pos _).le)
      (by positivity))

variable {ι : Type*} {l : Filter ι} {t y : ι → ℝ} {m u δ : ℝ}

/-- The Euclidean momentum argument is an input, with u the spatial norm. -/
def ShellInput (l : Filter ι) (t y : ι → ℝ) (m u : ℝ) : Prop :=
  ∀ b, √(m^2+u^2) < b → ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
      ∀ᶠ i in l, Nonempty (Mode (t i) (y i) b c K)

def Fast (l : Filter ι) (t y : ι → ℝ) (δ : ℝ) :=
  ∀ b, 0 < b → b < δ → ∀ ε, 0 < ε → ∃ᶠ i in l, exp (t i*b/2) * y i < ε

theorem dispersion (h : ShellInput l t y m u) (hf : Fast l t y δ) :
    δ ≤ √(m^2+u^2) := by
  by_contra! hs
  obtain ⟨b,hb,hb'⟩ := exists_between hs
  obtain ⟨c,K,hc,hk,he⟩ := h b hb
  obtain ⟨i,hi,⟨d⟩⟩ := ((hf b ((sqrt_nonneg _).trans_lt hb)
    hb' (c^2/(4*K^2)) (by positivity)).and_eventually he).exists
  have hh := (lt_div_iff₀ (by positivity : 0 < 4*K^2)).mp hi
  rw [mul_comm] at hh
  exact (not_lt_of_ge (d.lower hc)) hh

theorem mode_gap (h : ShellInput l t y m u) (hf : Fast l t y δ) (hm : 0 ≤ m)
    (hd : 0 ≤ δ) : √(δ^2-u^2) ≤ m := by
  have hh := pow_le_pow_left₀ hd (dispersion h hf) 2
  rw [sq_sqrt (by positivity)] at hh
  exact sqrt_le_iff.mpr ⟨hm,by linarith only [hh]⟩

open Finset

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq G]
    {p : I → G} {M : I → I → ℝ} {K V : ℝ}

theorem Table.fourier [AddCommGroup G] (v : V = Fintype.card G) (hv : 0 < V)
    (hn : ∀ i j, 0 ≤ M i j)
    (ha : ∀ k : G, V^2 * (∑ i, sector p M i (k + p i) ^ 2) ≤ K^2)
    (hb : ∀ k : G, V^2 * (∑ i, sector p (flip M) i (k + p i) ^ 2) ≤ K^2) :
    Table p M V K := ⟨v,hv,hn,Bill.fourier v hv ha,Bill.fourier v hv hb⟩

end PtMode

end TraceOverlap.Packets

#print axioms TraceOverlap.Packets.Bill.shrink
#print axioms TraceOverlap.Packets.Bill.fourier
#print axioms TraceOverlap.Packets.Bill.count
#print axioms TraceOverlap.Packets.Bill.all
#print axioms TraceOverlap.Packets.Bill.fixed
#print axioms TraceOverlap.Packets.Weights.mean
#print axioms TraceOverlap.Packets.Weights.sharp
#print axioms TraceOverlap.Packets.Table.select
#print axioms TraceOverlap.Packets.Table.bound
#print axioms TraceOverlap.Packets.Table.momentum
#print axioms TraceOverlap.Packets.Table.alternative
#print axioms TraceOverlap.Packets.Table.reach
#print axioms TraceOverlap.Packets.average
#print axioms TraceOverlap.Packets.total
#print axioms TraceOverlap.Packets.Table.volume
#print axioms TraceOverlap.Packets.gap
#print axioms TraceOverlap.Packets.greedy
#print axioms TraceOverlap.Packets.RowNorm.cost
#print axioms TraceOverlap.Packets.cover_cost
#print axioms TraceOverlap.Packets.match_large
#print axioms TraceOverlap.Packets.Matching.affinity_bound
#print axioms TraceOverlap.Packets.Matching.overlap_bound
#print axioms TraceOverlap.Packets.one_mode
#print axioms TraceOverlap.Packets.Mode.lower
#print axioms TraceOverlap.Packets.dispersion
#print axioms TraceOverlap.Packets.mode_gap
#print axioms TraceOverlap.Packets.Table.fourier
