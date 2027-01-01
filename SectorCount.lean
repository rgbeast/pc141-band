module

public import MomentumTest
public import Mathlib.Analysis.Complex.Basic
public import IntervalTransfer

@[expose] public section

/-!
# Counting energy transitions at exactly fixed momentum

The limit theorem
uses spectral expansion, geometry, moment convergence and the positive mass
of an open window as inputs. It derives the polynomial test on the positive
half-line, finite signal, pair charge and multiplicity estimate. The upper
bound on the number of pairs is open for the Wilson theory.
-/

open Set Filter Topology Real
noncomputable section
namespace TraceOverlap.Patterns

/-! ## 1. Absolute rows and individual Fourier amplitudes -/

section PaGram

open Finset TraceOverlap.Packets

variable {R I : Type*} [Fintype R] [Fintype I]
  {G : R → R → ℂ} {v : R → ℂ} {C K c : ℝ}

structure RowBound (G : R → R → ℂ) (C : ℝ) : Prop where
  symm (r t : R) : ‖G r t‖ = ‖G t r‖
  row (r : R) : ∑ t, ‖G r t‖ ≤ C

/-- A consequence of retaining one pair of indices in the full Gram matrix. -/
def Dominated (G : R → R → ℂ) (v : R → ℂ) :=
  ∀ z : R → ℂ, ‖∑ r, v r * z r‖^2 ≤
     ∑ r, ∑ t, ‖z r‖ * ‖G r t‖ * ‖z t‖

theorem RowBound.form (h : RowBound G C) (y : R → ℝ) :
    (∑ r, ∑ t, y r * ‖G r t‖ * y t) ≤ (∑ r, y r ^ 2) * C := by
  have h1 : ∑ r, ∑ t, y r ^ 2 * ‖G r t‖ ≤ (∑ r, y r ^ 2) * C := by
    rw [sum_mul]
    apply sum_le_sum
    intro r _
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (h.row r) (sq_nonneg _)
  have h2 : ∑ r, ∑ t, y t ^ 2 * ‖G r t‖ ≤ (∑ r, y r ^ 2) * C := by
    rw [sum_comm]
    refine le_trans (le_of_eq (sum_congr rfl ?_)) h1
    intro r _
    apply sum_congr rfl
    intro t _
    rw [h.symm t r]
  have hu : 2 * (∑ r, ∑ t, y r * ‖G r t‖ * y t) ≤
        (∑ r, ∑ t, y r ^ 2 * ‖G r t‖) + (∑ r, ∑ t, y t ^ 2 * ‖G r t‖) := by
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro r _
    apply sum_le_sum
    intro t _
    linarith only [mul_nonneg (sq_nonneg (y r - y t)) (norm_nonneg (G r t))]
  linarith only [h1,h2,hu]

theorem RowBound.charge (h : RowBound G C) (hv : Dominated G v) (hc : 0 ≤ C) :
    ∑ r, ‖v r‖^2 ≤ C := by
  have hh := (hv (fun r => starRingEnd ℂ (v r))).trans
    (h.form (fun r => ‖starRingEnd ℂ (v r)‖))
  have hn : 0 ≤ ∑ r, ‖v r‖^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  simp only [Complex.mul_conj, Complex.norm_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_sum, Complex.norm_of_nonneg hn] at hh
  by_cases hp : 0 < ∑ r, ‖v r‖^2
  · rw [sq] at hh
    exact (mul_le_mul_iff_right₀ hp).mp hh
  exact (le_of_not_gt hp).trans hc

/-- No truncation of the whole Gram matrix is needed. -/
def Expansion {J : Type*} (G : R → R → ℂ) (v : J → R → ℂ) :=
  ∀ z : R → ℂ, HasSum (fun j => ‖∑ r, v j r * z r‖^2)
     ‖∑ r, ∑ t, starRingEnd ℂ (z r) * G r t * z t‖

theorem Expansion.retained {J : Type*} {w : J → R → ℂ}
    (h : Expansion G w) (j : J) : Dominated G (w j) := by
  intro z
  have hh := (h z).summable.le_tsum j (fun _ _ => sq_nonneg _)
  rw [(h z).tsum_eq] at hh
  refine (hh.trans (norm_sum_le _ _)).trans (sum_le_sum ?_)
  intro r _
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_conj, le_refl]

end PaGram

/-! ## 2. Averaging, removal of rare initial indices and pair counts -/

section PaArray

open Finset TraceOverlap.Packets

variable {R I : Type*} [Fintype R] [Fintype I]
  {G : R → R → ℂ} {v : R → ℂ} {C K c : ℝ}

variable {N : R → I → I → ℝ} {M : I → I → ℝ} {x : I → ℝ}

def size (R : Type*) [Fintype R] := (Fintype.card R : ℝ)
def addAll (N : R → I → I → ℝ) (i j : I) := ∑ r, N r i j

theorem all_norm (h : ∀ r, RowNorm (N r) K) : RowNorm (addAll N) (size R * K) := by
  unfold RowNorm addAll
  have hi (i : I) : (∑ j, ∑ r, N r i j)^2 ≤ size R * ∑ r, (∑ j, N r i j)^2 := by
    rw [sum_comm]
    simpa [size] using sum_mul_sq_le_sq_mul_sq (univ : Finset R) (fun _ => (1:ℝ))
      (fun r => ∑ j, N r i j)
  refine (sum_le_sum (s := univ) (fun i _ => hi i)).trans ?_
  rw [← mul_sum, sum_comm]
  have h0 : 0 ≤ size R := Nat.cast_nonneg _
  have h1 := sum_le_sum (s := univ) (fun r _ =>
    (show ∑ i, (∑ j, N r i j)^2 ≤ K^2 from h r))
  refine (mul_le_mul_of_nonneg_left h1 h0).trans ?_
  simp only [sum_const,card_univ,nsmul_eq_mul,size]
  exact le_of_eq (by ring)

theorem all_signal :
    signal x (addAll N) = ∑ r, signal x (N r) := by
  simp only [signal,addAll,mul_sum]
  simp_rw [sum_comm (s := (univ : Finset I)) (t := (univ : Finset R))]

theorem norm_signal (h : RowNorm M K) (x : I → ℝ) :
    signal x M ^ 2 ≤ (∑ i, x i ^ 2) * K^2 := by
  simp only [signal, ← mul_sum]
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul_of_nonneg_left h (sum_nonneg (fun _ _ => sq_nonneg _)))

variable [DecidableEq I]
def trim (T : Finset I) (M : I → I → ℝ) (i j : I) := if i ∈ T then M i j else 0
def omitted (x : I → ℝ) (T : Finset I) := ∑ i, (if i ∈ T then 0 else x i)^2

theorem subtract (h : RowNorm M K) (T : Finset I)
    (hz : omitted x T * K^2 ≤ c^2) (hc : 0 ≤ c) (he : 2*c ≤ signal x M) :
    c ≤ signal x (trim T M) := by
  let y (i : I) := if i ∈ T then 0 else x i
  have ht := le_of_sq_le_sq ((norm_signal h y).trans hz) hc
  have hw : signal x (trim T M) + signal y M = signal x M := by
    simp only [signal,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h0 : i ∈ T <;> simp [trim,y,h0]
  linarith only [ht,hw,he]

def active (M : I → I → ℝ) : Finset (I × I) :=
  univ.filter (fun e => M e.1 e.2 ≠ 0)

omit [DecidableEq I] in
theorem active_cost (h : ∀ i j, x i * M i j ≤ C) :
    signal x M ≤ (active M).card * C := by
  have he : signal x M = ∑ e ∈ active M, x e.1 * M e.1 e.2 := by
    rw [active, sum_filter]
    have h0 (e : I × I) :
        (if M e.1 e.2 ≠ 0 then x e.1 * M e.1 e.2 else 0) = x e.1 * M e.1 e.2 := by
      by_cases h1 : M e.1 e.2 = 0 <;> simp [h1]
    simp only [h0,Fintype.sum_prod_type,signal]
  rw [he]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := active M)
    (fun e _ => h e.1 e.2)

omit [DecidableEq I] in
theorem RowNorm_le (h : RowNorm M K) {m : I → I → ℝ} (hn : ∀ i j, 0 ≤ m i j)
    (hl : ∀ i j, m i j ≤ M i j) : RowNorm m K := by
  refine le_trans (sum_le_sum ?_) h
  intro i _
  exact pow_le_pow_left₀ (sum_nonneg (fun j _ => hn i j))
    (sum_le_sum (fun j _ => hl i j)) _

/-- Only the discarded initial weight is charged. The total signal
and both norm bounds are specified before the removal. -/
theorem large (h : ∀ r, RowNorm (N r) K) (h' : ∀ r, RowNorm (Packets.flip (N r)) K)
    (hn : ∀ r i j, 0 ≤ N r i j) (hx : ∀ i, 0 ≤ x i) (T : Finset I)
    (he : 2*c*size R ≤ ∑ r, signal x (N r)) (hc : 0 < c)
    (hs : 0 < size R) (hz : omitted x T * K^2 ≤ c^2) :
    c * size R ≤ signal x (trim T (addAll N)) ∧
    ∃ L : Finset (I × I), Matching L ∧
      (∀ e ∈ L, trim T (addAll N) e.1 e.2 ≠ 0) ∧ c^2 ≤ 4*K^2 * mass x L := by
  have hh : c * size R ≤ signal x (trim T (addAll N)) := by
    apply subtract (all_norm h)
    · rw [mul_pow,mul_pow]
      exact (le_of_eq (by ring : omitted x T * (size R^2*K^2) =
        omitted x T * K^2 * size R^2)).trans (mul_le_mul_of_nonneg_right hz (sq_nonneg _))
    · positivity
    rw [← mul_assoc,all_signal]
    exact he
  have hp (i j : I) : 0 ≤ addAll N i j := sum_nonneg (fun r _ => hn r i j)
  have h0 (i j : I) : 0 ≤ trim T (addAll N) i j := ite_nonneg (hp _ _) le_rfl
  have h1 (i j : I) : trim T (addAll N) i j ≤ addAll N i j := by
    unfold trim
    split
    · exact le_rfl
    · exact hp _ _
  have ha := RowNorm_le (all_norm h) h0 h1
  have hb : RowNorm (Packets.flip (trim T (addAll N))) (size R*K) :=
    RowNorm_le (all_norm (N := fun r => Packets.flip (N r)) h')
      (fun i j => h0 j i) (fun i j => h1 j i)
  obtain ⟨L,hm,hd,hc'⟩ := match_large hx h0 ha hb (by positivity) hh
  refine ⟨hh,L,hm,hd,?_⟩
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < size R ^ 2)).mp
  linarith only [hc']

end PaArray

/-! ## 3. Counting pairs in any specified relation after a thermal truncation -/

section PaCount

open Finset TraceOverlap.Packets

variable {R I : Type*} [Fintype R] [Fintype I]
  {G : R → R → ℂ} {v : R → ℂ} {C K c : ℝ}

variable {N : R → I → I → ℝ} {M : I → I → ℝ} {x : I → ℝ}

/-- A finite square inside an arbitrary expansion. The amplitude inequality
allows removal of more entries, for instance the complement of an open
energy window. The placement count is bounded below independently. -/
structure Witness (x : I → ℝ) (N : R → I → I → ℝ) (G : R → R → ℂ)
    (C K c : ℝ) where
  J : Type
  v : J → R → ℂ
  idx : I → I → J
  gram : Expansion G v
  bound : RowBound G C
  positive : 0 < C
  nonempty : 0 < size R
  threshold : 0 < c
  init (i : I) : 0 ≤ x i
  nn (r : R) (i j : I) : 0 ≤ N r i j
  fit (r : R) (i j : I) : x i * N r i j ≤ ‖v (idx i j) r‖^2
  row (r : R) : RowNorm (N r) K
  col (r : R) : RowNorm (Packets.flip (N r)) K
  amount : 2*c*size R ≤ ∑ r, signal x (N r)

variable [DecidableEq I] (w : Witness x N G C K c)
    {T : Finset I} {D : Finset (I × I)}

include w

theorem Witness.pair (T : Finset I) (i j : I) :
    x i * trim T (addAll N) i j ≤ C := by
  have hc := w.positive
  by_cases h : i ∈ T
  · simp only [trim,h,ite_true,addAll,mul_sum]
    exact (sum_le_sum (fun r _ => w.fit r i j)).trans (w.bound.charge
      (w.gram.retained (w.idx i j)) hc.le)
  simp [trim,h,hc.le]

omit w [Fintype I] in
theorem restricted (h : ∀ r i j, i ∈ T → N r i j ≠ 0 → (i,j) ∈ D)
    (i j : I) (hn : trim T (addAll N) i j ≠ 0) : (i,j) ∈ D := by
  by_contra hx
  apply hn
  by_cases hi : i ∈ T
  · simp only [trim,hi,ite_true,addAll]
    exact sum_eq_zero (fun r _ => Classical.byContradiction fun hn' => hx (h r i j hi hn'))
  simp [trim,hi]

/-- D may be the entire allowed relation on the finite square or any
larger set. Each pair is charged at most C for ALL pattern choices together. -/
theorem Witness.both (hz : omitted x T * K^2 ≤ c^2)
    (hd : ∀ r i j, i ∈ T → N r i j ≠ 0 → (i,j) ∈ D) :
    c*size R ≤ (D.card : ℝ)*C ∧
    ∃ L ⊆ D, Matching L ∧ c^2 ≤ 4*K^2 * mass x L := by
  obtain ⟨h1,L,hm,ha,hb⟩ := large w.row w.col w.nn w.init T w.amount
    w.threshold w.nonempty hz
  have hs : active (trim T (addAll N)) ⊆ D := by
    rintro ⟨i,j⟩ h
    exact restricted hd _ _ (mem_filter.mp h).2
  have hc := (show ((active (trim T (addAll N))).card : ℝ) ≤ (D.card : ℝ) from
    by exact_mod_cast Finset.card_le_card hs)
  refine ⟨(h1.trans (active_cost (w.pair T))).trans
    (mul_le_mul_of_nonneg_right hc w.positive.le), L,?_,hm,hb⟩
  rintro ⟨i,j⟩ h
  exact restricted hd _ _ (ha _ h)

theorem Witness.count (hz : omitted x T * K^2 ≤ c^2)
    (hd : ∀ r i j, i ∈ T → N r i j ≠ 0 → (i,j) ∈ D) :
    c*size R ≤ (D.card : ℝ)*C := (w.both hz hd).1

end PaCount

/-! ## 4. A common mass threshold from a count in a single momentum sector -/

section PaEdge

open Finset TraceOverlap.Packets

/-- H m asserts room for m distinct pairs in the untruncated allowed relation.
It can be true for every m. The error e controls the omitted initial mass,
including any extra loss due to truncating the initial state list. -/
structure Record (v e : ℝ) (H : ℕ → Prop) (C K c : ℝ) where
  I : Type
  R : Type
  [fin : Fintype I]
  [placements : Fintype R]
  [dec : DecidableEq I]
  x : I → ℝ
  N : R → I → I → ℝ
  G : R → R → ℂ
  mark : Witness x N G C K c
  T : Finset I
  D : Finset (I × I)
  scale : v ≤ 2 * size R
  drop : omitted x T ≤ e
  scope : ∀ r i j, i ∈ T → N r i j ≠ 0 → (i,j) ∈ D
  admit : H D.card

attribute [local instance] Record.fin Record.placements Record.dec

variable {v e C K c : ℝ} {H : ℕ → Prop}

theorem Record.lower (w : Record v e H C K c) (he : e*K^2 ≤ c^2) :
    ∃ m : ℕ, H m ∧ c*v ≤ 2*(m:ℝ)*C := by
  have hn := w.mark.count ((mul_le_mul_of_nonneg_right w.drop (sq_nonneg _)).trans he) w.scope
  have hh := mul_le_mul_of_nonneg_left w.scale w.mark.threshold.le
  exact ⟨w.D.card,w.admit,by linarith only [hh,hn]⟩

variable {ι : Type*} {l : Filter ι} {V E : ι → ℝ} {A : ι → ℕ → Prop}
    {m p b : ℝ} {h d : ℕ}

/-- The averaged strict positive signal and the analytic estimates of Patterns
are inputs. h is the number of separately filtered insertions, p the norm of
the prescribed limiting momentum, m the mixed mass edge. -/
def Input (l : Filter ι) (V E : ι → ℝ) (A : ι → ℕ → Prop)
    (m p b : ℝ) (h : ℕ) :=
  √(((h:ℝ)*m)^2+p^2) < b →
    ∃ C K c : ℝ, 0 < C ∧ 0 < K ∧ 0 < c ∧
      ∀ᶠ i in l, Nonempty (Record ((V i)^(h-1)) (E i) (A i) C K c)

/-- On the same cofinal cutoffs the omitted probability tends to zero
and the number of transitions is small compared with the pattern count. -/
def Sparse (l : Filter ι) (V E : ι → ℝ) (A : ι → ℕ → Prop) (h : ℕ) :=
  ∀ ε, 0 < ε → ∃ᶠ i in l, 0 < V i ∧ E i ≤ ε ∧
      ∀ n : ℕ, A i n → (n:ℝ) < ε * V i^(h-1)

theorem forbidden (w : Input l V E A m p b h) (hu : Sparse l V E A h) :
    b ≤ √(((h:ℝ)*m)^2+p^2) := by
  by_contra! hh
  obtain ⟨C,K,c,hC,hK,hc,he⟩ := w hh
  let ε := min (c^2/K^2) (c/(2*C))
  have ep : 0 < ε := by unfold ε; positivity
  obtain ⟨i,⟨hv,hl,hs⟩,⟨a⟩⟩ := ((hu ε ep).and_eventually he).exists
  have hd := (le_div_iff₀ (by positivity : 0 < K^2)).mp (hl.trans
    (show ε ≤ c^2/K^2 from min_le_left _ _))
  obtain ⟨n,ha,hn⟩ := a.lower hd
  have hz := (hs n ha).trans_le (mul_le_mul_of_nonneg_right
    (show ε ≤ c/(2*C) from min_le_right _ _) (by positivity))
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity : 0 < 2*C)] at hz
  linarith only [hn,hz]

theorem gap (w : Input l V E A m p b h) (hu : Sparse l V E A h) (hm : 0 ≤ m)
    (hb : 0 ≤ b) (hh : 0 < h) : √(b^2-p^2)/(h:ℝ) ≤ m := by
  have hw := pow_le_pow_left₀ hb (forbidden w hu) 2
  rw [sq_sqrt (by positivity)] at hw
  rw [div_le_iff₀ (by positivity : 0 < (h:ℝ)),mul_comm m]
  exact sqrt_le_iff.mpr ⟨by positivity,by linarith only [hw]⟩

def PolynomialAt (l : Filter ι) (V E : ι → ℝ) (A : ι → ℕ → Prop) (d : ℕ) :=
  ∃ B : ℝ, 0 < B ∧ ∀ L, 0 < L → ∀ ε, 0 < ε →
    ∃ᶠ i in l, L < V i ∧ E i ≤ ε ∧ ∀ n : ℕ, A i n → (n:ℝ) ≤ B * V i ^ d

theorem PolynomialAt.small (w : PolynomialAt l V E A d) : Sparse l V E A (d+2) := by
  obtain ⟨B,hb,hw⟩ := w
  intro ε he
  have hq : 0 < B/ε := by positivity
  apply (hw _ hq ε he).mono
  rintro i ⟨h1,h2,h3⟩
  have hp := hq.trans h1
  refine ⟨hp,h2,fun n ha => (h3 n ha).trans_lt ?_⟩
  have h4 := mul_lt_mul_of_pos_right ((div_lt_iff₀ he).mp h1)
    (by positivity : 0 < V i^d)
  rw [show d+2-1 = d+1 by omega, pow_succ]
  linarith only [h4]

/-- A bound by V^d times any constant on cofinal choices of the initial
list suffices, with no momentum cost when the transfer is exactly zero. -/
theorem rest (w : Input l V E A m 0 b (d+2)) (hu : PolynomialAt l V E A d)
    (hm : 0 ≤ m) (hb : 0 ≤ b) : b/((d:ℝ)+2) ≤ m := by
  simpa [Real.sqrt_sq hb] using gap w hu.small hm hb (by omega)

end PaEdge

/-! ## 5. A polynomial with the required sign for every real argument -/

section PaMask

open MeasureTheory TraceOverlap.IntervalTest
variable {a b u ε : ℝ} {μ : Measure (Icc (0:ℝ) 1)} [IsFiniteMeasure μ]

def gate (a b : ℝ) : Polynomial ℝ :=
   (Polynomial.X - Polynomial.C a) * (Polynomial.C b - Polynomial.X)

theorem gate_formula : (gate a b).eval u = (u-a)*(b-u) := by
  simp [gate]

theorem gate_pos (hab : a < b) : 0 < (gate a b).eval u ↔ u ∈ Ioo a b := by
  rw [gate_formula, mul_pos_iff]
  simp only [mem_Ioo, sub_pos, sub_neg]
  exact or_iff_left (fun ⟨h1,h2⟩ => (lt_asymm (h2.trans h1) hab))

theorem gate_bound (ha : 0 ≤ a) (hb : b ≤ 1) (h : a < b) (hu : u ∈ Icc (0:ℝ) 1) :
    |(gate a b).eval u| ≤ 1 := by
  rw [gate_formula, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans ?_
  · exact abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
  exact abs_le.mpr ⟨by linarith [hu.2],by linarith [hu.1]⟩

def tiltPoly (a b : ℝ) (p : Polynomial ℝ) := gate a b * p^2

def bump (a b u : ℝ) := max 0 ((gate a b).eval u)

theorem bump_cts (a b : ℝ) : Continuous (bump a b) :=
  continuous_const.max (gate a b).continuous

theorem shifted (ha : 0 ≤ a) (hb : b ≤ 1) (h : a < b) (hu : u ∈ Icc (0:ℝ) 1)
    {p : Polynomial ℝ} (hp : |p.eval u - bump a b u| < ε) (he : ε ≤ 1) :
    (gate a b).eval u * (bump a b u)^2 ≤ (tiltPoly a b p).eval u + 3*ε ∧
      (tiltPoly a b p).eval u ≤ 4 := by
  have hg := gate_bound ha hb h hu
  have h0 : 0 ≤ bump a b u := le_max_left _ _
  have h1 : bump a b u ≤ 1 := max_le zero_le_one ((le_abs_self _).trans hg)
  have h2 := abs_lt.mp hp
  have hs : |p.eval u| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hv : |p.eval u + bump a b u| ≤ 3 := abs_le.mpr ⟨by linarith,by linarith⟩
  simp only [tiltPoly,Polynomial.eval_mul,Polynomial.eval_pow]
  constructor
  · have hn : 0 ≤ ε := (abs_nonneg _).trans hp.le
    have hk : |(gate a b).eval u * ((p.eval u - bump a b u) * (p.eval u + bump a b u))|
          ≤ 1 * (ε*3) := by
      rw [abs_mul,abs_mul]
      exact mul_le_mul hg (mul_le_mul hp.le hv (abs_nonneg _) hn) (by positivity) zero_le_one
    linarith only [(abs_le.mp hk).1]
  · have hz := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs] at hz
    linarith only [mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) hg)
      (sq_nonneg (p.eval u)),hz]

theorem sign (ha : 0 ≤ a) (hb : b ≤ 1) (h : a < b) {p : Polynomial ℝ}
    (hp : ∀ x ∈ Icc (0:ℝ) 1, |p.eval x - bump a b x| < ε) (he : ε ≤ 1) (z : ℝ) :
    (tiltPoly a b p).eval z ≤ if z ∈ Ioo a b then 4 else 0 := by
  split
  next ht =>
    have hu : z ∈ Icc (0:ℝ) 1 := ⟨ha.trans ht.1.le,ht.2.le.trans hb⟩
    exact (shifted ha hb h hu (hp z hu) he).2
  next ht =>
    simp only [tiltPoly, Polynomial.eval_mul,Polynomial.eval_pow]
    exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp (mt (gate_pos h).mp ht)) (sq_nonneg _)

def gain (a b u : ℝ) := (gate a b).eval u * (bump a b u)^2

theorem gain_cts (a b : ℝ) : Continuous (gain a b) :=
  (gate a b).continuous.mul ((bump_cts a b).pow 2)

theorem gain_nonneg (a b u : ℝ) : 0 ≤ gain a b u := by
  by_cases hx : 0 ≤ (gate a b).eval u
  · exact mul_nonneg hx (sq_nonneg _)
  simp [gain,bump,max_eq_left (le_of_not_ge hx)]

theorem gain_positive (h : a < b)
    (hm : ¬∀ᵐ (x : Icc (0:ℝ) 1) ∂μ, (x:ℝ) ∉ Ioo a b) :
    0 < ∫ x, gain a b (x:ℝ) ∂μ := by
  have hn : 0 ≤ (fun x : Icc (0:ℝ) 1 => gain a b (x:ℝ)) := fun _ => gain_nonneg _ _ _
  refine lt_of_le_of_ne (integral_nonneg hn) ?_
  intro he
  apply hm
  have hz := (integral_eq_zero_iff_of_nonneg hn (int_cts _ (gain_cts a b))).mp he.symm
  filter_upwards [hz] with x hx
  intro hi
  have hp := (gate_pos h).mpr hi
  have ht : 0 < gain a b (x:ℝ) :=
    mul_pos hp (pow_pos (hp.trans_le (le_max_right _ _)) 2)
  exact ht.ne' hx

theorem polynomial (ha : 0 ≤ a) (hb : b ≤ 1) (h : a < b)
    (hm : ¬∀ᵐ (x : Icc (0:ℝ) 1) ∂μ, (x:ℝ) ∉ Ioo a b) :
    ∃ p : Polynomial ℝ, 0 < reading (moment μ) p ∧
      ∀ z : ℝ, p.eval z ≤ if z ∈ Ioo a b then 4 else 0 := by
  have h0 := gain_positive h hm
  have ht : Tendsto (fun t : ℝ => μ.real univ * (3*t)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := μ.real univ) (f := 𝓝[>] (0:ℝ))).mul
      ((tendsto_const_nhds (x := (3:ℝ))).mul
        (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
  have ha' : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hb' : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨δ,he,hδ,hl⟩ := ((ht.eventually (gt_mem_nhds h0)).and (ha'.and hb')).exists
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 _ (bump_cts a b).continuousOn
    δ hδ
  refine ⟨tiltPoly a b p,?_,sign ha hb h hp (le_of_lt hl)⟩
  have hi := int_cts (fun z => (tiltPoly a b p).eval z) (tiltPoly a b p).continuous (μ := μ)
  have hh := integral_mono (int_cts _ (gain_cts a b) (μ := μ))
    (hi.fun_add (integrable_const (3*δ))) (fun x =>
      (shifted ha hb h x.property (hp _ x.property) (le_of_lt hl)).1)
  rw [integral_add hi (integrable_const _),integral_const,smul_eq_mul,int_read] at hh
  change μ.real univ * (3*δ) < _ at he
  linarith only [hh,he]

end PaMask

/-! ## 6. Converting countable moment readings into a finite window -/

section PaDemand

open MeasureTheory TraceOverlap.IntervalTest
variable {a b u ε : ℝ} {μ : Measure (Icc (0:ℝ) 1)} [IsFiniteMeasure μ]

variable {J : Type*} {z w : J → ℝ} {r : ℕ → ℝ} {p : Polynomial ℝ}

theorem polynomial_sum
    (h : ∀ n ∈ Finset.range (p.natDegree+1), HasSum (fun j => w j * (z j)^n) (r n)) :
    HasSum (fun j => w j * p.eval (z j)) (reading r p) := by
  have hh := hasSum_sum (f := fun n j => p.coeff n * (w j * (z j)^n))
    (fun n hn => (h n hn).mul_left (p.coeff n))
  have he (j) : w j * p.eval (z j) =
      ∑ n ∈ Finset.range (p.natDegree+1), p.coeff n * (w j * (z j)^n) := by
    rw [Polynomial.eval_eq_sum_range,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  simp_rw [he]
  exact hh

def Piece (z w : J → ℝ) (a b c : ℝ) :=
  ∃ L : Finset J, (∀ j ∈ L, z j ∈ Ioo a b) ∧ c ≤ ∑ j ∈ L, w j

theorem piece {c : ℝ} (hw : ∀ j, 0 ≤ w j)
    (hp : ∀ z : ℝ, p.eval z ≤ if z ∈ Ioo a b then 4 else 0)
    (h : ∀ n ∈ Finset.range (p.natDegree+1), HasSum (fun j => w j * (z j)^n) (r n))
    (hc : 4*c < reading r p) : Piece z w a b c := by
  classical
  have hh := polynomial_sum h
  unfold HasSum at hh
  obtain ⟨L,hL⟩ := (hh.eventually (lt_mem_nhds hc)).exists
  have hm : ∑ j ∈ L, w j * p.eval (z j) ≤
      ∑ j ∈ L, w j * (if z j ∈ Ioo a b then 4 else 0) :=
    Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hp _) (hw _))
  refine ⟨L.filter (fun j => z j ∈ Ioo a b),fun _ hj => (Finset.mem_filter.mp hj).2,?_⟩
  rw [Finset.sum_filter]
  simp only [mul_ite,mul_zero] at hm
  have he := (show 4*c < ∑ j ∈ L, w j * p.eval (z j) from hL).trans_le hm
  have hs (j) : (if z j ∈ Ioo a b then w j * 4 else 0) =
      4 * (if z j ∈ Ioo a b then w j else 0) := by simp [mul_comm]
  simp_rw [hs,← Finset.mul_sum] at he
  linarith only [he]

variable {ι : Type*} {l : Filter ι}

/-- Positive limiting mass gives a uniform positive amount inside an open
window on a finite set of actual terms, even with z > 1 at the cutoff. -/
theorem demand (ha : 0 ≤ a) (hb : b ≤ 1) (h : a < b)
    (hm : ¬∀ᵐ (x : Icc (0:ℝ) 1) ∂μ, (x:ℝ) ∉ Ioo a b)
    {Y : ι → Type*} (W Z : ∀ i, Y i → ℝ) (r : ι → ℕ → ℝ)
    (hw : ∀ᶠ i in l, ∀ j, 0 ≤ W i j)
    (hr : ∀ n, ∀ᶠ i in l, HasSum (fun j => W i j * (Z i j)^n) (r i n))
    (ht : ∀ n, Tendsto (fun i => r i n) l (𝓝 (moment μ n))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, Piece (Z i) (W i) a b c := by
  obtain ⟨p,hp,hs⟩ := polynomial ha hb h hm
  have h0 : Tendsto (fun i => reading (r i) p) l (𝓝 (reading (moment μ) p)) :=
    tendsto_finsetSum _ (fun n _ => (tendsto_const_nhds (x := p.coeff n)).mul (ht n))
  let c := reading (moment μ) p / 8
  have hc : 4*c < reading (moment μ) p := by unfold c; linarith
  have hh : ∀ᶠ i in l, ∀ n ∈ Finset.range (p.natDegree+1),
      HasSum (fun j => W i j * Z i j ^ n) (r i n) :=
    ((Finset.range _).finite_toSet.eventually_all).mpr fun n _ => hr n
  refine ⟨c,by unfold c; positivity,?_⟩
  filter_upwards [hw,hh,h0.eventually (lt_mem_nhds hc)] with i hi h1 h2
  exact piece hi hs h1 h2

end PaDemand

/-! ## 7. Combining moment convergence, finite comparisons and a polynomial count -/

section PaLimit

open MeasureTheory TraceOverlap.IntervalTest

variable {ι : Type*} {l : Filter ι} {V E : ι → ℝ} {A : ι → ℕ → Prop}
    {m p b a : ℝ} {h d : ℕ}

/-- Inputs along a refinement where the pattern readings converge.
Y indexes all ordered pairs. The final field only asks that a finite
captured signal can be inserted into the finite estimate, with constants
uniform on this refinement. No lower bound on the number of pairs is
a field of this structure. -/
structure Limit (l : Filter ι) (V E : ι → ℝ) (A : ι → ℕ → Prop)
    (a b : ℝ) (h : ℕ) where
  Y : ι → Type
  W : ∀ i, Y i → ℝ
  Z : ∀ i, Y i → ℝ
  g : ι → ℕ → ℝ
  μ : Measure (Icc (0:ℝ) 1)
  [finite : IsFiniteMeasure μ]
  low : 0 ≤ a
  interval : a < b
  charged : ¬∀ᵐ (x : Icc (0:ℝ) 1) ∂μ, (x:ℝ) ∉ Ioo (exp (-b)) (exp (-a))
  nn : ∀ᶠ i in l, ∀ j, 0 ≤ W i j
  sums (n : ℕ) : ∀ᶠ i in l, HasSum (fun j => W i j * (Z i j)^n) (g i n)
  reads (n : ℕ) : Tendsto (fun i => g i n) l (𝓝 (moment μ n))
  prepare (c : ℝ) : 0 < c → ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∀ᶠ i in l, Piece (Z i) (W i) (exp (-b)) (exp (-a)) (2*c) →
      Nonempty (Record ((V i)^(h-1)) (E i) (A i) C K c)

attribute [local instance] Limit.finite

theorem Limit.inputs (u : Limit l V E A a b h) : Input l V E A m p b h := by
  intro _
  obtain ⟨c,hc,he⟩ := demand (exp_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr u.low))
    (exp_lt_exp.mpr (neg_lt_neg u.interval)) u.charged u.W u.Z u.g u.nn u.sums u.reads
  have hp : 0 < c/2 := by positivity
  obtain ⟨C,K,hC,hK,hw⟩ := u.prepare (c/2) hp
  rw [show 2*(c/2) = c by ring] at hw
  exact ⟨C,K,c/2,hC,hK,hp,he.mp hw⟩

theorem from_moments
    (w : √(((h:ℝ)*m)^2+p^2) < b → Nonempty (Limit l V E A a b h))
    (hu : Sparse l V E A h) (hm : 0 ≤ m) (hb : 0 ≤ b) (hh : 0 < h) :
    √(b^2-p^2)/(h:ℝ) ≤ m :=
  gap (fun hb' => (w hb').some.inputs (m := m) (p := p) hb') hu hm hb hh

theorem at_rest
    (w : ((d:ℝ)+2)*m < b → Nonempty (Limit l V E A a b (d+2)))
    (hu : PolynomialAt l V E A d) (hm : 0 ≤ m) (hb : 0 ≤ b) :
    b/((d:ℝ)+2) ≤ m := by
  apply rest _ hu hm hb
  intro h
  have hh : 0 ≤ ((d:ℝ)+2)*m := by positivity
  have he : ((d:ℝ)+2)*m < b := by simpa [Real.sqrt_sq hh] using h
  have h' : √((((d+2:ℕ):ℝ)*m)^2+(0:ℝ)^2) < b := h
  exact (w he).some.inputs (m := m) (p := 0) h'

end PaLimit

end TraceOverlap.Patterns

#print axioms TraceOverlap.Patterns.RowBound.form
#print axioms TraceOverlap.Patterns.RowBound.charge
#print axioms TraceOverlap.Patterns.Expansion.retained
#print axioms TraceOverlap.Patterns.all_norm
#print axioms TraceOverlap.Patterns.all_signal
#print axioms TraceOverlap.Patterns.subtract
#print axioms TraceOverlap.Patterns.active_cost
#print axioms TraceOverlap.Patterns.large
#print axioms TraceOverlap.Patterns.Witness.both
#print axioms TraceOverlap.Patterns.Witness.count
#print axioms TraceOverlap.Patterns.Record.lower
#print axioms TraceOverlap.Patterns.forbidden
#print axioms TraceOverlap.Patterns.gap
#print axioms TraceOverlap.Patterns.PolynomialAt.small
#print axioms TraceOverlap.Patterns.rest
#print axioms TraceOverlap.Patterns.gate_pos
#print axioms TraceOverlap.Patterns.shifted
#print axioms TraceOverlap.Patterns.sign
#print axioms TraceOverlap.Patterns.gain_positive
#print axioms TraceOverlap.Patterns.polynomial
#print axioms TraceOverlap.Patterns.polynomial_sum
#print axioms TraceOverlap.Patterns.piece
#print axioms TraceOverlap.Patterns.demand
#print axioms TraceOverlap.Patterns.Limit.inputs
#print axioms TraceOverlap.Patterns.from_moments
#print axioms TraceOverlap.Patterns.at_rest
