module

public import BandBound

@[expose] public section

/-!
# Conditional rest threshold from one finite trace test

The comparison uses a cofinal upper bound along the same filter as the
pattern witnesses. This file does not construct the latter from Wilson data.
-/

noncomputable section
namespace TraceOverlap.Band

open Filter Real Detector Patterns

/-- The degree can already be chosen for acceptance alone. -/
structure Trial (a b : ℝ) where
  e : Experiment
  n : ℕ
  lower : e.w.a = a
  upper : e.w.b = b
  precision : log 4 ≤ (n:ℝ)*e.w.δ^2

variable {a b m c : ℝ} {r k : ℕ}

theorem Trial.count (u : Trial a b) {j : ℕ} (hj : u.e.room j) :
    (j:ℝ) ≤ 2 * exp 2 * (u.e.read u.n * exp (u.e.d.t*b)) := by
  have h := u.e.w.accurate (n := u.n) (C := 1) le_rfl (by simpa using u.precision)
  have H := (u.e.accepts h.1).count hj
  rw [u.upper] at H
  exact H

variable {ι : Type*} {l : Filter ι} {V : ι → ℝ} {f : ι → Trial a b}

def Bound (l : Filter ι) (V : ι → ℝ) (f : ι → Trial a b) (c : ℝ) (r : ℕ) (Y : ι → ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 0 < L → ∃ᶠ i in l,
    L < V i ∧ L < (f i).e.d.rate ∧ (f i).e.d.t ≤ c*log (V i) ∧
      Y i ≤ C*V i^r

theorem Bound.polynomial {Y : ι → ℝ} (w : Bound l V f c r Y) (hb : 0 ≤ b) (hk : c*b ≤ k)
    (pay : ∀ i j, (f i).e.room j → (j:ℝ) ≤ 2 * exp 2 * (Y i * exp ((f i).e.d.t*b))) :
    PolynomialAt l V (fun i => (f i).e.d.omit) (fun i => (f i).e.room) (r+k) := by
  obtain ⟨C,hC,hw⟩ := w
  refine ⟨2 * exp 2 * C,by positivity,?_⟩
  intro L hL ε he
  let B := max L (max 1 (-log ε))
  have h₀ : L ≤ B := le_max_left _ _
  have h₁ : 1 ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have h₂ : -log ε ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
  apply (hw B (hL.trans_le h₀)).mono
  rintro i ⟨hv,hr,ht,hd⟩
  have hv' := h₁.trans hv.le
  refine ⟨h₀.trans_lt hv,(f i).e.d.outside.trans ?_,?_⟩
  · exact (exp_le_exp.mpr (show -(f i).e.d.rate ≤ log ε by linarith)).trans_eq (exp_log he)
  intro j hj
  have hV : 0 < V i := hL.trans (h₀.trans_lt hv)
  have h₃ := mul_le_mul hd (price hv' hb ht hk) (exp_pos _).le (by positivity)
  exact (pay i j hj).trans ((mul_le_mul_of_nonneg_left h₃
    (by positivity : 0 ≤ 2 * exp 2)).trans_eq (by rw [pow_add]; ring))

def Coarse (l : Filter ι) (V : ι → ℝ) (f : ι → Trial a b) (c : ℝ) (r : ℕ) :=
  Bound l V f c r (fun i => (f i).e.read (f i).n)

theorem Coarse.polynomial (w : Coarse l V f c r) (hb : 0 ≤ b) (hk : c*b ≤ k) :
    PolynomialAt l V (fun i => (f i).e.d.omit) (fun i => (f i).e.room) (r+k) :=
  Bound.polynomial w hb hk (fun i _ => (f i).count)

theorem threshold (w : Coarse l V f c r)
    (u : ((↑(r+k):ℝ)+2)*m < b →
      Nonempty (Patterns.Limit l V (fun i => (f i).e.d.omit) (fun i => (f i).e.room)
        a b (r+k+2)))
    (hm : 0 ≤ m) (hb : 0 ≤ b) (hk : c*b ≤ k) :
    b/((↑(r+k):ℝ)+2) ≤ m :=
  Patterns.at_rest u (w.polynomial hb hk) hm hb

end TraceOverlap.Band

#print axioms TraceOverlap.Band.Trial.count
#print axioms TraceOverlap.Band.Coarse.polynomial
#print axioms TraceOverlap.Band.threshold
