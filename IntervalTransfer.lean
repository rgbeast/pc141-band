module
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.ContinuousMap.Weierstrass
@[expose] public section
open Set Filter Topology Real
noncomputable section
namespace TraceOverlap.IntervalTest
open MeasureTheory
variable {μ : Measure (Icc (0:ℝ) 1)} [IsFiniteMeasure μ]
def reading (C : ℕ → ℝ) (p : Polynomial ℝ) :=
    ∑ j ∈ Finset.range (p.natDegree+1), p.coeff j * C j

def moment (μ : Measure (Icc (0:ℝ) 1)) (n : ℕ) :=
    ∫ x, (x:ℝ)^n ∂μ

theorem int_power (n : ℕ) :
    Integrable (fun x : Icc (0:ℝ) 1 => (x:ℝ)^n) μ :=
  (continuous_subtype_val.pow n).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem int_read (p : Polynomial ℝ) :
    (∫ x, p.eval (x:ℝ) ∂μ) = reading (moment μ) p := by
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [integral_finsetSum _ (fun i _ => (int_power i).const_mul (p.coeff i))]
  simp only [integral_const_mul,reading,moment]

theorem int_cts (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable (fun x : Icc (0:ℝ) 1 => f (x:ℝ)) μ :=
  (hf.comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
end TraceOverlap.IntervalTest
