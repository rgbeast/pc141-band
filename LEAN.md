# Formal proof guide

The [article](paper.pdf) uses $Y_n$ for the directed reading and $S_n$ for the single square. The main Lean namespace is `TraceOverlap.Band`. All sources are included. The test is conditional on spectral data and does not assume a Wilson upper bound as a theorem.

## Finite trace comparison

| Module | Entry points and role |
|---|---|
| [HeatCount](HeatCount.lean) | `Detector.Five.balance`, `Five.toData` and `Data.outside` in `TraceOverlap.Detector` handle the cold shift and discarded mass. The shared interface also assumes summability at $t+1,t+2$. |
| [TraceRecipe](TraceRecipe.lean) | `Recipe.total` evaluates a two-variable expression in moments. `restrict` proves locality in the finite triangle of indices. |
| [Majority](Majority.lean) | `accept` and `reject` prove the binomial tail estimates. |
| [EnergyGate](EnergyGate.lean) | `Window.gate_accept`, `gate_reject` and `gate_degree` treat the directed interval. |
| [SpectralRead](SpectralRead.lean) | `Experiment.moments` and `evaluate` implement ordered pairs and label equality for summable spectra. |
| [FromTraces](FromTraces.lean) | `Raw.coordinate`, `measurement` and `finite_read` connect the spectral coordinate and unshifted class traces. The input gives a spectral representation at all indices, the reading uses only a finite subset. |
| [BandBound](BandBound.lean) and [BandGap](BandGap.lean) | Bounds for the gate alone, `Trial` and `Bound.polynomial` for a cofinal set of measurements. |
| [Contrast](Contrast.lean) | `Window.contrast_low`, `contrast_high`, `contrast_zero`, `three` and `corrected_degree` implement $Q$ and its dispersion. |
| [Dispersion](Dispersion.lean) and [CorrectedGap](CorrectedGap.lean) | `Experiment.finite_signal`, `equal_zero`, `comparison` and `sandwich` give Theorem 1, including the adaptive degree. |
| [SingleSquare](SingleSquare.lean) | `Window.antisymmetric` and `square_degree` check the signed root and degree. `Experiment.single_count` and `single_upper` prove the bounds of Theorem 2. The upper proof sums a pointwise comparison and its transpose by the pair-swap equivalence. |

## Multiplicity and the conditional threshold

[IntervalTransfer](IntervalTransfer.lean) supplies moment integration lemmas. [MomentumTest](MomentumTest.lean) supplies the finite packet and matching estimates. [SectorCount](SectorCount.lean) uses these in `TraceOverlap.Patterns`.

* `Patterns.polynomial` constructs a polynomial nonpositive outside the chosen window on the whole real axis. `demand` captures a finite weighted piece through moment convergence. This allows negative energy differences at the finite cutoffs.
* `Witness.both` yields a matching and a count with different quantifiers. `Limit.inputs`, `from_moments` and `at_rest` convert finite records into a mass bound. In the article the moment variable is $e^{-\Delta_{ij}}$ and its weight is the average of $|v_{ij}(r)|^2$ over patterns.
* `corrected_threshold`, `from_broad` and `single_threshold` prove the conditional integer-exponent implication of Corollary 4. The abstract filter requires successful tests frequently at arbitrarily large volume and arbitrarily large cold omission rate. Both requirements hold on the intended cofinal tests when $V=P^3$ and $t=O(\log V)$.

The `Patterns.Limit` assumption includes a charged limiting measure, moment convergence and a procedure to turn each captured finite piece into a finite witness. It is supplied conditionally on paper. Its pattern size convention uses $V^{h-1}\le2M_P$, satisfied by the good sets of Section 4.3. For a general constant lower fraction one may adjust the finite constants. The Hilbert–Schmidt kernel realization, even-term comparison, geometric estimates, convolution and phase arguments, real-exponent refinement and Maxwell example are outside the Lean proof.

## Checks

[check.sh](verification/check.sh) runs [polynomial tests](verification/check_band.py), [rational boundary tests](verification/check_walls.py) and [free-field checks](verification/check_flux_example.py). The last include numerical integral-splitting and truncation diagnostics. Examples are separate from the proofs.

[Replay.lean](verification/Replay.lean) loads the external Mathlib and Lean base separately, replays local declarations, rejects project axioms and unsafe or partial declarations, and checks selected proof paths. Only `propext`, `Classical.choice` and `Quot.sound` are accepted as axioms in the full dependency closure. Counts in [results.txt](verification/results.txt) include generated declarations.
