import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IsLUB
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators Topology

/-- Power sums of inverse clockwise transition rates. -/
noncomputable def PtaszynskiSkewnessUpper.inverseRateSum {N : ℕ}
    (k : Fin N → ℝ) (j : ℕ) : ℝ :=
  ∑ i, (k i)⁻¹ ^ j

/-- The third scaled winding-current cumulant divided by the first. -/
noncomputable def PtaszynskiSkewnessUpper.skewness {N : ℕ} (k : Fin N → ℝ) : ℝ :=
  3 * PtaszynskiSkewnessUpper.inverseRateSum k 2 ^ 2 /
      PtaszynskiSkewnessUpper.inverseRateSum k 1 ^ 4 -
    2 * PtaszynskiSkewnessUpper.inverseRateSum k 3 /
      PtaszynskiSkewnessUpper.inverseRateSum k 1 ^ 3

/-- The one-exceptional-rate family with common rate one. -/
def PtaszynskiSkewnessUpper.exceptionalRates (N : ℕ) (a : ℝ) (i : Fin N) : ℝ :=
  if i.val = 0 then a else 1

/-- The upper endpoint in Eq. (76) for each fixed cycle size. -/
def wishpool_target_prop : Prop :=
  ∀ N : ℕ, 2 ≤ N →
    (∀ k : Fin N → ℝ, (∀ i, 0 < k i) → PtaszynskiSkewnessUpper.skewness k < 1) ∧
    IsLUB {s : ℝ | ∃ k : Fin N → ℝ, (∀ i, 0 < k i) ∧
      s = PtaszynskiSkewnessUpper.skewness k} 1 ∧
    Filter.Tendsto
      (fun a => PtaszynskiSkewnessUpper.skewness
        (PtaszynskiSkewnessUpper.exceptionalRates N a))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ))
