-- trureturing-ref: 83f09341cbb0bcc9a12ebf34cc5329ef751faf20
import Target
import D5.S3.StatisticalMechanics.UnicyclicSkewnessMinimum
import Mathlib.Tactic

open scoped BigOperators Topology
open D5.S3.Quantum.Transport.StrongAbsorption.Foundations (powerSum)
open D5.S3.StatisticalMechanics

private theorem skewness_lt_one {N : ℕ} (hN : 2 ≤ N) (k : Fin N → ℝ)
    (hk : ∀ i, 0 < k i) : PtaszynskiSkewnessUpper.skewness k < 1 := by
  let p : Fin N → ℝ := fun i => (k i)⁻¹ / powerSum N 1 (fun j => (k j)⁻¹)
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  have hsum : ∑ i, p i = 1 :=
    (UnicyclicSkewnessMinimum.normalized_simplex (by omega) k hk).2
  have hp (i : Fin N) : 0 < p i := by
    dsimp [p, powerSum]
    exact div_pos (inv_pos.mpr (hk i))
      (Finset.sum_pos (fun j _ => pow_pos (inv_pos.mpr (hk j)) 1) Finset.univ_nonempty)
  have hlt (i : Fin N) : p i < 1 := by
    obtain ⟨j, hj⟩ := exists_ne i
    rw [← hsum]
    exact Finset.single_lt_sum hj (Finset.mem_univ i) (Finset.mem_univ j) (hp j)
      (fun l _ _ => (hp l).le)
  have hcube : (∑ i, p i ^ 3) < 1 := by
    rw [← hsum]
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => ?_)
    exact pow_lt_self_of_lt_one₀ (hp i) (hlt i) (by decide)
  have hcauchy : (∑ i, p i ^ 2) ^ 2 ≤ ∑ i, p i ^ 3 := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℝ) Finset.univ
      (r := fun i : Fin N => p i ^ 2) (f := p) (g := fun i => p i ^ 3)
      (fun i _ => (hp i).le) (fun i _ => pow_nonneg (hp i).le 3)
      (fun i _ => le_of_eq (by ring))
    simpa only [hsum, one_mul] using h
  change UnicyclicSkewnessMinimum.skewness k < 1
  rw [UnicyclicSkewnessMinimum.skewness_normalized]
  change 3 * (∑ i, p i ^ 2) ^ 2 - 2 * (∑ i, p i ^ 3) < 1
  linarith

private theorem exceptionalRates_pos {N : ℕ} {a : ℝ} (ha : 0 < a) (i : Fin N) :
    0 < PtaszynskiSkewnessUpper.exceptionalRates N a i := by
  unfold PtaszynskiSkewnessUpper.exceptionalRates
  split <;> positivity

private theorem skewness_exceptional {m : ℕ} {a : ℝ} (ha : 0 < a) :
    PtaszynskiSkewnessUpper.skewness (PtaszynskiSkewnessUpper.exceptionalRates (m + 1) a) =
      3 * (1 + (m : ℝ) * a ^ 2) ^ 2 / (1 + (m : ℝ) * a) ^ 4 -
        2 * (1 + (m : ℝ) * a ^ 3) / (1 + (m : ℝ) * a) ^ 3 := by
  have hs (j : ℕ) : PtaszynskiSkewnessUpper.inverseRateSum
      (PtaszynskiSkewnessUpper.exceptionalRates (m + 1) a) j = a⁻¹ ^ j + m := by
    simp [PtaszynskiSkewnessUpper.inverseRateSum, PtaszynskiSkewnessUpper.exceptionalRates,
      Fin.sum_univ_succ]
  unfold PtaszynskiSkewnessUpper.skewness
  rw [hs, hs, hs]
  field_simp (disch := positivity)

private theorem tendsto_exceptional (m : ℕ) :
    Filter.Tendsto
      (fun a => PtaszynskiSkewnessUpper.skewness
        (PtaszynskiSkewnessUpper.exceptionalRates (m + 1) a))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
  let f (a : ℝ) :=
    3 * (1 + (m : ℝ) * a ^ 2) ^ 2 / (1 + (m : ℝ) * a) ^ 4 -
      2 * (1 + (m : ℝ) * a ^ 3) / (1 + (m : ℝ) * a) ^ 3
  have hcont : ContinuousAt f 0 := by
    dsimp [f]
    fun_prop (disch := norm_num)
  have hlim : Filter.Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    have hf0 : f 0 = 1 := by norm_num [f]
    rw [← hf0]
    exact hcont.continuousWithinAt.tendsto
  apply Filter.Tendsto.congr' _ hlim
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with a ha
  exact (skewness_exceptional ha).symm

theorem wishpool_solution : wishpool_target_prop := by
  intro N hN
  cases N with
  | zero => omega
  | succ m =>
    have hlim := tendsto_exceptional m
    refine ⟨fun k hk => skewness_lt_one hN k hk, ⟨?_, ?_⟩, hlim⟩
    · rintro _ ⟨k, hk, rfl⟩
      exact (skewness_lt_one hN k hk).le
    · intro b hb
      apply le_of_tendsto hlim
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with a ha
      exact hb ⟨_, exceptionalRates_pos ha, rfl⟩
