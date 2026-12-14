import Pillar1_EntropyLogConvexity
import Pillar2_ContractionPermanent
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Exact Rational Bernstein & Shifted-Polynomial Certificates for ALL Regimes (`k = 3, 4, 5, ≥ 6`)

Lean formalization of ALL analytic and polynomial scalar inequalities for Theorem B:
1. Exact rational Zhang Eq. (B.7) log series bounds proved directly via calculus, certifying all
   transcendental log constants (`α_3 = 29/100`, `α_4 = 5/6`, `α_5 = 6/5`, `α_6 = 21/10`,
   `log(3/2) < 811/2000`, `log 2 < 1733/2500`, `log(41/20) < 7179/10000`, etc.).
2. Complete unconditional proofs of Zhang Appendix C bounds (`C.2`, `C.3`, `C.4`, `C.16`),
   exact rational check `454379/1537500 > 591/2000` (Eq. C.12), AND a direct 30-interval
   convexity/concavity rational integral certification of `g(21/20) > 591/2000` (zero Euler
   constant, zero DLMF).
3. Exact integer homogeneous Bernstein and shifted-ray polynomial positivity across ALL four
   regimes (`k = 3, 4, 5, ≥ 6`) covering `(0, ∞)` with strict overlap `5/3 < x(21/20) < 42/25`.
4. Exact rational endpoint certifications for `F_4, F_5, F_6` at `r = 21/20` and `F_3` at `x = 5/2`.
5. Unified master scalar theorem `scalar_gap_all_kge3`:
   for all `k ≥ 3` and all `r > 0`,
     `(1 / 2) * log (1 + r^2) < k * h(u(r) + γ_k^* r u(r); u(r))`.
-/

open scoped BigOperators Topology
open Real Set

namespace MarcusDiagonal

/-! ### Section 1: Zhang Eq. (B.7) Exact Rational Log Series & Elementary Bounds -/

/-- Partial sum `2 ∑_{j=0}^N w^{2j+1} / (2j+1)` of `log((1 + w) / (1 - w))`. -/
noncomputable def logSeriesPartial (N : ℕ) (w : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), (2 : ℝ) * w ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)

lemma hasDerivAt_logSeriesPartial (N : ℕ) (t : ℝ) :
    HasDerivAt (logSeriesPartial N) (∑ j ∈ Finset.range (N + 1), (2 : ℝ) * t ^ (2 * j)) t := by
  unfold logSeriesPartial
  refine HasDerivAt.fun_sum fun j _ => ?_
  have hne : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hpow : HasDerivAt (fun y : ℝ => y ^ (2 * j + 1)) (((2 * j + 1 : ℕ) : ℝ) * t ^ (2 * j)) t := by
    simpa [Nat.add_sub_cancel] using hasDerivAt_pow (2 * j + 1) t
  convert (hpow.const_mul (2 : ℝ)).div_const ((2 * j + 1 : ℕ) : ℝ) using 1
  field_simp [hne]

lemma sum_even_pow_eq (N : ℕ) {t : ℝ} (ht : t ^ 2 ≠ 1) :
    (∑ j ∈ Finset.range (N + 1), (2 : ℝ) * t ^ (2 * j)) =
      2 * (1 - t ^ (2 * N + 2)) / (1 - t ^ 2) := by
  rw [← Finset.mul_sum]
  have hpow : ∀ j, t ^ (2 * j) = (t ^ 2) ^ j := fun j => by rw [pow_mul]
  simp_rw [hpow]
  rw [geom_sum_eq ht]
  have hne : 1 - t ^ 2 ≠ 0 := sub_ne_zero.mpr ht.symm
  have hne' : t ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr ht
  have hpow2 : (t ^ 2) ^ (N + 1) = t ^ (2 * N + 2) := by rw [← pow_mul]; ring_nf
  rw [hpow2]
  field_simp [hne, hne']
  ring

lemma hasDerivAt_log_one_add_div_one_sub {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    HasDerivAt (fun y => Real.log ((1 + y) / (1 - y))) (2 / (1 - t ^ 2)) t := by
  have hp : 0 < 1 + t := by linarith
  have hm : 0 < 1 - t := by linarith
  have hdiv : HasDerivAt (fun y => (1 + y) / (1 - y)) (2 / (1 - t) ^ 2) t := by
    have hnum : HasDerivAt (fun y => 1 + y) 1 t := by simpa using (hasDerivAt_id t).const_add 1
    have hden : HasDerivAt (fun y => 1 - y) (-1) t := by simpa using (hasDerivAt_id t).const_sub 1
    convert hnum.div hden hm.ne' using 1
    ring
  have harg : (1 + t) / (1 - t) ≠ 0 := (div_pos hp hm).ne'
  convert hdiv.log harg using 1
  field_simp [hp.ne', hm.ne', show 1 - t ^ 2 ≠ 0 by nlinarith]
  ring

/-- **Zhang Eq. (B.7) Lower Bound:** For all `z > 1` and `N : ℕ`,
    `2 ∑_{j=0}^N w^{2j+1}/(2j+1) < log z` where `w = (z - 1) / (z + 1)`. -/
theorem log_gt_series {z : ℝ} (hz : 1 < z) (N : ℕ) :
    logSeriesPartial N ((z - 1) / (z + 1)) < Real.log z := by
  set w : ℝ := (z - 1) / (z + 1)
  have hw0 : 0 < w := div_pos (by linarith) (by linarith)
  have hw1 : w < 1 := by
    dsimp [w]; rw [div_lt_one (by linarith)]; linarith
  have hzw : (1 + w) / (1 - w) = z := by
    dsimp [w]
    have h1 : (z + 1 : ℝ) ≠ 0 := by linarith
    field_simp [h1]
    ring
  let F : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - logSeriesPartial N t
  have hF0 : F 0 = 0 := by
    simp [F, logSeriesPartial]
  have hderiv : ∀ t ∈ Icc (0 : ℝ) w, HasDerivAt F (2 * t ^ (2 * N + 2) / (1 - t ^ 2)) t := by
    intro t ht
    have ht1 : -1 < t := by linarith [ht.1]
    have ht2 : t < 1 := by linarith [ht.2]
    have ht_sq : t ^ 2 ≠ 1 := by nlinarith [ht.1, ht2]
    convert (hasDerivAt_log_one_add_div_one_sub ht1 ht2).sub (hasDerivAt_logSeriesPartial N t) using 1
    rw [sum_even_pow_eq N ht_sq]
    have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht2]
    field_simp [hne]
    ring
  have hmono : StrictMonoOn F (Icc 0 w) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 w)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht_mem : t ∈ Icc 0 w := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      rw [(hderiv t ht_mem).deriv]
      have ht0 : 0 < t := ht.1
      have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hw1]
      positivity
  have hpos : 0 < F w := by
    rw [← hF0]
    exact hmono (left_mem_Icc.mpr (le_of_lt hw0)) (right_mem_Icc.mpr (le_of_lt hw0)) hw0
  dsimp only [F] at hpos
  rw [hzw] at hpos
  linarith

/-- **Zhang Eq. (B.7) Upper Bound:** For all `z > 1` and `N : ℕ`,
    `log z ≤ 2 ∑_{j=0}^N w^{2j+1}/(2j+1) + 2 w^{2N+3} / ((2N+3)(1 - w^2))`
    where `w = (z - 1) / (z + 1)`. -/
theorem log_le_series_add_rem {z : ℝ} (hz : 1 < z) (N : ℕ) :
    Real.log z ≤
      logSeriesPartial N ((z - 1) / (z + 1)) +
        2 * ((z - 1) / (z + 1)) ^ (2 * N + 3) /
          (((2 * N + 3 : ℕ) : ℝ) * (1 - ((z - 1) / (z + 1)) ^ 2)) := by
  set w : ℝ := (z - 1) / (z + 1)
  have hw0 : 0 < w := div_pos (by linarith) (by linarith)
  have hw1 : w < 1 := by
    dsimp [w]; rw [div_lt_one (by linarith)]; linarith
  have hzw : (1 + w) / (1 - w) = z := by
    dsimp [w]
    have h1 : (z + 1 : ℝ) ≠ 0 := by linarith
    field_simp [h1]
    ring
  have hdenw : 0 < 1 - w ^ 2 := by nlinarith
  let G : ℝ → ℝ := fun t =>
    2 * t ^ (2 * N + 3) / (((2 * N + 3 : ℕ) : ℝ) * (1 - w ^ 2)) -
      (Real.log ((1 + t) / (1 - t)) - logSeriesPartial N t)
  have hG0 : G 0 = 0 := by
    simp [G, logSeriesPartial]
  have hderiv : ∀ t ∈ Icc (0 : ℝ) w,
      HasDerivAt G (2 * t ^ (2 * N + 2) / (1 - w ^ 2) - 2 * t ^ (2 * N + 2) / (1 - t ^ 2)) t := by
    intro t ht
    have ht1 : -1 < t := by linarith [ht.1]
    have ht2 : t < 1 := by linarith [ht.2]
    have ht_sq : t ^ 2 ≠ 1 := by nlinarith [ht.1, ht2]
    have hpow : HasDerivAt (fun y : ℝ => y ^ (2 * N + 3))
        (((2 * N + 3 : ℕ) : ℝ) * t ^ (2 * N + 2)) t := by
      simpa [Nat.add_sub_cancel] using hasDerivAt_pow (2 * N + 3) t
    have hterm1 : HasDerivAt
        (fun y : ℝ => 2 * y ^ (2 * N + 3) / (((2 * N + 3 : ℕ) : ℝ) * (1 - w ^ 2)))
        (2 * t ^ (2 * N + 2) / (1 - w ^ 2)) t := by
      convert (hpow.const_mul (2 : ℝ)).div_const (((2 * N + 3 : ℕ) : ℝ) * (1 - w ^ 2)) using 1
      have hne : ((2 * N + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne, hdenw.ne']
    have hterm2 : HasDerivAt (fun y => Real.log ((1 + y) / (1 - y)) - logSeriesPartial N y)
        (2 * t ^ (2 * N + 2) / (1 - t ^ 2)) t := by
      convert (hasDerivAt_log_one_add_div_one_sub ht1 ht2).sub (hasDerivAt_logSeriesPartial N t) using 1
      rw [sum_even_pow_eq N ht_sq]
      have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht2]
      field_simp [hne]
      ring
    exact hterm1.sub hterm2
  have hmono : MonotoneOn G (Icc 0 w) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 w)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht_mem : t ∈ Icc 0 w := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      rw [(hderiv t ht_mem).deriv, sub_nonneg]
      have hdent : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hw1]
      have hle_den : 1 - w ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hnum_nn : 0 ≤ 2 * t ^ (2 * N + 2) := by
        have ht0 : 0 ≤ t := le_of_lt ht.1
        positivity
      exact div_le_div_of_nonneg_left hnum_nn hdenw hle_den
  have hnn : 0 ≤ G w := by
    rw [← hG0]
    exact hmono (left_mem_Icc.mpr (le_of_lt hw0)) (right_mem_Icc.mpr (le_of_lt hw0)) (le_of_lt hw0)
  dsimp only [G] at hnn
  rw [hzw] at hnn
  linarith

/-- Exact rational log lower bound `2 w + (2/3) w^3 < log(1 + x)` (`w = x / (2 + x)`) for `x > 0`. -/
lemma log_one_add_gt_w3 {x : ℝ} (hx : 0 < x) :
    2 * (x / (2 + x)) + (2 / 3 : ℝ) * (x / (2 + x)) ^ 3 < Real.log (1 + x) := by
  have h := log_gt_series (z := 1 + x) (by linarith) 1
  have hw : (1 + x - 1) / (1 + x + 1) = x / (2 + x) := by ring_nf
  rw [hw] at h
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

/-- Exact rational log constants certified directly from Zhang Eq. (B.7). -/
lemma log_four_thirds_lt : Real.log (4 / 3 : ℝ) < 29 / 100 := by
  have h := log_le_series_add_rem (z := (4 / 3 : ℝ)) (by norm_num) 0
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

lemma log_three_halves_lt : Real.log (3 / 2 : ℝ) < 811 / 2000 := by
  have h := log_le_series_add_rem (z := (3 / 2 : ℝ)) (by norm_num) 1
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

lemma two_mul_log_three_halves_lt : 2 * Real.log (3 / 2 : ℝ) < 5 / 6 := by
  linarith [log_three_halves_lt]

lemma five_halves_mul_log_eight_fifths_lt : (5 / 2 : ℝ) * Real.log (8 / 5 : ℝ) < 6 / 5 := by
  have h := log_le_series_add_rem (z := (8 / 5 : ℝ)) (by norm_num) 0
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

lemma log_two_lt : Real.log (2 : ℝ) < 1733 / 2500 := by
  have h := log_le_series_add_rem (z := (2 : ℝ)) (by norm_num) 2
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

lemma three_mul_log_two_lt : 3 * Real.log (2 : ℝ) < 21 / 10 := by
  linarith [log_two_lt]

lemma log_41_20_lt : Real.log (41 / 20 : ℝ) < 7179 / 10000 := by
  have h := log_le_series_add_rem (z := (41 / 20 : ℝ)) (by norm_num) 2
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

lemma log_841_400_lt : Real.log (841 / 400 : ℝ) < 7432 / 10000 := by
  have h := log_le_series_add_rem (z := (841 / 400 : ℝ)) (by norm_num) 2
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

lemma log_49_24_gt : (7137 / 10000 : ℝ) < Real.log (49 / 24 : ℝ) := by
  have h := log_gt_series (z := (49 / 24 : ℝ)) (by norm_num) 3
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

lemma log_7_3_gt : (1059 / 1250 : ℝ) < Real.log (7 / 3 : ℝ) := by
  have h := log_gt_series (z := (7 / 3 : ℝ)) (by norm_num) 3
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

lemma log_133_52_gt : (9391 / 10000 : ℝ) < Real.log (133 / 52 : ℝ) := by
  have h := log_gt_series (z := (133 / 52 : ℝ)) (by norm_num) 5
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

lemma log_39_14_gt : (2049 / 2000 : ℝ) < Real.log (39 / 14 : ℝ) := by
  have h := log_gt_series (z := (39 / 14 : ℝ)) (by norm_num) 6
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

lemma log_2801_1152_lt : Real.log (2801 / 1152 : ℝ) < 1777 / 2000 := by
  have h := log_le_series_add_rem (z := (2801 / 1152 : ℝ)) (by norm_num) 3
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

lemma log_150985_48672_lt : Real.log (150985 / 48672 : ℝ) < 11321 / 10000 := by
  have h := log_le_series_add_rem (z := (150985 / 48672 : ℝ)) (by norm_num) 4
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

lemma log_1008981_264992_lt : Real.log (1008981 / 264992 : ℝ) < 1337 / 1000 := by
  have h := log_le_series_add_rem (z := (1008981 / 264992 : ℝ)) (by norm_num) 7
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

lemma log_821_196_lt : Real.log (821 / 196 : ℝ) < 1433 / 1000 := by
  have h := log_le_series_add_rem (z := (821 / 196 : ℝ)) (by norm_num) 3
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

lemma log_11_3_lt : Real.log (11 / 3 : ℝ) < 33 / 28 + 29 / 240 := by
  have h := log_le_series_add_rem (z := (11 / 3 : ℝ)) (by norm_num) 4
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

lemma log_two_gt : (1 - 37 / 120 : ℝ) < Real.log (2 : ℝ) := by
  have h := log_gt_series (z := (2 : ℝ)) (by norm_num) 2
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

lemma log_2677_1000_gt : (1677 / 1000 - 52 / 75 : ℝ) < Real.log (2677 / 1000 : ℝ) := by
  have h := log_gt_series (z := (2677 / 1000 : ℝ)) (by norm_num) 3
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

lemma log_26763_10000_lt : Real.log (26763 / 10000 : ℝ) < 98445 / 100000 := by
  have h := log_le_series_add_rem (z := (26763 / 10000 : ℝ)) (by norm_num) 3
  unfold logSeriesPartial at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  norm_num at h
  linarith

/-- Cubic Taylor lower bound `1 - b + b^2/2 - b^3/6 < exp(-b)` valid for ALL `b > 0`. -/
lemma exp_neg_gt_cubic {b : ℝ} (hb : 0 < b) :
    1 - b + b ^ 2 / 2 - b ^ 3 / 6 < Real.exp (-b) := by
  have h1 : ∀ t > (0 : ℝ), 1 - t < Real.exp (-t) := by
    intro t ht
    have := Real.add_one_lt_exp (neg_ne_zero.mpr ht.ne')
    linarith
  have h2 : ∀ t > (0 : ℝ), 0 < Real.exp (-t) - (1 - t) := fun t ht => sub_pos.mpr (h1 t ht)
  let g2 : ℝ → ℝ := fun t => (1 - t + t ^ 2 / 2) - Real.exp (-t)
  have hg2_pos : ∀ t > (0 : ℝ), 0 < g2 t := by
    intro t ht
    have hderiv : ∀ y, HasDerivAt g2 (Real.exp (-y) - (1 - y)) y := by
      intro y
      have he : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-y)) y := by
        simpa using (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_id y).neg
      have hp : HasDerivAt (fun s => 1 - s + s ^ 2 / 2) (-1 + y) y := by
        have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) y y := by
          convert (hasDerivAt_pow 2 y).div_const 2 using 1; ring
        convert ((hasDerivAt_id y).const_sub 1).add hsq using 1
      convert hp.sub he using 1; ring
    have hmono : StrictMonoOn g2 (Ici 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici 0)
      · exact fun y _ => (hderiv y).continuousAt.continuousWithinAt
      · intro y hy; rw [interior_Ici] at hy; rw [(hderiv y).deriv]; exact h2 y (mem_Ioi.mp hy)
    have h0 : g2 0 = 0 := by simp [g2]
    rw [← h0]; exact hmono self_mem_Ici (le_of_lt ht) ht
  let g3 : ℝ → ℝ := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
  have hderiv3 : ∀ y, HasDerivAt g3 (g2 y) y := by
    intro y
    have he : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-y)) y := by
      simpa using (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_id y).neg
    have hp : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2 - s ^ 3 / 6) (-1 + y - y ^ 2 / 2) y := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) y y := by
        convert (hasDerivAt_pow 2 y).div_const 2 using 1; ring
      have hcu : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (y ^ 2 / 2) y := by
        convert (hasDerivAt_pow 3 y).div_const 6 using 1; ring
      convert (((hasDerivAt_id y).const_sub 1).add hsq).sub hcu using 1
    convert he.sub hp using 1; dsimp [g2]; ring
  have hmono3 : StrictMonoOn g3 (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun y _ => (hderiv3 y).continuousAt.continuousWithinAt
    · intro y hy; rw [interior_Ici] at hy; rw [(hderiv3 y).deriv]; exact hg2_pos y (mem_Ioi.mp hy)
  have h0 : g3 0 = 0 := by simp [g3]
  have hpos : 0 < g3 b := by rw [← h0]; exact hmono3 self_mem_Ici (le_of_lt hb) hb
  dsimp only [g3] at hpos
  linarith

/-- Cubic Taylor upper bound `log(1 + y) < y - y^2 / 2 + y^3 / 3` for all `y > 0`. -/
lemma log_one_add_lt_cubic {y : ℝ} (hy : 0 < y) :
    Real.log (1 + y) < y - y ^ 2 / 2 + y ^ 3 / 3 := by
  let f : ℝ → ℝ := fun t => t - t ^ 2 / 2 + t ^ 3 / 3 - Real.log (1 + t)
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt f (t ^ 3 / (1 + t)) t := by
    intro t ht
    have h1 : (1 + t : ℝ) ≠ 0 := by linarith [mem_Ici.mp ht]
    have hlog : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa [one_div] using ((hasDerivAt_id t).const_add 1).log h1
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
    have hcu : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t := by
      convert (hasDerivAt_pow 3 t).div_const 3 using 1; ring
    convert (((hasDerivAt_id t).sub hsq).add hcu).sub hlog using 1
    field_simp [h1]; ring
  have hmono : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Ici] at ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      rw [(hderiv t (mem_Ici.mpr (le_of_lt ht0))).deriv]; positivity
  have hpos : 0 < f y := by rw [← hf0]; exact hmono self_mem_Ici (le_of_lt hy) hy
  dsimp only [f] at hpos; linarith

/-- Tangent upper bound `log(1 + y) ≤ log(1 + y₀) + (y - y₀) / (1 + y₀)` for `y, y₀ > -1`. -/
lemma log_one_add_le_tangent {y y₀ : ℝ} (hy : -1 < y) (hy₀ : -1 < y₀) :
    Real.log (1 + y) ≤ Real.log (1 + y₀) + (y - y₀) / (1 + y₀) := by
  have hp : 0 < 1 + y := by linarith
  have hp0 : 0 < 1 + y₀ := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hp hp0)
  rw [Real.log_div hp.ne' hp0.ne'] at h
  have halg : (1 + y) / (1 + y₀) - 1 = (y - y₀) / (1 + y₀) := by field_simp [hp0.ne']; ring
  linarith

/-- Chord lower bound for concave `r ↦ log(1 + r)` on `[a, b]`. -/
lemma log_one_add_ge_chord {a b r : ℝ} (ha : -1 < a) (hab : a < b) (har : a ≤ r) (hrb : r ≤ b) :
    Real.log (1 + a) + (Real.log (1 + b) - Real.log (1 + a)) * (r - a) / (b - a) ≤
      Real.log (1 + r) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  set s : ℝ := (r - a) / (b - a)
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr har) (le_of_lt hba)
  have hs1 : 0 ≤ 1 - s := by
    dsimp [s]; rw [sub_nonneg, div_le_one hba]; linarith
  have h1a : 0 < 1 + a := by linarith
  have h1b : 0 < 1 + b := by linarith
  have hcomb : (1 - s) * (1 + a) + s * (1 + b) = 1 + r := by
    dsimp [s]; field_simp [hba.ne']; ring
  have hw := Real.geom_mean_le_arith_mean2_weighted hs1 hs0 (le_of_lt h1a) (le_of_lt h1b) (by ring)
  rw [hcomb] at hw
  have hlog := Real.log_le_log (by positivity) hw
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow h1a, Real.log_rpow h1b] at hlog
  have hrew : (1 - s) * Real.log (1 + a) + s * Real.log (1 + b) =
      Real.log (1 + a) + (Real.log (1 + b) - Real.log (1 + a)) * (r - a) / (b - a) := by
    dsimp [s]; field_simp [hba.ne']; ring
  linarith

/-! ### Section 2: Unconditional Proofs of Zhang Appendix C (`C.2`, `C.3`, `C.4`, `C.12`, `C.16`) -/

/-- Auxiliary function `E(x) = x^2 (1 + r(x)) / (x + 2) * (1 - (1 + β(x)) e^{-β(x)})`. -/
noncomputable def E_fn (x : ℝ) : ℝ :=
  x ^ 2 * (1 + rOfX x) / (x + 2) * (1 - (1 + beta x) * Real.exp (-beta x))

/-- Exact derivative `g'(r) = 2 (D(x(r)) + E(x(r))) / (1 + r)^2`. -/
noncomputable def gDeriv (r : ℝ) : ℝ :=
  2 * (D_fn (xOfR r) + E_fn (xOfR r)) / (1 + r) ^ 2

lemma g_fn_zero : g_fn 0 = 0 := by
  simp [g_fn, xOfR_zero, Phi, D_fn]

lemma continuousOn_xOfR : ContinuousOn xOfR (Ici 0) := by
  unfold xOfR
  fun_prop

lemma continuousOn_g_fn : ContinuousOn g_fn (Ici 0) := by
  unfold g_fn Phi D_fn
  have hD : ContinuousOn (fun r => xOfR r - Real.log (1 + xOfR r)) (Ici 0) := by
    refine continuousOn_xOfR.sub ?_
    refine ContinuousOn.log (continuousOn_const.add continuousOn_xOfR) ?_
    intro r hr; linarith [xOfR_nonneg (mem_Ici.mp hr)]
  have hint : Continuous (fun y => ∫ t in (0 : ℝ)..y, phiIntegrand t) :=
    intervalIntegral.continuous_primitive (fun a b => continuous_phiIntegrand.intervalIntegrable a b) 0
  have hPhi : ContinuousOn (fun r => (xOfR r - Real.log (1 + xOfR r)) -
      ∫ t in (0 : ℝ)..xOfR r, phiIntegrand t) (Ici 0) :=
    hD.sub (hint.comp_continuousOn continuousOn_xOfR)
  have hdiv : ContinuousOn (fun r => (xOfR r - Real.log (1 + xOfR r)) / (1 + r)) (Ici 0) :=
    hD.div (continuousOn_const.add continuousOn_id) (fun r hr => by linarith [mem_Ici.mp hr])
  exact continuousOn_const.mul (hPhi.sub hdiv)

lemma hasDerivAt_xOfR {r : ℝ} (hr : 0 < r) :
    HasDerivAt xOfR ((1 + xOfR r) ^ 2 / (xOfR r * (xOfR r + 2))) r := by
  unfold xOfR
  have hrad_pos : 0 < r ^ 2 + 4 * r := by nlinarith
  have hinner : HasDerivAt (fun y : ℝ => y ^ 2 + 4 * y) (2 * r + 4) r := by
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
    have h2 : HasDerivAt (fun y : ℝ => 4 * y) 4 r := by simpa using (hasDerivAt_id r).const_mul 4
    exact h1.add h2
  have hsqrt : HasDerivAt (fun y : ℝ => Real.sqrt (y ^ 2 + 4 * y))
      ((2 * r + 4) / (2 * Real.sqrt (r ^ 2 + 4 * r))) r := by
    have hfun : (fun y : ℝ => Real.sqrt (y ^ 2 + 4 * y)) = fun y => (y ^ 2 + 4 * y) ^ (1 / 2 : ℝ) :=
      funext fun y => Real.sqrt_eq_rpow _
    rw [hfun]
    have hrp := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hrad_pos.ne')).comp r hinner
    convert hrp using 1
    have h12 : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by ring
    rw [h12, Real.rpow_neg (le_of_lt hrad_pos), ← Real.sqrt_eq_rpow]
    field_simp [(Real.sqrt_pos.mpr hrad_pos).ne']
  have hx_pos : 0 < xOfR r := xOfR_pos hr
  have hsq : xOfR r ^ 2 = r * (1 + xOfR r) := xOfR_sq (le_of_lt hr)
  have h2x : Real.sqrt (r ^ 2 + 4 * r) = 2 * xOfR r - r := by
    dsimp [xOfR]; ring
  convert ((hasDerivAt_id r).add hsqrt).div_const 2 using 1
  set x : ℝ := xOfR r
  clear_value x
  have hx2 : (x + 2 : ℝ) ≠ 0 := by linarith
  have h1x : (1 + x : ℝ) ≠ 0 := by linarith
  have hrad_eq : Real.sqrt (r ^ 2 + 4 * r) = x * (x + 2) / (1 + x) := by
    rw [h2x]
    field_simp [h1x]
    nlinarith [hsq]
  rw [hrad_eq]
  have hr_eq : r = x ^ 2 / (1 + x) := by
    field_simp [h1x]; linarith [hsq]
  rw [hr_eq]
  field_simp [hx_pos.ne', hx2, h1x]
  ring

lemma hasDerivAt_g_fn {r : ℝ} (hr : 0 < r) :
    HasDerivAt g_fn (gDeriv r) r := by
  unfold g_fn
  set x := xOfR r
  have hx : 0 < x := xOfR_pos hr
  have h1r : (1 + r : ℝ) ≠ 0 := by linarith
  have h1x : (1 + x : ℝ) ≠ 0 := by linarith
  have hx2 : (x + 2 : ℝ) ≠ 0 := by linarith
  have hr_eq : r = rOfX x := (rOfX_xOfR (le_of_lt hr)).symm
  have hdx := hasDerivAt_xOfR hr
  have hPhi : HasDerivAt (fun y => Phi (xOfR y))
      (A_fn x * ((1 + x) ^ 2 / (x * (x + 2)))) r := by
    simpa [Function.comp_def] using (hasDerivAt_Phi hx).comp r hdx
  have hD : HasDerivAt (fun y => D_fn (xOfR y))
      ((x / (1 + x)) * ((1 + x) ^ 2 / (x * (x + 2)))) r := by
    simpa [Function.comp_def] using (hasDerivAt_D_fn (by linarith)).comp r hdx
  have hdiv : HasDerivAt (fun y => D_fn (xOfR y) / (1 + y))
      ((((x / (1 + x)) * ((1 + x) ^ 2 / (x * (x + 2)))) * (1 + r) - D_fn x * 1) / (1 + r) ^ 2) r :=
    hD.div ((hasDerivAt_id r).const_add 1) h1r
  convert (hPhi.sub hdiv).const_mul 2 using 1
  unfold gDeriv E_fn A_fn beta
  have hx_def : xOfR r = x := rfl
  rw [hx_def]
  clear_value x
  rw [hr_eq]
  unfold rOfX
  have h1rx : (1 + x ^ 2 / (1 + x) : ℝ) ≠ 0 := by
    have : 0 < 1 + x ^ 2 / (1 + x) := by positivity
    exact this.ne'
  field_simp [hx.ne', h1x, hx2, h1rx]
  ring

/-- **Zhang Eq. (C.2):** For all `0 < r ≤ 1/2`, `g(r) > (9/10) (r / (1 + r))^2`. -/
theorem zhang_C2 {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) :
    (9 / 10 : ℝ) * (r / (1 + r)) ^ 2 < g_fn r := by
  let F : ℝ → ℝ := fun y => g_fn y - (9 / 10 : ℝ) * (y / (1 + y)) ^ 2
  have hF0 : F 0 = 0 := by simp [F, g_fn_zero]
  have hD_lb : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 * (x + 5) / (10 * (1 + x)) ≤ D_fn x := by
    intro x hx0 hx1
    let H : ℝ → ℝ := fun t => D_fn t - t ^ 2 * (t + 5) / (10 * (1 + t))
    have hH0 : H 0 = 0 := by simp [H, D_fn]
    have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt H (t ^ 2 * (1 - t) / (5 * (1 + t) ^ 2)) t := by
      intro t ht
      have h1 : (1 + t : ℝ) ≠ 0 := by linarith [ht.1]
      have hnum : HasDerivAt (fun s : ℝ => s ^ 2 * (s + 5)) (2 * t * (t + 5) + t ^ 2 * 1) t := by
        have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
        exact hsq.mul ((hasDerivAt_id t).add_const 5)
      have hden : HasDerivAt (fun s : ℝ => 10 * (1 + s)) 10 t := by
        simpa using ((hasDerivAt_id t).const_add 1).const_mul 10
      convert (hasDerivAt_D_fn (by linarith [ht.1])).sub (hnum.div hden (by linarith [ht.1])) using 1
      field_simp [h1]; ring
    have hm : MonotoneOn H (Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hd t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).deriv]
        have h1 : 0 ≤ 1 - t := by linarith [ht.2]
        have h2 : 0 < 1 + t := by linarith [ht.1]
        positivity
    have hnn : 0 ≤ H x := by rw [← hH0]; exact hm (left_mem_Icc.mpr zero_le_one) ⟨le_of_lt hx0, hx1⟩ (le_of_lt hx0)
    dsimp only [H] at hnn; linarith
  have hderiv : ∀ y ∈ Ioo (0 : ℝ) (1 / 2),
      HasDerivAt F (gDeriv y - (9 / 5 : ℝ) * y / (1 + y) ^ 3) y := by
    intro y hy
    have h1 : (1 + y : ℝ) ≠ 0 := by linarith [hy.1]
    have hq : HasDerivAt (fun s => s / (1 + s)) (1 / (1 + y) ^ 2) y := by
      convert (hasDerivAt_id y).div ((hasDerivAt_id y).const_add 1) h1 using 1
      dsimp [id]; ring
    have hq2 : HasDerivAt (fun s => (9 / 10 : ℝ) * (s / (1 + s)) ^ 2)
        ((9 / 5 : ℝ) * y / (1 + y) ^ 3) y := by
      convert (hq.pow 2).const_mul (9 / 10 : ℝ) using 1
      norm_num; field_simp [h1]; ring
    exact (hasDerivAt_g_fn hy.1).sub hq2
  have hcont : ContinuousOn F (Icc 0 (1 / 2)) := by
    refine (continuousOn_g_fn.mono (fun y hy => hy.1)).sub ?_
    refine continuousOn_const.mul ((continuousOn_id.div (continuousOn_const.add continuousOn_id)
      (fun y hy => by dsimp; linarith [hy.1])).pow 2)
  have hmono : StrictMonoOn F (Icc 0 (1 / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2)) hcont
    intro y hy
    rw [interior_Icc] at hy
    rw [(hderiv y hy).deriv]
    set x := xOfR y
    have hx0 : 0 < x := xOfR_pos hy.1
    have hx1 : x ≤ 1 := by
      have h1 : xOfR (1 / 2) = 1 := by
        have := xOfR_rOfX (x := (1 : ℝ)) zero_le_one
        unfold rOfX at this; norm_num at this; exact this
      rw [← h1]
      exact (xOfR_strictMonoOn.monotoneOn) (le_of_lt hy.1) (by norm_num) (le_of_lt hy.2)
    have hy_eq : y = rOfX x := (rOfX_xOfR (le_of_lt hy.1)).symm
    have hb_ge : (1 / 2 : ℝ) ≤ beta x := by
      unfold beta
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    -- `(1 + β)^2 exp(-β) ≤ 4 / e < 3 / 2`
    have hexp_b : (1 + beta x) ^ 2 * Real.exp (-beta x) < 3 / 2 := by
      have hlin : (1 + beta x) / 2 ≤ Real.exp ((beta x - 1) / 2) := by
        have := Real.add_one_le_exp ((beta x - 1) / 2)
        linarith
      have hsq : ((1 + beta x) / 2) ^ 2 ≤ Real.exp (beta x - 1) := by
        have hnn : 0 ≤ (1 + beta x) / 2 := by linarith
        calc ((1 + beta x) / 2) ^ 2
            ≤ Real.exp ((beta x - 1) / 2) ^ 2 := pow_le_pow_left₀ hnn hlin 2
          _ = Real.exp (beta x - 1) := by rw [← Real.exp_nat_mul]; ring_nf
      have he1 : (8 / 3 : ℝ) < Real.exp 1 := by
        have := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 5
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.factorial] at this
        norm_num at this; linarith
      have hprod : (1 + beta x) ^ 2 * Real.exp (-beta x) ≤ 4 / Real.exp 1 := by
        have hrew : Real.exp (beta x - 1) = Real.exp (beta x) / Real.exp 1 := Real.exp_sub _ _
        rw [hrew] at hsq
        have hexp_pos : 0 < Real.exp (beta x) := Real.exp_pos _
        have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
        rw [Real.exp_neg]
        have h1 : (1 + beta x) ^ 2 ≤ 4 * (Real.exp (beta x) / Real.exp 1) := by linarith
        have h2 : (1 + beta x) ^ 2 * (Real.exp (beta x))⁻¹ ≤
            4 * (Real.exp (beta x) / Real.exp 1) * (Real.exp (beta x))⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        have h3 : 4 * (Real.exp (beta x) / Real.exp 1) * (Real.exp (beta x))⁻¹ = 4 / Real.exp 1 := by
          field_simp [hexp_pos.ne', he_pos.ne']
        linarith
      have h4e : 4 / Real.exp 1 < 3 / 2 := by
        rw [div_lt_iff₀ (Real.exp_pos 1)]; linarith
      linarith
    have hE_lb : y * (1 - x) / 2 < E_fn x := by
      unfold E_fn
      have hb_pos : 0 < beta x := by linarith
      have h1eb : (2 * beta x - 1) / (2 * (1 + beta x)) < 1 - (1 + beta x) * Real.exp (-beta x) := by
        have h1 : (1 + beta x) * Real.exp (-beta x) < 3 / (2 * (1 + beta x)) := by
          rw [lt_div_iff₀ (by linarith)]
          nlinarith
        have h2 : 1 - 3 / (2 * (1 + beta x)) = (2 * beta x - 1) / (2 * (1 + beta x)) := by
          field_simp [show (1 + beta x : ℝ) ≠ 0 by linarith]; ring
        linarith
      have hfac : 0 < x ^ 2 * (1 + rOfX x) / (x + 2) := by
        have : 0 < rOfX x := by unfold rOfX; positivity
        positivity
      have hmul := mul_lt_mul_of_pos_left h1eb hfac
      have halg : x ^ 2 * (1 + rOfX x) / (x + 2) * ((2 * beta x - 1) / (2 * (1 + beta x))) =
          y * (1 - x) / 2 := by
        rw [hy_eq]; unfold rOfX beta
        have h1 : (1 + x : ℝ) ≠ 0 := by linarith
        have h2 : (x + 2 : ℝ) ≠ 0 := by linarith
        have h3 : (x ^ 2 + x + 1 : ℝ) ≠ 0 := by nlinarith
        field_simp [hx0.ne', h1, h2, h3]
        ring
      linarith
    have hD_x := hD_lb x hx0 hx1
    have hsum_lb : y * (1 - 2 * x / 5) < D_fn x + E_fn x := by
      have halg : x ^ 2 * (x + 5) / (10 * (1 + x)) + y * (1 - x) / 2 = y * (1 - 2 * x / 5) := by
        rw [hy_eq]; unfold rOfX
        have h1 : (1 + x : ℝ) ≠ 0 := by linarith
        field_simp [h1]; ring
      linarith
    have hrat : (9 / 10 : ℝ) / (1 + y) ≤ 1 - 2 * x / 5 := by
      rw [hy_eq]; unfold rOfX
      have h1 : (1 + x : ℝ) ≠ 0 := by linarith
      have h2 : (0 : ℝ) < x ^ 2 + x + 1 := by nlinarith
      have hdiff : (1 - 2 * x / 5) - (9 / 10 : ℝ) / (1 + x ^ 2 / (1 + x)) =
          (1 - x) * (4 * x ^ 2 - 2 * x + 1) / (10 * (x ^ 2 + x + 1)) := by
        field_simp [h1, h2.ne']; ring
      have hnn : 0 ≤ (1 - x) * (4 * x ^ 2 - 2 * x + 1) / (10 * (x ^ 2 + x + 1)) := by
        have h1x : 0 ≤ 1 - x := by linarith
        have hq : 0 ≤ 4 * x ^ 2 - 2 * x + 1 := by nlinarith [sq_nonneg (2 * x - 1 / 2)]
        positivity
      linarith
    have hDE_gt : (9 / 10 : ℝ) * y / (1 + y) < D_fn x + E_fn x := by
      have h1 : (9 / 10 : ℝ) * y / (1 + y) = y * ((9 / 10 : ℝ) / (1 + y)) := by ring
      have h2 : y * ((9 / 10 : ℝ) / (1 + y)) ≤ y * (1 - 2 * x / 5) :=
        mul_le_mul_of_nonneg_left hrat (le_of_lt hy.1)
      linarith
    unfold gDeriv
    have h1y : 0 < 1 + y := by linarith [hy.1]
    have hgt : (9 / 5 : ℝ) * y / (1 + y) ^ 3 < 2 * (D_fn x + E_fn x) / (1 + y) ^ 2 := by
      have hrew : (9 / 5 : ℝ) * y / (1 + y) ^ 3 = 2 * ((9 / 10 : ℝ) * y / (1 + y)) / (1 + y) ^ 2 := by
        field_simp [h1y.ne']; ring
      rw [hrew]
      exact div_lt_div_of_pos_right (by linarith) (by positivity)
    linarith
  have hpos : 0 < F r := by
    rw [← hF0]
    exact hmono (left_mem_Icc.mpr (by norm_num)) ⟨le_of_lt hr0, hr1⟩ hr0
  dsimp only [F] at hpos
  linarith

/-- Convexity of `r ↦ D(x(r))` on `(0, ∞)` (its derivative is `(1 + x(r)) / (2 + x(r))`). -/
lemma hasDerivAt_D_comp_xOfR {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun y => D_fn (xOfR y)) ((1 + xOfR r) / (xOfR r + 2)) r := by
  have hx : 0 < xOfR r := xOfR_pos hr
  have h := (hasDerivAt_D_fn (by linarith)).comp r (hasDerivAt_xOfR hr)
  convert h using 1
  have h1 : (1 + xOfR r : ℝ) ≠ 0 := by linarith
  have h2 : (xOfR r + 2 : ℝ) ≠ 0 := by linarith
  field_simp [hx.ne', h1, h2]

lemma hasDerivAt_D_comp_xOfR_deriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun y => (1 + xOfR y) / (xOfR y + 2))
      ((1 + xOfR r) ^ 2 / (xOfR r * (xOfR r + 2) ^ 3)) r := by
  have hx : 0 < xOfR r := xOfR_pos hr
  have h2 : (xOfR r + 2 : ℝ) ≠ 0 := by linarith
  have hq : HasDerivAt (fun x : ℝ => (1 + x) / (x + 2)) (1 / (xOfR r + 2) ^ 2) (xOfR r) := by
    convert ((hasDerivAt_id (xOfR r)).const_add 1).div ((hasDerivAt_id (xOfR r)).add_const 2) h2 using 1
    dsimp [id]; ring
  have hc := hq.comp r (hasDerivAt_xOfR hr)
  convert hc using 1
  field_simp [hx.ne', h2]

lemma D_comp_xOfR_convexOn : ConvexOn ℝ (Ioi 0) (fun y => D_fn (xOfR y)) := by
  apply convexOn_of_deriv2_nonneg (convex_Ioi 0)
  · intro r hr
    exact (hasDerivAt_D_comp_xOfR (mem_Ioi.mp hr)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ioi] at hr
    exact (hasDerivAt_D_comp_xOfR (mem_Ioi.mp hr)).differentiableAt.differentiableWithinAt
  · intro r hr
    rw [interior_Ioi] at hr
    have hr0 : 0 < r := mem_Ioi.mp hr
    have hev : deriv (fun y => D_fn (xOfR y)) =ᶠ[𝓝 r] fun y => (1 + xOfR y) / (xOfR y + 2) := by
      filter_upwards [lt_mem_nhds hr0] with s hs; exact (hasDerivAt_D_comp_xOfR hs).deriv
    exact ((hasDerivAt_D_comp_xOfR_deriv hr0).congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
  · intro r hr
    rw [interior_Ioi] at hr
    have hr0 : 0 < r := mem_Ioi.mp hr
    have hev : deriv (fun y => D_fn (xOfR y)) =ᶠ[𝓝 r] fun y => (1 + xOfR y) / (xOfR y + 2) := by
      filter_upwards [lt_mem_nhds hr0] with s hs; exact (hasDerivAt_D_comp_xOfR hs).deriv
    rw [Function.iterate_succ_apply', Function.iterate_one,
        ((hasDerivAt_D_comp_xOfR_deriv hr0).congr_of_eventuallyEq hev).deriv]
    have hx : 0 < xOfR r := xOfR_pos hr0
    positivity

/-- **Zhang Eq. (C.3):** For all `1/2 ≤ r ≤ 21/20`, `g'(r) < 7/20`. -/
theorem zhang_C3 {r : ℝ} (hr1 : 1 / 2 ≤ r) (hr2 : r ≤ 21 / 20) :
    gDeriv r < 7 / 20 := by
  have hr0 : 0 < r := by linarith
  set x := xOfR r
  have hx1 : 1 ≤ x := by
    have h1 : xOfR (1 / 2) = 1 := by
      have := xOfR_rOfX (x := (1 : ℝ)) zero_le_one
      unfold rOfX at this; norm_num at this; exact this
    rw [← h1]
    exact xOfR_strictMonoOn.monotoneOn (by norm_num) (le_of_lt hr0) hr1
  have hx0 : 0 < x := by linarith
  have hr_eq : r = rOfX x := (rOfX_xOfR (le_of_lt hr0)).symm
  -- Step 1: `1 - (1 + β) e^{-β} < β^2 / (2 + β)` for `β > 0`
  have h1eb : 1 - (1 + beta x) * Real.exp (-beta x) < beta x ^ 2 / (2 + beta x) := by
    have hb : 0 < beta x := by unfold beta; positivity
    let f : ℝ → ℝ := fun t => t ^ 2 / (2 + t) - (1 - (1 + t) * Real.exp (-t))
    have hf0 : f 0 = 0 := by simp [f]
    have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt f (t * ((4 + t) / (2 + t) ^ 2 - Real.exp (-t))) t := by
      intro t ht
      have h2 : (2 + t : ℝ) ≠ 0 := by linarith [mem_Ici.mp ht]
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      have hq : HasDerivAt (fun s : ℝ => s ^ 2 / (2 + s)) ((2 * t * (2 + t) - t ^ 2 * 1) / (2 + t) ^ 2) t :=
        hsq.div ((hasDerivAt_id t).const_add 2) h2
      have he : HasDerivAt (fun s : ℝ => (1 + s) * Real.exp (-s))
          (1 * Real.exp (-t) + (1 + t) * (-Real.exp (-t))) t :=
        ((hasDerivAt_id t).const_add 1).mul (by simpa using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg)
      convert hq.sub (he.const_sub 1) using 1
      field_simp [h2]; ring
    have hm : StrictMonoOn f (Ici 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici 0)
      · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht0 : 0 < t := mem_Ioi.mp ht
        rw [(hd t (mem_Ici.mpr (le_of_lt ht0))).deriv]
        apply mul_pos ht0
        have hexp_lb : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
          have := Real.sum_le_exp_of_nonneg (le_of_lt ht0) 3
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at this
          norm_num at this; linarith
        have hexp_pos : 0 < Real.exp t := Real.exp_pos t
        rw [sub_pos, Real.exp_neg, lt_div_iff₀ (by positivity)]
        rw [inv_mul_lt_iff₀ hexp_pos]
        nlinarith
    have hpos : 0 < f (beta x) := by rw [← hf0]; exact hm self_mem_Ici (le_of_lt hb) hb
    dsimp only [f] at hpos; linarith
  -- Step 2: `E(x) < 1 / (10 r + 15)` (Zhang Eq. C.5)
  have hE_ub : E_fn x < 1 / (10 * r + 15) := by
    unfold E_fn
    have hfac : 0 < x ^ 2 * (1 + rOfX x) / (x + 2) := by
      have : 0 < rOfX x := by unfold rOfX; positivity
      positivity
    have hstep1 : x ^ 2 * (1 + rOfX x) / (x + 2) * (1 - (1 + beta x) * Real.exp (-beta x)) <
        x ^ 2 * (1 + rOfX x) / (x + 2) * (beta x ^ 2 / (2 + beta x)) :=
      mul_lt_mul_of_pos_left h1eb hfac
    have hstep2 : x ^ 2 * (1 + rOfX x) / (x + 2) * (beta x ^ 2 / (2 + beta x)) ≤ 1 / (10 * (1 + x)) := by
      unfold rOfX beta
      have h1 : (1 + x : ℝ) ≠ 0 := by linarith
      have h2 : (x + 2 : ℝ) ≠ 0 := by linarith
      have h3 : (2 * x * (1 + x) + 1 : ℝ) ≠ 0 := by nlinarith
      have hrew : x ^ 2 * (1 + x ^ 2 / (1 + x)) / (x + 2) *
          ((1 / (x * (1 + x))) ^ 2 / (2 + 1 / (x * (1 + x)))) =
          x * (x ^ 2 + x + 1) / ((1 + x) ^ 2 * (x + 2) * (2 * x * (1 + x) + 1)) := by
        field_simp [hx0.ne', h1, h2, h3]; ring
      rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
      -- Direct positivity for `x ≥ 1` via `t = x - 1 ≥ 0`
      set t := x - 1
      have ht : 0 ≤ t := by linarith
      have hpoly : (1 + x) ^ 2 * (x + 2) * (2 * x * (1 + x) + 1) -
          10 * (1 + x) * (x * (x ^ 2 + x + 1)) =
          (1 + x) * (2 * t ^ 4 + 6 * t ^ 3 + 7 * t ^ 2 + t) := by
        dsimp [t]; ring
      have hnn : 0 ≤ (1 + x) * (2 * t ^ 4 + 6 * t ^ 3 + 7 * t ^ 2 + t) := by positivity
      linarith
    have hstep3 : 1 / (10 * (1 + x)) ≤ 1 / (10 * r + 15) := by
      apply one_div_le_one_div_of_le (by linarith)
      have hxr : 1 / 2 ≤ x - r := by
        rw [hr_eq]; unfold rOfX
        have h1 : 0 < 1 + x := by linarith
        have halg : x - x ^ 2 / (1 + x) = x / (1 + x) := by field_simp [h1.ne']; ring
        rw [halg, le_div_iff₀ h1]; linarith
      linarith
    linarith
  -- Step 3: `D(x(r)) ≤ (7/10) r - 1/24` on `[1/2, 21/20]` (Zhang Eq. C.6)
  have hD_ub : D_fn x ≤ (7 / 10 : ℝ) * r - 1 / 24 := by
    have hD_half : D_fn (xOfR (1 / 2)) < 37 / 120 := by
      have hx_half : xOfR (1 / 2) = 1 := by
        have := xOfR_rOfX (x := (1 : ℝ)) zero_le_one
        unfold rOfX at this; norm_num at this; exact this
      rw [hx_half]; unfold D_fn; norm_num; linarith [log_two_gt]
    have hD_lam : D_fn (xOfR (21 / 20)) < 52 / 75 := by
      have hx_lt : xOfR (21 / 20) < 1677 / 1000 := by
        have h1 : xOfR (rOfX (1677 / 1000)) = 1677 / 1000 := xOfR_rOfX (by norm_num)
        rw [← h1]
        apply xOfR_strictMonoOn (by norm_num) (by unfold rOfX; norm_num)
        unfold rOfX; norm_num
      have hD_mono : StrictMonoOn D_fn (Ici 0) := by
        apply strictMonoOn_of_deriv_pos (convex_Ici 0)
        · exact fun t ht => (hasDerivAt_D_fn (by linarith [mem_Ici.mp ht])).continuousAt.continuousWithinAt
        · intro t ht; rw [interior_Ici] at ht
          have ht0 : 0 < t := mem_Ioi.mp ht
          rw [(hasDerivAt_D_fn (by linarith)).deriv]; positivity
      have hlt := hD_mono (xOfR_nonneg (by norm_num)) (by norm_num) hx_lt
      have h1677 : D_fn (1677 / 1000) < 52 / 75 := by
        unfold D_fn
        have hrew : (1 + 1677 / 1000 : ℝ) = 2677 / 1000 := by norm_num
        rw [hrew]; linarith [log_2677_1000_gt]
      linarith
    -- Convexity chord on `[1/2, 21/20]`
    set s : ℝ := (r - 1 / 2) / (21 / 20 - 1 / 2)
    have hs0 : 0 ≤ s := div_nonneg (by linarith) (by norm_num)
    have hs1 : 0 ≤ 1 - s := by dsimp [s]; rw [sub_nonneg, div_le_one (by norm_num)]; linarith
    have hcomb : (1 - s) * (1 / 2 : ℝ) + s * (21 / 20) = r := by dsimp [s]; ring
    have hc := D_comp_xOfR_convexOn.2 (show (1 / 2 : ℝ) ∈ Ioi 0 by norm_num)
      (show (21 / 20 : ℝ) ∈ Ioi 0 by norm_num) hs1 hs0 (by ring)
    simp only [smul_eq_mul] at hc
    rw [hcomb] at hc
    have hchord : (1 - s) * (37 / 120 : ℝ) + s * (52 / 75) ≤ (7 / 10 : ℝ) * r - 1 / 24 := by
      have hEq : (1 - s) * (37 / 120 : ℝ) + s * (52 / 75) = (7 / 10 : ℝ) * r - 1 / 24 := by
        dsimp [s]; ring
      exact le_of_eq hEq
    nlinarith
  -- Step 4: Zhang's exact SOS polynomial identity
  unfold gDeriv
  rw [div_lt_iff₀ (by positivity)]
  have hsos : (7 / 40 : ℝ) * (1 + r) ^ 2 - ((7 / 10 : ℝ) * r - 1 / 24 + 1 / (10 * r + 15)) =
      ((84 * r - 79) ^ 2 + 59 + 1764 * (r - 1) ^ 2 * (2 * r - 1)) / (10080 * (2 * r + 3)) := by
    have hne : (10 * r + 15 : ℝ) ≠ 0 := by linarith
    have hne2 : (2 * r + 3 : ℝ) ≠ 0 := by linarith
    field_simp [hne, hne2]; ring
  have hpos : 0 < ((84 * r - 79) ^ 2 + 59 + 1764 * (r - 1) ^ 2 * (2 * r - 1)) /
      (10080 * (2 * r + 3)) := by
    have h2r : 0 ≤ 2 * r - 1 := by linarith
    have hden : 0 < 10080 * (2 * r + 3) := by linarith
    have hnum : 0 < (84 * r - 79) ^ 2 + 59 + 1764 * (r - 1) ^ 2 * (2 * r - 1) := by positivity
    exact div_pos hnum hden
  linarith

/-- **Zhang Eq. (C.4):** For all `r ≥ 1/2`, `g'(r) > (14/9)/(1 + r) - (647/360)/(1 + r)^2`. -/
theorem zhang_C4 {r : ℝ} (hr1 : 1 / 2 ≤ r) :
    (14 / 9 : ℝ) / (1 + r) - (647 / 360 : ℝ) / (1 + r) ^ 2 < gDeriv r := by
  have hr0 : 0 < r := by linarith
  set x := xOfR r
  have hx1 : 1 ≤ x := by
    have h1 : xOfR (1 / 2) = 1 := by
      have := xOfR_rOfX (x := (1 : ℝ)) zero_le_one
      unfold rOfX at this; norm_num at this; exact this
    rw [← h1]
    exact xOfR_strictMonoOn.monotoneOn (by norm_num) (le_of_lt hr0) hr1
  have hx0 : 0 < x := by linarith
  have hr_eq : r = rOfX x := (rOfX_xOfR (le_of_lt hr0)).symm
  -- Step 1: `1 - (1 + β) e^{-β} > β^2 / 2 - β^3 / 3` for `β > 0`
  have h1eb : beta x ^ 2 / 2 - beta x ^ 3 / 3 < 1 - (1 + beta x) * Real.exp (-beta x) := by
    have hb : 0 < beta x := by unfold beta; positivity
    let f : ℝ → ℝ := fun t => 1 - (1 + t) * Real.exp (-t) - (t ^ 2 / 2 - t ^ 3 / 3)
    have hf0 : f 0 = 0 := by simp [f]
    have hd : ∀ t, HasDerivAt f (t * (Real.exp (-t) - (1 - t))) t := by
      intro t
      have he : HasDerivAt (fun s : ℝ => (1 + s) * Real.exp (-s))
          (1 * Real.exp (-t) + (1 + t) * (-Real.exp (-t))) t :=
        ((hasDerivAt_id t).const_add 1).mul (by simpa using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg)
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
      have hcu : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t := by
        convert (hasDerivAt_pow 3 t).div_const 3 using 1; ring
      convert (he.const_sub 1).sub (hsq.sub hcu) using 1; ring
    have hm : StrictMonoOn f (Ici 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici 0)
      · exact fun t _ => (hd t).continuousAt.continuousWithinAt
      · intro t ht; rw [interior_Ici] at ht
        have ht0 : 0 < t := mem_Ioi.mp ht
        rw [(hd t).deriv]
        have hlt : 1 - t < Real.exp (-t) := by
          have := Real.add_one_lt_exp (neg_ne_zero.mpr ht0.ne'); linarith
        exact mul_pos ht0 (sub_pos.mpr hlt)
    have hpos : 0 < f (beta x) := by rw [← hf0]; exact hm self_mem_Ici (le_of_lt hb) hb
    dsimp only [f] at hpos; linarith
  -- Step 2: `E(x) > 1 / (2 (r + 3)^2)` (Zhang Eq. C.7)
  have hE_gt1 : 1 / (2 * (r + 3) ^ 2) < E_fn x := by
    have hb_le : beta x ≤ 1 / 2 := by
      unfold beta; rw [div_le_iff₀ (by positivity)]; nlinarith
    have hb_pos : 0 < beta x := by unfold beta; positivity
    have hfac_lb : beta x ^ 2 / (2 * (1 + beta x)) ≤ beta x ^ 2 / 2 - beta x ^ 3 / 3 := by
      rw [div_le_iff₀ (by linarith)]
      have : (beta x ^ 2 / 2 - beta x ^ 3 / 3) * (2 * (1 + beta x)) - beta x ^ 2 =
          beta x ^ 3 * (1 - 2 * beta x) / 3 := by ring
      have hnn : 0 ≤ beta x ^ 3 * (1 - 2 * beta x) / 3 := by
        have : 0 ≤ 1 - 2 * beta x := by linarith
        positivity
      linarith
    have hE1 : x / (2 * (1 + x) ^ 2 * (x + 2)) < E_fn x := by
      unfold E_fn
      have hfac : 0 < x ^ 2 * (1 + rOfX x) / (x + 2) := by
        have : 0 < rOfX x := by unfold rOfX; positivity
        positivity
      have hmul := mul_lt_mul_of_pos_left (lt_of_le_of_lt hfac_lb h1eb) hfac
      have halg : x ^ 2 * (1 + rOfX x) / (x + 2) * (beta x ^ 2 / (2 * (1 + beta x))) =
          x / (2 * (1 + x) ^ 2 * (x + 2)) := by
        unfold rOfX beta
        have h1 : (1 + x : ℝ) ≠ 0 := by linarith
        have h2 : (x + 2 : ℝ) ≠ 0 := by linarith
        have h3 : (x ^ 2 + x + 1 : ℝ) ≠ 0 := by nlinarith
        field_simp [hx0.ne', h1, h2, h3]; ring
      linarith
    have hE2 : 1 / (2 * (r + 3) ^ 2) < x / (2 * (1 + x) ^ 2 * (x + 2)) := by
      rw [hr_eq]; unfold rOfX
      have h1 : 0 < 1 + x := by linarith
      have h2 : 0 < x + 2 := by linarith
      have hr3 : 0 < x ^ 2 / (1 + x) + 3 := by positivity
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have halg : x * (2 * (x ^ 2 / (1 + x) + 3) ^ 2) - 1 * (2 * (1 + x) ^ 2 * (x + 2)) =
          2 * (x ^ 3 + 2 * x ^ 2 - 2) / (1 + x) ^ 2 := by
        field_simp [h1.ne']; ring
      have hpos_num : 0 < 2 * (x ^ 3 + 2 * x ^ 2 - 2) := by
        set t := x - 1
        have ht : 0 ≤ t := by linarith
        have hrew : x ^ 3 + 2 * x ^ 2 - 2 = t ^ 3 + 5 * t ^ 2 + 7 * t + 1 := by dsimp [t]; ring
        rw [hrew]; positivity
      have hpos : 0 < 2 * (x ^ 3 + 2 * x ^ 2 - 2) / (1 + x) ^ 2 := by positivity
      linarith
    linarith
  -- Step 3: AM-GM gives `E(x) > 1/28 - r/126` (Zhang Eq. C.8)
  have hE_gt2 : (1 / 28 : ℝ) - r / 126 < E_fn x := by
    by_cases hr92 : r ≤ 9 / 2
    · have hamgm : (15 / 2 : ℝ) ≤ (r + 3) + 125 / (2 * (r + 3) ^ 2) := by
        rw [← sub_nonneg]
        have hid : (r + 3) + 125 / (2 * (r + 3) ^ 2) - 15 / 2 =
            (r - 2) ^ 2 * (2 * r + 11) / (2 * (r + 3) ^ 2) := by
          field_simp [show (r + 3 : ℝ) ≠ 0 by linarith]; ring
        rw [hid]; positivity
      have h125 : 125 / (2 * (r + 3) ^ 2) = 125 * (1 / (2 * (r + 3) ^ 2)) := by ring
      linarith
    · have hpos_e : (0 : ℝ) < 1 / (2 * (r + 3) ^ 2) := by positivity
      linarith
  -- Step 4: Tangent line to convex `r ↦ D(x(r))` at `r₀ = 64/33` (`x₀ = 8/3`) (Zhang Eq. C.9)
  have hD_ge : (11 / 14 : ℝ) * r + 8 / 7 - Real.log (11 / 3 : ℝ) ≤ D_fn x := by
    have hx0_val : xOfR (64 / 33) = 8 / 3 := by
      have := xOfR_rOfX (x := (8 / 3 : ℝ)) (by norm_num)
      unfold rOfX at this; norm_num at this; exact this
    have htan : D_fn (xOfR (64 / 33)) + ((1 + xOfR (64 / 33)) / (xOfR (64 / 33) + 2)) * (r - 64 / 33) ≤
        D_fn (xOfR r) := by
      rcases lt_trichotomy r (64 / 33) with hlt | heq | hgt
      · have hcont : ContinuousOn (fun y => D_fn (xOfR y)) (Icc r (64 / 33)) :=
          fun y hy => (hasDerivAt_D_comp_xOfR (by linarith [hy.1, hr0])).continuousAt.continuousWithinAt
        have hdiff : ∀ y ∈ Ioo r (64 / 33), HasDerivAt (fun s => D_fn (xOfR s))
            ((1 + xOfR y) / (xOfR y + 2)) y := fun y hy => hasDerivAt_D_comp_xOfR (by linarith [hy.1, hr0])
        obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope (fun s => D_fn (xOfR s)) _ hlt hcont hdiff
        have hξ0 : 0 < ξ := by linarith [hξ.1, hr0]
        have hxm : xOfR ξ ≤ xOfR (64 / 33) :=
          xOfR_strictMonoOn.monotoneOn (le_of_lt hξ0) (by norm_num) (le_of_lt hξ.2)
        have hdm : (1 + xOfR ξ) / (xOfR ξ + 2) ≤ (1 + xOfR (64 / 33)) / (xOfR (64 / 33) + 2) := by
          rw [div_le_div_iff₀ (by linarith [xOfR_pos hξ0]) (by linarith [xOfR_pos (by norm_num : (0:ℝ)<64/33)])]
          nlinarith
        rw [hmvt, div_le_iff₀ (sub_pos.mpr hlt)] at hdm
        linarith
      · rw [heq]; ring_nf; exact le_rfl
      · have hcont : ContinuousOn (fun y => D_fn (xOfR y)) (Icc (64 / 33) r) :=
          fun y hy => (hasDerivAt_D_comp_xOfR (by linarith [hy.1])).continuousAt.continuousWithinAt
        have hdiff : ∀ y ∈ Ioo (64 / 33) r, HasDerivAt (fun s => D_fn (xOfR s))
            ((1 + xOfR y) / (xOfR y + 2)) y := fun y hy => hasDerivAt_D_comp_xOfR (by linarith [hy.1])
        obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope (fun s => D_fn (xOfR s)) _ hgt hcont hdiff
        have hξ0 : 0 < ξ := by linarith [hξ.1]
        have hxm : xOfR (64 / 33) ≤ xOfR ξ :=
          xOfR_strictMonoOn.monotoneOn (by norm_num) (le_of_lt hξ0) (le_of_lt hξ.1)
        have hdm : (1 + xOfR (64 / 33)) / (xOfR (64 / 33) + 2) ≤ (1 + xOfR ξ) / (xOfR ξ + 2) := by
          rw [div_le_div_iff₀ (by linarith [xOfR_pos (by norm_num : (0:ℝ)<64/33)]) (by linarith [xOfR_pos hξ0])]
          nlinarith
        rw [hmvt, le_div_iff₀ (sub_pos.mpr hgt)] at hdm
        linarith
    rw [hx0_val] at htan
    unfold D_fn at htan
    have hrew : (1 + 8 / 3 : ℝ) = 11 / 3 := by norm_num
    rw [hrew] at htan
    change (11 / 14 : ℝ) * r + 8 / 7 - Real.log (11 / 3 : ℝ) ≤ xOfR r - Real.log (1 + xOfR r)
    linarith
  -- Step 5: Combine (C.8) + (C.9) + `log(11/3) < 33/28 + 29/240`
  have hDE : (7 / 9 : ℝ) * r - 29 / 240 < D_fn x + E_fn x := by
    linarith [log_11_3_lt]
  unfold gDeriv
  have h1r : 0 < 1 + r := by linarith
  have hrew : (14 / 9 : ℝ) / (1 + r) - (647 / 360 : ℝ) / (1 + r) ^ 2 =
      2 * ((7 / 9 : ℝ) * r - 29 / 240) / (1 + r) ^ 2 := by
    field_simp [h1r.ne']; ring
  rw [hrew]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- Exact rational arithmetic certification of Zhang Eq. (C.12): `454379/1537500 > 591/2000`. -/
theorem zhang_C12_exact_rational :
    (2 * ((5 / 3 : ℚ) * (1 - 79852 / 100000) + 112735 / 100000 -
      100 / 123 - (21 / 41) * (98083 / 100000))) = 454379 / 1537500 ∧
    (591 / 2000 : ℚ) < 454379 / 1537500 := by
  constructor <;> norm_num

/-! #### Direct Unconditional 30-Interval Rational Integral Proof of `g(21/20) > 591/2000` -/

/-- Horner form of the 8-term rational Taylor polynomial of `exp b`. -/
def expTaylor8 (b : ℚ) : ℚ :=
  1 + b * (1 + b * (1 / 2 + b * (1 / 6 + b * (1 / 24 + b * (1 / 120 + b * (1 / 720 + b / 5040))))))

/-- Exact rational upper bound on `phiIntegrand q` using the 8-term Taylor denominator of `exp(β)`. -/
def phiRatUb (q : ℚ) : ℚ :=
  if q ≤ 0 then 0
  else (q / (1 + q)) ^ 2 / expTaylor8 (1 / (q * (1 + q)))

lemma phiIntegrand_le_phiRatUb (q : ℚ) : phiIntegrand (q : ℝ) ≤ (phiRatUb q : ℝ) := by
  by_cases hq : q ≤ 0
  · have hqr : (q : ℝ) ≤ 0 := by exact_mod_cast hq
    simp [phiIntegrand, phiRatUb, hq, hqr]
  · push_neg at hq
    have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    rw [phiIntegrand_eq_of_pos hqr]
    simp only [phiRatUb, if_neg (not_le.mpr hq)]
    push_cast
    set b : ℝ := 1 / ((q : ℝ) * (1 + (q : ℝ)))
    have hb_pos : 0 < b := by dsimp [b]; positivity
    have hsum_eq : (expTaylor8 (1 / (q * (1 + q))) : ℝ) =
        ∑ j ∈ Finset.range 8, b ^ j / (j.factorial : ℝ) := by
      simp only [expTaylor8, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial]
      push_cast
      dsimp [b]
      ring
    have hexp_ge : (expTaylor8 (1 / (q * (1 + q))) : ℝ) ≤ Real.exp b := by
      rw [hsum_eq]
      exact Real.sum_le_exp_of_nonneg (le_of_lt hb_pos) 8
    have hs_pos : (0 : ℝ) < (expTaylor8 (1 / (q * (1 + q))) : ℝ) := by
      rw [hsum_eq]
      exact Finset.sum_pos (fun j _ => by positivity) ⟨0, Finset.mem_range.mpr (by omega)⟩
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hs_pos hexp_ge

lemma hasDerivAt_phiIntegrand {t : ℝ} (ht : 0 < t) :
    HasDerivAt phiIntegrand
      (phiIntegrand t * ((2 * t ^ 2 + 4 * t + 1) / (t ^ 2 * (1 + t) ^ 2))) t := by
  have h1 : (1 + t : ℝ) ≠ 0 := by linarith
  have h2 : t * (1 + t) ≠ 0 := mul_ne_zero ht.ne' h1
  have hev : phiIntegrand =ᶠ[𝓝 t] fun s => (s / (1 + s)) ^ 2 * Real.exp (-(1 / (s * (1 + s)))) := by
    filter_upwards [lt_mem_nhds ht] with s hs; exact phiIntegrand_eq_of_pos hs
  have hf : HasDerivAt (fun s => s / (1 + s)) (1 / (1 + t) ^ 2) t := by
    convert (hasDerivAt_id t).div ((hasDerivAt_id t).const_add 1) h1 using 1
    dsimp [id]; ring
  have hf2 : HasDerivAt (fun s => (s / (1 + s)) ^ 2) (2 * (t / (1 + t)) * (1 / (1 + t) ^ 2)) t := by
    simpa [pow_one] using hf.pow 2
  have hb : HasDerivAt (fun s => -(1 / (s * (1 + s)))) ((2 * t + 1) / (t * (1 + t)) ^ 2) t := by
    have hmul : HasDerivAt (fun s => s * (1 + s)) (1 * (1 + t) + t * 1) t :=
      (hasDerivAt_id t).mul ((hasDerivAt_id t).const_add 1)
    have hrec : HasDerivAt (fun s => (s * (1 + s))⁻¹) (-(1 * (1 + t) + t * 1) / (t * (1 + t)) ^ 2) t :=
      hmul.inv h2
    have hfun : (fun s : ℝ => -(1 / (s * (1 + s)))) = (fun s => -((s * (1 + s))⁻¹)) := by
      ext s; simp [one_div]
    rw [hfun]
    convert hrec.neg using 1; ring
  have hprod := hf2.mul hb.exp
  have hres := hprod.congr_of_eventuallyEq hev
  convert hres using 1
  rw [phiIntegrand_eq_of_pos ht]
  field_simp [ht.ne', h1]
  ring

lemma phiIntegrand_monoOn : MonotoneOn phiIntegrand (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · exact continuous_phiIntegrand.continuousOn
  · intro t ht; rw [interior_Ici] at ht
    exact (hasDerivAt_phiIntegrand (mem_Ioi.mp ht)).differentiableAt.differentiableWithinAt
  · intro t ht; rw [interior_Ici] at ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    rw [(hasDerivAt_phiIntegrand ht0).deriv]
    have hnn := phiIntegrand_nonneg t
    positivity

lemma hasDerivAt_phiIntegrand_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => phiIntegrand s * ((2 * s ^ 2 + 4 * s + 1) / (s ^ 2 * (1 + s) ^ 2)))
      (phiIntegrand t * ((-4 * t ^ 5 - 12 * t ^ 4 - 4 * t ^ 3 + 10 * t ^ 2 + 6 * t + 1) /
        (t ^ 4 * (1 + t) ^ 4))) t := by
  have h1 : (1 + t : ℝ) ≠ 0 := by linarith
  have hden : t ^ 2 * (1 + t) ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 ht.ne') (pow_ne_zero 2 h1)
  have hnum : HasDerivAt (fun s : ℝ => 2 * s ^ 2 + 4 * s + 1) (4 * t + 4) t := by
    have h1' : HasDerivAt (fun s : ℝ => 2 * s ^ 2) (4 * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul 2 using 1; ring
    have h2' : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by simpa using (hasDerivAt_id t).const_mul 4
    exact (h1'.add h2').add_const 1
  have hden_d : HasDerivAt (fun s : ℝ => s ^ 2 * (1 + s) ^ 2)
      (2 * t * (1 + t) ^ 2 + t ^ 2 * (2 * (1 + t))) t := by
    have ha : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have hb : HasDerivAt (fun s : ℝ => (1 + s) ^ 2) (2 * (1 + t)) t := by
      simpa [pow_one] using ((hasDerivAt_id t).const_add 1).pow 2
    exact ha.mul hb
  have hrat := hnum.div hden_d hden
  convert (hasDerivAt_phiIntegrand ht).mul hrat using 1
  simp only [Pi.div_apply]
  field_simp [ht.ne', h1]
  ring

lemma phiIntegrand_convexOn : ConvexOn ℝ (Icc 0 (93 / 100)) phiIntegrand := by
  apply convexOn_of_deriv2_nonneg (convex_Icc 0 (93 / 100))
  · exact continuous_phiIntegrand.continuousOn
  · intro t ht; rw [interior_Icc] at ht
    exact (hasDerivAt_phiIntegrand ht.1).differentiableAt.differentiableWithinAt
  · intro t ht; rw [interior_Icc] at ht
    have hev : deriv phiIntegrand =ᶠ[𝓝 t]
        fun s => phiIntegrand s * ((2 * s ^ 2 + 4 * s + 1) / (s ^ 2 * (1 + s) ^ 2)) := by
      filter_upwards [lt_mem_nhds ht.1] with s hs; exact (hasDerivAt_phiIntegrand hs).deriv
    exact ((hasDerivAt_phiIntegrand_deriv ht.1).congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
  · intro t ht; rw [interior_Icc] at ht
    have hev : deriv phiIntegrand =ᶠ[𝓝 t]
        fun s => phiIntegrand s * ((2 * s ^ 2 + 4 * s + 1) / (s ^ 2 * (1 + s) ^ 2)) := by
      filter_upwards [lt_mem_nhds ht.1] with s hs; exact (hasDerivAt_phiIntegrand hs).deriv
    rw [Function.iterate_succ_apply', Function.iterate_one,
        ((hasDerivAt_phiIntegrand_deriv ht.1).congr_of_eventuallyEq hev).deriv]
    have hnn := phiIntegrand_nonneg t
    have hpoly : 0 ≤ -4 * t ^ 5 - 12 * t ^ 4 - 4 * t ^ 3 + 10 * t ^ 2 + 6 * t + 1 := by
      -- On `0 < t < 93/100`, `10t^2 + 6t + 1 - 4t^3(t^2 + 3t + 1)` is decreasing and `> 0` at `93/100`
      have h1 : t ≤ 93 / 100 := le_of_lt ht.2
      have h0 : 0 ≤ t := le_of_lt ht.1
      set u := t
      set v := (93 / 100 : ℝ) - t
      have hu : 0 ≤ u := h0
      have hv : 0 ≤ v := by dsimp [v]; linarith
      -- Exact degree-5 Bernstein expansion on `[0, 93/100]`
      set U : ℝ := 100 * t
      set V : ℝ := 93 - 100 * t
      have hU : 0 ≤ U := by dsimp [U]; linarith
      have hV : 0 ≤ V := by dsimp [V]; linarith
      have hbern : (17392209232500000000 : ℝ) *
          (-4 * t ^ 5 - 12 * t ^ 4 - 4 * t ^ 3 + 10 * t ^ 2 + 6 * t + 1) =
          2500000000 * V ^ 5 + 26450000000 * U * V ^ 4 + 102422500000 * U ^ 2 * V ^ 3 +
          165523930000 * U ^ 3 * V ^ 2 + 94638799700 * U ^ 4 * V + 630486007 * U ^ 5 := by
        dsimp [U, V]; ring
      have hnn : 0 ≤ 2500000000 * V ^ 5 + 26450000000 * U * V ^ 4 + 102422500000 * U ^ 2 * V ^ 3 +
          165523930000 * U ^ 3 * V ^ 2 + 94638799700 * U ^ 4 * V + 630486007 * U ^ 5 := by positivity
      linarith
    have hden : 0 < t ^ 4 * (1 + t) ^ 4 := by have := ht.1; positivity
    exact mul_nonneg hnn (div_nonneg hpoly (le_of_lt hden))

lemma phiIntegrand_deriv_antitoneOn :
    AntitoneOn (fun s => phiIntegrand s * ((2 * s ^ 2 + 4 * s + 1) / (s ^ 2 * (1 + s) ^ 2)))
      (Ici (94 / 100)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici (94 / 100))
  · intro t ht
    exact (hasDerivAt_phiIntegrand_deriv (by linarith [mem_Ici.mp ht])).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    exact (hasDerivAt_phiIntegrand_deriv (by linarith [mem_Ioi.mp ht])).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht_gt : 94 / 100 < t := mem_Ioi.mp ht
    have ht0 : 0 < t := by linarith
    rw [(hasDerivAt_phiIntegrand_deriv ht0).deriv]
    have hnn := phiIntegrand_nonneg t
    have hpoly : -4 * t ^ 5 - 12 * t ^ 4 - 4 * t ^ 3 + 10 * t ^ 2 + 6 * t + 1 ≤ 0 := by
      set U : ℝ := 100 * t - 94
      have hU : 0 ≤ U := by dsimp [U]; linarith
      have hray : (2500000000 : ℝ) * (-(-4 * t ^ 5 - 12 * t ^ 4 - 4 * t ^ 3 + 10 * t ^ 2 + 6 * t + 1)) =
          377349024 + 1032155280 * U + 24530640 * U ^ 2 + 211160 * U ^ 3 + 770 * U ^ 4 + U ^ 5 := by
        dsimp [U]; ring
      have hpos : 0 ≤ 377349024 + 1032155280 * U + 24530640 * U ^ 2 + 211160 * U ^ 3 + 770 * U ^ 4 + U ^ 5 := by
        positivity
      linarith
    have hden : 0 < t ^ 4 * (1 + t) ^ 4 := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos hnn (div_nonpos_of_nonpos_of_nonneg hpoly (le_of_lt hden))

lemma integral_le_trapezoid {a b : ℝ} (hab : a ≤ b)
    (ha0 : 0 ≤ a) (hb93 : b ≤ 93 / 100) :
    ∫ t in a..b, phiIntegrand t ≤ (phiIntegrand a + phiIntegrand b) / 2 * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hba : 0 < b - a := sub_pos.mpr hlt
  let L : ℝ → ℝ := fun t => phiIntegrand a + (phiIntegrand b - phiIntegrand a) * ((t - a) / (b - a))
  have hle : ∀ t ∈ Icc a b, phiIntegrand t ≤ L t := by
    intro t ht
    set s : ℝ := (t - a) / (b - a)
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr ht.1) (le_of_lt hba)
    have hs1 : 0 ≤ 1 - s := by dsimp [s]; rw [sub_nonneg, div_le_one hba]; linarith [ht.2]
    have hcomb : (1 - s) * a + s * b = t := by dsimp [s]; field_simp [hba.ne']; ring
    have hc := phiIntegrand_convexOn.2 ⟨ha0, le_trans hab hb93⟩ ⟨le_trans ha0 hab, hb93⟩ hs1 hs0 (by ring)
    simp only [smul_eq_mul] at hc
    rw [hcomb] at hc
    have hrew : (1 - s) * phiIntegrand a + s * phiIntegrand b = L t := by dsimp [L, s]; ring
    linarith
  have hL_cont : Continuous L := by unfold L; fun_prop
  have hint_le : ∫ t in a..b, phiIntegrand t ≤ ∫ t in a..b, L t :=
    intervalIntegral.integral_mono_on hab (continuous_phiIntegrand.intervalIntegrable a b)
      (hL_cont.intervalIntegrable a b) hle
  have hL_int : ∫ t in a..b, L t = (phiIntegrand a + phiIntegrand b) / 2 * (b - a) := by
    let F : ℝ → ℝ := fun t => phiIntegrand a * t + (phiIntegrand b - phiIntegrand a) / (2 * (b - a)) * (t - a) ^ 2
    have hF : ∀ t ∈ uIcc a b, HasDerivAt F (L t) t := by
      intro t _
      have h1 : HasDerivAt (fun s => phiIntegrand a * s) (phiIntegrand a) t := by
        simpa using (hasDerivAt_id t).const_mul (phiIntegrand a)
      have h2 : HasDerivAt (fun s => (s - a) ^ 2) (2 * (t - a)) t := by
        simpa [pow_one] using ((hasDerivAt_id t).sub_const a).pow 2
      convert h1.add (h2.const_mul ((phiIntegrand b - phiIntegrand a) / (2 * (b - a)))) using 1
      dsimp [L]; field_simp [hba.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hL_cont.intervalIntegrable a b)]
    dsimp [F]
    field_simp [hba.ne']; ring
  linarith

lemma integral_le_midpoint {a b : ℝ} (hab : a ≤ b) (ha94 : 94 / 100 ≤ a) :
    ∫ t in a..b, phiIntegrand t ≤ phiIntegrand ((a + b) / 2) * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  set m : ℝ := (a + b) / 2
  have hm94 : 94 / 100 ≤ m := by dsimp [m]; linarith
  set d : ℝ := phiIntegrand m * ((2 * m ^ 2 + 4 * m + 1) / (m ^ 2 * (1 + m) ^ 2))
  let T : ℝ → ℝ := fun t => phiIntegrand m + d * (t - m)
  have hle : ∀ t ∈ Icc a b, phiIntegrand t ≤ T t := by
    intro t ht
    rcases lt_trichotomy t m with htm | rfl | hmt
    · have hcont : ContinuousOn phiIntegrand (Icc t m) := continuous_phiIntegrand.continuousOn
      have hdiff : ∀ s ∈ Ioo t m, HasDerivAt phiIntegrand
          (phiIntegrand s * ((2 * s ^ 2 + 4 * s + 1) / (s ^ 2 * (1 + s) ^ 2))) s :=
        fun s hs => hasDerivAt_phiIntegrand (by linarith [ht.1, hs.1])
      obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope phiIntegrand _ htm hcont hdiff
      have hanti : d ≤ phiIntegrand ξ * ((2 * ξ ^ 2 + 4 * ξ + 1) / (ξ ^ 2 * (1 + ξ) ^ 2)) :=
        phiIntegrand_deriv_antitoneOn (mem_Ici.mpr (by linarith [ha94, ht.1, hξ.1])) hm94 (le_of_lt hξ.2)
      rw [hmvt, le_div_iff₀ (sub_pos.mpr htm)] at hanti
      dsimp [T]; linarith
    · simp [T]
    · have hcont : ContinuousOn phiIntegrand (Icc m t) := continuous_phiIntegrand.continuousOn
      have hdiff : ∀ s ∈ Ioo m t, HasDerivAt phiIntegrand
          (phiIntegrand s * ((2 * s ^ 2 + 4 * s + 1) / (s ^ 2 * (1 + s) ^ 2))) s :=
        fun s hs => hasDerivAt_phiIntegrand (by linarith [hm94, hs.1])
      obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope phiIntegrand _ hmt hcont hdiff
      have hanti : phiIntegrand ξ * ((2 * ξ ^ 2 + 4 * ξ + 1) / (ξ ^ 2 * (1 + ξ) ^ 2)) ≤ d :=
        phiIntegrand_deriv_antitoneOn hm94 (mem_Ici.mpr (by linarith [hm94, hξ.1])) (le_of_lt hξ.1)
      rw [hmvt, div_le_iff₀ (sub_pos.mpr hmt)] at hanti
      dsimp [T]; linarith
  have hT_cont : Continuous T := by unfold T; fun_prop
  have hint_le : ∫ t in a..b, phiIntegrand t ≤ ∫ t in a..b, T t :=
    intervalIntegral.integral_mono_on hab (continuous_phiIntegrand.intervalIntegrable a b)
      (hT_cont.intervalIntegrable a b) hle
  have hT_int : ∫ t in a..b, T t = phiIntegrand m * (b - a) := by
    let F : ℝ → ℝ := fun t => phiIntegrand m * t + d / 2 * (t - m) ^ 2
    have hF : ∀ t ∈ uIcc a b, HasDerivAt F (T t) t := by
      intro t _
      have h1 : HasDerivAt (fun s => phiIntegrand m * s) (phiIntegrand m) t := by
        simpa using (hasDerivAt_id t).const_mul (phiIntegrand m)
      have h2 : HasDerivAt (fun s => (s - m) ^ 2) (2 * (t - m)) t := by
        simpa [pow_one] using ((hasDerivAt_id t).sub_const m).pow 2
      convert h1.add (h2.const_mul (d / 2)) using 1
      dsimp [T]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hT_cont.intervalIntegrable a b)]
    dsimp [F, m]; ring
  linarith

lemma integral_le_right {a b : ℝ} (hab : a ≤ b) (ha0 : 0 ≤ a) :
    ∫ t in a..b, phiIntegrand t ≤ phiIntegrand b * (b - a) := by
  have hle : ∀ t ∈ Icc a b, phiIntegrand t ≤ phiIntegrand b :=
    fun t ht => phiIntegrand_monoOn (le_trans ha0 ht.1) (le_trans ha0 hab) ht.2
  have h : ∫ t in a..b, phiIntegrand t ≤ ∫ _ in a..b, phiIntegrand b :=
    intervalIntegral.integral_mono_on hab (continuous_phiIntegrand.intervalIntegrable a b)
      (continuous_const.intervalIntegrable a b) hle
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

private lemma integral_trap_rat (qa qb : ℚ) (ca cb : ℕ) (a b : ℝ)
    (ha : (qa : ℝ) = a) (hb : (qb : ℝ) = b)
    (hab : qa ≤ qb) (ha0 : 0 ≤ qa) (hb93 : qb ≤ 93 / 100)
    (hca : phiRatUb qa ≤ (ca : ℚ) / 1000000) (hcb : phiRatUb qb ≤ (cb : ℚ) / 1000000) :
    ∫ t in a..b, phiIntegrand t ≤
      (((ca : ℝ) / 1000000) + ((cb : ℝ) / 1000000)) / 2 * (b - a) := by
  rw [← ha, ← hb]
  have hab' : (qa : ℝ) ≤ (qb : ℝ) := (Rat.cast_le (K := ℝ)).mpr hab
  have ha0' : (0 : ℝ) ≤ (qa : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr ha0; simpa using this
  have hb93' : (qb : ℝ) ≤ 93 / 100 := by
    have := (Rat.cast_le (K := ℝ)).mpr hb93; push_cast at this; exact this
  have ht := integral_le_trapezoid hab' ha0' hb93'
  have h1 : phiIntegrand (qa : ℝ) ≤ (ca : ℝ) / 1000000 := by
    have hq := (Rat.cast_le (K := ℝ)).mpr hca; push_cast at hq
    exact le_trans (phiIntegrand_le_phiRatUb qa) hq
  have h2 : phiIntegrand (qb : ℝ) ≤ (cb : ℝ) / 1000000 := by
    have hq := (Rat.cast_le (K := ℝ)).mpr hcb; push_cast at hq
    exact le_trans (phiIntegrand_le_phiRatUb qb) hq
  have hdiff : 0 ≤ (qb : ℝ) - (qa : ℝ) := sub_nonneg.mpr hab'
  nlinarith

private lemma integral_mid_rat (qa qb : ℚ) (cm : ℕ) (a b : ℝ)
    (ha : (qa : ℝ) = a) (hb : (qb : ℝ) = b)
    (hab : qa ≤ qb) (ha94 : 94 / 100 ≤ qa)
    (hcm : phiRatUb ((qa + qb) / 2) ≤ (cm : ℚ) / 1000000) :
    ∫ t in a..b, phiIntegrand t ≤
      ((cm : ℝ) / 1000000) * (b - a) := by
  rw [← ha, ← hb]
  have hab' : (qa : ℝ) ≤ (qb : ℝ) := (Rat.cast_le (K := ℝ)).mpr hab
  have ha94' : (94 / 100 : ℝ) ≤ (qa : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr ha94; push_cast at this; exact this
  have hm := integral_le_midpoint hab' ha94'
  have hq_cast : (((qa + qb) / 2 : ℚ) : ℝ) = ((qa : ℝ) + (qb : ℝ)) / 2 := by push_cast; ring
  have h1 : phiIntegrand (((qa : ℝ) + (qb : ℝ)) / 2) ≤ (cm : ℝ) / 1000000 := by
    rw [← hq_cast]
    have hq := (Rat.cast_le (K := ℝ)).mpr hcm; push_cast at hq
    exact le_trans (phiIntegrand_le_phiRatUb ((qa + qb) / 2)) hq
  have hdiff : 0 ≤ (qb : ℝ) - (qa : ℝ) := sub_nonneg.mpr hab'
  nlinarith

private lemma integral_phi_part1 :
    ∫ t in (0 : ℝ)..(53 / 100 : ℝ), phiIntegrand t ≤ 5163 / 1250000 := by
  have hp0  : phiRatUb (0 : ℚ) ≤ (0 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp1  : phiRatUb (13 / 100 : ℚ) ≤ (24 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp2  : phiRatUb (17 / 100 : ℚ) ≤ (161 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp3  : phiRatUb (21 / 100 : ℚ) ≤ (618 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp4  : phiRatUb (1 / 4 : ℚ) ≤ (1659 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp5  : phiRatUb (29 / 100 : ℚ) ≤ (3512 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp6  : phiRatUb (33 / 100 : ℚ) ≤ (6323 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp7  : phiRatUb (37 / 100 : ℚ) ≤ (10154 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp8  : phiRatUb (41 / 100 : ℚ) ≤ (15000 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp9  : phiRatUb (9 / 20 : ℚ) ≤ (20807 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp10 : phiRatUb (49 / 100 : ℚ) ≤ (27493 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp11 : phiRatUb (53 / 100 : ℚ) ≤ (34964 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have ht0  := integral_trap_rat 0 (13 / 100) 0 24 (0 : ℝ) (13 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp0 hp1
  have ht1  := integral_trap_rat (13 / 100) (17 / 100) 24 161 (13 / 100 : ℝ) (17 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp1 hp2
  have ht2  := integral_trap_rat (17 / 100) (21 / 100) 161 618 (17 / 100 : ℝ) (21 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp2 hp3
  have ht3  := integral_trap_rat (21 / 100) (1 / 4) 618 1659 (21 / 100 : ℝ) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp3 hp4
  have ht4  := integral_trap_rat (1 / 4) (29 / 100) 1659 3512 (1 / 4 : ℝ) (29 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp4 hp5
  have ht5  := integral_trap_rat (29 / 100) (33 / 100) 3512 6323 (29 / 100 : ℝ) (33 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6
  have ht6  := integral_trap_rat (33 / 100) (37 / 100) 6323 10154 (33 / 100 : ℝ) (37 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 hp7
  have ht7  := integral_trap_rat (37 / 100) (41 / 100) 10154 15000 (37 / 100 : ℝ) (41 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7 hp8
  have ht8  := integral_trap_rat (41 / 100) (9 / 20) 15000 20807 (41 / 100 : ℝ) (9 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp8 hp9
  have ht9  := integral_trap_rat (9 / 20) (49 / 100) 20807 27493 (9 / 20 : ℝ) (49 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp9 hp10
  have ht10 := integral_trap_rat (49 / 100) (53 / 100) 27493 34964 (49 / 100 : ℝ) (53 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp10 hp11
  have hs1  : ∫ t in (0 : ℝ)..(17 / 100 : ℝ), phiIntegrand t = (∫ t in (0 : ℝ)..(13 / 100 : ℝ), phiIntegrand t) + (∫ t in (13 / 100 : ℝ)..(17 / 100 : ℝ), phiIntegrand t) := (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _ _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs2  : ∫ t in (0 : ℝ)..(21 / 100 : ℝ), phiIntegrand t = (∫ t in (0 : ℝ)..(17 / 100 : ℝ), phiIntegrand t) + (∫ t in (17 / 100 : ℝ)..(21 / 100 : ℝ), phiIntegrand t) := (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _ _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs3  : ∫ t in (0 : ℝ)..(1 / 4 : ℝ), phiIntegrand t = (∫ t in (0 : ℝ)..(21 / 100 : ℝ), phiIntegrand t) + (∫ t in (21 / 100 : ℝ)..(1 / 4 : ℝ), phiIntegrand t) := (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _ _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs4  : ∫ t in (0 : ℝ)..(29 / 100 : ℝ), phiIntegrand t = (∫ t in (0 : ℝ)..(1 / 4 : ℝ), phiIntegrand t) + (∫ t in (1 / 4 : ℝ)..(29 / 100 : ℝ), phiIntegrand t) := (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _ _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs5  : ∫ t in (0 : ℝ)..(33 / 100 : ℝ), phiIntegrand t = (∫ t in (0 : ℝ)..(29 / 100 : ℝ), phiIntegrand t) + (∫ t in (29 / 100 : ℝ)..(33 / 100 : ℝ), phiIntegrand t) := (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _ _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs6  : ∫ t in (0 : ℝ)..(37 / 100 : ℝ), phiIntegrand t = (∫ t in (0 : ℝ)..(33 / 100 : ℝ), phiIntegrand t) + (∫ t in (33 / 100 : ℝ)..(37 / 100 : ℝ), phiIntegrand t) := (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _ _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs7  : ∫ t in (0 : ℝ)..(41 / 100 : ℝ), phiIntegrand t = (∫ t in (0 : ℝ)..(37 / 100 : ℝ), phiIntegrand t) + (∫ t in (37 / 100 : ℝ)..(41 / 100 : ℝ), phiIntegrand t) := (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _ _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs8  : ∫ t in (0 : ℝ)..(9 / 20 : ℝ), phiIntegrand t = (∫ t in (0 : ℝ)..(41 / 100 : ℝ), phiIntegrand t) + (∫ t in (41 / 100 : ℝ)..(9 / 20 : ℝ), phiIntegrand t) := (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _ _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs9  : ∫ t in (0 : ℝ)..(49 / 100 : ℝ), phiIntegrand t = (∫ t in (0 : ℝ)..(9 / 20 : ℝ), phiIntegrand t) + (∫ t in (9 / 20 : ℝ)..(49 / 100 : ℝ), phiIntegrand t) := (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _ _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs10 : ∫ t in (0 : ℝ)..(53 / 100 : ℝ), phiIntegrand t = (∫ t in (0 : ℝ)..(49 / 100 : ℝ), phiIntegrand t) + (∫ t in (49 / 100 : ℝ)..(53 / 100 : ℝ), phiIntegrand t) := (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _ _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  linarith

private lemma integral_phi_part2 :
    ∫ t in (53 / 100 : ℝ)..(47 / 50 : ℝ), phiIntegrand t ≤ 1703179 / 50000000 := by
  have hp11 : phiRatUb (53 / 100 : ℚ) ≤ (34964 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp12 : phiRatUb (57 / 100 : ℚ) ≤ (43119 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp13 : phiRatUb (61 / 100 : ℚ) ≤ (51857 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp14 : phiRatUb (13 / 20 : ℚ) ≤ (61084 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp15 : phiRatUb (69 / 100 : ℚ) ≤ (70712 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp16 : phiRatUb (73 / 100 : ℚ) ≤ (80662 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp17 : phiRatUb (77 / 100 : ℚ) ≤ (90862 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp18 : phiRatUb (81 / 100 : ℚ) ≤ (101249 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp19 : phiRatUb (17 / 20 : ℚ) ≤ (111768 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp20 : phiRatUb (89 / 100 : ℚ) ≤ (122369 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have hp21 : phiRatUb (93 / 100 : ℚ) ≤ (133013 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
  have ht11 := integral_trap_rat (53 / 100) (57 / 100) 34964 43119 (53 / 100 : ℝ) (57 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp11 hp12
  have ht12 := integral_trap_rat (57 / 100) (61 / 100) 43119 51857 (57 / 100 : ℝ) (61 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp12 hp13
  have ht13 := integral_trap_rat (61 / 100) (13 / 20) 51857 61084 (61 / 100 : ℝ) (13 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp13 hp14
  have ht14 := integral_trap_rat (13 / 20) (69 / 100) 61084 70712 (13 / 20 : ℝ) (69 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp14 hp15
  have ht15 := integral_trap_rat (69 / 100) (73 / 100) 70712 80662 (69 / 100 : ℝ) (73 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp15 hp16
  have ht16 := integral_trap_rat (73 / 100) (77 / 100) 80662 90862 (73 / 100 : ℝ) (77 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp16 hp17
  have ht17 := integral_trap_rat (77 / 100) (81 / 100) 90862 101249 (77 / 100 : ℝ) (81 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp17 hp18
  have ht18 := integral_trap_rat (81 / 100) (17 / 20) 101249 111768 (81 / 100 : ℝ) (17 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp18 hp19
  have ht19 := integral_trap_rat (17 / 20) (89 / 100) 111768 122369 (17 / 20 : ℝ) (89 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp19 hp20
  have ht20 := integral_trap_rat (89 / 100) (93 / 100) 122369 133013 (89 / 100 : ℝ) (93 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp20 hp21
  have hr_mid : ∫ t in (93 / 100 : ℝ)..(47 / 50 : ℝ), phiIntegrand t ≤
      ((135676 : ℝ) / 1000000) * ((47 / 50 : ℝ) - (93 / 100 : ℝ)) := by
    have h := integral_le_right (a := (93 / 100 : ℝ)) (b := (47 / 50 : ℝ)) (by norm_num) (by norm_num)
    have hq_ub : phiRatUb (47 / 50 : ℚ) ≤ (135676 : ℚ) / 1000000 := by norm_num [phiRatUb, expTaylor8]
    have hq_r := (Rat.cast_le (K := ℝ)).mpr hq_ub; push_cast at hq_r
    have h1 : phiIntegrand ((47 / 50 : ℚ) : ℝ) ≤ (135676 : ℝ) / 1000000 :=
      le_trans (phiIntegrand_le_phiRatUb (47 / 50)) hq_r
    have hq : ((47 / 50 : ℚ) : ℝ) = (47 / 50 : ℝ) := by norm_num
    rw [hq] at h1
    nlinarith
  have hs12 : ∫ t in (53 / 100 : ℝ)..(61 / 100 : ℝ), phiIntegrand t = (∫ t in (53 / 100 : ℝ)..(57 / 100 : ℝ), phiIntegrand t) + (∫ t in (57 / 100 : ℝ)..(61 / 100 : ℝ), phiIntegrand t) := (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _ _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs13 : ∫ t in (53 / 100 : ℝ)..(13 / 20 : ℝ), phiIntegrand t = (∫ t in (53 / 100 : ℝ)..(61 / 100 : ℝ), phiIntegrand t) + (∫ t in (61 / 100 : ℝ)..(13 / 20 : ℝ), phiIntegrand t) := (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _ _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs14 : ∫ t in (53 / 100 : ℝ)..(69 / 100 : ℝ), phiIntegrand t = (∫ t in (53 / 100 : ℝ)..(13 / 20 : ℝ), phiIntegrand t) + (∫ t in (13 / 20 : ℝ)..(69 / 100 : ℝ), phiIntegrand t) := (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _ _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs15 : ∫ t in (53 / 100 : ℝ)..(73 / 100 : ℝ), phiIntegrand t = (∫ t in (53 / 100 : ℝ)..(69 / 100 : ℝ), phiIntegrand t) + (∫ t in (69 / 100 : ℝ)..(73 / 100 : ℝ), phiIntegrand t) := (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _ _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs16 : ∫ t in (53 / 100 : ℝ)..(77 / 100 : ℝ), phiIntegrand t = (∫ t in (53 / 100 : ℝ)..(73 / 100 : ℝ), phiIntegrand t) + (∫ t in (73 / 100 : ℝ)..(77 / 100 : ℝ), phiIntegrand t) := (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _ _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs17 : ∫ t in (53 / 100 : ℝ)..(81 / 100 : ℝ), phiIntegrand t = (∫ t in (53 / 100 : ℝ)..(77 / 100 : ℝ), phiIntegrand t) + (∫ t in (77 / 100 : ℝ)..(81 / 100 : ℝ), phiIntegrand t) := (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _ _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs18 : ∫ t in (53 / 100 : ℝ)..(17 / 20 : ℝ), phiIntegrand t = (∫ t in (53 / 100 : ℝ)..(81 / 100 : ℝ), phiIntegrand t) + (∫ t in (81 / 100 : ℝ)..(17 / 20 : ℝ), phiIntegrand t) := (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _ _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs19 : ∫ t in (53 / 100 : ℝ)..(89 / 100 : ℝ), phiIntegrand t = (∫ t in (53 / 100 : ℝ)..(17 / 20 : ℝ), phiIntegrand t) + (∫ t in (17 / 20 : ℝ)..(89 / 100 : ℝ), phiIntegrand t) := (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _ _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs20 : ∫ t in (53 / 100 : ℝ)..(93 / 100 : ℝ), phiIntegrand t = (∫ t in (53 / 100 : ℝ)..(89 / 100 : ℝ), phiIntegrand t) + (∫ t in (89 / 100 : ℝ)..(93 / 100 : ℝ), phiIntegrand t) := (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _ _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs21 : ∫ t in (53 / 100 : ℝ)..(47 / 50 : ℝ), phiIntegrand t = (∫ t in (53 / 100 : ℝ)..(93 / 100 : ℝ), phiIntegrand t) + (∫ t in (93 / 100 : ℝ)..(47 / 50 : ℝ), phiIntegrand t) := (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _ _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  linarith

private lemma integral_phi_part3 :
    ∫ t in (47 / 50 : ℝ)..(16763 / 10000 : ℝ), phiIntegrand t ≤ 6734737299 / 40000000000 := by
  have hm0 := integral_mid_rat (47 / 50) (82563 / 80000) 147921 (47 / 50 : ℝ) (82563 / 80000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [phiRatUb, expTaylor8])
  have hm1 := integral_mid_rat (82563 / 80000) (44963 / 40000) 172231 (82563 / 80000 : ℝ) (44963 / 40000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [phiRatUb, expTaylor8])
  have hm2 := integral_mid_rat (44963 / 40000) (97289 / 80000) 196088 (44963 / 40000 : ℝ) (97289 / 80000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [phiRatUb, expTaylor8])
  have hm3 := integral_mid_rat (97289 / 80000) (26163 / 20000) 219312 (97289 / 80000 : ℝ) (26163 / 20000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [phiRatUb, expTaylor8])
  have hm4 := integral_mid_rat (26163 / 20000) (22403 / 16000) 241791 (26163 / 20000 : ℝ) (22403 / 16000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [phiRatUb, expTaylor8])
  have hm5 := integral_mid_rat (22403 / 16000) (59689 / 40000) 263460 (22403 / 16000 : ℝ) (59689 / 40000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [phiRatUb, expTaylor8])
  have hm6 := integral_mid_rat (59689 / 40000) (126741 / 80000) 284285 (59689 / 40000 : ℝ) (126741 / 80000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [phiRatUb, expTaylor8])
  have hm7 := integral_mid_rat (126741 / 80000) (16763 / 10000) 304258 (126741 / 80000 : ℝ) (16763 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [phiRatUb, expTaylor8])
  have hs23 : ∫ t in (47 / 50 : ℝ)..(44963 / 40000 : ℝ), phiIntegrand t = (∫ t in (47 / 50 : ℝ)..(82563 / 80000 : ℝ), phiIntegrand t) + (∫ t in (82563 / 80000 : ℝ)..(44963 / 40000 : ℝ), phiIntegrand t) := (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _ _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs24 : ∫ t in (47 / 50 : ℝ)..(97289 / 80000 : ℝ), phiIntegrand t = (∫ t in (47 / 50 : ℝ)..(44963 / 40000 : ℝ), phiIntegrand t) + (∫ t in (44963 / 40000 : ℝ)..(97289 / 80000 : ℝ), phiIntegrand t) := (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _ _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs25 : ∫ t in (47 / 50 : ℝ)..(26163 / 20000 : ℝ), phiIntegrand t = (∫ t in (47 / 50 : ℝ)..(97289 / 80000 : ℝ), phiIntegrand t) + (∫ t in (97289 / 80000 : ℝ)..(26163 / 20000 : ℝ), phiIntegrand t) := (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _ _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs26 : ∫ t in (47 / 50 : ℝ)..(22403 / 16000 : ℝ), phiIntegrand t = (∫ t in (47 / 50 : ℝ)..(26163 / 20000 : ℝ), phiIntegrand t) + (∫ t in (26163 / 20000 : ℝ)..(22403 / 16000 : ℝ), phiIntegrand t) := (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _ _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs27 : ∫ t in (47 / 50 : ℝ)..(59689 / 40000 : ℝ), phiIntegrand t = (∫ t in (47 / 50 : ℝ)..(22403 / 16000 : ℝ), phiIntegrand t) + (∫ t in (22403 / 16000 : ℝ)..(59689 / 40000 : ℝ), phiIntegrand t) := (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _ _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs28 : ∫ t in (47 / 50 : ℝ)..(126741 / 80000 : ℝ), phiIntegrand t = (∫ t in (47 / 50 : ℝ)..(59689 / 40000 : ℝ), phiIntegrand t) + (∫ t in (59689 / 40000 : ℝ)..(126741 / 80000 : ℝ), phiIntegrand t) := (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _ _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hs29 : ∫ t in (47 / 50 : ℝ)..(16763 / 10000 : ℝ), phiIntegrand t = (∫ t in (47 / 50 : ℝ)..(126741 / 80000 : ℝ), phiIntegrand t) + (∫ t in (126741 / 80000 : ℝ)..(16763 / 10000 : ℝ), phiIntegrand t) := (intervalIntegral.integral_add_adjacent_intervals (continuous_phiIntegrand.intervalIntegrable _ _) (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  linarith

/-- **Unconditional Proof of `g(21/20) > 591/2000`** (via 30-interval rational convexity/concavity
    integration of `phiIntegrand` on `[0, 16763/10000]`; zero Euler constant, zero DLMF). -/
theorem g_fn_lambda_gt : (591 / 2000 : ℝ) < g_fn (21 / 20) := by
  -- Step 1: `x ↦ Phi x - (20/41) D(x)` is strictly increasing on `(0, x(21/20)]`
  have hx0_lt : (16763 / 10000 : ℝ) < xOfR (21 / 20) := by
    have h1 : xOfR (rOfX (16763 / 10000)) = 16763 / 10000 := xOfR_rOfX (by norm_num)
    rw [← h1]
    apply xOfR_strictMonoOn (by unfold rOfX; norm_num) (by norm_num)
    unfold rOfX; norm_num
  let Q : ℝ → ℝ := fun x => Phi x - (20 / 41 : ℝ) * D_fn x
  have hQ_deriv : ∀ x ∈ Ioo (0 : ℝ) (xOfR (21 / 20)),
      HasDerivAt Q (A_fn x - (20 / 41 : ℝ) * (x / (1 + x))) x :=
    fun x hx => (hasDerivAt_Phi hx.1).sub ((hasDerivAt_D_fn (by linarith [hx.1])).const_mul (20 / 41))
  have hQ_mono : StrictMonoOn Q (Icc (16763 / 10000) (xOfR (21 / 20))) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro x hx
      exact (hasDerivAt_Phi (by linarith [hx.1])).sub
        ((hasDerivAt_D_fn (by linarith [hx.1])).const_mul (20 / 41)) |>.continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := by linarith [hx.1]
      rw [(hQ_deriv x ⟨hx0, hx.2⟩).deriv]
      unfold A_fn
      have hr_le : rOfX x ≤ 21 / 20 := by
        rw [← rOfX_xOfR (r := (21 / 20 : ℝ)) (by norm_num)]
        exact rOfX_strictMonoOn.monotoneOn (le_of_lt hx0) (xOfR_nonneg (by norm_num)) (le_of_lt hx.2)
      -- `(x/(1+x)) * exp(-β) = (1 + β) * exp(-β) * (r/(1+r)) < r/(1+r) ≤ 21/41`
      have h1eb : (1 + beta x) * Real.exp (-beta x) < 1 := by
        have hb : 0 < beta x := by unfold beta; positivity
        have h := exp_neg_lt_inv_one_add hb
        have hpos : 0 < 1 + beta x := by linarith
        have := mul_lt_mul_of_pos_left h hpos
        rwa [mul_one_div_cancel hpos.ne'] at this
      have hfac_eq : x / (1 + x) * Real.exp (-beta x) =
          (1 + beta x) * Real.exp (-beta x) * (rOfX x / (1 + rOfX x)) := by
        unfold beta rOfX
        have h1 : (1 + x : ℝ) ≠ 0 := by linarith
        have h2 : (x ^ 2 + x + 1 : ℝ) ≠ 0 := by nlinarith
        field_simp [hx0.ne', h1, h2]; ring
      have hfrac_le : rOfX x / (1 + rOfX x) ≤ 21 / 41 := by
        have hr0 : 0 < rOfX x := by unfold rOfX; positivity
        rw [div_le_iff₀ (by linarith)]
        linarith
      have hrfrac_pos : 0 < rOfX x / (1 + rOfX x) := by unfold rOfX; positivity
      have hlt1 : x / (1 + x) * Real.exp (-beta x) < 21 / 41 := by
        rw [hfac_eq]
        calc (1 + beta x) * Real.exp (-beta x) * (rOfX x / (1 + rOfX x))
            < 1 * (rOfX x / (1 + rOfX x)) := mul_lt_mul_of_pos_right h1eb hrfrac_pos
          _ = rOfX x / (1 + rOfX x) := one_mul _
          _ ≤ 21 / 41 := hfrac_le
      have hrew : x / (1 + x) - (x / (1 + x)) ^ 2 * Real.exp (-beta x) -
          (20 / 41 : ℝ) * (x / (1 + x)) =
          (x / (1 + x)) * (21 / 41 - (x / (1 + x)) * Real.exp (-beta x)) := by ring
      rw [hrew]
      exact mul_pos (by positivity) (by linarith)
  have hg_gt_Q : 2 * Q (16763 / 10000) < g_fn (21 / 20) := by
    have hlt := hQ_mono (left_mem_Icc.mpr (le_of_lt hx0_lt)) (right_mem_Icc.mpr (le_of_lt hx0_lt)) hx0_lt
    have hglam : g_fn (21 / 20) = 2 * Q (xOfR (21 / 20)) := by
      unfold g_fn Q; ring
    linarith
  -- Step 2: Combine the 3 exact rational integral parts
  have h1 := integral_phi_part1
  have h2 := integral_phi_part2
  have h3 := integral_phi_part3
  have ha1 : ∫ t in (0 : ℝ)..(47 / 50 : ℝ), phiIntegrand t =
      (∫ t in (0 : ℝ)..(53 / 100 : ℝ), phiIntegrand t) +
      (∫ t in (53 / 100 : ℝ)..(47 / 50 : ℝ), phiIntegrand t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (continuous_phiIntegrand.intervalIntegrable _ _)
      (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have ha2 : ∫ t in (0 : ℝ)..(16763 / 10000 : ℝ), phiIntegrand t =
      (∫ t in (0 : ℝ)..(47 / 50 : ℝ), phiIntegrand t) +
      (∫ t in (47 / 50 : ℝ)..(16763 / 10000 : ℝ), phiIntegrand t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (continuous_phiIntegrand.intervalIntegrable _ _)
      (continuous_phiIntegrand.intervalIntegrable _ _)).symm
  have hQ_eval : Q (16763 / 10000) =
      (21 / 41 : ℝ) * (16763 / 10000 - Real.log (26763 / 10000)) -
        ∫ t in (0 : ℝ)..(16763 / 10000 : ℝ), phiIntegrand t := by
    unfold Q Phi D_fn
    have hrew : (1 + 16763 / 10000 : ℝ) = 26763 / 10000 := by norm_num
    rw [hrew]; ring
  have hlog_ub := log_26763_10000_lt
  linarith

/-- **Zhang Eq. (C.16):** For all `1/2 ≤ r ≤ 21/20`, `(7/20) r - 51/700 < g(r)`. -/
theorem zhang_C16 {r : ℝ} (hr1 : 1 / 2 ≤ r) (hr2 : r ≤ 21 / 20) :
    (7 / 20 : ℝ) * r - 51 / 700 < g_fn r := by
  have hdiff : g_fn (21 / 20) - g_fn r ≤ (7 / 20 : ℝ) * (21 / 20 - r) := by
    rcases eq_or_lt_of_le hr2 with rfl | hlt
    · simp
    have hcont : ContinuousOn g_fn (Icc r (21 / 20)) :=
      continuousOn_g_fn.mono (fun y hy => mem_Ici.mpr (by linarith [hy.1, hr1]))
    have hderiv : ∀ y ∈ Ioo r (21 / 20), HasDerivAt g_fn (gDeriv y) y :=
      fun y hy => hasDerivAt_g_fn (by linarith [hy.1, hr1])
    obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope g_fn gDeriv hlt hcont hderiv
    have hc3 := zhang_C3 (r := ξ) (by linarith [hξ.1]) (le_of_lt hξ.2)
    rw [hmvt, div_lt_iff₀ (sub_pos.mpr hlt)] at hc3
    linarith
  linarith [g_fn_lambda_gt]

/-- **Integrated Zhang Eq. (C.4):** For all `r ≥ 21/20`,
    `g(r) > 591/2000 + (14/9) log((1 + r)/(41/20)) + (647/360) (1/(1 + r) - 20/41)`. -/
theorem zhang_C4_integrated {r : ℝ} (hr : 21 / 20 ≤ r) :
    591 / 2000 + (14 / 9 : ℝ) * Real.log ((1 + r) / (41 / 20)) +
      (647 / 360 : ℝ) * (1 / (1 + r) - 20 / 41) < g_fn r := by
  let L : ℝ → ℝ := fun y =>
    591 / 2000 + (14 / 9 : ℝ) * Real.log ((1 + y) / (41 / 20)) +
      (647 / 360 : ℝ) * (1 / (1 + y) - 20 / 41)
  have hL_lam : L (21 / 20) = 591 / 2000 := by
    dsimp [L]
    have h1 : (1 + (21 / 20 : ℝ)) / (41 / 20) = 1 := by norm_num
    have h2 : 1 / (1 + (21 / 20 : ℝ)) - 20 / 41 = 0 := by norm_num
    rw [h1, Real.log_one, h2]; ring
  have hL_deriv : ∀ y ∈ Ici (21 / 20 : ℝ),
      HasDerivAt L ((14 / 9 : ℝ) / (1 + y) - (647 / 360 : ℝ) / (1 + y) ^ 2) y := by
    intro y hy
    have h1 : 0 < 1 + y := by linarith [mem_Ici.mp hy]
    have hlog : HasDerivAt (fun s => Real.log ((1 + s) / (41 / 20))) (1 / (1 + y)) y := by
      have hq : HasDerivAt (fun s => (1 + s) / (41 / 20)) (1 / (41 / 20)) y := by
        simpa using ((hasDerivAt_id y).const_add 1).div_const (41 / 20 : ℝ)
      convert hq.log (by positivity) using 1
      field_simp [h1.ne']
    have hinv : HasDerivAt (fun s => 1 / (1 + s) - 20 / 41) (-1 / (1 + y) ^ 2) y := by
      have hfun : (fun s : ℝ => 1 / (1 + s)) = (fun s => (1 + s)⁻¹) := funext fun s => one_div _
      have hr' : HasDerivAt (fun s => 1 / (1 + s)) (-1 / (1 + y) ^ 2) y := by
        rw [hfun]
        simpa using ((hasDerivAt_id y).const_add 1).inv h1.ne'
      exact hr'.sub_const (20 / 41 : ℝ)
    convert ((hlog.const_mul (14 / 9 : ℝ)).const_add (591 / 2000 : ℝ)).add
        (hinv.const_mul (647 / 360 : ℝ)) using 1
    ring
  have hmono : MonotoneOn (fun y => g_fn y - L y) (Ici (21 / 20)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (21 / 20))
    · intro y hy
      exact ((hasDerivAt_g_fn (by linarith [mem_Ici.mp hy])).sub (hL_deriv y hy)).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      exact ((hasDerivAt_g_fn (by linarith [mem_Ioi.mp hy])).sub
        (hL_deriv y (mem_Ici.mpr (le_of_lt (mem_Ioi.mp hy))))).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hy_ge : 21 / 20 ≤ y := le_of_lt (mem_Ioi.mp hy)
      rw [((hasDerivAt_g_fn (by linarith)).fun_sub (hL_deriv y hy_ge)).deriv]
      have := zhang_C4 (r := y) (by linarith)
      linarith
  have hge := hmono self_mem_Ici hr hr
  have hlam_pos : 0 < g_fn (21 / 20) - L (21 / 20) := by
    rw [hL_lam]; linarith [g_fn_lambda_gt]
  have hpos : 0 < g_fn r - L r := lt_of_lt_of_le hlam_pos hge
  dsimp only [L] at hpos
  linarith

/-! ### Section 3: Rational Bounds on `r u h'(x; u)` & All 23 Exact Bernstein/Ray Certificates -/

/-- Elementary rational upper bound on `r u h'(x; u)` using `e^{-β} > 0` and Zhang Eq. (B.7) `N = 1`. -/
noncomputable def ruhpEb0 (x : ℝ) : ℝ :=
  rOfX x * (x * (1 + x) / (x ^ 2 + x + 1)) *
    (x / (1 + x) + (x * (1 + x) / (x ^ 2 + x + 1)) *
      (x / (1 + x) - (2 * (x / (2 + x)) + (2 / 3) * (x / (2 + x)) ^ 3)) / x ^ 2)

/-- Elementary rational upper bound on `r u h'(x; u)` using cubic `e^{-β} > 1 - β + β^2/2 - β^3/6`. -/
noncomputable def ruhpTay (x : ℝ) : ℝ :=
  rOfX x * (x * (1 + x) / (x ^ 2 + x + 1)) *
    (x / (1 + x) - (x / (1 + x)) ^ 2 *
      (1 - 1 / (x * (1 + x)) + (1 / (x * (1 + x))) ^ 2 / 2 - (1 / (x * (1 + x))) ^ 3 / 6) +
      (x * (1 + x) / (x ^ 2 + x + 1)) *
        (x / (1 + x) - (2 * (x / (2 + x)) + (2 / 3) * (x / (2 + x)) ^ 3)) / x ^ 2)

/-- Exact derivative of `ruhpTay` with respect to `x`. -/
noncomputable def dRuhpTay (x : ℝ) : ℝ :=
  x * (22 * x ^ 13 + 258 * x ^ 12 + 1463 * x ^ 11 + 5193 * x ^ 10 + 12660 * x ^ 9 +
    22179 * x ^ 8 + 28594 * x ^ 7 + 27265 * x ^ 6 + 18769 * x ^ 5 + 8594 * x ^ 4 +
    2024 * x ^ 3 - 64 * x ^ 2 - 80 * x + 32) /
    (6 * (1 + x) ^ 6 * (2 + x) ^ 4 * (x ^ 2 + x + 1) ^ 3)

noncomputable def rhsTay (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (rOfX x ^ 2 - rOfX x ^ 4 / 2 + rOfX x ^ 6 / 3)

noncomputable def rhsTanHalf (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (811 / 2000 + (2 / 3 : ℝ) * (rOfX x ^ 2 - 1 / 2))

noncomputable def rhsTanOne (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1733 / 2500 + (1 / 2 : ℝ) * (rOfX x ^ 2 - 1))

noncomputable def dF3Rat (k α x : ℝ) : ℝ :=
  (k / 2) * ((14 / 9 : ℝ) / (1 + rOfX x) - (647 / 360 : ℝ) / (1 + rOfX x) ^ 2) *
    (x * (x + 2) / (1 + x) ^ 2) -
  α * dRuhpTay x -
  rOfX x * (x * (x + 2) / (1 + x) ^ 2) / (1 + rOfX x ^ 2)

noncomputable def f3MidRat (ra rb la lb ym lym x : ℝ) : ℝ :=
  (3 / 2 : ℝ) * (591 / 2000 + (14 / 9 : ℝ) * (la + (lb - la) * (rOfX x - ra) / (rb - ra) - 7179 / 10000) +
    (647 / 360 : ℝ) * (1 / (1 + rOfX x) - 20 / 41)) -
  (29 / 100 : ℝ) * ruhpTay x -
  (1 / 2 : ℝ) * (lym + (rOfX x ^ 2 - ym) / (1 + ym))

lemma ru_hDeriv_lt_ruhpEb0 {x : ℝ} (hx : 0 < x) :
    rOfX x * uOfR (rOfX x) * hDeriv x (uOfR (rOfX x)) < ruhpEb0 x := by
  rw [uOfR_eq_of_x (le_of_lt hx)]
  unfold hDeriv A_fn B_fn ruhpEb0
  have hr : 0 < rOfX x := by unfold rOfX; positivity
  have hu : 0 < x * (1 + x) / (x ^ 2 + x + 1) := by
    have : 0 < x ^ 2 + x + 1 := by nlinarith
    positivity
  apply mul_lt_mul_of_pos_left _ (mul_pos hr hu)
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have hB_rew : (x - (1 + x) * Real.log (1 + x)) / (x ^ 2 * (1 + x)) =
      (x / (1 + x) - Real.log (1 + x)) / x ^ 2 := by
    field_simp [hx.ne', h1]
  rw [hB_rew]
  have hlog := log_one_add_gt_w3 hx
  have hexp : 0 < (x / (1 + x)) ^ 2 * Real.exp (-beta x) := by positivity
  have hB_lt : (x / (1 + x) - Real.log (1 + x)) / x ^ 2 <
      (x / (1 + x) - (2 * (x / (2 + x)) + (2 / 3) * (x / (2 + x)) ^ 3)) / x ^ 2 :=
    div_lt_div_of_pos_right (by linarith) (by positivity)
  have hu_lt := mul_lt_mul_of_pos_left hB_lt hu
  have hassoc : x * (1 + x) / (x ^ 2 + x + 1) *
      (x / (1 + x) - (2 * (x / (2 + x)) + 2 / 3 * (x / (2 + x)) ^ 3)) / x ^ 2 =
    x * (1 + x) / (x ^ 2 + x + 1) *
      ((x / (1 + x) - (2 * (x / (2 + x)) + 2 / 3 * (x / (2 + x)) ^ 3)) / x ^ 2) := by ring
  linarith

lemma ru_hDeriv_lt_ruhpTay {x : ℝ} (hx : 0 < x) :
    rOfX x * uOfR (rOfX x) * hDeriv x (uOfR (rOfX x)) < ruhpTay x := by
  rw [uOfR_eq_of_x (le_of_lt hx)]
  unfold hDeriv A_fn B_fn ruhpTay beta
  have hr : 0 < rOfX x := by unfold rOfX; positivity
  have hu : 0 < x * (1 + x) / (x ^ 2 + x + 1) := by
    have : 0 < x ^ 2 + x + 1 := by nlinarith
    positivity
  apply mul_lt_mul_of_pos_left _ (mul_pos hr hu)
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have hB_rew : (x - (1 + x) * Real.log (1 + x)) / (x ^ 2 * (1 + x)) =
      (x / (1 + x) - Real.log (1 + x)) / x ^ 2 := by
    field_simp [hx.ne', h1]
  rw [hB_rew]
  have hlog := log_one_add_gt_w3 hx
  have hb_pos : 0 < 1 / (x * (1 + x)) := by positivity
  have hexp := exp_neg_gt_cubic hb_pos
  have hsq : 0 < (x / (1 + x)) ^ 2 := by positivity
  have hE_lt : (x / (1 + x)) ^ 2 * (1 - 1 / (x * (1 + x)) + (1 / (x * (1 + x))) ^ 2 / 2 -
      (1 / (x * (1 + x))) ^ 3 / 6) <
      (x / (1 + x)) ^ 2 * Real.exp (-(1 / (x * (1 + x)))) :=
    mul_lt_mul_of_pos_left hexp hsq
  have hB_lt : (x / (1 + x) - Real.log (1 + x)) / x ^ 2 <
      (x / (1 + x) - (2 * (x / (2 + x)) + (2 / 3) * (x / (2 + x)) ^ 3)) / x ^ 2 :=
    div_lt_div_of_pos_right (by linarith) (by positivity)
  have hu_lt := mul_lt_mul_of_pos_left hB_lt hu
  have hassoc : x * (1 + x) / (x ^ 2 + x + 1) *
      (x / (1 + x) - (2 * (x / (2 + x)) + 2 / 3 * (x / (2 + x)) ^ 3)) / x ^ 2 =
    x * (1 + x) / (x ^ 2 + x + 1) *
      ((x / (1 + x) - (2 * (x / (2 + x)) + 2 / 3 * (x / (2 + x)) ^ 3)) / x ^ 2) := by ring
  linarith

lemma ruhpTay_eq_rat {x : ℝ} (hx : 0 < x) :
    ruhpTay x =
      x ^ 2 * (6 * x ^ 10 + 56 * x ^ 9 + 234 * x ^ 8 + 567 * x ^ 7 + 874 * x ^ 6 +
        889 * x ^ 5 + 586 * x ^ 4 + 213 * x ^ 3 + 14 * x ^ 2 - 4 * x + 8) /
        (6 * (1 + x) ^ 5 * (2 + x) ^ 3 * (x ^ 2 + x + 1) ^ 2) := by
  unfold ruhpTay rOfX
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have h2 : (2 + x : ℝ) ≠ 0 := by linarith
  have h3 : (x ^ 2 + x + 1 : ℝ) ≠ 0 := by nlinarith
  field_simp [hx.ne', h1, h2, h3]
  ring

lemma hasDerivAt_ruhpTay {x : ℝ} (hx : 0 < x) :
    HasDerivAt ruhpTay (dRuhpTay x) x := by
  have hev : ruhpTay =ᶠ[𝓝 x] fun t =>
      t ^ 2 * (6 * t ^ 10 + 56 * t ^ 9 + 234 * t ^ 8 + 567 * t ^ 7 + 874 * t ^ 6 +
        889 * t ^ 5 + 586 * t ^ 4 + 213 * t ^ 3 + 14 * t ^ 2 - 4 * t + 8) /
        (6 * (1 + t) ^ 5 * (2 + t) ^ 3 * (t ^ 2 + t + 1) ^ 2) := by
    filter_upwards [lt_mem_nhds hx] with t ht; exact ruhpTay_eq_rat ht
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have h2 : (2 + x : ℝ) ≠ 0 := by linarith
  have h3 : (x ^ 2 + x + 1 : ℝ) ≠ 0 := by nlinarith
  have hden : 6 * (1 + x) ^ 5 * (2 + x) ^ 3 * (x ^ 2 + x + 1) ^ 2 ≠ 0 := by positivity
  -- Compute derivative of the rational numerator and denominator directly
  let N : ℝ → ℝ := fun t =>
    6 * t ^ 12 + 56 * t ^ 11 + 234 * t ^ 10 + 567 * t ^ 9 + 874 * t ^ 8 +
    889 * t ^ 7 + 586 * t ^ 6 + 213 * t ^ 5 + 14 * t ^ 4 - 4 * t ^ 3 + 8 * t ^ 2
  let N' : ℝ :=
    72 * x ^ 11 + 616 * x ^ 10 + 2340 * x ^ 9 + 5103 * x ^ 8 + 6992 * x ^ 7 +
    6223 * x ^ 6 + 3516 * x ^ 5 + 1065 * x ^ 4 + 56 * x ^ 3 - 12 * x ^ 2 + 16 * x
  have hN : HasDerivAt N N' x := by
    unfold N N'
    have p12 := (hasDerivAt_pow 12 x).const_mul (6 : ℝ)
    have p11 := (hasDerivAt_pow 11 x).const_mul (56 : ℝ)
    have p10 := (hasDerivAt_pow 10 x).const_mul (234 : ℝ)
    have p9  := (hasDerivAt_pow 9 x).const_mul (567 : ℝ)
    have p8  := (hasDerivAt_pow 8 x).const_mul (874 : ℝ)
    have p7  := (hasDerivAt_pow 7 x).const_mul (889 : ℝ)
    have p6  := (hasDerivAt_pow 6 x).const_mul (586 : ℝ)
    have p5  := (hasDerivAt_pow 5 x).const_mul (213 : ℝ)
    have p4  := (hasDerivAt_pow 4 x).const_mul (14 : ℝ)
    have p3  := (hasDerivAt_pow 3 x).const_mul (4 : ℝ)
    have p2  := (hasDerivAt_pow 2 x).const_mul (8 : ℝ)
    convert (((((((((p12.add p11).add p10).add p9).add p8).add p7).add p6).add p5).add p4).sub p3).add p2 using 1
    ring
  let D : ℝ → ℝ := fun t => 6 * (1 + t) ^ 5 * (2 + t) ^ 3 * (t ^ 2 + t + 1) ^ 2
  let D' : ℝ :=
    6 * (5 * (1 + x) ^ 4 * (2 + x) ^ 3 * (x ^ 2 + x + 1) ^ 2 +
         (1 + x) ^ 5 * (3 * (2 + x) ^ 2) * (x ^ 2 + x + 1) ^ 2 +
         (1 + x) ^ 5 * (2 + x) ^ 3 * (2 * (x ^ 2 + x + 1) * (2 * x + 1)))
  have hD : HasDerivAt D D' x := by
    have hd1 : HasDerivAt (fun t : ℝ => (1 + t) ^ 5) (5 * (1 + x) ^ 4) x := by
      simpa using ((hasDerivAt_id x).const_add 1).pow 5
    have hd2 : HasDerivAt (fun t : ℝ => (2 + t) ^ 3) (3 * (2 + x) ^ 2) x := by
      simpa using ((hasDerivAt_id x).const_add 2).pow 3
    have hd3 : HasDerivAt (fun t : ℝ => (t ^ 2 + t + 1) ^ 2) (2 * (x ^ 2 + x + 1) * (2 * x + 1)) x := by
      have hq : HasDerivAt (fun t : ℝ => t ^ 2 + t + 1) (2 * x + 1) x := by
        convert ((hasDerivAt_pow 2 x).add (hasDerivAt_id x)).add_const 1 using 1; ring
      simpa [pow_one] using hq.pow 2
    convert (((hd1.const_mul (6 : ℝ)).mul hd2).mul hd3) using 1
    dsimp [D']; ring
  have hq := hN.div hD hden
  have hev' : ruhpTay =ᶠ[𝓝 x] fun t => N t / D t := by
    filter_upwards [hev] with t ht
    rw [ht]; dsimp [N, D]; ring
  have hres := hq.congr_of_eventuallyEq hev'
  convert hres using 1
  unfold dRuhpTay
  dsimp [N, N', D, D']
  field_simp [h1, h2, h3]
  ring

lemma ruhpTay_strictMono_ge_one : StrictMonoOn ruhpTay (Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 1)
  · exact fun x hx => (hasDerivAt_ruhpTay (by linarith [mem_Ici.mp hx])).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx1 : 1 < x := mem_Ioi.mp hx
    rw [(hasDerivAt_ruhpTay (by linarith)).deriv]
    unfold dRuhpTay
    apply div_pos _ (by positivity)
    have hpoly : 0 < 22 * x ^ 13 + 258 * x ^ 12 + 1463 * x ^ 11 + 5193 * x ^ 10 + 12660 * x ^ 9 +
        22179 * x ^ 8 + 28594 * x ^ 7 + 27265 * x ^ 6 + 18769 * x ^ 5 + 8594 * x ^ 4 +
        2024 * x ^ 3 - 64 * x ^ 2 - 80 * x + 32 := by
      have h1 : 64 * x ^ 2 + 80 * x < 2024 * x ^ 3 := by nlinarith
      have h2 : 0 ≤ 22 * x ^ 13 + 258 * x ^ 12 + 1463 * x ^ 11 + 5193 * x ^ 10 + 12660 * x ^ 9 +
          22179 * x ^ 8 + 28594 * x ^ 7 + 27265 * x ^ 6 + 18769 * x ^ 5 + 8594 * x ^ 4 := by positivity
      linarith
    exact mul_pos (by linarith) hpoly

/-- Endpoint positivity helper for homogeneous Bernstein sums `a * v^d + mid + b * u^d`. -/
private lemma pos_of_endpoints_pos_lin {u v p q a b mid : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (_hp : 0 < p) (hq : 0 < q) (hsum : 0 < p * u + q * v)
    (ha : 0 < a) (hb : 0 < b) (hmid : 0 ≤ mid) (d : ℕ) :
    0 < a * v ^ d + mid + b * u ^ d := by
  by_cases h : u = 0
  · subst h
    have hv' : 0 < v := by nlinarith
    positivity
  · have hu' : 0 < u := lt_of_le_of_ne hu (Ne.symm h)
    positivity

/-! #### Exact Integer Homogeneous Bernstein & Shifted-Ray Certificates (All 23 Regimes) -/

private lemma poly1A_k3 {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    0 < ((3 : ℝ) / 2) * (9 / 10) * (rOfX x / (1 + rOfX x)) ^ 2 - (29 / 100) * ruhpEb0 x - rhsTay x := by
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have h2 : (2 + x : ℝ) ≠ 0 := by linarith
  have h3 : (x ^ 2 + x + 1 : ℝ) ≠ 0 := by nlinarith
  have hEq : ((3 : ℝ) / 2) * (9 / 10) * (rOfX x / (1 + rOfX x)) ^ 2 - (29 / 100) * ruhpEb0 x - rhsTay x = (x ^ 4 * ((1692 : ℝ) + (12574 : ℝ) * x + (37969 : ℝ) * x ^ 2 + (57132 : ℝ) * x ^ 3 + (35021 : ℝ) * x ^ 4 + (-20635 : ℝ) * x ^ 5 + (-56646 : ℝ) * x ^ 6 + (-45821 : ℝ) * x ^ 7 + (-15063 : ℝ) * x ^ 8 + (2911 : ℝ) * x ^ 9 + (3963 : ℝ) * x ^ 10 + (-100 : ℝ) * x ^ 11 + (-1850 : ℝ) * x ^ 12 + (-1275 : ℝ) * x ^ 13 + (-400 : ℝ) * x ^ 14 + (-50 : ℝ) * x ^ 15)) / ((300 : ℝ) * (1 + x) ^ 6 * (2 + x) ^ 3 * (x ^ 2 + x + 1) ^ 2) := by
    unfold ruhpEb0 rhsTay rOfX
    field_simp [hx0.ne', h1, h2, h3]
    ring
  rw [hEq]
  apply div_pos _ (by positivity)
  set u : ℝ := x
  set v : ℝ := 1 - 2 * x
  have hu : 0 ≤ u := le_of_lt hx0
  have hv : 0 ≤ v := by linarith
  have huv : 0 < (2 : ℝ) * u + (1 : ℝ) * v := by dsimp [u, v]; linarith
  have hbern : (1 : ℝ) * ((1692 : ℝ) + (12574 : ℝ) * x + (37969 : ℝ) * x ^ 2 + (57132 : ℝ) * x ^ 3 + (35021 : ℝ) * x ^ 4 + (-20635 : ℝ) * x ^ 5 + (-56646 : ℝ) * x ^ 6 + (-45821 : ℝ) * x ^ 7 + (-15063 : ℝ) * x ^ 8 + (2911 : ℝ) * x ^ 9 + (3963 : ℝ) * x ^ 10 + (-100 : ℝ) * x ^ 11 + (-1850 : ℝ) * x ^ 12 + (-1275 : ℝ) * x ^ 13 + (-400 : ℝ) * x ^ 14 + (-50 : ℝ) * x ^ 15) = (1692 : ℝ) * v ^ 15 + ((63334 : ℝ) * u * v ^ 14 + (1100681 : ℝ) * u ^ 2 * v ^ 13 + (11780142 : ℝ) * u ^ 3 * v ^ 12 + (86821285 : ℝ) * u ^ 4 * v ^ 11 + (466685363 : ℝ) * u ^ 5 * v ^ 10 + (1889675130 : ℝ) * u ^ 6 * v ^ 9 + (5867937475 : ℝ) * u ^ 7 * v ^ 8 + (14085097945 : ℝ) * u ^ 8 * v ^ 7 + (26125724045 : ℝ) * u ^ 9 * v ^ 6 + (37126357347 : ℝ) * u ^ 10 * v ^ 5 + (39676363174 : ℝ) * u ^ 11 * v ^ 4 + (30849892846 : ℝ) * u ^ 12 * v ^ 3 + (16464920937 : ℝ) * u ^ 13 * v ^ 2 + (5389251260 : ℝ) * u ^ 14 * v) + (814733138 : ℝ) * u ^ 15 := by dsimp [u, v]; ring
  have hpos_b : 0 < (1692 : ℝ) * v ^ 15 + ((63334 : ℝ) * u * v ^ 14 + (1100681 : ℝ) * u ^ 2 * v ^ 13 + (11780142 : ℝ) * u ^ 3 * v ^ 12 + (86821285 : ℝ) * u ^ 4 * v ^ 11 + (466685363 : ℝ) * u ^ 5 * v ^ 10 + (1889675130 : ℝ) * u ^ 6 * v ^ 9 + (5867937475 : ℝ) * u ^ 7 * v ^ 8 + (14085097945 : ℝ) * u ^ 8 * v ^ 7 + (26125724045 : ℝ) * u ^ 9 * v ^ 6 + (37126357347 : ℝ) * u ^ 10 * v ^ 5 + (39676363174 : ℝ) * u ^ 11 * v ^ 4 + (30849892846 : ℝ) * u ^ 12 * v ^ 3 + (16464920937 : ℝ) * u ^ 13 * v ^ 2 + (5389251260 : ℝ) * u ^ 14 * v) + (814733138 : ℝ) * u ^ 15 := pos_of_endpoints_pos_lin hu hv (by norm_num) (by norm_num) huv (by norm_num) (by norm_num) (by positivity) 15
  have hp : 0 < (1692 : ℝ) + (12574 : ℝ) * x + (37969 : ℝ) * x ^ 2 + (57132 : ℝ) * x ^ 3 + (35021 : ℝ) * x ^ 4 + (-20635 : ℝ) * x ^ 5 + (-56646 : ℝ) * x ^ 6 + (-45821 : ℝ) * x ^ 7 + (-15063 : ℝ) * x ^ 8 + (2911 : ℝ) * x ^ 9 + (3963 : ℝ) * x ^ 10 + (-100 : ℝ) * x ^ 11 + (-1850 : ℝ) * x ^ 12 + (-1275 : ℝ) * x ^ 13 + (-400 : ℝ) * x ^ 14 + (-50 : ℝ) * x ^ 15 := by linarith
  positivity

private lemma poly1A_k4 {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    0 < ((4 : ℝ) / 2) * (9 / 10) * (rOfX x / (1 + rOfX x)) ^ 2 - (5 / 6) * ruhpEb0 x - rhsTay x := by
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have h2 : (2 + x : ℝ) ≠ 0 := by linarith
  have h3 : (x ^ 2 + x + 1 : ℝ) ≠ 0 := by nlinarith
  have hEq : ((4 : ℝ) / 2) * (9 / 10) * (rOfX x / (1 + rOfX x)) ^ 2 - (5 / 6) * ruhpEb0 x - rhsTay x = (x ^ 4 * ((1272 : ℝ) + (9340 : ℝ) * x + (27442 : ℝ) * x ^ 2 + (38508 : ℝ) * x ^ 3 + (16514 : ℝ) * x ^ 4 + (-28618 : ℝ) * x ^ 5 + (-53610 : ℝ) * x ^ 6 + (-40613 : ℝ) * x ^ 7 + (-14162 : ℝ) * x ^ 8 + (654 : ℝ) * x ^ 9 + (2280 : ℝ) * x ^ 10 + (-60 : ℝ) * x ^ 11 + (-1110 : ℝ) * x ^ 12 + (-765 : ℝ) * x ^ 13 + (-240 : ℝ) * x ^ 14 + (-30 : ℝ) * x ^ 15)) / ((180 : ℝ) * (1 + x) ^ 6 * (2 + x) ^ 3 * (x ^ 2 + x + 1) ^ 2) := by
    unfold ruhpEb0 rhsTay rOfX
    field_simp [hx0.ne', h1, h2, h3]
    ring
  rw [hEq]
  apply div_pos _ (by positivity)
  set u : ℝ := x
  set v : ℝ := 1 - 2 * x
  have hu : 0 ≤ u := le_of_lt hx0
  have hv : 0 ≤ v := by linarith
  have huv : 0 < (2 : ℝ) * u + (1 : ℝ) * v := by dsimp [u, v]; linarith
  have hbern : (1 : ℝ) * ((1272 : ℝ) + (9340 : ℝ) * x + (27442 : ℝ) * x ^ 2 + (38508 : ℝ) * x ^ 3 + (16514 : ℝ) * x ^ 4 + (-28618 : ℝ) * x ^ 5 + (-53610 : ℝ) * x ^ 6 + (-40613 : ℝ) * x ^ 7 + (-14162 : ℝ) * x ^ 8 + (654 : ℝ) * x ^ 9 + (2280 : ℝ) * x ^ 10 + (-60 : ℝ) * x ^ 11 + (-1110 : ℝ) * x ^ 12 + (-765 : ℝ) * x ^ 13 + (-240 : ℝ) * x ^ 14 + (-30 : ℝ) * x ^ 15) = (1272 : ℝ) * v ^ 15 + ((47500 : ℝ) * u * v ^ 14 + (823202 : ℝ) * u ^ 2 * v ^ 13 + (8781840 : ℝ) * u ^ 3 * v ^ 12 + (64481170 : ℝ) * u ^ 4 * v ^ 11 + (345111650 : ℝ) * u ^ 5 * v ^ 10 + (1390522470 : ℝ) * u ^ 6 * v ^ 9 + (4293590575 : ℝ) * u ^ 7 * v ^ 8 + (10239540350 : ℝ) * u ^ 8 * v ^ 7 + (18851873250 : ℝ) * u ^ 9 * v ^ 6 + (26560431912 : ℝ) * u ^ 10 * v ^ 5 + (28102706700 : ℝ) * u ^ 11 * v ^ 4 + (21596881002 : ℝ) * u ^ 12 * v ^ 3 + (11368052415 : ℝ) * u ^ 13 * v ^ 2 + (3659726100 : ℝ) * u ^ 14 * v) + (542200350 : ℝ) * u ^ 15 := by dsimp [u, v]; ring
  have hpos_b : 0 < (1272 : ℝ) * v ^ 15 + ((47500 : ℝ) * u * v ^ 14 + (823202 : ℝ) * u ^ 2 * v ^ 13 + (8781840 : ℝ) * u ^ 3 * v ^ 12 + (64481170 : ℝ) * u ^ 4 * v ^ 11 + (345111650 : ℝ) * u ^ 5 * v ^ 10 + (1390522470 : ℝ) * u ^ 6 * v ^ 9 + (4293590575 : ℝ) * u ^ 7 * v ^ 8 + (10239540350 : ℝ) * u ^ 8 * v ^ 7 + (18851873250 : ℝ) * u ^ 9 * v ^ 6 + (26560431912 : ℝ) * u ^ 10 * v ^ 5 + (28102706700 : ℝ) * u ^ 11 * v ^ 4 + (21596881002 : ℝ) * u ^ 12 * v ^ 3 + (11368052415 : ℝ) * u ^ 13 * v ^ 2 + (3659726100 : ℝ) * u ^ 14 * v) + (542200350 : ℝ) * u ^ 15 := pos_of_endpoints_pos_lin hu hv (by norm_num) (by norm_num) huv (by norm_num) (by norm_num) (by positivity) 15
  have hp : 0 < (1272 : ℝ) + (9340 : ℝ) * x + (27442 : ℝ) * x ^ 2 + (38508 : ℝ) * x ^ 3 + (16514 : ℝ) * x ^ 4 + (-28618 : ℝ) * x ^ 5 + (-53610 : ℝ) * x ^ 6 + (-40613 : ℝ) * x ^ 7 + (-14162 : ℝ) * x ^ 8 + (654 : ℝ) * x ^ 9 + (2280 : ℝ) * x ^ 10 + (-60 : ℝ) * x ^ 11 + (-1110 : ℝ) * x ^ 12 + (-765 : ℝ) * x ^ 13 + (-240 : ℝ) * x ^ 14 + (-30 : ℝ) * x ^ 15 := by linarith
  positivity

private lemma poly1A_k5 {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    0 < ((5 : ℝ) / 2) * (9 / 10) * (rOfX x / (1 + rOfX x)) ^ 2 - (6 / 5) * ruhpEb0 x - rhsTay x := by
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have h2 : (2 + x : ℝ) ≠ 0 := by linarith
  have h3 : (x ^ 2 + x + 1 : ℝ) ≠ 0 := by nlinarith
  have hEq : ((5 : ℝ) / 2) * (9 / 10) * (rOfX x / (1 + rOfX x)) ^ 2 - (6 / 5) * ruhpEb0 x - rhsTay x = (x ^ 4 * ((552 : ℝ) + (4044 : ℝ) * x + (11934 : ℝ) * x ^ 2 + (17097 : ℝ) * x ^ 3 + (8496 : ℝ) * x ^ 4 + (-10005 : ℝ) * x ^ 5 + (-20616 : ℝ) * x ^ 6 + (-15936 : ℝ) * x ^ 7 + (-5768 : ℝ) * x ^ 8 + (-19 : ℝ) * x ^ 9 + (738 : ℝ) * x ^ 10 + (-20 : ℝ) * x ^ 11 + (-370 : ℝ) * x ^ 12 + (-255 : ℝ) * x ^ 13 + (-80 : ℝ) * x ^ 14 + (-10 : ℝ) * x ^ 15)) / ((60 : ℝ) * (1 + x) ^ 6 * (2 + x) ^ 3 * (x ^ 2 + x + 1) ^ 2) := by
    unfold ruhpEb0 rhsTay rOfX
    field_simp [hx0.ne', h1, h2, h3]
    ring
  rw [hEq]
  apply div_pos _ (by positivity)
  set u : ℝ := x
  set v : ℝ := 1 - 2 * x
  have hu : 0 ≤ u := le_of_lt hx0
  have hv : 0 ≤ v := by linarith
  have huv : 0 < (2 : ℝ) * u + (1 : ℝ) * v := by dsimp [u, v]; linarith
  have hbern : (1 : ℝ) * ((552 : ℝ) + (4044 : ℝ) * x + (11934 : ℝ) * x ^ 2 + (17097 : ℝ) * x ^ 3 + (8496 : ℝ) * x ^ 4 + (-10005 : ℝ) * x ^ 5 + (-20616 : ℝ) * x ^ 6 + (-15936 : ℝ) * x ^ 7 + (-5768 : ℝ) * x ^ 8 + (-19 : ℝ) * x ^ 9 + (738 : ℝ) * x ^ 10 + (-20 : ℝ) * x ^ 11 + (-370 : ℝ) * x ^ 12 + (-255 : ℝ) * x ^ 13 + (-80 : ℝ) * x ^ 14 + (-10 : ℝ) * x ^ 15) = (552 : ℝ) * v ^ 15 + ((20604 : ℝ) * u * v ^ 14 + (357006 : ℝ) * u ^ 2 * v ^ 13 + (3808677 : ℝ) * u ^ 3 * v ^ 12 + (27974040 : ℝ) * u ^ 4 * v ^ 11 + (149809203 : ℝ) * u ^ 5 * v ^ 10 + (604155540 : ℝ) * u ^ 6 * v ^ 9 + (1867820700 : ℝ) * u ^ 7 * v ^ 8 + (4461826360 : ℝ) * u ^ 8 * v ^ 7 + (8232026845 : ℝ) * u ^ 9 * v ^ 6 + (11629125342 : ℝ) * u ^ 10 * v ^ 5 + (12345477644 : ℝ) * u ^ 11 * v ^ 4 + (9526886366 : ℝ) * u ^ 12 * v ^ 3 + (5040630597 : ℝ) * u ^ 13 * v ^ 2 + (1633216060 : ℝ) * u ^ 14 * v) + (243936778 : ℝ) * u ^ 15 := by dsimp [u, v]; ring
  have hpos_b : 0 < (552 : ℝ) * v ^ 15 + ((20604 : ℝ) * u * v ^ 14 + (357006 : ℝ) * u ^ 2 * v ^ 13 + (3808677 : ℝ) * u ^ 3 * v ^ 12 + (27974040 : ℝ) * u ^ 4 * v ^ 11 + (149809203 : ℝ) * u ^ 5 * v ^ 10 + (604155540 : ℝ) * u ^ 6 * v ^ 9 + (1867820700 : ℝ) * u ^ 7 * v ^ 8 + (4461826360 : ℝ) * u ^ 8 * v ^ 7 + (8232026845 : ℝ) * u ^ 9 * v ^ 6 + (11629125342 : ℝ) * u ^ 10 * v ^ 5 + (12345477644 : ℝ) * u ^ 11 * v ^ 4 + (9526886366 : ℝ) * u ^ 12 * v ^ 3 + (5040630597 : ℝ) * u ^ 13 * v ^ 2 + (1633216060 : ℝ) * u ^ 14 * v) + (243936778 : ℝ) * u ^ 15 := pos_of_endpoints_pos_lin hu hv (by norm_num) (by norm_num) huv (by norm_num) (by norm_num) (by positivity) 15
  have hp : 0 < (552 : ℝ) + (4044 : ℝ) * x + (11934 : ℝ) * x ^ 2 + (17097 : ℝ) * x ^ 3 + (8496 : ℝ) * x ^ 4 + (-10005 : ℝ) * x ^ 5 + (-20616 : ℝ) * x ^ 6 + (-15936 : ℝ) * x ^ 7 + (-5768 : ℝ) * x ^ 8 + (-19 : ℝ) * x ^ 9 + (738 : ℝ) * x ^ 10 + (-20 : ℝ) * x ^ 11 + (-370 : ℝ) * x ^ 12 + (-255 : ℝ) * x ^ 13 + (-80 : ℝ) * x ^ 14 + (-10 : ℝ) * x ^ 15 := by linarith
  positivity

private lemma poly1A_k6 {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    0 < ((6 : ℝ) / 2) * (9 / 10) * (rOfX x / (1 + rOfX x)) ^ 2 - (21 / 10) * ruhpEb0 x - rhsTay x := by
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have h2 : (2 + x : ℝ) ≠ 0 := by linarith
  have h3 : (x ^ 2 + x + 1 : ℝ) ≠ 0 := by nlinarith
  have hEq : ((6 : ℝ) / 2) * (9 / 10) * (rOfX x / (1 + rOfX x)) ^ 2 - (21 / 10) * ruhpEb0 x - rhsTay x = (x ^ 4 * ((552 : ℝ) + (3972 : ℝ) * x + (10998 : ℝ) * x ^ 2 + (12750 : ℝ) * x ^ 3 + (-2070 : ℝ) * x ^ 4 + (-25404 : ℝ) * x ^ 5 + (-34818 : ℝ) * x ^ 6 + (-24297 : ℝ) * x ^ 7 + (-8810 : ℝ) * x ^ 8 + (-640 : ℝ) * x ^ 9 + (684 : ℝ) * x ^ 10 + (-20 : ℝ) * x ^ 11 + (-370 : ℝ) * x ^ 12 + (-255 : ℝ) * x ^ 13 + (-80 : ℝ) * x ^ 14 + (-10 : ℝ) * x ^ 15)) / ((60 : ℝ) * (1 + x) ^ 6 * (2 + x) ^ 3 * (x ^ 2 + x + 1) ^ 2) := by
    unfold ruhpEb0 rhsTay rOfX
    field_simp [hx0.ne', h1, h2, h3]
    ring
  rw [hEq]
  apply div_pos _ (by positivity)
  set u : ℝ := x
  set v : ℝ := 1 - 2 * x
  have hu : 0 ≤ u := le_of_lt hx0
  have hv : 0 ≤ v := by linarith
  have huv : 0 < (2 : ℝ) * u + (1 : ℝ) * v := by dsimp [u, v]; linarith
  have hbern : (1 : ℝ) * ((552 : ℝ) + (3972 : ℝ) * x + (10998 : ℝ) * x ^ 2 + (12750 : ℝ) * x ^ 3 + (-2070 : ℝ) * x ^ 4 + (-25404 : ℝ) * x ^ 5 + (-34818 : ℝ) * x ^ 6 + (-24297 : ℝ) * x ^ 7 + (-8810 : ℝ) * x ^ 8 + (-640 : ℝ) * x ^ 9 + (684 : ℝ) * x ^ 10 + (-20 : ℝ) * x ^ 11 + (-370 : ℝ) * x ^ 12 + (-255 : ℝ) * x ^ 13 + (-80 : ℝ) * x ^ 14 + (-10 : ℝ) * x ^ 15) = (552 : ℝ) * v ^ 15 + ((20532 : ℝ) * u * v ^ 14 + (354054 : ℝ) * u ^ 2 * v ^ 13 + (3753786 : ℝ) * u ^ 3 * v ^ 12 + (27357450 : ℝ) * u ^ 4 * v ^ 11 + (145119024 : ℝ) * u ^ 5 * v ^ 10 + (578537670 : ℝ) * u ^ 6 * v ^ 9 + (1764023475 : ℝ) * u ^ 7 * v ^ 8 + (4144477990 : ℝ) * u ^ 8 * v ^ 7 + (7495549060 : ℝ) * u ^ 9 * v ^ 6 + (10337023332 : ℝ) * u ^ 10 * v ^ 5 + (10657386452 : ℝ) * u ^ 11 * v ^ 4 + (7933471214 : ℝ) * u ^ 12 * v ^ 3 + (4012927221 : ℝ) * u ^ 13 * v ^ 2 + (1227658780 : ℝ) * u ^ 14 * v) + (170033674 : ℝ) * u ^ 15 := by dsimp [u, v]; ring
  have hpos_b : 0 < (552 : ℝ) * v ^ 15 + ((20532 : ℝ) * u * v ^ 14 + (354054 : ℝ) * u ^ 2 * v ^ 13 + (3753786 : ℝ) * u ^ 3 * v ^ 12 + (27357450 : ℝ) * u ^ 4 * v ^ 11 + (145119024 : ℝ) * u ^ 5 * v ^ 10 + (578537670 : ℝ) * u ^ 6 * v ^ 9 + (1764023475 : ℝ) * u ^ 7 * v ^ 8 + (4144477990 : ℝ) * u ^ 8 * v ^ 7 + (7495549060 : ℝ) * u ^ 9 * v ^ 6 + (10337023332 : ℝ) * u ^ 10 * v ^ 5 + (10657386452 : ℝ) * u ^ 11 * v ^ 4 + (7933471214 : ℝ) * u ^ 12 * v ^ 3 + (4012927221 : ℝ) * u ^ 13 * v ^ 2 + (1227658780 : ℝ) * u ^ 14 * v) + (170033674 : ℝ) * u ^ 15 := pos_of_endpoints_pos_lin hu hv (by norm_num) (by norm_num) huv (by norm_num) (by norm_num) (by positivity) 15
  have hp : 0 < (552 : ℝ) + (3972 : ℝ) * x + (10998 : ℝ) * x ^ 2 + (12750 : ℝ) * x ^ 3 + (-2070 : ℝ) * x ^ 4 + (-25404 : ℝ) * x ^ 5 + (-34818 : ℝ) * x ^ 6 + (-24297 : ℝ) * x ^ 7 + (-8810 : ℝ) * x ^ 8 + (-640 : ℝ) * x ^ 9 + (684 : ℝ) * x ^ 10 + (-20 : ℝ) * x ^ 11 + (-370 : ℝ) * x ^ 12 + (-255 : ℝ) * x ^ 13 + (-80 : ℝ) * x ^ 14 + (-10 : ℝ) * x ^ 15 := by linarith
  positivity

private lemma poly1B_k3 {x : ℝ} (hxa : (1 / 2 : ℝ) ≤ x) (hxb : x ≤ 1) :
    0 < ((3 : ℝ) / 2) * (9 / 10) * (rOfX x / (1 + rOfX x)) ^ 2 - (29 / 100) * ruhpTay x - rhsTay x := by
  have hx0 : 0 < x := by linarith
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have h2 : (2 + x : ℝ) ≠ 0 := by linarith
  have h3 : (x ^ 2 + x + 1 : ℝ) ≠ 0 := by nlinarith
  have hEq : ((3 : ℝ) / 2) * (9 / 10) * (rOfX x / (1 + rOfX x)) ^ 2 - (29 / 100) * ruhpTay x - rhsTay x = (x ^ 2 * ((-232 : ℝ) + (-116 : ℝ) * x + (3790 : ℝ) * x ^ 2 + (24017 : ℝ) * x ^ 3 + (73009 : ℝ) * x ^ 4 + (118295 : ℝ) * x ^ 5 + (92633 : ℝ) * x ^ 6 + (-1859 : ℝ) * x ^ 7 + (-74229 : ℝ) * x ^ 8 + (-67630 : ℝ) * x ^ 9 + (-21078 : ℝ) * x ^ 10 + (7736 : ℝ) * x ^ 11 + (8100 : ℝ) * x ^ 12 + (-200 : ℝ) * x ^ 13 + (-3700 : ℝ) * x ^ 14 + (-2550 : ℝ) * x ^ 15 + (-800 : ℝ) * x ^ 16 + (-100 : ℝ) * x ^ 17)) / ((600 : ℝ) * (1 + x) ^ 6 * (2 + x) ^ 3 * (x ^ 2 + x + 1) ^ 2) := by
    unfold ruhpTay rhsTay rOfX
    field_simp [hx0.ne', h1, h2, h3]
    ring
  rw [hEq]
  apply div_pos _ (by positivity)
  set u : ℝ := 2 * x - 1
  set v : ℝ := 1 - x
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have huv : 0 < (1 : ℝ) * u + (2 : ℝ) * v := by dsimp [u, v]; linarith
  have hbern : (1 : ℝ) * ((-232 : ℝ) + (-116 : ℝ) * x + (3790 : ℝ) * x ^ 2 + (24017 : ℝ) * x ^ 3 + (73009 : ℝ) * x ^ 4 + (118295 : ℝ) * x ^ 5 + (92633 : ℝ) * x ^ 6 + (-1859 : ℝ) * x ^ 7 + (-74229 : ℝ) * x ^ 8 + (-67630 : ℝ) * x ^ 9 + (-21078 : ℝ) * x ^ 10 + (7736 : ℝ) * x ^ 11 + (8100 : ℝ) * x ^ 12 + (-200 : ℝ) * x ^ 13 + (-3700 : ℝ) * x ^ 14 + (-2550 : ℝ) * x ^ 15 + (-800 : ℝ) * x ^ 16 + (-100 : ℝ) * x ^ 17) = (1692802276 : ℝ) * v ^ 17 + ((17829984972 : ℝ) * u * v ^ 16 + (87778494770 : ℝ) * u ^ 2 * v ^ 15 + (268274091554 : ℝ) * u ^ 3 * v ^ 14 + (570067394586 : ℝ) * u ^ 4 * v ^ 13 + (893693146062 : ℝ) * u ^ 5 * v ^ 12 + (1070119697790 : ℝ) * u ^ 6 * v ^ 11 + (999410909972 : ℝ) * u ^ 7 * v ^ 10 + (736732475446 : ℝ) * u ^ 8 * v ^ 9 + (430911998065 : ℝ) * u ^ 9 * v ^ 8 + (199848341793 : ℝ) * u ^ 10 * v ^ 7 + (73014067770 : ℝ) * u ^ 11 * v ^ 6 + (20733604588 : ℝ) * u ^ 12 * v ^ 5 + (4473515962 : ℝ) * u ^ 13 * v ^ 4 + (706770026 : ℝ) * u ^ 14 * v ^ 3 + (76817313 : ℝ) * u ^ 15 * v ^ 2 + (5105249 : ℝ) * u ^ 16 * v) + (155086 : ℝ) * u ^ 17 := by dsimp [u, v]; ring
  have hpos_b : 0 < (1692802276 : ℝ) * v ^ 17 + ((17829984972 : ℝ) * u * v ^ 16 + (87778494770 : ℝ) * u ^ 2 * v ^ 15 + (268274091554 : ℝ) * u ^ 3 * v ^ 14 + (570067394586 : ℝ) * u ^ 4 * v ^ 13 + (893693146062 : ℝ) * u ^ 5 * v ^ 12 + (1070119697790 : ℝ) * u ^ 6 * v ^ 11 + (999410909972 : ℝ) * u ^ 7 * v ^ 10 + (736732475446 : ℝ) * u ^ 8 * v ^ 9 + (430911998065 : ℝ) * u ^ 9 * v ^ 8 + (199848341793 : ℝ) * u ^ 10 * v ^ 7 + (73014067770 : ℝ) * u ^ 11 * v ^ 6 + (20733604588 : ℝ) * u ^ 12 * v ^ 5 + (4473515962 : ℝ) * u ^ 13 * v ^ 4 + (706770026 : ℝ) * u ^ 14 * v ^ 3 + (76817313 : ℝ) * u ^ 15 * v ^ 2 + (5105249 : ℝ) * u ^ 16 * v) + (155086 : ℝ) * u ^ 17 := pos_of_endpoints_pos_lin hu hv (by norm_num) (by norm_num) huv (by norm_num) (by norm_num) (by positivity) 17
  have hp : 0 < (-232 : ℝ) + (-116 : ℝ) * x + (3790 : ℝ) * x ^ 2 + (24017 : ℝ) * x ^ 3 + (73009 : ℝ) * x ^ 4 + (118295 : ℝ) * x ^ 5 + (92633 : ℝ) * x ^ 6 + (-1859 : ℝ) * x ^ 7 + (-74229 : ℝ) * x ^ 8 + (-67630 : ℝ) * x ^ 9 + (-21078 : ℝ) * x ^ 10 + (7736 : ℝ) * x ^ 11 + (8100 : ℝ) * x ^ 12 + (-200 : ℝ) * x ^ 13 + (-3700 : ℝ) * x ^ 14 + (-2550 : ℝ) * x ^ 15 + (-800 : ℝ) * x ^ 16 + (-100 : ℝ) * x ^ 17 := by linarith
  positivity

private lemma poly1B_k4 {x : ℝ} (hxa : (1 / 2 : ℝ) ≤ x) (hxb : x ≤ 1) :
    0 < ((4 : ℝ) / 2) * (9 / 10) * (rOfX x / (1 + rOfX x)) ^ 2 - (5 / 6) * ruhpTay x - rhsTay x := by
  have hx0 : 0 < x := by linarith
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have h2 : (2 + x : ℝ) ≠ 0 := by linarith
  have h3 : (x ^ 2 + x + 1 : ℝ) ≠ 0 := by nlinarith
  have hEq : ((4 : ℝ) / 2) * (9 / 10) * (rOfX x / (1 + rOfX x)) ^ 2 - (5 / 6) * ruhpTay x - rhsTay x = (x ^ 2 * ((-200 : ℝ) + (-100 : ℝ) * x + (1622 : ℝ) * x ^ 2 + (8365 : ℝ) * x ^ 3 + (24917 : ℝ) * x ^ 4 + (41983 : ℝ) * x ^ 5 + (35989 : ℝ) * x ^ 6 + (5357 : ℝ) * x ^ 7 + (-19935 : ℝ) * x ^ 8 + (-19913 : ℝ) * x ^ 9 + (-6362 : ℝ) * x ^ 10 + (2304 : ℝ) * x ^ 11 + (2430 : ℝ) * x ^ 12 + (-60 : ℝ) * x ^ 13 + (-1110 : ℝ) * x ^ 14 + (-765 : ℝ) * x ^ 15 + (-240 : ℝ) * x ^ 16 + (-30 : ℝ) * x ^ 17)) / ((180 : ℝ) * (1 + x) ^ 6 * (2 + x) ^ 3 * (x ^ 2 + x + 1) ^ 2) := by
    unfold ruhpTay rhsTay rOfX
    field_simp [hx0.ne', h1, h2, h3]
    ring
  rw [hEq]
  apply div_pos _ (by positivity)
  set u : ℝ := 2 * x - 1
  set v : ℝ := 1 - x
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have huv : 0 < (1 : ℝ) * u + (2 : ℝ) * v := by dsimp [u, v]; linarith
  have hbern : (1 : ℝ) * ((-200 : ℝ) + (-100 : ℝ) * x + (1622 : ℝ) * x ^ 2 + (8365 : ℝ) * x ^ 3 + (24917 : ℝ) * x ^ 4 + (41983 : ℝ) * x ^ 5 + (35989 : ℝ) * x ^ 6 + (5357 : ℝ) * x ^ 7 + (-19935 : ℝ) * x ^ 8 + (-19913 : ℝ) * x ^ 9 + (-6362 : ℝ) * x ^ 10 + (2304 : ℝ) * x ^ 11 + (2430 : ℝ) * x ^ 12 + (-60 : ℝ) * x ^ 13 + (-1110 : ℝ) * x ^ 14 + (-765 : ℝ) * x ^ 15 + (-240 : ℝ) * x ^ 16 + (-30 : ℝ) * x ^ 17) = (596800350 : ℝ) * v ^ 17 + ((6340059850 : ℝ) * u * v ^ 16 + (31463130415 : ℝ) * u ^ 2 * v ^ 15 + (96909462823 : ℝ) * u ^ 3 * v ^ 14 + (207545839347 : ℝ) * u ^ 4 * v ^ 13 + (328029225981 : ℝ) * u ^ 5 * v ^ 12 + (396214998303 : ℝ) * u ^ 6 * v ^ 11 + (373557876901 : ℝ) * u ^ 7 * v ^ 10 + (278285122256 : ℝ) * u ^ 8 * v ^ 9 + (164707045059 : ℝ) * u ^ 9 * v ^ 8 + (77427682372 : ℝ) * u ^ 10 * v ^ 7 + (28733876001 : ℝ) * u ^ 11 * v ^ 6 + (8310463637 : ℝ) * u ^ 12 * v ^ 5 + (1832634881 : ℝ) * u ^ 13 * v ^ 4 + (297292429 : ℝ) * u ^ 14 * v ^ 3 + (33386832 : ℝ) * u ^ 15 * v ^ 2 + (2313271 : ℝ) * u ^ 16 * v) + (74252 : ℝ) * u ^ 17 := by dsimp [u, v]; ring
  have hpos_b : 0 < (596800350 : ℝ) * v ^ 17 + ((6340059850 : ℝ) * u * v ^ 16 + (31463130415 : ℝ) * u ^ 2 * v ^ 15 + (96909462823 : ℝ) * u ^ 3 * v ^ 14 + (207545839347 : ℝ) * u ^ 4 * v ^ 13 + (328029225981 : ℝ) * u ^ 5 * v ^ 12 + (396214998303 : ℝ) * u ^ 6 * v ^ 11 + (373557876901 : ℝ) * u ^ 7 * v ^ 10 + (278285122256 : ℝ) * u ^ 8 * v ^ 9 + (164707045059 : ℝ) * u ^ 9 * v ^ 8 + (77427682372 : ℝ) * u ^ 10 * v ^ 7 + (28733876001 : ℝ) * u ^ 11 * v ^ 6 + (8310463637 : ℝ) * u ^ 12 * v ^ 5 + (1832634881 : ℝ) * u ^ 13 * v ^ 4 + (297292429 : ℝ) * u ^ 14 * v ^ 3 + (33386832 : ℝ) * u ^ 15 * v ^ 2 + (2313271 : ℝ) * u ^ 16 * v) + (74252 : ℝ) * u ^ 17 := pos_of_endpoints_pos_lin hu hv (by norm_num) (by norm_num) huv (by norm_num) (by norm_num) (by positivity) 17
  have hp : 0 < (-200 : ℝ) + (-100 : ℝ) * x + (1622 : ℝ) * x ^ 2 + (8365 : ℝ) * x ^ 3 + (24917 : ℝ) * x ^ 4 + (41983 : ℝ) * x ^ 5 + (35989 : ℝ) * x ^ 6 + (5357 : ℝ) * x ^ 7 + (-19935 : ℝ) * x ^ 8 + (-19913 : ℝ) * x ^ 9 + (-6362 : ℝ) * x ^ 10 + (2304 : ℝ) * x ^ 11 + (2430 : ℝ) * x ^ 12 + (-60 : ℝ) * x ^ 13 + (-1110 : ℝ) * x ^ 14 + (-765 : ℝ) * x ^ 15 + (-240 : ℝ) * x ^ 16 + (-30 : ℝ) * x ^ 17 := by linarith
  positivity

private lemma poly1B_k5 {x : ℝ} (hxa : (1 / 2 : ℝ) ≤ x) (hxb : x ≤ 1) :
    0 < ((5 : ℝ) / 2) * (9 / 10) * (rOfX x / (1 + rOfX x)) ^ 2 - (6 / 5) * ruhpTay x - rhsTay x := by
  have hx0 : 0 < x := by linarith
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have h2 : (2 + x : ℝ) ≠ 0 := by linarith
  have h3 : (x ^ 2 + x + 1 : ℝ) ≠ 0 := by nlinarith
  have hEq : ((5 : ℝ) / 2) * (9 / 10) * (rOfX x / (1 + rOfX x)) ^ 2 - (6 / 5) * ruhpTay x - rhsTay x = (x ^ 2 * ((-96 : ℝ) + (-48 : ℝ) * x + (720 : ℝ) * x ^ 2 + (3576 : ℝ) * x ^ 3 + (10722 : ℝ) * x ^ 4 + (18765 : ℝ) * x ^ 5 + (17844 : ℝ) * x ^ 6 + (6303 : ℝ) * x ^ 7 + (-4452 : ℝ) * x ^ 8 + (-6000 : ℝ) * x ^ 9 + (-2024 : ℝ) * x ^ 10 + (773 : ℝ) * x ^ 11 + (810 : ℝ) * x ^ 12 + (-20 : ℝ) * x ^ 13 + (-370 : ℝ) * x ^ 14 + (-255 : ℝ) * x ^ 15 + (-80 : ℝ) * x ^ 16 + (-10 : ℝ) * x ^ 17)) / ((60 : ℝ) * (1 + x) ^ 6 * (2 + x) ^ 3 * (x ^ 2 + x + 1) ^ 2) := by
    unfold ruhpTay rhsTay rOfX
    field_simp [hx0.ne', h1, h2, h3]
    ring
  rw [hEq]
  apply div_pos _ (by positivity)
  set u : ℝ := 2 * x - 1
  set v : ℝ := 1 - x
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have huv : 0 < (1 : ℝ) * u + (2 : ℝ) * v := by dsimp [u, v]; linarith
  have hbern : (1 : ℝ) * ((-96 : ℝ) + (-48 : ℝ) * x + (720 : ℝ) * x ^ 2 + (3576 : ℝ) * x ^ 3 + (10722 : ℝ) * x ^ 4 + (18765 : ℝ) * x ^ 5 + (17844 : ℝ) * x ^ 6 + (6303 : ℝ) * x ^ 7 + (-4452 : ℝ) * x ^ 8 + (-6000 : ℝ) * x ^ 9 + (-2024 : ℝ) * x ^ 10 + (773 : ℝ) * x ^ 11 + (810 : ℝ) * x ^ 12 + (-20 : ℝ) * x ^ 13 + (-370 : ℝ) * x ^ 14 + (-255 : ℝ) * x ^ 15 + (-80 : ℝ) * x ^ 16 + (-10 : ℝ) * x ^ 17) = (270144778 : ℝ) * v ^ 17 + ((2889251566 : ℝ) * u * v ^ 16 + (14442070485 : ℝ) * u ^ 2 * v ^ 15 + (44832751197 : ℝ) * u ^ 3 * v ^ 14 + (96842417373 : ℝ) * u ^ 4 * v ^ 13 + (154512713511 : ℝ) * u ^ 5 * v ^ 12 + (188591671590 : ℝ) * u ^ 6 * v ^ 11 + (179886787476 : ℝ) * u ^ 7 * v ^ 10 + (135760061508 : ℝ) * u ^ 8 * v ^ 9 + (81530799040 : ℝ) * u ^ 9 * v ^ 8 + (38961518224 : ℝ) * u ^ 10 * v ^ 7 + (14730214290 : ℝ) * u ^ 11 * v ^ 6 + (4351506969 : ℝ) * u ^ 12 * v ^ 5 + (983206851 : ℝ) * u ^ 13 * v ^ 4 + (164046603 : ℝ) * u ^ 14 * v ^ 3 + (19039239 : ℝ) * u ^ 15 * v ^ 2 + (1371702 : ℝ) * u ^ 16 * v) + (46158 : ℝ) * u ^ 17 := by dsimp [u, v]; ring
  have hpos_b : 0 < (270144778 : ℝ) * v ^ 17 + ((2889251566 : ℝ) * u * v ^ 16 + (14442070485 : ℝ) * u ^ 2 * v ^ 15 + (44832751197 : ℝ) * u ^ 3 * v ^ 14 + (96842417373 : ℝ) * u ^ 4 * v ^ 13 + (154512713511 : ℝ) * u ^ 5 * v ^ 12 + (188591671590 : ℝ) * u ^ 6 * v ^ 11 + (179886787476 : ℝ) * u ^ 7 * v ^ 10 + (135760061508 : ℝ) * u ^ 8 * v ^ 9 + (81530799040 : ℝ) * u ^ 9 * v ^ 8 + (38961518224 : ℝ) * u ^ 10 * v ^ 7 + (14730214290 : ℝ) * u ^ 11 * v ^ 6 + (4351506969 : ℝ) * u ^ 12 * v ^ 5 + (983206851 : ℝ) * u ^ 13 * v ^ 4 + (164046603 : ℝ) * u ^ 14 * v ^ 3 + (19039239 : ℝ) * u ^ 15 * v ^ 2 + (1371702 : ℝ) * u ^ 16 * v) + (46158 : ℝ) * u ^ 17 := pos_of_endpoints_pos_lin hu hv (by norm_num) (by norm_num) huv (by norm_num) (by norm_num) (by positivity) 17
  have hp : 0 < (-96 : ℝ) + (-48 : ℝ) * x + (720 : ℝ) * x ^ 2 + (3576 : ℝ) * x ^ 3 + (10722 : ℝ) * x ^ 4 + (18765 : ℝ) * x ^ 5 + (17844 : ℝ) * x ^ 6 + (6303 : ℝ) * x ^ 7 + (-4452 : ℝ) * x ^ 8 + (-6000 : ℝ) * x ^ 9 + (-2024 : ℝ) * x ^ 10 + (773 : ℝ) * x ^ 11 + (810 : ℝ) * x ^ 12 + (-20 : ℝ) * x ^ 13 + (-370 : ℝ) * x ^ 14 + (-255 : ℝ) * x ^ 15 + (-80 : ℝ) * x ^ 16 + (-10 : ℝ) * x ^ 17 := by linarith
  positivity

private lemma poly1B_k6 {x : ℝ} (hxa : (1 / 2 : ℝ) ≤ x) (hxb : x ≤ 1) :
    0 < ((6 : ℝ) / 2) * (9 / 10) * (rOfX x / (1 + rOfX x)) ^ 2 - (21 / 10) * ruhpTay x - rhsTay x := by
  have hx0 : 0 < x := by linarith
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have h2 : (2 + x : ℝ) ≠ 0 := by linarith
  have h3 : (x ^ 2 + x + 1 : ℝ) ≠ 0 := by nlinarith
  have hEq : ((6 : ℝ) / 2) * (9 / 10) * (rOfX x / (1 + rOfX x)) ^ 2 - (21 / 10) * ruhpTay x - rhsTay x = (x ^ 2 * ((-168 : ℝ) + (-84 : ℝ) * x + (846 : ℝ) * x ^ 2 + (3153 : ℝ) * x ^ 3 + (8877 : ℝ) * x ^ 4 + (15669 : ℝ) * x ^ 5 + (14289 : ℝ) * x ^ 6 + (3135 : ℝ) * x ^ 7 + (-6531 : ℝ) * x ^ 8 + (-6909 : ℝ) * x ^ 9 + (-2258 : ℝ) * x ^ 10 + (746 : ℝ) * x ^ 11 + (810 : ℝ) * x ^ 12 + (-20 : ℝ) * x ^ 13 + (-370 : ℝ) * x ^ 14 + (-255 : ℝ) * x ^ 15 + (-80 : ℝ) * x ^ 16 + (-10 : ℝ) * x ^ 17)) / ((60 : ℝ) * (1 + x) ^ 6 * (2 + x) ^ 3 * (x ^ 2 + x + 1) ^ 2) := by
    unfold ruhpTay rhsTay rOfX
    field_simp [hx0.ne', h1, h2, h3]
    ring
  rw [hEq]
  apply div_pos _ (by positivity)
  set u : ℝ := 2 * x - 1
  set v : ℝ := 1 - x
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have huv : 0 < (1 : ℝ) * u + (2 : ℝ) * v := by dsimp [u, v]; linarith
  have hbern : (1 : ℝ) * ((-168 : ℝ) + (-84 : ℝ) * x + (846 : ℝ) * x ^ 2 + (3153 : ℝ) * x ^ 3 + (8877 : ℝ) * x ^ 4 + (15669 : ℝ) * x ^ 5 + (14289 : ℝ) * x ^ 6 + (3135 : ℝ) * x ^ 7 + (-6531 : ℝ) * x ^ 8 + (-6909 : ℝ) * x ^ 9 + (-2258 : ℝ) * x ^ 10 + (746 : ℝ) * x ^ 11 + (810 : ℝ) * x ^ 12 + (-20 : ℝ) * x ^ 13 + (-370 : ℝ) * x ^ 14 + (-255 : ℝ) * x ^ 15 + (-80 : ℝ) * x ^ 16 + (-10 : ℝ) * x ^ 17) = (215897674 : ℝ) * v ^ 17 + ((2320112878 : ℝ) * u * v ^ 16 + (11620582725 : ℝ) * u ^ 2 * v ^ 15 + (36067701165 : ℝ) * u ^ 3 * v ^ 14 + (77754921705 : ℝ) * u ^ 4 * v ^ 13 + (123619325391 : ℝ) * u ^ 5 * v ^ 12 + (150137158839 : ℝ) * u ^ 6 * v ^ 11 + (142305470961 : ℝ) * u ^ 7 * v ^ 10 + (106577602872 : ℝ) * u ^ 8 * v ^ 9 + (63427771567 : ℝ) * u ^ 9 * v ^ 8 + (29991854308 : ℝ) * u ^ 10 * v ^ 7 + (11201100153 : ℝ) * u ^ 11 * v ^ 6 + (3262494603 : ℝ) * u ^ 12 * v ^ 5 + (725190171 : ℝ) * u ^ 13 * v ^ 4 + (118720551 : ℝ) * u ^ 14 * v ^ 3 + (13476078 : ℝ) * u ^ 15 * v ^ 2 + (945759 : ℝ) * u ^ 16 * v) + (30840 : ℝ) * u ^ 17 := by dsimp [u, v]; ring
  have hpos_b : 0 < (215897674 : ℝ) * v ^ 17 + ((2320112878 : ℝ) * u * v ^ 16 + (11620582725 : ℝ) * u ^ 2 * v ^ 15 + (36067701165 : ℝ) * u ^ 3 * v ^ 14 + (77754921705 : ℝ) * u ^ 4 * v ^ 13 + (123619325391 : ℝ) * u ^ 5 * v ^ 12 + (150137158839 : ℝ) * u ^ 6 * v ^ 11 + (142305470961 : ℝ) * u ^ 7 * v ^ 10 + (106577602872 : ℝ) * u ^ 8 * v ^ 9 + (63427771567 : ℝ) * u ^ 9 * v ^ 8 + (29991854308 : ℝ) * u ^ 10 * v ^ 7 + (11201100153 : ℝ) * u ^ 11 * v ^ 6 + (3262494603 : ℝ) * u ^ 12 * v ^ 5 + (725190171 : ℝ) * u ^ 13 * v ^ 4 + (118720551 : ℝ) * u ^ 14 * v ^ 3 + (13476078 : ℝ) * u ^ 15 * v ^ 2 + (945759 : ℝ) * u ^ 16 * v) + (30840 : ℝ) * u ^ 17 := pos_of_endpoints_pos_lin hu hv (by norm_num) (by norm_num) huv (by norm_num) (by norm_num) (by positivity) 17
  have hp : 0 < (-168 : ℝ) + (-84 : ℝ) * x + (846 : ℝ) * x ^ 2 + (3153 : ℝ) * x ^ 3 + (8877 : ℝ) * x ^ 4 + (15669 : ℝ) * x ^ 5 + (14289 : ℝ) * x ^ 6 + (3135 : ℝ) * x ^ 7 + (-6531 : ℝ) * x ^ 8 + (-6909 : ℝ) * x ^ 9 + (-2258 : ℝ) * x ^ 10 + (746 : ℝ) * x ^ 11 + (810 : ℝ) * x ^ 12 + (-20 : ℝ) * x ^ 13 + (-370 : ℝ) * x ^ 14 + (-255 : ℝ) * x ^ 15 + (-80 : ℝ) * x ^ 16 + (-10 : ℝ) * x ^ 17 := by linarith
  positivity

private lemma poly2A_k3 {x : ℝ} (hxa : (1 : ℝ) ≤ x) (hxb : x ≤ 4 / 3) :
    0 < ((3 : ℝ) / 2) * ((7 / 20) * rOfX x - 51 / 700) - (29 / 100) * ruhpTay x - rhsTanHalf x := by
  have hx0 : 0 < x := by linarith
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have h2 : (2 + x : ℝ) ≠ 0 := by linarith
  have h3 : (x ^ 2 + x + 1 : ℝ) ≠ 0 := by nlinarith
  have hEq : ((3 : ℝ) / 2) * ((7 / 20) * rOfX x - 51 / 700) - (29 / 100) * ruhpTay x - rhsTanHalf x = (((-97688 : ℝ) + (-830348 : ℝ) * x + (-3025494 : ℝ) * x ^ 2 + (-5824405 : ℝ) * x ^ 3 + (-5948447 : ℝ) * x ^ 4 + (-951555 : ℝ) * x ^ 5 + (6752519 : ℝ) * x ^ 6 + (11006250 : ℝ) * x ^ 7 + (8634280 : ℝ) * x ^ 8 + (2858333 : ℝ) * x ^ 9 + (-1221087 : ℝ) * x ^ 10 + (-1943603 : ℝ) * x ^ 11 + (-1019371 : ℝ) * x ^ 12 + (-263900 : ℝ) * x ^ 13 + (-28000 : ℝ) * x ^ 14)) / ((84000 : ℝ) * (1 + x) ^ 5 * (2 + x) ^ 3 * (x ^ 2 + x + 1) ^ 2) := by
    unfold ruhpTay rhsTanHalf rOfX
    field_simp [hx0.ne', h1, h2, h3]
    ring
  rw [hEq]
  apply div_pos _ (by positivity)
  set u : ℝ := x - 1
  set v : ℝ := 4 - 3 * x
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have huv : 0 < (3 : ℝ) * u + (1 : ℝ) * v := by dsimp [u, v]; linarith
  have hbern : (1 : ℝ) * ((-97688 : ℝ) + (-830348 : ℝ) * x + (-3025494 : ℝ) * x ^ 2 + (-5824405 : ℝ) * x ^ 3 + (-5948447 : ℝ) * x ^ 4 + (-951555 : ℝ) * x ^ 5 + (6752519 : ℝ) * x ^ 6 + (11006250 : ℝ) * x ^ 7 + (8634280 : ℝ) * x ^ 8 + (2858333 : ℝ) * x ^ 9 + (-1221087 : ℝ) * x ^ 10 + (-1943603 : ℝ) * x ^ 11 + (-1019371 : ℝ) * x ^ 12 + (-263900 : ℝ) * x ^ 13 + (-28000 : ℝ) * x ^ 14) = (8097484 : ℝ) * v ^ 14 + ((449900660 : ℝ) * u * v ^ 13 + (11273402500 : ℝ) * u ^ 2 * v ^ 12 + (170021900516 : ℝ) * u ^ 3 * v ^ 11 + (1731723655810 : ℝ) * u ^ 4 * v ^ 10 + (12636901315009 : ℝ) * u ^ 5 * v ^ 9 + (68262156515046 : ℝ) * u ^ 6 * v ^ 8 + (277635401251940 : ℝ) * u ^ 7 * v ^ 7 + (854997792313786 : ℝ) * u ^ 8 * v ^ 6 + (1984653968950280 : ℝ) * u ^ 9 * v ^ 5 + (3418117728299470 : ℝ) * u ^ 10 * v ^ 4 + (4233908463125061 : ℝ) * u ^ 11 * v ^ 3 + (3562704967329410 : ℝ) * u ^ 12 * v ^ 2 + (1820593431684860 : ℝ) * u ^ 13 * v) + (425422301231480 : ℝ) * u ^ 14 := by dsimp [u, v]; ring
  have hpos_b : 0 < (8097484 : ℝ) * v ^ 14 + ((449900660 : ℝ) * u * v ^ 13 + (11273402500 : ℝ) * u ^ 2 * v ^ 12 + (170021900516 : ℝ) * u ^ 3 * v ^ 11 + (1731723655810 : ℝ) * u ^ 4 * v ^ 10 + (12636901315009 : ℝ) * u ^ 5 * v ^ 9 + (68262156515046 : ℝ) * u ^ 6 * v ^ 8 + (277635401251940 : ℝ) * u ^ 7 * v ^ 7 + (854997792313786 : ℝ) * u ^ 8 * v ^ 6 + (1984653968950280 : ℝ) * u ^ 9 * v ^ 5 + (3418117728299470 : ℝ) * u ^ 10 * v ^ 4 + (4233908463125061 : ℝ) * u ^ 11 * v ^ 3 + (3562704967329410 : ℝ) * u ^ 12 * v ^ 2 + (1820593431684860 : ℝ) * u ^ 13 * v) + (425422301231480 : ℝ) * u ^ 14 := pos_of_endpoints_pos_lin hu hv (by norm_num) (by norm_num) huv (by norm_num) (by norm_num) (by positivity) 14
  have hp : 0 < (-97688 : ℝ) + (-830348 : ℝ) * x + (-3025494 : ℝ) * x ^ 2 + (-5824405 : ℝ) * x ^ 3 + (-5948447 : ℝ) * x ^ 4 + (-951555 : ℝ) * x ^ 5 + (6752519 : ℝ) * x ^ 6 + (11006250 : ℝ) * x ^ 7 + (8634280 : ℝ) * x ^ 8 + (2858333 : ℝ) * x ^ 9 + (-1221087 : ℝ) * x ^ 10 + (-1943603 : ℝ) * x ^ 11 + (-1019371 : ℝ) * x ^ 12 + (-263900 : ℝ) * x ^ 13 + (-28000 : ℝ) * x ^ 14 := by linarith
  exact hp

private lemma poly2B_k3 {x : ℝ} (hxa : (4 / 3 : ℝ) ≤ x) (hxb : x ≤ 42 / 25) :
    0 < ((3 : ℝ) / 2) * ((7 / 20) * rOfX x - 51 / 700) - (29 / 100) * ruhpTay x - rhsTanOne x := by
  have hx0 : 0 < x := by linarith
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have h2 : (2 + x : ℝ) ≠ 0 := by linarith
  have h3 : (x ^ 2 + x + 1 : ℝ) ≠ 0 := by nlinarith
  have hEq : ((3 : ℝ) / 2) * ((7 / 20) * rOfX x - 51 / 700) - (29 / 100) * ruhpTay x - rhsTanOne x = (((-172944 : ℝ) + (-1470024 : ℝ) * x + (-5522932 : ℝ) * x ^ 2 + (-11696710 : ℝ) * x ^ 3 + (-15225766 : ℝ) * x ^ 4 + (-11060100 : ℝ) * x ^ 5 + (-378548 : ℝ) * x ^ 6 + (8860420 : ℝ) * x ^ 7 + (10295710 : ℝ) * x ^ 8 + (5592789 : ℝ) * x ^ 9 + (696864 : ℝ) * x ^ 10 + (-1129609 : ℝ) * x ^ 11 + (-808068 : ℝ) * x ^ 12 + (-233625 : ℝ) * x ^ 13 + (-26250 : ℝ) * x ^ 14)) / ((105000 : ℝ) * (1 + x) ^ 5 * (2 + x) ^ 3 * (x ^ 2 + x + 1) ^ 2) := by
    unfold ruhpTay rhsTanOne rOfX
    field_simp [hx0.ne', h1, h2, h3]
    ring
  rw [hEq]
  apply div_pos _ (by positivity)
  set u : ℝ := 3 * x - 4
  set v : ℝ := 42 - 25 * x
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have huv : 0 < (25 : ℝ) * u + (3 : ℝ) * v := by dsimp [u, v]; linarith
  have hbern : (4031873418956071936 : ℝ) * ((-172944 : ℝ) + (-1470024 : ℝ) * x + (-5522932 : ℝ) * x ^ 2 + (-11696710 : ℝ) * x ^ 3 + (-15225766 : ℝ) * x ^ 4 + (-11060100 : ℝ) * x ^ 5 + (-378548 : ℝ) * x ^ 6 + (8860420 : ℝ) * x ^ 7 + (10295710 : ℝ) * x ^ 8 + (5592789 : ℝ) * x ^ 9 + (696864 : ℝ) * x ^ 10 + (-1129609 : ℝ) * x ^ 11 + (-808068 : ℝ) * x ^ 12 + (-233625 : ℝ) * x ^ 13 + (-26250 : ℝ) * x ^ 14) = (16735995133725 : ℝ) * v ^ 14 + ((2463987733864125 : ℝ) * u * v ^ 13 + (164785340470401105 : ℝ) * u ^ 2 * v ^ 12 + (6662574017250967907 : ℝ) * u ^ 3 * v ^ 11 + (182434276941768155304 : ℝ) * u ^ 4 * v ^ 10 + (3585142121142204762750 : ℝ) * u ^ 5 * v ^ 9 + (52202778631852391872498 : ℝ) * u ^ 6 * v ^ 8 + (572505057280084104091318 : ℝ) * u ^ 7 * v ^ 7 + (4753005578317061433804397 : ℝ) * u ^ 8 * v ^ 6 + (29720965569943028697845529 : ℝ) * u ^ 9 * v ^ 5 + (137708264210351951948998205 : ℝ) * u ^ 10 * v ^ 4 + (457949932197550781420719703 : ℝ) * u ^ 11 * v ^ 3 + (1031469366442586501635465598 : ℝ) * u ^ 12 * v ^ 2 + (1404748426742375403277290300 : ℝ) * u ^ 13 * v) + (869216814527298100799490000 : ℝ) * u ^ 14 := by dsimp [u, v]; ring
  have hpos_b : 0 < (16735995133725 : ℝ) * v ^ 14 + ((2463987733864125 : ℝ) * u * v ^ 13 + (164785340470401105 : ℝ) * u ^ 2 * v ^ 12 + (6662574017250967907 : ℝ) * u ^ 3 * v ^ 11 + (182434276941768155304 : ℝ) * u ^ 4 * v ^ 10 + (3585142121142204762750 : ℝ) * u ^ 5 * v ^ 9 + (52202778631852391872498 : ℝ) * u ^ 6 * v ^ 8 + (572505057280084104091318 : ℝ) * u ^ 7 * v ^ 7 + (4753005578317061433804397 : ℝ) * u ^ 8 * v ^ 6 + (29720965569943028697845529 : ℝ) * u ^ 9 * v ^ 5 + (137708264210351951948998205 : ℝ) * u ^ 10 * v ^ 4 + (457949932197550781420719703 : ℝ) * u ^ 11 * v ^ 3 + (1031469366442586501635465598 : ℝ) * u ^ 12 * v ^ 2 + (1404748426742375403277290300 : ℝ) * u ^ 13 * v) + (869216814527298100799490000 : ℝ) * u ^ 14 := pos_of_endpoints_pos_lin hu hv (by norm_num) (by norm_num) huv (by norm_num) (by norm_num) (by positivity) 14
  have hp : 0 < (-172944 : ℝ) + (-1470024 : ℝ) * x + (-5522932 : ℝ) * x ^ 2 + (-11696710 : ℝ) * x ^ 3 + (-15225766 : ℝ) * x ^ 4 + (-11060100 : ℝ) * x ^ 5 + (-378548 : ℝ) * x ^ 6 + (8860420 : ℝ) * x ^ 7 + (10295710 : ℝ) * x ^ 8 + (5592789 : ℝ) * x ^ 9 + (696864 : ℝ) * x ^ 10 + (-1129609 : ℝ) * x ^ 11 + (-808068 : ℝ) * x ^ 12 + (-233625 : ℝ) * x ^ 13 + (-26250 : ℝ) * x ^ 14 := by linarith
  exact hp

private lemma poly2A_k4 {x : ℝ} (hxa : (1 : ℝ) ≤ x) (hxb : x ≤ 4 / 3) :
    0 < ((4 : ℝ) / 2) * ((7 / 20) * rOfX x - 51 / 700) - (5 / 6) * ruhpTay x - rhsTanHalf x := by
  have hx0 : 0 < x := by linarith
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have h2 : (2 + x : ℝ) ≠ 0 := by linarith
  have h3 : (x ^ 2 + x + 1 : ℝ) ≠ 0 := by nlinarith
  have hEq : ((4 : ℝ) / 2) * ((7 / 20) * rOfX x - 51 / 700) - (5 / 6) * ruhpTay x - rhsTanHalf x = (((-366504 : ℝ) + (-3115284 : ℝ) * x + (-11421562 : ℝ) * x ^ 2 + (-21116035 : ℝ) * x ^ 3 + (-20083081 : ℝ) * x ^ 4 + (-1420725 : ℝ) * x ^ 5 + (25435657 : ℝ) * x ^ 6 + (39946870 : ℝ) * x ^ 7 + (32437960 : ℝ) * x ^ 8 + (13731999 : ℝ) * x ^ 9 + (-360801 : ℝ) * x ^ 10 + (-4361569 : ℝ) * x ^ 11 + (-2675013 : ℝ) * x ^ 12 + (-747600 : ℝ) * x ^ 13 + (-84000 : ℝ) * x ^ 14)) / ((252000 : ℝ) * (1 + x) ^ 5 * (2 + x) ^ 3 * (x ^ 2 + x + 1) ^ 2) := by
    unfold ruhpTay rhsTanHalf rOfX
    field_simp [hx0.ne', h1, h2, h3]
    ring
  rw [hEq]
  apply div_pos _ (by positivity)
  set u : ℝ := x - 1
  set v : ℝ := 4 - 3 * x
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have huv : 0 < (3 : ℝ) * u + (1 : ℝ) * v := by dsimp [u, v]; linarith
  have hbern : (1 : ℝ) * ((-366504 : ℝ) + (-3115284 : ℝ) * x + (-11421562 : ℝ) * x ^ 2 + (-21116035 : ℝ) * x ^ 3 + (-20083081 : ℝ) * x ^ 4 + (-1420725 : ℝ) * x ^ 5 + (25435657 : ℝ) * x ^ 6 + (39946870 : ℝ) * x ^ 7 + (32437960 : ℝ) * x ^ 8 + (13731999 : ℝ) * x ^ 9 + (-360801 : ℝ) * x ^ 10 + (-4361569 : ℝ) * x ^ 11 + (-2675013 : ℝ) * x ^ 12 + (-747600 : ℝ) * x ^ 13 + (-84000 : ℝ) * x ^ 14) = (45800312 : ℝ) * v ^ 14 + ((2467624120 : ℝ) * u * v ^ 13 + (60641813720 : ℝ) * u ^ 2 * v ^ 12 + (904123992208 : ℝ) * u ^ 3 * v ^ 11 + (9158608292810 : ℝ) * u ^ 4 * v ^ 10 + (66797187740867 : ℝ) * u ^ 5 * v ^ 9 + (362184631041018 : ℝ) * u ^ 6 * v ^ 8 + (1484533705986060 : ℝ) * u ^ 7 * v ^ 7 + (4625411165549518 : ℝ) * u ^ 8 * v ^ 6 + (10907048995424840 : ℝ) * u ^ 9 * v ^ 5 + (19167441609469090 : ℝ) * u ^ 10 * v ^ 4 + (24346726751646803 : ℝ) * u ^ 11 * v ^ 3 + (21132057960162030 : ℝ) * u ^ 12 * v ^ 2 + (11218111329560100 : ℝ) * u ^ 13 * v) + (2747501569869000 : ℝ) * u ^ 14 := by dsimp [u, v]; ring
  have hpos_b : 0 < (45800312 : ℝ) * v ^ 14 + ((2467624120 : ℝ) * u * v ^ 13 + (60641813720 : ℝ) * u ^ 2 * v ^ 12 + (904123992208 : ℝ) * u ^ 3 * v ^ 11 + (9158608292810 : ℝ) * u ^ 4 * v ^ 10 + (66797187740867 : ℝ) * u ^ 5 * v ^ 9 + (362184631041018 : ℝ) * u ^ 6 * v ^ 8 + (1484533705986060 : ℝ) * u ^ 7 * v ^ 7 + (4625411165549518 : ℝ) * u ^ 8 * v ^ 6 + (10907048995424840 : ℝ) * u ^ 9 * v ^ 5 + (19167441609469090 : ℝ) * u ^ 10 * v ^ 4 + (24346726751646803 : ℝ) * u ^ 11 * v ^ 3 + (21132057960162030 : ℝ) * u ^ 12 * v ^ 2 + (11218111329560100 : ℝ) * u ^ 13 * v) + (2747501569869000 : ℝ) * u ^ 14 := pos_of_endpoints_pos_lin hu hv (by norm_num) (by norm_num) huv (by norm_num) (by norm_num) (by positivity) 14
  have hp : 0 < (-366504 : ℝ) + (-3115284 : ℝ) * x + (-11421562 : ℝ) * x ^ 2 + (-21116035 : ℝ) * x ^ 3 + (-20083081 : ℝ) * x ^ 4 + (-1420725 : ℝ) * x ^ 5 + (25435657 : ℝ) * x ^ 6 + (39946870 : ℝ) * x ^ 7 + (32437960 : ℝ) * x ^ 8 + (13731999 : ℝ) * x ^ 9 + (-360801 : ℝ) * x ^ 10 + (-4361569 : ℝ) * x ^ 11 + (-2675013 : ℝ) * x ^ 12 + (-747600 : ℝ) * x ^ 13 + (-84000 : ℝ) * x ^ 14 := by linarith
  exact hp

private lemma poly2B_k4 {x : ℝ} (hxa : (4 / 3 : ℝ) ≤ x) (hxb : x ≤ 42 / 25) :
    0 < ((4 : ℝ) / 2) * ((7 / 20) * rOfX x - 51 / 700) - (5 / 6) * ruhpTay x - rhsTanOne x := by
  have hx0 : 0 < x := by linarith
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have h2 : (2 + x : ℝ) ≠ 0 := by linarith
  have h3 : (x ^ 2 + x + 1 : ℝ) ≠ 0 := by nlinarith
  have hEq : ((4 : ℝ) / 2) * ((7 / 20) * rOfX x - 51 / 700) - (5 / 6) * ruhpTay x - rhsTanOne x = (((-610632 : ℝ) + (-5190372 : ℝ) * x + (-19500146 : ℝ) * x ^ 2 + (-39643655 : ℝ) * x ^ 3 + (-48474473 : ℝ) * x ^ 4 + (-31387875 : ℝ) * x ^ 5 + (5336981 : ℝ) * x ^ 6 + (35241410 : ℝ) * x ^ 7 + (39056030 : ℝ) * x ^ 8 + (23224617 : ℝ) * x ^ 9 + (6218667 : ℝ) * x ^ 10 + (-1552277 : ℝ) * x ^ 11 + (-1945329 : ℝ) * x ^ 12 + (-645750 : ℝ) * x ^ 13 + (-78750 : ℝ) * x ^ 14)) / ((315000 : ℝ) * (1 + x) ^ 5 * (2 + x) ^ 3 * (x ^ 2 + x + 1) ^ 2) := by
    unfold ruhpTay rhsTanOne rOfX
    field_simp [hx0.ne', h1, h2, h3]
    ring
  rw [hEq]
  apply div_pos _ (by positivity)
  set u : ℝ := 3 * x - 4
  set v : ℝ := 42 - 25 * x
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have huv : 0 < (25 : ℝ) * u + (3 : ℝ) * v := by dsimp [u, v]; linarith
  have hbern : (8063746837912143872 : ℝ) * ((-610632 : ℝ) + (-5190372 : ℝ) * x + (-19500146 : ℝ) * x ^ 2 + (-39643655 : ℝ) * x ^ 3 + (-48474473 : ℝ) * x ^ 4 + (-31387875 : ℝ) * x ^ 5 + (5336981 : ℝ) * x ^ 6 + (35241410 : ℝ) * x ^ 7 + (39056030 : ℝ) * x ^ 8 + (23224617 : ℝ) * x ^ 9 + (6218667 : ℝ) * x ^ 10 + (-1552277 : ℝ) * x ^ 11 + (-1945329 : ℝ) * x ^ 12 + (-645750 : ℝ) * x ^ 13 + (-78750 : ℝ) * x ^ 14) = (330296387392125 : ℝ) * v ^ 14 + ((46110370723872525 : ℝ) * u * v ^ 13 + (2969372647319519805 : ℝ) * u ^ 2 * v ^ 12 + (116991919713660139967 : ℝ) * u ^ 3 * v ^ 11 + (3152291701534513052424 : ℝ) * u ^ 4 * v ^ 10 + (61472211174369155809350 : ℝ) * u ^ 5 * v ^ 9 + (894982654347541901164738 : ℝ) * u ^ 6 * v ^ 8 + (9885011198979598616144158 : ℝ) * u ^ 7 * v ^ 7 + (83244838047707859783892957 : ℝ) * u ^ 8 * v ^ 6 + (531973322009203099084199049 : ℝ) * u ^ 9 * v ^ 5 + (2539583667206687884940022905 : ℝ) * u ^ 10 * v ^ 4 + (8782468896711407684712771443 : ℝ) * u ^ 11 * v ^ 3 + (20797498920698267948260489838 : ℝ) * u ^ 12 * v ^ 2 + (30184302856270916750792313300 : ℝ) * u ^ 13 * v) + (20253620961689564221684515000 : ℝ) * u ^ 14 := by dsimp [u, v]; ring
  have hpos_b : 0 < (330296387392125 : ℝ) * v ^ 14 + ((46110370723872525 : ℝ) * u * v ^ 13 + (2969372647319519805 : ℝ) * u ^ 2 * v ^ 12 + (116991919713660139967 : ℝ) * u ^ 3 * v ^ 11 + (3152291701534513052424 : ℝ) * u ^ 4 * v ^ 10 + (61472211174369155809350 : ℝ) * u ^ 5 * v ^ 9 + (894982654347541901164738 : ℝ) * u ^ 6 * v ^ 8 + (9885011198979598616144158 : ℝ) * u ^ 7 * v ^ 7 + (83244838047707859783892957 : ℝ) * u ^ 8 * v ^ 6 + (531973322009203099084199049 : ℝ) * u ^ 9 * v ^ 5 + (2539583667206687884940022905 : ℝ) * u ^ 10 * v ^ 4 + (8782468896711407684712771443 : ℝ) * u ^ 11 * v ^ 3 + (20797498920698267948260489838 : ℝ) * u ^ 12 * v ^ 2 + (30184302856270916750792313300 : ℝ) * u ^ 13 * v) + (20253620961689564221684515000 : ℝ) * u ^ 14 := pos_of_endpoints_pos_lin hu hv (by norm_num) (by norm_num) huv (by norm_num) (by norm_num) (by positivity) 14
  have hp : 0 < (-610632 : ℝ) + (-5190372 : ℝ) * x + (-19500146 : ℝ) * x ^ 2 + (-39643655 : ℝ) * x ^ 3 + (-48474473 : ℝ) * x ^ 4 + (-31387875 : ℝ) * x ^ 5 + (5336981 : ℝ) * x ^ 6 + (35241410 : ℝ) * x ^ 7 + (39056030 : ℝ) * x ^ 8 + (23224617 : ℝ) * x ^ 9 + (6218667 : ℝ) * x ^ 10 + (-1552277 : ℝ) * x ^ 11 + (-1945329 : ℝ) * x ^ 12 + (-645750 : ℝ) * x ^ 13 + (-78750 : ℝ) * x ^ 14 := by linarith
  exact hp

private lemma poly2A_k5 {x : ℝ} (hxa : (1 : ℝ) ≤ x) (hxb : x ≤ 4 / 3) :
    0 < ((5 : ℝ) / 2) * ((7 / 20) * rOfX x - 51 / 700) - (6 / 5) * ruhpTay x - rhsTanHalf x := by
  have hx0 : 0 < x := by linarith
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have h2 : (2 + x : ℝ) ≠ 0 := by linarith
  have h3 : (x ^ 2 + x + 1 : ℝ) ≠ 0 := by nlinarith
  have hEq : ((5 : ℝ) / 2) * ((7 / 20) * rOfX x - 51 / 700) - (6 / 5) * ruhpTay x - rhsTanHalf x = (((-146648 : ℝ) + (-1246508 : ℝ) * x + (-4569094 : ℝ) * x ^ 2 + (-8262845 : ℝ) * x ^ 3 + (-7405647 : ℝ) * x ^ 4 + (531225 : ℝ) * x ^ 5 + (11653959 : ℝ) * x ^ 6 + (17823790 : ℝ) * x ^ 7 + (15152720 : ℝ) * x ^ 8 + (7698713 : ℝ) * x ^ 9 + (1559313 : ℝ) * x ^ 10 + (-825603 : ℝ) * x ^ 11 + (-749131 : ℝ) * x ^ 12 + (-234500 : ℝ) * x ^ 13 + (-28000 : ℝ) * x ^ 14)) / ((84000 : ℝ) * (1 + x) ^ 5 * (2 + x) ^ 3 * (x ^ 2 + x + 1) ^ 2) := by
    unfold ruhpTay rhsTanHalf rOfX
    field_simp [hx0.ne', h1, h2, h3]
    ring
  rw [hEq]
  apply div_pos _ (by positivity)
  set u : ℝ := x - 1
  set v : ℝ := 4 - 3 * x
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have huv : 0 < (3 : ℝ) * u + (1 : ℝ) * v := by dsimp [u, v]; linarith
  have hbern : (1 : ℝ) * ((-146648 : ℝ) + (-1246508 : ℝ) * x + (-4569094 : ℝ) * x ^ 2 + (-8262845 : ℝ) * x ^ 3 + (-7405647 : ℝ) * x ^ 4 + (531225 : ℝ) * x ^ 5 + (11653959 : ℝ) * x ^ 6 + (17823790 : ℝ) * x ^ 7 + (15152720 : ℝ) * x ^ 8 + (7698713 : ℝ) * x ^ 9 + (1559313 : ℝ) * x ^ 10 + (-825603 : ℝ) * x ^ 11 + (-749131 : ℝ) * x ^ 12 + (-234500 : ℝ) * x ^ 13 + (-28000 : ℝ) * x ^ 14) = (30951744 : ℝ) * v ^ 14 + ((1617115440 : ℝ) * u * v ^ 13 + (38854562640 : ℝ) * u ^ 2 * v ^ 12 + (569871364296 : ℝ) * u ^ 3 * v ^ 11 + (5706224998170 : ℝ) * u ^ 4 * v ^ 10 + (41300199817929 : ℝ) * u ^ 5 * v ^ 9 + (222966628674666 : ℝ) * u ^ 6 * v ^ 8 + (912598625726720 : ℝ) * u ^ 7 * v ^ 7 + (2846873749641566 : ℝ) * u ^ 8 * v ^ 6 + (6738022343119780 : ℝ) * u ^ 9 * v ^ 5 + (11913648378935030 : ℝ) * u ^ 10 * v ^ 4 + (15262537839626861 : ℝ) * u ^ 11 * v ^ 3 + (13394197149670610 : ℝ) * u ^ 12 * v ^ 2 + (7208274395913500 : ℝ) * u ^ 13 * v) + (1794872590057400 : ℝ) * u ^ 14 := by dsimp [u, v]; ring
  have hpos_b : 0 < (30951744 : ℝ) * v ^ 14 + ((1617115440 : ℝ) * u * v ^ 13 + (38854562640 : ℝ) * u ^ 2 * v ^ 12 + (569871364296 : ℝ) * u ^ 3 * v ^ 11 + (5706224998170 : ℝ) * u ^ 4 * v ^ 10 + (41300199817929 : ℝ) * u ^ 5 * v ^ 9 + (222966628674666 : ℝ) * u ^ 6 * v ^ 8 + (912598625726720 : ℝ) * u ^ 7 * v ^ 7 + (2846873749641566 : ℝ) * u ^ 8 * v ^ 6 + (6738022343119780 : ℝ) * u ^ 9 * v ^ 5 + (11913648378935030 : ℝ) * u ^ 10 * v ^ 4 + (15262537839626861 : ℝ) * u ^ 11 * v ^ 3 + (13394197149670610 : ℝ) * u ^ 12 * v ^ 2 + (7208274395913500 : ℝ) * u ^ 13 * v) + (1794872590057400 : ℝ) * u ^ 14 := pos_of_endpoints_pos_lin hu hv (by norm_num) (by norm_num) huv (by norm_num) (by norm_num) (by positivity) 14
  have hp : 0 < (-146648 : ℝ) + (-1246508 : ℝ) * x + (-4569094 : ℝ) * x ^ 2 + (-8262845 : ℝ) * x ^ 3 + (-7405647 : ℝ) * x ^ 4 + (531225 : ℝ) * x ^ 5 + (11653959 : ℝ) * x ^ 6 + (17823790 : ℝ) * x ^ 7 + (15152720 : ℝ) * x ^ 8 + (7698713 : ℝ) * x ^ 9 + (1559313 : ℝ) * x ^ 10 + (-825603 : ℝ) * x ^ 11 + (-749131 : ℝ) * x ^ 12 + (-234500 : ℝ) * x ^ 13 + (-28000 : ℝ) * x ^ 14 := by linarith
  exact hp

private lemma poly2B_k5 {x : ℝ} (hxa : (4 / 3 : ℝ) ≤ x) (hxb : x ≤ 42 / 25) :
    0 < ((5 : ℝ) / 2) * ((7 / 20) * rOfX x - 51 / 700) - (6 / 5) * ruhpTay x - rhsTanOne x := by
  have hx0 : 0 < x := by linarith
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have h2 : (2 + x : ℝ) ≠ 0 := by linarith
  have h3 : (x ^ 2 + x + 1 : ℝ) ≠ 0 := by nlinarith
  have hEq : ((5 : ℝ) / 2) * ((7 / 20) * rOfX x - 51 / 700) - (6 / 5) * ruhpTay x - rhsTanOne x = (((-78048 : ℝ) + (-663408 : ℝ) * x + (-2484144 : ℝ) * x ^ 2 + (-4914920 : ℝ) * x ^ 3 + (-5682422 : ℝ) * x ^ 4 + (-3068875 : ℝ) * x ^ 5 + (1916084 : ℝ) * x ^ 6 + (5794115 : ℝ) * x ^ 7 + (6147920 : ℝ) * x ^ 8 + (3881088 : ℝ) * x ^ 9 + (1390788 : ℝ) * x ^ 10 + (89297 : ℝ) * x ^ 11 + (-156756 : ℝ) * x ^ 12 + (-65625 : ℝ) * x ^ 13 + (-8750 : ℝ) * x ^ 14)) / ((35000 : ℝ) * (1 + x) ^ 5 * (2 + x) ^ 3 * (x ^ 2 + x + 1) ^ 2) := by
    unfold ruhpTay rhsTanOne rOfX
    field_simp [hx0.ne', h1, h2, h3]
    ring
  rw [hEq]
  apply div_pos _ (by positivity)
  set u : ℝ := 3 * x - 4
  set v : ℝ := 42 - 25 * x
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have huv : 0 < (25 : ℝ) * u + (3 : ℝ) * v := by dsimp [u, v]; linarith
  have hbern : (155072054575233536 : ℝ) * ((-78048 : ℝ) + (-663408 : ℝ) * x + (-2484144 : ℝ) * x ^ 2 + (-4914920 : ℝ) * x ^ 3 + (-5682422 : ℝ) * x ^ 4 + (-3068875 : ℝ) * x ^ 5 + (1916084 : ℝ) * x ^ 6 + (5794115 : ℝ) * x ^ 7 + (6147920 : ℝ) * x ^ 8 + (3881088 : ℝ) * x ^ 9 + (1390788 : ℝ) * x ^ 10 + (89297 : ℝ) * x ^ 11 + (-156756 : ℝ) * x ^ 12 + (-65625 : ℝ) * x ^ 13 + (-8750 : ℝ) * x ^ 14) = (1586208960875 : ℝ) * v ^ 14 + ((217736885681175 : ℝ) * u * v ^ 13 + (13835035455387510 : ℝ) * u ^ 2 * v ^ 12 + (539462056934035144 : ℝ) * u ^ 3 * v ^ 11 + (14423778446725274718 : ℝ) * u ^ 4 * v ^ 10 + (279785674701650443950 : ℝ) * u ^ 5 * v ^ 9 + (4060872043750331868916 : ℝ) * u ^ 6 * v ^ 8 + (44806965137145391425856 : ℝ) * u ^ 7 * v ^ 7 + (377708450161112162811199 : ℝ) * u ^ 8 * v ^ 6 + (2420845061025052865773843 : ℝ) * u ^ 9 * v ^ 5 + (11613408817152690205575710 : ℝ) * u ^ 10 * v ^ 4 + (40437776917342654258540976 : ℝ) * u ^ 11 * v ^ 3 + (96612972328535908566677616 : ℝ) * u ^ 12 * v ^ 2 + (141769485557866221890943600 : ℝ) * u ^ 13 * v) + (96397739492625748874880000 : ℝ) * u ^ 14 := by dsimp [u, v]; ring
  have hpos_b : 0 < (1586208960875 : ℝ) * v ^ 14 + ((217736885681175 : ℝ) * u * v ^ 13 + (13835035455387510 : ℝ) * u ^ 2 * v ^ 12 + (539462056934035144 : ℝ) * u ^ 3 * v ^ 11 + (14423778446725274718 : ℝ) * u ^ 4 * v ^ 10 + (279785674701650443950 : ℝ) * u ^ 5 * v ^ 9 + (4060872043750331868916 : ℝ) * u ^ 6 * v ^ 8 + (44806965137145391425856 : ℝ) * u ^ 7 * v ^ 7 + (377708450161112162811199 : ℝ) * u ^ 8 * v ^ 6 + (2420845061025052865773843 : ℝ) * u ^ 9 * v ^ 5 + (11613408817152690205575710 : ℝ) * u ^ 10 * v ^ 4 + (40437776917342654258540976 : ℝ) * u ^ 11 * v ^ 3 + (96612972328535908566677616 : ℝ) * u ^ 12 * v ^ 2 + (141769485557866221890943600 : ℝ) * u ^ 13 * v) + (96397739492625748874880000 : ℝ) * u ^ 14 := pos_of_endpoints_pos_lin hu hv (by norm_num) (by norm_num) huv (by norm_num) (by norm_num) (by positivity) 14
  have hp : 0 < (-78048 : ℝ) + (-663408 : ℝ) * x + (-2484144 : ℝ) * x ^ 2 + (-4914920 : ℝ) * x ^ 3 + (-5682422 : ℝ) * x ^ 4 + (-3068875 : ℝ) * x ^ 5 + (1916084 : ℝ) * x ^ 6 + (5794115 : ℝ) * x ^ 7 + (6147920 : ℝ) * x ^ 8 + (3881088 : ℝ) * x ^ 9 + (1390788 : ℝ) * x ^ 10 + (89297 : ℝ) * x ^ 11 + (-156756 : ℝ) * x ^ 12 + (-65625 : ℝ) * x ^ 13 + (-8750 : ℝ) * x ^ 14 := by linarith
  exact hp

private lemma poly2A_k6 {x : ℝ} (hxa : (1 : ℝ) ≤ x) (hxb : x ≤ 4 / 3) :
    0 < ((6 : ℝ) / 2) * ((7 / 20) * rOfX x - 51 / 700) - (21 / 10) * ruhpTay x - rhsTanHalf x := by
  have hx0 : 0 < x := by linarith
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have h2 : (2 + x : ℝ) ≠ 0 := by linarith
  have h3 : (x ^ 2 + x + 1 : ℝ) ≠ 0 := by nlinarith
  have hEq : ((6 : ℝ) / 2) * ((7 / 20) * rOfX x - 51 / 700) - (21 / 10) * ruhpTay x - rhsTanHalf x = (((-171128 : ℝ) + (-1454588 : ℝ) * x + (-5390734 : ℝ) * x ^ 2 + (-9457145 : ℝ) * x ^ 3 + (-8221467 : ℝ) * x ^ 4 + (-54375 : ℝ) * x ^ 5 + (10453899 : ℝ) * x ^ 6 + (15694090 : ℝ) * x ^ 7 + (12966920 : ℝ) * x ^ 8 + (6586493 : ℝ) * x ^ 9 + (1491693 : ℝ) * x ^ 10 + (-615483 : ℝ) * x ^ 11 + (-651391 : ℝ) * x ^ 12 + (-219800 : ℝ) * x ^ 13 + (-28000 : ℝ) * x ^ 14)) / ((84000 : ℝ) * (1 + x) ^ 5 * (2 + x) ^ 3 * (x ^ 2 + x + 1) ^ 2) := by
    unfold ruhpTay rhsTanHalf rOfX
    field_simp [hx0.ne', h1, h2, h3]
    ring
  rw [hEq]
  apply div_pos _ (by positivity)
  set u : ℝ := x - 1
  set v : ℝ := 4 - 3 * x
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have huv : 0 < (3 : ℝ) * u + (1 : ℝ) * v := by dsimp [u, v]; linarith
  have hbern : (1 : ℝ) * ((-171128 : ℝ) + (-1454588 : ℝ) * x + (-5390734 : ℝ) * x ^ 2 + (-9457145 : ℝ) * x ^ 3 + (-8221467 : ℝ) * x ^ 4 + (-54375 : ℝ) * x ^ 5 + (10453899 : ℝ) * x ^ 6 + (15694090 : ℝ) * x ^ 7 + (12966920 : ℝ) * x ^ 8 + (6586493 : ℝ) * x ^ 9 + (1491693 : ℝ) * x ^ 10 + (-615483 : ℝ) * x ^ 11 + (-651391 : ℝ) * x ^ 12 + (-219800 : ℝ) * x ^ 13 + (-28000 : ℝ) * x ^ 14) = (20928984 : ℝ) * v ^ 14 + ((1137928440 : ℝ) * u * v ^ 13 + (28211898840 : ℝ) * u ^ 2 * v ^ 12 + (424348633056 : ℝ) * u ^ 3 * v ^ 11 + (4337815155270 : ℝ) * u ^ 4 * v ^ 10 + (31940277516369 : ℝ) * u ^ 5 * v ^ 9 + (174948852298326 : ℝ) * u ^ 6 * v ^ 8 + (724934147985020 : ℝ) * u ^ 7 * v ^ 7 + (2285486122321826 : ℝ) * u ^ 8 * v ^ 6 + (5459047528911280 : ℝ) * u ^ 9 * v ^ 5 + (9729555740610230 : ℝ) * u ^ 10 * v ^ 4 + (12552005348239721 : ℝ) * u ^ 11 * v ^ 3 + (11083655049047210 : ℝ) * u ^ 12 * v ^ 2 + (5997549846829100 : ℝ) * u ^ 13 * v) + (1500697201098200 : ℝ) * u ^ 14 := by dsimp [u, v]; ring
  have hpos_b : 0 < (20928984 : ℝ) * v ^ 14 + ((1137928440 : ℝ) * u * v ^ 13 + (28211898840 : ℝ) * u ^ 2 * v ^ 12 + (424348633056 : ℝ) * u ^ 3 * v ^ 11 + (4337815155270 : ℝ) * u ^ 4 * v ^ 10 + (31940277516369 : ℝ) * u ^ 5 * v ^ 9 + (174948852298326 : ℝ) * u ^ 6 * v ^ 8 + (724934147985020 : ℝ) * u ^ 7 * v ^ 7 + (2285486122321826 : ℝ) * u ^ 8 * v ^ 6 + (5459047528911280 : ℝ) * u ^ 9 * v ^ 5 + (9729555740610230 : ℝ) * u ^ 10 * v ^ 4 + (12552005348239721 : ℝ) * u ^ 11 * v ^ 3 + (11083655049047210 : ℝ) * u ^ 12 * v ^ 2 + (5997549846829100 : ℝ) * u ^ 13 * v) + (1500697201098200 : ℝ) * u ^ 14 := pos_of_endpoints_pos_lin hu hv (by norm_num) (by norm_num) huv (by norm_num) (by norm_num) (by positivity) 14
  have hp : 0 < (-171128 : ℝ) + (-1454588 : ℝ) * x + (-5390734 : ℝ) * x ^ 2 + (-9457145 : ℝ) * x ^ 3 + (-8221467 : ℝ) * x ^ 4 + (-54375 : ℝ) * x ^ 5 + (10453899 : ℝ) * x ^ 6 + (15694090 : ℝ) * x ^ 7 + (12966920 : ℝ) * x ^ 8 + (6586493 : ℝ) * x ^ 9 + (1491693 : ℝ) * x ^ 10 + (-615483 : ℝ) * x ^ 11 + (-651391 : ℝ) * x ^ 12 + (-219800 : ℝ) * x ^ 13 + (-28000 : ℝ) * x ^ 14 := by linarith
  exact hp

private lemma poly2B_k6 {x : ℝ} (hxa : (4 / 3 : ℝ) ≤ x) (hxb : x ≤ 42 / 25) :
    0 < ((6 : ℝ) / 2) * ((7 / 20) * rOfX x - 51 / 700) - (21 / 10) * ruhpTay x - rhsTanOne x := by
  have hx0 : 0 < x := by linarith
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have h2 : (2 + x : ℝ) ≠ 0 := by linarith
  have h3 : (x ^ 2 + x + 1 : ℝ) ≠ 0 := by nlinarith
  have hEq : ((6 : ℝ) / 2) * ((7 / 20) * rOfX x - 51 / 700) - (21 / 10) * ruhpTay x - rhsTanOne x = (((-88248 : ℝ) + (-750108 : ℝ) * x + (-2826494 : ℝ) * x ^ 2 + (-5412545 : ℝ) * x ^ 3 + (-6022347 : ℝ) * x ^ 4 + (-3312875 : ℝ) * x ^ 5 + (1416059 : ℝ) * x ^ 6 + (4906740 : ℝ) * x ^ 7 + (5237170 : ℝ) * x ^ 8 + (3417663 : ℝ) * x ^ 9 + (1362613 : ℝ) * x ^ 10 + (176847 : ℝ) * x ^ 11 + (-116031 : ℝ) * x ^ 12 + (-59500 : ℝ) * x ^ 13 + (-8750 : ℝ) * x ^ 14)) / ((35000 : ℝ) * (1 + x) ^ 5 * (2 + x) ^ 3 * (x ^ 2 + x + 1) ^ 2) := by
    unfold ruhpTay rhsTanOne rOfX
    field_simp [hx0.ne', h1, h2, h3]
    ring
  rw [hEq]
  apply div_pos _ (by positivity)
  set u : ℝ := 3 * x - 4
  set v : ℝ := 42 - 25 * x
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have huv : 0 < (25 : ℝ) * u + (3 : ℝ) * v := by dsimp [u, v]; linarith
  have hbern : (8063746837912143872 : ℝ) * ((-88248 : ℝ) + (-750108 : ℝ) * x + (-2826494 : ℝ) * x ^ 2 + (-5412545 : ℝ) * x ^ 3 + (-6022347 : ℝ) * x ^ 4 + (-3312875 : ℝ) * x ^ 5 + (1416059 : ℝ) * x ^ 6 + (4906740 : ℝ) * x ^ 7 + (5237170 : ℝ) * x ^ 8 + (3417663 : ℝ) * x ^ 9 + (1362613 : ℝ) * x ^ 10 + (176847 : ℝ) * x ^ 11 + (-116031 : ℝ) * x ^ 12 + (-59500 : ℝ) * x ^ 13 + (-8750 : ℝ) * x ^ 14) = (67161231123875 : ℝ) * v ^ 14 + ((9315291789999475 : ℝ) * u * v ^ 13 + (597462377262418395 : ℝ) * u ^ 2 * v ^ 12 + (23495778625051136313 : ℝ) * u ^ 3 * v ^ 11 + (633138887924478853736 : ℝ) * u ^ 4 * v ^ 10 + (12370231396645572346650 : ℝ) * u ^ 5 * v ^ 9 + (180753339485444453715182 : ℝ) * u ^ 6 * v ^ 8 + (2006984302290846453812562 : ℝ) * u ^ 7 * v ^ 7 + (17018948534763088065581923 : ℝ) * u ^ 8 * v ^ 6 + (109696338882781517571725111 : ℝ) * u ^ 9 * v ^ 5 + (529087710430115313485615295 : ℝ) * u ^ 10 * v ^ 4 + (1851873715423927763590296677 : ℝ) * u ^ 11 * v ^ 3 + (4446789482924098572994606082 : ℝ) * u ^ 12 * v ^ 2 + (6557341580572870494103610700 : ℝ) * u ^ 13 * v) + (4480303946262619590893685000 : ℝ) * u ^ 14 := by dsimp [u, v]; ring
  have hpos_b : 0 < (67161231123875 : ℝ) * v ^ 14 + ((9315291789999475 : ℝ) * u * v ^ 13 + (597462377262418395 : ℝ) * u ^ 2 * v ^ 12 + (23495778625051136313 : ℝ) * u ^ 3 * v ^ 11 + (633138887924478853736 : ℝ) * u ^ 4 * v ^ 10 + (12370231396645572346650 : ℝ) * u ^ 5 * v ^ 9 + (180753339485444453715182 : ℝ) * u ^ 6 * v ^ 8 + (2006984302290846453812562 : ℝ) * u ^ 7 * v ^ 7 + (17018948534763088065581923 : ℝ) * u ^ 8 * v ^ 6 + (109696338882781517571725111 : ℝ) * u ^ 9 * v ^ 5 + (529087710430115313485615295 : ℝ) * u ^ 10 * v ^ 4 + (1851873715423927763590296677 : ℝ) * u ^ 11 * v ^ 3 + (4446789482924098572994606082 : ℝ) * u ^ 12 * v ^ 2 + (6557341580572870494103610700 : ℝ) * u ^ 13 * v) + (4480303946262619590893685000 : ℝ) * u ^ 14 := pos_of_endpoints_pos_lin hu hv (by norm_num) (by norm_num) huv (by norm_num) (by norm_num) (by positivity) 14
  have hp : 0 < (-88248 : ℝ) + (-750108 : ℝ) * x + (-2826494 : ℝ) * x ^ 2 + (-5412545 : ℝ) * x ^ 3 + (-6022347 : ℝ) * x ^ 4 + (-3312875 : ℝ) * x ^ 5 + (1416059 : ℝ) * x ^ 6 + (4906740 : ℝ) * x ^ 7 + (5237170 : ℝ) * x ^ 8 + (3417663 : ℝ) * x ^ 9 + (1362613 : ℝ) * x ^ 10 + (176847 : ℝ) * x ^ 11 + (-116031 : ℝ) * x ^ 12 + (-59500 : ℝ) * x ^ 13 + (-8750 : ℝ) * x ^ 14 := by linarith
  exact hp

private lemma poly3ray_k3 {x : ℝ} (hxa : (5 / 2 : ℝ) ≤ x) :
    0 < dF3Rat (3) (29 / 100) x := by
  have hx0 : 0 < x := by linarith
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have h2 : (2 + x : ℝ) ≠ 0 := by linarith
  have h3 : (x ^ 2 + x + 1 : ℝ) ≠ 0 := by nlinarith
  have h4 : (x ^ 4 + x ^ 2 + 2 * x + 1 : ℝ) ≠ 0 := by positivity
  have hEq : dF3Rat (3) (29 / 100) x = (x * ((-15776 : ℝ) + (-159152 : ℝ) * x + (-800704 : ℝ) * x ^ 2 + (-2466568 : ℝ) * x ^ 3 + (-4979130 : ℝ) * x ^ 4 + (-6812123 : ℝ) * x ^ 5 + (-6651299 : ℝ) * x ^ 6 + (-5714641 : ℝ) * x ^ 7 + (-6536618 : ℝ) * x ^ 8 + (-9026073 : ℝ) * x ^ 9 + (-10035281 : ℝ) * x ^ 10 + (-7595524 : ℝ) * x ^ 11 + (-3433273 : ℝ) * x ^ 12 + (-438683 : ℝ) * x ^ 13 + (510890 : ℝ) * x ^ 14 + (376015 : ℝ) * x ^ 15 + (124041 : ℝ) * x ^ 16 + (21489 : ℝ) * x ^ 17 + (1600 : ℝ) * x ^ 18)) / ((1200 : ℝ) * (1 + x) ^ 6 * (2 + x) ^ 4 * (x ^ 2 + x + 1) ^ 3 * (x ^ 4 + x ^ 2 + 2 * x + 1)) := by
    unfold dF3Rat dRuhpTay rOfX
    field_simp [hx0.ne', h1, h2, h3, h4]
    ring
  rw [hEq]
  apply div_pos _ (by positivity)
  set u : ℝ := 2 * x - 5
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hray : (131072 : ℝ) * ((-15776 : ℝ) + (-159152 : ℝ) * x + (-800704 : ℝ) * x ^ 2 + (-2466568 : ℝ) * x ^ 3 + (-4979130 : ℝ) * x ^ 4 + (-6812123 : ℝ) * x ^ 5 + (-6651299 : ℝ) * x ^ 6 + (-5714641 : ℝ) * x ^ 7 + (-6536618 : ℝ) * x ^ 8 + (-9026073 : ℝ) * x ^ 9 + (-10035281 : ℝ) * x ^ 10 + (-7595524 : ℝ) * x ^ 11 + (-3433273 : ℝ) * x ^ 12 + (-438683 : ℝ) * x ^ 13 + (510890 : ℝ) * x ^ 14 + (376015 : ℝ) * x ^ 15 + (124041 : ℝ) * x ^ 16 + (21489 : ℝ) * x ^ 17 + (1600 : ℝ) * x ^ 18) = (49867532777721843 : ℝ) + (220231808735092533 : ℝ) * u + (392290584978888148 : ℝ) * u ^ 2 + (404442713312746188 : ℝ) * u ^ 3 + (278923627119909840 : ℝ) * u ^ 4 + (138776238358590032 : ℝ) * u ^ 5 + (52085072278203508 : ℝ) * u ^ 6 + (15162152515819276 : ℝ) * u ^ 7 + (3483481504965374 : ℝ) * u ^ 8 + (638053026506162 : ℝ) * u ^ 9 + (93576927886652 : ℝ) * u ^ 10 + (10979104915204 : ℝ) * u ^ 11 + (1024062327944 : ℝ) * u ^ 12 + (74977864472 : ℝ) * u ^ 13 + (4217702620 : ℝ) * u ^ 14 + (176013220 : ℝ) * u ^ 15 + (5134647 : ℝ) * u ^ 16 + (93489 : ℝ) * u ^ 17 + (800 : ℝ) * u ^ 18 := by dsimp [u]; ring
  have hpos_r : 0 < (49867532777721843 : ℝ) + (220231808735092533 : ℝ) * u + (392290584978888148 : ℝ) * u ^ 2 + (404442713312746188 : ℝ) * u ^ 3 + (278923627119909840 : ℝ) * u ^ 4 + (138776238358590032 : ℝ) * u ^ 5 + (52085072278203508 : ℝ) * u ^ 6 + (15162152515819276 : ℝ) * u ^ 7 + (3483481504965374 : ℝ) * u ^ 8 + (638053026506162 : ℝ) * u ^ 9 + (93576927886652 : ℝ) * u ^ 10 + (10979104915204 : ℝ) * u ^ 11 + (1024062327944 : ℝ) * u ^ 12 + (74977864472 : ℝ) * u ^ 13 + (4217702620 : ℝ) * u ^ 14 + (176013220 : ℝ) * u ^ 15 + (5134647 : ℝ) * u ^ 16 + (93489 : ℝ) * u ^ 17 + (800 : ℝ) * u ^ 18 := by positivity
  have hp : 0 < (-15776 : ℝ) + (-159152 : ℝ) * x + (-800704 : ℝ) * x ^ 2 + (-2466568 : ℝ) * x ^ 3 + (-4979130 : ℝ) * x ^ 4 + (-6812123 : ℝ) * x ^ 5 + (-6651299 : ℝ) * x ^ 6 + (-5714641 : ℝ) * x ^ 7 + (-6536618 : ℝ) * x ^ 8 + (-9026073 : ℝ) * x ^ 9 + (-10035281 : ℝ) * x ^ 10 + (-7595524 : ℝ) * x ^ 11 + (-3433273 : ℝ) * x ^ 12 + (-438683 : ℝ) * x ^ 13 + (510890 : ℝ) * x ^ 14 + (376015 : ℝ) * x ^ 15 + (124041 : ℝ) * x ^ 16 + (21489 : ℝ) * x ^ 17 + (1600 : ℝ) * x ^ 18 := by linarith
  positivity

private lemma poly3ray_k4 {x : ℝ} (hxa : (5 / 3 : ℝ) ≤ x) :
    0 < dF3Rat (4) (5 / 6) x := by
  have hx0 : 0 < x := by linarith
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have h2 : (2 + x : ℝ) ≠ 0 := by linarith
  have h3 : (x ^ 2 + x + 1 : ℝ) ≠ 0 := by nlinarith
  have h4 : (x ^ 4 + x ^ 2 + 2 * x + 1 : ℝ) ≠ 0 := by positivity
  have hEq : dF3Rat (4) (5 / 6) x = (x * ((-3584 : ℝ) + (-31616 : ℝ) * x + (-155648 : ℝ) * x ^ 2 + (-497488 : ℝ) * x ^ 3 + (-1062080 : ℝ) * x ^ 4 + (-1532858 : ℝ) * x ^ 5 + (-1513602 : ℝ) * x ^ 6 + (-1090076 : ℝ) * x ^ 7 + (-791792 : ℝ) * x ^ 8 + (-849940 : ℝ) * x ^ 9 + (-902820 : ℝ) * x ^ 10 + (-603605 : ℝ) * x ^ 11 + (-117805 : ℝ) * x ^ 12 + (182066 : ℝ) * x ^ 13 + (200505 : ℝ) * x ^ 14 + (102524 : ℝ) * x ^ 15 + (30411 : ℝ) * x ^ 16 + (5083 : ℝ) * x ^ 17 + (380 : ℝ) * x ^ 18)) / ((180 : ℝ) * (1 + x) ^ 6 * (2 + x) ^ 4 * (x ^ 2 + x + 1) ^ 3 * (x ^ 4 + x ^ 2 + 2 * x + 1)) := by
    unfold dF3Rat dRuhpTay rOfX
    field_simp [hx0.ne', h1, h2, h3, h4]
    ring
  rw [hEq]
  apply div_pos _ (by positivity)
  set u : ℝ := 3 * x - 5
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hray : (387420489 : ℝ) * ((-3584 : ℝ) + (-31616 : ℝ) * x + (-155648 : ℝ) * x ^ 2 + (-497488 : ℝ) * x ^ 3 + (-1062080 : ℝ) * x ^ 4 + (-1532858 : ℝ) * x ^ 5 + (-1513602 : ℝ) * x ^ 6 + (-1090076 : ℝ) * x ^ 7 + (-791792 : ℝ) * x ^ 8 + (-849940 : ℝ) * x ^ 9 + (-902820 : ℝ) * x ^ 10 + (-603605 : ℝ) * x ^ 11 + (-117805 : ℝ) * x ^ 12 + (182066 : ℝ) * x ^ 13 + (200505 : ℝ) * x ^ 14 + (102524 : ℝ) * x ^ 15 + (30411 : ℝ) * x ^ 16 + (5083 : ℝ) * x ^ 17 + (380 : ℝ) * x ^ 18) = (58700774760690059 : ℝ) + (406979196432667062 : ℝ) * u + (763817764174921302 : ℝ) * u ^ 2 + (764960272599071109 : ℝ) * u ^ 3 + (498136028820216630 : ℝ) * u ^ 4 + (231031713705805356 : ℝ) * u ^ 5 + (80244397525193523 : ℝ) * u ^ 6 + (21510322432200258 : ℝ) * u ^ 7 + (4532765427955167 : ℝ) * u ^ 8 + (758875506900605 : ℝ) * u ^ 9 + (101410343037930 : ℝ) * u ^ 10 + (10809878264265 : ℝ) * u ^ 11 + (913610229000 : ℝ) * u ^ 12 + (60463811388 : ℝ) * u ^ 13 + (3067864005 : ℝ) * u ^ 14 + (115270668 : ℝ) * u ^ 15 + (3023364 : ℝ) * u ^ 16 + (49449 : ℝ) * u ^ 17 + (380 : ℝ) * u ^ 18 := by dsimp [u]; ring
  have hpos_r : 0 < (58700774760690059 : ℝ) + (406979196432667062 : ℝ) * u + (763817764174921302 : ℝ) * u ^ 2 + (764960272599071109 : ℝ) * u ^ 3 + (498136028820216630 : ℝ) * u ^ 4 + (231031713705805356 : ℝ) * u ^ 5 + (80244397525193523 : ℝ) * u ^ 6 + (21510322432200258 : ℝ) * u ^ 7 + (4532765427955167 : ℝ) * u ^ 8 + (758875506900605 : ℝ) * u ^ 9 + (101410343037930 : ℝ) * u ^ 10 + (10809878264265 : ℝ) * u ^ 11 + (913610229000 : ℝ) * u ^ 12 + (60463811388 : ℝ) * u ^ 13 + (3067864005 : ℝ) * u ^ 14 + (115270668 : ℝ) * u ^ 15 + (3023364 : ℝ) * u ^ 16 + (49449 : ℝ) * u ^ 17 + (380 : ℝ) * u ^ 18 := by positivity
  have hp : 0 < (-3584 : ℝ) + (-31616 : ℝ) * x + (-155648 : ℝ) * x ^ 2 + (-497488 : ℝ) * x ^ 3 + (-1062080 : ℝ) * x ^ 4 + (-1532858 : ℝ) * x ^ 5 + (-1513602 : ℝ) * x ^ 6 + (-1090076 : ℝ) * x ^ 7 + (-791792 : ℝ) * x ^ 8 + (-849940 : ℝ) * x ^ 9 + (-902820 : ℝ) * x ^ 10 + (-603605 : ℝ) * x ^ 11 + (-117805 : ℝ) * x ^ 12 + (182066 : ℝ) * x ^ 13 + (200505 : ℝ) * x ^ 14 + (102524 : ℝ) * x ^ 15 + (30411 : ℝ) * x ^ 16 + (5083 : ℝ) * x ^ 17 + (380 : ℝ) * x ^ 18 := by linarith
  positivity

private lemma poly3ray_k5 {x : ℝ} (hxa : (5 / 3 : ℝ) ≤ x) :
    0 < dF3Rat (5) (6 / 5) x := by
  have hx0 : 0 < x := by linarith
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have h2 : (2 + x : ℝ) ≠ 0 := by linarith
  have h3 : (x ^ 2 + x + 1 : ℝ) ≠ 0 := by nlinarith
  have h4 : (x ^ 4 + x ^ 2 + 2 * x + 1 : ℝ) ≠ 0 := by positivity
  have hEq : dF3Rat (5) (6 / 5) x = (x * ((-18528 : ℝ) + (-157776 : ℝ) * x + (-768832 : ℝ) * x ^ 2 + (-2461464 : ℝ) * x ^ 3 + (-5241830 : ℝ) * x ^ 4 + (-7372089 : ℝ) * x ^ 5 + (-6563377 : ℝ) * x ^ 6 + (-3088783 : ℝ) * x ^ 7 + (30426 : ℝ) * x ^ 8 + (829001 : ℝ) * x ^ 9 + (493697 : ℝ) * x ^ 10 + (854258 : ℝ) * x ^ 11 + (1765311 : ℝ) * x ^ 12 + (2030551 : ℝ) * x ^ 13 + (1414000 : ℝ) * x ^ 14 + (626065 : ℝ) * x ^ 15 + (174333 : ℝ) * x ^ 16 + (28237 : ℝ) * x ^ 17 + (2080 : ℝ) * x ^ 18)) / ((720 : ℝ) * (1 + x) ^ 6 * (2 + x) ^ 4 * (x ^ 2 + x + 1) ^ 3 * (x ^ 4 + x ^ 2 + 2 * x + 1)) := by
    unfold dF3Rat dRuhpTay rOfX
    field_simp [hx0.ne', h1, h2, h3, h4]
    ring
  rw [hEq]
  apply div_pos _ (by positivity)
  set u : ℝ := 3 * x - 5
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hray : (387420489 : ℝ) * ((-18528 : ℝ) + (-157776 : ℝ) * x + (-768832 : ℝ) * x ^ 2 + (-2461464 : ℝ) * x ^ 3 + (-5241830 : ℝ) * x ^ 4 + (-7372089 : ℝ) * x ^ 5 + (-6563377 : ℝ) * x ^ 6 + (-3088783 : ℝ) * x ^ 7 + (30426 : ℝ) * x ^ 8 + (829001 : ℝ) * x ^ 9 + (493697 : ℝ) * x ^ 10 + (854258 : ℝ) * x ^ 11 + (1765311 : ℝ) * x ^ 12 + (2030551 : ℝ) * x ^ 13 + (1414000 : ℝ) * x ^ 14 + (626065 : ℝ) * x ^ 15 + (174333 : ℝ) * x ^ 16 + (28237 : ℝ) * x ^ 17 + (2080 : ℝ) * x ^ 18) = (2443835527259739568 : ℝ) + (6984393512726820192 : ℝ) * u + (9185899316240109408 : ℝ) * u ^ 2 + (7468772445969916752 : ℝ) * u ^ 3 + (4227546998242171680 : ℝ) * u ^ 4 + (1772557130917362768 : ℝ) * u ^ 5 + (570914470977539133 : ℝ) * u ^ 6 + (144440957061713184 : ℝ) * u ^ 7 + (29096628913971609 : ℝ) * u ^ 8 + (4701349228713283 : ℝ) * u ^ 9 + (610737711908772 : ℝ) * u ^ 10 + (63642771216111 : ℝ) * u ^ 11 + (5281488430389 : ℝ) * u ^ 12 + (344412563268 : ℝ) * u ^ 13 + (17267741625 : ℝ) * u ^ 14 + (642600915 : ℝ) * u ^ 15 + (16725432 : ℝ) * u ^ 16 + (271911 : ℝ) * u ^ 17 + (2080 : ℝ) * u ^ 18 := by dsimp [u]; ring
  have hpos_r : 0 < (2443835527259739568 : ℝ) + (6984393512726820192 : ℝ) * u + (9185899316240109408 : ℝ) * u ^ 2 + (7468772445969916752 : ℝ) * u ^ 3 + (4227546998242171680 : ℝ) * u ^ 4 + (1772557130917362768 : ℝ) * u ^ 5 + (570914470977539133 : ℝ) * u ^ 6 + (144440957061713184 : ℝ) * u ^ 7 + (29096628913971609 : ℝ) * u ^ 8 + (4701349228713283 : ℝ) * u ^ 9 + (610737711908772 : ℝ) * u ^ 10 + (63642771216111 : ℝ) * u ^ 11 + (5281488430389 : ℝ) * u ^ 12 + (344412563268 : ℝ) * u ^ 13 + (17267741625 : ℝ) * u ^ 14 + (642600915 : ℝ) * u ^ 15 + (16725432 : ℝ) * u ^ 16 + (271911 : ℝ) * u ^ 17 + (2080 : ℝ) * u ^ 18 := by positivity
  have hp : 0 < (-18528 : ℝ) + (-157776 : ℝ) * x + (-768832 : ℝ) * x ^ 2 + (-2461464 : ℝ) * x ^ 3 + (-5241830 : ℝ) * x ^ 4 + (-7372089 : ℝ) * x ^ 5 + (-6563377 : ℝ) * x ^ 6 + (-3088783 : ℝ) * x ^ 7 + (30426 : ℝ) * x ^ 8 + (829001 : ℝ) * x ^ 9 + (493697 : ℝ) * x ^ 10 + (854258 : ℝ) * x ^ 11 + (1765311 : ℝ) * x ^ 12 + (2030551 : ℝ) * x ^ 13 + (1414000 : ℝ) * x ^ 14 + (626065 : ℝ) * x ^ 15 + (174333 : ℝ) * x ^ 16 + (28237 : ℝ) * x ^ 17 + (2080 : ℝ) * x ^ 18 := by linarith
  positivity

private lemma poly3ray_k6 {x : ℝ} (hxa : (5 / 3 : ℝ) ≤ x) :
    0 < dF3Rat (6) (21 / 10) x := by
  have hx0 : 0 < x := by linarith
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have h2 : (2 + x : ℝ) ≠ 0 := by linarith
  have h3 : (x ^ 2 + x + 1 : ℝ) ≠ 0 := by nlinarith
  have h4 : (x ^ 4 + x ^ 2 + 2 * x + 1 : ℝ) ≠ 0 := by positivity
  have hEq : dF3Rat (6) (21 / 10) x = (x * ((-4128 : ℝ) + (-31344 : ℝ) * x + (-150464 : ℝ) * x ^ 2 + (-508200 : ℝ) * x ^ 3 + (-1173730 : ℝ) * x ^ 4 + (-1839735 : ℝ) * x ^ 5 + (-1960943 : ℝ) * x ^ 6 + (-1411325 : ℝ) * x ^ 7 + (-691074 : ℝ) * x ^ 8 + (-270437 : ℝ) * x ^ 9 + (-86429 : ℝ) * x ^ 10 + (120724 : ℝ) * x ^ 11 + (341043 : ℝ) * x ^ 12 + (399089 : ℝ) * x ^ 13 + (279050 : ℝ) * x ^ 14 + (124499 : ℝ) * x ^ 15 + (35085 : ℝ) * x ^ 16 + (5789 : ℝ) * x ^ 17 + (440 : ℝ) * x ^ 18)) / ((120 : ℝ) * (1 + x) ^ 6 * (2 + x) ^ 4 * (x ^ 2 + x + 1) ^ 3 * (x ^ 4 + x ^ 2 + 2 * x + 1)) := by
    unfold dF3Rat dRuhpTay rOfX
    field_simp [hx0.ne', h1, h2, h3, h4]
    ring
  rw [hEq]
  apply div_pos _ (by positivity)
  set u : ℝ := 3 * x - 5
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hray : (387420489 : ℝ) * ((-4128 : ℝ) + (-31344 : ℝ) * x + (-150464 : ℝ) * x ^ 2 + (-508200 : ℝ) * x ^ 3 + (-1173730 : ℝ) * x ^ 4 + (-1839735 : ℝ) * x ^ 5 + (-1960943 : ℝ) * x ^ 6 + (-1411325 : ℝ) * x ^ 7 + (-691074 : ℝ) * x ^ 8 + (-270437 : ℝ) * x ^ 9 + (-86429 : ℝ) * x ^ 10 + (120724 : ℝ) * x ^ 11 + (341043 : ℝ) * x ^ 12 + (399089 : ℝ) * x ^ 13 + (279050 : ℝ) * x ^ 14 + (124499 : ℝ) * x ^ 15 + (35085 : ℝ) * x ^ 16 + (5789 : ℝ) * x ^ 17 + (440 : ℝ) * x ^ 18) = (414164701842131198 : ℝ) + (1266373240226492988 : ℝ) * u + (1731009820686904956 : ℝ) * u ^ 2 + (1440364928066316450 : ℝ) * u ^ 3 + (826980129747424380 : ℝ) * u ^ 4 + (349873299792967080 : ℝ) * u ^ 5 + (113360123369593437 : ℝ) * u ^ 6 + (28802399789340660 : ℝ) * u ^ 7 + (5822060702401929 : ℝ) * u ^ 8 + (943708205768579 : ℝ) * u ^ 9 + (122995507554096 : ℝ) * u ^ 10 + (12862970869983 : ℝ) * u ^ 11 + (1071802496727 : ℝ) * u ^ 12 + (70221021252 : ℝ) * u ^ 13 + (3539703525 : ℝ) * u ^ 14 + (132550473 : ℝ) * u ^ 15 + (3474960 : ℝ) * u ^ 16 + (56967 : ℝ) * u ^ 17 + (440 : ℝ) * u ^ 18 := by dsimp [u]; ring
  have hpos_r : 0 < (414164701842131198 : ℝ) + (1266373240226492988 : ℝ) * u + (1731009820686904956 : ℝ) * u ^ 2 + (1440364928066316450 : ℝ) * u ^ 3 + (826980129747424380 : ℝ) * u ^ 4 + (349873299792967080 : ℝ) * u ^ 5 + (113360123369593437 : ℝ) * u ^ 6 + (28802399789340660 : ℝ) * u ^ 7 + (5822060702401929 : ℝ) * u ^ 8 + (943708205768579 : ℝ) * u ^ 9 + (122995507554096 : ℝ) * u ^ 10 + (12862970869983 : ℝ) * u ^ 11 + (1071802496727 : ℝ) * u ^ 12 + (70221021252 : ℝ) * u ^ 13 + (3539703525 : ℝ) * u ^ 14 + (132550473 : ℝ) * u ^ 15 + (3474960 : ℝ) * u ^ 16 + (56967 : ℝ) * u ^ 17 + (440 : ℝ) * u ^ 18 := by positivity
  have hp : 0 < (-4128 : ℝ) + (-31344 : ℝ) * x + (-150464 : ℝ) * x ^ 2 + (-508200 : ℝ) * x ^ 3 + (-1173730 : ℝ) * x ^ 4 + (-1839735 : ℝ) * x ^ 5 + (-1960943 : ℝ) * x ^ 6 + (-1411325 : ℝ) * x ^ 7 + (-691074 : ℝ) * x ^ 8 + (-270437 : ℝ) * x ^ 9 + (-86429 : ℝ) * x ^ 10 + (120724 : ℝ) * x ^ 11 + (341043 : ℝ) * x ^ 12 + (399089 : ℝ) * x ^ 13 + (279050 : ℝ) * x ^ 14 + (124499 : ℝ) * x ^ 15 + (35085 : ℝ) * x ^ 16 + (5789 : ℝ) * x ^ 17 + (440 : ℝ) * x ^ 18 := by linarith
  positivity

private lemma poly3_mid1 {x : ℝ} (hxa : (5 / 3 : ℝ) ≤ x) (hxb : x ≤ 2) :
    0 < f3MidRat (25 / 24) (4 / 3) (7137 / 10000) (1059 / 1250) (1649 / 1152) (1777 / 2000) x := by
  have hx0 : 0 < x := by linarith
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have h2 : (2 + x : ℝ) ≠ 0 := by linarith
  have h3 : (x ^ 2 + x + 1 : ℝ) ≠ 0 := by nlinarith
  have hEq : f3MidRat (25 / 24) (4 / 3) (7137 / 10000) (1059 / 1250) (1649 / 1152) (1777 / 2000) x = (((15210052128 : ℝ) + (129285443088 : ℝ) * x + (474746047904 : ℝ) * x ^ 2 + (985543742320 : ℝ) * x ^ 3 + (1217989634702 : ℝ) * x ^ 4 + (802622888115 : ℝ) * x ^ 5 + (41041296666 : ℝ) * x ^ 6 + (-392963055280 : ℝ) * x ^ 7 + (-286518981665 : ℝ) * x ^ 8 + (-18664134573 : ℝ) * x ^ 9 + (73440580112 : ℝ) * x ^ 10 + (31166081608 : ℝ) * x ^ 11 + (-2489478379 : ℝ) * x ^ 12 + (-4113774360 : ℝ) * x ^ 13 + (-708480000 : ℝ) * x ^ 14)) / ((3445230000 : ℝ) * (1 + x) ^ 5 * (2 + x) ^ 3 * (x ^ 2 + x + 1) ^ 2) := by
    unfold f3MidRat ruhpTay rOfX
    field_simp [hx0.ne', h1, h2, h3]
    ring
  rw [hEq]
  apply div_pos _ (by positivity)
  set u : ℝ := 3 * x - 5
  set v : ℝ := 2 - x
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have huv : 0 < (1 : ℝ) * u + (3 : ℝ) * v := by dsimp [u, v]; linarith
  have hbern : (1 : ℝ) * ((15210052128 : ℝ) + (129285443088 : ℝ) * x + (474746047904 : ℝ) * x ^ 2 + (985543742320 : ℝ) * x ^ 3 + (1217989634702 : ℝ) * x ^ 4 + (802622888115 : ℝ) * x ^ 5 + (41041296666 : ℝ) * x ^ 6 + (-392963055280 : ℝ) * x ^ 7 + (-286518981665 : ℝ) * x ^ 8 + (-18664134573 : ℝ) * x ^ 9 + (73440580112 : ℝ) * x ^ 10 + (31166081608 : ℝ) * x ^ 11 + (-2489478379 : ℝ) * x ^ 12 + (-4113774360 : ℝ) * x ^ 13 + (-708480000 : ℝ) * x ^ 14) = (44492025035584550502 : ℝ) * v ^ 14 + ((210258557978245129614 : ℝ) * u * v ^ 13 + (460497877008200123942 : ℝ) * u ^ 2 * v ^ 12 + (619504181478650639594 : ℝ) * u ^ 3 * v ^ 11 + (571863380641145224788 : ℝ) * u ^ 4 * v ^ 10 + (383119358138156049693 : ℝ) * u ^ 5 * v ^ 9 + (192058716528706326385 : ℝ) * u ^ 6 * v ^ 8 + (73160588293903598532 : ℝ) * u ^ 7 * v ^ 7 + (21268924203174641549 : ℝ) * u ^ 8 * v ^ 6 + (4692192935644930181 : ℝ) * u ^ 9 * v ^ 5 + (772352205930498476 : ℝ) * u ^ 10 * v ^ 4 + (91821235900992616 : ℝ) * u ^ 11 * v ^ 3 + (7433779540928480 : ℝ) * u ^ 12 * v ^ 2 + (365414770053120 : ℝ) * u ^ 13 * v) + (8177967196928 : ℝ) * u ^ 14 := by dsimp [u, v]; ring
  have hpos_b : 0 < (44492025035584550502 : ℝ) * v ^ 14 + ((210258557978245129614 : ℝ) * u * v ^ 13 + (460497877008200123942 : ℝ) * u ^ 2 * v ^ 12 + (619504181478650639594 : ℝ) * u ^ 3 * v ^ 11 + (571863380641145224788 : ℝ) * u ^ 4 * v ^ 10 + (383119358138156049693 : ℝ) * u ^ 5 * v ^ 9 + (192058716528706326385 : ℝ) * u ^ 6 * v ^ 8 + (73160588293903598532 : ℝ) * u ^ 7 * v ^ 7 + (21268924203174641549 : ℝ) * u ^ 8 * v ^ 6 + (4692192935644930181 : ℝ) * u ^ 9 * v ^ 5 + (772352205930498476 : ℝ) * u ^ 10 * v ^ 4 + (91821235900992616 : ℝ) * u ^ 11 * v ^ 3 + (7433779540928480 : ℝ) * u ^ 12 * v ^ 2 + (365414770053120 : ℝ) * u ^ 13 * v) + (8177967196928 : ℝ) * u ^ 14 := pos_of_endpoints_pos_lin hu hv (by norm_num) (by norm_num) huv (by norm_num) (by norm_num) (by positivity) 14
  have hp : 0 < (15210052128 : ℝ) + (129285443088 : ℝ) * x + (474746047904 : ℝ) * x ^ 2 + (985543742320 : ℝ) * x ^ 3 + (1217989634702 : ℝ) * x ^ 4 + (802622888115 : ℝ) * x ^ 5 + (41041296666 : ℝ) * x ^ 6 + (-392963055280 : ℝ) * x ^ 7 + (-286518981665 : ℝ) * x ^ 8 + (-18664134573 : ℝ) * x ^ 9 + (73440580112 : ℝ) * x ^ 10 + (31166081608 : ℝ) * x ^ 11 + (-2489478379 : ℝ) * x ^ 12 + (-4113774360 : ℝ) * x ^ 13 + (-708480000 : ℝ) * x ^ 14 := by linarith
  exact hp

private lemma poly3_mid2 {x : ℝ} (hxa : (2 : ℝ) ≤ x) (hxb : x ≤ 9 / 4) :
    0 < f3MidRat (4 / 3) (81 / 52) (1059 / 1250) (9391 / 10000) (102313 / 48672) (11321 / 10000) x := by
  have hx0 : 0 < x := by linarith
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have h2 : (2 + x : ℝ) ≠ 0 := by linarith
  have h3 : (x ^ 2 + x + 1 : ℝ) ≠ 0 := by nlinarith
  have hEq : f3MidRat (4 / 3) (81 / 52) (1059 / 1250) (9391 / 10000) (102313 / 48672) (11321 / 10000) x = (((927316367728 : ℝ) + (7882189125688 : ℝ) * x + (29103563401908 : ℝ) * x ^ 2 + (61207410728550 : ℝ) * x ^ 3 + (77871874208184 : ℝ) * x ^ 4 + (55490395022593 : ℝ) * x ^ 5 + (9426172455144 : ℝ) * x ^ 6 + (-20412641165808 : ℝ) * x ^ 7 + (-18170904663969 : ℝ) * x ^ 8 + (-3474423475939 : ℝ) * x ^ 9 + (3133355106818 : ℝ) * x ^ 10 + (1804221569878 : ℝ) * x ^ 11 + (74961741927 : ℝ) * x ^ 12 + (-151770408972 : ℝ) * x ^ 13 + (-29933280000 : ℝ) * x ^ 14)) / ((185711550000 : ℝ) * (1 + x) ^ 5 * (2 + x) ^ 3 * (x ^ 2 + x + 1) ^ 2) := by
    unfold f3MidRat ruhpTay rOfX
    field_simp [hx0.ne', h1, h2, h3]
    ring
  rw [hEq]
  apply div_pos _ (by positivity)
  set u : ℝ := x - 2
  set v : ℝ := 9 - 4 * x
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have huv : 0 < (4 : ℝ) * u + (1 : ℝ) * v := by dsimp [u, v]; linarith
  have hbern : (1 : ℝ) * ((927316367728 : ℝ) + (7882189125688 : ℝ) * x + (29103563401908 : ℝ) * x ^ 2 + (61207410728550 : ℝ) * x ^ 3 + (77871874208184 : ℝ) * x ^ 4 + (55490395022593 : ℝ) * x ^ 5 + (9426172455144 : ℝ) * x ^ 6 + (-20412641165808 : ℝ) * x ^ 7 + (-18170904663969 : ℝ) * x ^ 8 + (-3474423475939 : ℝ) * x ^ 9 + (3133355106818 : ℝ) * x ^ 10 + (1804221569878 : ℝ) * x ^ 11 + (74961741927 : ℝ) * x ^ 12 + (-151770408972 : ℝ) * x ^ 13 + (-29933280000 : ℝ) * x ^ 14) = (681123065964160 : ℝ) * v ^ 14 + ((38679023372607008 : ℝ) * u * v ^ 13 + (1022838839272975784 : ℝ) * u ^ 2 * v ^ 12 + (16700046038772843470 : ℝ) * u ^ 3 * v ^ 11 + (188125884694165339754 : ℝ) * u ^ 4 * v ^ 10 + (1547081108051233097777 : ℝ) * u ^ 5 * v ^ 9 + (9579222886994349069180 : ℝ) * u ^ 6 * v ^ 8 + (45368614097636998075344 : ℝ) * u ^ 7 * v ^ 7 + (165149360678462362031121 : ℝ) * u ^ 8 * v ^ 6 + (459733422243677223341477 : ℝ) * u ^ 9 * v ^ 5 + (963129227346181950404434 : ℝ) * u ^ 10 * v ^ 4 + (1471920671212582895176030 : ℝ) * u ^ 11 * v ^ 3 + (1550510355195160347148887 : ℝ) * u ^ 12 * v ^ 2 + (1007126332551512887485964 : ℝ) * u ^ 13 * v) + (304137515444066049352000 : ℝ) * u ^ 14 := by dsimp [u, v]; ring
  have hpos_b : 0 < (681123065964160 : ℝ) * v ^ 14 + ((38679023372607008 : ℝ) * u * v ^ 13 + (1022838839272975784 : ℝ) * u ^ 2 * v ^ 12 + (16700046038772843470 : ℝ) * u ^ 3 * v ^ 11 + (188125884694165339754 : ℝ) * u ^ 4 * v ^ 10 + (1547081108051233097777 : ℝ) * u ^ 5 * v ^ 9 + (9579222886994349069180 : ℝ) * u ^ 6 * v ^ 8 + (45368614097636998075344 : ℝ) * u ^ 7 * v ^ 7 + (165149360678462362031121 : ℝ) * u ^ 8 * v ^ 6 + (459733422243677223341477 : ℝ) * u ^ 9 * v ^ 5 + (963129227346181950404434 : ℝ) * u ^ 10 * v ^ 4 + (1471920671212582895176030 : ℝ) * u ^ 11 * v ^ 3 + (1550510355195160347148887 : ℝ) * u ^ 12 * v ^ 2 + (1007126332551512887485964 : ℝ) * u ^ 13 * v) + (304137515444066049352000 : ℝ) * u ^ 14 := pos_of_endpoints_pos_lin hu hv (by norm_num) (by norm_num) huv (by norm_num) (by norm_num) (by positivity) 14
  have hp : 0 < (927316367728 : ℝ) + (7882189125688 : ℝ) * x + (29103563401908 : ℝ) * x ^ 2 + (61207410728550 : ℝ) * x ^ 3 + (77871874208184 : ℝ) * x ^ 4 + (55490395022593 : ℝ) * x ^ 5 + (9426172455144 : ℝ) * x ^ 6 + (-20412641165808 : ℝ) * x ^ 7 + (-18170904663969 : ℝ) * x ^ 8 + (-3474423475939 : ℝ) * x ^ 9 + (3133355106818 : ℝ) * x ^ 10 + (1804221569878 : ℝ) * x ^ 11 + (74961741927 : ℝ) * x ^ 12 + (-151770408972 : ℝ) * x ^ 13 + (-29933280000 : ℝ) * x ^ 14 := by linarith
  exact hp

private lemma poly3_mid3 {x : ℝ} (hxa : (9 / 4 : ℝ) ≤ x) (hxb : x ≤ 5 / 2) :
    0 < f3MidRat (81 / 52) (25 / 14) (9391 / 10000) (2049 / 2000) (743989 / 264992) (1337 / 1000) x := by
  have hx0 : 0 < x := by linarith
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have h2 : (2 + x : ℝ) ≠ 0 := by linarith
  have h3 : (x ^ 2 + x + 1 : ℝ) ≠ 0 := by nlinarith
  have hEq : f3MidRat (81 / 52) (25 / 14) (9391 / 10000) (2049 / 2000) (743989 / 264992) (1337 / 1000) x = (((373079319603032 : ℝ) + (3171174216625772 : ℝ) * x + (11750494152738550 : ℝ) * x ^ 2 + (24917644869977285 : ℝ) * x ^ 3 + (32275189772086155 : ℝ) * x ^ 4 + (24052116702954153 : ℝ) * x ^ 5 + (5645517950922597 : ℝ) * x ^ 6 + (-7214264386565938 : ℝ) * x ^ 7 + (-7428904715938034 : ℝ) * x ^ 8 + (-1984795972467683 : ℝ) * x ^ 9 + (893048488980039 : ℝ) * x ^ 10 + (674808908696247 : ℝ) * x ^ 11 + (74774761596085 : ℝ) * x ^ 12 + (-39183176726512 : ℝ) * x ^ 13 + (-9017677760000 : ℝ) * x ^ 14)) / ((68671246860000 : ℝ) * (1 + x) ^ 5 * (2 + x) ^ 3 * (x ^ 2 + x + 1) ^ 2) := by
    unfold f3MidRat ruhpTay rOfX
    field_simp [hx0.ne', h1, h2, h3]
    ring
  rw [hEq]
  apply div_pos _ (by positivity)
  set u : ℝ := 4 * x - 9
  set v : ℝ := 5 - 2 * x
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have huv : 0 < (2 : ℝ) * u + (4 : ℝ) * v := by dsimp [u, v]; linarith
  have hbern : (4096 : ℝ) * ((373079319603032 : ℝ) + (3171174216625772 : ℝ) * x + (11750494152738550 : ℝ) * x ^ 2 + (24917644869977285 : ℝ) * x ^ 3 + (32275189772086155 : ℝ) * x ^ 4 + (24052116702954153 : ℝ) * x ^ 5 + (5645517950922597 : ℝ) * x ^ 6 + (-7214264386565938 : ℝ) * x ^ 7 + (-7428904715938034 : ℝ) * x ^ 8 + (-1984795972467683 : ℝ) * x ^ 9 + (893048488980039 : ℝ) * x ^ 10 + (674808908696247 : ℝ) * x ^ 11 + (74774761596085 : ℝ) * x ^ 12 + (-39183176726512 : ℝ) * x ^ 13 + (-9017677760000 : ℝ) * x ^ 14) = (27046160241336462299914772 : ℝ) * v ^ 14 + ((210657447083846506681274964 : ℝ) * u * v ^ 13 + (764945618874862649473671569 : ℝ) * u ^ 2 * v ^ 12 + (1714765304854620356068905446 : ℝ) * u ^ 3 * v ^ 11 + (2648736968881939383408102616 : ℝ) * u ^ 4 * v ^ 10 + (2979985304798524926497753606 : ℝ) * u ^ 5 * v ^ 9 + (2516492715913964720722535181 : ℝ) * u ^ 6 * v ^ 8 + (1619449426368103521900952636 : ℝ) * u ^ 7 * v ^ 7 + (797680927286530774973733996 : ℝ) * u ^ 8 * v ^ 6 + (299147943686001284585465664 : ℝ) * u ^ 9 * v ^ 5 + (84052337643364315077312219 : ℝ) * u ^ 10 * v ^ 4 + (17152773671987045215294782 : ℝ) * u ^ 11 * v ^ 3 + (2402784780423596991381672 : ℝ) * u ^ 12 * v ^ 2 + (206767847040944205068550 : ℝ) * u ^ 13 * v) + (8245359068523783278727 : ℝ) * u ^ 14 := by dsimp [u, v]; ring
  have hpos_b : 0 < (27046160241336462299914772 : ℝ) * v ^ 14 + ((210657447083846506681274964 : ℝ) * u * v ^ 13 + (764945618874862649473671569 : ℝ) * u ^ 2 * v ^ 12 + (1714765304854620356068905446 : ℝ) * u ^ 3 * v ^ 11 + (2648736968881939383408102616 : ℝ) * u ^ 4 * v ^ 10 + (2979985304798524926497753606 : ℝ) * u ^ 5 * v ^ 9 + (2516492715913964720722535181 : ℝ) * u ^ 6 * v ^ 8 + (1619449426368103521900952636 : ℝ) * u ^ 7 * v ^ 7 + (797680927286530774973733996 : ℝ) * u ^ 8 * v ^ 6 + (299147943686001284585465664 : ℝ) * u ^ 9 * v ^ 5 + (84052337643364315077312219 : ℝ) * u ^ 10 * v ^ 4 + (17152773671987045215294782 : ℝ) * u ^ 11 * v ^ 3 + (2402784780423596991381672 : ℝ) * u ^ 12 * v ^ 2 + (206767847040944205068550 : ℝ) * u ^ 13 * v) + (8245359068523783278727 : ℝ) * u ^ 14 := pos_of_endpoints_pos_lin hu hv (by norm_num) (by norm_num) huv (by norm_num) (by norm_num) (by positivity) 14
  have hp : 0 < (373079319603032 : ℝ) + (3171174216625772 : ℝ) * x + (11750494152738550 : ℝ) * x ^ 2 + (24917644869977285 : ℝ) * x ^ 3 + (32275189772086155 : ℝ) * x ^ 4 + (24052116702954153 : ℝ) * x ^ 5 + (5645517950922597 : ℝ) * x ^ 6 + (-7214264386565938 : ℝ) * x ^ 7 + (-7428904715938034 : ℝ) * x ^ 8 + (-1984795972467683 : ℝ) * x ^ 9 + (893048488980039 : ℝ) * x ^ 10 + (674808908696247 : ℝ) * x ^ 11 + (74774761596085 : ℝ) * x ^ 12 + (-39183176726512 : ℝ) * x ^ 13 + (-9017677760000 : ℝ) * x ^ 14 := by linarith
  exact hp

/-! ### Section 4: Exact Rational Endpoint Certifications & Master Scalar Theorems (`k ≥ 3`) -/

lemma xOfR_lambda_mem : (5 / 3 : ℝ) < xOfR (21 / 20) ∧ xOfR (21 / 20) < 42 / 25 := by
  constructor
  · have h1 : xOfR (rOfX (5 / 3)) = 5 / 3 := xOfR_rOfX (by norm_num)
    rw [← h1]
    apply xOfR_strictMonoOn (by unfold rOfX; norm_num) (by norm_num)
    unfold rOfX; norm_num
  · have h2 : xOfR (rOfX (42 / 25)) = 42 / 25 := xOfR_rOfX (by norm_num)
    rw [← h2]
    apply xOfR_strictMonoOn (by norm_num) (by unfold rOfX; norm_num)
    unfold rOfX; norm_num

/-- Exact rational upper bound `ruhpTay (x(21/20)) < ruhpTay (42/25) < 1817/10000`. -/
lemma ruhpTay_at_lambda_lt : ruhpTay (xOfR (21 / 20)) < 1817 / 10000 := by
  have hmono := ruhpTay_strictMono_ge_one (show (1 : ℝ) ≤ xOfR (21 / 20) by linarith [xOfR_lambda_mem.1])
    (by norm_num : (1 : ℝ) ≤ 42 / 25) xOfR_lambda_mem.2
  have heval : ruhpTay (42 / 25) < 1817 / 10000 := by
    rw [ruhpTay_eq_rat (by norm_num)]
    norm_num
  linarith

/-- Exact rational upper bound `ruhpTay (5/2) < 2978/10000`. -/
lemma ruhpTay_at_five_halves_lt : ruhpTay (5 / 2) < 2978 / 10000 := by
  rw [ruhpTay_eq_rat (by norm_num)]
  norm_num

/-- Auxiliary Piece-3 lower-bound function `F_3(k, α; x)` on `r ≥ 21/20`. -/
noncomputable def F3_fn (k α x : ℝ) : ℝ :=
  (k / 2) * (591 / 2000 + (14 / 9 : ℝ) * Real.log ((1 + rOfX x) / (41 / 20)) +
    (647 / 360 : ℝ) * (1 / (1 + rOfX x) - 20 / 41)) -
  α * ruhpTay x -
  (1 / 2 : ℝ) * Real.log (1 + rOfX x ^ 2)

lemma hasDerivAt_F3_fn {k α x : ℝ} (hx : 0 < x) :
    HasDerivAt (F3_fn k α) (dF3Rat k α x) x := by
  unfold F3_fn
  have h1x : (1 + x : ℝ) ≠ 0 := by linarith
  have hr : 0 < rOfX x := by unfold rOfX; positivity
  have h1r : 0 < 1 + rOfX x := by linarith
  have h1r2 : 0 < 1 + rOfX x ^ 2 := by positivity
  have hdr : HasDerivAt rOfX (x * (x + 2) / (1 + x) ^ 2) x := by
    unfold rOfX
    have hnum : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    convert hnum.div ((hasDerivAt_id x).const_add 1) h1x using 1
    dsimp [id]; ring
  have hlog1 : HasDerivAt (fun t => Real.log ((1 + rOfX t) / (41 / 20)))
      ((1 / (1 + rOfX x)) * (x * (x + 2) / (1 + x) ^ 2)) x := by
    have hq : HasDerivAt (fun t => (1 + rOfX t) / (41 / 20))
        ((x * (x + 2) / (1 + x) ^ 2) / (41 / 20)) x :=
      (hdr.const_add 1).div_const (41 / 20 : ℝ)
    convert hq.log (by positivity) using 1
    field_simp [h1r.ne']
  have hinv1 : HasDerivAt (fun t => 1 / (1 + rOfX t) - 20 / 41)
      ((-1 / (1 + rOfX x) ^ 2) * (x * (x + 2) / (1 + x) ^ 2)) x := by
    have hfun : (fun t : ℝ => 1 / (1 + rOfX t)) = (fun t => (1 + rOfX t)⁻¹) := funext fun t => one_div _
    have h1 : HasDerivAt (fun t => 1 / (1 + rOfX t))
        ((-(x * (x + 2) / (1 + x) ^ 2)) / (1 + rOfX x) ^ 2) x := by
      rw [hfun]
      exact (hdr.const_add 1).inv h1r.ne'
    convert h1.sub_const (20 / 41 : ℝ) using 1; ring
  have hlog2 : HasDerivAt (fun t => Real.log (1 + rOfX t ^ 2))
      ((2 * rOfX x * (x * (x + 2) / (1 + x) ^ 2)) / (1 + rOfX x ^ 2)) x := by
    have hsq : HasDerivAt (fun t => 1 + rOfX t ^ 2) (2 * rOfX x * (x * (x + 2) / (1 + x) ^ 2)) x := by
      convert (hdr.pow 2).const_add 1 using 1; ring
    exact hsq.log h1r2.ne'
  have hpart1 := (((hlog1.const_mul (14 / 9 : ℝ)).const_add (591 / 2000 : ℝ)).add
      (hinv1.const_mul (647 / 360 : ℝ))).const_mul (k / 2)
  have hpart2 := (hasDerivAt_ruhpTay hx).const_mul α
  have hpart3 := hlog2.const_mul (1 / 2 : ℝ)
  convert (hpart1.sub hpart2).sub hpart3 using 1
  unfold dF3Rat
  ring

/-- Endpoint certification #1: `F_4(x(21/20)) > 0`. -/
theorem endpoint_k4_pos : 0 < F3_fn 4 (5 / 6) (xOfR (21 / 20)) := by
  unfold F3_fn
  rw [rOfX_xOfR (by norm_num)]
  have h1 : (1 + (21 / 20 : ℝ)) / (41 / 20) = 1 := by norm_num
  have h2 : 1 / (1 + (21 / 20 : ℝ)) - 20 / 41 = 0 := by norm_num
  have h3 : 1 + (21 / 20 : ℝ) ^ 2 = 841 / 400 := by norm_num
  rw [h1, Real.log_one, h2, h3]
  linarith [ruhpTay_at_lambda_lt, log_841_400_lt]

/-- Endpoint certification #2: `F_5(x(21/20)) > 0`. -/
theorem endpoint_k5_pos : 0 < F3_fn 5 (6 / 5) (xOfR (21 / 20)) := by
  unfold F3_fn
  rw [rOfX_xOfR (by norm_num)]
  have h1 : (1 + (21 / 20 : ℝ)) / (41 / 20) = 1 := by norm_num
  have h2 : 1 / (1 + (21 / 20 : ℝ)) - 20 / 41 = 0 := by norm_num
  have h3 : 1 + (21 / 20 : ℝ) ^ 2 = 841 / 400 := by norm_num
  rw [h1, Real.log_one, h2, h3]
  linarith [ruhpTay_at_lambda_lt, log_841_400_lt]

/-- Endpoint certification #3: `F_6(x(21/20)) > 0`. -/
theorem endpoint_k6_pos : 0 < F3_fn 6 (21 / 10) (xOfR (21 / 20)) := by
  unfold F3_fn
  rw [rOfX_xOfR (by norm_num)]
  have h1 : (1 + (21 / 20 : ℝ)) / (41 / 20) = 1 := by norm_num
  have h2 : 1 / (1 + (21 / 20 : ℝ)) - 20 / 41 = 0 := by norm_num
  have h3 : 1 + (21 / 20 : ℝ) ^ 2 = 841 / 400 := by norm_num
  rw [h1, Real.log_one, h2, h3]
  linarith [ruhpTay_at_lambda_lt, log_841_400_lt]

/-- Endpoint certification #4: `F_3(5/2) > 0`. -/
theorem endpoint_k3_pos : 0 < F3_fn 3 (29 / 100) (5 / 2) := by
  unfold F3_fn rOfX
  have h1 : (1 + (5 / 2 : ℝ) ^ 2 / (1 + 5 / 2)) / (41 / 20) = (39 / 14 : ℝ) / (41 / 20) := by norm_num
  have h2 : 1 / (1 + (5 / 2 : ℝ) ^ 2 / (1 + 5 / 2)) - 20 / 41 = 14 / 39 - 20 / 41 := by norm_num
  have h3 : 1 + ((5 / 2 : ℝ) ^ 2 / (1 + 5 / 2)) ^ 2 = 821 / 196 := by norm_num
  rw [h1, Real.log_div (by norm_num) (by norm_num), h2, h3]
  linarith [ruhpTay_at_five_halves_lt, log_39_14_gt, log_41_20_lt, log_821_196_lt]

/-- Helper connecting the tangent-line lower bound from Pillar 1 to `(k/2) g(r) - α r u h'(x; u)`. -/
private lemma scalar_gap_of_alpha {k : ℕ} {c α r : ℝ} (hr : 0 < r)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hα : (k : ℝ) * Real.log (1 / c) ≤ α)
    (hmain : (1 / 2 : ℝ) * Real.log (1 + r ^ 2) <
      ((k : ℝ) / 2) * g_fn r - α * (r * uOfR r * hDeriv (xOfR r) (uOfR r))) :
    (1 / 2 : ℝ) * Real.log (1 + r ^ 2) <
      (k : ℝ) * h_fn (uOfR r + c * r * uOfR r) (uOfR r) := by
  have htan := pillar1_tangent_lower_bound hr hc0 hc1
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hmul := mul_le_mul_of_nonneg_left htan hk_nn
  have hru_pos : 0 < r * uOfR r * hDeriv (xOfR r) (uOfR r) := by
    have hu0 : 0 < uOfR r := uOfR_pos hr
    have hu1 : uOfR r < 1 := uOfR_lt_one (le_of_lt hr)
    have hx0 : 0 < xOfR r := xOfR_pos hr
    have hux : uOfR r < xOfR r := by
      have := xOfR_eq_u_add_ru (le_of_lt hr)
      have : 0 < r * uOfR r := mul_pos hr hu0
      linarith
    exact mul_pos (mul_pos hr hu0) (hDeriv_pos hx0 hu0 hu1 hux)
  have hα_mul : (k : ℝ) * Real.log (1 / c) * (r * uOfR r * hDeriv (xOfR r) (uOfR r)) ≤
      α * (r * uOfR r * hDeriv (xOfR r) (uOfR r)) :=
    mul_le_mul_of_nonneg_right hα (le_of_lt hru_pos)
  nlinarith

/-- Helper proving `(1/2) log(1 + r^2) < (k/2) g(r) - α r u h'(x; u)` on `0 < r ≤ 21/20`
    from Pieces 1A, 1B, 2A, 2B. -/
private lemma pieces12_bound {k : ℕ} {α r : ℝ} (hr0 : 0 < r) (hrlam : r ≤ 21 / 20)
    (hα_pos : 0 < α)
    (h1A : ∀ {x : ℝ}, 0 < x → x ≤ 1 / 2 →
      0 < ((k : ℝ) / 2) * (9 / 10) * (rOfX x / (1 + rOfX x)) ^ 2 - α * ruhpEb0 x - rhsTay x)
    (h1B : ∀ {x : ℝ}, (1 / 2 : ℝ) ≤ x → x ≤ 1 →
      0 < ((k : ℝ) / 2) * (9 / 10) * (rOfX x / (1 + rOfX x)) ^ 2 - α * ruhpTay x - rhsTay x)
    (h2A : ∀ {x : ℝ}, (1 : ℝ) ≤ x → x ≤ 4 / 3 →
      0 < ((k : ℝ) / 2) * ((7 / 20) * rOfX x - 51 / 700) - α * ruhpTay x - rhsTanHalf x)
    (h2B : ∀ {x : ℝ}, (4 / 3 : ℝ) ≤ x → x ≤ 42 / 25 →
      0 < ((k : ℝ) / 2) * ((7 / 20) * rOfX x - 51 / 700) - α * ruhpTay x - rhsTanOne x) :
    (1 / 2 : ℝ) * Real.log (1 + r ^ 2) <
      ((k : ℝ) / 2) * g_fn r - α * (r * uOfR r * hDeriv (xOfR r) (uOfR r)) := by
  set x := xOfR r
  have hx0 : 0 < x := xOfR_pos hr0
  have hrx : rOfX x = r := rOfX_xOfR (le_of_lt hr0)
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  by_cases hx_half : x ≤ 1 / 2
  · have hr_half : r ≤ 1 / 2 := by
      rw [← hrx]; calc rOfX x ≤ rOfX (1 / 2) := rOfX_strictMonoOn.monotoneOn (le_of_lt hx0) (by norm_num) hx_half
        _ ≤ 1 / 2 := by unfold rOfX; norm_num
    have hg := zhang_C2 hr0 hr_half
    have hru := ru_hDeriv_lt_ruhpEb0 hx0
    rw [hrx] at hru
    have hrhs : (1 / 2 : ℝ) * Real.log (1 + r ^ 2) < rhsTay x := by
      unfold rhsTay; rw [hrx]; linarith [log_one_add_lt_cubic (y := r ^ 2) (sq_pos_of_pos hr0)]
    have hp := h1A hx0 hx_half; rw [hrx] at hp
    have h1 := mul_lt_mul_of_pos_left hru hα_pos
    have h2 : ((k : ℝ) / 2) * ((9 / 10 : ℝ) * (r / (1 + r)) ^ 2) ≤ ((k : ℝ) / 2) * g_fn r :=
      mul_le_mul_of_nonneg_left (le_of_lt hg) (by positivity)
    nlinarith
  · push_neg at hx_half
    by_cases hx1 : x ≤ 1
    · have hr_half : r ≤ 1 / 2 := by
        rw [← hrx]; calc rOfX x ≤ rOfX 1 := rOfX_strictMonoOn.monotoneOn (le_of_lt hx0) (mem_Ici.mpr zero_le_one) hx1
          _ = 1 / 2 := by unfold rOfX; norm_num
      have hg := zhang_C2 hr0 hr_half
      have hru := ru_hDeriv_lt_ruhpTay hx0
      rw [hrx] at hru
      have hrhs : (1 / 2 : ℝ) * Real.log (1 + r ^ 2) < rhsTay x := by
        unfold rhsTay; rw [hrx]; linarith [log_one_add_lt_cubic (y := r ^ 2) (sq_pos_of_pos hr0)]
      have hp := h1B (le_of_lt hx_half) hx1; rw [hrx] at hp
      have h1 := mul_lt_mul_of_pos_left hru hα_pos
      have h2 : ((k : ℝ) / 2) * ((9 / 10 : ℝ) * (r / (1 + r)) ^ 2) ≤ ((k : ℝ) / 2) * g_fn r :=
        mul_le_mul_of_nonneg_left (le_of_lt hg) (by positivity)
      nlinarith
    · push_neg at hx1
      have hr_ge : 1 / 2 ≤ r := by
        rw [← hrx]; calc (1 / 2 : ℝ) = rOfX 1 := by unfold rOfX; norm_num
          _ ≤ rOfX x := rOfX_strictMonoOn.monotoneOn (mem_Ici.mpr zero_le_one) (le_of_lt hx0) (le_of_lt hx1)
      have hg := zhang_C16 hr_ge hrlam
      have hru := ru_hDeriv_lt_ruhpTay hx0
      rw [hrx] at hru
      have h1 := mul_lt_mul_of_pos_left hru hα_pos
      have h2 : ((k : ℝ) / 2) * ((7 / 20 : ℝ) * r - 51 / 700) ≤ ((k : ℝ) / 2) * g_fn r :=
        mul_le_mul_of_nonneg_left (le_of_lt hg) (by positivity)
      by_cases hx43 : x ≤ 4 / 3
      · have hrhs : (1 / 2 : ℝ) * Real.log (1 + r ^ 2) < rhsTanHalf x := by
          unfold rhsTanHalf; rw [hrx]
          have ht := log_one_add_le_tangent (y := r ^ 2) (y₀ := (1 / 2 : ℝ)) (by linarith [sq_nonneg r]) (by norm_num)
          have hrew : (1 + (1 / 2 : ℝ)) = 3 / 2 := by norm_num
          rw [hrew] at ht
          have hlog := log_three_halves_lt
          linarith
        have hp := h2A (le_of_lt hx1) hx43; rw [hrx] at hp
        linarith
      · push_neg at hx43
        have hx42 : x ≤ 42 / 25 := by
          have := xOfR_strictMonoOn.monotoneOn (le_of_lt hr0) (by norm_num) hrlam
          linarith [xOfR_lambda_mem.2]
        have hrhs : (1 / 2 : ℝ) * Real.log (1 + r ^ 2) < rhsTanOne x := by
          unfold rhsTanOne; rw [hrx]
          have ht := log_one_add_le_tangent (y := r ^ 2) (y₀ := (1 : ℝ)) (by linarith [sq_nonneg r]) (by norm_num)
          have hrew : (1 + (1 : ℝ)) = 2 := by norm_num
          rw [hrew] at ht
          have hlog := log_two_lt
          linarith
        have hp := h2B (le_of_lt hx43) hx42; rw [hrx] at hp
        linarith

/-- Helper proving `(1/2) log(1 + r^2) < (k/2) g(r) - α r u h'(x; u)` on `x ≥ x₀` (with `r ≥ 21/20`)
    from `F3_fn k α x₀ > 0` and `dF3Rat k α > 0` on `[x₀, ∞)`. -/
private lemma piece3_ray_bound {k : ℕ} {α x₀ r : ℝ} (hrlam : 21 / 20 ≤ r)
    (hx₀_pos : 0 < x₀) (hx_ge : x₀ ≤ xOfR r) (hα_pos : 0 < α)
    (hend : 0 < F3_fn k α x₀)
    (hray : ∀ {x : ℝ}, x₀ ≤ x → 0 < dF3Rat k α x) :
    (1 / 2 : ℝ) * Real.log (1 + r ^ 2) <
      ((k : ℝ) / 2) * g_fn r - α * (r * uOfR r * hDeriv (xOfR r) (uOfR r)) := by
  set x := xOfR r
  have hr0 : 0 < r := by linarith
  have hx0 : 0 < x := xOfR_pos hr0
  have hrx : rOfX x = r := rOfX_xOfR (le_of_lt hr0)
  have hmono : MonotoneOn (F3_fn k α) (Ici x₀) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici x₀)
    · exact fun y hy => (hasDerivAt_F3_fn (by linarith [mem_Ici.mp hy])).continuousAt.continuousWithinAt
    · intro y hy; rw [interior_Ici] at hy
      exact (hasDerivAt_F3_fn (by linarith [mem_Ioi.mp hy])).differentiableAt.differentiableWithinAt
    · intro y hy; rw [interior_Ici] at hy
      rw [(hasDerivAt_F3_fn (by linarith [mem_Ioi.mp hy])).deriv]
      exact le_of_lt (hray (le_of_lt (mem_Ioi.mp hy)))
  have hF_pos : 0 < F3_fn k α x := lt_of_lt_of_le hend (hmono self_mem_Ici hx_ge hx_ge)
  unfold F3_fn at hF_pos
  rw [hrx] at hF_pos
  have hg := zhang_C4_integrated hrlam
  have hru := ru_hDeriv_lt_ruhpTay hx0
  rw [hrx] at hru
  have h1 := mul_lt_mul_of_pos_left hru hα_pos
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h2 : ((k : ℝ) / 2) * (591 / 2000 + (14 / 9 : ℝ) * Real.log ((1 + r) / (41 / 20)) +
      (647 / 360 : ℝ) * (1 / (1 + r) - 20 / 41)) ≤ ((k : ℝ) / 2) * g_fn r :=
    mul_le_mul_of_nonneg_left (le_of_lt hg) (by positivity)
  linarith

/-- **Regime `k = 4` Master Scalar Inequality:** For ALL `r > 0`,
    `(1/2) log(1 + r^2) < 4 * h(u(r) + γ_4 r u(r); u(r))`. -/
theorem scalar_gap_k4 {r : ℝ} (hr : 0 < r) :
    (1 / 2 : ℝ) * Real.log (1 + r ^ 2) <
      (4 : ℝ) * h_fn (uOfR r + gammaStar 4 * r * uOfR r) (uOfR r) := by
  have hc0 : 0 < gammaStar 4 := gammaStar_pos (by omega)
  have hc1 : gammaStar 4 ≤ 1 := gammaStar_le_one (by omega)
  have hα : ((4 : ℕ) : ℝ) * Real.log (1 / gammaStar 4) ≤ 5 / 6 := by
    have hg4 : 1 / gammaStar 4 = Real.sqrt (3 / 2) := by
      unfold gammaStar gamma_k
      norm_num
    rw [hg4, Real.log_sqrt (by norm_num)]
    norm_num
    linarith [two_mul_log_three_halves_lt]
  apply scalar_gap_of_alpha (k := 4) hr hc0 hc1 hα
  by_cases hlam : r ≤ 21 / 20
  · exact pieces12_bound hr hlam (by norm_num)
      (fun hx0 hx1 => poly1A_k4 hx0 hx1) (fun hxa hxb => poly1B_k4 hxa hxb)
      (fun hxa hxb => poly2A_k4 hxa hxb) (fun hxa hxb => poly2B_k4 hxa hxb)
  · push_neg at hlam
    exact piece3_ray_bound (le_of_lt hlam) (xOfR_pos (by norm_num))
      (xOfR_strictMonoOn.monotoneOn (by norm_num) (le_of_lt hr) (le_of_lt hlam))
      (by norm_num) endpoint_k4_pos
      (fun hx => poly3ray_k4 (by linarith [xOfR_lambda_mem.1]))

/-- **Regime `k = 5` Master Scalar Inequality:** For ALL `r > 0`,
    `(1/2) log(1 + r^2) < 5 * h(u(r) + γ_5 r u(r); u(r))`. -/
theorem scalar_gap_k5 {r : ℝ} (hr : 0 < r) :
    (1 / 2 : ℝ) * Real.log (1 + r ^ 2) <
      (5 : ℝ) * h_fn (uOfR r + gammaStar 5 * r * uOfR r) (uOfR r) := by
  have hc0 : 0 < gammaStar 5 := gammaStar_pos (by omega)
  have hc1 : gammaStar 5 ≤ 1 := gammaStar_le_one (by omega)
  have hα : ((5 : ℕ) : ℝ) * Real.log (1 / gammaStar 5) ≤ 6 / 5 := by
    have hg5 : 1 / gammaStar 5 = Real.sqrt (8 / 5) := by
      unfold gammaStar gamma_k
      norm_num
    rw [hg5, Real.log_sqrt (by norm_num)]
    norm_num
    linarith [five_halves_mul_log_eight_fifths_lt]
  apply scalar_gap_of_alpha (k := 5) hr hc0 hc1 hα
  by_cases hlam : r ≤ 21 / 20
  · exact pieces12_bound hr hlam (by norm_num)
      (fun hx0 hx1 => poly1A_k5 hx0 hx1) (fun hxa hxb => poly1B_k5 hxa hxb)
      (fun hxa hxb => poly2A_k5 hxa hxb) (fun hxa hxb => poly2B_k5 hxa hxb)
  · push_neg at hlam
    exact piece3_ray_bound (le_of_lt hlam) (xOfR_pos (by norm_num))
      (xOfR_strictMonoOn.monotoneOn (by norm_num) (le_of_lt hr) (le_of_lt hlam))
      (by norm_num) endpoint_k5_pos
      (fun hx => poly3ray_k5 (by linarith [xOfR_lambda_mem.1]))

/-- **Regime `k = 6` (`c = 1 / √2`) Master Scalar Inequality:** For ALL `r > 0`,
    `(1/2) log(1 + r^2) < 6 * h(u(r) + (1 / √2) r u(r); u(r))`. -/
theorem scalar_gap_k6_inv_sqrt2 {r : ℝ} (hr : 0 < r) :
    (1 / 2 : ℝ) * Real.log (1 + r ^ 2) <
      (6 : ℝ) * h_fn (uOfR r + (1 / Real.sqrt 2) * r * uOfR r) (uOfR r) := by
  have hc0 : 0 < 1 / Real.sqrt 2 := by positivity
  have hc1 : 1 / Real.sqrt 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    simp
  have hα : ((6 : ℕ) : ℝ) * Real.log (1 / (1 / Real.sqrt 2)) ≤ 21 / 10 := by
    rw [one_div_one_div, Real.log_sqrt (by norm_num)]
    norm_num
    linarith [three_mul_log_two_lt]
  apply scalar_gap_of_alpha (k := 6) hr hc0 hc1 hα
  by_cases hlam : r ≤ 21 / 20
  · exact pieces12_bound hr hlam (by norm_num)
      (fun hx0 hx1 => poly1A_k6 hx0 hx1) (fun hxa hxb => poly1B_k6 hxa hxb)
      (fun hxa hxb => poly2A_k6 hxa hxb) (fun hxa hxb => poly2B_k6 hxa hxb)
  · push_neg at hlam
    exact piece3_ray_bound (le_of_lt hlam) (xOfR_pos (by norm_num))
      (xOfR_strictMonoOn.monotoneOn (by norm_num) (le_of_lt hr) (le_of_lt hlam))
      (by norm_num) endpoint_k6_pos
      (fun hx => poly3ray_k6 (by linarith [xOfR_lambda_mem.1]))

/-- **Regime `k ≥ 6` Master Scalar Inequality** (explicitly using `h(u + (1/√2) r u; u) > 0`
    from `scalar_gap_k6_inv_sqrt2`). -/
theorem scalar_gap_kge6 {k : ℕ} (hk : 6 ≤ k) {r : ℝ} (hr : 0 < r) :
    (1 / 2 : ℝ) * Real.log (1 + r ^ 2) <
      (k : ℝ) * h_fn (uOfR r + gammaStar k * r * uOfR r) (uOfR r) := by
  have h6 := scalar_gap_k6_inv_sqrt2 hr
  have hlog_pos : 0 < (1 / 2 : ℝ) * Real.log (1 + r ^ 2) := by
    have : 1 < 1 + r ^ 2 := by nlinarith
    exact mul_pos (by norm_num) (Real.log_pos this)
  have hh_pos : 0 < h_fn (uOfR r + (1 / Real.sqrt 2) * r * uOfR r) (uOfR r) := by linarith
  have hgam_ge : 1 / Real.sqrt 2 ≤ gammaStar k := by
    unfold gammaStar gamma_k
    rw [if_neg (by omega), if_neg (by omega)]
    rw [one_div, ← Real.sqrt_inv]
    apply Real.sqrt_le_sqrt
    have hk' : (6 : ℝ) ≤ k := by exact_mod_cast hk
    rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hmono : h_fn (uOfR r + (1 / Real.sqrt 2) * r * uOfR r) (uOfR r) ≤
      h_fn (uOfR r + gammaStar k * r * uOfR r) (uOfR r) := by
    have hu0 : 0 < uOfR r := uOfR_pos hr
    have hu1 : uOfR r < 1 := uOfR_lt_one (le_of_lt hr)
    have hru : 0 < r * uOfR r := mul_pos hr hu0
    have ht1 : 0 < (1 / Real.sqrt 2) * r * uOfR r := by positivity
    have hle : (1 / Real.sqrt 2) * r * uOfR r ≤ gammaStar k * r * uOfR r := by
      have := mul_le_mul_of_nonneg_right hgam_ge (le_of_lt hru)
      linarith
    exact pillar1_mono_add hu0 hu1 ht1 hle
  have hk6 : (6 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

/-- **Regime `k = 3` Master Scalar Inequality:** For ALL `r > 0`,
    `(1/2) log(1 + r^2) < 3 * h(u(r) + γ_3^* r u(r); u(r))`. -/
theorem scalar_gap_k3 {r : ℝ} (hr : 0 < r) :
    (1 / 2 : ℝ) * Real.log (1 + r ^ 2) <
      (3 : ℝ) * h_fn (uOfR r + gammaStar 3 * r * uOfR r) (uOfR r) := by
  have hc0 : 0 < gammaStar 3 := gammaStar_pos (by omega)
  have hc1 : gammaStar 3 ≤ 1 := gammaStar_le_one (by omega)
  have hα : ((3 : ℕ) : ℝ) * Real.log (1 / gammaStar 3) ≤ 29 / 100 := by
    have hg3 : 1 / gammaStar 3 = (4 / 3 : ℝ) ^ (1 / 3 : ℝ) := by
      unfold gammaStar gamma3_sharp
      norm_num
      rw [one_div, ← Real.inv_rpow (by norm_num)]
      norm_num
    rw [hg3, Real.log_rpow (by norm_num)]
    norm_num
    linarith [log_four_thirds_lt]
  apply scalar_gap_of_alpha (k := 3) hr hc0 hc1 hα
  by_cases hlam : r ≤ 21 / 20
  · exact pieces12_bound hr hlam (by norm_num)
      (fun hx0 hx1 => poly1A_k3 hx0 hx1) (fun hxa hxb => poly1B_k3 hxa hxb)
      (fun hxa hxb => poly2A_k3 hxa hxb) (fun hxa hxb => poly2B_k3 hxa hxb)
  · push_neg at hlam
    set x := xOfR r
    have hx0 : 0 < x := xOfR_pos hr
    have hrx : rOfX x = r := rOfX_xOfR (le_of_lt hr)
    have hx_gt53 : 5 / 3 < x := lt_trans xOfR_lambda_mem.1
      (xOfR_strictMonoOn (by norm_num) (le_of_lt hr) hlam)
    by_cases hx52 : 5 / 2 ≤ x
    · exact piece3_ray_bound (le_of_lt hlam) (by norm_num) hx52 (by norm_num) endpoint_k3_pos
        (fun hx => poly3ray_k3 hx)
    · push_neg at hx52
      -- Compact middle subintervals `[5/3, 2]`, `[2, 9/4]`, `[9/4, 5/2]`
      have hmid_helper : ∀ (xa xb ra rb la lb ym lym : ℝ),
          xa ≤ x → x ≤ xb → 0 < xa → xa < xb →
          rOfX xa = ra → rOfX xb = rb → ra < rb →
          la < Real.log (1 + ra) → lb < Real.log (1 + rb) →
          Real.log (1 + ym) < lym → 0 < ym →
          0 < f3MidRat ra rb la lb ym lym x →
          (1 / 2 : ℝ) * Real.log (1 + r ^ 2) <
            ((3 : ℝ) / 2) * g_fn r - (29 / 100 : ℝ) * (r * uOfR r * hDeriv x (uOfR r)) := by
        intro xa xb ra rb la lb ym lym hxa hxb hxa0 hxab hra hrb hrab hla hlb hlym hym0 hpoly
        have hrar : ra ≤ r := by
          rw [← hra, ← hrx]; exact rOfX_strictMonoOn.monotoneOn (le_of_lt hxa0) (le_of_lt hx0) hxa
        have hrrb : r ≤ rb := by
          rw [← hrb, ← hrx]; exact rOfX_strictMonoOn.monotoneOn (le_of_lt hx0) (mem_Ici.mpr (by linarith)) hxb
        have hra0 : 0 < ra := by rw [← hra]; unfold rOfX; positivity
        have hchord1 : la + (lb - la) * (r - ra) / (rb - ra) ≤
            Real.log (1 + ra) + (Real.log (1 + rb) - Real.log (1 + ra)) * (r - ra) / (rb - ra) := by
          set s : ℝ := (r - ra) / (rb - ra)
          have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hrar) (le_of_lt (sub_pos.mpr hrab))
          have hs1 : 0 ≤ 1 - s := by dsimp [s]; rw [sub_nonneg, div_le_one (sub_pos.mpr hrab)]; linarith
          have hL : la + (lb - la) * (r - ra) / (rb - ra) = (1 - s) * la + s * lb := by
            dsimp [s]; field_simp [(sub_pos.mpr hrab).ne']; ring
          have hR : Real.log (1 + ra) + (Real.log (1 + rb) - Real.log (1 + ra)) * (r - ra) / (rb - ra) =
              (1 - s) * Real.log (1 + ra) + s * Real.log (1 + rb) := by
            dsimp [s]; field_simp [(sub_pos.mpr hrab).ne']; ring
          rw [hL, hR]; nlinarith
        have hchord2 := log_one_add_ge_chord (a := ra) (b := rb) (r := r) (by linarith) hrab hrar hrrb
        have hlog_div : la + (lb - la) * (r - ra) / (rb - ra) - 7179 / 10000 <
            Real.log ((1 + r) / (41 / 20)) := by
          rw [Real.log_div (by linarith) (by norm_num)]
          linarith [log_41_20_lt]
        have htan := log_one_add_le_tangent (y := r ^ 2) (y₀ := ym) (by linarith [sq_nonneg r]) (by linarith)
        have hlog_ub : Real.log (1 + r ^ 2) < lym + (r ^ 2 - ym) / (1 + ym) := by linarith
        have hg := zhang_C4_integrated (le_of_lt hlam)
        have hru := ru_hDeriv_lt_ruhpTay hx0
        rw [hrx] at hru
        unfold f3MidRat at hpoly
        rw [hrx] at hpoly
        linarith
      by_cases hx2 : x ≤ 2
      · exact hmid_helper (5 / 3) 2 (25 / 24) (4 / 3) (7137 / 10000) (1059 / 1250) (1649 / 1152) (1777 / 2000)
          (le_of_lt hx_gt53) hx2 (by norm_num) (by norm_num)
          (by unfold rOfX; norm_num) (by unfold rOfX; norm_num) (by norm_num)
          (by norm_num; exact log_49_24_gt) (by norm_num; exact log_7_3_gt)
          (by norm_num; exact log_2801_1152_lt) (by norm_num)
          (poly3_mid1 (le_of_lt hx_gt53) hx2)
      · push_neg at hx2
        by_cases hx94 : x ≤ 9 / 4
        · exact hmid_helper 2 (9 / 4) (4 / 3) (81 / 52) (1059 / 1250) (9391 / 10000) (102313 / 48672) (11321 / 10000)
            (le_of_lt hx2) hx94 (by norm_num) (by norm_num)
            (by unfold rOfX; norm_num) (by unfold rOfX; norm_num) (by norm_num)
            (by norm_num; exact log_7_3_gt) (by norm_num; exact log_133_52_gt)
            (by norm_num; exact log_150985_48672_lt) (by norm_num)
            (poly3_mid2 (le_of_lt hx2) hx94)
        · push_neg at hx94
          exact hmid_helper (9 / 4) (5 / 2) (81 / 52) (25 / 14) (9391 / 10000) (2049 / 2000) (743989 / 264992) (1337 / 1000)
            (le_of_lt hx94) (le_of_lt hx52) (by norm_num) (by norm_num)
            (by unfold rOfX; norm_num) (by unfold rOfX; norm_num) (by norm_num)
            (by norm_num; exact log_133_52_gt) (by norm_num; exact log_39_14_gt)
            (by norm_num; exact log_1008981_264992_lt) (by norm_num)
            (poly3_mid3 (le_of_lt hx94) (le_of_lt hx52))

/-- **Unified Master Scalar Theorem for ALL `k ≥ 3` and ALL `r > 0`:**
    `(1/2) log(1 + r^2) < k * h(u(r) + γ_k^* r u(r); u(r))`. -/
theorem scalar_gap_all_kge3 {k : ℕ} (hk : 3 ≤ k) {r : ℝ} (hr : 0 < r) :
    (1 / 2 : ℝ) * Real.log (1 + r ^ 2) <
      (k : ℝ) * h_fn (uOfR r + gammaStar k * r * uOfR r) (uOfR r) := by
  by_cases h3 : k = 3
  · subst h3; exact scalar_gap_k3 hr
  · by_cases h4 : k = 4
    · subst h4; exact scalar_gap_k4 hr
    · by_cases h5 : k = 5
      · subst h5; exact scalar_gap_k5 hr
      · exact scalar_gap_kge6 (by omega) hr

end MarcusDiagonal
