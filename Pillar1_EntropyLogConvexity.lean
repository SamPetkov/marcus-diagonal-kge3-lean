import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pillar 1: Strict Monotonicity and Strict Convexity of `s ↦ h(u + e^s; u)`

Lean formalization of Pillar 1 for Theorems B & C on Marcus's block-permanent conjecture with
diagonal diagonal-blocks `A_{aa}`.

We define:
- `D_fn x = x - log (1 + x)`,
- `phiIntegrand t = (t / (1 + t))^2 * exp (-1 / (t * (1 + t)))` (extended continuously by `0` on `t ≤ 0`),
- `Phi x = D_fn x - ∫ t in 0..x, phiIntegrand t`,
- `rOfX x = x^2 / (1 + x)`, `xOfR r = (r + √(r^2 + 4 r)) / 2`, `uOfR r = xOfR r / (1 + r)`,
- `g_fn r = 2 * (Phi (xOfR r) - D_fn (xOfR r) / (1 + r))`,
- `h_fn x u = Phi x - (u / x) * D_fn x`,

and prove unconditionally that for every `u ∈ (0, 1)`, the map `s ↦ h_fn (u + exp s) u` is
strictly increasing and strictly convex on `ℝ`, together with the geometric-mean Jensen bound
and the tangent-line lower bound needed for Theorems B & C.
-/

open scoped BigOperators
open Real Set Filter Topology

namespace MarcusDiagonal

/-! ### Section 1: Core Definitions -/

/-- `D(x) = x - log(1 + x)`. -/
noncomputable def D_fn (x : ℝ) : ℝ :=
  x - Real.log (1 + x)

/-- `β(x) = 1 / (x * (1 + x))`. -/
noncomputable def beta (x : ℝ) : ℝ :=
  1 / (x * (1 + x))

/-- Integrand `(t / (1 + t))^2 * exp(-1 / (t * (1 + t)))` extended by `0` for `t ≤ 0`. -/
noncomputable def phiIntegrand (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else (t / (1 + t)) ^ 2 * Real.exp (-(1 / (t * (1 + t))))

/-- `Φ(x) = D(x) - ∫_0^x (t/(1+t))^2 exp(-1/(t(1+t))) dt`. -/
noncomputable def Phi (x : ℝ) : ℝ :=
  D_fn x - ∫ t in (0 : ℝ)..x, phiIntegrand t

/-- `r(x) = x^2 / (1 + x)`. -/
noncomputable def rOfX (x : ℝ) : ℝ :=
  x ^ 2 / (1 + x)

/-- Unique positive root `x(r) = (r + √(r^2 + 4 r)) / 2` of `x^2 / (1 + x) = r`. -/
noncomputable def xOfR (r : ℝ) : ℝ :=
  (r + Real.sqrt (r ^ 2 + 4 * r)) / 2

/-- Weight parameter `u(r) = x(r) / (1 + r)` (with `u(0) = 0`). -/
noncomputable def uOfR (r : ℝ) : ℝ :=
  xOfR r / (1 + r)

/-- Zhang's Gaussian comparison function `g(r) = 2 (Φ(x(r)) - D(x(r)) / (1 + r))`. -/
noncomputable def g_fn (r : ℝ) : ℝ :=
  2 * (Phi (xOfR r) - D_fn (xOfR r) / (1 + r))

/-- Two-variable comparison function `h(x; u) = Φ(x) - (u / x) D(x)`. -/
noncomputable def h_fn (x u : ℝ) : ℝ :=
  Phi x - (u / x) * D_fn x

/-- `A(x) = Φ'(x) = x/(1+x) - (x/(1+x))^2 exp(-β(x))`. -/
noncomputable def A_fn (x : ℝ) : ℝ :=
  x / (1 + x) - (x / (1 + x)) ^ 2 * Real.exp (-beta x)

/-- `B(x) = -d/dx (D(x)/x) = (x - (1 + x) log(1 + x)) / (x^2 (1 + x))`. -/
noncomputable def B_fn (x : ℝ) : ℝ :=
  (x - (1 + x) * Real.log (1 + x)) / (x ^ 2 * (1 + x))

/-- Exact first derivative `h'(x; u) = A(x) + u B(x)`. -/
noncomputable def hDeriv (x u : ℝ) : ℝ :=
  A_fn x + u * B_fn x

/-- Exact derivative `A'(x)`. -/
noncomputable def ADeriv (x : ℝ) : ℝ :=
  1 / (1 + x) ^ 2 - (2 * x ^ 2 + 4 * x + 1) / (1 + x) ^ 4 * Real.exp (-beta x)

/-- Exact derivative `B'(x)`. -/
noncomputable def BDeriv (x : ℝ) : ℝ :=
  (2 * (1 + x) ^ 2 * Real.log (1 + x) - x * (2 + 3 * x)) / (x ^ 3 * (1 + x) ^ 2)

/-- Exact second derivative `h''(x; u) = A'(x) + u B'(x)`. -/
noncomputable def hDeriv2 (x u : ℝ) : ℝ :=
  ADeriv x + u * BDeriv x

/-- Curvature factor `H_2(x, u) = h'(x; u) + (x - u) h''(x; u)` so
    `(d^2/ds^2) h(u + e^s; u) = e^s H_2(u + e^s, u)`. -/
noncomputable def H2 (x u : ℝ) : ℝ :=
  hDeriv x u + (x - u) * hDeriv2 x u

/-! ### Section 2: Algebraic Properties of `rOfX`, `xOfR`, `uOfR` -/

lemma xOfR_zero : xOfR 0 = 0 := by
  simp [xOfR]

lemma uOfR_zero : uOfR 0 = 0 := by
  simp [uOfR, xOfR_zero]

lemma xOfR_pos {r : ℝ} (hr : 0 < r) : 0 < xOfR r := by
  unfold xOfR
  have h1 : 0 < Real.sqrt (r ^ 2 + 4 * r) := Real.sqrt_pos.mpr (by nlinarith)
  linarith

lemma xOfR_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ xOfR r := by
  unfold xOfR
  have h1 : 0 ≤ Real.sqrt (r ^ 2 + 4 * r) := Real.sqrt_nonneg _
  linarith

lemma xOfR_sq {r : ℝ} (hr : 0 ≤ r) : xOfR r ^ 2 = r * (1 + xOfR r) := by
  unfold xOfR
  have hnn : 0 ≤ r ^ 2 + 4 * r := by nlinarith
  have hsq : Real.sqrt (r ^ 2 + 4 * r) ^ 2 = r ^ 2 + 4 * r := Real.sq_sqrt hnn
  nlinarith

lemma rOfX_xOfR {r : ℝ} (hr : 0 ≤ r) : rOfX (xOfR r) = r := by
  unfold rOfX
  have hx : 0 < 1 + xOfR r := by linarith [xOfR_nonneg hr]
  rw [xOfR_sq hr]
  field_simp [hx.ne']

lemma xOfR_rOfX {x : ℝ} (hx : 0 ≤ x) : xOfR (rOfX x) = x := by
  unfold xOfR rOfX
  have h1 : 0 < 1 + x := by linarith
  have hrad : (x ^ 2 / (1 + x)) ^ 2 + 4 * (x ^ 2 / (1 + x)) =
      (x * (x + 2) / (1 + x)) ^ 2 := by
    field_simp [h1.ne']
    ring
  rw [hrad, Real.sqrt_sq (by positivity)]
  field_simp [h1.ne']
  ring

lemma rOfX_strictMonoOn : StrictMonoOn rOfX (Ici 0) := by
  intro x hx y hy hxy
  unfold rOfX
  have hx1 : 0 < 1 + x := by linarith [mem_Ici.mp hx]
  have hy1 : 0 < 1 + y := by linarith [mem_Ici.mp hy]
  rw [div_lt_div_iff₀ hx1 hy1]
  have hx0 : 0 ≤ x := mem_Ici.mp hx
  have hy0 : 0 ≤ y := mem_Ici.mp hy
  have hpos : 0 < (y - x) * (x + y + x * y) := mul_pos (sub_pos.mpr hxy) (by nlinarith)
  nlinarith

lemma xOfR_strictMonoOn : StrictMonoOn xOfR (Ici 0) := by
  intro r hr s hs hrs
  unfold xOfR
  have hsq : Real.sqrt (r ^ 2 + 4 * r) < Real.sqrt (s ^ 2 + 4 * s) := by
    apply Real.sqrt_lt_sqrt (by nlinarith [mem_Ici.mp hr])
    nlinarith [mem_Ici.mp hr, mem_Ici.mp hs]
  linarith

lemma uOfR_eq_of_x {x : ℝ} (hx : 0 ≤ x) :
    uOfR (rOfX x) = x * (1 + x) / (x ^ 2 + x + 1) := by
  unfold uOfR
  rw [xOfR_rOfX hx]
  unfold rOfX
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < x ^ 2 + x + 1 := by nlinarith
  field_simp [h1.ne', h2.ne']
  ring

lemma uOfR_eq_one_sub {r : ℝ} (hr : 0 ≤ r) :
    uOfR r = 1 - 1 / (xOfR r ^ 2 + xOfR r + 1) := by
  have hx := xOfR_nonneg hr
  have h := uOfR_eq_of_x hx
  rw [rOfX_xOfR hr] at h
  rw [h]
  have h2 : 0 < xOfR r ^ 2 + xOfR r + 1 := by nlinarith
  field_simp [h2.ne']
  ring

lemma uOfR_pos {r : ℝ} (hr : 0 < r) : 0 < uOfR r := by
  unfold uOfR
  exact div_pos (xOfR_pos hr) (by linarith)

lemma uOfR_lt_one {r : ℝ} (hr : 0 ≤ r) : uOfR r < 1 := by
  rw [uOfR_eq_one_sub hr]
  have h2 : 0 < xOfR r ^ 2 + xOfR r + 1 := by nlinarith [xOfR_nonneg hr]
  have : 0 < 1 / (xOfR r ^ 2 + xOfR r + 1) := by positivity
  linarith

lemma uOfR_strictMonoOn : StrictMonoOn uOfR (Ici 0) := by
  intro r hr s hs hrs
  rw [uOfR_eq_one_sub (mem_Ici.mp hr), uOfR_eq_one_sub (mem_Ici.mp hs)]
  have hxr := xOfR_nonneg (mem_Ici.mp hr)
  have hxs := xOfR_nonneg (mem_Ici.mp hs)
  have hlt := xOfR_strictMonoOn hr hs hrs
  have hd1 : 0 < xOfR r ^ 2 + xOfR r + 1 := by nlinarith
  have hd2 : 0 < xOfR s ^ 2 + xOfR s + 1 := by nlinarith
  have hden : xOfR r ^ 2 + xOfR r + 1 < xOfR s ^ 2 + xOfR s + 1 := by nlinarith
  have : 1 / (xOfR s ^ 2 + xOfR s + 1) < 1 / (xOfR r ^ 2 + xOfR r + 1) :=
    one_div_lt_one_div_of_lt hd1 hden
  linarith

lemma xOfR_eq_u_add_ru {r : ℝ} (hr : 0 ≤ r) : xOfR r = uOfR r + r * uOfR r := by
  unfold uOfR
  have h1 : (1 + r : ℝ) ≠ 0 := by linarith
  field_simp [h1]

lemma two_mul_h_eq_g {r : ℝ} (hr : 0 < r) :
    2 * h_fn (xOfR r) (uOfR r) = g_fn r := by
  unfold h_fn g_fn uOfR
  have hx : xOfR r ≠ 0 := (xOfR_pos hr).ne'
  have h1 : (1 + r : ℝ) ≠ 0 := by linarith
  field_simp [hx, h1]

/-! ### Section 3: Continuity of `phiIntegrand` and Derivatives of `Phi`, `h_fn`, `hDeriv` -/

lemma phiIntegrand_eq_of_pos {t : ℝ} (ht : 0 < t) :
    phiIntegrand t = (t / (1 + t)) ^ 2 * Real.exp (-(1 / (t * (1 + t)))) := by
  unfold phiIntegrand
  rw [if_neg (not_le.mpr ht)]

lemma phiIntegrand_nonneg (t : ℝ) : 0 ≤ phiIntegrand t := by
  unfold phiIntegrand
  split_ifs
  · exact le_rfl
  · positivity

lemma phiIntegrand_le_sq {t : ℝ} (ht : 0 < t) : phiIntegrand t ≤ t ^ 2 := by
  rw [phiIntegrand_eq_of_pos ht]
  have hexp : Real.exp (-(1 / (t * (1 + t)))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 < 1 / (t * (1 + t)) := by positivity
    linarith
  have hfrac : t / (1 + t) ≤ t := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hfrac_nn : 0 ≤ t / (1 + t) := by positivity
  calc (t / (1 + t)) ^ 2 * Real.exp (-(1 / (t * (1 + t))))
      ≤ (t / (1 + t)) ^ 2 * 1 := by gcongr
    _ = (t / (1 + t)) ^ 2 := mul_one _
    _ ≤ t ^ 2 := by nlinarith

lemma continuous_phiIntegrand : Continuous phiIntegrand := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rcases lt_trichotomy t₀ 0 with ht | rfl | ht
  · have hev : phiIntegrand =ᶠ[𝓝 t₀] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds ht] with t ht'
      simp [phiIntegrand, le_of_lt ht']
    exact continuousAt_const.congr hev.symm
  · rw [ContinuousAt, show phiIntegrand 0 = 0 by simp [phiIntegrand]]
    have htend : Tendsto (fun t : ℝ => t ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_id.pow 2).continuousAt (x := (0 : ℝ))).tendsto
    refine squeeze_zero_norm' ?_ htend
    filter_upwards with t
    rw [Real.norm_of_nonneg (phiIntegrand_nonneg t)]
    by_cases hle : t ≤ 0
    · simp [phiIntegrand, hle]
      positivity
    · exact phiIntegrand_le_sq (lt_of_not_ge hle)
  · have hev : phiIntegrand =ᶠ[𝓝 t₀] fun t =>
        (t / (1 + t)) ^ 2 * Real.exp (-(1 / (t * (1 + t)))) := by
      filter_upwards [lt_mem_nhds ht] with t ht'
      exact phiIntegrand_eq_of_pos ht'
    refine ContinuousAt.congr ?_ hev.symm
    have h1 : (1 + t₀ : ℝ) ≠ 0 := by linarith
    have h2 : t₀ * (1 + t₀) ≠ 0 := mul_ne_zero ht.ne' h1
    fun_prop (disch := assumption)

lemma hasDerivAt_D_fn {x : ℝ} (hx : -1 < x) :
    HasDerivAt D_fn (x / (1 + x)) x := by
  unfold D_fn
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have hlog : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + x)) x := by
    have := ((hasDerivAt_id x).const_add 1).log h1
    simpa [one_div] using this
  convert (hasDerivAt_id x).sub hlog using 1
  field_simp [h1]
  ring

lemma hasDerivAt_Phi {x : ℝ} (hx : 0 < x) :
    HasDerivAt Phi (A_fn x) x := by
  unfold Phi A_fn beta
  have hint : HasDerivAt (fun y => ∫ t in (0 : ℝ)..y, phiIntegrand t) (phiIntegrand x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (continuous_phiIntegrand.intervalIntegrable 0 x)
      (continuous_phiIntegrand.stronglyMeasurableAtFilter _ _)
      continuous_phiIntegrand.continuousAt
  rw [phiIntegrand_eq_of_pos hx] at hint
  exact (hasDerivAt_D_fn (by linarith)).sub hint

lemma hasDerivAt_h_fn {x : ℝ} (hx : 0 < x) (u : ℝ) :
    HasDerivAt (fun t => h_fn t u) (hDeriv x u) x := by
  unfold h_fn hDeriv B_fn
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have hinv : HasDerivAt (fun t => u / t) (-u / x ^ 2) x := by
    have hfun : (fun t : ℝ => u / t) = (fun t : ℝ => u * t⁻¹) := funext fun t => div_eq_mul_inv u t
    rw [hfun]
    convert ((hasDerivAt_id x).inv hx.ne').const_mul u using 1
    dsimp [id]
    ring
  have hprod := hinv.mul (hasDerivAt_D_fn (by linarith))
  convert (hasDerivAt_Phi hx).sub hprod using 1
  unfold D_fn
  field_simp [hx.ne', h1]
  ring

lemma hasDerivAt_A_fn {x : ℝ} (hx : 0 < x) :
    HasDerivAt A_fn (ADeriv x) x := by
  unfold A_fn ADeriv beta
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have h2 : x * (1 + x) ≠ 0 := mul_ne_zero hx.ne' h1
  have hf : HasDerivAt (fun t => t / (1 + t)) (1 / (1 + x) ^ 2) x := by
    convert (hasDerivAt_id x).div ((hasDerivAt_id x).const_add 1) h1 using 1
    dsimp [id]
    ring
  have hf2 : HasDerivAt (fun t => (t / (1 + t)) ^ 2) (2 * (x / (1 + x)) * (1 / (1 + x) ^ 2)) x := by
    simpa [pow_one] using hf.pow 2
  have hb : HasDerivAt (fun t => -(1 / (t * (1 + t)))) ((2 * x + 1) / (x * (1 + x)) ^ 2) x := by
    have hmul : HasDerivAt (fun t => t * (1 + t)) (1 * (1 + x) + x * 1) x :=
      (hasDerivAt_id x).mul ((hasDerivAt_id x).const_add 1)
    have hrec : HasDerivAt (fun t => (t * (1 + t))⁻¹) (-(1 * (1 + x) + x * 1) / (x * (1 + x)) ^ 2) x :=
      hmul.inv h2
    convert hrec.neg using 1
    · ext t; simp [one_div]
    · ring
  have hexp : HasDerivAt (fun t => Real.exp (-(1 / (t * (1 + t)))))
      (Real.exp (-(1 / (x * (1 + x)))) * ((2 * x + 1) / (x * (1 + x)) ^ 2)) x :=
    hb.exp
  convert hf.sub (hf2.mul hexp) using 1
  field_simp [hx.ne', h1]
  ring

lemma hasDerivAt_B_fn {x : ℝ} (hx : 0 < x) :
    HasDerivAt B_fn (BDeriv x) x := by
  unfold B_fn BDeriv
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have hden : x ^ 2 * (1 + x) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hx.ne') h1
  have hlog : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + x)) x := by
    have := ((hasDerivAt_id x).const_add 1).log h1
    simpa [one_div] using this
  have hnum : HasDerivAt (fun t => t - (1 + t) * Real.log (1 + t))
      (1 - (1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x)))) x :=
    (hasDerivAt_id x).sub (((hasDerivAt_id x).const_add 1).mul hlog)
  have hden_d : HasDerivAt (fun t => t ^ 2 * (1 + t))
      (2 * x * (1 + x) + x ^ 2 * 1) x := by
    have hsq : HasDerivAt (fun t => t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_id x).pow 2
    exact hsq.mul ((hasDerivAt_id x).const_add 1)
  convert hnum.div hden_d hden using 1
  field_simp [hx.ne', h1]
  ring

lemma hasDerivAt_hDeriv {x : ℝ} (hx : 0 < x) (u : ℝ) :
    HasDerivAt (fun t => hDeriv t u) (hDeriv2 x u) x := by
  unfold hDeriv hDeriv2
  exact (hasDerivAt_A_fn hx).add ((hasDerivAt_B_fn hx).const_mul u)

/-! ### Section 4: Elementary Log & Exp Bounds (Proved Directly from Calculus) -/

/-- `log(1 + x) < x(2 + x) / (2(1 + x))` for all `x > 0`. -/
lemma log_one_add_lt_rat {x : ℝ} (hx : 0 < x) :
    Real.log (1 + x) < x * (2 + x) / (2 * (1 + x)) := by
  let f : ℝ → ℝ := fun t => t * (2 + t) / (2 * (1 + t)) - Real.log (1 + t)
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt f (t ^ 2 / (2 * (1 + t) ^ 2)) t := by
    intro t ht
    have h1 : (1 + t : ℝ) ≠ 0 := by linarith [mem_Ici.mp ht]
    have h2 : (2 * (1 + t) : ℝ) ≠ 0 := by linarith [mem_Ici.mp ht]
    have hnum : HasDerivAt (fun y => y * (2 + y)) (1 * (2 + t) + t * 1) t :=
      (hasDerivAt_id t).mul ((hasDerivAt_id t).const_add 2)
    have hden : HasDerivAt (fun y => 2 * (1 + y)) (2 * 1) t :=
      ((hasDerivAt_id t).const_add 1).const_mul 2
    have hlog : HasDerivAt (fun y => Real.log (1 + y)) (1 / (1 + t)) t := by
      simpa [one_div] using ((hasDerivAt_id t).const_add 1).log h1
    convert (hnum.div hden h2).sub hlog using 1
    field_simp [h1]
    ring
  have hmono : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      rw [(hderiv t (mem_Ici.mpr (le_of_lt ht0))).deriv]
      positivity
  have hpos : 0 < f x := by
    rw [← hf0]
    exact hmono self_mem_Ici (le_of_lt hx) hx
  dsimp only [f] at hpos
  linarith

/-- `2 log(1 + x) > x(2 + 3 x) / (1 + x)^2` for all `x > 0`. -/
lemma two_mul_log_one_add_gt_rat {x : ℝ} (hx : 0 < x) :
    x * (2 + 3 * x) / (1 + x) ^ 2 < 2 * Real.log (1 + x) := by
  let f : ℝ → ℝ := fun t => 2 * Real.log (1 + t) - t * (2 + 3 * t) / (1 + t) ^ 2
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt f (2 * t ^ 2 / (1 + t) ^ 3) t := by
    intro t ht
    have h1 : (1 + t : ℝ) ≠ 0 := by linarith [mem_Ici.mp ht]
    have hlog : HasDerivAt (fun y => 2 * Real.log (1 + y)) (2 * (1 / (1 + t))) t := by
      have := ((hasDerivAt_id t).const_add 1).log h1
      simpa [one_div] using this.const_mul 2
    have hnum : HasDerivAt (fun y => y * (2 + 3 * y)) (1 * (2 + 3 * t) + t * (3 * 1)) t :=
      (hasDerivAt_id t).mul (((hasDerivAt_id t).const_mul 3).const_add 2)
    have hden : HasDerivAt (fun y => (1 + y) ^ 2) (2 * (1 + t) * 1) t := by
      simpa [pow_one] using ((hasDerivAt_id t).const_add 1).pow 2
    convert hlog.sub (hnum.div hden (pow_ne_zero 2 h1)) using 1
    field_simp [h1]
    ring
  have hmono : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      rw [(hderiv t (mem_Ici.mpr (le_of_lt ht0))).deriv]
      positivity
  have hpos : 0 < f x := by
    rw [← hf0]
    exact hmono self_mem_Ici (le_of_lt hx) hx
  dsimp only [f] at hpos
  linarith

/-- `log(1 + x) > x / (1 + x)` for all `x > 0`. -/
lemma log_one_add_gt_div {x : ℝ} (hx : 0 < x) :
    x / (1 + x) < Real.log (1 + x) := by
  have h := two_mul_log_one_add_gt_rat hx
  have h1 : 0 < 1 + x := by linarith
  have hcmp : 2 * x / (1 + x) < x * (2 + 3 * x) / (1 + x) ^ 2 := by
    rw [div_lt_div_iff₀ h1 (by positivity)]
    have hdiff : 0 < x ^ 2 * (1 + x) := by positivity
    nlinarith
  have hrew : 2 * (x / (1 + x)) = 2 * x / (1 + x) := by ring
  linarith

/-- `exp(-b) < 1 / (1 + b)` for all `b > 0`. -/
lemma exp_neg_lt_inv_one_add {b : ℝ} (hb : 0 < b) :
    Real.exp (-b) < 1 / (1 + b) := by
  have h1 : 1 + b < Real.exp b := by
    have := Real.add_one_lt_exp hb.ne'
    linarith
  rw [Real.exp_neg, lt_div_iff₀ (by linarith)]
  have hexp : 0 < Real.exp b := Real.exp_pos b
  rw [inv_mul_lt_iff₀ hexp]
  linarith

/-- `exp(-β(x)) < x(1 + x) / (x^2 + x + 1)` for all `x > 0`. -/
lemma exp_neg_beta_lt {x : ℝ} (hx : 0 < x) :
    Real.exp (-beta x) < x * (1 + x) / (x ^ 2 + x + 1) := by
  have hb : 0 < beta x := by unfold beta; positivity
  have h := exp_neg_lt_inv_one_add hb
  convert h using 1
  unfold beta
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have h2 : x ^ 2 + x + 1 ≠ 0 := by nlinarith
  field_simp [hx.ne', h1, h2]
  ring

/-! ### Section 5: Pillar 1 Positivity Proofs (`h' > 0` and `H_2 > 0`) -/

lemma B_fn_neg {x : ℝ} (hx : 0 < x) : B_fn x < 0 := by
  unfold B_fn
  apply div_neg_of_neg_of_pos
  · have h := log_one_add_gt_div hx
    have h1 : 0 < 1 + x := by linarith
    rw [div_lt_iff₀ h1] at h
    linarith
  · positivity

lemma BDeriv_pos {x : ℝ} (hx : 0 < x) : 0 < BDeriv x := by
  unfold BDeriv
  apply div_pos _ (by positivity)
  have h := two_mul_log_one_add_gt_rat hx
  have h1 : 0 < (1 + x) ^ 2 := by positivity
  rw [div_lt_iff₀ h1] at h
  linarith

lemma hDeriv_at_self_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) : 0 < hDeriv x x := by
  unfold hDeriv A_fn B_fn
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have hid : x / (1 + x) - (x / (1 + x)) ^ 2 * Real.exp (-beta x) +
      x * ((x - (1 + x) * Real.log (1 + x)) / (x ^ 2 * (1 + x))) =
      1 - Real.log (1 + x) / x - (x / (1 + x)) ^ 2 * Real.exp (-beta x) := by
    field_simp [hx0.ne', h1]
    ring
  rw [hid]
  have hlog : Real.log (1 + x) / x < (2 + x) / (2 * (1 + x)) := by
    rw [div_lt_div_iff₀ hx0 (by linarith)]
    have h := log_one_add_lt_rat hx0
    rw [lt_div_iff₀ (by linarith)] at h
    linarith
  have hexp : Real.exp (-beta x) < 1 := by
    rw [Real.exp_lt_one_iff]
    unfold beta
    have : 0 < 1 / (x * (1 + x)) := by positivity
    linarith
  have hsq : 0 < (x / (1 + x)) ^ 2 := by positivity
  have hstep : 1 - Real.log (1 + x) / x - (x / (1 + x)) ^ 2 * Real.exp (-beta x) >
      1 - (2 + x) / (2 * (1 + x)) - (x / (1 + x)) ^ 2 := by
    nlinarith
  have halg : 1 - (2 + x) / (2 * (1 + x)) - (x / (1 + x)) ^ 2 =
      x * (1 - x) / (2 * (1 + x) ^ 2) := by
    field_simp [h1]
    ring
  have hnn : 0 ≤ x * (1 - x) / (2 * (1 + x) ^ 2) := by
    have : 0 ≤ 1 - x := by linarith
    positivity
  linarith

lemma hDeriv_at_one_pos {x : ℝ} (hx1 : 1 ≤ x) : 0 < hDeriv x 1 := by
  have hx0 : 0 < x := by linarith
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have h2 : (x ^ 2 + x + 1 : ℝ) ≠ 0 := by nlinarith
  unfold hDeriv A_fn B_fn
  have hlog := log_one_add_lt_rat hx0
  have hexp := exp_neg_beta_lt hx0
  have hsplit : x / (1 + x) - (x / (1 + x)) ^ 2 * Real.exp (-beta x) +
      1 * ((x - (1 + x) * Real.log (1 + x)) / (x ^ 2 * (1 + x))) =
      x / (1 + x) + 1 / (x * (1 + x)) - (x / (1 + x)) ^ 2 * Real.exp (-beta x) -
      Real.log (1 + x) / x ^ 2 := by
    field_simp [hx0.ne', h1]
    ring
  rw [hsplit]
  have hE : (x / (1 + x)) ^ 2 * Real.exp (-beta x) <
      (x / (1 + x)) ^ 2 * (x * (1 + x) / (x ^ 2 + x + 1)) := by
    gcongr
  have hL : Real.log (1 + x) / x ^ 2 < (x * (2 + x) / (2 * (1 + x))) / x ^ 2 := by
    gcongr
  have hrat : x / (1 + x) + 1 / (x * (1 + x)) -
      (x / (1 + x)) ^ 2 * (x * (1 + x) / (x ^ 2 + x + 1)) -
      (x * (2 + x) / (2 * (1 + x))) / x ^ 2 =
      (x ^ 2 + x - 1) / (2 * (1 + x) * (x ^ 2 + x + 1)) := by
    field_simp [hx0.ne', h1, h2]
    ring
  have hpos : 0 < (x ^ 2 + x - 1) / (2 * (1 + x) * (x ^ 2 + x + 1)) := by
    apply div_pos <;> nlinarith
  linarith

/-- Strict monotonicity derivative condition: `h'(x; u) > 0` for all `x > 0` and `u ∈ (0, min 1 x)`. -/
lemma hDeriv_pos {x u : ℝ} (hx : 0 < x) (_hu0 : 0 < u) (hu1 : u < 1) (hux : u < x) :
    0 < hDeriv x u := by
  have hB : B_fn x < 0 := B_fn_neg hx
  by_cases hle : x ≤ 1
  · have hstep : hDeriv x x < hDeriv x u := by
      unfold hDeriv
      nlinarith
    linarith [hDeriv_at_self_pos hx hle]
  · push_neg at hle
    have hstep : hDeriv x 1 < hDeriv x u := by
      unfold hDeriv
      nlinarith
    linarith [hDeriv_at_one_pos (le_of_lt hle)]

lemma H2_at_zero_pos {x : ℝ} (hx : 0 < x) : 0 < H2 x 0 := by
  unfold H2 hDeriv hDeriv2 A_fn ADeriv
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have hid : x / (1 + x) - (x / (1 + x)) ^ 2 * Real.exp (-beta x) + 0 * B_fn x +
      (x - 0) * (1 / (1 + x) ^ 2 - (2 * x ^ 2 + 4 * x + 1) / (1 + x) ^ 4 * Real.exp (-beta x) +
        0 * BDeriv x) =
      x * ((x ^ 3 + 4 * x ^ 2 + 5 * x + 2) -
        (x ^ 3 + 4 * x ^ 2 + 5 * x + 1) * Real.exp (-beta x)) / (1 + x) ^ 4 := by
    field_simp [h1]
    ring
  rw [hid]
  apply div_pos _ (by positivity)
  have hexp : Real.exp (-beta x) < 1 := by
    rw [Real.exp_lt_one_iff]
    unfold beta
    have : 0 < 1 / (x * (1 + x)) := by positivity
    linarith
  have hc : 0 < x ^ 3 + 4 * x ^ 2 + 5 * x + 1 := by positivity
  have hnum : 0 < (x ^ 3 + 4 * x ^ 2 + 5 * x + 2) -
      (x ^ 3 + 4 * x ^ 2 + 5 * x + 1) * Real.exp (-beta x) := by nlinarith
  exact mul_pos hx hnum

lemma H2_at_one_pos {x : ℝ} (hx1 : 1 ≤ x) : 0 < H2 x 1 := by
  have hx0 : 0 < x := by linarith
  have h1 : (1 + x : ℝ) ≠ 0 := by linarith
  have h2 : (x ^ 2 + x + 1 : ℝ) ≠ 0 := by nlinarith
  unfold H2 hDeriv hDeriv2 A_fn B_fn ADeriv BDeriv
  have hsplit :
      x / (1 + x) - (x / (1 + x)) ^ 2 * Real.exp (-beta x) +
        1 * ((x - (1 + x) * Real.log (1 + x)) / (x ^ 2 * (1 + x))) +
      (x - 1) * (1 / (1 + x) ^ 2 -
        (2 * x ^ 2 + 4 * x + 1) / (1 + x) ^ 4 * Real.exp (-beta x) +
        1 * ((2 * (1 + x) ^ 2 * Real.log (1 + x) - x * (2 + 3 * x)) /
          (x ^ 3 * (1 + x) ^ 2))) =
      (x ^ 2 + 2 * x - 1) / (1 + x) ^ 2 +
        (x - (1 + x) * Real.log (1 + x)) / (x ^ 2 * (1 + x)) +
        (x - 1) * (2 * (1 + x) ^ 2 * Real.log (1 + x) - x * (2 + 3 * x)) /
          (x ^ 3 * (1 + x) ^ 2) -
      (x ^ 4 + 4 * x ^ 3 + 3 * x ^ 2 - 3 * x - 1) / (1 + x) ^ 4 * Real.exp (-beta x) := by
    field_simp [hx0.ne', h1]
    ring
  rw [hsplit]
  -- Coefficient of `exp(-beta x)` is strictly negative on `x ≥ 1`
  have hPE : 0 < x ^ 4 + 4 * x ^ 3 + 3 * x ^ 2 - 3 * x - 1 := by
    set t := x - 1
    have ht : 0 ≤ t := by linarith
    have : x ^ 4 + 4 * x ^ 3 + 3 * x ^ 2 - 3 * x - 1 =
        t ^ 4 + 8 * t ^ 3 + 21 * t ^ 2 + 19 * t + 4 := by
      dsimp [t]; ring
    rw [this]
    positivity
  have hE : (x ^ 4 + 4 * x ^ 3 + 3 * x ^ 2 - 3 * x - 1) / (1 + x) ^ 4 * Real.exp (-beta x) <
      (x ^ 4 + 4 * x ^ 3 + 3 * x ^ 2 - 3 * x - 1) / (1 + x) ^ 4 *
        (x * (1 + x) / (x ^ 2 + x + 1)) := by
    have hc : 0 < (x ^ 4 + 4 * x ^ 3 + 3 * x ^ 2 - 3 * x - 1) / (1 + x) ^ 4 := by positivity
    exact mul_lt_mul_of_pos_left (exp_neg_beta_lt hx0) hc
  have hrat :
      (x ^ 2 + 2 * x - 1) / (1 + x) ^ 2 +
        (x - (1 + x) * Real.log (1 + x)) / (x ^ 2 * (1 + x)) +
        (x - 1) * (2 * (1 + x) ^ 2 * Real.log (1 + x) - x * (2 + 3 * x)) /
          (x ^ 3 * (1 + x) ^ 2) -
      (x ^ 4 + 4 * x ^ 3 + 3 * x ^ 2 - 3 * x - 1) / (1 + x) ^ 4 *
        (x * (1 + x) / (x ^ 2 + x + 1)) =
      (4 * x ^ 4 + 3 * x ^ 3 + 5 * x ^ 2 + 6 * x + 2) /
        (x ^ 2 * (1 + x) ^ 3 * (x ^ 2 + x + 1)) +
      (x - 2) / x ^ 3 * Real.log (1 + x) := by
    field_simp [hx0.ne', h1, h2]
    ring
  by_cases hx2 : 2 ≤ x
  · have hrem : 0 < (4 * x ^ 4 + 3 * x ^ 3 + 5 * x ^ 2 + 6 * x + 2) /
        (x ^ 2 * (1 + x) ^ 3 * (x ^ 2 + x + 1)) := by positivity
    have hlog_nn : 0 ≤ (x - 2) / x ^ 3 * Real.log (1 + x) := by
      have hsub : 0 ≤ x - 2 := by linarith
      have hl : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
      positivity
    linarith
  · push_neg at hx2
    have hlog_le : (x - 2) / x ^ 3 * (x * (2 + x) / (2 * (1 + x))) ≤
        (x - 2) / x ^ 3 * Real.log (1 + x) := by
      have hneg : (x - 2) / x ^ 3 ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      exact mul_le_mul_of_nonpos_left (le_of_lt (log_one_add_lt_rat hx0)) hneg
    have hpoly :
        (4 * x ^ 4 + 3 * x ^ 3 + 5 * x ^ 2 + 6 * x + 2) /
          (x ^ 2 * (1 + x) ^ 3 * (x ^ 2 + x + 1)) +
        (x - 2) / x ^ 3 * (x * (2 + x) / (2 * (1 + x))) =
        ((x - 1) ^ 4 + 7 * (x - 1) ^ 3 + 23 * (x - 1) ^ 2 + 26 * (x - 1) + 4) /
          (2 * (1 + x) ^ 3 * (x ^ 2 + x + 1)) := by
      field_simp [hx0.ne', h1, h2]
      ring
    have hpos : 0 < ((x - 1) ^ 4 + 7 * (x - 1) ^ 3 + 23 * (x - 1) ^ 2 + 26 * (x - 1) + 4) /
        (2 * (1 + x) ^ 3 * (x ^ 2 + x + 1)) := by
      have ht : 0 ≤ x - 1 := by linarith
      have hden : 0 < 2 * (1 + x) ^ 3 * (x ^ 2 + x + 1) := by nlinarith [pow_pos (show 0 < 1 + x by linarith) 3]
      positivity
    linarith

/-- Strict convexity curvature condition: `H_2(x, u) > 0` for all `x > 0` and `u ∈ (0, min 1 x)`. -/
lemma H2_pos {x u : ℝ} (hx : 0 < x) (hu0 : 0 < u) (hu1 : u < 1) (hux : u < x) :
    0 < H2 x u := by
  set m : ℝ := min 1 x
  have hm0 : 0 < m := lt_min zero_lt_one hx
  have hum : u < m := lt_min hu1 hux
  set t : ℝ := u / m
  have ht0 : 0 < t := div_pos hu0 hm0
  have ht1 : t < 1 := (div_lt_one hm0).mpr hum
  have hu_eq : u = t * m := (div_mul_cancel₀ u hm0.ne').symm
  -- Concave quadratic identity in `u`:
  -- H2(x, t*m) = (1 - t)*H2(x, 0) + t*H2(x, m) + t*(1 - t)*m^2*B'(x)
  have hquad : H2 x u = (1 - t) * H2 x 0 + t * H2 x m + t * (1 - t) * m ^ 2 * BDeriv x := by
    rw [hu_eq]
    unfold H2 hDeriv hDeriv2
    ring
  have hH0 : 0 < H2 x 0 := H2_at_zero_pos hx
  have hHm : 0 < H2 x m := by
    by_cases hle : x ≤ 1
    · have hm_eq : m = x := min_eq_right hle
      rw [hm_eq]
      unfold H2
      simpa using hDeriv_at_self_pos hx hle
    · push_neg at hle
      have hm_eq : m = 1 := min_eq_left (le_of_lt hle)
      rw [hm_eq]
      exact H2_at_one_pos (le_of_lt hle)
  have hB' : 0 < BDeriv x := BDeriv_pos hx
  rw [hquad]
  have h1t : 0 < 1 - t := by linarith
  positivity

/-! ### Section 6: Main Pillar 1 Theorems & Corollaries -/

lemma hasDerivAt_h_comp_exp {u : ℝ} (hu0 : 0 < u) (s : ℝ) :
    HasDerivAt (fun y => h_fn (u + Real.exp y) u)
      (Real.exp s * hDeriv (u + Real.exp s) u) s := by
  have hx : 0 < u + Real.exp s := by linarith [Real.exp_pos s]
  have hinner : HasDerivAt (fun y => u + Real.exp y) (Real.exp s) s := by
    simpa using (Real.hasDerivAt_exp s).const_add u
  have hcomp := (hasDerivAt_h_fn hx u).comp s hinner
  simpa [mul_comm] using hcomp

lemma hasDerivAt_h_comp_exp_deriv {u : ℝ} (hu0 : 0 < u) (s : ℝ) :
    HasDerivAt (fun y => Real.exp y * hDeriv (u + Real.exp y) u)
      (Real.exp s * H2 (u + Real.exp s) u) s := by
  have hx : 0 < u + Real.exp s := by linarith [Real.exp_pos s]
  have hinner : HasDerivAt (fun y => u + Real.exp y) (Real.exp s) s := by
    simpa using (Real.hasDerivAt_exp s).const_add u
  have hcomp := (hasDerivAt_hDeriv hx u).comp s hinner
  have hmul := (Real.hasDerivAt_exp s).mul hcomp
  convert hmul using 1
  dsimp [Function.comp, H2]
  ring

/-- **Pillar 1 (Strict Monotonicity):** For every `u ∈ (0, 1)`, `s ↦ h(u + e^s; u)` is strictly
increasing on `ℝ`. -/
theorem pillar1_strictMono {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    StrictMono (fun s => h_fn (u + Real.exp s) u) := by
  apply strictMono_of_deriv_pos
  intro s
  rw [(hasDerivAt_h_comp_exp hu0 s).deriv]
  have hexp : 0 < Real.exp s := Real.exp_pos s
  have hdp := hDeriv_pos (x := u + Real.exp s) (by linarith) hu0 hu1 (by linarith)
  exact mul_pos hexp hdp

/-- **Pillar 1 (Strict Monotonicity of First Derivative):** For every `u ∈ (0, 1)`, the first
derivative `s ↦ e^s h'(u + e^s; u)` is strictly increasing on `ℝ`. -/
theorem pillar1_deriv_strictMono {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    StrictMono (fun s => Real.exp s * hDeriv (u + Real.exp s) u) := by
  apply strictMono_of_deriv_pos
  intro s
  rw [(hasDerivAt_h_comp_exp_deriv hu0 s).deriv]
  have hexp : 0 < Real.exp s := Real.exp_pos s
  have hH2 := H2_pos (x := u + Real.exp s) (by linarith) hu0 hu1 (by linarith)
  exact mul_pos hexp hH2

/-- **Pillar 1 (Strict Log-Convexity):** For every `u ∈ (0, 1)`, `s ↦ h(u + e^s; u)` is strictly
convex on `ℝ`. -/
theorem pillar1_strictConvexOn {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    StrictConvexOn ℝ Set.univ (fun s => h_fn (u + Real.exp s) u) := by
  apply strictConvexOn_of_deriv2_pos convex_univ
  · exact (continuous_iff_continuousAt.mpr fun s => (hasDerivAt_h_comp_exp hu0 s).continuousAt).continuousOn
  · intro s _
    have hderiv_eq : deriv (fun y => h_fn (u + Real.exp y) u) =
        fun y => Real.exp y * hDeriv (u + Real.exp y) u := by
      ext y; exact (hasDerivAt_h_comp_exp hu0 y).deriv
    rw [Function.iterate_succ_apply', Function.iterate_one, hderiv_eq,
      (hasDerivAt_h_comp_exp_deriv hu0 s).deriv]
    have hexp : 0 < Real.exp s := Real.exp_pos s
    exact mul_pos hexp (H2_pos (by linarith) hu0 hu1 (by linarith))

/-- Monotonicity of `t ↦ h(u + t; u)` on `(0, ∞)`. -/
theorem pillar1_mono_add {u t₁ t₂ : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂) :
    h_fn (u + t₁) u ≤ h_fn (u + t₂) u := by
  have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ hle
  rw [← Real.exp_log ht₁, ← Real.exp_log ht₂]
  exact (pillar1_strictMono hu0 hu1).monotone (Real.log_le_log ht₁ hle)

/-- Strict monotonicity of `t ↦ h(u + t; u)` on `(0, ∞)`. -/
theorem pillar1_strictMono_add {u t₁ t₂ : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (ht₁ : 0 < t₁) (hlt : t₁ < t₂) :
    h_fn (u + t₁) u < h_fn (u + t₂) u := by
  have ht₂ : 0 < t₂ := lt_trans ht₁ hlt
  rw [← Real.exp_log ht₁, ← Real.exp_log ht₂]
  exact pillar1_strictMono hu0 hu1 (Real.log_lt_log ht₁ hlt)

/-- **Pillar 1 Geometric-Mean Jensen Corollary:** For `k ≥ 1`, `u ∈ (0, 1)`, and positive
`s : Fin k → ℝ`, `∑_l h(u + s_l; u) ≥ k * h(u + (∏_l s_l)^{1/k}; u)`. -/
theorem pillar1_jensen_geomMean {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (s : Fin k → ℝ) (hs : ∀ l, 0 < s l) :
    (k : ℝ) * h_fn (u + (∏ l : Fin k, s l) ^ (1 / (k : ℝ))) u ≤
      ∑ l : Fin k, h_fn (u + s l) u := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hconv : ConvexOn ℝ Set.univ (fun y => h_fn (u + Real.exp y) u) :=
    (pillar1_strictConvexOn hu0 hu1).convexOn
  have hw_nn : ∀ l ∈ (Finset.univ : Finset (Fin k)), (0 : ℝ) ≤ (k : ℝ)⁻¹ := fun _ _ => by positivity
  have hw_sum : ∑ _l ∈ (Finset.univ : Finset (Fin k)), (k : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, Finset.card_univ, hk_pos.ne']
  have hj := hconv.map_sum_le hw_nn hw_sum (fun l _ => mem_univ (Real.log (s l)))
  simp only [smul_eq_mul] at hj
  have hprod_pos : 0 < ∏ l : Fin k, s l := Finset.prod_pos (fun l _ => hs l)
  have harg : ∑ l : Fin k, (k : ℝ)⁻¹ * Real.log (s l) =
      Real.log ((∏ l : Fin k, s l) ^ (1 / (k : ℝ))) := by
    rw [Real.log_rpow hprod_pos, Real.log_prod (fun l _ => (hs l).ne'), ← Finset.mul_sum]
    ring
  rw [harg, Real.exp_log (Real.rpow_pos_of_pos hprod_pos _)] at hj
  have hrhs : ∑ l : Fin k, (k : ℝ)⁻¹ * h_fn (u + Real.exp (Real.log (s l))) u =
      (k : ℝ)⁻¹ * ∑ l : Fin k, h_fn (u + s l) u := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Real.exp_log (hs l)]
  rw [hrhs] at hj
  have := mul_le_mul_of_nonneg_left hj (le_of_lt hk_pos)
  rwa [← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul] at this

/-- **Pillar 1 Tangent-Line Lower Bound:** For `r > 0` and `c ∈ (0, 1]`,
    `h(u(r) + c r u(r); u(r)) ≥ g(r)/2 - log(1/c) * r * u(r) * h'(x(r); u(r))`. -/
theorem pillar1_tangent_lower_bound {r c : ℝ} (hr : 0 < r) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    g_fn r / 2 - Real.log (1 / c) * (r * uOfR r * hDeriv (xOfR r) (uOfR r)) ≤
      h_fn (uOfR r + c * r * uOfR r) (uOfR r) := by
  set u := uOfR r
  have hu0 : 0 < u := uOfR_pos hr
  have hu1 : u < 1 := uOfR_lt_one (le_of_lt hr)
  have hru : 0 < r * u := mul_pos hr hu0
  have hcru : 0 < c * (r * u) := mul_pos hc0 hru
  set s₀ := Real.log (r * u)
  set s₁ := Real.log (c * (r * u))
  have hs_le : s₁ ≤ s₀ := Real.log_le_log hcru (by nlinarith)
  have hf_diff : ∀ s, HasDerivAt (fun y => h_fn (u + Real.exp y) u)
      (Real.exp s * hDeriv (u + Real.exp s) u) s :=
    hasDerivAt_h_comp_exp hu0
  have htan : h_fn (u + Real.exp s₀) u +
      (Real.exp s₀ * hDeriv (u + Real.exp s₀) u) * (s₁ - s₀) ≤
      h_fn (u + Real.exp s₁) u := by
    rcases eq_or_lt_of_le hs_le with heq | hlt
    · rw [heq]; ring_nf; exact le_rfl
    · have hcont : ContinuousOn (fun y => h_fn (u + Real.exp y) u) (Icc s₁ s₀) :=
        fun y _ => (hf_diff y).continuousAt.continuousWithinAt
      have hderiv_on : ∀ y ∈ Ioo s₁ s₀, HasDerivAt (fun y => h_fn (u + Real.exp y) u)
          (Real.exp y * hDeriv (u + Real.exp y) u) y := fun y _ => hf_diff y
      obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope (fun y => h_fn (u + Real.exp y) u) _ hlt
        hcont hderiv_on
      have hdm : Real.exp ξ * hDeriv (u + Real.exp ξ) u <
          Real.exp s₀ * hDeriv (u + Real.exp s₀) u :=
        pillar1_deriv_strictMono hu0 hu1 hξ.2
      have hpos : 0 < s₀ - s₁ := sub_pos.mpr hlt
      have hmul : (h_fn (u + Real.exp s₀) u - h_fn (u + Real.exp s₁) u) / (s₀ - s₁) <
          Real.exp s₀ * hDeriv (u + Real.exp s₀) u := by
        rw [← hmvt]; exact hdm
      rw [div_lt_iff₀ hpos] at hmul
      linarith
  have hs_diff : s₁ - s₀ = -Real.log (1 / c) := by
    dsimp [s₁, s₀]
    rw [Real.log_mul hc0.ne' hru.ne', one_div, Real.log_inv]
    ring
  rw [Real.exp_log hru, Real.exp_log hcru, hs_diff] at htan
  have hx_eq : u + r * u = xOfR r := (xOfR_eq_u_add_ru (le_of_lt hr)).symm
  have hg_eq : h_fn (xOfR r) u = g_fn r / 2 := by
    have := two_mul_h_eq_g hr
    linarith
  rw [hx_eq, hg_eq] at htan
  have hmul_assoc : c * (r * u) = c * r * u := by ring
  rw [hmul_assoc] at htan
  linarith

end MarcusDiagonal
