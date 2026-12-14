import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.Norm

/-!
# Pillar 2: Elementary 2-Row Laplace + Bessel Contraction-Permanent Bounds

Lean formalization of Pillar 2 for Theorems B & C:
1. For every `k ≥ 2` and every complex contraction `B ∈ ℂ^{k × k}` (`‖B‖_op ≤ 1`):
   - `‖per(B)‖ ≤ 1`,
   - `‖per(B)‖ ≤ √(2 - 2/k) * (∏_l ‖B[l, :]‖_2^2)^{1/k}`, equivalently
     `γ_k * ‖per(B)‖ ≤ (∏_l ‖B[l, :]‖_2^2)^{1/k}` with `γ_k = √(k / (2(k - 1)))`.
2. Sharp `k = 3` contraction-permanent bound:
   - `‖per(B)‖ ≤ (2 / √3) * ∏_l ‖B[l, :]‖_2` (all `3 × 3` complex matrices),
   - `γ_3^* * ‖per(B)‖ ≤ (∏_l ‖B[l, :]‖_2^2)^{1/3}` with `γ_3^* = (3 / 4)^{1/3} = 3 / 6^{2/3}`
     for every `3 × 3` complex contraction `B`.
3. `k = 2` Cauchy–Schwarz bound `‖per(B)‖ ≤ (‖B[0,:]‖_2^2 * ‖B[1,:]‖_2^2)^{1/2}` AND the exact
   `4 × 4` two-block permanent inequality `per([[I_2, B], [B^*, I_2]]) ≥ (1 + ‖per(B)‖)^2`.
4. Generalized Hölder inequality for geometric means of finite sums:
   `∑_b (∏_l f b l)^{1/k} ≤ (∏_l ∑_b f b l)^{1/k}`.
-/

open scoped Matrix BigOperators ComplexOrder
open Finset

namespace MarcusDiagonal

/-! ### Section 1: Block Matrix Definitions and Contraction Basics -/

/-- The `(a, b)`-th `k × k` block of an `(m * k) × (m * k)` matrix via `finProdFinEquiv`. -/
def blockMatrix {m k : ℕ} (A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ) (a b : Fin m) :
    Matrix (Fin k) (Fin k) ℂ :=
  fun u v => A (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v))

/-- The `m × m` block-permanent matrix `G_{ab} = per(A_{ab})`. -/
def blockPermanentMatrix {m k : ℕ} (A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  fun a b => (blockMatrix A a b).permanent

/-- The `m × m` entrywise modulus block-permanent matrix `C_{ab} = ‖per(A_{ab})‖`. -/
noncomputable def modulusBlockPermMatrix {m k : ℕ} (A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun a b => ‖(blockMatrix A a b).permanent‖

/-- Every `k × k` diagonal block `A_{aa}` is a diagonal matrix. -/
def HasDiagonalBlocks {m k : ℕ} (A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ) : Prop :=
  ∀ a : Fin m, ∀ u v : Fin k, u ≠ v → blockMatrix A a a u v = 0

/-- Every `k × k` diagonal block `A_{aa}` is positive definite. -/
def HasPosDefDiagBlocks {m k : ℕ} (A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ) : Prop :=
  ∀ a : Fin m, (blockMatrix A a a).PosDef

/-- `A` is block-diagonal (`A_{ab} = 0` for all `a ≠ b`). -/
def IsBlockDiagonal {m k : ℕ} (A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ) : Prop :=
  ∀ a b : Fin m, a ≠ b → blockMatrix A a b = 0

/-- Operator-norm contraction `‖B‖_op ≤ 1` on `ℂ^k`. -/
def IsContraction {k : ℕ} (B : Matrix (Fin k) (Fin k) ℂ) : Prop :=
  ∀ v : Fin k → ℂ, ∑ i : Fin k, ‖(B *ᵥ v) i‖ ^ 2 ≤ ∑ j : Fin k, ‖v j‖ ^ 2

/-- Squared `ℓ^2` norm of row `l` of `B`. -/
noncomputable def rowNormSq {k : ℕ} (B : Matrix (Fin k) (Fin k) ℂ) (l : Fin k) : ℝ :=
  ∑ j : Fin k, ‖B l j‖ ^ 2

/-- General Pillar-2 constant `γ_k = √(k / (2(k - 1)))`. -/
noncomputable def gamma_k (k : ℕ) : ℝ :=
  Real.sqrt ((k : ℝ) / (2 * ((k : ℝ) - 1)))

/-- Sharp `k = 3` constant `γ_3^* = (3 / 4)^{1/3} = 3 / 6^{2/3}`. -/
noncomputable def gamma3_sharp : ℝ :=
  (3 / 4 : ℝ) ^ (1 / 3 : ℝ)

/-- Unified row-norm contraction constant `γ_k^*`: `1` at `k = 2`, `(3/4)^{1/3}` at `k = 3`,
    and `γ_k` for `k ≥ 4`. -/
noncomputable def gammaStar (k : ℕ) : ℝ :=
  if k = 2 then 1 else if k = 3 then gamma3_sharp else gamma_k k

lemma rowNormSq_nonneg {k : ℕ} (B : Matrix (Fin k) (Fin k) ℂ) (l : Fin k) :
    0 ≤ rowNormSq B l :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma gamma_k_pos {k : ℕ} (hk : 2 ≤ k) : 0 < gamma_k k := by
  unfold gamma_k
  apply Real.sqrt_pos.mpr
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  positivity

lemma gamma3_sharp_pos : 0 < gamma3_sharp := by
  unfold gamma3_sharp
  positivity

lemma gamma3_sharp_le_one : gamma3_sharp ≤ 1 := by
  unfold gamma3_sharp
  exact Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)

lemma gamma_k_le_one {k : ℕ} (hk : 2 ≤ k) : gamma_k k ≤ 1 := by
  unfold gamma_k
  rw [Real.sqrt_le_one]
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rw [div_le_one (by linarith)]
  linarith

lemma gammaStar_pos {k : ℕ} (hk : 2 ≤ k) : 0 < gammaStar k := by
  unfold gammaStar
  split_ifs with h2 h3
  · exact zero_lt_one
  · exact gamma3_sharp_pos
  · exact gamma_k_pos hk

lemma gammaStar_le_one {k : ℕ} (hk : 2 ≤ k) : gammaStar k ≤ 1 := by
  unfold gammaStar
  split_ifs with h2 h3
  · exact le_rfl
  · exact gamma3_sharp_le_one
  · exact gamma_k_le_one hk

/-- Elementary Cauchy–Schwarz inequality on `ι → ℂ`. -/
lemma complex_cauchy_schwarz {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    ‖∑ i : ι, star (u i) * v i‖ ^ 2 ≤
      (∑ i : ι, ‖u i‖ ^ 2) * (∑ i : ι, ‖v i‖ ^ 2) := by
  have h1 : ‖∑ i : ι, star (u i) * v i‖ ≤ ∑ i : ι, ‖u i‖ * ‖v i‖ := by
    calc ‖∑ i : ι, star (u i) * v i‖
        ≤ ∑ i : ι, ‖star (u i) * v i‖ := norm_sum_le _ _
      _ = ∑ i : ι, ‖u i‖ * ‖v i‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, norm_star]
  have h2 : (∑ i : ι, ‖u i‖ * ‖v i‖) ^ 2 ≤
      (∑ i : ι, ‖u i‖ ^ 2) * (∑ i : ι, ‖v i‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖)
  have hnn : 0 ≤ ‖∑ i : ι, star (u i) * v i‖ := norm_nonneg _
  nlinarith

lemma complex_cauchy_schwarz_finset {ι : Type*} (s : Finset ι) (u v : ι → ℂ) :
    ‖∑ i ∈ s, u i * v i‖ ^ 2 ≤
      (∑ i ∈ s, ‖u i‖ ^ 2) * (∑ i ∈ s, ‖v i‖ ^ 2) := by
  have h1 : ‖∑ i ∈ s, u i * v i‖ ≤ ∑ i ∈ s, ‖u i‖ * ‖v i‖ := by
    calc ‖∑ i ∈ s, u i * v i‖
        ≤ ∑ i ∈ s, ‖u i * v i‖ := norm_sum_le _ _
      _ = ∑ i ∈ s, ‖u i‖ * ‖v i‖ := by simp_rw [norm_mul]
  have h2 : (∑ i ∈ s, ‖u i‖ * ‖v i‖) ^ 2 ≤
      (∑ i ∈ s, ‖u i‖ ^ 2) * (∑ i ∈ s, ‖v i‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖u i‖) (fun i => ‖v i‖)
  have hnn : 0 ≤ ‖∑ i ∈ s, u i * v i‖ := norm_nonneg _
  nlinarith

lemma isContraction_conjTranspose {k : ℕ} {B : Matrix (Fin k) (Fin k) ℂ}
    (hB : IsContraction B) : IsContraction Bᴴ := by
  intro u
  set w : Fin k → ℂ := Bᴴ *ᵥ u
  have hinner : ∑ j : Fin k, star (w j) * w j = ∑ i : Fin k, star (u i) * (B *ᵥ w) i := by
    have h1 : ∀ j, star (w j) * w j = (∑ i, B i j * star (u i)) * w j := by
      intro j
      simp only [w, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
        star_star]
    simp_rw [h1, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hnorm_w : (∑ j : Fin k, star (w j) * w j) = ((∑ j : Fin k, ‖w j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hcs := complex_cauchy_schwarz u (B *ᵥ w)
  rw [← hinner, hnorm_w, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hcs
  have hBw := hB w
  have hu_nn : 0 ≤ ∑ i : Fin k, ‖u i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw_nn : 0 ≤ ∑ j : Fin k, ‖w j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hle : (∑ j : Fin k, ‖w j‖ ^ 2) ^ 2 ≤ (∑ i : Fin k, ‖u i‖ ^ 2) * (∑ j : Fin k, ‖w j‖ ^ 2) :=
    le_trans hcs (mul_le_mul_of_nonneg_left hBw hu_nn)
  by_cases h0 : ∑ j : Fin k, ‖w j‖ ^ 2 = 0
  · linarith
  · have hpos : 0 < ∑ j : Fin k, ‖w j‖ ^ 2 := lt_of_le_of_ne hw_nn (Ne.symm h0)
    nlinarith

lemma isContraction_transpose {k : ℕ} {B : Matrix (Fin k) (Fin k) ℂ}
    (hB : IsContraction B) : IsContraction Bᵀ := by
  have hH := isContraction_conjTranspose hB
  intro v
  have hv : ∀ i, ‖(Bᵀ *ᵥ v) i‖ = ‖(Bᴴ *ᵥ (star v)) i‖ := by
    intro i
    have hEq : (Bᵀ *ᵥ v) i = star ((Bᴴ *ᵥ (star v)) i) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.conjTranspose_apply,
        Pi.star_apply, star_sum, star_mul', star_star]
    rw [hEq, norm_star]
  simp_rw [hv]
  have h := hH (star v)
  simpa only [Pi.star_apply, norm_star] using h

private lemma sum_ite_two {α β : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid β]
    {a b : α} (hab : a ≠ b) (f g : α → β) :
    (∑ x : α, if x = a then f x else if x = b then g x else 0) = f a + g b := by
  have h : ∀ x : α, (if x = a then f x else if x = b then g x else 0) =
      (if x = a then f x else 0) + (if x = b then g x else 0) := by
    intro x
    by_cases hxa : x = a
    · subst hxa; simp [hab]
    · simp [hxa]
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- For any complex PSD block matrix `A` with `A_{aa} = I_k`, every block `A_{ab}` is a contraction. -/
lemma isContraction_of_posSemidef_diag_one {m k : ℕ}
    {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ a : Fin m, blockMatrix A a a = 1) (a b : Fin m) :
    IsContraction (blockMatrix A a b) := by
  by_cases hab : a = b
  · subst hab
    rw [hdiag a]
    intro v
    simp
  · intro v
    set B := blockMatrix A a b
    set w : Fin k → ℂ := B *ᵥ v
    let z : Fin (m * k) → ℂ := fun idx =>
      let p := finProdFinEquiv.symm idx
      if p.1 = a then -w p.2 else if p.1 = b then v p.2 else 0
    have hpsd := hA.dotProduct_mulVec_nonneg z
    have hre_nn : 0 ≤ (star z ⬝ᵥ (A *ᵥ z)).re := (Complex.le_def.mp hpsd).1
    have hba : blockMatrix A b a = Bᴴ := by
      ext u t
      simp only [B, blockMatrix, Matrix.conjTranspose_apply]
      have hH := hA.1
      simpa [Matrix.conjTranspose_apply] using
        (congr_fun (congr_fun hH.eq (finProdFinEquiv (b, u))) (finProdFinEquiv (a, t))).symm
    have hquad : star z ⬝ᵥ (A *ᵥ z) =
        ((∑ j : Fin k, ‖v j‖ ^ 2 - ∑ i : Fin k, ‖w i‖ ^ 2 : ℝ) : ℂ) := by
      have hsum : star z ⬝ᵥ (A *ᵥ z) =
          ∑ x : Fin m, ∑ y : Fin m, ∑ u : Fin k, ∑ t : Fin k,
            star (z (finProdFinEquiv (x, u))) * blockMatrix A x y u t *
              z (finProdFinEquiv (y, t)) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hinner : ∀ u : Fin k,
            ∑ q : Fin (m * k), star (z (finProdFinEquiv (x, u))) *
              (A (finProdFinEquiv (x, u)) q * z q) =
            ∑ y : Fin m, ∑ t : Fin k,
              star (z (finProdFinEquiv (x, u))) * blockMatrix A x y u t *
                z (finProdFinEquiv (y, t)) := by
          intro u
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun t _ => by
            simp only [blockMatrix]; ring
        simp_rw [hinner]
        exact Finset.sum_comm
      rw [hsum]
      have hz_eval : ∀ x : Fin m, ∀ u : Fin k,
          z (finProdFinEquiv (x, u)) = if x = a then -w u else if x = b then v u else 0 := by
        intro x u
        dsimp only [z]
        rw [Equiv.symm_apply_apply]
      simp_rw [hz_eval]
      have hy_collapse : ∀ x : Fin m,
          (∑ y : Fin m, ∑ u : Fin k, ∑ t : Fin k,
            star (if x = a then -w u else if x = b then v u else 0) * blockMatrix A x y u t *
              (if y = a then -w t else if y = b then v t else 0)) =
          (∑ u : Fin k, ∑ t : Fin k,
            star (if x = a then -w u else if x = b then v u else 0) * blockMatrix A x a u t * (-w t)) +
          (∑ u : Fin k, ∑ t : Fin k,
            star (if x = a then -w u else if x = b then v u else 0) * blockMatrix A x b u t * v t) := by
        intro x
        have hstep : ∀ y : Fin m,
            (∑ u : Fin k, ∑ t : Fin k,
              star (if x = a then -w u else if x = b then v u else 0) * blockMatrix A x y u t *
                (if y = a then -w t else if y = b then v t else 0)) =
            if y = a then
              ∑ u : Fin k, ∑ t : Fin k,
                star (if x = a then -w u else if x = b then v u else 0) * blockMatrix A x y u t * (-w t)
            else if y = b then
              ∑ u : Fin k, ∑ t : Fin k,
                star (if x = a then -w u else if x = b then v u else 0) * blockMatrix A x y u t * v t
            else 0 := by
          intro y
          by_cases hya : y = a
          · subst hya; simp
          · by_cases hyb : y = b
            · subst hyb; simp [hya]
            · simp [hya, hyb]
        simp_rw [hstep]
        exact sum_ite_two hab _ _
      simp_rw [hy_collapse]
      have hx_collapse : ∀ x : Fin m,
          ((∑ u : Fin k, ∑ t : Fin k,
            star (if x = a then -w u else if x = b then v u else 0) * blockMatrix A x a u t * (-w t)) +
          (∑ u : Fin k, ∑ t : Fin k,
            star (if x = a then -w u else if x = b then v u else 0) * blockMatrix A x b u t * v t)) =
          if x = a then
            (∑ u : Fin k, ∑ t : Fin k, star (-w u) * blockMatrix A a a u t * (-w t)) +
            (∑ u : Fin k, ∑ t : Fin k, star (-w u) * blockMatrix A a b u t * v t)
          else if x = b then
            (∑ u : Fin k, ∑ t : Fin k, star (v u) * blockMatrix A b a u t * (-w t)) +
            (∑ u : Fin k, ∑ t : Fin k, star (v u) * blockMatrix A b b u t * v t)
          else 0 := by
        intro x
        by_cases hxa : x = a
        · subst hxa; simp
        · by_cases hxb : x = b
          · subst hxb; simp [hxa]
          · simp [hxa, hxb]
      simp_rw [hx_collapse]
      rw [sum_ite_two hab]
      rw [hdiag a, hdiag b, hba]
      have h_aa : ∑ u : Fin k, ∑ t : Fin k, star (-w u) * (1 : Matrix (Fin k) (Fin k) ℂ) u t * (-w t) =
          ((∑ i : Fin k, ‖w i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        have h1 : ∀ t : Fin k, star (-w u) * (1 : Matrix (Fin k) (Fin k) ℂ) u t * (-w t) =
            if u = t then star (w u) * w t else 0 := fun t => by
          by_cases h : u = t <;> simp [Matrix.one_apply, h]
        simp_rw [h1]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h_bb : ∑ u : Fin k, ∑ t : Fin k, star (v u) * (1 : Matrix (Fin k) (Fin k) ℂ) u t * v t =
          ((∑ j : Fin k, ‖v j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h_ab : ∑ u : Fin k, ∑ t : Fin k, star (-w u) * blockMatrix A a b u t * v t =
          -((∑ i : Fin k, ‖w i‖ ^ 2 : ℝ) : ℂ) := by
        have h1 : ∀ u : Fin k, ∑ t : Fin k, star (-w u) * blockMatrix A a b u t * v t =
            -(star (w u) * w u) := by
          intro u
          simp only [w, B, Matrix.mulVec, dotProduct, Finset.mul_sum, star_neg, neg_mul]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun t _ => by ring
        simp_rw [h1, Finset.sum_neg_distrib]
        congr 1
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h_ba : ∑ u : Fin k, ∑ t : Fin k, star (v u) * Bᴴ u t * (-w t) =
          -((∑ i : Fin k, ‖w i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Finset.sum_comm]
        have h1 : ∀ t : Fin k, ∑ u : Fin k, star (v u) * Bᴴ u t * (-w t) =
            -(star (w t) * w t) := by
          intro t
          have hst : star (w t) = ∑ u : Fin k, star (v u) * Bᴴ u t := by
            simp only [w, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum,
              star_mul']
            refine Finset.sum_congr rfl fun u _ => mul_comm _ _
          rw [hst, Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun u _ => by ring
        simp_rw [h1, Finset.sum_neg_distrib]
        congr 1
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h_aa, h_bb, h_ab, h_ba]
      push_cast
      ring
    rw [hquad, Complex.ofReal_re] at hre_nn
    linarith

/-! ### Section 2: Tensor-Power Contraction & Unified Bessel Permanent Bound -/

/-- Row-oriented permanent expansion `per(M) = ∑ σ, ∏ i, M i (σ i)`. -/
lemma permanent_eq_sum_row {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    M.permanent = ∑ σ : Equiv.Perm ι, ∏ i : ι, M i (σ i) := by
  unfold Matrix.permanent
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm ι))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Equiv.prod_comp σ]
  refine Finset.prod_congr rfl fun i _ => by simp

/-- `r`-th tensor power of `M : Matrix (Fin k) (Fin k) ℂ` acting on `(Fin r → Fin k) → ℂ`. -/
noncomputable def tensorPow {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (r : ℕ)
    (x : (Fin r → Fin k) → ℂ) : (Fin r → Fin k) → ℂ :=
  fun β => ∑ α : Fin r → Fin k, (∏ t : Fin r, M (β t) (α t)) * x α

lemma tensorPow_normSq_le {k : ℕ} {M : Matrix (Fin k) (Fin k) ℂ}
    (hM : IsContraction M) :
    ∀ (r : ℕ) (x : (Fin r → Fin k) → ℂ),
      ∑ β : Fin r → Fin k, ‖tensorPow M r x β‖ ^ 2 ≤ ∑ α : Fin r → Fin k, ‖x α‖ ^ 2 := by
  intro r
  induction r with
  | zero =>
    intro x
    have hfun : tensorPow M 0 x = x := by
      ext β
      simp only [tensorPow, Fin.prod_univ_zero, one_mul]
      rw [Fintype.sum_unique]
      congr 1
      ext i
      exact Fin.elim0 i
    rw [hfun]
  | succ r ih =>
    intro x
    let e : (Fin k × (Fin r → Fin k)) ≃ (Fin (r + 1) → Fin k) :=
      Fin.consEquiv (fun _ : Fin (r + 1) => Fin k)
    have he_eq : ∀ a₀ a', e (a₀, a') = Fin.cons a₀ a' := fun _ _ => rfl
    let y : Fin k → (Fin r → Fin k) → ℂ := fun b₀ a' =>
      ∑ a₀ : Fin k, M b₀ a₀ * x (Fin.cons a₀ a')
    have hfactor : ∀ b₀ : Fin k, ∀ b' : Fin r → Fin k,
        tensorPow M (r + 1) x (Fin.cons b₀ b') = tensorPow M r (y b₀) b' := by
      intro b₀ b'
      unfold tensorPow
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => ?_
      simp only [y, Finset.mul_sum, he_eq, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      refine Finset.sum_congr rfl fun a₀ _ => by ring
    calc ∑ β : Fin (r + 1) → Fin k, ‖tensorPow M (r + 1) x β‖ ^ 2
        = ∑ p : Fin k × (Fin r → Fin k), ‖tensorPow M (r + 1) x (e p)‖ ^ 2 :=
            (Equiv.sum_comp e _).symm
      _ = ∑ b₀ : Fin k, ∑ b' : Fin r → Fin k, ‖tensorPow M r (y b₀) b'‖ ^ 2 := by
            rw [Fintype.sum_prod_type (fun p : Fin k × (Fin r → Fin k) => ‖tensorPow M (r + 1) x (e p)‖ ^ 2)]
            refine Finset.sum_congr rfl fun b₀ _ => Finset.sum_congr rfl fun b' _ => ?_
            rw [he_eq, hfactor]
      _ ≤ ∑ b₀ : Fin k, ∑ a' : Fin r → Fin k, ‖y b₀ a'‖ ^ 2 :=
            Finset.sum_le_sum fun b₀ _ => ih (y b₀)
      _ = ∑ a' : Fin r → Fin k, ∑ b₀ : Fin k, ‖(M *ᵥ (fun a₀ => x (Fin.cons a₀ a'))) b₀‖ ^ 2 := by
            rw [Finset.sum_comm]
            rfl
      _ ≤ ∑ a' : Fin r → Fin k, ∑ a₀ : Fin k, ‖x (Fin.cons a₀ a')‖ ^ 2 :=
            Finset.sum_le_sum fun a' _ => hM (fun a₀ => x (Fin.cons a₀ a'))
      _ = ∑ α : Fin (r + 1) → Fin k, ‖x α‖ ^ 2 := by
            rw [Finset.sum_comm]
            have hrew : (∑ a₀ : Fin k, ∑ a' : Fin r → Fin k, ‖x (Fin.cons a₀ a')‖ ^ 2) =
                ∑ p : Fin k × (Fin r → Fin k), ‖x (e p)‖ ^ 2 :=
              (Fintype.sum_prod_type (fun p : Fin k × (Fin r → Fin k) => ‖x (e p)‖ ^ 2)).symm
            rw [hrew]
            exact Equiv.sum_comp e (fun α => ‖x α‖ ^ 2)

/-- Injective `r`-tuples in `Fin k` whose image equals `J`. -/
def injMapsOf {k : ℕ} (r : ℕ) (J : Finset (Fin k)) : Finset (Fin r → Fin k) :=
  Finset.univ.filter (fun α => Function.Injective α ∧ Finset.univ.image α = J)

lemma perm_submatrix_equiv_eq {k r : ℕ} (B : Matrix (Fin k) (Fin k) ℂ)
    {I J : Finset (Fin k)} (eI₁ eI₂ : Fin r ≃ I) (eJ₁ eJ₂ : Fin r ≃ J) :
    (B.submatrix (fun i => (eI₁ i).1) (fun j => (eJ₁ j).1)).permanent =
      (B.submatrix (fun i => (eI₂ i).1) (fun j => (eJ₂ j).1)).permanent := by
  simp only [permanent_eq_sum_row, Matrix.submatrix_apply]
  let πI : Equiv.Perm (Fin r) := eI₂.trans eI₁.symm
  let πJ : Equiv.Perm (Fin r) := eJ₂.trans eJ₁.symm
  let ePerm : Equiv.Perm (Fin r) ≃ Equiv.Perm (Fin r) :=
    (Equiv.mulLeft πJ).trans (Equiv.mulRight πI.symm)
  rw [← Equiv.sum_comp ePerm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Equiv.prod_comp πI]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 : (eI₁ (πI i)).1 = (eI₂ i).1 := by simp [πI]
  have h2 : (eJ₁ (ePerm σ (πI i))).1 = (eJ₂ (σ i)).1 := by
    simp [ePerm, πJ, Equiv.Perm.mul_apply]
  rw [h1, h2]

lemma injMapsOf_image_perm {k r : ℕ} {J : Finset (Fin k)} (eJ : Fin r ≃ J) :
    injMapsOf r J = Finset.univ.image (fun σ : Equiv.Perm (Fin r) => fun t => (eJ (σ t)).1) := by
  ext α
  simp only [injMapsOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨hinj, himg⟩
    have hmem : ∀ t : Fin r, α t ∈ J := fun t => by rw [← himg]; exact Finset.mem_image_of_mem α (Finset.mem_univ t)
    let f : Fin r → Fin r := fun t => eJ.symm ⟨α t, hmem t⟩
    have hfinj : Function.Injective f := by
      intro t₁ t₂ h
      have := eJ.symm.injective h
      exact hinj (congr_arg Subtype.val this)
    let σ : Equiv.Perm (Fin r) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    refine ⟨σ, ?_⟩
    ext t
    simp [σ, f]
  · rintro ⟨σ, rfl⟩
    refine ⟨?_, ?_⟩
    · intro t₁ t₂ h
      exact σ.injective (eJ.injective (Subtype.ext h))
    · ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, rfl⟩; exact (eJ (σ t)).2
      · intro hx
        refine ⟨σ.symm (eJ.symm ⟨x, hx⟩), ?_⟩
        simp

lemma injMapsOf_card {k r : ℕ} {J : Finset (Fin k)} (hJ : J.card = r) :
    (injMapsOf r J).card = r.factorial := by
  let eJ : Fin r ≃ J := (J.equivFinOfCardEq hJ).symm
  rw [injMapsOf_image_perm eJ, Finset.card_image_of_injective]
  · simp [Fintype.card_perm]
  · intro σ₁ σ₂ h
    ext t
    have ht := congr_fun h t
    have := eJ.injective (Subtype.ext ht)
    exact congr_arg Fin.val this

lemma injMapsOf_disjoint {k r : ℕ} {J₁ J₂ : Finset (Fin k)} (hne : J₁ ≠ J₂) :
    Disjoint (injMapsOf r J₁) (injMapsOf r J₂) := by
  rw [Finset.disjoint_left]
  intro α h₁ h₂
  simp only [injMapsOf, Finset.mem_filter] at h₁ h₂
  exact hne (h₁.2.2.symm.trans h₂.2.2)

lemma sum_injMapsOf_prod_eq_perm {k r : ℕ} (B : Matrix (Fin k) (Fin k) ℂ)
    {I J : Finset (Fin k)} (eI : Fin r ≃ I) (eJ : Fin r ≃ J)
    {β : Fin r → Fin k} (hβ : β ∈ injMapsOf r J) :
    (∑ α ∈ injMapsOf r I, ∏ t : Fin r, B (α t) (β t)) =
      (B.submatrix (fun i => (eI i).1) (fun j => (eJ j).1)).permanent := by
  rw [injMapsOf_image_perm eJ, Finset.mem_image] at hβ
  rcases hβ with ⟨τ, -, rfl⟩
  rw [injMapsOf_image_perm eI, Finset.sum_image]
  · simp only [permanent_eq_sum_row, Matrix.submatrix_apply]
    let ePerm : Equiv.Perm (Fin r) ≃ Equiv.Perm (Fin r) :=
      (Equiv.inv (Equiv.Perm (Fin r))).trans (Equiv.mulLeft τ)
    rw [← Equiv.sum_comp ePerm.symm]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [← Equiv.prod_comp (ePerm.symm ρ).symm]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 : (ePerm.symm ρ) ((ePerm.symm ρ).symm i) = i := by simp
    have h2 : τ ((ePerm.symm ρ).symm i) = ρ i := by
      have hsym : (ePerm.symm ρ).symm = τ⁻¹ * ρ := by
        change (ρ⁻¹ * τ)⁻¹ = τ⁻¹ * ρ
        rw [mul_inv_rev, inv_inv]
      rw [hsym, Equiv.Perm.mul_apply]
      simp
    rw [h1, h2]
  · intro σ₁ _ σ₂ _ h
    ext t
    exact congr_arg Fin.val (eI.injective (Subtype.ext (congr_fun h t)))

/-- Non-dependent squared norm of the `r × r` permanent submatrix `B[I | J]`. -/
noncomputable def submatrixPermNormSq {k : ℕ} (B : Matrix (Fin k) (Fin k) ℂ) (r : ℕ)
    (I J : Finset (Fin k)) : ℝ :=
  if h : I.card = r ∧ J.card = r then
    ‖(B.submatrix (fun i => ((I.equivFinOfCardEq h.1).symm i).1)
        (fun j => ((J.equivFinOfCardEq h.2).symm j).1)).permanent‖ ^ 2
  else 0

/-- **Unified Symmetrized-Tensor Bessel Bound:** For any `k × k` complex contraction `B` and any
    row subset `I` of cardinality `r`, the squared norms of all `r × r` permanent submatrices
    `B[I | J]` sum to at most `1`. -/
theorem bessel_perm_submatrix_sum_le_one {k r : ℕ} {B : Matrix (Fin k) (Fin k) ℂ}
    (hB : IsContraction B) {I : Finset (Fin k)} (hI : I.card = r) :
    ∑ J ∈ (Finset.univ : Finset (Fin k)).powersetCard r, submatrixPermNormSq B r I J ≤ 1 := by
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  set c : ℝ := 1 / Real.sqrt (r.factorial : ℝ)
  have hc_sq : c ^ 2 = (r.factorial : ℝ)⁻¹ := by
    simp only [c, one_div, inv_pow, Real.sq_sqrt (le_of_lt hfac_pos)]
  let f₀ : (Fin r → Fin k) → ℂ := fun α => if α ∈ injMapsOf r I then (c : ℂ) else 0
  have hf₀_norm : ∑ α : Fin r → Fin k, ‖f₀ α‖ ^ 2 = 1 := by
    have h1 : ∀ α, ‖f₀ α‖ ^ 2 = if α ∈ injMapsOf r I then (r.factorial : ℝ)⁻¹ else 0 := by
      intro α
      by_cases h : α ∈ injMapsOf r I
      · simp only [f₀, h, ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ c), hc_sq]
      · simp [f₀, h]
    simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      injMapsOf_card hI]
    exact mul_inv_cancel₀ hfac_pos.ne'
  have hT := tensorPow_normSq_le (isContraction_transpose hB) r f₀
  rw [hf₀_norm] at hT
  have hJ_sum : ∀ J ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
      submatrixPermNormSq B r I J =
        ∑ β ∈ injMapsOf r J, ‖tensorPow Bᵀ r f₀ β‖ ^ 2 := by
    intro J hJmem
    have hJ : J.card = r := (Finset.mem_powersetCard.mp hJmem).2
    let eI : Fin r ≃ I := (I.equivFinOfCardEq hI).symm
    let eJ : Fin r ≃ J := (J.equivFinOfCardEq hJ).symm
    have hterm : ∀ β ∈ injMapsOf r J,
        ‖tensorPow Bᵀ r f₀ β‖ ^ 2 =
          (r.factorial : ℝ)⁻¹ * ‖(B.submatrix (fun i => (eI i).1) (fun j => (eJ j).1)).permanent‖ ^ 2 := by
      intro β hβ
      have heval : tensorPow Bᵀ r f₀ β =
          (c : ℂ) * (B.submatrix (fun i => (eI i).1) (fun j => (eJ j).1)).permanent := by
        unfold tensorPow
        have hstep : ∀ α : Fin r → Fin k,
            (∏ t : Fin r, Bᵀ (β t) (α t)) * f₀ α =
            if α ∈ injMapsOf r I then (c : ℂ) * (∏ t : Fin r, B (α t) (β t)) else 0 := by
          intro α
          by_cases h : α ∈ injMapsOf r I
          · simp only [f₀, h, ↓reduceIte, Matrix.transpose_apply]; ring
          · simp [f₀, h]
        simp_rw [hstep, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
        rw [sum_injMapsOf_prod_eq_perm B eI eJ hβ]
      rw [heval, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ c), hc_sq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, injMapsOf_card hJ,
      ← mul_assoc, mul_inv_cancel₀ hfac_pos.ne', one_mul]
    simp only [submatrixPermNormSq, hI, hJ, and_self, ↓reduceDIte, eI, eJ]
  rw [Finset.sum_congr rfl hJ_sum]
  have hdisj : Set.PairwiseDisjoint (((Finset.univ : Finset (Fin k)).powersetCard r) : Set (Finset (Fin k))) (injMapsOf r) := by
    intro J₁ _ J₂ _ hne
    exact injMapsOf_disjoint hne
  rw [← Finset.sum_biUnion hdisj]
  calc ∑ β ∈ ((Finset.univ : Finset (Fin k)).powersetCard r).biUnion (injMapsOf r),
          ‖tensorPow Bᵀ r f₀ β‖ ^ 2
      ≤ ∑ β : Fin r → Fin k, ‖tensorPow Bᵀ r f₀ β‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    _ ≤ 1 := hT

/-- Every complex contraction `B ∈ ℂ^{k × k}` satisfies `‖per(B)‖ ≤ 1`. -/
theorem norm_perm_le_one_of_isContraction {k : ℕ} {B : Matrix (Fin k) (Fin k) ℂ}
    (hB : IsContraction B) : ‖B.permanent‖ ≤ 1 := by
  have hcard : (Finset.univ : Finset (Fin k)).card = k := Finset.card_fin k
  have h := bessel_perm_submatrix_sum_le_one hB hcard
  have hmem : (Finset.univ : Finset (Fin k)) ∈ (Finset.univ : Finset (Fin k)).powersetCard k :=
    Finset.mem_powersetCard.mpr ⟨Finset.Subset.refl _, hcard⟩
  have hle : submatrixPermNormSq B k Finset.univ Finset.univ ≤ 1 := by
    calc submatrixPermNormSq B k Finset.univ Finset.univ
        ≤ ∑ J ∈ (Finset.univ : Finset (Fin k)).powersetCard k,
            submatrixPermNormSq B k Finset.univ J :=
          Finset.single_le_sum (fun J _ => by unfold submatrixPermNormSq; split_ifs <;> positivity) hmem
      _ ≤ 1 := h
  have heq : submatrixPermNormSq B k Finset.univ Finset.univ = ‖B.permanent‖ ^ 2 := by
    simp only [submatrixPermNormSq, hcard, and_self, ↓reduceDIte]
    congr 2
    let eId : Fin k ≃ (Finset.univ : Finset (Fin k)) :=
      { toFun := fun i => ⟨i, Finset.mem_univ i⟩
        invFun := fun x => x.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hperm := perm_submatrix_equiv_eq B
      ((Finset.univ : Finset (Fin k)).equivFinOfCardEq hcard).symm eId
      ((Finset.univ : Finset (Fin k)).equivFinOfCardEq hcard).symm eId
    simpa [eId, Matrix.submatrix_id_id] using hperm
  rw [heq] at hle
  nlinarith [norm_nonneg B.permanent]

/-! ### Section 3: Exact 2-Row Identity, 2-Row Laplace Expansion, and Pillar 2 Theorems -/

/-- Ordered pairs `(j₁, j₂)` in `Fin k` with `j₁ < j₂`. -/
def pairs2 (k : ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.filter (fun p => p.1 < p.2)

/-- Exact 2-row complex permanent identity:
    `∑_{j₁ < j₂} ‖u_{j₁} v_{j₂} + u_{j₂} v_{j₁}‖^2 = ‖u‖^2 ‖v‖^2 + ‖⟨u, v⟩‖^2 - 2 ∑_j ‖u_j‖^2 ‖v_j‖^2`. -/
theorem two_row_sum_identity {k : ℕ} (u v : Fin k → ℂ) :
    ∑ p ∈ pairs2 k, ‖u p.1 * v p.2 + u p.2 * v p.1‖ ^ 2 =
      (∑ j : Fin k, ‖u j‖ ^ 2) * (∑ j : Fin k, ‖v j‖ ^ 2) +
        ‖∑ j : Fin k, star (u j) * v j‖ ^ 2 -
        2 * ∑ j : Fin k, ‖u j‖ ^ 2 * ‖v j‖ ^ 2 := by
  let f : Fin k → Fin k → ℝ := fun a b => ‖u a * v b + u b * v a‖ ^ 2
  have hsym : ∀ a b, f a b = f b a := fun a b => by simp only [f, add_comm]
  have hdouble : 2 * ∑ p ∈ pairs2 k, f p.1 p.2 =
      (∑ a : Fin k, ∑ b : Fin k, f a b) - ∑ a : Fin k, f a a := by
    have hsplit : ∑ a : Fin k, ∑ b : Fin k, f a b =
        (∑ p ∈ pairs2 k, f p.1 p.2) +
        (∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.2 < p.1), f p.1 p.2) +
        (∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 = p.2), f p.1 p.2) := by
      have h0 : ∑ a : Fin k, ∑ b : Fin k, f a b = ∑ p : Fin k × Fin k, f p.1 p.2 :=
        (Fintype.sum_prod_type (fun p : Fin k × Fin k => f p.1 p.2)).symm
      rw [h0]
      have h1 : (Finset.univ : Finset (Fin k × Fin k)) =
          pairs2 k ∪
          (Finset.univ.filter (fun p : Fin k × Fin k => p.2 < p.1)) ∪
          (Finset.univ.filter (fun p : Fin k × Fin k => p.1 = p.2)) := by
        ext ⟨a, b⟩
        simp only [pairs2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases lt_trichotomy a b with h | h | h <;> simp [h]
      have hd1 : Disjoint (pairs2 k) (Finset.univ.filter (fun p : Fin k × Fin k => p.2 < p.1)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [pairs2, Finset.mem_filter] at h1 h2; exact lt_asymm h1.2 h2.2
      have hd2 : Disjoint (pairs2 k ∪ Finset.univ.filter (fun p : Fin k × Fin k => p.2 < p.1))
          (Finset.univ.filter (fun p : Fin k × Fin k => p.1 = p.2)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [pairs2, Finset.mem_union, Finset.mem_filter] at h1 h2
        rcases h1 with h1 | h1
        · exact (ne_of_lt h1.2) h2.2
        · exact (ne_of_gt h1.2) h2.2
      conv_lhs => rw [h1]
      rw [Finset.sum_union hd2, Finset.sum_union hd1]
    have hgt : ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.2 < p.1), f p.1 p.2 =
        ∑ p ∈ pairs2 k, f p.1 p.2 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp; simp only [pairs2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)
      · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩
        simp only [pairs2, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq
      · intro p _; exact hsym p.1 p.2
    have hdiag : ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 = p.2), f p.1 p.2 =
        ∑ a : Fin k, f a a := by
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext h (hp₁.2.symm.trans (h.trans hp₂.2))
      · intro a _; refine ⟨(a, a), by simp, rfl⟩
      · intro p hp
        simp only [Finset.mem_filter] at hp
        dsimp only
        rw [hp.2]
    linarith
  have hterm_expand : ∀ a b : Fin k,
      f a b = ‖u a‖ ^ 2 * ‖v b‖ ^ 2 + ‖u b‖ ^ 2 * ‖v a‖ ^ 2 +
        2 * ((star (u b) * v b) * star (star (u a) * v a)).re := by
    intro a b
    have hre : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z => by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    dsimp only [f]
    rw [hre]
    have hmul : (u a * v b + u b * v a) * star (u a * v b + u b * v a) =
        ((‖u a‖ ^ 2 * ‖v b‖ ^ 2 + ‖u b‖ ^ 2 * ‖v a‖ ^ 2 : ℝ) : ℂ) +
        (star (u b) * v b) * star (star (u a) * v a) +
        star ((star (u b) * v b) * star (star (u a) * v a)) := by
      simp only [star_add, star_mul', star_star]
      have hsq : ∀ z : ℂ, z * star z = ((‖z‖ : ℝ) : ℂ) ^ 2 := fun z => by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have h1 := hsq (u a); have h2 := hsq (v b); have h3 := hsq (u b); have h4 := hsq (v a)
      push_cast
      rw [← h1, ← h2, ← h3, ← h4]
      ring
    rw [hmul, Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.star_def,
      Complex.conj_re]
    ring
  have hall : ∑ a : Fin k, ∑ b : Fin k, f a b =
      2 * ((∑ j : Fin k, ‖u j‖ ^ 2) * (∑ j : Fin k, ‖v j‖ ^ 2) +
        ‖∑ j : Fin k, star (u j) * v j‖ ^ 2) := by
    simp_rw [hterm_expand, Finset.sum_add_distrib]
    have hs1 : ∑ a : Fin k, ∑ b : Fin k, ‖u a‖ ^ 2 * ‖v b‖ ^ 2 =
        (∑ j : Fin k, ‖u j‖ ^ 2) * (∑ j : Fin k, ‖v j‖ ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    have hs2 : ∑ a : Fin k, ∑ b : Fin k, ‖u b‖ ^ 2 * ‖v a‖ ^ 2 =
        (∑ j : Fin k, ‖u j‖ ^ 2) * (∑ j : Fin k, ‖v j‖ ^ 2) := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
    have hs3 : ∑ a : Fin k, ∑ b : Fin k,
        2 * ((star (u b) * v b) * star (star (u a) * v a)).re =
        2 * ‖∑ j : Fin k, star (u j) * v j‖ ^ 2 := by
      simp_rw [← Finset.mul_sum]
      congr 1
      have hre_sum : (∑ a : Fin k, ∑ b : Fin k,
          ((star (u b) * v b) * star (star (u a) * v a)).re) =
          ((∑ b : Fin k, star (u b) * v b) * star (∑ a : Fin k, star (u a) * v a)).re := by
        rw [star_sum, Finset.sum_mul, Complex.re_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum, Complex.re_sum]
      rw [hre_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hs1, hs2, hs3]
    ring
  have hdiag : ∑ a : Fin k, f a a = 4 * ∑ j : Fin k, ‖u j‖ ^ 2 * ‖v j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [f]
    have h2 : u a * v a + u a * v a = (2 : ℂ) * (u a * v a) := by ring
    rw [h2, norm_mul, norm_mul, Complex.norm_ofNat]
    ring
  linarith

/-- Sharp 2-row Cauchy–Schwarz upper bound: for `k ≥ 2`,
    `∑_{j₁ < j₂} ‖u_{j₁} v_{j₂} + u_{j₂} v_{j₁}‖^2 ≤ (2 - 2 / k) ‖u‖^2 ‖v‖^2`. -/
theorem two_row_sum_le {k : ℕ} (hk : 2 ≤ k) (u v : Fin k → ℂ) :
    ∑ p ∈ pairs2 k, ‖u p.1 * v p.2 + u p.2 * v p.1‖ ^ 2 ≤
      (2 - 2 / (k : ℝ)) * (∑ j : Fin k, ‖u j‖ ^ 2) * (∑ j : Fin k, ‖v j‖ ^ 2) := by
  rw [two_row_sum_identity]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hip_le_diag : ‖∑ j : Fin k, star (u j) * v j‖ ^ 2 ≤
      (k : ℝ) * ∑ j : Fin k, ‖u j‖ ^ 2 * ‖v j‖ ^ 2 := by
    have h1 : ‖∑ j : Fin k, star (u j) * v j‖ ≤ ∑ j : Fin k, ‖u j‖ * ‖v j‖ := by
      calc ‖∑ j : Fin k, star (u j) * v j‖
          ≤ ∑ j : Fin k, ‖star (u j) * v j‖ := norm_sum_le _ _
        _ = ∑ j : Fin k, ‖u j‖ * ‖v j‖ := by
            refine Finset.sum_congr rfl fun j _ => by rw [norm_mul, norm_star]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
      (fun _ => (1 : ℝ)) (fun j => ‖u j‖ * ‖v j‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, mul_pow] at h2
    have hnn : 0 ≤ ‖∑ j : Fin k, star (u j) * v j‖ := norm_nonneg _
    nlinarith
  have hdiag_lb : (2 / (k : ℝ)) * ‖∑ j : Fin k, star (u j) * v j‖ ^ 2 ≤
      2 * ∑ j : Fin k, ‖u j‖ ^ 2 * ‖v j‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos]
    linarith
  have hcs := complex_cauchy_schwarz u v
  have hc_nn : 0 ≤ 1 - 2 / (k : ℝ) := by
    rw [sub_nonneg, div_le_one hk_pos]; linarith
  have hstep : (1 - 2 / (k : ℝ)) * ‖∑ j : Fin k, star (u j) * v j‖ ^ 2 ≤
      (1 - 2 / (k : ℝ)) * ((∑ j : Fin k, ‖u j‖ ^ 2) * (∑ j : Fin k, ‖v j‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left hcs hc_nn
  linarith

/-- Non-dependent `(k - 2) × (k - 2)` permanent minor deleting rows `{l₁, l₂}` and cols `{j₁, j₂}`. -/
noncomputable def minorPerm2 {k : ℕ} (B : Matrix (Fin k) (Fin k) ℂ)
    (l₁ l₂ j₁ j₂ : Fin k) : ℂ :=
  let I := (Finset.univ.erase l₁).erase l₂
  let J := (Finset.univ.erase j₁).erase j₂
  if h : I.card = k - 2 ∧ J.card = k - 2 then
    (B.submatrix (fun i => ((I.equivFinOfCardEq h.1).symm i).1)
      (fun j => ((J.equivFinOfCardEq h.2).symm j).1)).permanent
  else 0

lemma card_erase_erase_eq {k : ℕ} {a b : Fin k} (hab : a ≠ b) :
    ((Finset.univ.erase a).erase b).card = k - 2 := by
  have hb : b ∈ (Finset.univ : Finset (Fin k)).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ, Fintype.card_fin]
  omega

/-- Exact 2-row Laplace expansion of `B.permanent` along rows `l₁ < l₂`. -/
theorem laplace_two_row {k : ℕ} (B : Matrix (Fin k) (Fin k) ℂ) {l₁ l₂ : Fin k} (hl : l₁ < l₂) :
    B.permanent =
      ∑ p ∈ pairs2 k, (B l₁ p.1 * B l₂ p.2 + B l₁ p.2 * B l₂ p.1) *
        minorPerm2 B l₁ l₂ p.1 p.2 := by
  have hl_ne : l₁ ≠ l₂ := ne_of_lt hl
  let I : Finset (Fin k) := (Finset.univ.erase l₁).erase l₂
  have hI : I.card = k - 2 := card_erase_erase_eq hl_ne
  let eI : Fin (k - 2) ≃ I := (I.equivFinOfCardEq hI).symm
  -- Partition `S_k` by the ordered pair `(min (σ l₁) (σ l₂), max (σ l₁) (σ l₂)) ∈ pairs2 k`
  let key : Equiv.Perm (Fin k) → Fin k × Fin k := fun σ =>
    if σ l₁ < σ l₂ then (σ l₁, σ l₂) else (σ l₂, σ l₁)
  have hkey_mem : ∀ σ : Equiv.Perm (Fin k), key σ ∈ pairs2 k := by
    intro σ
    have hne : σ l₁ ≠ σ l₂ := fun h => hl_ne (σ.injective h)
    simp only [key, pairs2, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) hne.symm
  rw [permanent_eq_sum_row]
  rw [← Finset.sum_fiberwise_of_maps_to (fun σ _ => hkey_mem σ)]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  have hp_ne : p.1 ≠ p.2 := ne_of_lt hp_lt
  let J : Finset (Fin k) := (Finset.univ.erase p.1).erase p.2
  have hJ : J.card = k - 2 := card_erase_erase_eq hp_ne
  let eJ : Fin (k - 2) ≃ J := (J.equivFinOfCardEq hJ).symm
  have hminor : minorPerm2 B l₁ l₂ p.1 p.2 =
      (B.submatrix (fun i => (eI i).1) (fun j => (eJ j).1)).permanent := by
    simp only [minorPerm2, I, J, hI, hJ, and_self, ↓reduceDIte, eI, eJ]
  rw [hminor]
  -- Split the fiber `{σ | key σ = p}` into `F₁ = {σ | σ l₁ = p.1 ∧ σ l₂ = p.2}` and `F₂ = {σ | σ l₁ = p.2 ∧ σ l₂ = p.1}`
  let F₁ := (Finset.univ : Finset (Equiv.Perm (Fin k))).filter (fun σ => σ l₁ = p.1 ∧ σ l₂ = p.2)
  let F₂ := (Finset.univ : Finset (Equiv.Perm (Fin k))).filter (fun σ => σ l₁ = p.2 ∧ σ l₂ = p.1)
  have hfib : (Finset.univ : Finset (Equiv.Perm (Fin k))).filter (fun σ => key σ = p) = F₁ ∪ F₂ := by
    ext σ
    simp only [F₁, F₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, key]
    constructor
    · intro h
      split_ifs at h with hlt
      · left; exact ⟨congr_arg Prod.fst h, congr_arg Prod.snd h⟩
      · right; exact ⟨congr_arg Prod.snd h, congr_arg Prod.fst h⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [h1, h2, if_pos hp_lt]
      · rw [h1, h2, if_neg (not_lt.mpr (le_of_lt hp_lt))]
  have hdisj : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    simp only [F₁, F₂, Finset.mem_filter] at h1 h2
    exact hp_ne (h1.2.1.symm.trans h2.2.1)
  rw [hfib, Finset.sum_union hdisj, add_mul]
  -- Helper: extend any `τ : Equiv.Perm (Fin (k - 2))` to `Equiv.Perm (Fin k)` mapping `(l₁, l₂) ↦ (q₁, q₂)`
  have hbranch : ∀ (q₁ q₂ : Fin k), q₁ ≠ q₂ →
      ((Finset.univ.erase q₁).erase q₂ = J) →
      (∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))).filter (fun σ => σ l₁ = q₁ ∧ σ l₂ = q₂),
        ∏ i : Fin k, B i (σ i)) =
      B l₁ q₁ * B l₂ q₂ * (B.submatrix (fun i => (eI i).1) (fun j => (eJ j).1)).permanent := by
    intro q₁ q₂ hq_ne hqJ
    rw [permanent_eq_sum_row, Finset.mul_sum]
    -- Bijection `Equiv.Perm (Fin (k - 2)) → {σ | σ l₁ = q₁ ∧ σ l₂ = q₂}`
    let mkPerm : Equiv.Perm (Fin (k - 2)) → Equiv.Perm (Fin k) := fun τ =>
      Equiv.ofBijective
        (fun x : Fin k =>
          if h1 : x = l₁ then q₁
          else if h2 : x = l₂ then q₂
          else (eJ (τ (eI.symm ⟨x, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ x⟩⟩⟩))).1)
        (Finite.injective_iff_bijective.mp (by
          intro x y hxy
          by_cases hx1 : x = l₁
          · by_cases hy1 : y = l₁
            · exact hx1.trans hy1.symm
            · by_cases hy2 : y = l₂
              · simp [hx1, hy2, hl_ne.symm] at hxy; exact (hq_ne hxy).elim
              · simp only [hx1, hy1, hy2, ↓reduceDIte] at hxy
                have hy_mem : y ∈ I := Finset.mem_erase.mpr ⟨hy2, Finset.mem_erase.mpr ⟨hy1, Finset.mem_univ y⟩⟩
                have hmem := (eJ (τ (eI.symm ⟨y, hy_mem⟩))).2
                rw [← hxy] at hmem
                rw [← hqJ] at hmem
                simp [Finset.mem_erase] at hmem
          · by_cases hx2 : x = l₂
            · by_cases hy1 : y = l₁
              · simp [hx2, hy1, hl_ne.symm] at hxy; exact (hq_ne hxy.symm).elim
              · by_cases hy2 : y = l₂
                · exact hx2.trans hy2.symm
                · simp only [hx2, hy1, hy2, hl_ne.symm, ↓reduceDIte] at hxy
                  have hy_mem : y ∈ I := Finset.mem_erase.mpr ⟨hy2, Finset.mem_erase.mpr ⟨hy1, Finset.mem_univ y⟩⟩
                  have hmem := (eJ (τ (eI.symm ⟨y, hy_mem⟩))).2
                  rw [← hxy] at hmem
                  rw [← hqJ] at hmem
                  simp [Finset.mem_erase] at hmem
            · by_cases hy1 : y = l₁
              · simp only [hx1, hx2, hy1, ↓reduceDIte] at hxy
                have hx_mem : x ∈ I := Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr ⟨hx1, Finset.mem_univ x⟩⟩
                have hmem := (eJ (τ (eI.symm ⟨x, hx_mem⟩))).2
                rw [hxy] at hmem
                rw [← hqJ] at hmem
                simp [Finset.mem_erase] at hmem
              · by_cases hy2 : y = l₂
                · simp only [hx1, hx2, hy2, hl_ne.symm, ↓reduceDIte] at hxy
                  have hx_mem : x ∈ I := Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr ⟨hx1, Finset.mem_univ x⟩⟩
                  have hmem := (eJ (τ (eI.symm ⟨x, hx_mem⟩))).2
                  rw [hxy] at hmem
                  rw [← hqJ] at hmem
                  simp [Finset.mem_erase] at hmem
                · simp only [hx1, hx2, hy1, hy2, ↓reduceDIte] at hxy
                  have h1 := eI.symm.injective (τ.injective (eJ.injective (Subtype.ext hxy)))
                  exact congr_arg Subtype.val h1))
    refine (Finset.sum_bij (fun τ _ => mkPerm τ) ?_ ?_ ?_ ?_).symm
    · intro τ _
      simp only [Finset.mem_filter, Finset.mem_univ, mkPerm, Equiv.ofBijective_apply,
        ↓reduceDIte, hl_ne.symm, and_self]
    · intro τ₁ _ τ₂ _ h
      ext r
      have hr_mem := (eI r).2
      have hne2 : (eI r).1 ≠ l₂ := (Finset.mem_erase.mp hr_mem).1
      have hne1 : (eI r).1 ≠ l₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr_mem).2).1
      have happ := congr_arg (fun g : Equiv.Perm (Fin k) => g (eI r).1) h
      simp only [mkPerm, Equiv.ofBijective_apply, hne1, hne2, ↓reduceDIte] at happ
      have hsub : (⟨(eI r).1, Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1, Finset.mem_univ _⟩⟩⟩ : I) = eI r :=
        Subtype.ext rfl
      rw [hsub, Equiv.symm_apply_apply] at happ
      exact congr_arg Fin.val (eJ.injective (Subtype.ext happ))
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      have hmaps : ∀ r : Fin (k - 2), σ (eI r).1 ∈ J := by
        intro r
        rw [← hqJ]
        have hr := (eI r).2
        have hne2 : (eI r).1 ≠ l₂ := (Finset.mem_erase.mp hr).1
        have hne1 : (eI r).1 ≠ l₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
        · intro heq; exact hne2 (σ.injective (heq.trans hσ.2.symm))
        · intro heq; exact hne1 (σ.injective (heq.trans hσ.1.symm))
      let f : Fin (k - 2) → Fin (k - 2) := fun r => eJ.symm ⟨σ (eI r).1, hmaps r⟩
      have hfinj : Function.Injective f := fun r₁ r₂ h =>
        eI.injective (Subtype.ext (σ.injective (congr_arg Subtype.val (eJ.symm.injective h))))
      let τ : Equiv.Perm (Fin (k - 2)) :=
        Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
      refine ⟨τ, Finset.mem_univ _, ?_⟩
      ext x
      by_cases hx1 : x = l₁
      · subst hx1; simp [mkPerm, hσ.1]
      · by_cases hx2 : x = l₂
        · subst hx2; simp [mkPerm, hx1, hσ.2]
        · simp only [mkPerm, Equiv.ofBijective_apply, hx1, hx2, ↓reduceDIte, τ, f,
            Equiv.apply_symm_apply]
    · intro τ _
      -- Split `∏ i : Fin k` into `l₁`, `l₂`, and `I`
      have huniv : (Finset.univ : Finset (Fin k)) = insert l₁ (insert l₂ I) := by
        ext x
        simp only [I, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ]
        by_cases h1 : x = l₁ <;> by_cases h2 : x = l₂ <;> simp [h1, h2]
      have hl1_not : l₁ ∉ insert l₂ I := by
        simp [I, hl_ne]
      have hl2_not : l₂ ∉ I := by
        simp [I]
      conv_rhs => rw [huniv]
      rw [Finset.prod_insert hl1_not, Finset.prod_insert hl2_not, ← mul_assoc]
      have hm1 : mkPerm τ l₁ = q₁ := by simp [mkPerm]
      have hm2 : mkPerm τ l₂ = q₂ := by simp [mkPerm, hl_ne.symm]
      rw [hm1, hm2]
      congr 1
      have hattach : (∏ x ∈ I, B x (mkPerm τ x)) = ∏ x : I, B x.1 (mkPerm τ x.1) := by
        rw [← Finset.prod_attach I (fun x => B x (mkPerm τ x))]
        rfl
      rw [hattach, ← Equiv.prod_comp eI]
      refine Finset.prod_congr rfl fun r _ => ?_
      have hr := (eI r).2
      have hne2 : (eI r).1 ≠ l₂ := (Finset.mem_erase.mp hr).1
      have hne1 : (eI r).1 ≠ l₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      simp only [Matrix.submatrix_apply, mkPerm, Equiv.ofBijective_apply, hne1, hne2, ↓reduceDIte]
      have hsub : (⟨(eI r).1, Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1, Finset.mem_univ _⟩⟩⟩ : I) = eI r :=
        Subtype.ext rfl
      rw [hsub, Equiv.symm_apply_apply]
  have h1 := hbranch p.1 p.2 hp_ne rfl
  have h2 := hbranch p.2 p.1 hp_ne.symm (by simp only [J]; exact Finset.erase_right_comm)
  rw [h1, h2]

/-- Bessel bound on all `(k - 2) × (k - 2)` permanent minors along fixed rows `l₁ < l₂`. -/
lemma bessel_minorPerm2_sum_le_one {k : ℕ} {B : Matrix (Fin k) (Fin k) ℂ}
    (hB : IsContraction B) {l₁ l₂ : Fin k} (hl : l₁ < l₂) :
    ∑ p ∈ pairs2 k, ‖minorPerm2 B l₁ l₂ p.1 p.2‖ ^ 2 ≤ 1 := by
  let I : Finset (Fin k) := (Finset.univ.erase l₁).erase l₂
  have hI : I.card = k - 2 := card_erase_erase_eq (ne_of_lt hl)
  have hbess := bessel_perm_submatrix_sum_le_one hB hI
  let φ : Fin k × Fin k → Finset (Fin k) := fun p => (Finset.univ.erase p.1).erase p.2
  have hφ_mem : ∀ p ∈ pairs2 k, φ p ∈ (Finset.univ : Finset (Fin k)).powersetCard (k - 2) := by
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_erase_erase_eq (ne_of_lt hlt)⟩
  have hφ_inj : Set.InjOn φ (pairs2 k : Set (Fin k × Fin k)) := by
    intro p₁ hp₁ p₂ hp₂ hEq
    have hlt₁ : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
    have hlt₂ : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
    have hset : ({p₁.1, p₁.2} : Finset (Fin k)) = {p₂.1, p₂.2} := by
      ext x
      have hnot := congr_arg (fun s : Finset (Fin k) => x ∉ s) hEq
      simp only [φ, Finset.mem_erase, Finset.mem_univ, and_true, not_and_or, not_not,
        Finset.mem_insert, Finset.mem_singleton] at hnot ⊢
      tauto
    have h1mem : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin k)) := by rw [← hset]; simp
    have h2mem : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin k)) := by rw [← hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1mem h2mem
    rcases h1mem with h1 | h1 <;> rcases h2mem with h2 | h2
    · exact ((ne_of_lt hlt₁) (h1.trans h2.symm)).elim
    · exact Prod.ext h1 h2
    · exact (lt_asymm hlt₁ (h1 ▸ h2 ▸ hlt₂)).elim
    · exact ((ne_of_lt hlt₁) (h1.trans h2.symm)).elim
  have hterm : ∀ p ∈ pairs2 k,
      ‖minorPerm2 B l₁ l₂ p.1 p.2‖ ^ 2 = submatrixPermNormSq B (k - 2) I (φ p) := by
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hJ : (φ p).card = k - 2 := card_erase_erase_eq (ne_of_lt hlt)
    simp only [minorPerm2, submatrixPermNormSq, I, φ, hI, hJ, and_self, ↓reduceDIte]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_image (fun p₁ hp₁ p₂ hp₂ h => hφ_inj hp₁ hp₂ h)]
  calc ∑ J ∈ (pairs2 k).image φ, submatrixPermNormSq B (k - 2) I J
      ≤ ∑ J ∈ (Finset.univ : Finset (Fin k)).powersetCard (k - 2),
          submatrixPermNormSq B (k - 2) I J := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro J hJ
          rcases Finset.mem_image.mp hJ with ⟨p, hp, rfl⟩
          exact hφ_mem p hp
        · intro J _ _
          unfold submatrixPermNormSq
          split_ifs <;> positivity
    _ ≤ 1 := hbess

/-- Pairwise row-norm contraction bound: for `k ≥ 2`, `IsContraction B`, and `l₁ ≠ l₂`,
    `‖per(B)‖^2 ≤ (2 - 2 / k) * ‖B[l₁, :]‖_2^2 * ‖B[l₂, :]‖_2^2`. -/
theorem norm_perm_sq_le_two_row {k : ℕ} (hk : 2 ≤ k) {B : Matrix (Fin k) (Fin k) ℂ}
    (hB : IsContraction B) {l₁ l₂ : Fin k} (hl : l₁ ≠ l₂) :
    ‖B.permanent‖ ^ 2 ≤ (2 - 2 / (k : ℝ)) * rowNormSq B l₁ * rowNormSq B l₂ := by
  wlog hlt : l₁ < l₂ generalizing l₁ l₂
  · have hlt' : l₂ < l₁ := lt_of_le_of_ne (not_lt.mp hlt) hl.symm
    have h := this hl.symm hlt'
    linarith
  rw [laplace_two_row B hlt]
  have hcs := complex_cauchy_schwarz_finset (pairs2 k)
    (fun p => B l₁ p.1 * B l₂ p.2 + B l₁ p.2 * B l₂ p.1)
    (fun p => minorPerm2 B l₁ l₂ p.1 p.2)
  have h2row := two_row_sum_le hk (fun j => B l₁ j) (fun j => B l₂ j)
  have hbess := bessel_minorPerm2_sum_le_one hB hlt
  have hnn1 : 0 ≤ ∑ p ∈ pairs2 k, ‖B l₁ p.1 * B l₂ p.2 + B l₁ p.2 * B l₂ p.1‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnn2 : 0 ≤ ∑ p ∈ pairs2 k, ‖minorPerm2 B l₁ l₂ p.1 p.2‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ‖∑ p ∈ pairs2 k, (B l₁ p.1 * B l₂ p.2 + B l₁ p.2 * B l₂ p.1) *
          minorPerm2 B l₁ l₂ p.1 p.2‖ ^ 2
      ≤ (∑ p ∈ pairs2 k, ‖B l₁ p.1 * B l₂ p.2 + B l₁ p.2 * B l₂ p.1‖ ^ 2) *
          (∑ p ∈ pairs2 k, ‖minorPerm2 B l₁ l₂ p.1 p.2‖ ^ 2) := hcs
    _ ≤ (∑ p ∈ pairs2 k, ‖B l₁ p.1 * B l₂ p.2 + B l₁ p.2 * B l₂ p.1‖ ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hbess hnn1
    _ = ∑ p ∈ pairs2 k, ‖B l₁ p.1 * B l₂ p.2 + B l₁ p.2 * B l₂ p.1‖ ^ 2 := mul_one _
    _ ≤ (2 - 2 / (k : ℝ)) * rowNormSq B l₁ * rowNormSq B l₂ := h2row

/-- **Pillar 2 (All `k ≥ 2` Contraction-Permanent Bound):**
    For every `k ≥ 2` and complex contraction `B ∈ ℂ^{k × k}`,
    `‖per(B)‖ ≤ √(2 - 2 / k) * (∏_l ‖B[l, :]‖_2^2)^{1/k}`. -/
theorem pillar2_contraction_perm_bound {k : ℕ} (hk : 2 ≤ k) {B : Matrix (Fin k) (Fin k) ℂ}
    (hB : IsContraction B) :
    ‖B.permanent‖ ≤
      Real.sqrt (2 - 2 / (k : ℝ)) * (∏ l : Fin k, rowNormSq B l) ^ (1 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hc_pos : 0 < 2 - 2 / (k : ℝ) := by
    have : 2 / (k : ℝ) ≤ 1 := by rw [div_le_one hk_pos]; linarith
    linarith
  have hprod_nn : 0 ≤ ∏ l : Fin k, rowNormSq B l :=
    Finset.prod_nonneg fun l _ => rowNormSq_nonneg B l
  -- Multiply `‖per(B)‖^2 ≤ (2 - 2/k) * r_{l₁}^2 * r_{l₂}^2` over all ordered distinct pairs `(l₁, l₂)`
  let D : Finset (Fin k × Fin k) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have hD_card : D.card = k * (k - 1) := by
    have h1 : D = (Finset.univ.sigma (fun l₁ : Fin k => (Finset.univ : Finset (Fin k)).erase l₁)).map
        ⟨fun s => (s.1, s.2), fun _ _ h => Sigma.ext (congr_arg Prod.fst h) (heq_of_eq (congr_arg Prod.snd h))⟩ := by
      ext ⟨a, b⟩
      simp [D, eq_comm]
    rw [h1, Finset.card_map, Finset.card_sigma]
    simp [Finset.card_erase_of_mem]
  have hprod_bound :
      ∏ _p ∈ D, ‖B.permanent‖ ^ 2 ≤
        ∏ p ∈ D, ((2 - 2 / (k : ℝ)) * rowNormSq B p.1 * rowNormSq B p.2) := by
    refine Finset.prod_le_prod (fun _ _ => sq_nonneg _) fun p hp => ?_
    exact norm_perm_sq_le_two_row hk hB (Finset.mem_filter.mp hp).2
  rw [Finset.prod_const, hD_card] at hprod_bound
  have hrhs_eval :
      ∏ p ∈ D, ((2 - 2 / (k : ℝ)) * rowNormSq B p.1 * rowNormSq B p.2) =
        (2 - 2 / (k : ℝ)) ^ (k * (k - 1)) * (∏ l : Fin k, rowNormSq B l) ^ (2 * (k - 1)) := by
    have hsplit : ∏ p ∈ D, ((2 - 2 / (k : ℝ)) * rowNormSq B p.1 * rowNormSq B p.2) =
        (∏ _p ∈ D, (2 - 2 / (k : ℝ))) * (∏ p ∈ D, rowNormSq B p.1) * (∏ p ∈ D, rowNormSq B p.2) := by
      simp_rw [Finset.prod_mul_distrib]
    rw [hsplit, Finset.prod_const, hD_card]
    have hp1 : ∏ p ∈ D, rowNormSq B p.1 = (∏ l : Fin k, rowNormSq B l) ^ (k - 1) := by
      have hmap : D = (Finset.univ.sigma (fun l₁ : Fin k => (Finset.univ : Finset (Fin k)).erase l₁)).map
          ⟨fun s => (s.1, s.2), fun _ _ h => Sigma.ext (congr_arg Prod.fst h) (heq_of_eq (congr_arg Prod.snd h))⟩ := by
        ext ⟨a, b⟩; simp [D, eq_comm]
      rw [hmap, Finset.prod_map, Finset.prod_sigma]
      simp [Finset.prod_const, Finset.card_erase_of_mem, Finset.prod_pow]
    have hp2 : ∏ p ∈ D, rowNormSq B p.2 = (∏ l : Fin k, rowNormSq B l) ^ (k - 1) := by
      have hswap : ∏ p ∈ D, rowNormSq B p.2 = ∏ p ∈ D, rowNormSq B p.1 := by
        refine Finset.prod_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro p hp; simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.symm
        · intro p₁ _ p₂ _ h
          exact Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)
        · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩
          simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq.symm
        · intro _ _; rfl
      rw [hswap, hp1]
    rw [hp1, hp2, mul_assoc, ← pow_add]
    have : k - 1 + (k - 1) = 2 * (k - 1) := by omega
    rw [this]
  rw [hrhs_eval] at hprod_bound
  -- Rewrite LHS as `((‖B.permanent‖^k)^2)^(k-1)` and compare `2 * (k - 1)`-th powers
  have hm_pos : 0 < 2 * (k - 1) := by omega
  have hpow_lhs : (‖B.permanent‖ ^ 2) ^ (k * (k - 1)) =
      (‖B.permanent‖ ^ k) ^ (2 * (k - 1)) := by
    rw [← pow_mul, ← pow_mul]
    congr 1; ring
  have hpow_rhs : (2 - 2 / (k : ℝ)) ^ (k * (k - 1)) * (∏ l : Fin k, rowNormSq B l) ^ (2 * (k - 1)) =
      (Real.sqrt (2 - 2 / (k : ℝ)) ^ k * (∏ l : Fin k, rowNormSq B l)) ^ (2 * (k - 1)) := by
    rw [mul_pow]
    congr 1
    conv_rhs => rw [← pow_mul, show k * (2 * (k - 1)) = 2 * (k * (k - 1)) by ring, pow_mul,
      Real.sq_sqrt (le_of_lt hc_pos)]
  rw [hpow_lhs, hpow_rhs] at hprod_bound
  have hbase : ‖B.permanent‖ ^ k ≤
      Real.sqrt (2 - 2 / (k : ℝ)) ^ k * (∏ l : Fin k, rowNormSq B l) := by
    by_contra hlt
    push_neg at hlt
    have hnn : 0 ≤ Real.sqrt (2 - 2 / (k : ℝ)) ^ k * (∏ l : Fin k, rowNormSq B l) := by positivity
    have := pow_lt_pow_left₀ hlt hnn hm_pos.ne'
    linarith
  have hgoal_pow : ‖B.permanent‖ ^ k ≤
      (Real.sqrt (2 - 2 / (k : ℝ)) * (∏ l : Fin k, rowNormSq B l) ^ (1 / (k : ℝ))) ^ k := by
    rw [mul_pow]
    have hrpow : ((∏ l : Fin k, rowNormSq B l) ^ (1 / (k : ℝ))) ^ k =
        ∏ l : Fin k, rowNormSq B l := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_nn, one_div, inv_mul_cancel₀ hk_pos.ne',
        Real.rpow_one]
    rw [hrpow]
    exact hbase
  by_contra hlt
  push_neg at hlt
  have hnn : 0 ≤ Real.sqrt (2 - 2 / (k : ℝ)) * (∏ l : Fin k, rowNormSq B l) ^ (1 / (k : ℝ)) := by
    positivity
  have := pow_lt_pow_left₀ hlt hnn (by omega : k ≠ 0)
  linarith

/-- Equivalent `γ_k` form of Pillar 2 for all `k ≥ 2`. -/
theorem pillar2_gamma_k_bound {k : ℕ} (hk : 2 ≤ k) {B : Matrix (Fin k) (Fin k) ℂ}
    (hB : IsContraction B) :
    gamma_k k * ‖B.permanent‖ ≤ (∏ l : Fin k, rowNormSq B l) ^ (1 / (k : ℝ)) := by
  have h := pillar2_contraction_perm_bound hk hB
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hinv : gamma_k k * Real.sqrt (2 - 2 / (k : ℝ)) = 1 := by
    unfold gamma_k
    rw [← Real.sqrt_mul (by positivity)]
    have halg : (k : ℝ) / (2 * ((k : ℝ) - 1)) * (2 - 2 / (k : ℝ)) = 1 := by
      field_simp [hk_pos.ne', hk1.ne']
    rw [halg, Real.sqrt_one]
  calc gamma_k k * ‖B.permanent‖
      ≤ gamma_k k * (Real.sqrt (2 - 2 / (k : ℝ)) * (∏ l : Fin k, rowNormSq B l) ^ (1 / (k : ℝ))) :=
        mul_le_mul_of_nonneg_left h (le_of_lt (gamma_k_pos hk))
    _ = (gamma_k k * Real.sqrt (2 - 2 / (k : ℝ))) * (∏ l : Fin k, rowNormSq B l) ^ (1 / (k : ℝ)) := by ring
    _ = (∏ l : Fin k, rowNormSq B l) ^ (1 / (k : ℝ)) := by rw [hinv, one_mul]

/-! ### Section 4: Sharp `k = 3` Contraction-Permanent Bound -/

/-- Explicit 1-row Laplace formula for `3 × 3` permanents. -/
lemma perm_fin3_eq (B : Matrix (Fin 3) (Fin 3) ℂ) :
    B.permanent =
      B 0 0 * (B 1 1 * B 2 2 + B 1 2 * B 2 1) +
      B 0 1 * (B 1 0 * B 2 2 + B 1 2 * B 2 0) +
      B 0 2 * (B 1 0 * B 2 1 + B 1 1 * B 2 0) := by
  rw [permanent_eq_sum_row]
  have hS3 : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2,
       Equiv.swap 0 2 * Equiv.swap 1 2, Equiv.swap 0 2} := by
    decide
  rw [hS3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Fin.prod_univ_three, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Equiv.swap_apply_def]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

/-- Sharp `k = 3` row-norm product bound (holds for ALL `3 × 3` complex matrices `B`!):
    `‖per(B)‖^2 ≤ (4 / 3) * ∏_l ‖B[l, :]‖_2^2`. -/
theorem pillar2_sharp_k3_sq (B : Matrix (Fin 3) (Fin 3) ℂ) :
    ‖B.permanent‖ ^ 2 ≤ (4 / 3 : ℝ) * (∏ l : Fin 3, rowNormSq B l) := by
  rw [perm_fin3_eq]
  let u : Fin 3 → ℂ := fun j => B 0 j
  let w : Fin 3 → ℂ := ![
    B 1 1 * B 2 2 + B 1 2 * B 2 1,
    B 1 0 * B 2 2 + B 1 2 * B 2 0,
    B 1 0 * B 2 1 + B 1 1 * B 2 0]
  have hsum : B 0 0 * (B 1 1 * B 2 2 + B 1 2 * B 2 1) +
      B 0 1 * (B 1 0 * B 2 2 + B 1 2 * B 2 0) +
      B 0 2 * (B 1 0 * B 2 1 + B 1 1 * B 2 0) =
      ∑ j : Fin 3, u j * w j := by
    simp [Fin.sum_univ_three, u, w]
  rw [hsum]
  have hcs := complex_cauchy_schwarz_finset Finset.univ u w
  have hu : ∑ j : Fin 3, ‖u j‖ ^ 2 = rowNormSq B 0 := rfl
  have hw : ∑ j : Fin 3, ‖w j‖ ^ 2 =
      ∑ p ∈ pairs2 3, ‖B 1 p.1 * B 2 p.2 + B 1 p.2 * B 2 p.1‖ ^ 2 := by
    have hp3 : pairs2 3 = {(0, 1), (0, 2), (1, 2)} := by decide
    rw [hp3]
    simp [Fin.sum_univ_three, w]
    ring
  have h2r := two_row_sum_le (k := 3) (by omega) (fun j => B 1 j) (fun j => B 2 j)
  have hconst : (2 - 2 / ((3 : ℕ) : ℝ)) = (4 / 3 : ℝ) := by norm_num
  rw [hconst] at h2r
  rw [hu, hw] at hcs
  have hr0 : 0 ≤ rowNormSq B 0 := rowNormSq_nonneg B 0
  calc ‖∑ j : Fin 3, u j * w j‖ ^ 2
      ≤ rowNormSq B 0 * ∑ p ∈ pairs2 3, ‖B 1 p.1 * B 2 p.2 + B 1 p.2 * B 2 p.1‖ ^ 2 := hcs
    _ ≤ rowNormSq B 0 * ((4 / 3 : ℝ) * rowNormSq B 1 * rowNormSq B 2) :=
        mul_le_mul_of_nonneg_left h2r hr0
    _ = (4 / 3 : ℝ) * (∏ l : Fin 3, rowNormSq B l) := by
        simp [Fin.prod_univ_three]; ring

/-- **Pillar 2 (Sharp `k = 3` Contraction-Permanent Bound):**
    For every `3 × 3` complex contraction `B`,
    `γ_3^* * ‖per(B)‖ ≤ (∏_l ‖B[l, :]‖_2^2)^{1/3}` with `γ_3^* = (3 / 4)^{1/3}`. -/
theorem pillar2_sharp_k3_contraction {B : Matrix (Fin 3) (Fin 3) ℂ} (hB : IsContraction B) :
    gamma3_sharp * ‖B.permanent‖ ≤ (∏ l : Fin 3, rowNormSq B l) ^ (1 / 3 : ℝ) := by
  have h1 : ‖B.permanent‖ ≤ 1 := norm_perm_le_one_of_isContraction hB
  have h2 : ‖B.permanent‖ ^ 2 ≤ (4 / 3 : ℝ) * (∏ l : Fin 3, rowNormSq B l) :=
    pillar2_sharp_k3_sq B
  have h3 : ‖B.permanent‖ ^ 3 ≤ (4 / 3 : ℝ) * (∏ l : Fin 3, rowNormSq B l) := by
    have hnn : 0 ≤ ‖B.permanent‖ := norm_nonneg _
    have hsq_nn : 0 ≤ ‖B.permanent‖ ^ 2 := sq_nonneg _
    nlinarith
  have hprod_nn : 0 ≤ ∏ l : Fin 3, rowNormSq B l :=
    Finset.prod_nonneg fun l _ => rowNormSq_nonneg B l
  have hpow : (gamma3_sharp * ‖B.permanent‖) ^ 3 ≤
      ((∏ l : Fin 3, rowNormSq B l) ^ (1 / 3 : ℝ)) ^ 3 := by
    rw [mul_pow]
    have hg3 : gamma3_sharp ^ 3 = (3 / 4 : ℝ) := by
      unfold gamma3_sharp
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hp3 : ((∏ l : Fin 3, rowNormSq B l) ^ (1 / 3 : ℝ)) ^ 3 =
        ∏ l : Fin 3, rowNormSq B l := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_nn]
      norm_num
    rw [hg3, hp3]
    linarith
  by_contra hlt
  push_neg at hlt
  have hnn : 0 ≤ (∏ l : Fin 3, rowNormSq B l) ^ (1 / 3 : ℝ) := by positivity
  have := pow_lt_pow_left₀ hlt hnn (by norm_num : 3 ≠ 0)
  linarith

/-! ### Section 5: `k = 2` Cauchy–Schwarz & Exact `4 × 4` Two-Block Bound -/

lemma perm_fin2_eq (B : Matrix (Fin 2) (Fin 2) ℂ) :
    B.permanent = B 0 0 * B 1 1 + B 0 1 * B 1 0 := by
  rw [permanent_eq_sum_row]
  have hS2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [hS2, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)]
  simp [Fin.prod_univ_two, Equiv.swap_apply_def]

/-- **Pillar 2 (`k = 2` Cauchy–Schwarz Bound):**
    For every `2 × 2` complex matrix `B`,
    `‖per(B)‖ ≤ (‖B[0, :]‖_2^2 * ‖B[1, :]‖_2^2)^{1/2}`. -/
theorem pillar2_k2_cauchy_schwarz (B : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖B.permanent‖ ≤ (∏ l : Fin 2, rowNormSq B l) ^ (1 / 2 : ℝ) := by
  rw [perm_fin2_eq]
  have hcs := complex_cauchy_schwarz_finset (Finset.univ : Finset (Fin 2))
    ![B 0 0, B 0 1] ![B 1 1, B 1 0]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hcs
  have hprod : ∏ l : Fin 2, rowNormSq B l =
      (‖B 0 0‖ ^ 2 + ‖B 0 1‖ ^ 2) * (‖B 1 1‖ ^ 2 + ‖B 1 0‖ ^ 2) := by
    simp only [Fin.prod_univ_two, rowNormSq, Fin.sum_univ_two]
    ring
  rw [hprod, ← Real.sqrt_eq_rpow]
  have hnn : 0 ≤ (‖B 0 0‖ ^ 2 + ‖B 0 1‖ ^ 2) * (‖B 1 1‖ ^ 2 + ‖B 1 0‖ ^ 2) := by positivity
  rw [Real.le_sqrt (norm_nonneg _) hnn]
  exact hcs

/-- Unified Pillar 2 row-norm contraction bound for all `k ≥ 2`. -/
theorem pillar2_unified_bound {k : ℕ} (hk : 2 ≤ k) {B : Matrix (Fin k) (Fin k) ℂ}
    (hB : IsContraction B) :
    gammaStar k * ‖B.permanent‖ ≤ (∏ l : Fin k, rowNormSq B l) ^ (1 / (k : ℝ)) := by
  unfold gammaStar
  split_ifs with h2 h3
  · subst h2
    simpa [one_mul] using pillar2_k2_cauchy_schwarz B
  · subst h3
    exact pillar2_sharp_k3_contraction hB
  · exact pillar2_gamma_k_bound hk hB

/-- The `4 × 4` block Hermitian matrix `[[I_2, B], [Bᴴ, I_2]]` for `B : Matrix (Fin 2) (Fin 2) ℂ`. -/
def twoBlockMatrix (B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j =>
    let pi := (finProdFinEquiv (m := 2) (n := 2)).symm i
    let pj := (finProdFinEquiv (m := 2) (n := 2)).symm j
    if pi.1 = 0 ∧ pj.1 = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) pi.2 pj.2
    else if pi.1 = 0 ∧ pj.1 = 1 then B pi.2 pj.2
    else if pi.1 = 1 ∧ pj.1 = 0 then Bᴴ pi.2 pj.2
    else (1 : Matrix (Fin 2) (Fin 2) ℂ) pi.2 pj.2

/-- Exact algebraic identity `per([[I_2, B], [Bᴴ, I_2]]) = 1 + ‖B‖_F^2 + ‖per(B)‖^2`. -/
theorem twoBlockMatrix_permanent_eq (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (twoBlockMatrix B).permanent =
      ((1 + (∑ i : Fin 2, ∑ j : Fin 2, ‖B i j‖ ^ 2) + ‖B.permanent‖ ^ 2 : ℝ) : ℂ) := by
  -- Expand along the first two rows via `laplace_two_row` at `(l₁, l₂) = (0, 1)`
  have hlap := laplace_two_row (twoBlockMatrix B) (show (0 : Fin 4) < 1 by decide)
  rw [hlap]
  have hp4 : pairs2 4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
  rw [hp4]
  -- Evaluate entries of `twoBlockMatrix B`
  have hM : ∀ (a b : Fin 2) (u v : Fin 2),
      twoBlockMatrix B (finProdFinEquiv (a, u)) (finProdFinEquiv (b, v)) =
        if a = 0 ∧ b = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) u v
        else if a = 0 ∧ b = 1 then B u v
        else if a = 1 ∧ b = 0 then Bᴴ u v
        else (1 : Matrix (Fin 2) (Fin 2) ℂ) u v := by
    intro a b u v
    dsimp only [twoBlockMatrix]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  -- Helper: evaluate `minorPerm2 M 0 1 j₁ j₂` directly via the remaining two columns
  have hminor_eval : ∀ (j₁ j₂ c₁ c₂ : Fin 4), j₁ ≠ j₂ → c₁ ≠ c₂ →
      ((Finset.univ.erase j₁).erase j₂ : Finset (Fin 4)) = {c₁, c₂} →
      minorPerm2 (twoBlockMatrix B) 0 1 j₁ j₂ =
        twoBlockMatrix B 2 c₁ * twoBlockMatrix B 3 c₂ +
        twoBlockMatrix B 2 c₂ * twoBlockMatrix B 3 c₁ := by
    intro j₁ j₂ c₁ c₂ hj hc hJset
    have hI : ((Finset.univ.erase (0 : Fin 4)).erase 1).card = 4 - 2 :=
      card_erase_erase_eq (by decide)
    have hJ : ((Finset.univ.erase j₁).erase j₂).card = 4 - 2 :=
      card_erase_erase_eq hj
    simp only [minorPerm2, hI, hJ, and_self, ↓reduceDIte]
    have hIset : ((Finset.univ.erase (0 : Fin 4)).erase 1) = ({2, 3} : Finset (Fin 4)) := by decide
    let eI₂ : Fin 2 ≃ ((Finset.univ.erase (0 : Fin 4)).erase 1) :=
      { toFun := fun i => ⟨if i = 0 then 2 else 3, by rw [hIset]; split_ifs <;> simp⟩
        invFun := fun x => if x.1 = 2 then 0 else 1
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun ⟨x, hx⟩ => by
          rw [hIset] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> rfl }
    let eJ₂ : Fin 2 ≃ ((Finset.univ.erase j₁).erase j₂) :=
      { toFun := fun i => ⟨if i = 0 then c₁ else c₂, by rw [hJset]; split_ifs <;> simp⟩
        invFun := fun x => if x.1 = c₁ then 0 else 1
        left_inv := fun i => by fin_cases i <;> simp [hc.symm]
        right_inv := fun ⟨x, hx⟩ => by
          rw [hJset] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · simp
          · simp [hc.symm] }
    rw [perm_submatrix_equiv_eq (twoBlockMatrix B) _ eI₂ _ eJ₂, perm_fin2_eq]
    simp [eI₂, eJ₂]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Prod.mk.injEq, Fin.isValue, Fin.reduceEq, and_false, or_self, not_false_eq_true,
    and_self, and_true]
  rw [hminor_eval 0 1 2 3 (by decide) (by decide) (by decide),
      hminor_eval 0 2 1 3 (by decide) (by decide) (by decide),
      hminor_eval 0 3 1 2 (by decide) (by decide) (by decide),
      hminor_eval 1 2 0 3 (by decide) (by decide) (by decide),
      hminor_eval 1 3 0 2 (by decide) (by decide) (by decide),
      hminor_eval 2 3 0 1 (by decide) (by decide) (by decide)]
  -- Substitute the explicit entries of `twoBlockMatrix B`
  have e00 : twoBlockMatrix B 0 0 = 1 := by simpa using hM 0 0 0 0
  have e01 : twoBlockMatrix B 0 1 = 0 := by simpa using hM 0 0 0 1
  have e02 : twoBlockMatrix B 0 2 = B 0 0 := by simpa using hM 0 1 0 0
  have e03 : twoBlockMatrix B 0 3 = B 0 1 := by simpa using hM 0 1 0 1
  have e10 : twoBlockMatrix B 1 0 = 0 := by simpa using hM 0 0 1 0
  have e11 : twoBlockMatrix B 1 1 = 1 := by simpa using hM 0 0 1 1
  have e12 : twoBlockMatrix B 1 2 = B 1 0 := by simpa using hM 0 1 1 0
  have e13 : twoBlockMatrix B 1 3 = B 1 1 := by simpa using hM 0 1 1 1
  have e20 : twoBlockMatrix B 2 0 = star (B 0 0) := by simpa [Matrix.conjTranspose_apply] using hM 1 0 0 0
  have e21 : twoBlockMatrix B 2 1 = star (B 1 0) := by simpa [Matrix.conjTranspose_apply] using hM 1 0 0 1
  have e22 : twoBlockMatrix B 2 2 = 1 := by simpa using hM 1 1 0 0
  have e23 : twoBlockMatrix B 2 3 = 0 := by simpa using hM 1 1 0 1
  have e30 : twoBlockMatrix B 3 0 = star (B 0 1) := by simpa [Matrix.conjTranspose_apply] using hM 1 0 1 0
  have e31 : twoBlockMatrix B 3 1 = star (B 1 1) := by simpa [Matrix.conjTranspose_apply] using hM 1 0 1 1
  have e32 : twoBlockMatrix B 3 2 = 0 := by simpa using hM 1 1 1 0
  have e33 : twoBlockMatrix B 3 3 = 1 := by simpa using hM 1 1 1 1
  rw [e00, e01, e02, e03, e10, e11, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33]
  rw [perm_fin2_eq]
  simp only [Fin.sum_univ_two]
  have hsq : ∀ z : ℂ, ((‖z‖ : ℝ) : ℂ) ^ 2 = z * star z := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  push_cast
  rw [hsq (B 0 0), hsq (B 0 1), hsq (B 1 0), hsq (B 1 1), hsq (B 0 0 * B 1 1 + B 0 1 * B 1 0)]
  simp only [star_add, star_mul']
  ring

/-- **Pillar 2 (`k = 2` Two-Block Permanent Inequality):**
    For every `2 × 2` complex matrix `B`,
    `(twoBlockMatrix B).permanent.im = 0` and `(1 + ‖per(B)‖)^2 ≤ (twoBlockMatrix B).permanent.re`. -/
theorem pillar2_k2_two_block_perm (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (twoBlockMatrix B).permanent.im = 0 ∧
      (1 + ‖B.permanent‖) ^ 2 ≤ (twoBlockMatrix B).permanent.re := by
  rw [twoBlockMatrix_permanent_eq, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  have hfrob : 2 * ‖B.permanent‖ ≤ ∑ i : Fin 2, ∑ j : Fin 2, ‖B i j‖ ^ 2 := by
    rw [perm_fin2_eq]
    simp only [Fin.sum_univ_two]
    have htri : ‖B 0 0 * B 1 1 + B 0 1 * B 1 0‖ ≤ ‖B 0 0‖ * ‖B 1 1‖ + ‖B 0 1‖ * ‖B 1 0‖ := by
      calc ‖B 0 0 * B 1 1 + B 0 1 * B 1 0‖
          ≤ ‖B 0 0 * B 1 1‖ + ‖B 0 1 * B 1 0‖ := norm_add_le _ _
        _ = ‖B 0 0‖ * ‖B 1 1‖ + ‖B 0 1‖ * ‖B 1 0‖ := by rw [norm_mul, norm_mul]
    have h1 : 2 * (‖B 0 0‖ * ‖B 1 1‖) ≤ ‖B 0 0‖ ^ 2 + ‖B 1 1‖ ^ 2 := by nlinarith [sq_nonneg (‖B 0 0‖ - ‖B 1 1‖)]
    have h2 : 2 * (‖B 0 1‖ * ‖B 1 0‖) ≤ ‖B 0 1‖ ^ 2 + ‖B 1 0‖ ^ 2 := by nlinarith [sq_nonneg (‖B 0 1‖ - ‖B 1 0‖)]
    linarith
  nlinarith

/-! ### Section 6: Generalized Hölder Inequality for Geometric Means of Finite Sums -/

/-- For `k ≥ 1` and nonnegative `f : ι → Fin k → ℝ`,
    `∑ b ∈ S, (∏ l, f b l)^{1/k} ≤ (∏ l, ∑ b ∈ S, f b l)^{1/k}`. -/
theorem holder_geomMean_sum {ι : Type*} {k : ℕ} (hk : 1 ≤ k) (S : Finset ι)
    (f : ι → Fin k → ℝ) (hf : ∀ b ∈ S, ∀ l : Fin k, 0 ≤ f b l) :
    ∑ b ∈ S, (∏ l : Fin k, f b l) ^ (1 / (k : ℝ)) ≤
      (∏ l : Fin k, ∑ b ∈ S, f b l) ^ (1 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let T : Fin k → ℝ := fun l => ∑ b ∈ S, f b l
  have hT_nn : ∀ l, 0 ≤ T l := fun l => Finset.sum_nonneg fun b hb => hf b hb l
  by_cases hzero : ∃ l₀ : Fin k, T l₀ = 0
  · rcases hzero with ⟨l₀, hl₀⟩
    have hbl₀ : ∀ b ∈ S, f b l₀ = 0 := fun b hb =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun b' hb' => hf b' hb' l₀)).mp hl₀ b hb
    have hlhs : ∑ b ∈ S, (∏ l : Fin k, f b l) ^ (1 / (k : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [Finset.prod_eq_zero (Finset.mem_univ l₀) (hbl₀ b hb),
        Real.zero_rpow (by positivity)]
    have hrhs : (∏ l : Fin k, T l) ^ (1 / (k : ℝ)) = 0 := by
      rw [Finset.prod_eq_zero (Finset.mem_univ l₀) hl₀, Real.zero_rpow (by positivity)]
    rw [hlhs, hrhs]
  · push_neg at hzero
    have hT_pos : ∀ l, 0 < T l := fun l => lt_of_le_of_ne (hT_nn l) (Ne.symm (hzero l))
    have hP_pos : 0 < ∏ l : Fin k, T l := Finset.prod_pos fun l _ => hT_pos l
    have hPr_pos : 0 < (∏ l : Fin k, T l) ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos hP_pos _
    have hterm : ∀ b ∈ S,
        (∏ l : Fin k, f b l) ^ (1 / (k : ℝ)) / (∏ l : Fin k, T l) ^ (1 / (k : ℝ)) ≤
          ∑ l : Fin k, (k : ℝ)⁻¹ * (f b l / T l) := by
      intro b hb
      have hdiv : (∏ l : Fin k, f b l) ^ (1 / (k : ℝ)) / (∏ l : Fin k, T l) ^ (1 / (k : ℝ)) =
          ∏ l : Fin k, (f b l / T l) ^ (k : ℝ)⁻¹ := by
        rw [← Real.div_rpow (Finset.prod_nonneg fun l _ => hf b hb l) (le_of_lt hP_pos),
          ← Finset.prod_div_distrib, Real.finset_prod_rpow _ _ (fun l _ => div_nonneg (hf b hb l) (le_of_lt (hT_pos l))),
          one_div]
      rw [hdiv]
      exact Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (k : ℝ)⁻¹)
        (fun l => f b l / T l) (fun _ _ => by positivity)
        (by simp [Finset.sum_const, hk_pos.ne'])
        (fun l _ => div_nonneg (hf b hb l) (le_of_lt (hT_pos l)))
    have hsum_le : (∑ b ∈ S, (∏ l : Fin k, f b l) ^ (1 / (k : ℝ))) /
        (∏ l : Fin k, T l) ^ (1 / (k : ℝ)) ≤ 1 := by
      rw [Finset.sum_div]
      calc ∑ b ∈ S, (∏ l : Fin k, f b l) ^ (1 / (k : ℝ)) / (∏ l : Fin k, T l) ^ (1 / (k : ℝ))
          ≤ ∑ b ∈ S, ∑ l : Fin k, (k : ℝ)⁻¹ * (f b l / T l) := Finset.sum_le_sum hterm
        _ = ∑ l : Fin k, (k : ℝ)⁻¹ * ((∑ b ∈ S, f b l) / T l) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [← Finset.mul_sum, Finset.sum_div]
        _ = ∑ l : Fin k, (k : ℝ)⁻¹ := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [div_self (hT_pos l).ne', mul_one]
        _ = 1 := by simp [Finset.sum_const, hk_pos.ne']
    rwa [div_le_one hPr_pos] at hsum_le

end MarcusDiagonal
