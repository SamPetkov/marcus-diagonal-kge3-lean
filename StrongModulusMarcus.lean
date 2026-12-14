import Pillar1_EntropyLogConvexity
import Pillar2_ContractionPermanent
import BernsteinCertificates
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Complex.Order

/-!
# Strong Modulus Marcus Block-Permanent Theorem (`k ≥ 3`) & All-Rank `k = 2` (`G_{ab} ≥ 0`)

Conditional results in this file
1. **Theorem B (`theoremB_strong_modulus_marcus` & `theoremB_equality_iff`):**
   Strong Modulus Marcus Block-Permanent Inequality for ALL `m ≥ 1`, ALL `k ≥ 3`,
   arbitrary rank, arbitrary complex Hermitian PSD `A ∈ ℙ_{mk}` with diagonal diagonal-blocks
   `A_{aa}`:
     `per(A) ≥ per([|per(A_{ab})|]) ≥ |per(G)| = per(G) ≥ 0`,
   and when all `A_{aa} ≻ 0`, equality `per(A) = per(G)` holds iff `A` is block-diagonal.
2. **Theorem C (`theoremC_k2_nonneg_blockperm` & `theoremC_equality_iff`):**
   All-rank generalization of Chollet's conjecture: for ALL `m ≥ 1`, `k = 2`, arbitrary rank,
   complex Hermitian PSD `A ∈ ℙ_{2m}` with diagonal `A_{aa}` and nonnegative block permanents
   `per(A_{ab}) ≥ 0`, we have `per(A) ≥ per(G)`, and when all `A_{aa} ≻ 0`, equality holds
   iff `A` is block-diagonal — proved via the verified non-strict `δ ≤ (1 + c_{ab})^{-2}`
   boundary adaptation of Zhang Lemmas 2.2 & 1.3.

The analytic inputs (`LiebPermanentInequality`,
`GaussianSubharmonicBound`, `AnariRezaeiEntropyBound`, and for Theorem C only,
`ZhangWickMarginalBound` and `ZhangLemma15EntropyStrict`) are stated as explicit `Prop` hypotheses. The five
inputs are not proved here.
-/

open scoped Matrix BigOperators ComplexOrder
open Real Set Filter Topology

namespace MarcusDiagonal

/-! ### Section 1: PSD Permanent Positivity, Gram Factorization, and Diagonal Normalization -/

lemma posSemidef_diag_im_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (i : ι) : (A i i).im = 0 := by
  have h := hA.diag_nonneg (i := i)
  rw [Complex.le_def] at h
  exact h.2.symm

lemma posSemidef_diag_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (i : ι) : 0 ≤ (A i i).re := by
  have h := hA.diag_nonneg (i := i)
  rw [Complex.le_def] at h
  exact h.1

lemma posSemidef_diag_eq_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (i : ι) : A i i = ((A i i).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [posSemidef_diag_im_zero hA i]

lemma posSemidef_quad_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (x : ι → ℂ) :
    0 ≤ (star x ⬝ᵥ (A *ᵥ x)).re := by
  have h := hA.dotProduct_mulVec_nonneg x
  rw [Complex.le_def] at h
  exact h.1

lemma posSemidef_entry_normSq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (i j : ι) :
    ‖A i j‖ ^ 2 ≤ (A i i).re * (A j j).re := by
  by_cases hij : i = j
  · subst hij
    have him := posSemidef_diag_im_zero hA i
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him]
    ring_nf; exact le_rfl
  · have hHerm : A j i = star (A i j) := by
      have h := congrFun (congrFun hA.isHermitian.eq j) i
      simpa [Matrix.conjTranspose_apply] using h.symm
    have hquad : ∀ t : ℝ,
        0 ≤ t ^ 2 * ‖A i j‖ ^ 2 * (A i i).re + 2 * t * ‖A i j‖ ^ 2 + (A j j).re := by
      intro t
      let c : ℂ := (t : ℂ) * A i j
      let x : ι → ℂ := fun l => (if l = i then c else 0) + (if l = j then 1 else 0)
      have hnonneg := posSemidef_quad_re_nonneg hA x
      have hexp : star x ⬝ᵥ (A *ᵥ x) =
          star c * A i i * c + star c * A i j + A j i * c + A j j := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, x]
        have hrow : ∀ l : ι, ∑ r : ι, A l r * ((if r = i then c else 0) + (if r = j then 1 else 0)) =
            A l i * c + A l j := by
          intro l
          simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, mul_one,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        simp_rw [hrow, star_add, add_mul, Finset.sum_add_distrib]
        have h1 : ∑ l : ι, star (if l = i then c else (0 : ℂ)) * (A l i * c + A l j) =
            star c * (A i i * c + A i j) := by
          have : ∀ l : ι, star (if l = i then c else (0 : ℂ)) * (A l i * c + A l j) =
              if l = i then star c * (A i i * c + A i j) else 0 := fun l => by
            by_cases h : l = i <;> simp [h]
          simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have h2 : ∑ l : ι, star (if l = j then (1 : ℂ) else 0) * (A l i * c + A l j) =
            A j i * c + A j j := by
          have : ∀ l : ι, star (if l = j then (1 : ℂ) else 0) * (A l i * c + A l j) =
              if l = j then A j i * c + A j j else 0 := fun l => by
            by_cases h : l = j <;> simp [h]
          simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [h1, h2]; ring
      rw [hexp] at hnonneg
      have hns : star (A i j) * A i j = ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hc1 : star c * A i i * c = ((t ^ 2 * ‖A i j‖ ^ 2 * (A i i).re : ℝ) : ℂ) := by
        calc star c * A i i * c
            = (t : ℂ) * (t : ℂ) * (star (A i j) * A i j) * ((A i i).re : ℂ) := by
                dsimp only [c]
                rw [posSemidef_diag_eq_ofReal hA i, Complex.ofReal_re, star_mul, Complex.star_def,
                  Complex.conj_ofReal, ← Complex.star_def]
                ring
          _ = ((t ^ 2 * ‖A i j‖ ^ 2 * (A i i).re : ℝ) : ℂ) := by rw [hns]; push_cast; ring
      have hc2 : star c * A i j = ((t * ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
        calc star c * A i j
            = (t : ℂ) * (star (A i j) * A i j) := by
                dsimp only [c]
                rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
                ring
          _ = ((t * ‖A i j‖ ^ 2 : ℝ) : ℂ) := by rw [hns]; push_cast; ring
      have hc3 : A j i * c = ((t * ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
        rw [hHerm]; dsimp only [c]
        have : star (A i j) * ((t : ℂ) * A i j) = (t : ℂ) * (star (A i j) * A i j) := by ring
        rw [this, hns]; push_cast; ring
      rw [hc1, hc2, hc3] at hnonneg
      simp only [Complex.add_re, Complex.ofReal_re] at hnonneg
      linarith
    have hii_nn := posSemidef_diag_re_nonneg hA i
    rcases hii_nn.eq_or_lt with hii0 | hiipos
    · rw [← hii0, zero_mul]
      by_contra hgt; push_neg at hgt
      have hq := hquad (-((A j j).re + 1) / (2 * ‖A i j‖ ^ 2))
      rw [← hii0, mul_zero, zero_add] at hq
      have hne : ‖A i j‖ ≠ 0 := by intro h; rw [h] at hgt; norm_num at hgt
      have hsimp : 2 * (-((A j j).re + 1) / (2 * ‖A i j‖ ^ 2)) * ‖A i j‖ ^ 2 = -((A j j).re + 1) := by
        field_simp [hne]
      linarith
    · have hq := hquad (-(A i i).re⁻¹)
      have h1 : (-(A i i).re⁻¹) ^ 2 * ‖A i j‖ ^ 2 * (A i i).re +
          2 * (-(A i i).re⁻¹) * ‖A i j‖ ^ 2 = -(‖A i j‖ ^ 2 / (A i i).re) := by
        field_simp [hiipos.ne']; ring
      rw [h1] at hq
      have hle : ‖A i j‖ ^ 2 / (A i i).re ≤ (A j j).re := by linarith
      linarith [(div_le_iff₀ hiipos).mp hle]

/-- Every complex Hermitian PSD matrix admits an explicit Gram factorization `A_{ij} = ∑_p V_{pi}^* V_{pj}`. -/
lemma exists_gram_factor {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    ∃ V : Matrix (Fin n) (Fin n) ℂ, ∀ i j : Fin n, A i j = ∑ p : Fin n, star (V p i) * V p j := by
  let U : Matrix (Fin n) (Fin n) ℂ := hA.isHermitian.eigenvectorUnitary
  let μ : Fin n → ℝ := hA.isHermitian.eigenvalues
  have hμ_nn : ∀ p, 0 ≤ μ p := fun p => by
    dsimp only [μ]
    rw [hA.isHermitian.eigenvalues_eq p]
    simpa using posSemidef_quad_re_nonneg hA ⇑(hA.isHermitian.eigenvectorBasis p)
  refine ⟨fun p i => ((Real.sqrt (μ p) : ℝ) : ℂ) * star (U i p), fun i j => ?_⟩
  have hspec := congrFun (congrFun hA.isHermitian.spectral_theorem i) j
  rw [Unitary.conjStarAlgAut_apply] at hspec
  rw [hspec, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_diagonal]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal, star_mul', Complex.star_def, Complex.conj_ofReal,
    starRingEnd_self_apply]
  have hsq : ((Real.sqrt (μ p) : ℝ) : ℂ) * ((Real.sqrt (μ p) : ℝ) : ℂ) = (μ p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hμ_nn p)]
  calc U i p * (μ p : ℂ) * (starRingEnd ℂ) (U j p)
      = U i p * (((Real.sqrt (μ p) : ℝ) : ℂ) * ((Real.sqrt (μ p) : ℝ) : ℂ)) * (starRingEnd ℂ) (U j p) := by rw [hsq]
    _ = ((Real.sqrt (μ p) : ℝ) : ℂ) * U i p * (((Real.sqrt (μ p) : ℝ) : ℂ) * (starRingEnd ℂ) (U j p)) := by ring

/-- Every complex Hermitian PSD matrix has real nonnegative permanent: `per(M).im = 0 ∧ 0 ≤ per(M).re`. -/
theorem posSemidef_perm_real_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosSemidef) :
    M.permanent.im = 0 ∧ 0 ≤ M.permanent.re := by
  obtain ⟨V, hV⟩ := exists_gram_factor hM
  let F : (Fin n → Fin n) → ℂ := fun p =>
    ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, V (p i) (σ i)
  have hsum : ∑ p : Fin n → Fin n, star (F p) * F p = (n.factorial : ℂ) * M.permanent := by
    have hterm : ∀ p : Fin n → Fin n, star (F p) * F p =
        ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
          ∏ i : Fin n, star (V (p i) (σ i)) * V (p i) (τ i) := by
      intro p
      simp only [F, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [star_prod, ← Finset.prod_mul_distrib]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hswap2 : ∀ σ : Equiv.Perm (Fin n),
        (∑ p : Fin n → Fin n, ∑ τ : Equiv.Perm (Fin n),
          ∏ i : Fin n, star (V (p i) (σ i)) * V (p i) (τ i)) =
        ∑ τ : Equiv.Perm (Fin n), ∏ i : Fin n, M (σ i) (τ i) := by
      intro σ
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [← Fintype.prod_sum (fun (i : Fin n) (q : Fin n) => star (V q (σ i)) * V q (τ i))]
      refine Finset.prod_congr rfl fun i _ => (hV (σ i) (τ i)).symm
    simp_rw [hswap2]
    have hinner : ∀ σ : Equiv.Perm (Fin n),
        (∑ τ : Equiv.Perm (Fin n), ∏ i : Fin n, M (σ i) (τ i)) = M.permanent := by
      intro σ
      rw [permanent_eq_sum_row]
      rw [← Equiv.sum_comp (Equiv.mulRight σ)]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [← Equiv.prod_comp σ.symm]
      refine Finset.prod_congr rfl fun i _ => by simp [Equiv.Perm.mul_apply]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  have hlhs : ∑ p : Fin n → Fin n, star (F p) * F p =
      ((∑ p : Fin n → Fin n, ‖F p‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hlhs] at hsum
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hre := congr_arg Complex.re hsum
  have him := congr_arg Complex.im hsum
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, add_zero] at hre him
  have hnn : 0 ≤ ∑ p : Fin n → Fin n, ‖F p‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · exact (mul_eq_zero.mp him.symm).resolve_left hfac_pos.ne'
  · nlinarith

/-- For any complex PSD block matrix `A ∈ ℙ_{mk}`, the block-permanent matrix `G = [per(A_{ab})]`
    is itself Hermitian positive semidefinite (`G ∈ ℙ_m`). -/
theorem blockPermanentMatrix_posSemidef {m k : ℕ}
    {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ} (hA : A.PosSemidef) :
    (blockPermanentMatrix A).PosSemidef := by
  obtain ⟨V, hV⟩ := exists_gram_factor hA
  let W : Fin m → (Fin k → Fin (m * k)) → ℂ := fun a p =>
    ∑ σ : Equiv.Perm (Fin k), ∏ l : Fin k, V (p l) (finProdFinEquiv (a, σ l))
  have hgram : ∀ a b : Fin m,
      ∑ p : Fin k → Fin (m * k), star (W a p) * W b p =
        (k.factorial : ℂ) * blockPermanentMatrix A a b := by
    intro a b
    have hterm : ∀ p : Fin k → Fin (m * k), star (W a p) * W b p =
        ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
          ∏ l : Fin k, star (V (p l) (finProdFinEquiv (a, σ l))) *
            V (p l) (finProdFinEquiv (b, τ l)) := by
      intro p
      simp only [W, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [star_prod, ← Finset.prod_mul_distrib]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hswap2 : ∀ σ : Equiv.Perm (Fin k),
        (∑ p : Fin k → Fin (m * k), ∑ τ : Equiv.Perm (Fin k),
          ∏ l : Fin k, star (V (p l) (finProdFinEquiv (a, σ l))) *
            V (p l) (finProdFinEquiv (b, τ l))) =
        ∑ τ : Equiv.Perm (Fin k), ∏ l : Fin k, blockMatrix A a b (σ l) (τ l) := by
      intro σ
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [← Fintype.prod_sum (fun (l : Fin k) (q : Fin (m * k)) =>
        star (V q (finProdFinEquiv (a, σ l))) * V q (finProdFinEquiv (b, τ l)))]
      refine Finset.prod_congr rfl fun l _ => (hV _ _).symm
    simp_rw [hswap2]
    have hinner : ∀ σ : Equiv.Perm (Fin k),
        (∑ τ : Equiv.Perm (Fin k), ∏ l : Fin k, blockMatrix A a b (σ l) (τ l)) =
          blockPermanentMatrix A a b := by
      intro σ
      unfold blockPermanentMatrix
      rw [permanent_eq_sum_row]
      rw [← Equiv.sum_comp (Equiv.mulRight σ)]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [← Equiv.prod_comp σ.symm]
      refine Finset.prod_congr rfl fun l _ => by simp [Equiv.Perm.mul_apply]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hfac_ne : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast hfac_pos.ne'
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext a b
    simp only [Matrix.conjTranspose_apply]
    apply mul_left_cancel₀ hfac_ne
    rw [← hgram a b]
    have hst : (k.factorial : ℂ) * star (blockPermanentMatrix A b a) =
        star ((k.factorial : ℂ) * blockPermanentMatrix A b a) := by
      simp [star_mul']
    rw [hst, ← hgram b a, star_sum]
    refine Finset.sum_congr rfl fun p _ => by rw [star_mul', star_star, mul_comm]
  · intro x
    have hquad : (k.factorial : ℂ) * (star x ⬝ᵥ (blockPermanentMatrix A *ᵥ x)) =
        ((∑ p : Fin k → Fin (m * k), ‖∑ b : Fin m, W b p * x b‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      have h1 : ∑ a : Fin m, ∑ b : Fin m,
          (k.factorial : ℂ) * (star (x a) * (blockPermanentMatrix A a b * x b)) =
          ∑ a : Fin m, ∑ b : Fin m,
            star (x a) * ((k.factorial : ℂ) * blockPermanentMatrix A a b) * x b := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [h1]
      simp_rw [← hgram, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      have h2 : ∀ a : Fin m,
          (∑ b : Fin m, ∑ p : Fin k → Fin (m * k), star (x a) * (star (W a p) * W b p) * x b) =
          ∑ p : Fin k → Fin (m * k), ∑ b : Fin m, star (x a) * (star (W a p) * W b p) * x b :=
        fun _ => Finset.sum_comm
      -- Swap `p` outermost
      calc ∑ b : Fin m, ∑ a : Fin m, ∑ p : Fin k → Fin (m * k),
              star (x a) * (star (W a p) * W b p) * x b
          = ∑ b : Fin m, ∑ p : Fin k → Fin (m * k), ∑ a : Fin m,
              star (x a) * (star (W a p) * W b p) * x b :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ p : Fin k → Fin (m * k), ∑ b : Fin m, ∑ a : Fin m,
              star (x a) * (star (W a p) * W b p) * x b := Finset.sum_comm
        _ = ∑ p : Fin k → Fin (m * k),
              star (∑ a : Fin m, W a p * x a) * (∑ b : Fin m, W b p * x b) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            simp only [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
        _ = ((∑ p : Fin k → Fin (m * k), ‖∑ b : Fin m, W b p * x b‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hre := congr_arg Complex.re hquad
    have him := congr_arg Complex.im hquad
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, add_zero] at hre him
    rw [Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im]
    refine ⟨?_, ?_⟩
    · have hnn : 0 ≤ ∑ p : Fin k → Fin (m * k), ‖∑ b : Fin m, W b p * x b‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    · exact ((mul_eq_zero.mp him).resolve_left hfac_pos.ne').symm

/-- Triangle inequality + PSD positivity: `0 ≤ per(G).re = ‖per(G)‖ ≤ per(|G|)`. -/
theorem modulus_perm_ge_abs_perm {m k : ℕ}
    {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ} (hA : A.PosSemidef) :
    (blockPermanentMatrix A).permanent.im = 0 ∧
    0 ≤ (blockPermanentMatrix A).permanent.re ∧
    ‖(blockPermanentMatrix A).permanent‖ = (blockPermanentMatrix A).permanent.re ∧
    (blockPermanentMatrix A).permanent.re ≤ (modulusBlockPermMatrix A).permanent := by
  have hG := posSemidef_perm_real_nonneg (blockPermanentMatrix_posSemidef hA)
  have habs : ‖(blockPermanentMatrix A).permanent‖ = (blockPermanentMatrix A).permanent.re := by
    have hEq : (blockPermanentMatrix A).permanent = (((blockPermanentMatrix A).permanent.re : ℝ) : ℂ) :=
      Complex.ext rfl (by simp [hG.1])
    rw [hEq, Complex.norm_real, Real.norm_of_nonneg hG.2, Complex.ofReal_re]
  have htri : ‖(blockPermanentMatrix A).permanent‖ ≤ (modulusBlockPermMatrix A).permanent := by
    unfold Matrix.permanent modulusBlockPermMatrix blockPermanentMatrix
    calc ‖∑ σ : Equiv.Perm (Fin m), ∏ a : Fin m, (blockMatrix A (σ a) a).permanent‖
        ≤ ∑ σ : Equiv.Perm (Fin m), ‖∏ a : Fin m, (blockMatrix A (σ a) a).permanent‖ :=
          norm_sum_le _ _
      _ = ∑ σ : Equiv.Perm (Fin m), ∏ a : Fin m, ‖(blockMatrix A (σ a) a).permanent‖ := by
          refine Finset.sum_congr rfl fun σ _ => norm_prod _ _
  exact ⟨hG.1, hG.2, habs, habs ▸ htri⟩

lemma permanent_eq_zero_of_row_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommSemiring R] {M : Matrix ι ι R} {i₀ : ι} (hrow : ∀ j, M i₀ j = 0) :
    M.permanent = 0 := by
  unfold Matrix.permanent
  refine Finset.sum_eq_zero fun σ _ => ?_
  exact Finset.prod_eq_zero (Finset.mem_univ (σ.symm i₀)) (by simp [hrow])

lemma rowNormSq_pos_of_perm_ne_zero {k : ℕ} {B : Matrix (Fin k) (Fin k) ℂ}
    (hne : B.permanent ≠ 0) (l : Fin k) : 0 < rowNormSq B l := by
  have hnn := rowNormSq_nonneg B l
  rcases hnn.eq_or_lt with h0 | hpos
  · exfalso
    apply hne
    refine permanent_eq_zero_of_row_zero (i₀ := l) fun j => ?_
    have hle : ‖B l j‖ ^ 2 ≤ rowNormSq B l := by
      unfold rowNormSq
      exact Finset.single_le_sum (fun j' _ => sq_nonneg (‖B l j'‖)) (Finset.mem_univ j)
    have hsq0 : ‖B l j‖ ^ 2 = 0 := le_antisymm (h0 ▸ hle) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · exact hpos

lemma zero_diag_reduction {m k : ℕ} {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ}
    (hA : A.PosSemidef) {i₀ : Fin (m * k)} (h0 : (A i₀ i₀).re = 0) :
    A.permanent = 0 ∧ (modulusBlockPermMatrix A).permanent = 0 ∧
      (blockPermanentMatrix A).permanent = 0 := by
  have hrow : ∀ j, A i₀ j = 0 := by
    intro j
    have hle := posSemidef_entry_normSq_le hA i₀ j
    rw [h0, zero_mul] at hle
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  let p := finProdFinEquiv.symm i₀
  have hp : finProdFinEquiv p = i₀ := finProdFinEquiv.apply_symm_apply i₀
  have hblock_zero : ∀ b : Fin m, (blockMatrix A p.1 b).permanent = 0 := fun b =>
    permanent_eq_zero_of_row_zero (i₀ := p.2) fun v => by
      unfold blockMatrix
      have hpair : (p.1, p.2) = p := Prod.mk.eta
      rw [hpair, hp]; exact hrow _
  refine ⟨permanent_eq_zero_of_row_zero hrow, ?_, ?_⟩
  · refine permanent_eq_zero_of_row_zero (i₀ := p.1) fun b => ?_
    simp [modulusBlockPermMatrix, hblock_zero b]
  · refine permanent_eq_zero_of_row_zero (i₀ := p.1) fun b => hblock_zero b

lemma permanent_diag_mul_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] (M : Matrix ι ι R) (d : ι → R) :
    (Matrix.of fun i j => d i * M i j * d j).permanent =
      (∏ i : ι, d i * d i) * M.permanent := by
  unfold Matrix.permanent
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.of_apply]
  have h1 : ∏ i : ι, d (σ i) * M (σ i) i * d i =
      (∏ i : ι, d (σ i)) * (∏ i : ι, d i) * (∏ i : ι, M (σ i) i) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by ring
  have h2 : ∏ i : ι, d (σ i) = ∏ i : ι, d i :=
    Fintype.prod_equiv σ (fun i => d (σ i)) d (fun _ => rfl)
  rw [h1, h2, ← Finset.prod_mul_distrib]

/-- Step 0b: Positive diagonal scaling of a diagonal-block PSD matrix `A` produces `A'` with
    `blockMatrix A' a a = 1`, multiplying `per(A)`, `per(|G|)`, and `per(G)` by the same
    strictly positive real factor `c = ∏_i (A_{ii}.re)⁻¹`. -/
lemma diag_normalize_block_diag {m k : ℕ} {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ}
    (hA : A.PosSemidef) (hdiag : HasDiagonalBlocks A) (hpos : ∀ i, 0 < (A i i).re) :
    let d : Fin (m * k) → ℝ := fun i => (Real.sqrt (A i i).re)⁻¹
    let A' : Matrix (Fin (m * k)) (Fin (m * k)) ℂ :=
      Matrix.of fun i j => (d i : ℂ) * A i j * (d j : ℂ)
    let scale : ℝ := ∏ i : Fin (m * k), d i * d i
    A'.PosSemidef ∧
    (∀ a : Fin m, blockMatrix A' a a = 1) ∧
    0 < scale ∧
    A'.permanent.re = scale * A.permanent.re ∧
    (modulusBlockPermMatrix A').permanent = scale * (modulusBlockPermMatrix A).permanent ∧
    (blockPermanentMatrix A').permanent.re = scale * (blockPermanentMatrix A).permanent.re ∧
    (IsBlockDiagonal A' ↔ IsBlockDiagonal A) ∧
    ((∀ a b, (blockPermanentMatrix A a b).im = 0 ∧ 0 ≤ (blockPermanentMatrix A a b).re) →
     (∀ a b, (blockPermanentMatrix A' a b).im = 0 ∧ 0 ≤ (blockPermanentMatrix A' a b).re)) := by
  intro d A' scale
  have hd_pos : ∀ i, 0 < d i := fun i => inv_pos.mpr (Real.sqrt_pos.mpr (hpos i))
  let D : Matrix (Fin (m * k)) (Fin (m * k)) ℂ := Matrix.diagonal fun i => (d i : ℂ)
  have hD_herm : Dᴴ = D := by
    ext i j
    simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  have hA'_eq : A' = Dᴴ * A * D := by
    rw [hD_herm]; ext i j
    simp [A', D, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hA'_psd : A'.PosSemidef := hA'_eq ▸ hA.conjTranspose_mul_mul_same D
  have hA'_blocks : ∀ a : Fin m, blockMatrix A' a a = 1 := by
    intro a; ext u v
    simp only [blockMatrix, A', Matrix.of_apply, Matrix.one_apply]
    by_cases huv : u = v
    · subst huv
      rw [if_pos rfl, posSemidef_diag_eq_ofReal hA _]
      set r := (A (finProdFinEquiv (a, u)) (finProdFinEquiv (a, u))).re
      have hr : 0 < r := hpos _
      have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt (le_of_lt hr)
      have hreal : ((Real.sqrt r)⁻¹ * r * (Real.sqrt r)⁻¹ : ℝ) = 1 := by
        field_simp [(Real.sqrt_pos.mpr hr).ne']; rw [sq, hsq]
      exact_mod_cast hreal
    · rw [if_neg huv, show A (finProdFinEquiv (a, u)) (finProdFinEquiv (a, v)) = 0 from hdiag a u v huv]
      simp
  have hscale_pos : 0 < scale := Finset.prod_pos fun i _ => mul_pos (hd_pos i) (hd_pos i)
  have hA'_perm : A'.permanent = (scale : ℂ) * A.permanent := by
    have h := permanent_diag_mul_diag A (fun i => (d i : ℂ))
    have hsc : (∏ i : Fin (m * k), (d i : ℂ) * (d i : ℂ)) = (scale : ℂ) := by
      simp [scale, Complex.ofReal_prod]
    rw [hsc] at h; exact h
  have hA'_re : A'.permanent.re = scale * A.permanent.re := by
    rw [hA'_perm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  let P : Fin m → ℝ := fun a => ∏ u : Fin k, d (finProdFinEquiv (a, u))
  have hP_pos : ∀ a, 0 < P a := fun a => Finset.prod_pos fun u _ => hd_pos _
  have hG_entry : ∀ a b : Fin m,
      blockPermanentMatrix A' a b = (P a : ℂ) * blockPermanentMatrix A a b * (P b : ℂ) := by
    intro a b
    simp only [blockPermanentMatrix, Matrix.permanent]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [blockMatrix, A', Matrix.of_apply, P, Complex.ofReal_prod]
    have h1 : ∏ u : Fin k, (d (finProdFinEquiv (a, σ u)) : ℂ) *
          A (finProdFinEquiv (a, σ u)) (finProdFinEquiv (b, u)) *
          (d (finProdFinEquiv (b, u)) : ℂ) =
        (∏ u : Fin k, (d (finProdFinEquiv (a, σ u)) : ℂ)) *
        (∏ u : Fin k, A (finProdFinEquiv (a, σ u)) (finProdFinEquiv (b, u))) *
        (∏ u : Fin k, (d (finProdFinEquiv (b, u)) : ℂ)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    have h2 : ∏ u : Fin k, (d (finProdFinEquiv (a, σ u)) : ℂ) =
        ∏ u : Fin k, (d (finProdFinEquiv (a, u)) : ℂ) :=
      Fintype.prod_equiv σ _ _ (fun _ => rfl)
    rw [h1, h2]
  have hP_prod : ∏ a : Fin m, P a * P a = scale := by
    dsimp [scale, P]
    have h1 : ∏ i : Fin (m * k), d i * d i =
        ∏ p : Fin m × Fin k, d (finProdFinEquiv p) * d (finProdFinEquiv p) :=
      (Fintype.prod_equiv finProdFinEquiv _ _ (fun _ => rfl)).symm
    rw [h1, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun a _ => (Finset.prod_mul_distrib).symm
  have hG_perm : (blockPermanentMatrix A').permanent = (scale : ℂ) * (blockPermanentMatrix A).permanent := by
    have hmat : blockPermanentMatrix A' =
        Matrix.of fun a b => (P a : ℂ) * blockPermanentMatrix A a b * (P b : ℂ) := by
      ext a b; exact hG_entry a b
    rw [hmat, permanent_diag_mul_diag]
    congr 1
    rw [← hP_prod, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun a _ => by push_cast; rfl
  have hG_re : (blockPermanentMatrix A').permanent.re = scale * (blockPermanentMatrix A).permanent.re := by
    rw [hG_perm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hC_perm : (modulusBlockPermMatrix A').permanent = scale * (modulusBlockPermMatrix A).permanent := by
    have hmat : modulusBlockPermMatrix A' =
        Matrix.of fun a b => P a * modulusBlockPermMatrix A a b * P b := by
      ext a b
      simp only [modulusBlockPermMatrix, Matrix.of_apply]
      have hg := hG_entry a b
      unfold blockPermanentMatrix at hg
      rw [hg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt (hP_pos a)), Real.norm_of_nonneg (le_of_lt (hP_pos b))]
    rw [hmat, permanent_diag_mul_diag, hP_prod]
  have hbd : IsBlockDiagonal A' ↔ IsBlockDiagonal A := by
    constructor <;> intro h a b hab <;> ext u v
    · have h0 := congr_fun (congr_fun (h a b hab) u) v
      simp only [blockMatrix, A', Matrix.of_apply, Matrix.zero_apply] at h0 ⊢
      have hd1 : (d (finProdFinEquiv (a, u)) : ℂ) ≠ 0 := by exact_mod_cast (hd_pos _).ne'
      have hd2 : (d (finProdFinEquiv (b, v)) : ℂ) ≠ 0 := by exact_mod_cast (hd_pos _).ne'
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hd2)).resolve_left hd1
    · have h0 := congr_fun (congr_fun (h a b hab) u) v
      simp only [blockMatrix, A', Matrix.of_apply, Matrix.zero_apply] at h0 ⊢
      rw [h0]; ring
  have hnonneg : (∀ a b, (blockPermanentMatrix A a b).im = 0 ∧ 0 ≤ (blockPermanentMatrix A a b).re) →
      (∀ a b, (blockPermanentMatrix A' a b).im = 0 ∧ 0 ≤ (blockPermanentMatrix A' a b).re) := by
    intro h a b
    rw [hG_entry a b]
    have hab := h a b
    have hPa := le_of_lt (hP_pos a)
    have hPb := le_of_lt (hP_pos b)
    have hre := hab.2
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero, add_zero, hab.1]
    exact ⟨trivial, by positivity⟩
  exact ⟨hA'_psd, hA'_blocks, hscale_pos, hA'_re, hC_perm, hG_re, hbd, hnonneg⟩

lemma posDef_diag_blocks_implies_diag_re_pos {m k : ℕ}
    {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ}
    (hpd : HasPosDefDiagBlocks A) (i : Fin (m * k)) : 0 < (A i i).re := by
  let p := finProdFinEquiv.symm i
  have hp : finProdFinEquiv p = i := finProdFinEquiv.apply_symm_apply i
  have h := (hpd p.1).diag_pos (i := p.2)
  rw [Complex.lt_def] at h
  have hentry : blockMatrix A p.1 p.1 p.2 p.2 = A i i := by
    unfold blockMatrix; rw [show (p.1, p.2) = p from Prod.mk.eta, hp]
  rw [← hentry]; exact h.1

/-! ### Section 2: Monotone Fixed-Point Iteration (Zhang Lemma 1.3 Step 1 — Unconditional!) -/

/-- `ru(r) = r * u(r)`, a continuous strictly increasing bijection `[0, ∞) → [0, ∞)`. -/
noncomputable def ruOfR (r : ℝ) : ℝ := r * uOfR r

lemma ruOfR_zero : ruOfR 0 = 0 := by simp [ruOfR]

lemma continuousOn_uOfR : ContinuousOn uOfR (Ici 0) := by
  unfold uOfR
  exact continuousOn_xOfR.div (continuousOn_const.add continuousOn_id) (fun r hr => by linarith [mem_Ici.mp hr])

lemma continuousOn_ruOfR : ContinuousOn ruOfR (Ici 0) :=
  continuousOn_id.mul continuousOn_uOfR

lemma ruOfR_strictMonoOn : StrictMonoOn ruOfR (Ici 0) := by
  intro r hr s hs hrs
  unfold ruOfR
  have hr0 : 0 ≤ r := mem_Ici.mp hr
  have hs0 : 0 < s := by linarith
  have hur : 0 ≤ uOfR r := by
    rcases hr0.eq_or_lt with rfl | hp
    · simp [uOfR_zero]
    · exact le_of_lt (uOfR_pos hp)
  have hus : 0 < uOfR s := uOfR_pos hs0
  have hu_lt : uOfR r < uOfR s := uOfR_strictMonoOn hr hs hrs
  nlinarith

lemma ruOfR_surj_nonneg {y : ℝ} (hy : 0 ≤ y) : ∃ r : ℝ, 0 ≤ r ∧ ruOfR r = y := by
  -- At `r = 2 * y + 2`, `x(r) > 1` so `u(r) > 1/2` and `r * u(r) ≥ y + 1 > y`
  have h1 : (1 / 2 : ℝ) ≤ uOfR (2 * y + 2) := by
    have hge : (1 / 2 : ℝ) ≤ 2 * y + 2 := by linarith
    have hu_half : uOfR (1 / 2) = 2 / 3 := by
      have hx : xOfR (1 / 2) = 1 := by
        have := xOfR_rOfX (x := (1 : ℝ)) zero_le_one
        unfold rOfX at this; norm_num at this; exact this
      unfold uOfR; rw [hx]; norm_num
    have hmono := uOfR_strictMonoOn.monotoneOn (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (mem_Ici.mpr (by linarith)) hge
    linarith
  have htop : y ≤ ruOfR (2 * y + 2) := by
    unfold ruOfR; nlinarith
  have hmem : y ∈ Icc (ruOfR 0) (ruOfR (2 * y + 2)) := by
    rw [ruOfR_zero]; exact ⟨hy, htop⟩
  have hivt := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ 2 * y + 2)
    (continuousOn_ruOfR.mono (fun r hr => hr.1)) hmem
  rcases hivt with ⟨r, hr, hEq⟩
  exact ⟨r, hr.1, hEq⟩

/-- Unique nonnegative inverse `invRU y` satisfying `ruOfR (invRU y) = y` for `y ≥ 0`. -/
noncomputable def invRU (y : ℝ) : ℝ :=
  if hy : 0 ≤ y then Classical.choose (ruOfR_surj_nonneg hy) else 0

lemma invRU_nonneg (y : ℝ) : 0 ≤ invRU y := by
  unfold invRU
  split_ifs with hy
  · exact (Classical.choose_spec (ruOfR_surj_nonneg hy)).1
  · exact le_rfl

lemma ruOfR_invRU {y : ℝ} (hy : 0 ≤ y) : ruOfR (invRU y) = y := by
  unfold invRU
  rw [dif_pos hy]
  exact (Classical.choose_spec (ruOfR_surj_nonneg hy)).2

lemma invRU_ruOfR {r : ℝ} (hr : 0 ≤ r) : invRU (ruOfR r) = r := by
  have hy : 0 ≤ ruOfR r := by
    unfold ruOfR
    rcases hr.eq_or_lt with rfl | hp
    · simp [uOfR_zero]
    · exact le_of_lt (mul_pos hp (uOfR_pos hp))
  exact ruOfR_strictMonoOn.injOn (invRU_nonneg (ruOfR r)) hr (ruOfR_invRU hy)

lemma invRU_mono {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hle : y₁ ≤ y₂) : invRU y₁ ≤ invRU y₂ := by
  have hy₂ : 0 ≤ y₂ := le_trans hy₁ hle
  by_contra hlt; push_neg at hlt
  have := ruOfR_strictMonoOn (invRU_nonneg y₂) (invRU_nonneg y₁) hlt
  rw [ruOfR_invRU hy₁, ruOfR_invRU hy₂] at this
  linarith

/-- **Zhang Lemma 1.3 Step 1 (Monotone Fixed-Point Iteration — Zero PSD Assumption on `C`!):**
    For any nonnegative matrix `C : Matrix (Fin m) (Fin m) ℝ` (`m ≥ 1`) whose every row has a
    positive off-diagonal sum, there exist `r_1, ..., r_m > 0` solving
    `r_a u(r_a) = ∑_{b ≠ a} C_{ab} u(r_b)`. -/
theorem exists_balance_params {m : ℕ} (hm : 1 ≤ m) {C : Matrix (Fin m) (Fin m) ℝ}
    (hC_nn : ∀ a b, 0 ≤ C a b)
    (hC_pos : ∀ a : Fin m, 0 < ∑ b ∈ Finset.univ.erase a, C a b) :
    ∃ r : Fin m → ℝ, (∀ a, 0 < r a) ∧
      (∀ a, r a * uOfR (r a) = ∑ b ∈ Finset.univ.erase a, C a b * uOfR (r b)) := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let deg : Fin m → ℝ := fun a => ∑ b ∈ Finset.univ.erase a, C a b
  have hdeg_pos : ∀ a, 0 < deg a := hC_pos
  obtain ⟨a_min, _, ha_min⟩ := Finset.exists_min_image Finset.univ deg Finset.univ_nonempty
  obtain ⟨a_max, _, ha_max⟩ := Finset.exists_max_image Finset.univ deg Finset.univ_nonempty
  set d_min : ℝ := deg a_min
  set d_max : ℝ := deg a_max
  have hdmin_pos : 0 < d_min := hdeg_pos a_min
  have hdeg_ge : ∀ a, d_min ≤ deg a := fun a => ha_min a (Finset.mem_univ a)
  have hdeg_le : ∀ a, deg a ≤ d_max := fun a => ha_max a (Finset.mem_univ a)
  -- Recursive monotone sequence `seq n a`
  let step : (Fin m → ℝ) → (Fin m → ℝ) := fun r a =>
    invRU (∑ b ∈ Finset.univ.erase a, C a b * uOfR (r b))
  let seq : ℕ → (Fin m → ℝ) := fun n => step^[n] (fun _ => d_min)
  have hseq_succ : ∀ n, seq (n + 1) = step (seq n) := fun n => Function.iterate_succ_apply' step n _
  have hstep_mono : ∀ {r₁ r₂ : Fin m → ℝ}, (∀ b, 0 ≤ r₁ b) → (∀ b, r₁ b ≤ r₂ b) →
      ∀ a, step r₁ a ≤ step r₂ a := by
    intro r₁ r₂ hr₁ hle a
    apply invRU_mono
    · refine Finset.sum_nonneg fun b _ => mul_nonneg (hC_nn a b) ?_
      rcases (hr₁ b).eq_or_lt with h0 | hp
      · rw [← h0, uOfR_zero]
      · exact le_of_lt (uOfR_pos hp)
    · refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (hC_nn a b)
      exact uOfR_strictMonoOn.monotoneOn (hr₁ b) (le_trans (hr₁ b) (hle b)) (hle b)
  have hseq_ge : ∀ n a, d_min ≤ seq n a := by
    intro n
    induction n with
    | zero => intro a; exact le_rfl
    | succ n ih =>
      intro a
      rw [hseq_succ]
      have h1 : d_min ≤ step (fun _ => d_min) a := by
        conv_lhs => rw [← invRU_ruOfR (le_of_lt hdmin_pos)]
        apply invRU_mono (le_of_lt (mul_pos hdmin_pos (uOfR_pos hdmin_pos)))
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hdeg_ge a) (le_of_lt (uOfR_pos hdmin_pos))
      exact le_trans h1 (hstep_mono (fun _ => le_of_lt hdmin_pos) ih a)
  have hseq_mono : ∀ n a, seq n a ≤ seq (n + 1) a := by
    intro n
    induction n with
    | zero => intro a; exact hseq_ge 1 a
    | succ n ih =>
      intro a
      rw [hseq_succ, hseq_succ]
      exact hstep_mono (fun b => le_trans (le_of_lt hdmin_pos) (hseq_ge n b)) ih a
  have hseq_le : ∀ n a, seq n a ≤ d_max := by
    intro n
    induction n with
    | zero => intro a; exact le_trans (hdeg_ge a) (hdeg_le a)
    | succ n ih =>
      intro a
      rw [hseq_succ]
      have hdmax_nn : 0 ≤ d_max := le_trans (le_of_lt hdmin_pos) (le_trans (hdeg_ge a) (hdeg_le a))
      rw [← invRU_ruOfR hdmax_nn]
      apply invRU_mono
      · refine Finset.sum_nonneg fun b _ => mul_nonneg (hC_nn a b)
          (le_of_lt (uOfR_pos (lt_of_lt_of_le hdmin_pos (hseq_ge n b))))
      · calc ∑ b ∈ Finset.univ.erase a, C a b * uOfR (seq n b)
            ≤ ∑ b ∈ Finset.univ.erase a, C a b * uOfR d_max :=
              Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
                (uOfR_strictMonoOn.monotoneOn (le_trans (le_of_lt hdmin_pos) (hseq_ge n b))
                  hdmax_nn (ih b)) (hC_nn a b)
          _ = deg a * uOfR d_max := (Finset.sum_mul _ _ _).symm
          _ ≤ d_max * uOfR d_max := mul_le_mul_of_nonneg_right (hdeg_le a)
              (le_of_lt (uOfR_pos (lt_of_lt_of_le hdmin_pos (le_trans (hdeg_ge a) (hdeg_le a)))))
  -- Limit `r a := ⨆ n, seq n a`
  let r : Fin m → ℝ := fun a => ⨆ n : ℕ, seq n a
  have hbdd : ∀ a, BddAbove (Set.range (fun n => seq n a)) := fun a =>
    ⟨d_max, by rintro _ ⟨n, rfl⟩; exact hseq_le n a⟩
  have htend : ∀ a, Tendsto (fun n => seq n a) atTop (𝓝 (r a)) := fun a =>
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => hseq_mono n a) (hbdd a)
  have hr_ge : ∀ a, d_min ≤ r a := fun a => le_ciSup_of_le (hbdd a) 0 (le_rfl)
  have hr_pos : ∀ a, 0 < r a := fun a => lt_of_lt_of_le hdmin_pos (hr_ge a)
  refine ⟨r, hr_pos, fun a => ?_⟩
  -- Pass to limit in `ruOfR (seq (n + 1) a) = ∑_{b ≠ a} C a b * uOfR (seq n b)`
  have hrec : ∀ n, ruOfR (seq (n + 1) a) = ∑ b ∈ Finset.univ.erase a, C a b * uOfR (seq n b) := by
    intro n
    rw [hseq_succ]
    exact ruOfR_invRU (Finset.sum_nonneg fun b _ => mul_nonneg (hC_nn a b)
      (le_of_lt (uOfR_pos (lt_of_lt_of_le hdmin_pos (hseq_ge n b)))))
  have hL : Tendsto (fun n => ruOfR (seq (n + 1) a)) atTop (𝓝 (ruOfR (r a))) := by
    have hcont : ContinuousAt ruOfR (r a) :=
      continuousOn_ruOfR.continuousAt (Ici_mem_nhds (hr_pos a))
    exact (hcont.tendsto.comp (htend a)).comp (tendsto_add_atTop_nat 1)
  have hR : Tendsto (fun n => ∑ b ∈ Finset.univ.erase a, C a b * uOfR (seq n b)) atTop
      (𝓝 (∑ b ∈ Finset.univ.erase a, C a b * uOfR (r b))) := by
    refine tendsto_finset_sum _ fun b _ => ?_
    have hcont : ContinuousAt uOfR (r b) :=
      continuousOn_uOfR.continuousAt (Ici_mem_nhds (hr_pos b))
    exact (hcont.tendsto.comp (htend b)).const_mul (C a b)
  exact tendsto_nhds_unique hL (hR.congr fun n => (hrec n).symm)

/-! ### Section 3: Analytic hypotheses -/

/-- **Lieb's Permanental Inequality (Lieb 1966):**
    For every complex Hermitian PSD matrix `A` and any subset `S` of indices,
    `per(A[S, S]) * per(A[Sᶜ, Sᶜ]) ≤ per(A)`. -/
def LiebPermanentInequality : Prop :=
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ), A.PosSemidef →
    ∀ (S : Finset (Fin n)),
      (A.submatrix (fun i : S => i.1) (fun j : S => j.1)).permanent.re *
      (A.submatrix (fun i : (Sᶜ : Finset (Fin n)) => i.1)
        (fun j : (Sᶜ : Finset (Fin n)) => j.1)).permanent.re ≤
      A.permanent.re

/-- **Zhang's Complex-Gaussian Subharmonic Covariance-Change Bound (`arXiv:2612.07595v1`,
    Lemma 3.1 + Eqs. 3.6–3.9):**
    For every unit-diagonal complex Hermitian PSD matrix `A ∈ ℙ_N` (`A_{ii} = 1`, `per(A) > 0`)
    and any positive weights `w_i > 0`, letting `x_i = ∑_j |A_{ij}|^2 w_j`,
    `log per(A) ≥ ∑_i h(x_i; w_i)`. -/
def GaussianSubharmonicBound : Prop :=
  ∀ {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ), A.PosSemidef →
    (∀ i, A i i = 1) → 0 < A.permanent.re →
    ∀ (w : Fin N → ℝ), (∀ i, 0 < w i) →
      ∑ i : Fin N, h_fn (∑ j : Fin N, ‖A i j‖ ^ 2 * w j) (w i) ≤ Real.log A.permanent.re

/-- **Anari–Rezaei Universal Entropy Upper Bound (Anari–Rezaei 2025 / Zhang Lemma 4.1 + Eqs. 4.7,
    B.8, B.18 — Zero PSD Assumption on `C`!):**
    For any symmetric nonnegative matrix `C` with `C_{aa} = 1`, positive off-diagonal row sums,
    and balance parameters `r_a > 0` solving `r_a u(r_a) = ∑_{b ≠ a} C_{ab} u(r_b)`,
    `log per(C) ≤ ∑_a (1/2) log(1 + r_a^2)`. -/
def AnariRezaeiEntropyBound : Prop :=
  ∀ {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ),
    (∀ a b, C a b = C b a) → (∀ a b, 0 ≤ C a b) → (∀ a, C a a = 1) →
    (∀ a, 0 < ∑ b ∈ Finset.univ.erase a, C a b) →
    ∀ (r : Fin m → ℝ), (∀ a, 0 < r a) →
      (∀ a, r a * uOfR (r a) = ∑ b ∈ Finset.univ.erase a, C a b * uOfR (r b)) →
      Real.log C.permanent ≤ ∑ a : Fin m, (1 / 2 : ℝ) * Real.log (1 + (r a) ^ 2)

/-! #### Elementary Permanent Consequences of `LiebPermanentInequality` -/

lemma perm_submatrix_equiv_real {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {R : Type*} [CommSemiring R]
    (M : Matrix β β R) (e : α ≃ β) :
    (M.submatrix e e).permanent = M.permanent := by
  unfold Matrix.permanent
  let ePerm : Equiv.Perm α ≃ Equiv.Perm β := Equiv.permCongr e
  rw [← Equiv.sum_comp ePerm.symm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Equiv.prod_comp e.symm]
  refine Finset.prod_congr rfl fun b _ => by
    simp [ePerm, Matrix.submatrix_apply]

lemma posSemidef_submatrix_fin {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (f : Fin m → Fin n) : (A.submatrix f f).PosSemidef :=
  hA.submatrix f

lemma lieb_unit_diag_ge_one (hLieb : LiebPermanentInequality) :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ), A.PosSemidef → (∀ i, A i i = 1) →
      1 ≤ A.permanent.re := by
  intro n
  induction n with
  | zero =>
    intro A _ _
    simp [Matrix.permanent]
  | succ n ih =>
    intro A hA hdiag
    have hL := hLieb A hA {0}
    have h1 : (A.submatrix (fun i : ({0} : Finset (Fin (n + 1))) => i.1)
        (fun j : ({0} : Finset (Fin (n + 1))) => j.1)).permanent.re = 1 := by
      let e1 : Fin 1 ≃ ({0} : Finset (Fin (n + 1))) :=
        { toFun := fun _ => ⟨0, Finset.mem_singleton_self 0⟩
          invFun := fun _ => 0
          left_inv := fun i => Subsingleton.elim _ _
          right_inv := fun ⟨x, hx⟩ => Subtype.ext (Finset.mem_singleton.mp hx).symm }
      have hpe := perm_submatrix_equiv_real
        (A.submatrix (fun i : ({0} : Finset (Fin (n + 1))) => i.1)
          (fun j : ({0} : Finset (Fin (n + 1))) => j.1)) e1
      rw [← hpe]
      simp [Matrix.permanent, e1, hdiag 0]
    let e2 : Fin n ≃ (({0} : Finset (Fin (n + 1)))ᶜ : Finset (Fin (n + 1))) :=
      { toFun := fun i => ⟨i.succ, by simp [Fin.succ_ne_zero]⟩
        invFun := fun ⟨x, hx⟩ => x.pred (by simpa using hx)
        left_inv := fun i => Fin.pred_succ i
        right_inv := fun ⟨x, hx⟩ => Subtype.ext (Fin.succ_pred x (by simpa using hx)) }
    have hpe2 := perm_submatrix_equiv_real
      (A.submatrix (fun i : (({0} : Finset (Fin (n + 1)))ᶜ : Finset (Fin (n + 1))) => i.1)
        (fun j : (({0} : Finset (Fin (n + 1)))ᶜ : Finset (Fin (n + 1))) => j.1)) e2
    have hA2_psd : (A.submatrix (fun i : Fin n => i.succ) (fun j : Fin n => j.succ)).PosSemidef :=
      hA.submatrix Fin.succ
    have h2 : 1 ≤ (A.submatrix (fun i : (({0} : Finset (Fin (n + 1)))ᶜ : Finset (Fin (n + 1))) => i.1)
        (fun j : (({0} : Finset (Fin (n + 1)))ᶜ : Finset (Fin (n + 1))) => j.1)).permanent.re := by
      rw [← hpe2]
      exact ih (A.submatrix Fin.succ Fin.succ) hA2_psd (fun i => hdiag i.succ)
    rw [h1, one_mul] at hL
    linarith

lemma lieb_2x2_strict_of_offdiag_ne_zero (hLieb : LiebPermanentInequality)
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 1)
    {i j : Fin n} (hij : i ≠ j) (hne : A i j ≠ 0) :
    1 < A.permanent.re := by
  let S : Finset (Fin n) := {i, j}
  have hL := hLieb A hA S
  let e2 : Fin 2 ≃ S :=
    { toFun := fun t => if t = 0 then ⟨i, by simp [S]⟩ else ⟨j, by simp [S]⟩
      invFun := fun ⟨x, hx⟩ => if x = i then 0 else 1
      left_inv := fun t => by fin_cases t <;> simp [hij.symm]
      right_inv := fun ⟨x, hx⟩ => by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · simp
        · simp [hij.symm] }
  have hS_perm : (A.submatrix (fun x : S => x.1) (fun y : S => y.1)).permanent.re = 1 + ‖A i j‖ ^ 2 := by
    rw [← perm_submatrix_equiv_real _ e2]
    have h2 := perm_fin2_eq ((A.submatrix (fun x : S => x.1) (fun y : S => y.1)).submatrix e2 e2)
    rw [h2]
    have hHerm : A j i = star (A i j) := by
      have h := congrFun (congrFun hA.isHermitian.eq j) i
      simpa [Matrix.conjTranspose_apply] using h.symm
    simp only [Matrix.submatrix_apply, e2, Equiv.coe_fn_mk, ↓reduceIte, Fin.isValue,
      Fin.reduceEq, hdiag i, hdiag j, hHerm, mul_one]
    have hmul : A i j * star (A i j) = ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmul, Complex.add_re, Complex.one_re, Complex.ofReal_re]
  have hSc_ge : 1 ≤ (A.submatrix (fun x : (Sᶜ : Finset (Fin n)) => x.1)
      (fun y : (Sᶜ : Finset (Fin n)) => y.1)).permanent.re := by
    let eC : Fin ((Sᶜ : Finset (Fin n)).card) ≃ (Sᶜ : Finset (Fin n)) :=
      ((Sᶜ : Finset (Fin n)).equivFinOfCardEq rfl).symm
    rw [← perm_submatrix_equiv_real _ eC]
    exact lieb_unit_diag_ge_one hLieb _ (hA.submatrix (fun t => (eC t).1)) (fun t => hdiag (eC t).1)
  rw [hS_perm] at hL
  have hpos : 0 < ‖A i j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  nlinarith

/-- Deleting block `a` from an `(m + 1) * k` block matrix using `Fin.succAbove a`. -/
def deleteBlock {m k : ℕ} (A : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * k)) ℂ)
    (a : Fin (m + 1)) : Matrix (Fin (m * k)) (Fin (m * k)) ℂ :=
  A.submatrix
    (fun idx => finProdFinEquiv (a.succAbove (finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2))
    (fun idx => finProdFinEquiv (a.succAbove (finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2))

lemma deleteBlock_posSemidef {m k : ℕ} {A : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * k)) ℂ}
    (hA : A.PosSemidef) (a : Fin (m + 1)) : (deleteBlock A a).PosSemidef :=
  hA.submatrix _

lemma blockMatrix_deleteBlock {m k : ℕ} (A : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * k)) ℂ)
    (a : Fin (m + 1)) (x y : Fin m) :
    blockMatrix (deleteBlock A a) x y = blockMatrix A (a.succAbove x) (a.succAbove y) := by
  ext u v
  simp only [blockMatrix, deleteBlock, Matrix.submatrix_apply, Equiv.symm_apply_apply]

lemma lieb_deleteBlock_le (hLieb : LiebPermanentInequality) {m k : ℕ}
    {A : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * k)) ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ b : Fin (m + 1), blockMatrix A b b = 1) (a : Fin (m + 1)) :
    (deleteBlock A a).permanent.re ≤ A.permanent.re := by
  let S : Finset (Fin ((m + 1) * k)) :=
    Finset.univ.image (fun u : Fin k => finProdFinEquiv (a, u))
  have hL := hLieb A hA S
  have hS_perm : (A.submatrix (fun i : S => i.1) (fun j : S => j.1)).permanent.re = 1 := by
    let eS : Fin k ≃ S :=
      { toFun := fun u => ⟨finProdFinEquiv (a, u), Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
        invFun := fun ⟨idx, _⟩ => (finProdFinEquiv.symm idx).2
        left_inv := fun u => by simp
        right_inv := fun ⟨idx, hidx⟩ => by
          rcases Finset.mem_image.mp hidx with ⟨u, -, rfl⟩
          simp }
    rw [← perm_submatrix_equiv_real _ eS]
    have hmat : (A.submatrix (fun i : S => i.1) (fun j : S => j.1)).submatrix eS eS = 1 := by
      ext u v
      simpa [eS, blockMatrix] using congr_fun (congr_fun (hdiag a) u) v
    rw [hmat, Matrix.permanent_one, Complex.one_re]
  have hSc_perm : (A.submatrix (fun i : (Sᶜ : Finset (Fin ((m + 1) * k))) => i.1)
      (fun j : (Sᶜ : Finset (Fin ((m + 1) * k))) => j.1)).permanent =
      (deleteBlock A a).permanent := by
    let f : Fin (m * k) → (Sᶜ : Finset (Fin ((m + 1) * k))) := fun idx =>
      ⟨finProdFinEquiv (a.succAbove (finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2), by
        simp only [S, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro u hEq
        have hp := congr_arg Prod.fst (finProdFinEquiv.injective hEq)
        exact Fin.succAbove_ne a _ hp.symm⟩
    have hfinj : Function.Injective f := by
      intro idx₁ idx₂ hEq
      have hval : finProdFinEquiv (a.succAbove (finProdFinEquiv.symm idx₁).1, (finProdFinEquiv.symm idx₁).2) =
          finProdFinEquiv (a.succAbove (finProdFinEquiv.symm idx₂).1, (finProdFinEquiv.symm idx₂).2) :=
        congr_arg Subtype.val hEq
      have h1 := finProdFinEquiv.injective hval
      have hp1 : (finProdFinEquiv.symm idx₁).1 = (finProdFinEquiv.symm idx₂).1 :=
        a.succAbove_right_injective (congr_arg Prod.fst h1)
      have hp2 : (finProdFinEquiv.symm idx₁).2 = (finProdFinEquiv.symm idx₂).2 := by
        have hs := congr_arg Prod.snd h1; exact hs
      exact finProdFinEquiv.symm.injective (Prod.ext hp1 hp2)
    have hcard_S : S.card = k := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro u₁ u₂ h; exact congr_arg Prod.snd (finProdFinEquiv.injective h)
    have hcard_eq : Fintype.card (Fin (m * k)) = Fintype.card (Sᶜ : Finset (Fin ((m + 1) * k))) := by
      simp only [Fintype.card_fin, Fintype.card_coe, Finset.card_compl, hcard_S]
      have : (m + 1) * k - k = m * k := by
        rw [Nat.add_mul, one_mul, Nat.add_sub_cancel]
      exact this.symm
    let eC : Fin (m * k) ≃ (Sᶜ : Finset (Fin ((m + 1) * k))) :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard_eq⟩)
    rw [← perm_submatrix_equiv_real _ eC]
    rfl
  rw [hS_perm, one_mul, hSc_perm] at hL
  exact hL

/-- Deleting two distinct blocks `a ≠ b` from an `(m + 2) * k` block matrix. -/
noncomputable def deleteTwoBlocks {m k : ℕ}
    (A : Matrix (Fin ((m + 2) * k)) (Fin ((m + 2) * k)) ℂ)
    {a b : Fin (m + 2)} (hab : a ≠ b) : Matrix (Fin (m * k)) (Fin (m * k)) ℂ :=
  let T : Finset (Fin (m + 2)) := (Finset.univ.erase a).erase b
  have hT : T.card = m := by
    have h := card_erase_erase_eq hab
    simpa [T] using h
  let eT : Fin m ≃ T := (T.equivFinOfCardEq hT).symm
  A.submatrix
    (fun idx => finProdFinEquiv ((eT (finProdFinEquiv.symm idx).1).1, (finProdFinEquiv.symm idx).2))
    (fun idx => finProdFinEquiv ((eT (finProdFinEquiv.symm idx).1).1, (finProdFinEquiv.symm idx).2))

/-- Deleting two distinct indices `a ≠ b` from an `(m + 2) × (m + 2)` real matrix. -/
noncomputable def deletePairReal {m : ℕ} (C : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    {a b : Fin (m + 2)} (hab : a ≠ b) : Matrix (Fin m) (Fin m) ℝ :=
  let T : Finset (Fin (m + 2)) := (Finset.univ.erase a).erase b
  have hT : T.card = m := by
    have h := card_erase_erase_eq hab
    simpa [T] using h
  let eT : Fin m ≃ T := (T.equivFinOfCardEq hT).symm
  C.submatrix (fun i => (eT i).1) (fun j => (eT j).1)

lemma deleteTwoBlocks_posSemidef {m k : ℕ}
    {A : Matrix (Fin ((m + 2) * k)) (Fin ((m + 2) * k)) ℂ} (hA : A.PosSemidef)
    {a b : Fin (m + 2)} (hab : a ≠ b) : (deleteTwoBlocks A hab).PosSemidef :=
  hA.submatrix _

lemma lieb_two_blocks_k2 (hLieb : LiebPermanentInequality) {m : ℕ}
    {A : Matrix (Fin ((m + 2) * 2)) (Fin ((m + 2) * 2)) ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ c : Fin (m + 2), blockMatrix A c c = 1)
    {a b : Fin (m + 2)} (hab : a ≠ b) :
    (1 + ‖(blockMatrix A a b).permanent‖) ^ 2 * (deleteTwoBlocks A hab).permanent.re ≤
      A.permanent.re := by
  let S : Finset (Fin ((m + 2) * 2)) :=
    Finset.univ.filter (fun idx => (finProdFinEquiv.symm idx).1 = a ∨ (finProdFinEquiv.symm idx).1 = b)
  have hL := hLieb A hA S
  -- First factor: `S` is the `4 × 4` block `twoBlockMatrix (blockMatrix A a b)`
  let gS : Fin 4 → S := fun t =>
    let p := (finProdFinEquiv (m := 2) (n := 2)).symm t
    ⟨finProdFinEquiv (if p.1 = 0 then a else b, p.2), by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
      split_ifs <;> simp⟩
  have hgS_inj : Function.Injective gS := by
    intro t₁ t₂ hEq
    have h1 := finProdFinEquiv.injective (congr_arg Subtype.val hEq)
    have hp1 : ((finProdFinEquiv (m := 2) (n := 2)).symm t₁).1 =
        ((finProdFinEquiv (m := 2) (n := 2)).symm t₂).1 := by
      have hf := congr_arg Prod.fst h1
      dsimp only at hf
      generalize ((finProdFinEquiv (m := 2) (n := 2)).symm t₁).1 = a₁ at hf ⊢
      generalize ((finProdFinEquiv (m := 2) (n := 2)).symm t₂).1 = a₂ at hf ⊢
      fin_cases a₁ <;> fin_cases a₂ <;> simp_all [hab.symm]
    have hp2 : ((finProdFinEquiv (m := 2) (n := 2)).symm t₁).2 =
        ((finProdFinEquiv (m := 2) (n := 2)).symm t₂).2 := by
      have hs := congr_arg Prod.snd h1
      exact hs
    exact (finProdFinEquiv (m := 2) (n := 2)).symm.injective (Prod.ext hp1 hp2)
  have hgS_surj : Function.Surjective gS := by
    intro ⟨idx, hidx⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
    let p := finProdFinEquiv.symm idx
    rcases hidx with ha | hb
    · refine ⟨finProdFinEquiv ((0 : Fin 2), p.2), Subtype.ext ?_⟩
      simp only [gS, Equiv.symm_apply_apply, ↓reduceIte]
      rw [← ha, show (p.1, p.2) = p from Prod.mk.eta, Equiv.apply_symm_apply]
    · refine ⟨finProdFinEquiv ((1 : Fin 2), p.2), Subtype.ext ?_⟩
      simp only [gS, Equiv.symm_apply_apply, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
      rw [← hb, show (p.1, p.2) = p from Prod.mk.eta, Equiv.apply_symm_apply]
  let eS : Fin 4 ≃ S := Equiv.ofBijective gS ⟨hgS_inj, hgS_surj⟩
  have hS_mat : (A.submatrix (fun i : S => i.1) (fun j : S => j.1)).submatrix eS eS =
      twoBlockMatrix (blockMatrix A a b) := by
    ext i j
    simp only [Matrix.submatrix_apply, eS, Equiv.ofBijective_apply, gS, twoBlockMatrix]
    have hba : blockMatrix A b a = (blockMatrix A a b)ᴴ := by
      ext u v
      simp only [blockMatrix, Matrix.conjTranspose_apply]
      simpa [Matrix.conjTranspose_apply] using
        (congr_fun (congr_fun hA.isHermitian.eq (finProdFinEquiv (b, u))) (finProdFinEquiv (a, v))).symm
    generalize (finProdFinEquiv (m := 2) (n := 2)).symm i = pi
    generalize (finProdFinEquiv (m := 2) (n := 2)).symm j = pj
    rcases pi with ⟨i₁, i₂⟩
    rcases pj with ⟨j₁, j₂⟩
    fin_cases i₁ <;> fin_cases j₁
    · simpa [blockMatrix] using congr_fun (congr_fun (hdiag a) i₂) j₂
    · simp [blockMatrix]
    · simpa [blockMatrix] using congr_fun (congr_fun hba i₂) j₂
    · simpa [blockMatrix] using congr_fun (congr_fun (hdiag b) i₂) j₂
  have hS_ge : (1 + ‖(blockMatrix A a b).permanent‖) ^ 2 ≤
      (A.submatrix (fun i : S => i.1) (fun j : S => j.1)).permanent.re := by
    rw [← perm_submatrix_equiv_real _ eS, hS_mat]
    exact (pillar2_k2_two_block_perm (blockMatrix A a b)).2
  -- Second factor: `Sᶜ` is `deleteTwoBlocks A hab`
  let T : Finset (Fin (m + 2)) := (Finset.univ.erase a).erase b
  have hT : T.card = m := by simpa [T] using card_erase_erase_eq hab
  let eT : Fin m ≃ T := (T.equivFinOfCardEq hT).symm
  let gC : Fin (m * 2) → (Sᶜ : Finset (Fin ((m + 2) * 2))) := fun idx =>
    ⟨finProdFinEquiv ((eT (finProdFinEquiv.symm idx).1).1, (finProdFinEquiv.symm idx).2), by
      simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.symm_apply_apply, not_or]
      have hm := (eT (finProdFinEquiv.symm idx).1).2
      exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1, (Finset.mem_erase.mp hm).1⟩⟩
  have hgC_inj : Function.Injective gC := by
    intro idx₁ idx₂ hEq
    have hval : finProdFinEquiv ((eT (finProdFinEquiv.symm idx₁).1).1, (finProdFinEquiv.symm idx₁).2) =
        finProdFinEquiv ((eT (finProdFinEquiv.symm idx₂).1).1, (finProdFinEquiv.symm idx₂).2) :=
      congr_arg Subtype.val hEq
    have h1 := finProdFinEquiv.injective hval
    have hp1 := eT.injective (Subtype.ext (congr_arg Prod.fst h1))
    have hp2 := congr_arg Prod.snd h1
    exact finProdFinEquiv.symm.injective (Prod.ext hp1 hp2)
  have hgC_surj : Function.Surjective gC := by
    intro ⟨idx, hidx⟩
    simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hidx
    let p := finProdFinEquiv.symm idx
    have hpT : p.1 ∈ T := Finset.mem_erase.mpr ⟨hidx.2, Finset.mem_erase.mpr ⟨hidx.1, Finset.mem_univ _⟩⟩
    refine ⟨finProdFinEquiv (eT.symm ⟨p.1, hpT⟩, p.2), Subtype.ext ?_⟩
    simp only [gC, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    rw [show (p.1, p.2) = p from Prod.mk.eta, Equiv.apply_symm_apply]
  let eC : Fin (m * 2) ≃ (Sᶜ : Finset (Fin ((m + 2) * 2))) := Equiv.ofBijective gC ⟨hgC_inj, hgC_surj⟩
  have hSc_perm : (A.submatrix (fun i : (Sᶜ : Finset (Fin ((m + 2) * 2))) => i.1)
      (fun j : (Sᶜ : Finset (Fin ((m + 2) * 2))) => j.1)).permanent =
      (deleteTwoBlocks A hab).permanent := by
    rw [← perm_submatrix_equiv_real _ eC]
    rfl
  rw [hSc_perm] at hL
  have hnn : 0 ≤ (deleteTwoBlocks A hab).permanent.re :=
    (posSemidef_perm_real_nonneg (deleteTwoBlocks_posSemidef hA hab)).2
  exact le_trans (mul_le_mul_of_nonneg_right hS_ge hnn) hL

/-! ### Section 4: Block Gaussian Lower Bound & Theorem B (`k ≥ 3`, Strong Modulus + Equality) -/

private lemma exists_pos_of_sum_pos {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (h : 0 < ∑ i ∈ s, f i) : ∃ i ∈ s, 0 < f i := by
  by_contra hall
  push_neg at hall
  linarith [Finset.sum_nonpos hall]

/-- **Block Gaussian Lower Bound (Zhang Lemma 3.1 + Pillar 1 + Pillar 2 + Hölder):**
    For any `k ≥ 2`, complex PSD `A ∈ ℙ_{mk}` with `A_{aa} = I_k`, positive `per(A)`, and
    positive balance parameters `r_a` solving `r_a u(r_a) = ∑_{b ≠ a} |per(A_{ab})| u(r_b)`,
    `log per(A) ≥ ∑_a k * h(u(r_a) + γ_k^* r_a u(r_a); u(r_a))`. -/
theorem block_gaussian_lower_bound (hGauss : GaussianSubharmonicBound)
    {m k : ℕ} (hk : 2 ≤ k) {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ a : Fin m, blockMatrix A a a = 1)
    (hA_perm : 0 < A.permanent.re)
    {r : Fin m → ℝ} (hr_pos : ∀ a, 0 < r a)
    (hbal : ∀ a : Fin m, r a * uOfR (r a) =
      ∑ b ∈ Finset.univ.erase a, modulusBlockPermMatrix A a b * uOfR (r b)) :
    ∑ a : Fin m, (k : ℝ) * h_fn (uOfR (r a) + gammaStar k * r a * uOfR (r a)) (uOfR (r a)) ≤
      Real.log A.permanent.re := by
  have hunit : ∀ i : Fin (m * k), A i i = 1 := by
    intro i
    let p := finProdFinEquiv.symm i
    have h1 := congr_fun (congr_fun (hdiag p.1) p.2) p.2
    simp only [blockMatrix, Matrix.one_apply_eq] at h1
    rwa [show (p.1, p.2) = p from Prod.mk.eta, Equiv.apply_symm_apply] at h1
  let w : Fin (m * k) → ℝ := fun idx => uOfR (r (finProdFinEquiv.symm idx).1)
  have hw_pos : ∀ i, 0 < w i := fun i => uOfR_pos (hr_pos _)
  have hg := hGauss A hA hunit hA_perm w hw_pos
  -- Rewrite LHS of `hg` in block coordinates `(a, l)`
  let s : Fin m → Fin k → ℝ := fun a l =>
    ∑ b ∈ Finset.univ.erase a, rowNormSq (blockMatrix A a b) l * uOfR (r b)
  have hrew_sum : ∑ i : Fin (m * k), h_fn (∑ j : Fin (m * k), ‖A i j‖ ^ 2 * w j) (w i) =
      ∑ a : Fin m, ∑ l : Fin k, h_fn (uOfR (r a) + s a l) (uOfR (r a)) := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
    have hwi : w (finProdFinEquiv (a, l)) = uOfR (r a) := by
      simp only [w, Equiv.symm_apply_apply]
    rw [hwi]
    congr 1
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hterm : ∀ b : Fin m, (∑ v : Fin k, ‖A (finProdFinEquiv (a, l)) (finProdFinEquiv (b, v))‖ ^ 2 *
        w (finProdFinEquiv (b, v))) = rowNormSq (blockMatrix A a b) l * uOfR (r b) := by
      intro b
      simp only [w, Equiv.symm_apply_apply, ← Finset.sum_mul, rowNormSq, blockMatrix]
    simp_rw [hterm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    congr 1
    have hdiag_norm : rowNormSq (blockMatrix A a a) l = 1 := by
      rw [hdiag a]; unfold rowNormSq
      have h1 : ∀ v : Fin k, ‖(1 : Matrix (Fin k) (Fin k) ℂ) l v‖ ^ 2 = if l = v then 1 else 0 := by
        intro v; by_cases h : l = v <;> simp [Matrix.one_apply, h]
      simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hdiag_norm, one_mul]
  rw [hrew_sum] at hg
  refine le_trans ?_ hg
  refine Finset.sum_le_sum fun a _ => ?_
  have hu0 : 0 < uOfR (r a) := uOfR_pos (hr_pos a)
  have hu1 : uOfR (r a) < 1 := uOfR_lt_one (le_of_lt (hr_pos a))
  -- Verify `s a l > 0` for all `l` (since `∑_{b ≠ a} |per(A_{ab})| u(r_b) = r_a u(r_a) > 0`)
  have hs_pos : ∀ l : Fin k, 0 < s a l := by
    intro l
    have hsum_pos : 0 < ∑ b ∈ Finset.univ.erase a, modulusBlockPermMatrix A a b * uOfR (r b) := by
      rw [← hbal a]; exact mul_pos (hr_pos a) hu0
    obtain ⟨b₀, hb₀, hterm_pos⟩ := exists_pos_of_sum_pos hsum_pos
    have hperm_ne : (blockMatrix A a b₀).permanent ≠ 0 := by
      intro h0
      simp [modulusBlockPermMatrix, h0] at hterm_pos
    have hrn_pos : 0 < rowNormSq (blockMatrix A a b₀) l := rowNormSq_pos_of_perm_ne_zero hperm_ne l
    have hsingle : rowNormSq (blockMatrix A a b₀) l * uOfR (r b₀) ≤ s a l :=
      Finset.single_le_sum (fun b _ => mul_nonneg (rowNormSq_nonneg _ l) (le_of_lt (uOfR_pos (hr_pos b)))) hb₀
    exact lt_of_lt_of_le (mul_pos hrn_pos (uOfR_pos (hr_pos b₀))) hsingle
  -- Step 1: Pillar 1 geometric-mean Jensen
  have hjensen := pillar1_jensen_geomMean (by omega : 1 ≤ k) hu0 hu1 (s a) hs_pos
  -- Step 2: Hölder + Pillar 2 gives `(∏_l s a l)^{1/k} ≥ γ_k^* r_a u(r_a)`
  have hholder := holder_geomMean_sum (by omega : 1 ≤ k) (Finset.univ.erase a)
    (fun b l => rowNormSq (blockMatrix A a b) l * uOfR (r b))
    (fun b _ l => mul_nonneg (rowNormSq_nonneg _ l) (le_of_lt (uOfR_pos (hr_pos b))))
  have hgeom_ge : gammaStar k * r a * uOfR (r a) ≤ (∏ l : Fin k, s a l) ^ (1 / (k : ℝ)) := by
    calc gammaStar k * r a * uOfR (r a)
        = gammaStar k * (r a * uOfR (r a)) := by ring
      _ = gammaStar k * ∑ b ∈ Finset.univ.erase a, modulusBlockPermMatrix A a b * uOfR (r b) := by
            rw [hbal a]
      _ = ∑ b ∈ Finset.univ.erase a, (gammaStar k * ‖(blockMatrix A a b).permanent‖) * uOfR (r b) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by unfold modulusBlockPermMatrix; ring
      _ ≤ ∑ b ∈ Finset.univ.erase a, (∏ l : Fin k, rowNormSq (blockMatrix A a b) l) ^ (1 / (k : ℝ)) * uOfR (r b) := by
            refine Finset.sum_le_sum fun b _ => ?_
            exact mul_le_mul_of_nonneg_right
              (pillar2_unified_bound hk (isContraction_of_posSemidef_diag_one hA hdiag a b))
              (le_of_lt (uOfR_pos (hr_pos b)))
      _ = ∑ b ∈ Finset.univ.erase a, (∏ l : Fin k, (rowNormSq (blockMatrix A a b) l * uOfR (r b))) ^ (1 / (k : ℝ)) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            have h1 : 0 ≤ ∏ l : Fin k, rowNormSq (blockMatrix A a b) l :=
              Finset.prod_nonneg fun l _ => rowNormSq_nonneg _ l
            have h2 : 0 ≤ uOfR (r b) := le_of_lt (uOfR_pos (hr_pos b))
            have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
            rw [Real.mul_rpow h1 (pow_nonneg h2 k), ← Real.rpow_natCast (uOfR (r b)) k,
              ← Real.rpow_mul h2, mul_one_div_cancel hk_pos.ne', Real.rpow_one]
      _ ≤ (∏ l : Fin k, s a l) ^ (1 / (k : ℝ)) := hholder
  -- Step 3: Pillar 1 monotonicity
  have ht1 : 0 < gammaStar k * r a * uOfR (r a) :=
    mul_pos (mul_pos (gammaStar_pos hk) (hr_pos a)) hu0
  have hmono := pillar1_mono_add hu0 hu1 ht1 hgeom_ge
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  exact le_trans (mul_le_mul_of_nonneg_left hmono hk_nn) hjensen

/-- Helper: deleting an isolated row/column `a` (where `C a b = 0` and `C b a = 0` for `b ≠ a`,
    `C a a = 1`) preserves the permanent of `C`. -/
lemma perm_eq_delete_isolated {m : ℕ} {C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {a : Fin (m + 1)} (hdiag : C a a = 1) (hrow : ∀ b, b ≠ a → C a b = 0) :
    C.permanent = (C.submatrix a.succAbove a.succAbove).permanent := by
  rw [Matrix.permanent]
  have hzero : ∀ σ : Equiv.Perm (Fin (m + 1)), σ a ≠ a → ∏ i : Fin (m + 1), C (σ i) i = 0 := by
    intro σ hne
    have hcol : σ.symm a ≠ a := fun h => hne (by simpa using congr_arg σ h.symm)
    refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm a)) ?_
    simp [hrow _ hcol]
  have hfilt : ∑ σ : Equiv.Perm (Fin (m + 1)), ∏ i : Fin (m + 1), C (σ i) i =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 1)) => σ a = a),
        ∏ i : Fin (m + 1), C (σ i) i := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot => ?_
    exact hzero σ (by simpa using hnot)
  rw [hfilt, Matrix.permanent]
  -- Bijection between `Equiv.Perm (Fin m)` and `{σ : Perm (Fin (m + 1)) | σ a = a}` via `a.succAbove`
  let invSucc : ∀ (x : Fin (m + 1)), x ≠ a → Fin m := fun x h =>
    Classical.choose (Fin.exists_succAbove_eq h)
  have hinv : ∀ (x : Fin (m + 1)) (h : x ≠ a), a.succAbove (invSucc x h) = x := fun x h =>
    Classical.choose_spec (Fin.exists_succAbove_eq h)
  have hinv_succ : ∀ y : Fin m, invSucc (a.succAbove y) (Fin.succAbove_ne a y) = y := fun y =>
    a.succAbove_right_injective (hinv (a.succAbove y) (Fin.succAbove_ne a y))
  let liftFun : Equiv.Perm (Fin m) → Fin (m + 1) → Fin (m + 1) := fun τ x =>
    if h : x = a then a else a.succAbove (τ (invSucc x h))
  have hlift_inv : ∀ (τ : Equiv.Perm (Fin m)) (x : Fin (m + 1)),
      liftFun τ.symm (liftFun τ x) = x := by
    intro τ x
    by_cases h : x = a
    · subst h; simp [liftFun]
    · simp only [liftFun, h, ↓reduceDIte, Fin.succAbove_ne a, hinv_succ, Equiv.symm_apply_apply, hinv]
  let lift : Equiv.Perm (Fin m) → Equiv.Perm (Fin (m + 1)) := fun τ =>
    { toFun := liftFun τ
      invFun := liftFun τ.symm
      left_inv := hlift_inv τ
      right_inv := fun x => by simpa using hlift_inv τ.symm x }
  symm
  refine Finset.sum_bij (fun τ _ => lift τ) ?_ ?_ ?_ ?_
  · intro τ _; simp [lift, liftFun]
  · intro τ₁ _ τ₂ _ hEq
    ext y
    have h1 := congr_arg (fun g : Equiv.Perm (Fin (m + 1)) => g (a.succAbove y)) hEq
    simp only [lift, Equiv.coe_fn_mk, liftFun, Fin.succAbove_ne a, ↓reduceDIte, hinv_succ] at h1
    exact congr_arg Fin.val (a.succAbove_right_injective h1)
  · intro σ hσ
    have hσa : σ a = a := (Finset.mem_filter.mp hσ).2
    have hσ_ne : ∀ y : Fin m, σ (a.succAbove y) ≠ a := fun y h =>
      Fin.succAbove_ne a y (σ.injective (h.trans hσa.symm))
    let f : Fin m → Fin m := fun y => invSucc (σ (a.succAbove y)) (hσ_ne y)
    have hfinj : Function.Injective f := fun y₁ y₂ h =>
      a.succAbove_right_injective (σ.injective (by
        have h1 := congr_arg a.succAbove h
        dsimp only [f] at h1
        rw [hinv _ (hσ_ne y₁), hinv _ (hσ_ne y₂)] at h1
        exact h1))
    let τ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    refine ⟨τ, Finset.mem_univ _, ?_⟩
    ext x
    by_cases h : x = a
    · subst h; simp [lift, liftFun, hσa]
    · simp only [lift, Equiv.coe_fn_mk, liftFun, h, ↓reduceDIte, τ, Equiv.ofBijective_apply, f, hinv]
  · intro τ _
    rw [Fin.prod_univ_succAbove _ a]
    have hfix : lift τ a = a := by simp [lift, liftFun]
    rw [hfix, hdiag, one_mul]
    refine Finset.prod_congr rfl fun y _ => ?_
    simp only [Matrix.submatrix_apply, lift, Equiv.coe_fn_mk, liftFun, Fin.succAbove_ne a,
      ↓reduceDIte, hinv_succ]

/-- Symmetry of `modulusBlockPermMatrix A` for Hermitian PSD `A`. -/
lemma modulusBlockPermMatrix_symm {m k : ℕ}
    {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ} (hA : A.PosSemidef) (a b : Fin m) :
    modulusBlockPermMatrix A a b = modulusBlockPermMatrix A b a := by
  have hG := (blockPermanentMatrix_posSemidef hA).isHermitian
  have h1 := congr_fun (congr_fun hG.eq a) b
  simp only [Matrix.conjTranspose_apply, blockPermanentMatrix] at h1
  unfold modulusBlockPermMatrix
  rw [← h1, norm_star]

lemma modulusBlockPermMatrix_diag_one {m k : ℕ}
    {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ}
    (hdiag : ∀ a : Fin m, blockMatrix A a a = 1) (a : Fin m) :
    modulusBlockPermMatrix A a a = 1 := by
  simp [modulusBlockPermMatrix, hdiag a, Matrix.permanent_one]

/-- Strict Theorem B when every row of `C = |G|` has a positive off-diagonal entry. -/
theorem theoremB_normalized_strict_of_no_isolated
    (hLieb : LiebPermanentInequality)
    (hGauss : GaussianSubharmonicBound)
    (hAR : AnariRezaeiEntropyBound)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 3 ≤ k)
    {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ a : Fin m, blockMatrix A a a = 1)
    (hpos_deg : ∀ a : Fin m, 0 < ∑ b ∈ Finset.univ.erase a, modulusBlockPermMatrix A a b) :
    (modulusBlockPermMatrix A).permanent < A.permanent.re := by
  let C := modulusBlockPermMatrix A
  have hC_symm : ∀ a b, C a b = C b a := modulusBlockPermMatrix_symm hA
  have hC_nn : ∀ a b, 0 ≤ C a b := fun a b => norm_nonneg _
  have hC_diag : ∀ a, C a a = 1 := modulusBlockPermMatrix_diag_one hdiag
  obtain ⟨r, hr_pos, hbal⟩ := exists_balance_params hm hC_nn hpos_deg
  have hunit : ∀ i : Fin (m * k), A i i = 1 := by
    intro i
    let p := finProdFinEquiv.symm i
    have h1 := congr_fun (congr_fun (hdiag p.1) p.2) p.2
    simp only [blockMatrix, Matrix.one_apply_eq] at h1
    rwa [show (p.1, p.2) = p from Prod.mk.eta, Equiv.apply_symm_apply] at h1
  have hA_ge1 : 1 ≤ A.permanent.re := lieb_unit_diag_ge_one hLieb A hA hunit
  have hA_pos : 0 < A.permanent.re := by linarith
  have hC_ge1 : 1 ≤ C.permanent := by
    unfold Matrix.permanent
    have h1 : (1 : ℝ) = ∏ a : Fin m, C ((1 : Equiv.Perm (Fin m)) a) a := by simp [hC_diag]
    rw [h1]
    exact Finset.single_le_sum (f := fun σ : Equiv.Perm (Fin m) => ∏ a : Fin m, C (σ a) a)
      (fun σ _ => Finset.prod_nonneg fun a _ => hC_nn _ _)
      (Finset.mem_univ (1 : Equiv.Perm (Fin m)))
  have hC_pos : 0 < C.permanent := by linarith
  have hLB := block_gaussian_lower_bound hGauss (by omega : 2 ≤ k) hA hdiag hA_pos hr_pos hbal
  have hUB := hAR C hC_symm hC_nn hC_diag hpos_deg r hr_pos hbal
  have hstrict_sum :
      ∑ a : Fin m, (1 / 2 : ℝ) * Real.log (1 + (r a) ^ 2) <
        ∑ a : Fin m, (k : ℝ) * h_fn (uOfR (r a) + gammaStar k * r a * uOfR (r a)) (uOfR (r a)) := by
    haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      fun a _ => scalar_gap_all_kge3 hk (hr_pos a)
  have hlog_lt : Real.log C.permanent < Real.log A.permanent.re := by linarith
  rwa [Real.log_lt_log_iff hC_pos hA_pos] at hlog_lt

/-- Induction on `m` stripping isolated blocks via Lieb's inequality for normalized Theorem B. -/
theorem theoremB_normalized_induction
    (hLieb : LiebPermanentInequality)
    (hGauss : GaussianSubharmonicBound)
    (hAR : AnariRezaeiEntropyBound)
    {k : ℕ} (hk : 3 ≤ k) :
    ∀ {m : ℕ} {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ},
      A.PosSemidef → (∀ a : Fin m, blockMatrix A a a = 1) →
      (modulusBlockPermMatrix A).permanent ≤ A.permanent.re ∧
      ((∃ a b : Fin m, a ≠ b ∧ modulusBlockPermMatrix A a b ≠ 0) →
        (modulusBlockPermMatrix A).permanent < A.permanent.re) := by
  intro m
  induction m with
  | zero =>
    intro A _ _
    refine ⟨?_, ?_⟩
    · haveI : IsEmpty (Fin (0 * k)) := ⟨fun i => Fin.elim0 (Fin.cast (zero_mul k) i)⟩
      have h1 : A.permanent = 1 := by
        unfold Matrix.permanent
        rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (0 * k)))]
        · simp
        · intro σ _ hne; exact (hne (Equiv.ext fun i => isEmptyElim i)).elim
        · intro h; exact (h (Finset.mem_univ 1)).elim
      have h2 : (modulusBlockPermMatrix A).permanent = 1 := by
        unfold Matrix.permanent
        rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 0))]
        · simp
        · intro σ _ hne; exact (hne (Equiv.ext fun i => Fin.elim0 i)).elim
        · intro h; exact (h (Finset.mem_univ 1)).elim
      rw [h1, h2]; simp
    · rintro ⟨a, -⟩; exact Fin.elim0 a
  | succ m ih =>
    intro A hA hdiag
    let C := modulusBlockPermMatrix A
    by_cases hall : ∀ a : Fin (m + 1), 0 < ∑ b ∈ Finset.univ.erase a, C a b
    · have hlt := theoremB_normalized_strict_of_no_isolated hLieb hGauss hAR
        (by omega : 1 ≤ m + 1) hk hA hdiag hall
      exact ⟨le_of_lt hlt, fun _ => hlt⟩
    · push_neg at hall
      rcases hall with ⟨a₀, ha₀⟩
      have hC_nn : ∀ a b, 0 ≤ C a b := fun _ _ => norm_nonneg _
      have hrow0 : ∀ b : Fin (m + 1), b ≠ a₀ → C a₀ b = 0 := by
        intro b hba
        have hsum0 : ∑ x ∈ Finset.univ.erase a₀, C a₀ x = 0 :=
          le_antisymm ha₀ (Finset.sum_nonneg fun x _ => hC_nn a₀ x)
        exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hC_nn a₀ x).mp hsum0 b
          (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩)
      have hC_eq : C.permanent = (modulusBlockPermMatrix (deleteBlock A a₀)).permanent := by
        have h1 := perm_eq_delete_isolated (C := C) (a := a₀)
          (modulusBlockPermMatrix_diag_one hdiag a₀) hrow0
        rw [h1]
        congr 1
        ext x y
        simp [C, modulusBlockPermMatrix, blockMatrix_deleteBlock]
      have hdel_psd := deleteBlock_posSemidef hA a₀
      have hdel_diag : ∀ x : Fin m, blockMatrix (deleteBlock A a₀) x x = 1 := fun x => by
        rw [blockMatrix_deleteBlock]; exact hdiag (a₀.succAbove x)
      have hlieb := lieb_deleteBlock_le hLieb hA hdiag a₀
      obtain ⟨ih_le, ih_strict⟩ := ih hdel_psd hdel_diag
      refine ⟨?_, ?_⟩
      · rw [hC_eq]; exact le_trans ih_le hlieb
      · rintro ⟨a, b, hab, hne⟩
        have ha_ne : a ≠ a₀ := fun h => by subst h; exact hne (hrow0 b hab.symm)
        have hb_ne : b ≠ a₀ := fun h => by
          subst h
          have hsym := modulusBlockPermMatrix_symm hA a b
          exact hne (hsym.trans (hrow0 a hab))
        obtain ⟨x, hx⟩ := Fin.exists_succAbove_eq ha_ne
        obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hb_ne
        have hxy : x ≠ y := fun h => hab (by rw [← hx, ← hy, h])
        have hne' : modulusBlockPermMatrix (deleteBlock A a₀) x y ≠ 0 := by
          simpa [modulusBlockPermMatrix, blockMatrix_deleteBlock, hx, hy] using hne
        rw [hC_eq]
        exact lt_of_lt_of_le (ih_strict ⟨x, y, hxy, hne'⟩) hlieb

/-- Helper: permanent of a diagonal matrix equals the product of its diagonal entries. -/
lemma permanent_eq_prod_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommSemiring R] {M : Matrix ι ι R} (hdiag : ∀ i j, i ≠ j → M i j = 0) :
    M.permanent = ∏ i : ι, M i i := by
  unfold Matrix.permanent
  rw [Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp
  · intro σ _ hne
    have hex : ∃ i : ι, σ i ≠ i := by
      by_contra hall; push_neg at hall
      exact hne (Equiv.ext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hdiag _ _ hi)
  · intro h; exact (h (Finset.mem_univ 1)).elim

/-- Helper: when `k ≥ 1` and `A` has diagonal diagonal-blocks and is block-diagonal,
    `per(A) = per(G)`. -/
lemma perm_eq_of_isBlockDiagonal_hasDiagonalBlocks {m k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ}
    (hdiag : HasDiagonalBlocks A) (hbd : IsBlockDiagonal A) :
    A.permanent = (blockPermanentMatrix A).permanent := by
  have hA_diag : ∀ i j : Fin (m * k), i ≠ j → A i j = 0 := by
    intro i j hij
    let pi := finProdFinEquiv.symm i
    let pj := finProdFinEquiv.symm j
    have hi : finProdFinEquiv pi = i := finProdFinEquiv.apply_symm_apply i
    have hj : finProdFinEquiv pj = j := finProdFinEquiv.apply_symm_apply j
    by_cases h1 : pi.1 = pj.1
    · have h2 : pi.2 ≠ pj.2 := fun h2 => hij (by
        rw [← hi, ← hj]; congr 1; exact Prod.ext h1 h2)
      have := hdiag pi.1 pi.2 pj.2 h2
      unfold blockMatrix at this
      rw [← hi, ← hj, show pi = (pi.1, pi.2) from (Prod.mk.eta).symm,
          show pj = (pj.1, pj.2) from (Prod.mk.eta).symm, ← h1]
      exact this
    · have := congr_fun (congr_fun (hbd pi.1 pj.1 h1) pi.2) pj.2
      unfold blockMatrix at this
      rw [← hi, ← hj, show pi = (pi.1, pi.2) from (Prod.mk.eta).symm,
          show pj = (pj.1, pj.2) from (Prod.mk.eta).symm]
      exact this
  have hG_diag : ∀ a b : Fin m, a ≠ b → blockPermanentMatrix A a b = 0 := by
    intro a b hab
    unfold blockPermanentMatrix
    rw [hbd a b hab]
    exact permanent_eq_zero_of_row_zero (i₀ := ⟨0, hk⟩) fun _ => rfl
  rw [permanent_eq_prod_diag hA_diag, permanent_eq_prod_diag hG_diag]
  rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun a _ => ?_
  unfold blockPermanentMatrix
  rw [permanent_eq_prod_diag (hdiag a)]
  rfl

/-- **THEOREM B (Strong Modulus Marcus Block-Permanent Inequality for ALL `m ≥ 1, k ≥ 3`):**
    Let `A ∈ ℙ_{mk}` be any complex Hermitian PSD matrix of arbitrary rank whose `k × k`
    diagonal blocks `A_{aa}` are diagonal. Then
      `per(A) ≥ per([|per(A_{ab})|]) ≥ |per(G)| = per(G) ≥ 0`. -/
theorem theoremB_strong_modulus_marcus
    (hLieb : LiebPermanentInequality)
    (hGauss : GaussianSubharmonicBound)
    (hAR : AnariRezaeiEntropyBound)
    {m k : ℕ} (_hm : 1 ≤ m) (hk : 3 ≤ k)
    {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ}
    (hA : A.PosSemidef) (hdiag : HasDiagonalBlocks A) :
    A.permanent.im = 0 ∧
    (blockPermanentMatrix A).permanent.im = 0 ∧
    0 ≤ (blockPermanentMatrix A).permanent.re ∧
    ‖(blockPermanentMatrix A).permanent‖ = (blockPermanentMatrix A).permanent.re ∧
    (blockPermanentMatrix A).permanent.re ≤ (modulusBlockPermMatrix A).permanent ∧
    (modulusBlockPermMatrix A).permanent ≤ A.permanent.re := by
  have hA_real := posSemidef_perm_real_nonneg hA
  have hmod := modulus_perm_ge_abs_perm hA
  refine ⟨hA_real.1, hmod.1, hmod.2.1, hmod.2.2.1, hmod.2.2.2, ?_⟩
  by_cases hpos : ∀ i : Fin (m * k), 0 < (A i i).re
  · obtain ⟨hA'_psd, hA'_blocks, hscale_pos, hA'_re, hC'_perm, -, -, -⟩ :=
      diag_normalize_block_diag hA hdiag hpos
    have hnorm := (theoremB_normalized_induction hLieb hGauss hAR hk hA'_psd hA'_blocks).1
    rw [hC'_perm, hA'_re] at hnorm
    exact le_of_mul_le_mul_left hnorm hscale_pos
  · push_neg at hpos
    rcases hpos with ⟨i₀, hi₀⟩
    have h0 : (A i₀ i₀).re = 0 := le_antisymm hi₀ (posSemidef_diag_re_nonneg hA i₀)
    obtain ⟨hAp, hCp, -⟩ := zero_diag_reduction hA h0
    rw [hAp, hCp, Complex.zero_re]

/-- **THEOREM B (Full Equality Clause):**
    Under the hypotheses of Theorem B with positive definite diagonal blocks `A_{aa} ≻ 0`,
    `per(A) = per(G)` holds if and only if `A` is block-diagonal (`A = ⨁_a A_{aa}`). -/
theorem theoremB_equality_iff
    (hLieb : LiebPermanentInequality)
    (hGauss : GaussianSubharmonicBound)
    (hAR : AnariRezaeiEntropyBound)
    {m k : ℕ} (_hm : 1 ≤ m) (hk : 3 ≤ k)
    {A : Matrix (Fin (m * k)) (Fin (m * k)) ℂ}
    (hA : A.PosSemidef) (hdiag : HasDiagonalBlocks A) (hpd : HasPosDefDiagBlocks A) :
    A.permanent.re = (blockPermanentMatrix A).permanent.re ↔ IsBlockDiagonal A := by
  constructor
  · intro heq
    have hpos : ∀ i : Fin (m * k), 0 < (A i i).re := posDef_diag_blocks_implies_diag_re_pos hpd
    obtain ⟨hA'_psd, hA'_blocks, hscale_pos, hA'_re, hC'_perm, hG'_re, hbd_iff, -⟩ :=
      diag_normalize_block_diag hA hdiag hpos
    rw [← hbd_iff]
    set d : Fin (m * k) → ℝ := fun i => (Real.sqrt (A i i).re)⁻¹
    set A' : Matrix (Fin (m * k)) (Fin (m * k)) ℂ :=
      Matrix.of fun i j => (d i : ℂ) * A i j * (d j : ℂ)
    have hA'_eq_G' : A'.permanent.re = (blockPermanentMatrix A').permanent.re := by
      rw [hA'_re, hG'_re, heq]
    have hmod' := modulus_perm_ge_abs_perm hA'_psd
    have hnorm := theoremB_normalized_induction hLieb hGauss hAR hk hA'_psd hA'_blocks
    have hC'_eq : (modulusBlockPermMatrix A').permanent = A'.permanent.re :=
      le_antisymm hnorm.1 (hA'_eq_G' ▸ hmod'.2.2.2)
    have hoff_perm0 : ∀ a b : Fin m, a ≠ b → modulusBlockPermMatrix A' a b = 0 := by
      intro a b hab
      by_contra hne
      have hlt := hnorm.2 ⟨a, b, hab, hne⟩
      linarith
    have hG'_one : blockPermanentMatrix A' = 1 := by
      ext a b
      simp only [Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp [blockPermanentMatrix, hA'_blocks a, Matrix.permanent_one]
      · rw [if_neg hab]
        exact norm_eq_zero.mp (hoff_perm0 a b hab)
    have hA'_perm_one : A'.permanent.re = 1 := by
      rw [hA'_eq_G', hG'_one, Matrix.permanent_one, Complex.one_re]
    -- If any off-diagonal entry of `A'` were nonzero, `2 × 2` Lieb gives `per(A') > 1`, contradiction!
    intro a b hab
    ext u v
    by_contra hne
    have hunit : ∀ i : Fin (m * k), A' i i = 1 := by
      intro i
      let p := finProdFinEquiv.symm i
      have h1 := congr_fun (congr_fun (hA'_blocks p.1) p.2) p.2
      simp only [blockMatrix, Matrix.one_apply_eq] at h1
      rwa [show (p.1, p.2) = p from Prod.mk.eta, Equiv.apply_symm_apply] at h1
    have hij : finProdFinEquiv (a, u) ≠ finProdFinEquiv (b, v) := fun h =>
      hab (congr_arg Prod.fst (finProdFinEquiv.injective h))
    have hgt1 := lieb_2x2_strict_of_offdiag_ne_zero hLieb hA'_psd hunit hij hne
    linarith
  · intro hbd
    rw [perm_eq_of_isBlockDiagonal_hasDiagonalBlocks (by omega) hdiag hbd]

/-! ### Section 5: Non-Strict Boundary Adaptation & Theorem C (`k = 2`, `G_{ab} ≥ 0`) -/

/-- Random permutation distribution `ℙ(σ = π) = (∏_i C_{i, π(i)}) / per(C)`. -/
noncomputable def permProb {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ) (σ : Equiv.Perm (Fin m)) : ℝ :=
  (∏ i : Fin m, C i (σ i)) / C.permanent

/-- Marginal probability `p_{ab} = ℙ(σ(a) = b)`. -/
noncomputable def permMarginal {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ) (a b : Fin m) : ℝ :=
  ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => σ a = b), permProb C σ

/-- Off-diagonal probability `m_a = 1 - p_{aa} = ℙ(σ(a) ≠ a)`. -/
noncomputable def permOffDiagProb {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ) (a : Fin m) : ℝ :=
  1 - permMarginal C a a

lemma perm_eq_sum_row_real {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ) :
    C.permanent = ∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m, C i (σ i) := by
  unfold Matrix.permanent
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin m)))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Equiv.prod_comp σ]
  refine Finset.prod_congr rfl fun i _ => by simp

lemma permProb_sum_one {m : ℕ} {C : Matrix (Fin m) (Fin m) ℝ} (hpos : 0 < C.permanent) :
    ∑ σ : Equiv.Perm (Fin m), permProb C σ = 1 := by
  unfold permProb
  rw [← Finset.sum_div, ← perm_eq_sum_row_real, div_self hpos.ne']

lemma permProb_nonneg {m : ℕ} {C : Matrix (Fin m) (Fin m) ℝ}
    (hnn : ∀ a b, 0 ≤ C a b) (hpos : 0 < C.permanent) (σ : Equiv.Perm (Fin m)) :
    0 ≤ permProb C σ :=
  div_nonneg (Finset.prod_nonneg fun i _ => hnn i (σ i)) (le_of_lt hpos)

lemma permMarginal_nonneg {m : ℕ} {C : Matrix (Fin m) (Fin m) ℝ}
    (hnn : ∀ a b, 0 ≤ C a b) (hpos : 0 < C.permanent) (a b : Fin m) :
    0 ≤ permMarginal C a b :=
  Finset.sum_nonneg fun σ _ => permProb_nonneg hnn hpos σ

lemma permMarginal_symm {m : ℕ} {C : Matrix (Fin m) (Fin m) ℝ}
    (hsymm : ∀ a b, C a b = C b a) (a b : Fin m) :
    permMarginal C a b = permMarginal C b a := by
  unfold permMarginal
  refine Finset.sum_bij (fun σ _ => σ.symm) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact σ.symm_apply_eq.mpr hσ.symm
  · intro σ₁ _ σ₂ _ h; exact Equiv.symm_bijective.injective h
  · intro τ hτ
    refine ⟨τ.symm, ?_, τ.symm_symm⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    exact τ.symm_apply_eq.mpr hτ.symm
  · intro σ _
    unfold permProb
    congr 1
    rw [← Equiv.prod_comp σ.symm]
    refine Finset.prod_congr rfl fun i _ => by
      simp only [Equiv.apply_symm_apply]
      exact hsymm _ _

lemma permMarginal_row_sum_one {m : ℕ} {C : Matrix (Fin m) (Fin m) ℝ}
    (hpos : 0 < C.permanent) (a : Fin m) :
    ∑ b : Fin m, permMarginal C a b = 1 := by
  unfold permMarginal
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  exact permProb_sum_one hpos

lemma permOffDiagProb_eq_sum {m : ℕ} {C : Matrix (Fin m) (Fin m) ℝ}
    (hpos : 0 < C.permanent) (a : Fin m) :
    permOffDiagProb C a = ∑ b ∈ Finset.univ.erase a, permMarginal C a b := by
  unfold permOffDiagProb
  have h := permMarginal_row_sum_one hpos a
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h
  linarith

lemma permMarginal_le_offDiag {m : ℕ} {C : Matrix (Fin m) (Fin m) ℝ}
    (hnn : ∀ a b, 0 ≤ C a b) (hpos : 0 < C.permanent) {a b : Fin m} (hab : a ≠ b) :
    permMarginal C a b ≤ permOffDiagProb C a := by
  rw [permOffDiagProb_eq_sum hpos a]
  exact Finset.single_le_sum (fun x _ => permMarginal_nonneg hnn hpos a x)
    (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)

lemma permMarginal_zero_of_entry_zero {m : ℕ} {C : Matrix (Fin m) (Fin m) ℝ}
    {a b : Fin m} (h0 : C a b = 0) : permMarginal C a b = 0 := by
  unfold permMarginal permProb
  refine Finset.sum_eq_zero fun σ hσ => ?_
  have hσa : σ a = b := (Finset.mem_filter.mp hσ).2
  have hp0 : ∏ i : Fin m, C i (σ i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ a) (by rw [hσa, h0])
  rw [hp0, zero_div]

lemma permOffDiagProb_mem_Ioo {m : ℕ} {C : Matrix (Fin m) (Fin m) ℝ}
    (hsymm : ∀ a b, C a b = C b a) (hnn : ∀ a b, 0 ≤ C a b) (hdiag : ∀ a, C a a = 1)
    (hpos_deg : ∀ a : Fin m, 0 < ∑ b ∈ Finset.univ.erase a, C a b) (a : Fin m) :
    0 < permOffDiagProb C a ∧ permOffDiagProb C a < 1 := by
  have hC_ge1 : 1 ≤ C.permanent := by
    rw [perm_eq_sum_row_real]
    have h1 : (1 : ℝ) = ∏ i : Fin m, C i ((1 : Equiv.Perm (Fin m)) i) := by simp [hdiag]
    rw [h1]
    exact Finset.single_le_sum (fun σ _ => Finset.prod_nonneg fun i _ => hnn i (σ i))
      (Finset.mem_univ (1 : Equiv.Perm (Fin m)))
  have hC_pos : 0 < C.permanent := by linarith
  -- `p_{aa} ≥ 1 / per(C) > 0`, so `m_a = 1 - p_{aa} < 1`
  have hpaa_pos : 0 < permMarginal C a a := by
    unfold permMarginal
    have h1 : permProb C 1 ≤ ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ a = a), permProb C σ :=
      Finset.single_le_sum (fun σ _ => permProb_nonneg hnn hC_pos σ) (by simp)
    have hprob1 : 0 < permProb C 1 := by
      unfold permProb; simp [hdiag, hC_pos]
    exact lt_of_lt_of_le hprob1 h1
  -- Some `b ≠ a` has `C a b > 0`; transposition `swap a b` gives `p_{ab} ≥ C_{ab}^2 / per(C) > 0`
  obtain ⟨b, hb_mem, hCab_pos⟩ := exists_pos_of_sum_pos (hpos_deg a)
  have hab : a ≠ b := (Finset.mem_erase.mp hb_mem).1.symm
  have hpab_pos : 0 < permMarginal C a b := by
    unfold permMarginal
    let τ : Equiv.Perm (Fin m) := Equiv.swap a b
    have hτ_mem : τ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ a = b) := by
      simp [τ]
    have hle := Finset.single_le_sum (fun σ _ => permProb_nonneg hnn hC_pos σ) hτ_mem
    have hprob : 0 < permProb C τ := by
      unfold permProb
      apply div_pos _ hC_pos
      refine Finset.prod_pos fun i _ => ?_
      by_cases hia : i = a
      · subst hia; simpa [τ] using hCab_pos
      · by_cases hib : i = b
        · rw [hib]; simpa [τ, hsymm b a] using hCab_pos
        · simp [τ, Equiv.swap_apply_of_ne_of_ne hia hib, hdiag i]
    exact lt_of_lt_of_le hprob hle
  have hma_pos : 0 < permOffDiagProb C a :=
    lt_of_lt_of_le hpab_pos (permMarginal_le_offDiag hnn hC_pos hab)
  exact ⟨hma_pos, by unfold permOffDiagProb; linarith⟩

/-- **Union Bound (Zhang Eq. 2.11 — Proved Directly in Lean 4):**
    For distinct `a ≠ b` in `Fin (m + 2)`, letting `δ = per(C[-{a, b}]) / per(C)`,
    `1 - (1 + C_{ab}^2) * δ ≤ m_a + m_b - 2 p_{ab}`. -/
lemma perm_union_bound {m : ℕ} {C : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    (hsymm : ∀ x y, C x y = C y x) (hnn : ∀ x y, 0 ≤ C x y) (hdiag : ∀ x, C x x = 1)
    (hpos : 0 < C.permanent) {a b : Fin (m + 2)} (hab : a ≠ b) :
    1 - (1 + C a b ^ 2) * ((deletePairReal C hab).permanent / C.permanent) ≤
      permOffDiagProb C a + permOffDiagProb C b - 2 * permMarginal C a b := by
  let S_inv : Finset (Equiv.Perm (Fin (m + 2))) :=
    Finset.univ.filter (fun σ => (σ a = a ∧ σ b = b) ∨ (σ a = b ∧ σ b = a))
  let S_a : Finset (Equiv.Perm (Fin (m + 2))) :=
    Finset.univ.filter (fun σ => σ a ≠ a ∧ σ a ≠ b)
  let S_b : Finset (Equiv.Perm (Fin (m + 2))) :=
    Finset.univ.filter (fun σ => σ b ≠ a ∧ σ b ≠ b)
  -- Every permutation lies in `S_inv ∪ S_a ∪ S_b`
  have hcover : (Finset.univ : Finset (Equiv.Perm (Fin (m + 2)))) ⊆ S_inv ∪ S_a ∪ S_b := by
    intro σ _
    simp only [Finset.mem_union, S_inv, S_a, S_b, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases ha1 : σ a = a
    · by_cases hb2 : σ b = b
      · left; left; left; exact ⟨ha1, hb2⟩
      · right; refine ⟨fun h => hab (σ.injective (ha1.trans h.symm)), hb2⟩
    · by_cases ha2 : σ a = b
      · by_cases hb1 : σ b = a
        · left; left; right; exact ⟨ha2, hb1⟩
        · right; refine ⟨hb1, fun h => hab (σ.injective (ha2.trans h.symm))⟩
      · left; right; exact ⟨ha1, ha2⟩
  have hsum_union_le : ∀ {s₁ s₂ : Finset (Equiv.Perm (Fin (m + 2)))},
      ∑ σ ∈ s₁ ∪ s₂, permProb C σ ≤ (∑ σ ∈ s₁, permProb C σ) + (∑ σ ∈ s₂, permProb C σ) := by
    intro s₁ s₂
    have h1 := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := permProb C)
    have h2 : 0 ≤ ∑ σ ∈ s₁ ∩ s₂, permProb C σ :=
      Finset.sum_nonneg fun σ _ => permProb_nonneg hnn hpos σ
    linarith
  have hsum_cover : (1 : ℝ) ≤
      (∑ σ ∈ S_inv, permProb C σ) + (∑ σ ∈ S_a, permProb C σ) + (∑ σ ∈ S_b, permProb C σ) := by
    rw [← permProb_sum_one hpos]
    calc ∑ σ : Equiv.Perm (Fin (m + 2)), permProb C σ
        ≤ ∑ σ ∈ S_inv ∪ S_a ∪ S_b, permProb C σ :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun σ _ _ => permProb_nonneg hnn hpos σ)
      _ ≤ (∑ σ ∈ S_inv ∪ S_a, permProb C σ) + (∑ σ ∈ S_b, permProb C σ) := hsum_union_le
      _ ≤ (∑ σ ∈ S_inv, permProb C σ) + (∑ σ ∈ S_a, permProb C σ) + (∑ σ ∈ S_b, permProb C σ) := by
          linarith [hsum_union_le (s₁ := S_inv) (s₂ := S_a)]
  -- `∑_{S_a} permProb C σ = m_a - p_{ab}` and `∑_{S_b} permProb C σ = m_b - p_{ab}`
  have hSa : ∑ σ ∈ S_a, permProb C σ = permOffDiagProb C a - permMarginal C a b := by
    have hdisj : Disjoint S_a (Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 2)) => σ a = a ∨ σ a = b)) := by
      rw [Finset.disjoint_left]; intro σ h1 h2
      simp only [S_a, Finset.mem_filter] at h1 h2; tauto
    have hunion : S_a ∪ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 2)) => σ a = a ∨ σ a = b) = Finset.univ := by
      ext σ; simp only [S_a, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; tauto
    have hsplit : Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 2)) => σ a = a ∨ σ a = b) =
        Finset.univ.filter (fun σ => σ a = a) ∪ Finset.univ.filter (fun σ => σ a = b) := by
      ext σ; simp
    have hdisj2 : Disjoint (Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 2)) => σ a = a))
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 2)) => σ a = b)) := by
      rw [Finset.disjoint_left]; intro σ h1 h2
      simp only [Finset.mem_filter] at h1 h2; exact hab (h1.2.symm.trans h2.2)
    have htot := permProb_sum_one hpos
    rw [← hunion, Finset.sum_union hdisj, hsplit, Finset.sum_union hdisj2] at htot
    unfold permOffDiagProb permMarginal
    linarith
  have hSb : ∑ σ ∈ S_b, permProb C σ = permOffDiagProb C b - permMarginal C a b := by
    have hdisj : Disjoint S_b (Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 2)) => σ b = b ∨ σ b = a)) := by
      rw [Finset.disjoint_left]; intro σ h1 h2
      simp only [S_b, Finset.mem_filter] at h1 h2; tauto
    have hunion : S_b ∪ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 2)) => σ b = b ∨ σ b = a) = Finset.univ := by
      ext σ; simp only [S_b, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; tauto
    have hsplit : Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 2)) => σ b = b ∨ σ b = a) =
        Finset.univ.filter (fun σ => σ b = b) ∪ Finset.univ.filter (fun σ => σ b = a) := by
      ext σ; simp
    have hdisj2 : Disjoint (Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 2)) => σ b = b))
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 2)) => σ b = a)) := by
      rw [Finset.disjoint_left]; intro σ h1 h2
      simp only [Finset.mem_filter] at h1 h2; exact hab (h2.2.symm.trans h1.2)
    have htot := permProb_sum_one hpos
    rw [← hunion, Finset.sum_union hdisj, hsplit, Finset.sum_union hdisj2] at htot
    rw [permMarginal_symm hsymm a b]
    unfold permOffDiagProb permMarginal
    linarith
  -- `∑_{S_inv} permProb C σ = (1 + C_{ab}^2) * per(C[-{a,b}]) / per(C)`
  have hSinv : ∑ σ ∈ S_inv, permProb C σ =
      (1 + C a b ^ 2) * ((deletePairReal C hab).permanent / C.permanent) := by
    let T : Finset (Fin (m + 2)) := (Finset.univ.erase a).erase b
    have hT : T.card = m := by simpa [T] using card_erase_erase_eq hab
    let eT : Fin m ≃ T := (T.equivFinOfCardEq hT).symm
    let F₁ := Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 2)) => σ a = a ∧ σ b = b)
    let F₂ := Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 2)) => σ a = b ∧ σ b = a)
    have hSinv_eq : S_inv = F₁ ∪ F₂ := by ext σ; simp [S_inv, F₁, F₂]
    have hdisj : Disjoint F₁ F₂ := by
      rw [Finset.disjoint_left]; intro σ h1 h2
      simp only [F₁, F₂, Finset.mem_filter] at h1 h2; exact hab (h1.2.1.symm.trans h2.2.1)
    rw [hSinv_eq, Finset.sum_union hdisj]
    have hbranch : ∀ (q₁ q₂ : Fin (m + 2)), (q₁ = a ∧ q₂ = b) ∨ (q₁ = b ∧ q₂ = a) →
        (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 2)) => σ a = q₁ ∧ σ b = q₂), permProb C σ) =
        C a q₁ * C b q₂ * ((deletePairReal C hab).permanent / C.permanent) := by
      intro q₁ q₂ hq
      have hq_ne : q₁ ≠ q₂ := by rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hab; exact hab.symm
      have hq_set : ∀ x : Fin (m + 2), x ∈ T ↔ x ≠ q₁ ∧ x ≠ q₂ := by
        intro x
        simp only [T, Finset.mem_erase, Finset.mem_univ, and_true]
        rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
      unfold permProb
      rw [← Finset.sum_div, ← mul_div_assoc]
      congr 1
      rw [deletePairReal, perm_eq_sum_row_real, Finset.mul_sum]
      -- Same clean bijection `Equiv.Perm (Fin m) ≃ {σ | σ a = q₁ ∧ σ b = q₂}`
      let mkP : Equiv.Perm (Fin m) → Equiv.Perm (Fin (m + 2)) := fun τ =>
        Equiv.ofBijective
          (fun x => if h1 : x = a then q₁ else if h2 : x = b then q₂
            else (eT (τ (eT.symm ⟨x, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ x⟩⟩⟩))).1)
          (Finite.injective_iff_bijective.mp (by
            intro x y hxy
            by_cases hx1 : x = a
            · by_cases hy1 : y = a
              · exact hx1.trans hy1.symm
              · by_cases hy2 : y = b
                · simp [hx1, hy2, hab.symm] at hxy; exact (hq_ne hxy).elim
                · simp only [hx1, hy1, hy2, ↓reduceDIte] at hxy
                  have hm := (eT (τ (eT.symm ⟨y, Finset.mem_erase.mpr ⟨hy2, Finset.mem_erase.mpr ⟨hy1, Finset.mem_univ y⟩⟩⟩))).2
                  rw [← hxy] at hm; exact ((hq_set q₁).mp hm).1 rfl |>.elim
            · by_cases hx2 : x = b
              · by_cases hy1 : y = a
                · simp [hx2, hy1, hab.symm] at hxy; exact (hq_ne hxy.symm).elim
                · by_cases hy2 : y = b
                  · exact hx2.trans hy2.symm
                  · simp only [hx2, hy1, hy2, hab.symm, ↓reduceDIte] at hxy
                    have hm := (eT (τ (eT.symm ⟨y, Finset.mem_erase.mpr ⟨hy2, Finset.mem_erase.mpr ⟨hy1, Finset.mem_univ y⟩⟩⟩))).2
                    rw [← hxy] at hm; exact ((hq_set q₂).mp hm).2 rfl |>.elim
              · by_cases hy1 : y = a
                · simp only [hx1, hx2, hy1, ↓reduceDIte] at hxy
                  have hm := (eT (τ (eT.symm ⟨x, Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr ⟨hx1, Finset.mem_univ x⟩⟩⟩))).2
                  rw [hxy] at hm; exact ((hq_set q₁).mp hm).1 rfl |>.elim
                · by_cases hy2 : y = b
                  · simp only [hx1, hx2, hy2, hab.symm, ↓reduceDIte] at hxy
                    have hm := (eT (τ (eT.symm ⟨x, Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr ⟨hx1, Finset.mem_univ x⟩⟩⟩))).2
                    rw [hxy] at hm; exact ((hq_set q₂).mp hm).2 rfl |>.elim
                  · simp only [hx1, hx2, hy1, hy2, ↓reduceDIte] at hxy
                    exact congr_arg Subtype.val (eT.symm.injective (τ.injective (eT.injective (Subtype.ext hxy))))))
      symm
      refine Finset.sum_bij (fun τ _ => mkP τ) ?_ ?_ ?_ ?_
      · intro τ _; simp only [Finset.mem_filter, Finset.mem_univ, mkP, Equiv.ofBijective_apply,
          ↓reduceDIte, hab.symm, and_self]
      · intro τ₁ _ τ₂ _ hEq
        ext r
        have hr := (eT r).2
        have hne2 : (eT r).1 ≠ b := (Finset.mem_erase.mp hr).1
        have hne1 : (eT r).1 ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        have h1 := congr_arg (fun g : Equiv.Perm (Fin (m + 2)) => g (eT r).1) hEq
        simp only [mkP, Equiv.ofBijective_apply, hne1, hne2, ↓reduceDIte] at h1
        have hsub : (⟨(eT r).1, Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1, Finset.mem_univ _⟩⟩⟩ : T) = eT r :=
          Subtype.ext rfl
        rw [hsub, Equiv.symm_apply_apply] at h1
        exact congr_arg Fin.val (eT.injective (Subtype.ext h1))
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        have hmaps : ∀ r : Fin m, σ (eT r).1 ∈ T := fun r => by
          rw [hq_set]
          have hr := (eT r).2
          have hne2 : (eT r).1 ≠ b := (Finset.mem_erase.mp hr).1
          have hne1 : (eT r).1 ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          exact ⟨fun h => hne1 (σ.injective (h.trans hσ.1.symm)),
                 fun h => hne2 (σ.injective (h.trans hσ.2.symm))⟩
        let f : Fin m → Fin m := fun r => eT.symm ⟨σ (eT r).1, hmaps r⟩
        have hfinj : Function.Injective f := fun r₁ r₂ h =>
          eT.injective (Subtype.ext (σ.injective (congr_arg Subtype.val (eT.symm.injective h))))
        let τ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
        refine ⟨τ, Finset.mem_univ _, ?_⟩
        ext x
        by_cases hx1 : x = a
        · subst hx1; simp [mkP, hσ.1]
        · by_cases hx2 : x = b
          · subst hx2; simp [mkP, hx1, hσ.2]
          · simp only [mkP, Equiv.ofBijective_apply, hx1, hx2, ↓reduceDIte, τ, f, Equiv.apply_symm_apply]
      · intro τ _
        have huniv : (Finset.univ : Finset (Fin (m + 2))) = insert a (insert b T) := by
          ext x
          simp only [T, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ]
          by_cases h1 : x = a <;> by_cases h2 : x = b <;> simp [h1, h2]
        have ha_not : a ∉ insert b T := by simp [T, hab]
        have hb_not : b ∉ T := by simp [T]
        conv_rhs => rw [huniv]
        rw [Finset.prod_insert ha_not, Finset.prod_insert hb_not, ← mul_assoc]
        have hm1 : mkP τ a = q₁ := by simp [mkP]
        have hm2 : mkP τ b = q₂ := by simp [mkP, hab.symm]
        rw [hm1, hm2]
        congr 1
        have hattach : (∏ x ∈ T, C x (mkP τ x)) = ∏ x : T, C x.1 (mkP τ x.1) := by
          rw [← Finset.prod_attach T (fun x => C x (mkP τ x))]; rfl
        rw [hattach, ← Equiv.prod_comp eT]
        refine Finset.prod_congr rfl fun r _ => ?_
        have hr := (eT r).2
        have hne2 : (eT r).1 ≠ b := (Finset.mem_erase.mp hr).1
        have hne1 : (eT r).1 ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp only [Matrix.submatrix_apply, mkP, Equiv.ofBijective_apply, hne1, hne2, ↓reduceDIte]
        have hsub : (⟨(eT r).1, Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1, Finset.mem_univ _⟩⟩⟩ : T) = eT r :=
          Subtype.ext rfl
        rw [hsub, Equiv.symm_apply_apply]
    rw [hbranch a b (Or.inl ⟨rfl, rfl⟩), hbranch b a (Or.inr ⟨rfl, rfl⟩),
        hdiag a, hdiag b, hsymm b a]
    ring
  linarith

/-- **Zhang Lemma 2.1 + Eqs. (2.9)–(2.10) (Gaussian–Fock Wick Marginal Bound):**
    For any PSD correlation matrix `C` with nonnegative entries (`C_{aa} = 1`, `C.PosSemidef`)
    and distinct `a ≠ b`, letting `δ = per(C[-{a,b}]) / per(C)`,
    `p_{ab}^2 ≤ C_{ab}^2 * m_a * δ` and `δ ≤ min (1 - m_a) (1 - m_b)`. -/
def ZhangWickMarginalBound : Prop :=
  ∀ {m : ℕ} (C : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ),
    (C.map (Complex.ofReal)).PosSemidef →
    (∀ x y, C x y = C y x) → (∀ x y, 0 ≤ C x y) → (∀ x, C x x = 1) →
    0 < C.permanent →
    ∀ {a b : Fin (m + 2)} (hab : a ≠ b),
      let δ := (deletePairReal C hab).permanent / C.permanent
      permMarginal C a b ^ 2 ≤ C a b ^ 2 * permOffDiagProb C a * δ ∧
      δ ≤ min (1 - permOffDiagProb C a) (1 - permOffDiagProb C b)

/-- **Zhang Lemma 1.5 + Lemma B.1 (`arXiv:2612.07595v1`):**
    This interface uses the **non-strict** bound
    `p_{ab} ≤ √m_a * min (1/2) (r_a / (r_a + 21/20))`, and assumes a **strict** entropy
    bound `log per(C) < ∑_a g(r_a)` via Lemma B.1! -/
def ZhangLemma15EntropyStrict : Prop :=
  ∀ {m : ℕ} (_hm : 1 ≤ m) (C : Matrix (Fin m) (Fin m) ℝ),
    (∀ x y, C x y = C y x) → (∀ x y, 0 ≤ C x y) → (∀ x, C x x = 1) →
    (∀ a, 0 < permOffDiagProb C a ∧ permOffDiagProb C a < 1) →
    ∀ (r : Fin m → ℝ), (∀ a, 0 < r a) →
      (∀ a, r a * uOfR (r a) = ∑ b ∈ Finset.univ.erase a, C a b * uOfR (r b)) →
      (∀ a, r a ≤ 2 → permOffDiagProb C a ≤ (r a) ^ 2 / (1 + (r a) ^ 2)) →
      (∀ a b, a ≠ b → permMarginal C a b ≤
        Real.sqrt (permOffDiagProb C a) * min (1 / 2) (r a / (r a + 21 / 20))) →
      Real.log C.permanent < ∑ a : Fin m, g_fn (r a)

/-! #### Zhang Lemma A.1 — Proved Completely Directly in Lean 4! -/

lemma hasDerivAt_uOfR {r : ℝ} (hr : 0 < r) :
    HasDerivAt uOfR (uOfR r * (2 * xOfR r + 1) / (r * (1 + r) * (xOfR r + 1) * (xOfR r + 2))) r := by
  unfold uOfR
  have h1r : (1 + r : ℝ) ≠ 0 := by linarith
  have hx := xOfR_pos hr
  have hq := (hasDerivAt_xOfR hr).div ((hasDerivAt_id r).const_add 1) h1r
  convert hq using 1
  dsimp [id]
  have hr_eq : r = xOfR r ^ 2 / (1 + xOfR r) := (rOfX_xOfR (le_of_lt hr)).symm
  set x := xOfR r
  clear_value x
  have h1x : (1 + x : ℝ) ≠ 0 := by linarith
  have h2x : (x + 2 : ℝ) ≠ 0 := by linarith
  rw [hr_eq]
  have h1rx : (1 + x ^ 2 / (1 + x) : ℝ) ≠ 0 := by positivity
  field_simp [hx.ne', h1x, h2x, h1rx]
  ring

/-- **Zhang Lemma A.1 (Part 1):** `r ↦ r / (u(r) √(1 + r^2))` is strictly increasing on `(0, 2]`. -/
lemma zhang_lemmaA1_mono :
    StrictMonoOn (fun r => r / (uOfR r * Real.sqrt (1 + r ^ 2))) (Ioc 0 2) := by
  let L : ℝ → ℝ := fun r => Real.log r - Real.log (uOfR r) - (1 / 2 : ℝ) * Real.log (1 + r ^ 2)
  have hL_mono : StrictMonoOn L (Ioc 0 2) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc 0 2)
    · intro r hr
      have hr0 : 0 < r := hr.1
      have hu0 : 0 < uOfR r := uOfR_pos hr0
      have h1r2 : 0 < 1 + r ^ 2 := by positivity
      have hd1 : HasDerivAt Real.log (1 / r) r := by simpa [one_div] using Real.hasDerivAt_log hr0.ne'
      have hd2 := (hasDerivAt_uOfR hr0).log hu0.ne'
      have hsq : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * r) r := by
        simpa using (hasDerivAt_pow 2 r).const_add 1
      have hd3 := (hsq.log h1r2.ne').const_mul (1 / 2 : ℝ)
      exact ((hd1.fun_sub hd2).fun_sub hd3).continuousAt.continuousWithinAt
    · intro r hr
      rw [interior_Ioc] at hr
      have hr0 : 0 < r := hr.1
      have hr2 : r ≤ 2 := le_of_lt hr.2
      have hu0 : 0 < uOfR r := uOfR_pos hr0
      have hx0 : 0 < xOfR r := xOfR_pos hr0
      have h1r2 : 0 < 1 + r ^ 2 := by positivity
      have hd1 : HasDerivAt Real.log (1 / r) r := by simpa [one_div] using Real.hasDerivAt_log hr0.ne'
      have hd2 : HasDerivAt (fun y => Real.log (uOfR y))
          ((2 * xOfR r + 1) / (r * (1 + r) * (xOfR r + 1) * (xOfR r + 2))) r := by
        convert (hasDerivAt_uOfR hr0).log hu0.ne' using 1
        field_simp [hu0.ne', hr0.ne', show (1 + r : ℝ) ≠ 0 by linarith,
          show (xOfR r + 1 : ℝ) ≠ 0 by linarith, show (xOfR r + 2 : ℝ) ≠ 0 by linarith]
      have hd3 : HasDerivAt (fun y => (1 / 2 : ℝ) * Real.log (1 + y ^ 2)) (r / (1 + r ^ 2)) r := by
        have hsq : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * r) r := by
          simpa using (hasDerivAt_pow 2 r).const_add 1
        convert (hsq.log h1r2.ne').const_mul (1 / 2 : ℝ) using 1
        field_simp [h1r2.ne']
      rw [((hd1.fun_sub hd2).fun_sub hd3).deriv]
      -- Bound `(2x + 1)/((x + 1)(x + 2)) < 4/7`
      have h47 : (2 * xOfR r + 1) / ((xOfR r + 1) * (xOfR r + 2)) < 4 / 7 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have : 0 < 4 * xOfR r ^ 2 - 2 * xOfR r + 1 := by nlinarith [sq_nonneg (2 * xOfR r - 1 / 2)]
        linarith
      have hstep : (2 * xOfR r + 1) / (r * (1 + r) * (xOfR r + 1) * (xOfR r + 2)) <
          4 / (7 * r * (1 + r)) := by
        have hL : (2 * xOfR r + 1) / (r * (1 + r) * (xOfR r + 1) * (xOfR r + 2)) =
            (1 / (r * (1 + r))) * ((2 * xOfR r + 1) / ((xOfR r + 1) * (xOfR r + 2))) := by
          field_simp [hr0.ne', show (1 + r : ℝ) ≠ 0 by linarith,
            show (xOfR r + 1 : ℝ) ≠ 0 by linarith, show (xOfR r + 2 : ℝ) ≠ 0 by linarith]
        have hR : 4 / (7 * r * (1 + r)) = (1 / (r * (1 + r))) * (4 / 7) := by
          field_simp [hr0.ne', show (1 + r : ℝ) ≠ 0 by linarith]
        rw [hL, hR]
        exact mul_lt_mul_of_pos_left h47 (by positivity)
      have hrat : 0 < 1 / r - 4 / (7 * r * (1 + r)) - r / (1 + r ^ 2) := by
        have halg : 1 / r - 4 / (7 * r * (1 + r)) - r / (1 + r ^ 2) =
            (3 + 7 * r - 4 * r ^ 2) / (7 * r * (1 + r) * (1 + r ^ 2)) := by
          field_simp [hr0.ne', show (1 + r : ℝ) ≠ 0 by linarith, h1r2.ne']; ring
        rw [halg]
        apply div_pos _ (by positivity)
        -- `3 + 7r - 4r^2 ≥ 1` on `[0, 2]` since `3 + 7r - 4r^2 - 1 = 2 + r*(7 - 4r)`? Wait: `= 1 + (2 - r)*(4r + 1)`!
        have : 3 + 7 * r - 4 * r ^ 2 = 1 + (2 - r) * (4 * r + 1) := by ring
        nlinarith
      linarith
  intro r₁ hr₁ r₂ hr₂ hlt
  have h1 : 0 < r₁ / (uOfR r₁ * Real.sqrt (1 + r₁ ^ 2)) :=
    div_pos hr₁.1 (mul_pos (uOfR_pos hr₁.1) (Real.sqrt_pos.mpr (by positivity)))
  have h2 : 0 < r₂ / (uOfR r₂ * Real.sqrt (1 + r₂ ^ 2)) :=
    div_pos hr₂.1 (mul_pos (uOfR_pos hr₂.1) (Real.sqrt_pos.mpr (by positivity)))
  rw [← Real.log_lt_log_iff h1 h2]
  have hlog_eq : ∀ r > (0 : ℝ), Real.log (r / (uOfR r * Real.sqrt (1 + r ^ 2))) = L r := by
    intro r hr0
    rw [Real.log_div hr0.ne' (mul_ne_zero (uOfR_pos hr0).ne' (Real.sqrt_pos.mpr (by positivity)).ne'),
        Real.log_mul (uOfR_pos hr0).ne' (Real.sqrt_pos.mpr (by positivity)).ne',
        Real.log_sqrt (by positivity)]
    dsimp [L]; ring
  rw [hlog_eq r₁ hr₁.1, hlog_eq r₂ hr₂.1]
  exact hL_mono hr₁ hr₂ hlt

/-- **Zhang Lemma A.1 (Part 2):** For `0 < r < 21/20`, `(21/20) u(r) < u(4r/3)` and
    `16 r^2 / (9 + 16 r^2) < (4/3) r / (r + 21/20)`. -/
lemma zhang_lemmaA1_bounds {r : ℝ} (hr0 : 0 < r) (hrlam : r < 21 / 20) :
    (21 / 20 : ℝ) * uOfR r < uOfR (4 * r / 3) ∧
    16 * r ^ 2 / (9 + 16 * r ^ 2) < (4 / 3 : ℝ) * (r / (r + 21 / 20)) := by
  constructor
  · -- Prove `log(u(4r/3)) - log(u(r)) > (2/5) log((4r + 4)/(4r + 3)) ≥ (2/5) log(41/36) > log(21/20)`
    let F : ℝ → ℝ := fun y => Real.log (uOfR y) - (2 / 5 : ℝ) * Real.log (y / (1 + y))
    have hF_mono : StrictMonoOn F (Icc r (4 * r / 3)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · intro y hy
        have hy0 : 0 < y := by linarith [hy.1]
        have hu0 : 0 < uOfR y := uOfR_pos hy0
        have hd1 := (hasDerivAt_uOfR hy0).log hu0.ne'
        have hq : HasDerivAt (fun s => s / (1 + s)) (1 / (1 + y) ^ 2) y := by
          convert (hasDerivAt_id y).div ((hasDerivAt_id y).const_add 1) (by dsimp; linarith) using 1
          dsimp [id]; ring
        have hd2 := (hq.log (by positivity)).const_mul (2 / 5 : ℝ)
        exact (hd1.fun_sub hd2).continuousAt.continuousWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        have hy0 : 0 < y := by linarith [hy.1]
        have hy75 : y ≤ 7 / 5 := by linarith [hy.2]
        have hu0 : 0 < uOfR y := uOfR_pos hy0
        have hx0 : 0 < xOfR y := xOfR_pos hy0
        have hx115 : xOfR y < 11 / 5 := by
          have h1 : xOfR (rOfX (11 / 5)) = 11 / 5 := xOfR_rOfX (by norm_num)
          rw [← h1]
          apply xOfR_strictMonoOn (le_of_lt hy0) (by unfold rOfX; norm_num)
          have : (7 / 5 : ℝ) < rOfX (11 / 5) := by unfold rOfX; norm_num
          linarith
        have hd1 : HasDerivAt (fun s => Real.log (uOfR s))
            ((2 * xOfR y + 1) / (y * (1 + y) * (xOfR y + 1) * (xOfR y + 2))) y := by
          convert (hasDerivAt_uOfR hy0).log hu0.ne' using 1
          field_simp [hu0.ne', hy0.ne', show (1 + y : ℝ) ≠ 0 by linarith,
            show (xOfR y + 1 : ℝ) ≠ 0 by linarith, show (xOfR y + 2 : ℝ) ≠ 0 by linarith]
        have hd2 : HasDerivAt (fun s => (2 / 5 : ℝ) * Real.log (s / (1 + s)))
            (2 / (5 * y * (1 + y))) y := by
          have hq : HasDerivAt (fun s => s / (1 + s)) (1 / (1 + y) ^ 2) y := by
            convert (hasDerivAt_id y).div ((hasDerivAt_id y).const_add 1) (by dsimp; linarith) using 1
            dsimp [id]; ring
          convert (hq.log (by positivity)).const_mul (2 / 5 : ℝ) using 1
          field_simp [hy0.ne', show (1 + y : ℝ) ≠ 0 by linarith]
        rw [(hd1.fun_sub hd2).deriv]
        have h25 : 2 / 5 < (2 * xOfR y + 1) / ((xOfR y + 1) * (xOfR y + 2)) := by
          rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
          have : 0 < 3 - 2 * (xOfR y - 1) ^ 2 := by nlinarith
          linarith
        have hL : (2 * xOfR y + 1) / (y * (1 + y) * (xOfR y + 1) * (xOfR y + 2)) =
            (1 / (y * (1 + y))) * ((2 * xOfR y + 1) / ((xOfR y + 1) * (xOfR y + 2))) := by
          field_simp [hy0.ne', show (1 + y : ℝ) ≠ 0 by linarith,
            show (xOfR y + 1 : ℝ) ≠ 0 by linarith, show (xOfR y + 2 : ℝ) ≠ 0 by linarith]
        have hR : 2 / (5 * y * (1 + y)) = (1 / (y * (1 + y))) * (2 / 5) := by
          field_simp [hy0.ne', show (1 + y : ℝ) ≠ 0 by linarith]
        rw [hL, hR, ← mul_sub]
        exact mul_pos (by positivity) (by linarith)
    have hlt := hF_mono (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
    dsimp only [F] at hlt
    have hratio : ((4 * r / 3) / (1 + 4 * r / 3)) / (r / (1 + r)) = (4 * r + 4) / (4 * r + 3) := by
      field_simp [hr0.ne', show (1 + r : ℝ) ≠ 0 by linarith, show (4 * r + 3 : ℝ) ≠ 0 by linarith]; ring
    have hlog_diff : Real.log ((4 * r / 3) / (1 + 4 * r / 3)) - Real.log (r / (1 + r)) =
        Real.log ((4 * r + 4) / (4 * r + 3)) := by
      rw [← Real.log_div (by positivity) (by positivity), hratio]
    have hfrac_ge : (41 / 36 : ℝ) < (4 * r + 4) / (4 * r + 3) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hlog_ge : Real.log (41 / 36 : ℝ) < Real.log ((4 * r + 4) / (4 * r + 3)) :=
      Real.log_lt_log (by norm_num) hfrac_ge
    have hpow_cmp : Real.log (21 / 20 : ℝ) < (2 / 5 : ℝ) * Real.log (41 / 36 : ℝ) := by
      have hpow : ((21 / 20 : ℝ) ^ 5) < ((41 / 36 : ℝ) ^ 2) := by norm_num
      have hlog := Real.log_lt_log (by positivity) hpow
      rw [Real.log_pow, Real.log_pow] at hlog
      push_cast at hlog
      linarith
    have hlog_u : Real.log ((21 / 20 : ℝ) * uOfR r) < Real.log (uOfR (4 * r / 3)) := by
      rw [Real.log_mul (by norm_num) (uOfR_pos hr0).ne']
      linarith
    exact (Real.log_lt_log_iff (mul_pos (by norm_num) (uOfR_pos hr0)) (uOfR_pos (by linarith))).mp hlog_u
  · rw [div_lt_iff₀ (by positivity)]
    have h1 : (4 / 3 : ℝ) * (r / (r + 21 / 20)) * (9 + 16 * r ^ 2) - 16 * r ^ 2 =
        4 * r * (4 * r ^ 2 - 12 * (21 / 20) * r + 9) / (3 * (r + 21 / 20)) := by
      field_simp [show (r + 21 / 20 : ℝ) ≠ 0 by linarith]; ring
    have hq : 0 < 4 * r ^ 2 - 12 * (21 / 20 : ℝ) * r + 9 := by
      have hrew : 4 * r ^ 2 - 12 * (21 / 20 : ℝ) * r + 9 =
          4 * (21 / 20 - r) ^ 2 + (42 / 10) * (21 / 20 - r) + 9 / 50 := by ring
      have hdiff : 0 < 21 / 20 - r := by linarith
      rw [hrew]; positivity
    have hpos : 0 < 4 * r * (4 * r ^ 2 - 12 * (21 / 20) * r + 9) / (3 * (r + 21 / 20)) := by
      apply div_pos (mul_pos (by linarith) hq) (by linarith)
    linarith

/-- **Non-Strict Propagation of Zhang Lemma 2.2:**
    From `ZhangWickMarginalBound` AND **non-strict** `δ ≤ 1 / (1 + C_{ab})^2`, we obtain
    Eq. (2.2) unchanged, non-strict Eq. (2.3), and non-strict Eq. (2.4). -/
lemma zhang_lemma22_nonstrict (hWick : ZhangWickMarginalBound)
    {m : ℕ} {C : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    (hC_psd : (C.map (Complex.ofReal)).PosSemidef)
    (hsymm : ∀ x y, C x y = C y x) (hnn : ∀ x y, 0 ≤ C x y) (hdiag : ∀ x, C x x = 1)
    (hpos : 0 < C.permanent)
    {a b : Fin (m + 2)} (hab : a ≠ b)
    (hdelta : (deletePairReal C hab).permanent / C.permanent ≤ 1 / (1 + C a b) ^ 2) :
    permMarginal C a b ^ 2 ≤
      C a b ^ 2 * min (permOffDiagProb C a * (1 - permOffDiagProb C b))
                      (permOffDiagProb C b * (1 - permOffDiagProb C a)) ∧
    permMarginal C a b ≤ C a b * Real.sqrt (permOffDiagProb C a) / (1 + C a b) ∧
    2 * C a b / (1 + C a b) ^ 2 ≤
      permOffDiagProb C a + permOffDiagProb C b - 2 * permMarginal C a b := by
  obtain ⟨hW1, hW2⟩ := hWick C hC_psd hsymm hnn hdiag hpos hab
  obtain ⟨hW1', _⟩ := hWick C hC_psd hsymm hnn hdiag hpos hab.symm
  have hsym_p := permMarginal_symm hsymm a b
  have hsym_c := hsymm a b
  -- Also `deletePairReal C hab` and `deletePairReal C hab.symm` have the same permanent!
  have hdel_eq : (deletePairReal C hab.symm).permanent = (deletePairReal C hab).permanent := by
    unfold deletePairReal
    have hT_eq : ((Finset.univ.erase b).erase a : Finset (Fin (m + 2))) = (Finset.univ.erase a).erase b :=
      Finset.erase_right_comm
    have hT1 : ((Finset.univ.erase b).erase a : Finset (Fin (m + 2))).card = m := by
      simpa using card_erase_erase_eq hab.symm
    have hT2 : ((Finset.univ.erase a).erase b : Finset (Fin (m + 2))).card = m := by
      simpa using card_erase_erase_eq hab
    let e1 : Fin m ≃ ((Finset.univ.erase b).erase a : Finset (Fin (m + 2))) :=
      (((Finset.univ.erase b).erase a).equivFinOfCardEq hT1).symm
    let e2 : Fin m ≃ ((Finset.univ.erase a).erase b : Finset (Fin (m + 2))) :=
      (((Finset.univ.erase a).erase b).equivFinOfCardEq hT2).symm
    let eEq : ((Finset.univ.erase b).erase a : Finset (Fin (m + 2))) ≃
        ((Finset.univ.erase a).erase b : Finset (Fin (m + 2))) := Equiv.setCongr (congr_arg _ hT_eq)
    let eFin : Fin m ≃ Fin m := (e2.trans eEq.symm).trans e1.symm
    rw [← perm_submatrix_equiv_real _ eFin]
    congr 1; ext i j
    have hval : ∀ k : Fin m, ((Finset.equivFinOfCardEq hT1).symm (eFin k)).1 =
        ((Finset.equivFinOfCardEq hT2).symm k).1 := fun k => by
      dsimp only [eFin, e1, e2, eEq, Equiv.trans_apply]
      rw [Equiv.apply_symm_apply]
      rfl
    simp only [Matrix.submatrix_apply]
    exact congrArg₂ C (hval i) (hval j)
  have hma_nn : 0 ≤ permOffDiagProb C a := by
    rw [permOffDiagProb_eq_sum hpos a]
    exact Finset.sum_nonneg fun x _ => permMarginal_nonneg hnn hpos a x
  have hmb_nn : 0 ≤ permOffDiagProb C b := by
    rw [permOffDiagProb_eq_sum hpos b]
    exact Finset.sum_nonneg fun x _ => permMarginal_nonneg hnn hpos b x
  have hc_nn : 0 ≤ C a b := hnn a b
  have h22_1 : permMarginal C a b ^ 2 ≤ C a b ^ 2 * (permOffDiagProb C a * (1 - permOffDiagProb C b)) := by
    calc permMarginal C a b ^ 2
        ≤ C a b ^ 2 * permOffDiagProb C a * ((deletePairReal C hab).permanent / C.permanent) := hW1
      _ ≤ C a b ^ 2 * permOffDiagProb C a * (1 - permOffDiagProb C b) :=
          mul_le_mul_of_nonneg_left (le_trans hW2 (min_le_right _ _)) (by positivity)
      _ = C a b ^ 2 * (permOffDiagProb C a * (1 - permOffDiagProb C b)) := by ring
  have h22_2 : permMarginal C a b ^ 2 ≤ C a b ^ 2 * (permOffDiagProb C b * (1 - permOffDiagProb C a)) := by
    rw [hsym_p, hsym_c]
    calc permMarginal C b a ^ 2
        ≤ C b a ^ 2 * permOffDiagProb C b * ((deletePairReal C hab.symm).permanent / C.permanent) := hW1'
      _ = C b a ^ 2 * permOffDiagProb C b * ((deletePairReal C hab).permanent / C.permanent) := by rw [hdel_eq]
      _ ≤ C b a ^ 2 * permOffDiagProb C b * (1 - permOffDiagProb C a) :=
          mul_le_mul_of_nonneg_left (le_trans hW2 (min_le_left _ _)) (by positivity)
      _ = C b a ^ 2 * (permOffDiagProb C b * (1 - permOffDiagProb C a)) := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_min_of_nonneg _ _ (sq_nonneg _)]
    exact le_min h22_1 h22_2
  · have hsq : permMarginal C a b ^ 2 ≤ (C a b * Real.sqrt (permOffDiagProb C a) / (1 + C a b)) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hma_nn]
      have h1 := le_trans hW1 (mul_le_mul_of_nonneg_left hdelta (by positivity))
      have hrew : C a b ^ 2 * permOffDiagProb C a * (1 / (1 + C a b) ^ 2) =
          C a b ^ 2 * permOffDiagProb C a / (1 + C a b) ^ 2 := by ring
      linarith
    have hnn_l : 0 ≤ permMarginal C a b := permMarginal_nonneg hnn hpos a b
    have hnn_r : 0 ≤ C a b * Real.sqrt (permOffDiagProb C a) / (1 + C a b) := by positivity
    nlinarith
  · have hub := perm_union_bound hsymm hnn hdiag hpos hab
    have h1 : (1 + C a b ^ 2) * ((deletePairReal C hab).permanent / C.permanent) ≤
        (1 + C a b ^ 2) / (1 + C a b) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hdelta (by positivity : 0 ≤ 1 + C a b ^ 2)
      simpa [mul_one_div] using this
    have halg : 1 - (1 + C a b ^ 2) / (1 + C a b) ^ 2 = 2 * C a b / (1 + C a b) ^ 2 := by
      field_simp [show (1 + C a b : ℝ) ≠ 0 by linarith]; ring
    linarith

/-- **Zhang Lemma 1.3 Step 2:** For all `a` with `r_a ≤ 2`, `m_a ≤ r_a^2 / (1 + r_a^2)`. -/
lemma zhang_lemma13_step2 {m : ℕ} (_hm : 1 ≤ m) {C : Matrix (Fin m) (Fin m) ℝ}
    (hnn : ∀ a b, 0 ≤ C a b) (hpos : 0 < C.permanent)
    (hma_mem : ∀ a, 0 < permOffDiagProb C a ∧ permOffDiagProb C a < 1)
    {r : Fin m → ℝ} (hr_pos : ∀ a, 0 < r a)
    (hbal : ∀ a, r a * uOfR (r a) = ∑ b ∈ Finset.univ.erase a, C a b * uOfR (r b))
    (h22 : ∀ a b, a ≠ b → permMarginal C a b ^ 2 ≤
      C a b ^ 2 * min (permOffDiagProb C a * (1 - permOffDiagProb C b))
                      (permOffDiagProb C b * (1 - permOffDiagProb C a))) :
    ∀ a : Fin m, r a ≤ 2 → permOffDiagProb C a ≤ (r a) ^ 2 / (1 + (r a) ^ 2) := by
  by_contra hfail
  push_neg at hfail
  rcases hfail with ⟨a₀, ha₀_le2, ha₀_gt⟩
  let S : Finset (Fin m) := Finset.univ.filter (fun a => r a ≤ 2)
  have hS_ne : S.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀_le2⟩⟩
  let score : Fin m → ℝ := fun a => Real.sqrt (permOffDiagProb C a * (1 + (r a) ^ 2)) / r a
  obtain ⟨i, hi_mem, hi_max⟩ := Finset.exists_max_image S score hS_ne
  have hi_le2 : r i ≤ 2 := (Finset.mem_filter.mp hi_mem).2
  have hi_gt : (r i) ^ 2 / (1 + (r i) ^ 2) < permOffDiagProb C i := by
    have hsc_a0 : 1 < score a₀ := by
      dsimp [score]
      rw [lt_div_iff₀ (hr_pos a₀), one_mul]
      rw [Real.lt_sqrt (le_of_lt (hr_pos a₀))]
      rw [div_lt_iff₀ (by positivity)] at ha₀_gt
      linarith
    have hsc_i : 1 < score i := lt_of_lt_of_le hsc_a0 (hi_max a₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀_le2⟩))
    dsimp [score] at hsc_i
    rw [lt_div_iff₀ (hr_pos i), one_mul, Real.lt_sqrt (le_of_lt (hr_pos i))] at hsc_i
    rw [div_lt_iff₀ (by positivity)]
    linarith
  -- Show `p_{ij} ≤ C_{ij} √(m_i (1 - m_i)) * u_j / u_i` for every `j ≠ i`
  have hp_ub : ∀ j ∈ Finset.univ.erase i,
      permMarginal C i j ≤ C i j * Real.sqrt (permOffDiagProb C i * (1 - permOffDiagProb C i)) *
        (uOfR (r j) / uOfR (r i)) := by
    intro j hj_mem
    have hij : i ≠ j := (Finset.mem_erase.mp hj_mem).1.symm
    have h22_ij := h22 i j hij
    have hmi0 : 0 < permOffDiagProb C i := (hma_mem i).1
    have hmi1 : 0 < 1 - permOffDiagProb C i := by linarith [(hma_mem i).2]
    have hmj0 : 0 < permOffDiagProb C j := (hma_mem j).1
    have hmj1 : 0 < 1 - permOffDiagProb C j := by linarith [(hma_mem j).2]
    by_cases hle : r j ≤ r i
    · have hj_le2 : r j ≤ 2 := le_trans hle hi_le2
      have hsc_le : score j ≤ score i := hi_max j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_le2⟩)
      have hmono := zhang_lemmaA1_mono.monotoneOn
        (show r j ∈ Ioc 0 2 from ⟨hr_pos j, hj_le2⟩) (show r i ∈ Ioc 0 2 from ⟨hr_pos i, hi_le2⟩) hle
      -- Combine `√(m_j / m_i) ≤ (r_j √(1 + r_i^2)) / (r_i √(1 + r_j^2)) ≤ u_j / u_i`
      have hratio : Real.sqrt (permOffDiagProb C j) / Real.sqrt (permOffDiagProb C i) ≤
          uOfR (r j) / uOfR (r i) := by
        have h1 : Real.sqrt (permOffDiagProb C j) / Real.sqrt (permOffDiagProb C i) ≤
            (r j * Real.sqrt (1 + (r i) ^ 2)) / (r i * Real.sqrt (1 + (r j) ^ 2)) := by
          dsimp [score] at hsc_le
          rw [Real.sqrt_mul (le_of_lt hmj0), Real.sqrt_mul (le_of_lt hmi0)] at hsc_le
          have hs1 : 0 < Real.sqrt (1 + (r j) ^ 2) := Real.sqrt_pos.mpr (by positivity)
          have hs2 : 0 < Real.sqrt (1 + (r i) ^ 2) := Real.sqrt_pos.mpr (by positivity)
          have hsmi : 0 < Real.sqrt (permOffDiagProb C i) := Real.sqrt_pos.mpr hmi0
          rw [div_le_div_iff₀ (hr_pos j) (hr_pos i)] at hsc_le
          rw [div_le_div_iff₀ hsmi (mul_pos (hr_pos i) hs1)]
          nlinarith
        have h2 : (r j * Real.sqrt (1 + (r i) ^ 2)) / (r i * Real.sqrt (1 + (r j) ^ 2)) ≤
            uOfR (r j) / uOfR (r i) := by
          have hs1 : 0 < Real.sqrt (1 + (r j) ^ 2) := Real.sqrt_pos.mpr (by positivity)
          have hs2 : 0 < Real.sqrt (1 + (r i) ^ 2) := Real.sqrt_pos.mpr (by positivity)
          have hu1 : 0 < uOfR (r j) := uOfR_pos (hr_pos j)
          have hu2 : 0 < uOfR (r i) := uOfR_pos (hr_pos i)
          rw [div_le_div_iff₀ (mul_pos hu1 hs1) (mul_pos hu2 hs2)] at hmono
          rw [div_le_div_iff₀ (mul_pos (hr_pos i) hs1) hu2]
          nlinarith
        exact le_trans h1 h2
      have hp_le1 : permMarginal C i j ≤ C i j * Real.sqrt (permOffDiagProb C j * (1 - permOffDiagProb C i)) := by
        have hsq : permMarginal C i j ^ 2 ≤ (C i j * Real.sqrt (permOffDiagProb C j * (1 - permOffDiagProb C i))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt hmj0) (le_of_lt hmi1))]
          exact le_trans h22_ij (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _))
        have hnn_l := permMarginal_nonneg hnn hpos i j
        have hnn_r : 0 ≤ C i j * Real.sqrt (permOffDiagProb C j * (1 - permOffDiagProb C i)) := by
          exact mul_nonneg (hnn i j) (Real.sqrt_nonneg _)
        nlinarith
      have hsqrt_le : Real.sqrt (permOffDiagProb C j * (1 - permOffDiagProb C i)) ≤
          Real.sqrt (permOffDiagProb C i * (1 - permOffDiagProb C i)) * (uOfR (r j) / uOfR (r i)) := by
        rw [Real.sqrt_mul (le_of_lt hmj0), Real.sqrt_mul (le_of_lt hmi0)]
        have hsmi : 0 < Real.sqrt (permOffDiagProb C i) := Real.sqrt_pos.mpr hmi0
        rw [div_le_iff₀ hsmi] at hratio
        have h1 : Real.sqrt (permOffDiagProb C j) * Real.sqrt (1 - permOffDiagProb C i) ≤
            (uOfR (r j) / uOfR (r i) * Real.sqrt (permOffDiagProb C i)) * Real.sqrt (1 - permOffDiagProb C i) :=
          mul_le_mul_of_nonneg_right hratio (Real.sqrt_nonneg _)
        linarith
      calc permMarginal C i j
          ≤ C i j * Real.sqrt (permOffDiagProb C j * (1 - permOffDiagProb C i)) := hp_le1
        _ ≤ C i j * (Real.sqrt (permOffDiagProb C i * (1 - permOffDiagProb C i)) * (uOfR (r j) / uOfR (r i))) :=
            mul_le_mul_of_nonneg_left hsqrt_le (hnn i j)
        _ = _ := by ring
    · push_neg at hle
      have hu_ge : 1 ≤ uOfR (r j) / uOfR (r i) := by
        rw [one_le_div (uOfR_pos (hr_pos i))]
        exact le_of_lt (uOfR_strictMonoOn (le_of_lt (hr_pos i)) (le_of_lt (hr_pos j)) hle)
      have hmin_le : min (permOffDiagProb C i * (1 - permOffDiagProb C j))
          (permOffDiagProb C j * (1 - permOffDiagProb C i)) ≤
          permOffDiagProb C i * (1 - permOffDiagProb C i) := by
        by_cases hmj : permOffDiagProb C i ≤ permOffDiagProb C j
        · exact le_trans (min_le_left _ _) (by nlinarith)
        · exact le_trans (min_le_right _ _) (by nlinarith)
      have hp_le1 : permMarginal C i j ≤ C i j * Real.sqrt (permOffDiagProb C i * (1 - permOffDiagProb C i)) := by
        have hsq : permMarginal C i j ^ 2 ≤ (C i j * Real.sqrt (permOffDiagProb C i * (1 - permOffDiagProb C i))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt hmi0) (le_of_lt hmi1))]
          exact le_trans h22_ij (mul_le_mul_of_nonneg_left hmin_le (sq_nonneg _))
        have hnn_l := permMarginal_nonneg hnn hpos i j
        have hnn_r : 0 ≤ C i j * Real.sqrt (permOffDiagProb C i * (1 - permOffDiagProb C i)) :=
          mul_nonneg (hnn i j) (Real.sqrt_nonneg _)
        nlinarith
      have hnn_f : 0 ≤ C i j * Real.sqrt (permOffDiagProb C i * (1 - permOffDiagProb C i)) :=
        mul_nonneg (hnn i j) (Real.sqrt_nonneg _)
      calc permMarginal C i j
          ≤ C i j * Real.sqrt (permOffDiagProb C i * (1 - permOffDiagProb C i)) * 1 := by linarith
        _ ≤ C i j * Real.sqrt (permOffDiagProb C i * (1 - permOffDiagProb C i)) * (uOfR (r j) / uOfR (r i)) :=
            mul_le_mul_of_nonneg_left hu_ge hnn_f
  -- Sum over `j ≠ i`
  have hsum : permOffDiagProb C i ≤ r i * Real.sqrt (permOffDiagProb C i * (1 - permOffDiagProb C i)) := by
    conv_lhs => rw [permOffDiagProb_eq_sum hpos i]
    calc ∑ j ∈ Finset.univ.erase i, permMarginal C i j
        ≤ ∑ j ∈ Finset.univ.erase i,
            C i j * Real.sqrt (permOffDiagProb C i * (1 - permOffDiagProb C i)) *
              (uOfR (r j) / uOfR (r i)) := Finset.sum_le_sum hp_ub
      _ = (Real.sqrt (permOffDiagProb C i * (1 - permOffDiagProb C i)) / uOfR (r i)) *
            ∑ j ∈ Finset.univ.erase i, C i j * uOfR (r j) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = (Real.sqrt (permOffDiagProb C i * (1 - permOffDiagProb C i)) / uOfR (r i)) *
            (r i * uOfR (r i)) := by rw [← hbal i]
      _ = r i * Real.sqrt (permOffDiagProb C i * (1 - permOffDiagProb C i)) := by
          field_simp [(uOfR_pos (hr_pos i)).ne']
  have hmi0 : 0 < permOffDiagProb C i := (hma_mem i).1
  have hmi1 : 0 < 1 - permOffDiagProb C i := by linarith [(hma_mem i).2]
  have hsq : permOffDiagProb C i ^ 2 ≤ (r i) ^ 2 * (permOffDiagProb C i * (1 - permOffDiagProb C i)) := by
    have h1 : permOffDiagProb C i ^ 2 ≤ (r i * Real.sqrt (permOffDiagProb C i * (1 - permOffDiagProb C i))) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hmi0) hsum 2
    rwa [mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt hmi0) (le_of_lt hmi1))] at h1
  have hle_final : permOffDiagProb C i ≤ (r i) ^ 2 / (1 + (r i) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  linarith

/-- Pure algebraic core of the non-strict Step 3 adaptation (`11/16 > 2/3` at `w = 1/2`). -/
private lemma critic_step3_alg_core {w s c mj : ℝ} (hw0 : 0 < w) (hw12 : w ≤ 1 / 2)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hwc : w ≤ c / (1 + c))
    (hdiff_nn : 0 ≤ s - w) (hdiff_lt : s - w < w / 2)
    (h24 : 2 * c / (1 + c) ^ 2 ≤ s ^ 2 + mj - 2 * (w * s)) :
    (4 / 3 : ℝ) * w < mj := by
  set t := c / (1 + c)
  have ht_half : t ≤ 1 / 2 := by
    dsimp [t]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have ht_eq : c / (1 + c) ^ 2 = t * (1 - t) := by
    dsimp [t]; field_simp [show (1 + c : ℝ) ≠ 0 by linarith]; ring
  have htc : w * (1 - w) ≤ c / (1 + c) ^ 2 := by
    rw [ht_eq]
    have h1 : t * (1 - t) - w * (1 - w) = (t - w) * (1 - t - w) := by ring
    have h2 : 0 ≤ t - w := by linarith
    have h3 : 0 ≤ 1 - t - w := by linarith
    have h4 : 0 ≤ (t - w) * (1 - t - w) := mul_nonneg h2 h3
    linarith
  have hid : 2 * (w * (1 - w)) + 2 * (w * s) - s ^ 2 = 2 * w - w ^ 2 - (s - w) ^ 2 := by ring
  have hsq_lt : (s - w) ^ 2 < (w / 2) ^ 2 := pow_lt_pow_left₀ hdiff_lt hdiff_nn (by norm_num)
  have h54 : (4 / 3 : ℝ) * w < 2 * w - (5 / 4 : ℝ) * w ^ 2 := by
    have hfac : 2 * w - (5 / 4 : ℝ) * w ^ 2 - (4 / 3 : ℝ) * w = w * (2 / 3 - (5 / 4 : ℝ) * w) := by ring
    have hpos : 0 < w * (2 / 3 - (5 / 4 : ℝ) * w) := mul_pos hw0 (by linarith)
    linarith
  have h2tc : 2 * (w * (1 - w)) ≤ 2 * c / (1 + c) ^ 2 := by
    have hrew : 2 * c / (1 + c) ^ 2 = 2 * (c / (1 + c) ^ 2) := by ring
    linarith
  have hsq_exp : (w / 2) ^ 2 = w ^ 2 / 4 := by ring
  linarith

private lemma critic_step3_upper_mj {ri rj cij ui uj mj w : ℝ}
    (hri0 : 0 < ri) (hrj0 : 0 < rj) (hri_lam : ri < 21 / 20)
    (hc_gt : ri / (21 / 20) < cij) (hgt : ri / (ri + 21 / 20) < w)
    (hbal_term : cij * uj ≤ ri * ui) (hui_eq : ui = uOfR ri) (huj_eq : uj = uOfR rj)
    (hmj_le : rj ≤ 2 → mj ≤ rj ^ 2 / (1 + rj ^ 2)) :
    mj < (4 / 3 : ℝ) * w := by
  have hlam : (0 : ℝ) < 21 / 20 := by norm_num
  have hc_pos : 0 < cij := lt_trans (div_pos hri0 hlam) hc_gt
  have h1 : uj ≤ ri / cij * ui := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]; linarith
  have h2 : ri / cij < 21 / 20 := by
    rw [div_lt_iff₀ hc_pos]
    rw [div_lt_iff₀ hlam] at hc_gt
    linarith
  have hui_pos : 0 < ui := hui_eq ▸ uOfR_pos hri0
  have h3 : ri / cij * ui < (21 / 20 : ℝ) * ui := mul_lt_mul_of_pos_right h2 hui_pos
  have hu_j_lt : uOfR rj < uOfR (4 * ri / 3) := by
    rw [← huj_eq]; exact lt_trans (lt_of_le_of_lt h1 h3) (hui_eq ▸ (zhang_lemmaA1_bounds hri0 hri_lam).1)
  have hrj_lt : rj < 4 * ri / 3 := by
    by_contra hge; push_neg at hge
    have := uOfR_strictMonoOn.monotoneOn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (le_of_lt hrj0)) hge
    linarith
  have hle := hmj_le (by linarith)
  have hsq_lt : rj ^ 2 / (1 + rj ^ 2) < (4 * ri / 3) ^ 2 / (1 + (4 * ri / 3) ^ 2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hsq : rj ^ 2 < (4 * ri / 3) ^ 2 := pow_lt_pow_left₀ hrj_lt (le_of_lt hrj0) (by norm_num)
    linarith
  have hrew : (4 * ri / 3) ^ 2 / (1 + (4 * ri / 3) ^ 2) = 16 * ri ^ 2 / (9 + 16 * ri ^ 2) := by
    field_simp [show (1 + (4 * ri / 3) ^ 2 : ℝ) ≠ 0 by positivity,
      show (9 + 16 * ri ^ 2 : ℝ) ≠ 0 by positivity]; ring
  have hbd := (zhang_lemmaA1_bounds hri0 hri_lam).2
  linarith

/-- **Verified Non-Strict Equality-Clause Adaptation for Zhang Lemma 1.3 Step 3:**
    Even when `δ ≤ 1 / (1 + C_{ab})^2` is **non-strict** (which occurs on tight boundary cases
    like `A_{ab} = c * I_2` in an equality case `per(A) = per(G)`), propagating non-strict
    Eqs. (2.3)–(2.4) through Zhang Lemma 1.3 Step 3 STILL proves non-strict Eq. (1.14):
      `p_{ij} ≤ √m_i * min (1/2) (r_i / (r_i + 21/20))`,
    because `2 w - (5/4) w^2 ≥ (11/8) w > (4/3) w` holds STRICTLY even at `w = 1/2`
    (`11/16 > 2/3`)! -/
theorem critic_lemma13_step3_nonstrict {m : ℕ} {C : Matrix (Fin m) (Fin m) ℝ}
    (hnn : ∀ a b, 0 ≤ C a b) (hle1 : ∀ a b, C a b ≤ 1) (hpos : 0 < C.permanent)
    (hma_mem : ∀ a, 0 < permOffDiagProb C a ∧ permOffDiagProb C a < 1)
    {r : Fin m → ℝ} (hr_pos : ∀ a, 0 < r a)
    (hbal : ∀ a, r a * uOfR (r a) = ∑ b ∈ Finset.univ.erase a, C a b * uOfR (r b))
    (hstep2 : ∀ a, r a ≤ 2 → permOffDiagProb C a ≤ (r a) ^ 2 / (1 + (r a) ^ 2))
    (h23 : ∀ a b, a ≠ b → permMarginal C a b ≤ C a b * Real.sqrt (permOffDiagProb C a) / (1 + C a b))
    (h24 : ∀ a b, a ≠ b → 2 * C a b / (1 + C a b) ^ 2 ≤
      permOffDiagProb C a + permOffDiagProb C b - 2 * permMarginal C a b) :
    ∀ i j : Fin m, i ≠ j →
      permMarginal C i j ≤
        Real.sqrt (permOffDiagProb C i) * min (1 / 2) (r i / (r i + 21 / 20)) := by
  intro i j hij
  have hmi0 : 0 < permOffDiagProb C i := (hma_mem i).1
  have hsmi : 0 < Real.sqrt (permOffDiagProb C i) := Real.sqrt_pos.mpr hmi0
  set w : ℝ := permMarginal C i j / Real.sqrt (permOffDiagProb C i)
  have hw_eq : permMarginal C i j = w * Real.sqrt (permOffDiagProb C i) :=
    (div_mul_cancel₀ _ hsmi.ne').symm
  have hw_nn : 0 ≤ w := div_nonneg (permMarginal_nonneg hnn hpos i j) (le_of_lt hsmi)
  -- Non-strict Eq. (2.15): `w ≤ c / (1 + c) ≤ 1/2`
  have hw_le_c : w ≤ C i j / (1 + C i j) := by
    dsimp [w]
    rw [div_le_iff₀ hsmi]
    have := h23 i j hij
    linarith [show C i j * Real.sqrt (permOffDiagProb C i) / (1 + C i j) =
      C i j / (1 + C i j) * Real.sqrt (permOffDiagProb C i) by ring]
  have hc_le_half : C i j / (1 + C i j) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith [hnn i j]) (by norm_num)]
    linarith [hle1 i j]
  have hw_le_half : w ≤ 1 / 2 := le_trans hw_le_c hc_le_half
  -- Prove non-strict `w ≤ r_i / (r_i + 21/20)` by contradiction (`w > r_i / (r_i + 21/20)`)
  have hw_le_rlam : w ≤ r i / (r i + 21 / 20) := by
    by_contra hgt; push_neg at hgt
    have hri_pos : 0 < r i := hr_pos i
    have hlam : (0 : ℝ) < 21 / 20 := by norm_num
    -- Strict `r_i / (r_i + λ) < w ≤ c / (1 + c) ≤ 1/2` forces STRICT `r_i < λ` and STRICT `c > r_i / λ`
    have hri_lt_lam : r i < 21 / 20 := by
      have h1 : r i / (r i + 21 / 20) < 1 / 2 := lt_of_lt_of_le hgt hw_le_half
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)] at h1
      linarith
    have hc_gt : r i / (21 / 20) < C i j := by
      have h1 : r i / (r i + 21 / 20) < C i j / (1 + C i j) := lt_of_lt_of_le hgt hw_le_c
      rw [div_lt_div_iff₀ (by linarith) (by linarith [hnn i j])] at h1
      rw [div_lt_iff₀ hlam]
      nlinarith
    have hw_pos : 0 < w := lt_trans (div_pos hri_pos (by linarith)) hgt
    -- Step 2 gives `m_i ≤ r_i^2 / (1 + r_i^2)`, hence STRICT `w / √m_i > 2/3` and STRICT `√m_i - w < w/2`
    have hmi_le := hstep2 i (by linarith)
    have hcs_lam : (20 / 29 : ℝ) ≤ Real.sqrt (1 + (r i) ^ 2) / (r i + 21 / 20) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      have hsq : (20 * (r i + 21 / 20)) ^ 2 ≤ (29 * Real.sqrt (1 + (r i) ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        have : (29 : ℝ) ^ 2 * (1 + (r i) ^ 2) - (20 * (r i + 21 / 20)) ^ 2 =
            (21 * r i - 20) ^ 2 := by ring
        nlinarith [sq_nonneg (21 * r i - 20)]
      nlinarith [Real.sqrt_nonneg (1 + (r i) ^ 2)]
    have hw_div_s : 2 / 3 < w / Real.sqrt (permOffDiagProb C i) := by
      have h1 : r i / Real.sqrt (1 + (r i) ^ 2) ≥ Real.sqrt (permOffDiagProb C i) := by
        rw [ge_iff_le, Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        rw [div_pow, Real.sq_sqrt (by positivity)]
        exact hmi_le
      have h2 : Real.sqrt (1 + (r i) ^ 2) / (r i + 21 / 20) < w / Real.sqrt (permOffDiagProb C i) := by
        rw [div_lt_div_iff₀ (by linarith) hsmi]
        have hmul := mul_lt_mul_of_pos_right hgt (Real.sqrt_pos.mpr (by positivity : 0 < 1 + (r i) ^ 2))
        have h3 : Real.sqrt (permOffDiagProb C i) * Real.sqrt (1 + (r i) ^ 2) ≤ r i := by
          have := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (1 + (r i) ^ 2))
          rwa [div_mul_cancel₀ _ (Real.sqrt_pos.mpr (by positivity : 0 < 1 + (r i) ^ 2)).ne'] at this
        have h4 : r i / (r i + 21 / 20) * (r i + 21 / 20) = r i := div_mul_cancel₀ _ (by linarith)
        have h5 : r i < w * (r i + 21 / 20) := by
          rw [div_lt_iff₀ (by linarith)] at hgt; exact hgt
        nlinarith
      linarith
    have hdiff_lt : Real.sqrt (permOffDiagProb C i) - w < w / 2 := by
      rw [lt_div_iff₀ hsmi] at hw_div_s
      linarith
    have hdiff_nn : 0 ≤ Real.sqrt (permOffDiagProb C i) - w := by
      have hp_le := permMarginal_le_offDiag hnn hpos hij
      rw [hw_eq] at hp_le
      have hsq : permOffDiagProb C i = Real.sqrt (permOffDiagProb C i) * Real.sqrt (permOffDiagProb C i) :=
        (Real.mul_self_sqrt (le_of_lt hmi0)).symm
      have hp_le' : w * Real.sqrt (permOffDiagProb C i) ≤
          Real.sqrt (permOffDiagProb C i) * Real.sqrt (permOffDiagProb C i) := hsq ▸ hp_le
      nlinarith
    -- From non-strict Eq. (2.4) + `t ↦ t(1 - t)` increasing on `[0, 1/2]`:
    -- `m_j ≥ 2w - w^2 - (√m_i - w)^2 > 2w - (5/4) w^2 ≥ (11/8) w > (4/3) w` (STRICT even at `w = 1/2`!)
    have hmj_gt : (4 / 3 : ℝ) * w < permOffDiagProb C j := by
      have hmi_sq : permOffDiagProb C i = Real.sqrt (permOffDiagProb C i) ^ 2 :=
        (Real.sq_sqrt (le_of_lt hmi0)).symm
      have h24_ij : 2 * C i j / (1 + C i j) ^ 2 ≤
          Real.sqrt (permOffDiagProb C i) ^ 2 + permOffDiagProb C j - 2 * (w * Real.sqrt (permOffDiagProb C i)) := by
        have h := h24 i j hij
        rw [hw_eq] at h
        linarith
      exact critic_step3_alg_core hw_pos hw_le_half (hnn i j) (hle1 i j) hw_le_c hdiff_nn hdiff_lt h24_ij
    -- Upper bound on `m_j`: `u_j ≤ (r_i / c) u_i < (21/20) u(r_i) < u(4 r_i / 3)` ⇒ `r_j < 4 r_i / 3 < 2`
    have hbal_term : C i j * uOfR (r j) ≤ r i * uOfR (r i) := by
      rw [hbal i]
      exact Finset.single_le_sum (fun b _ => mul_nonneg (hnn i b) (le_of_lt (uOfR_pos (hr_pos b))))
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    have hmj_lt : permOffDiagProb C j < (4 / 3 : ℝ) * w :=
      critic_step3_upper_mj hri_pos (hr_pos j) hri_lt_lam hc_gt hgt hbal_term rfl rfl (hstep2 j)
    linarith
  rw [hw_eq, mul_comm]
  exact mul_le_mul_of_nonneg_left (le_min hw_le_half hw_le_rlam) (le_of_lt hsmi)

/-- **Unified Strong Induction for Theorem C (Proves BOTH `per(G) ≤ per(A)` AND Strict
    `per(G) < per(A)` Whenever `G ≠ I_m`, Using the Non-Strict Equality Adaptation):** -/
theorem theoremC_normalized_strong_induction
    (hLieb : LiebPermanentInequality)
    (hGauss : GaussianSubharmonicBound)
    (hWick : ZhangWickMarginalBound)
    (hL15 : ZhangLemma15EntropyStrict) :
    ∀ (m : ℕ) {A : Matrix (Fin (m * 2)) (Fin (m * 2)) ℂ},
      A.PosSemidef → (∀ a : Fin m, blockMatrix A a a = 1) →
      (∀ a b : Fin m, (blockPermanentMatrix A a b).im = 0 ∧ 0 ≤ (blockPermanentMatrix A a b).re) →
      (blockPermanentMatrix A).permanent.re ≤ A.permanent.re ∧
      ((∃ a b : Fin m, a ≠ b ∧ (blockPermanentMatrix A a b).re ≠ 0) →
        (blockPermanentMatrix A).permanent.re < A.permanent.re) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | _ | n
    · intro A _ _ _
      refine ⟨?_, ?_⟩
      · have h1 : A.permanent = 1 := by unfold Matrix.permanent; simp
        have h2 : (blockPermanentMatrix A).permanent = 1 := by unfold Matrix.permanent; simp
        rw [h1, h2]
      · rintro ⟨a, -⟩; exact Fin.elim0 a
    · intro A hA hdiag _
      have hG1 : (blockPermanentMatrix A).permanent.re = 1 := by
        have hmat : blockPermanentMatrix A = 1 := by
          ext a b
          have ha : a = 0 := Fin.ext (by omega)
          have hb : b = 0 := Fin.ext (by omega)
          subst ha; subst hb
          simp [blockPermanentMatrix, hdiag 0, Matrix.permanent_one]
        rw [hmat, Matrix.permanent_one, Complex.one_re]
      have hunit : ∀ i : Fin (1 * 2), A i i = 1 := by
        intro i
        let p := finProdFinEquiv.symm i
        have h1 := congr_fun (congr_fun (hdiag p.1) p.2) p.2
        simp only [blockMatrix, Matrix.one_apply_eq] at h1
        rwa [show (p.1, p.2) = p from Prod.mk.eta, Equiv.apply_symm_apply] at h1
      refine ⟨?_, ?_⟩
      · rw [hG1]; exact lieb_unit_diag_ge_one hLieb A hA hunit
      · rintro ⟨a, b, hab, -⟩; exact (hab (Fin.ext (by omega))).elim
    · intro A hA hdiag hG_nn
      -- Real matrix `C a b = (G a b).re = ‖G a b‖ = modulusBlockPermMatrix A a b`
      let C : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := fun a b => (blockPermanentMatrix A a b).re
      have hC_eq_mod : C = modulusBlockPermMatrix A := by
        ext a b
        have h := hG_nn a b
        have hEq : blockPermanentMatrix A a b = ((blockPermanentMatrix A a b).re : ℂ) :=
          Complex.ext rfl (by simp [h.1])
        change (blockPermanentMatrix A a b).re = ‖blockPermanentMatrix A a b‖
        rw [hEq, Complex.norm_real, Real.norm_of_nonneg h.2, Complex.ofReal_re]
      have hC_map : C.map Complex.ofReal = blockPermanentMatrix A := by
        ext a b
        simp only [Matrix.map_apply, C]
        exact Complex.ext rfl (by simp [(hG_nn a b).1])
      have hC_perm : C.permanent = (blockPermanentMatrix A).permanent.re := by
        have h1 : (blockPermanentMatrix A).permanent = (C.permanent : ℂ) := by
          rw [← hC_map]
          unfold Matrix.permanent
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun σ _ => by rw [Complex.ofReal_prod]; rfl
        rw [h1, Complex.ofReal_re]
      have hC_symm : ∀ a b, C a b = C b a := by
        rw [hC_eq_mod]; exact modulusBlockPermMatrix_symm hA
      have hC_nn : ∀ a b, 0 ≤ C a b := fun a b => (hG_nn a b).2
      have hC_diag : ∀ a, C a a = 1 := by
        rw [hC_eq_mod]; exact modulusBlockPermMatrix_diag_one hdiag
      have hC_le1 : ∀ a b, C a b ≤ 1 := fun a b => by
        rw [hC_eq_mod]; exact norm_perm_le_one_of_isContraction (isContraction_of_posSemidef_diag_one hA hdiag a b)
      -- Check if `G = I`: then `C = 1` so `per(G) = 1 ≤ per(A)` and the strict premise is false
      by_cases htriv : ¬ ∃ a b : Fin (n + 2), a ≠ b ∧ (blockPermanentMatrix A a b).re ≠ 0
      · have hoff0 : ∀ a b : Fin (n + 2), a ≠ b → C a b = 0 := by
          intro a b hab; by_contra hne; exact htriv ⟨a, b, hab, hne⟩
        have hC1 : C.permanent = 1 := by
          rw [permanent_eq_prod_diag hoff0]; simp [hC_diag]
        have hunit : ∀ i : Fin ((n + 2) * 2), A i i = 1 := by
          intro i
          let p := finProdFinEquiv.symm i
          have h1 := congr_fun (congr_fun (hdiag p.1) p.2) p.2
          simp only [blockMatrix, Matrix.one_apply_eq] at h1
          rwa [show (p.1, p.2) = p from Prod.mk.eta, Equiv.apply_symm_apply] at h1
        refine ⟨?_, fun h => (htriv h).elim⟩
        rw [← hC_perm, hC1]; exact lieb_unit_diag_ge_one hLieb A hA hunit
      · -- Nontrivial case `∃ a ≠ b, C a b ≠ 0`: prove STRICT `C.permanent < A.permanent.re`!
        push_neg at htriv
        have hstrict : (blockPermanentMatrix A).permanent.re < A.permanent.re := by
          by_cases hiso : ∃ a₀ : Fin (n + 2), ∑ b ∈ Finset.univ.erase a₀, C a₀ b ≤ 0
          · -- Strip isolated block `a₀` and apply IH at `n + 1 < n + 2`!
            rcases hiso with ⟨a₀, ha₀⟩
            have hrow0 : ∀ b : Fin (n + 2), b ≠ a₀ → C a₀ b = 0 := fun b hba =>
              (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hC_nn a₀ x).mp
                (le_antisymm ha₀ (Finset.sum_nonneg fun x _ => hC_nn a₀ x)) b
                (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩)
            have hC_del : C.permanent = (blockPermanentMatrix (deleteBlock A a₀)).permanent.re := by
              rw [perm_eq_delete_isolated (hC_diag a₀) hrow0]
              have h1 : (blockPermanentMatrix (deleteBlock A a₀)).permanent =
                  ((C.submatrix a₀.succAbove a₀.succAbove).permanent : ℂ) := by
                have hmat : blockPermanentMatrix (deleteBlock A a₀) =
                    (C.submatrix a₀.succAbove a₀.succAbove).map Complex.ofReal := by
                  ext x y
                  simp only [blockPermanentMatrix, blockMatrix_deleteBlock, Matrix.map_apply,
                    Matrix.submatrix_apply, C]
                  exact Complex.ext rfl (by simpa [blockPermanentMatrix] using (hG_nn _ _).1)
                rw [hmat]; unfold Matrix.permanent
                rw [Complex.ofReal_sum]
                refine Finset.sum_congr rfl fun σ _ => by rw [Complex.ofReal_prod]; rfl
              rw [h1, Complex.ofReal_re]
            have hdel_psd := deleteBlock_posSemidef hA a₀
            have hdel_diag : ∀ x : Fin (n + 1), blockMatrix (deleteBlock A a₀) x x = 1 := fun x => by
              rw [blockMatrix_deleteBlock]; exact hdiag (a₀.succAbove x)
            have hdel_nn : ∀ x y : Fin (n + 1),
                (blockPermanentMatrix (deleteBlock A a₀) x y).im = 0 ∧
                0 ≤ (blockPermanentMatrix (deleteBlock A a₀) x y).re := fun x y => by
              simpa [blockPermanentMatrix, blockMatrix_deleteBlock] using hG_nn (a₀.succAbove x) (a₀.succAbove y)
            rcases htriv with ⟨a, b, hab, hne⟩
            have ha_ne : a ≠ a₀ := fun h => by subst h; exact hne (hrow0 b hab.symm)
            have hb_ne : b ≠ a₀ := fun h => by subst h; exact hne ((hC_symm a b).trans (hrow0 a hab))
            obtain ⟨x, hx⟩ := Fin.exists_succAbove_eq ha_ne
            obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hb_ne
            have hxy : x ≠ y := fun h => hab (by rw [← hx, ← hy, h])
            have hne' : (blockPermanentMatrix (deleteBlock A a₀) x y).re ≠ 0 := by
              simpa [blockPermanentMatrix, blockMatrix_deleteBlock, hx, hy] using hne
            have hih := (ih (n + 1) (by omega) hdel_psd hdel_diag hdel_nn).2 ⟨x, y, hxy, hne'⟩
            have hlieb := lieb_deleteBlock_le hLieb hA hdiag a₀
            rw [← hC_perm, hC_del]
            exact lt_of_lt_of_le hih hlieb
          · -- No isolated blocks (`d_- > 0`): refute `A.permanent.re ≤ C.permanent` via the non-strict boundary adaptation.
            push_neg at hiso
            by_contra hnotlt; push_neg at hnotlt
            have hunit : ∀ i : Fin ((n + 2) * 2), A i i = 1 := by
              intro i
              let p := finProdFinEquiv.symm i
              have h1 := congr_fun (congr_fun (hdiag p.1) p.2) p.2
              simp only [blockMatrix, Matrix.one_apply_eq] at h1
              rwa [show (p.1, p.2) = p from Prod.mk.eta, Equiv.apply_symm_apply] at h1
            have hA_ge1 : 1 ≤ A.permanent.re := lieb_unit_diag_ge_one hLieb A hA hunit
            have hA_pos : 0 < A.permanent.re := by linarith
            have hC_pos : 0 < C.permanent := by rw [hC_perm]; linarith
            -- For every `a ≠ b`, IH at `n < n + 2` + `lieb_two_blocks_k2` gives NON-STRICT `δ ≤ (1 + C_{ab})^{-2}`!
            have hdelta_le : ∀ {a b : Fin (n + 2)} (hab : a ≠ b),
                (deletePairReal C hab).permanent / C.permanent ≤ 1 / (1 + C a b) ^ 2 := by
              intro a b hab
              have hdel_psd := deleteTwoBlocks_posSemidef hA hab
              let T : Finset (Fin (n + 2)) := (Finset.univ.erase a).erase b
              have hT : T.card = n := by simpa [T] using card_erase_erase_eq hab
              let eT : Fin n ≃ T := (T.equivFinOfCardEq hT).symm
              have hdel_blk : ∀ x y : Fin n,
                  blockMatrix (deleteTwoBlocks A hab) x y = blockMatrix A (eT x).1 (eT y).1 := by
                intro x y; ext u v
                simp only [blockMatrix, deleteTwoBlocks, Matrix.submatrix_apply, Equiv.symm_apply_apply, T, eT]
              have hdel_diag : ∀ x : Fin n, blockMatrix (deleteTwoBlocks A hab) x x = 1 := fun x => by
                rw [hdel_blk]; exact hdiag (eT x).1
              have hdel_nn : ∀ x y : Fin n,
                  (blockPermanentMatrix (deleteTwoBlocks A hab) x y).im = 0 ∧
                  0 ≤ (blockPermanentMatrix (deleteTwoBlocks A hab) x y).re := fun x y => by
                simpa [blockPermanentMatrix, hdel_blk] using hG_nn (eT x).1 (eT y).1
              have hih_n := (ih n (by omega) hdel_psd hdel_diag hdel_nn).1
              have hdel_perm : (deletePairReal C hab).permanent =
                  (blockPermanentMatrix (deleteTwoBlocks A hab)).permanent.re := by
                have h1 : (blockPermanentMatrix (deleteTwoBlocks A hab)).permanent =
                    ((deletePairReal C hab).permanent : ℂ) := by
                  have hmat : blockPermanentMatrix (deleteTwoBlocks A hab) =
                      (deletePairReal C hab).map Complex.ofReal := by
                    ext x y
                    simp only [blockPermanentMatrix, hdel_blk, Matrix.map_apply, deletePairReal,
                      Matrix.submatrix_apply, C, T, eT]
                    exact Complex.ext rfl (by simpa [blockPermanentMatrix] using (hG_nn _ _).1)
                  rw [hmat]; unfold Matrix.permanent
                  rw [Complex.ofReal_sum]
                  refine Finset.sum_congr rfl fun σ _ => by rw [Complex.ofReal_prod]; rfl
                rw [h1, Complex.ofReal_re]
              have hlieb2 := lieb_two_blocks_k2 hLieb hA hdiag hab
              have hCab_eq : ‖(blockMatrix A a b).permanent‖ = C a b := by
                have h := congr_fun (congr_fun hC_eq_mod a) b
                exact h.symm
              rw [hCab_eq] at hlieb2
              have h1c_pos : 0 < (1 + C a b) ^ 2 := sq_pos_of_pos (by linarith [hC_nn a b])
              rw [div_le_div_iff₀ hC_pos h1c_pos, one_mul, hdel_perm]
              have h1 : (1 + C a b) ^ 2 * (blockPermanentMatrix (deleteTwoBlocks A hab)).permanent.re ≤
                  (1 + C a b) ^ 2 * (deleteTwoBlocks A hab).permanent.re :=
                mul_le_mul_of_nonneg_left hih_n (sq_nonneg _)
              have h2 : A.permanent.re ≤ C.permanent := by rw [hC_perm]; exact hnotlt
              linarith
            -- Balance parameters `r_a > 0`
            obtain ⟨r, hr_pos, hbal⟩ := exists_balance_params (by omega : 1 ≤ n + 2) hC_nn hiso
            -- Apply non-strict Lemma 2.2, Lemma 1.3 Step 2, and non-strict Step 3 adaptation.
            have hC_psd : (C.map Complex.ofReal).PosSemidef := hC_map ▸ blockPermanentMatrix_posSemidef hA
            have hma_mem : ∀ a, 0 < permOffDiagProb C a ∧ permOffDiagProb C a < 1 :=
              permOffDiagProb_mem_Ioo hC_symm hC_nn hC_diag hiso
            have h22 : ∀ a b, a ≠ b → permMarginal C a b ^ 2 ≤
                C a b ^ 2 * min (permOffDiagProb C a * (1 - permOffDiagProb C b))
                                (permOffDiagProb C b * (1 - permOffDiagProb C a)) :=
              fun a b hab => (zhang_lemma22_nonstrict hWick hC_psd hC_symm hC_nn hC_diag hC_pos hab (hdelta_le hab)).1
            have h23 : ∀ a b, a ≠ b → permMarginal C a b ≤ C a b * Real.sqrt (permOffDiagProb C a) / (1 + C a b) :=
              fun a b hab => (zhang_lemma22_nonstrict hWick hC_psd hC_symm hC_nn hC_diag hC_pos hab (hdelta_le hab)).2.1
            have h24 : ∀ a b, a ≠ b → 2 * C a b / (1 + C a b) ^ 2 ≤
                permOffDiagProb C a + permOffDiagProb C b - 2 * permMarginal C a b :=
              fun a b hab => (zhang_lemma22_nonstrict hWick hC_psd hC_symm hC_nn hC_diag hC_pos hab (hdelta_le hab)).2.2
            have hstep2 := zhang_lemma13_step2 (by omega : 1 ≤ n + 2) hC_nn hC_pos hma_mem hr_pos hbal h22
            have hstep3 := critic_lemma13_step3_nonstrict hC_nn hC_le1 hC_pos hma_mem hr_pos hbal hstep2 h23 h24
            -- Zhang Lemma 1.5 gives STRICT `log per(C) < ∑ g(r_a)`!
            have hUB := hL15 (by omega : 1 ≤ n + 2) C hC_symm hC_nn hC_diag hma_mem r hr_pos hbal hstep2 hstep3
            -- Block Gaussian lower bound at `k = 2` (`gammaStar 2 = 1`, `2 * h(x(r_a); u(r_a)) = g(r_a)`)
            have hbal_mod : ∀ a, r a * uOfR (r a) =
                ∑ b ∈ Finset.univ.erase a, modulusBlockPermMatrix A a b * uOfR (r b) := by
              rw [← hC_eq_mod]; exact hbal
            have hLB := block_gaussian_lower_bound hGauss (k := 2) (by omega) hA hdiag hA_pos hr_pos hbal_mod
            have hLB_g : ∑ a : Fin (n + 2), g_fn (r a) ≤ Real.log A.permanent.re := by
              convert hLB using 1
              refine Finset.sum_congr rfl fun a _ => ?_
              have hg2 : gammaStar 2 = 1 := rfl
              rw [hg2, one_mul, ← xOfR_eq_u_add_ru (le_of_lt (hr_pos a))]
              simpa using (two_mul_h_eq_g (hr_pos a)).symm
            have hlog_lt : Real.log C.permanent < Real.log A.permanent.re := lt_of_lt_of_le hUB hLB_g
            have hlt_perm : C.permanent < A.permanent.re := (Real.log_lt_log_iff hC_pos hA_pos).mp hlog_lt
            rw [hC_perm] at hlt_perm
            linarith
        exact ⟨le_of_lt hstrict, fun _ => hstrict⟩

/-- **THEOREM C (All-Rank `k = 2`, Diagonal `A_{aa}`, Nonnegative Block Permanents `G_{ab} ≥ 0`):**
    Direct all-rank generalization of Chollet's Conjecture: for ALL `m ≥ 1` and ANY complex
    Hermitian PSD `A ∈ ℙ_{2m}` with diagonal `2 × 2` diagonal blocks `A_{aa}` and nonnegative
    block permanents `per(A_{ab}) ≥ 0`, we have `per(A) ≥ per(G) ≥ 0`. -/
theorem theoremC_k2_nonneg_blockperm
    (hLieb : LiebPermanentInequality)
    (hGauss : GaussianSubharmonicBound)
    (hWick : ZhangWickMarginalBound)
    (hL15 : ZhangLemma15EntropyStrict)
    {m : ℕ} (_hm : 1 ≤ m)
    {A : Matrix (Fin (m * 2)) (Fin (m * 2)) ℂ}
    (hA : A.PosSemidef) (hdiag : HasDiagonalBlocks A)
    (hG_nn : ∀ a b : Fin m, (blockPermanentMatrix A a b).im = 0 ∧ 0 ≤ (blockPermanentMatrix A a b).re) :
    A.permanent.im = 0 ∧
    (blockPermanentMatrix A).permanent.im = 0 ∧
    0 ≤ (blockPermanentMatrix A).permanent.re ∧
    (blockPermanentMatrix A).permanent.re ≤ A.permanent.re := by
  have hA_real := posSemidef_perm_real_nonneg hA
  have hG_real := posSemidef_perm_real_nonneg (blockPermanentMatrix_posSemidef hA)
  refine ⟨hA_real.1, hG_real.1, hG_real.2, ?_⟩
  by_cases hpos : ∀ i : Fin (m * 2), 0 < (A i i).re
  · obtain ⟨hA'_psd, hA'_blocks, hscale_pos, hA'_re, -, hG'_re, -, hG'_nn⟩ :=
      diag_normalize_block_diag hA hdiag hpos
    have hle := (theoremC_normalized_strong_induction hLieb hGauss hWick hL15 m hA'_psd hA'_blocks (hG'_nn hG_nn)).1
    rw [hG'_re, hA'_re] at hle
    exact le_of_mul_le_mul_left hle hscale_pos
  · push_neg at hpos
    rcases hpos with ⟨i₀, hi₀⟩
    have h0 : (A i₀ i₀).re = 0 := le_antisymm hi₀ (posSemidef_diag_re_nonneg hA i₀)
    obtain ⟨hAp, -, hGp⟩ := zero_diag_reduction hA h0
    rw [hAp, hGp]

/-- **THEOREM C (Full Equality Clause — Including Verified Non-Strict Boundary Adaptation):**
    Under the hypotheses of Theorem C with positive definite diagonal blocks `A_{aa} ≻ 0`,
    `per(A) = per(G)` holds if and only if `A` is block-diagonal (`A = ⨁_a A_{aa}`). -/
theorem theoremC_equality_iff
    (hLieb : LiebPermanentInequality)
    (hGauss : GaussianSubharmonicBound)
    (hWick : ZhangWickMarginalBound)
    (hL15 : ZhangLemma15EntropyStrict)
    {m : ℕ} (_hm : 1 ≤ m)
    {A : Matrix (Fin (m * 2)) (Fin (m * 2)) ℂ}
    (hA : A.PosSemidef) (hdiag : HasDiagonalBlocks A) (hpd : HasPosDefDiagBlocks A)
    (hG_nn : ∀ a b : Fin m, (blockPermanentMatrix A a b).im = 0 ∧ 0 ≤ (blockPermanentMatrix A a b).re) :
    A.permanent.re = (blockPermanentMatrix A).permanent.re ↔ IsBlockDiagonal A := by
  constructor
  · intro heq
    have hpos : ∀ i : Fin (m * 2), 0 < (A i i).re := posDef_diag_blocks_implies_diag_re_pos hpd
    obtain ⟨hA'_psd, hA'_blocks, hscale_pos, hA'_re, -, hG'_re, hbd_iff, hG'_nn⟩ :=
      diag_normalize_block_diag hA hdiag hpos
    rw [← hbd_iff]
    set d : Fin (m * 2) → ℝ := fun i => (Real.sqrt (A i i).re)⁻¹
    set A' : Matrix (Fin (m * 2)) (Fin (m * 2)) ℂ :=
      Matrix.of fun i j => (d i : ℂ) * A i j * (d j : ℂ)
    have hA'_eq_G' : A'.permanent.re = (blockPermanentMatrix A').permanent.re := by
      rw [hA'_re, hG'_re, heq]
    have hind := theoremC_normalized_strong_induction hLieb hGauss hWick hL15 m hA'_psd hA'_blocks (hG'_nn hG_nn)
    have hoff_G0 : ∀ a b : Fin m, a ≠ b → (blockPermanentMatrix A' a b).re = 0 := by
      intro a b hab
      by_contra hne
      have hlt := hind.2 ⟨a, b, hab, hne⟩
      linarith
    have hG'_one : blockPermanentMatrix A' = 1 := by
      ext a b
      simp only [Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp [blockPermanentMatrix, hA'_blocks a, Matrix.permanent_one]
      · rw [if_neg hab]
        exact Complex.ext (hoff_G0 a b hab) ((hG'_nn hG_nn a b).1)
    have hA'_perm_one : A'.permanent.re = 1 := by
      rw [hA'_eq_G', hG'_one, Matrix.permanent_one, Complex.one_re]
    intro a b hab
    ext u v
    by_contra hne
    have hunit : ∀ i : Fin (m * 2), A' i i = 1 := by
      intro i
      let p := finProdFinEquiv.symm i
      have h1 := congr_fun (congr_fun (hA'_blocks p.1) p.2) p.2
      simp only [blockMatrix, Matrix.one_apply_eq] at h1
      rwa [show (p.1, p.2) = p from Prod.mk.eta, Equiv.apply_symm_apply] at h1
    have hij : finProdFinEquiv (a, u) ≠ finProdFinEquiv (b, v) := fun h =>
      hab (congr_arg Prod.fst (finProdFinEquiv.injective h))
    have hgt1 := lieb_2x2_strict_of_offdiag_ne_zero hLieb hA'_psd hunit hij hne
    linarith
  · intro hbd
    rw [perm_eq_of_isBlockDiagonal_hasDiagonalBlocks (by omega) hdiag hbd]

end MarcusDiagonal



