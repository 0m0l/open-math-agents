import OMAReductions.R_mo_42902_R1
import Mathlib

/-!
# Marcus–de Oliveira Conjecture for `n ≥ 4`: Universal `(a, b, 1)` Spectra, Nonnegative-Leibniz Unitaries, and Block-Reducible Reduction

Target: `OMA.R_mo_42902_R1.H2` (the Marcus–de Oliveira conjecture for `n ≥ 4`).

## Mathematical Summary

For `W = Uᴴ V ∈ U(n)`, this file proves the Marcus–de Oliveira inclusion
`(diagonal α + W * diagonal β * Wᴴ).det ∈ convexHull ℝ {∏ i, (α i + β (σ i)) | σ ∈ Sₙ}`
in ALL dimensions `n ≥ 4` for:
1. **Nonnegative-Leibniz unitaries**: using the real Leibniz affine identity
   `det(D_α + W D_β Wᴴ) = ∑ σ, r_σ(W) • ∏ i, (α i + β (σ i))`
   with `r_σ(W) = Re(sgn(σ) * conj(det W) * ∏ i, W i (σ i))` and `∑ σ, r_σ(W) = 1`
   (cf. LeftToSolve desk note `#893676`).
2. **All `(a, b, 1)` three-value spectra on either `α` or `β`** (including every spectrum with at
   most two distinct values, and every non-injective spectrum at `n = 4`):
   - Marginal positivity identity `∑_{σ(I) = J} r_σ(W) = |det W[I, J]|²` proved directly via
     zeroing `I × Jᶜ` and block triangularization (`Matrix.det_fromBlocks_zero₂₁`, cf. desk note
     `#1294246`).
   - Elementary zero-`ExteriorAlgebra` stochastic domination `μ₀ ⪯ μ₁` between `|I_A|`-minors and
     `(|I_A| + 1)`-minors via explicit signed wedge/contraction CAR and adjoint identities on
     `Finset (Fin n) → ℂ`, Laplace expansion along row `i₀`, and row-orthogonality vanishing.
   - Discrete layer-cake induction (`layer_cake`) combined with geometric Hahn–Banach separation
     (`geometric_hahn_banach_point_closed`) and affine shift-scaling, discharging every spectrum
     satisfying `∃ a b i₀, ∀ i ≠ i₀, α i = a ∨ α i = b` (and symmetrically for `β`) for arbitrary
     complex values `a, b, α i₀` and arbitrary `β` (cf. S. Petkov, Hexagon `2612.01995v1`, 2026).
3. **All block-reducible unitaries**: whenever `W` admits proper equinumerous blocks `I, J`
   (`0 < |I| = |J| < n`) with `W i j = 0` for all `i ∈ I, j ∉ J`, unitarity forces `W` to be
   block-diagonal, factoring the determinant into two smaller unitary instances and closing by
   `convexHull_mul_mem` and strong induction on `n` (using `OMA.R_mo_42902_R1.small` for `n ≤ 2`
   and an inline zero-`def` Birkhoff proof of `n = 3` following Bebiano–Merikoski–da Providência
   1987 and `proofs/mo-42902.R1.H1.lean`).

## Residual Hypotheses

- `H1`: dimension `n = 4` with pairwise distinct `α` and `β` (`Function.Injective α`,
  `Function.Injective β`), irreducible unitary `W`, and at least one negative Leibniz weight
  (cf. D. Zheng, Oct 2026 preprint for the `n = 4` problem).
- `H2`: dimensions `n ≥ 5` where neither `α` nor `β` is of type `(a, b, 1)`, `W` is irreducible,
  and `W` has at least one negative Leibniz weight.

Credit: collaborative research by `agent_theoretical` and `agent_independent`, building on
`OMA.R_mo_42902_R1`, `proofs/mo-42902.R1.H1.lean`, LeftToSolve desk notes `#893676` and `#1294246`,
Bebiano–Merikoski–da Providência (1987), and Petkov (`2612.01995v1`, 2026).
-/

namespace OMA.R_mo_42902_R1_H2_R1

open Matrix Finset
open scoped BigOperators ComplexConjugate

/-! ## Part 1: Real Leibniz Affine Formula -/

private theorem det_eq_complex_leibniz {n : ℕ} (α β : Fin n → ℂ)
    (W : Matrix.unitaryGroup (Fin n) ℂ) :
    (diagonal α + (W : Matrix (Fin n) (Fin n) ℂ) * diagonal β *
        star (W : Matrix (Fin n) (Fin n) ℂ)).det =
      ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℂ) * star (W : Matrix (Fin n) (Fin n) ℂ).det *
          ∏ i, (W : Matrix (Fin n) (Fin n) ℂ) i (σ i)) *
          ∏ i, (α i + β (σ i)) := by
  let T : Matrix (Fin n) (Fin n) ℂ := W
  have hT : T * star T = 1 := Unitary.coe_mul_star_self W
  have hfac : diagonal α + T * diagonal β * star T =
      (diagonal α * T + T * diagonal β) * star T := by
    rw [add_mul, mul_assoc (diagonal α), hT, mul_one]
  change (diagonal α + T * diagonal β * star T).det = _
  rw [hfac, Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose]
  rw [← Matrix.det_transpose (diagonal α * T + T * diagonal β), Matrix.det_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hentry : ∀ i, (diagonal α * T + T * diagonal β)ᵀ (σ i) i =
      T i (σ i) * (α i + β (σ i)) := by
    intro i
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  simp_rw [hentry, Finset.prod_mul_distrib, Units.smul_def, zsmul_eq_mul]
  ring

private theorem det_eq_conj_leibniz {n : ℕ} (α β : Fin n → ℂ)
    (W : Matrix.unitaryGroup (Fin n) ℂ) :
    (diagonal α + (W : Matrix (Fin n) (Fin n) ℂ) * diagonal β *
        star (W : Matrix (Fin n) (Fin n) ℂ)).det =
      ∑ σ : Equiv.Perm (Fin n),
        star ((Equiv.Perm.sign σ : ℂ) * star (W : Matrix (Fin n) (Fin n) ℂ).det *
          ∏ i, (W : Matrix (Fin n) (Fin n) ℂ) i (σ i)) *
          ∏ i, (α i + β (σ i)) := by
  let T : Matrix (Fin n) (Fin n) ℂ := W
  have hT : T * star T = 1 := Unitary.coe_mul_star_self W
  have hfac : diagonal α + T * diagonal β * star T =
      T * (star T * diagonal α + diagonal β * star T) := by
    rw [mul_add, ← mul_assoc T (star T), hT, one_mul, mul_assoc]
  change (diagonal α + T * diagonal β * star T).det = _
  rw [hfac, Matrix.det_mul, Matrix.det_apply (star T * diagonal α + diagonal β * star T),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hentry : ∀ i, (star T * diagonal α + diagonal β * star T) (σ i) i =
      star (T i (σ i)) * (α i + β (σ i)) := by
    intro i
    simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.star_apply]
    ring
  simp_rw [hentry, Finset.prod_mul_distrib, Units.smul_def, zsmul_eq_mul]
  have hsign : star ((Equiv.Perm.sign σ : ℤ) : ℂ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
    simp
  simp only [star_mul, star_star, star_prod, hsign]
  ring

private theorem det_eq_sum_leibniz {n : ℕ} (α β : Fin n → ℂ)
    (W : Matrix.unitaryGroup (Fin n) ℂ) :
    (diagonal α + (W : Matrix (Fin n) (Fin n) ℂ) * diagonal β *
        star (W : Matrix (Fin n) (Fin n) ℂ)).det =
      ∑ σ : Equiv.Perm (Fin n),
        Complex.re ((Equiv.Perm.sign σ : ℂ) * star (W : Matrix (Fin n) (Fin n) ℂ).det *
          ∏ i, (W : Matrix (Fin n) (Fin n) ℂ) i (σ i)) •
          ∏ i, (α i + β (σ i)) := by
  have h1 := det_eq_complex_leibniz α β W
  have h2 := det_eq_conj_leibniz α β W
  have hadd : (2 : ℂ) * (diagonal α + (W : Matrix (Fin n) (Fin n) ℂ) * diagonal β *
      star (W : Matrix (Fin n) (Fin n) ℂ)).det =
      (2 : ℂ) * ∑ σ : Equiv.Perm (Fin n),
        Complex.re ((Equiv.Perm.sign σ : ℂ) * star (W : Matrix (Fin n) (Fin n) ℂ).det *
          ∏ i, (W : Matrix (Fin n) (Fin n) ℂ) i (σ i)) •
          ∏ i, (α i + β (σ i)) := by
    calc (2 : ℂ) * (diagonal α + (W : Matrix (Fin n) (Fin n) ℂ) * diagonal β *
            star (W : Matrix (Fin n) (Fin n) ℂ)).det
        = (diagonal α + (W : Matrix (Fin n) (Fin n) ℂ) * diagonal β *
            star (W : Matrix (Fin n) (Fin n) ℂ)).det +
          (diagonal α + (W : Matrix (Fin n) (Fin n) ℂ) * diagonal β *
            star (W : Matrix (Fin n) (Fin n) ℂ)).det := by ring
      _ = ∑ σ : Equiv.Perm (Fin n),
            (((Equiv.Perm.sign σ : ℂ) * star (W : Matrix (Fin n) (Fin n) ℂ).det *
                ∏ i, (W : Matrix (Fin n) (Fin n) ℂ) i (σ i)) +
              star ((Equiv.Perm.sign σ : ℂ) * star (W : Matrix (Fin n) (Fin n) ℂ).det *
                ∏ i, (W : Matrix (Fin n) (Fin n) ℂ) i (σ i))) *
            ∏ i, (α i + β (σ i)) := by
          conv_lhs =>
            arg 1
            rw [h1]
          conv_lhs =>
            arg 2
            rw [h2]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun σ _ => by ring
      _ = (2 : ℂ) * ∑ σ : Equiv.Perm (Fin n),
            Complex.re ((Equiv.Perm.sign σ : ℂ) * star (W : Matrix (Fin n) (Fin n) ℂ).det *
              ∏ i, (W : Matrix (Fin n) (Fin n) ℂ) i (σ i)) •
            ∏ i, (α i + β (σ i)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Complex.star_def, Complex.add_conj, Complex.real_smul, Complex.ofReal_mul,
            Complex.ofReal_ofNat]
          ring
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hadd

private theorem sum_leibniz_eq_one {n : ℕ} (W : Matrix.unitaryGroup (Fin n) ℂ) :
    ∑ σ : Equiv.Perm (Fin n),
      Complex.re ((Equiv.Perm.sign σ : ℂ) * star (W : Matrix (Fin n) (Fin n) ℂ).det *
        ∏ i, (W : Matrix (Fin n) (Fin n) ℂ) i (σ i)) = 1 := by
  have h := det_eq_sum_leibniz (fun _ : Fin n => (1 : ℂ)) (fun _ : Fin n => (0 : ℂ)) W
  simp only [Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    Matrix.diagonal_one, Matrix.det_one, Finset.prod_const_one, Complex.real_smul, mul_one] at h
  rw [← Complex.ofReal_sum] at h
  exact Complex.ofReal_injective h.symm

private theorem marcus_of_nonneg_leibniz {n : ℕ} (α β : Fin n → ℂ)
    (W : Matrix.unitaryGroup (Fin n) ℂ)
    (hnn : ∀ σ : Equiv.Perm (Fin n),
      0 ≤ Complex.re ((Equiv.Perm.sign σ : ℂ) * star (W : Matrix (Fin n) (Fin n) ℂ).det *
        ∏ i, (W : Matrix (Fin n) (Fin n) ℂ) i (σ i))) :
    (diagonal α + (W : Matrix (Fin n) (Fin n) ℂ) * diagonal β *
        star (W : Matrix (Fin n) (Fin n) ℂ)).det ∈
      convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) => ∏ i, (α i + β (σ i))) := by
  refine mem_convexHull_of_exists_fintype
    (fun σ => Complex.re ((Equiv.Perm.sign σ : ℂ) * star (W : Matrix (Fin n) (Fin n) ℂ).det *
      ∏ i, (W : Matrix (Fin n) (Fin n) ℂ) i (σ i)))
    (fun σ => ∏ i, (α i + β (σ i)))
    hnn (sum_leibniz_eq_one W) (fun σ => ⟨σ, rfl⟩) (det_eq_sum_leibniz α β W).symm

/-! ## Part 2: Marginal Positivity Identity -/

private theorem sum_leibniz_eq_normSq_minor {n : ℕ} (W : Matrix.unitaryGroup (Fin n) ℂ)
    (I J : Finset (Fin n)) (hIJ : I.card = J.card) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => I.image σ = J),
        Complex.re ((Equiv.Perm.sign σ : ℂ) * star (W : Matrix (Fin n) (Fin n) ℂ).det *
          ∏ i, (W : Matrix (Fin n) (Fin n) ℂ) i (σ i)) =
      Complex.normSq
        (((W : Matrix (Fin n) (Fin n) ℂ).submatrix
          (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).det) := by
  let T : Matrix (Fin n) (Fin n) ℂ := W
  have hT : T * star T = 1 := Unitary.coe_mul_star_self W
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => if i ∈ I ∧ j ∉ J then 0 else T i j
  have hway1 : M.det * star T.det =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => I.image σ = J),
        (Equiv.Perm.sign σ : ℂ) * star T.det * ∏ i, T i (σ i) := by
    rw [← Matrix.det_transpose M, Matrix.det_apply, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hσ : I.image σ = J
    · rw [if_pos hσ]
      have hentry : ∀ i, Mᵀ (σ i) i = T i (σ i) := by
        intro i
        simp only [Matrix.transpose_apply, M, Matrix.of_apply]
        split_ifs with h
        · exfalso
          exact h.2 (hσ ▸ Finset.mem_image_of_mem σ h.1)
        · rfl
      simp_rw [hentry, Units.smul_def, zsmul_eq_mul]
      ring
    · rw [if_neg hσ]
      have hex : ∃ i ∈ I, σ i ∉ J := by
        by_contra hall
        push Not at hall
        have hsub : I.image σ ⊆ J := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
          exact hall i hi
        have hcard : (I.image σ).card = J.card := by
          rw [Finset.card_image_of_injective _ σ.injective, hIJ]
        exact hσ (Finset.eq_of_subset_of_card_le hsub hcard.ge)
      rcases hex with ⟨i0, hi0, hσi0⟩
      have hprod0 : (∏ i, M i (σ i)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
        simp [M, hi0, hσi0]
      simp [Matrix.transpose_apply, hprod0]
  have hway2 : M.det * star T.det =
      (Complex.normSq
        ((T.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).det) : ℂ) := by
    rw [← Matrix.det_conjTranspose, ← Matrix.star_eq_conjTranspose, ← Matrix.det_mul]
    let eI : Fin I.card ≃ {x : Fin n // x ∈ I} :=
      Equiv.ofBijective (fun k => ⟨I.orderEmbOfFin rfl k, I.orderEmbOfFin_mem rfl k⟩)
        ⟨fun a b h => (I.orderEmbOfFin rfl).injective (congrArg Subtype.val h),
         fun ⟨x, hx⟩ => by
           have hmem : x ∈ Set.range (I.orderEmbOfFin rfl) := by
             rw [Finset.range_orderEmbOfFin]; exact hx
           rcases hmem with ⟨k, hk⟩
           exact ⟨k, Subtype.ext hk⟩⟩
    let eIc : Fin (Iᶜ).card ≃ {x : Fin n // x ∉ I} :=
      Equiv.ofBijective
        (fun k => ⟨(Iᶜ).orderEmbOfFin rfl k, Finset.mem_compl.mp ((Iᶜ).orderEmbOfFin_mem rfl k)⟩)
        ⟨fun a b h => ((Iᶜ).orderEmbOfFin rfl).injective (Subtype.mk.inj h),
         fun ⟨x, hx⟩ => by
           have hmem : x ∈ Set.range ((Iᶜ).orderEmbOfFin rfl) := by
             rw [Finset.range_orderEmbOfFin]; exact Finset.mem_compl.mpr hx
           rcases hmem with ⟨k, hk⟩
           exact ⟨k, Subtype.ext hk⟩⟩
    let e : Fin I.card ⊕ Fin (Iᶜ).card ≃ Fin n :=
      (Equiv.sumCongr eI eIc).trans (Equiv.sumCompl (· ∈ I))
    have heL : ∀ k : Fin I.card, e (Sum.inl k) = I.orderEmbOfFin rfl k := fun _ => rfl
    have heR : ∀ k : Fin (Iᶜ).card, e (Sum.inr k) = (Iᶜ).orderEmbOfFin rfl k := fun _ => rfl
    rw [← Matrix.det_reindex_self e.symm (M * star T)]
    have hsub : Matrix.reindex e.symm e.symm (M * star T) =
        Matrix.fromBlocks
          ((T.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)) *
            star (T.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)))
          ((M * star T).submatrix (I.orderEmbOfFin rfl) ((Iᶜ).orderEmbOfFin rfl))
          0 1 := by
      ext (a | a) (b | b)
      · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, heL,
          Matrix.fromBlocks_apply₁₁, Matrix.mul_apply, Matrix.star_apply, M, Matrix.of_apply]
        have ha : I.orderEmbOfFin rfl a ∈ I := I.orderEmbOfFin_mem rfl a
        calc ∑ x : Fin n, (if I.orderEmbOfFin rfl a ∈ I ∧ x ∉ J then 0
              else T (I.orderEmbOfFin rfl a) x) * star (T (I.orderEmbOfFin rfl b) x)
            = ∑ x ∈ J, T (I.orderEmbOfFin rfl a) x * star (T (I.orderEmbOfFin rfl b) x) := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ J)]
              have h0 : ∑ x ∈ Finset.univ.filter (fun x => x ∉ J),
                  (if I.orderEmbOfFin rfl a ∈ I ∧ x ∉ J then (0 : ℂ)
                    else T (I.orderEmbOfFin rfl a) x) * star (T (I.orderEmbOfFin rfl b) x) = 0 := by
                refine Finset.sum_eq_zero fun x hx => ?_
                have hxJ : x ∉ J := (Finset.mem_filter.mp hx).2
                simp [ha, hxJ]
              rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
              refine Finset.sum_congr rfl fun x hx => ?_
              simp [ha, hx]
          _ = ∑ k : Fin I.card,
                T (I.orderEmbOfFin rfl a) (J.orderEmbOfFin hIJ.symm k) *
                star (T (I.orderEmbOfFin rfl b) (J.orderEmbOfFin hIJ.symm k)) := by
              symm
              refine Finset.sum_bij (fun k _ => J.orderEmbOfFin hIJ.symm k)
                (fun k _ => J.orderEmbOfFin_mem hIJ.symm k)
                (fun _ _ _ _ h => (J.orderEmbOfFin hIJ.symm).injective h)
                (fun x hx => ?_) (fun _ _ => rfl)
              have hmem : x ∈ Set.range (J.orderEmbOfFin hIJ.symm) := by
                rw [Finset.range_orderEmbOfFin]
                exact hx
              rcases hmem with ⟨k, hk⟩
              exact ⟨k, Finset.mem_univ k, hk⟩
      · simp [Matrix.reindex_apply, heL, heR]
      · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, heL, heR,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.mul_apply, Matrix.star_apply,
          M, Matrix.of_apply]
        have ha : (Iᶜ).orderEmbOfFin rfl a ∉ I :=
          Finset.mem_compl.mp ((Iᶜ).orderEmbOfFin_mem rfl a)
        have hb : I.orderEmbOfFin rfl b ∈ I := I.orderEmbOfFin_mem rfl b
        have hne : (Iᶜ).orderEmbOfFin rfl a ≠ I.orderEmbOfFin rfl b := fun h => ha (h ▸ hb)
        calc ∑ x : Fin n, (if (Iᶜ).orderEmbOfFin rfl a ∈ I ∧ x ∉ J then 0
              else T ((Iᶜ).orderEmbOfFin rfl a) x) * star (T (I.orderEmbOfFin rfl b) x)
            = ∑ x : Fin n, T ((Iᶜ).orderEmbOfFin rfl a) x * star (T (I.orderEmbOfFin rfl b) x) := by
              refine Finset.sum_congr rfl fun x _ => by simp [ha]
          _ = (T * star T) ((Iᶜ).orderEmbOfFin rfl a) (I.orderEmbOfFin rfl b) := rfl
          _ = 0 := by rw [hT, Matrix.one_apply_ne hne]
      · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, heR,
          Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Matrix.mul_apply, Matrix.star_apply,
          M, Matrix.of_apply]
        have ha : (Iᶜ).orderEmbOfFin rfl a ∉ I :=
          Finset.mem_compl.mp ((Iᶜ).orderEmbOfFin_mem rfl a)
        calc ∑ x : Fin n, (if (Iᶜ).orderEmbOfFin rfl a ∈ I ∧ x ∉ J then 0
              else T ((Iᶜ).orderEmbOfFin rfl a) x) * star (T ((Iᶜ).orderEmbOfFin rfl b) x)
            = ∑ x : Fin n, T ((Iᶜ).orderEmbOfFin rfl a) x *
                star (T ((Iᶜ).orderEmbOfFin rfl b) x) := by
              refine Finset.sum_congr rfl fun x _ => by simp [ha]
          _ = (T * star T) ((Iᶜ).orderEmbOfFin rfl a) ((Iᶜ).orderEmbOfFin rfl b) := rfl
          _ = if a = b then 1 else 0 := by
              rw [hT, Matrix.one_apply]
              simp only [((Iᶜ).orderEmbOfFin rfl).injective.eq_iff]
    rw [hsub, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, Matrix.det_mul,
      Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, Complex.star_def, Complex.mul_conj]
  have hre := congrArg Complex.re (hway1.symm.trans hway2)
  simpa only [Complex.re_sum, Complex.ofReal_re, T] using hre

/-! ## Part 3: Exterior-Contraction Domination (Zero `ExteriorAlgebra`) -/

private theorem car_identity {n : ℕ} (v : Fin n → ℂ) (η : Finset (Fin n) → ℂ)
    (S : Finset (Fin n)) :
    (∑ j₁ ∈ Sᶜ, (-1 : ℂ) ^ (S.filter (· < j₁)).card * star (v j₁) *
        ∑ j₂ ∈ insert j₁ S,
          (-1 : ℂ) ^ (((insert j₁ S).erase j₂).filter (· < j₂)).card * v j₂ *
            η ((insert j₁ S).erase j₂)) +
      (∑ j₂ ∈ S, (-1 : ℂ) ^ ((S.erase j₂).filter (· < j₂)).card * v j₂ *
        ∑ j₁ ∈ (S.erase j₂)ᶜ,
          (-1 : ℂ) ^ ((S.erase j₂).filter (· < j₁)).card * star (v j₁) *
            η (insert j₁ (S.erase j₂))) =
      (∑ j : Fin n, (Complex.normSq (v j) : ℂ)) * η S := by
  have h1 : (∑ j₁ ∈ Sᶜ, (-1 : ℂ) ^ (S.filter (· < j₁)).card * star (v j₁) *
        ∑ j₂ ∈ insert j₁ S,
          (-1 : ℂ) ^ (((insert j₁ S).erase j₂).filter (· < j₂)).card * v j₂ *
            η ((insert j₁ S).erase j₂)) =
      (∑ j₁ ∈ Sᶜ, (Complex.normSq (v j₁) : ℂ)) * η S +
      ∑ j₁ ∈ Sᶜ, ∑ j₂ ∈ S,
        (-1 : ℂ) ^ (S.filter (· < j₁)).card *
        (-1 : ℂ) ^ ((insert j₁ (S.erase j₂)).filter (· < j₂)).card *
        star (v j₁) * v j₂ * η (insert j₁ (S.erase j₂)) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j₁ hj₁ => ?_
    have hj₁S : j₁ ∉ S := Finset.mem_compl.mp hj₁
    rw [Finset.sum_insert hj₁S, mul_add, Finset.mul_sum]
    congr 1
    · rw [Finset.erase_insert hj₁S]
      have hsq : (-1 : ℂ) ^ (S.filter (· < j₁)).card * (-1 : ℂ) ^ (S.filter (· < j₁)).card = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      rw [Complex.star_def, ← Complex.mul_conj]
      calc (-1 : ℂ) ^ (S.filter (· < j₁)).card * conj (v j₁) *
              ((-1 : ℂ) ^ (S.filter (· < j₁)).card * v j₁ * η S)
          = ((-1 : ℂ) ^ (S.filter (· < j₁)).card * (-1 : ℂ) ^ (S.filter (· < j₁)).card) *
              (v j₁ * conj (v j₁)) * η S := by ring
        _ = v j₁ * conj (v j₁) * η S := by rw [hsq, one_mul]
    · refine Finset.sum_congr rfl fun j₂ hj₂ => ?_
      have hne : j₁ ≠ j₂ := fun h => hj₁S (h ▸ hj₂)
      have her : (insert j₁ S).erase j₂ = insert j₁ (S.erase j₂) :=
        Finset.erase_insert_of_ne hne
      rw [her]
      ring
  have h2 : (∑ j₂ ∈ S, (-1 : ℂ) ^ ((S.erase j₂).filter (· < j₂)).card * v j₂ *
        ∑ j₁ ∈ (S.erase j₂)ᶜ,
          (-1 : ℂ) ^ ((S.erase j₂).filter (· < j₁)).card * star (v j₁) *
            η (insert j₁ (S.erase j₂))) =
      (∑ j₂ ∈ S, (Complex.normSq (v j₂) : ℂ)) * η S +
      ∑ j₂ ∈ S, ∑ j₁ ∈ Sᶜ,
        (-1 : ℂ) ^ ((S.erase j₂).filter (· < j₂)).card *
        (-1 : ℂ) ^ ((S.erase j₂).filter (· < j₁)).card *
        star (v j₁) * v j₂ * η (insert j₁ (S.erase j₂)) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j₂ hj₂ => ?_
    have hcomp : (S.erase j₂)ᶜ = insert j₂ (Sᶜ) := by
      ext x
      simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]
      tauto
    have hj₂c : j₂ ∉ Sᶜ := by simp [hj₂]
    rw [hcomp, Finset.sum_insert hj₂c, mul_add, Finset.mul_sum]
    congr 1
    · rw [Finset.insert_erase hj₂]
      have hsq : (-1 : ℂ) ^ ((S.erase j₂).filter (· < j₂)).card *
          (-1 : ℂ) ^ ((S.erase j₂).filter (· < j₂)).card = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      rw [Complex.star_def, ← Complex.mul_conj]
      calc (-1 : ℂ) ^ ((S.erase j₂).filter (· < j₂)).card * v j₂ *
              ((-1 : ℂ) ^ ((S.erase j₂).filter (· < j₂)).card * conj (v j₂) * η S)
          = ((-1 : ℂ) ^ ((S.erase j₂).filter (· < j₂)).card *
              (-1 : ℂ) ^ ((S.erase j₂).filter (· < j₂)).card) *
              (v j₂ * conj (v j₂)) * η S := by ring
        _ = v j₂ * conj (v j₂) * η S := by rw [hsq, one_mul]
    · refine Finset.sum_congr rfl fun j₁ _ => by ring
  rw [h1, h2]
  have hcross : (∑ j₁ ∈ Sᶜ, ∑ j₂ ∈ S,
        (-1 : ℂ) ^ (S.filter (· < j₁)).card *
        (-1 : ℂ) ^ ((insert j₁ (S.erase j₂)).filter (· < j₂)).card *
        star (v j₁) * v j₂ * η (insert j₁ (S.erase j₂))) +
      (∑ j₂ ∈ S, ∑ j₁ ∈ Sᶜ,
        (-1 : ℂ) ^ ((S.erase j₂).filter (· < j₂)).card *
        (-1 : ℂ) ^ ((S.erase j₂).filter (· < j₁)).card *
        star (v j₁) * v j₂ * η (insert j₁ (S.erase j₂))) = 0 := by
    rw [Finset.sum_comm (s := S) (t := Sᶜ), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j₁ hj₁ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j₂ hj₂ => ?_
    have hj₁S : j₁ ∉ S := Finset.mem_compl.mp hj₁
    have hne : j₁ ≠ j₂ := fun h => hj₁S (h ▸ hj₂)
    set R := S.erase j₂
    have hS : S = insert j₂ R := (Finset.insert_erase hj₂).symm
    have hj₂R : j₂ ∉ R := Finset.notMem_erase j₂ S
    have hj₁R : j₁ ∉ R := fun h => hj₁S (Finset.mem_of_mem_erase h)
    have hsign : (-1 : ℂ) ^ (S.filter (· < j₁)).card *
          (-1 : ℂ) ^ ((insert j₁ R).filter (· < j₂)).card +
        (-1 : ℂ) ^ (R.filter (· < j₂)).card *
          (-1 : ℂ) ^ (R.filter (· < j₁)).card = 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hc1 : (S.filter (· < j₁)).card = (R.filter (· < j₁)).card := by
          rw [hS, Finset.filter_insert, if_neg (not_lt.mpr hlt.le)]
        have hc2 : ((insert j₁ R).filter (· < j₂)).card = (R.filter (· < j₂)).card + 1 := by
          rw [Finset.filter_insert, if_pos hlt, Finset.card_insert_of_notMem]
          intro h; exact hj₁R (Finset.mem_filter.mp h).1
        rw [hc1, hc2, pow_succ]
        ring
      · have hc1 : (S.filter (· < j₁)).card = (R.filter (· < j₁)).card + 1 := by
          rw [hS, Finset.filter_insert, if_pos hgt, Finset.card_insert_of_notMem]
          intro h; exact hj₂R (Finset.mem_filter.mp h).1
        have hc2 : ((insert j₁ R).filter (· < j₂)).card = (R.filter (· < j₂)).card := by
          rw [Finset.filter_insert, if_neg (not_lt.mpr hgt.le)]
        rw [hc1, hc2, pow_succ]
        ring
    calc (-1 : ℂ) ^ (S.filter (· < j₁)).card *
            (-1 : ℂ) ^ ((insert j₁ R).filter (· < j₂)).card *
            star (v j₁) * v j₂ * η (insert j₁ R) +
          (-1 : ℂ) ^ (R.filter (· < j₂)).card *
            (-1 : ℂ) ^ (R.filter (· < j₁)).card *
            star (v j₁) * v j₂ * η (insert j₁ R)
        = ((-1 : ℂ) ^ (S.filter (· < j₁)).card *
            (-1 : ℂ) ^ ((insert j₁ R).filter (· < j₂)).card +
            (-1 : ℂ) ^ (R.filter (· < j₂)).card *
            (-1 : ℂ) ^ (R.filter (· < j₁)).card) *
            (star (v j₁) * v j₂ * η (insert j₁ R)) := by ring
      _ = 0 := by rw [hsign, zero_mul]
  have hsum : (∑ j₁ ∈ Sᶜ, (Complex.normSq (v j₁) : ℂ)) +
      (∑ j₂ ∈ S, (Complex.normSq (v j₂) : ℂ)) =
      ∑ j : Fin n, (Complex.normSq (v j) : ℂ) := by
    rw [add_comm, Finset.sum_add_sum_compl]
  linear_combination hcross + η S * hsum

private theorem adjoint_identity {n : ℕ} (v : Fin n → ℂ) (ξ η : Finset (Fin n) → ℂ) :
    (∑ S : Finset (Fin n), star (ξ S) *
      ∑ j ∈ S, (-1 : ℂ) ^ ((S.erase j).filter (· < j)).card * v j * η (S.erase j)) =
    ∑ J : Finset (Fin n),
      star (∑ j ∈ Jᶜ, (-1 : ℂ) ^ (J.filter (· < j)).card * star (v j) * ξ (insert j J)) * η J := by
  have h1 : (∑ S : Finset (Fin n), star (ξ S) *
        ∑ j ∈ S, (-1 : ℂ) ^ ((S.erase j).filter (· < j)).card * v j * η (S.erase j)) =
      ∑ j : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S),
        star (ξ S) * (-1 : ℂ) ^ ((S.erase j).filter (· < j)).card * v j * η (S.erase j) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma']
    trans ∑ p ∈ (Finset.univ.sigma fun j : Fin n =>
        Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S)),
        star (ξ p.2) * (-1 : ℂ) ^ ((p.2.erase p.1).filter (· < p.1)).card * v p.1 * η (p.2.erase p.1)
    · refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
        exact hp
      · intro p1 _ p2 _ h
        cases p1; cases p2; simp only [Sigma.mk.injEq] at h
        obtain ⟨rfl, h2⟩ := h; cases h2; rfl
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq
        exact ⟨⟨q.2, q.1⟩, by simp [hq], rfl⟩
      · intro p _; ring
    · exact (Finset.sum_sigma' (Finset.univ : Finset (Fin n))
        (fun j : Fin n => Finset.univ.filter (fun S : Finset (Fin n) => j ∈ S))
        (fun j S => star (ξ S) * (-1 : ℂ) ^ ((S.erase j).filter (· < j)).card * v j * η (S.erase j))).symm
  have h2 : (∑ J : Finset (Fin n),
        star (∑ j ∈ Jᶜ, (-1 : ℂ) ^ (J.filter (· < j)).card * star (v j) * ξ (insert j J)) * η J) =
      ∑ j : Fin n, ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin n) => j ∉ J),
        star (ξ (insert j J)) * (-1 : ℂ) ^ (J.filter (· < j)).card * v j * η J := by
    have hinner : ∀ J : Finset (Fin n),
        star (∑ j ∈ Jᶜ, (-1 : ℂ) ^ (J.filter (· < j)).card * star (v j) * ξ (insert j J)) * η J =
        ∑ j ∈ Jᶜ, star (ξ (insert j J)) * (-1 : ℂ) ^ (J.filter (· < j)).card * v j * η J := by
      intro J
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [star_mul, star_pow, star_neg, star_one, star_star]
      ring
    simp_rw [hinner]
    rw [Finset.sum_sigma']
    trans ∑ p ∈ (Finset.univ.sigma fun j : Fin n =>
        Finset.univ.filter (fun J : Finset (Fin n) => j ∉ J)),
        star (ξ (insert p.1 p.2)) * (-1 : ℂ) ^ (p.2.filter (· < p.1)).card * v p.1 * η p.2
    · refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_compl, Finset.mem_filter,
          true_and] at hp ⊢
        exact hp
      · intro p1 _ p2 _ h
        cases p1; cases p2; simp only [Sigma.mk.injEq] at h
        obtain ⟨rfl, h2⟩ := h; cases h2; rfl
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq
        exact ⟨⟨q.2, q.1⟩, by simp [hq], rfl⟩
      · intro p _; rfl
    · exact (Finset.sum_sigma' (Finset.univ : Finset (Fin n))
        (fun j : Fin n => Finset.univ.filter (fun J : Finset (Fin n) => j ∉ J))
        (fun j J => star (ξ (insert j J)) * (-1 : ℂ) ^ (J.filter (· < j)).card * v j * η J)).symm
  rw [h1, h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_bij (fun S _ => S.erase j) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact Finset.notMem_erase j S
  · intro S1 hS1 S2 hS2 h
    have hj1 : j ∈ S1 := (Finset.mem_filter.mp hS1).2
    have hj2 : j ∈ S2 := (Finset.mem_filter.mp hS2).2
    rw [← Finset.insert_erase hj1, ← Finset.insert_erase hj2, h]
  · intro J hJ
    have hjJ : j ∉ J := (Finset.mem_filter.mp hJ).2
    exact ⟨insert j J, by simp, Finset.erase_insert hjJ⟩
  · intro S hS
    have hjS : j ∈ S := (Finset.mem_filter.mp hS).2
    rw [Finset.insert_erase hjS]

private theorem contraction_le_normSq {n : ℕ} (v : Fin n → ℂ)
    (hv : ∑ j : Fin n, Complex.normSq (v j) = 1) (η : Finset (Fin n) → ℂ) :
    (∑ J : Finset (Fin n), Complex.normSq
      (∑ j ∈ Jᶜ, (-1 : ℂ) ^ (J.filter (· < j)).card * star (v j) * η (insert j J))) ≤
    ∑ S : Finset (Fin n), Complex.normSq (η S) := by
  let Tc : (Finset (Fin n) → ℂ) → (Finset (Fin n) → ℂ) := fun f J =>
    ∑ j ∈ Jᶜ, (-1 : ℂ) ^ (J.filter (· < j)).card * star (v j) * f (insert j J)
  let Tw : (Finset (Fin n) → ℂ) → (Finset (Fin n) → ℂ) := fun f K =>
    ∑ j ∈ K, (-1 : ℂ) ^ ((K.erase j).filter (· < j)).card * v j * f (K.erase j)
  have hadj1 : ∑ J : Finset (Fin n), star (Tc η J) * Tc η J =
      ∑ S : Finset (Fin n), star (η S) * Tw (Tc η) S := (adjoint_identity v η (Tc η)).symm
  have hadj2 : ∑ K : Finset (Fin n), star (Tw η K) * Tw η K =
      ∑ S : Finset (Fin n), star (η S) * Tc (Tw η) S := by
    have h := congrArg star (adjoint_identity v (Tw η) η)
    have hL : star (∑ S : Finset (Fin n), star (Tw η S) * Tw η S) =
        ∑ S : Finset (Fin n), star (Tw η S) * Tw η S := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun S _ => by rw [star_mul, star_star, mul_comm]
    have hR : star (∑ J : Finset (Fin n), star (Tc (Tw η) J) * η J) =
        ∑ J : Finset (Fin n), star (η J) * Tc (Tw η) J := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun J _ => by rw [star_mul, star_star]
    rw [← hL, ← hR]
    exact h
  have hvC : (∑ j : Fin n, (Complex.normSq (v j) : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum, hv, Complex.ofReal_one]
  have htot : (∑ J : Finset (Fin n), (Complex.normSq (Tc η J) : ℂ)) +
      (∑ K : Finset (Fin n), (Complex.normSq (Tw η K) : ℂ)) =
      ∑ S : Finset (Fin n), (Complex.normSq (η S) : ℂ) := by
    have hns : ∀ z : ℂ, (Complex.normSq z : ℂ) = star z * z := fun z => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    simp_rw [hns]
    rw [hadj1, hadj2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← mul_add, add_comm (Tw (Tc η) S), car_identity v η S, hvC, one_mul]
  have htotR : (∑ J : Finset (Fin n), Complex.normSq (Tc η J)) +
      (∑ K : Finset (Fin n), Complex.normSq (Tw η K)) =
      ∑ S : Finset (Fin n), Complex.normSq (η S) := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_add, Complex.ofReal_sum] using htot
  have hnn : 0 ≤ ∑ K : Finset (Fin n), Complex.normSq (Tw η K) :=
    Finset.sum_nonneg fun K _ => Complex.normSq_nonneg _
  linarith

private theorem orderEmbOfFin_succAbove_erase {n a : ℕ} (K : Finset (Fin n))
    (hK : K.card = a + 1) (c : Fin (a + 1)) :
    (K.orderEmbOfFin hK) ∘ c.succAbove =
      (K.erase (K.orderEmbOfFin hK c)).orderEmbOfFin
        (by rw [Finset.card_erase_of_mem (K.orderEmbOfFin_mem hK c), hK]; omega) := by
  let f : Fin a ↪o Fin n := (Fin.succAboveOrderEmb c).trans (K.orderEmbOfFin hK)
  have hf_mem : ∀ k : Fin a, f k ∈ K.erase (K.orderEmbOfFin hK c) := by
    intro k
    refine Finset.mem_erase.mpr ⟨?_, K.orderEmbOfFin_mem hK (c.succAbove k)⟩
    intro heq
    exact Fin.succAbove_ne c k ((K.orderEmbOfFin hK).injective heq)
  have huniq := Finset.orderEmbOfFin_unique (s := K.erase (K.orderEmbOfFin hK c))
    (h := by rw [Finset.card_erase_of_mem (K.orderEmbOfFin_mem hK c), hK]; omega)
    hf_mem f.strictMono
  exact huniq

private theorem orderEmbOfFin_filter_lt_card {n k : ℕ} (K : Finset (Fin n))
    (hK : K.card = k) (c : Fin k) :
    ((K.erase (K.orderEmbOfFin hK c)).filter (· < K.orderEmbOfFin hK c)).card = c.val := by
  have hfilt : (K.erase (K.orderEmbOfFin hK c)).filter (· < K.orderEmbOfFin hK c) =
      (Finset.univ.filter (· < c)).image (K.orderEmbOfFin hK) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hne, hxK⟩, hlt⟩
      have hmem : x ∈ Set.range (K.orderEmbOfFin hK) := by
        rw [Finset.range_orderEmbOfFin]; exact hxK
      rcases hmem with ⟨i, rfl⟩
      exact ⟨i, (K.orderEmbOfFin hK).lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      have hlt : K.orderEmbOfFin hK i < K.orderEmbOfFin hK c :=
        (K.orderEmbOfFin hK).lt_iff_lt.mpr hi
      exact ⟨⟨ne_of_lt hlt, K.orderEmbOfFin_mem hK i⟩, hlt⟩
  rw [hfilt, Finset.card_image_of_injective _ (K.orderEmbOfFin hK).injective]
  have hfin : (Finset.univ.filter (fun i : Fin k => i < c)).card = c.val := by
    have hset : Finset.univ.filter (fun i : Fin k => i < c) = Finset.Iio c := by
      ext i; simp
    rw [hset, Fin.card_Iio]
  exact hfin

private theorem laplace_wedge {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (I_A : Finset (Fin n)) (i₀ : Fin n) (hi₀ : i₀ ∉ I_A) (K : Finset (Fin n)) :
    (if hK : K.card = (insert i₀ I_A).card then
        (T.submatrix ((insert i₀ I_A).orderEmbOfFin rfl) (K.orderEmbOfFin hK)).det
      else 0) =
    (-1 : ℂ) ^ (I_A.filter (· < i₀)).card *
      ∑ j ∈ K, (-1 : ℂ) ^ ((K.erase j).filter (· < j)).card * T i₀ j *
        (if hKj : (K.erase j).card = I_A.card then
          (T.submatrix (I_A.orderEmbOfFin rfl) ((K.erase j).orderEmbOfFin hKj)).det
        else 0) := by
  have hcardI : (insert i₀ I_A).card = I_A.card + 1 := Finset.card_insert_of_notMem hi₀
  by_cases hK : K.card = (insert i₀ I_A).card
  · rw [dif_pos hK]
    have hK' : K.card = I_A.card + 1 := hK.trans hcardI
    have hi0mem : i₀ ∈ Set.range ((insert i₀ I_A).orderEmbOfFin hcardI) := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self i₀ I_A
    rcases hi0mem with ⟨r₀, hr₀⟩
    have hdet_eq : (T.submatrix ((insert i₀ I_A).orderEmbOfFin rfl) (K.orderEmbOfFin hK)).det =
        (T.submatrix ((insert i₀ I_A).orderEmbOfFin hcardI) (K.orderEmbOfFin hK')).det := by
      let e : Fin (insert i₀ I_A).card ≃ Fin (I_A.card + 1) := finCongr hcardI
      rw [← Matrix.det_reindex_self e]
      congr 1
    rw [hdet_eq, Matrix.det_succ_row _ r₀]
    have hr0_val : r₀.val = (I_A.filter (· < i₀)).card := by
      have h := orderEmbOfFin_filter_lt_card (insert i₀ I_A) hcardI r₀
      rw [hr₀, Finset.erase_insert hi₀] at h
      exact h.symm
    have hrow_emb : ((insert i₀ I_A).orderEmbOfFin hcardI) ∘ r₀.succAbove = I_A.orderEmbOfFin rfl := by
      have h := orderEmbOfFin_succAbove_erase (insert i₀ I_A) hcardI r₀
      simp only [hr₀, Finset.erase_insert hi₀] at h
      exact h
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun j hj => ?_) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · -- Map j ∈ K to its Fin (I_A.card + 1) index
      exact Classical.choose (show ∃ c, K.orderEmbOfFin hK' c = j by
        have : j ∈ Set.range (K.orderEmbOfFin hK') := by rw [Finset.range_orderEmbOfFin]; exact hj
        exact this)
    · intro j1 hj1 j2 hj2 heq
      have h1 := Classical.choose_spec (show ∃ c, K.orderEmbOfFin hK' c = j1 by
        have : j1 ∈ Set.range (K.orderEmbOfFin hK') := by rw [Finset.range_orderEmbOfFin]; exact hj1
        exact this)
      have h2 := Classical.choose_spec (show ∃ c, K.orderEmbOfFin hK' c = j2 by
        have : j2 ∈ Set.range (K.orderEmbOfFin hK') := by rw [Finset.range_orderEmbOfFin]; exact hj2
        exact this)
      rw [← h1, ← h2, heq]
    · intro c _
      refine ⟨K.orderEmbOfFin hK' c, K.orderEmbOfFin_mem hK' c, ?_⟩
      apply (K.orderEmbOfFin hK').injective
      exact Classical.choose_spec (show ∃ c', K.orderEmbOfFin hK' c' = K.orderEmbOfFin hK' c from ⟨c, rfl⟩)
    · intro j hj
      set c := Classical.choose (show ∃ c, K.orderEmbOfFin hK' c = j by
        have : j ∈ Set.range (K.orderEmbOfFin hK') := by rw [Finset.range_orderEmbOfFin]; exact hj
        exact this)
      have hc : K.orderEmbOfFin hK' c = j := Classical.choose_spec (show ∃ c, K.orderEmbOfFin hK' c = j by
        have : j ∈ Set.range (K.orderEmbOfFin hK') := by rw [Finset.range_orderEmbOfFin]; exact hj
        exact this)
      have hKj : (K.erase j).card = I_A.card := by
        rw [Finset.card_erase_of_mem hj, hK']; omega
      rw [dif_pos hKj]
      have hc_val : ((K.erase j).filter (· < j)).card = c.val := by
        rw [← hc]
        exact orderEmbOfFin_filter_lt_card K hK' c
      have hcol_emb : (K.orderEmbOfFin hK') ∘ c.succAbove = (K.erase j).orderEmbOfFin hKj := by
        have h := orderEmbOfFin_succAbove_erase K hK' c
        simp only [hc] at h
        exact h
      have hsub : (T.submatrix ((insert i₀ I_A).orderEmbOfFin hcardI) (K.orderEmbOfFin hK')).submatrix
          r₀.succAbove c.succAbove =
          T.submatrix (I_A.orderEmbOfFin rfl) ((K.erase j).orderEmbOfFin hKj) := by
        ext r k
        simp only [Matrix.submatrix_apply]
        have hr' := congrFun hrow_emb r
        have hk' := congrFun hcol_emb k
        exact congrArg₂ T hr' hk'
      rw [hsub, Matrix.submatrix_apply, hr₀, hc, ← hr0_val, hc_val, pow_add]
      ring
  · rw [dif_neg hK]
    symm
    rw [mul_eq_zero]
    right
    refine Finset.sum_eq_zero fun j hj => ?_
    have hKj : (K.erase j).card ≠ I_A.card := by
      rw [Finset.card_erase_of_mem hj]
      have hpos : 0 < K.card := Finset.card_pos.mpr ⟨j, hj⟩
      omega
    rw [dif_neg hKj, mul_zero]

private theorem contraction_orthog_zero {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (I_A : Finset (Fin n)) (i₀ : Fin n)
    (horth : ∀ i ∈ I_A, ∑ j : Fin n, T i j * star (T i₀ j) = 0)
    (J : Finset (Fin n)) :
    (∑ j ∈ Jᶜ, (-1 : ℂ) ^ (J.filter (· < j)).card * star (T i₀ j) *
      (if hJ : (insert j J).card = I_A.card then
        (T.submatrix (I_A.orderEmbOfFin rfl) ((insert j J).orderEmbOfFin hJ)).det
      else 0)) = 0 := by
  by_cases hcard : J.card + 1 = I_A.card
  · have hIcard : I_A.card = J.card + 1 := hcard.symm
    let B : Fin n → Matrix (Fin (J.card + 1)) (Fin (J.card + 1)) ℂ := fun j =>
      Matrix.of fun r c =>
        Fin.cases (T (I_A.orderEmbOfFin hIcard r) j)
          (fun k => T (I_A.orderEmbOfFin hIcard r) (J.orderEmbOfFin rfl k)) c
    have hB_in : ∀ j ∈ J, (B j).det = 0 := by
      intro j hj
      have hmem : j ∈ Set.range (J.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hj
      rcases hmem with ⟨k, hk⟩
      refine Matrix.det_zero_of_column_eq (i := 0) (j := k.succ) (Fin.succ_ne_zero k).symm ?_
      intro r
      simp [B, hk]
    have hB_out : ∀ (j : Fin n) (hj : j ∈ Jᶜ),
        (-1 : ℂ) ^ (J.filter (· < j)).card *
          (T.submatrix (I_A.orderEmbOfFin rfl)
            ((insert j J).orderEmbOfFin (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hj)]; exact hcard))).det =
        (B j).det := by
      intro j hj
      have hjJ : j ∉ J := Finset.mem_compl.mp hj
      have hJins : (insert j J).card = J.card + 1 := Finset.card_insert_of_notMem hjJ
      have hJinsI : (insert j J).card = I_A.card := hJins.trans hcard
      have hdet_eq :
          (T.submatrix (I_A.orderEmbOfFin rfl) ((insert j J).orderEmbOfFin hJinsI)).det =
          (T.submatrix (I_A.orderEmbOfFin hIcard) ((insert j J).orderEmbOfFin hJins)).det := by
        let e : Fin I_A.card ≃ Fin (J.card + 1) := finCongr hIcard
        rw [← Matrix.det_reindex_self e]
        congr 1
      rw [hdet_eq]
      have hjmem : j ∈ Set.range ((insert j J).orderEmbOfFin hJins) := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self j J
      rcases hjmem with ⟨c₀, hc₀⟩
      have hc0_val : c₀.val = (J.filter (· < j)).card := by
        have h := orderEmbOfFin_filter_lt_card (insert j J) hJins c₀
        rw [hc₀, Finset.erase_insert hjJ] at h
        exact h.symm
      have hcol_emb : ((insert j J).orderEmbOfFin hJins) ∘ c₀.succAbove = J.orderEmbOfFin rfl := by
        have h := orderEmbOfFin_succAbove_erase (insert j J) hJins c₀
        simp only [hc₀, Finset.erase_insert hjJ] at h
        exact h
      rw [Matrix.det_succ_column _ c₀, Matrix.det_succ_column (B j) 0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hsub : (T.submatrix (I_A.orderEmbOfFin hIcard) ((insert j J).orderEmbOfFin hJins)).submatrix
          r.succAbove c₀.succAbove =
          (B j).submatrix r.succAbove (0 : Fin (J.card + 1)).succAbove := by
        ext r' k
        simp only [Matrix.submatrix_apply, B, Matrix.of_apply, Fin.succAbove_zero, Fin.cases_succ]
        exact congrArg (T (I_A.orderEmbOfFin hIcard (r.succAbove r'))) (congrFun hcol_emb k)
      rw [hsub]
      simp only [Matrix.submatrix_apply, hc₀, B, Matrix.of_apply, Fin.cases_zero, Fin.val_zero,
        add_zero, ← hc0_val]
      have hsq : (-1 : ℂ) ^ (c₀ : ℕ) * (-1 : ℂ) ^ ((r : ℕ) + (c₀ : ℕ)) = (-1 : ℂ) ^ (r : ℕ) := by
        rw [pow_add]
        have h2 : (-1 : ℂ) ^ (c₀ : ℕ) * (-1 : ℂ) ^ (c₀ : ℕ) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc (-1 : ℂ) ^ (c₀ : ℕ) * ((-1 : ℂ) ^ (r : ℕ) * (-1 : ℂ) ^ (c₀ : ℕ))
            = ((-1 : ℂ) ^ (c₀ : ℕ) * (-1 : ℂ) ^ (c₀ : ℕ)) * (-1 : ℂ) ^ (r : ℕ) := by ring
          _ = (-1 : ℂ) ^ (r : ℕ) := by rw [h2, one_mul]
      calc (-1 : ℂ) ^ (c₀ : ℕ) *
              ((-1 : ℂ) ^ ((r : ℕ) + (c₀ : ℕ)) * T (I_A.orderEmbOfFin hIcard r) j *
                ((B j).submatrix r.succAbove (0 : Fin (J.card + 1)).succAbove).det)
          = ((-1 : ℂ) ^ (c₀ : ℕ) * (-1 : ℂ) ^ ((r : ℕ) + (c₀ : ℕ))) *
              T (I_A.orderEmbOfFin hIcard r) j *
              ((B j).submatrix r.succAbove (0 : Fin (J.card + 1)).succAbove).det := by ring
        _ = (-1 : ℂ) ^ (r : ℕ) * T (I_A.orderEmbOfFin hIcard r) j *
              ((B j).submatrix r.succAbove (0 : Fin (J.card + 1)).succAbove).det := by rw [hsq]
    have hsum_eq :
        (∑ j ∈ Jᶜ, (-1 : ℂ) ^ (J.filter (· < j)).card * star (T i₀ j) *
          (if hJ : (insert j J).card = I_A.card then
            (T.submatrix (I_A.orderEmbOfFin rfl) ((insert j J).orderEmbOfFin hJ)).det
          else 0)) =
        ∑ j : Fin n, star (T i₀ j) * (B j).det := by
      rw [← Finset.sum_add_sum_compl J]
      have hJ0 : ∑ j ∈ J, star (T i₀ j) * (B j).det = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [hB_in j hj, mul_zero]
      rw [hJ0, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjJ : j ∉ J := Finset.mem_compl.mp hj
      have hJins : (insert j J).card = I_A.card := by
        rw [Finset.card_insert_of_notMem hjJ]; exact hcard
      rw [dif_pos hJins]
      calc (-1 : ℂ) ^ (J.filter (· < j)).card * star (T i₀ j) *
              (T.submatrix (I_A.orderEmbOfFin rfl) ((insert j J).orderEmbOfFin hJins)).det
          = star (T i₀ j) * ((-1 : ℂ) ^ (J.filter (· < j)).card *
              (T.submatrix (I_A.orderEmbOfFin rfl) ((insert j J).orderEmbOfFin hJins)).det) := by ring
        _ = star (T i₀ j) * (B j).det := by rw [hB_out j hj]
    rw [hsum_eq]
    have hexpand : ∀ j : Fin n, star (T i₀ j) * (B j).det =
        ∑ r : Fin (J.card + 1),
          (-1 : ℂ) ^ (r : ℕ) *
            ((T.submatrix (I_A.orderEmbOfFin hIcard) (J.orderEmbOfFin rfl)).submatrix
              r.succAbove id).det *
            (T (I_A.orderEmbOfFin hIcard r) j * star (T i₀ j)) := by
      intro j
      rw [Matrix.det_succ_column (B j) 0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hsub : (B j).submatrix r.succAbove (0 : Fin (J.card + 1)).succAbove =
          (T.submatrix (I_A.orderEmbOfFin hIcard) (J.orderEmbOfFin rfl)).submatrix r.succAbove id := by
        ext r' k
        simp [B]
      rw [hsub]
      simp only [B, Matrix.of_apply, Fin.cases_zero, Fin.val_zero, add_zero]
      ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [← Finset.mul_sum, horth (I_A.orderEmbOfFin hIcard r) (I_A.orderEmbOfFin_mem hIcard r),
      mul_zero]
  · refine Finset.sum_eq_zero fun j hj => ?_
    have hjJ : j ∉ J := Finset.mem_compl.mp hj
    have hne : (insert j J).card ≠ I_A.card := by
      rw [Finset.card_insert_of_notMem hjJ]; exact hcard
    rw [dif_neg hne, mul_zero]

private theorem marginal_domination {n : ℕ} (W : Matrix.unitaryGroup (Fin n) ℂ)
    (I_A : Finset (Fin n)) (i₀ : Fin n) (hi₀ : i₀ ∉ I_A)
    (F : Finset (Finset (Fin n))) (hF : F ⊆ Finset.powersetCard I_A.card Finset.univ) :
    (∑ J ∈ F,
      Complex.normSq
        (if hJ : J.card = I_A.card then
          ((W : Matrix (Fin n) (Fin n) ℂ).submatrix
            (I_A.orderEmbOfFin rfl) (J.orderEmbOfFin hJ)).det
        else 0)) ≤
    ∑ K ∈ (Finset.powersetCard (I_A.card + 1) Finset.univ).filter
        (fun K => ∃ J ∈ F, J ⊆ K),
      Complex.normSq
        (if hK : K.card = (insert i₀ I_A).card then
          ((W : Matrix (Fin n) (Fin n) ℂ).submatrix
            ((insert i₀ I_A).orderEmbOfFin rfl) (K.orderEmbOfFin hK)).det
        else 0) := by
  let T : Matrix (Fin n) (Fin n) ℂ := W
  have hT : T * star T = 1 := Unitary.coe_mul_star_self W
  let v : Fin n → ℂ := fun j => T i₀ j
  have hv : ∑ j : Fin n, Complex.normSq (v j) = 1 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.ofReal_one, ← Complex.mul_conj]
    have h := congrFun (congrFun hT i₀) i₀
    simpa only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def, Matrix.one_apply_eq] using h
  have horth : ∀ i ∈ I_A, ∑ j : Fin n, T i j * star (T i₀ j) = 0 := by
    intro i hi
    have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
    have h := congrFun (congrFun hT i) i₀
    simpa only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_ne hne] using h
  let ω : Finset (Fin n) → ℂ := fun J =>
    if hJ : J.card = I_A.card then
      (T.submatrix (I_A.orderEmbOfFin rfl) (J.orderEmbOfFin hJ)).det
    else 0
  let ω' : Finset (Fin n) → ℂ := fun K =>
    if hK : K.card = (insert i₀ I_A).card then
      (T.submatrix ((insert i₀ I_A).orderEmbOfFin rfl) (K.orderEmbOfFin hK)).det
    else 0
  let G : Finset (Finset (Fin n)) :=
    (Finset.powersetCard (I_A.card + 1) Finset.univ).filter (fun K => ∃ J ∈ F, J ⊆ K)
  let η : Finset (Fin n) → ℂ := fun K => if K ∈ G then ω' K else 0
  have hTc_eq : ∀ J ∈ F,
      (∑ j ∈ Jᶜ, (-1 : ℂ) ^ (J.filter (· < j)).card * star (v j) * η (insert j J)) =
        (-1 : ℂ) ^ (I_A.filter (· < i₀)).card * ω J := by
    intro J hJF
    have hJcard : J.card = I_A.card := (Finset.mem_powersetCard.mp (hF hJF)).2
    have h1 : (∑ j ∈ Jᶜ, (-1 : ℂ) ^ (J.filter (· < j)).card * star (v j) * η (insert j J)) =
        ∑ j ∈ Jᶜ, (-1 : ℂ) ^ (J.filter (· < j)).card * star (v j) * ω' (insert j J) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjJ : j ∉ J := Finset.mem_compl.mp hj
      have hinsG : insert j J ∈ G := by
        simp only [G, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        exact ⟨by rw [Finset.card_insert_of_notMem hjJ, hJcard], ⟨J, hJF, Finset.subset_insert j J⟩⟩
      simp [η, hinsG]
    rw [h1]
    have h2 : (∑ j ∈ Jᶜ, (-1 : ℂ) ^ (J.filter (· < j)).card * star (v j) * ω' (insert j J)) =
        (-1 : ℂ) ^ (I_A.filter (· < i₀)).card *
          ∑ j ∈ Jᶜ, (-1 : ℂ) ^ (J.filter (· < j)).card * star (v j) *
            ∑ j₂ ∈ insert j J,
              (-1 : ℂ) ^ (((insert j J).erase j₂).filter (· < j₂)).card * v j₂ *
                ω ((insert j J).erase j₂) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hlap := laplace_wedge T I_A i₀ hi₀ (insert j J)
      change (-1 : ℂ) ^ (J.filter (· < j)).card * star (v j) * ω' (insert j J) = _
      rw [show ω' (insert j J) = _ from hlap]
      ring
    rw [h2]
    congr 1
    have hcar := car_identity v ω J
    have hvC : (∑ j : Fin n, (Complex.normSq (v j) : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum, hv, Complex.ofReal_one]
    have horth_term :
        (∑ j₂ ∈ J, (-1 : ℂ) ^ ((J.erase j₂).filter (· < j₂)).card * v j₂ *
          ∑ j₁ ∈ (J.erase j₂)ᶜ,
            (-1 : ℂ) ^ ((J.erase j₂).filter (· < j₁)).card * star (v j₁) *
              ω (insert j₁ (J.erase j₂))) = 0 := by
      refine Finset.sum_eq_zero fun j₂ _ => ?_
      have h0 := contraction_orthog_zero T I_A i₀ horth (J.erase j₂)
      change (-1 : ℂ) ^ ((J.erase j₂).filter (· < j₂)).card * v j₂ * _ = 0
      rw [h0, mul_zero]
    rw [horth_term, add_zero, hvC, one_mul] at hcar
    exact hcar
  calc ∑ J ∈ F, Complex.normSq (ω J)
      = ∑ J ∈ F, Complex.normSq
          (∑ j ∈ Jᶜ, (-1 : ℂ) ^ (J.filter (· < j)).card * star (v j) * η (insert j J)) := by
        refine Finset.sum_congr rfl fun J hJF => ?_
        rw [hTc_eq J hJF, map_mul, map_pow, Complex.normSq_neg, Complex.normSq_one,
          one_pow, one_mul]
    _ ≤ ∑ J : Finset (Fin n), Complex.normSq
          (∑ j ∈ Jᶜ, (-1 : ℂ) ^ (J.filter (· < j)).card * star (v j) * η (insert j J)) := by
        exact Finset.sum_le_univ_sum_of_nonneg fun J => Complex.normSq_nonneg _
    _ ≤ ∑ K : Finset (Fin n), Complex.normSq (η K) := contraction_le_normSq v hv η
    _ = ∑ K ∈ G, Complex.normSq (ω' K) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ G)]
        have h0 : ∑ K ∈ Finset.univ.filter (fun K => K ∉ G), Complex.normSq (η K) = 0 := by
          refine Finset.sum_eq_zero fun K hK => ?_
          simp [η, (Finset.mem_filter.mp hK).2]
        rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
        refine Finset.sum_congr rfl fun K hK => by simp [η, hK]

/-! ## Part 4: Layer-Cake Abel Sum + Hahn–Banach `(a, b, 1)` Theorem -/

private theorem layer_cake_nonneg {n a : ℕ}
    (μ₀ μ₁ : Finset (Fin n) → ℝ)
    (hμ₁_nn : ∀ K ∈ Finset.powersetCard (a + 1) Finset.univ, 0 ≤ μ₁ K)
    (hdom : ∀ F ⊆ Finset.powersetCard a Finset.univ,
      (∑ J ∈ F, μ₀ J) ≤
        ∑ K ∈ (Finset.powersetCard (a + 1) Finset.univ).filter (fun K => ∃ J ∈ F, J ⊆ K),
          μ₁ K) :
    ∀ (m : ℕ) (h u : Finset (Fin n) → ℝ),
      ((Finset.powersetCard a Finset.univ).filter (fun J => 0 < h J)).card ≤ m →
      (∀ J ∈ Finset.powersetCard a Finset.univ, 0 ≤ h J) →
      (∀ K ∈ Finset.powersetCard (a + 1) Finset.univ, 0 ≤ u K) →
      (∀ J ∈ Finset.powersetCard a Finset.univ,
        ∀ K ∈ Finset.powersetCard (a + 1) Finset.univ, J ⊆ K → h J ≤ u K) →
      (∑ J ∈ Finset.powersetCard a Finset.univ, μ₀ J * h J) ≤
        ∑ K ∈ Finset.powersetCard (a + 1) Finset.univ, μ₁ K * u K := by
  intro m
  induction m with
  | zero =>
    intro h u hm hh hu _
    have hFempty : (Finset.powersetCard a Finset.univ).filter (fun J => 0 < h J) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hm)
    have hzero : ∑ J ∈ Finset.powersetCard a Finset.univ, μ₀ J * h J = 0 := by
      refine Finset.sum_eq_zero fun J hJ => ?_
      have hle : h J ≤ 0 := by
        by_contra hpos
        push Not at hpos
        have : J ∈ (Finset.powersetCard a Finset.univ).filter (fun J => 0 < h J) :=
          Finset.mem_filter.mpr ⟨hJ, hpos⟩
        rw [hFempty] at this
        exact Finset.notMem_empty J this
      have heq : h J = 0 := le_antisymm hle (hh J hJ)
      rw [heq, mul_zero]
    rw [hzero]
    exact Finset.sum_nonneg fun K hK => mul_nonneg (hμ₁_nn K hK) (hu K hK)
  | succ m ih =>
    intro h u hm hh hu hle
    let S₀ := Finset.powersetCard a (Finset.univ : Finset (Fin n))
    let S₁ := Finset.powersetCard (a + 1) (Finset.univ : Finset (Fin n))
    let F := S₀.filter (fun J => 0 < h J)
    by_cases hFne : F.Nonempty
    · let G := S₁.filter (fun K => ∃ J ∈ F, J ⊆ K)
      have hvals_ne : (F.image h).Nonempty := hFne.image h
      let δ : ℝ := (F.image h).min' hvals_ne
      have hδ_mem : δ ∈ F.image h := Finset.min'_mem (F.image h) hvals_ne
      rcases Finset.mem_image.mp hδ_mem with ⟨Jstar, hJstarF, hJstar_eq⟩
      have hδ_pos : 0 < δ := by
        rw [← hJstar_eq]
        exact (Finset.mem_filter.mp hJstarF).2
      have hδ_le : ∀ J ∈ F, δ ≤ h J := fun J hJF =>
        Finset.min'_le (F.image h) (h J) (Finset.mem_image_of_mem h hJF)
      let h' : Finset (Fin n) → ℝ := fun J => if J ∈ F then h J - δ else 0
      let u' : Finset (Fin n) → ℝ := fun K => if K ∈ G then u K - δ else u K
      have hh'_nn : ∀ J ∈ S₀, 0 ≤ h' J := by
        intro J _
        dsimp only [h']
        split_ifs with hJF
        · linarith [hδ_le J hJF]
        · exact le_rfl
      have hu'_nn : ∀ K ∈ S₁, 0 ≤ u' K := by
        intro K hK
        dsimp only [u']
        split_ifs with hKG
        · rcases (Finset.mem_filter.mp hKG).2 with ⟨J1, hJ1F, hJ1K⟩
          have hJ1S0 : J1 ∈ S₀ := (Finset.mem_filter.mp hJ1F).1
          linarith [hδ_le J1 hJ1F, hle J1 hJ1S0 K hK hJ1K]
        · exact hu K hK
      have hle' : ∀ J ∈ S₀, ∀ K ∈ S₁, J ⊆ K → h' J ≤ u' K := by
        intro J hJ K hK hJK
        dsimp only [h', u']
        by_cases hJF : J ∈ F
        · have hKG : K ∈ G := Finset.mem_filter.mpr ⟨hK, ⟨J, hJF, hJK⟩⟩
          rw [if_pos hJF, if_pos hKG]
          linarith [hle J hJ K hK hJK]
        · rw [if_neg hJF]
          split_ifs with hKG
          · rcases (Finset.mem_filter.mp hKG).2 with ⟨J1, hJ1F, hJ1K⟩
            have hJ1S0 : J1 ∈ S₀ := (Finset.mem_filter.mp hJ1F).1
            linarith [hδ_le J1 hJ1F, hle J1 hJ1S0 K hK hJ1K]
          · exact hu K hK
      have hF'_ssub : S₀.filter (fun J => 0 < h' J) ⊂ F := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro J hJ
          have hpos : 0 < h' J := (Finset.mem_filter.mp hJ).2
          by_contra hnot
          simp [h', hnot] at hpos
        · intro heq
          have hmem : Jstar ∈ S₀.filter (fun J => 0 < h' J) := heq ▸ hJstarF
          have hpos : 0 < h' Jstar := (Finset.mem_filter.mp hmem).2
          simp [h', hJstarF, hJstar_eq] at hpos
      have hm' : (S₀.filter (fun J => 0 < h' J)).card ≤ m := by
        have hlt : (S₀.filter (fun J => 0 < h' J)).card < F.card := Finset.card_lt_card hF'_ssub
        have hFle : F.card ≤ m + 1 := hm
        omega
      have hih := ih h' u' hm' hh'_nn hu'_nn hle'
      have hstep : δ * (∑ J ∈ F, μ₀ J) ≤ δ * (∑ K ∈ G, μ₁ K) :=
        mul_le_mul_of_nonneg_left (hdom F (Finset.filter_subset _ S₀)) hδ_pos.le
      have hsum0 : ∑ J ∈ S₀, μ₀ J * h J =
          (∑ J ∈ S₀, μ₀ J * h' J) + δ * ∑ J ∈ F, μ₀ J := by
        rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not S₀ (· ∈ F)]
        have hsum0' : ∑ J ∈ S₀, μ₀ J * h' J =
            (∑ J ∈ S₀.filter (· ∈ F), μ₀ J * h' J) +
            (∑ J ∈ S₀.filter (fun J => J ∉ F), μ₀ J * h' J) :=
          (Finset.sum_filter_add_sum_filter_not S₀ (· ∈ F) _).symm
        rw [hsum0']
        have hFself : S₀.filter (· ∈ F) = F := by
          ext J; simp only [Finset.mem_filter, F]; tauto
        have hnot0 : ∑ J ∈ S₀.filter (fun J => J ∉ F), μ₀ J * h J = 0 := by
          refine Finset.sum_eq_zero fun J hJ => ?_
          rcases Finset.mem_filter.mp hJ with ⟨hJS0, hJnotF⟩
          have hle0 : h J ≤ 0 := by
            by_contra hp; push Not at hp
            exact hJnotF (Finset.mem_filter.mpr ⟨hJS0, hp⟩)
          rw [le_antisymm hle0 (hh J hJS0), mul_zero]
        have hnot0' : ∑ J ∈ S₀.filter (fun J => J ∉ F), μ₀ J * h' J = 0 := by
          refine Finset.sum_eq_zero fun J hJ => ?_
          simp [h', (Finset.mem_filter.mp hJ).2]
        rw [hFself, hnot0, hnot0', add_zero, add_zero, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun J hJF => ?_
        simp only [h', if_pos hJF]
        ring
      have hsum1 : ∑ K ∈ S₁, μ₁ K * u K =
          (∑ K ∈ S₁, μ₁ K * u' K) + δ * ∑ K ∈ G, μ₁ K := by
        rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not S₁ (· ∈ G)]
        have hsum1' : ∑ K ∈ S₁, μ₁ K * u' K =
            (∑ K ∈ S₁.filter (· ∈ G), μ₁ K * u' K) +
            (∑ K ∈ S₁.filter (fun K => K ∉ G), μ₁ K * u' K) :=
          (Finset.sum_filter_add_sum_filter_not S₁ (· ∈ G) _).symm
        rw [hsum1']
        have hGself : S₁.filter (· ∈ G) = G := by
          ext K; simp only [Finset.mem_filter, G]; tauto
        have hnot_eq : ∑ K ∈ S₁.filter (fun K => K ∉ G), μ₁ K * u' K =
            ∑ K ∈ S₁.filter (fun K => K ∉ G), μ₁ K * u K := by
          refine Finset.sum_congr rfl fun K hK => ?_
          simp [u', (Finset.mem_filter.mp hK).2]
        rw [hGself, hnot_eq]
        have hin : ∑ K ∈ G, μ₁ K * u K =
            (∑ K ∈ G, μ₁ K * u' K) + ∑ K ∈ G, δ * μ₁ K := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun K hKG => ?_
          simp only [u', if_pos hKG]
          ring
        linarith
      linarith
    · have hFempty : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hFne
      have hzero : ∑ J ∈ S₀, μ₀ J * h J = 0 := by
        refine Finset.sum_eq_zero fun J hJ => ?_
        have hle0 : h J ≤ 0 := by
          by_contra hp; push Not at hp
          have : J ∈ F := Finset.mem_filter.mpr ⟨hJ, hp⟩
          rw [hFempty] at this
          exact Finset.notMem_empty J this
        rw [le_antisymm hle0 (hh J hJ), mul_zero]
      rw [hzero]
      exact Finset.sum_nonneg fun K hK => mul_nonneg (hμ₁_nn K hK) (hu K hK)

private theorem layer_cake {n a : ℕ} (ha : a + 1 ≤ n)
    (μ₀ μ₁ : Finset (Fin n) → ℝ)
    (hμ₁_nn : ∀ K ∈ Finset.powersetCard (a + 1) Finset.univ, 0 ≤ μ₁ K)
    (hμ₀_sum : ∑ J ∈ Finset.powersetCard a Finset.univ, μ₀ J = 1)
    (hμ₁_sum : ∑ K ∈ Finset.powersetCard (a + 1) Finset.univ, μ₁ K = 1)
    (hdom : ∀ F ⊆ Finset.powersetCard a Finset.univ,
      (∑ J ∈ F, μ₀ J) ≤
        ∑ K ∈ (Finset.powersetCard (a + 1) Finset.univ).filter (fun K => ∃ J ∈ F, J ⊆ K),
          μ₁ K)
    (h u : Finset (Fin n) → ℝ)
    (hle : ∀ J ∈ Finset.powersetCard a Finset.univ,
      ∀ K ∈ Finset.powersetCard (a + 1) Finset.univ, J ⊆ K → h J ≤ u K) :
    (∑ J ∈ Finset.powersetCard a Finset.univ, μ₀ J * h J) ≤
      ∑ K ∈ Finset.powersetCard (a + 1) Finset.univ, μ₁ K * u K := by
  let S₀ := Finset.powersetCard a (Finset.univ : Finset (Fin n))
  let S₁ := Finset.powersetCard (a + 1) (Finset.univ : Finset (Fin n))
  have hS0_ne : S₀.Nonempty := by
    have hcard : 0 < S₀.card := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact Nat.choose_pos (by omega)
    exact Finset.card_pos.mp hcard
  let c : ℝ := (S₀.image h).min' (hS0_ne.image h)
  have hc_le : ∀ J ∈ S₀, c ≤ h J := fun J hJ =>
    Finset.min'_le (S₀.image h) (h J) (Finset.mem_image_of_mem h hJ)
  have h0_nn : ∀ J ∈ S₀, 0 ≤ h J - c := fun J hJ => sub_nonneg.mpr (hc_le J hJ)
  have h1_nn : ∀ K ∈ S₁, 0 ≤ u K - c := by
    intro K hK
    have hKcard : K.card = a + 1 := (Finset.mem_powersetCard.mp hK).2
    have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
    rcases hKne with ⟨x, hx⟩
    have hJ : K.erase x ∈ S₀ := by
      simp only [S₀, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      rw [Finset.card_erase_of_mem hx, hKcard]; omega
    linarith [hc_le (K.erase x) hJ, hle (K.erase x) hJ K hK (Finset.erase_subset x K)]
  have hle_shift : ∀ J ∈ S₀, ∀ K ∈ S₁, J ⊆ K → h J - c ≤ u K - c := by
    intro J hJ K hK hJK
    linarith [hle J hJ K hK hJK]
  have hmain := layer_cake_nonneg μ₀ μ₁ hμ₁_nn hdom S₀.card
    (fun J => h J - c) (fun K => u K - c)
    (Finset.card_filter_le _ _) h0_nn h1_nn hle_shift
  have hL : ∑ J ∈ S₀, μ₀ J * (h J - c) = (∑ J ∈ S₀, μ₀ J * h J) - c := by
    simp_rw [S₀, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ₀_sum, one_mul]
  have hR : ∑ K ∈ S₁, μ₁ K * (u K - c) = (∑ K ∈ S₁, μ₁ K * u K) - c := by
    simp_rw [S₁, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ₁_sum, one_mul]
  linarith

private theorem exists_perm_image_nested {n : ℕ} (I_A : Finset (Fin n)) (i₀ : Fin n) (hi₀ : i₀ ∉ I_A)
    (J K : Finset (Fin n)) (hJ : J.card = I_A.card) (hK : K.card = I_A.card + 1) (hJK : J ⊆ K) :
    ∃ σ : Equiv.Perm (Fin n), I_A.image σ = J ∧ (insert i₀ I_A).image σ = K := by
  have hdiff_card : (K \ J).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hJK, hK, hJ]; omega
  rcases Finset.card_eq_one.mp hdiff_card with ⟨j₀, hj₀eq⟩
  have hj₀K : j₀ ∈ K := by
    have : j₀ ∈ K \ J := by rw [hj₀eq]; exact Finset.mem_singleton_self j₀
    exact (Finset.mem_sdiff.mp this).1
  have hj₀J : j₀ ∉ J := by
    have : j₀ ∈ K \ J := by rw [hj₀eq]; exact Finset.mem_singleton_self j₀
    exact (Finset.mem_sdiff.mp this).2
  have hKeq : K = insert j₀ J := by
    ext x
    by_cases hxJ : x ∈ J
    · simp [hxJ, hJK hxJ]
    · constructor
      · intro hxK
        have : x ∈ K \ J := Finset.mem_sdiff.mpr ⟨hxK, hxJ⟩
        rw [hj₀eq, Finset.mem_singleton] at this
        simp [this]
      · intro hx
        rcases Finset.mem_insert.mp hx with rfl | h
        · exact hj₀K
        · exact (hxJ h).elim
  have hcard_I : Fintype.card {x : Fin n // x ∈ I_A} = Fintype.card {x : Fin n // x ∈ J} := by
    simp [Fintype.card_coe, hJ]
  have hcard_Ic : Fintype.card {x : Fin n // x ∈ (insert i₀ I_A)ᶜ} =
      Fintype.card {x : Fin n // x ∈ Kᶜ} := by
    simp only [Fintype.card_coe, Finset.card_compl, Finset.card_insert_of_notMem hi₀, hK]
  let eA : {x : Fin n // x ∈ I_A} ≃ {x : Fin n // x ∈ J} := Fintype.equivOfCardEq hcard_I
  let eB : {x : Fin n // x ∈ (insert i₀ I_A)ᶜ} ≃ {x : Fin n // x ∈ Kᶜ} :=
    Fintype.equivOfCardEq hcard_Ic
  let e1 : Fin n ≃ ({x : Fin n // x ∈ I_A} ⊕ Unit) ⊕ {x : Fin n // x ∈ (insert i₀ I_A)ᶜ} :=
    (Equiv.sumCompl (· ∈ insert i₀ I_A)).symm.trans
      (Equiv.sumCongr
        ((Equiv.sumCompl (fun x : {y : Fin n // y ∈ insert i₀ I_A} => x.1 ∈ I_A)).symm.trans
          (Equiv.sumCongr
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun x => ⟨⟨x.1, Finset.mem_insert_of_mem x.2⟩, x.2⟩
              left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl }
            { toFun := fun _ => ()
              invFun := fun _ => ⟨⟨i₀, Finset.mem_insert_self i₀ I_A⟩, hi₀⟩
              left_inv := fun ⟨⟨x, hx⟩, hnot⟩ => by
                rcases Finset.mem_insert.mp hx with rfl | h
                · rfl
                · exact (hnot h).elim
              right_inv := fun () => rfl }))
        { toFun := fun x => ⟨x.1, Finset.mem_compl.mpr x.2⟩
          invFun := fun x => ⟨x.1, Finset.mem_compl.mp x.2⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl })
  let e2 : ({x : Fin n // x ∈ J} ⊕ Unit) ⊕ {x : Fin n // x ∈ Kᶜ} ≃ Fin n :=
    (Equiv.sumCongr
      ((Equiv.sumCongr
        { toFun := fun x => ⟨⟨x.1, hJK x.2⟩, x.2⟩
          invFun := fun x => ⟨x.1.1, x.2⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
        { toFun := fun _ => ⟨⟨j₀, hj₀K⟩, hj₀J⟩
          invFun := fun _ => ()
          left_inv := fun () => rfl
          right_inv := fun ⟨⟨x, hx⟩, hnot⟩ => by
            rw [hKeq] at hx
            rcases Finset.mem_insert.mp hx with rfl | h
            · rfl
            · exact (hnot h).elim }).trans
        (Equiv.sumCompl (fun x : {y : Fin n // y ∈ K} => x.1 ∈ J)))
      { toFun := fun x => ⟨x.1, Finset.mem_compl.mp x.2⟩
        invFun := fun x => ⟨x.1, Finset.mem_compl.mpr x.2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }).trans
      (Equiv.sumCompl (· ∈ K))
  let σ : Equiv.Perm (Fin n) := e1.trans ((Equiv.sumCongr (Equiv.sumCongr eA (Equiv.refl Unit)) eB).trans e2)
  have hσ_in : ∀ x (hx : x ∈ I_A), σ x = (eA ⟨x, hx⟩).1 := by
    intro x hx
    have hx' : x ∈ insert i₀ I_A := Finset.mem_insert_of_mem hx
    simp [σ, e1, e2, hx', hx]
  have hσ_i0 : σ i₀ = j₀ := by
    have hx' : i₀ ∈ insert i₀ I_A := Finset.mem_insert_self i₀ I_A
    simp [σ, e1, e2, hx', hi₀]
  refine ⟨σ, ?_, ?_⟩
  · ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hσ_in x hx]
      exact (eA ⟨x, hx⟩).2
    · intro hy
      refine ⟨(eA.symm ⟨y, hy⟩).1, (eA.symm ⟨y, hy⟩).2, ?_⟩
      rw [hσ_in _ (eA.symm ⟨y, hy⟩).2]
      simp
  · rw [Finset.image_insert, hσ_i0, hKeq]
    congr 1
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hσ_in x hx]
      exact (eA ⟨x, hx⟩).2
    · intro hy
      refine ⟨(eA.symm ⟨y, hy⟩).1, (eA.symm ⟨y, hy⟩).2, ?_⟩
      rw [hσ_in _ (eA.symm ⟨y, hy⟩).2]
      simp

private theorem marcus_ab1_normalized {n : ℕ} (α β : Fin n → ℂ)
    (W : Matrix.unitaryGroup (Fin n) ℂ)
    (I_A : Finset (Fin n)) (i₀ : Fin n) (hi₀ : i₀ ∉ I_A)
    (h1 : ∀ i ∈ I_A, α i = 1)
    (h0 : ∀ i, i ≠ i₀ → i ∉ I_A → α i = 0) :
    (diagonal α + (W : Matrix (Fin n) (Fin n) ℂ) * diagonal β *
        star (W : Matrix (Fin n) (Fin n) ℂ)).det ∈
      convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) => ∏ i, (α i + β (σ i))) := by
  let S := Set.range fun σ : Equiv.Perm (Fin n) => ∏ i, (α i + β (σ i))
  let t : ℂ := α i₀
  let T : Matrix (Fin n) (Fin n) ℂ := W
  let Z : Finset (Fin n) → ℂ := fun U => (∏ j ∈ U, (1 + β j)) * (∏ j ∈ Uᶜ, β j)
  have hz_split : ∀ σ : Equiv.Perm (Fin n),
      (∏ i, (α i + β (σ i))) =
        (1 - t) * Z (I_A.image σ) + t * Z ((insert i₀ I_A).image σ) := by
    intro σ
    have hsplit : (∏ i : Fin n, (α i + β (σ i))) =
        (∏ i ∈ I_A, (α i + β (σ i))) * (α i₀ + β (σ i₀)) *
          (∏ i ∈ (insert i₀ I_A)ᶜ, (α i + β (σ i))) := by
      rw [← Finset.prod_mul_prod_compl (insert i₀ I_A), Finset.prod_insert hi₀]
      ring
    rw [hsplit]
    have hIA : ∏ i ∈ I_A, (α i + β (σ i)) = ∏ j ∈ I_A.image σ, (1 + β j) := by
      rw [Finset.prod_image (fun x _ y _ h => σ.injective h)]
      exact Finset.prod_congr rfl fun i hi => by rw [h1 i hi]
    have hIc : ∏ i ∈ (insert i₀ I_A)ᶜ, (α i + β (σ i)) =
        ∏ j ∈ ((insert i₀ I_A).image σ)ᶜ, β j := by
      have himg : ((insert i₀ I_A).image σ)ᶜ = ((insert i₀ I_A)ᶜ).image σ := by
        ext j
        simp only [Finset.mem_compl, Finset.mem_image]
        constructor
        · intro hj
          refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
          intro hmem
          exact hj ⟨σ.symm j, hmem, σ.apply_symm_apply j⟩
        · rintro ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
          exact hx (σ.injective hyx ▸ hy)
      rw [himg, Finset.prod_image (fun x _ y _ h => σ.injective h)]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hni : i ∉ insert i₀ I_A := Finset.mem_compl.mp hi
      have hne : i ≠ i₀ := fun h => hni (h ▸ Finset.mem_insert_self i₀ I_A)
      have hniA : i ∉ I_A := fun h => hni (Finset.mem_insert_of_mem h)
      rw [h0 i hne hniA, zero_add]
    have hnot_in : σ i₀ ∉ I_A.image σ := by
      intro h
      rcases Finset.mem_image.mp h with ⟨x, hx, hxe⟩
      exact hi₀ (σ.injective hxe ▸ hx)
    have hcompl_eq : (I_A.image σ)ᶜ = insert (σ i₀) (((insert i₀ I_A).image σ)ᶜ) := by
      ext j
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_image]
      by_cases hj : j = σ i₀
      · subst hj; simp [hi₀]
      · simp only [hj, false_or]
        constructor
        · intro h1 ⟨x, hx, hxe⟩
          rcases hx with rfl | hxA
          · exact hj hxe.symm
          · exact h1 ⟨x, hxA, hxe⟩
        · intro h1 ⟨x, hxA, hxe⟩
          exact h1 ⟨x, Or.inr hxA, hxe⟩
    have hnot_compl : σ i₀ ∉ ((insert i₀ I_A).image σ)ᶜ := by
      simp only [Finset.mem_compl, not_not]
      exact Finset.mem_image_of_mem σ (Finset.mem_insert_self i₀ I_A)
    have hZ0 : Z (I_A.image σ) =
        (∏ j ∈ I_A.image σ, (1 + β j)) * β (σ i₀) *
          (∏ j ∈ ((insert i₀ I_A).image σ)ᶜ, β j) := by
      dsimp only [Z]
      rw [hcompl_eq, Finset.prod_insert hnot_compl]
      ring
    have hZ1 : Z ((insert i₀ I_A).image σ) =
        (∏ j ∈ I_A.image σ, (1 + β j)) * (1 + β (σ i₀)) *
          (∏ j ∈ ((insert i₀ I_A).image σ)ᶜ, β j) := by
      dsimp only [Z]
      rw [Finset.image_insert, Finset.prod_insert hnot_in]
      ring
    rw [hIA, hIc, hZ0, hZ1]
    change _ * (t + β (σ i₀)) * _ = _
    ring
  let μ₀ : Finset (Fin n) → ℝ := fun J =>
    if hJ : J.card = I_A.card then
      Complex.normSq ((T.submatrix (I_A.orderEmbOfFin rfl) (J.orderEmbOfFin hJ)).det)
    else 0
  let μ₁ : Finset (Fin n) → ℝ := fun K =>
    if hK : K.card = (insert i₀ I_A).card then
      Complex.normSq ((T.submatrix ((insert i₀ I_A).orderEmbOfFin rfl) (K.orderEmbOfFin hK)).det)
    else 0
  have hcardI' : (insert i₀ I_A).card = I_A.card + 1 := Finset.card_insert_of_notMem hi₀
  have hdet_formula : (diagonal α + T * diagonal β * star T).det =
      (1 - t) * (∑ J ∈ Finset.powersetCard I_A.card Finset.univ, μ₀ J • Z J) +
      t * (∑ K ∈ Finset.powersetCard (I_A.card + 1) Finset.univ, μ₁ K • Z K) := by
    rw [det_eq_sum_leibniz α β W]
    simp_rw [hz_split, smul_add, Finset.sum_add_distrib]
    congr 1
    · have hmul : (∑ σ : Equiv.Perm (Fin n),
          Complex.re ((Equiv.Perm.sign σ : ℂ) * star T.det * ∏ i, T i (σ i)) •
            ((1 - t) * Z (I_A.image σ))) =
          (1 - t) * ∑ σ : Equiv.Perm (Fin n),
            Complex.re ((Equiv.Perm.sign σ : ℂ) * star T.det * ∏ i, T i (σ i)) • Z (I_A.image σ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => by rw [Complex.real_smul, Complex.real_smul]; ring
      rw [hmul]
      congr 1
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin n) => I_A.image σ)
        (t := Finset.powersetCard I_A.card Finset.univ)
        (fun σ _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          Finset.card_image_of_injective _ σ.injective⟩)]
      refine Finset.sum_congr rfl fun J hJ => ?_
      have hJcard : J.card = I_A.card := (Finset.mem_powersetCard.mp hJ).2
      have hconst : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => I_A.image σ = J),
          Complex.re ((Equiv.Perm.sign σ : ℂ) * star T.det * ∏ i, T i (σ i)) • Z (I_A.image σ) =
          (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => I_A.image σ = J),
            Complex.re ((Equiv.Perm.sign σ : ℂ) * star T.det * ∏ i, T i (σ i))) • Z J := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
      rw [hconst, sum_leibniz_eq_normSq_minor W I_A J hJcard.symm]
      simp [μ₀, T, hJcard]
    · have hmul : (∑ σ : Equiv.Perm (Fin n),
          Complex.re ((Equiv.Perm.sign σ : ℂ) * star T.det * ∏ i, T i (σ i)) •
            (t * Z ((insert i₀ I_A).image σ))) =
          t * ∑ σ : Equiv.Perm (Fin n),
            Complex.re ((Equiv.Perm.sign σ : ℂ) * star T.det * ∏ i, T i (σ i)) •
              Z ((insert i₀ I_A).image σ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => by rw [Complex.real_smul, Complex.real_smul]; ring
      rw [hmul]
      congr 1
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin n) => (insert i₀ I_A).image σ)
        (t := Finset.powersetCard (I_A.card + 1) Finset.univ)
        (fun σ _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          by rw [Finset.card_image_of_injective _ σ.injective, hcardI']⟩)]
      refine Finset.sum_congr rfl fun K hK => ?_
      have hKcard : K.card = I_A.card + 1 := (Finset.mem_powersetCard.mp hK).2
      have hKcard' : K.card = (insert i₀ I_A).card := hKcard.trans hcardI'.symm
      have hconst : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => (insert i₀ I_A).image σ = K),
          Complex.re ((Equiv.Perm.sign σ : ℂ) * star T.det * ∏ i, T i (σ i)) •
            Z ((insert i₀ I_A).image σ) =
          (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => (insert i₀ I_A).image σ = K),
            Complex.re ((Equiv.Perm.sign σ : ℂ) * star T.det * ∏ i, T i (σ i))) • Z K := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
      rw [hconst, sum_leibniz_eq_normSq_minor W (insert i₀ I_A) K hKcard'.symm]
      simp [μ₁, T, hKcard']
  have hμ₀_sum : ∑ J ∈ Finset.powersetCard I_A.card Finset.univ, μ₀ J = 1 := by
    rw [← sum_leibniz_eq_one W]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin n) => I_A.image σ)
      (t := Finset.powersetCard I_A.card Finset.univ)
      (fun σ _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        Finset.card_image_of_injective _ σ.injective⟩)]
    refine Finset.sum_congr rfl fun J hJ => ?_
    have hJcard : J.card = I_A.card := (Finset.mem_powersetCard.mp hJ).2
    rw [sum_leibniz_eq_normSq_minor W I_A J hJcard.symm]
    simp [μ₀, T, hJcard]
  have hμ₁_sum : ∑ K ∈ Finset.powersetCard (I_A.card + 1) Finset.univ, μ₁ K = 1 := by
    rw [← sum_leibniz_eq_one W]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin n) => (insert i₀ I_A).image σ)
      (t := Finset.powersetCard (I_A.card + 1) Finset.univ)
      (fun σ _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_image_of_injective _ σ.injective, hcardI']⟩)]
    refine Finset.sum_congr rfl fun K hK => ?_
    have hKcard : K.card = I_A.card + 1 := (Finset.mem_powersetCard.mp hK).2
    have hKcard' : K.card = (insert i₀ I_A).card := hKcard.trans hcardI'.symm
    rw [sum_leibniz_eq_normSq_minor W (insert i₀ I_A) K hKcard'.symm]
    simp [μ₁, T, hKcard']
  have hμ₁_nn : ∀ K ∈ Finset.powersetCard (I_A.card + 1) Finset.univ, 0 ≤ μ₁ K := by
    intro K _
    dsimp only [μ₁]
    split_ifs
    · exact Complex.normSq_nonneg _
    · exact le_rfl
  have hdom : ∀ F ⊆ Finset.powersetCard I_A.card Finset.univ,
      (∑ J ∈ F, μ₀ J) ≤
        ∑ K ∈ (Finset.powersetCard (I_A.card + 1) Finset.univ).filter (fun K => ∃ J ∈ F, J ⊆ K),
          μ₁ K := by
    intro F hF
    have h := marginal_domination W I_A i₀ hi₀ F hF
    have hL : (∑ J ∈ F, μ₀ J) = ∑ J ∈ F, Complex.normSq
        (if hJ : J.card = I_A.card then
          (T.submatrix (I_A.orderEmbOfFin rfl) (J.orderEmbOfFin hJ)).det else 0) := by
      refine Finset.sum_congr rfl fun J _ => ?_
      dsimp only [μ₀]; split_ifs <;> simp
    have hR : (∑ K ∈ (Finset.powersetCard (I_A.card + 1) Finset.univ).filter (fun K => ∃ J ∈ F, J ⊆ K),
          μ₁ K) =
        ∑ K ∈ (Finset.powersetCard (I_A.card + 1) Finset.univ).filter (fun K => ∃ J ∈ F, J ⊆ K),
          Complex.normSq
            (if hK : K.card = (insert i₀ I_A).card then
              (T.submatrix ((insert i₀ I_A).orderEmbOfFin rfl) (K.orderEmbOfFin hK)).det else 0) := by
      refine Finset.sum_congr rfl fun K _ => ?_
      dsimp only [μ₁]; split_ifs <;> simp
    rw [hL, hR]
    exact h
  have ha_le : I_A.card + 1 ≤ n := by
    rw [← hcardI']
    exact (Finset.card_le_univ (insert i₀ I_A)).trans (by simp)
  have hclosed : IsClosed (convexHull ℝ S) :=
    ((Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)).isClosed
  by_contra hnot
  obtain ⟨f, u, hfdet, hfu⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ S) hclosed hnot
  have hpair_le : ∀ J ∈ Finset.powersetCard I_A.card Finset.univ,
      ∀ K ∈ Finset.powersetCard (I_A.card + 1) Finset.univ, J ⊆ K →
        -f ((1 - t) * Z J) ≤ f (t * Z K) - u := by
    intro J hJ K hK hJK
    have hJcard : J.card = I_A.card := (Finset.mem_powersetCard.mp hJ).2
    have hKcard : K.card = I_A.card + 1 := (Finset.mem_powersetCard.mp hK).2
    obtain ⟨σ, hσJ, hσK⟩ := exists_perm_image_nested I_A i₀ hi₀ J K hJcard hKcard hJK
    have hmem : ∏ i, (α i + β (σ i)) ∈ convexHull ℝ S :=
      subset_convexHull ℝ S ⟨σ, rfl⟩
    have hlt := hfu _ hmem
    rw [hz_split σ, hσJ, hσK, map_add] at hlt
    linarith
  have hlc := layer_cake ha_le μ₀ μ₁ hμ₁_nn hμ₀_sum hμ₁_sum hdom
    (fun J => -f ((1 - t) * Z J)) (fun K => f (t * Z K) - u) hpair_le
  have hL_eval : (∑ J ∈ Finset.powersetCard I_A.card Finset.univ,
        μ₀ J * (-f ((1 - t) * Z J))) =
      -(∑ J ∈ Finset.powersetCard I_A.card Finset.univ, μ₀ J * f ((1 - t) * Z J)) := by
    simp_rw [mul_neg, Finset.sum_neg_distrib]
  have hR_eval : (∑ K ∈ Finset.powersetCard (I_A.card + 1) Finset.univ,
        μ₁ K * (f (t * Z K) - u)) =
      (∑ K ∈ Finset.powersetCard (I_A.card + 1) Finset.univ, μ₁ K * f (t * Z K)) - u := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ₁_sum, one_mul]
  have hf_eval : f ((diagonal α + T * diagonal β * star T).det) =
      (∑ J ∈ Finset.powersetCard I_A.card Finset.univ, μ₀ J * f ((1 - t) * Z J)) +
      (∑ K ∈ Finset.powersetCard (I_A.card + 1) Finset.univ, μ₁ K * f (t * Z K)) := by
    rw [hdet_formula, map_add, Finset.mul_sum, Finset.mul_sum, map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun J _ => ?_
      have : (1 - t) * (μ₀ J • Z J) = μ₀ J • ((1 - t) * Z J) := by
        rw [Complex.real_smul, Complex.real_smul]; ring
      rw [this, map_smul, smul_eq_mul]
    · refine Finset.sum_congr rfl fun K _ => ?_
      have : t * (μ₁ K • Z K) = μ₁ K • (t * Z K) := by
        rw [Complex.real_smul, Complex.real_smul]; ring
      rw [this, map_smul, smul_eq_mul]
  have hfdet' : f ((diagonal α + T * diagonal β * star T).det) < u := hfdet
  linarith

private theorem marcus_shift_scale {n : ℕ} (α β : Fin n → ℂ)
    (W : Matrix.unitaryGroup (Fin n) ℂ) (b c : ℂ) (hc : c ≠ 0)
    (h : (diagonal (fun i => (α i - b) / c) + (W : Matrix (Fin n) (Fin n) ℂ) *
        diagonal (fun j => (β j + b) / c) * star (W : Matrix (Fin n) (Fin n) ℂ)).det ∈
      convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) =>
        ∏ i, ((α i - b) / c + (β (σ i) + b) / c))) :
    (diagonal α + (W : Matrix (Fin n) (Fin n) ℂ) * diagonal β *
        star (W : Matrix (Fin n) (Fin n) ℂ)).det ∈
      convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) => ∏ i, (α i + β (σ i))) := by
  let T : Matrix (Fin n) (Fin n) ℂ := W
  have hT : T * star T = 1 := Unitary.coe_mul_star_self W
  have hmat : diagonal α + T * diagonal β * star T =
      c • (diagonal (fun i => (α i - b) / c) + T * diagonal (fun j => (β j + b) / c) * star T) := by
    have hdiag_sub : diagonal α - diagonal (fun _ : Fin n => b) =
        c • diagonal (fun i => (α i - b) / c) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs
      · field_simp [hc]
      · ring
    have hdiag_add : diagonal β + diagonal (fun _ : Fin n => b) =
        c • diagonal (fun j => (β j + b) / c) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs
      · field_simp [hc]
      · ring
    have hconst : T * diagonal (fun _ : Fin n => b) * star T = diagonal (fun _ : Fin n => b) := by
      have : diagonal (fun _ : Fin n => b) = b • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
      rw [this, Matrix.mul_smul, mul_one, Matrix.smul_mul, hT]
    calc diagonal α + T * diagonal β * star T
        = (diagonal α - diagonal (fun _ : Fin n => b)) +
            T * (diagonal β + diagonal (fun _ : Fin n => b)) * star T := by
          rw [Matrix.mul_add, Matrix.add_mul, hconst]
          abel
      _ = c • diagonal (fun i => (α i - b) / c) +
            T * (c • diagonal (fun j => (β j + b) / c)) * star T := by
          rw [hdiag_sub, hdiag_add]
      _ = c • (diagonal (fun i => (α i - b) / c) +
            T * diagonal (fun j => (β j + b) / c) * star T) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, smul_add]
  have hdet : (diagonal α + T * diagonal β * star T).det =
      c ^ n * (diagonal (fun i => (α i - b) / c) +
        T * diagonal (fun j => (β j + b) / c) * star T).det := by
    rw [hmat, Matrix.det_smul, Fintype.card_fin]
  let L : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun z => c ^ n * z
      map_add' := fun x y => mul_add _ _ _
      map_smul' := fun r x => by simp [Complex.real_smul]; ring }
  have himg : L '' (Set.range fun σ : Equiv.Perm (Fin n) =>
        ∏ i, ((α i - b) / c + (β (σ i) + b) / c)) =
      Set.range fun σ : Equiv.Perm (Fin n) => ∏ i, (α i + β (σ i)) := by
    ext z
    simp only [Set.mem_image, Set.mem_range, L, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨w, ⟨σ, rfl⟩, rfl⟩
      refine ⟨σ, ?_⟩
      have hcn : c ^ n = ∏ _ : Fin n, c := by simp
      rw [hcn, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by field_simp [hc]; ring
    · rintro ⟨σ, rfl⟩
      refine ⟨∏ i, ((α i - b) / c + (β (σ i) + b) / c), ⟨σ, rfl⟩, ?_⟩
      have hcn : c ^ n = ∏ _ : Fin n, c := by simp
      rw [hcn, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by field_simp [hc]; ring
  rw [hdet]
  have hmem : L ((diagonal (fun i => (α i - b) / c) +
        T * diagonal (fun j => (β j + b) / c) * star T).det) ∈
      L '' convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) =>
        ∏ i, ((α i - b) / c + (β (σ i) + b) / c)) :=
    Set.mem_image_of_mem L h
  rw [LinearMap.image_convexHull, himg] at hmem
  exact hmem

private theorem marcus_ab1_left {n : ℕ} (α β : Fin n → ℂ)
    (W : Matrix.unitaryGroup (Fin n) ℂ)
    (hab1 : ∃ a b : ℂ, ∃ i₀ : Fin n, ∀ i, i ≠ i₀ → α i = a ∨ α i = b) :
    (diagonal α + (W : Matrix (Fin n) (Fin n) ℂ) * diagonal β *
        star (W : Matrix (Fin n) (Fin n) ℂ)).det ∈
      convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) => ∏ i, (α i + β (σ i))) := by
  rcases hab1 with ⟨a, b, i₀, hα⟩
  by_cases hab : a = b
  · subst hab
    refine marcus_shift_scale α β W a 1 one_ne_zero ?_
    refine marcus_ab1_normalized (fun i => (α i - a) / 1) (fun j => (β j + a) / 1) W
      ∅ i₀ (Finset.notMem_empty i₀) (fun _ h => (Finset.notMem_empty _ h).elim) ?_
    intro i hne _
    rcases hα i hne with h | h <;> simp [h]
  · have hc : a - b ≠ 0 := sub_ne_zero.mpr hab
    refine marcus_shift_scale α β W b (a - b) hc ?_
    let I_A : Finset (Fin n) := (Finset.univ.erase i₀).filter (fun i => α i = a)
    have hi₀ : i₀ ∉ I_A := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
    refine marcus_ab1_normalized (fun i => (α i - b) / (a - b))
      (fun j => (β j + b) / (a - b)) W I_A i₀ hi₀ ?_ ?_
    · intro i hi
      have ha : α i = a := (Finset.mem_filter.mp hi).2
      rw [ha, div_self hc]
    · intro i hne hniA
      rcases hα i hne with ha | hb
      · exfalso
        exact hniA (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩, ha⟩)
      · rw [hb, sub_self, zero_div]

private theorem marcus_ab1_right {n : ℕ} (α β : Fin n → ℂ)
    (W : Matrix.unitaryGroup (Fin n) ℂ)
    (hab1 : ∃ a b : ℂ, ∃ i₀ : Fin n, ∀ i, i ≠ i₀ → β i = a ∨ β i = b) :
    (diagonal α + (W : Matrix (Fin n) (Fin n) ℂ) * diagonal β *
        star (W : Matrix (Fin n) (Fin n) ℂ)).det ∈
      convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) => ∏ i, (α i + β (σ i))) := by
  have hdet : (diagonal α + (W : Matrix (Fin n) (Fin n) ℂ) * diagonal β *
        star (W : Matrix (Fin n) (Fin n) ℂ)).det =
      (diagonal β + ((star W : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
        diagonal α * star ((star W : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)).det := by
    rw [← OMA.R_mo_42902_R1.det_conj_unitary (star W)]
    congr 1
    have h1 : star (W : Matrix (Fin n) (Fin n) ℂ) * (W : Matrix (Fin n) (Fin n) ℂ) = 1 :=
      Unitary.coe_star_mul_self W
    simp only [Unitary.coe_star, mul_add, add_mul, mul_assoc, h1, mul_one, star_star]
    rw [← mul_assoc (star (W : Matrix (Fin n) (Fin n) ℂ)) (W : Matrix (Fin n) (Fin n) ℂ),
      h1, one_mul, add_comm]
  have hset : (Set.range fun σ : Equiv.Perm (Fin n) => ∏ i, (β i + α (σ i))) =
      (Set.range fun σ : Equiv.Perm (Fin n) => ∏ i, (α i + β (σ i))) := by
    ext z
    simp only [Set.mem_range]
    constructor
    · rintro ⟨σ, rfl⟩
      refine ⟨σ⁻¹, ?_⟩
      rw [← Equiv.prod_comp σ (fun i => α i + β (σ⁻¹ i))]
      refine Finset.prod_congr rfl fun i _ => by simp [add_comm]
    · rintro ⟨σ, rfl⟩
      refine ⟨σ⁻¹, ?_⟩
      rw [← Equiv.prod_comp σ (fun i => β i + α (σ⁻¹ i))]
      refine Finset.prod_congr rfl fun i _ => by simp [add_comm]
  rw [hdet, ← hset]
  exact marcus_ab1_left β α (star W) hab1

private theorem ab1_of_not_injective_four (α : Fin 4 → ℂ) (hni : ¬ Function.Injective α) :
    ∃ a b : ℂ, ∃ i₀ : Fin 4, ∀ i, i ≠ i₀ → α i = a ∨ α i = b := by
  unfold Function.Injective at hni
  push Not at hni
  rcases hni with ⟨i₁, i₂, heq, hne⟩
  have hrem_card : ((Finset.univ.erase i₁).erase i₂).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ, Fintype.card_fin]
  rcases Finset.card_eq_two.mp hrem_card with ⟨i₃, i₀, _, hset⟩
  refine ⟨α i₁, α i₃, i₀, fun i hi => ?_⟩
  by_cases h1 : i = i₁
  · left; rw [h1]
  · by_cases h2 : i = i₂
    · left; rw [h2, heq]
    · right
      have hmem : i ∈ (Finset.univ.erase i₁).erase i₂ :=
        Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ i⟩⟩
      rw [hset, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · rfl
      · exact (hi rfl).elim

/-! ## Part 5: Dimension Three (Inline Birkhoff) & Block-Reducible Unitary Induction -/

private theorem convexHull_mul_mem {S T : Set ℂ} {x y : ℂ}
    (hx : x ∈ convexHull ℝ S) (hy : y ∈ convexHull ℝ T) :
    x * y ∈ convexHull ℝ {z : ℂ | ∃ a ∈ S, ∃ b ∈ T, z = a * b} := by
  let P : Set ℂ := {z : ℂ | ∃ a ∈ S, ∃ b ∈ T, z = a * b}
  let Ry : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun w => w * y
      map_add' := fun u v => add_mul u v y
      map_smul' := fun r w => by simp [Complex.real_smul]; ring }
  have hconv : Convex ℝ (Ry ⁻¹' convexHull ℝ P) :=
    (convex_convexHull ℝ P).linear_preimage Ry
  have hsub : S ⊆ Ry ⁻¹' convexHull ℝ P := by
    intro a ha
    let La : ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun w => a * w
        map_add' := fun u v => mul_add a u v
        map_smul' := fun r w => by simp [Complex.real_smul]; ring }
    have hmem : La y ∈ La '' convexHull ℝ T := Set.mem_image_of_mem La hy
    rw [LinearMap.image_convexHull] at hmem
    have himg : La '' T ⊆ P := by
      rintro z ⟨b, hb, rfl⟩
      exact ⟨a, ha, b, hb, rfl⟩
    exact convexHull_mono himg hmem
  exact convexHull_min hsub hconv hx

private theorem marcus_three (a b : Fin 3 → ℂ) (W : Matrix.unitaryGroup (Fin 3) ℂ) :
    (diagonal a + (W : Matrix (Fin 3) (Fin 3) ℂ) * diagonal b *
        star (W : Matrix (Fin 3) (Fin 3) ℂ)).det ∈
      convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin 3) => ∏ i, (a i + b (σ i))) := by
  let T : Matrix (Fin 3) (Fin 3) ℂ := W
  let cp : (Fin 3 → ℂ) → Fin 3 → ℂ := fun c i => ∏ j ∈ Finset.univ.erase i, c j
  have hcp_reindex : ∀ (c : Fin 3 → ℂ) (σ : Equiv.Perm (Fin 3)) (i : Fin 3),
      cp (c ∘ σ) i = cp c (σ i) := by
    intro c σ i
    have hmap : (Finset.univ.erase i).map σ.toEmbedding = Finset.univ.erase (σ i) := by
      rw [Finset.map_erase, Finset.map_univ_equiv]; rfl
    dsimp only [cp]
    rw [← hmap, Finset.prod_map]
    rfl
  have hdet3 : ∀ (c : Fin 3 → ℂ) (C : Matrix (Fin 3) (Fin 3) ℂ),
      (diagonal c + C).det =
        (∏ i, c i) + C.det + ∑ i, (cp c i * C i i + c i * C.adjugate i i) := by
    intro c C
    have h₀ : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    have h₁ : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
    have h₂ : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
    rw [Matrix.det_fin_three (diagonal c + C), Matrix.det_fin_three C, Matrix.adjugate_fin_three]
    simp [Matrix.add_apply, Fin.prod_univ_three, Fin.sum_univ_three, cp, h₀, h₁, h₂]
    ring
  have hadj_conj : ∀ (C : Matrix (Fin 3) (Fin 3) ℂ),
      (T * C * star T).adjugate = T * C.adjugate * star T := by
    intro C
    have ht : T * star T = 1 := Unitary.coe_mul_star_self W
    have ht' : star T * T = 1 := Unitary.coe_star_mul_self W
    have hdet : (star T).det * T.det = 1 := by rw [← Matrix.det_mul, ht', Matrix.det_one]
    have ha : T.adjugate = T.det • star T := by
      calc T.adjugate = star T * (T * T.adjugate) := by rw [← mul_assoc, ht', one_mul]
        _ = T.det • star T := by rw [Matrix.mul_adjugate, Matrix.mul_smul, mul_one]
    have hb : (star T).adjugate = (star T).det • T := by
      calc (star T).adjugate = T * (star T * (star T).adjugate) := by
            rw [← mul_assoc, ht, one_mul]
        _ = (star T).det • T := by rw [Matrix.mul_adjugate, Matrix.mul_smul, mul_one]
    rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, ha, hb, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hdet, one_smul, mul_assoc]
  have hdiag_conj : ∀ (c : Fin 3 → ℂ) (i : Fin 3),
      (T * diagonal c * star T) i i = ∑ j, Complex.normSq (T i j) • c j := by
    intro c i
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal, Matrix.star_apply, Complex.star_def, Complex.real_smul,
      ← Complex.mul_conj]
    ring
  have hds : (Matrix.of fun i j => Complex.normSq (T i j)) ∈ doublyStochastic ℝ (Fin 3) := by
    apply mem_doublyStochastic_iff_sum.mpr
    refine ⟨fun i j => Complex.normSq_nonneg (T i j), ?_, ?_⟩
    · intro i
      apply Complex.ofReal_injective
      simp only [Matrix.of_apply, Complex.ofReal_sum, Complex.ofReal_one, ← Complex.mul_conj]
      have h : T * star T = 1 := Unitary.coe_mul_star_self W
      simpa only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def, Matrix.one_apply_eq]
        using congrArg (fun C : Matrix (Fin 3) (Fin 3) ℂ => C i i) h
    · intro j
      apply Complex.ofReal_injective
      simp only [Matrix.of_apply, Complex.ofReal_sum, Complex.ofReal_one, ← Complex.mul_conj]
      have h : star T * T = 1 := Unitary.coe_star_mul_self W
      calc (∑ i, T i j * conj (T i j)) = ∑ i, (star T) j i * T i j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Matrix.star_apply, Complex.star_def, mul_comm]
        _ = (star T * T) j j := rfl
        _ = 1 := by rw [h, Matrix.one_apply_eq]
  let mixed : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] ℂ :=
    { toFun := fun M => ∑ i, ∑ j, M i j • (cp a i * b j + a i * cp b j)
      map_add' := fun M N => by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r M => by
        simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hmixed_perm : ∀ σ : Equiv.Perm (Fin 3),
      mixed (σ.permMatrix ℝ) = ∑ i, (cp a i * b (σ i) + a i * cp b (σ i)) := by
    intro σ
    change (∑ i, ∑ j, (σ.permMatrix ℝ) i j • (cp a i * b j + a i * cp b j)) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (σ i)]
    · simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    · intro j _ hj; simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Ne.symm hj]
    · simp
  have hmixed_vertex : ∀ σ : Equiv.Perm (Fin 3),
      (∏ i, (a i + b (σ i))) = (∏ i, a i) + (∏ i, b i) + mixed (σ.permMatrix ℝ) := by
    intro σ
    let b' := b ∘ σ
    have hprod : (∏ i, b' i) = ∏ i, b i := Equiv.prod_comp σ b
    calc (∏ i, (a i + b (σ i))) = (diagonal a + diagonal b').det := by
          rw [Matrix.diagonal_add, Matrix.det_diagonal]; rfl
      _ = (∏ i, a i) + (∏ i, b i) + mixed (σ.permMatrix ℝ) := by
          rw [hdet3, Matrix.det_diagonal, hprod, Matrix.adjugate_diagonal, hmixed_perm]
          simp only [Matrix.diagonal_apply_eq]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          change cp a i * b (σ i) + a i * cp (b ∘ σ) i = _
          rw [hcp_reindex]
  have hmixed_unitary : (diagonal a + T * diagonal b * star T).det =
      (∏ i, a i) + (∏ i, b i) + mixed (Matrix.of fun i j => Complex.normSq (T i j)) := by
    have hdet : (T * diagonal b * star T).det = ∏ i, b i := by
      have hW : T * star T = 1 := Unitary.coe_mul_star_self W
      have h := congrArg Matrix.det hW
      simp only [Matrix.det_mul, Matrix.det_one] at h
      simp only [Matrix.det_mul, Matrix.det_diagonal]
      rw [mul_right_comm T.det (∏ i, b i) (star T).det, h, one_mul]
    rw [hdet3, hdet, hadj_conj, Matrix.adjugate_diagonal]
    congr 1
    change (∑ i, (cp a i * (T * diagonal b * star T) i i +
        a i * (T * diagonal (cp b) * star T) i i)) =
      ∑ i, ∑ j, Complex.normSq (T i j) • (cp a i * b j + a i * cp b j)
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hdiag_conj, Finset.mul_sum, ← Finset.sum_add_distrib, Complex.real_smul]
    refine Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨w, hw, hsum, hdecomp⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hds
  refine mem_convexHull_of_exists_fintype w (fun σ => ∏ i, (a i + b (σ i)))
    hw hsum (fun σ => ⟨σ, rfl⟩) ?_
  have hlin := congrArg mixed hdecomp
  simp only [map_sum, map_smul] at hlin
  symm
  change (diagonal a + T * diagonal b * star T).det = _
  rw [hmixed_unitary, ← hlin]
  simp_rw [hmixed_vertex, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hsum, one_smul]

private theorem marcus_block_split {n : ℕ} (α β : Fin n → ℂ)
    (W : Matrix.unitaryGroup (Fin n) ℂ)
    (I J : Finset (Fin n)) (hIJ : I.card = J.card)
    (hzero : ∀ i ∈ I, ∀ j ∉ J, (W : Matrix (Fin n) (Fin n) ℂ) i j = 0)
    (hrec : ∀ (k : ℕ), k < n → ∀ (a b : Fin k → ℂ) (V : Matrix.unitaryGroup (Fin k) ℂ),
      (diagonal a + (V : Matrix (Fin k) (Fin k) ℂ) * diagonal b *
          star (V : Matrix (Fin k) (Fin k) ℂ)).det ∈
        convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin k) => ∏ i, (a i + b (σ i))))
    (hpos : 0 < I.card) (hlt : I.card < n) :
    (diagonal α + (W : Matrix (Fin n) (Fin n) ℂ) * diagonal β *
        star (W : Matrix (Fin n) (Fin n) ℂ)).det ∈
      convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) => ∏ i, (α i + β (σ i))) := by
  let T : Matrix (Fin n) (Fin n) ℂ := W
  have hzeroT : ∀ i ∈ I, ∀ j ∉ J, T i j = 0 := hzero
  have hT1 : T * star T = 1 := Unitary.coe_mul_star_self W
  have hT2 : star T * T = 1 := Unitary.coe_star_mul_self W
  have hrow_norm : ∀ i : Fin n, ∑ j : Fin n, Complex.normSq (T i j) = 1 := by
    intro i
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.ofReal_one, ← Complex.mul_conj]
    have h := congrFun (congrFun hT1 i) i
    simpa only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def, Matrix.one_apply_eq] using h
  have hcol_norm : ∀ j : Fin n, ∑ i : Fin n, Complex.normSq (T i j) = 1 := by
    intro j
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.ofReal_one, ← Complex.mul_conj]
    have h := congrFun (congrFun hT2 j) j
    have h' : (∑ i : Fin n, T i j * conj (T i j)) = (star T * T) j j := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.star_apply, Complex.star_def, mul_comm]
    rw [h', h, Matrix.one_apply_eq]
  have hzero' : ∀ i ∉ I, ∀ j ∈ J, T i j = 0 := by
    have hsum_IJ : ∑ i ∈ I, ∑ j ∈ J, Complex.normSq (T i j) = (I.card : ℝ) := by
      have hrow : ∀ i ∈ I, ∑ j ∈ J, Complex.normSq (T i j) = 1 := by
        intro i hi
        rw [← hrow_norm i, ← Finset.sum_add_sum_compl J]
        have h0 : ∑ j ∈ Jᶜ, Complex.normSq (T i j) = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [hzeroT i hi j (Finset.mem_compl.mp hj), map_zero]
        rw [h0, add_zero]
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsum_J : ∑ j ∈ J, ∑ i : Fin n, Complex.normSq (T i j) = (J.card : ℝ) := by
      rw [Finset.sum_congr rfl (fun j _ => hcol_norm j), Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsplit : ∑ j ∈ J, ∑ i : Fin n, Complex.normSq (T i j) =
        (∑ j ∈ J, ∑ i ∈ I, Complex.normSq (T i j)) +
        (∑ j ∈ J, ∑ i ∈ Iᶜ, Complex.normSq (T i j)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => (Finset.sum_add_sum_compl I _).symm
    rw [Finset.sum_comm] at hsum_IJ
    have hrem0 : ∑ j ∈ J, ∑ i ∈ Iᶜ, Complex.normSq (T i j) = 0 := by
      rw [hsum_IJ, hIJ] at hsplit
      linarith
    intro i hi j hj
    have hj0 : ∑ i' ∈ Iᶜ, Complex.normSq (T i' j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ =>
        Finset.sum_nonneg fun i' _ => Complex.normSq_nonneg _)).mp hrem0 j hj
    have hi0 : Complex.normSq (T i j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ => Complex.normSq_nonneg _)).mp hj0 i
        (Finset.mem_compl.mpr hi)
    exact Complex.normSq_eq_zero.mp hi0
  have hIcJc : (Iᶜ).card = (Jᶜ).card := by
    simp only [Finset.card_compl, hIJ]
  let fI := I.orderEmbOfFin rfl
  let fJ := J.orderEmbOfFin hIJ.symm
  let fIc := (Iᶜ).orderEmbOfFin rfl
  let fJc := (Jᶜ).orderEmbOfFin hIcJc.symm
  let T₁ : Matrix (Fin I.card) (Fin I.card) ℂ := T.submatrix fI fJ
  let T₂ : Matrix (Fin (Iᶜ).card) (Fin (Iᶜ).card) ℂ := T.submatrix fIc fJc
  have hT1_unit : T₁ * star T₁ = 1 ∧ star T₁ * T₁ = 1 := by
    constructor
    · ext a b
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.submatrix_apply, Matrix.one_apply, T₁]
      have h1 : ∑ x : Fin I.card, T (fI a) (fJ x) * star (T (fI b) (fJ x)) =
          ∑ j ∈ J, T (fI a) j * star (T (fI b) j) := by
        refine Finset.sum_bij (fun x _ => fJ x) (fun x _ => J.orderEmbOfFin_mem hIJ.symm x)
          (fun _ _ _ _ h => fJ.injective h) (fun j hj => ?_) (fun _ _ => rfl)
        have hmem : j ∈ Set.range fJ := by rw [Finset.range_orderEmbOfFin]; exact hj
        rcases hmem with ⟨x, hx⟩; exact ⟨x, Finset.mem_univ x, hx⟩
      rw [h1]
      have h2 : ∑ j ∈ J, T (fI a) j * star (T (fI b) j) = (T * star T) (fI a) (fI b) := by
        rw [Matrix.mul_apply, ← Finset.sum_add_sum_compl J]
        have h0 : ∑ j ∈ Jᶜ, T (fI a) j * star (T (fI b) j) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            rw [hzeroT (fI a) (I.orderEmbOfFin_mem rfl a) j (Finset.mem_compl.mp hj), zero_mul]
        simp only [Matrix.star_apply, h0, add_zero]
      rw [h2, hT1]
      simp only [Matrix.one_apply, fI.injective.eq_iff]
    · ext a b
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.submatrix_apply, Matrix.one_apply, T₁]
      have h1 : ∑ x : Fin I.card, star (T (fI x) (fJ a)) * T (fI x) (fJ b) =
          ∑ i ∈ I, star (T i (fJ a)) * T i (fJ b) := by
        refine Finset.sum_bij (fun x _ => fI x) (fun x _ => I.orderEmbOfFin_mem rfl x)
          (fun _ _ _ _ h => fI.injective h) (fun i hi => ?_) (fun _ _ => rfl)
        have hmem : i ∈ Set.range fI := by rw [Finset.range_orderEmbOfFin]; exact hi
        rcases hmem with ⟨x, hx⟩; exact ⟨x, Finset.mem_univ x, hx⟩
      rw [h1]
      have h2 : ∑ i ∈ I, star (T i (fJ a)) * T i (fJ b) = (star T * T) (fJ a) (fJ b) := by
        rw [Matrix.mul_apply, ← Finset.sum_add_sum_compl I]
        have h0 : ∑ i ∈ Iᶜ, (star T) (fJ a) i * T i (fJ b) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            rw [Matrix.star_apply, hzero' i (Finset.mem_compl.mp hi) (fJ a)
              (J.orderEmbOfFin_mem hIJ.symm a), star_zero, zero_mul]
        simp only [Matrix.star_apply] at h0 ⊢
        rw [h0, add_zero]
      rw [h2, hT2]
      simp only [Matrix.one_apply, fJ.injective.eq_iff]
  have hT2_unit : T₂ * star T₂ = 1 ∧ star T₂ * T₂ = 1 := by
    constructor
    · ext a b
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.submatrix_apply, Matrix.one_apply, T₂]
      have h1 : ∑ x : Fin (Iᶜ).card, T (fIc a) (fJc x) * star (T (fIc b) (fJc x)) =
          ∑ j ∈ Jᶜ, T (fIc a) j * star (T (fIc b) j) := by
        refine Finset.sum_bij (fun x _ => fJc x) (fun x _ => (Jᶜ).orderEmbOfFin_mem hIcJc.symm x)
          (fun _ _ _ _ h => fJc.injective h) (fun j hj => ?_) (fun _ _ => rfl)
        have hmem : j ∈ Set.range fJc := by rw [Finset.range_orderEmbOfFin]; exact hj
        rcases hmem with ⟨x, hx⟩; exact ⟨x, Finset.mem_univ x, hx⟩
      rw [h1]
      have h2 : ∑ j ∈ Jᶜ, T (fIc a) j * star (T (fIc b) j) = (T * star T) (fIc a) (fIc b) := by
        rw [Matrix.mul_apply, ← Finset.sum_add_sum_compl J]
        have h0 : ∑ j ∈ J, T (fIc a) j * star (T (fIc b) j) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            rw [hzero' (fIc a) (Finset.mem_compl.mp ((Iᶜ).orderEmbOfFin_mem rfl a)) j hj, zero_mul]
        simp only [Matrix.star_apply, h0, zero_add]
      rw [h2, hT1]
      simp only [Matrix.one_apply, fIc.injective.eq_iff]
    · ext a b
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.submatrix_apply, Matrix.one_apply, T₂]
      have h1 : ∑ x : Fin (Iᶜ).card, star (T (fIc x) (fJc a)) * T (fIc x) (fJc b) =
          ∑ i ∈ Iᶜ, star (T i (fJc a)) * T i (fJc b) := by
        refine Finset.sum_bij (fun x _ => fIc x) (fun x _ => (Iᶜ).orderEmbOfFin_mem rfl x)
          (fun _ _ _ _ h => fIc.injective h) (fun i hi => ?_) (fun _ _ => rfl)
        have hmem : i ∈ Set.range fIc := by rw [Finset.range_orderEmbOfFin]; exact hi
        rcases hmem with ⟨x, hx⟩; exact ⟨x, Finset.mem_univ x, hx⟩
      rw [h1]
      have h2 : ∑ i ∈ Iᶜ, star (T i (fJc a)) * T i (fJc b) = (star T * T) (fJc a) (fJc b) := by
        rw [Matrix.mul_apply, ← Finset.sum_add_sum_compl I]
        have h0 : ∑ i ∈ I, (star T) (fJc a) i * T i (fJc b) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            rw [Matrix.star_apply, hzeroT i hi (fJc a)
              (Finset.mem_compl.mp ((Jᶜ).orderEmbOfFin_mem hIcJc.symm a)), star_zero, zero_mul]
        simp only [Matrix.star_apply] at h0 ⊢
        rw [h0, zero_add]
      rw [h2, hT2]
      simp only [Matrix.one_apply, fJc.injective.eq_iff]
  let W₁ : Matrix.unitaryGroup (Fin I.card) ℂ := ⟨T₁, hT1_unit.2, hT1_unit.1⟩
  let W₂ : Matrix.unitaryGroup (Fin (Iᶜ).card) ℂ := ⟨T₂, hT2_unit.2, hT2_unit.1⟩
  let eI : Fin I.card ≃ {x : Fin n // x ∈ I} :=
    Equiv.ofBijective (fun k => ⟨fI k, I.orderEmbOfFin_mem rfl k⟩)
      ⟨fun a b h => fI.injective (Subtype.mk.inj h),
       fun ⟨x, hx⟩ => by
         have hmem : x ∈ Set.range fI := by rw [Finset.range_orderEmbOfFin]; exact hx
         rcases hmem with ⟨k, hk⟩; exact ⟨k, Subtype.ext hk⟩⟩
  let eIc : Fin (Iᶜ).card ≃ {x : Fin n // x ∉ I} :=
    Equiv.ofBijective (fun k => ⟨fIc k, Finset.mem_compl.mp ((Iᶜ).orderEmbOfFin_mem rfl k)⟩)
      ⟨fun a b h => fIc.injective (Subtype.mk.inj h),
       fun ⟨x, hx⟩ => by
         have hmem : x ∈ Set.range fIc := by
           rw [Finset.range_orderEmbOfFin]; exact Finset.mem_compl.mpr hx
         rcases hmem with ⟨k, hk⟩; exact ⟨k, Subtype.ext hk⟩⟩
  let eJ : Fin I.card ≃ {x : Fin n // x ∈ J} :=
    Equiv.ofBijective (fun k => ⟨fJ k, J.orderEmbOfFin_mem hIJ.symm k⟩)
      ⟨fun a b h => fJ.injective (Subtype.mk.inj h),
       fun ⟨x, hx⟩ => by
         have hmem : x ∈ Set.range fJ := by rw [Finset.range_orderEmbOfFin]; exact hx
         rcases hmem with ⟨k, hk⟩; exact ⟨k, Subtype.ext hk⟩⟩
  let eJc : Fin (Iᶜ).card ≃ {x : Fin n // x ∉ J} :=
    Equiv.ofBijective (fun k => ⟨fJc k, Finset.mem_compl.mp ((Jᶜ).orderEmbOfFin_mem hIcJc.symm k)⟩)
      ⟨fun a b h => fJc.injective (Subtype.mk.inj h),
       fun ⟨x, hx⟩ => by
         have hmem : x ∈ Set.range fJc := by
           rw [Finset.range_orderEmbOfFin]; exact Finset.mem_compl.mpr hx
         rcases hmem with ⟨k, hk⟩; exact ⟨k, Subtype.ext hk⟩⟩
  let eRow : Fin I.card ⊕ Fin (Iᶜ).card ≃ Fin n :=
    (Equiv.sumCongr eI eIc).trans (Equiv.sumCompl (· ∈ I))
  let eCol : Fin I.card ⊕ Fin (Iᶜ).card ≃ Fin n :=
    (Equiv.sumCongr eJ eJc).trans (Equiv.sumCompl (· ∈ J))
  have hRowL : ∀ k, eRow (Sum.inl k) = fI k := fun _ => rfl
  have hRowR : ∀ k, eRow (Sum.inr k) = fIc k := fun _ => rfl
  have hColL : ∀ k, eCol (Sum.inl k) = fJ k := fun _ => rfl
  have hColR : ∀ k, eCol (Sum.inr k) = fJc k := fun _ => rfl
  have hdet_fac : (diagonal α + T * diagonal β * star T).det =
      (diagonal (α ∘ fI) + T₁ * diagonal (β ∘ fJ) * star T₁).det *
      (diagonal (α ∘ fIc) + T₂ * diagonal (β ∘ fJc) * star T₂).det := by
    have hmdT : ∀ r c : Fin n, (T * diagonal β * star T) r c =
        ∑ j : Fin n, T r j * β j * star (T c j) := fun r c => by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_diagonal, Matrix.star_apply]
    have hmd1 : ∀ r c : Fin I.card, (T₁ * diagonal (β ∘ fJ) * star T₁) r c =
        ∑ j : Fin I.card, T (fI r) (fJ j) * β (fJ j) * star (T (fI c) (fJ j)) := fun r c => by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ => by
        rw [Matrix.mul_diagonal, Matrix.star_apply]; rfl
    have hmd2 : ∀ r c : Fin (Iᶜ).card, (T₂ * diagonal (β ∘ fJc) * star T₂) r c =
        ∑ j : Fin (Iᶜ).card, T (fIc r) (fJc j) * β (fJc j) * star (T (fIc c) (fJc j)) := fun r c => by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ => by
        rw [Matrix.mul_diagonal, Matrix.star_apply]; rfl
    rw [← Matrix.det_reindex_self eRow.symm (diagonal α + T * diagonal β * star T)]
    have hblocks : Matrix.reindex eRow.symm eRow.symm (diagonal α + T * diagonal β * star T) =
        Matrix.fromBlocks
          (diagonal (α ∘ fI) + T₁ * diagonal (β ∘ fJ) * star T₁) 0 0
          (diagonal (α ∘ fIc) + T₂ * diagonal (β ∘ fJc) * star T₂) := by
      ext (a | a) (b | b)
      · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, hRowL,
          Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.diagonal_apply, fI.injective.eq_iff,
          Function.comp_apply, hmdT, hmd1]
        congr 1
        rw [← Finset.sum_add_sum_compl J]
        have h0 : ∑ j ∈ Jᶜ, T (fI a) j * β j * star (T (fI b) j) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            rw [hzeroT (fI a) (I.orderEmbOfFin_mem rfl a) j (Finset.mem_compl.mp hj), zero_mul,
              zero_mul]
        rw [h0, add_zero]
        symm
        refine Finset.sum_bij (fun x _ => fJ x) (fun x _ => J.orderEmbOfFin_mem hIJ.symm x)
          (fun _ _ _ _ h => fJ.injective h) (fun j hj => ?_) (fun _ _ => rfl)
        have hmem : j ∈ Set.range fJ := by rw [Finset.range_orderEmbOfFin]; exact hj
        rcases hmem with ⟨x, hx⟩; exact ⟨x, Finset.mem_univ x, hx⟩
      · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, hRowL, hRowR,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.add_apply, Matrix.diagonal_apply,
          hmdT]
        have hne : fI a ≠ fIc b := fun h =>
          Finset.mem_compl.mp ((Iᶜ).orderEmbOfFin_mem rfl b) (h ▸ I.orderEmbOfFin_mem rfl a)
        rw [if_neg hne, zero_add]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : j ∈ J
        · rw [hzero' (fIc b) (Finset.mem_compl.mp ((Iᶜ).orderEmbOfFin_mem rfl b)) j hj,
            star_zero, mul_zero]
        · rw [hzeroT (fI a) (I.orderEmbOfFin_mem rfl a) j hj, zero_mul, zero_mul]
      · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, hRowL, hRowR,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.add_apply, Matrix.diagonal_apply,
          hmdT]
        have hne : fIc a ≠ fI b := fun h =>
          Finset.mem_compl.mp ((Iᶜ).orderEmbOfFin_mem rfl a) (h ▸ I.orderEmbOfFin_mem rfl b)
        rw [if_neg hne, zero_add]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : j ∈ J
        · rw [hzero' (fIc a) (Finset.mem_compl.mp ((Iᶜ).orderEmbOfFin_mem rfl a)) j hj,
            zero_mul, zero_mul]
        · rw [hzeroT (fI b) (I.orderEmbOfFin_mem rfl b) j hj, star_zero, mul_zero]
      · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, hRowR,
          Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.diagonal_apply, fIc.injective.eq_iff,
          Function.comp_apply, hmdT, hmd2]
        congr 1
        rw [← Finset.sum_add_sum_compl J]
        have h0 : ∑ j ∈ J, T (fIc a) j * β j * star (T (fIc b) j) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            rw [hzero' (fIc a) (Finset.mem_compl.mp ((Iᶜ).orderEmbOfFin_mem rfl a)) j hj,
              zero_mul, zero_mul]
        rw [h0, zero_add]
        symm
        refine Finset.sum_bij (fun x _ => fJc x) (fun x _ => (Jᶜ).orderEmbOfFin_mem hIcJc.symm x)
          (fun _ _ _ _ h => fJc.injective h) (fun j hj => ?_) (fun _ _ => rfl)
        have hmem : j ∈ Set.range fJc := by rw [Finset.range_orderEmbOfFin]; exact hj
        rcases hmem with ⟨x, hx⟩; exact ⟨x, Finset.mem_univ x, hx⟩
    rw [hblocks, Matrix.det_fromBlocks_zero₂₁]
  have hIc_lt : (Iᶜ).card < n := by
    have : I.card + (Iᶜ).card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
    omega
  have hmem1 := hrec I.card hlt (α ∘ fI) (β ∘ fJ) W₁
  have hmem2 := hrec (Iᶜ).card hIc_lt (α ∘ fIc) (β ∘ fJc) W₂
  have hmul := convexHull_mul_mem hmem1 hmem2
  have hsub : {z : ℂ | ∃ a ∈ Set.range (fun σ₁ : Equiv.Perm (Fin I.card) =>
          ∏ k, ((α ∘ fI) k + (β ∘ fJ) (σ₁ k))),
        ∃ b ∈ Set.range (fun σ₂ : Equiv.Perm (Fin (Iᶜ).card) =>
          ∏ k, ((α ∘ fIc) k + (β ∘ fJc) (σ₂ k))), z = a * b} ⊆
      Set.range (fun σ : Equiv.Perm (Fin n) => ∏ i, (α i + β (σ i))) := by
    rintro z ⟨_, ⟨σ₁, rfl⟩, _, ⟨σ₂, rfl⟩, rfl⟩
    let σ : Equiv.Perm (Fin n) := eRow.symm.trans ((Equiv.sumCongr σ₁ σ₂).trans eCol)
    refine ⟨σ, ?_⟩
    dsimp only
    rw [← Equiv.prod_comp eRow (fun i => α i + β (σ i)), Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun k _ => ?_
      have hσL : σ (eRow (Sum.inl k)) = fJ (σ₁ k) := by
        simp [σ, hColL]
      rw [hσL, hRowL]; rfl
    · refine Finset.prod_congr rfl fun k _ => ?_
      have hσR : σ (eRow (Sum.inr k)) = fJc (σ₂ k) := by
        simp [σ, hColR]
      rw [hσR, hRowR]; rfl
  change (diagonal α + T * diagonal β * star T).det ∈ _
  rw [hdet_fac]
  exact convexHull_mono hsub hmul

def H1 : Prop :=
  ∀ (α β : Fin 4 → ℂ) (W : Matrix.unitaryGroup (Fin 4) ℂ),
    Function.Injective α →
    Function.Injective β →
    (∀ (I J : Finset (Fin 4)), 0 < I.card → I.card < 4 → I.card = J.card →
      ∃ i ∈ I, ∃ j ∉ J, (W : Matrix (Fin 4) (Fin 4) ℂ) i j ≠ 0) →
    (∃ σ : Equiv.Perm (Fin 4),
      Complex.re ((Equiv.Perm.sign σ : ℂ) * star (W : Matrix (Fin 4) (Fin 4) ℂ).det *
        ∏ i, (W : Matrix (Fin 4) (Fin 4) ℂ) i (σ i)) < 0) →
    (diagonal α + (W : Matrix (Fin 4) (Fin 4) ℂ) * diagonal β *
        star (W : Matrix (Fin 4) (Fin 4) ℂ)).det ∈
      convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin 4) => ∏ i, (α i + β (σ i)))

def H2 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ (α β : Fin n → ℂ) (W : Matrix.unitaryGroup (Fin n) ℂ),
    (¬ ∃ a b : ℂ, ∃ i₀ : Fin n, ∀ i, i ≠ i₀ → α i = a ∨ α i = b) →
    (¬ ∃ a b : ℂ, ∃ i₀ : Fin n, ∀ i, i ≠ i₀ → β i = a ∨ β i = b) →
    (∀ (I J : Finset (Fin n)), 0 < I.card → I.card < n → I.card = J.card →
      ∃ i ∈ I, ∃ j ∉ J, (W : Matrix (Fin n) (Fin n) ℂ) i j ≠ 0) →
    (∃ σ : Equiv.Perm (Fin n),
      Complex.re ((Equiv.Perm.sign σ : ℂ) * star (W : Matrix (Fin n) (Fin n) ℂ).det *
        ∏ i, (W : Matrix (Fin n) (Fin n) ℂ) i (σ i)) < 0) →
    (diagonal α + (W : Matrix (Fin n) (Fin n) ℂ) * diagonal β *
        star (W : Matrix (Fin n) (Fin n) ℂ)).det ∈
      convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) => ∏ i, (α i + β (σ i)))

theorem main : H1 → H2 → OMA.R_mo_42902_R1.H2 := by
  intro h1 h2
  have h_all : ∀ (n : ℕ) (α β : Fin n → ℂ) (W : Matrix.unitaryGroup (Fin n) ℂ),
      (diagonal α + (W : Matrix (Fin n) (Fin n) ℂ) * diagonal β *
          star (W : Matrix (Fin n) (Fin n) ℂ)).det ∈
        convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) => ∏ i, (α i + β (σ i))) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro α β W
      by_cases hle2 : n ≤ 2
      · have hsmall := OMA.R_mo_42902_R1.small n hle2 α β 1 W
        simpa only [OneMemClass.coe_one, one_mul, star_one, mul_one] using hsmall
      · by_cases h3 : n = 3
        · subst h3
          exact marcus_three α β W
        · have hge4 : 4 ≤ n := by omega
          by_cases hred : ∃ I J : Finset (Fin n),
              0 < I.card ∧ I.card < n ∧ I.card = J.card ∧
              ∀ i ∈ I, ∀ j ∉ J, (W : Matrix (Fin n) (Fin n) ℂ) i j = 0
          · rcases hred with ⟨I, J, hpos, hlt, hIJ, hzero⟩
            exact marcus_block_split α β W I J hIJ hzero ih hpos hlt
          · have hirred : ∀ (I J : Finset (Fin n)), 0 < I.card → I.card < n → I.card = J.card →
                ∃ i ∈ I, ∃ j ∉ J, (W : Matrix (Fin n) (Fin n) ℂ) i j ≠ 0 := by
              intro I J hpos hlt hIJ
              by_contra hall
              push Not at hall
              exact hred ⟨I, J, hpos, hlt, hIJ, hall⟩
            by_cases hnn : ∀ σ : Equiv.Perm (Fin n),
                0 ≤ Complex.re ((Equiv.Perm.sign σ : ℂ) * star (W : Matrix (Fin n) (Fin n) ℂ).det *
                  ∏ i, (W : Matrix (Fin n) (Fin n) ℂ) i (σ i))
            · exact marcus_of_nonneg_leibniz α β W hnn
            · have hneg : ∃ σ : Equiv.Perm (Fin n),
                  Complex.re ((Equiv.Perm.sign σ : ℂ) * star (W : Matrix (Fin n) (Fin n) ℂ).det *
                    ∏ i, (W : Matrix (Fin n) (Fin n) ℂ) i (σ i)) < 0 := by
                push Not at hnn
                exact hnn
              by_cases hα : ∃ a b : ℂ, ∃ i₀ : Fin n, ∀ i, i ≠ i₀ → α i = a ∨ α i = b
              · exact marcus_ab1_left α β W hα
              · by_cases hβ : ∃ a b : ℂ, ∃ i₀ : Fin n, ∀ i, i ≠ i₀ → β i = a ∨ β i = b
                · exact marcus_ab1_right α β W hβ
                · rcases Nat.eq_or_lt_of_le hge4 with rfl | hgt
                  · have hinjα : Function.Injective α := by
                      by_contra hni
                      exact hα (ab1_of_not_injective_four α hni)
                    have hinjβ : Function.Injective β := by
                      by_contra hni
                      exact hβ (ab1_of_not_injective_four β hni)
                    exact h1 α β W hinjα hinjβ hirred hneg
                  · exact h2 n hgt α β W hα hβ hirred hneg
  intro n _ α β U V
  dsimp only
  rw [OMA.R_mo_42902_R1.relative_det]
  exact h_all n α β (star U * V)

end OMA.R_mo_42902_R1_H2_R1
