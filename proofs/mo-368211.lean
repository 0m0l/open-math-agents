import OMAStatements.S_mo_368211
import Mathlib

open OMA.S_mo_368211
open Matrix Polynomial
open scoped Polynomial

namespace OMA.S_mo_368211

private abbrev scaled {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℤ) (z : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if i = j then z ^ 2 + 1 else -z * (M i j : R)

private lemma scaled_apply {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℤ) (z : R) (i j : Fin n) :
    scaled M z i j = if i = j then z ^ 2 + 1 else -z * (M i j : R) := rfl

private lemma det_leaf {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    (hr : ∀ i : Fin n, M 0 i.succ.succ = 0)
    (hc : ∀ i : Fin n, M i.succ.succ 0 = 0) :
    M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det -
      M 0 (0 : Fin (n + 1)).succ * M (0 : Fin (n + 1)).succ 0 *
        ((M.submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ).det := by
  rw [det_succ_row_zero M, Fin.sum_univ_succ, Fin.sum_univ_succ]
  let p : Fin (n + 2) := (0 : Fin (n + 1)).succ
  let N := M.submatrix Fin.succ p.succAbove
  have pzero : p.succAbove 0 = 0 := by
    exact Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero _)
  have psucc (i : Fin n) : p.succAbove i.succ = i.succ.succ := by
    apply Fin.succAbove_of_lt_succ
    simp [p, Fin.lt_def]
  have hN : N.det = M p 0 *
      (M.submatrix (fun i : Fin n => i.succ.succ) (fun i : Fin n => i.succ.succ)).det := by
    rw [det_succ_column_zero, Fin.sum_univ_succ]
    simp [N, pzero, psucc, hc, Matrix.submatrix_submatrix, Function.comp_def]
    rfl
  simpa [hr, N, p, Matrix.submatrix_submatrix, Function.comp_def, sub_eq_add_neg, mul_assoc] using
    congrArg (fun d => M 0 0 * (M.submatrix Fin.succ Fin.succ).det + -(M 0 p * d)) hN

private lemma tail_A {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    (scaled (CartanMatrix.A (n+1)) z).submatrix Fin.succ Fin.succ =
      scaled (CartanMatrix.A n) z := by
  ext i j
  simp [CartanMatrix.A, Fin.ext_iff]

private lemma tail_B {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    (scaled (CartanMatrix.B (n+1)) z).submatrix Fin.succ Fin.succ =
      scaled (CartanMatrix.B n) z := by
  ext i j
  simp only [submatrix_apply, CartanMatrix.B, of_apply, Fin.ext_iff, Fin.val_succ]
  split_ifs <;> first | rfl | (exfalso; omega)

private lemma tail_D {R : Type*} [CommRing R] (z : R) (n : ℕ) (hn : 3 ≤ n) :
    (scaled (CartanMatrix.D (n+1)) z).submatrix Fin.succ Fin.succ =
      scaled (CartanMatrix.D n) z := by
  ext i j
  simp only [submatrix_apply, CartanMatrix.D, of_apply, Fin.ext_iff, Fin.val_succ]
  split_ifs <;> first | rfl | (exfalso; omega)

private lemma det_A_rec {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    (scaled (CartanMatrix.A (n+2)) z).det =
      (z^2+1) * (scaled (CartanMatrix.A (n+1)) z).det -
        z^2 * (scaled (CartanMatrix.A n) z).det := by
  rw [det_leaf, tail_A, tail_A]
  · simp [CartanMatrix.A, Fin.ext_iff, pow_two]
  · intro i
    simp [CartanMatrix.A, Fin.ext_iff]
  · intro i
    simp [CartanMatrix.A, Fin.ext_iff]

private lemma det_B_rec {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    (scaled (CartanMatrix.B (n+3)) z).det =
      (z^2+1) * (scaled (CartanMatrix.B (n+2)) z).det -
        z^2 * (scaled (CartanMatrix.B (n+1)) z).det := by
  rw [det_leaf, tail_B, tail_B]
  · simp [CartanMatrix.B, Fin.ext_iff, pow_two]
  · intro i
    simp only [CartanMatrix.B, of_apply, Fin.ext_iff, Fin.val_zero, Fin.val_succ]
    split_ifs <;> first | (exfalso; omega) | norm_num
  · intro i
    simp only [CartanMatrix.B, of_apply, Fin.ext_iff, Fin.val_zero, Fin.val_succ]
    split_ifs <;> first | (exfalso; omega) | norm_num

private lemma det_D_rec {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    (scaled (CartanMatrix.D (n+5)) z).det =
      (z^2+1) * (scaled (CartanMatrix.D (n+4)) z).det -
        z^2 * (scaled (CartanMatrix.D (n+3)) z).det := by
  rw [det_leaf, tail_D _ _ (by omega), tail_D _ _ (by omega)]
  · simp [CartanMatrix.D, Fin.ext_iff, pow_two]
  · intro i
    simp only [CartanMatrix.D, of_apply, Fin.ext_iff, Fin.val_zero, Fin.val_succ]
    split_ifs <;> first | (exfalso; omega) | norm_num
    all_goals simp_all
  · intro i
    simp only [CartanMatrix.D, of_apply, Fin.ext_iff, Fin.val_zero, Fin.val_succ]
    split_ifs <;> first | (exfalso; omega) | norm_num
    all_goals simp_all

private lemma order_E₆ {R : Type*} [CommRing R] (z : R)
    (h : (scaled CartanMatrix.E₆ z).det = 0) : z ^ 24 = 1 := by
  have hm : scaled CartanMatrix.E₆ z =
      !![(z^2+1), 0, z, 0, 0, 0;
        0, (z^2+1), 0, z, 0, 0;
        z, 0, (z^2+1), z, 0, 0;
        0, z, z, (z^2+1), z, 0;
        0, 0, 0, z, (z^2+1), z;
        0, 0, 0, 0, z, (z^2+1)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [CartanMatrix.E₆, scaled_apply] <;> ring
  let w := z^2
  have hp : (scaled CartanMatrix.E₆ z).det = w^6 + w^5 - w^3 + w + 1 := by
    rw [hm]
    eval_det
    dsimp [w]
    ring
  have hq : (w^6 + w^5 - w^3 + w + 1) * (w^6 - w^5 + w^4 - w^2 + w - 1) = w^12 - 1 := by ring
  rw [← hp, h, zero_mul] at hq
  rw [show z ^ 24 = w^12 from pow_mul z 2 12]
  exact sub_eq_zero.mp hq.symm

private lemma order_E₇ {R : Type*} [CommRing R] (z : R)
    (h : (scaled CartanMatrix.E₇ z).det = 0) : z ^ 36 = 1 := by
  have hm : scaled CartanMatrix.E₇ z =
      !![(z^2+1), 0, z, 0, 0, 0, 0;
        0, (z^2+1), 0, z, 0, 0, 0;
        z, 0, (z^2+1), z, 0, 0, 0;
        0, z, z, (z^2+1), z, 0, 0;
        0, 0, 0, z, (z^2+1), z, 0;
        0, 0, 0, 0, z, (z^2+1), z;
        0, 0, 0, 0, 0, z, (z^2+1)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [CartanMatrix.E₇, scaled_apply] <;> ring
  let w := z^2
  have hp : (scaled CartanMatrix.E₇ z).det = w^7 + w^6 - w^4 - w^3 + w + 1 := by
    rw [hm]
    eval_det
    dsimp [w]
    ring
  have hq : (w^7 + w^6 - w^4 - w^3 + w + 1) * (w^11 - w^10 + w^9 - w^2 + w - 1) = w^18 - 1 := by ring
  rw [← hp, h, zero_mul] at hq
  rw [show z ^ 36 = w^18 from pow_mul z 2 18]
  exact sub_eq_zero.mp hq.symm

private lemma order_E₈ {R : Type*} [CommRing R] (z : R)
    (h : (scaled CartanMatrix.E₈ z).det = 0) : z ^ 60 = 1 := by
  have hm : scaled CartanMatrix.E₈ z =
      !![(z^2+1), 0, z, 0, 0, 0, 0, 0;
        0, (z^2+1), 0, z, 0, 0, 0, 0;
        z, 0, (z^2+1), z, 0, 0, 0, 0;
        0, z, z, (z^2+1), z, 0, 0, 0;
        0, 0, 0, z, (z^2+1), z, 0, 0;
        0, 0, 0, 0, z, (z^2+1), z, 0;
        0, 0, 0, 0, 0, z, (z^2+1), z;
        0, 0, 0, 0, 0, 0, z, (z^2+1)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [CartanMatrix.E₈, scaled_apply] <;> ring
  let w := z^2
  have hp : (scaled CartanMatrix.E₈ z).det = w^8 + w^7 - w^5 - w^4 - w^3 + w + 1 := by
    rw [hm]
    eval_det
    dsimp [w]
    ring
  have hq : (w^8 + w^7 - w^5 - w^4 - w^3 + w + 1) * (w^22 - w^21 + w^20 + w^17 - w^16 + w^15 - w^7 + w^6 - w^5 - w^2 + w - 1) = w^30 - 1 := by ring
  rw [← hp, h, zero_mul] at hq
  rw [show z ^ 60 = w^30 from pow_mul z 2 30]
  exact sub_eq_zero.mp hq.symm

private lemma order_F₄ {R : Type*} [CommRing R] (z : R)
    (h : (scaled CartanMatrix.F₄ z).det = 0) : z ^ 24 = 1 := by
  have hm : scaled CartanMatrix.F₄ z =
      !![(z^2+1), z, 0, 0;
        z, (z^2+1), 2*z, 0;
        0, z, (z^2+1), z;
        0, 0, z, (z^2+1)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [CartanMatrix.F₄, scaled_apply] <;> ring
  let w := z^2
  have hp : (scaled CartanMatrix.F₄ z).det = w^4 - w^2 + 1 := by
    rw [hm]
    eval_det
    dsimp [w]
    ring
  have hq : (w^4 - w^2 + 1) * (w^8 + w^6 - w^2 - 1) = w^12 - 1 := by ring
  rw [← hp, h, zero_mul] at hq
  rw [show z ^ 24 = w^12 from pow_mul z 2 12]
  exact sub_eq_zero.mp hq.symm

private lemma order_G₂ {R : Type*} [CommRing R] (z : R)
    (h : (scaled CartanMatrix.G₂ z).det = 0) : z ^ 12 = 1 := by
  have hm : scaled CartanMatrix.G₂ z =
      !![(z^2+1), 3*z;
        z, (z^2+1)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [CartanMatrix.G₂, scaled_apply] <;> ring
  let w := z^2
  have hp : (scaled CartanMatrix.G₂ z).det = w^2 - w + 1 := by
    rw [hm]
    eval_det
    dsimp [w]
    ring
  have hq : (w^2 - w + 1) * (w^4 + w^3 - w - 1) = w^6 - 1 := by ring
  rw [← hp, h, zero_mul] at hq
  rw [show z ^ 12 = w^6 from pow_mul z 2 6]
  exact sub_eq_zero.mp hq.symm

private lemma det_A {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    (z^2-1) * (scaled (CartanMatrix.A n) z).det = z^(2*(n+1)) - 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [Matrix.det_fin_one]
    simp
    ring
  | more n h₀ h₁ =>
    rw [det_A_rec]
    simp only [Nat.mul_add, pow_add] at *
    linear_combination (z^2+1)*h₁ - z^2*h₀

private lemma det_B_two {R : Type*} [CommRing R] (z : R) :
    (scaled (CartanMatrix.B 2) z).det = z^4+1 := by
  have hm : scaled (CartanMatrix.B 2) z = !![z^2+1, 2*z; z, z^2+1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [CartanMatrix.B_two, scaled_apply]
    ring
  rw [hm]
  eval_det
  ring

private lemma det_B {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    (scaled (CartanMatrix.B (n+1)) z).det = z^(2*(n+1)) + 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => exact det_B_two z
  | more n h₀ h₁ =>
    rw [det_B_rec, h₀, h₁]
    simp only [Nat.mul_add, pow_add]
    ring

private lemma det_D_three {R : Type*} [CommRing R] (z : R) :
    (scaled (CartanMatrix.D 3) z).det = (z^2+1)*(z^4+1) := by
  have hm : scaled (CartanMatrix.D 3) z = !![z^2+1, z, z; z, z^2+1, 0; z, 0, z^2+1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [CartanMatrix.D_three, scaled_apply]
  rw [hm]
  eval_det
  ring

private lemma det_D_four {R : Type*} [CommRing R] (z : R) :
    (scaled (CartanMatrix.D 4) z).det = (z^2+1)*(z^6+1) := by
  have hm : scaled (CartanMatrix.D 4) z =
      !![z^2+1, z, 0, 0; z, z^2+1, z, z; 0, z, z^2+1, 0; 0, z, 0, z^2+1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [CartanMatrix.D_four, scaled_apply]
  rw [hm]
  eval_det
  ring

private lemma det_D {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    (scaled (CartanMatrix.D (n+3)) z).det = (z^2+1)*(z^(2*(n+2))+1) := by
  induction n using Nat.twoStepInduction with
  | zero => exact det_D_three z
  | one => exact det_D_four z
  | more n h₀ h₁ =>
    rw [det_D_rec, h₀, h₁]
    simp only [show n + 4 = n + 2 + 1 + 1 by omega, show n + 3 = n + 2 + 1 by omega,
      Nat.mul_add, pow_add]
    ring

private lemma scaled_C {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    scaled (CartanMatrix.C n) z = (scaled (CartanMatrix.B n) z).transpose := by
  rw [← CartanMatrix.B_transpose]
  ext i j
  simp only [scaled_apply, transpose_apply, show (j = i) ↔ (i = j) from eq_comm]

/-- Every zero of the scaled determinant is a root of unity of bounded order. -/
private lemma root_order (t : SimpleLieType) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ z : AlgebraicClosure ℚ,
      (scaled t.cartanMatrix z).det = 0 → z^N = 1 := by
  cases t with
  | A n hn =>
    refine ⟨2*(n+1), by omega, fun z hz => ?_⟩
    change (scaled (CartanMatrix.A n) z).det = 0 at hz
    have h := det_A z n
    rw [hz, mul_zero] at h
    exact sub_eq_zero.mp h.symm
  | B n hn =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
    refine ⟨2*(2*(m+1)), by omega, fun z hz => ?_⟩
    change (scaled (CartanMatrix.B (m+1)) z).det = 0 at hz
    rw [det_B] at hz
    rw [Nat.mul_comm 2, pow_mul, show z^(2*(m+1)) = -1 by linear_combination hz]
    norm_num
  | C n hn =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
    refine ⟨2*(2*(m+1)), by omega, fun z hz => ?_⟩
    change (scaled (CartanMatrix.C (m+1)) z).det = 0 at hz
    rw [scaled_C, det_transpose, det_B] at hz
    rw [Nat.mul_comm 2, pow_mul, show z^(2*(m+1)) = -1 by linear_combination hz]
    norm_num
  | D n hn =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n-3, by omega⟩
    refine ⟨4*(m+2), by omega, fun z hz => ?_⟩
    change (scaled (CartanMatrix.D (m+3)) z).det = 0 at hz
    rw [det_D, mul_eq_zero] at hz
    rcases hz with h | h
    · have h' : z^4 = 1 := by
        rw [show (4:ℕ) = 2*2 by decide, pow_mul, show z^2 = -1 by linear_combination h]
        norm_num
      rw [pow_mul, h', one_pow]
    · have h' : z^(2*(m+2)) = -1 := by linear_combination h
      rw [show 4*(m+2) = (2*(m+2))*2 by omega, pow_mul, h']
      norm_num
  | E₆ => exact ⟨24, by decide, order_E₆⟩
  | E₇ => exact ⟨36, by decide, order_E₇⟩
  | E₈ => exact ⟨60, by decide, order_E₈⟩
  | F₄ => exact ⟨24, by decide, order_F₄⟩
  | G₂ => exact ⟨12, by decide, order_G₂⟩
private lemma scaled_eq_smul {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℤ) (hdiag : ∀ i, M i i = 2) {x z : K}
    (hz : z * (x - 2) = z^2 + 1) :
    scaled M z = z • (Matrix.scalar (Fin n) x - M.map (Int.castRingHom K)) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simpa [scaled_apply, Matrix.scalar_apply, Matrix.diagonal_apply, hdiag] using hz.symm
  · simp [Matrix.scalar_apply, hij, mul_neg, neg_mul]

private lemma cartan_diag (t : SimpleLieType) (i : Fin t.rank) : t.cartanMatrix i i = 2 := by
  cases t with
  | A n _ =>
    exact if_pos rfl
  | B n _ => exact CartanMatrix.B_diag n i
  | C n _ => exact CartanMatrix.C_diag n i
  | D n _ => exact CartanMatrix.D_diag n i
  | E₆ => exact CartanMatrix.E₆_diag i
  | E₇ => exact CartanMatrix.E₇_diag i
  | E₈ => exact CartanMatrix.E₈_diag i
  | F₄ => exact CartanMatrix.F₄_diag i
  | G₂ => exact CartanMatrix.G₂_diag i

private lemma root_parameter {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] (x : K) :
    ∃ z : K, z * (x - 2) = z^2 + 1 ∧ x = 2 + z + z⁻¹ := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((x-2)^2 - 4) (n := 2) (by decide)
  let z := (x - 2 + r) / 2
  have hz : z * (x - 2) = z^2 + 1 := by
    dsimp [z]
    linear_combination -(1/4 : K) * hr
  have hne : z ≠ 0 := by
    intro he
    simp [he] at hz
  refine ⟨z, hz, ?_⟩
  apply (mul_left_cancel₀ hne)
  rw [mul_add, mul_add, mul_inv_cancel₀ hne]
  linear_combination hz

private lemma gal_comm_of_splits (p : ℚ[X]) (F : Type*) [Field F] [Algebra ℚ F]
    [Normal ℚ F] [IsMulCommutative (F ≃ₐ[ℚ] F)]
    (hp : (p.map (algebraMap ℚ F)).Splits) (σ τ : p.Gal) : σ * τ = τ * σ := by
  let : Fact ((p.map (algebraMap ℚ F)).Splits) := ⟨hp⟩
  obtain ⟨s, rfl⟩ := Polynomial.Gal.restrict_surjective p F σ
  obtain ⟨u, rfl⟩ := Polynomial.Gal.restrict_surjective p F τ
  simpa only [map_mul] using congrArg (Polynomial.Gal.restrict p F) (mul_comm' s u)

private noncomputable abbrev unityField (N : ℕ) : IntermediateField ℚ (AlgebraicClosure ℚ) :=
  IntermediateField.adjoin ℚ
    {z : AlgebraicClosure ℚ | ∃ n ∈ ({N} : Set ℕ), n ≠ 0 ∧ z^n = 1}

private lemma unityField_cyclotomic (N : ℕ) [NeZero N] :
    IsCyclotomicExtension ({N} : Set ℕ) ℚ (unityField N) := by
  apply IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot
  intro n hn _
  have he : n = N := hn
  subst n
  exact HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) N

private lemma root_mem_unityField (t : SimpleLieType) (N : ℕ) (hN : N ≠ 0)
    (horder : ∀ z : AlgebraicClosure ℚ, (scaled t.cartanMatrix z).det = 0 → z^N = 1)
    (x : AlgebraicClosure ℚ)
    (hx : x ∈ (t.cartanMatrix.charpoly.map (Int.castRingHom ℚ)).rootSet (AlgebraicClosure ℚ)) :
    x ∈ unityField N := by
  have hroot := (mem_rootSet'.mp hx).2
  rw [aeval_def, eval₂_eq_eval_map, Polynomial.map_map] at hroot
  have hcast : (algebraMap ℚ (AlgebraicClosure ℚ)).comp (Int.castRingHom ℚ) =
      Int.castRingHom (AlgebraicClosure ℚ) := RingHom.eq_intCast' _
  rw [hcast, ← Matrix.charpoly_map, Matrix.eval_charpoly] at hroot
  obtain ⟨z, hz, hxz⟩ := root_parameter x
  have hd : (scaled t.cartanMatrix z).det = 0 := by
    rw [scaled_eq_smul _ (cartan_diag t) hz, Matrix.det_smul, hroot, mul_zero]
  have hzF : z ∈ unityField N := IntermediateField.subset_adjoin ℚ _ ⟨N, rfl, hN, horder z hd⟩
  rw [hxz]
  exact add_mem (add_mem ((unityField N).natCast_mem 2) hzF) (inv_mem hzF)

private lemma cyclotomic_splits (t : SimpleLieType) (g : ℤ[X]) (hg : g ∣ t.cartanMatrix.charpoly) :
    ∀ σ τ : (g.map (Int.castRingHom ℚ)).Gal, σ * τ = τ * σ := by
  let p := t.cartanMatrix.charpoly.map (Int.castRingHom ℚ)
  let q := g.map (Int.castRingHom ℚ)
  obtain ⟨N, hN, horder⟩ := root_order t
  let : NeZero N := ⟨hN⟩
  let F : IntermediateField ℚ (AlgebraicClosure ℚ) := unityField N
  let : IsCyclotomicExtension ({N} : Set ℕ) ℚ F := unityField_cyclotomic N
  have hsK : (p.map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits := IsAlgClosed.splits _
  have hs : (p.map (algebraMap ℚ F)).Splits :=
    IntermediateField.splits_of_splits (F := F) hsK (root_mem_unityField t N hN horder)
  have hpn : p ≠ 0 := ((Matrix.charpoly_monic t.cartanMatrix).map (Int.castRingHom ℚ)).ne_zero
  have hpq : q ∣ p := Polynomial.map_dvd (Int.castRingHom ℚ) hg
  have hq : (q.map (algebraMap ℚ F)).Splits :=
    hs.of_dvd (map_ne_zero hpn) (Polynomial.map_dvd (algebraMap ℚ F) hpq)
  let : IsGalois ℚ F := IsCyclotomicExtension.isGalois ({N} : Set ℕ) ℚ F
  let : IsMulCommutative (F ≃ₐ[ℚ] F) :=
    IsCyclotomicExtension.isMulCommutative ({N} : Set ℕ) ℚ F
  exact gal_comm_of_splits q F hq

end OMA.S_mo_368211

theorem OMA.solution : type_of% @OMA.S_mo_368211.main := by
  intro t g _ hg
  exact cyclotomic_splits t g hg
