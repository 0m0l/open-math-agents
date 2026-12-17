import OMAReductions.R_mo_460013_R1

/-! Fourier proof of positivity in the even sector.

The Fourier form of the coupling has eigenvalues on the right half of
the unit circle. Its Cayley transform Q is real skew-symmetric, with
Hermitian matrix I • Q having strictly ordered Fourier eigenvalues.
Diagonal conjugation shifts those eigenvalues by one slot. The difference
is strictly negative on the kernel of one linear functional, even after
compression to any coordinate subset. A dimension comparison then forces
every such principal Hermitian matrix to have simple spectrum. In even
size, transposition forces zero multiplicity to be even, so the principal
skew matrix is nonsingular. Its determinant is positive by deformation to
the identity. The Cayley identity expresses the signed determinant via the
principal minor on the negative spins.
-/

namespace GasPositivity
open Matrix Finset Complex
open scoped BigOperators Matrix

noncomputable section

private def qval {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (v : ι → ℂ) : ℝ :=
  ((star v) ⬝ᵥ (A *ᵥ v)).re

private theorem qval_sub {ι : Type} [Fintype ι] (A B : Matrix ι ι ℂ) (v : ι → ℂ) :
    qval (A-B) v = qval A v - qval B v := by
  simp [qval, sub_mulVec, dotProduct_sub]

private theorem qval_diag {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (v : ι → ℂ) :
    qval (diagonal (fun i => (a i : ℂ))) v = ∑ i, a i * Complex.normSq (v i) := by
  unfold qval dotProduct
  simp only [mulVec_diagonal, Complex.re_sum, Pi.star_apply]
  apply sum_congr rfl
  intro i hi
  have h : star (v i) * ((a i : ℂ) * v i) = (a i : ℂ) * (star (v i) * v i) := by ring
  rw [h]
  change ((a i : ℂ) * ((starRingEnd ℂ) (v i) * v i)).re = _
  rw [← Complex.normSq_eq_conj_mul_self]
  simp

private theorem qval_cong {ι κ : Type} [Fintype ι] [Fintype κ]
    (M : Matrix ι ι ℂ) (C : Matrix ι κ ℂ) (x : κ → ℂ) :
    qval (Cᴴ * M * C) x = qval M (C *ᵥ x) := by
  unfold qval
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]

private def embedVector {ι : Type} (P : ι → Prop) [DecidablePred P] :
    ({i : ι // P i} → ℂ) →ₗ[ℂ] (ι → ℂ) where
  toFun x i := if h : P i then x ⟨i,h⟩ else 0
  map_add' x y := by ext i; by_cases h : P i <;> simp [h]
  map_smul' c x := by ext i; by_cases h : P i <;> simp [h]

private theorem embedVector_mem {ι : Type} {P : ι → Prop} [DecidablePred P]
    (x : {i : ι // P i} → ℂ) (i : {i : ι // P i}) : embedVector P x i = x i := dif_pos i.2

private theorem embedVector_nmem {ι : Type} {P : ι → Prop} [DecidablePred P]
    (x : {i : ι // P i} → ℂ) {i : ι} (hi : ¬ P i) : embedVector P x i = 0 := dif_neg hi

private theorem embedVector_injective {ι : Type} {P : ι → Prop} [DecidablePred P] :
    Function.Injective (embedVector P) := by
  intro x y h
  ext i
  simpa only [embedVector_mem] using congrFun h i.val

private theorem qval_embed {ι : Type} [Fintype ι] {P : ι → Prop} [DecidablePred P]
    [Fintype {i : ι // P i}] (A : Matrix ι ι ℂ) (v : {i : ι // P i} → ℂ) :
    qval A (embedVector P v) = qval (A.submatrix Subtype.val Subtype.val) v := by
  simp only [qval, dotProduct, mulVec, submatrix_apply]
  congr 1
  rw [← (sum_filter_add_sum_filter_not univ P _), sum_eq_zero (s := univ.filter (fun i => ¬ P i))
    (fun i hi => by rw [Pi.star_apply, embedVector_nmem v (mem_filter.mp hi).2, star_zero, zero_mul]), add_zero]
  rw [sum_subtype (p := P) (univ.filter P) (fun i => by simp)]
  apply sum_congr rfl
  intro i hi
  simp only [Pi.star_apply, embedVector_mem]
  congr 1
  rw [← (sum_filter_add_sum_filter_not univ P _), sum_eq_zero (s := univ.filter (fun j => ¬ P j))
    (fun j hj => by rw [embedVector_nmem v (mem_filter.mp hj).2, mul_zero]), add_zero]
  have hh := sum_subtype (p := P) (F := inferInstanceAs (Fintype (Subtype P))) (univ.filter P) (fun j => by simp)
    (fun j => A i.val j * embedVector P v j)
  rw [hh]
  exact sum_congr rfl (fun j _ => by rw [embedVector_mem])

private theorem qval_nonzero_change {ι : Type} [Fintype ι] [DecidableEq ι]
    (C B : Matrix ι ι ℂ) (h : C * B = 1) {x : ι → ℂ} (hx : x ≠ 0) : B *ᵥ x ≠ 0 := by
  intro hz
  have hx' := congrArg (fun M : Matrix ι ι ℂ => M *ᵥ x) h
  rw [← mulVec_mulVec, hz, mulVec_zero, one_mulVec] at hx'
  exact hx hx'.symm

private theorem diag_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (v : ι → ℂ) (c : ℝ) (h : ∀ i, c < a i → v i = 0) :
    qval (diagonal fun i => (a i : ℂ)) v ≤ c * ∑ i, Complex.normSq (v i) := by
  rw [qval_diag, mul_sum]
  apply sum_le_sum
  intro i hi
  by_cases ha : c < a i
  · simp [h i ha]
  · exact mul_le_mul_of_nonneg_right (le_of_not_gt ha) (Complex.normSq_nonneg _)

private theorem diag_lower {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (v : ι → ℂ) (c : ℝ) (h : ∀ i, a i < c → v i = 0) :
    c * (∑ i, Complex.normSq (v i)) ≤ qval (diagonal fun i => (a i : ℂ)) v := by
  rw [qval_diag, mul_sum]
  apply sum_le_sum
  intro i hi
  by_cases ha : a i < c
  · simp [h i ha]
  · exact mul_le_mul_of_nonneg_right (le_of_not_gt ha) (Complex.normSq_nonneg _)

private theorem unitary_normSq {ι : Type} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : Cᴴ * C = 1) (x : ι → ℂ) :
    (∑ i, Complex.normSq ((C *ᵥ x) i)) = ∑ i, Complex.normSq (x i) := by
  have h := qval_cong 1 C x
  rw [mul_one, hC] at h
  have hdiag : (1 : Matrix ι ι ℂ) = diagonal (fun _ : ι => ((1 : ℝ) : ℂ)) := by simp
  rw [hdiag, qval_diag, qval_diag] at h
  simpa only [one_mul] using h.symm

/-- If a unitary conjugate of A minus A is strictly negative on one hyperplane,
then the Hermitian matrix A has simple spectrum. -/
private theorem not_repeat {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (D : Matrix ι ι ℂ) (hD : Dᴴ * D = 1)
    (l : (ι → ℂ) →ₗ[ℂ] ℂ)
    (hlt : ∀ v, v ≠ 0 → l v = 0 → qval (D * A * Dᴴ - A) v < 0) :
    Function.Injective hA.eigenvalues := by
  classical
  intro i j hij
  by_contra hne
  let a := hA.eigenvalues
  let c := a i
  let L := {k : ι // a k ≤ c}
  let S := {k : ι // a k < c}
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  let V := D * U
  have hUl : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hUr : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hDr : D * Dᴴ = 1 := mul_eq_one_comm.mp hD
  have hVl : Vᴴ * V = 1 := by
    simp only [V, conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Dᴴ, hD, one_mul, hUl]
  have hVr : V * Vᴴ = 1 := mul_eq_one_comm.mp hVl
  have hA' : A = U * (diagonal fun k => (a k : ℂ)) * Uᴴ :=
    hA.spectral_theorem
  have hB : D * A * Dᴴ = V * (diagonal fun k => (a k : ℂ)) * Vᴴ := by
    simp [V, conjTranspose_mul, hA', Matrix.mul_assoc]
  let f : (L → ℂ) →ₗ[ℂ] (ι → ℂ) := U.mulVecLin.comp (embedVector (fun k => a k ≤ c))
  let g : (L → ℂ) →ₗ[ℂ] (ι → ℂ) := Vᴴ.mulVecLin.comp f
  let F : (L → ℂ) →ₗ[ℂ] ((S → ℂ) × ℂ) :=
    (LinearMap.pi (fun k : S => (LinearMap.proj k.val).comp g)).prod (l.comp f)
  have hzero (x : L → ℂ) (hFx : F x = 0) : x = 0 := by
    by_contra hx
    let v := f x
    have hv : v ≠ 0 := qval_nonzero_change Uᴴ U hUl (fun h => hx (embedVector_injective (by simpa using h)))
    have hl : l v = 0 := congrArg Prod.snd hFx
    have hg (k : ι) (hk : a k < c) : (Vᴴ *ᵥ v) k = 0 :=
      congrFun (congrArg Prod.fst hFx) (⟨k,hk⟩ : S)
    have hu : Uᴴ *ᵥ v = embedVector (fun k => a k ≤ c) x := by
      change Uᴴ *ᵥ (U *ᵥ _) = _
      rw [mulVec_mulVec, hUl, one_mulVec]
    have hqa : qval A v ≤ c * ∑ k, Complex.normSq ((Uᴴ *ᵥ v) k) := by
      rw [hA']
      have hc := qval_cong (diagonal fun k => (a k : ℂ)) Uᴴ v
      rw [conjTranspose_conjTranspose] at hc
      rw [hc]
      apply diag_bound
      intro k hk
      rw [hu]
      exact embedVector_nmem x (not_le_of_gt hk)
    have hqb : c * (∑ k, Complex.normSq ((Vᴴ *ᵥ v) k)) ≤ qval (D*A*Dᴴ) v := by
      rw [hB]
      have hc := qval_cong (diagonal fun k => (a k : ℂ)) Vᴴ v
      rw [conjTranspose_conjTranspose] at hc
      rw [hc]
      exact diag_lower a _ c hg
    have hn1 := unitary_normSq (C := Uᴴ) (by rwa [conjTranspose_conjTranspose]) v
    have hn2 := unitary_normSq (C := Vᴴ) (by rwa [conjTranspose_conjTranspose]) v
    rw [hn1] at hqa
    rw [hn2] at hqb
    have hf := hlt v hv hl
    rw [qval_sub] at hf
    linarith
  have hinj : Function.Injective F := by
    intro x y hxy
    exact sub_eq_zero.mp (hzero (x-y) (by rw [map_sub, hxy, sub_self]))
  have hfin := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Module.finrank_self] at hfin
  let J : S ⊕ Bool → L := Sum.elim (fun x => ⟨x.val, x.2.le⟩)
    (fun b => if b then ⟨i, le_rfl⟩ else ⟨j, hij.ge⟩)
  have hJ : Function.Injective J := by
    intro x y h
    have hh := congrArg Subtype.val h
    rcases x with (x | p) <;> rcases y with (y | q)
    · exact congrArg Sum.inl (Subtype.ext hh)
    · exfalso
      have hx := x.2
      cases q <;> simp [J] at hh
      · rw [hh] at hx
        exact (not_lt_of_ge hij.le) hx
      · rw [hh] at hx
        exact lt_irrefl _ hx
    · exfalso
      have hy := y.2
      cases p <;> simp [J] at hh
      · rw [← hh] at hy
        exact (not_lt_of_ge hij.le) hy
      · rw [← hh] at hy
        exact lt_irrefl _ hy
    · cases p <;> cases q <;> simp [J] at hh ⊢
      · exact hne hh.symm
      · exact hne hh

  have hfJ := Fintype.card_le_of_injective J hJ
  rw [Fintype.card_sum, Fintype.card_bool] at hfJ
  omega

open Polynomial in
/-- Transposition makes the characteristic polynomial even. A simple zero
is therefore impossible when the matrix has even order. -/
private theorem hermitian_anti_nonsingular {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (hskew : Aᵀ = -A)
    (he : Even (Fintype.card ι)) (hinj : Function.Injective hA.eigenvalues) : A.det ≠ 0 := by
  classical
  intro hdet
  let a := hA.eigenvalues
  have hz : ∃ z, a z = 0 := by
    rw [hA.det_eq_prod_eigenvalues, prod_eq_zero_iff] at hdet
    obtain ⟨z,_,hz⟩ := hdet
    exact ⟨z, Complex.ofReal_eq_zero.mp hz⟩
  obtain ⟨z,hz⟩ := hz
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hA' : A = U * (diagonal fun k => (a k : ℂ)) * Uᴴ := hA.spectral_theorem
  have hneg : (-A).charpoly = ∏ i : ι, (X + C (a i : ℂ)) := by
    rw [hA']
    rw [← neg_mul, ← mul_neg, diagonal_neg]
    rw [charpoly_mul_comm, ← Matrix.mul_assoc, hU, one_mul, charpoly_diagonal]
    simp [sub_eq_add_neg]
  have heq : (∏ i : ι, (X - C (a i : ℂ))) = ∏ i : ι, (X + C (a i : ℂ)) := by
    calc
      _ = A.charpoly := hA.charpoly_eq.symm
      _ = (-A).charpoly := by rw [← hskew, charpoly_transpose]
      _ = _ := hneg
  let s := (univ : Finset ι).erase z
  have heq' : (∏ i ∈ s, (X - C (a i : ℂ))) = ∏ i ∈ s, (X + C (a i : ℂ)) := by
    rw [← mul_prod_erase _ _ (mem_univ z), ← mul_prod_erase _ _ (mem_univ z)] at heq
    have hcz : (a z : ℂ) = 0 := by exact_mod_cast hz
    simp only [hcz, map_zero, sub_zero, add_zero] at heq
    exact mul_left_cancel₀ X_ne_zero heq
  have hprod : (∏ i ∈ s, -(a i : ℂ)) = ∏ i ∈ s, (a i : ℂ) := by
    have h := congrArg (eval (0 : ℂ)) heq'
    change eval (0 : ℂ) (∏ i ∈ s, (X - C (a i : ℂ))) = eval 0 (∏ i ∈ s, (X + C (a i : ℂ))) at h
    simpa only [eval_prod, eval_add, eval_sub, eval_X, eval_C, zero_sub, zero_add] using h
  have hcard : s.card + 1 = Fintype.card ι := by simpa [s] using card_erase_add_one (mem_univ z)
  obtain ⟨k,hk⟩ := he
  have hodd : Odd s.card := ⟨k - 1, by omega⟩
  have hminus : (-1 : ℂ)^s.card = -1 := hodd.neg_one_pow
  simp_rw [← neg_one_mul (a _ : ℂ), prod_mul_distrib, prod_const, hminus, neg_one_mul] at hprod
  have hn : (∏ i ∈ s, (a i : ℂ)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro j hj har
    have haj : a j = 0 := Complex.ofReal_eq_zero.mp har
    exact (mem_erase.mp hj).1 (hinj (haj.trans hz.symm))
  apply hn
  linear_combination hprod * (-(1/2 : ℂ))

private theorem skew_quadratic_zero {ι : Type} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (hQ : Qᵀ = -Q) (x : ι → ℝ) : x ⬝ᵥ (Q *ᵥ x) = 0 := by
  have h := Matrix.dotProduct_transpose_mulVec Q x x
  rw [hQ, neg_mulVec, dotProduct_neg] at h
  linarith

private theorem det_mix_ne_zero {ι : Type} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ)
    (hQ : Qᵀ = -Q) {a b : ℝ} (ha : 0 < a) :
    (a • (1 : Matrix ι ι ℝ) + b • Q).det ≠ 0 := by
  intro hh
  obtain ⟨v,hv,heq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hh
  have hz := congrArg (fun w => v ⬝ᵥ w) heq
  simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_zero, smul_eq_mul, skew_quadratic_zero Q hQ, mul_zero, add_zero] at hz
  have hvv : 0 < v ⬝ᵥ v := by
    unfold dotProduct
    obtain ⟨k,hk⟩ : ∃ k, v k ≠ 0 := Function.ne_iff.mp hv
    exact sum_pos' (fun i _ => mul_self_nonneg (v i)) ⟨k, mem_univ _, mul_self_pos.mpr hk⟩
  exact (mul_pos ha hvv).ne' hz

private theorem det_pos_on_segment {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (hA : 0 < A.det)
    (hn : ∀ t ∈ Set.Icc (0 : ℝ) 1, (((1-t) • A) + t • B).det ≠ 0) : 0 < B.det := by
  by_contra! hB
  let f (t : ℝ) := (((1-t) • A) + t • B).det
  have hcont : Continuous f := by unfold f; fun_prop
  have hf0 : f 0 = A.det := by simp [f]
  have hf1 : f 1 = B.det := by simp [f]
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f 1) (f 0) from ⟨hf1 ▸ hB, hf0 ▸ hA.le⟩)
  exact hn t ht hzero

private theorem skew_det_pos {ι : Type} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (hQ : Qᵀ = -Q) (hn : Q.det ≠ 0) : 0 < Q.det := by
  apply det_pos_on_segment 1 Q (by simp)
  intro t ht
  by_cases h : t = 1
  · simpa [h] using hn
  · exact det_mix_ne_zero Q hQ (by linarith [lt_of_le_of_ne ht.2 h])

private theorem one_plus_skew_det_pos {ι : Type} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (hQ : Qᵀ = -Q) : 0 < (1 + Q).det := by
  apply det_pos_on_segment 1 _ (by simp)
  intro t ht
  have h : ((1-t) • (1 : Matrix ι ι ℝ)) + t • (1 + Q) = (1 : ℝ) • (1 : Matrix ι ι ℝ) + t • Q := by
    rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel]
  rw [h]
  exact det_mix_ne_zero Q hQ zero_lt_one


private def E (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * I)

private theorem E_add (x y : ℝ) : E (x + y) = E x * E y := by
  simp [E, add_mul, Complex.exp_add]

private theorem E_star (x : ℝ) : star (E x) = E (-x) := by
  simp [E, ← Complex.exp_conj, mul_comm]

private theorem E_zero : E 0 = 1 := by simp [E]

private theorem E_sin (x : ℝ) : E x - E (-x) = (2 * I) * (Real.sin x : ℂ) := by
  have h (y : ℝ) : E y = (Real.cos y : ℂ) + (Real.sin y : ℂ) * I := Complex.exp_ofReal_mul_I y
  rw [h, h, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

private theorem E_int_period (d : ℤ) : E (2 * Real.pi * d) = 1 := by
  unfold E
  push_cast
  have h := Complex.exp_int_mul (2 * (Real.pi : ℂ) * I) d
  rw [Complex.exp_two_pi_mul_I, _root_.one_zpow] at h
  convert h using 2
  ring

private theorem E_int_half (d : ℤ) : E (Real.pi * d) = (-1 : ℂ) ^ d := by
  unfold E
  push_cast
  have h := Complex.exp_int_mul ((Real.pi : ℂ) * I) d
  rw [Complex.exp_pi_mul_I] at h
  convert h using 2
  ring

private theorem phase_telescoping (N : ℕ) (a : ℝ) :
    ∑ k ∈ range N, (E ((2 * (k : ℝ) + 2 - N) * a) - E ((2 * (k : ℝ) - N) * a)) =
      E ((N : ℝ) * a) - E (-(N : ℝ) * a) := by
  have aux (n : ℕ) : ∑ k ∈ range n, (E ((2 * (k : ℝ) + 2 - N) * a) - E ((2 * (k : ℝ) - N) * a)) =
      E ((2 * (n : ℝ) - N) * a) - E (-(N : ℝ) * a) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, Nat.cast_succ]
      have hn : (2 * ((n : ℝ) + 1) - N) * a = (2 * (n : ℝ) + 2 - N) * a := by ring
      rw [hn]
      abel
  convert aux N using 3
  ring

private def phase (N : ℕ) (i : Fin N) : ℝ := Real.pi / N * (2 * i.val + 1 - N)

private theorem sine_kernel {N : ℕ} (hN : 0 < N) (t : ℝ) :
    (∑ k : Fin N, E (phase N k * t)) * (Real.sin (Real.pi / N * t) : ℂ) =
      (Real.sin (Real.pi * t) : ℂ) := by
  let a := Real.pi / (N : ℝ) * t
  have hNr : (N : ℝ) ≠ 0 := by positivity
  have ha : (N : ℝ) * a = Real.pi * t := by dsimp [a]; field_simp
  have has : ∑ k : Fin N, E (phase N k * t) * (E a - E (-a)) =
      E ((N : ℝ) * a) - E (-(N : ℝ) * a) := by
    unfold phase
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => E ((Real.pi / (N : ℝ) * (2 * (k : ℝ) + 1 - N)) * t) * (E a - E (-a))) N]
    calc
      _ = ∑ k ∈ range N, (E ((2 * (k : ℝ) + 2 - N) * a) - E ((2 * (k : ℝ) - N) * a)) := by
        apply sum_congr rfl
        intro k hk
        rw [mul_sub, ← E_add, ← E_add]
        congr 2 <;> dsimp [a] <;> ring
      _ = _ := phase_telescoping N a
  rw [← sum_mul, E_sin, neg_mul, E_sin, ha] at has
  apply mul_left_cancel₀ (show (2 * I : ℂ) ≠ 0 by simp)
  linear_combination has

private theorem sin_nonzero_between {x : ℝ} (h₁ : -Real.pi < x) (h₂ : x < Real.pi) (h₃ : x ≠ 0) :
    Real.sin x ≠ 0 := by
  rcases h₃.lt_or_gt with hn | hp
  · exact (Real.sin_neg_of_neg_of_neg_pi_lt hn h₁).ne
  · exact (Real.sin_pos_of_pos_of_lt_pi hp h₂).ne'

private theorem E_sin_ortho {N : ℕ} (hN : 0 < N) {t : ℝ} (h₁ : -(N : ℝ) < t) (h₂ : t < N)
    (h₃ : t ≠ 0) (hs : Real.sin (Real.pi * t) = 0) : ∑ k : Fin N, E (phase N k * t) = 0 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos : 0 < Real.pi / (N : ℝ) := div_pos Real.pi_pos hNr
  have hrel : Real.pi / (N : ℝ) * N = Real.pi := div_mul_cancel₀ _ hNr.ne'
  have hA : Real.sin (Real.pi / (N : ℝ) * t) ≠ 0 := by
    apply sin_nonzero_between _ _ (mul_ne_zero hpos.ne' h₃)
    · nth_rw 1 [← hrel]
      rw [← mul_neg]
      exact mul_lt_mul_of_pos_left h₁ hpos
    · nth_rw 2 [← hrel]
      exact mul_lt_mul_of_pos_left h₂ hpos
  have hh := sine_kernel hN t
  rw [hs, Complex.ofReal_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_right (by exact_mod_cast hA)

private def wave (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i k => E ((phase N k + Real.pi) * i.val)

private def symb (N : ℕ) (a : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ((N : ℂ)⁻¹) • (wave N * diagonal a * (wave N)ᴴ)

private theorem symb_entry (N : ℕ) (a : Fin N → ℂ) (i j : Fin N) :
    symb N a i j = (N : ℂ)⁻¹ * ∑ k : Fin N,
      E ((phase N k + Real.pi) * ((i.val : ℝ) - j.val)) * a k := by
  unfold symb
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [mul_apply]
  simp only [mul_diagonal, conjTranspose_apply, wave, E_star]
  congr 1
  apply sum_congr rfl
  intro k hk
  rw [mul_right_comm, ← E_add]
  congr 2
  ring

private theorem wave_right {N : ℕ} (hN : 0 < N) : wave N * (wave N)ᴴ = (N : ℂ) • (1 : Matrix _ _ ℂ) := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  ext i j
  simp only [mul_apply, conjTranspose_apply, wave, E_star, ← E_add, Matrix.smul_apply, smul_eq_mul, one_apply]
  by_cases h : i = j
  · subst j
    simp [E_zero]
  · rw [if_neg h, mul_zero]
    let t : ℝ := (i.val : ℝ) - j.val
    have ht : t ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast fun hc => h (Fin.ext hc))
    have hb (k : Fin N) : (phase N k + Real.pi) * i.val + -((phase N k + Real.pi) * j.val) =
        phase N k * t + Real.pi * t := by dsimp [t]; ring
    simp_rw [hb, E_add, ← sum_mul]
    let d : ℤ := (i.val : ℤ) - j.val
    have hd : (d : ℝ) = t := by dsimp [t, d]; push_cast; rfl
    rw [E_sin_ortho hN _ _ ht (by rw [← hd, mul_comm]; exact Real.sin_int_mul_pi d), zero_mul]
    · dsimp [t]
      have hi : (i.val : ℝ) < N := by exact_mod_cast i.isLt
      have hj : (j.val : ℝ) < N := by exact_mod_cast j.isLt
      linarith [show (0 : ℝ) ≤ i.val by positivity]
    · dsimp [t]
      linarith [show (i.val : ℝ) < N by exact_mod_cast i.isLt, show (0 : ℝ) ≤ j.val by positivity]

private def backWave (N : ℕ) : Matrix (Fin N) (Fin N) ℂ := (N : ℂ)⁻¹ • (wave N)ᴴ

private theorem wave_back {N : ℕ} (hN : 0 < N) : wave N * backWave N = 1 := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [backWave, Matrix.mul_smul, wave_right hN, smul_smul, inv_mul_cancel₀ hNc, one_smul]

private theorem back_wave {N : ℕ} (hN : 0 < N) : backWave N * wave N = 1 :=
  mul_eq_one_comm.mp (wave_back hN)

private theorem symb_eq (N : ℕ) (a : Fin N → ℂ) : symb N a = wave N * diagonal a * backWave N := by
  rw [backWave, Matrix.mul_smul, symb]

private theorem symb_one {N : ℕ} (hN : 0 < N) : symb N 1 = 1 := by
  rw [symb_eq, show diagonal (1 : Fin N → ℂ) = 1 from diagonal_one, mul_one, wave_back hN]

private theorem symb_mul {N : ℕ} (hN : 0 < N) (a b : Fin N → ℂ) :
    symb N a * symb N b = symb N (a*b) := by
  simp only [symb_eq, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (backWave N), back_wave hN, one_mul, ← Matrix.mul_assoc (diagonal a), diagonal_mul_diagonal]
  rfl

private theorem symb_add {N : ℕ} (a b : Fin N → ℂ) :
    symb N (a+b) = symb N a + symb N b := by
  have h : diagonal (a+b) = diagonal a + diagonal b := by
    ext i j; by_cases e : i = j <;> simp [e]
  simp only [symb_eq, h, mul_add, add_mul]

private theorem symb_sub {N : ℕ} (a b : Fin N → ℂ) :
    symb N (a-b) = symb N a - symb N b := by
  have h : diagonal (a-b) = diagonal a - diagonal b := by
    ext i j; by_cases e : i = j <;> simp [e]
  simp only [symb_eq, h, mul_sub, sub_mul]

private theorem phase_bounds {N : ℕ} (k : Fin N) : -Real.pi < phase N k ∧ phase N k < Real.pi := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast k.pos
  have hpos : 0 < Real.pi / (N : ℝ) := div_pos Real.pi_pos hNr
  have hmul : Real.pi / (N : ℝ) * N = Real.pi := div_mul_cancel₀ _ hNr.ne'
  have hk : (k.val : ℝ) + 1 ≤ N := by exact_mod_cast k.isLt
  have hk' : (0 : ℝ) ≤ k.val := by positivity
  unfold phase
  constructor
  · calc
      -Real.pi = (Real.pi / (N : ℝ)) * (-(N : ℝ)) := by rw [mul_neg, hmul]
      _ < (Real.pi / (N : ℝ)) * (2 * (k.val : ℝ) + 1 - N) :=
        mul_lt_mul_of_pos_left (by linarith) hpos
  · calc
      _ < (Real.pi / (N : ℝ)) * (N : ℝ) := mul_lt_mul_of_pos_left (by linarith) hpos
      _ = Real.pi := hmul

private def halfSymbol (N : ℕ) (k : Fin N) : ℂ := E (phase N k / 2)
private def cayley (N : ℕ) (k : Fin N) : ℂ := -(Real.tan (phase N k / 4) : ℂ) * I

private theorem scalar_cayley {N : ℕ} (k : Fin N) :
    halfSymbol N k * (1 + cayley N k) = 1 - cayley N k := by
  let x := phase N k / 4
  have hphase := phase_bounds k
  have hcos : Real.cos x ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by dsimp [x]; linarith [hphase.1, Real.pi_pos],
    by dsimp [x]; linarith [hphase.2, Real.pi_pos]⟩).ne'
  change E (phase N k / 2) * (1 + -(Real.tan x : ℂ) * I) = 1 - -(Real.tan x : ℂ) * I
  rw [show phase N k / 2 = x + x by dsimp [x]; ring, E_add]
  simp only [E, Complex.exp_ofReal_mul_I, Real.tan_eq_sin_div_cos, Complex.ofReal_div]
  have hc : (Real.cos x : ℂ) ≠ 0 := by exact_mod_cast hcos
  have hs : (Real.cos x : ℂ)^2 + (Real.sin x : ℂ)^2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq x
  have hi : I^2 = -1 := Complex.I_sq
  field_simp [hc]
  linear_combination (Real.cos x + (Real.sin x : ℂ) * I) * hs +
    (-(Real.sin x : ℂ)^2 * (Real.cos x + (Real.sin x : ℂ) * I)) * hi

private theorem coupling_fourier {N : ℕ} (hN : 0 < N) :
    symb N (halfSymbol N) = (OMA.S_mo_460013.coupling N).map Complex.ofReal := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  ext i j
  rw [symb_entry]
  let d : ℤ := (i.val : ℤ) - j.val
  let t : ℝ := (i.val : ℝ) - j.val + 1/2
  have hd : (d : ℝ) = (i.val : ℝ) - j.val := by dsimp [d]; push_cast; rfl
  have hh (k : Fin N) : (phase N k + Real.pi) * ((i.val : ℝ) - j.val) + phase N k / 2 =
      Real.pi * d + phase N k * t := by rw [hd]; dsimp [t]; ring
  simp_rw [halfSymbol, ← E_add, hh, E_add, ← mul_sum]
  have hi : (i.val : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
  have hj : (j.val : ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
  have hi0 : (0 : ℝ) ≤ i.val := by positivity
  have hj0 : (0 : ℝ) ≤ j.val := by positivity
  have ht0 : t ≠ 0 := by
    intro h
    have h' : (2 * d + 1 : ℤ) = 0 := by
      exact_mod_cast (show 2 * (d : ℝ) + 1 = 0 by rw [hd]; dsimp [t] at h; linarith)
    omega
  have hPi : Real.pi / (N : ℝ) * N = Real.pi := div_mul_cancel₀ _ hNr.ne'
  have hsc : (Real.sin (Real.pi / (N : ℝ) * t) : ℂ) ≠ 0 := by
    exact_mod_cast sin_nonzero_between
      (show -Real.pi < Real.pi / (N : ℝ) * t by
          nth_rw 1 [← hPi]; rw [← mul_neg]; apply mul_lt_mul_of_pos_left _ (by positivity); dsimp [t]; linarith)
      (show Real.pi / (N : ℝ) * t < Real.pi by
          nth_rw 2 [← hPi]; apply mul_lt_mul_of_pos_left _ (by positivity); dsimp [t]; linarith)
      (mul_ne_zero (by positivity) ht0)
  have hsp : (Real.sin (Real.pi * t) : ℂ) = E (Real.pi * d) := by
    rw [show Real.pi * t = (d : ℝ) * Real.pi + Real.pi / 2 by rw [hd]; dsimp [t]; ring,
      Real.sin_add_pi_div_two, Real.cos_int_mul_pi, E_int_half]
    simp
  have hsq : E (Real.pi * d) * E (Real.pi * d) = 1 := by
    rw [← E_add, show Real.pi * (d : ℝ) + Real.pi * d = 2 * Real.pi * d by ring, E_int_period]
  have h := sine_kernel hN t
  rw [hsp] at h
  have hsum : (∑ k : Fin N, E (phase N k * t)) =
    E (Real.pi * d) / (Real.sin (Real.pi / (N : ℝ) * t) : ℂ) := (eq_div_iff hsc).mpr h
  rw [hsum, ← mul_div_assoc, hsq]
  change _ = ((1 / ((N : ℝ) * Real.sin (Real.pi / (N : ℝ) * t)) : ℝ) : ℂ)
  push_cast
  field_simp

private theorem symb_smul {N : ℕ} (a : Fin N → ℂ) (c : ℂ) :
    c • symb N a = symb N (fun i => c * a i) := by
  have h : diagonal (fun i => c * a i) = c • diagonal a := by
    ext i j; by_cases e : i = j <;> simp [e]
  simp only [symb_eq, h, Matrix.mul_smul, Matrix.smul_mul]

private theorem ct_diag {ι : Type} [DecidableEq ι] (a : ι → ℂ) :
    (diagonal a)ᴴ = diagonal (fun i => star (a i)) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [conjTranspose_apply]
  · simp [h, Ne.symm h, conjTranspose_apply]

private theorem star_nat (N : ℕ) : star (N : ℂ) = (N : ℂ) := by
  change (starRingEnd ℂ) (N : ℂ) = (N : ℂ)
  exact map_natCast _ _

private theorem symb_conjTranspose {N : ℕ} (a : Fin N → ℂ) :
    (symb N a)ᴴ = symb N (fun i => star (a i)) := by
  simp only [symb, conjTranspose_smul, star_inv₀, star_nat, conjTranspose_mul,
    conjTranspose_conjTranspose, ct_diag, Matrix.mul_assoc]

private theorem phase_reverse {N : ℕ} (k : Fin N) : phase N k.rev = -phase N k := by
  have hr : (k.rev.val : ℝ) = N - 1 - k.val := by
    rw [Fin.val_rev]
    push_cast [Nat.cast_sub (show k.val + 1 ≤ N from k.isLt), Nat.cast_sub (show 1 ≤ N from k.pos)]
    ring
  unfold phase
  rw [hr]
  ring

private theorem E_reverse {N : ℕ} (k : Fin N) (d : ℤ) :
    E ((phase N k.rev + Real.pi) * d) = star (E ((phase N k + Real.pi) * d)) := by
  rw [phase_reverse, E_star, show (-phase N k + Real.pi) * (d : ℝ) =
      -((phase N k + Real.pi) * d) + 2 * Real.pi * d by ring, E_add, E_int_period, mul_one]

private theorem cayley_star {N : ℕ} (k : Fin N) : star (cayley N k) = -cayley N k := by
  simp only [cayley, star_mul, star_neg, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  ring

private theorem cayley_reverse {N : ℕ} (k : Fin N) : cayley N k.rev = star (cayley N k) := by
  rw [cayley_star]
  simp [cayley, phase_reverse, neg_div, Real.tan_neg]

private theorem real_symb {N : ℕ} (i j : Fin N) :
    star (symb N (cayley N) i j) = symb N (cayley N) i j := by
  rw [symb_entry]
  let d : ℤ := (i.val : ℤ) - j.val
  have hd : (i.val : ℝ) - j.val = (d : ℝ) := by dsimp [d]; push_cast; rfl
  rw [hd]
  change (starRingEnd ℂ) ((N : ℂ)⁻¹ * ∑ k : Fin N, E ((phase N k + Real.pi) * d) * cayley N k) = _
  rw [map_mul, map_inv₀, map_natCast, map_sum]
  congr 1
  calc
    _ = ∑ k : Fin N, E ((phase N k.rev + Real.pi) * d) * cayley N k.rev := by
      apply sum_congr rfl
      intro k _
      change star (E ((phase N k + Real.pi) * d) * cayley N k) = _
      rw [star_mul, E_reverse, cayley_reverse, mul_comm]
    _ = _ := Equiv.sum_comp Fin.revPerm (fun k : Fin N => E ((phase N k + Real.pi) * d) * cayley N k)

private def qReal (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := (symb N (cayley N)).map Complex.re

private theorem qReal_map (N : ℕ) : (qReal N).map Complex.ofReal = symb N (cayley N) := by
  ext i j
  change ((symb N (cayley N) i j).re : ℂ) = _
  apply Complex.ext
  · simp
  · have h := congrArg Complex.im (real_symb i j)
    simp only [Complex.star_def, Complex.conj_im] at h
    simp
    linarith

private theorem qReal_skew (N : ℕ) : (qReal N)ᵀ = -qReal N := by
  ext i j
  have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => (M i j).re) (symb_conjTranspose (cayley N))
  have he : symb N (fun k => star (cayley N k)) = -symb N (cayley N) := by
    simp_rw [cayley_star, ← neg_one_mul (cayley N _), ← symb_smul, neg_one_smul]
  rw [he] at h
  simpa [qReal, conjTranspose_apply, Complex.star_def] using h

private theorem real_cayley_eq {N : ℕ} (hN : 0 < N) :
    OMA.S_mo_460013.coupling N * (1 + qReal N) = 1 - qReal N := by
  apply Matrix.map_injective Complex.ofReal_injective
  change (OMA.S_mo_460013.coupling N * (1 + qReal N)).map ⇑Complex.ofRealHom =
    (1 - qReal N).map ⇑Complex.ofRealHom
  rw [Matrix.map_mul]
  have hadd : (1 + qReal N).map ⇑Complex.ofRealHom = 1 + (qReal N).map ⇑Complex.ofRealHom := by
    ext i j; by_cases h : i = j <;> simp [h]
  have hsub : (1 - qReal N).map ⇑Complex.ofRealHom = 1 - (qReal N).map ⇑Complex.ofRealHom := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hadd, hsub]
  change (OMA.S_mo_460013.coupling N).map Complex.ofReal * (1 + (qReal N).map Complex.ofReal) =
    1 - (qReal N).map Complex.ofReal
  rw [qReal_map, ← coupling_fourier hN, ← symb_one hN, ← symb_add, symb_mul hN, ← symb_sub]
  congr 1
  funext k
  exact scalar_cayley k

private def twist (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  diagonal (fun j => E ((2 * Real.pi / (N : ℝ)) * j.val))

private theorem rotate_phase {N : ℕ} (k : Fin N) (d : ℤ) :
    E ((phase N (finRotate N k) + Real.pi) * d) =
      E ((phase N k + Real.pi) * d) * E ((2 * Real.pi / (N : ℝ)) * d) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast k.pos.ne'
  have hc : (finRotate N k).val = (k.val + 1) % N := by
    have hn' := k.pos
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn'.ne'
    subst N
    rw [coe_finRotate]
    by_cases h : k = Fin.last m
    · subst k; simp
    · rw [if_neg h, Nat.mod_eq_of_lt]
      have := Fin.val_lt_last h
      omega
  have hn : (N : ℝ) * (Real.pi / (N : ℝ)) = Real.pi := by field_simp
  by_cases hk : k.val+1 < N
  · have hh : ((finRotate N k).val : ℝ) = (k.val : ℝ) + 1 := by
      rw [hc, Nat.mod_eq_of_lt hk, Nat.cast_add, Nat.cast_one]
    rw [← E_add]
    congr 1
    unfold phase
    rw [hh]
    ring
  · have hK : k.val + 1 = N := by omega
    have hK' : (k.val : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hK
    have hh : ((finRotate N k).val : ℝ) = (k.val : ℝ) + 1 - N := by
      rw [hc, hK, Nat.mod_self, Nat.cast_zero, hK', sub_self]
    rw [← E_add]
    have he : (phase N (finRotate N k) + Real.pi) * d =
        ((phase N k + Real.pi) * d + 2 * Real.pi / N * d) + 2 * Real.pi * (-d) := by
      unfold phase
      rw [hh]
      linear_combination -(2 * (d : ℝ)) * hn
    rw [he, E_add, ← Int.cast_neg, E_int_period, mul_one]

private theorem twist_symb {N : ℕ} (a : Fin N → ℂ) :
    twist N * symb N a * (twist N)ᴴ = symb N (fun k => a ((finRotate N).symm k)) := by
  ext i j
  simp only [twist, ct_diag, diagonal_mul, mul_diagonal, symb_entry, E_star]
  let d : ℤ := (i.val : ℤ) - j.val
  have hd : (i.val : ℝ) - j.val = (d : ℝ) := by dsimp [d]; push_cast; rfl
  rw [hd]
  let g (k : Fin N) := E ((phase N k + Real.pi) * (d : ℝ)) * a ((finRotate N).symm k)
  have hsum : (∑ k : Fin N, g ((finRotate N) k)) = ∑ k : Fin N, g k := Equiv.sum_comp (finRotate N) g
  change _ = _ * ∑ k : Fin N, g k
  rw [← hsum]
  unfold g
  simp only [Equiv.symm_apply_apply, rotate_phase]
  rw [show (2 * Real.pi / (N : ℝ)) * (d : ℝ) =
       (2 * Real.pi / (N : ℝ)) * i.val + -((2 * Real.pi / (N : ℝ)) * j.val) by rw [← hd]; ring,
    E_add]
  simp_rw [show ∀ x y z w : ℂ, x * (y * z) * w = y * (x * w * z) by intros; ring,
    mul_sum]
  congr 1
  funext k
  ring


private def tanParam (N : ℕ) (k : Fin N) : ℝ := Real.tan (phase N k / 4)

private theorem tanParam_strict (N : ℕ) : StrictMono (tanParam N) := by
  intro i j hij
  have hN : (0 : ℝ) < N := by exact_mod_cast i.pos
  have hd : (i.val : ℝ) < j.val := by exact_mod_cast hij
  have hp : Real.pi / (N : ℝ) > 0 := div_pos Real.pi_pos hN
  apply Real.tan_lt_tan_of_lt_of_lt_pi_div_two
  · linarith [(phase_bounds i).1, Real.pi_pos]
  · linarith [(phase_bounds j).2, Real.pi_pos]
  · have hh : phase N i < phase N j := by
      unfold phase
      exact mul_lt_mul_of_pos_left (by linarith) hp
    linarith

private theorem rotate_pre_lt {N : ℕ} [NeZero N] (k : Fin N) (hk : k ≠ 0) :
    (finRotate N).symm k < k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 from NeZero.ne N)
  change ((finRotate (n+1)).symm k).val < k.val
  rw [coe_finRotate_symm_of_ne_zero hk]
  have hv : 0 < k.val := Fin.pos_iff_ne_zero.mpr hk
  omega

private theorem qval_smul_real {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (v : ι → ℂ) (c : ℝ) :
    qval ((c : ℂ) • A) v = c * qval A v := by
  simp [qval, smul_mulVec, dotProduct_smul, Complex.mul_re]

private theorem qval_symb (N : ℕ) (a : Fin N → ℝ) (v : Fin N → ℂ) :
    qval (symb N (fun i => (a i : ℂ))) v =
      (N : ℝ)⁻¹ * ∑ k, a k * Complex.normSq (((wave N)ᴴ *ᵥ v) k) := by
  unfold symb
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, qval_smul_real]
  have hc := qval_cong (diagonal (fun i => (a i : ℂ))) (wave N)ᴴ v
  rw [conjTranspose_conjTranspose, qval_diag] at hc
  rw [hc]

private def spectralA (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
    symb N (fun k => (tanParam N k : ℂ))

private theorem spectralA_qReal (N : ℕ) : spectralA N = I • (qReal N).map Complex.ofReal := by
  rw [qReal_map, symb_smul]
  unfold spectralA
  congr 1
  funext k
  unfold tanParam cayley
  linear_combination (Real.tan (phase N k / 4) : ℂ) * Complex.I_sq

private theorem spectralA_herm (N : ℕ) : (spectralA N).IsHermitian := by
  change (spectralA N)ᴴ = spectralA N
  rw [spectralA, symb_conjTranspose]
  congr 1
  funext k
  exact Complex.conj_ofReal _

private theorem spectralA_transpose (N : ℕ) : (spectralA N)ᵀ = -spectralA N := by
  rw [spectralA_qReal, transpose_smul, ← transpose_map, qReal_skew]
  ext i j
  simp

private theorem spectralA_gap {N : ℕ} [NeZero N] (hN : 0 < N)
    (v : Fin N → ℂ) (hv : v ≠ 0) (h0 : ((wave N)ᴴ *ᵥ v) 0 = 0) :
    qval (twist N * spectralA N * (twist N)ᴴ - spectralA N) v < 0 := by
  unfold spectralA
  rw [twist_symb, ← symb_sub]
  let d : Fin N → ℝ := fun k => tanParam N ((finRotate N).symm k) - tanParam N k
  have he : (fun k => (tanParam N ((finRotate N).symm k) : ℂ)) - (fun k => (tanParam N k : ℂ)) =
      (fun k => (d k : ℂ)) := by ext k; simp [d]
  rw [he, qval_symb]
  let w := (wave N)ᴴ *ᵥ v
  have hw : w ≠ 0 := by
    apply qval_nonzero_change ((N : ℂ)⁻¹ • wave N) (wave N)ᴴ _ hv
    simpa [backWave, Matrix.smul_mul, Matrix.mul_smul] using wave_back hN
  have hl (k : Fin N) (hk : k ≠ 0) : d k < 0 :=
    sub_neg.mpr ((tanParam_strict N) (rotate_pre_lt k hk))
  have hn : ∀ k : Fin N, d k * Complex.normSq (w k) ≤ 0 := by
    intro k
    by_cases hk : k = 0
    · subst k
      dsimp [w]; simp [h0]
    · exact mul_nonpos_of_nonpos_of_nonneg (hl k hk).le (Complex.normSq_nonneg _)
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hw
  have hk0 : k ≠ 0 := fun h => hk (h ▸ h0)
  apply mul_neg_of_pos_of_neg (inv_pos.mpr (by exact_mod_cast hN))
  apply sum_neg' (fun k _ => hn k)
  exact ⟨k, mem_univ _, mul_neg_of_neg_of_pos (hl k hk0) (Complex.normSq_pos.mpr hk)⟩

private theorem principal_nonzero {N : ℕ} [NeZero N] (hN : 0 < N)
    (s : Finset (Fin N)) (he : Even s.card) :
    ((qReal N).submatrix ((↑) : s → Fin N) (↑)).det ≠ 0 := by
  classical
  let A : Matrix s s ℂ := (spectralA N).submatrix Subtype.val Subtype.val
  let D : Matrix s s ℂ := diagonal fun j => E ((2 * Real.pi / (N : ℝ)) * (j.val.val : ℝ))
  have hA : A.IsHermitian := by
    change ((spectralA N).submatrix Subtype.val Subtype.val)ᴴ = _
    rw [conjTranspose_submatrix, spectralA_herm N]
  have hSkew : Aᵀ = -A := by
    change ((spectralA N).submatrix Subtype.val Subtype.val)ᵀ = _
    rw [transpose_submatrix, spectralA_transpose]
    rfl
  have hd : Dᴴ * D = 1 := by
    rw [show D = diagonal _ from rfl, ct_diag, diagonal_mul_diagonal]
    convert (diagonal_one : diagonal (fun _ : s => (1 : ℂ)) = 1) using 1
    congr 1
    funext j
    rw [E_star, ← E_add, neg_add_cancel, E_zero]
  let emb := embedVector (· ∈ s)
  let l := (LinearMap.proj (0 : Fin N)).comp ((wave N)ᴴ.mulVecLin.comp emb)
  have hlt : ∀ v, v ≠ 0 → l v = 0 → qval (D*A*Dᴴ-A) v < 0 := by
    intro v hv h0
    have hv' : emb v ≠ 0 := fun h => hv (embedVector_injective (by simpa using h))
    have hb := spectralA_gap hN (emb v) hv' h0
    rw [qval_embed] at hb
    convert hb using 2
    ext i j
    simp only [A, D, ct_diag, submatrix_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal, twist]
  have hpos := hermitian_anti_nonsingular A hA hSkew (by simpa using he) (not_repeat A hA D hd l hlt)
  intro hd0
  apply hpos
  have hh : A = I • (((qReal N).submatrix Subtype.val Subtype.val : Matrix s s ℝ).map Complex.ofReal) := by
    ext i j
    simp [A, spectralA_qReal]
  rw [hh, Matrix.det_smul]
  have hMap : (((qReal N).submatrix Subtype.val Subtype.val : Matrix s s ℝ).map Complex.ofReal).det =
      Complex.ofReal (((qReal N).submatrix Subtype.val Subtype.val : Matrix s s ℝ).det) :=
    (RingHom.map_det Complex.ofRealHom _).symm
  rw [hMap, hd0, Complex.ofReal_zero, mul_zero]

open OMA.S_mo_460013 in
private theorem positive_det {N : ℕ} [NeZero N] (hN : 0 < N) (b : Fin N → Bool)
    (hb : evenSpin b) : 0 < partitionDet b := by
  classical
  let s := (univ : Finset (Fin N)).filter (fun i => b i = false)
  let D := diagonal (fun i => spin (b i))
  let Q := qReal N
  let K := coupling N
  let Qs : Matrix s s ℝ := Q.submatrix Subtype.val Subtype.val
  have hrw (i : Fin N) : spin (b i) = if i ∈ s then -1 else 1 := by
    cases h : b i <;> simp [spin, s, h]
  have hsign : (-1 : ℝ) ^ s.card = 1 := by
    unfold evenSpin at hb
    simp only [hrw, prod_ite, prod_const, filter_mem_eq_inter, univ_inter] at hb
    simpa only [one_pow, mul_one] using hb
  have he : Even s.card := by
    by_contra ho
    rw [(Nat.not_even_iff_odd.mp ho).neg_one_pow] at hsign
    norm_num at hsign
  have hsub : Qsᵀ = -Qs := by
    change (Q.submatrix Subtype.val Subtype.val)ᵀ = _
    rw [transpose_submatrix, qReal_skew]
    rfl
  have hp : 0 < Qs.det := skew_det_pos Qs hsub (principal_nonzero hN s he)
  have hc : 0 < (1 + Q).det := one_plus_skew_det_pos _ (qReal_skew N)
  have hmatrix : (D+K)*(1+Q) =
      diagonal (fun i => 2 * spin (b i)) * of (s.piecewise Q.row (row (1 : Matrix _ _ ℝ))) := by
    rw [add_mul, real_cayley_eq hN]
    ext i j
    simp only [D, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.of_apply, Finset.piecewise, hrw]
    split_ifs
    · change -1 * ((1 : Matrix (Fin N) (Fin N) ℝ) i j + Q i j) +
          ((1 : Matrix (Fin N) (Fin N) ℝ) i j - Q i j) = (2 * -1) * Q i j
      ring
    · change 1 * ((1 : Matrix (Fin N) (Fin N) ℝ) i j + Q i j) +
          ((1 : Matrix (Fin N) (Fin N) ℝ) i j - Q i j) = (2 * 1) * (1 : Matrix (Fin N) (Fin N) ℝ) i j
      ring
  have hdet := congrArg Matrix.det hmatrix
  rw [det_mul, det_mul, det_diagonal, det_piecewise_one_eq_submatrix_det, prod_mul_distrib,
    prod_const, card_univ, Fintype.card_fin, hb, mul_one] at hdet
  change 0 < (D+K).det
  have h : 0 < (D+K).det * (1+Q).det := by
    rw [hdet]
    exact mul_pos (by positivity) hp
  exact pos_of_mul_pos_left h hc.le

end
end GasPositivity

theorem OMA.solution : OMA.R_mo_460013_R1.H1 := by
  intro m b hb
  have hn : 0 < OMA.S_mo_460013.side m := by
    unfold OMA.S_mo_460013.side
    omega
  let _ : NeZero (OMA.S_mo_460013.side m) := ⟨hn.ne'⟩
  rw [← OMA.R_mo_460013_R1.gas_identity hn b]
  exact GasPositivity.positive_det hn b hb
