import OMAStatements.S_mo_285259

/- Crux. For every n d r k : ℕ with 0 < n and r ≤ n, and every nonzero
degree-d homogeneous polynomial f in the symmetric n by n entries over ℂ,
if there is a polynomial g outside the vanishing ideal of the symmetric
rank-at-most-r locus with g * f in its k-th ordinary power, then
k ≤ (d / n) * (n - r) + (d % n - r).

Use the congruence parametrization P * diagonal(z) * Pᵀ. For every set S
of r diagonal positions the least degree in the z variables outside S
is at least k. A monomial of total z degree d gives the bound by choosing
S using its exponents. The witness on the unrestricted side is the
product of d / n full determinants and the leading minor of size d % n.
The minor criterion is the one used in the MathOverflow answer citing
Sullivant, Corollary 5.7 and Theorem 5.8. -/

open scoped BigOperators
open OMA.S_mo_285259
open Matrix MvPolynomial

namespace Mo285259

private theorem exponent_bound {n d r : ℕ} (hr : r ≤ n)
    (a : Fin n → ℕ) (ha : ∑ i, a i = d) :
    ∃ S : Finset (Fin n), S.card = r ∧
      ∑ i ∈ Sᶜ, a i ≤ (d / n) * (n - r) + (d % n - r) := by
  classical
  let q := d / n
  let s := d % n
  have hd : q * n + s = d := by
    dsimp [q, s]
    rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
  let T : Finset (Fin n) := Finset.univ.filter fun i => q < a i
  by_cases hT : r ≤ T.card
  · obtain ⟨S, hST, hS⟩ := Finset.exists_subset_card_eq hT
    refine ⟨S, hS, ?_⟩
    have hsum : r * (q + 1) ≤ ∑ i ∈ S, a i := by
      rw [← hS, ← Nat.nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp (hST hi)).2
    have hpart := Finset.sum_add_sum_compl S a
    rw [ha] at hpart
    change ∑ i ∈ Sᶜ, a i ≤ q * (n - r) + (s - r)
    have hqr : q * (n - r) + q * r = q * n := by rw [← Nat.mul_add, Nat.sub_add_cancel hr]
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm r q] at hsum
    omega
  · have hcard : n - r ≤ Tᶜ.card := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    obtain ⟨U, hUT, hU⟩ := Finset.exists_subset_card_eq hcard
    refine ⟨Uᶜ, ?_, ?_⟩
    · rw [Finset.card_compl, Fintype.card_fin, hU]
      omega
    rw [compl_compl]
    have hsum : (∑ i ∈ U, a i) ≤ (n - r) * q := by
      rw [← hU, ← Nat.nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro i hi
      have hnot : i ∉ T := Finset.mem_compl.mp (hUT hi)
      simpa [T] using hnot
    change ∑ i ∈ U, a i ≤ q * (n - r) + (s - r)
    rw [Nat.mul_comm (n - r) q] at hsum
    omega

private noncomputable def congruenceEntries {n : ℕ} {R : Type*} [CommSemiring R]
    (P : Matrix (Fin n) (Fin n) R) (z : Fin n → R) : Sym2 (Fin n) → R :=
  Sym2.lift ⟨fun i j => ∑ a, P i a * z a * P j a, fun i j => by
    apply Finset.sum_congr rfl
    intro a _
    ac_rfl⟩

private theorem congruenceEntries_mk {n : ℕ} {R : Type*} [CommSemiring R]
    (P : Matrix (Fin n) (Fin n) R) (z : Fin n → R) (i j : Fin n) :
    congruenceEntries P z (Sym2.mk i j) = ∑ a, P i a * z a * P j a := rfl

private theorem congruenceEntries_matrix {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) :
    symmetricMatrixOfEntries (congruenceEntries P z) = P * diagonal z * Pᵀ := by
  ext i j
  simp [symmetricMatrixOfEntries, congruenceEntries_mk, Matrix.mul_apply,
    ← Matrix.mul_apply, Matrix.mul_diagonal]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]

private theorem symmetric_diagonal {n : ℕ} (x : Sym2 (Fin n) → ℂ) :
    ∃ (P : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ),
      x = congruenceEntries P z ∧
      (symmetricMatrixOfEntries x).rank = (diagonal z).rank := by
  let A := symmetricMatrixOfEntries x
  let B := A.toBilin'
  let b : Module.Basis (Fin n) ℂ (Fin n → ℂ) := Pi.basisFun ℂ (Fin n)
  have hA : A.IsSymm := by
    ext i j
    exact congrArg x Sym2.eq_swap
  letI : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  have hex := LinearMap.BilinForm.exists_orthogonal_basis (K := ℂ) (V := Fin n → ℂ) (B := B)
    (LinearMap.BilinForm.isSymm_iff.mp (Matrix.isSymm_toBilin'_iff_isSymm.mpr hA))
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hex
  obtain ⟨v, hv⟩ := hex
  let P : Matrix (Fin n) (Fin n) ℂ := (v.toMatrix b)ᵀ
  let z : Fin n → ℂ := fun i => B (v i) (v i)
  have hdiag : B.toMatrix v = diagonal z := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [z, LinearMap.BilinForm.toMatrix_apply]
    · simp [LinearMap.BilinForm.toMatrix_apply, Matrix.diagonal_apply_ne _ h, hv h]
  have hmat : P * diagonal z * Pᵀ = A := by
    rw [← hdiag, show Pᵀ = v.toMatrix b by simp [P],
      LinearMap.BilinForm.toMatrix_mul_basis_toMatrix]
    simp [B, b, LinearMap.BilinForm.toMatrix_basisFun]
  have hdet : (v.toMatrix b).det ≠ 0 :=
    (Matrix.isUnit_det_of_right_inverse (Module.Basis.toMatrix_mul_toMatrix_flip v b)).ne_zero
  have hP : P.det ≠ 0 := by simpa [P] using hdet
  refine ⟨P, z, ?_, ?_⟩
  · funext p
    induction p using Sym2.inductionOn with
    | _ i j =>
      have hh := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j)
        ((congruenceEntries_matrix P z).trans hmat)
      exact hh.symm
  change A.rank = _
  rw [← hmat, Matrix.rank_mul_eq_left_of_det_ne_zero _ _ (by simpa using hP),
    Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hP]

private theorem symmetric_diagonal_on {n : ℕ} (x : Sym2 (Fin n) → ℂ)
    (S : Finset (Fin n)) (hr : (symmetricMatrixOfEntries x).rank ≤ S.card) :
    ∃ (P : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ),
      x = congruenceEntries P z ∧ ∀ i ∉ S, z i = 0 := by
  classical
  obtain ⟨P, z, hx, hz⟩ := symmetric_diagonal x
  rw [hz, Matrix.rank_diagonal] at hr
  obtain ⟨U, hUS, hU⟩ := Finset.exists_subset_card_eq hr
  let e : {i // i ∈ U} ≃ {i // z i ≠ 0} :=
    Fintype.equivOfCardEq (by simpa using hU)
  let p := e.extendSubtype
  refine ⟨Matrix.of fun i j => P i (p j), z ∘ p, ?_, ?_⟩
  · rw [hx]
    funext a
    induction a using Sym2.inductionOn with
    | _ i j =>
      simp only [congruenceEntries_mk, Matrix.of_apply, Function.comp_apply]
      exact (Equiv.sum_comp p (fun j' => P i j' * z j' * P j j')).symm
  · intro i hi
    exact not_ne_iff.mp (e.extendSubtype_not_mem i (fun h => hi (hUS h)))

private theorem congruenceEntries_rank_le {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ)
    (z : Fin n → ℂ) (S : Finset (Fin n)) (hz : ∀ i ∉ S, z i = 0) :
    (symmetricMatrixOfEntries (congruenceEntries P z)).rank ≤ S.card := by
  classical
  rw [congruenceEntries_matrix]
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ?_)
  rw [Matrix.rank_diagonal, ← Fintype.card_coe S]
  exact Fintype.card_le_of_injective
    (fun i : {i // z i ≠ 0} => (⟨i, by by_contra h; exact i.property (hz i h)⟩ : S))
    (fun i j h => Subtype.ext (congrArg (fun j : S => j.val) h))

private abbrev EntryPoly (n : ℕ) := MvPolynomial (Fin n × Fin n) ℂ
private abbrev DiagPoly (n : ℕ) := MvPolynomial (Fin n) (EntryPoly n)

private noncomputable def diagParam (n : ℕ) :
    MvPolynomial (Sym2 (Fin n)) ℂ →+* DiagPoly n :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
    (congruenceEntries (Matrix.of fun i j => MvPolynomial.C (MvPolynomial.X (i, j)))
      MvPolynomial.X)

private noncomputable def specialize {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ)
    (z : Fin n → ℂ) : DiagPoly n →+* ℂ :=
  MvPolynomial.eval₂Hom (MvPolynomial.eval fun ij => P ij.1 ij.2) z

private theorem specialize_diagParam {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ)
    (z : Fin n → ℂ) (f : MvPolynomial (Sym2 (Fin n)) ℂ) :
    specialize P z (diagParam n f) = MvPolynomial.eval (congruenceEntries P z) f := by
  rw [diagParam, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left]
  change MvPolynomial.eval₂ _ _ f = MvPolynomial.eval₂ (RingHom.id ℂ) _ f
  congr 1
  · ext c
    simp [specialize]
  · funext p
    induction p using Sym2.inductionOn with
    | _ i j => simp [specialize, congruenceEntries_mk, ← MvPolynomial.coe_eval₂Hom]

private theorem complex_eval_zero {σ : Type*} [Finite σ] (p : MvPolynomial σ ℂ)
    (h : ∀ x, MvPolynomial.eval x p = 0) : p = 0 := by
  have hp : p ∈ MvPolynomial.vanishingIdeal ℂ
      (MvPolynomial.zeroLocus ℂ (⊥ : Ideal (MvPolynomial σ ℂ))) := by
    exact fun x _ => h x
  rwa [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, Ideal.radical_bot_of_isReduced,
    Ideal.mem_bot] at hp

private theorem specialize_detects_zero {n : ℕ} (p : DiagPoly n)
    (h : ∀ P z, specialize P z p = 0) : p = 0 := by
  apply MvPolynomial.ext
  intro a
  rw [MvPolynomial.coeff_zero]
  apply complex_eval_zero
  intro x
  have hmap : MvPolynomial.map (MvPolynomial.eval x) p = 0 := by
    apply complex_eval_zero
    intro z
    rw [MvPolynomial.eval_map]
    exact h (Matrix.of fun i j => x (i, j)) z
  simpa [MvPolynomial.coeff_map] using congrArg (MvPolynomial.coeff a) hmap

private noncomputable def scale {n : ℕ} (S : Finset (Fin n)) :
    DiagPoly n →+* Polynomial (DiagPoly n) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    fun i => Polynomial.C (MvPolynomial.X i) * (if i ∈ S then 1 else Polynomial.X)

private def cut {n : ℕ} (S : Finset (Fin n)) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun i => if i ∈ S then z i else 0

private theorem specialize_scale_zero {n : ℕ} (S : Finset (Fin n))
    (P : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) (p : DiagPoly n) :
    specialize P z ((scale S p).coeff 0) = specialize P (cut S z) p := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  change specialize P z ((Polynomial.evalRingHom 0) (scale S p)) = _
  rw [scale, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left,
    MvPolynomial.eval₂_comp_left]
  rw [specialize, MvPolynomial.coe_eval₂Hom]
  congr 1
  · ext c <;> simp [specialize, RingHom.comp_apply]
  · funext i
    by_cases hi : i ∈ S <;> simp [specialize, cut, hi]

private theorem scale_monomial {n : ℕ} (S : Finset (Fin n)) (a : Fin n →₀ ℕ)
    (c : EntryPoly n) :
    scale S (MvPolynomial.monomial a c) =
      Polynomial.monomial (∑ i ∈ Sᶜ, a i) (MvPolynomial.monomial a c) := by
  have hp : (∏ i : Fin n, (if i ∈ S then 1 else
      (Polynomial.X : Polynomial (DiagPoly n))) ^ a i) =
      Polynomial.X ^ ∑ i ∈ Sᶜ, a i := by
    rw [← Finset.prod_pow_eq_pow_sum]
    symm
    refine (Finset.prod_congr rfl fun i hi => ?_).trans
      (Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_)
    · rw [if_neg (Finset.mem_compl.mp hi)]
    · simp [show i ∈ S by simpa using hi]
  rw [scale, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_pow,
    ← Polynomial.C_mul_X_pow_eq_monomial, MvPolynomial.monomial_eq, Finsupp.prod_pow]
  simp only [RingHom.comp_apply, mul_pow, Finset.prod_mul_distrib, ← map_pow,
    ← map_prod, hp, ← mul_assoc, ← map_mul]

private theorem coeff_scale {n : ℕ} (S : Finset (Fin n)) (p : DiagPoly n)
    (a : Fin n →₀ ℕ) (j : ℕ) :
    MvPolynomial.coeff a ((scale S p).coeff j) =
      if j = ∑ i ∈ Sᶜ, a i then MvPolynomial.coeff a p else 0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial b c =>
    rw [scale_monomial]
    by_cases hab : a = b
    · subst b
      by_cases hj : j = ∑ i ∈ Sᶜ, a i <;> simp [Polynomial.coeff_monomial, eq_comm, hj]
    · simp [Polynomial.coeff_monomial, MvPolynomial.coeff_monomial, hab, Ne.symm hab,
        apply_ite]
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add, MvPolynomial.coeff_add, hp, hq]
    split <;> simp

private theorem symmetric_order_bound {n d r k : ℕ} (hn : 0 < n) (hr : r ≤ n)
    {f : MvPolynomial (Sym2 (Fin n)) ℂ} (hf : f ≠ 0) (hd : f.IsHomogeneous d)
    (h : vanishesToOrder (rankIdeal symmetricMatrixOfEntries r) k f) :
    k ≤ (d / n) * (n - r) + (d % n - r) := by
  classical
  let F := diagParam n f
  have hF : F ≠ 0 := by
    intro hz
    apply hf
    apply complex_eval_zero
    intro x
    obtain ⟨P, z, hx, _⟩ := symmetric_diagonal x
    rw [hx, ← specialize_diagParam, show diagParam n f = 0 from hz, map_zero]
  have hhom : F.IsHomogeneous d := by
    simp only [F, diagParam, MvPolynomial.coe_eval₂Hom]
    rw [← one_mul d]
    apply hd.eval₂
    · intro c
      exact MvPolynomial.isHomogeneous_C _ _
    · intro p
      induction p using Sym2.inductionOn with
      | _ i j =>
        rw [congruenceEntries_mk]
        apply MvPolynomial.IsHomogeneous.sum
        intro a ha
        simpa using ((MvPolynomial.isHomogeneous_X (EntryPoly n) a).C_mul
          (MvPolynomial.X (i, a))).mul (MvPolynomial.isHomogeneous_C (Fin n)
          (MvPolynomial.X (j, a) : EntryPoly n))
  obtain ⟨a, ha⟩ := MvPolynomial.exists_coeff_ne_zero hF
  have had : ∑ i, a i = d := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hhom ha
  obtain ⟨S, hS, hbound⟩ := exponent_bound hr a had
  let Φ := (scale S).comp (diagParam n)
  let I := rankIdeal (@symmetricMatrixOfEntries n) r
  let J : Ideal (Polynomial (DiagPoly n)) := Ideal.span {Polynomial.X}
  have hincl : Ideal.map Φ I ≤ J := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro p hp
    change Φ p ∈ J
    apply Ideal.mem_span_singleton.mpr
    rw [← pow_one (Polynomial.X : Polynomial (DiagPoly n)), Polynomial.X_pow_dvd_iff]
    intro j hj
    have : j = 0 := by omega
    subst j
    apply specialize_detects_zero
    intro P z
    change specialize P z ((scale S (diagParam n p)).coeff 0) = 0
    rw [specialize_scale_zero, specialize_diagParam]
    apply hp
    rw [← hS]
    exact congruenceEntries_rank_le P (cut S z) S (by
      intro i hi
      simp [cut, hi])
  obtain ⟨g, hg, hgf⟩ := h
  have hg0 : (Φ g).coeff 0 ≠ 0 := by
    intro h0
    apply hg
    intro x hx
    change (symmetricMatrixOfEntries x).rank ≤ r at hx
    rw [← hS] at hx
    obtain ⟨P, z, he, hz⟩ := symmetric_diagonal_on x S hx
    have hcut : cut S z = z := by
      funext i
      by_cases hi : i ∈ S <;> simp [cut, hi, hz]
    change MvPolynomial.eval x g = 0
    rw [he, ← specialize_diagParam P z g, ← hcut, ← specialize_scale_zero,
      show (scale S (diagParam n g)).coeff 0 = 0 from h0, map_zero]
  have hprod : Φ (g * f) ∈ J ^ k := by
    apply (pow_le_pow_left' hincl k)
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hgf
  change Φ (g * f) ∈ Ideal.span ({Polynomial.X} : Set (Polynomial (DiagPoly n))) ^ k at hprod
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff,
    map_mul] at hprod
  have hfcoeff : (Φ f).coeff (∑ i ∈ Sᶜ, a i) ≠ 0 := by
    intro hzero
    have hcoeff := coeff_scale S F a (∑ i ∈ Sᶜ, a i)
    change (scale S F).coeff _ = 0 at hzero
    rw [hzero, MvPolynomial.coeff_zero, if_pos rfl] at hcoeff
    exact ha hcoeff.symm
  have hf0 : Φ f ≠ 0 := fun hzero => hfcoeff (by rw [hzero, Polynomial.coeff_zero])
  have hm : k ≤ (Φ g * Φ f).natTrailingDegree :=
    Polynomial.le_natTrailingDegree (mul_ne_zero
      (fun hzero => hg0 (by rw [hzero, Polynomial.coeff_zero])) hf0) hprod
  rw [Polynomial.natTrailingDegree_mul
    (fun hzero => hg0 (by rw [hzero, Polynomial.coeff_zero])) hf0,
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hg0), zero_add] at hm
  exact hm.trans ((Polynomial.natTrailingDegree_le_of_ne_zero hfcoeff).trans hbound)

private noncomputable def principalMinor (n k : ℕ) (hk : k ≤ n) : EntryPoly n :=
  (Matrix.of fun i j : Fin k => MvPolynomial.X (Fin.castLE hk i, Fin.castLE hk j)).det

private theorem principalMinor_homogeneous {n k : ℕ} (hk : k ≤ n) :
    (principalMinor n k hk).IsHomogeneous k := by
  classical
  unfold principalMinor
  rw [Matrix.det_apply']
  apply MvPolynomial.IsHomogeneous.sum
  intro e he
  have hprod : (∏ i : Fin k, (MvPolynomial.X (Fin.castLE hk (e i), Fin.castLE hk i) :
      EntryPoly n)).IsHomogeneous k := by
    convert (MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun i : Fin k => (MvPolynomial.X (Fin.castLE hk (e i), Fin.castLE hk i) : EntryPoly n))
      (fun _ => (1 : ℕ)) (fun i _ => MvPolynomial.isHomogeneous_X _ _)) using 1
    simp
  simpa using hprod.C_mul (((Equiv.Perm.sign e : ℤ) : ℂ))

private theorem principalMinor_eval {n k : ℕ} (hk : k ≤ n) (x : Fin n × Fin n → ℂ) :
    MvPolynomial.eval x (principalMinor n k hk) =
      ((matrixOfEntries x).submatrix (Fin.castLE hk) (Fin.castLE hk)).det := by
  unfold principalMinor
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [matrixOfEntries]

private theorem principalMinor_one {n k : ℕ} (hk : k ≤ n) :
    MvPolynomial.eval (fun p : Fin n × Fin n => (1 : Matrix (Fin n) (Fin n) ℂ) p.1 p.2)
      (principalMinor n k hk) = 1 := by
  rw [principalMinor_eval]
  have heq : (matrixOfEntries (fun p : Fin n × Fin n =>
      (1 : Matrix (Fin n) (Fin n) ℂ) p.1 p.2)).submatrix (Fin.castLE hk)
      (Fin.castLE hk) = 1 := by
    ext i j
    simp [matrixOfEntries, Matrix.one_apply, Fin.castLE_inj]
  rw [heq, Matrix.det_one]

private noncomputable def genericMatrix (n : ℕ) : Matrix (Fin n) (Fin n) (EntryPoly n) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

private theorem larger_minor_mem {n r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hr : r < Fintype.card ι) (row col : ι → Fin n) :
    ((genericMatrix n).submatrix row col).det ∈ rankIdeal (@matrixOfEntries n) r := by
  intro x hx
  change (matrixOfEntries x).rank ≤ r at hx
  change MvPolynomial.eval x _ = 0
  rw [RingHom.map_det]
  have he : (((genericMatrix n).submatrix row col).map (MvPolynomial.eval x)) =
      (matrixOfEntries x).submatrix row col := by
    ext i j
    simp [genericMatrix, matrixOfEntries]
  change (((genericMatrix n).submatrix row col).map (MvPolynomial.eval x)).det = 0
  rw [he]
  by_contra h
  have hsize := Matrix.rank_of_det_ne_zero h
  have hle := Matrix.rank_submatrix_le (matrixOfEntries x) row col
  omega

private theorem block_det_mul {R ι κ : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι R) (B : Matrix ι κ R) (C : Matrix κ ι R) (D : Matrix κ κ R) :
    A.det ^ Fintype.card κ * (Matrix.fromBlocks A B C D).det =
      A.det * (A.det • D - C * A.adjugate * B).det := by
  let L : Matrix (ι ⊕ κ) (ι ⊕ κ) R :=
    Matrix.fromBlocks 1 0 (-(C * A.adjugate)) (A.det • 1)
  have h : L * Matrix.fromBlocks A B C D =
      Matrix.fromBlocks A B 0 (A.det • D - C * A.adjugate * B) := by
    simp [L, Matrix.fromBlocks_multiply, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.adjugate_mul, Matrix.mul_smul, sub_eq_add_neg, add_comm]
  have hh := congrArg Matrix.det h
  simpa [L, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_smul] using hh

private theorem det_mem_ideal_pow {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (I : Ideal R) (M : Matrix ι ι R) (hM : ∀ i j, M i j ∈ I) :
    M.det ∈ I ^ Fintype.card ι := by
  classical
  rw [Matrix.det_apply']
  apply Submodule.sum_mem
  intro e _
  apply Ideal.mul_mem_left
  have hh := Ideal.prod_mem_prod (s := (Finset.univ : Finset ι)) (I := fun _ => I)
    (x := fun i => M (e i) i)
  simpa using hh (fun i _ => hM (e i) i)

private noncomputable def rankPoint {n : ℕ} (r : ℕ) : Fin n × Fin n → ℂ :=
  fun ij => Matrix.diagonal (fun i : Fin n => if i.val < r then (1 : ℂ) else 0) ij.1 ij.2

private theorem rankPoint_rank {n r : ℕ} (hr : r ≤ n) :
    (matrixOfEntries (@rankPoint n r)).rank = r := by
  classical
  change (Matrix.diagonal (fun i : Fin n => if i.val < r then (1 : ℂ) else 0)).rank = r
  rw [Matrix.rank_diagonal]
  let e : Fin r ≃ {i : Fin n // (if i.val < r then (1 : ℂ) else 0) ≠ 0} :=
    { toFun := fun i => ⟨Fin.castLE hr i, by simp [i.isLt]⟩
      invFun := fun i => ⟨i.val.val, by simpa using i.property⟩
      left_inv := fun i => rfl
      right_inv := fun i => rfl }
  simpa using (Fintype.card_congr e).symm

private theorem principalMinor_rankPoint {n r : ℕ} (hr : r ≤ n) :
    MvPolynomial.eval (rankPoint r) (principalMinor n r hr) = 1 := by
  rw [principalMinor_eval]
  have heq : (matrixOfEntries (rankPoint r)).submatrix (Fin.castLE hr) (Fin.castLE hr) = 1 := by
    ext i j
    simp [matrixOfEntries, rankPoint, Matrix.diagonal_apply, Matrix.one_apply,
      Fin.castLE_inj, i.isLt]
  rw [heq, Matrix.det_one]

private theorem principalMinor_mem_pow {n k r : ℕ} (hk : k ≤ n) (hr : r ≤ n) :
    principalMinor n r hr ^ (k - r) * principalMinor n k hk ∈
      rankIdeal (@matrixOfEntries n) r ^ (k - r) := by
  classical
  by_cases hrk : r ≤ k
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hrk
    rw [Nat.add_sub_cancel_left]
    let p : Fin r → Fin n := Fin.castLE hr
    let q : Fin l → Fin n := fun i => Fin.castLE hk (Fin.natAdd r i)
    let A := (genericMatrix n).submatrix p p
    let B := (genericMatrix n).submatrix p q
    let C := (genericMatrix n).submatrix q p
    let D := (genericMatrix n).submatrix q q
    let E := A.det • D - C * A.adjugate * B
    have hA : A.det = principalMinor n r hr := rfl
    have hAnz : A.det ≠ 0 := by
      rw [hA]
      intro h
      have he := principalMinor_one hr
      simp [h] at he
    have hfull : (Matrix.fromBlocks A B C D).det = principalMinor n (r + l) hk := by
      let M := (genericMatrix n).submatrix (Fin.castLE hk) (Fin.castLE hk)
      have hM : Matrix.fromBlocks A B C D = M.submatrix finSumFinEquiv finSumFinEquiv := by
        ext i j
        cases i <;> cases j <;> rfl
      rw [hM, Matrix.det_submatrix_equiv_self]
      rfl
    have hE : ∀ i j, E i j ∈ rankIdeal (@matrixOfEntries n) r := by
      intro i j
      let B' := B.submatrix id (fun _ : Fin 1 => j)
      let C' := C.submatrix (fun _ : Fin 1 => i) id
      let D' := D.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)
      have hborder : Matrix.fromBlocks A B' C' D' =
          (genericMatrix n).submatrix (Sum.elim p (fun _ : Fin 1 => q i))
            (Sum.elim p (fun _ : Fin 1 => q j)) := by
        ext u v
        cases u <;> cases v <;> rfl
      have hmem : (Matrix.fromBlocks A B' C' D').det ∈
          rankIdeal (@matrixOfEntries n) r := by
        rw [hborder]
        exact larger_minor_mem (by simp) _ _
      have hentry : (A.det • D' - C' * A.adjugate * B') 0 0 = E i j := by
        simp [E, B', C', D', Matrix.mul_apply]
      have hid := block_det_mul A B' C' D'
      rw [Fintype.card_fin, pow_one, Matrix.det_fin_one, hentry] at hid
      exact (mul_left_cancel₀ hAnz hid) ▸ hmem
    have hid := block_det_mul A B C D
    rw [Fintype.card_fin, hfull, hA] at hid
    rw [hid]
    apply Ideal.mul_mem_left
    simpa [E, hA] using det_mem_ideal_pow _ E hE
  · simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hrk)]

private theorem unrestricted_witness {n d : ℕ} (hn : 0 < n) :
    ∃ f : EntryPoly n, f ≠ 0 ∧ f.IsHomogeneous d ∧
      ∀ r : ℕ, r ≤ n →
        vanishesToOrder (rankIdeal matrixOfEntries r)
          ((d / n) * (n - r) + (d % n - r)) f := by
  let q := d / n
  let s := d % n
  have hs : s ≤ n := (Nat.mod_lt d hn).le
  let A := principalMinor n n le_rfl
  let B := principalMinor n s hs
  let F := A ^ q * B
  refine ⟨F, ?_, ?_, ?_⟩
  · intro h
    have he := congrArg (MvPolynomial.eval (fun p : Fin n × Fin n =>
      (1 : Matrix (Fin n) (Fin n) ℂ) p.1 p.2)) h
    simp [F, A, B, principalMinor_one] at he
  · have h := ((principalMinor_homogeneous (n := n) le_rfl).pow q).mul
        (principalMinor_homogeneous hs)
    change F.IsHomogeneous (n * q + s) at h
    have heq : n * q + s = d := by
      dsimp [q, s]
      rw [Nat.add_comm, Nat.mod_add_div]
    rwa [heq] at h
  · intro r hr
    let I := rankIdeal (@matrixOfEntries n) r
    let G := principalMinor n r hr
    refine ⟨(G ^ (n - r)) ^ q * G ^ (s - r), ?_, ?_⟩
    · intro h
      have he : MvPolynomial.eval (rankPoint r) ((G ^ (n - r)) ^ q * G ^ (s - r)) = 0 :=
        h _ (le_of_eq (rankPoint_rank hr))
      simp [G, principalMinor_rankPoint] at he
    · have hA : G ^ (n - r) * A ∈ I ^ (n - r) :=
        principalMinor_mem_pow le_rfl hr
      have hB : G ^ (s - r) * B ∈ I ^ (s - r) :=
        principalMinor_mem_pow hs hr
      have hpow := Ideal.pow_mem_pow hA q
      rw [← pow_mul, Nat.mul_comm (n - r) q] at hpow
      have hmul := Ideal.mul_mem_mul hpow hB
      rw [← pow_add] at hmul
      change ((G ^ (n - r)) ^ q * G ^ (s - r)) * F ∈ I ^ (q * (n - r) + (s - r))
      simpa [F, mul_pow, mul_left_comm, mul_comm, mul_assoc] using hmul

end Mo285259

theorem OMA.solution : type_of% @OMA.S_mo_285259.main := by
  intro n d hn m h
  obtain ⟨f, hf, hd, horder⟩ := h
  obtain ⟨F, hF, hD, hbounds⟩ := Mo285259.unrestricted_witness (d := d) hn
  refine ⟨F, hF, hD, fun r hr hrn => ?_⟩
  have hle := Mo285259.symmetric_order_bound hn hrn hf hd (horder r hr hrn)
  obtain ⟨G, hG, hGF⟩ := hbounds r hrn
  exact ⟨G, hG, Ideal.pow_le_pow_right hle hGF⟩
