import OMAStatements.S_mo_484430
import Mathlib
-- Credit: @pankajarm

open scoped BigOperators
open Polynomial

namespace OMA.P484430
open OMA.S_mo_484430
lemma G {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] (b : Module.Basis ι ℤ A) (a : A) :
    Nonempty (Cokernel (Algebra.leftMulMatrix b a) ≃ₗ[ℤ] A ⧸ Ideal.span {a}) := by
  have e1 : (A ⧸ ((Ideal.span {a} : Ideal A).restrictScalars ℤ)) ≃ₗ[ℤ] A ⧸ Ideal.span {a} :=
    Submodule.Quotient.restrictScalarsEquiv ℤ _
  have hr : Submodule.map b.equivFun.symm.toLinearMap (LinearMap.range (Algebra.leftMulMatrix b a).mulVecLin)
      = (Ideal.span {a} : Ideal A).restrictScalars ℤ := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.restrictScalars_mem,
      Ideal.mem_span_singleton']
    constructor
    · rintro ⟨y, ⟨v, rfl⟩, rfl⟩
      refine ⟨b.equivFun.symm v, ?_⟩
      apply b.equivFun.injective
      rw [mul_comm]
      simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, Matrix.mulVecLin_apply]
      have hv : v = b.repr (b.equivFun.symm v) := by
        funext i; rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
      conv_rhs => rw [hv]
      rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_mulVec_repr, Module.Basis.equivFun_apply]
      rfl
    · rintro ⟨c, rfl⟩
      refine ⟨b.equivFun (a * c), ⟨b.equivFun c, ?_⟩, ?_⟩
      · simp only [Matrix.mulVecLin_apply]
        rw [Algebra.leftMulMatrix_apply, Module.Basis.equivFun_apply, Module.Basis.equivFun_apply,
          LinearMap.toMatrix_mulVec_repr]
        simp
      · simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, mul_comm]
  exact ⟨(Submodule.Quotient.equiv _ _ b.equivFun.symm hr).trans e1⟩


noncomputable def bas (g : ℤ[X]) (hg : g.Monic) (m : ℕ) (hm : g.natDegree = m) :
    Module.Basis (Fin m) ℤ (AdjoinRoot g) :=
  (AdjoinRoot.powerBasis' hg).basis.reindex (finCongr hm)

lemma bas_apply (g : ℤ[X]) (hg : g.Monic) (m : ℕ) (hm : g.natDegree = m) (j : Fin m) :
    bas g hg m hm j = AdjoinRoot.mk g (X ^ (j : ℕ)) := by
  simp [bas, PowerBasis.coe_basis]
  rfl

lemma bas_repr (g : ℤ[X]) (hg : g.Monic) (m : ℕ) (hm : g.natDegree = m) (q : ℤ[X]) (i : Fin m) :
    (bas g hg m hm).repr (AdjoinRoot.mk g q) i = (q %ₘ g).coeff i := by
  simp [bas]
  rfl

lemma comp_entry (g : ℤ[X]) (hg : g.Monic) (m : ℕ) (hm : g.natDegree = m) (i j : Fin m) :
    Algebra.leftMulMatrix (bas g hg m hm) (AdjoinRoot.root g) i j =
      if j.val + 1 = m then -g.coeff i else if i.val = j.val + 1 then 1 else 0 := by
  rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, bas_apply]
  simp only [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', ← AdjoinRoot.mk_X, ← map_mul,
    ← pow_succ', bas_repr]
  have hdeg : g.degree = m := by rw [degree_eq_natDegree hg.ne_zero, hm]
  split_ifs with h1 h2
  · have : X ^ (j.val + 1) %ₘ g = X ^ (j.val + 1) - g := by
      rw [h1]
      refine (div_modByMonic_unique 1 _ hg ⟨by ring, ?_⟩).2
      rw [hdeg]
      have := degree_sub_lt_left (p := (X ^ m : ℤ[X])) (q := g) (by rw [degree_X_pow, hdeg])
        (pow_ne_zero m X_ne_zero) (by rw [leadingCoeff_X_pow, hg.leadingCoeff])
      rwa [degree_X_pow] at this
    rw [this, coeff_sub, coeff_X_pow, if_neg (by omega)]
    simp
  · have hj : j.val + 1 < m := by omega
    rw [(modByMonic_eq_self_iff hg).mpr (by rw [degree_X_pow, hdeg]; exact_mod_cast hj),
      coeff_X_pow, if_pos h2]
  · have hj : j.val + 1 < m := by omega
    rw [(modByMonic_eq_self_iff hg).mpr (by rw [degree_X_pow, hdeg]; exact_mod_cast hj),
      coeff_X_pow, if_neg h2]


open OMA.S_mo_484430

lemma G' {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] (M : Matrix ι ι ℤ)
    (b : Module.Basis ι ℤ A) (a : A) (hM : M = Algebra.leftMulMatrix b a) :
    Nonempty (Cokernel M ≃ₗ[ℤ] A ⧸ Ideal.span {a}) := by
  subst hM; exact G b a

lemma Q (g q : ℤ[X]) : Nonempty (((ℤ[X] ⧸ Ideal.span {g}) ⧸
    Ideal.span {Ideal.Quotient.mk (Ideal.span {g}) q}) ≃+*
    ℤ[X] ⧸ (Ideal.span {g} ⊔ Ideal.span {q})) := by
  have h : Ideal.span {Ideal.Quotient.mk (Ideal.span {g}) q} =
      (Ideal.span {q}).map (Ideal.Quotient.mk (Ideal.span {g})) := by
    rw [Ideal.map_span, Set.image_singleton]
  exact ⟨(Ideal.quotEquivOfEq h).trans (DoubleQuot.quotQuotEquivQuotSup _ _)⟩

lemma Q' (g q : ℤ[X]) : Nonempty ((AdjoinRoot g ⧸ Ideal.span {AdjoinRoot.mk g q}) ≃+
    ℤ[X] ⧸ (Ideal.span {g} ⊔ Ideal.span {q})) := by
  obtain ⟨e⟩ := Q g q
  exact ⟨e.toAddEquiv⟩

lemma jp_coeff_top (r : ℕ) (S : Finset ℕ) (hr : 0 < r) (hrS : r ∈ S) (hS : ∀ j ∈ S, 0 < j ∧ j ≤ r) :
    (jumpPolynomial r S).coeff (2 * r) = 1 := by
  unfold jumpPolynomial
  rw [coeff_sub, finsetSum_coeff, coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero, sub_zero,
    Finset.sum_eq_single r]
  · simp only [coeff_add, coeff_X_pow, if_pos (show 2 * r = r + r by omega), if_neg (show 2 * r ≠ r - r by omega)]
    simp
  · intro j hj hjr
    have := hS j hj
    simp only [coeff_add, coeff_X_pow]
    rw [if_neg (by omega), if_neg (by omega)]; simp
  · intro h; exact absurd hrS h

lemma jp_deg (r : ℕ) (S : Finset ℕ) (hr : 0 < r) (hrS : r ∈ S) (hS : ∀ j ∈ S, 0 < j ∧ j ≤ r) :
    (jumpPolynomial r S).natDegree ≤ 2 * r := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  have hk' : 2 * r < k := by exact_mod_cast hk
  unfold jumpPolynomial
  rw [coeff_sub, finsetSum_coeff, coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero, sub_zero]
  apply Finset.sum_eq_zero
  intro j hj
  have := hS j hj
  simp only [coeff_add, coeff_X_pow]
  rw [if_neg (by omega), if_neg (by omega)]; simp

lemma jp_monic (r : ℕ) (S : Finset ℕ) (hr : 0 < r) (hrS : r ∈ S) (hS : ∀ j ∈ S, 0 < j ∧ j ≤ r) :
    (jumpPolynomial r S).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one _ (jp_deg r S hr hrS hS) (jp_coeff_top r S hr hrS hS)

lemma jp_nd (r : ℕ) (S : Finset ℕ) (hr : 0 < r) (hrS : r ∈ S) (hS : ∀ j ∈ S, 0 < j ∧ j ≤ r) :
    (jumpPolynomial r S).natDegree = 2 * r :=
  natDegree_eq_of_le_of_coeff_ne_zero (jp_deg r S hr hrS hS) (by rw [jp_coeff_top r S hr hrS hS]; norm_num)

lemma cyc_monic (n : ℕ) (hn : 0 < n) : ((X : ℤ[X]) ^ n - 1).Monic := monic_X_pow_sub_C 1 (by omega)
lemma cyc_nd (n : ℕ) : ((X : ℤ[X]) ^ n - 1).natDegree = n := natDegree_X_pow_sub_C

lemma rec_eq (r : ℕ) (S : Finset ℕ) (hr : 0 < r) (hrS : r ∈ S) (hS : ∀ j ∈ S, 0 < j ∧ j ≤ r) :
    recurrenceMatrix r S = Algebra.leftMulMatrix (bas _ (jp_monic r S hr hrS hS) (2 * r) (jp_nd r S hr hrS hS))
      (AdjoinRoot.root _) := by
  ext i j
  rw [comp_entry]
  rfl

lemma shift_eq (n : ℕ) (hn : 0 < n) :
    shift n = Algebra.leftMulMatrix (bas _ (cyc_monic n hn) n (cyc_nd n)) (AdjoinRoot.root _) := by
  ext i j
  rw [comp_entry]
  unfold shift
  have hi := i.isLt
  have hj := j.isLt
  rw [coeff_sub, coeff_X_pow, coeff_one]
  by_cases h1 : j.val + 1 = n
  · rw [if_pos h1, if_neg (show i.val ≠ n by omega), h1, Nat.mod_self]
    by_cases h2 : i.val = 0 <;> simp [h2]
  · rw [if_neg h1, Nat.mod_eq_of_lt (by omega)]

noncomputable def Lt (n : ℕ) (S : Finset ℕ) : ℤ[X] :=
  (2 * (S.card : ℤ)) • (1 : ℤ[X]) - ∑ j ∈ S, ((X : ℤ[X]) ^ j + X ^ (n - j))

lemma lap_eq (n : ℕ) (hn : 0 < n) (S : Finset ℕ) :
    laplacian n S = Algebra.leftMulMatrix (bas _ (cyc_monic n hn) n (cyc_nd n))
      (AdjoinRoot.mk _ (Lt n S)) := by
  unfold laplacian Lt
  rw [shift_eq n hn]
  simp only [map_sub, map_zsmul, map_sum, map_add, map_pow, AdjoinRoot.mk_X, map_one]

lemma rec_pow (n r : ℕ) (S : Finset ℕ) (hr : 0 < r) (hrS : r ∈ S) (hS : ∀ j ∈ S, 0 < j ∧ j ≤ r) :
    (recurrenceMatrix r S) ^ n - 1 = Algebra.leftMulMatrix
      (bas _ (jp_monic r S hr hrS hS) (2 * r) (jp_nd r S hr hrS hS))
      (AdjoinRoot.mk _ ((X : ℤ[X]) ^ n - 1)) := by
  rw [rec_eq r S hr hrS hS]
  simp only [map_sub, map_pow, AdjoinRoot.mk_X, map_one]

lemma key_id (n r : ℕ) (S : Finset ℕ) (hS : ∀ j ∈ S, 0 < j ∧ j ≤ r) (hn : r < n) :
    jumpPolynomial r S + X ^ r * Lt n S + ((X : ℤ[X]) ^ n - 1) * ∑ j ∈ S, (X : ℤ[X]) ^ (r - j) = 0 := by
  have hterm : ∀ j ∈ S, (X : ℤ[X]) ^ r * (X ^ j + X ^ (n - j)) =
      (X ^ (r + j) + X ^ (r - j)) + (X ^ n - 1) * X ^ (r - j) := by
    intro j hj
    have := hS j hj
    have h1 : (X : ℤ[X]) ^ r * X ^ (n - j) = X ^ n * X ^ (r - j) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [mul_add, h1, pow_add]; ring
  have e1 : (X : ℤ[X]) ^ r * Lt n S = ((2 * (S.card : ℤ) : ℤ) : ℤ[X]) * X ^ r -
      ((∑ j ∈ S, ((X : ℤ[X]) ^ (r + j) + X ^ (r - j))) + (X ^ n - 1) * ∑ j ∈ S, (X : ℤ[X]) ^ (r - j)) := by
    unfold Lt
    rw [mul_sub, Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [zsmul_eq_mul, mul_one]; ring
  unfold jumpPolynomial
  rw [e1, eq_intCast C]
  ring

lemma ideal_eq (n r : ℕ) (S : Finset ℕ) (hS : ∀ j ∈ S, 0 < j ∧ j ≤ r) (hn : r < n) :
    Ideal.span {(X : ℤ[X]) ^ n - 1} ⊔ Ideal.span {Lt n S} =
      Ideal.span {jumpPolynomial r S} ⊔ Ideal.span {(X : ℤ[X]) ^ n - 1} := by
  have key := key_id n r S hS hn
  apply le_antisymm
  · apply sup_le le_sup_right
    rw [Ideal.span_singleton_le_iff_mem]
    have hX : (X : ℤ[X]) ^ (n - r) * X ^ r = X ^ n := by rw [← pow_add]; congr 1; omega
    have : Lt n S = -(X ^ (n - r) * jumpPolynomial r S) -
        ((X : ℤ[X]) ^ n - 1) * (X ^ (n - r) * ∑ j ∈ S, (X : ℤ[X]) ^ (r - j) + Lt n S) := by
      linear_combination (X : ℤ[X]) ^ (n - r) * key - Lt n S * hX
    rw [this]
    exact sub_mem (neg_mem (Submodule.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))))
      (Submodule.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
  · apply sup_le _ le_sup_left
    rw [Ideal.span_singleton_le_iff_mem]
    have : jumpPolynomial r S = -(X ^ r * Lt n S) -
        ((X : ℤ[X]) ^ n - 1) * ∑ j ∈ S, (X : ℤ[X]) ^ (r - j) := by
      linear_combination key
    rw [this]
    exact sub_mem (neg_mem (Submodule.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))))
      (Submodule.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))

theorem part1 (n r : ℕ) (S : Finset ℕ) (hr : 0 < r) (hn : 2 * r < n) (hrS : r ∈ S)
    (hS : ∀ j ∈ S, 0 < j ∧ j ≤ r) :
    Nonempty (Cokernel (laplacian n S) ≃ₗ[ℤ] Cokernel ((recurrenceMatrix r S) ^ n - 1)) := by
  have hn0 : 0 < n := by omega
  obtain ⟨e1⟩ := G' (laplacian n S) (bas _ (cyc_monic n hn0) n (cyc_nd n)) (AdjoinRoot.mk _ (Lt n S))
    (lap_eq n hn0 S)
  obtain ⟨e2⟩ := Q' ((X : ℤ[X]) ^ n - 1) (Lt n S)
  obtain ⟨e3⟩ := Q' (jumpPolynomial r S) ((X : ℤ[X]) ^ n - 1)
  obtain ⟨e4⟩ := G' _ (bas _ (jp_monic r S hr hrS hS) (2 * r) (jp_nd r S hr hrS hS))
    (AdjoinRoot.mk _ ((X : ℤ[X]) ^ n - 1)) (rec_pow n r S hr hrS hS)
  have e5 := (Ideal.quotEquivOfEq (ideal_eq n r S hS (by omega))).toAddEquiv
  exact ⟨(e1.toAddEquiv.trans (e2.trans (e5.trans (e3.symm.trans e4.symm.toAddEquiv)))).toIntLinearEquiv⟩

lemma rec11 : recurrenceMatrix 1 {1} = !![0, -1; 1, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [recurrenceMatrix, jumpPolynomial, coeff_X_pow, coeff_X, coeff_one]

lemma rec11_pow (n : ℕ) : (!![0, -1; 1, 2] : Matrix (Fin 2) (Fin 2) ℤ) ^ n =
    !![1 - (n : ℤ), -(n : ℤ); (n : ℤ), 1 + n] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> rfl
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma coker2 (n : ℕ) (hn : 0 < n) :
    Nonempty (Cokernel ((recurrenceMatrix 1 {1}) ^ n - 1) ≃ₗ[ℤ] (ℤ × ZMod n)) := by
  rw [rec11, rec11_pow]
  let φ : (Fin 2 → ℤ) →ₗ[ℤ] ℤ × ZMod n :=
    { toFun := fun w => (w 0 + w 1, ((w 1 : ℤ) : ZMod n))
      map_add' := by intro x y; simp only [Pi.add_apply, Int.cast_add, Prod.mk_add_mk]; ring_nf
      map_smul' := by intro c x; simp [mul_add] }
  have hsurj : Function.Surjective φ := by
    rintro ⟨a, b⟩
    obtain ⟨b', rfl⟩ := ZMod.intCast_surjective b
    exact ⟨![a - b', b'], by simp [φ]⟩
  have hker : LinearMap.range (Matrix.mulVecLin (!![1 - (n : ℤ), -(n : ℤ); (n : ℤ), 1 + n] - 1)) =
      LinearMap.ker φ := by
    ext w
    simp only [LinearMap.mem_range, LinearMap.mem_ker, Matrix.mulVecLin_apply, φ, LinearMap.coe_mk,
      AddHom.coe_mk, Prod.mk_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨v, rfl⟩
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply]
      ring
    · rintro ⟨h1, ⟨k, hk⟩⟩
      refine ⟨![k, 0], ?_⟩
      funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply]
      · linear_combination -h1 + hk
      · linear_combination -hk
  exact ⟨(Submodule.quotEquivOfEq _ _ hker).trans (φ.quotKerEquivOfSurjective hsurj)⟩

theorem part2 (n : ℕ) (hn : 3 ≤ n) :
    Nonempty (Cokernel (laplacian n {1}) ≃ₗ[ℤ] (ℤ × ZMod n)) := by
  obtain ⟨e1⟩ := part1 n 1 {1} (by norm_num) (by omega) (by simp) (by simp)
  obtain ⟨e2⟩ := coker2 n (by omega)
  exact ⟨e1.trans e2⟩

end OMA.P484430

theorem OMA.solution : type_of% @OMA.S_mo_484430.main :=
  ⟨fun n r S hr hn hrS hS => OMA.P484430.part1 n r S hr hn hrS hS, fun n hn => OMA.P484430.part2 n hn⟩
