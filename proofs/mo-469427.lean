import OMAStatements.S_mo_469427

namespace OMA.S_mo_469427
open Matrix Polynomial

private theorem diagonalizing_matrix {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (e : Fin n → K) (he : Function.Injective e)
    (hroot : ∀ i, A.charpoly.IsRoot (e i)) :
    ∃ Q : Matrix (Fin n) (Fin n) K, IsUnit Q.det ∧ A * Q = Q * diagonal e := by
  have h (i : Fin n) : Module.End.HasEigenvalue A.toLin' (e i) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact hroot i
  choose v hv using fun i => (h i).exists_hasEigenvector
  let Q : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => v j i
  refine ⟨Q, (Matrix.isUnit_iff_isUnit_det _).mp ?_, ?_⟩
  · apply Matrix.linearIndependent_cols_iff_isUnit.mp
    exact Module.End.eigenvectors_linearIndependent' A.toLin' e he v hv
  · ext i j
    have hj := congrFun ((hv j).apply_eq_smul) i
    rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hj
    rw [Matrix.mul_diagonal]
    simpa only [Q, Matrix.of_apply, Matrix.mul_apply, mul_comm (e j)] using hj

theorem char_conj {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ} [NeZero n]
    (g x : Matrix (Fin n) (Fin n) K) (hg : g.charpoly.Separable) :
    x.charpoly = g.charpoly ↔
      ∃ P : Matrix (Fin n) (Fin n) K, P.det = 1 ∧ x * P = P * g := by
  classical
  constructor
  · intro hchar
    let roots := g.charpoly.roots.toFinset
    have hcard : Fintype.card (Fin n) = Fintype.card ↥roots := by
      rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hg),
        ← (IsAlgClosed.splits g.charpoly).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]
    let re : Fin n ≃ ↥roots := Fintype.equivOfCardEq hcard
    let e (i : Fin n) : K := (re i).val
    have he : Function.Injective e := Subtype.coe_injective.comp re.injective
    have hr (i : Fin n) : g.charpoly.IsRoot (e i) :=
      (Polynomial.mem_roots g.charpoly_monic.ne_zero).mp
        (Multiset.mem_toFinset.mp (re i).property)
    obtain ⟨G, hG, hG_eq⟩ := diagonalizing_matrix g e he hr
    obtain ⟨X, hX, hX_eq⟩ := diagonalizing_matrix x e he (by simpa only [hchar] using hr)
    let Q := X * G⁻¹
    have hg' : diagonal e * G⁻¹ = G⁻¹ * g := by
      calc
        diagonal e * G⁻¹ = G⁻¹ * (G * (diagonal e * G⁻¹)) :=
          (G.nonsing_inv_mul_cancel_left _ hG).symm
        _ = G⁻¹ * ((G * diagonal e) * G⁻¹) := by rw [Matrix.mul_assoc]
        _ = G⁻¹ * (g * G * G⁻¹) := by rw [← hG_eq]
        _ = G⁻¹ * g := by rw [G.mul_nonsing_inv_cancel_right _ hG]
    have hQ_eq : x * Q = Q * g := by
      unfold Q
      rw [← Matrix.mul_assoc, hX_eq, Matrix.mul_assoc, hg', Matrix.mul_assoc]
    have hQ : IsUnit Q.det := by
      dsimp only [Q]
      rw [Matrix.det_mul]
      exact hX.mul (G.isUnit_nonsing_inv_det hG)
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq Q.det⁻¹ (NeZero.pos n)
    refine ⟨c • Q, ?_, ?_⟩
    · rw [Matrix.det_smul, Fintype.card_fin, hc, inv_mul_cancel₀ hQ.ne_zero]
    · rw [Matrix.mul_smul, Matrix.smul_mul, hQ_eq]
  · rintro ⟨P, hP, hx⟩
    have hunit : IsUnit P.det := hP ▸ isUnit_one
    calc
      x.charpoly = (x * P * P⁻¹).charpoly := by rw [P.mul_nonsing_inv_cancel_right _ hunit]
      _ = (P * g * P⁻¹).charpoly := by rw [hx]
      _ = g.charpoly := by
        rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, P.nonsing_inv_mul hunit, Matrix.one_mul]

end OMA.S_mo_469427



namespace OMA.S_mo_469427
open MvPolynomial

private theorem evaluate_eliminant {K L ι : Type*} [Field K] [Field L] [Algebra K L]
    (x : ι → L) (i : ι) (p : Polynomial K) :
    aeval x (Polynomial.aeval (X i : MvPolynomial ι K) p) = Polynomial.aeval (x i) p := by
  rw [← Polynomial.aeval_algHom_apply, aeval_X]

theorem finite_iff_eliminants {K ι : Type*} [Field K] [Fintype ι]
    (I : Ideal (MvPolynomial ι K)) :
    (zeroLocus (AlgebraicClosure K) I).Finite ↔
      ∀ i : ι, ∃ p : Polynomial K, p ≠ 0 ∧ Polynomial.aeval (X i : MvPolynomial ι K) p ∈ I := by
  classical
  let L := AlgebraicClosure K
  constructor
  · intro h i
    let himg := h.image fun (x : ι → L) => x i
    let S : Finset L := himg.toFinset
    let p : Polynomial K := ∏ a ∈ S, minpoly K a
    have hp : p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ =>
      minpoly.ne_zero (Algebra.IsIntegral.isIntegral a)
    have hz : Polynomial.aeval (X i : MvPolynomial ι K) p ∈ I.radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := L) I, mem_vanishingIdeal_iff]
      intro x hx
      rw [evaluate_eliminant]
      have hxi : x i ∈ S := (himg.mem_toFinset).mpr ⟨x, hx, rfl⟩
      change Polynomial.aeval (x i) (∏ a ∈ S, minpoly K a) = 0
      rw [map_prod]
      exact Finset.prod_eq_zero hxi (minpoly.aeval K (x i))
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hz
    exact ⟨p ^ n, pow_ne_zero n hp, by simpa only [map_pow] using hn⟩
  · intro h
    choose p hp hi using h
    let q : ι → Polynomial L := fun i => (p i).map (algebraMap K L)
    have hq (i : ι) : q i ≠ 0 := Polynomial.map_ne_zero (hp i)
    have hf (i : ι) : Set.Finite {a : L | (q i).IsRoot a} :=
      Polynomial.finite_setOfPred_isRoot (hq i)
    refine (Set.Finite.pi hf).subset ?_
    intro x hx i _
    change (q i).eval (x i) = 0
    rw [show (q i).eval (x i) = Polynomial.aeval (x i) (p i) from
      Polynomial.eval_map_algebraMap (p i) (x i),
      ← evaluate_eliminant x i]
    exact (mem_zeroLocus_iff.mp hx) _ (hi i)

end OMA.S_mo_469427

namespace OMA.S_mo_469427

open Matrix MvPolynomial
variable {K : Type*} [Field K] {n : ℕ}

private lemma specialize {R S : Type*} [CommRing R] [CommRing S]
    (ev : R →+* S) (A Y : Mat R n) (B Z : Mat S n) (k : ℕ)
    (hA : ev.mapMatrix A = B) (hY : ev.mapMatrix Y = Z) :
    ev ((A * Y).charpoly.coeff k) = (B * Z).charpoly.coeff k := by
  rw [← Polynomial.coeff_map, ← Matrix.charpoly_map,
    ← RingHom.mapMatrix_apply, _root_.map_mul, hA, hY]

private lemma eval_eqn (g : GroupSL K n) (h : Fin n → GroupSL K n)
    (x : Entry n → AlgebraicClosure K) (j : Option (Fin n)) (k : Fin (n+1)) :
    MvPolynomial.aeval x (equations g h (j,k)) =
      ((shift h j).map (algebraMap K (AlgebraicClosure K)) *
        Matrix.of (fun i l => x (i,l))).charpoly.coeff k.val -
      ((g : Mat K n).map (algebraMap K (AlgebraicClosure K))).charpoly.coeff k.val := by
  let Y : Mat (MvPolynomial (Entry n) K) n := Matrix.of fun i j => X (i,j)
  let ev := (MvPolynomial.aeval x : MvPolynomial (Entry n) K →ₐ[K] AlgebraicClosure K).toRingHom
  have hY : ev.mapMatrix Y = Matrix.of (fun i l => x (i,l)) := by
    ext i l
    exact MvPolynomial.aeval_X x _
  have hA : ev.mapMatrix ((shift h j).map C) =
      (shift h j).map (algebraMap K (AlgebraicClosure K)) := by
    ext i l
    exact MvPolynomial.aeval_C x _
  have hC : ev (C ((g : Mat K n).charpoly.coeff k.val)) =
      ((g : Mat K n).map (algebraMap K (AlgebraicClosure K))).charpoly.coeff k.val := by
    rw [Matrix.charpoly_map, Polynomial.coeff_map]
    exact MvPolynomial.aeval_C x _
  exact (_root_.map_sub ev _ _).trans
    (congrArg₂ (· - ·) (specialize ev _ _ _ _ k.val hA hY) hC)

private lemma locus (g : GroupSL K n) (h : Fin n → GroupSL K n)
    (x : Entry n → AlgebraicClosure K) :
    x ∈ zeroLocus (AlgebraicClosure K) (relations g h) ↔ ∀ j,
      ((shift h j).map (algebraMap K (AlgebraicClosure K)) *
        Matrix.of (fun i l => x (i,l))).charpoly =
      ((g : Mat K n).map (algebraMap K (AlgebraicClosure K))).charpoly := by
  have hh : x ∈ zeroLocus (AlgebraicClosure K) (relations g h) ↔
      ∀ u, MvPolynomial.aeval x (equations g h u) = 0 := by
    change relations g h ≤ RingHom.ker
      (MvPolynomial.aeval x : MvPolynomial (Entry n) K →ₐ[K] AlgebraicClosure K) ↔ _
    rw [relations, Ideal.span_le, Set.range_subset_iff]
    rfl
  rw [hh]
  constructor
  · intro hall j
    apply Polynomial.ext
    intro k
    by_cases hkn : k < n+1
    · simpa only [eval_eqn, sub_eq_zero] using hall (j,⟨k,hkn⟩)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
            rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by
            rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega)]
  · rintro hall ⟨j,k⟩
    rw [eval_eqn, hall, sub_self]

private lemma proper {ι : Type*} [Fintype ι] (I : Ideal (MvPolynomial ι K)) :
    (zeroLocus (AlgebraicClosure K) I).Nonempty ↔ I ≠ ⊤ := by
  constructor
  · rintro ⟨x,hx⟩ rfl
    rw [zeroLocus_top] at hx
    exact hx
  · intro h
    by_contra hn
    have empty := Set.not_nonempty_iff_eq_empty.mp hn
    apply h
    rw [← Ideal.radical_eq_top,
      ← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure K),
      empty, vanishingIdeal_empty]

private lemma points_eq [NeZero n] (g : GroupSL K n) (h : Fin n → GroupSL K n)
    (hg : (g : Mat K n).charpoly.Separable) :
    points g h = zeroLocus (AlgebraicClosure K) (relations g h) := by
  have hg' : ((g : Mat K n).map (algebraMap K (AlgebraicClosure K))).charpoly.Separable := by
    rw [Matrix.charpoly_map]
    exact hg.map
  ext x
  rw [locus]
  exact forall_congr' fun j => (char_conj _ _ hg').symm

end OMA.S_mo_469427

open OMA.S_mo_469427

theorem OMA.solution : type_of% @OMA.S_mo_469427.main := by
  intro F i d ne g h hg
  rw [points_eq g h hg]
  exact ⟨proper _, finite_iff_eliminants _⟩
