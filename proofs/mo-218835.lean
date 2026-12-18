import OMAStatements.S_mo_218835
import Mathlib
-- Credit: @pankajarm

namespace OMA.X210w2G

open MvPolynomial

section chart
variable {A : Type} [CommRing A] {ι : Type} (i : ι) (T : ι → Prop) [DecidablePred T]

noncomputable def gen (j : ι) : Localization.Away (MvPolynomial.X i : MvPolynomial ι A) :=
  algebraMap (MvPolynomial ι A) _ (X j) * IsLocalization.Away.invSelf (X i : MvPolynomial ι A)

noncomputable def psi' :
    MvPolynomial ι A →ₐ[A] Localization.Away (MvPolynomial.X i : MvPolynomial ι A) :=
  aeval (fun j => if T j then gen i j else algebraMap (MvPolynomial ι A) _ (X j))

theorem gen_i : gen (A := A) i i = 1 := IsLocalization.Away.mul_invSelf _

noncomputable def theta0 :
    MvPolynomial ι A →+* Localization.Away (MvPolynomial.X i : MvPolynomial ι A) :=
  eval₂Hom (algebraMap A _) (fun j => if T j then
    algebraMap (MvPolynomial ι A) _ (X i * X j) else algebraMap (MvPolynomial ι A) _ (X j))

theorem theta0_unit (hTi : ¬ T i) : IsUnit (theta0 (A := A) i T (X i)) := by
  simp only [theta0, eval₂Hom_X', if_neg hTi]
  exact IsLocalization.Away.algebraMap_isUnit _

noncomputable def theta (hTi : ¬ T i) :
    Localization.Away (MvPolynomial.X i : MvPolynomial ι A) →+*
      Localization.Away (MvPolynomial.X i : MvPolynomial ι A) :=
  IsLocalization.Away.lift (X i) (theta0_unit i T hTi)

theorem theta_alg (hTi : ¬ T i) (p : MvPolynomial ι A) :
    theta i T hTi (algebraMap _ _ p) = theta0 i T p :=
  IsLocalization.Away.lift_eq _ _ _

theorem theta_psi (hTi : ¬ T i) :
    (theta i T hTi).comp (psi' (A := A) i T).toRingHom = algebraMap _ _ := by
  have hinv : algebraMap (MvPolynomial ι A) (Localization.Away (MvPolynomial.X i : MvPolynomial ι A)) (X i) *
      theta i T hTi (IsLocalization.Away.invSelf (X i : MvPolynomial ι A)) = 1 := by
    have h1 := congrArg (theta i T hTi) (IsLocalization.Away.mul_invSelf (S :=
      Localization.Away (MvPolynomial.X i : MvPolynomial ι A)) (X i : MvPolynomial ι A))
    rw [map_mul, map_one, theta_alg] at h1
    simpa [theta0, if_neg hTi] using h1
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, psi', aeval_C]
    rw [IsScalarTower.algebraMap_apply A (MvPolynomial ι A), theta_alg]
    simp [theta0]
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  · intro j
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, psi', aeval_X]
    split_ifs with hj
    · rw [gen, map_mul, theta_alg]
      simp only [theta0, eval₂Hom_X', if_pos hj]
      rw [map_mul, mul_comm (algebraMap _ _ (X i)), mul_assoc, hinv, mul_one]
    · rw [theta_alg]
      simp [theta0, if_neg hj]

theorem psi'_inj (hTi : ¬ T i) : Function.Injective (psi' (A := A) i T) := by
  intro a b h
  have h2 := congrArg (theta i T hTi) h
  have e := RingHom.congr_fun (theta_psi (A := A) i T hTi)
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom] at e
  rw [e, e] at h2
  have hle : Submonoid.powers (X i : MvPolynomial ι A) ≤ nonZeroDivisors _ :=
    Submonoid.powers_le.mpr (isRegular_X.mem_nonZeroDivisors)
  exact IsLocalization.injective (M := Submonoid.powers (X i : MvPolynomial ι A))
    (S := Localization.Away (MvPolynomial.X i : MvPolynomial ι A)) hle h2

noncomputable def phiP : MvPolynomial ι A →ₐ[A] MvPolynomial ι A :=
  aeval (fun j => if T j then X i * X j else X j)

theorem psi_phi (hTi : ¬ T i) (p : MvPolynomial ι A) :
    psi' i T (phiP i T p) = algebraMap _ (Localization.Away (MvPolynomial.X i : MvPolynomial ι A)) p := by
  have : (psi' i T).comp (phiP i T) = IsScalarTower.toAlgHom A (MvPolynomial ι A) _ := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, phiP, aeval_X, IsScalarTower.coe_toAlgHom']
    split_ifs with hj
    · rw [map_mul, psi', aeval_X, aeval_X, if_pos hj, if_neg hTi, gen, ← mul_assoc,
        mul_comm (algebraMap _ _ (X i)), mul_assoc, IsLocalization.Away.mul_invSelf, mul_one]
    · rw [psi', aeval_X, if_neg hj]
  exact congrArg (fun φ => φ p) this

theorem chart_equiv (hTi : ¬ T i)
    (G : Set (Localization.Away (MvPolynomial.X i : MvPolynomial ι A)))
    (hG1 : ∀ j, T j → gen i j ∈ G) (hG2 : ∀ g ∈ G, g = 1 ∨ ∃ j, T j ∧ g = gen i j) :
    Nonempty (Algebra.adjoin (MvPolynomial ι A) G ≃ₐ[A] MvPolynomial ι A) := by
  let U := Algebra.adjoin (MvPolynomial ι A) G
  have hmem : ∀ j, (if T j then gen i j else algebraMap (MvPolynomial ι A) _ (X j)) ∈ U := by
    intro j
    split_ifs with hj
    · exact Algebra.subset_adjoin (hG1 j hj)
    · exact Subalgebra.algebraMap_mem _ _
  let Ψ : MvPolynomial ι A →ₐ[A] U := aeval (fun j => ⟨_, hmem j⟩)
  have hΨ : ∀ q, (Ψ q : Localization.Away (MvPolynomial.X i : MvPolynomial ι A)) = psi' i T q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
      simp only [Ψ, psi', aeval_C]
      rfl
    | add p q hp hq => simp only [map_add, Subalgebra.coe_add, hp, hq]
    | mul_X p j hp =>
      simp only [map_mul, Subalgebra.coe_mul, hp, Ψ, psi', aeval_X]
  have hinj : Function.Injective Ψ := by
    intro a b h
    apply psi'_inj i T hTi
    rw [← hΨ, ← hΨ, h]
  have hsurj : Function.Surjective Ψ := by
    intro u
    have key : ∀ x (hx : x ∈ U), ∃ q, psi' i T q = x := by
      intro x hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hG2 x hx with h | ⟨j, hj, rfl⟩
        · exact ⟨1, by rw [map_one, h]⟩
        · exact ⟨X j, by rw [psi', aeval_X, if_pos hj]⟩
      | algebraMap p => exact ⟨phiP i T p, psi_phi i T hTi p⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
        exact ⟨a + b, by rw [map_add, ha, hb]⟩
      | mul x y _ _ hx hy =>
        obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
        exact ⟨a * b, by rw [map_mul, ha, hb]⟩
    obtain ⟨q, hq⟩ := key u.1 u.2
    exact ⟨q, Subtype.ext (by rw [hΨ, hq])⟩
  exact ⟨(AlgEquiv.ofBijective Ψ ⟨hinj, hsurj⟩).symm⟩

end chart
end OMA.X210w2G

namespace OMA.X210w2G
open MvPolynomial

theorem part2 : (∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A] [Algebra.Smooth R A]
      (r : ℕ) (i : Fin r),
      let P := MvPolynomial (Fin r) A
      let L := Localization.Away (MvPolynomial.X i : P)
      let U : Subalgebra P L :=
        Algebra.adjoin P
          (Set.range (fun j : Fin r =>
            algebraMap P L (MvPolynomial.X j) *
              IsLocalization.Away.invSelf (MvPolynomial.X i : P)))
      Nonempty (U ≃ₐ[A] MvPolynomial (Fin r) A) ∧
      Algebra.Smooth A U ∧
      Algebra.Smooth R U ∧
      ∀ (D : Type) [CommRing D] [Algebra P D] [Algebra.Smooth P D],
        Algebra.Smooth A (TensorProduct P U D) ∧
        Algebra.Smooth R (TensorProduct P U D)) := by
  intro R A _ _ _ _ r i P L U
  have hne : Nonempty (U ≃ₐ[A] MvPolynomial (Fin r) A) := by
    apply chart_equiv i (fun j => j ≠ i) (by simp)
    · intro j _; exact ⟨j, rfl⟩
    · rintro g ⟨j, rfl⟩
      by_cases hj : j = i
      · left; subst hj; exact gen_i j
      · right; exact ⟨j, hj, rfl⟩
  obtain ⟨e⟩ := hne
  have : Algebra.Smooth A (MvPolynomial (Fin r) A) := {}
  have hA : Algebra.Smooth A U := Algebra.Smooth.of_equiv e.symm
  have hR : Algebra.Smooth R U := Algebra.Smooth.comp R A U
  refine ⟨⟨e⟩, hA, hR, ?_⟩
  intro D _ _ _
  have h1 : Algebra.Smooth A (TensorProduct P U D) := Algebra.Smooth.comp A U _
  exact ⟨h1, Algebra.Smooth.comp R A _⟩

end OMA.X210w2G

namespace OMA.X210w2G
open MvPolynomial

noncomputable def U1 (R : Type) [CommRing R] : Subalgebra (MvPolynomial (Fin 3) R)
    (Localization.Away (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) R)) :=
  Algebra.adjoin (MvPolynomial (Fin 3) R)
    {algebraMap (MvPolynomial (Fin 3) R) _ (MvPolynomial.X (2 : Fin 3)) *
      IsLocalization.Away.invSelf (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) R)}

noncomputable def πt (R : Type) [CommRing R] : MvPolynomial (Fin 1) R →ₐ[R] U1 R :=
  (IsScalarTower.toAlgHom R (MvPolynomial (Fin 3) R) (U1 R)).comp
    (MvPolynomial.aeval (fun _ =>
          MvPolynomial.X (0 : Fin 3) * (1 - MvPolynomial.X (1 : Fin 3)) +
            MvPolynomial.X (2 : Fin 3) ^ 2))

theorem nonsmooth (R : Type) [CommRing R] [Nontrivial R] :
    ¬ @Algebra.Smooth (MvPolynomial (Fin 1) R) _ (U1 R) _ (πt R).toRingHom.toAlgebra := by
  intro hsm
  letI algBU : Algebra (MvPolynomial (Fin 1) R) (U1 R) := (πt R).toRingHom.toAlgebra
  have hfs : Algebra.FormallySmooth (MvPolynomial (Fin 1) R) (U1 R) := hsm.formallySmooth
  let εC : DualNumber R := DualNumber.eps
  letI algBC : Algebra (MvPolynomial (Fin 1) R) (DualNumber R) :=
    (aeval (fun _ => εC) : MvPolynomial (Fin 1) R →ₐ[R] DualNumber R).toRingHom.toAlgebra
  let I : Ideal (DualNumber R) := Ideal.span {εC}
  have hI : I ^ 2 = ⊥ := by
    simp only [I, pow_two, Ideal.span_singleton_mul_span_singleton, εC,
      DualNumber.eps_mul_eps, Ideal.span_singleton_eq_bot]
  let g₀ : MvPolynomial (Fin 3) R →+* DualNumber R ⧸ I :=
    eval₂Hom (algebraMap R (DualNumber R ⧸ I)) (fun k => if k = 1 then 1 else 0)
  have hunit : IsUnit (g₀ (X 1)) := by
    simp only [g₀, eval₂Hom_X']; simp
  let φ₀ : Localization.Away (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) R) →+*
    DualNumber R ⧸ I := IsLocalization.Away.lift (X 1) hunit
  let gR : U1 R →+* DualNumber R ⧸ I := φ₀.comp ((U1 R).val).toRingHom
  have hgR : ∀ s : MvPolynomial (Fin 3) R, gR (algebraMap _ (U1 R) s) = g₀ s := by
    intro s
    have e1 : gR (algebraMap _ (U1 R) s) = φ₀ ((U1 R).val (algebraMap _ (U1 R) s)) := rfl
    rw [e1, AlgHom.commutes]
    exact IsLocalization.Away.lift_eq _ hunit s
  have hεI : εC ∈ I := Ideal.subset_span rfl
  have hL : ∀ b : MvPolynomial (Fin 1) R, gR (algebraMap (MvPolynomial (Fin 1) R) (U1 R) b) =
      g₀ (aeval (fun _ => (X 0 * (1 - X 1) + X 2 ^ 2 : MvPolynomial (Fin 3) R)) b) := by
    intro b
    show gR (πt R b) = _
    rw [πt, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', hgR]
  have hcomm : ∀ b : MvPolynomial (Fin 1) R,
      gR (algebraMap (MvPolynomial (Fin 1) R) (U1 R) b) =
        Ideal.Quotient.mk I (algebraMap (MvPolynomial (Fin 1) R) (DualNumber R) b) := by
    intro b
    have : gR.comp (algebraMap (MvPolynomial (Fin 1) R) (U1 R)) =
        (Ideal.Quotient.mk I).comp (algebraMap (MvPolynomial (Fin 1) R) (DualNumber R)) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        show gR (algebraMap (MvPolynomial (Fin 1) R) (U1 R) (C a)) =
          Ideal.Quotient.mk I (algebraMap (MvPolynomial (Fin 1) R) (DualNumber R) (C a))
        rw [hL]
        change g₀ (aeval _ (C a)) = Ideal.Quotient.mk I (aeval (fun _ => εC) (C a))
        simp [g₀]
      · intro j
        fin_cases j
        show gR (algebraMap (MvPolynomial (Fin 1) R) (U1 R) (X 0)) =
          Ideal.Quotient.mk I (algebraMap (MvPolynomial (Fin 1) R) (DualNumber R) (X 0))
        rw [hL]
        change g₀ (aeval _ (X 0)) = Ideal.Quotient.mk I (aeval (fun _ => εC) (X 0))
        rw [aeval_X, aeval_X, Ideal.Quotient.eq_zero_iff_mem.mpr hεI]
        simp only [g₀, coe_eval₂Hom, eval₂_add, eval₂_mul, eval₂_X, eval₂_pow]
        simp
        ring
    exact RingHom.congr_fun this b
  let g : U1 R →ₐ[MvPolynomial (Fin 1) R] DualNumber R ⧸ I := { gR with commutes' := hcomm }
  obtain ⟨ψ, hψ⟩ := Algebra.FormallySmooth.comp_surjective
    (R := MvPolynomial (Fin 1) R) (A := U1 R) I hI g
  have hq : ∀ u, Ideal.Quotient.mk I (ψ u) = gR u := fun u => congrArg (fun φ => φ u) hψ
  have h0 : ψ (algebraMap (MvPolynomial (Fin 3) R) (U1 R) (X 0)) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hq, hgR]; simp [g₀]
  have h2 : ψ (algebraMap (MvPolynomial (Fin 3) R) (U1 R) (X 2)) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hq, hgR]; simp [g₀]
  have h1 : ψ (algebraMap (MvPolynomial (Fin 3) R) (U1 R) (X 1)) - 1 ∈ I := by
    rw [← Ideal.Quotient.eq, hq, hgR, map_one]; simp [g₀]
  have hX : algebraMap (MvPolynomial (Fin 1) R) (U1 R) (X 0) =
      algebraMap (MvPolynomial (Fin 3) R) (U1 R) (X 0) * (1 - algebraMap (MvPolynomial (Fin 3) R) (U1 R) (X 1)) +
        algebraMap (MvPolynomial (Fin 3) R) (U1 R) (X 2) ^ 2 := by
    show πt R (X 0) = _
    rw [πt, AlgHom.comp_apply, aeval_X, IsScalarTower.coe_toAlgHom']
    simp only [map_add, map_mul, map_sub, map_one, map_pow]
  have hε : ψ (algebraMap (MvPolynomial (Fin 1) R) (U1 R) (X 0)) = εC := by
    rw [AlgHom.commutes]
    change aeval (fun _ => εC) (X 0) = εC
    rw [aeval_X]
  rw [hX, map_add, map_mul, map_sub, map_one, map_pow] at hε
  have hmem : εC ∈ I ^ 2 := by
    rw [← hε]
    refine Ideal.add_mem _ ?_ (Ideal.pow_mem_pow h2 2)
    rw [pow_two]
    refine Ideal.mul_mem_mul h0 ?_
    have := I.neg_mem h1
    rwa [neg_sub] at this
  rw [hI, Ideal.mem_bot] at hmem
  have := congrArg TrivSqZeroExt.snd hmem
  simp [εC] at this

theorem part1 : (∀ (R : Type) [CommRing R] [Nontrivial R],
      let B := MvPolynomial (Fin 1) R
      let S := MvPolynomial (Fin 3) R
      let π : B →ₐ[R] S :=
        MvPolynomial.aeval (fun _ =>
          MvPolynomial.X (0 : Fin 3) * (1 - MvPolynomial.X (1 : Fin 3)) +
            MvPolynomial.X (2 : Fin 3) ^ 2)
      let σ : S →ₐ[R] B :=
        MvPolynomial.aeval (fun k : Fin 3 =>
          if k = 0 then MvPolynomial.X (0 : Fin 1) else 0)
      let L₁ := Localization.Away (MvPolynomial.X (1 : Fin 3) : S)
      let U₁ : Subalgebra S L₁ :=
        Algebra.adjoin S
          {algebraMap S L₁ (MvPolynomial.X (2 : Fin 3)) *
            IsLocalization.Away.invSelf (MvPolynomial.X (1 : Fin 3) : S)}
      let πtilde : B →ₐ[R] U₁ := (IsScalarTower.toAlgHom R S U₁).comp π
      Algebra.Smooth R B ∧
      Algebra.Smooth R S ∧
      σ.comp π = AlgHom.id R B ∧
      Algebra.Smooth R U₁ ∧
      ¬ @Algebra.Smooth B _ U₁ _ πtilde.toRingHom.toAlgebra) := by
  intro R _ _
  refine ⟨{}, {}, ?_, ?_, nonsmooth R⟩
  · apply MvPolynomial.algHom_ext
    intro k
    fin_cases k
    simp
  · have hne : Nonempty (U1 R ≃ₐ[R] MvPolynomial (Fin 3) R) := by
      apply chart_equiv (1 : Fin 3) (fun j => j = 2) (by decide)
      · rintro j rfl; exact Set.mem_singleton _
      · intro g hg
        right; exact ⟨2, rfl, hg⟩
    obtain ⟨e⟩ := hne
    have : Algebra.Smooth R (MvPolynomial (Fin 3) R) := {}
    exact Algebra.Smooth.of_equiv e.symm

end OMA.X210w2G

theorem OMA.solution : type_of% @OMA.S_mo_218835.main :=
  ⟨OMA.X210w2G.part1, OMA.X210w2G.part2⟩
