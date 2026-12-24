-- Credit: @GusEllerm
import OMAStatements.S_mo_185878
import Mathlib

namespace OMA.P_mo_185878

private lemma ker_abelianization_of (G : Type*) [Group G] :
    (Abelianization.of (G := G)).ker = commutator G := by
  change (QuotientGroup.mk' (commutator G)).ker = commutator G
  exact QuotientGroup.ker_mk' (commutator G)

private lemma commutator_le_iff_comm (G : Type*) [Group G] (H : Subgroup G) [H.Normal] :
    commutator G ≤ H ↔ ∀ x y : G ⧸ H, x * y = y * x := by
  constructor
  · intro hH x y
    refine QuotientGroup.induction_on x fun a => QuotientGroup.induction_on y fun b => ?_
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    have hinv : (a * b)⁻¹ * (b * a) = b⁻¹ * a⁻¹ * b * a := by group
    have hcomm : b⁻¹ * a⁻¹ * b * a ∈ commutator G := by
      rw [commutator]
      have hmem := Subgroup.commutator_mem_commutator (Subgroup.mem_top (G := G) b⁻¹)
        (Subgroup.mem_top (G := G) a⁻¹)
      simpa [commutatorElement_def, mul_assoc] using hmem
    rw [hinv]
    exact hH hcomm
  · intro hcomm
    rw [commutator, Subgroup.commutator_le]
    intro a _ b _
    have h5 : (QuotientGroup.mk b⁻¹ : G ⧸ H) * QuotientGroup.mk a⁻¹ =
        QuotientGroup.mk a⁻¹ * QuotientGroup.mk b⁻¹ := hcomm _ _
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq] at h5
    simp only [commutatorElement_def]
    have heq : a * b * a⁻¹ * b⁻¹ = (b⁻¹ * a⁻¹)⁻¹ * (a⁻¹ * b⁻¹) := by group
    rw [heq]
    exact h5

private lemma isNoetherianRing_monoidAlgebra_of_fg_comm (Q : Type*) [CommGroup Q] [Group.FG Q] :
    IsNoetherianRing (MonoidAlgebra ℤ Q) := by
  obtain ⟨S, hS⟩ := Group.FG.out (G := Q)
  let L := S.toList
  let m := L.length
  let gen : Fin m ⊕ Fin m → Q := Sum.elim (fun i => L.get i) (fun i => (L.get i)⁻¹)
  let φ : MvPolynomial (Fin m ⊕ Fin m) ℤ →+* MonoidAlgebra ℤ Q :=
    (MvPolynomial.aeval (fun i => (MonoidAlgebra.single (gen i) (1 : ℤ)))).toRingHom
  have hmem_range : ∀ q : Q, MonoidAlgebra.single q (1 : ℤ) ∈ Set.range φ := by
    let P : Subgroup Q :=
      { carrier := {q : Q | MonoidAlgebra.single q (1 : ℤ) ∈ Set.range φ ∧
            MonoidAlgebra.single q⁻¹ (1 : ℤ) ∈ Set.range φ}
        one_mem' := by
          refine ⟨⟨1, ?_⟩, ?_⟩
          · simp [φ, MonoidAlgebra.one_def]
          · simp only [inv_one]; exact ⟨1, by simp [φ, MonoidAlgebra.one_def]⟩
        mul_mem' := by
          rintro a b ⟨⟨pa, hpa⟩, ⟨pa', hpa'⟩⟩ ⟨⟨pb, hpb⟩, ⟨pb', hpb'⟩⟩
          refine ⟨⟨pa * pb, ?_⟩, ⟨pb' * pa', ?_⟩⟩
          · rw [map_mul, hpa, hpb, MonoidAlgebra.single_mul_single, one_mul]
          · rw [map_mul, hpb', hpa', MonoidAlgebra.single_mul_single, one_mul, mul_inv_rev]
        inv_mem' := by
          rintro a ⟨ha, ha'⟩
          exact ⟨ha', by simpa using ha⟩ }
    have hSP : (S : Set Q) ⊆ P := by
      intro s hs
      have hmemL : s ∈ L := Finset.mem_toList.mpr hs
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hmemL
      refine ⟨⟨MvPolynomial.X (Sum.inl i), ?_⟩, ⟨MvPolynomial.X (Sum.inr i), ?_⟩⟩
      · simp [φ, gen]
      · simp [φ, gen]
    have hPtop : P = ⊤ := by
      rw [eq_top_iff, ← hS]
      exact (Subgroup.closure_le P).mpr hSP
    intro q
    have hq : q ∈ P := by rw [hPtop]; trivial
    exact hq.1
  have hsurj : Function.Surjective φ := by
    intro f
    change f ∈ Set.range φ
    induction f using MonoidAlgebra.induction_on with
    | of q =>
      simpa using hmem_range q
    | add f₁ f₂ hf₁ hf₂ =>
      obtain ⟨p₁, hp₁⟩ := hf₁
      obtain ⟨p₂, hp₂⟩ := hf₂
      exact ⟨p₁ + p₂, by rw [map_add, hp₁, hp₂]⟩
    | smul r f hf =>
      obtain ⟨p, hp⟩ := hf
      refine ⟨MvPolynomial.C r * p, ?_⟩
      rw [map_mul, hp]
      have hC : φ (MvPolynomial.C r) = algebraMap ℤ (MonoidAlgebra ℤ Q) r := by
        simp [φ]
      rw [hC, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  exact isNoetherianRing_of_surjective (MvPolynomial (Fin m ⊕ Fin m) ℤ) (MonoidAlgebra ℤ Q) φ hsurj

private theorem main_proof : type_of% @OMA.S_mo_185878.main := by
  classical
  intro G _
  have hker : (Abelianization.of (G := G)).ker = commutator G := ker_abelianization_of G
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A
    let H : Subgroup G := A.comap (Abelianization.of (G := G))
    have hAnorm : A.Normal := inferInstance
    have hHnorm : H.Normal := Subgroup.Normal.comap hAnorm (Abelianization.of (G := G))
    have hcomm : commutator G ≤ H := by
      rw [← hker]
      exact fun g hg => by
        change Abelianization.of g ∈ A
        rw [MonoidHom.mem_ker.mp hg]
        exact A.one_mem
    let ψ : G →* Abelianization G ⧸ A :=
      (QuotientGroup.mk' A).comp (Abelianization.of (G := G))
    have hof_surj : Function.Surjective (Abelianization.of (G := G)) :=
      QuotientGroup.mk'_surjective (commutator G)
    have hψ_surj : Function.Surjective ψ :=
      (QuotientGroup.mk'_surjective A).comp hof_surj
    have hψ_ker : ψ.ker = H := by
      ext g
      simp [ψ, H, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
    refine ⟨hHnorm, hcomm, ⟨(QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)⟩⟩
  · intro H _
    exact commutator_le_iff_comm G H
  · intro H _ hcomm
    rw [Subgroup.comap_map_eq, hker, sup_eq_left.mpr hcomm]
  · exact hker
  · intro hfg H _ hcomm
    have hmul_comm : ∀ x y : G ⧸ H, x * y = y * x :=
      (commutator_le_iff_comm G H).mp hcomm
    let _ : CommGroup (G ⧸ H) := { (inferInstance : Group (G ⧸ H)) with mul_comm := hmul_comm }
    have _ : Group.FG (G ⧸ H) := by
      obtain ⟨S, hS⟩ := hfg.out
      refine ⟨⟨S.image (QuotientGroup.mk' H), ?_⟩⟩
      rw [Finset.coe_image, ← MonoidHom.map_closure, hS, Subgroup.map_top_of_surjective _
        (QuotientGroup.mk'_surjective H)]
    exact isNoetherianRing_monoidAlgebra_of_fg_comm (G ⧸ H)

end OMA.P_mo_185878

theorem OMA.solution : type_of% @OMA.S_mo_185878.main :=
  OMA.P_mo_185878.main_proof
