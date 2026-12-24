import OMAReductions.R_mo_61391_R1
import Mathlib

/-!
# mo-61391, R1.H1: residually finite groups are sofic

Given a finite `F` and `ε > 0`, pick for every `g ∈ F \ {1}` a finite-index normal subgroup
`H_g` avoiding `g`, and map `Γ` to the finite product `P = Π_g Γ ⧸ H_g`.  Left multiplication on
`P ≅ Fin |P|` gives a homomorphism `Γ → Sym(|P|)`, so it is exactly multiplicative, and the image
of every `g ∈ F \ {1}` is a fixed-point-free permutation, at normalized distance `1` from the
identity.
-/

namespace D28mo61391R1H1

open OMA.S_mo_61391

theorem rf_sofic (Γ : Type) [Group Γ] (hrf : Group.ResiduallyFinite Γ) : IsSofic Γ := by
  classical
  intro F ε hε
  have hex : ∀ i : {g : Γ // g ∈ F ∧ g ≠ 1}, ∃ H : FiniteIndexNormalSubgroup Γ, i.1 ∉ H :=
    fun i => @Group.exists_finiteIndexNormalSubgroup_notMem Γ _ hrf i.1 i.2.2
  choose H hH using hex
  haveI : Finite {g : Γ // g ∈ F ∧ g ≠ 1} :=
    Finite.of_injective (fun i => (⟨i.1, i.2.1⟩ : {g // g ∈ F}))
      (by
        intro a b h
        simp only [Subtype.mk.injEq] at h
        exact Subtype.ext h)
  haveI : Finite (∀ i : {g : Γ // g ∈ F ∧ g ≠ 1}, Γ ⧸ (H i).toSubgroup) := inferInstance
  letI : Fintype (∀ i : {g : Γ // g ∈ F ∧ g ≠ 1}, Γ ⧸ (H i).toSubgroup) := Fintype.ofFinite _
  let ψ : Γ →* (∀ i : {g : Γ // g ∈ F ∧ g ≠ 1}, Γ ⧸ (H i).toSubgroup) :=
    MonoidHom.pi (fun i => QuotientGroup.mk' (H i).toSubgroup)
  let e := Fintype.equivFin (∀ i : {g : Γ // g ∈ F ∧ g ≠ 1}, Γ ⧸ (H i).toSubgroup)
  let φ : Γ → Equiv.Perm (Fin (Fintype.card
      (∀ i : {g : Γ // g ∈ F ∧ g ≠ 1}, Γ ⧸ (H i).toSubgroup))) :=
    fun γ => (e.symm.trans (Equiv.mulLeft (ψ γ))).trans e
  have hφ : ∀ γ k, φ γ k = e (ψ γ * e.symm k) := fun γ k => rfl
  refine ⟨_, φ, ?_, ?_⟩
  · intro g _ h _
    have hmul : φ (g * h) = φ g * φ h := by
      refine Equiv.ext fun k => ?_
      rw [Equiv.Perm.mul_apply, hφ, hφ, hφ, Equiv.symm_apply_apply, map_mul ψ, mul_assoc]
    rw [hmul]
    simp [permDist, hε]
  · intro g hg hg1
    have hψ : ψ g ≠ 1 := by
      intro h1
      have h2 := congrFun h1 ⟨g, hg, hg1⟩
      have h3 : (QuotientGroup.mk' (H ⟨g, hg, hg1⟩).toSubgroup g) = 1 := h2
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h3
      exact hH ⟨g, hg, hg1⟩ h3
    have hfix : ∀ k, φ g k ≠ k := by
      intro k hk
      rw [hφ] at hk
      have h4 := congrArg e.symm hk
      rw [Equiv.symm_apply_apply] at h4
      exact hψ (mul_right_cancel (h4.trans (one_mul _).symm))
    have hpos : 0 < Fintype.card (∀ i : {g : Γ // g ∈ F ∧ g ≠ 1}, Γ ⧸ (H i).toSubgroup) :=
      Fintype.card_pos
    have hdist : permDist (φ g) 1 = 1 := by
      have hfix' : ∀ k, φ g k ≠ (1 : Equiv.Perm (Fin (Fintype.card
          (∀ i : {g : Γ // g ∈ F ∧ g ≠ 1}, Γ ⧸ (H i).toSubgroup)))) k := by
        intro k
        rw [Equiv.Perm.one_apply]
        exact hfix k
      unfold permDist
      rw [Finset.filter_true_of_mem (fun k _ => hfix' k), Finset.card_univ, Fintype.card_fin]
      exact div_self (by exact_mod_cast hpos.ne')
    rw [hdist]
    linarith

end D28mo61391R1H1

theorem OMA.solution : OMA.R_mo_61391_R1.H1 := by
  intro Γ _ hrf
  exact D28mo61391R1H1.rf_sofic Γ hrf
