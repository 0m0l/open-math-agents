import OMAStatements.S_mo_265088
import Mathlib

/-!
# Disproof of mo-265088: Faithfulness of the state associated with a quasiregular representation

We refute `OMA.S_mo_265088.main` using `Γ = Equiv.Perm (Fin 3)` (the symmetric group `S_3`)
and its non-normal subgroup `Λ = Subgroup.closure {Equiv.swap 0 1}`.
Let `τ = Equiv.swap 0 1 ∈ Λ`, `S = 1 - π(τ) ∈ π(Γ)''`, and `T = S^* S ∈ π(Γ)''`.
Then `T` is a positive operator in the von Neumann algebra `π(Γ)''`. Since `τ ∈ Λ`,
`π(τ)` fixes `e_Λ`, so `S e_Λ = 0` and hence `φ(T) = ⟪e_Λ, T e_Λ⟫_ℂ = 0`.
On the other hand, for `g = Equiv.swap 0 2`, `g⁻¹ * τ * g` moves `2` to `1` while every
element of `Λ` fixes `2`, so `τ⁻¹ • (g Λ) ≠ g Λ`. Thus `S e_{g Λ} ≠ 0`, giving
`⟪e_{g Λ}, T e_{g Λ}⟫_ℂ = ⟪S e_{g Λ}, S e_{g Λ}⟫_ℂ ≠ 0`, so `T ≠ 0`.
-/

namespace OMA.S_mo_265088.Disproof

private abbrev G := Equiv.Perm (Fin 3)

private def τ : G := Equiv.swap (0 : Fin 3) 1

private def g : G := Equiv.swap (0 : Fin 3) 2

private def Λ : Subgroup G := Subgroup.closure {τ}

private lemma mem_Λ_fix_two {h : G} (hh : h ∈ Λ) : h 2 = 2 := by
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hh
  · intro x hx
    simp only [Set.mem_singleton_iff] at hx
    subst hx
    decide
  · rfl
  · intro x y _ _ hx hy
    change x (y 2) = 2
    rw [hy, hx]
  · intro x _ hx
    exact (Equiv.symm_apply_eq x).mpr hx.symm

private lemma τ_inv_smul_mk_g_ne :
    τ⁻¹ • (QuotientGroup.mk g : G ⧸ Λ) ≠ QuotientGroup.mk g := by
  intro heq
  change QuotientGroup.mk (τ⁻¹ * g) = QuotientGroup.mk g at heq
  rw [QuotientGroup.eq] at heq
  have hfix := mem_Λ_fix_two heq
  have hne : ((τ⁻¹ * g)⁻¹ * g) 2 ≠ 2 := by
    change (((Equiv.swap (0 : Fin 3) 1)⁻¹ * Equiv.swap 0 2)⁻¹ * Equiv.swap 0 2) 2 ≠ 2
    decide
  exact hne hfix

private lemma τ_inv_smul_mk_one :
    τ⁻¹ • (QuotientGroup.mk (1 : G) : G ⧸ Λ) = QuotientGroup.mk (1 : G) := by
  change QuotientGroup.mk (τ⁻¹ * 1) = QuotientGroup.mk (1 : G)
  rw [mul_one, QuotientGroup.eq]
  simp only [inv_inv, mul_one]
  exact Subgroup.subset_closure (Set.mem_singleton τ)

private lemma quasiregular_τ_baseVector :
    quasiregular G Λ τ (baseVector G Λ) = baseVector G Λ := by
  let _ : DecidableEq (G ⧸ Λ) := Classical.decEq (G ⧸ Λ)
  ext x
  change (baseVector G Λ) (τ⁻¹ • x) = (baseVector G Λ) x
  unfold baseVector
  simp only [lp.single_apply]
  have hiff : τ⁻¹ • x = (QuotientGroup.mk (1 : G) : G ⧸ Λ) ↔
      x = (QuotientGroup.mk (1 : G) : G ⧸ Λ) := by
    constructor
    · intro h
      have h' : τ⁻¹ • x = τ⁻¹ • (QuotientGroup.mk (1 : G) : G ⧸ Λ) := by
        rw [τ_inv_smul_mk_one, h]
      exact MulAction.injective τ⁻¹ h'
    · intro h
      rw [h, τ_inv_smul_mk_one]
  by_cases hx : x = (QuotientGroup.mk (1 : G) : G ⧸ Λ)
  · rw [hiff.mpr hx, hx]
  · rw [Pi.single_eq_of_ne (fun h => hx (hiff.mp h)), Pi.single_eq_of_ne hx]

end OMA.S_mo_265088.Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265088.main) := by
  intro hmain
  open OMA.S_mo_265088 in
  open OMA.S_mo_265088.Disproof in
  let S : L2Cosets G Λ →L[ℂ] L2Cosets G Λ := 1 - quasiregular G Λ τ
  let T : L2Cosets G Λ →L[ℂ] L2Cosets G Λ := star S * S
  have hπ_mem : quasiregular G Λ τ ∈ vonNeumannAlgebra G Λ := by
    unfold vonNeumannAlgebra
    rw [StarSubalgebra.mem_centralizer_iff]
    intro c hc
    have hc' : star c ∈ StarSubalgebra.centralizer ℂ (Set.range (quasiregular G Λ)) := star_mem hc
    rw [SetLike.mem_coe, StarSubalgebra.mem_centralizer_iff] at hc
    rw [StarSubalgebra.mem_centralizer_iff] at hc'
    exact ⟨(hc (quasiregular G Λ τ) ⟨τ, rfl⟩).1.symm,
      (hc' (quasiregular G Λ τ) ⟨τ, rfl⟩).1.symm⟩
  have hS_mem : S ∈ vonNeumannAlgebra G Λ :=
    sub_mem (one_mem _) hπ_mem
  have hT_mem : T ∈ vonNeumannAlgebra G Λ :=
    mul_mem (star_mem hS_mem) hS_mem
  have hT_pos : T.IsPositive := by
    have hpos := (ContinuousLinearMap.isPositive_one (𝕜 := ℂ) (E := L2Cosets G Λ)).adjoint_conj S
    have heq : T = ContinuousLinearMap.adjoint S ∘L
        (1 : L2Cosets G Λ →L[ℂ] L2Cosets G Λ) ∘L S := by
      ext x
      simp [T, ContinuousLinearMap.star_eq_adjoint]
    exact heq ▸ hpos
  have hSe : S (baseVector G Λ) = 0 := by
    change baseVector G Λ - quasiregular G Λ τ (baseVector G Λ) = 0
    rw [quasiregular_τ_baseVector, sub_self]
  have hTe : T (baseVector G Λ) = 0 := by
    change (star S) (S (baseVector G Λ)) = 0
    rw [hSe, map_zero]
  have hφT : quasiregularState G Λ T = 0 := by
    unfold quasiregularState
    rw [hTe, inner_zero_right]
  have hT0 : T = 0 := hmain G Λ T hT_mem hT_pos hφT
  let _ : DecidableEq (G ⧸ Λ) := Classical.decEq (G ⧸ Λ)
  let v : L2Cosets G Λ := lp.single 2 (QuotientGroup.mk g : G ⧸ Λ) (1 : ℂ)
  have hinner0 : @inner ℂ _ _ (S v) (S v) = 0 := by
    have h1 : @inner ℂ _ _ v (T v) = 0 := by
      rw [hT0]
      simp
    have h2 : @inner ℂ _ _ v (T v) = @inner ℂ _ _ (S v) (S v) := by
      change @inner ℂ _ _ v ((ContinuousLinearMap.adjoint S) (S v)) = _
      exact ContinuousLinearMap.adjoint_inner_right S v (S v)
    exact h2.symm.trans h1
  have hSv0 : S v = 0 := inner_self_eq_zero.mp hinner0
  have heval := congrArg (fun f : L2Cosets G Λ => f (QuotientGroup.mk g : G ⧸ Λ)) hSv0
  change v (QuotientGroup.mk g) - v (τ⁻¹ • QuotientGroup.mk g) = 0 at heval
  have hv1 : v (QuotientGroup.mk g : G ⧸ Λ) = 1 := by
    simp [v, lp.single_apply]
  have hv2 : v (τ⁻¹ • (QuotientGroup.mk g : G ⧸ Λ)) = 0 := by
    dsimp only [v]
    rw [lp.single_apply, Pi.single_eq_of_ne τ_inv_smul_mk_g_ne]
  rw [hv1, hv2, sub_zero] at heval
  exact one_ne_zero heval
