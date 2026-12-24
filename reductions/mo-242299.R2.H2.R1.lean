import OMAReductions.R_mo_242299_R2

/-!
# Faithful imprimitive actions for the subgroup interval problem

Source: https://mathoverflow.net/questions/242299
Credit: @qixingyiguan

Factoring out the action kernel preserves the index and separates overgroups.
Minimal transitivity descends by pulling back a transitive subgroup. The
faithful quotient need not be nonsolvable. When a proper nontrivial normal
subgroup exists, its orbits give a strict intermediate block system.
An interval with no intermediate subgroup is handled directly by a cyclic group.
-/

namespace OMA.R_mo_242299_R2_H2_R1

open Subgroup

/-- Faithful imprimitive case without any proper nontrivial normal subgroup. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
    H.normalCore = ⊥ → ¬ H.Normal →
    (∀ K : Subgroup G, (∀ g : G, ∃ k : K, (k : G)⁻¹ * g ∈ H) → K = ⊤) →
    (∀ N : Subgroup G, N.Normal → N = ⊥ ∨ N = ⊤) →
    (∃ U : Subgroup G, H < U ∧ U < ⊤) →
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {U : Subgroup G // H ≤ U} ≤ Nat.card (Subgroup Γ)

/-- Faithful action with an intermediate subgroup supplied by normal orbits. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
    H.normalCore = ⊥ → ¬ H.Normal →
    (∀ K : Subgroup G, (∀ g : G, ∃ k : K, (k : G)⁻¹ * g ∈ H) → K = ⊤) →
    ∀ N : Subgroup G, N.Normal → H < N ⊔ H → N ⊔ H < ⊤ →
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {U : Subgroup G // H ≤ U} ≤ Nat.card (Subgroup Γ)

variable {G : Type} [Group G] [Finite G] (H : Subgroup G)

theorem two_ends (proper : H ≠ ⊤) (gap : ¬ ∃ U : Subgroup G, H < U ∧ U < ⊤) :
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {U : Subgroup G // H ≤ U} ≤ Nat.card (Subgroup Γ) := by
  classical
  let C := Multiplicative (ZMod H.index)
  let : NeZero H.index := ⟨H.index_ne_zero_of_finite⟩
  have size : Nat.card C = H.index := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have : Nontrivial C := by
    rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card, size]
    exact H.one_lt_index_of_ne_top proper
  let f (U : {U : Subgroup G // H ≤ U}) : Subgroup C := if U.val = H then ⊥ else ⊤
  have ends (U : {U : Subgroup G // H ≤ U}) (h : U.val ≠ H) : U.val = ⊤ := by
    by_contra ht
    exact gap ⟨_, lt_of_le_of_ne U.property (Ne.symm h), lt_top_iff_ne_top.mpr ht⟩
  refine ⟨C, inferInstance, size, Nat.card_le_card_of_injective f ?_⟩
  intro U V e
  apply Subtype.ext
  by_cases u : U.val = H <;> by_cases v : V.val = H
  · exact u.trans v.symm
  · simp [f, u, v] at e
  · simp [f, u, v] at e
  · exact (ends U u).trans (ends V v).symm

theorem faithful (simple : H1) (blocks : H2) (core : H.normalCore = ⊥) (hn : ¬ H.Normal)
    (minimal : ∀ K : Subgroup G, (∀ g : G, ∃ k : K, (k : G)⁻¹ * g ∈ H) → K = ⊤) :
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {U : Subgroup G // H ≤ U} ≤ Nat.card (Subgroup Γ) := by
  by_cases s : ∀ N : Subgroup G, N.Normal → N = ⊥ ∨ N = ⊤
  · by_cases mid : ∃ U : Subgroup G, H < U ∧ U < ⊤
    · exact simple G H core hn minimal s mid
    · exact two_ends H (fun e => hn (e.symm ▸ (inferInstance : (⊤ : Subgroup G).Normal))) mid
  push Not at s
  obtain ⟨N, hN, nb, nt⟩ := s
  have lower : H < N ⊔ H := by
    refine lt_of_le_not_ge le_sup_right fun h => nb ?_
    have hle : N ≤ H.normalCore := normal_le_normalCore.mpr (le_sup_left.trans h)
    exact bot_unique (core ▸ hle)
  have upper : N ⊔ H < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro eq
    apply nt
    apply minimal N
    intro g
    have hg : g ∈ N ⊔ H := by rw [eq]; trivial
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sup_of_normal_left.mp hg
    exact ⟨⟨x, hx⟩, by simpa using hy⟩
  exact blocks G H core hn minimal N hN lower upper

theorem main : H1 → H2 → OMA.R_mo_242299_R2.H2 := by
  intro simple blocks G _ _ H _ hn minimal
  let q := QuotientGroup.mk' H.normalCore
  let S := H.map q
  have surj : Function.Surjective q := QuotientGroup.mk'_surjective _
  have ker : q.ker = H.normalCore := QuotientGroup.ker_mk' _
  have hk : q.ker ≤ H := ker.le.trans H.normalCore_le
  have pull : S.comap q = H := comap_map_eq_self hk
  have core : S.normalCore = ⊥ := by
    apply (comap_eq_ker_of_surjective surj).mp
    refine le_antisymm ?_ (S.normalCore.ker_le_comap q)
    rw [ker]
    exact normal_le_normalCore.mpr ((comap_mono S.normalCore_le).trans_eq pull)
  have ns : ¬ S.Normal := by
    intro h
    exact hn (pull ▸ (inferInstance : (S.comap q).Normal))
  have trans : ∀ K : Subgroup (G ⧸ H.normalCore),
      (∀ g, ∃ k : K, (k : G ⧸ H.normalCore)⁻¹ * g ∈ S) → K = ⊤ := by
    intro K cover
    apply comap_injective surj
    rw [comap_top]
    apply minimal
    intro g
    obtain ⟨k, h⟩ := cover (q g)
    obtain ⟨x, hx⟩ := surj k.val
    refine ⟨⟨x, show q x ∈ K from hx.symm ▸ k.property⟩, ?_⟩
    change x⁻¹ * g ∈ H
    rw [← pull, mem_comap, map_mul, map_inv, hx]
    exact h
  obtain ⟨C, grp, size, bound⟩ := faithful S simple blocks core ns trans
  let f (U : {U : Subgroup G // H ≤ U}) : {V : Subgroup (G ⧸ H.normalCore) // S ≤ V} :=
    ⟨U.val.map q, map_mono U.property⟩
  refine ⟨C, grp, size.trans (H.index_map_eq surj hk), le_trans ?_ bound⟩
  apply Nat.card_le_card_of_injective f
  intro U V h
  apply Subtype.ext
  have e : U.val.map q = V.val.map q := congrArg Subtype.val h
  rw [← comap_map_eq_self (hk.trans U.property), e, comap_map_eq_self (hk.trans V.property)]

end OMA.R_mo_242299_R2_H2_R1
