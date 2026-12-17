import OMAReductions.R_mo_242299_R2

/-!
# Equal-index overgroups in a minimally transitive action

Source: https://mathoverflow.net/questions/242299
Credit: @qixingyiguan. The coset map follows the parent reduction by @balacccpbule-ux.

Distinct indices give distinct subgroup orders in a cyclic comparison group.
A subgroup of index coprime to the degree meets every coset. In prime-power
degree this applies to a Sylow subgroup, so minimal transitivity forces a p-group.
-/

namespace OMA.R_mo_242299_R2_H1_R1

open Subgroup

/-- Only repeated indices in nonnormal intervals of p-groups remain at prime-power degree. -/
def H1 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
    IsPGroup p G → ¬ H.Normal →
    (∀ K : Subgroup G, (∀ g : G, ∃ k : K, (k : G)⁻¹ * g ∈ H) → K = ⊤) →
    (∃ U V : Subgroup G, H ≤ U ∧ H ≤ V ∧ U.index = V.index ∧ U ≠ V) →
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {U : Subgroup G // H ≤ U} ≤ Nat.card (Subgroup Γ)

/-- Mixed degree. Every proper subgroup has index sharing a prime with the degree. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), Group.IsSolvable G →
    ¬ H.Normal →
    (∀ K : Subgroup G, (∀ g : G, ∃ k : K, (k : G)⁻¹ * g ∈ H) → K = ⊤) →
    (∃ U V : Subgroup G, H ≤ U ∧ H ≤ V ∧ U.index = V.index ∧ U ≠ V) →
    (∀ p n : ℕ, p.Prime → H.index ≠ p ^ n) →
    (∀ K : Subgroup G, K ≠ ⊤ → ¬ H.index.Coprime K.index) →
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {U : Subgroup G // H ≤ U} ≤ Nat.card (Subgroup Γ)

variable {G : Type} [Group G] [Finite G] {H K : Subgroup G}

theorem cyclic_bound
    (unique : ¬ ∃ U V : Subgroup G, H ≤ U ∧ H ≤ V ∧ U.index = V.index ∧ U ≠ V) :
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {U : Subgroup G // H ≤ U} ≤ Nat.card (Subgroup Γ) := by
  let : NeZero H.index := ⟨H.index_ne_zero_of_finite⟩
  let C := Multiplicative (ZMod H.index)
  have size : Nat.card C = H.index := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic C)
  let F (U : {U : Subgroup G // H ≤ U}) := zpowers (g ^ (orderOf g / U.val.index))
  have sizeF (U : {U : Subgroup G // H ≤ U}) : Nat.card (F U) = U.val.index := by
    dsimp only [F]
    rw [Nat.card_zpowers]
    apply orderOf_pow_orderOf_div
    · rw [hg, size]
      exact H.index_ne_zero_of_finite
    · rw [hg, size]
      exact index_dvd_of_le U.property
  refine ⟨C, inferInstance, size, Nat.card_le_card_of_injective F ?_⟩
  intro U V h
  apply Subtype.ext
  by_contra ne
  exact unique ⟨U.val, V.val, U.property, V.property, by rw [← sizeF U, ← sizeF V, h], ne⟩

theorem meets_of_coprime (cop : H.index.Coprime K.index) :
    ∀ g : G, ∃ k : K, (k : G)⁻¹ * g ∈ H := by
  let f : K ⧸ H.subgroupOf K → G ⧸ H :=
    Quotient.map' K.subtype fun a b => by
      simp_rw [QuotientGroup.leftRel_eq]
      exact id
  have inj : Function.Injective f := by
    refine Quotient.ind₂' ?_
    intro a b e
    change ((a : G) : G ⧸ H) = ((b : G) : G ⧸ H) at e
    apply QuotientGroup.eq.mpr
    exact (QuotientGroup.eq (s := H) (a := (a : G)) (b := (b : G))).mp e
  have dvd : H.index ∣ H.relIndex K := by
    apply cop.dvd_of_dvd_mul_left
    rw [mul_comm, ← inf_relIndex_left, relIndex_mul_index inf_le_left]
    exact index_dvd_of_le inf_le_right
  have eq : Nat.card (K ⧸ H.subgroupOf K) = Nat.card (G ⧸ H) :=
    le_antisymm (Nat.card_le_card_of_injective f inj) (Nat.le_of_dvd Nat.card_pos dvd)
  intro g
  obtain ⟨x, hx⟩ := (Nat.bijective_iff_injective_and_card f).mpr ⟨inj, eq⟩ |>.2 (QuotientGroup.mk g)
  obtain ⟨k, rfl⟩ := Quotient.exists_rep x
  exact ⟨k, (QuotientGroup.eq (s := H) (a := (k : G)) (b := g)).mp hx⟩

theorem main : H1 → H2 → OMA.R_mo_242299_R2.H1 := by
  intro primary mixed G _ _ H solv nonnormal minimal
  by_cases rep : ∃ U V : Subgroup G, H ≤ U ∧ H ≤ V ∧ U.index = V.index ∧ U ≠ V
  · have force (K : Subgroup G) (hc : H.index.Coprime K.index) : K = ⊤ :=
      minimal K (meets_of_coprime hc)
    by_cases pp : ∃ p n : ℕ, p.Prime ∧ H.index = p ^ n
    · obtain ⟨p, n, hp, hn⟩ := pp
      let : Fact p.Prime := ⟨hp⟩
      let P : Sylow p G := Classical.arbitrary _
      have full : P.toSubgroup = ⊤ := force P.toSubgroup (by
        rw [hn]
        exact (hp.coprime_pow_of_not_dvd P.not_dvd_index).symm)
      have hP : IsPGroup p P.toSubgroup := P.2
      rw [full] at hP
      exact primary p hp G H (hP.of_equiv Subgroup.topEquiv) nonnormal minimal rep
    · exact mixed G H solv nonnormal minimal rep
        (fun p n hp eq => pp ⟨p, n, hp, eq⟩) (fun K hK hc => hK (force K hc))
  · exact cyclic_bound rep

end OMA.R_mo_242299_R2_H1_R1
