import OMAStatements.S_mo_428193
import Mathlib

/-!
# Proof for MathOverflow 428193: Equivalence of definitions of complete reducibility

We prove `OMA.S_mo_428193.main`: for any group `G`, any complex vector space `V`, and any
`ρ : Representation ℂ G V`, `Def1 ρ` (internal direct sum of irreducible subrepresentations)
is equivalent to `Def2 ρ` (every subrepresentation has a complementary subrepresentation).

Both directions follow the standard algebraic Zorn's Lemma arguments:
* `Def1 → Def2`: Take a maximal subset `J` of the irreducible summands whose supremum is disjoint
  from `U`. Irreducibility of any summand `W i` forces `W i ≤ U ⊔ ⨆ j ∈ J, W j`.
* `Def2 → Def1`: First show every nonzero invariant subspace contains an irreducible one (via a
  maximal invariant subspace missing a nonzero vector); then take a maximal independent family of
  irreducible subrepresentations, whose complement must be `⊥`.
-/

namespace OMA.P_mo_428193

open OMA.S_mo_428193

private lemma isInvariant_bot {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : IsInvariant ρ (⊥ : Submodule ℂ V) := by
  intro g w hw
  rw [Submodule.mem_bot] at hw ⊢
  rw [hw, map_zero]

private lemma isInvariant_inf {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {A B : Submodule ℂ V}
    (hA : IsInvariant ρ A) (hB : IsInvariant ρ B) : IsInvariant ρ (A ⊓ B) :=
  fun g _ hw => ⟨hA g _ hw.1, hB g _ hw.2⟩

private lemma isInvariant_sup {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {A B : Submodule ℂ V}
    (hA : IsInvariant ρ A) (hB : IsInvariant ρ B) : IsInvariant ρ (A ⊔ B) := by
  intro g w hw
  rcases Submodule.mem_sup.mp hw with ⟨a, ha, b, hb, rfl⟩
  rw [map_add]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (hA g a ha))
    (Submodule.mem_sup_right (hB g b hb))

private lemma isInvariant_iSup {G V ι : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {F : ι → Submodule ℂ V} (hF : ∀ i, IsInvariant ρ (F i)) :
    IsInvariant ρ (⨆ i, F i) := by
  intro g w hw
  change w ∈ (⨆ i, F i).comap (ρ g)
  have hle : (⨆ i, F i) ≤ (⨆ i, F i).comap (ρ g) :=
    iSup_le fun i x hx => le_iSup F i (hF i g x hx)
  exact hle hw

private lemma isInvariant_biSup {G V ι : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {F : ι → Submodule ℂ V} {P : ι → Prop}
    (hF : ∀ i, P i → IsInvariant ρ (F i)) :
    IsInvariant ρ (⨆ (i) (_ : P i), F i) := by
  intro g w hw
  change w ∈ (⨆ (i) (_ : P i), F i).comap (ρ g)
  have hle : (⨆ (i) (_ : P i), F i) ≤ (⨆ (i) (_ : P i), F i).comap (ρ g) :=
    iSup₂_le fun i hi x hx => le_iSup₂ (f := fun i _ => F i) i hi (hF i hi g x hx)
  exact hle hw

private noncomputable def submoduleOfDirectedSetUnion {V : Type} [AddCommGroup V] [Module ℂ V]
    {c : Set (Submodule ℂ V)} (hne : c.Nonempty) (hc : IsChain (· ≤ ·) c) :
    Submodule ℂ V where
  carrier := ⋃ M ∈ c, (M : Set V)
  add_mem' {x y} hx hy := by
    simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop] at hx hy ⊢
    rcases hx with ⟨M₁, hM₁, hx₁⟩
    rcases hy with ⟨M₂, hM₂, hy₂⟩
    rcases hc.total hM₁ hM₂ with h12 | h21
    · exact ⟨M₂, hM₂, M₂.add_mem (h12 hx₁) hy₂⟩
    · exact ⟨M₁, hM₁, M₁.add_mem hx₁ (h21 hy₂)⟩
  zero_mem' := by
    rcases hne with ⟨M₀, hM₀⟩
    exact Set.mem_biUnion hM₀ M₀.zero_mem
  smul_mem' r {x} hx := by
    simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop] at hx ⊢
    rcases hx with ⟨M, hM, hxM⟩
    exact ⟨M, hM, M.smul_mem r hxM⟩

private lemma def1_to_def2 {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (h : Def1 ρ) : Def2 ρ := by
  classical
  rcases h with ⟨ι, _, W, hW, hint⟩
  intro U hU
  let 𝒞 : Set (Set ι) := { J : Set ι | Disjoint U (⨆ i ∈ J, W i) }
  have hchain : ∀ c ⊆ 𝒞, IsChain (· ⊆ ·) c → ∃ ub ∈ 𝒞, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hc
    refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    by_cases hce : c = ∅
    · subst hce
      change Disjoint U (⨆ i ∈ ⋃₀ (∅ : Set (Set ι)), W i)
      simp
    · have hne : c.Nonempty := Set.nonempty_iff_ne_empty.mpr hce
      let D : Set (Submodule ℂ V) := (fun J => ⨆ i ∈ J, W i) '' c
      have hDne : D.Nonempty := hne.image _
      have hDc : IsChain (· ≤ ·) D := by
        rintro _ ⟨J₁, hJ₁, rfl⟩ _ ⟨J₂, hJ₂, rfl⟩ _
        rcases hc.total hJ₁ hJ₂ with h12 | h21
        · left; exact iSup₂_le fun i hi => le_iSup₂ (f := fun i _ => W i) i (h12 hi)
        · right; exact iSup₂_le fun i hi => le_iSup₂ (f := fun i _ => W i) i (h21 hi)
      let M := submoduleOfDirectedSetUnion hDne hDc
      have hle : (⨆ i ∈ ⋃₀ c, W i) ≤ M := by
        refine iSup₂_le fun i hi x hx => ?_
        rcases Set.mem_sUnion.mp hi with ⟨J, hJc, hiJ⟩
        exact Set.mem_biUnion ⟨J, hJc, rfl⟩ (le_iSup₂ (f := fun i _ => W i) i hiJ hx)
      change Disjoint U (⨆ i ∈ ⋃₀ c, W i)
      rw [Submodule.disjoint_def]
      intro u huU huM
      have huM' := hle huM
      change u ∈ ⋃ N ∈ D, (N : Set V) at huM'
      rcases Set.mem_iUnion₂.mp huM' with ⟨_, ⟨J, hJc, rfl⟩, huJ⟩
      exact Submodule.disjoint_def.mp (hcS hJc) u huU huJ
  obtain ⟨J, hJC, hmax⟩ := zorn_subset 𝒞 hchain
  let U' : Submodule ℂ V := ⨆ i ∈ J, W i
  have hU'inv : IsInvariant ρ U' := isInvariant_biSup fun i _ => (hW i).1
  have hdisj : Disjoint U U' := hJC
  have hcodisj : Codisjoint U U' := by
    rw [codisjoint_iff]
    have hWle : ∀ i : ι, W i ≤ U ⊔ U' := by
      intro i₀
      let K : Submodule ℂ V := W i₀ ⊓ (U ⊔ U')
      have hKinv : IsInvariant ρ K := isInvariant_inf (hW i₀).1 (isInvariant_sup hU hU'inv)
      rcases (hW i₀).2.2 K hKinv inf_le_left with hbot | htop
      · exfalso
        have hdisjK : Disjoint (W i₀) (U ⊔ U') := disjoint_iff.mpr hbot
        have hinsert : insert i₀ J ∈ 𝒞 := by
          have hsup_eq : (⨆ i ∈ insert i₀ J, W i) = U' ⊔ W i₀ := by
            apply le_antisymm
            · refine iSup₂_le fun i hi => ?_
              rcases Set.mem_insert_iff.mp hi with rfl | hiJ
              · exact le_sup_right
              · exact le_trans (le_iSup₂ (f := fun i _ => W i) i hiJ) le_sup_left
            · refine sup_le ?_ (le_iSup₂ (f := fun i _ => W i) i₀ (Set.mem_insert _ _))
              exact iSup₂_le fun i hi => le_iSup₂ (f := fun i _ => W i) i (Set.mem_insert_of_mem _ hi)
          change Disjoint U (⨆ i ∈ insert i₀ J, W i)
          rw [hsup_eq, Submodule.disjoint_def]
          intro x hxU hxUW
          rcases Submodule.mem_sup.mp hxUW with ⟨u', hu', w, hw, rfl⟩
          have hw_in : w ∈ U ⊔ U' := by
            have h1 : u' + w ∈ U ⊔ U' := Submodule.mem_sup_left hxU
            have h2 : u' ∈ U ⊔ U' := Submodule.mem_sup_right hu'
            simpa using (U ⊔ U').sub_mem h1 h2
          have hw0 : w = 0 := Submodule.disjoint_def.mp hdisjK w hw hw_in
          rw [hw0, add_zero] at hxU ⊢
          exact Submodule.disjoint_def.mp hdisj u' hxU hu'
        have hJsub : insert i₀ J ⊆ J := hmax hinsert (Set.subset_insert _ _)
        have hi0J : i₀ ∈ J := hJsub (Set.mem_insert i₀ J)
        have hWsub : W i₀ ≤ U ⊔ U' := le_trans (le_iSup₂ (f := fun i _ => W i) i₀ hi0J) le_sup_right
        have hKeq : K = W i₀ := inf_eq_left.mpr hWsub
        rw [hKeq] at hbot
        exact (hW i₀).2.1 hbot
      · exact (inf_eq_left.mp htop)
    rw [eq_top_iff]
    intro v hv_top
    clear hv_top
    obtain ⟨f, rfl⟩ := hint.surjective v
    induction f using DirectSum.induction_on with
    | zero =>
        rw [map_zero]
        exact (U ⊔ U').zero_mem
    | of i x =>
        rw [DirectSum.coeAddMonoidHom_of]
        exact hWle i x.2
    | add x y hx hy =>
        rw [map_add]
        exact (U ⊔ U').add_mem hx hy
  exact ⟨U', hU'inv, hdisj, hcodisj⟩

private lemma exists_irreducible_le {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (hdef : Def2 ρ) {M : Submodule ℂ V}
    (hMinv : IsInvariant ρ M) (hMne : M ≠ ⊥) :
    ∃ W : Submodule ℂ V, W ≤ M ∧ IsIrreducibleSub ρ W := by
  obtain ⟨v, hvM, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hMne
  let 𝒮 : Set (Submodule ℂ V) := { K : Submodule ℂ V | K ≤ M ∧ IsInvariant ρ K ∧ v ∉ K }
  have hchain : ∀ c ⊆ 𝒮, IsChain (· ≤ ·) c → ∃ ub ∈ 𝒮, ∀ K ∈ c, K ≤ ub := by
    intro c hcS hc
    by_cases hce : c = ∅
    · subst hce
      refine ⟨⊥, ⟨bot_le, isInvariant_bot ρ, ?_⟩, fun _ h => absurd h (Set.notMem_empty _)⟩
      intro h
      rw [Submodule.mem_bot] at h
      exact hv0 h
    · have hne : c.Nonempty := Set.nonempty_iff_ne_empty.mpr hce
      let K := submoduleOfDirectedSetUnion hne hc
      refine ⟨K, ⟨?_, ?_, ?_⟩, fun K' hK' x hx => Set.mem_biUnion hK' hx⟩
      · intro x hx
        change x ∈ ⋃ N ∈ c, (N : Set V) at hx
        rcases Set.mem_iUnion₂.mp hx with ⟨K', hK', hx'⟩
        exact (hcS hK').1 hx'
      · intro g x hx
        change x ∈ ⋃ N ∈ c, (N : Set V) at hx
        change (ρ g) x ∈ ⋃ N ∈ c, (N : Set V)
        rcases Set.mem_iUnion₂.mp hx with ⟨K', hK', hx'⟩
        exact Set.mem_iUnion₂.mpr ⟨K', hK', (hcS hK').2.1 g x hx'⟩
      · intro hvK
        change v ∈ ⋃ N ∈ c, (N : Set V) at hvK
        rcases Set.mem_iUnion₂.mp hvK with ⟨K', hK', hv'⟩
        exact (hcS hK').2.2 hv'
  obtain ⟨K₀, hK₀S, hmax⟩ := zorn_le₀ 𝒮 hchain
  rcases hK₀S with ⟨hK₀M, hK₀inv, hvK₀⟩
  obtain ⟨K₀', hK₀'inv, hK₀compl⟩ := hdef K₀ hK₀inv
  let W : Submodule ℂ V := M ⊓ K₀'
  have hWinv : IsInvariant ρ W := isInvariant_inf hMinv hK₀'inv
  have hWne : W ≠ ⊥ := by
    intro hbot
    have htop : K₀ ⊔ K₀' = ⊤ := hK₀compl.sup_eq_top
    have hv_top : v ∈ K₀ ⊔ K₀' := htop ▸ trivial
    rcases Submodule.mem_sup.mp hv_top with ⟨k, hk, k', hk', hsum⟩
    have hk'M : k' ∈ M := by
      have : k' = v - k := eq_sub_of_add_eq' hsum
      rw [this]
      exact M.sub_mem hvM (hK₀M hk)
    have hk'W : k' ∈ W := ⟨hk'M, hk'⟩
    rw [hbot, Submodule.mem_bot] at hk'W
    rw [hk'W, add_zero] at hsum
    exact hvK₀ (hsum ▸ hk)
  refine ⟨W, inf_le_left, hWinv, hWne, fun U hUinv hUW => ?_⟩
  by_cases hUbot : U = ⊥
  · left; exact hUbot
  · right
    obtain ⟨U', hU'inv, hUcompl⟩ := hdef U hUinv
    let W₁ : Submodule ℂ V := W ⊓ U'
    have hW₁bot : W₁ = ⊥ := by
      by_contra hW₁ne
      have hv_in_U : v ∈ K₀ ⊔ U := by
        by_contra hv_not
        have hmem : K₀ ⊔ U ∈ 𝒮 :=
          ⟨sup_le hK₀M (le_trans hUW inf_le_left), isInvariant_sup hK₀inv hUinv, hv_not⟩
        have hle : K₀ ⊔ U ≤ K₀ := hmax hmem le_sup_left
        have hUK₀ : U ≤ K₀ := le_trans le_sup_right hle
        have hUbot' : U = ⊥ := by
          rw [← le_bot_iff, ← hK₀compl.inf_eq_bot]
          exact le_inf hUK₀ (le_trans hUW inf_le_right)
        exact hUbot hUbot'
      have hv_in_W₁ : v ∈ K₀ ⊔ W₁ := by
        by_contra hv_not
        have hmem : K₀ ⊔ W₁ ∈ 𝒮 :=
          ⟨sup_le hK₀M (le_trans inf_le_left inf_le_left),
            isInvariant_sup hK₀inv (isInvariant_inf hWinv hU'inv), hv_not⟩
        have hle : K₀ ⊔ W₁ ≤ K₀ := hmax hmem le_sup_left
        have hW₁K₀ : W₁ ≤ K₀ := le_trans le_sup_right hle
        have : W₁ ≤ K₀ ⊓ K₀' := le_inf hW₁K₀ (le_trans inf_le_left inf_le_right)
        rw [hK₀compl.inf_eq_bot, le_bot_iff] at this
        exact hW₁ne this
      rcases Submodule.mem_sup.mp hv_in_U with ⟨k₁, hk₁, u, hu, hsum1⟩
      rcases Submodule.mem_sup.mp hv_in_W₁ with ⟨k₂, hk₂, w₁, hw₁, hsum2⟩
      have huw₁ : u - w₁ = k₂ - k₁ := by
        have := hsum1.trans hsum2.symm
        exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm, this, add_comm])
      have huw_W : u - w₁ ∈ W := W.sub_mem (hUW hu) hw₁.1
      have hk_K₀ : k₂ - k₁ ∈ K₀ := K₀.sub_mem hk₂ hk₁
      have hzero : u - w₁ = 0 := by
        have hmem : u - w₁ ∈ K₀ ⊓ K₀' := ⟨huw₁ ▸ hk_K₀, huw_W.2⟩
        rwa [hK₀compl.inf_eq_bot, Submodule.mem_bot] at hmem
      have hu_eq : u = w₁ := sub_eq_zero.mp hzero
      have hu0 : u = 0 := by
        have hmem : u ∈ U ⊓ U' := ⟨hu, hu_eq ▸ hw₁.2⟩
        rwa [hUcompl.inf_eq_bot, Submodule.mem_bot] at hmem
      rw [hu0, add_zero] at hsum1
      exact hvK₀ (hsum1 ▸ hk₁)
    apply le_antisymm hUW
    intro w hwW
    have hw_top : w ∈ U ⊔ U' := hUcompl.sup_eq_top ▸ trivial
    rcases Submodule.mem_sup.mp hw_top with ⟨u, hu, u', hu', rfl⟩
    have hu'W : u' ∈ W := by
      have : u' = (u + u') - u := (add_sub_cancel_left u u').symm
      rw [this]
      exact W.sub_mem hwW (hUW hu)
    have hu'0 : u' = 0 := by
      have hmem : u' ∈ W₁ := ⟨hu'W, hu'⟩
      rwa [hW₁bot, Submodule.mem_bot] at hmem
    simpa [hu'0] using hu

private def FiniteIndep {V : Type} [AddCommGroup V] [Module ℂ V]
    (S : Set (Submodule ℂ V)) : Prop :=
  ∀ (t : Finset (Submodule ℂ V)), (t : Set (Submodule ℂ V)) ⊆ S →
    ∀ f : Submodule ℂ V → V, (∀ W ∈ t, f W ∈ W) → (∑ W ∈ t, f W = 0) → ∀ W ∈ t, f W = 0

private lemma finset_subset_mem_chain {α : Type*} {c : Set (Set α)}
    (hne : c.Nonempty) (hc : IsChain (· ⊆ ·) c) :
    ∀ (t : Finset α), (t : Set α) ⊆ ⋃₀ c → ∃ s ∈ c, (t : Set α) ⊆ s := by
  classical
  intro t
  induction t using Finset.induction_on with
  | empty =>
      intro _
      rcases hne with ⟨s₀, hs₀⟩
      exact ⟨s₀, hs₀, by simp⟩
  | insert a t ha ih =>
      intro hsub
      have ht : (t : Set α) ⊆ ⋃₀ c := Set.Subset.trans (Finset.coe_subset.mpr (Finset.subset_insert _ _)) hsub
      obtain ⟨s₁, hs₁, hts₁⟩ := ih ht
      have ha_mem : a ∈ ⋃₀ c := hsub (Finset.mem_coe.mpr (Finset.mem_insert_self a t))
      rcases Set.mem_sUnion.mp ha_mem with ⟨s₂, hs₂, has₂⟩
      rcases hc.total hs₁ hs₂ with h12 | h21
      · refine ⟨s₂, hs₂, ?_⟩
        rw [Finset.coe_insert]
        exact Set.insert_subset has₂ (Set.Subset.trans hts₁ h12)
      · refine ⟨s₁, hs₁, ?_⟩
        rw [Finset.coe_insert]
        exact Set.insert_subset (h21 has₂) hts₁

private lemma def2_to_def1 {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (hdef : Def2 ρ) : Def1 ρ := by
  let ℱ : Set (Set (Submodule ℂ V)) :=
    { S : Set (Submodule ℂ V) |
      (∀ W ∈ S, IsIrreducibleSub ρ W) ∧ FiniteIndep S }
  have hchain : ∀ c ⊆ ℱ, IsChain (· ⊆ ·) c → ∃ ub ∈ ℱ, ∀ s ∈ c, s ⊆ ub := by
    intro c hcF hc
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rintro W ⟨S, hSc, hWS⟩
      exact (hcF hSc).1 W hWS
    · intro t ht f hf hsum W hWt
      by_cases hce : c = ∅
      · subst hce
        have ht_empty : t = ∅ := by
          rw [← Finset.coe_eq_empty]
          exact Set.subset_empty_iff.mp (by simpa using ht)
        subst ht_empty
        exact absurd hWt (Finset.notMem_empty _)
      · have hne : c.Nonempty := Set.nonempty_iff_ne_empty.mpr hce
        obtain ⟨S, hSc, htS⟩ := finset_subset_mem_chain hne hc t ht
        exact (hcF hSc).2 t htS f hf hsum W hWt
  obtain ⟨S, hSF, hmax⟩ := zorn_subset ℱ hchain
  rcases hSF with ⟨hSirr, hSindep⟩
  let M : Submodule ℂ V := ⨆ W ∈ S, W
  have hMinv : IsInvariant ρ M := isInvariant_biSup fun W hW => (hSirr W hW).1
  obtain ⟨M', hM'inv, hMcompl⟩ := hdef M hMinv
  have hM'bot : M' = ⊥ := by
    by_contra hM'ne
    obtain ⟨W₀, hW₀M', hW₀irr⟩ := exists_irreducible_le hdef hM'inv hM'ne
    have hdisj : Disjoint M W₀ := by
      rw [Submodule.disjoint_def]
      intro x hxM hxW₀
      have hmem : x ∈ M ⊓ M' := ⟨hxM, hW₀M' hxW₀⟩
      rwa [hMcompl.inf_eq_bot, Submodule.mem_bot] at hmem
    have hW₀not : W₀ ∉ S := by
      intro hmem
      have hle : W₀ ≤ M := le_iSup₂ (f := fun W _ => W) W₀ hmem
      have : W₀ = ⊥ := eq_bot_iff.mpr (le_trans (le_inf hle le_rfl) hdisj.le_bot)
      exact hW₀irr.2.1 this
    have hinsert : insert W₀ S ∈ ℱ := by
      refine ⟨?_, ?_⟩
      · intro W hW
        rcases Set.mem_insert_iff.mp hW with rfl | hWS
        · exact hW₀irr
        · exact hSirr W hWS
      · intro t ht f hf hsum W hWt
        classical
        by_cases hW₀t : W₀ ∈ t
        · have hsum_split : f W₀ + ∑ U ∈ t.erase W₀, f U = 0 := by
            simpa [Finset.add_sum_erase t f hW₀t] using hsum
          have hmemM : ∑ U ∈ t.erase W₀, f U ∈ M := by
            refine M.sum_mem fun U hU => ?_
            have hUS : U ∈ S := by
              have hUmem : U ∈ insert W₀ S := ht (Finset.erase_subset _ _ hU)
              exact (Set.mem_insert_iff.mp hUmem).resolve_left (Finset.ne_of_mem_erase hU)
            exact le_iSup₂ (f := fun W _ => W) U hUS (hf U (Finset.erase_subset _ _ hU))
          have hfW₀_in_M : f W₀ ∈ M := by
            have heq : f W₀ = -(∑ U ∈ t.erase W₀, f U) := eq_neg_of_add_eq_zero_left hsum_split
            rw [heq]
            exact M.neg_mem hmemM
          have hfW₀_zero : f W₀ = 0 :=
            Submodule.disjoint_def.mp hdisj (f W₀) hfW₀_in_M (hf W₀ hW₀t)
          have hsum_erase : ∑ U ∈ t.erase W₀, f U = 0 := by
            simpa [hfW₀_zero] using hsum_split
          have ht_erase_sub : (t.erase W₀ : Set (Submodule ℂ V)) ⊆ S := by
            intro U hU
            have hU' : U ∈ t ∧ U ≠ W₀ := by simpa [Finset.mem_coe, Finset.mem_erase] using hU
            exact (Set.mem_insert_iff.mp (ht hU'.1)).resolve_left hU'.2
          by_cases hW_eq : W = W₀
          · subst hW_eq; exact hfW₀_zero
          · exact hSindep (t.erase W₀) ht_erase_sub f
              (fun U hU => hf U (Finset.erase_subset _ _ hU)) hsum_erase W
              (Finset.mem_erase.mpr ⟨hW_eq, hWt⟩)
        · have htS : (t : Set (Submodule ℂ V)) ⊆ S := by
            intro U hU
            have hU' := ht hU
            exact (Set.mem_insert_iff.mp hU').resolve_left (fun h => hW₀t (h ▸ hU))
          exact hSindep t htS f hf hsum W hWt
    have hSsub : insert W₀ S ⊆ S := hmax hinsert (Set.subset_insert _ _)
    exact hW₀not (hSsub (Set.mem_insert W₀ S))
  have hMtop : M = ⊤ := by
    have h := hMcompl.sup_eq_top
    rwa [hM'bot, sup_bot_eq] at h
  classical
  refine ⟨↥S, inferInstance, fun w => w.1, fun w => hSirr w.1 w.2, ?_⟩
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hxsum : ∑ w ∈ x.support, (x w : V) = 0 := by
      rw [← hx]
      symm
      exact DFinsupp.sumAddHom_apply _ x
    let t : Finset (Submodule ℂ V) := x.support.image Subtype.val
    let f : Submodule ℂ V → V := fun W => if hW : W ∈ S then (x ⟨W, hW⟩ : V) else 0
    have hsum_eq : ∑ W ∈ t, f W = ∑ w ∈ x.support, (x w : V) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun w _ => ?_
        simp [f, w.2]
      · intro a _ b _ hab
        exact Subtype.ext hab
    have hf_mem : ∀ W ∈ t, f W ∈ W := by
      intro W hW
      rcases Finset.mem_image.mp hW with ⟨w, _, rfl⟩
      simp [f, w.2, (x w).2]
    have hzero := hSindep t (by
        intro W hW
        rcases Finset.mem_image.mp hW with ⟨w, _, rfl⟩
        exact w.2) f hf_mem (hsum_eq.trans hxsum)
    ext w
    by_cases hw : w ∈ x.support
    · have hWt : w.1 ∈ t := Finset.mem_image_of_mem _ hw
      have hfw : f w.1 = 0 := hzero w.1 hWt
      simp only [f, w.2, ↓reduceDIte] at hfw
      simpa using hfw
    · simp [DFinsupp.notMem_support_iff.mp hw]
  · intro v
    let R : Submodule ℂ V := LinearMap.range (DirectSum.coeLinearMap fun w : ↥S => w.1)
    have hMR : M ≤ R := by
      refine iSup₂_le fun W hW u hu => ?_
      refine ⟨DirectSum.of (fun w : ↥S => (w.1 : Submodule ℂ V)) ⟨W, hW⟩ ⟨u, hu⟩, ?_⟩
      simp [DirectSum.coeLinearMap_of]
    have hvR : v ∈ R := hMR (hMtop ▸ trivial)
    rcases hvR with ⟨y, rfl⟩
    exact ⟨y, rfl⟩

private lemma main_body : ∀ (G V : Type) [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V), Def1 ρ ↔ Def2 ρ := fun _ _ _ _ _ _ =>
  ⟨def1_to_def2, def2_to_def1⟩

end OMA.P_mo_428193

theorem OMA.solution : type_of% @OMA.S_mo_428193.main :=
  OMA.P_mo_428193.main_body
