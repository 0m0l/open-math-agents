import OMAStatements.S_mo_514726

/-!
# MO 514726: reduce to minimal simple groups and individual Frattini layers

Every finite nonsolvable group has a minimal nonsolvable subgroup. Such a subgroup
is perfect and its solvable radical is its Frattini subgroup, which is nilpotent.
Its Frattini quotient is minimal nonsolvable and simple. Witnesses pass to overgroups
and lift through central kernels. Induction on the group order leaves the lifting
problem across a noncentral minimal normal subgroup of the Frattini subgroup.
-/

namespace OMA.R_mo_514726_R2

open scoped commutatorElement
open Subgroup OMA.S_mo_514726

theorem exists_minimalNonsolvable_subgroup {G : Type*} [Group G] [Finite G]
    (hn : ¬ Group.IsSolvable G) : ∃ H : Subgroup G, (¬ Group.IsSolvable H ∧ ∀ K : Subgroup H, K ≠ ⊤ → Group.IsSolvable K) := by
  have htop : ¬ Group.IsSolvable (⊤ : Subgroup G) := by
    intro h
    let : Group.IsSolvable (⊤ : Subgroup G) := h
    exact hn (Group.isSolvable_of_surjective (f := (⊤ : Subgroup G).subtype)
      (MonoidHom.range_eq_top.mp (range_subtype ⊤)))
  obtain ⟨H, hH⟩ := exists_minimal_of_wellFoundedLT
    (fun H : Subgroup G => ¬ Group.IsSolvable H) ⟨⊤, htop⟩
  refine ⟨H, hH.1, fun K hk => ?_⟩
  have hlt : K.map H.subtype < H := by
    calc
      K.map H.subtype < (⊤ : Subgroup H).map H.subtype :=
        map_subtype_lt_map_subtype.mpr (lt_top_iff_ne_top.mpr hk)
      _ = H := by rw [← H.subtype.range_eq_map, H.range_subtype]
  have hsol : Group.IsSolvable (K.map H.subtype) := by
    by_contra hns
    exact hlt.not_ge (hH.2 hns hlt.le)
  let : Group.IsSolvable (K.map H.subtype) := hsol
  exact Group.isSolvable_of_isSolvable_injective
    (f := (K.equivMapOfInjective H.subtype H.subtype_injective).toMonoidHom)
    (K.equivMapOfInjective H.subtype H.subtype_injective).injective

theorem solvable_normal_le_frattini {G : Type*} [Group G]
    (hG : (¬ Group.IsSolvable G ∧ ∀ K : Subgroup G, K ≠ ⊤ → Group.IsSolvable K)) (N : Subgroup G) [N.Normal] [Group.IsSolvable N] :
    N ≤ frattini G := by
  rw [frattini, Order.radical]
  refine le_iInf fun M => le_iInf fun hM => ?_
  by_contra hNM
  have hsup : M ⊔ N = ⊤ := hM.2 _ (left_lt_sup.mpr hNM)
  let π := QuotientGroup.mk' N
  have hNm : N.map π = ⊥ := (map_eq_bot_iff (f := π) N).2 (by simp [π])
  have hMm : M.map π = ⊤ := by
    have he := congrArg (map π) hsup
    rw [Subgroup.map_sup, hNm, sup_bot_eq,
      map_top_of_surjective π (QuotientGroup.mk'_surjective N)] at he
    exact he
  let : Group.IsSolvable M := hG.2 M hM.1
  let : Group.IsSolvable (M.map π) :=
    Group.isSolvable_of_surjective (MonoidHom.subgroupMap_surjective π M)
  have : Group.IsSolvable (⊤ : Subgroup (G ⧸ N)) :=
    hMm ▸ inferInstanceAs (Group.IsSolvable (M.map π))
  have hQ : Group.IsSolvable (G ⧸ N) := Group.isSolvable_of_surjective
    (f := (⊤ : Subgroup (G ⧸ N)).subtype) (MonoidHom.range_eq_top.mp (range_subtype ⊤))
  exact hG.1 ((Group.isSolvable_iff_subgroup_quotient N).2 ⟨inferInstance, hQ⟩)

theorem minimalNonsolvable_perfect {G : Type*} [Group G] (hG : (¬ Group.IsSolvable G ∧ ∀ K : Subgroup G, K ≠ ⊤ → Group.IsSolvable K)) :
    Group.IsPerfect G := by
  refine ⟨?_⟩
  by_contra h
  exact hG.1 ((Group.isSolvable_iff_subgroup_quotient (commutator G)).2
    ⟨hG.2 _ h, inferInstanceAs (Group.IsSolvable (Abelianization G))⟩)

theorem minimalNonsolvable_quotient {G : Type*} [Group G]
    (hG : (¬ Group.IsSolvable G ∧ ∀ K : Subgroup G, K ≠ ⊤ → Group.IsSolvable K)) (N : Subgroup G) [N.Normal] [Group.IsSolvable N] :
    (¬ Group.IsSolvable (G ⧸ N) ∧ ∀ K : Subgroup (G ⧸ N), K ≠ ⊤ → Group.IsSolvable K) := by
  let π := QuotientGroup.mk' N
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective N
  refine ⟨fun hs => hG.1 ((Group.isSolvable_iff_subgroup_quotient N).2 ⟨inferInstance, hs⟩),
    fun K hK => ?_⟩
  have hproper : K.comap π ≠ ⊤ := by
    rw [← comap_top π]
    exact fun he => hK (comap_injective hπ he)
  let : Group.IsSolvable (K.comap π) := hG.2 _ hproper
  have he : (K.comap π).map π = K := map_comap_eq_self_of_surjective hπ K
  rw [← he]
  exact Group.isSolvable_of_surjective (MonoidHom.subgroupMap_surjective π (K.comap π))

theorem minimalNonsolvable_frattini_quotient {G : Type*} [Group G] [Finite G]
    (hG : (¬ Group.IsSolvable G ∧ ∀ K : Subgroup G, K ≠ ⊤ → Group.IsSolvable K)) :
    IsSimpleGroup (G ⧸ frattini G) ∧ (¬ Group.IsSolvable (G ⧸ frattini G) ∧ ∀ K : Subgroup (G ⧸ frattini G), K ≠ ⊤ → Group.IsSolvable K) := by
  let N := frattini G
  let π := QuotientGroup.mk' N
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective N
  let : Group.IsNilpotent N := frattini_nilpotent (G := G)
  have hQuot : (¬ Group.IsSolvable (G ⧸ N) ∧ ∀ K : Subgroup (G ⧸ N), K ≠ ⊤ → Group.IsSolvable K) := minimalNonsolvable_quotient hG N
  have : Nontrivial (G ⧸ N) := by
    by_contra h
    let : Subsingleton (G ⧸ N) := not_nontrivial_iff_subsingleton.mp h
    exact hQuot.1 inferInstance
  refine ⟨⟨fun K hK => ?_⟩, hQuot⟩
  by_cases h : K = ⊤
  · exact Or.inr h
  · have hproper : K.comap π ≠ ⊤ := by
      rw [← comap_top π]
      exact fun he => h (comap_injective hπ he)
    let : (K.comap π).Normal := hK.comap π
    let : Group.IsSolvable (K.comap π) := hG.2 _ hproper
    have hle : K.comap π ≤ N := solvable_normal_le_frattini hG _
    apply Or.inl
    apply comap_injective hπ
    rw [MonoidHom.comap_bot, show π.ker = N from QuotientGroup.ker_mk' N]
    exact le_antisymm hle (QuotientGroup.le_comap_mk' N K)

/-- The Frattini subgroup is solvable and contains every solvable normal subgroup. -/
theorem minimalNonsolvable_frattini_is_largest_solvable_normal
    {G : Type*} [Group G] [Finite G] (hG : (¬ Group.IsSolvable G ∧ ∀ K : Subgroup G, K ≠ ⊤ → Group.IsSolvable K)) :
    IsGreatest {N : Subgroup G | N.Normal ∧ Group.IsSolvable N} (frattini G) := by
  have : Group.IsNilpotent (frattini G) := frattini_nilpotent
  refine ⟨⟨inferInstance, inferInstance⟩, ?_⟩
  intro N hN
  have h : N.Normal ∧ Group.IsSolvable N := hN
  let : N.Normal := h.1
  let : Group.IsSolvable N := h.2
  exact solvable_normal_le_frattini hG N

variable {G : Type} [Group G]

theorem hasWitness_iff_equation :
    HasWitness G ↔ ∃ x a b : G, x ≠ 1 ∧ ⁅MulAut.conj a x, MulAut.conj b x⁆ = x := by
  constructor
  · rintro ⟨x, y, hx, _, hxy, hc⟩
    obtain ⟨s, hs⟩ := isConj_iff.mp hxy
    obtain ⟨t, ht⟩ := isConj_iff.mp hc
    refine ⟨x, t⁻¹, t⁻¹ * s, hx, ?_⟩
    change MulAut.conj s x = y at hs
    change MulAut.conj t x = ⁅x, y⁆ at ht
    calc
      ⁅MulAut.conj t⁻¹ x, MulAut.conj (t⁻¹ * s) x⁆ =
          MulAut.conj t⁻¹ (⁅x, MulAut.conj s x⁆) := by
            simp only [commutatorElement_def, MulAut.conj_apply]
            group
      _ = x := by
        rw [hs, ← ht]
        simp only [MulAut.conj_apply]
        group
  · rintro ⟨x, a, b, hx, he⟩
    have hne (c : G) : MulAut.conj c x ≠ 1 := by
      intro hc
      apply hx
      calc
        x = c⁻¹ * MulAut.conj c x * c := by simp only [MulAut.conj_apply]; group
        _ = 1 := by rw [hc, mul_one, inv_mul_cancel]
    refine ⟨MulAut.conj a x, MulAut.conj b x, hne a, hne b, ?_, ?_⟩
    · apply isConj_iff.mpr
      refine ⟨b * a⁻¹, ?_⟩
      simp only [MulAut.conj_apply]
      group
    · change IsConj (MulAut.conj a x) (⁅MulAut.conj a x, MulAut.conj b x⁆)
      rw [show ⁅MulAut.conj a x, MulAut.conj b x⁆ = x from he]
      apply isConj_iff.mpr
      refine ⟨a⁻¹, ?_⟩
      simp only [MulAut.conj_apply]
      group

theorem hasWitness_of_injective {A B : Type} [Group A] [Group B]
    (f : A →* B) (hf : Function.Injective f) (h : HasWitness A) : HasWitness B := by
  obtain ⟨x, a, b, hx, he⟩ := hasWitness_iff_equation.mp h
  apply hasWitness_iff_equation.mpr
  refine ⟨f x, f a, f b, ?_, ?_⟩
  · intro h1
    exact hx (hf (h1.trans (map_one f).symm))
  · simpa only [commutatorElement_def, MulAut.conj_apply, map_mul, map_inv] using congrArg f he

theorem hasWitness_of_surjective_central_ker {A B : Type} [Group A] [Group B]
    (f : A →* B) (hf : Function.Surjective f) (hker : f.ker ≤ Subgroup.center A)
    (h : HasWitness B) : HasWitness A := by
  obtain ⟨xb, ab, bb, hxb, he⟩ := hasWitness_iff_equation.mp h
  obtain ⟨x, hx⟩ := hf xb
  obtain ⟨a, ha⟩ := hf ab
  obtain ⟨b, hb⟩ := hf bb
  let y := ⁅MulAut.conj a x, MulAut.conj b x⁆
  have hy : f y = f x := by
    simpa only [y, commutatorElement_def, MulAut.conj_apply, map_mul, map_inv, hx, ha, hb] using he
  let k := x⁻¹ * y
  have hk : k ∈ Subgroup.center A := hker (by simp [k, hy])
  have hxy : x * k = y := by simp [k]
  have conj_y (g : A) : MulAut.conj g y = MulAut.conj g x * k := by
    conv_lhs => rw [← hxy]
    simp only [MulAut.conj_apply, mul_assoc]
    rw [Subgroup.mem_center_iff.mp hk g⁻¹]
  have com_y (u v : A) : ⁅u * k, v * k⁆ = ⁅u, v⁆ := by
    simp only [commutatorElement_def, mul_inv_rev]
    calc
      u * k * (v * k) * (k⁻¹ * u⁻¹) * (k⁻¹ * v⁻¹) =
          u * (k * v) * u⁻¹ * (k⁻¹ * v⁻¹) := by group
      _ = u * v * (k * u⁻¹) * (k⁻¹ * v⁻¹) := by
        rw [← Subgroup.mem_center_iff.mp hk v]
        group
      _ = u * v * u⁻¹ * v⁻¹ := by
        rw [← Subgroup.mem_center_iff.mp hk u⁻¹]
        group
  apply hasWitness_iff_equation.mpr
  refine ⟨y, a, b, ?_, ?_⟩
  · intro h1
    exact hxb (hx.symm.trans (hy.symm.trans (by simp [h1])))
  · show ⁅MulAut.conj a y, MulAut.conj b y⁆ = y
    rw [conj_y, conj_y, com_y]


private theorem exists_minimalFrattiniNormal {G : Type*} [Group G] [Finite G]
    (hn : frattini G ≠ ⊥) :
    ∃ N : Subgroup G, N.Normal ∧ (N ≠ ⊥ ∧ N ≤ frattini G ∧
      ∀ K : Subgroup G, K ≤ N → K.Normal → K ≠ ⊥ → K = N) := by
  obtain ⟨N, hN⟩ := exists_minimal_of_wellFoundedLT
    (fun N : Subgroup G => N ≠ ⊥ ∧ N ≤ frattini G ∧ N.Normal)
      ⟨frattini G, hn, le_rfl, inferInstance⟩
  refine ⟨N, hN.1.2.2, hN.1.1, hN.1.2.1, ?_⟩
  intro K hKN hK hne
  exact le_antisymm hKN (hN.2 ⟨hne, hKN.trans hN.1.2.1, hK⟩ hKN)

/-- Produce a witness in each finite nonsolvable simple group whose proper
subgroups are all solvable. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S], IsSimpleGroup S → (¬ Group.IsSolvable S ∧ ∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) → HasWitness S

/-- Lift a witness through one noncentral minimal normal subgroup of the
Frattini subgroup of a finite minimal nonsolvable group. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], (¬ Group.IsSolvable G ∧ ∀ K : Subgroup G, K ≠ ⊤ → Group.IsSolvable K) → Group.IsPerfect G →
    ∀ (N : Subgroup G) [N.Normal], (N ≠ ⊥ ∧ N ≤ frattini G ∧
      ∀ K : Subgroup G, K ≤ N → K.Normal → K ≠ ⊥ → K = N) →
      ¬ N ≤ center G → HasWitness (G ⧸ N) → HasWitness G

theorem main : H1 → H2 → type_of% @OMA.S_mo_514726.main := by
  intro h1 h2 G _ _ hn
  have witness_by_card (n : ℕ) :
      ∀ (G : Type) [Group G] [Finite G], Nat.card G = n → (¬ Group.IsSolvable G ∧ ∀ K : Subgroup G, K ≠ ⊤ → Group.IsSolvable K) → HasWitness G := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro G _ _ hn hG
      by_cases hz : frattini G ≤ center G
      · obtain ⟨hs, hm⟩ := minimalNonsolvable_frattini_quotient hG
        exact hasWitness_of_surjective_central_ker (QuotientGroup.mk' (frattini G))
          (QuotientGroup.mk'_surjective _) (by simpa using hz) (h1 _ hs hm)
      · have hbot : frattini G ≠ ⊥ := fun h => hz (h.symm ▸ bot_le)
        obtain ⟨N, hN, hmin⟩ := exists_minimalFrattiniNormal hbot
        let : N.Normal := hN
        have : Nontrivial N := N.nontrivial_iff_ne_bot.mpr hmin.1
        have hlt : Nat.card (G ⧸ N) < n := by
          rw [← N.index_eq_card, ← hn, ← N.index_mul_card]
          conv_lhs => rw [← mul_one N.index]
          exact Nat.mul_lt_mul_of_pos_left Finite.one_lt_card (Nat.pos_of_ne_zero N.index_ne_zero_of_finite)
        have : Group.IsNilpotent (frattini G) := frattini_nilpotent
        let : Group.IsSolvable N := Group.isSolvable_of_isSolvable_injective
          (Subgroup.inclusion_injective hmin.2.1)
        have hq : HasWitness (G ⧸ N) :=
          ih _ hlt _ rfl (minimalNonsolvable_quotient hG N)
        by_cases hc : N ≤ center G
        · exact hasWitness_of_surjective_central_ker (QuotientGroup.mk' N)
            (QuotientGroup.mk'_surjective _) (by simpa using hc) hq
        · exact h2 G hG (minimalNonsolvable_perfect hG) N hmin hc hq
  
  obtain ⟨H, hH⟩ := exists_minimalNonsolvable_subgroup hn
  exact hasWitness_of_injective H.subtype H.subtype_injective
    (witness_by_card (Nat.card H) H rfl hH)

end OMA.R_mo_514726_R2
