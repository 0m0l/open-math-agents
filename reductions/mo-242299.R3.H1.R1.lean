import OMAReductions.R_mo_242299_R3

/-! The finite solvable squarefree case follows by induction on a minimal normal layer. -/

namespace LeftToSolve.MO242299Squarefree

open scoped BigOperators Pointwise

private theorem relIndex_sup_normal {G : Type*} [Group G] (K N : Subgroup G) [N.Normal] :
    K.relIndex (K ⊔ N) = K.relIndex N := by
  rw [← Subgroup.relIndex_subgroupOf (H := K) (show N ≤ K ⊔ N from le_sup_right)]
  symm
  exact LeftToSolve.MO242299.restrict_index (K.subgroupOf (K ⊔ N)) (N.subgroupOf (K ⊔ N)) (by
    intro g
    obtain ⟨n, hn, k, hk, he⟩ :=
      Subgroup.mem_sup_of_normal_left.mp (show (g : G) ∈ N ⊔ K from sup_comm K N ▸ g.property)
    exact ⟨⟨n, (show N ≤ K ⊔ N from le_sup_right) hn⟩, hn, ⟨k, (show K ≤ K ⊔ N from le_sup_left) hk⟩, hk, Subtype.ext he⟩)

/-- Relative index in a quotient, with the two factors from the kernel made explicit. -/
theorem quotient_relIndex_mul {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    {H K : Subgroup G} (hHK : H ≤ K) :
    (H.map (QuotientGroup.mk' N)).relIndex (K.map (QuotientGroup.mk' N)) * H.relIndex N =
      H.relIndex K * K.relIndex N := by
  rw [Subgroup.relIndex_map_map, QuotientGroup.ker_mk',
    ← relIndex_sup_normal H N, ← relIndex_sup_normal K N]
  calc
    _ = H.relIndex (K ⊔ N) := by
      rw [mul_comm]
      exact Subgroup.relIndex_mul_relIndex H (H ⊔ N) (K ⊔ N) le_sup_left
        (sup_le_sup_right hHK N)
    _ = _ := (Subgroup.relIndex_mul_relIndex H K (K ⊔ N) hHK le_sup_left).symm

private theorem subgroup_product_injective {G T : Type*} [Group G] [Group T] :
    Function.Injective (fun z : Subgroup G × Subgroup T => z.1.prod z.2) := by
  intro U W he
  apply Prod.ext
  · ext x
    have hx := SetLike.ext_iff.mp he (x, (1 : T))
    simpa [Subgroup.mem_prod] using hx
  · ext y
    have hy := SetLike.ext_iff.mp he ((1 : G), y)
    simpa [Subgroup.mem_prod] using hy

/-- For a normal layer of prime index over its bottom intersection, every
overgroup either contains the layer or normalizes the bottom intersection. -/
theorem prime_layer_overgroup_dichotomy {G : Type*} [Group G]
    (H N : Subgroup G) [N.Normal] {p : ℕ} (hp : p.Prime)
    (hi : H.relIndex N = p) :
    ∀ K : Subgroup G, H ≤ K → N ≤ K ∨ K ≤ Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G) := by
  intro K hHK
  have hd := Subgroup.relIndex_dvd_of_le_left (L := N) hHK
  rw [hi] at hd
  rcases (Nat.dvd_prime hp).mp hd with h1 | h2
  · exact Or.inl (Subgroup.relIndex_eq_one.mp h1)
  · have hm := Subgroup.relIndex_inf_mul_relIndex H K N
    rw [inf_of_le_left hHK, h2, hi] at hm
    have hr : H.relIndex (K ⊓ N) = 1 := by
      apply Nat.eq_of_mul_eq_mul_right hp.pos
      simpa using hm
    have he : K ⊓ N = H ⊓ N :=
      le_antisymm (le_inf (Subgroup.relIndex_eq_one.mp hr) inf_le_right)
        (inf_le_inf_right N hHK)
    apply Or.inr
    rw [← he, Subgroup.le_normalizer_iff]
    intro k hk g hg
    exact ⟨K.mul_mem (K.mul_mem hk hg.1) (K.inv_mem hk),
      (inferInstance : N.Normal).conj_mem g hg.2 k⟩

open Classical in
/-- The two branches preserve relative rank, with the layer prime restored
on the quotient branch. -/
theorem prime_layer_interval_embedding {G : Type*} [Group G]
    (H N : Subgroup G) [N.Normal] {p : ℕ} (hp : p.Prime) (hi : H.relIndex N = p) :
    let T := Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)
    let Q := H.map (QuotientGroup.mk' N)
    ∃ f : {K : Subgroup G // H ≤ K} →
        {J : Subgroup (G ⧸ N) // Q ≤ J} ⊕ {L : Subgroup T // H.subgroupOf T ≤ L},
      Function.Injective f ∧ ∀ K,
        Sum.elim (fun J : {J : Subgroup (G ⧸ N) // Q ≤ J} => p * Q.relIndex J.val)
          (fun L : {L : Subgroup T // H.subgroupOf T ≤ L} => (H.subgroupOf T).relIndex L.val)
          (f K) = H.relIndex K.val := by
  classical
  let T := Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)
  let Q := H.map (QuotientGroup.mk' N)
  let f (K : {K : Subgroup G // H ≤ K}) :
      {J : Subgroup (G ⧸ N) // Q ≤ J} ⊕ {L : Subgroup T // H.subgroupOf T ≤ L} :=
    if N ≤ K.val then Sum.inl ⟨K.val.map (QuotientGroup.mk' N), Subgroup.map_mono K.property⟩
    else Sum.inr ⟨K.val.subgroupOf T, Subgroup.subgroupOf_mono T K.property⟩
  have hf : Function.Injective f := by
    intro K L he
    by_cases hK : N ≤ K.val <;> by_cases hL : N ≤ L.val
    · simp [f, hK, hL] at he
      have hh := congrArg (Subgroup.comap (QuotientGroup.mk' N)) he
      apply Subtype.ext
      simpa [sup_eq_right.mpr hK, sup_eq_right.mpr hL] using hh
    · simp [f, hK, hL] at he
    · simp [f, hK, hL] at he
    · simp [f, hK, hL] at he
      have hkT := (prime_layer_overgroup_dichotomy H N hp hi K.val K.property).resolve_left hK
      have hlT := (prime_layer_overgroup_dichotomy H N hp hi L.val L.property).resolve_left hL
      apply Subtype.ext
      have hk : K.val ≤ T := hkT
      have hl : L.val ≤ T := hlT
      exact (inf_of_le_left hk).symm.trans (he.trans (inf_of_le_left hl))
  refine ⟨f, hf, ?_⟩
  intro K
  by_cases hK : N ≤ K.val
  · simp only [f, if_pos hK, Sum.elim_inl]
    have h := quotient_relIndex_mul N K.property
    rw [hi, Subgroup.relIndex_eq_one.mpr hK, mul_one, mul_comm] at h
    exact h
  · simp only [f, if_neg hK, Sum.elim_inr]
    have hkT : K.val ≤ T :=
      (prime_layer_overgroup_dichotomy H N hp hi K.val K.property).resolve_left hK
    exact Subgroup.relIndex_subgroupOf hkT

open Classical in
/-- Bound an arbitrary nonnegative weighted interval by the quotient
and normalizer sums, restoring the layer prime in the quotient ranks. -/
theorem prime_layer_weighted_interval_le {G : Type*} [Group G]
    (H N : Subgroup G) [N.Normal] {p : ℕ} (hp : p.Prime) (hi : H.relIndex N = p)
    [Fintype {K : Subgroup G // H ≤ K}]
    [Fintype {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J}]
    [Fintype {L : Subgroup (Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)) //
      H.subgroupOf (Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)) ≤ L}]
    (w : ℕ → ℕ) :
    let T := Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)
    let Q := H.map (QuotientGroup.mk' N)
    (∑ K : {K : Subgroup G // H ≤ K}, w (H.relIndex K.val)) ≤
      (∑ J : {J : Subgroup (G ⧸ N) // Q ≤ J}, w (p * Q.relIndex J.val)) +
        ∑ L : {L : Subgroup T // H.subgroupOf T ≤ L}, w ((H.subgroupOf T).relIndex L.val) := by
  classical
  let T := Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)
  let Q := H.map (QuotientGroup.mk' N)
  let g : {J : Subgroup (G ⧸ N) // Q ≤ J} ⊕ {L : Subgroup T // H.subgroupOf T ≤ L} → ℕ :=
    Sum.elim (fun J => w (p * Q.relIndex J.val)) (fun L => w ((H.subgroupOf T).relIndex L.val))
  obtain ⟨f, hf, hr⟩ := prime_layer_interval_embedding H N hp hi
  change _ ≤ (∑ J, g (Sum.inl J)) + ∑ L, g (Sum.inr L)
  rw [← Fintype.sum_sum_type]
  calc
    (∑ K : {K : Subgroup G // H ≤ K}, w (H.relIndex K.val)) = ∑ K, g (f K) := by
      apply Finset.sum_congr rfl
      intro K _
      rw [← hr K]
      cases f K <;> rfl
    _ = ∑ S ∈ Finset.univ.image f, g S := (Finset.sum_image hf.injOn).symm
    _ ≤ ∑ S, g S := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

open Classical in
/-- Padding a comparison by a nontrivial group doubles its weighted sum
whenever the weight cannot decrease on adjoining the padding order. -/
theorem weighted_product_padding {Q A : Type*} [Group Q] [Group A]
    [Fintype (Subgroup Q)] [Fintype (Subgroup (Q × A))]
    (hA : 1 < Nat.card A) (w : ℕ → ℕ)
    (hw : ∀ r : ℕ, w r ≤ w (r * Nat.card A)) :
    (∑ J : Subgroup Q, w (Nat.card J)) * 2 ≤
      ∑ K : Subgroup (Q × A), w (Nat.card K) := by
  classical
  have hb : (⊥ : Subgroup A) ≠ ⊤ := by
    intro he
    have hc := congrArg (fun S : Subgroup A => Nat.card S) he
    rw [Subgroup.card_bot, Subgroup.card_top] at hc
    omega
  let f (z : Subgroup Q × Bool) : Subgroup (Q × A) :=
    z.1.prod (if z.2 then ⊤ else ⊥)
  have hf : Function.Injective f := by
    rintro ⟨S, b⟩ ⟨T, c⟩ he
    have hpair := subgroup_product_injective (a₁ := (S, if b then (⊤ : Subgroup A) else ⊥))
      (a₂ := (T, if c then (⊤ : Subgroup A) else ⊥)) he
    have hs : S = T := congrArg Prod.fst hpair
    apply Prod.ext hs
    have hbc := congrArg Prod.snd hpair
    cases b <;> cases c <;> simp_all
  let g (K : Subgroup (Q × A)) := w (Nat.card K)
  calc
    (∑ J : Subgroup Q, w (Nat.card J)) * 2 = ∑ z : Subgroup Q × Bool, w (Nat.card z.1) := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ← Finset.sum_add_distrib, Nat.mul_two]
    _ ≤ ∑ z, g (f z) := by
      apply Finset.sum_le_sum
      rintro ⟨J, b⟩ _
      change w (Nat.card J) ≤ w (Nat.card (J.prod (if b then ⊤ else ⊥ : Subgroup A)))
      rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod]
      cases b
      · simp
      · simpa only [Bool.true_eq, if_true, Subgroup.card_top] using hw (Nat.card J)
    _ = ∑ K ∈ Finset.univ.image f, g K := (Finset.sum_image hf.injOn).symm
    _ ≤ ∑ K, g K := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem prime_layer_branch_indices {G : Type} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] {p : ℕ} (hi : H.relIndex N = p) (hnon : ¬ (H ⊓ N).Normal) :
    let T := Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)
    T ≠ ⊤ ∧ (H.subgroupOf T).index * T.index = H.index ∧
      (H.map (QuotientGroup.mk' N)).index * p = H.index := by
  let T := Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)
  let Q := H.map (QuotientGroup.mk' N)
  have hT : T ≠ ⊤ := fun he => hnon (Subgroup.normalizer_eq_top_iff.mp he)
  have hHT : H ≤ T := by
    apply Subgroup.le_normalizer_iff.mpr
    intro h hh k hk
    exact ⟨H.mul_mem (H.mul_mem hh hk.1) (H.inv_mem hh),
      (inferInstance : N.Normal).conj_mem k hk.2 h⟩
  have hTmul : (H.subgroupOf T).index * T.index = H.index := Subgroup.relIndex_mul_index hHT
  have hQmul : Q.index * p = H.index := by
    rw [← hi, ← relIndex_sup_normal H N]
    have hmap : Q.index = (H ⊔ N).index := by
      rw [Subgroup.index_map, QuotientGroup.ker_mk',
        MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective N), Subgroup.index_top, mul_one]
    rw [hmap, mul_comm]
    exact Subgroup.relIndex_mul_index le_sup_left
  exact ⟨hT, hTmul, hQmul⟩

open Classical in
/-- The nonnormal-intersection branch for a divisibility-monotone weight
that ignores the layer prime. The comparison can use either smaller interval. -/
theorem lift_weighted_prime_layer_nonnormal_intersection {G : Type} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] {p : ℕ} (hp : p.Prime) (hi : H.relIndex N = p)
    (hnon : ¬ (H ⊓ N).Normal)
    [Fintype {K : Subgroup G // H ≤ K}]
    [Fintype {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J}]
    [Fintype {L : Subgroup (Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)) //
      H.subgroupOf (Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)) ≤ L}]
    (w : ℕ → ℕ) (hw : ∀ ⦃m n⦄, m ∣ n → w m ≤ w n) (hpw : ∀ m, w (p * m) = w m)
    (P : ∀ (Γ : Type) [Group Γ], Prop)
    (upper : ∃ (Γ : Type) (_ : Group Γ) (_ : Fintype (Subgroup Γ)),
      Nat.card Γ = (H.map (QuotientGroup.mk' N)).index ∧
        P (Γ × Multiplicative (ZMod p)) ∧
        (∑ J : {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J},
          w ((H.map (QuotientGroup.mk' N)).relIndex J.val)) ≤
          ∑ J : Subgroup Γ, w (Nat.card J))
    (lower :
      let T := Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)
      ∃ (Γ : Type) (_ : Group Γ) (_ : Fintype (Subgroup Γ)),
        Nat.card Γ = (H.subgroupOf T).index ∧
          P (Γ × Multiplicative (ZMod T.index)) ∧
          (∑ L : {L : Subgroup T // H.subgroupOf T ≤ L}, w ((H.subgroupOf T).relIndex L.val)) ≤
            ∑ J : Subgroup Γ, w (Nat.card J)) :
    ∃ (Γ : Type) (_ : Group Γ) (_ : Fintype (Subgroup Γ)),
      Nat.card Γ = H.index ∧ P Γ ∧
        (∑ K : {K : Subgroup G // H ≤ K}, w (H.relIndex K.val)) ≤
          ∑ J : Subgroup Γ, w (Nat.card J) := by
  classical
  let T := Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)
  let Q := H.map (QuotientGroup.mk' N)
  have ⟨hT, hTmul, hQmul⟩ := prime_layer_branch_indices H N hi hnon
  have hb := prime_layer_weighted_interval_le H N hp hi w
  simp only [hpw] at hb
  let upperSum := ∑ J : {J : Subgroup (G ⧸ N) // Q ≤ J}, w (Q.relIndex J.val)
  let lowerSum := ∑ L : {L : Subgroup T // H.subgroupOf T ≤ L}, w ((H.subgroupOf T).relIndex L.val)
  have hpad {Γ : Type} [Group Γ] [Fintype (Subgroup Γ)] [Finite Γ]
      {m : ℕ} (hm : 1 < m) (hsize : Nat.card Γ * m = H.index)
      (hgood : P (Γ × Multiplicative (ZMod m)))
      (hcount : (∑ K : {K : Subgroup G // H ≤ K}, w (H.relIndex K.val)) ≤
        (∑ J : Subgroup Γ, w (Nat.card J)) * 2) :
      ∃ (Γ' : Type) (_ : Group Γ') (_ : Fintype (Subgroup Γ')),
        Nat.card Γ' = H.index ∧ P Γ' ∧
          (∑ K : {K : Subgroup G // H ≤ K}, w (H.relIndex K.val)) ≤
            ∑ J : Subgroup Γ', w (Nat.card J) := by
    let : NeZero m := ⟨by omega⟩
    let A := Multiplicative (ZMod m)
    have hcard : Nat.card A = m :=
      (Nat.card_eq_fintype_card (α := ZMod m)).trans (ZMod.card m)
    let : Fintype (Subgroup (Γ × A)) := Fintype.ofFinite _
    refine ⟨Γ × A, inferInstance, inferInstance, ?_, hgood, hcount.trans ?_⟩
    · rw [Nat.card_prod, hcard, hsize]
    · exact weighted_product_padding (hcard.symm ▸ hm) w (fun r => hw (dvd_mul_right r _))
  by_cases hu : lowerSum ≤ upperSum
  · obtain ⟨Γ, _, _, hsize, hgood, hcount⟩ := upper
    let : Finite Γ := Nat.finite_of_card_ne_zero (hsize.symm ▸ Q.index_ne_zero_of_finite)
    apply hpad hp.one_lt (hsize.symm ▸ hQmul) hgood
    exact hb.trans ((Nat.add_le_add (show upperSum ≤ _ from hcount) (hu.trans hcount)).trans_eq
      (Nat.mul_two _).symm)
  · obtain ⟨Γ, _, _, hsize, hgood, hcount⟩ := lower
    let : Finite Γ := Nat.finite_of_card_ne_zero
      (hsize.symm ▸ (H.subgroupOf T).index_ne_zero_of_finite)
    apply hpad (T.one_lt_index_of_ne_top hT) (hsize.symm ▸ hTmul) hgood
    exact hb.trans ((Nat.add_le_add ((le_of_not_ge hu).trans hcount) (show lowerSum ≤ _ from hcount)).trans_eq
      (Nat.mul_two _).symm)

/-- In a squarefree-index interval, an avoided normal \(p\)-group layer
has prime index over the bottom intersection. -/
theorem squarefree_layer_relIndex {G : Type*} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] {p a : ℕ} (hp : p.Prime)
    (hN : Nat.card N = p ^ a) (hs : Squarefree H.index) (havoid : ¬ N ≤ H) :
    H.relIndex N = p := by
  have hd := Subgroup.relIndex_dvd_card H N
  rw [hN] at hd
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hdiv : H.relIndex N ∣ H.index := by
    rw [← relIndex_sup_normal H N]
    exact Subgroup.relIndex_dvd_index_of_le le_sup_left
  have hsq := Squarefree.squarefree_of_dvd hdiv hs
  have hk0 : k ≠ 0 := by
    intro he
    exact havoid (Subgroup.relIndex_eq_one.mp (by simpa [he] using hk))
  rw [hk, Nat.squarefree_pow_iff hp.ne_one hk0] at hsq
  simpa [hsq.2] using hk

end LeftToSolve.MO242299Squarefree

namespace LeftToSolve.MO242299Squarefree

open scoped BigOperators

/-- Left multiplication permutes the cosets of a subgroup, regardless of normality. -/
private def cosetLeftEquiv {G : Type*} [Group G] (H : Subgroup G) (g : G) : G ⧸ H ≃ G ⧸ H where
  toFun := Quotient.map' (g * ·) (by
    intro x y h
    rw [QuotientGroup.leftRel_apply] at h ⊢
    simpa [mul_assoc] using h)
  invFun := Quotient.map' (g⁻¹ * ·) (by
    intro x y h
    rw [QuotientGroup.leftRel_apply] at h ⊢
    simpa [mul_assoc] using h)
  left_inv := by
    intro x
    induction x using Quotient.inductionOn
    simp [Quotient.map'_mk'']
  right_inv := by
    intro x
    induction x using Quotient.inductionOn
    simp [Quotient.map'_mk'']

/-- A relative cocycle over a subgroup of index invertible in the coefficient
field is principal, with a parameter fixed by the subgroup. -/
theorem relative_cocycle_principal {G F V : Type*} [Group G] [Finite G] [Field F]
    [AddCommGroup V] [Module F V] (H : Subgroup G) (ρ : G →* V ≃ₗ[F] V)
    (hi : (H.index : F) ≠ 0) (c : G → V)
    (hc : ∀ x y, c (x * y) = c x + ρ x (c y)) (hH : ∀ h ∈ H, c h = 0) :
    ∃ v : V, (∀ h ∈ H, ρ h v = v) ∧ ∀ g, c g = v - ρ g v := by
  classical
  let cbar : G ⧸ H → V := Quotient.lift c (by
    intro x y h
    change QuotientGroup.leftRel H x y at h
    rw [QuotientGroup.leftRel_apply] at h
    have he := hc x (x⁻¹ * y)
    rw [hH _ h, map_zero, add_zero, mul_inv_cancel_left] at he
    exact he.symm)
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  let s := ∑ q : G ⧸ H, cbar q
  let v := (H.index : F)⁻¹ • s
  have hprincipal (g : G) : c g = v - ρ g v := by
    have ht (q : G ⧸ H) : cbar (cosetLeftEquiv H g q) = c g + ρ g (cbar q) := by
      induction q using Quotient.inductionOn
      exact hc g _
    have hsum : s = (H.index : F) • c g + ρ g s := by
      calc
        s = ∑ q : G ⧸ H, cbar (cosetLeftEquiv H g q) :=
          (Equiv.sum_comp (cosetLeftEquiv H g) cbar).symm
        _ = _ := by
          simp only [ht, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
          have hmap : (∑ q : G ⧸ H, ρ g (cbar q)) = ρ g s :=
            (map_sum (ρ g).toLinearMap cbar Finset.univ).symm
          rw [hmap]
          change (Fintype.card (G ⧸ H)) • c g + ρ g s = (H.index : F) • c g + ρ g s
          rw [← Nat.cast_smul_eq_nsmul F, ← Nat.card_eq_fintype_card]
          rfl
    have hh := congrArg (fun x : V => (H.index : F)⁻¹ • x) hsum
    rw [smul_add, smul_smul, inv_mul_cancel₀ hi, one_smul, ← map_smul] at hh
    exact eq_sub_iff_add_eq.mpr hh.symm
  refine ⟨v, ?_, hprincipal⟩
  intro h hm
  have he := (hH h hm).symm.trans (hprincipal h)
  exact (sub_eq_zero.mp he.symm).symm


/-- When the stabilizer has zero fixed space, every coprime relative cocycle vanishes. -/
theorem relative_cocycle_zero_of_fixed_eq_zero {G F V : Type*}
    [Group G] [Finite G] [Field F] [AddCommGroup V] [Module F V]
    (H : Subgroup G) (ρ : G →* V ≃ₗ[F] V) (hi : (H.index : F) ≠ 0)
    (hfix : ∀ v : V, (∀ h ∈ H, ρ h v = v) → v = 0)
    (c : G → V) (hc : ∀ x y, c (x * y) = c x + ρ x (c y)) (hH : ∀ h ∈ H, c h = 0) :
    c = 0 := by
  obtain ⟨v, hv, he⟩ := relative_cocycle_principal H ρ hi c hc hH
  funext g
  simp [he, hfix v hv]

/-- With trivial bottom action and zero ambient fixed space, principal
parameters are in bijection with relative cocycles. -/
private noncomputable def relative_cocycle_equiv_of_trivial_bottom {G F V : Type*}
    [Group G] [Finite G] [Field F] [AddCommGroup V] [Module F V]
    (H : Subgroup G) (ρ : G →* V ≃ₗ[F] V) (hi : (H.index : F) ≠ 0)
    (hH : ∀ h ∈ H, ∀ v : V, ρ h v = v)
    (hfix : ∀ v : V, (∀ g, ρ g v = v) → v = 0) :
    V ≃ {c : G → V // (∀ x y, c (x * y) = c x + ρ x (c y)) ∧ ∀ h ∈ H, c h = 0} := by
  let f (v : V) :
      {c : G → V // (∀ x y, c (x * y) = c x + ρ x (c y)) ∧ ∀ h ∈ H, c h = 0} :=
    ⟨fun g => v - ρ g v, by
      constructor
      · intro x y
        change v - ρ (x * y) v = (v - ρ x v) + ρ x (v - ρ y v)
        rw [map_mul, LinearEquiv.mul_apply, map_sub]
        abel
      · intro h hh
        change v - ρ h v = 0
        rw [hH h hh, sub_self]⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro v w he
    have hc (g : G) : v - ρ g v = w - ρ g w :=
      congrArg (fun c => c.val g) he
    have hz : v - w = 0 := hfix _ (fun g => by
      have h := hc g
      rw [map_sub]
      have hz := congrArg (fun z : V => z + ρ g v - w) h
      calc
        _ = (w - ρ g w) + ρ g v - w := by abel
        _ = (v - ρ g v) + ρ g v - w := hz.symm
        _ = _ := by abel)
    exact sub_eq_zero.mp hz
  · intro c
    obtain ⟨v, _, he⟩ := relative_cocycle_principal H ρ hi c.val c.property.1 c.property.2
    exact ⟨v, Subtype.ext (funext fun g => (he g).symm)⟩


/-- The multiplicative form of a linear action, for use in a semidirect product. -/
private def linearActionMulAut {G F V : Type*} [Group G] [Field F] [AddCommGroup V] [Module F V]
    (ρ : G →* V ≃ₗ[F] V) : G →* MulAut (Multiplicative V) where
  toFun g :=
    { toEquiv := (ρ g).toEquiv
      map_mul' := fun x y => (ρ g).map_add x y }
  map_one' := by
    ext x
    change ρ 1 (Multiplicative.toAdd x) = Multiplicative.toAdd x
    simp [id]
  map_mul' g h := by
    ext x
    change ρ (g * h) (Multiplicative.toAdd x) = ρ g (ρ h (Multiplicative.toAdd x))
    rw [map_mul, LinearEquiv.mul_apply]

private abbrev RelativeCocycles {G F V : Type*}
    [Group G] [Field F] [AddCommGroup V] [Module F V]
    (H : Subgroup G) (ρ : G →* V ≃ₗ[F] V) :=
  {c : G → V // (∀ x y, c (x * y) = c x + ρ x (c y)) ∧ ∀ h ∈ H, c h = 0}

private abbrev SplitComplements {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (H : Subgroup G) (ρ : G →* V ≃ₗ[F] V) :=
  {K : Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G) //
    Function.Bijective (SemidirectProduct.rightHom ∘ K.subtype) ∧
      ∀ h ∈ H, SemidirectProduct.inr h ∈ K}

private def cocycleSection {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] {H : Subgroup G} {ρ : G →* V ≃ₗ[F] V}
    (c : RelativeCocycles H ρ) : G →* Multiplicative V ⋊[linearActionMulAut ρ] G where
  toFun g := ⟨Multiplicative.ofAdd (c.val g), g⟩
  map_one' := by
    apply SemidirectProduct.ext
    · exact c.property.2 1 H.one_mem
    · rfl
  map_mul' g h := by
    apply SemidirectProduct.ext
    · exact c.property.1 g h
    · rfl

private noncomputable def complementSection {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] {H : Subgroup G} {ρ : G →* V ≃ₗ[F] V}
    (K : SplitComplements H ρ) : G →* Multiplicative V ⋊[linearActionMulAut ρ] G :=
  K.val.subtype.comp (MulEquiv.ofBijective
    (SemidirectProduct.rightHom.comp K.val.subtype) K.property.1).symm.toMonoidHom

private theorem complementSection_right {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] {H : Subgroup G} {ρ : G →* V ≃ₗ[F] V}
    (K : SplitComplements H ρ) (g : G) : (complementSection K g).right = g :=
  (MulEquiv.ofBijective (SemidirectProduct.rightHom.comp K.val.subtype)
    K.property.1).apply_symm_apply g

private theorem complementSection_mem {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] {H : Subgroup G} {ρ : G →* V ≃ₗ[F] V}
    (K : SplitComplements H ρ) (g : G) : complementSection K g ∈ K.val :=
  ((MulEquiv.ofBijective (SemidirectProduct.rightHom.comp K.val.subtype)
    K.property.1).symm g).property

private theorem complementSection_unique {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] {H : Subgroup G} {ρ : G →* V ≃ₗ[F] V}
    (K : SplitComplements H ρ) {x : Multiplicative V ⋊[linearActionMulAut ρ] G}
    (hx : x ∈ K.val) : complementSection K x.right = x := by
  have he : (⟨complementSection K x.right, complementSection_mem K x.right⟩ : K.val) = ⟨x, hx⟩ :=
    K.property.1.injective (complementSection_right K x.right)
  exact congrArg Subtype.val he

private def cocycleComplement {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] {H : Subgroup G} {ρ : G →* V ≃ₗ[F] V}
    (c : RelativeCocycles H ρ) : SplitComplements H ρ :=
    ⟨(cocycleSection c).range, by
      constructor
      · constructor
        · intro x y h
          apply Subtype.ext
          obtain ⟨u, hu⟩ := x.property
          obtain ⟨v, hv⟩ := y.property
          have hr : x.val.right = y.val.right := h
          have huv : u = v := (congrArg SemidirectProduct.right hu).trans
            (hr.trans (congrArg SemidirectProduct.right hv).symm)
          exact hu.symm.trans (huv ▸ hv)
        · intro g
          exact ⟨⟨cocycleSection c g, ⟨g, rfl⟩⟩, rfl⟩
      · intro h hh
        refine ⟨h, SemidirectProduct.ext ?_ rfl⟩
        exact c.property.2 h hh⟩

/-- Complements to the module in a split extension that contain the canonical
bottom subgroup are exactly the graphs of the relative cocycles. -/
private noncomputable def splitComplementsEquivCocycles {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (H : Subgroup G) (ρ : G →* V ≃ₗ[F] V) :
    SplitComplements H ρ ≃ RelativeCocycles H ρ where
  toFun K :=
    ⟨fun g => Multiplicative.toAdd (complementSection K g).left, by
      constructor
      · intro x y
        have he := congrArg SemidirectProduct.left ((complementSection K).map_mul x y)
        rw [SemidirectProduct.mul_left, complementSection_right K x] at he
        exact he
      · intro h hh
        have he := complementSection_unique K (K.property.2 h hh)
        exact congrArg (fun x => Multiplicative.toAdd x.left) he⟩
  invFun := cocycleComplement
  left_inv K := by
    apply Subtype.ext
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      have he : (⟨(complementSection K g).left, g⟩ :
          Multiplicative V ⋊[linearActionMulAut ρ] G) = complementSection K g :=
        SemidirectProduct.ext rfl (complementSection_right K g).symm
      change (⟨(complementSection K g).left, g⟩ :
        Multiplicative V ⋊[linearActionMulAut ρ] G) ∈ K.val
      rw [he]
      exact complementSection_mem K g
    · intro hx
      refine ⟨x.right, SemidirectProduct.ext ?_ rfl⟩
      change (complementSection K x.right).left = x.left
      exact congrArg SemidirectProduct.left (complementSection_unique K hx)
  right_inv c := by
    apply Subtype.ext
    funext g
    have he := complementSection_unique (cocycleComplement c)
      (x := cocycleSection c g) ⟨g, rfl⟩
    exact congrArg (fun x => Multiplicative.toAdd x.left) he


/-- In a surjective fiber above a prime-order kernel, either the subgroup is
the whole preimage or the projection restricts to a bijection. -/
theorem top_or_bijective_of_prime_kernel {E G : Type*} [Group E] [Group G]
    (f : E →* G) {p : ℕ} (hp : p.Prime) (hker : Nat.card f.ker = p)
    (K : Subgroup E) (hs : Function.Surjective (f.comp K.subtype)) :
    K = ⊤ ∨ Function.Bijective (f.comp K.subtype) := by
  by_cases hk : f.ker ≤ K
  · apply Or.inl
    apply top_unique
    intro x _
    obtain ⟨y, hy⟩ := hs (f x)
    have hxy : x * (y : E)⁻¹ ∈ f.ker := by
      change f (x * (y : E)⁻¹) = 1
      change f (y : E) = f x at hy
      rw [map_mul, map_inv, hy, mul_inv_cancel]
    simpa using K.mul_mem (hk hxy) y.property
  · apply Or.inr
    refine ⟨?_, hs⟩
    let : Finite f.ker := Nat.finite_of_card_ne_zero (hker.symm ▸ hp.ne_zero)
    have hd := Subgroup.card_dvd_of_le (show K ⊓ f.ker ≤ f.ker from inf_le_right)
    rw [hker] at hd
    have hdis : Disjoint K f.ker := by
      obtain h1 | h2 := (Nat.dvd_prime hp).mp hd
      · exact disjoint_iff.mpr (Subgroup.card_eq_one.mp h1)
      · have he : K ⊓ f.ker = f.ker :=
          Subgroup.eq_of_le_of_card_ge inf_le_right (hker.trans h2.symm).le
        exact False.elim (hk (he.symm.le.trans inf_le_left))
    intro x y he
    apply Subtype.ext
    have hxy : (x : E) * (y : E)⁻¹ ∈ f.ker := by
      change f ((x : E) * (y : E)⁻¹) = 1
      change f (x : E) = f (y : E) at he
      rw [map_mul, map_inv, he, mul_inv_cancel]
    have hone := Subgroup.disjoint_def.mp hdis (K.mul_mem x.property (K.inv_mem y.property)) hxy
    exact mul_inv_eq_one.mp hone

private abbrev FullProjection {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (H : Subgroup G) (ρ : G →* V ≃ₗ[F] V) :=
  {K : Subgroup (Multiplicative V ⋊[linearActionMulAut ρ] G) //
    Function.Surjective (SemidirectProduct.rightHom ∘ K.subtype) ∧
      ∀ h ∈ H, SemidirectProduct.inr h ∈ K}

/-- Over the full split quotient of a prime-order module there is one top
subgroup in addition to the complements. -/
private noncomputable def splitFullProjectionEquiv {G F V : Type*} [Group G] [Field F]
    [AddCommGroup V] [Module F V] (H : Subgroup G) (ρ : G →* V ≃ₗ[F] V)
    {p : ℕ} (hp : p.Prime) (hV : Nat.card V = p) :
    Option (SplitComplements H ρ) ≃ FullProjection H ρ := by
  classical
  let E := Multiplicative V ⋊[linearActionMulAut ρ] G
  let q : E →* G := SemidirectProduct.rightHom
  let n : Multiplicative V →* E := SemidirectProduct.inl
  have hn : n.range = q.ker := SemidirectProduct.range_inl_eq_ker_rightHom
  have hker : Nat.card q.ker = p := by
    rw [← hn]
    exact (Nat.card_congr (Equiv.ofBijective n.rangeRestrict
      ⟨fun _ _ h => SemidirectProduct.inl_injective (congrArg Subtype.val h),
        n.rangeRestrict_surjective⟩)).symm.trans hV
  let top : FullProjection H ρ :=
    ⟨⊤, ⟨fun g => ⟨⟨SemidirectProduct.inr g, Subgroup.mem_top _⟩, rfl⟩,
      fun _ _ => Subgroup.mem_top _⟩⟩
  let f : Option (SplitComplements H ρ) → FullProjection H ρ
    | none => top
    | some K => ⟨K.val, K.property.1.surjective, K.property.2⟩
  have hnot (K : SplitComplements H ρ) : K.val ≠ ⊤ := by
    intro he
    have hall : q.ker ≤ (⊥ : Subgroup E) := by
      intro x hx
      have hxK : x ∈ K.val := he.symm ▸ Subgroup.mem_top x
      have h := K.property.1.injective (a₁ := ⟨x, hxK⟩) (a₂ := ⟨1, K.val.one_mem⟩)
        (by change q x = q 1; simpa using hx)
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val h)
    have h := congrArg (fun S : Subgroup E => Nat.card S) (bot_unique hall)
    rw [hker, Subgroup.card_bot] at h
    exact hp.ne_one h
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro (_ | K) (_ | L) he
    · rfl
    · exact (hnot L (congrArg (fun J : FullProjection H ρ => J.val) he).symm).elim
    · exact (hnot K (congrArg (fun J : FullProjection H ρ => J.val) he)).elim
    · exact congrArg some (Subtype.ext (congrArg (fun J : FullProjection H ρ => J.val) he))
  · intro K
    rcases top_or_bijective_of_prime_kernel q hp hker K.val K.property.1 with h | h
    · exact ⟨none, Subtype.ext h.symm⟩
    · exact ⟨some ⟨K.val, h, K.property.2⟩, rfl⟩


private theorem scalar_apply_eq_mul {F : Type*} [Field F] (e : F ≃ₗ[F] F) (x : F) :
    e x = x * e 1 := by
  calc
    e x = e (x • (1 : F)) := by simp
    _ = x * e 1 := e.map_smul x 1

private theorem scalar_fixed_eq_zero {F : Type*} [Field F] {e : F ≃ₗ[F] F}
    (hne : e ≠ 1) {v : F} (hv : e v = v) : v = 0 := by
  by_contra hv0
  have h1 : e 1 = 1 := mul_left_cancel₀ hv0
    ((scalar_apply_eq_mul e v).symm.trans (hv.trans (mul_one v).symm))
  apply hne
  ext x
  change e x = x
  rw [scalar_apply_eq_mul, h1, mul_one]

open Classical in
/-- At coprime relative index, the full fiber of a prime scalar layer has
\(p+1\) subgroups for an active quotient and trivial bottom action, and two otherwise. -/
theorem scalar_full_projection_card {G F : Type*} [Group G] [Finite G] [Field F] [Finite F]
    (H : Subgroup G) (ρ : G →* F ≃ₗ[F] F) {p : ℕ} (hp : p.Prime)
    (hF : Nat.card F = p) (hi : (H.index : F) ≠ 0) :
    Nat.card (FullProjection H ρ) =
      if (∀ h ∈ H, ρ h = 1) ∧ (∃ g, ρ g ≠ 1) then p + 1 else 2 := by
  classical
  let : Fintype (RelativeCocycles H ρ) := Fintype.ofFinite _
  have hopt : Nat.card (Option (SplitComplements H ρ)) = Nat.card (RelativeCocycles H ρ) + 1 := by
    have he := Nat.card_congr (Equiv.optionCongr (splitComplementsEquivCocycles H ρ))
    rw [he]
    simp [Nat.card_eq_fintype_card]
  rw [← Nat.card_congr (splitFullProjectionEquiv H ρ hp hF), hopt]
  by_cases h : (∀ h ∈ H, ρ h = 1) ∧ (∃ g, ρ g ≠ 1)
  · rw [if_pos h]
    obtain ⟨hb, g, hg⟩ := h
    have e := relative_cocycle_equiv_of_trivial_bottom H ρ hi
      (fun x hx v => by rw [hb x hx]; rfl)
      (fun v hv => scalar_fixed_eq_zero hg (hv g))
    rw [← Nat.card_congr e, hF]
  · rw [if_neg h]
    have hz (c : RelativeCocycles H ρ) : c.val = 0 := by
      by_cases hg : ∃ g, ρ g ≠ 1
      · have hb : ¬ ∀ x ∈ H, ρ x = 1 := fun hb => h ⟨hb, hg⟩
        push Not at hb
        obtain ⟨x, hx, hx'⟩ := hb
        exact relative_cocycle_zero_of_fixed_eq_zero H ρ hi
          (fun v hv => scalar_fixed_eq_zero hx' (hv x hx)) c.val c.property.1 c.property.2
      · have htriv (g : G) : ρ g = 1 := by
          by_contra hg'
          exact hg ⟨g, hg'⟩
        obtain ⟨v, _, he⟩ := relative_cocycle_principal H ρ hi c.val c.property.1 c.property.2
        funext g
        simp [he, htriv, id]
    let e : RelativeCocycles H ρ ≃ Unit := Equiv.ofBijective (fun _ => ()) ⟨
      fun x y _ => Subtype.ext ((hz x).trans (hz y).symm),
      fun _ => ⟨⟨0, by simp⟩, rfl⟩⟩
    rw [Nat.card_congr e, Nat.card_unique]


/-- A nontrivial prime-order character trivial on the bottom detects exactly
the overgroups whose relative index contains that prime, if its square is absent. -/
theorem character_detects_relIndex {G C : Type*} [Group G] [Group C] [Finite C]
    {p : ℕ} (hp : p.Prime) (hC : Nat.card C = p)
    (χ : G →* C) (hχ : Function.Surjective χ)
    (H J : Subgroup G) (hHJ : H ≤ J) (hH : H ≤ χ.ker)
    (hs : ¬ p ^ 2 ∣ H.index) :
    (∃ j ∈ J, χ j ≠ 1) ↔ p ∣ H.relIndex J := by
  classical
  have hker : χ.ker.index = p := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hχ, Subgroup.card_top, hC]
  constructor
  · rintro ⟨j, hj, hj'⟩
    let ψ := χ.comp J.subtype
    have hr : Nat.card ψ.range = p := by
      have hd := Subgroup.card_dvd_of_le (show ψ.range ≤ ⊤ from le_top)
      rw [Subgroup.card_top, hC] at hd
      obtain h1 | h2 := (Nat.dvd_prime hp).mp hd
      · have hb := Subgroup.card_eq_one.mp h1
        have hx : χ j ∈ ψ.range := ⟨⟨j, hj⟩, rfl⟩
        rw [hb] at hx
        exact (hj' (Subgroup.mem_bot.mp hx)).elim
      · exact h2
    have hk : H.subgroupOf J ≤ ψ.ker := fun _ h => hH h
    have hd := Subgroup.index_dvd_of_le hk
    rwa [Subgroup.index_ker, hr] at hd
  · intro hd
    by_contra! h
    have hjk : J ≤ χ.ker := fun j hj => h j hj
    have he := Subgroup.relIndex_mul_relIndex H J χ.ker hHJ hjk
    have hdiv : H.relIndex J ∣ H.relIndex χ.ker := dvd_of_mul_right_eq _ he
    have hmul := Subgroup.relIndex_mul_index hH
    rw [hker] at hmul
    exact hs (by
      rw [← hmul, pow_two]
      exact Nat.mul_dvd_mul_right (hd.trans hdiv) p)


/-- A prime dividing a cyclic image order gives a surjective quotient
character that kills the kernel of the original character. -/
theorem prime_character_of_cyclic_image {G C : Type*} [Group G] [Group C] [Finite C]
    (hcyc : IsCyclic C) (χ : G →* C) (hχ : Function.Surjective χ)
    {s : ℕ} (hs : s ∣ Nat.card C) :
    ∃ ψ : G →* Multiplicative (ZMod s), Function.Surjective ψ ∧ χ.ker ≤ ψ.ker := by
  let e := (zmodCyclicMulEquiv hcyc).symm
  let r : Multiplicative (ZMod (Nat.card C)) →* Multiplicative (ZMod s) :=
    (ZMod.castHom hs (ZMod s)).toAddMonoidHom.toMultiplicative
  have hr : Function.Surjective r := ZMod.castHom_surjective hs
  let ψ : G →* Multiplicative (ZMod s) := r.comp (e.toMonoidHom.comp χ)
  have hψ : Function.Surjective ψ := hr.comp (e.surjective.comp hχ)
  refine ⟨ψ, hψ, ?_⟩
  intro g hg
  change r (e (χ g)) = 1
  change χ g = 1 at hg
  rw [hg, map_one, map_one]

/-- For a cyclic image trivial on the bottom, activity over a squarefree
relative interval is exactly detection of a prime dividing the image order. -/
theorem cyclic_image_detects_relIndex {G C : Type*} [Group G] [Group C] [Finite C]
    (hcyc : IsCyclic C) (χ : G →* C) (hχ : Function.Surjective χ)
    (H J : Subgroup G) (hHJ : H ≤ J) (hH : H ≤ χ.ker)
    (hs : Squarefree H.index) :
    (∃ j ∈ J, χ j ≠ 1) ↔
      ∃ s : ℕ, s.Prime ∧ s ∣ Nat.card C ∧ s ∣ H.relIndex J := by
  constructor
  · rintro ⟨j, hj, hj'⟩
    let ψ := χ.comp J.subtype
    have hr : Nat.card ψ.range ≠ 1 := by
      intro h1
      have hb := Subgroup.card_eq_one.mp h1
      have hx : χ j ∈ ψ.range := ⟨⟨j, hj⟩, rfl⟩
      rw [hb] at hx
      exact hj' (Subgroup.mem_bot.mp hx)
    obtain ⟨s, hp, hd⟩ := Nat.exists_prime_and_dvd hr
    have hC := Subgroup.card_dvd_of_le (show ψ.range ≤ ⊤ from le_top)
    rw [Subgroup.card_top] at hC
    have hHK : H.subgroupOf J ≤ ψ.ker := fun _ h => hH h
    have hidx := Subgroup.index_dvd_of_le hHK
    rw [Subgroup.index_ker] at hidx
    exact ⟨s, hp, hd.trans hC, hd.trans hidx⟩
  · rintro ⟨s, hp, hC, hJ⟩
    let : Fact s.Prime := ⟨hp⟩
    obtain ⟨ψ, hψ, hψker⟩ := prime_character_of_cyclic_image hcyc χ hχ hC
    have hb : H ≤ ψ.ker := hH.trans hψker
    have hcard : Nat.card (Multiplicative (ZMod s)) = s := by
      change Nat.card (ZMod s) = s
      rw [Nat.card_eq_fintype_card, ZMod.card]
    have hsq : ¬ s ^ 2 ∣ H.index := by
      intro he
      exact hp.ne_one (Nat.isUnit_iff.mp (hs s (by simpa [pow_two] using he)))
    obtain ⟨j, hj, hj'⟩ :=
      (character_detects_relIndex hp hcard ψ hψ H J hHJ hb hsq).mpr hJ
    exact ⟨j, hj, fun he => hj' (hψker (show j ∈ χ.ker from he))⟩


private noncomputable def scalarUnit (F : Type*) [Field F] : (F ≃ₗ[F] F) →* Fˣ where
  toFun e := Units.mk0 (e 1) fun h => one_ne_zero (e.injective (h.trans e.map_zero.symm))
  map_one' := by
    apply Units.ext
    rfl
  map_mul' e f := by
    apply Units.ext
    change e (f 1) = e 1 * f 1
    rw [scalar_apply_eq_mul e (f 1), mul_comm]

private theorem scalarUnit_injective (F : Type*) [Field F] : Function.Injective (scalarUnit F) := by
  intro e f he
  have h : e 1 = f 1 := congrArg (fun u : Fˣ => (u : F)) he
  ext x
  simp only [scalar_apply_eq_mul e x, scalar_apply_eq_mul f x, h]

/-- A scalar action trivial on the bottom detects an overgroup through
the shared prime divisors of its image order and the relative index. -/
theorem scalar_image_detects_relIndex {G F : Type*} [Group G] [Finite G] [Field F] [Finite F]
    (H J : Subgroup G) (hHJ : H ≤ J) (ρ : G →* F ≃ₗ[F] F)
    (hH : ∀ h ∈ H, ρ h = 1) (hs : Squarefree H.index) :
    (∃ g ∈ J, ρ g ≠ 1) ↔
      ∃ s : ℕ, s.Prime ∧ s ∣ Nat.card ρ.range ∧ s ∣ H.relIndex J := by
  let : Finite ρ.range := Finite.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  have hcyc : IsCyclic ρ.range :=
    isCyclic_of_injective ((scalarUnit F).comp ρ.range.subtype)
      ((scalarUnit_injective F).comp Subtype.coe_injective)
  have hker : H ≤ ρ.rangeRestrict.ker := by
    intro x hx
    apply Subtype.ext
    exact hH x hx
  have he := cyclic_image_detects_relIndex hcyc ρ.rangeRestrict ρ.rangeRestrict_surjective
    H J hHJ hker hs
  have hcond : (∃ g ∈ J, ρ g ≠ 1) ↔ (∃ g ∈ J, ρ.rangeRestrict g ≠ 1) := by
    constructor
    · rintro ⟨g, hg, hneq⟩
      exact ⟨g, hg, fun h => hneq (congrArg Subtype.val h)⟩
    · rintro ⟨g, hg, hneq⟩
      exact ⟨g, hg, fun h => hneq (Subtype.ext h)⟩
  exact hcond.trans he

/-- The prime marks of a scalar action are realized by quotient characters
that are trivial on the bottom. -/
theorem prime_character_of_scalar_image {G F : Type*} [Group G] [Finite G]
    [Field F] [Finite F] (H : Subgroup G) (ρ : G →* F ≃ₗ[F] F)
    (hH : ∀ h ∈ H, ρ h = 1) {s : ℕ} (hs : s ∣ Nat.card ρ.range) :
    ∃ ψ : G →* Multiplicative (ZMod s), Function.Surjective ψ ∧ ∀ h ∈ H, ψ h = 1 := by
  let : Finite ρ.range := Finite.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  have hcyc : IsCyclic ρ.range :=
    isCyclic_of_injective ((scalarUnit F).comp ρ.range.subtype)
      ((scalarUnit_injective F).comp Subtype.coe_injective)
  obtain ⟨ψ, hψ, hker⟩ := prime_character_of_cyclic_image hcyc ρ.rangeRestrict
    ρ.rangeRestrict_surjective hs
  exact ⟨ψ, hψ, fun h hh => hker (show h ∈ ρ.rangeRestrict.ker from Subtype.ext (hH h hh))⟩

/-- Prime characters with distinct prime orders combine into a surjection
onto their product. -/
theorem prime_character_product_surjective {G : Type*} [Group G] [Finite G]
    (S : Finset ℕ) (hS : ∀ s ∈ S, s.Prime)
    (ψ : ∀ s : S, G →* Multiplicative (ZMod s.val))
    (hψ : ∀ s, Function.Surjective (ψ s)) :
    Function.Surjective (MonoidHom.pi ψ) := by
  classical
  let T (s : S) := Multiplicative (ZMod s.val)
  let : ∀ s : S, NeZero s.val := fun s => ⟨(hS _ s.property).ne_zero⟩
  let : ∀ s : S, Finite (Multiplicative (ZMod s.val)) := fun s =>
    inferInstanceAs (Finite (ZMod s.val))
  let f : G →* ∀ s, T s := MonoidHom.pi ψ
  let : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have hc : Pairwise (fun i j : S => i.val.Coprime j.val) :=
    fun i j he => (Nat.coprime_primes (hS _ i.property) (hS _ j.property)).mpr
      (fun hv => he (Subtype.ext hv))
  have hd (s : S) : s.val ∣ Nat.card f.range := by
    let proj : f.range →* T s := (Pi.evalMonoidHom T s).comp f.range.subtype
    have hs : Function.Surjective proj := by
      intro x
      obtain ⟨g, hg⟩ := hψ s x
      exact ⟨f.rangeRestrict g, hg⟩
    have he := Subgroup.card_dvd_of_surjective proj hs
    change Nat.card (ZMod s.val) ∣ Nat.card f.range at he
    rwa [Nat.card_eq_fintype_card, ZMod.card] at he
  have hcard : Nat.card (∀ s, T s) = ∏ s : S, s.val := by
    rw [Nat.card_pi]
    apply Finset.prod_congr rfl
    intro s _
    change Nat.card (ZMod s.val) = s.val
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have hdiv : (∏ s : S, s.val) ∣ Nat.card f.range :=
    Fintype.prod_dvd_of_isRelPrime (fun i j he => Nat.coprime_iff_isRelPrime.mp (hc he)) hd
  have hle : Nat.card (∀ s, T s) ≤ Nat.card f.range := by
    rw [hcard]
    exact Nat.le_of_dvd Nat.card_pos hdiv
  let : Finite (∀ s, T s) := inferInstanceAs (Finite (∀ s : S, Multiplicative (ZMod s.val)))
  exact MonoidHom.range_eq_top.mp (Subgroup.eq_top_of_le_card _ hle)

/-- Reconstruct a surjective action on a squarefree cyclic group from its
prime characters. The action vanishes exactly when all components vanish. -/
theorem combine_prime_characters {G C : Type*} [Group G] [Group C] [Finite G]
    (hC : IsCyclic C) (hs : Squarefree (Nat.card C))
    (ψ : ∀ s : (Nat.card C).primeFactors, G →* Multiplicative (ZMod s.val))
    (hψ : ∀ s, Function.Surjective (ψ s)) :
    ∃ χ : G →* C, Function.Surjective χ ∧
      ∀ g, χ g = 1 ↔ ∀ s, ψ s g = 1 := by
  classical
  let d := Nat.card C
  let S := d.primeFactors
  let a (s : S) := s.val
  have hprod : (∏ s : S, a s) = d := by
    change (∏ s : S, s.val) = d
    exact (Finset.prod_finset_coe (fun s : ℕ => s) S).trans
      (Nat.prod_primeFactors_of_squarefree hs)
  have hc : Pairwise (fun i j : S => (a i).Coprime (a j)) :=
    fun i j he => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors i.property)
      (Nat.prime_of_mem_primeFactors j.property)).mpr (fun hv => he (Subtype.ext hv))
  let er : ZMod d ≃+* (∀ s : S, ZMod (a s)) :=
    (ZMod.ringEquivCongr hprod.symm).trans (ZMod.prodEquivPi a hc)
  let e : Multiplicative (ZMod d) ≃* (∀ s : S, Multiplicative (ZMod (a s))) :=
    { toEquiv := er.toEquiv
      map_mul' := fun x y => er.map_add x y }
  let E := (zmodCyclicMulEquiv hC).symm.trans e
  let χ := E.symm.toMonoidHom.comp (MonoidHom.pi ψ)
  have hc' : Function.Surjective χ :=
    E.symm.surjective.comp (prime_character_product_surjective S
      (fun _ hs => Nat.prime_of_mem_primeFactors hs) ψ hψ)
  refine ⟨χ, hc', fun g => ?_⟩
  constructor
  · intro hg s
    have he := congrArg E hg
    have hpi : (MonoidHom.pi ψ) g = 1 := by simpa [χ] using he
    exact congrFun hpi s
  · intro hg
    have hpi : (MonoidHom.pi ψ) g = 1 := funext hg
    change E.symm ((MonoidHom.pi ψ) g) = 1
    rw [hpi, map_one]


private theorem reconstructScalarAction {G Q : Type} [Group G] [Finite G] [Group Q] [Finite Q]
    {p : ℕ} [Fact p.Prime] (H : Subgroup G)
    (ρ : G →* ZMod p ≃ₗ[ZMod p] ZMod p)
    (hH : ∀ h ∈ H, ρ h = 1) (hs : Squarefree H.index)
    (ψ : ∀ s : (Nat.card ρ.range).primeFactors, Q →* Multiplicative (ZMod s.val))
    (hψ : ∀ s, Function.Surjective (ψ s)) :
    ∃ τ : Q →* ZMod p ≃ₗ[ZMod p] ZMod p, τ.range = ρ.range := by
  let : Finite ρ.range := Finite.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  have hcyc : IsCyclic ρ.range :=
    isCyclic_of_injective ((scalarUnit (ZMod p)).comp ρ.range.subtype)
      ((scalarUnit_injective (ZMod p)).comp Subtype.coe_injective)
  have hk : H ≤ ρ.rangeRestrict.ker := by
    intro x hx
    apply Subtype.ext
    exact hH x hx
  have hd : Nat.card ρ.range ∣ H.index := by
    have h := Subgroup.index_dvd_of_le hk
    rwa [Subgroup.index_ker, MonoidHom.range_eq_top.mpr ρ.rangeRestrict_surjective,
      Subgroup.card_top] at h
  obtain ⟨χ, hχ, _⟩ := combine_prime_characters hcyc (Squarefree.squarefree_of_dvd hd hs) ψ hψ
  let τ : Q →* ZMod p ≃ₗ[ZMod p] ZMod p := ρ.range.subtype.comp χ
  have hτ : τ.range = ρ.range := by
    apply le_antisymm
    · rintro x ⟨q, rfl⟩
      exact (χ q).property
    · intro x hx
      obtain ⟨q, hq⟩ := hχ ⟨x, hx⟩
      exact ⟨q, congrArg Subtype.val hq⟩
  exact ⟨τ, hτ⟩

private def linearizeZModAutomorphism (p : ℕ) (e : MulAut (Multiplicative (ZMod p))) :
    ZMod p ≃ₗ[ZMod p] ZMod p := by
  let a : ZMod p ≃+ ZMod p :=
    { toEquiv := e.toEquiv
      map_add' := fun x y => e.map_mul x y }
  exact { a with map_smul' := ZMod.map_smul a.toAddMonoidHom }

/-- Conjugation on an additive prime cyclic kernel is a scalar action. -/
private def linearizeZModAction {G : Type*} [Group G] (p : ℕ)
    (φ : G →* MulAut (Multiplicative (ZMod p))) : G →* ZMod p ≃ₗ[ZMod p] ZMod p where
  toFun g := linearizeZModAutomorphism p (φ g)
  map_one' := by
    ext x
    change (φ 1) (Multiplicative.ofAdd x) = Multiplicative.ofAdd x
    rw [map_one]
    rfl
  map_mul' g h := by
    ext x
    change (φ (g * h)) (Multiplicative.ofAdd x) = (φ g) ((φ h) (Multiplicative.ofAdd x))
    rw [map_mul, MulAut.mul_apply]

private theorem linearActionMulAut_linearizeZModAction {G : Type*} [Group G] (p : ℕ) [Fact p.Prime]
    (φ : G →* MulAut (Multiplicative (ZMod p))) :
    linearActionMulAut (linearizeZModAction p φ) = φ := by
  ext g v
  rfl

private abbrev ExtensionOvergroups {N E G : Type*} [Group N] [Group E] [Group G]
    (S : GroupExtension N E G) (s : S.Splitting) (H : Subgroup G) :=
  {K : Subgroup E // Function.Surjective (S.rightHom.comp K.subtype) ∧ ∀ h ∈ H, s h ∈ K}

/-- A homomorphic section identifies the full projection subgroups in an
arbitrary extension with those in its associated linear semidirect product. -/
private noncomputable def extensionOvergroupsEquivSplit {E G : Type*} [Group E] [Group G]
    {p : ℕ} [Fact p.Prime] (S : GroupExtension (Multiplicative (ZMod p)) E G)
    (s : S.Splitting) (H : Subgroup G) :
    ExtensionOvergroups S s H ≃ FullProjection H (linearizeZModAction p s.conjAct) := by
  classical
  let ρ := linearizeZModAction p s.conjAct
  let D := Multiplicative (ZMod p) ⋊[linearActionMulAut ρ] G
  have hex : ∃ e : (SemidirectProduct.toGroupExtension (linearActionMulAut ρ)).Equiv S,
      ∀ g, e (SemidirectProduct.inr g) = s g := by
    change ∃ e : (SemidirectProduct.toGroupExtension
      (linearActionMulAut (linearizeZModAction p s.conjAct))).Equiv S,
      ∀ g, e (SemidirectProduct.inr g) = s g
    rw [linearActionMulAut_linearizeZModAction]
    refine ⟨s.semidirectProductToGroupExtensionEquiv, fun g => ?_⟩
    change S.inl 1 * s g = s g
    rw [map_one, one_mul]
  let e := Classical.choose hex
  have he := Classical.choose_spec hex
  have hright (x : D) : S.rightHom (e x) = x.right := e.rightHom_map x
  have he_symm (x : E) : e (e.symm x) = x := e.toMulEquiv.apply_symm_apply x
  let f (K : ExtensionOvergroups S s H) : FullProjection H ρ :=
    ⟨K.val.comap e.toMulEquiv.toMonoidHom, by
      constructor
      · intro g
        obtain ⟨x, hx⟩ := K.property.1 g
        exact ⟨⟨e.symm x.val, by
          change e (e.symm x.val) ∈ K.val
          rw [he_symm]
          exact x.property⟩, by
          change (e.symm x.val).right = g
          rw [← hright, he_symm]
          exact hx⟩
      · intro h hh
        change e (SemidirectProduct.inr h) ∈ K.val
        exact (he h).symm ▸ K.property.2 h hh⟩
  let g (K : FullProjection H ρ) : ExtensionOvergroups S s H :=
    ⟨K.val.map e.toMulEquiv.toMonoidHom, by
      constructor
      · intro x
        obtain ⟨y, hy⟩ := K.property.1 x
        exact ⟨⟨e y.val, ⟨y.val, y.property, rfl⟩⟩, by
          change S.rightHom (e y.val) = x
          rw [hright]
          exact hy⟩
      · intro h hh
        exact ⟨SemidirectProduct.inr h, K.property.2 h hh, he h⟩⟩
  exact ⟨f, g, fun _ => Subtype.ext (Subgroup.map_comap_eq_self
      (by rw [MonoidHom.range_eq_top.mpr e.surjective]; exact le_top)),
    fun _ => Subtype.ext (Subgroup.comap_map_eq_self_of_injective e.injective _)⟩


/-- The extension obtained by restricting the quotient to a subgroup. -/
private def restrictExtension {N E G : Type*} [Group N] [Group E] [Group G]
    (S : GroupExtension N E G) (J : Subgroup G) :
    GroupExtension N (J.comap S.rightHom) J where
  inl := S.inl.codRestrict _ (fun n => by
    change S.rightHom (S.inl n) ∈ J
    rw [S.rightHom_inl]
    exact J.one_mem)
  rightHom := (S.rightHom.comp (J.comap S.rightHom).subtype).codRestrict J
    (fun e => e.property)
  inl_injective := fun _ _ he => S.inl_injective (congrArg Subtype.val he)
  range_inl_eq_ker_rightHom := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      apply Subtype.ext
      exact S.rightHom_inl n
    · intro hx
      have hx' : x.val ∈ S.rightHom.ker := congrArg Subtype.val hx
      rw [← S.range_inl_eq_ker_rightHom] at hx'
      obtain ⟨n, hn⟩ := hx'
      exact ⟨n, Subtype.ext hn⟩
  rightHom_surjective := by
    intro x
    obtain ⟨y, hy⟩ := S.rightHom_surjective x.val
    exact ⟨⟨y, by change S.rightHom y ∈ J; rw [hy]; exact x.property⟩, Subtype.ext hy⟩

private abbrev ExtensionFiber {N E G : Type*} [Group N] [Group E] [Group G]
    (S : GroupExtension N E G) (B : Subgroup E) (J : Subgroup G) :=
  {K : Subgroup E // B ≤ K ∧ K.map S.rightHom = J}

private theorem extensionFiber_le_preimage {N E G : Type*} [Group N] [Group E] [Group G]
    {S : GroupExtension N E G} {B : Subgroup E} {J : Subgroup G}
    (K : ExtensionFiber S B J) : K.val ≤ J.comap S.rightHom :=
  Subgroup.map_le_iff_le_comap.mp K.property.2.le

private theorem extensionFiber_projection_surj {N E G : Type*} [Group N] [Group E] [Group G]
    {S : GroupExtension N E G} {B : Subgroup E} {J : Subgroup G}
    (K : ExtensionFiber S B J) :
    Function.Surjective ((restrictExtension S J).rightHom.comp
      (K.val.subgroupOf (J.comap S.rightHom)).subtype) := by
  intro j
  have hj : j.val ∈ K.val.map S.rightHom := (congrArg (fun L : Subgroup G => j.val ∈ L)
    K.property.2).mpr j.property
  obtain ⟨g, hg, he⟩ := hj
  exact ⟨⟨⟨g, extensionFiber_le_preimage K hg⟩, hg⟩, Subtype.ext he⟩

private theorem extensionFiber_projection_inj {N E G : Type*} [Group N] [Group E] [Group G]
    {S : GroupExtension N E G} {B : Subgroup E} {J : Subgroup G}
    (K : ExtensionFiber S B J) (hd : Disjoint K.val S.rightHom.ker) :
    Function.Injective ((restrictExtension S J).rightHom.comp
      (K.val.subgroupOf (J.comap S.rightHom)).subtype) := by
  intro x y he
  apply Subtype.ext
  apply Subtype.ext
  have hxy : S.rightHom x.val.val = S.rightHom y.val.val := congrArg Subtype.val he
  have hker : x.val.val * y.val.val⁻¹ ∈ S.rightHom.ker := by
    change S.rightHom (x.val.val * y.val.val⁻¹) = 1
    rw [map_mul, map_inv, hxy, mul_inv_cancel]
  exact mul_inv_eq_one.mp
    (Subgroup.disjoint_def.mp hd (K.val.mul_mem x.property (K.val.inv_mem y.property)) hker)

/-- A reference complement in a quotient fiber supplies a splitting of the
extension restricted to that quotient subgroup. -/
private noncomputable def extensionFiberSplitting {N E G : Type*} [Group N] [Group E] [Group G]
    {S : GroupExtension N E G} {B : Subgroup E} {J : Subgroup G}
    (K : ExtensionFiber S B J) (hd : Disjoint K.val S.rightHom.ker) :
    (restrictExtension S J).Splitting := by
  let L := K.val.subgroupOf (J.comap S.rightHom)
  let e : L ≃* J := MulEquiv.ofBijective ((restrictExtension S J).rightHom.comp L.subtype)
    ⟨extensionFiber_projection_inj K hd, extensionFiber_projection_surj K⟩
  exact ⟨L.subtype.comp e.symm.toMonoidHom, e.apply_symm_apply⟩

private theorem extensionFiberSplitting_mem {N E G : Type*} [Group N] [Group E] [Group G]
    {S : GroupExtension N E G} {B : Subgroup E} {J : Subgroup G}
    (K : ExtensionFiber S B J) (hd : Disjoint K.val S.rightHom.ker) (j : J) :
    ((extensionFiberSplitting K hd j : J.comap S.rightHom) : E) ∈ K.val :=
  ((MulEquiv.ofBijective
    ((restrictExtension S J).rightHom.comp (K.val.subgroupOf (J.comap S.rightHom)).subtype)
    ⟨extensionFiber_projection_inj K hd, extensionFiber_projection_surj K⟩).symm j).property

private theorem extensionFiberSplitting_unique {N E G : Type*} [Group N] [Group E] [Group G]
    {S : GroupExtension N E G} {B : Subgroup E} {J : Subgroup G}
    (K : ExtensionFiber S B J) (hd : Disjoint K.val S.rightHom.ker)
    {x : E} (hx : x ∈ K.val) {j : J} (hj : S.rightHom x = j.val) :
    ((extensionFiberSplitting K hd j : J.comap S.rightHom) : E) = x := by
  let y : K.val.subgroupOf (J.comap S.rightHom) := ⟨⟨x, extensionFiber_le_preimage K hx⟩, hx⟩
  let z : K.val.subgroupOf (J.comap S.rightHom) :=
    ⟨extensionFiberSplitting K hd j, extensionFiberSplitting_mem K hd j⟩
  have hz : ((restrictExtension S J).rightHom.comp
      (K.val.subgroupOf (J.comap S.rightHom)).subtype) z =
      ((restrictExtension S J).rightHom.comp
      (K.val.subgroupOf (J.comap S.rightHom)).subtype) y := by
    change (restrictExtension S J).rightHom (extensionFiberSplitting K hd j) =
      (restrictExtension S J).rightHom y.val
    rw [GroupExtension.Splitting.rightHom_splitting]
    exact (Subtype.ext hj).symm
  have he := (extensionFiber_projection_inj K hd) hz
  exact congrArg (fun w : K.val.subgroupOf (J.comap S.rightHom) => w.val.val) he


/-- The subgroups in a quotient fiber with a reference complement are
the full-projection overgroups for the restricted extension. -/
private noncomputable def extensionFiberEquivOvergroups {N E G : Type*}
    [Group N] [Group E] [Group G] {S : GroupExtension N E G} {B : Subgroup E}
    {J : Subgroup G} (C : ExtensionFiber S B J) (hd : Disjoint C.val S.rightHom.ker) :
    ExtensionFiber S B J ≃ ExtensionOvergroups
      (restrictExtension S J) (extensionFiberSplitting C hd)
      ((B.map S.rightHom).subgroupOf J) := by
  let L := J.comap S.rightHom
  let R := restrictExtension S J
  let s := extensionFiberSplitting C hd
  let H := (B.map S.rightHom).subgroupOf J
  let f (K : ExtensionFiber S B J) : ExtensionOvergroups R s H :=
    ⟨K.val.subgroupOf L, extensionFiber_projection_surj K, by
      intro h hh
      obtain ⟨b, hb, he⟩ := hh
      have hsb := extensionFiberSplitting_unique C hd (C.property.1 hb) he
      change ((s h : L) : E) ∈ K.val
      rw [hsb]
      exact K.property.1 hb⟩
  let g (K : ExtensionOvergroups R s H) : ExtensionFiber S B J :=
    ⟨K.val.map L.subtype, by
      constructor
      · intro b hb
        let j : J := ⟨S.rightHom b, extensionFiber_le_preimage C (C.property.1 hb)⟩
        have hj : j ∈ H := ⟨b, hb, rfl⟩
        exact ⟨s j, K.property.2 j hj, extensionFiberSplitting_unique C hd (C.property.1 hb) rfl⟩
      · apply le_antisymm
        · rintro j ⟨x, ⟨y, _, rfl⟩, rfl⟩
          exact y.property
        · intro j hj
          obtain ⟨y, hy⟩ := K.property.1 (⟨j, hj⟩ : J)
          exact ⟨y.val.val, ⟨y.val, y.property, rfl⟩, congrArg Subtype.val hy⟩⟩
  refine ⟨f, g, ?_, ?_⟩
  · intro K
    exact Subtype.ext (Subgroup.map_subgroupOf_eq_of_le (extensionFiber_le_preimage K))
  · intro K
    exact Subtype.ext (Subgroup.comap_map_eq_self_of_injective Subtype.coe_injective _)

/-- Conjugation on an abelian kernel descends to the whole quotient, even
when the original extension has no global splitting. -/
private noncomputable def quotientConjAction {N E G : Type*} [CommGroup N] [Group E] [Group G]
    (S : GroupExtension N E G) : G →* MulAut N :=
  S.rightHom.liftOfSurjective S.rightHom_surjective
    ⟨S.conjAct, by
      intro x hx
      rw [← S.range_inl_eq_ker_rightHom] at hx
      obtain ⟨n, rfl⟩ := hx
      apply MonoidHom.mem_ker.mpr
      ext z
      apply S.inl_injective
      rw [S.inl_conjAct_comm, MulAut.one_apply, ← map_inv, ← map_mul, ← map_mul]
      rw [mul_comm n z, mul_inv_cancel_right]⟩

private theorem quotientConjAction_apply {N E G : Type*} [CommGroup N] [Group E] [Group G]
    (S : GroupExtension N E G) (x : E) :
    quotientConjAction S (S.rightHom x) = S.conjAct x := by
  simp [quotientConjAction]

/-- The action read from a local splitting is the restriction of the
canonical action of the original quotient on its abelian kernel. -/
theorem restrictExtension_splitting_conjAct {N E G : Type*}
    [CommGroup N] [Group E] [Group G] (S : GroupExtension N E G) (J : Subgroup G)
    (s : (restrictExtension S J).Splitting) :
    s.conjAct = (quotientConjAction S).comp J.subtype := by
  ext j n
  apply S.inl_injective
  have hl := congrArg Subtype.val
    ((restrictExtension S J).inl_conjAct_comm (e := s j) (n := n))
  have hr : S.rightHom (s j).val = j.val :=
    congrArg Subtype.val (s.rightHom_splitting j)
  change S.inl ((restrictExtension S J).conjAct (s j) n) =
    S.inl (quotientConjAction S j.val n)
  rw [← hr, quotientConjAction_apply, S.inl_conjAct_comm]
  exact hl


private theorem ext_fiber_card_le_one_without_complement {N E G : Type*}
    [Group N] [Group E] [Group G] {S : GroupExtension N E G}
    {B : Subgroup E} {J : Subgroup G} {p : ℕ} (hp : p.Prime)
    (hpN : Nat.card S.rightHom.ker = p)
    (h : ¬ ∃ C : ExtensionFiber S B J, Disjoint C.val S.rightHom.ker) :
    Nat.card (ExtensionFiber S B J) ≤ 1 := by
  let : Finite S.rightHom.ker := Nat.finite_of_card_ne_zero (hpN.symm ▸ hp.ne_zero)
  have hk (K : ExtensionFiber S B J) : S.rightHom.ker ≤ K.val := by
    have hd := Subgroup.card_dvd_of_le (show K.val ⊓ S.rightHom.ker ≤ S.rightHom.ker from inf_le_right)
    rw [hpN] at hd
    obtain ho | he := (Nat.dvd_prime hp).mp hd
    · exact (h ⟨K, disjoint_iff.mpr (Subgroup.card_eq_one.mp ho)⟩).elim
    · have hEq : K.val ⊓ S.rightHom.ker = S.rightHom.ker :=
        Subgroup.eq_of_le_of_card_ge inf_le_right (hpN.trans he.symm).le
      exact hEq.symm.le.trans inf_le_left
  let f : ExtensionFiber S B J → Unit := fun _ => ()
  have hf : Function.Injective f := by
    intro K L _
    have he := congrArg (Subgroup.comap S.rightHom) (K.property.2.trans L.property.2.symm)
    apply Subtype.ext
    simpa [Subgroup.comap_map_eq, sup_eq_left.mpr (hk K), sup_eq_left.mpr (hk L)] using he
  simpa using Nat.card_le_card_of_injective f hf

open Classical in
/-- A fiber with a complement has the same count as the split scalar model. -/
theorem scalar_fiber_card_of_complement {E G : Type*} [Group E] [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (S : GroupExtension (Multiplicative (ZMod p)) E G)
    (B : Subgroup E) (J : Subgroup G) (hBJ : B.map S.rightHom ≤ J)
    (C : ExtensionFiber S B J) (hd : Disjoint C.val S.rightHom.ker)
    (hi : ((B.map S.rightHom).relIndex J : ZMod p) ≠ 0) :
    Nat.card (ExtensionFiber S B J) =
      if (∀ b ∈ B.map S.rightHom, quotientConjAction S b = 1) ∧
        (∃ j ∈ J, quotientConjAction S j ≠ 1) then p + 1 else 2 := by
  classical
  have hp : p.Prime := Fact.out
  have hcard : Nat.card (ZMod p) = p := by rw [Nat.card_eq_fintype_card, ZMod.card]
  let s := extensionFiberSplitting C hd
  let R := restrictExtension S J
  let H := (B.map S.rightHom).subgroupOf J
  rw [Nat.card_congr (extensionFiberEquivOvergroups C hd),
    Nat.card_congr (extensionOvergroupsEquivSplit R s H),
    scalar_full_projection_card H (linearizeZModAction p s.conjAct) hp hcard hi]
  have hact (g : J) : linearizeZModAction p s.conjAct g = 1 ↔ quotientConjAction S g.val = 1 := by
    have h := DFunLike.congr_fun (restrictExtension_splitting_conjAct S J s) g
    change s.conjAct g = quotientConjAction S g.val at h
    constructor
    · intro he
      have h' := DFunLike.congr_fun (linearActionMulAut_linearizeZModAction p s.conjAct) g
      change linearActionMulAut (linearizeZModAction p s.conjAct) g = s.conjAct g at h'
      calc
        _ = s.conjAct g := h.symm
        _ = linearActionMulAut (linearizeZModAction p s.conjAct) g := h'.symm
        _ = 1 := by
          ext x
          change (linearizeZModAction p s.conjAct g) (Multiplicative.toAdd x) =
            Multiplicative.toAdd x
          rw [he]
          rfl
    · intro he
      change linearizeZModAutomorphism p (s.conjAct g) = 1
      rw [h, he]
      ext x
      rfl
  have hb : (∀ h ∈ H, linearizeZModAction p s.conjAct h = 1) ↔
      (∀ b ∈ B.map S.rightHom, quotientConjAction S b = 1) := by
    constructor
    · intro h b hb
      exact (hact ⟨b, hBJ hb⟩).mp (h ⟨b, hBJ hb⟩ hb)
    · intro h b hb
      exact (hact b).mpr (h b.val hb)
  have hJ : (∃ j : J, linearizeZModAction p s.conjAct j ≠ 1) ↔
      (∃ j ∈ J, quotientConjAction S j ≠ 1) := by
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j.val, j.property, fun he => hj ((hact j).mpr he)⟩
    · rintro ⟨j, hj, hj'⟩
      exact ⟨⟨j, hj⟩, fun he => hj' ((hact ⟨j, hj⟩).mp he)⟩
  have iff := and_congr hb hJ
  by_cases h' : (∀ b ∈ B.map S.rightHom, quotientConjAction S b = 1) ∧
      (∃ j ∈ J, quotientConjAction S j ≠ 1)
  · rw [if_pos h', if_pos (iff.mpr h')]
  · rw [if_neg h', if_neg (fun h => h' (iff.mp h))]

open Classical in
/-- In a prime cyclic extension, a nonsplit fiber has at most one subgroup.
A fiber with a complement has the same count as the split scalar model. -/
theorem arbitrary_scalar_fiber_bound {E G : Type*} [Group E] [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (S : GroupExtension (Multiplicative (ZMod p)) E G)
    (B : Subgroup E) (J : Subgroup G) (hBJ : B.map S.rightHom ≤ J)
    (hi : ((B.map S.rightHom).relIndex J : ZMod p) ≠ 0) :
    Nat.card (ExtensionFiber S B J) ≤
      if (∀ b ∈ B.map S.rightHom, quotientConjAction S b = 1) ∧
        (∃ j ∈ J, quotientConjAction S j ≠ 1) then p + 1 else 2 := by
  classical
  have hp : p.Prime := Fact.out
  have hcard : Nat.card (ZMod p) = p := by rw [Nat.card_eq_fintype_card, ZMod.card]
  by_cases h : ∃ C : ExtensionFiber S B J, Disjoint C.val S.rightHom.ker
  · obtain ⟨C, hd⟩ := h
    exact (scalar_fiber_card_of_complement S B J hBJ C hd hi).le
  · have hker : Nat.card S.rightHom.ker = p := by
      rw [← S.range_inl_eq_ker_rightHom]
      exact (Nat.card_congr (MonoidHom.ofInjective S.inl_injective).toEquiv).symm.trans hcard
    have he := ext_fiber_card_le_one_without_complement hp hker h
    exact he.trans (by split <;> omega)


theorem linearized_quotientConjAction_eq_one {E G : Type*} [Group E] [Group G]
    {p : ℕ} [Fact p.Prime] (S : GroupExtension (Multiplicative (ZMod p)) E G) (g : G) :
    linearizeZModAction p (quotientConjAction S) g = 1 ↔ quotientConjAction S g = 1 := by
  let ρ := linearizeZModAction p (quotientConjAction S)
  constructor
  · intro he
    have h := DFunLike.congr_fun
      (linearActionMulAut_linearizeZModAction p (quotientConjAction S)) g
    change linearActionMulAut ρ g = quotientConjAction S g at h
    rw [← h]
    ext x
    change (ρ g) (Multiplicative.toAdd x) = Multiplicative.toAdd x
    rw [he]
    rfl
  · intro he
    change linearizeZModAutomorphism p (quotientConjAction S g) = 1
    rw [he]
    ext x
    rfl

/-- A bottom disjoint from the kernel has index equal to the quotient
bottom index times the kernel order. -/
theorem extension_disjoint_bottom_index {N E G : Type*} [Group N] [Group E] [Group G]
    [Finite E] (S : GroupExtension N E G) (B : Subgroup E)
    (hd : Disjoint B S.rightHom.ker) :
    B.index = (B.map S.rightHom).index * Nat.card N := by
  let Q := B.map S.rightHom
  let q := S.rightHom.subgroupMap B
  have hq : Function.Injective q := by
    intro x y he
    apply Subtype.ext
    have hxy : S.rightHom x.val = S.rightHom y.val := congrArg Subtype.val he
    have hk : x.val * y.val⁻¹ ∈ S.rightHom.ker := by
      change S.rightHom (x.val * y.val⁻¹) = 1
      rw [map_mul, map_inv, hxy, mul_inv_cancel]
    exact mul_inv_eq_one.mp
      (Subgroup.disjoint_def.mp hd (B.mul_mem x.property (B.inv_mem y.property)) hk)
  have hc : Nat.card B = Nat.card Q :=
    Nat.card_congr (Equiv.ofBijective q ⟨hq, S.rightHom.subgroupMap_surjective B⟩)
  have hk : Nat.card S.rightHom.ker = Nat.card N := by
    rw [← S.range_inl_eq_ker_rightHom]
    exact (Nat.card_congr (MonoidHom.ofInjective S.inl_injective).toEquiv).symm
  have he := S.rightHom.ker.index_mul_card
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr S.rightHom_surjective,
    Subgroup.card_top, hk] at he
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := B))
  calc
    Nat.card B * B.index = Nat.card E := B.card_mul_index
    _ = Nat.card G * Nat.card N := he.symm
    _ = Nat.card B * (Q.index * Nat.card N) := by rw [← Q.card_mul_index, ← hc, mul_assoc]

/-- The extension of a quotient by a normal subgroup of prime order,
with the kernel identified with the additive prime field. -/
private noncomputable def primeCyclicQuotientExtension {E : Type*} [Group E]
    (N : Subgroup E) [N.Normal] {p : ℕ} (hp : p.Prime) (hN : Nat.card N = p) :
    GroupExtension (Multiplicative (ZMod p)) E (E ⧸ N) := by
  let : Fact p.Prime := ⟨hp⟩
  let e : Multiplicative (ZMod p) ≃* N :=
    (ZMod.ringEquivCongr hN.symm).toAddEquiv.toMultiplicative.trans
      (zmodCyclicMulEquiv (isCyclic_of_prime_card hN))
  exact
    { inl := N.subtype.comp e.toMonoidHom
      rightHom := QuotientGroup.mk' N
      inl_injective := Subtype.coe_injective.comp e.injective
      range_inl_eq_ker_rightHom := by
        rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr e.surjective,
          ← MonoidHom.range_eq_map, Subgroup.range_subtype, QuotientGroup.ker_mk']
      rightHom_surjective := QuotientGroup.mk'_surjective N }

/-- With squarefree total index, an avoided normal prime-order layer is
disjoint from the bottom and coprime to the quotient index. -/
theorem squarefree_primeCyclicQuotient {E : Type*} [Group E] [Finite E]
    (B N : Subgroup E) [N.Normal] {p : ℕ} (hp : p.Prime) (hN : Nat.card N = p)
    (hs : Squarefree B.index) (havoid : ¬ N ≤ B) :
    Disjoint B N ∧ Squarefree (B.map (QuotientGroup.mk' N)).index ∧
      ¬ p ∣ (B.map (QuotientGroup.mk' N)).index := by
  have hd : Disjoint B N := by
    have h := Subgroup.card_dvd_of_le (show B ⊓ N ≤ N from inf_le_right)
    rw [hN] at h
    obtain ho | he := (Nat.dvd_prime hp).mp h
    · exact disjoint_iff.mpr (Subgroup.card_eq_one.mp ho)
    · have hEq : B ⊓ N = N := Subgroup.eq_of_le_of_card_ge inf_le_right (hN.trans he.symm).le
      exact False.elim (havoid (hEq.symm.le.trans inf_le_left))
  let S := primeCyclicQuotientExtension N hp hN
  let : Fact p.Prime := ⟨hp⟩
  have hker : S.rightHom.ker = N := QuotientGroup.ker_mk' N
  have hi := extension_disjoint_bottom_index S B (hker.symm ▸ hd)
  change B.index = (B.map (QuotientGroup.mk' N)).index * Nat.card (ZMod p) at hi
  rw [Nat.card_eq_fintype_card, ZMod.card] at hi
  have hdvd : (B.map (QuotientGroup.mk' N)).index ∣ B.index := by
    rw [hi]
    exact dvd_mul_right _ _
  refine ⟨hd, Squarefree.squarefree_of_dvd hdvd hs, fun h => ?_⟩
  have h2 : p * p ∣ B.index := hi ▸ Nat.mul_dvd_mul_right h p
  exact hp.ne_one (Nat.isUnit_iff.mp (hs p h2))

/-- For a bottom disjoint from the kernel, relative rank is the quotient
rank multiplied by the order of the overgroup's intersection with the kernel. -/
theorem extension_relIndex_eq {E G : Type*} [Group E] [Group G] [Finite E]
    (f : E →* G) (B K : Subgroup E) (hBK : B ≤ K) (hd : Disjoint B f.ker) :
    B.relIndex K = Nat.card (K ⊓ f.ker : Subgroup E) * (B.map f).relIndex (K.map f) := by
  have card_mul_rank (U V : Subgroup E) (h : U ≤ V) :
      Nat.card U * U.relIndex V = Nat.card V := by
    simpa only [Subgroup.relIndex_bot_left] using
      (Subgroup.relIndex_mul_relIndex (⊥ : Subgroup E) U V bot_le h)
  have card_eq (U : Subgroup E) :
      Nat.card (U ⊓ f.ker : Subgroup E) * Nat.card (U.map f) = Nat.card U := by
    rw [← Subgroup.relIndex_ker, ← Subgroup.inf_relIndex_left U f.ker]
    exact card_mul_rank _ _ inf_le_left
  have hB := card_eq B
  rw [disjoint_iff.mp hd, Subgroup.card_bot, one_mul] at hB
  have hm := Subgroup.relIndex_mul_relIndex (⊥ : Subgroup G) (B.map f) (K.map f)
    bot_le (Subgroup.map_mono hBK)
  rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left, hB] at hm
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := B))
  calc
    Nat.card B * B.relIndex K = Nat.card K := card_mul_rank B K hBK
    _ = Nat.card (K ⊓ f.ker : Subgroup E) * Nat.card (K.map f) := (card_eq K).symm
    _ = Nat.card B * (Nat.card (K ⊓ f.ker : Subgroup E) * (B.map f).relIndex (K.map f)) := by
      rw [← hm]
      ac_rfl

open Classical in
/-- Each quotient fiber contributes one full-kernel term. Its remaining terms
have unchanged relative rank. -/
theorem scalar_weighted_fiber_sum {E G : Type*} [Group E] [Group G]
    [Finite E] [Finite G] {p : ℕ} [Fact p.Prime]
    (S : GroupExtension (Multiplicative (ZMod p)) E G) (B : Subgroup E) (J : Subgroup G)
    [Fintype (ExtensionFiber S B J)]
    (hBJ : B.map S.rightHom ≤ J) (hd : Disjoint B S.rightHom.ker)
    (w : ℕ → ℕ) :
    (∑ K : ExtensionFiber S B J, w (B.relIndex K.val)) =
      w (p * (B.map S.rightHom).relIndex J) +
        (Fintype.card (ExtensionFiber S B J) - 1) *
          w ((B.map S.rightHom).relIndex J) := by
  classical
  have hp : p.Prime := Fact.out
  have hcard : Nat.card S.rightHom.ker = p := by
    rw [← S.range_inl_eq_ker_rightHom,
      ← Nat.card_congr (MonoidHom.ofInjective S.inl_injective).toEquiv]
    exact (Nat.card_eq_fintype_card (α := ZMod p)).trans (ZMod.card p)
  let T : ExtensionFiber S B J :=
    ⟨J.comap S.rightHom, Subgroup.map_le_iff_le_comap.mp hBJ,
      Subgroup.map_comap_eq_self_of_surjective S.rightHom_surjective J⟩
  have hTker : S.rightHom.ker ≤ T.val := by
    intro x hx
    change S.rightHom x = 1 at hx
    change S.rightHom x ∈ J
    simp [hx]
  have hT : B.relIndex T.val = p * (B.map S.rightHom).relIndex J := by
    rw [extension_relIndex_eq S.rightHom B T.val T.property.1 hd,
      inf_eq_right.mpr hTker, hcard, T.property.2]
  have hother (K : ExtensionFiber S B J) (hK : K ≠ T) :
      B.relIndex K.val = (B.map S.rightHom).relIndex J := by
    have hdiv := Subgroup.card_dvd_of_le
      (show K.val ⊓ S.rightHom.ker ≤ S.rightHom.ker from inf_le_right)
    rw [hcard] at hdiv
    obtain ho | he := (Nat.dvd_prime hp).mp hdiv
    · rw [extension_relIndex_eq S.rightHom B K.val K.property.1 hd, ho, one_mul, K.property.2]
    · exfalso
      apply hK
      have hinf : K.val ⊓ S.rightHom.ker = S.rightHom.ker :=
        Subgroup.eq_of_le_of_card_ge inf_le_right (hcard.trans he.symm).le
      have hk : S.rightHom.ker ≤ K.val := hinf.symm.le.trans inf_le_left
      apply Subtype.ext
      change K.val = J.comap S.rightHom
      exact (by rw [Subgroup.comap_map_eq, sup_eq_left.mpr hk] :
        (K.val.map S.rightHom).comap S.rightHom = K.val).symm.trans
          (congrArg (Subgroup.comap S.rightHom) K.property.2)
  let others := (Finset.univ : Finset (ExtensionFiber S B J)).erase T
  have ho : others.card = Fintype.card (ExtensionFiber S B J) - 1 := by
    have h := Finset.card_erase_add_one (Finset.mem_univ T)
    change others.card + 1 = Fintype.card (ExtensionFiber S B J) at h
    omega
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ T), hT, add_comm]
  congr 1
  calc
    (∑ K ∈ others, w (B.relIndex K.val)) =
        ∑ _K ∈ others, w ((B.map S.rightHom).relIndex J) := by
      apply Finset.sum_congr rfl
      intro K hk
      rw [hother K (Finset.mem_erase.mp hk).1]
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ho]
      rfl

open Classical in
/-- Sum the exact fiber counts with arbitrary nonnegative rank weights. -/
private theorem scalar_weighted_interval_sum {E G : Type*} [Group E] [Group G]
    [Finite E] [Finite G] {p : ℕ} [Fact p.Prime]
    (S : GroupExtension (Multiplicative (ZMod p)) E G) (B : Subgroup E)
    [Fintype {K : Subgroup E // B ≤ K}]
    [Fintype {J : Subgroup G // B.map S.rightHom ≤ J}]
    (hd : Disjoint B S.rightHom.ker)
    (w : ℕ → ℕ) :
    (∑ K : {K : Subgroup E // B ≤ K}, w (B.relIndex K.val)) =
      ∑ J : {J : Subgroup G // B.map S.rightHom ≤ J},
        (w (p * (B.map S.rightHom).relIndex J.val) +
          (Nat.card (ExtensionFiber S B J.val) - 1) * w ((B.map S.rightHom).relIndex J.val)) := by
  classical
  let H := B.map S.rightHom
  let f (K : {K : Subgroup E // B ≤ K}) : {J : Subgroup G // H ≤ J} :=
    ⟨K.val.map S.rightHom, Subgroup.map_mono K.property⟩
  let e (J : {J : Subgroup G // H ≤ J}) : {K // f K = J} ≃ ExtensionFiber S B J.val :=
    { toFun := fun K => ⟨K.val.val, K.val.property, congrArg (fun j => j.val) K.property⟩
      invFun := fun K => ⟨⟨K.val, K.property.1⟩, Subtype.ext K.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let g (K : {K : Subgroup E // B ≤ K}) := w (B.relIndex K.val)
  let (J : {J : Subgroup G // H ≤ J}) : Fintype (ExtensionFiber S B J.val) :=
    Fintype.ofFinite _
  change (∑ K, g K) = _
  rw [← Equiv.sum_comp (Equiv.sigmaFiberEquiv f) g, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro J _
  let gJ (K : ExtensionFiber S B J.val) := w (B.relIndex K.val)
  have he := Equiv.sum_comp (e J) gJ
  change (∑ K : {K // f K = J}, gJ (e J K)) = _
  rw [he]
  rw [Nat.card_eq_fintype_card]
  exact scalar_weighted_fiber_sum S B J.val J.property hd w

open Classical in
/-- Transfer an arbitrary nonnegative rank weight to the quotient of a
prime cyclic extension, allowing both split and nonsplit fibers. -/
theorem arbitrary_scalar_weighted_interval_le {E G : Type*} [Group E] [Group G]
    [Finite E] [Finite G] {p : ℕ} [Fact p.Prime]
    (S : GroupExtension (Multiplicative (ZMod p)) E G) (B : Subgroup E)
    [Fintype {K : Subgroup E // B ≤ K}]
    [Fintype {J : Subgroup G // B.map S.rightHom ≤ J}]
    (hd : Disjoint B S.rightHom.ker)
    (hi : ∀ J : Subgroup G, B.map S.rightHom ≤ J →
      ((B.map S.rightHom).relIndex J : ZMod p) ≠ 0) (w : ℕ → ℕ) :
    (∑ K : {K : Subgroup E // B ≤ K}, w (B.relIndex K.val)) ≤
      ∑ J : {J : Subgroup G // B.map S.rightHom ≤ J},
        (w (p * (B.map S.rightHom).relIndex J.val) +
          (if (∀ b ∈ B.map S.rightHom, quotientConjAction S b = 1) ∧
            (∃ j ∈ J.val, quotientConjAction S j ≠ 1) then p else 1) *
            w ((B.map S.rightHom).relIndex J.val)) := by
  classical
  rw [scalar_weighted_interval_sum S B hd w]
  apply Finset.sum_le_sum
  intro J _
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  have h := arbitrary_scalar_fiber_bound S B J.val J.property (hi J.val J.property)
  by_cases ha : (∀ b ∈ B.map S.rightHom, quotientConjAction S b = 1) ∧
      (∃ j ∈ J.val, quotientConjAction S j ≠ 1)
  · rw [if_pos ha] at h ⊢
    omega
  · rw [if_neg ha] at h ⊢
    omega

open Classical in
/-- A section containing the bottom makes the weighted quotient count exact. -/
theorem split_scalar_weighted_interval_sum {E G : Type*} [Group E] [Group G]
    [Finite E] [Finite G] {p : ℕ} [Fact p.Prime]
    (S : GroupExtension (Multiplicative (ZMod p)) E G) (B : Subgroup E)
    [Fintype {K : Subgroup E // B ≤ K}]
    [Fintype {J : Subgroup G // B.map S.rightHom ≤ J}]
    (hd : Disjoint B S.rightHom.ker)
    (s : S.Splitting) (hB : ∀ b ∈ B, s (S.rightHom b) = b)
    (hi : ∀ J : Subgroup G, B.map S.rightHom ≤ J →
      ((B.map S.rightHom).relIndex J : ZMod p) ≠ 0) (w : ℕ → ℕ) :
    (∑ K : {K : Subgroup E // B ≤ K}, w (B.relIndex K.val)) =
      ∑ J : {J : Subgroup G // B.map S.rightHom ≤ J},
        (w (p * (B.map S.rightHom).relIndex J.val) +
          (if (∀ b ∈ B.map S.rightHom, quotientConjAction S b = 1) ∧
            (∃ j ∈ J.val, quotientConjAction S j ≠ 1) then p else 1) *
            w ((B.map S.rightHom).relIndex J.val)) := by
  classical
  rw [scalar_weighted_interval_sum S B hd w]
  apply Finset.sum_congr rfl
  intro J _
  let C : ExtensionFiber S B J.val :=
    ⟨J.val.map s.toMonoidHom,
      fun b hb => ⟨S.rightHom b, J.property ⟨b, hb, rfl⟩, hB b hb⟩,
      by
        rw [Subgroup.map_map]
        change J.val.map (S.rightHom.comp (s : G →* E)) = J.val
        rw [s.rightHom_comp_splitting, Subgroup.map_id]⟩
  have hC : Disjoint C.val S.rightHom.ker := by
    refine Subgroup.disjoint_def.mpr ?_
    rintro x ⟨y, _, rfl⟩ hx
    have hy : y = 1 := (s.rightHom_splitting y).symm.trans hx
    rw [hy, map_one]
  rw [scalar_fiber_card_of_complement S B J.val J.property C hC (hi J.val J.property)]
  split <;> simp

/-- The rank weight induced by a prime scalar layer on its quotient. -/
private noncomputable def scalarRankWeight (p d : ℕ) (w : ℕ → ℕ) (r : ℕ) : ℕ :=
  open Classical in
  w (p * r) + (if ∃ s : ℕ, s.Prime ∧ s ∣ d ∧ s ∣ r then p else 1) * w r

/-- Scalar rank transfer preserves monotonicity under divisibility. -/
theorem scalarRankWeight_mono_dvd {p d : ℕ} (hp : p.Prime) {w : ℕ → ℕ}
    (hw : ∀ ⦃m n⦄, m ∣ n → w m ≤ w n) {m n : ℕ} (hmn : m ∣ n) :
    scalarRankWeight p d w m ≤ scalarRankWeight p d w n := by
  classical
  unfold scalarRankWeight
  apply Nat.add_le_add (hw (Nat.mul_dvd_mul_left p hmn))
  apply Nat.mul_le_mul _ (hw hmn)
  by_cases hm : ∃ s : ℕ, s.Prime ∧ s ∣ d ∧ s ∣ m
  · obtain ⟨s, hs, hd, hsm⟩ := hm
    rw [if_pos ⟨s, hs, hd, hsm⟩, if_pos ⟨s, hs, hd, hsm.trans hmn⟩]
  · rw [if_neg hm]
    split <;> first | exact hp.pos | exact le_rfl

open Classical in
private theorem scalar_quotient_marked_weight_eq {E G : Type*} [Group E] [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime]
    (S : GroupExtension (Multiplicative (ZMod p)) E G) (H J : Subgroup G) (hHJ : H ≤ J)
    (hH : ∀ h ∈ H, quotientConjAction S h = 1)
    (hs : Squarefree H.index) (w : ℕ → ℕ) :
    w (p * H.relIndex J) +
        (if (∀ b ∈ H, quotientConjAction S b = 1) ∧
          (∃ j ∈ J, quotientConjAction S j ≠ 1) then p else 1) * w (H.relIndex J) =
      scalarRankWeight p (Nat.card (linearizeZModAction p (quotientConjAction S)).range)
        w (H.relIndex J) := by
  classical
  let ρ := linearizeZModAction p (quotientConjAction S)
  have hact := linearized_quotientConjAction_eq_one S
  have hb : ∀ b ∈ H, ρ b = 1 := fun b h => (hact b).mpr (hH b h)
  have hj : (∃ j ∈ J, quotientConjAction S j ≠ 1) ↔ (∃ j ∈ J, ρ j ≠ 1) :=
    exists_congr fun j => and_congr_right fun _ => not_congr (hact j).symm
  have he := (and_iff_right hH).trans
    (hj.trans (scalar_image_detects_relIndex H J hHJ ρ hb hs))
  unfold scalarRankWeight
  by_cases h : (∀ b ∈ H, quotientConjAction S b = 1) ∧
       (∃ j ∈ J, quotientConjAction S j ≠ 1)
  · rw [if_pos h, if_pos (he.mp h)]
  · rw [if_neg h, if_neg (fun hm => h (he.mpr hm))]

open Classical in
/-- In the squarefree bottom-trivial case the induced quotient weights depend
only on rank, with the scalar image recorded by its marked primes. -/
theorem arbitrary_scalar_marked_weighted_interval_le {E G : Type*} [Group E] [Group G]
    [Finite E] [Finite G] {p : ℕ} [Fact p.Prime]
    (S : GroupExtension (Multiplicative (ZMod p)) E G) (B : Subgroup E)
    [Fintype {K : Subgroup E // B ≤ K}]
    [Fintype {J : Subgroup G // B.map S.rightHom ≤ J}]
    (hd : Disjoint B S.rightHom.ker)
    (hH : ∀ h ∈ B.map S.rightHom, quotientConjAction S h = 1)
    (hs : Squarefree (B.map S.rightHom).index) (hc : ¬ p ∣ (B.map S.rightHom).index)
    (w : ℕ → ℕ) :
    (∑ K : {K : Subgroup E // B ≤ K}, w (B.relIndex K.val)) ≤
      ∑ J : {J : Subgroup G // B.map S.rightHom ≤ J},
        scalarRankWeight p (Nat.card (linearizeZModAction p (quotientConjAction S)).range)
          w ((B.map S.rightHom).relIndex J.val) := by
  classical
  let H := B.map S.rightHom
  have hi (J : Subgroup G) (hJ : H ≤ J) : (H.relIndex J : ZMod p) ≠ 0 := by
    intro he
    exact hc (((CharP.cast_eq_zero_iff (ZMod p) p _).mp he).trans
      (Subgroup.relIndex_dvd_index_of_le hJ))
  refine (arbitrary_scalar_weighted_interval_le S B hd hi w).trans_eq ?_
  exact Finset.sum_congr rfl fun J _ =>
    scalar_quotient_marked_weight_eq S H J.val J.property hH hs w

open Classical in
/-- Exact marked rank weights for a section containing the bottom. -/
theorem split_scalar_marked_weighted_interval_sum {E G : Type*} [Group E] [Group G]
    [Finite E] [Finite G] {p : ℕ} [Fact p.Prime]
    (S : GroupExtension (Multiplicative (ZMod p)) E G) (B : Subgroup E)
    [Fintype {K : Subgroup E // B ≤ K}]
    [Fintype {J : Subgroup G // B.map S.rightHom ≤ J}]
    (s : S.Splitting) (hB : ∀ b ∈ B, s (S.rightHom b) = b)
    (hd : Disjoint B S.rightHom.ker)
    (hH : ∀ h ∈ B.map S.rightHom, quotientConjAction S h = 1)
    (hs : Squarefree (B.map S.rightHom).index) (hc : ¬ p ∣ (B.map S.rightHom).index)
    (w : ℕ → ℕ) :
    (∑ K : {K : Subgroup E // B ≤ K}, w (B.relIndex K.val)) =
      ∑ J : {J : Subgroup G // B.map S.rightHom ≤ J},
        scalarRankWeight p (Nat.card (linearizeZModAction p (quotientConjAction S)).range)
          w ((B.map S.rightHom).relIndex J.val) := by
  classical
  let H := B.map S.rightHom
  have hi (J : Subgroup G) (hJ : H ≤ J) : (H.relIndex J : ZMod p) ≠ 0 := by
    intro he
    exact hc (((CharP.cast_eq_zero_iff (ZMod p) p _).mp he).trans
      (Subgroup.relIndex_dvd_index_of_le hJ))
  refine (split_scalar_weighted_interval_sum S B hd s hB hi w).trans ?_
  exact Finset.sum_congr rfl fun J _ =>
    scalar_quotient_marked_weight_eq S H J.val J.property hH hs w

private theorem semidirect_quotientConjAction {N Q : Type*} [CommGroup N] [Group Q]
    (φ : Q →* MulAut N) :
    quotientConjAction (SemidirectProduct.toGroupExtension φ) = φ := by
  let R := SemidirectProduct.toGroupExtension φ
  let s := SemidirectProduct.inr_splitting φ
  ext q n
  change quotientConjAction R q n = φ q n
  have h := quotientConjAction_apply R (s q)
  rw [s.rightHom_splitting] at h
  apply R.inl_injective
  rw [h, R.inl_conjAct_comm]
  change SemidirectProduct.inr q * SemidirectProduct.inl n * (SemidirectProduct.inr q)⁻¹ =
    SemidirectProduct.inl (φ q n)
  rw [← map_inv]
  exact (SemidirectProduct.inl_aut q n).symm

open Classical in
/-- A marked comparison for the transformed rank weight lifts through a
possibly nonsplit prime cyclic extension. -/
theorem lift_marked_scalar_rank_weight {E G Q : Type} [Group E] [Group G] [Group Q]
    [Finite E] [Finite G] [Finite Q] {p : ℕ} [Fact p.Prime]
    (S : GroupExtension (Multiplicative (ZMod p)) E G) (B : Subgroup E)
    [Fintype {K : Subgroup E // B ≤ K}]
    [Fintype {J : Subgroup G // B.map S.rightHom ≤ J}]
    [Fintype (Subgroup Q)]
    (hd : Disjoint B S.rightHom.ker)
    (hH : ∀ h ∈ B.map S.rightHom, quotientConjAction S h = 1)
    (hs : Squarefree (B.map S.rightHom).index) (hc : ¬ p ∣ (B.map S.rightHom).index)
    (hq : Nat.card Q = (B.map S.rightHom).index)
    (ψ : ∀ s : (Nat.card (linearizeZModAction p (quotientConjAction S)).range).primeFactors,
      Q →* Multiplicative (ZMod s.val))
    (hψ : ∀ s, Function.Surjective (ψ s)) (w : ℕ → ℕ)
    (weight_le :
      (∑ J : {J : Subgroup G // B.map S.rightHom ≤ J},
        scalarRankWeight p (Nat.card (linearizeZModAction p (quotientConjAction S)).range)
          w ((B.map S.rightHom).relIndex J.val)) ≤
      ∑ J : Subgroup Q,
        scalarRankWeight p (Nat.card (linearizeZModAction p (quotientConjAction S)).range)
          w (Nat.card J)) :
    ∃ (Δ : Type) (_ : Group Δ) (_ : Fintype (Subgroup Δ)),
      Nat.card Δ = B.index ∧
        (∑ K : {K : Subgroup E // B ≤ K}, w (B.relIndex K.val)) ≤
          (∑ K : Subgroup Δ, w (Nat.card K)) ∧
        ∃ π : Δ →* Q, Function.Surjective π := by
  classical
  let H := B.map S.rightHom
  let ρ := linearizeZModAction p (quotientConjAction S)
  have hb : ∀ h ∈ H, ρ h = 1 :=
    fun h hh => (linearized_quotientConjAction_eq_one S h).mpr (hH h hh)
  obtain ⟨τ, hτ⟩ := reconstructScalarAction H ρ hb hs ψ hψ
  let φ := linearActionMulAut τ
  let Δ := Multiplicative (ZMod p) ⋊[φ] Q
  let R := SemidirectProduct.toGroupExtension φ
  let s := SemidirectProduct.inr_splitting φ
  have ha := semidirect_quotientConjAction φ
  have hlin : linearizeZModAction p (quotientConjAction R) = τ := by
    rw [ha]
    ext q x
    rfl
  have hindex : ((⊥ : Subgroup Δ).map R.rightHom).index = H.index := by
    rw [Subgroup.map_bot, Subgroup.index_bot, hq]
  have hQ : ∀ h ∈ (⊥ : Subgroup Δ).map R.rightHom, quotientConjAction R h = 1 := by
    rw [Subgroup.map_bot]
    intro q hq
    rw [Subgroup.mem_bot.mp hq, map_one]
  let : Finite Δ := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Fintype (Subgroup Δ) := Fintype.ofFinite _
  let : Fintype {K : Subgroup Δ // (⊥ : Subgroup Δ) ≤ K} := Fintype.ofFinite _
  let : Fintype {J : Subgroup Q // (⊥ : Subgroup Δ).map R.rightHom ≤ J} := Fintype.ofFinite _
  have hex := split_scalar_marked_weighted_interval_sum R (⊥ : Subgroup Δ) s
    (fun b hb => by rw [Subgroup.mem_bot.mp hb, map_one]; exact map_one s)
    disjoint_bot_left hQ (hindex.symm ▸ hs) (hindex.symm ▸ hc) w
  rw [hlin, hτ] at hex
  let eΔ : Subgroup Δ ≃ {K : Subgroup Δ // (⊥ : Subgroup Δ) ≤ K} :=
    (Equiv.subtypeUnivEquiv fun _ => bot_le).symm
  let eQ : Subgroup Q ≃ {J : Subgroup Q // (⊥ : Subgroup Δ).map R.rightHom ≤ J} :=
    (Equiv.subtypeUnivEquiv fun _ => by rw [Subgroup.map_bot]; exact bot_le).symm
  rw [← Equiv.sum_comp eΔ, ← Equiv.sum_comp eQ] at hex
  have hcount :
      (∑ K : Subgroup Δ, w (Nat.card K)) =
        ∑ J : Subgroup Q, scalarRankWeight p (Nat.card ρ.range) w (Nat.card J) := by
    have eΔ_val (K : Subgroup Δ) : (eΔ K).val = K := rfl
    have eQ_val (J : Subgroup Q) : (eQ J).val = J := rfl
    simpa only [Function.comp_apply, eΔ_val, eQ_val, Subgroup.map_bot,
      Subgroup.relIndex_bot_left] using hex
  refine ⟨Δ, inferInstance, inferInstance, ?_, ?_, ⟨R.rightHom, R.rightHom_surjective⟩⟩
  · have hsize := extension_disjoint_bottom_index S B hd
    rw [hsize, Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, hq, mul_comm]
  · exact ((arbitrary_scalar_marked_weighted_interval_le S B hd hH hs hc w).trans weight_le).trans_eq
      hcount.symm

/-- The quotient acts trivially exactly when the kernel is central. -/
theorem quotientConjAction_eq_one_iff_central {N E G : Type*}
    [CommGroup N] [Group E] [Group G] (S : GroupExtension N E G) :
    quotientConjAction S = 1 ↔ S.rightHom.ker ≤ Subgroup.center E := by
  rw [← S.range_inl_eq_ker_rightHom]
  constructor
  · intro h x hx
    obtain ⟨n, rfl⟩ := hx
    apply Subgroup.mem_center_iff.mpr
    intro g
    have hg : S.conjAct g = 1 := by rw [← quotientConjAction_apply, h]; rfl
    have he := S.inl_conjAct_comm (e := g) (n := n)
    rw [hg, MulAut.one_apply] at he
    calc
      g * S.inl n = (g * S.inl n * g⁻¹) * g := by simp [mul_assoc]
      _ = S.inl n * g := congrArg (· * g) he.symm
  · intro h
    ext q n
    obtain ⟨g, rfl⟩ := S.rightHom_surjective q
    change quotientConjAction S (S.rightHom g) n = n
    apply S.inl_injective
    rw [quotientConjAction_apply, S.inl_conjAct_comm]
    have hg := Subgroup.mem_center_iff.mp (h ⟨n, rfl⟩) g
    rw [hg, mul_inv_cancel_right]

open Classical in
/-- Central and bottom-nontrivial scalar actions both admit the same
product comparison for arbitrary nonnegative rank weights. -/
theorem lift_scalar_rank_weight_product {E G Q : Type} [Group E] [Group G] [Group Q]
    [Finite E] [Finite G] [Finite Q] {p : ℕ} [Fact p.Prime]
    (S : GroupExtension (Multiplicative (ZMod p)) E G) (B : Subgroup E)
    [Fintype {K : Subgroup E // B ≤ K}]
    [Fintype {J : Subgroup G // B.map S.rightHom ≤ J}]
    [Fintype (Subgroup Q)]
    (hd : Disjoint B S.rightHom.ker)
    (htriv : quotientConjAction S = 1 ∨ ∃ b ∈ B.map S.rightHom, quotientConjAction S b ≠ 1)
    (hc : ¬ p ∣ (B.map S.rightHom).index) (hq : Nat.card Q = (B.map S.rightHom).index)
    (w : ℕ → ℕ)
    (weight_le :
      (∑ J : {J : Subgroup G // B.map S.rightHom ≤ J},
        (w (p * (B.map S.rightHom).relIndex J.val) + w ((B.map S.rightHom).relIndex J.val))) ≤
      ∑ J : Subgroup Q, (w (p * Nat.card J) + w (Nat.card J))) :
    ∃ _ : Fintype (Subgroup (Multiplicative (ZMod p) × Q)),
      Nat.card (Multiplicative (ZMod p) × Q) = B.index ∧
        (∑ K : {K : Subgroup E // B ≤ K}, w (B.relIndex K.val)) ≤
          ∑ K : Subgroup (Multiplicative (ZMod p) × Q), w (Nat.card K) := by
  classical
  let H := B.map S.rightHom
  have hi (J : Subgroup G) (hJ : H ≤ J) : (H.relIndex J : ZMod p) ≠ 0 := by
    intro he
    exact hc (((CharP.cast_eq_zero_iff (ZMod p) p _).mp he).trans
      (Subgroup.relIndex_dvd_index_of_le hJ))
  have hupper := arbitrary_scalar_weighted_interval_le S B hd hi w
  have hoff (J : Subgroup G) : ¬ ((∀ b ∈ H, quotientConjAction S b = 1) ∧
      (∃ j ∈ J, quotientConjAction S j ≠ 1)) := by
    rintro ⟨hb, j, _, hj⟩
    rcases htriv with ht | ⟨b, hbH, hbne⟩
    · exact hj (by rw [ht]; rfl)
    · exact hbne (hb b hbH)
  have hupper' := hupper.trans_eq
    (Finset.sum_congr rfl fun J _ => by rw [if_neg (hoff J.val), one_mul])
  let φ : Q →* MulAut (Multiplicative (ZMod p)) := 1
  let Δ := Multiplicative (ZMod p) ⋊[φ] Q
  let R := SemidirectProduct.toGroupExtension φ
  let s := SemidirectProduct.inr_splitting φ
  let eqProd : Δ ≃* Multiplicative (ZMod p) × Q := SemidirectProduct.mulEquivProd
  let : Finite Δ := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : Fintype (Subgroup Δ) := Fintype.ofFinite _
  let : Fintype {K : Subgroup Δ // (⊥ : Subgroup Δ) ≤ K} := Fintype.ofFinite _
  let : Fintype {J : Subgroup Q // (⊥ : Subgroup Δ).map R.rightHom ≤ J} := Fintype.ofFinite _
  let : Fintype (Subgroup (Multiplicative (ZMod p) × Q)) := Fintype.ofFinite _
  have hiQ (J : Subgroup Q) (_ : (⊥ : Subgroup Δ).map R.rightHom ≤ J) :
      (((⊥ : Subgroup Δ).map R.rightHom).relIndex J : ZMod p) ≠ 0 := by
    rw [Subgroup.map_bot]
    intro he
    apply hc
    rw [← hq, ← Subgroup.index_bot]
    exact ((CharP.cast_eq_zero_iff (ZMod p) p _).mp he).trans
      (Subgroup.relIndex_dvd_index_of_le bot_le)
  have hex := split_scalar_weighted_interval_sum R (⊥ : Subgroup Δ) disjoint_bot_left s
    (fun b hb => by rw [Subgroup.mem_bot.mp hb, map_one]; exact map_one s) hiQ w
  have ha : quotientConjAction R = 1 := semidirect_quotientConjAction φ
  simp only [ha, MonoidHom.one_apply, ne_self_iff_false, and_false, exists_false,
    if_false, one_mul] at hex
  let eΔ : Subgroup Δ ≃ {K : Subgroup Δ // (⊥ : Subgroup Δ) ≤ K} :=
    (Equiv.subtypeUnivEquiv fun _ => bot_le).symm
  let eQ : Subgroup Q ≃ {J : Subgroup Q // (⊥ : Subgroup Δ).map R.rightHom ≤ J} :=
    (Equiv.subtypeUnivEquiv fun _ => by rw [Subgroup.map_bot]; exact bot_le).symm
  rw [← Equiv.sum_comp eΔ, ← Equiv.sum_comp eQ] at hex
  have eΔ_val (K : Subgroup Δ) : (eΔ K).val = K := rfl
  have eQ_val (J : Subgroup Q) : (eQ J).val = J := rfl
  have hcount :
      (∑ K : Subgroup Δ, w (Nat.card K)) =
        ∑ J : Subgroup Q, (w (p * Nat.card J) + w (Nat.card J)) := by
    simpa only [Function.comp_apply, eΔ_val, eQ_val, Subgroup.map_bot,
      Subgroup.relIndex_bot_left] using hex
  let e := eqProd.mapSubgroup.toEquiv
  have he (K : Subgroup Δ) : Nat.card (e K) = Nat.card K := by
    change Nat.card (K.map eqProd.toMonoidHom) = Nat.card K
    exact Nat.card_congr (K.equivMapOfInjective eqProd.toMonoidHom eqProd.injective).symm
  have hprod :
      (∑ K : Subgroup Δ, w (Nat.card K)) =
        ∑ K : Subgroup (Multiplicative (ZMod p) × Q), w (Nat.card K) := by
    simpa only [Function.comp_apply, he] using
      (Equiv.sum_comp e fun K => w (Nat.card K))
  refine ⟨inferInstance, ?_, ((hupper'.trans weight_le).trans_eq hcount.symm).trans_eq hprod⟩
  rw [extension_disjoint_bottom_index S B hd, Nat.card_prod, hq, mul_comm]

/-- A prime character coprime to a kernel order descends to the quotient. -/
theorem prime_character_descends_of_coprime {N E G : Type*} [Group N] [Group E] [Group G]
    (S : GroupExtension N E G) (B : Subgroup E) {s : ℕ} (hs : s.Prime)
    (hc : s.Coprime (Nat.card N))
    (χ : E →* Multiplicative (ZMod s)) (hχ : Function.Surjective χ)
    (hB : ∀ b ∈ B, χ b = 1) :
    ∃ ψ : G →* Multiplicative (ZMod s), Function.Surjective ψ ∧
      (∀ b ∈ B.map S.rightHom, ψ b = 1) ∧ ψ.comp S.rightHom = χ := by
  let : NeZero s := ⟨hs.ne_zero⟩
  have hcard : Nat.card (Multiplicative (ZMod s)) = s :=
    (Nat.card_eq_fintype_card (α := ZMod s)).trans (ZMod.card s)
  have hk : S.rightHom.ker ≤ χ.ker := by
    intro x hx
    rw [← S.range_inl_eq_ker_rightHom] at hx
    obtain ⟨n, rfl⟩ := hx
    apply MonoidHom.mem_ker.mpr
    apply orderOf_eq_one_iff.mp
    have hdiv := (orderOf_map_dvd (χ.comp S.inl) n).trans (orderOf_dvd_natCard n)
    have hdiv' := orderOf_dvd_natCard (χ (S.inl n))
    rw [hcard] at hdiv'
    exact Nat.eq_one_of_dvd_coprimes hc hdiv' hdiv
  let ψ := S.rightHom.liftOfSurjective S.rightHom_surjective ⟨χ, hk⟩
  have hψ (x : E) : ψ (S.rightHom x) = χ x := by simp [ψ]
  refine ⟨ψ, ?_, ?_, MonoidHom.ext hψ⟩
  · intro y
    obtain ⟨x, rfl⟩ := hχ y
    exact ⟨S.rightHom x, hψ x⟩
  · rintro b ⟨x, hx, rfl⟩
    exact (hψ x).trans (hB x hx)

/-- A prime character of order different from the kernel order descends to
the quotient and remains surjective and trivial on the image of the bottom. -/
theorem prime_character_descends {N E G : Type*} [Group N] [Group E] [Group G]
    (S : GroupExtension N E G) (B : Subgroup E) {p s : ℕ} (hp : p.Prime) (hs : s.Prime)
    (hN : Nat.card N = p) (hsp : s ≠ p)
    (χ : E →* Multiplicative (ZMod s)) (hχ : Function.Surjective χ)
    (hB : ∀ b ∈ B, χ b = 1) :
    ∃ ψ : G →* Multiplicative (ZMod s), Function.Surjective ψ ∧
      (∀ b ∈ B.map S.rightHom, ψ b = 1) ∧ ψ.comp S.rightHom = χ := by
  exact prime_character_descends_of_coprime S B hs
    (hN.symm ▸ (Nat.coprime_primes hs hp).mpr hsp) χ hχ hB

/-- If the layer prime is coprime to the quotient index, a surjective
character of that prime order killing the bottom identifies the extension
with a direct product and forces the kernel to be central. -/
theorem prime_character_splits_extension {N E G : Type*}
    [Group N] [Group E] [Group G] (S : GroupExtension N E G) (B : Subgroup E)
    {p : ℕ} (hp : p.Prime) (hN : Nat.card N = p)
    (hc : ¬ p ∣ (B.map S.rightHom).index)
    (χ : E →* Multiplicative (ZMod p)) (hχ : Function.Surjective χ)
    (hB : ∀ b ∈ B, χ b = 1) :
    Function.Bijective (χ.prod S.rightHom) ∧ S.rightHom.ker ≤ Subgroup.center E := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Finite N := Nat.finite_of_card_ne_zero (hN.symm ▸ hp.ne_zero)
  let : Fintype N := Fintype.ofFinite N
  let χN := χ.comp S.inl
  have hcard : Nat.card (Multiplicative (ZMod p)) = p :=
    (Nat.card_eq_fintype_card (α := ZMod p)).trans (ZMod.card p)
  have hn : χN ≠ 1 := by
    intro ht
    have hk : S.rightHom.ker ≤ χ.ker := by
      intro x hx
      rw [← S.range_inl_eq_ker_rightHom] at hx
      obtain ⟨n, rfl⟩ := hx
      change χN n = 1
      rw [ht, MonoidHom.one_apply]
    let ψ := S.rightHom.liftOfSurjective S.rightHom_surjective ⟨χ, hk⟩
    have he (x : E) : ψ (S.rightHom x) = χ x := by simp [ψ]
    have hψ : Function.Surjective ψ := by
      intro y
      obtain ⟨x, rfl⟩ := hχ y
      exact ⟨S.rightHom x, he x⟩
    have hb : B.map S.rightHom ≤ ψ.ker := by
      rintro b ⟨x, hx, rfl⟩
      change ψ (S.rightHom x) = 1
      exact (he x).trans (hB x hx)
    have h := Subgroup.index_dvd_of_le hb
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hψ, Subgroup.card_top, hcard] at h
    exact hc h
  have hinj : Function.Injective χN := by
    have hk := Subgroup.card_dvd_of_le (show χN.ker ≤ (⊤ : Subgroup N) from le_top)
    rw [Subgroup.card_top, hN] at hk
    rcases (Nat.dvd_prime hp).mp hk with h | h
    · exact χN.ker_eq_bot_iff.mp (Subgroup.card_eq_one.mp h)
    · have htop : χN.ker = ⊤ := Subgroup.eq_of_le_of_card_ge le_top
        (by rw [Subgroup.card_top, hN, h])
      exact (hn (MonoidHom.ker_eq_top_iff.mp htop)).elim
  have hsurj : Function.Surjective χN := by
    apply ((Fintype.bijective_iff_injective_and_card χN).mpr ⟨hinj, ?_⟩).surjective
    simpa only [Nat.card_eq_fintype_card] using hN.trans hcard.symm
  constructor
  · constructor
    · apply (χ.prod S.rightHom).ker_eq_bot_iff.mp
      apply le_antisymm _ bot_le
      intro x hx
      change (χ x, S.rightHom x) = (1, 1) at hx
      have hR : x ∈ S.rightHom.ker := congrArg Prod.snd hx
      rw [← S.range_inl_eq_ker_rightHom] at hR
      obtain ⟨n, rfl⟩ := hR
      have hχn : χN n = χN 1 := (congrArg Prod.fst hx).trans (map_one χN).symm
      rw [hinj hχn, map_one]
      exact Subgroup.one_mem _
    · rintro ⟨a, q⟩
      obtain ⟨x, rfl⟩ := S.rightHom_surjective q
      obtain ⟨n, hn⟩ := hsurj (a * (χ x)⁻¹)
      refine ⟨S.inl n * x, Prod.ext ?_ ?_⟩
      · change χ (S.inl n * x) = a
        rw [map_mul]
        change χN n * χ x = a
        rw [hn, mul_assoc, inv_mul_cancel, mul_one]
      · change S.rightHom (S.inl n * x) = S.rightHom x
        rw [map_mul, S.rightHom_inl, one_mul]
  · intro x hx
    rw [← S.range_inl_eq_ker_rightHom] at hx
    obtain ⟨n, rfl⟩ := hx
    apply Subgroup.mem_center_iff.mpr
    intro g
    have he : S.conjAct g n = n := by
      apply hinj
      change χ (S.inl (S.conjAct g n)) = χ (S.inl n)
      rw [S.inl_conjAct_comm, map_mul, map_mul, map_inv, mul_comm (χ g), mul_inv_cancel_right]
    have hh := S.inl_conjAct_comm (e := g) (n := n)
    rw [he] at hh
    calc
      g * S.inl n = (g * S.inl n * g⁻¹) * g := by simp [mul_assoc]
      _ = S.inl n * g := congrArg (· * g) hh.symm

/-- A noncentral prime layer cannot support a bottom-trivial character of
its own prime order. Every other prime character can be recovered in a
comparison group projecting onto a quotient model retaining those characters. -/
theorem prime_characters_transport_noncentral {N E G Q Δ : Type*}
    [Group N] [Group E] [Group G] [Group Q] [Group Δ]
    (S : GroupExtension N E G) (B : Subgroup E)
    {p : ℕ} (hp : p.Prime) (hN : Nat.card N = p)
    (hc : ¬ p ∣ (B.map S.rightHom).index) (hnc : ¬ S.rightHom.ker ≤ Subgroup.center E)
    (π : Δ →* Q) (hπ : Function.Surjective π)
    (retain : ∀ r : ℕ, r.Prime → ∀ ψ : G →* Multiplicative (ZMod r),
      Function.Surjective ψ → (∀ b ∈ B.map S.rightHom, ψ b = 1) →
      ∃ η : Q →* Multiplicative (ZMod r), Function.Surjective η)
    {r : ℕ} (hr : r.Prime) (χ : E →* Multiplicative (ZMod r))
    (hχ : Function.Surjective χ) (hB : ∀ b ∈ B, χ b = 1) :
    ∃ η : Δ →* Multiplicative (ZMod r), Function.Surjective η := by
  have hrp : r ≠ p := by
    rintro rfl
    exact hnc (prime_character_splits_extension S B hp hN hc χ hχ hB).2
  obtain ⟨ψ, hψ, hbot, _⟩ := prime_character_descends S B hp hr hN hrp χ hχ hB
  obtain ⟨η, hη⟩ := retain r hr ψ hψ hbot
  exact ⟨η.comp π, hη.comp hπ⟩

/-- A comparison group retains the bottom-trivial prime characters of an
interval if it has a surjective character of each required prime order. -/
private def RetainsPrimeCharacters {G Q : Type*} [Group G] [Group Q] (H : Subgroup G) : Prop :=
  ∀ r : ℕ, r.Prime → ∀ χ : G →* Multiplicative (ZMod r),
    Function.Surjective χ → (∀ h ∈ H, χ h = 1) →
    ∃ η : Q →* Multiplicative (ZMod r), Function.Surjective η

open Classical in
/-- The comparison has the required order, retains prime characters, and
dominates the weighted interval. -/
private def HasMarkedRankComparison {G : Type} [Group G] (H : Subgroup G)
    [Fintype {K : Subgroup G // H ≤ K}] (w : ℕ → ℕ) : Prop :=
  ∃ (Q : Type) (_ : Group Q) (_ : Fintype (Subgroup Q)),
    Nat.card Q = H.index ∧ RetainsPrimeCharacters (Q := Q) H ∧
      (∑ K : {K : Subgroup G // H ≤ K}, w (H.relIndex K.val)) ≤
        ∑ J : Subgroup Q, w (Nat.card J)

open Classical in
/-- Lift the needed weighted quotient comparison through an
avoided prime cyclic layer of a squarefree interval, retaining the characters
needed by the next layer. -/
theorem lift_squarefree_prime_layer {E G : Type} [Group E] [Group G] [Finite E] [Finite G]
    {p : ℕ} [Fact p.Prime] (S : GroupExtension (Multiplicative (ZMod p)) E G)
    (B : Subgroup E) [Fintype {K : Subgroup E // B ≤ K}]
    [Fintype {J : Subgroup G // B.map S.rightHom ≤ J}]
    (hd : Disjoint B S.rightHom.ker)
    (hs : Squarefree (B.map S.rightHom).index) (hc : ¬ p ∣ (B.map S.rightHom).index)
    (w : ℕ → ℕ)
    (product : (quotientConjAction S = 1 ∨
      ∃ b ∈ B.map S.rightHom, quotientConjAction S b ≠ 1) →
      HasMarkedRankComparison (B.map S.rightHom) (fun r => w (p * r) + w r))
    (scalar : (∀ b ∈ B.map S.rightHom, quotientConjAction S b = 1) →
      HasMarkedRankComparison (B.map S.rightHom)
        (scalarRankWeight p (Nat.card (linearizeZModAction p (quotientConjAction S)).range) w)) :
    HasMarkedRankComparison B w := by
  classical
  have hp : p.Prime := Fact.out
  have hcard : Nat.card (Multiplicative (ZMod p)) = p :=
    (Nat.card_eq_fintype_card (α := ZMod p)).trans (ZMod.card p)
  let H := B.map S.rightHom
  by_cases hprod : quotientConjAction S = 1 ∨ ∃ b ∈ H, quotientConjAction S b ≠ 1
  · obtain ⟨Q, _, _, hq, hret, hwt⟩ := product hprod
    let : Finite Q := Nat.finite_of_card_ne_zero (hq.symm ▸ H.index_ne_zero_of_finite)
    obtain ⟨_, hsize, hcount⟩ := lift_scalar_rank_weight_product S B hd hprod hc hq w hwt
    refine ⟨Multiplicative (ZMod p) × Q, inferInstance, inferInstance, hsize, ?_, hcount⟩
    intro r hr χ hχ hB
    by_cases hrp : r = p
    · subst r
      exact ⟨MonoidHom.fst _ _, fun a => ⟨(a, 1), rfl⟩⟩
    · obtain ⟨ψ, hψ, hbot, _⟩ := prime_character_descends S B hp hr hcard hrp χ hχ hB
      obtain ⟨η, hη⟩ := hret r hr ψ hψ hbot
      exact ⟨η.comp (MonoidHom.snd _ _), hη.comp (fun q => ⟨(1, q), rfl⟩)⟩
  · have hH : ∀ b ∈ H, quotientConjAction S b = 1 := by
      intro b hb
      by_contra hn
      exact hprod (Or.inr ⟨b, hb, hn⟩)
    have hnc : ¬ S.rightHom.ker ≤ Subgroup.center E :=
      fun h => hprod (Or.inl ((quotientConjAction_eq_one_iff_central S).mpr h))
    let ρ := linearizeZModAction p (quotientConjAction S)
    obtain ⟨Q, _, _, hq, hret, hwt⟩ := scalar hH
    let : Finite Q := Nat.finite_of_card_ne_zero (hq.symm ▸ H.index_ne_zero_of_finite)
    have hb : ∀ h ∈ H, ρ h = 1 := fun h hh => (linearized_quotientConjAction_eq_one S h).mpr (hH h hh)
    have hmarks (r : (Nat.card ρ.range).primeFactors) :
        ∃ ψ : Q →* Multiplicative (ZMod r.val), Function.Surjective ψ := by
      have hr := Nat.mem_primeFactors.mp r.property
      obtain ⟨χ, hχ, hχbot⟩ := prime_character_of_scalar_image H ρ hb hr.2.1
      exact hret r.val hr.1 χ hχ hχbot
    choose ψ hψ using hmarks
    obtain ⟨Δ, _, _, hsize, hcount, π, hπ⟩ :=
      lift_marked_scalar_rank_weight S B hd hH hs hc hq ψ hψ w hwt
    exact ⟨Δ, inferInstance, inferInstance, hsize,
      fun _ hr χ hχ hB => prime_characters_transport_noncentral S B hp hcard hc hnc π hπ
        hret hr χ hχ hB, hcount⟩

/-- A prime character restricts surjectively to a subgroup unless its prime
is supplied by the index of that subgroup. -/
theorem prime_character_restrict_or_dvd_index {G : Type*} [Group G]
    (T : Subgroup G) {r : ℕ} (hr : r.Prime)
    (χ : G →* Multiplicative (ZMod r)) (hχ : Function.Surjective χ) :
    Function.Surjective (χ.comp T.subtype) ∨ r ∣ T.index := by
  let : NeZero r := ⟨hr.ne_zero⟩
  let ψ := χ.comp T.subtype
  have hc : Nat.card (Multiplicative (ZMod r)) = r :=
    (Nat.card_eq_fintype_card (α := ZMod r)).trans (ZMod.card r)
  have hd := Subgroup.card_dvd_of_le (show ψ.range ≤ ⊤ from le_top)
  rw [Subgroup.card_top, hc] at hd
  rcases (Nat.dvd_prime hr).mp hd with h1 | h2
  · have hb := Subgroup.card_eq_one.mp h1
    have hk : T ≤ χ.ker := by
      intro t ht
      have hh : χ t ∈ ψ.range := ⟨⟨t, ht⟩, rfl⟩
      rw [hb] at hh
      exact Subgroup.mem_bot.mp hh
    have hi := Subgroup.index_dvd_of_le hk
    right
    rwa [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hχ, Subgroup.card_top, hc] at hi
  · have ht : ψ.range = ⊤ := Subgroup.eq_of_le_of_card_ge le_top
      (by rw [Subgroup.card_top, hc, h2])
    exact Or.inl (MonoidHom.range_eq_top.mp ht)

/-- If a minimal normal layer meets the bottom in a nonnormal subgroup,
its prime cannot be marked when it is coprime to the quotient index. -/
theorem prime_character_impossible_of_nonnormal_intersection {G : Type*} [Group G]
    (H N : Subgroup G) [N.Normal]
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    (hnon : ¬ (H ⊓ N).Normal)
    {p : ℕ} (hp : p.Prime) (hc : ¬ p ∣ (H.map (QuotientGroup.mk' N)).index)
    (χ : G →* Multiplicative (ZMod p)) (hχ : Function.Surjective χ)
    (hH : ∀ h ∈ H, χ h = 1) : False := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hb : H ≤ χ.ker := fun h hh => hH h hh
  rcases hmin (χ.ker ⊓ N) inferInstance inf_le_right with hker | hker
  · have he : H ⊓ N = ⊥ :=
      le_antisymm ((inf_le_inf_right N hb).trans hker.le) bot_le
    exact hnon (he.symm ▸ (inferInstance : (⊥ : Subgroup G).Normal))
  · have hn : N ≤ χ.ker := hker.symm.le.trans inf_le_left
    have hi := Subgroup.index_dvd_of_le (sup_le hb hn)
    have hcard : Nat.card (Multiplicative (ZMod p)) = p :=
      (Nat.card_eq_fintype_card (α := ZMod p)).trans (ZMod.card p)
    have hquot : (H.map (QuotientGroup.mk' N)).index = (H ⊔ N).index := by
      rw [Subgroup.index_map, QuotientGroup.ker_mk',
        MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective N), Subgroup.index_top, mul_one]
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hχ, Subgroup.card_top, hcard, ← hquot] at hi
    exact hc hi

/-- The subgroup comparison padded by its index retains all ambient marks. -/
theorem padded_subgroup_retains_prime_characters {G Q : Type*} [Group G] [Group Q]
    (H T : Subgroup G)
    (retain : RetainsPrimeCharacters (Q := Q) (H.subgroupOf T)) :
    RetainsPrimeCharacters (Q := Q × Multiplicative (ZMod T.index)) H := by
  intro r hr χ hχ hH
  rcases prime_character_restrict_or_dvd_index T hr χ hχ with hsurj | hd
  · obtain ⟨η, hη⟩ := retain r hr (χ.comp T.subtype) hsurj (fun t ht => hH t.val ht)
    exact ⟨η.comp (MonoidHom.fst _ _), hη.comp (fun q => ⟨(q, 1), rfl⟩)⟩
  · let η : Multiplicative (ZMod T.index) →* Multiplicative (ZMod r) :=
      (ZMod.castHom hd (ZMod r)).toAddMonoidHom.toMultiplicative
    have hη : Function.Surjective η := ZMod.castHom_surjective hd
    exact ⟨η.comp (MonoidHom.snd _ _), hη.comp (fun x => ⟨(1, x), rfl⟩)⟩

/-- The quotient comparison padded by the layer prime retains all ambient marks. -/
theorem padded_pgroup_quotient_retains_prime_characters {E G Q N : Type*}
    [Group E] [Group G] [Group Q] [Group N]
    (S : GroupExtension N E G) (H : Subgroup E) {p a : ℕ} (hp : p.Prime)
    (hN : Nat.card N = p ^ a)
    (retain : RetainsPrimeCharacters (Q := Q) (H.map S.rightHom)) :
    RetainsPrimeCharacters (Q := Q × Multiplicative (ZMod p)) H := by
  intro r hr χ hχ hH
  by_cases hrp : r = p
  · subst r
    exact ⟨MonoidHom.snd _ _, fun x => ⟨(1, x), rfl⟩⟩
  · have hc : r.Coprime (Nat.card N) := by
      rw [hN]
      exact ((Nat.coprime_primes hr hp).mpr hrp).pow_right _
    obtain ⟨ψ, hψ, hbot, _⟩ := prime_character_descends_of_coprime S H hr hc χ hχ hH
    obtain ⟨η, hη⟩ := retain r hr ψ hψ hbot
    exact ⟨η.comp (MonoidHom.fst _ _), hη.comp (fun q => ⟨(q, 1), rfl⟩)⟩

end LeftToSolve.MO242299Squarefree

namespace LeftToSolve.MO242299Squarefree

open scoped BigOperators

/-- A rank weight reads only divisibility by primes admitting a surjective
character trivial on the bottom. -/
private def RankWeightRespectsMarks {G : Type*} [Group G] (H : Subgroup G) (w : ℕ → ℕ) : Prop :=
  ∀ m n : ℕ,
    (∀ r : ℕ, r.Prime → (∃ χ : G →* Multiplicative (ZMod r),
      Function.Surjective χ ∧ ∀ h ∈ H, χ h = 1) → (r ∣ m ↔ r ∣ n)) →
    w m = w n

/-- Multiplying ranks by a fixed factor preserves support on the same marks. -/
theorem rankWeightRespectsMarks_mul {G : Type*} [Group G] (H : Subgroup G)
    {w : ℕ → ℕ} (hw : RankWeightRespectsMarks H w) (a : ℕ) :
    RankWeightRespectsMarks H (fun r => w (a * r)) := by
  intro m n hm
  apply hw
  intro r hr hmark
  simpa only [hr.dvd_mul] using or_congr_right (hm r hr hmark)

/-- The transferred scalar rank weight reads only the marks supporting
the original weight and the prime characters of the scalar action. -/
theorem scalarRankWeight_respects_marks {G F : Type*} [Group G] [Finite G]
    [Field F] [Finite F] (H : Subgroup G) (ρ : G →* F ≃ₗ[F] F)
    (hH : ∀ h ∈ H, ρ h = 1) (p : ℕ) {w : ℕ → ℕ}
    (hw : RankWeightRespectsMarks H w) :
    RankWeightRespectsMarks H (scalarRankWeight p (Nat.card ρ.range) w) := by
  classical
  intro m n hm
  have hw₁ := hw m n hm
  have hw₂ : w (p * m) = w (p * n) := rankWeightRespectsMarks_mul H hw p m n hm
  have hcond : (∃ s : ℕ, s.Prime ∧ s ∣ Nat.card ρ.range ∧ s ∣ m) ↔
      (∃ s : ℕ, s.Prime ∧ s ∣ Nat.card ρ.range ∧ s ∣ n) := by
    constructor
    · rintro ⟨s, hs, hd, hsm⟩
      exact ⟨s, hs, hd, (hm s hs (prime_character_of_scalar_image H ρ hH hd)).mp hsm⟩
    · rintro ⟨s, hs, hd, hsn⟩
      exact ⟨s, hs, hd, (hm s hs (prime_character_of_scalar_image H ρ hH hd)).mpr hsn⟩
  unfold scalarRankWeight
  rw [hw₁, hw₂]
  by_cases h : ∃ s : ℕ, s.Prime ∧ s ∣ Nat.card ρ.range ∧ s ∣ m
  · rw [if_pos h, if_pos (hcond.mp h)]
  · rw [if_neg h, if_neg (fun hn => h (hcond.mpr hn))]

private def quotientExtension {G : Type*} [Group G] (N : Subgroup G) [N.Normal] :
    GroupExtension N G (G ⧸ N) where
  inl := N.subtype
  rightHom := QuotientGroup.mk' N
  inl_injective := Subtype.coe_injective
  range_inl_eq_ker_rightHom := by rw [Subgroup.range_subtype, QuotientGroup.ker_mk']
  rightHom_surjective := QuotientGroup.mk'_surjective N

/-- The nonnormal-intersection step lifts a marked comparison from the
quotient and normalizer intervals through a minimal normal prime-power layer. -/
theorem lift_marked_nonnormal_intersection {G : Type} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] {p a : ℕ} (hp : p.Prime) (hN : Nat.card N = p ^ a)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    (hs : Squarefree H.index) (hnon : ¬ (H ⊓ N).Normal)
    [Fintype {K : Subgroup G // H ≤ K}]
    [Fintype {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J}]
    [Fintype {L : Subgroup (Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)) //
      H.subgroupOf (Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)) ≤ L}]
    (w : ℕ → ℕ) (hw : ∀ ⦃m n⦄, m ∣ n → w m ≤ w n) (hmark : RankWeightRespectsMarks H w)
    (upper : HasMarkedRankComparison (H.map (QuotientGroup.mk' N)) w)
    (lower : HasMarkedRankComparison
      (H.subgroupOf (Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G))) w) :
    HasMarkedRankComparison H w := by
  classical
  have havoid : ¬ N ≤ H := by
    intro he
    exact hnon ((inf_eq_right.mpr he).symm ▸ (inferInstance : N.Normal))
  have hi := squarefree_layer_relIndex H N hp hN hs havoid
  have ⟨_, _, hindex⟩ := prime_layer_branch_indices H N hi hnon
  have hc : ¬ p ∣ (H.map (QuotientGroup.mk' N)).index := by
    intro h
    apply hp.ne_one
    apply Nat.isUnit_iff.mp
    apply hs p
    rw [← hindex]
    exact Nat.mul_dvd_mul_right h p
  have hpw (m : ℕ) : w (p * m) = w m := by
    apply hmark
    rintro r hr ⟨χ, hχ, hH⟩
    constructor
    · intro hd
      rcases hr.dvd_mul.mp hd with h | h
      · rcases (Nat.dvd_prime hp).mp h with h | h
        · exact (hr.ne_one h).elim
        · subst r
          exact (prime_character_impossible_of_nonnormal_intersection H N hmin hnon hp hc χ hχ hH).elim
      · exact h
    · intro hd
      exact dvd_mul_of_dvd_right hd p
  apply lift_weighted_prime_layer_nonnormal_intersection H N hp hi hnon w hw hpw
    (fun Γ _ => RetainsPrimeCharacters (Q := Γ) H)
  · obtain ⟨Γ, _, _, hsize, hret, hcount⟩ := upper
    exact ⟨Γ, inferInstance, inferInstance, hsize,
      padded_pgroup_quotient_retains_prime_characters (quotientExtension N) H hp hN hret, hcount⟩
  · obtain ⟨Γ, _, _, hsize, hret, hcount⟩ := lower
    exact ⟨Γ, inferInstance, inferInstance, hsize,
      padded_subgroup_retains_prime_characters H _ hret, hcount⟩

/-- Restricting a weight to divisors of the new index loses no relevant ranks.
It respects the new marks if every old mark dividing that index is retained. -/
theorem rankWeightRespectsMarks_gcd {G T : Type*} [Group G] [Group T]
    (H : Subgroup G) (L : Subgroup T) (w : ℕ → ℕ) (hw : RankWeightRespectsMarks H w)
    (transfer : ∀ r : ℕ, r.Prime → r ∣ L.index →
      (∃ χ : G →* Multiplicative (ZMod r), Function.Surjective χ ∧ ∀ h ∈ H, χ h = 1) →
      ∃ ψ : T →* Multiplicative (ZMod r), Function.Surjective ψ ∧ ∀ t ∈ L, ψ t = 1) :
    RankWeightRespectsMarks L (fun n => w (n.gcd L.index)) := by
  intro m n h
  apply hw
  intro r hr hm
  by_cases hd : r ∣ L.index
  · have hh := h r hr (transfer r hr hd hm)
    constructor
    · intro he
      exact Nat.dvd_gcd (hh.mp (he.trans (Nat.gcd_dvd_left _ _))) hd
    · intro he
      exact Nat.dvd_gcd (hh.mpr (he.trans (Nat.gcd_dvd_left _ _))) hd
  · exact iff_of_false (fun he => hd (he.trans (Nat.gcd_dvd_right _ _)))
      (fun he => hd (he.trans (Nat.gcd_dvd_right _ _)))

open Classical in
/-- The interval and model have the same weighted sums after clipping to
divisors of the bottom index. -/
theorem markedRankComparison_of_gcd {G : Type} [Group G] (H : Subgroup G)
    [Fintype {K : Subgroup G // H ≤ K}] (w : ℕ → ℕ)
    (h : HasMarkedRankComparison H (fun n => w (n.gcd H.index))) :
    HasMarkedRankComparison H w := by
  obtain ⟨Q, _, _, hsize, hret, hcount⟩ := h
  refine ⟨Q, inferInstance, inferInstance, hsize, hret, ?_⟩
  have he (K : {K : Subgroup G // H ≤ K}) :
      (H.relIndex K.val).gcd H.index = H.relIndex K.val :=
    Nat.gcd_eq_left_iff_dvd.mpr (Subgroup.relIndex_dvd_index_of_le K.property)
  have he' (J : Subgroup Q) : (Nat.card J).gcd H.index = Nat.card J := by
    rw [← hsize]
    exact Nat.gcd_eq_left_iff_dvd.mpr (by
      simpa only [Subgroup.card_top] using Subgroup.card_dvd_of_le (show J ≤ ⊤ from le_top))
  simpa only [he, he'] using hcount

/-- All marked and divisibility-monotone weights admit the comparison. -/
private def HasAllMarkedRankComparisons {G : Type} [Group G] (H : Subgroup G)
    [Fintype {K : Subgroup G // H ≤ K}] : Prop :=
  ∀ w : ℕ → ℕ, (∀ ⦃m n⦄, m ∣ n → w m ≤ w n) → RankWeightRespectsMarks H w →
    HasMarkedRankComparison H w

/-- The marked normalizer branch uses only weights supported by the marks
of each smaller interval. -/
theorem lift_all_marked_nonnormal_intersection {G : Type} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] {p a : ℕ} (hp : p.Prime) (hN : Nat.card N = p ^ a)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    (hs : Squarefree H.index) (hnon : ¬ (H ⊓ N).Normal)
    [Fintype {K : Subgroup G // H ≤ K}]
    [Fintype {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J}]
    [Fintype {L : Subgroup (Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)) //
      H.subgroupOf (Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)) ≤ L}]
    (upper : HasAllMarkedRankComparisons (H.map (QuotientGroup.mk' N)))
    (lower : HasAllMarkedRankComparisons
      (H.subgroupOf (Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)))) :
    HasAllMarkedRankComparisons H := by
  intro w hw hmark
  let T := Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)
  let L := H.subgroupOf T
  let Q := H.map (QuotientGroup.mk' N)
  have havoid : ¬ N ≤ H := by
    intro he
    exact hnon ((inf_eq_right.mpr he).symm ▸ (inferInstance : N.Normal))
  have hi := squarefree_layer_relIndex H N hp hN hs havoid
  have ⟨_, hlindex, hqindex⟩ := prime_layer_branch_indices H N hi hnon
  apply lift_marked_nonnormal_intersection H N hp hN hmin hs hnon w hw hmark
  · apply markedRankComparison_of_gcd Q
    apply upper _ (fun _ _ h => hw (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans h) (Nat.gcd_dvd_right _ _)))
    apply rankWeightRespectsMarks_gcd H Q w hmark
    rintro r hr hd ⟨χ, hχ, hH⟩
    have hrp : r ≠ p := by
      intro he
      have hd' : p ∣ Q.index := he ▸ hd
      apply hp.ne_one
      apply Nat.isUnit_iff.mp
      apply hs p
      rw [← hqindex]
      exact Nat.mul_dvd_mul_right hd' p
    have hc : r.Coprime (Nat.card N) := by
      rw [hN]
      exact ((Nat.coprime_primes hr hp).mpr hrp).pow_right _
    obtain ⟨ψ, hψ, hbottom, _⟩ :=
      prime_character_descends_of_coprime (quotientExtension N) H hr hc χ hχ hH
    exact ⟨ψ, hψ, hbottom⟩
  · apply markedRankComparison_of_gcd L
    apply lower _ (fun _ _ h => hw (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans h) (Nat.gcd_dvd_right _ _)))
    apply rankWeightRespectsMarks_gcd H L w hmark
    rintro r hr hd ⟨χ, hχ, hH⟩
    rcases prime_character_restrict_or_dvd_index T hr χ hχ with hsurj | he
    · exact ⟨χ.comp T.subtype, hsurj, fun t ht => hH t.val ht⟩
    · exfalso
      apply hr.ne_one
      apply Nat.isUnit_iff.mp
      apply hs r
      rw [← hlindex]
      exact Nat.mul_dvd_mul hd he

open Classical in
/-- Quotienting by a normal subgroup contained in the bottom preserves
weighted ranks and every prime character trivial on the bottom. -/
theorem lift_all_marked_quotient_of_le {G : Type} [Group G] (H N : Subgroup G) [N.Normal]
    (hNH : N ≤ H) [Fintype {K : Subgroup G // H ≤ K}]
    [Fintype {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J}]
    (comparison : HasAllMarkedRankComparisons (H.map (QuotientGroup.mk' N))) :
    HasAllMarkedRankComparisons H := by
  classical
  intro w hw hmark
  let f := QuotientGroup.mk' N
  let B := H.map f
  have hfk : f.ker = N := QuotientGroup.ker_mk' N
  have hdesc (r : ℕ) (χ : G →* Multiplicative (ZMod r)) (hχ : Function.Surjective χ)
      (hχH : ∀ h ∈ H, χ h = 1) :
      ∃ ψ : G ⧸ N →* Multiplicative (ZMod r), Function.Surjective ψ ∧ ∀ b ∈ B, ψ b = 1 := by
    have hk : f.ker ≤ χ.ker := hfk.symm ▸ hNH.trans (fun h hh => hχH h hh)
    let ψ := f.liftOfSurjective (QuotientGroup.mk'_surjective N) ⟨χ, hk⟩
    have he (x : G) : ψ (f x) = χ x := by simp [ψ]
    refine ⟨ψ, ?_, ?_⟩
    · intro y
      obtain ⟨x, rfl⟩ := hχ y
      exact ⟨f x, he x⟩
    · rintro b ⟨x, hx, rfl⟩
      exact (he x).trans (hχH x hx)
  have hBmark : RankWeightRespectsMarks B w := by
    intro m n hm
    apply hmark
    rintro r hr ⟨χ, hχ, hχH⟩
    exact hm r hr (hdesc r χ hχ hχH)
  obtain ⟨Q, _, _, hsize, hret, hcount⟩ := comparison w hw hBmark
  have hindex : B.index = H.index :=
    H.index_map_eq (QuotientGroup.mk'_surjective N) (hfk.symm ▸ hNH)
  let e : {K : Subgroup G // H ≤ K} ≃ {J : Subgroup (G ⧸ N) // B ≤ J} :=
    { toFun := fun K => ⟨K.val.map f, Subgroup.map_mono K.property⟩
      invFun := fun J => ⟨J.val.comap f, Subgroup.map_le_iff_le_comap.mp J.property⟩
      left_inv := fun K => Subtype.ext (by
        change (K.val.map f).comap f = K.val
        rw [Subgroup.comap_map_eq, hfk, sup_eq_left.mpr (hNH.trans K.property)])
      right_inv := fun J => Subtype.ext
        (Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) J.val) }
  have hrank (K : {K : Subgroup G // H ≤ K}) : B.relIndex (e K).val = H.relIndex K.val := by
    change (H.map f).relIndex (K.val.map f) = _
    rw [Subgroup.relIndex_map_map, hfk, sup_eq_left.mpr hNH, sup_eq_left.mpr (hNH.trans K.property)]
  have heq : (∑ K : {K : Subgroup G // H ≤ K}, w (H.relIndex K.val)) =
      ∑ J : {J : Subgroup (G ⧸ N) // B ≤ J}, w (B.relIndex J.val) := by
    simpa only [Function.comp_apply, hrank] using (Equiv.sum_comp e fun J => w (B.relIndex J.val))
  refine ⟨Q, inferInstance, inferInstance, hsize.trans hindex, ?_, heq.trans_le hcount⟩
  intro r hr χ hχ hχH
  obtain ⟨ψ, hψ, hψH⟩ := hdesc r χ hχ hχH
  exact hret r hr ψ hψ hψH

open Classical in
/-- The subgroup lattice itself compares the interval above the trivial bottom. -/
theorem all_marked_comparisons_bot {G : Type} [Group G] [Finite G]
    [Fintype {K : Subgroup G // (⊥ : Subgroup G) ≤ K}] :
    HasAllMarkedRankComparisons (⊥ : Subgroup G) := by
  classical
  intro w _ _
  let : Fintype (Subgroup G) := Fintype.ofFinite _
  let e : {K : Subgroup G // (⊥ : Subgroup G) ≤ K} ≃ Subgroup G :=
    Equiv.subtypeUnivEquiv fun _ => bot_le
  have he (K : {K : Subgroup G // (⊥ : Subgroup G) ≤ K}) : e K = K.val := rfl
  refine ⟨G, inferInstance, inferInstance, Subgroup.index_bot.symm, ?_, ?_⟩
  · intro r hr χ hχ _
    exact ⟨χ, hχ⟩
  · simpa only [Function.comp_apply, he, Subgroup.relIndex_bot_left] using
      (Equiv.sum_comp e fun K => w (Nat.card K)).le

/-- A normal bottom admits all marked comparisons via its quotient group. -/
theorem all_marked_comparisons_normal {G : Type} [Group G] [Finite G]
    (H : Subgroup G) [H.Normal] [Fintype {K : Subgroup G // H ≤ K}] :
    HasAllMarkedRankComparisons H := by
  classical
  let : Fintype {J : Subgroup (G ⧸ H) // H.map (QuotientGroup.mk' H) ≤ J} := Fintype.ofFinite _
  apply lift_all_marked_quotient_of_le H H le_rfl
  have h (B : Subgroup (G ⧸ H)) (he : B = ⊥) :
      ∀ [Fintype {K : Subgroup (G ⧸ H) // B ≤ K}], HasAllMarkedRankComparisons B := by
    subst B
    intro _
    exact all_marked_comparisons_bot
  exact h _ (QuotientGroup.map_mk'_self H)

/-- The avoided prime cyclic layer lifts comparisons that need only be
available for weights supported by the quotient marks. -/
theorem lift_all_marked_avoided_prime_layer {E G : Type} [Group E] [Group G]
    [Finite E] [Finite G] {p : ℕ} [Fact p.Prime]
    (S : GroupExtension (Multiplicative (ZMod p)) E G) (B : Subgroup E)
    [Fintype {K : Subgroup E // B ≤ K}]
    [Fintype {J : Subgroup G // B.map S.rightHom ≤ J}]
    (hd : Disjoint B S.rightHom.ker)
    (hs : Squarefree (B.map S.rightHom).index) (hc : ¬ p ∣ (B.map S.rightHom).index)
    (comparison : HasAllMarkedRankComparisons (B.map S.rightHom)) :
    HasAllMarkedRankComparisons B := by
  classical
  intro w hw hmark
  let H := B.map S.rightHom
  have hp : p.Prime := Fact.out
  have hcard : Nat.card (Multiplicative (ZMod p)) = p :=
    (Nat.card_eq_fintype_card (α := ZMod p)).trans (ZMod.card p)
  have transfer (r : ℕ) (hr : r.Prime) (hdvd : r ∣ H.index)
      (hm : ∃ χ : E →* Multiplicative (ZMod r), Function.Surjective χ ∧ ∀ b ∈ B, χ b = 1) :
      ∃ ψ : G →* Multiplicative (ZMod r), Function.Surjective ψ ∧ ∀ h ∈ H, ψ h = 1 := by
    obtain ⟨χ, hχ, hB⟩ := hm
    have hrp : r ≠ p := fun he => hc (he ▸ hdvd)
    obtain ⟨ψ, hψ, hbot, _⟩ := prime_character_descends S B hp hr hcard hrp χ hχ hB
    exact ⟨ψ, hψ, hbot⟩
  have hweight := rankWeightRespectsMarks_gcd B H w hmark transfer
  have hfull := rankWeightRespectsMarks_gcd B H (fun r => w (p * r))
    (rankWeightRespectsMarks_mul B hmark p) transfer
  have gcd_mono ⦃m n : ℕ⦄ (h : m ∣ n) : m.gcd H.index ∣ n.gcd H.index :=
    Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans h) (Nat.gcd_dvd_right _ _)
  apply lift_squarefree_prime_layer S B hd hs hc w
  · intro _
    apply markedRankComparison_of_gcd H
    apply comparison _ (fun _ _ h => Nat.add_le_add (hw (Nat.mul_dvd_mul_left p (gcd_mono h))) (hw (gcd_mono h)))
    intro m n hm
    exact congrArg₂ (· + ·) (hfull m n hm) (hweight m n hm)
  · intro hH
    let ρ := linearizeZModAction p (quotientConjAction S)
    have hρ : ∀ h ∈ H, ρ h = 1 :=
      fun h hh => (linearized_quotientConjAction_eq_one S h).mpr (hH h hh)
    apply markedRankComparison_of_gcd H
    apply comparison _ (fun _ _ h => scalarRankWeight_mono_dvd hp hw (gcd_mono h))
    intro m n hm
    have he := hweight m n hm
    have hf := hfull m n hm
    change w (m.gcd H.index) = w (n.gcd H.index) at he
    change w (p * m.gcd H.index) = w (p * n.gcd H.index) at hf
    have hg (r : ℕ) (hr : r.Prime) (hd : r ∣ Nat.card ρ.range) :
        r ∣ m.gcd H.index ↔ r ∣ n.gcd H.index := by
      have h := hm r hr (prime_character_of_scalar_image H ρ hρ hd)
      exact ⟨fun hdiv => Nat.dvd_gcd (h.mp (hdiv.trans (Nat.gcd_dvd_left _ _)))
        (hdiv.trans (Nat.gcd_dvd_right _ _)),
        fun hdiv => Nat.dvd_gcd (h.mpr (hdiv.trans (Nat.gcd_dvd_left _ _)))
          (hdiv.trans (Nat.gcd_dvd_right _ _))⟩
    have hcond : (∃ r : ℕ, r.Prime ∧ r ∣ Nat.card ρ.range ∧ r ∣ m.gcd H.index) ↔
        (∃ r : ℕ, r.Prime ∧ r ∣ Nat.card ρ.range ∧ r ∣ n.gcd H.index) :=
      ⟨fun ⟨r, hr, hd, hm⟩ => ⟨r, hr, hd, (hg r hr hd).mp hm⟩,
        fun ⟨r, hr, hd, hn⟩ => ⟨r, hr, hd, (hg r hr hd).mpr hn⟩⟩
    change scalarRankWeight p (Nat.card ρ.range) w (m.gcd H.index) =
      scalarRankWeight p (Nat.card ρ.range) w (n.gcd H.index)
    unfold scalarRankWeight
    rw [he, hf]
    by_cases h : ∃ r : ℕ, r.Prime ∧ r ∣ Nat.card ρ.range ∧ r ∣ m.gcd H.index
    · rw [if_pos h, if_pos (hcond.mp h)]
    · rw [if_neg h, if_neg (fun hn => h (hcond.mpr hn))]

/-- At squarefree index, an avoided normal subgroup of prime order falls
under the marked prime-layer comparison. -/
theorem lift_all_marked_normal_prime {E : Type} [Group E] [Finite E] (B N : Subgroup E)
    [N.Normal] {p : ℕ} (hp : p.Prime) (hN : Nat.card N = p)
    (hs : Squarefree B.index) (havoid : ¬ N ≤ B)
    [Fintype {K : Subgroup E // B ≤ K}]
    [Fintype {J : Subgroup (E ⧸ N) // B.map (QuotientGroup.mk' N) ≤ J}]
    (comparison : HasAllMarkedRankComparisons (B.map (QuotientGroup.mk' N))) :
    HasAllMarkedRankComparisons B := by
  let : Fact p.Prime := ⟨hp⟩
  let S := primeCyclicQuotientExtension N hp hN
  obtain ⟨hd, hs', hc⟩ := squarefree_primeCyclicQuotient B N hp hN hs havoid
  let : Fintype {J : Subgroup (E ⧸ N) // B.map S.rightHom ≤ J} := by
    change Fintype {J : Subgroup (E ⧸ N) // B.map (QuotientGroup.mk' N) ≤ J}
    infer_instance
  have hk : S.rightHom.ker = N := QuotientGroup.ker_mk' N
  exact lift_all_marked_avoided_prime_layer S B (hk.symm ▸ hd) hs' hc comparison

/-- A nontrivial finite solvable group has a minimal normal layer of
prime-power order. -/
theorem exists_minimal_normal_prime_power (G : Type*) [Group G] [Finite G]
    [Group.IsSolvable G] [Nontrivial G] :
    ∃ (N : Subgroup G) (_ : N.Normal), N ≠ ⊥ ∧
      (∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N) ∧
      ∃ (p a : ℕ), p.Prime ∧ Nat.card N = p ^ a := by
  classical
  have hex : ∃ n : ℕ, ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ Nat.card N = n :=
    ⟨_, ⊤, inferInstance, top_ne_bot, rfl⟩
  obtain ⟨N, hN, hn, hsize⟩ := Nat.find_spec hex
  let : N.Normal := hN
  have hmin (M : Subgroup G) (hm : M.Normal) (hMN : M ≤ N) : M = ⊥ ∨ M = N := by
    by_cases h : M = ⊥
    · exact Or.inl h
    · exact Or.inr (Subgroup.eq_of_le_of_card_ge hMN
        (hsize ▸ Nat.find_min' hex ⟨M, hm, h, rfl⟩))
  have hcomm : IsMulCommutative N := by
    apply Subgroup.commutator_self_eq_bot_iff.mp
    have hc := Group.IsSolvable.commutator_lt_of_ne_bot hn
    exact (hmin ⁅N, N⁆ inferInstance hc.le).resolve_right (ne_of_lt hc)
  let : IsMulCommutative N := hcomm
  have hcard : Nat.card N ≠ 1 := fun h => hn (Subgroup.card_eq_one.mp h)
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hcard
  let : Fact p.Prime := ⟨hp⟩
  let P : Sylow p N := default
  let M := (P : Subgroup N).map N.subtype
  let : (P : Subgroup N).Characteristic := P.characteristic_of_normal inferInstance
  have hMN : M ≤ N := by
    rintro x ⟨y, _, rfl⟩
    exact y.property
  have hMcard : Nat.card M = Nat.card (P : Subgroup N) := by
    exact (Nat.card_congr ((P : Subgroup N).equivMapOfInjective N.subtype N.subtype_injective)).symm
  have hpP : p ∣ Nat.card (P : Subgroup N) := by
    have h : p ∣ Nat.card (P : Subgroup N) * (P : Subgroup N).index :=
      (P : Subgroup N).card_mul_index.symm ▸ hd
    exact (hp.dvd_mul.mp h).resolve_right P.not_dvd_index
  have hMe : M = N := by
    refine (hmin M inferInstance hMN).resolve_left ?_
    intro h
    rw [← hMcard, h, Subgroup.card_bot] at hpP
    exact hp.ne_one (Nat.dvd_one.mp hpP)
  obtain ⟨a, ha⟩ := P.isPGroup'.exists_card_eq
  exact ⟨N, hN, hn, hmin, p, a, hp, hMe ▸ hMcard.trans ha⟩

/-- Every squarefree interval of a finite solvable group has a weighted
comparison retaining its bottom-trivial prime characters. -/
theorem all_marked_comparisons_solvable_squarefree {G : Type} [Group G] [Finite G]
    [Group.IsSolvable G] (H : Subgroup G) [Fintype {K : Subgroup G // H ≤ K}]
    (hs : Squarefree H.index) : HasAllMarkedRankComparisons H := by
  classical
  suffices hall : ∀ (n : ℕ) (E : Type) [Group E] [Finite E] [Group.IsSolvable E]
      (B : Subgroup E) [Fintype {K : Subgroup E // B ≤ K}],
      Nat.card E = n → Squarefree B.index → HasAllMarkedRankComparisons B from
    hall (Nat.card G) G H rfl hs
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E _ _ _ B _ hn hs
    rcases subsingleton_or_nontrivial E with hsub | hnontriv
    · have hB : B = ⊤ := top_unique fun g _ => by
        rw [hsub.elim g 1]
        exact B.one_mem
      let : B.Normal := hB.symm ▸ (inferInstance : (⊤ : Subgroup E).Normal)
      exact all_marked_comparisons_normal B
    · let : Nontrivial E := hnontriv
      obtain ⟨N, _, hN, hmin, p, a, hp, hsize⟩ := exists_minimal_normal_prime_power E
      have qcomp (L : Subgroup E) [L.Normal] (hL : L ≠ ⊥)
          [Fintype {J : Subgroup (E ⧸ L) // B.map (QuotientGroup.mk' L) ≤ J}] :
          HasAllMarkedRankComparisons (B.map (QuotientGroup.mk' L)) := by
        have hlt : Nat.card (E ⧸ L) < n := by
          rw [← Subgroup.index_eq_card, ← hn, ← L.card_mul_index]
          exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero L.index_ne_zero_of_finite)
            ((Subgroup.one_lt_card_iff_ne_bot L).mpr hL)
        exact ih (Nat.card (E ⧸ L)) hlt (E ⧸ L) _ rfl
          (Squarefree.squarefree_of_dvd (B.index_map_dvd (QuotientGroup.mk'_surjective L)) hs)
      let : Fintype {J : Subgroup (E ⧸ N) // B.map (QuotientGroup.mk' N) ≤ J} :=
        Fintype.ofFinite _
      by_cases hNB : N ≤ B
      · exact lift_all_marked_quotient_of_le B N hNB (qcomp N hN)
      · by_cases hBN : (B ⊓ N).Normal
        · by_cases he : B ⊓ N = ⊥
          · have hpN := squarefree_layer_relIndex B N hp hsize hs hNB
            rw [← Subgroup.inf_relIndex_right B N, he, Subgroup.relIndex_bot_left] at hpN
            exact lift_all_marked_normal_prime B N hp hpN hs hNB (qcomp N hN)
          · let : (B ⊓ N).Normal := hBN
            let : Fintype {J : Subgroup (E ⧸ (B ⊓ N : Subgroup E)) //
                B.map (QuotientGroup.mk' (B ⊓ N)) ≤ J} := Fintype.ofFinite _
            exact lift_all_marked_quotient_of_le B (B ⊓ N) inf_le_left (qcomp (B ⊓ N) he)
        · let T := Subgroup.normalizer ((B ⊓ N : Subgroup E) : Set E)
          let : Fintype {L : Subgroup T // B.subgroupOf T ≤ L} := Fintype.ofFinite _
          have hT : T ≠ ⊤ := fun he => hBN (Subgroup.normalizer_eq_top_iff.mp he)
          have hBT : B ≤ T := by
            apply Subgroup.le_normalizer_iff.mpr
            intro b hb x hx
            exact ⟨B.mul_mem (B.mul_mem hb hx.1) (B.inv_mem hb),
              (inferInstance : N.Normal).conj_mem x hx.2 b⟩
          have hlt : Nat.card T < n := by
            rw [← hn, ← T.card_mul_index]
            exact lt_mul_of_one_lt_right Nat.card_pos (T.one_lt_index_of_ne_top hT)
          exact lift_all_marked_nonnormal_intersection B N hp hsize hmin hs hBN (qcomp N hN)
            (ih (Nat.card T) hlt T (B.subgroupOf T) rfl
              (Squarefree.squarefree_of_dvd
                (Subgroup.relIndex_dvd_index_of_le hBT) hs))

/-- The subgroup-count comparison in MO 242299 holds for every squarefree
index in a finite solvable group. -/
theorem solvable_squarefree_interval_comparison {G : Type} [Group G] [Finite G]
    [Group.IsSolvable G] (H : Subgroup G) (hs : Squarefree H.index) :
    ∃ (Q : Type) (_ : Group Q), Nat.card Q = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Q) := by
  classical
  let : Fintype {K : Subgroup G // H ≤ K} := Fintype.ofFinite _
  obtain ⟨Q, _, _, hsize, _, hcount⟩ :=
    all_marked_comparisons_solvable_squarefree H hs (fun _ => 1)
      (fun _ _ _ => le_rfl) (fun _ _ _ => rfl)
  refine ⟨Q, inferInstance, hsize, ?_⟩
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
    Nat.card_eq_fintype_card, Nat.cast_id] using hcount

end LeftToSolve.MO242299Squarefree

namespace OMA.R_mo_242299_R3_H1_R1

/-- The remaining solvable nonsquarefree intervals with at most two index primes. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
    Group.IsSolvable G →
    (¬ H.Normal ∧
      (∀ p a : ℕ, p.Prime → H.index ≠ p ^ a) ∧
      (∀ P : Subgroup G, (∀ g : G, ∃ x ∈ P, ∃ h ∈ H, x * h = g) → P = ⊤)) →
    ¬ Squarefree H.index →
    H.index.primeFactors.card ≤ 2 →
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Γ)

/-- The remaining solvable nonsquarefree intervals with at least three index primes. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
    Group.IsSolvable G →
    (¬ H.Normal ∧
      (∀ p a : ℕ, p.Prime → H.index ≠ p ^ a) ∧
      (∀ P : Subgroup G, (∀ g : G, ∃ x ∈ P, ∃ h ∈ H, x * h = g) → P = ⊤)) →
    ¬ Squarefree H.index →
    2 < H.index.primeFactors.card →
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Γ)

theorem main : H1 → H2 → OMA.R_mo_242299_R3.H1 := by
  intro small large G _ _ H hsolvable hremaining
  by_cases hs : Squarefree H.index
  · let : Group.IsSolvable G := hsolvable
    exact LeftToSolve.MO242299Squarefree.solvable_squarefree_interval_comparison H hs
  · by_cases hp : H.index.primeFactors.card ≤ 2
    · exact small G H hsolvable hremaining hs hp
    · exact large G H hsolvable hremaining hs (Nat.lt_of_not_ge hp)

end OMA.R_mo_242299_R3_H1_R1
