import OMAStatements.S_mo_242299

/-! This reduction removes normal bottoms, prime-power indices, and actions admitting
proper transitive subgroups. The two remaining cases are split by solvability. -/

namespace LeftToSolve.MO242299

open scoped Pointwise

/-- A normal bottom gives the comparison group of the required order. -/
theorem normal_bottom {G : Type} [Group G] (H : Subgroup G) [H.Normal] :
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Γ) := by
  refine ⟨G ⧸ H, inferInstance, rfl, ?_⟩
  exact le_of_eq (Nat.card_congr (QuotientGroup.comapMk'OrderIso H).symm.toEquiv)

/-- Intersecting with a transitive subgroup injects the interval into its own interval. -/
theorem restrict_injective {G : Type*} [Group G] (H P : Subgroup G)
    (hPH : ∀ g : G, ∃ p ∈ P, ∃ h ∈ H, p * h = g) :
    Function.Injective
      (fun K : {K : Subgroup G // H ≤ K} =>
        (⟨K.val.subgroupOf P, Subgroup.subgroupOf_mono P K.property⟩ :
          {J : Subgroup P // H.subgroupOf P ≤ J})) := by
  intro K L heq
  have heq' : K.val.subgroupOf P = L.val.subgroupOf P := congrArg Subtype.val heq
  apply Subtype.ext
  apply le_antisymm
  · intro g hg
    obtain ⟨p, hp, h, hh, rfl⟩ := hPH g
    have hpk : (⟨p, hp⟩ : P) ∈ K.val.subgroupOf P := by
      change p ∈ K.val
      simpa using K.val.mul_mem hg (K.val.inv_mem (K.property hh))
    rw [heq'] at hpk
    exact L.val.mul_mem hpk (L.property hh)
  · intro g hg
    obtain ⟨p, hp, h, hh, rfl⟩ := hPH g
    have hpl : (⟨p, hp⟩ : P) ∈ L.val.subgroupOf P := by
      change p ∈ L.val
      simpa using L.val.mul_mem hg (L.val.inv_mem (L.property hh))
    rw [← heq'] at hpl
    exact K.val.mul_mem hpl (K.property hh)

private def cosetEmbedding {G : Type*} [Group G] (H K : Subgroup G) :
    (K ⧸ H.subgroupOf K) ↪ G ⧸ H where
  toFun := Quotient.map' (fun k : K => (k : G)) (by
    intro x y h
    rw [QuotientGroup.leftRel_apply] at h ⊢
    exact h)
  inj' := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro u v huv
    have hr : QuotientGroup.leftRel H (u : G) (v : G) := Quotient.exact huv
    apply Quotient.sound
    change QuotientGroup.leftRel (H.subgroupOf K) u v
    rw [QuotientGroup.leftRel_apply] at hr ⊢
    exact hr

/-- The transitive subgroup has the same coset index as the original interval. -/
theorem restrict_index {G : Type*} [Group G] (H P : Subgroup G)
    (hPH : ∀ g : G, ∃ p ∈ P, ∃ h ∈ H, p * h = g) :
    (H.subgroupOf P).index = H.index := by
  let f := cosetEmbedding H P
  have hf : Function.Surjective f := by
    intro a
    refine Quotient.inductionOn a ?_
    intro g
    obtain ⟨p, hp, h, hh, rfl⟩ := hPH g
    refine ⟨QuotientGroup.mk (⟨p, hp⟩ : P), Quotient.sound ?_⟩
    have hx : QuotientGroup.leftRel H p (p * h) := by
      simpa [QuotientGroup.leftRel_apply] using hh
    exact hx
  exact Nat.card_congr (Equiv.ofBijective f ⟨f.injective, hf⟩)

/-- Restriction to a transitive subgroup preserves each overgroup's relative index. -/
theorem restrict_relIndex {G : Type*} [Group G] {H P K : Subgroup G} (hHK : H ≤ K)
    (hPH : ∀ g : G, ∃ p ∈ P, ∃ h ∈ H, p * h = g) :
    (H.subgroupOf P).relIndex (K.subgroupOf P) = H.relIndex K := by
  change (H.comap P.subtype).relIndex (K.subgroupOf P) = H.relIndex K
  rw [Subgroup.relIndex_comap]
  have hmap : (K.subgroupOf P).map P.subtype = P ⊓ K := by
    ext x
    constructor
    · rintro ⟨p, hpk, rfl⟩
      exact ⟨p.property, hpk⟩
    · rintro ⟨hxp, hxk⟩
      exact ⟨⟨x, hxp⟩, hxk, rfl⟩
  rw [hmap, ← Subgroup.relIndex_subgroupOf (H := H) (show P ⊓ K ≤ K from inf_le_right),
    Subgroup.inf_subgroupOf_right]
  exact restrict_index (H.subgroupOf K) (P.subgroupOf K) (by
    intro g
    obtain ⟨p, hp, h, hh, he⟩ := hPH (g : G)
    have hpk : p ∈ K := by
      have hm := K.mul_mem g.property (K.inv_mem (hHK hh))
      simpa [← he] using hm
    exact ⟨⟨p, hpk⟩, hp, ⟨h, hHK hh⟩, hh, Subtype.ext he⟩)

/-- Subgroups of coprime indices give a factorization of the ambient group. -/
theorem factor_of_coprime_index {G : Type*} [Group G] [Finite G] (H K : Subgroup G)
    (coprime : Nat.Coprime H.index K.index) :
    ∀ g : G, ∃ x ∈ K, ∃ h ∈ H, x * h = g := by
  classical
  have hdvd : H.index ∣ H.relIndex K * K.index := by
    rw [← Subgroup.inf_relIndex_right, Subgroup.relIndex_mul_index inf_le_right,
      ← Subgroup.relIndex_mul_index (show H ⊓ K ≤ H from inf_le_left)]
    exact dvd_mul_left _ _
  have hdiv : H.index ∣ H.relIndex K := coprime.dvd_of_dvd_mul_right hdvd
  let f := cosetEmbedding H K
  have hle : H.relIndex K ≤ H.index := Nat.card_le_card_of_injective f f.injective
  have hpos : 0 < H.relIndex K := Nat.card_pos
  have heq : H.relIndex K = H.index := le_antisymm hle (Nat.le_of_dvd hpos hdiv)
  let : Fintype (K ⧸ H.subgroupOf K) := Fintype.ofFinite _
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  have hcard : Fintype.card (K ⧸ H.subgroupOf K) = Fintype.card (G ⧸ H) := by
    change Nat.card (K ⧸ H.subgroupOf K) = Nat.card (G ⧸ H) at heq
    simpa only [Nat.card_eq_fintype_card] using heq
  have hsurj := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hcard⟩).surjective
  intro g
  obtain ⟨q, hq⟩ := hsurj (QuotientGroup.mk g)
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
  have hk : QuotientGroup.leftRel H (k : G) g := Quotient.exact hq
  rw [QuotientGroup.leftRel_apply] at hk
  exact ⟨k, k.property, (k : G)⁻¹ * g, hk, by simp⟩

/-- At prime-power index, any Sylow subgroup for the corresponding prime is transitive. -/
theorem sylow_transitive {G : Type*} [Group G] [Finite G] {p a : ℕ} [Fact p.Prime]
    (H : Subgroup G) (hindex : H.index = p ^ a) (P : Sylow p G) :
    ∀ g : G, ∃ x ∈ (P : Subgroup G), ∃ h ∈ H, x * h = g := by
  apply factor_of_coprime_index
  rw [hindex]
  exact ((Fact.out : p.Prime).coprime_pow_of_not_dvd P.not_dvd_index).symm

/-- A comparison for a transitive subgroup is a comparison for the original group. -/
theorem lift_comparison {G : Type} [Group G] [Finite G] (H P : Subgroup G)
    (hPH : ∀ g : G, ∃ p ∈ P, ∃ h ∈ H, p * h = g)
    (comparison : ∃ (Γ : Type) (_ : Group Γ),
      Nat.card Γ = (H.subgroupOf P).index ∧
        Nat.card {J : Subgroup P // H.subgroupOf P ≤ J} ≤ Nat.card (Subgroup Γ)) :
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Γ) := by
  obtain ⟨Γ, hΓ, hcard, hsub⟩ := comparison
  exact ⟨Γ, hΓ, hcard.trans (restrict_index H P hPH),
    (Nat.card_le_card_of_injective _ (restrict_injective H P hPH)).trans hsub⟩

private theorem card_option_eq {α : Type*} [Finite α] :
    Nat.card (Option α) = Nat.card α + 1 := by
  classical
  let : Fintype α := Fintype.ofFinite _
  simp [Nat.card_eq_fintype_card]

private theorem relIndex_sup_normal {G : Type*} [Group G] (K N : Subgroup G) [N.Normal] :
    K.relIndex (K ⊔ N) = K.relIndex N := by
  rw [← Subgroup.relIndex_subgroupOf (H := K) (show N ≤ K ⊔ N from le_sup_right)]
  symm
  exact restrict_index (K.subgroupOf (K ⊔ N)) (N.subgroupOf (K ⊔ N)) (by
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

open Classical in
/-- A prime-order layer contributes either one or \(p\) to the kernel index. -/
theorem prime_kernel_factor {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (N K : Subgroup G) (hN : Nat.card N = p) :
    K.relIndex N = if N ≤ K then 1 else p := by
  classical
  by_cases h : N ≤ K
  · rw [if_pos h]
    exact Subgroup.relIndex_eq_one.mpr h
  · rw [if_neg h]
    have hd := Subgroup.relIndex_dvd_card K N
    rw [hN] at hd
    exact ((Nat.dvd_prime hp).mp hd).resolve_left (fun h1 => h (Subgroup.relIndex_eq_one.mp h1))

/-- At a prime kernel avoided by the bottom, the relative index drops by that prime
exactly on overgroups containing the kernel. -/
theorem prime_quotient_relIndex {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (N : Subgroup G) [N.Normal] (hN : Nat.card N = p)
    {H K : Subgroup G} (hHK : H ≤ K) (hH : ¬ N ≤ H) :
    (N ≤ K →
      (H.map (QuotientGroup.mk' N)).relIndex (K.map (QuotientGroup.mk' N)) * p =
        H.relIndex K) ∧
    (¬ N ≤ K →
      (H.map (QuotientGroup.mk' N)).relIndex (K.map (QuotientGroup.mk' N)) =
        H.relIndex K) := by
  classical
  have he := quotient_relIndex_mul N hHK
  rw [prime_kernel_factor hp N H hN, if_neg hH, prime_kernel_factor hp N K hN] at he
  constructor
  · intro hK
    simpa [if_pos hK] using he
  · intro hK
    rw [if_neg hK] at he
    exact Nat.eq_of_mul_eq_mul_right hp.pos he

/-- A normal subgroup contained in the bottom can be factored out of the comparison. -/
theorem lift_quotient_comparison {G : Type} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] (hNH : N ≤ H)
    (comparison : ∃ (Γ : Type) (_ : Group Γ),
      Nat.card Γ = (H.map (QuotientGroup.mk' N)).index ∧
        Nat.card {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J} ≤
          Nat.card (Subgroup Γ)) :
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Γ) := by
  obtain ⟨Γ, hΓ, hcard, hsub⟩ := comparison
  have hi : (H.map (QuotientGroup.mk' N)).index = H.index := by
    exact H.index_map_eq (QuotientGroup.mk'_surjective N)
      (by simpa using hNH)
  let f (K : {K : Subgroup G // H ≤ K}) :
      {J : Subgroup (G ⧸ N) // H.map (QuotientGroup.mk' N) ≤ J} :=
    ⟨K.val.map (QuotientGroup.mk' N), Subgroup.map_mono K.property⟩
  have hf : Function.Injective f := by
    intro K L he
    have hm : K.val.map (QuotientGroup.mk' N) = L.val.map (QuotientGroup.mk' N) :=
      congrArg Subtype.val he
    have hc := congrArg (Subgroup.comap (QuotientGroup.mk' N)) hm
    apply Subtype.ext
    simpa [sup_eq_right.mpr (hNH.trans K.property), sup_eq_right.mpr (hNH.trans L.property)]
      using hc
  exact ⟨Γ, hΓ, hcard.trans hi, (Nat.card_le_card_of_injective f hf).trans hsub⟩


/-- The nontrivial finite \(p\)-group reduction supplies a central layer of order \(p\). -/
theorem exists_central_prime_layer {G : Type*} [Group G] [Finite G] [Nontrivial G]
    {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) :
    ∃ N : Subgroup G, N ≤ Subgroup.center G ∧ Nat.card N = p := by
  let : Nontrivial (Subgroup.center G) := hG.center_nontrivial
  have hc : IsPGroup p (Subgroup.center G) := hG.to_subgroup _
  obtain ⟨n, hn, hcard⟩ := hc.nontrivial_iff_card.mp inferInstance
  have hdvd : p ∣ Nat.card (Subgroup.center G) := by
    rw [hcard]
    exact dvd_pow_self p (Nat.ne_of_gt hn)
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hdvd
  let g : G := z
  have hg : orderOf g = p := by
    exact (Subgroup.orderOf_coe z).trans hz
  exact ⟨Subgroup.zpowers g, Subgroup.zpowers_le.mpr z.property,
    (Nat.card_zpowers g).trans hg⟩


/-- An index-\(p^n\) subgroup needs at most \(n\) additional generators. -/
theorem exists_relative_generators {G : Type*} [Group G] [Finite G]
    {p n : ℕ} (hp : p.Prime) (B : Subgroup G) (hi : B.index = p ^ n) :
    ∃ S : Finset G, S.card ≤ n ∧ B ⊔ Subgroup.closure (S : Set G) = ⊤ := by
  classical
  induction n using Nat.strong_induction_on generalizing B with
  | h n ih =>
    by_cases hB : B = ⊤
    · exact ⟨∅, by simp, by simp [hB]⟩
    have hex : ∃ g : G, g ∉ B := by
      by_contra! h
      exact hB (top_unique fun g _ => h g)
    obtain ⟨g, hg⟩ := hex
    let L := B ⊔ Subgroup.closure ({g} : Set G)
    have hBL : B < L := by
      refine lt_of_le_of_ne le_sup_left ?_
      intro he
      have hm : g ∈ L := (show Subgroup.closure ({g} : Set G) ≤ L from le_sup_right)
        (Subgroup.subset_closure (Set.mem_singleton g))
      exact hg ((congrArg (fun K : Subgroup G => g ∈ K) he).mpr hm)
    have hdiv := Subgroup.index_dvd_of_le hBL.le
    rw [hi] at hdiv
    obtain ⟨k, hkn, hk⟩ := (Nat.dvd_prime_pow hp).mp hdiv
    have hlt : k < n := by
      have h := Subgroup.index_strictAnti hBL
      rw [hk, hi] at h
      exact lt_of_not_ge (fun hge => (not_lt_of_ge (Nat.pow_le_pow_right hp.pos hge)) h)
    obtain ⟨S, hSc, hS⟩ := ih k hlt L hk
    refine ⟨insert g S, (Finset.card_insert_le g S).trans (by omega), ?_⟩
    rw [Finset.coe_insert, Set.insert_eq, Subgroup.closure_union, ← sup_assoc]
    exact hS

/-- Homomorphisms trivial on an index-\(p^n\) subgroup number at most \(|A|^n\). -/
theorem relative_hom_card_bound {G A : Type*} [Group G] [Group A] [Finite G] [Finite A]
    {p n : ℕ} (hp : p.Prime) (B : Subgroup G) (hi : B.index = p ^ n) :
    Nat.card {f : G →* A // ∀ g ∈ B, f g = 1} ≤ Nat.card A ^ n := by
  classical
  obtain ⟨S, hSc, hS⟩ := exists_relative_generators hp B hi
  let f (φ : {f : G →* A // ∀ g ∈ B, f g = 1}) (s : S) := φ.val s.val
  have hf : Function.Injective f := by
    intro φ ψ he
    apply Subtype.ext
    have hB : B ≤ φ.val.eqLocus ψ.val := by
      intro g hg
      exact (φ.property g hg).trans (ψ.property g hg).symm
    have hcl : Subgroup.closure (S : Set G) ≤ φ.val.eqLocus ψ.val := by
      rw [Subgroup.closure_le]
      intro s hs
      exact congrFun he (⟨s, hs⟩ : S)
    apply MonoidHom.eq_of_eqOn_top
    show (⊤ : Subgroup G) ≤ φ.val.eqLocus ψ.val
    rw [← hS]
    exact sup_le hB hcl
  have he := Nat.card_le_card_of_injective f hf
  let : Fintype A := Fintype.ofFinite _
  have hcard : Nat.card (S → A) = Nat.card A ^ S.card := by
    simp [Nat.card_eq_fintype_card]
  rw [hcard] at he
  exact he.trans (Nat.pow_le_pow_right Nat.card_pos hSc)


/-- In a split central layer, a subgroup bijective over the quotient is the graph
of a homomorphism, and containing the bottom makes the homomorphism relative. -/
theorem split_complement_card_bound {G A : Type*} [Group G] [Group A] [Finite G] [Finite A]
    {p n : ℕ} (hp : p.Prime) (B : Subgroup G) (hi : B.index = p ^ n) :
    Nat.card {K : Subgroup (G × A) //
      Function.Bijective (Prod.fst ∘ K.subtype) ∧ ∀ g ∈ B, (g, 1) ∈ K} ≤
      Nat.card A ^ n := by
  classical
  let Source := {K : Subgroup (G × A) //
    Function.Bijective (Prod.fst ∘ K.subtype) ∧ ∀ g ∈ B, (g, 1) ∈ K}
  have graph (K : Source) : ∃ f : G →* A, K.val = f.graph :=
    Subgroup.exists_eq_graph K.property.1
  let φ (K : Source) := (graph K).choose
  have hφ (K : Source) : K.val = (φ K).graph := (graph K).choose_spec
  let f (K : Source) : {f : G →* A // ∀ g ∈ B, f g = 1} :=
    ⟨φ K, fun g hg => by
      have hm := K.property.2 g hg
      rw [hφ K] at hm
      exact MonoidHom.mem_graph.mp hm⟩
  have hf : Function.Injective f := by
    intro K L he
    have hm : φ K = φ L := congrArg Subtype.val he
    exact Subtype.ext ((hφ K).trans ((congrArg MonoidHom.graph hm).trans (hφ L).symm))
  let : Finite (G →* A) := Finite.of_injective (fun φ : G →* A => (φ : G → A))
    DFunLike.coe_injective
  exact (Nat.card_le_card_of_injective f hf).trans (relative_hom_card_bound hp B hi)


private noncomputable def centralComplementEquiv {G : Type*} [Group G]
    {N C : Subgroup G} (hN : N ≤ Subgroup.center G) (hC : C.IsComplement' N) :
    C × N ≃* G := by
  let f : C × N →* G :=
    { toFun := fun x => (x.1 : G) * (x.2 : G)
      map_one' := by simp
      map_mul' := by
        intro x y
        change ((x.1 : G) * (y.1 : G)) * ((x.2 : G) * (y.2 : G)) =
          ((x.1 : G) * (x.2 : G)) * ((y.1 : G) * (y.2 : G))
        have hc := (Subgroup.mem_center_iff.mp (hN x.2.property)) (y.1 : G)
        calc
          _ = (x.1 : G) * (((y.1 : G) * (x.2 : G)) * (y.2 : G)) := by
            simp only [mul_assoc]
          _ = _ := by rw [hc]; simp only [mul_assoc] }
  exact MulEquiv.ofBijective f hC

private theorem centralComplementEquiv_apply {G : Type*} [Group G]
    {N C : Subgroup G} (hN : N ≤ Subgroup.center G) (hC : C.IsComplement' N)
    (x : C × N) :
    centralComplementEquiv hN hC x = (x.1 : G) * (x.2 : G) := rfl

/-- A reference complement to a central subgroup makes every complement over
the same bottom a graph in one common split model. -/
theorem central_complement_card_bound {G : Type*} [Group G] [Finite G]
    {N C B : Subgroup G} (hN : N ≤ Subgroup.center G) (hC : C.IsComplement' N)
    {p n : ℕ} (hp : p.Prime) (hi : B.relIndex C = p ^ n) :
    Nat.card {K : Subgroup G // K.IsComplement' N ∧ B ≤ K} ≤ Nat.card N ^ n := by
  classical
  let e := centralComplementEquiv hN hC
  have he (x : C × N) : e x = (x.1 : G) * (x.2 : G) :=
    centralComplementEquiv_apply hN hC x
  have hright (z : N) : e.symm z = (1, z) := by
    apply e.injective
    rw [e.apply_symm_apply, he]
    simp
  have hleft (c : C) : e (c, 1) = c := by simp [he]
  let Source := {K : Subgroup G // K.IsComplement' N ∧ B ≤ K}
  let toSplit (K : Source) : Subgroup (C × N) := K.val.map e.symm.toMonoidHom
  have hbij (K : Source) : Function.Bijective (Prod.fst ∘ (toSplit K).subtype) := by
    constructor
    · intro u v huv
      have hu : e u.val ∈ K.val := by
        obtain ⟨k, hk, hku⟩ := u.property
        have hku' : e.symm k = u.val := hku
        rwa [← hku', e.apply_symm_apply]
      have hv : e v.val ∈ K.val := by
        obtain ⟨k, hk, hkv⟩ := v.property
        have hkv' : e.symm k = v.val := hkv
        rwa [← hkv', e.apply_symm_apply]
      let z : N := v.val.2⁻¹ * u.val.2
      have huv' : u.val.1 = v.val.1 := huv
      have hz : v.val * (1, z) = u.val := by
        apply Prod.ext
        · simpa using huv'.symm
        · simp [z]
      have hz' : e v.val * (z : G) = e u.val := by
        calc
          _ = e (v.val * (1, z)) := by
            rw [map_mul, he (1, z)]
            simp
          _ = _ := congrArg e hz
      have hpair := K.property.1.injective
        (a₁ := ((⟨e v.val, hv⟩ : K.val), z))
        (a₂ := ((⟨e u.val, hu⟩ : K.val), 1)) (by simpa using hz')
      have hzu : z = 1 := congrArg Prod.snd hpair
      have hone : (1, (1 : N)) = (1 : C × N) := rfl
      rw [hzu, hone, mul_one] at hz
      exact Subtype.ext hz.symm
    · intro c
      obtain ⟨⟨k, z⟩, hkz⟩ := K.property.1.surjective (c : G)
      have hkz' : (k : G) * (z : G) = (c : G) := hkz
      refine ⟨⟨e.symm k, ⟨k, k.property, rfl⟩⟩, ?_⟩
      change (e.symm (k : G)).1 = c
      have h := congrArg (fun g : G => (e.symm g).1) hkz'
      simpa [map_mul, hright, ← hleft c] using h
  have hbottom (K : Source) : ∀ c ∈ B.subgroupOf C, (c, 1) ∈ toSplit K := by
    intro c hc
    refine ⟨c, K.property.2 hc, ?_⟩
    change e.symm (c : G) = (c, 1)
    rw [← hleft c, e.symm_apply_apply]
  let f (K : Source) : {L : Subgroup (C × N) //
      Function.Bijective (Prod.fst ∘ L.subtype) ∧ ∀ g ∈ B.subgroupOf C, (g, 1) ∈ L} :=
    ⟨toSplit K, hbij K, hbottom K⟩
  have hf : Function.Injective f := by
    intro K L heq
    have hm : K.val.map e.symm.toMonoidHom = L.val.map e.symm.toMonoidHom :=
      congrArg Subtype.val heq
    exact Subtype.ext (Subgroup.map_injective e.symm.injective hm)
  exact (Nat.card_le_card_of_injective f hf).trans
    (split_complement_card_bound hp (B.subgroupOf C) hi)


/-- The subgroups in a fixed central quotient fiber that avoid the kernel
are bounded by the relative homomorphism count. -/
theorem central_quotient_fiber_bound {G : Type*} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] (hN : N ≤ Subgroup.center G)
    (J : Subgroup (G ⧸ N)) {p n : ℕ} (hp : p.Prime)
    (hi : (H.map (QuotientGroup.mk' N)).relIndex J = p ^ n) :
    Nat.card {K : Subgroup G //
      H ≤ K ∧ K.map (QuotientGroup.mk' N) = J ∧ Disjoint K N} ≤ Nat.card N ^ n := by
  classical
  let Source := {K : Subgroup G //
    H ≤ K ∧ K.map (QuotientGroup.mk' N) = J ∧ Disjoint K N}
  change Nat.card Source ≤ _
  rcases isEmpty_or_nonempty Source with hE | hne
  · let : IsEmpty Source := hE
    simp
  let C := Classical.choice hne
  let L := J.comap (QuotientGroup.mk' N)
  have hNL : N ≤ L := QuotientGroup.le_comap_mk' N J
  have sup_eq (K : Source) : N ⊔ K.val = L := by
    change N ⊔ K.val = J.comap (QuotientGroup.mk' N)
    exact (QuotientGroup.comap_map_mk' N K.val).symm.trans
      (congrArg (Subgroup.comap (QuotientGroup.mk' N)) K.property.2.1)
  have leL (K : Source) : K.val ≤ L := by rw [← sup_eq K]; exact le_sup_right
  have hcenter : N.subgroupOf L ≤ Subgroup.center L := by
    intro z hz
    apply Subgroup.mem_center_iff.mpr
    intro x
    exact Subtype.ext ((Subgroup.mem_center_iff.mp (hN hz)) x.val)
  have hcomp (K : Source) : (K.val.subgroupOf L).IsComplement' (N.subgroupOf L) := by
    apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    · apply Subgroup.disjoint_def.mpr
      intro x hx hxN
      exact Subtype.ext (Subgroup.disjoint_def.mp K.property.2.2 hx hxN)
    · apply Set.eq_univ_of_forall
      intro x
      have hx : (x : G) ∈ K.val ⊔ N := by
        rw [sup_comm, sup_eq K]
        exact x.property
      obtain ⟨k, hk, z, hz, he⟩ := Subgroup.mem_sup_of_normal_right.mp hx
      exact ⟨⟨k, leL K hk⟩, hk, ⟨z, hNL hz⟩, hz, Subtype.ext he⟩
  have hrank {K : Subgroup G} (hK : Disjoint K N) : K.relIndex N = Nat.card N := by
    rw [← Subgroup.inf_relIndex_right, disjoint_iff.mp hK, Subgroup.relIndex_bot_left]
  have hCindex : (H.subgroupOf L).relIndex (C.val.subgroupOf L) = p ^ n := by
    rw [Subgroup.relIndex_subgroupOf (leL C)]
    have he := quotient_relIndex_mul N C.property.1
    rw [C.property.2.1, hi, hrank C.property.2.2,
      hrank (C.property.2.2.mono_left C.property.1)] at he
    exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos he).symm
  let f (K : Source) : {K : Subgroup L //
      K.IsComplement' (N.subgroupOf L) ∧ H.subgroupOf L ≤ K} :=
    ⟨K.val.subgroupOf L, hcomp K, Subgroup.subgroupOf_mono L K.property.1⟩
  have hf : Function.Injective f := by
    intro K M he
    have hm : K.val.subgroupOf L = M.val.subgroupOf L := congrArg Subtype.val he
    have hmap := congrArg (Subgroup.map L.subtype) hm
    rw [Subgroup.map_subgroupOf_eq_of_le (leL K),
      Subgroup.map_subgroupOf_eq_of_le (leL M)] at hmap
    exact Subtype.ext hmap
  have hbound := central_complement_card_bound hcenter (hcomp C) hp hCindex
  have hc : Nat.card (N.subgroupOf L) = Nat.card N :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNL).toEquiv
  exact (Nat.card_le_card_of_injective f hf).trans (hc ▸ hbound)


/-- The full fiber of a central kernel of order \(p\) has at most \(1+p^n\)
overgroups at projected relative index \(p^n\). -/
theorem central_prime_quotient_fiber_bound {G : Type*} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] (hN : N ≤ Subgroup.center G)
    (J : Subgroup (G ⧸ N)) {p n : ℕ} (hp : p.Prime) (hcard : Nat.card N = p)
    (hi : (H.map (QuotientGroup.mk' N)).relIndex J = p ^ n) :
    Nat.card {K : Subgroup G // H ≤ K ∧ K.map (QuotientGroup.mk' N) = J} ≤ p ^ n + 1 := by
  classical
  let Source := {K : Subgroup G // H ≤ K ∧ K.map (QuotientGroup.mk' N) = J}
  let Avoiding := {K : Subgroup G //
    H ≤ K ∧ K.map (QuotientGroup.mk' N) = J ∧ Disjoint K N}
  have disj (K : Subgroup G) (hk : ¬ N ≤ K) : Disjoint K N := by
    have hd := Subgroup.card_dvd_of_le (show K ⊓ N ≤ N from inf_le_right)
    rw [hcard] at hd
    obtain ho | he := (Nat.dvd_prime hp).mp hd
    · exact disjoint_iff.mpr (Subgroup.card_eq_one.mp ho)
    · have hNK : K ⊓ N = N := Subgroup.eq_of_le_of_card_ge inf_le_right (hcard.trans he.symm).le
      exact False.elim (hk (hNK ▸ inf_le_left))
  let f (K : Source) : Option Avoiding :=
    if hk : N ≤ K.val then none
    else some ⟨K.val, K.property.1, K.property.2, disj K.val hk⟩
  have hf : Function.Injective f := by
    intro K L he
    by_cases hK : N ≤ K.val <;> by_cases hL : N ≤ L.val
    · apply Subtype.ext
      have hm := congrArg (Subgroup.comap (QuotientGroup.mk' N))
        (K.property.2.trans L.property.2.symm)
      simpa [sup_eq_right.mpr hK, sup_eq_right.mpr hL] using hm
    · simp [f, hK, hL] at he
    · simp [f, hK, hL] at he
    · apply Subtype.ext
      simp [f, hK, hL] at he
      exact congrArg (fun K : Avoiding => K.val) he
  have hb : Nat.card Avoiding ≤ p ^ n := by
    simpa [hcard] using central_quotient_fiber_bound H N hN J hp hi
  have he := Nat.card_le_card_of_injective f hf
  rw [card_option_eq] at he
  exact he.trans (Nat.add_le_add_right hb 1)


private abbrev Subspaces (F V : Type*) [Semiring F] [AddCommMonoid V] [Module F V] (m : ℕ) :=
  {W : Submodule F V // Nat.card W = m}

private def graphSpace {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (W : Submodule F V) (f : W →ₗ[F] F) : Submodule F (V × F) :=
  (W.subtype.prod f).range

private theorem graphSpace_projection {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (W : Submodule F V) (f : W →ₗ[F] F) :
    (graphSpace W f).map (LinearMap.fst F V F) = W := by
  rw [graphSpace, ← LinearMap.range_comp, LinearMap.fst_prod]
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    exact w.property
  · intro hv
    exact ⟨⟨v, hv⟩, rfl⟩

private theorem graphSpace_card {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (W : Submodule F V) (f : W →ₗ[F] F) : Nat.card (graphSpace W f) = Nat.card W := by
  exact Nat.card_congr (LinearEquiv.ofInjective (W.subtype.prod f)
    (fun x y h => Subtype.ext (congrArg Prod.fst h))).toEquiv.symm

private theorem graphSpace_not_vertical {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] (W : Submodule F V) (f : W →ₗ[F] F) :
    ((0, 1) : V × F) ∉ graphSpace W f := by
  rintro ⟨w, hw⟩
  have hw0 : w = 0 := Subtype.ext (congrArg Prod.fst hw)
  have he := congrArg Prod.snd hw
  change f w = 1 at he
  rw [hw0, map_zero] at he
  exact zero_ne_one he

private theorem card_linear_functionals {p k : ℕ} [Fact p.Prime] {W : Type*}
    [AddCommGroup W] [Module (ZMod p) W] [Finite W] (hW : Nat.card W = p ^ k) :
    Nat.card (W →ₗ[ZMod p] ZMod p) = p ^ k := by
  classical
  let : Fintype W := Fintype.ofFinite _
  have hdim : Module.finrank (ZMod p) W = k := by
    have hc : Nat.card W = p ^ Module.finrank (ZMod p) W := by
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
    have he := hc.symm.trans hW
    exact (Nat.pow_right_injective (Fact.out : p.Prime).one_lt) he
  rw [← Nat.card_congr ((Module.finBasis (ZMod p) W).constr (ZMod p)).toEquiv]
  simp [Nat.card_eq_fintype_card, ZMod.card, hdim]

private def graphEmbedding {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (m : ℕ) :
    (Σ W : Subspaces F V m, W.val →ₗ[F] F) ↪ Subspaces F (V × F) m where
  toFun z := ⟨graphSpace z.1.val z.2, (graphSpace_card z.1.val z.2).trans z.1.property⟩
  inj' := by
    rintro ⟨W, f⟩ ⟨U, g⟩ h
    have he : graphSpace W.val f = graphSpace U.val g :=
      congrArg (fun z : Subspaces F (V × F) m => z.val) h
    have hWU : W = U := by
      apply Subtype.ext
      rw [← graphSpace_projection W.val f, ← graphSpace_projection U.val g, he]
    subst U
    congr 1
    ext x
    have hx : (x.val, f x) ∈ graphSpace W.val g := he ▸ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hx
    have hyx : y = x := Subtype.ext (congrArg Prod.fst hy)
    subst y
    exact (congrArg Prod.snd hy).symm

private def cylinderEmbedding {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (m q : ℕ) (hq : m * Nat.card F = q) : Subspaces F V m ↪ Subspaces F (V × F) q where
  toFun W := ⟨W.val.prod ⊤, by
    let e : (W.val.prod (⊤ : Submodule F F)) ≃ W.val × F :=
      { toFun := fun x => (⟨x.val.1, x.property.1⟩, x.val.2)
        invFun := fun x => ⟨(x.1.val, x.2), x.1.property, Submodule.mem_top⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_prod, W.property, hq]⟩
  inj' := by
    intro W U h
    have he : W.val.prod (⊤ : Submodule F F) = U.val.prod ⊤ :=
      congrArg (fun z : Subspaces F (V × F) q => z.val) h
    apply Subtype.ext
    rw [← Submodule.prod_map_fst W.val (⊤ : Submodule F F),
      ← Submodule.prod_map_fst U.val (⊤ : Submodule F F), he]

/-- Extending an elementary abelian group by one coordinate supplies \(p^{k+1}\)
graphs per subspace of rank \(k+1\), and one cylinder per subspace of rank \(k\). -/
theorem elementary_successor_rank_lower {p : ℕ} [Fact p.Prime] (k : ℕ)
    (V : Type*) [AddCommGroup V] [Module (ZMod p) V] [Finite V] :
    Nat.card (Subspaces (ZMod p) V (p ^ (k + 1))) * p ^ (k + 1) +
        Nat.card (Subspaces (ZMod p) V (p ^ k)) ≤
      Nat.card (Subspaces (ZMod p) (V × ZMod p) (p ^ (k + 1))) := by
  classical
  let F := ZMod p
  let G := Subspaces F V (p ^ (k + 1))
  let C := Subspaces F V (p ^ k)
  let Target := Subspaces F (V × F) (p ^ (k + 1))
  let graph : (Σ W : G, W.val →ₗ[F] F) ↪ Target := graphEmbedding (p ^ (k + 1))
  have hcard : Nat.card F = p := by simp [F, Nat.card_eq_fintype_card, ZMod.card]
  let cyl : C ↪ Target := cylinderEmbedding (p ^ k) (p ^ (k + 1)) (by rw [hcard, ← pow_succ])
  have hcyl (W : C) : ((cyl W).val : Submodule F (V × F)) = W.val.prod ⊤ := rfl
  let f : (Σ W : G, W.val →ₗ[F] F) ⊕ C → Target := Sum.elim graph cyl
  have hf : Function.Injective f := by
    rintro (g | w) (g' | w') he
    · exact congrArg Sum.inl (graph.injective he)
    · have h := congrArg (fun z : Target => z.val) he
      change graphSpace g.1.val g.2 = (cyl w').val at h
      rw [hcyl] at h
      exact (graphSpace_not_vertical g.1.val g.2
        (h.symm ▸ (show ((0, 1) : V × F) ∈ w'.val.prod ⊤ from
          ⟨w'.val.zero_mem, Submodule.mem_top⟩))).elim
    · have h := congrArg (fun z : Target => z.val) he.symm
      change graphSpace g'.1.val g'.2 = (cyl w).val at h
      rw [hcyl] at h
      exact (graphSpace_not_vertical g'.1.val g'.2
        (h.symm ▸ (show ((0, 1) : V × F) ∈ w.val.prod ⊤ from
          ⟨w.val.zero_mem, Submodule.mem_top⟩))).elim
    · exact congrArg Sum.inr (cyl.injective he)
  let : Fintype G := Fintype.ofFinite _
  let : ∀ W : G, Finite (W.val →ₗ[F] F) := fun W =>
    Finite.of_injective (fun φ : W.val →ₗ[F] F => (φ : W.val → F)) DFunLike.coe_injective
  have hs : Nat.card (Σ W : G, W.val →ₗ[F] F) = Nat.card G * p ^ (k + 1) := by
    have hW (W : G) : Nat.card (W.val →ₗ[F] F) = p ^ (k + 1) :=
      card_linear_functionals W.property
    rw [Nat.card_sigma]
    simp only [hW, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    rfl
  have hb := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sum, hs] at hb
  exact hb


private abbrev RelativeRank {G : Type*} [Group G] (H : Subgroup G) (m : ℕ) :=
  {K : Subgroup G // H ≤ K ∧ H.relIndex K = m}

private theorem finite_fiber_card_bound {α β : Type*} [Finite α] [Finite β]
    (f : α → β) (m : ℕ) (h : ∀ b, Nat.card {a // f a = b} ≤ m) :
    Nat.card α ≤ Nat.card β * m := by
  classical
  let : Fintype β := Fintype.ofFinite _
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  calc
    _ ≤ ∑ _ : β, m := Finset.sum_le_sum (fun b _ => h b)
    _ = _ := by simp [Nat.card_eq_fintype_card]

/-- At each positive rank the central quotient gives the same two-term upper
recurrence as the elementary abelian model's lower recurrence. -/
theorem central_successor_rank_upper {G : Type*} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] (hN : N ≤ Subgroup.center G) (hHN : ¬ N ≤ H)
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card N = p) (k : ℕ) :
    Nat.card (RelativeRank H (p ^ (k + 1))) ≤
      Nat.card (RelativeRank (H.map (QuotientGroup.mk' N)) (p ^ (k + 1))) * p ^ (k + 1) +
        Nat.card (RelativeRank (H.map (QuotientGroup.mk' N)) (p ^ k)) := by
  classical
  let A := RelativeRank H (p ^ (k + 1))
  let Avoid := {K : A // ¬ N ≤ K.val}
  let Contain := {K : A // N ≤ K.val}
  let High := RelativeRank (H.map (QuotientGroup.mk' N)) (p ^ (k + 1))
  let Low := RelativeRank (H.map (QuotientGroup.mk' N)) (p ^ k)
  let fa (K : Avoid) : High :=
    ⟨K.val.val.map (QuotientGroup.mk' N), Subgroup.map_mono K.val.property.1,
      ((prime_quotient_relIndex hp N hcard K.val.property.1 hHN).2 K.property).trans
        K.val.property.2⟩
  let fc (K : Contain) : Low :=
    ⟨K.val.val.map (QuotientGroup.mk' N), Subgroup.map_mono K.val.property.1, by
      have he := ((prime_quotient_relIndex hp N hcard K.val.property.1 hHN).1 K.property).trans
        K.val.property.2
      exact Nat.eq_of_mul_eq_mul_right hp.pos (he.trans (pow_succ p k))⟩
  have hc : Function.Injective fc := by
    intro K L he
    have hm := congrArg (fun J : Low => J.val) he
    have hr := congrArg (Subgroup.comap (QuotientGroup.mk' N)) hm
    change Subgroup.comap (QuotientGroup.mk' N) (K.val.val.map (QuotientGroup.mk' N)) =
      Subgroup.comap (QuotientGroup.mk' N) (L.val.val.map (QuotientGroup.mk' N)) at hr
    apply Subtype.ext
    apply Subtype.ext
    simpa [sup_eq_right.mpr K.property, sup_eq_right.mpr L.property] using hr
  have ha (J : High) : Nat.card {K // fa K = J} ≤ p ^ (k + 1) := by
    let T := {K : Subgroup G // H ≤ K ∧ K.map (QuotientGroup.mk' N) = J.val ∧ Disjoint K N}
    have hd (K : Avoid) : Disjoint K.val.val N := by
      have h := Subgroup.card_dvd_of_le (show K.val.val ⊓ N ≤ N from inf_le_right)
      rw [hcard] at h
      obtain ho | he := (Nat.dvd_prime hp).mp h
      · exact disjoint_iff.mpr (Subgroup.card_eq_one.mp ho)
      · have hNK : K.val.val ⊓ N = N :=
          Subgroup.eq_of_le_of_card_ge inf_le_right (hcard.trans he.symm).le
        exact False.elim (K.property (hNK.symm.le.trans inf_le_left))
    let g (K : {K // fa K = J}) : T :=
      ⟨K.val.val.val, K.val.val.property.1, congrArg (fun j : High => j.val) K.property,
        hd K.val⟩
    have hg : Function.Injective g := fun _ _ he =>
      Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z : T => z.val) he)))
    have hh := central_quotient_fiber_bound H N hN J.val hp J.property.2
    rw [hcard] at hh
    exact (Nat.card_le_card_of_injective g hg).trans hh
  have he : Nat.card A = Nat.card Avoid + Nat.card Contain := by
    rw [← Nat.card_congr (Equiv.sumCompl (fun K : A => ¬ N ≤ K.val)), Nat.card_sum]
    congr 1
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => not_not))
  rw [he]
  exact Nat.add_le_add (finite_fiber_card_bound fa _ ha) (Nat.card_le_card_of_injective fc hc)


/-- When the normal kernel lies below the bottom, each relative rank embeds
without change in the quotient. -/
theorem relative_rank_quotient_le {G : Type*} [Group G] [Finite G]
    (H N : Subgroup G) [N.Normal] (hNH : N ≤ H) (m : ℕ) :
    Nat.card (RelativeRank H m) ≤
      Nat.card (RelativeRank (H.map (QuotientGroup.mk' N)) m) := by
  let f (K : RelativeRank H m) : RelativeRank (H.map (QuotientGroup.mk' N)) m :=
    ⟨K.val.map (QuotientGroup.mk' N), Subgroup.map_mono K.property.1, by
      rw [Subgroup.relIndex_map_map, QuotientGroup.ker_mk', sup_eq_left.mpr hNH,
        sup_eq_left.mpr (hNH.trans K.property.1)]
      exact K.property.2⟩
  apply Nat.card_le_card_of_injective f
  intro K L he
  have hm := congrArg (fun J : RelativeRank (H.map (QuotientGroup.mk' N)) m => J.val) he
  have hc := congrArg (Subgroup.comap (QuotientGroup.mk' N)) hm
  change Subgroup.comap (QuotientGroup.mk' N) (K.val.map (QuotientGroup.mk' N)) =
    Subgroup.comap (QuotientGroup.mk' N) (L.val.map (QuotientGroup.mk' N)) at hc
  apply Subtype.ext
  simpa [sup_eq_right.mpr (hNH.trans K.property.1), sup_eq_right.mpr (hNH.trans L.property.1)]
    using hc


private theorem subspaces_le_of_equiv {F V W : Type*} [Field F]
    [AddCommGroup V] [AddCommGroup W] [Module F V] [Module F W] [Finite W]
    (e : V ≃ₗ[F] W) (m : ℕ) :
    Nat.card (Subspaces F V m) ≤ Nat.card (Subspaces F W m) := by
  let f (U : Subspaces F V m) : Subspaces F W m :=
    ⟨U.val.map e.toLinearMap, by
      have he := Nat.card_congr (LinearEquiv.ofInjective
        (e.toLinearMap.comp U.val.subtype) (e.injective.comp Subtype.coe_injective)).toEquiv
      rw [LinearMap.range_comp, Submodule.range_subtype] at he
      exact he.symm.trans U.property⟩
  apply Nat.card_le_card_of_injective f
  intro U T he
  apply Subtype.ext
  exact (Submodule.orderIsoMapComap e).injective (congrArg (fun Z : Subspaces F W m => Z.val) he)

private def splitCoordinates (F : Type*) [Field F] (a : ℕ) :
    (Fin (a + 1) → F) ≃ₗ[F] (Fin a → F) × F :=
  { Fin.succFunEquiv F a with map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

private theorem rank_zero_le {G F V : Type*} [Group G] [Field F] [AddCommGroup V]
    [Module F V] [Finite V] (H : Subgroup G) :
    Nat.card (RelativeRank H 1) ≤ Nat.card (Subspaces F V 1) := by
  have he (K : RelativeRank H 1) : K.val = H :=
    le_antisymm (Subgroup.relIndex_eq_one.mp K.property.2) K.property.1
  let z : Subspaces F V 1 := ⟨⊥, Nat.card_unique⟩
  exact Nat.card_le_card_of_injective (fun _ => z)
    (fun K L _ => Subtype.ext ((he K).trans (he L).symm))

universe u

/-- At each relative rank, an interval in a finite \(p\)-group is bounded by the
subspaces of that rank in an elementary abelian group of order equal to the index. -/
theorem pgroup_rank_comparison {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [Finite G] (hG : IsPGroup p G) (H : Subgroup G) {a : ℕ} (hi : H.index = p ^ a)
    (k : ℕ) :
    Nat.card (RelativeRank H (p ^ k)) ≤
      Nat.card (Subspaces (ZMod p) (Fin a → ZMod p) (p ^ k)) := by
  have hp : p.Prime := Fact.out
  suffices aux : ∀ s : ℕ, ∀ {U : Type u} [Group U] [Finite U],
      Nat.card U = s → IsPGroup p U → ∀ (B : Subgroup U) (b : ℕ),
      B.index = p ^ b → ∀ j : ℕ, Nat.card (RelativeRank B (p ^ j)) ≤
        Nat.card (Subspaces (ZMod p) (Fin b → ZMod p) (p ^ j)) by
    exact aux (Nat.card G) rfl hG H a hi k
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro U _ _ hsize hU B b hB j
    cases j with
    | zero => simpa only [pow_zero] using (rank_zero_le (F := ZMod p) (V := Fin b → ZMod p) B)
    | succ j =>
      cases b with
      | zero =>
        have htop : B = ⊤ := Subgroup.index_eq_one.mp (by simpa using hB)
        have hE : IsEmpty (RelativeRank B (p ^ (j + 1))) := ⟨fun K => by
          have hKB : K.val ≤ B := le_top.trans htop.symm.le
          have he := (Subgroup.relIndex_eq_one.mpr hKB).symm.trans K.property.2
          exact (Nat.ne_of_lt (by
            have hh := Nat.pow_lt_pow_right hp.one_lt (Nat.succ_pos j)
            simpa using hh)) he⟩
        let : IsEmpty (RelativeRank B (p ^ (j + 1))) := hE
        simp
      | succ b =>
        have hBt : B ≠ ⊤ := by
          intro h
          have he := (Subgroup.index_eq_one.mpr h).symm.trans hB
          exact (Nat.ne_of_lt (by
            have hh := Nat.pow_lt_pow_right hp.one_lt (Nat.succ_pos b)
            simpa using hh)) he
        have hne : ∃ g : U, g ∉ B := by
          by_contra! h
          exact hBt (top_unique fun g _ => h g)
        obtain ⟨g, hg⟩ := hne
        let : Nontrivial U := ⟨⟨g, 1, fun h => hg (h.symm ▸ B.one_mem)⟩⟩
        obtain ⟨N, hN, hpN⟩ := exists_central_prime_layer hU
        let : N.Normal := ⟨fun x hx y => by
          have hc := (Subgroup.mem_center_iff.mp (hN hx)) y
          simpa [hc, mul_assoc] using hx⟩
        have hsmall : Nat.card (U ⧸ N) < s := by
          have he := N.card_mul_index
          change Nat.card N * Nat.card (U ⧸ N) = Nat.card U at he
          rw [hpN, hsize] at he
          have hc : 0 < Nat.card (U ⧸ N) := Nat.card_pos
          nlinarith [hp.one_lt]
        let Q := B.map (QuotientGroup.mk' N)
        have hrec (c : ℕ) (hQ : Q.index = p ^ c) (l : ℕ) :=
          ih (Nat.card (U ⧸ N)) hsmall rfl (hU.to_quotient N) Q c hQ l
        by_cases hNB : N ≤ B
        · have hQ : Q.index = p ^ (b + 1) :=
            (B.index_map_eq (QuotientGroup.mk'_surjective N) (by simpa using hNB)).trans hB
          exact (relative_rank_quotient_le B N hNB _).trans (hrec _ hQ _)
        · have hQ : Q.index = p ^ b := by
            have he := (prime_quotient_relIndex hp N hpN
              (show B ≤ ⊤ from le_top) hNB).1 (show N ≤ ⊤ from le_top)
            rw [Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N),
              Subgroup.relIndex_top_right, Subgroup.relIndex_top_right, hB, pow_succ] at he
            exact Nat.eq_of_mul_eq_mul_right hp.pos he
          calc
            _ ≤ _ := central_successor_rank_upper B N hN hNB hp hpN j
            _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ (hrec _ hQ (j + 1)))
              (hrec _ hQ j)
            _ ≤ _ := elementary_successor_rank_lower j (Fin b → ZMod p)
            _ ≤ _ := subspaces_le_of_equiv (splitCoordinates (ZMod p) b).symm _


/-- The order-by-order prime-power comparison for any finite ambient group. -/
theorem prime_power_rank {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) {a : ℕ} (hi : H.index = p ^ a) (k : ℕ) :
    Nat.card (RelativeRank H (p ^ k)) ≤
      Nat.card (Subspaces (ZMod p) (Fin a → ZMod p) (p ^ k)) := by
  let P : Sylow p G := Classical.choice inferInstance
  have hPH := sylow_transitive H hi P
  let f (K : RelativeRank H (p ^ k)) : RelativeRank (H.subgroupOf P) (p ^ k) :=
    ⟨K.val.subgroupOf P, Subgroup.subgroupOf_mono _ K.property.1,
      (restrict_relIndex K.property.1 hPH).trans K.property.2⟩
  have hf : Function.Injective f := by
    intro K L he
    have hm := congrArg (fun J : RelativeRank (H.subgroupOf P) (p ^ k) => J.val) he
    have hh := restrict_injective H P hPH
      (a₁ := ⟨K.val, K.property.1⟩) (a₂ := ⟨L.val, L.property.1⟩) (Subtype.ext hm)
    exact Subtype.ext (congrArg (fun J : {K : Subgroup G // H ≤ K} => J.val) hh)
  exact (Nat.card_le_card_of_injective f hf).trans
    (pgroup_rank_comparison P.isPGroup' (H.subgroupOf P) ((restrict_index H P hPH).trans hi) k)

/-- The upstream subgroup comparison for every prime-power index. -/
theorem prime_power {p : ℕ} (hp : p.Prime) {G : Type} [Group G] [Finite G]
    (H : Subgroup G) {a : ℕ} (hi : H.index = p ^ a) :
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Γ) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let V := Fin a → ZMod p
  let Full := {K : Subgroup G // H ≤ K}
  let source (k : Fin (a + 1)) := RelativeRank H (p ^ (k : ℕ))
  let target (k : Fin (a + 1)) := Subspaces (ZMod p) V (p ^ (k : ℕ))
  let f (z : Sigma source) : Full := ⟨z.2.val, z.2.property.1⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨k, K⟩ ⟨l, L⟩ he
      have hKL : K.val = L.val := congrArg (fun K : Full => K.val) he
      have hkl : k = l := by
        apply Fin.ext
        apply Nat.pow_right_injective hp.one_lt
        exact K.property.2.symm.trans ((congrArg (H.relIndex ·) hKL).trans L.property.2)
      subst l
      exact congrArg (Sigma.mk k) (Subtype.ext hKL)
    · intro K
      have hd := Subgroup.relIndex_dvd_index_of_le K.property
      rw [hi] at hd
      obtain ⟨k, hka, hk⟩ := (Nat.dvd_prime_pow hp).mp hd
      exact ⟨⟨⟨k, Nat.lt_succ_of_le hka⟩, ⟨K.val, K.property, hk⟩⟩, rfl⟩
  let g (z : Sigma target) : Submodule (ZMod p) V := z.2.val
  have hg : Function.Injective g := by
    rintro ⟨k, K⟩ ⟨l, L⟩ he
    have hKL : K.val = L.val := he
    have hkl : k = l := by
      apply Fin.ext
      apply Nat.pow_right_injective hp.one_lt
      exact K.property.symm.trans ((congrArg (fun W : Submodule (ZMod p) V => Nat.card W) hKL).trans
        L.property)
    subst l
    exact congrArg (Sigma.mk k) (Subtype.ext hKL)
  have hc : Nat.card (Sigma source) ≤ Nat.card (Sigma target) := by
    rw [Nat.card_sigma, Nat.card_sigma]
    exact Finset.sum_le_sum (fun k _ => prime_power_rank H hi k.val)
  let e : Submodule (ZMod p) V ≃ Subgroup (Multiplicative V) :=
    (AddSubgroup.toZModSubmodule p).symm.toEquiv.trans AddSubgroup.toSubgroup.toEquiv
  refine ⟨Multiplicative V, inferInstance, ?_, ?_⟩
  · change Nat.card V = H.index
    rw [hi]
    simp [V, Nat.card_eq_fintype_card, ZMod.card]
  · change Nat.card Full ≤ _
    rw [← Nat.card_congr (Equiv.ofBijective f hf), ← Nat.card_congr e]
    exact hc.trans (Nat.card_le_card_of_injective g hg)

end LeftToSolve.MO242299


namespace OMA.R_mo_242299_R3

open LeftToSolve.MO242299

private def Remaining (G : Type) [Group G] (H : Subgroup G) : Prop :=
  ¬ H.Normal ∧
  (∀ p a : ℕ, p.Prime → H.index ≠ p ^ a) ∧
  (∀ P : Subgroup G, (∀ g : G, ∃ x ∈ P, ∃ h ∈ H, x * h = g) → P = ⊤)

private def Comparison (G : Type) [Group G] (H : Subgroup G) : Prop :=
  ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
    Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Γ)

/-- Solvable minimally transitive intervals of non-prime-power index. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
    Group.IsSolvable G → Remaining G H → Comparison G H

/-- Nonsolvable minimally transitive intervals of non-prime-power index. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
    ¬ Group.IsSolvable G → Remaining G H → Comparison G H

theorem main : H1 → H2 → type_of% @OMA.S_mo_242299.main := by
  intro hs hn
  suffices aux : ∀ s : ℕ, ∀ (G : Type) [Group G] [Finite G],
      Nat.card G = s → ∀ H : Subgroup G, Comparison G H by
    intro G _ _ H
    exact aux (Nat.card G) G rfl H
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro G _ _ hsize H
    by_cases hnormal : H.Normal
    · let : H.Normal := hnormal
      exact normal_bottom H
    by_cases hp : ∃ p a : ℕ, p.Prime ∧ H.index = p ^ a
    · obtain ⟨p, a, hprime, hi⟩ := hp
      exact prime_power hprime H hi
    by_cases hmin : ∀ P : Subgroup G,
        (∀ g : G, ∃ x ∈ P, ∃ h ∈ H, x * h = g) → P = ⊤
    · have hremaining : Remaining G H := ⟨hnormal, fun p a hprime hi =>
          hp ⟨p, a, hprime, hi⟩, hmin⟩
      by_cases hsolvable : Group.IsSolvable G
      · exact hs G H hsolvable hremaining
      · exact hn G H hsolvable hremaining
    push Not at hmin
    obtain ⟨P, hPH, hP⟩ := hmin
    have hsmall : Nat.card P < s := by
      rw [← hsize, ← P.index_mul_card]
      simpa only [one_mul] using
        Nat.mul_lt_mul_of_pos_right (P.one_lt_index_of_ne_top hP) (Nat.card_pos (α := P))
    exact lift_comparison H P hPH (ih (Nat.card P) hsmall P rfl (H.subgroupOf P))

end OMA.R_mo_242299_R3
