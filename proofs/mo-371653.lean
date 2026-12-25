import OMAStatements.S_mo_371653

open OMA.S_mo_371653
open scoped Classical

/-! ### Part 1: `K`-fixed cosets and normalizer characterization -/

private lemma smul_coset_eq_iff {G : Type} [Group G] (H : Subgroup G) (g k : G) :
    k • (g : G ⧸ H) = (g : G ⧸ H) ↔ g⁻¹ * k⁻¹ * g ∈ H := by
  change ((k * g : G) : G ⧸ H) = (g : G ⧸ H) ↔ _
  rw [QuotientGroup.eq]
  have heq : (k * g)⁻¹ * g = g⁻¹ * k⁻¹ * g := by group
  rw [heq]

private lemma fixed_coset_iff {G : Type} [Group G] (H K : Subgroup G) (g : G) :
    (∀ k : K, k.val • (g : G ⧸ H) = (g : G ⧸ H)) ↔ ∀ k : K, g⁻¹ * k.val * g ∈ H := by
  constructor
  · intro h k
    have h1 := (smul_coset_eq_iff H g k⁻¹.val).mp (h k⁻¹)
    simpa [mul_assoc] using h1
  · intro h k
    rw [smul_coset_eq_iff]
    exact h k⁻¹

private lemma fixed_coset_self_iff_normalizer {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (g : G) :
    (∀ h : H, h.val • (g : G ⧸ H) = (g : G ⧸ H)) ↔ g ∈ Subgroup.normalizer (H : Set G) := by
  rw [fixed_coset_iff]
  constructor
  · intro h
    -- The map x ↦ g⁻¹ * x * g is an injective map H → H, hence surjective since H is finite!
    let : Fintype H := Fintype.ofFinite H
    let φ : H → H := fun x => ⟨g⁻¹ * x.val * g, h x⟩
    have hφ_inj : Function.Injective φ := by
      intro x y hxy
      have h1 : g⁻¹ * x.val * g = g⁻¹ * y.val * g := congrArg Subtype.val hxy
      exact Subtype.ext (by
        have h2 := congrArg (fun z => g * z * g⁻¹) h1
        simpa [mul_assoc] using h2)
    have hφ_surj : Function.Surjective φ := Finite.injective_iff_surjective.mp hφ_inj
    intro x
    change x ∈ H ↔ g * x * g⁻¹ ∈ H
    constructor
    · intro hx
      rcases hφ_surj ⟨x, hx⟩ with ⟨y, hy⟩
      have h1 : g⁻¹ * y.val * g = x := congrArg Subtype.val hy
      have h2 : g * x * g⁻¹ = y.val := by rw [← h1]; group
      rw [h2]
      exact y.2
    · intro hgx
      have h1 := h ⟨g * x * g⁻¹, hgx⟩
      have h2 : g⁻¹ * (g * x * g⁻¹) * g = x := by group
      rwa [h2] at h1
  · intro hnorm x
    have h1 := (hnorm (g⁻¹ * x.val * g)).mpr
    have h2 : g * (g⁻¹ * x.val * g) * g⁻¹ = x.val := by group
    exact h1 (by rw [h2]; exact x.2)

/-! ### Part 2: Exact geometric fixed-points splitting formula -/

private lemma gAction_smul_zero {G M : Type} [Group G] [AddCommGroup M]
    (act : GAction G M) (g : G) : act.smul g 0 = 0 := by
  have h := act.smul_add g 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private lemma gAction_smul_neg {G M : Type} [Group G] [AddCommGroup M]
    (act : GAction G M) (g : G) (m : M) : act.smul g (-m) = -act.smul g m := by
  have h := act.smul_add g m (-m)
  rw [add_neg_cancel, gAction_smul_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma gAction_smul_sub {G M : Type} [Group G] [AddCommGroup M]
    (act : GAction G M) (g : G) (m₁ m₂ : M) : act.smul g (m₁ - m₂) = act.smul g m₁ - act.smul g m₂ := by
  rw [sub_eq_add_neg, act.smul_add, gAction_smul_neg, ← sub_eq_add_neg]

private lemma transfer_mem_fixed {K M : Type} [Group K] [Fintype K] [AddCommGroup M]
    (act : GAction K M) (L : Subgroup K) (m : M) (hm : ∀ l : L, act.smul l.val m = m) :
    transfer act L m hm ∈ fixedSubgroup act := by
  intro k
  unfold transfer
  let : Fintype (K ⧸ L) := Fintype.ofFinite (K ⧸ L)
  have hsum : ∀ (s : Finset (K ⧸ L)) (f : K ⧸ L → M),
      act.smul k (∑ q ∈ s, f q) = ∑ q ∈ s, act.smul k (f q) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [gAction_smul_zero]
    | insert a s ha ih => simp [Finset.sum_insert ha, act.smul_add, ih]
  rw [hsum]
  let e : (K ⧸ L) ≃ (K ⧸ L) :=
    { toFun := fun q => k • q
      invFun := fun q => k⁻¹ • q
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  refine Fintype.sum_equiv e _ _ (fun q => ?_)
  induction q using Quotient.inductionOn' with
  | h g =>
    change act.smul k (act.smul g m) = act.smul (k * g) m
    exact (act.mul_smul k g m).symm

private noncomputable def conjEquiv {G : Type} [Group G] {H K : Subgroup G}
    (q : FixedCosets G H K) : K ≃* conjSubgroupInH q where
  toFun := fun k =>
    ⟨⟨(Quotient.out q.val)⁻¹ * k.val * (Quotient.out q.val),
      (fixed_coset_iff H K (Quotient.out q.val)).mp (by
        intro k'
        have hq : ((Quotient.out q.val : G) : G ⧸ H) = q.val := Quotient.out_eq q.val
        rw [hq]
        exact q.2 k') k⟩,
     by
      change (Quotient.out q.val) * ((Quotient.out q.val)⁻¹ * k.val * (Quotient.out q.val)) *
        (Quotient.out q.val)⁻¹ ∈ K
      have heq : (Quotient.out q.val) * ((Quotient.out q.val)⁻¹ * k.val * (Quotient.out q.val)) *
          (Quotient.out q.val)⁻¹ = k.val := by group
      rw [heq]; exact k.2⟩
  invFun := fun h =>
    ⟨(Quotient.out q.val) * h.val.val * (Quotient.out q.val)⁻¹, h.2⟩
  left_inv := fun k => Subtype.ext (by dsimp only; group)
  right_inv := fun h => Subtype.ext (Subtype.ext (by dsimp only; group))
  map_mul' := fun k₁ k₂ => Subtype.ext (Subtype.ext (by
    change (Quotient.out q.val)⁻¹ * (k₁.val * k₂.val) * Quotient.out q.val =
      ((Quotient.out q.val)⁻¹ * k₁.val * Quotient.out q.val) *
      ((Quotient.out q.val)⁻¹ * k₂.val * Quotient.out q.val)
    group))

private noncomputable def evalAtCoset {G M : Type} [Group G] [AddCommGroup M]
    {H K : Subgroup G} (act : GAction H M) (q : FixedCosets G H K) :
    fixedSubgroup (resAction K (indAction H act)) →+ fixedSubgroup (conjAction act q) where
  toFun := fun f =>
    ⟨f.val.val (Quotient.out q.val), fun h => by
      let g := Quotient.out q.val
      let k : K := ⟨g * h.val.val * g⁻¹, h.2⟩
      have hkf : f.val.val (k.val⁻¹ * g) = f.val.val g :=
        congrFun (congrArg Subtype.val (f.2 k)) g
      have hkf' : f.val.val (k.val * g) = f.val.val g := by
        have h0 := congrFun (congrArg Subtype.val (f.2 k⁻¹)) g
        change f.val.val ((k.val⁻¹)⁻¹ * g) = f.val.val g at h0
        rwa [inv_inv] at h0
      have hmul : g * h.val.val = k.val * g := by
        change g * h.val.val = (g * h.val.val * g⁻¹) * g
        group
      have h1 : act.smul h.val⁻¹ (f.val.val g) = f.val.val g := by
        rw [← f.val.2 g h.val, hmul, hkf']
      have h2 := congrArg (act.smul h.val) h1
      rw [← act.mul_smul, mul_inv_cancel, act.one_smul] at h2
      exact h2.symm⟩
  map_zero' := rfl
  map_add' := fun _ _ => rfl

private noncomputable def singleCosetInd {G M : Type} [Group G] [AddCommGroup M]
    (H : Subgroup G) (act : GAction H M) (c : G ⧸ H) (m : M) :
    indSubgroup H act :=
  ⟨fun g =>
    if h : (g : G ⧸ H) = c then
      let hg : H := ⟨(Quotient.out c)⁻¹ * g, QuotientGroup.leftRel_apply.mp (Quotient.exact'
        ((Quotient.out_eq c).trans h.symm))⟩
      act.smul hg⁻¹ m
    else 0,
   fun g h => by
    dsimp only
    have hcos : ((g * h.val : G) : G ⧸ H) = (g : G ⧸ H) := by
      rw [QuotientGroup.eq]
      have : (g * h.val)⁻¹ * g = h.val⁻¹ := by group
      rw [this]; exact H.inv_mem h.2
    by_cases hc : (g : G ⧸ H) = c
    · rw [dif_pos (hcos.trans hc), dif_pos hc]
      rw [← act.mul_smul]
      congr 1
      apply Subtype.ext
      change ((Quotient.out c)⁻¹ * (g * h.val))⁻¹ = h.val⁻¹ * ((Quotient.out c)⁻¹ * g)⁻¹
      group
    · rw [dif_neg (by rwa [hcos]), dif_neg hc, gAction_smul_zero]⟩

private lemma singleCosetInd_out {G M : Type} [Group G] [AddCommGroup M]
    (H : Subgroup G) (act : GAction H M) (c : G ⧸ H) (m : M) :
    (singleCosetInd H act c m).val (Quotient.out c) = m := by
  dsimp only [singleCosetInd]
  rw [dif_pos (Quotient.out_eq c)]
  have h1 : ∀ h : H, h.val = 1 → act.smul h⁻¹ m = m := by
    intro h hh
    have : h = 1 := Subtype.ext hh
    rw [this, inv_one, act.one_smul]
  exact h1 _ (inv_mul_cancel _)

private lemma singleCosetInd_ne {G M : Type} [Group G] [AddCommGroup M]
    (H : Subgroup G) (act : GAction H M) (c : G ⧸ H) (m : M) {g : G} (hg : (g : G ⧸ H) ≠ c) :
    (singleCosetInd H act c m).val g = 0 := by
  dsimp only [singleCosetInd]
  rw [dif_neg hg]

private lemma singleCosetInd_smul_of_fixed {G M : Type} [Group G] [AddCommGroup M]
    {H K : Subgroup G} (act : GAction H M) (q : FixedCosets G H K) (m : M)
    (k : K) :
    (resAction K (indAction H act)).smul k (singleCosetInd H act q.val m) =
      singleCosetInd H act q.val (act.smul (conjEquiv q k).val m) := by
  ext g
  dsimp only [resAction, indAction, singleCosetInd]
  have hk_fix : k.val⁻¹ • q.val = q.val := by
    have := q.2 k⁻¹
    exact this
  have hiff : ((k.val⁻¹ * g : G) : G ⧸ H) = q.val ↔ (g : G ⧸ H) = q.val := by
    constructor
    · intro h
      have h1 : k.val • ((k.val⁻¹ * g : G) : G ⧸ H) = k.val • q.val := congrArg (k.val • ·) h
      rw [q.2 k] at h1
      simpa [← mul_assoc] using h1
    · intro h
      have h1 : k.val⁻¹ • (g : G ⧸ H) = k.val⁻¹ • q.val := congrArg (k.val⁻¹ • ·) h
      rw [hk_fix] at h1
      simpa using h1
  by_cases hg : (g : G ⧸ H) = q.val
  · rw [dif_pos (hiff.mpr hg), dif_pos hg, ← act.mul_smul]
    congr 1
    apply Subtype.ext
    change ((Quotient.out q.val)⁻¹ * (k.val⁻¹ * g))⁻¹ =
      ((Quotient.out q.val)⁻¹ * g)⁻¹ * ((Quotient.out q.val)⁻¹ * k.val * Quotient.out q.val)
    group
  · rw [dif_neg (fun h => hg (hiff.mp h)), dif_neg hg]

private lemma geomFixed_splitting (G M : Type) [Group G] [Fintype G] [AddCommGroup M]
    (H K : Subgroup G) (act : GAction H M) :
    let : Fintype K := Fintype.ofFinite K
    letI : ∀ q : FixedCosets G H K, Fintype (conjSubgroupInH q) :=
      fun _ => Fintype.ofFinite _
    Nonempty (GeomFixed (resAction K (indAction H act)) ≃+
      ∀ q : FixedCosets G H K, GeomFixed (conjAction act q)) := by
  let : Fintype K := Fintype.ofFinite K
  letI : ∀ q : FixedCosets G H K, Fintype (conjSubgroupInH q) :=
    fun _ => Fintype.ofFinite _
  let : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let : Fintype (FixedCosets G H K) := Fintype.ofFinite (FixedCosets G H K)
  let indAct := resAction K (indAction H act)
  -- Homomorphism from fixedSubgroup indAct to ∏ q, GeomFixed (conjAction act q)
  let toProd : fixedSubgroup indAct →+ ∀ q : FixedCosets G H K, GeomFixed (conjAction act q) :=
    Pi.addMonoidHom fun q =>
      (QuotientAddGroup.mk' (properTransfers (conjAction act q))).comp (evalAtCoset act q)
  -- Show properTransfers indAct ≤ ker toProd
  have hker_le : properTransfers indAct ≤ toProd.ker := by
    rw [properTransfers, AddSubgroup.closure_le]
    rintro x ⟨L, hLne, f₀, hf₀, hx⟩
    change toProd x = 0
    ext q
    change QuotientAddGroup.mk (evalAtCoset act q x) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    let L' : Subgroup (conjSubgroupInH q) := L.map (conjEquiv q).toMonoidHom
    have hL'ne : L' ≠ ⊤ := by
      intro htop
      apply hLne
      rw [eq_top_iff]
      intro k _
      have hmem : conjEquiv q k ∈ L' := by rw [htop]; trivial
      rcases hmem with ⟨k', hk', heq⟩
      have : k' = k := (conjEquiv q).injective heq
      rwa [← this]
    let m₀ : M := f₀.val (Quotient.out q.val)
    have hm₀ : ∀ l' : L', (conjAction act q).smul l'.val m₀ = m₀ := by
      rintro ⟨h', ⟨k, hk, rfl⟩⟩
      simp only [MulEquiv.coe_toMonoidHom]
      have h2 : Quotient.out q.val * (conjEquiv q k).val.val = k.val * Quotient.out q.val := by
        change Quotient.out q.val * ((Quotient.out q.val)⁻¹ * k.val * Quotient.out q.val) = _
        group
      have h3 : f₀.val (k.val * Quotient.out q.val) = f₀.val (Quotient.out q.val) := by
        have hk' := congrFun (congrArg Subtype.val (hf₀ ⟨k⁻¹, L.inv_mem hk⟩)) (Quotient.out q.val)
        change f₀.val ((k.val⁻¹)⁻¹ * Quotient.out q.val) = f₀.val (Quotient.out q.val) at hk'
        rwa [inv_inv] at hk'
      have h4 : act.smul (conjEquiv q k).val⁻¹ m₀ = m₀ := by
        dsimp only [m₀]
        rw [← f₀.2 (Quotient.out q.val) (conjEquiv q k).val, h2, h3]
      have h5 := congrArg (act.smul (conjEquiv q k).val) h4
      rw [← act.mul_smul, mul_inv_cancel, act.one_smul] at h5
      exact h5.symm
    apply AddSubgroup.subset_closure
    refine ⟨L', hL'ne, m₀, hm₀, ?_⟩
    show (evalAtCoset act q x).val = transfer (conjAction act q) L' m₀ hm₀
    change x.val.val (Quotient.out q.val) = _
    rw [hx]
    unfold transfer
    let : Fintype (K ⧸ L) := Fintype.ofFinite (K ⧸ L)
    let : Fintype (conjSubgroupInH q ⧸ L') := Fintype.ofFinite (conjSubgroupInH q ⧸ L')
    have heval_sum : ∀ (s : Finset (K ⧸ L)) (F : K ⧸ L → indSubgroup H act),
        (∑ c ∈ s, F c).val (Quotient.out q.val) = ∑ c ∈ s, (F c).val (Quotient.out q.val) := by
      intro s F
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha]
    rw [heval_sum]
    let e : (K ⧸ L) ≃ (conjSubgroupInH q ⧸ L') :=
      { toFun := Quotient.lift (fun k => (conjEquiv q k : conjSubgroupInH q ⧸ L')) (fun k₁ k₂ h => by
          apply Quotient.sound'
          change (QuotientGroup.leftRel L) k₁ k₂ at h
          rw [QuotientGroup.leftRel_apply] at h ⊢
          refine ⟨k₁⁻¹ * k₂, h, ?_⟩
          simp [map_mul, map_inv])
        invFun := Quotient.lift (fun h => ((conjEquiv q).symm h : K ⧸ L)) (fun h₁ h₂ h => by
          apply Quotient.sound'
          change (QuotientGroup.leftRel L') h₁ h₂ at h
          rw [QuotientGroup.leftRel_apply] at h ⊢
          rcases h with ⟨k, hk, heq⟩
          have : ((conjEquiv q).symm h₁)⁻¹ * (conjEquiv q).symm h₂ = k := by
            apply (conjEquiv q).injective
            simp only [map_mul, map_inv, MulEquiv.apply_symm_apply]
            exact heq.symm
          rwa [this])
        left_inv := fun c => by induction c using Quotient.inductionOn' with | h k => simp
        right_inv := fun c => by induction c using Quotient.inductionOn' with | h h => simp }
    refine Fintype.sum_equiv e _ _ (fun c => ?_)
    induction c using Quotient.inductionOn' with
    | h k =>
      change f₀.val (k.val⁻¹ * Quotient.out q.val) = act.smul (conjEquiv q k).val m₀
      have hmul : Quotient.out q.val * ((conjEquiv q k).val)⁻¹.val = k.val⁻¹ * Quotient.out q.val := by
        change Quotient.out q.val * ((Quotient.out q.val)⁻¹ * k.val * Quotient.out q.val)⁻¹ = _
        group
      rw [← hmul, f₀.2 (Quotient.out q.val) (conjEquiv q k).val⁻¹, inv_inv]
  -- Induced homomorphism Φ on GeomFixed
  let Φ : GeomFixed indAct →+ ∀ q : FixedCosets G H K, GeomFixed (conjAction act q) :=
    QuotientAddGroup.lift (properTransfers indAct) toProd hker_le
  -- Prove Φ is surjective
  have hΦ_surj : Function.Surjective Φ := by
    intro y
    have hex : ∀ q : FixedCosets G H K, ∃ m : fixedSubgroup (conjAction act q),
        QuotientAddGroup.mk m = y q := fun q => QuotientAddGroup.mk_surjective (y q)
    choose m hm using hex
    let f : indSubgroup H act := ∑ q : FixedCosets G H K, singleCosetInd H act q.val (m q).val
    have hf_fix : f ∈ fixedSubgroup indAct := by
      intro k
      have hsum_smul : ∀ (s : Finset (FixedCosets G H K)) (F : FixedCosets G H K → indSubgroup H act),
          indAct.smul k (∑ q ∈ s, F q) = ∑ q ∈ s, indAct.smul k (F q) := by
        intro s F
        induction s using Finset.induction_on with
        | empty => simp [gAction_smul_zero]
        | insert a s ha ih => simp [Finset.sum_insert ha, indAct.smul_add, ih]
      change indAct.smul k (∑ q : FixedCosets G H K, singleCosetInd H act q.val (m q).val) = _
      rw [hsum_smul]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [singleCosetInd_smul_of_fixed]
      congr 1
      exact (m q).2 (conjEquiv q k)
    refine ⟨QuotientAddGroup.mk ⟨f, hf_fix⟩, ?_⟩
    ext q
    change QuotientAddGroup.mk (evalAtCoset act q ⟨f, hf_fix⟩) = y q
    rw [← hm q]
    congr 1
    apply Subtype.ext
    change f.val (Quotient.out q.val) = (m q).val
    have heval_sum : ∀ (s : Finset (FixedCosets G H K)) (F : FixedCosets G H K → indSubgroup H act),
        (∑ q' ∈ s, F q').val (Quotient.out q.val) = ∑ q' ∈ s, (F q').val (Quotient.out q.val) := by
      intro s F
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha]
    change (∑ q' : FixedCosets G H K, singleCosetInd H act q'.val (m q').val).val (Quotient.out q.val) = _
    rw [heval_sum, Finset.sum_eq_single q]
    · exact singleCosetInd_out H act q.val (m q).val
    · intro q' _ hne
      apply singleCosetInd_ne
      intro heq
      exact hne (Subtype.ext (((Quotient.out_eq q.val).symm.trans heq).symm))
    · intro hnot; exact (hnot (Finset.mem_univ q)).elim
  -- Prove Φ is injective
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    induction z using QuotientAddGroup.induction_on with
    | H f =>
      change QuotientAddGroup.mk f = 0
      rw [QuotientAddGroup.eq_zero_iff]
      -- Step 1: Decompose f as f_fix + f_nonfix
      let f_q : FixedCosets G H K → fixedSubgroup indAct := fun q =>
        ⟨singleCosetInd H act q.val (f.val.val (Quotient.out q.val)), fun k => by
          rw [singleCosetInd_smul_of_fixed]
          congr 1
          exact (evalAtCoset act q f).2 (conjEquiv q k)⟩
      have hf_q_mem : ∀ q : FixedCosets G H K, f_q q ∈ properTransfers indAct := by
        intro q
        have hzq : QuotientAddGroup.mk (evalAtCoset act q f) = 0 := congrFun hz q
        rw [QuotientAddGroup.eq_zero_iff] at hzq
        -- Induct on AddSubgroup.closure membership of evalAtCoset act q f!
        let liftQ : fixedSubgroup (conjAction act q) →+ fixedSubgroup indAct :=
          { toFun := fun m => ⟨singleCosetInd H act q.val m.val, fun k => by
              rw [singleCosetInd_smul_of_fixed]
              congr 1
              exact m.2 (conjEquiv q k)⟩
            map_zero' := by
              apply Subtype.ext; ext g
              dsimp only [singleCosetInd]
              split
              · exact gAction_smul_zero _ _
              · rfl
            map_add' := fun m₁ m₂ => by
              apply Subtype.ext; ext g
              change (singleCosetInd H act q.val (m₁.val + m₂.val)).val g =
                (singleCosetInd H act q.val m₁.val).val g + (singleCosetInd H act q.val m₂.val).val g
              dsimp only [singleCosetInd]
              by_cases hg : (g : G ⧸ H) = q.val
              · simp [hg, act.smul_add]
              · simp [hg] }
        change liftQ (evalAtCoset act q f) ∈ properTransfers indAct
        have hle : properTransfers (conjAction act q) ≤ (properTransfers indAct).comap liftQ := by
          rw [properTransfers, AddSubgroup.closure_le]
          rintro m ⟨L', hL'ne, m₀, hm₀, hm⟩
          let L : Subgroup K := L'.map (conjEquiv q).symm.toMonoidHom
          have hLne : L ≠ ⊤ := by
            intro htop
            apply hL'ne
            rw [eq_top_iff]
            intro h' _
            have hmem : (conjEquiv q).symm h' ∈ L := by rw [htop]; trivial
            rcases hmem with ⟨h'', hh'', heq⟩
            have : h'' = h' := (conjEquiv q).symm.injective heq
            rwa [← this]
          let f₀ : indSubgroup H act := singleCosetInd H act q.val m₀
          have hf₀ : ∀ l : L, indAct.smul l.val f₀ = f₀ := by
            rintro ⟨k, ⟨h', hh', rfl⟩⟩
            dsimp only [f₀]
            rw [singleCosetInd_smul_of_fixed]
            simp only [MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
            congr 1
            exact hm₀ ⟨h', hh'⟩
          apply AddSubgroup.subset_closure
          refine ⟨L, hLne, f₀, hf₀, ?_⟩
          -- Show liftQ m = transfer indAct L f₀ hf₀
          ext g
          change (singleCosetInd H act q.val m.val).val g = (transfer indAct L f₀ hf₀).val g
          rw [hm]
          unfold transfer
          let : Fintype (K ⧸ L) := Fintype.ofFinite (K ⧸ L)
          let : Fintype (conjSubgroupInH q ⧸ L') := Fintype.ofFinite (conjSubgroupInH q ⧸ L')
          have heval_sum : ∀ (s : Finset (K ⧸ L)) (F : K ⧸ L → indSubgroup H act),
              (∑ c ∈ s, F c).val g = ∑ c ∈ s, (F c).val g := by
            intro s F
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih => simp [Finset.sum_insert ha]
          rw [heval_sum]
          by_cases hg : (g : G ⧸ H) = q.val
          · -- On coset q.val, both sides are sums over the quotient
            dsimp only [singleCosetInd]
            rw [dif_pos hg]
            let hg' : H := ⟨(Quotient.out q.val)⁻¹ * g, QuotientGroup.leftRel_apply.mp (Quotient.exact'
              ((Quotient.out_eq q.val).trans hg.symm))⟩
            have hsum_smul : ∀ (s : Finset (conjSubgroupInH q ⧸ L')) (F : conjSubgroupInH q ⧸ L' → M),
                act.smul hg'⁻¹ (∑ c ∈ s, F c) = ∑ c ∈ s, act.smul hg'⁻¹ (F c) := by
              intro s F
              induction s using Finset.induction_on with
              | empty => simp [gAction_smul_zero]
              | insert a s ha ih => simp [Finset.sum_insert ha, act.smul_add, ih]
            rw [hsum_smul]
            let e : (conjSubgroupInH q ⧸ L') ≃ (K ⧸ L) :=
              { toFun := Quotient.lift (fun h' => ((conjEquiv q).symm h' : K ⧸ L)) (fun h₁ h₂ h => by
                  apply Quotient.sound'
                  change (QuotientGroup.leftRel L') h₁ h₂ at h
                  rw [QuotientGroup.leftRel_apply] at h ⊢
                  refine ⟨h₁⁻¹ * h₂, h, ?_⟩
                  simp [map_mul, map_inv])
                invFun := Quotient.lift (fun k => (conjEquiv q k : conjSubgroupInH q ⧸ L')) (fun k₁ k₂ h => by
                  apply Quotient.sound'
                  change (QuotientGroup.leftRel L) k₁ k₂ at h
                  rw [QuotientGroup.leftRel_apply] at h ⊢
                  rcases h with ⟨h', hh', heq⟩
                  have : (conjEquiv q k₁)⁻¹ * conjEquiv q k₂ = h' := by
                    apply (conjEquiv q).symm.injective
                    simp only [map_mul, map_inv, MulEquiv.symm_apply_apply]
                    exact heq.symm
                  rwa [this])
                left_inv := fun c => by induction c using Quotient.inductionOn' with | h h' => simp
                right_inv := fun c => by induction c using Quotient.inductionOn' with | h k => simp }
            refine Fintype.sum_equiv e _ _ (fun c => ?_)
            induction c using Quotient.inductionOn' with
            | h h' =>
              change act.smul hg'⁻¹ (act.smul h'.val m₀) =
                (indAct.smul ((conjEquiv q).symm h') (singleCosetInd H act q.val m₀)).val g
              rw [singleCosetInd_smul_of_fixed]
              simp only [MulEquiv.apply_symm_apply, singleCosetInd, dif_pos hg]
              rfl
          · -- Off coset q.val, both sides are 0!
            rw [singleCosetInd_ne H act q.val _ hg]
            symm
            refine Finset.sum_eq_zero (fun c _ => ?_)
            induction c using Quotient.inductionOn' with
            | h k =>
              change (indAct.smul k (singleCosetInd H act q.val m₀)).val g = 0
              rw [singleCosetInd_smul_of_fixed]
              exact singleCosetInd_ne H act q.val _ hg
        exact hle hzq
      let f_fix : fixedSubgroup indAct := ∑ q : FixedCosets G H K, f_q q
      have hf_fix_mem : f_fix ∈ properTransfers indAct :=
        AddSubgroup.sum_mem _ (fun q _ => hf_q_mem q)
      -- Step 2: f - f_fix is supported on non-K-fixed cosets, hence a sum of proper transfers!
      let r : fixedSubgroup indAct := f - f_fix
      have hr_zero_on_fixed : ∀ g : G, (∀ k : K, k.val • (g : G ⧸ H) = (g : G ⧸ H)) →
          r.val.val g = 0 := by
        intro g hfix
        let q : FixedCosets G H K := ⟨(g : G ⧸ H), hfix⟩
        change f.val.val g - f_fix.val.val g = 0
        have heval_sum : ∀ (s : Finset (FixedCosets G H K)) (F : FixedCosets G H K → fixedSubgroup indAct),
            (∑ q' ∈ s, F q').val.val g = ∑ q' ∈ s, (F q').val.val g := by
          intro s F
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => simp [Finset.sum_insert ha]
        have hffix_g : f_fix.val.val g = f.val.val g := by
          dsimp only [f_fix]
          rw [heval_sum, Finset.sum_eq_single q]
          · dsimp only [f_q, singleCosetInd]
            rw [dif_pos rfl]
            let hg : H := ⟨(Quotient.out q.val)⁻¹ * g, QuotientGroup.leftRel_apply.mp (Quotient.exact' (by
              change ((Quotient.out q.val : G) : G ⧸ H) = (g : G ⧸ H)
              exact Quotient.out_eq q.val))⟩
            have hmul : Quotient.out q.val * hg.val = g := by simp [hg]
            rw [← f.val.2 (Quotient.out q.val) hg, hmul]
          · intro q' _ hne
            apply singleCosetInd_ne
            exact fun heq => hne (Subtype.ext heq.symm)
          · intro hnot; exact (hnot (Finset.mem_univ q)).elim
        rw [hffix_g, sub_self]
      -- Decompose r over K-orbits of G ⧸ H
      let orbRel : Setoid (G ⧸ H) :=
        { r := fun c₁ c₂ => ∃ k : K, k.val • c₁ = c₂
          iseqv :=
            { refl := fun c => ⟨1, one_smul _ _⟩
              symm := fun ⟨k, hk⟩ => ⟨k⁻¹, by rw [← hk]; simp⟩
              trans := fun ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ => ⟨k₂ * k₁, by rw [← h₂, ← h₁]; exact mul_smul _ _ _⟩ } }
      let : Fintype (Quotient orbRel) := Fintype.ofFinite (Quotient orbRel)
      let r_orb : Quotient orbRel → fixedSubgroup indAct := fun o =>
        ⟨⟨fun g => if Quotient.mk orbRel (g : G ⧸ H) = o then r.val.val g else 0,
          fun g h => by
            dsimp only
            have hcos : ((g * h.val : G) : G ⧸ H) = (g : G ⧸ H) := by
              rw [QuotientGroup.eq]
              have : (g * h.val)⁻¹ * g = h.val⁻¹ := by group
              rw [this]; exact H.inv_mem h.2
            rw [hcos]
            split
            · exact r.val.2 g h
            · exact (gAction_smul_zero _ _).symm⟩,
         fun k => by
          ext g
          dsimp only [indAct, resAction, indAction]
          have horb : Quotient.mk orbRel ((k.val⁻¹ * g : G) : G ⧸ H) = Quotient.mk orbRel (g : G ⧸ H) :=
            Quotient.sound ⟨k, by change k.val • ((k.val⁻¹ * g : G) : G ⧸ H) = (g : G ⧸ H); simpa [← mul_assoc]⟩
          rw [horb]
          split
          · exact congrFun (congrArg Subtype.val (r.2 k)) g
          · rfl⟩
      have hr_eq_sum : r = ∑ o : Quotient orbRel, r_orb o := by
        apply Subtype.ext; ext g
        have heval_sum : ∀ (s : Finset (Quotient orbRel)) (F : Quotient orbRel → fixedSubgroup indAct),
            (∑ o ∈ s, F o).val.val g = ∑ o ∈ s, (F o).val.val g := by
          intro s F
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => simp [Finset.sum_insert ha]
        rw [heval_sum, Finset.sum_eq_single (Quotient.mk orbRel (g : G ⧸ H))]
        · dsimp only [r_orb]; rw [if_pos rfl]
        · intro o _ hne; dsimp only [r_orb]; rw [if_neg (Ne.symm hne)]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      have hr_orb_mem : ∀ o : Quotient orbRel, r_orb o ∈ properTransfers indAct := by
        intro o
        let c : G ⧸ H := Quotient.out o
        by_cases hfix : ∀ k : K, k.val • c = c
        · -- r_orb o = 0!
          have hzero : r_orb o = 0 := by
            apply Subtype.ext; ext g
            dsimp only [r_orb]
            split
            · next ho =>
              have hrel : ∃ k : K, k.val • (g : G ⧸ H) = c :=
                Quotient.exact (ho.trans (Quotient.out_eq o).symm)
              rcases hrel with ⟨k, hk⟩
              have hgfix : ∀ k' : K, k'.val • (g : G ⧸ H) = (g : G ⧸ H) := by
                intro k'
                have h1 : k.val • (k'.val • (g : G ⧸ H)) = (k * k' * k⁻¹).val • (k.val • (g : G ⧸ H)) := by
                  simp [mul_smul]
                rw [hk, hfix (k * k' * k⁻¹), ← hk] at h1
                exact smul_left_cancel k.val h1
              exact hr_zero_on_fixed g hgfix
            · rfl
          rw [hzero]
          exact AddSubgroup.zero_mem _
        · -- Non-fixed orbit: stabilizer L = Stab_K(c) is proper, and r_orb o = transfer L f₀!
          let L : Subgroup K :=
            { carrier := { k : K | k.val • c = c }
              mul_mem' := fun {a b} ha hb => by change (a.val * b.val) • c = c; rw [mul_smul, hb, ha]
              one_mem' := by change (1 : G) • c = c; exact one_smul _ _
              inv_mem' := fun {a} ha => by
                change a.val⁻¹ • c = c
                calc a.val⁻¹ • c = a.val⁻¹ • (a.val • c) := by rw [ha]
                _ = c := inv_smul_smul _ _ }
          have hLne : L ≠ ⊤ := by
            intro htop
            apply hfix
            intro k
            have : k ∈ L := by rw [htop]; trivial
            exact this
          let f₀ : indSubgroup H act := singleCosetInd H act c (r.val.val (Quotient.out c))
          have hf₀ : ∀ l : L, indAct.smul l.val f₀ = f₀ := by
            rintro ⟨l, hl⟩
            ext g
            dsimp only [indAct, resAction, indAction, f₀, singleCosetInd]
            have hl_inv : l.val⁻¹ • c = c := L.inv_mem hl
            have hiff : ((l.val⁻¹ * g : G) : G ⧸ H) = c ↔ (g : G ⧸ H) = c := by
              constructor
              · intro h
                have h1 := congrArg (l.val • ·) h
                rw [hl] at h1
                simpa [← mul_assoc] using h1
              · intro h
                have h1 := congrArg (l.val⁻¹ • ·) h
                rw [hl_inv] at h1
                simpa using h1
            by_cases hg : (g : G ⧸ H) = c
            · rw [dif_pos (hiff.mpr hg), dif_pos hg]
              let hg1 : H := ⟨(Quotient.out c)⁻¹ * (l.val⁻¹ * g), QuotientGroup.leftRel_apply.mp (Quotient.exact'
                ((Quotient.out_eq c).trans (hiff.mpr hg).symm))⟩
              let hg2 : H := ⟨(Quotient.out c)⁻¹ * g, QuotientGroup.leftRel_apply.mp (Quotient.exact'
                ((Quotient.out_eq c).trans hg.symm))⟩
              rw [← r.val.2 (Quotient.out c) hg1, ← r.val.2 (Quotient.out c) hg2]
              have hm1 : Quotient.out c * hg1.val = l.val⁻¹ * g := by simp [hg1]
              have hm2 : Quotient.out c * hg2.val = g := by simp [hg2]
              rw [hm1, hm2]
              exact congrFun (congrArg Subtype.val (r.2 l)) g
            · rw [dif_neg (fun h => hg (hiff.mp h)), dif_neg hg]
          apply AddSubgroup.subset_closure
          refine ⟨L, hLne, f₀, hf₀, ?_⟩
          ext g
          change (r_orb o).val.val g = (transfer indAct L f₀ hf₀).val g
          unfold transfer
          let : Fintype (K ⧸ L) := Fintype.ofFinite (K ⧸ L)
          have heval_sum : ∀ (s : Finset (K ⧸ L)) (F : K ⧸ L → indSubgroup H act),
              (∑ x ∈ s, F x).val g = ∑ x ∈ s, (F x).val g := by
            intro s F
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih => simp [Finset.sum_insert ha]
          rw [heval_sum]
          dsimp only [r_orb]
          by_cases ho : Quotient.mk orbRel (g : G ⧸ H) = o
          · rw [if_pos ho]
            have hrel : ∃ k : K, k.val • c = (g : G ⧸ H) :=
              Quotient.exact ((Quotient.out_eq o).trans ho.symm)
            rcases hrel with ⟨k₀, hk₀⟩
            symm
            rw [Finset.sum_eq_single (k₀ : K ⧸ L)]
            · change f₀.val (k₀.val⁻¹ * g) = r.val.val g
              dsimp only [f₀, singleCosetInd]
              have hk₀' : ((k₀.val⁻¹ * g : G) : G ⧸ H) = c := by
                have h1 := congrArg (k₀.val⁻¹ • ·) hk₀
                simpa using h1.symm
              rw [dif_pos hk₀']
              let hg1 : H := ⟨(Quotient.out c)⁻¹ * (k₀.val⁻¹ * g), QuotientGroup.leftRel_apply.mp (Quotient.exact'
                ((Quotient.out_eq c).trans hk₀'.symm))⟩
              rw [← r.val.2 (Quotient.out c) hg1]
              have hm1 : Quotient.out c * hg1.val = k₀.val⁻¹ * g := by simp [hg1]
              rw [hm1]
              exact congrFun (congrArg Subtype.val (r.2 k₀)) g
            · intro x _ hne
              induction x using Quotient.inductionOn' with
              | h k =>
                change f₀.val (k.val⁻¹ * g) = 0
                apply singleCosetInd_ne
                intro heq
                apply hne
                apply Quotient.sound'
                rw [QuotientGroup.leftRel_apply]
                change (k.val⁻¹ * k₀.val) • c = c
                rw [mul_smul, hk₀]
                exact heq
            · intro hnot; exact (hnot (Finset.mem_univ _)).elim
          · rw [if_neg ho]
            symm
            refine Finset.sum_eq_zero (fun x _ => ?_)
            induction x using Quotient.inductionOn' with
            | h k =>
              change f₀.val (k.val⁻¹ * g) = 0
              apply singleCosetInd_ne
              intro heq
              apply ho
              rw [← Quotient.out_eq o]
              exact Quotient.sound ⟨k⁻¹, by simpa using heq⟩
      have hr_mem : r ∈ properTransfers indAct := by
        rw [hr_eq_sum]
        exact AddSubgroup.sum_mem _ (fun o _ => hr_orb_mem o)
      have hf_eq : f = r + f_fix := by simp [r]
      rw [hf_eq]
      exact AddSubgroup.add_mem _ hr_mem hf_fix_mem
  exact ⟨AddEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩⟩

/-! ### Part 3: Non-subconjugate vanishing -/

private lemma geomFixed_vanishing (G M : Type) [Group G] [Fintype G] [AddCommGroup M]
    (H K : Subgroup G) (act : GAction H M)
    (hnsub : ∀ g : G, ∃ k : K, g⁻¹ * k.val * g ∉ H) :
    let : Fintype K := Fintype.ofFinite K
    Subsingleton (GeomFixed (resAction K (indAction H act))) := by
  let : Fintype K := Fintype.ofFinite K
  letI : ∀ q : FixedCosets G H K, Fintype (conjSubgroupInH q) := fun _ => Fintype.ofFinite _
  rcases geomFixed_splitting G M H K act with ⟨e⟩
  have hemp : IsEmpty (FixedCosets G H K) := by
    refine ⟨fun q => ?_⟩
    rcases hnsub (Quotient.out q.val) with ⟨k, hk⟩
    have hfix : ∀ k' : K, (Quotient.out q.val)⁻¹ * k'.val * Quotient.out q.val ∈ H :=
      (fixed_coset_iff H K (Quotient.out q.val)).mp (fun k' => by
        have hq : ((Quotient.out q.val : G) : G ⧸ H) = q.val := Quotient.out_eq q.val
        rw [hq]
        exact q.2 k')
    exact hk (hfix k)
  exact e.toEquiv.subsingleton

/-! ### Part 4: Concrete instantiation on `S₃` -/

private lemma s3_instantiation :
    let : Fintype (FixedCosets (Equiv.Perm (Fin 3)) s3Order2 s3Order2) := Fintype.ofFinite _
    let : Fintype (FixedCosets (Equiv.Perm (Fin 3)) s3Order3 s3Order3) := Fintype.ofFinite _
    let : Fintype s3Order2 := Fintype.ofFinite _
    let : Fintype s3Order3 := Fintype.ofFinite _
    Fintype.card (FixedCosets (Equiv.Perm (Fin 3)) s3Order2 s3Order2) = 1 ∧
    Nontrivial (GeomFixed (resAction s3Order2 (indAction s3Order2 (trivAction s3Order2 ℤ)))) ∧
    Subsingleton (GeomFixed (resAction s3Order3 (indAction s3Order2 (trivAction s3Order2 ℤ)))) ∧
    Fintype.card (FixedCosets (Equiv.Perm (Fin 3)) s3Order3 s3Order3) = 2 := by
  let : Fintype (FixedCosets (Equiv.Perm (Fin 3)) s3Order2 s3Order2) := Fintype.ofFinite _
  let : Fintype (FixedCosets (Equiv.Perm (Fin 3)) s3Order3 s3Order3) := Fintype.ofFinite _
  let : Fintype s3Order2 := Fintype.ofFinite _
  let : Fintype s3Order3 := Fintype.ofFinite _
  let τ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
  let σ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2
  have hτ_sq : τ * τ = 1 := by decide
  have hmem_H2 : ∀ g : Equiv.Perm (Fin 3), g ∈ s3Order2 ↔ g = 1 ∨ g = τ := by
    intro g
    constructor
    · rintro ⟨n, rfl⟩
      dsimp only
      rcases Int.emod_two_eq_zero_or_one n with h | h
      · left
        have : n = 2 * (n / 2) := by omega
        rw [this, zpow_mul]
        have h2 : τ ^ (2 : ℤ) = 1 := by decide
        rw [h2, one_zpow]
      · right
        have : n = 2 * (n / 2) + 1 := by omega
        rw [this, zpow_add, zpow_mul, zpow_one]
        have h2 : τ ^ (2 : ℤ) = 1 := by decide
        rw [h2, one_zpow, one_mul]
    · rintro (rfl | rfl)
      · exact s3Order2.one_mem
      · exact Subgroup.mem_zpowers τ
  have hmem_H3 : ∀ g : Equiv.Perm (Fin 3), g ∈ s3Order3 ↔ g = 1 ∨ g = σ ∨ g = σ * σ := by
    intro g
    constructor
    · rintro ⟨n, rfl⟩
      dsimp only
      have h3 : σ ^ (3 : ℤ) = 1 := by decide
      have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hmod with h | h | h
      · left
        have : n = 3 * (n / 3) := by omega
        rw [this, zpow_mul, h3, one_zpow]
      · right; left
        have : n = 3 * (n / 3) + 1 := by omega
        rw [this, zpow_add, zpow_mul, h3, one_zpow, one_mul, zpow_one]
      · right; right
        change σ ^ n = σ * σ
        have : n = 3 * (n / 3) + 2 := by omega
        rw [this, zpow_add, zpow_mul, h3, one_zpow, one_mul]
        decide
    · rintro (rfl | rfl | rfl)
      · exact s3Order3.one_mem
      · exact Subgroup.mem_zpowers σ
      · exact s3Order3.mul_mem (Subgroup.mem_zpowers σ) (Subgroup.mem_zpowers σ)
  -- Part 4a: card (FixedCosets S3 H2 H2) = 1
  have hcard2 : Fintype.card (FixedCosets (Equiv.Perm (Fin 3)) s3Order2 s3Order2) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨(1 : Equiv.Perm (Fin 3)), fun k => ?_⟩, fun q => ?_⟩
    · rw [smul_coset_eq_iff]; simp [s3Order2.inv_mem k.2]
    · apply Subtype.ext
      rcases q with ⟨c, hc⟩
      induction c using Quotient.inductionOn' with
      | h g =>
        change (g : Equiv.Perm (Fin 3) ⧸ s3Order2) = ((1 : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) ⧸ s3Order2)
        rw [QuotientGroup.eq]
        have h1 : g⁻¹ * τ * g ∈ s3Order2 :=
          (fixed_coset_iff s3Order2 s3Order2 g).mp hc ⟨τ, Subgroup.mem_zpowers τ⟩
        rw [hmem_H2] at h1
        have hnorm2 : ∀ g : Equiv.Perm (Fin 3),
            (g⁻¹ * τ * g = 1 ∨ g⁻¹ * τ * g = τ) → (g = 1 ∨ g = τ) := by decide
        have hg_in : g ∈ s3Order2 := (hmem_H2 g).mpr (hnorm2 g h1)
        simpa using s3Order2.inv_mem hg_in
  -- Part 4b: Nontrivial GeomFixed for H2
  have hnontriv : Nontrivial (GeomFixed (resAction s3Order2 (indAction s3Order2 (trivAction s3Order2 ℤ)))) := by
    letI : ∀ q : FixedCosets (Equiv.Perm (Fin 3)) s3Order2 s3Order2, Fintype (conjSubgroupInH q) :=
      fun _ => Fintype.ofFinite _
    rcases geomFixed_splitting (Equiv.Perm (Fin 3)) ℤ s3Order2 s3Order2 (trivAction s3Order2 ℤ) with ⟨e⟩
    let q0 : FixedCosets (Equiv.Perm (Fin 3)) s3Order2 s3Order2 :=
      ⟨(1 : Equiv.Perm (Fin 3)), fun k => by rw [smul_coset_eq_iff]; simp [s3Order2.inv_mem k.2]⟩
    -- Show GeomFixed (conjAction (trivAction s3Order2 ℤ) q0) is Nontrivial
    have hq0_nontriv : Nontrivial (GeomFixed (conjAction (trivAction s3Order2 ℤ) q0)) := by
      let oneFixed : fixedSubgroup (conjAction (trivAction s3Order2 ℤ) q0) := ⟨1, fun _ => rfl⟩
      refine ⟨⟨QuotientAddGroup.mk oneFixed, 0, ?_⟩⟩
      intro hzero
      change QuotientAddGroup.mk oneFixed = (0 : fixedSubgroup (conjAction (trivAction s3Order2 ℤ) q0) ⧸
        properTransfers (conjAction (trivAction s3Order2 ℤ) q0)) at hzero
      rw [QuotientAddGroup.eq_zero_iff] at hzero
      -- Every element of properTransfers has even .val!
      have heven : ∀ x ∈ properTransfers (conjAction (trivAction s3Order2 ℤ) q0), (2 : ℤ) ∣ x.val := by
        intro x hx
        refine AddSubgroup.closure_induction (p := fun y _ => (2 : ℤ) ∣ y.val) ?_ ?_ ?_ ?_ hx
        · rintro y ⟨L, hLne, m, _, hy⟩
          rw [hy]
          unfold transfer
          let : Fintype (conjSubgroupInH q0 ⧸ L) := Fintype.ofFinite _
          have hsum : (∑ _ : conjSubgroupInH q0 ⧸ L, m) =
              (Fintype.card (conjSubgroupInH q0 ⧸ L) : ℤ) * m := by
            simp [Finset.sum_const, nsmul_eq_mul]
          have hcard_q0 : Fintype.card (conjSubgroupInH q0) = 2 := by
            have heq : Fintype.card (conjSubgroupInH q0) = Fintype.card s3Order2 :=
              Fintype.card_congr (conjEquiv q0).symm.toEquiv
            rw [heq]
            have heq2 : Fintype.card s3Order2 = 2 := by
              let e2 : s3Order2 ≃ Bool :=
                { toFun := fun x => decide (x.val = τ)
                  invFun := fun b => if b then ⟨τ, Subgroup.mem_zpowers τ⟩ else ⟨1, s3Order2.one_mem⟩
                  left_inv := fun ⟨x, hx⟩ => by
                    have hne : (1 : Equiv.Perm (Fin 3)) ≠ τ := by decide
                    rcases (hmem_H2 x).mp hx with rfl | rfl <;> apply Subtype.ext <;> simp [τ, hne]
                  right_inv := fun b => by cases b <;> decide }
              rw [Fintype.card_congr e2]; decide
            exact heq2
          let : Fintype L := Fintype.ofFinite L
          have hcard_L : Fintype.card L = 1 := by
            have hle : Fintype.card L ≤ 2 := by
              have : Fintype.card L ≤ Fintype.card (conjSubgroupInH q0) :=
                Fintype.card_le_of_injective Subtype.val Subtype.val_injective
              omega
            have hpos : 0 < Fintype.card L := Fintype.card_pos
            have hne2 : Fintype.card L ≠ 2 := by
              intro h2
              apply hLne
              rw [eq_top_iff]
              have hsurj : Function.Surjective (Subtype.val : L → conjSubgroupInH q0) :=
                (Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, by omega⟩ |>.2
              intro x _
              rcases hsurj x with ⟨⟨y, hy⟩, rfl⟩
              exact hy
            omega
          have hcard_quot : Fintype.card (conjSubgroupInH q0 ⧸ L) = 2 := by
            have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup L
            simp only [Nat.card_eq_fintype_card] at hmul
            rw [hcard_L, hcard_q0, mul_one] at hmul
            exact hmul.symm
          have hval : (∑ c : conjSubgroupInH q0 ⧸ L,
              Quotient.liftOn' c (fun k => (conjAction (trivAction s3Order2 ℤ) q0).smul k m) (fun _ _ _ => rfl)) =
              (Fintype.card (conjSubgroupInH q0 ⧸ L) : ℤ) * m := by
            have : ∀ c : conjSubgroupInH q0 ⧸ L,
                Quotient.liftOn' c (fun k => (conjAction (trivAction s3Order2 ℤ) q0).smul k m)
                  (fun k₁ k₂ h => rfl) = m := fun c => by
              induction c using Quotient.inductionOn' with | h k => rfl
            simp [this, Finset.sum_const, nsmul_eq_mul]
          rw [hval, hcard_quot]
          exact dvd_mul_right 2 m
        · exact dvd_zero 2
        · intro a b _ _ ha hb; exact dvd_add ha hb
        · intro a _ ha; exact dvd_neg.mpr ha
      have h21 : (2 : ℤ) ∣ 1 := heven oneFixed hzero
      omega
    rcases hq0_nontriv with ⟨a, b, hab⟩
    refine ⟨⟨e.symm (fun q => if h : q = q0 then h ▸ a else 0),
             e.symm (fun q => if h : q = q0 then h ▸ b else 0), ?_⟩⟩
    intro heq
    have h1 := congrFun (e.symm.injective heq) q0
    simp at h1
    exact hab h1
  -- Part 4c: Subsingleton GeomFixed for H3 on Ind_{H2}(Z)
  have hvanish : Subsingleton (GeomFixed (resAction s3Order3 (indAction s3Order2 (trivAction s3Order2 ℤ)))) := by
    apply geomFixed_vanishing
    intro g
    refine ⟨⟨σ, Subgroup.mem_zpowers σ⟩, ?_⟩
    rw [hmem_H2]
    revert g; decide
  -- Part 4d: card (FixedCosets S3 H3 H3) = 2
  have hcard3 : Fintype.card (FixedCosets (Equiv.Perm (Fin 3)) s3Order3 s3Order3) = 2 := by
    have hnorm3' : ∀ g k : Equiv.Perm (Fin 3),
        (k = 1 ∨ k = σ ∨ k = σ * σ) →
        (g⁻¹ * k * g = 1 ∨ g⁻¹ * k * g = σ ∨ g⁻¹ * k * g = σ * σ) := by decide
    have hnorm3 : ∀ g : Equiv.Perm (Fin 3), ∀ k : s3Order3, g⁻¹ * k.val * g ∈ s3Order3 := fun g k =>
      (hmem_H3 _).mpr (hnorm3' g k.val ((hmem_H3 k.val).mp k.2))
    let e3 : FixedCosets (Equiv.Perm (Fin 3)) s3Order3 s3Order3 ≃ Bool :=
      { toFun := fun q => decide (Quotient.out q.val ∈ s3Order3)
        invFun := fun b =>
          if b then
            ⟨((1 : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) ⧸ s3Order3), (fixed_coset_iff s3Order3 s3Order3 1).mpr (hnorm3 1)⟩
          else
            ⟨(τ : Equiv.Perm (Fin 3) ⧸ s3Order3), (fixed_coset_iff s3Order3 s3Order3 τ).mpr (hnorm3 τ)⟩
        left_inv := fun q => by
          apply Subtype.ext
          have h1 : ∀ g : Equiv.Perm (Fin 3), g ∈ s3Order3 ∨ τ⁻¹ * g ∈ s3Order3 := by
            intro g; simp only [hmem_H3]; revert g; decide
          by_cases hmem : Quotient.out q.val ∈ s3Order3
          · simp [hmem]
            rw [← Quotient.out_eq q.val]
            change ((1 : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) ⧸ s3Order3) =
              ((Quotient.out q.val : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) ⧸ s3Order3)
            rw [QuotientGroup.eq]
            simpa using hmem
          · simp [hmem]
            rw [← Quotient.out_eq q.val]
            change (τ : Equiv.Perm (Fin 3) ⧸ s3Order3) =
              ((Quotient.out q.val : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) ⧸ s3Order3)
            rw [QuotientGroup.eq]
            rcases h1 (Quotient.out q.val) with h | h
            · exact (hmem h).elim
            · exact h
        right_inv := fun b => by
          cases b with
          | true =>
            simp only [ite_true, decide_eq_true_eq]
            have h1 : ((Quotient.out ((1 : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) ⧸ s3Order3) : Equiv.Perm (Fin 3)) :
                Equiv.Perm (Fin 3) ⧸ s3Order3) = ((1 : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) ⧸ s3Order3) := Quotient.out_eq _
            rw [QuotientGroup.eq] at h1
            simpa using s3Order3.inv_mem h1
          | false =>
            simp only [Bool.false_eq_true, ite_false, decide_eq_false_iff_not]
            intro hmem
            have h1 : ((Quotient.out ((τ : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) ⧸ s3Order3) : Equiv.Perm (Fin 3)) :
                Equiv.Perm (Fin 3) ⧸ s3Order3) = (τ : Equiv.Perm (Fin 3) ⧸ s3Order3) := Quotient.out_eq _
            rw [QuotientGroup.eq] at h1
            have hτ_in : τ ∈ s3Order3 := by
              have h2 := s3Order3.mul_mem hmem h1
              simpa using h2
            have hτ_not : τ ∉ s3Order3 := by rw [hmem_H3]; decide
            exact hτ_not hτ_in }
    rw [Fintype.card_congr e3]; decide
  exact ⟨hcard2, hnontriv, hvanish, hcard3⟩

theorem OMA.solution : type_of% @OMA.S_mo_371653.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ _ H K g
    exact ⟨fixed_coset_iff H K g, fixed_coset_self_iff_normalizer H g⟩
  · exact geomFixed_splitting
  · exact geomFixed_vanishing
  · exact s3_instantiation
