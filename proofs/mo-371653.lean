import OMAStatements.S_mo_371653

namespace OMA.S_mo_371653

open scoped Classical

/-! ### 1. Basic properties of `GAction`, `transfer`, and `FixedCosets` -/

private theorem smul_zero_of_action {G M : Type} [Group G] [AddCommGroup M]
    (act : GAction G M) (g : G) : act.smul g 0 = 0 := by
  have h := act.smul_add g 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private theorem smul_sum_of_action {G M ι : Type} [Group G] [AddCommGroup M]
    (act : GAction G M) (g : G) (s : Finset ι) (f : ι → M) :
    act.smul g (∑ i ∈ s, f i) = ∑ i ∈ s, act.smul g (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [smul_zero_of_action]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, act.smul_add, ih]

private theorem fixed_coset_iff {G : Type} [Group G] (H K : Subgroup G) (g : G) :
    (∀ k : K, k.val • (g : G ⧸ H) = (g : G ⧸ H)) ↔ ∀ k : K, g⁻¹ * k.val * g ∈ H := by
  constructor
  · intro h k
    have hk := h k
    change ((k.val * g : G) : G ⧸ H) = (g : G ⧸ H) at hk
    have hmem : (k.val * g)⁻¹ * g ∈ H := QuotientGroup.eq.mp hk
    have hinv : ((k.val * g)⁻¹ * g)⁻¹ ∈ H := H.inv_mem hmem
    have heq : ((k.val * g)⁻¹ * g)⁻¹ = g⁻¹ * k.val * g := by group
    exact heq ▸ hinv
  · intro h k
    change ((k.val * g : G) : G ⧸ H) = (g : G ⧸ H)
    apply QuotientGroup.eq.mpr
    have hinv : (g⁻¹ * k.val * g)⁻¹ ∈ H := H.inv_mem (h k)
    have heq : (g⁻¹ * k.val * g)⁻¹ = (k.val * g)⁻¹ * g := by group
    exact heq ▸ hinv

private theorem fixed_coset_normalizer_iff {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (g : G) :
    (∀ h : H, h.val • (g : G ⧸ H) = (g : G ⧸ H)) ↔ g ∈ Subgroup.normalizer (H : Set G) := by
  rw [fixed_coset_iff]
  constructor
  · intro hsub
    have hconj_mem : ∀ x : G, x ∈ H → g⁻¹ * x * g ∈ H := fun x hx => hsub ⟨x, hx⟩
    let φ : H → H := fun x => ⟨g⁻¹ * x.val * g, hconj_mem x.val x.property⟩
    have hinj : Function.Injective φ := fun a b hab => by
      have hval : g⁻¹ * a.val * g = g⁻¹ * b.val * g := congrArg Subtype.val hab
      exact Subtype.ext (mul_left_cancel (mul_right_cancel hval))
    have hsurj : Function.Surjective φ := Finite.surjective_of_injective hinj
    rw [Subgroup.mem_normalizer_iff]
    intro x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := hsurj ⟨x, hx⟩
      have hyval : g⁻¹ * y.val * g = x := congrArg Subtype.val hy
      have heq : g * x * g⁻¹ = y.val := by rw [← hyval]; group
      exact heq ▸ y.property
    · intro hgx
      have h1 := hconj_mem (g * x * g⁻¹) hgx
      have heq : g⁻¹ * (g * x * g⁻¹) * g = x := by group
      exact heq ▸ h1
  · intro hnorm h
    rw [Subgroup.mem_normalizer_iff] at hnorm
    have h1 : g * (g⁻¹ * h.val * g) * g⁻¹ = h.val := by group
    exact (hnorm (g⁻¹ * h.val * g)).mpr (h1.symm ▸ h.property)

/-! ### 2. Conjugation isomorphism and Mackey geometric fixed-points splitting -/

private theorem fixedCoset_conj_mem {G : Type} [Group G] {H K : Subgroup G}
    (q : FixedCosets G H K) (k : K) :
    (Quotient.out q.val)⁻¹ * k.val * (Quotient.out q.val) ∈ H := by
  let g : G := Quotient.out q.val
  have hq : (g : G ⧸ H) = q.val := Quotient.out_eq q.val
  have hfix : ∀ k' : K, k'.val • (g : G ⧸ H) = (g : G ⧸ H) := by
    intro k'
    rw [hq]
    exact q.property k'
  exact (fixed_coset_iff H K g).mp hfix k

private noncomputable def conjEquiv {G : Type} [Group G] {H K : Subgroup G}
    (q : FixedCosets G H K) : K ≃* conjSubgroupInH q where
  toFun := fun k =>
    ⟨⟨(Quotient.out q.val)⁻¹ * k.val * (Quotient.out q.val), fixedCoset_conj_mem q k⟩, by
      change (Quotient.out q.val) * ((Quotient.out q.val)⁻¹ * k.val * (Quotient.out q.val)) *
          (Quotient.out q.val)⁻¹ ∈ K
      have heq : (Quotient.out q.val) * ((Quotient.out q.val)⁻¹ * k.val * (Quotient.out q.val)) *
          (Quotient.out q.val)⁻¹ = k.val := by group
      rw [heq]
      exact k.property⟩
  invFun := fun h =>
    ⟨(Quotient.out q.val) * h.val.val * (Quotient.out q.val)⁻¹, h.property⟩
  left_inv := fun k => by
    apply Subtype.ext
    change (Quotient.out q.val) * ((Quotient.out q.val)⁻¹ * k.val * (Quotient.out q.val)) *
        (Quotient.out q.val)⁻¹ = k.val
    group
  right_inv := fun h => by
    apply Subtype.ext
    apply Subtype.ext
    change (Quotient.out q.val)⁻¹ * ((Quotient.out q.val) * h.val.val * (Quotient.out q.val)⁻¹) *
        (Quotient.out q.val) = h.val.val
    group
  map_mul' := fun k₁ k₂ => by
    apply Subtype.ext
    apply Subtype.ext
    change (Quotient.out q.val)⁻¹ * (k₁.val * k₂.val) * (Quotient.out q.val) =
      ((Quotient.out q.val)⁻¹ * k₁.val * (Quotient.out q.val)) *
      ((Quotient.out q.val)⁻¹ * k₂.val * (Quotient.out q.val))
    group

/-- Evaluation at `g = Quotient.out q.val` from `(Res^G_K Ind^G_H M)^K` to `M^{g⁻¹ K g}`. -/
private noncomputable def evalAtFixed {G M : Type} [Group G] [AddCommGroup M]
    {H K : Subgroup G} (act : GAction H M) (q : FixedCosets G H K) :
    fixedSubgroup (resAction K (indAction H act)) →+ fixedSubgroup (conjAction act q) where
  toFun := fun f =>
    ⟨f.val.val (Quotient.out q.val), fun h => by
      let k : K := (conjEquiv q).symm h
      have hfix := congrFun (congrArg Subtype.val (f.property k)) (Quotient.out q.val)
      change f.val.val (k.val⁻¹ * Quotient.out q.val) = f.val.val (Quotient.out q.val) at hfix
      have hmul : k.val⁻¹ * Quotient.out q.val = Quotient.out q.val * h.val⁻¹.val := by
        change ((Quotient.out q.val) * h.val.val * (Quotient.out q.val)⁻¹)⁻¹ * Quotient.out q.val =
          Quotient.out q.val * h.val.val⁻¹
        group
      rw [hmul, f.val.property (Quotient.out q.val) h.val⁻¹] at hfix
      rw [inv_inv] at hfix
      exact hfix⟩
  map_zero' := rfl
  map_add' := fun _ _ => rfl

private theorem evalAtFixed_transfer {G M : Type} [Group G] [Fintype G] [AddCommGroup M]
    {H K : Subgroup G} (act : GAction H M) (q : FixedCosets G H K)
    [Fintype K] [Fintype (conjSubgroupInH q)]
    (L : Subgroup K) (f : indSubgroup H act)
    (hf : ∀ l : L, (resAction K (indAction H act)).smul l.val f = f) :
    let L' : Subgroup (conjSubgroupInH q) := L.map (conjEquiv q).toMonoidHom
    ∃ (hm : ∀ l' : L', (conjAction act q).smul l'.val (f.val (Quotient.out q.val)) =
          f.val (Quotient.out q.val)),
      (transfer (resAction K (indAction H act)) L f hf).val (Quotient.out q.val) =
        transfer (conjAction act q) L' (f.val (Quotient.out q.val)) hm := by
  intro L'
  have hm : ∀ l' : L', (conjAction act q).smul l'.val (f.val (Quotient.out q.val)) =
      f.val (Quotient.out q.val) := by
    rintro ⟨h, ⟨l, hl, rfl⟩⟩
    have hfl := congrFun (congrArg Subtype.val (hf ⟨l, hl⟩)) (Quotient.out q.val)
    change f.val (l.val⁻¹ * Quotient.out q.val) = f.val (Quotient.out q.val) at hfl
    have hmul : l.val⁻¹ * Quotient.out q.val =
        Quotient.out q.val * ((conjEquiv q l).val⁻¹).val := by
      change l.val⁻¹ * Quotient.out q.val =
        Quotient.out q.val * ((Quotient.out q.val)⁻¹ * l.val * (Quotient.out q.val))⁻¹
      group
    rw [hmul, f.property (Quotient.out q.val) (conjEquiv q l).val⁻¹] at hfl
    simpa [conjAction, resAction] using hfl
  refine ⟨hm, ?_⟩
  let g := Quotient.out q.val
  let eQ : (K ⧸ L) ≃ (conjSubgroupInH q ⧸ L') :=
    { toFun := Quotient.lift (fun k : K => (conjEquiv q k : conjSubgroupInH q ⧸ L'))
        (fun k₁ k₂ hk => by
          apply QuotientGroup.eq.mpr
          have hmem : k₁⁻¹ * k₂ ∈ L := QuotientGroup.leftRel_apply.mp hk
          exact ⟨k₁⁻¹ * k₂, hmem, by simp [map_mul, map_inv]⟩)
      invFun := Quotient.lift (fun h : conjSubgroupInH q => ((conjEquiv q).symm h : K ⧸ L))
        (fun h₁ h₂ hh => by
          apply QuotientGroup.eq.mpr
          have hmem : h₁⁻¹ * h₂ ∈ L' := QuotientGroup.leftRel_apply.mp hh
          rcases hmem with ⟨l, hl, hleq⟩
          have hsym : (conjEquiv q).symm h₁⁻¹ * (conjEquiv q).symm h₂ = l := by
            rw [← map_mul, ← hleq]
            exact (conjEquiv q).symm_apply_apply l
          rw [map_inv] at hsym
          exact hsym ▸ hl)
      left_inv := fun c => Quotient.inductionOn' c fun k => by
        change ((conjEquiv q).symm (conjEquiv q k) : K ⧸ L) = (k : K ⧸ L)
        rw [(conjEquiv q).symm_apply_apply]
      right_inv := fun c => Quotient.inductionOn' c fun h => by
        change (conjEquiv q ((conjEquiv q).symm h) : conjSubgroupInH q ⧸ L') =
          (h : conjSubgroupInH q ⧸ L')
        rw [(conjEquiv q).apply_symm_apply] }
  unfold transfer
  have hval_sum : ∀ (s : Finset (K ⧸ L)) (F : (K ⧸ L) → indSubgroup H act),
      (∑ c ∈ s, F c).val g = ∑ c ∈ s, (F c).val g := by
    intro s F
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact congrArg (fun t => (F a).val g + t) ih
  rw [hval_sum]
  convert Fintype.sum_equiv eQ _ _ fun c => ?_
  refine Quotient.inductionOn' c fun k => ?_
  change f.val (k.val⁻¹ * g) = (conjAction act q).smul (conjEquiv q k) (f.val g)
  have hmul : k.val⁻¹ * g = g * ((conjEquiv q k).val⁻¹).val := by
    change k.val⁻¹ * g = g * (g⁻¹ * k.val * g)⁻¹
    group
  rw [hmul, f.property g (conjEquiv q k).val⁻¹]
  simp [conjAction, resAction]

private theorem evalAtFixed_maps_proper {G M : Type} [Group G] [Fintype G] [AddCommGroup M]
    {H K : Subgroup G} (act : GAction H M) (q : FixedCosets G H K)
    [Fintype K] [Fintype (conjSubgroupInH q)] :
    properTransfers (resAction K (indAction H act)) ≤
      (properTransfers (conjAction act q)).comap (evalAtFixed act q) := by
  unfold properTransfers
  rw [AddSubgroup.closure_le]
  rintro x ⟨L, hL, f, hf, hx⟩
  let L' : Subgroup (conjSubgroupInH q) := L.map (conjEquiv q).toMonoidHom
  have hL' : L' ≠ ⊤ := by
    intro htop
    apply hL
    ext k
    simp only [Subgroup.mem_top, iff_true]
    have hmem : conjEquiv q k ∈ L' := htop.symm ▸ Subgroup.mem_top _
    rcases hmem with ⟨l, hl, hleq⟩
    exact ((conjEquiv q).injective hleq) ▸ hl
  obtain ⟨hm, heq⟩ := evalAtFixed_transfer act q L f hf
  refine AddSubgroup.subset_closure ⟨L', hL', f.val (Quotient.out q.val), hm, ?_⟩
  change x.val.val (Quotient.out q.val) = _
  rw [hx, heq]

/-- Indicator function in `Ind^G_H(M)` supported on a single coset `gH`. -/
private noncomputable def cosetIndRaw {G M : Type} [Group G] [AddCommGroup M]
    {H : Subgroup G} (act : GAction H M) (g : G) (m : M) : indSubgroup H act :=
  ⟨fun x =>
    if hx : g⁻¹ * x ∈ H then act.smul ⟨g⁻¹ * x, hx⟩⁻¹ m else 0,
   fun x h => by
    dsimp only
    by_cases hx : g⁻¹ * x ∈ H
    · have hxh : g⁻¹ * (x * h.val) ∈ H := by
        have : g⁻¹ * (x * h.val) = (g⁻¹ * x) * h.val := by group
        rw [this]
        exact H.mul_mem hx h.property
      rw [dif_pos hxh, dif_pos hx]
      have heq : (⟨g⁻¹ * (x * h.val), hxh⟩ : H)⁻¹ = h⁻¹ * (⟨g⁻¹ * x, hx⟩ : H)⁻¹ := by
        apply Subtype.ext
        change (g⁻¹ * (x * h.val))⁻¹ = h.val⁻¹ * (g⁻¹ * x)⁻¹
        group
      rw [heq, act.mul_smul]
    · have hxh : g⁻¹ * (x * h.val) ∉ H := by
        intro hmem
        apply hx
        have : g⁻¹ * x = (g⁻¹ * (x * h.val)) * h.val⁻¹ := by group
        rw [this]
        exact H.mul_mem hmem (H.inv_mem h.property)
      rw [dif_neg hxh, dif_neg hx, smul_zero_of_action]⟩

private theorem cosetIndRaw_apply_self {G M : Type} [Group G] [AddCommGroup M]
    {H : Subgroup G} (act : GAction H M) (g : G) (m : M) :
    (cosetIndRaw act g m).val g = m := by
  change (if hx : g⁻¹ * g ∈ H then act.smul ⟨g⁻¹ * g, hx⟩⁻¹ m else 0) = m
  have h1 : g⁻¹ * g ∈ H := by simp
  rw [dif_pos h1]
  have heq : (⟨g⁻¹ * g, h1⟩ : H)⁻¹ = 1 := by apply Subtype.ext; simp
  rw [heq, act.one_smul]

private theorem cosetIndRaw_apply_ne {G M : Type} [Group G] [AddCommGroup M]
    {H : Subgroup G} (act : GAction H M) {g x : G} (hneq : (x : G ⧸ H) ≠ (g : G ⧸ H)) (m : M) :
    (cosetIndRaw act g m).val x = 0 := by
  have hnot : g⁻¹ * x ∉ H := fun hmem => hneq (QuotientGroup.eq.mpr hmem).symm
  change (if hx : g⁻¹ * x ∈ H then _ else 0) = 0
  rw [dif_neg hnot]

private theorem cosetIndRaw_smul_fixed {G M : Type} [Group G] [AddCommGroup M]
    {H : Subgroup G} (act : GAction H M) (g k : G) (m : M)
    (hkH : g⁻¹ * k * g ∈ H) (hm : act.smul ⟨g⁻¹ * k * g, hkH⟩ m = m) :
    (indAction H act).smul k (cosetIndRaw act g m) = cosetIndRaw act g m := by
  apply Subtype.ext
  funext x
  change (if hx : g⁻¹ * (k⁻¹ * x) ∈ H then act.smul ⟨g⁻¹ * (k⁻¹ * x), hx⟩⁻¹ m else 0) =
    if hx : g⁻¹ * x ∈ H then act.smul ⟨g⁻¹ * x, hx⟩⁻¹ m else 0
  have hiff : g⁻¹ * (k⁻¹ * x) ∈ H ↔ g⁻¹ * x ∈ H := by
    have hmul : g⁻¹ * (k⁻¹ * x) = (g⁻¹ * k * g)⁻¹ * (g⁻¹ * x) := by group
    rw [hmul]
    exact H.mul_mem_cancel_left (H.inv_mem hkH)
  by_cases hx : g⁻¹ * x ∈ H
  · have hkx : g⁻¹ * (k⁻¹ * x) ∈ H := hiff.mpr hx
    rw [dif_pos hkx, dif_pos hx]
    have heq : (⟨g⁻¹ * (k⁻¹ * x), hkx⟩ : H)⁻¹ =
        (⟨g⁻¹ * x, hx⟩ : H)⁻¹ * ⟨g⁻¹ * k * g, hkH⟩ := by
      apply Subtype.ext
      change (g⁻¹ * (k⁻¹ * x))⁻¹ = (g⁻¹ * x)⁻¹ * (g⁻¹ * k * g)
      group
    rw [heq, act.mul_smul, hm]
  · rw [dif_neg (mt hiff.mp hx), dif_neg hx]

/-- Indicator homomorphism `M^{g⁻¹ K g} → (Res^G_K Ind^G_H M)^K` supported on `q = gH`. -/
private noncomputable def cosetInd {G M : Type} [Group G] [AddCommGroup M]
    {H K : Subgroup G} (act : GAction H M) (q : FixedCosets G H K) :
    fixedSubgroup (conjAction act q) →+ fixedSubgroup (resAction K (indAction H act)) where
  toFun := fun m =>
    ⟨cosetIndRaw act (Quotient.out q.val) m.val, fun k =>
      cosetIndRaw_smul_fixed act (Quotient.out q.val) k.val m.val
        (fixedCoset_conj_mem q k) (m.property (conjEquiv q k))⟩
  map_zero' := by
    apply Subtype.ext; apply Subtype.ext; funext x
    change (if hx : _ then act.smul _ 0 else 0) = 0
    split_ifs
    · exact smul_zero_of_action act _
    · rfl
  map_add' := fun m₁ m₂ => by
    apply Subtype.ext; apply Subtype.ext; funext x
    change (if hx : _ then act.smul _ (m₁.val + m₂.val) else 0) =
      (if hx : _ then act.smul _ m₁.val else 0) + (if hx : _ then act.smul _ m₂.val else 0)
    split_ifs
    · exact act.smul_add _ _ _
    · simp

private theorem cosetInd_maps_proper {G M : Type} [Group G] [Fintype G] [AddCommGroup M]
    {H K : Subgroup G} (act : GAction H M) (q : FixedCosets G H K)
    [Fintype K] [Fintype (conjSubgroupInH q)] :
    properTransfers (conjAction act q) ≤
      (properTransfers (resAction K (indAction H act))).comap (cosetInd act q) := by
  unfold properTransfers
  rw [AddSubgroup.closure_le]
  rintro y ⟨L', hL', v, hv, hy⟩
  let L : Subgroup K := L'.comap (conjEquiv q).toMonoidHom
  have hL : L ≠ ⊤ := by
    intro htop
    apply hL'
    ext h
    simp only [Subgroup.mem_top, iff_true]
    have hmem : (conjEquiv q).symm h ∈ L := htop.symm ▸ Subgroup.mem_top _
    change conjEquiv q ((conjEquiv q).symm h) ∈ L' at hmem
    rwa [(conjEquiv q).apply_symm_apply] at hmem
  let g := Quotient.out q.val
  let f₀ : indSubgroup H act := cosetIndRaw act g v
  have hf₀ : ∀ l : L, (resAction K (indAction H act)).smul l.val f₀ = f₀ := by
    intro l
    exact cosetIndRaw_smul_fixed act g l.val.val v (fixedCoset_conj_mem q l.val)
      (hv ⟨conjEquiv q l.val, l.property⟩)
  refine AddSubgroup.subset_closure ⟨L, hL, f₀, hf₀, ?_⟩
  apply Subtype.ext
  funext x
  have hval_sum : ∀ (s : Finset (K ⧸ L)) (F : (K ⧸ L) → indSubgroup H act),
      (∑ c ∈ s, F c).val x = ∑ c ∈ s, (F c).val x := by
    intro s F
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact congrArg (fun t => (F a).val x + t) ih
  change (cosetIndRaw act g y.val).val x = (transfer (resAction K (indAction H act)) L f₀ hf₀).val x
  unfold transfer
  rw [hval_sum]
  by_cases hx : g⁻¹ * x ∈ H
  · let eQ : (conjSubgroupInH q ⧸ L') ≃ (K ⧸ L) :=
      { toFun := Quotient.lift (fun h : conjSubgroupInH q => ((conjEquiv q).symm h : K ⧸ L))
          (fun h₁ h₂ hh => by
            apply QuotientGroup.eq.mpr
            have hmem : h₁⁻¹ * h₂ ∈ L' := QuotientGroup.leftRel_apply.mp hh
            change conjEquiv q (((conjEquiv q).symm h₁)⁻¹ * (conjEquiv q).symm h₂) ∈ L'
            simp [map_mul, map_inv, hmem])
        invFun := Quotient.lift (fun k : K => (conjEquiv q k : conjSubgroupInH q ⧸ L'))
          (fun k₁ k₂ hk => by
            apply QuotientGroup.eq.mpr
            have hmem : k₁⁻¹ * k₂ ∈ L := QuotientGroup.leftRel_apply.mp hk
            change (conjEquiv q k₁)⁻¹ * conjEquiv q k₂ ∈ L'
            rw [← map_inv, ← map_mul]
            exact hmem)
        left_inv := fun c => Quotient.inductionOn' c fun h => by
          change (conjEquiv q ((conjEquiv q).symm h) : conjSubgroupInH q ⧸ L') = _
          rw [(conjEquiv q).apply_symm_apply]
        right_inv := fun c => Quotient.inductionOn' c fun k => by
          change ((conjEquiv q).symm (conjEquiv q k) : K ⧸ L) = _
          rw [(conjEquiv q).symm_apply_apply] }
    change (if hx' : g⁻¹ * x ∈ H then act.smul ⟨g⁻¹ * x, hx'⟩⁻¹ y.val else 0) = _
    rw [dif_pos hx, hy]
    unfold transfer
    rw [smul_sum_of_action]
    convert Fintype.sum_equiv eQ _ _ fun c => ?_
    refine Quotient.inductionOn' c fun h => ?_
    let k := (conjEquiv q).symm h
    have hkx : g⁻¹ * (k.val⁻¹ * x) ∈ H := by
      have : g⁻¹ * (k.val⁻¹ * x) = h.val.val⁻¹ * (g⁻¹ * x) := by
        change g⁻¹ * ((g * h.val.val * g⁻¹)⁻¹ * x) = h.val.val⁻¹ * (g⁻¹ * x)
        group
      rw [this]
      exact H.mul_mem (H.inv_mem h.val.property) hx
    change act.smul ⟨g⁻¹ * x, hx⟩⁻¹ (act.smul h.val v) =
      if hmem : g⁻¹ * (k.val⁻¹ * x) ∈ H then act.smul ⟨g⁻¹ * (k.val⁻¹ * x), hmem⟩⁻¹ v else 0
    rw [dif_pos hkx, ← act.mul_smul]
    congr 1
    apply Subtype.ext
    change (g⁻¹ * x)⁻¹ * h.val.val = (g⁻¹ * ((g * h.val.val * g⁻¹)⁻¹ * x))⁻¹
    group
  · change (if hmem : g⁻¹ * x ∈ H then _ else 0) = _
    rw [dif_neg hx]
    symm
    refine Finset.sum_eq_zero fun c _ => ?_
    refine Quotient.inductionOn' c fun k => ?_
    have hkx : g⁻¹ * (k.val⁻¹ * x) ∉ H := by
      intro hmem
      apply hx
      have hconj := fixedCoset_conj_mem q k
      have : g⁻¹ * x = (g⁻¹ * k.val * g) * (g⁻¹ * (k.val⁻¹ * x)) := by group
      rw [this]
      exact H.mul_mem hconj hmem
    change (if hmem : g⁻¹ * (k.val⁻¹ * x) ∈ H then _ else 0) = 0
    rw [dif_neg hkx]

/-- `K`-orbit equivalence relation on `G ⧸ H`. -/
private def kOrbitSetoid (G : Type) [Group G] (H K : Subgroup G) : Setoid (G ⧸ H) where
  r q₁ q₂ := ∃ k : K, k.val • q₁ = q₂
  iseqv :=
    { refl := fun q => ⟨1, one_smul G q⟩
      symm := fun ⟨k, hk⟩ => ⟨k⁻¹, by rw [← hk, Subgroup.coe_inv, inv_smul_smul]⟩
      trans := fun ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ => ⟨k₂ * k₁, by rw [← h₂, ← h₁, Subgroup.coe_mul, mul_smul]⟩ }

private theorem vanish_on_fixed_mem_properTransfers {G M : Type} [Group G] [Fintype G]
    [AddCommGroup M] {H K : Subgroup G} (act : GAction H M) [Fintype K]
    (r : fixedSubgroup (resAction K (indAction H act)))
    (hvan : ∀ x : G, (∀ k : K, k.val • (x : G ⧸ H) = (x : G ⧸ H)) → r.val.val x = 0) :
    r ∈ properTransfers (resAction K (indAction H act)) := by
  let Orb := Quotient (kOrbitSetoid G H K)
  let _ : Fintype Orb := Fintype.ofFinite Orb
  let piece : Orb → fixedSubgroup (resAction K (indAction H act)) := fun o =>
    ⟨⟨fun x => if Quotient.mk (kOrbitSetoid G H K) (x : G ⧸ H) = o then r.val.val x else 0,
      fun x h => by
        dsimp only
        have hcos : ((x * h.val : G) : G ⧸ H) = (x : G ⧸ H) :=
          QuotientGroup.eq.mpr (by simp [H.inv_mem h.property])
        rw [hcos]
        split_ifs
        · exact r.val.property x h
        · exact (smul_zero_of_action act h⁻¹).symm⟩,
     fun k => by
      apply Subtype.ext; funext x
      have horb : Quotient.mk (kOrbitSetoid G H K) ((k.val⁻¹ * x : G) : G ⧸ H) =
          Quotient.mk (kOrbitSetoid G H K) (x : G ⧸ H) := by
        apply Quotient.sound
        refine ⟨k, ?_⟩
        change ((k.val * (k.val⁻¹ * x) : G) : G ⧸ H) = (x : G ⧸ H)
        simp
      change (if Quotient.mk (kOrbitSetoid G H K) ((k.val⁻¹ * x : G) : G ⧸ H) = o
        then r.val.val (k.val⁻¹ * x) else 0) =
        if Quotient.mk (kOrbitSetoid G H K) (x : G ⧸ H) = o then r.val.val x else 0
      rw [horb]
      split_ifs
      · exact congrFun (congrArg Subtype.val (r.property k)) x
      · rfl⟩
  have hr_sum : r = ∑ o : Orb, piece o := by
    apply Subtype.ext; apply Subtype.ext; funext x
    have hval_sum : ∀ (s : Finset Orb) (F : Orb → fixedSubgroup (resAction K (indAction H act))),
        (∑ o ∈ s, F o).val.val x = ∑ o ∈ s, (F o).val.val x := by
      intro s F
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact congrArg (fun t => (F a).val.val x + t) ih
    rw [hval_sum]
    rw [Finset.sum_eq_single (Quotient.mk (kOrbitSetoid G H K) (x : G ⧸ H))]
    · change r.val.val x = if _ then r.val.val x else 0
      rw [if_pos rfl]
    · intro o _ hne
      change (if _ then r.val.val x else 0) = 0
      rw [if_neg hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hr_sum]
  refine AddSubgroup.sum_mem _ fun o _ => ?_
  let q₀ : G ⧸ H := Quotient.out o
  let g : G := Quotient.out q₀
  have hg_q : (g : G ⧸ H) = q₀ := Quotient.out_eq q₀
  have hq_o : Quotient.mk (kOrbitSetoid G H K) (g : G ⧸ H) = o := by
    rw [hg_q]; exact Quotient.out_eq o
  by_cases hfix : ∀ k : K, k.val • (g : G ⧸ H) = (g : G ⧸ H)
  · have hzero : piece o = 0 := by
      apply Subtype.ext; apply Subtype.ext; funext x
      change (if Quotient.mk (kOrbitSetoid G H K) (x : G ⧸ H) = o then r.val.val x else 0) = 0
      split_ifs with hx
      · have hrel : (kOrbitSetoid G H K).r (g : G ⧸ H) (x : G ⧸ H) :=
          Quotient.exact (hq_o.trans hx.symm)
        obtain ⟨k, hk⟩ := hrel
        have hxg : (x : G ⧸ H) = (g : G ⧸ H) := hk.symm.trans (hfix k)
        exact hvan x (fun k' => by rw [hxg]; exact hfix k')
      · rfl
    rw [hzero]
    exact AddSubgroup.zero_mem _
  · let L : Subgroup K :=
      { carrier := { k : K | k.val • (g : G ⧸ H) = (g : G ⧸ H) }
        mul_mem' := fun {a b} ha hb => by
          change (a.val * b.val) • (g : G ⧸ H) = (g : G ⧸ H)
          rw [mul_smul, hb, ha]
        one_mem' := one_smul G (g : G ⧸ H)
        inv_mem' := fun {a} ha => by
          change a.val⁻¹ • (g : G ⧸ H) = (g : G ⧸ H)
          exact inv_smul_eq_iff.mpr ha.symm }
    have hL : L ≠ ⊤ := by
      intro htop
      apply hfix
      intro k
      have hk : k ∈ L := htop.symm ▸ Subgroup.mem_top k
      exact hk
    let f₀ : indSubgroup H act := cosetIndRaw act g (r.val.val g)
    have hf₀ : ∀ l : L, (resAction K (indAction H act)).smul l.val f₀ = f₀ := by
      intro l
      have hl_mem : g⁻¹ * l.val.val * g ∈ H := by
        have hlfix : l.val.val • (g : G ⧸ H) = (g : G ⧸ H) := l.property
        change ((l.val.val * g : G) : G ⧸ H) = (g : G ⧸ H) at hlfix
        have hm := H.inv_mem (QuotientGroup.eq.mp hlfix)
        have heq : ((l.val.val * g)⁻¹ * g)⁻¹ = g⁻¹ * l.val.val * g := by group
        exact heq ▸ hm
      have hrm : act.smul ⟨g⁻¹ * l.val.val * g, hl_mem⟩ (r.val.val g) = r.val.val g := by
        have hrl := congrFun (congrArg Subtype.val (r.property l.val)) g
        change r.val.val (l.val.val⁻¹ * g) = r.val.val g at hrl
        have hmul : l.val.val⁻¹ * g = g * (⟨g⁻¹ * l.val.val * g, hl_mem⟩ : H)⁻¹.val := by
          change l.val.val⁻¹ * g = g * (g⁻¹ * l.val.val * g)⁻¹
          group
        rw [hmul, r.val.property g ⟨g⁻¹ * l.val.val * g, hl_mem⟩⁻¹] at hrl
        simpa using hrl
      exact cosetIndRaw_smul_fixed act g l.val.val (r.val.val g) hl_mem hrm
    refine AddSubgroup.subset_closure ⟨L, hL, f₀, hf₀, ?_⟩
    apply Subtype.ext; funext x
    have hval_sum : ∀ (s : Finset (K ⧸ L)) (F : (K ⧸ L) → indSubgroup H act),
        (∑ c ∈ s, F c).val x = ∑ c ∈ s, (F c).val x := by
      intro s F
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact congrArg (fun t => (F a).val x + t) ih
    change (if Quotient.mk (kOrbitSetoid G H K) (x : G ⧸ H) = o then r.val.val x else 0) =
      (transfer (resAction K (indAction H act)) L f₀ hf₀).val x
    unfold transfer
    rw [hval_sum]
    by_cases hx : Quotient.mk (kOrbitSetoid G H K) (x : G ⧸ H) = o
    · rw [if_pos hx]
      obtain ⟨k₀, hk₀⟩ := Quotient.exact (hq_o.trans hx.symm)
      symm
      rw [Finset.sum_eq_single (k₀ : K ⧸ L)]
      · change (cosetIndRaw act g (r.val.val g)).val (k₀.val⁻¹ * x) = r.val.val x
        have hmem : g⁻¹ * (k₀.val⁻¹ * x) ∈ H := by
          have hk₀' : ((k₀.val * g : G) : G ⧸ H) = (x : G ⧸ H) := hk₀
          have hm := QuotientGroup.eq.mp hk₀'
          have heq : (k₀.val * g)⁻¹ * x = g⁻¹ * (k₀.val⁻¹ * x) := by group
          exact heq ▸ hm
        change (if hmem' : g⁻¹ * (k₀.val⁻¹ * x) ∈ H then act.smul ⟨g⁻¹ * (k₀.val⁻¹ * x), hmem'⟩⁻¹ (r.val.val g) else 0) = r.val.val x
        rw [dif_pos hmem]
        have hmul : k₀.val⁻¹ * x = g * (⟨g⁻¹ * (k₀.val⁻¹ * x), hmem⟩ : H).val := by group
        have h1 := r.val.property g ⟨g⁻¹ * (k₀.val⁻¹ * x), hmem⟩
        rw [← hmul] at h1
        rw [← h1]
        exact congrFun (congrArg Subtype.val (r.property k₀)) x
      · intro c _ hne
        refine Quotient.inductionOn' c (fun k hne => ?_) hne
        change (cosetIndRaw act g (r.val.val g)).val (k.val⁻¹ * x) = 0
        apply cosetIndRaw_apply_ne
        intro heq
        apply hne
        apply QuotientGroup.eq.mpr
        change (k.val⁻¹ * k₀.val) • (g : G ⧸ H) = (g : G ⧸ H)
        have hkx : k.val • (g : G ⧸ H) = (x : G ⧸ H) := by
          have h1 : ((k.val⁻¹ * x : G) : G ⧸ H) = (g : G ⧸ H) := heq
          calc k.val • (g : G ⧸ H) = k.val • ((k.val⁻¹ * x : G) : G ⧸ H) := by rw [h1]
            _ = (x : G ⧸ H) := by
              change ((k.val * (k.val⁻¹ * x) : G) : G ⧸ H) = (x : G ⧸ H)
              simp
        calc (k.val⁻¹ * k₀.val) • (g : G ⧸ H)
            = k.val⁻¹ • (k₀.val • (g : G ⧸ H)) := mul_smul k.val⁻¹ k₀.val (g : G ⧸ H)
          _ = k.val⁻¹ • (x : G ⧸ H) := by rw [hk₀]
          _ = k.val⁻¹ • (k.val • (g : G ⧸ H)) := by rw [← hkx]
          _ = (g : G ⧸ H) := inv_smul_smul k.val (g : G ⧸ H)
      · simp
    · rw [if_neg hx]
      symm
      refine Finset.sum_eq_zero fun c _ => ?_
      refine Quotient.inductionOn' c fun k => ?_
      change (cosetIndRaw act g (r.val.val g)).val (k.val⁻¹ * x) = 0
      apply cosetIndRaw_apply_ne
      intro heq
      apply hx
      rw [← hq_o]
      symm
      apply Quotient.sound
      refine ⟨k, ?_⟩
      calc k.val • (g : G ⧸ H) = k.val • ((k.val⁻¹ * x : G) : G ⧸ H) := by rw [heq]
        _ = (x : G ⧸ H) := by
          change ((k.val * (k.val⁻¹ * x) : G) : G ⧸ H) = (x : G ⧸ H)
          simp

private theorem part2_geomFixed_splitting
    (G M : Type) [Group G] [Fintype G] [AddCommGroup M]
    (H K : Subgroup G) (act : GAction H M) :
    letI : Fintype K := Fintype.ofFinite K
    letI : ∀ q : FixedCosets G H K, Fintype (conjSubgroupInH q) :=
      fun _ => Fintype.ofFinite _
    Nonempty (GeomFixed (resAction K (indAction H act)) ≃+
      ∀ q : FixedCosets G H K, GeomFixed (conjAction act q)) := by
  let _ : Fintype K := Fintype.ofFinite K
  let _ : ∀ q : FixedCosets G H K, Fintype (conjSubgroupInH q) :=
    fun _ => Fintype.ofFinite _
  let _ : Fintype (FixedCosets G H K) := Fintype.ofFinite _
  let resInd := resAction K (indAction H act)
  let fwdCoord : ∀ q : FixedCosets G H K,
      GeomFixed resInd →+ GeomFixed (conjAction act q) := fun q =>
    QuotientAddGroup.lift (properTransfers resInd)
      ((QuotientAddGroup.mk' (properTransfers (conjAction act q))).comp (evalAtFixed act q))
      (fun x hx => by
        change QuotientAddGroup.mk (evalAtFixed act q x) = 0
        rw [QuotientAddGroup.eq_zero_iff]
        exact evalAtFixed_maps_proper act q hx)
  let fwd : GeomFixed resInd →+ (∀ q : FixedCosets G H K, GeomFixed (conjAction act q)) :=
    { toFun := fun z q => fwdCoord q z
      map_zero' := by funext q; exact (fwdCoord q).map_zero
      map_add' := fun z₁ z₂ => by funext q; exact (fwdCoord q).map_add z₁ z₂ }
  let bwdCoord : ∀ q : FixedCosets G H K,
      GeomFixed (conjAction act q) →+ GeomFixed resInd := fun q =>
    QuotientAddGroup.lift (properTransfers (conjAction act q))
      ((QuotientAddGroup.mk' (properTransfers resInd)).comp (cosetInd act q))
      (fun y hy => by
        change QuotientAddGroup.mk (cosetInd act q y) = 0
        rw [QuotientAddGroup.eq_zero_iff]
        exact cosetInd_maps_proper act q hy)
  let bwd : (∀ q : FixedCosets G H K, GeomFixed (conjAction act q)) →+ GeomFixed resInd :=
    { toFun := fun v => ∑ q : FixedCosets G H K, bwdCoord q (v q)
      map_zero' := by simp
      map_add' := fun v₁ v₂ => by
        change (∑ q : FixedCosets G H K, bwdCoord q (v₁ q + v₂ q)) = _
        simp_rw [map_add, Finset.sum_add_distrib] }
  have hright : ∀ v, fwd (bwd v) = v := fun v => by
    funext q
    change fwdCoord q (∑ q' : FixedCosets G H K, bwdCoord q' (v q')) = v q
    rw [map_sum, Finset.sum_eq_single q]
    · refine Quotient.inductionOn' (v q) fun m => ?_
      change QuotientAddGroup.mk (evalAtFixed act q (cosetInd act q m)) = QuotientAddGroup.mk m
      congr 1
      apply Subtype.ext
      exact cosetIndRaw_apply_self act (Quotient.out q.val) m.val
    · intro q' _ hne
      refine Quotient.inductionOn' (v q') fun m => ?_
      change QuotientAddGroup.mk (evalAtFixed act q (cosetInd act q' m)) = 0
      have hzero : evalAtFixed act q (cosetInd act q' m) = 0 := by
        apply Subtype.ext
        apply cosetIndRaw_apply_ne
        intro heq
        apply hne
        apply Subtype.ext
        rw [← Quotient.out_eq q.val, ← Quotient.out_eq q'.val]
        exact heq.symm
      rw [hzero]
      rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  have hleft : ∀ z, bwd (fwd z) = z := fun z => by
    refine Quotient.inductionOn' z fun f => ?_
    change (∑ q : FixedCosets G H K,
      QuotientAddGroup.mk' (properTransfers resInd) (cosetInd act q (evalAtFixed act q f))) =
      QuotientAddGroup.mk' (properTransfers resInd) f
    rw [← map_sum]
    change QuotientAddGroup.mk (∑ q : FixedCosets G H K, cosetInd act q (evalAtFixed act q f)) =
      QuotientAddGroup.mk f
    rw [QuotientAddGroup.eq]
    have hdiff : -(∑ q : FixedCosets G H K, cosetInd act q (evalAtFixed act q f)) + f =
        f - ∑ q : FixedCosets G H K, cosetInd act q (evalAtFixed act q f) := by
      rw [add_comm, ← sub_eq_add_neg]
    rw [hdiff]
    refine vanish_on_fixed_mem_properTransfers act _ fun x hx => ?_
    have hval_sum : ∀ (s : Finset (FixedCosets G H K))
        (F : FixedCosets G H K → fixedSubgroup resInd),
        (∑ q ∈ s, F q).val.val x = ∑ q ∈ s, (F q).val.val x := by
      intro s F
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact congrArg (fun t => (F a).val.val x + t) ih
    change f.val.val x - (∑ q : FixedCosets G H K, cosetInd act q (evalAtFixed act q f)).val.val x = 0
    rw [hval_sum]
    let qx : FixedCosets G H K := ⟨(x : G ⧸ H), hx⟩
    rw [Finset.sum_eq_single qx]
    · let g := Quotient.out qx.val
      have hgx : g⁻¹ * x ∈ H := QuotientGroup.eq.mp (Quotient.out_eq qx.val)
      have hmul : x = g * (⟨g⁻¹ * x, hgx⟩ : H).val := by group
      have hfx : (cosetIndRaw act g (f.val.val g)).val x = f.val.val x := by
        change (if hmem : g⁻¹ * x ∈ H then act.smul ⟨g⁻¹ * x, hmem⟩⁻¹ (f.val.val g) else 0) = f.val.val x
        rw [dif_pos hgx]
        have h1 := f.val.property g ⟨g⁻¹ * x, hgx⟩
        rw [← hmul] at h1
        exact h1.symm
      change f.val.val x - (cosetIndRaw act g (f.val.val g)).val x = 0
      rw [hfx, sub_self]
    · intro q' _ hne
      apply cosetIndRaw_apply_ne
      intro heq
      apply hne
      apply Subtype.ext
      change q'.val = (x : G ⧸ H)
      rw [← Quotient.out_eq q'.val]
      exact heq.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  exact ⟨{ toFun := fwd, invFun := bwd, left_inv := hleft, right_inv := hright, map_add' := fwd.map_add }⟩

/-! ### 3. Non-subconjugate vanishing -/

private theorem part3_vanish_of_not_subconj
    (G M : Type) [Group G] [Fintype G] [AddCommGroup M]
    (H K : Subgroup G) (act : GAction H M) :
    letI : Fintype K := Fintype.ofFinite K
    (∀ g : G, ∃ k : K, g⁻¹ * k.val * g ∉ H) →
    Subsingleton (GeomFixed (resAction K (indAction H act))) := by
  let _ : Fintype K := Fintype.ofFinite K
  let _ : ∀ q : FixedCosets G H K, Fintype (conjSubgroupInH q) :=
    fun _ => Fintype.ofFinite _
  intro hnot
  obtain ⟨e⟩ := part2_geomFixed_splitting G M H K act
  have hempty : IsEmpty (FixedCosets G H K) := by
    refine ⟨fun q => ?_⟩
    obtain ⟨k, hk⟩ := hnot (Quotient.out q.val)
    exact hk (fixedCoset_conj_mem q k)
  exact e.toEquiv.subsingleton

/-! ### 4. Concrete non-degenerate instantiation on `S₃` -/

private theorem s3Order2_mem_iff (σ : Equiv.Perm (Fin 3)) :
    σ ∈ s3Order2 ↔ σ = 1 ∨ σ = Equiv.swap (0 : Fin 3) 1 := by
  constructor
  · intro h
    rw [s3Order2, Subgroup.mem_zpowers_iff] at h
    obtain ⟨k, rfl⟩ := h
    have hsq : Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 1 = 1 := by decide
    have hpow : ∀ n : ℕ, (Equiv.swap (0 : Fin 3) 1) ^ n = 1 ∨
        (Equiv.swap (0 : Fin 3) 1) ^ n = Equiv.swap (0 : Fin 3) 1 := by
      intro n
      induction n with
      | zero => exact Or.inl rfl
      | succ n ih =>
        rcases ih with h1 | h2
        · exact Or.inr (by rw [pow_succ, h1, one_mul])
        · exact Or.inl (by rw [pow_succ, h2, hsq])
    cases k with
    | ofNat n => exact hpow n
    | negSucc n =>
      rw [zpow_negSucc]
      rcases hpow (n + 1) with h1 | h2
      · exact Or.inl (by rw [h1, inv_one])
      · exact Or.inr (by rw [h2]; decide)
  · rintro (rfl | rfl)
    · exact s3Order2.one_mem
    · exact Subgroup.mem_zpowers _

private theorem s3Order3_mem_iff (σ : Equiv.Perm (Fin 3)) :
    σ ∈ s3Order3 ↔
      σ = 1 ∨
      σ = Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 ∨
      σ = (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) *
          (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) := by
  set c : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2
  constructor
  · intro h
    rw [s3Order3, Subgroup.mem_zpowers_iff] at h
    obtain ⟨k, rfl⟩ := h
    have hcube : c * c * c = 1 := by decide
    have hpow : ∀ n : ℕ, c ^ n = 1 ∨ c ^ n = c ∨ c ^ n = c * c := by
      intro n
      induction n with
      | zero => exact Or.inl rfl
      | succ n ih =>
        rcases ih with h1 | h2 | h3
        · exact Or.inr (Or.inl (by rw [pow_succ, h1, one_mul]))
        · exact Or.inr (Or.inr (by rw [pow_succ, h2]))
        · exact Or.inl (by rw [pow_succ, h3, hcube])
    cases k with
    | ofNat n => exact hpow n
    | negSucc n =>
      rw [zpow_negSucc]
      rcases hpow (n + 1) with h1 | h2 | h3
      · exact Or.inl (by rw [h1, inv_one])
      · exact Or.inr (Or.inr (by rw [h2]; decide))
      · exact Or.inr (Or.inl (by rw [h3]; decide))
  · rintro (rfl | rfl | rfl)
    · exact s3Order3.one_mem
    · exact Subgroup.mem_zpowers c
    · exact s3Order3.mul_mem (Subgroup.mem_zpowers c) (Subgroup.mem_zpowers c)

private theorem part4_s3_concrete :
    letI : Fintype (FixedCosets (Equiv.Perm (Fin 3)) s3Order2 s3Order2) := Fintype.ofFinite _
    letI : Fintype (FixedCosets (Equiv.Perm (Fin 3)) s3Order3 s3Order3) := Fintype.ofFinite _
    letI : Fintype s3Order2 := Fintype.ofFinite _
    letI : Fintype s3Order3 := Fintype.ofFinite _
    Fintype.card (FixedCosets (Equiv.Perm (Fin 3)) s3Order2 s3Order2) = 1 ∧
    Nontrivial (GeomFixed (resAction s3Order2 (indAction s3Order2 (trivAction s3Order2 ℤ)))) ∧
    Subsingleton (GeomFixed (resAction s3Order3 (indAction s3Order2 (trivAction s3Order2 ℤ)))) ∧
    Fintype.card (FixedCosets (Equiv.Perm (Fin 3)) s3Order3 s3Order3) = 2 := by
  let _ : Fintype (FixedCosets (Equiv.Perm (Fin 3)) s3Order2 s3Order2) := Fintype.ofFinite _
  let _ : Fintype (FixedCosets (Equiv.Perm (Fin 3)) s3Order3 s3Order3) := Fintype.ofFinite _
  let _ : Fintype s3Order2 := Fintype.ofFinite _
  let _ : Fintype s3Order3 := Fintype.ofFinite _
  let s01 : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
  let c : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2
  have hs01_mem : s01 ∈ s3Order2 := Subgroup.mem_zpowers s01
  have hc_mem : c ∈ s3Order3 := Subgroup.mem_zpowers c
  -- 4a: card (S₃ / H₂)^{H₂} = 1
  have hcard2 : Fintype.card (FixedCosets (Equiv.Perm (Fin 3)) s3Order2 s3Order2) = 1 := by
    let q1 : FixedCosets (Equiv.Perm (Fin 3)) s3Order2 s3Order2 :=
      ⟨((1 : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) ⧸ s3Order2),
       (fixed_coset_iff s3Order2 s3Order2 1).mpr fun k => by simp [k.property]⟩
    have huniq : ∀ q : FixedCosets (Equiv.Perm (Fin 3)) s3Order2 s3Order2, q = q1 := by
      intro q
      apply Subtype.ext
      obtain ⟨g, hg⟩ := Quotient.exists_rep q.val
      have hg_fix : ∀ k : s3Order2, g⁻¹ * k.val * g ∈ s3Order2 := by
        rw [← fixed_coset_iff]
        intro k
        have := q.property k
        rwa [← hg] at this
      have hconj := hg_fix ⟨s01, hs01_mem⟩
      rw [s3Order2_mem_iff] at hconj
      have hg_in : g ∈ s3Order2 := by
        have hcheck : ∀ σ : Equiv.Perm (Fin 3),
            (σ⁻¹ * s01 * σ = 1 ∨ σ⁻¹ * s01 * σ = s01) → (σ = 1 ∨ σ = s01) := by decide
        exact (s3Order2_mem_iff g).mpr (hcheck g hconj)
      rw [← hg]
      exact QuotientGroup.eq.mpr (by simp [s3Order2.inv_mem hg_in])
    have : Unique (FixedCosets (Equiv.Perm (Fin 3)) s3Order2 s3Order2) :=
      { default := q1, uniq := huniq }
    exact Fintype.card_unique
  -- 4b: Nontrivial Φ^{H₂}(Res Ind(ℤ)) via parity homomorphism
  have hnontriv2 :
      Nontrivial (GeomFixed (resAction s3Order2 (indAction s3Order2 (trivAction s3Order2 ℤ)))) := by
    let act2 := resAction s3Order2 (indAction s3Order2 (trivAction s3Order2 ℤ))
    have hL_bot : ∀ L : Subgroup s3Order2, L ≠ ⊤ → L = ⊥ := by
      intro L hne
      ext x
      simp only [Subgroup.mem_bot]
      constructor
      · intro hx
        by_contra h1
        apply hne
        ext y
        simp only [Subgroup.mem_top, iff_true]
        have hx2 : x.val = s01 := ((s3Order2_mem_iff x.val).mp x.property).resolve_left
          (fun h => h1 (Subtype.ext h))
        rcases (s3Order2_mem_iff y.val).mp y.property with hy1 | hy2
        · have : y = 1 := Subtype.ext hy1
          rw [this]; exact L.one_mem
        · have : y = x := Subtype.ext (hy2.trans hx2.symm)
          rw [this]; exact hx
      · rintro rfl; exact L.one_mem
    have heven : ∀ x : fixedSubgroup act2, x ∈ properTransfers act2 → Even (x.val.val 1) := by
      intro x hx
      refine AddSubgroup.closure_induction (p := fun y _ => Even (y.val.val 1)) ?_ ?_ ?_ ?_ hx
      · rintro y ⟨L, hL, f, hf, hy⟩
        have hbot : L = ⊥ := hL_bot L hL
        subst hbot
        let e2 : (s3Order2 ⧸ (⊥ : Subgroup s3Order2)) ≃ Fin 2 :=
          { toFun := Quotient.lift (fun k : s3Order2 => if k.val = 1 then (0 : Fin 2) else 1)
              (fun k₁ k₂ hk => by
                have hk' : k₁⁻¹ * k₂ = 1 := QuotientGroup.leftRel_apply.mp hk
                have : k₁ = k₂ := eq_of_inv_mul_eq_one hk'
                rw [this])
            invFun := fun i =>
              if i = 0 then ((1 : s3Order2) : s3Order2 ⧸ (⊥ : Subgroup s3Order2))
              else ((⟨s01, hs01_mem⟩ : s3Order2) : s3Order2 ⧸ (⊥ : Subgroup s3Order2))
            left_inv := fun q => Quotient.inductionOn' q fun k => by
              rcases (s3Order2_mem_iff k.val).mp k.property with h1 | h2
              · have hk1 : k = 1 := Subtype.ext h1
                subst hk1
                change (if (0 : Fin 2) = 0 then _ else _) = _
                simp
              · have hks : k = ⟨s01, hs01_mem⟩ := Subtype.ext h2
                subst hks
                have hs01_ne : s01 ≠ 1 := by decide
                change (if (if s01 = 1 then (0 : Fin 2) else 1) = 0 then _ else _) = _
                simp [hs01_ne]
            right_inv := fun i => by
              fin_cases i
              · change (if (1 : Equiv.Perm (Fin 3)) = 1 then (0 : Fin 2) else 1) = 0
                simp
              · change (if s01 = 1 then (0 : Fin 2) else 1) = 1
                have : s01 ≠ 1 := by decide
                simp [this] }
        have hval_sum : ∀ (s : Finset (s3Order2 ⧸ (⊥ : Subgroup s3Order2)))
            (F : (s3Order2 ⧸ (⊥ : Subgroup s3Order2)) → indSubgroup s3Order2 (trivAction s3Order2 ℤ)),
            (∑ q ∈ s, F q).val 1 = ∑ q ∈ s, (F q).val 1 := by
          intro s F
          induction s using Finset.cons_induction with
          | empty => rfl
          | cons a s ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons]
            exact congrArg (fun t => (F a).val 1 + t) ih
        have hcalc : y.val.val 1 = f.val 1 + f.val s01⁻¹ := by
          rw [hy]
          unfold transfer
          rw [hval_sum]
          calc _ = ∑ i : Fin 2, if i = 0 then f.val 1 else f.val s01⁻¹ := by
                convert Fintype.sum_equiv e2 _ (fun i : Fin 2 => if i = 0 then f.val 1 else f.val s01⁻¹) fun q => ?_
                refine Quotient.inductionOn' q fun k => ?_
                rcases (s3Order2_mem_iff k.val).mp k.property with h1 | h2
                · have hk1 : k = 1 := Subtype.ext h1
                  subst hk1
                  change f.val (1⁻¹ * 1) = if (0 : Fin 2) = 0 then f.val 1 else f.val s01⁻¹
                  simp
                · have hs01_ne : s01 ≠ 1 := by decide
                  have hs01_inv : s01⁻¹ = s01 := by decide
                  change f.val (k.val⁻¹ * 1) = if (if k.val = 1 then (0 : Fin 2) else 1) = 0 then _ else _
                  rw [h2, mul_one, if_neg hs01_ne, if_neg (by decide : (1 : Fin 2) ≠ 0), hs01_inv]
            _ = f.val 1 + f.val s01⁻¹ := by simp [Fin.sum_univ_two]
        have hs01_eq : f.val s01⁻¹ = f.val 1 := by
          have h1 := f.property 1 ⟨s01⁻¹, s3Order2.inv_mem hs01_mem⟩
          simpa [trivAction] using h1
        rw [hcalc, hs01_eq]
        exact ⟨f.val 1, rfl⟩
      · exact ⟨0, rfl⟩
      · intro a b _ _ ha hb; exact ha.add hb
      · intro a _ ha; exact ha.neg
    let oneInd : fixedSubgroup act2 :=
      ⟨cosetIndRaw (trivAction s3Order2 ℤ) 1 1, fun k =>
        cosetIndRaw_smul_fixed (trivAction s3Order2 ℤ) 1 k.val 1
          (by simp [k.property]) rfl⟩
    refine ⟨QuotientAddGroup.mk oneInd, 0, fun h => ?_⟩
    change QuotientAddGroup.mk oneInd = (0 : fixedSubgroup act2 ⧸ properTransfers act2) at h
    rw [QuotientAddGroup.eq_zero_iff] at h
    have hev := heven oneInd h
    have hone : oneInd.val.val 1 = 1 := cosetIndRaw_apply_self (trivAction s3Order2 ℤ) 1 1
    rw [hone] at hev
    rcases hev with ⟨m, hm⟩
    omega
  -- 4c: Subsingleton Φ^{H₃}(Res_{H₃} Ind_{H₂}(ℤ))
  have hvan32 :
      Subsingleton (GeomFixed (resAction s3Order3 (indAction s3Order2 (trivAction s3Order2 ℤ)))) := by
    refine part3_vanish_of_not_subconj (Equiv.Perm (Fin 3)) ℤ s3Order2 s3Order3
      (trivAction s3Order2 ℤ) fun g => ?_
    refine ⟨⟨c, hc_mem⟩, fun hmem => ?_⟩
    rw [s3Order2_mem_iff] at hmem
    have hcheck : ∀ σ : Equiv.Perm (Fin 3), ¬ (σ⁻¹ * c * σ = 1 ∨ σ⁻¹ * c * σ = s01) := by decide
    exact hcheck g hmem
  -- 4d: card (S₃ / H₃)^{H₃} = 2
  have hcard3 : Fintype.card (FixedCosets (Equiv.Perm (Fin 3)) s3Order3 s3Order3) = 2 := by
    have hall_fix : ∀ g : Equiv.Perm (Fin 3), ∀ k : s3Order3, g⁻¹ * k.val * g ∈ s3Order3 := by
      intro g k
      have hcheck : ∀ σ τ : Equiv.Perm (Fin 3),
          (τ = 1 ∨ τ = c ∨ τ = c * c) →
          (σ⁻¹ * τ * σ = 1 ∨ σ⁻¹ * τ * σ = c ∨ σ⁻¹ * τ * σ = c * c) := by decide
      exact (s3Order3_mem_iff _).mpr (hcheck g k.val ((s3Order3_mem_iff k.val).mp k.property))
    let q0 : FixedCosets (Equiv.Perm (Fin 3)) s3Order3 s3Order3 :=
      ⟨((1 : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) ⧸ s3Order3),
       (fixed_coset_iff s3Order3 s3Order3 1).mpr (hall_fix 1)⟩
    let q1 : FixedCosets (Equiv.Perm (Fin 3)) s3Order3 s3Order3 :=
      ⟨(s01 : Equiv.Perm (Fin 3) ⧸ s3Order3),
       (fixed_coset_iff s3Order3 s3Order3 s01).mpr (hall_fix s01)⟩
    have hne : q0 ≠ q1 := by
      intro heq
      have hval : ((1 : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) ⧸ s3Order3) =
          (s01 : Equiv.Perm (Fin 3) ⧸ s3Order3) := congrArg Subtype.val heq
      have hmem : (1 : Equiv.Perm (Fin 3))⁻¹ * s01 ∈ s3Order3 := QuotientGroup.eq.mp hval
      have hmem' : s01 ∈ s3Order3 := by simpa using hmem
      rw [s3Order3_mem_iff] at hmem'
      exact absurd hmem' (by decide)
    let e2 : FixedCosets (Equiv.Perm (Fin 3)) s3Order3 s3Order3 ≃ Fin 2 :=
      { toFun := fun q => if q = q0 then 0 else 1
        invFun := fun i => if i = 0 then q0 else q1
        left_inv := fun q => by
          by_cases hq : q = q0
          · simp [hq]
          · simp only [hq, ↓reduceIte]
            have hq1 : q = q1 := by
              apply Subtype.ext
              obtain ⟨g, hg⟩ := Quotient.exists_rep q.val
              have hcases : ∀ σ : Equiv.Perm (Fin 3),
                  (σ = 1 ∨ σ = c ∨ σ = c * c) ∨
                  (σ⁻¹ * s01 = 1 ∨ σ⁻¹ * s01 = c ∨ σ⁻¹ * s01 = c * c) := by decide
              rcases hcases g with h3 | hs3
              · exfalso
                apply hq
                apply Subtype.ext
                rw [← hg]
                exact QuotientGroup.eq.mpr (by simp [s3Order3.inv_mem ((s3Order3_mem_iff g).mpr h3)])
              · rw [← hg]
                exact QuotientGroup.eq.mpr ((s3Order3_mem_iff (g⁻¹ * s01)).mpr hs3)
            exact hq1.symm
        right_inv := fun i => by
          fin_cases i
          · simp
          · simp [hne.symm] }
    rw [Fintype.card_congr e2, Fintype.card_fin]
  exact ⟨hcard2, hnontriv2, hvan32, hcard3⟩

end OMA.S_mo_371653

theorem OMA.solution : type_of% @OMA.S_mo_371653.main :=
  ⟨fun _G _ _ H K g =>
    ⟨OMA.S_mo_371653.fixed_coset_iff H K g, OMA.S_mo_371653.fixed_coset_normalizer_iff H g⟩,
   fun G M _ _ _ H K act => OMA.S_mo_371653.part2_geomFixed_splitting G M H K act,
   fun G M _ _ _ H K act => OMA.S_mo_371653.part3_vanish_of_not_subconj G M H K act,
   OMA.S_mo_371653.part4_s3_concrete⟩
