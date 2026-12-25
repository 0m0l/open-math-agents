import OMAStatements.S_mo_302696

open OMA.S_mo_302696

private theorem pullbackL {A B : Type*} [Group A] [Group B]
    {L : Set ℕ} (f : A →* B) {M : Subgroup B} (h : IsFiniteLNormal L M) :
    IsFiniteLNormal L (M.comap f) := by
  letI : M.Normal := h.1
  letI : (M.comap f).Normal := h.1.comap f
  letI : Finite (B ⧸ M) := h.2.1
  let k : A ⧸ M.comap f →* B ⧸ M :=
    QuotientGroup.lift _ ((QuotientGroup.mk' M).comp f)
      (fun x hx => (QuotientGroup.eq_one_iff (f x)).mpr hx)
  have hk : Function.Injective k := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro q hq
    refine Quotient.inductionOn' q (fun x hx => ?_) hq
    exact (QuotientGroup.eq_one_iff x).mpr ((QuotientGroup.eq_one_iff (f x)).mp hx)
  refine ⟨inferInstance, Finite.of_injective k hk, fun p hp hd => h.2.2 p hp (dvd_trans hd ?_)⟩
  have hc : Nat.card (A ⧸ M.comap f) = Nat.card k.range :=
    Nat.card_congr (Equiv.ofBijective (fun q => (⟨k q, q, rfl⟩ : k.range))
      ⟨fun a b hab => hk (congrArg Subtype.val hab),
        fun ⟨_, q, hq⟩ => ⟨q, Subtype.ext hq⟩⟩)
  rw [hc]
  exact Subgroup.card_subgroup_dvd_card k.range

private theorem belowL {A : Type*} [Group A] {L : Set ℕ} {M : Subgroup A}
    (h : IsFiniteLNormal L M) : proLKernel L ≤ M :=
  iInf_le (fun T : {T : Subgroup A // IsFiniteLNormal L T} => T.1) ⟨M, h⟩

private theorem preservesL {A B : Type*} [Group A] [Group B] {L : Set ℕ}
    (f : A →* B) : proLKernel L ≤ (proLKernel L).comap f := by
  intro x hx
  change f x ∈ proLKernel L
  rw [proLKernel, Subgroup.mem_iInf]
  intro M
  exact belowL (pullbackL f M.2) hx

theorem OMA.solution : type_of% @OMA.S_mo_302696.main := by
  intro G Q F _ _ _ π L
  dsimp only
  let K := π.ker
  let NK := proLKernel (K := K) L
  let N := NK.map K.subtype
  let m := QuotientGroup.mk' N
  have hN : N ≤ K := by
    rintro _ ⟨x, hx, rfl⟩
    exact x.property
  let p : G ⧸ N →* Q := QuotientGroup.lift N π hN
  have hp : p.comp m = π := rfl
  let i : K ⧸ NK →* G ⧸ N :=
    QuotientGroup.lift NK (m.comp K.subtype) (fun x hx =>
      (QuotientGroup.eq_one_iff (x : G)).mpr ⟨x, hx, rfl⟩)
  have hi : Function.Injective i := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro z hz
    refine Quotient.inductionOn' z (fun x hx => ?_) hz
    obtain ⟨y, hy, he⟩ := (QuotientGroup.eq_one_iff (x : G)).mp hx
    exact (QuotientGroup.eq_one_iff x).mpr (Subtype.ext he ▸ hy)
  have hr : p.ker = i.range := by
    ext z
    induction z using Quotient.inductionOn' with
    | _ g =>
      constructor
      · intro hg
        exact ⟨QuotientGroup.mk' NK ⟨g, hg⟩, rfl⟩
      · rintro ⟨x, hx⟩
        induction x using Quotient.inductionOn' with
        | _ k =>
          change p (m g) = 1
          change i (QuotientGroup.mk' NK k) = m g at hx
          rw [← hx]
          exact k.property
  have hc : NK.Characteristic := by
    rw [Subgroup.characteristic_iff_comap_eq]
    intro e
    apply le_antisymm
    · intro x hx
      have h := preservesL (L := L) e.symm.toMonoidHom hx
      change e.symm (e x) ∈ NK at h
      simpa using h
    · exact preservesL (L := L) e.toMonoidHom
  refine ⟨hc, inferInstance, hN, ⟨i, p, hi, hp, hr, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro hs q
    obtain ⟨g, rfl⟩ := hs q
    exact ⟨m g, rfl⟩
  · intro s hs
    let t := m.comp s
    have ht (q : Q) : p (t q) = q := DFunLike.congr_fun hs q
    let e : K ⧸ NK ≃* p.ker := MulEquiv.ofBijective
      (i.codRestrict p.ker fun x => hr.symm ▸ (show i x ∈ i.range from ⟨x, rfl⟩))
      ⟨fun _ _ h => hi (congrArg Subtype.val h), fun x => by
        have hx : x.val ∈ i.range := hr ▸ x.property
        obtain ⟨a, ha⟩ := hx
        exact ⟨a, Subtype.ext ha⟩⟩
    let c : Q → MulAut p.ker := fun q =>
      { toFun := fun x => ⟨t q * x.val * (t q)⁻¹, (inferInstance : p.ker.Normal).conj_mem _ x.property _⟩
        invFun := fun x => ⟨(t q)⁻¹ * x.val * t q, by
          simpa using (inferInstance : p.ker.Normal).conj_mem _ x.property (t q)⁻¹⟩
        left_inv := fun x => Subtype.ext (by dsimp; group)
        right_inv := fun x => Subtype.ext (by dsimp; group)
        map_mul' := fun x y => Subtype.ext (by change _ = _; dsimp; group) }
    let φ : Q →* MulAut (K ⧸ NK) :=
      { toFun := fun q => (e.trans (c q)).trans e.symm
        map_one' := by
          ext x
          apply e.injective
          apply Subtype.ext
          simp [c]
        map_mul' := fun q r => by
          ext x
          apply e.injective
          apply Subtype.ext
          simp [c, mul_inv_rev, mul_assoc] <;> group }
    have hφ (q : Q) (x : K ⧸ NK) : i (φ q x) = t q * i x * (t q)⁻¹ := by
      change (e (e.symm (c q (e x)))).val = _
      rw [e.apply_symm_apply]
      rfl
    let k : (K ⧸ NK) ⋊[φ] Q →* G ⧸ N :=
      { toFun := fun x => i x.left * t x.right
        map_one' := by change i 1 * t 1 = 1; simp
        map_mul' := fun x y => by
          change i (x.left * φ x.right y.left) * t (x.right * y.right) = _
          rw [map_mul, map_mul, hφ]
          change _ = (i x.left * t x.right) * (i y.left * t y.right)
          group }
    have hk (x : (K ⧸ NK) ⋊[φ] Q) : p (k x) = x.right := by
      change p (i x.left * t x.right) = _
      rw [map_mul, ht]
      have h : p (i x.left) = 1 := (e x.left).property
      rw [h, one_mul]
    have hkb : Function.Bijective k := by
      constructor
      · rintro ⟨a, q⟩ ⟨b, r⟩ h
        have hqr : q = r := (hk _).symm.trans ((congrArg p h).trans (hk _))
        subst r
        change i a * t q = i b * t q at h
        rw [hi (mul_right_cancel h)]
      · intro g
        have hg : g * (t (p g))⁻¹ ∈ p.ker := by
          change p (g * (t (p g))⁻¹) = 1
          rw [map_mul, map_inv, ht, mul_inv_cancel]
        obtain ⟨a, ha⟩ := (show g * (t (p g))⁻¹ ∈ i.range from hr ▸ hg)
        refine ⟨⟨a, p g⟩, ?_⟩
        change i a * t (p g) = g
        rw [ha, inv_mul_cancel_right]
    refine ⟨i, p, t, φ, hp, MonoidHom.ext ht, ⟨(MulEquiv.ofBijective k hkb).symm⟩, ?_, hφ⟩
    intro x
    exact (congrArg i (Quotient.out_eq' x).symm).trans rfl
  · intro ι hι
    have hι' (x : F) : π (ι x) = 1 := DFunLike.congr_fun hι x
    let f : F →* K := ι.codRestrict K hι'
    let j : F ⧸ proLKernel L →* K ⧸ NK :=
      QuotientGroup.lift _ ((QuotientGroup.mk' NK).comp f) fun x hx =>
        (QuotientGroup.eq_one_iff (f x)).mpr (preservesL f hx)
    refine ⟨j, i, p, hp, hi, fun _ => rfl, MonoidHom.ext fun x => ?_⟩
    change i (j x) ∈ p.ker
    rw [hr]
    exact ⟨j x, rfl⟩
  · intro M hM
    exact belowL hM
  · let ψ : K ⧸ NK →* (∀ M : {M : Subgroup K // IsFiniteLNormal L M}, K ⧸ M.1) :=
      QuotientGroup.lift NK (MonoidHom.pi fun M => QuotientGroup.mk' M.1) fun x hx =>
        funext fun M => (QuotientGroup.eq_one_iff x).mpr (belowL M.2 hx)
    refine ⟨ψ, ?_, fun _ _ => rfl⟩
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro z hz
    refine Quotient.inductionOn' z (fun x hx => ?_) hz
    apply (QuotientGroup.eq_one_iff x).mpr
    change x ∈ proLKernel L
    rw [proLKernel, Subgroup.mem_iInf]
    intro M
    exact (QuotientGroup.eq_one_iff x).mp (congrFun hx M)
