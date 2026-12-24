import OMAStatements.S_mo_302696
import Mathlib

open OMA.S_mo_302696

namespace OMA302696

universe u

lemma isFiniteLNormal_comap {K₁ K₂ : Type u} [Group K₁] [Group K₂] {L : Set ℕ}
    (f : K₁ →* K₂) {M : Subgroup K₂} (hM : IsFiniteLNormal L M) :
    IsFiniteLNormal L (M.comap f) := by
  obtain ⟨hMn, hMfin, hMp⟩ := hM
  let := hMn
  let := hMfin
  have hnorm : (M.comap f).Normal := hMn.comap f
  let := hnorm
  let g : (K₁ ⧸ M.comap f) →* (K₂ ⧸ M) :=
    QuotientGroup.lift (M.comap f) ((QuotientGroup.mk' M).comp f) fun x hx => by
      change QuotientGroup.mk' M (f x) = 1
      exact (QuotientGroup.eq_one_iff (f x)).mpr hx
  have hinj : Function.Injective g := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro q hq
    refine Quotient.inductionOn' q (fun x hx => ?_) hq
    change QuotientGroup.mk' M (f x) = 1 at hx
    have hfx : f x ∈ M := (QuotientGroup.eq_one_iff (f x)).mp hx
    change (x : K₁ ⧸ M.comap f) = 1
    exact (QuotientGroup.eq_one_iff x).mpr hfx
  have hfin : Finite (K₁ ⧸ M.comap f) := Finite.of_injective g hinj
  have hdvd : Nat.card (K₁ ⧸ M.comap f) ∣ Nat.card (K₂ ⧸ M) := by
    have hcard : Nat.card (K₁ ⧸ M.comap f) = Nat.card g.range :=
      Nat.card_congr (Equiv.ofBijective (fun x => ⟨g x, x, rfl⟩)
        ⟨fun a b h => hinj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩)
    rw [hcard]
    exact Subgroup.card_subgroup_dvd_card g.range
  exact ⟨hnorm, hfin, fun p hp hpd => hMp p hp (dvd_trans hpd hdvd)⟩

lemma proLKernel_normal {K : Type u} [Group K] (L : Set ℕ) : (proLKernel (K := K) L).Normal := by
  refine ⟨fun x hx y => ?_⟩
  rw [proLKernel, Subgroup.mem_iInf] at hx ⊢
  intro ⟨M, hM⟩
  exact hM.1.conj_mem x (hx ⟨M, hM⟩) y

lemma proLKernel_char {K : Type u} [Group K] (L : Set ℕ) :
    (proLKernel (K := K) L).Characteristic := by
  refine ⟨fun e => ?_⟩
  apply le_antisymm
  · intro x hx
    change e x ∈ proLKernel (K := K) L at hx
    rw [proLKernel, Subgroup.mem_iInf] at hx ⊢
    intro ⟨M, hM⟩
    have hcom : IsFiniteLNormal L (M.comap e.symm.toMonoidHom) :=
      isFiniteLNormal_comap e.symm.toMonoidHom hM
    have := hx ⟨M.comap e.symm.toMonoidHom, hcom⟩
    simpa [Subgroup.mem_comap] using this
  · intro x hx
    change e x ∈ proLKernel (K := K) L
    rw [proLKernel, Subgroup.mem_iInf] at hx ⊢
    intro ⟨M, hM⟩
    have hcom : IsFiniteLNormal L (M.comap e.toMonoidHom) :=
      isFiniteLNormal_comap e.toMonoidHom hM
    exact hx ⟨M.comap e.toMonoidHom, hcom⟩

lemma map_proLKernel_le_of_hom {K₁ K₂ : Type u} [Group K₁] [Group K₂] {L : Set ℕ}
    (f : K₁ →* K₂) : Subgroup.map f (proLKernel (K := K₁) L) ≤ proLKernel (K := K₂) L := by
  rintro _ ⟨x, hx, rfl⟩
  rw [proLKernel, Subgroup.mem_iInf]
  intro ⟨M, hM⟩
  exact (Subgroup.mem_iInf.mp hx) ⟨M.comap f, isFiniteLNormal_comap f hM⟩

lemma main_aux (G Q F : Type u) [Group G] [Group Q] [Group F] (π : G →* Q) (L : Set ℕ) :
    let K := π.ker
    let NK := proLKernel (K := K) L
    let N := Subgroup.map K.subtype NK
    let G' := G ⧸ N
    NK.Characteristic ∧ N.Normal ∧ N ≤ K ∧
    (∃ (i : (K ⧸ NK) →* G') (p : G' →* Q),
      Function.Injective i ∧ p.comp (QuotientGroup.mk' N) = π ∧
      MonoidHom.ker p = i.range ∧ (Function.Surjective π → Function.Surjective p)) ∧
    (∀ s : Q →* G, π.comp s = MonoidHom.id Q →
      ∃ (i : (K ⧸ NK) →* G') (p : G' →* Q) (s' : Q →* G') (φ : Q →* MulAut (K ⧸ NK)),
        p.comp (QuotientGroup.mk' N) = π ∧ p.comp s' = MonoidHom.id Q ∧
        Nonempty (G' ≃* (K ⧸ NK) ⋊[φ] Q) ∧
        (∀ x : K ⧸ NK, i x = (QuotientGroup.mk' N) (K.subtype (Quotient.out x))) ∧
        (∀ (q : Q) (x : K ⧸ NK), i (φ q x) = s' q * i x * (s' q)⁻¹)) ∧
    (∀ (ι : F →* G), π.comp ι = 1 →
      ∃ (j : (F ⧸ proLKernel (K := F) L) →* (K ⧸ NK)) (i : (K ⧸ NK) →* G') (p : G' →* Q),
        p.comp (QuotientGroup.mk' N) = π ∧ Function.Injective i ∧
        (∀ x : F, i (j (QuotientGroup.mk' (proLKernel (K := F) L) x)) = QuotientGroup.mk' N (ι x)) ∧
        p.comp (i.comp j) = 1) ∧
    (∀ M : Subgroup K, IsFiniteLNormal L M → NK ≤ M) ∧
    ∃ ψ : (K ⧸ NK) →* (∀ M : { M : Subgroup K // IsFiniteLNormal L M }, K ⧸ M.1),
      Function.Injective ψ ∧
      ∀ (x : K) (M : { M : Subgroup K // IsFiniteLNormal L M }),
        ψ (QuotientGroup.mk' NK x) M = QuotientGroup.mk' M.1 x := by
  intro K NK N G'
  have hchar : NK.Characteristic := proLKernel_char L
  have hNK_norm : NK.Normal := proLKernel_normal L
  have hN_le : N ≤ K := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hN_norm : N.Normal := by
    refine ⟨fun x hx g => ?_⟩
    rcases hx with ⟨y, hy, rfl⟩
    let c : MulAut K :=
      { toFun := fun z => ⟨g * z.1 * g⁻¹, (inferInstance : K.Normal).conj_mem z.1 z.2 g⟩
        invFun := fun z => ⟨g⁻¹ * z.1 * g, by
          have := (inferInstance : K.Normal).conj_mem z.1 z.2 g⁻¹; simpa [mul_assoc] using this⟩
        left_inv := fun z => Subtype.ext (by group)
        right_inv := fun z => Subtype.ext (by group)
        map_mul' := fun a b => Subtype.ext (by
          change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
    have hfixed : NK.comap c.toMonoidHom = NK := hchar.fixed c
    have hmem : c y ∈ NK := by
      have : y ∈ NK.comap c.toMonoidHom := hfixed.symm ▸ hy
      exact this
    exact ⟨c y, hmem, rfl⟩
  let i : (K ⧸ NK) →* G' :=
    QuotientGroup.lift NK ((QuotientGroup.mk' N).comp K.subtype) fun x hx => by
      change QuotientGroup.mk' N x.1 = 1
      exact (QuotientGroup.eq_one_iff x.1).mpr ⟨x, hx, rfl⟩
  have hi_mk : ∀ x : K, i (QuotientGroup.mk' NK x) = QuotientGroup.mk' N x.1 := fun _ => rfl
  have hi_inj : Function.Injective i := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro q hq
    refine Quotient.inductionOn' q (fun x hx => ?_) hq
    change QuotientGroup.mk' N x.1 = 1 at hx
    rcases (QuotientGroup.eq_one_iff x.1).mp hx with ⟨y, hy, hyx⟩
    have : x = y := Subtype.ext hyx.symm
    subst this
    change (x : K ⧸ NK) = 1
    exact (QuotientGroup.eq_one_iff x).mpr hy
  let p : G' →* Q :=
    QuotientGroup.lift N π fun g hg => by
      exact hN_le hg
  have hp_comp : p.comp (QuotientGroup.mk' N) = π := by ext g; rfl
  have hker_p : MonoidHom.ker p = i.range := by
    ext q; constructor
    · intro hq
      refine Quotient.inductionOn' q (fun g hg => ?_) hq
      have hgK : g ∈ K := hg
      exact ⟨QuotientGroup.mk' NK ⟨g, hgK⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      refine Quotient.inductionOn' x (fun y => ?_)
      change π y.1 = 1; exact y.2
  have hp_surj : Function.Surjective π → Function.Surjective p := by
    intro hsurj q
    obtain ⟨g, rfl⟩ := hsurj q
    exact ⟨QuotientGroup.mk' N g, rfl⟩
  -- Semidirect product splitting from a section `s : Q →* G`.
  have hsplit : ∀ s : Q →* G, π.comp s = MonoidHom.id Q →
      ∃ (i' : (K ⧸ NK) →* G') (p' : G' →* Q) (s' : Q →* G') (φ : Q →* MulAut (K ⧸ NK)),
        p'.comp (QuotientGroup.mk' N) = π ∧ p'.comp s' = MonoidHom.id Q ∧
        Nonempty (G' ≃* (K ⧸ NK) ⋊[φ] Q) ∧
        (∀ x : K ⧸ NK, i' x = (QuotientGroup.mk' N) (K.subtype (Quotient.out x))) ∧
        (∀ (q : Q) (x : K ⧸ NK), i' (φ q x) = s' q * i' x * (s' q)⁻¹) := by
    intro s hs
    let s' : Q →* G' := (QuotientGroup.mk' N).comp s
    have hps' : p.comp s' = MonoidHom.id Q := by
      ext q; change π (s q) = q; exact congrArg (fun f : Q →* Q => f q) hs
    let conjK : Q →* MulAut K :=
      { toFun := fun q =>
          { toFun := fun z => ⟨s q * z.1 * (s q)⁻¹, (inferInstance : K.Normal).conj_mem z.1 z.2 (s q)⟩
            invFun := fun z => ⟨(s q)⁻¹ * z.1 * s q, by
              have := (inferInstance : K.Normal).conj_mem z.1 z.2 (s q)⁻¹; simpa [mul_assoc] using this⟩
            left_inv := fun z => Subtype.ext (by group)
            right_inv := fun z => Subtype.ext (by group)
            map_mul' := fun a b => Subtype.ext (by
              change s q * (a.1 * b.1) * (s q)⁻¹ = (s q * a.1 * (s q)⁻¹) * (s q * b.1 * (s q)⁻¹); group) }
        map_one' := by ext z; simp
        map_mul' := fun q₁ q₂ => by ext z; simp [map_mul, mul_assoc] }
    let φ : Q →* MulAut (K ⧸ NK) :=
      { toFun := fun q =>
          MulEquiv.ofBijective
            (QuotientGroup.lift NK ((QuotientGroup.mk' NK).comp (conjK q).toMonoidHom) fun z hz => by
              change ((conjK q z : K) : K ⧸ NK) = 1
              rw [QuotientGroup.eq_one_iff]
              have hfix : NK.comap (conjK q).toMonoidHom = NK := hchar.fixed (conjK q)
              have : z ∈ NK.comap (conjK q).toMonoidHom := by rwa [hfix]
              exact this)
            ⟨by
              rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
              intro x hx
              refine Quotient.inductionOn' x (fun z hz => ?_) hx
              change ((conjK q z : K) : K ⧸ NK) = 1 at hz
              rw [QuotientGroup.eq_one_iff] at hz
              have hfix : NK.comap (conjK q).toMonoidHom = NK := hchar.fixed (conjK q)
              have hzNK : z ∈ NK := by
                have : z ∈ NK.comap (conjK q).toMonoidHom := hz
                rwa [hfix] at this
              change (z : K ⧸ NK) = 1
              exact (QuotientGroup.eq_one_iff z).mpr hzNK,
             by
              intro y
              refine Quotient.inductionOn' y (fun z => ?_)
              refine ⟨QuotientGroup.mk' NK ((conjK q).symm z), ?_⟩
              change QuotientGroup.mk' NK (conjK q ((conjK q).symm z)) = QuotientGroup.mk' NK z
              simp⟩
        map_one' := by ext x; refine Quotient.inductionOn' x fun z => by simp
        map_mul' := fun q₁ q₂ => by
          ext x; refine Quotient.inductionOn' x fun z => by
            change QuotientGroup.mk' NK (conjK (q₁ * q₂) z) = QuotientGroup.mk' NK (conjK q₁ (conjK q₂ z))
            simp [map_mul] }
    have hi_out : ∀ x : K ⧸ NK, i x = (QuotientGroup.mk' N) (K.subtype (Quotient.out x)) := by
      intro x
      conv_lhs => rw [← Quotient.out_eq x]
      rfl
    have hconj : ∀ (q : Q) (x : K ⧸ NK), i (φ q x) = s' q * i x * (s' q)⁻¹ := by
      intro q x
      refine Quotient.inductionOn' x (fun z => ?_)
      change QuotientGroup.mk' N (s q * z.1 * (s q)⁻¹) =
        QuotientGroup.mk' N (s q) * QuotientGroup.mk' N z.1 * (QuotientGroup.mk' N (s q))⁻¹
      simp [map_mul, map_inv]
    let toG : ((K ⧸ NK) ⋊[φ] Q) →* G' :=
      SemidirectProduct.lift i s' fun q => by
        ext x; exact hconj q x
    have hbij : Function.Bijective toG := by
      constructor
      · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
        rintro ⟨x, q⟩ hxq
        have hp_xq : p (toG ⟨x, q⟩) = 1 := by
          rw [show toG ⟨x, q⟩ = 1 from hxq, map_one]
        have hq1 : q = 1 := by
          have : p (i x * s' q) = 1 := hp_xq
          rw [map_mul, show p (i x) = 1 from by
            have : i x ∈ i.range := ⟨x, rfl⟩
            rwa [← hker_p] at this, one_mul,
            show p (s' q) = q from congrArg (fun f : Q →* Q => f q) hps'] at this
          exact this
        subst hq1
        have hix : i x = 1 := by
          have : i x * s' 1 = 1 := hxq
          simpa using this
        have hx1 : x = 1 := hi_inj (hix.trans (map_one i).symm)
        subst hx1; rfl
      · intro g
        let q := p g
        have hmem : g * (s' q)⁻¹ ∈ MonoidHom.ker p := by
          change p (g * (s' q)⁻¹) = 1
          rw [map_mul, map_inv, show p (s' q) = q from congrArg (fun f : Q →* Q => f q) hps',
            mul_inv_cancel]
        rw [hker_p] at hmem
        rcases hmem with ⟨x, hx⟩
        refine ⟨⟨x, q⟩, ?_⟩
        change i x * s' q = g
        rw [hx, inv_mul_cancel_right]
    exact ⟨i, p, s', φ, hp_comp, hps', ⟨(MulEquiv.ofBijective toG hbij).symm⟩, hi_out, hconj⟩
  -- Factorization of `ι : F →* G` with `π ∘ ι = 1`.
  have hfact : ∀ (ι : F →* G), π.comp ι = 1 →
      ∃ (j : (F ⧸ proLKernel (K := F) L) →* (K ⧸ NK)) (i' : (K ⧸ NK) →* G') (p' : G' →* Q),
        p'.comp (QuotientGroup.mk' N) = π ∧ Function.Injective i' ∧
        (∀ x : F, i' (j (QuotientGroup.mk' (proLKernel (K := F) L) x)) = QuotientGroup.mk' N (ι x)) ∧
        p'.comp (i'.comp j) = 1 := by
    intro ι hι
    let ιK : F →* K :=
      { toFun := fun x => ⟨ι x, congrArg (fun f : F →* Q => f x) hι⟩
        map_one' := Subtype.ext (map_one ι)
        map_mul' := fun a b => Subtype.ext (map_mul ι a b) }
    let j : (F ⧸ proLKernel (K := F) L) →* (K ⧸ NK) :=
      QuotientGroup.lift (proLKernel (K := F) L) ((QuotientGroup.mk' NK).comp ιK) fun x hx => by
        change ((ιK x : K) : K ⧸ NK) = 1
        rw [QuotientGroup.eq_one_iff]
        exact map_proLKernel_le_of_hom ιK ⟨x, hx, rfl⟩
    refine ⟨j, i, p, hp_comp, hi_inj, fun x => rfl, ?_⟩
    apply MonoidHom.ext; intro q
    refine Quotient.inductionOn' q (fun x => ?_)
    change p (i (j (QuotientGroup.mk' (proLKernel (K := F) L) x))) = 1
    change π (ι x) = 1
    exact congrArg (fun f : F →* Q => f x) hι
  -- Residual finite-`L` embedding.
  have hle : ∀ M : Subgroup K, IsFiniteLNormal L M → NK ≤ M :=
    fun M hM => iInf_le (fun m : { m : Subgroup K // IsFiniteLNormal L m } => m.1) ⟨M, hM⟩
  let ψ : (K ⧸ NK) →* (∀ M : { M : Subgroup K // IsFiniteLNormal L M }, K ⧸ M.1) :=
    { toFun := fun x M =>
        QuotientGroup.lift NK (QuotientGroup.mk' M.1) (fun y hy =>
          (QuotientGroup.eq_one_iff y).mpr (hle M.1 M.2 hy)) x
      map_one' := funext fun M => by simp
      map_mul' := fun a b => funext fun M => by simp }
  have hψ_inj : Function.Injective ψ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro q hq
    refine Quotient.inductionOn' q (fun x hx => ?_) hq
    have hxNK : x ∈ NK := by
      change x ∈ proLKernel (K := K) L
      rw [proLKernel, Subgroup.mem_iInf]
      intro M
      have hM : ψ (QuotientGroup.mk' NK x) M = 1 := congrFun hx M
      exact (QuotientGroup.eq_one_iff x).mp hM
    change (x : K ⧸ NK) = 1
    exact (QuotientGroup.eq_one_iff x).mpr hxNK
  exact ⟨hchar, hN_norm, hN_le, ⟨i, p, hi_inj, hp_comp, hker_p, hp_surj⟩, hsplit, hfact,
    hle, ψ, hψ_inj, fun _ _ => rfl⟩

end OMA302696

theorem OMA.solution : type_of% @OMA.S_mo_302696.main := fun G Q F _ _ _ π L => by
  exact OMA302696.main_aux G Q F π L
