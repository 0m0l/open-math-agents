import OMAStatements.S_mo_482156

open OMA.S_mo_482156

theorem OMA.solution : type_of% @OMA.S_mo_482156.main := by
  classical
  intro T P A G L _ _ _ _ _ _ _ _ _ _ _ _ _ _ q b hq N _ hN hA hgeom hex c hc
  have hsur : Function.Surjective q := by
    intro p
    obtain ⟨t, ht⟩ := hA (b p)
    change b (q t) = b p at ht
    have hp : (q t)⁻¹ * p ∈ b.ker := by
      change b ((q t)⁻¹ * p) = 1
      simp [ht]
    obtain ⟨v, hv⟩ := hgeom ⟨_, hp⟩
    have hv' : q (v : T) = (q t)⁻¹ * p := congrArg Subtype.val hv
    exact ⟨t * (v : T), by simp [hv']⟩
  have hk : N = q.ker := by
    ext t
    constructor
    · intro ht
      have hbt := hN ht
      let v := fiberInclusion q b hN ⟨t, ht⟩
      have hm : v ∈ (geometricProjection q b).ker := by
        rw [← hex]
        exact ⟨⟨t, ht⟩, rfl⟩
      exact congrArg Subtype.val (show geometricProjection q b v = 1 from hm)
    · intro ht
      change q t = 1 at ht
      have hbt : t ∈ (b.comp q).ker := by
        change b (q t) = 1
        simp [ht]
      have hm : (⟨t, hbt⟩ : (b.comp q).ker) ∈ (geometricProjection q b).ker := by
        apply Subtype.ext
        exact ht
      rw [← hex] at hm
      obtain ⟨n, hn⟩ := hm
      have he : (n : T) = t := congrArg Subtype.val hn
      exact he ▸ n.property
  let e := QuotientGroup.liftEquiv N hsur hk
  have he (t : T) : e (QuotientGroup.mk t) = q t := rfl
  have h1 (s : Classes N c G) : classAction hc 1 s = s := by
    induction s using Quotient.inductionOn with
    | _ f =>
      change Quotient.mk _ (preconjugate hc 1 f) = Quotient.mk _ f
      congr 1
      apply Subtype.ext
      ext z
      change f.val (MulAut.conjNormal (1 : T)⁻¹ z) = f.val z
      congr 1
      apply Subtype.ext
      simp
  have hm (t u : T) (s : Classes N c G) :
      classAction hc (t * u) s = classAction hc t (classAction hc u s) := by
    induction s using Quotient.inductionOn with
    | _ f =>
      change Quotient.mk _ (preconjugate hc (t * u) f) =
        Quotient.mk _ (preconjugate hc t (preconjugate hc u f))
      congr 1
      apply Subtype.ext
      ext z
      change f.val (MulAut.conjNormal (t * u)⁻¹ z) =
        f.val (MulAut.conjNormal u⁻¹ (MulAut.conjNormal t⁻¹ z))
      congr 1
      apply Subtype.ext
      simp only [MulAut.conjNormal_apply, mul_inv_rev, inv_inv]
      group
  have hn (n : N) (s : Classes N c G) : classAction hc n s = s := by
    induction s using Quotient.inductionOn with
    | _ f =>
      change Quotient.mk _ (preconjugate hc (n : T) f) = Quotient.mk _ f
      apply Quotient.sound
      refine ⟨f.val n⁻¹, ?_⟩
      apply Subtype.ext
      ext z
      change MulAut.conj (f.val n⁻¹) (f.val z) = f.val (MulAut.conjNormal (n : T)⁻¹ z)
      have hz : MulAut.conjNormal (n : T)⁻¹ z = n⁻¹ * z * n := by
        apply Subtype.ext
        simp
      rw [hz]
      simp [MulAut.conj_apply]
  let a : T →* Equiv.Perm (Classes N c G) :=
    { toFun := fun t =>
        { toFun := classAction hc t
          invFun := classAction hc t⁻¹
          left_inv := fun s => by rw [← hm, inv_mul_cancel, h1]
          right_inv := fun s => by rw [← hm, mul_inv_cancel, h1] }
      map_one' := Equiv.ext h1
      map_mul' := fun t u => Equiv.ext (hm t u) }
  have ha : N ≤ a.ker := by
    intro t ht
    apply Equiv.ext
    exact hn ⟨t, ht⟩
  let r := (QuotientGroup.lift N a ha).comp e.symm.toMonoidHom
  have hr (t : T) (s : Classes N c G) : r (q t) s = classAction hc t s := by
    rw [← he t]
    change (QuotientGroup.lift N a ha) (e.symm (e (QuotientGroup.mk t))) s = _
    rw [e.symm_apply_apply, QuotientGroup.lift_mk']
    rfl
  refine ⟨⟨e, he⟩, hn, r, ⟨hr, ?_⟩, ?_⟩
  · have hclosed : IsClosed (N : Set T) := by
      rw [hk]
      change IsClosed {t : T | q t = 1}
      exact isClosed_eq hq continuous_const
    letI : CompactSpace N := isCompact_iff_compactSpace.mp hclosed.isCompact
    have hquot := hq.isClosedMap.isQuotientMap hq hsur
    intro s s'
    apply hquot.isCoinducing.isOpen_preimage.mp
    change IsOpen {t : T | r (q t) s = s'}
    simp only [hr]
    induction s using Quotient.inductionOn with
    | _ f =>
      apply isOpen_iff_forall_mem_open.mpr
      intro t ht
      let F : T × N → G := fun p => f.val (MulAut.conjNormal p.1⁻¹ p.2)
      have hF : Continuous F := by
        apply f.property.1.comp
        apply continuous_induced_rng.mpr
        change Continuous (fun p : T × N => p.1⁻¹ * (p.2 : T) * p.1⁻¹⁻¹)
        fun_prop
      let B : Set (T × N) := {p | F p ≠ F (t, p.2)}
      have hB : IsClosed B := by
        have hg : Continuous (fun p : T × N => F (t, p.2)) :=
          hF.comp (continuous_const.prodMk continuous_snd)
        exact (isClosed_discrete {p : G × G | p.1 ≠ p.2}).preimage (hF.prodMk hg)
      refine ⟨(Prod.fst '' B)ᶜ, ?_, (isClosedMap_fst_of_compactSpace B hB).isOpen_compl, ?_⟩
      · intro u hu
        have heq : preconjugate hc u f = preconjugate hc t f := by
          apply Subtype.ext
          ext z
          change F (u, z) = F (t, z)
          by_contra hne
          exact hu ⟨(u, z), hne, rfl⟩
        change Quotient.mk _ (preconjugate hc u f) = s'
        rw [heq]
        exact ht
      · rintro ⟨⟨u,z⟩, hne, rfl⟩
        exact hne rfl
  · intro r' hr'
    ext p s
    obtain ⟨t, rfl⟩ := hsur p
    rw [hr, hr'.1]
