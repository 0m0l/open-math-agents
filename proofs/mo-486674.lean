import OMAStatements.S_mo_486674

open OMA.S_mo_486674 DoubleCoset

section

variable {G S W L : Type*} [Group G] [Group S] [Group W]

private theorem mem_stabilizer (I K : Subgroup G) (t : G) (x : K) :
    x ∈ stabilizer I K t ↔ t * (x : G) * t⁻¹ ∈ I := Iff.rfl

private theorem intoFiber_bijective (I K : Subgroup G) (hIK : I ≤ K) (t : G) :
    Function.Bijective (intoFiber I K hIK t) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro x y h
    have h' : mk I I (t * (x : G)) = mk I I (t * (y : G)) := congrArg Subtype.val h
    obtain ⟨a, ha, b, hb, heq⟩ := (DoubleCoset.eq _ _ _ _).mp h'
    have hconj : t⁻¹ * a * t = (y : G) * b⁻¹ * (x : G)⁻¹ := by
      calc
        t⁻¹ * a * t = t⁻¹ * (a * (t * (x : G)) * b) * b⁻¹ * (x : G)⁻¹ := by group
        _ = (y : G) * b⁻¹ * (x : G)⁻¹ := by rw [← heq]; group
    let l : K := ⟨t⁻¹ * a * t, by
      rw [hconj]
      exact K.mul_mem (K.mul_mem y.property (K.inv_mem (hIK hb))) (K.inv_mem x.property)⟩
    change mk (stabilizer I K t) (I.comap K.subtype) x =
      mk (stabilizer I K t) (I.comap K.subtype) y
    refine (DoubleCoset.eq _ _ _ _).mpr ⟨l, ?_, ⟨b, hIK hb⟩, hb, ?_⟩
    · rw [mem_stabilizer]
      change t * (t⁻¹ * a * t) * t⁻¹ ∈ I
      convert ha using 1; group
    · apply Subtype.ext
      change (y : G) = t⁻¹ * a * t * (x : G) * b
      rw [hconj]
      group
  · intro q
    rcases q with ⟨q, hq⟩
    revert hq
    refine Quotient.inductionOn q ?_
    intro g hg
    change mk I K g = mk I K t at hg
    obtain ⟨a, ha, b, hb, heq⟩ := (DoubleCoset.eq _ _ _ _).mp hg.symm
    refine ⟨mk (stabilizer I K t) (I.comap K.subtype) ⟨b, hb⟩, ?_⟩
    apply Subtype.ext
    change mk I I (t * b) = mk I I g
    exact (DoubleCoset.eq _ _ _ _).mpr ⟨a, ha, 1, I.one_mem, by simpa [mul_assoc] using heq⟩

private theorem reduction_bijective (red : G →* S) (hr : Function.Surjective red)
    (H J : Subgroup G) (B : Subgroup S) (hJ : J = B.comap red) :
    Function.Bijective (reduction red H J B hJ) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro x y h
    change mk (H.map red) B (red x) = mk (H.map red) B (red y) at h
    obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, heq⟩ := (DoubleCoset.eq _ _ _ _).mp h
    change mk H J x = mk H J y
    refine (DoubleCoset.eq _ _ _ _).mpr ⟨a, ha, (a * x)⁻¹ * y, ?_, by group⟩
    rw [hJ]
    change red ((a * x)⁻¹ * y) ∈ B
    simpa only [map_mul, map_inv, heq, inv_mul_cancel_left] using hb
  · intro q
    refine Quotient.inductionOn q ?_
    intro s
    obtain ⟨g, rfl⟩ := hr s
    exact ⟨mk H J g, rfl⟩

private theorem translated_eq (D B : Subgroup S) (c : S)
    (hc : ∀ z : S, z ∈ D ↔ c⁻¹ * z * c ∈ B) (x y : S) :
    mk D B x = mk D B y ↔ mk B B (c⁻¹ * x) = mk B B (c⁻¹ * y) := by
  simp only [DoubleCoset.eq]
  constructor
  · rintro ⟨a, ha, b, hb, heq⟩
    refine ⟨c⁻¹ * a * c, (hc a).mp ha, b, hb, ?_⟩
    rw [heq]
    group
  · rintro ⟨a, ha, b, hb, heq⟩
    refine ⟨c * a * c⁻¹, (hc _).mpr ?_, b, hb, ?_⟩
    · convert ha using 1; group
    · calc
        y = c * (c⁻¹ * y) := by group
        _ = (c * a * c⁻¹) * x * b := by rw [heq]; group

private theorem mixedBruhat (D B N : Subgroup S) (label : N →* W)
    (n : W → N) (hn : ∀ w, label (n w) = w) (c : N)
    (hc : ∀ z : S, z ∈ D ↔ (c : S)⁻¹ * z * (c : S) ∈ B)
    (cover : Function.Surjective (fun a : N => mk B B (a : S)))
    (separate : ∀ a b : N, mk B B (a : S) = mk B B (b : S) ↔ label a = label b) :
    Function.Bijective (fun w => mk D B (n w : S)) := by
  constructor
  · intro u v h
    have h' := (translated_eq D B (c : S) hc (n u : S) (n v : S)).mp h
    have hlabel := (separate (c⁻¹ * n u) (c⁻¹ * n v)).mp h'
    simpa [hn] using hlabel
  · intro q
    refine Quotient.inductionOn q ?_
    intro s
    obtain ⟨a, ha⟩ := cover (mk B B ((c : S)⁻¹ * s))
    refine ⟨label (c * a), (translated_eq D B (c : S) hc _ _).mpr ?_⟩
    refine Eq.trans ?_ ha
    apply (separate (c⁻¹ * n (label (c * a))) a).mpr
    simp [hn]

private theorem principal_of_product {X Y : Type*} (p : X → Y) (i : L → Y)
    (hi : Function.Injective i) (f : L × W → X) (hf : Function.Bijective f)
    (commutes : ∀ z, p (f z) = i z.1) : PrincipalRight W p := by
  let e := Equiv.ofBijective f hf
  let act (x : X) (w : W) := e ((e.symm x).1, (e.symm x).2 * w)
  have he (z : L × W) : p (e z) = i z.1 := commutes z
  have he' (x : X) : p x = i (e.symm x).1 := by
    simpa using he (e.symm x)
  have preserves (x : X) (w : W) : p (act x w) = p x :=
    (he ((e.symm x).1, (e.symm x).2 * w)).trans (he' x).symm
  refine ⟨act, preserves, ?_, ?_, ?_⟩
  · intro x
    simp [act]
  · intro x u v
    simp [act, mul_assoc]
  · intro x
    constructor
    · intro u v huv
      have hv : e ((e.symm x).1, (e.symm x).2 * u) =
          e ((e.symm x).1, (e.symm x).2 * v) := congrArg Subtype.val huv
      exact mul_left_cancel (congrArg Prod.snd (e.injective hv))
    · intro y
      have hfst : (e.symm y.val).1 = (e.symm x).1 :=
        hi ((he' y.val).symm.trans (y.property.trans (he' x)))
      refine ⟨(e.symm x).2⁻¹ * (e.symm y.val).2, Subtype.ext ?_⟩
      change e ((e.symm x).1, (e.symm x).2 * ((e.symm x).2⁻¹ * (e.symm y.val).2)) = y.val
      have hpair : ((e.symm x).1, (e.symm x).2 * ((e.symm x).2⁻¹ * (e.symm y.val).2)) =
          e.symm y.val := by
        apply Prod.ext
        · exact hfst.symm
        · change (e.symm x).2 * ((e.symm x).2⁻¹ * (e.symm y.val).2) = (e.symm y.val).2
          group
      exact (congrArg e hpair).trans (e.apply_symm_apply _)

end

theorem OMA.solution : type_of% @OMA.S_mo_486674.main := by
  intro G S W L _ _ _ I K hIK red hr B N hI t base label _ n hn r hrep cover separate residueBorel
  have localData (μ : L) :
      Function.Bijective (intoFiber I K hIK (t μ)) ∧
      Function.Bijective (reduction red (stabilizer I K (t μ)) (I.comap K.subtype) B hI) ∧
      Function.Bijective (fun w => mk ((stabilizer I K (t μ)).map red) B (n w : S)) := by
    obtain ⟨c, hc⟩ := residueBorel μ
    exact ⟨intoFiber_bijective I K hIK (t μ), reduction_bijective red hr _ _ B hI,
      mixedBruhat _ B N label n hn c hc cover separate⟩
  have lands (p : L × W) :
      projection I K hIK (mk I I (t p.1 * (r p.2 : G))) = mk I K (t p.1) := by
    change mk I K (t p.1 * (r p.2 : G)) = mk I K (t p.1)
    exact ((DoubleCoset.eq _ _ _ _).mpr ⟨1, I.one_mem, r p.2, (r p.2).property, by simp⟩).symm
  have parametrizes (μ : L) :
      Function.Bijective (fun w => mk (stabilizer I K (t μ)) (I.comap K.subtype) (r w)) := by
    have h := (localData μ).2.2
    have hred := (localData μ).2.1
    have reduces (w : W) : reduction red (stabilizer I K (t μ)) (I.comap K.subtype) B hI
        (mk (stabilizer I K (t μ)) (I.comap K.subtype) (r w)) =
        mk ((stabilizer I K (t μ)).map red) B (n w : S) := by
      change mk ((stabilizer I K (t μ)).map red) B (red (r w)) = _
      rw [hrep]
    constructor
    · intro a b hab
      apply h.1
      exact (reduces a).symm.trans ((congrArg _ hab).trans (reduces b))
    · intro q
      obtain ⟨w, hw⟩ := h.2 (reduction red (stabilizer I K (t μ)) (I.comap K.subtype) B hI q)
      exact ⟨w, hred.1 ((reduces w).trans hw)⟩
  have total : Function.Bijective (fun p : L × W => mk I I (t p.1 * (r p.2 : G))) := by
    constructor
    · rintro ⟨μ, u⟩ ⟨ν, v⟩ h
      have hμν : μ = ν := base.1 ((lands (μ, u)).symm.trans
        ((congrArg (projection I K hIK) h).trans (lands (ν, v))))
      subst ν
      have hfiber := (localData μ).1.1
      have hw := (parametrizes μ).1 (hfiber (Subtype.ext h))
      exact Prod.ext rfl hw
    · intro q
      obtain ⟨μ, hμ⟩ := base.2 (projection I K hIK q)
      obtain ⟨z, hz⟩ := (localData μ).1.2 ⟨q, hμ.symm⟩
      obtain ⟨w, rfl⟩ := (parametrizes μ).2 z
      exact ⟨(μ, w), congrArg Subtype.val hz⟩
  exact ⟨localData, total, lands, principal_of_product (projection I K hIK) _ base.1 _ total lands⟩
