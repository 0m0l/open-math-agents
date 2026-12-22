import OMAStatements.S_mo_486674

open OMA.S_mo_486674 DoubleCoset

namespace OMA.P_mo_486674

variable {G S W L : Type*} [Group G] [Group S] [Group W]

lemma fiber_bij (I K : Subgroup G) (hIK : I ≤ K) (t : G) :
    Function.Bijective (intoFiber I K hIK t) := by
  constructor
  · intro x y h
    obtain ⟨x, rfl⟩ := Quotient.exists_rep x
    obtain ⟨y, rfl⟩ := Quotient.exists_rep y
    have he : mk I I (t * (x : G)) = mk I I (t * (y : G)) :=
      congrArg Subtype.val h
    obtain ⟨a, ha, b, hb, he⟩ := (DoubleCoset.eq _ _ _ _).mp he
    let b' : K := ⟨b, hIK hb⟩
    let a' : K := y * b'⁻¹ * x⁻¹
    have hac : (a' : G) = t⁻¹ * a * t := by
      change (y : G) * b⁻¹ * (x : G)⁻¹ = t⁻¹ * a * t
      have hy : (y : G) = t⁻¹ * (a * (t * (x : G)) * b) := by
        rw [← he]
        group
      rw [hy]
      group
    apply (DoubleCoset.eq _ _ _ _).mpr
    refine ⟨a', ?_, b', hb, ?_⟩
    · change t * (a' : G) * t⁻¹ ∈ I
      rw [hac]
      simpa [mul_assoc] using ha
    · dsimp [a']
      group
  · rintro ⟨q, hq⟩
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    change mk I K g = mk I K t at hq
    obtain ⟨a, ha, b, hb, he⟩ := (DoubleCoset.eq _ _ _ _).mp hq.symm
    refine ⟨mk _ _ ⟨b, hb⟩, ?_⟩
    apply Subtype.ext
    change mk I I (t * b) = mk I I g
    exact (DoubleCoset.eq _ _ _ _).mpr ⟨a, ha, 1, I.one_mem, by simpa [mul_assoc] using he⟩

lemma red_bij (red : G →* S) (hr : Function.Surjective red)
    (H J : Subgroup G) (B : Subgroup S) (hJ : J = B.comap red) :
    Function.Bijective (reduction red H J B hJ) := by
  constructor
  · intro x y h
    obtain ⟨x, rfl⟩ := Quotient.exists_rep x
    obtain ⟨y, rfl⟩ := Quotient.exists_rep y
    change mk (H.map red) B (red x) = mk (H.map red) B (red y) at h
    obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, he⟩ := (DoubleCoset.eq _ _ _ _).mp h
    refine (DoubleCoset.eq _ _ _ _).mpr ⟨a, ha, x⁻¹ * a⁻¹ * y, ?_, by group⟩
    rw [hJ]
    change red (x⁻¹ * a⁻¹ * y) ∈ B
    rw [map_mul, map_mul, map_inv, map_inv, he]
    convert hb using 1 <;> group
  · intro q
    obtain ⟨z, rfl⟩ := Quotient.exists_rep q
    obtain ⟨x, rfl⟩ := hr z
    exact ⟨mk H J x, rfl⟩

lemma shifted_eq (H B : Subgroup S) (c : S)
    (hc : ∀ z : S, z ∈ H ↔ c⁻¹ * z * c ∈ B) (x y : S) :
    mk H B x = mk H B y ↔ mk B B (c⁻¹ * x) = mk B B (c⁻¹ * y) := by
  rw [DoubleCoset.eq, DoubleCoset.eq]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨c⁻¹ * a * c, (hc a).mp ha, b, hb, by group⟩
  · rintro ⟨a, ha, b, hb, he⟩
    refine ⟨c * a * c⁻¹, (hc _).mpr ?_, b, hb, ?_⟩
    · convert ha using 1 <;> group
    · calc
        y = c * (c⁻¹ * y) := by group
        _ = c * (a * (c⁻¹ * x) * b) := by rw [he]
        _ = c * a * c⁻¹ * x * b := by group

lemma weyl_bij (H B N : Subgroup S) (label : N →* W)
    (n : W → N) (hn : ∀ w, label (n w) = w)
    (cover : Function.Surjective (fun a : N => mk B B (a : S)))
    (separate : ∀ a b : N, mk B B (a : S) = mk B B (b : S) ↔ label a = label b)
    (c : N) (hc : ∀ z : S, z ∈ H ↔ (c : S)⁻¹ * z * (c : S) ∈ B) :
    Function.Bijective (fun w => mk H B (n w : S)) := by
  constructor
  · intro u v h
    have h' := (shifted_eq H B c hc (n u) (n v)).mp h
    have h'' := (separate (c⁻¹ * n u) (c⁻¹ * n v)).mp h'
    simpa [map_mul, hn] using h''
  · intro q
    obtain ⟨z, rfl⟩ := Quotient.exists_rep q
    obtain ⟨a, ha⟩ := cover (mk B B ((c : S)⁻¹ * z))
    refine ⟨label (c * a), (shifted_eq H B c hc _ _).mpr ?_⟩
    rw [← ha]
    exact (separate (c⁻¹ * n (label (c * a))) a).mpr (by simp [map_mul, hn])

lemma principal_of_coords {X Y : Type*} (p : X → Y)
    (e : L × W ≃ X) (b : L ≃ Y) (h : ∀ z, p (e z) = b z.1) :
    PrincipalRight W p := by
  let act (x : X) (w : W) := e ((e.symm x).1, (e.symm x).2 * w)
  have hp : ∀ x w, p (act x w) = p x := by
    intro x w
    simpa [act, h] using (h (e.symm x)).symm
  refine ⟨act, hp, ?_, ?_, ?_⟩
  · intro x
    simp [act]
  · intro x u v
    simp [act, mul_assoc]
  · intro x
    constructor
    · intro u v he
      have hh := e.injective (congrArg Subtype.val he)
      exact mul_left_cancel (congrArg Prod.snd hh)
    · intro ⟨y, hy⟩
      have hh : (e.symm y).1 = (e.symm x).1 := b.injective (by
        rw [← h, ← h]
        simpa using hy)
      refine ⟨(e.symm x).2⁻¹ * (e.symm y).2, ?_⟩
      apply Subtype.ext
      simp [act, hh.symm]

end OMA.P_mo_486674

open OMA.P_mo_486674

theorem OMA.solution : type_of% @OMA.S_mo_486674.main := by
  classical
  intro G S W L _ _ _ I K hIK red hr B N hI t base label _ n hn r hrep cover separate residueBorel
  have hf : ∀ μ, Function.Bijective (intoFiber I K hIK (t μ)) := fun μ => fiber_bij I K hIK _
  have hd : ∀ μ, Function.Bijective (reduction red (stabilizer I K (t μ)) (I.comap K.subtype) B hI) :=
    fun μ => red_bij red hr _ _ B hI
  have hw : ∀ μ, Function.Bijective (fun w => mk ((stabilizer I K (t μ)).map red) B (n w : S)) := by
    intro μ
    obtain ⟨c, hc⟩ := residueBorel μ
    exact weyl_bij _ B N label n hn cover separate c hc
  have hl : ∀ μ, Function.Bijective (fun w => mk (stabilizer I K (t μ)) (I.comap K.subtype) (r w)) := by
    intro μ
    have he : ∀ w, reduction red _ _ B hI (mk (stabilizer I K (t μ)) (I.comap K.subtype) (r w)) =
        mk ((stabilizer I K (t μ)).map red) B (n w : S) := by
      intro w
      change mk _ _ (red (r w)) = _
      rw [hrep]
    constructor
    · intro u v huv
      apply (hw μ).1
      exact (he u).symm.trans ((congrArg (reduction red _ _ B hI) huv).trans (he v))
    · intro q
      obtain ⟨w, h⟩ := (hw μ).2 (reduction red _ _ B hI q)
      exact ⟨w, (hd μ).1 ((he w).trans h)⟩
  have hp : ∀ p : L × W, projection I K hIK (mk I I (t p.1 * (r p.2 : G))) = mk I K (t p.1) := by
    intro p
    exact ((intoFiber I K hIK (t p.1)) (mk _ _ (r p.2))).property
  have hloc : ∀ μ, Function.Bijective (fun w => intoFiber I K hIK (t μ)
      (mk _ _ (r w))) := fun μ => (hf μ).comp (hl μ)
  have hg : Function.Bijective (fun p : L × W => mk I I (t p.1 * (r p.2 : G))) := by
    constructor
    · rintro ⟨μ,u⟩ ⟨ν,v⟩ h
      have hm : μ = ν := base.1 ((hp (μ,u)).symm.trans ((congrArg (projection I K hIK) h).trans (hp (ν,v))))
      subst ν
      have hv : u = v := (hloc μ).1 (Subtype.ext h)
      subst v
      rfl
    · intro q
      obtain ⟨μ, hμ⟩ := base.2 (projection I K hIK q)
      obtain ⟨w, h⟩ := (hloc μ).2 ⟨q, hμ.symm⟩
      exact ⟨(μ,w), congrArg Subtype.val h⟩
  exact ⟨fun μ => ⟨hf μ, hd μ, hw μ⟩, hg, hp, principal_of_coords _ (Equiv.ofBijective _ hg) (Equiv.ofBijective _ base) hp⟩
