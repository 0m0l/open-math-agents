import OMAStatements.S_mo_508534

open OMA.S_mo_508534

section
variable {R A C X Y : Type} [Ring R] [AddCommGroup A] [Module R A]
  [AddCommGroup C] [Module R C] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y]

private theorem pb_iff (E : Pre R A C X) (F : Pre R A C Y) (x : X × Y) :
    x ∈ pb E F ↔ E.β x.1 = F.β x.2 := by
  simp [pb, LinearMap.mem_ker, sub_eq_zero]

private theorem comp_zero (E : Pre R A C X) (a : A) : E.β (E.α a) = 0 :=
  LinearMap.congr_fun E.comp a

private theorem qalpha (E : Pre R A C X) (F : Pre R A C Y)
    (x : pb E F) (a : A) :
    (rel E F).mkQ x = (baer E F).α a ↔
      ∃ b : A, x.val.1 = E.α (a+b) ∧ x.val.2 = -F.α b := by
  let u : pb E F := ⟨(E.α a, 0), (pb_iff E F _).2 (by simp [comp_zero])⟩
  change Submodule.Quotient.mk x = Submodule.Quotient.mk u ↔ _
  rw [Submodule.Quotient.eq]
  change (∃ b : A, (E.α b, -F.α b) = (x.val.1 - E.α a, x.val.2 - 0)) ↔ _
  constructor
  · rintro ⟨b, h⟩
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp at h1 h2
    exact ⟨b, by rw [map_add]; exact (sub_eq_iff_eq_add'.mp h1.symm), by simpa using h2.symm⟩
  · rintro ⟨b, hb, hc⟩
    exact ⟨b, by simp [hb, hc, map_add]⟩

private theorem qzero (E : Pre R A C X) (F : Pre R A C Y) (x : pb E F) :
    (rel E F).mkQ x = 0 ↔ ∃ b : A, x.val.1 = E.α b ∧ x.val.2 = -F.α b := by
  simpa using qalpha E F x 0
end

theorem OMA.solution : type_of% @OMA.S_mo_508534.main := by
  intro R A C M1 M2 M3 _ _ _ _ _ _ _ _ _ _ _ E F G hE hF hG
  classical
  let p1 := LinearMap.fst R M1 (M2 × M3)
  let p2 := (LinearMap.fst R M2 M3).comp (LinearMap.snd R M1 (M2 × M3))
  let p3 := (LinearMap.snd R M2 M3).comp (LinearMap.snd R M1 (M2 × M3))
  let T := LinearMap.ker (E.β.comp p1 - F.β.comp p2) ⊓
    LinearMap.ker (F.β.comp p2 - G.β.comp p3)
  have tmem (x : M1 × M2 × M3) : x ∈ T ↔
      E.β x.1 = F.β x.2.1 ∧ F.β x.2.1 = G.β x.2.2 := by
    simp [T, p1, p2, p3, LinearMap.mem_ker, sub_eq_zero]
  let U := LinearMap.codRestrict (pb E F) ((p1.prod p2).comp T.subtype)
    (fun x => (pb_iff E F _).2 ((tmem x.val).1 x.property).1)
  let V := LinearMap.codRestrict (pb F G) ((p2.prod p3).comp T.subtype)
    (fun x => (pb_iff F G _).2 ((tmem x.val).1 x.property).2)
  let L₀ := LinearMap.codRestrict (pb (baer E F) G)
    (((rel E F).mkQ.comp U).prod (p3.comp T.subtype)) (fun x => by
      apply (pb_iff (baer E F) G _).2
      change E.β x.val.1 = G.β x.val.2.2
      exact ((tmem x.val).1 x.property).1.trans ((tmem x.val).1 x.property).2)
  let R₀ := LinearMap.codRestrict (pb E (baer F G))
    ((p1.comp T.subtype).prod ((rel F G).mkQ.comp V)) (fun x => by
      apply (pb_iff E (baer F G) _).2
      change E.β x.val.1 = F.β x.val.2.1
      exact ((tmem x.val).1 x.property).1)
  let L := (rel (baer E F) G).mkQ.comp L₀
  let H := (rel E (baer F G)).mkQ.comp R₀
  have lsur : Function.Surjective L := by
    intro z
    obtain ⟨y, rfl⟩ := (rel (baer E F) G).mkQ_surjective z
    obtain ⟨u, hu⟩ := (rel E F).mkQ_surjective y.val.1
    have h := (pb_iff (baer E F) G _).1 y.property
    rw [← hu] at h
    change E.β u.val.1 = G.β y.val.2 at h
    have h' := (pb_iff E F _).1 u.property
    let x : T := ⟨(u.val.1, u.val.2, y.val.2), (tmem _).2 ⟨h', h'.symm.trans h⟩⟩
    refine ⟨x, congrArg (rel (baer E F) G).mkQ (Subtype.ext ?_)⟩
    exact Prod.ext hu rfl
  have hsur : Function.Surjective H := by
    intro z
    obtain ⟨y, rfl⟩ := (rel E (baer F G)).mkQ_surjective z
    obtain ⟨u, hu⟩ := (rel F G).mkQ_surjective y.val.2
    have h := (pb_iff E (baer F G) _).1 y.property
    rw [← hu] at h
    change E.β y.val.1 = F.β u.val.1 at h
    let x : T := ⟨(y.val.1, u.val.1, u.val.2), (tmem _).2 ⟨h, (pb_iff F G _).1 u.property⟩⟩
    refine ⟨x, congrArg (rel E (baer F G)).mkQ (Subtype.ext ?_)⟩
    exact Prod.ext rfl hu
  have hk : LinearMap.ker L = LinearMap.ker H := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change (rel (baer E F) G).mkQ (L₀ x) = 0 ↔ (rel E (baer F G)).mkQ (R₀ x) = 0
    rw [qzero, qzero]
    change (∃ a, (rel E F).mkQ (U x) = (baer E F).α a ∧ x.val.2.2 = -G.α a) ↔
      ∃ a, x.val.1 = E.α a ∧ (rel F G).mkQ (V x) = -(baer F G).α a
    simp only [← map_neg, qalpha]
    simp only [map_neg]
    change (∃ a, (∃ b, x.val.1 = E.α (a+b) ∧ x.val.2.1 = -F.α b) ∧ x.val.2.2 = -G.α a) ↔
      ∃ a, x.val.1 = E.α a ∧ ∃ b, x.val.2.1 = F.α (-a+b) ∧ x.val.2.2 = -G.α b
    constructor
    · rintro ⟨a, ⟨b, h1, h2⟩, h3⟩
      refine ⟨a+b, h1, a, ?_, h3⟩
      rw [show -(a+b)+a = -b by abel, map_neg]
      exact h2
    · rintro ⟨a, h1, b, h2, h3⟩
      refine ⟨b, ⟨a-b, ?_, ?_⟩, h3⟩
      · rw [show b+(a-b) = a by abel]
        exact h1
      · rw [← map_neg, show -(a-b) = -a+b by abel]
        exact h2
  let e := L.quotKerEquivOfSurjective lsur
  let f := H.quotKerEquivOfSurjective hsur
  let χ := e.symm.trans ((Submodule.quotEquivOfEq _ _ hk).trans f)
  have hc (x : T) : χ (L x) = H x := by
    change f (Submodule.quotEquivOfEq _ _ hk (e.symm (L x))) = H x
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
    rfl
  refine ⟨χ, ?_, ?_⟩
  · intro a
    let x : T := ⟨(E.α a, 0, 0), (tmem _).2 (by simp [comp_zero])⟩
    exact hc x
  · intro z
    obtain ⟨x, rfl⟩ := lsur z
    rw [hc]
    rfl
