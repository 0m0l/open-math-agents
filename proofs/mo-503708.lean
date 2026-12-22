import OMAStatements.S_mo_503708

namespace OMA.P_mo_503708

open OMA.S_mo_503708

private theorem cast_eq_iff {α β : Type} (h : α = β) (x : α) (y : β) :
    (h ▸ x = y) ↔ (x = h.symm ▸ y) := by
  cases h; rfl

/-! ### Part 1: Free Conservativity Implies Conservativity -/

private theorem free_conservativity_implies_surj (S K : AlgCat) (U : ReductFunctor S K)
    (hfc : ∀ (X : Type), ∃ (F : K.Obj) (η : X → K.Carrier F),
      IsFreeIn K X F η ∧ ∃ s : S.Obj, U.obj s = F)
    (A : K.Obj) : ∃ (s : S.Obj) (h : K.Hom (U.obj s) A), Function.Surjective (K.toFun h) := by
  obtain ⟨F, η, hF, s, hs⟩ := hfc (K.Carrier A)
  subst hs
  obtain ⟨h, hh, _⟩ := hF.univ A id
  exact ⟨s, h, fun a => ⟨η a, hh a⟩⟩

/-! ### Part 2: Free-in-`K` vs. Free-in-`S` Criterion -/

private theorem free_in_S_iff_full (S K : AlgCat) (U : ReductFunctor S K) (X : Type)
    (s : S.Obj) (η : X → S.Carrier s)
    (hFK : IsFreeIn K X (U.obj s) (fun x => (U.carrierEq s).symm ▸ η x)) :
    IsFreeIn S X s η ↔
      ∀ (t : S.Obj) (h : K.Hom (U.obj s) (U.obj t)), ∃ h' : S.Hom s t, U.map h' = h := by
  constructor
  · intro hFS t h
    let f : X → S.Carrier t := fun x => U.carrierEq t ▸ K.toFun h ((U.carrierEq s).symm ▸ η x)
    obtain ⟨h', hh', _⟩ := hFS.univ t f
    refine ⟨h', ?_⟩
    obtain ⟨u, _, hu_uniq⟩ := hFK.univ (U.obj t) (fun x => K.toFun h ((U.carrierEq s).symm ▸ η x))
    have h1 : U.map h' = u := hu_uniq (U.map h') fun x => by
      have hm := (U.map_toFun h' (η x)).trans (hh' x)
      exact (cast_eq_iff (U.carrierEq t) _ _).1 hm |>.trans
        ((cast_eq_iff (U.carrierEq t) _ _).1 rfl).symm
    have h2 : h = u := hu_uniq h (fun _ => rfl)
    exact h1.trans h2.symm
  · intro hfull
    refine ⟨fun t f => ?_⟩
    obtain ⟨h, hh, hh_uniq⟩ := hFK.univ (U.obj t) (fun x => (U.carrierEq t).symm ▸ f x)
    obtain ⟨h', hh'⟩ := hfull t h
    refine ⟨h', fun x => ?_, fun h'' hh'' => ?_⟩
    · have hm := U.map_toFun h' (η x)
      rw [hh', hh x] at hm
      exact hm.symm.trans ((cast_eq_iff (U.carrierEq t) ((U.carrierEq t).symm ▸ f x) (f x)).2 rfl)
    · apply U.map_inj
      rw [hh']
      apply hh_uniq
      intro x
      exact (cast_eq_iff (U.carrierEq t) _ _).1 ((U.map_toFun h'' (η x)).trans (hh'' x))

/-! ### Part 3: Bi-Heyting `D1` (Free BDL on 1 Generator) and `L5` (`KC` Counterexample) -/

private def d1Le : D1Elem → D1Elem → Prop
  | .bot, _ => True
  | .gen, .gen => True
  | .gen, .top => True
  | .top, .top => True
  | _, _ => False

private def d1Inf : D1Elem → D1Elem → D1Elem
  | .bot, _ => .bot
  | _, .bot => .bot
  | .gen, _ => .gen
  | .top, y => y

private def d1Sup : D1Elem → D1Elem → D1Elem
  | .top, _ => .top
  | _, .top => .top
  | .gen, _ => .gen
  | .bot, y => y

private def d1Himp : D1Elem → D1Elem → D1Elem
  | .bot, _ => .top
  | .gen, .bot => .bot
  | .gen, _ => .top
  | .top, y => y

private def d1Cohimp : D1Elem → D1Elem → D1Elem
  | .bot, _ => .bot
  | .gen, .bot => .gen
  | .gen, _ => .bot
  | .top, .top => .bot
  | .top, _ => .top

private def d1BiHeyting : BiHeyting where
  Carrier := D1Elem
  le := d1Le
  le_refl x := by cases x <;> trivial
  le_trans {x y z} h1 h2 := by cases x <;> cases y <;> cases z <;> simp_all [d1Le]
  le_antisymm {x y} h1 h2 := by cases x <;> cases y <;> simp_all [d1Le]
  top := .top
  le_top x := by cases x <;> trivial
  bot := .bot
  bot_le x := by cases x <;> trivial
  inf := d1Inf
  inf_le_left x y := by cases x <;> cases y <;> trivial
  inf_le_right x y := by cases x <;> cases y <;> trivial
  le_inf {x y z} h1 h2 := by cases x <;> cases y <;> cases z <;> simp_all [d1Le, d1Inf]
  sup := d1Sup
  le_sup_left x y := by cases x <;> cases y <;> trivial
  le_sup_right x y := by cases x <;> cases y <;> trivial
  sup_le {x y z} h1 h2 := by cases x <;> cases y <;> cases z <;> simp_all [d1Le, d1Sup]
  inf_sup u v w := by cases u <;> cases v <;> cases w <;> rfl
  himp := d1Himp
  le_himp_iff {u v w} := by cases u <;> cases v <;> cases w <;> simp [d1Le, d1Inf, d1Himp]
  cohimp := d1Cohimp
  cohimp_le_iff {u v w} := by cases u <;> cases v <;> cases w <;> simp [d1Le, d1Sup, d1Cohimp]

private def l5Le : L5Elem → L5Elem → Prop
  | .bot, _ => True
  | _, .top => True
  | .a, .a => True
  | .a, .c => True
  | .b, .b => True
  | .b, .c => True
  | .c, .c => True
  | _, _ => False

private def l5Inf : L5Elem → L5Elem → L5Elem
  | .bot, _ => .bot
  | _, .bot => .bot
  | .top, y => y
  | x, .top => x
  | .c, y => y
  | x, .c => x
  | .a, .a => .a
  | .b, .b => .b
  | .a, .b => .bot
  | .b, .a => .bot

private def l5Sup : L5Elem → L5Elem → L5Elem
  | .top, _ => .top
  | _, .top => .top
  | .bot, y => y
  | x, .bot => x
  | .c, _ => .c
  | _, .c => .c
  | .a, .a => .a
  | .b, .b => .b
  | .a, .b => .c
  | .b, .a => .c

private def l5Himp : L5Elem → L5Elem → L5Elem
  | .bot, _ => .top
  | .top, y => y
  | .c, .top => .top
  | .c, .c => .top
  | .c, y => y
  | .a, .top => .top
  | .a, .c => .top
  | .a, .a => .top
  | .a, _ => .b
  | .b, .top => .top
  | .b, .c => .top
  | .b, .b => .top
  | .b, _ => .a

private def l5Cohimp : L5Elem → L5Elem → L5Elem
  | .bot, _ => .bot
  | _, .top => .bot
  | .top, _ => .top
  | .c, .c => .bot
  | .c, .a => .b
  | .c, .b => .a
  | .c, .bot => .c
  | .a, .c => .bot
  | .a, .a => .bot
  | .a, _ => .a
  | .b, .c => .bot
  | .b, .b => .bot
  | .b, _ => .b

private def l5BiHeyting : BiHeyting where
  Carrier := L5Elem
  le := l5Le
  le_refl x := by cases x <;> trivial
  le_trans {x y z} h1 h2 := by cases x <;> cases y <;> cases z <;> simp_all [l5Le]
  le_antisymm {x y} h1 h2 := by cases x <;> cases y <;> simp_all [l5Le]
  top := .top
  le_top x := by cases x <;> trivial
  bot := .bot
  bot_le x := by cases x <;> trivial
  inf := l5Inf
  inf_le_left x y := by cases x <;> cases y <;> trivial
  inf_le_right x y := by cases x <;> cases y <;> trivial
  le_inf {x y z} h1 h2 := by cases x <;> cases y <;> cases z <;> simp_all [l5Le, l5Inf]
  sup := l5Sup
  le_sup_left x y := by cases x <;> cases y <;> trivial
  le_sup_right x y := by cases x <;> cases y <;> trivial
  sup_le {x y z} h1 h2 := by cases x <;> cases y <;> cases z <;> simp_all [l5Le, l5Sup]
  inf_sup u v w := by cases u <;> cases v <;> cases w <;> rfl
  himp := l5Himp
  le_himp_iff {u v w} := by cases u <;> cases v <;> cases w <;> simp [l5Le, l5Inf, l5Himp]
  cohimp := l5Cohimp
  cohimp_le_iff {u v w} := by cases u <;> cases v <;> cases w <;> simp [l5Le, l5Sup, l5Cohimp]

private theorem part3_biHeyting_witness :
    ∃ (H1 H5 : BiHeyting) (_ : H1.Carrier = D1Elem) (_ : H5.Carrier = L5Elem)
      (g : H1.Carrier) (a5 : H5.Carrier),
      (∀ (L : BDL) (x : L.Carrier), ∃! h : BDLHom H1.toBDL L, h.toFun g = x) ∧
      (∀ z : H1.Carrier, H1.sup (H1.neg z) (H1.neg (H1.neg z)) = H1.top) ∧
      (H5.sup (H5.neg a5) (H5.neg (H5.neg a5)) ≠ H5.top) ∧
      (¬ ∃ h : BiHeytingHom H1 H5, h.toFun g = a5) := by
  refine ⟨d1BiHeyting, l5BiHeyting, rfl, rfl, D1Elem.gen, L5Elem.a, ?_, ?_, ?_, ?_⟩
  · intro L x
    have hinf_top : ∀ y : L.Carrier, L.inf y L.top = y := fun y =>
      L.le_antisymm (L.inf_le_left _ _) (L.le_inf (L.le_refl _) (L.le_top _))
    have htop_inf : ∀ y : L.Carrier, L.inf L.top y = y := fun y =>
      L.le_antisymm (L.inf_le_right _ _) (L.le_inf (L.le_top _) (L.le_refl _))
    have hinf_bot : ∀ y : L.Carrier, L.inf y L.bot = L.bot := fun y =>
      L.le_antisymm (L.inf_le_right _ _) (L.bot_le _)
    have hbot_inf : ∀ y : L.Carrier, L.inf L.bot y = L.bot := fun y =>
      L.le_antisymm (L.inf_le_left _ _) (L.bot_le _)
    have hsup_top : ∀ y : L.Carrier, L.sup y L.top = L.top := fun y =>
      L.le_antisymm (L.le_top _) (L.le_sup_right _ _)
    have htop_sup : ∀ y : L.Carrier, L.sup L.top y = L.top := fun y =>
      L.le_antisymm (L.le_top _) (L.le_sup_left _ _)
    have hsup_bot : ∀ y : L.Carrier, L.sup y L.bot = y := fun y =>
      L.le_antisymm (L.sup_le (L.le_refl _) (L.bot_le _)) (L.le_sup_left _ _)
    have hbot_sup : ∀ y : L.Carrier, L.sup L.bot y = y := fun y =>
      L.le_antisymm (L.sup_le (L.bot_le _) (L.le_refl _)) (L.le_sup_right _ _)
    have hinf_self : L.inf x x = x := L.le_antisymm (L.inf_le_left _ _) (L.le_inf (L.le_refl _) (L.le_refl _))
    have hsup_self : L.sup x x = x := L.le_antisymm (L.sup_le (L.le_refl _) (L.le_refl _)) (L.le_sup_left _ _)
    refine ⟨{
      toFun := fun d => match d with | .bot => L.bot | .gen => x | .top => L.top
      map_top := rfl
      map_bot := rfl
      map_inf := fun u v => by
        cases u <;> cases v <;>
          first | exact (hbot_inf _).symm | exact (hinf_bot _).symm
                | exact (htop_inf _).symm | exact (hinf_top _).symm | exact hinf_self.symm
      map_sup := fun u v => by
        cases u <;> cases v <;>
          first | exact (htop_sup _).symm | exact (hsup_top _).symm
                | exact (hbot_sup _).symm | exact (hsup_bot _).symm | exact hsup_self.symm },
      rfl, fun h' hh' => ?_⟩
    cases h' with | mk f ht hb hi hs =>
    congr; funext d
    cases d with
    | bot => exact hb
    | gen => exact hh'
    | top => exact ht
  · intro z; cases z <;> rfl
  · intro h; cases h
  · rintro ⟨h, hg⟩
    have hneg : ∀ z : d1BiHeyting.Carrier, h.toFun (d1BiHeyting.neg z) = l5BiHeyting.neg (h.toFun z) :=
      fun z => by dsimp [BiHeyting.neg]; rw [h.map_himp, h.map_bot]
    have h1 : l5BiHeyting.sup (l5BiHeyting.neg (h.toFun D1Elem.gen))
        (l5BiHeyting.neg (l5BiHeyting.neg (h.toFun D1Elem.gen))) = l5BiHeyting.top := by
      have hkc : d1BiHeyting.sup (d1BiHeyting.neg D1Elem.gen)
          (d1BiHeyting.neg (d1BiHeyting.neg D1Elem.gen)) = d1BiHeyting.top := rfl
      have hstep1 : l5BiHeyting.sup (l5BiHeyting.neg (h.toFun D1Elem.gen))
          (l5BiHeyting.neg (l5BiHeyting.neg (h.toFun D1Elem.gen))) =
          l5BiHeyting.sup (h.toFun (d1BiHeyting.neg D1Elem.gen))
          (h.toFun (d1BiHeyting.neg (d1BiHeyting.neg D1Elem.gen))) := by
        congr 1
        · exact (hneg D1Elem.gen).symm
        · exact (congrArg l5BiHeyting.neg (hneg D1Elem.gen).symm).trans
            (hneg (d1BiHeyting.neg D1Elem.gen)).symm
      exact hstep1.trans ((h.map_sup _ _).symm.trans ((congrArg h.toFun hkc).trans h.map_top))
    rw [hg] at h1
    cases h1

/-! ### Part 4: Complete Join-Semilattices Automatically Have Arbitrary Infima -/

private theorem completeSupPoset_has_sInf (P : CompleteSupPoset) :
    ∃ (sInf : (P.Carrier → Prop) → P.Carrier),
      (∀ S x, S x → P.le (sInf S) x) ∧
      (∀ S z, (∀ x, S x → P.le z x) → P.le z (sInf S)) :=
  ⟨fun S => P.sSup (fun z => ∀ x, S x → P.le z x),
   fun _ x hx => P.sSup_le fun _ hz => hz x hx,
   fun _ _ hz => P.le_sSup hz⟩

end OMA.P_mo_503708

open OMA.S_mo_503708 OMA.P_mo_503708 in
theorem OMA.solution : type_of% @OMA.S_mo_503708.main :=
  ⟨free_conservativity_implies_surj,
   free_in_S_iff_full,
   part3_biHeyting_witness,
   completeSupPoset_has_sInf⟩
