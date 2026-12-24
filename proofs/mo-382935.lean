import OMAStatements.S_mo_382935
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_382935

namespace OMA.S382935

theorem pair_comp (C : CCC) {W Z X Y : C.Obj} (f : C.Hom Z X) (g : C.Hom Z Y) (h : C.Hom W Z) :
    C.comp (C.pair f g) h = C.pair (C.comp f h) (C.comp g h) := by
  rw [← C.pair_eta (C.comp (C.pair f g) h), ← C.comp_assoc, ← C.comp_assoc, C.fst_pair, C.snd_pair]

theorem eval_pair (C : CCC) {W Z X Y : C.Obj} (g : C.Hom (C.prod Z X) Y) (a : C.Hom W Z)
    (b : C.Hom W X) :
    C.comp (C.eval X Y) (C.pair (C.comp (C.curry g) a) b) = C.comp g (C.pair a b) := by
  have h1 : C.pair (C.comp (C.curry g) a) b =
      C.comp (C.pair (C.comp (C.curry g) C.fst) C.snd) (C.pair a b) := by
    rw [pair_comp, C.comp_assoc, C.fst_pair, C.snd_pair]
  rw [h1, ← C.comp_assoc, C.eval_curry]

theorem term_comp (C : CCC) (x : C.Pt C.term) : x = C.id C.term := by
  rw [C.toTerm_uniq x, C.toTerm_uniq (C.id C.term)]

/-- application morphism U × U → U -/
def appM (C : CCC) {U : C.Obj} (φ : C.Hom U (C.exp U U)) : C.Hom (C.prod U U) U :=
  C.comp (C.eval U U) (C.pair (C.comp φ C.fst) C.snd)

theorem app_eq (C : CCC) {U : C.Obj} (φ : C.Hom U (C.exp U U)) (u v : C.Pt U) :
    app C φ u v = C.comp (appM C φ) (C.pair u v) := by
  unfold app appM
  rw [C.comp_assoc, pair_comp, C.comp_assoc, C.fst_pair, C.snd_pair]

theorem repr (C : CCC) {U : C.Obj} (φ : C.Hom U (C.exp U U)) (hφ : PointSurjective C φ)
    (f : C.Hom U U) : ∃ c : C.Pt U, Represents C φ c f := by
  obtain ⟨c, hc⟩ := hφ (C.curry (C.comp f C.snd))
  refine ⟨c, fun x => ?_⟩
  unfold app
  rw [hc, show C.curry (C.comp f C.snd) = C.comp (C.curry (C.comp f C.snd)) (C.id C.term) from
    (C.comp_id _).symm, eval_pair, C.comp_assoc, C.snd_pair]

theorem const_comp (C : CCC) {U : C.Obj} (a : C.Pt U) (x : C.Pt U) :
    C.comp (C.comp a (C.toTerm U)) x = a := by
  rw [C.comp_assoc, term_comp C (C.comp (C.toTerm U) x), C.comp_id]

theorem toTerm_pt (C : CCC) {U : C.Obj} (x : C.Pt U) :
    C.comp (C.toTerm U) x = C.id C.term := term_comp C _

end OMA.S382935

namespace OMA.S382935

theorem part1b (C : CCC) (U : C.Obj) (φ : C.Hom U (C.exp U U)) (hφ : PointSurjective C φ) :
      (∃ I : C.Pt U, ∀ x : C.Pt U, app C φ I x = x) ∧
      (∃ M : C.Pt U, ∀ x : C.Pt U, app C φ M x = app C φ x x) ∧
      (∃ F : C.Pt U, ∀ x y : C.Pt U, app C φ (app C φ F x) y = y) ∧
      (∀ a : C.Pt U, ∃ c : C.Pt U, ∀ x : C.Pt U, app C φ c x = a) ∧
      (∀ a b : C.Pt U, ∃ c : C.Pt U, ∀ x : C.Pt U,
        app C φ c x = app C φ a (app C φ b x)) := by
  obtain ⟨I, hI⟩ := repr C φ hφ (C.id U)
  have hI' : ∀ x, app C φ I x = x := fun x => by rw [hI x, C.id_comp]
  refine ⟨⟨I, hI'⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨M, hM⟩ := repr C φ hφ (C.comp (appM C φ) (C.pair (C.id U) (C.id U)))
    refine ⟨M, fun x => ?_⟩
    rw [hM x, C.comp_assoc, pair_comp, C.id_comp, app_eq]
  · obtain ⟨F, hF⟩ := repr C φ hφ (C.comp I (C.toTerm U))
    refine ⟨F, fun x y => ?_⟩
    rw [hF x, const_comp, hI']
  · intro a
    obtain ⟨c, hc⟩ := repr C φ hφ (C.comp a (C.toTerm U))
    exact ⟨c, fun x => by rw [hc x, const_comp]⟩
  · intro a b
    obtain ⟨c, hc⟩ := repr C φ hφ (C.comp (appM C φ) (C.pair (C.comp a (C.toTerm U))
      (C.comp (appM C φ) (C.pair (C.comp b (C.toTerm U)) (C.id U)))))
    refine ⟨c, fun x => ?_⟩
    rw [hc x]
    simp only [C.comp_assoc, pair_comp, toTerm_pt, C.comp_id, C.id_comp, ← app_eq]

theorem part1c (C : CCC) (U : C.Obj) (φ : C.Hom U (C.exp U U)) (hφ : PointSurjective C φ) :
      (∀ g : C.Hom U U, ∃ x : C.Pt U, C.comp g x = x) ∧
      (∀ a : C.Pt U, ∃ x : C.Pt U, app C φ a x = x) := by
  have fix : ∀ g : C.Hom U U, ∃ x : C.Pt U, C.comp g x = x := by
    intro g
    obtain ⟨c, hc⟩ := repr C φ hφ (C.comp g (C.comp (appM C φ) (C.pair (C.id U) (C.id U))))
    refine ⟨app C φ c c, ?_⟩
    have e : app C φ c c = C.comp g (app C φ c c) := by
      conv_lhs => rw [hc c]
      rw [C.comp_assoc, C.comp_assoc, pair_comp, C.id_comp, ← app_eq]
    exact e.symm
  refine ⟨fix, fun a => ?_⟩
  obtain ⟨x, hx⟩ := fix (C.comp (appM C φ) (C.pair (C.comp a (C.toTerm U)) (C.id U)))
  refine ⟨x, ?_⟩
  rw [C.comp_assoc, pair_comp, const_comp, C.id_comp, ← app_eq] at hx
  exact hx

theorem part1d (C : CCC) (U : C.Obj) (φ : C.Hom U (C.exp U U)) (hs : HasSection C φ) :
      PointSurjective C φ ∧ IsCombinatoryAlgebra C φ := by
  obtain ⟨r, hr⟩ := hs
  have hps : PointSurjective C φ := fun p =>
    ⟨C.comp r p, by rw [← C.comp_assoc, hr, C.id_comp]⟩
  -- key: app (r ∘ curry g ∘ a) b = g ∘ ⟨a, b⟩
  have key : ∀ {Z : C.Obj} (g : C.Hom (C.prod Z U) U) (a : C.Pt Z) (b : C.Pt U),
      app C φ (C.comp (C.comp r (C.curry g)) a) b = C.comp g (C.pair a b) := by
    intro Z g a b
    unfold app
    rw [← C.comp_assoc, ← C.comp_assoc, hr, C.id_comp, eval_pair]
  refine ⟨hps, ?_, ?_⟩
  · obtain ⟨K, hK⟩ := repr C φ hps (C.comp r (C.curry (C.fst (X := U) (Y := U))))
    refine ⟨K, fun x y => ?_⟩
    rw [hK x, key, C.fst_pair]
  · let A := appM C φ
    let body : C.Hom (C.prod (C.prod U U) U) U :=
      C.comp A (C.pair (C.comp A (C.pair (C.comp C.fst C.fst) C.snd))
        (C.comp A (C.pair (C.comp C.snd C.fst) C.snd)))
    let s2 : C.Hom (C.prod U U) U := C.comp r (C.curry body)
    obtain ⟨S, hS⟩ := repr C φ hps (C.comp r (C.curry s2))
    refine ⟨S, fun x y z => ?_⟩
    rw [hS x, key]
    have : app C φ (C.comp s2 (C.pair x y)) z = C.comp body (C.pair (C.pair x y) z) := by
      rw [show C.comp s2 (C.pair x y) = C.comp (C.comp r (C.curry body)) (C.pair x y) from rfl, key]
    rw [this]
    simp only [body, A, C.comp_assoc, pair_comp, C.fst_pair, C.snd_pair, ← app_eq]

theorem part2c : ∀ φ : SetCCC.Hom Bool (SetCCC.exp Bool Bool), ¬ PointSurjective SetCCC φ := by
  intro φ h
  obtain ⟨u, hu⟩ := h (fun _ b => !(φ b b))
  have := congrFun (congrFun hu PUnit.unit) (u PUnit.unit)
  change φ (u PUnit.unit) (u PUnit.unit) = !(φ (u PUnit.unit) (u PUnit.unit)) at this
  cases φ (u PUnit.unit) (u PUnit.unit) <;> simp at this

end OMA.S382935

namespace OMA.S382935

theorem upExt {X : EquivPreord} {U V : UpSet X} (h : ∀ x, U.mem x ↔ V.mem x) : U = V := by
  cases U; cases V; congr; exact funext fun x => propext (h x)

theorem homExt {X Y : EquivPreord} {u v : EquivScottHom X Y}
    (h : ∀ S y, (u.fn S).mem y ↔ (v.fn S).mem y) : u = v := by
  cases u with
  | mk f1 _ _ =>
    cases v with
    | mk f2 _ _ =>
      have : f1 = f2 := funext fun S => upExt (h S)
      subst this; rfl

theorem termUp (S T : UpSet eqTerm) : S = T := upExt fun e => e.elim

def upT0 : UpSet eqTerm := ⟨fun e => e.elim, fun e _ _ _ => e.elim⟩

def ptOf (X : EquivPreord) (T : UpSet X) (hT : ∀ y, T.mem (X.act y) ↔ T.mem y) :
    EquivScottHom eqTerm X where
  fn _ := T
  scott _ _ := ⟨fun h => ⟨[], fun _ hx => absurd hx (List.not_mem_nil), h⟩, fun ⟨_, _, h⟩ => h⟩
  equiv _ y := (hT y).symm

def upBot (X : EquivPreord) : UpSet X := ⟨fun _ => False, fun _ _ _ h => h⟩
def upTop (X : EquivPreord) : UpSet X := ⟨fun _ => True, fun _ _ _ h => h⟩

theorem two_points (X : EquivPreord) (x : X.Carrier) :
    ∃ u₀ u₁ : EquivScottHom eqTerm X, u₀ ≠ u₁ := by
  refine ⟨ptOf X (upBot X) (fun _ => Iff.rfl), ptOf X (upTop X) (fun _ => Iff.rfl), fun h => ?_⟩
  have := congrArg (fun u : EquivScottHom eqTerm X => (u.fn upT0).mem x) h
  simp only [ptOf, upBot, upTop] at this
  exact this ▸ trivial

/-! (2a) -/

abbrev EA := eqExp uReflObj uReflObj

def enA (q : EA.Carrier) : ℕ := Encodable.encode (α := List ℕ × ℕ) q

theorem enA_inj {p q : EA.Carrier} (h : enA p = enA q) : p = q :=
  Encodable.encode_injective (α := List ℕ × ℕ) h

theorem actA (q : EA.Carrier) : EA.act q = q := by
  obtain ⟨l, n⟩ := q
  show (l.map (fun n => n), n) = (l, n)
  rw [List.map_id']

def phiA : EquivScottHom uReflObj EA where
  fn S :=
    { mem := fun p => ∃ q, EA.le q p ∧ S.mem (enA q)
      up := fun p p' hp ⟨q, hq, hS⟩ => ⟨q, EA.le_trans q p p' hq hp, hS⟩ }
  scott S p := by
    constructor
    · rintro ⟨q, hq, hS⟩
      exact ⟨[enA q], fun x hx => by rw [List.mem_singleton.mp hx]; exact hS,
        q, hq, enA q, List.mem_singleton_self _, rfl⟩
    · rintro ⟨l, hl, q, hq, a, ha, hle⟩
      refine ⟨q, hq, ?_⟩
      have : a = enA q := hle
      rw [← this]; exact hl a ha
  equiv S p := by
    show (∃ q, EA.le q p ∧ S.mem (enA q)) ↔ (∃ q, EA.le q (EA.act p) ∧ S.mem (enA q))
    rw [actA]

def rA : EquivScottHom EA uReflObj where
  fn T :=
    { mem := fun n => ∃ q, T.mem q ∧ enA q = n
      up := fun n n' hn h => by
        have : n = n' := hn
        subst this; exact h }
  scott T n := by
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨[q], fun x hx => by rw [List.mem_singleton.mp hx]; exact hq,
        q, ⟨q, List.mem_singleton_self _, EA.le_refl q⟩, rfl⟩
    · rintro ⟨l, hl, q, ⟨a, ha, hle⟩, rfl⟩
      exact ⟨q, T.up a q hle (hl a ha), rfl⟩
  equiv T n := by
    show (∃ q, T.mem (EA.act q) ∧ enA q = n) ↔ (∃ q, T.mem q ∧ enA q = n)
    simp only [actA]

theorem part2a : ((∃ u₀ u₁ : EquivScottCCC.Pt uReflObj, u₀ ≠ u₁) ∧
     (∃ φ : EquivScottCCC.Hom uReflObj (EquivScottCCC.exp uReflObj uReflObj),
        HasSection EquivScottCCC φ)) := by
  refine ⟨two_points uReflObj (0 : ℕ), phiA, rA, ?_⟩
  apply homExt
  intro T p
  show (∃ q, EA.le q p ∧ ∃ q', T.mem q' ∧ enA q' = enA q) ↔ T.mem p
  constructor
  · rintro ⟨q, hq, q', hq', he⟩
    rw [enA_inj he] at hq'
    exact T.up q p hq hq'
  · intro h
    exact ⟨p, EA.le_refl p, p, h, rfl⟩

end OMA.S382935

namespace OMA.S382935

abbrev EB := eqExp uSepObj uSepObj

def enB (q : EB.Carrier) : ℕ := Encodable.encode (α := List ℕ × ℕ) q

theorem enB_inj {p q : EB.Carrier} (h : enB p = enB q) : p = q :=
  Encodable.encode_injective (α := List ℕ × ℕ) h

theorem flip_even (k : ℕ) : flip01 (2 * k) = 2 * k + 1 := by unfold flip01; split <;> omega
theorem flip_odd (k : ℕ) : flip01 (2 * k + 1) = 2 * k := by unfold flip01; split <;> omega
theorem flip_div (n : ℕ) : flip01 n / 2 = n / 2 := by unfold flip01; split <;> omega

def pIn (S : UpSet uSepObj) (k : ℕ) : Prop := S.mem (2 * k) ∧ S.mem (2 * k + 1)

theorem pIn_act (S : UpSet uSepObj) (k : ℕ) : pIn (actUp uSepObj S) k ↔ pIn S k := by
  show S.mem (flip01 (2 * k)) ∧ S.mem (flip01 (2 * k + 1)) ↔ _
  rw [flip_even, flip_odd]; exact And.comm

theorem pIn_mono {S T : UpSet uSepObj} (h : ∀ x, S.mem x → T.mem x) {k : ℕ} (hk : pIn S k) :
    pIn T k := ⟨h _ hk.1, h _ hk.2⟩

theorem actB_le {q p : EB.Carrier} (h : EB.le q p) : EB.le (EB.act q) (EB.act p) :=
  EB.act_mono q p h

def phiFnB (S : UpSet uSepObj) : UpSet EB where
  mem p := ∃ q, EB.le q p ∧ (pIn S (enB q) ∨ pIn S (enB (EB.act q)))
  up p p' hp := fun ⟨q, hq, hS⟩ => ⟨q, EB.le_trans q p p' hq hp, hS⟩

theorem phiFnB_mono {S T : UpSet uSepObj} (h : ∀ x, S.mem x → T.mem x) (p : EB.Carrier)
    (hp : (phiFnB S).mem p) : (phiFnB T).mem p := by
  obtain ⟨q, hq, hS | hS⟩ := hp
  · exact ⟨q, hq, Or.inl (pIn_mono h hS)⟩
  · exact ⟨q, hq, Or.inr (pIn_mono h hS)⟩

theorem phiFnB_act (S : UpSet uSepObj) (p : EB.Carrier) (hp : (phiFnB S).mem p) :
    (phiFnB S).mem (EB.act p) := by
  obtain ⟨q, hq, hS⟩ := hp
  refine ⟨EB.act q, actB_le hq, ?_⟩
  rw [EB.act_inv]; exact hS.symm

theorem pIn_list (S : UpSet uSepObj) (k : ℕ) (h : pIn S k) :
    ∃ l : List ℕ, (∀ x ∈ l, S.mem x) ∧ pIn (upClose uSepObj l) k :=
  ⟨[2 * k, 2 * k + 1], fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.2
    exact absurd hx List.not_mem_nil,
   ⟨2 * k, List.mem_cons_self .., rfl⟩,
   ⟨2 * k + 1, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩⟩

def phiB : EquivScottHom uSepObj EB where
  fn S := phiFnB S
  scott S p := by
    constructor
    · rintro ⟨q, hq, hS | hS⟩
      · obtain ⟨l, hl, hk⟩ := pIn_list S _ hS
        exact ⟨l, hl, q, hq, Or.inl hk⟩
      · obtain ⟨l, hl, hk⟩ := pIn_list S _ hS
        exact ⟨l, hl, q, hq, Or.inr hk⟩
    · rintro ⟨l, hl, hp⟩
      exact phiFnB_mono (fun x (hx : (upClose uSepObj l).mem x) => by
        obtain ⟨a, ha, hax⟩ := hx
        have : a = x := hax
        subst this; exact hl a ha) p hp
  equiv S p := by
    show (phiFnB (actUp uSepObj S)).mem p ↔ (phiFnB S).mem (EB.act p)
    have e : ∀ p, (phiFnB (actUp uSepObj S)).mem p ↔ (phiFnB S).mem p := by
      intro p
      simp only [phiFnB, pIn_act]
    rw [e]
    constructor
    · exact phiFnB_act S p
    · intro h
      have := phiFnB_act S _ h
      rwa [EB.act_inv] at this

theorem part2b : ((∃ u₀ u₁ : EquivScottCCC.Pt uSepObj, u₀ ≠ u₁) ∧
     (∃ φ : EquivScottCCC.Hom uSepObj (EquivScottCCC.exp uSepObj uSepObj),
        PointSurjective EquivScottCCC φ ∧ ¬ HasSection EquivScottCCC φ)) := by
  refine ⟨two_points uSepObj (0 : ℕ), phiB, ?_, ?_⟩
  · intro p
    let T : UpSet EB := p.fn upT0
    have hT : ∀ y, T.mem (EB.act y) ↔ T.mem y := by
      intro y
      have h := p.equiv upT0 y
      rw [show actUp EquivScottCCC.term upT0 = upT0 from termUp _ _] at h
      exact h.symm
    let Sset : UpSet uSepObj :=
      ⟨fun (n : ℕ) => ∃ q, T.mem q ∧ enB q = n / 2, fun (n n' : ℕ) hn h => by
        have : n = n' := hn
        subst this; exact h⟩
    refine ⟨ptOf uSepObj Sset (fun (y : ℕ) => by
      show (∃ q, T.mem q ∧ enB q = flip01 y / 2) ↔ (∃ q, T.mem q ∧ enB q = y / 2)
      rw [flip_div]), ?_⟩
    apply homExt
    intro S y
    rw [termUp S upT0]
    show (phiFnB Sset).mem y ↔ T.mem y
    have hp : ∀ k, pIn Sset k ↔ ∃ q, T.mem q ∧ enB q = k := by
      intro k
      show ((∃ q, T.mem q ∧ enB q = 2 * k / 2) ∧ (∃ q, T.mem q ∧ enB q = (2 * k + 1) / 2)) ↔ _
      have h1 : 2 * k / 2 = k := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      rw [h1, h2, and_self]
    constructor
    · rintro ⟨q, hq, h | h⟩
      · obtain ⟨q', hq', he⟩ := (hp _).mp h
        rw [enB_inj he] at hq'
        exact T.up q y hq hq'
      · obtain ⟨q', hq', he⟩ := (hp _).mp h
        rw [enB_inj he, hT] at hq'
        exact T.up q y hq hq'
    · intro h
      exact ⟨y, EB.le_refl y, Or.inl ((hp _).mpr ⟨y, h, rfl⟩)⟩
  · rintro ⟨r, hr⟩
    let T0 : UpSet EB := upClose EB [(([] : List ℕ), (0 : ℕ))]
    have h0 : (phiFnB (r.fn T0)).mem (([] : List ℕ), (0 : ℕ)) := by
      have := congrArg (fun h : EquivScottHom EB EB => (h.fn T0).mem (([] : List ℕ), (0 : ℕ))) hr
      change (phiFnB (r.fn T0)).mem _ = T0.mem _ at this
      rw [this]
      exact ⟨_, List.mem_singleton_self _, EB.le_refl _⟩
    have h1 := phiFnB_act _ _ h0
    have := congrArg (fun h : EquivScottHom EB EB => (h.fn T0).mem (EB.act (([] : List ℕ), (0 : ℕ)))) hr
    change (phiFnB (r.fn T0)).mem _ = T0.mem _ at this
    rw [this] at h1
    obtain ⟨a, ha, hle⟩ := h1
    have ha' : a = (([] : List ℕ), (0 : ℕ)) := List.mem_singleton.mp ha
    subst ha'
    have h2 : (0 : ℕ) = flip01 0 := hle.2
    simp [flip01] at h2

end OMA.S382935

theorem OMA.solution : type_of% @OMA.S_mo_382935.main :=
  ⟨fun C _ φ h f => OMA.S382935.repr C φ h f,
   fun C U φ h => OMA.S382935.part1b C U φ h,
   fun C U φ h => OMA.S382935.part1c C U φ h,
   fun C U φ h => OMA.S382935.part1d C U φ h,
   OMA.S382935.part2a, OMA.S382935.part2b, OMA.S382935.part2c⟩
