import OMAStatements.S_mo_320095

open OMA.S_mo_320095

namespace OMA.P_mo_320095

variable {H : Type 1} {A X Y Z : Type}

theorem two_eq (s : Sets H) (a b c d : H) :
    two s a b = two s c d ↔ a = c ∧ b = d ∨ a = d ∧ b = c := by
  have hr (x y : H) : Set.range (fun k : Bool => if k then x else y) = {x, y} := by
    ext z
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, rfl⟩
      cases k <;> simp
    · rintro (rfl | rfl)
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
  rw [two, two, s.ext, hr, hr, Set.pair_eq_pair_iff]

theorem pair_eq (s : Sets H) {a b c d : H} (h : pair s a b = pair s c d) :
    a = c ∧ b = d := by
  simp only [pair, two_eq] at h
  grind

theorem encode_image (s : Sets H) (l : A → H) (f : X → H) (b : Set (A × X)) :
    Set.range (fun i : b => pair s (l i.val.1) (f i.val.2)) =
      (fun i : A × X => pair s (l i.1) (f i.2)) '' b := by
  calc
    _ = _ '' Set.range (Subtype.val : b → A × X) :=
      Set.range_comp (fun i : A × X => pair s (l i.1) (f i.2)) Subtype.val
    _ = _ := by rw [Subtype.range_val]

theorem encode_push (s : Sets H) (l : A → H) (f : Y → H) (k : X → Y)
    (b : Set (A × X)) :
    encode s l f (push k b) = encode s l (f ∘ k) b := by
  rw [encode, encode, s.ext, encode_image, encode_image, push, Set.image_image] <;> rfl

theorem encode_inj (s : Sets H) {l : A → H} {f : X → H}
    (hl : Function.Injective l) (hf : Function.Injective f) :
    Function.Injective (encode s l f) := by
  have hi : Function.Injective (fun i : A × X => pair s (l i.1) (f i.2)) := by
    intro i j h
    obtain ⟨h₁, h₂⟩ := pair_eq s h
    exact Prod.ext (hl h₁) (hf h₂)
  intro b c h
  unfold encode at h
  rw [s.ext, encode_image, encode_image] at h
  exact hi.image_injective h

theorem push_comp (f : X → Y) (g : Y → Z) (b : Set (A × X)) :
    push g (push f b) = push (g ∘ f) b := by
  rw [push, push, push, Set.image_image] <;> rfl

theorem push_id (b : Set (A × X)) : push id b = b := by
  have h : Prod.map (id : A → A) (id : X → X) = id := by
    funext p
    cases p
    rfl
  simp [push, h]

theorem solutions (s : Sets H) (hs : AFA s) (l : A → H) (c : X → Set (A × X)) :
    ∃! f : X → H, ∀ x, f x = encode s l f (c x) := by
  let t₂ (a b : Expr X H) : Expr X H := .node Bool (fun k => if k then a else b)
  have he (f : X → H) (a b : Expr X H) :
      eval s f (t₂ a b) = two s (eval s f a) (eval s f b) := by
    unfold t₂ two
    rw [eval]
    congr 1
    funext k
    cases k <;> rfl
  let t (x : X) : Expr X H := .node (c x) (fun i =>
    t₂ (t₂ (.param (l i.val.1)) (.param (l i.val.1)))
      (t₂ (.param (l i.val.1)) (.var i.val.2)))
  have ht (f : X → H) (x : X) : eval s f (t x) = encode s l f (c x) := by
    simp [t, eval, encode, pair, he]
  simpa only [ht] using hs X t (fun x => ⟨c x, _, rfl⟩)

theorem codes (s : Sets H) (l : A → H) (κ : Cardinal)
    (v : ∀ {T : Type}, (T → Set (A × T)) → T → H)
    (hv : ∀ {T U : Type} {c : T → Set (A × T)} {d : U → Set (A × U)}
      {f : T → U}, Hom c d f → ∀ x, v c x = v d (f x))
    (c : X → Set (A × X)) (hc : Bounded κ c) (x : X) :
    ∃ (b : List κ.out → Set (A × List κ.out)), Bounded κ b ∧ v b [] = v c x := by
  classical
  let j (u : X) : (c u) ↪ κ.out := Classical.choice
    ((Cardinal.le_def _ _).1 (by rw [Cardinal.mk_out]; exact (hc u).le))
  let step (u : X) (k : κ.out) : X :=
    if h : ∃ i, j u i = k then (Classical.choose h).val.2 else u
  have hstep (u : X) (i : c u) : step u (j u i) = i.val.2 := by
    have h : ∃ q, j u q = j u i := ⟨i, rfl⟩
    have he : (Classical.choose h).val.2 = i.val.2 :=
      congrArg (fun q : c u => q.val.2) ((j u).injective (Classical.choose_spec h))
    exact (dif_pos h).trans he
  let p : List κ.out → X := List.rec x (fun k _ u => step u k)
  let liftEdge (u : List κ.out) (i : c (p u)) : A × List κ.out :=
    (i.val.1, j (p u) i :: u)
  let b (u : List κ.out) := Set.range (liftEdge u)
  have hp : Hom b c p := by
    intro u
    change c (p u) = Prod.map id p '' Set.range (liftEdge u)
    rw [← Set.range_comp]
    have he : Prod.map id p ∘ liftEdge u = (Subtype.val : c (p u) → A × X) := by
      funext i
      exact Prod.ext rfl (hstep (p u) i)
    rw [he, Subtype.range_val]
  exact ⟨b, fun u => lt_of_le_of_lt Cardinal.mk_range_le (hc (p u)), hv hp []⟩

theorem match_values (s : Sets H) (l : A → H)
    (v : ∀ {T : Type}, (T → Set (A × T)) → T → H)
    (hv : ∀ {T U : Type} {c : T → Set (A × T)} {d : U → Set (A × U)}
      {f : T → U}, Hom c d f → ∀ x, v c x = v d (f x))
    {c : X → Set (A × X)} {d : Y → Set (A × Y)}
    (R : X → Y → Prop) (hR : Matches c d R) {x y} (hxy : R x y) :
    v c x = v d y := by
  let T := {q : X × Y // R q.1 q.2}
  let b (q : T) : Set (A × T) :=
    {i | (i.1, i.2.val.1) ∈ c q.val.1 ∧ (i.1, i.2.val.2) ∈ d q.val.2}
  let f (q : T) := q.val.1
  let g (q : T) := q.val.2
  have hf : Hom b c f := by
    intro q
    ext ⟨a, u⟩
    constructor
    · intro hu
      obtain ⟨w, hw, hr⟩ := (hR _ _ q.property a).1 u hu
      exact ⟨(a, ⟨(u, w), hr⟩), ⟨hu, hw⟩, rfl⟩
    · rintro ⟨⟨a', i⟩, hi, he⟩
      cases he
      exact hi.1
  have hg : Hom b d g := by
    intro q
    ext ⟨a, w⟩
    constructor
    · intro hw
      obtain ⟨u, hu, hr⟩ := (hR _ _ q.property a).2 w hw
      exact ⟨(a, ⟨(u, w), hr⟩), ⟨hu, hw⟩, rfl⟩
    · rintro ⟨⟨a', i⟩, hi, he⟩
      cases he
      exact hi.2
  exact (hv hf ⟨(x, y), hxy⟩).symm.trans (hv hg ⟨(x, y), hxy⟩)

theorem match_hom {G : Type} {c : X → Set (A × X)} {d : Y → Set (A × Y)}
    {b : G → Set (A × G)} {f : X → G} {g : Y → G} (hf : Hom c b f)
    (hg : Hom d b g) : Matches c d (fun x y => f x = g y) := by
  intro x y h a
  have he := (hf x).symm.trans (congrArg b h |>.trans (hg y))
  constructor
  · intro u hu
    have hm : (a, f u) ∈ push g (d y) := he ▸ ⟨(a, u), hu, rfl⟩
    obtain ⟨⟨a', w⟩, hw, hh⟩ := hm
    have ha : a' = a := congrArg Prod.fst hh
    subst a'
    exact ⟨w, hw, (congrArg Prod.snd hh).symm⟩
  · intro w hw
    have hm : (a, g w) ∈ push f (c x) := he.symm ▸ ⟨(a, w), hw, rfl⟩
    obtain ⟨⟨a', u⟩, hu, hh⟩ := hm
    have ha : a' = a := congrArg Prod.fst hh
    subst a'
    exact ⟨u, hu, congrArg Prod.snd hh⟩

end OMA.P_mo_320095

open OMA.P_mo_320095

theorem OMA.solution : type_of% @OMA.S_mo_320095.main := by
  classical
  intro H s hs A l hl κ
  let v {T : Type} (c : T → Set (A × T)) := (solutions s hs l c).choose
  have ve {T : Type} (c : T → Set (A × T)) (x : T) :
      v c x = encode s l (v c) (c x) := (solutions s hs l c).choose_spec.1 x
  have vu {T : Type} (c : T → Set (A × T)) (f : T → H)
      (hf : ∀ x, f x = encode s l f (c x)) : f = v c :=
    (solutions s hs l c).choose_spec.2 f hf
  have hv {T U : Type} {c : T → Set (A × T)} {d : U → Set (A × U)}
      {f : T → U} (hf : Hom c d f) (x : T) : v c x = v d (f x) := by
    have he := vu c (v d ∘ f) (fun u => by
      change v d (f u) = _
      rw [ve d (f u), hf u, encode_push])
    exact (congrFun he x).symm
  let C := {b : List κ.out → Set (A × List κ.out) // Bounded κ b} × List κ.out
  let cv (q : C) := v q.1.val q.2
  let G : Type := Shrink (Set.range cv)
  let e (g : G) := ((equivShrink (Set.range cv)).symm g).val
  have ei : Function.Injective e := Subtype.val_injective.comp (equivShrink _).symm.injective
  have er (g : G) : ∃ q : C, cv q = e g := ((equivShrink (Set.range cv)).symm g).property
  have cover {T : Type} (c : T → Set (A × T)) (hc : Bounded κ c) (x : T) :
      ∃ g : G, e g = v c x := by
    obtain ⟨b, hb, he⟩ := codes s l κ @v @hv c hc x
    let q : C := (⟨b, hb⟩, [])
    exact ⟨equivShrink _ ⟨cv q, q, rfl⟩, by simpa [e] using he⟩
  let F {T : Type} (c : T → Set (A × T)) (hc : Bounded κ c) (x : T) :=
    (cover c hc x).choose
  have Fe {T : Type} (c : T → Set (A × T)) (hc : Bounded κ c) (x : T) :
      e (F c hc x) = v c x := (cover c hc x).choose_spec
  let d (g : G) : Set (A × G) :=
    let q := (er g).choose
    push (F q.1.val q.1.property) (q.1.val q.2)
  have db : Bounded κ d := fun g => lt_of_le_of_lt Cardinal.mk_image_le
    ((er g).choose.1.property (er g).choose.2)
  have de (g : G) : e g = encode s l e (d g) := by
    let q := (er g).choose
    have hq : e g = v q.1.val q.2 := (er g).choose_spec.symm
    change e g = encode s l e (push (F q.1.val q.1.property) (q.1.val q.2))
    rw [encode_push, show e ∘ F q.1.val q.1.property = v q.1.val from
      funext (Fe q.1.val q.1.property), ← ve]
    exact hq
  have fh {T : Type} (c : T → Set (A × T)) (hc : Bounded κ c) : Hom c d (F c hc) := by
    intro x
    apply encode_inj s hl ei
    rw [← de (F c hc x), encode_push, show e ∘ F c hc = v c from funext (Fe c hc),
      Fe c hc x, ve c x]
  have vh {T : Type} {c : T → Set (A × T)} {f : T → G} (hf : Hom c d f) (x : T) :
      e (f x) = v c x := by
    have he := vu c (e ∘ f) (fun u => by
      change e (f u) = _
      rw [de, hf u, encode_push])
    exact congrFun he x
  have ds (b : Set (A × G)) (hb : Cardinal.mk ↥b < κ) : ∃! g, d g = b := by
    let T := {p : Set (A × G) // Cardinal.mk ↥p < κ}
    let i (g : G) : T := ⟨d g, db g⟩
    let c (p : T) := push i p.val
    have hc : Bounded κ c := fun p => lt_of_le_of_lt Cardinal.mk_image_le p.property
    have hi : Hom d c i := fun _ => rfl
    have hf := fh c hc
    have hid : Hom d d (id : G → G) := fun g => (push_id (d g)).symm
    have hfi (g : G) : F c hc (i g) = g := ei <|
      (Fe c hc (i g)).trans ((hv hi g).symm.trans (vh hid g).symm)
    have he : d (F c hc ⟨b, hb⟩) = b := by
      change _ = _
      rw [hf ⟨b, hb⟩]
      change push (F c hc) (push i b) = b
      rw [push_comp, show F c hc ∘ i = id from funext hfi, push_id]
    exact ⟨_, he, fun g hg => ei ((de g).trans
      ((congrArg (encode s l e) (hg.trans he.symm)).trans (de _).symm))⟩
  refine ⟨G, e, d, ei, db, de, ds, ?_, ?_, ?_, ?_⟩
  · intro T c hc
    exact ⟨F c hc, fh c hc, fun f hf => funext (fun x => ei ((vh hf x).trans (Fe c hc x).symm))⟩
  · ext z
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨d g, db g, (de g).symm⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨g, hg, _⟩ := ds b hb
      exact ⟨g, (de g).trans (congrArg (encode s l e) hg)⟩
  · intro g
    let closed (S : Set G) : Prop := ∀ u ∈ S, ∀ a w, (a,w) ∈ d u → w ∈ S
    let S : Set G := {w | ∀ U : Set G, g ∈ U → closed U → w ∈ U}
    have hg : g ∈ S := fun U h _ => h
    have hS : closed S := fun u hu a w hw U hU hC => hC u (hu U hU hC) a w hw
    let c (u : S) : Set (A × S) := {i | (i.1, i.2.val) ∈ d u.val}
    let f : S → G := Subtype.val
    have hf : Hom c d f := by
      intro u
      ext ⟨a,w⟩
      constructor
      · intro hw
        exact ⟨(a, ⟨w, hS u u.property a w hw⟩), hw, rfl⟩
      · rintro ⟨⟨a', w'⟩, hw, he⟩
        cases he
        exact hw
    have hc : Bounded κ c := fun u => lt_of_le_of_lt
      (Cardinal.mk_le_of_injective (f := fun i : c u =>
        (⟨(i.val.1, i.val.2.val), i.property⟩ : d u.val)) (by
          intro i j h
          exact Subtype.ext (Prod.ext (congrArg (fun p => p.val.1) h)
            (Subtype.ext (congrArg (fun p => p.val.2) h))))) (db u.val)
    refine ⟨S, c, ⟨g,hg⟩, f, hc, hf, rfl, ?_, ?_⟩
    · intro U hU hC w
      let V : Set G := {t | ∃ ht : t ∈ S, (⟨t, ht⟩ : S) ∈ U}
      have hV : closed V := by
        rintro u ⟨hu, hu'⟩ a w hw
        exact ⟨hS u hu a w hw, hC ⟨u,hu⟩ hu' a ⟨w,hS u hu a w hw⟩ hw⟩
      obtain ⟨_, hw⟩ := w.property V ⟨hg,hU⟩ hV
      exact hw
    · intro R hR u w huw
      exact Subtype.ext (ei ((vh hf u).trans
        ((match_values s l @v @hv R hR huw).trans (vh hf w).symm)))
  · intro T U c b f h hf hh x y
    constructor
    · exact fun he => ⟨_, match_hom hf hh, he⟩
    · rintro ⟨R, hR, hxy⟩
      exact ei ((vh hf x).trans ((match_values s l @v @hv R hR hxy).trans (vh hh y).symm))
