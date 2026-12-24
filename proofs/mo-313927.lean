import OMAStatements.S_mo_313927
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Order.Zorn

namespace OMA.S_mo_313927_Proof

open OMA.S_mo_313927

/-! ### Basic `G`-group lemmas -/

private lemma act_one {G : Type} [Group G] (X : GGroup G) (g : G) :
    X.act g (1 : X.carrier) = 1 := by
  have h : X.act g (1 : X.carrier) * X.act g 1 = X.act g 1 * 1 := by
    rw [← X.act_mul, mul_one, mul_one]
  exact mul_left_cancel h

private lemma act_inv {G : Type} [Group G] (X : GGroup G) (g : G) (x : X.carrier) :
    X.act g x⁻¹ = (X.act g x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← X.act_mul, inv_mul_cancel, act_one]

private lemma hom_map_one {G : Type} [Group G] {X Y : GGroup G} (f : GGroupHom X Y) :
    f.toFun 1 = 1 := by
  have h : f.toFun 1 * f.toFun 1 = f.toFun 1 * 1 := by
    rw [← f.map_mul', mul_one, mul_one]
  exact mul_left_cancel h

private lemma hom_map_inv {G : Type} [Group G] {X Y : GGroup G} (f : GGroupHom X Y)
    (x : X.carrier) : f.toFun x⁻¹ = (f.toFun x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← f.map_mul', inv_mul_cancel, hom_map_one]

private lemma hom_ext {G : Type} [Group G] {X Y : GGroup G} {f g : GGroupHom X Y}
    (h : ∀ x : X.carrier, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  simp only [GGroupHom.mk.injEq]
  funext x
  exact h x

private def homId {G : Type} [Group G] (X : GGroup G) : GGroupHom X X where
  toFun x := x
  map_mul' _ _ := rfl
  map_act' _ _ := rfl

private def freeLift {G : Type} [Group G] {S : Type} (X : GGroup G) (f : S → X.carrier) :
    GGroupHom (freeGGroup G S) X where
  toFun := FreeGroup.lift (fun p : G × S => X.act p.1 (f p.2))
  map_mul' x y := map_mul _ x y
  map_act' g x := by
    let φ₁ : FreeGroup (G × S) →* X.carrier :=
      (FreeGroup.lift (fun p : G × S => X.act p.1 (f p.2))).comp
        (FreeGroup.map (fun p : G × S => (g * p.1, p.2)))
    let φ₂ : FreeGroup (G × S) →* X.carrier :=
      { toFun := fun w => X.act g (FreeGroup.lift (fun p : G × S => X.act p.1 (f p.2)) w)
        map_one' := by simp [act_one]
        map_mul' := fun u v => by simp [X.act_mul] }
    have hEq : φ₁ = φ₂ := by
      apply FreeGroup.ext_hom
      intro p
      simp [φ₁, φ₂, FreeGroup.map.of, X.mul_act]
    exact congrFun (congrArg DFunLike.coe hEq) x

private lemma freeLift_of {G : Type} [Group G] {S : Type} (X : GGroup G) (f : S → X.carrier)
    (g : G) (s : S) :
    (freeLift X f).toFun (FreeGroup.of (g, s)) = X.act g (f s) := by
  simp [freeLift]

private lemma freeGGroup_isProjective {G : Type} [Group G] (S : Type) :
    IsProjectiveGGroup (freeGGroup G S) := by
  intro E B p hp f
  choose sec hsec using hp
  let h : GGroupHom (freeGGroup G S) E :=
    freeLift E (fun s => sec (f.toFun (FreeGroup.of ((1 : G), s))))
  refine ⟨h, ?_⟩
  apply hom_ext
  intro x
  let ph : GGroupHom (freeGGroup G S) B := GGroupHom.comp p h
  let φ₁ : FreeGroup (G × S) →* B.carrier :=
    { toFun := fun w => ph.toFun w
      map_one' := hom_map_one ph
      map_mul' := fun u v => ph.map_mul' u v }
  let φ₂ : FreeGroup (G × S) →* B.carrier :=
    { toFun := fun w => f.toFun w
      map_one' := hom_map_one f
      map_mul' := fun u v => f.map_mul' u v }
  have hEq : φ₁ = φ₂ := by
    apply FreeGroup.ext_hom
    intro q
    change p.toFun (h.toFun (FreeGroup.of q)) = f.toFun (FreeGroup.of q)
    rw [freeLift_of, p.map_act', hsec]
    have hfact : B.act q.1 (f.toFun (FreeGroup.of ((1 : G), q.2))) =
        f.toFun ((freeGGroup G S).act q.1 (FreeGroup.of ((1 : G), q.2))) :=
      (f.map_act' q.1 (FreeGroup.of ((1 : G), q.2))).symm
    rw [hfact]
    congr 1
    change FreeGroup.map (fun r : G × S => (q.1 * r.1, r.2)) (FreeGroup.of (1, q.2)) =
      FreeGroup.of q
    rw [FreeGroup.map.of]
    simp
  exact congrFun (congrArg DFunLike.coe hEq) x

private lemma isProjective_of_equiv {G : Type} [Group G] {X Y : GGroup G}
    (e : GGroupEquiv X Y) (hY : IsProjectiveGGroup Y) : IsProjectiveGGroup X := by
  intro E B p hp f
  obtain ⟨h, hh⟩ := hY E B p hp (GGroupHom.comp f e.invHom)
  refine ⟨GGroupHom.comp h e.toHom, ?_⟩
  apply hom_ext
  intro x
  have hx := congrArg (fun k => k.toFun (e.toHom.toFun x)) hh
  simpa [GGroupHom.comp, e.left_inv] using hx

private lemma isProjective_of_isFree {G : Type} [Group G] {P : GGroup G}
    (h : IsFreeGGroup P) : IsProjectiveGGroup P := by
  rcases h with ⟨S, ⟨e⟩⟩
  exact isProjective_of_equiv e (freeGGroup_isProjective S)

/-! ### FreeGroup reduced-word helpers -/

private lemma isReduced_map_of_injective {α β : Type} {f : α → β} (hf : Function.Injective f)
    {L : List (α × Bool)} (hL : FreeGroup.IsReduced L) :
    FreeGroup.IsReduced (L.map (fun p => (f p.1, p.2))) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b r =>
      rw [FreeGroup.isReduced_cons_cons] at hL
      simp only [List.map_cons, FreeGroup.isReduced_cons_cons]
      refine ⟨fun h => hL.1 (hf h), ih hL.2⟩

private lemma toWord_map_of_injective {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (x : FreeGroup α) :
    FreeGroup.toWord (FreeGroup.map f x) =
      (FreeGroup.toWord x).map (fun p => (f p.1, p.2)) := by
  have hmk : FreeGroup.map f x = FreeGroup.mk ((FreeGroup.toWord x).map (fun p => (f p.1, p.2))) := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := x)]
    exact FreeGroup.map.mk
  rw [hmk, FreeGroup.toWord_mk]
  exact (isReduced_map_of_injective hf FreeGroup.isReduced_toWord).reduce_eq

private lemma isReduced_dropLast {α : Type} {L : List (α × Bool)}
    (hL : FreeGroup.IsReduced L) : FreeGroup.IsReduced L.dropLast := by
  induction L with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b r =>
      cases r with
      | nil => simp
      | cons c s =>
        rw [FreeGroup.isReduced_cons_cons] at hL
        have hdrop : (a :: b :: c :: s).dropLast = a :: (b :: c :: s).dropLast := rfl
        rw [hdrop]
        have ih' := ih hL.2
        have hcons : (b :: c :: s).dropLast = b :: (c :: s).dropLast := rfl
        rw [hcons] at ih' ⊢
        rw [FreeGroup.isReduced_cons_cons]
        exact ⟨hL.1, ih'⟩

private lemma isReduced_append_singleton {α : Type} {L : List (α × Bool)} {x : α × Bool}
    (hL : FreeGroup.IsReduced L)
    (hx : ∀ hne : L ≠ [], (L.getLast hne).1 = x.1 → (L.getLast hne).2 = x.2) :
    FreeGroup.IsReduced (L ++ [x]) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.cons_append, List.nil_append, FreeGroup.isReduced_cons_cons,
        FreeGroup.IsReduced.singleton, and_true]
      exact hx (List.cons_ne_nil a [])
    | cons b r =>
      rw [FreeGroup.isReduced_cons_cons] at hL
      simp only [List.cons_append, FreeGroup.isReduced_cons_cons]
      refine ⟨hL.1, ih hL.2 ?_⟩
      intro hne
      simpa using hx (List.cons_ne_nil a (b :: r))

private lemma step_mul_eq {α : Type} (x : α × Bool) :
    FreeGroup.mk [x] = cond x.2 (FreeGroup.of x.1) (FreeGroup.of x.1)⁻¹ := by
  cases x with
  | mk a b =>
    cases b <;> rfl

/-! ### Semidirect product `P ⋊ G` and its action on `F = FreeGroup (G × P.carrier)` -/

section ProjectiveImpliesFree

variable {G : Type} [Group G] (P : GGroup G)

/-- The semidirect product `P ⋊ G`. -/
private structure SD : Type where
  p : P.carrier
  g : G

private lemma SD.ext {x y : SD P} (hp : x.p = y.p) (hg : x.g = y.g) : x = y := by
  cases x; cases y; simp only [SD.mk.injEq]; exact ⟨hp, hg⟩

private instance : Group (SD P) where
  mul x y := ⟨x.p * P.act x.g y.p, x.g * y.g⟩
  one := ⟨1, 1⟩
  inv x := ⟨P.act x.g⁻¹ x.p⁻¹, x.g⁻¹⟩
  mul_assoc x y z := by
    apply SD.ext
    · change (x.p * P.act x.g y.p) * P.act (x.g * y.g) z.p =
        x.p * P.act x.g (y.p * P.act y.g z.p)
      rw [P.act_mul, P.mul_act, mul_assoc]
    · change (x.g * y.g) * z.g = x.g * (y.g * z.g)
      exact mul_assoc x.g y.g z.g
  one_mul x := by
    apply SD.ext
    · change 1 * P.act 1 x.p = x.p
      rw [P.one_act, one_mul]
    · change 1 * x.g = x.g
      exact one_mul x.g
  mul_one x := by
    apply SD.ext
    · change x.p * P.act x.g 1 = x.p
      rw [act_one, mul_one]
    · change x.g * 1 = x.g
      exact mul_one x.g
  inv_mul_cancel x := by
    apply SD.ext
    · change P.act x.g⁻¹ x.p⁻¹ * P.act x.g⁻¹ x.p = 1
      rw [← P.act_mul, inv_mul_cancel, act_one]
    · change x.g⁻¹ * x.g = 1
      exact inv_mul_cancel x.g

private abbrev Gen := G × P.carrier
private abbrev F := FreeGroup (Gen P)

/-- Direct `G`-action on `F = FreeGroup (G × P.carrier)` to keep types definitionally uniform. -/
private def actF (g : G) (w : F P) : F P :=
  FreeGroup.map (fun q : Gen P => (g * q.1, q.2)) w

private lemma one_actF (w : F P) : actF P 1 w = w :=
  (freeGGroup G P.carrier).one_act w

private lemma mul_actF (g h : G) (w : F P) : actF P (g * h) w = actF P g (actF P h w) :=
  (freeGGroup G P.carrier).mul_act g h w

private lemma actF_mul (g : G) (u v : F P) : actF P g (u * v) = actF P g u * actF P g v :=
  map_mul _ u v

private lemma actF_one (g : G) : actF P g 1 = 1 :=
  map_one _

private lemma actF_inv (g : G) (w : F P) : actF P g w⁻¹ = (actF P g w)⁻¹ :=
  map_inv _ w

private lemma actF_of (g : G) (a : Gen P) :
    actF P g (FreeGroup.of a) = FreeGroup.of (g * a.1, a.2) :=
  FreeGroup.map.of

private lemma actF_mk (g : G) (L : List (Gen P × Bool)) :
    actF P g (FreeGroup.mk L) = FreeGroup.mk (L.map (fun x => ((g * x.1.1, x.1.2), x.2))) :=
  FreeGroup.map.mk (f := fun q : Gen P => (g * q.1, q.2))

/-- Unwrap a `GGroupHom P (freeGGroup G P.carrier)` directly to `P.carrier → F P`. -/
private def emb (i : GGroupHom P (freeGGroup G P.carrier)) (q : P.carrier) : F P :=
  i.toFun q

private lemma emb_one (i : GGroupHom P (freeGGroup G P.carrier)) : emb P i 1 = 1 :=
  hom_map_one i

private lemma emb_mul (i : GGroupHom P (freeGGroup G P.carrier)) (x y : P.carrier) :
    emb P i (x * y) = emb P i x * emb P i y :=
  i.map_mul' x y

private lemma emb_act (i : GGroupHom P (freeGGroup G P.carrier)) (g : G) (x : P.carrier) :
    emb P i (P.act g x) = actF P g (emb P i x) :=
  i.map_act' g x

/-- Action of `SD P` on `F = FreeGroup (G × P.carrier)`. -/
private def smulF (i : GGroupHom P (freeGGroup G P.carrier)) (h : SD P) (w : F P) : F P :=
  emb P i h.p * actF P h.g w

private lemma one_smulF (i : GGroupHom P (freeGGroup G P.carrier)) (w : F P) :
    smulF P i 1 w = w := by
  change emb P i 1 * actF P 1 w = w
  rw [emb_one, one_actF, one_mul]

private lemma mul_smulF (i : GGroupHom P (freeGGroup G P.carrier)) (h₁ h₂ : SD P) (w : F P) :
    smulF P i (h₁ * h₂) w = smulF P i h₁ (smulF P i h₂ w) := by
  change emb P i (h₁.p * P.act h₁.g h₂.p) * actF P (h₁.g * h₂.g) w =
    emb P i h₁.p * actF P h₁.g (emb P i h₂.p * actF P h₂.g w)
  rw [emb_mul, emb_act, actF_mul, mul_actF, mul_assoc]

private lemma smulF_inv_smulF (i : GGroupHom P (freeGGroup G P.carrier)) (h : SD P) (w : F P) :
    smulF P i h⁻¹ (smulF P i h w) = w := by
  rw [← mul_smulF, inv_mul_cancel, one_smulF]

private lemma smulF_smulF_inv (i : GGroupHom P (freeGGroup G P.carrier)) (h : SD P) (w : F P) :
    smulF P i h (smulF P i h⁻¹ w) = w := by
  rw [← mul_smulF, mul_inv_cancel, one_smulF]

private lemma smulF_one (i : GGroupHom P (freeGGroup G P.carrier)) (h : SD P) :
    smulF P i h 1 = emb P i h.p := by
  change emb P i h.p * actF P h.g 1 = emb P i h.p
  rw [actF_one, mul_one]

private lemma smulF_mul_of (i : GGroupHom P (freeGGroup G P.carrier)) (h : SD P)
    (w : F P) (a : Gen P) :
    smulF P i h (w * FreeGroup.of a) = smulF P i h w * FreeGroup.of (h.g * a.1, a.2) := by
  change emb P i h.p * actF P h.g (w * FreeGroup.of a) =
    emb P i h.p * actF P h.g w * FreeGroup.of (h.g * a.1, a.2)
  rw [actF_mul, actF_of, mul_assoc]

private lemma smulF_mul_of_inv (i : GGroupHom P (freeGGroup G P.carrier)) (h : SD P)
    (w : F P) (a : Gen P) :
    smulF P i h (w * (FreeGroup.of a)⁻¹) =
      smulF P i h w * (FreeGroup.of (h.g * a.1, a.2))⁻¹ := by
  change emb P i h.p * actF P h.g (w * (FreeGroup.of a)⁻¹) =
    emb P i h.p * actF P h.g w * (FreeGroup.of (h.g * a.1, a.2))⁻¹
  rw [actF_mul, actF_inv, actF_of, mul_assoc]

/-- Key Bass-Serre stabilizer lemma: if `i` is a section of `r`, then every vertex outside
the orbit `H • 1 = im(i)` has trivial stabilizer in `SD P`. -/
private lemma stab_eq_one_of_not_orbit
    (i : GGroupHom P (freeGGroup G P.carrier))
    (r : GGroupHom (freeGGroup G P.carrier) P)
    (hri : GGroupHom.comp r i = homId P)
    {h : SD P} {w : F P}
    (hfix : smulF P i h w = w)
    (hnot : ¬ ∃ q : P.carrier, w = emb P i q) :
    h = 1 := by
  classical
  let rF : F P → P.carrier := fun z => r.toFun z
  have hri_apply : ∀ q : P.carrier, rF (emb P i q) = q := fun q =>
    congrArg (fun k => k.toFun q) hri
  have hrF_mul : ∀ u v : F P, rF (u * v) = rF u * rF v := fun u v => r.map_mul' u v
  have hrF_act : ∀ (g : G) (u : F P), rF (actF P g u) = P.act g (rF u) :=
    fun g u => r.map_act' g u
  have hrF_one : rF 1 = 1 := hom_map_one r
  let ew : F P := emb P i (rF w)
  have hfix_ew : smulF P i h ew = ew := by
    have h1 : emb P i (rF (smulF P i h w)) = ew := congrArg (fun z => emb P i (rF z)) hfix
    change emb P i h.p * actF P h.g (emb P i (rF w)) = ew
    rw [← emb_act, ← hrF_act, ← emb_mul, ← hri_apply h.p, ← hrF_mul]
    exact h1
  have hne : w ≠ ew := fun heq => hnot ⟨rF w, heq⟩
  let x : F P := ew⁻¹ * w
  have hx_ne : x ≠ 1 := by
    intro hx1
    apply hne
    exact (inv_mul_eq_one.mp hx1).symm
  have hact_x : actF P h.g x = x := by
    have hw1 : actF P h.g w = (emb P i h.p)⁻¹ * w := eq_inv_mul_of_mul_eq hfix
    have hew1 : actF P h.g ew = (emb P i h.p)⁻¹ * ew := eq_inv_mul_of_mul_eq hfix_ew
    change actF P h.g (ew⁻¹ * w) = ew⁻¹ * w
    rw [actF_mul, actF_inv, hew1, hw1, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
  have hword_ne : FreeGroup.toWord x ≠ [] := by
    intro hnil
    exact hx_ne (FreeGroup.toWord_eq_nil_iff.mp hnil)
  have hinj : Function.Injective (fun q : Gen P => (h.g * q.1, q.2)) := by
    intro a b hab
    cases a; cases b
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext (mul_left_cancel hab.1) hab.2
  have hword_eq :
      (FreeGroup.toWord x).map (fun q => ((h.g * q.1.1, q.1.2), q.2)) = FreeGroup.toWord x := by
    rw [← toWord_map_of_injective hinj x]
    exact congrArg FreeGroup.toWord hact_x
  cases hw : FreeGroup.toWord x with
  | nil => exact absurd hw hword_ne
  | cons a rest =>
    rw [hw] at hword_eq
    simp only [List.map_cons, List.cons.injEq] at hword_eq
    have hg1 : h.g = 1 := mul_eq_right.mp (congrArg (fun z => z.1.1) hword_eq.1)
    have hp_i : emb P i h.p = 1 := by
      have hfix' : emb P i h.p * w = w := by
        simpa [smulF, hg1, one_actF] using hfix
      exact mul_eq_right.mp hfix'
    have hp1 : h.p = 1 := by
      rw [← hri_apply h.p, hp_i, hrF_one]
    exact SD.ext P hp1 hg1

/-! ### Parent function on the Cayley tree of `F` and Zorn's Lemma for `Y` -/

private noncomputable def parent [DecidableEq (Gen P)] (w : F P) : F P :=
  FreeGroup.mk (FreeGroup.toWord w).dropLast

private lemma toWord_parent [DecidableEq (Gen P)] (w : F P) :
    FreeGroup.toWord (parent P w) = (FreeGroup.toWord w).dropLast := by
  rw [parent, FreeGroup.toWord_mk]
  exact (isReduced_dropLast FreeGroup.isReduced_toWord).reduce_eq

/-- Adjacency in the Cayley tree of `F`. -/
private def Adj (u v : F P) : Prop :=
  ∃ a : Gen P, v = u * FreeGroup.of a ∨ u = v * FreeGroup.of a

private lemma adj_smulF (i : GGroupHom P (freeGGroup G P.carrier)) (h : SD P)
    {u v : F P} (huv : Adj P u v) : Adj P (smulF P i h u) (smulF P i h v) := by
  rcases huv with ⟨a, rfl | rfl⟩
  · exact ⟨(h.g * a.1, a.2), Or.inl (smulF_mul_of P i h u a)⟩
  · exact ⟨(h.g * a.1, a.2), Or.inr (smulF_mul_of P i h v a)⟩

private lemma adj_parent [DecidableEq (Gen P)] {w : F P} (hw : w ≠ 1) :
    Adj P (parent P w) w := by
  have hne : FreeGroup.toWord w ≠ [] := fun h => hw (FreeGroup.toWord_eq_nil_iff.mp h)
  have hmul : parent P w * FreeGroup.mk [(FreeGroup.toWord w).getLast hne] = w := by
    rw [parent, FreeGroup.mul_mk, List.dropLast_append_getLast hne, FreeGroup.mk_toWord]
  cases hlast : (FreeGroup.toWord w).getLast hne with
  | mk a b =>
    rw [hlast, step_mul_eq] at hmul
    cases b
    · simp only [cond_false] at hmul
      exact ⟨a, Or.inr (eq_mul_of_mul_inv_eq hmul)⟩
    · simp only [cond_true] at hmul
      exact ⟨a, Or.inl hmul.symm⟩

private lemma parent_of_mul_step [DecidableEq (Gen P)] (u : F P) (x : Gen P × Bool) :
    parent P (u * FreeGroup.mk [x]) = u ∨ parent P u = u * FreeGroup.mk [x] := by
  by_cases hcond : ∀ hne : FreeGroup.toWord u ≠ [],
      ((FreeGroup.toWord u).getLast hne).1 = x.1 → ((FreeGroup.toWord u).getLast hne).2 = x.2
  · left
    have hred : FreeGroup.IsReduced (FreeGroup.toWord u ++ [x]) :=
      isReduced_append_singleton FreeGroup.isReduced_toWord hcond
    have htw : FreeGroup.toWord (u * FreeGroup.mk [x]) = FreeGroup.toWord u ++ [x] := by
      have hmk : u * FreeGroup.mk [x] = FreeGroup.mk (FreeGroup.toWord u ++ [x]) := by
        rw [← FreeGroup.mul_mk, FreeGroup.mk_toWord]
      rw [hmk, FreeGroup.toWord_mk, hred.reduce_eq]
    apply FreeGroup.toWord_injective
    rw [toWord_parent, htw, List.dropLast_append_of_ne_nil (List.cons_ne_nil x [])]
    simp
  · right
    push Not at hcond
    rcases hcond with ⟨hne, hfst, hsnd⟩
    have hlast : (FreeGroup.toWord u).getLast hne = (x.1, !x.2) := by
      cases hl : (FreeGroup.toWord u).getLast hne with
      | mk a b =>
        rw [hl] at hfst hsnd
        dsimp only at hfst hsnd
        subst hfst
        cases b <;> cases hxb : x.2 <;> simp_all
    have hu : u = parent P u * FreeGroup.mk [(x.1, !x.2)] := by
      rw [parent, FreeGroup.mul_mk, ← hlast, List.dropLast_append_getLast hne, FreeGroup.mk_toWord]
    have hcancel : FreeGroup.mk [(x.1, !x.2)] * FreeGroup.mk [x] = (1 : F P) := by
      rw [step_mul_eq, step_mul_eq]
      cases x.2 <;> simp
    conv_rhs => rw [hu, mul_assoc, hcancel, mul_one]

private lemma parent_eq_or_parent_eq [DecidableEq (Gen P)] {u v : F P} (h : Adj P u v) :
    parent P v = u ∨ parent P u = v := by
  rcases h with ⟨a, rfl | rfl⟩
  · have h1 := parent_of_mul_step P u (a, true)
    simpa [step_mul_eq] using h1
  · have h1 := parent_of_mul_step P v (a, true)
    simpa [step_mul_eq, or_comm] using h1

/-- A valid Schreier transversal `Y ⊆ F`: a parent-closed subset containing `1` with at most
one vertex per `SD P`-orbit. -/
private def IsValidTransversal [DecidableEq (Gen P)]
    (i : GGroupHom P (freeGGroup G P.carrier)) (Y : Set (F P)) : Prop :=
  (1 : F P) ∈ Y ∧
  (∀ y : F P, y ∈ Y → y ≠ 1 → parent P y ∈ Y) ∧
  (∀ y₁ : F P, y₁ ∈ Y → ∀ y₂ : F P, y₂ ∈ Y → ∀ h : SD P, smulF P i h y₁ = y₂ → y₁ = y₂)

private lemma exists_maximal_transversal [DecidableEq (Gen P)]
    (i : GGroupHom P (freeGGroup G P.carrier)) :
    ∃ Y : Set (F P), IsValidTransversal P i Y ∧
      ∀ Z : Set (F P), IsValidTransversal P i Z → Y ⊆ Z → Z = Y := by
  let Sset : Set (Set (F P)) := { Y | IsValidTransversal P i Y }
  have hzorn : ∃ m, Maximal (fun x => x ∈ Sset) m := by
    apply zorn_subset Sset
    intro c hc hchain
    by_cases hne : c.Nonempty
    · refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
      refine ⟨?_, ?_, ?_⟩
      · rcases hne with ⟨s, hs⟩
        exact Set.mem_sUnion.mpr ⟨s, hs, (hc hs).1⟩
      · intro y hy hy1
        rcases Set.mem_sUnion.mp hy with ⟨s, hs, hys⟩
        exact Set.mem_sUnion.mpr ⟨s, hs, (hc hs).2.1 y hys hy1⟩
      · intro y₁ hy₁ y₂ hy₂ h heq
        rcases Set.mem_sUnion.mp hy₁ with ⟨s₁, hs₁, h1⟩
        rcases Set.mem_sUnion.mp hy₂ with ⟨s₂, hs₂, h2⟩
        rcases hchain.total hs₁ hs₂ with hsub | hsub
        · exact (hc hs₂).2.2 y₁ (hsub h1) y₂ h2 h heq
        · exact (hc hs₁).2.2 y₁ h1 y₂ (hsub h2) h heq
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      refine ⟨{(1 : F P)}, ?_, fun s hs => False.elim hs⟩
      refine ⟨Set.mem_singleton 1, ?_, ?_⟩
      · intro y hy hy1
        exact absurd (Set.mem_singleton_iff.mp hy) hy1
      · intro y₁ hy₁ y₂ hy₂ _ _
        rw [Set.mem_singleton_iff.mp hy₁, Set.mem_singleton_iff.mp hy₂]
  rcases hzorn with ⟨Y, hmax⟩
  exact ⟨Y, hmax.prop, fun Z hZ hsub => (hmax.eq_of_le hZ hsub).symm⟩

private lemma orbit_Y_eq_univ [DecidableEq (Gen P)]
    (i : GGroupHom P (freeGGroup G P.carrier))
    {Y : Set (F P)}
    (hY : IsValidTransversal P i Y)
    (hmax : ∀ Z : Set (F P), IsValidTransversal P i Z → Y ⊆ Z → Z = Y) :
    ∀ w : F P, ∃ h : SD P, ∃ y : F P, y ∈ Y ∧ smulF P i h y = w := by
  intro w
  suffices ∀ n : ℕ, ∀ u : F P, (FreeGroup.toWord u).length = n →
      ∃ h : SD P, ∃ y : F P, y ∈ Y ∧ smulF P i h y = u by
    exact this (FreeGroup.toWord w).length w rfl
  intro n
  induction n with
  | zero =>
    intro u hu
    have hu1 : u = 1 := FreeGroup.toWord_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero hu)
    exact ⟨1, 1, hY.1, by rw [one_smulF, hu1]⟩
  | succ k ih =>
    intro u hu
    have hu_ne : u ≠ 1 := by
      intro h1
      rw [h1, FreeGroup.toWord_one] at hu
      simp at hu
    have hplen : (FreeGroup.toWord (parent P u)).length = k := by
      rw [toWord_parent, List.length_dropLast, hu]
      simp
    obtain ⟨h, y, hyY, hhy⟩ := ih (parent P u) hplen
    let v : F P := smulF P i h⁻¹ u
    by_cases hv : ∃ h' : SD P, ∃ y' : F P, y' ∈ Y ∧ smulF P i h' y' = v
    · rcases hv with ⟨h', y', hy'Y, hh'⟩
      refine ⟨h * h', y', hy'Y, ?_⟩
      rw [mul_smulF, hh', smulF_smulF_inv]
    · exfalso
      have hadj : Adj P y v := by
        have h1 : Adj P (parent P u) u := adj_parent P hu_ne
        have h2 := adj_smulF P i h⁻¹ h1
        rw [← hhy, smulF_inv_smulF] at h2
        exact h2
      have hpv : parent P v = y := by
        rcases parent_eq_or_parent_eq P hadj with hpv | hpy
        · exact hpv
        · exfalso
          by_cases hy1 : y = 1
          · have hv1 : v = 1 := by
              rw [← hpy, hy1]
              apply FreeGroup.toWord_injective
              rw [toWord_parent, FreeGroup.toWord_one]
              rfl
            exact hv ⟨1, 1, hY.1, by rw [one_smulF, hv1]⟩
          · exact hv ⟨1, parent P y, hY.2.1 y hyY hy1, by rw [one_smulF, hpy]⟩
      have hvalid : IsValidTransversal P i (insert v Y) := by
        refine ⟨Set.mem_insert_of_mem v hY.1, ?_, ?_⟩
        · intro z hz hz1
          rcases Set.mem_insert_iff.mp hz with rfl | hzY
          · exact Set.mem_insert_of_mem v (hpv ▸ hyY)
          · exact Set.mem_insert_of_mem v (hY.2.1 z hzY hz1)
        · intro z₁ hz₁ z₂ hz₂ h₀ heq
          rcases Set.mem_insert_iff.mp hz₁ with rfl | hz₁Y <;>
            rcases Set.mem_insert_iff.mp hz₂ with rfl | hz₂Y
          · rfl
          · exact absurd ⟨h₀⁻¹, z₂, hz₂Y, by rw [← heq, smulF_inv_smulF]⟩ hv
          · exact absurd ⟨h₀, z₁, hz₁Y, heq⟩ hv
          · exact hY.2.2 z₁ hz₁Y z₂ hz₂Y h₀ heq
      have hEq := hmax (insert v Y) hvalid (Set.subset_insert v Y)
      have hvY : v ∈ Y := by
        rw [← hEq]
        exact Set.mem_insert v Y
      exact hv ⟨1, v, hvY, one_smulF P i v⟩

/-! ### Edges, non-tree orbits, and walks in the Cayley tree -/

private abbrev Edge := F P × Gen P

private def Edge.src (e : Edge P) : F P := e.1
private def Edge.dst (e : Edge P) : F P := e.1 * FreeGroup.of e.2

private def smulE (i : GGroupHom P (freeGGroup G P.carrier)) (h : SD P) (e : Edge P) : Edge P :=
  (smulF P i h e.1, (h.g * e.2.1, e.2.2))

private lemma one_smulE (i : GGroupHom P (freeGGroup G P.carrier)) (e : Edge P) :
    smulE P i 1 e = e := by
  cases e with
  | mk w a =>
    cases a
    simp [smulE, one_smulF]
    rfl

private lemma mul_smulE (i : GGroupHom P (freeGGroup G P.carrier)) (h₁ h₂ : SD P) (e : Edge P) :
    smulE P i (h₁ * h₂) e = smulE P i h₁ (smulE P i h₂ e) := by
  cases e with
  | mk w a =>
    cases a
    simp only [smulE, mul_smulF, Prod.mk.injEq, true_and, and_true]
    exact mul_assoc h₁.g h₂.g _

private lemma smulE_src (i : GGroupHom P (freeGGroup G P.carrier)) (h : SD P) (e : Edge P) :
    Edge.src P (smulE P i h e) = smulF P i h (Edge.src P e) := rfl

private lemma smulE_dst (i : GGroupHom P (freeGGroup G P.carrier)) (h : SD P) (e : Edge P) :
    Edge.dst P (smulE P i h e) = smulF P i h (Edge.dst P e) :=
  (smulF_mul_of P i h e.1 e.2).symm

private lemma smulE_stab_eq_one
    (i : GGroupHom P (freeGGroup G P.carrier))
    (r : GGroupHom (freeGGroup G P.carrier) P)
    (hri : GGroupHom.comp r i = homId P)
    {h : SD P} {e : Edge P}
    (he : smulE P i h e = e) : h = 1 := by
  have hri_apply : ∀ q : P.carrier, r.toFun (emb P i q) = q := fun q =>
    congrArg (fun k => k.toFun q) hri
  have h1 : smulF P i h e.1 = e.1 := congrArg Prod.fst he
  have h2 : (h.g * e.2.1, e.2.2) = e.2 := congrArg Prod.snd he
  have hg1 : h.g = 1 := mul_eq_right.mp (congrArg Prod.fst h2)
  have hp_i : emb P i h.p = 1 := by
    have h1' : emb P i h.p * e.1 = e.1 := by
      simpa [smulF, hg1, one_actF] using h1
    exact mul_eq_right.mp h1'
  have hp1 : h.p = 1 := by
    have hr1 : r.toFun (1 : F P) = 1 := hom_map_one r
    rw [← hri_apply h.p, hp_i, hr1]
  exact SD.ext P hp1 hg1

private lemma smulE_inj_in_H
    (i : GGroupHom P (freeGGroup G P.carrier))
    (r : GGroupHom (freeGGroup G P.carrier) P)
    (hri : GGroupHom.comp r i = homId P)
    {h₁ h₂ : SD P} {e : Edge P}
    (he : smulE P i h₁ e = smulE P i h₂ e) : h₁ = h₂ := by
  have h1 : smulE P i (h₂⁻¹ * h₁) e = e := by
    rw [mul_smulE, he, ← mul_smulE, inv_mul_cancel, one_smulE]
  have h2 := smulE_stab_eq_one P i r hri h1
  exact (inv_mul_eq_one.mp h2).symm

private def IsTreeEdge (i : GGroupHom P (freeGGroup G P.carrier)) (Y : Set (F P))
    (e : Edge P) : Prop :=
  ∃ h : SD P, smulF P i h (Edge.src P e) ∈ Y ∧ smulF P i h (Edge.dst P e) ∈ Y

private lemma isTreeEdge_smulE (i : GGroupHom P (freeGGroup G P.carrier)) (Y : Set (F P))
    (h : SD P) (e : Edge P) :
    IsTreeEdge P i Y (smulE P i h e) ↔ IsTreeEdge P i Y e := by
  constructor
  · rintro ⟨k, h1, h2⟩
    rw [smulE_src, ← mul_smulF] at h1
    rw [smulE_dst, ← mul_smulF] at h2
    exact ⟨k * h, h1, h2⟩
  · rintro ⟨k, h1, h2⟩
    refine ⟨k * h⁻¹, ?_, ?_⟩
    · rw [smulE_src, ← mul_smulF, mul_assoc, inv_mul_cancel, mul_one]
      exact h1
    · rw [smulE_dst, ← mul_smulF, mul_assoc, inv_mul_cancel, mul_one]
      exact h2

/-- Step edge of a single letter `(a, b)` starting at vertex `u`. -/
private def stepEdge (u : F P) (x : Gen P × Bool) : Edge P × Bool :=
  if x.2 then ((u, x.1), true) else ((u * (FreeGroup.of x.1)⁻¹, x.1), false)

private lemma stepEdge_inv_pair (u : F P) (a : Gen P) (b : Bool) :
    stepEdge P (u * FreeGroup.mk [(a, b)]) (a, !b) =
      ((stepEdge P u (a, b)).1, !(stepEdge P u (a, b)).2) := by
  cases b <;> simp [stepEdge, step_mul_eq]

/-- Non-tree oriented edges encountered along the walk `(u, L)`. -/
private noncomputable def nonTreeSteps (i : GGroupHom P (freeGGroup G P.carrier))
    (Y : Set (F P)) (u : F P) : List (Gen P × Bool) → List (Edge P × Bool)
  | [] => []
  | x :: rest =>
    let se := stepEdge P u x
    let tail := nonTreeSteps i Y (u * FreeGroup.mk [x]) rest
    by
      classical
      exact if IsTreeEdge P i Y se.1 then tail else se :: tail

private lemma nonTreeSteps_append (i : GGroupHom P (freeGGroup G P.carrier))
    (Y : Set (F P)) (u : F P) (L₁ L₂ : List (Gen P × Bool)) :
    nonTreeSteps P i Y u (L₁ ++ L₂) =
      nonTreeSteps P i Y u L₁ ++ nonTreeSteps P i Y (u * FreeGroup.mk L₁) L₂ := by
  induction L₁ generalizing u with
  | nil =>
    have h1 : FreeGroup.mk ([] : List (Gen P × Bool)) = 1 := rfl
    simp [nonTreeSteps, h1]
  | cons x rest ih =>
    simp only [List.cons_append, nonTreeSteps]
    have hmul : u * FreeGroup.mk (x :: rest) = u * FreeGroup.mk [x] * FreeGroup.mk rest := by
      rw [mul_assoc, FreeGroup.mul_mk]
      rfl
    rw [hmul, ih (u * FreeGroup.mk [x])]
    classical
    split_ifs <;> simp

/-- Predicate asserting that no two adjacent entries in a list of oriented edges are
inverses of each other. -/
private def NoAdjInv : List (Edge P × Bool) → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => ¬ (x.1 = y.1 ∧ y.2 = !x.2) ∧ NoAdjInv (y :: rest)

private lemma noAdjInv_of_append {A B : List (Edge P × Bool)} (h : NoAdjInv P (A ++ B)) :
    NoAdjInv P A ∧ NoAdjInv P B := by
  induction A with
  | nil => exact ⟨trivial, h⟩
  | cons x t ih =>
    cases t with
    | nil =>
      cases B with
      | nil => exact ⟨trivial, trivial⟩
      | cons y r => exact ⟨trivial, h.2⟩
    | cons y r =>
      have h1 := ih h.2
      exact ⟨⟨h.1, h1.1⟩, h1.2⟩

private lemma nonTreeSteps_red_step (i : GGroupHom P (freeGGroup G P.carrier))
    (Y : Set (F P)) (u : F P) {L₁ L₂ : List (Gen P × Bool)}
    (hstep : FreeGroup.Red.Step L₁ L₂)
    (hno : NoAdjInv P (nonTreeSteps P i Y u L₁)) :
    nonTreeSteps P i Y u L₂ = nonTreeSteps P i Y u L₁ := by
  cases hstep with
  | @not A B a b =>
    have hL1 : A ++ (a, b) :: (a, !b) :: B = A ++ [(a, b), (a, !b)] ++ B := by simp
    rw [hL1, nonTreeSteps_append, nonTreeSteps_append] at hno ⊢
    rw [nonTreeSteps_append]
    have hcancel : FreeGroup.mk [(a, b), (a, !b)] = (1 : F P) := by
      have h1 : FreeGroup.mk [(a, b), (a, !b)] = FreeGroup.mk [(a, b)] * FreeGroup.mk [(a, !b)] := by
        rw [FreeGroup.mul_mk]
        rfl
      rw [h1, step_mul_eq, step_mul_eq]
      cases b <;> simp
    have hmid_end : u * FreeGroup.mk (A ++ [(a, b), (a, !b)]) = u * FreeGroup.mk A := by
      rw [← FreeGroup.mul_mk, ← mul_assoc, hcancel, mul_one]
    rw [hmid_end]
    let v := u * FreeGroup.mk A
    have hmid : nonTreeSteps P i Y v [(a, b), (a, !b)] = [] := by
      classical
      simp only [nonTreeSteps, stepEdge_inv_pair]
      by_cases ht : IsTreeEdge P i Y (stepEdge P v (a, b)).1
      · simp [ht]
      · exfalso
        have hmid_eq : nonTreeSteps P i Y v [(a, b), (a, !b)] =
            [stepEdge P v (a, b), ((stepEdge P v (a, b)).1, !(stepEdge P v (a, b)).2)] := by
          simp [nonTreeSteps, stepEdge_inv_pair, ht]
        have hno1 := (noAdjInv_of_append P hno).1
        have hno2 := (noAdjInv_of_append P hno1).2
        rw [hmid_eq] at hno2
        exact hno2.1 ⟨rfl, rfl⟩
    rw [hmid, List.append_nil]

private lemma nonTreeSteps_red (i : GGroupHom P (freeGGroup G P.carrier))
    (Y : Set (F P)) (u : F P) {L₁ L₂ : List (Gen P × Bool)}
    (hred : FreeGroup.Red L₁ L₂)
    (hno : NoAdjInv P (nonTreeSteps P i Y u L₁)) :
    nonTreeSteps P i Y u L₂ = nonTreeSteps P i Y u L₁ := by
  induction hred with
  | refl => rfl
  | @tail Lmid Lnext _ hstep ih =>
    have hno' : NoAdjInv P (nonTreeSteps P i Y u Lmid) := by
      rw [ih]
      exact hno
    rw [nonTreeSteps_red_step P i Y u hstep hno', ih]

private lemma mk_ne_one_of_nonTreeSteps (i : GGroupHom P (freeGGroup G P.carrier))
    (Y : Set (F P)) (u : F P) {L : List (Gen P × Bool)}
    (hno : NoAdjInv P (nonTreeSteps P i Y u L))
    (hne : nonTreeSteps P i Y u L ≠ []) :
    FreeGroup.mk L ≠ 1 := by
  classical
  intro hmk1
  have hred_nil : FreeGroup.reduce L = [] := by
    rw [← FreeGroup.toWord_mk, hmk1, FreeGroup.toWord_one]
  have hred : FreeGroup.Red L [] := by
    rw [← hred_nil]
    exact FreeGroup.reduce.red
  have heq := nonTreeSteps_red P i Y u hred hno
  simp [nonTreeSteps] at heq
  exact hne heq

/-- Every vertex `y ∈ Y` is connected to `1` by a walk inside `Y` (all tree edges). -/
private lemma exists_tree_walk_from_one [DecidableEq (Gen P)]
    (i : GGroupHom P (freeGGroup G P.carrier))
    {Y : Set (F P)}
    (hY : IsValidTransversal P i Y)
    {y : F P} (hy : y ∈ Y) :
    ∃ L : List (Gen P × Bool), FreeGroup.mk L = y ∧
      ∀ h : SD P, nonTreeSteps P i Y (smulF P i h 1)
        (L.map (fun x => ((h.g * x.1.1, x.1.2), x.2))) = [] := by
  suffices ∀ n : ℕ, ∀ z : F P, z ∈ Y → (FreeGroup.toWord z).length = n →
      ∃ L : List (Gen P × Bool), FreeGroup.mk L = z ∧
        ∀ h : SD P, nonTreeSteps P i Y (smulF P i h 1)
          (L.map (fun x => ((h.g * x.1.1, x.1.2), x.2))) = [] by
    exact this (FreeGroup.toWord y).length y hy rfl
  intro n
  induction n with
  | zero =>
    intro z _ hz
    have hz1 : z = 1 := FreeGroup.toWord_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero hz)
    exact ⟨[], by rw [hz1]; rfl, fun h => by simp [nonTreeSteps]⟩
  | succ k ih =>
    intro z hzY hzlen
    have hz_ne : z ≠ 1 := by
      intro h1; rw [h1, FreeGroup.toWord_one] at hzlen; simp at hzlen
    have hpyY : parent P z ∈ Y := hY.2.1 z hzY hz_ne
    have hplen : (FreeGroup.toWord (parent P z)).length = k := by
      rw [toWord_parent, List.length_dropLast, hzlen]; simp
    obtain ⟨L₀, hL₀_mk, hL₀_tree⟩ := ih (parent P z) hpyY hplen
    have hne : FreeGroup.toWord z ≠ [] := fun h => hz_ne (FreeGroup.toWord_eq_nil_iff.mp h)
    let last := (FreeGroup.toWord z).getLast hne
    have hstep_mk : parent P z * FreeGroup.mk [last] = z := by
      rw [parent, FreeGroup.mul_mk, List.dropLast_append_getLast hne, FreeGroup.mk_toWord]
    refine ⟨L₀ ++ [last], ?_, ?_⟩
    · rw [← FreeGroup.mul_mk, hL₀_mk, hstep_mk]
    · intro h
      rw [List.map_append, nonTreeSteps_append, hL₀_tree h, List.nil_append]
      have hcur : smulF P i h 1 * FreeGroup.mk (L₀.map (fun x => ((h.g * x.1.1, x.1.2), x.2))) =
          smulF P i h (parent P z) := by
        rw [smulF_one, ← actF_mk, hL₀_mk]
        rfl
      rw [hcur]
      simp only [List.map_cons, List.map_nil, nonTreeSteps]
      classical
      have htree : IsTreeEdge P i Y
          (stepEdge P (smulF P i h (parent P z)) ((h.g * last.1.1, last.1.2), last.2)).1 := by
        refine ⟨h⁻¹, ?_, ?_⟩
        · cases hb : last.2
          · simp only [stepEdge, Bool.false_eq_true, ↓reduceIte, Edge.src]
            rw [← smulF_mul_of_inv, smulF_inv_smulF]
            have hz_eq : parent P z * (FreeGroup.of last.1)⁻¹ = z := by
              have h2 := hstep_mk
              rw [step_mul_eq, hb] at h2
              exact h2
            rw [hz_eq]; exact hzY
          · simp only [stepEdge, ↓reduceIte, Edge.src]
            rw [smulF_inv_smulF]; exact hpyY
        · cases hb : last.2
          · simp only [stepEdge, Bool.false_eq_true, ↓reduceIte, Edge.dst, inv_mul_cancel_right]
            rw [smulF_inv_smulF]; exact hpyY
          · simp only [stepEdge, ↓reduceIte, Edge.dst]
            rw [← smulF_mul_of, smulF_inv_smulF]
            have hz_eq : parent P z * FreeGroup.of last.1 = z := by
              have h2 := hstep_mk
              rw [step_mul_eq, hb] at h2
              exact h2
            rw [hz_eq]; exact hzY
      simp [htree]

/-- Reverse of a walk: if `L` is a tree walk from `u` to `u * mk L`, then `invRev L` is a
tree walk from `u * mk L` back to `u`. -/
private lemma nonTreeSteps_invRev (i : GGroupHom P (freeGGroup G P.carrier))
    (Y : Set (F P)) (u : F P) (L : List (Gen P × Bool))
    (hL : nonTreeSteps P i Y u L = []) :
    nonTreeSteps P i Y (u * FreeGroup.mk L) (FreeGroup.invRev L) = [] := by
  induction L generalizing u with
  | nil => simp [FreeGroup.invRev, nonTreeSteps]
  | cons x rest ih =>
    rcases x with ⟨a, b⟩
    simp only [nonTreeSteps] at hL
    classical
    have htree : IsTreeEdge P i Y (stepEdge P u (a, b)).1 := by
      by_contra hnt
      simp [hnt] at hL
    have hrest : nonTreeSteps P i Y (u * FreeGroup.mk [(a, b)]) rest = [] := by
      simpa [htree] using hL
    have hinv : FreeGroup.invRev ((a, b) :: rest) = FreeGroup.invRev rest ++ [(a, !b)] := by
      simp [FreeGroup.invRev]
    rw [hinv, nonTreeSteps_append]
    have hmul : u * FreeGroup.mk ((a, b) :: rest) =
        u * FreeGroup.mk [(a, b)] * FreeGroup.mk rest := by
      rw [mul_assoc, FreeGroup.mul_mk]; rfl
    rw [hmul, ih (u * FreeGroup.mk [(a, b)]) hrest, List.nil_append]
    have hback : u * FreeGroup.mk [(a, b)] * FreeGroup.mk rest * FreeGroup.mk (FreeGroup.invRev rest) =
        u * FreeGroup.mk [(a, b)] := by
      rw [mul_assoc (u * FreeGroup.mk [(a, b)])]
      have h1 : FreeGroup.mk rest * FreeGroup.mk (FreeGroup.invRev rest) = (1 : F P) := by
        change FreeGroup.mk rest * (FreeGroup.mk rest)⁻¹ = 1
        exact mul_inv_cancel _
      rw [h1, mul_one]
    rw [hback]
    simp only [nonTreeSteps]
    have heq : (stepEdge P (u * FreeGroup.mk [(a, b)]) (a, !b)).1 = (stepEdge P u (a, b)).1 := by
      rw [stepEdge_inv_pair]
    simp [heq, htree]

private lemma exists_tree_walk_to_one [DecidableEq (Gen P)]
    (i : GGroupHom P (freeGGroup G P.carrier))
    {Y : Set (F P)}
    (hY : IsValidTransversal P i Y)
    {y : F P} (hy : y ∈ Y) (h : SD P) :
    ∃ L : List (Gen P × Bool),
      smulF P i h y * FreeGroup.mk L = smulF P i h 1 ∧
      nonTreeSteps P i Y (smulF P i h y) L = [] := by
  obtain ⟨L₀, hL₀_mk, hL₀_tree⟩ := exists_tree_walk_from_one P i hY hy
  let Lh := L₀.map (fun x => ((h.g * x.1.1, x.1.2), x.2))
  have hmk : smulF P i h 1 * FreeGroup.mk Lh = smulF P i h y := by
    rw [smulF_one]
    change emb P i h.p * FreeGroup.mk (L₀.map (fun x => ((h.g * x.1.1, x.1.2), x.2))) =
      smulF P i h y
    rw [← actF_mk, hL₀_mk]
    rfl
  refine ⟨FreeGroup.invRev Lh, ?_, ?_⟩
  · rw [← hmk, mul_assoc]
    have h1 : FreeGroup.mk Lh * FreeGroup.mk (FreeGroup.invRev Lh) = (1 : F P) := by
      change FreeGroup.mk Lh * (FreeGroup.mk Lh)⁻¹ = 1
      exact mul_inv_cancel _
    rw [h1, mul_one]
  · rw [← hmk]
    exact nonTreeSteps_invRev P i Y (smulF P i h 1) Lh (hL₀_tree h)

/-! ### Orbit representatives, surjectivity, and injectivity of `ψ` -/

private structure OrbitData [DecidableEq (Gen P)]
    (i : GGroupHom P (freeGGroup G P.carrier))
    (Y : Set (F P)) : Type 1 where
  E : Type
  rep : E → { e : Edge P // ¬ IsTreeEdge P i Y e }
  rep_src : ∀ c : E, Edge.src P (rep c).1 ∈ Y
  rep_orbit : ∀ e : Edge P, ¬ IsTreeEdge P i Y e →
    ∃ c : E, ∃ k : SD P, smulE P i k (rep c).1 = e
  rep_inj : ∀ {c₁ c₂ : E} {k : SD P}, smulE P i k (rep c₁).1 = (rep c₂).1 → c₁ = c₂
  hc : E → SD P
  yc : E → F P
  yc_mem : ∀ c : E, yc c ∈ Y
  hc_dst : ∀ c : E, smulF P i (hc c) (yc c) = Edge.dst P (rep c).1

private lemma psi_surjective [DecidableEq (Gen P)]
    (i : GGroupHom P (freeGGroup G P.carrier))
    (r : GGroupHom (freeGGroup G P.carrier) P)
    (hri : GGroupHom.comp r i = homId P)
    {Y : Set (F P)}
    (hY : IsValidTransversal P i Y)
    (D : OrbitData P i Y) :
    Function.Surjective (freeLift P (fun c => (D.hc c).p)).toFun := by
  let ψ : GGroupHom (freeGGroup G D.E) P := freeLift P (fun c => (D.hc c).p)
  let ψF : FreeGroup (G × D.E) → P.carrier := fun w => ψ.toFun w
  have hψF_one : ψF 1 = 1 := hom_map_one ψ
  have hψF_mul : ∀ u v, ψF (u * v) = ψF u * ψF v := fun u v => ψ.map_mul' u v
  have hψF_inv : ∀ u, ψF u⁻¹ = (ψF u)⁻¹ := fun u => hom_map_inv ψ u
  have hψF_act : ∀ (g : G) (u : FreeGroup (G × D.E)),
      ψF (FreeGroup.map (fun q : G × D.E => (g * q.1, q.2)) u) = P.act g (ψF u) :=
    fun g u => ψ.map_act' g u
  have hri_apply : ∀ q : P.carrier, r.toFun (emb P i q) = q := fun q =>
    congrArg (fun k => k.toFun q) hri
  have hi_inj : Function.Injective (emb P i) := fun a b hab => by
    rw [← hri_apply a, ← hri_apply b, hab]
  have hstab_Y : ∀ {y : F P}, y ∈ Y → ∀ {h : SD P}, smulF P i h y = y → h.p = 1 := by
    intro y hyY h hfix
    by_cases hy1 : y = 1
    · rw [hy1, smulF_one] at hfix
      have hr1 : r.toFun (1 : F P) = 1 := hom_map_one r
      rw [← hri_apply h.p, hfix, hr1]
    · have hnot : ¬ ∃ q : P.carrier, y = emb P i q := by
        rintro ⟨q, rfl⟩
        have hEq := hY.2.2 1 hY.1 (emb P i q) hyY ⟨q, 1⟩ (by rw [smulF_one])
        exact hy1 hEq.symm
      exact congrArg SD.p (stab_eq_one_of_not_orbit P i r hri hfix hnot)
  let H' : Set (SD P) := { h : SD P | ∃ w : FreeGroup (G × D.E), ψF w = h.p }
  have hH'_one : (1 : SD P) ∈ H' := ⟨1, hψF_one⟩
  have hH'_mul : ∀ {a b : SD P}, a ∈ H' → b ∈ H' → a * b ∈ H' := by
    rintro a b ⟨wa, hwa⟩ ⟨wb, hwb⟩
    refine ⟨wa * FreeGroup.map (fun q : G × D.E => (a.g * q.1, q.2)) wb, ?_⟩
    rw [hψF_mul, hψF_act, hwa, hwb]
    rfl
  have hH'_inv : ∀ {a : SD P}, a ∈ H' → a⁻¹ ∈ H' := by
    rintro a ⟨wa, hwa⟩
    refine ⟨FreeGroup.map (fun q : G × D.E => (a.g⁻¹ * q.1, q.2)) wa⁻¹, ?_⟩
    rw [hψF_act, hψF_inv, hwa]
    rfl
  have hH'_of_p1 : ∀ {a : SD P}, a.p = 1 → a ∈ H' := fun hp => ⟨1, by rw [hψF_one, hp]⟩
  have hH'_hc : ∀ c : D.E, D.hc c ∈ H' := fun c =>
    ⟨FreeGroup.of (1, c), by
      change (freeLift P _).toFun (FreeGroup.of (1, c)) = _
      rw [freeLift_of, P.one_act]⟩
  have hreach : ∀ n : ℕ, ∀ u : F P, (FreeGroup.toWord u).length = n →
      ∃ h' : SD P, h' ∈ H' ∧ ∃ y : F P, y ∈ Y ∧ smulF P i h' y = u := by
    intro n
    induction n with
    | zero =>
      intro u hu
      have hu1 : u = 1 := FreeGroup.toWord_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero hu)
      exact ⟨1, hH'_one, 1, hY.1, by rw [one_smulF, hu1]⟩
    | succ k ih =>
      intro u hu
      have hu_ne : u ≠ 1 := by
        intro h1; rw [h1, FreeGroup.toWord_one] at hu; simp at hu
      have hplen : (FreeGroup.toWord (parent P u)).length = k := by
        rw [toWord_parent, List.length_dropLast, hu]; simp
      obtain ⟨h', hh', y, hyY, hhy⟩ := ih (parent P u) hplen
      let v : F P := smulF P i h'⁻¹ u
      have hadj : Adj P y v := by
        have h1 := adj_smulF P i h'⁻¹ (adj_parent P hu_ne)
        rw [← hhy, smulF_inv_smulF] at h1
        exact h1
      suffices ∃ k' : SD P, k' ∈ H' ∧ ∃ z : F P, z ∈ Y ∧ smulF P i k' z = v by
        rcases this with ⟨k', hk', z, hzY, hkz⟩
        exact ⟨h' * k', hH'_mul hh' hk', z, hzY, by rw [mul_smulF, hkz, smulF_smulF_inv]⟩
      rcases hadj with ⟨a, hv_eq | hy_eq⟩
      · let e : Edge P := (y, a)
        by_cases ht : IsTreeEdge P i Y e
        · rcases ht with ⟨k, hk1, hk2⟩
          have hy_eq_k : smulF P i k y = y := (hY.2.2 y hyY _ hk1 k rfl).symm
          have hkH' : k ∈ H' := hH'_of_p1 (hstab_Y hyY hy_eq_k)
          refine ⟨k⁻¹, hH'_inv hkH', smulF P i k v, ?_, smulF_inv_smulF P i k v⟩
          have hv_dst : Edge.dst P e = v := hv_eq.symm
          rw [← hv_dst]; exact hk2
        · obtain ⟨c, k, hk⟩ := D.rep_orbit e ht
          have hk_src : smulF P i k (Edge.src P (D.rep c).1) = y := by
            rw [← smulE_src, hk]; rfl
          have hsrc_eq : Edge.src P (D.rep c).1 = y :=
            hY.2.2 _ (D.rep_src c) y hyY k hk_src
          rw [hsrc_eq] at hk_src
          have hkH' : k ∈ H' := hH'_of_p1 (hstab_Y hyY hk_src)
          refine ⟨k * D.hc c, hH'_mul hkH' (hH'_hc c), D.yc c, D.yc_mem c, ?_⟩
          rw [mul_smulF, D.hc_dst c, ← smulE_dst, hk]
          exact hv_eq.symm
      · let e : Edge P := (v, a)
        by_cases ht : IsTreeEdge P i Y e
        · rcases ht with ⟨k, hk1, hk2⟩
          have hy_dst : Edge.dst P e = y := hy_eq.symm
          have hk2' : smulF P i k y ∈ Y := by rw [← hy_dst]; exact hk2
          have hy_eq_k : smulF P i k y = y := (hY.2.2 y hyY _ hk2' k rfl).symm
          have hkH' : k ∈ H' := hH'_of_p1 (hstab_Y hyY hy_eq_k)
          exact ⟨k⁻¹, hH'_inv hkH', smulF P i k v, hk1, smulF_inv_smulF P i k v⟩
        · obtain ⟨c, k, hk⟩ := D.rep_orbit e ht
          have hk_dst : smulF P i (k * D.hc c) (D.yc c) = y := by
            rw [mul_smulF, D.hc_dst c, ← smulE_dst, hk]
            exact hy_eq.symm
          have hyc_eq : D.yc c = y := hY.2.2 _ (D.yc_mem c) y hyY (k * D.hc c) hk_dst
          rw [hyc_eq] at hk_dst
          have hkhcH' : k * D.hc c ∈ H' := hH'_of_p1 (hstab_Y hyY hk_dst)
          have hkH' : k ∈ H' := by
            have h1 : (k * D.hc c) * (D.hc c)⁻¹ ∈ H' := hH'_mul hkhcH' (hH'_inv (hH'_hc c))
            rw [mul_inv_cancel_right] at h1
            exact h1
          refine ⟨k, hkH', Edge.src P (D.rep c).1, D.rep_src c, ?_⟩
          rw [← smulE_src, hk]; rfl
  intro p
  obtain ⟨h', ⟨w, hw⟩, y, hyY, hhy⟩ := hreach (FreeGroup.toWord (emb P i p)).length (emb P i p) rfl
  have hy1 : y = 1 := by
    let hp1 : SD P := ⟨p, 1⟩
    have h1 : smulF P i (hp1⁻¹ * h') y = 1 := by
      rw [mul_smulF, hhy]
      have h2 : smulF P i hp1 1 = emb P i p := smulF_one P i hp1
      rw [← h2, smulF_inv_smulF]
    exact hY.2.2 y hyY 1 hY.1 (hp1⁻¹ * h') h1
  rw [hy1, smulF_one] at hhy
  exact ⟨w, hw.trans (hi_inj hhy)⟩

private def stepSD [DecidableEq (Gen P)]
    {i : GGroupHom P (freeGGroup G P.carrier)} {Y : Set (F P)}
    (D : OrbitData P i Y) (x : (G × D.E) × Bool) : SD P :=
  if x.2 then ⟨P.act x.1.1 (D.hc x.1.2).p, 1⟩ else ⟨(P.act x.1.1 (D.hc x.1.2).p)⁻¹, 1⟩

private def stepNonTree [DecidableEq (Gen P)]
    {i : GGroupHom P (freeGGroup G P.carrier)} {Y : Set (F P)}
    (D : OrbitData P i Y) (q : SD P) (x : (G × D.E) × Bool) : Edge P × Bool :=
  if x.2 then (smulE P i (q * ⟨1, x.1.1⟩) (D.rep x.1.2).1, true)
  else (smulE P i (q * stepSD P D x * ⟨1, x.1.1⟩) (D.rep x.1.2).1, false)

private def buildWalk [DecidableEq (Gen P)]
    {i : GGroupHom P (freeGGroup G P.carrier)} {Y : Set (F P)}
    (D : OrbitData P i Y) (q : SD P) : List ((G × D.E) × Bool) → List (Edge P × Bool)
  | [] => []
  | x :: rest => stepNonTree P D q x :: buildWalk D (q * stepSD P D x) rest

private lemma psi_injective [DecidableEq (Gen P)]
    (i : GGroupHom P (freeGGroup G P.carrier))
    (r : GGroupHom (freeGGroup G P.carrier) P)
    (hri : GGroupHom.comp r i = homId P)
    {Y : Set (F P)}
    (hY : IsValidTransversal P i Y)
    (D : OrbitData P i Y) :
    Function.Injective (freeLift P (fun c => (D.hc c).p)).toFun := by
  classical
  let ψ : GGroupHom (freeGGroup G D.E) P := freeLift P (fun c => (D.hc c).p)
  let ψF : FreeGroup (G × D.E) → P.carrier := fun w => ψ.toFun w
  have hψF_one : ψF 1 = 1 := hom_map_one ψ
  have hψF_mul : ∀ u v, ψF (u * v) = ψF u * ψF v := fun u v => ψ.map_mul' u v
  have hψF_inv : ∀ u, ψF u⁻¹ = (ψF u)⁻¹ := fun u => hom_map_inv ψ u
  change Function.Injective ψF
  suffices ∀ w : FreeGroup (G × D.E), ψF w = 1 → w = 1 by
    intro w₁ w₂ h12
    have hdiv : ψF (w₁ * w₂⁻¹) = 1 := by
      rw [hψF_mul, hψF_inv, h12, mul_inv_cancel]
    exact mul_inv_eq_one.mp (this (w₁ * w₂⁻¹) hdiv)
  intro w hw1
  by_contra hw_ne
  have hsingle : ∀ (q : SD P) (x : (G × D.E) × Bool),
      ∃ L : List (Gen P × Bool),
        smulF P i q 1 * FreeGroup.mk L = smulF P i (q * stepSD P D x) 1 ∧
        nonTreeSteps P i Y (smulF P i q 1) L = [stepNonTree P D q x] := by
    intro q x
    rcases x with ⟨⟨γ, c⟩, ε⟩
    cases ε
    · let q' : SD P := q * stepSD P D ((γ, c), false)
      have hq'hc : q' * ⟨1, γ⟩ * D.hc c = q * ⟨1, γ * (D.hc c).g⟩ := by
        apply SD.ext
        · change (q.p * P.act q.g (P.act γ (D.hc c).p)⁻¹ * P.act (q.g * 1) 1) *
            P.act (q.g * 1 * γ) (D.hc c).p = q.p * P.act q.g 1
          simp only [mul_one, act_one]
          rw [P.mul_act, act_inv, mul_assoc, inv_mul_cancel, mul_one]
        · change (q.g * 1 * γ) * (D.hc c).g = q.g * (γ * (D.hc c).g)
          simp [mul_assoc]
      let hA : SD P := q * ⟨1, γ * (D.hc c).g⟩
      have hA1 : smulF P i hA 1 = smulF P i q 1 := by
        rw [smulF_one, smulF_one]
        change emb P i (q.p * P.act q.g 1) = emb P i q.p
        rw [act_one, mul_one]
      obtain ⟨L₁₀, hL₁₀_mk, hL₁₀_tree⟩ := exists_tree_walk_from_one P i hY (D.yc_mem c)
      let L₁ := L₁₀.map (fun z => ((hA.g * z.1.1, z.1.2), z.2))
      have hL₁_end : smulF P i q 1 * FreeGroup.mk L₁ =
          smulF P i (q' * ⟨1, γ⟩) (Edge.dst P (D.rep c).1) := by
        rw [← hA1, smulF_one]
        change emb P i hA.p * FreeGroup.mk (L₁₀.map (fun z => ((hA.g * z.1.1, z.1.2), z.2))) = _
        rw [← actF_mk, hL₁₀_mk]
        change smulF P i hA (D.yc c) = smulF P i (q' * ⟨1, γ⟩) (Edge.dst P (D.rep c).1)
        rw [← D.hc_dst c, ← mul_smulF, hq'hc]
      have hL₁_nt : nonTreeSteps P i Y (smulF P i q 1) L₁ = [] := by
        rw [← hA1]
        exact hL₁₀_tree hA
      let hB : SD P := q' * ⟨1, γ⟩
      let eB : Edge P := smulE P i hB (D.rep c).1
      let midStep : Gen P × Bool := (eB.2, false)
      have hmid_end : smulF P i hB (Edge.dst P (D.rep c).1) * FreeGroup.mk [midStep] =
          smulF P i hB (Edge.src P (D.rep c).1) := by
        rw [← smulE_dst, ← smulE_src, step_mul_eq]
        change eB.1 * FreeGroup.of eB.2 * (FreeGroup.of eB.2)⁻¹ = eB.1
        simp
      have hmid_nt : nonTreeSteps P i Y (smulF P i hB (Edge.dst P (D.rep c).1)) [midStep] =
          [(eB, false)] := by
        simp only [nonTreeSteps]
        have hse : stepEdge P (smulF P i hB (Edge.dst P (D.rep c).1)) midStep = (eB, false) := by
          rw [← smulE_dst]
          change ((eB.1 * FreeGroup.of eB.2 * (FreeGroup.of eB.2)⁻¹, eB.2), false) = (eB, false)
          rw [mul_inv_cancel_right]
        have hnt : ¬ IsTreeEdge P i Y eB := by
          rw [isTreeEdge_smulE]
          exact (D.rep c).2
        simp [hse, hnt]
      obtain ⟨L₃, hL₃_end, hL₃_nt⟩ := exists_tree_walk_to_one P i hY (D.rep_src c) hB
      have hB1 : smulF P i hB 1 = smulF P i q' 1 := by
        rw [smulF_one, smulF_one]
        change emb P i (q'.p * P.act q'.g 1) = emb P i q'.p
        rw [act_one, mul_one]
      refine ⟨L₁ ++ [midStep] ++ L₃, ?_, ?_⟩
      · rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← mul_assoc, ← mul_assoc,
          hL₁_end, hmid_end, hL₃_end, hB1]
      · rw [nonTreeSteps_append, nonTreeSteps_append, hL₁_nt, List.nil_append,
          hL₁_end, hmid_nt, ← FreeGroup.mul_mk, ← mul_assoc, hL₁_end, hmid_end, hL₃_nt,
          List.append_nil]
        rfl
    · let q' : SD P := q * stepSD P D ((γ, c), true)
      let hA : SD P := q * ⟨1, γ⟩
      have hA1 : smulF P i hA 1 = smulF P i q 1 := by
        rw [smulF_one, smulF_one]
        change emb P i (q.p * P.act q.g 1) = emb P i q.p
        rw [act_one, mul_one]
      obtain ⟨L₁₀, hL₁₀_mk, hL₁₀_tree⟩ := exists_tree_walk_from_one P i hY (D.rep_src c)
      let L₁ := L₁₀.map (fun z => ((hA.g * z.1.1, z.1.2), z.2))
      have hL₁_end : smulF P i q 1 * FreeGroup.mk L₁ =
          smulF P i hA (Edge.src P (D.rep c).1) := by
        rw [← hA1, smulF_one]
        change emb P i hA.p * FreeGroup.mk (L₁₀.map (fun z => ((hA.g * z.1.1, z.1.2), z.2))) = _
        rw [← actF_mk, hL₁₀_mk]
        rfl
      have hL₁_nt : nonTreeSteps P i Y (smulF P i q 1) L₁ = [] := by
        rw [← hA1]; exact hL₁₀_tree hA
      let eA : Edge P := smulE P i hA (D.rep c).1
      let midStep : Gen P × Bool := (eA.2, true)
      have hmid_end : smulF P i hA (Edge.src P (D.rep c).1) * FreeGroup.mk [midStep] =
          smulF P i hA (Edge.dst P (D.rep c).1) := by
        rw [← smulE_src, ← smulE_dst, step_mul_eq]; rfl
      have hmid_nt : nonTreeSteps P i Y (smulF P i hA (Edge.src P (D.rep c).1)) [midStep] =
          [(eA, true)] := by
        simp only [nonTreeSteps]
        have hse : stepEdge P (smulF P i hA (Edge.src P (D.rep c).1)) midStep = (eA, true) := by
          rw [← smulE_src]
          rfl
        have hnt : ¬ IsTreeEdge P i Y eA := by
          rw [isTreeEdge_smulE]; exact (D.rep c).2
        simp [hse, hnt]
      let hB : SD P := hA * D.hc c
      have hB_dst : smulF P i hA (Edge.dst P (D.rep c).1) = smulF P i hB (D.yc c) := by
        rw [← D.hc_dst c, ← mul_smulF]
      obtain ⟨L₃, hL₃_end, hL₃_nt⟩ := exists_tree_walk_to_one P i hY (D.yc_mem c) hB
      have hB1 : smulF P i hB 1 = smulF P i q' 1 := by
        rw [smulF_one, smulF_one]
        congr 1
        change (q.p * P.act q.g 1) * P.act (q.g * γ) (D.hc c).p =
          q.p * P.act q.g (P.act γ (D.hc c).p)
        rw [act_one, mul_one, P.mul_act]
      refine ⟨L₁ ++ [midStep] ++ L₃, ?_, ?_⟩
      · rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← mul_assoc, ← mul_assoc,
          hL₁_end, hmid_end, hB_dst, hL₃_end, hB1]
      · rw [nonTreeSteps_append, nonTreeSteps_append, hL₁_nt, List.nil_append,
          hL₁_end, hmid_nt, ← FreeGroup.mul_mk, ← mul_assoc, hL₁_end, hmid_end, hB_dst, hL₃_nt,
          List.append_nil]
        rfl
  have hfold : ∀ (W : List ((G × D.E) × Bool)) (q : SD P),
      ∃ L : List (Gen P × Bool),
        smulF P i q 1 * FreeGroup.mk L =
          smulF P i (q * ⟨ψF (FreeGroup.mk W), 1⟩) 1 ∧
        nonTreeSteps P i Y (smulF P i q 1) L = buildWalk P D q W := by
    intro W
    induction W with
    | nil =>
      intro q
      refine ⟨[], ?_, rfl⟩
      have h1 : FreeGroup.mk ([] : List (Gen P × Bool)) = 1 := rfl
      have h2 : FreeGroup.mk ([] : List ((G × D.E) × Bool)) = 1 := rfl
      rw [h1, h2, hψF_one, mul_one]
      change smulF P i q 1 = smulF P i (q * 1) 1
      rw [mul_one]
    | cons x rest ih =>
      intro q
      obtain ⟨L₁, hL₁_end, hL₁_nt⟩ := hsingle q x
      obtain ⟨L₂, hL₂_end, hL₂_nt⟩ := ih (q * stepSD P D x)
      refine ⟨L₁ ++ L₂, ?_, ?_⟩
      · rw [← FreeGroup.mul_mk, ← mul_assoc, hL₁_end, hL₂_end]
        have hsd_mul : q * stepSD P D x * ⟨ψF (FreeGroup.mk rest), 1⟩ =
            q * ⟨ψF (FreeGroup.mk (x :: rest)), 1⟩ := by
          rw [mul_assoc]
          congr 1
          have hx_eval : stepSD P D x = ⟨ψF (FreeGroup.mk [x]), 1⟩ := by
            rcases x with ⟨⟨γ, c⟩, ε⟩
            cases ε
            · apply SD.ext
              · change (P.act γ (D.hc c).p)⁻¹ = ψF (FreeGroup.of (γ, c))⁻¹
                rw [hψF_inv]
                congr 1
                exact (freeLift_of P (fun c => (D.hc c).p) γ c).symm
              · rfl
            · apply SD.ext
              · change P.act γ (D.hc c).p = ψF (FreeGroup.of (γ, c))
                exact (freeLift_of P (fun c => (D.hc c).p) γ c).symm
              · rfl
          rw [hx_eval]
          apply SD.ext
          · change ψF (FreeGroup.mk [x]) * P.act 1 (ψF (FreeGroup.mk rest)) =
              ψF (FreeGroup.mk (x :: rest))
            rw [P.one_act, ← hψF_mul, FreeGroup.mul_mk]
            rfl
          · change (1 : G) * 1 = 1
            exact mul_one 1
        rw [hsd_mul]
      · rw [nonTreeSteps_append, hL₁_nt, hL₁_end, hL₂_nt]
        rfl
  have hnoAdj : ∀ (W : List ((G × D.E) × Bool)) (q : SD P),
      q.g = 1 → FreeGroup.IsReduced W → NoAdjInv P (buildWalk P D q W) := by
    intro W
    induction W with
    | nil => intro _ _ _; trivial
    | cons x rest ih =>
      intro q hqg hred
      cases rest with
      | nil => trivial
      | cons y tail =>
        rw [FreeGroup.isReduced_cons_cons] at hred
        have hq'g : (q * stepSD P D x).g = 1 := by
          change q.g * (stepSD P D x).g = 1
          have hxg : (stepSD P D x).g = 1 := by
            rcases x with ⟨⟨γ, c⟩, ε⟩
            cases ε <;> rfl
          rw [hqg, hxg, mul_one]
        refine ⟨?_, ih (q * stepSD P D x) hq'g hred.2⟩
        rintro ⟨hEdge, hDir⟩
        rcases x with ⟨⟨γ₁, c₁⟩, ε₁⟩
        rcases y with ⟨⟨γ₂, c₂⟩, ε₂⟩
        cases ε₁ <;> cases ε₂
        · simp [stepNonTree] at hDir
        · simp only [stepNonTree, Bool.false_eq_true, ↓reduceIte] at hEdge
          have hc_eq : c₁ = c₂ := D.rep_inj (k := (q * stepSD P D ((γ₁, c₁), false) * ⟨1, γ₂⟩)⁻¹ *
            (q * stepSD P D ((γ₁, c₁), false) * ⟨1, γ₁⟩)) (by
              rw [mul_smulE, hEdge, ← mul_smulE, inv_mul_cancel, one_smulE])
          subst hc_eq
          have hsd_eq := smulE_inj_in_H P i r hri hEdge
          have hγ_eq : γ₁ = γ₂ := by
            have hg_eq := congrArg SD.g hsd_eq
            change (q * stepSD P D ((γ₁, c₁), false)).g * γ₁ =
              (q * stepSD P D ((γ₁, c₁), false)).g * γ₂ at hg_eq
            exact mul_left_cancel hg_eq
          have hcontra := hred.1 (Prod.ext hγ_eq rfl)
          simp at hcontra
        · simp only [stepNonTree, ↓reduceIte, Bool.false_eq_true] at hEdge
          have hc_eq : c₁ = c₂ := D.rep_inj
            (k := (q * stepSD P D ((γ₁, c₁), true) * stepSD P D ((γ₂, c₂), false) * ⟨1, γ₂⟩)⁻¹ *
              (q * ⟨1, γ₁⟩)) (by
              rw [mul_smulE, hEdge, ← mul_smulE, inv_mul_cancel, one_smulE])
          subst hc_eq
          have hsd_eq := smulE_inj_in_H P i r hri hEdge
          have hγ_eq : γ₁ = γ₂ := by
            have hg_eq := congrArg SD.g hsd_eq
            have hqg2 : (q * stepSD P D ((γ₁, c₁), true) * stepSD P D ((γ₂, c₁), false)).g = 1 := by
              change q.g * 1 * 1 = 1
              rw [hqg, mul_one, mul_one]
            change q.g * γ₁ =
              (q * stepSD P D ((γ₁, c₁), true) * stepSD P D ((γ₂, c₁), false)).g * γ₂ at hg_eq
            rw [hqg, hqg2, one_mul, one_mul] at hg_eq
            exact hg_eq
          have hcontra := hred.1 (Prod.ext hγ_eq rfl)
          simp at hcontra
        · simp [stepNonTree] at hDir
  obtain ⟨L, hL_end, hL_nt⟩ := hfold (FreeGroup.toWord w) 1
  have hmkL : FreeGroup.mk L = 1 := by
    rw [one_smulF, one_mul, one_mul, FreeGroup.mk_toWord, hw1, smulF_one, emb_one] at hL_end
    exact hL_end
  have hno : NoAdjInv P (nonTreeSteps P i Y (smulF P i 1 1) L) := by
    rw [hL_nt]
    exact hnoAdj (FreeGroup.toWord w) 1 rfl FreeGroup.isReduced_toWord
  have hne : nonTreeSteps P i Y (smulF P i 1 1) L ≠ [] := by
    rw [hL_nt]
    cases htw : FreeGroup.toWord w with
    | nil => exact absurd (FreeGroup.toWord_eq_nil_iff.mp htw) hw_ne
    | cons x rest => simp [buildWalk]
  exact mk_ne_one_of_nonTreeSteps P i Y (smulF P i 1 1) hno hne hmkL

/-! ### Main theorem: every projective `G`-group is a free `G`-group -/

private lemma isFree_of_isProjective (hP : IsProjectiveGGroup P) : IsFreeGGroup P := by
  classical
  let r : GGroupHom (freeGGroup G P.carrier) P := freeLift P id
  have hr_surj : Function.Surjective r.toFun := fun x =>
    ⟨FreeGroup.of (1, x), by rw [freeLift_of, id, P.one_act]⟩
  obtain ⟨i, hri⟩ := hP (freeGGroup G P.carrier) P r hr_surj (homId P)
  obtain ⟨Y, hY, hmax⟩ := exists_maximal_transversal P i
  have horbit := orbit_Y_eq_univ P i hY hmax
  let NonTree := { e : Edge P // ¬ IsTreeEdge P i Y e }
  let nonTreeSetoid : Setoid NonTree :=
    { r := fun e₁ e₂ => ∃ h : SD P, smulE P i h e₁.1 = e₂.1
      iseqv :=
        { refl := fun e => ⟨1, one_smulE P i e.1⟩
          symm := fun ⟨h, hh⟩ => ⟨h⁻¹, by rw [← hh, ← mul_smulE, inv_mul_cancel, one_smulE]⟩
          trans := fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ =>
            ⟨h₂ * h₁, by rw [mul_smulE, hh₁, hh₂]⟩ } }
  let E : Type := Quotient nonTreeSetoid
  have hex_rep : ∀ c : E, ∃ e : NonTree, Quotient.mk nonTreeSetoid e = c ∧ Edge.src P e.1 ∈ Y := by
    intro c
    obtain ⟨e₀, rfl⟩ := Quotient.exists_rep c
    obtain ⟨h, y, hyY, hhy⟩ := horbit (Edge.src P e₀.1)
    let e₁ : Edge P := smulE P i h⁻¹ e₀.1
    have he₁_nt : ¬ IsTreeEdge P i Y e₁ := by
      rw [isTreeEdge_smulE]
      exact e₀.2
    refine ⟨⟨e₁, he₁_nt⟩, Quotient.sound ⟨h, by simp [e₁, ← mul_smulE, one_smulE]⟩, ?_⟩
    rw [smulE_src, ← hhy, smulF_inv_smulF]
    exact hyY
  choose rep hrep_mk hrep_src using hex_rep
  have hex_dst : ∀ c : E, ∃ h : SD P, ∃ y : F P, y ∈ Y ∧ smulF P i h y = Edge.dst P (rep c).1 :=
    fun c => horbit (Edge.dst P (rep c).1)
  choose hc yc hyc_Y hhc using hex_dst
  let D : OrbitData P i Y :=
    { E := E
      rep := rep
      rep_src := hrep_src
      rep_orbit := fun e he => by
        let c : E := Quotient.mk nonTreeSetoid ⟨e, he⟩
        obtain ⟨k, hk⟩ := Quotient.exact (hrep_mk c)
        exact ⟨c, k, hk⟩
      rep_inj := fun {c₁ c₂ k} hk => by
        rw [← hrep_mk c₁, ← hrep_mk c₂]
        exact Quotient.sound ⟨k, hk⟩
      hc := hc
      yc := yc
      yc_mem := hyc_Y
      hc_dst := hhc }
  let ψ : GGroupHom (freeGGroup G D.E) P := freeLift P (fun c => (D.hc c).p)
  have hψ_surj : Function.Surjective ψ.toFun := psi_surjective P i r hri hY D
  have hψ_inj : Function.Injective ψ.toFun := psi_injective P i r hri hY D
  let equiv : Equiv (freeGGroup G D.E).carrier P.carrier :=
    Equiv.ofBijective ψ.toFun ⟨hψ_inj, hψ_surj⟩
  let invHom : GGroupHom P (freeGGroup G D.E) :=
    { toFun := equiv.symm
      map_mul' := fun x y => by
        apply hψ_inj
        rw [ψ.map_mul']
        change equiv (equiv.symm (x * y)) = equiv (equiv.symm x) * equiv (equiv.symm y)
        simp
      map_act' := fun g x => by
        apply hψ_inj
        rw [ψ.map_act']
        change equiv (equiv.symm (P.act g x)) = P.act g (equiv (equiv.symm x))
        simp }
  refine ⟨D.E, ⟨⟨invHom, ψ, ?_, ?_⟩⟩⟩
  · intro x
    exact equiv.apply_symm_apply x
  · intro y
    exact equiv.symm_apply_apply y

end ProjectiveImpliesFree

end OMA.S_mo_313927_Proof

theorem OMA.solution : type_of% @OMA.S_mo_313927.main := by
  refine ⟨?_, ?_⟩
  · intro G _ P
    exact ⟨OMA.S_mo_313927_Proof.isFree_of_isProjective P,
      OMA.S_mo_313927_Proof.isProjective_of_isFree⟩
  · intro G _
    refine ⟨OMA.S_mo_313927_Proof.freeGGroup_isProjective Unit, ?_⟩
    exact ⟨⟨1, FreeGroup.of ((1 : G), ()), FreeGroup.one_ne_of ((1 : G), ())⟩⟩
