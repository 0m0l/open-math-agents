import OMAStatements.S_mo_456482

/-! Own proof of mo-456482 (lane D122). Part 1: a full faithful right adjoint preserves monos and
reflects colimits, so subfunctors of accessible functors into E become subfunctors into B.
Part 2: monos in PSh(C) are pointwise injective (Yoneda elements); colimits in PSh(C) are pointwise
(comparison with the step-relation quotient presheaf); the evaluation subfunctors give one level
per object, bounded by the finite object list or by Collection. Part 3: for a finitary site the
pointwise directed colimit of sheaves is a sheaf (finitely many arrows and compatibility pairs
reach a common stage through the eventual-equality setoid), so the sheaf inclusion preserves
directed colimits and Part 1 applies. Part 4: fullness transports rigid families. Part 5: one
object, every sieve covering; sheaves are the singleton presheaves, Bool is not a sheaf. -/

namespace OMA.S_mo_456482.Proof
open OMA.S_mo_456482

def fcomp {A B C : Cat.{1}} (G : Functor B C) (F : Functor A B) : Functor A C where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]

/-- a `μ`-directed preorder is `κ`-directed for `κ ≤ μ` -/
def dpDown {R : RegSystem} {κ μ : R.Level} (h : R.le κ μ) (P : DirectedPoset R μ) :
    DirectedPoset R κ where
  P := P.P
  le := P.le
  refl := P.refl
  trans := P.trans
  directed I hI f := P.directed I (R.le_small h I hI) f

theorem pres_mono {R : RegSystem} {κ μ : R.Level} (h : R.le κ μ) {A B : Cat.{1}} {F : Functor A B}
    (hF : PreservesDirectedColimits R κ F) : PreservesDirectedColimits R μ F :=
  fun P D L c hc => hF (dpDown h P) D L c hc

theorem pres_comp {R : RegSystem} {κ : R.Level} {A B C : Cat.{1}} {G : Functor B C} {F : Functor A B}
    (hG : PreservesDirectedColimits R κ G) (hF : PreservesDirectedColimits R κ F) :
    PreservesDirectedColimits R κ (fcomp G F) :=
  fun P D L c hc => hG P (mapDiagram F D) (F.obj L) (mapCocone F c) (hF P D L c hc)

theorem acc_comp {R : RegSystem} {A B C : Cat.{1}} {G : Functor B C} {F : Functor A B}
    (hG : IsAccessible R G) (hF : IsAccessible R F) : IsAccessible R (fcomp G F) := by
  obtain ⟨κ₁, h₁⟩ := hG
  obtain ⟨κ₂, h₂⟩ := hF
  obtain ⟨ν, l₁, l₂⟩ := R.upper κ₁ κ₂
  exact ⟨ν, pres_comp (pres_mono l₁ h₁) (pres_mono l₂ h₂)⟩

/-- full faithful functors reflect colimits -/
theorem reflect_colim {E B : Cat.{1}} (G : Functor E B) (hfull : IsFull G) (hfaith : IsFaithful G)
    {P : Type 0} {le : P → P → Prop} {D : Diagram le E} {L : E.Obj} (c : Cocone D L)
    (hc : IsColimit (mapCocone G c)) : IsColimit c := by
  intro Z c'
  obtain ⟨u, hu, huniq⟩ := hc (G.obj Z) (mapCocone G c')
  obtain ⟨u₀, hu₀⟩ := hfull u
  refine ⟨u₀, fun p => hfaith _ _ ?_, fun u' hu' => hfaith _ _ ?_⟩
  · rw [G.map_comp, hu₀]; exact hu p
  · rw [hu₀]
    refine huniq (G.map u') (fun p => ?_)
    show B.comp (G.map u') (G.map (c.leg p)) = G.map (c'.leg p)
    rw [← G.map_comp, hu' p]

theorem radj_mono {C D : Cat.{1}} {L : Functor C D} {R : Functor D C} (adj : Adjunction L R)
    {X Y : D.Obj} (m : D.Hom X Y) (hm : IsMono D m) : IsMono C (R.map m) := by
  intro W u v h
  have e : ∀ w : C.Hom W (R.obj X), C.comp (R.map m) w = adj.toRight (D.comp m (adj.toLeft w)) := by
    intro w; rw [adj.nat_right, adj.right_inv]
  rw [e u, e v] at h
  have h2 := congrArg adj.toLeft h
  rw [adj.left_inv, adj.left_inv] at h2
  have h3 := hm _ _ h2
  rw [← adj.right_inv u, ← adj.right_inv v, h3]

theorem part1 (R : RegSystem) (E B : Cat.{1}) (S : ReflectiveSubcat E B)
    (hacc : IsAccessible R S.incl) (hB : VP_Sub R B) : VP_Sub R E := by
  intro A F hF Sf
  let SB : Subfunctor (fcomp S.incl F) :=
    { functor := fcomp S.incl Sf.functor
      incl := { app := fun X => S.incl.map (Sf.incl.app X)
                naturality := fun {X Y} f => by
                  show B.comp (S.incl.map (F.map f)) (S.incl.map (Sf.incl.app X)) =
                    B.comp (S.incl.map (Sf.incl.app Y)) (S.incl.map (Sf.functor.map f))
                  rw [← S.incl.map_comp, ← S.incl.map_comp, Sf.incl.naturality] }
      mono := fun X => radj_mono S.adj _ (Sf.mono X) }
  obtain ⟨lv, hlv⟩ := hB A (fcomp S.incl F) (acc_comp hacc hF) SB
  exact ⟨lv, fun P D L c hc => reflect_colim S.incl S.full S.faithful _ (hlv P D L c hc)⟩

theorem part4 (E B : Cat.{1}) (i : Functor E B) (I : Type 1) (hfull : IsFull i)
    (hB : VP_Rig_For B I) : VP_Rig_For E I := by
  intro X hX
  apply hB (fun j => i.obj (X j))
  intro a b hab g
  obtain ⟨f, _⟩ := hfull g
  exact hX a b hab f

end OMA.S_mo_456482.Proof

namespace OMA.S_mo_456482.Proof
open OMA.S_mo_456482

section PSh
variable {C : Cat.{0}}

theorem psh_ext {P Q : Presheaf C} {α β : PShHom P Q} (h : ∀ X x, α.app X x = β.app X x) :
    α = β := by
  cases α with | mk a na => cases β with | mk b nb =>
    have : a = b := funext fun X => funext fun x => h X x
    subst this; rfl

def yon (c : C.Obj) : Presheaf C where
  obj d := C.Hom d c
  map f g := C.comp g f
  map_id _ g := C.comp_id g
  map_comp g f z := (C.assoc z g f).symm

def yel (P : Presheaf C) (c : C.Obj) (x : P.obj c) : PShHom (yon c) P where
  app _ f := P.map f x
  naturality f y := (P.map_comp y f x).symm

theorem mono_iff {P Q : Presheaf C} (α : PShHom P Q) :
    IsMono (PShCat C) α ↔ ∀ c : C.Obj, IsMono SetCat (α.app c) := by
  constructor
  · intro hα c W u v huv
    funext w
    have e : (PShCat C).comp α (yel P c (u w)) = (PShCat C).comp α (yel P c (v w)) := by
      apply psh_ext
      intro d f
      exact (α.naturality f (u w)).symm.trans ((congrArg (Q.map f) (congrFun huv w)).trans
        (α.naturality f (v w)))
    have e2 := congrArg (fun γ : PShHom (yon c) P => γ.app c (C.id c)) (hα _ _ e)
    simp only [yel, P.map_id] at e2
    exact e2
  · intro h W u v huv
    apply psh_ext
    intro X x
    have := h X (W := PUnit) (fun _ => u.app X x) (fun _ => v.app X x)
      (funext fun _ => congrArg (fun γ : PShHom W Q => γ.app X x) huv)
    exact congrFun this PUnit.unit

def evF (x : C.Obj) : Functor (PShCat C) SetCat where
  obj P := P.obj x
  map α := α.app x
  map_id _ := rfl
  map_comp _ _ := rfl

variable {P : Type 0} {le : P → P → Prop}

def stepRel (D : Diagram le (PShCat C)) (x : C.Obj) (a b : Σ p : P, (D.obj p).obj x) : Prop :=
  ∃ h : le a.1 b.1, (D.map h).app x a.2 = b.2

def qPsh (D : Diagram le (PShCat C)) : Presheaf C where
  obj x := Quot (stepRel D x)
  map {X Y} f := Quot.lift (fun a => Quot.mk (stepRel D X) ⟨a.1, (D.obj a.1).map f a.2⟩)
    (fun a b ⟨h, e⟩ => Quot.sound ⟨h, by
      show (D.map h).app X ((D.obj a.1).map f a.2) = (D.obj b.1).map f b.2
      rw [← e]; exact ((D.map h).naturality f a.2).symm⟩)
  map_id X z := by
    induction z using Quot.ind with
    | mk a => exact congrArg (fun t => Quot.mk (stepRel D X) ⟨a.1, t⟩) ((D.obj a.1).map_id X a.2)
  map_comp {X Y Z} g f z := by
    induction z using Quot.ind with
    | mk a => exact congrArg (fun t => Quot.mk (stepRel D X) ⟨a.1, t⟩) ((D.obj a.1).map_comp g f a.2)

def qCo (D : Diagram le (PShCat C)) : Cocone D (qPsh D) where
  leg p := ⟨fun x a => Quot.mk (stepRel D x) ⟨p, a⟩, fun _ _ => rfl⟩
  comm {p _} h := psh_ext fun x a => (Quot.sound ⟨h, rfl⟩ : Quot.mk (stepRel D x) ⟨p, a⟩ = _).symm

def qDesc (D : Diagram le (PShCat C)) {Z : Presheaf C} (c' : Cocone D Z) : PShHom (qPsh D) Z where
  app x := Quot.lift (fun a => (c'.leg a.1).app x a.2) (fun a b ⟨h, e⟩ => by
    show (c'.leg a.1).app x a.2 = (c'.leg b.1).app x b.2
    rw [← e]
    exact (congrArg (fun γ : PShHom _ _ => γ.app x a.2) (c'.comm h)).symm)
  naturality {X Y} f z := by
    induction z using Quot.ind with
    | mk a => exact (c'.leg a.1).naturality f a.2

/-- colimits in `PSh(C)` are computed pointwise -/
theorem ev_colim (D : Diagram le (PShCat C)) {L : Presheaf C} (c : Cocone D L) (hc : IsColimit c)
    (x : C.Obj) : IsColimit (mapCocone (evF x) c) := by
  obtain ⟨u, hu, _⟩ := hc (qPsh D) (qCo D)
  let v := qDesc D c
  have hvu : (PShCat C).comp v u = (PShCat C).id L := by
    obtain ⟨w, _, hw⟩ := hc L c
    have e1 := hw ((PShCat C).comp v u) (fun p => psh_ext fun X a => by
      have h1 : u.app X ((c.leg p).app X a) = Quot.mk _ ⟨p, a⟩ :=
        congrArg (fun γ : PShHom (D.obj p) (qPsh D) => γ.app X a) (hu p)
      exact (congrArg (v.app X) h1).trans rfl)
    have e2 := hw ((PShCat C).id L) (fun p => (PShCat C).id_comp _)
    rw [e1, e2]
  have hvu' : ∀ y : L.obj x, v.app x (u.app x y) = y := fun y =>
    congrArg (fun γ : PShHom L L => γ.app x y) hvu
  intro Z c'
  let lift : qPsh D |>.obj x → Z := Quot.lift (fun a => c'.leg a.1 a.2) (fun a b ⟨h, e⟩ => by
    show c'.leg a.1 a.2 = c'.leg b.1 b.2
    rw [← e]
    exact (congrFun (c'.comm h) a.2).symm)
  refine ⟨fun y => lift (u.app x y), fun p => funext fun a => ?_, fun w hw => funext fun y => ?_⟩
  · have h1 : u.app x ((c.leg p).app x a) = Quot.mk _ ⟨p, a⟩ :=
      congrArg (fun γ : PShHom (D.obj p) (qPsh D) => γ.app x a) (hu p)
    show lift (u.app x ((c.leg p).app x a)) = c'.leg p a
    exact (congrArg lift h1).trans rfl
  · have key : ∀ q, w (v.app x q) = lift q := by
      intro q
      induction q using Quot.ind with
      | mk a => exact congrFun (hw a.1) a.2
    exact (congrArg w (hvu' y)).symm.trans (key (u.app x y))

/-- pointwise colimits are colimits in `PSh(C)` -/
theorem colim_of_ev (D : Diagram le (PShCat C)) {L : Presheaf C} (c : Cocone D L)
    (h : ∀ x, IsColimit (mapCocone (evF x) c)) : IsColimit c := by
  intro (Z : Presheaf C) c'
  have hx : ∀ x, ∃ u : L.obj x → Z.obj x, (∀ p a, u ((c.leg p).app x a) = (c'.leg p).app x a) ∧
      ∀ u' : L.obj x → Z.obj x, (∀ p a, u' ((c.leg p).app x a) = (c'.leg p).app x a) → u' = u := by
    intro x
    obtain ⟨u, hu, hu'⟩ := h x (Z.obj x) (mapCocone (evF x) c')
    exact ⟨u, fun p a => congrFun (hu p) a, fun u' h' => hu' u' (fun p => funext (h' p))⟩
  let u : ∀ x, L.obj x → Z.obj x := fun x => Classical.choose (hx x)
  have hu : ∀ x p a, u x ((c.leg p).app x a) = (c'.leg p).app x a :=
    fun x => (Classical.choose_spec (hx x)).1
  have huniq := fun x => (Classical.choose_spec (hx x)).2
  refine ⟨⟨u, fun {X Y} f y => ?_⟩, fun p => psh_ext fun x a => hu x p a, fun w hw => ?_⟩
  · -- naturality via uniqueness at Y
    let cY : Cocone (mapDiagram (evF Y) D) (Z.obj X) :=
      { leg := fun p a => Z.map f ((c'.leg p).app Y a)
        comm := fun {p q} h => funext fun a => by
          show Z.map f ((c'.leg q).app Y ((D.map h).app Y a)) = Z.map f ((c'.leg p).app Y a)
          rw [← congrArg (fun γ : PShHom _ _ => γ.app Y a) (c'.comm h)]; rfl }
    obtain ⟨d, _, hd⟩ := h Y (Z.obj X) cY
    have e1 := hd (fun y => Z.map f (u Y y)) (fun p => funext fun a => by
      show Z.map f (u Y ((c.leg p).app Y a)) = Z.map f ((c'.leg p).app Y a)
      exact congrArg (Z.map f) (hu Y p a))
    have e2 := hd (fun y => u X (L.map f y)) (fun p => funext fun a => by
      show u X (L.map f ((c.leg p).app Y a)) = Z.map f ((c'.leg p).app Y a)
      exact (congrArg (u X) ((c.leg p).naturality f a)).trans
        ((hu X p _).trans ((c'.leg p).naturality f a).symm))
    exact congrFun (e1.trans e2.symm) y
  · apply psh_ext
    intro x y
    have := huniq x (w.app x) (fun p a => congrArg (fun γ : PShHom _ _ => γ.app x a) (hw p))
    exact congrFun this y

end PSh

end OMA.S_mo_456482.Proof

namespace OMA.S_mo_456482.Proof
open OMA.S_mo_456482

theorem vp_psh_gen (R : RegSystem) (C : Cat.{0})
    (bound : R.Level → ∀ (Q : C.Obj → R.Level → Prop), (∀ x, ∃ κ, Q x κ) →
      ∃ μ, ∀ x, ∃ κ, Q x κ ∧ R.le κ μ)
    (hS : VP_Sub R SetCat) : VP_Sub R (PShCat C) := by
  intro A F hF Sf
  have evPres : ∀ x κ, PreservesDirectedColimits R κ (evF (C := C) x) :=
    fun x _ _ D _ c hc => ev_colim D c hc x
  obtain ⟨κ₀, hκ₀⟩ := hF
  have hx : ∀ x, ∃ κ, PreservesDirectedColimits R κ (fcomp (evF x) Sf.functor) := fun x => by
    let Sx : Subfunctor (fcomp (evF x) F) :=
      { functor := fcomp (evF x) Sf.functor
        incl := { app := fun X => PShHom.app (Sf.incl.app X) x
                  naturality := fun f => congrArg (fun γ : PShHom _ _ => γ.app x)
                    (Sf.incl.naturality f) }
        mono := fun X => (mono_iff _).1 (Sf.mono X) x }
    exact hS A (fcomp (evF x) F) ⟨κ₀, pres_comp (evPres x κ₀) hκ₀⟩ Sx
  obtain ⟨μ, hμ⟩ := bound κ₀ _ hx
  refine ⟨μ, fun P D L c hc => colim_of_ev _ _ (fun x => ?_)⟩
  obtain ⟨κ, hκ, hle⟩ := hμ x
  exact pres_mono hle hκ P D L c hc

theorem bound_fin (R : RegSystem) (C : Cat.{0}) (hfin : HasFiniteObjects C) (κ₀ : R.Level)
    (Q : C.Obj → R.Level → Prop) (hQ : ∀ x, ∃ κ, Q x κ) :
    ∃ μ, ∀ x, ∃ κ, Q x κ ∧ R.le κ μ := by
  obtain ⟨objs, hobjs⟩ := hfin
  have key : ∀ l : List C.Obj, ∃ μ, ∀ x ∈ l, ∃ κ, Q x κ ∧ R.le κ μ := by
    intro l
    induction l with
    | nil => exact ⟨κ₀, fun x hx => nomatch hx⟩
    | cons y l ih =>
      obtain ⟨μ, hμ⟩ := ih
      obtain ⟨κ, hκ⟩ := hQ y
      obtain ⟨ν, h1, h2⟩ := R.upper μ κ
      refine ⟨ν, fun x hx => ?_⟩
      cases hx with
      | head => exact ⟨κ, hκ, h2⟩
      | tail _ hx =>
        obtain ⟨κ', h', hle⟩ := hμ x hx
        exact ⟨κ', h', R.le_trans hle h1⟩
  obtain ⟨μ, hμ⟩ := key objs
  exact ⟨μ, fun x => hμ x (hobjs x)⟩

theorem part2b (R : RegSystem) (C : Cat.{0}) (hfin : HasFiniteObjects C)
    (hS : VP_Sub R SetCat) : VP_Sub R (PShCat C) :=
  vp_psh_gen R C (bound_fin R C hfin) hS

theorem part2c (R : RegSystem) (C : Cat.{0}) (hcol : HasCollection R)
    (hS : VP_Sub R SetCat) : VP_Sub R (PShCat C) :=
  vp_psh_gen R C (fun _ Q hQ => hcol C.Obj Q hQ) hS

end OMA.S_mo_456482.Proof

namespace OMA.S_mo_456482.Proof
open OMA.S_mo_456482

section Sh
variable {R : RegSystem} {κ : R.Level} (hκ : IsFinitaryLevel R κ) (P : DirectedPoset R κ)

include hκ in
theorem ub2 (p q : P.P) : ∃ r, P.le p r ∧ P.le q r := by
  obtain ⟨u, hu⟩ := P.directed (Fin 2) (hκ 2) (fun i => if i.val = 0 then p else q)
  exact ⟨u, hu ⟨0, by decide⟩, hu ⟨1, by decide⟩⟩

include hκ in
theorem ub_list {α : Type} (l : List α) (g : α → P.P) : ∃ u, ∀ a ∈ l, P.le (g a) u := by
  induction l with
  | nil =>
    obtain ⟨u, _⟩ := P.directed (Fin 0) (hκ 0) (fun i => i.elim0)
    exact ⟨u, fun a ha => nomatch ha⟩
  | cons b l ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨r, h1, h2⟩ := ub2 hκ P (g b) u
    refine ⟨r, fun a ha => ?_⟩
    cases ha with
    | head => exact h1
    | tail _ ha => exact P.trans (hu a ha) h2

variable {C : Cat.{0}} (DD : Diagram P.le (PShCat C))

def push {p r : P.P} (h : P.le p r) {x : C.Obj} (a : (DD.obj p).obj x) : (DD.obj r).obj x :=
  PShHom.app (DD.map h) x a

theorem push_trans {p q r : P.P} (h₁ : P.le p q) (h₂ : P.le q r) {x : C.Obj} (a : (DD.obj p).obj x) :
    push P DD h₂ (push P DD h₁ a) = push P DD (P.trans h₁ h₂) a :=
  congrArg (fun γ : PShHom _ _ => γ.app x a) (DD.map_trans h₁ h₂ (P.trans h₁ h₂))

theorem push_refl {p : P.P} (h : P.le p p) {x : C.Obj} (a : (DD.obj p).obj x) :
    push P DD h a = a :=
  congrArg (fun γ : PShHom _ _ => γ.app x a) (DD.map_refl p h)

theorem push_map {p r : P.P} (h : P.le p r) {x y : C.Obj} (f : C.Hom x y) (a : (DD.obj p).obj y) :
    (DD.obj r).map f (push P DD h a) = push P DD h ((DD.obj p).map f a) :=
  (DD.map h).naturality f a

theorem mk_push {p r : P.P} (h : P.le p r) {x : C.Obj} (a : (DD.obj p).obj x) :
    (Quot.mk (stepRel DD x) ⟨r, push P DD h a⟩ : (qPsh DD).obj x) = Quot.mk _ ⟨p, a⟩ :=
  (Quot.sound ⟨h, rfl⟩).symm

def evRel (x : C.Obj) (a b : Σ p : P.P, (DD.obj p).obj x) : Prop :=
  ∃ (r : P.P) (h₁ : P.le a.1 r) (h₂ : P.le b.1 r), push P DD h₁ a.2 = push P DD h₂ b.2

theorem push_up {p q r s : P.P} (h₁ : P.le p r) (h₂ : P.le q r) (h₃ : P.le r s) {x : C.Obj}
    {a : (DD.obj p).obj x} {b : (DD.obj q).obj x} (e : push P DD h₁ a = push P DD h₂ b) :
    push P DD (P.trans h₁ h₃) a = push P DD (P.trans h₂ h₃) b := by
  rw [← push_trans P DD h₁ h₃, ← push_trans P DD h₂ h₃, e]

def evSet (x : C.Obj) : Setoid (Σ p : P.P, (DD.obj p).obj x) where
  r := evRel P DD x
  iseqv := {
    refl := fun a => ⟨a.1, P.refl _, P.refl _, rfl⟩
    symm := fun ⟨r, h₁, h₂, e⟩ => ⟨r, h₂, h₁, e.symm⟩
    trans := fun {a b c} ⟨r, h₁, h₂, e⟩ ⟨s, h₃, h₄, e'⟩ => by
      obtain ⟨t, hrt, hst⟩ := ub2 hκ P r s
      refine ⟨t, P.trans h₁ hrt, P.trans h₄ hst, ?_⟩
      have e1 := push_up P DD h₁ h₂ hrt e
      have e2 := push_up P DD h₃ h₄ hst e'
      have e3 : push P DD (P.trans h₂ hrt) b.2 = push P DD (P.trans h₃ hst) b.2 := rfl
      exact e1.trans (e3.trans e2) }

include hκ in
theorem ev_exact {x : C.Obj} {a b : Σ p : P.P, (DD.obj p).obj x}
    (e : (Quot.mk (stepRel DD x) a : (qPsh DD).obj x) = Quot.mk _ b) : evRel P DD x a b := by
  let F : Quot (stepRel DD x) → Quotient (evSet hκ P DD x) :=
    Quot.lift (fun a => Quotient.mk (evSet hκ P DD x) a) (fun a b ⟨h, e⟩ =>
      Quotient.sound ⟨b.1, h, P.refl _, by rw [push_refl]; exact e⟩)
  exact Quotient.exact (congrArg F e)

end Sh

end OMA.S_mo_456482.Proof

namespace OMA.S_mo_456482.Proof
open OMA.S_mo_456482

section Sh2
variable {R : RegSystem} {κ : R.Level} (hκ : IsFinitaryLevel R κ) (P : DirectedPoset R κ)
  {C : Cat.{0}} {J : GrothendieckTopology C} (hJ : IsFinitarySite J)
  (DD : Diagram P.le (PShCat C)) (hsh : ∀ p, IsSheaf J (DD.obj p))

include hκ hJ hsh in
theorem q_sheaf : IsSheaf J (qPsh DD) := by
  intro c0 S hS x
  obtain ⟨⟨arrows, harr⟩, ⟨pairs, hpairs⟩⟩ := hJ c0 S hS
  -- representatives
  have hex : ∀ {d : C.Obj} (f : C.Hom d c0) (hf : S.mem f),
      ∃ a : Σ p : P.P, (DD.obj p).obj d, Quot.mk (stepRel DD d) a = x.elem f hf :=
    fun f hf => Quot.exists_rep (x.elem f hf)
  let rep : ∀ {d : C.Obj} (f : C.Hom d c0) (hf : S.mem f), Σ p : P.P, (DD.obj p).obj d :=
    fun f hf => Classical.choose (hex f hf)
  have hrep : ∀ {d : C.Obj} (f : C.Hom d c0) (hf : S.mem f),
      (Quot.mk (stepRel DD d) (rep f hf) : (qPsh DD).obj d) = x.elem f hf :=
    fun f hf => Classical.choose_spec (hex f hf)
  obtain ⟨r1, hr1⟩ := ub_list hκ P arrows (fun t => (rep t.2.1 t.2.2).1)
  have hle1 : ∀ {d : C.Obj} (f : C.Hom d c0) (hf : S.mem f), P.le (rep f hf).1 r1 :=
    fun f hf => hr1 _ (harr f hf)
  let y : ∀ {d : C.Obj} (f : C.Hom d c0) (hf : S.mem f), (DD.obj r1).obj d :=
    fun f hf => push P DD (hle1 f hf) (rep f hf).2
  have hy : ∀ {d : C.Obj} (f : C.Hom d c0) (hf : S.mem f),
      (Quot.mk (stepRel DD d) ⟨r1, y f hf⟩ : (qPsh DD).obj d) = x.elem f hf :=
    fun f hf => (mk_push P DD (hle1 f hf) (rep f hf).2).trans (hrep f hf)
  -- compatibility holds eventually
  have hpair : ∀ {d e : C.Obj} (f : C.Hom d c0) (hf : S.mem f) (g : C.Hom e d),
      evRel P DD e ⟨r1, (DD.obj r1).map g (y f hf)⟩ ⟨r1, y (C.comp f g) (S.precomp g hf)⟩ := by
    intro d e f hf g
    apply ev_exact hκ P DD
    show (qPsh DD).map g (Quot.mk (stepRel DD d) ⟨r1, y f hf⟩) = _
    rw [hy, x.compat, hy]
  let st : (Σ d : C.Obj, Σ e : C.Obj, { f : C.Hom d c0 // S.mem f } × C.Hom e d) → P.P :=
    fun t => Classical.choose (hpair t.2.2.1.1 t.2.2.1.2 t.2.2.2)
  obtain ⟨r2', hr2'⟩ := ub_list hκ P pairs st
  obtain ⟨r2, h12, h22⟩ := ub2 hκ P r1 r2'
  let z : ∀ {d : C.Obj} (f : C.Hom d c0) (hf : S.mem f), (DD.obj r2).obj d :=
    fun f hf => push P DD h12 (y f hf)
  have zcompat : ∀ {d e : C.Obj} (f : C.Hom d c0) (hf : S.mem f) (g : C.Hom e d),
      (DD.obj r2).map g (z f hf) = z (C.comp f g) (S.precomp g hf) := by
    intro d e f hf g
    obtain ⟨h₁, h₂, eq⟩ := Classical.choose_spec (hpair f hf g)
    have hs : P.le (st ⟨d, e, ⟨f, hf⟩, g⟩) r2 := P.trans (hr2' _ (hpairs f hf g)) h22
    show (DD.obj r2).map g (push P DD h12 (y f hf)) = push P DD h12 (y (C.comp f g) (S.precomp g hf))
    rw [push_map]
    have := push_up P DD h₁ h₂ hs eq
    exact this
  let MF : MatchingFamily S (DD.obj r2) := ⟨fun f hf => z f hf, fun f hf g => zcompat f hf g⟩
  obtain ⟨s0, hs0, _⟩ := hsh r2 c0 S hS MF
  refine ⟨Quot.mk (stepRel DD c0) ⟨r2, s0⟩, fun f hf => ?_, fun a' ha' => ?_⟩
  · show (Quot.mk (stepRel DD _) ⟨r2, (DD.obj r2).map f s0⟩ : (qPsh DD).obj _) = x.elem f hf
    rw [hs0 f hf]
    exact (mk_push P DD h12 (y f hf)).trans (hy f hf)
  · obtain ⟨⟨p', s'⟩, rfl⟩ := Quot.exists_rep a'
    obtain ⟨r3, h', h3⟩ := ub2 hκ P p' r2
    let t' := push P DD h' s'
    let t := push P DD h3 s0
    have hall : ∀ {d : C.Obj} (f : C.Hom d c0) (hf : S.mem f),
        evRel P DD d ⟨r3, (DD.obj r3).map f t'⟩ ⟨r3, (DD.obj r3).map f t⟩ := by
      intro d f hf
      apply ev_exact hκ P DD
      have e1 : (Quot.mk (stepRel DD d) ⟨r3, (DD.obj r3).map f t'⟩ : (qPsh DD).obj d) =
          x.elem f hf := by
        show (Quot.mk (stepRel DD d) ⟨r3, (DD.obj r3).map f (push P DD h' s')⟩ : (qPsh DD).obj d) = _
        rw [push_map, mk_push]
        exact ha' f hf
      have e2 : (Quot.mk (stepRel DD d) ⟨r3, (DD.obj r3).map f t⟩ : (qPsh DD).obj d) =
          x.elem f hf := by
        show (Quot.mk (stepRel DD d) ⟨r3, (DD.obj r3).map f (push P DD h3 s0)⟩ : (qPsh DD).obj d) = _
        rw [push_map, mk_push, hs0 f hf]
        exact (mk_push P DD h12 (y f hf)).trans (hy f hf)
      exact e1.trans e2.symm
    let st2 : (Σ d : C.Obj, { f : C.Hom d c0 // S.mem f }) → P.P :=
      fun t => Classical.choose (hall t.2.1 t.2.2)
    obtain ⟨r4', hr4'⟩ := ub_list hκ P arrows st2
    obtain ⟨r4, h34, h44⟩ := ub2 hκ P r3 r4'
    let T' := push P DD h34 t'
    let T := push P DD h34 t
    have heq : ∀ {d : C.Obj} (f : C.Hom d c0) (hf : S.mem f),
        (DD.obj r4).map f T' = (DD.obj r4).map f T := by
      intro d f hf
      obtain ⟨h₁, h₂, eq⟩ := Classical.choose_spec (hall f hf)
      have hs : P.le (st2 ⟨d, ⟨f, hf⟩⟩) r4 := P.trans (hr4' _ (harr f hf)) h44
      exact (push_map P DD h34 f t').trans ((push_up P DD h₁ h₂ hs eq).trans
        (push_map P DD h34 f t).symm)
    let MF2 : MatchingFamily S (DD.obj r4) :=
      ⟨fun f _ => (DD.obj r4).map f T, fun f _ g => ((DD.obj r4).map_comp f g T).symm⟩
    obtain ⟨s4, _, hu4⟩ := hsh r4 c0 S hS MF2
    have eT' : T' = s4 := hu4 T' (fun f hf => heq f hf)
    have eT : T = s4 := hu4 T (fun _ _ => rfl)
    have m1 : (Quot.mk (stepRel DD c0) ⟨p', s'⟩ : (qPsh DD).obj c0) = Quot.mk _ ⟨r4, T'⟩ :=
      ((mk_push P DD h34 t').trans (mk_push P DD h' s')).symm
    have m2 : (Quot.mk (stepRel DD c0) ⟨r4, T⟩ : (qPsh DD).obj c0) = Quot.mk _ ⟨r2, s0⟩ :=
      (mk_push P DD h34 t).trans (mk_push P DD h3 s0)
    rw [m1, eT', ← eT, m2]

end Sh2

end OMA.S_mo_456482.Proof

namespace OMA.S_mo_456482.Proof
open OMA.S_mo_456482

theorem part3a (R : RegSystem) (κ : R.Level) (C : Cat.{0}) (J : GrothendieckTopology C)
    (hκ : IsFinitaryLevel R κ) (hJ : IsFinitarySite J) :
    PreservesDirectedColimits R κ (shIncl J) := by
  intro P D L c hc
  let DD := mapDiagram (shIncl J) D
  have hsh : ∀ p, IsSheaf J (DD.obj p) := fun p => (D.obj p).2
  let Q' : (ShCat J).Obj := ⟨qPsh DD, q_sheaf hκ P hJ DD hsh⟩
  let qc : Cocone D Q' := ⟨fun p => (qCo DD).leg p, fun h => (qCo DD).comm h⟩
  obtain ⟨u, hu, _⟩ := hc Q' qc
  let v : (ShCat J).Hom Q' L := qDesc DD (mapCocone (shIncl J) c)
  have hu' : ∀ p X a, PShHom.app u X (PShHom.app (c.leg p) X a) = Quot.mk (stepRel DD X) ⟨p, a⟩ :=
    fun p X a => congrArg (fun γ : PShHom _ _ => γ.app X a) (hu p)
  have hvu : ∀ X y, PShHom.app v X (PShHom.app u X y) = y := by
    obtain ⟨w0, _, hw0⟩ := hc L c
    have e1 := hw0 ((ShCat J).comp v u) (fun p => psh_ext fun X a =>
      (congrArg (PShHom.app v X) (hu' p X a)).trans rfl)
    have e2 := hw0 ((ShCat J).id L) (fun p => (ShCat J).id_comp _)
    intro X y
    exact congrArg (fun γ : PShHom _ _ => γ.app X y) (e1.trans e2.symm)
  intro (Z : Presheaf C) c''
  refine ⟨(PShCat C).comp (qDesc DD c'') u, fun p => psh_ext fun X a => ?_, fun w hw => ?_⟩
  · show (qDesc DD c'').app X (PShHom.app u X (PShHom.app (c.leg p) X a)) = _
    rw [hu' p X a]; rfl
  · apply psh_ext
    intro X y
    have key : ∀ q, PShHom.app w X (PShHom.app v X q) = (qDesc DD c'').app X q := by
      intro q
      induction q using Quot.ind with
      | mk a => exact congrArg (fun γ : PShHom _ _ => γ.app X a.2) (hw a.1)
    exact (congrArg (PShHom.app w X) (hvu X y)).symm.trans (key _)

theorem part3b (R : RegSystem) (κ : R.Level) (C : Cat.{0}) (J : GrothendieckTopology C)
    (a : Functor (PShCat C) (ShCat J)) (hκ : IsFinitaryLevel R κ) (hJ : IsFinitarySite J)
    (adj : Adjunction a (shIncl J)) (hfc : HasFiniteObjects C ∨ HasCollection R)
    (hS : VP_Sub R SetCat) : VP_Sub R (ShCat J) := by
  have hP : VP_Sub R (PShCat C) := by
    cases hfc with
    | inl h => exact part2b R C h hS
    | inr h => exact part2c R C h hS
  exact part1 R (ShCat J) (PShCat C)
    ⟨a, shIncl J, adj, fun g => ⟨g, rfl⟩, fun _ _ h => h⟩ ⟨κ, part3a R κ C J hκ hJ⟩ hP

/-! ## Part 5: one object, every sieve covers -/

def C1 : Cat.{0} where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def J1 : GrothendieckTopology C1 where
  covers _ _ := True
  max_covers _ := trivial
  stable _ _ _ := trivial
  trans _ _ _ _ := trivial

def R1 : RegSystem where
  Level := PUnit
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ := trivial
  Small _ _ := True
  le_small _ _ _ := trivial
  upper _ _ := ⟨PUnit.unit, trivial, trivial⟩

def emptySieve : Sieve C1 () where
  mem _ := False
  precomp _ h := h

def emptyMF (P : Presheaf C1) : MatchingFamily emptySieve P where
  elem _ hf := hf.elim
  compat _ hf _ := hf.elim

theorem sheaf_unique (Y : (ShCat J1).Obj) (x : Unit) (a b : Y.1.obj x) : a = b := by
  cases x
  obtain ⟨s, _, hs⟩ := Y.2 () emptySieve trivial (emptyMF Y.1)
  exact (hs a (fun _ hf => hf.elim)).trans (hs b (fun _ hf => hf.elim)).symm

theorem sheaf_elem (Y : (ShCat J1).Obj) (x : Unit) : Nonempty (Y.1.obj x) := by
  cases x
  obtain ⟨s, _, _⟩ := Y.2 () emptySieve trivial (emptyMF Y.1)
  exact ⟨s⟩

def termP : Presheaf C1 where
  obj _ := PUnit
  map _ x := x
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

theorem termP_sheaf : IsSheaf J1 termP :=
  fun _ _ _ _ => ⟨PUnit.unit, fun _ _ => rfl, fun _ _ => rfl⟩

def aF : Functor (PShCat C1) (ShCat J1) where
  obj _ := ⟨termP, termP_sheaf⟩
  map _ := ⟨fun _ _ => PUnit.unit, fun _ _ => rfl⟩
  map_id _ := psh_ext fun _ _ => rfl
  map_comp _ _ := psh_ext fun _ _ => rfl

noncomputable def toY (X : Presheaf C1) (Y : (ShCat J1).Obj) : PShHom X Y.1 where
  app x _ := Classical.choice (sheaf_elem Y x)
  naturality _ _ := sheaf_unique Y _ _ _

noncomputable def adj1 : Adjunction aF (shIncl J1) where
  toRight {X Y} _ := toY X Y
  toLeft {_ Y} _ := toY termP Y
  left_inv _ := psh_ext fun _ _ => sheaf_unique _ _ _ _
  right_inv _ := psh_ext fun _ _ => sheaf_unique _ _ _ _
  nat_right _ _ := psh_ext fun _ _ => sheaf_unique _ _ _ _
  nat_left _ _ := psh_ext fun _ _ => sheaf_unique _ _ _ _

theorem J1_finitary : IsFinitarySite J1 := by
  intro c S _
  cases c
  by_cases hm : S.mem (d := ()) ()
  · refine ⟨⟨[⟨(), ⟨(), hm⟩⟩], fun {d} f hf => ?_⟩, ⟨[⟨(), (), ⟨(), hm⟩, ()⟩], fun {d e} f hf g => ?_⟩⟩
    · cases d; cases f; exact List.Mem.head _
    · cases d; cases e; cases f; cases g; exact List.Mem.head _
  · refine ⟨⟨[], fun {d} f hf => ?_⟩, ⟨[], fun {d e} f hf g => ?_⟩⟩
    · cases d; cases f; exact absurd hf hm
    · cases d; cases f; exact absurd hf hm

def boolP : Presheaf C1 where
  obj _ := Bool
  map _ b := b
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

theorem boolP_not_sheaf : ¬ IsSheaf J1 boolP := by
  intro h
  obtain ⟨s, _, hs⟩ := h () emptySieve trivial (emptyMF boolP)
  have e1 := hs true (fun _ hf => hf.elim)
  have e2 := hs false (fun _ hf => hf.elim)
  exact Bool.noConfusion (e1.trans e2.symm)

theorem part5 : ∃ (R : RegSystem) (κ : R.Level) (C : Cat.{0}) (J : GrothendieckTopology C)
       (a : Functor (PShCat C) (ShCat J)),
      IsFinitaryLevel R κ ∧ HasFiniteObjects C ∧ IsFinitarySite J ∧
      (∃ _ : Adjunction a (shIncl J), PreservesDirectedColimits R κ (shIncl J)) ∧
      ∃ P : Presheaf C, ¬ IsSheaf J P :=
  ⟨R1, PUnit.unit, C1, J1, aF, fun _ => trivial, ⟨[()], fun c => by cases c; exact List.Mem.head _⟩,
    J1_finitary, ⟨adj1, part3a R1 PUnit.unit C1 J1 (fun _ => trivial) J1_finitary⟩,
    boolP, boolP_not_sheaf⟩

end OMA.S_mo_456482.Proof

open OMA.S_mo_456482 OMA.S_mo_456482.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_456482.main :=
  ⟨part1, ⟨fun _ _ _ α => mono_iff α, part2b, part2c⟩, ⟨part3a, part3b⟩, part4, part5⟩
