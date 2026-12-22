import OMAStatements.S_mo_103213

open Set Filter Topology

namespace MO103213

inductive Base | lo | hi
  deriving DecidableEq

inductive Space | a | c | d | e
  deriving DecidableEq

inductive Total | a | c0 | c1 | d0 | d1 | e0 | e1
  deriving DecidableEq

instance : Fintype Base := ⟨{.lo, .hi}, by intro x; cases x <;> simp⟩
instance : Fintype Space := ⟨{.a, .c, .d, .e}, by intro x; cases x <;> simp⟩
instance : Fintype Total := ⟨{.a, .c0, .c1, .d0, .d1, .e0, .e1}, by intro x; cases x <;> simp⟩

def Base.rel (x y : Base) : Prop := x = Base.lo ∨ y = Base.hi

def Space.rel (x y : Space) : Prop :=
  x = y ∨ ((x = Space.a ∨ x = Space.c) ∧ (y = Space.d ∨ y = Space.e))

def Total.rel (x y : Total) : Prop :=
  x = y ∨
    (x = Total.a ∧ (y = Total.d0 ∨ y = Total.e1)) ∨
    (x = Total.c0 ∧ (y = Total.d0 ∨ y = Total.e0)) ∨
    (x = Total.c1 ∧ (y = Total.d1 ∨ y = Total.e1))

instance : DecidableRel Base.rel := fun x y => by unfold Base.rel; infer_instance
instance : DecidableRel Space.rel := fun x y => by unfold Space.rel; infer_instance
instance : DecidableRel Total.rel := fun x y => by unfold Total.rel; infer_instance

instance : Preorder Base where
  le := Base.rel
  le_refl := by change ∀ x, Base.rel x x; decide +kernel
  le_trans := by change ∀ x y z, Base.rel x y → Base.rel y z → Base.rel x z; decide +kernel

instance : Preorder Space where
  le := Space.rel
  le_refl := by change ∀ x, Space.rel x x; decide +kernel
  le_trans := by change ∀ x y z, Space.rel x y → Space.rel y z → Space.rel x z; decide +kernel

instance : Preorder Total where
  le := Total.rel
  le_refl := by change ∀ x, Total.rel x x; decide +kernel
  le_trans := by change ∀ x y z, Total.rel x y → Total.rel y z → Total.rel x z; decide +kernel

instance : DecidableRel (· ≤ · : Base → Base → Prop) := inferInstanceAs (DecidableRel Base.rel)
instance : DecidableRel (· ≤ · : Space → Space → Prop) := inferInstanceAs (DecidableRel Space.rel)
instance : DecidableRel (· ≤ · : Total → Total → Prop) := inferInstanceAs (DecidableRel Total.rel)

instance : TopologicalSpace Base := Topology.upperSet Base
instance : TopologicalSpace Space := Topology.upperSet Space
instance : TopologicalSpace Total := Topology.upperSet Total

def f : Space → Base
  | .a => .lo
  | _ => .hi

def π : Total → Space
  | .a => .a
  | .c0 | .c1 => .c
  | .d0 | .d1 => .d
  | .e0 | .e1 => .e

theorem upper_continuous {α β : Type} [Preorder α] [Preorder β] {g : α → β}
    (hg : Monotone g) : @Continuous α β (Topology.upperSet α) (Topology.upperSet β) g := by
  apply continuous_def.mpr
  intro U hU
  change IsUpperSet U at hU
  exact fun _ _ hab ha => hU (hg hab) ha

theorem upper_openMap {α β : Type} [Preorder α] [Preorder β] {g : α → β}
    (hg : ∀ x y, g x ≤ y → ∃ z, x ≤ z ∧ g z = y) :
    @IsOpenMap α β (Topology.upperSet α) (Topology.upperSet β) g := by
  intro U hU
  change IsUpperSet U at hU
  rintro _ y hxy ⟨x, hx, rfl⟩
  obtain ⟨z, hxz, rfl⟩ := hg x y hxy
  exact ⟨z, hU hxz hx, rfl⟩

theorem upper_specializes {α : Type} [Preorder α] {x y : α} (h : x ≤ y) :
    @Specializes α (Topology.upperSet α) y x := by
  let : TopologicalSpace α := Topology.upperSet α
  apply specializes_iff_forall_open.mpr
  intro U hU hx
  exact (show IsUpperSet U from hU) h hx

theorem f_continuous : Continuous f :=
  upper_continuous (show ∀ x y, x ≤ y → f x ≤ f y from by decide +kernel)

theorem f_open : IsOpenMap f :=
  upper_openMap (by
    decide +kernel)

theorem f_surjective : Function.Surjective f := by unfold Function.Surjective; decide +kernel

theorem f_connected (y : Base) : IsPathConnected (f ⁻¹' {y}) := by
  cases y with
  | lo =>
    refine ⟨Space.a, by rfl, fun x hx => ?_⟩
    have ha : x = Space.a := by
      have hh : ∀ z, f z = Base.lo → z = Space.a := by decide +kernel
      exact hh x hx
    subst x
    exact JoinedIn.refl (by rfl)
  | hi =>
    refine ⟨Space.c, by rfl, fun x hx => ?_⟩
    have hh : ∀ z, f z = Base.hi → Space.c ≤ z := by decide +kernel
    exact ((upper_specializes (hh x hx)).joinedIn hx (by rfl)).symm

theorem π_continuous : Continuous π :=
  upper_continuous (show ∀ x y, x ≤ y → π x ≤ π y from by decide +kernel)

theorem π_open : IsOpenMap π :=
  upper_openMap (by
    decide +kernel)

theorem π_local : IsLocalHomeomorph π := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro p
  have ho : IsOpen (Ici p) := isUpperSet_Ici p
  refine ⟨Ici p, ho.mem_nhds (mem_Ici.mpr le_rfl), ?_⟩
  apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
  refine ⟨π_continuous.comp continuous_subtype_val, ?_, π_open.domRestrict ho⟩
  intro x y he
  apply Subtype.ext
  exact (show ∀ p x y, p ≤ x → p ≤ y → π x = π y → x = y from by decide +kernel)
    p x.1 y.1 x.2 y.2 he

end MO103213

namespace MO103213

theorem upperSubtypeOpen {α : Type} [Preorder α] {s : Set α} {U : Set s} :
    @IsOpen s (TopologicalSpace.induced Subtype.val (Topology.upperSet α)) U ↔ IsUpperSet U := by
  let : TopologicalSpace α := Topology.upperSet α
  rw [isOpen_induced_iff]
  constructor
  · rintro ⟨V, hV, rfl⟩
    exact (show IsUpperSet V from hV).preimage (fun _ _ h => h)
  · intro h
    let V : Set α := {a | ∃ x ∈ U, (x : α) ≤ a}
    refine ⟨V, ?_, ?_⟩
    · change IsUpperSet V
      rintro a b hab ⟨x, hx, hxa⟩
      exact ⟨x,hx,hxa.trans hab⟩
    · ext a
      exact ⟨fun ⟨x,hx,hxa⟩ => h hxa hx, fun ha => ⟨a,ha,le_rfl⟩⟩

abbrev XFiber (y : Base) := {x : Space // f x = y}
abbrev EFiber (y : Base) := {u : Total // f (π u) = y}

theorem loTotal (u : Total) (h : f (π u) = Base.lo) : u = Total.a := by
  revert u
  decide +kernel

theorem loSpace (x : Space) (h : f x = Base.lo) : x = Space.a := by
  revert x
  decide +kernel

def sheet : Total → Bool
  | .c1 | .d1 | .e1 => true
  | _ => false

def liftSheet (b : Bool) : Space → Total
  | .a => .a
  | .c => if b then .c1 else .c0
  | .d => if b then .d1 else .d0
  | .e => if b then .e1 else .e0

theorem liftSheet_π : ∀ b x, π (liftSheet b x) = x := by decide +kernel

theorem liftSheet_sheet : ∀ b x, f x = Base.hi → sheet (liftSheet b x) = b := by decide +kernel

theorem liftSheet_round : ∀ u, liftSheet (sheet u) (π u) = u := by decide +kernel

theorem sheet_constant : ∀ u v, f (π u) = Base.hi → f (π v) = Base.hi → u ≤ v →
    sheet u = sheet v := by decide +kernel

theorem liftSheet_monotone : ∀ b x y, f x = Base.hi → f y = Base.hi → x ≤ y →
    liftSheet b x ≤ liftSheet b y := by decide +kernel

theorem trivial_fibers (y : Base) :
    ∃ (S : Type) (t : TopologicalSpace S) (_ : @DiscreteTopology S t),
      ∃ φ : EFiber y ≃ₜ (S × XFiber y), ∀ u, ((φ u).2 : Space) = π u.1 := by
  cases y with
  | lo =>
    let : TopologicalSpace Unit := ⊥
    let : DiscreteTopology Unit := ⟨rfl⟩
    refine ⟨Unit, ‹_›, ‹_›, ?_⟩
    let φ : EFiber Base.lo ≃ₜ Unit × XFiber Base.lo :=
      { toFun := fun u => ((), ⟨π u.1, u.2⟩)
        invFun := fun _ => ⟨Total.a, rfl⟩
        left_inv := fun u => Subtype.ext (loTotal u.1 u.2).symm
        right_inv := fun q => Prod.ext (Subsingleton.elim _ _) (Subtype.ext (loSpace q.2.1 q.2.2).symm)
        continuous_toFun := continuous_const.prodMk
          ((π_continuous.comp continuous_subtype_val).subtype_mk (fun u => u.2))
        continuous_invFun := continuous_const }
    exact ⟨φ, fun _ => rfl⟩
  | hi =>
    let : TopologicalSpace Bool := ⊥
    let : DiscreteTopology Bool := ⟨rfl⟩
    have hc : Continuous (fun u : EFiber Base.hi => sheet u.1) := by
      apply continuous_def.mpr
      intro U _
      apply upperSubtypeOpen.mpr
      intro x y he hx
      change sheet x.1 ∈ U at hx
      change sheet y.1 ∈ U
      exact (sheet_constant x.1 y.1 x.2 y.2 he) ▸ hx
    have hi : Continuous (fun q : Bool × XFiber Base.hi => liftSheet q.1 q.2.1) := by
      apply continuous_prod_of_discrete_left.mpr
      intro b
      apply continuous_def.mpr
      intro U hU
      apply upperSubtypeOpen.mpr
      intro x y he hx
      exact (show IsUpperSet U from hU) (liftSheet_monotone b x.1 y.1 x.2 y.2 he) hx
    let φ : EFiber Base.hi ≃ₜ Bool × XFiber Base.hi :=
      { toFun := fun u => (sheet u.1, ⟨π u.1, u.2⟩)
        invFun := fun q => ⟨liftSheet q.1 q.2.1, by rw [liftSheet_π]; exact q.2.2⟩
        left_inv := fun u => Subtype.ext (liftSheet_round u.1)
        right_inv := fun q =>
          Prod.ext (liftSheet_sheet q.1 q.2.1 q.2.2) (Subtype.ext (liftSheet_π q.1 q.2.1))
        continuous_toFun := hc.prodMk
          ((π_continuous.comp continuous_subtype_val).subtype_mk (fun u => u.2))
        continuous_invFun := hi.subtype_mk (fun q => by rw [liftSheet_π]; exact q.2.2) }
    exact ⟨Bool, ‹_›, ‹_›, φ, fun _ => rfl⟩

end MO103213

namespace MO103213

theorem same_specializers {G Y : Type} [TopologicalSpace G] [TopologicalSpace Y]
    {p : G → Y} (hp : IsLocalHomeomorph p) {x y z : G} (hx : x ⤳ z) (hy : y ⤳ z)
    (he : p x = p y) : x = y := by
  obtain ⟨U, hU, hz, hUinj⟩ := hp.isLocallyInjective z
  exact hUinj (hx.mem_open hU hz) (hy.mem_open hU hz) he

theorem no_descent {G : Type} [TopologicalSpace G] (p : G → Base) (hp : IsLocalHomeomorph p)
    (ψ : Total ≃ₜ {z : Space × G // f z.1 = p z.2}) (hψ : ∀ e, (ψ e).1.1 = π e) :
    False := by
  let g (e : Total) := (ψ e).1.2
  have hg : Continuous g := continuous_snd.comp (continuous_subtype_val.comp ψ.continuous)
  have he (e : Total) : p (g e) = f (π e) := by
    exact (hψ e ▸ (ψ e).2).symm
  have hge : g Total.d0 = g Total.e1 := by
    apply same_specializers hp
      ((upper_specializes (show Total.a ≤ Total.d0 by decide)).map hg)
      ((upper_specializes (show Total.a ≤ Total.e1 by decide)).map hg)
    rw [he, he]
    rfl
  have hgc0 : g Total.d0 = g Total.c0 := by
    apply same_specializers hp
      ((upper_specializes (show Total.c0 ≤ Total.d0 by decide)).map hg) (specializes_iff_nhds.mpr le_rfl)
    rw [he, he]
    rfl
  have hgc1 : g Total.e1 = g Total.c1 := by
    apply same_specializers hp
      ((upper_specializes (show Total.c1 ≤ Total.e1 by decide)).map hg) (specializes_iff_nhds.mpr le_rfl)
    rw [he, he]
    rfl
  have hef : ψ Total.c0 = ψ Total.c1 :=
    Subtype.ext (Prod.ext ((hψ Total.c0).trans (hψ Total.c1).symm) (hgc0.symm.trans (hge.trans hgc1)))
  exact (by decide : Total.c0 ≠ Total.c1) (ψ.injective hef)

end MO103213

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_103213.main) := by
  intro h
  open MO103213 in
  obtain ⟨G, tG, p, hp, ψ, hψ⟩ :=
    h Space Base f f_continuous f_open f_surjective f_connected Total π π_local trivial_fibers
  let : TopologicalSpace G := tG
  exact MO103213.no_descent p hp ψ hψ
