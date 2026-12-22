import OMAStatements.S_mo_492406

open OMA.S_mo_492406

namespace OMA.P_mo_492406

universe u

abbrev Weight := ULift.{u} ℤ

def zero : Weight.{u} := ⟨0⟩

def plus (x y : Weight.{u}) : Weight.{u} := ⟨x.down + y.down⟩

/-- A 3-cell has an integer degree and equal 2-cell boundaries. -/
structure Phase (x y : Weight.{u}) : Type u where
  degree : ℤ
  boundary : x = y

theorem phase_eq {x y : Weight.{u}} {m n : Phase x y}
    (h : m.degree = n.degree) : m = n := by
  cases m
  cases n
  cases h
  rfl

theorem phase_heq {x y x' y' : Weight.{u}} {m : Phase x y} {n : Phase x' y'}
    (hx : x = x') (hd : m.degree = n.degree) : HEq m n := by
  have hy : y = y' := m.boundary.symm.trans (hx.trans n.boundary)
  subst x'
  subst y'
  exact heq_of_eq (phase_eq hd)

theorem degree_of_heq {x y x' y' : Weight.{u}} {m : Phase x y} {n : Phase x' y'}
    (hx : x = x') (h : HEq m n) : m.degree = n.degree := by
  have hy : y = y' := m.boundary.symm.trans (hx.trans n.boundary)
  subst x'
  subst y'
  exact congrArg Phase.degree (eq_of_heq h)

theorem degree_cast {a b c d : Weight.{u}} (h : a = b) (k : c = d) (m : Phase a c) :
    (show Phase b d from h ▸ k ▸ m).degree = m.degree := by
  subst b
  subst d
  rfl

def phaseLocal : Local.{u} where
  Obj := PUnit
  Hom := fun _ _ => PUnit
  id := fun _ => PUnit.unit
  comp := fun _ _ => PUnit.unit
  id_comp := by intros; exact Subsingleton.elim _ _
  comp_id := by intros; exact Subsingleton.elim _ _
  comp_assoc := by intros; rfl
  Two := fun _ _ => Weight
  id₂ := fun _ => zero
  comp₂ := plus
  id_comp₂ := by intros; apply ULift.ext; simp [plus, zero]
  comp_id₂ := by intros; apply ULift.ext; simp [plus, zero]
  assoc₂ := by intros; apply ULift.ext; exact add_assoc _ _ _
  Three := Phase
  id₃ := fun _ => ⟨0, rfl⟩
  vert := fun m n => ⟨m.degree + n.degree, m.boundary.trans n.boundary⟩
  id_vert := by intros; apply phase_eq; exact zero_add _
  vert_id := by intros; apply phase_eq; exact add_zero _
  assoc_vert := by intros; apply phase_eq; exact add_assoc _ _ _
  hor := fun m n => ⟨m.degree + n.degree, congrArg₂ plus m.boundary n.boundary⟩
  id_hor := by
    intros
    apply phase_heq
    · apply ULift.ext
      exact zero_add _
    · exact zero_add _
  hor_id := by
    intros
    apply phase_heq
    · apply ULift.ext
      exact add_zero _
    · exact add_zero _
  assoc_hor := by
    intros
    apply phase_heq
    · apply ULift.ext
      exact add_assoc _ _ _
    · exact add_assoc _ _ _
  hor_id₃ := by intros; rfl
  hor_vert := by
    intros
    apply phase_eq
    dsimp
    omega

theorem degree_rebracket {a b f g h g' h' i : PUnit.{u + 1}}
    {x y z x' y' z' : Weight.{u}}
    (m : Phase (plus x (plus y z)) (plus x' (plus y' z'))) :
    (@Local.rebracket phaseLocal a b f g h g' h' i x y z x' y' z' m).degree = m.degree := by
  unfold Local.rebracket
  apply degree_cast

def phaseWhiskering : Whiskering.{u} where
  toLocal := phaseLocal
  left := fun {_ _ _} _ {_ _} x => x
  right := fun {_ _ _ _ _} _ x => x
  left₃ := fun {_ _ _} _ {_ _ _ _} m => m
  right₃ := fun {_ _ _ _ _} _ {_ _} m => m
  left_id₂ := by intros; rfl
  right_id₂ := by intros; rfl
  left_comp₂ := by intros; rfl
  right_comp₂ := by intros; rfl
  left_id₃ := by intros; rfl
  right_id₃ := by intros; rfl
  left_vert := by intros; rfl
  right_vert := by intros; rfl
  left_hor := by intros; rfl
  right_hor := by intros; rfl
  unit_left₂ := by intros; rfl
  unit_right₂ := by intros; rfl
  assoc_left₂ := by intros; rfl
  assoc_right₂ := by intros; rfl
  assoc_middle₂ := by intros; rfl
  unit_left₃ := by intros; rfl
  unit_right₃ := by intros; rfl
  assoc_left₃ := by intros; rfl
  assoc_right₃ := by intros; rfl
  assoc_middle₃ := by intros; rfl

def crossing (k : ℤ) (x y : Weight.{u}) : Phase (plus x y) (plus y x) :=
  ⟨k * x.down * y.down, ULift.ext _ _ (add_comm _ _)⟩

/-- A Gray category with one object, one 1-cell, and a bilinear interchanger. -/
def phaseGray (k : ℤ) : Gray.{u} where
  toWhiskering := phaseWhiskering
  swap := fun {_ _ _ _ _ _ _} x y => crossing k x y
  swap_id_left := by
    intros
    apply phase_heq
    · apply ULift.ext
      exact zero_add _
    · change k * 0 * _ = 0
      simp
  swap_id_right := by
    intros
    apply phase_heq
    · apply ULift.ext
      exact add_zero _
    · change k * _ * 0 = 0
      simp
  swap_natural := by
    intro a b c f f' g g' x x' y y' m n
    have hx : x = x' := m.boundary
    have hy : y = y' := n.boundary
    subst x'
    subst y'
    apply phase_eq
    dsimp [phaseWhiskering, phaseLocal, crossing]
    omega
  swap_comp_left := by
    intro a b c f f' f'' g g' x x' y
    apply phase_heq
    · rfl
    · let m : Phase (plus x (plus x' y)) (plus x (plus y x')) :=
        ⟨0 + k * x'.down * y.down, congrArg (plus x) (crossing k x' y).boundary⟩
      change k * (x.down + x'.down) * y.down =
        (@Local.rebracket phaseLocal a c PUnit.unit PUnit.unit PUnit.unit PUnit.unit
          PUnit.unit PUnit.unit x x' y x y x' m).degree + (k * x.down * y.down + 0)
      have hdegree := @degree_rebracket a c PUnit.unit PUnit.unit PUnit.unit PUnit.unit
        PUnit.unit PUnit.unit x x' y x y x' m
      refine Eq.trans ?_ (congrArg (fun d : ℤ => d + (k * x.down * y.down + 0)) hdegree.symm)
      change k * (x.down + x'.down) * y.down =
        (0 + k * x'.down * y.down) + (k * x.down * y.down + 0)
      ring
  swap_comp_right := by
    intro a b c f f' g g' g'' x y y'
    apply phase_heq
    · apply ULift.ext
      exact (add_assoc _ _ _).symm
    · let m : Phase (plus y (plus x y')) (plus y (plus y' x)) :=
        ⟨0 + k * x.down * y'.down, congrArg (plus y) (crossing k x y').boundary⟩
      change k * x.down * (y.down + y'.down) =
        (k * x.down * y.down + 0) +
          (@Local.rebracket phaseLocal a c PUnit.unit PUnit.unit PUnit.unit PUnit.unit
            PUnit.unit PUnit.unit y x y' y y' x m).degree
      have hdegree := @degree_rebracket a c PUnit.unit PUnit.unit PUnit.unit PUnit.unit
        PUnit.unit PUnit.unit y x y' y y' x m
      refine Eq.trans ?_ (congrArg (fun d : ℤ => (k * x.down * y.down + 0) + d) hdegree.symm)
      change k * x.down * (y.down + y'.down) =
        (k * x.down * y.down + 0) + (0 + k * x.down * y'.down)
      ring
  swap_prefix := by intros; rfl
  swap_suffix := by intros; rfl
  swap_middle := by intros; rfl

def strictPhase : StrictGray.{u} :=
  ⟨phaseGray 0, by
    intro a b c f f' g g' x y
    constructor
    · apply ULift.ext
      exact add_comm _ _
    · apply phase_heq rfl
      change 0 * x.down * y.down = 0
      simp⟩

theorem map_three_id_heq {C D : Gray.{u}} (F : Map C D) {a b} {f g : C.Hom a b}
    {s t : C.Two f g} (m : C.Three s t) (h : s = t) (hm : HEq m (C.id₃ s)) :
    HEq (F.three m) (F.three (C.id₃ s)) := by
  subst t
  exact heq_of_eq (congrArg F.three (eq_of_heq hm))

/-- On maps out of a strict category, the same cell functions preserve zero crossings. -/
def forgetCrossing (P : StrictGray.{u}) (F : Map P.val (phaseGray 1)) :
    Map P.val (phaseGray 0) where
  obj := F.obj
  one := F.one
  two := F.two
  three := F.three
  map_id := F.map_id
  map_comp := F.map_comp
  map_id₂ := F.map_id₂
  map_comp₂ := F.map_comp₂
  map_id₃ := F.map_id₃
  map_vert := F.map_vert
  map_hor := F.map_hor
  map_left := F.map_left
  map_right := F.map_right
  map_left₃ := F.map_left₃
  map_right₃ := F.map_right₃
  map_swap := by
    intro a b c f f' g g' x y
    obtain ⟨hpath, hcell⟩ := P.property x y
    have hzero : HEq (F.three (P.val.swap x y))
        (F.three (P.val.id₃ (P.val.toWhiskering.first x y))) :=
      map_three_id_heq F _ hpath hcell
    have hstart : F.two (P.val.toWhiskering.first x y) = plus (F.two x) (F.two y) := by
      rw [show F.two (P.val.toWhiskering.first x y) =
          (phaseGray 1).comp₂ (F.two (P.val.right g x)) (F.two (P.val.left f' y)) from
        F.map_comp₂ _ _]
      change plus (F.two (P.val.right g x)) (F.two (P.val.left f' y)) = _
      rw [show F.two (P.val.right g x) = F.two x from eq_of_heq (F.map_right g x),
          show F.two (P.val.left f' y) = F.two y from eq_of_heq (F.map_left f' y)]
    have hdeg := degree_of_heq hstart (F.map_swap x y)
    have hdeg_zero := degree_of_heq rfl hzero
    apply (F.map_swap x y).trans
    apply phase_heq rfl
    rw [← hdeg, hdeg_zero, F.map_id₃]
    change (0 : ℤ) = 0 * _ * _
    simp

/-- This strict probe hits every degree on the identity 2-cell. -/
def zeroWeightProbe : Map strictPhase.val (phaseGray 1) where
  obj := fun _ => PUnit.unit
  one := fun _ => PUnit.unit
  two := fun _ => zero
  three := fun m => ⟨m.degree, rfl⟩
  map_id := by intros; rfl
  map_comp := by intros; rfl
  map_id₂ := by intros; rfl
  map_comp₂ := by intros; rfl
  map_id₃ := by intros; rfl
  map_vert := by intros; rfl
  map_hor := by intros; rfl
  map_left := by intros; rfl
  map_right := by intros; rfl
  map_left₃ := by intros; rfl
  map_right₃ := by intros; rfl
  map_swap := by
    intros
    apply phase_heq rfl
    change 0 * _ * _ = (1 : ℤ) * 0 * 0
    simp

end OMA.P_mo_492406

open OMA.P_mo_492406

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492406.main) := by
  intro density
  have result := density (phaseGray 1) (phaseGray 0) forgetCrossing
    (by intro P Q K F H h; exact h)
  obtain ⟨G, hG, _⟩ := result
  obtain ⟨_, _, _, hthree⟩ := hG strictPhase zeroWeightProbe
  let m : Phase zero zero := ⟨-1, rfl⟩
  have htwo :
      @G.two PUnit.unit PUnit.unit PUnit.unit PUnit.unit zero = zero :=
    @G.map_id₂ PUnit.unit PUnit.unit PUnit.unit
  have hpres := @hthree PUnit.unit PUnit.unit PUnit.unit PUnit.unit zero zero m
  have hdegree := degree_of_heq htwo.symm hpres
  have hswap := @G.map_swap PUnit.unit PUnit.unit PUnit.unit PUnit.unit PUnit.unit
    PUnit.unit PUnit.unit ⟨1⟩ ⟨-1⟩
  have hx : @G.two PUnit.unit PUnit.unit PUnit.unit PUnit.unit zero =
      plus (@G.two PUnit.unit PUnit.unit PUnit.unit PUnit.unit ⟨1⟩)
        (@G.two PUnit.unit PUnit.unit PUnit.unit PUnit.unit ⟨-1⟩) := by
    exact @G.map_comp₂ PUnit.unit PUnit.unit PUnit.unit PUnit.unit PUnit.unit ⟨1⟩ ⟨-1⟩
  have hdegreeSwap := degree_of_heq hx hswap
  change (-1 : ℤ) = (@G.three PUnit.unit PUnit.unit PUnit.unit PUnit.unit zero zero m).degree at hdegree
  change (@G.three PUnit.unit PUnit.unit PUnit.unit PUnit.unit zero zero m).degree =
    0 * _ * _ at hdegreeSwap
  rw [hdegreeSwap] at hdegree
  simp at hdegree
