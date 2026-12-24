import OMAStatements.S_mo_460698
import Mathlib

-- Problem: mo-460698
-- Upstream: https://mathoverflow.net/questions/460698
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_460698
namespace OMA.Aux_mo_460698

variable (C : MonoidalZeroCat) (X : E0Ring C) (J : FreeE1Ring C X)

lemma stage (n : Nat) :
    jamesStageMap C J (n+1) =
    C.comp J.ring.mul (C.tensorMor J.inc (jamesStageMap C J n)) := by
  unfold jamesStageMap
  erw [mulPow, tensorMorPow, C.comp_assoc, C.tensorMor_comp, C.id_comp]
  rfl

lemma insertUnit {A B : C.Obj} (f : C.Hom A J.ring.carrier) (g : C.Hom B A) :
    C.comp (C.comp J.ring.mul (C.tensorMor J.inc f))
      (C.comp (C.tensorMor X.unitMap g) (C.leftUnitorInv B)) = C.comp f g := by
  rw [C.comp_assoc, ← C.comp_assoc (C.tensorMor J.inc f), C.tensorMor_comp, J.inc_unit]
  have h (k : C.Hom B J.ring.carrier) :
      C.comp J.ring.mul (C.tensorMor J.ring.unit k) =
        C.comp k (C.leftUnitor B) := by
    rw [C.leftUnitor_nat, ← J.ring.mul_unit_left, C.comp_assoc, C.tensorMor_comp,
      C.comp_id, C.id_comp]
  rw [← C.comp_assoc, h, C.comp_assoc, C.leftUnitor_inv, C.comp_id]

lemma faces (n : Nat) (i : Fin (n+1)) :
    C.comp (jamesStageMap C J (n+1)) (cofaceMap C X n i) = jamesStageMap C J n := by
  induction n with
  | zero =>
    obtain ⟨_ | i, hi⟩ := i
    · erw [stage, cofaceMap, insertUnit, C.comp_id]
    · omega
  | succ n ih =>
    obtain ⟨_ | i, hi⟩ := i
    · erw [stage, cofaceMap, insertUnit, C.comp_id]
    · erw [stage, cofaceMap, C.comp_assoc, C.tensorMor_comp, C.comp_id, ih, ← stage]

lemma powUnit (n : Nat) :
    C.comp (jamesStageMap C J n) (mapPow C X n) = J.ring.unit := by
  induction n with
  | zero => unfold jamesStageMap; erw [mulPow, tensorMorPow, mapPow, C.comp_id, C.comp_id]
  | succ n ih => erw [stage, mapPow, insertUnit, ih]

lemma propagate {A B : C.Obj} (f : C.Hom A B) (Y : C.Obj)
    (h : C.tensorMor f (C.id Y) = C.zero _ _) {D : C.Obj} (g : C.Hom B D) :
    C.tensorMor (C.comp g f) (C.id Y) = C.zero _ _ := by
  have e := C.tensorMor_comp g f (C.id Y) (C.id Y)
  rw [C.id_comp, h, C.comp_zero] at e
  exact e.symm

lemma vanish (E : E1Ring C) (Y : C.Obj)
    (h : C.tensorMor E.unit (C.id Y) = C.zero _ _) :
    IsZeroObj C (C.tensor E.carrier Y) := by
  have a := C.assoc_nat (C.id E.carrier) E.unit (C.id Y)
  rw [h, C.tensorMor_zero_right, C.zero_comp] at a
  have b := congrArg (C.comp (C.assocInv E.carrier E.carrier Y)) a
  rw [← C.comp_assoc, C.assoc_inv_left, C.id_comp, C.comp_zero] at b
  have d := propagate C _ Y b E.mul
  rw [E.mul_unit_right] at d
  have e := C.tensorMor_comp (C.rightUnitor E.carrier) (C.rightUnitorInv E.carrier)
    (C.id Y) (C.id Y)
  rw [d, C.zero_comp, C.rightUnitor_inv, C.id_comp, C.tensorMor_id] at e
  exact e.symm

lemma reverseDir (Y : C.Obj) (h : SmashNilpotent C X Y) :
    IsZeroObj C (C.tensor J.ring.carrier Y) := by
  obtain ⟨n, hn⟩ := h
  apply vanish
  rw [← powUnit C X J n]
  exact propagate C _ Y hn _

lemma obstruction (E : E1Ring C) (Y : C.Obj) (r : RetractsAt C X E)
    (h : IsZeroObj C (C.tensor J.ring.carrier Y)) : IsZeroObj C (C.tensor E.carrier Y) := by
  obtain ⟨f, hf⟩ := r
  let g := (J.extend E f hf).val
  apply vanish
  rw [← g.map_unit]
  apply propagate
  unfold IsZeroObj at h
  have e := C.id_comp (C.tensorMor J.ring.unit (C.id Y))
  rw [h, C.zero_comp] at e
  exact e.symm

inductive M : Bool → Bool → Type where
  | z {a b} : M a b
  | e : M true true
  | u : M true true

def ident : (a : Bool) → M a a
  | true => .u
  | false => .z

def cmp {a b c} : M b c → M a b → M a c
  | .u, .u => .u
  | .e, .u => .e
  | .u, .e => .e
  | _, _ => .z

def ten {a b c d} : M a b → M c d → M (a && c) (b && d)
  | .u, .u => .u
  | .e, .u => .e
  | .u, .e => .e
  | _, _ => .z

def model : MonoidalZeroCat where
  Obj := Bool
  Hom := M
  id := ident
  comp := cmp
  id_comp := by intro a b f; cases f <;> try rfl
                cases b <;> rfl
  comp_id := by intro a b f; cases f <;> rfl
  comp_assoc := by intro a b c d h g f; cases h <;> cases g <;> cases f <;> rfl
  zero := fun _ _ => .z
  zero_comp := by intros; rfl
  comp_zero := by intro a b c f; cases f <;> rfl
  unit := true
  tensor := Bool.and
  tensorMor := ten
  tensorMor_id := by intro a b; cases a <;> cases b <;> rfl
  tensorMor_comp := by
    intro a b c d l k g f i j
    cases g <;> cases f <;> cases i <;> cases j <;> rfl
  tensorMor_zero_left := by intros; rfl
  tensorMor_zero_right := by intro a b c d f; cases f <;> rfl
  leftUnitor := fun a => ident a
  leftUnitorInv := fun a => ident a
  leftUnitor_inv := by intro a; cases a <;> rfl
  leftUnitor_nat := by intro a b f; cases f <;> try rfl
                       cases b <;> rfl
  rightUnitor := by intro a; cases a; exact .z; exact .u
  rightUnitorInv := by intro a; cases a; exact .z; exact .u
  rightUnitor_inv := by intro a; cases a <;> rfl
  assoc := by intro a b c; cases a <;> cases b <;> cases c <;> first | exact M.u | exact M.z
  assocInv := by intro a b c; cases a <;> cases b <;> cases c <;> first | exact M.u | exact M.z
  assoc_inv_left := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  assoc_nat := by
    intro a b c d l k f g h
    cases f <;> cases g <;> cases h <;> repeat' first | rfl | cases b | cases d | cases k

def nilX : E0Ring model := ⟨true, M.e⟩
def nonX : E0Ring model := ⟨true, M.u⟩
def bottom : E1Ring model := ⟨false, M.z, M.z, rfl, rfl, rfl⟩
def topRing : E1Ring model := ⟨true, M.u, M.u, rfl, rfl, rfl⟩

lemma trivialTarget (b : Bool) (f : M true b) (m : M (b && b) b)
    (h : cmp m (ten (cmp f M.e) (ident b)) = ident b) : b = false := by
  cases b
  · rfl
  · cases f <;> cases m <;> cases h

def nilJ : FreeE1Ring model nilX where
  ring := bottom
  inc := M.z
  inc_unit := rfl
  extend := by
    rintro ⟨b, point, m, hl, hr, ha⟩ f hf
    change model.Hom nilX.carrier b at f
    change model.comp f nilX.unitMap = point at hf
    subst point
    change Bool at b
    have hb := trivialTarget b f m hl
    subst b
    change M false false at m
    cases m
    change M true false at f
    cases f
    exact ⟨⟨M.z, rfl, rfl⟩, rfl⟩

def nonJ : FreeE1Ring model nonX where
  ring := topRing
  inc := M.u
  inc_unit := rfl
  extend := by
    intro E f hf
    change model.Hom model.unit E.carrier at f
    change model.comp f (model.id model.unit) = E.unit at hf
    rw [model.comp_id] at hf
    subst f
    refine ⟨⟨E.unit, model.comp_id _, ?_⟩, model.comp_id _⟩
    have h := model.leftUnitor_nat E.unit
    rw [← E.mul_unit_left, model.comp_assoc, model.tensorMor_comp,
      model.comp_id, model.id_comp] at h
    exact h

def detection : HasNilpotenceDetection model true where
  Idx := Unit
  fieldObj := fun _ => topRing
  detect := by
    rintro ⟨b, f⟩ h
    change Bool at b
    change M true b at f
    cases f
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact (h () (by change M.u ≠ M.z; intro e; cases e) ⟨M.u, rfl⟩).elim

end OMA.Aux_mo_460698

open OMA.Aux_mo_460698

theorem OMA.solution : type_of% @OMA.S_mo_460698.main := by
  refine ⟨faces, reverseDir, obstruction, ?_, model, true, nilX, nonX, ⟨detection⟩,
    ?_, rfl, ⟨nilJ, rfl⟩, ?_, nonJ, ?_⟩
  · intro C X J Y D
    refine ⟨fun h => D.detect X ?_, reverseDir C X J Y⟩
    intro i hi r
    exact hi (obstruction C X J _ Y r h)
  · change M.e ≠ M.z
    intro h
    cases h
  · intro h
    have e := reverseDir model nonX nonJ true h
    change M.u = M.z at e
    cases e
  · change M.u ≠ M.z
    intro h
    cases h
