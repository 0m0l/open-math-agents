import OMAStatements.S_mo_358692

namespace OMA.P_mo_358692

open OMA.S_mo_358692 TopologicalSpace Set
open scoped unitInterval

inductive Base
  | left | right | apex
  deriving DecidableEq

inductive Total
  | left | right | a | b | bridge
  deriving DecidableEq

def baseLE (x y : Base) : Prop :=
  x = y ∨ y = .apex

def totalLE (x y : Total) : Prop :=
  x = y ∨ (x = .left ∧ y = .a) ∨ (x = .right ∧ y = .b) ∨
    (x = .bridge ∧ (y = .a ∨ y = .b))

instance : Preorder Base where
  le := baseLE
  le_refl x := Or.inl rfl
  le_trans x y z := by
    intro hxy hyz
    rcases hyz with rfl | hz
    · exact hxy
    · exact Or.inr hz

instance : Preorder Total where
  le := totalLE
  le_refl x := Or.inl rfl
  le_trans x y z := by
    cases x <;> cases y <;> cases z <;> simp [totalLE]

instance : TopologicalSpace Base := Topology.upperSet Base
instance : TopologicalSpace Total := Topology.upperSet Total
instance : Topology.IsUpperSet Base := ⟨rfl⟩
instance : Topology.IsUpperSet Total := ⟨rfl⟩

def project : Total → Base
  | .left => .left
  | .right => .right
  | _ => .apex

def projection : C(Total, Base) :=
  ⟨project, Topology.IsUpperSet.monotone_iff_continuous.mp (by
    intro x y h
    change totalLE x y at h
    change baseLE (project x) (project y)
    cases x <;> cases y <;> simp [project, totalLE, baseLE] at h ⊢)⟩

def side : Bool → Base
  | false => .left
  | true => .right

def localOpen (i : Bool) : Opens Base :=
  ⟨Ici (side i), Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr (isUpperSet_Ici _)⟩

def pairCover : Cover (⊤ : Opens Base) Bool where
  opens := localOpen
  le _ := le_top
  covers y _ := by
    cases y
    · exact ⟨false, Or.inl rfl⟩
    · exact ⟨true, Or.inl rfl⟩
    · exact ⟨false, Or.inr rfl⟩

def leftLift : Base → Total
  | .left => .left
  | _ => .a

def rightLift : Base → Total
  | .right => .right
  | _ => .b

theorem continuous_leftLift : Continuous leftLift :=
  Topology.IsUpperSet.monotone_iff_continuous.mp (by
    intro x y h
    change baseLE x y at h
    change totalLE (leftLift x) (leftLift y)
    rcases h with h | h
    · subst y
      exact Or.inl rfl
    · subst y
      cases x <;> simp [leftLift, totalLE])

theorem continuous_rightLift : Continuous rightLift :=
  Topology.IsUpperSet.monotone_iff_continuous.mp (by
    intro x y h
    change baseLE x y at h
    change totalLE (rightLift x) (rightLift y)
    rcases h with h | h
    · subst y
      exact Or.inl rfl
    · subst y
      cases x <;> simp [rightLift, totalLE])

def localSection : ∀ i, Section projection (localOpen i)
  | false =>
    ⟨⟨fun x => leftLift x, continuous_leftLift.comp continuous_subtype_val⟩, by
      intro x
      have hx : baseLE .left x := x.property
      change project (leftLift x) = x.val
      cases e : x.val <;> simp [baseLE, project, leftLift, e] at hx ⊢⟩
  | true =>
    ⟨⟨fun x => rightLift x, continuous_rightLift.comp continuous_subtype_val⟩, by
      intro x
      have hx : baseLE .right x := x.property
      change project (rightLift x) = x.val
      cases e : x.val <;> simp [baseLE, project, rightLift, e] at hx ⊢⟩

theorem atOverlap (x : ↥(localOpen false ⊓ localOpen true)) : x.val = Base.apex := by
  have hl : baseLE .left x := x.property.1
  have hr : baseLE .right x := x.property.2
  cases e : x.val <;> simp [baseLE, e] at hl hr ⊢

def beforeMid : Set I := {r | (r : ℝ) < 1 / 2}
def afterMid : Set I := {r | (1 / 2 : ℝ) < (r : ℝ)}

noncomputable def fiberPath (r : I) : Total := by
  classical
  exact if r ∈ beforeMid then .a else if r ∈ afterMid then .b else .bridge

theorem continuous_fiberPath : Continuous fiberPath := by
  classical
  rw [continuous_def]
  intro S hS
  have hu := Topology.IsUpperSet.isOpen_iff_isUpperSet.mp hS
  by_cases hc : Total.bridge ∈ S
  · have ha : Total.a ∈ S := hu (show totalLE .bridge .a by simp [totalLE]) hc
    have hb : Total.b ∈ S := hu (show totalLE .bridge .b by simp [totalLE]) hc
    have he : fiberPath ⁻¹' S = univ := by
      ext r
      simp only [mem_preimage, mem_univ, iff_true, fiberPath]
      split <;> first | exact ha | (split <;> assumption)
    rw [he]
    exact isOpen_univ
  · let A := if Total.a ∈ S then beforeMid else ∅
    let B := if Total.b ∈ S then afterMid else ∅
    have hopenA : IsOpen A := by
      dsimp [A]
      split
      · exact isOpen_Iio.preimage continuous_subtype_val
      · exact isOpen_empty
    have hopenB : IsOpen B := by
      dsimp [B]
      split
      · exact isOpen_Ioi.preimage continuous_subtype_val
      · exact isOpen_empty
    have he : fiberPath ⁻¹' S = A ∪ B := by
      ext r
      have hd : ¬ (r ∈ beforeMid ∧ r ∈ afterMid) := by
        rintro ⟨hl, hr⟩
        exact (not_lt_of_gt (show (r : ℝ) < 1 / 2 from hl))
          (show (1 / 2 : ℝ) < (r : ℝ) from hr)
      by_cases ha : Total.a ∈ S <;> by_cases hb : Total.b ∈ S <;>
        by_cases hl : r ∈ beforeMid <;> by_cases hr : r ∈ afterMid <;>
        simp [fiberPath, A, B, ha, hb, hc, hl, hr] at hd ⊢
    rw [he]
    exact hopenA.union hopenB

noncomputable def overlapArrow :
    Arrow ((localSection false).restrict (inf_le_left : localOpen false ⊓ localOpen true ≤ _))
      ((localSection true).restrict inf_le_right) where
  toHomotopy :=
    { toFun := fun p => fiberPath p.1
      continuous_toFun := continuous_fiberPath.comp continuous_fst
      map_zero_left := by
        intro x
        change fiberPath 0 = leftLift x.val
        rw [atOverlap x]
        norm_num [fiberPath, beforeMid, leftLift]
      map_one_left := by
        intro x
        change fiberPath 1 = rightLift x.val
        rw [atOverlap x]
        norm_num [fiberPath, beforeMid, afterMid, rightLift] }
  prop' := by
    intro r x
    change project (fiberPath r) = x.val
    rw [atOverlap x]
    simp only [fiberPath]
    split
    · rfl
    · split <;> rfl

noncomputable def transitions : ∀ i j : Bool, i < j →
    Arrow ((localSection i).restrict (inf_le_left : localOpen i ⊓ localOpen j ≤ _))
      ((localSection j).restrict inf_le_right) := by
  intro i j hij
  cases i <;> cases j
  · exact (lt_irrefl _ hij).elim
  · exact overlapArrow
  · exact ((by decide : ¬ (true < false)) hij).elim
  · exact (lt_irrefl _ hij).elim

theorem noGlobalSection (s : Section projection (⊤ : Opens Base)) : False := by
  let g : Base → Total := fun y => s.map ⟨y, by trivial⟩
  have hproj (y : Base) : project (g y) = y := s.projects ⟨y, by trivial⟩
  have hg : Continuous g := s.map.continuous.comp (continuous_id.subtype_mk _)
  have hm := Topology.IsUpperSet.monotone_iff_continuous.mpr hg
  have hl : g .left = .left := by
    have h := hproj .left
    cases e : g .left <;> simp [e, project] at h ⊢
  have hr : g .right = .right := by
    have h := hproj .right
    cases e : g .right <;> simp [e, project] at h ⊢
  have ha := hm (show Base.left ≤ Base.apex from Or.inr rfl)
  have hb := hm (show Base.right ≤ Base.apex from Or.inr rfl)
  change totalLE (g .left) (g .apex) at ha
  change totalLE (g .right) (g .apex) at hb
  rw [hl] at ha
  rw [hr] at hb
  cases e : g Base.apex <;> simp [totalLE, e] at ha hb

end OMA.P_mo_358692

open OMA.P_mo_358692 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358692.main) := by
  intro h
  have effectiveness := (h Total Base projection ⊤ Bool pairCover).1
  obtain ⟨s, _, _⟩ := effectiveness localSection transitions (by
    intro i j k hij hjk
    cases i <;> cases j <;> cases k <;>
      first
      | exact (lt_irrefl _ hij).elim
      | exact (lt_irrefl _ hjk).elim
      | exact (lt_irrefl _ (hij.trans hjk)).elim)
  exact noGlobalSection s
