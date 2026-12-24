import OMAStatements.S_mo_292671
import Mathlib
-- Credit: @pankajarm

namespace OMA.X292671
open OMA.S_mo_292671

instance addOF (F : OrderedField) : Add F.carrier := ⟨F.add⟩
instance zeroOF (F : OrderedField) : Zero F.carrier := ⟨F.zero⟩
instance negOF (F : OrderedField) : Neg F.carrier := ⟨F.neg⟩

instance acgOF (F : OrderedField) : AddCommGroup F.carrier where
  add_assoc := F.add_assoc
  zero_add := F.zero_add
  add_zero := fun a => by
    show F.add a F.zero = a
    rw [F.add_comm, F.zero_add]
  add_comm := F.add_comm
  neg_add_cancel := F.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem mul_zero_OF (F : OrderedField) (a : F.carrier) : F.mul a F.zero = F.zero := by
  have h : F.mul a F.zero + F.mul a F.zero = F.mul a F.zero + 0 := by
    show F.add (F.mul a F.zero) (F.mul a F.zero) = F.add (F.mul a F.zero) F.zero
    rw [← F.left_distrib, F.zero_add, F.add_comm, F.zero_add]
  exact add_left_cancel h

instance crOF (F : OrderedField) : CommRing F.carrier :=
  { acgOF F with
    mul := F.mul
    one := F.one
    mul_assoc := F.mul_assoc
    one_mul := F.one_mul
    mul_one := fun a => by
      show F.mul a F.one = a
      rw [F.mul_comm]; exact F.one_mul a
    zero_mul := fun a => by
      show F.mul F.zero a = F.zero
      rw [F.mul_comm]; exact mul_zero_OF F a
    mul_zero := mul_zero_OF F
    left_distrib := F.left_distrib
    right_distrib := fun a b c => by
      show F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c)
      rw [F.mul_comm, F.left_distrib, F.mul_comm c, F.mul_comm c]
    mul_comm := F.mul_comm }

noncomputable def invOF (F : OrderedField) (a : F.carrier) : F.carrier :=
  @ite _ (a = F.zero) (Classical.propDecidable _) F.zero (F.inv a)

noncomputable instance fldOF (F : OrderedField) : Field F.carrier :=
  { crOF F with
    inv := invOF F
    exists_pair_ne := ⟨F.zero, F.one, fun h => F.one_ne_zero h.symm⟩
    mul_inv_cancel := fun a ha => by
      show F.mul a (invOF F a) = F.one
      have ha' : a ≠ F.zero := ha
      unfold invOF
      rw [if_neg ha']
      exact F.mul_inv_cancel ha'
    inv_zero := by
      show invOF F F.zero = F.zero
      unfold invOF
      rw [if_pos rfl]
    nnqsmul := _
    qsmul := _ }

theorem lt_trichotomy_OF (F : OrderedField) (a b : F.carrier) :
    F.lt a b ∨ a = b ∨ F.lt b a := F.lt_trichotomy a b

noncomputable instance loOF (F : OrderedField) : LinearOrder F.carrier where
  le a b := F.lt a b ∨ a = b
  lt := F.lt
  le_refl a := Or.inr rfl
  le_trans a b c hab hbc := by
    rcases hab with h1 | rfl
    · rcases hbc with h2 | rfl
      · exact Or.inl (F.lt_trans h1 h2)
      · exact Or.inl h1
    · exact hbc
  le_antisymm a b hab hba := by
    rcases hab with h1 | h1
    · rcases hba with h2 | h2
      · exact absurd (F.lt_trans h1 h2) (F.lt_irrefl a)
      · exact h2.symm
    · exact h1
  le_total a b := by
    rcases F.lt_trichotomy a b with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inl h, ?_⟩
      rintro (h2 | rfl)
      · exact F.lt_irrefl a (F.lt_trans h h2)
      · exact F.lt_irrefl b h
    · rintro ⟨h1 | rfl, h2⟩
      · exact h1
      · exact absurd (Or.inr rfl) h2
  toDecidableLE := Classical.decRel _

instance ioamOF (F : OrderedField) : IsOrderedAddMonoid F.carrier where
  add_le_add_left a b h c := by
    rcases h with h | rfl
    · left
      show F.lt (F.add a c) (F.add b c)
      rw [F.add_comm a, F.add_comm b]
      exact F.add_lt_add_left h c
    · exact le_rfl

instance zloOF (F : OrderedField) : ZeroLEOneClass F.carrier where
  zero_le_one := Or.inl F.zero_lt_one

instance isorOF (F : OrderedField) : IsStrictOrderedRing F.carrier :=
  IsStrictOrderedRing.of_mul_pos (fun _ _ ha hb => F.mul_pos ha hb)

@[simp] theorem add_eq (F : OrderedField) (a b : F.carrier) : F.add a b = a + b := rfl
@[simp] theorem mul_eq (F : OrderedField) (a b : F.carrier) : F.mul a b = a * b := rfl
@[simp] theorem neg_eq (F : OrderedField) (a : F.carrier) : F.neg a = -a := rfl
@[simp] theorem zero_eq (F : OrderedField) : F.zero = 0 := rfl
@[simp] theorem one_eq (F : OrderedField) : F.one = 1 := rfl
@[simp] theorem lt_eq (F : OrderedField) (a b : F.carrier) : F.lt a b ↔ a < b := Iff.rfl
@[simp] theorem subF_eq (F : OrderedField) (a b : F.carrier) : subF F a b = a - b :=
  (sub_eq_add_neg a b).symm
@[simp] theorem leF_eq (F : OrderedField) (a b : F.carrier) : leF F a b ↔ a ≤ b := Iff.rfl
@[simp] theorem sqF_eq (F : OrderedField) (a : F.carrier) : sqF F a = a * a := rfl
@[simp] theorem twoF_eq (F : OrderedField) : twoF F = 2 := one_add_one_eq_two
theorem inv_eq (F : OrderedField) (a : F.carrier) (h : a ≠ 0) : F.inv a = a⁻¹ := by
  show F.inv a = invOF F a
  unfold invOF
  rw [if_neg (show a ≠ F.zero from h)]


end OMA.X292671
namespace OMA.X292671
open OMA.S_mo_292671

section P1
variable {F : OrderedField}

theorem cs_bounds (u1 u2 w1 w2 r1 r2 : F.carrier) (h1 : 0 < r1) (h2 : 0 < r2)
    (hu : u1 * u1 + u2 * u2 = r1 * r1) (hw : w1 * w1 + w2 * w2 = r2 * r2) :
    -(r1 * r2) ≤ u1 * w1 + u2 * w2 ∧ u1 * w1 + u2 * w2 ≤ r1 * r2 := by
  have key : (u1 * w1 + u2 * w2) * (u1 * w1 + u2 * w2) + (u1 * w2 - u2 * w1) * (u1 * w2 - u2 * w1)
      = (r1 * r2) * (r1 * r2) := by
    rw [show (r1 * r2) * (r1 * r2) = (r1 * r1) * (r2 * r2) by ring, ← hu, ← hw]; ring
  have hp : 0 < r1 * r2 := mul_pos h1 h2
  have hsq : (u1 * w1 + u2 * w2) * (u1 * w1 + u2 * w2) ≤ (r1 * r2) * (r1 * r2) := by
    nlinarith [mul_self_nonneg (u1 * w2 - u2 * w1)]
  constructor <;> nlinarith

theorem sumsq_zero (a b : F.carrier) (h : a * a + b * b = 0) : a = 0 ∧ b = 0 :=
  mul_self_add_mul_self_eq_zero.mp h

theorem on_iff (c : Circle F) (p : Pt2 F) :
    OnCircle c p ↔ (p.1 - c.cx) * (p.1 - c.cx) + (p.2 - c.cy) * (p.2 - c.cy) = c.rad * c.rad :=
  Iff.rfl

theorem dist_eq (c₁ c₂ : Circle F) : distSq F c₁.center c₂.center =
    (c₁.cx - c₂.cx) * (c₁.cx - c₂.cx) + (c₁.cy - c₂.cy) * (c₁.cy - c₂.cy) := rfl

theorem rel_iff (c₁ c₂ : Circle F) (r : Rel2) : HasRel2 c₁ c₂ r ↔
    match r with
    | .extDisj => (c₁.rad + c₂.rad) * (c₁.rad + c₂.rad) < distSq F c₁.center c₂.center
    | .transverse => (c₁.rad - c₂.rad) * (c₁.rad - c₂.rad) < distSq F c₁.center c₂.center ∧
        distSq F c₁.center c₂.center < (c₁.rad + c₂.rad) * (c₁.rad + c₂.rad)
    | .nested12 => c₂.rad < c₁.rad ∧
        distSq F c₁.center c₂.center < (c₁.rad - c₂.rad) * (c₁.rad - c₂.rad)
    | .nested21 => c₁.rad < c₂.rad ∧
        distSq F c₁.center c₂.center < (c₁.rad - c₂.rad) * (c₁.rad - c₂.rad)
    | .extTan => distSq F c₁.center c₂.center = (c₁.rad + c₂.rad) * (c₁.rad + c₂.rad)
    | .intTan12 => c₂.rad < c₁.rad ∧
        distSq F c₁.center c₂.center = (c₁.rad - c₂.rad) * (c₁.rad - c₂.rad)
    | .intTan21 => c₁.rad < c₂.rad ∧
        distSq F c₁.center c₂.center = (c₁.rad - c₂.rad) * (c₁.rad - c₂.rad)
    | .coinc => c₁.cx = c₂.cx ∧ c₁.cy = c₂.cy ∧ c₁.rad = c₂.rad := by
  cases r <;> exact Iff.rfl

/-- linear signature of a relation -/
def sigR (D s t r1 r2 : F.carrier) : Rel2 → Prop
  | .extDisj => s < D
  | .transverse => t < D ∧ D < s
  | .nested12 => r2 < r1 ∧ D < t
  | .nested21 => r1 < r2 ∧ D < t
  | .extTan => D = s
  | .intTan12 => r2 < r1 ∧ D = t
  | .intTan21 => r1 < r2 ∧ D = t
  | .coinc => r1 = r2 ∧ D = 0 ∧ t = 0

theorem rel_sig (c₁ c₂ : Circle F) (r : Rel2) (h : HasRel2 c₁ c₂ r) :
    sigR (distSq F c₁.center c₂.center) ((c₁.rad + c₂.rad) * (c₁.rad + c₂.rad))
      ((c₁.rad - c₂.rad) * (c₁.rad - c₂.rad)) c₁.rad c₂.rad r := by
  rw [rel_iff] at h
  cases r
  all_goals first
    | exact h
    | (obtain ⟨hx, hy, hr⟩ := h
       refine ⟨hr, ?_, ?_⟩
       · rw [dist_eq, hx, hy]; ring
       · rw [hr]; ring)

theorem sig_unique (D s t r1 r2 : F.carrier) (hD : 0 ≤ D) (ht : 0 ≤ t) (hts : t < s)
    (r r' : Rel2) (h : sigR D s t r1 r2 r) (h' : sigR D s t r1 r2 r') : r' = r := by
  cases r <;> cases r' <;> simp only [sigR] at h h' <;>
    first | rfl | (exfalso; (try casesm* _ ∧ _) <;> linarith)

theorem basic_facts (c₁ c₂ : Circle F) :
    0 ≤ distSq F c₁.center c₂.center ∧ 0 ≤ (c₁.rad - c₂.rad) * (c₁.rad - c₂.rad) ∧
    (c₁.rad - c₂.rad) * (c₁.rad - c₂.rad) < (c₁.rad + c₂.rad) * (c₁.rad + c₂.rad) := by
  have h1 : (0 : F.carrier) < c₁.rad := c₁.rad_pos
  have h2 : (0 : F.carrier) < c₂.rad := c₂.rad_pos
  refine ⟨?_, mul_self_nonneg _, ?_⟩
  · rw [dist_eq]; nlinarith [mul_self_nonneg (c₁.cx - c₂.cx), mul_self_nonneg (c₁.cy - c₂.cy)]
  · nlinarith [mul_pos h1 h2]

theorem rel_unique (c₁ c₂ : Circle F) (r r' : Rel2) (h : HasRel2 c₁ c₂ r)
    (h' : HasRel2 c₁ c₂ r') : r' = r := by
  obtain ⟨a, b, c⟩ := basic_facts c₁ c₂
  exact sig_unique _ _ _ _ _ a b c r r' (rel_sig c₁ c₂ r h) (rel_sig c₁ c₂ r' h')

theorem rel_exists (c₁ c₂ : Circle F) : ∃ r, HasRel2 c₁ c₂ r := by
  obtain ⟨hD, ht, hts⟩ := basic_facts c₁ c₂
  rcases lt_trichotomy (distSq F c₁.center c₂.center) ((c₁.rad - c₂.rad) * (c₁.rad - c₂.rad))
    with h | h | h
  · rcases lt_trichotomy c₁.rad c₂.rad with h2 | h2 | h2
    · exact ⟨.nested21, (rel_iff _ _ _).mpr ⟨h2, h⟩⟩
    · exfalso; rw [h2, sub_self, mul_zero] at h; linarith
    · exact ⟨.nested12, (rel_iff _ _ _).mpr ⟨h2, h⟩⟩
  · rcases lt_trichotomy c₁.rad c₂.rad with h2 | h2 | h2
    · exact ⟨.intTan21, (rel_iff _ _ _).mpr ⟨h2, h⟩⟩
    · refine ⟨.coinc, (rel_iff _ _ _).mpr ⟨?_, ?_, h2⟩⟩
      · rw [h2, sub_self, mul_zero, dist_eq] at h
        have := (sumsq_zero _ _ h).1
        exact sub_eq_zero.mp this
      · rw [h2, sub_self, mul_zero, dist_eq] at h
        have := (sumsq_zero _ _ h).2
        exact sub_eq_zero.mp this
    · exact ⟨.intTan12, (rel_iff _ _ _).mpr ⟨h2, h⟩⟩
  · rcases lt_trichotomy (distSq F c₁.center c₂.center) ((c₁.rad + c₂.rad) * (c₁.rad + c₂.rad))
      with h3 | h3 | h3
    · exact ⟨.transverse, (rel_iff _ _ _).mpr ⟨h, h3⟩⟩
    · exact ⟨.extTan, (rel_iff _ _ _).mpr h3⟩
    · exact ⟨.extDisj, (rel_iff _ _ _).mpr h3⟩

theorem tanDisc_eq (c₁ c₂ : Circle F) : tanDisc c₁ c₂ =
    (distSq F c₁.center c₂.center - (c₁.rad + c₂.rad) * (c₁.rad + c₂.rad)) *
    (distSq F c₁.center c₂.center - (c₁.rad - c₂.rad) * (c₁.rad - c₂.rad)) := rfl

theorem tanDisc_iff (c₁ c₂ : Circle F) : (tanDisc c₁ c₂ ≠ F.zero) ↔
      (HasRel2 c₁ c₂ .extDisj ∨ HasRel2 c₁ c₂ .transverse ∨
       HasRel2 c₁ c₂ .nested12 ∨ HasRel2 c₁ c₂ .nested21) := by
  rw [zero_eq, tanDisc_eq, mul_ne_zero_iff, sub_ne_zero, sub_ne_zero]
  obtain ⟨r, hr⟩ := rel_exists c₁ c₂
  have hs := rel_sig c₁ c₂ r hr
  obtain ⟨hD, ht, hts⟩ := basic_facts c₁ c₂
  constructor
  · rintro ⟨h1, h2⟩
    cases r
    · exact Or.inl hr
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr (Or.inl hr))
    · exact Or.inr (Or.inr (Or.inr hr))
    · exact absurd hs h1
    · exact absurd hs.2 h2
    · exact absurd hs.2 h2
    · exfalso; apply h2; rw [hs.2.1, hs.2.2]
  · rintro (h | h | h | h) <;> have := rel_sig c₁ c₂ _ h <;> simp only [sigR] at this <;>
      constructor <;> intro e <;> (try casesm* _ ∧ _) <;> linarith

end P1
end OMA.X292671
namespace OMA.X292671
open OMA.S_mo_292671

section P1b
variable {F : OrderedField}

theorem on_both_bounds (c₁ c₂ : Circle F) (p : Pt2 F) (h1 : OnCircle c₁ p) (h2 : OnCircle c₂ p) :
    leF F (sqF F (subF F c₁.rad c₂.rad)) (distSq F c₁.center c₂.center) ∧
      leF F (distSq F c₁.center c₂.center) (sqF F (F.add c₁.rad c₂.rad)) := by
  rw [on_iff] at h1 h2
  have hr1 : (0 : F.carrier) < c₁.rad := c₁.rad_pos
  have hr2 : (0 : F.carrier) < c₂.rad := c₂.rad_pos
  obtain ⟨b1, b2⟩ := cs_bounds _ _ _ _ _ _ hr1 hr2 h1 h2
  simp only [leF_eq, sqF_eq, subF_eq, add_eq, dist_eq]
  constructor <;> nlinarith

theorem extTan_facts (c₁ c₂ : Circle F) (h : HasRel2 c₁ c₂ .extTan) :
    OnCircle c₁ (extTanPt c₁ c₂) ∧ OnCircle c₂ (extTanPt c₁ c₂) ∧
      ∀ p : Pt2 F, OnCircle c₁ p → OnCircle c₂ p → p = extTanPt c₁ c₂ := by
  obtain ⟨x1, y1, r1, hr1⟩ := c₁
  obtain ⟨x2, y2, r2, hr2⟩ := c₂
  have hr1' : (0 : F.carrier) < r1 := hr1
  have hr2' : (0 : F.carrier) < r2 := hr2
  have ht : r1 + r2 ≠ 0 := by positivity
  rw [rel_iff] at h
  simp only [dist_eq] at h
  have hE : extTanPt (⟨x1, y1, r1, hr1⟩ : Circle F) ⟨x2, y2, r2, hr2⟩ =
      ((r2 * x1 + r1 * x2) / (r1 + r2), (r2 * y1 + r1 * y2) / (r1 + r2)) := by
    simp only [extTanPt, add_eq, mul_eq]
    rw [inv_eq F _ ht]
    ext <;> simp only [div_eq_inv_mul]
  rw [hE]
  refine ⟨?_, ?_, ?_⟩
  · rw [on_iff]
    simp only
    field_simp
    linear_combination r1 * r1 * h
  · rw [on_iff]
    simp only
    field_simp
    linear_combination r2 * r2 * h
  · intro p hp1 hp2
    rw [on_iff] at hp1 hp2
    simp only at hp1 hp2
    have hS : (p.1 - x1) * (p.1 - x2) + (p.2 - y1) * (p.2 - y2) = -(r1 * r2) := by
      linear_combination (-1/2 : F.carrier) * h + (1/2 : F.carrier) * hp1 + (1/2 : F.carrier) * hp2
    have hz := sumsq_zero (r2 * (p.1 - x1) + r1 * (p.1 - x2)) (r2 * (p.2 - y1) + r1 * (p.2 - y2))
      (by linear_combination r2 * r2 * hp1 + r1 * r1 * hp2 + 2 * r1 * r2 * hS)
    ext
    · simp only
      field_simp
      linear_combination hz.1
    · simp only
      field_simp
      linear_combination hz.2

theorem intTan_facts (c₁ c₂ : Circle F)
    (h : HasRel2 c₁ c₂ .intTan12 ∨ HasRel2 c₁ c₂ .intTan21) :
    OnCircle c₁ (intTanPt c₁ c₂) ∧ OnCircle c₂ (intTanPt c₁ c₂) ∧
      ∀ p : Pt2 F, OnCircle c₁ p → OnCircle c₂ p → p = intTanPt c₁ c₂ := by
  obtain ⟨x1, y1, r1, hr1⟩ := c₁
  obtain ⟨x2, y2, r2, hr2⟩ := c₂
  have hr1' : (0 : F.carrier) < r1 := hr1
  have hr2' : (0 : F.carrier) < r2 := hr2
  rw [rel_iff, rel_iff] at h
  simp only [dist_eq] at h
  have ht : r1 - r2 ≠ 0 := by
    rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact sub_ne_zero.mpr (ne_of_gt h1)
    · exact sub_ne_zero.mpr (ne_of_lt h1)
  have h' : (x1 - x2) * (x1 - x2) + (y1 - y2) * (y1 - y2) = (r1 - r2) * (r1 - r2) := by
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h
  have hE : intTanPt (⟨x1, y1, r1, hr1⟩ : Circle F) ⟨x2, y2, r2, hr2⟩ =
      ((r1 * x2 - r2 * x1) / (r1 - r2), (r1 * y2 - r2 * y1) / (r1 - r2)) := by
    simp only [intTanPt, subF_eq, mul_eq]
    rw [inv_eq F _ ht]
    ext <;> simp only [div_eq_inv_mul]
  rw [hE]
  refine ⟨?_, ?_, ?_⟩
  · rw [on_iff]
    simp only
    field_simp
    linear_combination r1 * r1 * h'
  · rw [on_iff]
    simp only
    field_simp
    linear_combination r2 * r2 * h'
  · intro p hp1 hp2
    rw [on_iff] at hp1 hp2
    simp only at hp1 hp2
    have hS : (p.1 - x1) * (p.1 - x2) + (p.2 - y1) * (p.2 - y2) = r1 * r2 := by
      linear_combination (-1/2 : F.carrier) * h' + (1/2 : F.carrier) * hp1 + (1/2 : F.carrier) * hp2
    have hz := sumsq_zero (r2 * (p.1 - x1) - r1 * (p.1 - x2)) (r2 * (p.2 - y1) - r1 * (p.2 - y2))
      (by linear_combination r2 * r2 * hp1 + r1 * r1 * hp2 - 2 * r1 * r2 * hS)
    ext
    · simp only
      field_simp
      linear_combination -hz.1
    · simp only
      field_simp
      linear_combination -hz.2

theorem pillar1 : Pillar1PairwiseTangencyAndC2Partition := by
  intro F c₁ c₂
  refine ⟨fun p h1 h2 => on_both_bounds c₁ c₂ p h1 h2, extTan_facts c₁ c₂, intTan_facts c₁ c₂,
    ?_, tanDisc_iff c₁ c₂⟩
  obtain ⟨r, hr⟩ := rel_exists c₁ c₂
  exact ⟨r, hr, fun r' h' => rel_unique c₁ c₂ r r' hr h'⟩

end P1b
end OMA.X292671
namespace OMA.X292671
open OMA.S_mo_292671

section P2
variable {F : OrderedField}

theorem power_eq (c : Circle F) (p : Pt2 F) : circlePower c p =
    (p.1 - c.cx) * (p.1 - c.cx) + (p.2 - c.cy) * (p.2 - c.cy) - c.rad * c.rad := rfl

theorem on_iff_power (c : Circle F) (p : Pt2 F) : OnCircle c p ↔ circlePower c p = 0 := by
  rw [on_iff, power_eq, sub_eq_zero]

theorem radAxis (c₁ c₂ : Circle F) (p : Pt2 F) :
    subF F (circlePower c₁ p) (circlePower c₂ p) = radicalAxisFun c₁ c₂ p := by
  simp only [subF_eq, power_eq, radicalAxisFun, radicalRHS, add_eq, mul_eq, sqF_eq, twoF_eq]
  ring

theorem pillar2 : Pillar2RadicalCenterAndTripleLocus := by
  intro F c₁ c₂ c₃
  refine ⟨radAxis c₁ c₂, ?_⟩
  intro hdet
  obtain ⟨x1, y1, r1, hr1⟩ := c₁
  obtain ⟨x2, y2, r2, hr2⟩ := c₂
  obtain ⟨x3, y3, r3, hr3⟩ := c₃
  have hdet' : (x2 - x1) * (y3 - y1) - (x3 - x1) * (y2 - y1) ≠ 0 := hdet
  have hD : 2 * (x2 - x1) * (2 * (y3 - y1)) - 2 * (x3 - x1) * (2 * (y2 - y1)) ≠ 0 := by
    have : 2 * (x2 - x1) * (2 * (y3 - y1)) - 2 * (x3 - x1) * (2 * (y2 - y1)) =
      4 * ((x2 - x1) * (y3 - y1) - (x3 - x1) * (y2 - y1)) := by ring
    rw [this]
    exact mul_ne_zero (by norm_num) hdet'
  set k1 := (x2 * x2 + y2 * y2 - r2 * r2) - (x1 * x1 + y1 * y1 - r1 * r1) with hk1
  set k2 := (x3 * x3 + y3 * y3 - r3 * r3) - (x1 * x1 + y1 * y1 - r1 * r1) with hk2
  set Dt := 2 * (x2 - x1) * (2 * (y3 - y1)) - 2 * (x3 - x1) * (2 * (y2 - y1)) with hDt
  have hR : radicalCenter (⟨x1, y1, r1, hr1⟩ : Circle F) ⟨x2, y2, r2, hr2⟩ ⟨x3, y3, r3, hr3⟩ =
      ((k1 * (2 * (y3 - y1)) - k2 * (2 * (y2 - y1))) / Dt,
       (2 * (x2 - x1) * k2 - 2 * (x3 - x1) * k1) / Dt) := by
    simp only [radicalCenter, radicalRHS, subF_eq, add_eq, mul_eq, sqF_eq, twoF_eq]
    rw [inv_eq F _ hD]
    ext <;> simp only [div_eq_inv_mul] <;> rfl
  simp only
  rw [hR]
  have e12 : circlePower (⟨x1, y1, r1, hr1⟩ : Circle F)
      ((k1 * (2 * (y3 - y1)) - k2 * (2 * (y2 - y1))) / Dt,
       (2 * (x2 - x1) * k2 - 2 * (x3 - x1) * k1) / Dt) =
      circlePower (⟨x2, y2, r2, hr2⟩ : Circle F)
      ((k1 * (2 * (y3 - y1)) - k2 * (2 * (y2 - y1))) / Dt,
       (2 * (x2 - x1) * k2 - 2 * (x3 - x1) * k1) / Dt) := by
    simp only [power_eq]
    field_simp
    ring
  have e13 : circlePower (⟨x1, y1, r1, hr1⟩ : Circle F)
      ((k1 * (2 * (y3 - y1)) - k2 * (2 * (y2 - y1))) / Dt,
       (2 * (x2 - x1) * k2 - 2 * (x3 - x1) * k1) / Dt) =
      circlePower (⟨x3, y3, r3, hr3⟩ : Circle F)
      ((k1 * (2 * (y3 - y1)) - k2 * (2 * (y2 - y1))) / Dt,
       (2 * (x2 - x1) * k2 - 2 * (x3 - x1) * k1) / Dt) := by
    simp only [power_eq]
    field_simp
    ring
  have huniq : ∀ p : Pt2 F, OnCircle (⟨x1, y1, r1, hr1⟩ : Circle F) p →
      OnCircle (⟨x2, y2, r2, hr2⟩ : Circle F) p → OnCircle (⟨x3, y3, r3, hr3⟩ : Circle F) p →
      p = ((k1 * (2 * (y3 - y1)) - k2 * (2 * (y2 - y1))) / Dt,
       (2 * (x2 - x1) * k2 - 2 * (x3 - x1) * k1) / Dt) := by
    intro p h1 h2 h3
    rw [on_iff] at h1 h2 h3
    simp only at h1 h2 h3
    ext
    · simp only
      field_simp
      linear_combination (2 * (y3 - y1)) * (h1 - h2) - (2 * (y2 - y1)) * (h1 - h3)
    · simp only
      field_simp
      linear_combination (2 * (x2 - x1)) * (h1 - h3) - (2 * (x3 - x1)) * (h1 - h2)
  refine ⟨e12, e13, ⟨?_, ?_⟩, huniq⟩
  · rintro ⟨p, h1, h2, h3⟩
    rw [← huniq p h1 h2 h3]
    exact (on_iff_power _ _).mp h1
  · intro h0
    refine ⟨_, (on_iff_power _ _).mpr h0, (on_iff_power _ _).mpr (e12 ▸ h0),
      (on_iff_power _ _).mpr (e13 ▸ h0)⟩

end P2
end OMA.X292671
namespace OMA.X292671
open OMA.S_mo_292671

section P3
variable {F : OrderedField}

theorem scl_lt {L a b : F.carrier} (hL : 0 < L) : L * a < L * b ↔ a < b :=
  ⟨fun h => by nlinarith, fun h => by nlinarith⟩

theorem scl_eq {L a b : F.carrier} (hL : 0 < L) : L * a = L * b ↔ a = b :=
  ⟨fun h => mul_left_cancel₀ (ne_of_gt hL) h, fun h => by rw [h]⟩

theorem rel_scale (c₁ c₂ c₁' c₂' : Circle F) (lam : F.carrier) (hl : 0 < lam)
    (hD : distSq F c₁'.center c₂'.center = lam * lam * distSq F c₁.center c₂.center)
    (hr1 : c₁'.rad = lam * c₁.rad) (hr2 : c₂'.rad = lam * c₂.rad)
    (hco : c₁'.cx = c₂'.cx ∧ c₁'.cy = c₂'.cy ↔ c₁.cx = c₂.cx ∧ c₁.cy = c₂.cy) (r : Rel2) :
    HasRel2 c₁' c₂' r ↔ HasRel2 c₁ c₂ r := by
  have hL : 0 < lam * lam := mul_pos hl hl
  have es : (lam * c₁.rad + lam * c₂.rad) * (lam * c₁.rad + lam * c₂.rad) =
    lam * lam * ((c₁.rad + c₂.rad) * (c₁.rad + c₂.rad)) := by ring
  have et : (lam * c₁.rad - lam * c₂.rad) * (lam * c₁.rad - lam * c₂.rad) =
    lam * lam * ((c₁.rad - c₂.rad) * (c₁.rad - c₂.rad)) := by ring
  rw [rel_iff, rel_iff]
  cases r
  · simp only; rw [hD, hr1, hr2, es, scl_lt hL]
  · simp only; rw [hD, hr1, hr2, es, et, scl_lt hL, scl_lt hL]
  · simp only; rw [hD, hr1, hr2, et, scl_lt hL, scl_lt hl]
  · simp only; rw [hD, hr1, hr2, et, scl_lt hL, scl_lt hl]
  · simp only; rw [hD, hr1, hr2, es, scl_eq hL]
  · simp only; rw [hD, hr1, hr2, et, scl_eq hL, scl_lt hl]
  · simp only; rw [hD, hr1, hr2, et, scl_eq hL, scl_lt hl]
  · simp only; rw [hr1, hr2, scl_eq hl]
    constructor
    · rintro ⟨a, b, c⟩
      obtain ⟨a', b'⟩ := hco.mp ⟨a, b⟩
      exact ⟨a', b', c⟩
    · rintro ⟨a, b, c⟩
      obtain ⟨a', b'⟩ := hco.mpr ⟨a, b⟩
      exact ⟨a', b', c⟩

theorem simDist (S : PlaneSimilarity F) (p q : Pt2 F) :
    distSq F (S.actPt p) (S.actPt q) = S.scale * S.scale * distSq F p q := by
  have c0 : S.m00 * S.m00 + S.m10 * S.m10 = 1 := S.col0_norm
  have c1 : S.m01 * S.m01 + S.m11 * S.m11 = 1 := S.col1_norm
  have c2 : S.m00 * S.m01 + S.m10 * S.m11 = 0 := S.cols_orth
  simp only [distSq, PlaneSimilarity.actPt, sqF_eq, subF_eq, add_eq, mul_eq]
  linear_combination (S.scale * S.scale * ((p.1 - q.1) * (p.1 - q.1))) * c0 +
    (S.scale * S.scale * ((p.2 - q.2) * (p.2 - q.2))) * c1 +
    (2 * S.scale * S.scale * ((p.1 - q.1) * (p.2 - q.2))) * c2

theorem distSq_eq (p q : Pt2 F) : distSq F p q =
    (p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2) := rfl

theorem simInj (S : PlaneSimilarity F) (p q : Pt2 F) :
    (S.actPt p).1 = (S.actPt q).1 ∧ (S.actPt p).2 = (S.actPt q).2 ↔ p.1 = q.1 ∧ p.2 = q.2 := by
  constructor
  · rintro ⟨a, b⟩
    have h := simDist S p q
    rw [distSq_eq (S.actPt p), a, b] at h
    simp only [sub_self, mul_zero, add_zero] at h
    have hl : (0 : F.carrier) < S.scale := S.scale_pos
    have h0 : distSq F p q = 0 := by
      have := h.symm
      rcases mul_eq_zero.mp this with h1 | h1
      · exfalso; have := mul_pos hl hl; rw [h1] at this; exact lt_irrefl _ this
      · exact h1
    rw [distSq_eq] at h0
    obtain ⟨h1, h2⟩ := sumsq_zero _ _ h0
    exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩
  · rintro ⟨a, b⟩
    have : p = q := Prod.ext a b
    rw [this]; exact ⟨rfl, rfl⟩

theorem act_center (S : PlaneSimilarity F) (c : Circle F) :
    (S.actCircle c).center = S.actPt c.center := rfl

theorem sim_rel (S : PlaneSimilarity F) (c₁ c₂ : Circle F) (r : Rel2) :
    HasRel2 (S.actCircle c₁) (S.actCircle c₂) r ↔ HasRel2 c₁ c₂ r := by
  apply rel_scale _ _ _ _ S.scale S.scale_pos
  · rw [act_center, act_center, simDist]
  · rfl
  · rfl
  · exact simInj S c₁.center c₂.center

theorem sim_on (S : PlaneSimilarity F) (c : Circle F) (p : Pt2 F) (h : OnCircle c p) :
    OnCircle (S.actCircle c) (S.actPt p) := by
  unfold OnCircle at *
  rw [act_center, simDist, h]
  show S.scale * S.scale * (c.rad * c.rad) = S.scale * c.rad * (S.scale * c.rad)
  ring

theorem cyclo (c₁ c₂ : Circle F) : cyclographicNormSq c₁ c₂ = F.zero ↔
      (HasRel2 c₁ c₂ .intTan12 ∨ HasRel2 c₁ c₂ .intTan21 ∨ HasRel2 c₁ c₂ .coinc) := by
  show distSq F c₁.center c₂.center - (c₁.rad - c₂.rad) * (c₁.rad - c₂.rad) = 0 ↔ _
  rw [sub_eq_zero]
  constructor
  · intro h
    rcases lt_trichotomy c₁.rad c₂.rad with h2 | h2 | h2
    · exact Or.inr (Or.inl ((rel_iff _ _ _).mpr ⟨h2, h⟩))
    · refine Or.inr (Or.inr ((rel_iff _ _ _).mpr ⟨?_, ?_, h2⟩))
      · rw [h2, sub_self, mul_zero, dist_eq] at h
        exact sub_eq_zero.mp (sumsq_zero _ _ h).1
      · rw [h2, sub_self, mul_zero, dist_eq] at h
        exact sub_eq_zero.mp (sumsq_zero _ _ h).2
    · exact Or.inl ((rel_iff _ _ _).mpr ⟨h2, h⟩)
  · rintro (h | h | h)
    · exact ((rel_iff _ _ _).mp h).2
    · exact ((rel_iff _ _ _).mp h).2
    · have := rel_sig _ _ _ h
      simp only [sigR] at this
      rw [this.2.1, this.2.2]

end P3
end OMA.X292671
namespace OMA.X292671
open OMA.S_mo_292671

section P3b
variable {F : OrderedField}

theorem sq_pert (x α ε : F.carrier) (hα : |α| ≤ 2 * ε) (hε : ε ≤ 1) :
    |(x + α) * (x + α) - x * x| ≤ 2 * ε * (2 * |x| + 2) := by
  have e : (x + α) * (x + α) - x * x = α * (2 * x + α) := by ring
  rw [e, abs_mul]
  have h2 : |2 * x + α| ≤ 2 * |x| + 2 := by
    calc |2 * x + α| ≤ |2 * x| + |α| := abs_add_le _ _
      _ = 2 * |x| + |α| := by rw [abs_mul, abs_two]
      _ ≤ 2 * |x| + 2 := by linarith
  exact mul_le_mul hα h2 (abs_nonneg _) (by linarith [abs_nonneg α])

theorem near_abs {ε : F.carrier} {c c' : Circle F} (h : CircleNear ε c c') :
    |c'.cx - c.cx| < ε ∧ |c'.cy - c.cy| < ε ∧ |c'.rad - c.rad| < ε := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [lt_eq, neg_eq, subF_eq] at h1 h2 h3 h4 h5 h6
  exact ⟨abs_lt.mpr ⟨h1, h2⟩, abs_lt.mpr ⟨h3, h4⟩, abs_lt.mpr ⟨h5, h6⟩⟩

theorem near_mono {ε δ : F.carrier} {c c' : Circle F} (h : CircleNear ε c c') (hd : ε ≤ δ) :
    CircleNear δ c c' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [CircleNear, lt_eq, neg_eq, subF_eq] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem diff_abs (a a' b b' ε : F.carrier) (ha : |a' - a| < ε) (hb : |b' - b| < ε) :
    |(a' - b') - (a - b)| ≤ 2 * ε := by
  have : (a' - b') - (a - b) = (a' - a) - (b' - b) := by ring
  rw [this]
  have := abs_sub (a' - a) (b' - b)
  linarith

theorem sum_abs (a a' b b' ε : F.carrier) (ha : |a' - a| < ε) (hb : |b' - b| < ε) :
    |(a' + b') - (a + b)| ≤ 2 * ε := by
  have : (a' + b') - (a + b) = (a' - a) + (b' - b) := by ring
  rw [this]
  have := abs_add_le (a' - a) (b' - b)
  linarith

/-- perturbation constant -/
noncomputable def pK (c₁ c₂ : Circle F) : F.carrier :=
  4 * (|c₁.cx - c₂.cx| + |c₁.cy - c₂.cy| + |c₁.rad + c₂.rad| + |c₁.rad - c₂.rad|) + 20

theorem pK_pos (c₁ c₂ : Circle F) : 0 < pK c₁ c₂ := by
  unfold pK
  have := abs_nonneg (c₁.cx - c₂.cx); have := abs_nonneg (c₁.cy - c₂.cy)
  have := abs_nonneg (c₁.rad + c₂.rad); have := abs_nonneg (c₁.rad - c₂.rad)
  linarith

theorem pert_bounds (c₁ c₂ c₁' c₂' : Circle F) (ε : F.carrier) (hε1 : ε ≤ 1)
    (hn1 : CircleNear ε c₁ c₁') (hn2 : CircleNear ε c₂ c₂') :
    |(distSq F c₁'.center c₂'.center - (c₁'.rad + c₂'.rad) * (c₁'.rad + c₂'.rad)) -
      (distSq F c₁.center c₂.center - (c₁.rad + c₂.rad) * (c₁.rad + c₂.rad))| ≤ pK c₁ c₂ * ε ∧
    |(distSq F c₁'.center c₂'.center - (c₁'.rad - c₂'.rad) * (c₁'.rad - c₂'.rad)) -
      (distSq F c₁.center c₂.center - (c₁.rad - c₂.rad) * (c₁.rad - c₂.rad))| ≤ pK c₁ c₂ * ε ∧
    |(c₁'.rad - c₂'.rad) - (c₁.rad - c₂.rad)| ≤ pK c₁ c₂ * ε := by
  obtain ⟨a1, b1, r1⟩ := near_abs hn1
  obtain ⟨a2, b2, r2⟩ := near_abs hn2
  have hε0 : 0 ≤ ε := by linarith [abs_nonneg (c₁'.cx - c₁.cx)]
  have hx := diff_abs _ _ _ _ _ a1 a2
  have hy := diff_abs _ _ _ _ _ b1 b2
  have hs := sum_abs _ _ _ _ _ r1 r2
  have ht := diff_abs _ _ _ _ _ r1 r2
  have qx := sq_pert (c₁.cx - c₂.cx) ((c₁'.cx - c₂'.cx) - (c₁.cx - c₂.cx)) ε hx hε1
  have qy := sq_pert (c₁.cy - c₂.cy) ((c₁'.cy - c₂'.cy) - (c₁.cy - c₂.cy)) ε hy hε1
  have qs := sq_pert (c₁.rad + c₂.rad) ((c₁'.rad + c₂'.rad) - (c₁.rad + c₂.rad)) ε hs hε1
  have qt := sq_pert (c₁.rad - c₂.rad) ((c₁'.rad - c₂'.rad) - (c₁.rad - c₂.rad)) ε ht hε1
  simp only [add_sub_cancel] at qx qy qs qt
  rw [dist_eq, dist_eq]
  have hK : pK c₁ c₂ * ε = 2 * ε * (2 * |c₁.cx - c₂.cx| + 2) + 2 * ε * (2 * |c₁.cy - c₂.cy| + 2)
      + 2 * ε * (2 * |c₁.rad + c₂.rad| + 2) + 2 * ε * (2 * |c₁.rad - c₂.rad| + 2) + 4 * ε := by
    unfold pK; ring
  have nn1 : 0 ≤ 2 * ε * (2 * |c₁.rad - c₂.rad| + 2) := by
    have := abs_nonneg (c₁.rad - c₂.rad); positivity
  have nn2 : 0 ≤ 2 * ε * (2 * |c₁.rad + c₂.rad| + 2) := by
    have := abs_nonneg (c₁.rad + c₂.rad); positivity
  have nn3 : 0 ≤ 2 * ε * (2 * |c₁.cx - c₂.cx| + 2) := by
    have := abs_nonneg (c₁.cx - c₂.cx); positivity
  have nn4 : 0 ≤ 2 * ε * (2 * |c₁.cy - c₂.cy| + 2) := by
    have := abs_nonneg (c₁.cy - c₂.cy); positivity
  refine ⟨?_, ?_, ?_⟩
  · have e : (c₁'.cx - c₂'.cx) * (c₁'.cx - c₂'.cx) + (c₁'.cy - c₂'.cy) * (c₁'.cy - c₂'.cy) -
        (c₁'.rad + c₂'.rad) * (c₁'.rad + c₂'.rad) -
        ((c₁.cx - c₂.cx) * (c₁.cx - c₂.cx) + (c₁.cy - c₂.cy) * (c₁.cy - c₂.cy) -
        (c₁.rad + c₂.rad) * (c₁.rad + c₂.rad)) =
        ((c₁'.cx - c₂'.cx) * (c₁'.cx - c₂'.cx) - (c₁.cx - c₂.cx) * (c₁.cx - c₂.cx)) +
        ((c₁'.cy - c₂'.cy) * (c₁'.cy - c₂'.cy) - (c₁.cy - c₂.cy) * (c₁.cy - c₂.cy)) -
        ((c₁'.rad + c₂'.rad) * (c₁'.rad + c₂'.rad) - (c₁.rad + c₂.rad) * (c₁.rad + c₂.rad)) := by
      ring
    rw [e]
    have := abs_sub (((c₁'.cx - c₂'.cx) * (c₁'.cx - c₂'.cx) - (c₁.cx - c₂.cx) * (c₁.cx - c₂.cx)) +
        ((c₁'.cy - c₂'.cy) * (c₁'.cy - c₂'.cy) - (c₁.cy - c₂.cy) * (c₁.cy - c₂.cy)))
        ((c₁'.rad + c₂'.rad) * (c₁'.rad + c₂'.rad) - (c₁.rad + c₂.rad) * (c₁.rad + c₂.rad))
    have := abs_add_le ((c₁'.cx - c₂'.cx) * (c₁'.cx - c₂'.cx) - (c₁.cx - c₂.cx) * (c₁.cx - c₂.cx))
        ((c₁'.cy - c₂'.cy) * (c₁'.cy - c₂'.cy) - (c₁.cy - c₂.cy) * (c₁.cy - c₂.cy))
    linarith
  · have e : (c₁'.cx - c₂'.cx) * (c₁'.cx - c₂'.cx) + (c₁'.cy - c₂'.cy) * (c₁'.cy - c₂'.cy) -
        (c₁'.rad - c₂'.rad) * (c₁'.rad - c₂'.rad) -
        ((c₁.cx - c₂.cx) * (c₁.cx - c₂.cx) + (c₁.cy - c₂.cy) * (c₁.cy - c₂.cy) -
        (c₁.rad - c₂.rad) * (c₁.rad - c₂.rad)) =
        ((c₁'.cx - c₂'.cx) * (c₁'.cx - c₂'.cx) - (c₁.cx - c₂.cx) * (c₁.cx - c₂.cx)) +
        ((c₁'.cy - c₂'.cy) * (c₁'.cy - c₂'.cy) - (c₁.cy - c₂.cy) * (c₁.cy - c₂.cy)) -
        ((c₁'.rad - c₂'.rad) * (c₁'.rad - c₂'.rad) - (c₁.rad - c₂.rad) * (c₁.rad - c₂.rad)) := by
      ring
    rw [e]
    have := abs_sub (((c₁'.cx - c₂'.cx) * (c₁'.cx - c₂'.cx) - (c₁.cx - c₂.cx) * (c₁.cx - c₂.cx)) +
        ((c₁'.cy - c₂'.cy) * (c₁'.cy - c₂'.cy) - (c₁.cy - c₂.cy) * (c₁.cy - c₂.cy)))
        ((c₁'.rad - c₂'.rad) * (c₁'.rad - c₂'.rad) - (c₁.rad - c₂.rad) * (c₁.rad - c₂.rad))
    have := abs_add_le ((c₁'.cx - c₂'.cx) * (c₁'.cx - c₂'.cx) - (c₁.cx - c₂.cx) * (c₁.cx - c₂.cx))
        ((c₁'.cy - c₂'.cy) * (c₁'.cy - c₂'.cy) - (c₁.cy - c₂.cy) * (c₁.cy - c₂.cy))
    linarith
  · linarith

theorem eps_choice (m K : F.carrier) (hm : 0 < m) (hK : 0 < K) :
    ∃ ε : F.carrier, 0 < ε ∧ ε ≤ 1 ∧ K * ε < m := by
  refine ⟨min 1 (m / (2 * K)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
  have h1 : min 1 (m / (2 * K)) ≤ m / (2 * K) := min_le_right _ _
  have h2 : K * (m / (2 * K)) = m / 2 := by field_simp
  have h3 : K * min 1 (m / (2 * K)) ≤ K * (m / (2 * K)) := mul_le_mul_of_nonneg_left h1 hK.le
  linarith

theorem open_persist (c₁ c₂ : Circle F) (tr : tanDisc c₁ c₂ ≠ F.zero) :
    ∃ ε : F.carrier, 0 < ε ∧ ∀ c₁' c₂' : Circle F, CircleNear ε c₁ c₁' → CircleNear ε c₂ c₂' →
      ∀ r, HasRel2 c₁ c₂ r → HasRel2 c₁' c₂' r := by
  have hK := pK_pos c₁ c₂
  have key : ∀ r0 : Rel2, HasRel2 c₁ c₂ r0 →
      (∃ ε : F.carrier, 0 < ε ∧ ∀ c₁' c₂' : Circle F, CircleNear ε c₁ c₁' →
        CircleNear ε c₂ c₂' → HasRel2 c₁' c₂' r0) →
      ∃ ε : F.carrier, 0 < ε ∧ ∀ c₁' c₂' : Circle F, CircleNear ε c₁ c₁' →
        CircleNear ε c₂ c₂' → ∀ r, HasRel2 c₁ c₂ r → HasRel2 c₁' c₂' r := by
    intro r0 h0 ⟨ε, hε, hP⟩
    refine ⟨ε, hε, fun c₁' c₂' n1 n2 r hr => ?_⟩
    rw [rel_unique c₁ c₂ r0 r h0 hr]
    exact hP c₁' c₂' n1 n2
  rcases (tanDisc_iff c₁ c₂).mp tr with h | h | h | h
  · refine key _ h ?_
    have hs := (rel_iff _ _ _).mp h
    obtain ⟨ε, hε, hε1, hKε⟩ := eps_choice _ _ (sub_pos.mpr hs) hK
    refine ⟨ε, hε, fun c₁' c₂' n1 n2 => (rel_iff _ _ _).mpr ?_⟩
    obtain ⟨b1, -, -⟩ := pert_bounds c₁ c₂ c₁' c₂' ε hε1 n1 n2
    have := (abs_le.mp b1).1
    linarith
  · refine key _ h ?_
    obtain ⟨hs1, hs2⟩ := (rel_iff _ _ _).mp h
    obtain ⟨ε, hε, hε1, hKε⟩ := eps_choice _ _ (lt_min (sub_pos.mpr hs1) (sub_pos.mpr hs2)) hK
    refine ⟨ε, hε, fun c₁' c₂' n1 n2 => (rel_iff _ _ _).mpr ?_⟩
    obtain ⟨b1, b2, -⟩ := pert_bounds c₁ c₂ c₁' c₂' ε hε1 n1 n2
    have := (abs_le.mp b1).2
    have := (abs_le.mp b2).1
    have := min_le_left (distSq F c₁.center c₂.center - (c₁.rad - c₂.rad) * (c₁.rad - c₂.rad))
      ((c₁.rad + c₂.rad) * (c₁.rad + c₂.rad) - distSq F c₁.center c₂.center)
    have := min_le_right (distSq F c₁.center c₂.center - (c₁.rad - c₂.rad) * (c₁.rad - c₂.rad))
      ((c₁.rad + c₂.rad) * (c₁.rad + c₂.rad) - distSq F c₁.center c₂.center)
    constructor <;> linarith
  · refine key _ h ?_
    obtain ⟨hs1, hs2⟩ := (rel_iff _ _ _).mp h
    obtain ⟨ε, hε, hε1, hKε⟩ := eps_choice _ _ (lt_min (sub_pos.mpr hs1) (sub_pos.mpr hs2)) hK
    refine ⟨ε, hε, fun c₁' c₂' n1 n2 => (rel_iff _ _ _).mpr ?_⟩
    obtain ⟨-, b2, b3⟩ := pert_bounds c₁ c₂ c₁' c₂' ε hε1 n1 n2
    have := (abs_le.mp b2).2
    have := (abs_le.mp b3).1
    have := min_le_left (c₁.rad - c₂.rad)
      ((c₁.rad - c₂.rad) * (c₁.rad - c₂.rad) - distSq F c₁.center c₂.center)
    have := min_le_right (c₁.rad - c₂.rad)
      ((c₁.rad - c₂.rad) * (c₁.rad - c₂.rad) - distSq F c₁.center c₂.center)
    constructor <;> linarith
  · refine key _ h ?_
    obtain ⟨hs1, hs2⟩ := (rel_iff _ _ _).mp h
    obtain ⟨ε, hε, hε1, hKε⟩ := eps_choice _ _ (lt_min (sub_pos.mpr hs1) (sub_pos.mpr hs2)) hK
    refine ⟨ε, hε, fun c₁' c₂' n1 n2 => (rel_iff _ _ _).mpr ?_⟩
    obtain ⟨-, b2, b3⟩ := pert_bounds c₁ c₂ c₁' c₂' ε hε1 n1 n2
    have := (abs_le.mp b2).2
    have := (abs_le.mp b3).2
    have := min_le_left (c₂.rad - c₁.rad)
      ((c₁.rad - c₂.rad) * (c₁.rad - c₂.rad) - distSq F c₁.center c₂.center)
    have := min_le_right (c₂.rad - c₁.rad)
      ((c₁.rad - c₂.rad) * (c₁.rad - c₂.rad) - distSq F c₁.center c₂.center)
    constructor <;> linarith

theorem common_eps {ι : Type} [Fintype ι] (P : ι → F.carrier → Prop)
    (hmono : ∀ i ε δ, 0 < δ → δ ≤ ε → P i ε → P i δ) (h : ∀ i, ∃ ε, 0 < ε ∧ P i ε) :
    ∃ ε, 0 < ε ∧ ∀ i, P i ε := by
  classical
  suffices H : ∀ s : Finset ι, ∃ ε : F.carrier, 0 < ε ∧ ∀ i ∈ s, P i ε by
    obtain ⟨ε, hε, hP⟩ := H Finset.univ
    exact ⟨ε, hε, fun i => hP i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a s _ ih =>
    obtain ⟨ε1, h1, hP1⟩ := ih
    obtain ⟨ε2, h2, hP2⟩ := h a
    refine ⟨min ε1 ε2, lt_min h1 h2, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hmono _ _ _ (lt_min h1 h2) (min_le_right _ _) hP2
    · exact hmono _ _ _ (lt_min h1 h2) (min_le_left _ _) (hP1 i hi)

theorem stability (n : Nat) (C : Fin n → Circle F) (hC : IsRegularConfig C) :
    ∃ eps : F.carrier, F.lt F.zero eps ∧
      ∀ C' : Fin n → Circle F,
        (∀ i : Fin n, CircleNear eps (C i) (C' i)) →
        ∀ (i j : Fin n) (r : Rel2), i ≠ j → HasRel2 (C i) (C j) r → HasRel2 (C' i) (C' j) r := by
  let P : Fin n × Fin n → F.carrier → Prop := fun ij ε =>
    ∀ C' : Fin n → Circle F, (∀ i : Fin n, CircleNear ε (C i) (C' i)) →
      ∀ r : Rel2, ij.1 ≠ ij.2 → HasRel2 (C ij.1) (C ij.2) r → HasRel2 (C' ij.1) (C' ij.2) r
  have hmono : ∀ ij ε δ, 0 < δ → δ ≤ ε → P ij ε → P ij δ := by
    intro ij ε δ _ hd hP C' hn
    exact hP C' (fun i => near_mono (hn i) hd)
  have hex : ∀ ij, ∃ ε, 0 < ε ∧ P ij ε := by
    intro ⟨i, j⟩
    by_cases hij : i = j
    · exact ⟨1, one_pos, fun _ _ _ h => absurd hij h⟩
    · obtain ⟨ε, hε, hP⟩ := open_persist (C i) (C j) (hC.1 i j hij)
      exact ⟨ε, hε, fun C' hn r _ hr => hP (C' i) (C' j) (hn i) (hn j) r hr⟩
  obtain ⟨ε, hε, hP⟩ := common_eps P hmono hex
  exact ⟨ε, hε, fun C' hn i j r hij hr => hP (i, j) C' hn r hij hr⟩

theorem pillar3 : Pillar3SymmetryCyclographicAndStability := by
  refine ⟨?_, fun F c₁ c₂ => cyclo c₁ c₂, fun F n C hC => stability n C hC⟩
  intro F S c₁ c₂ c₃
  refine ⟨sim_rel S c₁ c₂, ?_⟩
  rintro ⟨p, h1, h2, h3⟩
  exact ⟨S.actPt p, sim_on S _ _ h1, sim_on S _ _ h2, sim_on S _ _ h3⟩

theorem connected : ConnectedLabels := by
  intro F n T U C hconn hcont hreg t u i j r hij hr
  let Pr : T → Prop := fun t => HasRel2 (C t i) (C t j) r
  have hopen : LocOpen T U Pr := by
    intro t ht
    obtain ⟨ε, hε, hst⟩ := stability n (C t) (hreg t)
    obtain ⟨V, hV, hVt, hVn⟩ := hcont t ε hε
    exact ⟨V, hV, hVt, fun u hu => hst (C u) (hVn u hu) i j r hij ht⟩
  have hclosed : LocOpen T U (fun t => ¬ Pr t) := by
    intro t ht
    obtain ⟨r', hr'⟩ := rel_exists (C t i) (C t j)
    obtain ⟨ε, hε, hst⟩ := stability n (C t) (hreg t)
    obtain ⟨V, hV, hVt, hVn⟩ := hcont t ε hε
    refine ⟨V, hV, hVt, fun u hu hPu => ?_⟩
    have h1 := hst (C u) (hVn u hu) i j r' hij hr'
    have := rel_unique _ _ r' r h1 hPu
    apply ht
    show HasRel2 (C t i) (C t j) r
    rw [this]; exact hr'
  exact hconn Pr hopen hclosed t u hr

end P3b
end OMA.X292671
namespace OMA.X292671
open OMA.S_mo_292671

def cfg : Fin 16 → Fin 3 → ℤ × ℤ := ![![((0 : ℤ), (1 : ℤ)), ((10 : ℤ), (1 : ℤ)), ((20 : ℤ), (1 : ℤ))],
  ![((0 : ℤ), (3 : ℤ)), ((0 : ℤ), (1 : ℤ)), ((20 : ℤ), (1 : ℤ))],
  ![((0 : ℤ), (3 : ℤ)), ((20 : ℤ), (1 : ℤ)), ((0 : ℤ), (1 : ℤ))],
  ![((0 : ℤ), (1 : ℤ)), ((0 : ℤ), (3 : ℤ)), ((20 : ℤ), (1 : ℤ))],
  ![((20 : ℤ), (1 : ℤ)), ((0 : ℤ), (3 : ℤ)), ((0 : ℤ), (1 : ℤ))],
  ![((0 : ℤ), (1 : ℤ)), ((20 : ℤ), (1 : ℤ)), ((0 : ℤ), (3 : ℤ))],
  ![((20 : ℤ), (1 : ℤ)), ((0 : ℤ), (1 : ℤ)), ((0 : ℤ), (3 : ℤ))],
  ![((0 : ℤ), (5 : ℤ)), ((0 : ℤ), (3 : ℤ)), ((0 : ℤ), (1 : ℤ))],
  ![((0 : ℤ), (5 : ℤ)), ((0 : ℤ), (1 : ℤ)), ((0 : ℤ), (3 : ℤ))],
  ![((0 : ℤ), (3 : ℤ)), ((0 : ℤ), (5 : ℤ)), ((0 : ℤ), (1 : ℤ))],
  ![((0 : ℤ), (1 : ℤ)), ((0 : ℤ), (5 : ℤ)), ((0 : ℤ), (3 : ℤ))],
  ![((0 : ℤ), (3 : ℤ)), ((0 : ℤ), (1 : ℤ)), ((0 : ℤ), (5 : ℤ))],
  ![((0 : ℤ), (1 : ℤ)), ((0 : ℤ), (3 : ℤ)), ((0 : ℤ), (5 : ℤ))],
  ![((0 : ℤ), (10 : ℤ)), ((-3 : ℤ), (1 : ℤ)), ((3 : ℤ), (1 : ℤ))],
  ![((-3 : ℤ), (1 : ℤ)), ((0 : ℤ), (10 : ℤ)), ((3 : ℤ), (1 : ℤ))],
  ![((-3 : ℤ), (1 : ℤ)), ((3 : ℤ), (1 : ℤ)), ((0 : ℤ), (10 : ℤ))]]
def F16t : Fin 16 → Fin 3 → Fin 3 → Bool := ![![![false, false, false], ![false, false, false], ![false, false, false]],
  ![![false, true, false], ![false, false, false], ![false, false, false]],
  ![![false, false, true], ![false, false, false], ![false, false, false]],
  ![![false, false, false], ![true, false, false], ![false, false, false]],
  ![![false, false, false], ![false, false, true], ![false, false, false]],
  ![![false, false, false], ![false, false, false], ![true, false, false]],
  ![![false, false, false], ![false, false, false], ![false, true, false]],
  ![![false, true, true], ![false, false, true], ![false, false, false]],
  ![![false, true, true], ![false, false, false], ![false, true, false]],
  ![![false, false, true], ![true, false, true], ![false, false, false]],
  ![![false, false, false], ![true, false, true], ![true, false, false]],
  ![![false, true, false], ![false, false, false], ![true, true, false]],
  ![![false, false, false], ![true, false, false], ![true, true, false]],
  ![![false, true, true], ![false, false, false], ![false, false, false]],
  ![![false, false, false], ![true, false, true], ![false, false, false]],
  ![![false, false, false], ![false, false, false], ![true, true, false]]]

/-- integer nesting test -/
def nestB (p q : ℤ × ℤ) : Bool :=
  decide (q.2 < p.2 ∧ (p.1 - q.1) * (p.1 - q.1) < (p.2 - q.2) * (p.2 - q.2))

/-- integer disjointness test -/
def discB (p q : ℤ × ℤ) : Bool :=
  decide ((p.2 + q.2) * (p.2 + q.2) < (p.1 - q.1) * (p.1 - q.1)) || nestB p q || nestB q p

theorem F16t_spec : ∀ a i j, F16t a i j = nestB (cfg a i) (cfg a j) := by decide

theorem cfg_disc : ∀ a i j, i ≠ j → discB (cfg a i) (cfg a j) = true := by decide

theorem cfg_pos : ∀ a i, 0 < (cfg a i).2 := by decide

theorem F16t_inj : ∀ a b : Fin 16, (∀ i j, F16t a i j = F16t b i j) → a = b := by decide

theorem F16t_lam : ∀ a : Fin 16, IsBoolLaminar3 (F16t a) := by
  unfold IsBoolLaminar3; decide

/-- boolean matrix from entries -/
def mk9 (b00 b01 b02 b10 b11 b12 b20 b21 b22 : Bool) : Fin 3 → Fin 3 → Bool :=
  ![![b00, b01, b02], ![b10, b11, b12], ![b20, b21, b22]]

theorem complete9 : ∀ b00 b01 b02 b10 b11 b12 b20 b21 b22 : Bool,
    IsBoolLaminar3 (mk9 b00 b01 b02 b10 b11 b12 b20 b21 b22) →
    ∃ a : Fin 16, ∀ i j, mk9 b00 b01 b02 b10 b11 b12 b20 b21 b22 i j = F16t a i j := by
  unfold IsBoolLaminar3; decide

theorem F16t_complete (f : Fin 3 → Fin 3 → Bool) (hf : IsBoolLaminar3 f) :
    ∃ a : Fin 16, ∀ i j, f i j = F16t a i j := by
  have e : f = mk9 (f 0 0) (f 0 1) (f 0 2) (f 1 0) (f 1 1) (f 1 2) (f 2 0) (f 2 1) (f 2 2) := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [e] at hf ⊢
  exact complete9 _ _ _ _ _ _ _ _ _ hf

end OMA.X292671
namespace OMA.X292671
open OMA.S_mo_292671

section P4
variable {F : OrderedField}

theorem tri_lt (u1 u2 w1 w2 A B : F.carrier) (hA : 0 < A) (hB : 0 < B)
    (hu : u1 * u1 + u2 * u2 < A * A) (hw : w1 * w1 + w2 * w2 < B * B) :
    (u1 + w1) * (u1 + w1) + (u2 + w2) * (u2 + w2) < (A + B) * (A + B) := by
  have key : (u1 * w1 + u2 * w2) * (u1 * w1 + u2 * w2) + (u1 * w2 - u2 * w1) * (u1 * w2 - u2 * w1)
      = (u1 * u1 + u2 * u2) * (w1 * w1 + w2 * w2) := by ring
  have hu0 : 0 ≤ u1 * u1 + u2 * u2 := by nlinarith [mul_self_nonneg u1, mul_self_nonneg u2]
  have hw0 : 0 ≤ w1 * w1 + w2 * w2 := by nlinarith [mul_self_nonneg w1, mul_self_nonneg w2]
  have hprod : (u1 * u1 + u2 * u2) * (w1 * w1 + w2 * w2) < (A * B) * (A * B) := by
    have h1 : (u1 * u1 + u2 * u2) * (w1 * w1 + w2 * w2) ≤ (u1 * u1 + u2 * u2) * (B * B) :=
      mul_le_mul_of_nonneg_left hw.le hu0
    have h2 : (u1 * u1 + u2 * u2) * (B * B) < (A * A) * (B * B) :=
      mul_lt_mul_of_pos_right hu (mul_pos hB hB)
    nlinarith
  have hS : u1 * w1 + u2 * w2 < A * B := by
    by_contra hc
    push Not at hc
    have hAB : 0 < A * B := mul_pos hA hB
    nlinarith [mul_self_nonneg (u1 * w2 - u2 * w1)]
  nlinarith

theorem nest_iff (c₁ c₂ : Circle F) : HasRel2 c₁ c₂ .nested12 ↔
    c₂.rad < c₁.rad ∧ (c₁.cx - c₂.cx) * (c₁.cx - c₂.cx) + (c₁.cy - c₂.cy) * (c₁.cy - c₂.cy) <
      (c₁.rad - c₂.rad) * (c₁.rad - c₂.rad) := by
  rw [rel_iff, dist_eq]

theorem nest_trans (a b c : Circle F) (h1 : HasRel2 a b .nested12) (h2 : HasRel2 b c .nested12) :
    HasRel2 a c .nested12 := by
  rw [nest_iff] at *
  obtain ⟨r1, d1⟩ := h1
  obtain ⟨r2, d2⟩ := h2
  refine ⟨lt_trans r2 r1, ?_⟩
  have := tri_lt _ _ _ _ _ _ (sub_pos.mpr r1) (sub_pos.mpr r2) d1 d2
  have e1 : (a.cx - b.cx + (b.cx - c.cx)) = a.cx - c.cx := by ring
  have e2 : (a.cy - b.cy + (b.cy - c.cy)) = a.cy - c.cy := by ring
  have e3 : (a.rad - b.rad + (b.rad - c.rad)) = a.rad - c.rad := by ring
  rw [e1, e2, e3] at this
  exact this

theorem nest_common (a b c : Circle F) (h1 : HasRel2 a c .nested12) (h2 : HasRel2 b c .nested12)
    (h3 : HasRel2 a b .extDisj) : False := by
  rw [nest_iff] at h1 h2
  rw [rel_iff, dist_eq] at h3
  simp only at h3
  obtain ⟨r1, d1⟩ := h1
  obtain ⟨r2, d2⟩ := h2
  have d2' : (c.cx - b.cx) * (c.cx - b.cx) + (c.cy - b.cy) * (c.cy - b.cy) <
      (b.rad - c.rad) * (b.rad - c.rad) :=
    calc _ = (b.cx - c.cx) * (b.cx - c.cx) + (b.cy - c.cy) * (b.cy - c.cy) := by ring
      _ < _ := d2
  have := tri_lt (a.cx - c.cx) (a.cy - c.cy) (c.cx - b.cx) (c.cy - b.cy) _ _
    (sub_pos.mpr r1) (sub_pos.mpr r2) d1 d2'
  have e1 : (a.cx - c.cx + (c.cx - b.cx)) = a.cx - b.cx := by ring
  have e2 : (a.cy - c.cy + (c.cy - b.cy)) = a.cy - b.cy := by ring
  rw [e1, e2] at this
  have hc : (0 : F.carrier) < c.rad := c.rad_pos
  have hpos : 0 < a.rad - c.rad + (b.rad - c.rad) := by linarith
  nlinarith

theorem nest21_swap (a b : Circle F) (h : HasRel2 a b .nested21) : HasRel2 b a .nested12 := by
  rw [rel_iff, dist_eq] at h
  rw [nest_iff]
  obtain ⟨r, d⟩ := h
  refine ⟨r, ?_⟩
  calc _ = (a.cx - b.cx) * (a.cx - b.cx) + (a.cy - b.cy) * (a.cy - b.cy) := by ring
    _ < (a.rad - b.rad) * (a.rad - b.rad) := d
    _ = _ := by ring

theorem laminar (n : Nat) (C : Fin n → Circle F) (hC : IsPairwiseDisjoint C) :
    IsLaminarForest (fun i j => HasRel2 (C i) (C j) .nested12) := by
  refine ⟨fun i h => ?_, fun i j k h1 h2 => nest_trans _ _ _ h1 h2, fun i j k h1 h2 hij => ?_⟩
  · exact lt_irrefl _ ((nest_iff _ _).mp h).1
  · rcases hC i j hij with h | h | h
    · exact (nest_common _ _ _ h1 h2 h).elim
    · exact Or.inl h
    · exact Or.inr (nest21_swap _ _ h)

end P4
end OMA.X292671
namespace OMA.X292671
open OMA.S_mo_292671

/-- circle from integer data -/
def mkC (p : ℤ × ℤ) (h : 0 < p.2) : Circle ratOF :=
  ⟨((p.1 : ℤ) : ℚ), (0 : ℚ), ((p.2 : ℤ) : ℚ), by
    show (0 : ℚ) < ((p.2 : ℤ) : ℚ)
    exact_mod_cast h⟩

theorem mkC_nest (p q : ℤ × ℤ) (hp : 0 < p.2) (hq : 0 < q.2) :
    HasRel2 (mkC p hp) (mkC q hq) .nested12 ↔ nestB p q = true := by
  simp only [HasRel2, distSq, sqF, subF, Circle.center, mkC, ratOF, nestB, decide_eq_true_eq]
  simp only [← sub_eq_add_neg, sub_self, mul_zero, add_zero]
  norm_cast

theorem mkC_disc (p q : ℤ × ℤ) (hp : 0 < p.2) (hq : 0 < q.2) (h : discB p q = true) :
    HasRel2 (mkC p hp) (mkC q hq) .extDisj ∨ HasRel2 (mkC p hp) (mkC q hq) .nested12 ∨
      HasRel2 (mkC p hp) (mkC q hq) .nested21 := by
  simp only [discB, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · left
    simp only [HasRel2, distSq, sqF, subF, Circle.center, mkC, ratOF]
    simp only [← sub_eq_add_neg, sub_self, mul_zero, add_zero]
    exact_mod_cast h
  · exact Or.inr (Or.inl ((mkC_nest p q hp hq).mpr h))
  · right; right
    have := (mkC_nest q p hq hp).mpr h
    simp only [HasRel2, distSq, sqF, subF, Circle.center, mkC, ratOF] at this ⊢
    simp only [← sub_eq_add_neg, sub_self, mul_zero, add_zero] at this ⊢
    refine ⟨this.1, ?_⟩
    have e1 : ((q.1 : ℚ) - p.1) * ((q.1 : ℚ) - p.1) = ((p.1 : ℚ) - q.1) * ((p.1 : ℚ) - q.1) := by ring
    have e2 : ((q.2 : ℚ) - p.2) * ((q.2 : ℚ) - p.2) = ((p.2 : ℚ) - q.2) * ((p.2 : ℚ) - q.2) := by ring
    rw [← e1, ← e2]; exact this.2

/-- the realization of forest `a` -/
def realC (a : Fin 16) (i : Fin 3) : Circle ratOF := mkC (cfg a i) (cfg_pos a i)

theorem forests : ∃ (F16 : Fin 16 → (Fin 3 → Fin 3 → Bool)),
    (∀ a b : Fin 16, (∀ i j, F16 a i j = F16 b i j) → a = b) ∧
    (∀ a : Fin 16, IsBoolLaminar3 (F16 a)) ∧
    (∀ f : Fin 3 → Fin 3 → Bool, IsBoolLaminar3 f → ∃ a : Fin 16, ∀ i j, f i j = F16 a i j) ∧
    (∀ a : Fin 16, ∃ C : Fin 3 → Circle ratOF,
      IsPairwiseDisjoint C ∧
      ∀ i j : Fin 3, HasRel2 (C i) (C j) .nested12 ↔ F16 a i j = true) := by
  refine ⟨F16t, F16t_inj, F16t_lam, F16t_complete, fun a => ⟨realC a, ?_, ?_⟩⟩
  · intro i j hij
    exact mkC_disc _ _ _ _ (cfg_disc a i j hij)
  · intro i j
    rw [F16t_spec]
    exact mkC_nest _ _ _ _

theorem rinv (x : ℚ) : Rat.inv x = x⁻¹ := rfl

/-- concrete circle -/
def qC (x y r : ℚ) (h : 0 < r) : Circle ratOF := ⟨x, y, r, h⟩

theorem rels8 : ∀ r : Rel2, ∃ c₁ c₂ : Circle ratOF, HasRel2 c₁ c₂ r := by
  intro r
  cases r
  · exact ⟨qC 0 0 1 (by norm_num), qC 10 0 1 (by norm_num), by
      simp only [HasRel2, distSq, sqF, subF, Circle.center, qC, ratOF]; norm_num⟩
  · exact ⟨qC 0 0 1 (by norm_num), qC 1 0 1 (by norm_num), by
      simp only [HasRel2, distSq, sqF, subF, Circle.center, qC, ratOF]; norm_num⟩
  · exact ⟨qC 0 0 2 (by norm_num), qC 0 0 1 (by norm_num), by
      simp only [HasRel2, distSq, sqF, subF, Circle.center, qC, ratOF]; norm_num⟩
  · exact ⟨qC 0 0 1 (by norm_num), qC 0 0 2 (by norm_num), by
      simp only [HasRel2, distSq, sqF, subF, Circle.center, qC, ratOF]; norm_num⟩
  · exact ⟨qC 0 0 1 (by norm_num), qC 2 0 1 (by norm_num), by
      simp only [HasRel2, distSq, sqF, subF, Circle.center, qC, ratOF]; norm_num⟩
  · exact ⟨qC 0 0 2 (by norm_num), qC 1 0 1 (by norm_num), by
      simp only [HasRel2, distSq, sqF, subF, Circle.center, qC, ratOF]; norm_num⟩
  · exact ⟨qC 0 0 1 (by norm_num), qC 1 0 2 (by norm_num), by
      simp only [HasRel2, distSq, sqF, subF, Circle.center, qC, ratOF]; norm_num⟩
  · exact ⟨qC 0 0 1 (by norm_num), qC 0 0 1 (by norm_num), by
      simp only [HasRel2, qC]; exact ⟨rfl, rfl, rfl⟩⟩

theorem listfacts : (let allRel2 : List Rel2 :=
      [.extDisj, .transverse, .nested12, .nested21, .extTan, .intTan12, .intTan21, .coinc];
    (∀ r : Rel2, r ∈ allRel2) ∧
    (allRel2.filter (fun r => r.codim == 0)).length = 4 ∧
    (allRel2.filter (fun r => r.codim == 1)).length = 3 ∧
    (allRel2.filter (fun r => r.codim == 2)).length = 0 ∧
    (allRel2.filter (fun r => r.codim == 3)).length = 1) := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro r
  cases r <;> simp

theorem wall : ∃ (c₁ c₂ c₃ c₃Neg c₃Pos : Circle ratOF),
    centerDet c₁ c₂ c₃ ≠ ratOF.zero ∧
    HasRel2 c₁ c₂ .transverse ∧ HasRel2 c₁ c₃ .transverse ∧ HasRel2 c₂ c₃ .transverse ∧
    HasTripleIntersection c₁ c₂ c₃ ∧
    HasRel2 c₁ c₃Neg .transverse ∧ HasRel2 c₂ c₃Neg .transverse ∧
    ratOF.lt (circlePower c₁ (radicalCenter c₁ c₂ c₃Neg)) ratOF.zero ∧
    ¬ HasTripleIntersection c₁ c₂ c₃Neg ∧
    HasRel2 c₁ c₃Pos .transverse ∧ HasRel2 c₂ c₃Pos .transverse ∧
    ratOF.lt ratOF.zero (circlePower c₁ (radicalCenter c₁ c₂ c₃Pos)) ∧
    ¬ HasTripleIntersection c₁ c₂ c₃Pos := by
  have d1 : centerDet (qC 0 0 5 (by norm_num)) (qC 6 0 5 (by norm_num)) (qC 0 4 3 (by norm_num))
      ≠ ratOF.zero := by
    simp only [centerDet, subF, qC, ratOF]; norm_num
  have d2 : centerDet (qC 0 0 5 (by norm_num)) (qC 6 0 5 (by norm_num)) (qC 0 4 4 (by norm_num))
      ≠ ratOF.zero := by
    simp only [centerDet, subF, qC, ratOF]; norm_num
  have d3 : centerDet (qC 0 0 5 (by norm_num)) (qC 6 0 5 (by norm_num))
      (qC 0 4 (5/2) (by norm_num)) ≠ ratOF.zero := by
    simp only [centerDet, subF, qC, ratOF]; norm_num
  have pN : ratOF.lt (circlePower (qC 0 0 5 (by norm_num))
      (radicalCenter (qC 0 0 5 (by norm_num)) (qC 6 0 5 (by norm_num)) (qC 0 4 4 (by norm_num))))
      ratOF.zero := by
    simp only [circlePower, radicalCenter, radicalRHS, distSq, sqF, subF, twoF, Circle.center,
      qC, ratOF, rinv]
    norm_num
  have pP : ratOF.lt ratOF.zero (circlePower (qC 0 0 5 (by norm_num))
      (radicalCenter (qC 0 0 5 (by norm_num)) (qC 6 0 5 (by norm_num))
        (qC 0 4 (5/2) (by norm_num)))) := by
    simp only [circlePower, radicalCenter, radicalRHS, distSq, sqF, subF, twoF, Circle.center,
      qC, ratOF, rinv]
    norm_num
  refine ⟨qC 0 0 5 (by norm_num), qC 6 0 5 (by norm_num), qC 0 4 3 (by norm_num),
    qC 0 4 4 (by norm_num), qC 0 4 (5/2) (by norm_num), d1, ?_, ?_, ?_, ?_, ?_, ?_, pN, ?_, ?_, ?_,
    pP, ?_⟩
  · simp only [HasRel2, distSq, sqF, subF, Circle.center, qC, ratOF]; norm_num
  · simp only [HasRel2, distSq, sqF, subF, Circle.center, qC, ratOF]; norm_num
  · simp only [HasRel2, distSq, sqF, subF, Circle.center, qC, ratOF]; norm_num
  · refine ⟨((3 : ℚ), (4 : ℚ)), ?_, ?_, ?_⟩ <;>
      simp only [OnCircle, distSq, sqF, subF, Circle.center, qC, ratOF] <;> norm_num
  · simp only [HasRel2, distSq, sqF, subF, Circle.center, qC, ratOF]; norm_num
  · simp only [HasRel2, distSq, sqF, subF, Circle.center, qC, ratOF]; norm_num
  · intro h
    have := ((pillar2 ratOF _ _ _).2 d2).2.2.1.mp h
    rw [this] at pN
    exact lt_irrefl _ pN
  · simp only [HasRel2, distSq, sqF, subF, Circle.center, qC, ratOF]; norm_num
  · simp only [HasRel2, distSq, sqF, subF, Circle.center, qC, ratOF]; norm_num
  · intro h
    have := ((pillar2 ratOF _ _ _).2 d3).2.2.1.mp h
    rw [this] at pP
    exact lt_irrefl _ pP

theorem pillar4 : Pillar4ExactEnumerationAndWallCrossing :=
  ⟨fun F n C hC => laminar n C hC, rels8, listfacts, forests, wall⟩

end OMA.X292671

theorem OMA.solution : type_of% @OMA.S_mo_292671.main :=
  ⟨OMA.X292671.connected, OMA.X292671.pillar1, OMA.X292671.pillar2, OMA.X292671.pillar3,
    OMA.X292671.pillar4⟩
