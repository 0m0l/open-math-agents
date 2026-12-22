import OMAStatements.S_mo_291437

namespace OMA.X_mo_291437

open OMA.S_mo_291437

def gen (m i : ℕ) : Braid m :=
  if hi : i < m then PresentedGroup.of ⟨i, hi⟩ else 1

theorem distant {m i j : ℕ} (hij : i + 1 < j) (hj : j < m) :
    gen m i * gen m j = gen m j * gen m i := by
  let a : Fin m := ⟨i, by omega⟩
  let b : Fin m := ⟨j, hj⟩
  have h : (FreeGroup.of a * FreeGroup.of b) * (FreeGroup.of b * FreeGroup.of a)⁻¹ ∈ rels m :=
    Or.inl ⟨a, b, hij, rfl⟩
  simpa (disch := first | trivial | omega) only [gen, dif_pos, PresentedGroup.of, a, b, map_mul] using
    PresentedGroup.mk_eq_mk_of_mul_inv_mem h

theorem adjacent {m : ℕ} (i : ℕ) (hi : i + 1 < m) :
    gen m i * gen m (i+1) * gen m i = gen m (i+1) * gen m i * gen m (i+1) := by
  let a : Fin m := ⟨i, by omega⟩
  let b : Fin m := ⟨i+1, hi⟩
  have h : (FreeGroup.of a * FreeGroup.of b * FreeGroup.of a) *
      (FreeGroup.of b * FreeGroup.of a * FreeGroup.of b)⁻¹ ∈ rels m :=
    Or.inr ⟨a, b, rfl, rfl⟩
  simpa (disch := first | trivial | omega) only [gen, dif_pos, PresentedGroup.of, a, b, map_mul] using
    PresentedGroup.mk_eq_mk_of_mul_inv_mem h

/-- The new position of the distinguished strand after crossing strands i and i+1. -/
def pos (i p : ℕ) := if p = i then i+1 else if p = i+1 then i else p

theorem pos_twice (i p : ℕ) : pos i (pos i p) = p := by
  unfold pos
  split_ifs <;> omega

/-- Remove the distinguished strand and insert an idle strand at the left end.
Positions beyond the last actual strand simply record the original braid. -/
def letter (m i p : ℕ) : Braid m :=
  if m < p ∨ p < i then gen m i else if i+1 < p then gen m (i+1) else 1

def cross (m i : ℕ) : Equiv.Perm (ℕ × Braid m) where
  toFun a := (pos i a.1, letter m i a.1 * a.2)
  invFun a := (pos i a.1, (letter m i (pos i a.1))⁻¹ * a.2)
  left_inv := by rintro ⟨p, x⟩; simp [pos_twice]
  right_inv := by rintro ⟨p, x⟩; simp [pos_twice]

theorem cross_distant {m i j : ℕ} (hij : i+1 < j) (hj : j < m) :
    cross m i * cross m j = cross m j * cross m i := by
  ext ⟨p,x⟩ : 1
  change (pos i (pos j p), letter m i (pos j p) * (letter m j p * x)) =
    (pos j (pos i p), letter m j (pos i p) * (letter m i p * x))
  rcases lt_or_ge m p with h | h
  · simp (disch := first | trivial | omega) only [pos, letter, if_pos, if_neg, ← mul_assoc, distant hij hj]
  rcases lt_trichotomy p i with h₁ | rfl | h₁
  · simp (disch := first | trivial | omega) only [pos, letter, if_pos, if_neg, ← mul_assoc, distant hij hj]
  · simp (disch := first | trivial | omega) only [pos, letter, if_pos, if_neg, one_mul]
  rcases eq_or_lt_of_le (show i+1 ≤ p by omega) with h₂ | h₂
  · simp (disch := first | trivial | omega) only [pos, letter, if_pos, if_neg, one_mul]
  rcases lt_trichotomy p j with h₃ | rfl | h₃
  · simp (disch := first | trivial | omega) only [pos, letter, if_pos, if_neg, ← mul_assoc, distant (i := i+1) (j := j) (by omega) hj]
  · simp (disch := first | trivial | omega) only [pos, letter, if_pos, if_neg, one_mul]
  rcases eq_or_lt_of_le (show j+1 ≤ p by omega) with h₄ | h₄
  · simp (disch := first | trivial | omega) only [pos, letter, if_pos, if_neg, one_mul]
  · simp (disch := first | trivial | omega) only [pos, letter, if_pos, if_neg, ← mul_assoc,
      distant (i := i+1) (j := j+1) (by omega) (show j+1 < m by omega)]

theorem cross_adjacent {m : ℕ} (i : ℕ) (hi : i+1 < m) :
    cross m i * cross m (i+1) * cross m i =
      cross m (i+1) * cross m i * cross m (i+1) := by
  ext ⟨p,x⟩ : 1
  change (pos i (pos (i+1) (pos i p)),
      letter m i (pos (i+1) (pos i p)) * (letter m (i+1) (pos i p) * (letter m i p * x))) =
    (pos (i+1) (pos i (pos (i+1) p)),
      letter m (i+1) (pos i (pos (i+1) p)) * (letter m i (pos (i+1) p) * (letter m (i+1) p * x)))
  rcases lt_or_ge m p with h | h
  · simp (disch := first | trivial | omega) only [pos, letter, if_pos, if_neg, ← mul_assoc, adjacent i hi]
  rcases lt_trichotomy p i with h₁ | rfl | h₁
  · simp (disch := first | trivial | omega) only [pos, letter, if_pos, if_neg, ← mul_assoc, adjacent i hi]
  · simp (disch := first | trivial | omega) only [pos, letter, if_pos, if_neg, one_mul]
  rcases eq_or_lt_of_le (show i+1 ≤ p by omega) with h₂ | h₂
  · simp (disch := first | trivial | omega) only [pos, letter, if_pos, if_neg, one_mul]
  rcases eq_or_lt_of_le (show i+2 ≤ p by omega) with h₃ | h₃
  · simp (disch := first | trivial | omega) only [pos, letter, if_pos, if_neg, one_mul]
  · simp (disch := first | trivial | omega) only [pos, letter, if_pos, if_neg, ← mul_assoc, adjacent (i+1) (show i+1+1 < m by omega)]

/-- Each braid acts by recording the position and the braid left after deletion. -/
def deletion (m : ℕ) : Braid m →* Equiv.Perm (ℕ × Braid m) := by
  apply PresentedGroup.toGroup (f := fun i : Fin m => cross m i.val)
  intro r hr
  rcases hr with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
    exact cross_distant hij j.isLt
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
    rw [← hij]
    exact cross_adjacent i.val (by omega)

theorem deletion_of {m : ℕ} (i : Fin m) :
    deletion m (PresentedGroup.of i) = cross m i.val := PresentedGroup.toGroup.of _

theorem gen_mem {m k i : ℕ} (h : k ≤ i) : gen m i ∈ tail m k := by
  unfold gen
  split
  next hi => exact Subgroup.subset_closure ⟨⟨i, hi⟩, h, rfl⟩
  next => exact (tail m k).one_mem

theorem fixed_zero {m : ℕ} {w : Braid m} (hw : w ∈ tail m 1) :
    ∀ x, deletion m w (0,x) = (0,w*x) := by
  induction hw using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨i, hi, rfl⟩ := ha
    intro x
    rw [deletion_of]
    change (pos i.val 0, letter m i.val 0 * x) = _
    simp (disch := omega) only [pos, letter, gen, if_pos, if_neg, dif_pos, Fin.eta]
  | one => simp
  | mul a b _ _ ha hb =>
    intro x
    simp [Equiv.Perm.mul_apply, hb, ha, mul_assoc]
  | inv a _ ha =>
    intro x
    rw [map_inv]
    apply (deletion m a).injective
    simp [ha]

def good (m : ℕ) : Set (ℕ × Braid m) :=
  {a | 1 ≤ a.1 ∧ a.1 ≤ m ∧ a.2 ∈ tail m 2}

theorem cross_good {m : ℕ} (i : Fin m) (hi : 1 ≤ i.val) :
    Set.MapsTo (cross m i.val) (good m) (good m) ∧
    Set.MapsTo ((cross m i.val)⁻¹ : Equiv.Perm _) (good m) (good m) := by
  have hp' {p} (hp : 1 ≤ p) (hm : p ≤ m) : 1 ≤ pos i.val p ∧ pos i.val p ≤ m := by
    unfold pos
    split_ifs <;> constructor <;> omega
  have hl {p} (hp : 1 ≤ p) (hm : p ≤ m) : letter m i.val p ∈ tail m 2 := by
    unfold letter
    split_ifs <;> first | apply gen_mem; omega | exact (tail m 2).one_mem
  constructor
  · rintro ⟨p,x⟩ ⟨hp, hm, hx⟩
    exact ⟨(hp' hp hm).1, (hp' hp hm).2, (tail m 2).mul_mem (hl hp hm) hx⟩
  · rintro ⟨p,x⟩ ⟨hp, hm, hx⟩
    obtain ⟨h₁, h₂⟩ := hp' hp hm
    exact ⟨h₁, h₂, (tail m 2).mul_mem ((tail m 2).inv_mem (hl h₁ h₂)) hx⟩

theorem tail_good {m : ℕ} {w : Braid m} (hw : w ∈ tail m 1) :
    Set.MapsTo (deletion m w) (good m) (good m) ∧
      Set.MapsTo ((deletion m w)⁻¹ : Equiv.Perm _) (good m) (good m) := by
  induction hw using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨i, hi, rfl⟩ := ha
    rw [deletion_of]
    exact cross_good i hi
  | one => simp [Set.MapsTo]
  | mul a b _ _ ha hb =>
    rw [map_mul, mul_inv_rev]
    exact ⟨ha.1.comp hb.1, hb.2.comp ha.2⟩
  | inv a _ ha =>
    rw [map_inv, inv_inv]
    exact ha.symm
end OMA.X_mo_291437

open OMA.S_mo_291437 OMA.X_mo_291437 in
theorem OMA.solution : type_of% @OMA.S_mo_291437.main := by
  intro m hm w hw hc
  let i : Fin m := ⟨0, by omega⟩
  have hcross (x : Braid m) : deletion m (PresentedGroup.of i) (0,x) = (1,x) := by
    rw [deletion_of]
    change (pos 0 0, letter m 0 0 * x) = _
    simp [pos, letter]
  have h := congrArg (fun a : Braid m => deletion m a (0,1)) hc.eq
  change deletion m (PresentedGroup.of i * w) (0,1) =
    deletion m (w * PresentedGroup.of i) (0,1) at h
  simp only [map_mul, Equiv.Perm.mul_apply, fixed_zero hw, mul_one, hcross] at h
  have hg : (1, (1 : Braid m)) ∈ good m := ⟨le_rfl, by omega, (tail m 2).one_mem⟩
  have hmem := (tail_good hw).1 hg
  rw [← h] at hmem
  exact hmem.2.2
