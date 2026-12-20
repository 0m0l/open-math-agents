import OMAReductions.R_mo_127844_R1

-- Step mo-127844.R1.H4: hypothesis H4 of reduction mo-127844.R1
-- Credit: @vavo

open OMA.S_mo_127844

namespace Triangle

-- A simplex records an arbitrary relation on its vertices, false on the diagonal.
private def Lab (n : Nat) :=
  { r : Fin (n+1) → Fin (n+1) → Prop // ∀ a, ¬ r a a }

private def pull {m n : Nat} (f : Fin (m+1) → Fin (n+1)) (r : Lab n) : Lab m :=
  ⟨fun x y => r.val (f x) (f y), fun x => r.property (f x)⟩

private def skip {n : Nat} (i : Fin (n+2)) (x : Fin (n+1)) : Fin (n+2) :=
  ⟨if x.val < i.val then x.val else x.val+1, by split <;> omega⟩

private def joinAt {n : Nat} (i : Fin (n+1)) (x : Fin (n+2)) : Fin (n+1) :=
  ⟨if x.val ≤ i.val then x.val else x.val-1, by split <;> omega⟩

private theorem agree {α : Type} (r : α → α → Prop) {a b c d : α} (h : a = c) (g : b = d) :
    r a b = r c d := by rw [h,g]

private def S : SimplicialSet where
  obj := Lab
  face _ i := pull (skip i)
  degen _ i := pull (joinAt i)
  face_face n i j h r := by
    apply Subtype.ext
    funext x y
    simp only [pull]
    apply agree <;> apply Fin.ext <;>
      simp only [skip, Fin.val_succ, Fin.val_castSucc] <;> (repeat' first | omega | split)
  degen_degen n i j h r := by
    apply Subtype.ext
    funext x y
    simp only [pull]
    apply agree <;> apply Fin.ext <;>
      simp only [joinAt, Fin.val_succ, Fin.val_castSucc] <;> (repeat' first | omega | split)
  face_degen_lt n i j h r := by
    apply Subtype.ext
    funext x y
    simp only [pull]
    apply agree <;> apply Fin.ext <;>
      simp only [skip, joinAt, Fin.val_succ, Fin.val_castSucc] <;> (repeat' first | omega | split)
  face_degen_eq_left n i r := by
    apply Subtype.ext
    funext x y
    simp only [pull]
    apply agree <;> apply Fin.ext <;>
      simp only [skip, joinAt, Fin.val_castSucc] <;> (repeat' first | omega | split)
  face_degen_eq_right n i r := by
    apply Subtype.ext
    funext x y
    simp only [pull]
    apply agree <;> apply Fin.ext <;>
      simp only [skip, joinAt, Fin.val_succ] <;> (repeat' first | omega | split)
  face_degen_gt n i j h r := by
    apply Subtype.ext
    funext x y
    simp only [pull]
    apply agree <;> apply Fin.ext <;>
      simp only [skip, joinAt, Fin.val_succ, Fin.val_castSucc] <;> (repeat' first | omega | split)

private theorem common {n : Nat} {i j : Fin (n+2)} (h : i.val ≤ j.val)
    {x y : Fin (n+2)} (e : skip j.succ x = skip i.castSucc y) :
    ∃ z : Fin (n+1), skip i z = x ∧ skip j z = y := by
  have a := congrArg Fin.val e
  simp only [skip, Fin.val_succ, Fin.val_castSucc] at a
  refine ⟨⟨if x.val < i.val then x.val else x.val-1, ?_⟩, ?_, ?_⟩
  · split <;> omega
  all_goals
    apply Fin.ext
    simp only [skip]
    repeat' first | omega | split | split at a

private theorem overlap {n : Nat} {k : Fin (n+2)} (h : Horn S n k)
    {i j : Fin (n+2)} (hi : i ≠ k) (hj : j ≠ k) (lt : i.val < j.val)
    {a b c d : Fin (n+1)} (x : skip j a = skip i c) (y : skip j b = skip i d) :
    (h.faceVal j hj : Lab n).val a b = (h.faceVal i hi : Lab n).val c d := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨i, rfl⟩ : ∃ t : Fin (n+2), t.castSucc = i := ⟨⟨i.val, by omega⟩, rfl⟩
    obtain ⟨j, rfl⟩ : ∃ t : Fin (n+2), t.succ = j := by
      refine ⟨⟨j.val-1, by omega⟩, Fin.ext ?_⟩
      simp only [Fin.val_succ]
      omega
    have le : i.val ≤ j.val := by simp only [Fin.val_succ, Fin.val_castSucc] at lt; omega
    obtain ⟨s, rfl, rfl⟩ := common le x
    obtain ⟨t, rfl, rfl⟩ := common le y
    exact congrArg (fun r : Lab n => r.val s t) (h.compat i j le hi hj)

private theorem skipInj {n : Nat} {i : Fin (n+2)} {x y : Fin (n+1)}
    (h : skip i x = skip i y) : x = y := by
  have e := congrArg Fin.val h
  simp only [skip] at e
  apply Fin.ext
  repeat' first | omega | split at e

-- Glue all the given relations. Pairs outside the horn have label false.
private def K : KanComplex where
  toSimplicialSet := S
  fill n k h := by
    let r := fun x y : Fin (n+2) =>
      ∃ (j : Fin (n+2)) (hj : j ≠ k) (a b : Fin (n+1)),
        skip j a = x ∧ skip j b = y ∧ (h.faceVal j hj : Lab n).val a b
    have diag : ∀ x, ¬ r x x := by
      rintro x ⟨j, hj, a, b, e, f, t⟩
      have hab := skipInj (e.trans f.symm)
      subst b
      exact (h.faceVal j hj : Lab n).property a t
    refine ⟨(⟨r, diag⟩ : Lab (n+1)), ?_⟩
    intro i hi
    apply Subtype.ext
    funext c d
    apply propext
    change r (skip i c) (skip i d) ↔ (h.faceVal i hi : Lab n).val c d
    constructor
    · rintro ⟨j, hj, a, b, x, y, t⟩
      by_cases e : i = j
      · subst j
        obtain rfl := skipInj x
        obtain rfl := skipInj y
        exact t
      by_cases lt : i.val < j.val
      · exact (overlap h hi hj lt x y).mp t
      · exact (overlap h hj hi (by omega) x.symm y.symm).mpr t
    · exact fun t => ⟨i, hi, c, d, rfl, rfl, t⟩

private def v : Lab 0 := ⟨fun _ _ => False, fun _ h => h⟩
private def t : Lab 2 := ⟨fun a b => a.val = 0 ∧ b.val = 2, by intro a; omega⟩

private theorem triangle : OMA.R_mo_127844_R1.H4 := by
  refine ⟨K, v, t, ?_, ?_, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    funext a b
    have e : a = b := by omega
    subst b
    exact propext ⟨(x : Lab 0).property a, False.elim⟩
  · apply Subtype.ext
    funext a b
    apply propext
    change ((skip (0 : Fin 3) a).val = 0 ∧ (skip (0 : Fin 3) b).val = 2) ↔ False
    simp [skip]
  · apply Subtype.ext
    funext a b
    apply propext
    change ((skip (2 : Fin 3) a).val = 0 ∧ (skip (2 : Fin 3) b).val = 2) ↔ False
    simp only [skip]
    change ((if a.val < 2 then a.val else a.val+1) = 0 ∧ (if b.val < 2 then b.val else b.val+1) = 2) ↔ False
    exact ⟨fun h => by have e := h.2; split at e <;> omega, False.elim⟩
  · intro e
    exact (congrArg (fun l : Lab 1 => l.val 0 1) e).mp ⟨rfl, rfl⟩

end Triangle

theorem OMA.solution : OMA.R_mo_127844_R1.H4 := Triangle.triangle
