import OMAStatements.S_mo_378452
import Mathlib

open OMA.S_mo_378452

theorem OMA.num_add (Q : QModel) (a b : ℕ) : Q.add (num Q a) (num Q b) = num Q (a + b) := by
  induction b with
  | zero => simp [num, Q.az]
  | succ b ih => rw [show a + (b + 1) = (a + b) + 1 by omega]; simp [num, Q.asu, ih]

theorem OMA.num_mul (Q : QModel) (a b : ℕ) : Q.mul (num Q a) (num Q b) = num Q (a * b) := by
  induction b with
  | zero => simp [num, Q.mz]
  | succ b ih => simp only [num]; rw [Q.msu, ih, OMA.num_add]; congr 1

theorem OMA.num_inj (Q : QModel) : ∀ a b : ℕ, num Q a = num Q b → a = b := by
  intro a
  induction a with
  | zero =>
    intro b h
    cases b with
    | zero => rfl
    | succ b => exact absurd h.symm (Q.nz _)
  | succ a ih =>
    intro b h
    cases b with
    | zero => exact absurd h (Q.nz _)
    | succ b => simp only [num] at h; rw [ih b (Q.inj h)]

theorem OMA.add_num (Q : QModel) (u : Q.M) : ∀ (n : ℕ) (v : Q.M), Q.add u v = num Q n →
    ∃ a b : ℕ, u = num Q a ∧ v = num Q b ∧ a + b = n := by
  intro n
  induction n with
  | zero =>
    intro v h
    rcases Q.pred v with rfl | ⟨w, rfl⟩
    · exact ⟨0, 0, by rw [Q.az] at h; exact h, rfl, rfl⟩
    · rw [Q.asu] at h; exact absurd h (Q.nz _)
  | succ n ih =>
    intro v h
    rcases Q.pred v with rfl | ⟨w, rfl⟩
    · exact ⟨n + 1, 0, by rw [Q.az] at h; exact h, rfl, rfl⟩
    · rw [Q.asu] at h
      simp only [num] at h
      obtain ⟨a, b, ha, hb, hab⟩ := ih w (Q.inj h)
      exact ⟨a, b + 1, ha, by rw [hb]; rfl, by omega⟩

theorem OMA.sq_num (Q : QModel) (x : Q.M) (m : ℕ) (h : Q.mul x x = num Q m) :
    ∃ c : ℕ, x = num Q c := by
  rcases Q.pred x with rfl | ⟨w, hw⟩
  · exact ⟨0, rfl⟩
  · have h2 : Q.add (Q.mul x w) x = num Q m := by rw [← Q.msu, ← hw]; exact h
    obtain ⟨a, b, _, hb, _⟩ := OMA.add_num Q _ m x h2
    exact ⟨b, hb⟩

theorem OMA.part1 (Q : QModel) (n : ℕ) (x y : Q.M) (h : represents Q n x y) :
    ∃ a b : ℕ, x = num Q a ∧ y = num Q b ∧ a^2 + b^2 = n := by
  unfold represents at h
  obtain ⟨a', b', ha', hb', hab⟩ := OMA.add_num Q _ n _ h
  obtain ⟨a, rfl⟩ := OMA.sq_num Q x a' ha'
  obtain ⟨b, rfl⟩ := OMA.sq_num Q y b' hb'
  rw [OMA.num_mul] at ha' hb'
  have e1 := OMA.num_inj Q _ _ ha'
  have e2 := OMA.num_inj Q _ _ hb'
  exact ⟨a, b, rfl, rfl, by rw [sq, sq, e1, e2, hab]⟩

theorem OMA.solution : type_of% @OMA.S_mo_378452.main := by
  intro Q n
  refine ⟨fun x y h => OMA.part1 Q n x y h, ?_⟩
  rw [← Nat.eq_sq_add_sq_iff]
  constructor
  · rintro ⟨x, y, h⟩
    obtain ⟨a, b, _, _, hab⟩ := OMA.part1 Q n x y h
    exact ⟨a, b, hab.symm⟩
  · rintro ⟨a, b, hab⟩
    refine ⟨num Q a, num Q b, ?_⟩
    unfold represents
    rw [OMA.num_mul, OMA.num_mul, OMA.num_add, hab, sq, sq]
