import OMAStatements.S_mo_415382

open OMA.S_mo_415382

private lemma sq_nonneg_int (a : Int) : 0 ≤ a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -a := Int.neg_nonneg_of_nonpos h
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg hneg hneg
    have heq : (-a) * (-a) = a * a := by ring
    rw [heq] at hmul
    exact hmul

private lemma scaled_sq_nonneg {c : Int} (hc : 0 ≤ c) (a : Int) : 0 ≤ c * (a * a) :=
  Int.mul_nonneg hc (sq_nonneg_int a)

private lemma eq_zero_of_add_nonneg_le_zero {a b : Int}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 0) : a = 0 ∧ b = 0 := by
  have ha0 : a ≤ 0 := by
    have h1 : a + 0 ≤ a + b := Int.add_le_add_left hb a
    rw [Int.add_zero] at h1
    exact Int.le_trans h1 hab
  have hb0 : b ≤ 0 := by
    have h1 : 0 + b ≤ a + b := Int.add_le_add_right ha b
    rw [Int.zero_add] at h1
    exact Int.le_trans h1 hab
  exact ⟨Int.le_antisymm ha0 ha, Int.le_antisymm hb0 hb⟩

private lemma eq_zero_of_mul_sq_zero {c a : Int} (hc : c ≠ 0) (h : c * (a * a) = 0) :
    a = 0 := by
  have ha2 : a * a = 0 := (Int.mul_eq_zero.mp h).resolve_left hc
  exact (Int.mul_eq_zero.mp ha2).elim id id

private lemma e6_six_mul_eq (x : Fin 7 → Int) :
    6 * cartanE6Aff x =
      (2 * x 0 - 3 * x 1) * (2 * x 0 - 3 * x 1) +
      (2 * x 0 - 3 * x 3) * (2 * x 0 - 3 * x 3) +
      (2 * x 0 - 3 * x 5) * (2 * x 0 - 3 * x 5) +
      3 * ((x 1 - 2 * x 2) * (x 1 - 2 * x 2)) +
      3 * ((x 3 - 2 * x 4) * (x 3 - 2 * x 4)) +
      3 * ((x 5 - 2 * x 6) * (x 5 - 2 * x 6)) := by
  dsimp [cartanE6Aff]
  ring

private lemma e7_twelve_mul_eq (x : Fin 8 → Int) :
    12 * cartanE7Aff x =
      (3 * x 0 - 4 * x 1) * (3 * x 0 - 4 * x 1) +
      (3 * x 0 - 4 * x 4) * (3 * x 0 - 4 * x 4) +
      2 * ((2 * x 1 - 3 * x 2) * (2 * x 1 - 3 * x 2)) +
      2 * ((2 * x 4 - 3 * x 5) * (2 * x 4 - 3 * x 5)) +
      6 * ((x 2 - 2 * x 3) * (x 2 - 2 * x 3)) +
      6 * ((x 5 - 2 * x 6) * (x 5 - 2 * x 6)) +
      6 * ((x 0 - 2 * x 7) * (x 0 - 2 * x 7)) := by
  dsimp [cartanE7Aff]
  ring

private lemma e6_zero_of_le_zero (x : Fin 7 → Int) (hQ : cartanE6Aff x ≤ 0)
    (hzero : ∃ i : Fin 7, x i = 0) : ∀ i : Fin 7, x i = 0 := by
  have h6 : 6 * cartanE6Aff x ≤ 0 := by
    have hmul : 6 * cartanE6Aff x ≤ 6 * 0 := Int.mul_le_mul_of_nonneg_left hQ (by decide)
    simpa using hmul
  rw [e6_six_mul_eq] at h6
  have hn1 : 0 ≤ (2 * x 0 - 3 * x 1) * (2 * x 0 - 3 * x 1) := sq_nonneg_int _
  have hn2 : 0 ≤ (2 * x 0 - 3 * x 3) * (2 * x 0 - 3 * x 3) := sq_nonneg_int _
  have hn3 : 0 ≤ (2 * x 0 - 3 * x 5) * (2 * x 0 - 3 * x 5) := sq_nonneg_int _
  have hn4 : 0 ≤ 3 * ((x 1 - 2 * x 2) * (x 1 - 2 * x 2)) := scaled_sq_nonneg (by decide) _
  have hn5 : 0 ≤ 3 * ((x 3 - 2 * x 4) * (x 3 - 2 * x 4)) := scaled_sq_nonneg (by decide) _
  have hn6 : 0 ≤ 3 * ((x 5 - 2 * x 6) * (x 5 - 2 * x 6)) := scaled_sq_nonneg (by decide) _
  have ⟨h12345, hz6⟩ := eq_zero_of_add_nonneg_le_zero
    (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg hn1 hn2) hn3) hn4) hn5) hn6 h6
  have ⟨h1234, hz5⟩ := eq_zero_of_add_nonneg_le_zero
    (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg hn1 hn2) hn3) hn4) hn5 (Int.le_of_eq h12345)
  have ⟨h123, hz4⟩ := eq_zero_of_add_nonneg_le_zero
    (Int.add_nonneg (Int.add_nonneg hn1 hn2) hn3) hn4 (Int.le_of_eq h1234)
  have ⟨h12, hz3⟩ := eq_zero_of_add_nonneg_le_zero
    (Int.add_nonneg hn1 hn2) hn3 (Int.le_of_eq h123)
  have ⟨hz1, hz2⟩ := eq_zero_of_add_nonneg_le_zero hn1 hn2 (Int.le_of_eq h12)
  have e01 : 2 * x 0 = 3 * x 1 := Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp hz1).elim id id)
  have e03 : 2 * x 0 = 3 * x 3 := Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp hz2).elim id id)
  have e05 : 2 * x 0 = 3 * x 5 := Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp hz3).elim id id)
  have e12 : x 1 = 2 * x 2 := Int.sub_eq_zero.mp (eq_zero_of_mul_sq_zero (by decide) hz4)
  have e34 : x 3 = 2 * x 4 := Int.sub_eq_zero.mp (eq_zero_of_mul_sq_zero (by decide) hz5)
  have e56 : x 5 = 2 * x 6 := Int.sub_eq_zero.mp (eq_zero_of_mul_sq_zero (by decide) hz6)
  have hx0 : x 0 = 0 := by
    rcases hzero with ⟨⟨v, hv⟩, hi⟩
    match v, hv, hi with
    | 0, _, hi => exact hi
    | 1, _, hi =>
      have hi' : x 1 = 0 := hi
      have h : 2 * x 0 = 0 := by rw [e01, hi']; rfl
      exact (Int.mul_eq_zero.mp h).resolve_left (by decide)
    | 2, _, hi =>
      have hi' : x 2 = 0 := hi
      have h1 : x 1 = 0 := by rw [e12, hi']; rfl
      have h : 2 * x 0 = 0 := by rw [e01, h1]; rfl
      exact (Int.mul_eq_zero.mp h).resolve_left (by decide)
    | 3, _, hi =>
      have hi' : x 3 = 0 := hi
      have h : 2 * x 0 = 0 := by rw [e03, hi']; rfl
      exact (Int.mul_eq_zero.mp h).resolve_left (by decide)
    | 4, _, hi =>
      have hi' : x 4 = 0 := hi
      have h3 : x 3 = 0 := by rw [e34, hi']; rfl
      have h : 2 * x 0 = 0 := by rw [e03, h3]; rfl
      exact (Int.mul_eq_zero.mp h).resolve_left (by decide)
    | 5, _, hi =>
      have hi' : x 5 = 0 := hi
      have h : 2 * x 0 = 0 := by rw [e05, hi']; rfl
      exact (Int.mul_eq_zero.mp h).resolve_left (by decide)
    | 6, _, hi =>
      have hi' : x 6 = 0 := hi
      have h5 : x 5 = 0 := by rw [e56, hi']; rfl
      have h : 2 * x 0 = 0 := by rw [e05, h5]; rfl
      exact (Int.mul_eq_zero.mp h).resolve_left (by decide)
  have hx1 : x 1 = 0 := by
    have h : 3 * x 1 = 0 := by rw [← e01, hx0]; rfl
    exact (Int.mul_eq_zero.mp h).resolve_left (by decide)
  have hx2 : x 2 = 0 := by
    have h : 2 * x 2 = 0 := by rw [← e12, hx1]
    exact (Int.mul_eq_zero.mp h).resolve_left (by decide)
  have hx3 : x 3 = 0 := by
    have h : 3 * x 3 = 0 := by rw [← e03, hx0]; rfl
    exact (Int.mul_eq_zero.mp h).resolve_left (by decide)
  have hx4 : x 4 = 0 := by
    have h : 2 * x 4 = 0 := by rw [← e34, hx3]
    exact (Int.mul_eq_zero.mp h).resolve_left (by decide)
  have hx5 : x 5 = 0 := by
    have h : 3 * x 5 = 0 := by rw [← e05, hx0]; rfl
    exact (Int.mul_eq_zero.mp h).resolve_left (by decide)
  have hx6 : x 6 = 0 := by
    have h : 2 * x 6 = 0 := by rw [← e56, hx5]
    exact (Int.mul_eq_zero.mp h).resolve_left (by decide)
  intro ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact hx0
  | 1, _ => exact hx1
  | 2, _ => exact hx2
  | 3, _ => exact hx3
  | 4, _ => exact hx4
  | 5, _ => exact hx5
  | 6, _ => exact hx6

private lemma e7_zero_of_le_zero (x : Fin 8 → Int) (hQ : cartanE7Aff x ≤ 0)
    (hzero : ∃ i : Fin 8, x i = 0) : ∀ i : Fin 8, x i = 0 := by
  have h12 : 12 * cartanE7Aff x ≤ 0 := by
    have hmul : 12 * cartanE7Aff x ≤ 12 * 0 := Int.mul_le_mul_of_nonneg_left hQ (by decide)
    simpa using hmul
  rw [e7_twelve_mul_eq] at h12
  have hn1 : 0 ≤ (3 * x 0 - 4 * x 1) * (3 * x 0 - 4 * x 1) := sq_nonneg_int _
  have hn2 : 0 ≤ (3 * x 0 - 4 * x 4) * (3 * x 0 - 4 * x 4) := sq_nonneg_int _
  have hn3 : 0 ≤ 2 * ((2 * x 1 - 3 * x 2) * (2 * x 1 - 3 * x 2)) := scaled_sq_nonneg (by decide) _
  have hn4 : 0 ≤ 2 * ((2 * x 4 - 3 * x 5) * (2 * x 4 - 3 * x 5)) := scaled_sq_nonneg (by decide) _
  have hn5 : 0 ≤ 6 * ((x 2 - 2 * x 3) * (x 2 - 2 * x 3)) := scaled_sq_nonneg (by decide) _
  have hn6 : 0 ≤ 6 * ((x 5 - 2 * x 6) * (x 5 - 2 * x 6)) := scaled_sq_nonneg (by decide) _
  have hn7 : 0 ≤ 6 * ((x 0 - 2 * x 7) * (x 0 - 2 * x 7)) := scaled_sq_nonneg (by decide) _
  have ⟨h123456, hz7⟩ := eq_zero_of_add_nonneg_le_zero
    (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg hn1 hn2) hn3) hn4) hn5) hn6)
    hn7 h12
  have ⟨h12345, hz6⟩ := eq_zero_of_add_nonneg_le_zero
    (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg hn1 hn2) hn3) hn4) hn5)
    hn6 (Int.le_of_eq h123456)
  have ⟨h1234, hz5⟩ := eq_zero_of_add_nonneg_le_zero
    (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg hn1 hn2) hn3) hn4)
    hn5 (Int.le_of_eq h12345)
  have ⟨h123, hz4⟩ := eq_zero_of_add_nonneg_le_zero
    (Int.add_nonneg (Int.add_nonneg hn1 hn2) hn3)
    hn4 (Int.le_of_eq h1234)
  have ⟨h12a, hz3⟩ := eq_zero_of_add_nonneg_le_zero
    (Int.add_nonneg hn1 hn2) hn3 (Int.le_of_eq h123)
  have ⟨hz1, hz2⟩ := eq_zero_of_add_nonneg_le_zero hn1 hn2 (Int.le_of_eq h12a)
  have e01 : 3 * x 0 = 4 * x 1 := Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp hz1).elim id id)
  have e04 : 3 * x 0 = 4 * x 4 := Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp hz2).elim id id)
  have e12 : 2 * x 1 = 3 * x 2 := Int.sub_eq_zero.mp (eq_zero_of_mul_sq_zero (by decide) hz3)
  have e45 : 2 * x 4 = 3 * x 5 := Int.sub_eq_zero.mp (eq_zero_of_mul_sq_zero (by decide) hz4)
  have e23 : x 2 = 2 * x 3 := Int.sub_eq_zero.mp (eq_zero_of_mul_sq_zero (by decide) hz5)
  have e56 : x 5 = 2 * x 6 := Int.sub_eq_zero.mp (eq_zero_of_mul_sq_zero (by decide) hz6)
  have e07 : x 0 = 2 * x 7 := Int.sub_eq_zero.mp (eq_zero_of_mul_sq_zero (by decide) hz7)
  have hx0 : x 0 = 0 := by
    rcases hzero with ⟨⟨v, hv⟩, hi⟩
    match v, hv, hi with
    | 0, _, hi => exact hi
    | 1, _, hi =>
      have hi' : x 1 = 0 := hi
      have h : 3 * x 0 = 0 := by rw [e01, hi']; rfl
      exact (Int.mul_eq_zero.mp h).resolve_left (by decide)
    | 2, _, hi =>
      have hi' : x 2 = 0 := hi
      have h1 : 2 * x 1 = 0 := by rw [e12, hi']; rfl
      have hx1' : x 1 = 0 := (Int.mul_eq_zero.mp h1).resolve_left (by decide)
      have h : 3 * x 0 = 0 := by rw [e01, hx1']; rfl
      exact (Int.mul_eq_zero.mp h).resolve_left (by decide)
    | 3, _, hi =>
      have hi' : x 3 = 0 := hi
      have h2 : x 2 = 0 := by rw [e23, hi']; rfl
      have h1 : 2 * x 1 = 0 := by rw [e12, h2]; rfl
      have hx1' : x 1 = 0 := (Int.mul_eq_zero.mp h1).resolve_left (by decide)
      have h : 3 * x 0 = 0 := by rw [e01, hx1']; rfl
      exact (Int.mul_eq_zero.mp h).resolve_left (by decide)
    | 4, _, hi =>
      have hi' : x 4 = 0 := hi
      have h : 3 * x 0 = 0 := by rw [e04, hi']; rfl
      exact (Int.mul_eq_zero.mp h).resolve_left (by decide)
    | 5, _, hi =>
      have hi' : x 5 = 0 := hi
      have h4 : 2 * x 4 = 0 := by rw [e45, hi']; rfl
      have hx4' : x 4 = 0 := (Int.mul_eq_zero.mp h4).resolve_left (by decide)
      have h : 3 * x 0 = 0 := by rw [e04, hx4']; rfl
      exact (Int.mul_eq_zero.mp h).resolve_left (by decide)
    | 6, _, hi =>
      have hi' : x 6 = 0 := hi
      have h5 : x 5 = 0 := by rw [e56, hi']; rfl
      have h4 : 2 * x 4 = 0 := by rw [e45, h5]; rfl
      have hx4' : x 4 = 0 := (Int.mul_eq_zero.mp h4).resolve_left (by decide)
      have h : 3 * x 0 = 0 := by rw [e04, hx4']; rfl
      exact (Int.mul_eq_zero.mp h).resolve_left (by decide)
    | 7, _, hi =>
      have hi' : x 7 = 0 := hi
      rw [e07, hi']; rfl
  have hx1 : x 1 = 0 := by
    have h : 4 * x 1 = 0 := by rw [← e01, hx0]; rfl
    exact (Int.mul_eq_zero.mp h).resolve_left (by decide)
  have hx2 : x 2 = 0 := by
    have h : 3 * x 2 = 0 := by rw [← e12, hx1]; rfl
    exact (Int.mul_eq_zero.mp h).resolve_left (by decide)
  have hx3 : x 3 = 0 := by
    have h : 2 * x 3 = 0 := by rw [← e23, hx2]
    exact (Int.mul_eq_zero.mp h).resolve_left (by decide)
  have hx4 : x 4 = 0 := by
    have h : 4 * x 4 = 0 := by rw [← e04, hx0]; rfl
    exact (Int.mul_eq_zero.mp h).resolve_left (by decide)
  have hx5 : x 5 = 0 := by
    have h : 3 * x 5 = 0 := by rw [← e45, hx4]; rfl
    exact (Int.mul_eq_zero.mp h).resolve_left (by decide)
  have hx6 : x 6 = 0 := by
    have h : 2 * x 6 = 0 := by rw [← e56, hx5]
    exact (Int.mul_eq_zero.mp h).resolve_left (by decide)
  have hx7 : x 7 = 0 := by
    have h : 2 * x 7 = 0 := by rw [← e07, hx0]
    exact (Int.mul_eq_zero.mp h).resolve_left (by decide)
  intro ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact hx0
  | 1, _ => exact hx1
  | 2, _ => exact hx2
  | 3, _ => exact hx3
  | 4, _ => exact hx4
  | 5, _ => exact hx5
  | 6, _ => exact hx6
  | 7, _ => exact hx7

private def nullE6 : Fin 7 → Int
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 2
  | ⟨6, _⟩ => 1

private def nullE7 : Fin 8 → Int
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 3
  | ⟨5, _⟩ => 2
  | ⟨6, _⟩ => 1
  | ⟨7, _⟩ => 2

private lemma all_true_or_proper {n : Nat} (T : Fin n → Bool) :
    (∀ i : Fin n, T i = true) ∨ IsProperSubset T := by
  have aux : ∀ (l : List (Fin n)),
      (∀ i ∈ l, T i = true) ∨ (∃ i : Fin n, T i = false) := by
    intro l
    induction l with
    | nil => exact Or.inl (fun _ h => False.elim (List.not_mem_nil h))
    | cons a as ih =>
      cases hTa : T a with
      | false => exact Or.inr ⟨a, hTa⟩
      | true =>
        cases ih with
        | inl hall =>
          refine Or.inl ?_
          intro i hi
          cases List.mem_cons.mp hi with
          | inl heq => subst heq; exact hTa
          | inr hmem => exact hall i hmem
        | inr hex => exact Or.inr hex
  cases aux (List.finRange n) with
  | inl hall => exact Or.inl (fun i => hall i (List.mem_finRange i))
  | inr hex => exact Or.inr hex

private lemma countP_lt_length_of_false {α : Type} (p : α → Bool) :
    ∀ (l : List α) (a : α), a ∈ l → p a = false → l.countP p < l.length
  | [], _, h, _ => False.elim (List.not_mem_nil h)
  | x :: xs, a, h, hp => by
    cases List.mem_cons.mp h with
    | inl hxa =>
      subst hxa
      simp only [List.countP_cons, hp, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      exact Nat.lt_succ_of_le List.countP_le_length
    | inr hxs =>
      simp only [List.countP_cons, List.length_cons]
      have ih := countP_lt_length_of_false p xs a hxs hp
      cases p x <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact Nat.lt_succ_of_lt ih
      · exact Nat.succ_lt_succ ih

private lemma card_le_of_proper {n : Nat} (T : Fin (n + 1) → Bool) (hp : IsProperSubset T) :
    subsetCard T ≤ n := by
  rcases hp with ⟨i, hi⟩
  have hlt : (List.finRange (n + 1)).countP T < (List.finRange (n + 1)).length :=
    countP_lt_length_of_false T (List.finRange (n + 1)) i (List.mem_finRange i) hi
  rw [List.length_finRange] at hlt
  exact Nat.le_of_lt_succ hlt

private lemma e6_spherical_iff_proper (T : Fin 7 → Bool) :
    IsSpherical cartanE6Aff T ↔ IsProperSubset T := by
  constructor
  · intro hsph
    cases all_true_or_proper T with
    | inr hprop => exact hprop
    | inl hall =>
      have hpos : 0 < cartanE6Aff nullE6 := by
        apply hsph nullE6
        · intro i hi
          rw [hall i] at hi
          exact Bool.noConfusion hi
        · exact ⟨⟨0, by decide⟩, by decide⟩
      have hzero : cartanE6Aff nullE6 = 0 := by decide
      rw [hzero] at hpos
      exact False.elim (Int.lt_irrefl 0 hpos)
  · intro ⟨j, hj⟩ x hsupp ⟨k, hk⟩
    rcases Decidable.em (0 < cartanE6Aff x) with hpos | hnot
    · exact hpos
    · have hle : cartanE6Aff x ≤ 0 := Int.not_lt.mp hnot
      have hall := e6_zero_of_le_zero x hle ⟨j, hsupp j hj⟩
      exact False.elim (hk (hall k))

private lemma e7_spherical_iff_proper (T : Fin 8 → Bool) :
    IsSpherical cartanE7Aff T ↔ IsProperSubset T := by
  constructor
  · intro hsph
    cases all_true_or_proper T with
    | inr hprop => exact hprop
    | inl hall =>
      have hpos : 0 < cartanE7Aff nullE7 := by
        apply hsph nullE7
        · intro i hi
          rw [hall i] at hi
          exact Bool.noConfusion hi
        · exact ⟨⟨0, by decide⟩, by decide⟩
      have hzero : cartanE7Aff nullE7 = 0 := by decide
      rw [hzero] at hpos
      exact False.elim (Int.lt_irrefl 0 hpos)
  · intro ⟨j, hj⟩ x hsupp ⟨k, hk⟩
    rcases Decidable.em (0 < cartanE7Aff x) with hpos | hnot
    · exact hpos
    · have hle : cartanE7Aff x ≤ 0 := Int.not_lt.mp hnot
      have hall := e7_zero_of_le_zero x hle ⟨j, hsupp j hj⟩
      exact False.elim (hk (hall k))

private lemma e6_part :
    (∀ T : Fin 7 → Bool, IsSpherical cartanE6Aff T ↔ IsProperSubset T) ∧
    (∀ T : Fin 7 → Bool, IsSpherical cartanE6Aff T → subsetCard T ≤ 6) ∧
    (∃ T : Fin 7 → Bool, IsSpherical cartanE6Aff T ∧ subsetCard T = 6) ∧
    salvettiCells 7 6 = 7 ∧ salvettiCells 7 7 = 0 ∧ salvettiEuler 7 = 1 := by
  refine ⟨e6_spherical_iff_proper, ?_, ?_, rfl, rfl, rfl⟩
  · intro T hsph
    exact card_le_of_proper T ((e6_spherical_iff_proper T).mp hsph)
  · refine ⟨fun i => decide (i.val < 6), ?_, rfl⟩
    exact (e6_spherical_iff_proper _).mpr ⟨⟨6, by decide⟩, rfl⟩

private lemma e7_part :
    (∀ T : Fin 8 → Bool, IsSpherical cartanE7Aff T ↔ IsProperSubset T) ∧
    (∀ T : Fin 8 → Bool, IsSpherical cartanE7Aff T → subsetCard T ≤ 7) ∧
    (∃ T : Fin 8 → Bool, IsSpherical cartanE7Aff T ∧ subsetCard T = 7) ∧
    salvettiCells 8 7 = 8 ∧ salvettiCells 8 8 = 0 ∧ salvettiEuler 8 = -1 := by
  refine ⟨e7_spherical_iff_proper, ?_, ?_, rfl, rfl, rfl⟩
  · intro T hsph
    exact card_le_of_proper T ((e7_spherical_iff_proper T).mp hsph)
  · refine ⟨fun i => decide (i.val < 7), ?_, rfl⟩
    exact (e7_spherical_iff_proper _).mpr ⟨⟨7, by decide⟩, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_415382.main :=
  ⟨e6_part, e7_part⟩
