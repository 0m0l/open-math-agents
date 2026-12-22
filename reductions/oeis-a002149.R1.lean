import OMAStatements.S_oeis_a002149

namespace OMA.R_oeis_a002149_R1
open OMA.S_oeis_a002149

/-
For p = 8 * i + 3, digit i in base 2^18 stores the reduced form count.
The largest possible sum of the row bounds is 316 * 634 < 2^18.
The geometric series in each row lets the kernel count all p at once.
Only the first 37500 digits are used.
-/

def H1 : Prop :=
  ∀ p h : ℕ, p.Prime → p % 8 = 3 → p ≤ 300000 →
    (HasClassNumber p h ↔
      (List.range (Nat.sqrt (p / 3))).foldl (fun total i =>
        let a := i + 1
        (List.range (a + 1)).foldl (fun s b =>
          let t := p + b * b
          let c := t / (4 * a)
          if t % (4 * a) = 0 ∧ a ≤ c then
            if b = 0 ∨ b = a ∨ a = c then s + 1 else s + 2
          else s) total) 0 = h)

def H2 : Prop :=
  ∀ n p : ℕ, 2 * n + 1 ≤ 41 → p.Prime → p % 8 = 3 →
    HasClassNumber p (2 * n + 1) → p ≤ 300000

lemma digit_add (x y i : ℕ)
    (h : ∀ j ≤ i, x / 262144 ^ j % 262144 + y / 262144 ^ j % 262144 < 262144) :
    (x + y) / 262144 ^ i % 262144 =
      x / 262144 ^ i % 262144 + y / 262144 ^ i % 262144 := by
  have hd : ∀ j ≤ i, (x + y) / 262144 ^ j = x / 262144 ^ j + y / 262144 ^ j := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hl := h j (by omega)
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul x,
        ← Nat.div_div_eq_div_mul y, ih (by omega)]
      omega
  rw [hd i le_rfl, Nat.add_mod, Nat.mod_eq_of_lt (h i le_rfl)]

lemma digits_sum (l : List ℕ) (f : ℕ → ℕ) (w : ℕ)
    (hl : l.length * w < 262144)
    (hf : ∀ a ∈ l, ∀ j < 37500, f a / 262144 ^ j % 262144 ≤ w) :
    ∀ i < 37500, ((l.map f).sum / 262144 ^ i % 262144 =
        (l.map fun a => f a / 262144 ^ i % 262144).sum) ∧
      (l.map f).sum / 262144 ^ i % 262144 ≤ l.length * w := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Nat.succ_mul] at hl ⊢
    specialize ih (by omega) (fun b hb => hf b (List.mem_cons_of_mem _ hb))
    have ha := hf a (by simp)
    intro i hi
    simp only [List.map_cons, List.sum_cons]
    rw [digit_add _ _ i (by
      intro j hj
      have h₁ := ha j (by omega)
      have h₂ := (ih j (by omega)).2
      omega)]
    exact ⟨congrArg (_ + ·) (ih i hi).1, by
      have := (ih i hi).2
      have := ha i hi
      omega⟩

lemma digit_scaled (t i h : ℕ) (hh : h < 262144) :
    h * 262144 ^ t / 262144 ^ i % 262144 = if i = t then h else 0 := by
  rcases lt_trichotomy t i with hti | hti | hti
  · have ht : h * 262144 ^ t < 262144 ^ i := by
      calc
        _ < 262144 * 262144 ^ t := Nat.mul_lt_mul_of_pos_right hh (by positivity)
        _ = 262144 ^ (t + 1) := (pow_succ' _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by decide) hti
    rw [Nat.div_eq_of_lt ht, if_neg (by omega)]
  · subst i
    rw [Nat.mul_div_cancel _ (by positivity), Nat.mod_eq_of_lt hh, if_pos rfl]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ t by omega)
    rw [hk, Nat.add_assoc, pow_add, mul_left_comm, Nat.mul_div_cancel_left _ (by positivity),
      pow_add, pow_one, mul_left_comm, Nat.mul_mod_right, if_neg (by omega)]

lemma geom_step (a k : ℕ) (ha : 0 < a) :
    (262144 ^ (a * (k + 1)) - 1) / (262144 ^ a - 1) =
    (262144 ^ (a * k) - 1) / (262144 ^ a - 1) + 262144 ^ (a * k) := by
  have hy : 1 < 262144 ^ a := one_lt_pow₀ (by decide) (by omega)
  have hx : 0 < 262144 ^ (a * k) := by positivity
  have hxy := Nat.le_mul_of_pos_right (262144 ^ (a * k)) (show 0 < 262144 ^ a by omega)
  rw [Nat.mul_succ, pow_add, show 262144 ^ (a * k) * 262144 ^ a - 1 =
    (262144 ^ (a * k) - 1) + 262144 ^ (a * k) * (262144 ^ a - 1) by
      rw [Nat.mul_sub_left_distrib, mul_one]
      omega, Nat.add_mul_div_right _ _ (by omega)]

-- The quotient is a geometric series. Its digits occupy a single progression.
lemma digit_geom (a t k h : ℕ) (ha : 0 < a) (hh : h < 262144) :
    ∀ i : ℕ, h * 262144 ^ t * ((262144 ^ (a * k) - 1) / (262144 ^ a - 1)) /
        262144 ^ i % 262144 = if ∃ j < k, i = t + a * j then h else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro i
    rw [geom_step _ _ ha, mul_add, mul_assoc h _ (262144 ^ (a * k)), ← pow_add]
    have sep : ∀ j < k, t + a * j < t + a * k :=
      fun j hj => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hj ha) _
    rw [digit_add _ _ i (by
      intro b _
      rw [ih, digit_scaled _ _ _ hh]
      split_ifs with he eq
      · obtain ⟨j, hj, he⟩ := he
        have := sep j hj
        omega
      all_goals omega), ih, digit_scaled _ _ _ hh]
    have aux : (∃ j < k + 1, i = t + a * j) ↔ (∃ j < k, i = t + a * j) ∨ i = t + a * k := by
      constructor
      · rintro ⟨j, hj, he⟩
        rcases Nat.lt_or_eq_of_le (show j ≤ k by omega) with hl | rfl
        · exact Or.inl ⟨j, hl, he⟩
        · exact Or.inr he
      · rintro (⟨j, hj, he⟩ | he)
        · exact ⟨j, by omega, he⟩
        · exact ⟨k, by omega, he⟩
    by_cases he : ∃ j < k, i = t + a * j
    · have hne : i ≠ t + a * k := by
        obtain ⟨j, hj, he⟩ := he
        have := sep j hj
        omega
      rw [if_pos he, if_neg hne, if_pos (aux.mpr (Or.inl he)), add_zero]
    · rw [if_neg he, zero_add]
      by_cases heq : i = t + a * k
      · rw [if_pos heq, if_pos (aux.mpr (Or.inr heq))]
      · rw [if_neg heq, if_neg (mt aux.mp (not_or.mpr ⟨he, heq⟩))]

lemma sq_mod (b : ℕ) :
    (b % 2 = 1 ∧ b * b % 8 = 1) ∨ (b % 2 = 0 ∧ (b * b % 8 = 0 ∨ b * b % 8 = 4)) := by
  have tab : ∀ x < 8, (x % 2 = 1 ∧ x * x % 8 = 1) ∨
      (x % 2 = 0 ∧ (x * x % 8 = 0 ∨ x * x % 8 = 4)) := by decide
  have := tab (b % 8) (by omega)
  rw [Nat.mul_mod]
  omega

lemma form_parity (i a b c : ℕ) (he : 8 * i + 3 + b * b = 4 * a * c) :
    a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 := by
  rw [mul_assoc] at he
  have hb := sq_mod b
  have hac : a * c % 2 = 1 := by omega
  rw [Nat.mul_mod] at hac
  rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with h | h <;> rw [h] at hac <;>
    simp only [zero_mul, one_mul, Nat.mod_mod] at hac <;> omega

-- For fixed a and absolute middle coefficient b, set c = a + 2 * d + 2 * j.
-- The admissible indices i then form a progression of step a.
lemma progression (i a b d : ℕ) (hi : i < 37500) (ha : 0 < a) (hb : b ≤ a) :
    (a % 2 = 1 ∧ b % 2 = 1 ∧ ∃ j < 37500 / a + 1,
      i = (a * a - b * b) / 8 + (3 * a * a - 3) / 8 + a * d + a * j) ↔
    ((8 * i + 3 + b * b) % (4 * a) = 0 ∧ a + 2 * d ≤ (8 * i + 3 + b * b) / (4 * a)) := by
  have hba : b * b ≤ a * a := Nat.mul_self_le_mul_self hb
  have ha' : 0 < a * a := by positivity
  have heq : ∀ j : ℕ, a % 2 = 1 → b % 2 = 1 →
      (i = (a * a - b * b) / 8 + (3 * a * a - 3) / 8 + a * d + a * j ↔
       8 * i + 3 + b * b = 4 * a * (a + 2 * d + 2 * j)) := by
    intro j h₁ h₂
    have h₃ := sq_mod a
    have h₄ := sq_mod b
    rw [show 4 * a * (a + 2 * d + 2 * j) = 4 * (a * a) + 8 * (a * d) + 8 * (a * j) by ring,
      mul_assoc 3 a a]
    omega
  constructor
  · rintro ⟨h₁, h₂, j, _, hj⟩
    rw [(heq j h₁ h₂).mp hj, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by positivity)]
    omega
  · rintro ⟨hm, hl⟩
    let c := (8 * i + 3 + b * b) / (4 * a)
    have hc : 8 * i + 3 + b * b = 4 * a * c := by
      simpa only [hm, zero_add] using (Nat.mod_add_div (8 * i + 3 + b * b) (4 * a)).symm
    obtain ⟨h₁, h₂, h₃⟩ := form_parity i a b c hc
    change a + 2 * d ≤ c at hl
    have hrep : ∃ j : ℕ, c = a + 2 * d + 2 * j := ⟨(c - (a + 2 * d)) / 2, by omega⟩
    obtain ⟨j, hj⟩ := hrep
    rw [hj] at hc
    have he := (heq j h₁ h₂).mpr hc
    exact ⟨h₁, h₂, j, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le ha).mpr
      (by rw [mul_comm]; omega)), he⟩

lemma part_digit (i a b d : ℕ) (hi : i < 37500) (ha : 0 < a) (hb : b ≤ a) :
    (fun (a b d : ℕ) =>
      if a % 2 = 1 ∧ b % 2 = 1 then
        262144 ^ ((a * a - b * b) / 8 + (3 * a * a - 3) / 8 + a * d) *
          ((262144 ^ (a * (37500 / a + 1)) - 1) / (262144 ^ a - 1))
      else 0) a b d / 262144 ^ i % 262144 =
      if (8 * i + 3 + b * b) % (4 * a) = 0 ∧ a + 2 * d ≤ (8 * i + 3 + b * b) / (4 * a) then
        1 else 0 := by
  have hp := progression i a b d hi ha hb
  dsimp only
  split_ifs with hpar hvalid
  · obtain ⟨_, _, hj⟩ := hp.mpr hvalid
    have he := digit_geom a ((a * a - b * b) / 8 + (3 * a * a - 3) / 8 + a * d) (37500 / a + 1) 1
      ha (by decide) i
    rw [one_mul, if_pos hj] at he
    exact he
  · have hn : ¬ ∃ j < 37500 / a + 1,
        i = (a * a - b * b) / 8 + (3 * a * a - 3) / 8 + a * d + a * j :=
      fun hj => hvalid (hp.mp ⟨hpar.1, hpar.2, hj⟩)
    have he := digit_geom a ((a * a - b * b) / 8 + (3 * a * a - 3) / 8 + a * d) (37500 / a + 1) 1
      ha (by decide) i
    rw [one_mul, if_neg hn] at he
    exact he
  · rename_i hv
    exact (hpar ⟨(hp.mpr hv).1, (hp.mpr hv).2.1⟩).elim
  · simp

-- Count the nonnegative sign from d = 0. For the negative sign we need
-- b < a and a < c, so its progression starts one step later at d = 1.
lemma piece_digit (a b : ℕ) (ha : 0 < a) (hb : b ≤ a) :
    let part := (fun (a b d : ℕ) =>
      if a % 2 = 1 ∧ b % 2 = 1 then
        262144 ^ ((a * a - b * b) / 8 + (3 * a * a - 3) / 8 + a * d) *
          ((262144 ^ (a * (37500 / a + 1)) - 1) / (262144 ^ a - 1))
      else 0)
    let v := part a b 0 + (if b < a then part a b 1 else 0)
    ∀ i < 37500, v / 262144 ^ i % 262144 = (fun (p a b : ℕ) =>
      let t := p + b * b
      let c := t / (4 * a)
      if t % (4 * a) = 0 ∧ a ≤ c then
        if b = 0 ∨ b = a ∨ a = c then 1 else 2
      else 0) (8 * i + 3) a b ∧
      v / 262144 ^ i % 262144 ≤ 2 := by
  intro part v i hi
  have h1 : ∀ (j : ℕ), j < 37500 →
      (if b < a then part a b 1 else 0) / 262144 ^ j % 262144 =
      if b < a ∧ (8 * j + 3 + b * b) % (4 * a) = 0 ∧ a + 2 ≤ (8 * j + 3 + b * b) / (4 * a) then
        1 else 0 := by
    intro j hj
    by_cases h : b < a
    · simp only [h, if_true, true_and]
      exact part_digit j a b 1 hj ha hb
    · simp [h]
  have h0 : ∀ (j : ℕ), j < 37500 → part a b 0 / 262144 ^ j % 262144 =
      if (8 * j + 3 + b * b) % (4 * a) = 0 ∧ a ≤ (8 * j + 3 + b * b) / (4 * a) then 1 else 0 :=
    fun j hj => part_digit j a b 0 hj ha hb
  dsimp only [v]
  rw [digit_add _ _ i (by
    intro j hj
    rw [h0 j (by omega), h1 j (by omega)]
    split_ifs <;> omega), h0 i hi, h1 i hi]
  have hp : (8 * i + 3 + b * b) % (4 * a) = 0 →
      a % 2 = 1 ∧ b % 2 = 1 ∧ ((8 * i + 3 + b * b) / (4 * a)) % 2 = 1 := by
    intro hm
    exact form_parity _ _ _ _ (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)).symm
  by_cases hm : (8 * i + 3 + b * b) % (4 * a) = 0
  · specialize hp hm
    split_ifs <;> omega
  · simp [hm]

-- Factor out the common geometric series and shift after summing over b.
lemma row_sum (a : ℕ) (l : List ℕ) :
    let part := (fun (a b d : ℕ) =>
      if a % 2 = 1 ∧ b % 2 = 1 then
        262144 ^ ((a * a - b * b) / 8 + (3 * a * a - 3) / 8 + a * d) *
          ((262144 ^ (a * (37500 / a + 1)) - 1) / (262144 ^ a - 1))
      else 0)
    (if a % 2 = 1 then
        let w := fun b : ℕ => if b % 2 = 1 then 262144 ^ ((a * a - b * b) / 8) else 0
        let g := (262144 ^ (a * (37500 / a + 1)) - 1) / (262144 ^ a - 1)
        let t := (l.map w).sum
        let u := (l.map fun b => if b < a then w b else 0).sum
        (t + u * 262144 ^ a) * (262144 ^ ((3 * a * a - 3) / 8) * g)
      else 0) =
      (l.map fun b => part a b 0 + (if b < a then part a b 1 else 0)).sum := by
  intro part
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    by_cases h : a % 2 = 1
    · simp only [List.map_cons, List.sum_cons, part, h, true_and, mul_zero,
        mul_one, add_zero]
      by_cases hb : b % 2 = 1 <;> by_cases hba : b < a <;>
        simp only [hb, hba, if_true, if_false, pow_add] <;> ring
    · simp [part, h]

lemma row_digit (a : ℕ) (ha : 0 < a) (ha' : a ≤ 316) :
    let row := fun a : ℕ =>
      if a % 2 = 1 then
        let w := fun b : ℕ => if b % 2 = 1 then 262144 ^ ((a * a - b * b) / 8) else 0
        let g := (262144 ^ (a * (37500 / a + 1)) - 1) / (262144 ^ a - 1)
        let t := ((List.range (a + 1)).map w).sum
        let u := ((List.range (a + 1)).map fun b => if b < a then w b else 0).sum
        (t + u * 262144 ^ a) * (262144 ^ ((3 * a * a - 3) / 8) * g)
      else 0
    let weight := (fun (p a b : ℕ) =>
      let t := p + b * b
      let c := t / (4 * a)
      if t % (4 * a) = 0 ∧ a ≤ c then
        if b = 0 ∨ b = a ∨ a = c then 1 else 2
      else 0)
    ∀ i < 37500, row a / 262144 ^ i % 262144 =
        ((List.range (a + 1)).map (weight (8 * i + 3) a)).sum ∧
      row a / 262144 ^ i % 262144 ≤ 634 := by
  intro row weight i hi
  let part := (fun (a b d : ℕ) =>
      if a % 2 = 1 ∧ b % 2 = 1 then
        262144 ^ ((a * a - b * b) / 8 + (3 * a * a - 3) / 8 + a * d) *
          ((262144 ^ (a * (37500 / a + 1)) - 1) / (262144 ^ a - 1))
      else 0)
  let v := fun b => part a b 0 + (if b < a then part a b 1 else 0)
  have he : row a = ((List.range (a + 1)).map v).sum := row_sum a _
  rw [he]
  have h := digits_sum (List.range (a + 1)) v 2 (by rw [List.length_range]; omega)
    (fun b hb j hj => (piece_digit a b ha (by have := List.mem_range.mp hb; omega) j hj).2)
    i hi
  constructor
  · rw [h.1]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b hb
    exact (piece_digit a b ha (by have := List.mem_range.mp hb; omega) i hi).1
  · have hle := h.2
    rw [List.length_range] at hle
    omega

lemma packed_digit (i : ℕ) (hi : i < 37500) :
    let x : ℕ := ((List.range 316).map fun i =>
      let a := i + 1
      if a % 2 = 1 then
        let w := fun b : ℕ => if b % 2 = 1 then 262144 ^ ((a * a - b * b) / 8) else 0
        let g := (262144 ^ (a * (37500 / a + 1)) - 1) / (262144 ^ a - 1)
        let t := ((List.range (a + 1)).map w).sum
        let u := ((List.range (a + 1)).map fun b => if b < a then w b else 0).sum
        (t + u * 262144 ^ a) * (262144 ^ ((3 * a * a - 3) / 8) * g)
      else 0).sum
    let weight := (fun (p a b : ℕ) =>
      let t := p + b * b
      let c := t / (4 * a)
      if t % (4 * a) = 0 ∧ a ≤ c then
        if b = 0 ∨ b = a ∨ a = c then 1 else 2
      else 0)
    let p := 8 * i + 3
    x / 262144 ^ i % 262144 =
      ((List.range 316).map fun r => ((List.range (r + 1 + 1)).map (weight p (r + 1))).sum).sum := by
  intro x weight p
  let row := fun a : ℕ =>
      if a % 2 = 1 then
        let w := fun b : ℕ => if b % 2 = 1 then 262144 ^ ((a * a - b * b) / 8) else 0
        let g := (262144 ^ (a * (37500 / a + 1)) - 1) / (262144 ^ a - 1)
        let t := ((List.range (a + 1)).map w).sum
        let u := ((List.range (a + 1)).map fun b => if b < a then w b else 0).sum
        (t + u * 262144 ^ a) * (262144 ^ ((3 * a * a - 3) / 8) * g)
      else 0
  let f := fun r => row (r + 1)
  have h := digits_sum (List.range 316) f 634 (by rw [List.length_range]; decide)
    (fun r hr j hj => (row_digit (r + 1) (by omega) (List.mem_range.mp hr) j hj).2) i hi
  refine h.1.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  exact (row_digit (r + 1) (by omega) (List.mem_range.mp hr) i hi).1

-- Relate map and sum to the two accumulating folds in H1.
lemma fold_row (l : List ℕ) (p a total : ℕ) :
    let weight := (fun (p a b : ℕ) =>
      let t := p + b * b
      let c := t / (4 * a)
      if t % (4 * a) = 0 ∧ a ≤ c then
        if b = 0 ∨ b = a ∨ a = c then 1 else 2
      else 0)
    l.foldl (fun s b =>
      let t := p + b * b
      let c := t / (4 * a)
      if t % (4 * a) = 0 ∧ a ≤ c then
        if b = 0 ∨ b = a ∨ a = c then s + 1 else s + 2
      else s) total =
      total + (l.map (weight p a)).sum := by
  intro weight
  induction l generalizing total with
  | nil => simp
  | cons b l ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, ← add_assoc]
    dsimp only [weight]
    split_ifs <;> simp

lemma fold_rows (l : List ℕ) (p total : ℕ) :
    let weight := (fun (p a b : ℕ) =>
      let t := p + b * b
      let c := t / (4 * a)
      if t % (4 * a) = 0 ∧ a ≤ c then
        if b = 0 ∨ b = a ∨ a = c then 1 else 2
      else 0)
    l.foldl (fun total i =>
      let a := i + 1
      (List.range (a + 1)).foldl (fun s b =>
        let t := p + b * b
        let c := t / (4 * a)
        if t % (4 * a) = 0 ∧ a ≤ c then
          if b = 0 ∨ b = a ∨ a = c then s + 1 else s + 2
        else s) total) total =
      total + (l.map fun r => ((List.range (r + 1 + 1)).map (weight p (r + 1))).sum).sum := by
  intro weight
  induction l generalizing total with
  | nil => simp
  | cons b l ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, ← add_assoc]
    exact congrArg (· + _) (fold_row (List.range (b + 1 + 1)) p (b + 1) total)

lemma range_pad (f : ℕ → ℕ) (m n : ℕ) (h : m ≤ n) (hz : ∀ r ≥ m, f r = 0) :
    ((List.range m).map f).sum = ((List.range n).map f).sum := by
  induction n with
  | zero => rw [show m = 0 by omega]
  | succ n ih =>
    by_cases he : m = n + 1
    · rw [he]
    · rw [List.range_succ, List.map_append, List.sum_append, ih (by omega)]
      simp [hz n (by omega)]

-- Extending to a fixed 316 rows adds zero because 4*a*c - b*b ≥ 3*a*a.
lemma tail_row (p a : ℕ) (ha : Nat.sqrt (p / 3) < a) :
    let weight := (fun (p a b : ℕ) =>
      let t := p + b * b
      let c := t / (4 * a)
      if t % (4 * a) = 0 ∧ a ≤ c then
        if b = 0 ∨ b = a ∨ a = c then 1 else 2
      else 0)
    ((List.range (a + 1)).map (weight p a)).sum = 0 := by
  intro weight
  have hz : ∀ b ∈ List.range (a + 1), weight p a b = 0 := by
    intro b hb
    have hba : b ≤ a := Nat.le_of_lt_succ (List.mem_range.mp hb)
    dsimp only [weight]
    rw [if_neg]
    rintro ⟨hm, hl⟩
    have he : 4 * a * a ≤ p + b * b :=
      (Nat.mul_le_mul_left (4 * a) hl).trans_eq (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm))
    rw [mul_assoc] at he
    have := Nat.mul_self_le_mul_self hba
    have := Nat.sqrt_lt.mp ha
    omega
  suffices ∀ l : List ℕ, (∀ b ∈ l, weight p a b = 0) → (l.map (weight p a)).sum = 0 from
    this _ hz
  intro l
  induction l with
  | nil => simp
  | cons b l ih =>
    intro h
    rw [List.map_cons, List.sum_cons, h b (by simp), zero_add]
    exact ih fun c hc => h c (List.mem_cons_of_mem _ hc)

lemma decode (p : ℕ) (hr : p % 8 = 3) (hp : p ≤ 300000) :
    let x : ℕ := ((List.range 316).map fun i =>
      let a := i + 1
      if a % 2 = 1 then
        let w := fun b : ℕ => if b % 2 = 1 then 262144 ^ ((a * a - b * b) / 8) else 0
        let g := (262144 ^ (a * (37500 / a + 1)) - 1) / (262144 ^ a - 1)
        let t := ((List.range (a + 1)).map w).sum
        let u := ((List.range (a + 1)).map fun b => if b < a then w b else 0).sum
        (t + u * 262144 ^ a) * (262144 ^ ((3 * a * a - 3) / 8) * g)
      else 0).sum
    x / 262144 ^ (p / 8) % 262144 =
      (List.range (Nat.sqrt (p / 3))).foldl (fun total i =>
        let a := i + 1
        (List.range (a + 1)).foldl (fun s b =>
          let t := p + b * b
          let c := t / (4 * a)
          if t % (4 * a) = 0 ∧ a ≤ c then
            if b = 0 ∨ b = a ∨ a = c then s + 1 else s + 2
          else s) total) 0 := by
  intro x
  let weight := (fun (p a b : ℕ) =>
      let t := p + b * b
      let c := t / (4 * a)
      if t % (4 * a) = 0 ∧ a ≤ c then
        if b = 0 ∨ b = a ∨ a = c then 1 else 2
      else 0)
  have he : x / 262144 ^ (p / 8) % 262144 =
      ((List.range 316).map fun r => ((List.range (r + 1 + 1)).map (weight p (r + 1))).sum).sum := by
    have hh := packed_digit (p / 8) (by omega)
    dsimp only at hh
    rw [show 8 * (p / 8) + 3 = p by omega] at hh
    exact hh
  have hs : Nat.sqrt (p / 3) ≤ 316 :=
    Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by omega))
  have hf := fold_rows (List.range (Nat.sqrt (p / 3))) p 0
  dsimp only at hf
  rw [zero_add] at hf
  refine he.trans (Eq.trans ?_ hf.symm)
  exact (range_pad (fun r => ((List.range (r + 1 + 1)).map (weight p (r + 1))).sum) _ _ hs
    (fun r hr' => tail_row p (r + 1) (by omega))).symm

lemma read_bit {x i h : ℕ} (hx : x / 262144 ^ i % 262144 = h) (k : ℕ) (hk : k < 18) :
    x.testBit (k + 18 * i) = h.testBit k := by
  rw [← hx, show 262144 = 2 ^ 18 by decide, ← pow_mul, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow]
  simp [hk]

lemma repeat_digit (h t n i : ℕ) (hh : h < 262144) (hl : t ≤ i) (hu : i < t + n) :
    h * ((262144 ^ n - 1) / (262144 - 1)) * 262144 ^ t / 262144 ^ i % 262144 = h := by
  have he := digit_geom 1 t n h (by decide) hh i
  rw [if_pos (show ∃ j < n, i = t + 1 * j from ⟨i - t, by omega, by omega⟩),
    one_mul, pow_one, mul_right_comm] at he
  exact he

-- XOR with the repeated target digit and OR the eighteen bits into the low bit.
-- The mask requests a mismatch at every larger index, apart from two composites.
lemma mask_sound (x h t i : ℕ) (hh : h ≤ 41) (hi : i < 37500) (ht : t ≤ i)
    (h₁ : i ≠ 47107 / 8) (h₂ : i ≠ 137083 / 8) (hx : x / 262144 ^ i % 262144 = h) :
    let d := x ^^^ (h * ((262144 ^ 37500 - 1) / (262144 - 1)))
    let m := ((262144 ^ (37500 - t) - 1) / (262144 - 1)) * 262144 ^ t
    let e := 262144 ^ (47107 / 8) ||| 262144 ^ (137083 / 8)
    let z := (d >>> 0) |||
      (d >>> 1) |||
      (d >>> 2) |||
      (d >>> 3) |||
      (d >>> 4) |||
      (d >>> 5) |||
      (d >>> 6) |||
      (d >>> 7) |||
      (d >>> 8) |||
      (d >>> 9) |||
      (d >>> 10) |||
      (d >>> 11) |||
      (d >>> 12) |||
      (d >>> 13) |||
      (d >>> 14) |||
      (d >>> 15) |||
      (d >>> 16) |||
      (d >>> 17)
    (z ||| e) &&& m ≠ m := by
  intro d m e z
  have hrep : h * ((262144 ^ 37500 - 1) / (262144 - 1)) / 262144 ^ i % 262144 = h := by
    simpa only [pow_zero, mul_one] using repeat_digit h 0 37500 i (by omega) (by omega) (by omega)
  have hm : m / 262144 ^ i % 262144 = 1 := by
    simpa only [one_mul] using repeat_digit 1 t (37500 - t) i (by decide) ht (by omega)
  have mb : m.testBit (18 * i) = true := by
    simpa using read_bit hm 0 (by decide)
  have eb : e.testBit (18 * i) = false := by
    dsimp only [e]
    rw [Nat.testBit_or, show 262144 = 2 ^ 18 by decide, ← pow_mul, ← pow_mul,
      Nat.testBit_two_pow, Nat.testBit_two_pow, decide_eq_false (by omega),
      decide_eq_false (by omega)]
    rfl
  have db : ∀ k < 18, d.testBit (k + 18 * i) = false := by
    intro k hk
    dsimp only [d]
    rw [Nat.testBit_xor, read_bit hx k hk, read_bit hrep k hk]
    simp
  have zb : z.testBit (18 * i) = false := by
    simp only [z, Nat.testBit_or, Nat.testBit_shiftRight,
      db 0 (by decide),
      db 1 (by decide),
      db 2 (by decide),
      db 3 (by decide),
      db 4 (by decide),
      db 5 (by decide),
      db 6 (by decide),
      db 7 (by decide),
      db 8 (by decide),
      db 9 (by decide),
      db 10 (by decide),
      db 11 (by decide),
      db 12 (by decide),
      db 13 (by decide),
      db 14 (by decide),
      db 15 (by decide),
      db 16 (by decide),
      db 17 (by decide), Bool.or_self]
  intro he
  have hb := congrArg (fun v : ℕ => v.testBit (18 * i)) he
  change ((z ||| e) &&& m).testBit (18 * i) = m.testBit (18 * i) at hb
  rw [Nat.testBit_and, Nat.testBit_or, zb, eb, mb] at hb
  contradiction

-- Every possible least prime divisor of a composite here is at most 547.
-- The two omitted positions in the bit comparison have explicit divisors.
set_option maxRecDepth 5000 in
lemma prime_data :
    let targets : List (ℕ × ℕ) :=
      [(0, 163), (1, 907), (2, 2683), (3, 5923), (4, 10627), (5, 15667), (6, 20563),
       (7, 34483), (8, 37123), (9, 38707), (10, 61483), (11, 90787), (12, 93307),
       (13, 103387), (14, 166147), (15, 133387), (16, 222643), (17, 210907), (18, 158923),
       (19, 253507), (20, 296587)]
    (∀ r ∈ targets, 2 * r.1 + 1 ≤ 41 ∧ 2 ≤ r.2 ∧ r.2 % 8 = 3 ∧ r.2 ≤ 300000 ∧
      ∀ b ∈ List.range 548, 2 ≤ b → b < r.2 → r.2 % b ≠ 0) ∧
    47107 % 17 = 0 ∧ 137083 % 29 = 0 := by
  decide +kernel

lemma from_trial (p : ℕ) (h₂ : 2 ≤ p) (hl : p ≤ 300000)
    (ht : ∀ b ∈ List.range 548, 2 ≤ b → b < p → p % b ≠ 0) : p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h₂, ?_⟩
  intro b hb hb' hd
  have hs : p.sqrt < 548 := Nat.sqrt_lt.mpr (by omega)
  have hs' : p.sqrt < p := Nat.sqrt_lt.mpr (by nlinarith)
  exact ht b (List.mem_range.mpr (by omega)) hb (by omega) (Nat.mod_eq_zero_of_dvd hd)

lemma exceptions (p : ℕ) (hp : p.Prime) : p ≠ 47107 ∧ p ≠ 137083 := by
  constructor
  · rintro rfl
    have h := hp.eq_one_or_self_of_dvd 17 (Nat.dvd_of_mod_eq_zero prime_data.2.1)
    omega
  · rintro rfl
    have h := hp.eq_one_or_self_of_dvd 29 (Nat.dvd_of_mod_eq_zero prime_data.2.2)
    omega

-- Evaluate once for all targets, checking both attainment and the upper masks.
set_option maxRecDepth 5000 in
lemma packed_check :
    let x : ℕ := ((List.range 316).map fun i =>
      let a := i + 1
      if a % 2 = 1 then
        let w := fun b : ℕ => if b % 2 = 1 then 262144 ^ ((a * a - b * b) / 8) else 0
        let g := (262144 ^ (a * (37500 / a + 1)) - 1) / (262144 ^ a - 1)
        let t := ((List.range (a + 1)).map w).sum
        let u := ((List.range (a + 1)).map fun b => if b < a then w b else 0).sum
        (t + u * 262144 ^ a) * (262144 ^ ((3 * a * a - 3) / 8) * g)
      else 0).sum
    let targets : List (ℕ × ℕ) :=
      [(0, 163), (1, 907), (2, 2683), (3, 5923), (4, 10627), (5, 15667), (6, 20563),
       (7, 34483), (8, 37123), (9, 38707), (10, 61483), (11, 90787), (12, 93307),
       (13, 103387), (14, 166147), (15, 133387), (16, 222643), (17, 210907), (18, 158923),
       (19, 253507), (20, 296587)]
    ∀ r ∈ targets, (fun (x : ℕ) (r : ℕ × ℕ) =>
      let h := 2 * r.1 + 1
      let i := r.2 / 8
      let d := x ^^^ (h * ((262144 ^ 37500 - 1) / (262144 - 1)))
      let m := ((262144 ^ (37500 - (i + 1)) - 1) / (262144 - 1)) * 262144 ^ (i + 1)
      let e := 262144 ^ (47107 / 8) ||| 262144 ^ (137083 / 8)
      let z := (d >>> 0) |||
        (d >>> 1) |||
        (d >>> 2) |||
        (d >>> 3) |||
        (d >>> 4) |||
        (d >>> 5) |||
        (d >>> 6) |||
        (d >>> 7) |||
        (d >>> 8) |||
        (d >>> 9) |||
        (d >>> 10) |||
        (d >>> 11) |||
        (d >>> 12) |||
        (d >>> 13) |||
        (d >>> 14) |||
        (d >>> 15) |||
        (d >>> 16) |||
        (d >>> 17)
      x / 262144 ^ i % 262144 = h ∧ (z ||| e) &&& m = m) x r := by
  decide +kernel

theorem mem_hits (reducedCount : ℕ → ℕ) {p h : ℕ} :
    (p, h) ∈ (((List.range (300000 + 1)).filter fun p => decide (p % 8 = 3 ∧ p.Prime)).map
      fun p => (p, reducedCount p)) ↔
      p ≤ 300000 ∧ (p % 8 = 3 ∧ p.Prime) ∧ reducedCount p = h := by
  simp only [List.mem_map, List.mem_filter, List.mem_range,
    Nat.lt_succ_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨q, ⟨h₁, h₂⟩, he⟩
    cases he
    exact ⟨h₁, h₂, rfl⟩
  · rintro ⟨h₁, h₂, he⟩
    exact ⟨p, ⟨h₁, h₂⟩, by rw [he]⟩

-- Recover the exact list membership and maximality statement for the folds.
theorem finite_search :
  let targets : List (ℕ × ℕ) :=
    [(0, 163), (1, 907), (2, 2683), (3, 5923), (4, 10627), (5, 15667), (6, 20563),
     (7, 34483), (8, 37123), (9, 38707), (10, 61483), (11, 90787), (12, 93307),
     (13, 103387), (14, 166147), (15, 133387), (16, 222643), (17, 210907), (18, 158923),
     (19, 253507), (20, 296587)]
  let reducedCount := fun p : ℕ =>
    (List.range (Nat.sqrt (p / 3))).foldl (fun total i =>
      let a := i + 1
      (List.range (a + 1)).foldl (fun s b =>
        let t := p + b * b
        let c := t / (4 * a)
        if t % (4 * a) = 0 ∧ a ≤ c then
          if b = 0 ∨ b = a ∨ a = c then s + 1 else s + 2
        else s) total) 0
  let hits :=
    ((List.range (300000 + 1)).filter fun p => decide (p % 8 = 3 ∧ p.Prime)).map
      fun p => (p, reducedCount p)
  ∀ r ∈ targets, 2 * r.1 + 1 ≤ 41 ∧ (r.2, 2 * r.1 + 1) ∈ hits ∧
    ∀ x ∈ hits, x.2 = 2 * r.1 + 1 → x.1 ≤ r.2 := by
  intro targets reducedCount hits r hr
  obtain ⟨hs, h₂, hres, hle, ht⟩ := prime_data.1 r hr
  have hprime := from_trial _ h₂ hle ht
  obtain ⟨hd, hm⟩ := packed_check r hr
  refine ⟨hs, (mem_hits reducedCount).mpr ⟨hle, ⟨hres, hprime⟩, ?_⟩, ?_⟩
  · exact (decode r.2 hres hle).symm.trans hd
  · rintro ⟨p, h⟩ hhit he
    obtain ⟨hpl, ⟨hpr, hpp⟩, hc⟩ := (mem_hits reducedCount).mp hhit
    have hd' := (decode p hpr hpl).trans (hc.trans he)
    change p ≤ r.2
    by_contra hgt
    have hex := exceptions p hpp
    exact mask_sound _ _ (r.2 / 8 + 1) (p / 8) hs (by omega) (by omega) (by omega)
      (by omega) hd' hm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a002149.main := by
  intro counts bound n a ha
  obtain ⟨hs, hm, hu⟩ := finite_search (n, a) ha
  obtain ⟨hle, ⟨hr, hp⟩, hc⟩ := (mem_hits _).mp hm
  refine ⟨⟨hp, hr, (counts a _ hp hr hle).mpr hc⟩, ?_⟩
  intro p h
  obtain ⟨hpp, hpr, hpc⟩ := h
  have hpl := bound n p hs hpp hpr hpc
  have hpf := (counts p _ hpp hpr hpl).mp hpc
  exact hu (p, 2 * n + 1) ((mem_hits _).mpr ⟨hpl, ⟨hpr, hpp⟩, hpf⟩) rfl

end OMA.R_oeis_a002149_R1
