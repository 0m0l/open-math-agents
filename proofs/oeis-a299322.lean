import OMAStatements.S_oeis_a299322
import Mathlib

namespace A299322
open OMA.S_oeis_a299322

/-- Explicit enumeration of all towers in increasing order of value (index from 1). -/
def tw : ℕ → List ℕ
  | 0 => []
  | 1 => [2]
  | 2 => [3]
  | 3 => [2, 2]
  | 4 => [2, 3]
  | 5 => [3, 2]
  | 6 => [2, 2, 2]
  | 7 => [3, 3]
  | 8 => [3, 2, 2]
  | 9 => [2, 2, 3]
  | 10 => [2, 3, 2]
  | 11 => [3, 2, 3]
  | 12 => [3, 3, 2]
  | (n + 13) => if n % 2 = 0 then 2 :: tw (n / 2 + 6) else 3 :: tw (n / 2 + 6)
termination_by n => n
decreasing_by all_goals omega

lemma tw_add13 (n : ℕ) :
    tw (n + 13) = if n % 2 = 0 then 2 :: tw (n / 2 + 6) else 3 :: tw (n / 2 + 6) := by
  rw [tw]

lemma tw_odd (m : ℕ) (hm : 6 ≤ m) : tw (2 * m + 1) = 2 :: tw m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 6 := ⟨m - 6, by omega⟩
  have h : 2 * (j + 6) + 1 = 2 * j + 13 := by ring
  have h1 : 2 * j % 2 = 0 := by omega
  have h2 : 2 * j / 2 = j := by omega
  rw [h, tw_add13, if_pos h1, h2]

lemma tw_even (m : ℕ) (hm : 6 ≤ m) : tw (2 * m + 2) = 3 :: tw m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 6 := ⟨m - 6, by omega⟩
  have h : 2 * (j + 6) + 2 = (2 * j + 1) + 13 := by ring
  have h1 : ¬ ((2 * j + 1) % 2 = 0) := by omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  rw [h, tw_add13, if_neg h1, h2]

lemma isTower_cons (x : ℕ) (u : List ℕ) (hx : x = 2 ∨ x = 3) (hu : IsTower u) :
    IsTower (x :: u) := by
  refine ⟨List.cons_ne_nil _ _, ?_⟩
  intro y hy
  rcases List.mem_cons.1 hy with rfl | h
  · exact hx
  · exact hu.2 y h

lemma val_cons (x : ℕ) (u : List ℕ) (hu : u ≠ []) : val (x :: u) = x ^ val u := by
  cases u with
  | nil => exact absurd rfl hu
  | cons y r => rfl

lemma tw_tower : ∀ n, 1 ≤ n → IsTower (tw n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h13 : n < 13
    · interval_cases n <;> simp [tw, IsTower]
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 13 := ⟨n - 13, by omega⟩
      rw [tw_add13]
      have h := ih (j / 2 + 6) (by omega) (by omega)
      split_ifs
      · exact isTower_cons 2 _ (Or.inl rfl) h
      · exact isTower_cons 3 _ (Or.inr rfl) h

lemma lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

lemma two_mul_two_pow_le (b : ℕ) (hb : 2 ≤ b) : 2 * 2 ^ b ≤ 3 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih => rw [pow_succ, pow_succ]; omega

lemma two_mul_three_pow_le (b : ℕ) (hb : 3 ≤ b) : 2 * 3 ^ b ≤ 4 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih => rw [pow_succ, pow_succ]; omega

/-- Gap lemma: from index 7 on, consecutive tower values differ by a factor at least 2. -/
lemma gap : ∀ n, 7 ≤ n → 27 ≤ val (tw n) ∧ 2 * val (tw n) ≤ val (tw (n + 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h15 : n < 15
    · interval_cases n <;> norm_num [tw, val]
    · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        obtain ⟨h27, hg⟩ := ih k (by omega) (by omega)
        have e1 : tw (2 * (k + 1)) = 3 :: tw k := by
          have h := tw_even k (by omega)
          rwa [show 2 * k + 2 = 2 * (k + 1) by ring] at h
        have e2 : tw (2 * (k + 1) + 1) = 2 :: tw (k + 1) := tw_odd (k + 1) (by omega)
        have hne : tw k ≠ [] := (tw_tower k (by omega)).1
        have hne' : tw (k + 1) ≠ [] := (tw_tower (k + 1) (by omega)).1
        rw [e1, e2, val_cons _ _ hne, val_cons _ _ hne']
        have h1 : val (tw k) < 2 ^ val (tw k) := lt_two_pow _
        have h2 : 2 ^ val (tw k) ≤ 3 ^ val (tw k) := Nat.pow_le_pow_left (by norm_num) _
        have h3 : 2 * 3 ^ val (tw k) ≤ 4 ^ val (tw k) := two_mul_three_pow_le _ (by omega)
        have h4 : (4 : ℕ) ^ val (tw k) = 2 ^ (2 * val (tw k)) := by rw [pow_mul]; norm_num
        have h5 : 2 ^ (2 * val (tw k)) ≤ 2 ^ val (tw (k + 1)) :=
          Nat.pow_le_pow_right (by norm_num) hg
        exact ⟨by omega, by omega⟩
      · obtain ⟨h27, _⟩ := ih m (by omega) (by omega)
        have e1 : tw (2 * m + 1) = 2 :: tw m := tw_odd m (by omega)
        have e2 : tw (2 * m + 1 + 1) = 3 :: tw m := tw_even m (by omega)
        have hne : tw m ≠ [] := (tw_tower m (by omega)).1
        rw [e1, e2, val_cons _ _ hne, val_cons _ _ hne]
        have h1 : val (tw m) < 2 ^ val (tw m) := lt_two_pow _
        have h2 : 2 * 2 ^ val (tw m) ≤ 3 ^ val (tw m) := two_mul_two_pow_le _ (by omega)
        exact ⟨by omega, h2⟩

lemma B_lt_succ (n : ℕ) (hn : 1 ≤ n) : val (tw n) < val (tw (n + 1)) := by
  by_cases h7 : n < 7
  · interval_cases n <;> norm_num [tw, val]
  · have h := gap n (by omega)
    omega

lemma B_strict : StrictMono (fun j => val (tw (j + 1))) :=
  strictMono_nat_of_lt_succ (fun j => B_lt_succ (j + 1) (by omega))

lemma B_lt_iff (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) : val (tw m) < val (tw n) ↔ m < n := by
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have h : val (tw (i + 1)) < val (tw (j + 1)) ↔ i < j := B_strict.lt_iff_lt
  rw [h]
  omega

lemma B_le_iff (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) : val (tw m) ≤ val (tw n) ↔ m ≤ n := by
  rw [← not_lt, ← not_lt, B_lt_iff n m hn hm]

lemma tw_surj_small2 : ∀ m, 1 ≤ m → m ≤ 5 → ∃ n, 1 ≤ n ∧ tw n = 2 :: tw m := by
  intro m h1 h5
  interval_cases m
  · exact ⟨3, by norm_num, by simp [tw]⟩
  · exact ⟨4, by norm_num, by simp [tw]⟩
  · exact ⟨6, by norm_num, by simp [tw]⟩
  · exact ⟨9, by norm_num, by simp [tw]⟩
  · exact ⟨10, by norm_num, by simp [tw]⟩

lemma tw_surj_small3 : ∀ m, 1 ≤ m → m ≤ 5 → ∃ n, 1 ≤ n ∧ tw n = 3 :: tw m := by
  intro m h1 h5
  interval_cases m
  · exact ⟨5, by norm_num, by simp [tw]⟩
  · exact ⟨7, by norm_num, by simp [tw]⟩
  · exact ⟨8, by norm_num, by simp [tw]⟩
  · exact ⟨11, by norm_num, by simp [tw]⟩
  · exact ⟨12, by norm_num, by simp [tw]⟩

/-- Every tower occurs in the enumeration. -/
lemma tw_surj : ∀ s, IsTower s → ∃ n, 1 ≤ n ∧ tw n = s := by
  intro s
  induction s with
  | nil => intro h; exact absurd rfl h.1
  | cons x u ih =>
    intro h
    have hx : x = 2 ∨ x = 3 := h.2 x (by simp)
    cases u with
    | nil =>
      rcases hx with rfl | rfl
      · exact ⟨1, le_refl _, by simp [tw]⟩
      · exact ⟨2, by norm_num, by simp [tw]⟩
    | cons y r =>
      have hu : IsTower (y :: r) :=
        ⟨List.cons_ne_nil _ _, fun z hz => h.2 z (List.mem_cons_of_mem _ hz)⟩
      obtain ⟨m, hm1, hm⟩ := ih hu
      by_cases h6 : 6 ≤ m
      · rcases hx with rfl | rfl
        · exact ⟨2 * m + 1, by omega, by rw [tw_odd m h6, hm]⟩
        · exact ⟨2 * m + 2, by omega, by rw [tw_even m h6, hm]⟩
      · rcases hx with rfl | rfl
        · obtain ⟨n, hn1, hn⟩ := tw_surj_small2 m hm1 (by omega)
          exact ⟨n, hn1, by rw [hn, hm]⟩
        · obtain ⟨n, hn1, hn⟩ := tw_surj_small3 m hm1 (by omega)
          exact ⟨n, hn1, by rw [hn, hm]⟩

/-- The tower with index `n` has rank `n`. -/
lemma rank_tw (n : ℕ) (hn : 1 ≤ n) : rank (tw n) = n := by
  have hset : {s : List ℕ | IsTower s ∧ val s ≤ val (tw n)} = tw '' (Set.Icc 1 n) := by
    ext s
    constructor
    · rintro ⟨hs, hv⟩
      obtain ⟨m, hm1, rfl⟩ := tw_surj s hs
      exact ⟨m, ⟨hm1, (B_le_iff m n hm1 hn).1 hv⟩, rfl⟩
    · rintro ⟨m, ⟨hm1, hmn⟩, rfl⟩
      exact ⟨tw_tower m hm1, (B_le_iff m n hm1 hn).2 hmn⟩
  have hinj : Set.InjOn tw (Set.Icc 1 n) := by
    intro i hi j hj hij
    have h1 := (B_le_iff i j hi.1 hj.1).1 (by rw [hij])
    have h2 := (B_le_iff j i hj.1 hi.1).1 (by rw [hij])
    omega
  unfold rank
  rw [hset, hinj.ncard_image, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
  omega

end A299322

namespace A299322
open OMA.S_oeis_a299322

/-- The alternating list of length `k` starting with `x` (then `5 - x`, then `x`, ...). -/
def alt : ℕ → ℕ → List ℕ
  | _, 0 => []
  | x, (k + 1) => x :: alt (5 - x) k

lemma alt2_succ (k : ℕ) : alt 2 (k + 1) = 2 :: alt 3 k := rfl

lemma alt3_succ (k : ℕ) : alt 3 (k + 1) = 3 :: alt 2 k := rfl

lemma alternating_cons (x y : ℕ) (r : List ℕ) :
    Alternating (x :: y :: r) ↔ x ≠ y ∧ Alternating (y :: r) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := h 0 (by simp)
      simpa using h0
    · intro i hi
      have h1 := h (i + 1) (by simp at hi ⊢; omega)
      simpa using h1
  · rintro ⟨hxy, h⟩ i hi
    cases i with
    | zero => simpa using hxy
    | succ i =>
      have h1 := h i (by simp at hi ⊢; omega)
      simpa using h1

lemma alt_alternating : ∀ k x, (x = 2 ∨ x = 3) → Alternating (alt x k) := by
  intro k
  induction k with
  | zero => intro x _ i hi; simp [alt] at hi
  | succ k ih =>
    intro x hx
    cases k with
    | zero => intro i hi; simp [alt] at hi
    | succ k =>
      have h5 : (5 - x = 2 ∨ 5 - x = 3) := by rcases hx with rfl | rfl <;> simp
      have h := ih (5 - x) h5
      have hne : x ≠ 5 - x := by rcases hx with rfl | rfl <;> simp
      show Alternating (x :: (5 - x) :: alt (5 - (5 - x)) k)
      rw [alternating_cons]
      exact ⟨hne, h⟩

lemma alt_char : ∀ (r : List ℕ) (x : ℕ), (∀ z ∈ x :: r, z = 2 ∨ z = 3) → Alternating (x :: r) →
    x :: r = alt x (r.length + 1) := by
  intro r
  induction r with
  | nil => intro x _ _; rfl
  | cons y r ih =>
    intro x hmem halt
    have hx : x = 2 ∨ x = 3 := hmem x (by simp)
    have hy : y = 2 ∨ y = 3 := hmem y (by simp)
    obtain ⟨hne, halt'⟩ := (alternating_cons x y r).1 halt
    have ih' := ih y (fun z hz => hmem z (List.mem_cons_of_mem _ hz)) halt'
    have h5 : 5 - x = y := by
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp at hne ⊢
    show x :: y :: r = x :: alt (5 - x) (r.length + 1)
    rw [h5, ← ih']

/-- The sequence A299322 with index shifted to start at 0. -/
def c : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 5
  | 4 => 10
  | 5 => 11
  | (n + 6) => 2 * c (n + 4) + (if n % 4 = 1 ∨ n % 4 = 2 then 1 else 2)

lemma c_add6 (n : ℕ) :
    c (n + 6) = 2 * c (n + 4) + (if n % 4 = 1 ∨ n % 4 = 2 then 1 else 2) := by
  rw [c]

lemma c_lt_succ : ∀ n, c n < c (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 6
    · interval_cases n <;> simp [c]
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 6 := ⟨n - 6, by omega⟩
      have h1 : c (j + 4) < c (j + 5) := ih (j + 4) (by omega)
      have e1 : c (j + 6) = 2 * c (j + 4) + (if j % 4 = 1 ∨ j % 4 = 2 then 1 else 2) := c_add6 j
      have e2 : c (j + 6 + 1) =
          2 * c (j + 5) + (if (j + 1) % 4 = 1 ∨ (j + 1) % 4 = 2 then 1 else 2) := c_add6 (j + 1)
      rw [e1, e2]
      split_ifs <;> omega

lemma c_strictMono : StrictMono c := strictMono_nat_of_lt_succ c_lt_succ

lemma c_ge1 (n : ℕ) : 1 ≤ c n := by
  have h : c 0 ≤ c n := c_strictMono.monotone (Nat.zero_le n)
  have h0 : c 0 = 1 := by simp [c]
  omega

lemma c_ge6 (n : ℕ) (hn : 4 ≤ n) : 6 ≤ c n := by
  have h : c 4 ≤ c n := c_strictMono.monotone hn
  have h0 : c 4 = 10 := by simp [c]
  omega

lemma c_r2 (i : ℕ) : c (4 * i + 8) = 2 * c (4 * i + 6) + 1 := by
  show c (4 * i + 2 + 6) = 2 * c (4 * i + 2 + 4) + 1
  rw [c_add6 (4 * i + 2), if_pos (by omega)]

lemma c_r3 (i : ℕ) : c (4 * i + 9) = 2 * c (4 * i + 7) + 2 := by
  show c (4 * i + 3 + 6) = 2 * c (4 * i + 3 + 4) + 2
  rw [c_add6 (4 * i + 3), if_neg (by omega)]

lemma c_r0 (i : ℕ) : c (4 * i + 10) = 2 * c (4 * i + 8) + 2 := by
  show c (4 * i + 4 + 6) = 2 * c (4 * i + 4 + 4) + 2
  rw [c_add6 (4 * i + 4), if_neg (by omega)]

lemma c_r1 (i : ℕ) : c (4 * i + 11) = 2 * c (4 * i + 9) + 1 := by
  show c (4 * i + 5 + 6) = 2 * c (4 * i + 5 + 4) + 1
  rw [c_add6 (4 * i + 5), if_pos (by omega)]

lemma step2 (n k : ℕ) (h6 : 6 ≤ n) (h : tw n = alt 3 k) : tw (2 * n + 1) = alt 2 (k + 1) := by
  rw [tw_odd n h6, h, alt2_succ]

lemma step3 (n k : ℕ) (h6 : 6 ≤ n) (h : tw n = alt 2 k) : tw (2 * n + 2) = alt 3 (k + 1) := by
  rw [tw_even n h6, h, alt3_succ]

lemma idx4_step (i : ℕ) (h3 : tw (c (4 * i + 6)) = alt 3 (2 * i + 4))
    (h4 : tw (c (4 * i + 7)) = alt 2 (2 * i + 4)) :
    tw (c (4 * i + 8)) = alt 2 (2 * i + 5) ∧ tw (c (4 * i + 9)) = alt 3 (2 * i + 5) ∧
    tw (c (4 * i + 10)) = alt 3 (2 * i + 6) ∧ tw (c (4 * i + 11)) = alt 2 (2 * i + 6) := by
  have g6 := c_ge6 (4 * i + 6) (by omega)
  have g7 := c_ge6 (4 * i + 7) (by omega)
  have g8 := c_ge6 (4 * i + 8) (by omega)
  have g9 := c_ge6 (4 * i + 9) (by omega)
  have a8 : tw (c (4 * i + 8)) = alt 2 (2 * i + 5) := by
    rw [c_r2]; exact step2 _ _ g6 h3
  have a9 : tw (c (4 * i + 9)) = alt 3 (2 * i + 5) := by
    rw [c_r3]; exact step3 _ _ g7 h4
  have a10 : tw (c (4 * i + 10)) = alt 3 (2 * i + 6) := by
    rw [c_r0]; exact step3 _ _ g8 a8
  have a11 : tw (c (4 * i + 11)) = alt 2 (2 * i + 6) := by
    rw [c_r1]; exact step2 _ _ g9 a9
  exact ⟨a8, a9, a10, a11⟩

lemma idx4 : ∀ i, tw (c (4 * i + 4)) = alt 2 (2 * i + 3) ∧ tw (c (4 * i + 5)) = alt 3 (2 * i + 3) ∧
    tw (c (4 * i + 6)) = alt 3 (2 * i + 4) ∧ tw (c (4 * i + 7)) = alt 2 (2 * i + 4) := by
  intro i
  induction i with
  | zero => refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [c, tw, alt]
  | succ i ih =>
    obtain ⟨a8, a9, a10, a11⟩ := idx4_step i ih.2.2.1 ih.2.2.2
    have e1 : 4 * (i + 1) + 4 = 4 * i + 8 := by ring
    have e2 : 4 * (i + 1) + 5 = 4 * i + 9 := by ring
    have e3 : 4 * (i + 1) + 6 = 4 * i + 10 := by ring
    have e4 : 4 * (i + 1) + 7 = 4 * i + 11 := by ring
    have f1 : 2 * (i + 1) + 3 = 2 * i + 5 := by ring
    have f2 : 2 * (i + 1) + 4 = 2 * i + 6 := by ring
    rw [e1, e2, e3, e4, f1, f2]
    exact ⟨a8, a9, a10, a11⟩

lemma idx_of_alt : ∀ k, 1 ≤ k → ∀ x, (x = 2 ∨ x = 3) → ∃ n, tw (c n) = alt x k := by
  intro k hk x hx
  by_cases h3 : k < 3
  · interval_cases k
    · rcases hx with rfl | rfl
      · exact ⟨0, by simp [c, tw, alt]⟩
      · exact ⟨1, by simp [c, tw, alt]⟩
    · rcases hx with rfl | rfl
      · exact ⟨2, by simp [c, tw, alt]⟩
      · exact ⟨3, by simp [c, tw, alt]⟩
  · rcases Nat.even_or_odd' (k - 3) with ⟨i, hi | hi⟩
    · obtain rfl : k = 2 * i + 3 := by omega
      obtain ⟨h1, h2, _, _⟩ := idx4 i
      rcases hx with rfl | rfl
      · exact ⟨_, h1⟩
      · exact ⟨_, h2⟩
    · obtain rfl : k = 2 * i + 4 := by omega
      obtain ⟨_, _, h3', h4'⟩ := idx4 i
      rcases hx with rfl | rfl
      · exact ⟨_, h4'⟩
      · exact ⟨_, h3'⟩

lemma alt_of_idx : ∀ n, ∃ x k, (x = 2 ∨ x = 3) ∧ 1 ≤ k ∧ tw (c n) = alt x k := by
  intro n
  by_cases h4 : n < 4
  · interval_cases n
    · exact ⟨2, 1, Or.inl rfl, le_refl _, by simp [c, tw, alt]⟩
    · exact ⟨3, 1, Or.inr rfl, le_refl _, by simp [c, tw, alt]⟩
    · exact ⟨2, 2, Or.inl rfl, by norm_num, by simp [c, tw, alt]⟩
    · exact ⟨3, 2, Or.inr rfl, by norm_num, by simp [c, tw, alt]⟩
  · obtain ⟨i, r, hr, rfl⟩ : ∃ i r, r < 4 ∧ n = 4 * i + 4 + r :=
      ⟨(n - 4) / 4, (n - 4) % 4, Nat.mod_lt _ (by norm_num), by omega⟩
    obtain ⟨h1, h2, h3', h4'⟩ := idx4 i
    interval_cases r
    · exact ⟨2, 2 * i + 3, Or.inl rfl, by omega, h1⟩
    · exact ⟨3, 2 * i + 3, Or.inr rfl, by omega, h2⟩
    · exact ⟨3, 2 * i + 4, Or.inr rfl, by omega, h3'⟩
    · exact ⟨2, 2 * i + 4, Or.inl rfl, by omega, h4'⟩

/-- The set of ranks of alternating towers is the range of `c`. -/
lemma ranks_eq :
    {r : ℕ | ∃ t : List ℕ, IsTower t ∧ Alternating t ∧ rank t = r} = Set.range c := by
  ext r
  constructor
  · rintro ⟨t, ht, halt, rfl⟩
    obtain ⟨x, u, rfl⟩ : ∃ x u, t = x :: u := by
      cases t with
      | nil => exact absurd rfl ht.1
      | cons x u => exact ⟨x, u, rfl⟩
    have hx : x = 2 ∨ x = 3 := ht.2 x (by simp)
    have hch := alt_char u x ht.2 halt
    obtain ⟨n, hn⟩ := idx_of_alt (u.length + 1) (by omega) x hx
    refine ⟨n, ?_⟩
    rw [hch, ← hn, rank_tw _ (c_ge1 n)]
  · rintro ⟨n, rfl⟩
    obtain ⟨x, k, hx, hk, h⟩ := alt_of_idx n
    refine ⟨tw (c n), tw_tower _ (c_ge1 n), ?_, rank_tw _ (c_ge1 n)⟩
    rw [h]
    exact alt_alternating k x hx

lemma a_eq (n : ℕ) : a n = c (n - 1) := by
  unfold a
  have hp : (fun r => ∃ t : List ℕ, IsTower t ∧ Alternating t ∧ rank t = r) =
      (fun r => r ∈ Set.range c) := by
    funext r
    exact propext (Set.ext_iff.1 ranks_eq r)
  rw [hp]
  have hinf : (Set.ofPred (fun r => r ∈ Set.range c)).Infinite :=
    Set.infinite_range_of_injective c_strictMono.injective
  have hr : Set.range (Nat.nth (fun r => r ∈ Set.range c)) = Set.range c :=
    Nat.range_nth_of_infinite hinf
  have hc := (StrictMono.range_inj (Nat.nth_strictMono hinf) c_strictMono).1 hr
  rw [hc]

lemma c_rec (m : ℕ) :
    (c (m + 9) : ℤ) = c (m + 8) + c (m + 7) - c (m + 6) + 2 * c (m + 5) - 2 * c (m + 4) := by
  have e0 : c (m + 6) = 2 * c (m + 4) + (if m % 4 = 1 ∨ m % 4 = 2 then 1 else 2) := c_add6 m
  have e1 : c (m + 7) = 2 * c (m + 5) + (if (m + 1) % 4 = 1 ∨ (m + 1) % 4 = 2 then 1 else 2) :=
    c_add6 (m + 1)
  have e2 : c (m + 8) = 2 * c (m + 6) + (if (m + 2) % 4 = 1 ∨ (m + 2) % 4 = 2 then 1 else 2) :=
    c_add6 (m + 2)
  have e3 : c (m + 9) = 2 * c (m + 7) + (if (m + 3) % 4 = 1 ∨ (m + 3) % 4 = 2 then 1 else 2) :=
    c_add6 (m + 3)
  split_ifs at e0 e1 e2 e3 <;> omega

end A299322

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a299322.main := by
  have hf : (fun n : ℕ => if n = 0 then (0 : ℤ) else (OMA.S_oeis_a299322.a n : ℤ)) =
      (fun n : ℕ => if n = 0 then (0 : ℤ) else (A299322.c (n - 1) : ℤ)) := by
    funext n
    rw [A299322.a_eq]
  constructor
  · rw [hf]
    have hD : ((1 - X) * (1 + X ^ 2) * (1 - 2 * X ^ 2) : PowerSeries ℤ) =
        1 - X ^ 1 - X ^ 2 + X ^ 3 - (X ^ 4 + X ^ 4) + (X ^ 5 + X ^ 5) := by ring
    have hN : (X * (1 + X + X ^ 2 + X ^ 4 - 2 * X ^ 5 + 2 * X ^ 6 - 2 * X ^ 7 + X ^ 8) :
        PowerSeries ℤ) =
        X ^ 1 + X ^ 2 + X ^ 3 + X ^ 5 - (X ^ 6 + X ^ 6) + (X ^ 7 + X ^ 7) - (X ^ 8 + X ^ 8)
          + X ^ 9 := by ring
    rw [hD, hN]
    ext n
    simp only [mul_sub, mul_add, mul_one, map_add, map_sub, PowerSeries.coeff_mul_X_pow',
      PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
    by_cases hn : n < 10
    · interval_cases n <;> simp [A299322.c]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
      have hrec := A299322.c_rec m
      simp
      linarith [hrec]
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
    simp only [A299322.a_eq]
    have hrec := A299322.c_rec m
    have i1 : m + 10 - 1 = m + 9 := by omega
    have i2 : m + 10 - 1 - 1 = m + 8 := by omega
    have i3 : m + 10 - 2 - 1 = m + 7 := by omega
    have i4 : m + 10 - 3 - 1 = m + 6 := by omega
    have i5 : m + 10 - 4 - 1 = m + 5 := by omega
    have i6 : m + 10 - 5 - 1 = m + 4 := by omega
    rw [i2, i3, i4, i5, i6, i1]
    exact hrec
