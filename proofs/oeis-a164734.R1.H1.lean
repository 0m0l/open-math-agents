import OMAReductions.R_oeis_a164734_R1

open OMA.S_oeis_a164734 PowerSeries

namespace OMA_A164734_H1

private def expand (bs : List (ℕ × ℕ)) : List ℕ :=
  bs.flatMap fun p => List.replicate p.2 p.1

private def val (bs : List (ℕ × ℕ)) : ℕ :=
  Nat.ofDigits 10 (expand bs)

private def blen (bs : List (ℕ × ℕ)) : ℕ :=
  (bs.map Prod.snd).sum

private def val9 : List (ℕ × ℕ) → ℤ
  | [] => 0
  | (d, k) :: rest => (d : ℤ) * ((10 : ℤ) ^ k - 1) + (10 : ℤ) ^ k * val9 rest

private lemma length_expand (bs : List (ℕ × ℕ)) : (expand bs).length = blen bs := by
  induction bs with
  | nil => rfl
  | cons p rest ih =>
    simp [expand, blen, List.length_replicate]

private lemma ofDigits_append (l₁ l₂ : List ℕ) :
    Nat.ofDigits 10 (l₁ ++ l₂) = Nat.ofDigits 10 l₁ + 10 ^ l₁.length * Nat.ofDigits 10 l₂ := by
  induction l₁ with
  | nil => simp
  | cons a t ih =>
    simp only [List.cons_append, Nat.ofDigits_cons, List.length_cons, ih, pow_succ]
    ring

private lemma nine_mul_ofDigits_replicate (d k : ℕ) :
    (9 : ℤ) * ((Nat.ofDigits 10 (List.replicate k d) : ℕ) : ℤ) = (d : ℤ) * ((10 : ℤ) ^ k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have : (9 : ℤ) * ((d : ℤ) + 10 * ((Nat.ofDigits 10 (List.replicate k d) : ℕ) : ℤ)) =
        9 * (d : ℤ) + 10 * ((9 : ℤ) * ((Nat.ofDigits 10 (List.replicate k d) : ℕ) : ℤ)) := by ring
    rw [this, ih, pow_succ]
    ring

private lemma nine_mul_val (bs : List (ℕ × ℕ)) :
    (9 : ℤ) * (val bs : ℤ) = val9 bs := by
  induction bs with
  | nil => simp [val, expand, val9]
  | cons p rest ih =>
    rcases p with ⟨d, k⟩
    simp only [val, expand, List.flatMap_cons, ofDigits_append, List.length_replicate, val9]
    rw [show List.flatMap (fun p => List.replicate p.2 p.1) rest = expand rest from rfl]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h1 := nine_mul_ofDigits_replicate d k
    have h2 : (9 : ℤ) * ((Nat.ofDigits 10 (expand rest) : ℕ) : ℤ) = val9 rest := ih
    linear_combination h1 + (10 : ℤ) ^ k * h2

private lemma ofDigits_lt_ten_pow {l : List ℕ} (hl : ∀ x ∈ l, x < 10) :
    Nat.ofDigits 10 l < 10 ^ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : a < 10 := hl a (by simp)
    have ht : Nat.ofDigits 10 t < 10 ^ t.length := ih fun x hx => hl x (by simp [hx])
    simp only [Nat.ofDigits_cons, List.length_cons, pow_succ]
    omega

private lemma ofDigits_bounds_of_append_singleton {l : List ℕ} {d : ℕ}
    (hl : ∀ x ∈ l, x < 10) :
    d * 10 ^ l.length ≤ Nat.ofDigits 10 (l ++ [d]) ∧
    Nat.ofDigits 10 (l ++ [d]) < (d + 1) * 10 ^ l.length := by
  rw [ofDigits_append]
  have h1 : Nat.ofDigits 10 [d] = d := by simp
  have hlt := ofDigits_lt_ten_pow hl
  rw [h1, mul_comm (10 ^ l.length) d, add_mul, one_mul]
  constructor <;> omega

private lemma mem_expand_lt {bs : List (ℕ × ℕ)} (hbs : ∀ p ∈ bs, p.1 < 10) :
    ∀ x ∈ expand bs, x < 10 := by
  intro x hx
  simp only [expand, List.mem_flatMap, List.mem_replicate] at hx
  obtain ⟨p, hp, _, rfl⟩ := hx
  exact hbs p hp

private lemma expand_append (bs₁ bs₂ : List (ℕ × ℕ)) :
    expand (bs₁ ++ bs₂) = expand bs₁ ++ expand bs₂ := by
  simp [expand, List.flatMap_append]

private lemma expand_replicate_succ (d k : ℕ) :
    List.replicate (k + 1) d = List.replicate k d ++ [d] :=
  List.replicate_succ'

private lemma digits_expand_of_last {bs : List (ℕ × ℕ)} {d k : ℕ}
    (hbs : ∀ p ∈ bs, p.1 < 10) (hd1 : 1 ≤ d) (hd9 : d < 10) :
    Nat.digits 10 (val (bs ++ [(d, k + 1)])) = expand (bs ++ [(d, k + 1)]) := by
  unfold val
  apply Nat.digits_ofDigits 10 (by decide)
  · intro x hx
    exact mem_expand_lt (by
      intro p hp
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact hbs p hp
      · exact hd9) x hx
  · intro hne
    have heq : expand (bs ++ [(d, k + 1)]) = (expand bs ++ List.replicate k d) ++ [d] := by
      rw [expand_append]
      simp [expand, expand_replicate_succ, List.append_assoc]
    simp only [heq, List.getLast_append_singleton]
    omega

private lemma bounds_of_last {bs : List (ℕ × ℕ)} {d k : ℕ}
    (hbs : ∀ p ∈ bs, p.1 < 10) (hd1 : 1 ≤ d) (hd9 : d < 10) :
    d * 10 ^ (blen bs + k) ≤ val (bs ++ [(d, k + 1)]) ∧
    val (bs ++ [(d, k + 1)]) < (d + 1) * 10 ^ (blen bs + k) := by
  have heq : expand (bs ++ [(d, k + 1)]) = (expand bs ++ List.replicate k d) ++ [d] := by
    rw [expand_append]
    simp [expand, expand_replicate_succ, List.append_assoc]
  have hlen : (expand bs ++ List.replicate k d).length = blen bs + k := by
    rw [List.length_append, length_expand, List.length_replicate]
  have hlt : ∀ x ∈ expand bs ++ List.replicate k d, x < 10 := by
    intro x hx
    simp only [List.mem_append, List.mem_replicate] at hx
    rcases hx with hx | ⟨_, rfl⟩
    · exact mem_expand_lt hbs x hx
    · exact hd9
  unfold val
  rw [heq, ← hlen]
  exact ofDigits_bounds_of_append_singleton hlt

private lemma count_expand (bs : List (ℕ × ℕ)) (d : ℕ) :
    (expand bs).count d = ((bs.map fun p => if p.1 = d then p.2 else 0).sum) := by
  induction bs with
  | nil => simp [expand]
  | cons p rest ih =>
    rcases p with ⟨c, k⟩
    simp only [expand, List.flatMap_cons, List.count_append, List.count_replicate,
      List.map_cons, List.sum_cons]
    rw [show List.flatMap (fun p => List.replicate p.2 p.1) rest = expand rest from rfl, ih]
    by_cases h : c = d
    · subst h; simp
    · simp [h]

private lemma pairwise_expand_le : ∀ bs : List (ℕ × ℕ),
    bs.Pairwise (fun p q => p.1 ≤ q.1) → (expand bs).Pairwise (· ≤ ·)
  | [], _ => by simp [expand]
  | (d, k) :: rest, hp => by
    rw [List.pairwise_cons] at hp
    simp only [expand, List.flatMap_cons, List.pairwise_append]
    refine ⟨by simp [List.pairwise_replicate], pairwise_expand_le rest hp.2, ?_⟩
    intro a ha b hb
    simp only [List.mem_replicate] at ha
    simp only [List.mem_flatMap, List.mem_replicate] at hb
    obtain ⟨_, rfl⟩ := ha
    obtain ⟨q, hq, _, rfl⟩ := hb
    exact hp.1 q hq

private lemma pairwise_expand_ge : ∀ bs : List (ℕ × ℕ),
    bs.Pairwise (fun p q => p.1 ≥ q.1) → (expand bs).Pairwise (· ≥ ·)
  | [], _ => by simp [expand]
  | (d, k) :: rest, hp => by
    rw [List.pairwise_cons] at hp
    simp only [expand, List.flatMap_cons, List.pairwise_append]
    refine ⟨by simp [List.pairwise_replicate], pairwise_expand_ge rest hp.2, ?_⟩
    intro a ha b hb
    simp only [List.mem_replicate] at ha
    simp only [List.mem_flatMap, List.mem_replicate] at hb
    obtain ⟨_, rfl⟩ := ha
    obtain ⟨q, hq, _, rfl⟩ := hb
    exact hp.1 q hq

private lemma insertionSort_le_eq {l s : List ℕ}
    (hperm : l.Perm s) (hsort : s.Pairwise (· ≤ ·)) :
    l.insertionSort (· ≤ ·) = s := by
  have hp : (l.insertionSort (· ≤ ·)).Perm s := (List.perm_insertionSort (· ≤ ·) l).trans hperm
  have hs : (l.insertionSort (· ≤ ·)).Pairwise (· ≤ ·) := List.pairwise_insertionSort (· ≤ ·) l
  exact hp.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hs hsort

private lemma insertionSort_ge_eq {l s : List ℕ}
    (hperm : l.Perm s) (hsort : s.Pairwise (· ≥ ·)) :
    l.insertionSort (· ≥ ·) = s := by
  have hp : (l.insertionSort (· ≥ ·)).Perm s := (List.perm_insertionSort (· ≥ ·) l).trans hperm
  have hs : (l.insertionSort (· ≥ ·)).Pairwise (· ≥ ·) := List.pairwise_insertionSort (· ≥ ·) l
  exact hp.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hs hsort

private lemma kap_eq_of_blocks {src hi lo res : List (ℕ × ℕ)}
    (hdig : Nat.digits 10 (val src) = expand src)
    (hperm_hi : ∀ d, (expand src).count d = (expand hi).count d)
    (hsort_hi : hi.Pairwise (fun p q => p.1 ≤ q.1))
    (hperm_lo : ∀ d, (expand src).count d = (expand lo).count d)
    (hsort_lo : lo.Pairwise (fun p q => p.1 ≥ q.1))
    (hval9 : val9 res + val9 lo = val9 hi) :
    kap (val src) = val res := by
  unfold kap
  rw [hdig]
  rw [insertionSort_le_eq (List.perm_iff_count.mpr hperm_hi) (pairwise_expand_le hi hsort_hi)]
  rw [insertionSort_ge_eq (List.perm_iff_count.mpr hperm_lo) (pairwise_expand_ge lo hsort_lo)]
  change val hi - val lo = val res
  have hsum : val res + val lo = val hi := by
    have hz : (9 : ℤ) * ((val res + val lo : ℕ) : ℤ) = (9 : ℤ) * (val hi : ℤ) := by
      push_cast
      rw [mul_add, nine_mul_val, nine_mul_val, nine_mul_val]
      exact hval9
    have hz' : ((val res + val lo : ℕ) : ℤ) = (val hi : ℤ) := by omega
    exact Int.ofNat.inj hz'
  omega

-- ============================================================
-- Sporadic n = 5: 53955 <-> 59994
-- ============================================================

private lemma kap_53955 : kap 53955 = 59994 := by decide
private lemma kap_59994 : kap 59994 = 53955 := by decide

-- ============================================================
-- Family 1: n = 13 + 2k
-- ============================================================

private def f1x_init (k : ℕ) : List (ℕ × ℕ) :=
  [(2, 2), (6, k + 2), (7, 1), (8, 1), (9, 1), (0, 1), (2, 1), (3, k + 2), (7, 1)]

private def f1x_bs (k : ℕ) : List (ℕ × ℕ) :=
  f1x_init k ++ [(8, 1)]

private def f1y_init (k : ℕ) : List (ℕ × ℕ) :=
  [(1, 1), (3, 2), (4, 1), (5, 1), (6, k + 1), (9, 1), (2, 1), (3, k), (4, 1), (5, 1), (6, 2)]

private def f1y_bs (k : ℕ) : List (ℕ × ℕ) :=
  f1y_init k ++ [(9, 1)]

private def f1x_hi (k : ℕ) : List (ℕ × ℕ) :=
  [(0, 1), (2, 3), (3, k + 2), (6, k + 2), (7, 2), (8, 2), (9, 1)]

private def f1x_lo (k : ℕ) : List (ℕ × ℕ) :=
  [(9, 1), (8, 2), (7, 2), (6, k + 2), (3, k + 2), (2, 3), (0, 1)]

private def f1y_hi (k : ℕ) : List (ℕ × ℕ) :=
  [(1, 1), (2, 1), (3, k + 2), (4, 2), (5, 2), (6, k + 3), (9, 2)]

private def f1y_lo (k : ℕ) : List (ℕ × ℕ) :=
  [(9, 2), (6, k + 3), (5, 2), (4, 2), (3, k + 2), (2, 1), (1, 1)]

private def x1 (k : ℕ) : ℕ := val (f1x_bs k)
private def y1 (k : ℕ) : ℕ := val (f1y_bs k)

private lemma digits_x1 (k : ℕ) : Nat.digits 10 (x1 k) = expand (f1x_bs k) :=
  digits_expand_of_last (bs := f1x_init k) (d := 8) (k := 0)
    (by intro p hp; simp only [f1x_init, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide) (by decide)

private lemma digits_y1 (k : ℕ) : Nat.digits 10 (y1 k) = expand (f1y_bs k) :=
  digits_expand_of_last (bs := f1y_init k) (d := 9) (k := 0)
    (by intro p hp; simp only [f1y_init, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide) (by decide)

private lemma x1_bounds (k : ℕ) :
    8 * 10 ^ (12 + 2 * k) ≤ x1 k ∧ x1 k < 9 * 10 ^ (12 + 2 * k) := by
  have h := bounds_of_last (bs := f1x_init k) (d := 8) (k := 0)
    (by intro p hp; simp only [f1x_init, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide) (by decide)
  have hlen : blen (f1x_init k) + 0 = 12 + 2 * k := by simp [blen, f1x_init]; omega
  rw [hlen] at h
  exact h

private lemma y1_bounds (k : ℕ) :
    9 * 10 ^ (12 + 2 * k) ≤ y1 k ∧ y1 k < 10 * 10 ^ (12 + 2 * k) := by
  have h := bounds_of_last (bs := f1y_init k) (d := 9) (k := 0)
    (by intro p hp; simp only [f1y_init, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide) (by decide)
  have hlen : blen (f1y_init k) + 0 = 12 + 2 * k := by simp [blen, f1y_init]; omega
  rw [hlen] at h
  exact h

private lemma kap_x1 (k : ℕ) : kap (x1 k) = y1 k := by
  apply kap_eq_of_blocks (hi := f1x_hi k) (lo := f1x_lo k) (res := f1y_bs k) (digits_x1 k)
  · intro d
    match d with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp [count_expand, f1x_bs, f1x_init, f1x_hi]; try omega
    | d + 10 =>
      simp [count_expand, f1x_bs, f1x_init, f1x_hi]
  · simp [f1x_hi]
  · intro d
    match d with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp [count_expand, f1x_bs, f1x_init, f1x_lo]; try omega
    | d + 10 =>
      simp [count_expand, f1x_bs, f1x_init, f1x_lo]
  · simp [f1x_lo]
  · simp only [f1y_bs, f1y_init, f1x_lo, f1x_hi, List.cons_append, List.nil_append,
      val9, pow_add, pow_one]
    ring

private lemma kap_y1 (k : ℕ) : kap (y1 k) = x1 k := by
  apply kap_eq_of_blocks (hi := f1y_hi k) (lo := f1y_lo k) (res := f1x_bs k) (digits_y1 k)
  · intro d
    match d with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp [count_expand, f1y_bs, f1y_init, f1y_hi]; try omega
    | d + 10 =>
      simp [count_expand, f1y_bs, f1y_init, f1y_hi]
  · simp [f1y_hi]
  · intro d
    match d with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp [count_expand, f1y_bs, f1y_init, f1y_lo]; try omega
    | d + 10 =>
      simp [count_expand, f1y_bs, f1y_init, f1y_lo]
  · simp [f1y_lo]
  · simp only [f1x_bs, f1x_init, f1y_lo, f1y_hi, List.cons_append, List.nil_append,
      val9, pow_add, pow_one]
    ring

private lemma x1_count_zero (k : ℕ) : (Nat.digits 10 (x1 k)).count 0 = 1 := by
  rw [digits_x1, count_expand]
  simp [f1x_bs, f1x_init]

-- ============================================================
-- Family 2: n = 16 + 7a + 9b + 14c
-- ============================================================

private def f2_common_hi (a b c : ℕ) : List (ℕ × ℕ) :=
  [(5, c), (6, 1 + b), (7, 1 + a + c + c)]

private def f2x_low_init (a b c : ℕ) : List (ℕ × ℕ) :=
  [(2, 1), (1, b), (2, 1 + a + c + c), (3, 1 + b), (4, c), (5, 2 + a + b + c),
   (6, c), (7, 2 + a + b + c), (9, 2 + a + b + c + c), (1, 1), (2, 1 + a + b + c), (3, c)]

private def f2x_low (a b c : ℕ) : List (ℕ × ℕ) :=
  f2x_low_init a b c ++ [(4, (1 + a + b + c) + 1)]

private def f2x_init (a b c : ℕ) : List (ℕ × ℕ) :=
  f2x_low a b c ++ f2_common_hi a b c

private def f2x_bs (a b c : ℕ) : List (ℕ × ℕ) :=
  f2x_init a b c ++ [(8, b + 1)]

private def f2y_low_init (a b c : ℕ) : List (ℕ × ℕ) :=
  [(2, 1), (1, b), (2, 1 + a + c + c), (3, 1 + b), (4, 1 + a + c), (5, 1 + b + c),
   (6, 1 + a + c), (7, 1 + b + c), (9, 2 + a + b + c + c), (1, 1), (2, b + c),
   (3, 1 + a + c), (4, 1 + b + c)]

private def f2y_low (a b c : ℕ) : List (ℕ × ℕ) :=
  f2y_low_init a b c ++ [(5, a + 1)]

private def f2y_init (a b c : ℕ) : List (ℕ × ℕ) :=
  f2y_low a b c ++ f2_common_hi a b c

private def f2y_bs (a b c : ℕ) : List (ℕ × ℕ) :=
  f2y_init a b c ++ [(8, b + 1)]

private def f2x_hi (a b c : ℕ) : List (ℕ × ℕ) :=
  [(1, 1 + b), (2, 3 + a + a + b + c + c + c), (3, 1 + b + c),
   (4, 2 + a + b + c + c), (5, 2 + a + b + c + c), (6, 1 + b + c),
   (7, 3 + a + a + b + c + c + c), (8, 1 + b), (9, 2 + a + b + c + c)]

private def f2x_lo (a b c : ℕ) : List (ℕ × ℕ) :=
  [(9, 2 + a + b + c + c), (8, 1 + b), (7, 3 + a + a + b + c + c + c),
   (6, 1 + b + c), (5, 2 + a + b + c + c), (4, 2 + a + b + c + c),
   (3, 1 + b + c), (2, 3 + a + a + b + c + c + c), (1, 1 + b)]

private def f2y_hi (a b c : ℕ) : List (ℕ × ℕ) :=
  [(1, 1 + b), (2, 2 + a + b + c + c + c), (3, 2 + a + b + c),
   (4, 2 + a + b + c + c), (5, 2 + a + b + c + c), (6, 2 + a + b + c),
   (7, 2 + a + b + c + c + c), (8, 1 + b), (9, 2 + a + b + c + c)]

private def f2y_lo (a b c : ℕ) : List (ℕ × ℕ) :=
  [(9, 2 + a + b + c + c), (8, 1 + b), (7, 2 + a + b + c + c + c),
   (6, 2 + a + b + c), (5, 2 + a + b + c + c), (4, 2 + a + b + c + c),
   (3, 2 + a + b + c), (2, 2 + a + b + c + c + c), (1, 1 + b)]

private def x2 (a b c : ℕ) : ℕ := val (f2x_bs a b c)
private def y2 (a b c : ℕ) : ℕ := val (f2y_bs a b c)

private lemma f2x_init_lt (a b c : ℕ) : ∀ p ∈ f2x_init a b c, p.1 < 10 := by
  intro p hp
  simp only [f2x_init, f2x_low, f2x_low_init, f2_common_hi, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl) |
    (rfl | rfl | rfl) <;> norm_num

private lemma f2y_init_lt (a b c : ℕ) : ∀ p ∈ f2y_init a b c, p.1 < 10 := by
  intro p hp
  simp only [f2y_init, f2y_low, f2y_low_init, f2_common_hi, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
    rfl) | (rfl | rfl | rfl) <;> norm_num

private lemma digits_x2 (a b c : ℕ) : Nat.digits 10 (x2 a b c) = expand (f2x_bs a b c) :=
  digits_expand_of_last (f2x_init_lt a b c) (by decide) (by decide)

private lemma digits_y2 (a b c : ℕ) : Nat.digits 10 (y2 a b c) = expand (f2y_bs a b c) :=
  digits_expand_of_last (f2y_init_lt a b c) (by decide) (by decide)

private lemma x2_in_range (a b c : ℕ) :
    10 ^ (15 + 7 * a + 9 * b + 14 * c) ≤ x2 a b c ∧
    x2 a b c < 10 ^ (16 + 7 * a + 9 * b + 14 * c) := by
  have h := bounds_of_last (bs := f2x_init a b c) (d := 8) (k := b)
    (f2x_init_lt a b c) (by decide) (by decide)
  have hlen : blen (f2x_init a b c) + b = 15 + 7 * a + 9 * b + 14 * c := by
    simp [blen, f2x_init, f2x_low, f2x_low_init, f2_common_hi]; omega
  rw [hlen] at h
  change 8 * 10 ^ (15 + 7 * a + 9 * b + 14 * c) ≤ x2 a b c ∧
    x2 a b c < (8 + 1) * 10 ^ (15 + 7 * a + 9 * b + 14 * c) at h
  have hp : 10 ^ (16 + 7 * a + 9 * b + 14 * c) = 10 * 10 ^ (15 + 7 * a + 9 * b + 14 * c) := by
    rw [show 16 + 7 * a + 9 * b + 14 * c = (15 + 7 * a + 9 * b + 14 * c) + 1 by omega, pow_succ]
    ring
  rw [hp]
  constructor <;> linarith

private lemma y2_in_range (a b c : ℕ) :
    10 ^ (15 + 7 * a + 9 * b + 14 * c) ≤ y2 a b c ∧
    y2 a b c < 10 ^ (16 + 7 * a + 9 * b + 14 * c) := by
  have h := bounds_of_last (bs := f2y_init a b c) (d := 8) (k := b)
    (f2y_init_lt a b c) (by decide) (by decide)
  have hlen : blen (f2y_init a b c) + b = 15 + 7 * a + 9 * b + 14 * c := by
    simp [blen, f2y_init, f2y_low, f2y_low_init, f2_common_hi]; omega
  rw [hlen] at h
  change 8 * 10 ^ (15 + 7 * a + 9 * b + 14 * c) ≤ y2 a b c ∧
    y2 a b c < (8 + 1) * 10 ^ (15 + 7 * a + 9 * b + 14 * c) at h
  have hp : 10 ^ (16 + 7 * a + 9 * b + 14 * c) = 10 * 10 ^ (15 + 7 * a + 9 * b + 14 * c) := by
    rw [show 16 + 7 * a + 9 * b + 14 * c = (15 + 7 * a + 9 * b + 14 * c) + 1 by omega, pow_succ]
    ring
  rw [hp]
  constructor <;> linarith

private lemma x2_lt_y2 (a b c : ℕ) : x2 a b c < y2 a b c := by
  have hx : x2 a b c = val (f2x_low a b c) +
      10 ^ blen (f2x_low a b c) * val (f2_common_hi a b c ++ [(8, b + 1)]) := by
    unfold x2 val
    rw [f2x_bs, f2x_init, List.append_assoc, expand_append, ofDigits_append, length_expand]
  have hy : y2 a b c = val (f2y_low a b c) +
      10 ^ blen (f2y_low a b c) * val (f2_common_hi a b c ++ [(8, b + 1)]) := by
    unfold y2 val
    rw [f2y_bs, f2y_init, List.append_assoc, expand_append, ofDigits_append, length_expand]
  have hlen_eq : blen (f2x_low a b c) = blen (f2y_low a b c) := by
    simp [blen, f2x_low, f2x_low_init, f2y_low, f2y_low_init]; omega
  have hx_lt := (bounds_of_last (bs := f2x_low_init a b c) (d := 4) (k := 1 + a + b + c)
    (by intro p hp; simp only [f2x_low_init, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          norm_num) (by decide) (by decide)).2
  have hy_ge := (bounds_of_last (bs := f2y_low_init a b c) (d := 5) (k := a)
    (by intro p hp; simp only [f2y_low_init, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl <;> norm_num) (by decide) (by decide)).1
  have hlow_len : blen (f2x_low_init a b c) + (1 + a + b + c) = blen (f2y_low_init a b c) + a := by
    simp [blen, f2x_low_init, f2y_low_init]; omega
  rw [hlow_len] at hx_lt
  change val (f2x_low a b c) < 5 * 10 ^ (blen (f2y_low_init a b c) + a) at hx_lt
  change 5 * 10 ^ (blen (f2y_low_init a b c) + a) ≤ val (f2y_low a b c) at hy_ge
  rw [hx, hy, hlen_eq]
  omega

private lemma kap_x2 (a b c : ℕ) : kap (x2 a b c) = y2 a b c := by
  apply kap_eq_of_blocks (hi := f2x_hi a b c) (lo := f2x_lo a b c) (res := f2y_bs a b c)
    (digits_x2 a b c)
  · intro d
    match d with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp [count_expand, f2x_bs, f2x_init, f2x_low, f2x_low_init, f2_common_hi, f2x_hi]; try omega
    | d + 10 =>
      simp [count_expand, f2x_bs, f2x_init, f2x_low, f2x_low_init, f2_common_hi, f2x_hi]
  · simp [f2x_hi]
  · intro d
    match d with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp [count_expand, f2x_bs, f2x_init, f2x_low, f2x_low_init, f2_common_hi, f2x_lo]; try omega
    | d + 10 =>
      simp [count_expand, f2x_bs, f2x_init, f2x_low, f2x_low_init, f2_common_hi, f2x_lo]
  · simp [f2x_lo]
  · simp only [f2y_bs, f2y_init, f2y_low, f2y_low_init, f2_common_hi, f2x_lo, f2x_hi,
      List.cons_append, List.nil_append, val9, pow_add, pow_one]
    ring

private lemma kap_y2 (a b c : ℕ) : kap (y2 a b c) = x2 a b c := by
  apply kap_eq_of_blocks (hi := f2y_hi a b c) (lo := f2y_lo a b c) (res := f2x_bs a b c)
    (digits_y2 a b c)
  · intro d
    match d with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp [count_expand, f2y_bs, f2y_init, f2y_low, f2y_low_init, f2_common_hi, f2y_hi]; try omega
    | d + 10 =>
      simp [count_expand, f2y_bs, f2y_init, f2y_low, f2y_low_init, f2_common_hi, f2y_hi]
  · simp [f2y_hi]
  · intro d
    match d with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp [count_expand, f2y_bs, f2y_init, f2y_low, f2y_low_init, f2_common_hi, f2y_lo]; try omega
    | d + 10 =>
      simp [count_expand, f2y_bs, f2y_init, f2y_low, f2y_low_init, f2_common_hi, f2y_lo]
  · simp [f2y_lo]
  · simp only [f2x_bs, f2x_init, f2x_low, f2x_low_init, f2_common_hi, f2y_lo, f2y_hi,
      List.cons_append, List.nil_append, val9, pow_add, pow_one]
    ring

private lemma x2_count_zero (a b c : ℕ) : (Nat.digits 10 (x2 a b c)).count 0 = 0 := by
  rw [digits_x2, count_expand]
  simp [f2x_bs, f2x_init, f2x_low, f2x_low_init, f2_common_hi]

private lemma x2_count_one (a b c : ℕ) : (Nat.digits 10 (x2 a b c)).count 1 = 1 + b := by
  rw [digits_x2, count_expand]
  simp [f2x_bs, f2x_init, f2x_low, f2x_low_init, f2_common_hi]
  omega

private lemma x2_count_three (a b c : ℕ) : (Nat.digits 10 (x2 a b c)).count 3 = 1 + b + c := by
  rw [digits_x2, count_expand]
  simp [f2x_bs, f2x_init, f2x_low, f2x_low_init, f2_common_hi]

private lemma x2_count_two (a b c : ℕ) :
    (Nat.digits 10 (x2 a b c)).count 2 = 3 + 2 * a + b + 3 * c := by
  rw [digits_x2, count_expand]
  simp [f2x_bs, f2x_init, f2x_low, f2x_low_init, f2_common_hi]
  omega

private lemma x2_injective : Function.Injective (fun t : (ℕ × ℕ) × ℕ => x2 t.1.1 t.1.2 t.2) := by
  rintro ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩ h
  dsimp only at h
  have h1 := congrArg (fun m => (Nat.digits 10 m).count 1) h
  have h3 := congrArg (fun m => (Nat.digits 10 m).count 3) h
  have h2 := congrArg (fun m => (Nat.digits 10 m).count 2) h
  rw [x2_count_one, x2_count_one] at h1
  rw [x2_count_three, x2_count_three] at h3
  rw [x2_count_two, x2_count_two] at h2
  have hb : b₁ = b₂ := by omega
  have hc : c₁ = c₂ := by omega
  have ha : a₁ = a₂ := by omega
  subst ha hb hc
  rfl

-- ============================================================
-- PowerSeries coefficient computation
-- ============================================================

private def gStep (d : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => if d ∣ n then 1 else 0

private lemma mul_gStep_eq_one (d : ℕ) (hd : 0 < d) :
    (1 - (X : ℚ⟦X⟧) ^ d) * gStep d = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  simp only [gStep, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hn : n = 0
  · subst hn
    have hnd : ¬ d ≤ 0 := by omega
    simp [hnd]
  · simp only [hn, ↓reduceIte]
    by_cases hle : d ≤ n
    · simp only [hle, ↓reduceIte]
      have hiff : d ∣ n ↔ d ∣ (n - d) := by
        constructor
        · intro ⟨q, hq⟩
          refine ⟨q - 1, ?_⟩
          rw [Nat.mul_sub_left_distrib, mul_one, ← hq]
        · intro ⟨q, hq⟩
          refine ⟨q + 1, ?_⟩
          rw [mul_add, mul_one, ← hq, Nat.sub_add_cancel hle]
      by_cases hdvd : d ∣ n
      · simp [hdvd, hiff.mp hdvd]
      · simp [hdvd, (not_congr hiff).mp hdvd]
    · simp only [hle, ↓reduceIte, sub_zero]
      have hndvd : ¬ d ∣ n := fun h => hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h)
      simp [hndvd]

private lemma inv_one_sub_X_pow (d : ℕ) (hd : 0 < d) :
    (1 - (X : ℚ⟦X⟧) ^ d)⁻¹ = gStep d := by
  have h1 := OMA.R_oeis_a164734_R1.inv_cancel_one_sub d hd
  have h2 := mul_gStep_eq_one d hd
  calc
    (1 - (X : ℚ⟦X⟧) ^ d)⁻¹ = (1 - X ^ d)⁻¹ * ((1 - X ^ d) * gStep d) := by rw [h2, mul_one]
    _ = ((1 - X ^ d)⁻¹ * (1 - X ^ d)) * gStep d := by rw [mul_assoc]
    _ = gStep d := by rw [h1, one_mul]

private lemma inv_triple_eq :
    ((1 - (X : ℚ⟦X⟧) ^ 7) * (1 - X ^ 9) * (1 - X ^ 14))⁻¹ =
      gStep 7 * gStep 9 * gStep 14 := by
  have hinv : ((1 - (X : ℚ⟦X⟧) ^ 7) * (1 - X ^ 9) * (1 - X ^ 14))⁻¹ *
      ((1 - X ^ 7) * (1 - X ^ 9) * (1 - X ^ 14)) = 1 := by
    apply PowerSeries.inv_mul_cancel
    simp [map_sub, map_mul, constantCoeff_X]
  have h7 := mul_gStep_eq_one 7 (by decide)
  have h9 := mul_gStep_eq_one 9 (by decide)
  have h14 := mul_gStep_eq_one 14 (by decide)
  have hprod : ((1 - (X : ℚ⟦X⟧) ^ 7) * (1 - X ^ 9) * (1 - X ^ 14)) *
      (gStep 7 * gStep 9 * gStep 14) = 1 := by
    calc
      ((1 - (X : ℚ⟦X⟧) ^ 7) * (1 - X ^ 9) * (1 - X ^ 14)) * (gStep 7 * gStep 9 * gStep 14)
        = ((1 - X ^ 7) * gStep 7) * ((1 - X ^ 9) * gStep 9) * ((1 - X ^ 14) * gStep 14) := by ring
      _ = 1 := by rw [h7, h9, h14]; ring
  calc
    ((1 - (X : ℚ⟦X⟧) ^ 7) * (1 - X ^ 9) * (1 - X ^ 14))⁻¹
      = ((1 - X ^ 7) * (1 - X ^ 9) * (1 - X ^ 14))⁻¹ *
          (((1 - X ^ 7) * (1 - X ^ 9) * (1 - X ^ 14)) * (gStep 7 * gStep 9 * gStep 14)) := by
            rw [hprod, mul_one]
    _ = (((1 - X ^ 7) * (1 - X ^ 9) * (1 - X ^ 14))⁻¹ *
          ((1 - X ^ 7) * (1 - X ^ 9) * (1 - X ^ 14))) * (gStep 7 * gStep 9 * gStep 14) := by
            rw [← mul_assoc]
    _ = gStep 7 * gStep 9 * gStep 14 := by rw [hinv, one_mul]

private def triples (n : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)) ×ˢ Finset.range (n + 1)).filter
    (fun t => 16 + 7 * t.1.1 + 9 * t.1.2 + 14 * t.2 = n)

private lemma coeff_triple (n : ℕ) :
    coeff n ((X : ℚ⟦X⟧) ^ 16 * (gStep 7 * gStep 9 * gStep 14)) = ((triples n).card : ℚ) := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases h16 : 16 ≤ n
  · simp only [h16, ↓reduceIte]
    set m := n - 16 with hm_def
    have hnm : n = 16 + m := by omega
    rw [PowerSeries.coeff_mul]
    have hinner : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        coeff p.1 (gStep 7 * gStep 9) * coeff p.2 (gStep 14) =
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.1,
          (if 7 ∣ q.1 ∧ 9 ∣ q.2 ∧ 14 ∣ p.2 then (1 : ℚ) else 0) := by
      intro p _
      rw [PowerSeries.coeff_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q _
      simp only [gStep, PowerSeries.coeff_mk]
      by_cases h1 : 7 ∣ q.1 <;> by_cases h2 : 9 ∣ q.2 <;> by_cases h3 : 14 ∣ p.2 <;>
        simp [h1, h2, h3]
    rw [Finset.sum_congr rfl hinner]
    rw [← Finset.sum_sigma (Finset.HasAntidiagonal.antidiagonal m)
      (fun p => Finset.HasAntidiagonal.antidiagonal p.1)
      (fun x => if 7 ∣ x.2.1 ∧ 9 ∣ x.2.2 ∧ 14 ∣ x.1.2 then (1 : ℚ) else 0)]
    rw [Finset.sum_boole]
    congr 1
    apply Finset.card_bij
      (fun (x : (p : ℕ × ℕ) × (ℕ × ℕ)) _ => ((x.2.1 / 7, x.2.2 / 9), x.1.2 / 14))
    · intro ⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩ hx
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hx
      obtain ⟨⟨hp, hq⟩, h7, h9, h14⟩ := hx
      simp only [triples, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩
      have e1 : 7 * (q₁ / 7) = q₁ := Nat.mul_div_cancel' h7
      have e2 : 9 * (q₂ / 9) = q₂ := Nat.mul_div_cancel' h9
      have e3 : 14 * (p₂ / 14) = p₂ := Nat.mul_div_cancel' h14
      omega
    · intro ⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩ hx ⟨⟨p₁', p₂'⟩, ⟨q₁', q₂'⟩⟩ hy heq
      simp only [Finset.mem_filter, Finset.mem_sigma,
        Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
      simp only [Prod.mk.injEq] at heq
      have eq1 : q₁ = q₁' := by
        rw [← Nat.mul_div_cancel' hx.2.1, ← Nat.mul_div_cancel' hy.2.1, heq.1.1]
      have eq2 : q₂ = q₂' := by
        rw [← Nat.mul_div_cancel' hx.2.2.1, ← Nat.mul_div_cancel' hy.2.2.1, heq.1.2]
      have eq3 : p₂ = p₂' := by
        rw [← Nat.mul_div_cancel' hx.2.2.2, ← Nat.mul_div_cancel' hy.2.2.2, heq.2]
      have eq4 : p₁ = p₁' := by omega
      subst eq1 eq2 eq3 eq4
      rfl
    · intro ⟨⟨a, b⟩, c⟩ ht
      simp only [triples, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
      refine ⟨⟨⟨7 * a + 9 * b, 14 * c⟩, ⟨7 * a, 9 * b⟩⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal]
        exact ⟨⟨by omega, trivial⟩, by simp⟩
      · simp
  · simp only [h16, ↓reduceIte]
    have hemp : triples n = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro t ht
      simp only [triples, Finset.mem_filter] at ht
      omega
    simp [hemp]

end OMA_A164734_H1

theorem OMA.solution : OMA.R_oeis_a164734_R1.H1 := by
  intro n
  rw [map_add, map_add, OMA_A164734_H1.inv_one_sub_X_pow 2 (by decide),
    OMA_A164734_H1.inv_triple_eq, OMA_A164734_H1.coeff_triple]
  have h5 : coeff n ((X : ℚ⟦X⟧) ^ 5) = if n = 5 then 1 else 0 := by
    rw [PowerSeries.coeff_X_pow]
  have h13 : coeff n ((X : ℚ⟦X⟧) ^ 13 * OMA_A164734_H1.gStep 2) =
      if 13 ≤ n ∧ n % 2 = 1 then 1 else 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases h : 13 ≤ n
    · simp only [h, ↓reduceIte, OMA_A164734_H1.gStep, PowerSeries.coeff_mk]
      have hiff : 2 ∣ (n - 13) ↔ n % 2 = 1 := by omega
      by_cases hp : n % 2 = 1
      · simp [hp, hiff.mpr hp]
      · simp [hp, (not_congr hiff).mpr hp]
    · simp [h]
  rw [h5, h13]
  -- Now construct three pairwise-disjoint subsets of the good set for `a n`
  let good : Finset ℕ := (Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter
    (fun x => kap x ∈ Finset.Ico (10 ^ (n - 1)) (10 ^ n) ∧ x < kap x ∧ kap (kap x) = x)
  change _ ≤ (good.card : ℚ)
  let S0 : Finset ℕ := if n = 5 then {53955} else ∅
  let S1 : Finset ℕ := if 13 ≤ n ∧ n % 2 = 1 then {OMA_A164734_H1.x1 ((n - 13) / 2)} else ∅
  let S2 : Finset ℕ := (OMA_A164734_H1.triples n).image
    (fun t => OMA_A164734_H1.x2 t.1.1 t.1.2 t.2)
  have hS0_sub : S0 ⊆ good := by
    intro x hx
    by_cases hn : n = 5
    · subst hn
      simp only [S0, ↓reduceIte, Finset.mem_singleton] at hx
      subst hx
      simp only [good, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨by norm_num, ?_, ?_, ?_⟩
      · rw [OMA_A164734_H1.kap_53955]; norm_num
      · rw [OMA_A164734_H1.kap_53955]; norm_num
      · rw [OMA_A164734_H1.kap_53955, OMA_A164734_H1.kap_59994]
    · simp [S0, hn] at hx
  have hS1_sub : S1 ⊆ good := by
    intro x hx
    by_cases hn : 13 ≤ n ∧ n % 2 = 1
    · simp only [S1, hn, and_self, ↓reduceIte, Finset.mem_singleton] at hx
      subst hx
      set k := (n - 13) / 2
      have hlen1 : 12 + 2 * k = n - 1 := by omega
      have hxb := OMA_A164734_H1.x1_bounds k
      have hyb := OMA_A164734_H1.y1_bounds k
      have hp : 10 ^ n = 10 * 10 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega]
        rw [pow_succ]; ring
      rw [hlen1] at hxb hyb
      simp only [good, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩
      · rw [OMA_A164734_H1.kap_x1]; exact ⟨by linarith, by linarith⟩
      · rw [OMA_A164734_H1.kap_x1]; linarith
      · rw [OMA_A164734_H1.kap_x1, OMA_A164734_H1.kap_y1]
    · simp [S1, hn] at hx
  have hS2_sub : S2 ⊆ good := by
    intro x hx
    simp only [S2, Finset.mem_image] at hx
    obtain ⟨⟨⟨a, b⟩, c⟩, ht, rfl⟩ := hx
    simp only [OMA_A164734_H1.triples, Finset.mem_filter] at ht
    have hneq : 16 + 7 * a + 9 * b + 14 * c = n := ht.2
    have hneq1 : 15 + 7 * a + 9 * b + 14 * c = n - 1 := by omega
    have hxb := OMA_A164734_H1.x2_in_range a b c
    have hyb := OMA_A164734_H1.y2_in_range a b c
    rw [hneq, hneq1] at hxb hyb
    simp only [good, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨hxb, ?_, ?_, ?_⟩
    · rw [OMA_A164734_H1.kap_x2]; exact hyb
    · rw [OMA_A164734_H1.kap_x2]; exact OMA_A164734_H1.x2_lt_y2 a b c
    · rw [OMA_A164734_H1.kap_x2, OMA_A164734_H1.kap_y2]
  have hd01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    by_cases hn : n = 5
    · subst hn; simp [S1] at hx1
    · simp [S0, hn] at hx0
  have hd02 : Disjoint S0 S2 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx2
    by_cases hn : n = 5
    · subst hn
      simp only [S2, Finset.mem_image] at hx2
      obtain ⟨t, ht, _⟩ := hx2
      simp only [OMA_A164734_H1.triples, Finset.mem_filter] at ht
      omega
    · simp [S0, hn] at hx0
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    by_cases hn : 13 ≤ n ∧ n % 2 = 1
    · simp only [S1, hn, and_self, ↓reduceIte, Finset.mem_singleton] at hx1
      subst hx1
      simp only [S2, Finset.mem_image] at hx2
      obtain ⟨⟨⟨a, b⟩, c⟩, _, heq⟩ := hx2
      have hz := congrArg (fun m => (Nat.digits 10 m).count 0) heq
      rw [OMA_A164734_H1.x2_count_zero, OMA_A164734_H1.x1_count_zero] at hz
      omega
    · simp [S1, hn] at hx1
  have hsub : (S0 ∪ S1) ∪ S2 ⊆ good :=
    Finset.union_subset (Finset.union_subset hS0_sub hS1_sub) hS2_sub
  have hcard : S0.card + S1.card + S2.card ≤ good.card := by
    calc
      S0.card + S1.card + S2.card = (S0 ∪ S1).card + S2.card := by
        rw [Finset.card_union_of_disjoint hd01]
      _ = ((S0 ∪ S1) ∪ S2).card := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩)]
      _ ≤ good.card := Finset.card_le_card hsub
  have hS0_card : (S0.card : ℚ) = if n = 5 then 1 else 0 := by
    by_cases h : n = 5 <;> simp [S0, h]
  have hS1_card : (S1.card : ℚ) = if 13 ≤ n ∧ n % 2 = 1 then 1 else 0 := by
    by_cases h : 13 ≤ n ∧ n % 2 = 1 <;> simp [S1, h]
  have hS2_card : S2.card = (OMA_A164734_H1.triples n).card :=
    Finset.card_image_of_injective _ OMA_A164734_H1.x2_injective
  have hcard_q : (S0.card : ℚ) + (S1.card : ℚ) + (S2.card : ℚ) ≤ (good.card : ℚ) := by
    exact_mod_cast hcard
  rw [hS0_card, hS1_card, hS2_card] at hcard_q
  exact hcard_q
