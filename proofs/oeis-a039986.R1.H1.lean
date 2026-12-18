import OMAReductions.R_oeis_a039986_R1
import Mathlib

/-! A prime `p < 10 ^ 6` with at least four distinct digits that lies in A039986 is one of the
listed terms.

Whether `p` can be a term depends only on the multiset of its digits, recorded as the vector
`c` of digit counts (`a039986_cv`). The digits of `p` are a permutation of the canonical list
`a039986_canon c`, so the digit lists of all its arrangements are exactly `permutations'` of that
list. The kernel runs through all count vectors with total at most `6` (`a039986_vecs 10 6`). For
each one it checks one of the following:
* fewer than four distinct digits;
* digit sum divisible by `3` (then `3 ∣ p`);
* no digit in `{1, 3, 7, 9}` (then `2 ∣ p` or `5 ∣ p`);
* two arrangements with different prime values, given by their indices (then one of them is a
  prime rearrangement of `p` other than `p`);
* every prime arrangement is a listed term or has a leading zero (then `p` is listed).

Primality below `10 ^ 6` is read off a bitset sieve evaluated by the kernel's big-number
operations. The check is split into thirteen chunks by the leading counts. -/

open OMA.S_oeis_a039986

/-- `a039986_trial p fuel d`: no `m` with `d ≤ m` and `m * m ≤ p` divides `p` (given enough fuel). -/
def a039986_trial (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => p < d * d || (p % d != 0 && a039986_trial p fuel (d + 1))

theorem a039986_trial_spec (p : ℕ) :
    ∀ fuel d, p < (d + fuel) * (d + fuel) →
      (a039986_trial p fuel d = true ↔ ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d hd
    simp only [a039986_trial, true_iff]
    intro m hm hmm
    have : d * d ≤ m * m := Nat.mul_le_mul hm hm
    simp at hd
    omega
  | succ fuel ih =>
    intro d hd
    have ih' := ih (d + 1) (by rw [show d + 1 + fuel = d + (fuel + 1) by omega]; exact hd)
    simp only [a039986_trial, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne,
      ne_eq, ih']
    constructor
    · rintro (h | ⟨h1, h2⟩) m hm hmm hdvd
      · have : d * d ≤ m * m := Nat.mul_le_mul hm hm
        omega
      · rcases Nat.eq_or_lt_of_le hm with rfl | hlt
        · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
        · exact h2 m hlt hmm hdvd
    · intro h
      by_cases hp : p < d * d
      · exact Or.inl hp
      · refine Or.inr ⟨fun h0 => h d le_rfl (by omega) (Nat.dvd_of_mod_eq_zero h0), ?_⟩
        intro m hm hmm
        exact h m (by omega) hmm

/-- Boolean primality test by trial division, agreeing with `Nat.Prime`. -/
def a039986_isPrime (p : ℕ) : Bool := 2 ≤ p && a039986_trial p p 2

theorem a039986_isPrime_iff (p : ℕ) : a039986_isPrime p = true ↔ p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [a039986_isPrime, Bool.and_eq_true, decide_eq_true_eq]
  rw [a039986_trial_spec p p 2 (by nlinarith)]
  constructor
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm hms => h m hm (Nat.le_sqrt.mp hms)⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm hmm => h m hm (Nat.le_sqrt.mpr hmm)⟩

theorem a039986_isPrime_false (p : ℕ) (h : ¬ p.Prime) : a039986_isPrime p = false := by
  cases hb : a039986_isPrime p
  · rfl
  · exact absurd ((a039986_isPrime_iff p).mp hb) h


/- ### Arithmetic-progression masks, built by doubling -/

/-- Doubling loop: with `r` holding the bits `a + j * s` for `j < m` and `u = m * s`,
add a shifted copy until the step exceeds `L`. -/
def a039986_apLoop (L : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, r, _ => r
  | g + 1, r, u => if L < u then r else a039986_apLoop L g (r ||| (r <<< u)) (2 * u)

/-- The bits `a + j * s` (for all `j`) that are at most `L`. -/
def a039986_ap (a s L : ℕ) : ℕ := a039986_apLoop L 64 (1 <<< a) s &&& ((1 <<< (L + 1)) - 1)

theorem a039986_apLoop_spec (L a s : ℕ) (hs : 0 < s) : ∀ g r m,
    (∀ i, r.testBit i = true ↔ ∃ j, j < m ∧ i = a + j * s) → 0 < m → L < 2 ^ g * (m * s) →
    (∀ i, (a039986_apLoop L g r (m * s)).testBit i = true → ∃ j, i = a + j * s) ∧
    (∀ j, j * s ≤ L → (a039986_apLoop L g r (m * s)).testBit (a + j * s) = true) := by
  intro g
  induction g with
  | zero =>
    intro r m hr hm hL
    simp only [pow_zero, one_mul] at hL
    simp only [a039986_apLoop]
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · obtain ⟨j, _, rfl⟩ := (hr i).mp hi
      exact ⟨j, rfl⟩
    · exact (hr _).mpr ⟨j, Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hj hL), rfl⟩
  | succ g ih =>
    intro r m hr hm hL
    by_cases hLu : L < m * s
    · simp only [a039986_apLoop, if_pos hLu]
      refine ⟨fun i hi => ?_, fun j hj => ?_⟩
      · obtain ⟨j, _, rfl⟩ := (hr i).mp hi
        exact ⟨j, rfl⟩
      · exact (hr _).mpr ⟨j, Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hj hLu), rfl⟩
    · simp only [a039986_apLoop, if_neg hLu]
      have hr' : ∀ i, (r ||| (r <<< (m * s))).testBit i = true ↔
          ∃ j, j < 2 * m ∧ i = a + j * s := by
        intro i
        simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, hr]
        constructor
        · rintro (⟨j, hj, rfl⟩ | ⟨hi, j, hj, hij⟩)
          · exact ⟨j, by omega, rfl⟩
          · refine ⟨j + m, by omega, ?_⟩
            rw [Nat.add_mul]
            omega
        · rintro ⟨j, hj, rfl⟩
          by_cases hjm : j < m
          · exact Or.inl ⟨j, hjm, rfl⟩
          · right
            have h1 : m * s ≤ j * s := Nat.mul_le_mul_right s (by omega)
            have h2 : (j - m) * s = j * s - m * s := Nat.sub_mul j m s
            refine ⟨by omega, j - m, by omega, by omega⟩
      have hL' : L < 2 ^ g * ((2 * m) * s) := by
        rw [pow_succ] at hL
        calc L < 2 ^ g * 2 * (m * s) := hL
          _ = 2 ^ g * ((2 * m) * s) := by ring
      have := ih (r ||| (r <<< (m * s))) (2 * m) hr' (by omega) hL'
      rwa [show 2 * m * s = 2 * (m * s) by ring] at this

theorem a039986_ap_spec (a s L : ℕ) (hs : 0 < s) (hL : L < 2 ^ 64) (i : ℕ) :
    (a039986_ap a s L).testBit i = true ↔ i ≤ L ∧ ∃ j, i = a + j * s := by
  have h1 : ∀ i, (1 <<< a).testBit i = true ↔ ∃ j, j < 1 ∧ i = a + j * s := by
    intro i
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
    constructor
    · intro h
      exact ⟨0, by omega, by simp at h; omega⟩
    · rintro ⟨j, hj, rfl⟩
      simp [show j = 0 by omega]
  have hL' : L < 2 ^ 64 * (1 * s) := by
    calc L < 2 ^ 64 := hL
      _ ≤ 2 ^ 64 * (1 * s) := by rw [one_mul]; exact Nat.le_mul_of_pos_right _ hs
  have hspec := a039986_apLoop_spec L a s hs 64 (1 <<< a) 1 h1 (by omega) hL'
  rw [one_mul] at hspec
  unfold a039986_ap
  rw [Nat.one_shiftLeft (L + 1), Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hi⟩
    exact ⟨by omega, hspec.1 i h⟩
  · rintro ⟨hi, j, rfl⟩
    refine ⟨hspec.2 j ?_, by omega⟩
    omega

/- ### The prime sieve: bit `c * f` is set exactly when `c ≤ N` is prime -/

/-- OR in the multiples `e * e, e * e + e, …` (scaled by `f`) of every prime `e ≥ d` with
`e * e ≤ N`. -/
def a039986_comp (f N : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | g + 1, d, acc =>
    if N < d * d then acc
    else a039986_comp f N g (d + 1)
      (if a039986_isPrime d = true then acc ||| a039986_ap (f * (d * d)) (f * d) (f * N) else acc)

theorem a039986_comp_spec (f N i : ℕ) : ∀ g d acc, N < (d + g) * (d + g) →
    ((a039986_comp f N g d acc).testBit i = true ↔ acc.testBit i = true ∨
      ∃ e, d ≤ e ∧ e * e ≤ N ∧ e.Prime ∧
        (a039986_ap (f * (e * e)) (f * e) (f * N)).testBit i = true) := by
  intro g
  induction g with
  | zero =>
    intro d acc hN
    simp only [a039986_comp, Nat.add_zero] at hN ⊢
    constructor
    · exact Or.inl
    · rintro (h | ⟨e, hde, he, _⟩)
      · exact h
      · have : d * d ≤ e * e := Nat.mul_le_mul hde hde
        omega
  | succ g ih =>
    intro d acc hN
    by_cases hd : N < d * d
    · simp only [a039986_comp, if_pos hd]
      constructor
      · exact Or.inl
      · rintro (h | ⟨e, hde, he, _⟩)
        · exact h
        · have : d * d ≤ e * e := Nat.mul_le_mul hde hde
          omega
    · simp only [a039986_comp, if_neg hd]
      rw [ih (d + 1) _ (by rw [show d + 1 + g = d + (g + 1) by omega]; exact hN)]
      have hacc : ∀ x : ℕ, ((if a039986_isPrime d = true then acc ||| x else acc).testBit i = true
          ↔ acc.testBit i = true ∨ (d.Prime ∧ x.testBit i = true)) := by
        intro x
        by_cases hp : d.Prime
        · simp [(a039986_isPrime_iff d).mpr hp, hp]
        · simp [a039986_isPrime_false d hp, hp]
      rw [hacc]
      constructor
      · rintro ((h | ⟨hp, h⟩) | ⟨e, hde, he, hp, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨d, le_rfl, by omega, hp, h⟩
        · exact Or.inr ⟨e, by omega, he, hp, h⟩
      · rintro (h | ⟨e, hde, he, hp, h⟩)
        · exact Or.inl (Or.inl h)
        · rcases Nat.eq_or_lt_of_le hde with rfl | hlt
          · exact Or.inl (Or.inr ⟨hp, h⟩)
          · exact Or.inr ⟨e, hlt, he, hp, h⟩

/-- `c ≥ 2` is composite exactly when a prime `e` with `e * e ≤ c` divides it. -/
theorem a039986_composite (c : ℕ) (hc : 2 ≤ c) :
    (∃ e, e.Prime ∧ e * e ≤ c ∧ e ∣ c) ↔ ¬ c.Prime := by
  constructor
  · rintro ⟨e, he, hec, hdvd⟩ hcp
    rcases hcp.eq_one_or_self_of_dvd e hdvd with h | h
    · exact he.one_lt.ne' h
    · subst h
      have := he.two_le
      nlinarith
  · intro hcp
    refine ⟨c.minFac, Nat.minFac_prime (by omega), ?_, Nat.minFac_dvd c⟩
    have := Nat.minFac_sq_le_self (by omega) hcp
    nlinarith

/-- The sieve: bit `i` is set iff `i = c * f` with `c ≤ N` prime. -/
def a039986_sieve (f N : ℕ) : ℕ :=
  ((a039986_ap 0 f (f * N) ^^^ a039986_comp f N (N + 1) 2 0) >>> (2 * f)) <<< (2 * f)

theorem a039986_sieve_spec (f N : ℕ) (hf : 0 < f) (hN : f * N < 2 ^ 64) (i : ℕ) :
    (a039986_sieve f N).testBit i = true ↔ ∃ c, i = c * f ∧ c ≤ N ∧ c.Prime := by
  have hU : ∀ i, (a039986_ap 0 f (f * N)).testBit i = true ↔ i ≤ f * N ∧ ∃ j, i = j * f := by
    intro i
    rw [a039986_ap_spec 0 f (f * N) hf hN]
    simp
  have hC : ∀ i, (a039986_comp f N (N + 1) 2 0).testBit i = true ↔
      ∃ e, 2 ≤ e ∧ e * e ≤ N ∧ e.Prime ∧ i ≤ f * N ∧ ∃ j, i = (e * e + j * e) * f := by
    intro i
    rw [a039986_comp_spec f N i (N + 1) 2 0 (by nlinarith)]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
    apply exists_congr
    intro e
    apply and_congr_right
    intro he2
    apply and_congr_right
    intro hee
    apply and_congr_right
    intro hp
    rw [a039986_ap_spec _ _ _ (Nat.mul_pos hf (by omega)) hN]
    apply and_congr_right
    intro _
    apply exists_congr
    intro j
    constructor <;> intro h <;> rw [h] <;> ring
  unfold a039986_sieve
  simp only [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_xor]
  constructor
  · rintro ⟨hi, hx⟩
    rw [show 2 * f + (i - 2 * f) = i by omega] at hx
    cases hu : (a039986_ap 0 f (f * N)).testBit i <;>
      cases hc : (a039986_comp f N (N + 1) 2 0).testBit i <;> rw [hu, hc] at hx <;>
      simp only [Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
        Bool.false_eq_true] at hx
    · obtain ⟨e, _, hee, _, hiN, j, rfl⟩ := (hC _).mp hc
      have := (hU ((e * e + j * e) * f)).mpr ⟨hiN, _, rfl⟩
      rw [hu] at this
      exact absurd this (by simp)
    · obtain ⟨hiN, c, rfl⟩ := (hU _).mp hu
      have hcN : c ≤ N := by
        rw [mul_comm] at hiN
        exact Nat.le_of_mul_le_mul_left hiN hf
      have hc2 : 2 ≤ c := by
        by_contra h
        have : c * f < 2 * f := Nat.mul_lt_mul_of_pos_right (by omega) hf
        omega
      refine ⟨c, rfl, hcN, ?_⟩
      by_contra hcp
      obtain ⟨e, he, hec, hdvd⟩ := (a039986_composite c hc2).mpr hcp
      obtain ⟨t, rfl⟩ := hdvd
      have het : e ≤ t := Nat.le_of_mul_le_mul_left hec he.pos
      have h1 : (e * e + (t - e) * e) * f = e * t * f := by
        congr 1
        rw [Nat.sub_mul, mul_comm t e]
        have : e * e ≤ e * t := hec
        omega
      have := (hC (e * t * f)).mpr ⟨e, he.two_le, le_trans hec hcN, he, hiN, t - e, h1.symm⟩
      rw [hc] at this
      exact absurd this (by simp)
  · rintro ⟨c, rfl, hcN, hcp⟩
    have hc2 := hcp.two_le
    have hge : c * f ≥ 2 * f := Nat.mul_le_mul_right f hc2
    refine ⟨hge, ?_⟩
    rw [show 2 * f + (c * f - 2 * f) = c * f by omega]
    have hu : (a039986_ap 0 f (f * N)).testBit (c * f) = true :=
      (hU _).mpr ⟨by rw [mul_comm]; exact Nat.mul_le_mul_left f hcN, c, rfl⟩
    have hc : (a039986_comp f N (N + 1) 2 0).testBit (c * f) = false := by
      cases h : (a039986_comp f N (N + 1) 2 0).testBit (c * f)
      · rfl
      · exfalso
        obtain ⟨e, _, _, he, _, j, hj⟩ := (hC _).mp h
        have hcj : c = e * e + j * e := Nat.eq_of_mul_eq_mul_right hf hj
        apply (a039986_composite c hc2).mp _ hcp
        refine ⟨e, he, by omega, ?_⟩
        rw [hcj]
        exact Dvd.dvd.add (Dvd.intro e rfl) (Dvd.intro_left j rfl)
    rw [hu, hc]
    rfl


/-! ### Digit counts -/

/-- `Nat.ofDigits 10`, by structural recursion. -/
def a039986_val : List ℕ → ℕ
  | [] => 0
  | h :: t => h + 10 * a039986_val t

theorem a039986_val_eq (l : List ℕ) : a039986_val l = Nat.ofDigits 10 l := by
  induction l with
  | nil => rfl
  | cons h t ih => simp [a039986_val, Nat.ofDigits_cons, ih]

/-- Counts of the digits `0, …, 9` in `l`. -/
def a039986_cv (l : List ℕ) : List ℕ := (List.range 10).map (fun d => l.count d)

/-- `c.getD d 0` copies of each digit `d < 10`, in increasing order. -/
def a039986_canon (c : List ℕ) : List ℕ :=
  (List.range 10).flatMap (fun d => List.replicate (c.getD d 0) d)

theorem a039986_count_canon (c : List ℕ) (a : ℕ) :
    (a039986_canon c).count a = if a < 10 then c.getD a 0 else 0 := by
  rw [a039986_canon, List.count_flatMap]
  by_cases ha : a < 10
  · rw [if_pos ha]
    interval_cases a <;> simp [List.range_succ, List.count_replicate]
  · rw [if_neg ha]
    apply List.sum_eq_zero
    intro x hx
    simp only [List.mem_map, List.mem_range, Function.comp_apply] at hx
    obtain ⟨d, hd, rfl⟩ := hx
    rw [List.count_replicate]
    have : (d == a) = false := by simp; omega
    simp [this]

theorem a039986_perm_canon (l : List ℕ) (hl : ∀ x ∈ l, x < 10) :
    l.Perm (a039986_canon (a039986_cv l)) := by
  rw [List.perm_iff_count]
  intro a
  rw [a039986_count_canon]
  split_ifs with ha
  · simp [a039986_cv, ha]
  · exact List.count_eq_zero.mpr (fun hm => ha (hl a hm))

theorem a039986_cv_sum (l : List ℕ) (hl : ∀ x ∈ l, x < 10) : (a039986_cv l).sum = l.length := by
  induction l with
  | nil => simp [a039986_cv]
  | cons x l ih =>
    have hx : x < 10 := hl x (List.mem_cons_self ..)
    have ih' := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    simp only [a039986_cv, List.count_cons, List.sum_map_add] at ih' ⊢
    rw [ih', List.length_cons]
    congr 1
    interval_cases x <;> simp [List.range_succ]

/-- All lists of length `k` with sum at most `s`. -/
def a039986_vecs : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k + 1, s => (List.range (s + 1)).flatMap (fun a => (a039986_vecs k (s - a)).map (a :: ·))

theorem a039986_vecs_succ (k s : ℕ) : a039986_vecs (k + 1) s =
    (List.range (s + 1)).flatMap (fun a => (a039986_vecs k (s - a)).map (a :: ·)) := by
  rw [a039986_vecs]

theorem a039986_mem_vecs : ∀ k s (v : List ℕ), v.length = k → v.sum ≤ s → v ∈ a039986_vecs k s := by
  intro k
  induction k with
  | zero =>
    intro s v hl _
    rw [List.length_eq_zero_iff] at hl
    subst hl
    simp [a039986_vecs]
  | succ k ih =>
    intro s v hl hs
    cases v with
    | nil => simp at hl
    | cons a w =>
      simp only [List.length_cons, List.sum_cons] at hl hs
      rw [a039986_vecs_succ]
      simp only [List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨a, by omega, w, ih (s - a) w (by omega) (by omega), rfl⟩

/-! ### The check for one count vector -/

def a039986_S : ℕ := a039986_sieve 1 1000000

theorem a039986_S_spec (q : ℕ) : a039986_S.testBit q = true ↔ q ≤ 1000000 ∧ q.Prime := by
  rw [a039986_S, a039986_sieve_spec 1 1000000 (by norm_num) (by norm_num)]
  constructor
  · rintro ⟨c, rfl, hc, hp⟩
    simpa using ⟨hc, hp⟩
  · rintro ⟨h1, h2⟩
    exact ⟨q, by simp, h1, h2⟩

def a039986_knownL : List ℕ :=
  [2861, 4027, 4801, 5209, 5623, 5849, 24889, 26561, 40609, 40883, 66541, 66853, 85087, 85843,
   86441, 288689, 442469, 558541]

theorem a039986_knownL_sub : ∀ q ∈ a039986_knownL, q ∈ knownFourDistinct := by
  simp [a039986_knownL, knownFourDistinct]

/-- The arrangements at indices `i` and `j` have different prime values. -/
def a039986_pair (t : List ℕ) (i j : ℕ) : Bool :=
  match (List.permutations' t)[i]?, (List.permutations' t)[j]? with
  | some l, some m => a039986_S.testBit (a039986_val l) && a039986_S.testBit (a039986_val m) &&
      a039986_val l != a039986_val m
  | _, _ => false

/-- Every prime arrangement is listed or has a leading zero. -/
def a039986_allOK (t : List ℕ) : Bool :=
  (List.permutations' t).all (fun l => !a039986_S.testBit (a039986_val l) ||
    decide (a039986_val l ∈ a039986_knownL) || decide (a039986_val l < 10 ^ (t.length - 1)))

def a039986_good (c : List ℕ) (i j : ℕ) : Bool :=
  decide ((a039986_canon c).dedup.length < 4) || decide ((a039986_canon c).sum % 3 = 0) ||
    !((a039986_canon c).any (fun d => d == 1 || d == 3 || d == 7 || d == 9)) ||
    a039986_pair (a039986_canon c) i j || a039986_allOK (a039986_canon c)

def a039986_walk : List (List ℕ) → List (ℕ × ℕ) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | v :: vs, (i, j) :: ds => a039986_good v i j && a039986_walk vs ds

theorem a039986_walk_sound : ∀ (V : List (List ℕ)) (D : List (ℕ × ℕ)), a039986_walk V D = true →
    ∀ v ∈ V, ∃ i j, a039986_good v i j = true := by
  intro V
  induction V with
  | nil => intro _ _ v hv; simp at hv
  | cons v vs ih =>
    intro D h w hw
    cases D with
    | nil => simp [a039986_walk] at h
    | cons d ds =>
      obtain ⟨i, j⟩ := d
      simp only [a039986_walk, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨i, j, h.1⟩
      · exact ih ds h.2 w hw

/-! ### Soundness for a prime `p` -/

theorem a039986_small (p : ℕ) (h4 : 4 ≤ (Nat.digits 10 p).toFinset.card)
    (h : p = 2 ∨ p = 3 ∨ p = 5) : False := by
  rcases h with rfl | rfl | rfl <;> norm_num at h4

theorem a039986_key (p : ℕ) (hp6 : p < 10 ^ 6) (hin : InA039986 p)
    (h4 : 4 ≤ (Nat.digits 10 p).toFinset.card) (i j : ℕ)
    (hg : a039986_good (a039986_cv (Nat.digits 10 p)) i j = true) : p ∈ knownFourDistinct := by
  obtain ⟨hprime, hall⟩ := hin
  have hd10 : ∀ x ∈ Nat.digits 10 p, x < 10 := fun x hx => Nat.digits_lt_base (by norm_num) hx
  set t := a039986_canon (a039986_cv (Nat.digits 10 p)) with ht
  have hperm : (Nat.digits 10 p).Perm t := a039986_perm_canon _ hd10
  have hpS : a039986_S.testBit p = true :=
    (a039986_S_spec p).mpr ⟨by norm_num at hp6; omega, hprime⟩
  -- a prime rearrangement `l` of the digits forces `val l = p`
  have hrearr : ∀ l, l.Perm t → a039986_S.testBit (a039986_val l) = true → a039986_val l = p := by
    intro l hl hb
    by_contra hne
    have := hall l (hl.trans hperm.symm)
    simp only at this
    rw [← a039986_val_eq] at this
    exact (this hne).2 ((a039986_S_spec _).mp hb).2
  simp only [a039986_good, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.any_eq_false] at hg
  rcases hg with (((h1 | h2) | h3) | h5) | h6
  · -- fewer than four distinct digits
    have h1' : t.dedup.length < 4 := h1
    rw [List.toFinset_eq_of_perm _ _ hperm, List.card_toFinset] at h4
    omega
  · -- digit sum divisible by 3
    have h3 : 3 ∣ p := by
      rw [Nat.three_dvd_iff, hperm.sum_eq]
      exact Nat.dvd_of_mod_eq_zero h2
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hprime).mp h3
    exact (a039986_small p h4 (Or.inr (Or.inl this.symm))).elim
  · -- no digit 1, 3, 7 or 9: the last digit makes `p` even or a multiple of 5
    have hp0 : p ≠ 0 := hprime.ne_zero
    have hmem : p % 10 ∈ t := by
      apply hperm.subset
      rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hp0)]
      exact List.mem_cons_self ..
    have hlast := h3 _ hmem
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hlast
    have : 2 ∣ p ∨ 5 ∣ p := by omega
    rcases this with h | h
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp h
      exact (a039986_small p h4 (Or.inl this.symm)).elim
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hprime).mp h
      exact (a039986_small p h4 (Or.inr (Or.inr this.symm))).elim
  · -- two arrangements with different prime values
    unfold a039986_pair at h5
    split at h5
    · rename_i l m hl hm
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h5
      obtain ⟨⟨hbl, hbm⟩, hne⟩ := h5
      have hl' := List.mem_permutations'.mp (List.mem_of_getElem? hl)
      have hm' := List.mem_permutations'.mp (List.mem_of_getElem? hm)
      exact (hne ((hrearr l hl' hbl).trans (hrearr m hm' hbm).symm)).elim
    · exact (Bool.false_ne_true h5).elim
  · -- every prime arrangement is listed or has a leading zero
    unfold a039986_allOK at h6
    rw [List.all_eq_true] at h6
    have := h6 (Nat.digits 10 p) (List.mem_permutations'.mpr hperm)
    rw [a039986_val_eq, Nat.ofDigits_digits, hpS] at this
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with hk | hlt
    · exact a039986_knownL_sub p hk
    · exfalso
      rw [← hperm.length_eq] at hlt
      have hb := Nat.base_pow_length_digits_le 10 p (by norm_num) hprime.ne_zero
      have hl1 : 1 ≤ (Nat.digits 10 p).length := by
        rw [Nat.digits_def' (by norm_num) hprime.pos]; simp
      have : 10 ^ (Nat.digits 10 p).length = 10 * 10 ^ ((Nat.digits 10 p).length - 1) := by
        rw [← pow_succ']; congr 1; omega
      omega

/-! ### The chunks -/

set_option maxRecDepth 100000 in
def a039986_D0_0 : List (ℕ × ℕ) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 41), (2, 3), (0, 0), (91, 94), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 12), (4, 28), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (22, 23), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (23, 28), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (9, 77), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 2), (3, 22), (3, 31), (0, 0), (4, 84), (1, 3), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 3), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (19, 23), (28, 32), (40, 41), (0, 0), (0, 0), (0, 0), (0, 0), (517, 519), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (7, 9), (11, 12), (10, 13), (6, 11), (9, 11), (0, 0), (0, 0), (11, 46), (15, 16), (0, 0), (0, 0), (7, 8), (0, 0), (8, 11), (8, 17), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (88, 96), (157, 158), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (28, 37), (38, 39), (41, 51), (0, 0), (50, 53), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (537, 539), (0, 0), (0, 0), (0, 0), (161, 230), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (8, 18), (11, 14), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (16, 23), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (527, 538), (0, 0), (0, 0), (26, 34), (41, 44), (29, 34), (39, 41), (0, 0), (0, 0), (0, 0), (46, 69), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (157, 164), (166, 167), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (557, 651), (0, 0), (0, 0), (171, 231), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 22), (2, 21), (4, 31), (0, 0), (0, 0), (0, 0), (0, 0), (4, 95), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 11), (17, 22), (0, 0), (3, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (87, 88), (157, 163), (0, 0), (518, 527), (0, 0), (0, 0), (6, 7), (12, 14), (10, 20), (5, 6), (7, 11), (9, 13), (0, 0), (0, 0), (17, 20), (0, 0), (0, 0), (0, 0), (9, 12), (10, 11), (13, 22), (0, 0), (14, 17), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (518, 519), (0, 0), (0, 0), (29, 37), (37, 39), (27, 39), (39, 49), (0, 0), (0, 0), (0, 0), (37, 50), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (160, 231), (160, 161), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (27, 39), (46, 50), (0, 0), (88, 89), (157, 158), (0, 0), (0, 0), (0, 0), (0, 0), (5, 7), (9, 11), (10, 11), (0, 0), (0, 0), (0, 0), (6, 8), (11, 14), (8, 9), (0, 0), (6, 9), (7, 13), (6, 9), (8, 9), (0, 0), (0, 0), (0, 0), (11, 14), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (88, 92), (160, 171), (0, 0), (517, 531), (0, 0), (17, 19), (27, 32), (39, 46), (0, 0), (0, 0), (37, 46), (29, 33), (38, 39), (40, 41), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (527, 529), (0, 0), (87, 91), (157, 163), (0, 0), (158, 159), (0, 0), (0, 0), (0, 0), (527, 537), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (86, 88), (169, 170), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (52, 54), (37, 40), (40, 50), (0, 0), (39, 41), (0, 0), (0, 0), (0, 0), (89, 99), (159, 193), (0, 0), (521, 529), (0, 0), (0, 0), (0, 0), (158, 169), (177, 196), (0, 0), (517, 530), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (158, 161), (175, 177), (0, 0), (0, 0), (535, 539), (0, 0), (517, 539), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (8, 18), (21, 23), (0, 0), (9, 10), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (88, 89), (166, 167), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (29, 32), (41, 47), (40, 46), (0, 0), (37, 40), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (577, 580), (0, 0), (0, 0), (0, 0), (160, 178), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (517, 527), (0, 0), (0, 0), (28, 29), (37, 44), (26, 32), (37, 40), (0, 0), (0, 0), (0, 0), (37, 39), (0, 0), (0, 0), (86, 89), (160, 161), (0, 0), (0, 0), (0, 0), (86, 94), (190, 191), (166, 189), (0, 0), (0, 0), (519, 520), (0, 0), (517, 521), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (524, 526), (0, 0), (0, 0), (160, 166), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (531, 533), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (517, 521), (0, 0), (0, 0), (173, 194), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (531, 557), (0, 0), (0, 0), (0, 0), (160, 161), (0, 0), (0, 0), (531, 533), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (3, 5), (0, 0), (1, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (1, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 18), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (8, 12), (20, 26), (0, 6), (0, 0), (88, 92), (12, 72), (0, 0), (0, 0), (0, 0), (0, 0), (7, 10), (7, 8), (0, 12), (0, 0), (0, 0), (0, 0), (9, 11), (0, 8), (7, 14), (0, 0), (5, 7), (7, 10), (9, 14), (13, 16), (0, 0), (0, 0), (0, 0), (8, 9), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 75), (18, 24), (0, 0), (72, 240), (0, 0), (0, 0), (10, 15), (0, 12), (0, 0), (0, 0), (24, 38), (0, 0), (18, 37), (39, 40), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (18, 72), (0, 0), (0, 0), (18, 84), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (17, 21), (20, 49), (0, 12), (0, 0), (0, 0), (0, 0), (0, 0), (6, 18), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 4), (5, 9), (7, 14), (8, 11), (8, 10), (0, 0), (0, 0), (10, 11), (6, 8), (0, 0), (0, 0), (6, 10), (0, 0), (8, 9), (6, 12), (0, 0), (0, 0), (18, 19), (5, 20), (0, 6), (4, 20), (5, 15), (0, 18), (0, 0), (0, 0), (0, 36), (0, 0), (0, 0), (0, 0), (15, 20), (48, 49), (18, 37), (5, 20), (37, 39), (0, 0), (18, 30), (0, 0), (15, 40), (6, 12), (0, 0), (6, 84), (0, 0), (0, 0), (0, 0), (0, 12), (6, 72), (0, 0), (0, 24), (0, 96), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (24, 72), (0, 0), (0, 0), (0, 15), (0, 36), (0, 28), (39, 41), (0, 0), (0, 0), (0, 0), (24, 48), (0, 0), (0, 0), (0, 86), (72, 84), (0, 0), (0, 0), (48, 72), (10, 15), (0, 48), (18, 54), (0, 0), (0, 0), (24, 258), (0, 0), (0, 48), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (18, 72), (0, 0), (0, 0), (0, 18), (0, 0), (0, 0), (0, 0), (0, 0), (18, 84), (24, 360), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (85, 92), (0, 24), (0, 0), (6, 96), (0, 0), (0, 0), (0, 4), (7, 12), (7, 18), (7, 20), (5, 7), (0, 10), (0, 0), (0, 0), (20, 28), (0, 0), (0, 0), (0, 0), (0, 5), (6, 10), (0, 17), (0, 0), (7, 10), (0, 0), (0, 0), (0, 0), (0, 4), (0, 25), (12, 40), (0, 0), (0, 0), (0, 0), (0, 5), (0, 72), (72, 114), (0, 16), (5, 37), (6, 39), (0, 20), (6, 37), (0, 0), (0, 0), (0, 0), (6, 12), (0, 6), (0, 0), (0, 15), (12, 24), (0, 0), (0, 0), (0, 6), (5, 50), (0, 24), (0, 18), (0, 0), (0, 0), (6, 18), (0, 0), (96, 108), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 12), (0, 5), (12, 18), (0, 0), (6, 12), (0, 0), (12, 17), (5, 30), (6, 38), (0, 0), (0, 0), (0, 36), (0, 20), (18, 30), (0, 43), (0, 0), (0, 0), (0, 0), (0, 0), (5, 10), (0, 24), (6, 66), (0, 10), (6, 12), (0, 0), (6, 48), (0, 0), (0, 0), (24, 30), (0, 6), (0, 0), (0, 0), (45, 55), (84, 102), (5, 40), (60, 72), (0, 0), (0, 0), (0, 0), (0, 66), (24, 60), (0, 10), (6, 102), (78, 90), (0, 0), (24, 90), (0, 0), (96, 108), (0, 0), (114, 312), (6, 12), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 15), (0, 54), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 26), (37, 39), (12, 24), (0, 0), (18, 36), (0, 0), (0, 0), (0, 0), (0, 25), (18, 72), (25, 35), (24, 258), (0, 0), (0, 0), (0, 0), (0, 54), (12, 36), (0, 0), (36, 108), (0, 24), (0, 0), (0, 0), (0, 0), (0, 10), (0, 36), (0, 0), (0, 0), (36, 84), (15, 25), (132, 160), (0, 12), (0, 0), (25, 60), (0, 48), (0, 0), (120, 156), (18, 48), (0, 0), (0, 0), (24, 72), (18, 252), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (18, 84), (0, 0), (0, 0), (0, 84), (0, 0), (0, 0), (0, 0), (0, 0), (24, 72), (228, 521), (0, 0), (0, 0), (72, 108), (0, 84), (0, 0), (18, 588), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 16), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (9, 14), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 23), (0, 33), (0, 0), (3, 5), (0, 0), (0, 0), (3, 26), (3, 44), (0, 0), (0, 0), (0, 3), (0, 0), (2, 5), (5, 32), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 63), (0, 0), (0, 0), (4, 62), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 22), (2, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (20, 28), (0, 2), (0, 30), (0, 0), (5, 39), (0, 0), (0, 0), (0, 0), (2, 20), (32, 62), (0, 2), (0, 34), (0, 0), (0, 0), (0, 0), (32, 63), (5, 30), (0, 0), (2, 3), (2, 32), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (92, 95), (3, 90), (0, 0), (0, 0), (0, 62), (0, 0), (0, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 4), (0, 0), (0, 0), (43, 52), (0, 2), (0, 28), (0, 30), (0, 0), (0, 0), (0, 0), (2, 5), (0, 0), (0, 0), (23, 40), (5, 32), (0, 0), (0, 0), (0, 32), (2, 3), (5, 34), (0, 3), (0, 0), (0, 0), (3, 32), (0, 0), (35, 62), (0, 0), (0, 0), (0, 0), (0, 0), (4, 20), (0, 5), (32, 92), (22, 23), (0, 2), (0, 0), (2, 5), (0, 0), (0, 0), (2, 5), (60, 62), (0, 0), (0, 0), (0, 3), (3, 30), (0, 0), (62, 63), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 63), (0, 0), (0, 0), (0, 0), (2, 150), (0, 0), (0, 0), (0, 5), (62, 63), (0, 0), (0, 0), (0, 0), (0, 3), (0, 0), (2, 4), (2, 60), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 14), (0, 0), (0, 0), (4, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 4), (0, 0), (0, 0), (0, 0), (0, 4), (0, 0), (0, 0), (5, 17), (120, 124), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5, 124), (5, 14), (0, 0), (0, 0), (0, 14), (0, 0), (4, 134), (0, 0), (0, 0), (0, 0), (0, 5), (0, 28), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (14, 15), (3, 21), (2, 31), (0, 0), (86, 89), (2, 61), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 16), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (17, 18), (27, 32), (37, 40), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5, 9), (6, 8), (9, 23), (9, 12), (9, 14), (0, 0), (0, 0), (8, 46), (7, 8), (0, 0), (0, 0), (8, 11), (0, 0), (13, 16), (8, 10), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (86, 87), (171, 196), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (26, 53), (38, 41), (50, 52), (0, 0), (49, 52), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (517, 519), (0, 0), (0, 0), (0, 0), (160, 176), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (87, 89), (160, 165), (0, 0), (520, 524), (0, 0), (0, 0), (6, 7), (6, 7), (13, 19), (5, 7), (7, 8), (7, 9), (0, 0), (0, 0), (8, 15), (0, 0), (0, 0), (0, 0), (7, 8), (11, 14), (10, 13), (0, 0), (8, 11), (0, 0), (0, 0), (0, 0), (17, 19), (27, 31), (37, 39), (0, 0), (0, 0), (0, 0), (0, 0), (519, 530), (0, 0), (18, 19), (26, 28), (38, 47), (27, 28), (38, 49), (0, 0), (0, 0), (0, 0), (38, 39), (38, 39), (0, 0), (86, 88), (160, 165), (0, 0), (0, 0), (0, 0), (92, 97), (157, 158), (165, 169), (0, 0), (0, 0), (517, 523), (0, 0), (517, 519), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (87, 88), (157, 159), (0, 0), (517, 521), (0, 0), (0, 0), (26, 27), (40, 51), (0, 0), (0, 0), (38, 40), (0, 0), (38, 39), (41, 51), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (518, 519), (0, 0), (87, 89), (160, 161), (0, 0), (158, 159), (0, 0), (0, 0), (0, 0), (517, 529), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (519, 521), (0, 0), (0, 0), (0, 0), (157, 159), (0, 0), (0, 0), (519, 536), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (17, 22), (26, 28), (37, 53), (0, 0), (0, 0), (160, 165), (0, 0), (0, 0), (0, 0), (0, 0), (10, 19), (9, 16), (9, 13), (0, 0), (0, 0), (0, 0), (6, 8), (9, 11), (7, 8), (0, 0), (11, 16), (7, 8), (6, 14), (17, 22), (0, 0), (0, 0), (0, 0), (9, 11), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (87, 89), (157, 160), (0, 0), (517, 520), (0, 0), (17, 18), (28, 33), (40, 52), (0, 0), (0, 0), (37, 38), (28, 29), (47, 49), (39, 44), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (519, 523), (0, 0), (89, 91), (164, 166), (0, 0), (158, 159), (0, 0), (0, 0), (0, 0), (517, 519), (0, 0), (0, 0), (19, 22), (26, 31), (39, 40), (0, 0), (86, 88), (171, 173), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (26, 27), (40, 46), (37, 40), (28, 31), (37, 47), (0, 0), (41, 51), (0, 0), (88, 93), (157, 158), (0, 0), (520, 527), (0, 0), (0, 0), (0, 0), (158, 161), (159, 166), (0, 0), (517, 521), (0, 0), (0, 0), (0, 0), (0, 0), (87, 97), (164, 167), (0, 0), (0, 0), (0, 0), (93, 94), (159, 164), (157, 160), (0, 0), (0, 0), (519, 523), (0, 0), (521, 523), (0, 0), (0, 0), (0, 0), (0, 0), (523, 526), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (519, 520), (0, 0), (0, 0), (26, 51), (38, 41), (27, 29), (37, 49), (0, 0), (0, 0), (0, 0), (37, 40), (0, 0), (0, 0), (89, 98), (170, 173), (0, 0), (0, 0), (0, 0), (112, 113), (159, 173), (157, 159), (0, 0), (0, 0), (519, 521), (0, 0), (517, 521), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (556, 566), (0, 0), (89, 96), (160, 178), (0, 0), (157, 159), (0, 0), (0, 0), (0, 0), (517, 519), (0, 0), (0, 0), (529, 537), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (517, 519), (0, 0), (0, 0), (0, 0), (157, 158), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (517, 592), (0, 0), (519, 521), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 13), (1, 4), (3, 4), (0, 0), (0, 0), (0, 0), (0, 0), (4, 91), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 6), (4, 6), (2, 8), (6, 7), (8, 19), (0, 0), (0, 0), (6, 8), (2, 7), (0, 0), (0, 0), (3, 5), (0, 0), (1, 13), (8, 9), (0, 0), (0, 0), (1, 3), (1, 22), (1, 3), (1, 2), (3, 4), (1, 3), (0, 0), (0, 0), (1, 2), (0, 0), (0, 0), (0, 0), (1, 3), (40, 44), (34, 40), (2, 3), (4, 39), (0, 0), (4, 34), (0, 0), (2, 4), (2, 63), (2, 4), (62, 92), (0, 0), (0, 0), (0, 0), (2, 61), (3, 5), (0, 0), (5, 91), (1, 4), (0, 0), (0, 0), (0, 0), (3, 13), (1, 21), (4, 37), (0, 0), (0, 0), (0, 0), (1, 43), (5, 35), (5, 31), (1, 2), (1, 3), (32, 34), (1, 2), (1, 31), (0, 0), (0, 0), (0, 0), (37, 40), (32, 33), (0, 0), (42, 43), (2, 5), (0, 0), (0, 0), (3, 5), (2, 4), (2, 4), (1, 32), (0, 0), (1, 3), (3, 31), (0, 0), (3, 31), (62, 64), (0, 0), (0, 0), (0, 0), (1, 81), (2, 61), (93, 153), (2, 89), (1, 63), (0, 0), (91, 94), (0, 0), (0, 0), (2, 3), (5, 62), (0, 0), (0, 0), (5, 91), (4, 5), (0, 0), (302, 305), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 2), (21, 24), (1, 2), (1, 4), (2, 3), (0, 0), (2, 13), (1, 21), (4, 5), (0, 0), (0, 0), (1, 4), (2, 4), (2, 4), (1, 31), (0, 0), (0, 0), (0, 0), (0, 0), (1, 2), (3, 4), (2, 4), (1, 2), (4, 62), (0, 0), (5, 91), (0, 0), (0, 0), (31, 93), (31, 34), (0, 0), (3, 13), (22, 24), (2, 61), (2, 21), (32, 33), (0, 0), (0, 0), (0, 0), (2, 33), (31, 91), (1, 41), (1, 3), (5, 34), (0, 0), (32, 61), (2, 3), (2, 32), (0, 0), (5, 35), (2, 3), (0, 0), (0, 0), (4, 43), (61, 62), (0, 0), (0, 0), (1, 2), (43, 82), (3, 61), (4, 61), (0, 0), (43, 81), (1, 64), (0, 0), (5, 62), (2, 3), (0, 0), (0, 0), (1, 4), (62, 92), (0, 0), (5, 154), (0, 0), (302, 305), (2, 4), (0, 0), (4, 5), (93, 94), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 4), (13, 14), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 12), (5, 17), (1, 2), (0, 0), (1, 2), (0, 0), (0, 0), (0, 0), (1, 2), (1, 3), (1, 3), (3, 15), (0, 0), (0, 0), (0, 0), (2, 4), (2, 4), (0, 0), (1, 2), (3, 5), (0, 0), (0, 0), (0, 0), (2, 11), (14, 22), (0, 0), (0, 0), (2, 26), (1, 3), (1, 3), (1, 2), (0, 0), (1, 3), (2, 4), (0, 0), (4, 13), (2, 4), (0, 0), (0, 0), (4, 5), (2, 22), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 11), (1, 14), (3, 5), (1, 12), (15, 20), (0, 0), (2, 16), (0, 0), (0, 0), (1, 15), (2, 13), (0, 0), (1, 3), (1, 5), (1, 5), (0, 0), (1, 2), (2, 4), (0, 0), (2, 3), (0, 0), (4, 13), (14, 17), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 19), (0, 0), (0, 0), (0, 0), (5, 75), (0, 0), (0, 0), (1, 20), (1, 4), (0, 0), (0, 0), (0, 0), (5, 25), (0, 0), (21, 26), (5, 23), (0, 0), (0, 0), (0, 0), (88, 109), (3, 5), (0, 0), (2, 19), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (6, 14), (17, 130), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (7, 69), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (533, 538), (0, 0), (0, 0), (28, 48), (40, 44), (29, 32), (46, 53), (0, 0), (0, 0), (0, 0), (53, 67), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (157, 159), (159, 171), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (86, 88), (189, 208), (0, 0), (519, 521), (0, 0), (0, 0), (29, 89), (37, 40), (0, 0), (0, 0), (41, 47), (0, 0), (47, 71), (44, 47), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (524, 551), (0, 0), (108, 112), (157, 164), (0, 0), (157, 160), (0, 0), (0, 0), (0, 0), (519, 533), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (517, 524), (0, 0), (0, 0), (0, 0), (160, 171), (0, 0), (0, 0), (517, 520), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (86, 89), (160, 173), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (40, 41), (37, 41), (0, 0), (39, 47), (0, 0), (0, 0), (0, 0), (94, 106), (167, 191), (0, 0), (524, 527), (0, 0), (0, 0), (0, 0), (161, 178), (167, 187), (0, 0), (533, 538), (0, 0), (0, 0), (0, 0), (0, 0), (92, 98), (157, 159), (0, 0), (0, 0), (0, 0), (94, 109), (164, 167), (159, 166), (0, 0), (0, 0), (517, 519), (0, 0), (521, 527), (0, 0), (0, 0), (0, 0), (0, 0), (526, 527), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (521, 524), (0, 0), (0, 0), (164, 167), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (517, 519), (0, 0), (0, 0), (520, 527), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (17, 247), (0, 0), (0, 0), (8, 9), (9, 11), (6, 8), (11, 14), (0, 0), (0, 0), (0, 0), (7, 23), (0, 0), (0, 0), (6, 8), (9, 10), (0, 0), (0, 0), (14, 134), (8, 68), (9, 11), (9, 21), (0, 0), (0, 0), (9, 10), (0, 0), (7, 10), (0, 0), (0, 0), (0, 0), (0, 0), (6, 18), (16, 21), (7, 10), (6, 12), (11, 23), (0, 0), (130, 134), (0, 0), (0, 0), (129, 134), (14, 28), (0, 0), (0, 0), (7, 10), (14, 21), (0, 0), (7, 16), (0, 0), (0, 0), (9, 12), (131, 137), (6, 72), (10, 136), (0, 0), (0, 0), (0, 0), (10, 14), (7, 28), (6, 8), (10, 14), (7, 9), (0, 0), (23, 28), (9, 14), (9, 10), (0, 0), (7, 10), (7, 11), (0, 0), (0, 0), (0, 0), (9, 11), (11, 14), (0, 0), (7, 16), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (10, 16), (9, 17), (0, 0), (0, 0), (7, 14), (0, 0), (7, 11), (0, 0), (0, 0), (0, 0), (9, 14), (10, 11), (0, 0), (0, 0), (0, 0), (10, 28), (9, 16), (0, 0), (11, 14), (7, 9), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (517, 637), (0, 0), (0, 0), (160, 171), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (520, 554), (0, 0), (0, 0), (0, 0), (161, 208), (0, 0), (0, 0), (517, 531), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (161, 173), (160, 161), (0, 0), (0, 0), (520, 554), (0, 0), (538, 554), (0, 0), (0, 0), (0, 0), (0, 0), (538, 637), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (40, 41), (0, 0), (0, 0), (157, 160), (0, 0), (0, 0), (0, 0), (0, 0), (111, 418), (77, 397), (0, 0), (0, 0), (88, 111), (58, 74), (0, 0), (77, 400), (0, 0), (0, 0), (37, 41), (0, 0), (41, 53), (37, 51), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem a039986_D0_0_ok : a039986_walk ((a039986_vecs 8 (6 - 0)).map (fun w => 0 :: 0 :: w)) a039986_D0_0 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a039986_D0_1 : List (ℕ × ℕ) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 1), (3, 31), (0, 0), (0, 0), (0, 0), (0, 0), (3, 93), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 10), (1, 5), (0, 0), (4, 16), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (45, 50), (0, 6), (0, 0), (0, 6), (0, 0), (0, 0), (8, 9), (0, 8), (6, 11), (0, 6), (8, 9), (7, 8), (0, 0), (0, 0), (0, 16), (0, 0), (0, 0), (0, 0), (5, 10), (10, 13), (6, 7), (0, 0), (0, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 240), (0, 0), (0, 0), (15, 25), (24, 37), (28, 53), (18, 37), (0, 0), (0, 0), (0, 0), (0, 12), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (157, 175), (0, 84), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 8), (5, 15), (30, 40), (0, 0), (10, 80), (12, 66), (0, 0), (0, 0), (0, 0), (0, 0), (6, 10), (5, 8), (9, 21), (0, 0), (0, 0), (0, 0), (11, 14), (6, 8), (0, 8), (0, 0), (5, 7), (0, 10), (0, 6), (14, 15), (0, 0), (0, 0), (0, 0), (10, 13), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (8, 16), (5, 20), (0, 6), (0, 20), (0, 30), (0, 0), (4, 16), (0, 5), (0, 36), (0, 0), (0, 0), (0, 30), (27, 29), (24, 36), (0, 12), (0, 0), (0, 0), (0, 0), (0, 0), (5, 10), (78, 84), (0, 66), (0, 5), (6, 12), (0, 0), (0, 6), (0, 0), (0, 0), (12, 528), (0, 108), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (25, 35), (0, 84), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (10, 25), (36, 54), (37, 54), (0, 0), (18, 38), (0, 0), (0, 0), (0, 0), (10, 15), (0, 12), (70, 85), (24, 132), (0, 0), (0, 0), (0, 0), (132, 168), (0, 18), (0, 0), (276, 312), (108, 240), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 24), (18, 24), (0, 0), (0, 0), (0, 228), (0, 0), (24, 84), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (12, 17), (25, 26), (30, 37), (0, 0), (0, 0), (0, 0), (0, 0), (12, 24), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 6), (15, 20), (6, 8), (0, 5), (7, 8), (0, 0), (0, 0), (10, 14), (0, 8), (0, 0), (0, 0), (13, 15), (0, 0), (8, 14), (12, 15), (0, 0), (0, 0), (4, 16), (10, 26), (18, 42), (0, 4), (0, 35), (30, 66), (0, 0), (0, 0), (24, 48), (0, 0), (0, 0), (0, 0), (0, 10), (12, 24), (0, 18), (0, 10), (12, 36), (0, 0), (0, 36), (0, 0), (5, 85), (6, 24), (5, 15), (0, 60), (0, 0), (0, 0), (0, 0), (12, 60), (12, 96), (0, 0), (12, 18), (0, 6), (0, 0), (0, 0), (0, 0), (8, 17), (10, 26), (0, 6), (0, 0), (0, 0), (0, 0), (45, 50), (0, 48), (0, 6), (0, 4), (25, 33), (0, 12), (0, 10), (0, 30), (0, 0), (0, 0), (0, 0), (30, 37), (0, 6), (4, 8), (5, 10), (18, 30), (0, 0), (0, 0), (0, 12), (0, 20), (12, 18), (12, 24), (0, 0), (0, 0), (96, 252), (0, 0), (0, 36), (0, 24), (0, 0), (0, 0), (0, 0), (5, 10), (6, 18), (108, 210), (0, 10), (12, 24), (0, 0), (6, 12), (0, 0), (0, 0), (12, 90), (12, 60), (0, 0), (0, 0), (0, 96), (0, 0), (0, 0), (0, 24), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (10, 35), (54, 120), (0, 0), (36, 288), (0, 0), (0, 0), (0, 15), (36, 37), (0, 0), (0, 0), (0, 37), (0, 0), (18, 24), (18, 24), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (36, 54), (24, 48), (0, 89), (18, 54), (0, 0), (54, 72), (0, 0), (0, 0), (12, 24), (72, 258), (0, 0), (0, 0), (0, 10), (48, 108), (15, 50), (12, 108), (0, 0), (0, 0), (0, 0), (84, 157), (0, 12), (25, 35), (72, 84), (12, 72), (0, 0), (54, 138), (0, 0), (0, 36), (0, 0), (0, 36), (12, 24), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (108, 157), (108, 159), (0, 0), (0, 0), (444, 516), (0, 0), (72, 108), (0, 0), (0, 0), (0, 0), (18, 228), (24, 84), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (45, 88), (0, 1), (0, 0), (12, 18), (0, 0), (0, 0), (2, 3), (1, 2), (3, 6), (0, 1), (0, 1), (3, 5), (0, 0), (0, 0), (10, 12), (0, 0), (0, 0), (0, 0), (3, 4), (1, 10), (18, 23), (0, 0), (4, 5), (0, 0), (0, 0), (0, 0), (0, 1), (4, 20), (0, 1), (0, 0), (0, 0), (0, 0), (15, 21), (12, 31), (0, 2), (8, 14), (1, 4), (2, 24), (0, 1), (0, 4), (0, 0), (0, 0), (0, 0), (3, 5), (3, 5), (0, 0), (42, 44), (0, 3), (0, 0), (0, 0), (2, 3), (0, 2), (18, 66), (60, 64), (0, 0), (0, 0), (0, 1), (0, 0), (2, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 8), (4, 10), (1, 5), (1, 3), (34, 42), (0, 0), (3, 4), (3, 4), (2, 5), (0, 0), (0, 0), (2, 5), (1, 2), (1, 3), (0, 6), (0, 0), (0, 0), (0, 0), (0, 0), (0, 5), (3, 4), (5, 24), (10, 23), (1, 3), (0, 0), (1, 3), (0, 0), (0, 0), (1, 4), (0, 31), (0, 0), (0, 0), (0, 2), (0, 1), (0, 1), (0, 5), (0, 0), (0, 0), (0, 0), (1, 3), (0, 1), (3, 4), (61, 72), (2, 62), (0, 0), (2, 3), (0, 0), (2, 3), (0, 0), (6, 91), (0, 5), (0, 0), (0, 0), (0, 1), (0, 3), (0, 3), (0, 12), (2, 4), (12, 30), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (0, 0), (4, 20), (2, 33), (2, 3), (0, 20), (1, 31), (0, 0), (0, 2), (2, 20), (0, 21), (0, 2), (1, 2), (2, 35), (0, 0), (0, 0), (0, 0), (0, 3), (2, 3), (0, 1), (0, 3), (0, 12), (0, 0), (0, 2), (0, 1), (1, 2), (0, 6), (0, 0), (0, 0), (24, 34), (0, 20), (24, 30), (6, 12), (0, 0), (1, 3), (5, 24), (0, 0), (2, 3), (12, 18), (0, 0), (0, 0), (0, 2), (1, 2), (0, 0), (2, 3), (0, 0), (0, 0), (0, 0), (0, 2), (1, 3), (5, 6), (1, 2), (0, 2), (0, 0), (2, 4), (0, 0), (0, 0), (4, 6), (0, 2), (0, 0), (1, 4), (5, 60), (0, 18), (0, 0), (1, 5), (0, 3), (0, 0), (0, 2), (0, 0), (0, 4), (0, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 5), (0, 0), (0, 0), (3, 13), (3, 17), (1, 2), (1, 4), (0, 0), (0, 0), (0, 0), (1, 2), (0, 0), (0, 0), (0, 15), (3, 19), (0, 0), (0, 0), (1, 5), (3, 11), (4, 12), (0, 5), (0, 0), (0, 0), (1, 3), (0, 0), (1, 3), (0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 5), (0, 2), (2, 13), (1, 2), (0, 0), (4, 5), (0, 0), (0, 0), (1, 14), (1, 3), (0, 0), (0, 0), (1, 4), (0, 4), (0, 0), (0, 5), (0, 0), (0, 0), (0, 3), (12, 15), (1, 4), (4, 12), (0, 0), (0, 0), (0, 0), (0, 4), (1, 2), (4, 13), (2, 14), (3, 14), (0, 0), (0, 2), (0, 2), (2, 12), (0, 0), (2, 5), (12, 14), (0, 0), (0, 0), (0, 0), (20, 21), (1, 14), (0, 0), (2, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 4), (0, 2), (0, 0), (0, 0), (0, 73), (0, 0), (5, 26), (0, 0), (0, 0), (0, 0), (2, 4), (2, 5), (0, 0), (0, 0), (0, 0), (22, 23), (0, 3), (0, 0), (4, 18), (1, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 16), (27, 32), (37, 42), (0, 0), (15, 40), (6, 18), (0, 0), (0, 0), (0, 0), (0, 0), (0, 6), (0, 9), (0, 7), (0, 0), (0, 0), (0, 0), (0, 14), (6, 7), (0, 6), (0, 0), (7, 9), (19, 23), (0, 8), (8, 17), (0, 0), (0, 0), (0, 0), (9, 10), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 10), (12, 18), (5, 40), (24, 36), (0, 0), (0, 16), (10, 15), (36, 46), (0, 0), (0, 0), (6, 36), (0, 5), (30, 36), (0, 12), (0, 0), (0, 0), (0, 0), (0, 0), (15, 45), (18, 72), (24, 72), (5, 10), (0, 12), (0, 0), (12, 72), (0, 0), (0, 0), (114, 318), (6, 108), (0, 0), (0, 0), (0, 20), (5, 10), (0, 24), (0, 8), (5, 15), (48, 72), (0, 0), (0, 0), (12, 24), (0, 0), (0, 0), (0, 0), (5, 15), (6, 39), (12, 24), (0, 15), (0, 37), (0, 0), (6, 24), (0, 16), (20, 25), (42, 48), (10, 20), (18, 24), (0, 0), (0, 0), (0, 0), (30, 36), (0, 48), (0, 0), (0, 24), (12, 24), (0, 0), (78, 114), (0, 0), (10, 50), (84, 96), (0, 0), (0, 0), (6, 12), (0, 10), (0, 84), (0, 72), (0, 0), (0, 80), (24, 60), (0, 0), (0, 6), (6, 12), (0, 0), (0, 0), (0, 18), (96, 300), (0, 0), (0, 0), (0, 0), (0, 4), (5, 10), (12, 18), (0, 0), (0, 0), (0, 0), (5, 40), (12, 24), (42, 54), (8, 12), (5, 15), (18, 36), (0, 27), (12, 38), (0, 0), (0, 0), (0, 0), (18, 30), (0, 6), (0, 12), (10, 15), (18, 30), (0, 0), (0, 0), (0, 6), (0, 30), (24, 36), (48, 60), (0, 0), (15, 20), (6, 36), (0, 0), (0, 18), (24, 30), (0, 0), (0, 0), (0, 0), (15, 20), (54, 90), (0, 36), (15, 20), (0, 18), (0, 0), (6, 18), (0, 0), (0, 0), (12, 18), (6, 30), (0, 0), (10, 15), (12, 24), (6, 54), (0, 0), (6, 12), (0, 18), (0, 0), (0, 87), (6, 12), (0, 50), (0, 6), (0, 0), (0, 0), (0, 0), (12, 78), (12, 60), (50, 80), (12, 24), (12, 60), (0, 0), (0, 60), (0, 90), (24, 72), (0, 0), (0, 6), (0, 78), (0, 0), (0, 0), (0, 0), (0, 102), (18, 24), (0, 0), (12, 108), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 6), (0, 6), (7, 10), (0, 11), (0, 6), (0, 0), (0, 5), (5, 6), (8, 9), (0, 0), (0, 0), (10, 14), (6, 12), (9, 15), (0, 7), (0, 0), (0, 0), (0, 0), (0, 0), (11, 12), (7, 9), (12, 30), (5, 6), (6, 13), (0, 0), (9, 11), (0, 0), (0, 0), (6, 7), (0, 6), (0, 0), (4, 7), (5, 6), (11, 13), (6, 9), (7, 9), (0, 0), (0, 0), (0, 0), (7, 21), (24, 25), (6, 7), (11, 20), (0, 6), (0, 0), (7, 8), (6, 12), (13, 16), (0, 0), (7, 9), (11, 14), (0, 0), (4, 7), (0, 8), (0, 10), (0, 0), (0, 0), (0, 6), (5, 10), (7, 8), (7, 11), (0, 0), (5, 7), (7, 12), (0, 0), (0, 17), (8, 14), (0, 0), (0, 0), (7, 8), (8, 9), (0, 0), (8, 9), (7, 9), (8, 14), (0, 10), (0, 0), (8, 21), (8, 11), (0, 0), (0, 0), (0, 0), (0, 0), (5, 13), (8, 11), (6, 7), (11, 13), (0, 7), (0, 0), (6, 10), (0, 0), (0, 0), (6, 8), (8, 18), (0, 0), (5, 11), (0, 13), (8, 11), (0, 0), (0, 9), (8, 10), (0, 9), (0, 6), (0, 0), (0, 8), (6, 7), (0, 0), (6, 8), (0, 0), (0, 0), (9, 12), (0, 8), (0, 0), (0, 7), (8, 16), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 10), (36, 48), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 10), (36, 37), (18, 50), (0, 0), (12, 36), (0, 0), (0, 0), (0, 0), (0, 50), (48, 54), (15, 25), (12, 18), (0, 0), (0, 0), (0, 0), (12, 72), (0, 18), (0, 0), (0, 84), (0, 18), (0, 0), (0, 0), (0, 0), (25, 35), (12, 24), (0, 0), (0, 0), (36, 84), (25, 50), (54, 108), (18, 36), (0, 0), (35, 50), (48, 54), (0, 0), (18, 54), (0, 24), (0, 0), (0, 0), (0, 12), (24, 36), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 10), (84, 108), (36, 54), (10, 35), (24, 72), (0, 0), (24, 48), (0, 0), (0, 0), (0, 24), (36, 138), (0, 0), (50, 95), (0, 48), (18, 24), (0, 0), (0, 36), (36, 48), (0, 0), (18, 48), (0, 0), (0, 36), (36, 48), (0, 0), (0, 0), (0, 0), (35, 37), (36, 39), (0, 25), (12, 36), (0, 0), (0, 0), (0, 0), (24, 36), (36, 41), (15, 26), (55, 72), (36, 38), (0, 0), (36, 40), (10, 15), (0, 38), (0, 0), (18, 24), (12, 39), (0, 0), (0, 0), (0, 0), (12, 39), (0, 37), (0, 0), (38, 48), (0, 41), (0, 0), (0, 36), (38, 48), (0, 0), (0, 12), (24, 49), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 157), (72, 176), (0, 0), (0, 0), (24, 156), (0, 0), (18, 84), (0, 0), (0, 0), (0, 0), (24, 108), (72, 228), (0, 0), (0, 0), (0, 0), (174, 312), (108, 174), (0, 0), (24, 156), (18, 228), (0, 0), (0, 0), (0, 24), (0, 0), (18, 72), (0, 18), (0, 0), (18, 72), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem a039986_D0_1_ok : a039986_walk ((a039986_vecs 8 (6 - 1)).map (fun w => 0 :: 1 :: w)) a039986_D0_1 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a039986_D0_2 : List (ℕ × ℕ) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 18), (3, 4), (0, 0), (0, 9), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 22), (2, 30), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 20), (5, 63), (37, 62), (0, 0), (0, 37), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (63, 155), (0, 0), (0, 0), (0, 0), (0, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 5), (0, 0), (0, 0), (0, 2), (0, 2), (0, 2), (4, 35), (0, 0), (0, 0), (0, 0), (5, 30), (0, 0), (0, 0), (40, 62), (0, 3), (0, 0), (0, 0), (0, 30), (0, 20), (3, 5), (4, 5), (0, 0), (0, 0), (4, 30), (0, 0), (0, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 63), (0, 0), (0, 0), (2, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 3), (2, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 3), (0, 30), (0, 0), (5, 33), (0, 0), (0, 0), (24, 26), (2, 3), (0, 0), (0, 0), (2, 32), (0, 0), (0, 5), (0, 30), (0, 0), (0, 0), (0, 0), (0, 0), (24, 40), (0, 4), (3, 60), (20, 22), (0, 4), (0, 0), (32, 33), (0, 0), (0, 0), (62, 63), (5, 30), (0, 0), (0, 0), (3, 4), (3, 64), (0, 4), (33, 62), (0, 0), (0, 0), (0, 0), (2, 32), (30, 64), (2, 22), (0, 5), (3, 30), (0, 0), (2, 3), (0, 0), (5, 34), (0, 0), (64, 90), (5, 63), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 3), (5, 63), (0, 0), (0, 0), (4, 60), (0, 0), (3, 60), (0, 0), (0, 0), (0, 0), (2, 5), (4, 62), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (8, 9), (0, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 9), (3, 9), (0, 7), (0, 0), (9, 10), (0, 0), (0, 0), (0, 0), (3, 12), (0, 4), (0, 2), (2, 7), (0, 0), (0, 0), (0, 0), (0, 2), (4, 14), (0, 0), (7, 9), (0, 9), (0, 0), (0, 0), (0, 0), (0, 2), (3, 4), (0, 0), (0, 0), (33, 35), (12, 24), (9, 10), (3, 5), (0, 0), (12, 42), (2, 3), (0, 0), (2, 3), (0, 2), (0, 0), (0, 0), (0, 2), (0, 16), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 9), (4, 11), (0, 2), (0, 2), (14, 30), (0, 0), (2, 3), (0, 0), (0, 0), (2, 34), (2, 5), (0, 0), (0, 3), (2, 9), (4, 9), (0, 0), (4, 10), (11, 14), (0, 0), (5, 11), (0, 0), (3, 5), (2, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 7), (0, 0), (0, 0), (0, 0), (4, 7), (0, 0), (0, 0), (0, 5), (2, 16), (0, 0), (0, 0), (0, 0), (2, 3), (0, 0), (10, 14), (0, 3), (0, 0), (0, 0), (0, 0), (2, 7), (2, 5), (0, 0), (0, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (35, 94), (0, 0), (0, 0), (32, 38), (2, 5), (0, 2), (0, 32), (0, 0), (0, 0), (0, 0), (4, 5), (0, 0), (0, 0), (0, 3), (0, 3), (0, 0), (0, 0), (4, 5), (22, 23), (0, 5), (2, 3), (0, 0), (0, 0), (0, 4), (0, 0), (0, 4), (0, 0), (0, 0), (0, 0), (0, 0), (2, 4), (2, 32), (63, 65), (0, 43), (3, 5), (0, 0), (2, 65), (0, 0), (0, 0), (0, 2), (0, 3), (0, 0), (0, 0), (0, 32), (32, 33), (0, 0), (0, 2), (0, 0), (0, 0), (2, 4), (4, 32), (0, 2), (0, 2), (0, 0), (0, 0), (0, 0), (2, 30), (5, 65), (4, 22), (33, 60), (0, 2), (0, 0), (0, 2), (2, 3), (32, 35), (0, 0), (0, 2), (30, 63), (0, 0), (0, 0), (0, 0), (2, 32), (35, 65), (0, 0), (32, 60), (0, 0), (0, 0), (20, 24), (0, 2), (0, 0), (0, 0), (2, 34), (2, 4), (32, 37), (2, 4), (0, 0), (0, 20), (0, 2), (0, 0), (4, 5), (3, 4), (0, 0), (0, 0), (0, 3), (3, 44), (0, 0), (0, 3), (4, 22), (4, 30), (0, 5), (0, 0), (2, 4), (5, 32), (0, 0), (0, 0), (4, 32), (0, 0), (30, 64), (5, 34), (0, 0), (39, 63), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 3), (0, 0), (0, 0), (2, 5), (0, 0), (0, 0), (0, 0), (0, 0), (3, 60), (0, 2), (0, 0), (0, 0), (3, 4), (0, 2), (0, 0), (2, 3), (0, 0), (0, 0), (3, 90), (0, 0), (0, 5), (0, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 2), (0, 63), (0, 0), (64, 153), (2, 62), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem a039986_D0_2_ok : a039986_walk ((a039986_vecs 8 (6 - 2)).map (fun w => 0 :: 2 :: w)) a039986_D0_2 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a039986_D0_3 : List (ℕ × ℕ) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (16, 21), (0, 0), (0, 0), (4, 17), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (14, 21), (0, 0), (0, 0), (0, 0), (16, 23), (0, 0), (0, 0), (3, 4), (21, 120), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (14, 16), (17, 125), (0, 0), (0, 0), (4, 14), (0, 0), (0, 4), (0, 0), (0, 0), (0, 0), (0, 4), (0, 3), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 16), (0, 0), (0, 0), (5, 40), (0, 0), (0, 0), (0, 0), (0, 0), (5, 14), (0, 37), (0, 0), (0, 0), (0, 4), (14, 17), (0, 0), (0, 5), (0, 0), (0, 0), (14, 16), (0, 0), (0, 5), (14, 40), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (120, 125), (0, 0), (0, 0), (0, 0), (4, 5), (0, 0), (0, 0), (16, 21), (5, 14), (0, 0), (0, 0), (0, 0), (0, 17), (0, 0), (0, 5), (5, 23), (0, 0), (0, 0), (0, 0), (0, 4), (0, 14), (0, 0), (0, 5), (0, 0), (0, 0), (21, 28), (16, 123), (0, 0), (5, 14), (14, 28), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem a039986_D0_3_ok : a039986_walk ((a039986_vecs 8 (6 - 3)).map (fun w => 0 :: 3 :: w)) a039986_D0_3 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a039986_D0_4 : List (ℕ × ℕ) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem a039986_D0_4_ok : a039986_walk ((a039986_vecs 8 (6 - 4)).map (fun w => 0 :: 4 :: w)) a039986_D0_4 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a039986_D0_5 : List (ℕ × ℕ) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem a039986_D0_5_ok : a039986_walk ((a039986_vecs 8 (6 - 5)).map (fun w => 0 :: 5 :: w)) a039986_D0_5 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a039986_D0_6 : List (ℕ × ℕ) := [(0, 0)]

theorem a039986_D0_6_ok : a039986_walk ((a039986_vecs 8 (6 - 6)).map (fun w => 0 :: 6 :: w)) a039986_D0_6 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a039986_D1 : List (ℕ × ℕ) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 3), (3, 91), (0, 0), (3, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (13, 14), (2, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (20, 21), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (17, 18), (34, 36), (38, 47), (0, 0), (86, 87), (158, 161), (0, 0), (0, 0), (0, 0), (0, 0), (6, 7), (6, 9), (8, 9), (0, 0), (0, 0), (0, 0), (6, 9), (7, 8), (10, 11), (0, 0), (6, 9), (9, 10), (12, 13), (7, 8), (0, 0), (0, 0), (0, 0), (11, 14), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (87, 88), (160, 161), (0, 0), (517, 518), (0, 0), (0, 0), (37, 39), (38, 41), (0, 0), (0, 0), (37, 39), (0, 0), (37, 39), (37, 38), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (538, 539), (0, 0), (0, 0), (159, 161), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (18, 19), (29, 32), (40, 41), (0, 0), (0, 0), (0, 0), (0, 0), (518, 525), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (7, 9), (6, 7), (23, 26), (0, 0), (10, 13), (0, 0), (0, 0), (11, 16), (8, 16), (0, 0), (0, 0), (8, 19), (0, 0), (7, 8), (8, 10), (0, 0), (0, 0), (19, 23), (27, 28), (56, 67), (0, 0), (86, 99), (157, 169), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (28, 31), (37, 51), (41, 43), (26, 28), (39, 40), (0, 0), (37, 38), (0, 0), (86, 88), (157, 165), (0, 0), (523, 524), (0, 0), (0, 0), (0, 0), (158, 160), (159, 165), (0, 0), (519, 520), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (517, 519), (0, 0), (0, 0), (26, 38), (53, 59), (28, 37), (38, 39), (0, 0), (0, 0), (0, 0), (41, 52), (0, 0), (0, 0), (96, 99), (158, 172), (0, 0), (0, 0), (0, 0), (0, 0), (157, 160), (158, 169), (0, 0), (0, 0), (519, 520), (0, 0), (517, 519), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (518, 520), (0, 0), (0, 0), (159, 176), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (517, 521), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (88, 89), (157, 160), (0, 0), (517, 532), (0, 0), (0, 0), (7, 22), (8, 11), (13, 15), (0, 0), (6, 7), (14, 15), (0, 0), (0, 0), (8, 14), (0, 0), (0, 0), (0, 0), (6, 8), (13, 19), (10, 11), (0, 0), (7, 8), (0, 0), (0, 0), (0, 0), (0, 0), (29, 33), (37, 38), (0, 0), (0, 0), (0, 0), (0, 0), (524, 527), (0, 0), (18, 19), (28, 34), (37, 44), (29, 32), (38, 47), (0, 0), (0, 0), (0, 0), (40, 49), (38, 39), (0, 0), (88, 91), (157, 159), (0, 0), (0, 0), (0, 0), (87, 88), (159, 165), (159, 166), (0, 0), (0, 0), (520, 529), (0, 0), (524, 527), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (87, 91), (159, 160), (0, 0), (526, 531), (0, 0), (17, 19), (28, 29), (39, 40), (0, 0), (0, 0), (41, 44), (26, 29), (41, 43), (39, 41), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (517, 518), (0, 0), (86, 89), (157, 158), (0, 0), (158, 160), (0, 0), (0, 0), (0, 0), (518, 519), (0, 0), (0, 0), (87, 88), (161, 163), (0, 0), (521, 533), (0, 0), (0, 0), (0, 0), (165, 171), (164, 165), (0, 0), (519, 523), (0, 0), (0, 0), (0, 0), (0, 0), (526, 531), (0, 0), (521, 525), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (88, 96), (159, 160), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (26, 27), (37, 38), (52, 55), (0, 0), (39, 40), (0, 0), (0, 0), (0, 0), (88, 89), (158, 171), (0, 0), (518, 533), (0, 0), (0, 0), (0, 0), (157, 158), (159, 170), (0, 0), (519, 520), (0, 0), (0, 0), (0, 0), (0, 0), (86, 87), (157, 160), (0, 0), (0, 0), (0, 0), (99, 111), (159, 171), (157, 158), (0, 0), (0, 0), (519, 521), (0, 0), (518, 521), (0, 0), (0, 0), (0, 0), (0, 0), (519, 520), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (520, 521), (0, 0), (0, 0), (161, 175), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (518, 536), (0, 0), (0, 0), (521, 535), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 3), (2, 29), (2, 33), (0, 0), (4, 42), (2, 61), (0, 0), (0, 0), (0, 0), (0, 0), (7, 9), (4, 12), (3, 4), (0, 0), (0, 0), (0, 0), (7, 9), (5, 11), (5, 10), (0, 0), (2, 12), (4, 7), (7, 8), (3, 5), (0, 0), (0, 0), (0, 0), (2, 3), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 13), (3, 44), (4, 31), (3, 4), (4, 92), (0, 0), (1, 13), (21, 31), (31, 33), (0, 0), (0, 0), (33, 37), (24, 31), (35, 37), (37, 40), (0, 0), (0, 0), (0, 0), (0, 0), (4, 44), (5, 62), (5, 61), (1, 3), (4, 63), (0, 0), (3, 61), (0, 0), (0, 0), (3, 304), (305, 512), (0, 0), (0, 0), (3, 13), (2, 22), (3, 31), (2, 3), (21, 22), (62, 91), (0, 0), (0, 0), (3, 4), (0, 0), (0, 0), (0, 0), (4, 21), (2, 31), (1, 33), (3, 4), (33, 39), (0, 0), (4, 33), (2, 3), (2, 21), (35, 61), (24, 41), (2, 4), (0, 0), (0, 0), (0, 0), (91, 92), (4, 31), (4, 22), (31, 95), (2, 91), (0, 0), (4, 5), (0, 0), (42, 44), (2, 63), (0, 0), (0, 0), (1, 3), (1, 41), (2, 5), (1, 5), (0, 0), (2, 4), (5, 61), (0, 0), (1, 3), (1, 2), (0, 0), (0, 0), (91, 93), (3, 5), (0, 0), (0, 0), (0, 0), (1, 2), (21, 26), (2, 32), (0, 0), (0, 0), (0, 0), (0, 0), (32, 91), (5, 31), (2, 3), (4, 23), (2, 4), (1, 23), (2, 31), (0, 0), (0, 0), (0, 0), (1, 2), (5, 31), (2, 3), (2, 4), (1, 3), (0, 0), (0, 0), (2, 5), (1, 4), (1, 3), (3, 5), (0, 0), (1, 22), (3, 5), (0, 0), (34, 35), (1, 3), (0, 0), (0, 0), (0, 0), (4, 21), (1, 4), (1, 3), (1, 64), (32, 35), (0, 0), (2, 4), (0, 0), (0, 0), (2, 3), (2, 5), (0, 0), (3, 21), (34, 63), (32, 33), (0, 0), (2, 3), (2, 31), (0, 0), (42, 44), (62, 91), (4, 83), (5, 61), (0, 0), (0, 0), (0, 0), (1, 5), (95, 153), (1, 3), (5, 64), (61, 63), (0, 0), (1, 2), (1, 4), (2, 5), (0, 0), (2, 91), (4, 93), (0, 0), (0, 0), (0, 0), (2, 4), (2, 92), (0, 0), (1, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 4), (4, 5), (0, 0), (2, 13), (0, 0), (0, 0), (1, 4), (3, 5), (0, 0), (0, 0), (4, 13), (0, 0), (4, 14), (4, 14), (0, 0), (0, 0), (0, 0), (0, 0), (12, 13), (14, 15), (16, 20), (1, 12), (1, 2), (0, 0), (4, 13), (0, 0), (0, 0), (16, 20), (4, 20), (0, 0), (0, 0), (3, 4), (1, 14), (1, 14), (4, 5), (0, 0), (0, 0), (0, 0), (2, 3), (3, 15), (2, 13), (1, 15), (3, 5), (0, 0), (1, 5), (0, 0), (13, 14), (0, 0), (2, 4), (2, 4), (0, 0), (0, 0), (2, 4), (1, 16), (0, 0), (0, 0), (15, 16), (4, 12), (2, 3), (1, 3), (0, 0), (1, 2), (1, 14), (0, 0), (3, 13), (4, 17), (0, 0), (0, 0), (1, 2), (20, 26), (0, 0), (1, 14), (0, 0), (5, 13), (14, 22), (0, 0), (4, 5), (3, 15), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (20, 25), (0, 0), (0, 0), (2, 20), (0, 0), (0, 0), (0, 0), (0, 0), (3, 25), (1, 5), (0, 0), (0, 0), (3, 19), (2, 4), (0, 0), (2, 4), (0, 0), (0, 0), (1, 20), (0, 0), (19, 23), (1, 3), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (17, 19), (29, 31), (38, 40), (0, 0), (0, 0), (0, 0), (0, 0), (527, 529), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (7, 10), (6, 74), (8, 14), (13, 14), (9, 14), (0, 0), (0, 0), (11, 12), (7, 13), (0, 0), (0, 0), (9, 26), (0, 0), (10, 20), (8, 14), (0, 0), (0, 0), (18, 21), (29, 39), (37, 43), (0, 0), (86, 87), (167, 171), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (27, 28), (37, 40), (40, 44), (26, 28), (45, 46), (0, 0), (40, 47), (0, 0), (87, 94), (157, 158), (0, 0), (518, 521), (0, 0), (0, 0), (0, 0), (161, 163), (165, 166), (0, 0), (521, 529), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (28, 37), (39, 40), (0, 0), (0, 0), (0, 0), (0, 0), (525, 527), (0, 0), (0, 0), (27, 28), (41, 47), (27, 28), (38, 40), (0, 0), (0, 0), (0, 0), (38, 44), (39, 40), (0, 0), (87, 89), (163, 165), (0, 0), (0, 0), (0, 0), (87, 88), (159, 161), (165, 166), (0, 0), (0, 0), (518, 519), (0, 0), (517, 520), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (519, 527), (0, 0), (86, 88), (159, 161), (0, 0), (161, 169), (0, 0), (0, 0), (0, 0), (523, 526), (0, 0), (0, 0), (517, 518), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (88, 89), (161, 165), (0, 0), (518, 525), (0, 0), (0, 0), (26, 33), (38, 46), (0, 0), (0, 0), (39, 41), (27, 32), (40, 43), (40, 41), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (518, 523), (0, 0), (88, 89), (157, 158), (0, 0), (160, 163), (0, 0), (0, 0), (0, 0), (523, 524), (0, 0), (0, 0), (96, 98), (157, 161), (0, 0), (521, 523), (0, 0), (0, 0), (0, 0), (159, 161), (157, 158), (0, 0), (517, 518), (0, 0), (0, 0), (0, 0), (0, 0), (517, 520), (0, 0), (517, 519), (0, 0), (0, 0), (0, 0), (87, 88), (158, 164), (0, 0), (0, 0), (0, 0), (86, 87), (161, 177), (163, 164), (0, 0), (0, 0), (518, 524), (0, 0), (520, 523), (0, 0), (0, 0), (0, 0), (0, 0), (526, 530), (0, 0), (0, 0), (0, 0), (517, 518), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5, 9), (7, 9), (8, 9), (7, 9), (8, 12), (11, 20), (0, 0), (0, 0), (7, 9), (0, 0), (0, 0), (0, 0), (12, 13), (8, 10), (7, 9), (7, 9), (7, 8), (0, 0), (10, 11), (5, 10), (9, 13), (11, 13), (9, 13), (8, 10), (0, 0), (0, 0), (0, 0), (7, 8), (17, 20), (8, 11), (13, 14), (9, 16), (0, 0), (7, 8), (6, 7), (6, 8), (8, 9), (0, 0), (0, 0), (8, 10), (9, 11), (11, 21), (10, 11), (0, 0), (6, 12), (8, 9), (0, 0), (7, 10), (11, 23), (0, 0), (0, 0), (7, 10), (7, 13), (0, 0), (10, 14), (0, 0), (0, 0), (0, 0), (9, 14), (9, 13), (9, 11), (6, 8), (9, 11), (0, 0), (8, 13), (0, 0), (0, 0), (7, 9), (9, 11), (0, 0), (8, 18), (7, 9), (15, 17), (0, 0), (8, 11), (13, 17), (6, 8), (14, 19), (0, 0), (7, 9), (13, 16), (0, 0), (10, 22), (0, 0), (9, 12), (7, 9), (6, 7), (11, 16), (0, 0), (0, 0), (0, 0), (9, 11), (8, 11), (9, 11), (11, 13), (9, 11), (0, 0), (7, 10), (9, 14), (8, 15), (0, 0), (8, 11), (7, 10), (0, 0), (0, 0), (0, 0), (28, 29), (7, 9), (0, 0), (7, 10), (7, 10), (0, 0), (9, 10), (8, 10), (0, 0), (19, 22), (11, 14), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (518, 520), (0, 0), (0, 0), (28, 29), (49, 53), (26, 37), (41, 51), (0, 0), (0, 0), (0, 0), (53, 85), (0, 0), (0, 0), (89, 96), (159, 160), (0, 0), (0, 0), (0, 0), (86, 98), (170, 173), (157, 171), (0, 0), (0, 0), (518, 536), (0, 0), (519, 529), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (519, 521), (0, 0), (87, 88), (157, 159), (0, 0), (157, 161), (0, 0), (0, 0), (0, 0), (517, 519), (0, 0), (0, 0), (518, 521), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (86, 89), (159, 161), (0, 0), (517, 521), (0, 0), (0, 0), (0, 0), (171, 193), (159, 179), (0, 0), (519, 529), (0, 0), (0, 0), (0, 0), (0, 0), (532, 535), (0, 0), (517, 518), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (517, 518), (0, 0), (0, 0), (0, 0), (0, 0), (26, 37), (38, 41), (0, 0), (0, 0), (39, 41), (28, 52), (40, 52), (37, 38), (0, 0), (28, 36), (41, 49), (0, 0), (50, 52), (37, 40), (0, 0), (0, 0), (40, 41), (37, 38), (0, 0), (56, 59), (27, 36), (39, 50), (37, 39), (0, 0), (39, 40), (38, 49), (0, 0), (0, 0), (37, 40), (0, 0), (38, 40), (50, 53), (0, 0), (37, 38), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (537, 539), (0, 0), (0, 0), (158, 160), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (519, 520), (0, 0), (0, 0), (535, 536), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (517, 518), (0, 0), (521, 590), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (159, 161), (158, 161), (0, 0), (161, 178), (157, 160), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 2), (3, 5), (0, 0), (4, 93), (0, 0), (0, 0), (3, 9), (3, 7), (4, 5), (6, 10), (4, 7), (2, 5), (0, 0), (0, 0), (3, 11), (0, 0), (0, 0), (0, 0), (1, 2), (4, 9), (1, 4), (0, 0), (5, 7), (0, 0), (0, 0), (0, 0), (1, 14), (28, 29), (3, 5), (0, 0), (0, 0), (0, 0), (4, 23), (2, 4), (2, 3), (3, 13), (27, 28), (3, 4), (3, 4), (2, 32), (0, 0), (0, 0), (0, 0), (1, 35), (3, 5), (0, 0), (1, 4), (1, 5), (0, 0), (0, 0), (3, 5), (41, 42), (1, 62), (64, 92), (0, 0), (0, 0), (5, 92), (0, 0), (4, 91), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 13), (4, 21), (3, 31), (22, 24), (1, 2), (0, 0), (3, 13), (1, 21), (35, 44), (0, 0), (0, 0), (3, 4), (23, 27), (31, 32), (5, 31), (0, 0), (0, 0), (0, 0), (0, 0), (1, 3), (31, 35), (4, 5), (24, 41), (1, 4), (0, 0), (31, 34), (0, 0), (0, 0), (2, 32), (1, 5), (0, 0), (0, 0), (4, 42), (2, 5), (44, 83), (61, 62), (0, 0), (0, 0), (0, 0), (65, 92), (3, 5), (4, 41), (62, 64), (91, 92), (0, 0), (1, 2), (0, 0), (1, 2), (0, 0), (526, 529), (4, 5), (0, 0), (0, 0), (2, 3), (1, 2), (31, 43), (0, 0), (2, 3), (3, 34), (0, 0), (0, 0), (34, 93), (0, 0), (0, 0), (0, 0), (2, 4), (4, 31), (1, 5), (2, 4), (34, 37), (0, 0), (2, 3), (3, 15), (1, 3), (65, 91), (4, 22), (3, 5), (0, 0), (0, 0), (0, 0), (2, 3), (1, 3), (2, 21), (1, 2), (3, 35), (0, 0), (2, 32), (3, 14), (1, 44), (4, 31), (0, 0), (0, 0), (2, 3), (1, 2), (61, 91), (5, 62), (0, 0), (24, 42), (1, 4), (0, 0), (2, 5), (5, 64), (0, 0), (0, 0), (1, 34), (1, 5), (0, 0), (2, 3), (0, 0), (0, 0), (0, 0), (1, 43), (4, 61), (4, 63), (42, 81), (1, 2), (0, 0), (61, 94), (0, 0), (0, 0), (3, 5), (2, 5), (0, 0), (1, 3), (5, 65), (2, 62), (0, 0), (62, 92), (3, 5), (0, 0), (4, 5), (0, 0), (4, 5), (1, 4), (0, 0), (0, 0), (0, 0), (5, 6), (3, 4), (19, 22), (0, 0), (0, 0), (0, 0), (1, 3), (3, 10), (7, 9), (5, 6), (1, 3), (4, 7), (4, 6), (3, 4), (0, 0), (0, 0), (0, 0), (1, 3), (2, 5), (1, 3), (3, 4), (1, 3), (0, 0), (0, 0), (2, 8), (2, 6), (1, 7), (1, 5), (0, 0), (1, 3), (8, 10), (0, 0), (1, 4), (1, 2), (0, 0), (0, 0), (0, 0), (6, 8), (1, 8), (1, 3), (7, 11), (10, 14), (0, 0), (11, 13), (0, 0), (0, 0), (1, 5), (2, 3), (0, 0), (4, 6), (3, 5), (2, 4), (0, 0), (1, 4), (1, 3), (3, 6), (4, 9), (5, 8), (4, 12), (1, 3), (0, 0), (0, 0), (0, 0), (1, 3), (4, 5), (1, 7), (4, 5), (1, 7), (0, 0), (5, 10), (4, 7), (7, 10), (0, 0), (1, 5), (1, 9), (0, 0), (0, 0), (0, 0), (5, 8), (1, 11), (0, 0), (2, 8), (3, 4), (0, 0), (6, 8), (3, 4), (0, 0), (0, 0), (3, 8), (4, 7), (2, 4), (11, 13), (0, 0), (2, 3), (1, 2), (0, 0), (2, 8), (1, 2), (0, 0), (0, 0), (2, 3), (2, 9), (0, 0), (5, 7), (6, 7), (1, 2), (1, 3), (0, 0), (1, 2), (5, 17), (0, 0), (0, 0), (1, 13), (0, 0), (1, 4), (5, 8), (0, 0), (4, 5), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 13), (3, 21), (1, 31), (4, 42), (2, 4), (0, 0), (15, 18), (2, 4), (1, 2), (0, 0), (0, 0), (4, 5), (1, 21), (2, 3), (5, 32), (0, 0), (0, 0), (0, 0), (0, 0), (1, 3), (3, 5), (2, 32), (3, 4), (33, 63), (0, 0), (1, 5), (0, 0), (0, 0), (32, 34), (2, 3), (0, 0), (2, 3), (2, 4), (4, 32), (1, 2), (4, 35), (0, 0), (0, 0), (0, 0), (1, 34), (5, 61), (3, 4), (1, 3), (1, 4), (0, 0), (1, 3), (1, 2), (33, 61), (0, 0), (3, 4), (2, 5), (0, 0), (1, 2), (1, 4), (34, 35), (0, 0), (0, 0), (1, 3), (1, 2), (3, 35), (5, 32), (0, 0), (4, 21), (2, 4), (0, 0), (2, 5), (31, 33), (0, 0), (0, 0), (4, 34), (4, 62), (0, 0), (31, 33), (1, 2), (3, 5), (1, 5), (0, 0), (1, 3), (2, 5), (0, 0), (0, 0), (0, 0), (0, 0), (21, 22), (3, 4), (5, 32), (3, 4), (4, 32), (0, 0), (2, 4), (0, 0), (0, 0), (32, 38), (1, 3), (0, 0), (1, 3), (33, 35), (31, 32), (0, 0), (39, 41), (4, 31), (1, 23), (5, 31), (0, 0), (3, 4), (2, 33), (0, 0), (4, 32), (0, 0), (0, 0), (1, 35), (3, 4), (0, 0), (34, 35), (1, 5), (0, 0), (0, 0), (4, 41), (2, 63), (2, 3), (2, 4), (0, 0), (0, 0), (0, 0), (4, 5), (61, 62), (1, 4), (5, 91), (61, 95), (0, 0), (2, 5), (1, 2), (3, 64), (0, 0), (1, 61), (4, 64), (0, 0), (0, 0), (0, 0), (2, 5), (1, 62), (0, 0), (2, 4), (1, 3), (4, 41), (2, 61), (5, 61), (0, 0), (64, 91), (62, 64), (0, 0), (1, 61), (0, 0), (2, 5), (0, 0), (3, 5), (4, 94), (0, 0), (3, 4), (4, 93), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 2), (15, 17), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 11), (1, 3), (1, 14), (0, 0), (5, 17), (0, 0), (0, 0), (0, 0), (14, 62), (2, 4), (2, 3), (1, 13), (0, 0), (0, 0), (0, 0), (2, 14), (3, 5), (0, 0), (2, 13), (1, 2), (0, 0), (0, 0), (0, 0), (1, 3), (3, 15), (0, 0), (0, 0), (15, 121), (2, 14), (2, 5), (2, 4), (0, 0), (1, 2), (1, 15), (0, 0), (3, 5), (2, 19), (0, 0), (0, 0), (14, 19), (5, 15), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 11), (5, 20), (2, 5), (1, 4), (13, 16), (0, 0), (13, 17), (0, 0), (0, 0), (2, 19), (2, 3), (0, 0), (1, 2), (2, 20), (5, 13), (0, 0), (2, 4), (2, 4), (0, 0), (14, 20), (0, 0), (5, 13), (1, 3), (0, 0), (0, 0), (0, 0), (4, 16), (2, 14), (1, 4), (13, 15), (0, 0), (0, 0), (0, 0), (15, 27), (3, 13), (4, 12), (15, 20), (3, 5), (0, 0), (4, 15), (1, 3), (5, 17), (0, 0), (3, 13), (20, 28), (0, 0), (0, 0), (0, 0), (17, 20), (5, 14), (0, 0), (4, 5), (2, 3), (0, 0), (4, 17), (1, 3), (0, 0), (4, 5), (2, 16), (0, 0), (0, 0), (0, 0), (13, 61), (2, 3), (0, 0), (0, 0), (3, 4), (1, 4), (4, 14), (3, 5), (0, 0), (2, 4), (2, 4), (0, 0), (1, 3), (13, 16), (0, 0), (0, 0), (1, 2), (5, 14), (0, 0), (2, 3), (1, 4), (1, 13), (4, 5), (0, 0), (2, 15), (13, 15), (0, 0), (3, 14), (1, 3), (0, 0), (1, 4), (1, 5), (0, 0), (14, 15), (2, 5), (0, 0), (0, 0), (2, 16), (2, 3), (0, 0), (13, 14), (1, 19), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 20), (0, 0), (0, 0), (3, 4), (0, 0), (0, 0), (0, 0), (0, 0), (4, 5), (22, 77), (0, 0), (0, 0), (1, 3), (4, 27), (0, 0), (5, 19), (0, 0), (0, 0), (2, 5), (0, 0), (1, 2), (1, 19), (0, 0), (0, 0), (0, 0), (0, 0), (3, 27), (3, 111), (0, 0), (1, 19), (22, 28), (0, 0), (0, 0), (5, 22), (1, 19), (0, 0), (3, 4), (3, 19), (0, 0), (4, 19), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem a039986_D1_ok : a039986_walk ((a039986_vecs 9 (6 - 1)).map (1 :: ·)) a039986_D1 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a039986_D2 : List (ℕ × ℕ) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (7, 10), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (67, 70), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (89, 94), (164, 171), (0, 0), (521, 524), (0, 0), (0, 0), (32, 34), (41, 58), (0, 0), (0, 0), (37, 41), (0, 0), (41, 58), (40, 67), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (517, 519), (0, 0), (0, 0), (219, 220), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (86, 94), (178, 189), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (38, 49), (37, 41), (44, 69), (0, 0), (40, 71), (0, 0), (0, 0), (0, 0), (88, 98), (164, 167), (0, 0), (521, 524), (0, 0), (0, 0), (0, 0), (159, 173), (157, 160), (0, 0), (519, 521), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (159, 160), (160, 171), (0, 0), (0, 0), (520, 524), (0, 0), (531, 580), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (519, 533), (0, 0), (0, 0), (26, 28), (46, 53), (28, 52), (37, 41), (0, 0), (0, 0), (0, 0), (39, 40), (0, 0), (0, 0), (0, 0), (157, 164), (0, 0), (0, 0), (0, 0), (86, 94), (173, 189), (157, 171), (0, 0), (0, 0), (517, 519), (0, 0), (524, 527), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (524, 527), (0, 0), (89, 92), (157, 173), (0, 0), (161, 178), (0, 0), (0, 0), (0, 0), (521, 538), (0, 0), (0, 0), (520, 524), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (520, 533), (0, 0), (0, 0), (0, 0), (161, 167), (0, 0), (0, 0), (517, 524), (0, 0), (0, 0), (0, 0), (0, 0), (517, 521), (0, 0), (517, 526), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (8, 9), (10, 17), (0, 0), (9, 28), (0, 0), (0, 0), (6, 8), (21, 28), (0, 0), (0, 0), (9, 21), (0, 0), (10, 16), (7, 9), (0, 0), (0, 0), (0, 0), (0, 0), (8, 18), (10, 21), (9, 10), (6, 9), (9, 14), (0, 0), (7, 130), (0, 0), (0, 0), (7, 14), (10, 11), (0, 0), (0, 0), (6, 12), (9, 14), (14, 18), (7, 9), (0, 0), (0, 0), (0, 0), (28, 130), (9, 14), (6, 14), (14, 17), (7, 10), (0, 0), (9, 10), (0, 0), (16, 21), (0, 0), (11, 16), (7, 10), (0, 0), (0, 0), (8, 9), (14, 16), (0, 0), (0, 0), (7, 14), (14, 18), (7, 14), (9, 10), (0, 0), (14, 18), (10, 16), (0, 0), (7, 10), (9, 11), (0, 0), (0, 0), (9, 10), (7, 10), (0, 0), (7, 23), (0, 0), (7, 9), (16, 28), (0, 0), (11, 14), (10, 11), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (23, 28), (0, 0), (0, 0), (7, 9), (0, 0), (0, 0), (0, 0), (0, 0), (7, 16), (11, 16), (0, 0), (0, 0), (23, 28), (9, 11), (0, 0), (17, 67), (0, 0), (0, 0), (7, 10), (0, 0), (9, 10), (9, 11), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (86, 88), (178, 191), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (26, 28), (41, 44), (44, 67), (0, 0), (44, 67), (0, 0), (0, 0), (0, 0), (88, 92), (157, 166), (0, 0), (517, 521), (0, 0), (0, 0), (0, 0), (166, 167), (157, 160), (0, 0), (524, 526), (0, 0), (0, 0), (0, 0), (0, 0), (86, 89), (157, 160), (0, 0), (0, 0), (0, 0), (88, 108), (159, 160), (159, 164), (0, 0), (0, 0), (527, 531), (0, 0), (527, 533), (0, 0), (0, 0), (0, 0), (0, 0), (521, 524), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (533, 538), (0, 0), (94, 106), (160, 161), (0, 0), (166, 167), (0, 0), (0, 0), (0, 0), (524, 533), (0, 0), (0, 0), (520, 549), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (517, 526), (0, 0), (517, 519), (0, 0), (0, 0), (0, 0), (0, 0), (26, 28), (40, 44), (26, 38), (53, 77), (0, 0), (0, 0), (0, 0), (40, 74), (37, 47), (26, 29), (40, 46), (40, 46), (0, 0), (37, 51), (32, 34), (41, 44), (0, 0), (39, 51), (41, 46), (0, 0), (0, 0), (0, 0), (37, 40), (41, 44), (0, 0), (39, 53), (37, 39), (0, 0), (37, 58), (37, 41), (0, 0), (40, 44), (39, 58), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (173, 178), (157, 161), (0, 0), (0, 0), (517, 524), (0, 0), (521, 577), (0, 0), (0, 0), (0, 0), (0, 0), (527, 533), (0, 0), (0, 0), (0, 0), (521, 524), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (159, 161), (0, 0), (160, 164), (173, 220), (0, 0), (166, 167), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (9, 11), (0, 0), (0, 0), (6, 12), (7, 16), (8, 12), (14, 16), (0, 0), (0, 0), (0, 0), (11, 16), (0, 0), (0, 0), (6, 9), (7, 16), (0, 0), (0, 0), (10, 21), (6, 12), (14, 21), (9, 23), (0, 0), (0, 0), (9, 10), (0, 0), (251, 257), (0, 0), (0, 0), (0, 0), (0, 0), (9, 12), (28, 131), (127, 134), (8, 12), (11, 14), (0, 0), (10, 21), (0, 0), (0, 0), (7, 9), (16, 141), (0, 0), (0, 0), (9, 21), (10, 268), (0, 0), (7, 16), (0, 0), (0, 0), (8, 14), (10, 11), (68, 69), (9, 16), (0, 0), (0, 0), (0, 0), (7, 17), (7, 9), (12, 18), (11, 23), (16, 28), (0, 0), (16, 17), (6, 18), (7, 9), (0, 0), (9, 11), (7, 9), (0, 0), (0, 0), (0, 0), (7, 11), (14, 250), (0, 0), (7, 11), (0, 0), (0, 0), (6, 12), (7, 10), (0, 0), (0, 0), (9, 11), (29, 34), (7, 10), (9, 14), (0, 0), (9, 18), (14, 23), (0, 0), (7, 9), (7, 10), (0, 0), (0, 0), (9, 16), (7, 16), (0, 0), (10, 16), (12, 18), (9, 14), (16, 28), (0, 0), (11, 16), (9, 21), (0, 0), (0, 0), (7, 9), (0, 0), (10, 21), (7, 17), (0, 0), (10, 21), (0, 0), (0, 0), (0, 0), (0, 0), (12, 18), (21, 23), (14, 16), (8, 72), (7, 9), (0, 0), (7, 11), (0, 0), (0, 0), (11, 21), (7, 10), (0, 0), (12, 14), (7, 17), (11, 14), (0, 0), (16, 23), (7, 10), (9, 14), (9, 10), (0, 0), (11, 14), (21, 28), (0, 0), (11, 16), (0, 0), (0, 0), (127, 131), (14, 23), (0, 0), (7, 11), (7, 11), (0, 0), (0, 0), (9, 10), (9, 17), (0, 0), (9, 10), (11, 14), (0, 0), (7, 21), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (10, 11), (0, 0), (0, 0), (0, 0), (7, 16), (0, 0), (0, 0), (16, 81), (7, 14), (0, 0), (0, 0), (0, 0), (7, 11), (0, 0), (7, 16), (11, 14), (0, 0), (0, 0), (0, 0), (17, 69), (7, 10), (0, 0), (7, 9), (0, 0), (0, 0), (9, 14), (11, 21), (0, 0), (9, 10), (11, 23), (0, 0), (0, 0), (0, 0), (7, 14), (0, 0), (9, 10), (17, 28), (0, 0), (11, 28), (9, 14), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem a039986_D2_ok : a039986_walk ((a039986_vecs 9 (6 - 2)).map (2 :: ·)) a039986_D2 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a039986_D3 : List (ℕ × ℕ) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (517, 520), (0, 0), (0, 0), (160, 171), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (517, 521), (0, 0), (0, 0), (0, 0), (194, 231), (0, 0), (0, 0), (520, 533), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (161, 173), (160, 171), (0, 0), (0, 0), (517, 653), (0, 0), (517, 520), (0, 0), (0, 0), (0, 0), (0, 0), (538, 557), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (40, 51), (0, 0), (0, 0), (41, 53), (0, 0), (0, 0), (0, 0), (0, 0), (53, 111), (40, 41), (0, 0), (0, 0), (41, 77), (74, 88), (0, 0), (41, 74), (0, 0), (0, 0), (37, 53), (0, 0), (40, 88), (51, 74), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (521, 531), (0, 0), (0, 0), (0, 0), (160, 161), (0, 0), (0, 0), (533, 557), (0, 0), (0, 0), (0, 0), (0, 0), (521, 531), (0, 0), (533, 637), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (531, 568), (0, 0), (0, 0), (0, 0), (0, 0), (161, 173), (161, 231), (0, 0), (157, 161), (197, 208), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (41, 51), (53, 77), (0, 0), (0, 0), (41, 58), (0, 0), (40, 41), (0, 0), (0, 0), (0, 0), (58, 77), (53, 77), (0, 0), (0, 0), (0, 0), (37, 53), (413, 418), (0, 0), (40, 51), (40, 41), (0, 0), (0, 0), (41, 77), (0, 0), (171, 178), (58, 111), (0, 0), (40, 74), (0, 0), (0, 0), (0, 0), (77, 111), (51, 53), (0, 0), (40, 77), (37, 58), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem a039986_D3_ok : a039986_walk ((a039986_vecs 9 (6 - 3)).map (3 :: ·)) a039986_D3 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a039986_D4 : List (ℕ × ℕ) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem a039986_D4_ok : a039986_walk ((a039986_vecs 9 (6 - 4)).map (4 :: ·)) a039986_D4 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a039986_D5 : List (ℕ × ℕ) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

theorem a039986_D5_ok : a039986_walk ((a039986_vecs 9 (6 - 5)).map (5 :: ·)) a039986_D5 = true := by decide +kernel

set_option maxRecDepth 100000 in
def a039986_D6 : List (ℕ × ℕ) := [(0, 0)]

theorem a039986_D6_ok : a039986_walk ((a039986_vecs 9 (6 - 6)).map (6 :: ·)) a039986_D6 = true := by decide +kernel

theorem a039986_all_good : ∀ v ∈ a039986_vecs 10 6, ∃ i j, a039986_good v i j = true := by
  intro v hv
  change v ∈ a039986_vecs (9 + 1) 6 at hv
  rw [a039986_vecs_succ 9 6] at hv
  simp only [List.mem_flatMap, List.mem_range] at hv
  obtain ⟨a, ha, hv⟩ := hv
  interval_cases a
  · rw [List.mem_map] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    change w ∈ a039986_vecs (8 + 1) 6 at hw
    rw [a039986_vecs_succ 8 6] at hw
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hw
    obtain ⟨b, hb, u, hu, rfl⟩ := hw
    interval_cases b
    · exact a039986_walk_sound _ _ a039986_D0_0_ok _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
    · exact a039986_walk_sound _ _ a039986_D0_1_ok _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
    · exact a039986_walk_sound _ _ a039986_D0_2_ok _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
    · exact a039986_walk_sound _ _ a039986_D0_3_ok _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
    · exact a039986_walk_sound _ _ a039986_D0_4_ok _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
    · exact a039986_walk_sound _ _ a039986_D0_5_ok _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
    · exact a039986_walk_sound _ _ a039986_D0_6_ok _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
  · exact a039986_walk_sound _ _ a039986_D1_ok v hv
  · exact a039986_walk_sound _ _ a039986_D2_ok v hv
  · exact a039986_walk_sound _ _ a039986_D3_ok v hv
  · exact a039986_walk_sound _ _ a039986_D4_ok v hv
  · exact a039986_walk_sound _ _ a039986_D5_ok v hv
  · exact a039986_walk_sound _ _ a039986_D6_ok v hv


theorem OMA.solution : OMA.R_oeis_a039986_R1.H1 := by
  intro p hp hin h4
  have hd10 : ∀ x ∈ Nat.digits 10 p, x < 10 := fun x hx => Nat.digits_lt_base (by norm_num) hx
  have hlen : (Nat.digits 10 p).length ≤ 6 := (Nat.digits_length_le_iff (by norm_num) p).mpr hp
  have hc : a039986_cv (Nat.digits 10 p) ∈ a039986_vecs 10 6 :=
    a039986_mem_vecs 10 6 _ (by simp [a039986_cv]) (by rw [a039986_cv_sum _ hd10]; exact hlen)
  obtain ⟨i, j, hg⟩ := a039986_all_good _ hc
  exact a039986_key p hp hin h4 i j hg
