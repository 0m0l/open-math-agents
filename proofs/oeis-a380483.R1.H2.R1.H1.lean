import OMAReductions.R_oeis_a380483_R1_H2_R1

-- Step oeis-a380483.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a380483.R1.H2.R1
-- Credit: @markgoho
-- The count identity factor_count is the one proved by @parton69 in the reduction file.
-- For each n in 31..512 the table gives a prime p with exactly n-5 three-smooth
-- numbers up to 6p. Small primes are certified by trial division, the others by a
-- Lucas certificate (a primitive root and the prime factors of p-1); the kernel
-- evaluates the whole table.

namespace OMA.Proof_oeis_a380483_R1_H2_R1_H1

open OMA.S_oeis_a380483

theorem factor_count (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) :
    A010846 (6 * p) =
      Nat.count (fun x : ℕ => 0 < x ∧ x.primeFactors ⊆ (6 : ℕ).primeFactors) (6 * p + 1) + 5 := by
  let S := (Finset.range (6 * p + 1)).filter
    (fun x : ℕ => 0 < x ∧ x.primeFactors ⊆ (6 : ℕ).primeFactors)
  let C : Finset ℕ := {1, 2, 3, 4, 6}
  let T := C.image (fun c => p * c)
  have hc : ∀ c ∈ C, 1 ≤ c ∧ c ≤ 6 ∧ c.primeFactors ⊆ (6 : ℕ).primeFactors := by
    intro c h
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have ht : T.card = 5 := by
    rw [Finset.card_image_of_injective _ (mul_right_injective₀ hp.ne_zero)]
    decide
  have hnot : p ∉ (6 : ℕ).primeFactors := by
    intro hm
    have := Nat.le_of_dvd (by decide : 0 < 6) (Nat.dvd_of_mem_primeFactors hm)
    omega
  have hd : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hS hT
    obtain ⟨c, hc', rfl⟩ := Finset.mem_image.mp hT
    apply hnot
    apply (Finset.mem_filter.mp hS).2.2
    exact (Nat.mem_primeFactors).2 ⟨hp, dvd_mul_right p c, Nat.mul_ne_zero hp.ne_zero (by have := (hc c hc').1; omega)⟩
  have hf : (6 * p).primeFactors = insert p (6 : ℕ).primeFactors := by
    rw [Nat.primeFactors_mul (by decide) hp.ne_zero, hp.primeFactors]
    ext q
    simp
  have hS (x : ℕ) : x ∈ S ↔ 0 < x ∧ x ≤ 6 * p ∧ x.primeFactors ⊆ (6 : ℕ).primeFactors := by
    simp only [S, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    tauto
  have he : (Finset.Icc 1 (6 * p)).filter
      (fun x : ℕ => x.primeFactors ⊆ (6 * p).primeFactors) = S ∪ T := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, hf]
    constructor
    · rintro ⟨⟨hx, hxmax⟩, hsub⟩
      by_cases hpx : p ∣ x
      · obtain ⟨c, rfl⟩ := hpx
        have h1 : 1 ≤ c := by
          by_contra! h
          have : c = 0 := by omega
          simp_all
        have h6 : c ≤ 6 := by nlinarith [Nat.mul_pos hp.pos (show 0 < c by omega)]
        have h5 : c ≠ 5 := by
          rintro rfl
          have hmem : 5 ∈ (p * 5).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨by decide, dvd_mul_left 5 p, by positivity⟩
          rcases Finset.mem_insert.mp (hsub hmem) with heq | hm
          · omega
          · exact (by decide +kernel : 5 ∉ (6 : ℕ).primeFactors) hm
        have hC : c ∈ C := by
          interval_cases c <;> first | decide | contradiction
        exact Or.inr (Finset.mem_image_of_mem _ hC)
      · apply Or.inl
        refine (hS x).2 ⟨by omega, hxmax, fun q hq => ?_⟩
        rcases Finset.mem_insert.mp (hsub hq) with rfl | hs
        · exact (hpx (Nat.dvd_of_mem_primeFactors hq)).elim
        · exact hs
    · rintro (hs | hs)
      · obtain ⟨hx, hxmax, hsub⟩ := (hS x).1 hs
        exact ⟨⟨by omega, hxmax⟩, hsub.trans (Finset.subset_insert _ _)⟩
      · obtain ⟨c, hc', rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨h1, h6, hsub⟩ := hc c hc'
        refine ⟨⟨Nat.mul_pos hp.pos h1, by nlinarith⟩, ?_⟩
        rw [Nat.primeFactors_mul hp.ne_zero (by omega), hp.primeFactors]
        intro q hq
        rcases Finset.mem_union.mp hq with hq | hq
        · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hq))
        · exact Finset.mem_insert_of_mem (hsub hq)
  rw [A010846, he, Finset.card_union_of_disjoint hd, ht, Nat.count_eq_card_filter_range]

theorem mem6 (q : ℕ) : q ∈ (6 : ℕ).primeFactors ↔ q = 2 ∨ q = 3 := by
  constructor
  · intro h
    have hp := Nat.prime_of_mem_primeFactors h
    have hd := Nat.dvd_of_mem_primeFactors h
    have hle := Nat.le_of_dvd (by norm_num) hd
    interval_cases q
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hp (by decide)
    · exact absurd hd (by decide)
    · exact absurd hp (by decide)
  · rintro (rfl | rfl)
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, by norm_num, by norm_num⟩
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, by norm_num, by norm_num⟩

theorem smooth_of_pow (i j : ℕ) :
    0 < 2 ^ i * 3 ^ j ∧ (2 ^ i * 3 ^ j).primeFactors ⊆ (6 : ℕ).primeFactors := by
  refine ⟨by positivity, fun q hq => ?_⟩
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  rw [mem6]
  rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h))

theorem pow_of_smooth : ∀ m : ℕ, 0 < m → m.primeFactors ⊆ (6 : ℕ).primeFactors →
    ∃ i j : ℕ, m = 2 ^ i * 3 ^ j := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hpos hsub
    by_cases h1 : m = 1
    · exact ⟨0, 0, by rw [h1]; norm_num⟩
    · obtain ⟨q, hq, hqd⟩ : ∃ q, q.Prime ∧ q ∣ m := ⟨m.minFac, Nat.minFac_prime h1, Nat.minFac_dvd m⟩
      have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqd, by omega⟩
      have h23 := (mem6 q).mp (hsub hqm)
      obtain ⟨c, hc⟩ := hqd
      have hc0 : 0 < c := by
        rcases Nat.eq_zero_or_pos c with h | h
        · rw [h, Nat.mul_zero] at hc
          omega
        · exact h
      have hlt : c < m := by
        rw [hc]
        have := hq.two_le
        nlinarith
      have hcd : c ∣ m := Dvd.intro_left q hc.symm
      obtain ⟨i, j, hij⟩ := ih c hlt hc0
        (fun r hr => hsub (Nat.primeFactors_mono hcd (by omega) hr))
      rcases h23 with h | h
      · exact ⟨i + 1, j, by rw [hc, h, hij]; ring⟩
      · exact ⟨i, j + 1, by rw [hc, h, hij]; ring⟩

theorem exp_le (i j i' j' : ℕ) (h : 2 ^ i * 3 ^ j = 2 ^ i' * 3 ^ j') : i ≤ i' := by
  have hd : 2 ^ i ∣ 2 ^ i' * 3 ^ j' := Dvd.intro (3 ^ j) h
  have hc : Nat.Coprime (2 ^ i) (3 ^ j') := Nat.Coprime.pow i j' (by decide)
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp (hc.dvd_of_dvd_mul_right hd)

theorem exp_inj (i j i' j' : ℕ) (h : 2 ^ i * 3 ^ j = 2 ^ i' * 3 ^ j') : i = i' ∧ j = j' := by
  have hi : i = i' := le_antisymm (exp_le i j i' j' h) (exp_le i' j' i j h.symm)
  subst hi
  have h3 : 3 ^ j = 3 ^ j' := Nat.eq_of_mul_eq_mul_left (by positivity) h
  exact ⟨rfl, Nat.pow_right_injective (by norm_num : 2 ≤ 3) h3⟩

/-- The number of three-smooth numbers up to `x`, for `x < 2 ^ 41`. -/
def cnt (x : ℕ) : ℕ :=
  ∑ i ∈ Finset.range 41, if 2 ^ i ≤ x then Nat.log 3 (x / 2 ^ i) + 1 else 0

def T (x : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range 41).sigma
    (fun i => if 2 ^ i ≤ x then Finset.range (Nat.log 3 (x / 2 ^ i) + 1) else ∅)

theorem card_T (x : ℕ) : (T x).card = cnt x := by
  unfold T cnt
  rw [Finset.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs
  · rw [Finset.card_range]
  · rw [Finset.card_empty]

theorem mem_T (x i j : ℕ) :
    (⟨i, j⟩ : Σ _ : ℕ, ℕ) ∈ T x ↔ i < 41 ∧ 2 ^ i ≤ x ∧ 3 ^ j ≤ x / 2 ^ i := by
  unfold T
  rw [Finset.mem_sigma, Finset.mem_range]
  constructor
  · rintro ⟨hi, hj⟩
    by_cases h : 2 ^ i ≤ x
    · rw [if_pos h, Finset.mem_range, Nat.lt_succ_iff] at hj
      have hne : x / 2 ^ i ≠ 0 := (Nat.div_pos h (by positivity)).ne'
      exact ⟨hi, h, (Nat.le_log_iff_pow_le (by norm_num) hne).mp hj⟩
    · rw [if_neg h] at hj
      exact absurd hj (Finset.notMem_empty _)
  · rintro ⟨hi, h, hj⟩
    refine ⟨hi, ?_⟩
    have hne : x / 2 ^ i ≠ 0 := (Nat.div_pos h (by positivity)).ne'
    rw [if_pos h, Finset.mem_range, Nat.lt_succ_iff]
    exact (Nat.le_log_iff_pow_le (by norm_num) hne).mpr hj

theorem count_eq (x : ℕ) (hx : x < 2199023255552) :
    Nat.count (fun x : ℕ => 0 < x ∧ x.primeFactors ⊆ (6 : ℕ).primeFactors) (x + 1) = cnt x := by
  have h41 : (2199023255552 : ℕ) = 2 ^ 41 := by norm_num
  rw [Nat.count_eq_card_filter_range, ← card_T]
  have himg : (Finset.range (x + 1)).filter
      (fun x : ℕ => 0 < x ∧ x.primeFactors ⊆ (6 : ℕ).primeFactors) =
      (T x).image (fun s => 2 ^ s.1 * 3 ^ s.2) := by
    ext m
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hm, hpos, hsub⟩
      obtain ⟨i, j, rfl⟩ := pow_of_smooth m hpos hsub
      have h2 : 2 ^ i ≤ 2 ^ i * 3 ^ j := Nat.le_mul_of_pos_right _ (by positivity)
      have hix : 2 ^ i ≤ x := by omega
      refine ⟨⟨i, j⟩, (mem_T x i j).mpr ⟨?_, hix, ?_⟩, rfl⟩
      · have : 2 ^ i < 2 ^ 41 := by rw [← h41]; omega
        exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp this
      · rw [Nat.le_div_iff_mul_le (by positivity)]
        rw [Nat.mul_comm]
        omega
    · rintro ⟨⟨i, j⟩, hmem, rfl⟩
      obtain ⟨_, _, hj⟩ := (mem_T x i j).mp hmem
      rw [Nat.le_div_iff_mul_le (by positivity)] at hj
      have hs := smooth_of_pow i j
      refine ⟨?_, hs.1, hs.2⟩
      show 2 ^ i * 3 ^ j < x + 1
      rw [Nat.mul_comm]
      omega
  rw [himg]
  apply Finset.card_image_of_injOn
  rintro ⟨i, j⟩ _ ⟨i', j'⟩ _ h
  obtain ⟨rfl, rfl⟩ := exp_inj i j i' j' h
  rfl

/-- No odd `2 * u + 3` with `t ≤ u < t + 2 ^ k` and square at most `p` divides `p`. -/
def nd (p : ℕ) : ℕ → ℕ → Bool
  | 0, t => decide (p % (2 * t + 3) ≠ 0)
  | k + 1, t => decide (p < (2 * t + 3) * (2 * t + 3)) || (nd p k t && nd p k (t + 2 ^ k))

theorem nd_sound (p : ℕ) : ∀ k t : ℕ, nd p k t = true → ∀ u : ℕ, t ≤ u → u < t + 2 ^ k →
    (2 * u + 3) * (2 * u + 3) ≤ p → ¬ (2 * u + 3) ∣ p := by
  intro k
  induction k with
  | zero =>
    intro t h u h1 h2 _ hd
    rw [pow_zero] at h2
    have hu : u = t := by omega
    subst hu
    unfold nd at h
    exact (of_decide_eq_true h) (Nat.mod_eq_zero_of_dvd hd)
  | succ k ih =>
    intro t h u h1 h2 h3
    unfold nd at h
    rw [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨ha, hb⟩
    · have hlt := of_decide_eq_true h
      have hmono : (2 * t + 3) * (2 * t + 3) ≤ (2 * u + 3) * (2 * u + 3) :=
        Nat.mul_le_mul (by omega) (by omega)
      exact absurd (lt_of_lt_of_le hlt (le_trans hmono h3)) (lt_irrefl _)
    · rw [pow_succ] at h2
      rcases Nat.lt_or_ge u (t + 2 ^ k) with hu | hu
      · exact ih t ha u h1 hu h3
      · exact ih (t + 2 ^ k) hb u hu (by omega) h3

/-- Trial division for numbers below `2 ^ 20`. -/
def sp (q : ℕ) : Bool :=
  decide (2 ≤ q) && decide (q < 1048576) && (decide (q = 2) || (decide (q % 2 = 1) && nd q 9 0))

theorem sp_sound (q : ℕ) (h : sp q = true) : q.Prime := by
  unfold sp at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h2, hlt⟩, hcase⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm2 hms hdvd => ?_⟩
  have hmm : m * m ≤ q := Nat.le_sqrt.mp hms
  rcases hcase with h | ⟨hodd, hnd⟩
  · subst h
    nlinarith
  · by_cases hpar : m % 2 = 0
    · have h2q : 2 ∣ q := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hpar) hdvd
      have := Nat.mod_eq_zero_of_dvd h2q
      omega
    · obtain ⟨u, rfl⟩ : ∃ u, m = 2 * u + 3 := ⟨(m - 3) / 2, by omega⟩
      refine nd_sound q 9 0 hnd u (Nat.zero_le _) ?_ hmm hdvd
      by_contra hc
      have h512 : 512 ≤ u := by
        have : (2 : ℕ) ^ 9 = 512 := by norm_num
        omega
      nlinarith

/-- Modular exponentiation `a ^ e % p` for `e < 2 ^ f`. -/
def pm (a p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % p
  | f + 1, e =>
    if e % 2 = 0 then (pm a p f (e / 2)) ^ 2 % p else (pm a p f (e / 2)) ^ 2 % p * a % p

theorem pm_eq (a p : ℕ) : ∀ f e : ℕ, e < 2 ^ f → pm a p f e = a ^ e % p := by
  intro f
  induction f with
  | zero =>
    intro e he
    rw [pow_zero] at he
    have h0 : e = 0 := by omega
    subst h0
    unfold pm
    rw [pow_zero]
  | succ f ih =>
    intro e he
    have h2 : e / 2 < 2 ^ f := by
      rw [pow_succ] at he
      omega
    unfold pm
    rw [ih (e / 2) h2]
    split_ifs with hpar
    · rw [← Nat.pow_mod, ← pow_mul]
      have he2 : e / 2 * 2 = e := by omega
      rw [he2]
    · rw [← Nat.pow_mod, ← pow_mul, Nat.mod_mul_mod, ← pow_succ]
      have he2 : e / 2 * 2 + 1 = e := by omega
      rw [he2]

/-- Divide `n` by `q` as long as possible (at most `f` times). -/
def dv (q : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | f + 1, n => if n % q = 0 then dv q f (n / q) else n

theorem dv_dvd (r q : ℕ) (hr : r.Prime) (hq : q.Prime) (hne : r ≠ q) :
    ∀ f n : ℕ, r ∣ n → r ∣ dv q f n := by
  intro f
  induction f with
  | zero =>
    intro n h
    unfold dv
    exact h
  | succ f ih =>
    intro n h
    unfold dv
    split_ifs with h0
    · apply ih
      have hn : q * (n / q) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)
      rw [← hn] at h
      rcases (Nat.Prime.dvd_mul hr).mp h with h' | h'
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr hq).mp h') hne
      · exact h'
    · exact h

def strip : List ℕ → ℕ → ℕ
  | [], n => n
  | q :: l, n => strip l (dv q 40 n)

theorem strip_dvd (r : ℕ) (hr : r.Prime) : ∀ (l : List ℕ) (n : ℕ), (∀ q ∈ l, q.Prime) →
    r ∉ l → r ∣ n → r ∣ strip l n := by
  intro l
  induction l with
  | nil =>
    intro n _ _ h
    unfold strip
    exact h
  | cons q l ih =>
    intro n hp hnot hd
    unfold strip
    apply ih _ (fun x hx => hp x (List.mem_cons_of_mem _ hx))
      (fun hx => hnot (List.mem_cons_of_mem _ hx))
    refine dv_dvd r q hr (hp q (by simp)) ?_ 40 n hd
    intro e
    apply hnot
    rw [e]
    simp

/-- Lucas certificate: `a` has order `p - 1` modulo `p`, with `qs` the primes dividing `p - 1`. -/
def lc (p a : ℕ) (qs : List ℕ) : Bool :=
  decide (1 < p) && decide (p < 1099511627776) && decide (strip qs (p - 1) = 1) &&
    decide (pm a p 40 (p - 1) = 1) &&
    qs.all (fun q => sp q && decide (pm a p 40 ((p - 1) / q) ≠ 1))

theorem lc_sound (p a : ℕ) (qs : List ℕ) (h : lc p a qs = true) : p.Prime := by
  unfold lc at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h40⟩, hs⟩, hpm⟩, hall⟩ := h
  have e40 : (1099511627776 : ℕ) = 2 ^ 40 := by norm_num
  have hlt : p - 1 < 2 ^ 40 := by rw [← e40]; omega
  apply lucas_primality p (a : ZMod p)
  · rw [pm_eq a p 40 (p - 1) hlt] at hpm
    have hc : ((a ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by rw [hpm, Nat.mod_eq_of_lt h1])
    push_cast at hc
    exact hc
  · intro q hq hqd hpow
    have hmem : q ∈ qs := by
      by_contra hn
      have hd := strip_dvd q hq qs (p - 1) (fun x hx => sp_sound x (hall x hx).1) hn hqd
      rw [hs] at hd
      exact hq.one_lt.ne' (Nat.dvd_one.mp hd)
    have hx := (hall q hmem).2
    rw [pm_eq a p 40 ((p - 1) / q) (lt_of_le_of_lt (Nat.div_le_self _ _) hlt)] at hx
    apply hx
    have hc : ((a ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      push_cast
      exact hpow
    have hm := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hc
    rw [hm, Nat.mod_eq_of_lt h1]

def ok (n : ℕ) (c : ℕ × ℕ × List ℕ) : Bool :=
  (sp c.1 || lc c.1 c.2.1 c.2.2) && decide (7 ≤ c.1) && decide (c.1 < 274877906944) &&
    decide (cnt (6 * c.1) + 5 = n)

def allOk : ℕ → List (ℕ × ℕ × List ℕ) → Bool
  | _, [] => true
  | n, c :: l => ok n c && allOk (n + 1) l

theorem allOk_get : ∀ (l : List (ℕ × ℕ × List ℕ)) (n : ℕ), allOk n l = true →
    ∀ m : ℕ, n ≤ m → m < n + l.length → ∃ c, ok m c = true := by
  intro l
  induction l with
  | nil =>
    intro n _ m h1 h2
    rw [List.length_nil] at h2
    omega
  | cons c l ih =>
    intro n h m h1 h2
    unfold allOk at h
    rw [Bool.and_eq_true] at h
    rw [List.length_cons] at h2
    by_cases hm : m = n
    · subst hm
      exact ⟨c, h.1⟩
    · exact ih (n + 1) h.2 m (by omega) (by omega)

def tbl : List (ℕ × ℕ × List ℕ) := [
  (37, 0, []),
  (41, 0, []),
  (43, 0, []),
  (53, 0, []),
  (59, 0, []),
  (67, 0, []),
  (73, 0, []),
  (83, 0, []),
  (89, 0, []),
  (97, 0, []),
  (109, 0, []),
  (127, 0, []),
  (131, 0, []),
  (149, 0, []),
  (163, 0, []),
  (173, 0, []),
  (193, 0, []),
  (223, 0, []),
  (251, 0, []),
  (257, 0, []),
  (293, 0, []),
  (331, 0, []),
  (347, 0, []),
  (367, 0, []),
  (389, 0, []),
  (433, 0, []),
  (487, 0, []),
  (521, 0, []),
  (577, 0, []),
  (653, 0, []),
  (683, 0, []),
  (733, 0, []),
  (769, 0, []),
  (877, 0, []),
  (977, 0, []),
  (1031, 0, []),
  (1097, 0, []),
  (1153, 0, []),
  (1297, 0, []),
  (1367, 0, []),
  (1459, 0, []),
  (1543, 0, []),
  (1733, 0, []),
  (1949, 0, []),
  (2053, 0, []),
  (2203, 0, []),
  (2309, 0, []),
  (2593, 0, []),
  (2731, 0, []),
  (2917, 0, []),
  (3079, 0, []),
  (3299, 0, []),
  (3457, 0, []),
  (3889, 0, []),
  (4099, 0, []),
  (4391, 0, []),
  (4621, 0, []),
  (5189, 0, []),
  (5471, 0, []),
  (5839, 0, []),
  (6151, 0, []),
  (6563, 0, []),
  (6917, 0, []),
  (7789, 0, []),
  (8209, 0, []),
  (8753, 0, []),
  (9221, 0, []),
  (9851, 0, []),
  (10369, 0, []),
  (10937, 0, []),
  (11677, 0, []),
  (12289, 0, []),
  (13127, 0, []),
  (13829, 0, []),
  (15559, 0, []),
  (16411, 0, []),
  (17497, 0, []),
  (18433, 0, []),
  (19687, 0, []),
  (20743, 0, []),
  (21851, 0, []),
  (23333, 0, []),
  (24593, 0, []),
  (26249, 0, []),
  (27653, 0, []),
  (29527, 0, []),
  (31121, 0, []),
  (32771, 0, []),
  (35023, 0, []),
  (36871, 0, []),
  (39367, 0, []),
  (41479, 0, []),
  (43691, 0, []),
  (46663, 0, []),
  (49157, 0, []),
  (52489, 0, []),
  (55313, 0, []),
  (59051, 0, []),
  (62213, 0, []),
  (65537, 0, []),
  (69991, 0, []),
  (73751, 0, []),
  (78737, 0, []),
  (82963, 0, []),
  (87383, 0, []),
  (88589, 0, []),
  (93319, 0, []),
  (98317, 0, []),
  (104987, 0, []),
  (110597, 0, []),
  (118127, 0, []),
  (124427, 0, []),
  (131101, 0, []),
  (139969, 0, []),
  (147457, 0, []),
  (157477, 0, []),
  (165901, 0, []),
  (174763, 0, []),
  (177167, 0, []),
  (186629, 0, []),
  (196613, 0, []),
  (209953, 0, []),
  (221197, 0, []),
  (236207, 0, []),
  (248839, 0, []),
  (262147, 0, []),
  (265729, 0, []),
  (279941, 0, []),
  (294919, 0, []),
  (314933, 0, []),
  (331777, 0, []),
  (349529, 0, []),
  (354301, 0, []),
  (373273, 0, []),
  (393241, 0, []),
  (419921, 0, []),
  (442397, 0, []),
  (472393, 0, []),
  (497671, 0, []),
  (524309, 0, []),
  (531457, 0, []),
  (559877, 0, []),
  (589829, 0, []),
  (629857, 0, []),
  (663557, 0, []),
  (699053, 0, []),
  (708593, 0, []),
  (746497, 0, []),
  (786433, 0, []),
  (797171, 0, []),
  (839809, 0, []),
  (884743, 0, []),
  (944803, 0, []),
  (995329, 0, []),
  (1048583, 5, [2, 29, 101, 179]),
  (1062907, 2, [2, 3, 13, 13627]),
  (1119779, 2, [2, 11, 23, 2213]),
  (1179649, 19, [2, 3]),
  (1259749, 2, [2, 3, 7, 4999]),
  (1327111, 3, [2, 3, 5, 31, 1427]),
  (1398121, 23, [2, 3, 5, 61, 191]),
  (1417189, 2, [2, 3, 17, 6947]),
  (1492993, 7, [2, 3]),
  (1572871, 6, [2, 3, 5, 13, 37, 109]),
  (1594331, 2, [2, 5, 31, 37, 139]),
  (1679633, 3, [2, 113, 929]),
  (1769473, 5, [2, 3]),
  (1889579, 2, [2, 83, 11383]),
  (1990657, 5, [2, 3]),
  (2097211, 2, [2, 3, 5, 53, 1319]),
  (2125771, 2, [2, 3, 5, 59, 1201]),
  (2239519, 3, [2, 3, 127, 2939]),
  (2359307, 2, [2, 19, 47, 1321]),
  (2391491, 2, [2, 5, 379, 631]),
  (2519453, 2, [2, 13, 3727]),
  (2654209, 11, [2, 3]),
  (2796203, 5, [2, 23, 89, 683]),
  (2834369, 3, [2, 67, 661]),
  (2985991, 13, [2, 3, 5, 7, 59, 241]),
  (3145741, 6, [2, 3, 5, 13, 37, 109]),
  (3188657, 3, [2, 17, 19, 617]),
  (3359243, 2, [2, 23, 103, 709]),
  (3538949, 3, [2, 7, 97, 1303]),
  (3779161, 31, [2, 3, 5, 7, 11, 409]),
  (3981331, 3, [2, 3, 5, 31, 1427]),
  (4194329, 3, [2, 29, 101, 179]),
  (4251553, 7, [2, 3, 67, 661]),
  (4478989, 2, [2, 3, 73, 5113]),
  (4718621, 3, [2, 5, 131, 1801]),
  (4782977, 3, [2, 11, 43, 79]),
  (5038849, 29, [2, 3]),
  (5308417, 5, [2, 3]),
  (5592437, 2, [2, 47, 151, 197]),
  (5668727, 5, [2, 7, 19, 101, 211]),
  (5972003, 2, [2, 839, 3559]),
  (6291487, 5, [2, 3, 263, 443]),
  (6377321, 6, [2, 5, 31, 37, 139]),
  (6718477, 7, [2, 3, 19, 79, 373]),
  (7077923, 2, [2, 641, 5521]),
  (7174471, 3, [2, 3, 5, 379, 631]),
  (7558279, 3, [2, 3, 7, 13, 109, 127]),
  (7962637, 6, [2, 3, 11, 179, 337]),
  (8388691, 12, [2, 3, 5, 19, 14717]),
  (8503057, 5, [2, 3]),
  (8958041, 6, [2, 5, 7, 13, 23, 107]),
  (9437269, 2, [2, 3, 23, 31, 1103]),
  (9566041, 17, [2, 3, 5, 11, 7247]),
  (10077721, 7, [2, 3, 5, 137, 613]),
  (10616897, 3, [2, 19, 8731]),
  (11184829, 2, [2, 3, 521, 1789]),
  (11337409, 7, [2, 3]),
  (11943947, 2, [2, 7, 23, 757]),
  (12582917, 2, [2, 727, 4327]),
  (12754591, 3, [2, 3, 5, 17, 89, 281]),
  (13436989, 6, [2, 3, 257, 4357]),
  (14155777, 7, [2, 3]),
  (14348909, 2, [2, 7, 31, 61, 271]),
  (15116551, 3, [2, 3, 5, 179, 563]),
  (15925253, 2, [2, 7, 607, 937]),
  (16777259, 2, [2, 23, 103, 3541]),
  (17006167, 3, [2, 3, 31, 10159]),
  (17915941, 6, [2, 3, 5, 7, 59, 241]),
  (18874399, 15, [2, 3, 23, 233, 587]),
  (19131877, 5, [2, 3]),
  (20155427, 2, [2, 809, 12457]),
  (21233689, 23, [2, 3, 7, 97, 1303]),
  (21523361, 6, [2, 5, 17, 41, 193]),
  (22369663, 3, [2, 3, 7, 23, 31, 83]),
  (22674829, 6, [2, 3, 11, 19, 9041]),
  (23887937, 3, [2, 73, 5113]),
  (25165897, 5, [2, 3, 7, 163, 919]),
  (25509221, 3, [2, 5, 11, 83, 127]),
  (26873887, 3, [2, 3, 13, 113, 3049]),
  (28311553, 5, [2, 3]),
  (28697839, 3, [2, 3, 13, 97, 3793]),
  (30233101, 2, [2, 3, 5, 179, 563]),
  (31850521, 11, [2, 3, 5, 13, 17, 1201]),
  (33554501, 2, [2, 5, 7, 9587]),
  (34012241, 3, [2, 5, 17, 89, 281]),
  (35831911, 3, [2, 3, 5, 19, 37, 1699]),
  (37748747, 6, [2, 7, 197, 13687]),
  (38263807, 3, [2, 3, 7, 14461]),
  (40310843, 2, [2, 11, 13, 17, 8291]),
  (42467371, 7, [2, 3, 5, 11, 11699]),
  (43046747, 2, [2, 1481, 14533]),
  (44739269, 2, [2, 7, 107, 109, 137]),
  (45349651, 2, [2, 3, 5, 179, 563]),
  (47775817, 13, [2, 3, 11, 179, 337]),
  (50331653, 2, [2, 7, 313, 5743]),
  (51018371, 6, [2, 5, 13, 23, 113, 151]),
  (53747821, 2, [2, 3, 5, 7, 59, 241]),
  (56623169, 3, [2, 7, 97, 1303]),
  (57395629, 10, [2, 3]),
  (60466243, 2, [2, 3, 2383, 4229]),
  (63700993, 5, [2, 3]),
  (64570091, 2, [2, 5, 13, 43, 11551]),
  (67108919, 11, [2, 53, 227, 2789]),
  (68024477, 2, [2, 13, 83, 15761]),
  (71663617, 5, [2, 3]),
  (75497479, 15, [2, 3, 7, 313, 5743]),
  (76527511, 7, [2, 3, 5, 577, 4421]),
  (80621609, 3, [2, 631, 15971]),
  (84934789, 2, [2, 3, 17, 19, 1289]),
  (86093443, 2, [2, 3]),
  (89478583, 3, [2, 3, 17, 61, 73, 197]),
  (90699473, 3, [2, 29, 47, 4159]),
  (95551571, 2, [2, 5, 19, 191, 2633]),
  (100663411, 2, [2, 3, 5, 23, 6343]),
  (102036673, 5, [2, 3]),
  (107495441, 3, [2, 5, 13, 41, 2521]),
  (113246209, 7, [2, 3]),
  (114791311, 3, [2, 3, 5, 17, 89, 281]),
  (120932353, 5, [2, 3]),
  (127402001, 7, [2, 5, 11, 5791]),
  (129140213, 2, [2, 37, 73, 11953]),
  (134217773, 2, [2, 13, 367, 541]),
  (136048901, 3, [2, 5, 13, 229, 457]),
  (143327273, 5, [2, 11, 17, 149, 643]),
  (150994981, 2, [2, 3, 5, 397, 2113]),
  (153055081, 59, [2, 3, 5, 17, 89, 281]),
  (161243213, 2, [2, 13, 283, 10957]),
  (169869313, 5, [2, 3]),
  (172186969, 14, [2, 3, 19, 107, 3529]),
  (178957003, 3, [2, 3, 7, 523, 8147]),
  (181398559, 12, [2, 3, 11, 367, 7489]),
  (191103043, 2, [2, 3, 13, 281, 8719]),
  (193710259, 10, [2, 3, 7, 31, 61, 271]),
  (201326663, 5, [2, 47, 181, 11833]),
  (204073349, 2, [2, 29, 491, 3583]),
  (214990903, 3, [2, 3, 7, 607, 937]),
  (226492471, 3, [2, 3, 5, 397, 2113]),
  (229582523, 2, [2, 13, 2087, 4231]),
  (241864717, 11, [2, 3, 1399, 14407]),
  (254803981, 2, [2, 3, 5, 941, 4513]),
  (258280327, 5, [2, 3]),
  (268435561, 37, [2, 3, 5, 179, 12497]),
  (272097913, 5, [2, 3, 23, 31, 15901]),
  (286654549, 2, [2, 3, 71, 509, 661]),
  (301989953, 3, [2, 11, 19, 107, 211]),
  (306110023, 3, [2, 3, 29, 491, 3583]),
  (322486363, 5, [2, 3, 11, 17, 149, 643]),
  (339738653, 5, [2, 11, 2053, 3761]),
  (344373793, 5, [2, 3, 7, 31, 61, 271]),
  (357914083, 2, [2, 3, 79, 103, 7331]),
  (362797271, 7, [2, 5, 11, 739, 4463]),
  (382206049, 23, [2, 3, 7, 607, 937]),
  (387420629, 2, [2, 7, 29, 167, 2857]),
  (402653189, 2, [2, 7, 269, 1091]),
  (408146729, 3, [2, 11, 1321, 3511]),
  (429981701, 2, [2, 5, 409, 10513]),
  (452984869, 2, [2, 3, 7, 313, 5743]),
  (459165037, 2, [2, 3, 11, 17, 73, 2803]),
  (483729409, 23, [2, 3]),
  (509607961, 13, [2, 3, 5, 941, 4513]),
  (516560881, 13, [2, 3, 5, 11, 389, 503]),
  (536870951, 7, [2, 5, 7, 11, 1811]),
  (544195637, 2, [2, 17, 1621, 4937]),
  (573308933, 3, [2, 7, 37, 631, 877]),
  (581130931, 10, [2, 3, 5, 2909, 6659]),
  (603979811, 2, [2, 5, 7, 29, 89, 3343]),
  (612220351, 7, [2, 3, 5, 7, 97, 6011]),
  (644972563, 2, [2, 3, 13, 211, 13063]),
  (679477303, 5, [2, 3, 7, 313, 5743]),
  (688747567, 3, [2, 3, 13, 2087, 4231]),
  (715827883, 5, [2, 3, 7, 11, 31, 151, 331]),
  (725594113, 5, [2, 3]),
  (764411983, 3, [2, 3, 179, 733, 971]),
  (774841021, 7, [2, 3, 5, 23, 277, 2027]),
  (805306693, 2, [2, 3, 5437, 12343]),
  (816293393, 3, [2, 29, 491, 3583]),
  (859963441, 22, [2, 3, 5, 7, 557, 919]),
  (905969737, 5, [2, 3, 7, 313, 5743]),
  (918330053, 2, [2, 157, 439, 3331]),
  (967458829, 2, [2, 3, 7, 67, 397, 433]),
  (1019215913, 3, [2, 11, 13, 37, 199]),
  (1033121377, 11, [2, 3, 7, 31, 61, 271]),
  (1073741831, 13, [2, 5, 7, 1901, 8069]),
  (1088391169, 11, [2, 3]),
  (1146617911, 3, [2, 3, 5, 941, 4513]),
  (1162261651, 2, [2, 3, 5, 11, 59, 11939]),
  (1207959559, 15, [2, 3, 13, 1567, 9883]),
  (1224440141, 2, [2, 5, 7, 11, 6571]),
  (1289945197, 5, [2, 3, 1069, 11173]),
  (1358954633, 3, [2, 7, 19, 23, 7933]),
  (1377495109, 6, [2, 3, 11, 17, 73, 2803]),
  (1431655781, 2, [2, 5, 89, 191, 4211]),
  (1451188397, 2, [2, 7, 37, 199, 7039]),
  (1528824091, 2, [2, 3, 5, 37, 61, 67, 337]),
  (1549682041, 7, [2, 3, 5, 23, 277, 2027]),
  (1610612741, 2, [2, 5, 11, 1399, 5233]),
  (1632586801, 29, [2, 3, 5, 13, 229, 457]),
  (1719926947, 2, [2, 3, 1523, 6971]),
  (1743392569, 11, [2, 3, 17, 1531, 2791]),
  (1811939329, 13, [2, 3]),
  (1836660113, 3, [2, 7, 151, 223, 487]),
  (1934917651, 2, [2, 3, 5, 409, 10513]),
  (2038431761, 3, [2, 5, 4517, 5641]),
  (2066242621, 6, [2, 3, 5, 13, 997, 2657]),
  (2147483713, 5, [2, 3, 11, 251, 4051]),
  (2176782719, 11, [2, 11, 6379, 15511]),
  (2293235731, 2, [2, 3, 5, 4517, 5641]),
  (2324522953, 15, [2, 3, 103, 307, 1021]),
  (2415919111, 3, [2, 3, 5, 11, 1399, 5233]),
  (2448880201, 7, [2, 3, 5, 13, 229, 457]),
  (2579890249, 7, [2, 3, 13, 211, 13063]),
  (2717908993, 5, [2, 3]),
  (2754990239, 7, [2, 7, 11, 13, 383, 3593]),
  (2863311739, 7, [2, 3, 7, 89, 337, 2273]),
  (2902376611, 15, [2, 3, 5, 7, 557, 919]),
  (3057647653, 5, [2, 3, 41, 137, 15121]),
  (3099363937, 7, [2, 3, 103, 307, 1021]),
  (3221225473, 5, [2, 3]),
  (3265173601, 11, [2, 3, 5, 13, 229, 457]),
  (3439853569, 7, [2, 3]),
  (3486784621, 2, [2, 3, 5, 11, 19, 101, 2753]),
  (3623878861, 2, [2, 3, 5, 7, 29, 89, 3343]),
  (3673320487, 3, [2, 3, 11, 107, 347, 1499]),
  (3869835271, 7, [2, 3, 5, 7, 173, 15217]),
  (4076863489, 7, [2, 3]),
  (4132485547, 2, [2, 3, 7, 419, 449, 523]),
  (4294967513, 3, [2, 11, 29, 223, 7547]),
  (4353564689, 3, [2, 11, 59, 211, 1987]),
  (4586471893, 6, [2, 3, 179, 733, 971]),
  (4649045983, 5, [2, 3, 7, 23, 67, 109, 659]),
  (4831838371, 3, [2, 3, 5, 5689, 9437]),
  (4897760317, 2, [2, 3, 17, 53, 317, 1429]),
  (5159780389, 10, [2, 3, 7, 37, 631, 877]),
  (5230176643, 2, [2, 3, 103, 307, 1021]),
  (5435817997, 2, [2, 3, 7, 19, 43, 103, 769]),
  (5509980383, 5, [2, 53, 59, 347, 2539]),
  (5726623117, 5, [2, 3, 73, 569, 11489]),
  (5804752951, 3, [2, 3, 5, 409, 10513]),
  (6115295357, 2, [2, 613, 787, 3169]),
  (6198727879, 3, [2, 3, 7, 151, 223, 487]),
  (6442450981, 6, [2, 3, 5, 7, 1901, 8069]),
  (6530347133, 3, [2, 47, 151, 461, 499]),
  (6879707137, 5, [2, 3]),
  (6973569233, 3, [2, 7, 5171, 12041]),
  (7247757497, 3, [2, 7, 173, 421, 1777]),
  (7346640449, 6, [2, 7, 151, 223, 487]),
  (7739670661, 13, [2, 3, 5, 23, 1117, 5021]),
  (8153727041, 3, [2, 5, 4517, 5641]),
  (8264970517, 2, [2, 3, 11, 113, 127, 4363]),
  (8589934721, 3, [2, 5, 53, 157, 1613]),
  (8707129493, 2, [2, 41, 487, 2659]),
  (9172942897, 5, [2, 3, 13, 73, 349, 577]),
  (9298091851, 10, [2, 3, 5, 239, 419, 619]),
  (9663676723, 2, [2, 3, 7, 7333, 10459]),
  (9795520769, 6, [2, 11, 17, 73, 2803]),
  (10319560717, 2, [2, 3, 139, 827, 7481]),
  (10460353289, 3, [2, 7, 11, 41, 337, 1229]),
  (10871635969, 7, [2, 3]),
  (11019960719, 11, [2, 13, 73, 1607, 3613]),
  (11453246513, 3, [2, 19, 47, 401, 1999]),
  (11609505793, 5, [2, 3]),
  (12230590553, 3, [2, 197, 1439, 5393]),
  (12397455823, 6, [2, 3, 311, 1511, 4397]),
  (12884901901, 2, [2, 3, 5, 13, 41, 61, 1321]),
  (13060694147, 2, [2, 853, 1087, 7043]),
  (13759414373, 2, [2, 11, 17, 1187, 15497]),
  (13947137683, 2, [2, 3, 19, 10847, 11279]),
  (14495514701, 2, [2, 5, 107, 283, 4787]),
  (14693280869, 12, [2, 7, 19, 4663, 5923]),
  (15479341081, 17, [2, 3, 5, 7, 173, 15217]),
  (15690529927, 5, [2, 3, 103, 307, 1021]),
  (16307453989, 6, [2, 3, 7, 19, 43, 103, 769]),
  (16529941037, 2, [2, 7, 131, 359, 12553]),
  (17179869409, 14, [2, 3, 13, 461, 2297]),
  (17414259347, 2, [2, 11, 37, 4271, 5009]),
  (18345885697, 10, [2, 3]),
  (18596183647, 5, [2, 3, 37, 9049, 9257]),
  (19327353013, 2, [2, 3, 11, 103, 613, 773]),
  (19591041047, 5, [2, 31, 103, 223, 13757]),
  (20639121413, 2, [2, 7, 13, 19, 1657, 1801]),
  (20920706503, 3, [2, 3, 89, 4513, 8681]),
  (21743272123, 3, [2, 3, 11, 13, 83, 101, 3023]),
  (22039921667, 2, [2, 7, 103, 179, 829]),
  (22906492277, 2, [2, 29, 311, 317, 2003]),
  (23219011631, 14, [2, 5, 59, 3407, 11551]),
  (24461181113, 3, [2, 101, 2647, 11437]),
  (24794911489, 7, [2, 3, 103, 307, 1021]),
  (25769803921, 19, [2, 3, 5, 7, 1901, 8069]),
  (26121388141, 6, [2, 3, 5, 53, 193, 4729]),
  (27518828563, 5, [2, 3, 19, 1153, 3673]),
  (27894275341, 34, [2, 3, 5, 23, 47, 373, 1153]),
  (28991029393, 10, [2, 3, 13, 1567, 9883]),
  (29386561537, 5, [2, 3]),
  (30958682149, 2, [2, 3, 139, 827, 7481]),
  (31381059613, 14, [2, 3, 7, 43, 547, 2269]),
  (32614907909, 2, [2, 11, 97, 2671, 2861]),
  (33059881747, 3, [2, 3, 467, 947, 4153]),
  (34359738587, 2, [2, 19, 487, 587, 3163]),
  (34828517431, 6, [2, 3, 5, 7, 173, 15217]),
  (36691771723, 2, [2, 3, 37, 89, 163, 11393]),
  (37192366987, 2, [2, 3, 1117, 1667, 3329]),
  (38654705977, 5, [2, 3, 811, 919, 2161]),
  (39182082179, 2, [2, 29, 37, 1327, 13759]),
  (41278242917, 2, [2, 53, 79, 197, 12511]),
  (41841412817, 5, [2, 7, 43, 547, 2269]),
  (43486544137, 5, [2, 3, 7, 17, 79, 97, 1987]),
  (44079842353, 10, [2, 3, 7, 13, 79, 139, 919]),
  (45812984579, 2, [2, 43, 191, 353, 7901]),
  (46438023199, 3, [2, 3, 7, 211, 2131, 2459]),
  (47071589779, 3, [2, 3, 103, 307, 1021]),
  (48922361863, 6, [2, 3, 11, 97, 2671, 2861]),
  (49589822753, 3, [2, 29, 41, 83, 383]),
  (51539607601, 17, [2, 3, 5, 13, 41, 61, 1321]),
  (52242776093, 2, [2, 13, 17, 3617, 16339]),
  (55037657407, 5, [2, 3, 503, 3539, 5153]),
  (55788550501, 6, [2, 3, 5, 19, 593, 3301]),
  (57982058801, 3, [2, 5, 107, 283, 4787]),
  (58773123181, 18, [2, 3, 5, 17, 29, 277, 797]),
  (61917364403, 2, [2, 17, 73, 3793, 6577]),
  (62762119451, 2, [2, 5, 557, 1193, 1889]),
  (65229815821, 2, [2, 3, 5, 13, 5701, 14669]),
  (66119763571, 10, [2, 3, 5, 7, 2113, 3041]),
  (68719476949, 6, [2, 3, 521, 1231, 8929]),
  (69657034753, 5, [2, 3]),
  (73383543047, 10, [2, 11, 31, 257, 613, 683]),
  (74384734241, 3, [2, 5, 23, 47, 373, 1153]),
  (77309411329, 7, [2, 3]),
  (78364164163, 3, [2, 3, 71, 107, 191, 9001])]

theorem tbl_len : tbl.length = 482 := by decide +kernel

theorem tbl_ok : allOk 31 tbl = true := by decide +kernel

theorem main : ∀ n : ℕ, 30 < n → n ≤ 512 → a n ≠ -1 := by
  intro n h30 h512
  obtain ⟨c, hc⟩ := allOk_get tbl 31 tbl_ok n (by omega) (by rw [tbl_len]; omega)
  unfold ok at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hP, h7⟩, h38⟩, hcnt⟩ := hc
  have hp : c.1.Prime := by
    rcases hP with h | h
    · exact sp_sound c.1 h
    · exact lc_sound c.1 c.2.1 c.2.2 h
  have hcount : A010846 (6 * c.1) = n := by
    rw [factor_count c.1 hp h7, count_eq (6 * c.1) (by omega), hcnt]
  have hz : ∃ k : ℕ, 1 ≤ k ∧ A010846 (6 * prime k) = n := by
    refine ⟨Nat.count Nat.Prime c.1 + 1, by omega, ?_⟩
    simpa [prime, Nat.nth_count hp] using hcount
  rw [a, dif_pos hz]
  omega

end OMA.Proof_oeis_a380483_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a380483_R1_H2_R1.H1 :=
  OMA.Proof_oeis_a380483_R1_H2_R1_H1.main
