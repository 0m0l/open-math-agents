import OMAStatements.S_oeis_a085105

-- Reduction oeis-a085105.R2 of A085105, for the explicit domain n >= 2.
-- Credit: @yuka30240
--
-- Let P(k) be the sum of the first k primes, X = P(n). Sieve the
-- shifts X - P(k) for 0 <= k <= n-2, omitting the trivial shift p_n.
-- A lower bound after sieving and an upper bound for a balanced product
-- equation suffice. The bounds below are conjectural. The gap gives at
-- least n^2/(35*p_n) prime shifts above the verified initial segment.
-- The unconditional lemma exceptional gives a partial lower sieve.
-- In a separate numerical test, both proposed inequalities held for
-- 513 <= n <= 14000. No numerical estimate is used as a proof.

namespace OMA.R_oeis_a085105_R2

open OMA.S_oeis_a085105 Finset
open scoped Classical

/-- Lower bound for the sifted set. At each small prime exclude the
prefix sums in the residue class of X, up to the cube root of X. -/
def H1 : Prop :=
  ∀ n : ℕ, 512 < n →
    let X := ∑ i ∈ range n, prime (i+1)
    3 * n^2 ≤ 5 * prime n * ((range (n-1)).filter (fun k =>
      ∀ q : ℕ, q.Prime → q^3 ≤ X →
        (∑ i ∈ range k, prime (i+1)) % q ≠ X % q)).card

/-- Upper bound on the number of prefixes that solve the product
equation with both primes strictly above the cube root, allowing p = q. -/
def H2 : Prop :=
  ∀ n : ℕ, 512 < n →
    let X := ∑ i ∈ range n, prime (i+1)
    7 * prime n * ((range (n-1)).filter (fun k =>
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ X < p^3 ∧
        (∑ i ∈ range k, prime (i+1)) + p*q = X)).card ≤ 4 * n^2

/-- An unconditional lower-sieve result toward H1. For any fixed cutoff
y and multiplicity B, at most B times the primorial of y endpoints n > y
have fewer than B survivors, even over the entire infinite sequence.
Indeed, prefix sums congruent to P(n-1) give the residue of p_n.
Charge an exception to its residue class and its rank within that class.

For example, on [256^y, 2*256^y) at most 64^y endpoints can have
fewer than 16^y survivors, by primorial_le_four_pow. This is only a
logarithmic cutoff. It does not give the cube-root cutoff in H1. -/
theorem exceptional (y B : ℕ) (s : Finset ℕ)
    (hs : ∀ n ∈ s, y < n ∧ ((range (n-1)).filter (fun k =>
      ∀ q : ℕ, q.Prime → q ≤ y →
        (∑ i ∈ range k, prime (i+1)) % q ≠
          (∑ i ∈ range n, prime (i+1)) % q)).card < B) :
    s.card ≤ primorial y * B := by
  let P := fun n : ℕ => ∑ i ∈ range n, prime (i+1)
  let D := primorial y
  let prior := fun n : ℕ => (range (n-1)).filter (fun k => P k % D = P (n-1) % D)
  have incr {a b : ℕ} (ha : 0 < a) (h : a < b) (e : P (a-1) % D = P (b-1) % D) :
      (prior a).card < (prior b).card := by
    have sub : prior a ⊆ prior b := by
      intro k hk
      obtain ⟨h1,h2⟩ := mem_filter.mp hk
      rw [mem_range] at h1
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), h2.trans e⟩
    apply card_lt_card
    rw [ssubset_iff_of_subset sub]
    exact ⟨a-1, mem_filter.mpr ⟨mem_range.mpr (by omega), e⟩,
      fun hm => (lt_irrefl _) (mem_range.mp (mem_filter.mp hm).1)⟩
  let f := fun n : ℕ => (P (n-1) % D, (prior n).card)
  have size : ((range D) ×ˢ (range B)).card = primorial y * B := by
    rw [card_product, card_range, card_range]
  rw [← size]
  apply card_le_card_of_injOn f
  · intro n hn
    obtain ⟨hy, few⟩ := hs n hn
    refine mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (primorial_pos y)),
      mem_range.mpr ?_⟩
    change (prior n).card < B
    apply lt_of_le_of_lt _ few
    apply card_le_card
    intro k hk
    obtain ⟨hk, hmod⟩ := mem_filter.mp (show k ∈ prior n from hk)
    refine mem_filter.mpr ⟨hk, ?_⟩
    intro q hq hqy eqn
    have h : P k ≡ P (n-1) [MOD D] := hmod
    have h' : P k ≡ P n [MOD q] := eqn
    have hlast : P (n-1) + prime n = P n := by
      cases n with
      | zero => omega
      | succ m => simp only [P, Nat.succ_sub_one, sum_range_succ]
    have hzero : 0 ≡ prime n [MOD q] := by
      apply Nat.ModEq.add_left_cancel (h.of_dvd (hq.dvd_primorial_iff.mpr hqy))
      rw [add_zero, hlast]
      exact h'
    have dvd := (hzero.dvd_iff (dvd_refl q)).mp (dvd_zero _)
    have hp : (prime n).Prime := Nat.prime_nth_prime _
    have qe := (hp.eq_one_or_self_of_dvd q dvd).resolve_left hq.ne_one
    have bound : n-1+2 ≤ prime n := Nat.add_two_le_nth_prime _
    omega
  · intro a ha b hb h
    have ha' := (hs a ha).1
    have hb' := (hs b hb).1
    have h1 : P (a-1) % D = P (b-1) % D := congrArg Prod.fst h
    have h2 : (prior a).card = (prior b).card := congrArg Prod.snd h
    rcases lt_trichotomy a b with ab|ab|ba
    · exact False.elim ((incr (by omega) ab h1).ne h2)
    · exact ab
    · exact False.elim ((incr (by omega) ba h1.symm).ne h2.symm)

theorem logarithmic_cutoff (y : ℕ) :
    ((Ico (256^y) (2 * 256^y)).filter (fun n =>
      ((range (n-1)).filter (fun k =>
        ∀ q : ℕ, q.Prime → q ≤ y →
          (∑ i ∈ range k, prime (i+1)) % q ≠
            (∑ i ∈ range n, prime (i+1)) % q)).card < 16^y)).card ≤ 64^y := by
  have e : primorial y * 16^y ≤ 64^y := by
    calc
      _ ≤ 4^y * 16^y := Nat.mul_le_mul_right _ (primorial_le_four_pow y)
      _ = 64^y := by rw [← mul_pow, show (4:ℕ)*16 = 64 by decide]
  apply le_trans _ e
  apply exceptional
  intro n hn
  obtain ⟨hr,hg⟩ := mem_filter.mp hn
  have h := (mem_Ico.mp hr).1
  exact ⟨lt_of_lt_of_le (Nat.lt_pow_self (by decide : 1 < 256)) h, hg⟩

/-- Convert a prefix difference into the exact descending sum in A085105. -/
lemma prefix_suffix {n k : ℕ} (hk : k < n-1) :
    (∑ i ∈ range k, prime (i+1)) + psum n (n-1-k) =
      ∑ i ∈ range n, prime (i+1) := by
  have add := sum_range_add (fun i => prime (i+1)) k (n-1-k+1)
  rw [show k+(n-1-k+1) = n by omega] at add
  rw [add, psum]
  congr 1
  rw [← sum_range_reflect (fun i => prime (k+i+1)) (n-1-k+1)]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  congr 1
  omega

lemma psum_two (n j : ℕ) : 2 ≤ psum n j := by
  have h : 2 ≤ prime (n-0) := (Nat.prime_nth_prime _).two_le
  exact h.trans (single_le_sum (f := fun i => prime (n-i))
    (fun _ _ => Nat.zero_le _) (show 0 ∈ range (j+1) by simp))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d86c62569a8a89950478ce457a71c8176af1152e/reductions/arxiv-2608.24930.R1.lean#L75-L92 (via LTS Wiki)
theorem minFac_pow_three_le {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ n.Prime)
    (hm : ¬ (n / n.minFac).Prime) : n.minFac ^ 3 ≤ n := by
  have hn1 : n ≠ 1 := by omega
  have hpm : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hple : n.minFac ≤ n / n.minFac := Nat.minFac_le_div (by omega) hnp
  have hp2 : 2 ≤ n.minFac := (Nat.minFac_prime hn1).two_le
  have hm1 : n / n.minFac ≠ 1 := by omega
  have hr : (n / n.minFac).minFac.Prime := Nat.minFac_prime hm1
  have hrm : (n / n.minFac).minFac * (n / n.minFac / (n / n.minFac).minFac) = n / n.minFac :=
    Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hrle : (n / n.minFac).minFac ≤ n / n.minFac / (n / n.minFac).minFac :=
    Nat.minFac_le_div (by omega) hm
  have hpr : n.minFac ≤ (n / n.minFac).minFac :=
    Nat.minFac_le_of_dvd hr.two_le ((Nat.minFac_dvd _).trans (Dvd.intro_left _ hpm))
  calc n.minFac ^ 3 = n.minFac * (n.minFac * n.minFac) := by ring
    _ ≤ n.minFac * ((n / n.minFac).minFac * (n / n.minFac / (n / n.minFac).minFac)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hpr (hpr.trans hrle))
    _ = n := by rw [hrm, hpm]

lemma product_of_survivor {a s X : ℕ} (ha : a + s = X) (hs : 2 ≤ s)
    (survives : ∀ q : ℕ, q.Prime → q^3 ≤ X → a % q ≠ X % q)
    (composite : ¬ s.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ X < p^3 ∧ a + p*q = X := by
  have hp := Nat.minFac_prime (show s ≠ 1 by omega)
  have bound : X < s.minFac^3 := by
    by_contra! fail
    apply survives _ hp fail
    rw [← ha, Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd s),
      add_zero, Nat.mod_mod]
  have hq : (s / s.minFac).Prime := by
    by_contra h
    exact (not_le.mpr bound) ((minFac_pow_three_le hs composite h).trans (by omega))
  refine ⟨_, _, hp, hq, Nat.minFac_le_div (by omega) composite, bound, ?_⟩
  rw [Nat.mul_div_cancel' (Nat.minFac_dvd s), ha]

/-- Quantitative version. The index k counts how many initial primes
are omitted. Distinct k give distinct lengths of the descending sum. -/
theorem many_prime_shifts (low : H1) (high : H2) (n : ℕ) (large : 512 < n) :
    n^2 ≤ 35 * prime n *
      ((range (n-1)).filter (fun k => (psum n (n-1-k)).Prime)).card := by
  let X := ∑ i ∈ range n, prime (i+1)
  let A := (range (n-1)).filter (fun k =>
    ∀ q : ℕ, q.Prime → q^3 ≤ X → (∑ i ∈ range k, prime (i+1)) % q ≠ X % q)
  let B := (range (n-1)).filter (fun k =>
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ X < p^3 ∧
      (∑ i ∈ range k, prime (i+1)) + p*q = X)
  let C := (range (n-1)).filter (fun k => (psum n (n-1-k)).Prime)
  have sub : A ⊆ B ∪ C := by
    intro k hk
    obtain ⟨hk, hq⟩ := mem_filter.mp hk
    by_cases h : (psum n (n-1-k)).Prime
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hk, h⟩))
    · have eqn := prefix_suffix (mem_range.mp hk)
      exact mem_union.mpr (.inl (mem_filter.mpr
        ⟨hk, product_of_survivor eqn (psum_two _ _) hq h⟩))
  have hl : 3 * n^2 ≤ 5 * prime n * A.card := low n large
  have hu : 7 * prime n * B.card ≤ 4 * n^2 := high n large
  have h := Nat.mul_le_mul_left (prime n)
    ((card_le_card sub).trans (card_union_le B C))
  change n^2 ≤ 35 * prime n * C.card
  linarith only [hl, hu, h]

lemma large_case (low : H1) (high : H2) (n : ℕ) (large : 512 < n) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n-1 ∧ (psum n j).Prime := by
  have h := many_prime_shifts low high n large
  have hpos : 0 < n^2 := pow_pos (by omega) _
  obtain ⟨k, hk⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (hpos.trans_le h))
  obtain ⟨hr, hp⟩ := mem_filter.mp hk
  rw [mem_range] at hr
  exact ⟨n-1-k, by omega, by omega, hp⟩

/- The remaining cases use a list of candidate lengths. The kernel
checks the list of primes, each length and the primality of each sum.
No trust in the method used to find the candidate lengths is required. -/

lemma trial (x : ℕ) :
    (decide (2 ≤ x) && (List.range (x.sqrt-1)).all
      (fun d => x % (d+2) != 0)) = true ↔ x.Prime := by
  rw [Nat.prime_def_le_sqrt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro check m hm hx hd
    have h := check (m-2) (List.mem_range.mpr (by omega))
    simp [Nat.sub_add_cancel hm, Nat.dvd_iff_mod_eq_zero.mp hd] at h
  · intro h d hd
    rw [List.mem_range] at hd
    exact bne_iff_ne.mpr (fun hz => h (d+2) (by omega) (by omega)
      (Nat.dvd_iff_mod_eq_zero.mpr hz))

lemma enumerate_primes (test : ℕ → Bool) (spec : ∀ x : ℕ, test x = true ↔ x.Prime)
    (M : ℕ) :
    let ps := (List.range M).filter test
    ps.length = Nat.count Nat.Prime M ∧
      ∀ i : ℕ, ∀ hi : i < ps.length, ps[i] = Nat.nth Nat.Prime i := by
  induction M with
  | zero => simp
  | succ M ih =>
    dsimp only at *
    rw [List.range_succ, List.filter_append, Nat.count_succ]
    by_cases hp : M.Prime
    · have yes := (spec M).mpr hp
      simp only [List.filter_cons, yes, if_true, List.filter_nil, hp, List.length_append,
        List.length_singleton]
      refine ⟨congrArg (· + 1) ih.1, ?_⟩
      intro i hi
      by_cases lt : i < ((List.range M).filter test).length
      · rw [List.getElem_append_left lt]
        exact ih.2 i lt
      · have eqn : i = ((List.range M).filter test).length := by omega
        subst i
        rw [List.getElem_append_right le_rfl]
        simp only [Nat.sub_self]
        change M = Nat.nth Nat.Prime _
        rw [ih.1, Nat.nth_count hp]
    · have no : test M = false := Bool.eq_false_iff.mpr (mt (spec M).mp hp)
      simpa only [List.filter_cons, no, Bool.false_eq_true, if_false, List.filter_nil,
        List.append_nil, hp, add_zero] using ih

lemma sum_on_list (ps : List ℕ)
    (seq : ∀ i : ℕ, ∀ hi : i < ps.length, ps[i] = Nat.nth Nat.Prime i)
    (n : ℕ) (hn : n ≤ ps.length) (t : ℕ) (ht : t ≤ n) :
    ((ps.reverse.drop (ps.length-n)).take t).sum =
      ∑ i ∈ range t, prime (n-i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h : t < (ps.reverse.drop (ps.length-n)).length := by
      rw [List.length_drop, List.length_reverse]; omega
    rw [List.take_succ_eq_append_getElem h, List.sum_append, List.sum_singleton,
      sum_range_succ, ih (by omega), List.getElem_drop, List.getElem_reverse, seq, prime]
    congr 2
    omega

lemma certify (N M : ℕ) (js : List ℕ)
    (checks :
      let test := fun (x : ℕ) => decide (2 ≤ x) &&
        (List.range (x.sqrt-1)).all fun d => x % (d+2) != 0
      let ps := ((List.range M).filter test).reverse
      (ps.length == N && (List.range (N+1)).all (fun n =>
        let j := js[n]?.getD 0
        (decide (n < 2) || n == 3) ||
        ((decide (1 ≤ j) && decide (j < n)) &&
          test (((ps.drop (N-n)).take (j+1)).sum)))) = true) :
    ∀ n : ℕ, 2 ≤ n → n ≤ N → n ≠ 3 →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ n-1 ∧ (psum n j).Prime := by
  let test := fun (x : ℕ) => decide (2 ≤ x) &&
    (List.range (x.sqrt-1)).all fun d => x % (d+2) != 0
  let ps := (List.range M).filter test
  have seq : ∀ i : ℕ, ∀ hi : i < ps.length, ps[i] = Nat.nth Nat.Prime i :=
    (enumerate_primes test trial M).2
  dsimp only at checks
  rw [Bool.and_eq_true] at checks
  obtain ⟨len, all⟩ := checks
  have len' : ps.length = N := by
    change (ps.reverse.length == N) = true at len
    simpa only [beq_iff_eq, List.length_reverse] using len
  intro n hn hN h3
  have h := List.all_eq_true.mp all n (List.mem_range.mpr (by omega))
  let j := js[n]?.getD 0
  change ((decide (n < 2) || n == 3) ||
          ((decide (1 ≤ j) && decide (j < n)) &&
            test (((ps.reverse.drop (N-n)).take (j+1)).sum))) = true at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hj, hj'⟩, hp⟩ := h.resolve_left (by omega)
  refine ⟨j, hj, by omega, ?_⟩
  rw [← len', sum_on_list ps seq n (by omega) _ (by omega)] at hp
  exact (trial _).mp hp

/- There are 512 primes below 3672. The entry at n is the proposed
number of additions, and the entries at 0, 1, 3 are ignored. -/
set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
lemma initial_range : ∀ n : ℕ, 2 ≤ n → n ≤ 512 → n ≠ 3 →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n-1 ∧ (psum n j).Prime :=
  certify 512 3672
    [0, 0, 1, 0, 3, 2, 2, 2, 4, 2, 2, 2, 2, 2, 4, 2, 6, 6, 2, 8, 2, 2, 2, 4, 2, 2, 4,
     10, 2, 16, 6, 2, 4, 4, 4, 4, 2, 2, 10, 2, 2, 4, 4, 8, 12, 4, 10, 2, 8, 2, 10, 4,
     2, 8, 4, 8, 12, 6, 24, 12, 2, 4, 2, 2, 2, 12, 2, 4, 4, 14, 2, 2, 2, 10, 4, 4, 4,
     2, 6, 2, 4, 2, 2, 4, 4, 2, 8, 12, 4, 2, 2, 4, 2, 2, 16, 4, 2, 2, 12, 2, 10, 6, 4,
     2, 4, 10, 4, 42, 4, 4, 4, 16, 6, 4, 8, 2, 4, 34, 2, 6, 6, 2, 2, 2, 10, 8, 40, 4,
     2, 4, 2, 8, 16, 10, 2, 2, 2, 20, 4, 2, 2, 2, 2, 8, 4, 4, 4, 2, 2, 16, 2, 36, 2,
     4, 4, 2, 12, 4, 6, 4, 4, 4, 32, 10, 40, 38, 16, 4, 2, 4, 2, 2, 4, 8, 46, 10, 2,
     6, 4, 22, 16, 22, 12, 2, 4, 4, 6, 2, 18, 4, 6, 2, 2, 10, 10, 2, 18, 2, 2, 2, 4,
     30, 4, 2, 6, 8, 18, 4, 10, 2, 2, 2, 2, 4, 2, 2, 2, 2, 6, 8, 18, 10, 2, 10, 2, 2,
     8, 2, 4, 6, 2, 6, 2, 8, 8, 10, 2, 4, 4, 2, 12, 10, 10, 2, 16, 4, 36, 2, 8, 4, 2,
     2, 6, 48, 2, 8, 38, 4, 4, 4, 4, 2, 2, 2, 12, 2, 28, 4, 10, 2, 26, 2, 6, 60, 36,
     28, 4, 2, 12, 8, 4, 4, 10, 2, 4, 6, 4, 4, 4, 8, 12, 2, 14, 26, 6, 22, 2, 4, 12,
     2, 2, 4, 4, 6, 6, 38, 8, 8, 2, 84, 2, 4, 4, 10, 8, 12, 8, 16, 2, 2, 2, 2, 2, 4,
     2, 6, 8, 10, 16, 4, 6, 14, 8, 4, 2, 2, 2, 6, 10, 2, 2, 30, 44, 2, 2, 6, 2, 2, 2,
     2, 12, 2, 10, 2, 6, 10, 4, 6, 12, 8, 4, 30, 6, 8, 12, 4, 78, 2, 4, 36, 6, 2, 4,
     10, 2, 4, 2, 2, 10, 2, 6, 10, 16, 2, 2, 2, 4, 2, 2, 8, 4, 2, 2, 2, 8, 2, 4, 26,
     2, 2, 4, 2, 2, 2, 2, 16, 4, 2, 2, 20, 2, 12, 6, 2, 10, 4, 4, 2, 2, 2, 32, 62, 28,
     2, 2, 2, 2, 14, 8, 4, 16, 2, 2, 16, 4, 4, 4, 2, 2, 14, 14, 16, 8, 2, 8, 2, 2, 2,
     2, 10, 4, 16, 26, 10, 4, 2, 6, 8, 4, 2, 6, 2, 2, 2, 2, 2, 14, 18, 50, 32, 50, 16,
     4, 10, 2, 2, 4, 2, 26, 4, 2, 2, 4, 4, 8, 6, 2, 2, 2, 2, 2, 14, 6, 18, 2, 2, 2, 2,
     10, 2, 2, 2, 4, 10, 36, 4, 2, 2, 36, 2, 30, 2, 2]
    (by decide +kernel)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a085105.main := by
  intro low high n hn h3
  rcases le_or_gt n 512 with h | h
  · exact initial_range n hn h h3
  · exact large_case low high n h

end OMA.R_oeis_a085105_R2
