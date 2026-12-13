import OMAReductions.R_oeis_a399375_R1

namespace PrimeShiftWork

open OMA.S_oeis_a399375

private theorem nextPrime_is_prime (p : ℕ) : (nextPrime p).Prime :=
  (Nat.find_spec (Nat.exists_infinite_primes (p + 1))).2

theorem shift_positive (n : ℕ) : 0 < A003961 n := by
  apply Nat.pos_of_ne_zero
  apply List.prod_ne_zero
  intro hz
  obtain ⟨p, _, hp⟩ := List.mem_map.mp hz
  exact (nextPrime_is_prime p).ne_zero hp

theorem shift_length (n : ℕ) :
    (A003961 n).primeFactorsList.length = n.primeFactorsList.length := by
  have h : (n.primeFactorsList.map nextPrime).Perm (A003961 n).primeFactorsList := by
    apply Nat.primeFactorsList_unique rfl
    intro q hq
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
    exact nextPrime_is_prime p
  simpa using h.length_eq.symm

theorem shift_prime_iff (n : ℕ) : (A003961 n).Prime ↔ n.Prime := by
  rw [← ArithmeticFunction.cardFactors_eq_one_iff_prime,
    ← ArithmeticFunction.cardFactors_eq_one_iff_prime, ArithmeticFunction.cardFactors_apply,
    ArithmeticFunction.cardFactors_apply, shift_length]

theorem tree_factor_count (k : ℕ) (hk : 0 < k) :
    (A163511 k).primeFactorsList.length = k.bits.count false + 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h1 : k = 1
    · subst k
      rw [A163511]
      norm_num [Nat.primeFactorsList_prime Nat.prime_two]
    have hn : ¬ k ≤ 1 := by omega
    have hd : 0 < k / 2 := by omega
    have hhalf := ih (k / 2) (by omega) hd
    have hne : A163511 (k / 2) ≠ 0 := by
      intro hzero
      simp [hzero] at hhalf
    rw [A163511, if_neg hn]
    split
    next heven =>
      have hbits : k.bits = false :: (k / 2).bits := by
        conv_lhs => rw [show k = 2 * (k / 2) by omega]
        exact Nat.bit0_bits _ hd.ne'
      rw [(Nat.perm_primeFactorsList_mul (by decide : 2 ≠ 0) hne).length_eq,
        List.length_append, Nat.primeFactorsList_prime Nat.prime_two, hhalf, hbits]
      simp [Nat.add_comm]
    next hodd =>
      have hbits : k.bits = true :: (k / 2).bits := by
        conv_lhs => rw [show k = 2 * (k / 2) + 1 by omega]
        exact Nat.bit1_bits _
      simp [shift_length, hhalf, hbits]

private theorem tree_shift_ge {n : ℕ} (hn : 0 < n) : n ≤ A003961 n := by
  have h := List.prod_map_le_prod_map₀ (s := n.primeFactorsList) id nextPrime
    (fun _ _ => Nat.zero_le _) (fun p _ => Nat.le_of_lt (Nat.find_spec
      (Nat.exists_infinite_primes (p + 1))).1)
  simpa [A003961, Nat.prod_primeFactorsList hn.ne'] using h

theorem tree_two_le {k : ℕ} (hk : 0 < k) : 2 ≤ A163511 k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [A163511]
    split
    · omega
    · have ht := ih (k / 2) (by omega) (by omega)
      split
      · omega
      · exact ht.trans (tree_shift_ge (by omega))

theorem tree_pos (k : ℕ) : 0 < A163511 k := by
  cases k with
  | zero => simp [A163511]
  | succ k => exact lt_of_lt_of_le (by decide : 0 < 2) (tree_two_le (Nat.succ_pos k))

theorem tree_prime_iff (hshift : ∀ n, (A003961 n).Prime ↔ n.Prime)
    {k : ℕ} (hk : 0 < k) : (A163511 k).Prime ↔ ∃ p : ℕ, mersenne p = k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hsmall : k ≤ 1
    · have heq : k = 1 := by omega
      subst k
      constructor
      · exact fun _ => ⟨1, rfl⟩
      · exact fun _ => by simpa [A163511] using Nat.prime_two
    have hhalf : 0 < k / 2 := by omega
    rw [A163511, if_neg hsmall]
    by_cases heven : k % 2 = 0
    · rw [if_pos heven]
      have ht := tree_two_le hhalf
      constructor
      · intro hprime
        rcases Nat.prime_mul_iff.mp hprime with h | h <;> omega
      · rintro ⟨p, rfl⟩
        have hopen := mersenne_odd.mpr ((mersenne_pos.mp hk).ne')
        obtain ⟨t, htodd⟩ := hopen
        omega
    · rw [if_neg heven, hshift, ih (k / 2) (by omega) hhalf]
      constructor
      · rintro ⟨p, hp⟩
        exact ⟨p + 1, by rw [mersenne_succ, hp]; omega⟩
      · rintro ⟨p, hp⟩
        cases p with
        | zero => simp at hp; omega
        | succ p =>
          rw [mersenne_succ] at hp
          exact ⟨p, by omega⟩

theorem shift_prime {p : ℕ} (hp : p.Prime) : A003961 p = nextPrime p := by
  simp [A003961, Nat.primeFactorsList_prime hp]

theorem nextPrime_nth (i : ℕ) :
    nextPrime (Nat.nth Nat.Prime i) = Nat.nth Nat.Prime (i + 1) := by
  let p := Nat.nth Nat.Prime i
  have hnext : p + 1 ≤ nextPrime p ∧ (nextPrime p).Prime :=
    Nat.find_spec (Nat.exists_infinite_primes (p + 1))
  have hlt : p < Nat.nth Nat.Prime (i + 1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
  apply le_antisymm
  · exact Nat.find_min' (Nat.exists_infinite_primes (p + 1))
      ⟨hlt, Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _⟩
  · by_contra! h
    exact (Nat.not_succ_le_self p) (hnext.1.trans (Nat.le_nth_of_lt_nth_succ h hnext.2))

theorem iterate_two (i : ℕ) : A003961^[i] 2 = Nat.nth Nat.Prime i := by
  induction i with
  | zero => exact Nat.nth_prime_zero_eq_two.symm
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, shift_prime
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i), nextPrime_nth]

theorem orbit_two_iff {n : ℕ} : (∃ i : ℕ, A003961^[i] 2 = n) ↔ n.Prime := by
  constructor
  · rintro ⟨i, rfl⟩
    rw [iterate_two]
    exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  · intro hp
    exact ⟨Nat.count Nat.Prime n, (iterate_two _).trans (Nat.nth_count hp)⟩

theorem iterate_one (i : ℕ) : A003961^[i] 1 = 1 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [Function.iterate_succ_apply', ih, A003961]

theorem normal_mem {n : ℕ} (hn : 0 < n) :
    0 < A348717 n ∧ ∃ i : ℕ, A003961^[i] (A348717 n) = n :=
  Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ ∃ i : ℕ, A003961^[i] k = n}) ⟨n, hn, 0, rfl⟩

theorem normal_two_iff {n : ℕ} (hn : 0 < n) : A348717 n = 2 ↔ n.Prime := by
  constructor
  · intro h
    exact orbit_two_iff.mp (h ▸ (normal_mem hn).2)
  · intro hp
    have hle : A348717 n ≤ 2 :=
      Nat.sInf_le (s := {k : ℕ | 0 < k ∧ ∃ i : ℕ, A003961^[i] k = n})
        ⟨by decide, orbit_two_iff.mpr hp⟩
    obtain ⟨hpos, i, hi⟩ := normal_mem hn
    have hne : A348717 n ≠ 1 := by
      intro h
      rw [h, iterate_one] at hi
      exact hp.ne_one hi.symm
    omega

private def onFactors (f : ℕ → ℕ) (n : ℕ) : ℕ := (n.primeFactorsList.map f).prod

private theorem onFactors_mul (f : ℕ → ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    onFactors f (a * b) = onFactors f a * onFactors f b := by
  simpa [onFactors] using ((Nat.perm_primeFactorsList_mul ha hb).map f).prod_eq

private noncomputable def prevPrime (q : ℕ) := Nat.nth Nat.Prime (Nat.count Nat.Prime q - 1)

private theorem lower_shift {n : ℕ} (hn : 0 < n) : onFactors prevPrime (A003961 n) = n := by
  have hinv (p : ℕ) (hp : p.Prime) : prevPrime (nextPrime p) = p := by
    obtain ⟨i, rfl⟩ : ∃ i, Nat.nth Nat.Prime i = p := ⟨_, Nat.nth_count hp⟩
    simp [prevPrime, nextPrime_nth, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
  have hperm : (n.primeFactorsList.map nextPrime).Perm (A003961 n).primeFactorsList := by
    apply Nat.primeFactorsList_unique rfl
    intro q hq
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
    exact nextPrime_is_prime p
  have hmap : (n.primeFactorsList.map nextPrime).map prevPrime = n.primeFactorsList := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id n.primeFactorsList]
    apply List.map_congr_left
    intro a ha
    exact hinv a (Nat.prime_of_mem_primeFactorsList ha)
  change ((A003961 n).primeFactorsList.map prevPrime).prod = n
  rw [← (hperm.map prevPrime).prod_eq, hmap, Nat.prod_primeFactorsList hn.ne']

theorem shift_square_iff {n : ℕ} (hn : 0 < n) : IsSquare (A003961 n) ↔ IsSquare n := by
  constructor
  · rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := by
      have := shift_positive n
      rintro rfl
      simp_all
    exact ⟨onFactors prevPrime y, by conv_lhs => rw [← lower_shift hn, hy, onFactors_mul prevPrime hy0 hy0]⟩
  · rintro ⟨x, rfl⟩
    have hx : x ≠ 0 := by rintro rfl; simp at hn
    exact ⟨A003961 x, onFactors_mul nextPrime hx hx⟩

theorem shift_odd (n : ℕ) : Odd (A003961 n) := by
  have aux (l : List ℕ) (hl : ∀ p ∈ l, Nat.Prime p) : Odd ((l.map nextPrime).prod) := by
    induction l with
    | nil => simp
    | cons p t ih =>
      have hp := (hl p (by simp)).two_le
      have hq := (Nat.find_spec (Nat.exists_infinite_primes (p + 1))).1
      change p + 1 ≤ nextPrime p at hq
      exact ((nextPrime_is_prime p).odd_of_ne_two (by omega)).mul
        (ih (fun q h => hl q (by simp [h])))
  exact aux _ (fun _ h => Nat.prime_of_mem_primeFactorsList h)

private theorem four_square_cancel {a : ℕ} (h : IsSquare (4*a)) : IsSquare a := by
  obtain ⟨r, hr⟩ := h
  rcases Nat.even_or_odd r with ⟨v, hv⟩ | ⟨v, hv⟩
  · exact ⟨v, by nlinarith [hr, hv]⟩
  · rw [hv] at hr
    ring_nf at hr
    omega

private theorem twice_odd_nonsquare {a : ℕ} (h : Odd a) : ¬ IsSquare (2*a) := by
  obtain ⟨z, rfl⟩ := h
  rintro ⟨r, hr⟩
  rcases Nat.even_or_odd r with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> ring_nf at hr <;> omega

private theorem tree_even (k : ℕ) (hk : 0 < k) : A163511 (2*k) = 2*A163511 k := by
  rw [A163511, if_neg (by omega), if_pos (by omega), show 2*k/2 = k by omega]

private theorem tree_odd (k : ℕ) (hk : 0 < k) : A163511 (2*k+1) = A003961 (A163511 k) := by
  rw [A163511, if_neg (by omega), if_neg (by omega), show (2*k+1)/2 = k by omega]

theorem tree_square_mod {k : ℕ} (hk : 0 < k) (hs : IsSquare (A163511 k)) : k % 3 = 2 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h1 : k = 1
    · subst k
      exact False.elim (twice_odd_nonsquare (a := 1) (by decide) (by simpa [A163511] using hs))
    by_cases h2 : k = 2
    · omega
    by_cases ho : k % 2 = 1
    · have h : k = 2*(k/2)+1 := by omega
      conv at hs => arg 1; rw [h, tree_odd _ (by omega)]
      have := ih (k/2) (by omega) (by omega) ((shift_square_iff (tree_pos _)).mp hs)
      omega
    have he : k = 2*(k/2) := by omega
    conv at hs => arg 1; rw [he, tree_even _ (by omega)]
    by_cases hh : k/2 % 2 = 1
    · have h : k/2 = 2*(k/4)+1 := by omega
      rw [h, tree_odd _ (by omega)] at hs
      exact False.elim (twice_odd_nonsquare (shift_odd _) hs)
    · have h : k/2 = 2*(k/4) := by omega
      rw [h, tree_even _ (by omega), ← Nat.mul_assoc] at hs
      have := ih (k/4) (by omega) (by omega) (four_square_cancel hs)
      omega

theorem comparable {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (he : A348717 a = A348717 b) :
    (∃ i, A003961^[i] a = b) ∨ ∃ i, A003961^[i] b = a := by
  obtain ⟨i, hi⟩ := (normal_mem ha).2
  obtain ⟨j, hj⟩ := (normal_mem hb).2
  rw [he] at hi
  rcases le_total i j with hij | hji
  · exact Or.inl ⟨j-i, by rw [← hi, ← Function.iterate_add_apply, Nat.sub_add_cancel hij, hj]⟩
  · exact Or.inr ⟨i-j, by rw [← hj, ← Function.iterate_add_apply, Nat.sub_add_cancel hji, hi]⟩

theorem same_invariants {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (he : A348717 a = A348717 b) :
    (IsSquare a ↔ IsSquare b) ∧ a.primeFactorsList.length = b.primeFactorsList.length := by
  have iter (x : ℕ) (hx : 0 < x) (i : ℕ) :
      0 < A003961^[i] x ∧ (IsSquare (A003961^[i] x) ↔ IsSquare x) ∧
      (A003961^[i] x).primeFactorsList.length = x.primeFactorsList.length := by
    induction i with
    | zero => exact ⟨hx, Iff.rfl, rfl⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨shift_positive _, (shift_square_iff ih.1).trans ih.2.1,
        (shift_length _).trans ih.2.2⟩
  rcases comparable ha hb he with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨(iter a ha i).2.1.symm, (iter a ha i).2.2.symm⟩
  · exact (iter b hb i).2

theorem nonsquare_of_normal {k : ℕ} (hk : 0 < k) (he : A348717 (A163511 k) = A348717 k) :
    ¬ IsSquare k := by
  intro hs
  have hm := tree_square_mod hk ((same_invariants (tree_pos _) hk he).1.mpr hs)
  obtain ⟨v, rfl⟩ := hs
  rw [Nat.mul_mod] at hm
  have hv := Nat.mod_lt v (by decide : 0 < 3)
  interval_cases (v % 3) <;> omega

private theorem iterate_pos {n : ℕ} (hn : 0 < n) (j : ℕ) : 0 < A003961^[j] n := by
  induction j with
  | zero => exact hn
  | succ j _ => rw [Function.iterate_succ_apply']; exact shift_positive _

theorem normal_shift {n : ℕ} (hn : 0 < n) : A348717 (A003961 n) = A348717 n := by
  obtain ⟨ha, i, hi⟩ := normal_mem hn
  obtain ⟨hb, j, hj⟩ := normal_mem (shift_positive n)
  apply le_antisymm
  · apply Nat.sInf_le (s := {a : ℕ | 0 < a ∧ ∃ i, A003961^[i] a = A003961 n})
    exact ⟨ha, i+1, by rw [Function.iterate_succ_apply', hi]⟩
  · cases j with
    | zero =>
      have hl := Nat.sInf_le (s := {a : ℕ | 0 < a ∧ ∃ i, A003961^[i] a = n}) ⟨hn, 0, rfl⟩
      change A348717 (A003961 n) = A003961 n at hj
      exact (hl.trans (tree_shift_ge hn)).trans_eq hj.symm
    | succ j =>
      rw [Function.iterate_succ_apply'] at hj
      have hh := congrArg (onFactors prevPrime) hj
      rw [lower_shift (iterate_pos hb j), lower_shift hn] at hh
      exact Nat.sInf_le (s := {a : ℕ | 0 < a ∧ ∃ i, A003961^[i] a = n}) ⟨hb, j, hh⟩

theorem comparable_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    A348717 a = A348717 b ↔ ((∃ i, A003961^[i] a = b) ∨ ∃ i, A003961^[i] b = a) := by
  refine ⟨comparable ha hb, ?_⟩
  have hi (x : ℕ) (hx : 0 < x) (i : ℕ) : A348717 (A003961^[i] x) = A348717 x := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', normal_shift (iterate_pos hx i), ih]
  rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact (hi a ha i).symm
  · exact hi b hb i

end PrimeShiftWork

open PrimeShiftWork OMA.S_oeis_a399375

theorem OMA.solution : OMA.R_oeis_a399375_R1.H1 := by
  intro k hk
  refine ⟨normal_two_iff hk, (normal_two_iff (tree_pos k)).trans (tree_prime_iff shift_prime_iff hk),
    ?_, ?_⟩
  · exact (comparable_iff (tree_pos k) hk).trans or_comm
  · intro he
    exact ⟨nonsquare_of_normal hk he, (same_invariants (tree_pos _) hk he).2.symm.trans
      (tree_factor_count k hk)⟩
