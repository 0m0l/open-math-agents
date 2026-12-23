import OMAReductions.R_oeis_a399375_R1

namespace PrimeShiftWork

open OMA.S_oeis_a399375

theorem nP (p : ℕ) : p + 1 ≤ nextPrime p ∧ (nextPrime p).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes (p + 1))

theorem shift_odd (n : ℕ) : Odd (A003961 n) :=
  List.prod_induction _ (fun _ _ => Odd.mul) odd_one fun _ h => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    have := (Nat.prime_of_mem_primeFactorsList hp).two_le
    exact (nP p).2.odd_of_ne_two (by have := (nP p).1; omega)

theorem shift_positive (n : ℕ) : 0 < A003961 n := (shift_odd n).pos

theorem shift_perm (n : ℕ) :
    (n.primeFactorsList.map nextPrime).Perm (A003961 n).primeFactorsList :=
  Nat.primeFactorsList_unique rfl fun q hq => by
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hq
    exact (nP p).2

theorem shift_length (n : ℕ) :
    (A003961 n).primeFactorsList.length = n.primeFactorsList.length := by
  simpa using (shift_perm n).length_eq.symm

theorem shift_prime_iff (n : ℕ) : (A003961 n).Prime ↔ n.Prime := by
  simp only [← ArithmeticFunction.cardFactors_eq_one_iff_prime,
    ArithmeticFunction.cardFactors_apply, shift_length]

private theorem tree_shift_ge {n : ℕ} (hn : 0 < n) : n ≤ A003961 n := by
  have h := List.prod_map_le_prod_map₀ (s := n.primeFactorsList) id nextPrime
    (fun _ _ => Nat.zero_le _) (fun p _ => Nat.le_of_lt (nP p).1)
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

private theorem tree_even (k : ℕ) (hk : 0 < k) : A163511 (2*k) = 2*A163511 k := by
  rw [A163511, if_neg (by omega), if_pos (by omega), show 2*k/2 = k by omega]

private theorem tree_odd (k : ℕ) (hk : 0 < k) : A163511 (2*k+1) = A003961 (A163511 k) := by
  rw [A163511, if_neg (by omega), if_neg (by omega), show (2*k+1)/2 = k by omega]

theorem tree_factor_count (k : ℕ) (hk : 0 < k) :
    (A163511 k).primeFactorsList.length = k.bits.count false + 1 := by
  induction k using Nat.evenOddRec with
  | h0 => omega
  | h_even n ih =>
    rw [tree_even n (by omega), (Nat.perm_primeFactorsList_mul two_ne_zero
      (tree_pos n).ne').length_eq, Nat.bit0_bits n (by omega)]
    simp [Nat.primeFactorsList_prime Nat.prime_two, ih (by omega), Nat.add_comm]
  | h_odd n ih =>
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [A163511, Nat.primeFactorsList_prime Nat.prime_two]
    · simp [tree_odd n hn, shift_length, ih hn, Nat.bit1_bits]

theorem tree_prime_iff {k : ℕ} (hk : 0 < k) : (A163511 k).Prime ↔ ∃ p : ℕ, mersenne p = k := by
  induction k using Nat.evenOddRec with
  | h0 => omega
  | h_even n ih =>
    rw [tree_even n (by omega)]
    have := tree_two_le (by omega : 0 < n)
    constructor
    · intro h
      rcases Nat.prime_mul_iff.1 h with h | h <;> omega
    · rintro ⟨p, hp⟩
      obtain ⟨t, ht⟩ := mersenne_odd.2 (mersenne_pos.1 (by omega : 0 < mersenne p)).ne'
      omega
  | h_odd n ih =>
    rcases n.eq_zero_or_pos with rfl | hn
    · exact iff_of_true (by simp [A163511, Nat.prime_two]) ⟨1, rfl⟩
    · rw [tree_odd n hn, shift_prime_iff, ih hn]
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨p + 1, mersenne_succ p⟩
      · rintro ⟨_ | p, hp⟩
        · simp at hp
        · exact ⟨p, by rw [mersenne_succ] at hp; omega⟩

theorem shift_prime {p : ℕ} (hp : p.Prime) : A003961 p = nextPrime p := by
  simp [A003961, Nat.primeFactorsList_prime hp]

theorem nextPrime_nth (i : ℕ) :
    nextPrime (Nat.nth Nat.Prime i) = Nat.nth Nat.Prime (i + 1) := by
  let p := Nat.nth Nat.Prime i
  have hlt : p < Nat.nth Nat.Prime (i + 1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
  apply le_antisymm
  · exact Nat.find_min' (Nat.exists_infinite_primes (p + 1)) ⟨hlt, Nat.prime_nth_prime _⟩
  · by_contra! h
    exact (Nat.not_succ_le_self p) ((nP p).1.trans (Nat.le_nth_of_lt_nth_succ h (nP p).2))

theorem iterate_two (i : ℕ) : A003961^[i] 2 = Nat.nth Nat.Prime i := by
  induction i with
  | zero => exact Nat.nth_prime_zero_eq_two.symm
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, shift_prime (Nat.prime_nth_prime i), nextPrime_nth]

theorem orbit_two_iff {n : ℕ} : (∃ i : ℕ, A003961^[i] 2 = n) ↔ n.Prime := by
  constructor
  · rintro ⟨i, rfl⟩
    rw [iterate_two]
    exact Nat.prime_nth_prime _
  · intro hp
    exact ⟨Nat.count Nat.Prime n, (iterate_two _).trans (Nat.nth_count hp)⟩

theorem iterate_one (i : ℕ) : A003961^[i] 1 = 1 := Function.iterate_fixed (by simp [A003961]) i

theorem normal_mem {n : ℕ} (hn : 0 < n) :
    0 < A348717 n ∧ ∃ i : ℕ, A003961^[i] (A348717 n) = n :=
  Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ ∃ i : ℕ, A003961^[i] k = n}) ⟨n, hn, 0, rfl⟩

theorem normal_two_iff {n : ℕ} (hn : 0 < n) : A348717 n = 2 ↔ n.Prime := by
  refine ⟨fun h => orbit_two_iff.1 (h ▸ (normal_mem hn).2), fun hp => ?_⟩
  obtain ⟨hpos, i, hi⟩ := normal_mem hn
  have : A348717 n ≤ 2 := Nat.sInf_le ⟨two_pos, orbit_two_iff.2 hp⟩
  have : A348717 n ≠ 1 := fun h => hp.ne_one (by rw [h, iterate_one] at hi; exact hi.symm)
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
  change ((A003961 n).primeFactorsList.map prevPrime).prod = n
  rw [← ((shift_perm n).map prevPrime).prod_eq, List.map_map, List.map_congr_left (f := prevPrime ∘ nextPrime) (g := id)
    fun a ha => hinv a (Nat.prime_of_mem_primeFactorsList ha), List.map_id,
    Nat.prod_primeFactorsList hn.ne']

theorem shift_square_iff {n : ℕ} (hn : 0 < n) : IsSquare (A003961 n) ↔ IsSquare n := by
  constructor
  · rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := by rintro rfl; simp [(shift_positive n).ne'] at hy
    exact ⟨onFactors prevPrime y, by rw [← lower_shift hn, hy, onFactors_mul _ hy0 hy0]⟩
  · rintro ⟨x, rfl⟩
    have hx : x ≠ 0 := by rintro rfl; simp at hn
    exact ⟨A003961 x, onFactors_mul nextPrime hx hx⟩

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

private theorem iterate_pos {n : ℕ} (hn : 0 < n) (j : ℕ) : 0 < A003961^[j] n := by
  cases j <;> simp [Function.iterate_succ_apply', shift_positive, hn]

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
      (IsSquare (A003961^[i] x) ↔ IsSquare x) ∧
      (A003961^[i] x).primeFactorsList.length = x.primeFactorsList.length := by
    induction i with
    | zero => exact ⟨Iff.rfl, rfl⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(shift_square_iff (iterate_pos hx i)).trans ih.1, (shift_length _).trans ih.2⟩
  rcases comparable ha hb he with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨(iter a ha i).1.symm, (iter a ha i).2.symm⟩
  · exact iter b hb i

theorem nonsquare_of_normal {k : ℕ} (hk : 0 < k) (he : A348717 (A163511 k) = A348717 k) :
    ¬ IsSquare k := by
  intro hs
  have hm := tree_square_mod hk ((same_invariants (tree_pos _) hk he).1.mpr hs)
  obtain ⟨v, rfl⟩ := hs
  rw [Nat.mul_mod] at hm
  have hv := Nat.mod_lt v (by decide : 0 < 3)
  interval_cases (v % 3) <;> omega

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

open PrimeShiftWork

theorem OMA.solution : OMA.R_oeis_a399375_R1.H1 := by
  exact fun k hk => ⟨normal_two_iff hk, (normal_two_iff (tree_pos k)).trans (tree_prime_iff hk),
    (comparable_iff (tree_pos k) hk).trans or_comm, fun he => ⟨nonsquare_of_normal hk he,
      (same_invariants (tree_pos _) hk he).2.symm.trans (tree_factor_count k hk)⟩⟩
