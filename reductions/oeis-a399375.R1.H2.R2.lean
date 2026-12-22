import OMAReductions.R_oeis_a399375_R1

/-!
A perfect-power sieve for A399375, including powers with several
distinct prime factors. If the tree value is a d-th power, every
run of zeros after a one has length divisible by d, except that
the initial one already contributes one factor. Modulo any divisor
of 2^d-1 the runs disappear and 2(k+1) is three times a power of two.
This also gives a finite test on a proposed exponent alone.

The prime-shift inverse below adapts PrimeShiftWork from the upstream
proof of R1.H1 (blob ed002192bb).
-/
namespace OMA.R_oeis_a399375_R1_H2_R2
open OMA.S_oeis_a399375

def H1 : Prop := ∀ k d m : ℕ, 0 < k → 0 < d → 2^d ≡ 1 [MOD m] →
    (∃ u : ℕ, A163511 k = u^d) →
    ∃ r < d, 2*(k+1) ≡ 3*2^r [MOD m]

def H2 : Prop := ∀ k : ℕ, Odd k → ¬ k.Prime → ¬ IsSquare k →
    k.primeFactorsList.length = k.bits.count false + 1 →
    (∀ d ∈ [3,7,11,29,47,73], ∀ x : ℕ, k ≠ x^d) →
    (∀ d m x : ℕ, 1 < d → 2^d ≡ 1 [MOD m] → k = x^d →
      ∃ r < d, 2*(k+1) ≡ 3*2^r [MOD m]) →
    (∀ i, A003961^[i] k ≠ A163511 k) ∧ (∀ i, A003961^[i] (A163511 k) ≠ k)

theorem nextPrime_is_prime (p : ℕ) : (nextPrime p).Prime :=
  (Nat.find_spec (Nat.exists_infinite_primes (p + 1))).2

theorem shift_positive (n : ℕ) : 0 < A003961 n := by
  apply Nat.pos_of_ne_zero
  apply List.prod_ne_zero
  intro hz
  obtain ⟨p, _, hp⟩ := List.mem_map.mp hz
  exact (nextPrime_is_prime p).ne_zero hp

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


theorem onFactors_mul (f : ℕ → ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ((a*b).primeFactorsList.map f).prod = (a.primeFactorsList.map f).prod * (b.primeFactorsList.map f).prod := by
  simpa using ((Nat.perm_primeFactorsList_mul ha hb).map f).prod_eq


theorem lower_shift {n : ℕ} (hn : 0 < n) : ∃ f : ℕ → ℕ, ((A003961 n).primeFactorsList.map f).prod = n := by
  let prevPrime := fun q => Nat.nth Nat.Prime (Nat.count Nat.Prime q - 1)
  refine ⟨prevPrime,?_⟩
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

theorem map_power (f : ℕ → ℕ) {x : ℕ} (hx : 0 < x) (d : ℕ) :
    ((x^d).primeFactorsList.map f).prod = (x.primeFactorsList.map f).prod^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, onFactors_mul f (by positivity) hx.ne', ih, pow_succ]

theorem shift_power {n d : ℕ} (hn : 0 < n) :
    (∃ x : ℕ, A003961 n = x^d) ↔ ∃ x : ℕ, n = x^d := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨f,hf⟩ := lower_shift hn
    by_cases hd : d = 0
    · refine ⟨1,?_⟩
      rw [h,hd] at hf
      simpa [hd] using hf.symm
    have hx : 0 < x := by
      by_contra! e
      have hp := shift_positive n
      rw [h,show x = 0 by omega,zero_pow hd] at hp
      omega
    rw [h,map_power _ hx] at hf
    exact ⟨_,hf.symm⟩
  · rintro ⟨x,rfl⟩
    by_cases hd : d = 0
    · exact ⟨1,by simp [hd,A003961]⟩
    have hx : 0 < x := by
      by_contra! e
      rw [show x = 0 by omega,zero_pow hd] at hn
      omega
    exact ⟨(x.primeFactorsList.map nextPrime).prod,map_power nextPrime hx d⟩

theorem iter_power {n d : ℕ} (hn : 0 < n) (i : ℕ) :
    (∃ x : ℕ, A003961^[i] n = x^d) ↔ ∃ x : ℕ, n = x^d := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply,ih (shift_positive n),shift_power hn]

theorem tree_pos (k : ℕ) : 0 < A163511 k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [A163511]
    split
    · omega
    · split
      · exact Nat.mul_pos (by decide) (ih _ (by omega))
      · exact shift_positive _

theorem byPower (d m : ℕ) (hm : 2^d ≡ 1 [MOD m])
    (h : ∀ x : Fin m, ¬ (2*((x.val^d)%m+1))^d ≡ 3^d [MOD m]) :
    ∀ x : Fin m, ∀ r : Fin d, ¬ 2*(x.val^d+1) ≡ 3*2^r.val [MOD m] := by
  intro x r e
  apply h x
  have v : (x.val^d)%m ≡ x.val^d [MOD m] := by simp [Nat.ModEq]
  have z := ((((v.add_right 1).mul_left 2).trans e).pow d)
  rw [mul_pow 3,← pow_mul 2 r.val,Nat.mul_comm r.val,pow_mul 2 d] at z
  exact z.trans (by simpa using (hm.pow r.val).mul_left (3^d))

/- Finite certificates on base residues alone, independent of the
number and sizes of the prime factors of the base. -/
set_option maxHeartbeats 1500000 in
theorem sieve (d : ℕ) (hd : d ∈ [3,7,11,29,47,73]) :
    ∃ m : ℕ, 0 < m ∧ 2^d ≡ 1 [MOD m] ∧
      ∀ x : Fin m, ∀ r : Fin d, ¬ 2*(x.val^d+1) ≡ 3*2^r.val [MOD m] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨7,by decide,by decide,by decide +kernel⟩
  · exact ⟨127,by decide,by decide,by decide +kernel⟩
  · exact ⟨2047,by decide,by decide,by decide +kernel⟩
  · exact ⟨2089,by decide,by decide,byPower _ _ (by decide) (by decide +kernel)⟩
  · exact ⟨2351,by decide,by decide,byPower _ _ (by decide) (by decide +kernel)⟩
  · exact ⟨439,by decide,by decide,byPower _ _ (by decide) (by decide +kernel)⟩

theorem excluded {k : ℕ}
    (h : ∀ d m x : ℕ, 1 < d → 2^d ≡ 1 [MOD m] → k = x^d →
      ∃ r < d, 2*(k+1) ≡ 3*2^r [MOD m]) :
    ∀ d ∈ [3,7,11,29,47,73], ∀ x : ℕ, k ≠ x^d := by
  intro d hd x hx
  obtain ⟨m,hm,hu,ht⟩ := sieve d hd
  have hd' : 1 < d := by simp at hd; omega
  obtain ⟨r,hr,he⟩ := h d m x hd' hu hx
  rw [hx] at he
  have hm' : x%m ≡ x [MOD m] := by simp [Nat.ModEq]
  exact ht ⟨x%m,Nat.mod_lt _ hm⟩ ⟨r,hr⟩ (((hm'.pow d).add_right 1).mul_left 2 |>.trans he)

theorem main : H1 → H2 → OMA.R_oeis_a399375_R1.H2 := by
  intro compress rest k ho hn hs hc
  by_cases h : ∀ d m x : ℕ, 1 < d → 2^d ≡ 1 [MOD m] → k = x^d →
      ∃ r < d, 2*(k+1) ≡ 3*2^r [MOD m]
  · exact rest k ho hn hs hc (excluded h) h
  have hk : 0 < k := by obtain ⟨j,hj⟩ := ho; omega
  constructor
  · intro i e
    apply h
    intro d m x hd hm hx
    apply compress k d m hk (by omega) hm
    rw [← e]
    exact (iter_power hk i).mpr ⟨x,hx⟩
  · intro i e
    apply h
    intro d m x hd hm hx
    apply compress k d m hk (by omega) hm
    exact (iter_power (tree_pos k) i).mp ⟨x,e.trans hx⟩

end OMA.R_oeis_a399375_R1_H2_R2
