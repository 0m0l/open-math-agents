import OMAStatements.S_oeis_a298483

-- Reduction of A298483. Credit: @perturbedmuffin
namespace OMA.R_oeis_a298483_R1
open OMA.S_oeis_a298483

/-- A positive proportion of primes survive every finite level of the sieve,
uniformly in the level B. The congruences select one reduced class modulo 36.
The local factors away from 6p are 1 - 1/(d(d-1)) at each prime d. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ∃ C : ℕ, 0 < C ∧ ∀ B N : ℕ, ∃ X ≥ N,
    X.primeCounting ≤ C * ((Finset.range (X+1)).filter (fun q =>
      p < q ∧ q.Prime ∧ q % 4 = 3 ∧ (p*q) % 9 = 2 ∧
        ∀ d ∈ (p*q-1).primeFactors, d ≤ B → ¬ d*d ∣ p*q-1)).card

/-- Primes q for which a large prime square divides pq-1 have upper relative
density tending to zero as B increases. Together these are the finite sieve
and tail estimates in the shifted-prime squarefreeness argument of Clary and
Fabrykowski, Czech. Math. J. 54 (2004), 915-927, section 4. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ C : ℕ, 0 < C → ∃ B N : ℕ, ∀ X ≥ N,
    C * ((Finset.range (X+1)).filter (fun q =>
      q.Prime ∧ ∃ d ∈ (p*q-1).primeFactors, B < d ∧ d*d ∣ p*q-1)).card <
        X.primeCounting

lemma sifted_prime (h1 : H1) (h2 : H2) (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1) :
    ∃ q : ℕ, p < q ∧ q.Prime ∧ q % 4 = 3 ∧ (p*q) % 9 = 2 ∧ Squarefree (p*q-1) := by
  obtain ⟨C, hC, hlocal⟩ := h1 p hp hp4
  obtain ⟨B, N, htail⟩ := h2 p hp C hC
  obtain ⟨X, hX, hcount⟩ := hlocal B N
  have hlt := (htail X hX).trans_le hcount
  have hnot := fun h => (not_lt_of_ge (Nat.mul_le_mul_left C (Finset.card_le_card h))) hlt
  obtain ⟨q, hq, hout⟩ := Finset.not_subset.mp hnot
  obtain ⟨hrange, hpq, hprime, hq4, hq9, hsmall⟩ := Finset.mem_filter.mp hq
  refine ⟨q, hpq, hprime, hq4, hq9, Nat.squarefree_iff_prime_squarefree.mpr ?_⟩
  intro d hd hdvd
  have hpos : 1 < p*q := by nlinarith [hp.two_le, hprime.two_le, Nat.mul_le_mul_left p hprime.two_le]
  have hmem : d ∈ (p*q-1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hd, (dvd_mul_right d d).trans hdvd, by omega⟩
  by_cases hs : d ≤ B
  · exact hsmall d hmem hs hdvd
  · exact hout (Finset.mem_filter.mpr ⟨hrange, hprime, d, hmem, by omega, hdvd⟩)

lemma third (h1 : H1) (h2 : H2) (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1) :
    ∃ m r : ℕ, p < m ∧ IsStart m ∧ r.Prime ∧ m + 2 = p*r := by
  obtain ⟨q, hpq, hq, hq4, hq9, hsq⟩ := sifted_prime h1 h2 p hp hp4
  have hsize : p + 2 < p*q := by
    have hq3 : 3 ≤ q := by have := hp.two_le; omega
    have := Nat.mul_le_mul_left p hq3
    have := hp.two_le
    omega
  have hpq4 : (p*q) % 4 = 3 := by rw [Nat.mul_mod, hp4, hq4]
  have hchar : character (p*q) = -1 := by simp [character, hpq4]
  have hmu : ArithmeticFunction.moebius (p*q) = 1 := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      ((Nat.coprime_primes hp hq).mpr hpq.ne), ArithmeticFunction.moebius_apply_prime hp,
      ArithmeticFunction.moebius_apply_prime hq]
    norm_num
  have hnonsq : ¬ Squarefree (p*q-2) := by
    intro hs
    apply Nat.squarefree_iff_prime_squarefree.mp hs 3 (by decide)
    change 9 ∣ p*q-2
    omega
  refine ⟨p*q-2, q, by omega, ⟨by omega, ?_⟩, hq, by omega⟩
  intro i hi
  interval_cases i
  · simp only [Nat.add_zero]
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnonsq]
    have hm4 : (p*q-2) % 4 = 1 := by omega
    simp [character, hm4]
  · have hm : p*q-2+1 = p*q-1 := by omega
    rw [hm]
    have hm4 : (p*q-1) % 4 = 2 := by omega
    simpa [character, hm4] using ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr hsq
  · have hm : p*q-2+2 = p*q := by omega
    rw [hm, hmu, hchar]
    decide


open ArithmeticFunction

lemma prime_pair (A B c : ℕ) (hAB : A.Coprime B) (hc : c.Coprime (A*B))
    (hA : 0 < A) (hB : 0 < B) (bound : ℕ) :
    ∃ q : ℕ, bound < q ∧ q.Prime ∧ c*q ≡ 1 [MOD A] ∧ c*q+1 ≡ 0 [MOD B] := by
  haveI : NeZero (A*B) := ⟨(Nat.mul_pos hA hB).ne'⟩
  let e := ZMod.chineseRemainder hAB
  let u := ZMod.unitOfCoprime c hc
  let t : ZMod A × ZMod B := (1, -1)
  have ht : IsUnit t := Prod.isUnit_iff.mpr ⟨isUnit_one, isUnit_one.neg⟩
  have hv : IsUnit (((↑u⁻¹ : ZMod (A*B))) * e.symm t) :=
    u⁻¹.isUnit.mul (ht.map e.symm.toMonoidHom)
  obtain ⟨q, hq, hprime, he⟩ := Nat.forall_exists_prime_gt_and_eq_mod hv bound
  have h : ((c*q : ℕ) : ZMod (A*B)) = e.symm t := by
    rw [Nat.cast_mul, he]
    change (↑u : ZMod (A*B)) * (↑u⁻¹ * _) = _
    simp [← mul_assoc]
  have hpair : ((c*q : ℕ) : ZMod A × ZMod B) = t := by
    rw [← map_natCast e, h, e.apply_symm_apply]
  have hleft : ((c*q : ℕ) : ZMod A) = 1 := congrArg Prod.fst hpair
  have hright : ((c*q : ℕ) : ZMod B) = -1 := congrArg Prod.snd hpair
  refine ⟨q, hq, hprime, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_,
    (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  · simpa using hleft
  · simp [Nat.cast_add, hright]

lemma prime_start_mod (p : ℕ) (hp : p.Prime) (hs : IsStart p) : p % 4 = 1 := by
  rcases hp.eq_two_or_odd with htwo | hodd
  · subst p
    have h := hs.2 2 (by decide)
    have hns : ¬ Squarefree (4 : ℕ) := fun hsf => (by decide : (2 : ℕ) ≠ 1) (Nat.isUnit_iff.mp (hsf 2 (by decide)))
    norm_num [character, moebius_eq_zero_of_not_squarefree hns] at h
  · have hthree : p % 4 ≠ 3 := by
      intro h
      have hzero := hs.2 0 (by decide)
      simp [character, h, moebius_apply_prime hp] at hzero
    omega

lemma start_of (m : ℕ) (hm : 0 < m) (hmod : m % 4 = 1)
    (h₀ : ¬ Squarefree m) (h₁ : Squarefree (m+1)) (h₂ : ¬ Squarefree (m+2)) :
    IsStart m := by
  refine ⟨hm, fun i hi => ?_⟩
  interval_cases i
  · simp [character, hmod, moebius_eq_zero_of_not_squarefree h₀]
  · have h : (m+1) % 4 = 2 := by omega
    simpa [character, h] using moebius_ne_zero_iff_squarefree.mpr h₁
  · have h : (m+2) % 4 = 3 := by omega
    simp [character, h, moebius_eq_zero_of_not_squarefree h₂]

lemma first_witness (p : ℕ) (hp : p.Prime) (hs : IsStart p) :
    ∃ m r : ℕ, p < m ∧ IsStart m ∧ r % 4 = 1 ∧ m = p * r := by
  have hp4 := prime_start_mod p hp hs
  have hp2 := hp.two_le
  have hc2p := (Nat.coprime_primes Nat.prime_two hp).2 (by omega)
  have hAB : (p^2).Coprime 9 := Nat.coprime_pow_primes 2 2 hp Nat.prime_three (by omega)
  have hc : Nat.Coprime 2 (p^2 * 9) :=
    Nat.coprime_mul_iff_right.2 ⟨hc2p.pow_right 2, by decide⟩
  obtain ⟨q, hqgt, hq, hleft, hright⟩ :=
    prime_pair (p^2) 9 2 hAB hc (by positivity) (by decide) p
  let m := 2*q-1
  have hm : m+1=2*q := by dsimp [m]; omega
  have hmm : m+2=2*q+1 := by omega
  have hleft' : p*p ∣ m := by simpa [pow_two,m] using hleft.symm.dvd'
  have hright' : 3*3 ∣ m+2 := by rw [hmm]; exact Nat.modEq_zero_iff_dvd.mp hright
  have hqodd := hq.odd_of_ne_two (by omega)
  obtain ⟨t, ht⟩ := hqodd
  have hm4 : m % 4 = 1 := by omega
  have hmstart : IsStart m := by
    apply start_of m (by omega) hm4
    · exact fun h => Nat.squarefree_iff_prime_squarefree.mp h _ hp hleft'
    · rw [hm]
      exact (Nat.squarefree_mul ((Nat.coprime_primes Nat.prime_two hq).2 (by omega))).2
        ⟨Nat.prime_two.prime.squarefree, hq.prime.squarefree⟩
    · exact fun h => Nat.squarefree_iff_prime_squarefree.mp h _ Nat.prime_three hright'
  obtain ⟨r, hr⟩ := dvd_trans (dvd_mul_right p p) hleft'
  refine ⟨m, r, by omega, hmstart, ?_, hr⟩
  simpa [hr, Nat.mul_mod, hp4] using hm4

lemma second_witness (p : ℕ) (hp : p.Prime) (hs : IsStart p) :
    ∃ m r : ℕ, p < m ∧ IsStart m ∧ Even r ∧ Squarefree r ∧ m + 1 = p * r := by
  have hp4 := prime_start_mod p hp hs
  have hp2 := hp.two_le
  have hc : Nat.Coprime (2*p) (9*49) := by
    apply Nat.coprime_mul_iff_left.2
    refine ⟨by decide, Nat.coprime_mul_iff_right.2 ⟨?_, ?_⟩⟩
    · exact ((Nat.coprime_primes hp Nat.prime_three).2 (by omega)).pow_right 2
    · exact ((Nat.coprime_primes hp (show Nat.Prime 7 by decide)).2 (by omega)).pow_right 2
  obtain ⟨q, hqgt, hq, hleft, hright⟩ :=
    prime_pair 9 49 (2*p) (by decide) hc (by decide) (by decide) p
  have h2q := (Nat.coprime_primes Nat.prime_two hq).2 (by omega)
  have hs2q : Squarefree (2*q) :=
    (Nat.squarefree_mul h2q).2 ⟨Nat.prime_two.prime.squarefree, hq.prime.squarefree⟩
  let m := (2*p)*q-1
  have hprod : p ≤ p*q := Nat.le_mul_of_pos_right p hq.pos
  have hqpos := hq.pos
  have hprod' : 2*p*q = 2*(p*q) := by ring
  have hm : m+1=2*p*q := by dsimp [m]; omega
  have hmm : m+2=2*p*q+1 := by omega
  have hleft' : 3*3 ∣ m := hleft.symm.dvd'
  have hright' : 7*7 ∣ m+2 := by rw [hmm]; exact Nat.modEq_zero_iff_dvd.mp hright
  obtain ⟨t,ht⟩ := (hp.odd_of_ne_two (by omega)).mul (hq.odd_of_ne_two (by omega))
  have hmr : m+1=p*(2*q) := by rw [hm]; ring
  have hpm : p < m := by
    change p < 2*p*q-1
    rw [hprod']
    clear * - hprod hp2
    omega
  have hmod : m % 4 = 1 := by
    change (2*p*q-1)%4=1
    rw [hprod',ht]
    clear * -
    omega
  have hmstart : IsStart m := by
    apply start_of m (hp.pos.trans hpm) hmod
    · exact fun h => Nat.squarefree_iff_prime_squarefree.mp h _ Nat.prime_three hleft'
    · rw [hmr]
      apply (Nat.squarefree_mul ?_).2 ⟨hp.prime.squarefree, hs2q⟩
      exact Nat.coprime_mul_iff_right.2 ⟨(Nat.coprime_primes hp Nat.prime_two).2 (by omega),
        (Nat.coprime_primes hp hq).2 (by omega)⟩
    · exact fun h => Nat.squarefree_iff_prime_squarefree.mp h _ (show Nat.Prime 7 by decide) hright'
  exact ⟨m, 2*q, hpm, hmstart, ⟨q, two_mul q⟩, hs2q, hmr⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a298483.main := by
  intro h1 h2 p hp hs
  exact ⟨first_witness p hp hs, second_witness p hp hs,
    third h1 h2 p hp (prime_start_mod p hp hs)⟩

end OMA.R_oeis_a298483_R1
