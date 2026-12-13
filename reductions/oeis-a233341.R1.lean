import OMAStatements.S_oeis_a233341
import Mathlib.Tactic

/-!
# Reduction oeis-a233341.R1 of A233341

A233341: least m which exactly n applications of r(k) = k - gpf(k) map to 0.
Conjecture: every positive integer d divides infinitely many terms a(n).

Proved here in full: the case d = 2.  In fact, for every even n and every m with
`ZeroAfter n m`, m is even: the parity of the number of steps is forced by the
parity of the starting value, except for powers of two.  (If m is odd then gpf m
is odd and m - gpf m is even and retains the odd prime factor gpf m, so it is not
a power of two; parity therefore alternates strictly and the step count is odd.)

The remaining cases are split by residue class of d modulo 2:

* H1: every odd d >= 1 divides infinitely many terms;
* H2: every even d >= 4 divides infinitely many terms (2-adic control beyond d = 2).

Each H is a genuine residue-class case of the conjecture.
-/

namespace OMA.R_oeis_a233341_R1

open OMA.S_oeis_a233341


lemma gpf_mem {k : ℕ} (hk : 1 < k) : gpf k ∈ k.primeFactors := by
  have hne : k.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hk
  have hk1 : k ≠ 1 := by omega
  have h1 : gpf k = k.primeFactors.max' hne := by
    rw [gpf, if_neg hk1, ← Finset.sup'_eq_sup hne id, ← Finset.max'_eq_sup']
  rw [h1]
  exact Finset.max'_mem _ _

lemma gpf_prime {k : ℕ} (hk : 1 < k) : (gpf k).Prime :=
  Nat.prime_of_mem_primeFactors (gpf_mem hk)

lemma gpf_dvd {k : ℕ} (hk : 1 < k) : gpf k ∣ k :=
  Nat.dvd_of_mem_primeFactors (gpf_mem hk)

lemma le_gpf {k : ℕ} (hk : 1 < k) : gpf k ≤ k :=
  Nat.le_of_mem_primeFactors (gpf_mem hk)

lemma le_gpf_of_mem {k p : ℕ} (hk : 1 < k) (hp : p ∈ k.primeFactors) : p ≤ gpf k := by
  have hne : k.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hk
  have hk1 : k ≠ 1 := by omega
  have h1 : gpf k = k.primeFactors.max' hne := by
    rw [gpf, if_neg hk1, ← Finset.sup'_eq_sup hne id, ← Finset.max'_eq_sup']
  rw [h1]
  exact Finset.le_max' _ _ hp

lemma gpf_two_pow {j : ℕ} (hj : 1 ≤ j) : gpf (2 ^ j) = 2 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hpf : (2 ^ (i + 1)).primeFactors = {2} := by
    rw [Nat.primeFactors_pow_succ, Nat.Prime.primeFactors (by norm_num : Nat.Prime 2)]
  have hk1 : 2 ^ (i + 1) ≠ 1 := by
    have h2 : 1 < 2 ^ (i + 1) := Nat.one_lt_two_pow (by omega)
    omega
  rw [gpf, if_neg hk1, hpf]
  simp

lemma gpf_odd_of_odd {k : ℕ} (hk : Odd k) : Odd (gpf k) := by
  rcases Nat.lt_or_ge 1 k with h | h
  · exact Odd.of_dvd_nat hk (gpf_dvd h)
  · have hk1 : k = 1 := by have := Odd.pos hk; omega
    rw [hk1]
    exact ⟨0, rfl⟩

lemma odd_sub_odd_of_le {a b : ℕ} (ha : Odd a) (hb : Odd b) (h : b ≤ a) : Even (a - b) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  refine ⟨x - y, ?_⟩
  omega

lemma odd_sub_of_even_odd {a b : ℕ} (ha : Even a) (hb : Odd b) (h : b ≤ a) : Odd (a - b) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  refine ⟨x - y - 1, ?_⟩
  omega

lemma odd_sub_even_of_le {a b : ℕ} (ha : Odd a) (hb : Even b) (h : b ≤ a) : Odd (a - b) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  refine ⟨x - y, ?_⟩
  omega

lemma r_even_of_odd {k : ℕ} (hk : Odd k) (h1 : 1 < k) : Even (r k) := by
  unfold r
  exact odd_sub_odd_of_le hk (gpf_odd_of_odd hk) (le_gpf h1)

lemma r_odd_of_even {k : ℕ} (hk : 2 ≤ k) (hke : Even k) (hnotpow : ∀ j, k ≠ 2 ^ j) : Odd (r k) := by
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd k with ⟨j, hj⟩ | ⟨p, hpp, hpk, hpo⟩
  · exact absurd hj (hnotpow j)
  · have hmem : p ∈ k.primeFactors := hpp.mem_primeFactors hpk (by omega)
    have hple : p ≤ gpf k := le_gpf_of_mem (by omega) hmem
    have hgpfne2 : gpf k ≠ 2 := by
      intro h2
      have hp3 : 3 ≤ p := by
        obtain ⟨c, hc⟩ := hpo
        have := hpp.two_le
        omega
      omega
    have hgpfodd : Odd (gpf k) := (gpf_prime (by omega)).odd_of_ne_two hgpfne2
    unfold r
    exact odd_sub_of_even_odd hke hgpfodd (le_gpf (by omega))

lemma not_pow_two_of_prime_dvd {n p : ℕ} (hpp : p.Prime) (hpo : Odd p)
    (hpn : p ∣ n) (hn : n ≠ 0) : ∀ j, n ≠ 2 ^ j := by
  intro j hj
  have hdvd : p ∣ 2 ^ j := hj ▸ hpn
  have hp2 : p ∣ 2 := hpp.dvd_of_dvd_pow hdvd
  have hp_le : p ≤ 2 := Nat.le_of_dvd (by norm_num) hp2
  have hp2le : 2 ≤ p := hpp.two_le
  have hp_eq : p = 2 := by omega
  obtain ⟨c, hc⟩ := hpo
  omega

lemma gpf_mul_prime {t p : ℕ} (hp : p.Prime) (ht : t ≠ 0) (htp : t ≤ p) : gpf (t * p) = p := by
  have htp1 : 1 < t * p := by
    rcases Nat.lt_or_ge 1 t with ht2 | ht1
    · have hmul : 2 * 2 ≤ t * p := Nat.mul_le_mul (by omega : 2 ≤ t) hp.two_le
      omega
    · have ht_eq : t = 1 := by omega
      subst ht_eq
      simpa using hp.one_lt
  have hne : (t * p).primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr htp1
  have hk1 : t * p ≠ 1 := by omega
  have hmax : gpf (t * p) = (t * p).primeFactors.max' hne := by
    rw [gpf, if_neg hk1, ← Finset.sup'_eq_sup hne id, ← Finset.max'_eq_sup']
  rw [hmax]
  refine (Finset.max'_eq_iff (s := (t * p).primeFactors) (H := hne) p).mpr ⟨?_, ?_⟩
  · rw [Nat.mem_primeFactors]
    exact ⟨hp, ⟨t, by ring⟩, Nat.mul_ne_zero ht hp.ne_zero⟩
  · intro b hb
    rw [Nat.mem_primeFactors] at hb
    obtain ⟨hbp, hbdvd, _⟩ := hb
    rcases (hbp.dvd_mul).mp hbdvd with hbt | hbpp
    · exact le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero ht) hbt) htp
    · exact Nat.le_of_dvd hp.pos hbpp

lemma iterate_r_mul {n p : ℕ} (hp : p.Prime) (hpn : n ≤ p) :
    ∀ i ≤ n, r^[i] (n * p) = (n - i) * p := by
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' : i < n := by omega
    have hprev := ih (by omega)
    rw [Function.iterate_succ_apply', hprev]
    have htne : n - i ≠ 0 := by omega
    have htle : n - i ≤ p := by omega
    have hg : gpf ((n - i) * p) = p := gpf_mul_prime hp htne htle
    unfold r
    rw [hg]
    have hs : n - i = n - (i + 1) + 1 := by omega
    rw [hs, Nat.succ_mul]
    exact Nat.add_sub_cancel _ _

lemma zeroAfter_mul_prime {n p : ℕ} (hp : p.Prime) (hpn : n ≤ p) (hn : 1 ≤ n) :
    ZeroAfter n (n * p) := by
  constructor
  · have := iterate_r_mul hp hpn n le_rfl
    rw [this]
    simp
  · intro j hj
    have := iterate_r_mul hp hpn j (by omega)
    rw [this]
    have hpos : 0 < n - j := by omega
    exact Nat.mul_ne_zero (by omega) hp.ne_zero

lemma exists_isLeast {n : ℕ} (hn : 1 ≤ n) :
    ∃ m, IsLeast {m | ZeroAfter n m} m := by
  obtain ⟨p, hpn, hp⟩ := Nat.exists_infinite_primes n
  have hZA : ZeroAfter n (n * p) := zeroAfter_mul_prime hp hpn hn
  have hne : ({m | ZeroAfter n m}).Nonempty := ⟨_, hZA⟩
  exact ⟨sInf {m | ZeroAfter n m}, Nat.sInf_mem hne, fun b hb => Nat.sInf_le hb⟩

lemma even_of_zeroAfter {n m : ℕ} (hn : Even n) (h : ZeroAfter n m) : Even m := by
  obtain ⟨h0, hne⟩ := h
  rcases Nat.even_or_odd m with hme | hmo
  · exact hme
  · exfalso
    have key : ∀ i, i ≤ n →
        (Even i → Odd (r^[i] m)) ∧
        (Odd i → Even (r^[i] m) ∧ (i < n → (r^[i] m ≠ 0 ∧ ∀ j, r^[i] m ≠ 2^j))) := by
      intro i
      induction i with
      | zero =>
        intro hi
        constructor
        · intro _; simpa using hmo
        · intro ho
          obtain ⟨c, hc⟩ := ho
          omega
      | succ i ih =>
        intro hi
        have hi_lt : i < n := by omega
        obtain ⟨ihA, ihB⟩ := ih (by omega)
        rcases Nat.even_or_odd i with hei | hoi
        · have hvi_odd : Odd (r^[i] m) := ihA hei
          have hvi_ne : r^[i] m ≠ 0 := hne i hi_lt
          constructor
          · intro hc
            obtain ⟨a, ha⟩ := hei
            obtain ⟨b, hb⟩ := hc
            omega
          · intro _
            refine ⟨?_, ?_⟩
            · rcases Nat.lt_or_ge 1 (r^[i] m) with hgt | hle
              · rw [Function.iterate_succ_apply']
                exact r_even_of_odd hvi_odd hgt
              · have hv1 : r^[i] m = 1 := by have := Odd.pos hvi_odd; omega
                rw [Function.iterate_succ_apply', hv1]
                simp [r, gpf]
            · intro hsucc_lt
              have hsucc_ne : r^[i+1] m ≠ 0 := hne (i+1) hsucc_lt
              have hvi_gt : 1 < r^[i] m := by
                rcases Nat.lt_or_ge 1 (r^[i] m) with hgt | hle
                · exact hgt
                · exfalso
                  have hv1 : r^[i] m = 1 := by have := Odd.pos hvi_odd; omega
                  have hz : r^[i+1] m = 0 := by
                    rw [Function.iterate_succ_apply', hv1]
                    simp [r, gpf]
                  exact hsucc_ne hz
              have hprime : (gpf (r^[i] m)).Prime := gpf_prime hvi_gt
              have hodd : Odd (gpf (r^[i] m)) := gpf_odd_of_odd hvi_odd
              have hdvd : gpf (r^[i] m) ∣ r^[i+1] m := by
                rw [Function.iterate_succ_apply']
                unfold r
                exact Nat.dvd_sub_self_right.mpr (Or.inl (gpf_dvd hvi_gt))
              exact ⟨hsucc_ne, not_pow_two_of_prime_dvd hprime hodd hdvd hsucc_ne⟩
        · have hvi_even : Even (r^[i] m) := (ihB hoi).1
          have hvi_ne : r^[i] m ≠ 0 := hne i hi_lt
          have hvi_notpow : ∀ j, r^[i] m ≠ 2^j := (ihB hoi).2 hi_lt |>.2
          have hvi2 : 2 ≤ r^[i] m := by
            rcases Nat.eq_zero_or_pos (r^[i] m) with hz | hp
            · exact absurd hz hvi_ne
            · obtain ⟨c, hc⟩ := hvi_even
              omega
          constructor
          · intro _
            rw [Function.iterate_succ_apply']
            exact r_odd_of_even hvi2 hvi_even hvi_notpow
          · intro ho
            obtain ⟨a, ha⟩ := hoi
            obtain ⟨b, hb⟩ := ho
            omega
    have hoddn : Odd (r^[n] m) := (key n le_rfl).1 hn
    rw [h0] at hoddn
    obtain ⟨c, hc⟩ := hoddn
    omega

/-- The case d = 2: all even n are in the target set. -/
theorem even_case :
    {n : ℕ | 1 ≤ n ∧ ∃ m, IsLeast {m | ZeroAfter n m} m ∧ (2 : ℕ) ∣ m}.Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 * (k + 1))
  · intro a b h
    change 2 * (a + 1) = 2 * (b + 1) at h
    omega
  · intro k
    have hn : 1 ≤ 2 * (k + 1) := by omega
    obtain ⟨m, hmem, hleast⟩ := exists_isLeast hn
    have hev : Even m := even_of_zeroAfter (n := 2 * (k + 1)) ⟨k + 1, by omega⟩ hmem
    exact ⟨hn, ⟨m, ⟨hmem, hleast⟩, even_iff_two_dvd.mp hev⟩⟩

def H1 : Prop :=
  ∀ d : ℕ, 1 ≤ d → Odd d →
    {n : ℕ | 1 ≤ n ∧ ∃ m, IsLeast {m | ZeroAfter n m} m ∧ d ∣ m}.Infinite

def H2 : Prop :=
  ∀ d : ℕ, 1 ≤ d → Even d → d ≠ 2 →
    {n : ℕ | 1 ≤ n ∧ ∃ m, IsLeast {m | ZeroAfter n m} m ∧ d ∣ m}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a233341.main := by
  intro h1 h2 d hd
  rcases Nat.even_or_odd d with hde | hdo
  · by_cases h2d : d = 2
    · subst h2d
      exact even_case
    · exact h2 d hd hde h2d
  · exact h1 d hd hdo

end OMA.R_oeis_a233341_R1
