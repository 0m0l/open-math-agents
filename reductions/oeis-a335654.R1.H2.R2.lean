import OMAReductions.R_oeis_a335654_R1
import Mathlib

/-!
OEIS A335654. A second reduction of divisibility by nine.
Credit: @NIGHTPURI

Choose boxes through 3 and 1, with respective diagonals w and z. If 9
does not divide m, then 3 does not divide w, and w has a prime factor
p > 3 congruent to 5 or 7 modulo 8. The unit box cannot use only the
primes 2, 3, p. In particular this rules out all supports with at most
one prime above 3, with no bound on any exponent (two_outside_primes).

The new split tracks *where* a second outside prime has to occur. It
can be on z. Otherwise z is three times an even power of p, is 3 mod
16 and a second prime occurs on an even leg of the unit box. A key
observation is that every integer root of z is 1 or 3 mod 8. To show
this, square roots suffice, since odd powers preserve odd residues
mod 8. No upper bound on a coindex and no split on 7 are needed.

This uses the original statement by @SudharsanAnimations and the
divisibility reduction by @perturbedmuffin (#146706). See also
@green87945 (#215459) for earlier work with the unit box. The use of
odd parts of sums and differences is related to @Valdemar1703's
#328978. There is no dependency on a pending PR.
-/

namespace OMA.R_oeis_a335654_R1_H2_R2
open OMA.S_oeis_a335654

/-- The two diagonals have distinct outside prime divisors. -/
def H1 : Prop :=
  ∀ m w z p q : ℕ, 0 < m → 3 ∣ m → ¬ 9 ∣ m →
    w ∣ m → ¬ 3 ∣ w → (w % 8 = 5 ∨ w % 8 = 7) →
    p.Prime → 3 < p → p ∣ w → (p % 8 = 5 ∨ p % 8 = 7) →
    (∃ u v : ℕ, 0 < u ∧ u < v ∧ 2 ∣ u ∧ 2 ∣ v ∧ u ∣ m ∧ v ∣ m ∧ w ^ 2 = 3 ^ 2 + u ^ 2 + v ^ 2) →
    z ∣ m → (∀ r n : ℕ, 0 < n → z = r ^ n → r % 8 = 1 ∨ r % 8 = 3) →
    q.Prime → 3 < q → q ∣ z → q ≠ p →
    (∃ x y : ℕ, 0 < x ∧ x < y ∧ 2 ∣ x ∧ 2 ∣ y ∧ x ∣ m ∧ y ∣ m ∧ z ^ 2 = 1 ^ 2 + x ^ 2 + y ^ 2) →
    ∃ e ∈ quadElems m, ∃ f : ℕ, f ∣ m ∧ f < e ∧ f ∉ quadElems m

/-- The unit diagonal has only the prime p besides 3. A second
outside prime must occur on at least one of the two even legs. -/
def H2 : Prop :=
  ∀ m w z p k : ℕ, 0 < m → 3 ∣ m → ¬ 9 ∣ m →
    w ∣ m → ¬ 3 ∣ w → (w % 8 = 5 ∨ w % 8 = 7) →
    p.Prime → 3 < p → p ∣ w → (p % 8 = 5 ∨ p % 8 = 7) →
    (∃ u v : ℕ, 0 < u ∧ u < v ∧ 2 ∣ u ∧ 2 ∣ v ∧ u ∣ m ∧ v ∣ m ∧ w ^ 2 = 3 ^ 2 + u ^ 2 + v ^ 2) →
    z ∣ m → 0 < k → z = 3 * p ^ (2 * k) → z % 16 = 3 →
    (∃ x y : ℕ, 0 < x ∧ x < y ∧ x % 4 = 2 ∧ y % 4 = 2 ∧ ¬ 3 ∣ x ∧ ¬ 3 ∣ y ∧
      x ∣ m ∧ y ∣ m ∧ z ^ 2 = 1 ^ 2 + x ^ 2 + y ^ 2 ∧
      ∃ q : ℕ, q.Prime ∧ 3 < q ∧ q ∣ x * y ∧ q ≠ p) →
    ∃ e ∈ quadElems m, ∃ f : ℕ, f ∣ m ∧ f < e ∧ f ∉ quadElems m

lemma sq3 (x : ℕ) : x ^ 2 % 3 = if 3 ∣ x then 0 else 1 := by
  have : ∀ i : Fin 3, i.val ^ 2 % 3 = if i.val = 0 then 0 else 1 := by decide
  have e := this ⟨x % 3, by omega⟩
  rw [Nat.pow_mod]
  simp only [Nat.dvd_iff_mod_eq_zero]
  exact e

lemma sq4 (x : ℕ) : x ^ 2 % 4 = if 2 ∣ x then 0 else 1 := by
  have : ∀ i : Fin 4, i.val ^ 2 % 4 = if 2 ∣ i.val then 0 else 1 := by decide
  rw [Nat.pow_mod]
  have e : (x % 4) ^ 2 % 4 = if 2 ∣ x % 4 then 0 else 1 := this ⟨x % 4, by omega⟩
  simpa only [show 2 ∣ x % 4 ↔ 2 ∣ x by omega] using e

lemma sum_mod4 (x y : ℕ) : (x ^ 2 + y ^ 2) % 4 ≠ 3 := by
  have f : ∀ i j : Fin 4, (i.val ^ 2 + j.val ^ 2) % 4 ≠ 3 := by decide
  have h := f ⟨x % 4, by omega⟩ ⟨y % 4, by omega⟩
  simpa only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod] using h

/-- Transfer a sum of two squares to a factor when the two factors
share no prime congruent to three modulo four. -/
lemma norm_part {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (H : ∀ q : ℕ, q.Prime → q % 4 = 3 → q ∣ a → ¬ q ∣ b)
    (h : (∃ X Y : ℕ, (a * b) = X ^ 2 + Y ^ 2)) : (∃ X Y : ℕ, a = X ^ 2 + Y ^ 2) := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro q hq h3
  have hpr := Nat.prime_of_mem_primeFactors hq
  have hdiv := Nat.dvd_of_mem_primeFactors hq
  have : Fact q.Prime := ⟨hpr⟩
  have hh : q ∈ (a * b).primeFactors := Nat.mem_primeFactors.mpr
    ⟨hpr, dvd_mul_of_dvd_left hdiv _, by positivity⟩
  have ht := Nat.eq_sq_add_sq_iff.mp h q hh h3
  rwa [padicValNat.mul (by omega) (by omega), padicValNat.eq_zero_of_not_dvd
    (H q hpr h3 hdiv), add_zero] at ht

lemma factor_not_three {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (H : ∀ q : ℕ, q.Prime → q % 4 = 3 → q ∣ a → ¬ q ∣ b)
    (h : (∃ X Y : ℕ, (4 * a * b) = X ^ 2 + Y ^ 2)) : a % 4 ≠ 3 := by
  have cop (q : ℕ) (hp : q.Prime) (hr : q % 4 = 3) (hq : q ∣ a) : ¬ q ∣ 4 * b := by
    intro h'
    apply H q hp hr hq
    apply (hp.dvd_mul.mp h').resolve_left
    intro h4
    have h2 : q ∣ 2 := hp.dvd_of_dvd_pow (n := 2) h4
    have := Nat.le_of_dvd (by decide : 0 < 2) h2
    omega
  rw [show 4 * a * b = a * (4 * b) by ring] at h
  obtain ⟨x, y, e⟩ := norm_part ha (by positivity) cop h
  rw [e]
  exact sum_mod4 x y

theorem diagonal_class {r w : ℕ} (hr : r = 1 ∨ r = 3) (hw : r < w)
    (ho : w % 2 = 1) (h3 : r = 1 ∨ ¬ 3 ∣ w) (h : (∃ X Y : ℕ, (w ^ 2 - r ^ 2) = X ^ 2 + Y ^ 2)) :
    (r = 1 ∧ (w % 8 = 1 ∨ w % 8 = 3)) ∨ (r = 3 ∧ (w % 8 = 5 ∨ w % 8 = 7)) := by
  let a := (w - r)/2
  let b := (w + r)/2
  have ha : 0 < a := by unfold a; omega
  have hb : 0 < b := by unfold b; omega
  have hab : a + r = b := by unfold a b; omega
  have hw' : a + b = w := by unfold a b; omega
  have en : w ^ 2 - r ^ 2 = 4 * a * b := by
    have e : w ^ 2 = 4 * a * b + r ^ 2 := by rw [← hw', ← hab]; ring
    rw [e, Nat.add_sub_cancel]
  rw [en] at h
  have cop (q : ℕ) (hp : q.Prime) (_ : q % 4 = 3) (hqa : q ∣ a) (hqb : q ∣ b) : False := by
    have hmo : q ∣ r := (Nat.dvd_add_iff_right hqa).mpr (by rwa [hab])
    rcases hr with rfl|rfl
    · exact hp.not_dvd_one hmo
    have := (Nat.dvd_prime Nat.prime_three).mp hmo
    have he := hp.two_le
    have eq : q = 3 := by omega
    have hw3 : q ∣ w := hw' ▸ (dvd_add hqa hqb)
    subst q
    omega
  have han := factor_not_three ha hb cop h
  rw [show 4 * a * b = 4 * b * a by ring] at h
  have hbn := factor_not_three hb ha (fun q hq hq' hqb hqa => cop q hq hq' hqa hqb) h
  have aux : a = 4 * (a/4) + a % 4 := by omega
  have hb' : b = 4 * (a/4) + a % 4 + r := by omega
  have e : w = 8 * (a/4) + 2 * (a % 4) + r := by omega
  have hl : a % 4≤2 := by omega
  rcases hr with rfl | rfl <;> interval_cases a % 4 <;> omega

lemma square_odd_eight {a : ℕ} (ha : a % 2 = 1) : (a % 8) * (a % 8) % 8 = 1 := by
  have H : ∀ x : Fin 8, x.val % 2 = 1 → x.val * x.val % 8 = 1 := by decide
  exact H ⟨a % 8, by omega⟩ (by change a % 8 % 2 = 1; omega)

lemma power_eight {p : ℕ} (hp : p % 2 = 1) (n : ℕ) :
    p ^ n % 8 = if 2 ∣ n then 1 else p % 8 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases he : 2 ∣ k
    · rw [if_pos he, if_neg (show ¬ 2 ∣ k + 1 by omega), one_mul, Nat.mod_mod]
    · rw [if_neg he, if_pos (show 2 ∣ k + 1 by omega)]
      exact square_odd_eight hp

/-- The sum - of - two squares condition on the diagonal in a box through one
survives extraction of a square root. It need not survive every odd root. -/
lemma descend_square {z : ℕ} (hz : 1 < z) (h : (∃ X Y : ℕ, ((z ^ 2) ^ 2 - 1) = X ^ 2 + Y ^ 2)) :
    (∃ X Y : ℕ, (z ^ 2 - 1) = X ^ 2 + Y ^ 2) := by
  have hz' : 1 < z ^ 2 := by nlinarith
  have hs : (z ^ 2) ^ 2 - 1 = (z ^ 2 - 1) * (z ^ 2 + 1) := by
    have h1 : (z ^ 2) ^ 2 = (z ^ 2 - 1) * (z ^ 2 + 1) + 1 := by
      have hh : z ^ 2 - 1 + 1 = z ^ 2 := by omega
      nlinarith only [congrArg (fun a : ℕ => a * (z ^ 2 + 1)) hh]
    rw [h1, Nat.add_sub_cancel]
  rw [hs] at h
  apply norm_part (by omega) (by omega) _ h
  intro q _ hq ha hb
  have h2 : q ∣ 2 := (Nat.dvd_add_iff_right ha).mpr (by rwa [show z ^ 2 - 1 + 2 = z ^ 2 + 1 by omega])
  have := Nat.le_of_dvd (by decide : 0 < 2) h2
  omega

lemma no_pure_bad {p : ℕ} (hp : p % 8 = 5 ∨ p % 8 = 7) (k : ℕ)
    (hk : 0 < k) (h : (∃ X Y : ℕ, ((p ^ k) ^ 2 - 1) = X ^ 2 + Y ^ 2)) : False := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hp' : 1 < p := by omega
    by_cases h2 : 2 ∣ k
    · obtain ⟨j, rfl⟩ := h2
      have hj : 1 < p ^ j := by
        simpa using Nat.pow_lt_pow_right hp' (show 0 < j by omega)
      rw [mul_comm 2 j, pow_mul] at h
      exact ih j (by omega) (by omega) (descend_square hj h)
    · have h5 : p ^ k % 8 = p % 8 := by rw [power_eight (by omega), if_neg h2]
      have hd : 1 < p ^ k := by omega
      have := diagonal_class (Or.inl (rfl : 1 = 1)) hd (by omega) (Or.inl rfl) (by simpa using h)
      omega

/-- In a box through one, every positive integer root of its diagonal
is one or three modulo eight. Only extraction of square roots is needed. -/
lemma root_class {z : ℕ} (ho : z % 2 = 1) (h : (∃ X Y : ℕ, (z ^ 2 - 1) = X ^ 2 + Y ^ 2))
    (r n : ℕ) (hn : 0 < n) (hz : z = r ^ n) : r % 8 = 1 ∨ r % 8 = 3 := by
  have hodd : ¬ 2 ∣ r := by
    intro he
    have hz2 : 2 ∣ z := by rw [hz]; exact dvd_pow he hn.ne'
    omega
  by_contra H
  rw [hz] at h
  exact no_pure_bad (by omega) n hn h

lemma diagonal_sixteen {z : ℕ} (hz : z % 8 = 3) (h : (∃ X Y : ℕ, (z ^ 2 - 1) = X ^ 2 + Y ^ 2)) :
    z % 16 = 3 := by
  let b := (z + 1)/4
  have hb : 0 < b := by unfold b; omega
  have hb4 : 4 * b = z + 1 := by unfold b; omega
  have e : z ^ 2 - 1 = 4 * b * (z - 1) := by
    have H : z ^ 2 = (z + 1) * (z - 1) + 1 := by
      have hh : z - 1 + 1 = z := by omega
      nlinarith only [congrArg (fun t : ℕ => (z + 1) * t) hh]
    rw [H, Nat.add_sub_cancel, hb4]
  rw [e] at h
  have hh : b % 4 ≠ 3 := by
    apply factor_not_three hb (show 0 < z - 1 by omega) _ h
    intro q _ hq ha hd
    have := (Nat.dvd_add_iff_right hd).mpr (show q ∣ (z - 1) + 2 by
      rw [show z - 1 + 2 = z + 1 by omega, ←hb4]
      exact dvd_mul_of_dvd_right ha _)
    have := Nat.le_of_dvd (by decide : 0 < 2) this
    omega
  omega

lemma odd_entry {r x y w : ℕ} (hr : r % 2 = 1)
    (e : w ^ 2 = r ^ 2 + x ^ 2 + y ^ 2) : w % 2 = 1 ∧ 2 ∣ x ∧ 2 ∣ y := by
  have h := congrArg (fun t : ℕ => t % 4) e
  rw [Nat.add_mod, Nat.add_mod (r ^ 2), sq4, sq4, sq4, sq4] at h
  split_ifs at h <;> omega

lemma odd_norm {r x y w : ℕ} (e : w ^ 2 = r ^ 2 + x ^ 2 + y ^ 2) : (∃ X Y : ℕ, (w ^ 2 - r ^ 2) = X ^ 2 + Y ^ 2) := by
  refine ⟨x, y, ?_⟩
  rw [e, add_assoc, Nat.add_sub_cancel_left]

lemma no_three_diagonal {m x y w : ℕ} (h9 : ¬ 9 ∣ m)
    (hx : x ∣ m) (hy : y ∣ m) (hw : w ∣ m)
    (e : w ^ 2 = 3 ^ 2 + x ^ 2 + y ^ 2) : ¬ 3 ∣ w := by
  intro h
  have mod3 := congrArg (fun n : ℕ => n % 3) e
  rw [Nat.add_mod, Nat.add_mod (3 ^ 2), sq3, sq3, sq3, sq3] at mod3
  obtain ⟨X, rfl⟩ : 3 ∣ x := by split_ifs at mod3 <;> omega
  obtain ⟨Y, rfl⟩ : 3 ∣ y := by split_ifs at mod3 <;> omega
  obtain ⟨W, rfl⟩ := h
  have no (u : ℕ) (hu : 3 * u ∣ m) : ¬ 3 ∣ u := by
    intro hh
    apply h9
    exact (Nat.mul_dvd_mul_left 3 hh).trans hu
  have eq : W ^ 2 = 1 + X ^ 2 + Y ^ 2 := by linarith only [e]
  have aux := congrArg (fun n : ℕ => n % 3) eq
  rw [Nat.add_mod, Nat.add_mod 1, sq3, sq3, sq3,
    if_neg (no W hw), if_neg (no X hx), if_neg (no Y hy)] at aux
  omega

/-- When the two even legs contribute eight modulo sixteen, each
is twice an odd integer. -/
lemma even_exact {r x y w : ℕ} (hr : r = 3 ∧ w % 8 = 7 ∨ r = 1 ∧ w % 8 = 3)
    (e : w ^ 2 = r ^ 2 + x ^ 2 + y ^ 2) : x % 4 = 2 ∧ y % 4 = 2 := by
  obtain ⟨_, hx, hy⟩ := odd_entry (by omega) e
  have h16 (x : ℕ) : x ^ 2 % 16 = (x % 8) ^ 2 % 16 := by
    have h : x = 8 * (x/8) + x % 8 := by omega
    have hh : x ^ 2 = (x % 8) ^ 2 + 16 * (4 * (x/8) ^ 2 + (x/8) * (x % 8)) := by
      exact (congrArg (fun n : ℕ => n ^ 2) h).trans (by ring)
    rw [hh, Nat.add_mul_mod_self_left]
  have sq (t : ℕ) (ht : 2 ∣ t) : t ^ 2 % 16 = if t % 4 = 2 then 4 else 0 := by
    rw [h16]
    have h : t % 8 = 0 ∨ t % 8 = 2 ∨ t % 8 = 4 ∨ t % 8 = 6 := by omega
    rcases h with h|h|h|h <;> rw [h] <;> split <;> omega
  have H := congrArg (fun n : ℕ => n % 16) e
  rw [Nat.add_mod, Nat.add_mod (r ^ 2), h16 w, sq x hx, sq y hy] at H
  rcases hr with ⟨rfl, hw⟩ | ⟨rfl, hw⟩ <;> rw [hw] at H <;> split_ifs at H <;> omega

lemma outside_bad {n : ℕ} (hn : 0 < n) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n)
    (h : n % 8 = 5 ∨ n % 8 = 7) : ∃ p, (p.Prime ∧ 3 < p ∧ p ∣ n) ∧ (p % 8 = 5 ∨ p % 8 = 7) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    have hp' : 3 < p := by
      have := hp.two_le
      have : p ≠ 2 := by rintro rfl; contradiction
      have : p ≠ 3 := by rintro rfl; contradiction
      omega
    by_cases H : p % 8 = 5 ∨ p % 8 = 7
    · exact ⟨p, ⟨hp, hp', hpn⟩, H⟩
    obtain ⟨x, rfl⟩ := hpn
    have hx := Nat.pos_of_mul_pos_left hn
    have hx2 : ¬ 2 ∣ x := fun he => h2 (dvd_mul_of_dvd_right he _)
    have hx3 : ¬ 3 ∣ x := fun he => h3 (dvd_mul_of_dvd_right he _)
    have hp2 : ¬ 2 ∣ p := fun he => h2 (dvd_mul_of_dvd_left he _)
    have hx8 : x % 8 = 5 ∨ x % 8 = 7 := by
      rw [Nat.mul_mod] at h
      have H' : p % 8 = 1 ∨ p % 8 = 3 := by omega
      rcases H' with h1|h1 <;> rw [h1] at h <;> omega
    have hlt : x < p * x := by nlinarith
    obtain ⟨q, ⟨hq, hq', hqx⟩, h8⟩ := ih x hlt hx hx2 hx3 hx8
    exact ⟨q, ⟨hq, hq', dvd_mul_of_dvd_right hqx p⟩, h8⟩

/-- All prime divisors of n except possibly p have been excluded. -/
lemma pure_power {m p n : ℕ} (hal : (∀ q : ℕ, (q.Prime ∧ 3 < q ∧ q ∣ m) → q = p))
    (hn : 0 < n) (hm : n ∣ m) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    ∃ k : ℕ, n = p ^ k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 1
    · exact ⟨0, by simp [h]⟩
    obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd h
    have hq' : 3 < q := by
      have := hq.two_le
      have : q ≠ 2 := by rintro rfl; contradiction
      have : q ≠ 3 := by rintro rfl; contradiction
      omega
    have eq := hal q ⟨hq, hq', hqn.trans hm⟩
    subst q
    obtain ⟨x, rfl⟩ := hqn
    have hx := Nat.pos_of_mul_pos_left hn
    have hm' : x ∣ m := (dvd_mul_left x p).trans hm
    have hx2 : ¬ 2 ∣ x := fun he => h2 (dvd_mul_of_dvd_right he _)
    have hx3 : ¬ 3 ∣ x := fun he => h3 (dvd_mul_of_dvd_right he _)
    obtain ⟨k, rfl⟩ := ih x (by nlinarith) hx hm' hx2 hx3
    exact ⟨k + 1, by rw [pow_succ']⟩

lemma small_twice {m p x : ℕ} (hal : (∀ q : ℕ, (q.Prime ∧ 3 < q ∧ q ∣ m) → q = p))
    (hx : 0 < x) (hm : x ∣ m) (h2 : x % 4 = 2) (h3 : ¬ 3 ∣ x) (hpn : ¬ p ∣ x) :
    x = 2 := by
  obtain ⟨t, rfl⟩ : 2 ∣ x := by omega
  obtain ⟨k, ek⟩ := pure_power hal (show 0 < t by omega) ((dvd_mul_left _ _).trans hm)
    (by omega) (fun h => h3 (dvd_mul_of_dvd_right h _))
  cases k with
  | zero => simp [ek]
  | succ k =>
    exact (hpn (dvd_mul_of_dvd_right (show p ∣ t by rw [ek, pow_succ']; exact dvd_mul_right _ _) _)).elim

lemma legs_without_three {x y w : ℕ} (hw3 : 3 ∣ w) (e : w ^ 2 = 1 ^ 2 + x ^ 2 + y ^ 2) :
    ¬ 3 ∣ x ∧ ¬ 3 ∣ y := by
  have hmod := congrArg (fun n : ℕ => n % 3) e
  rw [Nat.add_mod, Nat.add_mod (1 ^ 2), sq3, sq3, sq3, sq3] at hmod
  have h3x : ¬ 3 ∣ x := by split_ifs at hmod <;> omega
  have h3y : ¬ 3 ∣ y := by split_ifs at hmod; omega
  exact ⟨h3x, h3y⟩

/-- If one even leg carries no outside prime, it has to be two. This
would make the square of p divide five. -/
lemma two_even_legs {m p x y w : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hal : (∀ q : ℕ, (q.Prime ∧ 3 < q ∧ q ∣ m) → q = p))
    (hx : 0 < x) (hxy : x < y) (hmx : x ∣ m) (hmy : y ∣ m)
    (hwp : p ∣ w) (hw3 : 3 ∣ w) (hw : w % 8 = 3)
    (e : w ^ 2 = 1 ^ 2 + x ^ 2 + y ^ 2) : False := by
  have hy : 0 < y := by omega
  obtain ⟨h3x, h3y⟩ := legs_without_three hw3 e
  obtain ⟨h2x, h2y⟩ := even_exact (Or.inr ⟨rfl, hw⟩) e
  have ny : p ∣ y := by
    by_contra H
    have := small_twice hal hy hmy h2y h3y H
    omega
  have nx : ¬ p ∣ x := by
    intro H
    have hdiv : p ∣ 1 ^ 2 + x ^ 2 + y ^ 2 := by rw [← e]; exact dvd_pow hwp (by decide)
    have h' := (Nat.dvd_add_iff_left (dvd_pow ny (by decide : 2 ≠ 0))).mpr hdiv
    exact hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_pow H (by decide : 2 ≠ 0))).mpr h')
  have h2 := small_twice hal hx hmx h2x h3x nx
  have h5 : p ^ 2 ∣ 5 := by
    rw [h2] at e
    exact (Nat.dvd_add_iff_left (pow_dvd_pow_of_dvd ny 2)).mpr (e ▸ pow_dvd_pow_of_dvd hwp 2)
  have := Nat.le_of_dvd (show 0 < 5 by decide) h5
  nlinarith only [hp3, this]

/-- Locate a second prime, first testing the diagonal and then the two even legs. -/
theorem unit_alternative {p x y z : ℕ}
    (hp : p.Prime) (hp3 : 3 < p) (hp8 : p % 8 = 5 ∨ p % 8 = 7)
    (hx : 0 < x) (hxy : x < y) (hz : 1 < z) (hz9 : ¬ 9 ∣ z)
    (e : z ^ 2 = 1 ^ 2 + x ^ 2 + y ^ 2) :
    (∃ q : ℕ, q.Prime ∧ 3 < q ∧ q ∣ z ∧ q ≠ p) ∨
    (∃ k : ℕ, 0 < k ∧ z = 3 * p ^ (2 * k) ∧ z % 16 = 3 ∧ x % 4 = 2 ∧ y % 4 = 2 ∧ ¬ 3 ∣ x ∧ ¬ 3 ∣ y ∧
      ∃ q : ℕ, q.Prime ∧ 3 < q ∧ q ∣ x * y ∧ q ≠ p) := by
  have hodd := (odd_entry (by decide) e).1
  have hen : (∃ X Y : ℕ, (z ^ 2 - 1) = X ^ 2 + Y ^ 2) := by simpa using odd_norm e
  have hz8 := root_class hodd hen z 1 (by decide) (pow_one z).symm
  by_cases H : ∃ q : ℕ, q.Prime ∧ 3 < q ∧ q ∣ z ∧ q ≠ p
  · exact Or.inl H
  right
  have hsup : ∀ q : ℕ, (q.Prime ∧ 3 < q ∧ q ∣ z) → q = p := by
    rintro q ⟨hq, h3, hqz⟩
    exact Classical.byContradiction (fun hn => H ⟨q, hq, h3, hqz, hn⟩)
  have hz3 : 3 ∣ z := by
    by_contra h
    obtain ⟨n, hn⟩ := pure_power hsup (show 0 < z by omega) (dvd_refl z) (by omega) h
    have hn0 : 0 < n := by
      by_contra! hn'
      rw [show n = 0 by omega, pow_zero] at hn
      omega
    have := root_class hodd hen p n hn0 hn
    omega
  obtain ⟨u, hu⟩ := id hz3
  have hu0 : 0 < u := by omega
  have hum : u ∣ z := ⟨3, hu.trans (mul_comm _ _)⟩
  have hu3 : ¬ 3 ∣ u := by omega
  obtain ⟨n, hn⟩ := pure_power hsup hu0 hum (by omega) hu3
  have hz' : z = 3 * p ^ n := hu.trans (congrArg (3 * ·) hn)
  have hn0 : 0 < n := by
    by_contra! hn'
    rw [show n = 0 by omega, pow_zero, mul_one] at hz'
    obtain ⟨_, h2, h2'⟩ := odd_entry (by decide) e
    nlinarith [show 2 ≤ x by omega, show 4 ≤ y by omega]
  have hr : z % 8 = 3 ∧ 2 ∣ n := by
    have he := power_eight (p := p) (by omega) n
    rw [hz', Nat.mul_mod, he] at hz8 ⊢
    split_ifs at * <;> omega
  obtain ⟨k, hk⟩ := hr.2
  have hz16 := diagonal_sixteen hr.1 hen
  obtain ⟨h2x, h2y⟩ := even_exact (Or.inr ⟨rfl, hr.1⟩) e
  obtain ⟨h3x, h3y⟩ := legs_without_three hz3 e
  refine ⟨k, by omega, by rw [hz', hk], hz16, h2x, h2y, h3x, h3y, ?_⟩
  by_contra H'
  have hupp : ∀ q : ℕ, (q.Prime ∧ 3 < q ∧ q ∣ x * y) → q = p := by
    rintro q ⟨hq, h3, hqm⟩
    exact Classical.byContradiction (fun hn => H' ⟨q, hq, h3, hqm, hn⟩)
  have hwp : p ∣ z := by rw [hz']; exact dvd_mul_of_dvd_right (dvd_pow_self _ hn0.ne') _
  exact two_even_legs hp hp3 hupp hx hxy (dvd_mul_right _ _) (dvd_mul_left _ _) hwp hz3 hr.1 e

/-- If e appears in a box of divisors of m, so does its diagonal. -/
lemma entry_details {m e : ℕ} (he : e ∈ quadElems m) :
    ∃ x y z w : ℕ, x ∣ m ∧ y ∣ m ∧ z ∣ m ∧ w ∣ m ∧ 0 < x ∧ x < y ∧ y < z ∧ z < w ∧
      w ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 ∧ (e = x ∨ e = y ∨ e = z ∨ e = w) ∧ w ∈ quadElems m := by
  obtain ⟨_, x, hx, y, hy, z, hz, w, hw, hxy, hyz, H, which⟩ := Finset.mem_filter.mp he
  have xp := Nat.pos_of_mem_divisors hx
  have hl : z < w := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 2
    nlinarith only [H, this, xp, show 0 < y by omega]
  exact ⟨x, y, z, w, (Nat.mem_divisors.mp hx).1, (Nat.mem_divisors.mp hy).1,
    (Nat.mem_divisors.mp hz).1, (Nat.mem_divisors.mp hw).1, xp, hxy, hyz, hl, H.symm, which,
    Finset.mem_filter.mpr ⟨hw, x, hx, y, hy, z, hz, w, hw, hxy, hyz, H, Or.inr (Or.inr (Or.inr rfl))⟩⟩

lemma small_leg {m r : ℕ} (hr : r ≤ 3) (he : r ∈ quadElems m) : (∃ x y w : ℕ, 0 < x ∧ x < y ∧ r < w ∧
      x ∣ m ∧ y ∣ m ∧ w ∣ m ∧ w ^ 2 = r ^ 2 + x ^ 2 + y ^ 2) := by
  obtain ⟨x, y, z, w, hx, hy, hz, hw, hxp, hxy, hyz, hzw, e, which, _⟩ := entry_details he
  rcases which with rfl | rfl | rfl | rfl
  · exact ⟨y, z, w, by omega, hyz, by omega, hy, hz, hw, e⟩
  · exact ⟨x, z, w, hxp, by omega, by omega, hx, hz, hw, by linarith only [e]⟩
  · exact ⟨x, y, w, hxp, hxy, hzw, hx, hy, hw, by linarith only [e]⟩
  · omega

lemma div_three {m x y z w : ℕ} (hx : x ∣ m) (hy : y ∣ m) (hz : z ∣ m) (hw : w ∣ m)
    (e : w ^ 2 = x ^ 2 + y ^ 2 + z ^ 2) : 3 ∣ m := by
  by_contra h3
  have h := congrArg (fun n : ℕ => n % 3) e
  rw [Nat.add_mod, Nat.add_mod (x ^ 2), sq3, sq3, sq3, sq3,
    if_neg (fun H => h3 (H.trans hw)), if_neg (fun H => h3 (H.trans hx)),
    if_neg (fun H => h3 (H.trans hy)), if_neg (fun H => h3 (H.trans hz))] at h
  omega

lemma earlier {m k e d : ℕ} (hm : 0 < m) (hg : Good m k) (he : e ∈ quadElems m)
    (hd : d ∣ m) (hlt : d < e) : d ∈ quadElems m := by
  rw [hg.2.2] at he ⊢
  exact OMA.R_oeis_a335654_R1.first_closed he (Nat.mem_divisors.mpr ⟨hd, hm.ne'⟩) hlt.le

theorem unit_and_three {m : ℕ} (hin : InSeq m) :
    3 ∣ m ∧ (∃ x y w : ℕ, 0 < x ∧ x < y ∧ 1 < w ∧
      x ∣ m ∧ y ∣ m ∧ w ∣ m ∧ w ^ 2 = 1 ^ 2 + x ^ 2 + y ^ 2) ∧ (∃ x y w : ℕ, 0 < x ∧ x < y ∧ 3 < w ∧
      x ∣ m ∧ y ∣ m ∧ w ∣ m ∧ w ^ 2 = 3 ^ 2 + x ^ 2 + y ^ 2) := by
  obtain ⟨hm, k, hg⟩ := hin
  obtain ⟨u, hu⟩ := hg.1
  obtain ⟨x, y, z, w, hx, hy, hz, hw, hxp, hxy, hyz, hzw, e, _, hw'⟩ := entry_details hu
  have hd := div_three hx hy hz hw e
  exact ⟨hd, small_leg (by decide) (earlier hm hg hw' (one_dvd _) (by omega)),
    small_leg (by decide) (earlier hm hg hw' hd (by omega))⟩

/-- The prime for the first box can be chosen on its diagonal. -/
lemma prime_on_three {m : ℕ} (h9 : ¬ 9 ∣ m) (h3 : (∃ x y w : ℕ, 0 < x ∧ x < y ∧ 3 < w ∧
      x ∣ m ∧ y ∣ m ∧ w ∣ m ∧ w ^ 2 = 3 ^ 2 + x ^ 2 + y ^ 2)) :
    ∃ w p : ℕ, w ∣ m ∧ ¬ 3 ∣ w ∧ (w % 8 = 5 ∨ w % 8 = 7) ∧
      p.Prime ∧ 3 < p ∧ p ∣ w ∧ (p % 8 = 5 ∨ p % 8 = 7) ∧
      ∃ u v : ℕ, 0 < u ∧ u < v ∧ 2 ∣ u ∧ 2 ∣ v ∧ u ∣ m ∧ v ∣ m ∧ w ^ 2 = 3 ^ 2 + u ^ 2 + v ^ 2 := by
  obtain ⟨u, v, w, hu, huv, hw, hum, hvm, hwm, ew⟩ := h3
  obtain ⟨how, hu2, hv2⟩ := odd_entry (by decide) ew
  have hn := no_three_diagonal h9 hum hvm hwm ew
  have hcl := diagonal_class (Or.inr rfl) hw how (Or.inr hn) (odd_norm ew)
  have hw8 : w % 8 = 5 ∨ w % 8 = 7 := by omega
  obtain ⟨p, ⟨hp, hp3, hpw⟩, hp8⟩ := outside_bad (by omega) (by omega) hn hw8
  exact ⟨w, p, hwm, hn, hw8, hp, hp3, hpw, hp8, u, v, hu, huv, hu2, hv2, hum, hvm, ew⟩

/-- Neither gap hypothesis is needed for this obstruction. -/
theorem two_outside_primes {m : ℕ} (hin : InSeq m) (h9 : ¬ 9 ∣ m) :
    ∃ p q : ℕ, p.Prime ∧ 3 < p ∧ p ∣ m ∧ (p % 8 = 5 ∨ p % 8 = 7) ∧
      q.Prime ∧ 3 < q ∧ q ∣ m ∧ q ≠ p := by
  obtain ⟨_, h1, h3⟩ := unit_and_three hin
  obtain ⟨_, p, hwm, _, _, hp, hp3, hpw, hp8, _⟩ := prime_on_three h9 h3
  obtain ⟨x, y, z, hx, hxy, hz, hxm, hym, hzm, ez⟩ := h1
  have h := unit_alternative hp hp3 hp8 hx hxy hz (fun h => h9 (h.trans hzm)) ez
  rcases h with ⟨q, hq, hq3, hqz, hne⟩ | ⟨_, _, _, _, _, _, _, _, q, hq, hq3, hqq, hne⟩
  · exact ⟨p, q, hp, hp3, hpw.trans hwm, hp8, hq, hq3, hqz.trans hzm, hne⟩
  · have hqm := (hq.dvd_mul.mp hqq).elim (fun h => h.trans hxm) (fun h => h.trans hym)
    exact ⟨p, q, hp, hp3, hpw.trans hwm, hp8, hq, hq3, hqm, hne⟩

theorem main : H1 → H2 → OMA.R_oeis_a335654_R1.H2 := by
  intro H K m hin
  by_contra h9
  obtain ⟨h3m, h1, h3⟩ := unit_and_three hin
  obtain ⟨w, p, hwm, hn, hw8, hp, hp3, hpw, hp8, box⟩ := prime_on_three h9 h3
  obtain ⟨x, y, z, hx, hxy, hz, hxm, hym, hzm, ez⟩ := h1
  obtain ⟨hoz, hx2, hy2⟩ := odd_entry (by decide) ez
  have hr := root_class hoz (show (∃ X Y : ℕ, (z ^ 2 - 1) = X ^ 2 + Y ^ 2) by simpa using odd_norm ez)
  have hgap : ∃ e ∈ quadElems m, ∃ f : ℕ, f ∣ m ∧ f < e ∧ f ∉ quadElems m := by
    rcases unit_alternative hp hp3 hp8 hx hxy hz (fun h => h9 (h.trans hzm)) ez with
      ⟨q, hq, hq3, hqz, hne⟩ | ⟨k, hk, hze, hz16, he, he', h3x, h3y, hq⟩
    · exact H m w z p q hin.1 h3m h9 hwm hn hw8 hp hp3 hpw hp8
        box hzm hr hq hq3 hqz hne ⟨x, y, hx, hxy, hx2, hy2, hxm, hym, ez⟩
    · exact K m w z p k hin.1 h3m h9 hwm hn hw8 hp hp3 hpw hp8
        box hzm hk hze hz16 ⟨x, y, hx, hxy, he, he', h3x, h3y, hxm, hym, ez, hq⟩
  obtain ⟨e, he, f, hf, hlt, hnf⟩ := hgap
  obtain ⟨hm, k, hg⟩ := hin
  exact hnf (earlier hm hg he hf hlt)

end OMA.R_oeis_a335654_R1_H2_R2
