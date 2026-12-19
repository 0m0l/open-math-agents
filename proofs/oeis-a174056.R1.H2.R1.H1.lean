import OMAReductions.R_oeis_a174056_R1_H2_R1
import Mathlib

-- Step oeis-a174056.R1.H2.R1.H1: A prime Mersenne number has a prime exponent, and for every prime exponent up to 3217 outside the seventeen known ones the base 3 Fermat test fails, computed by repeated squaring in the kernel. For the remaining pairs of exponents the number is one of the six listed or fails the same test.
-- Credit: @jacobtop-tcg

namespace OMA.Aux174056

/-- `k` squarings of `x` modulo `M`. The inner case split keeps the running value a numeral. -/
def sq : ℕ → ℕ → ℕ → ℕ
  | 0, x, _ => x
  | k + 1, x, M =>
    match x * x % M with
    | 0 => 0
    | r + 1 => sq k (r + 1) M

theorem sq_modEq : ∀ k x M : ℕ, sq k x M ≡ x ^ 2 ^ k [MOD M] := by
  intro k
  induction k with
  | zero =>
    intro x M
    rw [pow_zero, pow_one]
    exact Nat.ModEq.refl x
  | succ k ih =>
    intro x M
    have hpow : x ^ 2 ^ (k + 1) = (x * x) ^ 2 ^ k := by
      rw [pow_succ', pow_mul, pow_two]
    have hmod : (x * x % M) ^ 2 ^ k ≡ (x * x) ^ 2 ^ k [MOD M] := (Nat.mod_modEq _ _).pow _
    rw [hpow, sq]
    split
    · rename_i h0
      rw [h0, zero_pow (Nat.two_pow_pos k).ne'] at hmod
      exact hmod
    · rename_i r hr
      rw [hr] at hmod
      exact (ih (r + 1) M).trans hmod

theorem fermat3 (N : ℕ) (hN : N.Prime) (h3 : N ≠ 3) : 3 ^ (N - 1) ≡ 1 [MOD N] := by
  have hc : Nat.Coprime 3 N := (Nat.coprime_primes Nat.prime_three hN).mpr (Ne.symm h3)
  have h := Nat.ModEq.pow_totient hc
  rwa [Nat.totient_prime hN] at h

/-- The base 3 test on `2 ^ i - 1`: true when the number fails it. -/
def mt (i : ℕ) : Bool := sq i 3 (2 ^ i - 1) % (2 ^ i - 1) != 9 % (2 ^ i - 1)

theorem mt_sound (i : ℕ) (hi : 3 ≤ i) (h : mt i = true) : ¬ (2 ^ i - 1).Prime := by
  intro hP
  have h8 : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
  have hF := fermat3 (2 ^ i - 1) hP (by omega)
  have hsplit : 2 ^ i = (2 ^ i - 1 - 1) + 2 := by omega
  have h9 : 3 ^ 2 ^ i ≡ 9 [MOD 2 ^ i - 1] := by
    have h1 : 3 ^ 2 ^ i = 3 ^ (2 ^ i - 1 - 1) * 9 := by
      conv_lhs => rw [hsplit]
      rw [pow_add]
      norm_num
    rw [h1]
    simpa using hF.mul_right 9
  have hs := (sq_modEq i 3 (2 ^ i - 1)).trans h9
  exact (bne_iff_ne.mp h) hs

/-- A divisor of `i` among `2, ..., f + 1` that is smaller than `i`. -/
def sdl : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, i => (i % (f + 2) == 0 && decide (f + 2 < i)) || sdl f i

theorem sdl_sound : ∀ f i : ℕ, sdl f i = true → ¬ i.Prime := by
  intro f
  induction f with
  | zero =>
    intro i h
    simp [sdl] at h
  | succ f ih =>
    intro i h hP
    simp only [sdl, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨h1, h2⟩ | h
    · have hd : (f + 2) ∣ i := Nat.dvd_of_mod_eq_zero h1
      rcases (Nat.dvd_prime hP).mp hd with h | h <;> omega
    · exact ih i h hP

/-- The exponents up to 3217 whose Mersenne number is prime. -/
def E : List ℕ := [3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127, 521, 607, 1279, 2203, 2281, 3217]

def g (i : ℕ) : Bool := E.contains i || sdl 55 i || mt i

theorem g_sound (i : ℕ) (hi : 3 ≤ i) (h : g i = true) (hP : (mersenne i).Prime) : i ∈ E := by
  simp only [g, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact List.contains_iff_mem.mp h
  · exact absurd (Nat.Prime.of_mersenne hP) (sdl_sound 55 i h)
  · exact absurd hP (mt_sound i hi h)

/-- `g` holds at `lo, lo + 1, ..., lo + k - 1`. -/
def ar : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, _, _ => true
  | k + 1, lo, g => g lo && ar k (lo + 1) g

theorem ar_spec : ∀ k lo (g : ℕ → Bool), ar k lo g = true →
    ∀ n, lo ≤ n → n < lo + k → g n = true := by
  intro k
  induction k with
  | zero => intro lo g _ n h1 h2; omega
  | succ k ih =>
    intro lo g h n h1 h2
    simp only [ar, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih (lo + 1) g h.2 n (by omega) (by omega)

theorem b0 : ar 997 3 g = true := by decide +kernel

theorem b1 : ar 600 1000 g = true := by decide +kernel

theorem b2 : ar 500 1600 g = true := by decide +kernel

theorem b3 : ar 400 2100 g = true := by decide +kernel

theorem b4 : ar 400 2500 g = true := by decide +kernel

theorem b5 : ar 318 2900 g = true := by decide +kernel

/-- A prime Mersenne number with exponent between 3 and 3217 has its exponent in the list. -/
theorem expo (i : ℕ) (h2 : 2 < i) (hi : i ≤ 3217) (hP : (mersenne i).Prime) : i ∈ E := by
  refine g_sound i (by omega) ?_ hP
  rcases (by omega : i < 1000 ∨ (1000 ≤ i ∧ i < 1600) ∨ (1600 ≤ i ∧ i < 2100) ∨ (2100 ≤ i ∧ i < 2500) ∨ (2500 ≤ i ∧ i < 2900) ∨ (2900 ≤ i ∧ i < 3218)) with
    h | h | h | h | h | h
  · exact ar_spec _ _ _ b0 i (by omega) (by omega)
  · exact ar_spec _ _ _ b1 i (by omega) (by omega)
  · exact ar_spec _ _ _ b2 i (by omega) (by omega)
  · exact ar_spec _ _ _ b3 i (by omega) (by omega)
  · exact ar_spec _ _ _ b4 i (by omega) (by omega)
  · exact ar_spec _ _ _ b5 i (by omega) (by omega)

/-- The six primes of the statement. -/
def L : List ℕ := [17, 41, 137, 257, 2147483777, 162259895799233006081715459850241]

/-- The base 3 test on `2 ^ a + 2 ^ b + 1` for `b ≤ a`: true when the number fails it. -/
def ft (a b : ℕ) : Bool :=
  sq b (sq (a - b) 3 (2 ^ a + 2 ^ b + 1) * 3 % (2 ^ a + 2 ^ b + 1)) (2 ^ a + 2 ^ b + 1)
    % (2 ^ a + 2 ^ b + 1) != 1 % (2 ^ a + 2 ^ b + 1)

theorem ft_sound (a b : ℕ) (hb : 1 ≤ b) (hba : b ≤ a) (h : ft a b = true) :
    ¬ (2 ^ a + 2 ^ b + 1).Prime := by
  intro hP
  have hb2 : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
  have ha2 : 2 ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (le_trans hb hba)
  have hF := fermat3 (2 ^ a + 2 ^ b + 1) hP (by omega)
  have hexp : 2 ^ a + 2 ^ b + 1 - 1 = (2 ^ (a - b) + 1) * 2 ^ b := by
    have h2a : 2 ^ a = 2 ^ (a - b) * 2 ^ b := by rw [← pow_add, Nat.sub_add_cancel hba]
    rw [Nat.add_sub_cancel, h2a]
    ring
  have h1 : sq (a - b) 3 (2 ^ a + 2 ^ b + 1) * 3 % (2 ^ a + 2 ^ b + 1)
      ≡ 3 ^ (2 ^ (a - b) + 1) [MOD 2 ^ a + 2 ^ b + 1] := by
    refine (Nat.mod_modEq _ _).trans ?_
    rw [pow_succ]
    exact (sq_modEq (a - b) 3 _).mul_right 3
  have h2 := (sq_modEq b _ (2 ^ a + 2 ^ b + 1)).trans (h1.pow (2 ^ b))
  rw [← pow_mul, ← hexp] at h2
  exact (bne_iff_ne.mp h) (h2.trans hF)

/-- The claim for the pair `(i, j)` with `j ≤ i`, as a computation. -/
def pg (i j : ℕ) : Bool :=
  decide (i < j) || !(i == 3 || j == 3 || i % 3 == j % 3) || L.contains (2 ^ i + 2 ^ j + 1) || ft i j

theorem pairs : (E.all fun i => E.all fun j => pg i j) = true := by decide +kernel

theorem fin0 (i j : ℕ) (hi : i ∈ E) (hj : j ∈ E) (hj1 : 1 ≤ j) (hji : j ≤ i)
    (hmod : i = 3 ∨ j = 3 ∨ i % 3 = j % 3) (hp : (2 ^ i + 2 ^ j + 1).Prime) :
    2 ^ i + 2 ^ j + 1 ∈ L := by
  have h : pg i j = true := List.all_eq_true.mp (List.all_eq_true.mp pairs i hi) j hj
  unfold pg at h
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · have hlt := of_decide_eq_true h
    omega
  · have ht : (i == 3 || j == 3 || i % 3 == j % 3) = true := by simpa [or_assoc] using hmod
    rw [ht] at h
    exact absurd h (by decide)
  · exact List.contains_iff_mem.mp h
  · exact absurd hp (ft_sound i j hj1 hji h)

theorem fin (i j : ℕ) (hi : i ∈ E) (hj : j ∈ E) (hmod : i = 3 ∨ j = 3 ∨ i % 3 = j % 3)
    (hp : (2 ^ i + 2 ^ j + 1).Prime) : 2 ^ i + 2 ^ j + 1 ∈ L := by
  have pos : ∀ k ∈ E, 1 ≤ k := by decide
  rcases le_total j i with h | h
  · exact fin0 i j hi hj (pos j hj) h hmod hp
  · have hmod' : j = 3 ∨ i = 3 ∨ j % 3 = i % 3 := by omega
    have hp' : (2 ^ j + 2 ^ i + 1).Prime := by rwa [add_comm (2 ^ j) (2 ^ i)]
    have h0 := fin0 j i hj hi (pos i hi) h hmod' hp'
    rwa [add_comm (2 ^ j) (2 ^ i)] at h0

end OMA.Aux174056

theorem OMA.solution : OMA.R_oeis_a174056_R1_H2_R1.H1 := by
  show ∀ i j : ℕ, 2 < i → 2 < j → i ≤ 3217 → j ≤ 3217 → (mersenne i).Prime → (mersenne j).Prime → (i=3 ∨ j=3 ∨ i%3=j%3) → (2^i+2^j+1).Prime → 2^i+2^j+1 ∈ ({17,41,137,257,2147483777,162259895799233006081715459850241} : Set ℕ)
  intro i j hi hj hi' hj' hMi hMj hmod hp
  have h := OMA.Aux174056.fin i j (OMA.Aux174056.expo i hi hi' hMi)
    (OMA.Aux174056.expo j hj hj' hMj) hmod hp
  simp only [OMA.Aux174056.L, List.mem_cons, List.not_mem_nil, or_false] at h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact h
