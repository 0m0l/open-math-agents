import OMAStatements.S_oeis_a082613

/-!
For every positive exponent, a decimal palindrome divisible by `2^n` occurs
below `21^n`. Mirror the digits of `2^n` around enough zeroes to make the
reflected block a multiple of `10^n`. The resulting number is less than
`10 * 20^n`. This extends @perturbedmuffin's desk plan (uses note #888070).
For small exponents, the witnesses of Chai Wah Wu and Giovanni Resta at
https://oeis.org/A082613/b082613.txt provide sharper bounds. Their required
properties and the absence of smaller multiples of `3^n` through `n = 28`
are checked here. All primes greater than 19 disappear from the comparison.
-/

namespace OMA.R_oeis_a082613_R1

open OMA.S_oeis_a082613

private theorem mirror (n : ℕ) (hn : 0 < n) :
    ∃ P : ℕ, 0 < P ∧ IsDecimalPalindrome P ∧ 2^n ∣ P ∧ P < 10 * 20^n := by
  let D := Nat.digits 10 (2^n)
  have size : D.length ≤ n := (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr
    (Nat.pow_lt_pow_left (by decide : 2 < 10) (by omega))
  have nonempty : D ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by positivity)
  have first : D.head! ≠ 0 := by
    rw [show D.head! = 2^n % 10 from Nat.head!_digits (by decide : 10 ≠ 1)]
    intro h
    have h5 : 5 ∣ 2^n := dvd_trans (by decide : 5 ∣ 10) (Nat.dvd_of_mod_eq_zero h)
    exact (by decide : ¬ 5 ∣ 2) (Nat.prime_five.dvd_of_dvd_pow h5)
  let zeros := List.replicate (n - D.length) 0
  let w := (D ++ zeros) ++ D.reverse
  have padded : (D ++ zeros).length = n := by simp [zeros]; omega
  have length_w : w.length = n + D.length := by
    change ((D ++ zeros) ++ D.reverse).length = _
    rw [List.length_append, padded, List.length_reverse]
  have valid : ∀ z ∈ w, z < 10 := by
    intro z hz
    simp only [w, List.mem_append, List.mem_reverse, zeros, List.mem_replicate] at hz
    rcases hz with (h | h) | h
    · exact Nat.digits_lt_base (by decide) h
    · obtain ⟨_, rfl⟩ := h; decide
    · exact Nat.digits_lt_base (by decide) h
  have canonical : Nat.digits 10 (Nat.ofDigits 10 w) = w := by
    apply Nat.digits_ofDigits 10 (by decide) w valid
    intro h
    cases he : D with
    | nil => exact False.elim (nonempty he)
    | cons a l =>
      have ha : a ≠ 0 := by simpa [he] using first
      simpa [w, he, List.reverse_cons, List.append_assoc] using ha
  have value : Nat.ofDigits 10 w = 2^n + 10^n * Nat.ofDigits 10 D.reverse := by
    have low : Nat.ofDigits 10 (D ++ zeros) = 2^n :=
      (Nat.ofDigits_append_replicate_zero D).trans (Nat.ofDigits_digits 10 (2^n))
    rw [show w = (D ++ zeros) ++ D.reverse from rfl, Nat.ofDigits_append, padded, low]
  refine ⟨Nat.ofDigits 10 w, ?_, ?_, ?_, ?_⟩
  · rw [value]; positivity
  · unfold IsDecimalPalindrome
    rw [canonical]
    simp [w, zeros, List.reverse_append, List.append_assoc]
  · rw [value]
    exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) n) _)
  · calc
      Nat.ofDigits 10 w < 10 ^ w.length := Nat.ofDigits_lt_base_pow_length (by decide) valid
      _ = 10^n * 10^D.length := by rw [length_w, pow_add]
      _ ≤ 10^n * (10 * 2^n) := Nat.mul_le_mul_left _
        (Nat.base_pow_length_digits_le 10 (2^n) (by decide) (by positivity))
      _ = 10 * 20^n := by rw [show (20 : ℕ) = 10*2 by decide, mul_pow]; ring

private theorem finite_witness (n : ℕ) (hn : 0 < n) (h50 : n ≤ 50) :
    ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2^n ∣ y ∧ y < 5^n ∧
      (n ≤ 28 → ∀ j : ℕ, 0 < j → 3^n*j < y → ¬ IsDecimalPalindrome (3^n*j)) := by
  let values : List ℕ := [1, 2, 4, 8, 272, 2112, 2112, 4224, 8448, 44544,
    405504, 405504, 405504, 8634368, 8634368, 487030784, 677707776,
    4285005824, 4285005824, 4285005824, 29142024192, 29142024192, 29142024192,
    29142024192, 29142024192, 4815463645184, 4815463645184, 4815463645184,
    4815463645184, 63556806860865536, 63556806860865536, 840261068860162048,
    4870324782874230784, 4870324782874230784, 80811365088056311808,
    219473097999790374912, 219473097999790374912, 677150746919647051776,
    861170800636008071168, 861170800636008071168, 21753214173137141235712,
    2513572368146418632753152, 2513572368146418632753152, 2513572368146418632753152,
    293538150768959867051835392, 403419269233202332962914304,
    403419269233202332962914304, 403419269233202332962914304,
    23466250619419391491605266432, 23466250619419391491605266432,
    23466250619419391491605266432]
  have check : ∀ i : Fin 51, 0 < i.val →
      let y := values[i.val]?.getD 0
      0 < y ∧ (Nat.digits 10 y).reverse = Nat.digits 10 y ∧ 2^i.val ∣ y ∧ y < 5^i.val ∧
      (i.val ≤ 28 → y / 3^i.val < 34 ∧ ∀ j : Fin 34, 0 < j.val → 3^i.val*j.val < y →
        (Nat.digits 10 (3^i.val*j.val)).reverse ≠ Nat.digits 10 (3^i.val*j.val)) := by
    dsimp only [values]
    decide +kernel
  obtain ⟨pos, pal, div, lt, test⟩ := check ⟨n, by omega⟩ hn
  refine ⟨_, pos, pal, div, lt, ?_⟩
  intro small j hj hlt
  have hjle : j ≤ (values[n]?.getD 0) / 3^n := (Nat.le_div_iff_mul_le (by positivity)).mpr
    (by simpa [mul_comm] using hlt.le)
  have limit : (values[n]?.getD 0) / 3^n < 34 := (test small).1
  exact (test small).2 ⟨j, hjle.trans_lt limit⟩ hj hlt

private theorem upper_bound (n : ℕ) (hn : 0 < n) :
    ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2^n ∣ y ∧ y < 21^n := by
  by_cases small : n ≤ 50
  · obtain ⟨y, pos, pal, div, lt, _⟩ := finite_witness n hn small
    exact ⟨y, pos, pal, div, lt.trans_le (Nat.pow_le_pow_left (by decide) n)⟩
  obtain ⟨y, pos, pal, div, lt⟩ := mirror n hn
  refine ⟨y, pos, pal, div, lt.trans ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 50 ≤ n)
  rw [pow_add, pow_add, ← mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_right (by decide : 10*20^50 < 21^50) (by positivity)).trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) t))

/-- Compare only powers of 3 above exponent 28, within the explicit search bound. -/
def H1 : Prop := ∀ n P : ℕ, 28 < n → 0 < P → P < 21^n → IsDecimalPalindrome P → 3^n ∣ P →
  ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2^n ∣ y ∧ y ≤ P

/-- The six remaining odd prime bases need comparison only above exponent 50. -/
def H2 : Prop := ∀ n p P : ℕ, 50 < n → p ∈ ({5,7,11,13,17,19} : Finset ℕ) →
  0 < P → P < 21^n → IsDecimalPalindrome P → p^n ∣ P →
  ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2^n ∣ y ∧ y ≤ P

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a082613.main := by
  classical
  intro three rest n
  by_cases hn : n = 0
  · subst n
    refine ⟨1, ⟨⟨by decide, by unfold IsDecimalPalindrome; decide +kernel, 2, by decide, by decide⟩, ?_⟩, by decide⟩
    exact fun z hz => hz.1
  obtain ⟨b, bpos, bpal, bdiv, blt⟩ := upper_bound n (by omega)
  have exists_candidate : ∃ P, IsCandidate n P := ⟨b, bpos, bpal, 2, le_rfl, bdiv⟩
  let P := Nat.find exists_candidate
  have hc : IsCandidate n P := Nat.find_spec exists_candidate
  have least : IsLeast {x | IsCandidate n x} P := ⟨hc, fun _ hx => Nat.find_min' exists_candidate hx⟩
  refine ⟨P, least, ?_⟩
  have inside : P < 21^n := (least.2 (show IsCandidate n b from ⟨bpos, bpal, 2, le_rfl, bdiv⟩)).trans_lt blt
  obtain ⟨pos, pal, m, hm, hmdiv⟩ := hc
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have div : p^n ∣ P := (pow_dvd_pow_of_dvd (Nat.minFac_dvd m) n).trans hmdiv
  have power_le := Nat.le_of_dvd pos div
  have hp21 : p < 21 := by
    by_contra! h
    exact (not_lt_of_ge ((Nat.pow_le_pow_left h n).trans power_le)) inside
  by_cases two : p = 2
  · simpa [two] using div
  have improve : ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2^n ∣ y ∧ y ≤ P := by
    by_cases h3 : p = 3
    · rw [h3] at div
      by_cases large : 28 < n
      · exact three n P large pos inside pal div
      obtain ⟨y, yp, ya, yd, _, checked⟩ := finite_witness n (by omega) (by omega)
      refine ⟨y, yp, ya, yd, ?_⟩
      by_contra! smaller
      obtain ⟨j, hj⟩ := div
      have jpos : 0 < j := by by_contra! z; simp [show j = 0 by omega] at hj; omega
      exact checked (by omega) j jpos (hj ▸ smaller) (hj ▸ pal)
    have classify : ∀ i : Fin 21, i.val.Prime → i.val ≠ 2 → i.val ≠ 3 →
        i.val ∈ ({5,7,11,13,17,19} : Finset ℕ) := by decide +kernel
    have member : p ∈ ({5,7,11,13,17,19} : Finset ℕ) := classify ⟨p, hp21⟩ hp two h3
    by_cases large : 50 < n
    · exact rest n p P large member pos inside pal div
    obtain ⟨y, yp, ya, yd, ylt, _⟩ := finite_witness n (by omega) (by omega)
    have p5 : 5 ≤ p := by simp only [Finset.mem_insert, Finset.mem_singleton] at member; omega
    exact ⟨y, yp, ya, yd, ylt.le.trans ((Nat.pow_le_pow_left p5 n).trans power_le)⟩
  obtain ⟨y, yp, ya, yd, yle⟩ := improve
  have eq := Nat.le_antisymm yle (least.2 (show IsCandidate n y from ⟨yp, ya, 2, le_rfl, yd⟩))
  exact eq ▸ yd

end OMA.R_oeis_a082613_R1
