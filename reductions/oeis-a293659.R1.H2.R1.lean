import OMAReductions.R_oeis_a293659_R1

namespace OMA.R_oeis_a293659_R1_H2_R1

open OMA.S_oeis_a293659

def H1 : Prop :=
  ∀ word : List ℕ, 4 ≤ word.length → (∀ digit ∈ word, digit = 1 ∨ digit = 5) →
    1 ∈ word → 5 ∈ word →
    (∀ shift tail, word.rotate shift ≠ (List.replicate 16 1 ++ List.replicate 16 5) ++ tail ∧
      word.rotate shift ≠ (List.replicate 16 5 ++ List.replicate 16 1) ++ tail) →
    ∃ shift, ¬ (Nat.ofDigits 6 (word.rotate shift)).Prime

def H2 : Prop :=
  ∀ (first second : ℕ) (tail : List ℕ),
    ((first = 1 ∧ second = 5) ∨ (first = 5 ∧ second = 1)) →
    (∀ digit ∈ tail, digit = 1 ∨ digit = 5) → 240 ∣ 32 + tail.length →
    ∃ shift, ¬ (Nat.ofDigits 6
      (((List.replicate 16 first ++ List.replicate 16 second) ++ tail).rotate shift)).Prime

theorem nonzero_digits (word : List ℕ)
    (primes : ∀ shift, (Nat.ofDigits 6 (word.rotate shift)).Prime) : 0 ∉ word := by
  intro member
  obtain ⟨front, back, split⟩ := List.append_of_mem member
  have prime := primes front.length
  rw [split, List.rotate_append_length_eq] at prime
  change Nat.Prime (0 + 6 * Nat.ofDigits 6 (back ++ front)) at prime
  rw [zero_add] at prime
  rcases Nat.prime_mul_iff.mp prime with impossible | impossible
  · exact (by decide : ¬ Nat.Prime 6) impossible.1
  · exact (by decide : (6 : ℕ) ≠ 1) impossible.2

private theorem large_rotation (word : List ℕ) (length : 3 ≤ word.length)
    (nonzero : 0 ∉ word) : 17 < Nat.ofDigits 6 word := by
  rcases word with _ | ⟨first, rest⟩
  · simp at length
  rcases rest with _ | ⟨second, rest⟩
  · simp at length
  rcases rest with _ | ⟨third, tail⟩
  · simp at length
  have positive : third ≠ 0 := by rintro rfl; simp at nonzero
  simp only [Nat.ofDigits_cons]
  omega

private theorem binary_digits (word : List ℕ) (length : 3 ≤ word.length)
    (bounds : ∀ digit ∈ word, digit < 6)
    (primes : ∀ shift, (Nat.ofDigits 6 (word.rotate shift)).Prime) :
    ∀ digit ∈ word, digit = 1 ∨ digit = 5 := by
  have nonzero := nonzero_digits word primes
  intro digit member
  have bound := bounds digit member
  obtain ⟨front, back, split⟩ := List.append_of_mem member
  have prime := primes front.length
  have large := large_rotation (word.rotate front.length) (by simpa using length)
    (by simpa only [List.mem_rotate] using nonzero)
  rw [split, List.rotate_append_length_eq] at prime large
  change Nat.Prime (digit + 6 * Nat.ofDigits 6 (back ++ front)) at prime
  change 17 < digit + 6 * Nat.ofDigits 6 (back ++ front) at large
  have odd : ¬ 2 ∣ digit + 6 * Nat.ofDigits 6 (back ++ front) := by
    intro divides
    have := (prime.dvd_iff_eq (by decide : (2 : ℕ) ≠ 1)).mp divides
    omega
  have ternary : ¬ 3 ∣ digit + 6 * Nat.ofDigits 6 (back ++ front) := by
    intro divides
    have := (prime.dvd_iff_eq (by decide : (3 : ℕ) ≠ 1)).mp divides
    omega
  omega

private theorem cut_arithmetic (modulus : ℕ) (front back : List ℕ) :
    (6 : ZMod modulus) ^ front.length * ((Nat.ofDigits 6 (back ++ front) : ℕ) : ZMod modulus) =
    ((Nat.ofDigits 6 (front ++ back) : ℕ) : ZMod modulus) +
      ((6 : ZMod modulus) ^ (front ++ back).length - 1) * ((Nat.ofDigits 6 front : ℕ) : ZMod modulus) := by
  simp only [Nat.ofDigits_append, List.length_append, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, pow_add]
  ring

theorem power_one_of_cover (modulus : ℕ) [Fact modulus.Prime] (window tail : List ℕ)
    (six : (6 : ZMod modulus) ≠ 0)
    (covers : ∀ residue : ZMod modulus, ∃ cut : Fin (window.length + 1),
      ((Nat.ofDigits 6 (window.take cut.val) : ℕ) : ZMod modulus) = residue)
    (primes : ∀ shift, (Nat.ofDigits 6 ((window ++ tail).rotate shift)).Prime)
    (larger : ∀ shift, modulus < Nat.ofDigits 6 ((window ++ tail).rotate shift)) :
    (6 : ZMod modulus) ^ (window ++ tail).length = 1 := by
  by_contra failure
  let delta : ZMod modulus := 6 ^ (window ++ tail).length - 1
  let start : ZMod modulus := (Nat.ofDigits 6 (window ++ tail) : ℕ)
  have nonzero : delta ≠ 0 := sub_ne_zero.mpr failure
  obtain ⟨cut, hit⟩ := covers (-start / delta)
  let front := window.take cut.val
  let back := window.drop cut.val ++ tail
  have split : window ++ tail = front ++ back := by
    dsimp [front, back]
    rw [← List.append_assoc, List.take_append_drop]
  have rotation : (window ++ tail).rotate front.length = back ++ front := by
    rw [split, List.rotate_append_length_eq]
  have identity := cut_arithmetic modulus front back
  rw [← split] at identity
  change (6 : ZMod modulus) ^ front.length * ((Nat.ofDigits 6 (back ++ front) : ℕ) : ZMod modulus) =
    start + delta * ((Nat.ofDigits 6 front : ℕ) : ZMod modulus) at identity
  change ((Nat.ofDigits 6 front : ℕ) : ZMod modulus) = -start / delta at hit
  rw [hit] at identity
  have cancels : start + delta * (-start / delta) = 0 := by field_simp; ring
  have zero := (mul_eq_zero.mp (identity.trans cancels)).resolve_left (pow_ne_zero _ six)
  have divides := (ZMod.natCast_eq_zero_iff _ _).mp zero
  have prime := primes front.length
  have bound := larger front.length
  rw [rotation] at prime bound
  have eqn := (prime.dvd_iff_eq (Fact.out : modulus.Prime).ne_one).mp divides
  omega

private theorem period_divides (modulus period length : ℕ) (pos : 0 < period)
    (periodic : (6 : ZMod modulus) ^ period = 1)
    (minimal : ∀ residue : Fin period, (6 : ZMod modulus) ^ residue.val = 1 → residue.val = 0)
    (vanishes : (6 : ZMod modulus) ^ length = 1) : period ∣ length := by
  apply Nat.dvd_of_mod_eq_zero
  apply minimal ⟨length % period, Nat.mod_lt length pos⟩
  rw [← Nat.mod_add_div length period, pow_add, pow_mul, periodic, one_pow, mul_one] at vanishes
  exact vanishes

theorem long_boundary (first second : ℕ) (tail : List ℕ)
    (types : (first = 1 ∧ second = 5) ∨ (first = 5 ∧ second = 1))
    (primes : ∀ shift, (Nat.ofDigits 6
      (((List.replicate 16 first ++ List.replicate 16 second) ++ tail).rotate shift)).Prime) :
    240 ∣ 32 + tail.length := by
  let window := List.replicate 16 first ++ List.replicate 16 second
  have size : (window ++ tail).length = 32 + tail.length := by
    simp only [window, List.length_append, List.length_replicate]
  have nonzero := nonzero_digits (window ++ tail) primes
  have larger (shift : ℕ) : 17 < Nat.ofDigits 6 ((window ++ tail).rotate shift) :=
    large_rotation _ (by rw [List.length_rotate, size]; omega)
      (by simpa only [List.mem_rotate] using nonzero)
  have cover11 : ∀ residue : ZMod 11, ∃ cut : Fin (window.length + 1),
      ((Nat.ofDigits 6 (window.take cut.val) : ℕ) : ZMod 11) = residue := by
    rcases types with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have cover13 : ∀ residue : ZMod 13, ∃ cut : Fin (window.length + 1),
      ((Nat.ofDigits 6 (window.take cut.val) : ℕ) : ZMod 13) = residue := by
    rcases types with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have cover17 : ∀ residue : ZMod 17, ∃ cut : Fin (window.length + 1),
      ((Nat.ofDigits 6 (window.take cut.val) : ℕ) : ZMod 17) = residue := by
    rcases types with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  let prime11 : Fact (Nat.Prime 11) := ⟨by decide⟩
  let prime13 : Fact (Nat.Prime 13) := ⟨by decide⟩
  let prime17 : Fact (Nat.Prime 17) := ⟨by decide⟩
  have power11 := power_one_of_cover 11 window tail (by decide) cover11 primes (fun shift ↦ by
    have := larger shift; omega)
  have power13 := power_one_of_cover 13 window tail (by decide) cover13 primes (fun shift ↦ by
    have := larger shift; omega)
  have power17 := power_one_of_cover 17 window tail (by decide) cover17 primes larger
  rw [size] at power11 power13 power17
  have ten := period_divides 11 10 _ (by decide) (by decide) (by decide) power11
  have twelve := period_divides 13 12 _ (by decide) (by decide) (by decide) power13
  have sixteen := period_divides 17 16 _ (by decide) (by decide) (by decide) power17
  exact Nat.lcm_dvd (Nat.lcm_dvd ten twelve) sixteen

theorem main : H1 → H2 → OMA.R_oeis_a293659_R1.H2 := by
  intro short resonant number membership
  obtain ⟨circular, mixed⟩ := membership
  by_contra! above
  let word := Nat.digits 6 number
  have primes : ∀ shift, (Nat.ofDigits 6 (word.rotate shift)).Prime := circular
  have prime : number.Prime := by simpa [word, Nat.ofDigits_digits] using primes 0
  have length : 4 ≤ word.length := by
    by_contra! small
    have bound := Nat.lt_base_pow_length_digits (b := 6) (m := number) (by decide)
    have power : 6 ^ word.length ≤ 6 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
    change number < 6 ^ word.length at bound
    have below : number ≤ 215 := by omega
    interval_cases number <;> norm_num at prime
  have alphabet := binary_digits word (by omega) (fun _ member ↦ Nat.digits_lt_base (by decide) member) primes
  have both : 1 ∈ word ∧ 5 ∈ word := by
    constructor
    · by_contra absent
      apply mixed
      intro lhs hl rhs hr
      have eql := (alphabet lhs hl).resolve_left (fun same ↦ absent (same ▸ hl))
      have eqr := (alphabet rhs hr).resolve_left (fun same ↦ absent (same ▸ hr))
      exact eql.trans eqr.symm
    · by_contra absent
      apply mixed
      intro lhs hl rhs hr
      have eql := (alphabet lhs hl).resolve_right (fun same ↦ absent (same ▸ hl))
      have eqr := (alphabet rhs hr).resolve_right (fun same ↦ absent (same ▸ hr))
      exact eql.trans eqr.symm
  have exclude (shift first second : ℕ) (tail : List ℕ)
      (types : (first = 1 ∧ second = 5) ∨ (first = 5 ∧ second = 1)) :
      word.rotate shift ≠ (List.replicate 16 first ++ List.replicate 16 second) ++ tail := by
    intro occurrence
    have cyclic (offset : ℕ) := primes (shift + offset)
    simp_rw [← List.rotate_rotate, occurrence] at cyclic
    have alphabetTail : ∀ digit ∈ tail, digit = 1 ∨ digit = 5 := by
      intro digit member
      apply alphabet digit
      apply (List.mem_rotate (n := shift)).mp
      rw [occurrence]
      exact List.mem_append_right _ member
    obtain ⟨offset, composite⟩ := resonant first second tail types alphabetTail
      (long_boundary first second tail types cyclic)
    exact composite (cyclic offset)
  obtain ⟨shift, composite⟩ := short word length alphabet both.1 both.2 (fun shift tail ↦
    ⟨exclude shift 1 5 tail (Or.inl ⟨rfl, rfl⟩), exclude shift 5 1 tail (Or.inr ⟨rfl, rfl⟩)⟩)
  exact composite (primes shift)

end OMA.R_oeis_a293659_R1_H2_R1
