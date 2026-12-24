import OMAStatements.S_oeis_a219842

-- Credit: @mattdax
/-!
# A219842 via the two residue cases for twin witnesses

H1 is the finite twin-prime hypothesis from the first root reduction (R1.H3).
The single-prime claim through 357 is proved below. At larger inputs either
ordering of a twin witness gives a single-prime witness after sorting.

For the infinite tail, one of the summands must be divisible by 3, since
otherwise one of the two primes would be a multiple of 3 greater than 3.
When the sum is also divisible by 3, both summands are divisible by 3.
The two equivalences below justify dividing those summands by 3 in H2 and H3.
-/

namespace OMA.R_oeis_a219842_R2

/-- Trial divisors up to 127 suffice throughout the small certificate. -/
private theorem prime_test {p : ℕ} (h :
    (decide (p ≤ 127) && decide p.Prime ||
      (decide (1 < p ∧ p < 128 ^ 2) && (p.gcd (Nat.factorial 127) == 1))) = true) :
    p.Prime := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨_, hp⟩ | ⟨⟨hp, hbound⟩, hcop⟩
  · exact hp
  by_contra hcomp
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hcomp
  have hf : p.minFac ≤ 127 := by
    by_contra! hlarge
    have := Nat.pow_le_pow_left (show 128 ≤ p.minFac by omega) 2
    omega
  have hprime := Nat.minFac_prime (by omega : p ≠ 1)
  have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial hprime.pos hf)
  rw [hcop] at hd
  exact hprime.ne_one (Nat.dvd_one.mp hd)

private theorem small_single (n : ℕ) (lo : 1 < n) (hi : n ≤ 357) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  let valid (n x : ℕ) :=
    let p := 2 * x * (n - x) + 1
    decide (0 < x ∧ 2 * x ≤ n) &&
      (decide (p ≤ 127) && decide p.Prime ||
        (decide (1 < p ∧ p < 128 ^ 2) && (p.gcd (Nat.factorial 127) == 1)))
  have checked : (List.range 356).all (fun j => (List.range 23).any (valid (j + 2))) = true := by
    decide +kernel
  have row := List.all_eq_true.mp checked (n - 2) (List.mem_range.mpr (by omega))
  simp only [show n - 2 + 2 = n by omega] at row
  obtain ⟨x, _, hx⟩ := List.any_eq_true.mp row
  have h := Bool.and_eq_true_iff.mp hx
  obtain ⟨hpos, hle⟩ := of_decide_eq_true h.1
  exact ⟨x, n - x, hpos, by omega, by omega, prime_test h.2⟩

private theorem three_dvd_summand {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hs : 5 ≤ x + y)
    (hp : (2 * x * y + 1).Prime) (hm : (2 * x * y - 1).Prime) : 3 ∣ x ∨ 3 ∣ y := by
  rw [Nat.mul_assoc] at hp hm
  have hleft : x ≤ x * y := Nat.le_mul_of_pos_right _ hy
  have hright : y ≤ x * y := Nat.le_mul_of_pos_left _ hx
  apply Nat.prime_three.dvd_mul.mp
  by_contra h
  have rem : (x * y) % 3 = 1 ∨ (x * y) % 3 = 2 := by omega
  have decomp := Nat.mod_add_div (x * y) 3
  have bad : 3 ∣ 2 * (x * y) + 1 ∨ 3 ∣ 2 * (x * y) - 1 := by
    rcases rem with hrem | hrem
    · exact Or.inl ⟨2 * (x * y / 3) + 1, by omega⟩
    · exact Or.inr ⟨2 * (x * y / 3) + 1, by omega⟩
  obtain hd | hd := bad
  · exact (Nat.not_prime_of_dvd_of_lt hd (by decide) (by omega)) hp
  · exact (Nat.not_prime_of_dvd_of_lt hd (by decide) (by omega)) hm

/-- A twin witness can always be oriented with its multiple of 3 first. -/
theorem twin_iff_six (n : ℕ) (hn : 5 ≤ n) :
    (∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (2 * x * y + 1).Prime ∧
      (2 * x * y - 1).Prime) ↔
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3 * a + b ∧ (6 * a * b + 1).Prime ∧
      (6 * a * b - 1).Prime := by
  constructor
  · rintro ⟨x, y, hx, hy, he, hp, hm⟩
    have orient (u v : ℕ) (hu : 0 < u) (hv : 0 < v) (hs : n = u + v)
        (hc : 2 * u * v = 2 * x * y) (hd : 3 ∣ u) :
        ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3 * a + b ∧ (6 * a * b + 1).Prime ∧
          (6 * a * b - 1).Prime := by
      obtain ⟨a, rfl⟩ := hd
      have hprod : 6 * a * v = 2 * x * y := by calc
        6 * a * v = 2 * (3 * a) * v := by ring
        _ = _ := hc
      exact ⟨a, v, by omega, hv, hs, hprod.symm ▸ hp, hprod.symm ▸ hm⟩
    obtain hd | hd := three_dvd_summand hx hy (by omega) hp hm
    · exact orient x y hx hy he rfl hd
    · exact orient y x hy hx (by omega) (by ring) hd
  · rintro ⟨a, b, ha, hb, he, hp, hm⟩
    have hprod : 2 * (3 * a) * b = 6 * a * b := by ring
    exact ⟨3 * a, b, by omega, hb, he, hprod.symm ▸ hp, hprod.symm ▸ hm⟩

/-- For a multiple of 3, every twin witness has two summands divisible by 3. -/
theorem twin_iff_eighteen (k : ℕ) (hk : 5 ≤ 3 * k) :
    (∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 3 * k = x + y ∧ (2 * x * y + 1).Prime ∧
      (2 * x * y - 1).Prime) ↔
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ k = a + b ∧ (18 * a * b + 1).Prime ∧
      (18 * a * b - 1).Prime := by
  rw [twin_iff_six (3 * k) hk]
  constructor
  · rintro ⟨a, v, ha, hv, he, hp, hm⟩
    obtain ⟨b, rfl⟩ : 3 ∣ v := by omega
    have hprod : 6 * a * (3 * b) = 18 * a * b := by ring
    exact ⟨a, b, ha, by omega, by omega, hprod ▸ hp, hprod ▸ hm⟩
  · rintro ⟨a, b, ha, hb, he, hp, hm⟩
    have hprod : 6 * a * (3 * b) = 18 * a * b := by ring
    exact ⟨a, 3 * b, ha, by omega, by omega, hprod.symm ▸ hp, hprod.symm ▸ hm⟩

/-- Finite twin-prime range, identical to R1.H3. -/
def H1 : Prop :=
  ∀ n : ℕ, 357 < n → n ≤ 100000000 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (2 * x * y + 1).Prime ∧
      (2 * x * y - 1).Prime

/-- Multiples of 3 in the tail, after dividing both summands by 3. -/
def H2 : Prop :=
  ∀ k : ℕ, 100000000 < 3 * k →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ k = a + b ∧ (18 * a * b + 1).Prime ∧
      (18 * a * b - 1).Prime

/-- Other inputs in the tail, after dividing their unique multiple-of-3 summand by 3. -/
def H3 : Prop :=
  ∀ n : ℕ, 100000000 < n → ¬ 3 ∣ n →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3 * a + b ∧ (6 * a * b + 1).Prime ∧
      (6 * a * b - 1).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a219842.main := by
  intro hfinite hmult hother
  have twins (n : ℕ) (hn : 357 < n) :
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (2 * x * y + 1).Prime ∧
        (2 * x * y - 1).Prime := by
    by_cases hf : n ≤ 100000000
    · exact hfinite n hn hf
    by_cases hd : 3 ∣ n
    · obtain ⟨k, rfl⟩ := hd
      exact (twin_iff_eighteen k (by omega)).mpr (hmult k (by omega))
    · exact (twin_iff_six n (by omega)).mpr (hother n (by omega) hd)
  refine ⟨?_, twins⟩
  intro n hn
  by_cases hs : n ≤ 357
  · exact small_single n hn hs
  obtain ⟨x, y, hx, hy, he, hp, _⟩ := twins n (by omega)
  rcases le_total x y with h | h
  · exact ⟨x, y, hx, h, he, hp⟩
  · exact ⟨y, x, hy, h, by omega, by rwa [Nat.mul_right_comm]⟩

end OMA.R_oeis_a219842_R2
