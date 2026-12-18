import OMAStatements.S_oeis_a222227

/-!
# oeis-a222227.R2: A222227 from four prime-pair finiteness steps, with the offset-9 family
   and the congruence filter proved inside the reduction
-- Credit: @MBimrose

A222227 lists the `n` such that `n` and `n + 16` are prime and a power of two lies strictly
between them; the OEIS entry conjectures that the sequence is finite (searched to `2^1500`).

This reduction strictly improves `reductions/oeis-a222227.R1.lean`:
 * R1's congruence device `2^12 ≡ 1 mod 4095 = 3^2 * 5 * 7 * 13` is reproduced verbatim, so with
   `2^k = n + a`, `0 < a < 16`, the even offsets are impossible (`n` would be even) and the odd
   offsets `a = 5, 11, 13` are killed outright, leaving four surviving `k mod 12` families.
 * R1's fourth step (offset 9, `k ≡ 0 mod 12`) is PROVED here (`k4_fin`): `k` is even, so
   `2^k - 9 = (2^(k/2) - 3) * (2^(k/2) + 3)` is a product of two factors `> 1` once `k ≥ 6`
   (factorisation source: `proofs/oeis-a222227.R1.H4.lean`).  It is therefore no
   longer a hypothesis of `main`.
 * R1's first step (offsets 1 and 15 together) is SPLIT into two strictly narrower steps by two
   index lemmas proved here: `2^k - 1` prime forces `k` prime (`mersenne_index_prime`) and
   `2^k + 1` prime forces `k = 2^j` (`fermat_index_pow_two`), so `H1` and `H2` below quantify over
   a proper subset of R1's family (`k1_of_h1_h2` carries the inclusion).
 * `H3`, `H4` are R1's offset-3 and offset-7 families, unchanged.

HONEST BOUNDARY.  This is not a proof of the conjecture.  The four steps are prime-pair
finiteness statements "finitely many `k` with `2^k - d` and `2^k - d + 16` both prime", for
`d = 1, 15, 3, 7`.  They are NOT finite computations: sieving `k` by every prime `p ≤ 53`
(`2^k ≡ d` or `2^k ≡ d - 16 mod p`, periodic in `k` with period `lcm(12, ord_p 2) = 8288280`)
leaves 383292 / 510048 / 408240 / 396396 surviving residues of 8288280 for `d = 1, 15, 3, 7`,
i.e. 4-6% of all `k` survive every such prime; the known terms of the sequence
3, 7, 13, 31, 241, 65521, 1048573, 2^61 - 1 are exactly such survivors (the first six are
kernel-checked witnesses).  No congruence or difference-of-squares argument closes these classes.
-/

namespace OMA.R_oeis_a222227_R2

open OMA.S_oeis_a222227

/-! ## The four steps. -/

/-- Offset 1 (`2^k - 1` and `2^k + 15` both prime): `2^k - 1` prime forces `k` prime. -/
def H1 : Prop := {k : ℕ | k.Prime ∧ (2 ^ k - 1).Prime ∧ (2 ^ k + 15).Prime}.Finite

/-- Offset 15 (`2^k - 15` and `2^k + 1` both prime): `2^k + 1` prime forces `k = 2 ^ j`. -/
def H2 : Prop := {k : ℕ | (∃ j, k = 2 ^ j) ∧ (2 ^ k - 15).Prime ∧ (2 ^ k + 1).Prime}.Finite

/-- Offset 3 (`k ≡ 2, 8, 10 mod 12`; R1's second family). -/
def H3 : Prop := {k : ℕ | ((k % 12 = 2 ∨ k % 12 = 8 ∨ k % 12 = 10) ∧ (2 ^ k - 3).Prime ∧ (2 ^ k + 13).Prime)}.Finite

/-- Offset 7 (`k ≡ 3, 7 mod 12`; R1's third family). -/
def H4 : Prop := {k : ℕ | ((k % 12 = 3 ∨ k % 12 = 7) ∧ (2 ^ k - 7).Prime ∧ (2 ^ k + 9).Prime)}.Finite

/-! ## R1's congruence device. -/

lemma pow_mod_4095 (k : ℕ) : 2 ^ k % 4095 = 2 ^ (k % 12) % 4095 := by
  have h0 : 2 ^ 12 ≡ 1 [MOD 4095] := by norm_num [Nat.ModEq]
  have h := (h0.pow (k / 12)).mul_right (2 ^ (k % 12))
  rw [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul] at h
  exact h

lemma not_dvd_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : q < p) : ¬ q ∣ p := by
  intro hd
  have := (Nat.prime_dvd_prime_iff_eq hq hp).1 hd
  omega

/-! ## R1's offset analysis, with the four surviving families spelled out. -/

lemma offset_reduction :
    {k : ℕ | ((k % 12 = 1 ∨ k % 12 = 5 ∨ k % 12 = 11) ∧ (2 ^ k - 1).Prime ∧ (2 ^ k + 15).Prime) ∨
    ((k % 12 = 4 ∨ k % 12 = 8) ∧ (2 ^ k - 15).Prime ∧ (2 ^ k + 1).Prime)}.Finite →
    {k : ℕ | ((k % 12 = 2 ∨ k % 12 = 8 ∨ k % 12 = 10) ∧ (2 ^ k - 3).Prime ∧ (2 ^ k + 13).Prime)}.Finite →
    {k : ℕ | ((k % 12 = 3 ∨ k % 12 = 7) ∧ (2 ^ k - 7).Prime ∧ (2 ^ k + 9).Prime)}.Finite →
    {k : ℕ | ((k % 12 = 0) ∧ (2 ^ k - 9).Prime ∧ (2 ^ k + 7).Prime)}.Finite →
    type_of% @OMA.S_oeis_a222227.main := by
  intro h1 h2 h3 h4
  refine ((((((Set.finite_le_nat 100).union (h1.image fun k => 2 ^ k - 1)).union (h1.image fun k => 2 ^ k - 15)).union (h2.image fun k => 2 ^ k - 3)).union (h3.image fun k => 2 ^ k - 7)).union (h4.image fun k => 2 ^ k - 9)).subset ?_
  intro n hn
  have hn' : n.Prime ∧ (n + 16).Prime ∧ ∃ k : ℕ, n < 2 ^ k ∧ 2 ^ k < n + 16 := hn
  obtain ⟨hp, hpg, k, hk1, hk2⟩ := hn'
  by_cases hs : n ≤ 100
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))
  push_neg at hs
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk1
    omega
  have hmod := pow_mod_4095 k
  have hr := Nat.mod_lt k (show 12 > 0 by norm_num)
  have d3 := not_dvd_prime hp Nat.prime_three (by omega)
  have e3 := not_dvd_prime hpg Nat.prime_three (by omega)
  have d5 := not_dvd_prime hp (show Nat.Prime 5 by norm_num) (by omega)
  have e5 := not_dvd_prime hpg (show Nat.Prime 5 by norm_num) (by omega)
  have d7 := not_dvd_prime hp (show Nat.Prime 7 by norm_num) (by omega)
  have e7 := not_dvd_prime hpg (show Nat.Prime 7 by norm_num) (by omega)
  have d13 := not_dvd_prime hp (show Nat.Prime 13 by norm_num) (by omega)
  have e13 := not_dvd_prime hpg (show Nat.Prime 13 by norm_num) (by omega)
  rcases (show 2 ^ k = n + 1 ∨ 2 ^ k = n + 2 ∨ 2 ^ k = n + 3 ∨ 2 ^ k = n + 4 ∨ 2 ^ k = n + 5 ∨ 2 ^ k = n + 6 ∨ 2 ^ k = n + 7 ∨ 2 ^ k = n + 8 ∨ 2 ^ k = n + 9 ∨ 2 ^ k = n + 10 ∨ 2 ^ k = n + 11 ∨ 2 ^ k = n + 12 ∨ 2 ^ k = n + 13 ∨ 2 ^ k = n + 14 ∨ 2 ^ k = n + 15 by omega) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨k, Or.inl ⟨by generalize k % 12 = r at hmod hr ⊢; interval_cases r <;> norm_num at hmod <;> omega,
        by rw [show 2 ^ k - 1 = n by omega]; exact hp,
        by rw [show 2 ^ k + 15 = n + 16 by omega]; exact hpg⟩, show 2 ^ k - 1 = n by omega⟩)))))
  · exfalso
    have h2k : 2 ∣ 2 ^ k := dvd_pow_self 2 hk0
    have hd : 2 ∣ n := by
      obtain ⟨c, hc⟩ := h2k
      exact ⟨c - 1, by omega⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hd
    omega
  · exact Or.inl (Or.inl (Or.inr (⟨k, ⟨by generalize k % 12 = r at hmod hr ⊢; interval_cases r <;> norm_num at hmod <;> omega,
        by rw [show 2 ^ k - 3 = n by omega]; exact hp,
        by rw [show 2 ^ k + 13 = n + 16 by omega]; exact hpg⟩, show 2 ^ k - 3 = n by omega⟩)))
  · exfalso
    have h2k : 2 ∣ 2 ^ k := dvd_pow_self 2 hk0
    have hd : 2 ∣ n := by
      obtain ⟨c, hc⟩ := h2k
      exact ⟨c - 2, by omega⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hd
    omega
  · exfalso
    generalize k % 12 = r at hmod hr
    interval_cases r <;> norm_num at hmod <;> omega
  · exfalso
    have h2k : 2 ∣ 2 ^ k := dvd_pow_self 2 hk0
    have hd : 2 ∣ n := by
      obtain ⟨c, hc⟩ := h2k
      exact ⟨c - 3, by omega⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hd
    omega
  · exact Or.inl (Or.inr (⟨k, ⟨by generalize k % 12 = r at hmod hr ⊢; interval_cases r <;> norm_num at hmod <;> omega,
        by rw [show 2 ^ k - 7 = n by omega]; exact hp,
        by rw [show 2 ^ k + 9 = n + 16 by omega]; exact hpg⟩, show 2 ^ k - 7 = n by omega⟩))
  · exfalso
    have h2k : 2 ∣ 2 ^ k := dvd_pow_self 2 hk0
    have hd : 2 ∣ n := by
      obtain ⟨c, hc⟩ := h2k
      exact ⟨c - 4, by omega⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hd
    omega
  · exact Or.inr (⟨k, ⟨by generalize k % 12 = r at hmod hr ⊢; interval_cases r <;> norm_num at hmod <;> omega,
        by rw [show 2 ^ k - 9 = n by omega]; exact hp,
        by rw [show 2 ^ k + 7 = n + 16 by omega]; exact hpg⟩, show 2 ^ k - 9 = n by omega⟩)
  · exfalso
    have h2k : 2 ∣ 2 ^ k := dvd_pow_self 2 hk0
    have hd : 2 ∣ n := by
      obtain ⟨c, hc⟩ := h2k
      exact ⟨c - 5, by omega⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hd
    omega
  · exfalso
    generalize k % 12 = r at hmod hr
    interval_cases r <;> norm_num at hmod <;> omega
  · exfalso
    have h2k : 2 ∣ 2 ^ k := dvd_pow_self 2 hk0
    have hd : 2 ∣ n := by
      obtain ⟨c, hc⟩ := h2k
      exact ⟨c - 6, by omega⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hd
    omega
  · exfalso
    generalize k % 12 = r at hmod hr
    interval_cases r <;> norm_num at hmod <;> omega
  · exfalso
    have h2k : 2 ∣ 2 ^ k := dvd_pow_self 2 hk0
    have hd : 2 ∣ n := by
      obtain ⟨c, hc⟩ := h2k
      exact ⟨c - 7, by omega⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hd
    omega
  · exact Or.inl (Or.inl (Or.inl (Or.inr (⟨k, Or.inr (⟨by generalize k % 12 = r at hmod hr ⊢; interval_cases r <;> norm_num at hmod <;> omega,
        by rw [show 2 ^ k - 15 = n by omega]; exact hp,
        by rw [show 2 ^ k + 1 = n + 16 by omega]; exact hpg⟩), show 2 ^ k - 15 = n by omega⟩))))

/-! ## R1's offset-9 family is finite: difference of squares. -/

lemma k4_fin : {k : ℕ | ((k % 12 = 0) ∧ (2 ^ k - 9).Prime ∧ (2 ^ k + 7).Prime)}.Finite := by
  apply (Set.finite_lt_nat 6).subset
  intro k hk
  change k < 6
  obtain ⟨hmod, hprime, _⟩ := hk
  by_contra! hlarge
  let y := (2 : ℕ) ^ (k / 2)
  have hy : 8 ≤ y := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 3 ≤ k / 2)
  have hpow : y ^ 2 = (2 : ℕ) ^ k := by
    dsimp [y]
    rw [← pow_mul, show k / 2 * 2 = k by omega]
  let t := y - 3
  have ht : y = t + 3 := (Nat.sub_add_cancel (by omega)).symm
  have hfac : y ^ 2 - 9 = t * (y + 3) := by
    rw [ht, show (t + 3) ^ 2 = t * (t + 3 + 3) + 9 by ring]
    simp
  rw [← hpow, hfac] at hprime
  exact (Nat.not_prime_mul (show t ≠ 1 by omega) (show y + 3 ≠ 1 by omega)) hprime

/-! ## The two index lemmas. -/

lemma mersenne_index_prime (k : ℕ) (hk : (2 ^ k - 1).Prime) : k.Prime := by
  have hk0 : k ≠ 0 := by rintro rfl; norm_num at hk
  have hk1 : k ≠ 1 := by rintro rfl; norm_num at hk
  have hk2 : 2 ≤ k := by omega
  rw [Nat.prime_def_lt']
  refine ⟨hk2, ?_⟩
  intro m hm2 hmk hmdvd
  have hdvd : 2 ^ m - 1 ∣ 2 ^ k - 1 := Nat.pow_sub_one_dvd_pow_sub_one 2 hmdvd
  have hpm : 0 < 2 ^ m := Nat.pow_pos (by norm_num)
  have hpk : 0 < 2 ^ k := Nat.pow_pos (by norm_num)
  rcases hk.eq_one_or_self_of_dvd (2 ^ m - 1) hdvd with h1 | h1
  · have h2 : 2 ^ m = 2 ^ 1 := by omega
    have hm1 : m = 1 := Nat.pow_right_injective (a := 2) (by norm_num) h2
    omega
  · have h2 : 2 ^ m = 2 ^ k := by omega
    have hmk' : m = k := Nat.pow_right_injective (a := 2) (by norm_num) h2
    omega

lemma fermat_index_pow_two (k : ℕ) (hk : (2 ^ k + 1).Prime) : k = 0 ∨ ∃ j, k = 2 ^ j := by
  rcases eq_or_ne k 0 with rfl | hk0
  · exact Or.inl rfl
  · exact Or.inr (Nat.pow_of_pow_add_prime (by norm_num) hk0 hk)

/-! ## `H1 ∧ H2` refines R1's first family. -/

lemma k1_of_h1_h2 (h1 : H1) (h2 : H2) :
    {k : ℕ | ((k % 12 = 1 ∨ k % 12 = 5 ∨ k % 12 = 11) ∧ (2 ^ k - 1).Prime ∧ (2 ^ k + 15).Prime) ∨
    ((k % 12 = 4 ∨ k % 12 = 8) ∧ (2 ^ k - 15).Prime ∧ (2 ^ k + 1).Prime)}.Finite := by
  refine (h1.union h2).subset ?_
  intro k hk
  rcases hk with ⟨_, h1', h2'⟩ | ⟨_, h1', h2'⟩
  · exact Or.inl ⟨mersenne_index_prime k h1', h1', h2'⟩
  · rcases fermat_index_pow_two k h2' with rfl | ⟨j, rfl⟩
    · norm_num at h1'
    · exact Or.inr ⟨⟨j, rfl⟩, h1', h2'⟩

/-- A222227 is finite, given the four steps. -/
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a222227.main := by
  intro h1 h2 h3 h4
  exact offset_reduction (k1_of_h1_h2 h1 h2) h3 h4 k4_fin

end OMA.R_oeis_a222227_R2
