import FormalConjectures.OEIS.«114137»

/-! Two disjoint covering systems yield an odd offset that never gives a semiprime.
For each prime of a system, `2 ^ L ≡ 1` modulo it, so `2 ^ n + gap` modulo it depends only on
`n % L`; the kernel checks that every residue `r < L` is hit by some prime. -/

namespace A114137Cover

open scoped ArithmeticFunction.Omega

private def gap : ℕ := 540116963086372950416020252444056834834397468153870722613808923758552325258329600015195536434316150865047256177271991511611230912655965897541633233537969

private theorem cover {P : List ℕ} {L : ℕ} (n : ℕ)
    (h : ∃ p ∈ P, 2 ^ L ≡ 1 [MOD p] ∧ 2 ^ (n % L) + gap ≡ 0 [MOD p]) :
    ∃ p ∈ P, p ∣ 2 ^ n + gap := by
  obtain ⟨p, hp, h1, h2⟩ := h
  refine ⟨p, hp, Nat.modEq_zero_iff_dvd.mp ?_⟩
  rw [← Nat.div_add_mod n L, pow_add, pow_mul]
  exact (((h1.pow _).mul_right _).add_right _).trans (by simpa using h2)

private def primesA : List ℕ :=
  [5, 7, 11, 13, 17, 19, 31, 37, 41, 61, 73, 109, 151, 241, 331]

private def primesB : List ℕ :=
  [3, 23, 29, 43, 67, 71, 89, 97, 113, 127, 257, 281, 337, 353, 397, 433, 449, 577, 641, 673, 683, 1153, 1429, 2113, 2689, 5153, 5419, 6337, 7393, 20857, 38737, 65537, 86171, 122921, 312709, 599479, 6700417, 7416361, 15790321]

private theorem coverA (n : ℕ) : ∃ p ∈ primesA, p ∣ 2 ^ n + gap :=
  cover n ((by decide +kernel : ∀ r < 360, ∃ p ∈ primesA, 2 ^ 360 ≡ 1 [MOD p] ∧
    2 ^ r + gap ≡ 0 [MOD p]) _ (n.mod_lt (by omega)))

set_option maxRecDepth 100000 in
private theorem coverB (n : ℕ) : ∃ p ∈ primesB, p ∣ 2 ^ n + gap := by
  by_cases h : n % 4 = 2
  · exact cover n ((by decide +kernel : ∀ r < 6336, r % 4 = 2 → ∃ p ∈ primesB,
      2 ^ 6336 ≡ 1 [MOD p] ∧ 2 ^ r + gap ≡ 0 [MOD p]) _ (n.mod_lt (by omega)) (by omega))
  · exact cover n ((by decide +kernel : ∀ r < 3360, r % 4 ≠ 2 → ∃ p ∈ primesB,
      2 ^ 3360 ≡ 1 [MOD p] ∧ 2 ^ r + gap ≡ 0 [MOD p]) _ (n.mod_lt (by omega)) (by omega))

private theorem factor_bounds : ∀ p ∈ primesA, ∀ q ∈ primesB,
    1 < p ∧ 1 < q ∧ Nat.Coprime p q ∧ p * q < gap := by decide

private theorem no_semiprime (n : ℕ) : ¬ (2 ^ n + gap).IsSemiprime := by
  rintro ⟨-, hf⟩
  obtain ⟨p, hpa, hp⟩ := coverA n
  obtain ⟨q, hqb, hq⟩ := coverB n
  obtain ⟨hp', hq', hc, hlt⟩ := factor_bounds p hpa q hqb
  obtain ⟨d, hd⟩ := hc.mul_dvd_of_dvd_of_dvd hp hq
  have hd' : 1 < d := Nat.lt_of_mul_lt_mul_left (a := p * q)
    (by rw [mul_one, ← hd]; exact hlt.trans_le (Nat.le_add_left _ _))
  rw [hd, ArithmeticFunction.cardFactors_mul (by positivity) (by omega),
    ArithmeticFunction.cardFactors_mul (by omega) (by omega)] at hf
  have := ArithmeticFunction.cardFactors_pos_iff_one_lt.2 hp'
  have := ArithmeticFunction.cardFactors_pos_iff_one_lt.2 hq'
  have := ArithmeticFunction.cardFactors_pos_iff_one_lt.2 hd'
  omega

end A114137Cover

open A114137Cover in
theorem OMA.disproof : ¬ (type_of% @OeisA114137.conjecture2) := fun h => by
  obtain ⟨n, hn⟩ := h gap (by decide)
  let s := {v | 2 ^ n < v ∧ v.IsSemiprime ∧ Odd v}
  change sInf s - 2 ^ n = gap at hn
  have : 0 < gap := by decide
  have hv : sInf s ∈ s :=
    Nat.sInf_mem (Nat.nonempty_of_pos_sInf (by have := Nat.zero_le (2 ^ n); omega))
  exact no_semiprime n ((show sInf s = 2 ^ n + gap by omega) ▸ hv.2.1)
