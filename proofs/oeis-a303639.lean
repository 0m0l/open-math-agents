import OMAStatements.S_oeis_a303639
import Mathlib

-- Problem: A303639 disproof at n = 800322180. Here d <= 15 since binomial(33,16) > n, and for each of the
-- 136 pairs c <= d <= 15 one of the 40 primes q = 3 mod 4 below divides n - binomial c - binomial d to an
-- odd power (padicValNat, kernel check), so that remainder is not a sum of two squares.

namespace OMA.Sonnet_303639
open OMA.S_oeis_a303639

def qs : List ℕ := [3, 7, 11, 19, 23, 31, 43, 59, 67, 127, 139, 163, 199, 223, 227, 467, 563, 643, 647, 719, 887, 991, 1999, 2819, 3331, 5843, 7591, 78607, 284003, 689891, 4326031, 7923067, 12504647, 19990307, 26905651, 27594131, 79512187, 200057419, 200080511, 399984727]

set_option maxRecDepth 100000 in
lemma ns (r : ℕ) (h : qs.any fun q => q % 4 == 3 && padicValNat q r % 2 == 1) :
    ¬ ∃ x y, r = x ^ 2 + y ^ 2 := by
  have hp : ∀ q ∈ qs, q.Prime := by norm_num [qs]
  obtain ⟨q, hq, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hr0 : r ≠ 0 := by rintro rfl; simp at h
  have := dvd_of_one_le_padicValNat (by omega : 1 ≤ padicValNat q r)
  intro hr
  obtain ⟨m, hm⟩ := Nat.eq_sq_add_sq_iff.1 hr q (Nat.mem_primeFactors.2 ⟨hp q hq, this, hr0⟩) h.1
  omega

set_option maxRecDepth 100000 in
lemma chk : ∀ d < 16, ∀ c ≤ d, binomial c + binomial d ≤ 800322180 →
    qs.any fun q => q % 4 == 3 && padicValNat q (800322180 - binomial c - binomial d) % 2 == 1 := by
  decide +kernel
end OMA.Sonnet_303639

open OMA.Sonnet_303639 OMA.S_oeis_a303639 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a303639.main) := by
  intro h
  obtain ⟨a, b, c, d, -, hcd, hn⟩ := h 800322180 (by norm_num)
  have hd : d < 16 := by
    by_contra hd
    have h1 : (33 : ℕ).choose 16 ≤ (2 * d + 1).choose 16 := Nat.choose_le_choose 16 (by omega)
    have h2 := Nat.choose_le_middle 16 (2 * d + 1)
    rw [show (2 * d + 1) / 2 = d by omega] at h2
    have h3 : (33 : ℕ).choose 16 = 1166803110 := by decide +kernel
    simp only [binomial] at hn
    omega
  exact ns _ (chk d hd c hcd (by omega)) ⟨a, b, by omega⟩
