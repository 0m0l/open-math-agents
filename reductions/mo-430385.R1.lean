import OMAStatements.S_mo_430385
import Mathlib

/-!
Reduction of `mo-430385` (genus of `X_0(p)^+`, extension of Ogg's theorem to genus 1).
Credit: @bigdegenenergy.

* H1 (finite, provable now by computation): for primes `p ≤ 131` the genus-0 and genus-1
  classifications and the Riemann-Hurwitz identity for the Atkin-Lehner double cover.
* H2 (open remainder, needs a class-number upper bound): every prime `p > 131` has
  `genusX0Plus p ≥ 2`.

All other parts of the target (the `Γ_0(p)` / `W_p` algebra, the genus formula of `X_0(p)`,
the reduced-form bound, the Monster-order divisibility facts) are proved below.
-/

namespace OMA.R_mo_430385_R1

open OMA.S_mo_430385

/-- H1: the finite classification for primes `p ≤ 131`. -/
def H1 : Prop :=
  ∀ p : Nat, OMA.S_mo_430385.IsPrime p → p ≤ 131 →
    (OMA.S_mo_430385.genusX0Plus p = 0 ↔ p ∈ OMA.S_mo_430385.oggGenus0Primes) ∧
    (OMA.S_mo_430385.genusX0Plus p = 1 ↔ p ∈ OMA.S_mo_430385.genus1Primes) ∧
    (5 ≤ p → 4 * OMA.S_mo_430385.genusX0Plus p + OMA.S_mo_430385.fixedPointsWp p =
      2 * OMA.S_mo_430385.genusX0 p + 2)

/-- H2: the open tail, every prime `p > 131` has genus of `X_0(p)^+` at least 2. -/
def H2 : Prop :=
  ∀ p : Nat, OMA.S_mo_430385.IsPrime p → 131 < p → 2 ≤ OMA.S_mo_430385.genusX0Plus p

lemma isPrime_iff (p : Nat) : OMA.S_mo_430385.IsPrime p ↔ Nat.Prime p := by
  rw [Nat.prime_def]; rfl

lemma part1 (p : Nat) :
    InGamma0 p matId ∧
      (∀ M N : Mat2, InGamma0 p M → InGamma0 p N → InGamma0 p (matMul M N)) ∧
      (∀ M : Mat2, InGamma0 p M → InGamma0 p (matAdj M) ∧ matMul M (matAdj M) = matId) ∧
      matMul (atkinLehner p) (atkinLehner p) = matSmul (-(p : Int)) matId ∧
      (∀ M : Mat2, InGamma0 p M →
        ∃ M' : Mat2, InGamma0 p M' ∧
          matMul (matMul (atkinLehner p) M) (matAdj (atkinLehner p)) = matSmul (p : Int) M') := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by simp [matDet, matId], ?_⟩
    simp [matId]
  · rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ ⟨h1, h2⟩ ⟨h1', h2'⟩
    simp only [matDet] at h1 h1' h2 h2'
    refine ⟨?_, ?_⟩
    · simp only [matDet, matMul]
      have : (a * a' + b * c') * (c * b' + d * d') - (a * b' + b * d') * (c * a' + d * c')
          = (a * d - b * c) * (a' * d' - b' * c') := by ring
      rw [this, h1, h1']; norm_num
    · simp only [matMul]
      exact dvd_add (dvd_mul_of_dvd_left h2 _) (dvd_mul_of_dvd_right h2' _)
  · rintro ⟨a, b, c, d⟩ ⟨h1, h2⟩
    simp only [matDet] at h1 h2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [matDet, matAdj]; linarith
    · simp only [matAdj]; exact dvd_neg.mpr h2
    · simp only [matMul, matAdj, matId, Mat2.mk.injEq]
      refine ⟨by linarith, by ring, by ring, by linarith⟩
  · simp [matMul, matSmul, atkinLehner, matId]
  · rintro ⟨a, b, c, d⟩ ⟨h1, h2⟩
    simp only [matDet] at h1 h2
    obtain ⟨k, hk⟩ := h2
    refine ⟨⟨d, -k, -(p : Int) * b, a⟩, ⟨?_, ?_⟩, ?_⟩
    · simp only [matDet]; subst hk; linarith
    · exact ⟨-b, by ring⟩
    · simp only [matMul, matAdj, atkinLehner, matSmul, Mat2.mk.injEq]
      subst hk
      refine ⟨by ring, by ring, by ring, by ring⟩

lemma part2a (p : Nat) (hp : OMA.S_mo_430385.IsPrime p) (h5 : 5 ≤ p) :
    12 * genusX0 p + 3 * nu2 p + 4 * nu3 p = p + 1 := by
  have h2 : p % 2 ≠ 0 := by
    intro h
    rcases hp.2 2 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    rcases hp.2 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  unfold genusX0 nu2 nu3
  rw [if_neg (by omega)]
  split_ifs <;> omega

lemma part3 (D a : Nat) (b : Int) (c : Nat) (h : IsReducedForm D a b c) :
    1 ≤ a ∧ a ≤ Nat.sqrt (D / 3) ∧ isReducedPairBool D a b = true := by
  obtain ⟨ha, hnum, hlo, hhi, hac, heq, hg⟩ := h
  have hbb : b * b ≤ (a : Int) * a := by nlinarith
  have hac' : (a : Int) ≤ c := by exact_mod_cast hac
  have h3 : ((3 * a * a : Nat) : Int) ≤ (D : Int) := by
    push_cast; nlinarith
  have h3' : 3 * a * a ≤ D := by exact_mod_cast h3
  refine ⟨ha, ?_, ?_⟩
  · rw [Nat.le_sqrt, Nat.le_div_iff_mul_le (by norm_num)]
    linarith
  · have ha0 : a ≠ 0 := by omega
    have hmod : (b * b + (D : Int)) % (4 * (a : Int)) = 0 := by
      rw [hnum]; exact Int.mul_emod_right _ _
    have hdiv : (b * b + (D : Int)) / (4 * (a : Int)) = (c : Int) := by
      rw [hnum]; exact Int.mul_ediv_cancel_left _ (by omega)
    unfold isReducedPairBool
    simp only [ha0, if_false, hmod, ne_eq, not_true_eq_false, hdiv, Int.toNat_natCast]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨hlo, hhi⟩, hac⟩, ?_⟩, hg⟩
    by_cases hc : a = c
    · exact Or.inr (heq hc)
    · exact Or.inl hc

lemma pow_dvd_eq {p q k : Nat} (hp : p.Prime) (hq : q.Prime) (h : p ∣ q ^ k) : p = q :=
  (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)

lemma part4b (p : Nat) (hp' : OMA.S_mo_430385.IsPrime p) :
    p ∣ monsterOrder ↔ p ∈ oggGenus0Primes := by
  have hp : p.Prime := (isPrime_iff p).mp hp'
  constructor
  · intro h
    unfold monsterOrder at h
    rcases hp.dvd_mul.mp h with h | h
    rotate_left
    · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h]; decide
    rcases hp.dvd_mul.mp h with h | h
    rotate_left
    · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h]; decide
    rcases hp.dvd_mul.mp h with h | h
    rotate_left
    · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h]; decide
    rcases hp.dvd_mul.mp h with h | h
    rotate_left
    · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h]; decide
    rcases hp.dvd_mul.mp h with h | h
    rotate_left
    · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h]; decide
    rcases hp.dvd_mul.mp h with h | h
    rotate_left
    · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h]; decide
    rcases hp.dvd_mul.mp h with h | h
    rotate_left
    · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h]; decide
    rcases hp.dvd_mul.mp h with h | h
    rotate_left
    · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h]; decide
    rcases hp.dvd_mul.mp h with h | h
    rotate_left
    · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h]; decide
    rcases hp.dvd_mul.mp h with h | h
    rotate_left
    · rw [pow_dvd_eq hp (by norm_num) h]; decide
    rcases hp.dvd_mul.mp h with h | h
    rotate_left
    · rw [pow_dvd_eq hp (by norm_num) h]; decide
    rcases hp.dvd_mul.mp h with h | h
    rotate_left
    · rw [pow_dvd_eq hp (by norm_num) h]; decide
    rcases hp.dvd_mul.mp h with h | h
    rotate_left
    · rw [pow_dvd_eq hp (by norm_num) h]; decide
    rcases hp.dvd_mul.mp h with h | h
    · rw [pow_dvd_eq hp (by norm_num) h]; decide
    · rw [pow_dvd_eq hp (by norm_num) h]; decide
  · intro h
    simp only [oggGenus0Primes, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> decide

-- Combination proof (credit @bigdegenenergy): H1 handles all primes `p ≤ 131`,
-- H2 handles all primes `p > 131`; the remaining parts are proved above.
theorem main : H1 → H2 → type_of% @OMA.S_mo_430385.main := by
  intro h1 h2
  refine ⟨part1, ⟨fun p hp h5 => part2a p hp h5, fun p hp h5 h131 => (h1 p hp h131).2.2 h5⟩,
    part3, ⟨?_, part4b⟩, ?_, h2, ?_, rfl⟩
  · intro p hp
    by_cases hle : p ≤ 131
    · exact (h1 p hp hle).1
    · have := h2 p hp (by omega)
      simp only [oggGenus0Primes, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro h; omega
      · intro h; omega
  · intro p hp
    by_cases hle : p ≤ 131
    · exact (h1 p hp hle).2.1
    · have := h2 p hp (by omega)
      simp only [genus1Primes, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro h; omega
      · intro h; omega
  · intro p h
    simp only [genus1Primes, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨(isPrime_iff _).mpr (by norm_num), by decide⟩

end OMA.R_mo_430385_R1
