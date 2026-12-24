import OMAReductions.R_mo_439892_R1_H1_R2
import Mathlib

namespace GoldSmall

/-- Trial division by `d, d + 1, ...` while `d * d ≤ n`, with `fuel` steps. -/
def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => if n < d * d then true else (n % d != 0 && noDiv n fuel (d + 1))

def isP (n : ℕ) : Bool := decide (2 ≤ n) && noDiv n n 2

/-- Some split `n = q + (n - q)` with `2 ≤ q ≤ n - 2` into two numbers passing `isP`. -/
def goodN (n : ℕ) : Bool := (List.range' 2 (n - 3)).any (fun q => isP q && isP (n - q))

lemma noDiv_spec (n : ℕ) : ∀ fuel d, noDiv n fuel d = true →
    ∀ m, d ≤ m → m < d + fuel → m * m ≤ n → ¬ m ∣ n := by
  intro fuel
  induction fuel with
  | zero =>
    intro d _ m h1 h2 _ _
    omega
  | succ f ih =>
    intro d h m h1 h2 h3 hdvd
    simp only [noDiv] at h
    split_ifs at h with hlt
    · have hdm : d * d ≤ m * m := Nat.mul_le_mul h1 h1
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le h1 with heq | hgt
      · subst heq
        exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) h.2 m hgt (by omega) h3 hdvd

lemma isP_prime {n : ℕ} (h : isP n = true) : n.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h.1, fun m hm hle => ?_⟩
  have hmm : m * m ≤ n := Nat.le_sqrt.mp hle
  have hm2 : m ≤ m * m := Nat.le_mul_self m
  exact noDiv_spec n n 2 h.2 m hm (by omega) hmm

theorem chk : (List.range' 2 1500).all (fun k => goodN (2 * k)) = true := by decide +kernel

end GoldSmall

theorem OMA.solution : OMA.R_mo_439892_R1_H1_R2.H1 := by
  unfold OMA.R_mo_439892_R1_H1_R2.H1
  intro _ p hp h6 _ hle
  have h2 := hp.two_le
  have h7 : 7 ≤ p := by omega
  obtain ⟨k, hk⟩ : ∃ k, p + 1 = 2 * k := ⟨(p + 1) / 2, by omega⟩
  have hkmem : k ∈ List.range' 2 1500 := by
    first
      | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩
      | (simp; omega)
  have hg : GoldSmall.goodN (2 * k) = true := List.all_eq_true.mp GoldSmall.chk k hkmem
  unfold GoldSmall.goodN at hg
  obtain ⟨q, hq, hqq⟩ := List.any_eq_true.mp hg
  simp only [Bool.and_eq_true] at hqq
  have hqr : 2 ≤ q ∧ q < 2 + (2 * k - 3) := by
    first
      | exact List.mem_range'_1.mp hq
      | (simp at hq; omega)
  refine ⟨q, 2 * k - q, GoldSmall.isP_prime hqq.1, GoldSmall.isP_prime hqq.2, by omega⟩
