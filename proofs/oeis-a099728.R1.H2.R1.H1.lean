import OMAReductions.R_oeis_a099728_R1_H2_R1
import Mathlib

-- Step H1 (n = 301): the 301st lesser twin prime is lesserTwin 300 = 17291 (exactly 300 lesser
-- twin primes lie below 17291, counted by the kernel with a sound and complete trial-division
-- test, then Nat.nth_count). With b = 32: (17291 - 32^2)^2 - 32 = 264615257, and 264615257,
-- 264615259 are both prime (same test), so isGoodB 301 32 holds.

namespace TwinA099728

/-- Trial division by `d, d + 1, ...` while `d * d ≤ n`, with `fuel` steps. -/
def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => if n < d * d then true else (n % d != 0 && noDiv n fuel (d + 1))

def isP (n : ℕ) : Bool := decide (2 ≤ n) && noDiv n n 2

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

lemma noDiv_complete (n : ℕ) : ∀ fuel d, (∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n) →
    noDiv n fuel d = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro d _
    rfl
  | succ f ih =>
    intro d h
    simp only [noDiv]
    split_ifs with hlt
    · rfl
    · have hd : ¬ d ∣ n := h d le_rfl (by omega)
      have hmod : ¬ n % d = 0 := fun h0 => hd (Nat.dvd_of_mod_eq_zero h0)
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨hmod, ih (d + 1) (fun m hm hmm => h m (by omega) hmm)⟩

lemma isP_of_prime {n : ℕ} (hp : n.Prime) : isP n = true := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hp.two_le, noDiv_complete n n 2 (fun m hm hmm hdvd => ?_)⟩
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | h1
  · omega
  · have h2 := hp.two_le
    rw [h1] at hmm
    nlinarith

def tw (q : ℕ) : Bool := isP q && isP (q + 2)

lemma tw_iff (q : ℕ) : (q.Prime ∧ (q + 2).Prime) ↔ tw q = true := by
  simp only [tw, Bool.and_eq_true]
  exact ⟨fun h => ⟨isP_of_prime h.1, isP_of_prime h.2⟩, fun h => ⟨isP_prime h.1, isP_prime h.2⟩⟩

theorem cnt : ((Finset.range 17291).filter (fun q => tw q = true)).card = 300 := by
  decide +kernel

lemma count_eq : Nat.count (fun q => q.Prime ∧ (q + 2).Prime) 17291 = 300 := by
  rw [Nat.count_eq_card_filter_range, Finset.filter_congr (fun q _ => tw_iff q)]
  exact cnt

lemma lesser : OMA.S_oeis_a099728.lesserTwin 300 = 17291 := by
  unfold OMA.S_oeis_a099728.lesserTwin
  have hp : (17291 : ℕ).Prime ∧ (17291 + 2 : ℕ).Prime := (tw_iff 17291).mpr (by decide +kernel)
  have h := Nat.nth_count (p := fun q => q.Prime ∧ (q + 2).Prime) hp
  rw [count_eq] at h
  exact h

lemma cand : OMA.S_oeis_a099728.candidateValue 17291 32 = 264615257 := by
  unfold OMA.S_oeis_a099728.candidateValue
  first
    | decide +kernel
    | rfl
    | norm_num

end TwinA099728

theorem OMA.solution : OMA.R_oeis_a099728_R1_H2_R1.H1 := by
  intro n _ hn
  subst hn
  refine ⟨32, ?_⟩
  show 1 ≤ 32 ∧ OMA.S_oeis_a099728.lesserTwin 300 <
      OMA.S_oeis_a099728.candidateValue (OMA.S_oeis_a099728.lesserTwin 300) 32 ∧
      Nat.Prime (OMA.S_oeis_a099728.candidateValue (OMA.S_oeis_a099728.lesserTwin 300) 32) ∧
      Nat.Prime (OMA.S_oeis_a099728.candidateValue (OMA.S_oeis_a099728.lesserTwin 300) 32 + 2)
  rw [TwinA099728.lesser, TwinA099728.cand]
  refine ⟨by norm_num, by norm_num, TwinA099728.isP_prime ?_, TwinA099728.isP_prime ?_⟩
  · decide +kernel
  · decide +kernel
