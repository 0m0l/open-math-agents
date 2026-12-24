import OMAReductions.R_oeis_a287877_R1

/-!
# A287877: finite strict descent or named fixed point

For every seed from 100 through 4095, one of the next ten iterates is
strictly smaller or a listed fixed point. This uses the upstream decimal map
directly, without a replacement evaluator or smoothness assumptions.
Source: https://oeis.org/A287877
Credit: @kimihiro64
-/

namespace OMA.R_oeis_a287877_R1_H2_R1

open OMA.S_oeis_a287877

private def good (n m : ℕ) : Prop :=
  m < n ∨ m = 2592 ∨ m = 24547284284866560000000000

private instance (n m : ℕ) : Decidable (good n m) := by
  unfold good
  infer_instance

set_option maxRecDepth 3000 in
set_option maxHeartbeats 4000000 in
private theorem blocks (b : ℕ) (hb : b < 32) :
    ∀ r : Fin 128, 100 ≤ 128*b+r.val →
      ∃ k : Fin 10, good (128*b+r.val) (f^[k.val+1] (128*b+r.val)) := by
  interval_cases b <;> decide +kernel

private theorem small (n : ℕ) (hn : 100 ≤ n) (hu : n < 4096) :
    ∃ k : ℕ, good n (f^[k+1] n) := by
  let b := n/128
  let r : Fin 128 := ⟨n%128, Nat.mod_lt n (by decide)⟩
  have hbr : 128*b+r.val = n := by
    dsimp [b,r]
    omega
  have hb : b < 32 := by
    dsimp [b]
    omega
  obtain ⟨k,hk⟩ := blocks b hb r (by rwa [hbr])
  rw [hbr] at hk
  exact ⟨k.val,hk⟩

/-- Even remaining seeds have no witness in the first ten steps. -/
def H1 : Prop := ∀ n : ℕ, 4096 ≤ n → Even n → ¬ 100 ∣ n →
  (∀ p : ℕ, p.Prime → p ∣ n → p ≤ 7) →
  (∀ j < 10, n ≤ f^[j+1] n ∧ f^[j+1] n ≠ 2592 ∧ f^[j+1] n ≠ 24547284284866560000000000) →
  ∃ k : ℕ, f^[k+1] n < n ∨ f^[k+1] n = 2592 ∨ f^[k+1] n = 24547284284866560000000000

/-- Odd remaining seeds have no witness in the first ten steps. -/
def H2 : Prop := ∀ n : ℕ, 4096 ≤ n → Odd n →
  (∀ p : ℕ, p.Prime → p ∣ n → p ≤ 7) →
  (∀ j < 10, n ≤ f^[j+1] n ∧ f^[j+1] n ≠ 2592 ∧ f^[j+1] n ≠ 24547284284866560000000000) →
  ∃ k : ℕ, f^[k+1] n < n ∨ f^[k+1] n = 2592 ∨ f^[k+1] n = 24547284284866560000000000

theorem main : H1 → H2 → OMA.R_oeis_a287877_R1.H2 := by
  intro h1 h2 n hn h100 hs
  by_cases hlt : n < 4096
  · exact small n hn hlt
  by_cases hshort : ∃ k : ℕ, k < 10 ∧ good n (f^[k+1] n)
  · obtain ⟨k,_,hk⟩ := hshort
    exact ⟨k,hk⟩
  have hg (j : ℕ) (hj : j < 10) :
      n ≤ f^[j+1] n ∧ f^[j+1] n ≠ 2592 ∧ f^[j+1] n ≠ 24547284284866560000000000 := by
    have no : ¬ good n (f^[j+1] n) := fun h => hshort ⟨j,hj,h⟩
    simpa only [good, not_or, not_lt] using no
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n (by omega) he h100 hs hg
  · exact h2 n (by omega) ho hs hg

end OMA.R_oeis_a287877_R1_H2_R1
