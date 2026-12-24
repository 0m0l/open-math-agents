import OMAStatements.S_oeis_a242755

-- Credit: @TheBeems
-- Inverse residue viewpoint: desk #843918 and #885034, OEIS A242755.
namespace OMA.R_oeis_a242755_R1

open OMA.S_oeis_a242755

def H1 : Prop :=
  ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ B < 2 ^ m ∧ ∃ S : Finset ℕ,
    3 * 2 ^ m < S.card * m ^ 2 ∧
    ∀ p ∈ S, 2 ^ m < p ∧ p ≤ 2 * 2 ^ m ∧ p.Prime ∧
      ∃ q : ℕ, 2 ≤ q ∧ q < p ∧ Nat.primeCounting p * q ≡ 1 [MOD p] ∧
        ∀ d : ℕ, d ∣ q → 1 < d → 2 * 2 ^ m < d ^ 3

def H2 : Prop :=
  ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ S : Finset ℕ,
    (∀ p ∈ S, 2 ^ m < p ∧ p ≤ 2 * 2 ^ m ∧ p.Prime ∧
      ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a * b < p ∧ Nat.primeCounting p * (a * b) ≡ 1 [MOD p] ∧
        ∀ d : ℕ, d ∣ a * b → 1 < d → 2 * 2 ^ m < d ^ 3) →
    S.card * m ^ 2 ≤ 2 * 2 ^ m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242755.main := by
  intro h1 h2 hfin
  obtain ⟨B, hb⟩ := hfin.bddAbove
  obtain ⟨M, bound⟩ := h2
  obtain ⟨m, hm, hx, S, hs, good⟩ := h1 (B + M)
  have small : S.card * m ^ 2 ≤ 2 * 2 ^ m := by
    apply bound m (by omega) S
    intro p hp
    obtain ⟨hl, hu, hprime, q, hq, hqp, hmod, rough⟩ := good p hp
    have h : ¬ ∀ d < q, d ∣ q → d = 1 := by
      intro hd
      have hqprime := Nat.prime_def_lt.mpr ⟨hq, hd⟩
      have hpB : p ≤ B := hb (show T p from ⟨hprime, q, hqprime, hqp, hmod⟩)
      omega
    push Not at h
    obtain ⟨a, ha, ⟨b, he⟩, hne⟩ := h
    subst q
    refine ⟨hl, hu, hprime, a, b, ?_, ?_, hqp, hmod, rough⟩
    · by_contra! hle
      have hz : a = 0 := by omega
      simp [hz] at hq
    · by_contra! hle
      have hz : b = 0 ∨ b = 1 := by omega
      rcases hz with hz | hz <;> simp [hz] at ha
  omega

end OMA.R_oeis_a242755_R1
