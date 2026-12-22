import OMAReductions.R_arxiv_2404_04085_R1_H1_R2
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic

-- Credit: @ajghergich
open Finset

private lemma carry (r s q : ℕ) (hq : 1 < q) (hd : q ∣ r + s + 1) :
    q ≤ (2*r)%q + (2*r)%q ∨ q ≤ r%q + r%q ∨
    q ≤ (2*s)%q + (2*s)%q ∨ q ≤ s%q + s%q := by
  have hr := Nat.mod_lt r (by omega : 0 < q)
  have hs := Nat.mod_lt s (by omega : 0 < q)
  have h := Nat.mod_eq_zero_of_dvd hd
  have he : (r%q + s%q + 1)%q = 0 := by
    rw [Nat.add_mod (r+s) 1 q, Nat.add_mod r s q] at h
    rw [Nat.mod_eq_of_lt hq] at h
    rwa [Nat.mod_add_mod] at h
  have hsum : r%q + s%q + 1 = q := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl | hg
    · rw [Nat.mod_eq_of_lt hl] at he
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : q ≤ r%q+s%q+1), Nat.mod_eq_of_lt (by omega : r%q+s%q+1-q < q)] at he
      omega
  by_cases h1 : q ≤ r%q + r%q
  · exact Or.inr (Or.inl h1)
  by_cases h2 : q ≤ s%q + s%q
  · exact Or.inr (Or.inr (Or.inr h2))
  left
  rw [show 2*r = r+r by omega, Nat.add_mod, Nat.mod_eq_of_lt (by omega : r%q+r%q < q)]
  omega

private lemma packet (r s : ℕ) :
    r + s + 1 ∣ (4*r).choose (2*r) * (2*r).choose r * ((4*s).choose (2*s) * (2*s).choose s) := by
  have h₁ : (4*r).choose (2*r) ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have h₂ : (2*r).choose r ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have h₃ : (4*s).choose (2*s) ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have h₄ : (2*s).choose s ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hn : r+s+1 ≠ 0 := by omega
  apply (Nat.factorization_le_iff_dvd hn (mul_ne_zero (mul_ne_zero h₁ h₂) (mul_ne_zero h₃ h₄))).mp
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul (mul_ne_zero h₁ h₂) (mul_ne_zero h₃ h₄), Nat.factorization_mul h₁ h₂, Nat.factorization_mul h₃ h₄]
    simp only [Finsupp.add_apply]
    let m := (r+s+1).factorization p
    let b := m + Nat.log p (4*r) + Nat.log p (2*r) + Nat.log p (4*s) + Nat.log p (2*s) + 1
    rw [Nat.factorization_choose hp (by omega : 2*r ≤ 4*r) (by dsimp [b]; omega : Nat.log p (4*r) < b),
        Nat.factorization_choose hp (by omega : r ≤ 2*r) (by dsimp [b]; omega : Nat.log p (2*r) < b),
        Nat.factorization_choose hp (by omega : 2*s ≤ 4*s) (by dsimp [b]; omega : Nat.log p (4*s) < b),
        Nat.factorization_choose hp (by omega : s ≤ 2*s) (by dsimp [b]; omega : Nat.log p (2*s) < b)]
    rw [show 4*r-2*r=2*r by omega, show 2*r-r=r by omega, show 4*s-2*s=2*s by omega, show 2*s-s=s by omega]
    let A := (Ico 1 b).filter (fun i => p^i ≤ (2*r)%p^i + (2*r)%p^i)
    let B := (Ico 1 b).filter (fun i => p^i ≤ r%p^i + r%p^i)
    let C := (Ico 1 b).filter (fun i => p^i ≤ (2*s)%p^i + (2*s)%p^i)
    let D := (Ico 1 b).filter (fun i => p^i ≤ s%p^i + s%p^i)
    change m ≤ A.card + B.card + (C.card + D.card)
    have hsub : Ico 1 (m+1) ⊆ (A ∪ B) ∪ (C ∪ D) := by
      intro i hi
      have hi' := mem_Ico.mp hi
      have hib : i ∈ Ico 1 b := mem_Ico.mpr ⟨hi'.1, by dsimp [b]; omega⟩
      have hq : 1 < p^i := one_lt_pow₀ hp.one_lt (by omega : i ≠ 0)
      have hd : p^i ∣ r+s+1 := (hp.pow_dvd_iff_le_factorization hn).mpr (by change i ≤ m; omega)
      have hc := carry r s (p^i) hq hd
      simp only [mem_union, A, B, C, D, mem_filter, hib, true_and]
      tauto
    have hcard := card_le_card hsub
    rw [Nat.card_Ico] at hcard
    have hab := card_union_le A B
    have hcd := card_union_le C D
    have habcd := card_union_le (A ∪ B) (C ∪ D)
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

-- Shvets, arXiv:2607.19427, Lemma 3.2.
theorem OMA.solution : OMA.R_arxiv_2404_04085_R1_H1_R2.H1 := packet
