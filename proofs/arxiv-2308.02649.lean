import OMAStatements.S_arxiv_2308_02649
import Mathlib

open OMA.S_arxiv_2308_02649 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2308_02649.main := by
  intro n σ hσ i hi
  by_contra hne
  set a := σ i with ha
  set b := σ (Fin.rev i) with hb
  have hab : (a : ℕ) ≠ b := by
    intro h
    have : σ i = σ (Fin.rev i) := Fin.ext h
    have := σ.injective this
    have h2 := congrArg Fin.val this
    simp [Fin.val_rev] at h2
    omega
  have hbr : (b : ℕ) + a + 2 ≠ 2 * n + 1 := by
    intro h; apply hne; omega
  have ha2 := a.isLt
  have hb2 := b.isLt
  let μ : Fin (2 * n) → ℤ := fun k =>
    if (k : ℕ) = a ∨ (k : ℕ) = b then 1
    else if (k : ℕ) + a + 1 = 2 * n ∨ (k : ℕ) + b + 1 = 2 * n then 0
    else if (k : ℕ) < n then 1 else 0
  have hμ : μ ∈ X0 n := by
    refine ⟨1, fun j hj => ?_⟩
    simp only [μ, Fin.val_rev]
    have hj2 := j.isLt
    split_ifs <;> omega
  have hμle : ∀ k, μ k ≤ 1 := by
    intro k; simp only [μ]; split_ifs <;> omega
  obtain ⟨w, hw⟩ := hσ μ hμ
  have h1 := hw i hi
  simp only [act, μ, Fin.val_rev] at h1
  have h1' : w = 2 := by
    rw [← ha, ← hb] at h1
    simp only [if_true, true_or, or_true] at h1
    omega
  set q := σ.symm (Fin.rev a) with hq
  have hσq : σ q = Fin.rev a := by simp [hq]
  have hμr : μ (Fin.rev a) = 0 := by
    simp only [μ, Fin.val_rev]
    have := a.isLt
    split_ifs <;> omega
  rcases lt_or_ge (q : ℕ) n with hqn | hqn
  · have := hw q hqn
    simp only [act] at this
    have := hμle (σ (Fin.rev q))
    simp only [act] at *
    rw [hσq, hμr] at *
    omega
  · have hrq : ((Fin.rev q : Fin (2 * n)) : ℕ) < n := by
      have := q.isLt
      simp [Fin.val_rev]; omega
    have h3 := hw (Fin.rev q) hrq
    simp only [act, Fin.rev_rev] at h3
    have := hμle (σ (Fin.rev q))
    rw [hσq, hμr] at h3
    omega
