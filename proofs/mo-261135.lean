import OMAStatements.S_mo_261135
import Mathlib

namespace OMA_H_S
open OMA.S_mo_261135 Complex

lemma nz {w : ℂ} (h : 1 < w.re) : completedRiemannZeta w ≠ 0 := by
  intro h0
  have hw : w ≠ 0 := by
    intro e; rw [e] at h; simp at h; linarith
  have := riemannZeta_def_of_ne_zero hw
  rw [h0, zero_div] at this
  exact riemannZeta_ne_zero_of_one_lt_re h this

lemma memI {n : ℕ} (w : Equiv.Perm (Fin n)) (a : Fin n × Fin n) :
    a ∈ invSet w ↔ a.1 < a.2 ∧ w a.2 < w a.1 := by
  unfold invSet
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

lemma cocycle (n : ℕ) (w₁ w₂ : Equiv.Perm (Fin n)) (s : Fin n → ℂ)
    (H : ∀ α ∈ invSet w₁, w₂ (w₁ α.1) > w₂ (w₁ α.2)) :
    glnC (w₂ * w₁) s = glnC w₁ s * glnC w₂ (s ∘ (w₁.symm)) := by
  classical
  have H' : ∀ i j : Fin n, i < j → w₁ j < w₁ i → w₂ (w₁ j) < w₂ (w₁ i) := by
    intro i j h1 h2
    exact H (i, j) ((memI _ _).2 ⟨h1, h2⟩)
  have hsplit : invSet (w₂ * w₁) = invSet w₁ ∪ (invSet (w₂ * w₁) \ invSet w₁) := by
    refine (Finset.union_sdiff_of_subset ?_).symm
    rintro ⟨i, j⟩ h
    rw [memI] at h ⊢
    exact ⟨h.1, by simpa using H' i j h.1 h.2⟩
  unfold glnC
  rw [hsplit, Finset.prod_union Finset.disjoint_sdiff]
  congr 1
  refine Finset.prod_bij' (fun a _ => (w₁ a.1, w₁ a.2)) (fun b _ => (w₁.symm b.1, w₁.symm b.2))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ h
    simp only [Finset.mem_sdiff, memI, Equiv.Perm.mul_apply] at h ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨?_, h2⟩
    rcases lt_trichotomy (w₁ i) (w₁ j) with h4 | h4 | h4
    · exact h4
    · exact absurd (w₁.injective h4) h1.ne
    · exact absurd ⟨h1, h4⟩ h3
  · rintro ⟨a, b⟩ h
    simp only [Finset.mem_sdiff, memI, Equiv.Perm.mul_apply, Equiv.apply_symm_apply] at h ⊢
    obtain ⟨h1, h2⟩ := h
    have h3 : w₁.symm a < w₁.symm b := by
      rcases lt_trichotomy (w₁.symm a) (w₁.symm b) with h4 | h4 | h4
      · exact h4
      · exact absurd (w₁.symm.injective h4) h1.ne
      · have := H' _ _ h4 (by simpa using h1)
        simp at this
        exact absurd h2 (not_lt.2 this.le)
    exact ⟨⟨h3, h2⟩, fun h => absurd h1 (not_lt.2 h.2.le)⟩
  · intro a _; simp
  · intro a _; simp
  · intro a _; simp

lemma funeq (n : ℕ) (s : Fin n → ℂ)
    (H : ∀ i j : Fin n, i < j →
        completedRiemannZeta (s i - s j) ≠ 0 ∧ completedRiemannZeta (s i - s j + 1) ≠ 0) :
    glnC (Fin.revPerm (n := n)) s * glnC (Fin.revPerm (n := n)) (s ∘ Fin.revPerm) = 1 := by
  have mem : ∀ a : Fin n × Fin n, a ∈ invSet (Fin.revPerm (n := n)) ↔ a.1 < a.2 := by
    intro a
    rw [memI]; simp [Fin.revPerm_apply, Fin.rev_lt_rev]
  have h2 : glnC (Fin.revPerm (n := n)) (s ∘ Fin.revPerm)
      = ∏ α ∈ invSet (Fin.revPerm (n := n)),
        completedRiemannZeta (s α.2 - s α.1) / completedRiemannZeta (s α.2 - s α.1 + 1) := by
    unfold glnC
    refine Finset.prod_bij' (fun a _ => (a.2.rev, a.1.rev)) (fun a _ => (a.2.rev, a.1.rev))
      ?_ ?_ ?_ ?_ ?_
    · intro a ha; rw [mem] at ha ⊢; exact Fin.rev_lt_rev.2 ha
    · intro a ha; rw [mem] at ha ⊢; exact Fin.rev_lt_rev.2 ha
    · intro a _; simp
    · intro a _; simp
    · intro a _; simp [Fin.revPerm_apply]
  rw [h2]
  unfold glnC
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun a ha => ?_
  rw [mem] at ha
  obtain ⟨h1, h3⟩ := H _ _ ha
  have e1 : completedRiemannZeta (s a.2 - s a.1) = completedRiemannZeta (s a.1 - s a.2 + 1) := by
    rw [← completedRiemannZeta_one_sub]; ring_nf
  have e2 : completedRiemannZeta (s a.2 - s a.1 + 1) = completedRiemannZeta (s a.1 - s a.2) := by
    rw [← completedRiemannZeta_one_sub (s a.1 - s a.2)]; ring_nf
  rw [e1, e2]
  field_simp

lemma tele (p q : ℕ) (hp : 1 ≤ p) (z : ℂ)
    (H : ∀ k : ℕ, k ≤ p + q → completedRiemannZeta (z - (p : ℂ) + 1 + (k : ℂ)) ≠ 0) :
    maxParC p q z = ∏ j : Fin q,
          completedRiemannZeta (z - ((p - 1 : ℕ) : ℂ) + (j.val : ℂ)) /
          completedRiemannZeta (z + 1 + (j.val : ℂ)) := by
  unfold maxParC
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hj := j.isLt
  have key : ∀ m : ℕ, m ≤ p →
      ∏ i ∈ Finset.range m, completedRiemannZeta (z - (i : ℂ) + (j.val : ℂ)) /
        completedRiemannZeta (z - (i : ℂ) + (j.val : ℂ) + 1)
      = completedRiemannZeta (z - (m : ℂ) + 1 + (j.val : ℂ)) /
          completedRiemannZeta (z + 1 + (j.val : ℂ)) := by
    intro m
    induction m with
    | zero =>
      intro _
      have h := H (p + j.val) (by omega)
      have e : z - (p : ℂ) + 1 + ((p + j.val : ℕ) : ℂ) = z + 1 + (j.val : ℂ) := by
        push_cast; ring
      rw [e] at h
      have e' : z - ((0 : ℕ) : ℂ) + 1 + (j.val : ℂ) = z + 1 + (j.val : ℂ) := by
        push_cast; ring
      rw [Finset.prod_range_zero, e', div_self h]
    | succ m ih =>
      intro hm
      rw [Finset.prod_range_succ, ih (by omega)]
      have h := H (p - m + j.val) (by omega)
      have e : z - (p : ℂ) + 1 + ((p - m + j.val : ℕ) : ℂ) = z - (m : ℂ) + 1 + (j.val : ℂ) := by
        rw [Nat.cast_add, Nat.cast_sub (by omega : m ≤ p)]; ring
      rw [e] at h
      have e1 : z - (m : ℂ) + (j.val : ℂ) + 1 = z - (m : ℂ) + 1 + (j.val : ℂ) := by ring
      have e2 : z - ((m + 1 : ℕ) : ℂ) + 1 + (j.val : ℂ) = z - (m : ℂ) + (j.val : ℂ) := by
        push_cast; ring
      rw [e1, e2]
      generalize completedRiemannZeta (z - (m : ℂ) + 1 + (j.val : ℂ)) = A at h ⊢
      field_simp
  rw [Fin.prod_univ_eq_prod_range (fun i : ℕ => completedRiemannZeta (z - (i : ℂ) + (j.val : ℂ)) /
        completedRiemannZeta (z - (i : ℂ) + (j.val : ℂ) + 1)), key p le_rfl]
  congr 2
  rw [Nat.cast_sub hp]; push_cast; ring

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_261135.main := by
  refine ⟨OMA_H_S.cocycle, OMA_H_S.funeq, fun p q hp z H => OMA_H_S.tele p q hp z H, ?_, ?_, ?_, ?_⟩
  · intro n hn z H
    rw [OMA_H_S.tele (n - 1) 1 (by omega) z (fun k hk => H k (by omega))]
    simp [Nat.sub_sub]
  · intro n _ z h1 h2
    have e1 : completedRiemannZeta ((((n - 2 : ℕ) : ℂ) - z) - ((n - 2 : ℕ) : ℂ))
        = completedRiemannZeta (z + 1) := by
      rw [← completedRiemannZeta_one_sub (z+1)]; ring_nf
    have e2 : completedRiemannZeta ((((n - 2 : ℕ) : ℂ) - z) + 1)
        = completedRiemannZeta (z - ((n - 2 : ℕ) : ℂ)) := by
      rw [← completedRiemannZeta_one_sub (z - ((n - 2 : ℕ) : ℂ))]; ring_nf
    rw [e1, e2]
    field_simp
  · intro p q hp hq
    have c : ((p - 1 : ℕ) : ℂ) = (p : ℂ) - 1 := by rw [Nat.cast_sub hp]; simp
    refine ⟨by rw [c]; ring, ?_, ?_, ?_⟩
    · intro j hj
      refine ⟨by omega, OMA_H_S.nz ?_⟩
      have : (1:ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hj
      rw [c]; simp; linarith
    · intro j
      refine ⟨by omega, OMA_H_S.nz ?_⟩
      have : (1:ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have : (0:ℝ) ≤ (j.val : ℝ) := by positivity
      simp; linarith
    · intro k hk
      dsimp only
      by_cases h1 : k + 1 < p
      · rw [if_pos (by omega), if_pos h1]; push_cast; ring
      · by_cases h2 : k < p
        · have h3 : p = k + 1 := by omega
          rw [if_pos h2, if_neg h1, h3]
          simp
        · rw [if_neg h2, if_neg h1]
          have : k + 1 - p = (k - p) + 1 := by omega
          rw [this]; push_cast; ring
  · intro p q hp z hz j
    have : (1:ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have : (0:ℝ) ≤ (j.val : ℝ) := by positivity
    have c : ((p - 1 : ℕ) : ℂ) = (p : ℂ) - 1 := by rw [Nat.cast_sub hp]; simp
    constructor
    · apply OMA_H_S.nz; rw [c]; simp; linarith
    · apply OMA_H_S.nz; simp; linarith
