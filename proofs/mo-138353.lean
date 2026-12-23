import OMAStatements.S_mo_138353
import Mathlib

open OMA.S_mo_138353

lemma OMA.aux_mono {D n : ℕ} (M : Fin n → Matrix (Fin D) (Fin D) ℂ) {N N' : ℕ} (h : N ≤ N') :
    span_upto M N ≤ span_upto M N' := by
  apply Submodule.span_mono
  rintro P ⟨l, h1, h2, h3⟩
  exact ⟨l, h1, by omega, h3⟩

lemma OMA.aux_mul {D n : ℕ} (M : Fin n → Matrix (Fin D) (Fin D) ℂ) (N : ℕ) (i : Fin n)
    (P : Matrix (Fin D) (Fin D) ℂ) (hP : P ∈ span_upto M N) : M i * P ∈ span_upto M (N+1) := by
  have : (span_upto M N).map (LinearMap.mulLeft ℂ (M i)) ≤ span_upto M (N+1) := by
    unfold span_upto
    rw [Submodule.map_span_le]
    rintro Q ⟨l, h1, h2, h3⟩
    apply Submodule.subset_span
    refine ⟨i :: l, by simp, by simp; omega, ?_⟩
    simp [h3]
  exact this (Submodule.mem_map_of_mem hP)

lemma OMA.aux_stab {D n : ℕ} (M : Fin n → Matrix (Fin D) (Fin D) ℂ) (N : ℕ)
    (h : span_upto M N = span_upto M (N+1)) :
    ∀ k, ∀ l : List (Fin n), l.length = k → 1 ≤ k → (l.map M).prod ∈ span_upto M N := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro l hl hk
    by_cases hkN : k ≤ N + 1
    · have : (l.map M).prod ∈ span_upto M (N+1) :=
        Submodule.subset_span ⟨l, by omega, by omega, rfl⟩
      rwa [← h] at this
    · cases l with
      | nil => simp at hl; omega
      | cons i t =>
        simp only [List.length_cons] at hl
        have := ih (k-1) (by omega) t (by omega) (by omega)
        rw [List.map_cons, List.prod_cons]
        have h2 := OMA.aux_mul M N i _ this
        rwa [← h] at h2

theorem OMA.solution : type_of% @OMA.S_mo_138353.main := by
  intro D n M l hl
  have hex : ∃ N, N ≤ D^2 ∧ span_upto M N = span_upto M (N+1) := by
    by_contra hne
    push_neg at hne
    have hlt : ∀ N, N ≤ D^2+1 → N ≤ Module.finrank ℂ (span_upto M N) := by
      intro N
      induction N with
      | zero => intro _; simp
      | succ N ih =>
        intro hN
        show N + 1 ≤ Module.finrank ℂ (span_upto M (N+1))
        have hlt := lt_of_le_of_ne (OMA.aux_mono M (by omega : N ≤ N + 1)) (hne N (by omega))
        have h3 := Submodule.finrank_lt_finrank_of_lt hlt
        have := ih (by omega)
        omega
    have h1 := hlt (D^2+1) le_rfl
    have h2 := Submodule.finrank_le (span_upto M (D^2+1))
    rw [Module.finrank_matrix] at h2
    simp at h2
    nlinarith [h1, h2]
  obtain ⟨N, hN, h⟩ := hex
  exact OMA.aux_mono M hN (OMA.aux_stab M N h l.length l rfl hl)
