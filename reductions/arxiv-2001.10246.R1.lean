import OMAStatements.S_arxiv_2001_10246
import Mathlib

/-!
# Reduction of arxiv-2001.10246: prefix growth, H₁/H₂ Hankel obstructions, and ±1 / 0-1 split

Proves that `(iter σ c k).length ≥ k + 1` and `(iter σ c k)[0] = c`, eliminates `c = false`
for `Apwenian01` (via `H₁ = 0`) and `u 0 = u 2` for `ApwenianPM` (via `H₂ = 0`), and
splits `OMA.S_arxiv_2001_10246.main` into `¬ ApwenianPM` (`H1`) and `¬ Apwenian01` (`H2`).
-/

namespace OMA.R_arxiv_2001_10246_R1

open OMA.S_arxiv_2001_10246

private lemma flatMap_length_ge {α : Type*} (σ : α → List α) (hnon : ∀ x, σ x ≠ []) :
    ∀ l : List α, l.length ≤ (l.flatMap σ).length
  | [] => by simp
  | x :: xs => by
    have hx : 1 ≤ (σ x).length := List.length_pos_of_ne_nil (hnon x)
    have hxs := flatMap_length_ge σ hnon xs
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

private lemma iter_head (σ : Bool → List Bool) (c : Bool) (hhead : (σ c).head? = some c) :
    ∀ k : ℕ, (iter σ c k).head? = some c
  | 0 => rfl
  | k + 1 => by
    have hk := iter_head σ c hhead k
    obtain ⟨xs, hxs⟩ : ∃ xs, iter σ c k = c :: xs := by
      cases h : iter σ c k with
      | nil => rw [h] at hk; simp at hk
      | cons a tl =>
        rw [h] at hk; simp only [List.head?_cons, Option.some.injEq] at hk
        exact ⟨tl, by rw [hk]⟩
    simp only [iter, hxs, List.flatMap_cons]
    obtain ⟨ys, hys⟩ : ∃ ys, σ c = c :: ys := by
      cases h : σ c with
      | nil => rw [h] at hhead; simp at hhead
      | cons a tl =>
        rw [h] at hhead; simp only [List.head?_cons, Option.some.injEq] at hhead
        exact ⟨tl, by rw [hhead]⟩
    simp [hys]

private lemma iter_length_ge (σ : Bool → List Bool) (c : Bool)
    (hnon : ∀ x, σ x ≠ []) (hhead : (σ c).head? = some c) (h2 : 2 ≤ (σ c).length) :
    ∀ k : ℕ, k + 1 ≤ (iter σ c k).length
  | 0 => by simp [iter]
  | k + 1 => by
    have hk := iter_length_ge σ c hnon hhead h2 k
    have hh := iter_head σ c hhead k
    obtain ⟨xs, hxs⟩ : ∃ xs, iter σ c k = c :: xs := by
      cases h : iter σ c k with
      | nil => rw [h] at hh; simp at hh
      | cons a tl =>
        rw [h] at hh; simp only [List.head?_cons, Option.some.injEq] at hh
        exact ⟨tl, by rw [hh]⟩
    have hxs_len : k ≤ xs.length := by
      rw [hxs, List.length_cons] at hk
      omega
    have hfm := flatMap_length_ge σ hnon xs
    simp only [iter, hxs, List.flatMap_cons, List.length_append]
    omega

private lemma u_zero_eq (σ : Bool → List Bool) (c : Bool) (u : ℕ → Bool)
    (hu : ∀ k n (h : n < (iter σ c k).length), u n = (iter σ c k)[n]) :
    u 0 = c := by
  have h0 : 0 < (iter σ c 0).length := by simp [iter]
  have hu0 := hu 0 0 h0
  simpa [iter] using hu0

private lemma hankel_one (a : ℕ → ℤ) : hankel a 1 = a 0 := by
  simp [hankel]

private lemma hankel_two (a : ℕ → ℤ) : hankel a 2 = a 0 * a 2 - a 1 * a 1 := by
  simp [hankel, Matrix.det_fin_two]

private lemma not_apwenian01_of_false (u : ℕ → Bool) (hu0 : u 0 = false) :
    ¬ Apwenian01 (fun n => if u n then 1 else 0) := by
  intro h
  have h1 := h 1 (le_refl 1)
  rw [hankel_one] at h1
  simp [hu0] at h1

private lemma not_apwenianPM_of_eq (u : ℕ → Bool) (hu02 : u 0 = u 2) :
    ¬ ApwenianPM (fun n => if u n then 1 else -1) := by
  intro h
  have h2 := (h 2 (by omega)).2
  rw [hankel_two] at h2
  have hsq : ∀ b : Bool, (if b then (1 : ℤ) else -1) * (if b then 1 else -1) = 1 := by
    intro b; cases b <;> norm_num
  have h02 : (if u 0 then (1 : ℤ) else -1) * (if u 2 then 1 else -1) = 1 := by
    rw [hu02]; exact hsq (u 2)
  rw [h02, hsq (u 1)] at h2
  norm_num at h2

def H1 : Prop :=
  ∀ (σ : Bool → List Bool) (c : Bool) (u : ℕ → Bool),
    (∀ x, σ x ≠ []) →
    (∃ x y, (σ x).length ≠ (σ y).length) →
    (σ c).head? = some c →
    2 ≤ (σ c).length →
    (∀ k n (h : n < (iter σ c k).length), u n = (iter σ c k)[n]) →
    u 0 ≠ u 2 →
    ¬ ApwenianPM (fun n => if u n then 1 else -1)

def H2 : Prop :=
  ∀ (σ : Bool → List Bool) (u : ℕ → Bool),
    (∀ x, σ x ≠ []) →
    (∃ x y, (σ x).length ≠ (σ y).length) →
    (σ true).head? = some true →
    2 ≤ (σ true).length →
    (∀ k n (h : n < (iter σ true k).length), u n = (iter σ true k)[n]) →
    ¬ Apwenian01 (fun n => if u n then 1 else 0)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2001_10246.main := by
  intro h1 h2 σ c u hnon hdiff hhead h2len hu
  constructor
  · by_cases h02 : u 0 = u 2
    · exact not_apwenianPM_of_eq u h02
    · exact h1 σ c u hnon hdiff hhead h2len hu h02
  · cases hc : c
    · have hu0 : u 0 = false := (u_zero_eq σ c u hu).trans hc
      exact not_apwenian01_of_false u hu0
    · subst hc
      exact h2 σ u hnon hdiff hhead h2len hu

end OMA.R_arxiv_2001_10246_R1
