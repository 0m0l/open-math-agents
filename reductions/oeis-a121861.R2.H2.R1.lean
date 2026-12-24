import OMAReductions.R_oeis_a121861_R2
import Mathlib

/-!
Credit: @Zihanbubu
In the spirit of @OriRune's prime opportunity count in R1, but with
no prime-count premise. Sift shifted partial sums up to the cube root,
then bound the first moment of the nontrivial divisor count on survivors.
-/
namespace OMA.R_oeis_a121861_R2_H2_R1

open OMA.S_oeis_a121861 Finset
open scoped Classical

/-- Large windows with more than square-root many survivors. -/
def H1 : Prop := ∀ a : ℕ → ℕ, IsGreedy a → ∀ k : ℕ, k % 4 = 0 → 0 < k →
  let f := fun n => partialSum a n + k + 1
  let S := fun N : ℕ => (Ico N (2*N)).filter
    (fun n => ∀ d : ℕ, 2 ≤ d → d^3 ≤ f n → ¬ d ∣ f n)
  ∀ L : ℕ, ∃ N ≥ L, N < (S N).card ^ 2

/-- On late windows the average number of divisors other than 1 and
the number itself is at most 9/10 on survivors. -/
def H2 : Prop := ∀ a : ℕ → ℕ, IsGreedy a → ∀ k : ℕ, k % 4 = 0 → 0 < k →
  let f := fun n => partialSum a n + k + 1
  let S := fun N : ℕ => (Ico N (2*N)).filter
    (fun n => ∀ d : ℕ, 2 ≤ d → d^3 ≤ f n → ¬ d ∣ f n)
  ∃ L : ℕ, ∀ N ≥ L,
    10 * (∑ n ∈ S N, ((Ico 2 (f n)).filter (· ∣ f n)).card) ≤ 9 * (S N).card

lemma many (f : ℕ → ℕ) (hf : ∀ n, 2 ≤ f n) (s : Finset ℕ)
    (h : 10 * (∑ n ∈ s, ((Ico 2 (f n)).filter (· ∣ f n)).card) ≤ 9 * s.card) :
    s.card ≤ 10 * (s.filter fun n => (f n).Prime).card := by
  let t := s.filter fun n => ¬ (f n).Prime
  let c := fun n => ((Ico 2 (f n)).filter (· ∣ f n)).card
  have hsum : t.card ≤ ∑ n ∈ s, c n := by
    calc
      _ = ∑ _n ∈ t, 1 := by simp
      _ ≤ ∑ n ∈ t, c n := by
        apply sum_le_sum
        intro n hn
        obtain ⟨d,hd,h2,hu⟩ := (Nat.not_prime_iff_exists_dvd_lt (hf n)).mp (mem_filter.mp hn).2
        exact card_pos.mpr ⟨d, mem_filter.mpr ⟨mem_Ico.mpr ⟨h2,hu⟩,hd⟩⟩
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have part : (s.filter fun n => (f n).Prime).card + t.card = s.card :=
    card_filter_add_card_filter_not ..
  change 10 * (∑ n ∈ s, c n) ≤ 9 * s.card at h
  omega

lemma distinct {a : ℕ → ℕ} (ha : IsGreedy a) : Function.Injective (fun n => a (n+1)) := by
  have neq (i j : ℕ) (h : i < j) : a (i+1) ≠ a (j+1) := by
    intro e
    exact (ha j).1.2.1 (mem_image.mpr ⟨i+1,mem_Icc.mpr ⟨by omega,by omega⟩,e⟩)
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · exact (neq i j h e).elim
  · exact h
  · exact (neq j i h e.symm).elim

theorem main : H1 → H2 → OMA.R_oeis_a121861_R2.H2 := by
  intro h₁ h₂ a ha k _ hk hpos
  let f := fun n => partialSum a n + k + 1
  let S := fun N : ℕ => (Ico N (2*N)).filter
    (fun n => ∀ d : ℕ, 2 ≤ d → d^3 ≤ f n → ¬ d ∣ f n)
  obtain ⟨L,hL⟩ := h₂ a ha k hk hpos
  obtain ⟨N,hN,hcard⟩ := h₁ a ha k hk hpos (max L ((10*(k+1))^2))
  have hn : L ≤ N := by omega
  let U := (S N).filter fun n => (f n).Prime
  have hprime : (S N).card ≤ 10 * U.card :=
    many f (fun n => by unfold f; omega) _ (hL N hn)
  have large : 10 * (k+1) < (S N).card := by
    by_contra! h
    have h' := Nat.pow_le_pow_left h 2
    change N < (S N).card^2 at hcard
    omega
  by_contra miss
  have sub : (U.image fun n => a (n+1)) ⊆ range (k+1) := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
    have fresh : k ∉ used a n := by
      intro hh
      obtain ⟨i,hi,e⟩ := mem_image.mp hh
      exact miss ⟨i,(mem_Icc.mp hi).1,e⟩
    have hmin := (ha n).2 k ⟨hpos,fresh,(mem_filter.mp hn).2⟩
    exact mem_range.mpr (by omega)
  have size := card_le_card sub
  rw [card_image_of_injective _ (distinct ha), card_range] at size
  omega

end OMA.R_oeis_a121861_R2_H2_R1
