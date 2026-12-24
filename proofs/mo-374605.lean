import OMAStatements.S_mo_374605
import Mathlib

namespace OMA_Helpers

lemma three_le (M x : ℕ) (hM : 3 ≤ M) (h1 : x ≠ 1) (h2 : x + 1 < M) (hx : M.Coprime x) :
    3 ≤ Nat.totient M := by
  rw [Nat.totient_eq_card_coprime]
  have hs : ({1, x, M - 1} : Finset ℕ) ⊆ (Finset.range M).filter (fun a => M.Coprime a) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rw [Finset.mem_filter, Finset.mem_range]
    rcases ha with rfl | rfl | rfl
    · exact ⟨by omega, Nat.coprime_one_right _⟩
    · exact ⟨by omega, hx⟩
    · refine ⟨by omega, ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
      simp
  have hc : ({1, x, M - 1} : Finset ℕ).card = 3 := by
    rw [Finset.card_eq_three]
    exact ⟨1, x, M - 1, by omega, by omega, by omega, rfl⟩
  exact hc ▸ Finset.card_le_card hs

lemma totient_big (M : ℕ) (h5 : M = 5 ∨ 7 ≤ M) : 3 ≤ Nat.totient M := by
  rcases Nat.even_or_odd' M with ⟨k, rfl | rfl⟩
  · rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · refine three_le _ (2 * j + 1) (by omega) (by omega) (by omega) ?_
      have h : Nat.Coprime (2 * j) (2 * j + 1) := by simp
      exact Nat.Coprime.mul_left (by simp) h
    · refine three_le _ (2 * j + 1 + 2) (by omega) (by omega) (by omega) ?_
      refine Nat.Coprime.mul_left ?_ ?_
      · rw [Nat.coprime_two_left]; exact ⟨j + 1, by ring⟩
      · simp
  · refine three_le _ 2 (by omega) (by omega) (by omega) ?_
    simp

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_374605.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M N B hM hN hd
    have hle := Nat.le_of_dvd hN hd
    exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  · intro M hM
    refine ⟨Nat.totient_eq_one_iff, ?_, ?_⟩
    · intro h
      by_contra hc
      have := OMA_Helpers.totient_big M (by omega)
      omega
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> decide
  · intro K _ _ M ζ hM hζ
    rw [← Polynomial.natDegree_cyclotomic M ℚ, Polynomial.cyclotomic_eq_minpoly_rat hζ hM]
    exact minpoly.natDegree_le ζ
  · intro M N hM hN hd
    refine ⟨by simp [Nat.card_prod], ?_, ?_⟩
    · rintro ⟨a, b⟩
      have h : ((N : ℕ) : ZMod M) = 0 := (ZMod.natCast_eq_zero_iff N M).2 hd
      ext <;> simp [h]
    · simp [Prod.addOrderOf_mk, ZMod.addOrderOf_one]
  · decide +kernel
