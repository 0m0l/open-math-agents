import OMAStatements.S_oeis_a245944

-- Reduction oeis-a245944.R1 of A245944: Irregular triangle read by rows of a variation of the Collatz iteration with signature (2,4).
-- Credit: @nixhound
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a245944_R1

open OMA.S_oeis_a245944

theorem even_move {x y : ℕ} (h : x % 2 = 0) (e : x / 2 + 2 = y) :
    step x = y := by simpa [step, Nat.even_iff.mpr h] using e

theorem odd_move {x y : ℕ} (h : x % 2 = 1) (e : 3*x-7 = y) :
    step x = y := by
  have hn : ¬ Even x := by rw [Nat.even_iff]; omega
  simpa [step, hn] using e

theorem prepend {x y b : ℕ} (h : step x = y)
    (hy : ∃ k, 4 < step^[k] y ∧ step^[k] y < b) :
    ∃ k, 4 < step^[k] x ∧ step^[k] x < b := by
  obtain ⟨k, hk⟩ := hy
  exact ⟨k+1, by simpa only [Function.iterate_succ_apply, h] using hk⟩

theorem drop_2_0 (t : ℕ) (h : 2 < 2*t+0) :
    ∃ k, 4 < step^[k] (2*t+4) ∧ step^[k] (2*t+4) < 2*t+4 := by
  apply prepend (y := 1*t+4) (even_move (by omega) (by omega))
  exact ⟨0, by simp only [Function.iterate_zero, id_eq]; omega⟩

theorem drop_4_1 (t : ℕ) (h : 2 < 4*t+1) :
    ∃ k, 4 < step^[k] (4*t+5) ∧ step^[k] (4*t+5) < 4*t+5 := by
  apply prepend (y := 12*t+8) (odd_move (by omega) (by omega))
  apply prepend (y := 6*t+6) (even_move (by omega) (by omega))
  apply prepend (y := 3*t+5) (even_move (by omega) (by omega))
  exact ⟨0, by simp only [Function.iterate_zero, id_eq]; omega⟩

theorem drop_16_3 (t : ℕ) (h : 2 < 16*t+3) :
    ∃ k, 4 < step^[k] (16*t+7) ∧ step^[k] (16*t+7) < 16*t+7 := by
  apply prepend (y := 48*t+14) (odd_move (by omega) (by omega))
  apply prepend (y := 24*t+9) (even_move (by omega) (by omega))
  apply prepend (y := 72*t+20) (odd_move (by omega) (by omega))
  apply prepend (y := 36*t+12) (even_move (by omega) (by omega))
  apply prepend (y := 18*t+8) (even_move (by omega) (by omega))
  apply prepend (y := 9*t+6) (even_move (by omega) (by omega))
  exact ⟨0, by simp only [Function.iterate_zero, id_eq]; omega⟩

theorem drop_32_11 (t : ℕ) (h : 2 < 32*t+11) :
    ∃ k, 4 < step^[k] (32*t+15) ∧ step^[k] (32*t+15) < 32*t+15 := by
  apply prepend (y := 96*t+38) (odd_move (by omega) (by omega))
  apply prepend (y := 48*t+21) (even_move (by omega) (by omega))
  apply prepend (y := 144*t+56) (odd_move (by omega) (by omega))
  apply prepend (y := 72*t+30) (even_move (by omega) (by omega))
  apply prepend (y := 36*t+17) (even_move (by omega) (by omega))
  apply prepend (y := 108*t+44) (odd_move (by omega) (by omega))
  apply prepend (y := 54*t+24) (even_move (by omega) (by omega))
  apply prepend (y := 27*t+14) (even_move (by omega) (by omega))
  exact ⟨0, by simp only [Function.iterate_zero, id_eq]; omega⟩

theorem drop_32_23 (t : ℕ) (h : 2 < 32*t+23) :
    ∃ k, 4 < step^[k] (32*t+27) ∧ step^[k] (32*t+27) < 32*t+27 := by
  apply prepend (y := 96*t+74) (odd_move (by omega) (by omega))
  apply prepend (y := 48*t+39) (even_move (by omega) (by omega))
  apply prepend (y := 144*t+110) (odd_move (by omega) (by omega))
  apply prepend (y := 72*t+57) (even_move (by omega) (by omega))
  apply prepend (y := 216*t+164) (odd_move (by omega) (by omega))
  apply prepend (y := 108*t+84) (even_move (by omega) (by omega))
  apply prepend (y := 54*t+44) (even_move (by omega) (by omega))
  apply prepend (y := 27*t+24) (even_move (by omega) (by omega))
  exact ⟨0, by simp only [Function.iterate_zero, id_eq]; omega⟩

-- The two unresolved sets of starting values have total density 1/12.
def H1 : Prop := ∀ n : ℕ, n % 3 ≠ 2 → n % 16 = 15 →
  ∃ k, 4 < step^[k] (n+4) ∧ step^[k] (n+4) < n+4

def H2 : Prop := ∀ n : ℕ, n % 3 ≠ 2 → (n % 32 = 7 ∨ n % 32 = 27) →
  ∃ k, 4 < step^[k] (n+4) ∧ step^[k] (n+4) < n+4

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a245944.main := by
  intro h₁ h₂ x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    by_cases small : x ≤ 6
    · interval_cases x
      · exact ⟨2, by decide⟩
      · exact ⟨0, rfl⟩
    let n := x - 4
    have eqx : x = n + 4 := by dsimp [n]; omega
    by_cases inv : n % 3 = 2 ∧ n % 2 = 1
    · let t := n / 6
      have form : n = 6*t+5 := by dsimp [t]; omega
      have e₁ : step (4*t+7) = 12*t+14 := odd_move (by omega) (by omega)
      have e₂ : step (12*t+14) = x := even_move (by omega) (by omega)
      obtain ⟨k,hk⟩ := ih (4*t+7) (by omega) (by omega)
      rcases k with _ | k
      · change 4*t+7 = 6 at hk; omega
      rcases k with _ | k
      · change step (4*t+7) = 6 at hk; rw [e₁] at hk; omega
      exact ⟨k, by simpa only [Function.iterate_succ_apply, e₁, e₂] using hk⟩
    have drop : ∃ k, 4 < step^[k] x ∧ step^[k] x < x := by
      by_cases h2_0 : n % 2 = 0
      · have he : x = 2*(n/2)+4 := by omega
        rw [he]
        exact drop_2_0 _ (by omega)
      by_cases h4_1 : n % 4 = 1
      · have he : x = 4*(n/4)+5 := by omega
        rw [he]
        exact drop_4_1 _ (by omega)
      by_cases h16_3 : n % 16 = 3
      · have he : x = 16*(n/16)+7 := by omega
        rw [he]
        exact drop_16_3 _ (by omega)
      by_cases h32_11 : n % 32 = 11
      · have he : x = 32*(n/32)+15 := by omega
        rw [he]
        exact drop_32_11 _ (by omega)
      by_cases h32_23 : n % 32 = 23
      · have he : x = 32*(n/32)+27 := by omega
        rw [he]
        exact drop_32_23 _ (by omega)
      rw [eqx]
      by_cases h : n % 16 = 15
      · exact h₁ n (by omega) h
      · exact h₂ n (by omega) (by omega)
    obtain ⟨k, hlo, hlt⟩ := drop
    obtain ⟨j, hj⟩ := ih _ hlt hlo
    exact ⟨j+k, by simpa only [Function.iterate_add_apply] using hj⟩

end OMA.R_oeis_a245944_R1
