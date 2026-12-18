import OMAReductions.R_oeis_a266003_R1
import Mathlib

-- Step oeis-a266003.R1.H1: for p at least 5, Cauchy-Davenport on the sets of squares, cubes and fourth powers gives a solution and a nonzero partial derivative is inverted; p = 2 and p = 3 use explicit witnesses
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_oeis_a266003_R1.H1 := by
  show ∀ p : ℕ, p.Prime → ∀ m : ZMod p, ∃ x y z u v w : ZMod p, x^4 - y^3 + z^2 = m ∧ 4*x^3*u - 3*y^2*v + 2*z*w = 1
  intro p hp
  by_cases h5 : p < 5
  · have h23 : p = 2 ∨ p = 3 := by
      have h2 := hp.two_le
      have h4 : p ≠ 4 := by
        rintro rfl
        exact absurd hp (by norm_num)
      omega
    rcases h23 with rfl | rfl
    · intro m
      have hm : ∀ m : ZMod 2, m = 0 ∨ m = 1 := by decide
      rcases hm m with rfl | rfl
      · exact ⟨1, 1, 0, 0, 1, 0, by decide⟩
      · exact ⟨0, 1, 0, 0, 1, 0, by decide⟩
    · intro m
      have hm : ∀ m : ZMod 3, m = 0 ∨ m = 1 ∨ m = 2 := by decide
      rcases hm m with rfl | rfl | rfl
      · exact ⟨1, 1, 0, 1, 0, 0, by decide⟩
      · exact ⟨1, 0, 0, 1, 0, 0, by decide⟩
      · exact ⟨1, 0, 1, 1, 0, 0, by decide⟩
  · intro m
    haveI : Fact p.Prime := ⟨hp⟩
    have hp5 : 5 ≤ p := by omega
    have hne : ∀ k : ℕ, 0 < k → k < 5 → ((k : ℕ) : ZMod p) ≠ 0 := by
      intro k hk0 hk5 h
      rw [ZMod.natCast_eq_zero_iff] at h
      have hle := Nat.le_of_dvd hk0 h
      omega
    have h2 : (2 : ZMod p) ≠ 0 := by
      have h := hne 2 (by norm_num) (by norm_num)
      exact_mod_cast h
    have h3 : (3 : ZMod p) ≠ 0 := by
      have h := hne 3 (by norm_num) (by norm_num)
      exact_mod_cast h
    have h4 : (4 : ZMod p) ≠ 0 := by
      have h := hne 4 (by norm_num) (by norm_num)
      exact_mod_cast h
    -- existence of a solution of the equation, by Cauchy-Davenport
    have hsol : ∃ x y z : ZMod p, x^4 - y^3 + z^2 = m := by
      have key : ∀ q a b c : ℕ, 5 ≤ q → q % 2 = 1 → q ≤ 2 * a → q ≤ 3 * b → q ≤ 4 * c →
          q + 2 ≤ a + b + c := by
        intro q a b c hq5 hodd ha hb hc
        by_cases hq : 24 ≤ q
        · omega
        · interval_cases q <;> omega
      have himg : ∀ k : ℕ, 0 < k → ∃ S : Finset (ZMod p), S.Nonempty ∧ p ≤ k * S.card ∧
          ∀ s ∈ S, ∃ t : ZMod p, t^k = s := by
        intro k hk
        refine ⟨Finset.image (fun t : ZMod p => t^k) Finset.univ,
          Finset.univ_nonempty.image _, ?_, ?_⟩
        · have h1 : (Finset.univ : Finset (ZMod p)).card ≤
              k * (Finset.image (fun t : ZMod p => t^k) Finset.univ).card := by
            apply Finset.card_le_mul_card_image
            intro a _
            refine le_trans (Finset.card_le_card ?_)
              (le_trans (Multiset.toFinset_card_le (Polynomial.nthRoots k a))
                (Polynomial.card_nthRoots k a))
            intro t ht
            rw [Finset.mem_filter] at ht
            rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hk]
            exact ht.2
          rw [Finset.card_univ, ZMod.card] at h1
          exact h1
        · intro s hs
          rw [Finset.mem_image] at hs
          obtain ⟨t, _, ht⟩ := hs
          exact ⟨t, ht⟩
      obtain ⟨A, hAne, hAc, hA⟩ := himg 2 (by norm_num)
      obtain ⟨B, hBne, hBc, hB⟩ := himg 3 (by norm_num)
      obtain ⟨C, hCne, hCc, hC⟩ := himg 4 (by norm_num)
      have hcd1 : min p (A.card + B.card - 1) ≤
          (Finset.image₂ (fun a b : ZMod p => a + b) A B).card :=
        ZMod.cauchy_davenport hp hAne hBne
      have hABne : (Finset.image₂ (fun a b : ZMod p => a + b) A B).Nonempty :=
        Finset.Nonempty.image₂ hAne hBne
      have hcd2 : min p ((Finset.image₂ (fun a b : ZMod p => a + b) A B).card + C.card - 1) ≤
          (Finset.image₂ (fun a b : ZMod p => a + b)
            (Finset.image₂ (fun a b : ZMod p => a + b) A B) C).card :=
        ZMod.cauchy_davenport hp hABne hCne
      have hodd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with h | h
        · omega
        · exact h
      have hsum := key p A.card B.card C.card hp5 hodd hAc hBc hCc
      have hCpos : 0 < C.card := Finset.card_pos.mpr hCne
      have hbig : p ≤ (Finset.image₂ (fun a b : ZMod p => a + b)
            (Finset.image₂ (fun a b : ZMod p => a + b) A B) C).card := by
        rcases min_le_iff.mp hcd1 with h1 | h1
        · rcases min_le_iff.mp hcd2 with h2 | h2
          · exact h2
          · omega
        · rcases min_le_iff.mp hcd2 with h2 | h2
          · exact h2
          · omega
      have huniv : Finset.image₂ (fun a b : ZMod p => a + b)
            (Finset.image₂ (fun a b : ZMod p => a + b) A B) C = Finset.univ := by
        apply Finset.eq_univ_of_card
        have hle := Finset.card_le_univ (Finset.image₂ (fun a b : ZMod p => a + b)
            (Finset.image₂ (fun a b : ZMod p => a + b) A B) C)
        rw [ZMod.card] at hle ⊢
        omega
      have hm : m ∈ Finset.image₂ (fun a b : ZMod p => a + b)
            (Finset.image₂ (fun a b : ZMod p => a + b) A B) C := by
        rw [huniv]
        exact Finset.mem_univ m
      rw [Finset.mem_image₂] at hm
      obtain ⟨ab, hab, c, hc, habc⟩ := hm
      rw [Finset.mem_image₂] at hab
      obtain ⟨a, ha, b, hb, hab'⟩ := hab
      have habc2 : ab + c = m := habc
      have hab2 : a + b = ab := hab'
      obtain ⟨z, hz⟩ := hA a ha
      obtain ⟨y, hy⟩ := hB b hb
      obtain ⟨x, hx⟩ := hC c hc
      refine ⟨x, -y, z, ?_⟩
      linear_combination hx + hy + hz + hab2 + habc2
    obtain ⟨x, y, z, hxyz⟩ := hsol
    by_cases hz : z = 0
    · by_cases hy : y = 0
      · by_cases hx : x = 0
        · have h4' : (4 : ZMod p) * 4⁻¹ = 1 := mul_inv_cancel₀ h4
          have hm0 : m = 0 := by
            rw [← hxyz, hx, hy, hz]
            ring
          refine ⟨1, 1, 0, 4⁻¹, 0, 0, ?_, ?_⟩
          · rw [hm0]
            ring
          · linear_combination h4'
        · have hne4 : (4 * x^3 : ZMod p) ≠ 0 := mul_ne_zero h4 (pow_ne_zero 3 hx)
          have e : (4 * x^3 : ZMod p) * (4 * x^3)⁻¹ = 1 := mul_inv_cancel₀ hne4
          refine ⟨x, y, z, (4 * x^3)⁻¹, 0, 0, hxyz, ?_⟩
          linear_combination e
      · have hne3 : (3 * y^2 : ZMod p) ≠ 0 := mul_ne_zero h3 (pow_ne_zero 2 hy)
        have e : (3 * y^2 : ZMod p) * (3 * y^2)⁻¹ = 1 := mul_inv_cancel₀ hne3
        refine ⟨x, y, z, 0, -(3 * y^2)⁻¹, 0, hxyz, ?_⟩
        linear_combination e
    · have hne2 : (2 * z : ZMod p) ≠ 0 := mul_ne_zero h2 hz
      have e : (2 * z : ZMod p) * (2 * z)⁻¹ = 1 := mul_inv_cancel₀ hne2
      refine ⟨x, y, z, 0, 0, (2 * z)⁻¹, hxyz, ?_⟩
      linear_combination e
