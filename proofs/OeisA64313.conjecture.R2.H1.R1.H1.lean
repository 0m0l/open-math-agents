import OMAReductions.R_OeisA64313_conjecture_R2_H1_R1

/-! The determinant of a small lower approximant has just 28 possible values.
Seven cases fail modulo 3, 4, 11, 13, 17 or 359. The remaining upper endpoint bounds n by 32. -/

namespace OMA.R_OeisA64313_conjecture_R2_H1_R1

/-- Since 377·113 − 30·1420 = 1, each small determinant fixes q modulo 1420. -/
theorem denominator_sieve {q : ℕ} {a k : ℤ} (hq : 0 < q) (hq' : q ≤ 1420)
    (hk : k = 113*(q : ℤ)-1420*a) (h0 : 0 ≤ k) (h28 : k < 28) (hprod : (q : ℤ)*k < 1420) :
    (q = 63 ∧ a = 5) ∨ (q = 88 ∧ a = 7) ∨ (q = 176 ∧ a = 14) ∨
    (q = 377 ∧ a = 30) ∨ (q = 1420 ∧ a = 113) := by
  by_cases h : q = 1420
  · subst q; norm_num at hk; omega
  have hm : (q : ℤ) ≡ 377*k [ZMOD 1420] :=
    Int.modEq_iff_add_fac.mpr ⟨30*(q : ℤ)-377*a, by rw [hk]; ring⟩
  have eqn := hm.eq
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at eqn
  let j : Fin 28 := ⟨k.toNat, by omega⟩
  have kj : (j.val : ℤ) = k := Int.toNat_of_nonneg h0
  have table : ∀ i : Fin 28, let r := (377*(i.val : ℤ))%1420
      r*(i.val : ℤ) < 1420 → r = 0 ∨ r = 63 ∨ r = 88 ∨ r = 176 ∨ r = 377 := by decide
  have cases' := table j
  dsimp only at cases'
  rw [kj, ← eqn] at cases'
  rcases cases' hprod with hh | hh | hh | hh | hh <;> omega

/-- Reduce a square obstruction to a complete residue system of any divisor. -/
theorem square_obstruction {n q p : ℕ} {a w : ℤ} (hp : 0 < p) (hd : (p : ℤ) ∣ q)
    (cert : ∀ r : Fin p, ¬ w ≡ a*(r.val : ℤ)^2 [ZMOD p]) : ¬ w ≡ a*(n : ℤ)^2 [ZMOD q] := by
  intro h
  let r : Fin p := ⟨n%p, Nat.mod_lt n hp⟩
  have hr : (r.val : ℤ) ≡ (n : ℤ) [ZMOD p] := by
    simpa [r] using Int.mod_modEq (n : ℤ) (p : ℤ)
  exact cert r ((h.of_dvd hd).trans ((hr.symm.pow 2).mul_left a))

/-- At q = 1420 the upper endpoint forces n into a bounded interval. -/
theorem last_small (n : ℕ) (upper : 1000*(n : ℤ)^2*(48*113*372-1420^2) < 181*1420*(48*113)) :
    ¬ (372 : ℤ) ≡ 113*(n : ℤ)^2 [ZMOD 1420] := by
  norm_num at upper
  have hn : n < 33 := by
    by_contra! h
    have hn' : (33 : ℤ) ≤ n := by exact_mod_cast h
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') (by positivity : 0 ≤ (n : ℤ)+33)]
  exact (show ∀ r : Fin 33, ¬ (372 : ℤ) ≡ 113*(r.val : ℤ)^2 [ZMOD 1420] by decide) ⟨n,hn⟩

private theorem nonresidue359 (r : Fin 359) : ¬ (81862 : ℤ) ≡ 24883*(r.val : ℤ)^2 [ZMOD 359] := by
  have blocks : ∀ i j : Fin 19, ¬ (81862 : ℤ) ≡ 24883*(19*(i.val : ℤ)+j.val)^2 [ZMOD 359] := by decide
  let i : Fin 19 := ⟨r.val/19, by omega⟩
  let j : Fin 19 := ⟨r.val%19, Nat.mod_lt _ (by decide)⟩
  have split : (r.val : ℤ) = 19*(i.val : ℤ)+j.val := by dsimp [i,j]; omega
  rw [split]
  exact blocks i j

end OMA.R_OeisA64313_conjecture_R2_H1_R1

open OMA.R_OeisA64313_conjecture_R2_H1_R1 in
theorem OMA.solution : OMA.R_OeisA64313_conjecture_R2_H1_R1.H1 := by
  intro n q a w hq
  dsimp only
  intro pairs lo hi upper
  rcases pairs with ⟨sq,k0,k28,prod⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals try (rcases denominator_sieve hq sq rfl k0 k28 prod with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  all_goals norm_num at lo hi
  · obtain rfl : w = 16 := by omega
    exact square_obstruction (p := 3) (by decide) (by decide) (by decide)
  · obtain rfl : w = 23 := by omega
    exact square_obstruction (p := 11) (by decide) (by decide) (by decide)
  · obtain rfl : w = 46 := by omega
    exact square_obstruction (p := 11) (by decide) (by decide) (by decide)
  · obtain rfl : w = 99 := by omega
    exact square_obstruction (p := 13) (by decide) (by decide) (by decide)
  · obtain rfl : w = 372 := by omega
    exact last_small n upper
  · obtain rfl : w = 27411 := by omega
    exact square_obstruction (p := 17) (by decide) (by decide) (by decide)
  · obtain rfl : w = 81862 := by omega
    exact square_obstruction (p := 359) (by decide) (by decide) nonresidue359
  · obtain rfl : w = 5675131 := by omega
    exact square_obstruction (p := 4) (by decide) (by decide) (by decide)
