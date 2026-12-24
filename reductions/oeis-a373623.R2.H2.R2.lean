import OMAReductions.R_oeis_a373623_R2

-- Reduction oeis-a373623.R2.H2.R2 of step oeis-a373623.R2.H2
-- Credit: @TheBeems

/-!
An even term after an odd term starts an even block. The first hypothesis bounds its
position, and the second bounds a possible even successor. The third asks for a smaller
unused odd candidate whenever an unused even candidate lies within these bounds at the
chosen doubled prime power. Greedy selection then rules out an even successor.
-/

namespace OMA.R_oeis_a373623_R2_H2_R2

open OMA.S_oeis_a373623
open OMA.R_oeis_a373623_R2 (a_tail selected tstep)

/-- The position of an even block start is confined to a window around its value. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
    let e := (terms (k + 1)).headD 0
    let n : ℕ := k + 4
    let logE := Real.log (e : ℝ)
    Odd ((terms k).headD 0) → Even e →
    (n : ℝ) * logE ≤ (e : ℝ) * logE + C * (e : ℝ) ∧
    (e : ℝ) * logE ≤ (n : ℝ) * logE + C * (e : ℝ) * (1 + Real.log logE)

/-- An even successor satisfies a local bound, with a second bound for a large prime target. -/
def H2 : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ k : ℕ,
    let u := (terms k).headD 0
    let e := (terms (k + 1)).headD 0
    let z := (terms (k + 2)).headD 0
    let logE := Real.log (e : ℝ)
    Odd u → Even e → Even z →
    ((z : ℝ) * logE ≤ (e : ℝ) * logE + D * (e : ℝ) ∨
      (Nat.Prime u ∧ 2 * e < u ^ 2 ∧
        3 * (z : ℝ) * logE ≤ 4 * (e : ℝ) * logE + D * (e : ℝ)))

/-- At arbitrarily large doubled powers, each eligible even candidate in the bounds
has a smaller unused odd competitor. -/
def H3 : Prop :=
  ∀ C D : ℝ, 0 < C → 0 < D → ∀ p : ℕ, Nat.Prime p → Odd p → ∀ B : ℕ,
    ∃ j : ℕ, 0 < j ∧ B < 2 * p ^ j ∧
      let e := 2 * p ^ j
      let logE := Real.log (e : ℝ)
      ∀ k : ℕ,
        let u := (terms k).headD 0
        let n : ℕ := k + 4
        Odd u → (terms (k + 1)).headD 0 = e →
        (n : ℝ) * logE ≤ (e : ℝ) * logE + C * (e : ℝ) →
        (e : ℝ) * logE ≤ (n : ℝ) * logE + C * (e : ℝ) * (1 + Real.log logE) →
        ∀ z : ℕ, 0 < z → Even z → z ∉ e :: terms k → 1 < z.gcd u →
          ((z : ℝ) * logE ≤ (e : ℝ) * logE + D * (e : ℝ) ∨
            (Nat.Prime u ∧ 2 * e < u ^ 2 ∧
              3 * (z : ℝ) * logE ≤ 4 * (e : ℝ) * logE + D * (e : ℝ))) →
          ∃ y : ℕ, 0 < y ∧ y < z ∧ Odd y ∧ y ∉ e :: terms k ∧ 1 < y.gcd u

theorem main : H1 → H2 → H3 → OMA.R_oeis_a373623_R2.H2 := by
  intro h1 h2 h3 p hp hPod B
  obtain ⟨C, hCpos, hC⟩ := h1
  obtain ⟨D, hDpos, hD⟩ := h2
  obtain ⟨j, hj, hjbig, hsieve⟩ := h3 C D hCpos hDpos p hp hPod (B + 3)
  refine ⟨j, hj, by omega, ?_⟩
  intro n _ hnval
  have hn : 4 ≤ n := by
    by_contra hsmall
    have hseed : a n = n := by simp [a, show n ≤ 3 by omega]
    omega
  let k := n - 4
  have hidx : n = (k + 1) + 3 := by
    dsimp [k]
    omega
  have he : (terms (k + 1)).headD 0 = 2 * p ^ j := by
    rw [← a_tail (k + 1), ← hidx, hnval]
  have hprev : a (n - 1) = (terms k).headD 0 := by
    rw [show n - 1 = k + 3 by omega, a_tail]
  have hnext : a (n + 1) = (terms (k + 2)).headD 0 := by
    rw [show n + 1 = (k + 2) + 3 by omega, a_tail]
  rw [hprev, hnext]
  rcases Nat.even_or_odd ((terms k).headD 0) with huEven | huOdd
  · exact Or.inl huEven
  rcases Nat.even_or_odd ((terms (k + 2)).headD 0) with hzEven | hzOdd
  · exfalso
    have heEven : Even ((terms (k + 1)).headD 0) := by
      rw [he]
      exact even_iff_two_dvd.mpr (dvd_mul_right 2 (p ^ j))
    have htarget : target (terms (k + 1)) = (terms k).headD 0 := by
      have hparity : ((terms (k + 1)).headD 0) % 2 ≠ ((terms k).headD 0) % 2 := by
        intro hEq
        exact Nat.zero_ne_one ((Nat.even_iff.mp heEven).symm.trans
          (hEq.trans (Nat.odd_iff.mp huOdd)))
      rw [tstep k, if_neg hparity]
    have hterms : terms (k + 1) = (2 * p ^ j) :: terms k := by
      calc
        terms (k + 1) = (terms (k + 1)).headD 0 :: terms k := rfl
        _ = _ := congrArg (fun x => x :: terms k) he
    have hLeast : IsLeast {x : ℕ | 0 < x ∧ x ∉ (2 * p ^ j) :: terms k ∧
        1 < x.gcd ((terms k).headD 0)} ((terms (k + 2)).headD 0) := by
      have h := selected (k + 1)
      rw [htarget, hterms] at h
      exact h
    have hwindow := hC k huOdd heEven
    have hbound := hD k huOdd heEven hzEven
    simp only [he] at hwindow hbound
    obtain ⟨y, hypos, hylt, _hyOdd, hyUnused, hygcd⟩ :=
      hsieve k huOdd he hwindow.1 hwindow.2 _ hLeast.1.1 hzEven hLeast.1.2.1
        hLeast.1.2.2 hbound
    have hle : (terms (k + 2)).headD 0 ≤ y := hLeast.2 ⟨hypos, hyUnused, hygcd⟩
    exact (not_lt_of_ge hle) hylt
  · exact Or.inr hzOdd

end OMA.R_oeis_a373623_R2_H2_R2
