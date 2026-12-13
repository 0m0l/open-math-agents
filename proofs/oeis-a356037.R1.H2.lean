import OMAReductions.R_oeis_a356037_R1
import Mathlib

/-!
H2 of the A356037 reduction: no `m < 5` has the `Enough` property, so 5 is the least.

The witness is 17. The tetrahedral values at or below it are 0, 1, 4, 10 (at `k = 0, 3, 4, 5`),
and no four of them add to 17: the best below is `10 + 4 + 1 + 1 = 16`, the next is
`10 + 4 + 4 = 18`. A sum over `Fin m` with `m <= 4` pads with zeros to a four-term sum, and 0
is a tetrahedral value, so 17 escapes every `m <= 4`.
-/

namespace OEAS356

open OMA.S_oeis_a356037

/-- `0` is a tetrahedral value, which is what makes padding a sum harmless. -/
lemma tet_zero : (0 : ℕ).choose 3 = 0 := by decide

/-- Only `k <= 5` contributes a tetrahedral value at or below the witness 17. -/
lemma choose_le_seventeen {k : ℕ} (h : k.choose 3 ≤ 17) : k ≤ 5 := by
  by_contra hc
  have h6 : 6 ≤ k := by omega
  have h20 : 20 ≤ k.choose 3 :=
    calc (20 : ℕ) = (6 : ℕ).choose 3 := by decide
      _ ≤ k.choose 3 := Nat.choose_le_choose 3 h6
  omega

/-- Every summand in a sum of tetrahedral values equal to 17 is at most 10. -/
lemma bound {m : ℕ} (f : Fin m → ℕ)
    (hf : Finset.sum Finset.univ (fun i => (f i).choose 3) = 17) (i : Fin m) : f i ≤ 5 :=
  choose_le_seventeen
    (calc (f i).choose 3 ≤ Finset.sum Finset.univ (fun j => (f j).choose 3) :=
          Finset.single_le_sum (f := fun j => (f j).choose 3) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ i)
        _ = 17 := hf)

/-- The witness check: 17 is not a sum of four tetrahedral values. -/
lemma sum_four_ne :
    (a b c d : ℕ) → a ≤ 5 → b ≤ 5 → c ≤ 5 → d ≤ 5 →
      a.choose 3 + b.choose 3 + c.choose 3 + d.choose 3 ≠ 17 := by
  intro a b c d ha hb hc hd
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> decide

/-- The padded cases: a short sum at 17 would give a four-term sum at 17. -/
lemma ne1 {f : Fin 1 → ℕ} (h0 : f 0 ≤ 5) (hf : (f 0).choose 3 = 17) : False :=
  sum_four_ne (f 0) 0 0 0 h0 (by decide) (by decide) (by decide)
    (by rw [hf]; norm_num)

lemma ne2 {f : Fin 2 → ℕ} (h0 : f 0 ≤ 5) (h1 : f 1 ≤ 5)
    (hf : (f 0).choose 3 + (f 1).choose 3 = 17) : False :=
  sum_four_ne (f 0) (f 1) 0 0 h0 h1 (by decide) (by decide)
    (by rw [hf]; norm_num)

lemma ne3 {f : Fin 3 → ℕ} (h0 : f 0 ≤ 5) (h1 : f 1 ≤ 5) (h2 : f 2 ≤ 5)
    (hf : (f 0).choose 3 + (f 1).choose 3 + (f 2).choose 3 = 17) : False :=
  sum_four_ne (f 0) (f 1) (f 2) 0 h0 h1 h2 (by decide)
    (by rw [hf]; norm_num)

/-- No `m <= 4` is `Enough`: the witness 17 is not representable with `m` tetrahedral values. -/
lemma not_enough (m : ℕ) (hm : m ≤ 4) : Not (Enough m) := by
  interval_cases m
  . intro h
    rcases h 17 with ⟨f, hf⟩
    rw [Fin.sum_univ_zero] at hf
    omega
  . intro h
    rcases h 17 with ⟨f, hf⟩
    have hf' : (f 0).choose 3 = 17 := Eq.trans (Fin.sum_univ_one (fun i => (f i).choose 3)).symm hf
    exact ne1 (bound f hf 0) hf'
  . intro h
    rcases h 17 with ⟨f, hf⟩
    have hf' : (f 0).choose 3 + (f 1).choose 3 = 17 := Eq.trans (Fin.sum_univ_two (fun i => (f i).choose 3)).symm hf
    exact ne2 (bound f hf 0) (bound f hf 1) hf'
  . intro h
    rcases h 17 with ⟨f, hf⟩
    have hf' : (f 0).choose 3 + (f 1).choose 3 + (f 2).choose 3 = 17 := Eq.trans (Fin.sum_univ_three (fun i => (f i).choose 3)).symm hf
    exact ne3 (bound f hf 0) (bound f hf 1) (bound f hf 2) hf'
  . intro h
    rcases h 17 with ⟨f, hf⟩
    have hf' : (f 0).choose 3 + (f 1).choose 3 + (f 2).choose 3 + (f 3).choose 3 = 17 := Eq.trans (Fin.sum_univ_four (fun i => (f i).choose 3)).symm hf
    exact sum_four_ne (f 0) (f 1) (f 2) (f 3) (bound f hf 0) (bound f hf 1) (bound f hf 2)
      (bound f hf 3) hf'

end OEAS356

/-- A356037 a(3) = 5, minimality half: 5 is a lower bound for the `Enough` values. -/
theorem OMA.solution : OMA.R_oeis_a356037_R1.H2 := by
  intro x hx
  by_contra h
  exact OEAS356.not_enough x (by omega) hx
