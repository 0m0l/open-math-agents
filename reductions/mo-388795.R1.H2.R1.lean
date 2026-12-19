import OMAReductions.R_mo_388795_R1

/-!
# Tail-window tests for the first failure of prefix subadditivity

Work at the smallest failing sum and then at the smallest first summand.
Shortening either summand forces the final tail of the sum to have strictly
more hits than the tail removed from that summand. Shifting a tail of the
first summand into the second imposes another strict comparison.
-/

namespace OMA.R_mo_388795_R1_H2_R1

open OMA.S_mo_388795

private theorem split_tail {n d : ℕ} (hd : d ≤ n) :
    C 1 n = C 1 (n - d) + C (n - d + 1) n := by
  simpa only [Nat.sub_add_cancel hd] using OMA.R_mo_388795_R1.prefix_add (n - d) d

/-- These widths are controlled by a wheel with period 1020. The first start
used in the parent inequality is 50, past the small prime exceptions. -/
def H1 : Prop := ∀ a L : ℕ, 50 ≤ a →
    L ∈ (({49, 67, 75, 79, 82, 83} : Finset ℕ) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) →
    C a (a + L - 1) ≤ C 1 L

/-- At the first failing sum, each terminal tail is strictly richer than the
tail of either summand. At the smallest failing first summand, the window
after the second summand is strictly richer than the first summand's tail.
The tests range over every shortening that keeps the summands at least 49. -/
def H2 : Prop := ∀ u v : ℕ, 50 ≤ u → u ≤ v →
    u ∉ (({49, 67, 75, 79, 82, 83} : Finset ℕ) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) →
    v ∉ (({49, 67, 75, 79, 82, 83} : Finset ℕ) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) →
    (∀ d : ℕ, 1 ≤ d → d ≤ u - 49 →
      max (C (u - d + 1) u) (C (v - d + 1) v) < C (u + v - d + 1) (u + v) ∧
      C (u - d + 1) u < C (v + 1) (v + d)) →
    C 1 (u + v) ≤ C 1 u + C 1 v

theorem main : H1 → H2 → OMA.R_mo_388795_R1.H2 := by
  intro wheel tails
  have covered {x y : ℕ} (hy : 49 ≤ y)
      (hx : x ∈ (({49, 67, 75, 79, 82, 83} : Finset ℕ) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72)) :
      C 1 (x + y) ≤ C 1 x + C 1 y := by
    have hw := wheel (y + 1) x (by omega) hx
    rw [show y + 1 + x - 1 = y + x by omega] at hw
    rw [Nat.add_comm x y, OMA.R_mo_388795_R1.prefix_add]
    omega
  have sumBound (n : ℕ) : ∀ u v : ℕ, u + v = n → 49 ≤ u → u ≤ v →
      C 1 (u + v) ≤ C 1 u + C 1 v := by
    induction n using Nat.strong_induction_on with
    | h n sumIH =>
      have below {x y : ℕ} (hn : x + y < n) (hx : 49 ≤ x) (hy : 49 ≤ y) :
          C 1 (x + y) ≤ C 1 x + C 1 y := by
        rcases le_total x y with h | h
        · exact sumIH (x + y) hn x y rfl hx h
        · simpa only [Nat.add_comm y x, Nat.add_comm (C 1 y) (C 1 x)] using
            sumIH (y + x) (by omega) y x rfl hy h
      have leftBound (u : ℕ) : ∀ v : ℕ, u + v = n → 49 ≤ u → u ≤ v →
          C 1 (u + v) ≤ C 1 u + C 1 v := by
        induction u using Nat.strong_induction_on with
        | h u leftIH =>
          intro v hn hu huv
          by_cases huWheel : u ∈
              (({49, 67, 75, 79, 82, 83} : Finset ℕ) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72)
          · exact covered (by omega) huWheel
          by_cases hvWheel : v ∈
              (({49, 67, 75, 79, 82, 83} : Finset ℕ) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72)
          · simpa only [Nat.add_comm v u, Nat.add_comm (C 1 v) (C 1 u)] using covered hu hvWheel
          have hu50 : 50 ≤ u := by
            by_contra! h
            exact huWheel (by rw [show u = 49 by omega]; decide)
          by_contra! failed
          refine (not_le_of_gt failed) (tails u v hu50 huv huWheel hvWheel ?_)
          intro d hd hdu
          have leftShort := below (x := u - d) (y := v) (by omega) (by omega) (by omega)
          have rightShort := below (x := u) (y := v - d) (by omega) hu (by omega)
          have shifted := leftIH (u - d) (by omega) (v + d) (by omega) (by omega) (by omega)
          rw [show u - d + v = u + v - d by omega] at leftShort
          rw [show u + (v - d) = u + v - d by omega] at rightShort
          rw [show u - d + (v + d) = u + v by omega] at shifted
          have sumParts := split_tail (n := u + v) (d := d) (by omega)
          have leftParts := split_tail (n := u) (d := d) (by omega)
          have rightParts := split_tail (n := v) (d := d) (by omega)
          have nextParts := OMA.R_mo_388795_R1.prefix_add v d
          rw [max_lt_iff]
          exact ⟨⟨by omega, by omega⟩, by omega⟩
      exact fun u v hn hu huv => leftBound u v hn hu huv
  exact fun u v hu huv => sumBound (u + v) u v rfl hu huv

end OMA.R_mo_388795_R1_H2_R1
