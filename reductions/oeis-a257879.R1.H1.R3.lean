import OMAReductions.R_oeis_a257879_R1

-- Reduction oeis-a257879.R1.H1.R3 of step oeis-a257879.R1.H1
-- Credit: @a458312

/-!
For Rule 1, missing a positive site forces a positive *linear* surplus of falls.
This gives a density criterion for surjectivity with a fixed tolerance above 1/2.
Unlike the ninth-root criterion, it suffices to exclude a uniform linear excess.

The key to the finite obstruction is to cover more than 7/8 of the negative
labels through H in time linear in H and the initial site. Many missing labels
generate a small-index subgroup. Outside a linear number of exceptional sites,
the paths avoiding short falls reach almost all its residue classes, allowing
the endpoints of a long jump to be connected in the opposite time order.
The remaining estimate uses @Cameron-Lyons's matching idea. See also @Qwert-ly
for the earlier pair of density conditions and the notes on A257876 by @JJYYY-JJY.
-/

namespace OMA.R_oeis_a257879_R1_H1_R3

open OMA.S_oeis_a257879

/-- A finite obstruction. Here n counts moves and Q counts actual falls,
excluding the signed seed. The constant is uniform in both initial data. -/
def H1 : Prop :=
  ∀ (a : ℕ) (d : ℤ) (m n : ℕ), 1 ≤ m → 300000000000000000*(a+1) ≤ n →
    (∀ i ≤ n, aSeq a d (i+1) ≠ m) →
    let C : ℕ := 300000000000000000
    let Q := ((Finset.range n).filter (fun i =>
      (state a d (i+1)).1.getD 0 0 < (state a d i).1.getD 0 0)).card
    (4*C+1)*n ≤ C*(8*Q+6*m+13)

/-- Arbitrarily late prefixes with fall density at most 1/2 + 1/(16C). -/
def H2 : Prop :=
  ∀ (a : ℕ) (d : ℤ) (B : ℕ), ∃ n ≥ B,
    let C : ℕ := 300000000000000000
    let Q := ((Finset.range n).filter (fun i =>
      (state a d (i+1)).1.getD 0 0 < (state a d i).1.getD 0 0)).card
    16*C*Q ≤ (8*C+1)*n

theorem main : H1 → H2 → OMA.R_oeis_a257879_R1.H1 := by
  intro lower upper a d m hm
  by_cases hz : m = 0
  · have ha : a = 0 := by omega
    refine ⟨1, le_rfl, ?_⟩
    rw [hz, ha]
    unfold aSeq
    rw [OMA.R_oeis_a257879_R1.fst_getD_le 0 d 0 1 (1-1) (by omega) (by omega)]
    rfl
  obtain ⟨n,hn,hu⟩ := upper a d (300000000000000000*(a+12*m+27))
  by_contra ht
  have miss : ∀ i ≤ n, aSeq a d (i+1) ≠ m :=
    fun i _ he => ht ⟨i+1,by omega,he⟩
  have := lower a d m n (by omega) (by omega) miss
  omega

end OMA.R_oeis_a257879_R1_H1_R3
