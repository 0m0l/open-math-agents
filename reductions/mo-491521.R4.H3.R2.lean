import OMAReductions.R_mo_491521_R4

/-!
At an even cutoff the path and cyclic jump bounds agree. For three or four
marks, a mixed loss has just one marked one, so after complementation every
free cyclic interval touches a marked one. The first step matches this mixed
sector directly. The second keeps the homogeneous surplus bound elsewhere.
-/

namespace OMA.R_mo_491521_R4_H3_R2

open OMA.S_mo_491521

/-- At an even cutoff with three or four marks, the mixed sector has no deficit. -/
def H1 : Prop :=
  ∀ (n k d : ℕ) (y : Fin n → Fin 2), k ≤ n - 1 → 2 * d + 1 < n →
    Even k → (hammingDist y (fun _ => 1) = 3 ∨ hammingDist y (fun _ => 1) = 4) →
    let uniform (x : Fin n → Fin 2) := ∀ i j, y i = 0 → y j = 0 → x i = x j
    let marked := Finset.univ.filter fun x => jumps x ≤ k ∧ hammingDist x y ≤ d
    let constant := Finset.univ.filter fun x => jumps x ≤ k ∧ hammingDist x (fun _ => 1) ≤ d
    (((marked \ constant).filter fun x => ¬ uniform x).card) ≤
      (((constant \ marked).filter fun x => ¬ uniform x).card)

/-- The mixed comparison, with the homogeneous surplus, outside the even three-mark and four-mark cases. -/
def H2 : Prop :=
  ∀ (n k d : ℕ) (y : Fin n → Fin 2), k ≤ n - 1 → 2 * d + 1 < n →
    hammingDist y (fun _ => 1) ≠ 2 →
    ¬ (Even k ∧ (hammingDist y (fun _ => 1) = 3 ∨ hammingDist y (fun _ => 1) = 4)) →
    let uniform (x : Fin n → Fin 2) := ∀ i j, y i = 0 → y j = 0 → x i = x j
    let marked := Finset.univ.filter fun x => jumps x ≤ k ∧ hammingDist x y ≤ d
    let constant := Finset.univ.filter fun x => jumps x ≤ k ∧ hammingDist x (fun _ => 1) ≤ d
    let lost := marked \ constant
    let gained := constant \ marked
    let mixedLoss := (lost.filter fun x => ¬ uniform x).card
    let mixedGain := (gained.filter fun x => ¬ uniform x).card
    mixedGain < mixedLoss →
      mixedLoss - mixedGain ≤ (gained.filter uniform).card - (lost.filter uniform).card

theorem main : H1 → H2 → OMA.R_mo_491521_R4.H3 := by
  intro evenSmall other n k d y hk small two
  by_cases h : Even k ∧ (hammingDist y (fun _ => 1) = 3 ∨ hammingDist y (fun _ => 1) = 4)
  · have noDeficit := evenSmall n k d y hk small h.1 h.2
    dsimp only
    intro deficit
    exact False.elim ((not_lt_of_ge noDeficit) deficit)
  · exact other n k d y hk small two h

end OMA.R_mo_491521_R4_H3_R2
