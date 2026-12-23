import OMAReductions.R_oeis_a401614_R1_H2_R2

/-!
# The light skyline branch

For a skyline of length m and total height S put G = (4*m-4-S)/2.
The target concerns G >= 7. The two remaining estimates are:
* a high peak forces G <= 6;
* a bounded peak has a small set of possible lengths at each of G >= 7,8,9.

The 38 predecessor constructions below are checked directly against the
visibility definition in the kernel. Each vector is encoded in decimal,
starting with its first building in the units place. No hypothesis about
the validity of the shortened vector is needed.
-/

namespace OMA.R_oeis_a401614_R1_H2_R2_H1_R1
open OMA.S_oeis_a401614

/-- A direct, integer-valued implementation of the statement's visibility test. -/
private def sees {n : ℕ} (a : Fin n → ℕ) (i j : Fin n) : Bool :=
  !(i == j) && (List.finRange n).all fun k =>
    if i < k ∧ k < j ∨ j < k ∧ k < i then
      decide ((a k : ℤ) * |(j : ℤ) - i| ≤
        (a i : ℤ) * |(j : ℤ) - k| + (a j : ℤ) * |(k : ℤ) - i|)
    else true

private theorem sees_iff {n : ℕ} (a : Fin n → ℕ) (i j : Fin n) :
    sees a i j = true ↔ Sees a i j := by
  unfold sees Sees
  rw [Bool.and_eq_true, List.all_eq_true]
  apply and_congr
  · simp [Ne]
  · constructor
    · intro h k hk
      have e := h k (by simp)
      rw [if_pos hk] at e
      exact of_decide_eq_true e
    · intro h k _
      split
      · rename_i hk
        exact decide_eq_true (h k hk)
      · rfl

private def count {n : ℕ} (a : Fin n → ℕ) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin n => sees a i j).card

private theorem count_eq {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    count a i = Nat.card {j : Fin n // Sees a i j} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold count
  congr 1
  ext j
  simp [sees_iff]

private def word (n a : ℕ) (i : Fin n) : ℕ := a / 10^i.val % 10

private def savings (n : ℕ) : ℕ :=
  if n = 32 then 20 else if 27 ≤ n ∧ n ≤ 32 then 18 else 16

private def HasWord (n : ℕ) : Prop :=
  ∃ h : Fin n → ℕ, Valid h ∧ (∑ i, h i) + savings n ≤ 4*n

private theorem certify (n a : ℕ)
    (degrees : ∀ i, count (word n a) i = word n a i)
    (total : (∑ i, word n a i) + savings n ≤ 4*n) : HasWord n := by
  refine ⟨word n a, ?_, total⟩
  intro i
  rw [← count_eq, degrees]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at18 : HasWord 18 :=
  certify 18 224252426242624241 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at19 : HasWord 19 :=
  certify 19 1325242624262425231 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at20 : HasWord 20 :=
  certify 20 22425242624262425231 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at21 : HasWord 21 :=
  certify 21 224252426242624252422 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at22 : HasWord 22 :=
  certify 22 2242525242626242525231 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at23 : HasWord 23 :=
  certify 23 22425252426262425252422 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at24 : HasWord 24 :=
  certify 24 133262427242624272425231 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at25 : HasWord 25 :=
  certify 25 1424262427242624272425231 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at26 : HasWord 26 :=
  certify 26 13253362427242624272425231 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at27 : HasWord 27 :=
  certify 27 224253362427242624272425231 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at28 : HasWord 28 :=
  certify 28 1332526242624272427242525231 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at29 : HasWord 29 :=
  certify 29 13325262426242724272425252422 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at30 : HasWord 30 :=
  certify 30 133252624262427242724426252331 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at31 : HasWord 31 :=
  certify 31 1332526242624272427335262425231 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at32 : HasWord 32 :=
  certify 32 13325262426242724273352624252422 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at33 : HasWord 33 :=
  certify 33 133252624262427242724262426252331 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at34 : HasWord 34 :=
  certify 34 1325336242726244272724262426252331 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at35 : HasWord 35 :=
  certify 35 22425336242726244272724262426252331 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at36 : HasWord 36 :=
  certify 36 133252634262726244272724262426252331 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at37 : HasWord 37 :=
  certify 37 1332526342627272426242727262436252331 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at38 : HasWord 38 :=
  certify 38 22425336242727242625337724262426252331 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at39 : HasWord 39 :=
  certify 39 133252634262727242625337724262426252331 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at40 : HasWord 40 :=
  certify 40 1332526242624277242552427724262426252331 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at41 : HasWord 41 :=
  certify 41 13325262426242772426262427724262426252331 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at42 : HasWord 42 :=
  certify 42 224252524266242552427724255242662425252422 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at43 : HasWord 43 :=
  certify 43 1424262427242724263428282436242724272425231 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at44 : HasWord 44 :=
  certify 44 13253362427242724263428282436242724272425231 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at45 : HasWord 45 :=
  certify 45 224253362427242724263428282436242724272425231 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at46 : HasWord 46 :=
  certify 46 1332526242624272724363428282436242724272425231 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at47 : HasWord 47 :=
  certify 47 13325262426242727243625338282436242724272425231 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at48 : HasWord 48 :=
  certify 48 133252624262427273352625338282436242724272425231 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at49 : HasWord 49 :=
  certify 49 1332526242624272733526253382824362427242724262331 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at50 : HasWord 50 :=
  certify 50 13325262426242727335262533828243624272427242624241 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at51 : HasWord 51 :=
  certify 51 133252624262427273352625338282436242724272426335231 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at52 : HasWord 52 :=
  certify 52 1332526242624272733526253382824362427242724263352422 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at53 : HasWord 53 :=
  certify 53 13325262426242727335262533828243634272724262426252331 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at54 : HasWord 54 :=
  certify 54 133252624262427273352625338283352634272724262426252331 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem at55 : HasWord 55 :=
  certify 55 1332526242624272733526253382833526253372724262426252331 (by decide +kernel) (by decide +kernel)

private theorem shorter (n : ℕ) (lo : 18 ≤ n) (hi : n ≤ 55) : HasWord n := by
  interval_cases n
  · exact at18
  · exact at19
  · exact at20
  · exact at21
  · exact at22
  · exact at23
  · exact at24
  · exact at25
  · exact at26
  · exact at27
  · exact at28
  · exact at29
  · exact at30
  · exact at31
  · exact at32
  · exact at33
  · exact at34
  · exact at35
  · exact at36
  · exact at37
  · exact at38
  · exact at39
  · exact at40
  · exact at41
  · exact at42
  · exact at43
  · exact at44
  · exact at45
  · exact at46
  · exact at47
  · exact at48
  · exact at49
  · exact at50
  · exact at51
  · exact at52
  · exact at53
  · exact at54
  · exact at55

/-- A peak of height at least nine is incompatible with gain at least seven. -/
def H1 : Prop := ∀ (m : ℕ) (s : Fin m → ℕ), Valid s →
  (∃ i, 9 ≤ s i) → 4*m ≤ (∑ i, s i) + 16

/-- Ranges of lengths and the absolute maximum gain for bounded peaks. -/
def H2 : Prop := ∀ (m : ℕ) (s : Fin m → ℕ), Valid s →
  (∀ i, s i ≤ 8) → (∑ i, s i) + 18 ≤ 4*m →
  19 ≤ m ∧ m ≤ 56 ∧ 4*m ≤ (∑ i, s i) + 22 ∧
  ((∑ i, s i) + 18 < 4*m → 28 ≤ m ∧ m ≤ 33) ∧
  ((∑ i, s i) + 20 < 4*m → m = 33)

theorem main : H1 → H2 → OMA.R_oeis_a401614_R1_H2_R2.H1 := by
  intro high low n s hs last _ small
  have ge : s (Fin.last (n+1)) ≤ ∑ i, s i :=
    Finset.single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have bound : (∑ i, s i) + 18 ≤ 4*(n+2) := by omega
  have cap : ∀ i, s i ≤ 8 := by
    intro i
    by_contra! h
    have x := high (n+2) s hs ⟨i,h⟩
    omega
  obtain ⟨lo,hi,absmax,mid,maxcase⟩ := low (n+2) s hs cap bound
  obtain ⟨v,hv,price⟩ := shorter (n+1) (by omega) (by omega)
  refine ⟨v,hv,?_⟩
  unfold savings at price
  split_ifs at price <;> omega

end OMA.R_oeis_a401614_R1_H2_R2_H1_R1
