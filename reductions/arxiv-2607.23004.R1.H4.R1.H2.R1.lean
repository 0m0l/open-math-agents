import OMAReductions.R_arxiv_2607_23004_R1_H4_R1

/-!
# Four forced witness groups on thirteen points

Credit: @asieke
Source: https://arxiv.org/abs/2607.23004, §7

The signed incidence form has positive columns for the empty set, pairs
and progressions of lengths seven and eleven. The negative columns have
lengths one, three, four, six, eight and twelve. On an admissible family
its off-diagonal entries vanish. The five-term degeneracies cost no rank
in a nonstarred family. The remaining possible losses are the 21 records
below. The rank argument builds on the December 3 signed-incidence notes
by @jgabel27 at https://lefttosolve.com/p/Erdos272.erdos_272.

Encode point i by bit i−1. Each record (p,l,r,u,C) gives two ways to incur
a single rank loss. The mixed alternative W needs three members whose
traces on the progression p are exactly p and its two coarse progressions
l and r. Zero disables this alternative. The exact alternative E needs
the given row p, its right window u (or p again), and a row from C.

H1 bounds the rank loss by counting each record once. The independent
finite searches H2 and H3 have different input data. H2 knows three
trace types in each of four windows. H3 has at least one prescribed
row and its companions. They can overlap. The resulting upper bound is
independent of the number of small members.
-/

namespace OMA.R_arxiv_2607_23004_R1_H4_R1_H2_R1
open OMA.S_arxiv_2607_23004
open scoped Classical

/-- The signed rank estimate with the unused five-term columns removed. -/
def H1 : Prop :=
  ∀ A : Finset (Finset ℕ), IsArithInterFamily 13 A →
    (¬ ∃ x : ℕ, ∀ S ∈ A, x ∈ S) →
    let V := A.image (fun S => Finset.equivBitIndices.symm S / 2)
    let R : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
      (127,73,85,126,[73,85,341,585,4681]),(254,146,170,252,[146,170,682,1170]),(508,292,340,504,[292,340,341,1364,2340]),
      (1016,584,680,1008,[584,585,680,682,2728,4680,4681]),(2032,1168,1360,2016,[1168,1170,1360,1364,1365,5456]),(2047,1057,1365,2047,[1057,1365]),
      (4064,2336,2720,4032,[2336,2340,2720,2728,2730]),(4094,2114,2730,4094,[2114,2730]),(5461,4161,4369,5460,[4161,4369,4681]),
      (8128,4672,5440,8064,[4672,4680,4681,5440,5456,5460,5461]),(8188,4228,5460,8188,[4228,5460,5461]),(511,0,0,510,[273,341,4369]),
      (1022,0,0,1020,[546,682]),(1023,0,0,1023,[585,4681]),(2044,0,0,2040,[1092,1364,1365]),
      (2046,0,0,2046,[1170]),(4088,0,0,4080,[2184,2728,2730]),(4092,0,0,4092,[2340]),
      (8176,0,0,8160,[4368,4369,5456,5460,5461]),(8184,0,0,8184,[4680,4681]),(8191,0,0,8191,[8191])]
    let W : (ℕ × ℕ × ℕ × ℕ × List ℕ) → Prop := fun r =>
      r.2.1 ≠ 0 ∧ ∀ q ∈ [r.1,r.2.1,r.2.2.1], ∃ s ∈ V, r.1 &&& s = q
    let E : (ℕ × ℕ × ℕ × ℕ × List ℕ) → Prop := fun r =>
      r.1 ∈ V ∧ r.2.2.2.1 ∈ V ∧ ∃ s ∈ r.2.2.2.2, s ∈ V
    A.card ≤ 79 + (R.filter fun r => decide (W r ∨ E r)).length

/-- Exclude four mixed windows, using their three prescribed traces each. -/
def H2 : Prop :=
  ∀ A : Finset (Finset ℕ), IsArithInterFamily 13 A →
    (¬ ∃ x : ℕ, ∀ S ∈ A, x ∈ S) →
    let V := A.image (fun S => Finset.equivBitIndices.symm S / 2)
    let R : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
      (127,73,85,126,[73,85,341,585,4681]),(254,146,170,252,[146,170,682,1170]),(508,292,340,504,[292,340,341,1364,2340]),
      (1016,584,680,1008,[584,585,680,682,2728,4680,4681]),(2032,1168,1360,2016,[1168,1170,1360,1364,1365,5456]),(2047,1057,1365,2047,[1057,1365]),
      (4064,2336,2720,4032,[2336,2340,2720,2728,2730]),(4094,2114,2730,4094,[2114,2730]),(5461,4161,4369,5460,[4161,4369,4681]),
      (8128,4672,5440,8064,[4672,4680,4681,5440,5456,5460,5461]),(8188,4228,5460,8188,[4228,5460,5461]),(511,0,0,510,[273,341,4369]),
      (1022,0,0,1020,[546,682]),(1023,0,0,1023,[585,4681]),(2044,0,0,2040,[1092,1364,1365]),
      (2046,0,0,2046,[1170]),(4088,0,0,4080,[2184,2728,2730]),(4092,0,0,4092,[2340]),
      (8176,0,0,8160,[4368,4369,5456,5460,5461]),(8184,0,0,8184,[4680,4681]),(8191,0,0,8191,[8191])]
    let W : (ℕ × ℕ × ℕ × ℕ × List ℕ) → Prop := fun r =>
      r.2.1 ≠ 0 ∧ ∀ q ∈ [r.1,r.2.1,r.2.2.1], ∃ s ∈ V, r.1 &&& s = q
    4 ≤ (R.filter fun r => decide (W r)).length → A.card ≤ 82

/-- Exclude four active groups when an exact row and its companions occur. -/
def H3 : Prop :=
  ∀ A : Finset (Finset ℕ), IsArithInterFamily 13 A →
    (¬ ∃ x : ℕ, ∀ S ∈ A, x ∈ S) →
    let V := A.image (fun S => Finset.equivBitIndices.symm S / 2)
    let R : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
      (127,73,85,126,[73,85,341,585,4681]),(254,146,170,252,[146,170,682,1170]),(508,292,340,504,[292,340,341,1364,2340]),
      (1016,584,680,1008,[584,585,680,682,2728,4680,4681]),(2032,1168,1360,2016,[1168,1170,1360,1364,1365,5456]),(2047,1057,1365,2047,[1057,1365]),
      (4064,2336,2720,4032,[2336,2340,2720,2728,2730]),(4094,2114,2730,4094,[2114,2730]),(5461,4161,4369,5460,[4161,4369,4681]),
      (8128,4672,5440,8064,[4672,4680,4681,5440,5456,5460,5461]),(8188,4228,5460,8188,[4228,5460,5461]),(511,0,0,510,[273,341,4369]),
      (1022,0,0,1020,[546,682]),(1023,0,0,1023,[585,4681]),(2044,0,0,2040,[1092,1364,1365]),
      (2046,0,0,2046,[1170]),(4088,0,0,4080,[2184,2728,2730]),(4092,0,0,4092,[2340]),
      (8176,0,0,8160,[4368,4369,5456,5460,5461]),(8184,0,0,8184,[4680,4681]),(8191,0,0,8191,[8191])]
    let W : (ℕ × ℕ × ℕ × ℕ × List ℕ) → Prop := fun r =>
      r.2.1 ≠ 0 ∧ ∀ q ∈ [r.1,r.2.1,r.2.2.1], ∃ s ∈ V, r.1 &&& s = q
    let E : (ℕ × ℕ × ℕ × ℕ × List ℕ) → Prop := fun r =>
      r.1 ∈ V ∧ r.2.2.2.1 ∈ V ∧ ∃ s ∈ r.2.2.2.2, s ∈ V
    (∃ r ∈ R, E r) → 4 ≤ (R.filter fun r => decide (W r ∨ E r)).length → A.card ≤ 82

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2607_23004_R1_H4_R1.H2 := by
  intro rank mixed pinned A hA hn _
  let V := A.image (fun S => Finset.equivBitIndices.symm S / 2)
  let R : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
      (127,73,85,126,[73,85,341,585,4681]),(254,146,170,252,[146,170,682,1170]),(508,292,340,504,[292,340,341,1364,2340]),
      (1016,584,680,1008,[584,585,680,682,2728,4680,4681]),(2032,1168,1360,2016,[1168,1170,1360,1364,1365,5456]),(2047,1057,1365,2047,[1057,1365]),
      (4064,2336,2720,4032,[2336,2340,2720,2728,2730]),(4094,2114,2730,4094,[2114,2730]),(5461,4161,4369,5460,[4161,4369,4681]),
      (8128,4672,5440,8064,[4672,4680,4681,5440,5456,5460,5461]),(8188,4228,5460,8188,[4228,5460,5461]),(511,0,0,510,[273,341,4369]),
      (1022,0,0,1020,[546,682]),(1023,0,0,1023,[585,4681]),(2044,0,0,2040,[1092,1364,1365]),
      (2046,0,0,2046,[1170]),(4088,0,0,4080,[2184,2728,2730]),(4092,0,0,4092,[2340]),
      (8176,0,0,8160,[4368,4369,5456,5460,5461]),(8184,0,0,8184,[4680,4681]),(8191,0,0,8191,[8191])]
  let W : (ℕ × ℕ × ℕ × ℕ × List ℕ) → Prop := fun r =>
      r.2.1 ≠ 0 ∧ ∀ q ∈ [r.1,r.2.1,r.2.2.1], ∃ s ∈ V, r.1 &&& s = q
  let E : (ℕ × ℕ × ℕ × ℕ × List ℕ) → Prop := fun r =>
      r.1 ∈ V ∧ r.2.2.2.1 ∈ V ∧ ∃ s ∈ r.2.2.2.2, s ∈ V
  have hb : A.card ≤ 79 + (R.filter fun r => decide (W r ∨ E r)).length :=
    rank A hA hn
  by_contra! big
  have h4 : 4 ≤ (R.filter fun r => decide (W r ∨ E r)).length := by omega
  by_cases h : ∃ r ∈ R, E r
  · exact big.not_ge (pinned A hA hn h h4)
  · have eq : (R.filter fun r => decide (W r ∨ E r)) =
        (R.filter fun r => decide (W r)) := by
      apply List.filter_congr
      intro r hr
      have he : ¬E r := fun e => h ⟨r,hr,e⟩
      simp [he]
    rw [eq] at h4
    exact big.not_ge (mixed A hA hn h4)
end OMA.R_arxiv_2607_23004_R1_H4_R1_H2_R1
