import OMAReductions.R_oeis_a341883_R1

-- Credit: @mattdax (AI-assisted).
-- Exact finite certificate for the 50 positive base cases only.
namespace A341883Base
open OMA.S_oeis_a341883 OMA.R_oeis_a341883_R1

private def stage (g : ℕ) : ℕ → ℕ → ℕ
  | 0 => generation g
  | r + 1 => deleteEvery (stage g r) (stage g r (g + 1 + r))

private lemma agreement (g r : ℕ) : ∀ s : ℕ,
    sieveRounds (stage g s) (g + 1 + s) r = stage g (s + r) := by
  induction r with
  | zero => intro s; simp [sieveRounds]
  | succ r ih =>
    intro s
    change sieveRounds (stage g (s + 1)) (g + 1 + s + 1) r = _
    simpa only [Nat.add_succ, Nat.succ_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero, Nat.zero_add] using ih (s + 1)

private lemma link (g j : ℕ) : generation (g+1) j = stage g (j+1) j := by
  change sieveRounds (stage g 0) (g+1) (j+1) j = _
  exact congrFun (by simpa only [Nat.add_zero, Nat.zero_add] using agreement g (j+1) 0) j

private lemma lower (g r : ℕ) : ∀ j, j+1 ≤ stage g r j := by
  induction r with
  | zero => exact generation_ge g
  | succ r ih => exact deleteEvery_ge ih

private lemma skip (g r j : ℕ) (h : j ≤ g+r) :
    stage g (r+1) j = stage g r j := by
  change deleteEvery (stage g r) (stage g r (g+1+r)) j = _
  apply deleteEvery_eq_of_lt
  have := lower g r (g+1+r)
  omega

private lemma advance {g r j m k v : ℕ}
    (hm : stage g r (g+1+r) = m) (hk : j+j/(m-1) = k)
    (hv : stage g r k = v) : stage g (r+1) j = v := by
  change stage g r (j+j/(stage g r (g+1+r)-1)) = v
  exact (congrArg (fun a => stage g r (j+j/(a-1))) hm).trans ((congrArg (stage g r) hk).trans hv)

private lemma triple {i j k a b c t : ℕ}
    (hi : generation i i = a) (hj : generation j j = b) (hk : generation k k = c)
    (ht : a+b+c=t) : generation i i + generation j j + generation k k = t :=
  (congrArg₂ Nat.add (congrArg₂ Nat.add hi hj) hk).trans ht

lemma G0_0 : generation 0 0 = 1 := rfl
lemma G0_1 : generation 0 1 = 2 := rfl
lemma S0_0_1 : stage 0 0 1 = 2 := G0_1
lemma G0_2 : generation 0 2 = 3 := rfl
lemma S0_0_2 : stage 0 0 2 = 3 := G0_2
lemma S0_1_1 : stage 0 1 1 = 3 := advance (g := 0) (r := 0) (j := 1) S0_0_1 (by decide) S0_0_2
lemma S0_2_1 : stage 0 2 1 = 3 := (skip 0 1 1 (by decide)).trans S0_1_1
lemma G1_1 : generation 1 1 = 3 := (link 0 1).trans S0_2_1
lemma G0_4 : generation 0 4 = 5 := rfl
lemma S0_0_4 : stage 0 0 4 = 5 := G0_4
lemma S0_1_2 : stage 0 1 2 = 5 := advance (g := 0) (r := 0) (j := 2) S0_0_1 (by decide) S0_0_4
lemma S0_2_2 : stage 0 2 2 = 5 := advance (g := 0) (r := 1) (j := 2) S0_1_2 (by decide) S0_1_2
lemma S0_3_2 : stage 0 3 2 = 5 := (skip 0 2 2 (by decide)).trans S0_2_2
lemma G1_2 : generation 1 2 = 5 := (link 0 2).trans S0_3_2
lemma S1_0_2 : stage 1 0 2 = 5 := G1_2
lemma S1_1_2 : stage 1 1 2 = 5 := advance (g := 1) (r := 0) (j := 2) S1_0_2 (by decide) S1_0_2
lemma S1_2_2 : stage 1 2 2 = 5 := (skip 1 1 2 (by decide)).trans S1_1_2
lemma S1_3_2 : stage 1 3 2 = 5 := (skip 1 2 2 (by decide)).trans S1_2_2
lemma G2_2 : generation 2 2 = 5 := (link 1 2).trans S1_3_2
lemma G0_6 : generation 0 6 = 7 := rfl
lemma S0_0_6 : stage 0 0 6 = 7 := G0_6
lemma S0_1_3 : stage 0 1 3 = 7 := advance (g := 0) (r := 0) (j := 3) S0_0_1 (by decide) S0_0_6
lemma S0_2_3 : stage 0 2 3 = 7 := advance (g := 0) (r := 1) (j := 3) S0_1_2 (by decide) S0_1_3
lemma S0_3_3 : stage 0 3 3 = 7 := advance (g := 0) (r := 2) (j := 3) S0_2_3 (by decide) S0_2_3
lemma S0_4_3 : stage 0 4 3 = 7 := (skip 0 3 3 (by decide)).trans S0_3_3
lemma G1_3 : generation 1 3 = 7 := (link 0 3).trans S0_4_3
lemma S1_0_3 : stage 1 0 3 = 7 := G1_3
lemma S1_1_3 : stage 1 1 3 = 7 := advance (g := 1) (r := 0) (j := 3) S1_0_2 (by decide) S1_0_3
lemma S1_2_3 : stage 1 2 3 = 7 := advance (g := 1) (r := 1) (j := 3) S1_1_3 (by decide) S1_1_3
lemma S1_3_3 : stage 1 3 3 = 7 := (skip 1 2 3 (by decide)).trans S1_2_3
lemma S1_4_3 : stage 1 4 3 = 7 := (skip 1 3 3 (by decide)).trans S1_3_3
lemma G2_3 : generation 2 3 = 7 := (link 1 3).trans S1_4_3
lemma S2_0_3 : stage 2 0 3 = 7 := G2_3
lemma S2_1_3 : stage 2 1 3 = 7 := advance (g := 2) (r := 0) (j := 3) S2_0_3 (by decide) S2_0_3
lemma S2_2_3 : stage 2 2 3 = 7 := (skip 2 1 3 (by decide)).trans S2_1_3
lemma S2_3_3 : stage 2 3 3 = 7 := (skip 2 2 3 (by decide)).trans S2_2_3
lemma S2_4_3 : stage 2 4 3 = 7 := (skip 2 3 3 (by decide)).trans S2_3_3
lemma G3_3 : generation 3 3 = 7 := (link 2 3).trans S2_4_3
lemma G0_10 : generation 0 10 = 11 := rfl
lemma S0_0_10 : stage 0 0 10 = 11 := G0_10
lemma S0_1_5 : stage 0 1 5 = 11 := advance (g := 0) (r := 0) (j := 5) S0_0_1 (by decide) S0_0_10
lemma S0_2_4 : stage 0 2 4 = 11 := advance (g := 0) (r := 1) (j := 4) S0_1_2 (by decide) S0_1_5
lemma S0_3_4 : stage 0 3 4 = 11 := advance (g := 0) (r := 2) (j := 4) S0_2_3 (by decide) S0_2_4
lemma G0_12 : generation 0 12 = 13 := rfl
lemma S0_0_12 : stage 0 0 12 = 13 := G0_12
lemma S0_1_6 : stage 0 1 6 = 13 := advance (g := 0) (r := 0) (j := 6) S0_0_1 (by decide) S0_0_12
lemma S0_2_5 : stage 0 2 5 = 13 := advance (g := 0) (r := 1) (j := 5) S0_1_2 (by decide) S0_1_6
lemma S0_3_5 : stage 0 3 5 = 13 := advance (g := 0) (r := 2) (j := 5) S0_2_3 (by decide) S0_2_5
lemma S0_4_5 : stage 0 4 5 = 13 := advance (g := 0) (r := 3) (j := 5) S0_3_4 (by decide) S0_3_5
lemma S0_5_5 : stage 0 5 5 = 13 := advance (g := 0) (r := 4) (j := 5) S0_4_5 (by decide) S0_4_5
lemma S0_6_5 : stage 0 6 5 = 13 := (skip 0 5 5 (by decide)).trans S0_5_5
lemma G1_5 : generation 1 5 = 13 := (link 0 5).trans S0_6_5
lemma S1_0_5 : stage 1 0 5 = 13 := G1_5
lemma S1_1_4 : stage 1 1 4 = 13 := advance (g := 1) (r := 0) (j := 4) S1_0_2 (by decide) S1_0_5
lemma S1_2_4 : stage 1 2 4 = 13 := advance (g := 1) (r := 1) (j := 4) S1_1_3 (by decide) S1_1_4
lemma S1_3_4 : stage 1 3 4 = 13 := advance (g := 1) (r := 2) (j := 4) S1_2_4 (by decide) S1_2_4
lemma S1_4_4 : stage 1 4 4 = 13 := (skip 1 3 4 (by decide)).trans S1_3_4
lemma S1_5_4 : stage 1 5 4 = 13 := (skip 1 4 4 (by decide)).trans S1_4_4
lemma G2_4 : generation 2 4 = 13 := (link 1 4).trans S1_5_4
lemma S2_0_4 : stage 2 0 4 = 13 := G2_4
lemma S2_1_4 : stage 2 1 4 = 13 := advance (g := 2) (r := 0) (j := 4) S2_0_3 (by decide) S2_0_4
lemma S2_2_4 : stage 2 2 4 = 13 := advance (g := 2) (r := 1) (j := 4) S2_1_4 (by decide) S2_1_4
lemma S2_3_4 : stage 2 3 4 = 13 := (skip 2 2 4 (by decide)).trans S2_2_4
lemma S2_4_4 : stage 2 4 4 = 13 := (skip 2 3 4 (by decide)).trans S2_3_4
lemma S2_5_4 : stage 2 5 4 = 13 := (skip 2 4 4 (by decide)).trans S2_4_4
lemma G3_4 : generation 3 4 = 13 := (link 2 4).trans S2_5_4
lemma S3_0_4 : stage 3 0 4 = 13 := G3_4
lemma S3_1_4 : stage 3 1 4 = 13 := advance (g := 3) (r := 0) (j := 4) S3_0_4 (by decide) S3_0_4
lemma S3_2_4 : stage 3 2 4 = 13 := (skip 3 1 4 (by decide)).trans S3_1_4
lemma S3_3_4 : stage 3 3 4 = 13 := (skip 3 2 4 (by decide)).trans S3_2_4
lemma S3_4_4 : stage 3 4 4 = 13 := (skip 3 3 4 (by decide)).trans S3_3_4
lemma S3_5_4 : stage 3 5 4 = 13 := (skip 3 4 4 (by decide)).trans S3_4_4
lemma G4_4 : generation 4 4 = 13 := (link 3 4).trans S3_5_4
lemma G0_16 : generation 0 16 = 17 := rfl
lemma S0_0_16 : stage 0 0 16 = 17 := G0_16
lemma S0_1_8 : stage 0 1 8 = 17 := advance (g := 0) (r := 0) (j := 8) S0_0_1 (by decide) S0_0_16
lemma S0_2_7 : stage 0 2 7 = 17 := advance (g := 0) (r := 1) (j := 7) S0_1_2 (by decide) S0_1_8
lemma S0_3_6 : stage 0 3 6 = 17 := advance (g := 0) (r := 2) (j := 6) S0_2_3 (by decide) S0_2_7
lemma S0_4_6 : stage 0 4 6 = 17 := advance (g := 0) (r := 3) (j := 6) S0_3_4 (by decide) S0_3_6
lemma S0_5_6 : stage 0 5 6 = 17 := advance (g := 0) (r := 4) (j := 6) S0_4_5 (by decide) S0_4_6
lemma S0_6_6 : stage 0 6 6 = 17 := advance (g := 0) (r := 5) (j := 6) S0_5_6 (by decide) S0_5_6
lemma S0_7_6 : stage 0 7 6 = 17 := (skip 0 6 6 (by decide)).trans S0_6_6
lemma G1_6 : generation 1 6 = 17 := (link 0 6).trans S0_7_6
lemma S1_0_6 : stage 1 0 6 = 17 := G1_6
lemma S1_1_5 : stage 1 1 5 = 17 := advance (g := 1) (r := 0) (j := 5) S1_0_2 (by decide) S1_0_6
lemma S1_2_5 : stage 1 2 5 = 17 := advance (g := 1) (r := 1) (j := 5) S1_1_3 (by decide) S1_1_5
lemma S1_3_5 : stage 1 3 5 = 17 := advance (g := 1) (r := 2) (j := 5) S1_2_4 (by decide) S1_2_5
lemma S1_4_5 : stage 1 4 5 = 17 := advance (g := 1) (r := 3) (j := 5) S1_3_5 (by decide) S1_3_5
lemma S1_5_5 : stage 1 5 5 = 17 := (skip 1 4 5 (by decide)).trans S1_4_5
lemma S1_6_5 : stage 1 6 5 = 17 := (skip 1 5 5 (by decide)).trans S1_5_5
lemma G2_5 : generation 2 5 = 17 := (link 1 5).trans S1_6_5
lemma S2_0_5 : stage 2 0 5 = 17 := G2_5
lemma S2_1_5 : stage 2 1 5 = 17 := advance (g := 2) (r := 0) (j := 5) S2_0_3 (by decide) S2_0_5
lemma S2_2_5 : stage 2 2 5 = 17 := advance (g := 2) (r := 1) (j := 5) S2_1_4 (by decide) S2_1_5
lemma S2_3_5 : stage 2 3 5 = 17 := advance (g := 2) (r := 2) (j := 5) S2_2_5 (by decide) S2_2_5
lemma S2_4_5 : stage 2 4 5 = 17 := (skip 2 3 5 (by decide)).trans S2_3_5
lemma S2_5_5 : stage 2 5 5 = 17 := (skip 2 4 5 (by decide)).trans S2_4_5
lemma S2_6_5 : stage 2 6 5 = 17 := (skip 2 5 5 (by decide)).trans S2_5_5
lemma G3_5 : generation 3 5 = 17 := (link 2 5).trans S2_6_5
lemma S3_0_5 : stage 3 0 5 = 17 := G3_5
lemma S3_1_5 : stage 3 1 5 = 17 := advance (g := 3) (r := 0) (j := 5) S3_0_4 (by decide) S3_0_5
lemma S3_2_5 : stage 3 2 5 = 17 := advance (g := 3) (r := 1) (j := 5) S3_1_5 (by decide) S3_1_5
lemma S3_3_5 : stage 3 3 5 = 17 := (skip 3 2 5 (by decide)).trans S3_2_5
lemma S3_4_5 : stage 3 4 5 = 17 := (skip 3 3 5 (by decide)).trans S3_3_5
lemma S3_5_5 : stage 3 5 5 = 17 := (skip 3 4 5 (by decide)).trans S3_4_5
lemma S3_6_5 : stage 3 6 5 = 17 := (skip 3 5 5 (by decide)).trans S3_5_5
lemma G4_5 : generation 4 5 = 17 := (link 3 5).trans S3_6_5
lemma S4_0_5 : stage 4 0 5 = 17 := G4_5
lemma S4_1_5 : stage 4 1 5 = 17 := advance (g := 4) (r := 0) (j := 5) S4_0_5 (by decide) S4_0_5
lemma S4_2_5 : stage 4 2 5 = 17 := (skip 4 1 5 (by decide)).trans S4_1_5
lemma S4_3_5 : stage 4 3 5 = 17 := (skip 4 2 5 (by decide)).trans S4_2_5
lemma S4_4_5 : stage 4 4 5 = 17 := (skip 4 3 5 (by decide)).trans S4_3_5
lemma S4_5_5 : stage 4 5 5 = 17 := (skip 4 4 5 (by decide)).trans S4_4_5
lemma S4_6_5 : stage 4 6 5 = 17 := (skip 4 5 5 (by decide)).trans S4_5_5
lemma G5_5 : generation 5 5 = 17 := (link 4 5).trans S4_6_5
lemma G0_20 : generation 0 20 = 21 := rfl
lemma S0_0_20 : stage 0 0 20 = 21 := G0_20
lemma S0_1_10 : stage 0 1 10 = 21 := advance (g := 0) (r := 0) (j := 10) S0_0_1 (by decide) S0_0_20
lemma S0_2_8 : stage 0 2 8 = 21 := advance (g := 0) (r := 1) (j := 8) S0_1_2 (by decide) S0_1_10
lemma S0_3_7 : stage 0 3 7 = 21 := advance (g := 0) (r := 2) (j := 7) S0_2_3 (by decide) S0_2_8
lemma S0_4_7 : stage 0 4 7 = 21 := advance (g := 0) (r := 3) (j := 7) S0_3_4 (by decide) S0_3_7
lemma S0_5_7 : stage 0 5 7 = 21 := advance (g := 0) (r := 4) (j := 7) S0_4_5 (by decide) S0_4_7
lemma S0_6_7 : stage 0 6 7 = 21 := advance (g := 0) (r := 5) (j := 7) S0_5_6 (by decide) S0_5_7
lemma G0_22 : generation 0 22 = 23 := rfl
lemma S0_0_22 : stage 0 0 22 = 23 := G0_22
lemma S0_1_11 : stage 0 1 11 = 23 := advance (g := 0) (r := 0) (j := 11) S0_0_1 (by decide) S0_0_22
lemma S0_2_9 : stage 0 2 9 = 23 := advance (g := 0) (r := 1) (j := 9) S0_1_2 (by decide) S0_1_11
lemma S0_3_8 : stage 0 3 8 = 23 := advance (g := 0) (r := 2) (j := 8) S0_2_3 (by decide) S0_2_9
lemma S0_4_8 : stage 0 4 8 = 23 := advance (g := 0) (r := 3) (j := 8) S0_3_4 (by decide) S0_3_8
lemma S0_5_8 : stage 0 5 8 = 23 := advance (g := 0) (r := 4) (j := 8) S0_4_5 (by decide) S0_4_8
lemma S0_6_8 : stage 0 6 8 = 23 := advance (g := 0) (r := 5) (j := 8) S0_5_6 (by decide) S0_5_8
lemma S0_7_8 : stage 0 7 8 = 23 := advance (g := 0) (r := 6) (j := 8) S0_6_7 (by decide) S0_6_8
lemma S0_8_8 : stage 0 8 8 = 23 := advance (g := 0) (r := 7) (j := 8) S0_7_8 (by decide) S0_7_8
lemma S0_9_8 : stage 0 9 8 = 23 := (skip 0 8 8 (by decide)).trans S0_8_8
lemma G1_8 : generation 1 8 = 23 := (link 0 8).trans S0_9_8
lemma S1_0_8 : stage 1 0 8 = 23 := G1_8
lemma S1_1_7 : stage 1 1 7 = 23 := advance (g := 1) (r := 0) (j := 7) S1_0_2 (by decide) S1_0_8
lemma S1_2_6 : stage 1 2 6 = 23 := advance (g := 1) (r := 1) (j := 6) S1_1_3 (by decide) S1_1_7
lemma S1_3_6 : stage 1 3 6 = 23 := advance (g := 1) (r := 2) (j := 6) S1_2_4 (by decide) S1_2_6
lemma S1_4_6 : stage 1 4 6 = 23 := advance (g := 1) (r := 3) (j := 6) S1_3_5 (by decide) S1_3_6
lemma G0_24 : generation 0 24 = 25 := rfl
lemma S0_0_24 : stage 0 0 24 = 25 := G0_24
lemma S0_1_12 : stage 0 1 12 = 25 := advance (g := 0) (r := 0) (j := 12) S0_0_1 (by decide) S0_0_24
lemma S0_2_10 : stage 0 2 10 = 25 := advance (g := 0) (r := 1) (j := 10) S0_1_2 (by decide) S0_1_12
lemma S0_3_9 : stage 0 3 9 = 25 := advance (g := 0) (r := 2) (j := 9) S0_2_3 (by decide) S0_2_10
lemma S0_4_9 : stage 0 4 9 = 25 := advance (g := 0) (r := 3) (j := 9) S0_3_4 (by decide) S0_3_9
lemma S0_5_9 : stage 0 5 9 = 25 := advance (g := 0) (r := 4) (j := 9) S0_4_5 (by decide) S0_4_9
lemma S0_6_9 : stage 0 6 9 = 25 := advance (g := 0) (r := 5) (j := 9) S0_5_6 (by decide) S0_5_9
lemma S0_7_9 : stage 0 7 9 = 25 := advance (g := 0) (r := 6) (j := 9) S0_6_7 (by decide) S0_6_9
lemma S0_8_9 : stage 0 8 9 = 25 := advance (g := 0) (r := 7) (j := 9) S0_7_8 (by decide) S0_7_9
lemma G0_30 : generation 0 30 = 31 := rfl
lemma S0_0_30 : stage 0 0 30 = 31 := G0_30
lemma S0_1_15 : stage 0 1 15 = 31 := advance (g := 0) (r := 0) (j := 15) S0_0_1 (by decide) S0_0_30
lemma S0_2_12 : stage 0 2 12 = 31 := advance (g := 0) (r := 1) (j := 12) S0_1_2 (by decide) S0_1_15
lemma S0_3_11 : stage 0 3 11 = 31 := advance (g := 0) (r := 2) (j := 11) S0_2_3 (by decide) S0_2_12
lemma S0_4_10 : stage 0 4 10 = 31 := advance (g := 0) (r := 3) (j := 10) S0_3_4 (by decide) S0_3_11
lemma S0_5_10 : stage 0 5 10 = 31 := advance (g := 0) (r := 4) (j := 10) S0_4_5 (by decide) S0_4_10
lemma S0_6_10 : stage 0 6 10 = 31 := advance (g := 0) (r := 5) (j := 10) S0_5_6 (by decide) S0_5_10
lemma S0_7_10 : stage 0 7 10 = 31 := advance (g := 0) (r := 6) (j := 10) S0_6_7 (by decide) S0_6_10
lemma S0_8_10 : stage 0 8 10 = 31 := advance (g := 0) (r := 7) (j := 10) S0_7_8 (by decide) S0_7_10
lemma S0_9_10 : stage 0 9 10 = 31 := advance (g := 0) (r := 8) (j := 10) S0_8_9 (by decide) S0_8_10
lemma S0_10_10 : stage 0 10 10 = 31 := advance (g := 0) (r := 9) (j := 10) S0_9_10 (by decide) S0_9_10
lemma S0_11_10 : stage 0 11 10 = 31 := (skip 0 10 10 (by decide)).trans S0_10_10
lemma G1_10 : generation 1 10 = 31 := (link 0 10).trans S0_11_10
lemma S1_0_10 : stage 1 0 10 = 31 := G1_10
lemma S1_1_8 : stage 1 1 8 = 31 := advance (g := 1) (r := 0) (j := 8) S1_0_2 (by decide) S1_0_10
lemma S1_2_7 : stage 1 2 7 = 31 := advance (g := 1) (r := 1) (j := 7) S1_1_3 (by decide) S1_1_8
lemma S1_3_7 : stage 1 3 7 = 31 := advance (g := 1) (r := 2) (j := 7) S1_2_4 (by decide) S1_2_7
lemma S1_4_7 : stage 1 4 7 = 31 := advance (g := 1) (r := 3) (j := 7) S1_3_5 (by decide) S1_3_7
lemma S1_5_7 : stage 1 5 7 = 31 := advance (g := 1) (r := 4) (j := 7) S1_4_6 (by decide) S1_4_7
lemma S1_6_7 : stage 1 6 7 = 31 := advance (g := 1) (r := 5) (j := 7) S1_5_7 (by decide) S1_5_7
lemma S1_7_7 : stage 1 7 7 = 31 := (skip 1 6 7 (by decide)).trans S1_6_7
lemma S1_8_7 : stage 1 8 7 = 31 := (skip 1 7 7 (by decide)).trans S1_7_7
lemma G2_7 : generation 2 7 = 31 := (link 1 7).trans S1_8_7
lemma S2_0_7 : stage 2 0 7 = 31 := G2_7
lemma S2_1_6 : stage 2 1 6 = 31 := advance (g := 2) (r := 0) (j := 6) S2_0_3 (by decide) S2_0_7
lemma S2_2_6 : stage 2 2 6 = 31 := advance (g := 2) (r := 1) (j := 6) S2_1_4 (by decide) S2_1_6
lemma S2_3_6 : stage 2 3 6 = 31 := advance (g := 2) (r := 2) (j := 6) S2_2_5 (by decide) S2_2_6
lemma S2_4_6 : stage 2 4 6 = 31 := advance (g := 2) (r := 3) (j := 6) S2_3_6 (by decide) S2_3_6
lemma S2_5_6 : stage 2 5 6 = 31 := (skip 2 4 6 (by decide)).trans S2_4_6
lemma S2_6_6 : stage 2 6 6 = 31 := (skip 2 5 6 (by decide)).trans S2_5_6
lemma S2_7_6 : stage 2 7 6 = 31 := (skip 2 6 6 (by decide)).trans S2_6_6
lemma G3_6 : generation 3 6 = 31 := (link 2 6).trans S2_7_6
lemma S3_0_6 : stage 3 0 6 = 31 := G3_6
lemma S3_1_6 : stage 3 1 6 = 31 := advance (g := 3) (r := 0) (j := 6) S3_0_4 (by decide) S3_0_6
lemma S3_2_6 : stage 3 2 6 = 31 := advance (g := 3) (r := 1) (j := 6) S3_1_5 (by decide) S3_1_6
lemma S3_3_6 : stage 3 3 6 = 31 := advance (g := 3) (r := 2) (j := 6) S3_2_6 (by decide) S3_2_6
lemma S3_4_6 : stage 3 4 6 = 31 := (skip 3 3 6 (by decide)).trans S3_3_6
lemma S3_5_6 : stage 3 5 6 = 31 := (skip 3 4 6 (by decide)).trans S3_4_6
lemma S3_6_6 : stage 3 6 6 = 31 := (skip 3 5 6 (by decide)).trans S3_5_6
lemma S3_7_6 : stage 3 7 6 = 31 := (skip 3 6 6 (by decide)).trans S3_6_6
lemma G4_6 : generation 4 6 = 31 := (link 3 6).trans S3_7_6
lemma S4_0_6 : stage 4 0 6 = 31 := G4_6
lemma S4_1_6 : stage 4 1 6 = 31 := advance (g := 4) (r := 0) (j := 6) S4_0_5 (by decide) S4_0_6
lemma S4_2_6 : stage 4 2 6 = 31 := advance (g := 4) (r := 1) (j := 6) S4_1_6 (by decide) S4_1_6
lemma S4_3_6 : stage 4 3 6 = 31 := (skip 4 2 6 (by decide)).trans S4_2_6
lemma S4_4_6 : stage 4 4 6 = 31 := (skip 4 3 6 (by decide)).trans S4_3_6
lemma S4_5_6 : stage 4 5 6 = 31 := (skip 4 4 6 (by decide)).trans S4_4_6
lemma S4_6_6 : stage 4 6 6 = 31 := (skip 4 5 6 (by decide)).trans S4_5_6
lemma S4_7_6 : stage 4 7 6 = 31 := (skip 4 6 6 (by decide)).trans S4_6_6
lemma G5_6 : generation 5 6 = 31 := (link 4 6).trans S4_7_6
lemma S5_0_6 : stage 5 0 6 = 31 := G5_6
lemma S5_1_6 : stage 5 1 6 = 31 := advance (g := 5) (r := 0) (j := 6) S5_0_6 (by decide) S5_0_6
lemma S5_2_6 : stage 5 2 6 = 31 := (skip 5 1 6 (by decide)).trans S5_1_6
lemma S5_3_6 : stage 5 3 6 = 31 := (skip 5 2 6 (by decide)).trans S5_2_6
lemma S5_4_6 : stage 5 4 6 = 31 := (skip 5 3 6 (by decide)).trans S5_3_6
lemma S5_5_6 : stage 5 5 6 = 31 := (skip 5 4 6 (by decide)).trans S5_4_6
lemma S5_6_6 : stage 5 6 6 = 31 := (skip 5 5 6 (by decide)).trans S5_5_6
lemma S5_7_6 : stage 5 7 6 = 31 := (skip 5 6 6 (by decide)).trans S5_6_6
lemma G6_6 : generation 6 6 = 31 := (link 5 6).trans S5_7_6
lemma G0_34 : generation 0 34 = 35 := rfl
lemma S0_0_34 : stage 0 0 34 = 35 := G0_34
lemma S0_1_17 : stage 0 1 17 = 35 := advance (g := 0) (r := 0) (j := 17) S0_0_1 (by decide) S0_0_34
lemma S0_2_14 : stage 0 2 14 = 35 := advance (g := 0) (r := 1) (j := 14) S0_1_2 (by decide) S0_1_17
lemma S0_3_12 : stage 0 3 12 = 35 := advance (g := 0) (r := 2) (j := 12) S0_2_3 (by decide) S0_2_14
lemma S0_4_11 : stage 0 4 11 = 35 := advance (g := 0) (r := 3) (j := 11) S0_3_4 (by decide) S0_3_12
lemma S0_5_11 : stage 0 5 11 = 35 := advance (g := 0) (r := 4) (j := 11) S0_4_5 (by decide) S0_4_11
lemma S0_6_11 : stage 0 6 11 = 35 := advance (g := 0) (r := 5) (j := 11) S0_5_6 (by decide) S0_5_11
lemma S0_7_11 : stage 0 7 11 = 35 := advance (g := 0) (r := 6) (j := 11) S0_6_7 (by decide) S0_6_11
lemma S0_8_11 : stage 0 8 11 = 35 := advance (g := 0) (r := 7) (j := 11) S0_7_8 (by decide) S0_7_11
lemma S0_9_11 : stage 0 9 11 = 35 := advance (g := 0) (r := 8) (j := 11) S0_8_9 (by decide) S0_8_11
lemma S0_10_11 : stage 0 10 11 = 35 := advance (g := 0) (r := 9) (j := 11) S0_9_10 (by decide) S0_9_11
lemma S0_11_11 : stage 0 11 11 = 35 := advance (g := 0) (r := 10) (j := 11) S0_10_11 (by decide) S0_10_11
lemma S0_12_11 : stage 0 12 11 = 35 := (skip 0 11 11 (by decide)).trans S0_11_11
lemma G1_11 : generation 1 11 = 35 := (link 0 11).trans S0_12_11
lemma S1_0_11 : stage 1 0 11 = 35 := G1_11
lemma S1_1_9 : stage 1 1 9 = 35 := advance (g := 1) (r := 0) (j := 9) S1_0_2 (by decide) S1_0_11
lemma S1_2_8 : stage 1 2 8 = 35 := advance (g := 1) (r := 1) (j := 8) S1_1_3 (by decide) S1_1_9
lemma S1_3_8 : stage 1 3 8 = 35 := advance (g := 1) (r := 2) (j := 8) S1_2_4 (by decide) S1_2_8
lemma S1_4_8 : stage 1 4 8 = 35 := advance (g := 1) (r := 3) (j := 8) S1_3_5 (by decide) S1_3_8
lemma S1_5_8 : stage 1 5 8 = 35 := advance (g := 1) (r := 4) (j := 8) S1_4_6 (by decide) S1_4_8
lemma S1_6_8 : stage 1 6 8 = 35 := advance (g := 1) (r := 5) (j := 8) S1_5_7 (by decide) S1_5_8
lemma S1_7_8 : stage 1 7 8 = 35 := advance (g := 1) (r := 6) (j := 8) S1_6_8 (by decide) S1_6_8
lemma S1_8_8 : stage 1 8 8 = 35 := (skip 1 7 8 (by decide)).trans S1_7_8
lemma S1_9_8 : stage 1 9 8 = 35 := (skip 1 8 8 (by decide)).trans S1_8_8
lemma G2_8 : generation 2 8 = 35 := (link 1 8).trans S1_9_8
lemma S2_0_8 : stage 2 0 8 = 35 := G2_8
lemma S2_1_7 : stage 2 1 7 = 35 := advance (g := 2) (r := 0) (j := 7) S2_0_3 (by decide) S2_0_8
lemma S2_2_7 : stage 2 2 7 = 35 := advance (g := 2) (r := 1) (j := 7) S2_1_4 (by decide) S2_1_7
lemma S2_3_7 : stage 2 3 7 = 35 := advance (g := 2) (r := 2) (j := 7) S2_2_5 (by decide) S2_2_7
lemma S2_4_7 : stage 2 4 7 = 35 := advance (g := 2) (r := 3) (j := 7) S2_3_6 (by decide) S2_3_7
lemma S2_5_7 : stage 2 5 7 = 35 := advance (g := 2) (r := 4) (j := 7) S2_4_7 (by decide) S2_4_7
lemma S2_6_7 : stage 2 6 7 = 35 := (skip 2 5 7 (by decide)).trans S2_5_7
lemma S2_7_7 : stage 2 7 7 = 35 := (skip 2 6 7 (by decide)).trans S2_6_7
lemma S2_8_7 : stage 2 8 7 = 35 := (skip 2 7 7 (by decide)).trans S2_7_7
lemma G3_7 : generation 3 7 = 35 := (link 2 7).trans S2_8_7
lemma S3_0_7 : stage 3 0 7 = 35 := G3_7
lemma S3_1_7 : stage 3 1 7 = 35 := advance (g := 3) (r := 0) (j := 7) S3_0_4 (by decide) S3_0_7
lemma S3_2_7 : stage 3 2 7 = 35 := advance (g := 3) (r := 1) (j := 7) S3_1_5 (by decide) S3_1_7
lemma S3_3_7 : stage 3 3 7 = 35 := advance (g := 3) (r := 2) (j := 7) S3_2_6 (by decide) S3_2_7
lemma S3_4_7 : stage 3 4 7 = 35 := advance (g := 3) (r := 3) (j := 7) S3_3_7 (by decide) S3_3_7
lemma S3_5_7 : stage 3 5 7 = 35 := (skip 3 4 7 (by decide)).trans S3_4_7
lemma S3_6_7 : stage 3 6 7 = 35 := (skip 3 5 7 (by decide)).trans S3_5_7
lemma S3_7_7 : stage 3 7 7 = 35 := (skip 3 6 7 (by decide)).trans S3_6_7
lemma S3_8_7 : stage 3 8 7 = 35 := (skip 3 7 7 (by decide)).trans S3_7_7
lemma G4_7 : generation 4 7 = 35 := (link 3 7).trans S3_8_7
lemma S4_0_7 : stage 4 0 7 = 35 := G4_7
lemma S4_1_7 : stage 4 1 7 = 35 := advance (g := 4) (r := 0) (j := 7) S4_0_5 (by decide) S4_0_7
lemma S4_2_7 : stage 4 2 7 = 35 := advance (g := 4) (r := 1) (j := 7) S4_1_6 (by decide) S4_1_7
lemma S4_3_7 : stage 4 3 7 = 35 := advance (g := 4) (r := 2) (j := 7) S4_2_7 (by decide) S4_2_7
lemma S4_4_7 : stage 4 4 7 = 35 := (skip 4 3 7 (by decide)).trans S4_3_7
lemma S4_5_7 : stage 4 5 7 = 35 := (skip 4 4 7 (by decide)).trans S4_4_7
lemma S4_6_7 : stage 4 6 7 = 35 := (skip 4 5 7 (by decide)).trans S4_5_7
lemma S4_7_7 : stage 4 7 7 = 35 := (skip 4 6 7 (by decide)).trans S4_6_7
lemma S4_8_7 : stage 4 8 7 = 35 := (skip 4 7 7 (by decide)).trans S4_7_7
lemma G5_7 : generation 5 7 = 35 := (link 4 7).trans S4_8_7
lemma S5_0_7 : stage 5 0 7 = 35 := G5_7
lemma S5_1_7 : stage 5 1 7 = 35 := advance (g := 5) (r := 0) (j := 7) S5_0_6 (by decide) S5_0_7
lemma S5_2_7 : stage 5 2 7 = 35 := advance (g := 5) (r := 1) (j := 7) S5_1_7 (by decide) S5_1_7
lemma S5_3_7 : stage 5 3 7 = 35 := (skip 5 2 7 (by decide)).trans S5_2_7
lemma S5_4_7 : stage 5 4 7 = 35 := (skip 5 3 7 (by decide)).trans S5_3_7
lemma S5_5_7 : stage 5 5 7 = 35 := (skip 5 4 7 (by decide)).trans S5_4_7
lemma S5_6_7 : stage 5 6 7 = 35 := (skip 5 5 7 (by decide)).trans S5_5_7
lemma S5_7_7 : stage 5 7 7 = 35 := (skip 5 6 7 (by decide)).trans S5_6_7
lemma S5_8_7 : stage 5 8 7 = 35 := (skip 5 7 7 (by decide)).trans S5_7_7
lemma G6_7 : generation 6 7 = 35 := (link 5 7).trans S5_8_7
lemma S6_0_7 : stage 6 0 7 = 35 := G6_7
lemma S6_1_7 : stage 6 1 7 = 35 := advance (g := 6) (r := 0) (j := 7) S6_0_7 (by decide) S6_0_7
lemma S6_2_7 : stage 6 2 7 = 35 := (skip 6 1 7 (by decide)).trans S6_1_7
lemma S6_3_7 : stage 6 3 7 = 35 := (skip 6 2 7 (by decide)).trans S6_2_7
lemma S6_4_7 : stage 6 4 7 = 35 := (skip 6 3 7 (by decide)).trans S6_3_7
lemma S6_5_7 : stage 6 5 7 = 35 := (skip 6 4 7 (by decide)).trans S6_4_7
lemma S6_6_7 : stage 6 6 7 = 35 := (skip 6 5 7 (by decide)).trans S6_5_7
lemma S6_7_7 : stage 6 7 7 = 35 := (skip 6 6 7 (by decide)).trans S6_6_7
lemma S6_8_7 : stage 6 8 7 = 35 := (skip 6 7 7 (by decide)).trans S6_7_7
lemma G7_7 : generation 7 7 = 35 := (link 6 7).trans S6_8_7
lemma G0_40 : generation 0 40 = 41 := rfl
lemma S0_0_40 : stage 0 0 40 = 41 := G0_40
lemma S0_1_20 : stage 0 1 20 = 41 := advance (g := 0) (r := 0) (j := 20) S0_0_1 (by decide) S0_0_40
lemma S0_2_16 : stage 0 2 16 = 41 := advance (g := 0) (r := 1) (j := 16) S0_1_2 (by decide) S0_1_20
lemma S0_3_14 : stage 0 3 14 = 41 := advance (g := 0) (r := 2) (j := 14) S0_2_3 (by decide) S0_2_16
lemma S0_4_13 : stage 0 4 13 = 41 := advance (g := 0) (r := 3) (j := 13) S0_3_4 (by decide) S0_3_14
lemma S0_5_12 : stage 0 5 12 = 41 := advance (g := 0) (r := 4) (j := 12) S0_4_5 (by decide) S0_4_13
lemma S0_6_12 : stage 0 6 12 = 41 := advance (g := 0) (r := 5) (j := 12) S0_5_6 (by decide) S0_5_12
lemma S0_7_12 : stage 0 7 12 = 41 := advance (g := 0) (r := 6) (j := 12) S0_6_7 (by decide) S0_6_12
lemma S0_8_12 : stage 0 8 12 = 41 := advance (g := 0) (r := 7) (j := 12) S0_7_8 (by decide) S0_7_12
lemma S0_9_12 : stage 0 9 12 = 41 := advance (g := 0) (r := 8) (j := 12) S0_8_9 (by decide) S0_8_12
lemma S0_10_12 : stage 0 10 12 = 41 := advance (g := 0) (r := 9) (j := 12) S0_9_10 (by decide) S0_9_12
lemma S0_11_12 : stage 0 11 12 = 41 := advance (g := 0) (r := 10) (j := 12) S0_10_11 (by decide) S0_10_12
lemma S0_12_12 : stage 0 12 12 = 41 := advance (g := 0) (r := 11) (j := 12) S0_11_12 (by decide) S0_11_12
lemma S0_13_12 : stage 0 13 12 = 41 := (skip 0 12 12 (by decide)).trans S0_12_12
lemma G1_12 : generation 1 12 = 41 := (link 0 12).trans S0_13_12
lemma S1_0_12 : stage 1 0 12 = 41 := G1_12
lemma S1_1_10 : stage 1 1 10 = 41 := advance (g := 1) (r := 0) (j := 10) S1_0_2 (by decide) S1_0_12
lemma S1_2_9 : stage 1 2 9 = 41 := advance (g := 1) (r := 1) (j := 9) S1_1_3 (by decide) S1_1_10
lemma S1_3_9 : stage 1 3 9 = 41 := advance (g := 1) (r := 2) (j := 9) S1_2_4 (by decide) S1_2_9
lemma S1_4_9 : stage 1 4 9 = 41 := advance (g := 1) (r := 3) (j := 9) S1_3_5 (by decide) S1_3_9
lemma S1_5_9 : stage 1 5 9 = 41 := advance (g := 1) (r := 4) (j := 9) S1_4_6 (by decide) S1_4_9
lemma S1_6_9 : stage 1 6 9 = 41 := advance (g := 1) (r := 5) (j := 9) S1_5_7 (by decide) S1_5_9
lemma S1_7_9 : stage 1 7 9 = 41 := advance (g := 1) (r := 6) (j := 9) S1_6_8 (by decide) S1_6_9
lemma S1_8_9 : stage 1 8 9 = 41 := advance (g := 1) (r := 7) (j := 9) S1_7_9 (by decide) S1_7_9
lemma S1_9_9 : stage 1 9 9 = 41 := (skip 1 8 9 (by decide)).trans S1_8_9
lemma S1_10_9 : stage 1 10 9 = 41 := (skip 1 9 9 (by decide)).trans S1_9_9
lemma G2_9 : generation 2 9 = 41 := (link 1 9).trans S1_10_9
lemma S2_0_9 : stage 2 0 9 = 41 := G2_9
lemma S2_1_8 : stage 2 1 8 = 41 := advance (g := 2) (r := 0) (j := 8) S2_0_3 (by decide) S2_0_9
lemma S2_2_8 : stage 2 2 8 = 41 := advance (g := 2) (r := 1) (j := 8) S2_1_4 (by decide) S2_1_8
lemma S2_3_8 : stage 2 3 8 = 41 := advance (g := 2) (r := 2) (j := 8) S2_2_5 (by decide) S2_2_8
lemma S2_4_8 : stage 2 4 8 = 41 := advance (g := 2) (r := 3) (j := 8) S2_3_6 (by decide) S2_3_8
lemma S2_5_8 : stage 2 5 8 = 41 := advance (g := 2) (r := 4) (j := 8) S2_4_7 (by decide) S2_4_8
lemma S2_6_8 : stage 2 6 8 = 41 := advance (g := 2) (r := 5) (j := 8) S2_5_8 (by decide) S2_5_8
lemma S2_7_8 : stage 2 7 8 = 41 := (skip 2 6 8 (by decide)).trans S2_6_8
lemma S2_8_8 : stage 2 8 8 = 41 := (skip 2 7 8 (by decide)).trans S2_7_8
lemma S2_9_8 : stage 2 9 8 = 41 := (skip 2 8 8 (by decide)).trans S2_8_8
lemma G3_8 : generation 3 8 = 41 := (link 2 8).trans S2_9_8
lemma S3_0_8 : stage 3 0 8 = 41 := G3_8
lemma S3_1_8 : stage 3 1 8 = 41 := advance (g := 3) (r := 0) (j := 8) S3_0_4 (by decide) S3_0_8
lemma S3_2_8 : stage 3 2 8 = 41 := advance (g := 3) (r := 1) (j := 8) S3_1_5 (by decide) S3_1_8
lemma S3_3_8 : stage 3 3 8 = 41 := advance (g := 3) (r := 2) (j := 8) S3_2_6 (by decide) S3_2_8
lemma S3_4_8 : stage 3 4 8 = 41 := advance (g := 3) (r := 3) (j := 8) S3_3_7 (by decide) S3_3_8
lemma S3_5_8 : stage 3 5 8 = 41 := advance (g := 3) (r := 4) (j := 8) S3_4_8 (by decide) S3_4_8
lemma S3_6_8 : stage 3 6 8 = 41 := (skip 3 5 8 (by decide)).trans S3_5_8
lemma S3_7_8 : stage 3 7 8 = 41 := (skip 3 6 8 (by decide)).trans S3_6_8
lemma S3_8_8 : stage 3 8 8 = 41 := (skip 3 7 8 (by decide)).trans S3_7_8
lemma S3_9_8 : stage 3 9 8 = 41 := (skip 3 8 8 (by decide)).trans S3_8_8
lemma G4_8 : generation 4 8 = 41 := (link 3 8).trans S3_9_8
lemma S4_0_8 : stage 4 0 8 = 41 := G4_8
lemma S4_1_8 : stage 4 1 8 = 41 := advance (g := 4) (r := 0) (j := 8) S4_0_5 (by decide) S4_0_8
lemma S4_2_8 : stage 4 2 8 = 41 := advance (g := 4) (r := 1) (j := 8) S4_1_6 (by decide) S4_1_8
lemma S4_3_8 : stage 4 3 8 = 41 := advance (g := 4) (r := 2) (j := 8) S4_2_7 (by decide) S4_2_8
lemma S4_4_8 : stage 4 4 8 = 41 := advance (g := 4) (r := 3) (j := 8) S4_3_8 (by decide) S4_3_8
lemma S4_5_8 : stage 4 5 8 = 41 := (skip 4 4 8 (by decide)).trans S4_4_8
lemma S4_6_8 : stage 4 6 8 = 41 := (skip 4 5 8 (by decide)).trans S4_5_8
lemma S4_7_8 : stage 4 7 8 = 41 := (skip 4 6 8 (by decide)).trans S4_6_8
lemma S4_8_8 : stage 4 8 8 = 41 := (skip 4 7 8 (by decide)).trans S4_7_8
lemma S4_9_8 : stage 4 9 8 = 41 := (skip 4 8 8 (by decide)).trans S4_8_8
lemma G5_8 : generation 5 8 = 41 := (link 4 8).trans S4_9_8
lemma S5_0_8 : stage 5 0 8 = 41 := G5_8
lemma S5_1_8 : stage 5 1 8 = 41 := advance (g := 5) (r := 0) (j := 8) S5_0_6 (by decide) S5_0_8
lemma S5_2_8 : stage 5 2 8 = 41 := advance (g := 5) (r := 1) (j := 8) S5_1_7 (by decide) S5_1_8
lemma S5_3_8 : stage 5 3 8 = 41 := advance (g := 5) (r := 2) (j := 8) S5_2_8 (by decide) S5_2_8
lemma S5_4_8 : stage 5 4 8 = 41 := (skip 5 3 8 (by decide)).trans S5_3_8
lemma S5_5_8 : stage 5 5 8 = 41 := (skip 5 4 8 (by decide)).trans S5_4_8
lemma S5_6_8 : stage 5 6 8 = 41 := (skip 5 5 8 (by decide)).trans S5_5_8
lemma S5_7_8 : stage 5 7 8 = 41 := (skip 5 6 8 (by decide)).trans S5_6_8
lemma S5_8_8 : stage 5 8 8 = 41 := (skip 5 7 8 (by decide)).trans S5_7_8
lemma S5_9_8 : stage 5 9 8 = 41 := (skip 5 8 8 (by decide)).trans S5_8_8
lemma G6_8 : generation 6 8 = 41 := (link 5 8).trans S5_9_8
lemma S6_0_8 : stage 6 0 8 = 41 := G6_8
lemma S6_1_8 : stage 6 1 8 = 41 := advance (g := 6) (r := 0) (j := 8) S6_0_7 (by decide) S6_0_8
lemma S6_2_8 : stage 6 2 8 = 41 := advance (g := 6) (r := 1) (j := 8) S6_1_8 (by decide) S6_1_8
lemma S6_3_8 : stage 6 3 8 = 41 := (skip 6 2 8 (by decide)).trans S6_2_8
lemma S6_4_8 : stage 6 4 8 = 41 := (skip 6 3 8 (by decide)).trans S6_3_8
lemma S6_5_8 : stage 6 5 8 = 41 := (skip 6 4 8 (by decide)).trans S6_4_8
lemma S6_6_8 : stage 6 6 8 = 41 := (skip 6 5 8 (by decide)).trans S6_5_8
lemma S6_7_8 : stage 6 7 8 = 41 := (skip 6 6 8 (by decide)).trans S6_6_8
lemma S6_8_8 : stage 6 8 8 = 41 := (skip 6 7 8 (by decide)).trans S6_7_8
lemma S6_9_8 : stage 6 9 8 = 41 := (skip 6 8 8 (by decide)).trans S6_8_8
lemma G7_8 : generation 7 8 = 41 := (link 6 8).trans S6_9_8
lemma S7_0_8 : stage 7 0 8 = 41 := G7_8
lemma S7_1_8 : stage 7 1 8 = 41 := advance (g := 7) (r := 0) (j := 8) S7_0_8 (by decide) S7_0_8
lemma S7_2_8 : stage 7 2 8 = 41 := (skip 7 1 8 (by decide)).trans S7_1_8
lemma S7_3_8 : stage 7 3 8 = 41 := (skip 7 2 8 (by decide)).trans S7_2_8
lemma S7_4_8 : stage 7 4 8 = 41 := (skip 7 3 8 (by decide)).trans S7_3_8
lemma S7_5_8 : stage 7 5 8 = 41 := (skip 7 4 8 (by decide)).trans S7_4_8
lemma S7_6_8 : stage 7 6 8 = 41 := (skip 7 5 8 (by decide)).trans S7_5_8
lemma S7_7_8 : stage 7 7 8 = 41 := (skip 7 6 8 (by decide)).trans S7_6_8
lemma S7_8_8 : stage 7 8 8 = 41 := (skip 7 7 8 (by decide)).trans S7_7_8
lemma S7_9_8 : stage 7 9 8 = 41 := (skip 7 8 8 (by decide)).trans S7_8_8
lemma G8_8 : generation 8 8 = 41 := (link 7 8).trans S7_9_8
lemma G0_42 : generation 0 42 = 43 := rfl
lemma S0_0_42 : stage 0 0 42 = 43 := G0_42
lemma S0_1_21 : stage 0 1 21 = 43 := advance (g := 0) (r := 0) (j := 21) S0_0_1 (by decide) S0_0_42
lemma S0_2_17 : stage 0 2 17 = 43 := advance (g := 0) (r := 1) (j := 17) S0_1_2 (by decide) S0_1_21
lemma S0_3_15 : stage 0 3 15 = 43 := advance (g := 0) (r := 2) (j := 15) S0_2_3 (by decide) S0_2_17
lemma S0_4_14 : stage 0 4 14 = 43 := advance (g := 0) (r := 3) (j := 14) S0_3_4 (by decide) S0_3_15
lemma S0_5_13 : stage 0 5 13 = 43 := advance (g := 0) (r := 4) (j := 13) S0_4_5 (by decide) S0_4_14
lemma S0_6_13 : stage 0 6 13 = 43 := advance (g := 0) (r := 5) (j := 13) S0_5_6 (by decide) S0_5_13
lemma S0_7_13 : stage 0 7 13 = 43 := advance (g := 0) (r := 6) (j := 13) S0_6_7 (by decide) S0_6_13
lemma S0_8_13 : stage 0 8 13 = 43 := advance (g := 0) (r := 7) (j := 13) S0_7_8 (by decide) S0_7_13
lemma S0_9_13 : stage 0 9 13 = 43 := advance (g := 0) (r := 8) (j := 13) S0_8_9 (by decide) S0_8_13
lemma S0_10_13 : stage 0 10 13 = 43 := advance (g := 0) (r := 9) (j := 13) S0_9_10 (by decide) S0_9_13
lemma S0_11_13 : stage 0 11 13 = 43 := advance (g := 0) (r := 10) (j := 13) S0_10_11 (by decide) S0_10_13
lemma S0_12_13 : stage 0 12 13 = 43 := advance (g := 0) (r := 11) (j := 13) S0_11_12 (by decide) S0_11_13
lemma S0_13_13 : stage 0 13 13 = 43 := advance (g := 0) (r := 12) (j := 13) S0_12_13 (by decide) S0_12_13
lemma S0_14_13 : stage 0 14 13 = 43 := (skip 0 13 13 (by decide)).trans S0_13_13
lemma G1_13 : generation 1 13 = 43 := (link 0 13).trans S0_14_13
lemma S1_0_13 : stage 1 0 13 = 43 := G1_13
lemma S1_1_11 : stage 1 1 11 = 43 := advance (g := 1) (r := 0) (j := 11) S1_0_2 (by decide) S1_0_13
lemma S1_2_10 : stage 1 2 10 = 43 := advance (g := 1) (r := 1) (j := 10) S1_1_3 (by decide) S1_1_11
lemma S1_3_10 : stage 1 3 10 = 43 := advance (g := 1) (r := 2) (j := 10) S1_2_4 (by decide) S1_2_10
lemma S1_4_10 : stage 1 4 10 = 43 := advance (g := 1) (r := 3) (j := 10) S1_3_5 (by decide) S1_3_10
lemma S1_5_10 : stage 1 5 10 = 43 := advance (g := 1) (r := 4) (j := 10) S1_4_6 (by decide) S1_4_10
lemma S1_6_10 : stage 1 6 10 = 43 := advance (g := 1) (r := 5) (j := 10) S1_5_7 (by decide) S1_5_10
lemma S1_7_10 : stage 1 7 10 = 43 := advance (g := 1) (r := 6) (j := 10) S1_6_8 (by decide) S1_6_10
lemma S1_8_10 : stage 1 8 10 = 43 := advance (g := 1) (r := 7) (j := 10) S1_7_9 (by decide) S1_7_10
lemma S1_9_10 : stage 1 9 10 = 43 := advance (g := 1) (r := 8) (j := 10) S1_8_10 (by decide) S1_8_10
lemma S1_10_10 : stage 1 10 10 = 43 := (skip 1 9 10 (by decide)).trans S1_9_10
lemma S1_11_10 : stage 1 11 10 = 43 := (skip 1 10 10 (by decide)).trans S1_10_10
lemma G2_10 : generation 2 10 = 43 := (link 1 10).trans S1_11_10
lemma S2_0_10 : stage 2 0 10 = 43 := G2_10
lemma S2_1_9 : stage 2 1 9 = 43 := advance (g := 2) (r := 0) (j := 9) S2_0_3 (by decide) S2_0_10
lemma S2_2_9 : stage 2 2 9 = 43 := advance (g := 2) (r := 1) (j := 9) S2_1_4 (by decide) S2_1_9
lemma S2_3_9 : stage 2 3 9 = 43 := advance (g := 2) (r := 2) (j := 9) S2_2_5 (by decide) S2_2_9
lemma S2_4_9 : stage 2 4 9 = 43 := advance (g := 2) (r := 3) (j := 9) S2_3_6 (by decide) S2_3_9
lemma S2_5_9 : stage 2 5 9 = 43 := advance (g := 2) (r := 4) (j := 9) S2_4_7 (by decide) S2_4_9
lemma S2_6_9 : stage 2 6 9 = 43 := advance (g := 2) (r := 5) (j := 9) S2_5_8 (by decide) S2_5_9
lemma S2_7_9 : stage 2 7 9 = 43 := advance (g := 2) (r := 6) (j := 9) S2_6_9 (by decide) S2_6_9
lemma S2_8_9 : stage 2 8 9 = 43 := (skip 2 7 9 (by decide)).trans S2_7_9
lemma S2_9_9 : stage 2 9 9 = 43 := (skip 2 8 9 (by decide)).trans S2_8_9
lemma S2_10_9 : stage 2 10 9 = 43 := (skip 2 9 9 (by decide)).trans S2_9_9
lemma G3_9 : generation 3 9 = 43 := (link 2 9).trans S2_10_9
lemma S3_0_9 : stage 3 0 9 = 43 := G3_9
lemma S3_1_9 : stage 3 1 9 = 43 := advance (g := 3) (r := 0) (j := 9) S3_0_4 (by decide) S3_0_9
lemma S3_2_9 : stage 3 2 9 = 43 := advance (g := 3) (r := 1) (j := 9) S3_1_5 (by decide) S3_1_9
lemma S3_3_9 : stage 3 3 9 = 43 := advance (g := 3) (r := 2) (j := 9) S3_2_6 (by decide) S3_2_9
lemma S3_4_9 : stage 3 4 9 = 43 := advance (g := 3) (r := 3) (j := 9) S3_3_7 (by decide) S3_3_9
lemma S3_5_9 : stage 3 5 9 = 43 := advance (g := 3) (r := 4) (j := 9) S3_4_8 (by decide) S3_4_9
lemma S3_6_9 : stage 3 6 9 = 43 := advance (g := 3) (r := 5) (j := 9) S3_5_9 (by decide) S3_5_9
lemma S3_7_9 : stage 3 7 9 = 43 := (skip 3 6 9 (by decide)).trans S3_6_9
lemma S3_8_9 : stage 3 8 9 = 43 := (skip 3 7 9 (by decide)).trans S3_7_9
lemma S3_9_9 : stage 3 9 9 = 43 := (skip 3 8 9 (by decide)).trans S3_8_9
lemma S3_10_9 : stage 3 10 9 = 43 := (skip 3 9 9 (by decide)).trans S3_9_9
lemma G4_9 : generation 4 9 = 43 := (link 3 9).trans S3_10_9
lemma S4_0_9 : stage 4 0 9 = 43 := G4_9
lemma S4_1_9 : stage 4 1 9 = 43 := advance (g := 4) (r := 0) (j := 9) S4_0_5 (by decide) S4_0_9
lemma S4_2_9 : stage 4 2 9 = 43 := advance (g := 4) (r := 1) (j := 9) S4_1_6 (by decide) S4_1_9
lemma S4_3_9 : stage 4 3 9 = 43 := advance (g := 4) (r := 2) (j := 9) S4_2_7 (by decide) S4_2_9
lemma S4_4_9 : stage 4 4 9 = 43 := advance (g := 4) (r := 3) (j := 9) S4_3_8 (by decide) S4_3_9
lemma S4_5_9 : stage 4 5 9 = 43 := advance (g := 4) (r := 4) (j := 9) S4_4_9 (by decide) S4_4_9
lemma S4_6_9 : stage 4 6 9 = 43 := (skip 4 5 9 (by decide)).trans S4_5_9
lemma S4_7_9 : stage 4 7 9 = 43 := (skip 4 6 9 (by decide)).trans S4_6_9
lemma S4_8_9 : stage 4 8 9 = 43 := (skip 4 7 9 (by decide)).trans S4_7_9
lemma S4_9_9 : stage 4 9 9 = 43 := (skip 4 8 9 (by decide)).trans S4_8_9
lemma S4_10_9 : stage 4 10 9 = 43 := (skip 4 9 9 (by decide)).trans S4_9_9
lemma G5_9 : generation 5 9 = 43 := (link 4 9).trans S4_10_9
lemma S5_0_9 : stage 5 0 9 = 43 := G5_9
lemma S5_1_9 : stage 5 1 9 = 43 := advance (g := 5) (r := 0) (j := 9) S5_0_6 (by decide) S5_0_9
lemma S5_2_9 : stage 5 2 9 = 43 := advance (g := 5) (r := 1) (j := 9) S5_1_7 (by decide) S5_1_9
lemma S5_3_9 : stage 5 3 9 = 43 := advance (g := 5) (r := 2) (j := 9) S5_2_8 (by decide) S5_2_9
lemma S5_4_9 : stage 5 4 9 = 43 := advance (g := 5) (r := 3) (j := 9) S5_3_9 (by decide) S5_3_9
lemma S5_5_9 : stage 5 5 9 = 43 := (skip 5 4 9 (by decide)).trans S5_4_9
lemma S5_6_9 : stage 5 6 9 = 43 := (skip 5 5 9 (by decide)).trans S5_5_9
lemma S5_7_9 : stage 5 7 9 = 43 := (skip 5 6 9 (by decide)).trans S5_6_9
lemma S5_8_9 : stage 5 8 9 = 43 := (skip 5 7 9 (by decide)).trans S5_7_9
lemma S5_9_9 : stage 5 9 9 = 43 := (skip 5 8 9 (by decide)).trans S5_8_9
lemma S5_10_9 : stage 5 10 9 = 43 := (skip 5 9 9 (by decide)).trans S5_9_9
lemma G6_9 : generation 6 9 = 43 := (link 5 9).trans S5_10_9
lemma S6_0_9 : stage 6 0 9 = 43 := G6_9
lemma S6_1_9 : stage 6 1 9 = 43 := advance (g := 6) (r := 0) (j := 9) S6_0_7 (by decide) S6_0_9
lemma S6_2_9 : stage 6 2 9 = 43 := advance (g := 6) (r := 1) (j := 9) S6_1_8 (by decide) S6_1_9
lemma S6_3_9 : stage 6 3 9 = 43 := advance (g := 6) (r := 2) (j := 9) S6_2_9 (by decide) S6_2_9
lemma S6_4_9 : stage 6 4 9 = 43 := (skip 6 3 9 (by decide)).trans S6_3_9
lemma S6_5_9 : stage 6 5 9 = 43 := (skip 6 4 9 (by decide)).trans S6_4_9
lemma S6_6_9 : stage 6 6 9 = 43 := (skip 6 5 9 (by decide)).trans S6_5_9
lemma S6_7_9 : stage 6 7 9 = 43 := (skip 6 6 9 (by decide)).trans S6_6_9
lemma S6_8_9 : stage 6 8 9 = 43 := (skip 6 7 9 (by decide)).trans S6_7_9
lemma S6_9_9 : stage 6 9 9 = 43 := (skip 6 8 9 (by decide)).trans S6_8_9
lemma S6_10_9 : stage 6 10 9 = 43 := (skip 6 9 9 (by decide)).trans S6_9_9
lemma G7_9 : generation 7 9 = 43 := (link 6 9).trans S6_10_9
lemma S7_0_9 : stage 7 0 9 = 43 := G7_9
lemma S7_1_9 : stage 7 1 9 = 43 := advance (g := 7) (r := 0) (j := 9) S7_0_8 (by decide) S7_0_9
lemma S7_2_9 : stage 7 2 9 = 43 := advance (g := 7) (r := 1) (j := 9) S7_1_9 (by decide) S7_1_9
lemma S7_3_9 : stage 7 3 9 = 43 := (skip 7 2 9 (by decide)).trans S7_2_9
lemma S7_4_9 : stage 7 4 9 = 43 := (skip 7 3 9 (by decide)).trans S7_3_9
lemma S7_5_9 : stage 7 5 9 = 43 := (skip 7 4 9 (by decide)).trans S7_4_9
lemma S7_6_9 : stage 7 6 9 = 43 := (skip 7 5 9 (by decide)).trans S7_5_9
lemma S7_7_9 : stage 7 7 9 = 43 := (skip 7 6 9 (by decide)).trans S7_6_9
lemma S7_8_9 : stage 7 8 9 = 43 := (skip 7 7 9 (by decide)).trans S7_7_9
lemma S7_9_9 : stage 7 9 9 = 43 := (skip 7 8 9 (by decide)).trans S7_8_9
lemma S7_10_9 : stage 7 10 9 = 43 := (skip 7 9 9 (by decide)).trans S7_9_9
lemma G8_9 : generation 8 9 = 43 := (link 7 9).trans S7_10_9
lemma S8_0_9 : stage 8 0 9 = 43 := G8_9
lemma S8_1_9 : stage 8 1 9 = 43 := advance (g := 8) (r := 0) (j := 9) S8_0_9 (by decide) S8_0_9
lemma S8_2_9 : stage 8 2 9 = 43 := (skip 8 1 9 (by decide)).trans S8_1_9
lemma S8_3_9 : stage 8 3 9 = 43 := (skip 8 2 9 (by decide)).trans S8_2_9
lemma S8_4_9 : stage 8 4 9 = 43 := (skip 8 3 9 (by decide)).trans S8_3_9
lemma S8_5_9 : stage 8 5 9 = 43 := (skip 8 4 9 (by decide)).trans S8_4_9
lemma S8_6_9 : stage 8 6 9 = 43 := (skip 8 5 9 (by decide)).trans S8_5_9
lemma S8_7_9 : stage 8 7 9 = 43 := (skip 8 6 9 (by decide)).trans S8_6_9
lemma S8_8_9 : stage 8 8 9 = 43 := (skip 8 7 9 (by decide)).trans S8_7_9
lemma S8_9_9 : stage 8 9 9 = 43 := (skip 8 8 9 (by decide)).trans S8_8_9
lemma S8_10_9 : stage 8 10 9 = 43 := (skip 8 9 9 (by decide)).trans S8_9_9
lemma G9_9 : generation 9 9 = 43 := (link 8 9).trans S8_10_9
private theorem certificate : H1 := by
  intro n hn hN
  interval_cases n
  · exact ⟨0, 0, 0, triple G0_0 G0_0 G0_0 (by decide)⟩
  · exact ⟨0, 0, 1, triple G0_0 G0_0 G1_1 (by decide)⟩
  · exact ⟨0, 1, 1, triple G0_0 G1_1 G1_1 (by decide)⟩
  · exact ⟨1, 1, 1, triple G1_1 G1_1 G1_1 (by decide)⟩
  · exact ⟨1, 1, 2, triple G1_1 G1_1 G2_2 (by decide)⟩
  · exact ⟨1, 2, 2, triple G1_1 G2_2 G2_2 (by decide)⟩
  · exact ⟨2, 2, 2, triple G2_2 G2_2 G2_2 (by decide)⟩
  · exact ⟨2, 2, 3, triple G2_2 G2_2 G3_3 (by decide)⟩
  · exact ⟨2, 3, 3, triple G2_2 G3_3 G3_3 (by decide)⟩
  · exact ⟨3, 3, 3, triple G3_3 G3_3 G3_3 (by decide)⟩
  · exact ⟨2, 2, 4, triple G2_2 G2_2 G4_4 (by decide)⟩
  · exact ⟨2, 3, 4, triple G2_2 G3_3 G4_4 (by decide)⟩
  · exact ⟨3, 3, 4, triple G3_3 G3_3 G4_4 (by decide)⟩
  · exact ⟨1, 4, 4, triple G1_1 G4_4 G4_4 (by decide)⟩
  · exact ⟨2, 4, 4, triple G2_2 G4_4 G4_4 (by decide)⟩
  · exact ⟨3, 4, 4, triple G3_3 G4_4 G4_4 (by decide)⟩
  · exact ⟨2, 4, 5, triple G2_2 G4_4 G5_5 (by decide)⟩
  · exact ⟨3, 4, 5, triple G3_3 G4_4 G5_5 (by decide)⟩
  · exact ⟨4, 4, 4, triple G4_4 G4_4 G4_4 (by decide)⟩
  · exact ⟨3, 5, 5, triple G3_3 G5_5 G5_5 (by decide)⟩
  · exact ⟨4, 4, 5, triple G4_4 G4_4 G5_5 (by decide)⟩
  · exact ⟨3, 3, 6, triple G3_3 G3_3 G6_6 (by decide)⟩
  · exact ⟨4, 5, 5, triple G4_4 G5_5 G5_5 (by decide)⟩
  · exact ⟨2, 4, 6, triple G2_2 G4_4 G6_6 (by decide)⟩
  · exact ⟨5, 5, 5, triple G5_5 G5_5 G5_5 (by decide)⟩
  · exact ⟨2, 5, 6, triple G2_2 G5_5 G6_6 (by decide)⟩
  · exact ⟨3, 5, 6, triple G3_3 G5_5 G6_6 (by decide)⟩
  · exact ⟨4, 4, 6, triple G4_4 G4_4 G6_6 (by decide)⟩
  · exact ⟨3, 5, 7, triple G3_3 G5_5 G7_7 (by decide)⟩
  · exact ⟨4, 5, 6, triple G4_4 G5_5 G6_6 (by decide)⟩
  · exact ⟨0, 6, 6, triple G0_0 G6_6 G6_6 (by decide)⟩
  · exact ⟨5, 5, 6, triple G5_5 G5_5 G6_6 (by decide)⟩
  · exact ⟨2, 6, 6, triple G2_2 G6_6 G6_6 (by decide)⟩
  · exact ⟨3, 6, 6, triple G3_3 G6_6 G6_6 (by decide)⟩
  · exact ⟨2, 6, 7, triple G2_2 G6_6 G7_7 (by decide)⟩
  · exact ⟨3, 6, 7, triple G3_3 G6_6 G7_7 (by decide)⟩
  · exact ⟨4, 6, 6, triple G4_4 G6_6 G6_6 (by decide)⟩
  · exact ⟨3, 7, 7, triple G3_3 G7_7 G7_7 (by decide)⟩
  · exact ⟨5, 6, 6, triple G5_5 G6_6 G6_6 (by decide)⟩
  · exact ⟨2, 7, 8, triple G2_2 G7_7 G8_8 (by decide)⟩
  · exact ⟨5, 6, 7, triple G5_5 G6_6 G7_7 (by decide)⟩
  · exact ⟨4, 6, 8, triple G4_4 G6_6 G8_8 (by decide)⟩
  · exact ⟨5, 7, 7, triple G5_5 G7_7 G7_7 (by decide)⟩
  · exact ⟨5, 6, 8, triple G5_5 G6_6 G8_8 (by decide)⟩
  · exact ⟨5, 6, 9, triple G5_5 G6_6 G9_9 (by decide)⟩
  · exact ⟨6, 6, 6, triple G6_6 G6_6 G6_6 (by decide)⟩
  · exact ⟨4, 8, 8, triple G4_4 G8_8 G8_8 (by decide)⟩
  · exact ⟨6, 6, 7, triple G6_6 G6_6 G7_7 (by decide)⟩
  · exact ⟨5, 8, 8, triple G5_5 G8_8 G8_8 (by decide)⟩
  · exact ⟨6, 7, 7, triple G6_6 G7_7 G7_7 (by decide)⟩

end A341883Base

theorem OMA.solution : OMA.R_oeis_a341883_R1.H1 := A341883Base.certificate
