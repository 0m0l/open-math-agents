import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H3_R1_H2_R1

/-!
Split `RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H3.R1.H2.R1.H3` into 4 certificate groups (33 orbits).
-/

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H3_R1_H2_R1_H3_R1

private def nonQ : List Nat := [1, 2, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
private def flipPairs : List (Nat × Nat) := [(1, 5), (2, 4), (7, 16), (8, 15), (9, 14), (10, 13), (11, 12)]
private def bit (v : Nat) : Nat := Nat.shiftLeft 1 v

private def pTris : List (Nat × Nat × Nat) := [(0,1,2), (0,1,9), (0,1,16), (0,2,4), (0,2,15), (0,4,8), (0,4,13), (0,8,9), (0,8,16), (0,9,13), (0,13,15), (0,15,16), (1,2,3), (1,2,10), (1,3,5), (1,3,16), (1,5,9), (1,5,14), (1,9,10), (1,10,14), (1,14,16), (2,3,4), (2,3,11), (2,4,6), (2,6,10), (2,6,15), (2,10,11), (2,11,15), (3,4,5), (3,4,12), (3,5,7), (3,7,11), (3,7,16), (3,11,12), (3,12,16), (4,5,6), (4,5,13), (4,6,8), (4,8,12), (4,12,13), (5,6,7), (5,6,14), (5,7,9), (5,9,13), (5,13,14), (6,7,8), (6,7,15), (6,8,10), (6,10,14), (6,14,15), (7,8,9), (7,8,16), (7,9,11), (7,11,15), (7,15,16), (8,9,10), (8,10,12), (8,12,16), (9,10,11), (9,11,13), (10,11,12), (10,12,14), (11,12,13), (11,13,15), (12,13,14), (12,14,16), (13,14,15), (14,15,16)]
private def pEdges : List (Nat × Nat) := [(0,1), (0,2), (0,4), (0,8), (0,9), (0,13), (0,15), (0,16), (1,2), (1,3), (1,5), (1,9), (1,10), (1,14), (1,16), (2,3), (2,4), (2,6), (2,10), (2,11), (2,15), (3,4), (3,5), (3,7), (3,11), (3,12), (3,16), (4,5), (4,6), (4,8), (4,12), (4,13), (5,6), (5,7), (5,9), (5,13), (5,14), (6,7), (6,8), (6,10), (6,14), (6,15), (7,8), (7,9), (7,11), (7,15), (7,16), (8,9), (8,10), (8,12), (8,16), (9,10), (9,11), (9,13), (10,11), (10,12), (10,14), (11,12), (11,13), (11,15), (12,13), (12,14), (12,16), (13,14), (13,15), (14,15), (14,16), (15,16)]
private def pInd3 : List (Nat × Nat × Nat) := [(0,3,6), (0,3,10), (0,3,14), (0,5,10), (0,5,11), (0,5,12), (0,6,11), (0,6,12), (0,7,10), (0,7,12), (0,7,14), (0,11,14), (1,4,7), (1,4,11), (1,4,15), (1,6,11), (1,6,12), (1,6,13), (1,7,12), (1,7,13), (1,8,11), (1,8,13), (1,8,15), (1,12,15), (2,5,8), (2,5,12), (2,5,16), (2,7,12), (2,7,13), (2,7,14), (2,8,13), (2,8,14), (2,9,12), (2,9,14), (2,9,16), (2,13,16), (3,6,9), (3,6,13), (3,8,13), (3,8,14), (3,8,15), (3,9,14), (3,9,15), (3,10,13), (3,10,15), (4,7,10), (4,7,14), (4,9,14), (4,9,15), (4,9,16), (4,10,15), (4,10,16), (4,11,14), (4,11,16), (5,8,11), (5,8,15), (5,10,15), (5,10,16), (5,11,16), (5,12,15), (6,9,12), (6,9,16), (6,11,16), (6,13,16), (7,10,13), (8,11,14), (9,12,15), (10,13,16)]
private def pNonEdges : List (Nat × Nat) := [(0,3), (0,5), (0,6), (0,7), (0,10), (0,11), (0,12), (0,14), (1,4), (1,6), (1,7), (1,8), (1,11), (1,12), (1,13), (1,15), (2,5), (2,7), (2,8), (2,9), (2,12), (2,13), (2,14), (2,16), (3,6), (3,8), (3,9), (3,10), (3,13), (3,14), (3,15), (4,7), (4,9), (4,10), (4,11), (4,14), (4,15), (4,16), (5,8), (5,10), (5,11), (5,12), (5,15), (5,16), (6,9), (6,11), (6,12), (6,13), (6,16), (7,10), (7,12), (7,13), (7,14), (8,11), (8,13), (8,14), (8,15), (9,12), (9,14), (9,15), (9,16), (10,13), (10,15), (10,16), (11,14), (11,16), (12,15), (13,16)]

private def wAdjB (w i j : Nat) : Bool :=
  if i == j then false
  else
    let a := min i j
    let b := max i j
    w.testBit (b * (b - 1) / 2 + a)

private def wDeg (w i : Nat) : Nat :=
  (List.range 7).countP (fun j => wAdjB w i j)

private def gEdges (w : Nat) : List (Nat × Nat) :=
  (List.range 7).flatMap fun a =>
    (List.range 7).filterMap fun b =>
      if a < b && wAdjB w a b then some (a, b) else none

private def gNonEdges (w : Nat) : List (Nat × Nat) :=
  (List.range 7).flatMap fun a =>
    (List.range 7).filterMap fun b =>
      if a < b && !wAdjB w a b then some (a, b) else none

private def gInd3 (w : Nat) : List (Nat × Nat × Nat) :=
  (List.range 7).flatMap fun a =>
    (List.range 7).flatMap fun b =>
      if a < b && !wAdjB w a b then
        (List.range 7).filterMap fun c =>
          if b < c && !wAdjB w a c && !wAdjB w b c then some (a, b, c) else none
      else []

private def addLit (cl : Nat × Nat) (v : Nat) (pos : Bool) : Nat × Nat :=
  if pos then (cl.1 ||| bit v, cl.2) else (cl.1, cl.2 ||| bit v)

private def sinzAtMost (xs : List Nat) (k base : Nat) (negX : Bool) : List (Nat × Nat) × Nat :=
  let n := xs.length
  if k ≥ n then ([], base)
  else if k == 0 then
    (xs.map fun v => addLit (0, 0) v negX, base)
  else
    let s := fun i j => base + i * k + j
    let xl := fun v => addLit (0, 0) v negX
    let c0 := [addLit (xl xs[0]!) (s 0 0) true] ++
      ((List.range k).drop 1).map (fun j => addLit (0, 0) (s 0 j) false)
    let cmid := ((List.range (n - 1)).drop 1).flatMap fun i =>
      let vi := xs[i]!
      [addLit (xl vi) (s i 0) true,
       addLit (addLit (0, 0) (s (i - 1) 0) false) (s i 0) true] ++
      (((List.range k).drop 1).flatMap fun j =>
        [addLit (addLit (xl vi) (s (i - 1) (j - 1)) false) (s i j) true,
         addLit (addLit (0, 0) (s (i - 1) j) false) (s i j) true]) ++
      [addLit (xl vi) (s (i - 1) (k - 1)) false]
    let clast := [addLit (xl xs[n - 1]!) (s (n - 2) (k - 1)) false]
    (c0 ++ cmid ++ clast, base + (n - 1) * k)

private def lexGeClauses (us vs : List Nat) (base : Nat) : List (Nat × Nat) × Nat :=
  let m := us.length
  let cs := (List.range m).flatMap fun r =>
    let u := us[r]!
    let v := vs[r]!
    let eqr := base + r
    if r == 0 then
      [addLit (addLit (0, 0) u true) v false,
       addLit (addLit (addLit (0, 0) u false) v false) eqr true,
       addLit (addLit (addLit (0, 0) u true) v true) eqr true]
    else
      let eqp := base + (r - 1)
      let c1 := [addLit (addLit (addLit (0, 0) eqp false) u true) v false]
      if r + 1 < m then
        c1 ++ [addLit (addLit (addLit (addLit (0, 0) eqp false) u false) v false) eqr true,
               addLit (addLit (addLit (addLit (0, 0) eqp false) u true) v true) eqr true]
      else c1
  (cs, base + (m - 1))

private def clausesOf (w a0 b0 xLo xHi yLo : Nat) : List (Nat × Nat) :=
  let v := fun i j => j * 17 + i
  let c1 : List (Nat × Nat) := ([0, 3, 6] : List Nat).flatMap fun q =>
    [(bit (v q a0), 0), (bit (v q b0), 0)]
  let c2 : List (Nat × Nat) := nonQ.map fun i =>
    (0, bit (v i a0) ||| bit (v i b0))
  let c3 : List (Nat × Nat) := pTris.flatMap fun (i1, i2, i3) =>
    (List.range 7).map fun j =>
      (0, (bit (v i1 j) ||| bit (v i2 j)) ||| bit (v i3 j))
  let c4 : List (Nat × Nat) := pEdges.flatMap fun (i1, i2) =>
    (gEdges w).map fun (j1, j2) =>
      (0, (bit (v i1 j1) ||| bit (v i2 j1)) ||| (bit (v i1 j2) ||| bit (v i2 j2)))
  let c5 : List (Nat × Nat) := pInd3.flatMap fun (i1, i2, i3) =>
    (gNonEdges w).map fun (j1, j2) =>
      (((bit (v i1 j1) ||| bit (v i2 j1)) ||| bit (v i3 j1)) |||
       ((bit (v i1 j2) ||| bit (v i2 j2)) ||| bit (v i3 j2)), 0)
  let c6 : List (Nat × Nat) := pNonEdges.flatMap fun (i1, i2) =>
    (gInd3 w).map fun (j1, j2, j3) =>
      ((bit (v i1 j1) ||| bit (v i2 j1)) |||
       ((bit (v i1 j2) ||| bit (v i2 j2)) ||| (bit (v i1 j3) ||| bit (v i2 j3))), 0)
  let da := wDeg w a0 - 1
  let db := wDeg w b0 - 1
  let xVars := nonQ.map (fun i => v i a0)
  let yVars := nonQ.map (fun i => v i b0)
  let (s1, b1) := sinzAtMost xVars (xHi - da) 119 false
  let (s2, b2) := sinzAtMost xVars (14 - (xLo - da)) b1 true
  let (s3, b3) := sinzAtMost yVars (14 - (yLo - db)) b2 true
  let us := flipPairs.map (fun p => v p.1 a0)
  let vs := flipPairs.map (fun p => v p.2 a0)
  let (s4, _) := lexGeClauses us vs b3
  c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ s1 ++ s2 ++ s3 ++ s4

private def clausesOfTriple (xLo xHi yLo : Nat) (o : Nat × Nat × Nat) : List (Nat × Nat) :=
  clausesOf o.1 o.2.1 o.2.2 xLo xHi yLo

private def bin1 : List (Nat × Nat × Nat) := [(480904, 5, 4), (946323, 3, 5), (1714691, 3, 4)]
def H1 : Prop :=
  ∀ o ∈ bin1, ∀ asg : Nat → Bool,
    (∀ cl ∈ clausesOfTriple 6 6 6 o,
      cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ asg v = true) ∨ (cl.2.testBit v = true ∧ asg v = false)) → False
private def bin2 : List (Nat × Nat × Nat) := [(1714691, 5, 6), (480904, 3, 6), (483585, 6, 1)]
def H2 : Prop :=
  ∀ o ∈ bin2, ∀ asg : Nat → Bool,
    (∀ cl ∈ clausesOfTriple 6 6 6 o,
      cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ asg v = true) ∨ (cl.2.testBit v = true ∧ asg v = false)) → False
private def bin3 : List (Nat × Nat × Nat) := [(946323, 3, 1), (483585, 6, 2), (480904, 5, 2), (746529, 5, 0), (944204, 3, 0), (944196, 5, 3), (944196, 1, 5)]
def H3 : Prop :=
  ∀ o ∈ bin3, ∀ asg : Nat → Bool,
    (∀ cl ∈ clausesOfTriple 6 6 6 o,
      cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ asg v = true) ∨ (cl.2.testBit v = true ∧ asg v = false)) → False
private def bin4 : List (Nat × Nat × Nat) := [(1714691, 5, 1), (946323, 1, 0), (480904, 3, 0), (1714691, 5, 3), (944204, 5, 1), (480904, 5, 0), (944196, 3, 5), (746529, 0, 5), (480904, 0, 3), (1714691, 1, 5), (483585, 4, 2), (480904, 0, 5), (944204, 0, 3), (483585, 2, 6), (1714691, 3, 5), (480904, 2, 5), (746529, 4, 5), (946323, 0, 1), (944204, 1, 5), (1581345, 2, 3)]
def H4 : Prop :=
  ∀ o ∈ bin4, ∀ asg : Nat → Bool,
    (∀ cl ∈ clausesOfTriple 6 6 6 o,
      cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ asg v = true) ∨ (cl.2.testBit v = true ∧ asg v = false)) → False

private theorem bridge_split {L L1 L2 L3 L4 : List (Nat × Nat × Nat)}
    {cf1 cf2 : Nat × Nat × Nat → List (Nat × Nat)}
    (hsub : L.all (fun o => (L1.contains o || (L2.contains o || (L3.contains o || L4.contains o)))) = true)
    (heq : L.all (fun o => cf1 o == cf2 o) = true)
    (h1 : ∀ o ∈ L1, ∀ a : Nat → Bool, (∀ cl ∈ cf2 o, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) → False)
    (h2 : ∀ o ∈ L2, ∀ a : Nat → Bool, (∀ cl ∈ cf2 o, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) → False)
    (h3 : ∀ o ∈ L3, ∀ a : Nat → Bool, (∀ cl ∈ cf2 o, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) → False)
    (h4 : ∀ o ∈ L4, ∀ a : Nat → Bool, (∀ cl ∈ cf2 o, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) → False) :
    ∀ o ∈ L, ∀ a : Nat → Bool,
      (∀ cl ∈ cf1 o, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) → False := by
  intro o ho a hF
  have hmem := List.all_eq_true.mp hsub o ho
  have hfeq : cf1 o = cf2 o := beq_iff_eq.mp (List.all_eq_true.mp heq o ho)
  rw [hfeq] at hF
  simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hmem
  rcases hmem with hb1 | hb2 | hb3 | hb4
  · exact h1 o hb1 a hF
  · exact h2 o hb2 a hF
  · exact h3 o hb3 a hF
  · exact h4 o hb4 a hF

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H3_R1_H2_R1.H3 := fun h1 h2 h3 h4 =>
  bridge_split (by decide +kernel) (by decide +kernel) h1 h2 h3 h4

end OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H3_R1_H2_R1_H3_R1
