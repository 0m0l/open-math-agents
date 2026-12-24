import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H2_R1
import Mathlib

/-!
Reduction R1 of `RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H2.R1.H2` to `H1` (`P17` classification + `R(3,4;7)` atlas + Paley cover)
and 3 balanced SAT orbit groups covering all 55 Paley(17) × G₇ directed-edge orbits.
-/

namespace PaleyBookSAT

open SimpleGraph Finset

private def bit (v : Nat) : Nat := Nat.shiftLeft 1 v
private def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)
private def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2

private def p17word : Nat := 0xd18bd18ba3168c74634668da3d1d1a6b77
private def Qs : List Nat := [1, 2, 4, 8, 9, 13, 15, 16]
private def adjB (a b : Nat) : Bool := Qs.contains ((b + 17 - a) % 17)
private def atlas7 : List Nat := [480904, 944196, 944204, 483585, 746529, 1581345, 666115, 1714691, 946323]

private theorem p17_adj : ∀ i j : Fin 17, i < j →
    (p17word.testBit (j.val * (j.val - 1) / 2 + i.val) = true ↔ adjB i.val j.val = true) := by
  decide +kernel
private theorem adjB_symm : ∀ a b : Fin 17, adjB a.val b.val = adjB b.val a.val := by decide +kernel
private theorem adjB_irrefl : ∀ a : Fin 17, adjB a.val a.val = false := by decide +kernel

private def aff (s t : Nat) (x : Fin 17) : Fin 17 := ⟨(s * x.val + t) % 17, Nat.mod_lt _ (by decide)⟩
private def affOK : Bool :=
  Qs.all fun s => (List.range 17).all fun t => (List.range 17).all fun x => (List.range 17).all fun y =>
    (adjB ((s * x + t) % 17) ((s * y + t) % 17) == adjB x y) &&
    (((s * x + t) % 17 == (s * y + t) % 17) == (x == y))
private theorem aff_ok : affOK = true := by decide +kernel

private lemma aff_adj {s t : Nat} (hs : s ∈ Qs) (ht : t < 17) (x y : Fin 17) :
    adjB (aff s t x).val (aff s t y).val = adjB x.val y.val := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp aff_ok s hs) t (List.mem_range.mpr ht)) x.val (List.mem_range.mpr x.isLt))
    y.val (List.mem_range.mpr y.isLt)
  exact beq_iff_eq.mp ((Bool.and_eq_true _ _).mp h).1

private lemma aff_inj {s t : Nat} (hs : s ∈ Qs) (ht : t < 17) : Function.Injective (aff s t) := by
  intro x y hxy
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp aff_ok s hs) t (List.mem_range.mpr ht)) x.val (List.mem_range.mpr x.isLt))
    y.val (List.mem_range.mpr y.isLt)
  have h2 := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp h).2
  have h3 : ((s * x.val + t) % 17 == (s * y.val + t) % 17) = true := beq_iff_eq.mpr (congrArg Fin.val hxy)
  rw [h2, beq_iff_eq] at h3
  exact Fin.ext h3

private def nonQ : List Nat := [1, 2, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
private def flipPairs : List (Nat × Nat) := [(1, 5), (2, 4), (7, 16), (8, 15), (9, 14), (10, 13), (11, 12)]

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
  if pos then (cl.1 ||| bit v, cl.2)
  else (cl.1, cl.2 ||| bit v)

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
      (0, (bit (v i1 j1) ||| bit (v i2 j1)) |||
          (bit (v i1 j2) ||| bit (v i2 j2)))
  let c5 : List (Nat × Nat) := pInd3.flatMap fun (i1, i2, i3) =>
    (gNonEdges w).map fun (j1, j2) =>
      (((bit (v i1 j1) ||| bit (v i2 j1)) ||| bit (v i3 j1)) |||
       ((bit (v i1 j2) ||| bit (v i2 j2)) ||| bit (v i3 j2)), 0)
  let c6 : List (Nat × Nat) := pNonEdges.flatMap fun (i1, i2) =>
    (gInd3 w).map fun (j1, j2, j3) =>
      ((bit (v i1 j1) ||| bit (v i2 j1)) |||
       ((bit (v i1 j2) ||| bit (v i2 j2)) |||
        (bit (v i1 j3) ||| bit (v i2 j3))), 0)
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

private def OrbitUnsat (w a0 b0 xLo xHi yLo : Nat) : Prop :=
  ∀ asg : Nat → Bool,
    (∀ cl ∈ clausesOfTriple xLo xHi yLo (w, a0, b0),
      cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ asg v = true) ∨ (cl.2.testBit v = true ∧ asg v = false)) → False

-- ### Bit-level helpers for `validCl`

private lemma bit_testBit (v w : Nat) : (bit v).testBit w = decide (v = w) := by
  change (1 <<< v).testBit w = decide (v = w)
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

private lemma land_zero_of_disjoint (p n : Nat)
    (h : ∀ v, p.testBit v = true → n.testBit v = false) : p &&& n = 0 := by
  apply Nat.eq_of_testBit_eq
  intro v
  rw [Nat.testBit_and, Nat.zero_testBit]
  cases hp : p.testBit v
  · simp
  · rw [h v hp]; simp

private lemma validCl_pos (asg : Nat → Bool) (p : Nat) (v : Nat)
    (hp : p.testBit v = true) (ha : asg v = true) : validCl asg (p, 0) :=
  ⟨by simp, v, Or.inl ⟨hp, ha⟩⟩

private lemma validCl_neg (asg : Nat → Bool) (n : Nat) (v : Nat)
    (hn : n.testBit v = true) (ha : asg v = false) : validCl asg (0, n) :=
  ⟨by simp, v, Or.inr ⟨hn, ha⟩⟩

private lemma validCl_addLit_pos {asg : Nat → Bool} {p n v : Nat}
    (hp0 : n.testBit v = false) (h : validCl asg (p, n) ∨ (p &&& n = 0 ∧ asg v = true)) :
    validCl asg (addLit (p, n) v true) := by
  change validCl asg (p ||| bit v, n)
  have hdisj : (p ||| bit v) &&& n = 0 := by
    have hpn : p &&& n = 0 := h.elim (·.1) (·.1)
    apply land_zero_of_disjoint
    intro w hw
    rw [Nat.testBit_or, bit_testBit, Bool.or_eq_true, decide_eq_true_eq] at hw
    rcases hw with hpw | rfl
    · have h0 : (p &&& n).testBit w = false := by rw [hpn]; simp
      rw [Nat.testBit_and, hpw, Bool.true_and] at h0; exact h0
    · exact hp0
  refine ⟨hdisj, ?_⟩
  rcases h with ⟨_, w, hw⟩ | ⟨_, hav⟩
  · refine ⟨w, ?_⟩
    rcases hw with ⟨hpw, haw⟩ | ⟨hnw, haw⟩
    · exact Or.inl ⟨by rw [Nat.testBit_or, hpw, Bool.true_or], haw⟩
    · exact Or.inr ⟨hnw, haw⟩
  · exact ⟨v, Or.inl ⟨by rw [Nat.testBit_or, bit_testBit]; simp, hav⟩⟩

private lemma validCl_addLit_neg {asg : Nat → Bool} {p n v : Nat}
    (hn0 : p.testBit v = false) (h : validCl asg (p, n) ∨ (p &&& n = 0 ∧ asg v = false)) :
    validCl asg (addLit (p, n) v false) := by
  change validCl asg (p, n ||| bit v)
  have hdisj : p &&& (n ||| bit v) = 0 := by
    have hpn : p &&& n = 0 := h.elim (·.1) (·.1)
    apply land_zero_of_disjoint
    intro w hw
    rw [Nat.testBit_or, bit_testBit]
    have h0 : (p &&& n).testBit w = false := by rw [hpn]; simp
    rw [Nat.testBit_and, hw, Bool.true_and] at h0
    have hne : v ≠ w := fun he => by subst he; rw [hn0] at hw; cases hw
    simp [h0, hne]
  refine ⟨hdisj, ?_⟩
  rcases h with ⟨_, w, hw⟩ | ⟨_, hav⟩
  · refine ⟨w, ?_⟩
    rcases hw with ⟨hpw, haw⟩ | ⟨hnw, haw⟩
    · exact Or.inl ⟨hpw, haw⟩
    · exact Or.inr ⟨by rw [Nat.testBit_or, hnw, Bool.true_or], haw⟩
  · exact ⟨v, Or.inr ⟨by rw [Nat.testBit_or, bit_testBit]; simp, hav⟩⟩

-- ### Soundness of Sinz sequential counter clauses

private def sinzVal (asg : Nat → Bool) (xs : List Nat) (k : Nat) (negX : Bool) (idx : Nat) : Bool :=
  let i := idx / k
  let j := idx % k
  decide (j + 1 ≤ (xs.take (i + 1)).countP (fun v => if negX then !asg v else asg v))

private lemma sinzVal_congr {f g : Nat → Bool} {xs : List Nat} {k idx : Nat} {negX : Bool}
    (h : ∀ v ∈ xs, f v = g v) :
    sinzVal f xs k negX idx = sinzVal g xs k negX idx := by
  unfold sinzVal
  dsimp only
  congr 2
  apply List.countP_congr
  intro v hv
  rw [h v (List.mem_of_mem_take hv)]

private lemma countP_take_mono {α : Type*} (p : α → Bool) (l : List α) {a b : Nat} (hab : a ≤ b) :
    (l.take a).countP p ≤ (l.take b).countP p := by
  have h := List.take_append_drop a (l.take b)
  rw [List.take_take, Nat.min_eq_left hab] at h
  rw [← h, List.countP_append]
  omega

private lemma countP_take_succ {α : Type*} (p : α → Bool) (l : List α) (i : Nat) (hi : i < l.length) :
    (l.take (i + 1)).countP p = (l.take i).countP p + if p l[i] then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem hi, List.countP_append, List.countP_singleton]

private lemma sinzAtMost_sound (asg : Nat → Bool) (xs : List Nat) (k base : Nat) (negX : Bool)
    (hxs_lt : ∀ v ∈ xs, v < base)
    (hcnt : xs.countP (fun v => if negX then !asg v else asg v) ≤ k)
    (haux : ∀ i < xs.length - 1, ∀ j < k,
      asg (base + i * k + j) = sinzVal asg xs k negX (i * k + j)) :
    ∀ cl ∈ (sinzAtMost xs k base negX).1, validCl asg cl := by
  let f : Nat → Bool := fun v => if negX then !asg v else asg v
  have hcnt' : xs.countP f ≤ k := hcnt
  have hlt_x (i : Nat) (hi : i < xs.length) : xs[i]! < base := by
    rw [getElem!_pos xs i hi]; exact hxs_lt _ (List.getElem_mem hi)
  have hf_eq (v : Nat) : (if negX then !asg v else asg v) = f v := rfl
  have hxl_sat (v : Nat) (hv : f v = false) :
      validCl asg (addLit (0, 0) v negX) := by
    cases negX with
    | false =>
      simp only [f, Bool.false_eq_true, ↓reduceIte] at hv
      exact validCl_neg asg _ v (by simp [addLit, bit_testBit]) hv
    | true =>
      simp only [f, ↓reduceIte, Bool.not_eq_false'] at hv
      exact validCl_pos asg _ v (by simp [addLit, bit_testBit]) hv
  have hxl_disj (v : Nat) : (addLit (0, 0) v negX).1 &&& (addLit (0, 0) v negX).2 = 0 := by
    cases negX <;> simp [addLit]
  have hxl_bit0 (v w : Nat) (hvw : v ≠ w) :
      (addLit (0, 0) v negX).1.testBit w = false ∧
      (addLit (0, 0) v negX).2.testBit w = false := by
    cases negX <;> simp [addLit, bit_testBit, hvw]
  unfold sinzAtMost
  dsimp only
  split_ifs with hkn hk0
  · intro cl hcl; simp at hcl
  · intro cl hcl
    have hk : k = 0 := by simpa using hk0
    subst hk
    rw [List.mem_map] at hcl
    obtain ⟨v, hv, rfl⟩ := hcl
    have hfv : f v = false := by
      by_contra h
      have h1 : 0 < xs.countP f := List.countP_pos_iff.mpr ⟨v, hv, by cases hfv' : f v <;> simp_all⟩
      omega
    exact hxl_sat v hfv
  · have hkpos : 0 < k := by
      have : k ≠ 0 := by simpa using hk0
      omega
    have hlen : 2 ≤ xs.length := by omega
    have hs_eq (i : Nat) (hi : i < xs.length - 1) (j : Nat) (hj : j < k) :
        asg (base + i * k + j) = decide (j + 1 ≤ (xs.take (i + 1)).countP f) := by
      rw [haux i hi j hj, sinzVal]
      have hdiv : (i * k + j) / k = i := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hkpos, Nat.div_eq_of_lt hj, Nat.zero_add]
      have hmod : (i * k + j) % k = j := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      rw [hdiv, hmod]
    have h_pair (u : Nat) (hu : u < base) (w : Nat) (hw : base ≤ w) (h : f u = false ∨ asg w = true) :
        validCl asg (addLit (addLit (0, 0) u negX) w true) := by
      have hne : u ≠ w := by omega
      refine validCl_addLit_pos (hxl_bit0 u w hne).2 ?_
      rcases h with h1 | h2
      · exact Or.inl (hxl_sat u h1)
      · exact Or.inr ⟨hxl_disj u, h2⟩
    have h_pair_neg (u : Nat) (hu : u < base) (w : Nat) (hw : base ≤ w) (h : f u = false ∨ asg w = false) :
        validCl asg (addLit (addLit (0, 0) u negX) w false) := by
      have hne : u ≠ w := by omega
      refine validCl_addLit_neg (hxl_bit0 u w hne).1 ?_
      rcases h with h1 | h2
      · exact Or.inl (hxl_sat u h1)
      · exact Or.inr ⟨hxl_disj u, h2⟩
    have h_imp (u w : Nat) (hne : u ≠ w) (h : asg u = false ∨ asg w = true) :
        validCl asg (addLit (addLit (0, 0) u false) w true) := by
      refine validCl_addLit_pos (by simp [addLit, bit_testBit, hne]) ?_
      rcases h with h1 | h2
      · exact Or.inl (validCl_neg asg _ u (by simp [addLit, bit_testBit]) h1)
      · exact Or.inr ⟨by simp [addLit], h2⟩
    have h_tri (u : Nat) (hu : u < base) (w1 w2 : Nat) (hw1 : base ≤ w1) (hw2 : base ≤ w2)
        (h12 : w1 ≠ w2) (h : f u = false ∨ asg w1 = false ∨ asg w2 = true) :
        validCl asg (addLit (addLit (addLit (0, 0) u negX) w1 false) w2 true) := by
      have hu1 : u ≠ w1 := by omega
      have hu2 : u ≠ w2 := by omega
      have hmid_disj : (addLit (addLit (0, 0) u negX) w1 false).1 &&&
          (addLit (addLit (0, 0) u negX) w1 false).2 = 0 := by
        apply land_zero_of_disjoint
        intro z hz
        cases negX with
        | false => simp [addLit] at hz
        | true =>
          simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_or, bit_testBit, decide_eq_true_eq] at hz
          subst hz
          simp [addLit, bit_testBit, hu1.symm]
      have hmid_n0 : (addLit (addLit (0, 0) u negX) w1 false).2.testBit w2 = false := by
        change ((addLit (0, 0) u negX).2 ||| bit w1).testBit w2 = false
        rw [Nat.testBit_or, (hxl_bit0 u w2 hu2).2, bit_testBit]
        simp [h12]
      refine validCl_addLit_pos hmid_n0 ?_
      rcases h with h1 | h2 | h3
      · exact Or.inl (h_pair_neg u hu w1 hw1 (Or.inl h1))
      · exact Or.inl (h_pair_neg u hu w1 hw1 (Or.inr h2))
      · exact Or.inr ⟨hmid_disj, h3⟩
    have hmem_drop1 (m x : Nat) (hx : x ∈ (List.range m).drop 1) : 1 ≤ x ∧ x < m := by
      have hr : (List.range m).drop 1 = List.range' 1 (m - 1) := by
        simp [List.range_eq_range', List.drop_range']
      rw [hr, List.mem_range'] at hx; omega
    intro cl hcl
    simp only [List.mem_append] at hcl
    rcases hcl with ((hc0 | hcmid) | hclast)
    · simp only [List.mem_append, List.mem_singleton, List.mem_map] at hc0
      rcases hc0 with rfl | ⟨j, hj, rfl⟩
      · refine h_pair xs[0]! (hlt_x 0 (by omega)) (base + 0 * k + 0) (by omega) ?_
        cases hv : f xs[0]! with
        | false => exact Or.inl rfl
        | true =>
          right
          rw [hs_eq 0 (by omega) 0 hkpos, decide_eq_true_eq]
          have h0 := countP_take_succ f xs 0 (by omega)
          rw [getElem!_pos xs 0 (by omega)] at hv
          simp only [Nat.zero_add, List.take_zero, List.countP_nil, hv, ↓reduceIte] at h0 ⊢
          omega
      · have hj' := hmem_drop1 k j hj
        refine validCl_neg asg _ (base + 0 * k + j) (by simp [addLit, bit_testBit]) ?_
        rw [hs_eq 0 (by omega) j hj'.2, decide_eq_false_iff_not]
        simp only [Nat.zero_add]
        have hle : (xs.take 1).countP f ≤ (xs.take 1).length := List.countP_le_length
        have hlen1 : (xs.take 1).length ≤ 1 := by simp
        omega
    · rw [List.mem_flatMap] at hcmid
      obtain ⟨i, hi_mem, hcl⟩ := hcmid
      have hi := hmem_drop1 (xs.length - 1) i hi_mem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hcl
      rcases hcl with ((rfl | rfl) | ⟨j, hj_mem, hcl_j⟩) | rfl
      · refine h_pair xs[i]! (hlt_x i (by omega)) (base + i * k + 0) (by omega) ?_
        cases hv : f xs[i]! with
        | false => exact Or.inl rfl
        | true =>
          right
          rw [hs_eq i hi.2 0 hkpos, decide_eq_true_eq]
          have hs := countP_take_succ f xs i (by omega)
          rw [getElem!_pos xs i (by omega)] at hv
          simp [hv] at hs; omega
      · have hne : base + (i - 1) * k + 0 ≠ base + i * k + 0 := by
          have : (i - 1) * k < i * k := Nat.mul_lt_mul_of_pos_right (by omega) hkpos
          omega
        refine h_imp _ _ hne ?_
        rw [hs_eq (i - 1) (by omega) 0 hkpos, hs_eq i hi.2 0 hkpos]
        by_cases h1 : 1 ≤ (xs.take (i - 1 + 1)).countP f
        · right; rw [decide_eq_true_eq]
          exact h1.trans (countP_take_mono f xs (by omega))
        · left; exact decide_eq_false h1
      · have hj := hmem_drop1 k j hj_mem
        rcases hcl_j with rfl | rfl
        · have hne : base + (i - 1) * k + (j - 1) ≠ base + i * k + j := by
            have : (i - 1) * k + (j - 1) < i * k + j := by
              have := Nat.mul_lt_mul_of_pos_right (show i - 1 < i by omega) hkpos
              omega
            omega
          refine h_tri xs[i]! (hlt_x i (by omega)) _ _ (by omega) (by omega) hne ?_
          cases hv : f xs[i]! with
          | false => exact Or.inl rfl
          | true =>
            right
            rw [hs_eq (i - 1) (by omega) (j - 1) (by omega), hs_eq i hi.2 j hj.2]
            by_cases hprev : j - 1 + 1 ≤ (xs.take (i - 1 + 1)).countP f
            · right; rw [decide_eq_true_eq]
              have hs := countP_take_succ f xs i (by omega)
              rw [getElem!_pos xs i (by omega)] at hv
              have heq : i - 1 + 1 = i := by omega
              rw [heq] at hprev; simp [hv] at hs; omega
            · left; exact decide_eq_false hprev
        · have hne : base + (i - 1) * k + j ≠ base + i * k + j := by
            have : (i - 1) * k < i * k := Nat.mul_lt_mul_of_pos_right (by omega) hkpos
            omega
          refine h_imp _ _ hne ?_
          rw [hs_eq (i - 1) (by omega) j hj.2, hs_eq i hi.2 j hj.2]
          by_cases hprev : j + 1 ≤ (xs.take (i - 1 + 1)).countP f
          · right; rw [decide_eq_true_eq]
            exact hprev.trans (countP_take_mono f xs (by omega))
          · left; exact decide_eq_false hprev
      · refine h_pair_neg xs[i]! (hlt_x i (by omega)) (base + (i - 1) * k + (k - 1)) (by omega) ?_
        cases hv : f xs[i]! with
        | false => exact Or.inl rfl
        | true =>
          right
          rw [hs_eq (i - 1) (by omega) (k - 1) (by omega), decide_eq_false_iff_not]
          intro hprev
          have hs := countP_take_succ f xs i (by omega)
          rw [getElem!_pos xs i (by omega)] at hv
          have heq : i - 1 + 1 = i := by omega
          rw [heq] at hprev; simp [hv] at hs
          have hle := countP_take_mono f xs (show i + 1 ≤ xs.length by omega)
          rw [List.take_length] at hle
          omega
    · simp only [List.mem_singleton] at hclast
      subst hclast
      refine h_pair_neg xs[xs.length - 1]! (hlt_x (xs.length - 1) (by omega))
        (base + (xs.length - 2) * k + (k - 1)) (by omega) ?_
      cases hv : f xs[xs.length - 1]! with
      | false => exact Or.inl rfl
      | true =>
        right
        rw [hs_eq (xs.length - 2) (by omega) (k - 1) (by omega), decide_eq_false_iff_not]
        intro hprev
        have hs := countP_take_succ f xs (xs.length - 1) (by omega)
        rw [getElem!_pos xs (xs.length - 1) (by omega)] at hv
        have heq1 : xs.length - 2 + 1 = xs.length - 1 := by omega
        have heq2 : xs.length - 1 + 1 = xs.length := by omega
        rw [heq1] at hprev; rw [heq2, List.take_length] at hs
        simp [hv] at hs
        omega

-- ### Soundness of Lex symmetry-breaking clauses

private def lexEqVal (asg : Nat → Bool) (us vs : List Nat) (r : Nat) : Bool :=
  (List.range (r + 1)).all (fun t => asg us[t]! == asg vs[t]!)

private lemma list_all_congr {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp [List.all_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private lemma lexGeClauses_sound (asg : Nat → Bool) (us vs : List Nat) (base : Nat)
    (hlen : us.length = vs.length) (hm2 : 2 ≤ us.length)
    (hdisj : ∀ r < us.length, us[r]! ≠ vs[r]! ∧ us[r]! < base ∧ vs[r]! < base)
    (hge : ∀ r < us.length, lexEqVal asg us vs r = false →
      (r = 0 ∨ lexEqVal asg us vs (r - 1) = true) →
      asg us[r]! = true ∧ asg vs[r]! = false)
    (haux : ∀ r < us.length - 1, asg (base + r) = lexEqVal asg us vs r) :
    ∀ cl ∈ (lexGeClauses us vs base).1, validCl asg cl := by
  have hlex_step (r : Nat) :
      lexEqVal asg us vs (r + 1) = (lexEqVal asg us vs r && (asg us[r + 1]! == asg vs[r + 1]!)) := by
    unfold lexEqVal
    rw [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
  have hlex_zero : lexEqVal asg us vs 0 = (asg us[0]! == asg vs[0]!) := by
    simp [lexEqVal]
  have hbit_self (v : Nat) : (bit v).testBit v = true := by simp [bit_testBit]
  have hbit_ne {v w : Nat} (h : v ≠ w) : (bit v).testBit w = false := by simp [bit_testBit, h]
  unfold lexGeClauses
  dsimp only
  intro cl hcl
  rw [List.mem_flatMap] at hcl
  obtain ⟨r, hr_mem, hcl⟩ := hcl
  have hr : r < us.length := List.mem_range.mp hr_mem
  obtain ⟨huv, hu_lt, hv_lt⟩ := hdisj r hr
  split_ifs at hcl with hr0 hrm
  · have hr0' : r = 0 := by simpa using hr0
    subst hr0'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl
    · refine validCl_addLit_neg (by simp only [addLit, ↓reduceIte, Nat.zero_or, hbit_ne huv]) ?_
      cases h0 : lexEqVal asg us vs 0 with
      | false =>
        have ⟨hu, _⟩ := hge 0 hr h0 (Or.inl rfl)
        exact Or.inl (validCl_pos asg _ _ (by simp only [addLit, ↓reduceIte, Nat.zero_or, hbit_self]) hu)
      | true =>
        rw [hlex_zero, beq_iff_eq] at h0
        cases hv : asg vs[0]! with
        | false => exact Or.inr ⟨by simp only [addLit, ↓reduceIte, Nat.and_zero], rfl⟩
        | true => exact Or.inl (validCl_pos asg _ _ (by simp only [addLit, ↓reduceIte, Nat.zero_or, hbit_self]) (h0.trans hv))
    · have hu_ne : us[0]! ≠ base + 0 := by omega
      have hv_ne : vs[0]! ≠ base + 0 := by omega
      refine validCl_addLit_pos (by
        simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_or, Nat.testBit_or, hbit_ne hu_ne, hbit_ne hv_ne, Bool.or_self]) ?_
      cases hu : asg us[0]! with
      | false => exact Or.inl (validCl_neg asg _ us[0]! (by simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_or, Nat.testBit_or, hbit_self, Bool.true_or]) hu)
      | true =>
        cases hv : asg vs[0]! with
        | false => exact Or.inl (validCl_neg asg _ vs[0]! (by simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_or, Nat.testBit_or, hbit_self, Bool.or_true]) hv)
        | true =>
          right
          refine ⟨by simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_and], ?_⟩
          rw [haux 0 (by omega), hlex_zero, hu, hv]; rfl
    · refine validCl_addLit_pos (by simp only [addLit, ↓reduceIte, Nat.zero_testBit]) ?_
      cases hu : asg us[0]! with
      | true => exact Or.inl (validCl_pos asg _ us[0]! (by simp only [addLit, ↓reduceIte, Nat.zero_or, Nat.testBit_or, hbit_self, Bool.true_or]) hu)
      | false =>
        cases hv : asg vs[0]! with
        | true => exact Or.inl (validCl_pos asg _ vs[0]! (by simp only [addLit, ↓reduceIte, Nat.zero_or, Nat.testBit_or, hbit_self, Bool.or_true]) hv)
        | false =>
          right
          refine ⟨by simp only [addLit, ↓reduceIte, Nat.and_zero], ?_⟩
          rw [haux 0 (by omega), hlex_zero, hu, hv]; rfl
  · have hrpos : 1 ≤ r := by
      have : r ≠ 0 := by simpa using hr0
      omega
    have hr1 : r - 1 + 1 = r := by omega
    have hstep_r : lexEqVal asg us vs r = (lexEqVal asg us vs (r - 1) && (asg us[r]! == asg vs[r]!)) := by
      simpa only [hr1] using hlex_step (r - 1)
    have heqp : asg (base + (r - 1)) = lexEqVal asg us vs (r - 1) := haux (r - 1) (by omega)
    have hneq_pu : base + (r - 1) ≠ us[r]! := by omega
    have hneq_pv : base + (r - 1) ≠ vs[r]! := by omega
    have hneq_pr : base + (r - 1) ≠ base + r := by omega
    have hneq_ur : us[r]! ≠ base + r := by omega
    have hneq_vr : vs[r]! ≠ base + r := by omega
    simp only [List.mem_append, List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl
    · refine validCl_addLit_neg (by simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_or, hbit_ne huv]) ?_
      cases hp : lexEqVal asg us vs (r - 1) with
      | false =>
        left
        refine validCl_addLit_pos (by simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_or, hbit_ne hneq_pu]) ?_
        exact Or.inl (validCl_neg asg _ (base + (r - 1)) (by simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_or, hbit_self]) (heqp.trans hp))
      | true =>
        cases hcur : lexEqVal asg us vs r with
        | false =>
          have ⟨hu, _⟩ := hge r hr hcur (Or.inr hp)
          left
          refine validCl_addLit_pos (by simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_or, hbit_ne hneq_pu]) ?_
          exact Or.inr ⟨by simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_and], hu⟩
        | true =>
          rw [hstep_r, hp, Bool.true_and, beq_iff_eq] at hcur
          cases hv : asg vs[r]! with
          | false =>
            right
            refine ⟨?_, rfl⟩
            apply land_zero_of_disjoint; intro w hw
            simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_or, bit_testBit, decide_eq_true_eq] at hw; subst hw
            simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_or, hbit_ne hneq_pu]
          | true =>
            left
            refine validCl_addLit_pos (by simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_or, hbit_ne hneq_pu]) ?_
            exact Or.inr ⟨by simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_and], hcur.trans hv⟩
    · refine validCl_addLit_pos (by
        simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_or, Nat.testBit_or,
          hbit_ne hneq_pr, hbit_ne hneq_ur, hbit_ne hneq_vr, Bool.or_self]) ?_
      cases hp : lexEqVal asg us vs (r - 1) with
      | false =>
        left; exact validCl_neg asg _ (base + (r - 1)) (by simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_or, Nat.testBit_or, hbit_self, Bool.true_or]) (heqp.trans hp)
      | true =>
        cases hu : asg us[r]! with
        | false => left; exact validCl_neg asg _ us[r]! (by simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_or, Nat.testBit_or, hbit_self, Bool.or_true, Bool.true_or]) hu
        | true =>
          cases hv : asg vs[r]! with
          | false => left; exact validCl_neg asg _ vs[r]! (by simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_or, Nat.testBit_or, hbit_self, Bool.or_true]) hv
          | true =>
            right
            refine ⟨by simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_and], ?_⟩
            rw [haux r (by omega), hstep_r, hp, hu, hv]; rfl
    · refine validCl_addLit_pos (by simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_or, hbit_ne hneq_pr]) ?_
      cases hp : lexEqVal asg us vs (r - 1) with
      | false =>
        left
        refine validCl_addLit_pos (by simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_or, hbit_ne hneq_pv]) ?_
        left
        refine validCl_addLit_pos (by simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_or, hbit_ne hneq_pu]) ?_
        exact Or.inl (validCl_neg asg _ (base + (r - 1)) (by simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_or, hbit_self]) (heqp.trans hp))
      | true =>
        cases hu : asg us[r]! with
        | true =>
          left
          refine validCl_addLit_pos (by simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_or, hbit_ne hneq_pv]) ?_
          left
          refine validCl_addLit_pos (by simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_or, hbit_ne hneq_pu]) ?_
          exact Or.inr ⟨by simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_and], hu⟩
        | false =>
          cases hv : asg vs[r]! with
          | true =>
            left
            refine validCl_addLit_pos (by simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_or, hbit_ne hneq_pv]) ?_
            right
            refine ⟨?_, hv⟩
            apply land_zero_of_disjoint; intro w hw
            simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_or, bit_testBit, decide_eq_true_eq] at hw; subst hw
            simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_or, hbit_ne hneq_pu]
          | false =>
            right
            refine ⟨?_, ?_⟩
            · apply land_zero_of_disjoint; intro w hw
              simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_or, Nat.testBit_or, bit_testBit, Bool.or_eq_true,
                decide_eq_true_eq] at hw
              rcases hw with rfl | rfl
              · simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_or, hbit_ne hneq_pu]
              · simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_or, hbit_ne hneq_pv]
            · rw [haux r (by omega), hstep_r, hp, hu, hv]; rfl
  · have hrpos : 1 ≤ r := by
      have : r ≠ 0 := by simpa using hr0
      omega
    have hr1 : r - 1 + 1 = r := by omega
    have hstep_r : lexEqVal asg us vs r = (lexEqVal asg us vs (r - 1) && (asg us[r]! == asg vs[r]!)) := by
      simpa only [hr1] using hlex_step (r - 1)
    have heqp : asg (base + (r - 1)) = lexEqVal asg us vs (r - 1) := haux (r - 1) (by omega)
    have hneq_pu : base + (r - 1) ≠ us[r]! := by omega
    simp only [List.mem_singleton] at hcl
    subst hcl
    refine validCl_addLit_neg (by simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_or, hbit_ne huv]) ?_
    cases hp : lexEqVal asg us vs (r - 1) with
    | false =>
      left
      refine validCl_addLit_pos (by simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_or, hbit_ne hneq_pu]) ?_
      exact Or.inl (validCl_neg asg _ (base + (r - 1)) (by simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_or, hbit_self]) (heqp.trans hp))
    | true =>
      cases hcur : lexEqVal asg us vs r with
      | false =>
        have ⟨hu, _⟩ := hge r hr hcur (Or.inr hp)
        left
        refine validCl_addLit_pos (by simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_or, hbit_ne hneq_pu]) ?_
        exact Or.inr ⟨by simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_and], hu⟩
      | true =>
        rw [hstep_r, hp, Bool.true_and, beq_iff_eq] at hcur
        cases hv : asg vs[r]! with
        | false =>
          right
          refine ⟨?_, rfl⟩
          apply land_zero_of_disjoint; intro w hw
          simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_or, bit_testBit, decide_eq_true_eq] at hw; subst hw
          simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_or, hbit_ne hneq_pu]
        | true =>
          left
          refine validCl_addLit_pos (by simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_or, hbit_ne hneq_pu]) ?_
          exact Or.inr ⟨by simp only [addLit, Bool.false_eq_true, ↓reduceIte, Nat.zero_and], hcur.trans hv⟩

-- ### Lookup tables verified by `decide +kernel`

private def tripleTable : List (Nat × Nat × Nat × Nat × Nat) := [
  (0, 3, 6, 1, 0), (0, 3, 10, 2, 0), (0, 3, 14, 1, 3), (0, 5, 10, 4, 0), (0, 5, 11, 8, 0), (0, 5, 12, 4, 3),
  (0, 6, 11, 8, 3), (0, 6, 12, 8, 6), (0, 7, 10, 2, 3), (0, 7, 12, 4, 6), (0, 7, 14, 2, 6), (0, 11, 14, 1, 6),
  (1, 4, 7, 1, 16), (1, 4, 11, 2, 15), (1, 4, 15, 1, 2), (1, 6, 11, 4, 13), (1, 6, 12, 8, 9), (1, 6, 13, 4, 16),
  (1, 7, 12, 8, 12), (1, 7, 13, 8, 15), (1, 8, 11, 2, 1), (1, 8, 13, 4, 2), (1, 8, 15, 2, 4), (1, 12, 15, 1, 5),
  (2, 5, 8, 1, 15), (2, 5, 12, 2, 13), (2, 5, 16, 1, 1), (2, 7, 12, 4, 9), (2, 7, 13, 8, 1), (2, 7, 14, 4, 12),
  (2, 8, 13, 8, 4), (2, 8, 14, 8, 7), (2, 9, 12, 2, 16), (2, 9, 14, 4, 15), (2, 9, 16, 2, 2), (2, 13, 16, 1, 4),
  (3, 6, 9, 1, 14), (3, 6, 13, 2, 11), (3, 8, 13, 4, 5), (3, 8, 14, 8, 10), (3, 8, 15, 4, 8), (3, 9, 14, 8, 13),
  (3, 9, 15, 8, 16), (3, 10, 13, 2, 14), (3, 10, 15, 4, 11), (4, 7, 10, 1, 13), (4, 7, 14, 2, 9), (4, 9, 14, 4, 1),
  (4, 9, 15, 8, 2), (4, 9, 16, 4, 4), (4, 10, 15, 8, 5), (4, 10, 16, 8, 8), (4, 11, 14, 2, 12), (4, 11, 16, 4, 7),
  (5, 8, 11, 1, 12), (5, 8, 15, 2, 7), (5, 10, 15, 4, 14), (5, 10, 16, 8, 11), (5, 11, 16, 8, 14), (5, 12, 15, 2, 10),
  (6, 9, 12, 1, 11), (6, 9, 16, 2, 5), (6, 11, 16, 4, 10), (6, 13, 16, 2, 8), (7, 10, 13, 1, 10), (8, 11, 14, 1, 9),
  (9, 12, 15, 1, 8), (10, 13, 16, 1, 7)
]

private def tripleTableOK : Bool :=
  pInd3.all fun (a, b, c) =>
    tripleTable.any fun (a', b', c', s, t) =>
      a' == a && b' == b && c' == c && Qs.contains s && decide (t < 17) &&
      let x := (s * a + t) % 17
      let y := (s * b + t) % 17
      let z := (s * c + t) % 17
      ([0, 3, 6] : List Nat).contains x && ([0, 3, 6] : List Nat).contains y && ([0, 3, 6] : List Nat).contains z

private theorem tripleTable_ok : tripleTableOK = true := by decide +kernel

private def orbitTable : List (Nat × Nat × Nat × Nat × Nat × Nat) := [
  (480904, 0, 3, 0, 3, 1754760), (480904, 0, 5, 0, 5, 1754760), (480904, 1, 4, 0, 3, 1521793), (480904, 1, 6, 0, 5, 1521793),
  (480904, 2, 5, 2, 5, 1754760), (480904, 2, 6, 2, 5, 1521793), (480904, 3, 0, 3, 0, 1754760), (480904, 3, 4, 3, 4, 1754760),
  (480904, 3, 6, 3, 6, 1754760), (480904, 4, 1, 3, 0, 1521793), (480904, 4, 3, 3, 4, 1521793), (480904, 4, 5, 3, 6, 1521793),
  (480904, 5, 0, 5, 0, 1754760), (480904, 5, 2, 5, 2, 1754760), (480904, 5, 4, 5, 4, 1754760), (480904, 6, 1, 5, 0, 1521793),
  (480904, 6, 2, 5, 2, 1521793), (480904, 6, 3, 5, 4, 1521793), (944196, 0, 4, 0, 4, 1754760), (944196, 1, 2, 1, 2, 1754760),
  (944196, 1, 5, 1, 5, 1754760), (944196, 2, 1, 1, 2, 1525328), (944196, 2, 6, 1, 5, 1525328), (944196, 3, 5, 3, 5, 1754760),
  (944196, 3, 6, 3, 5, 1525328), (944196, 4, 0, 4, 0, 1754760), (944196, 4, 5, 4, 5, 1754760), (944196, 4, 6, 4, 5, 1525328),
  (944196, 5, 1, 5, 1, 1754760), (944196, 5, 3, 5, 3, 1754760), (944196, 5, 4, 5, 4, 1754760), (944196, 6, 2, 5, 1, 1525328),
  (944196, 6, 3, 5, 3, 1525328), (944196, 6, 4, 5, 4, 1525328), (944204, 0, 3, 0, 3, 1754760), (944204, 0, 4, 0, 3, 1751176),
  (944204, 1, 2, 1, 2, 1754760), (944204, 1, 5, 1, 5, 1754760), (944204, 2, 1, 1, 2, 1525328), (944204, 2, 6, 1, 5, 1525328),
  (944204, 3, 0, 3, 0, 1754760), (944204, 3, 5, 3, 5, 1754760), (944204, 3, 6, 3, 5, 1525328), (944204, 4, 0, 3, 0, 1751176),
  (944204, 4, 5, 3, 5, 1751176), (944204, 4, 6, 3, 5, 1521744), (944204, 5, 1, 5, 1, 1754760), (944204, 5, 3, 5, 3, 1754760),
  (944204, 5, 4, 5, 3, 1751176), (944204, 6, 2, 5, 1, 1525328), (944204, 6, 3, 5, 3, 1525328), (944204, 6, 4, 5, 3, 1521744),
  (483585, 0, 1, 0, 1, 1754760), (483585, 1, 0, 1, 0, 1754760), (483585, 1, 6, 1, 6, 1754760), (483585, 2, 4, 2, 4, 1754760),
  (483585, 2, 6, 2, 6, 1754760), (483585, 3, 5, 2, 4, 1725640), (483585, 3, 6, 2, 6, 1725640), (483585, 4, 2, 4, 2, 1754760),
  (483585, 4, 5, 4, 5, 1754760), (483585, 5, 3, 4, 2, 1725640), (483585, 5, 4, 4, 5, 1725640), (483585, 6, 1, 6, 1, 1754760),
  (483585, 6, 2, 6, 2, 1754760), (483585, 6, 3, 6, 2, 1725640), (746529, 0, 1, 0, 1, 1754760), (746529, 0, 5, 0, 5, 1754760),
  (746529, 1, 0, 0, 1, 1524929), (746529, 1, 6, 0, 5, 1524929), (746529, 2, 3, 0, 1, 1524250), (746529, 2, 6, 0, 5, 1524250),
  (746529, 3, 2, 0, 1, 1753171), (746529, 3, 5, 0, 5, 1753171), (746529, 4, 5, 4, 5, 1754760), (746529, 4, 6, 4, 5, 1524929),
  (746529, 5, 0, 5, 0, 1754760), (746529, 5, 3, 5, 0, 1753171), (746529, 5, 4, 5, 4, 1754760), (746529, 6, 1, 5, 0, 1524929),
  (746529, 6, 2, 5, 0, 1524250), (746529, 6, 4, 5, 4, 1524929), (1581345, 0, 1, 0, 1, 1754760), (1581345, 1, 0, 0, 1, 1754753),
  (1581345, 2, 3, 2, 3, 1754760), (1581345, 2, 4, 2, 3, 1521800), (1581345, 3, 2, 2, 3, 1725640), (1581345, 3, 5, 2, 3, 1434888),
  (1581345, 4, 2, 2, 3, 1256136), (1581345, 4, 6, 2, 3, 961800), (1581345, 5, 3, 2, 3, 1140552), (1581345, 5, 6, 2, 3, 874888),
  (1581345, 6, 4, 2, 3, 671048), (1581345, 6, 5, 2, 3, 641928), (666115, 0, 1, 0, 1, 1754760), (666115, 0, 2, 0, 1, 1521744),
  (666115, 1, 0, 0, 1, 871745), (666115, 1, 5, 0, 1, 1096578), (666115, 2, 0, 0, 1, 649257), (666115, 2, 6, 0, 1, 415282),
  (666115, 3, 4, 0, 1, 1380596), (666115, 3, 5, 0, 1, 1614123), (666115, 4, 3, 0, 1, 689052), (666115, 4, 6, 0, 1, 460131),
  (666115, 5, 1, 0, 1, 1074381), (666115, 5, 3, 0, 1, 807702), (666115, 6, 2, 0, 1, 142429), (666115, 6, 4, 0, 1, 105126),
  (1714691, 0, 1, 0, 1, 1754760), (1714691, 0, 2, 0, 1, 1521744), (1714691, 1, 0, 1, 0, 1754760), (1714691, 1, 5, 1, 5, 1754760),
  (1714691, 2, 0, 1, 0, 1521744), (1714691, 2, 6, 1, 5, 1521744), (1714691, 3, 4, 3, 4, 1754760), (1714691, 3, 5, 3, 5, 1754760),
  (1714691, 4, 3, 3, 4, 1521744), (1714691, 4, 6, 3, 5, 1521744), (1714691, 5, 1, 5, 1, 1754760), (1714691, 5, 3, 5, 3, 1754760),
  (1714691, 5, 6, 5, 6, 1754760), (1714691, 6, 2, 5, 1, 1521744), (1714691, 6, 4, 5, 3, 1521744), (1714691, 6, 5, 5, 6, 1521744),
  (946323, 0, 1, 0, 1, 1754760), (946323, 0, 2, 0, 1, 1174096), (946323, 1, 0, 1, 0, 1754760), (946323, 1, 3, 1, 3, 1754760),
  (946323, 1, 4, 1, 3, 1751176), (946323, 2, 0, 1, 0, 1174096), (946323, 2, 5, 1, 3, 1174096), (946323, 2, 6, 1, 3, 944720),
  (946323, 3, 1, 3, 1, 1754760), (946323, 3, 5, 3, 5, 1754760), (946323, 3, 6, 3, 5, 1525384), (946323, 4, 1, 3, 1, 1751176),
  (946323, 4, 5, 3, 5, 1751176), (946323, 4, 6, 3, 5, 1521800), (946323, 5, 2, 3, 1, 1174096), (946323, 5, 3, 3, 5, 1174096),
  (946323, 5, 4, 3, 5, 1170512), (946323, 6, 2, 3, 1, 944720), (946323, 6, 3, 3, 5, 944720), (946323, 6, 4, 3, 5, 941136)
]

private def permAt (pw i : Nat) : Nat := (pw >>> (3 * i)) % 8

private def orbitEntryOK (e : Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (w, i, j, a0, b0, pw) := e
  decide (a0 < 7 && b0 < 7) &&
  (List.range 7).all (fun k => decide (permAt pw k < 7)) &&
  (List.range 7).all (fun k1 => (List.range 7).all fun k2 =>
    (permAt pw k1 == permAt pw k2) == (k1 == k2)) &&
  (List.range 7).all (fun k1 => (List.range 7).all fun k2 =>
    wAdjB w (permAt pw k1) (permAt pw k2) == wAdjB w k1 k2) &&
  permAt pw i == a0 && permAt pw j == b0

private def orbitTableOK : Bool :=
  orbitTable.all orbitEntryOK &&
  atlas7.all fun w =>
    (List.range 7).all fun i =>
      (List.range 7).all fun j =>
        !wAdjB w i j || orbitTable.any fun (w', i', j', _, _, _) => w' == w && i' == i && j' == j

private theorem orbitTable_ok : orbitTableOK = true := by decide +kernel

-- ### Paley reflection `x ↦ (6 - x) % 17`

private def flip17 (i : Fin 17) : Fin 17 := ⟨(6 + 17 - i.val) % 17, Nat.mod_lt _ (by decide)⟩

private theorem flip17_invol : ∀ i : Fin 17, flip17 (flip17 i) = i := by decide +kernel
private theorem flip17_adj : ∀ i j : Fin 17, adjB (flip17 i).val (flip17 j).val = adjB i.val j.val := by
  decide +kernel
private theorem flip17_Q : ∀ i : Fin 17, (i.val = 0 ∨ i.val = 3 ∨ i.val = 6) ↔
    ((flip17 i).val = 0 ∨ (flip17 i).val = 3 ∨ (flip17 i).val = 6) := by decide +kernel
private theorem flip17_pairs : ∀ p ∈ flipPairs,
    p.1 < 17 ∧ p.2 < 17 ∧ (6 + 17 - p.1) % 17 = p.2 ∧ (6 + 17 - p.2) % 17 = p.1 := by
  decide

private abbrev bk (e e' : Fin 6) : Prop := e ≠ e' ∧ (e.val < 2 ∨ e'.val < 2)

private lemma bk_page_iff (p : Fin 4) (e : Fin 6) :
    e ∈ ({0, 1} : Finset (Fin 6)) ↔ bk p.succ.succ e := by revert p e; decide

private lemma not_bk_page_iff (p : Fin 4) (e : Fin 6) :
    e ∈ (({2, 3, 4, 5} : Finset (Fin 6)).erase p.succ.succ) ↔ p.succ.succ ≠ e ∧ ¬ bk p.succ.succ e := by
  revert p e; decide

private lemma page_mem_2345 (p : Fin 4) : p.succ.succ ∈ ({2, 3, 4, 5} : Finset (Fin 6)) := by
  revert p; decide

private lemma zero_not_mem_2345_erase (p : Fin 4) :
    (0 : Fin 6) ∉ (({2, 3, 4, 5} : Finset (Fin 6)).erase p.succ.succ) := by
  revert p; decide

private lemma one_not_mem_2345_erase (p : Fin 4) :
    (1 : Fin 6) ∉ (({2, 3, 4, 5} : Finset (Fin 6)).erase p.succ.succ) := by
  revert p; decide

private theorem pTris_ok : ∀ t ∈ pTris, t.1 < 17 ∧ t.2.1 < 17 ∧ t.2.2 < 17 ∧
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
    adjB t.1 t.2.1 = true ∧ adjB t.1 t.2.2 = true ∧ adjB t.2.1 t.2.2 = true := by
  decide +kernel

private theorem pEdges_ok : ∀ e ∈ pEdges, e.1 < 17 ∧ e.2 < 17 ∧ e.1 < e.2 ∧
    adjB e.1 e.2 = true := by decide +kernel

private theorem pInd3_ok : ∀ t ∈ pInd3, t.1 < 17 ∧ t.2.1 < 17 ∧ t.2.2 < 17 ∧
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
    adjB t.1 t.2.1 = false ∧ adjB t.1 t.2.2 = false ∧ adjB t.2.1 t.2.2 = false := by
  decide +kernel

private theorem pNonEdges_ok : ∀ e ∈ pNonEdges, e.1 < 17 ∧ e.2 < 17 ∧ e.1 < e.2 ∧
    adjB e.1 e.2 = false := by decide +kernel

private theorem pInd3_complete : ∀ a b c : Fin 17, a.val < b.val → b.val < c.val →
    adjB a.val b.val = false → adjB a.val c.val = false →
    adjB b.val c.val = false → (a.val, b.val, c.val) ∈ pInd3 := by
  decide +kernel

private theorem nonQ_lt17 : ∀ x ∈ nonQ, x < 17 := by decide
private theorem nonQ_notQ : ∀ x ∈ nonQ, ¬ (x = 0 ∨ x = 3 ∨ x = 6) := by decide

private lemma countP_not_add_countP {α : Type*} (l : List α) (p : α → Bool) :
    l.countP (fun x => !p x) + l.countP p = l.length := by
  induction l with
  | nil => simp
  | cons a t ih => cases h : p a <;> simp [List.countP_cons, h] <;> omega

-- ### Glue + main PaleyBookSAT reduction theorem

private def glue (C : SimpleGraph (Fin 19)) (E : Fin 6 → Finset (Fin 19)) :
    SimpleGraph (Fin 19 ⊕ Fin 6) where
  Adj u v := Sum.elim (fun x => Sum.elim (fun y => C.Adj x y) (fun e => x ∈ E e) v)
    (fun e => Sum.elim (fun y => y ∈ E e) (fun e' => bk e e') v) u
  symm := ⟨fun {u v} h => by
    rcases u with x | e <;> rcases v with y | e' <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h => by
    rcases u with x | e <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact h.ne rfl
    · exact h.1 rfl⟩

private lemma glue_cliqueFree {C : SimpleGraph (Fin 19)} {E : Fin 6 → Finset (Fin 19)}
    (hC4 : C.CliqueFree 4)
    (h1 : ∀ e t, C.IsNClique 3 t → ¬ t ⊆ E e)
    (h2 : ∀ e e', bk e e' → ∀ x y, x ∈ E e → x ∈ E e' → y ∈ E e → y ∈ E e' → ¬ C.Adj x y)
    (h0 : ∀ x, x ∈ E 0 → x ∈ E 1 → False) : (glue C E).CliqueFree 4 := by
  classical
  intro S hS
  have hcard : S.toLeft.card + S.toRight.card = 4 := by
    rw [Finset.card_toLeft_add_card_toRight, hS.card_eq]
  have hL : C.IsClique (S.toLeft : Set (Fin 19)) := fun x hx y hy hxy =>
    hS.isClique (Finset.mem_toLeft.mp hx) (Finset.mem_toLeft.mp hy) (by simpa using hxy)
  have hLR : ∀ x ∈ S.toLeft, ∀ e ∈ S.toRight, x ∈ E e := fun x hx e he =>
    hS.isClique (Finset.mem_toLeft.mp hx) (Finset.mem_toRight.mp he) (by simp)
  have hR : ∀ e ∈ S.toRight, ∀ e' ∈ S.toRight, e ≠ e' → bk e e' := fun e he e' he' hne =>
    hS.isClique (Finset.mem_toRight.mp he) (Finset.mem_toRight.mp he') (by simpa using hne)
  have hP : (S.toRight.filter (fun e => 2 ≤ e.val)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun e he e' he' => ?_
    rw [Finset.mem_filter] at he he'
    by_contra hne
    have := (hR e he.1 e' he'.1 hne).2
    omega
  have hQ : (S.toRight.filter (fun e => ¬ 2 ≤ e.val)).card ≤ 2 := by
    have key : ∀ e : Fin 6, ¬ 2 ≤ e.val → e ∈ ({0, 1} : Finset (Fin 6)) := by decide
    have hsub : S.toRight.filter (fun e => ¬ 2 ≤ e.val) ⊆ ({0, 1} : Finset (Fin 6)) :=
      fun e he => key e (Finset.mem_filter.mp he).2
    exact (Finset.card_le_card hsub).trans (by decide)
  have hsplit := Finset.card_filter_add_card_filter_not (s := S.toRight) (fun e : Fin 6 => 2 ≤ e.val)
  have hcases : S.toRight.card = 0 ∨ S.toRight.card = 1 ∨ S.toRight.card = 2 ∨ S.toRight.card = 3 := by omega
  rcases hcases with h | h | h | h
  · exact hC4 S.toLeft ⟨hL, by omega⟩
  · obtain ⟨e, he⟩ := Finset.card_eq_one.mp h
    exact h1 e S.toLeft ⟨hL, by omega⟩ (fun x hx => hLR x hx e (by simp [he]))
  · obtain ⟨e, e', hne, he⟩ := Finset.card_eq_two.mp h
    obtain ⟨x, y, hxy, hxyL⟩ := Finset.card_eq_two.mp (show S.toLeft.card = 2 by omega)
    exact h2 e e' (hR e (by simp [he]) e' (by simp [he]) hne) x y
      (hLR x (by simp [hxyL]) e (by simp [he])) (hLR x (by simp [hxyL]) e' (by simp [he]))
      (hLR y (by simp [hxyL]) e (by simp [he])) (hLR y (by simp [hxyL]) e' (by simp [he]))
      (hL (by simp [hxyL]) (by simp [hxyL]) hxy)
  · obtain ⟨e, e', e'', h12, h13, h23, he⟩ := Finset.card_eq_three.mp h
    obtain ⟨x, hxL⟩ := Finset.card_eq_one.mp (show S.toLeft.card = 1 by omega)
    have key : ∀ e e' e'' : Fin 6, bk e e' → bk e e'' → bk e' e'' →
        (e = 0 ∨ e' = 0 ∨ e'' = 0) ∧ (e = 1 ∨ e' = 1 ∨ e'' = 1) := by decide
    obtain ⟨k0, k1⟩ := key e e' e'' (hR e (by simp [he]) e' (by simp [he]) h12)
      (hR e (by simp [he]) e'' (by simp [he]) h13) (hR e' (by simp [he]) e'' (by simp [he]) h23)
    have h0R : (0 : Fin 6) ∈ S.toRight := by rcases k0 with k | k | k <;> rw [← k] <;> simp [he]
    have h1R : (1 : Fin 6) ∈ S.toRight := by rcases k1 with k | k | k <;> rw [← k] <;> simp [he]
    exact h0 x (hLR x (by simp [hxL]) 0 h0R) (hLR x (by simp [hxL]) 1 h1R)

private lemma glue_indep {C : SimpleGraph (Fin 19)} {E : Fin 6 → Finset (Fin 19)}
    (hX4 : ∀ t, Cᶜ.IsNClique 4 t → ¬ Disjoint t (E 0))
    (hY4 : ∀ t, Cᶜ.IsNClique 4 t → ¬ Disjoint t (E 1))
    (hcov : ∀ t : Finset (Fin 19), Cᶜ.IsClique (t : Set (Fin 19)) →
      t.card + (Finset.univ.filter (fun i : Fin 4 => Disjoint t (E i.succ.succ))).card ≤ 4) :
    (glue C E)ᶜ.CliqueFree 5 := by
  classical
  intro S hS
  have hcard : S.toLeft.card + S.toRight.card = 5 := by
    rw [Finset.card_toLeft_add_card_toRight, hS.card_eq]
  have hL : Cᶜ.IsClique (S.toLeft : Set (Fin 19)) := fun x hx y hy hxy =>
    ⟨hxy, fun h => (hS.isClique (Finset.mem_toLeft.mp hx) (Finset.mem_toLeft.mp hy)
      (by simpa using hxy)).2 h⟩
  have hLR : ∀ x ∈ S.toLeft, ∀ e ∈ S.toRight, x ∉ E e := fun x hx e he h =>
    (hS.isClique (Finset.mem_toLeft.mp hx) (Finset.mem_toRight.mp he) (by simp)).2 h
  have hR : ∀ e ∈ S.toRight, ∀ e' ∈ S.toRight, e ≠ e' → ¬ bk e e' := fun e he e' he' hne h =>
    (hS.isClique (Finset.mem_toRight.mp he) (Finset.mem_toRight.mp he') (by simpa using hne)).2 h
  have only (s : Fin 6) (hs : s.val < 2) (h : s ∈ S.toRight) : S.toRight.card ≤ 1 := by
    have k : ∀ f ∈ S.toRight, f = s := fun f hf => by
      by_contra hfs
      exact hR s h f hf (Ne.symm hfs) ⟨Ne.symm hfs, Or.inl hs⟩
    exact Finset.card_le_one.mpr fun e he e' he' => by rw [k e he, k e' he']
  by_cases h0 : (0 : Fin 6) ∈ S.toRight
  · have hle1 := only 0 (by decide) h0
    have hpos : 0 < S.toRight.card := Finset.card_pos.mpr ⟨0, h0⟩
    exact hX4 S.toLeft ⟨hL, by omega⟩ (Finset.disjoint_left.mpr fun x hx hxE => hLR x hx 0 h0 hxE)
  by_cases h1 : (1 : Fin 6) ∈ S.toRight
  · have hle1 := only 1 (by decide) h1
    have hpos : 0 < S.toRight.card := Finset.card_pos.mpr ⟨1, h1⟩
    exact hY4 S.toLeft ⟨hL, by omega⟩ (Finset.disjoint_left.mpr fun x hx hxE => hLR x hx 1 h1 hxE)
  have hsub : S.toRight ⊆
      (Finset.univ.filter (fun i : Fin 4 => Disjoint S.toLeft (E i.succ.succ))).map
        ((Fin.succEmb 4).trans (Fin.succEmb 5)) := by
    intro e he
    rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨j, rfl⟩
    · exact absurd he h0
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
    · exact absurd he h1
    refine Finset.mem_map.mpr ⟨i, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Finset.disjoint_left.mpr fun x hx hxE => hLR x hx _ he hxE
  have hle := Finset.card_le_card hsub
  rw [Finset.card_map] at hle
  have := hcov S.toLeft hL
  omega

private lemma send_cl {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (e : G ↪g H) {k : ℕ} {S : Finset α} (hs : G.IsNClique k S) :
    H.IsNClique k (S.map e.toEmbedding) := by
  refine ⟨?_, (Finset.card_map _).trans hs.card_eq⟩
  intro x hx y hy hxy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
  exact e.map_adj_iff.mpr (hs.isClique hi hj (fun h => hxy (congrArg e h)))

set_option maxHeartbeats 1600000 in
/-- Master reduction from a `(C, N, X, Y)` book instance with some page of size `5`
to `(P17Class ∧ Atlas7 ∧ PaleyCover)` plus the 55 canonical Paley(17) × G₇ directed-edge orbit SAT refutations. -/
theorem reduce_paley (xLo xHi yLo : Nat)
    (hP17 : ∀ D : SimpleGraph (Fin 17), D.CliqueFree 4 → Dᶜ.CliqueFree 4 →
      ∃ e : Fin 17 ≃ Fin 17, ∀ i j : Fin 17, i < j →
        (D.Adj (e i) (e j) ↔ p17word.testBit (j.val * (j.val - 1) / 2 + i.val) = true))
    (hAtlas7 : ∀ G : SimpleGraph (Fin 7), G.CliqueFree 3 → Gᶜ.CliqueFree 4 →
      ∃ w ∈ atlas7, ∃ e : Fin 7 ≃ Fin 7, ∀ i j : Fin 7, i < j →
        (G.Adj (e i) (e j) ↔ w.testBit (j.val * (j.val - 1) / 2 + i.val) = true))
    (hCover : ∀ (D : SimpleGraph (Fin 17)) (S : Fin 4 → Finset (Fin 17)),
      (∀ i j : Fin 17, D.Adj i j ↔ adjB i.val j.val = true) →
      (∀ k t, D.IsNClique 3 t → ¬ t ⊆ S k) →
      (∀ t : Finset (Fin 17), Dᶜ.IsClique t →
        t.card + (Finset.univ.filter (fun k => Disjoint t (S k))).card ≤ 4) → False)
    (hAll : ∀ e ∈ orbitTable, OrbitUnsat e.1 e.2.2.2.1 e.2.2.2.2.1 xLo xHi yLo)
    (C : SimpleGraph (Fin 19)) (N : Fin 4 → Finset (Fin 19))
    (hC4 : C.CliqueFree 4)
    (hN : ∀ i, (N i).card ≤ 13 ∧ ∀ t, C.IsNClique 3 t → ¬ t ⊆ N i)
    (hcov : ∀ t : Finset (Fin 19), Cᶜ.IsClique t →
      t.card + (Finset.univ.filter (fun i => Disjoint t (N i))).card ≤ 4)
    (X Y : Finset (Fin 19))
    (hX : (∀ t, C.IsNClique 3 t → ¬ t ⊆ X) ∧
          (∀ i, C.IsIndepSet (↑(X ∩ N i) : Set (Fin 19))) ∧
          (∀ t, Cᶜ.IsNClique 4 t → ¬ Disjoint t X))
    (hY : (∀ t, C.IsNClique 3 t → ¬ t ⊆ Y) ∧
          (∀ i, C.IsIndepSet (↑(Y ∩ N i) : Set (Fin 19))) ∧
          (∀ t, Cᶜ.IsNClique 4 t → ¬ Disjoint t Y))
    (hdis : Disjoint X Y)
    (hXlo : xLo ≤ X.card) (hXhi : X.card ≤ xHi) (hYlo : yLo ≤ Y.card)
    (hN5 : ∃ p : Fin 4, (N p).card = 5) : False := by
  classical
  let E : Fin 6 → Finset (Fin 19) := Fin.cons X (Fin.cons Y N)
  let G : SimpleGraph (Fin 19 ⊕ Fin 6) := glue C E
  have E0 : E 0 = X := rfl
  have E1 : E 1 = Y := rfl
  have Ej : ∀ j : Fin 4, E j.succ.succ = N j := fun _ => rfl
  have hG4 : G.CliqueFree 4 := by
    apply glue_cliqueFree hC4
    · intro e t ht hsub
      rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨e, rfl⟩
      · exact hX.1 t ht hsub
      rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨j, rfl⟩
      · exact hY.1 t ht hsub
      · exact (hN j).2 t ht hsub
    · intro e e' hb x y hx hx' hy hy' hxy
      have hne : x ≠ y := hxy.ne
      rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨e, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ e' with rfl | ⟨e', rfl⟩
      · exact hb.1 rfl
      · rcases Fin.eq_zero_or_eq_succ e' with rfl | ⟨j, rfl⟩
        · exact Finset.disjoint_left.mp hdis hx hx'
        · exact hX.2.1 j (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hx, hx'⟩))
            (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hy, hy'⟩)) hne hxy
      · rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨j, rfl⟩
        · exact Finset.disjoint_left.mp hdis hx' hx
        · exact hX.2.1 j (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hx', hx⟩))
            (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hy', hy⟩)) hne hxy
      · rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨j, rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ e' with rfl | ⟨j', rfl⟩
        · exact hb.1 rfl
        · exact hY.2.1 j' (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hx, hx'⟩))
            (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hy, hy'⟩)) hne hxy
        · exact hY.2.1 j (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hx', hx⟩))
            (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hy', hy⟩)) hne hxy
        · exfalso; have := hb.2; simp only [Fin.val_succ] at this; omega
    · intro x hx hy; exact Finset.disjoint_left.mp hdis hx hy
  have hG5 : Gᶜ.CliqueFree 5 :=
    glue_indep (fun t ht => by rw [E0]; exact hX.2.2 t ht)
      (fun t ht => by rw [E1]; exact hY.2.2 t ht)
      (fun t ht => by simpa only [Ej] using hcov t ht)
  obtain ⟨p, hp5⟩ := hN5
  let vp : Fin 19 ⊕ Fin 6 := .inr p.succ.succ
  let P_nbr : Finset (Fin 19 ⊕ Fin 6) := (N p).disjSum ({0, 1} : Finset (Fin 6))
  let P_non : Finset (Fin 19 ⊕ Fin 6) := (N p)ᶜ.disjSum (({2, 3, 4, 5} : Finset (Fin 6)).erase p.succ.succ)
  have h_nbr_iff (w : Fin 19 ⊕ Fin 6) : w ∈ P_nbr ↔ G.Adj vp w := by
    rcases w with x | e
    · simp [P_nbr, G, glue, vp, Ej]
    · simp only [P_nbr, Finset.inr_mem_disjSum, G, glue, vp, Sum.elim_inr]
      exact bk_page_iff p e
  have h_non_iff (w : Fin 19 ⊕ Fin 6) : w ∈ P_non ↔ Gᶜ.Adj vp w := by
    rcases w with x | e
    · simp only [P_non, Finset.inl_mem_disjSum, Finset.mem_compl, G.compl_adj]
      exact ⟨fun hx => ⟨by simp [vp], fun hadj => hx hadj⟩, fun h => h.2⟩
    · simp only [P_non, Finset.inr_mem_disjSum, G.compl_adj, vp, ne_eq, Sum.inr.injEq]
      exact not_bk_page_iff p e
  have hP_nbr_card : P_nbr.card = 7 := by
    rw [Finset.card_disjSum, hp5]; decide
  have hP_non_card : P_non.card = 17 := by
    rw [Finset.card_disjSum, Finset.card_compl, Fintype.card_fin, hp5,
      Finset.card_erase_of_mem (page_mem_2345 p)]; decide
  -- Enumerate P_non (size 17) and classify via P17Class.classify
  obtain ⟨fM, hfM⟩ := Function.Embedding.exists_of_card_eq_finset (α := Fin 17) (s := P_non) (by simpa using hP_non_card.symm)
  have hfM_mem (i : Fin 17) : Gᶜ.Adj vp (fM i) :=
    (h_non_iff _).mp (hfM ▸ Finset.mem_map_of_mem fM (Finset.mem_univ i))
  let D := G.comap fM
  let eD : D ↪g G := SimpleGraph.Embedding.comap fM G
  let eDc : Dᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv eD
  have hD4 : D.CliqueFree 4 := hG4.comap eD.isContained
  have hDc4 : Dᶜ.CliqueFree 4 := by
    intro t ht
    apply hG5 _ ((send_cl eDc ht).insert (a := vp) ?_)
    intro w hw; obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hw; exact hfM_mem i
  obtain ⟨e17, he17⟩ := hP17 D hD4 hDc4
  have h17_adj (i j : Fin 17) : G.Adj (fM (e17 i)) (fM (e17 j)) ↔ adjB i.val j.val = true := by
    change D.Adj (e17 i) (e17 j) ↔ _
    rcases lt_trichotomy i j with h | rfl | h
    · rw [he17 i j h, p17_adj i j h]
    · simp [adjB_irrefl i]
    · rw [D.adj_comm, he17 j i h, p17_adj j i h, adjB_symm]
  -- Locate the 3 other pages inside Fin 17 (forming an independent 3-set in Paley(17))
  have hM_surj (w : Fin 19 ⊕ Fin 6) (hw : w ∈ P_non) : ∃ i : Fin 17, fM (e17 i) = w := by
    rw [← hfM, Finset.mem_map] at hw
    obtain ⟨k, _, rfl⟩ := hw
    exact ⟨e17.symm k, by simp⟩
  let otherPages : Finset (Fin 4) := Finset.univ.erase p
  have hop_card : otherPages.card = 3 := by simp [otherPages]
  obtain ⟨q0, q1, q2, hq01, hq02, hq12, hq_eq⟩ := Finset.card_eq_three.mp hop_card
  have hqp (q : Fin 4) (hq : q ∈ otherPages) : (Sum.inr q.succ.succ : Fin 19 ⊕ Fin 6) ∈ P_non := by
    rw [h_non_iff, G.compl_adj]
    have hne : q ≠ p := (Finset.mem_erase.mp hq).1
    refine ⟨by intro h; exact hne (Fin.succ_injective _ (Fin.succ_injective _ (Sum.inr.inj h).symm)), ?_⟩
    change ¬ bk p.succ.succ q.succ.succ
    intro hb; have := hb.2; simp only [Fin.val_succ] at this; omega
  obtain ⟨i0, hi0⟩ := hM_surj _ (hqp q0 (by simp [hq_eq]))
  obtain ⟨i1, hi1⟩ := hM_surj _ (hqp q1 (by simp [hq_eq]))
  obtain ⟨i2, hi2⟩ := hM_surj _ (hqp q2 (by simp [hq_eq]))
  have hi_inj : Function.Injective (fun i : Fin 17 => fM (e17 i)) := fM.injective.comp e17.injective
  have hi01 : i0 ≠ i1 := fun h => hq01 (Fin.succ_injective _ (Fin.succ_injective _ (Sum.inr.inj (hi0.symm.trans ((congrArg (fun x => fM (e17 x)) h).trans hi1)))))
  have hi02 : i0 ≠ i2 := fun h => hq02 (Fin.succ_injective _ (Fin.succ_injective _ (Sum.inr.inj (hi0.symm.trans ((congrArg (fun x => fM (e17 x)) h).trans hi2)))))
  have hi12 : i1 ≠ i2 := fun h => hq12 (Fin.succ_injective _ (Fin.succ_injective _ (Sum.inr.inj (hi1.symm.trans ((congrArg (fun x => fM (e17 x)) h).trans hi2)))))
  have hna_pages : ∀ a b : Fin 17, ∀ qa qb : Fin 4,
      fM (e17 a) = .inr qa.succ.succ → fM (e17 b) = .inr qb.succ.succ →
      adjB a.val b.val = false := by
    intro a b qa qb ha hb
    by_contra h
    have ht : adjB a.val b.val = true := by cases hc : adjB a.val b.val <;> simp_all
    have hadj := (h17_adj a b).mpr ht
    rw [ha, hb] at hadj
    change bk qa.succ.succ qb.succ.succ at hadj
    have := hadj.2; simp only [Fin.val_succ] at this; omega
  -- Sort (i0, i1, i2) into (j0 < j1 < j2) and map to {0, 3, 6} via tripleTable
  let jSet : Finset (Fin 17) := {i0, i1, i2}
  have hj_card : jSet.card = 3 := by simp [jSet, Finset.card_insert_of_notMem, hi01, hi02, hi12]
  let js := jSet.sort (· ≤ ·)
  have hjs_len : js.length = 3 := by rw [Finset.length_sort, hj_card]
  have hjs_mem (x : Fin 17) : x ∈ js ↔ x = i0 ∨ x = i1 ∨ x = i2 := by
    simp [js, jSet]
  let a := js[0]'(by omega)
  let b := js[1]'(by omega)
  let c := js[2]'(by omega)
  have hab : a.val < b.val := by
    have hle : a ≤ b := List.pairwise_iff_getElem.mp (jSet.pairwise_sort (· ≤ ·)) 0 1
      (by change 0 < js.length; omega) (by change 1 < js.length; omega) (by omega)
    have hne : a ≠ b := List.pairwise_iff_getElem.mp (jSet.sort_nodup (· ≤ ·)) 0 1
      (by change 0 < js.length; omega) (by change 1 < js.length; omega) (by omega)
    exact lt_of_le_of_ne hle (Fin.val_ne_of_ne hne)
  have hbc : b.val < c.val := by
    have hle : b ≤ c := List.pairwise_iff_getElem.mp (jSet.pairwise_sort (· ≤ ·)) 1 2
      (by change 1 < js.length; omega) (by change 2 < js.length; omega) (by omega)
    have hne : b ≠ c := List.pairwise_iff_getElem.mp (jSet.sort_nodup (· ≤ ·)) 1 2
      (by change 1 < js.length; omega) (by change 2 < js.length; omega) (by omega)
    exact lt_of_le_of_ne hle (Fin.val_ne_of_ne hne)
  have hna_abc : adjB a.val b.val = false ∧ adjB a.val c.val = false ∧
      adjB b.val c.val = false := by
    have hpage_of (x : Fin 17) (hx : x ∈ js) : ∃ q : Fin 4, fM (e17 x) = .inr q.succ.succ := by
      rcases (hjs_mem x).mp hx with rfl | rfl | rfl
      · exact ⟨q0, hi0⟩
      · exact ⟨q1, hi1⟩
      · exact ⟨q2, hi2⟩
    obtain ⟨qa, hqa⟩ := hpage_of a (List.getElem_mem _)
    obtain ⟨qb, hqb⟩ := hpage_of b (List.getElem_mem _)
    obtain ⟨qc, hqc⟩ := hpage_of c (List.getElem_mem _)
    exact ⟨hna_pages a b qa qb hqa hqb, hna_pages a c qa qc hqa hqc, hna_pages b c qb qc hqb hqc⟩
  have habc_mem : (a.val, b.val, c.val) ∈ pInd3 :=
    pInd3_complete a b c hab hbc hna_abc.1 hna_abc.2.1 hna_abc.2.2
  have htr := List.all_eq_true.mp tripleTable_ok (a.val, b.val, c.val) habc_mem
  rw [List.any_eq_true] at htr
  obtain ⟨⟨a', b', c', s, t⟩, _, htr_ok⟩ := htr
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at htr_ok
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hs⟩, ht⟩, ⟨⟨hxa, hxb⟩, hxc⟩⟩ := htr_ok
  let σ : Fin 17 ≃ Fin 17 := Equiv.ofBijective (aff s t)
    ⟨aff_inj hs ht, Finite.surjective_of_injective (aff_inj hs ht)⟩
  let gM0 : Fin 17 → Fin 19 ⊕ Fin 6 := fun i => fM (e17 (σ.symm i))
  have gM0_inj : Function.Injective gM0 := hi_inj.comp σ.symm.injective
  have gM0_adj (i j : Fin 17) : G.Adj (gM0 i) (gM0 j) ↔ adjB i.val j.val = true := by
    rw [h17_adj]
    have h := aff_adj hs ht (σ.symm i) (σ.symm j)
    have h1 : aff s t (σ.symm i) = i := Equiv.apply_symm_apply σ i
    have h2 : aff s t (σ.symm j) = j := Equiv.apply_symm_apply σ j
    rw [h1, h2] at h; rw [h]
  have gM0_mem (i : Fin 17) : gM0 i ∈ P_non := by
    rw [← hfM]; exact Finset.mem_map_of_mem fM (Finset.mem_univ _)
  have hQ0 : ∀ q : Fin 17, (q.val = 0 ∨ q.val = 3 ∨ q.val = 6) ↔
      ∃ j : Fin 4, j ≠ p ∧ gM0 q = .inr j.succ.succ := by
    -- The image of {a, b, c} under σ is a 3-element subset of {0, 3, 6}, hence equals {0, 3, 6}!
    have hsub : ({σ a, σ b, σ c} : Finset (Fin 17)) ⊆ ({0, 3, 6} : Finset (Fin 17)) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxa hxb hxc
      rcases hx with rfl | rfl | rfl
      · rcases hxa with h | h | h
        · left; exact Fin.ext h
        · right; left; exact Fin.ext h
        · right; right; exact Fin.ext h
      · rcases hxb with h | h | h
        · left; exact Fin.ext h
        · right; left; exact Fin.ext h
        · right; right; exact Fin.ext h
      · rcases hxc with h | h | h
        · left; exact Fin.ext h
        · right; left; exact Fin.ext h
        · right; right; exact Fin.ext h
    have hcard_l : ({σ a, σ b, σ c} : Finset (Fin 17)).card = 3 := by
      have hab' : a ≠ b := fun h => Nat.ne_of_lt hab (congrArg Fin.val h)
      have hac' : a ≠ c := fun h => Nat.ne_of_lt (hab.trans hbc) (congrArg Fin.val h)
      have hbc' : b ≠ c := fun h => Nat.ne_of_lt hbc (congrArg Fin.val h)
      simp [Finset.card_insert_of_notMem, σ.injective.ne hab', σ.injective.ne hac', σ.injective.ne hbc']
    have heq036 : ({σ a, σ b, σ c} : Finset (Fin 17)) = {0, 3, 6} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard_l]; decide)
    have hmem_abc (x : Fin 17) : x ∈ ({a, b, c} : Finset (Fin 17)) ↔ x ∈ jSet := by
      have h1 : x ∈ ({a, b, c} : Finset (Fin 17)) ↔ x ∈ js := by
        have hjs3 : js = [a, b, c] := by
          cases hjs : js with
          | nil => rw [hjs] at hjs_len; simp at hjs_len
          | cons x0 r1 =>
            cases r1 with
            | nil => rw [hjs] at hjs_len; simp at hjs_len
            | cons x1 r2 =>
              cases r2 with
              | nil => rw [hjs] at hjs_len; simp at hjs_len
              | cons x2 r3 =>
                cases r3 with
                | nil => simp [a, b, c, hjs]
                | cons _ _ => rw [hjs] at hjs_len; simp at hjs_len
        rw [hjs3]; simp
      rw [h1, hjs_mem]; simp [jSet]
    intro q
    constructor
    · intro hq
      have hq' : q ∈ ({0, 3, 6} : Finset (Fin 17)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; exact hq
      rw [← heq036] at hq'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
      have hpre : σ.symm q ∈ jSet := by
        rw [← hmem_abc]
        rcases hq' with rfl | rfl | rfl <;> simp
      simp only [jSet, Finset.mem_insert, Finset.mem_singleton] at hpre
      rcases hpre with h | h | h
      · exact ⟨q0, (Finset.mem_erase.mp (hq_eq.symm ▸ Finset.mem_insert_self q0 _)).1,
          by rw [show gM0 q = fM (e17 (σ.symm q)) from rfl, h, hi0]⟩
      · exact ⟨q1, (Finset.mem_erase.mp (hq_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self q1 _))).1,
          by rw [show gM0 q = fM (e17 (σ.symm q)) from rfl, h, hi1]⟩
      · exact ⟨q2, (Finset.mem_erase.mp (hq_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self q2)))).1,
          by rw [show gM0 q = fM (e17 (σ.symm q)) from rfl, h, hi2]⟩
    · rintro ⟨j, hjp, hjq⟩
      have hj_mem : j ∈ otherPages := Finset.mem_erase.mpr ⟨hjp, Finset.mem_univ _⟩
      rw [hq_eq] at hj_mem
      have hpre : σ.symm q ∈ jSet := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj_mem
        rcases hj_mem with rfl | rfl | rfl
        · exact Finset.mem_insert_self i0 _ |> fun h => (hi_inj (hjq.trans hi0.symm)) ▸ h
        · exact (Finset.mem_insert_of_mem (Finset.mem_insert_self i1 _)) |> fun h => (hi_inj (hjq.trans hi1.symm)) ▸ h
        · exact (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self i2))) |> fun h => (hi_inj (hjq.trans hi2.symm)) ▸ h
      rw [← hmem_abc] at hpre
      have hq' : q ∈ ({σ a, σ b, σ c} : Finset (Fin 17)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpre ⊢
        rcases hpre with h | h | h
        · left; rw [← h, Equiv.apply_symm_apply]
        · right; left; rw [← h, Equiv.apply_symm_apply]
        · right; right; rw [← h, Equiv.apply_symm_apply]
      rw [heq036] at hq'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
      rcases hq' with rfl | rfl | rfl <;> simp
  -- Now apply flip17 if needed to enforce lex symmetry break on spine end a = Sum.inr 0
  let weight (f : Fin 17 → Fin 19 ⊕ Fin 6) (ps : List (Nat × Nat)) (fst : Bool) : Nat :=
    (List.range ps.length).foldl (fun acc r =>
      let idx := if fst then (ps[r]!).1 else (ps[r]!).2
      if h : idx < 17 then
        if G.Adj (f ⟨idx, h⟩) (.inr 0) then acc + 2 ^ (ps.length - 1 - r) else acc
      else acc) 0
  let gM : Fin 17 → Fin 19 ⊕ Fin 6 :=
    if weight gM0 flipPairs false ≤ weight gM0 flipPairs true then gM0 else fun i => gM0 (flip17 i)
  have gM_inj : Function.Injective gM := by
    dsimp only [gM]; split_ifs
    · exact gM0_inj
    · exact gM0_inj.comp (Function.LeftInverse.injective flip17_invol)
  have gM_adj (i j : Fin 17) : G.Adj (gM i) (gM j) ↔ adjB i.val j.val = true := by
    dsimp only [gM]; split_ifs
    · exact gM0_adj i j
    · rw [gM0_adj, flip17_adj]
  have gM_mem (i : Fin 17) : gM i ∈ P_non := by
    dsimp only [gM]; split_ifs
    · exact gM0_mem i
    · exact gM0_mem (flip17 i)
  have gM_Q (q : Fin 17) : (q.val = 0 ∨ q.val = 3 ∨ q.val = 6) ↔
      ∃ j : Fin 4, j ≠ p ∧ gM q = .inr j.succ.succ := by
    dsimp only [gM]; split_ifs
    · exact hQ0 q
    · rw [flip17_Q q]; exact hQ0 (flip17 q)
  have gM_lex_w : weight gM flipPairs false ≤ weight gM flipPairs true := by
    dsimp only [gM]; split_ifs with h
    · exact h
    · -- Swapping via flip17 swaps weight false and weight true!
      have hswap : weight (fun i => gM0 (flip17 i)) flipPairs false = weight gM0 flipPairs true ∧
          weight (fun i => gM0 (flip17 i)) flipPairs true = weight gM0 flipPairs false := by
        have gen (b : Bool) : ∀ (l : List Nat) (acc : Nat), (∀ r ∈ l, r < flipPairs.length) →
            l.foldl (fun acc r =>
              let idx := if b then (flipPairs[r]!).1 else (flipPairs[r]!).2
              if h : idx < 17 then
                if G.Adj (gM0 (flip17 ⟨idx, h⟩)) (.inr 0) then acc + 2 ^ (flipPairs.length - 1 - r) else acc
              else acc) acc =
            l.foldl (fun acc r =>
              let idx := if !b then (flipPairs[r]!).1 else (flipPairs[r]!).2
              if h : idx < 17 then
                if G.Adj (gM0 ⟨idx, h⟩) (.inr 0) then acc + 2 ^ (flipPairs.length - 1 - r) else acc
              else acc) acc := by
          intro l
          induction l with
          | nil => intro acc _; rfl
          | cons r rs ih =>
            intro acc hl
            rw [List.foldl_cons, List.foldl_cons]
            have hr : r < flipPairs.length := hl r List.mem_cons_self
            have hmem : flipPairs[r]! ∈ flipPairs := by
              rw [getElem!_pos flipPairs r hr]; exact List.getElem_mem hr
            obtain ⟨hlt1, hlt2, hf1, hf2⟩ := flip17_pairs _ hmem
            have he1 : flip17 ⟨(flipPairs[r]!).1, hlt1⟩ = ⟨(flipPairs[r]!).2, hlt2⟩ := Fin.ext hf1
            have he2 : flip17 ⟨(flipPairs[r]!).2, hlt2⟩ = ⟨(flipPairs[r]!).1, hlt1⟩ := Fin.ext hf2
            have hstep :
                (let idx := if b then (flipPairs[r]!).1 else (flipPairs[r]!).2
                 if h : idx < 17 then
                   if G.Adj (gM0 (flip17 ⟨idx, h⟩)) (.inr 0) then acc + 2 ^ (flipPairs.length - 1 - r) else acc
                 else acc) =
                (let idx := if !b then (flipPairs[r]!).1 else (flipPairs[r]!).2
                 if h : idx < 17 then
                   if G.Adj (gM0 ⟨idx, h⟩) (.inr 0) then acc + 2 ^ (flipPairs.length - 1 - r) else acc
                 else acc) := by
              cases b
              · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, hlt2, hlt1, ↓reduceDIte, he2]
              · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, hlt1, hlt2, ↓reduceDIte, he1]
            rw [hstep]
            exact ih _ (fun x hx => hl x (List.mem_cons_of_mem r hx))
        exact ⟨gen false _ 0 (fun r hr => List.mem_range.mp hr), gen true _ 0 (fun r hr => List.mem_range.mp hr)⟩
      omega
  -- Now inspect P_nbr (size 7)
  obtain ⟨fN, hfN⟩ := Function.Embedding.exists_of_card_eq_finset (α := Fin 7) (s := P_nbr) (by simpa using hP_nbr_card.symm)
  have hfN_mem (j : Fin 7) : G.Adj vp (fN j) :=
    (h_nbr_iff _).mp (hfN ▸ Finset.mem_map_of_mem fN (Finset.mem_univ j))
  let GN := G.comap fN
  let eN : GN ↪g G := SimpleGraph.Embedding.comap fN G
  have hGN3 : GN.CliqueFree 3 := by
    intro t ht
    apply hG4 _ ((send_cl eN ht).insert (a := vp) ?_)
    intro w hw; obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hw; exact hfN_mem j
  -- Case 1: GN has an independent 4-set => no_cover_of_iso kills it immediately!
  by_cases hGN4 : GNᶜ.CliqueFree 4
  swap
  · unfold SimpleGraph.CliqueFree at hGN4
    push_neg at hGN4
    obtain ⟨s, hs⟩ := hGN4
    obtain ⟨u, hu⟩ := Function.Embedding.exists_of_card_eq_finset (α := Fin 4) (s := s) (by simpa using hs.card_eq.symm)
    have hu_mem (k : Fin 4) : u k ∈ s := hu ▸ Finset.mem_map_of_mem u (Finset.mem_univ k)
    let D' := G.comap gM
    let S4 : Fin 4 → Finset (Fin 17) := fun k => Finset.univ.filter (fun i => G.Adj (fN (u k)) (gM i))
    refine hCover D' S4 (fun i j => gM_adj i j) ?_ ?_
    · intro k t ht hsub
      apply hG4 _ ((send_cl (SimpleGraph.Embedding.comap ⟨gM, gM_inj⟩ G) ht).insert (a := fN (u k)) ?_)
      intro w hw; obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hw
      exact (Finset.mem_filter.mp (hsub hi)).2
    · intro t ht
      let missed := Finset.univ.filter (fun k : Fin 4 => Disjoint t (S4 k))
      let left := t.map ⟨gM, gM_inj⟩
      let right := missed.map (u.trans fN)
      have hsep : Disjoint left right := by
        refine Finset.disjoint_left.mpr fun w hl hr => ?_
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hl
        obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hr
        have h1 : Gᶜ.Adj vp (gM i) := (h_non_iff _).mp (gM_mem i)
        have h2 : G.Adj vp (fN (u k)) := hfN_mem (u k)
        change fN (u k) = gM i at hk
        exact ((G.compl_adj _ _).mp h1).2 (hk ▸ h2)
      have hcl : Gᶜ.IsClique (↑(left ∪ right) : Set (Fin 19 ⊕ Fin 6)) := by
        let _ : Std.Symm Gᶜ.Adj := Gᶜ.symm
        rw [Finset.coe_union, isClique_iff, Set.pairwise_union_of_symm]
        refine ⟨(send_cl (SimpleGraph.Embedding.complEquiv (SimpleGraph.Embedding.comap ⟨gM, gM_inj⟩ G))
          (show D'ᶜ.IsNClique t.card t from ⟨ht, rfl⟩)).isClique, ?_, ?_⟩
        · intro x hx y hy hxy
          obtain ⟨k1, _, rfl⟩ := Finset.mem_map.mp hx
          obtain ⟨k2, _, rfl⟩ := Finset.mem_map.mp hy
          have hk12 : u k1 ≠ u k2 := fun h => hxy (congrArg fN h)
          have := hs.isClique (hu_mem k1) (hu_mem k2) hk12
          exact (G.compl_adj _ _).mpr ⟨hxy, ((GN.compl_adj _ _).mp this).2⟩
        · intro x hx y hy hxy
          obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
          obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hy
          refine (G.compl_adj _ _).mpr ⟨hxy, fun hadj => ?_⟩
          have hd := (Finset.mem_filter.mp hk).2
          exact Finset.disjoint_left.mp hd hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩)
      have hsz : (left ∪ right).card ≤ 4 := by
        by_contra! hbig
        exact hG5.mono hbig _ ⟨hcl, rfl⟩
      simpa only [Finset.card_union_of_disjoint hsep, left, right, Finset.card_map, missed] using hsz
  -- Case 2: GN is (3,4;7)-free! Classify via hAtlas7.
  obtain ⟨w, hw_mem, iso7, hiso7⟩ := hAtlas7 GN hGN3 hGN4
  let gN0 : Fin 7 → Fin 19 ⊕ Fin 6 := fun j => fN (iso7 j)
  have gN0_inj : Function.Injective gN0 := fN.injective.comp iso7.injective
  have gN0_adj (i j : Fin 7) : G.Adj (gN0 i) (gN0 j) ↔ wAdjB w i.val j.val = true := by
    change GN.Adj (iso7 i) (iso7 j) ↔ _
    rcases lt_trichotomy i j with h | rfl | h
    · rw [hiso7 i j h]
      have hne : i.val ≠ j.val := Nat.ne_of_lt h
      have hmin : min i.val j.val = i.val := Nat.min_eq_left (Nat.le_of_lt h)
      have hmax : max i.val j.val = j.val := Nat.max_eq_right (Nat.le_of_lt h)
      simp [wAdjB, beq_false_of_ne hne, hmin, hmax]
    · simp [wAdjB]
    · rw [GN.adj_comm, hiso7 j i h]
      have hne : i.val ≠ j.val := Nat.ne_of_gt h
      have hmin : min i.val j.val = j.val := Nat.min_eq_right (Nat.le_of_lt h)
      have hmax : max i.val j.val = i.val := Nat.max_eq_left (Nat.le_of_lt h)
      simp [wAdjB, beq_false_of_ne hne, hmin, hmax]
  have gN0_surj (v : Fin 19 ⊕ Fin 6) (hv : v ∈ P_nbr) : ∃ j : Fin 7, gN0 j = v := by
    rw [← hfN, Finset.mem_map] at hv
    obtain ⟨k, _, rfl⟩ := hv
    exact ⟨iso7.symm k, by simp [gN0]⟩
  obtain ⟨ja, hja⟩ := gN0_surj (.inr 0) (by simp [P_nbr])
  obtain ⟨jb, hjb⟩ := gN0_surj (.inr 1) (by simp [P_nbr])
  have hab_w : wAdjB w ja.val jb.val = true := by
    rw [← gN0_adj, hja, hjb]
    change bk 0 1; decide
  -- Canonicalize directed edge (ja, jb) via orbitTable!
  have horb_all := (Bool.and_eq_true _ _).mp orbitTable_ok
  have horb_ex := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp horb_all.2 w hw_mem)
    ja.val (List.mem_range.mpr ja.isLt)) jb.val (List.mem_range.mpr jb.isLt)
  rw [hab_w, Bool.not_true, Bool.false_or, List.any_eq_true] at horb_ex
  obtain ⟨⟨w', i', j', a0, b0, pw⟩, hent_mem, hent_match⟩ := horb_ex
  simp only [Bool.and_eq_true, beq_iff_eq] at hent_match
  obtain ⟨⟨hw', hi'⟩, hj'⟩ := hent_match
  rw [hw', hi', hj'] at hent_mem
  have hent_ok := List.all_eq_true.mp horb_all.1 _ hent_mem
  unfold orbitEntryOK at hent_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at hent_ok
  obtain ⟨⟨⟨⟨⟨⟨ha0_lt, hb0_lt⟩, hpw_lt⟩, hpw_inj⟩, hpw_adj⟩, hpw_ja⟩, hpw_jb⟩ := hent_ok
  let πFun : Fin 7 → Fin 7 := fun k => ⟨permAt pw k.val, hpw_lt k.val k.isLt⟩
  have π_inj : Function.Injective πFun := by
    intro x y hxy
    have h1 := hpw_inj x.val x.isLt y.val y.isLt
    have h2 : (permAt pw x.val == permAt pw y.val) = true := beq_iff_eq.mpr (congrArg Fin.val hxy)
    rw [h1, beq_iff_eq] at h2
    exact Fin.ext h2
  let π : Fin 7 ≃ Fin 7 := Equiv.ofBijective πFun (Finite.injective_iff_bijective.mp π_inj)
  let gN : Fin 7 → Fin 19 ⊕ Fin 6 := fun j => gN0 (π.symm j)
  have gN_inj : Function.Injective gN := gN0_inj.comp π.symm.injective
  have gN_adj (i j : Fin 7) : G.Adj (gN i) (gN j) ↔ wAdjB w i.val j.val = true := by
    rw [gN0_adj]
    have h1 := hpw_adj (π.symm i).val (π.symm i).isLt (π.symm j).val (π.symm j).isLt
    have hi' : permAt pw (π.symm i).val = i.val := congrArg Fin.val (Equiv.apply_symm_apply π i)
    have hj' : permAt pw (π.symm j).val = j.val := congrArg Fin.val (Equiv.apply_symm_apply π j)
    rw [hi', hj'] at h1; rw [h1]
  have gN_a0 : gN ⟨a0, ha0_lt⟩ = .inr 0 := by
    have hπ : π ja = ⟨a0, ha0_lt⟩ := Fin.ext hpw_ja
    rw [← hπ]; simp [gN, hja]
  have gN_b0 : gN ⟨b0, hb0_lt⟩ = .inr 1 := by
    have hπ : π jb = ⟨b0, hb0_lt⟩ := Fin.ext hpw_jb
    rw [← hπ]; simp [gN, hjb]
  have gN_mem (j : Fin 7) : gN j ∈ P_nbr := by
    rw [← hfN]; exact Finset.mem_map_of_mem fN (Finset.mem_univ _)
  -- Now construct the full truth assignment `asg : Nat → Bool`!
  let baseAsg : Nat → Bool := fun v =>
    if h : v < 119 then decide (G.Adj (gM ⟨v % 17, Nat.mod_lt _ (by decide)⟩) (gN ⟨v / 17, by omega⟩))
    else false
  let da := wDeg w a0 - 1
  let db := wDeg w b0 - 1
  let xVars := nonQ.map (fun i => a0 * 17 + i)
  let yVars := nonQ.map (fun i => b0 * 17 + i)
  let k1 := xHi - da
  let k2 := 14 - (xLo - da)
  let k3 := 14 - (yLo - db)
  let b1 := (sinzAtMost xVars k1 119 false).2
  let b2 := (sinzAtMost xVars k2 b1 true).2
  let b3 := (sinzAtMost yVars k3 b2 true).2
  let us := flipPairs.map (fun q => a0 * 17 + q.1)
  let vs := flipPairs.map (fun q => a0 * 17 + q.2)
  let asg : Nat → Bool := fun v =>
    if v < 119 then baseAsg v
    else if v < b1 then sinzVal baseAsg xVars k1 false (v - 119)
    else if v < b2 then sinzVal baseAsg xVars k2 true (v - b1)
    else if v < b3 then sinzVal baseAsg yVars k3 true (v - b2)
    else lexEqVal baseAsg us vs (v - b3)
  have asg_cross (i : Fin 17) (j : Fin 7) : asg (j.val * 17 + i.val) = decide (G.Adj (gM i) (gN j)) := by
    have hlt : j.val * 17 + i.val < 119 := by omega
    have hmod : (j.val * 17 + i.val) % 17 = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
    have hdiv : (j.val * 17 + i.val) / 17 = j.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt i.isLt, Nat.zero_add]
    simp [asg, baseAsg, hlt, hmod, hdiv]
  have asg_eq_base (v : Nat) (hv : v < 119) : asg v = baseAsg v := by simp [asg, hv]
  -- Cardinality counts on X and Y via gN and gM!
  have hdeg_in_np (z : Fin 7) (hz_e : gN z = .inr 0 ∨ gN z = .inr 1) :
      wDeg w z.val - 1 = (Finset.univ.filter (fun x : Fin 19 => x ∈ N p ∧ G.Adj (.inl x) (gN z))).card := by
    -- Neighbors of gN z in P_nbr are: the other spine end (1 vertex) + {x ∈ N p : G.Adj (.inl x) (gN z)}.
    have hcnt : wDeg w z.val = (Finset.univ.filter (fun j : Fin 7 => G.Adj (gN j) (gN z))).card := by
      unfold wDeg
      have h1 : (List.range 7).countP (fun j => wAdjB w z.val j) =
          (List.finRange 7).countP (fun j : Fin 7 => decide (G.Adj (gN j) (gN z))) := by
        have : List.range 7 = (List.finRange 7).map Fin.val := by decide
        rw [this, List.countP_map]; apply List.countP_congr; intro j _
        simp only [Function.comp_apply, decide_eq_true_iff, G.adj_comm, gN_adj z j]
      rw [h1, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange 7).filter _)]
      congr 1; ext j; simp [List.mem_finRange]
    have hmap : (Finset.univ.filter (fun j : Fin 7 => G.Adj (gN j) (gN z))).map ⟨gN, gN_inj⟩ =
        P_nbr.filter (fun u => G.Adj u (gN z)) := by
      ext u
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨gN_mem j, hj⟩
      · rintro ⟨hu, hadj⟩
        obtain ⟨j, rfl⟩ := gN0_surj u hu
        exact ⟨π j, by simpa [gN] using hadj, by simp [gN]⟩
    have hcard_f := congrArg Finset.card hmap
    rw [Finset.card_map] at hcard_f
    -- Split P_nbr.filter into inl (N p) and inr ({0, 1})
    have hsplit : P_nbr.filter (fun u => G.Adj u (gN z)) =
        (Finset.univ.filter (fun x : Fin 19 => x ∈ N p ∧ G.Adj (.inl x) (gN z))).map Function.Embedding.inl ∪
        ({if gN z = .inr 0 then (.inr 1 : Fin 19 ⊕ Fin 6) else .inr 0} : Finset (Fin 19 ⊕ Fin 6)) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and,
        Function.Embedding.inl_apply, Finset.mem_singleton]
      rcases u with x | e
      · split_ifs <;> simp [P_nbr]
      · simp only [P_nbr, Finset.inr_mem_disjSum, Finset.mem_insert, Finset.mem_singleton,
          reduceCtorEq, and_false, exists_false, false_or]
        rcases hz_e with hz0 | hz1
        · rw [hz0]; simp only [↓reduceIte, Sum.inr.injEq]
          constructor
          · rintro ⟨rfl | rfl, hadj⟩
            · exact absurd hadj (G.loopless.irrefl _)
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, by change bk 1 0; decide⟩
        · rw [hz1]; simp only [Sum.inr.injEq, show (1 : Fin 6) ≠ 0 by decide, ↓reduceIte]
          constructor
          · rintro ⟨rfl | rfl, hadj⟩
            · rfl
            · exact absurd hadj (G.loopless.irrefl _)
          · rintro rfl; exact ⟨Or.inl rfl, by change bk 0 1; decide⟩
    have hdisj_s : Disjoint
        ((Finset.univ.filter (fun x : Fin 19 => x ∈ N p ∧ G.Adj (.inl x) (gN z))).map Function.Embedding.inl)
        ({if gN z = .inr 0 then (.inr 1 : Fin 19 ⊕ Fin 6) else .inr 0} : Finset (Fin 19 ⊕ Fin 6)) := by
      rw [Finset.disjoint_singleton_right]; split_ifs <;> simp
    rw [hsplit, Finset.card_union_of_disjoint hdisj_s, Finset.card_map, Finset.card_singleton] at hcard_f
    omega
  have hcnt_nonQ (z : Fin 7) (Z : Finset (Fin 19)) (hz : ∀ x : Fin 19, G.Adj (.inl x) (gN z) ↔ x ∈ Z) :
      (nonQ.map (fun i => z.val * 17 + i)).countP baseAsg = (Z \ N p).card := by
    have h1 : (nonQ.map (fun i => z.val * 17 + i)).countP baseAsg =
        (Finset.univ.filter (fun i : Fin 17 => ¬ (i.val = 0 ∨ i.val = 3 ∨ i.val = 6) ∧
          G.Adj (gM i) (gN z))).card := by
      have hnq : nonQ = ((List.finRange 17).filter (fun i : Fin 17 => !(i.val == 0 || i.val == 3 || i.val == 6))).map Fin.val := by
        decide
      rw [hnq, List.map_map, List.countP_map]
      have hnd := ((List.nodup_finRange 17).filter (fun i : Fin 17 => !(i.val == 0 || i.val == 3 || i.val == 6))).filter
        (fun i : Fin 17 => baseAsg (z.val * 17 + i.val))
      rw [List.countP_eq_length_filter]
      change (List.filter (fun i : Fin 17 => baseAsg (z.val * 17 + i.val))
        (List.filter (fun i : Fin 17 => !(i.val == 0 || i.val == 3 || i.val == 6)) (List.finRange 17))).length = _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1; ext i
      have hlt : z.val * 17 + i.val < 119 := by omega
      have hba : baseAsg (z.val * 17 + i.val) = decide (G.Adj (gM i) (gN z)) := by
        rw [← asg_eq_base _ hlt, asg_cross]
      have hq_iff : (!(i.val == 0 || i.val == 3 || i.val == 6)) = true ↔ ¬ (i.val = 0 ∨ i.val = 3 ∨ i.val = 6) :=
        (by decide : ∀ x : Fin 17, (!(x.val == 0 || x.val == 3 || x.val == 6)) = true ↔ ¬ (x.val = 0 ∨ x.val = 3 ∨ x.val = 6)) i
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        Finset.mem_filter, Finset.mem_univ, hq_iff, hba, decide_eq_true_eq]
    rw [h1]
    have hmap : (Finset.univ.filter (fun i : Fin 17 => ¬ (i.val = 0 ∨ i.val = 3 ∨ i.val = 6) ∧
        G.Adj (gM i) (gN z))).map ⟨gM, gM_inj⟩ = (Z \ N p).map Function.Embedding.inl := by
      ext u
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_sdiff, Function.Embedding.inl_apply]
      constructor
      · rintro ⟨i, ⟨hni, hadj⟩, rfl⟩
        have hmem := gM_mem i
        cases hu : gM i with
        | inl x =>
          rw [hu] at hmem hadj
          exact ⟨x, ⟨(hz x).mp hadj, by simpa [P_non] using hmem⟩, rfl⟩
        | inr e =>
          exfalso; rw [hu] at hmem
          have he : e ∈ (({2, 3, 4, 5} : Finset (Fin 6)).erase p.succ.succ) := by simpa [P_non] using hmem
          have hex : ∃ j : Fin 4, j ≠ p ∧ e = j.succ.succ := by
            rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨e', rfl⟩
            · exact False.elim (zero_not_mem_2345_erase p he)
            rcases Fin.eq_zero_or_eq_succ e' with rfl | ⟨j, rfl⟩
            · exact False.elim (one_not_mem_2345_erase p he)
            exact ⟨j, fun h => by subst h; simp at he, rfl⟩
          obtain ⟨j, hjp, rfl⟩ := hex
          exact hni ((gM_Q i).mpr ⟨j, hjp, hu⟩)
      · rintro ⟨x, ⟨hxZ, hxN⟩, rfl⟩
        have hmem : (Sum.inl x : Fin 19 ⊕ Fin 6) ∈ P_non := by simp [P_non, hxN]
        obtain ⟨i0', hi0'⟩ := hM_surj _ hmem
        have ⟨i, hi⟩ : ∃ i : Fin 17, gM i = .inl x := by
          dsimp only [gM]; split_ifs
          · exact ⟨σ i0', by simp [gM0, hi0']⟩
          · exact ⟨flip17 (σ i0'), by simp [gM0, flip17_invol, hi0']⟩
        refine ⟨i, ⟨fun hq => ?_, hi ▸ (hz x).mpr hxZ⟩, hi⟩
        obtain ⟨j, _, hj⟩ := (gM_Q i).mp hq
        rw [hi] at hj; cases hj
    have := congrArg Finset.card hmap
    simpa [Finset.card_map] using this
  have hX_split : (X \ N p).card + (Finset.univ.filter (fun x : Fin 19 => x ∈ N p ∧ G.Adj (.inl x) (gN ⟨a0, ha0_lt⟩))).card = X.card := by
    have heq : Finset.univ.filter (fun x : Fin 19 => x ∈ N p ∧ G.Adj (.inl x) (gN ⟨a0, ha0_lt⟩)) = X ∩ N p := by
      ext x; rw [gN_a0]; simp [G, glue, E0, and_comm]
    rw [heq, Finset.card_sdiff_add_card_inter]
  have hY_split : (Y \ N p).card + (Finset.univ.filter (fun x : Fin 19 => x ∈ N p ∧ G.Adj (.inl x) (gN ⟨b0, hb0_lt⟩))).card = Y.card := by
    have heq : Finset.univ.filter (fun x : Fin 19 => x ∈ N p ∧ G.Adj (.inl x) (gN ⟨b0, hb0_lt⟩)) = Y ∩ N p := by
      ext x; rw [gN_b0]; simp [G, glue, E1, and_comm]
    rw [heq, Finset.card_sdiff_add_card_inter]
  have hX_cnt : xVars.countP baseAsg = (X \ N p).card :=
    hcnt_nonQ ⟨a0, ha0_lt⟩ X (fun x => by rw [gN_a0]; exact Iff.rfl)
  have hY_cnt : yVars.countP baseAsg = (Y \ N p).card :=
    hcnt_nonQ ⟨b0, hb0_lt⟩ Y (fun x => by rw [gN_b0]; exact Iff.rfl)
  have hda : da = (Finset.univ.filter (fun x : Fin 19 => x ∈ N p ∧ G.Adj (.inl x) (gN ⟨a0, ha0_lt⟩))).card :=
    hdeg_in_np ⟨a0, ha0_lt⟩ (Or.inl gN_a0)
  have hdb : db = (Finset.univ.filter (fun x : Fin 19 => x ∈ N p ∧ G.Adj (.inl x) (gN ⟨b0, hb0_lt⟩))).card :=
    hdeg_in_np ⟨b0, hb0_lt⟩ (Or.inr gN_b0)
  -- Apply hAll to get False!
  refine hAll (w, ja.val, jb.val, a0, b0, pw) hent_mem asg ?_
  intro cl hcl
  unfold clausesOfTriple clausesOf at hcl
  dsimp only at hcl
  simp only [List.mem_append] at hcl
  rcases hcl with (((((((((hc1 | hc2) | hc3) | hc4) | hc5) | hc6) | hs1) | hs2) | hs3) | hs4)
  · -- c1: a0, b0 adj to Q = {0, 3, 6}
    rw [List.mem_flatMap] at hc1
    obtain ⟨q, hq, hcl⟩ := hc1
    have hq17 : q < 17 := by simp at hq; omega
    have hqQ : q = 0 ∨ q = 3 ∨ q = 6 := by simpa using hq
    obtain ⟨j, _, hj⟩ := (gM_Q ⟨q, hq17⟩).mp hqQ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl
    · refine validCl_pos asg _ (a0 * 17 + q) (by simp [bit_testBit]) ?_
      rw [show a0 * 17 + q = (⟨a0, ha0_lt⟩ : Fin 7).val * 17 + (⟨q, hq17⟩ : Fin 17).val from rfl,
        asg_cross, hj, gN_a0, decide_eq_true_eq]
      change bk j.succ.succ 0
      exact ⟨(by decide : ∀ k : Fin 4, k.succ.succ ≠ (0 : Fin 6)) j, Or.inr (by decide)⟩
    · refine validCl_pos asg _ (b0 * 17 + q) (by simp [bit_testBit]) ?_
      rw [show b0 * 17 + q = (⟨b0, hb0_lt⟩ : Fin 7).val * 17 + (⟨q, hq17⟩ : Fin 17).val from rfl,
        asg_cross, hj, gN_b0, decide_eq_true_eq]
      change bk j.succ.succ 1
      exact ⟨(by decide : ∀ k : Fin 4, k.succ.succ ≠ (1 : Fin 6)) j, Or.inr (by decide)⟩
  · -- c2: disjointness of X and Y on nonQ
    rw [List.mem_map] at hc2
    obtain ⟨i, hi, rfl⟩ := hc2
    have hi17 : i < 17 := nonQ_lt17 i hi
    have hniQ : ¬ (i = 0 ∨ i = 3 ∨ i = 6) := nonQ_notQ i hi
    cases hx : gM ⟨i, hi17⟩ with
    | inl x =>
      by_cases hxa : x ∈ X
      · have hxb : x ∉ Y := Finset.disjoint_left.mp hdis hxa
        refine validCl_neg asg _ (b0 * 17 + i) (by simp [Nat.testBit_or, bit_testBit]) ?_
        rw [show b0 * 17 + i = (⟨b0, hb0_lt⟩ : Fin 7).val * 17 + (⟨i, hi17⟩ : Fin 17).val from rfl,
          asg_cross, hx, gN_b0, decide_eq_false_iff_not]; exact hxb
      · refine validCl_neg asg _ (a0 * 17 + i) (by simp [Nat.testBit_or, bit_testBit]) ?_
        rw [show a0 * 17 + i = (⟨a0, ha0_lt⟩ : Fin 7).val * 17 + (⟨i, hi17⟩ : Fin 17).val from rfl,
          asg_cross, hx, gN_a0, decide_eq_false_iff_not]; exact hxa
    | inr e =>
      exfalso; have hm := gM_mem ⟨i, hi17⟩; rw [hx] at hm
      have he : e ∈ (({2, 3, 4, 5} : Finset (Fin 6)).erase p.succ.succ) := by simpa [P_non] using hm
      rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨e', rfl⟩
      · exact zero_not_mem_2345_erase p he
      rcases Fin.eq_zero_or_eq_succ e' with rfl | ⟨j, rfl⟩
      · exact one_not_mem_2345_erase p he
      exact hniQ ((gM_Q ⟨i, hi17⟩).mpr ⟨j, fun h => by subst h; simp at he, hx⟩)
  · -- c3: K(3,1)
    rw [List.mem_flatMap] at hc3
    obtain ⟨⟨i1, i2, i3⟩, htri, hcl⟩ := hc3
    rw [List.mem_map] at hcl
    obtain ⟨j, hj, rfl⟩ := hcl
    have hj7 : j < 7 := List.mem_range.mp hj
    have htr_ok := pTris_ok (i1, i2, i3) htri
    obtain ⟨h1, h2, h3, h12, h23, ha12, ha13, ha23⟩ := htr_ok
    by_contra hno
    have hbit (v : Nat) (hb : (((bit (j * 17 + i1) ||| bit (j * 17 + i2)) |||
        bit (j * 17 + i3))).testBit v = true) : asg v = true := by
      cases hav : asg v
      · exact False.elim (hno (validCl_neg asg _ v hb hav))
      · rfl
    have hj1 : G.Adj (gM ⟨i1, h1⟩) (gN ⟨j, hj7⟩) := of_decide_eq_true <| by
      rw [← asg_cross]; exact hbit _ (by simp [Nat.testBit_or, bit_testBit])
    have hj2 : G.Adj (gM ⟨i2, h2⟩) (gN ⟨j, hj7⟩) := of_decide_eq_true <| by
      rw [← asg_cross]; exact hbit _ (by simp [Nat.testBit_or, bit_testBit])
    have hj3 : G.Adj (gM ⟨i3, h3⟩) (gN ⟨j, hj7⟩) := of_decide_eq_true <| by
      rw [← asg_cross]; exact hbit _ (by simp [Nat.testBit_or, bit_testBit])
    have e12 : G.Adj (gM ⟨i1, h1⟩) (gM ⟨i2, h2⟩) := (gM_adj _ _).mpr ha12
    have e13 : G.Adj (gM ⟨i1, h1⟩) (gM ⟨i3, h3⟩) := (gM_adj _ _).mpr ha13
    have e23 : G.Adj (gM ⟨i2, h2⟩) (gM ⟨i3, h3⟩) := (gM_adj _ _).mpr ha23
    have htri' : G.IsNClique 3 ({gM ⟨i1, h1⟩, gM ⟨i2, h2⟩, gM ⟨i3, h3⟩} : Finset _) :=
      is3Clique_triple_iff.mpr ⟨e12, e13, e23⟩
    exact hG4 _ (htri'.insert (a := gN ⟨j, hj7⟩) (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hj1.symm
      · exact hj2.symm
      · exact hj3.symm))
  · -- c4: K(2,2)
    rw [List.mem_flatMap] at hc4
    obtain ⟨⟨i1, i2⟩, hedge, hcl⟩ := hc4
    rw [List.mem_map] at hcl
    obtain ⟨⟨j1, j2⟩, hge, rfl⟩ := hcl
    have he_ok := pEdges_ok (i1, i2) hedge
    have hge_ok : j1 < 7 ∧ j2 < 7 ∧ j1 < j2 ∧ wAdjB w j1 j2 = true := by
      simp only [gEdges, List.mem_flatMap, List.mem_range, List.mem_filterMap] at hge
      obtain ⟨a', ha', b', hb', h⟩ := hge
      by_cases hc : (a' < b' && wAdjB w a' b') = true
      · rw [if_pos hc] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact ⟨ha', hb', hc.1, hc.2⟩
      · rw [if_neg hc] at h; cases h
    obtain ⟨hi1, hi2, hi12, hai⟩ := he_ok
    obtain ⟨hj1, hj2, hj12, haj⟩ := hge_ok
    by_contra hno
    have hbit (v : Nat) (hb : (((bit (j1 * 17 + i1) ||| bit (j1 * 17 + i2)) |||
        (bit (j2 * 17 + i1) ||| bit (j2 * 17 + i2)))).testBit v = true) : asg v = true := by
      cases hav : asg v
      · exact False.elim (hno (validCl_neg asg _ v hb hav))
      · rfl
    have a11 : G.Adj (gM ⟨i1, hi1⟩) (gN ⟨j1, hj1⟩) := of_decide_eq_true <| by
      rw [← asg_cross]; exact hbit _ (by simp [Nat.testBit_or, bit_testBit])
    have a21 : G.Adj (gM ⟨i2, hi2⟩) (gN ⟨j1, hj1⟩) := of_decide_eq_true <| by
      rw [← asg_cross]; exact hbit _ (by simp [Nat.testBit_or, bit_testBit])
    have a12 : G.Adj (gM ⟨i1, hi1⟩) (gN ⟨j2, hj2⟩) := of_decide_eq_true <| by
      rw [← asg_cross]; exact hbit _ (by simp [Nat.testBit_or, bit_testBit])
    have a22 : G.Adj (gM ⟨i2, hi2⟩) (gN ⟨j2, hj2⟩) := of_decide_eq_true <| by
      rw [← asg_cross]; exact hbit _ (by simp [Nat.testBit_or, bit_testBit])
    have ei : G.Adj (gM ⟨i1, hi1⟩) (gM ⟨i2, hi2⟩) := (gM_adj _ _).mpr hai
    have ej : G.Adj (gN ⟨j1, hj1⟩) (gN ⟨j2, hj2⟩) := (gN_adj _ _).mpr haj
    have htri' : G.IsNClique 3 ({gM ⟨i1, hi1⟩, gM ⟨i2, hi2⟩, gN ⟨j1, hj1⟩} : Finset _) :=
      is3Clique_triple_iff.mpr ⟨ei, a11, a21⟩
    exact hG4 _ (htri'.insert (a := gN ⟨j2, hj2⟩) (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact a12.symm
      · exact a22.symm
      · exact ej.symm))
  · -- c5: I(3,2)
    rw [List.mem_flatMap] at hc5
    obtain ⟨⟨i1, i2, i3⟩, hind, hcl⟩ := hc5
    rw [List.mem_map] at hcl
    obtain ⟨⟨j1, j2⟩, hgne, rfl⟩ := hcl
    have hi_ok := pInd3_ok (i1, i2, i3) hind
    have hj_ok : j1 < 7 ∧ j2 < 7 ∧ j1 < j2 ∧ wAdjB w j1 j2 = false := by
      simp only [gNonEdges, List.mem_flatMap, List.mem_range, List.mem_filterMap] at hgne
      obtain ⟨a', ha', b', hb', h⟩ := hgne
      by_cases hc : (a' < b' && !wAdjB w a' b') = true
      · rw [if_pos hc] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
        exact ⟨ha', hb', hc.1, hc.2⟩
      · rw [if_neg hc] at h; cases h
    obtain ⟨h1, h2, h3, h12, h23, ha12, ha13, ha23⟩ := hi_ok
    obtain ⟨hj1, hj2, hj12, haj⟩ := hj_ok
    by_contra hno
    have hbit (v : Nat) (hb : ((((bit (j1 * 17 + i1) ||| bit (j1 * 17 + i2)) ||| bit (j1 * 17 + i3)) |||
        ((bit (j2 * 17 + i1) ||| bit (j2 * 17 + i2)) ||| bit (j2 * 17 + i3)))).testBit v = true) : asg v = false := by
      cases hav : asg v
      · rfl
      · exact False.elim (hno (validCl_pos asg _ v hb hav))
    have hdisj_MN (i : Fin 17) (j : Fin 7) : gM i ≠ gN j := fun he =>
      ((G.compl_adj _ _).mp ((h_non_iff _).mp (gM_mem i))).2 (he ▸ (h_nbr_iff _).mp (gN_mem j))
    have n_cross (i : Fin 17) (j : Fin 7) (h0 : asg (j.val * 17 + i.val) = false) : Gᶜ.Adj (gM i) (gN j) := by
      rw [asg_cross, decide_eq_false_iff_not] at h0
      exact (G.compl_adj _ _).mpr ⟨hdisj_MN i j, h0⟩
    have n_M (a b : Fin 17) (hab : a ≠ b) (h0 : adjB a.val b.val = false) : Gᶜ.Adj (gM a) (gM b) :=
      (G.compl_adj _ _).mpr ⟨gM_inj.ne hab, fun ha => by rw [(gM_adj a b).mp ha] at h0; cases h0⟩
    have n_N (a b : Fin 7) (hab : a ≠ b) (h0 : wAdjB w a.val b.val = false) : Gᶜ.Adj (gN a) (gN b) :=
      (G.compl_adj _ _).mpr ⟨gN_inj.ne hab, fun ha => by rw [(gN_adj a b).mp ha] at h0; cases h0⟩
    let v1 := gM ⟨i1, h1⟩; let v2 := gM ⟨i2, h2⟩; let v3 := gM ⟨i3, h3⟩
    let u1 := gN ⟨j1, hj1⟩; let u2 := gN ⟨j2, hj2⟩
    have e12 : Gᶜ.Adj v1 v2 := n_M _ _ (fun h => Nat.ne_of_lt h12 (congrArg Fin.val h)) ha12
    have e13 : Gᶜ.Adj v1 v3 := n_M _ _ (fun h => Nat.ne_of_lt (h12.trans h23) (congrArg Fin.val h)) ha13
    have e23 : Gᶜ.Adj v2 v3 := n_M _ _ (fun h => Nat.ne_of_lt h23 (congrArg Fin.val h)) ha23
    have eu : Gᶜ.Adj u1 u2 := n_N _ _ (fun h => Nat.ne_of_lt hj12 (congrArg Fin.val h)) haj
    have c11 : Gᶜ.Adj v1 u1 := n_cross _ _ (hbit _ (by simp [Nat.testBit_or, bit_testBit]))
    have c21 : Gᶜ.Adj v2 u1 := n_cross _ _ (hbit _ (by simp [Nat.testBit_or, bit_testBit]))
    have c31 : Gᶜ.Adj v3 u1 := n_cross _ _ (hbit _ (by simp [Nat.testBit_or, bit_testBit]))
    have c12 : Gᶜ.Adj v1 u2 := n_cross _ _ (hbit _ (by simp [Nat.testBit_or, bit_testBit]))
    have c22 : Gᶜ.Adj v2 u2 := n_cross _ _ (hbit _ (by simp [Nat.testBit_or, bit_testBit]))
    have c32 : Gᶜ.Adj v3 u2 := n_cross _ _ (hbit _ (by simp [Nat.testBit_or, bit_testBit]))
    have h4 : Gᶜ.IsNClique 4 ({u1, v1, v2, v3} : Finset _) :=
      (is3Clique_triple_iff.mpr ⟨e12, e13, e23⟩).insert (a := u1) (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> [exact c11.symm; exact c21.symm; exact c31.symm])
    exact hG5 _ (h4.insert (a := u2) (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> [exact eu.symm; exact c12.symm; exact c22.symm; exact c32.symm]))
  · -- c6: I(2,3)
    rw [List.mem_flatMap] at hc6
    obtain ⟨⟨i1, i2⟩, hne, hcl⟩ := hc6
    rw [List.mem_map] at hcl
    obtain ⟨⟨j1, j2, j3⟩, hgi, rfl⟩ := hcl
    have hi_ok := pNonEdges_ok (i1, i2) hne
    have hj_ok : j1 < 7 ∧ j2 < 7 ∧ j3 < 7 ∧ j1 < j2 ∧ j2 < j3 ∧
        wAdjB w j1 j2 = false ∧ wAdjB w j1 j3 = false ∧ wAdjB w j2 j3 = false := by
      simp only [gInd3, List.mem_flatMap, List.mem_range] at hgi
      obtain ⟨a', ha', b', hb', h⟩ := hgi
      by_cases hc1 : (a' < b' && !wAdjB w a' b') = true
      · rw [if_pos hc1, List.mem_filterMap] at h
        obtain ⟨c', hc', h2⟩ := h
        have hc'7 : c' < 7 := List.mem_range.mp hc'
        by_cases hc2 : (b' < c' && !wAdjB w a' c' && !wAdjB w b' c') = true
        · rw [if_pos hc2] at h2; simp only [Option.some.injEq, Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl, rfl⟩ := h2
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc1 hc2
          exact ⟨ha', hb', hc'7, hc1.1, hc2.1.1, hc1.2, hc2.1.2, hc2.2⟩
        · rw [if_neg hc2] at h2; cases h2
      · rw [if_neg hc1] at h; simp at h
    obtain ⟨h1, h2, h12, hai⟩ := hi_ok
    obtain ⟨hj1, hj2, hj3, hj12, hj23, ha12, ha13, ha23⟩ := hj_ok
    by_contra hno
    have hbit (v : Nat) (hb : (((bit (j1 * 17 + i1) ||| bit (j1 * 17 + i2)) |||
        ((bit (j2 * 17 + i1) ||| bit (j2 * 17 + i2)) |||
         (bit (j3 * 17 + i1) ||| bit (j3 * 17 + i2))))).testBit v = true) : asg v = false := by
      cases hav : asg v
      · rfl
      · exact False.elim (hno (validCl_pos asg _ v hb hav))
    have hdisj_MN (i : Fin 17) (j : Fin 7) : gM i ≠ gN j := fun he =>
      ((G.compl_adj _ _).mp ((h_non_iff _).mp (gM_mem i))).2 (he ▸ (h_nbr_iff _).mp (gN_mem j))
    have n_cross (i : Fin 17) (j : Fin 7) (h0 : asg (j.val * 17 + i.val) = false) : Gᶜ.Adj (gM i) (gN j) := by
      rw [asg_cross, decide_eq_false_iff_not] at h0
      exact (G.compl_adj _ _).mpr ⟨hdisj_MN i j, h0⟩
    have n_M (a b : Fin 17) (hab : a ≠ b) (h0 : adjB a.val b.val = false) : Gᶜ.Adj (gM a) (gM b) :=
      (G.compl_adj _ _).mpr ⟨gM_inj.ne hab, fun ha => by rw [(gM_adj a b).mp ha] at h0; cases h0⟩
    have n_N (a b : Fin 7) (hab : a ≠ b) (h0 : wAdjB w a.val b.val = false) : Gᶜ.Adj (gN a) (gN b) :=
      (G.compl_adj _ _).mpr ⟨gN_inj.ne hab, fun ha => by rw [(gN_adj a b).mp ha] at h0; cases h0⟩
    let v1 := gM ⟨i1, h1⟩; let v2 := gM ⟨i2, h2⟩
    let u1 := gN ⟨j1, hj1⟩; let u2 := gN ⟨j2, hj2⟩; let u3 := gN ⟨j3, hj3⟩
    have ev : Gᶜ.Adj v1 v2 := n_M _ _ (fun h => Nat.ne_of_lt h12 (congrArg Fin.val h)) hai
    have e12 : Gᶜ.Adj u1 u2 := n_N _ _ (fun h => Nat.ne_of_lt hj12 (congrArg Fin.val h)) ha12
    have e13 : Gᶜ.Adj u1 u3 := n_N _ _ (fun h => Nat.ne_of_lt (hj12.trans hj23) (congrArg Fin.val h)) ha13
    have e23 : Gᶜ.Adj u2 u3 := n_N _ _ (fun h => Nat.ne_of_lt hj23 (congrArg Fin.val h)) ha23
    have c11 : Gᶜ.Adj v1 u1 := n_cross _ _ (hbit _ (by simp [Nat.testBit_or, bit_testBit]))
    have c21 : Gᶜ.Adj v2 u1 := n_cross _ _ (hbit _ (by simp [Nat.testBit_or, bit_testBit]))
    have c12 : Gᶜ.Adj v1 u2 := n_cross _ _ (hbit _ (by simp [Nat.testBit_or, bit_testBit]))
    have c22 : Gᶜ.Adj v2 u2 := n_cross _ _ (hbit _ (by simp [Nat.testBit_or, bit_testBit]))
    have c13 : Gᶜ.Adj v1 u3 := n_cross _ _ (hbit _ (by simp [Nat.testBit_or, bit_testBit]))
    have c23 : Gᶜ.Adj v2 u3 := n_cross _ _ (hbit _ (by simp [Nat.testBit_or, bit_testBit]))
    have h4 : Gᶜ.IsNClique 4 ({v1, u1, u2, u3} : Finset _) :=
      (is3Clique_triple_iff.mpr ⟨e12, e13, e23⟩).insert (a := v1) (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> [exact c11; exact c12; exact c13])
    exact hG5 _ (h4.insert (a := v2) (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> [exact ev.symm; exact c21; exact c22; exact c23]))
  · -- s1: Sinz at most xHi - da on xVars
    have hx_lt : ∀ v ∈ xVars, v < 119 := by
      intro v hv; rw [List.mem_map] at hv; obtain ⟨i, hi, rfl⟩ := hv
      have := nonQ_lt17 i hi; omega
    have hcnt : xVars.countP (fun v => if false then !asg v else asg v) ≤ k1 := by
      have : xVars.countP asg = xVars.countP baseAsg := List.countP_congr (fun v hv => by rw [asg_eq_base v (hx_lt v hv)])
      simp only [Bool.false_eq_true, ↓reduceIte, this, hX_cnt]; omega
    by_cases hk1_triv : k1 ≥ xVars.length ∨ k1 = 0
    · refine sinzAtMost_sound asg xVars k1 119 false hx_lt hcnt ?_ cl hs1
      intro i hi j hj
      exfalso; rcases hk1_triv with h | h
      · dsimp only [sinzAtMost] at hs1; rw [if_pos h] at hs1; simp at hs1
      · omega
    · push_neg at hk1_triv
      refine sinzAtMost_sound asg xVars k1 119 false hx_lt hcnt ?_ cl hs1
      intro i hi j hj
      have hb1 : b1 = 119 + (xVars.length - 1) * k1 := by
        dsimp only [b1, sinzAtMost]; rw [if_neg (by omega), if_neg (by simp [hk1_triv.2])]
      have hlt_b1 : 119 + i * k1 + j < b1 := by
        rw [hb1]
        have : i * k1 + j < (xVars.length - 1) * k1 := by
          calc i * k1 + j < i * k1 + k1 := by omega
            _ = (i + 1) * k1 := by ring
            _ ≤ (xVars.length - 1) * k1 := Nat.mul_le_mul_right k1 (by omega)
        omega
      have hge119 : ¬ (119 + i * k1 + j < 119) := by omega
      have hsub : 119 + i * k1 + j - 119 = i * k1 + j := by omega
      conv_lhs => simp only [asg, hge119, hlt_b1, ↓reduceIte, hsub]
      exact sinzVal_congr (fun v hv => (asg_eq_base v (hx_lt v hv)).symm)
  · -- s2: Sinz at least xLo - da on xVars
    have hx_lt119 : ∀ v ∈ xVars, v < 119 := by
      intro v hv; rw [List.mem_map] at hv; obtain ⟨i, hi, rfl⟩ := hv
      have := nonQ_lt17 i hi; omega
    have hb1_ge : 119 ≤ b1 := by dsimp only [b1, sinzAtMost]; split_ifs <;> omega
    have hx_lt : ∀ v ∈ xVars, v < b1 := fun v hv => by have := hx_lt119 v hv; omega
    have hcnt : xVars.countP (fun v => if true then !asg v else asg v) ≤ k2 := by
      have h1 := countP_not_add_countP xVars asg
      have h2 : xVars.countP asg = xVars.countP baseAsg := List.countP_congr (fun v hv => by rw [asg_eq_base v (hx_lt119 v hv)])
      have hlen14 : xVars.length = 14 := rfl
      simp only [↓reduceIte]; omega
    by_cases hk2_triv : k2 ≥ xVars.length ∨ k2 = 0
    · refine sinzAtMost_sound asg xVars k2 b1 true hx_lt hcnt ?_ cl hs2
      intro i hi j hj
      exfalso; rcases hk2_triv with h | h
      · -- Wait: hs2 is empty when k2 >= xVars.length!
        dsimp only [sinzAtMost] at hs2; rw [if_pos h] at hs2; simp at hs2
      · omega
    · push_neg at hk2_triv
      refine sinzAtMost_sound asg xVars k2 b1 true hx_lt hcnt ?_ cl hs2
      intro i hi j hj
      have hb2 : b2 = b1 + (xVars.length - 1) * k2 := by
        dsimp only [b2, sinzAtMost]; rw [if_neg (by omega), if_neg (by simp [hk2_triv.2])]
      have hb1_ge : 119 ≤ b1 := by dsimp only [b1, sinzAtMost]; split_ifs <;> omega
      have hlt_b2 : b1 + i * k2 + j < b2 := by
        rw [hb2]
        have : i * k2 + j < (xVars.length - 1) * k2 := by
          calc i * k2 + j < i * k2 + k2 := by omega
            _ = (i + 1) * k2 := by ring
            _ ≤ (xVars.length - 1) * k2 := Nat.mul_le_mul_right k2 (by omega)
        omega
      have hge119 : ¬ (b1 + i * k2 + j < 119) := by omega
      have hgeb1 : ¬ (b1 + i * k2 + j < b1) := by omega
      have hsub : b1 + i * k2 + j - b1 = i * k2 + j := by omega
      conv_lhs => simp only [asg, hge119, hgeb1, hlt_b2, ↓reduceIte, hsub]
      exact sinzVal_congr (fun v hv => (asg_eq_base v (hx_lt119 v hv)).symm)
  · -- s3: Sinz at least yLo - db on yVars
    have hy_lt119 : ∀ v ∈ yVars, v < 119 := by
      intro v hv; rw [List.mem_map] at hv; obtain ⟨i, hi, rfl⟩ := hv
      have := nonQ_lt17 i hi; omega
    have hb1_ge : 119 ≤ b1 := by dsimp only [b1, sinzAtMost]; split_ifs <;> omega
    have hb2_ge : b1 ≤ b2 := by dsimp only [b2, sinzAtMost]; split_ifs <;> omega
    have hy_lt : ∀ v ∈ yVars, v < b2 := fun v hv => by have := hy_lt119 v hv; omega
    have hcnt : yVars.countP (fun v => if true then !asg v else asg v) ≤ k3 := by
      have h1 := countP_not_add_countP yVars asg
      have h2 : yVars.countP asg = yVars.countP baseAsg := List.countP_congr (fun v hv => by rw [asg_eq_base v (hy_lt119 v hv)])
      have hlen14 : yVars.length = 14 := rfl
      simp only [↓reduceIte]; omega
    by_cases hk3_triv : k3 ≥ yVars.length ∨ k3 = 0
    · refine sinzAtMost_sound asg yVars k3 b2 true hy_lt hcnt ?_ cl hs3
      intro i hi j hj
      exfalso; rcases hk3_triv with h | h
      · dsimp only [sinzAtMost] at hs3; rw [if_pos h] at hs3; simp at hs3
      · omega
    · push_neg at hk3_triv
      refine sinzAtMost_sound asg yVars k3 b2 true hy_lt hcnt ?_ cl hs3
      intro i hi j hj
      have hb3 : b3 = b2 + (yVars.length - 1) * k3 := by
        dsimp only [b3, sinzAtMost]; rw [if_neg (by omega), if_neg (by simp [hk3_triv.2])]
      have hlt_b3 : b2 + i * k3 + j < b3 := by
        rw [hb3]
        have : i * k3 + j < (yVars.length - 1) * k3 := by
          calc i * k3 + j < i * k3 + k3 := by omega
            _ = (i + 1) * k3 := by ring
            _ ≤ (yVars.length - 1) * k3 := Nat.mul_le_mul_right k3 (by omega)
        omega
      have hge119 : ¬ (b2 + i * k3 + j < 119) := by omega
      have hgeb1 : ¬ (b2 + i * k3 + j < b1) := by omega
      have hgeb2 : ¬ (b2 + i * k3 + j < b2) := by omega
      have hsub : b2 + i * k3 + j - b2 = i * k3 + j := by omega
      conv_lhs => simp only [asg, hge119, hgeb1, hgeb2, hlt_b3, ↓reduceIte, hsub]
      exact sinzVal_congr (fun v hv => (asg_eq_base v (hy_lt119 v hv)).symm)
  · -- s4: Lex symmetry break on us >= vs
    have hb1_ge : 119 ≤ b1 := by dsimp only [b1, sinzAtMost]; split_ifs <;> omega
    have hb2_ge : b1 ≤ b2 := by dsimp only [b2, sinzAtMost]; split_ifs <;> omega
    have hb3_ge : b2 ≤ b3 := by dsimp only [b3, sinzAtMost]; split_ifs <;> omega
    have hu_at (t : Nat) (ht : t < 7) : us[t]! = a0 * 17 + (flipPairs[t]!).1 := by
      dsimp only [us]; interval_cases t <;> rfl
    have hv_at (t : Nat) (ht : t < 7) : vs[t]! = a0 * 17 + (flipPairs[t]!).2 := by
      dsimp only [vs]; interval_cases t <;> rfl
    have hdisj_uv : ∀ r < us.length, us[r]! ≠ vs[r]! ∧ us[r]! < b3 ∧ vs[r]! < b3 := by
      intro r hr
      have hr7 : r < 7 := hr
      have hfp : (flipPairs[r]!).1 ≠ (flipPairs[r]!).2 ∧ (flipPairs[r]!).1 < 17 ∧ (flipPairs[r]!).2 < 17 := by
        interval_cases r <;> decide
      rw [hu_at r hr7, hv_at r hr7]; omega
    have hge_uv : ∀ r < us.length, lexEqVal asg us vs r = false →
        (r = 0 ∨ lexEqVal asg us vs (r - 1) = true) →
        asg us[r]! = true ∧ asg vs[r]! = false := by
      -- Follows from gM_lex_w: binary weight comparison!
      intro r hr hneq hprev
      have hbit_u (t : Nat) (ht : t < 7) :
          asg us[t]! = decide (G.Adj (gM ⟨(flipPairs[t]!).1, by interval_cases t <;> decide⟩) (.inr 0)) := by
        rw [hu_at t ht, show a0 * 17 + (flipPairs[t]!).1 = (⟨a0, ha0_lt⟩ : Fin 7).val * 17 +
          (⟨(flipPairs[t]!).1, by interval_cases t <;> decide⟩ : Fin 17).val from rfl,
          asg_cross, gN_a0]
      have hbit_v (t : Nat) (ht : t < 7) :
          asg vs[t]! = decide (G.Adj (gM ⟨(flipPairs[t]!).2, by interval_cases t <;> decide⟩) (.inr 0)) := by
        rw [hv_at t ht, show a0 * 17 + (flipPairs[t]!).2 = (⟨a0, ha0_lt⟩ : Fin 7).val * 17 +
          (⟨(flipPairs[t]!).2, by interval_cases t <;> decide⟩ : Fin 17).val from rfl,
          asg_cross, gN_a0]
      have hpref_eq (t : Nat) (ht : t < r) : asg us[t]! = asg vs[t]! := by
        rcases hprev with rfl | hp
        · omega
        · have := List.all_eq_true.mp hp t (List.mem_range.mpr (by omega))
          exact beq_iff_eq.mp this
      have hdiff_r : asg us[r]! ≠ asg vs[r]! := by
        intro heq
        have hall : lexEqVal asg us vs r = true := by
          unfold lexEqVal; rw [List.all_eq_true]
          intro t ht; rw [List.mem_range] at ht
          rw [beq_iff_eq]
          by_cases htr : t < r
          · exact hpref_eq t htr
          · have : t = r := by omega
            subst this; exact heq
        rw [hall] at hneq; cases hneq
      -- Express weight gM flipPairs true and false in terms of asg us[t]! and asg vs[t]!
      have hw_eq (fst : Bool) : weight gM flipPairs fst =
          (List.range 7).foldl (fun acc t =>
            if (if fst then asg us[t]! else asg vs[t]!) then acc + 2 ^ (6 - t) else acc) 0 := by
        unfold weight
        change (List.range 7).foldl _ 0 = _
        have hcongr : ∀ (l : List Nat) (acc : Nat), (∀ t ∈ l, t < 7) →
            l.foldl (fun acc r =>
              let idx := if fst then (flipPairs[r]!).1 else (flipPairs[r]!).2
              if h : idx < 17 then
                if G.Adj (gM ⟨idx, h⟩) (.inr 0) then acc + 2 ^ (flipPairs.length - 1 - r) else acc
              else acc) acc =
            l.foldl (fun acc t =>
              if (if fst then asg us[t]! else asg vs[t]!) then acc + 2 ^ (6 - t) else acc) acc := by
          intro l
          induction l with
          | nil => intro acc _; rfl
          | cons t ts ih =>
            intro acc hl
            rw [List.foldl_cons, List.foldl_cons]
            have ht7 : t < 7 := hl t List.mem_cons_self
            have hstep_acc :
                (let idx := if fst then (flipPairs[t]!).1 else (flipPairs[t]!).2
                 if h : idx < 17 then
                   if G.Adj (gM ⟨idx, h⟩) (.inr 0) then acc + 2 ^ (flipPairs.length - 1 - t) else acc
                 else acc) =
                (if (if fst then asg us[t]! else asg vs[t]!) then acc + 2 ^ (6 - t) else acc) := by
              cases fst
              · have h2 : (flipPairs[t]!).2 < 17 := by interval_cases t <;> decide
                simp only [Bool.false_eq_true, ↓reduceIte, h2, ↓reduceDIte, hbit_v t ht7, decide_eq_true_eq]
                rfl
              · have h1 : (flipPairs[t]!).1 < 17 := by interval_cases t <;> decide
                simp only [↓reduceIte, h1, ↓reduceDIte, hbit_u t ht7, decide_eq_true_eq]
                rfl
            rw [hstep_acc]
            exact ih _ (fun x hx => hl x (List.mem_cons_of_mem t hx))
        exact hcongr _ 0 (fun t ht => List.mem_range.mp ht)
      -- Split binary weight at position r: if asg us[r]! = false and asg vs[r]! = true, then weight true < weight false!
      have hfold_sum (f : Nat → Bool) :
          (List.range 7).foldl (fun acc t => if f t then acc + 2 ^ (6 - t) else acc) 0 =
          ∑ t ∈ Finset.range 7, if f t then 2 ^ (6 - t) else 0 := by
        have gen : ∀ (n : Nat) (acc : Nat),
            (List.range n).foldl (fun a t => if f t then a + 2 ^ (6 - t) else a) acc =
            acc + ∑ t ∈ Finset.range n, if f t then 2 ^ (6 - t) else 0 := by
          intro n
          induction n with
          | zero => intro acc; simp
          | succ n ih =>
            intro acc
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
              ih, Finset.sum_range_succ]
            split_ifs <;> omega
        simpa using gen 7 0
      rw [hw_eq true, hw_eq false] at gM_lex_w
      simp only [↓reduceIte, Bool.false_eq_true] at gM_lex_w
      rw [hfold_sum (fun t => asg us[t]!), hfold_sum (fun t => asg vs[t]!)] at gM_lex_w
      cases hu : asg us[r]! <;> cases hv : asg vs[r]!
      · exact absurd (hu.trans hv.symm) hdiff_r
      · exfalso
        -- Show ∑_{t < 7} (u t) 2^(6-t) < ∑_{t < 7} (v t) 2^(6-t), contradicting gM_lex_w!
        have hr7 : r < 7 := hr
        have hsum_tail : ∑ t ∈ (Finset.range 7).filter (fun t => r < t), 2 ^ (6 - t) < 2 ^ (6 - r) := by
          interval_cases r <;> decide
        have hsplit_u : ∑ t ∈ Finset.range 7, (if asg us[t]! then 2 ^ (6 - t) else 0) =
            (∑ t ∈ (Finset.range 7).filter (fun t => t < r), if asg us[t]! then 2 ^ (6 - t) else 0) +
            (if asg us[r]! then 2 ^ (6 - r) else 0) +
            (∑ t ∈ (Finset.range 7).filter (fun t => r < t), if asg us[t]! then 2 ^ (6 - t) else 0) := by
          have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.range 7) (fun t => t < r)
            (fun t => if asg us[t]! then 2 ^ (6 - t) else 0)).symm
          have h2 : (Finset.range 7).filter (fun t => ¬ t < r) =
              insert r ((Finset.range 7).filter (fun t => r < t)) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]; omega
          rw [h1, h2, Finset.sum_insert (by simp)]; omega
        have hsplit_v : ∑ t ∈ Finset.range 7, (if asg vs[t]! then 2 ^ (6 - t) else 0) =
            (∑ t ∈ (Finset.range 7).filter (fun t => t < r), if asg vs[t]! then 2 ^ (6 - t) else 0) +
            (if asg vs[r]! then 2 ^ (6 - r) else 0) +
            (∑ t ∈ (Finset.range 7).filter (fun t => r < t), if asg vs[t]! then 2 ^ (6 - t) else 0) := by
          have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.range 7) (fun t => t < r)
            (fun t => if asg vs[t]! then 2 ^ (6 - t) else 0)).symm
          have h2 : (Finset.range 7).filter (fun t => ¬ t < r) =
              insert r ((Finset.range 7).filter (fun t => r < t)) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]; omega
          rw [h1, h2, Finset.sum_insert (by simp)]; omega
        have hpref_sum : (∑ t ∈ (Finset.range 7).filter (fun t => t < r), if asg us[t]! then 2 ^ (6 - t) else 0) =
            (∑ t ∈ (Finset.range 7).filter (fun t => t < r), if asg vs[t]! then 2 ^ (6 - t) else 0) :=
          Finset.sum_congr rfl (fun t ht => by rw [hpref_eq t (Finset.mem_filter.mp ht).2])
        have htail_le : (∑ t ∈ (Finset.range 7).filter (fun t => r < t), if asg us[t]! then 2 ^ (6 - t) else 0) ≤
            ∑ t ∈ (Finset.range 7).filter (fun t => r < t), 2 ^ (6 - t) :=
          Finset.sum_le_sum (fun t _ => by split_ifs; exact le_rfl; exact Nat.zero_le _)
        rw [hsplit_u, hsplit_v, hpref_sum, hu, hv] at gM_lex_w
        simp only [Bool.false_eq_true, ↓reduceIte] at gM_lex_w
        omega
      · exact ⟨rfl, rfl⟩
      · exact absurd (hu.trans hv.symm) hdiff_r
    refine lexGeClauses_sound asg us vs b3 (by rfl) (by simp [us, flipPairs]) hdisj_uv hge_uv ?_ cl hs4
    intro r hr
    have hge119 : ¬ (b3 + r < 119) := by omega
    have hgeb1 : ¬ (b3 + r < b1) := by omega
    have hgeb2 : ¬ (b3 + r < b2) := by omega
    have hgeb3 : ¬ (b3 + r < b3) := by omega
    conv_lhs => simp only [asg, hge119, hgeb1, hgeb2, hgeb3, ↓reduceIte, Nat.add_sub_cancel_left]
    unfold lexEqVal
    apply list_all_congr; intro t ht
    have ht7 : t < 7 := by have := List.mem_range.mp ht; simp only [us, flipPairs, List.length_map, List.length_cons, List.length_nil] at hr; omega
    have hu119 : us[t]! < 119 := by
      have : (flipPairs[t]!).1 < 17 := by interval_cases t <;> decide
      rw [hu_at t ht7]; omega
    have hv119 : vs[t]! < 119 := by
      have : (flipPairs[t]!).2 < 17 := by interval_cases t <;> decide
      rw [hv_at t ht7]; omega
    rw [asg_eq_base _ hu119, asg_eq_base _ hv119]

end PaleyBookSAT

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  (∀ D : SimpleGraph (Fin 17), D.CliqueFree 4 → Dᶜ.CliqueFree 4 →
    ∃ e : Fin 17 ≃ Fin 17, ∀ i j : Fin 17, i < j →
      (D.Adj (e i) (e j) ↔ (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val * (j.val - 1) / 2 + i.val) = true)) ∧
  (∀ G : SimpleGraph (Fin 7), G.CliqueFree 3 → Gᶜ.CliqueFree 4 →
    ∃ w ∈ ([480904, 944196, 944204, 483585, 746529, 1581345, 666115, 1714691, 946323] : List Nat),
      ∃ e : Fin 7 ≃ Fin 7, ∀ i j : Fin 7, i < j →
        (G.Adj (e i) (e j) ↔ w.testBit (j.val * (j.val - 1) / 2 + i.val) = true)) ∧
  (∀ (D : SimpleGraph (Fin 17)) (S : Fin 4 → Finset (Fin 17)),
    (∀ i j : Fin 17, D.Adj i j ↔ ([1, 2, 4, 8, 9, 13, 15, 16] : List Nat).contains ((j.val + 17 - i.val) % 17) = true) →
    (∀ k t, D.IsNClique 3 t → ¬ t ⊆ S k) →
    (∀ t : Finset (Fin 17), Dᶜ.IsClique t →
      t.card + (Finset.univ.filter (fun k => Disjoint t (S k))).card ≤ 4) → False)
private def grp2 : List (Nat × Nat × Nat) := [(1714691, 5, 3), (944196, 5, 4), (483585, 1, 6), (944204, 0, 3), (944196, 3, 5), (944196, 1, 5), (944204, 1, 5), (483585, 4, 5), (944204, 1, 2), (480904, 5, 2), (480904, 2, 5), (944196, 5, 1), (483585, 4, 2), (746529, 4, 5), (483585, 2, 6), (944204, 5, 1), (1714691, 0, 1), (483585, 0, 1)]
def H2 : Prop :=
  ∀ o ∈ grp2, ∀ asg : Nat → Bool,
    (∀ cl ∈ PaleyBookSAT.clausesOfTriple 4 5 4 o,
      cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ asg v = true) ∨ (cl.2.testBit v = true ∧ asg v = false)) → False
private def grp3 : List (Nat × Nat × Nat) := [(746529, 5, 0), (746529, 0, 1), (1714691, 1, 0), (946323, 0, 1), (946323, 1, 0), (1581345, 0, 1), (944196, 1, 2), (944196, 0, 4), (1714691, 3, 5), (483585, 2, 4), (944204, 3, 0), (480904, 3, 0), (1714691, 3, 4), (1714691, 1, 5), (944196, 5, 3), (480904, 0, 3), (483585, 1, 0), (746529, 5, 4), (944196, 4, 0)]
def H3 : Prop :=
  ∀ o ∈ grp3, ∀ asg : Nat → Bool,
    (∀ cl ∈ PaleyBookSAT.clausesOfTriple 4 5 4 o,
      cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ asg v = true) ∨ (cl.2.testBit v = true ∧ asg v = false)) → False
private def grp4 : List (Nat × Nat × Nat) := [(480904, 3, 6), (480904, 5, 0), (946323, 1, 3), (480904, 3, 4), (480904, 5, 4), (946323, 3, 1), (1714691, 5, 6), (944204, 3, 5), (1714691, 5, 1), (944196, 4, 5), (946323, 3, 5), (1581345, 2, 3), (483585, 6, 2), (746529, 0, 5), (666115, 0, 1), (944204, 5, 3), (480904, 0, 5), (483585, 6, 1)]
def H4 : Prop :=
  ∀ o ∈ grp4, ∀ asg : Nat → Bool,
    (∀ cl ∈ PaleyBookSAT.clausesOfTriple 4 5 4 o,
      cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ asg v = true) ∨ (cl.2.testBit v = true ∧ asg v = false)) → False

private theorem orbitTable_covered :
    PaleyBookSAT.orbitTable.all (fun e => (grp2.contains (e.1, e.2.2.2.1, e.2.2.2.2.1) || (grp3.contains (e.1, e.2.2.2.1, e.2.2.2.2.1) || grp4.contains (e.1, e.2.2.2.1, e.2.2.2.2.1)))) = true := by decide +kernel

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 C N hC4 _ hN _ hcov cone X Y hX hY hdis hXlo hXhi hXY _ _ _ hN5
  refine PaleyBookSAT.reduce_paley 4 5 4 h1.1 h1.2.1 h1.2.2 ?_ C N hC4 hN hcov X Y hX hY hdis hXlo hXhi (hXlo.trans hXY) hN5
  intro e he
  have hk := List.all_eq_true.mp orbitTable_covered e he
  simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hk
  rcases hk with hm2 | hm3 | hm4
  · exact h2 (e.1, e.2.2.2.1, e.2.2.2.2.1) hm2
  · exact h3 (e.1, e.2.2.2.1, e.2.2.2.2.1) hm3
  · exact h4 (e.1, e.2.2.2.1, e.2.2.2.2.1) hm4

end OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H2_R1_H2_R1
