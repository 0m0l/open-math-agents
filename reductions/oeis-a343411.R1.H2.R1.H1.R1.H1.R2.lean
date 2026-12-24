import OMAReductions.R_oeis_a343411_R1_H2_R1_H1_R1

/-!
We certify the initial segment of the remaining multiples of four.
For each of two residue classes, a reverse bitset represents quotients
by eight. The shifts use even first coordinates and exponents at least
three. Explicit additional tuples cover the exceptional quotients.
This extends the earlier interval certificate by Ho2ru, based on teeverc.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a343411.R1.H2.R1.H1.R1.lean
Giovanni Resta reported numerical verification in OEIS A343411.
-/
namespace OMA.R_oeis_a343411_R1_H2_R1_H1_R1_H1_R2
private def mask (width : ℕ) : ℕ := (1 <<< width) - 1

private theorem maskBit {width i : ℕ} (hi : i < width) : (mask width).testBit i = true := by
  rw [mask, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  exact hi

private def all (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, i => f i
  | d + 1, i => all f d i ||| all f d (i + (1 <<< d))

private theorem allSound {f : ℕ → ℕ} {d i b : ℕ}
    (h : (all f d i).testBit b = true) : ∃ j, (f j).testBit b = true := by
  induction d generalizing i with
  | zero => exact ⟨i, h⟩
  | succ d ih =>
    change (all f d i ||| all f d (i + (1 <<< d))).testBit b = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    exact h.elim ih ih

private theorem shiftSound {base : ℕ} {f : ℕ → ℕ} {d b : ℕ}
    (h : (all (fun i => base >>> f i) d 0).testBit b = true) :
    ∃ j, base.testBit (b + f j) = true := by
  obtain ⟨j, hj⟩ := allSound h
  exact ⟨j, by simpa only [Nat.testBit_shiftRight, Nat.add_comm] using hj⟩

private def zValue (i : ℕ) : ℕ := (i + 1)^3 / 3
private def zQuot (i : ℕ) : ℕ := zValue i / 8

private theorem zMono : Monotone zQuot := by
  intro a b hab
  exact Nat.div_le_div_right (Nat.div_le_div_right (Nat.pow_le_pow_left (by omega) 3))

private def zOrigin (top depth i : ℕ) : ℕ :=
  min top (zQuot (i + (1 <<< depth) - 1))

private theorem originRight (top depth i : ℕ) :
    zOrigin top (depth+1) i = zOrigin top depth (i + (1 <<< depth)) := by
  unfold zOrigin
  simp only [Nat.shiftLeft_eq, one_mul, pow_succ]
  have shift : i + 2^depth * 2 - 1 = i + 2^depth + 2^depth - 1 := by omega
  rw [shift]

private theorem originMono (top depth : ℕ) : Monotone (zOrigin top depth) := by
  intro i j hij
  exact min_le_min_left _ (zMono (by omega))

/-- The segment stores its bits back from its greatest quotient. Combining adjacent
segments only requires shifting the left segment by the difference of the origins. -/
private def zTree (r top : ℕ) : ℕ → ℕ → ℕ
  | 0, i => if zQuot i ≤ top ∧ zValue i % 8 = r then 1 else 0
  | d + 1, i =>
    if zQuot i ≤ top then
      let mid := i + (1 <<< d)
      let upper := zOrigin top (d+1) i
      let leftUpper := zOrigin top d i
      (zTree r top d i <<< (upper - leftUpper)) ||| zTree r top d mid
    else 0

private theorem zTreeSound {r top d i b : ℕ} (h : (zTree r top d i).testBit b = true) :
    ∃ z, zValue z % 8 = r ∧ zQuot z + b = zOrigin top d i := by
  induction d generalizing i b with
  | zero =>
    unfold zTree at h
    split at h
    next hz =>
      have hb := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
      exact ⟨i, hz.2, by simpa [zOrigin, hb] using (Nat.min_eq_right hz.1).symm⟩
    next => simp at h
  | succ d ih =>
    unfold zTree at h
    split at h
    next =>
      dsimp only at h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with hl | hr
      · simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hl
        obtain ⟨z, hzr, hz⟩ := ih hl.2
        have hh : zOrigin top d i ≤ zOrigin top (d+1) i := by
          rw [originRight]
          exact originMono top d (Nat.le_add_right _ _)
        exact ⟨z, hzr, by omega⟩
      · obtain ⟨z, hzr, hz⟩ := ih hr
        exact ⟨z, hzr, (originRight top d i).symm ▸ hz⟩
    next => simp at h

private def zBits (r top : ℕ) : ℕ :=
  zTree r top 10 0 <<< (top - zOrigin top 10 0)

private theorem zBitsSound {r top b : ℕ} (h : (zBits r top).testBit b = true) :
    ∃ z, zValue z % 8 = r ∧ zQuot z + b = top := by
  simp only [zBits, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨z, hr, hz⟩ := zTreeSound h.2
  have htop : zOrigin top 10 0 ≤ top := min_le_left _ _
  exact ⟨z, hr, by omega⟩

private def yValue (i : ℕ) : ℕ := (i + 1)^3 / 2
private def xQuot (i : ℕ) : ℕ := (i + 1)^3
private def wQuot (i : ℕ) : ℕ := 2^i

private def yShift (r t top y : ℕ) : ℕ :=
  let a := yValue y + t
  if a % 8 = r ∧ a / 8 ≤ top then zBits t top >>> (a / 8) else 0

private def yzBits (r top : ℕ) : ℕ :=
  all (fun t => all (yShift r t top) 10 0) 3 0

private def xyzBits (r top : ℕ) : ℕ := all (fun i => yzBits r top >>> xQuot i) 9 0

private def regular (r top : ℕ) : ℕ := all (fun i => xyzBits r top >>> wQuot i) 5 0

private theorem regularSound {r top b : ℕ} (hb : b ≤ top)
    (h : (regular r top).testBit b = true) :
    ∃ x y z w : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      x^3 + y^3/2 + z^3/3 + 2^w = 8*(top-b)+r := by
  obtain ⟨w, hw⟩ := shiftSound (f := wQuot) h
  obtain ⟨x, hx⟩ := shiftSound (f := xQuot) hw
  obtain ⟨t, ht⟩ := allSound hx
  obtain ⟨y, hy⟩ := allSound ht
  unfold yShift at hy
  dsimp only at hy
  split at hy
  next hyt =>
    rw [Nat.testBit_shiftRight] at hy
    obtain ⟨z, hzr, hz⟩ := zBitsSound hy
    have hmodz := Nat.mod_add_div (zValue z) 8
    have hmody := Nat.mod_add_div (yValue y + t) 8
    have hxc : (2 * (x+1))^3 = 8*(x+1)^3 := by ring
    have hwc : (2 : ℕ)^(w+3) = 8*2^w := by rw [pow_add]; ring
    change zValue z / 8 + ((yValue y+t)/8 + (b + 2^w + (x+1)^3)) = top at hz
    refine ⟨2*(x+1), y+1, z+1, w+3, by omega, by omega, by omega, ?_⟩
    change (2*(x+1))^3 + yValue y + zValue z + 2^(w+3) = _
    rw [hxc, hwc]
    omega
  next => simp at hy

private structure Witness where
  x : ℕ
  y : ℕ
  z : ℕ
  w : ℕ

private def Witness.value (a : Witness) : ℕ := a.x^3 + a.y^3/2 + a.z^3/3 + 2^a.w

private def witnessBit (r top : ℕ) (a : Witness) : ℕ :=
  if 0 < a.x ∧ 0 < a.y ∧ 0 < a.z ∧ a.value % 8 = r ∧ a.value / 8 ≤ top then
    1 <<< (top - a.value / 8)
  else 0

private def patch (r top : ℕ) (cs : List Witness) : ℕ :=
  cs.foldr (fun a acc => witnessBit r top a ||| acc) 0

private theorem patchSound {r top b : ℕ} {cs : List Witness}
    (h : (patch r top cs).testBit b = true) :
    ∃ x y z w : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      x^3 + y^3/2 + z^3/3 + 2^w = 8*(top-b)+r := by
  induction cs with
  | nil => simp [patch] at h
  | cons a cs ih =>
    simp only [patch, List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · unfold witnessBit at h
      split at h
      next valid =>
        simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
        have hh := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h.2
        have hm := Nat.mod_add_div a.value 8
        refine ⟨a.x, a.y, a.z, a.w, valid.1, valid.2.1, valid.2.2.1, ?_⟩
        change a.value = _
        omega
      next => simp at h
    · exact ih h

private def top (r : ℕ) : ℕ := (180000000 - r) / 8

private theorem intervalSound {r : ℕ} {cs : List Witness}
    (h : (regular r (top r) ||| patch r (top r) cs) &&& mask 10000000 = mask 10000000)
    (n : ℕ) (lo : 100000000 < n) (hi : n ≤ 180000000) (hr : n % 8 = r) :
    ∃ x y z w : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x^3 + y^3/2 + z^3/3 + 2^w = n := by
  have hrange := Nat.mod_lt n (by decide : 0 < 8)
  have hdiv := Nat.mod_add_div n 8
  have hu : n/8 ≤ top r := by unfold top; omega
  have hb : top r-n/8 < 10000000 := by unfold top; omega
  have good := maskBit hb
  have hb' := congrArg (fun m : ℕ => m.testBit (top r - n/8)) h
  rw [Nat.testBit_and, good, Bool.and_true, Nat.testBit_or, Bool.or_eq_true] at hb'
  have sum : 8 * (top r - (top r - n/8)) + r = n := by omega
  rw [← sum]
  exact hb'.elim (regularSound (Nat.sub_le _ _)) patchSound


private def ws0 : List Witness := [⟨7,175,806,15⟩,
⟨83,689,327,15⟩,
⟨159,690,183,14⟩,
⟨15,490,646,4⟩,
⟨31,226,736,20⟩,
⟨79,434,166,26⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check0 : (regular 0 (top 0) ||| patch 0 (top 0) ws0) &&&
    mask 10000000 = mask 10000000 := by decide +kernel

private def ws4 : List Witness := [⟨47,176,159,27⟩,
⟨35,418,664,14⟩,
⟨6,625,48,2⟩]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check4 : (regular 4 (top 4) ||| patch 4 (top 4) ws4) &&&
    mask 10000000 = mask 10000000 := by decide +kernel

def H1 : Prop :=
  ∀ n : ℕ, 180000000 < n → n ≤ 1000000000 → n % 8 = 0 →
    ∃ x y z w : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x^3 + y^3/2 + z^3/3 + 2^w = n

def H2 : Prop :=
  ∀ n : ℕ, 180000000 < n → n ≤ 1000000000 → n % 8 = 4 →
    ∃ x y z w : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x^3 + y^3/2 + z^3/3 + 2^w = n

theorem main : H1 → H2 → OMA.R_oeis_a343411_R1_H2_R1_H1_R1.H1 := by
  intro h0 h4 n lo hi hr
  have split : n%8=0 ∨ n%8=4 := by omega
  by_cases small : n ≤ 180000000
  · exact split.elim (intervalSound check0 n lo small) (intervalSound check4 n lo small)
  · exact split.elim (h0 n (by omega) hi) (h4 n (by omega) hi)

end OMA.R_oeis_a343411_R1_H2_R1_H1_R1_H1_R2
