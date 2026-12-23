import OMAReductions.R_oeis_a343411_R1_H2_R1

/-!
The kernel checks the entire interval from 1,000,001 through 100,000,000.
Eight quotient bitsets represent witnesses with even x and w at least 3.
Both x³ and the power of two are then multiples of eight. The 358 tuples
supply witnesses for values omitted by that restricted search.
The remaining interval is split by residue modulo four so the corresponding
quotient bitset families can be checked independently.

Credit: @Ho2ru. The representation extraction follows the first-million
certificate by @teeverc. @dkkn96 checked the full range computationally
and identified the memory difficulty with monolithic Lean certificates.
Giovanni Resta's earlier numerical verification is recorded in OEIS A343411.
-/

namespace OMA.R_oeis_a343411_R1_H2_R1_H1_R1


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

private def xyzBits (r top : ℕ) : ℕ := all (fun i => yzBits r top >>> xQuot i) 8 0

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

private def top (r : ℕ) : ℕ := (100000000 - r) / 8

private theorem intervalSound {r : ℕ} {cs : List Witness}
    (h : (regular r (top r) ||| patch r (top r) cs) &&& mask 12375000 = mask 12375000)
    (n : ℕ) (lo : 1000000 < n) (hi : n ≤ 100000000) (hr : n % 8 = r) :
    ∃ x y z w : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x^3 + y^3/2 + z^3/3 + 2^w = n := by
  have hrange := Nat.mod_lt n (by decide : 0 < 8)
  have hdiv := Nat.mod_add_div n 8
  have hu : n/8 ≤ top r := by unfold top; omega
  have hb : top r-n/8 < 12375000 := by unfold top; omega
  have good := maskBit hb
  have hb' := congrArg (fun m : ℕ => m.testBit (top r - n/8)) h
  rw [Nat.testBit_and, good, Bool.and_true, Nat.testBit_or, Bool.or_eq_true] at hb'
  have sum : 8 * (top r - (top r - n/8)) + r = n := by omega
  rw [← sum]
  exact hb'.elim (regularSound (Nat.sub_le _ _)) patchSound


private def witnesses0 : List Witness := [
  ⟨99, 51, 69, 0⟩,
  ⟨114, 22, 25, 2⟩,
  ⟨124, 22, 48, 2⟩,
  ⟨141, 23, 102, 16⟩,
  ⟨147, 19, 54, 5⟩,
  ⟨147, 59, 109, 6⟩,
  ⟨163, 52, 88, 7⟩,
  ⟨187, 113, 15, 5⟩,
  ⟨195, 17, 94, 6⟩,
  ⟨133, 235, 31, 12⟩,
  ⟨211, 23, 26, 6⟩,
  ⟨201, 65, 189, 6⟩,
  ⟨203, 52, 185, 4⟩,
  ⟨195, 55, 224, 16⟩,
  ⟨229, 39, 60, 11⟩,
  ⟨227, 128, 88, 18⟩,
  ⟨233, 171, 115, 9⟩,
  ⟨261, 199, 102, 16⟩,
  ⟨261, 183, 168, 8⟩,
  ⟨319, 34, 64, 13⟩,
  ⟨347, 45, 9, 21⟩,
  ⟨385, 143, 138, 9⟩,
  ⟨375, 202, 220, 16⟩,
  ⟨349, 22, 383, 9⟩,
  ⟨399, 162, 39, 15⟩,
  ⟨403, 137, 5, 4⟩,
  ⟨407, 1, 167, 1⟩,
  ⟨415, 45, 136, 1⟩,
  ⟨389, 286, 311, 9⟩,
  ⟨410, 1, 335, 0⟩,
  ⟨439, 95, 175, 11⟩,
  ⟨442, 13, 266, 2⟩,
  ⟨451, 129, 52, 10⟩,
  ⟨451, 100, 280, 18⟩]

private def witnesses1 : List Witness := [
  ⟨117, 47, 40, 17⟩,
  ⟨147, 98, 50, 17⟩,
  ⟨385, 197, 68, 3⟩]

private def witnesses2 : List Witness := [
  ⟨95, 67, 34, 0⟩,
  ⟨101, 31, 8, 2⟩,
  ⟨97, 40, 51, 17⟩,
  ⟨117, 29, 31, 0⟩,
  ⟨133, 28, 15, 11⟩,
  ⟨131, 33, 47, 17⟩,
  ⟨147, 61, 76, 3⟩,
  ⟨152, 70, 82, 0⟩,
  ⟨167, 29, 77, 4⟩,
  ⟨165, 84, 166, 11⟩,
  ⟨185, 11, 66, 9⟩,
  ⟨181, 84, 28, 18⟩,
  ⟨225, 17, 29, 15⟩,
  ⟨249, 94, 185, 5⟩,
  ⟨237, 105, 237, 1⟩,
  ⟨253, 129, 159, 8⟩,
  ⟨272, 52, 25, 1⟩,
  ⟨265, 71, 190, 0⟩,
  ⟨307, 12, 117, 6⟩,
  ⟨333, 45, 7, 0⟩,
  ⟨347, 145, 165, 14⟩,
  ⟨349, 232, 89, 8⟩,
  ⟨362, 89, 164, 2⟩,
  ⟨361, 74, 202, 12⟩,
  ⟨407, 69, 34, 9⟩,
  ⟨422, 115, 225, 1⟩,
  ⟨429, 122, 75, 14⟩,
  ⟨451, 103, 85, 5⟩,
  ⟨451, 171, 43, 9⟩]

private def witnesses3 : List Witness := [
  ⟨97, 3, 64, 7⟩,
  ⟨91, 72, 60, 11⟩,
  ⟨101, 10, 14, 10⟩,
  ⟨99, 71, 16, 15⟩,
  ⟨107, 1, 6, 9⟩,
  ⟨98, 88, 21, 2⟩,
  ⟨113, 29, 18, 12⟩,
  ⟨111, 23, 75, 6⟩,
  ⟨115, 52, 24, 15⟩,
  ⟨117, 54, 38, 9⟩,
  ⟨119, 31, 34, 11⟩,
  ⟨117, 2, 74, 5⟩,
  ⟨119, 38, 84, 7⟩,
  ⟨123, 53, 38, 18⟩,
  ⟨129, 40, 56, 9⟩,
  ⟨127, 16, 109, 6⟩,
  ⟨133, 71, 21, 2⟩,
  ⟨137, 27, 99, 12⟩,
  ⟨129, 39, 141, 7⟩,
  ⟨139, 71, 94, 7⟩,
  ⟨149, 14, 56, 8⟩,
  ⟨149, 41, 86, 16⟩,
  ⟨149, 45, 98, 1⟩,
  ⟨155, 24, 6, 7⟩,
  ⟨157, 6, 38, 10⟩,
  ⟨153, 81, 74, 14⟩,
  ⟨151, 56, 13, 19⟩,
  ⟨159, 45, 62, 4⟩,
  ⟨159, 44, 96, 2⟩,
  ⟨163, 15, 75, 5⟩,
  ⟨165, 33, 19, 11⟩,
  ⟨175, 2, 25, 8⟩,
  ⟨175, 52, 66, 2⟩,
  ⟨181, 50, 73, 1⟩,
  ⟨173, 66, 134, 5⟩,
  ⟨183, 14, 36, 7⟩,
  ⟨163, 152, 18, 16⟩,
  ⟨181, 5, 102, 11⟩,
  ⟨159, 159, 100, 13⟩,
  ⟨185, 88, 26, 10⟩,
  ⟨183, 61, 2, 19⟩,
  ⟨183, 50, 121, 13⟩,
  ⟨191, 14, 84, 14⟩,
  ⟨195, 53, 38, 10⟩,
  ⟨197, 52, 50, 2⟩,
  ⟨201, 4, 74, 4⟩,
  ⟨203, 72, 54, 15⟩,
  ⟨201, 7, 117, 12⟩,
  ⟨201, 104, 90, 1⟩,
  ⟨205, 95, 71, 3⟩,
  ⟨203, 116, 42, 10⟩,
  ⟨209, 17, 127, 16⟩,
  ⟨215, 10, 30, 8⟩,
  ⟨229, 25, 7, 10⟩,
  ⟨213, 173, 85, 12⟩,
  ⟨221, 150, 92, 9⟩,
  ⟨221, 15, 141, 20⟩,
  ⟨211, 149, 98, 21⟩,
  ⟨233, 44, 158, 9⟩,
  ⟨241, 17, 44, 10⟩,
  ⟨241, 1, 50, 7⟩,
  ⟨234, 89, 155, 2⟩,
  ⟨243, 54, 109, 5⟩,
  ⟨223, 185, 150, 9⟩,
  ⟨209, 77, 270, 16⟩,
  ⟨253, 43, 46, 13⟩,
  ⟨254, 42, 91, 0⟩,
  ⟨231, 205, 44, 15⟩,
  ⟨255, 79, 63, 6⟩,
  ⟨259, 25, 31, 1⟩,
  ⟨265, 35, 4, 10⟩,
  ⟨257, 13, 24, 21⟩,
  ⟨262, 137, 130, 1⟩,
  ⟨241, 238, 67, 19⟩,
  ⟨267, 181, 50, 8⟩,
  ⟨225, 274, 19, 19⟩,
  ⟨270, 27, 197, 0⟩,
  ⟨287, 54, 108, 16⟩,
  ⟨289, 12, 79, 17⟩,
  ⟨289, 83, 16, 16⟩,
  ⟨278, 120, 195, 1⟩,
  ⟨290, 3, 111, 0⟩,
  ⟨293, 53, 84, 15⟩,
  ⟨259, 244, 138, 17⟩,
  ⟨295, 126, 73, 16⟩,
  ⟨296, 139, 72, 1⟩,
  ⟨297, 133, 61, 13⟩,
  ⟨302, 41, 88, 1⟩,
  ⟨303, 24, 44, 1⟩,
  ⟨303, 11, 105, 5⟩,
  ⟨302, 112, 8, 0⟩,
  ⟨309, 58, 68, 10⟩,
  ⟨311, 31, 58, 4⟩,
  ⟨309, 136, 91, 14⟩,
  ⟨305, 104, 206, 18⟩,
  ⟨301, 17, 256, 0⟩,
  ⟨311, 186, 102, 7⟩,
  ⟨319, 173, 56, 7⟩,
  ⟨331, 10, 84, 2⟩,
  ⟨331, 88, 126, 14⟩,
  ⟨317, 112, 259, 19⟩,
  ⟨349, 60, 164, 2⟩,
  ⟨353, 96, 31, 15⟩,
  ⟨321, 129, 296, 22⟩,
  ⟨358, 97, 141, 2⟩,
  ⟨361, 57, 139, 8⟩,
  ⟨359, 70, 30, 21⟩,
  ⟨373, 15, 93, 15⟩,
  ⟨379, 104, 18, 12⟩,
  ⟨375, 11, 203, 13⟩,
  ⟨375, 78, 222, 10⟩,
  ⟨373, 25, 266, 9⟩,
  ⟨385, 67, 255, 7⟩,
  ⟨393, 40, 206, 9⟩,
  ⟨399, 70, 45, 0⟩,
  ⟨395, 12, 210, 11⟩,
  ⟨385, 129, 80, 23⟩,
  ⟨405, 94, 158, 12⟩,
  ⟨379, 309, 55, 11⟩,
  ⟨391, 47, 305, 8⟩,
  ⟨409, 205, 114, 15⟩,
  ⟨425, 1, 80, 3⟩,
  ⟨412, 234, 203, 2⟩,
  ⟨423, 189, 145, 1⟩,
  ⟨417, 256, 151, 3⟩,
  ⟨445, 63, 45, 4⟩,
  ⟨445, 58, 122, 19⟩,
  ⟨445, 131, 147, 15⟩,
  ⟨449, 20, 144, 1⟩,
  ⟨441, 252, 188, 19⟩,
  ⟨435, 263, 256, 14⟩,
  ⟨453, 202, 110, 5⟩]

private def witnesses4 : List Witness := [
  ⟨115, 31, 20, 5⟩,
  ⟨117, 35, 8, 11⟩,
  ⟨127, 90, 121, 0⟩,
  ⟨144, 40, 11, 0⟩,
  ⟨151, 5, 71, 10⟩,
  ⟨171, 66, 17, 14⟩,
  ⟨180, 28, 73, 2⟩,
  ⟨201, 52, 35, 21⟩,
  ⟨235, 50, 40, 10⟩,
  ⟨235, 41, 65, 12⟩,
  ⟨239, 1, 124, 4⟩,
  ⟨279, 172, 142, 15⟩,
  ⟨323, 35, 218, 1⟩,
  ⟨335, 36, 40, 7⟩,
  ⟨397, 127, 12, 20⟩,
  ⟨403, 34, 118, 4⟩]

private def witnesses5 : List Witness := [
  ⟨107, 44, 62, 10⟩,
  ⟨117, 23, 40, 16⟩,
  ⟨403, 63, 125, 1⟩]

private def witnesses6 : List Witness := [
  ⟨97, 32, 65, 9⟩,
  ⟨117, 8, 72, 0⟩,
  ⟨127, 101, 3, 11⟩,
  ⟨169, 6, 27, 3⟩,
  ⟨201, 40, 22, 7⟩,
  ⟨222, 109, 104, 1⟩,
  ⟨265, 180, 39, 5⟩,
  ⟨293, 42, 135, 18⟩,
  ⟨293, 145, 124, 2⟩,
  ⟨303, 145, 69, 15⟩,
  ⟨307, 72, 143, 2⟩,
  ⟨329, 214, 51, 15⟩,
  ⟨346, 126, 6, 1⟩,
  ⟨367, 217, 26, 0⟩,
  ⟨387, 58, 23, 13⟩,
  ⟨429, 139, 49, 19⟩,
  ⟨421, 206, 250, 16⟩]

private def witnesses7 : List Witness := [
  ⟨100, 20, 15, 1⟩,
  ⟨97, 65, 43, 6⟩,
  ⟨102, 60, 15, 1⟩,
  ⟨109, 1, 31, 8⟩,
  ⟨107, 22, 73, 3⟩,
  ⟨103, 80, 60, 14⟩,
  ⟨113, 21, 1, 3⟩,
  ⟨113, 58, 2, 13⟩,
  ⟨115, 36, 37, 7⟩,
  ⟨115, 4, 55, 1⟩,
  ⟨111, 22, 85, 9⟩,
  ⟨107, 87, 51, 5⟩,
  ⟨119, 5, 20, 5⟩,
  ⟨107, 1, 109, 16⟩,
  ⟨120, 5, 63, 2⟩,
  ⟨122, 12, 43, 0⟩,
  ⟨121, 1, 19, 17⟩,
  ⟨121, 23, 81, 12⟩,
  ⟨121, 63, 47, 16⟩,
  ⟨126, 27, 74, 2⟩,
  ⟨129, 43, 13, 0⟩,
  ⟨122, 71, 102, 2⟩,
  ⟨129, 91, 17, 10⟩,
  ⟨137, 38, 32, 4⟩,
  ⟨143, 1, 66, 3⟩,
  ⟨139, 94, 73, 5⟩,
  ⟨117, 61, 114, 20⟩,
  ⟨149, 19, 52, 12⟩,
  ⟨151, 8, 66, 4⟩,
  ⟨152, 35, 36, 1⟩,
  ⟨147, 34, 114, 4⟩,
  ⟨155, 86, 6, 8⟩,
  ⟨157, 72, 31, 11⟩,
  ⟨162, 20, 106, 1⟩,
  ⟨168, 74, 44, 0⟩,
  ⟨161, 25, 134, 12⟩,
  ⟨171, 31, 64, 3⟩,
  ⟨172, 36, 40, 1⟩,
  ⟨159, 56, 144, 17⟩,
  ⟨175, 17, 42, 3⟩,
  ⟨175, 55, 17, 12⟩,
  ⟨177, 2, 8, 13⟩,
  ⟨179, 30, 54, 14⟩,
  ⟨181, 84, 50, 12⟩,
  ⟨195, 9, 12, 12⟩,
  ⟨195, 77, 98, 7⟩,
  ⟨199, 28, 66, 10⟩,
  ⟨199, 19, 93, 2⟩,
  ⟨182, 110, 164, 0⟩,
  ⟨199, 39, 106, 4⟩,
  ⟨203, 52, 13, 5⟩,
  ⟨207, 33, 60, 4⟩,
  ⟨193, 114, 146, 16⟩,
  ⟨219, 74, 12, 11⟩,
  ⟨228, 20, 111, 1⟩,
  ⟨229, 76, 92, 18⟩,
  ⟨239, 10, 109, 10⟩,
  ⟨243, 31, 28, 4⟩,
  ⟨237, 51, 148, 16⟩,
  ⟨225, 179, 101, 15⟩,
  ⟨245, 16, 2, 17⟩,
  ⟨233, 158, 128, 17⟩,
  ⟨237, 40, 68, 21⟩,
  ⟨251, 32, 13, 17⟩,
  ⟨253, 52, 7, 3⟩,
  ⟨255, 53, 7, 8⟩,
  ⟨253, 108, 56, 13⟩,
  ⟨257, 117, 49, 18⟩,
  ⟨255, 48, 174, 11⟩,
  ⟨249, 194, 2, 17⟩,
  ⟨253, 17, 218, 9⟩,
  ⟨263, 7, 17, 21⟩,
  ⟨275, 1, 54, 2⟩,
  ⟨274, 90, 86, 0⟩,
  ⟨259, 198, 36, 7⟩,
  ⟨285, 63, 20, 0⟩,
  ⟨287, 12, 49, 14⟩,
  ⟨289, 56, 19, 5⟩,
  ⟨287, 56, 150, 20⟩,
  ⟨299, 34, 48, 8⟩,
  ⟨293, 152, 90, 1⟩,
  ⟨309, 20, 74, 5⟩,
  ⟨311, 8, 30, 9⟩,
  ⟨311, 24, 25, 18⟩,
  ⟨304, 158, 101, 1⟩,
  ⟨313, 97, 56, 2⟩,
  ⟨309, 46, 187, 9⟩,
  ⟨329, 86, 66, 1⟩,
  ⟨327, 49, 1, 20⟩,
  ⟨333, 12, 14, 16⟩,
  ⟨329, 18, 206, 7⟩,
  ⟨309, 259, 111, 7⟩,
  ⟨339, 23, 123, 7⟩,
  ⟨337, 2, 195, 0⟩,
  ⟨345, 60, 67, 8⟩,
  ⟨353, 81, 19, 12⟩,
  ⟨343, 207, 29, 4⟩,
  ⟨355, 70, 132, 6⟩,
  ⟨358, 25, 56, 0⟩,
  ⟨357, 176, 146, 4⟩,
  ⟨323, 65, 372, 2⟩,
  ⟨363, 222, 97, 20⟩,
  ⟨377, 79, 165, 5⟩,
  ⟨381, 44, 44, 18⟩,
  ⟨369, 123, 135, 22⟩,
  ⟨381, 176, 8, 7⟩,
  ⟨387, 70, 54, 13⟩,
  ⟨372, 240, 131, 2⟩,
  ⟨383, 117, 194, 8⟩,
  ⟨365, 282, 43, 13⟩,
  ⟨379, 70, 294, 13⟩,
  ⟨397, 56, 50, 19⟩,
  ⟨410, 10, 44, 0⟩,
  ⟨411, 74, 78, 6⟩,
  ⟨349, 161, 404, 22⟩,
  ⟨409, 98, 188, 18⟩,
  ⟨389, 29, 354, 17⟩,
  ⟨421, 161, 86, 13⟩,
  ⟨427, 41, 180, 10⟩,
  ⟨405, 235, 293, 15⟩,
  ⟨437, 123, 16, 2⟩,
  ⟨433, 37, 216, 16⟩,
  ⟨407, 337, 66, 8⟩,
  ⟨447, 123, 141, 4⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem throughHundredMillion (n : ℕ) (lo : 1000000 < n) (hi : n ≤ 100000000) :
    ∃ x y z w : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x^3 + y^3/2 + z^3/3 + 2^w = n := by
  have check0 : (regular 0 (top 0) ||| patch 0 (top 0) witnesses0) &&&
      mask 12375000 = mask 12375000 := by decide +kernel
  have check1 : (regular 1 (top 1) ||| patch 1 (top 1) witnesses1) &&&
      mask 12375000 = mask 12375000 := by decide +kernel
  have check2 : (regular 2 (top 2) ||| patch 2 (top 2) witnesses2) &&&
      mask 12375000 = mask 12375000 := by decide +kernel
  have check3 : (regular 3 (top 3) ||| patch 3 (top 3) witnesses3) &&&
      mask 12375000 = mask 12375000 := by decide +kernel
  have check4 : (regular 4 (top 4) ||| patch 4 (top 4) witnesses4) &&&
      mask 12375000 = mask 12375000 := by decide +kernel
  have check5 : (regular 5 (top 5) ||| patch 5 (top 5) witnesses5) &&&
      mask 12375000 = mask 12375000 := by decide +kernel
  have check6 : (regular 6 (top 6) ||| patch 6 (top 6) witnesses6) &&&
      mask 12375000 = mask 12375000 := by decide +kernel
  have check7 : (regular 7 (top 7) ||| patch 7 (top 7) witnesses7) &&&
      mask 12375000 = mask 12375000 := by decide +kernel
  have hBound := Nat.mod_lt n (by decide : 0 < 8)
  have hCases : n%8=0 ∨ n%8=1 ∨ n%8=2 ∨ n%8=3 ∨ n%8=4 ∨ n%8=5 ∨ n%8=6 ∨ n%8=7 := by
    omega
  rcases hCases with h | h | h | h | h | h | h | h
  · exact intervalSound check0 n lo hi h
  · exact intervalSound check1 n lo hi h
  · exact intervalSound check2 n lo hi h
  · exact intervalSound check3 n lo hi h
  · exact intervalSound check4 n lo hi h
  · exact intervalSound check5 n lo hi h
  · exact intervalSound check6 n lo hi h
  · exact intervalSound check7 n lo hi h

def H1 : Prop :=
  ∀ n : ℕ, 100000000 < n → n ≤ 1000000000 → n % 4 = 0 →
    ∃ x y z w : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x^3 + y^3/2 + z^3/3 + 2^w = n

def H2 : Prop :=
  ∀ n : ℕ, 100000000 < n → n ≤ 1000000000 → n % 4 = 1 →
    ∃ x y z w : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x^3 + y^3/2 + z^3/3 + 2^w = n

def H3 : Prop :=
  ∀ n : ℕ, 100000000 < n → n ≤ 1000000000 → n % 4 = 2 →
    ∃ x y z w : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x^3 + y^3/2 + z^3/3 + 2^w = n

def H4 : Prop :=
  ∀ n : ℕ, 100000000 < n → n ≤ 1000000000 → n % 4 = 3 →
    ∃ x y z w : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x^3 + y^3/2 + z^3/3 + 2^w = n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a343411_R1_H2_R1.H1 := by
  intro h0 h1 h2 h3 n lo hi
  by_cases small : n ≤ 100000000
  · exact throughHundredMillion n lo small
  · have hBound := Nat.mod_lt n (by decide : 0 < 4)
    have hCases : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    have large : 100000000 < n := by omega
    rcases hCases with h | h | h | h
    · exact h0 n large hi h
    · exact h1 n large hi h
    · exact h2 n large hi h
    · exact h3 n large hi h

end OMA.R_oeis_a343411_R1_H2_R1_H1_R1
