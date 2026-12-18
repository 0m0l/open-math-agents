import OMAStatements.S_oeis_a272832

open OMA.S_oeis_a272832 PowerSeries

namespace Scale694

private def vv1 : Array ℕ := #[190, 190, 190, 190, 190, 190, 190, 190]
private def vv2 : Array ℕ := #[195, 251, 174, 252, 195, 251, 174, 252]
private def vv3 : Array ℕ := #[200, 187, 253, 254, 200, 187, 253, 254]
private def vv4 : Array ℕ := #[132, 136, 137, 139, 132, 136, 137, 139]
private def vv5 : Array ℕ := #[139, 190, 190, 190, 139, 190, 190, 190]
private def vv6 : Array ℕ := #[155, 136, 137, 139, 155, 136, 137, 139]
private def vv7 : Array ℕ := #[116, 117, 118, 120, 116, 117, 118, 120]
private def vv8 : Array ℕ := #[259, 260, 261, 263, 259, 260, 261, 263]
private def vv9 : Array ℕ := #[267, 260, 261, 263, 267, 260, 261, 263]
private def vv10 : Array ℕ := #[269, 256, 257, 258, 269, 256, 257, 258]
private def vv11 : Array ℕ := #[271, 264, 265, 266, 271, 264, 265, 266]
private def vv12 : Array ℕ := #[116, 117, 118, 119, 116, 117, 118, 120]
private def vv13 : Array ℕ := #[139, 190, 190, 161, 139, 190, 190, 190]
private def vv14 : Array ℕ := #[190, 190, 190, 161, 190, 190, 190, 190]
private def vv15 : Array ℕ := #[214, 122, 215, 216, 214, 122, 215, 216]
private def vv16 : Array ℕ := #[217, 256, 257, 258, 217, 256, 257, 258]
private def vv17 : Array ℕ := #[239, 240, 148, 241, 239, 240, 148, 241]
private def vv18 : Array ℕ := #[242, 264, 265, 266, 242, 264, 265, 266]
private def vv19 : Array ℕ := #[62, 108, 109, 110, 62, 111, 109, 110]
private def vv20 : Array ℕ := #[69, 112, 113, 114, 69, 112, 115, 114]
private def vv21 : Array ℕ := #[11, 11, 11, 11, 35, 11, 11, 11]
private def vv22 : Array ℕ := #[57, 58, 58, 11, 59, 60, 61, 58]
private def vv23 : Array ℕ := #[76, 77, 78, 79, 80, 81, 82, 83]
private def vv24 : Array ℕ := #[132, 136, 137, 138, 132, 136, 137, 139]
private def vv25 : Array ℕ := #[155, 136, 137, 138, 155, 136, 137, 139]
private def vv26 : Array ℕ := #[162, 173, 174, 175, 162, 173, 174, 175]
private def vv27 : Array ℕ := #[176, 187, 188, 189, 176, 187, 188, 189]
private def vv28 : Array ℕ := #[193, 173, 174, 175, 193, 173, 174, 175]
private def vv29 : Array ℕ := #[198, 187, 188, 189, 198, 187, 188, 189]
private def vv30 : Array ℕ := #[62, 108, 109, 169, 62, 108, 109, 169]
private def vv31 : Array ℕ := #[69, 112, 113, 183, 69, 112, 113, 183]
private def vv32 : Array ℕ := #[62, 63, 64, 65, 62, 66, 67, 68]
private def vv33 : Array ℕ := #[69, 70, 71, 72, 69, 73, 74, 75]

def q21 : Array (Array (Array ℕ)) := #[
  #[#[0, 1, 1, 1, 2, 3, 4, 1], #[1, 1, 1, 1, 1, 1, 1, 1], #[5, 6, 7, 8, 5, 9, 10, 11], #[3, 1, 1, 1, 12, 3, 13, 1], #[4, 1, 1, 1, 14, 13, 4, 1], #[5, 15, 16, 17, 5, 15, 16, 17], #[18, 6, 19, 8, 18, 9, 20, 21], #[22, 19, 7, 8, 22, 20, 10, 23], #[8, 1, 1, 1, 24, 8, 8, 1], #[18, 25, 20, 26, 18, 25, 20, 27], #[22, 20, 28, 29, 22, 20, 28, 30], #[31, 21, 23, 8, 31, 32, 33, 11], #[18, 6, 34, 8, 35, 9, 36, 11], #[13, 1, 1, 1, 37, 13, 13, 1], #[22, 38, 7, 8, 39, 40, 10, 11], #[18, 25, 20, 41, 18, 25, 20, 41]],
  #[#[22, 20, 28, 42, 22, 20, 28, 42], #[31, 43, 44, 17, 31, 43, 44, 17], #[45, 15, 46, 17, 35, 15, 46, 17], #[47, 19, 19, 8, 47, 20, 20, 24], #[47, 20, 20, 31, 47, 20, 20, 31], #[31, 21, 24, 8, 31, 32, 31, 21], #[48, 49, 16, 17, 39, 49, 16, 17], #[31, 24, 23, 8, 31, 31, 33, 23], #[31, 24, 24, 8, 31, 31, 31, 24], #[18, 25, 20, 41, 18, 25, 20, 41], #[31, 43, 31, 26, 31, 43, 31, 27], #[31, 43, 31, 50, 31, 43, 31, 41], #[22, 20, 28, 42, 22, 20, 28, 42], #[31, 31, 44, 29, 31, 31, 44, 30], #[31, 31, 44, 51, 31, 31, 44, 42], #[31, 31, 31, 31, 31, 31, 31, 31]],
  #[#[31, 43, 31, 26, 31, 52, 31, 27], #[31, 31, 44, 29, 31, 31, 53, 30], #[47, 19, 34, 8, 54, 20, 36, 23], #[45, 15, 55, 17, 45, 15, 55, 17], #[47, 20, 55, 29, 47, 20, 55, 30], #[47, 38, 34, 8, 54, 40, 36, 11], #[47, 38, 19, 8, 54, 40, 20, 21], #[48, 56, 16, 17, 48, 56, 16, 17], #[47, 56, 20, 26, 47, 56, 20, 27], #[31, 43, 31, 41, 31, 43, 31, 41], #[31, 31, 44, 42, 31, 31, 44, 42], #[31, 52, 31, 41, 31, 52, 31, 41], #[31, 31, 53, 42, 31, 31, 53, 42], #[45, 15, 55, 17, 45, 15, 55, 17], #[47, 20, 55, 42, 47, 20, 55, 42], #[47, 49, 46, 17, 47, 49, 46, 17]],
  #[#[48, 56, 16, 17, 48, 56, 16, 17], #[47, 56, 20, 41, 47, 56, 20, 41], #[31, 43, 31, 41, 31, 43, 31, 41], #[31, 31, 44, 42, 31, 31, 44, 42], #[31, 52, 31, 41, 31, 52, 31, 41], #[31, 31, 53, 42, 31, 31, 53, 42], #[47, 49, 46, 17, 47, 49, 46, 17], #[47, 20, 55, 42, 47, 20, 55, 42], #[47, 56, 20, 41, 47, 56, 20, 41]]]

def q49 : Array Bool := #[true, false, true, true, true, true, false, false, true, false, false, true, true, true, true, false, false, true, true, true, true, false, true, false, true, true, false, true, true, false, true, true, false, false, false, false, false, true, false, false, false, true, true, false, false, true, false, true, true, false, false, false, true, true, false, true, true]

def lit (q : ℕ) := q49[q]?.getD false

def q65 (t x y : Bool) := 4 * t.toNat + 2 * x.toNat + y.toNat

def go (q : ℕ) (t x y : Bool) : ℕ :=
  (((q21[q / 16]?.getD #[])[q % 16]?.getD #[])[q65 t x y]?).getD 0

def q55 (n : ℕ) (b : Bool) : ℕ := 2 * n + b.toNat

def prev (n : ℕ) : ℕ := if n = 0 then 1 else n - 1

lemma q33 (n : ℕ) (b : Bool) : q55 n b / 2 = n := by
  cases b <;> simp [q55] <;> omega

lemma q16 (n : ℕ) (b : Bool) : (q55 n b % 2 == 1) = b := by
  cases b <;> simp [q55] <;> omega

lemma q30 (n : ℕ) (b : Bool) : (q55 n b == 0) = ((n == 0) && !b) := by
  cases b <;> simp [q55]

lemma q32 (n : ℕ) (b : Bool) :
    q55 n b + 1 = q55 (if b then n + 1 else n) (!b) := by
  cases b <;> simp [q55] <;> omega

lemma q31 (n : ℕ) (b : Bool) :
    prev (q55 n b) = q55 (if b || (n == 0) then n else prev n) (!b) := by
  cases n <;> cases b <;> simp [q55, prev] <;> omega

def q43 : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | w + 1, t, x, y => go (q43 w (t / 2) (x / 2) (y / 2)) (t % 2 == 1) (x % 2 == 1) (y % 2 == 1)

lemma q11 (w t x y : ℕ) (bt bx by' : Bool) :
    q43 (w + 1) (q55 t bt) (q55 x bx) (q55 y by') =
      go (q43 w t x y) bt bx by' := by
  simp only [q43, q33, q16]

structure Local where
  c : ℕ
  next : ℕ
  left : ℕ
  right : ℕ
  down : ℕ
  up : ℕ
  zx : Bool
  zy : Bool
  zt : Bool
  deriving DecidableEq, Inhabited

def q39 (w t x y : ℕ) : Local :=
  ⟨q43 (w + 1) t x y, q43 (w + 1) (t + 1) x y,
   q43 (w + 1) t (prev x) y, q43 (w + 1) t (x + 1) y,
   q43 (w + 1) t x (prev y), q43 (w + 1) t x (y + 1), x == 0, y == 0, t == 0⟩

def q46 (g : Local) (t x y : Bool) : Local :=
  ⟨go g.c t x y, go (if t then g.next else g.c) (!t) x y,
   go (if x || g.zx then g.c else g.left) t (!x) y,
   go (if x then g.right else g.c) t (!x) y,
   go (if y || g.zy then g.c else g.down) t x (!y),
   go (if y then g.up else g.c) t x (!y),
   g.zx && !x, g.zy && !y, g.zt && !t⟩

lemma q8 (w t x y : ℕ) (bt bx by' : Bool) :
    q39 (w + 1) (q55 t bt) (q55 x bx) (q55 y by') =
      q46 (q39 w t x y) bt bx by' := by
  simp only [q39, q46, q32, q31, q30, q11]
  cases bt <;> cases bx <;> cases by' <;> by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [hx, hy]

def q34 (r : ℕ) (c l h d u : Bool) : Bool :=
  r.testBit (c.toNat + 2 * (l.toNat + h.toNat + d.toNat + u.toNat))

def q59 (s : Local) : Prop :=
  (s.zt = true → lit s.c = (s.zx && s.zy)) ∧
  lit s.next = q34 694 (lit s.c) (lit s.left) (lit s.right) (lit s.down) (lit s.up)

instance (s : Local) : Decidable (q59 s) := by unfold q59; infer_instance

def q47 : Array (Array Local) := #[
  #[⟨0, 2, 1, 1, 1, 1, true, true, true⟩, ⟨1, 3, 1, 1, 0, 1, true, false, true⟩, ⟨1, 4, 0, 1, 1, 1, false, true, true⟩, ⟨1, 1, 1, 1, 1, 1, false, false, true⟩, ⟨2, 5, 4, 4, 3, 3, true, true, false⟩, ⟨3, 6, 1, 1, 2, 1, true, false, false⟩, ⟨4, 7, 2, 1, 1, 1, false, true, false⟩, ⟨1, 8, 3, 1, 4, 1, false, false, false⟩, ⟨1, 1, 1, 1, 1, 1, true, false, true⟩, ⟨1, 3, 1, 1, 3, 1, true, false, false⟩, ⟨1, 1, 1, 1, 1, 1, true, false, false⟩, ⟨1, 1, 1, 1, 1, 1, false, false, false⟩, ⟨1, 1, 1, 1, 1, 1, false, true, true⟩, ⟨1, 4, 4, 1, 1, 1, false, true, false⟩, ⟨1, 1, 1, 1, 1, 1, false, true, false⟩, ⟨5, 5, 7, 7, 6, 6, true, true, false⟩],
  #[⟨6, 9, 8, 8, 5, 3, true, false, false⟩, ⟨7, 10, 5, 4, 8, 8, false, true, false⟩, ⟨8, 11, 6, 1, 7, 1, false, false, false⟩, ⟨5, 5, 10, 10, 9, 9, true, true, false⟩, ⟨9, 15, 11, 11, 5, 12, true, false, false⟩, ⟨10, 16, 5, 14, 11, 11, false, true, false⟩, ⟨11, 17, 9, 13, 10, 13, false, false, false⟩, ⟨3, 12, 1, 1, 6, 1, true, false, false⟩, ⟨1, 13, 3, 1, 8, 1, false, false, false⟩, ⟨12, 18, 13, 13, 9, 3, true, false, false⟩, ⟨3, 6, 1, 1, 12, 1, true, false, false⟩, ⟨13, 19, 12, 1, 11, 1, false, false, false⟩, ⟨1, 8, 3, 1, 13, 1, false, false, false⟩, ⟨4, 14, 7, 1, 1, 1, false, true, false⟩, ⟨1, 13, 8, 1, 4, 1, false, false, false⟩, ⟨14, 22, 10, 4, 13, 13, false, true, false⟩],
  #[⟨13, 19, 11, 1, 14, 1, false, false, false⟩, ⟨4, 7, 14, 1, 1, 1, false, true, false⟩, ⟨1, 8, 13, 1, 4, 1, false, false, false⟩, ⟨1, 8, 13, 1, 13, 1, false, false, false⟩, ⟨5, 5, 16, 16, 15, 15, true, true, false⟩, ⟨15, 15, 17, 17, 5, 18, true, false, false⟩, ⟨16, 16, 5, 22, 17, 17, false, true, false⟩, ⟨17, 17, 15, 19, 16, 19, false, false, false⟩, ⟨17, 17, 15, 20, 16, 20, false, false, false⟩, ⟨18, 18, 19, 19, 15, 6, true, false, false⟩, ⟨6, 9, 8, 8, 18, 3, true, false, false⟩, ⟨19, 20, 18, 8, 17, 8, false, false, false⟩, ⟨8, 21, 6, 1, 19, 1, false, false, false⟩, ⟨18, 18, 20, 20, 15, 9, true, false, false⟩, ⟨9, 25, 21, 21, 18, 12, true, false, false⟩, ⟨20, 20, 18, 24, 17, 21, false, false, false⟩],
  #[⟨21, 26, 9, 8, 20, 13, false, false, false⟩, ⟨22, 22, 16, 7, 19, 19, false, true, false⟩, ⟨19, 20, 17, 8, 22, 8, false, false, false⟩, ⟨7, 10, 22, 4, 8, 8, false, true, false⟩, ⟨8, 23, 19, 1, 7, 1, false, false, false⟩, ⟨22, 22, 16, 10, 20, 20, false, true, false⟩, ⟨20, 20, 17, 23, 22, 24, false, false, false⟩, ⟨10, 28, 22, 14, 23, 23, false, true, false⟩, ⟨23, 29, 20, 13, 10, 8, false, false, false⟩, ⟨8, 24, 19, 1, 19, 1, false, false, false⟩, ⟨1, 8, 8, 1, 8, 1, false, false, false⟩, ⟨24, 31, 20, 8, 20, 8, false, false, false⟩, ⟨8, 21, 21, 1, 24, 1, false, false, false⟩, ⟨8, 23, 24, 1, 23, 1, false, false, false⟩, ⟨18, 18, 20, 20, 15, 25, true, false, false⟩, ⟨25, 25, 26, 26, 18, 18, true, false, false⟩],
  #[⟨20, 20, 18, 31, 17, 26, false, false, false⟩, ⟨26, 27, 25, 21, 20, 34, false, false, false⟩, ⟨25, 25, 27, 27, 18, 35, true, false, false⟩, ⟨20, 20, 18, 31, 17, 27, false, false, false⟩, ⟨27, 41, 25, 32, 20, 36, false, false, false⟩, ⟨22, 22, 16, 28, 20, 20, false, true, false⟩, ⟨20, 20, 17, 29, 22, 31, false, false, false⟩, ⟨28, 28, 22, 22, 29, 29, false, true, false⟩, ⟨29, 30, 20, 38, 28, 23, false, false, false⟩, ⟨20, 20, 17, 30, 22, 31, false, false, false⟩, ⟨28, 28, 22, 39, 30, 30, false, true, false⟩, ⟨30, 42, 20, 40, 28, 33, false, false, false⟩, ⟨31, 31, 20, 23, 20, 21, false, false, false⟩, ⟨21, 32, 26, 8, 31, 13, false, false, false⟩, ⟨23, 33, 31, 13, 29, 8, false, false, false⟩, ⟨8, 11, 21, 1, 23, 1, false, false, false⟩],
  #[⟨31, 31, 20, 33, 20, 32, false, false, false⟩, ⟨32, 43, 27, 11, 31, 37, false, false, false⟩, ⟨33, 44, 31, 37, 30, 11, false, false, false⟩, ⟨11, 17, 32, 13, 33, 13, false, false, false⟩, ⟨13, 34, 12, 1, 21, 1, false, false, false⟩, ⟨1, 13, 13, 1, 8, 1, false, false, false⟩, ⟨18, 35, 34, 34, 25, 6, true, false, false⟩, ⟨34, 36, 18, 13, 26, 8, false, false, false⟩, ⟨8, 11, 6, 1, 34, 1, false, false, false⟩, ⟨35, 45, 36, 36, 25, 9, true, false, false⟩, ⟨9, 15, 11, 11, 35, 12, true, false, false⟩, ⟨36, 46, 35, 37, 27, 11, false, false, false⟩, ⟨11, 17, 9, 13, 36, 13, false, false, false⟩, ⟨13, 37, 34, 1, 21, 1, false, false, false⟩, ⟨1, 13, 8, 1, 13, 1, false, false, false⟩, ⟨37, 47, 36, 13, 32, 13, false, false, false⟩],
  #[⟨13, 19, 11, 1, 37, 1, false, false, false⟩, ⟨13, 19, 37, 1, 11, 1, false, false, false⟩, ⟨13, 38, 23, 1, 14, 1, false, false, false⟩, ⟨22, 39, 28, 7, 38, 38, false, true, false⟩, ⟨38, 40, 29, 8, 22, 13, false, false, false⟩, ⟨8, 11, 38, 1, 7, 1, false, false, false⟩, ⟨39, 48, 28, 10, 40, 40, false, true, false⟩, ⟨40, 49, 30, 11, 39, 37, false, false, false⟩, ⟨10, 16, 39, 14, 11, 11, false, true, false⟩, ⟨11, 17, 40, 13, 10, 13, false, false, false⟩, ⟨13, 37, 23, 1, 38, 1, false, false, false⟩, ⟨37, 47, 33, 13, 40, 13, false, false, false⟩, ⟨25, 25, 41, 41, 18, 45, true, false, false⟩, ⟨20, 20, 18, 31, 17, 41, false, false, false⟩, ⟨41, 41, 25, 43, 20, 46, false, false, false⟩, ⟨25, 25, 41, 41, 18, 35, true, false, false⟩],
  #[⟨20, 20, 17, 42, 22, 31, false, false, false⟩, ⟨28, 28, 22, 48, 42, 42, false, true, false⟩, ⟨42, 42, 20, 49, 28, 44, false, false, false⟩, ⟨28, 28, 22, 39, 42, 42, false, true, false⟩, ⟨31, 31, 20, 44, 20, 43, false, false, false⟩, ⟨43, 43, 41, 17, 31, 47, false, false, false⟩, ⟨44, 44, 31, 47, 42, 17, false, false, false⟩, ⟨17, 17, 43, 19, 44, 19, false, false, false⟩, ⟨17, 17, 43, 20, 44, 20, false, false, false⟩, ⟨45, 35, 46, 46, 25, 15, true, false, false⟩, ⟨15, 15, 17, 17, 45, 18, true, false, false⟩, ⟨46, 46, 45, 47, 41, 17, false, false, false⟩, ⟨17, 17, 15, 19, 46, 19, false, false, false⟩, ⟨35, 45, 46, 46, 25, 15, true, false, false⟩, ⟨15, 15, 17, 17, 35, 18, true, false, false⟩, ⟨46, 46, 35, 47, 41, 17, false, false, false⟩],
  #[⟨17, 17, 15, 20, 46, 20, false, false, false⟩, ⟨47, 47, 46, 19, 43, 19, false, false, false⟩, ⟨19, 20, 17, 8, 47, 8, false, false, false⟩, ⟨19, 20, 47, 8, 17, 8, false, false, false⟩, ⟨47, 47, 46, 20, 43, 20, false, false, false⟩, ⟨20, 20, 17, 24, 47, 24, false, false, false⟩, ⟨20, 20, 47, 24, 17, 24, false, false, false⟩, ⟨8, 24, 24, 1, 24, 1, false, false, false⟩, ⟨20, 20, 17, 31, 47, 31, false, false, false⟩, ⟨20, 20, 47, 31, 17, 31, false, false, false⟩, ⟨31, 31, 20, 24, 20, 24, false, false, false⟩, ⟨31, 31, 20, 31, 20, 31, false, false, false⟩, ⟨31, 31, 20, 24, 20, 21, false, false, false⟩, ⟨24, 31, 31, 8, 31, 8, false, false, false⟩, ⟨31, 31, 20, 31, 20, 32, false, false, false⟩, ⟨32, 43, 27, 21, 31, 37, false, false, false⟩],
  #[⟨31, 31, 31, 24, 31, 21, false, false, false⟩, ⟨21, 26, 32, 8, 31, 13, false, false, false⟩, ⟨48, 39, 28, 16, 49, 49, false, true, false⟩, ⟨49, 49, 42, 17, 48, 47, false, false, false⟩, ⟨16, 16, 48, 22, 17, 17, false, true, false⟩, ⟨17, 17, 49, 19, 16, 19, false, false, false⟩, ⟨39, 48, 28, 16, 49, 49, false, true, false⟩, ⟨49, 49, 42, 17, 39, 47, false, false, false⟩, ⟨16, 16, 39, 22, 17, 17, false, true, false⟩, ⟨17, 17, 49, 20, 16, 20, false, false, false⟩, ⟨47, 47, 44, 19, 49, 19, false, false, false⟩, ⟨47, 47, 44, 20, 49, 20, false, false, false⟩, ⟨31, 31, 20, 23, 20, 24, false, false, false⟩, ⟨31, 31, 20, 33, 20, 31, false, false, false⟩, ⟨31, 31, 31, 23, 31, 24, false, false, false⟩, ⟨33, 44, 31, 37, 30, 23, false, false, false⟩],
  #[⟨23, 29, 31, 13, 33, 8, false, false, false⟩, ⟨31, 31, 31, 24, 31, 24, false, false, false⟩, ⟨31, 31, 20, 31, 20, 43, false, false, false⟩, ⟨43, 43, 41, 26, 31, 47, false, false, false⟩, ⟨31, 31, 31, 31, 31, 26, false, false, false⟩, ⟨26, 27, 43, 21, 31, 34, false, false, false⟩, ⟨43, 43, 41, 27, 31, 54, false, false, false⟩, ⟨31, 31, 31, 31, 31, 27, false, false, false⟩, ⟨27, 50, 43, 32, 31, 36, false, false, false⟩, ⟨41, 41, 25, 43, 20, 55, false, false, false⟩, ⟨43, 43, 41, 50, 31, 47, false, false, false⟩, ⟨31, 31, 31, 31, 31, 50, false, false, false⟩, ⟨50, 41, 43, 43, 31, 55, false, false, false⟩, ⟨43, 43, 41, 41, 31, 47, false, false, false⟩, ⟨31, 31, 31, 31, 31, 41, false, false, false⟩, ⟨41, 41, 43, 52, 31, 55, false, false, false⟩],
  #[⟨31, 31, 20, 44, 20, 31, false, false, false⟩, ⟨31, 31, 31, 29, 31, 31, false, false, false⟩, ⟨44, 44, 31, 47, 42, 29, false, false, false⟩, ⟨29, 30, 31, 38, 44, 23, false, false, false⟩, ⟨31, 31, 31, 30, 31, 31, false, false, false⟩, ⟨44, 44, 31, 54, 42, 30, false, false, false⟩, ⟨30, 51, 31, 40, 44, 33, false, false, false⟩, ⟨42, 42, 20, 56, 28, 44, false, false, false⟩, ⟨31, 31, 31, 51, 31, 31, false, false, false⟩, ⟨44, 44, 31, 47, 42, 51, false, false, false⟩, ⟨51, 42, 31, 56, 44, 44, false, false, false⟩, ⟨31, 31, 31, 42, 31, 31, false, false, false⟩, ⟨44, 44, 31, 47, 42, 42, false, false, false⟩, ⟨42, 42, 31, 56, 44, 53, false, false, false⟩, ⟨31, 31, 31, 31, 31, 31, false, false, false⟩, ⟨31, 31, 31, 31, 31, 32, false, false, false⟩],
  #[⟨31, 31, 31, 33, 31, 31, false, false, false⟩, ⟨31, 31, 31, 31, 31, 43, false, false, false⟩, ⟨43, 52, 50, 26, 31, 47, false, false, false⟩, ⟨31, 31, 31, 31, 31, 52, false, false, false⟩, ⟨52, 52, 41, 27, 31, 54, false, false, false⟩, ⟨27, 41, 52, 32, 31, 36, false, false, false⟩, ⟨31, 31, 31, 44, 31, 31, false, false, false⟩, ⟨44, 53, 31, 47, 51, 29, false, false, false⟩, ⟨31, 31, 31, 53, 31, 31, false, false, false⟩, ⟨53, 53, 31, 54, 42, 30, false, false, false⟩, ⟨30, 42, 31, 40, 53, 33, false, false, false⟩, ⟨31, 31, 31, 23, 31, 21, false, false, false⟩, ⟨31, 31, 31, 33, 31, 32, false, false, false⟩, ⟨13, 34, 37, 1, 21, 1, false, false, false⟩, ⟨46, 55, 35, 54, 41, 17, false, false, false⟩, ⟨47, 54, 46, 34, 43, 19, false, false, false⟩],
  #[⟨34, 36, 47, 13, 26, 8, false, false, false⟩, ⟨8, 23, 19, 1, 34, 1, false, false, false⟩, ⟨54, 47, 46, 36, 43, 20, false, false, false⟩, ⟨20, 20, 17, 23, 54, 24, false, false, false⟩, ⟨36, 55, 54, 37, 27, 23, false, false, false⟩, ⟨23, 29, 20, 13, 36, 8, false, false, false⟩, ⟨45, 45, 55, 55, 25, 15, true, false, false⟩, ⟨55, 55, 45, 47, 41, 17, false, false, false⟩, ⟨17, 17, 15, 20, 55, 20, false, false, false⟩, ⟨47, 47, 55, 55, 43, 20, false, false, false⟩, ⟨20, 20, 17, 29, 47, 31, false, false, false⟩, ⟨55, 55, 47, 47, 50, 29, false, false, false⟩, ⟨29, 30, 20, 38, 55, 23, false, false, false⟩, ⟨20, 20, 17, 30, 47, 31, false, false, false⟩, ⟨55, 55, 47, 54, 41, 30, false, false, false⟩, ⟨30, 42, 20, 40, 55, 33, false, false, false⟩],
  #[⟨13, 38, 23, 1, 37, 1, false, false, false⟩, ⟨47, 54, 55, 34, 43, 38, false, false, false⟩, ⟨38, 40, 29, 8, 47, 13, false, false, false⟩, ⟨8, 11, 38, 1, 34, 1, false, false, false⟩, ⟨54, 47, 55, 36, 52, 40, false, false, false⟩, ⟨40, 49, 30, 11, 54, 37, false, false, false⟩, ⟨36, 46, 54, 37, 27, 11, false, false, false⟩, ⟨11, 17, 40, 13, 36, 13, false, false, false⟩, ⟨49, 56, 42, 17, 39, 54, false, false, false⟩, ⟨47, 54, 44, 19, 49, 38, false, false, false⟩, ⟨8, 21, 38, 1, 19, 1, false, false, false⟩, ⟨54, 47, 44, 20, 49, 40, false, false, false⟩, ⟨40, 56, 30, 21, 54, 37, false, false, false⟩, ⟨20, 20, 54, 24, 17, 21, false, false, false⟩, ⟨21, 26, 40, 8, 20, 13, false, false, false⟩, ⟨48, 48, 28, 16, 56, 56, false, true, false⟩],
  #[⟨56, 56, 42, 17, 48, 47, false, false, false⟩, ⟨17, 17, 56, 20, 16, 20, false, false, false⟩, ⟨47, 47, 44, 20, 56, 56, false, false, false⟩, ⟨56, 56, 51, 26, 47, 47, false, false, false⟩, ⟨20, 20, 47, 31, 17, 26, false, false, false⟩, ⟨26, 27, 56, 21, 20, 34, false, false, false⟩, ⟨56, 56, 42, 27, 47, 54, false, false, false⟩, ⟨20, 20, 47, 31, 17, 27, false, false, false⟩, ⟨27, 41, 56, 32, 20, 36, false, false, false⟩, ⟨47, 54, 44, 34, 56, 38, false, false, false⟩, ⟨54, 47, 53, 36, 56, 40, false, false, false⟩, ⟨52, 52, 41, 41, 31, 47, false, false, false⟩, ⟨41, 41, 52, 43, 31, 46, false, false, false⟩, ⟨53, 53, 31, 47, 42, 42, false, false, false⟩, ⟨42, 42, 31, 49, 53, 44, false, false, false⟩, ⟨31, 31, 31, 44, 31, 43, false, false, false⟩],
  #[⟨20, 20, 17, 42, 47, 31, false, false, false⟩, ⟨55, 55, 47, 47, 41, 42, false, false, false⟩, ⟨42, 42, 20, 49, 55, 44, false, false, false⟩, ⟨47, 47, 55, 46, 52, 49, false, false, false⟩, ⟨49, 49, 42, 17, 47, 47, false, false, false⟩, ⟨46, 46, 47, 47, 41, 17, false, false, false⟩, ⟨17, 17, 49, 19, 46, 19, false, false, false⟩, ⟨17, 17, 49, 20, 46, 20, false, false, false⟩, ⟨56, 56, 42, 41, 47, 47, false, false, false⟩, ⟨20, 20, 47, 31, 17, 41, false, false, false⟩, ⟨41, 41, 56, 43, 20, 46, false, false, false⟩, ⟨47, 47, 53, 46, 56, 49, false, false, false⟩, ⟨46, 46, 47, 54, 41, 17, false, false, false⟩, ⟨47, 47, 46, 55, 43, 20, false, false, false⟩, ⟨49, 49, 42, 17, 47, 54, false, false, false⟩, ⟨47, 47, 44, 20, 49, 56, false, false, false⟩]]

def q61 : Array (Array (Array ℕ)) := #[
  #[#[0, 1, 2, 3, 4, 5, 6, 7], #[8, 8, 3, 3, 9, 10, 11, 11], #[12, 3, 12, 3, 13, 11, 14, 11], #[3, 3, 3, 3, 11, 11, 11, 11], #[15, 16, 17, 18, 19, 20, 21, 22], #[23, 9, 24, 11, 25, 26, 27, 28], #[29, 30, 13, 11, 31, 32, 33, 34], vv21, #[8, 8, 3, 3, 10, 10, 11, 11], #[10, 10, 11, 11, 9, 10, 11, 11], #[10, 10, 11, 11, 10, 10, 11, 11], #[11, 11, 11, 11, 11, 11, 11, 11], #[12, 3, 12, 3, 14, 11, 14, 11], #[14, 11, 14, 11, 13, 11, 14, 11], #[14, 11, 14, 11, 14, 11, 14, 11], #[36, 37, 38, 39, 36, 37, 38, 40]],
  #[#[41, 42, 43, 44, 45, 46, 47, 48], #[49, 50, 51, 52, 53, 54, 55, 56], vv22, #[36, 37, 38, 40, 36, 37, 38, 40], vv32, vv33, vv23, #[23, 9, 24, 11, 25, 26, 84, 28], #[11, 11, 11, 11, 85, 11, 11, 11], #[86, 42, 87, 88, 89, 90, 91, 92], #[23, 9, 24, 11, 25, 26, 27, 28], #[93, 94, 85, 11, 95, 96, 97, 35], vv21, #[29, 30, 13, 11, 31, 98, 33, 34], #[11, 11, 11, 11, 94, 11, 11, 11], #[99, 100, 51, 101, 102, 103, 104, 105]],
  #[#[106, 94, 85, 11, 107, 96, 97, 35], #[29, 30, 13, 11, 31, 32, 33, 34], vv21, vv21, #[36, 37, 38, 40, 36, 37, 38, 40], vv19, vv20, vv12, vv7, #[121, 122, 123, 124, 125, 126, 127, 128], #[41, 42, 43, 44, 45, 46, 47, 48], #[129, 130, 131, 57, 132, 133, 134, 59], #[57, 58, 58, 11, 59, 60, 135, 58], #[121, 122, 123, 128, 125, 126, 127, 128], vv32, vv24],
  #[#[140, 77, 141, 60, 142, 143, 144, 145], #[146, 147, 148, 149, 150, 151, 152, 153], #[154, 130, 131, 57, 155, 133, 134, 59], #[49, 50, 51, 52, 53, 54, 55, 56], #[57, 58, 58, 11, 59, 135, 61, 58], #[146, 147, 148, 153, 150, 151, 152, 153], vv25, vv33, #[156, 141, 78, 61, 157, 158, 159, 160], #[57, 58, 58, 11, 59, 135, 135, 58], #[11, 11, 11, 11, 58, 11, 11, 11], #[138, 141, 141, 135, 139, 161, 161, 141], #[135, 58, 58, 11, 141, 60, 135, 58], #[135, 58, 58, 11, 141, 135, 61, 58], #[121, 122, 123, 128, 125, 126, 127, 128], vv19],
  #[vv4, #[162, 163, 164, 165, 162, 166, 167, 168], vv30, vv4, #[162, 170, 171, 172, 162, 173, 174, 175], #[146, 147, 148, 153, 150, 151, 152, 153], vv6, vv20, #[176, 177, 178, 179, 176, 180, 181, 182], vv6, vv31, #[176, 184, 185, 186, 176, 187, 188, 189], vv13, #[144, 77, 141, 60, 191, 143, 144, 145], #[158, 141, 78, 61, 192, 158, 159, 160], #[135, 58, 58, 11, 141, 60, 61, 58]],
  #[vv5, #[193, 194, 164, 165, 195, 196, 167, 197], #[198, 177, 199, 179, 200, 180, 201, 202], #[203, 77, 78, 79, 204, 81, 82, 83], #[93, 94, 85, 11, 95, 96, 205, 35], #[11, 11, 11, 11, 85, 11, 11, 11], #[121, 122, 123, 124, 125, 126, 206, 128], #[207, 130, 208, 209, 210, 211, 212, 213], vv22, vv15, vv32, #[217, 218, 219, 220, 217, 221, 222, 223], vv23, #[93, 94, 85, 11, 95, 224, 205, 35], #[11, 11, 11, 11, 94, 11, 11, 11], #[225, 226, 208, 227, 228, 229, 230, 231]],
  #[#[106, 94, 85, 11, 107, 96, 97, 35], #[93, 94, 85, 11, 95, 96, 97, 35], #[106, 94, 85, 11, 107, 224, 97, 35], #[146, 147, 148, 149, 150, 232, 152, 153], #[233, 226, 131, 234, 235, 236, 237, 238], vv22, vv17, #[242, 243, 244, 245, 242, 246, 247, 248], vv33, vv23, #[106, 94, 85, 11, 107, 224, 205, 35], #[249, 226, 208, 227, 250, 229, 230, 231], vv30, vv4, vv26, vv30],
  #[vv6, vv31, vv27, vv31, vv5, vv2, vv3, #[255, 117, 118, 119, 255, 117, 118, 120], #[255, 117, 118, 120, 255, 117, 118, 120], vv15, vv19, vv16, vv12, vv15, vv19, vv16],
  #[vv7, #[259, 260, 261, 262, 259, 260, 261, 263], #[154, 130, 131, 57, 155, 133, 134, 59], #[129, 130, 131, 57, 132, 133, 134, 59], vv8, vv25, vv24, #[135, 58, 58, 11, 141, 135, 135, 58], vv6, vv4, vv13, vv5, vv13, #[161, 141, 141, 135, 190, 161, 161, 141], vv5, #[193, 194, 164, 165, 195, 196, 167, 197]],
  #[vv14, #[144, 77, 141, 60, 191, 143, 144, 145], vv17, vv18, vv20, vv12, vv17, vv18, vv20, vv7, #[267, 260, 261, 262, 267, 260, 261, 263], vv9, vv13, vv5, vv14, #[198, 177, 199, 179, 200, 180, 201, 202]],
  #[#[158, 141, 78, 61, 192, 158, 159, 160], vv14, vv5, vv2, vv1, #[193, 163, 164, 165, 193, 166, 167, 168], vv2, vv1, #[193, 170, 171, 172, 193, 173, 174, 175], vv26, vv2, vv1, vv28, vv2, vv1, vv28],
  #[vv5, vv1, vv3, #[198, 177, 178, 179, 198, 180, 181, 182], vv1, vv3, #[198, 184, 185, 186, 198, 187, 188, 189], vv27, vv1, vv3, vv29, vv1, vv3, vv29, vv1, vv1],
  #[vv1, vv1, vv2, vv1, vv2, #[193, 170, 171, 172, 193, 173, 174, 175], vv1, vv3, vv1, vv3, #[198, 184, 185, 186, 198, 187, 188, 189], vv14, vv1, #[93, 94, 85, 11, 95, 96, 205, 35], vv16, #[259, 260, 261, 262, 259, 260, 268, 263]],
  #[#[207, 130, 208, 209, 210, 211, 212, 213], #[57, 58, 58, 11, 59, 135, 61, 58], vv8, vv25, #[269, 218, 219, 220, 269, 221, 222, 223], #[156, 141, 78, 61, 157, 158, 159, 160], vv15, vv16, vv7, vv8, vv6, vv10, #[176, 177, 178, 179, 176, 180, 181, 182], vv6, vv10, #[176, 184, 185, 186, 176, 187, 188, 189]],
  #[#[106, 94, 85, 11, 107, 224, 97, 35], #[259, 260, 261, 262, 259, 270, 268, 263], #[233, 226, 131, 234, 235, 236, 237, 238], vv22, vv8, #[271, 243, 244, 245, 271, 246, 247, 248], #[269, 218, 219, 220, 269, 221, 222, 223], vv23, vv18, #[267, 260, 261, 262, 267, 270, 261, 263], #[57, 58, 58, 11, 59, 60, 135, 58], vv9, #[271, 243, 244, 245, 271, 246, 247, 248], vv24, #[140, 77, 141, 60, 142, 143, 144, 145], vv17],
  #[vv18, vv7, vv9, vv11, vv4, #[162, 163, 164, 165, 162, 166, 167, 168], vv11, vv4, #[162, 170, 171, 172, 162, 173, 174, 175], #[267, 260, 261, 262, 267, 270, 268, 263], vv9, vv2, vv28, vv3, vv29, vv1],
  #[vv6, vv10, vv27, vv8, vv11, vv10, vv12, vv7, vv11, vv4, vv26, vv9, vv10, vv8, vv11, vv9]]

abbrev q60 := Fin 272

def q51 (i : q60) : Local := ((q47[i.val / 16]?.getD #[])[i.val % 16]?).getD default

def q64 (i : q60) (t x y : Bool) : q60 :=
  ⟨((((q61[i.val / 16]?.getD #[])[i.val % 16]?.getD #[])[q65 t x y]?).getD 0) % 272,
    Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma q20 : ∀ i : q60, q59 (q51 i) ∧
    ∀ t x y : Bool, q51 (q64 i t x y) = q46 (q51 i) t x y := by
  decide +kernel

lemma q36 : q39 0 0 0 0 = q51 0 := by decide

lemma q23 (n : ℕ) : q55 (n / 2) (n % 2 == 1) = n := by
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h | h <;> simp [q55, h] <;> omega

lemma q50 (w t x y : ℕ) (ht : t < 2 ^ w) (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    ∃ i, q39 w t x y = q51 i := by
  induction w generalizing t x y with
  | zero =>
    simp only [pow_zero] at ht hx hy
    obtain rfl : t = 0 := by omega
    obtain rfl : x = 0 := by omega
    obtain rfl : y = 0 := by omega
    exact ⟨0, q36⟩
  | succ w ih =>
    simp only [pow_succ] at ht hx hy
    obtain ⟨i, hi⟩ := ih (t / 2) (x / 2) (y / 2) (by omega) (by omega) (by omega)
    refine ⟨q64 i (t % 2 == 1) (x % 2 == 1) (y % 2 == 1), ?_⟩
    have h := q8 w (t / 2) (x / 2) (y / 2) (t % 2 == 1) (x % 2 == 1) (y % 2 == 1)
    rw [q23, q23, q23, hi, ← (q20 i).2] at h
    exact h

lemma q9 (w t x y : ℕ) (ht : t < 2 ^ w) (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    q43 (w + 1) t x y = q43 w t x y := by
  induction w generalizing t x y with
  | zero =>
    simp only [pow_zero] at ht hx hy
    have : t = 0 := by omega
    have : x = 0 := by omega
    have : y = 0 := by omega
    subst_vars
    decide
  | succ w ih =>
    simp only [pow_succ] at ht hx hy
    change go (q43 (w + 1) (t / 2) (x / 2) (y / 2)) _ _ _ = go (q43 w _ _ _) _ _ _
    rw [ih (t / 2) (x / 2) (y / 2) (by omega) (by omega) (by omega)]

lemma q10 (w u t x y : ℕ) (hu : w ≤ u) (ht : t < 2 ^ w) (hx : x < 2 ^ w)
    (hy : y < 2 ^ w) : q43 u t x y = q43 w t x y := by
  induction u, hu using Nat.le_induction with
  | base => rfl
  | succ u hu ih =>
    have hpow : 2 ^ w ≤ (2 : ℕ) ^ u := Nat.pow_le_pow_right (by decide) hu
    rw [q9 u t x y (by omega) (by omega) (by omega), ih]

def q57 (t x y : ℕ) := lit (q43 (t + x + y + 1) t x y)

lemma q38 (w t x y : ℕ) (ht : t < 2 ^ w) (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    q57 t x y = lit (q43 w t x y) := by
  unfold q57
  by_cases h : w ≤ t + x + y + 1
  · rw [q10 w _ _ _ _ h ht hx hy]
  · have hb := Nat.lt_two_pow_self (n := t + x + y + 1)
    rw [q10 (t + x + y + 1) w _ _ _ (by omega) (by omega) (by omega) (by omega)]

lemma q19 (r t x y : ℕ) (hr : r = 694) :
    (t = 0 → q57 t x y = decide (x = 0 ∧ y = 0)) ∧
    q57 (t + 1) x y = q34 r (q57 t x y) (q57 t (prev x) y) (q57 t (x + 1) y)
      (q57 t x (prev y)) (q57 t x (y + 1)) := by
  let w := t + x + y + 2
  have hw : t + x + y + 2 < 2 ^ w := Nat.lt_two_pow_self
  obtain ⟨i, hi⟩ := q50 w t x y (by omega) (by omega) (by omega)
  have h := (q20 i).1
  rw [← hi] at h
  simp only [q59, q39] at h
  have hpow : t + x + y + 2 < 2 ^ (w + 1) := by rw [pow_succ]; omega
  have hpx : prev x ≤ x + 1 := by unfold prev; split <;> omega
  have hpy : prev y ≤ y + 1 := by unfold prev; split <;> omega
  rw [q38 (w + 1) t x y (by omega) (by omega) (by omega),
    q38 (w + 1) (t + 1) x y (by omega) (by omega) (by omega),
    q38 (w + 1) t (prev x) y (by omega) (by omega) (by omega),
    q38 (w + 1) t (x + 1) y (by omega) (by omega) (by omega),
    q38 (w + 1) t x (prev y) (by omega) (by omega) (by omega),
    q38 (w + 1) t x (y + 1) (by omega) (by omega) (by omega)]
  constructor
  · intro ht
    have h0 := h.1 (by simp [ht])
    cases x <;> cases y <;> simpa using h0
  · subst hr; exact h.2

def q56 (t : ℕ) (x y : ℤ) := q57 t x.natAbs y.natAbs

lemma q26 (x y : ℤ) : q56 0 x y = decide (x = 0 ∧ y = 0) := by
  simpa [q56] using (q19 694 0 x.natAbs y.natAbs (rfl : 694 = 694)).1 rfl

lemma q35 (x : ℤ) :
    ((x - 1).natAbs = prev x.natAbs ∧ (x + 1).natAbs = x.natAbs + 1) ∨
    ((x + 1).natAbs = prev x.natAbs ∧ (x - 1).natAbs = x.natAbs + 1) := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · right
    have a := Int.ofNat_natAbs_of_nonpos (show x ≤ 0 by omega)
    have b := Int.ofNat_natAbs_of_nonpos (show x + 1 ≤ 0 by omega)
    have c := Int.ofNat_natAbs_of_nonpos (show x - 1 ≤ 0 by omega)
    unfold prev; split <;> omega
  · decide
  · left
    have a := Int.natAbs_of_nonneg (show 0 ≤ x by omega)
    have b := Int.natAbs_of_nonneg (show 0 ≤ x + 1 by omega)
    have c := Int.natAbs_of_nonneg (show 0 ≤ x - 1 by omega)
    unfold prev; split <;> omega

lemma q27 (r t : ℕ) (x y : ℤ) (hr : r = 694) :
    q56 (t + 1) x y = q34 r (q56 t x y) (q56 t (x - 1) y) (q56 t (x + 1) y)
      (q56 t x (y - 1)) (q56 t x (y + 1)) := by
  unfold q56
  rw [(q19 r t x.natAbs y.natAbs hr).2]
  unfold q34
  rcases q35 x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases q35 y with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rw [h1, h2, h3, h4] <;> ac_rfl

def q37 (t : ℕ) (f : ℤ → ℤ → Bool) : List (List Bool) :=
  (List.range (2 * t + 1)).map fun (j : ℕ) =>
    (List.range (2 * t + 1)).map fun (i : ℕ) => f ((i : ℤ) - ↑t) ((j : ℤ) - ↑t)

def q22 (r : ℕ) : ℕ → Bool
  | 0 => false
  | t + 1 => applyRule r (q22 r t) (q22 r t) (q22 r t)
      (q22 r t) (q22 r t)

lemma q1 (r : ℕ) (c n s w e : Bool) :
    applyRule r c n s w e = q34 r c w e n s := by
  unfold applyRule q34; congr 1; omega

lemma q48 (r t : ℕ) (hr : r = 694) (x y : ℤ)
    (h : x < -(t : ℤ) ∨ (t : ℤ) < x ∨ y < -(t : ℤ) ∨ (t : ℤ) < y) :
    q56 t x y = q22 r t := by
  induction t generalizing x y with
  | zero => rw [q26]; simp [q22]; omega
  | succ t ih =>
    simp only [Nat.cast_succ] at h
    rw [q27 r t x y hr, ih x y (by omega), ih (x - 1) y (by omega),
      ih (x + 1) y (by omega), ih x (y - 1) (by omega), ih x (y + 1) (by omega)]
    rw [q22]
    exact (q1 r _ _ _ _ _).symm

lemma q6 {α : Type} (n : ℕ) (f : ℕ → α) (i : ℕ) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD, hi]

lemma q2 (t : ℕ) (bg : Bool) (f : ℤ → ℤ → Bool)
    (hout : ∀ u v : ℤ, u < -(t : ℤ) ∨ (t : ℤ) < u ∨ v < -(t : ℤ) ∨ (t : ℤ) < v → f u v = bg)
    (x y : ℤ) :
    getCell t (bg, q37 t f) x y = f x y := by
  unfold getCell
  split_ifs with h
  · rcases h with ⟨hx1, hx2, hy1, hy2⟩
    have hiy : (y + ↑t).toNat < 2 * t + 1 := by omega
    have hix : (x + ↑t).toNat < 2 * t + 1 := by omega
    have hiy_eq : (((y + ↑t).toNat : ℤ) - ↑t) = y := by omega
    have hix_eq : (((x + ↑t).toNat : ℤ) - ↑t) = x := by omega
    unfold q37
    rw [q6 _ _ _ _ hiy, q6 _ _ _ _ hix, hix_eq, hiy_eq]
  · symm; apply hout; omega

lemma q3 {α β γ : Type} (xs : List α) (c : α → β) (f : β → γ) :
    List.map f (List.flatMap (fun a => [c a]) xs) = List.map (fun a => f (c a)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

lemma q53 (r t : ℕ) (hr : r = 694) :
    stageCfg r t = (q22 r t, q37 t (q56 t)) := by
  induction t with
  | zero =>
    simp [stageCfg, q22, q37, q26]
  | succ t ih =>
    rw [stageCfg, ih]
    have hg : getCell t (q22 r t, q37 t (q56 t)) = q56 t := by
      funext x y; exact q2 t (q22 r t) (q56 t) (q48 r t hr) x y
    dsimp only [stepCfg]
    rw [hg]
    refine Prod.ext rfl ?_
    simp only [List.bind_eq_flatMap, List.pure_def, q3, q37]
    apply List.map_congr_left; intro iy _
    apply List.map_congr_left; intro ix _
    rw [q27 r t _ _ hr]
    exact q1 r _ _ _ _ _

lemma q5 (n : ℕ) (g : ℕ → Bool) :
    (((List.range n).map g).count true : ℤ) = ∑ i ∈ Finset.range n, ((g i).toNat : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.count_append, Finset.sum_range_succ]
    simp only [List.map_cons, List.map_nil]
    push_cast
    rw [ih]
    cases g n <;> simp

lemma q12 (n : ℕ) (g : ℕ → ℕ) :
    (Nat.cast (((List.range n).map g).sum) : ℤ) = ∑ i ∈ Finset.range n, (g i : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, Nat.cast_add, ih]
    simp

lemma q14 (t : ℕ) (f : ℤ → ℤ → Bool) :
    (Nat.cast (((q37 t f).map fun row => row.count true).sum) : ℤ) =
      ∑ j ∈ Finset.range (2 * t + 1), ∑ i ∈ Finset.range (2 * t + 1),
        ((f ((i : ℤ) - ↑t) ((j : ℤ) - ↑t)).toNat : ℤ) := by
  unfold q37
  simp only [List.map_map, Function.comp_def]
  rw [q12]
  apply Finset.sum_congr rfl
  intro j _
  exact q5 (2 * t + 1) (fun i => f ((i : ℤ) - ↑t) ((j : ℤ) - ↑t))

lemma q18 (t : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range (2 * t + 1), f (((i : ℤ) - ↑t).natAbs) =
      2 * (∑ i ∈ Finset.range (t + 1), f i) - f 0 := by
  rw [show 2 * t + 1 = (t + 1) + t by omega, Finset.sum_range_add]
  have h₁ : ∑ i ∈ Finset.range (t + 1), f (((i : ℤ) - ↑t).natAbs) =
      ∑ i ∈ Finset.range (t + 1), f i := by
    rw [← Finset.sum_range_reflect f (t + 1)]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_range] at hi
    congr 1
    have := Int.ofNat_natAbs_of_nonpos (show (i : ℤ) - ↑t ≤ 0 by omega)
    omega
  rw [h₁]
  have h₂ : ∑ i ∈ Finset.range t, f ((((t + 1 + i : ℕ) : ℤ) - ↑t).natAbs) =
      ∑ i ∈ Finset.range t, f (i + 1) := by
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    push_cast
    rw [show (t : ℤ) + 1 + i - ↑t = ↑(i + 1 : ℕ) by omega]
    rfl
  rw [h₂]
  have := Finset.sum_range_succ' f t
  omega

def q62 (b : Bool) (n : ℕ) := if b then 2 ^ n else 1

def q63 (b : Bool) (f : Bool → ℤ) := if b then f false + f true else f false

def mix (u v : Bool) (f : ℕ → ℤ) (q : ℕ) :=
  q63 v fun y => q63 u fun x => f (go q true x y)

def q58 (n : ℕ) (u v : Bool) (f : ℕ → ℤ) : ℤ :=
  ∑ j ∈ Finset.range (q62 v n), ∑ i ∈ Finset.range (q62 u n),
    f (q43 n (2 ^ n - 1) i j)

def q52 (q : ℕ) : ℤ := (lit q).toNat

def count (n : ℕ) (u v : Bool) := q58 n u v q52

lemma q54 (k : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range (2 * k), f i =
      ∑ i ∈ Finset.range k, (f (2 * i) + f (2 * i + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    omega

lemma q24 (b : Bool) (n : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range (q62 b (n + 1)), f i =
      ∑ i ∈ Finset.range (q62 b n), q63 b (fun bit => f (q55 i bit)) := by
  cases b
  · simp [q62, q63, q55]
  · simp only [q62, ↓reduceIte, q63, q55, Bool.toNat_false,
      Bool.toNat_true, Nat.add_zero, pow_succ]
    rw [Nat.mul_comm, q54]

lemma q29 (n : ℕ) (u v : Bool) (f : ℕ → ℤ) :
    q58 (n + 1) u v f = q58 n u v (mix u v f) := by
  have ht : 2 ^ (n + 1) - 1 = q55 (2 ^ n - 1) true := by
    have hp : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
    simp [q55, pow_succ]; omega
  unfold q58
  rw [q24 v n]
  apply Finset.sum_congr rfl
  intro j _
  cases v <;> simp only [mix, q63, Bool.false_eq_true, ↓reduceIte, Finset.sum_add_distrib,
    q24 u n, ht, q11]
  all_goals first | rfl | rw [Finset.sum_add_distrib]

lemma q40 : ∀ q : Fin 57, ∀ t x y : Bool, go q.val t x y < 57 := by decide +kernel

lemma q13 (w t x y : ℕ) : q43 w t x y < 57 := by
  induction w generalizing t x y with
  | zero => change 0 < 57; decide
  | succ w ih => exact q40 ⟨_, ih (t / 2) (x / 2) (y / 2)⟩ _ _ _

def q45 (k : ℕ) (u v : Bool) : ℕ → ℤ :=
  match k with
  | 0 => q52
  | k + 1 => mix u v (q45 k u v)

def q44 (k : ℕ) (u v : Bool) : List ℤ :=
  match k with
  | 0 => (List.range 57).map q52
  | k + 1 =>
    let prev := q44 k u v
    (List.range 57).map (fun q => mix u v (fun s => prev.getD s 0) q)

lemma q28 (k : ℕ) (u v : Bool) :
    ∀ q < 57, (q44 k u v).getD q 0 = q45 k u v q := by
  induction k with
  | zero =>
    intro q hq
    exact q6 57 q52 q 0 hq
  | succ k ih =>
    intro q hq
    unfold q44 q45
    dsimp only
    rw [q6 57 _ q 0 hq]
    unfold mix
    congr 1; funext y; congr 1; funext x
    exact ih (go q true x y) (q40 ⟨q, hq⟩ true x y)

lemma q17 (n k : ℕ) (u v : Bool) :
    count (n + k) u v = q58 n u v (q45 k u v) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [show n + (k + 1) = (n + 1) + k by omega, ih, q29]
    rfl

set_option maxHeartbeats 4000000 in
lemma q15 : ∀ u v : Bool,
    let v3 := q44 3 u v
    let v4 := q44 4 u v
    let v5 := q44 5 u v
    let v6 := q44 6 u v
    let v7 := q44 7 u v
    ∀ q : Fin 57, v7.getD q.val 0 = 10 * v6.getD q.val 0 - 35 * v5.getD q.val 0 + 50 * v4.getD q.val 0 - 24 * v3.getD q.val 0 := by
  decide +kernel

lemma q41 (u v : Bool) (q : Fin 57) :
    q45 7 u v q.val = 10 * q45 6 u v q.val - 35 * q45 5 u v q.val + 50 * q45 4 u v q.val - 24 * q45 3 u v q.val := by
  simpa only [q28 _ u v q.val q.isLt] using q15 u v q

lemma count_rec (n : ℕ) (u v : Bool) :
    count (n + 7) u v = 10 * count (n + 6) u v - 35 * count (n + 5) u v + 50 * count (n + 4) u v - 24 * count (n + 3) u v := by
  simp only [q17, q58, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro x _
  exact q41 u v ⟨_, q13 n _ x y⟩

lemma q7 (t : ℕ) (f : ℕ → ℕ → ℤ) :
    ∑ j ∈ Finset.range (2 * t + 1), ∑ i ∈ Finset.range (2 * t + 1),
      f (((i : ℤ) - ↑t).natAbs) (((j : ℤ) - ↑t).natAbs) =
    4 * (∑ j ∈ Finset.range (t + 1), ∑ i ∈ Finset.range (t + 1), f i j) -
      2 * (∑ j ∈ Finset.range (t + 1), f 0 j) - 2 * (∑ i ∈ Finset.range (t + 1), f i 0) + f 0 0 := by
  rw [q18 t (fun y => ∑ i ∈ Finset.range (2 * t + 1), f (((i : ℤ) - ↑t).natAbs) y)]
  have inner (y : ℕ) := q18 t (fun i => f i y)
  simp only [inner]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

lemma q42 (n : ℕ) (u v : Bool) :
    count n u v = ∑ j ∈ Finset.range (q62 v n), ∑ i ∈ Finset.range (q62 u n),
      ((q57 (2 ^ n - 1) i j).toNat : ℤ) := by
  have hpos : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
  unfold count q58 q52
  apply Finset.sum_congr rfl; intro j hj
  apply Finset.sum_congr rfl; intro i hi
  simp only [Finset.mem_range] at hi hj
  have hb (b : Bool) : q62 b n ≤ 2 ^ n := by cases b <;> simp [q62, Nat.one_le_two_pow]
  rw [q38 n _ _ _ (by omega) (lt_of_lt_of_le hi (hb u)) (lt_of_lt_of_le hj (hb v))]

lemma q4 (k : ℕ) (u v : Bool) :
    count k u v = (q44 k u v).getD 0 0 := by
  have h := q17 0 k u v
  rw [Nat.zero_add] at h
  rw [h]
  have su : q62 u 0 = 1 := by cases u <;> rfl
  have sv : q62 v 0 = 1 := by cases v <;> rfl
  unfold q58
  rw [su, sv]
  simp only [Finset.sum_range_one, q43]
  exact (q28 k u v 0 (by decide)).symm

lemma sampled_eq (n r : ℕ) (hr : r = 694) : (countOn r (2 ^ n - 1) : ℤ) =
    4 * count n true true - 2 * count n false true - 2 * count n true false + count n false false := by
  have h : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
  unfold countOn
  rw [q53 r _ hr]
  dsimp only
  rw [q14]
  unfold q56
  rw [q7 (2 ^ n - 1) (fun i j => ((q57 (2 ^ n - 1) i j).toNat : ℤ))]
  simp only [q42, q62, ↓reduceIte, Bool.false_eq_true, Finset.sum_range_one,
    show (2 : ℕ) ^ n - 1 + 1 = 2 ^ n by omega]

lemma sampled_fast (n r : ℕ) (hr : r = 694) : (countOn r (2 ^ n - 1) : ℤ) =
    4 * (q44 n true true).getD 0 0 - 2 * (q44 n false true).getD 0 0 -
      2 * (q44 n true false).getD 0 0 + (q44 n false false).getD 0 0 := by
  rw [sampled_eq n r hr]
  simp only [q4]

end Scale694


section Proof_a272832

lemma a_rec (n : ℕ) :
    (a (n + 7) : ℤ) = 10 * a (n + 6) - 35 * a (n + 5) + 50 * a (n + 4) - 24 * a (n + 3) := by
  simp only [a, Scale694.sampled_eq _ 694 rfl, Scale694.count_rec n]
  ring

lemma q25 (n : ℕ) (h : 6 < n) :
    (a n : ℤ) = 10 * a (n - 1) - 35 * a (n - 2) + 50 * a (n - 3) - 24 * a (n - 4) := by
  simpa only [show n - 7 + 7 = n by omega, show n - 7 + 6 = n - 1 by omega,
    show n - 7 + 5 = n - 2 by omega, show n - 7 + 4 = n - 3 by omega,
    show n - 7 + 3 = n - 4 by omega] using a_rec (n - 7)

lemma a_init :
    (a 0 : ℤ) = 1 ∧ (a 1 : ℤ) = 5 ∧ (a 2 : ℤ) = 21 ∧ (a 3 : ℤ) = 85 ∧
    (a 4 : ℤ) = 377 ∧ (a 5 : ℤ) = 1633 ∧ (a 6 : ℤ) = 6929 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a, Scale694.sampled_fast 0 694 rfl]; decide +kernel
  · rw [a, Scale694.sampled_fast 1 694 rfl]; decide +kernel
  · rw [a, Scale694.sampled_fast 2 694 rfl]; decide +kernel
  · rw [a, Scale694.sampled_fast 3 694 rfl]; decide +kernel
  · rw [a, Scale694.sampled_fast 4 694 rfl]; decide +kernel
  · rw [a, Scale694.sampled_fast 5 694 rfl]; decide +kernel
  · rw [a, Scale694.sampled_fast 6 694 rfl]; decide +kernel

set_option maxHeartbeats 2000000 in
lemma alg_a272832 (F : ℕ → ℤ)
    (hinit : F 0 = 1 ∧ F 1 = 5 ∧ F 2 = 21 ∧ F 3 = 85 ∧ F 4 = 377 ∧ F 5 = 1633 ∧ F 6 = 6929)
    (hrec : ∀ n, F (n + 7) = 10 * F (n + 6) - 35 * F (n + 5) + 50 * F (n + 4) - 24 * F (n + 3)) :
    (∀ n, 2 < n → F n = 2 * 4 ^ n - 16 * 3 ^ (n - 2) + 2 ^ (n - 1) + 1) ∧
    (PowerSeries.mk F * ((1 - X) * (1 - 2 * X) * (1 - 3 * X) * (1 - 4 * X)) =
      1 - 5 * X + 6 * X ^ 2 + 36 * X ^ 4 - 92 * X ^ 5 + 48 * X ^ 6) := by
  have q25 : ∀ n, 6 < n →
      F n = 10 * F (n - 1) - 35 * F (n - 2) + 50 * F (n - 3) - 24 * F (n - 4) := by
    intro n hn
    simpa only [show n - 7 + 7 = n by omega, show n - 7 + 6 = n - 1 by omega,
      show n - 7 + 5 = n - 2 by omega, show n - 7 + 4 = n - 3 by omega,
      show n - 7 + 3 = n - 4 by omega] using hrec (n - 7)
  refine ⟨?_, ?_⟩
  · intro n hn
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h : n < 7
      · rcases hinit with ⟨_, _, _, v3, v4, v5, v6⟩
        interval_cases n <;> norm_num [v3, v4, v5, v6]
      · let k := n - 7
        have hk : n = k + 7 := by dsimp [k]; omega
        have h3 := ih (k + 3) (by omega) (by omega)
        have h4 := ih (k + 4) (by omega) (by omega)
        have h5 := ih (k + 5) (by omega) (by omega)
        have h6 := ih (k + 6) (by omega) (by omega)
        rw [hk, hrec k, h3, h4, h5, h6]
        simp only [show k + 7 - 2 = k + 5 by omega, show k + 6 - 2 = k + 4 by omega,
          show k + 5 - 2 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega,
          show k + 3 - 2 = k + 1 by omega, show k + 7 - 1 = k + 6 by omega,
          show k + 6 - 1 = k + 5 by omega, show k + 5 - 1 = k + 4 by omega,
          show k + 4 - 1 = k + 3 by omega, show k + 3 - 1 = k + 2 by omega, pow_add]
        ring
  · have hd : mk F * ((1 - X) * (1 - 2 * X) * (1 - 3 * X) * (1 - 4 * X)) =
        mk F * X ^ 0 + (-10 : ℤ) • (mk F * X ^ 1) + (35 : ℤ) • (mk F * X ^ 2) +
        (-50 : ℤ) • (mk F * X ^ 3) + (24 : ℤ) • (mk F * X ^ 4) := by
      simp only [zsmul_eq_mul]; push_cast; ring
    have hp : (1 - 5 * X + 6 * X ^ 2 + 36 * X ^ 4 - 92 * X ^ 5 + 48 * X ^ 6 : PowerSeries ℤ) =
        X ^ 0 + (-5 : ℤ) • X ^ 1 + (6 : ℤ) • X ^ 2 + (36 : ℤ) • X ^ 4 +
        (-92 : ℤ) • X ^ 5 + (48 : ℤ) • X ^ 6 := by
      simp only [zsmul_eq_mul]; push_cast; ring
    rw [hd, hp]
    ext n
    simp only [map_add, map_zsmul, coeff_mul_X_pow', coeff_X_pow, coeff_mk]
    by_cases hn : n < 7
    · rcases hinit with ⟨v0, v1, v2, v3, v4, v5, v6⟩
      interval_cases n <;> norm_num [zsmul_eq_mul, v0, v1, v2, v3, v4, v5, v6]
    · have hr := q25 n (by omega)
      simp only [if_pos (show 0 ≤ n by omega), Nat.sub_zero, zsmul_eq_mul,
        if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega),
        if_pos (show 3 ≤ n by omega), if_pos (show 4 ≤ n by omega),
        if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega),
        if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 4 by omega),
        if_neg (show n ≠ 5 by omega), if_neg (show n ≠ 6 by omega)]
      norm_num
      linarith only [hr]

end Proof_a272832

theorem OMA.solution : type_of% @OMA.S_oeis_a272832.main :=
  alg_a272832 (fun n => (a n : ℤ)) a_init a_rec
