import OMAReductions.R_oeis_a323742_R1

/-!
Three consecutive bases, fifteen digits.
Credit: @dywsy21

Write q = b+1 for the middle base. Expand both outer palindromes in powers
of q and subtract the middle one. The two coefficient lists f evaluate to
zero, so their integer carries c satisfy q cᵢ = fᵢ + cᵢ₋₁.

Six rows of weights annihilate f identically in the 24 independent digits.
For q ≥ 9835, the carry equations and digit bounds force each of these
rows and its shift to annihilate c too. One row, read modulo seven, then
puts the leading two digits of the middle palindrome near q/2. The high
carry equations give analogous bounds in the two other bases.

The final test row is a combination of the vanishing rows modulo 2135,
including the two zero terminal carries. Yet its value on c lies strictly
between -4270 and -2135. This is the contradiction. Lattice reduction and
linear optimization guided the choice of weights. All identities and bounds
are verified here using integer arithmetic.
-/

namespace Pal15

def horner (q : ℤ) : List ℤ → ℤ
  | [] => 0
  | d :: ds => d + q * horner q ds

def carries (q : ℤ) : List ℤ → List ℤ
  | [] => []
  | _ :: ds => (-horner q ds) :: carries q ds

def dot : List ℤ → List ℤ → ℤ
  | [], _ => 0
  | w :: ws, ds => w * ds.headD 0 + dot ws ds.tail

def mass : List ℤ → ℤ
  | [] => 0
  | w :: ws => |w| + mass ws

lemma dot_nil (w : List ℤ) : dot w [] = 0 := by
  induction w <;> simp_all [dot]

lemma balance {q a : ℤ} {ds : List ℤ} (h : a + horner q ds = 0) (w : List ℤ) :
    q * dot w (carries q ds) = dot w ds + dot w (a :: carries q ds) := by
  induction w generalizing a ds with
  | nil => simp [dot]
  | cons t ts ih =>
    cases ds with
    | nil =>
      have ha : a = 0 := by simpa [horner] using h
      simp [dot, carries, ha, dot_nil]
    | cons d ds =>
      have hi := ih (a := -horner q ds) (ds := ds) (by ring)
      rw [horner] at h
      simp only [carries, dot, List.headD_cons, List.tail_cons]
      linear_combination hi - t * h

lemma shrink {q x n : ℤ} (hq : 0 < q)
    (hx : |q * x| < q * (n+1)) : |x| ≤ n := by
  rw [abs_mul, abs_of_pos hq] at hx
  have := lt_of_mul_lt_mul_left hx hq.le
  omega

lemma bounded {q a : ℤ} {ds : List ℤ} (hq : 9835 ≤ q)
    (h : a + horner q ds = 0) (ha : |a| ≤ 6500)
    (hf : ∀ d ∈ ds, |d| ≤ 6500*q) :
    ∀ t ∈ carries q ds, |t| ≤ 6500 := by
  induction ds generalizing a with
  | nil => simp [carries]
  | cons d ds ih =>
    rw [horner] at h
    have hd := hf d (by simp)
    have ht : |-horner q ds| ≤ 6500 := by
      apply shrink (q := q) (by omega)
      rw [mul_neg]
      rw [abs_le] at hd ha
      rw [abs_lt]
      omega
    rw [carries, List.forall_mem_cons]
    exact ⟨ht, ih (by ring) ht (fun v hv => hf v (List.mem_cons_of_mem _ hv))⟩

lemma dot_bound {ds : List ℤ} (h : ∀ d ∈ ds, |d| ≤ 6500) (ws : List ℤ) :
    |dot ws ds| ≤ mass ws * 6500 := by
  induction ws generalizing ds with
  | nil => simp [dot, mass]
  | cons w ws ih =>
    have hh : |ds.headD 0| ≤ 6500 := by
      cases ds with
      | nil => simp
      | cons d ds => exact h d (by simp)
    rw [dot, mass, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih (fun t ht => h t (List.mem_of_mem_tail ht))))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)

abbrev Rows := List ℤ × List ℤ

def score (w f : Rows) : ℤ := dot w.1 f.1 + dot w.2 f.2
def shift (w : Rows) : Rows := (w.1.tail, w.2.tail)

structure System (q : ℤ) (f c : Rows) : Prop where
  step : ∀ w, q * score w c = score w f + score (shift w) c
  bound : ∀ w, |score w c| ≤ (mass w.1 + mass w.2) * 6500

lemma systemOf {q : ℤ} {l r : List ℤ} (hq : 9835 ≤ q)
    (hl : horner q l = 0) (hr : horner q r = 0)
    (bl : ∀ d ∈ l, |d| ≤ 6500*q) (br : ∀ d ∈ r, |d| ≤ 6500*q) :
    System q (l,r) (carries q l, carries q r) := by
  have aux : ∀ {d}, horner q d = 0 → ∀ w, q * dot w (carries q d) =
      dot w d + dot w.tail (carries q d) := by
    intro d hd w
    have := balance (a := 0) (by rw [zero_add, hd]) w
    cases w with
    | nil => simp [dot]
    | cons => simpa [dot] using this
  constructor
  · rintro ⟨u,v⟩
    change q * (dot u (carries q l) + dot v (carries q r)) = _
    rw [mul_add, aux hl, aux hr]
    simp only [score, shift]
    ring
  · rintro ⟨u,v⟩
    have hl' := bounded hq (a := 0) (by rw [zero_add, hl]) (by norm_num) bl
    have hr' := bounded hq (a := 0) (by rw [zero_add, hr]) (by norm_num) br
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (dot_bound hl' u) (dot_bound hr' v))

/-- Two more shifts give a uniform absolute error on each tested identity. -/
lemma estimate {q : ℤ} {f c : Rows} (hq : 9835 ≤ q) (hs : System q f c) (w : Rows)
    (hz : score w f = 0)
    (h2 : |score (shift (shift w)) f| ≤ 2000000*q)
    (hw : mass (shift (shift (shift w))).1 + mass (shift (shift (shift w))).2 ≤ 120000) :
    |q * (q * score w c) - score (shift w) f| ≤ 3000000 := by
  rw [hs.step w, hz, zero_add, hs.step, add_sub_cancel_left]
  apply shrink (q := q) (by omega)
  rw [hs.step]
  have h3 := hs.bound (shift (shift (shift w)))
  apply (abs_add_le _ _).trans_lt
  omega

structure Half where
  d0 : ℤ
  d1 : ℤ
  d2 : ℤ
  d3 : ℤ
  d4 : ℤ
  d5 : ℤ
  d6 : ℤ
  d7 : ℤ

def val (t : ℤ) (a : Half) : ℤ :=
  a.d0*(t^14+1) + a.d1*(t^13+t) + a.d2*(t^12+t^2) + a.d3*(t^11+t^3) +
  a.d4*(t^10+t^4) + a.d5*(t^9+t^5) + a.d6*(t^8+t^6) + a.d7*t^7

def Box (q : ℤ) (a : Half) : Prop :=
  0 ≤ a.d0 ∧ a.d0 ≤ q ∧ 0 ≤ a.d1 ∧ a.d1 ≤ q ∧
  0 ≤ a.d2 ∧ a.d2 ≤ q ∧ 0 ≤ a.d3 ∧ a.d3 ≤ q ∧
  0 ≤ a.d4 ∧ a.d4 ≤ q ∧ 0 ≤ a.d5 ∧ a.d5 ≤ q ∧
  0 ≤ a.d6 ∧ a.d6 ≤ q ∧ 0 ≤ a.d7 ∧ a.d7 ≤ q

-- Coefficients in ascending order after translating the outside bases.
def lower (a m : Half) : List ℤ :=
  [2*a.d0 - 2*a.d1 + 2*a.d2 - 2*a.d3 + 2*a.d4 - 2*a.d5 + 2*a.d6 - a.d7 - m.d0,
   -14*a.d0 + 14*a.d1 - 14*a.d2 + 14*a.d3 - 14*a.d4 + 14*a.d5 - 14*a.d6 + 7*a.d7 - m.d1,
   91*a.d0 - 78*a.d1 + 67*a.d2 - 58*a.d3 + 51*a.d4 - 46*a.d5 + 43*a.d6 - 21*a.d7 - m.d2,
   -364*a.d0 + 286*a.d1 - 220*a.d2 + 166*a.d3 - 124*a.d4 + 94*a.d5 - 76*a.d6 + 35*a.d7 - m.d3,
   1001*a.d0 - 715*a.d1 + 495*a.d2 - 330*a.d3 + 211*a.d4 - 131*a.d5 + 85*a.d6 - 35*a.d7 - m.d4,
   -2002*a.d0 + 1287*a.d1 - 792*a.d2 + 462*a.d3 - 252*a.d4 + 127*a.d5 - 62*a.d6 + 21*a.d7 - m.d5,
   3003*a.d0 - 1716*a.d1 + 924*a.d2 - 462*a.d3 + 210*a.d4 - 84*a.d5 + 29*a.d6 - 7*a.d7 - m.d6,
   -3432*a.d0 + 1716*a.d1 - 792*a.d2 + 330*a.d3 - 120*a.d4 + 36*a.d5 - 8*a.d6 + a.d7 - m.d7,
   3003*a.d0 - 1287*a.d1 + 495*a.d2 - 165*a.d3 + 45*a.d4 - 9*a.d5 + a.d6 - m.d6,
   -2002*a.d0 + 715*a.d1 - 220*a.d2 + 55*a.d3 - 10*a.d4 + a.d5 - m.d5,
   1001*a.d0 - 286*a.d1 + 66*a.d2 - 11*a.d3 + a.d4 - m.d4,
   -364*a.d0 + 78*a.d1 - 12*a.d2 + a.d3 - m.d3,
   91*a.d0 - 13*a.d1 + a.d2 - m.d2,
   -14*a.d0 + a.d1 - m.d1,
   a.d0 - m.d0]

set_option maxHeartbeats 1500000 in
lemma lower_eval (q : ℤ) (a m : Half) :
    horner q (lower a m) = val (q-1) a - val q m := by
  simp only [lower, horner, val]
  ring

set_option maxHeartbeats 1500000 in
lemma lower_bound {a m : Half} {q : ℤ} (ha : Box q a) (hm : Box q m) :
    ∀ d ∈ lower a m, |d| ≤ 6500*q := by
  unfold Box at ha hm
  simp only [lower, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
    and_true, abs_le]
  omega

def upper (a m : Half) : List ℤ :=
  [-m.d0 + 2*a.d0 + 2*a.d1 + 2*a.d2 + 2*a.d3 + 2*a.d4 + 2*a.d5 + 2*a.d6 + a.d7,
   -m.d1 + 14*a.d0 + 14*a.d1 + 14*a.d2 + 14*a.d3 + 14*a.d4 + 14*a.d5 + 14*a.d6 + 7*a.d7,
   -m.d2 + 91*a.d0 + 78*a.d1 + 67*a.d2 + 58*a.d3 + 51*a.d4 + 46*a.d5 + 43*a.d6 + 21*a.d7,
   -m.d3 + 364*a.d0 + 286*a.d1 + 220*a.d2 + 166*a.d3 + 124*a.d4 + 94*a.d5 + 76*a.d6 + 35*a.d7,
   -m.d4 + 1001*a.d0 + 715*a.d1 + 495*a.d2 + 330*a.d3 + 211*a.d4 + 131*a.d5 + 85*a.d6 + 35*a.d7,
   -m.d5 + 2002*a.d0 + 1287*a.d1 + 792*a.d2 + 462*a.d3 + 252*a.d4 + 127*a.d5 + 62*a.d6 + 21*a.d7,
   -m.d6 + 3003*a.d0 + 1716*a.d1 + 924*a.d2 + 462*a.d3 + 210*a.d4 + 84*a.d5 + 29*a.d6 + 7*a.d7,
   -m.d7 + 3432*a.d0 + 1716*a.d1 + 792*a.d2 + 330*a.d3 + 120*a.d4 + 36*a.d5 + 8*a.d6 + a.d7,
   -m.d6 + 3003*a.d0 + 1287*a.d1 + 495*a.d2 + 165*a.d3 + 45*a.d4 + 9*a.d5 + a.d6,
   -m.d5 + 2002*a.d0 + 715*a.d1 + 220*a.d2 + 55*a.d3 + 10*a.d4 + a.d5,
   -m.d4 + 1001*a.d0 + 286*a.d1 + 66*a.d2 + 11*a.d3 + a.d4,
   -m.d3 + 364*a.d0 + 78*a.d1 + 12*a.d2 + a.d3,
   -m.d2 + 91*a.d0 + 13*a.d1 + a.d2,
   14*a.d0 + a.d1 - m.d1,
   a.d0 - m.d0]

set_option maxHeartbeats 1500000 in
lemma upper_eval (q : ℤ) (a m : Half) :
    horner q (upper a m) = val (q+1) a - val q m := by
  simp only [upper, horner, val]
  ring

set_option maxHeartbeats 1500000 in
lemma upper_bound {a m : Half} {q : ℤ} (ha : Box q a) (hm : Box q m) :
    ∀ d ∈ upper a m, |d| ≤ 6500*q := by
  unfold Box at ha hm
  simp only [upper, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
    and_true, abs_le]
  omega

def diffs (a m b : Half) : Rows := (lower a m, upper b m)

-- The entries act on the lower and upper difference, respectively.
-- Trailing zeros are omitted. The first six rows annihilate the digits.
def leftA : Rows :=
  ([0, 1, 1, 3, 5, 5, 3, 0, -3, -5, -5, -3, -1, -1],
   [])

def leftB : Rows :=
  ([0, -5, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 5],
   [])

def rightA : Rows :=
  ([],
   [0, 1, -1, 3, -5, 5, -3, 0, 3, -5, 5, -3, 1, -1])

def rightB : Rows :=
  ([],
   [0, -5, 5, -4, 3, -2, 1, 0, -1, 2, -3, 4, -5, 5])

def cross : Rows :=
  ([2730, 343, 195, 326, 320, 245, 133, 0, -134, -245, -309, -326, -343, -343],
   [-2730, 343, -195, 326, -320, 245, -133, 0, 134, -245, 309, -326, 343, -343])

def center : Rows :=
  ([0, 618, 1554, 2352, 2660, 2317, 1372, 35, -1372, -2415, -2660, -2107, -1554, -1554],
   [0, -618, 1554, -2352, 2660, -2317, 1372, -35, -1372, 2415, -2660, 2107, -1554, 1554])

def testRow : Rows :=
  ([478236, 349715, 233625, 131027, 55577, 14022, -185, -299, 140, -13055, -55405, -132655, -235027, -342831, -452372],
   [811293, -490864, 273050, -134122, 53685, -14238, 709, 171, -760, 13392, -53837, 135719, -271561, 484018, -837151])

def quotientRow : Rows :=
  ([240, 19, -41, 39, 20, -18, -15, 6, 15, 9, -1, -8, -19, -65],
   [389, -37, 30, -20, -28, 18, 16, -22, 1, 18, -15, -6, 12, 67])

lemma vanishes {q n z : ℤ} (hq : 9835 ≤ q) (he : |q * (q * n) - z| ≤ 3000000)
    (hz : |z| ≤ 9000*q) : n = 0 := by
  rw [abs_le] at he hz
  have hn : |q*n| ≤ 9500 := by
    apply shrink (q := q) (by omega)
    rw [abs_lt]
    omega
  have h := Int.eq_zero_of_abs_lt_dvd (dvd_mul_right q n) (by omega)
  exact (mul_eq_zero.mp h).resolve_left (by omega)

def Killed (w c : Rows) : Prop := score w c = 0 ∧ score (shift w) c = 0

/- Test a basis of identities. We bound the first two shifts independently,
then use the carry equations to show that each tested carry sum vanishes. -/
set_option maxHeartbeats 6000000 in
lemma zero_row {q : ℤ} {a m b : Half} {c : Rows} (hq : 9835 ≤ q)
    (ha : Box q a) (hm : Box q m) (hb : Box q b) (hs : System q (diffs a m b) c)
    {w : Rows} (hw : w = leftA ∨ w = leftB ∨ w = rightA ∨ w = rightB ∨ w = cross ∨ w = center) :
    Killed w c := by
  have hz : score w (diffs a m b) = 0 := by
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [score, leftA, leftB, rightA, rightB, cross, center, diffs, lower,
        upper, dot, List.headD_cons, List.tail_cons] <;> omega
  unfold Box at ha hm hb
  have h1 : |score (shift w) (diffs a m b)| ≤ 9000*q := by
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [score, shift, leftA, leftB, rightA, rightB, cross, center, diffs, lower,
        upper, dot, List.headD_cons, List.tail_cons, List.tail_nil, abs_le] <;> omega
  have h2 : |score (shift (shift w)) (diffs a m b)| ≤ 2000000*q := by
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [score, shift, leftA, leftB, rightA, rightB, cross, center, diffs, lower,
        upper, dot, List.headD_cons, List.tail_cons, List.tail_nil, abs_le] <;> omega
  have h := vanishes hq (estimate hq hs w hz h2 (by
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) h1
  have hl := hs.step w
  rw [hz, h, mul_zero, zero_add] at hl
  exact ⟨h, hl.symm⟩

-- Modulo seven the center row retains just the two carries of index one.
lemma mod_seven {c : Rows} (h : score center c = 0) :
    7 ∣ c.2.tail.headD 0 - c.1.tail.headD 0 := by
  simp only [score, center, dot] at h
  omega

lemma scale_between {q x l u : ℤ} (hq : 0 < q)
    (h : l*q ≤ q*x ∧ q*x ≤ u*q) : l ≤ x ∧ x ≤ u := by
  rw [mul_comm l, mul_comm u] at h
  exact ⟨Int.le_of_mul_le_mul_left h.1 hq, Int.le_of_mul_le_mul_left h.2 hq⟩

lemma middle_arith {q x y l r s t : ℤ} (hq : 9835 ≤ q) (hx : 0 < x) (hx' : x+2 ≤ q)
    (hy : 0 ≤ y ∧ y ≤ q) (hl : -8 ≤ l ∧ l ≤ 8) (hr : -1 ≤ r ∧ r ≤ 15)
    (h7 : 7 ∣ t-s) (h1 : q * (t-s-7*(r+l)) = 14*x + r-l)
    (h2 : q * (t-7*r) = 7*x+r-y) :
    |2*x-q| ≤ 4 ∧ |2*y-q| ≤ 60 := by
  have h₁ : 0 < t-s-7*(r+l) :=
    pos_of_mul_pos_right (show 0 < q*(t-s-7*(r+l)) by omega) (by omega)
  have h₂ : t-s-7*(r+l) < 14 :=
    lt_of_mul_lt_mul_left (show q*(t-s-7*(r+l)) < q*14 by omega) (by omega)
  have h : t-s-7*(r+l) = 7 := by omega
  rw [h] at h1
  have ht₁ : 2 < t-7*r :=
    lt_of_mul_lt_mul_left (show q*2 < q*(t-7*r) by omega) (by omega)
  have ht₂ : t-7*r < 4 :=
    lt_of_mul_lt_mul_left (show q*(t-7*r) < q*4 by omega) (by omega)
  rw [show t-7*r = 3 by omega] at h2
  rw [abs_le, abs_le]
  omega

set_option maxHeartbeats 800000 in
lemma middle {q : ℤ} {a m b : Half} {c : Rows} (hq : 9835 ≤ q)
    (ha : Box q a) (hm : Box q m) (hb : Box q b) (hs : System q (diffs a m b) c)
    (hx : 0 < m.d0) (hx' : m.d0+2 ≤ q) (hz : score center c = 0) :
    |2*m.d0-q| ≤ 4 ∧ |2*m.d1-q| ≤ 60 := by
  have hl := hs.step ([1], [])
  have hr := hs.step ([], [1])
  have hl' := hs.step ([0,1], [])
  have hr' := hs.step ([], [0,1])
  simp only [score, shift, diffs, lower, upper, dot, List.headD_cons, List.tail_cons,
    List.tail_nil, zero_mul, one_mul, add_zero, zero_add] at hl hr hl' hr'
  unfold Box at ha hm hb
  apply middle_arith (l := c.1.headD 0) (r := c.2.headD 0) hq hx hx'
    (by omega) (scale_between (q := q) (by omega) (by omega))
    (scale_between (q := q) (by omega) (by omega)) (mod_seven hz)
  · linear_combination hr' - hl' - 7*hr - 7*hl
  · linear_combination hr' - 7*hr

def Near (q : ℤ) (a : Half) : Prop := |2*a.d0-q| ≤ 40 ∧ |2*a.d1-q| ≤ 800

-- The last three coefficients of each difference determine the leading
-- carry up to a very short interval. Its integrality then fixes it to ±7.
lemma outer_arith {q t u v z : ℤ} {a m : Half} (hq : 9835 ≤ q) (ha : Box q a)
    (hm : |2*m.d0-q| ≤ 4 ∧ |2*m.d1-q| ≤ 60)
    (ht : |t| ≤ 6500) (hz : |z| ≤ 106*q)
    (h12 : q*u = z+t)
    (h13 : q*v = -14*a.d0+a.d1-m.d1+u ∨ q*v = 14*a.d0+a.d1-m.d1+u)
    (h14 : a.d0-m.d0+v = 0) : Near q a := by
  unfold Box at ha
  simp only [abs_le] at ht hz hm
  have hu : |u| ≤ 106 := by
    apply shrink (q := q) (by omega)
    rw [abs_lt]
    omega
  rw [abs_le] at hu
  have hv : |v| ≤ 16 := by
    apply shrink (q := q) (by omega)
    rw [abs_lt]
    omega
  rw [abs_le] at hv
  simp only [Near, abs_le]
  rcases h13 with h | h
  · have h₁ : -8 < v := lt_of_mul_lt_mul_left (show q*(-8) < q*v by omega) (by omega)
    have h₂ : v < -6 := lt_of_mul_lt_mul_left (show q*v < q*(-6) by omega) (by omega)
    rw [show v = -7 by omega] at h
    omega
  · have h₁ : 6 < v := lt_of_mul_lt_mul_left (show q*6 < q*v by omega) (by omega)
    have h₂ : v < 8 := lt_of_mul_lt_mul_left (show q*v < q*8 by omega) (by omega)
    rw [show v = 7 by omega] at h
    omega

def p11 : List ℤ := [0,0,0,0,0,0,0,0,0,0,0,1]
def p12 : List ℤ := 0 :: p11
def p13 : List ℤ := 0 :: p12
def p14 : List ℤ := 0 :: p13

set_option maxHeartbeats 1250000 in
lemma outside {q : ℤ} {a m b : Half} {c : Rows} (hq : 9835 ≤ q)
    (ha : Box q a) (hm : Box q m) (hb : Box q b) (hs : System q (diffs a m b) c)
    (h : |2*m.d0-q| ≤ 4 ∧ |2*m.d1-q| ≤ 60)
    (hl : score (p14, []) c = 0) (hr : score ([], p14) c = 0) :
    Near q a ∧ Near q b := by
  have hla := hs.step (p14, [])
  have hra := hs.step ([], p14)
  rw [hl, mul_zero] at hla
  rw [hr, mul_zero] at hra
  have hlb := hs.step (p13, [])
  have hrb := hs.step ([], p13)
  have hlc := hs.step (p12, [])
  have hrc := hs.step ([], p12)
  have hld := hs.bound (p11, [])
  have hrd := hs.bound ([], p11)
  change |score (p11, []) c| ≤ 6500 at hld
  change |score ([], p11) c| ≤ 6500 at hrd
  simp only [score, shift, diffs, lower, upper, p14, p13, p12, p11, dot, List.tail_cons,
    List.headD_cons, List.tail_nil, zero_mul, one_mul, add_zero, zero_add]
    at hla hra hlb hrb hlc hrc hld hrd
  constructor
  · refine outer_arith hq ha h hld ?_ hlc (Or.inl hlb) hla.symm
    unfold Box at ha hm
    rw [abs_le]
    omega
  · refine outer_arith hq hb h hrd ?_ hrc (Or.inr hrb) hra.symm
    unfold Box at hb hm
    rw [abs_le]
    omega


-- The congruence certificate. Subtracting 2135 times the quotient row
-- from the test row gives a combination of the six rows, their shifts,
-- and the two terminal carries. Every term in this combination vanishes.
set_option maxHeartbeats 3000000 in
lemma congruence {c : Rows}
    (ha : Killed leftA c) (hb : Killed leftB c) (hc : Killed rightA c)
    (hd : Killed rightB c) (he : Killed cross c) (hf : Killed center c)
    (hl : score (p14, []) c = 0) (hr : score ([], p14) c = 0) :
    score testRow c = 2135 * score quotientRow c := by
  have ident : score testRow c = 2135 * score quotientRow c
      + 185320 * score leftA c
      - 154985 * score leftB c
      - 174640 * score rightA c
      + 209612 * score rightB c
      + 183 * score cross c
      - 527 * score center c
      - 273208 * score (shift leftA) c
      + 296804 * score (shift leftB) c
      + 165869 * score (shift rightA) c
      + 43363 * score (shift rightB) c
      + 2558 * score (shift cross) c
      + 560 * score (shift center) c
      - 452372 * score (p14, []) c
      - 837151 * score ([], p14) c := by
    simp only [score, shift, testRow, quotientRow, leftA, leftB, rightA, rightB, cross, center,
      p14, p13, p12, p11, dot, List.tail_cons, List.tail_nil]
    omega
  rw [ident, ha.1, hb.1, hc.1, hd.1, he.1, hf.1, ha.2, hb.2, hc.2, hd.2, he.2, hf.2, hl, hr]
  ring

-- With the first two digits in the short intervals above, the test row
-- distinguishes two adjacent multiples of 2135, even after carrying.
set_option maxHeartbeats 5000000 in
lemma test_bounds {q : ℤ} {a m b : Half} (hq : 9835 ≤ q)
    (ha : Box q a) (hm : Box q m) (hb : Box q b)
    (na : Near q a) (nm : Near q m) (nb : Near q b) :
    let f := diffs a m b
    (-4030*q ≤ score testRow f ∧ score testRow f ≤ -2190*q) ∧
    (-1430000*q ≤ score (shift testRow) f ∧ score (shift testRow) f ≤ 10000*q) ∧
    |score (shift (shift testRow)) f| ≤ 33000000*q := by
  dsimp only
  have ha' := ha.2.2.2.2
  have hm' := hm.2.2.2.2
  have hb' := hb.2.2.2.2
  simp only [Near, abs_le] at na nm nb
  refine ⟨?_, ?_, ?_⟩
  · simp only [score, testRow, diffs, lower, upper, dot, List.headD_cons, List.tail_cons]
    ring_nf
    constructor <;> linarith only [hq, ha', hm', hb', na, nm, nb]
  · simp only [score, shift, testRow, diffs, lower, upper, dot, List.headD_cons, List.tail_cons]
    ring_nf
    constructor <;> linarith only [hq, ha', hm', hb', na, nm, nb]
  · clear na nm nb ha' hm' hb'
    unfold Box at ha hm hb
    simp only [score, shift, testRow, diffs, lower, upper, dot, List.headD_cons, List.tail_cons,
      abs_le]
    omega

lemma interval {q : ℤ} {f c : Rows} (hq : 9835 ≤ q) (hs : System q f c)
    (h0 : -4030*q ≤ score testRow f ∧ score testRow f ≤ -2190*q)
    (h1 : -1430000*q ≤ score (shift testRow) f ∧ score (shift testRow) f ≤ 10000*q)
    (h2 : |score (shift (shift testRow)) f| ≤ 33000000*q) :
    -4270 < score testRow c ∧ score testRow c < -2135 := by
  have h3 : |score (shift (shift (shift testRow))) c| ≤ 3500000 * 6500 := by
    refine (hs.bound _).trans ?_
    decide
  have b2 : |score (shift (shift testRow)) c| ≤ 36000000 := by
    apply shrink (q := q) (by omega)
    rw [hs.step]
    apply (abs_add_le _ _).trans_lt
    omega
  rw [abs_le] at b2
  have b1 : -1440000 ≤ score (shift testRow) c ∧ score (shift testRow) c ≤ 20000 := by
    apply scale_between (q := q) (by omega)
    rw [hs.step]
    omega
  have h := hs.step testRow
  constructor
  · apply lt_of_mul_lt_mul_left (a := q) _ (by omega)
    omega
  · apply lt_of_mul_lt_mul_left (a := q) _ (by omega)
    omega

set_option maxHeartbeats 800000 in
lemma exclusion {q : ℤ} {a m b : Half} (hq : 9835 ≤ q)
    (ha : Box q a) (hm : Box q m) (hb : Box q b) (hx : 0 < m.d0) (hx' : m.d0+2 ≤ q)
    (hl : val (q-1) a = val q m) (hr : val (q+1) b = val q m) : False := by
  let c : Rows := (carries q (lower a m), carries q (upper b m))
  have hs : System q (diffs a m b) c :=
    systemOf hq (by rw [lower_eval, hl, sub_self]) (by rw [upper_eval, hr, sub_self])
      (lower_bound ha hm) (upper_bound hb hm)
  have hl0 : score (p14, []) c = 0 := by
    simp only [score, p14, p13, p12, p11, dot, zero_mul, zero_add, one_mul, add_zero]
    rfl
  have hr0 : score ([], p14) c = 0 := by
    simp only [score, p14, p13, p12, p11, dot, zero_mul, zero_add, one_mul, add_zero]
    rfl
  have hcenter : Killed center c := zero_row hq ha hm hb hs (by tauto)
  have hn := middle hq ha hm hb hs hx hx' hcenter.1
  obtain ⟨na,nb⟩ := outside hq ha hm hb hs hn hl0 hr0
  obtain ⟨h0,h1,h2⟩ := test_bounds hq ha hm hb na ⟨by omega, by omega⟩ nb
  have hi := interval hq hs h0 h1 h2
  have hc := congruence (c := c)
    (zero_row hq ha hm hb hs (by tauto)) (zero_row hq ha hm hb hs (by tauto))
    (zero_row hq ha hm hb hs (by tauto)) (zero_row hq ha hm hb hs (by tauto))
    (zero_row hq ha hm hb hs (by tauto)) hcenter hl0 hr0
  rw [hc] at hi
  omega

-- A reversed leading pair and the eleven palindromic inner digits give
-- precisely the integer polynomial used above.
lemma pair_bound {q x y : ℕ} (hx : x < q) (hy : y < q) : x + q*y < q^2 := by
  have h := Nat.mul_le_mul_left q (show y+1 ≤ q from hy)
  rw [Nat.mul_add, Nat.mul_one] at h
  rw [sq]
  omega

lemma ends {q x y a b : ℕ} (hx : x < q) (hy : y < q) (ha : a < q) (hb : b < q)
    (he : x + q*y ≡ (b+q*a)/q + q*((b+q*a)%q) [MOD q^2]) : x = a ∧ y = b := by
  have hq : 0 < q := by omega
  rw [Nat.add_mul_div_left _ _ hq, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hb,
    Nat.mod_eq_of_lt hb, zero_add] at he
  have e := he.eq_of_lt_of_lt (pair_bound hx hy) (pair_bound ha hb)
  have h := congrArg (· % q) e
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt ha] at h
  exact ⟨h, Nat.eq_of_mul_eq_mul_left hq (by omega)⟩

set_option maxHeartbeats 1600000 in
lemma recover {q Q N : ℕ} (hq : 2 ≤ q) (hQ : q ≤ Q+1)
    (lo : q^14 ≤ N) (hi : N < q^15)
    (hs : N ≡ (N/q^13)/q + q*((N/q^13)%q) [MOD q^2])
    (hp : (((q.digits N).drop 2).take 11).reverse = ((q.digits N).drop 2).take 11) :
    ∃ a, Box Q a ∧ a.d0 = (N/q^14 : ℕ) ∧ val q a = (N : ℤ) := by
  have hl : (q.digits N).length = 15 := by
    have l := (Nat.lt_digits_length_iff (by omega : 1 < q) N).mpr lo
    have u := (Nat.digits_length_le_iff (by omega : 1 < q) N).mpr hi
    omega
  have shape : ∃ a b c d e f g h i j k l m n o, q.digits N = [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o] := by
    match hd : q.digits N, hl with
    | [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o], _ => exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,rfl⟩
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,hd⟩ := shape
  have bounds : ∀ u ∈ [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o], u < q := by
    rw [← hd]
    exact fun _ hu => Nat.digits_lt_base hq hu
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true] at bounds
  have ht : N/q^13 = n+q*o := by
    rw [Nat.self_div_pow_eq_ofDigits_drop 13 N hq, hd]
    change Nat.ofDigits q [n,o] = _
    simp [Nat.ofDigits_cons]
  have hb : N%q^2 = a+q*b := by
    rw [Nat.self_mod_pow_eq_ofDigits_take 2 N hq, hd]
    change Nat.ofDigits q [a,b] = _
    simp [Nat.ofDigits_cons]
  have he := (Nat.mod_modEq N (q^2)).trans hs
  rw [ht,hb] at he
  obtain ⟨hao,hbn⟩ := ends (by omega) (by omega) (by omega) (by omega) he
  subst o n
  rw [hd] at hp
  change [m,l,k,j,i,h,g,f,e,d,c] = [c,d,e,f,g,h,i,j,k,l,m] at hp
  simp only [List.cons.injEq] at hp
  obtain ⟨hmc,hld,hke,hjf,hig,_⟩ := hp
  subst m l k j i
  refine ⟨⟨a,b,c,d,e,f,g,h⟩, ?_, ?_, ?_⟩
  · simp only [Box]
    omega
  · rw [Nat.self_div_pow_eq_ofDigits_drop 14 N hq, hd]
    change (a : ℤ) = ↑(Nat.ofDigits q [a])
    simp
  · have eq := Nat.ofDigits_digits q N
    rw [hd] at eq
    rw [← eq]
    simp only [val, Nat.ofDigits_cons, Nat.ofDigits_nil, Nat.cast_add, Nat.cast_mul, Nat.cast_zero]
    ring

lemma finish {N b : ℕ} (hb : 9834 ≤ b)
    (hN : (b+2)^14 ≤ N ∧ N < b^15)
    (ra : N ≡ (N/b^13)/b + b*((N/b^13)%b) [MOD b^2])
    (rm : N ≡ (N/(b+1)^13)/(b+1) + (b+1)*((N/(b+1)^13)%(b+1)) [MOD (b+1)^2])
    (rc : N ≡ (N/(b+2)^13)/(b+2) + (b+2)*((N/(b+2)^13)%(b+2)) [MOD (b+2)^2])
    (hp : ∀ i < 3, let l := (((b+i).digits N).drop 2).take 11
                   l.reverse = l) : False := by
  have lo : ∀ q : ℕ, q ≤ b+2 → q^14 ≤ N :=
    fun _ h => (Nat.pow_le_pow_left h 14).trans hN.1
  have hi : ∀ q : ℕ, b ≤ q → N < q^15 :=
    fun _ h => hN.2.trans_le (Nat.pow_le_pow_left h 15)
  obtain ⟨a, ha, _, va⟩ := recover (Q := b+1) (q := b) (by omega) (by omega)
    (lo _ (by omega)) (hi _ (by omega)) ra (hp 0 (by decide))
  obtain ⟨m, hm, hd, vm⟩ := recover (Q := b+1) (q := b+1) (by omega) (by omega)
    (lo _ (by omega)) (hi _ (by omega)) rm (hp 1 (by decide))
  obtain ⟨c, hc, _, vc⟩ := recover (Q := b+1) (q := b+2) (by omega) (by omega)
    (lo _ (by omega)) (hi _ (by omega)) rc (hp 2 (by decide))
  have pos : 0 < (b+1)^14 := by positivity
  have hx := (Nat.le_div_iff_mul_le pos).mpr (show 1*(b+1)^14 ≤ N by
    rw [one_mul]
    exact lo _ (by omega))
  have hx' : N/(b+1)^14 < b := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    have h := hN.2
    rw [show b^15 = b*b^14 by ring] at h
    exact h.trans_le (Nat.mul_le_mul_left b (Nat.pow_le_pow_left (by omega) 14))
  refine exclusion (q := ↑(b+1 : ℕ)) (by omega) ha hm hc (by omega) (by omega) ?_ ?_
  · rw [show ((b+1 : ℕ) : ℤ)-1 = (b : ℤ) by omega, va, vm]
  · rw [show ((b+1 : ℕ) : ℤ)+1 = ((b+2 : ℕ) : ℤ) by omega, vc, vm]

end Pal15

theorem OMA.solution : OMA.R_oeis_a323742_R1.H3 := by
  intro b hb k B C p d j e t u v _ _ _ _ _ _ x y L A D R r w _ hr₁ hr₂ N hN _ _ ha hm hc hp
  have hn : N ≡ r [MOD Nat.lcm (b^2*B^2) (C^2)] := Nat.add_mul_mod_self_left _ _ _
  have hR : N ≡ R [MOD b^2*B^2] := (hn.of_dvd (Nat.dvd_lcm_left _ _)).trans hr₁
  have crt := (Nat.chineseRemainder (OMA.R_oeis_a323742_R1.squares b)
    (A/b+b*(A%b)) (x+B*y)).property
  have ha' := (hR.of_dvd (dvd_mul_right (b^2) (B^2))).trans crt.1
  have hm' := (hR.of_dvd (dvd_mul_left (B^2) (b^2))).trans crt.2
  have hc' := (hn.of_dvd (Nat.dvd_lcm_right _ _)).trans hr₂
  change N/b^13 = A at ha
  change N/B^13 = B*x+y at hm
  change N/C^13 = D at hc
  rw [← ha] at ha'
  rw [← hc] at hc'
  have hB : 0 < B := by dsimp [B]; omega
  have hy : y < B := Nat.mod_lt _ hB
  refine Pal15.finish hb hN ha' ?_ hc' hp
  change N ≡ (N/B^13)/B+B*((N/B^13)%B) [MOD B^2]
  rw [hm, Nat.mul_add_div hB, Nat.mul_add_mod, Nat.div_eq_of_lt hy, Nat.mod_eq_of_lt hy, add_zero]
  exact hm'
