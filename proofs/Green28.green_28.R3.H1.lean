-- Credit: @longvvy
import OMAReductions.R_Green28_green_28_R3

/-!
# The even interior of a monic septic factor

Write the two free coefficients as a and b. At either end of the product
each new coefficient of the other factor must complete a known sum s to
zero or one. Only s = 0 allows the zero choice. In particular the reverse
coefficient at 7 eliminates two earlier terms when both a and b are positive.
The coefficient at 13 then gives a quadratic inequality in b with discriminant
(a - 1)(3a - 1)(3a² + 1). This leaves a small rectangle for the two-parameter
test. The cases with one free coefficient use both ends separately.

We certify whole regions at once. On each segment or triangle we use
barycentric weights proportional to (1,x) or (1,x,y) with x,y nonnegative.
The recurrence now uses rational functions with a common positive linear
denominator raised to various powers. A numerator with all coefficients
nonnegative and positive constant term certifies strict positivity on
the entire region. All integer computations below are checked by the kernel.
-/

namespace Septic

/-- Addition with implicit zero padding of two coefficient lists. -/
def combine {α : Type} (f : α → α → α) : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => f x y :: combine f xs ys

abbrev Row := List Int
abbrev Grid := List Row

def plus : Grid → Grid → Grid := combine (combine Int.add)
def minus (p : Grid) : Grid := p.map (fun r => r.map Int.neg)
def scale (k : Nat) (p : Grid) : Grid :=
  if k == 0 then [] else p.map (fun r => r.map (fun n => Int.mul (Int.ofNat k) n))

structure Form where
  c : ℕ
  x : ℕ
  y : ℕ

def times (f : Form) (p : Grid) : Grid :=
  plus (plus (scale f.c p) ([] :: scale f.x p))
    (if f.y == 0 then [] else (scale f.y p).map (fun r => 0 :: r))

def raiseBy (w : Form) (p : Grid) : ℕ → Grid
  | 0 => p
  | k+1 => times w (raiseBy w p k)

/-- A numerator in two variables and the exponent of the common denominator. -/
structure Fr where
  e : ℕ
  p : Grid

def zero : Fr := ⟨0, []⟩
def unit : Fr := ⟨0, [[1]]⟩

def add (w : Form) (u v : Fr) : Fr :=
  ⟨max u.e v.e, plus (raiseBy w u.p (v.e - u.e)) (raiseBy w v.p (u.e - v.e))⟩

def mul (f : Form) (v : Fr) : Fr := ⟨v.e+1, times f v.p⟩

def comp (w : Form) (v : Fr) : Fr := ⟨v.e, plus (raiseBy w unit.p v.e) (minus v.p)⟩

def pos (p : Grid) : Bool :=
  decide (0 < (p.headD []).headD 0) && p.all (fun r => r.all (fun n => decide (0 ≤ n)))

/-- The list stores earlier coefficients in reverse order. The incoming sum is s.
If s exceeds one, this branch is impossible. Otherwise we test the zero
choice unless s is certified positive, and always test the choice 1 - s.
Reaching the end of the budget without a contradiction returns false. -/
def run (w : Form) (f : List Fr → Fr) : ℕ → List Fr → Bool
  | 0, _ => false
  | n+1, l =>
    let s := f l
    let v := comp w s
    pos (minus v.p) ||
     ((pos s.p || run w f n (zero :: l)) && run w f n (v :: l))

def start := [unit,zero,zero,zero,zero,zero,zero]

/-- Segment from c/d towards x/d, at lag j, for n recurrence steps. -/
def uni (j c x d n : ℕ) : Bool :=
  let w : Form := ⟨d,d,0⟩
  run w (fun l => add w (l[6]?.getD zero) (mul ⟨c,x,0⟩ (l[j-1]?.getD zero))) n start

/-- Triangle with coordinate rows a/d and b/d for the reversed septic. -/
def bi (a b : Form) (d n : ℕ) : Bool :=
  let w : Form := ⟨d,d,d⟩
  run w (fun l => add w (l[6]?.getD zero) (add w (mul a (l[4]?.getD zero))
    (mul b (l[2]?.getD zero)))) n start
end Septic

namespace Septic

noncomputable def hor {α : Type} (f : α → ℝ) (x : ℝ) : List α → ℝ
  | [] => 0
  | a :: l => f a + x * hor f x l

theorem hor_add {α : Type} {f : α → ℝ} {g : α → α → α}
    (h : ∀ a b, f (g a b) = f a + f b) (x : ℝ) (l r : List α) :
    hor f x (combine g l r) = hor f x l + hor f x r := by
  induction l generalizing r with
  | nil => simp [combine, hor]
  | cons a l ih =>
    cases r with
    | nil => simp [combine, hor]
    | cons b r => rw [combine, hor, h, ih, hor, hor]; ring

theorem hor_scale {α : Type} {f : α → ℝ} {g : α → α} {k : ℝ}
    (h : ∀ a, f (g a) = k * f a) (x : ℝ) (l : List α) :
    hor f x (l.map g) = k * hor f x l := by
  induction l with
  | nil => simp [hor]
  | cons a l ih => rw [List.map_cons, hor, h, ih, hor]; ring

theorem hor_le {α : Type} {f : α → ℝ} {x : ℝ} (hx : 0 ≤ x) (l : List α)
    (h : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ hor f x l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    simp only [List.forall_mem_cons] at h
    exact add_nonneg h.1 (mul_nonneg hx (ih h.2))

noncomputable def ev (x y : ℝ) (p : Grid) := hor (hor (fun z : Int => (z : ℝ)) y) x p
noncomputable def lin (x y : ℝ) (f : Form) : ℝ := f.c + x * f.x + y * f.y

variable (x y : ℝ)

theorem ev_plus (p q : Grid) : ev x y (plus p q) = ev x y p + ev x y q := by
  apply hor_add
  intro a b
  apply hor_add
  exact fun i j => Int.cast_add i j

theorem ev_minus (p : Grid) : ev x y (minus p) = -ev x y p := by
  rw [← neg_one_mul]
  apply hor_scale
  intro a
  apply hor_scale
  intro i
  rw [neg_one_mul]
  exact Int.cast_neg i

theorem ev_scale (k : ℕ) (p : Grid) : ev x y (scale k p) = k * ev x y p := by
  unfold scale
  split
  · rename_i h
    simp [beq_iff_eq.mp h, ev, hor]
  apply hor_scale
  intro r
  apply hor_scale
  intro i
  change ((↑(k : ℤ) * i : ℤ) : ℝ) = _
  simp

theorem ev_times (f : Form) (p : Grid) : ev x y (times f p) = lin x y f * ev x y p := by
  have ix (r : Grid) : ev x y ([] :: r) = x * ev x y r := by simp [ev, hor]
  have iy (r : Grid) : ev x y (r.map (fun t => 0 :: t)) = y * ev x y r := by
    apply hor_scale
    intro t
    simp [hor]
  rw [times, ev_plus, ev_plus, ix, ev_scale, ev_scale, lin]
  split
  · rename_i h
    rw [beq_iff_eq.mp h, show ev x y [] = 0 from rfl, Nat.cast_zero]
    ring
  · rw [iy, ev_scale]
    ring

theorem ev_raise (w : Form) (p : Grid) (n : ℕ) :
    ev x y (raiseBy w p n) = lin x y w ^ n * ev x y p := by
  induction n with
  | zero => simp [raiseBy]
  | succ n ih => rw [raiseBy, ev_times, ih, pow_succ]; ring

theorem ev_pos {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {p : Grid} (h : pos p = true) :
    0 < ev x y p := by
  simp only [pos, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hc, hn⟩ := h
  cases p with
  | nil => simp at hc
  | cons r p =>
    simp only [List.forall_mem_cons] at hn
    have tail : 0 ≤ ev x y p := by
      apply hor_le hx
      intro a ha
      apply hor_le hy
      intro b hb
      exact_mod_cast (hn.2 a ha b hb)
    apply add_pos_of_pos_of_nonneg _ (mul_nonneg hx tail)
    cases r with
    | nil => simp at hc
    | cons z l =>
      simp only [List.headD_cons] at hc
      apply add_pos_of_pos_of_nonneg (Int.cast_pos.mpr hc)
      apply mul_nonneg hy
      apply hor_le hy
      intro b hb
      exact_mod_cast (hn.1 b (List.mem_cons_of_mem z hb))

noncomputable def val (x y : ℝ) (w : Form) (v : Fr) :=
  ev x y v.p / lin x y w ^ v.e

variable (w : Form)

theorem val_zero : val x y w zero = 0 := by simp [val, zero, ev, hor]
theorem val_unit : val x y w unit = 1 := by simp [val, unit, ev, hor]

theorem val_mul (f : Form) (v : Fr) :
    val x y w (mul f v) = lin x y f / lin x y w * val x y w v := by
  simp only [val, mul, ev_times, pow_succ', div_mul_div_comm]

theorem val_add (hw : 0 < lin x y w) (u v : Fr) :
    val x y w (add w u v) = val x y w u + val x y w v := by
  have aux (p : Grid) (i j : ℕ) :
      lin x y w ^ (j-i) * ev x y p / lin x y w ^ max i j =
      ev x y p / lin x y w ^ i := by
    rw [show max i j = j-i+i by omega, pow_add, mul_div_mul_left _ _ (pow_ne_zero _ hw.ne')]
  simp only [val, add, ev_plus, ev_raise, add_div]
  rw [aux, max_comm, aux]

theorem val_comp (hw : 0 < lin x y w) (v : Fr) :
    val x y w (comp w v) = 1 - val x y w v := by
  have h : ev x y unit.p = 1 := by simp [unit, ev, hor]
  simp only [val, comp, ev_plus, ev_raise, h, mul_one, ev_minus, ← sub_eq_add_neg, sub_div,
    div_self (pow_ne_zero _ hw.ne')]

end Septic

namespace Septic
open Polynomial

def Bit (t : ℝ) : Prop := t = 0 ∨ t = 1

/-- Pad the coefficient sequence on the left with seven zeros. -/
noncomputable def q (Q : ℝ[X]) (k : ℕ) : ℝ :=
  if 7 ≤ k then Q.coeff (k-7) else 0

def Tri (Q : ℝ[X]) (j : ℕ) (a : ℝ) :=
  ∀ k : ℕ, 0 < k → Bit (q Q (k+7) + (q Q k + a * q Q (k+7-j)))

def Quad (Q : ℝ[X]) (a b : ℝ) :=
  ∀ k : ℕ, 0 < k → Bit (q Q (k+7) + (q Q k + (a * q Q (k+2) + b * q Q (k+4))))

variable {Q : ℝ[X]} {a b x y : ℝ} {w : Form}

def Fits (Q : ℝ[X]) (x y : ℝ) (w : Form) (k : ℕ) (l : List Fr) :=
  ∀ i : ℕ, i < 7 → val x y w (l[i]?.getD zero) = q Q (k+6-i)

/-- A successful finite test rules out every nonnegative realization of the recurrence. -/
theorem reject (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 < lin x y w)
    (hQ : ∀ i, 0 ≤ Q.coeff i) (h0 : Q.coeff 0 = 1) (f : List Fr → Fr)
    (hf : ∀ k l, 0 < k → Fits Q x y w k l →
      0 ≤ val x y w (f l) ∧ Bit (q Q (k+7) + val x y w (f l)))
    (n : ℕ) (hc : run w f n start = true) : False := by
  have init : Fits Q x y w 1 start := by
    intro i hi
    interval_cases i <;> norm_num [start, val_zero, val_unit, q, h0]
  suffices ∀ m k l, 0 < k → Fits Q x y w k l → run w f m l = true → False from
    this n 1 start (by decide) init hc
  intro m
  induction m with
  | zero => simp [run]
  | succ m ih =>
    intro k l hk h hl
    have shift (u : Fr) (hu : val x y w u = q Q (k+7)) : Fits Q x y w (k+1) (u :: l) := by
      intro i hi
      cases i with
      | zero => simpa [Nat.add_assoc] using hu
      | succ i =>
        rw [List.getElem?_cons_succ, show k+1+6-(i+1) = k+6-i by omega]
        exact h i (by omega)
    have hq : 0 ≤ q Q (k+7) := by simp [q, hQ]
    have pp {u : Fr} (hit : pos u.p = true) : 0 < val x y w u :=
      div_pos (ev_pos hx hy hit) (pow_pos hw _)
    obtain ⟨hv0, hh⟩ := hf k l hk h
    simp only [run, Bool.or_eq_true, Bool.and_eq_true] at hl
    rcases hl with hl | ⟨hz, ho⟩
    · have hneg := ev_pos hx hy hl
      rw [ev_minus, neg_pos] at hneg
      have hv : val x y w (comp w (f l)) < 0 :=
        div_neg_of_neg_of_pos hneg (pow_pos hw _)
      rw [val_comp x y w hw] at hv
      rcases hh with h | h <;> linarith
    · rcases hh with hzero | hone
      · rcases hz with hit | hrec
        · linarith [pp (u := f l) hit]
        · exact ih (k+1) _ (by omega) (shift zero (by rw [val_zero]; linarith)) hrec
      · exact ih (k+1) _ (by omega) (shift (comp w (f l)) (by rw [val_comp x y w hw]; linarith)) ho

end Septic

namespace Septic
open Polynomial

theorem q_nn {Q : ℝ[X]} (h : ∀ i, 0 ≤ Q.coeff i) (i : ℕ) : 0 ≤ q Q i := by
  unfold q
  split
  · exact h _
  · exact le_rfl

theorem coords {d : ℕ} {u v t : ℝ} (hd : 0 < d) (hu : 0 < u) (hs : u+v+t = 1) :
    0 < lin (v/u) (t/u) ⟨d,d,d⟩ ∧
    ∀ (A : Form) (a : ℝ), a*d = u*A.c + v*A.x + t*A.y →
      lin (v/u) (t/u) A / lin (v/u) (t/u) ⟨d,d,d⟩ = a := by
  have he : lin (v/u) (t/u) ⟨d,d,d⟩ = d / u := by
    simp only [lin]
    field_simp
    linear_combination hs
  rw [he]
  have hp : 0 < (d : ℝ) / u := by positivity
  refine ⟨hp, ?_⟩
  intro A a ha
  rw [div_eq_iff hp.ne', lin]
  field_simp
  linarith

variable {Q : ℝ[X]} {a b : ℝ}

theorem segment {j c r d n : ℕ} (hQ : ∀ i, 0 ≤ Q.coeff i) (h0 : Q.coeff 0 = 1)
    (ha : 0 ≤ a) (h : Tri Q j a) (hc : uni j c r d n = true) (hj : 0 < j) (hj' : j ≤ 7)
    (hd : 0 < d) (u : ℝ) (hu : 0 < u) (hl : 0 ≤ 1-u) (he : a*d = u*c + (1-u)*r) :
    False := by
  let x := (1-u)/u
  let w : Form := ⟨d,d,0⟩
  have hx : 0 ≤ x := div_nonneg hl hu.le
  have hw : 0 < lin x 0 w := by simp only [lin, w]; positivity
  have heq : lin x 0 ⟨c,r,0⟩ / lin x 0 w = a := by
    rw [div_eq_iff hw.ne']
    simp only [lin, w, x, zero_mul, add_zero]
    field_simp
    linear_combination -he
  refine reject hx le_rfl hw hQ h0
    (fun l => add w (l[6]?.getD zero) (mul ⟨c,r,0⟩ (l[j-1]?.getD zero))) ?_ n hc
  intro k l hk hf
  rw [val_add _ _ _ hw, val_mul, heq, hf 6 (by decide), hf (j-1) (by omega),
    show k+6-6 = k by omega, show k+6-(j-1) = k+7-j by omega]
  exact ⟨add_nonneg (q_nn hQ _) (mul_nonneg ha (q_nn hQ _)), h k hk⟩

theorem triangle {A B : Form} {d n : ℕ} (hQ : ∀ i, 0 ≤ Q.coeff i) (h0 : Q.coeff 0 = 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : Quad Q a b) (hc : bi A B d n = true) (hd : 0 < d)
    (u v t : ℝ) (hu : 0 < u) (hv : 0 ≤ v) (ht : 0 ≤ t) (hs : u+v+t = 1)
    (ea : a*d = u*A.c + v*A.x + t*A.y) (eb : b*d = u*B.c + v*B.x + t*B.y) : False := by
  let w : Form := ⟨d,d,d⟩
  obtain ⟨hw, eq⟩ := coords hd hu hs
  refine reject (div_nonneg hv hu.le) (div_nonneg ht hu.le) hw hQ h0
    (fun l => add w (l[6]?.getD zero) (add w (mul A (l[4]?.getD zero))
      (mul B (l[2]?.getD zero)))) ?_ n hc
  intro k l hk hf
  rw [val_add _ _ _ hw, val_add _ _ _ hw, val_mul, val_mul, eq A a ea, eq B b eb,
    hf 6 (by decide), hf 4 (by decide), hf 2 (by decide), show k+6-6 = k by omega,
    show k+6-4 = k+2 by omega, show k+6-2 = k+4 by omega]
  exact ⟨add_nonneg (q_nn hQ _) (add_nonneg (mul_nonneg ha (q_nn hQ _))
    (mul_nonneg hb (q_nn hQ _))), h k hk⟩

end Septic

namespace Septic
open Polynomial

/- The segments for the two trinomial cases, then the ten triangles. -/
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
theorem seg0 : uni 5 18 0 120 73 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
theorem seg1 : uni 5 25 18 120 82 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
theorem seg2 : uni 5 32 25 120 108 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
theorem seg3 : uni 2 36 32 120 67 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
theorem seg4 : uni 2 41 36 120 53 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
theorem seg5 : uni 2 49 41 120 39 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
theorem seg6 : uni 2 60 49 120 25 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
theorem seg7 : uni 2 90 60 120 11 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
theorem seg8 : uni 2 90 120 120 11 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
theorem seg9 : uni 3 52 0 120 38 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
theorem seg10 : uni 4 52 60 120 43 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
theorem seg11 : uni 3 60 58 120 33 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
theorem seg12 : uni 3 90 60 120 13 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
theorem seg13 : uni 3 90 120 120 13 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
theorem tri0 : bi ⟨2, 2, 0⟩ ⟨1, 0, 0⟩ 6 10 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
theorem tri1 : bi ⟨2, 2, 0⟩ ⟨2, 1, 0⟩ 6 24 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
theorem tri2 : bi ⟨2, 1, 0⟩ ⟨2, 2, 0⟩ 6 26 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
theorem tri3 : bi ⟨1, 0, 0⟩ ⟨2, 2, 0⟩ 6 12 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
theorem tri4 : bi ⟨1, 0, 0⟩ ⟨2, 2, 3⟩ 6 12 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
theorem tri5 : bi ⟨1, 1, 0⟩ ⟨3, 2, 3⟩ 6 12 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
theorem tri6 : bi ⟨1, 1, 2⟩ ⟨3, 2, 2⟩ 6 26 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
theorem tri7 : bi ⟨16, 12, 8⟩ ⟨16, 24, 24⟩ 48 26 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
theorem tri8 : bi ⟨16, 16, 12⟩ ⟨18, 16, 24⟩ 48 26 = true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
theorem tri9 : bi ⟨16, 16, 12⟩ ⟨24, 18, 24⟩ 48 13 = true := by decide +kernel

variable {Q R : ℝ[X]} {a b : ℝ}

theorem gapTwo (hp : ∀ i, 0 ≤ Q.coeff i) (h0 : Q.coeff 0 = 1)
    (hr : ∀ i, 0 ≤ R.coeff i) (hr0 : R.coeff 0 = 1)
    (ha : 0 < a) (ha' : a < 1) (f : Tri Q 2 a) (g : Tri R 5 a) : False := by
  by_cases h1 : 120*a ≤ 18
  · exact segment hr hr0 ha.le g seg0 (by decide) (by decide) (by decide)
      ((120*a - 0) / 18) (by linarith) (by linarith) (by norm_num; ring)
  by_cases h2 : 120*a ≤ 25
  · exact segment hr hr0 ha.le g seg1 (by decide) (by decide) (by decide)
      ((120*a - 18) / 7) (by linarith) (by linarith) (by norm_num; ring)
  by_cases h3 : 120*a ≤ 32
  · exact segment hr hr0 ha.le g seg2 (by decide) (by decide) (by decide)
      ((120*a - 25) / 7) (by linarith) (by linarith) (by norm_num; ring)
  by_cases h4 : 120*a ≤ 36
  · exact segment hp h0 ha.le f seg3 (by decide) (by decide) (by decide)
      ((120*a - 32) / 4) (by linarith) (by linarith) (by norm_num; ring)
  by_cases h5 : 120*a ≤ 41
  · exact segment hp h0 ha.le f seg4 (by decide) (by decide) (by decide)
      ((120*a - 36) / 5) (by linarith) (by linarith) (by norm_num; ring)
  by_cases h6 : 120*a ≤ 49
  · exact segment hp h0 ha.le f seg5 (by decide) (by decide) (by decide)
      ((120*a - 41) / 8) (by linarith) (by linarith) (by norm_num; ring)
  by_cases h7 : 120*a ≤ 60
  · exact segment hp h0 ha.le f seg6 (by decide) (by decide) (by decide)
      ((120*a - 49) / 11) (by linarith) (by linarith) (by norm_num; ring)
  by_cases h8 : 120*a ≤ 90
  · exact segment hp h0 ha.le f seg7 (by decide) (by decide) (by decide)
      ((120*a - 60) / 30) (by linarith) (by linarith) (by norm_num; ring)
  exact segment hp h0 ha.le f seg8 (by decide) (by decide) (by decide)
      ((120 - 120*a) / 30) (by linarith) (by linarith) (by norm_num; ring)

theorem gapFour (hp : ∀ i, 0 ≤ Q.coeff i) (h0 : Q.coeff 0 = 1)
    (hr : ∀ i, 0 ≤ R.coeff i) (hr0 : R.coeff 0 = 1)
    (ha : 0 < a) (ha' : a < 1) (f : Tri Q 4 a) (g : Tri R 3 a) : False := by
  by_cases h1 : 120*a ≤ 52
  · exact segment hr hr0 ha.le g seg9 (by decide) (by decide) (by decide)
      ((120*a - 0) / 52) (by linarith) (by linarith) (by norm_num; ring)
  by_cases h2 : 120*a < 60
  · exact segment hp h0 ha.le f seg10 (by decide) (by decide) (by decide)
      ((60 - 120*a) / 8) (by linarith) (by linarith) (by norm_num; ring)
  by_cases h3 : 120*a ≤ 60
  · exact segment hr hr0 ha.le g seg11 (by decide) (by decide) (by decide)
      ((120*a - 58) / 2) (by linarith) (by linarith) (by norm_num; ring)
  by_cases h4 : 120*a ≤ 90
  · exact segment hr hr0 ha.le g seg12 (by decide) (by decide) (by decide)
      ((120*a - 60) / 30) (by linarith) (by linarith) (by norm_num; ring)
  exact segment hr hr0 ha.le g seg13 (by decide) (by decide) (by decide)
      ((120 - 120*a) / 30) (by linarith) (by linarith) (by norm_num; ring)

theorem box (hp : ∀ i, 0 ≤ Q.coeff i) (h0 : Q.coeff 0 = 1)
    (ha : 0 < a) (hb : 0 < b) (ha' : 3*a ≤ 1) (hb' : 2*b < 1)
    (h : Quad Q a b) : False := by
  by_cases h1 : 3*b ≤ 1
  · by_cases h2 : b ≤ a
    · by_cases h3 : 2*b ≤ a
      · exact triangle hp h0 ha.le hb.le h tri0 (by decide)
          (6*b) (3*a - 6*b) (1 - 3*a) (by linarith) (by linarith)
          (by linarith) (by ring) (by norm_num; ring) (by norm_num; ring)
      exact triangle hp h0 ha.le hb.le h tri1 (by decide)
        (-3*a + 6*b) (6*a - 6*b) (1 - 3*a) (by linarith) (by linarith)
        (by linarith) (by ring) (by norm_num; ring) (by norm_num; ring)
    by_cases h3 : 2*a ≤ b
    · exact triangle hp h0 ha.le hb.le h tri3 (by decide)
        (6*a) (-6*a + 3*b) (1 - 3*b) (by linarith) (by linarith)
        (by linarith) (by ring) (by norm_num; ring) (by norm_num; ring)
    exact triangle hp h0 ha.le hb.le h tri2 (by decide)
      (6*a - 3*b) (-6*a + 6*b) (1 - 3*b) (by linarith) (by linarith)
      (by linarith) (by ring) (by norm_num; ring) (by norm_num; ring)
  by_cases h2 : 6*a ≤ 1
  · by_cases h3 : 2*a + 2*b ≤ 1
    · exact triangle hp h0 ha.le hb.le h tri4 (by decide)
        (6*a) (-6*a - 6*b + 3) (6*b - 2) (by linarith) (by linarith)
        (by linarith) (by ring) (by norm_num; ring) (by norm_num; ring)
    exact triangle hp h0 ha.le hb.le h tri5 (by decide)
      (6*a + 6*b - 3) (3 - 6*b) (1 - 6*a) (by linarith) (by linarith)
      (by linarith) (by ring) (by norm_num; ring) (by norm_num; ring)
  by_cases h3 : 3*a + 3*b ≤ 2
  · exact triangle hp h0 ha.le hb.le h tri6 (by decide)
      (6*b - 2) (-6*a - 6*b + 4) (6*a - 1) (by linarith) (by linarith)
      (by linarith) (by ring) (by norm_num; ring) (by norm_num; ring)
  by_cases h4 : 2*a + b ≤ 1
  · exact triangle hp h0 ha.le hb.le h tri7 (by decide)
      (3 - 6*b) (12*a + 12*b - 8) (-12*a - 6*b + 6) (by linarith) (by linarith)
      (by linarith) (by ring) (by norm_num; ring) (by norm_num; ring)
  by_cases h5 : 12*a + 8*b ≤ 7
  · exact triangle hp h0 ha.le hb.le h tri8 (by decide)
      (48*a + 24*b - 24) (-36*a - 24*b + 21) (4 - 12*a) (by linarith) (by linarith)
      (by linarith) (by ring) (by norm_num; ring) (by norm_num; ring)
  exact triangle hp h0 ha.le hb.le h tri9 (by decide)
    (12*a + 8*b - 7) (4 - 8*b) (4 - 12*a) (by linarith) (by linarith)
    (by linarith) (by ring) (by norm_num; ring) (by norm_num; ring)

end Septic

namespace Septic
open Polynomial

theorem Bit.upper {t : ℝ} (h : Bit t) : t ≤ 1 := by rcases h with h | h <;> linarith

theorem Bit.forced {t : ℝ} (h : Bit t) (ht : 0 < t) : t = 1 := h.resolve_left ht.ne'

/-- The reverse equations up to 13 bound the two positive parameters. -/
theorem restrict {Q : ℝ[X]} {a b : ℝ} (hp : ∀ i, 0 ≤ Q.coeff i) (h0 : Q.coeff 0 = 1)
    (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ 1) (hb' : b < 1) (h : Quad Q a b) :
    3*a ≤ 1 ∧ 2*b < 1 := by
  have h1 := h 1 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := (h 7 (by decide)).upper
  have h8 := h 8 (by decide)
  have h10 := h 10 (by decide)
  have h13 := (h 13 (by decide)).upper
  norm_num [q, h0] at h1 h3 h4 h5 h6 h7 h8 h10 h13
  have e2 : Q.coeff 2 = 0 := by
    by_contra hz
    linarith only [h7, hp 7, mul_pos ha (lt_of_le_of_ne (hp 2) (Ne.symm hz)),
      mul_nonneg hb.le (hp 4)]
  have e4 : Q.coeff 4 = 0 := by
    by_contra hz
    linarith only [h7, hp 7, mul_pos hb (lt_of_le_of_ne (hp 4) (Ne.symm hz)),
      mul_nonneg ha.le (hp 2)]
  have e7 : Q.coeff 7 = 0 := by
    rw [e2, e4, mul_zero, mul_zero] at h7
    linarith only [hp 7, h7]
  have e1 : Q.coeff 1 = 0 := by
    rcases h1 with h1 | h1
    · exact h1
    · rw [h1, e4, mul_one] at h4
      rcases h4 with hh | hh <;> linarith only [hh, hb, hb']
  rw [e2, mul_zero] at h5
  rw [e1, mul_zero] at h6
  rw [e1] at h8
  rw [e7, mul_zero] at h10
  have e3 : Q.coeff 3 = 1-b := by linarith only [h3.forced (by linarith [hp 3])]
  have e5 : Q.coeff 5 = 1-a := by linarith only [h5.forced (by linarith [hp 5])]
  have hpos : 0 < Q.coeff 3 := by linarith
  have e6 := h6.forced (by linarith only [hp 6, mul_pos hb hpos])
  have e8 := h8.forced (by linarith only [hp 8, mul_pos ha hpos, mul_nonneg hb.le (hp 5)])
  have e10 := h10.forced (by linarith only [hp 10, hpos, mul_nonneg ha.le (hp 5)])
  rw [e3] at e6
  rw [e3, e5] at e8 e10
  have eq8 : Q.coeff 8 = 1-a-b+2*a*b := by linarith only [e8]
  have eq10 : Q.coeff 10 = b-a+a^2 := by linarith only [e10]
  rw [eq8, eq10] at h13
  have ph : 0 ≤ -2*b^2 + (1+2*a-3*a^2)*b + a^2-a := by
    linarith only [h13, e6, hp 13]
  constructor
  · by_contra! gt
    rcases ha'.eq_or_lt with he | lt
    · rw [he] at ph
      nlinarith only [ph, sq_pos_of_pos hb]
    · have neg := mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (sub_neg.mpr lt) (sub_pos.mpr gt))
        (show 0 < 3*a^2+1 by positivity)
      linarith only [neg, ph, sq_nonneg (4*b - (1+2*a-3*a^2))]
  · by_contra! ge
    have hp' : 0 ≤ 2*b-2*a+3*a^2 := by linarith only [ge, sq_nonneg (3*a-1)]
    linarith only [ph, mul_nonneg (sub_nonneg.mpr ge) hp', sq_pos_of_pos ha]

end Septic

namespace Septic
open Polynomial

variable {P Q R : ℝ[X]} {a b : ℝ}

theorem convolution {i j : ℕ} (hp : P = 1 + C a * X ^ i + C b * X ^ j + X ^ 7)
    (h : ∀ k, (P * Q).coeff k = 0 ∨ (P * Q).coeff k = 1) (k : ℕ) :
    Bit (q Q (k+7) + (q Q k + (a * q Q (k+7-i) + b * q Q (k+7-j)))) := by
  have shift (t : ℕ) :
      q Q (k+7-t) = if t ≤ k then Q.coeff (k-t) else 0 := by
    unfold q
    by_cases ht : t ≤ k
    · rw [if_pos (by omega : 7 ≤ k+7-t), if_pos ht, show k+7-t-7 = k-t by omega]
    · rw [if_neg (by omega : ¬ 7 ≤ k+7-t), if_neg ht]
  have h7 := shift 7
  rw [Nat.add_sub_cancel] at h7
  have e : (P * Q).coeff k =
      q Q (k+7) + (q Q k + (a * q Q (k+7-i) + b * q Q (k+7-j))) := by
    rw [hp, add_mul, add_mul, add_mul, one_mul, mul_assoc, mul_assoc (C b),
      coeff_add, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul',
      coeff_X_pow_mul', coeff_X_pow_mul', shift i, shift j, h7, show q Q (k+7) = Q.coeff k by
        simp [q]]
    ring
  rw [← e]
  exact h k

theorem binaryPair (hp : ∀ i, 0 ≤ Q.coeff i) (h0 : Q.coeff 0 = 1)
    (hr : ∀ i, 0 ≤ R.coeff i) (hr0 : R.coeff 0 = 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ 1) (hb' : b ≤ 1)
    (f : ∀ k : ℕ, Bit (q Q (k+7) + (q Q k + (a * q Q (k+7-2) + b * q Q (k+7-4)))))
    (g : Quad R a b) : Bit a ∧ Bit b := by
  rcases ha.eq_or_lt with h | ha
  · refine ⟨Or.inl h.symm, ?_⟩
    rcases hb.eq_or_lt with e | hb
    · exact Or.inl e.symm
    rcases hb'.eq_or_lt with e | hb'
    · exact Or.inr e
    exfalso
    apply gapFour hp h0 hr hr0 hb hb'
    · intro k _
      simpa only [← h, zero_mul, zero_add] using f k
    · intro k hk
      simpa only [← h, zero_mul, zero_add, show k+7-3 = k+4 by omega] using g k hk
  rcases hb.eq_or_lt with h | hb
  · refine ⟨?_, Or.inl h.symm⟩
    rcases ha'.eq_or_lt with e | ha'
    · exact Or.inr e
    exfalso
    apply gapTwo hp h0 hr hr0 ha ha'
    · intro k _
      simpa only [← h, zero_mul, add_zero] using f k
    · intro k hk
      simpa only [← h, zero_mul, add_zero, show k+7-5 = k+2 by omega] using g k hk
  rcases hb'.eq_or_lt with h | hb'
  · refine ⟨Or.inr ?_, Or.inr h⟩
    have h2 := f 2
    have h4 := (f 4).upper
    norm_num [q, h0, h] at h2 h4
    have z : Q.coeff 2 = 0 := by
      by_contra hz
      linarith only [h4, hp 4, mul_pos ha (lt_of_le_of_ne (hp 2) (Ne.symm hz))]
    linarith [h2.forced (by linarith [hp 2])]
  obtain ⟨ba, bb⟩ := restrict hr hr0 ha hb ha' hb' g
  exact (box hr hr0 ha hb ba bb g).elim

end Septic

open Polynomial Septic OMA.Green28R3Structural

theorem OMA.solution : OMA.R_Green28_green_28_R3.H1 := by
  intro P Q mp mq hp hq p0 q0 d7 _ p1 p3 p5 p6 _ h _
  have p7 : P.coeff 7 = 1 := d7 ▸ mp.coeff_natDegree
  have top (k : ℕ) (hk : 7 < k) : P.coeff k = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  have pf : P = 1 + C (P.coeff 2) * X ^ 2 + C (P.coeff 4) * X ^ 4 + X ^ 7 := by
    ext k
    simp only [coeff_add, coeff_one, coeff_C_mul, coeff_X_pow]
    by_cases hk : k ≤ 7
    · interval_cases k <;> norm_num [p0, p1, p3, p5, p6, p7]
    · rw [top k (by omega)]
      split_ifs <;> first | omega | ring
  have pr : P.reverse = 1 + C (P.coeff 2) * X ^ 5 + C (P.coeff 4) * X ^ 3 + X ^ 7 := by
    ext k
    simp only [coeff_add, coeff_one, coeff_C_mul, coeff_X_pow]
    by_cases hk : k ≤ 7
    · rw [coeff_reverse, revAt_le (by omega), d7]
      interval_cases k <;> norm_num [p0, p1, p3, p5, p6, p7]
    · have hh := (reverse_facts P mp hp p0).2.2.2
      rw [coeff_eq_zero_of_natDegree_lt (by omega : P.reverse.natDegree < k)]
      split_ifs <;> first | omega | ring
  obtain ⟨_, hr, hr0, _⟩ := reverse_facts Q mq hq q0
  have bound := GreenFactorBounds.factor_coeff_upper P Q hp hq mq h
  have rev : Quad Q.reverse (P.coeff 2) (P.coeff 4) := by
    intro k _
    simpa only [show k+7-5 = k+2 by omega, show k+7-3 = k+4 by omega] using
      convolution pr (reverse_mul_binary h) k
  obtain ⟨ha, hb⟩ := binaryPair hq q0 hr hr0 (hp 2) (hp 4) (bound 2) (bound 4)
    (convolution pf h) rev
  intro k
  by_cases hk : k ≤ 7
  · interval_cases k
    · exact Or.inr p0
    · exact Or.inl p1
    · exact ha
    · exact Or.inl p3
    · exact hb
    · exact Or.inl p5
    · exact Or.inl p6
    · exact Or.inr p7
  · exact Or.inl (top k (by omega))
