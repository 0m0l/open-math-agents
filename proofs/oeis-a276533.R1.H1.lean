import OMAReductions.R_oeis_a276533_R1

/-!
# The first thousand representation counts at primes for OEIS A276533

Credit: @Cameron-Lyons

This proves H1 of @vmancier's reduction. The parent covers 1 through 15.
The table for A276533 by Zhi-Wei Sun lists the least witnesses through
count 500. Here the kernel verifies existence for each count from 16
through 1000, including the second half of that range. Minimality of
the witnesses is unnecessary. The unbounded problem remains open.

For a fixed r = x + 3y, encode pairs by the sum of B^(x² + y²).
Translating (x,y) by (1,3) increases r by 10 and every exponent by
2r + 10. Only the boundary terms with y < 3 or x = 0 need separate
treatment. This yields ten recurrences, one for each residue class.

Multiply each row by the sum of B^(z²) over 0 ≤ z ≤ 354 for which
r + 5z is a square. Add the products, then multiply by the sum of B^(w²).
Congruences modulo B^125540 allow the computation to discard higher
terms. The digit of index p is the required count. Indeed, at most one
w works for a fixed triple and 355³ < B = 2^26, so no carries occur.
The final prime checks use trial division up to 354. All arithmetic
certificates are checked in the kernel.
-/

namespace Rep135

def width : ℕ := 26
def cap : ℕ := 125539
def modN : ℕ := 1 <<< (width * (cap+1))

def unitAt (u : ℕ) : ℕ := if u ≤ cap then 1 <<< (width*u) else 0

def edge (r : ℕ) : ℕ :=
  unitAt (r*r) +
  (if 3 ≤ r then unitAt ((r-3)*(r-3)+1) else 0) +
  (if 6 ≤ r then unitAt ((r-6)*(r-6)+4) else 0) +
  (if 9 ≤ r ∧ r%3 = 0 then unitAt ((r/3)*(r/3)) else 0)

def rows (b : ℕ) : ℕ → ℕ
  | 0 => edge b
  | k+1 =>
    let r := b+10*k
    ((rows b k <<< (width*(2*r+10))) + edge (r+10)) % modN

def zs (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | s+1 =>
    let d := s*s-r
    if r ≤ s*s ∧ d%5 = 0 ∧ d/5 ≤ 354 then
      zs r s + unitAt ((d/5)*(d/5))
    else zs r s

def line (b k : ℕ) : ℕ :=
  let z := zs (b+10*k) 57
  if z == 0 then 0 else rows b k * z % modN

def lane (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => lane b k + line b k

def allLanes : ℕ → ℕ
  | 0 => 0
  | b+1 => allLanes b + lane b 142

def ws : ℕ → ℕ
  | 0 => 0
  | w+1 => ws w + unitAt (w*w)

-- A named product. Comparing a closed `a * b` with a constant would make the
-- kernel evaluate every lane again.
def product (x y : ℕ) : ℕ := x * y

def expansion : ℕ := product (allLanes 10) (ws 355)

end Rep135

namespace Rep135

-- These are untrusted arithmetic hints. Each is compared to the full
-- recurrence in the kernel before being used.
-- The comparisons are stored in definitions so that they run one at a time,
-- which keeps the memory needed by the kernel small.
def packed0 : ℕ := eval% lane 0 142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def checked0 : PLift (lane 0 142 = packed0) := ⟨by decide +kernel⟩

def packed1 : ℕ := eval% lane 1 142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def checked1 : PLift (lane 1 142 = packed1) := ⟨by decide +kernel⟩

def packed2 : ℕ := eval% lane 2 142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def checked2 : PLift (lane 2 142 = packed2) := ⟨by decide +kernel⟩

def packed3 : ℕ := eval% lane 3 142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def checked3 : PLift (lane 3 142 = packed3) := ⟨by decide +kernel⟩

def packed4 : ℕ := eval% lane 4 142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def checked4 : PLift (lane 4 142 = packed4) := ⟨by decide +kernel⟩

def packed5 : ℕ := eval% lane 5 142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def checked5 : PLift (lane 5 142 = packed5) := ⟨by decide +kernel⟩

def packed6 : ℕ := eval% lane 6 142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def checked6 : PLift (lane 6 142 = packed6) := ⟨by decide +kernel⟩

def packed7 : ℕ := eval% lane 7 142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def checked7 : PLift (lane 7 142 = packed7) := ⟨by decide +kernel⟩

def packed8 : ℕ := eval% lane 8 142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def checked8 : PLift (lane 8 142 = packed8) := ⟨by decide +kernel⟩

def packed9 : ℕ := eval% lane 9 142

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
def checked9 : PLift (lane 9 142 = packed9) := ⟨by decide +kernel⟩


def collect : ℕ := product (0 + packed0 + packed1 + packed2 + packed3 + packed4 + packed5 + packed6 + packed7 + packed8 + packed9) (ws 355)

def hint : ℕ := eval% collect

set_option maxHeartbeats 10000000 in
def collected : PLift (collect = hint) := ⟨by decide +kernel⟩

theorem lanes_add (b : ℕ) {x y : ℕ} (h : allLanes b = x) (hl : lane b 142 = y) :
    allLanes (b+1) = x + y := by rw [allLanes, h, hl]

theorem lanes_ten : allLanes 10 =
    0 + packed0 + packed1 + packed2 + packed3 + packed4 + packed5 + packed6 + packed7 + packed8 + packed9 :=
  lanes_add 9 (lanes_add 8 (lanes_add 7 (lanes_add 6 (lanes_add 5 (lanes_add 4 (lanes_add 3 (lanes_add 2 (lanes_add 1 (lanes_add 0 rfl checked0.down) checked1.down) checked2.down) checked3.down) checked4.down) checked5.down) checked6.down) checked7.down) checked8.down) checked9.down

theorem expansion_eq : expansion = hint :=
  (congrArg (fun x => product x (ws 355)) lanes_ten).trans collected.down

end Rep135

namespace Rep135
open Finset

def B : ℕ := 2^width

theorem base_pos : 0 < B := by decide

theorem modulus_eq : modN = B^(cap+1) := by
  rw [modN, Nat.shiftLeft_eq, one_mul, pow_mul, B]

theorem unitAt_spec (u : ℕ) : unitAt u ≡ B^u [MOD modN] := by
  unfold unitAt
  split
  · rw [Nat.shiftLeft_eq, one_mul, pow_mul, B]
  · exact (Nat.modEq_zero_iff_dvd.mpr
      (by rw [modulus_eq]; exact pow_dvd_pow B (by omega))).symm

-- A r sums over x + 3y = r by eliminating x.
def A (r : ℕ) : ℕ := ∑ y ∈ range (r/3+1), B^((r-3*y)^2+y^2)

def E (r : ℕ) : ℕ :=
  B^(r^2) +
  (if 3 ≤ r then B^((r-3)^2+1) else 0) +
  (if 6 ≤ r then B^((r-6)^2+4) else 0) +
  (if 9 ≤ r ∧ r%3 = 0 then B^((r/3)^2) else 0)

theorem edge_spec (r : ℕ) : edge r ≡ E r [MOD modN] := by
  have h (p : Prop) [Decidable p] (a : ℕ) :
      (if p then unitAt a else 0) ≡ (if p then B^a else 0) [MOD modN] := by
    split
    · exact unitAt_spec _
    · rfl
  unfold E edge
  simp only [sq]
  exact (((unitAt_spec (r*r)).add (h _ _)).add (h _ _)).add (h _ _)

theorem init (r : ℕ) (hr : r < 10) : A r = E r := by
  interval_cases r <;> norm_num [A, E, sum_range_succ]

-- Adding (1,3) to (x,y) raises x+3y by 10 and the squared
-- length by 2r+10, independently of the particular representation.
theorem advance (r : ℕ) : A (r+10) = A r * B^(2*r+10) + E (r+10) := by
  let f := fun y : ℕ => B^((r+10-3*y)^2+y^2)
  have mid : (∑ y ∈ range (r/3+1), f (3+y)) = A r * B^(2*r+10) := by
    rw [A, sum_mul]
    refine sum_congr rfl ?_
    intro y hy
    have yl := mem_range.mp hy
    have eq : r+10-3*(3+y) = (r-3*y)+1 := by omega
    have xx : r-3*y + 3*y = r := by omega
    unfold f
    rw [eq, ← pow_add]
    congr 1
    nlinarith only [xx]
  have first : (∑ y ∈ range 3, f y) =
      B^((r+10)^2) + B^((r+10-3)^2+1) + B^((r+10-6)^2+4) := by
    norm_num [sum_range_succ, f]
  change (∑ y ∈ range ((r+10)/3+1), f y) = _
  unfold E
  rw [if_pos (by omega : 3 ≤ r+10), if_pos (by omega : 6 ≤ r+10)]
  by_cases hd : (r+10)%3 = 0
  · have he : f (3+(r/3+1)) = B^(((r+10)/3)^2) := by
      have e : 3+(r/3+1) = (r+10)/3 := by omega
      have z : r+10-3*((r+10)/3) = 0 := by omega
      unfold f
      rw [e, z, zero_pow (by decide : 2 ≠ 0), zero_add]
    rw [show (r+10)/3+1 = 3+(r/3+1)+1 by omega,
      sum_range_succ, sum_range_add, mid, first, he,
      if_pos (show 9 ≤ r+10 ∧ (r+10)%3 = 0 from ⟨by omega,hd⟩)]
    ac_rfl
  · rw [show (r+10)/3+1 = 3+(r/3+1) by omega, sum_range_add, mid, first,
      if_neg (by omega : ¬ (9 ≤ r+10 ∧ (r+10)%3 = 0)), add_zero]
    ac_rfl

theorem rows_spec (b k : ℕ) (hb : b < 10) :
    rows b k ≡ A (b+10*k) [MOD modN] := by
  induction k with
  | zero =>
    rw [rows, mul_zero, add_zero, init b hb]
    exact edge_spec _
  | succ k ih =>
    rw [show b+10*(k+1) = (b+10*k)+10 by omega, advance, rows]
    simp only [Nat.shiftLeft_eq, pow_mul]
    exact (Nat.mod_modEq _ modN).trans ((ih.mul_right _).add (edge_spec _))

end Rep135

namespace Rep135
open Finset

def wanted (r s : ℕ) : Prop :=
  r ≤ s*s ∧ (s*s-r)%5 = 0 ∧ (s*s-r)/5 ≤ 354

instance (r s : ℕ) : Decidable (wanted r s) := by unfold wanted; infer_instance

def Zset (r : ℕ) := (range 355).filter fun z => IsSquare (r+5*z)
def Z (r : ℕ) : ℕ := ∑ z ∈ Zset r, B^(z^2)

theorem squareScan (r k : ℕ) :
    zs r k = ∑ s ∈ (range k).filter (wanted r), unitAt (((s*s-r)/5)^2) := by
  rw [sum_filter]
  induction k with
  | zero => simp [zs]
  | succ k ih =>
    rw [zs, sum_range_succ, ih]
    by_cases h : wanted r k
    · rw [if_pos h, if_pos (show r ≤ k*k ∧ (k*k-r)%5 = 0 ∧ (k*k-r)/5 ≤ 354 from h), sq]
    · rw [if_neg h, if_neg (show ¬ (r ≤ k*k ∧ (k*k-r)%5 = 0 ∧ (k*k-r)/5 ≤ 354) from h),
        add_zero]

theorem zs_spec (r : ℕ) (hr : r < 1420) : zs r 57 ≡ Z r [MOD modN] := by
  have eq : zs r 57 = ∑ z ∈ Zset r, unitAt (z^2) := by
    rw [squareScan]
    refine sum_bij (fun s _ => (s*s-r)/5) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro s hs
      rw [Zset, mem_filter, mem_range]
      have h := (mem_filter.mp hs).2
      unfold wanted at h
      exact ⟨by omega, s, by omega⟩
    · intro i hi j hj e
      have a := (mem_filter.mp hi).2
      have b := (mem_filter.mp hj).2
      unfold wanted at a b
      apply Nat.mul_self_inj.mp
      omega
    · intro z hz
      obtain ⟨hz, s, he⟩ := mem_filter.mp hz
      have hl := mem_range.mp hz
      have sl : s < 57 := by
        by_contra! hn
        have := Nat.mul_self_le_mul_self hn
        omega
      exact ⟨s, mem_filter.mpr ⟨mem_range.mpr sl, by unfold wanted; omega⟩, by omega⟩
  rw [eq, Z]
  exact Nat.ModEq.sum fun _ _ => unitAt_spec _

theorem line_spec (b k : ℕ) (hb : b < 10) (hk : k < 142) :
    line b k ≡ A (b+10*k) * Z (b+10*k) [MOD modN] := by
  have h := (rows_spec b k hb).mul (zs_spec (b+10*k) (by omega))
  unfold line
  dsimp only
  split
  · have hz : zs (b+10*k) 57 = 0 := eq_of_beq (by assumption)
    rw [hz, mul_zero] at h
    exact h
  · exact (Nat.mod_modEq _ modN).trans h

theorem lane_sum (b m : ℕ) : lane b m = ∑ k ∈ range m, line b k := by
  induction m with
  | zero => simp [lane]
  | succ k ih => rw [lane, sum_range_succ, ih]

theorem all_sum (m : ℕ) : allLanes m = ∑ b ∈ range m, lane b 142 := by
  induction m with
  | zero => simp [allLanes]
  | succ b ih => rw [allLanes, sum_range_succ, ih]

theorem all_spec : allLanes 10 ≡ ∑ r ∈ range 1420, A r * Z r [MOD modN] := by
  rw [all_sum]
  have e : (∑ r ∈ range 1420, A r * Z r) =
      ∑ b ∈ range 10, ∑ k ∈ range 142, A (b+10*k) * Z (b+10*k) := by
    let g := fun p : ℕ × ℕ => A (p.1+10*p.2) * Z (p.1+10*p.2)
    rw [← show (∑ p ∈ range 10 ×ˢ range 142, g p) = _ from sum_product _ _ g]
    symm
    refine sum_bij (fun p _ => p.1+10*p.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      simp only [mem_product, mem_range] at hp ⊢
      omega
    · intro p hp q hq h
      simp only [mem_product, mem_range] at hp hq
      exact Prod.ext (by omega) (by omega)
    · intro r hr
      have l := mem_range.mp hr
      exact ⟨(r%10,r/10), by simp only [mem_product, mem_range]; omega, by dsimp; omega⟩
  rw [e]
  apply Nat.ModEq.sum
  intro b hb
  rw [lane_sum]
  exact Nat.ModEq.sum fun k hk => line_spec b k (mem_range.mp hb) (mem_range.mp hk)

theorem ws_spec (n : ℕ) : ws n ≡ ∑ w ∈ range n, B^(w^2) [MOD modN] := by
  induction n with
  | zero => rw [ws, range_zero, sum_empty]
  | succ w ih =>
    rw [ws, sum_range_succ, sq]
    exact ih.add (unitAt_spec _)

end Rep135

namespace Rep135
open Finset

variable {α : Type} (s : Finset α) (f : α → ℕ)

def multiplicity (p : ℕ) : ℕ := (s.filter (fun t => f t = p)).card

-- Reindex the sum by the lengths up to a fixed place.
theorem grouping (p : ℕ) :
    (∑ t ∈ s, B^(f t)) ≡ ∑ j ∈ range (p+1), B^j * multiplicity s f j
      [MOD B^(p+1)] := by
  have e := sum_fiberwise_eq_sum_filter' s (range (p+1)) f (fun j => B^j)
  have h : (∑ j ∈ range (p+1), B^j * multiplicity s f j) =
      ∑ t ∈ s with f t ∈ range (p+1), B^(f t) := by
    rw [← e]
    apply sum_congr rfl
    intro j _
    simp [multiplicity, mul_comm]
  rw [h, sum_filter]
  apply Nat.ModEq.sum
  intro t _
  split
  · rfl
  · apply Nat.modEq_zero_iff_dvd.mpr
    apply pow_dvd_pow
    simp only [mem_range] at *
    omega

theorem low_bound (p : ℕ) (h : ∀ j < p, multiplicity s f j < B) :
    ∑ j ∈ range p, B^j * multiplicity s f j < B^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    have e := ih (fun j hj => h j (by omega))
    have c := Nat.mul_le_mul_left (B^p) (h p (Nat.lt_succ_self p))
    rw [Nat.mul_succ] at c
    rw [sum_range_succ, pow_succ]
    omega

def slot (v p : ℕ) := (v >>> (width*p)) % B

theorem read_slot {v p : ℕ} (he : v ≡ ∑ t ∈ s, B^(f t) [MOD modN])
    (hp : p ≤ cap) (hb : ∀ j ≤ cap, multiplicity s f j < B) :
    slot v p = multiplicity s f p := by
  have hd : B^(p+1) ∣ modN := by rw [modulus_eq]; exact pow_dvd_pow B (by omega)
  have hx := (he.of_dvd hd).trans (grouping s f p)
  have small := low_bound s f p (fun j hj => hb j (by omega))
  have hm := hb p hp
  have hpow : 0 < B^p := Nat.pow_pos base_pos
  rw [sum_range_succ] at hx
  have high : (∑ j ∈ range p, B^j * multiplicity s f j) +
      B^p * multiplicity s f p < B^p * B := by
    have c := Nat.mul_le_mul_left (B^p) hm
    rw [Nat.mul_succ] at c
    omega
  have hdv : v % (B^p*B) = (∑ j ∈ range p, B^j * multiplicity s f j) +
      B^p * multiplicity s f p := by
    unfold Nat.ModEq at hx
    rw [pow_succ, Nat.mod_eq_of_lt high] at hx
    exact hx
  rw [slot, Nat.shiftRight_eq_div_pow, pow_mul]
  change v / B^p % B = _
  rw [← Nat.mod_mul_right_div_self, hdv, Nat.add_mul_div_left _ _ hpow,
    Nat.div_eq_of_lt small, zero_add]

end Rep135

namespace Rep135
open Finset

variable (R : ℕ)

def part (u : (ℕ × ℕ × ℕ)) := u.1^2 + u.2.1^2 + u.2.2^2

def index (u : (ℕ × ℕ × ℕ)) := u.1 + 3*u.2.1

def triples : Finset (ℕ × ℕ × ℕ) :=
  (range R ×ˢ range R ×ˢ range 355).filter fun u =>
    index u < R ∧ IsSquare (index u + 5*u.2.2)

def box := (triples R) ×ˢ range 355
def energy (u : (ℕ × ℕ × ℕ) × ℕ) := part u.1 + u.2^2

set_option maxRecDepth 2200 in
theorem fixed_index (r : ℕ) (hr : r < R) :
    A r * Z r = ∑ u ∈ (triples R) with index u = r, B^(part u) := by
  let g := fun p : ℕ × ℕ => B^((r-3*p.1)^2+p.1^2) * B^(p.2^2)
  have e : A r * Z r = ∑ p ∈ range (r/3+1) ×ˢ Zset r, g p := by
    rw [A, Z, sum_mul_sum, sum_product]
  rw [e]
  refine sum_bij (fun p _ => (r-3*p.1, p.1, p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨y,z⟩ hp
    simp only [mem_filter, triples, Zset, mem_product, mem_range] at hp ⊢
    dsimp only [index]
    rw [show r-3*y+3*y = r by omega]
    exact ⟨⟨⟨by omega, by omega, hp.2.1⟩, hr, hp.2.2⟩, rfl⟩
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ h
    exact congrArg Prod.snd h
  · rintro ⟨x,y,z⟩ hu
    simp only [mem_filter, triples, mem_product, mem_range] at hu
    dsimp only [index] at hu
    obtain ⟨⟨⟨_, _, hz⟩, _, hsq⟩, eq⟩ := hu
    rw [eq] at hsq
    exact ⟨(y,z), mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),
      mem_filter.mpr ⟨mem_range.mpr hz, hsq⟩⟩, by dsimp; rw [show r-3*y = x by omega]⟩
  · rintro ⟨y,z⟩ _
    exact (pow_add B ((r-3*y)^2+y^2) (z^2)).symm

set_option maxRecDepth 2200 in
theorem meaning {x : ℕ} (spec : x ≡ ∑ r ∈ range R, A r * Z r [MOD modN]) : x * ws 355 ≡ ∑ u ∈ (box R), B^(energy u) [MOD modN] := by
  have toRange : ∀ u ∈ (triples R), index u ∈ range R :=
    by
      intro t ht
      unfold triples at ht
      rw [mem_filter] at ht
      exact mem_range.mpr ht.2.1
  have e : (∑ r ∈ range R, A r * Z r) = ∑ u ∈ (triples R), B^(part u) := by
    rw [← sum_fiberwise_of_maps_to toRange (fun u => B^(part u))]
    exact sum_congr rfl fun i hi => fixed_index R i (mem_range.mp hi)
  have op : (∑ u ∈ (box R), B^(energy u)) =
      (∑ r ∈ range R, A r * Z r) * (∑ w ∈ range 355, B^(w^2)) := by
    rw [e, sum_mul_sum]
    unfold box
    rw [sum_product]
    simp only [energy, pow_add]
  rw [op]
  exact spec.mul (ws_spec 355)

-- This is exactly the triple set in step H1.
def targets (p : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range (p.sqrt+1) ×ˢ range (p.sqrt+1) ×ˢ range (p.sqrt+1)).filter fun t =>
    part t ≤ p ∧ IsSquare (p-part t) ∧ IsSquare (index t + 5*t.2.2)

theorem bounds (p : ℕ) (hp : p ≤ cap) : p.sqrt < 355 := by
  exact Nat.sqrt_lt.mpr (lt_of_le_of_lt hp (by decide))

theorem coord {a d : ℕ} (h : a^2 ≤ d) : a ≤ d.sqrt :=
  Nat.le_sqrt.mpr (by simpa [sq] using h)

set_option maxRecDepth 2200 in
theorem count (hR : 1420 ≤ R) (p : ℕ) (hp : p ≤ cap) :
    multiplicity (box R) energy p = (targets p).card := by
  unfold multiplicity
  refine card_bij (fun u _ => u.1) ?_ ?_ ?_
  · rintro ⟨⟨x,y,z⟩,w⟩ hu
    simp only [box, triples, targets, mem_filter, mem_product, mem_range] at hu ⊢
    dsimp only [energy, part, index] at hu ⊢
    obtain ⟨⟨⟨_, _, hsq⟩, _⟩, he⟩ := hu
    refine ⟨⟨Nat.lt_succ_of_le (coord (by omega)), Nat.lt_succ_of_le (coord (by omega)),
      Nat.lt_succ_of_le (coord (by omega))⟩, by omega, ⟨w, ?_⟩, hsq⟩
    rw [← sq]
    omega
  · rintro ⟨u,w⟩ hu ⟨v,j⟩ hv h
    change u = v at h
    rw [mem_filter] at hu hv
    have e := hu.2
    have d := hv.2
    simp only [energy, sq] at e d
    rw [h] at e
    have wj := Nat.mul_self_inj.mp (show w*w = j*j by omega)
    exact Prod.ext h wj
  · rintro ⟨x,y,z⟩ hu
    simp only [targets, mem_filter, mem_product, mem_range] at hu
    dsimp only [index, part] at hu
    obtain ⟨⟨hx,hy,hz⟩, hl, ⟨w, hw⟩, hs⟩ := hu
    have hm := bounds p hp
    have he : x^2+y^2+z^2+w^2=p := by rw [sq w]; omega
    have wl := coord (show w^2 ≤ p by omega)
    refine ⟨((x,y,z),w), ?_, rfl⟩
    simp only [box, triples, mem_filter, mem_product, mem_range]
    dsimp only [energy, part, index]
    exact ⟨⟨⟨⟨by omega, by omega, by omega⟩, by omega, hs⟩, by omega⟩, he⟩

theorem small (hR : 1420 ≤ R) (p : ℕ) (hp : p ≤ cap) : multiplicity (box R) energy p < B := by
  rw [count R hR p hp, targets]
  apply lt_of_le_of_lt (card_filter_le _ _)
  rw [card_product, card_product, card_range]
  have m := bounds p hp
  have h : p.sqrt+1 ≤ 355 := by omega
  exact lt_of_le_of_lt (Nat.mul_le_mul h (Nat.mul_le_mul h h)) (by decide)

theorem recover_aux (hR : 1420 ≤ R) {x : ℕ}
    (spec : x ≡ ∑ r ∈ range R, A r * Z r [MOD modN]) {p : ℕ} (hp : p ≤ cap) :
    slot (product x (ws 355)) p = (targets p).card :=
  (read_slot (box R) energy (meaning R spec) hp (small R hR)).trans (count R hR p hp)

theorem recover_count {p : ℕ} (hp : p ≤ cap) :
    slot expansion p = (targets p).card :=
  recover_aux 1420 le_rfl all_spec hp

end Rep135

namespace Rep135

-- Only p ≤ 125539 is used. Thus division by 2 through 354 suffices.
def trial (p : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => (decide (p < (k+2)*(k+2)) || p%(k+2) != 0) && trial p k

theorem trial_spec {p k : ℕ} (ht : trial p k = true) :
    ∀ m : ℕ, 2 ≤ m → m ≤ k+1 → m*m ≤ p → ¬ m ∣ p := by
  induction k with
  | zero => intro m hm hk; omega
  | succ k ih =>
    rw [trial, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at ht
    intro m hm hk he
    rcases Nat.eq_or_lt_of_le hk with rfl | lt
    · exact fun hd => ht.1.elim (fun h => Nat.not_lt_of_ge he h) (fun h => h (Nat.mod_eq_zero_of_dvd hd))
    · exact ih ht.2 m hm (by omega) he

def examine (v start : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, table =>
    let p := table%131072
    decide (2 ≤ p ∧ p ≤ cap) && trial p 353 && (slot v p == start+k) &&
      examine v start k (table/131072)

theorem examine_spec {v start m t : ℕ} (ht : examine v start m t = true) :
    ∀ n : ℕ, start ≤ n → n < start+m →
      ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot v p = n := by
  induction m generalizing t with
  | zero => intro n hn hi; omega
  | succ m ih =>
    rw [examine] at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
    obtain ⟨⟨⟨⟨hp,hu⟩, ht⟩, eq⟩, rest⟩ := ht
    intro n hn hi
    by_cases en : n = start+m
    · refine ⟨t%131072, Nat.prime_def_le_sqrt.mpr ⟨hp, ?_⟩, hu, eq.trans en.symm⟩
      intro a ha hy
      have up := Nat.sqrt_lt.mpr (show t%131072 < 355*355 from hu.trans_lt (by decide))
      exact trial_spec ht a ha (by omega) (Nat.le_sqrt.mp hy)
    · exact ih rest n hn (by omega)

end Rep135

namespace Rep135

-- Blocks of prime witnesses in base 2^17, lowest count first in print.

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 60000 in
def table16 : PLift (examine hint 16 100
    0xe6803c40322026500a8806c402c2024100e980d7c06ee0269018980964047202f9014080cdc05420359026080dc40886050901e88164c0892070901d08120407720529020c81b4c0b020821044181844095206f103e182c440d420923035c825ac10b208e1063b81d8410a20c8304348252414720bb9047c8344c12e20ac106e3831cc144209d905f4830c41ce210e705788368c1ece0be1064484a5c2eee0ef9084883ca41af20fe9075c84acc25721181083483ac421e61231089c84d0c1fa212c10828851c4188210f10a888559c2fe614b1 = true) :=
  ⟨by decide +kernel⟩

theorem part16 : ∀ n : ℕ, 16 ≤ n → n < 116 →
    ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot hint p = n :=
  examine_spec table16.down

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 60000 in
def table116 : PLift (examine hint 116 100
    0x86085b4c309216690bf4876cc2452161909ec8728c2c121a210aa08a97c317216330b6c873e436b2226311a985ee43b6e17410e398844c32921bd10cc086ae4335217c90ea087d9c34221c990f3887e643d1220290e408822443821d09126c885643e92220910348c98c4a321de112c989f8c404e251310f8888843b322ec318fb8b50c461225311410887a44bb21fe114248b74c4162235117c18b81c4cb224a114d0894044e322da114f48ba5c446223f913648b15c54e6313915d18b2045fa2285117d98b0e4680230791b718c50c6b022d71 = true) :=
  ⟨by decide +kernel⟩

theorem part116 : ∀ n : ℕ, 116 ≤ n → n < 216 →
    ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot hint p = n :=
  examine_spec table116.down

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 60000 in
def table216 : PLift (examine hint 216 100
    0x188c8be045cf230011c948bac48062317318688afe462c232f916708b1645c32387119048c0a4cf56341918908db446f522e011de88f6448bee42231e448dd2476423be11ad08e10479e23b391acc8d54482b240f71e088f7049c2e3d7922bb8fa847c4654b31ff88fd647c123d191e38902c474f24de12178902a4a0e2456121308fe44a7063e81233c911648f623f7929b193b5c8da64061209090ea4881249e1237c91aa487e24ec1285b934a4a88254a92940915049a824b312814939e49f224cf123f092a0490f2481927a492284a3425219 = true) :=
  ⟨by decide +kernel⟩

theorem part216 : ∀ n : ℕ, 216 ≤ n → n < 316 →
    ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot hint p = n :=
  examine_spec table216.down

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 60000 in
def table316 : PLift (examine hint 316 100
    0x28a492fc490025633318b9428493a65da32b1c976a4d0e251c12df89745ca70251b92d0894624a73269432be8945c4b5425e4929a09808cc7665aa937f198d04bb825a2932f197884caa658f1331896f24bf4268692f8497144c3c260792f1c9910ccd1265213b7898f04e30673613ea99be8cd16257892c54985e4dd025c09306c97b64c5d26251341c97344ddd27489369c9a704ba82a6bb3d8c9d684dec279a33ce49ea4cf3b27f31329ca120ce3a26ca938489bc44f362677934809af84dac275b936509c5a4ddf296d334089cc84e8726949 = true) :=
  ⟨by decide +kernel⟩

theorem part316 : ∀ n : ℕ, 316 ≤ n → n < 416 →
    ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot hint p = n :=
  examine_spec table316.down

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 60000 in
def table416 : PLift (examine hint 416 100
    0x3bf49bfa4d6228ba9417c9c844f2d27c493b909f4252406a3af3dd49f064f76697873a589d9a523b27e7147b89f9e50f4283693c50a08c4f862799144289ee84f0b2941345d1a3f2515a26c293bc0a314d23928ff94c94a290506a29ac740aca12a509e286094920a2f6523f299914874a2b05190299314950a2c8512a27d395268a5f65316295e944c0a3645127296a94f59a454534c29fb34ac4a39a513a2a0f3495ca3ac54222886143b8a224536b2a23143aca57e55622b2a95114aa96523e29cc14e80a758533e2922155dca944553b296d1 = true) :=
  ⟨by decide +kernel⟩

theorem part416 : ∀ n : ℕ, 416 ≤ n → n < 516 →
    ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot hint p = n :=
  examine_spec table416.down

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 60000 in
def table516 : PLift (examine hint 516 100
    0x52d1aa6c588e6c2894ba4a6a4541e2a3f14ca4abb8d2e72a6c95460a97654a5299414694ac3a53762b381485ca62e561c2b9a15154a85054bd2a6515738afb9d5052a9316471adac58442a3e170bba73a572a2b6595858ac1a56f22aed156d0b036537f2a3495c1cb2c5d3a62b93973a3ab9655cc2c69161f1aab255952bc9954e0ac9a53d02bac15900aa2a5b452c9895fd0ac1055272acd95ff0b246559c2c9795f3cb00a55bf2ac3965b8afdc5bd06cf8968a0b590d9222f97759f0aca058cb2d721647cb0405a9c2b9d167e8b126582f2dc27 = true) :=
  ⟨by decide +kernel⟩

theorem part516 : ∀ n : ℕ, 516 ≤ n → n < 616 →
    ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot hint p = n :=
  examine_spec table516.down

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 60000 in
def table616 : PLift (examine hint 616 100
    0x7269b5c25cfd2d2615e70b3de596b2f2a75eb0b38859592de41707cb37c5a962cbb97379b4a25aab2c5a15db0bb98d9ec2ca016a7cb20a5b772f78767d4b7b45b1d2d7b168d8c001dbc32d9916d64bb0a5c5830573720cbefcdb892e6397340bc3a5d372c3116b18b5225ab82eee16e1cb69460c0ef8816e30b82e5f2e2ea117098baf05cc133a577224bd485cec2d2f170e8c7445bf32db1188a3b45a5eea2e189750cbf1061c8ef4a98328b6285ee62efe96e54b67c5d602f9a98000c4385ef22f9417c68bc1c5c0e2e7897c38b89e6d86ef689 = true) :=
  ⟨by decide +kernel⟩

theorem part616 : ∀ n : ℕ, 616 ≤ n → n < 716 →
    ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot hint p = n :=
  examine_spec table616.down

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 60000 in
def table716 : PLift (examine hint 716 100
    0x7310bb445ebf2ed5980c4b7fc5e572e9698910c9a9dd8d2ec21a0c1c03c5dfc2eb318be8bf666247310b1966cbf165f8f302718204c2e25f7632469824cc1085ef0307a19dd1c3da62d7314b98654c0d2634f313517778c3dce54030439827cc41a613930e7191a0bca061e333b899108bd4a60bd31ba985bcfa2fe2b630e498520cf55e8d6f264983e8c5e46364332418760cc79e31031b318c9cc2ae62bb309798864c4ce61d1312998a00c57e61ef322718d48c4e265f23252190eccd2de4ca741d386e8c49a6594308d98a60ce466627328a1 = true) :=
  ⟨by decide +kernel⟩

theorem part716 : ∀ n : ℕ, 716 ≤ n → n < 816 →
    ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot hint p = n :=
  examine_spec table716.down

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 60000 in
def table816 : PLift (examine hint 816 100
    0x8a38c1d461b133a99a328cabe625633b499ce4ce5a624c324b18b20c8be64ba311e9b8a9c7a668cd33c219bdcc4e0658933ea18fe4cc0669aa72cf19768ddf4e80b337299d88c9c865c733561a3d0da7c657d3288990f0d8e66c6c3689797b8d0a064c333bd195c0cb90689234c39a088cfd86ac033c91a154cc386b2034ad9b889d00467e333df9a790d3046a5c35a91a62cd6da672a31fd1a190d1a667b0345d9aac4d2f8686d38197a44cce4c68d735e399f48d6e86b6535661a698dc3a695d35911a3a0e515ec0136343a800df70687c36c99 = true) :=
  ⟨by decide +kernel⟩

theorem part816 : ∀ n : ℕ, 816 ≤ n → n < 916 →
    ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot hint p = n :=
  examine_spec table816.down

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 60000 in
def table916 : PLift (examine hint 916 85
    0x160699ee4d28a6e3735841a848d9b86ade368d1a79cd4d26a77355b9ad28dc3868e635fe9a668e874ed8c357c1b108d6f4699038581b57cd8326cb734bb1ac70da907516f6ab1d164d99a6f3c341d9b91cd2d26fdf352c9b93cdc507bf878659a8b0decc6d7535bb9c119fa98f15c363f9c0fce0406bb6372a9c879d7b46fbe374a9b5a4d53c6eaa38fc1be2cdbbc6c5a39939b5a0e4f86e64373b1b3c0de246fb1373c9dfd0e10c71e9374d1ccc8e82e6c5b37ab9 = true) :=
  ⟨by decide +kernel⟩

theorem part916 : ∀ n : ℕ, 916 ≤ n → n < 1001 →
    ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot hint p = n :=
  examine_spec table916.down

theorem witnesses (n : ℕ) (hl : 16 ≤ n) (hu : n ≤ 1000) :
    ∃ p : ℕ, p.Prime ∧ p ≤ cap ∧ slot hint p = n := by
  by_cases h16 : n < 116
  · exact part16 n hl h16
  by_cases h116 : n < 216
  · exact part116 n (by omega) h116
  by_cases h216 : n < 316
  · exact part216 n (by omega) h216
  by_cases h316 : n < 416
  · exact part316 n (by omega) h316
  by_cases h416 : n < 516
  · exact part416 n (by omega) h416
  by_cases h516 : n < 616
  · exact part516 n (by omega) h516
  by_cases h616 : n < 716
  · exact part616 n (by omega) h616
  by_cases h716 : n < 816
  · exact part716 n (by omega) h716
  by_cases h816 : n < 916
  · exact part816 n (by omega) h816
  exact part916 n (by omega) (by omega)

end Rep135

open Rep135

theorem OMA.solution : OMA.R_oeis_a276533_R1.H1 := by
  intro n hl hu
  obtain ⟨p, hp, hc, he⟩ := witnesses n hl hu
  refine ⟨p, hp, ?_⟩
  change (targets p).card = n
  exact (recover_count hc).symm.trans ((congrArg (fun a => slot a p) expansion_eq).trans he)
