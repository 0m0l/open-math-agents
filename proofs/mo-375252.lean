import OMAStatements.S_mo_375252
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Central

/-! The subsequence n=(6s)^3 separates the length ratio from one. Binomial smoothing and two integer barriers control all touched sites. -/

namespace DirectedSandpile

def scatter : Nat → List Nat → List Nat
  | carry, [] => [carry]
  | carry, x :: xs => (carry + x / 2) :: scatter (x / 2) xs

def next (row : List Nat) := scatter 0 row

def layers (r : List Nat) : Nat → List Nat
  | 0 => r
  | t + 1 => next (layers r t)

abbrev Counts := Nat → Nat → Nat

/-- Number of chips that have ever arrived at a site after firing counts u. -/
def influx (n : Nat) (u : Counts) : Counts
  | 0, 0 => n
  | 0, _+1 => 0
  | t+1, 0 => u t 0
  | t+1, j+1 => u t j + u t (j+1)

def odometer (n : Nat) : Counts := fun t j => (layers [n] t).getD j 0 / 2

theorem scatter_first (c : Nat) (r : List Nat) :
    (scatter c r).getD 0 0 = c + r.getD 0 0 / 2 := by
  cases r <;> simp [scatter]

theorem scatter_succ (r : List Nat) (c j : Nat) :
    (scatter c r).getD (j+1) 0 = r.getD j 0 / 2 + r.getD (j+1) 0 / 2 := by
  induction r generalizing j c with
  | nil => simp [scatter]
  | cons x xs ih =>
    cases j with
    | zero => exact scatter_first (x / 2) xs
    | succ j => simpa only [scatter, List.getD_cons_succ] using ih (x / 2) j

theorem arrivals (n t j : Nat) :
    influx n (odometer n) t j = (layers [n] t).getD j 0 := by
  cases t with
  | zero => cases j <;> simp [layers, influx]
  | succ t =>
    cases j with
    | zero =>
      change (layers [n] t).getD 0 0 / 2 = (scatter 0 (layers [n] t)).getD 0 0
      rw [scatter_first, Nat.zero_add]
    | succ j => exact (scatter_succ (layers [n] t) 0 j).symm

end DirectedSandpile

namespace DirectedSandpile.Width

/-- Counts extended to signed horizontal coordinates, so the update also
holds at the two edges of the quadrant. -/
def fires (n : ℕ) : ℕ → ℤ → ℕ
  | 0, x => if x = 0 then n / 2 else 0
  | t + 1, x => (fires n t (x - 1) + fires n t x) / 2

theorem fires_negative (n t : ℕ) (x : ℤ) (hx : x < 0) : fires n t x = 0 := by
  induction t generalizing x with
  | zero => simp [fires, ne_of_lt hx]
  | succ t ih => simp [fires, ih x hx, ih (x-1) (by omega)]

theorem fires_eq_odometer (n t j : ℕ) : fires n t j = odometer n t j := by
  induction t generalizing j with
  | zero => cases j <;> simp [fires, odometer, layers] <;> omega
  | succ t ih =>
    change _ = (layers [n] (t+1)).getD j 0 / 2
    rw [← arrivals]
    cases j with
    | zero =>
      simp [fires, fires_negative n t (-1) (by decide), influx]
      exact congrArg (· / 2) (ih 0)
    | succ j =>
      simp only [fires, Nat.cast_succ, add_sub_cancel_right, influx, ih j]
      exact congrArg (fun a => (odometer n t j + a) / 2) (ih (j+1))

theorem reflect (n t : ℕ) (x : ℤ) : fires n t (t - x) = fires n t x := by
  induction t generalizing x with
  | zero => simp [fires]
  | succ t ih =>
    simp only [fires, Nat.cast_succ]
    rw [show (t : ℤ) + 1 - x - 1 = t - x by omega, ih,
        show (t : ℤ) + 1 - x = t - (x - 1) by omega, ih, Nat.add_comm]

/-- Comparing two sites on opposite sides or on the right of the center. -/
theorem closer (n t : ℕ) (a b : ℤ) (hab : a ≤ b) (hr : (t : ℤ) ≤ a + b) :
    fires n t b ≤ fires n t a := by
  induction t generalizing a b with
  | zero =>
    by_cases hb : b = 0
    · have ha : a = 0 := by omega
      simp [ha, hb]
    · simp [fires, hb]
  | succ t ih =>
    rcases eq_or_lt_of_le hab with h | h
    · simp [h]
    · have left := ih (a - 1) b (by omega) (by omega)
      have right := ih a (b - 1) (by omega) (by omega)
      simp only [fires]
      omega

/-- Every diagonal contains at most half the initial mass in firings. -/
theorem row_cap (n t : ℕ) (s : Finset ℤ) : ∑ x ∈ s, fires n t x ≤ n / 2 := by
  induction t generalizing s with
  | zero =>
    simp only [fires, Finset.sum_ite_eq'] 
    split <;> omega
  | succ t ih =>
    let shift : ℤ ↪ ℤ := ⟨fun x => x - 1, fun a b h => by
      change a - 1 = b - 1 at h
      omega⟩
    have left := ih (s.map shift)
    rw [Finset.sum_map] at left
    change (∑ x ∈ s, fires n t (x-1)) ≤ n / 2 at left
    have double : 2 * (∑ x ∈ s, fires n (t+1) x) ≤
        (∑ x ∈ s, fires n t (x-1)) + ∑ x ∈ s, fires n t x := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun x _ => by simp only [fires]; omega)
    have right := ih s
    omega

def triangle : ℕ → ℕ
  | 0 => 0
  | m+1 => triangle m + (m+1)

theorem twice_triangle (m : ℕ) : 2 * triangle m = m * (m+1) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [triangle, Nat.mul_add, ih]; ring

theorem triangle_barrier (s : ℤ) :
    (triangle (s+1).toNat + triangle (s-1).toNat) / 2 ≤ triangle s.toNat := by
  by_cases hp : 0 < s
  · let a := (s - 1).toNat
    have e : s.toNat = a+1 := by dsimp [a]; omega
    have f : (s+1).toNat = a+1+1 := by dsimp [a]; omega
    rw [e, f]
    change (triangle (a+1+1) + triangle a) / 2 ≤ triangle (a+1)
    simp only [triangle]
    omega
  · by_cases hz : s = 0
    · subst s; decide
    · have h₁ : (s+1).toNat = 0 := by omega
      have h₂ : (s-1).toNat = 0 := by omega
      simp [h₁, h₂, triangle]

lemma boundary_bound (n k t : ℕ) (x : ℤ) (hsize : n ≤ k^3)
    (hx : 2*x - t = k) : fires n t x ≤ triangle k := by
  let s := Finset.Icc ((t : ℤ)-x) x
  have m := row_cap n t s
  have mono : s.card * fires n t x ≤ ∑ j ∈ s, fires n t j := calc
    _ = ∑ _ ∈ s, fires n t x := by simp
    _ ≤ _ := Finset.sum_le_sum fun j hj => by
      have e := Finset.mem_Icc.mp hj
      exact closer n t j x e.2 (by omega)
  have card : s.card = k+1 := by
    change (Finset.Icc ((t : ℤ)-x) x).card = k+1
    rw [Int.card_Icc]; omega
  rw [card] at mono
  have level : 2 * ((k+1) * fires n t x) ≤ n := by omega
  have num : k^3 ≤ (k+1) * (2 * triangle k) := by
    rw [twice_triangle]
    nlinarith [Nat.zero_le (k*k)]
  have h : (k+1) * (2 * fires n t x) ≤ (k+1) * (2 * triangle k) := by
    calc
      _ = 2 * ((k+1) * fires n t x) := by ring
      _ ≤ _ := level.trans (hsize.trans num)
  have h' := Nat.le_of_mul_le_mul_left h (by omega)
  omega

theorem boundary_comparison (n k t : ℕ) (hsize : n ≤ k^3) (hk : 0 < k)
    (x : ℤ) (hx : (k : ℤ) ≤ 2*x-t) :
    fires n t x ≤ triangle ((2*k : ℤ) - (2*x-t)).toNat := by
  induction t generalizing x with
  | zero =>
    have hx' : x ≠ 0 := by omega
    simp [fires, hx']
  | succ t ih =>
    by_cases he : 2*x - (t+1 : ℕ) = k
    · rw [he]
      have h : ((2*k : ℤ) - k).toNat = k := by omega
      rw [h]
      exact boundary_bound n k (t+1) x hsize he
    · let s : ℤ := 2*k - (2*x - (t+1 : ℕ))
      have l := ih (x-1) (by omega)
      have r := ih x (by omega)
      have sl : (2*k : ℤ) - (2*(x-1)-t) = s+1 := by dsimp [s]; omega
      have sr : (2*k : ℤ) - (2*x-t) = s-1 := by dsimp [s]; omega
      rw [sl] at l
      rw [sr] at r
      exact (Nat.div_le_div_right (Nat.add_le_add l r)).trans (triangle_barrier s)

theorem no_fire_right (n k t : ℕ) (hsize : n ≤ k^3) (hk : 0 < k)
    (x : ℤ) (hx : (2*k : ℤ) ≤ 2*x-t) : fires n t x = 0 := by
  have h := boundary_comparison n k t hsize hk x (by omega)
  have e : ((2*k : ℤ) - (2*x-t)).toNat = 0 := by omega
  simpa [e, triangle] using h

theorem fire_inside (n k t : ℕ) (hsize : n ≤ k^3) (hk : 0 < k)
    (x : ℤ) (hx : 0 < fires n t x) : -(2*k : ℤ) < 2*x-t ∧ 2*x-t < 2*k := by
  constructor
  · by_contra! bad
    have h := no_fire_right n k t hsize hk (t-x) (by omega)
    rw [reflect] at h
    omega
  · by_contra! bad
    have h := no_fire_right n k t hsize hk x bad
    omega

/-- Every touched site of the actual directed quadrant sandpile lies within
transverse distance 2k, as soon as n ≤ k³ and k ≥ 1. -/
theorem touched_inside (n k t j : ℕ) (hsize : n ≤ k^3) (hk : 0 < k)
    (hit : 0 < influx n (odometer n) t j) :
    -(2*k : ℤ) ≤ 2*j-t ∧ 2*j-t ≤ 2*k := by
  cases t with
  | zero =>
    cases j with
    | zero => omega
    | succ j => simp [influx] at hit
  | succ t =>
    cases j with
    | zero =>
      change 0 < odometer n t 0 at hit
      rw [← fires_eq_odometer] at hit
      have bounds := fire_inside n k t hsize hk _ hit
      omega
    | succ j =>
      change 0 < odometer n t j + odometer n t (j+1) at hit
      rw [← fires_eq_odometer, ← fires_eq_odometer] at hit
      by_cases hp : 0 < fires n t j
      · have bounds := fire_inside n k t hsize hk _ hp
        omega
      · have hp' : 0 < fires n t (j+1 : ℕ) := by omega
        have bounds := fire_inside n k t hsize hk _ hp'
        omega

end DirectedSandpile.Width

namespace DirectedSandpile.Length

def hits (n t j : ℕ) := influx n (odometer n) t j

theorem odo (n t j : ℕ) : odometer n t j = hits n t j / 2 := by
  unfold hits odometer
  rw [← arrivals]
  rfl

theorem kernel (n t j : ℕ) :
    2 ^ t * hits n t j ≤ n * t.choose j := by
  induction t generalizing j with
  | zero => cases j <;> simp [hits, influx]
  | succ t ih =>
    cases j with
    | zero =>
      change 2 ^ (t+1) * odometer n t 0 ≤ _
      rw [odo, pow_succ, Nat.mul_assoc]
      have prev := ih 0
      simp only [Nat.choose_zero_right, Nat.mul_one] at prev ⊢
      exact (Nat.mul_le_mul_left _ (by omega : 2 * (hits n t 0 / 2) ≤ hits n t 0)).trans prev
    | succ j =>
      change 2 ^ (t+1) * (odometer n t j + odometer n t (j+1)) ≤ _
      rw [odo, odo, pow_succ, Nat.mul_assoc, Nat.choose_succ_succ]
      have halves : 2 * (hits n t j / 2 + hits n t (j+1) / 2) ≤ hits n t j + hits n t (j+1) := by omega
      calc
        _ ≤ 2 ^ t * (hits n t j + hits n t (j+1)) := Nat.mul_le_mul_left _ halves
        _ ≤ _ := by simpa only [Nat.mul_add] using Nat.add_le_add (ih j) (ih (j+1))

/-- An elementary central-binomial estimate, sharp enough to separate the limiting
length ratio from one.  Squaring keeps all arithmetic in the natural numbers. -/
theorem central (m : ℕ) : (3*m+1) * (Nat.centralBinom m)^2 ≤ (4 ^ m)^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have fac : (3*(m+1)+1) * (2*(2*m+1))^2 ≤ (m+1)^2 * 16 * (3*m+1) := by
      nlinarith
    apply Nat.le_of_mul_le_mul_left (c := (m+1)^2) _ (by positivity)
    calc
      (m+1)^2 * ((3*(m+1)+1) * Nat.centralBinom (m+1)^2) =
          (3*(m+1)+1) * ((m+1)*Nat.centralBinom (m+1))^2 := by ring
      _ = ((3*(m+1)+1) * (2*(2*m+1))^2) * Nat.centralBinom m^2 := by
        rw [Nat.succ_mul_centralBinom_succ]; ring
      _ ≤ ((m+1)^2 * 16 * (3*m+1)) * Nat.centralBinom m^2 := Nat.mul_le_mul_right _ fac
      _ = ((m+1)^2 * 16) * ((3*m+1) * Nat.centralBinom m^2) := by ring
      _ ≤ ((m+1)^2 * 16) * (4^m)^2 := Nat.mul_le_mul_left _ ih
      _ = (m+1)^2 * (4^(m+1))^2 := by rw [pow_succ 4]; ring

theorem cut_height (n s j : ℕ) (hs : 0 < s) (hn : n ≤ (6*s)^3) :
    odometer n (24*s^2) j ≤ 18*s^2 := by
  let m := 12*s^2
  have time : 24*s^2 = 2*m := by dsimp [m]; ring
  have hsquare : (6*s)^2 ≤ 3*m+1 := by dsimp [m]; nlinarith
  have hc : 6*s * Nat.centralBinom m ≤ 4^m := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [Nat.mul_pow]
    exact (Nat.mul_le_mul_right _ hsquare).trans (central m)
  have hk := (kernel n (2*m) j).trans (Nat.mul_le_mul_left n (Nat.choose_le_centralBinom j m))
  rw [pow_mul, show 2^2 = 4 by decide] at hk
  have hp : 2 * odometer n (2*m) j ≤ hits n (2*m) j := by rw [odo]; omega
  have finalBound : (6*s * 4^m) * (2 * odometer n (2*m) j) ≤ (6*s * 4^m) * (36*s^2) := calc
    _ ≤ (6*s) * (4^m * hits n (2*m) j) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp)
    _ ≤ (6*s) * (n * Nat.centralBinom m) := Nat.mul_le_mul_left _ hk
    _ = n * (6*s * Nat.centralBinom m) := by ring
    _ ≤ (6*s)^3 * 4^m := Nat.mul_le_mul hn hc
    _ = _ := by ring
  have two := Nat.le_of_mul_le_mul_left finalBound (by positivity)
  rw [time]
  omega

/-- A descending slope has neighboring values differing by at most one.
It propagates through the update even at its zero cutoff. -/
lemma ramp_step (n t A : ℕ) (h : ∀ j, odometer n t j ≤ A-j) :
    ∀ j, odometer n (t+1) j ≤ A-j := by
  intro j
  rw [odo]
  cases j with
  | zero =>
    change odometer n t 0 / 2 ≤ _
    have := h 0
    omega
  | succ j =>
    change (odometer n t j + odometer n t (j+1)) / 2 ≤ _
    have h1 := h j
    have h2 := h (j+1)
    omega

lemma ramp_after (n T A : ℕ) (h : ∀ j, odometer n T j ≤ A-j) (k : ℕ) :
    ∀ j, odometer n (T+k) j ≤ A-j := by
  induction k with
  | zero => exact h
  | succ k ih => exact ramp_step n (T+k) A ih

/-- Abstract the transverse estimate so this lemma can be reused with any
verified width bound. The cap is uniform up through n = (6s)^3. -/
theorem horizontal_bound (n s : ℕ) (hs : 0 < s) (hn : n ≤ (6*s)^3)
    (strip : ∀ t j, 0 < hits n t j → 2*j ≤ t+12*s) :
    ∀ t j, 0 < hits n t j → j ≤ 30*s^2+6*s := by
  let T := 24*s^2
  let A := 30*s^2+6*s
  have atCut : ∀ j, odometer n T j ≤ A-j := by
    intro j
    by_cases pos : 0 < odometer n T j
    · have hit : 0 < hits n T j := by rw [odo] at pos; omega
      have w := strip T j hit
      have height := cut_height n s j hs hn
      dsimp [A, T] at *
      omega
    · omega
  intro t j hit
  by_cases early : t ≤ T
  · have w := strip t j hit
    dsimp [T] at early
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, t = (T+k)+1 := ⟨t-T-1, by omega⟩
    cases j with
    | zero => omega
    | succ j =>
      change 0 < odometer n (T+k) j + odometer n (T+k) (j+1) at hit
      have h1 := ramp_after n T A atCut k j
      have h2 := ramp_after n T A atCut k (j+1)
      dsimp [A] at h1 h2
      omega

end DirectedSandpile.Length

namespace SandpileRefutation

open OMA.S_mo_375252

theorem agree (n t j : ℕ) : arrivals n t j = DirectedSandpile.Length.hits n t j := by
  induction t generalizing j with
  | zero => cases j <;> rfl
  | succ t ih =>
    cases j with
    | zero =>
      change arrivals n t 0 / 2 = DirectedSandpile.odometer n t 0
      rw [ih, DirectedSandpile.Length.odo]
    | succ j =>
      change arrivals n t j / 2 + arrivals n t (j+1) / 2 =
        DirectedSandpile.odometer n t j + DirectedSandpile.odometer n t (j+1)
      rw [ih, ih, DirectedSandpile.Length.odo, DirectedSandpile.Length.odo]

lemma outside (n t j : ℕ) (h : t < j) : arrivals n t j = 0 := by
  induction t generalizing j with
  | zero => cases j <;> simp_all [arrivals]
  | succ t ih =>
    cases j with
    | zero => omega
    | succ j => simp [arrivals, ih j (by omega), ih (j+1) (by omega)]

def site (n x y : ℕ) := arrivals n (x+y) x

lemma left_axis (n y : ℕ) : site n 0 (y+1) = site n 0 y / 2 := by
  simp [site, arrivals]

lemma bottom_axis (n x : ℕ) : site n (x+1) 0 = site n x 0 / 2 := by
  simp [site, arrivals, outside n x (x+1) (by omega)]

lemma interior (n x y : ℕ) : site n (x+1) (y+1) =
    site n x (y+1) / 2 + site n (x+1) y / 2 := by
  unfold site
  change arrivals n (x+1+y) x / 2 + arrivals n (x+1+y) (x+1) / 2 = _
  rw [show x+1+y = x+(y+1) by omega]

lemma symmetric (n x y : ℕ) : site n x y = site n y x := by
  induction x generalizing y with
  | zero =>
    induction y with
    | zero => rfl
    | succ y ih => rw [left_axis, bottom_axis, ih]
  | succ x ih =>
    induction y with
    | zero => rw [bottom_axis, left_axis, ih]
    | succ y h =>
      rw [interior, interior n y x, ih (y+1), h]
      exact Nat.add_comm _ _

theorem max_bound (s x y : ℕ) (hs : 0 < s) (hit : touched ((6*s)^3) x y) :
    max x y ≤ 30*s^2+6*s := by
  let n := (6*s)^3
  have stripe : ∀ t j, 0 < DirectedSandpile.Length.hits n t j → 2*j ≤ t+12*s := by
    intro t j hj
    obtain ⟨_, b⟩ := DirectedSandpile.Width.touched_inside n (6*s) t j
      (by rfl) (by omega) hj
    omega
  have ub := DirectedSandpile.Length.horizontal_bound n s hs (by rfl) stripe
  have hh : 0 < site n x y := hit
  have hv : 0 < site n y x := by rwa [symmetric n y x]
  apply max_le
  · apply ub (x+y) x
    rwa [← agree]
  · apply ub (y+x) y
    rwa [← agree]

end SandpileRefutation

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_375252.main) := by
  intro claim
  obtain ⟨N, hN⟩ := claim 4 (by decide)
  let s := N + 2
  have hs : 2 ≤ s := by dsimp [s]; omega
  have hlarge : N ≤ (6*s)^3 := calc
    N ≤ 6*s := by dsimp [s]; omega
    _ ≤ _ := Nat.le_pow (by decide : 0 < 3)
  obtain ⟨l, d, ext, hl, _⟩ := hN ((6*s)^3) hlarge
  obtain ⟨x, y, hit, eq⟩ := ext.2.1
  have b := SandpileRefutation.max_bound s x y (by omega) hit
  rw [eq] at b
  have bl : l ≤ 33*s^2 := by nlinarith [Nat.mul_le_mul_right s hs]
  have hi := Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left bl 3)
  have lo := hl.2
  change 4 * ((6*s)^3)^2 ≤ 5*l^3 at lo
  have pos : 0 < s^6 := by positivity
  nlinarith only [lo.trans hi, pos]
