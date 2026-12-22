import OMAReductions.R_oeis_a236539_R1
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.Data.Int.Fib.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Reduction oeis-a236539.R1.H2.R3 of step oeis-a236539.R1.H2
-- Credit: @RoaringRagnar

/-! Aryan Poonacha's `oeis-a236539.R1.H2.R1` normalizes Heron's
identity to two primitive Pythagorean orientations and gives the lower bound
`j + max 2 (i.gcd j) + 4 ≤ 2*i`. Catalan's identity and the Fibonacci addition
formula then rule out `4*i ≤ 3*j` uniformly in both orientations. -/

namespace OMA.R_oeis_a236539_R1_H2_R3

private theorem fib_square_le (n : ℕ) : (Nat.fib (n + 1)) ^ 2 ≤ Nat.fib (2 * n + 1) := by
  rw [show 2 * n + 1 = n + n + 1 by omega, Nat.fib_add]
  nlinarith only [Nat.zero_le (Nat.fib n * Nat.fib n)]

private theorem fib_sum_le (m n : ℕ) :
    Nat.fib (m + n + 1) ≤ 2 * Nat.fib (m + 1) * Nat.fib (n + 1) := by
  rw [Nat.fib_add]
  have h := Nat.mul_le_mul (Nat.fib_le_fib_succ (n := m)) (Nat.fib_le_fib_succ (n := n))
  nlinarith only [h]

private theorem fourth_le_cubic {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (h : 4 * i ≤ 3 * j) :
    (Nat.fib i) ^ 4 ≤ 4 * (Nat.fib j) ^ 3 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  calc
    Nat.fib (i + 1) ^ 4 = (Nat.fib (i + 1) ^ 2) ^ 2 := by ring
    _ ≤ Nat.fib (2 * i + 1) ^ 2 := Nat.pow_le_pow_left (fib_square_le i) 2
    _ ≤ Nat.fib (2 * (2 * i) + 1) := fib_square_le (2 * i)
    _ ≤ Nat.fib (2 * j + j + 1) := Nat.fib_mono (by omega)
    _ ≤ 2 * Nat.fib (2 * j + 1) * Nat.fib (j + 1) := fib_sum_le (2 * j) j
    _ ≤ 2 * (2 * Nat.fib (j + 1) * Nat.fib (j + 1)) * Nat.fib (j + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by simpa [two_mul] using fib_sum_le j j))
    _ = 4 * Nat.fib (j + 1) ^ 3 := by ring

private theorem fibonacci_mod_four (n : ℕ) : Nat.fib (n + 6) % 4 = Nat.fib n % 4 := by
  rw [show n + 6 = n + 5 + 1 by omega, Nat.fib_add]
  norm_num [show Nat.fib 5 = 5 by decide, show Nat.fib 6 = 8 by decide]
  omega

private theorem odd_fibonacci_not_divisible (n : ℕ) (hn : Odd n) :
    ¬ (4 : ℤ) ∣ (Nat.fib n : ℤ) := by
  have hmod : Nat.fib n % 4 ≠ 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hsmall : n < 6
      · have hoddmod := Nat.odd_iff.mp hn
        interval_cases n <;> first | omega | decide
      · have hrep : n - 6 + 6 = n := by omega
        have hperiod := fibonacci_mod_four (n - 6)
        rw [hrep] at hperiod
        have hodd : Odd (n - 6) := by
          obtain ⟨w, hw⟩ := hn
          exact ⟨w - 3, by omega⟩
        rw [hperiod]
        exact ih (n - 6) (by omega) hodd
  intro h
  exact hmod (Nat.mod_eq_zero_of_dvd (by exact_mod_cast h))

private theorem no_square_from_small_multiple {a b k e f : ℤ} {s : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 ≤ k) (hab : a ≤ b)
    (hSquare : a ^ 2 + k ^ 2 = 4 * b ^ 2)
    (hCatalan : a ^ 2 = b * e + (-1 : ℤ) ^ s * f ^ 2)
    (hFourth : a ^ 4 ≤ 4 * b ^ 3) (hf : 2 * f ^ 2 ≤ b)
    (he : Odd s → ¬ (4 : ℤ) ∣ e) : False := by
  have hkUpper : k < 2 * b := by
    by_contra! h
    have hmul := mul_nonneg (sub_nonneg.mpr h) (by positivity : 0 ≤ k + 2 * b)
    have haSquare : 0 < a ^ 2 := by positivity
    nlinarith only [hmul, hSquare, haSquare]
  have hkLower : b ≤ k := by
    by_contra! h
    have hmul := mul_pos (sub_pos.mpr h) (by positivity : 0 < b + k)
    have hAA := mul_nonneg (sub_nonneg.mpr hab) (by positivity : 0 ≤ b + a)
    have hbSquare : 0 < b ^ 2 := by positivity
    nlinarith only [hmul, hAA, hSquare, hbSquare]
  let t := 2 * b - k
  have ht : 0 < t := by dsimp [t]; omega
  have htb : t ≤ b := by dsimp [t]; omega
  have hI : t * (4 * b - t) = a ^ 2 := by
    dsimp [t]
    nlinarith only [hSquare]
  have hThree : 3 * b * t ≤ a ^ 2 := by
    have hmul := mul_nonneg (sub_nonneg.mpr htb) ht.le
    nlinarith only [hmul, hI]
  have hNine : (9 * t ^ 2) * b ^ 2 ≤ (4 * b) * b ^ 2 := by
    calc
      _ = (3 * b * t) * (3 * b * t) := by ring
      _ ≤ a ^ 2 * a ^ 2 := mul_le_mul hThree hThree (by positivity) (by positivity)
      _ = a ^ 4 := by ring
      _ ≤ 4 * b ^ 3 := hFourth
      _ = _ := by ring
  have htSmall : 2 * t ^ 2 < b := by
    have hh := le_of_mul_le_mul_right hNine (by positivity : 0 < b ^ 2)
    nlinarith only [hh, hb, sq_nonneg t]
  have hLink : b * (4 * t - e) = t ^ 2 + (-1 : ℤ) ^ s * f ^ 2 := by
    nlinarith only [hI, hCatalan]
  have bounded : -(b : ℤ) < b * (4 * t - e) ∧ b * (4 * t - e) < b := by
    rw [hLink]
    rcases Nat.even_or_odd s with hv | ho
    · rw [hv.neg_one_pow]
      constructor <;> nlinarith only [htSmall, hf, sq_nonneg t, sq_nonneg f, hb]
    · rw [ho.neg_one_pow]
      constructor <;> nlinarith only [htSmall, hf, sq_nonneg t, sq_nonneg f, hb]
  have hZero : 4 * t - e = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : 4 * t - e ≤ -1 := by omega
      have hmul := mul_le_mul_of_nonneg_left hle hb.le
      nlinarith only [hmul, bounded.1]
    · have hle : 1 ≤ 4 * t - e := by omega
      have hmul := mul_le_mul_of_nonneg_left hle hb.le
      nlinarith only [hmul, bounded.2]
  rcases Nat.even_or_odd s with hv | ho
  · rw [hZero, mul_zero, hv.neg_one_pow] at hLink
    have htSquare : 0 < t ^ 2 := by positivity
    nlinarith only [hLink, htSquare, sq_nonneg f]
  · exact he ho ⟨t, by omega⟩

/-- Exclusion in the wide-gap part of the longer-equal-side Fibonacci triangle case. -/
private theorem no_square_wide_gap {i j : ℕ} (hi : i < j)
    (hs : j + 2 ≤ 2 * i) (hg : 4 * i ≤ 3 * j) (k : ℕ) :
    (Nat.fib i : ℤ) ^ 2 + (k : ℤ) ^ 2 ≠ 4 * (Nat.fib j : ℤ) ^ 2 := by
  intro hSquare
  let r := j - i
  let s := 2 * i - j
  have hiEq : s + r = i := by dsimp [r, s]; omega
  have hjEq : s + 2 * r = j := by dsimp [r, s]; omega
  have hCatalan := Int.fib_add_sq_sub_fib_mul_fib_add_two_mul (s : ℤ) (r : ℤ)
  have hcast : ((s + 2 * r : ℕ) : ℤ) = (s : ℤ) + 2 * (r : ℤ) := by push_cast; rfl
  have hCatalanNat : (Nat.fib (s + r) : ℤ) ^ 2 - (Nat.fib s : ℤ) * (Nat.fib (s + 2 * r) : ℤ) =
      (-1 : ℤ) ^ s * (Nat.fib r : ℤ) ^ 2 := by
    simpa only [← Nat.cast_add, ← hcast, Int.fib_natCast, Int.natAbs_natCast] using hCatalan
  rw [hiEq, hjEq] at hCatalanNat
  have hfSmall : 2 * Nat.fib r ^ 2 ≤ Nat.fib j := by
    have hd : 2 * r + 1 ≤ j := by dsimp [r]; omega
    have hF := Nat.fib_add r r
    have hmono := Nat.pow_le_pow_left (Nat.fib_le_fib_succ (n := r)) 2
    have hle : 2 * Nat.fib r ^ 2 ≤ Nat.fib (r + r + 1) := by nlinarith only [hF, hmono]
    exact hle.trans (Nat.fib_mono (by omega))
  apply no_square_from_small_multiple (s := s) (a := (Nat.fib i : ℤ))
    (b := (Nat.fib j : ℤ)) (k := (k : ℤ)) (e := (Nat.fib s : ℤ)) (f := (Nat.fib r : ℤ))
  · exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < i)
  · exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < j)
  · positivity
  · exact_mod_cast Nat.fib_mono hi.le
  · exact hSquare
  · linarith only [hCatalanNat]
  · exact_mod_cast fourth_le_cubic (by omega : 0 < i) (by omega : 0 < j) hg
  · exact_mod_cast hfSmall
  · exact odd_fibonacci_not_divisible s

/-! The two private normalization lemmas below are copied from Aryan
Poonacha's merged `oeis-a236539.R1.H2.R1`. The checker permits the generated
parent import and Mathlib imports. -/

/-- Extract the primitive half-base, altitude and hypotenuse from Heron's equation. -/
private theorem normalize_heron (b u A : ℕ) (hb : 0 < b) (hbu : b < u)
    (h : 16*A^2 = (b+u+u)*(b+u-u)*(b+u-u)*(u+u-b)) :
    ∃ x y z : ℕ, b = 2 * (b.gcd u) * x ∧ u = (b.gcd u) * z ∧
      x.Coprime y ∧ x^2 + y^2 = z^2 := by
  let d := b.gcd u
  let B := b / d
  let z := u / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left u hb
  have hb' : d * B = b := Nat.mul_div_cancel' (Nat.gcd_dvd_left b u)
  have hu' : d * z = u := Nat.mul_div_cancel' (Nat.gcd_dvd_right b u)
  have hc : B.Coprime z := Nat.coprime_div_gcd_div_gcd hd
  have hB : B < z := by
    apply lt_of_mul_lt_mul_left (a := d)
    · simpa only [hb', hu'] using hbu
    · exact Nat.zero_le _
  let v := 2*z-B
  have hv : v + B = 2*z := Nat.sub_add_cancel (by omega)
  have hs : u+u-b = d*v := by
    dsimp [v]
    rw [Nat.mul_sub, ← hb', ← hu']
    ring_nf
  have he : (4*A)^2 = (b*d)^2 * ((B+2*z)*v) := by
    simp only [Nat.add_sub_cancel] at h
    calc
      (4*A)^2 = 16*A^2 := by ring
      _ = _ := h
      _ = (b*d)^2 * ((B+2*z)*v) := by
        rw [hs, ← hb', ← hu']
        ring
  obtain ⟨w, hw⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (show (b*d)^2 ∣ (4*A)^2 from ⟨_,he⟩)
  have hw' : w^2 = (B+2*z)*v := by
    rw [hw, mul_pow] at he
    exact Nat.mul_left_cancel (by positivity) he
  have hright : w^2 + B^2 = 4*z^2 := by
    calc
      w^2 + B^2 = (B+2*z)*v + B^2 := by rw [hw']
      _ = (2*z)^2 := by rw [← hv]; ring
      _ = 4*z^2 := by ring
  have mods (a : ℕ) : a^2 % 4 = a % 2 := by
    have ha := Nat.mod_lt a (by decide : 0 < 4)
    calc
      a^2 % 4 = (a%4)^2 % 4 := Nat.pow_mod ..
      _ = (a%4) % 2 := by interval_cases a % 4 <;> decide
      _ = a % 2 := Nat.mod_mod_of_dvd _ (by decide)
  have even : w % 2 = 0 ∧ B % 2 = 0 := by
    have hr := congrArg (fun t : ℕ => t % 4) hright
    change (w^2+B^2)%4 = (4*z^2)%4 at hr
    rw [Nat.add_mod, mods, mods, Nat.mul_mod_right] at hr
    omega
  let x := B/2
  let y := w/2
  have hx : 2*x = B := by dsimp [x]; omega
  have hy : 2*y = w := by dsimp [y]; omega
  have ht : x^2 + y^2 = z^2 := by rw [← hx, ← hy] at hright; nlinarith
  have hp : PythagoreanTriple (x : ℤ) (y : ℤ) (z : ℤ) := by
    unfold PythagoreanTriple
    exact_mod_cast (show x*x+y*y=z*z by simpa [sq] using ht)
  have hdiv : x.gcd y ∣ z := by
    exact Int.natCast_dvd_natCast.mp (by simpa only [Int.gcd_natCast_natCast] using hp.gcd_dvd)
  have hcop : x.Coprime y :=
    Nat.eq_one_of_dvd_coprimes hc ((Nat.gcd_dvd_left x y).trans ⟨2, by omega⟩) hdiv
  refine ⟨x,y,z,?_,hu'.symm,hcop,ht⟩
  change b = 2*d*x
  calc
    b = d*B := hb'.symm
    _ = 2*d*x := by rw [← hx]; ring

/-- The height is an integer strictly below the hypotenuse. -/
private theorem square_spacing {x y z : ℕ} (hx : 0 < x) (h : x^2 + y^2 = z^2) :
    2*z ≤ x^2 + 1 := by
  have hy : y < z := by nlinarith [sq_pos_of_pos hx]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show y+1 ≤ z by omega)
  rw [hk] at h ⊢
  nlinarith

/-- Compare the square spacing in the primitive triangle with the Fibonacci addition law. -/
private theorem index_bound (i j g x y z : ℕ) (hi : 0 < Nat.fib i)
    (hij : Nat.fib i < Nat.fib j) (hb : Nat.fib i = 2*Nat.fib g*x)
    (hu : Nat.fib j = Nat.fib g*z) (ht : x^2+y^2=z^2) :
    j + max 2 g + 4 ≤ 2*i := by
  have hx : 0 < x := by
    by_contra! hh
    rw [show x = 0 by omega, Nat.mul_zero] at hb
    omega
  have hd : 0 < Nat.fib g := by
    by_contra! hh
    rw [show Nat.fib g = 0 by omega, Nat.mul_zero, Nat.zero_mul] at hb
    omega
  have hz : 2*x < z := by
    apply Nat.lt_of_mul_lt_mul_left (a := Nat.fib g)
    simpa [hb,hu,mul_assoc,mul_left_comm,mul_comm] using hij
  have hgap := square_spacing hx ht
  -- Clearing the common scale will give 5 F_j F_g < F_i².
  have hsmall : 5*z < 4*x^2 := by omega
  have hprod : 5 * (Nat.fib j * Nat.fib g) < Nat.fib i^2 := by
    rw [hu,hb]
    nlinarith only [Nat.mul_lt_mul_of_pos_left hsmall (sq_pos_of_pos hd)]
  have hi3 : 3 ≤ i := by
    by_contra! hl
    have hle := Nat.fib_mono (show i ≤ 2 by omega)
    change Nat.fib i ≤ 1 at hle
    have := Nat.mul_le_mul (show 1 ≤ Nat.fib g by omega) (show 1 ≤ x by omega)
    rw [mul_assoc] at hb
    omega
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hi3
  have hsum : Nat.fib (3+n) = Nat.fib n + 2*Nat.fib (n+1) := by
    rw [show 3+n = (n+1)+2 by omega, Nat.fib_add_two, @Nat.fib_add_two n]
    omega
  -- Cauchy–Schwarz applied to F_n + 2 F_(n+1).
  have hsq : Nat.fib (3+n)^2 ≤ 5*Nat.fib (2*n+1) := by
    rw [hsum, Nat.fib_two_mul_add_one]
    nlinarith [sq_nonneg (2*(Nat.fib n : ℤ) - Nat.fib (n+1))]
  have hlim : Nat.fib j * Nat.fib g < Nat.fib (2*n+1) := by omega
  have hj : 0 < j := Nat.fib_pos.mp (by omega)
  by_cases hg : g ≤ 2
  · rw [max_eq_left hg]
    have hidx : j < 2*n+1 := lt_of_not_ge fun h =>
      (hlim.trans_le (Nat.fib_mono h)).not_ge (Nat.le_mul_of_pos_right _ hd)
    omega
  · rw [max_eq_right (by omega : 2 ≤ g)]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ g by omega)
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have hshift : Nat.fib (t+1+k) ≤ Nat.fib (t+1) * Nat.fib (2+k) := by
      rw [show t+1+k=t+k+1 by omega, Nat.fib_add, show 2+k=k+2 by omega,
        Nat.fib_add_two, Nat.mul_add]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ Nat.fib_le_fib_succ) _
    have hidx : t+1+k < 2*n+1 := lt_of_not_ge fun h =>
      (hshift.trans_lt hlim).not_ge (Nat.fib_mono h)
    omega

/-- The wide-gap exclusion leaves the difference-of-squares orientation at near indices. -/
def H1 : Prop := ∀ (i j : ℕ) (m n : ℤ), i < j → j + max 2 (i.gcd j) + 4 ≤ 2*i →
  3*j < 4*i → (∀ s : ℕ, 2^(s+2) ∣ j → 2^(s+2) ∣ i) →
  m.gcd n = 1 → m % 2 ≠ n % 2 →
  (Nat.fib j : ℤ) = Nat.fib (i.gcd j) * (m^2+n^2) →
  (Nat.fib i : ℤ) ≠ 2 * Nat.fib (i.gcd j) * (m^2-n^2)

/-- The wide-gap exclusion leaves the product orientation at near indices. -/
def H2 : Prop := ∀ (i j : ℕ) (m n : ℤ), i < j → j + max 2 (i.gcd j) + 4 ≤ 2*i →
  3*j < 4*i → (∀ s : ℕ, 2^(s+2) ∣ j → 2^(s+2) ∣ i) →
  m.gcd n = 1 → m % 2 ≠ n % 2 →
  (Nat.fib j : ℤ) = Nat.fib (i.gcd j) * (m^2+n^2) →
  (Nat.fib i : ℤ) ≠ 4 * Nat.fib (i.gcd j) * m * n

theorem main : H1 → H2 → OMA.R_oeis_a236539_R1.H2 := by
  intro h₁ h₂ i j A hi hij _ hdy h
  obtain ⟨x,y,z,hb,hu,hc,ht⟩ := normalize_heron _ _ A hi hij h
  rw [← Nat.fib_gcd] at hb hu
  let d := Nat.fib (i.gcd j)
  change Nat.fib i = 2*d*x at hb
  change Nat.fib j = d*z at hu
  have hbound := index_bound i j (i.gcd j) x y z hi hij hb hu ht
  have hindex : i < j := lt_of_not_ge (fun hj => (Nat.fib_mono hj).not_gt hij)
  by_cases hwide : 4*i ≤ 3*j
  · have hsq : Nat.fib i ^ 2 + (2*d*y)^2 = 4 * Nat.fib j ^ 2 := by
      rw [hb, hu]
      calc
        (2*d*x)^2 + (2*d*y)^2 = (2*d)^2 * (x^2 + y^2) := by ring
        _ = 4 * (d*z)^2 := by rw [ht]; ring
    exact no_square_wide_gap hindex (by omega) (by omega) (2*d*y) (by exact_mod_cast hsq)
  · have hnear : 3*j < 4*i := by omega
    have hp : PythagoreanTriple (x : ℤ) (y : ℤ) (z : ℤ) := by
      unfold PythagoreanTriple
      exact_mod_cast (show x*x+y*y=z*z by simpa [sq] using ht)
    obtain ⟨m,n,legs,hz,hm,parity⟩ := PythagoreanTriple.coprime_classification.mp
      ⟨hp, by simpa only [Int.gcd_natCast_natCast] using hc⟩
    have hzpos : 0 < z := by
      by_contra! hn
      have : z = 0 := by omega
      simp [this] at hu
      omega
    have hsum : (z : ℤ) = m^2+n^2 := hz.resolve_right (by
      have : (0 : ℤ) < z := by exact_mod_cast hzpos
      nlinarith [sq_nonneg m, sq_nonneg n])
    have hpar : m%2 ≠ n%2 := by rcases parity with h | h <;> omega
    have hleg : (Nat.fib i : ℤ) = 2*(d : ℤ)*x := by exact_mod_cast hb
    have hhyp : (Nat.fib j : ℤ) = (d : ℤ)*(m^2+n^2) := by
      rw [← hsum]
      exact_mod_cast hu
    rcases legs with leg | leg
    · exact h₁ i j m n hindex hbound hnear hdy hm hpar hhyp (by rwa [leg.1] at hleg)
    · apply h₂ i j m n hindex hbound hnear hdy hm hpar hhyp
      rw [hleg, leg.1]
      ring


end OMA.R_oeis_a236539_R1_H2_R3
