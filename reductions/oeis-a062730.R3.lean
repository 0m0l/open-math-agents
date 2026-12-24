import OMAStatements.S_oeis_a062730

-- Reduction oeis-a062730.R3 of OEIS A062730.
-- Credit: @yuka30240

/-!
# Unequal spacings of Pascal row progressions

Normalize the columns to i < j < k on the left half. Write a = j-i, b = k-j,
x = r-2j. The two short binomial ratios have the same reduced denominator.
We bound their prime factors and obtain exact divisibility by an lcm whose
argument depends on x and the gaps, often far smaller than the row.

The unconditional theorem right_lt_twice_left proves b < 2a for all rows.
Theorem proportional_cutoff gives a row bound for every fixed positive
proportional excess of b over a. Theorem logarithmic_gaps controls both
gaps uniformly. We also prove two curvature restrictions and a polynomial
search bound for each pair with b > a. Three classification steps remain.

The small-gap proofs, normalization, square-offset witnesses, small rows
and final enumeration use the merged work of @UlteriorAI and @loopstudioapp.
The formula is due to Colin Barker. T. D. Noe recorded the row 19 example.
-/

namespace OMA.R_oeis_a062730_R3

open OMA.S_oeis_a062730 Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/48f72fe18931a2e5a8c1789da3224ebe37516ee7/reductions/oeis-a062730.R2.lean#L32-L302
private lemma square_table : ∀ s : Fin 76, let t : ℤ := (s.val : ℤ) - 4
    let D := (672*t+15120)^2 + 4*(t^2-36*t-1296)*(29664+1296*t)
    Int.sqrt D * Int.sqrt D = D → t = 11 ∨ t = 48 := by
  decide +kernel

private lemma square_options (t : ℤ) (hl : -4 ≤ t) (hr : t < 72)
    (hsq : ∃ z : ℤ, z*z = (672*t+15120)^2 + 4*(t^2-36*t-1296)*(29664+1296*t)) :
    t = 11 ∨ t = 48 := by
  let s : Fin 76 := ⟨(t+4).toNat, by omega⟩
  have he : (s.val : ℤ) - 4 = t := by dsimp [s]; omega
  have h := square_table s
  dsimp only at h
  rw [he] at h
  exact h ((Int.exists_mul_self _).mp hsq)

set_option maxHeartbeats 800000 in
/-- The integral points needed for a progression at positions j-2,j,j+1.
The sum x+y is the row number. -/
private lemma span_three_points (x y : ℤ) (hx : 2 ≤ x) (hy : 0 ≤ y)
    (h : x*(x-1)*(x+1) = (2*x+2-y)*(y+1)*(y+2)) : x+y = 7 ∨ x+y = 19 := by
  let u := y-x+5
  let curve (a v : ℤ) := -v*a^2 + (v^2-14*v+36)*a + v^3-14*v^2+61*v-84
  have curve_pos (b v : ℤ) (hb : 0 ≤ b) (hv : 0 ≤ v) : 0 < curve (b+v+5) (-v) := by
    dsimp [curve]
    ring_nf
    positivity
  have curve_neg (s w : ℤ) (hs : 0 ≤ s) (hw : 0 ≤ w) : curve (2*(s+3)+w) (s+3) < 0 := by
    apply neg_pos.mp
    dsimp [curve]
    ring_nf
    positivity
  have hzero : curve x u = 0 := by
    unfold curve u
    linear_combination h
  have hu : 0 < u := by
    by_contra! hn
    have hp := curve_pos y (-u) hy (by omega)
    have hxy : y + -u + 5 = x := by dsimp [u]; ring
    rw [hxy, neg_neg, hzero] at hp
    omega
  have hlin : y = x + u - 5 := by dsimp [u]; ring
  rcases lt_or_ge u 3 with hsmall | hlarge
  · interval_cases u
    · have he : (2*x-23)*(2*x-23) = 385 := by
        unfold curve at hzero
        nlinarith
      have hn : Int.sqrt 385 * Int.sqrt 385 ≠ 385 := by decide +kernel
      exact (hn ((Int.exists_mul_self _).mp ⟨_, he⟩)).elim
    · have he : (x-1)*(x-5) = 0 := by
        unfold curve at hzero
        nlinarith
      rcases mul_eq_zero.mp he with he | he <;> omega
  have hxBound : x < 2*u := by
    by_contra! hbig
    have hn := curve_neg (u-3) (x-2*u) (by omega) (by omega)
    rw [show u-3+3=u by ring, show 2*u+(x-2*u)=x by ring, hzero] at hn
    omega
  let t := x^2-(u-14)*x-u^2+14*u-61
  have hut : u*t+84 = 36*x := by
    unfold t
    unfold curve at hzero
    linear_combination -hzero
  have htlow : -4 ≤ t := by
    by_contra! hn
    nlinarith [mul_nonneg (show 0 ≤ u-3 by omega) (show 0 ≤ -5-t by omega)]
  have hthigh : t < 72 := by
    by_contra! hn
    nlinarith [mul_nonneg hu.le (show 0 ≤ t-72 by omega)]
  have hquad : (t^2-36*t-1296)*u^2 + (672*t+15120)*u - (29664+1296*t) = 0 := by
    have ht : x^2-(u-14)*x-u^2+14*u-61=t := rfl
    linear_combination (u*t+84+36*x-36*(u-14))*hut + 1296*ht
  have hsq : ∃ z : ℤ, z*z = (672*t+15120)^2 + 4*(t^2-36*t-1296)*(29664+1296*t) := by
    refine ⟨2*(t^2-36*t-1296)*u+(672*t+15120), ?_⟩
    linear_combination 4*(t^2-36*t-1296)*hquad
  rcases square_options t htlow hthigh hsq with ht | ht
  · rw [ht] at hquad hut
    have he : (u-12)*(1571*u-3660)=0 := by nlinarith only [hquad]
    rcases mul_eq_zero.mp he with he | he
    · right
      clear * - he hut hlin
      omega
    · exfalso
      clear * - he
      omega
  · rw [ht] at hquad hut
    have he : (u-2)*(5*u-319)=0 := by nlinarith only [hquad]
    rcases mul_eq_zero.mp he with he | he <;> exfalso <;> clear * - he hlarge <;> omega

private lemma choose_step (r i : ℕ) (hi : i ≤ r) :
    (r.choose (i+1) : ℤ) * (i+1 : ℕ) = (r.choose i : ℤ)*((r:ℤ)-i) := by
  rw [← Nat.cast_sub hi]
  exact_mod_cast Nat.choose_succ_right_eq r i

private lemma clear_three (x y A B C D : ℤ) (hp : C ≠ 0)
    (e1 : B*(x-1) = A*(y+2)) (e2 : C*x = B*(y+1)) (e3 : D*(x+1) = C*y)
    (hap : 2*C=A+D) : x*(x-1)*(x+1) = (2*x+2-y)*(y+1)*(y+2) := by
  have hAC : C*x*(x-1) = A*(y+1)*(y+2) := by
    linear_combination (x-1)*e2+(y+1)*e1
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show C*(x*(x-1)*(x+1)-(2*x+2-y)*(y+1)*(y+2))=0 by
    linear_combination (x+1)*hAC - (y+1)*(y+2)*e3 - (x+1)*(y+1)*(y+2)*hap)).resolve_left hp

/-- All rows, with either sign for the common difference. -/
lemma span_three_rows (r i : ℕ) (hi : i+3 ≤ r)
    (hap : 2*r.choose (i+2) = r.choose i + r.choose (i+3)) : r = 7 ∨ r = 19 := by
  let x : ℤ := i+2
  let y : ℤ := (r:ℤ)-x
  have hp : 0 < r.choose (i+2) := Nat.choose_pos (by omega)
  have e1 := choose_step r i (by omega)
  have e2 := choose_step r (i+1) (by omega)
  have e3 := choose_step r (i+2) (by omega)
  push_cast at e1 e2 e3
  have hc : x*(x-1)*(x+1) = (2*x+2-y)*(y+1)*(y+2) := by
    apply clear_three x y (r.choose i) (r.choose (i+1)) (r.choose (i+2)) (r.choose (i+3))
    · exact_mod_cast hp.ne'
    · dsimp [x,y]; linear_combination e1
    · dsimp [x,y]; linear_combination e2
    · dsimp [x,y]; linear_combination e3
    · exact_mod_cast hap
  rcases span_three_points x y (by dsimp [x]; omega) (by dsimp [y,x]; omega) hc with he | he <;>
    dsimp [y,x] at he <;> omega

private lemma left_mono (r a b : ℕ) (h : a ≤ b) (hb : 2*b ≤ r) :
    r.choose a ≤ r.choose b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private lemma left_half (r a : ℕ) : 2 * min a (r-a) ≤ r := by
  omega

private lemma left_value (r a : ℕ) (ha : a ≤ r) : r.choose (min a (r-a)) = r.choose a := by
  by_cases h : a ≤ r-a
  · simp [min_eq_left h]
  · simpa [min_eq_right (by omega : r-a ≤ a)] using Nat.choose_symm ha

private lemma left_lt (r a b : ℕ) (ha : a ≤ r) (hb : b ≤ r) (hlt : r.choose a < r.choose b) :
    min a (r-a) < min b (r-b) := by
  by_contra! he
  have h := left_mono r _ _ he (left_half r a)
  rw [left_value r a ha, left_value r b hb] at h
  omega

/-- Summing consecutive binomial ratios controls the right index gap. -/
private lemma gap_growth (r j k : ℕ) (hjk : j ≤ k) (hk : 2*k ≤ r) :
    (r.choose j : ℤ)*((k:ℤ)-j)*((r:ℤ)-j-k) ≤
      (k:ℤ)*((r.choose k:ℤ)-(r.choose j:ℤ)) := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hj ih =>
    have hprev := ih (by omega)
    have he := choose_step r k (by omega)
    have hmon : (r.choose j : ℤ) ≤ r.choose k := by
      exact_mod_cast left_mono r j k hj (by omega)
    have hprod := mul_nonneg (show (0:ℤ) ≤ r-2*k by omega) (sub_nonneg.mpr hmon)
    push_cast at he ⊢
    nlinarith only [hprev, he, hprod]

lemma right_gap_bound (r i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : 2*k ≤ r)
    (hap : 2*r.choose j = r.choose i + r.choose k) :
    (k-j)*(r-j-k) < k := by
  have hg := gap_growth r j k hjk.le hk
  have ha : (0:ℤ) < r.choose i := by exact_mod_cast Nat.choose_pos (by omega : i ≤ r)
  have hb : (0:ℤ) < r.choose j := by exact_mod_cast Nat.choose_pos (by omega : j ≤ r)
  have he : 2*(r.choose j:ℤ) = r.choose i + r.choose k := by exact_mod_cast hap
  have hke := congrArg (fun z : ℤ => (k:ℤ)*z) he
  zify [hjk.le, show j ≤ r by omega, show k ≤ r-j by omega]
  by_contra! hn
  have hp := mul_nonneg hb.le (sub_nonneg.mpr hn)
  have hpos := mul_pos (show (0:ℤ) < k by omega) ha
  nlinarith only [hg, hp, hpos, hke]

/-- Clearing two adjacent ratios. This identity is also the consecutive-case
proof on upstream main. -/
private lemma consecutive_square (r i : ℕ) (hi : i+2 ≤ r)
    (hap : 2*r.choose (i+1) = r.choose i + r.choose (i+2)) : IsSquare (r+2) := by
  have e1 := choose_step r i (by omega)
  have e2 := choose_step r (i+1) (by omega)
  push_cast at e1 e2
  have he : 2*(r.choose (i+1):ℤ) = r.choose i + r.choose (i+2) := by exact_mod_cast hap
  have hp : (r.choose (i+1):ℤ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : i+1 ≤ r)).ne'
  have hprod : (r.choose (i+1):ℤ) * ((r:ℤ)+2-((r:ℤ)-2*i-2)^2) = 0 := by
    linear_combination (-((i:ℤ)+2))*e1 + ((r:ℤ)-i)*e2 + ((r:ℤ)-i)*((i:ℤ)+2)*he
  have hs := (mul_eq_zero.mp hprod).resolve_left hp
  refine ⟨((r:ℤ)-2*i-2).natAbs, ?_⟩
  have hZ : ((r+2:ℕ):ℤ) = ((((r:ℤ)-2*i-2).natAbs * ((r:ℤ)-2*i-2).natAbs:ℕ):ℤ) := by
    push_cast
    rw [abs_mul_abs_self, ← sq]
    linarith
  exact_mod_cast hZ

/-- The step-two second difference in row r is the ordinary second difference
in row r+2, by two applications of Pascal's identity. -/
private lemma step_two_square (r i : ℕ) (hi : i+4 ≤ r)
    (hap : 2*r.choose (i+2) = r.choose i + r.choose (i+4)) : IsSquare (r+4) := by
  apply consecutive_square (r+2) (i+2) (by omega)
  simp only [Nat.choose_succ_succ']
  simp only [Nat.add_assoc, Nat.reduceAdd]
  omega

private lemma choose_three_steps (r i : ℕ) (hi : i+3 ≤ r) :
    (r.choose (i+3):ℤ)*(((i:ℤ)+1)*(i+2)*(i+3)) =
      (r.choose i:ℤ)*(((r:ℤ)-i)*(r-i-1)*(r-i-2)) := by
  have e1 := choose_step r i (by omega)
  have e2 := choose_step r (i+1) (by omega)
  have e3 := choose_step r (i+2) (by omega)
  push_cast at e1 e2 e3
  linear_combination ((i:ℤ)+1)*((i:ℤ)+2)*e3 + ((i:ℤ)+1)*((r:ℤ)-i-2)*e2 +
    ((r:ℤ)-i-1)*((r:ℤ)-i-2)*e1

private lemma stepPoly_ne (n z : ℤ) (hn : 9 ≤ n) (hz : 0 ≤ z) :
    z^3 + (6*n^2+3*n-38)*z^2 + (9*n^4+54*n^3+84*n^2+204*n+424)*z
      - 3*(n+2)*(n+4)*(n+6)*(3*n^2+6*n+8) ≠ 0 := by
  let P (m w : ℤ) := w^3 + (6*m^2+3*m-38)*w^2 + (9*m^4+54*m^3+84*m^2+204*m+424)*w
    - 3*(m+2)*(m+4)*(m+6)*(3*m^2+6*m+8)
  change P n z ≠ 0
  have mono (a b : ℤ) (ha : 0 ≤ a) (hab : a ≤ b) : P n a ≤ P n b := by
    have hn' : 0 ≤ n := by omega
    have hq : 0 ≤ 6*n^2+3*n-38 := by
      nlinarith [mul_nonneg (show 0 ≤ n-9 by omega) (show 0 ≤ n+9 by omega)]
    dsimp [P]
    gcongr
  have hlo : P n (n+7) < 0 := by
    have h (s : ℤ) (hs : 0 ≤ s) : P (s+9) (s+9+7) < 0 := by
      apply neg_pos.mp
      dsimp [P]
      ring_nf
      positivity
    have hh := h (n-9) (by omega)
    rw [sub_add_cancel] at hh
    exact hh
  have hhi : 0 < P n (n+8) := by
    have he : P n (n+8) = 2*(n-8)*(n-1)*(n+4)*(3*n+5) := by dsimp [P]; ring
    rw [he]
    have h1 : 0 < n-8 := by omega
    have h2 : 0 < n-1 := by omega
    have hn' : 0 < n := by omega
    positivity
  rcases le_or_gt z (n+7) with h | h
  · exact (lt_of_le_of_lt (mono z (n+7) hz h) hlo).ne
  · exact (lt_of_lt_of_le hhi (mono (n+8) z (by omega) (by omega))).ne'

/-- No three equally spaced entries at index gap three can be in arithmetic
progression anywhere in a row r ≥ 9. -/
lemma step_three_excluded (r i : ℕ) (hr : 9 ≤ r) (hi : i+6 ≤ r) :
    2*r.choose (i+3) ≠ r.choose i + r.choose (i+6) := by
  intro hap
  let x : ℤ := i+3
  let y : ℤ := (r:ℤ)-x
  let rise3 (a : ℤ) := (a+1)*(a+2)*(a+3)
  let fall3 (a : ℤ) := a*(a-1)*(a-2)
  have hAC := choose_three_steps r i (by omega)
  have hCD := choose_three_steps r (i+3) (by omega)
  have eAC : (r.choose (i+3):ℤ)*fall3 x = (r.choose i:ℤ)*rise3 y := by
    dsimp [x,y,fall3,rise3]
    linear_combination hAC
  have eCD : (r.choose (i+6):ℤ)*rise3 x = (r.choose (i+3):ℤ)*fall3 y := by
    simpa [x,y,rise3,fall3] using hCD
  have he : 2*(r.choose (i+3):ℤ) = r.choose i + r.choose (i+6) := by exact_mod_cast hap
  have hc : (r.choose (i+3):ℤ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : i+3 ≤ r)).ne'
  have eqn : (r.choose (i+3):ℤ) *
      (fall3 x*rise3 x + fall3 y*rise3 y - 2*rise3 x*rise3 y) = 0 := by
    linear_combination rise3 x*eAC - rise3 y*eCD - rise3 x*rise3 y*he
  have hz := (mul_eq_zero.mp eqn).resolve_left hc
  apply stepPoly_ne (x+y) ((x-y)^2) (by dsimp [x,y]; omega) (sq_nonneg _)
  dsimp [rise3,fall3] at hz
  linear_combination 16*hz

/-- The two ratios at the middle column add to two. -/
lemma cross_products (r i j k : ℕ) (hij : i < j) (hjk : j < k) (hkr : k ≤ r)
    (hap : 2*r.choose j = r.choose i + r.choose k) :
    2 * (r-i).choose (j-i) * k.choose (k-j) =
      j.choose (j-i) * k.choose (k-j) + (r-i).choose (j-i) * (r-j).choose (k-j) := by
  have h1 : r.choose j * j.choose (j-i) = r.choose i * (r-i).choose (j-i) := by
    rw [Nat.choose_symm hij.le]
    exact Nat.choose_mul hij.le
  have h2 : r.choose k * k.choose (k-j) = r.choose j * (r-j).choose (k-j) := by
    rw [Nat.choose_symm hjk.le]
    exact Nat.choose_mul hjk.le
  apply Nat.eq_of_mul_eq_mul_left (Nat.choose_pos (show j ≤ r by omega))
  calc
    _ = (2*r.choose j) * (r-i).choose (j-i) * k.choose (k-j) := by ring
    _ = r.choose i * (r-i).choose (j-i) * k.choose (k-j) +
        (r-i).choose (j-i) * (r.choose k * k.choose (k-j)) := by rw [hap]; ring
    _ = _ := by rw [← h1,h2]; ring

lemma shared_factors {A B C D : ℕ} (h : 2*A*D=B*D+A*C) :
    A ∣ B*D ∧ D ∣ A*C := by
  constructor
  · apply (Nat.dvd_add_iff_left (dvd_mul_right A C)).mpr
    rw [← h]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · apply (Nat.dvd_add_iff_right (dvd_mul_left D B)).mpr
    rw [← h]
    exact dvd_mul_left _ _

/-- A prime divisor of a binomial coefficient must divide a numerator factor. -/
lemma prime_interval {p n b : ℕ} (hp : p.Prime) (hb : b ≤ n) (hd : p ∣ n.choose b) :
    ∃ z : ℕ, n-b < z ∧ z ≤ n ∧ p ∣ z := by
  have hh : p ∣ n.descFactorial b := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact dvd_mul_of_dvd_right hd _
  clear hd
  induction b with
  | zero => simp [hp.not_dvd_one] at hh
  | succ b ih =>
    rw [Nat.descFactorial_succ] at hh
    rcases hp.dvd_mul.mp hh with h|h
    · exact ⟨n-b,by omega,by omega,h⟩
    obtain ⟨z,hl,hu,hz⟩ := ih (by omega) h
    exact ⟨z,by omega,hu,hz⟩

/-- A prime dividing both numerator products divides a positive difference
between terms drawn from two disjoint intervals. -/
lemma gap_smooth (r i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : 2*k ≤ r)
    (hap : 2*r.choose j = r.choose i + r.choose k) :
    (k.choose (k-j)).primeFactors ⊆ Nat.primesLE (r-i-j-1) ∧
    ((r-i).choose (j-i)).primeFactors ⊆ Nat.primesLE (r-2*i-1) := by
  obtain ⟨hl,hr⟩ := shared_factors (cross_products r i j k hij hjk (by omega) hap)
  constructor
  · intro p hp
    obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨z,hz,zl,pz⟩ := prime_interval pp (by omega) pd
    obtain ⟨w,hw,wl,pw⟩ : ∃ w, r-k < w ∧ w ≤ r-i ∧ p ∣ w := by
      rcases pp.dvd_mul.mp (pd.trans hr) with h|h
      · obtain ⟨w,hw,wl,pw⟩ := prime_interval pp (by omega) h
        exact ⟨w,by omega,wl,pw⟩
      · obtain ⟨w,hw,wl,pw⟩ := prime_interval pp (by omega) h
        exact ⟨w,by omega,by omega,pw⟩
    have := Nat.le_of_dvd (show 0 < w-z by omega) (Nat.dvd_sub pw pz)
    exact Nat.mem_primesLE.mpr ⟨by omega,pp⟩
  · intro p hp
    obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨z,hz,zl,pz⟩ := prime_interval pp (by omega) pd
    obtain ⟨w,hw,wl,pw⟩ : ∃ w, i < w ∧ w ≤ k ∧ p ∣ w := by
      rcases pp.dvd_mul.mp (pd.trans hl) with h|h
      · obtain ⟨w,hw,wl,pw⟩ := prime_interval pp (by omega) h
        exact ⟨w,by omega,by omega,pw⟩
      · obtain ⟨w,hw,wl,pw⟩ := prime_interval pp (by omega) h
        exact ⟨w,by omega,wl,pw⟩
    have := Nat.le_of_dvd (show 0 < z-w by omega) (Nat.dvd_sub pz pw)
    exact Nat.mem_primesLE.mpr ⟨by omega,pp⟩



/-- Subtracting consecutive reciprocals gives the next reciprocal.
All denominators here are multiplied by the lower binomial index. -/
lemma adjacent_dvd {n b t : ℕ} (hb : 0 < b) (hn : b ≤ n)
    (hl : b * n.choose b ∣ t) (hr : b * (n+1).choose b ∣ t) :
    (b+1) * (n+1).choose (b+1) ∣ t := by
  obtain ⟨u,hu⟩ := hl
  obtain ⟨v,hv⟩ := hr
  rw [mul_comm, ← Nat.add_one_mul_choose_eq]
  apply Nat.dvd_of_mul_dvd_mul_right hb
  have e1 : t*(n+1) = (n+1)*n.choose b*b*u := by rw [hu]; ring
  have e2 : t*(n+1-b) = (n+1)*n.choose b*b*v := by
    rw [hv]
    calc
      _ = (n+1).choose b * (n+1-b) * b * v := by ring
      _ = _ := by rw [← Nat.choose_mul_succ_eq]; ring
  rw [show t*b = t*(n+1) - t*(n+1-b) by
    rw [← Nat.mul_sub, show n+1-(n+1-b)=b by omega],e1,e2]
  exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)

/-- The scaled binomial divides any common multiple of its numerator factors. -/
lemma strip_dvd {n b t : ℕ} (hb : 0 < b) (hn : b ≤ n)
    (h : ∀ z, n-b < z → z ≤ n → z ∣ t) : b * n.choose b ∣ t := by
  induction b, hb using Nat.le_induction generalizing n with
  | base => simpa using h n (by omega) le_rfl
  | succ b hb ih =>
    obtain _|n := n
    · omega
    apply adjacent_dvd hb (by omega)
    · exact ih (by omega) (fun z hl hu => h z (by omega) (by omega))
    · exact ih (by omega) (fun z hl hu => h z (by omega) hu)

lemma gcd_join {a b c t : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : 0 < t)
    (h1 : a.gcd c ∣ t) (h2 : b.gcd c ∣ t) : (a.lcm b).gcd c ∣ t := by
  rw [← Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_left _ ha).ne' ht.ne',
      Nat.factorization_gcd ha.ne' hc.ne'] at h1
  rw [← Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_left _ hb).ne' ht.ne',
      Nat.factorization_gcd hb.ne' hc.ne'] at h2
  have hd := Nat.lcm_pos ha hb
  rw [← Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_left _ hd).ne' ht.ne',
      Nat.factorization_gcd hd.ne' hc.ne', Nat.factorization_lcm ha.ne' hb.ne']
  intro p
  specialize h1 p
  specialize h2 p
  simp only [Finsupp.sup_apply, Finsupp.inf_apply, inf_sup_right] at h1 h2 ⊢
  exact sup_le h1 h2

lemma strip_gcd_dvd {n b c t : ℕ} (hb : 0 < b) (hn : b ≤ n) (hc : 0 < c) (ht : 0 < t)
    (h : ∀ z : ℕ, n-b < z → z ≤ n → z.gcd c ∣ t) :
    (b * n.choose b).gcd c ∣ t := by
  induction b, hb using Nat.le_induction generalizing n with
  | base => simpa using h n (by omega) le_rfl
  | succ b hb ih =>
    obtain _|n := n
    · omega
    have hn' : b ≤ n := by omega
    have h1 := ih hn' (fun z hl hu => h z (by omega) (by omega))
    have h2 := ih (show b ≤ n+1 by omega) (fun z hl hu => h z (by omega) hu)
    have h3 := gcd_join (Nat.mul_pos hb (Nat.choose_pos hn'))
      (Nat.mul_pos hb (Nat.choose_pos (by omega : b ≤ n+1))) hc ht h1 h2
    exact (Nat.gcd_dvd_gcd_of_dvd_left c
      (adjacent_dvd hb hn' (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _))).trans h3

lemma divides_lcm {z n : ℕ} (hz : 0 < z) (hn : z ≤ n) : z ∣ n.lcmUpto := by
  exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hz,hn⟩)

lemma separated_gcd {n b m a w : ℕ}
    (hb : 0 < b) (hn : b ≤ n) (ha : 0 < a) (hm : a ≤ m)
    (sep : n ≤ m-a) (width : m-(n-b)-1 ≤ w) :
    (b * n.choose b).gcd (a * m.choose a) ∣ w.lcmUpto := by
  apply strip_gcd_dvd hb hn (Nat.mul_pos ha (Nat.choose_pos hm)) (Nat.lcmUpto_pos _)
  intro z hl hu
  rw [Nat.gcd_comm]
  apply strip_gcd_dvd ha hm (by omega) (Nat.lcmUpto_pos _)
  intro v vl vu
  have hd : v.gcd z ∣ v-z := Nat.dvd_sub (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
  exact hd.trans (divides_lcm (by omega) (by omega))


namespace BinaryLcm
open Nat

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/84e33059f1552430a0ef9271bf2b2b9a9159f9d8/reductions/Erdos1052.erdos_1052.R1.H2.R2.H3.R2.H4.R4.lean#L23-L48 (via LTS Wiki)
theorem step {m k : ℕ} (km : k ≤ m) :
    lcmUpto (m+k) ∣ lcmUpto m * (m+k).choose k := by
  have cp : 0<(m+k).choose k := Nat.choose_pos (by omega)
  apply (Nat.factorization_le_iff_dvd (lcmUpto_ne_zero _) (Nat.mul_ne_zero (lcmUpto_ne_zero _) cp.ne')).mp
  intro p
  by_cases pp : p.Prime
  · rw [Nat.factorization_mul (lcmUpto_ne_zero _) cp.ne',Finsupp.add_apply,
        factorization_lcmUpto _ pp,factorization_lcmUpto _ pp]
    by_cases nz : m+k=0
    · simp_all
    · let b:=p.log (m+k)+1
      have h := Nat.factorization_choose' (n:=m) (k:=k) (b:=b) pp (Nat.lt_succ_self _)
      have sub : Ico (p.log m+1) b ⊆ (Ico 1 b).filter (fun i => p^i ≤ k%p^i+m%p^i) := by
        intro i im
        obtain ⟨lo,hi⟩ := mem_Ico.mp im
        have high : m<p^i := Nat.lt_pow_of_log_lt pp.one_lt (by omega)
        have limit : p^i ≤ m+k := (Nat.le_log_iff_pow_le pp.one_lt nz).mp (by dsimp [b] at hi;omega)
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,hi⟩,by
          rw [Nat.mod_eq_of_lt (lt_of_le_of_lt km high),Nat.mod_eq_of_lt high]
          omega⟩
      have comp := card_le_card sub
      rw [Nat.card_Ico,←h] at comp
      dsimp only [b] at comp
      omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ pp]
    exact Nat.zero_le _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/84e33059f1552430a0ef9271bf2b2b9a9159f9d8/reductions/Erdos1052.erdos_1052.R1.H2.R2.H3.R2.H4.R4.lean#L51-L74 (via LTS Wiki)
theorem uniform (n : ℕ) : lcmUpto n ≤ 4^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 1
    · interval_cases n <;> decide
    let m:=(n+1)/2
    let k:=n/2
    have mk : m+k=n := by dsimp [m,k];omega
    have km : k ≤ m := by dsimp [m,k];omega
    have mn : m<n := by dsimp [m];omega
    have kpos : 0<k := by dsimp [k];omega
    have h := step km
    rw [mk] at h
    have upper := Nat.le_of_dvd (Nat.mul_pos (lcmUpto_pos _) (Nat.choose_pos (by omega))) h
    have hc : n.choose k ≤ 2^(2*k) := by
      by_cases eqn : n=2*k
      · rw [←eqn];exact Nat.choose_le_two_pow _ _
      · have odd : n=2*k+1 := by dsimp [k];omega
        rw [odd]
        exact Nat.choose_succ_le_two_pow _ _
    calc
      _ ≤ _ := upper
      _ ≤ 4^m * 2^(2*k) := Nat.mul_le_mul (ih m mn) hc
      _ = _ := by rw [pow_mul,show (2:ℕ)^2=4 by decide,←pow_add,mk]

end BinaryLcm

/-- Divisibility by the lcm of a short interval and a binomial of the gaps.
The cofactor on the right does not depend on the size of the row. -/
lemma strip_transfer (r i j k w : ℕ) (hij : i < j) (hjk : j < k) (hk : 2*k ≤ r)
    (hap : 2*r.choose j = r.choose i + r.choose k) (hw : r-i-j-1 ≤ w) :
    (k-j) * k.choose (k-j) ∣ w.lcmUpto * (k-i-1).choose (j-i) := by
  have h := (shared_factors (cross_products r i j k hij hjk (by omega) hap)).2
  have hc : (r-i).choose (k-i) * (k-i).choose (j-i) =
      (r-i).choose (j-i) * (r-j).choose (k-j) := by
    rw [Nat.choose_mul (by omega : j-i ≤ k-i),show r-i-(j-i)=r-j by omega,
        show k-i-(j-i)=k-j by omega]
  have he : (k-j) * (k-i).choose (j-i) = (k-i) * (k-i-1).choose (j-i) := by
    have t := Nat.choose_mul_succ_eq (k-i-1) (j-i)
    rw [show k-i-1+1=k-i by omega,show k-i-(j-i)=k-j by omega] at t
    rw [mul_comm,← t,mul_comm]
  rw [← hc] at h
  have hdiv : (k-j) * k.choose (k-j) ∣ (k-i) * (r-i).choose (k-i) *
      (k-i-1).choose (j-i) := by
    have e := Nat.mul_dvd_mul_left (k-j) h
    rw [mul_left_comm,he] at e
    convert e using 1
    ring
  have hg := separated_gcd (n := k) (b := k-j) (m := r-i) (a := k-i)
    (w := w) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact (dvd_gcd_mul_of_dvd_mul hdiv).trans (Nat.mul_dvd_mul hg dvd_rfl)

/-- Standard lower bound on a binomial, without division. -/
lemma binomial_floor (n b : ℕ) (hb : b ≤ n) : n^b ≤ b^b * n.choose b := by
  induction b generalizing n with
  | zero => simp
  | succ b ih =>
    obtain _|n := n
    · omega
    have h : b ≤ n := by omega
    have bp : 0 < b^b := by
      by_cases c : b = 0
      · simp [c]
      exact pow_pos (by omega) _
    have step : (n+1)^b ≤ (b+1)^b * n.choose b := by
      apply Nat.le_of_mul_le_mul_left _ bp
      calc
        _ = (b*(n+1))^b := by rw [mul_pow]
        _ ≤ ((b+1)*n)^b := Nat.pow_le_pow_left (by nlinarith) _
        _ = (b+1)^b * n^b := by rw [mul_pow]
        _ ≤ (b+1)^b * (b^b*n.choose b) := Nat.mul_le_mul_left _ (ih n h)
        _ = _ := by ring
    calc
      (n+1)^(b+1) = (n+1)^b * (n+1) := pow_succ _ _
      _ ≤ (b+1)^b * n.choose b * (n+1) := Nat.mul_le_mul_right _ step
      _ = (b+1)^b * ((n+1)*n.choose b) := by ring
      _ = _ := by rw [Nat.add_one_mul_choose_eq, pow_succ (b+1) b]; ring

lemma many_prime_factors (n b : ℕ) (hb : 0 < b) (hn : b^2 < n) :
    b < 2 * (n.choose b).primeFactors.card := by
  have hnb : b ≤ n := by nlinarith
  have hp : 0 < n := by omega
  have hc : 0 < n.choose b := Nat.choose_pos hnb
  have hg : n.choose b ≤ n ^ (n.choose b).primeFactors.card := by
    calc
      n.choose b = ∏ p ∈ (n.choose b).primeFactors,
          p ^ (n.choose b).factorization p := Nat.prod_primeFactors_pow_factorization hc.ne'
      _ ≤ ∏ _p ∈ (n.choose b).primeFactors, n :=
        Finset.prod_le_prod' (fun _ _ => Nat.pow_factorization_choose_le hp)
      _ = _ := by rw [Finset.prod_const]
  by_contra! bad
  have hl := binomial_floor n b hnb
  have hl2 := Nat.pow_le_pow_left (hl.trans (Nat.mul_le_mul_left _ hg)) 2
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm b 2,pow_mul b,
      mul_comm _ 2,show 2*b=b+b by omega,pow_add] at hl2
  exact (not_lt.mpr hl2) (Nat.mul_lt_mul_of_lt_of_le (Nat.pow_lt_pow_left hn hb.ne')
    (Nat.pow_le_pow_right hp bad) (pow_pos hp _))

/-- A complementary telescoping bound. Each increment can be bounded
using the value at the right endpoint of the interval. -/
private lemma gap_upper (r j k : ℕ) (hjk : j ≤ k) (hk : 2*k ≤ r) :
    ((r:ℤ)-k+1)*((r.choose k:ℤ)-r.choose j) ≤
      (r.choose k:ℤ)*((k:ℤ)-j)*((r:ℤ)-j-k) := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hj ih =>
    have hprev := ih (by omega)
    have he := choose_step r k (by omega)
    have hmon : (r.choose j : ℤ) ≤ r.choose k := by
      exact_mod_cast left_mono r j k hj (by omega)
    have hnext : (r.choose k : ℤ) ≤ r.choose (k+1) := by
      exact_mod_cast left_mono r k (k+1) (by omega) hk
    have hx := mul_nonneg (sub_nonneg.mpr hnext)
      (mul_nonneg (show (0:ℤ) ≤ k-j by omega) (show (0:ℤ) ≤ r-j-k by omega))
    push_cast at he ⊢
    nlinarith only [hprev, he, hmon, hx]

private lemma budget_int (L R A B C j k u v : ℤ)
    (hpos : 0 < B) (hk : 0 < k) (hjk : j < v) (hku : k < u)
    (hr : 0 < R) (hap : 2*B=A+C)
    (ll : A*L ≤ j*(B-A)) (lu : u*(B-A) ≤ B*L)
    (rl : B*R ≤ k*(C-B)) (ru : v*(C-B) ≤ C*R) :
    R < L ∧ k*(L-R) < L*(L+R) := by
  have e : C-B = B-A := by omega
  rw [e] at rl ru
  have hd : 0 < B-A := pos_of_mul_pos_right ((mul_pos hpos hr).trans_le rl) hk.le
  have h1 := (mul_lt_mul_of_pos_right hku hd).trans_le lu
  have h2 : R < L := lt_of_mul_lt_mul_left (rl.trans_lt h1) hpos.le
  refine ⟨h2, ?_⟩
  have h3 := ll.trans_lt ((mul_lt_mul_of_pos_right hjk hd).trans_le ru)
  have h4 : B*(L-R) < (B-A)*(L+R) := by
    nlinarith only [h3, congrArg (fun z => z*R) hap]
  apply lt_of_mul_lt_mul_left _ hpos.le
  calc
    _ = k*(B*(L-R)) := by ring
    _ < k*((B-A)*(L+R)) := mul_lt_mul_of_pos_left h4 hk
    _ = k*(B-A)*(L+R) := by ring
    _ < B*L*(L+R) := mul_lt_mul_of_pos_right h1 (by omega)
    _ = _ := by ring

/-- The right and left gap budgets are never equal. The second inequality
gives an upper bound on k because the budgets are integers. -/
lemma gap_budget (r i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : 2*k ≤ r)
    (hap : 2*r.choose j = r.choose i + r.choose k) :
    let L := (j-i)*(r-i-j)
    let R := (k-j)*(r-j-k)
    R < L ∧ k*(L-R) < L*(L+R) := by
  dsimp only
  have hl := gap_growth r i j hij.le (by omega)
  have hu := gap_upper r i j hij.le (by omega)
  have hm := gap_growth r j k hjk.le hk
  have hn := gap_upper r j k hjk.le hk
  have e : 2*(r.choose j : ℤ) = r.choose i + r.choose k := by exact_mod_cast hap
  have p : 0 < (r.choose j : ℤ) := by exact_mod_cast Nat.choose_pos (by omega : j ≤ r)
  have hb := budget_int (((j:ℤ)-i)*(r-i-j)) (((k:ℤ)-j)*(r-j-k))
    (r.choose i) (r.choose j) (r.choose k) j k (r-j+1) (r-k+1)
    p (by omega) (by omega) (by omega) (mul_pos (by omega) (by omega)) e
    (by rwa [← mul_assoc]) (by rwa [← mul_assoc])
    (by rwa [← mul_assoc]) (by rwa [← mul_assoc])
  have hlt : (k-j)*(r-j-k) < (j-i)*(r-i-j) := by
    zify [hij.le,hjk.le,show i ≤ r by omega,show j ≤ r-i by omega,
      show j ≤ r by omega, show k ≤ r-j by omega]
    exact hb.1
  refine ⟨hlt, ?_⟩
  zify [hij.le,hjk.le,show i ≤ r by omega,show j ≤ r-i by omega,
    show j ≤ r by omega, show k ≤ r-j by omega,hlt.le]
  exact hb.2

/-- When b is the larger gap, the two inequalities trap both the distance
from the center and the row size in terms of the gaps alone. -/
lemma larger_right_bounds (a b x k : ℕ) (hb : a < b) (hx : 2*b ≤ x)
    (h : b*(x-b) < a*(x+a)) (ht : k*(a*(x+a)-b*(x-b)) < a*(x+a)*(a*(x+a)+b*(x-b))) :
    b^2 < a*(2*b+a) ∧ (b-a)*(x+a) < b*(a+b) ∧
      k*(b-a)^2 < 2 * (a*b*(a+b))^2 := by
  have ex := Nat.sub_add_cancel (show b ≤ x by omega)
  have e1 : b*(x-b)+b*b = b*x := by rw [← mul_add,ex]
  have h1 : b^2 < a*(2*b+a) := by
    nlinarith only [e1,h,Nat.mul_le_mul_right (x-2*b) hb.le,
      congrArg (fun t => a*t) (Nat.sub_add_cancel hx),
      congrArg (fun t => b*t) (Nat.sub_add_cancel hx)]
  have h2 : (b-a)*(x+a) < b*(a+b) := by
    nlinarith only [h,e1,congrArg (fun t => t*(x+a)) (Nat.sub_add_cancel hb.le)]
  refine ⟨h1,h2,?_⟩
  have h3 : k < 2*(a*(x+a))^2 := by
    have hk := Nat.le_mul_of_pos_right k (Nat.sub_pos_of_lt h)
    have hi := Nat.mul_le_mul_left (a*(x+a)) h.le
    nlinarith only [ht,hk,hi]
  have h4 : a*(x+a)*(b-a) ≤ a*b*(a+b) := by
    nlinarith only [Nat.mul_le_mul_left a h2.le]
  calc
    _ < 2*(a*(x+a))^2*(b-a)^2 := Nat.mul_lt_mul_of_pos_right h3
      (pow_pos (Nat.sub_pos_of_lt hb) _)
    _ = 2*(a*(x+a)*(b-a))^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4 _)

/-- A right gap at least twice the left gap would force an absolute cutoff. -/
lemma double_cutoff (a b k : ℕ) (ha : 0 < a) (hab : 2*a ≤ b) (hk : b^2 < k)
    (hd : b*k.choose b ∣ (3*b-2).lcmUpto * (a+b-1).choose a) : b < 256 := by
  have hb : 0 < b := by omega
  have hm := Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _)
    (Nat.choose_pos (show a ≤ a+b-1 by omega))) hd
  have hc : k.choose b ≤ 256^b := by
    calc
      _ ≤ b*k.choose b := Nat.le_mul_of_pos_left _ hb
      _ ≤ _ := hm
      _ ≤ 4^(3*b-2)*2^(a+b-1) :=
        Nat.mul_le_mul (BinaryLcm.uniform _) (Nat.choose_le_two_pow _ _)
      _ ≤ 4^(3*b)*2^(2*b) := Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.pow_le_pow_right (by decide) (by omega))
      _ = 256^b := by rw [pow_mul, pow_mul, ← mul_pow]; rfl
  have h1 := (binomial_floor k b (by nlinarith)).trans (Nat.mul_le_mul_left (b^b) hc)
  rw [← mul_pow] at h1
  have := (Nat.pow_le_pow_iff_left hb.ne').mp h1
  nlinarith

lemma double_width (a b x : ℕ) (ha : 0 < a) (hab : 2*a ≤ b)
    (hw : (b-a)*(x+a) < b*(a+b)) : x+a < 3*b := by
  by_contra! hn
  have h := Nat.mul_le_mul_left (b-a) hn
  have hp := Nat.mul_le_mul_left b hab
  nlinarith only [hw,h,hp,congrArg (fun t => t*b) (Nat.sub_add_cancel (by omega : a ≤ b))]

private lemma checked_multiple (T M : ℕ)
    (ok : ((List.range T).all (fun z => decide (z+1 ∣ M))) = true) :
    T.lcmUpto ∣ M := by
  apply Finset.lcm_dvd
  intro v hv
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hv
  obtain _|v := v
  · omega
  exact of_decide_eq_true (List.all_eq_true.mp ok v (List.mem_range.mpr (by omega)))

/- Each triple gives endpoints s,t and a common multiple of all the
integers through 3t-2. All certificate entries are checked in the kernel. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private lemma band_certificate (b : ℕ) (hl : 18 ≤ b) (hu : b < 256) :
    ∃ s t M : ℕ, s ≤ b ∧ b ≤ t ∧ 0 < M ∧ (3*t-2).lcmUpto ∣ M ∧
      M*2^(t+t/2-1) < s*(s^2+1).choose s := by
  let bands : List (ℕ × ℕ × ℕ) := [
    (18,18,3099044504245996706400),
    (19,20,164249358725037825439200),
    (21,22,1182266884102822267511361600),
    (23,24,79211881234889091923261227200),
    (25,26,410555180440430163438262940577600),
    (27,30,8076030954443701744994070304101969600),
    (31,34,69720375229712477164533808935312303556800),
    (35,40,955888052326228459513511038256280353796626534577600),
    (41,50,33312720618553145840562713089120360606823375590405920630576000),
    (51,64,233398525209048950364126761403658816544333459669051688264166752003070906265328000),
    (65,84,33216117145210841975416352095172082371056423324521218824612457552866313497868591504764276025256988217808000),
    (85,116,66682271966989864015955559058916179291134400222381582126203592333211198892721609934320074124175182895708828272938094527249527200012868191653792000),
    (117,167,73239622318952846593863874519042298829761338251289259046349190034596307420803713394327759819891326985268312606648408875713314013313623337094312440663659803352061415560955398316253892220738945585450197206138869521568000),
    (168,254,668217095996703831699010221203181521712660105905603796656187446436369181976492133094373421754389193514911065032006664743127789644252830097641563804794619958005820955923151024829506191830349510029160839622593291287492745705940375824278197850937244373087828096635878438544823764537102754896095070263869080317766859478976713764160000),
    (255,255,508513210053491615922946778335621138023334340594164489255358646738076947484110513284818173955090176264847320489357071869520247919276403704305230055448705788042429747457517929895254211982895977132191398952793494669781979482220626002275708564563242967919837181539903491732610884812735196475928348470804370121820580063501279174525760000)]
  have good : (bands.all (fun u =>
      let s := u.1
      let t := u.2.1
      let M := u.2.2
      (decide (0 < M) && ((List.range (3*t-2)).all (fun z => decide (z+1 ∣ M)))) &&
      decide (M*2^(t+t/2-1) < s*((s^2+1).descFactorial s / s.factorial)))) = true := by
    unfold bands
    decide +kernel
  have cov : ((List.range 238).all (fun j => bands.any
      (fun u => decide (u.1 ≤ j+18 ∧ j+18 ≤ u.2.1)))) = true := by
    unfold bands
    decide +kernel
  have ht := List.all_eq_true.mp cov (b-18) (List.mem_range.mpr (by omega))
  obtain ⟨⟨s,t,M⟩,hm,hst⟩ := List.any_eq_true.mp ht
  have hg := List.all_eq_true.mp good (s,t,M) hm
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hg hst
  rw [Nat.sub_add_cancel hl] at hst
  refine ⟨s,t,M,hst.1,hst.2,hg.1.1,checked_multiple _ _ hg.1.2,?_⟩
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact hg.2

/- For small gaps we also test divisibility itself. A triple contains
b, the number of k values to check starting at b^2+1, and a multiple M. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private lemma tiny_certificate (a b : ℕ) (ha : 0 < a) (hab : 2*a ≤ b)
    (hs : b^2 < a*(2*b+a)) (hu : b < 18) :
    ∃ u M : ℕ, 0 < M ∧ (3*b-2).lcmUpto ∣ M ∧
      M*(a+b-1).choose a < b*(b^2+1+u).choose b ∧
      ∀ k, b^2 < k → k < b^2+1+u → ¬ b*k.choose b ∣ M*(a+b-1).choose a := by
  let table : List (ℕ × ℕ × ℕ) := [
    (2,1,12),
    (3,5,420),
    (4,5,2520),
    (5,18,360360),
    (6,7,720720),
    (7,29,232792560),
    (8,6,232792560),
    (9,16,26771144400),
    (10,0,80313433200),
    (11,32,72201776446800),
    (12,4,144403552893600),
    (13,0,5342931457063200),
    (14,0,5342931457063200),
    (15,0,9419588158802421600),
    (16,0,9419588158802421600),
    (17,0,3099044504245996706400)]
  let bin := fun n k : ℕ => n.descFactorial k / k.factorial
  have good : (table.all (fun z =>
      let t := z.1
      let u := z.2.1
      let M := z.2.2
      (decide (0 < M) && (List.range (3*t-2)).all (fun v => decide (v+1 ∣ M))) &&
      (List.range (t/2+1)).all (fun c =>
        if t^2 < c*(2*t+c) then
          let y := M*bin (c+t-1) c
          decide (y < t*bin (t^2+1+u) t) && (List.range u).all
            (fun d => decide (¬ t*bin (t^2+1+d) t ∣ y))
        else true))) = true := by
    unfold table bin
    decide +kernel
  have cov : ((List.range 16).all (fun j => table.any
      (fun z => decide (z.1 = j+2)))) = true := by
    unfold table
    decide +kernel
  have ht := List.all_eq_true.mp cov (b-2) (List.mem_range.mpr (by omega))
  obtain ⟨⟨t,u,M⟩,hm,he⟩ := List.any_eq_true.mp ht
  have he' : t=b := (of_decide_eq_true he : t=b-2+2).trans (by omega)
  subst t
  have hg := List.all_eq_true.mp good (b,u,M) hm
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hg
  have hc := List.all_eq_true.mp hg.2 a (List.mem_range.mpr (by omega))
  simp only [hs, if_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  refine ⟨u,M,hg.1.1,checked_multiple _ _ hg.1.2,?_,?_⟩
  · simp only [Nat.choose_eq_descFactorial_div_factorial]
    exact hc.1
  intro k hl hk
  have hn := List.all_eq_true.mp hc.2 (k-(b^2+1)) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le (show b^2+1 ≤ k by omega)] at hn
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  exact of_decide_eq_true hn

private lemma lcm_increasing {s t : ℕ} (h : s ≤ t) :
    s.lcmUpto ∣ t.lcmUpto := by
  apply Finset.lcm_dvd
  intro z hz
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hz
  exact divides_lcm lo (hi.trans h)

private lemma finite_exclusion (a b k : ℕ) (ha : 0 < a) (hab : 2*a ≤ b)
    (hs : b^2 < a*(2*b+a)) (hk : b^2 < k)
    (hd : b*k.choose b ∣ (3*b-2).lcmUpto * (a+b-1).choose a) : False := by
  have hb : 0 < b := by omega
  have h1 : 0 < (a+b-1).choose a := Nat.choose_pos (by omega)
  by_cases small : b < 18
  · obtain ⟨u,M,hM,hm,ht,he⟩ := tiny_certificate a b ha hab hs small
    have h' := hd.trans (Nat.mul_dvd_mul hm (dvd_refl _))
    rcases le_or_gt (b^2+1+u) k with e|e
    · exact (not_lt_of_ge ((Nat.mul_le_mul_left b (Nat.choose_le_choose b e)).trans
        (Nat.le_of_dvd (Nat.mul_pos hM h1) h'))) ht
    exact he k hk e h'
  obtain ⟨s,t,M,hl,hu,hM,hm,ht⟩ := band_certificate b (by omega)
    (double_cutoff a b k ha hab hk hd)
  have hb2 : 2*b ≤ k := by nlinarith
  have hsv : s^2+1 ≤ k := by nlinarith [Nat.pow_le_pow_left hl 2]
  have hc : (s^2+1).choose s ≤ k.choose b :=
    (Nat.choose_le_choose s hsv).trans (left_mono k s b hl hb2)
  have hdiv : (3*b-2).lcmUpto ∣ M :=
    (lcm_increasing (by omega : 3*b-2 ≤ 3*t-2)).trans hm
  have ht' := (Nat.choose_le_two_pow (a+b-1) a).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : a+b-1 ≤ t+t/2-1))
  have hlink := Nat.le_of_dvd (Nat.mul_pos hM h1)
    (hd.trans (Nat.mul_dvd_mul hdiv (dvd_refl _)))
  exact (not_lt_of_ge ((Nat.mul_le_mul hl hc).trans
    (hlink.trans (Nat.mul_le_mul_left _ ht')))) ht

/-- Uniform exclusion for all rows, independent of either gap size. -/
theorem right_lt_twice_left (r i j k : ℕ) (hij : i < j) (hjk : j < k)
    (hk : 2*k ≤ r) (hap : 2*r.choose j = r.choose i + r.choose k) :
    k-j < 2*(j-i) := by
  let a := j-i
  let b := k-j
  let x := r-2*j
  have hb : 0 < b := by dsimp [b]; omega
  have ha : 0 < a := by dsimp [a]; omega
  have hx : 2*b ≤ x := by dsimp [b,x]; omega
  have ht : x-b = r-j-k := by dsimp [x,b]; omega
  have hs : x+a = r-i-j := by dsimp [x,a]; omega
  change b < 2*a
  by_contra! hab
  have h0 := gap_budget r i j k hij hjk hk hap
  dsimp only at h0
  rw [← ht,← hs] at h0
  obtain ⟨hl,hw,_⟩ := larger_right_bounds a b x k (by omega) hx h0.1 h0.2
  have hw' := double_width a b x ha hab hw
  have hdk : b^2 < k := calc
    _ = b*b := sq b
    _ ≤ b*(x-b) := Nat.mul_le_mul_left _ (by omega)
    _ < k := by rw [ht]; exact right_gap_bound r i j k hij hjk hk hap
  have hdiv := strip_transfer r i j k (3*b-2) hij hjk hk hap (by omega)
  rw [show k-i-1=a+b-1 by dsimp [a,b]; omega] at hdiv
  exact finite_exclusion a b k ha hab hl hdk hdiv

/-- A quantitative uniform estimate. In particular, for a sequence of
APs with row indices tending to infinity the right/left gap ratio has limsup at most one. -/
lemma proportional_cutoff (r i j k q : ℕ) (hi : i < j) (hj : j < k) (hk : 2*k ≤ r)
    (hap : 2*r.choose j = r.choose i + r.choose k) (h : (q+1)*(j-i) ≤ q*(k-j)) :
    r < 3 * 2^(8*q+8) := by
  let a := j-i
  let b := k-j
  let x := r-2*j
  have ha : 0 < a := by dsimp [a]; omega
  have hb : 0 < b := by dsimp [b]; omega
  change (q+1)*a ≤ q*b at h
  have hab : a < b := by
    by_contra! hn
    nlinarith only [h,ha,Nat.mul_le_mul_left q hn]
  have hx : 2*b ≤ x := by dsimp [x,b]; omega
  have hs : x+a = r-i-j := by dsimp [x,a]; omega
  have ht : x-b = r-j-k := by dsimp [x,b]; omega
  have h0 := gap_budget r i j k hi hj hk hap
  dsimp only at h0
  rw [← ht,← hs] at h0
  obtain ⟨_,hw,_⟩ := larger_right_bounds a b x k hab hx h0.1 h0.2
  have h1 : a+b ≤ (2*q+1)*(b-a) := by
    nlinarith only [h,congrArg (fun z => (2*q+1)*z) (Nat.sub_add_cancel hab.le)]
  have h2 : x+a < (2*q+1)*b := by
    apply Nat.lt_of_mul_lt_mul_left (a := b-a)
    exact hw.trans_le ((Nat.mul_le_mul_left _ h1).trans (by ring_nf; exact le_rfl))
  let w := (2*q+1)*b
  have hw' : r-i-j-1 ≤ w := by dsimp [w]; omega
  have hd := strip_transfer r i j k w hi hj hk hap hw'
  rw [show k-i-1 = a+b-1 by dsimp [a,b]; omega] at hd
  change b*k.choose b ∣ w.lcmUpto*(a+b-1).choose a at hd
  let M := 2^(4*q+4)
  have hc : k.choose b ≤ M^b := by
    calc
      _ ≤ b*k.choose b := Nat.le_mul_of_pos_left _ hb
      _ ≤ _ := Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _)
        (Nat.choose_pos (show a ≤ a+b-1 by omega))) hd
      _ ≤ 4^w*2^(a+b-1) := Nat.mul_le_mul (BinaryLcm.uniform _) (Nat.choose_le_two_pow _ _)
      _ ≤ 4^w*2^(2*b) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = M^b := by
        dsimp [w,M]
        rw [show (4:ℕ)=2^2 by decide, ← pow_mul, ← pow_add, ← pow_mul, show
          2*((2*q+1)*b)+2*b=(4*q+4)*b by ring]
        rfl
  have hl := (binomial_floor k b (by dsimp [b];omega)).trans (Nat.mul_le_mul_left (b^b) hc)
  rw [← mul_pow] at hl
  have h3 := (Nat.pow_le_pow_iff_left hb.ne').mp hl
  have hr := right_gap_bound r i j k hi hj hk hap
  change b*(r-j-k) < k at hr
  have h4 : b*b < k := (Nat.mul_le_mul_left _ (by omega : b ≤ r-j-k)).trans_lt hr
  have h5 : b < M := Nat.lt_of_mul_lt_mul_left (h4.trans_le h3)
  have h6 := Nat.le_mul_of_pos_left (r-j-k) hb
  have h7 : M*M=2^(8*q+8) := by dsimp [M]; rw [←pow_add]; congr 1; omega
  have h8 := Nat.mul_le_mul_right M h5.le
  omega

/-- Strictly increasing first differences give a strict secant inequality. -/
lemma secants (f : ℕ → ℤ) (i j k : ℕ) (hi : i < j) (hj : j < k)
    (h : ∀ t, i ≤ t → t+1 < k → f (t+1) - f t < f (t+2) - f (t+1)) :
    ((k:ℤ)-j)*(f j-f i) < ((j:ℤ)-i)*(f k-f j) := by
  let d := fun t => f (t+1) - f t
  have hm : ∀ u v, i ≤ u → u < v → v < k → d u < d v := by
    intro u v hu hv
    induction v, hv using Nat.le_induction with
    | base => exact fun hk => h u hu hk
    | succ t ht ih =>
      intro htk
      exact (ih (by omega)).trans (h t (by omega) htk)
  have h1 : f j-f i < ((j:ℤ)-i)*d j := by
    rw [← sum_Ico_sub f hi.le]
    have hsum : (∑ t ∈ Ico i j, d t) < ∑ _t ∈ Ico i j, d j := by
      apply sum_lt_sum_of_nonempty ⟨i,mem_Ico.mpr ⟨le_rfl,hi⟩⟩
      intro t ht
      obtain ⟨hlt,htu⟩ := mem_Ico.mp ht
      exact hm t j hlt htu hj
    rw [sum_const,Nat.card_Ico,nsmul_eq_mul, Nat.cast_sub hi.le] at hsum
    exact hsum
  have h2 : ((k:ℤ)-j)*d j ≤ f k-f j := by
    rw [← sum_Ico_sub f hj.le]
    have hsum : (∑ _t ∈ Ico j k, d j) ≤ ∑ t ∈ Ico j k, d t := by
      apply sum_le_sum
      intro t ht
      obtain ⟨hlt,htu⟩ := mem_Ico.mp ht
      rcases hlt.eq_or_lt with rfl|e
      · exact le_rfl
      exact (hm j t hi.le e htu).le
    rw [sum_const,Nat.card_Ico,nsmul_eq_mul, Nat.cast_sub hj.le] at hsum
    exact hsum
  calc
    _ < ((k:ℤ)-j)*(((j:ℤ)-i)*d j) := mul_lt_mul_of_pos_left h1 (by omega)
    _ = ((j:ℤ)-i)*(((k:ℤ)-j)*d j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by omega)

lemma second_difference (r t : ℕ) (ht : t+2 ≤ r) :
    (((r.choose (t+2) : ℤ)-r.choose (t+1)) - ((r.choose (t+1) : ℤ)-r.choose t)) *
      ((r:ℤ)-t)*(t+2) =
      (r.choose (t+1) : ℤ) * (((r:ℤ)-2*(t+1))^2-(r+2)) := by
  have h1 := Nat.choose_succ_right_eq r t
  have h2 := Nat.choose_succ_right_eq r (t+1)
  zify [show t ≤ r by omega,show t+1 ≤ r by omega] at h1 h2
  linear_combination -(t+2:ℤ)*h1+((r:ℤ)-t)*h2

lemma curvature_sign (r t : ℕ) (ht : 2*(t+2) ≤ r) :
    let a := (r.choose (t+1):ℤ) - r.choose t
    let b := (r.choose (t+2):ℤ) - r.choose (t+1)
    ((r+2 < (r-2*(t+1))^2) → a < b) ∧
    (((r-2*(t+1))^2 < r+2) → b < a) := by
  dsimp only
  have h := second_difference r t (by omega)
  have hc : (0:ℤ) < r.choose (t+1) := by
    exact_mod_cast Nat.choose_pos (by omega : t+1 ≤ r)
  have hp : (0:ℤ) < (r-t:ℤ)*(t+2) := mul_pos (by omega) (by omega)
  rw [mul_assoc] at h
  constructor
  · intro e
    zify [show 2*(t+1) ≤ r by omega] at e
    have h1 := mul_pos hc (sub_pos.mpr e)
    rw [←h] at h1
    exact sub_pos.mp (pos_of_mul_pos_left h1 hp.le)
  · intro e
    zify [show 2*(t+1) ≤ r by omega] at e
    have h1 := mul_neg_of_pos_of_neg hc (sub_neg.mpr e)
    rw [←h] at h1
    exact sub_neg.mp (neg_of_mul_neg_left h1 hp.le)

/-- Equal gaps must straddle the change of curvature. One side of this
restriction still holds for each of the two asymmetric cases. -/
lemma curvature_bounds (r i j k : ℕ) (hi : i < j) (hj : j < k) (hk : 2*k ≤ r)
    (hap : 2*r.choose j = r.choose i + r.choose k)
    (hinc : r.choose i ≤ r.choose j) :
    (j-i ≤ k-j → (r-2*k+2)^2 ≤ r+2) ∧
    (k-j ≤ j-i → r+2 ≤ (r-2*i-2)^2) := by
  have hdiff : (r.choose k:ℤ)-r.choose j = (r.choose j:ℤ)-r.choose i := by omega
  have hnonneg : (0:ℤ) ≤ (r.choose j:ℤ)-r.choose i := by omega
  constructor
  · intro h
    by_contra! hn
    have hconv : ∀ t, i ≤ t → t+1 < k →
        (r.choose (t+1):ℤ)-r.choose t < (r.choose (t+2):ℤ)-r.choose (t+1) := by
      intro t _ ht
      apply (curvature_sign r t (by omega)).1
      exact hn.trans_le (Nat.pow_le_pow_left (by omega) _)
    have he := secants (fun t => (r.choose t:ℤ)) i j k hi hj hconv
    rw [hdiff] at he
    exact (not_lt.mpr (mul_le_mul_of_nonneg_right
      (by omega : (j:ℤ)-i ≤ (k:ℤ)-j) hnonneg)) he
  · intro h
    by_contra! hn
    have hconc : ∀ t, i ≤ t → t+1 < k →
        -(r.choose (t+1):ℤ) - -(r.choose t:ℤ) <
        -(r.choose (t+2):ℤ) - -(r.choose (t+1):ℤ) := by
      intro t hu ht
      have ht' := (curvature_sign r t (by omega)).2
        ((Nat.pow_le_pow_left (by omega : r-2*(t+1) ≤ r-2*i-2) 2).trans_lt hn)
      omega
    have he := secants (fun t => -(r.choose t:ℤ)) i j k hi hj hconc
    have he' : ((j:ℤ)-i)*((r.choose k:ℤ)-r.choose j) <
        ((k:ℤ)-j)*((r.choose j:ℤ)-r.choose i) := by linarith only [he]
    rw [hdiff] at he'
    exact (not_lt.mpr (mul_le_mul_of_nonneg_right
      (by omega : (k:ℤ)-j ≤ (j:ℤ)-i) hnonneg)) he'

/-- The complementary common-divisor restriction uses the interval on
the other side of the middle column. -/
lemma left_transfer (r i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : 2*k ≤ r)
    (hap : 2*r.choose j = r.choose i + r.choose k) :
    (j-i) * (r-i).choose (j-i) ∣ (r-2*i-1).lcmUpto * (k-i-1).choose (k-j) := by
  have h := (shared_factors (cross_products r i j k hij hjk (by omega) hap)).1
  have hc : k.choose (k-i) * (k-i).choose (k-j) = j.choose (j-i) * k.choose (k-j) := by
    rw [Nat.choose_mul (by omega : k-j ≤ k-i),show k-(k-j)=j by omega,
        show k-i-(k-j)=j-i by omega,mul_comm]
  have he : (j-i) * (k-i).choose (k-j) = (k-i) * (k-i-1).choose (k-j) := by
    have t := Nat.choose_mul_succ_eq (k-i-1) (k-j)
    rw [show k-i-1+1=k-i by omega,show k-i-(k-j)=j-i by omega] at t
    rw [mul_comm,← t,mul_comm]
  rw [← hc] at h
  have hdiv : (j-i) * (r-i).choose (j-i) ∣ (k-i) * k.choose (k-i) *
      (k-i-1).choose (k-j) := by
    have e := Nat.mul_dvd_mul_left (j-i) h
    rw [mul_left_comm,he] at e
    convert e using 1
    ring
  have hg := separated_gcd (n := k) (b := k-i) (m := r-i) (a := j-i)
    (w := r-2*i-1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [Nat.gcd_comm] at hg
  exact (dvd_gcd_mul_of_dvd_mul hdiv).trans (Nat.mul_dvd_mul hg dvd_rfl)

lemma binomial_compare (n j a : ℕ) (ha : a ≤ j) (hj : j ≤ n) :
    n^a * j.choose a ≤ j^a * n.choose a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h0 : n * (j-a) ≤ j * (n-a) := by
      nlinarith only [Nat.mul_le_mul_right a hj,
        congrArg (fun z => n*z) (Nat.sub_add_cancel (by omega : a ≤ j)),
        congrArg (fun z => j*z) (Nat.sub_add_cancel (by omega : a ≤ n))]
    apply Nat.le_of_mul_le_mul_right _ (show 0 < a+1 by omega)
    rw [mul_assoc,mul_assoc (j^(a+1)),Nat.choose_succ_right_eq,Nat.choose_succ_right_eq,
      pow_succ,pow_succ]
    calc
      _ = (n^a * j.choose a) * (n*(j-a)) := by ring
      _ ≤ (j^a * n.choose a) * (j*(n-a)) := Nat.mul_le_mul (ih (by omega)) h0
      _ = _ := by ring

lemma power_imbalance (r i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : 2*k ≤ r)
    (hap : 2*r.choose j = r.choose i + r.choose k) :
    (r-i)^(j-i) ≤ j^(j-i) * k.choose (k-j) := by
  have h := (shared_factors (cross_products r i j k hij hjk (by omega) hap)).1
  have hp : 0 < j.choose (j-i) := Nat.choose_pos (by omega)
  have he := Nat.le_of_dvd (Nat.mul_pos hp (Nat.choose_pos (by omega))) h
  apply Nat.le_of_mul_le_mul_right _ hp
  exact (binomial_compare _ _ _ (by omega) (by omega)).trans
    ((Nat.mul_le_mul_left _ he).trans (by ring_nf; exact le_rfl))

lemma stretched_power (j a t : ℕ) (hpos : 0 < j) (hj : j ≤ t*a) :
    2*j^t ≤ (j+a)^t := by
  have aux (u : ℕ) : (j+u*a)*j^u ≤ j*(j+a)^u := by
    induction u with
    | zero => simp
    | succ u ih =>
      calc
        _ = ((j+(u+1)*a)*j)*j^u := by ring
        _ ≤ ((j+u*a)*(j+a))*j^u := Nat.mul_le_mul_right _ (by nlinarith only [Nat.zero_le (u*a*a)])
        _ = (j+u*a)*j^u*(j+a) := by ring
        _ ≤ j*(j+a)^u*(j+a) := Nat.mul_le_mul_right _ ih
        _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ hpos
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (by omega : j*2 ≤ j+t*a)).trans (aux t)

private lemma epoch_size (v : ℕ) (hv : 3 ≤ v) : 8*(v+1) ≤ 2^(2*v) := by
  induction v, hv using Nat.le_induction with
  | base => decide
  | succ v _ ih =>
    rw [show 2*(v+1) = 2*v+2 by omega, pow_add]
    omega

/-- The binomial ratio already forces the left gap to be sublinear.
Use an epoch of eight binary digits to avoid real logarithms. -/
lemma epoch_gaps (k j a b v : ℕ) (hv : 3 ≤ v) (hj : 0 < j) (hjk : j ≤ k)
    (hl : 2^(8*v) ≤ k) (hu : k < 2^(8*(v+1))) (hb : b^2 < k)
    (hd : (j+a)^a ≤ j^a*k^b) :
    a*2^v ≤ k ∧ b*2^(4*v) < k := by
  have hr : b*2^(4*v) < k := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow,←pow_mul,show 4*v*2=8*v by omega, sq k]
    exact Nat.mul_lt_mul_of_lt_of_le hb hl (by omega)
  refine ⟨?_,hr⟩
  by_contra! ht
  let P := 2^v
  have h0 := stretched_power j a P hj (by dsimp [P]; rw [mul_comm];omega)
  have h1 : 2^a ≤ k^(b*P) := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos (pow_pos hj P) a)
    calc
      _ = (2*j^P)^a := (mul_pow _ _ _).symm
      _ ≤ ((j+a)^P)^a := Nat.pow_le_pow_left h0 a
      _ = ((j+a)^a)^P := by rw [←pow_mul,←pow_mul,mul_comm P a]
      _ ≤ (j^a*k^b)^P := Nat.pow_le_pow_left hd _
      _ = _ := by rw [mul_pow,←pow_mul j a P,←pow_mul j P a,←pow_mul k b P,
                        mul_comm P a,mul_comm (j ^ (a*P))]
  have h2 := h1.trans (Nat.pow_le_pow_left hu.le _)
  rw [← pow_mul] at h2
  have h3 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2
  have h4 : a*2^v ≤ b*2^(4*v) := by
    calc
      _ ≤ 8*(v+1)*(b*P)*2^v := Nat.mul_le_mul_right _ h3
      _ ≤ 2^(2*v)*(b*P)*2^v :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (epoch_size v hv))
      _ = b*2^(4*v) := by
        dsimp [P]
        rw [show 4*v=2*v+v+v by omega, pow_add, pow_add]
        ring
  omega

private lemma transfer_size (n d e w u : ℕ) (hd : 0 < d) (hn : d ≤ n)
    (he : 0 < e) (h : d*n.choose d ∣ w.lcmUpto * (d+e-1).choose e)
    (big : d*2^u ≤ n) : u*d ≤ 2*w+(d+e-1) := by
  have hd' : 0 < (d+e-1).choose e := Nat.choose_pos (by omega)
  have h0 := (Nat.le_mul_of_pos_left _ hd).trans
    (Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _) hd') h)
  have h1 : n.choose d ≤ 2^(2*w+(d+e-1)) := by
    apply h0.trans
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul (BinaryLcm.uniform _) (Nat.choose_le_two_pow _ _)
  have h2 := (Nat.pow_le_pow_left big d).trans
    ((binomial_floor n d hn).trans (Nat.mul_le_mul_left _ h1))
  rw [mul_pow,← pow_mul] at h2
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_mul_le_mul_left h2 (pow_pos hd _))

/-- Both gaps are at most a constant times the distance from the center
divided by the logarithm of the last column, uniformly over all triples. -/
theorem logarithmic_gaps (r i j k u : ℕ) (hi : i < j) (hj : j < k) (hk : 2*k ≤ r)
    (hap : 2*r.choose j = r.choose i + r.choose k)
    (hlarge : 2^(8*(u+8)) ≤ k) :
    u*(j-i) < 2*(r-2*j) ∧ u*(k-j) < r-2*j := by
  let a := j-i
  let b := k-j
  let x := r-2*j
  let v := Nat.log 2 k / 8
  have ha : 0 < a := by dsimp [a];omega
  have hb : 0 < b := by dsimp [b];omega
  have hpos : 0 < k := by omega
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) hlarge
  have hu : u+8 ≤ v := by dsimp [v];omega
  have hl : 2^(8*v) ≤ k :=
    (Nat.pow_le_pow_right (by decide) (show 8*v ≤ Nat.log 2 k by dsimp [v];omega)).trans
      (Nat.pow_log_le_self _ hpos.ne')
  have hh : k < 2^(8*(v+1)) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).trans_le
      (Nat.pow_le_pow_right (by decide) (by dsimp [v];omega))
  have hr : b^2 < k := by
    rw [sq]
    exact (Nat.mul_le_mul_left b (by dsimp [b];omega : b ≤ r-j-k)).trans_lt
      (right_gap_bound r i j k hi hj hk hap)
  have hj1 : j+a ≤ r-i := by dsimp [a];omega
  have hlt : (j+a)^a ≤ j^a*k^b :=
    (Nat.pow_le_pow_left hj1 _).trans ((power_imbalance r i j k hi hj hk hap).trans
      (Nat.mul_le_mul_left (j^a) (Nat.choose_le_pow _ _)))
  obtain ⟨ha',hb'⟩ := epoch_gaps k j a b v (by omega) (by omega) hj.le hl hh hr hlt
  have d1 := left_transfer r i j k hi hj hk hap
  have d2 := strip_transfer r i j k (r-i-j-1) hi hj hk hap le_rfl
  rw [show k-i-1=a+b-1 by dsimp [a,b];omega] at d1
  rw [show k-i-1=b+a-1 by dsimp [a,b];omega] at d2
  have s1 := transfer_size (r-i) a b (r-2*i-1) v ha
    (by dsimp [a];omega) hb d1 (ha'.trans (by omega))
  have s2 := transfer_size k b a (r-i-j-1) (4*v) hb
    (by dsimp [b];omega) ha d2 hb'.le
  have hrel : b < 2*a := right_lt_twice_left r i j k hi hj hk hap
  have ht : x+2*a = r-2*i := by dsimp [a,x];omega
  have hw : x+a = r-i-j := by dsimp [a,x];omega
  have hx : 2*b ≤ x := by dsimp [b,x];omega
  have hw1 := Nat.mul_le_mul_right a hu
  have hw2 := Nat.mul_le_mul_right b hu
  rw [add_mul] at hw1 hw2
  rw [mul_assoc] at s2
  change u*a < 2*x ∧ u*b < x
  omega

/-- There is a prime-free interval of length j-i to the right of the
middle of the row. This applies to all three gap configurations. -/
lemma upper_prime_gap (r i j k : ℕ) (hi : i < j) (hj : j < k) (hk : 2*k ≤ r)
    (hap : 2*r.choose j = r.choose i + r.choose k) :
    ∀ p : ℕ, r-j < p → p ≤ r-i → ¬ p.Prime := by
  intro p hp hq pp
  have ha : p ∣ (r-i).choose (j-i) := pp.dvd_choose (by omega) (by omega) hq
  have hd := (shared_factors (cross_products r i j k hi hj (by omega) hap)).1
  rcases pp.dvd_mul.mp (ha.trans hd) with h|h
  · obtain ⟨z,hl,hu,hz⟩ := prime_interval pp (by omega) h
    have := Nat.le_of_dvd (show 0 < z by omega) hz
    omega
  · obtain ⟨z,hl,hu,hz⟩ := prime_interval pp (by omega) h
    have := Nat.le_of_dvd (show 0 < z by omega) hz
    omega

/-- The second prime-free interval used to truncate searches with
a right gap no shorter than the left gap. -/
lemma lower_prime_gap (r i j k : ℕ) (hi : i < j) (hj : j < k) (hk : 2*k ≤ r)
    (hap : 2*r.choose j = r.choose i + r.choose k) (hcurv : (r-2*k+2)^2 ≤ r+2)
    (ha : j-i ≤ k-j) (hb : 6 ≤ k-j) :
    ∀ p : ℕ, j < p → p ≤ k → ¬ p.Prime := by
  intro p lo up pp
  have hs : (k-j)^2 < k := by
    rw [sq]
    exact (Nat.mul_le_mul_left _ (by omega : k-j ≤ r-j-k)).trans_lt
      (right_gap_bound r i j k hi hj hk hap)
  have ht : 6*(k-j) < k := by nlinarith
  have hd : p ∣ k.choose (k-j) := pp.dvd_choose (by omega) (by omega) up
  have hm : p ∈ (k.choose (k-j)).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨pp, hd, (Nat.choose_pos (by omega)).ne'⟩
  have he := (Nat.mem_primesLE.mp ((gap_smooth r i j k hi hj hk hap).1 hm)).1
  have hk' : 36 < k := by omega
  have hx : 4*(r-2*k) < k := by
    by_contra! hn
    have ht' := Nat.pow_le_pow_left hn 2
    have hc : (r-2*k)^2 ≤ 2*k := by
      nlinarith only [hcurv,Nat.sub_add_cancel hk,Nat.zero_le (r-2*k)]
    nlinarith only [ht',hc,hk']
  omega

/-- Equal spacings of at least four must cross the change of curvature. -/
def H1 : Prop :=
  ∀ r i j k : ℕ, 24 ≤ r → i < j → j < k → 2*k ≤ r →
    4 ≤ k-j → j-i = k-j → (k-j)*(r-j-k) < k →
    (r-2*k+2)^2 ≤ r+2 → r+2 ≤ (r-2*i-2)^2 →
    k-j < 2*Nat.primeCounting (r-i-j-1) →
    (k-j)*k.choose (k-j) ∣ (r-i-j-1).lcmUpto * (k-i-1).choose (j-i) →
    (∀ p : ℕ, r-j < p → p ≤ r-i → ¬ p.Prime) →
    2*r.choose j = r.choose i + r.choose k →
    IsSquare (r+2) ∨ IsSquare (r+4)

/-- Longer right gap. For each fixed pair of gaps this is a bounded search.
The proportional cutoff is uniform as both gaps vary. -/
def H2 : Prop :=
  ∀ r i j k : ℕ, 24 ≤ r → i < j → j < k → 2*k ≤ r →
    j-i < k-j → k-j < 2*(j-i) → (k-j)*(r-j-k) < k →
    (r-2*k+2)^2 ≤ r+2 →
    (k-j-(j-i))*(r-i-j) < (k-j)*(k-i) →
    k*(k-j-(j-i))^2 < 2*((j-i)*(k-j)*(k-i))^2 →
    (6 ≤ k-j → ∀ p : ℕ, j < p → p ≤ k → ¬ p.Prime) →
    (∀ q : ℕ, (q+1)*(j-i) ≤ q*(k-j) → r < 3*2^(8*q+8)) →
    (k-j)*k.choose (k-j) ∣ (r-i-j-1).lcmUpto * (k-i-1).choose (j-i) →
    (∀ p : ℕ, r-j < p → p ≤ r-i → ¬ p.Prime) →
    2*r.choose j = r.choose i + r.choose k →
    IsSquare (r+2) ∨ IsSquare (r+4)

/-- Longer left gap. The two-column bounds constrain even unbounded gaps. -/
def H3 : Prop :=
  ∀ r i j k : ℕ, 24 ≤ r → i < j → j < k → 2*k ≤ r →
    3 ≤ j-i → k-j < j-i → (k-j)*(r-j-k) < k →
    r+2 ≤ (r-2*i-2)^2 →
    (r-i)^(j-i) ≤ j^(j-i) * k.choose (k-j) →
    (j-i)*(r-i).choose (j-i) ∣ (r-2*i-1).lcmUpto * (k-i-1).choose (k-j) →
    (∀ u : ℕ, 2^(8*(u+8)) ≤ k → u*(j-i) < 2*(r-2*j) ∧ u*(k-j) < r-2*j) →
    (∀ p : ℕ, r-j < p → p ≤ r-i → ¬ p.Prime) →
    2*r.choose j = r.choose i + r.choose k →
    IsSquare (r+2) ∨ IsSquare (r+4)

lemma classify_left (h1 : H1) (h2 : H2) (h3 : H3) (r i j k : ℕ) (hr : 24 ≤ r)
    (hij : i < j) (hjk : j < k) (hk : 2*k ≤ r)
    (hap : 2*r.choose j = r.choose i + r.choose k) : IsSquare (r+2) ∨ IsSquare (r+4) := by
  have hgap := right_gap_bound r i j k hij hjk hk hap
  have hcurve := curvature_bounds r i j k hij hjk hk hap (left_mono r i j hij.le (by omega))
  have hup := upper_prime_gap r i j k hij hjk hk hap
  have hdiv := strip_transfer r i j k (r-i-j-1) hij hjk hk hap le_rfl
  rcases lt_trichotomy (j-i) (k-j) with he|he|he
  · have ht := gap_budget r i j k hij hjk hk hap
    dsimp only at ht
    rw [show r-i-j=r-2*j+(j-i) by omega,show r-j-k=r-2*j-(k-j) by omega] at ht
    obtain ⟨_,hw,hp⟩ := larger_right_bounds (j-i) (k-j) (r-2*j) k he (by omega) ht.1 ht.2
    rw [show r-2*j+(j-i)=r-i-j by omega,show j-i+(k-j)=k-i by omega] at hw
    rw [show j-i+(k-j)=k-i by omega] at hp
    exact h2 r i j k hr hij hjk hk he (right_lt_twice_left r i j k hij hjk hk hap)
      hgap (hcurve.1 he.le) hw hp
      (lower_prime_gap r i j k hij hjk hk hap (hcurve.1 he.le) he.le)
      (fun q => proportional_cutoff r i j k q hij hjk hk hap)
      hdiv hup hap
  · by_cases hd4 : 4 ≤ k-j
    · have hs : (k-j)^2 < k := by
        rw [sq]
        exact (Nat.mul_le_mul_left _ (by omega : k-j ≤ r-j-k)).trans_lt hgap
      have hp := many_prime_factors k (k-j) (by omega) hs
      have hb := card_le_card (gap_smooth r i j k hij hjk hk hap).1
      rw [Nat.primesLE_card_eq_primeCounting] at hb
      exact h1 r i j k hr hij hjk hk hd4 he hgap (hcurve.1 he.le) (hcurve.2 he.ge)
        (hp.trans_le (Nat.mul_le_mul_left 2 hb)) hdiv hup hap
    let d := j-i
    have hj : j=i+d := by dsimp [d]; omega
    have hlast : k=i+2*d := by dsimp [d]; omega
    have hd : 0 < d := by dsimp [d]; omega
    rw [hj, hlast] at hap
    have hcases : d=1 ∨ d=2 ∨ d=3 := by dsimp [d];omega
    rcases hcases with h | h | h
    · rw [h] at hap
      exact Or.inl (consecutive_square r i (by omega) hap)
    · rw [h] at hap
      exact Or.inr (step_two_square r i (by omega) hap)
    · rw [h] at hap
      exact (step_three_excluded r i (by omega) (by omega) hap).elim
  · by_cases hd : 3 ≤ j-i
    · exact h3 r i j k hr hij hjk hk hd he hgap (hcurve.2 he.le)
        (power_imbalance r i j k hij hjk hk hap) (left_transfer r i j k hij hjk hk hap)
        (fun u => logarithmic_gaps r i j k u hij hjk hk hap) hup hap
    rw [show j=i+2 by omega,show k=i+3 by omega] at hap
    rcases span_three_rows r i (by omega) hap with e | e <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/48f72fe18931a2e5a8c1789da3224ebe37516ee7/reductions/oeis-a062730.R2.lean#L360-L628
lemma large_rows (h1 : H1) (h2 : H2) (h3 : H3) (r : ℕ) (hr : 24 ≤ r) (h : HasThreeTermAP r) :
    IsSquare (r+2) ∨ IsSquare (r+4) := by
  obtain ⟨i,j,k,hij,hjk,hkr,hab,hbc,hap⟩ := h
  have hir : i ≤ r := by omega
  have hjr : j ≤ r := by omega
  apply classify_left h1 h2 h3 r (min i (r-i)) (min j (r-j)) (min k (r-k)) hr
    (left_lt r i j hir hjr hab) (left_lt r j k hjr hkr hbc) (left_half r k)
  simpa only [left_value r i hir, left_value r j hjr, left_value r k hkr] using hap

/- The published square-offset witnesses and enumeration from oeis-a062730.R1. -/

lemma choose_succ_rel (n k : ℕ) : (n.choose (k + 1) : ℤ) * (k + 1) = n.choose k * (n - k : ℕ) := by
  exact_mod_cast Nat.choose_succ_right_eq n k

/-- Consecutive entries `t, t+1, t+2` of row `2t+m+2` when `2t+m+4 = m^2`. -/
lemma ap_consecutive (m t : ℕ) (hm : 3 ≤ m) (ht : 2 * t + m + 4 = m ^ 2) :
    HasThreeTermAP (2 * t + m + 2) := by
  set r := 2 * t + m + 2 with hr
  have h1 := choose_succ_rel r t
  have h2 := choose_succ_rel r (t + 1)
  have e1 : (r - t : ℕ) = t + m + 2 := by omega
  have e2 : (r - (t + 1) : ℕ) = t + m + 1 := by omega
  rw [e1] at h1
  rw [e2] at h2
  have pa : 0 < r.choose t := Nat.choose_pos (by omega)
  set a : ℤ := (r.choose t : ℤ) with ha
  set b : ℤ := (r.choose (t + 1) : ℤ) with hb
  set c : ℤ := (r.choose (t + 1 + 1) : ℤ) with hc
  have hpa : (0 : ℤ) < a := by rw [ha]; exact_mod_cast pa
  push_cast at h1 h2
  have hrel : (2 * t + m + 4 : ℤ) = (m : ℤ) ^ 2 := by exact_mod_cast ht
  have hab : a < b := by nlinarith
  have hbc : b < c := by nlinarith
  have key : (a + c) * ((t + m + 2) * (t + 2)) = 2 * b * ((t + m + 2) * (t + 2)) := by
    linear_combination (-((t : ℤ) + 2)) * h1 + ((t : ℤ) + m + 2) * h2 - b * hrel
  have hpos : ((t : ℤ) + m + 2) * (t + 2) ≠ 0 := by positivity
  have key2 := mul_right_cancel₀ hpos key
  refine ⟨t, t + 1, t + 2, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · zify; exact hab
  · zify; exact hbc
  · zify; exact key2.symm


/-- Entries `u, u+2, u+4` of row `2u+m+4` when `2u+m+8 = m^2`. -/
lemma ap_step2 (m u : ℕ) (hm : 4 ≤ m) (hu : 2 * u + m + 8 = m ^ 2) :
    HasThreeTermAP (2 * u + m + 4) := by
  set r := 2 * u + m + 4 with hr
  have g1 := choose_succ_rel r u
  have g2 := choose_succ_rel r (u + 1)
  have g3 := choose_succ_rel r (u + 2)
  have g4 := choose_succ_rel r (u + 3)
  have e1 : (r - u : ℕ) = u + m + 4 := by omega
  have e2 : (r - (u + 1) : ℕ) = u + m + 3 := by omega
  have e3 : (r - (u + 2) : ℕ) = u + m + 2 := by omega
  have e4 : (r - (u + 3) : ℕ) = u + m + 1 := by omega
  rw [e1] at g1
  rw [e2] at g2
  rw [e3] at g3
  rw [e4] at g4
  have pa : 0 < r.choose u := Nat.choose_pos (by omega)
  set a : ℤ := (r.choose u : ℤ) with ha
  set b1 : ℤ := (r.choose (u + 1) : ℤ) with hb1
  set b : ℤ := (r.choose (u + 1 + 1) : ℤ) with hb
  set c1 : ℤ := (r.choose (u + 2 + 1) : ℤ) with hc1
  set c : ℤ := (r.choose (u + 3 + 1) : ℤ) with hc
  have hpa : (0 : ℤ) < a := by rw [ha]; exact_mod_cast pa
  push_cast at g1 g2 g3 g4
  have hrel : (2 * u + m + 8 : ℤ) = (m : ℤ) ^ 2 := by exact_mod_cast hu
  have hm' : (4 : ℤ) ≤ m := by exact_mod_cast hm
  have hab1 : a < b1 := by nlinarith
  have hb1b : b1 < b := by nlinarith
  have hbc1 : b < c1 := by nlinarith
  have hc1c : c1 < c := by nlinarith
  have hA : b * ((u + 1) * (u + 2)) = a * ((u + m + 4) * (u + m + 3)) := by
    linear_combination ((u : ℤ) + 1) * g2 + ((u : ℤ) + m + 3) * g1
  have hC : c * ((u + 3) * (u + 4)) = b * ((u + m + 2) * (u + m + 1)) := by
    linear_combination ((u : ℤ) + 3) * g4 + ((u : ℤ) + m + 1) * g3
  have key : (a + c) * (((u + m + 4) * (u + m + 3)) * ((u + 3) * (u + 4))) =
      2 * b * (((u + m + 4) * (u + m + 3)) * ((u + 3) * (u + 4))) := by
    linear_combination (-(((u : ℤ) + 3) * (u + 4))) * hA + (((u : ℤ) + m + 4) * (u + m + 3)) * hC +
      b * (-(m : ℤ) ^ 2 - 4 * m * u - 11 * m - 4 * u ^ 2 - 22 * u - 30) * hrel
  have hpos : (((u : ℤ) + m + 4) * (u + m + 3)) * ((u + 3) * (u + 4)) ≠ 0 := by positivity
  have key2 := mul_right_cancel₀ hpos key
  refine ⟨u, u + 2, u + 4, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · have : a < b := lt_trans hab1 hb1b
    zify; exact this
  · have : b < c := lt_trans hbc1 hc1c
    zify; exact this
  · zify; exact key2.symm

set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
lemma small_check : ∀ r < 24, ∀ k < r + 1, ∀ j < k, ∀ i < j,
    (r.factorial / (i.factorial * (r - i).factorial) < r.factorial / (j.factorial * (r - j).factorial) ∧
      r.factorial / (j.factorial * (r - j).factorial) < r.factorial / (k.factorial * (r - k).factorial) ∧
      2 * (r.factorial / (j.factorial * (r - j).factorial)) =
        r.factorial / (i.factorial * (r - i).factorial) +
          r.factorial / (k.factorial * (r - k).factorial)) →
    (r = 7 ∨ r = 12 ∨ r = 14 ∨ r = 19 ∨ r = 21 ∨ r = 23) := by
  decide +kernel

lemma small_rows (r : ℕ) (hr : r < 24) (h : HasThreeTermAP r) :
    r = 7 ∨ r = 12 ∨ r = 14 ∨ r = 19 ∨ r = 21 ∨ r = 23 := by
  obtain ⟨i, j, k, hij, hjk, hkr, h1, h2, h3⟩ := h
  rw [Nat.choose_eq_factorial_div_factorial (by omega : i ≤ r),
    Nat.choose_eq_factorial_div_factorial (by omega : j ≤ r)] at h1 h3
  rw [Nat.choose_eq_factorial_div_factorial (by omega : j ≤ r),
    Nat.choose_eq_factorial_div_factorial (by omega : k ≤ r)] at h2
  rw [Nat.choose_eq_factorial_div_factorial (by omega : k ≤ r)] at h3
  exact small_check r hr k (by omega) j hjk i hij ⟨h1, h2, h3⟩

lemma row_sq_sub_two (m : ℕ) (hm : 3 ≤ m) : HasThreeTermAP (m ^ 2 - 2) := by
  obtain ⟨w, hw⟩ := Nat.even_mul_pred_self m
  have hw' : m * (m - 1) = w + w := hw
  obtain ⟨s, rfl⟩ : ∃ s, m = s + 3 := ⟨m - 3, by omega⟩
  have h1 : (s + 3) * (s + 3 - 1) = (s + 3) * (s + 2) := by congr 1
  rw [h1] at hw'
  have ht : 2 * (w - 2) + (s + 3) + 4 = (s + 3) ^ 2 := by
    have : 2 ≤ w := by nlinarith
    zify [this] at hw' ⊢
    nlinarith
  have := ap_consecutive (s + 3) (w - 2) hm ht
  have hr : 2 * (w - 2) + (s + 3) + 2 = (s + 3) ^ 2 - 2 := by omega
  rwa [hr] at this

lemma row_sq_sub_four (m : ℕ) (hm : 4 ≤ m) : HasThreeTermAP (m ^ 2 - 4) := by
  obtain ⟨w, hw⟩ := Nat.even_mul_pred_self m
  have hw' : m * (m - 1) = w + w := hw
  obtain ⟨s, rfl⟩ : ∃ s, m = s + 4 := ⟨m - 4, by omega⟩
  have h1 : (s + 4) * (s + 4 - 1) = (s + 4) * (s + 3) := by congr 1
  rw [h1] at hw'
  have hu : 2 * (w - 4) + (s + 4) + 8 = (s + 4) ^ 2 := by
    have : 4 ≤ w := by nlinarith
    zify [this] at hw' ⊢
    nlinarith
  have := ap_step2 (s + 4) (w - 4) hm hu
  have hr : 2 * (w - 4) + (s + 4) + 4 = (s + 4) ^ 2 - 4 := by omega
  rwa [hr] at this

lemma row_19 : HasThreeTermAP 19 := by
  refine ⟨4, 6, 7, by omega, by omega, by omega, ?_, ?_, ?_⟩ <;>
    simp only [Nat.choose_eq_factorial_div_factorial (by omega : 4 ≤ 19),
      Nat.choose_eq_factorial_div_factorial (by omega : 6 ≤ 19),
      Nat.choose_eq_factorial_div_factorial (by omega : 7 ≤ 19)] <;> decide +kernel

/-! In the lemmas below `f` is the candidate enumeration of the rows (`f k = a (k + 1)`), given by
its first values `hs` and its even and odd branches: `f (2t) = (t+3)^2 - 4`, `f (2t+1) = (t+3)^2 - 2`. -/

lemma f_strictMono (f : ℕ → ℕ) (hs : f 0 = 7 ∧ f 1 = 12 ∧ f 2 = 14 ∧ f 3 = 19)
    (he : ∀ t, 2 ≤ t → f (2 * t) = t ^ 2 + 6 * t + 5)
    (ho : ∀ t, 2 ≤ t → f (2 * t + 1) = t ^ 2 + 6 * t + 7) : StrictMono f := by
  obtain ⟨s0, s1, s2, s3⟩ := hs
  apply strictMono_nat_of_lt_succ
  intro k
  rcases Nat.lt_or_ge k 3 with hk | hk
  · interval_cases k <;> norm_num [s0, s1, s2, s3]
  · rcases Nat.lt_or_ge k 4 with hk4 | hk4
    · have : k = 3 := by omega
      subst this
      rw [s3, show 3 + 1 = 2 * 2 by rfl, he 2 le_rfl]
      norm_num
    · rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
      · rw [he t (by omega), ho t (by omega)]
        omega
      · rw [ho t (by omega), show 2 * t + 1 + 1 = 2 * (t + 1) by ring, he (t + 1) (by omega)]
        nlinarith

lemma f_mem (f : ℕ → ℕ) (hs : f 0 = 7 ∧ f 1 = 12 ∧ f 2 = 14 ∧ f 3 = 19)
    (he : ∀ t, 2 ≤ t → f (2 * t) = t ^ 2 + 6 * t + 5)
    (ho : ∀ t, 2 ≤ t → f (2 * t + 1) = t ^ 2 + 6 * t + 7) (k : ℕ) : HasThreeTermAP (f k) := by
  obtain ⟨s0, s1, s2, s3⟩ := hs
  rcases Nat.lt_or_ge k 4 with hk | hk
  · interval_cases k
    · rw [s0]; exact row_sq_sub_two 3 (by omega)
    · rw [s1]; exact row_sq_sub_four 4 (by omega)
    · rw [s2]; exact row_sq_sub_two 4 (by omega)
    · rw [s3]; exact row_19
  · rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
    · rw [he t (by omega)]
      have := row_sq_sub_four (t + 3) (by omega)
      have e : (t + 3) ^ 2 - 4 = t ^ 2 + 6 * t + 5 := by
        have : (t + 3) ^ 2 = t ^ 2 + 6 * t + 5 + 4 := by ring
        omega
      rwa [e] at this
    · rw [ho t (by omega)]
      have := row_sq_sub_two (t + 3) (by omega)
      have e : (t + 3) ^ 2 - 2 = t ^ 2 + 6 * t + 7 := by
        have : (t + 3) ^ 2 = t ^ 2 + 6 * t + 7 + 2 := by ring
        omega
      rwa [e] at this

lemma f_surj (h1 : H1) (h2 : H2) (h3 : H3) (f : ℕ → ℕ) (hs : f 0 = 7 ∧ f 1 = 12 ∧ f 2 = 14 ∧ f 3 = 19)
    (he : ∀ t, 2 ≤ t → f (2 * t) = t ^ 2 + 6 * t + 5)
    (ho : ∀ t, 2 ≤ t → f (2 * t + 1) = t ^ 2 + 6 * t + 7)
    (r : ℕ) (hr : HasThreeTermAP r) : ∃ k, f k = r := by
  obtain ⟨s0, s1, s2, s3⟩ := hs
  rcases Nat.lt_or_ge r 24 with hlt | hge
  · rcases small_rows r hlt hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, s0⟩
    · exact ⟨1, s1⟩
    · exact ⟨2, s2⟩
    · exact ⟨3, s3⟩
    · exact ⟨4, by rw [show 4 = 2 * 2 by rfl, he 2 le_rfl]; norm_num⟩
    · exact ⟨5, by rw [show 5 = 2 * 2 + 1 by rfl, ho 2 le_rfl]; norm_num⟩
  · rcases large_rows h1 h2 h3 r hge hr with ⟨m, hm⟩ | ⟨m, hm⟩
    · have m6 : 6 ≤ m := by nlinarith
      obtain ⟨s, rfl⟩ : ∃ s, m = s + 3 := ⟨m - 3, by omega⟩
      refine ⟨2 * s + 1, ?_⟩
      rw [ho s (by omega)]
      nlinarith
    · have m6 : 6 ≤ m := by nlinarith
      obtain ⟨s, rfl⟩ : ∃ s, m = s + 3 := ⟨m - 3, by omega⟩
      refine ⟨2 * s, ?_⟩
      rw [he s (by omega)]
      nlinarith

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a062730.main := by
  intro h1 h2 h3 n hn
  let f : ℕ → ℕ := fun k =>
    if k = 0 then 7 else if k = 1 then 12 else if k = 2 then 14 else if k = 3 then 19
    else if Even k then (k / 2) ^ 2 + 6 * (k / 2) + 5 else (k / 2) ^ 2 + 6 * (k / 2) + 7
  have hs : f 0 = 7 ∧ f 1 = 12 ∧ f 2 = 14 ∧ f 3 = 19 := ⟨rfl, rfl, rfl, rfl⟩
  have he : ∀ t, 2 ≤ t → f (2 * t) = t ^ 2 + 6 * t + 5 := by
    intro t ht
    show (if 2 * t = 0 then 7 else if 2 * t = 1 then 12 else if 2 * t = 2 then 14
      else if 2 * t = 3 then 19 else if Even (2 * t) then (2 * t / 2) ^ 2 + 6 * (2 * t / 2) + 5
      else (2 * t / 2) ^ 2 + 6 * (2 * t / 2) + 7) = _
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (even_two_mul t), show 2 * t / 2 = t by omega]
  have ho : ∀ t, 2 ≤ t → f (2 * t + 1) = t ^ 2 + 6 * t + 7 := by
    intro t ht
    have hne : ¬ Even (2 * t + 1) := by
      rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one t
    show (if 2 * t + 1 = 0 then 7 else if 2 * t + 1 = 1 then 12 else if 2 * t + 1 = 2 then 14
      else if 2 * t + 1 = 3 then 19 else if Even (2 * t + 1) then
        ((2 * t + 1) / 2) ^ 2 + 6 * ((2 * t + 1) / 2) + 5
      else ((2 * t + 1) / 2) ^ 2 + 6 * ((2 * t + 1) / 2) + 7) = _
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg hne, show (2 * t + 1) / 2 = t by omega]
  have hmono := f_strictMono f hs he ho
  have hinf : (Set.ofPred HasThreeTermAP).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro x
    exact ⟨f (x + 1), f_mem f hs he ho (x + 1),
      lt_of_lt_of_le (Nat.lt_succ_self x) (hmono.id_le _)⟩
  have hS : ∀ k, k ∈ { n : ℕ | ∀ hf : Set.Finite (Set.ofPred HasThreeTermAP),
      n < hf.toFinset.card } := fun k hf => absurd hf hinf
  have heq := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p := HasThreeTermAP) f
    (fun r hr => by
      obtain ⟨k, hk⟩ := f_surj h1 h2 h3 f hs he ho r hr
      exact ⟨k, hS k, hk⟩)
    (fun k _ => f_mem f hs he ho k) (hmono.strictMonoOn _)
  have hval := heq (hS (n - 1))
  rw [a, ← hval]
  rcases Nat.even_or_odd' n with ⟨s, rfl | rfl⟩
  · have hev : Even (2 * s) := even_two_mul s
    rw [if_pos hev, show 2 * s - 1 = 2 * (s - 1) + 1 by omega, ho (s - 1) (by omega)]
    have : (2 * s) ^ 2 + 8 * (2 * s) + 8 = 4 * ((s - 1) ^ 2 + 6 * (s - 1) + 7) := by
      obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
      rw [show u + 1 - 1 = u by omega]
      ring
    rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
  · have hne : ¬ Even (2 * s + 1) := by
      rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one s
    rw [if_neg hne, show 2 * s + 1 - 1 = 2 * s by omega, he s (by omega)]
    have : (2 * s + 1) ^ 2 + 10 * (2 * s + 1) + 9 = 4 * (s ^ 2 + 6 * s + 5) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by norm_num)]

end OMA.R_oeis_a062730_R3
