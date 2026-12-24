import OMAStatements.S_oeis_a266277

/-!
# A266277 · Descent at two primes

For F(x,y,z) = x³ + y⁵ - z² the weights of x,y,z are 10,6,15.
Multiplying coordinates by the corresponding powers of p multiplies F
by p^30 and increases the sum of coordinates by at most a factor p^15.

The two open steps ask for a converse at p = 2 and p = 29. Given a large
positive representation at the scaled level, find a positive representation
at the lower level above the specified bound. The new point need not be
obtained by division of the given coordinates.

The polynomial families below supply starting points at every required
height. Only one application at 29 is needed. The converse lemmas show
that neither step asks for more than the original conjecture implies.
Local solvability and the negative square family are unconditional.
-/

namespace OMA.R_oeis_a266277_R1

/-!
## Local solvability at every modulus

The odd-modulus construction adapts the linear residual identity recorded by
@perturbedmuffin in the A266277 desk notes (2026-12-06). Work with an inverse
of two only in the odd part. Keep x odd while doubling the modulus. At the
first doubling change z if necessary, and at each later doubling change x.
-/

lemma odd_case (m d : ℤ) (hd : Odd d) :
    ∃ x y z : ℤ, Odd x ∧ d ∣ x^3 + y^5 - z^2 - m := by
  obtain ⟨a, rfl⟩ := hd
  let u := a + 1
  let t := -m - u^2
  let b := t^2 - t
  let c := t^3 - t^2 + t
  refine ⟨b + (2*a + 1), t, c + u, ?_, ?_⟩
  · have hb : Even b := by
      rcases Int.even_or_odd t with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨2*r^2 - r, by unfold b; rw [hr]; ring⟩
      · exact ⟨2*r^2 + r, by unfold b; rw [hr]; ring⟩
    exact hb.add_odd ⟨a, rfl⟩
  · refine ⟨3*b^2 + 3*b*(2*a+1) + (2*a+1)^2 - c, ?_⟩
    have h : b^3 + t^5 - (c + u)^2 = -t - u^2 + (1-2*u)*c := by
      unfold b c
      ring
    have ht : -t - u^2 = m := by unfold t; ring
    have hu : 1 - 2*u = -(2*a + 1) := by unfold u; ring
    rw [ht, hu] at h
    linear_combination h

lemma double_modulus (m d x y z : ℤ) (hx : Odd x)
    (h : d ∣ x^3 + y^5 - z^2 - m) :
    ∃ X Y Z : ℤ, Odd X ∧ 2*d ∣ X^3 + Y^5 - Z^2 - m := by
  obtain ⟨k, hk⟩ := h
  rcases Int.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · exact ⟨x, y, z, hx, j, by rw [hk, hj]; ring⟩
  rw [hj] at hk
  rcases Int.even_or_odd d with ⟨a, ha⟩ | ⟨a, ha⟩
  · refine ⟨x+d, y, z, hx.add_even ⟨a, ha⟩, ?_⟩
    obtain ⟨b, hb⟩ := hx
    rw [ha, hb] at hk ⊢
    refine ⟨j + 6*b^2 + 6*b + 2 + 3*(2*b+1)*a + 2*a^2, ?_⟩
    linear_combination hk
  · refine ⟨x, y, z+d, hx, j - z - a, ?_⟩
    rw [ha] at hk ⊢
    linear_combination hk

theorem local_all (m : ℤ) (N : ℕ) (hN : 0 < N) :
    ∃ x y z : ℤ, Odd x ∧ (N : ℤ) ∣ x^3 + y^5 - z^2 - m := by
  induction N using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with ⟨d, rfl⟩ | h
    · obtain ⟨x, y, z, hx, he⟩ := ih d (by omega) (by omega)
      rw [Nat.cast_add, ← two_mul]
      exact double_modulus m d x y z hx he
    · exact odd_case m n (by exact_mod_cast h)


/-! ## Unconditional infinite families -/

lemma infinite_by_height (m : ℤ)
    (h : ∀ B : ℕ, ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ B < x+y+z ∧
      m = (x : ℤ)^3 + (y : ℤ)^5 - (z : ℤ)^2) :
    {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
      m = (t.1 : ℤ)^3 + (t.2.1 : ℤ)^5 - (t.2.2 : ℤ)^2}.Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨⟨a,b,c⟩, hu⟩
  obtain ⟨x,y,z,hx,hy,hz,hB,he⟩ := h (a+b+c)
  have hb : (x,y,z) ≤ (a,b,c) := hu (show (x,y,z) ∈ _ from ⟨hx,hy,hz,he⟩)
  exact hB.not_ge (Nat.add_le_add (Nat.add_le_add hb.1 hb.2.1) hb.2.2)

-- For a > 0, set r = 2a. Both leading terms equal r^18 t^30.
-- The cross term 2a r^9 t^15 cancels y^5 exactly.
theorem negative_squares (a : ℕ) :
    {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
      -((a : ℤ)^2) = (t.1 : ℤ)^3 + (t.2.1 : ℤ)^5 - (t.2.2 : ℤ)^2}.Infinite := by
  apply infinite_by_height
  intro B
  let t := B+1
  have ht : 0 < t := Nat.succ_pos B
  have hl : B < t^10 := lt_of_lt_of_le (Nat.lt_succ_self B) (Nat.le_self_pow (by decide) t)
  by_cases ha : a = 0
  · subst a
    refine ⟨2*t^10,t^6,3*t^15,by positivity,by positivity,by positivity,by omega,?_⟩
    push_cast
    ring
  · have hp : 0 < a := Nat.pos_of_ne_zero ha
    have hx : t^10 ≤ (2*a)^6*t^10 := Nat.le_mul_of_pos_left _ (by positivity)
    refine ⟨(2*a)^6*t^10,(2*a)^2*t^3,a+(2*a)^9*t^15,
      by positivity,by positivity,by positivity,by omega,?_⟩
    push_cast
    ring

/-!
## Two integral polynomial families

Write F(x,y,z) = x³ + y⁵ - z². In the two rows below put y=t.
The second row uses the same linear residual as the local argument.

    x                 z                              F
    t² - t + 4        t³ - t² + 7t - 11/2             29t + 135/4
    t² - t            t³ - t² + t + 1/2               -t - 1/4

Solving for t and multiplying the coordinates by 116 to the powers
10, 6 and 15 clears all denominators. The second coordinate alone
bounds the height from below. The threshold 1000 is for convenience.
-/

lemma positive_row (u : ℤ) (hu : 1000 ≤ u) :
    ∃ x y z : ℤ, 0 < x ∧ u ≤ y ∧ 0 < z ∧
      (116 : ℤ)^30 * u = x^3 + y^5 - z^2 := by
  let T := 4*u - 135
  have ht : 1000 ≤ T := by unfold T; omega
  refine ⟨116^8 * (T*(T-116) + 4*116^2), 116^5*T,
    116^12 * (T^2*(T-116) + 7*116^2*T - 638*116^2), ?_, ?_, ?_, ?_⟩
  · have : 0 < T-116 := by omega
    positivity
  · unfold T; omega
  · norm_num
    have ht' : 0 ≤ T^2*(T-116) := mul_nonneg (sq_nonneg _) (by omega)
    omega
  · norm_num
    unfold T
    ring

lemma negative_row (u : ℤ) (hu : 1000 ≤ u) :
    ∃ x y z : ℤ, 0 < x ∧ u ≤ y ∧ 0 < z ∧
      (116 : ℤ)^30 * (-u) = x^3 + y^5 - z^2 := by
  let T := 116*u - 29
  have ht : 1000 ≤ T := by unfold T; omega
  have ht' : 0 < T-116 := by omega
  refine ⟨116^8 * (T*(T-116)), 116^5*T,
    116^12 * (T^2*(T-116) + 116^2*T + 58*116^2), ?_, ?_, ?_, ?_⟩
  · positivity
  · unfold T; omega
  · positivity
  · unfold T; ring


lemma large_scaled (m : ℤ) (hm : m ≠ 0) (B : ℕ) :
    ∃ k : ℕ, ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (116 * 2^k)^15 * B < x+y+z ∧
      ((116 : ℤ) * 2^k)^30 * m = (x : ℤ)^3 + (y : ℤ)^5 - (z : ℤ)^2 := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 116^15 * B + 1000 ≤ k := ⟨_, le_rfl⟩
  let D := 2^k
  have hd : k < D := Nat.lt_two_pow_self
  have hd0 : 0 < D := by omega
  have hbig : (116 * D)^15 * B < D^30 := by
    rw [mul_pow, show 30 = 15 + 15 from rfl, pow_add]
    have h : 116^15 * B < D^15 :=
      lt_of_lt_of_le (by omega) (Nat.le_self_pow (by decide) D)
    exact (show (116:ℕ)^15 * D^15 * B = D^15 * (116^15 * B) by ring).trans_lt
      (Nat.mul_lt_mul_of_pos_left h (pow_pos hd0 _))
  have hbound : 1000 ≤ D^30 :=
    le_trans (by omega : 1000 ≤ D) (Nat.le_self_pow (by decide) D)
  let v := (D : ℤ)^30 * m
  have hv : ((D^30 : ℕ) : ℤ) ≤ |v| := by
    unfold v
    rw [abs_mul, Nat.cast_pow, abs_of_nonneg (by positivity : 0 ≤ (D : ℤ)^30)]
    have ha : (1 : ℤ) ≤ |m| := by have := abs_pos.mpr hm; omega
    nlinarith [mul_nonneg (show 0 ≤ (D : ℤ)^30 by positivity) (sub_nonneg.mpr ha)]
  have hu : 1000 ≤ |v| := by omega
  have rows : ∃ x y z : ℤ, 0 < x ∧ |v| ≤ y ∧ 0 < z ∧
      (116 : ℤ)^30 * v = x^3 + y^5 - z^2 := by
    rcases le_total 0 v with h | h
    · rw [abs_of_nonneg h] at hu ⊢
      exact positive_row v hu
    · rw [abs_of_nonpos h] at hu ⊢
      simpa only [neg_neg] using negative_row (-v) hu
  obtain ⟨x,y,z,hx,hy,hz,he⟩ := rows
  refine ⟨k,x.toNat,y.toNat,z.toNat,by omega,by omega,by omega,?_,?_⟩
  · change (116 * D)^15 * B < _
    omega
  · rw [Int.toNat_of_nonneg (by omega : 0 ≤ x), Int.toNat_of_nonneg (by omega : 0 ≤ y),
      Int.toNat_of_nonneg (by omega : 0 ≤ z), ← he]
    unfold v D
    push_cast
    ring

/-! ## The two open descent steps -/

def H1 : Prop := ∀ (m : ℤ) (B : ℕ),
    (∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 2^15 * B < x+y+z ∧
      (2 : ℤ)^30 * m = (x : ℤ)^3 + (y : ℤ)^5 - (z : ℤ)^2) →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ B < x+y+z ∧
      m = (x : ℤ)^3 + (y : ℤ)^5 - (z : ℤ)^2

def H2 : Prop := ∀ (m : ℤ) (B : ℕ),
    (∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 29^15 * B < x+y+z ∧
      (29 : ℤ)^30 * m = (x : ℤ)^3 + (y : ℤ)^5 - (z : ℤ)^2) →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ B < x+y+z ∧
      m = (x : ℤ)^3 + (y : ℤ)^5 - (z : ℤ)^2

lemma remove_twos (h : H1) (k : ℕ) (m : ℤ) (B : ℕ)
    (hs : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (2^k)^15 * B < x+y+z ∧
      ((2 : ℤ)^k)^30 * m = (x : ℤ)^3 + (y : ℤ)^5 - (z : ℤ)^2) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ B < x+y+z ∧
      m = (x : ℤ)^3 + (y : ℤ)^5 - (z : ℤ)^2 := by
  induction k with
  | zero => simpa only [pow_zero, one_pow, one_mul] using hs
  | succ k ih =>
    apply ih
    apply h
    rw [pow_succ (2 : ℕ) k, pow_succ (2 : ℤ) k, mul_pow, mul_pow (2^k : ℤ),
      mul_comm (((2:ℕ)^k) ^ 15), mul_comm (((2:ℤ)^k) ^ 30), mul_assoc, mul_assoc] at hs
    exact hs

lemma necessary_height (m : ℤ) (B : ℕ)
    (hi : {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
      m = (t.1 : ℤ)^3 + (t.2.1 : ℤ)^5 - (t.2.2 : ℤ)^2}.Infinite) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ B < x+y+z ∧
      m = (x : ℤ)^3 + (y : ℤ)^5 - (z : ℤ)^2 := by
  by_contra h
  apply hi
  apply (Set.finite_Iic (B,B,B)).subset
  rintro ⟨x,y,z⟩ ⟨hx,hy,hz,he⟩
  have hl : x+y+z ≤ B := le_of_not_gt fun e => h ⟨x,y,z,hx,hy,hz,e,he⟩
  exact ⟨by change x ≤ B; omega, by change y ≤ B; omega, by change z ≤ B; omega⟩


/-- For every m there are positive rational representations above any
natural height bound, with denominators supported on 2 and 29.
The witnesses are given as integers divided by explicit powers of D. -/
theorem rational_height (m : ℤ) (B : ℕ) :
    ∃ k x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      let D : ℚ := 116 * 2^k
      (B : ℚ) < x/D^10 + y/D^6 + z/D^15 ∧
      (m : ℚ) = (x/D^10)^3 + (y/D^6)^5 - (z/D^15)^2 := by
  have hs : ∃ k x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (116 * 2^k)^15 * B < x+y+z ∧
      ((116 : ℤ)*2^k)^30*m = (x : ℤ)^3 + (y : ℤ)^5 - (z : ℤ)^2 := by
    by_cases hm : m = 0
    · subst m
      have hz := necessary_height 0 (116^15 * B) (by simpa using negative_squares 0)
      exact ⟨0, by simpa only [pow_zero, mul_one, mul_zero] using hz⟩
    · exact large_scaled m hm B
  obtain ⟨k,x,y,z,hx,hy,hz,hb,he⟩ := hs
  refine ⟨k,x,y,z,hx,hy,hz,?_⟩
  let D : ℚ := 116 * 2^k
  have hd : (1 : ℚ) ≤ D := by
    have h : 0 < (116 : ℕ)*2^k := by positivity
    unfold D
    exact_mod_cast (Nat.succ_le_of_lt h)
  have hp : 0 < D := by linarith
  have hq : D^15 * B < (x : ℚ) + y + z := by unfold D; exact_mod_cast hb
  have eq : D^30 * m = (x : ℚ)^3 + (y : ℚ)^5 - (z : ℚ)^2 := by unfold D; exact_mod_cast he
  constructor
  · have hb' : (B : ℚ) < (x + (y : ℚ) + z) / D^15 :=
      (lt_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
    rw [add_div, add_div] at hb'
    exact hb'.trans_le (add_le_add_left
      (add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ hd (show 10 ≤ 15 by decide)))
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ hd (show 6 ≤ 15 by decide)))) _)
  · change (m : ℚ) = ((x : ℚ)/D^10)^3 + ((y : ℚ)/D^6)^5 - ((z : ℚ)/D^15)^2
    rw [div_pow, div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul,
      show 10*3 = 30 from rfl,
      ← add_div, ← sub_div, ← eq, mul_comm]
    exact (mul_div_cancel_right₀ _ (by positivity)).symm

theorem necessary (h : ∀ m : ℤ, {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
    m = (t.1 : ℤ)^3 + (t.2.1 : ℤ)^5 - (t.2.2 : ℤ)^2}.Infinite) : H1 ∧ H2 :=
  ⟨fun m B _ => necessary_height m B (h m), fun m B _ => necessary_height m B (h m)⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a266277.main := by
  intro htwo hprime m
  by_cases hm : m = 0
  · subst m
    simpa using negative_squares 0
  apply infinite_by_height
  intro B
  obtain ⟨k,hs⟩ := large_scaled m hm B
  apply remove_twos htwo (k+2) m B
  apply hprime
  have hd : 116 * 2^k = 29 * 2^(k+2) := by rw [pow_add]; ring
  have he : (116 : ℤ) * 2^k = 29 * 2^(k+2) := by exact_mod_cast hd
  rw [hd, he, mul_pow, mul_pow (29 : ℤ), mul_assoc, mul_assoc] at hs
  exact hs

end OMA.R_oeis_a266277_R1
