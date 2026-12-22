import OMAReductions.R_oeis_a298472_R2
import Mathlib

-- Credit: @para1lel

namespace BinomialSeparation

/-- The maximum natural distance between the three corresponding factorial indices. -/
def indexDistance (n k m l : ℕ) : ℕ :=
  max (max (n - m) (m - n))
    (max (max (k - l) (l - k)) (max ((n - k) - (m - l)) ((m - l) - (n - k))))

private theorem indexDistance_comm (n k m l : ℕ) :
    indexDistance n k m l = indexDistance m l n k := by
  unfold indexDistance
  rw [max_comm (n - m), max_comm (k - l), max_comm ((n - k) - (m - l))]

private theorem exponent_eq_indexDistance {n k m l : ℕ} (hk : k ≤ n) (hl : l ≤ m) :
    (n - m) + (l - k) + ((m - l) - (n - k)) = indexDistance n k m l := by
  simp only [indexDistance, max_def]
  split_ifs <;> omega

private def factorialRatio (a b : ℕ) : ℕ := a.descFactorial (a - b)

private theorem factorial_split (a b : ℕ) :
    (min a b).factorial * factorialRatio a b = a.factorial := by
  have h : a - (a - b) = min a b := by
    rw [min_def]
    split <;> omega
  simpa only [factorialRatio, h] using
    Nat.factorial_mul_descFactorial (n := a) (k := a - b) (Nat.sub_le a b)

private def ratioNumerator (n k m l : ℕ) : ℕ :=
  factorialRatio n m * factorialRatio l k * factorialRatio (m - l) (n - k)

private theorem ratioNumerator_pos (n k m l : ℕ) : 0 < ratioNumerator n k m l := by
  have positive (a b : ℕ) : 0 < factorialRatio a b :=
    Nat.descFactorial_pos.mpr (Nat.sub_le a b)
  exact Nat.mul_pos (Nat.mul_pos (positive n m) (positive l k)) (positive (m - l) (n - k))

private theorem ratioNumerator_le {n k m l : ℕ} (hk : k ≤ n) (hl : l ≤ m) :
    ratioNumerator n k m l ≤ max n m ^ indexDistance n k m l := by
  have bound {a b : ℕ} (ha : a ≤ max n m) : factorialRatio a b ≤ max n m ^ (a - b) :=
    (Nat.descFactorial_le_pow a (a - b)).trans (Nat.pow_le_pow_left ha (a - b))
  rw [← exponent_eq_indexDistance hk hl, pow_add, pow_add]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul (bound (le_max_left n m)) (bound (hl.trans (le_max_right n m))))
    (bound ((Nat.sub_le m l).trans (le_max_right n m)))

private theorem choose_cross_mul {n k m l : ℕ} (hk : k ≤ n) (hl : l ≤ m) :
    n.choose k * ratioNumerator m l n k = m.choose l * ratioNumerator n k m l := by
  apply Nat.mul_right_cancel
    (m := (min n m).factorial * (min k l).factorial * (min (n - k) (m - l)).factorial)
    (by positivity)
  calc
    _ = n.choose k * ((min k l).factorial * factorialRatio k l) *
        ((min (n - k) (m - l)).factorial * factorialRatio (n - k) (m - l)) *
        ((min n m).factorial * factorialRatio m n) := by
      unfold ratioNumerator
      ac_rfl
    _ = n.factorial * m.factorial := by
      rw [factorial_split, factorial_split, min_comm n m, factorial_split,
        Nat.choose_mul_factorial_mul_factorial hk]
    _ = m.choose l * ((min k l).factorial * factorialRatio l k) *
        ((min (n - k) (m - l)).factorial * factorialRatio (m - l) (n - k)) *
        ((min n m).factorial * factorialRatio n m) := by
      rw [min_comm k l, min_comm (n - k) (m - l), factorial_split, factorial_split,
        factorial_split, Nat.choose_mul_factorial_mul_factorial hl, Nat.mul_comm]
    _ = _ := by
      unfold ratioNumerator
      ac_rfl

/-- After dividing out their gcd, both binomial coefficients are bounded by the
largest row index raised to the maximum distance between the factorial indices. -/
theorem choose_div_gcd_le {n k m l : ℕ} (hk : k ≤ n) (hl : l ≤ m) :
    n.choose k / (n.choose k).gcd (m.choose l) ≤ max n m ^ indexDistance n k m l ∧
    m.choose l / (n.choose k).gcd (m.choose l) ≤ max n m ^ indexDistance n k m l := by
  let a := n.choose k
  let b := m.choose l
  let g := a.gcd b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b (Nat.choose_pos hk)
  have ha : a / g * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hb : b / g * g = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have cross : a / g * ratioNumerator m l n k = b / g * ratioNumerator n k m l := by
    apply Nat.mul_right_cancel hg
    simpa only [Nat.mul_right_comm (a / g), Nat.mul_right_comm (b / g), ha, hb] using
      (show a * ratioNumerator m l n k = b * ratioNumerator n k m l from choose_cross_mul hk hl)
  have coprime : (a / g).Coprime (b / g) := Nat.coprime_div_gcd_div_gcd hg
  have hda : a / g ∣ ratioNumerator n k m l :=
    coprime.dvd_of_dvd_mul_left (cross ▸ Nat.dvd_mul_right _ _)
  have hdb : b / g ∣ ratioNumerator m l n k :=
    coprime.symm.dvd_of_dvd_mul_left (cross.symm ▸ Nat.dvd_mul_right _ _)
  have hreverse := ratioNumerator_le hl hk
  rw [max_comm m n, indexDistance_comm m l n k] at hreverse
  exact ⟨(Nat.le_of_dvd (ratioNumerator_pos n k m l) hda).trans (ratioNumerator_le hk hl),
    (Nat.le_of_dvd (ratioNumerator_pos m l n k) hdb).trans hreverse⟩

/-- Coprime binomial coefficients are both bounded in terms of the distance between
 their factorial indices. -/
theorem choose_le_of_coprime {n k m l : ℕ} (hk : k ≤ n) (hl : l ≤ m)
    (h : (n.choose k).Coprime (m.choose l)) :
    n.choose k ≤ max n m ^ indexDistance n k m l ∧
    m.choose l ≤ max n m ^ indexDistance n k m l := by
  simpa only [h.gcd_eq_one, Nat.div_one] using choose_div_gcd_le hk hl

end BinomialSeparation

namespace BinomialRowGap

 theorem column_mono {n a b : ℕ} (hab : a ≤ b) (hb : 2*b ≤ n) : n.choose a ≤ n.choose b := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- Count the l-subsets containing one of the last m-n elements by a union bound. -/
theorem deletion {n m l : ℕ} (hn : n ≤ m) :
    m * m.choose l ≤ m * n.choose l + (m-n)*l*m.choose l := by
  obtain rfl | hm := Nat.eq_zero_or_pos m
  · simp
  obtain rfl | hl := Nat.eq_zero_or_pos l
  · simp
  have step : ∀ z, n ≤ z → z ≤ m → z.choose l ≤ n.choose l + (z-n)*(m-1).choose (l-1) := by
    intro z hz; induction z, hz using Nat.le_induction with
    | base => simp
    | succ z hz ih =>
      intro hzm
      have hsub : z+1-n=z-n+1 := by omega
      have mon := Nat.choose_le_choose (l-1) (show z ≤ m-1 by omega)
      rw [Nat.choose_succ_left _ _ hl, hsub, Nat.add_mul,one_mul]
      have := ih (by omega); omega
  have h := Nat.mul_le_mul_left m (step m hn le_rfl)
  have id : m*((m-1).choose (l-1)) = l*m.choose l := by
    obtain ⟨m',rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    obtain ⟨l',rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    simpa [Nat.mul_comm] using Nat.add_one_mul_choose_eq m' l'
  rw [Nat.mul_add] at h
  calc
    _ ≤ m * n.choose l + (m-n)*(m*((m-1).choose (l-1))) := by nlinarith only [h]
    _ = _ := by rw [id]; ring

/-- Beyond the near-central rows, neighboring values in different columns require far-apart rows. -/
theorem gap {n m k l : ℕ} (hl : 2 ≤ l) (hk : l < k) (hn : 2*k ≤ n)
    (hfar : 3*l+4 ≤ n) (hnear : n.choose k ≤ m.choose l+1) : m < 2*l*(m-n) := by
  have hinc := column_mono (show l+1 ≤ k by omega) hn
  have hmul := Nat.choose_succ_right_eq n l
  have hval : 2 ≤ n.choose l := by
    have h := column_mono (show 1 ≤ l by omega) (show 2*l ≤ n by omega)
    simpa using (show 2 ≤ n.choose l by simpa using (show 2 ≤ n from by omega) |>.trans (by simpa using h))
  have hbig : 2*n.choose l+1 < n.choose (l+1) := by
    by_contra! H
    have h := Nat.mul_le_mul_right (l+1) H
    have hm := Nat.mul_le_mul_left (n.choose l) (show 2*(l+1)+2 ≤ n-l by omega)
    have hlower : l+1 < 2*n.choose l := by
      have hh := column_mono (show 1 ≤ l by omega) (show 2*l ≤ n by omega)
      simp at hh; omega
    nlinarith only [hmul,h,hm,hlower]
  by_contra! hshort
  have hnm : n ≤ m := by
    by_contra! h; have := Nat.choose_le_choose l h.le; omega
  have hdel := deletion (l:=l) hnm
  have h := Nat.mul_le_mul_right (m.choose l) hshort
  have ab : m*(m.choose l) ≤ m*(2*n.choose l) := by nlinarith only [h,hdel]
  have := Nat.le_of_mul_le_mul_left ab (show 0 < m by omega)
  omega
end BinomialRowGap

namespace BinomialSquareGap
open BinomialSeparation

theorem column_spacing {n m k : ℕ} (hk : 2 ≤ k) (hn : 2*k ≤ n) (hnm : n < m) :
    n.choose k + 2 ≤ m.choose k := by
  have step := Nat.choose_succ_left n k (by omega)
  have lower := BinomialRowGap.column_mono (show 1 ≤ k-1 by omega) (show 2*(k-1) ≤ n by omega)
  simp only [Nat.choose_one_right] at lower
  have h : (n+1).choose k ≤ m.choose k := Nat.choose_le_choose k hnm
  rw [step] at h
  omega

theorem quadratic_of_lower {n k m l D : ℕ} (hl : 2 ≤ l) (hk : l < k)
    (hn : 2*k ≤ n) (hm : 2*l ≤ m) (hd : indexDistance n k m l ≤ D)
    (hadj : n.choose k + 1 = m.choose l ∨ m.choose l + 1 = n.choose k)
    (lower : ∀ N, 4*(2*D+1)^2 < N → N^D < N.choose (2*D+1)) :
    max n m ≤ 4*(2*D+1)^2 + 4 := by
  have hmrow : m ≤ n+D ∧ n ≤ m+D := by unfold indexDistance at hd; omega
  have near : n.choose k ≤ m.choose l+1 := by omega
  by_cases small : l < 2*D+1
  · by_cases far : 3*l+4 ≤ n
    · have dis := BinomialRowGap.gap hl hk hn far near
      have h := Nat.mul_le_mul_left (2*l) (show m-n ≤ D by omega)
      have h' := Nat.mul_le_mul_right D (show 2*l ≤ 4*D by omega)
      have hnm : n ≤ m := by
        by_contra! he
        simp [Nat.sub_eq_zero_of_le he.le] at dis
      rw [max_eq_right hnm]
      nlinarith
    · have : max n m ≤ n+D := max_le (by omega) hmrow.1
      nlinarith
  · have co : (n.choose k).Coprime (m.choose l) := by
      rcases hadj with h|h
      · rw [←h]; exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
      · rw [←h]; apply Nat.Coprime.symm; exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    obtain ⟨A,B⟩ := choose_le_of_coprime (show k ≤ n by omega) (show l ≤ m by omega) co
    by_contra! hlarge
    have pw := Nat.pow_le_pow_right (show 0 < max n m by omega) hd
    have lo := lower (max n m) (by omega)
    rcases le_total n m with h|h
    · rw [max_eq_right h] at *
      have := BinomialRowGap.column_mono (show 2*D+1 ≤ l by omega) hm
      omega
    · rw [max_eq_left h] at *
      have := BinomialRowGap.column_mono (show 2*D+1 ≤ k by omega) hn
      omega
end BinomialSquareGap

namespace BinomialSeparation

/-- A quadratic lower bound on the row makes the square of the coefficient at
least the row raised to the column. -/
theorem pow_le_choose_sq {N r : ℕ} (hpos : 0 < r) (hN : 4 * r ^ 2 ≤ N) :
    N ^ r ≤ (N.choose r) ^ 2 := by
  let x := N + 1 - r
  have hrsq : r ≤ r ^ 2 := by simpa only [pow_two] using Nat.le_mul_self r
  have hrow : N ≤ 2 * x := by
    dsimp [x]
    omega
  have hx : 2 * r ^ 2 ≤ x := by omega
  have hbase : N * r ^ 2 ≤ x ^ 2 := calc
    _ ≤ (2 * x) * r ^ 2 := Nat.mul_le_mul_right _ hrow
    _ = x * (2 * r ^ 2) := by ac_rfl
    _ ≤ x * x := Nat.mul_le_mul_left _ hx
    _ = _ := (pow_two x).symm
  have hscaled : N ^ r * r.factorial ^ 2 ≤ (N.descFactorial r) ^ 2 := calc
    _ ≤ N ^ r * (r ^ r) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.factorial_le_pow r) 2)
    _ = (N * r ^ 2) ^ r := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm r 2]
    _ ≤ (x ^ 2) ^ r := Nat.pow_le_pow_left hbase r
    _ = (x ^ r) ^ 2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 r]
    _ ≤ _ := Nat.pow_le_pow_left (Nat.pow_sub_le_descFactorial N r) 2
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_pow, Nat.mul_comm (r.factorial ^ 2)] at hscaled
  exact Nat.le_of_mul_le_mul_right hscaled (pow_pos (Nat.factorial_pos r) 2)

/-- At column `2 * D + 1`, the quadratic row threshold forces the coefficient
strictly above `N ^ D`. -/
theorem pow_lt_choose_two_mul_add_one {N D : ℕ} (hN : 4 * (2 * D + 1) ^ 2 ≤ N) :
    N ^ D < N.choose (2 * D + 1) := by
  have hsq : 2 * D + 1 ≤ (2 * D + 1) ^ 2 := by
    simpa only [pow_two] using Nat.le_mul_self (2 * D + 1)
  have hrow : 1 < N := by omega
  have hlower := pow_le_choose_sq (show 0 < 2 * D + 1 by omega) hN
  by_contra! hupper
  have hsquared := Nat.pow_le_pow_left hupper 2
  rw [← pow_mul, Nat.mul_comm D 2] at hsquared
  exact (Nat.not_le_of_gt (Nat.pow_lt_pow_right hrow (Nat.lt_succ_self (2 * D))))
    (hlower.trans hsquared)

end BinomialSeparation

namespace BinomialSquareGap
open BinomialSeparation

/-- Adjacent normalized coefficients are separated by at least square-root scale in the rows. -/
theorem quadratic {n k m l : ℕ} (hk : 2 ≤ k) (hn : 2*k ≤ n) (hl : 2 ≤ l) (hm : 2*l ≤ m)
    (h : n.choose k = m.choose l+1) :
    max n m ≤ 4*(2*(indexDistance n k m l)+1)^2+4 := by
  let D := indexDistance n k m l
  have lower : ∀ N, 4*(2*D+1)^2 < N → N^D < N.choose (2*D+1) :=
    fun _ hn => pow_lt_choose_two_mul_add_one hn.le
  rcases lt_trichotomy l k with hlk| rfl | hkl
  · exact quadratic_of_lower hl hlk hn hm le_rfl (Or.inr h.symm) lower
  · rcases le_or_gt n m with hnm|hmn
    · have := Nat.choose_le_choose l hnm; omega
    · have := column_spacing hk hm hmn; omega
  · have hd : indexDistance m l n k ≤ D := by unfold D indexDistance; omega
    simpa only [max_comm m n] using quadratic_of_lower hk hkl hm hn hd (Or.inl h.symm) lower
end BinomialSquareGap

theorem OMA.solution : OMA.R_oeis_a298472_R2.H1 :=
  fun _ _ _ _ hk hn hl hm h => BinomialSquareGap.quadratic hk hn hl hm h
