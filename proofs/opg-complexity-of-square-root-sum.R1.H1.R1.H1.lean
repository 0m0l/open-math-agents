import OMAReductions.R_opg_complexity_of_square_root_sum_R1_H1_R1

-- Step opg-complexity-of-square-root-sum.R1.H1.R1.H1: hypothesis H1 of reduction opg-complexity-of-square-root-sum.R1.H1.R1
-- Credit: @vavo

open OMA.S_opg_complexity_of_square_root_sum
-- Encoding bounds adapted from @zxcipo753, reduction R1.H1.R1 (#285142).
private lemma encodePosNum_length_bound (p : PosNum) :
    (p : ℕ) < 2 ^ (Computability.encodePosNum p).length := by
  induction p with
  | one => decide
  | bit0 p ih =>
    simp only [PosNum.cast_bit0, Computability.encodePosNum, List.length_cons, pow_succ]
    omega
  | bit1 p ih =>
    simp only [PosNum.cast_bit1, Computability.encodePosNum, List.length_cons, pow_succ]
    omega

private lemma encodeNat_length_bound (n : ℕ) :
    n < 2 ^ (Computability.encodeNat n).length := by
  simp only [Computability.encodeNat]
  have hcast : (((n : Num) : ℕ)) = n := by simp
  rw [← hcast]
  cases (n : Num) with
  | zero => decide
  | pos p =>
    simpa [Computability.encodeNum] using encodePosNum_length_bound p

private lemma lt_two_pow_encodeNumber (n : ℕ) :
    n < 2 ^ (encodeNumber n).length := by
  have h1 : n < 2 ^ (Computability.encodeNat n).length := encodeNat_length_bound n
  have hlen : (Computability.encodeNat n).length ≤ (encodeNumber n).length := by
    simp [encodeNumber]
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hlen)

private lemma sqrt_nat_le_self (a : ℕ) : Real.sqrt (a : ℝ) ≤ (a : ℝ) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hsq : (a : ℝ) ≤ (a : ℝ) ^ 2 := by nlinarith
    have h1 : Real.sqrt (a : ℝ) ≤ Real.sqrt ((a : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity)] at h1

private lemma normIdentity (K x y z : ℝ) :
    (K - x - y - z) *
      (K - x - y + z) *
      (K - x + y - z) *
      (K - x + y + z) *
      (K + x - y - z) *
      (K + x - y + z) *
      (K + x + y - z) *
      (K + x + y + z) =
      (((K^2+x^2-y^2-z^2)^2 + 4*K^2*x^2 - 4*y^2*z^2)^2 - 16*(K^2+x^2-y^2-z^2)^2*K^2*x^2) := by
  ring

private lemma gap (k a b c : ℕ) (hne : Real.sqrt a + (Real.sqrt b + Real.sqrt c) ≠ (k : ℝ)) :
    1 ≤ |(k : ℝ) - (Real.sqrt a + (Real.sqrt b + Real.sqrt c))| *
      (2:ℝ)^(((encodeInstance (k,[a,b,c])).length + 2)*7) := by
  set L := (encodeInstance (k,[a,b,c])).length
  set K := (k : ℝ)
  set x := Real.sqrt a
  set y := Real.sqrt b
  set z := Real.sqrt c
  have pos : 0 ≤ K := by positivity
  have bound (n : ℕ) (h : (encodeNumber n).length ≤ L) : (n:ℝ) ≤ 2^L := by
    exact_mod_cast (lt_two_pow_encodeNumber n).le.trans (Nat.pow_le_pow_right (by decide) h)
  have hK : K ≤ 2^L := bound k (by simp [L,encodeInstance])
  have hx : x ≤ 2^L := (sqrt_nat_le_self a).trans (bound _ (by simp [L,encodeInstance]; omega))
  have px : 0 ≤ x := Real.sqrt_nonneg _
  have hy : y ≤ 2^L := (sqrt_nat_le_self b).trans (bound _ (by simp [L,encodeInstance]; omega))
  have py : 0 ≤ y := Real.sqrt_nonneg _
  have hz : z ≤ 2^L := (sqrt_nat_le_self c).trans (bound _ (by simp [L,encodeInstance]; omega))
  have pz : 0 ≤ z := Real.sqrt_nonneg _
  by_cases h : 1 ≤ |K - (x + (y+z))|
  · exact one_le_mul_of_one_le_of_one_le h (one_le_pow₀ (by norm_num))
  have small := abs_lt.mp (lt_of_not_ge h)
  have unit (n : ℕ) : Real.sqrt n = 0 ∨ 1 ≤ Real.sqrt n := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp
    · right
      simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  have h0 : K - x - y - z ≠ 0 := by intro e; apply hne; linarith
  have h1 : K - x - y + z ≠ 0 := by
    intro e
    have uz : z = 0 := (unit c).resolve_right (by intro hu; linarith only [e,small.1,px,py,pz,hu])
    apply h0
    linarith
  have h2 : K - x + y - z ≠ 0 := by
    intro e
    have uy : y = 0 := (unit b).resolve_right (by intro hu; linarith only [e,small.1,px,py,pz,hu])
    apply h0
    linarith
  have h3 : K - x + y + z ≠ 0 := by
    intro e
    have uy : y = 0 := (unit b).resolve_right (by intro hu; linarith only [e,small.1,px,py,pz,hu])
    have uz : z = 0 := (unit c).resolve_right (by intro hu; linarith only [e,small.1,px,py,pz,hu])
    apply h0
    linarith
  have h4 : K + x - y - z ≠ 0 := by
    intro e
    have ux : x = 0 := (unit a).resolve_right (by intro hu; linarith only [e,small.1,px,py,pz,hu])
    apply h0
    linarith
  have h5 : K + x - y + z ≠ 0 := by
    intro e
    have ux : x = 0 := (unit a).resolve_right (by intro hu; linarith only [e,small.1,px,py,pz,hu])
    have uz : z = 0 := (unit c).resolve_right (by intro hu; linarith only [e,small.1,px,py,pz,hu])
    apply h0
    linarith
  have h6 : K + x + y - z ≠ 0 := by
    intro e
    have ux : x = 0 := (unit a).resolve_right (by intro hu; linarith only [e,small.1,px,py,pz,hu])
    have uy : y = 0 := (unit b).resolve_right (by intro hu; linarith only [e,small.1,px,py,pz,hu])
    apply h0
    linarith
  have h7 : K + x + y + z ≠ 0 := by
    intro e
    have ux : x = 0 := (unit a).resolve_right (by intro hu; linarith only [e,small.1,px,py,pz,hu])
    have uy : y = 0 := (unit b).resolve_right (by intro hu; linarith only [e,small.1,px,py,pz,hu])
    have uz : z = 0 := (unit c).resolve_right (by intro hu; linarith only [e,small.1,px,py,pz,hu])
    apply h0
    linarith
  let d : ℤ := (k:ℤ)^2 + a - b - c
  let N : ℤ := (d^2+4*(k:ℤ)^2*a-4*b*c)^2 - 16*d^2*(k:ℤ)^2*a
  have eq : (K - x - y - z) *
      (K - x - y + z) *
      (K - x + y - z) *
      (K - x + y + z) *
      (K + x - y - z) *
      (K + x - y + z) *
      (K + x + y - z) *
      (K + x + y + z) = (N:ℝ) := by
    rw [normIdentity, show x^2 = (a : ℝ) from Real.sq_sqrt (by positivity),
      show y^2 = (b : ℝ) from Real.sq_sqrt (by positivity),
      show z^2 = (c : ℝ) from Real.sq_sqrt (by positivity)]
    unfold N d K
    push_cast
    ring
  have nz : N ≠ 0 := by
    intro e
    rw [e,Int.cast_zero] at eq
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (h0) h1) h2) h3) h4) h5) h6) h7) eq
  have ge : (1 : ℝ) ≤ |(N:ℝ)| := by exact_mod_cast Int.one_le_abs nz
  rw [← eq] at ge
  simp only [abs_mul] at ge
  rw [show K - (x + (y+z)) = K-x-y-z by ring, pow_mul]
  apply ge.trans
  rw [show (2^(L+2) : ℝ)^7 = (2:ℝ)^(L+2) * (2:ℝ)^(L+2) * (2:ℝ)^(L+2) * (2:ℝ)^(L+2) * (2:ℝ)^(L+2) * (2:ℝ)^(L+2) * (2:ℝ)^(L+2) by ring, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  have upper : (2:ℝ)^(L+2) = 4 * 2^L := by rw [pow_add]; ring
  gcongr <;> rw [upper] <;> apply abs_le.mpr <;> constructor <;> linarith only [pos,hK,hx,hy,hz,px,py,pz]

theorem OMA.solution : OMA.R_opg_complexity_of_square_root_sum_R1_H1_R1.H1 := by
  refine ⟨(Polynomial.X + Polynomial.C 2) * Polynomial.C 7, ?_⟩
  rintro ⟨k, xs⟩ _ hl hn
  change xs.length = 3 at hl
  obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp hl
  simpa [Polynomial.eval_add, Polynomial.eval_mul] using gap k a b c (by simpa using hn)

