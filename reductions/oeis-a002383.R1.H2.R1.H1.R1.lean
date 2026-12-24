import OMAReductions.R_oeis_a002383_R1_H2_R1

-- Credit: @para1lel
namespace OMA.R_oeis_a002383_R1_H2_R1_H1_R1

/-!
An absolute bound on the positive base of a signed repunit collision of
lengths 2d+1 and 5. The argument for the bound does not require primality.
The two remaining families of quartics are open. They allow the fourth-power
variable to be an arbitrary multiple of the base, without an exponent parameter.

The dyadic approximations of @rdrd111 (desk #2396184) and @aryamthecodebreaker
(#684721) motivated looking at the square root. Instead of taking a longer
Taylor polynomial, we use a denominator of degree about d/3. The first omitted
correction from the short repunit then separates the linear form from zero.
-/

open Finset

/-- The twist by b, corresponding to a length congruent to 1 modulo 4. -/
def H1 : Prop := ∀ b c p x : ℕ, 2 ≤ b → b < 2^80 → ¬ IsSquare b → b < c →
  p.Prime → 10^15 ≤ p → p % 10 = 1 → p*(c+1) = c^5+1 → b ∣ x →
  (b-1)*p + 1 = b*x^4 → ∃ k : ℕ, p = k^2+k+1

/-- The twist by b³, corresponding to a length congruent to 3 modulo 4. -/
def H2 : Prop := ∀ b c p x : ℕ, 2 ≤ b → b < 2^80 → ¬ IsSquare b → b < c →
  p.Prime → 10^15 ≤ p → p % 10 = 1 → p*(c+1) = c^5+1 → b ∣ x →
  (b-1)*p + 1 = b^3*x^4 → ∃ k : ℕ, p = k^2+k+1


lemma surd_gap_sizes (d b c p : ℕ) (hd : 3 ≤ d) (hb : 2 ≤ b) (hc : 3 ≤ c)
    (hs : (∑ i ∈ range (2*d+1), b^i) = p) (he : p*(c+1) = c^5+1) :
    15 ≤ c ∨ 3 ≤ b ∧ 6 ≤ c := by
  rcases eq_or_lt_of_le hb with h | h
  · subst b
    left
    have hsum := geom_sum_mul_of_one_le (x := (2 : ℕ)) (by decide) (2*d+1)
    rw [hs] at hsum
    have hp : p + 1 = 2^(2*d+1) := by
      norm_num at hsum
      rw [hsum, Nat.sub_add_cancel (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)))]
    have hdiv : 128 ∣ p + 1 := by
      rw [hp]
      exact Nat.pow_dvd_pow 2 (show 7 ≤ 2*d+1 by omega)
    have hcong : 128 ∣ c^5 + c + 2 := by
      rw [show c^5 + c + 2 = (p+1)*(c+1) by rw [add_mul, he]; ring]
      exact dvd_mul_of_dvd_left hdiv _
    by_contra! hsmall
    interval_cases c <;> norm_num at hcong
  · right
    refine ⟨h, ?_⟩
    have hp : 729 ≤ p := calc
      729 = 3^6 := by norm_num
      _ ≤ b^6 := Nat.pow_le_pow_left h _
      _ ≤ b^(2*d) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ p := by
        rw [← hs]
        exact single_le_sum (f := fun i => b^i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
    by_contra! hsmall
    interval_cases c <;> norm_num at he <;> omega

lemma surd_gap_box (b c p B : ℝ) (hb : 2 ≤ b) (hc : 3 ≤ c) (hB : 1 ≤ B)
    (hs : p*(b-1) = b*B^2-1) (he : p*(c+1) = c^5+1) :
    B ≤ c^2 ∧ c^2 ≤ 2*B := by
  have h₁ : B^2 ≤ p := by
    apply le_of_mul_le_mul_right _ (show 0 < b-1 by linarith)
    rw [hs]
    linarith only [one_le_pow₀ hB (n := 2)]
  have h₂ : p ≤ 2*B^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < b-1 by linarith)
    rw [hs]
    linarith only [mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg B)]
  have hc₁ : 1 ≤ c := by linarith
  have h₃ : p ≤ c^4 := by
    apply le_of_mul_le_mul_right _ (show 0 < c+1 by linarith)
    rw [he]
    linarith only [one_le_pow₀ hc₁ (n := 4)]
  have h₄ : c^4 ≤ 2*p := by
    apply le_of_mul_le_mul_right _ (show 0 < c+1 by linarith)
    rw [mul_assoc 2, he]
    linarith only [mul_nonneg (sub_nonneg.mpr hc₁) (sq_nonneg (c^2))]
  constructor
  · exact le_of_sq_le_sq (by linarith only [h₁, h₃]) (sq_nonneg _)
  · exact le_of_sq_le_sq (by linarith only [h₂, h₄]) (by linarith)

lemma surd_gap_diff (b c p B y : ℝ) (hb : 2 ≤ b) (hc : 3 ≤ c)
    (hsize : 15 ≤ c ∨ 3 ≤ b ∧ 6 ≤ c) (hs : p*(b-1) = b*B^2-1) (he : p*(c+1) = c^5+1)
    (hy : 0 ≤ y) (hy2 : b*y^2 = b-1) (hy1 : y ≤ 1) (hB : B ≤ c^2) (hcB : c^2 ≤ 2*B) :
    1 ≤ c*((8*c^2-4*c+3)*y - 8*B) ∧ c*((8*c^2-4*c+3)*y - 8*B) ≤ 16 := by
  let t := 8*c^2-4*c+3
  have ht : t^2 = 64*p+40*c-55 := by
    apply mul_right_cancel₀ (show c+1 ≠ 0 by linarith)
    dsimp [t]
    linear_combination -64 * he
  have hid : b*((t*y)^2 - (8*B)^2) = (40*c-55)*(b-1)-64 := by
    rw [mul_pow t, ht]
    linear_combination (64*p+40*c-55) * hy2 + 64 * hs
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hlo : 16*c ≤ (t*y)^2 - (8*B)^2 := by
    apply le_of_mul_le_mul_left _ hb0
    rw [hid]
    rcases hsize with h | ⟨h, h'⟩
    · linarith only [hb, h, mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h)]
    · linarith only [h, h', mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')]
  have hhi : (t*y)^2 - (8*B)^2 ≤ 40*c := by
    apply le_of_mul_le_mul_left _ hb0
    rw [hid]
    linarith only [hb, hc]
  have ht0 : 0 ≤ t := by
    dsimp [t]
    linarith only [sq_nonneg (4*c-1)]
  have hden₁ : 4*c^2 ≤ t*y+8*B := by
    linarith only [hcB, mul_nonneg ht0 hy]
  have hden₂ : t*y+8*B ≤ 16*c^2 := by
    have hty := mul_le_mul_of_nonneg_left hy1 ht0
    dsimp [t] at hty ⊢
    linarith only [hc, hB, hty]
  have hpos : 0 < t*y+8*B := lt_of_lt_of_le (by positivity) hden₁
  constructor
  · apply le_of_mul_le_mul_right _ hpos
    change 1 * (t*y+8*B) ≤ c*(t*y-8*B)*(t*y+8*B)
    linarith only [hden₂, mul_le_mul_of_nonneg_left hlo hc0.le]
  · apply le_of_mul_le_mul_right _ hpos
    change c*(t*y-8*B)*(t*y+8*B) ≤ 16*(t*y+8*B)
    linarith only [hden₁, mul_le_mul_of_nonneg_left hhi hc0.le, sq_nonneg c]

lemma surd_gap (d b c p : ℕ) (hd : 3 ≤ d) (hb : 2 ≤ b) (hc : 3 ≤ c)
    (hs : (∑ i ∈ range (2*d+1), b^i) = p) (he : p*(c+1) = c^5+1)
    (y : ℝ) (hy : 0 ≤ y) (hy2 : (b:ℝ) * y^2 = b-1) :
    (1/2:ℝ) ≤ y ∧ y ≤ 1 ∧ (b:ℝ)*(1-y) ≤ 1 ∧ ∃ t : ℤ,
    1 ≤ (c:ℝ) * ((t:ℝ)*y - 8*(b:ℝ)^d) ∧ (c:ℝ) * ((t:ℝ)*y - 8*(b:ℝ)^d) ≤ 16 ∧
    (b:ℝ)^d ≤ (c:ℝ)^2 ∧ (c:ℝ)^2 ≤ 2*(b:ℝ)^d := by
  have hb' : 2 ≤ (b:ℝ) := by exact_mod_cast hb
  have hc' : 3 ≤ (c:ℝ) := by exact_mod_cast hc
  have hb0 : 0 < (b:ℝ) := by linarith
  have hhalf : 1/2 ≤ y := by
    apply le_of_sq_le_sq _ hy
    apply le_of_mul_le_mul_left _ hb0
    linarith only [hb', hy2]
  have hy1 : y ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    apply le_of_mul_le_mul_left _ hb0
    linarith only [hy2]
  have hby : (b:ℝ)*(1-y) ≤ 1 := by
    have h : y^2 ≤ y := by nlinarith only [hy, hy1]
    linarith only [hy2, mul_le_mul_of_nonneg_left h hb0.le]
  have hs' : (p:ℝ)*(b-1) = (b:ℝ)*((b:ℝ)^d)^2 - 1 := by
    have hsum : (∑ i ∈ range (2*d+1), (b:ℝ)^i) = p := by exact_mod_cast hs
    rw [← hsum, geom_sum_mul, pow_succ, pow_mul', mul_comm _ (b:ℝ)]
  have he' : (p:ℝ)*(c+1) = (c:ℝ)^5+1 := by exact_mod_cast he
  have hsize : 15 ≤ (c:ℝ) ∨ 3 ≤ (b:ℝ) ∧ 6 ≤ (c:ℝ) := by
    exact_mod_cast surd_gap_sizes d b c p hd hb hc hs he
  have hB : 1 ≤ (b:ℝ)^d := one_le_pow₀ (by linarith)
  obtain ⟨h₁, h₂⟩ := surd_gap_box _ _ _ _ hb' hc' hB hs' he'
  obtain ⟨h₃, h₄⟩ := surd_gap_diff _ _ _ _ _ hb' hc' hsize hs' he' hy hy2 hy1 h₁ h₂
  refine ⟨hhalf, hy1, hby, 8*(c:ℤ)^2 - 4*c + 3, ?_, ?_, h₁, h₂⟩
  · push_cast
    exact h₃
  · push_cast
    exact h₄
lemma speed (b : ℝ) (hb : 2^80 ≤ b) (m n : ℕ) (h : m < 80*n) : (2:ℝ)^m < b^n := by
  have he := pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) h
  rw [pow_mul] at he
  exact he.trans_le (pow_le_pow_left₀ (by positivity) hb n)

lemma margins (d n : ℕ) (hd : 3 ≤ d) (hn : n = (d+1)/3)
    (b c : ℝ) (hb : 2^80 ≤ b) (hc : 0 < c) (hlo : b^d ≤ c^2) (hhi : c^2 ≤ 2*b^d) :
    8*c*2^(9*d+4) < b^(2*n+1) ∧ 64*2^(6*d+2)*b^n < c := by
  have hb' : 0 < b := lt_of_lt_of_le (by positivity) hb
  constructor
  · apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
    calc
      _ = (2:ℝ)^(6+(9*d+4)*2)*c^2 := by rw [pow_add (2:ℝ) 6, pow_mul (2:ℝ) (9*d+4) 2]; ring
      _ ≤ (2:ℝ)^(6+(9*d+4)*2)*(2*b^d) := by gcongr
      _ = (2:ℝ)^(6+(9*d+4)*2+1)*b^d := by rw [pow_succ (2:ℝ) (6+(9*d+4)*2)]; ring
      _ < b^(4*n+2-d)*b^d := mul_lt_mul_of_pos_right (speed _ hb _ _ (by omega)) (by positivity)
      _ = _ := by rw [← pow_add, ← pow_mul, show 4*n+2-d+d=(2*n+1)*2 by omega]
  · apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
    calc
      _ = (2:ℝ)^(12+(6*d+2)*2)*b^(2*n) := by
        rw [pow_add (2:ℝ) 12, pow_mul (2:ℝ) (6*d+2) 2, show 2*n=n*2 by omega, pow_mul b n]; ring
      _ < b^(d-2*n)*b^(2*n) := mul_lt_mul_of_pos_right (speed _ hb _ _ (by omega)) (by positivity)
      _ = b^d := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      _ ≤ _ := hlo

lemma gap_small (d n : ℕ) (b c y g : ℝ) (hb : 0 < b) (hc : 0 < c)
    (hy : y ≤ 1) (hby : b * (1-y) ≤ 1) (hm : 8*c*2^(9*d+4) < b^(2*n+1))
    (hg : |g| ≤ 2^(9*d+4) * (1-y)^(2*(d+n)+1-d)) : |c * (8*b^d*g)| < 1 := by
  have hw : |g| * b^(d+(2*n+1)) ≤ 2^(9*d+4) := by
    rw [show 2*(d+n)+1-d = d+(2*n+1) by omega] at hg
    refine (mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ b^(d+(2*n+1)))).trans ?_
    rw [mul_assoc, ← mul_pow, mul_comm (1-y)]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (mul_nonneg hb.le (by linarith)) hby)
  rw [abs_mul, abs_of_pos hc, abs_mul, abs_of_pos (by positivity : 0 < 8*b^d)]
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ b^(2*n+1))
  rw [one_mul]
  calc
    _ = 8*c*(|g| * b^(d+(2*n+1))) := by rw [pow_add b d]; ring
    _ ≤ 8*c*2^(9*d+4) := by gcongr
    _ < _ := hm

lemma no_lattice (d n : ℕ) (b c y g u Q : ℝ) (z : ℤ)
    (hb : 0 < b) (hc : 0 < c) (hy : 1/2 ≤ y)
    (hQ : 1 ≤ Q) (hQ' : Q ≤ 2^(6*d+2)) (hu : 1 ≤ c*u) (hu' : c*u ≤ 16)
    (hg : |c*(8*b^d*g)| < 1) (hm : 64*2^(6*d+2)*b^n < c)
    (hz : (z:ℝ)*y = b^n * (Q*u + 8*b^d*g)) : False := by
  have he : (z:ℝ)*y*c = b^n * (Q*(c*u) + c*(8*b^d*g)) := by rw [hz]; ring
  have hg' := abs_lt.mp hg
  have hpos : (0:ℝ) < z := by
    apply pos_of_mul_pos_left _ (show 0 ≤ y*c by exact mul_nonneg (by linarith) hc.le)
    rw [← mul_assoc, he]
    exact mul_pos (by positivity) (by linarith only [hg'.1, one_le_mul_of_one_le_of_one_le hQ hu])
  have h1 : (1:ℝ) ≤ z := by exact_mod_cast Int.add_one_le_of_lt (show (0:ℤ) < z by exact_mod_cast hpos)
  have hq := mul_le_mul hQ' hu' (by linarith : 0 ≤ c*u) (by positivity)
  have ht : Q*(c*u) + c*(8*b^d*g) ≤ 32 * 2^(6*d+2) := by linarith only [hq, hg'.2, hQ, hQ']
  have hl : (1:ℝ)/2 ≤ z*y := by simpa using mul_le_mul h1 hy (by norm_num) (by positivity)
  linarith only [he, mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ b^n),
    mul_le_mul_of_nonneg_right hl hc.le, hm]
lemma split_pairs (f : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ range (2*m), f j = (∑ i ∈ range m, f (2*i)) + ∑ i ∈ range m, f (2*i+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun i => f (2*i)), sum_range_succ (fun i => f (2*i+1))]
    ring

lemma clear_powers (b N M : ℕ) (y : ℝ) (hy : (b:ℝ)*y^2 = b-1)
    (w : ℕ → ℝ) (hw : ∀ i ≤ M, ∃ z : ℤ, w i = (z : ℝ))
    (hz : ∀ i ≤ M, N < i → w i = 0) :
    ∃ z : ℤ, (b:ℝ)^N * (∑ i ∈ range (M+1), w i * (y^2)^i) = z := by
  rw [mul_sum]
  have he (i : ℕ) (hi : i ∈ range (M+1)) :
      ∃ z : ℤ, (b:ℝ)^N * (w i * (y^2)^i) = z := by
    have hle : i ≤ M := Nat.le_of_lt_succ (mem_range.mp hi)
    by_cases h : i ≤ N
    · obtain ⟨z, hz'⟩ := hw i hle
      refine ⟨(b:ℤ)^(N-i) * z * ((b:ℤ)-1)^i, ?_⟩
      push_cast
      have hpow : (b:ℝ)^N = (b:ℝ)^(N-i)*(b:ℝ)^i := by rw [← pow_add, Nat.sub_add_cancel h]
      rw [hz', ← hy, mul_pow, hpow]
      ring
    · exact ⟨0, by rw [hz i hle (by omega)]; simp⟩
  choose! f hf using he
  exact ⟨∑ i ∈ range (M+1), f i, by rw [Int.cast_sum]; exact sum_congr rfl hf⟩

set_option maxHeartbeats 2400000 in
/-- With M=d+n, take the alternating binomial coefficients of order 2M+1
weighted by 4^d times the generalized binomial coefficient (M-j/2 choose d).
The even part stops at index 2n. At y=1 the first 2M+1-d moments vanish. -/
lemma approx (D N B : ℕ) (hN : N = (D+1)/3) (T : ℤ)
    (Y : ℝ) (hY : 0 ≤ Y) (hY1 : Y ≤ 1) (hY2 : (B:ℝ)*Y^2 = B-1) :
    ∃ (z : ℤ) (Q g : ℝ), 1 ≤ Q ∧ Q ≤ 2^(6*D+2) ∧
      |g| ≤ 2^(9*D+4) * (1-Y)^(2*(D+N)+1-D) ∧
      (z:ℝ)*Y = (B:ℝ)^N * (Q * ((T:ℝ)*Y - 8*(B:ℝ)^D) + 8*(B:ℝ)^D * g) := by
  let ker (d : ℕ) (x : ℝ) : ℝ :=
    (2:ℝ)^d / (d.factorial : ℝ) * ∏ i ∈ range d, (x - 2*(i:ℝ))

  let wt (d M j : ℕ) : ℝ :=
    ((2*M+1).choose j : ℝ) * ker d (2*(M:ℝ) - j)

  let gap (d M : ℕ) (y : ℝ) : ℝ :=
    ∑ j ∈ range (2*M+2), wt d M j * (-y)^j
  have ker_zero_order (x : ℝ) : ker 0 x = 1 := by
    change (2:ℝ)^0 / (Nat.factorial 0 : ℝ) * ∏ i ∈ range 0, (x - 2*(i:ℝ)) = 1
    simp

  have ker_succ_mul (d : ℕ) (x : ℝ) :
      ((d:ℝ)+1) * ker (d+1) x = 2 * (x - 2*d) * ker d x := by
    change ((d:ℝ)+1) * ((2:ℝ)^(d+1) / ((d+1).factorial : ℝ) *
      ∏ i ∈ range (d+1), (x - 2*(i:ℝ))) =
      2 * (x - 2*d) * ((2:ℝ)^d / (d.factorial : ℝ) * ∏ i ∈ range d, (x - 2*(i:ℝ)))
    rw [prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp

  have ker_pascal (d : ℕ) (x : ℝ) :
      ker (d+1) (x+2) = ker (d+1) x + 4 * ker d x := by
    apply mul_left_cancel₀ (show (d:ℝ)+1 ≠ 0 by positivity)
    rw [mul_add, ker_succ_mul d x]
    change ((d:ℝ)+1) * ((2:ℝ)^(d+1) / ((d+1).factorial : ℝ) *
      ∏ i ∈ range (d+1), (x + 2 - 2*(i:ℝ))) = _
    have hs : (∏ i ∈ range d, (x + 2 - 2*((i+1:ℕ):ℝ))) =
        ∏ i ∈ range d, (x - 2*(i:ℝ)) := by
      apply prod_congr rfl
      intro i _
      push_cast
      ring
    rw [prod_range_succ', hs, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_zero, mul_zero, sub_zero, pow_succ]
    change _ = 2 * (x - 2*d) * ((2:ℝ)^d / (d.factorial : ℝ) * ∏ i ∈ range d, (x - 2*(i:ℝ))) +
      ((d:ℝ)+1) * (4 * ((2:ℝ)^d / (d.factorial : ℝ) * ∏ i ∈ range d, (x - 2*(i:ℝ))))
    field_simp
    ring

  have ker_neg_one (d : ℕ) : ker d (-1) = (-1:ℝ)^d * d.centralBinom := by
    induction d with
    | zero => simp [ker_zero_order, Nat.centralBinom_zero]
    | succ d ih =>
      have hc : ((d:ℝ)+1) * (d+1).centralBinom = 2 * (2*(d:ℝ)+1) * d.centralBinom := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ d
      apply mul_left_cancel₀ (show (d:ℝ)+1 ≠ 0 by positivity)
      rw [ker_succ_mul, ih, mul_left_comm ((d:ℝ)+1), hc, pow_succ]
      ring

  have ker_even (d n : ℕ) : ker d (2*(n:ℝ)) = 4^d * (n.choose d : ℝ) := by
    induction n generalizing d with
    | zero =>
      cases d with
      | zero => simp [ker_zero_order]
      | succ d =>
        change (2:ℝ)^(d+1) / ((d+1).factorial : ℝ) *
          (∏ i ∈ range (d+1), (2*((0:ℕ):ℝ) - 2*(i:ℝ))) = _
        rw [prod_range_succ']
        simp [Nat.choose_eq_zero_of_lt (Nat.succ_pos d)]
    | succ n ih =>
      cases d with
      | zero => simp [ker_zero_order]
      | succ d =>
        rw [Nat.cast_succ, mul_add, mul_one, ker_pascal, ih, ih, Nat.choose_succ_succ,
          Nat.cast_add, pow_succ]
        ring

  have wt_even (d M i : ℕ) (hi : i ≤ M) :
      wt d M (2*i) = ((2*M+1).choose (2*i) : ℝ) * 4^d * ((M-i).choose d : ℝ) := by
    change ((2*M+1).choose (2*i) : ℝ) * ker d (2*(M:ℝ) - ((2*i:ℕ):ℝ)) = _
    rw [show 2*(M:ℝ) - ((2*i:ℕ):ℝ) = 2*((M-i:ℕ):ℝ) by rw [Nat.cast_sub hi]; push_cast; ring,
      ker_even, mul_assoc]

  have ker_int_bound (d M j : ℕ) (hj : j ≤ 2*M+1) :
      ∃ z : ℤ, ker d (2*(M:ℝ) - j) = (z : ℝ) ∧
        |ker d (2*(M:ℝ) - j)| ≤ (4:ℝ)^d * 2^M := by
    induction M using Nat.strong_induction_on generalizing d j with
    | h M ih =>
      by_cases hzero : j = 2*M
      · have hx : 2*(M:ℝ) - j = 2*((0:ℕ):ℝ) := by rw [hzero]; push_cast; ring
        rw [hx, ker_even]
        refine ⟨(4:ℤ)^d * (Nat.choose 0 d : ℤ), by push_cast; rfl, ?_⟩
        rw [abs_of_nonneg (by positivity)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast (Nat.choose_le_two_pow 0 d).trans
          (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.zero_le M))
      by_cases hneg : j = 2*M+1
      · have hx : 2*(M:ℝ) - j = -1 := by rw [hneg]; push_cast; ring
        rw [hx, ker_neg_one]
        refine ⟨(-1:ℤ)^d * d.centralBinom, by push_cast; rfl, ?_⟩
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]
        calc
          _ ≤ (4:ℝ)^d := by exact_mod_cast Nat.centralBinom_le_four_pow d
          _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
      cases M with
      | zero => omega
      | succ M =>
        cases d with
        | zero =>
          rw [ker_zero_order]
          exact ⟨1, by simp, by simpa using one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := M+1)⟩
        | succ d =>
          have hj' : j ≤ 2*M+1 := by omega
          obtain ⟨u, hu, bu⟩ := ih M (Nat.lt_succ_self _) (d+1) j hj'
          obtain ⟨v, hv, bv⟩ := ih M (Nat.lt_succ_self _) d j hj'
          rw [show 2*((M.succ:ℕ):ℝ) - j = 2*(M:ℝ) - j + 2 by push_cast; ring, ker_pascal]
          refine ⟨u + 4*v, by rw [hu, hv]; push_cast; rfl, ?_⟩
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul (4:ℝ) _, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
          exact (add_le_add bu (mul_le_mul_of_nonneg_left bv (by norm_num : (0:ℝ) ≤ 4))).trans
            (by rw [pow_succ, pow_succ (2:ℝ)]; ring_nf; exact le_rfl)

  have wt_int (d M j : ℕ) (hj : j ≤ 2*M+1) : ∃ z : ℤ, wt d M j = (z : ℝ) := by
    obtain ⟨z, hz, _⟩ := ker_int_bound d M j hj
    refine ⟨((2*M+1).choose j : ℤ) * z, ?_⟩
    change ((2*M+1).choose j : ℝ) * ker d (2*(M:ℝ) - j) = _
    rw [hz, Int.cast_mul, Int.cast_natCast]

  have wt_mass (d M : ℕ) (hm : 3*M ≤ 4*d+1) :
      ∑ j ∈ range (2*M+2), |wt d M j| ≤ (2:ℝ)^(6*d+2) := by
    calc
      _ ≤ ∑ j ∈ range (2*M+2), ((2*M+1).choose j : ℝ) * ((4:ℝ)^d * 2^M) := by
        apply sum_le_sum
        intro j hj
        obtain ⟨_, _, hb⟩ := ker_int_bound d M j (Nat.le_of_lt_succ (mem_range.mp hj))
        change |((2*M+1).choose j : ℝ) * ker d (2*(M:ℝ) - j)| ≤ _
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((2*M+1).choose j : ℝ))]
        exact mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (2:ℝ)^(2*M+1) * (4^d * 2^M) := by
        rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ _ := by
        rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)

  have gap_moment_zero (d M k : ℕ) (hk : k+d < 2*M+1) :
      ∑ j ∈ range (2*M+2), wt d M j * (-1:ℝ)^j * (j.choose k : ℝ) = 0 := by
    let L := 2*M+1
    let Q (i : ℕ) : Polynomial ℝ :=
      Polynomial.C (2*(M:ℝ)) - Polynomial.X - Polynomial.C (2*(i:ℝ))
    let P : Polynomial ℝ := Polynomial.C ((2:ℝ)^d / (d.factorial : ℝ)) *
      (∏ i ∈ range d, Q i) * descPochhammer ℝ k
    have hQ : (∏ i ∈ range d, Q i).natDegree ≤ d := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      calc
        _ ≤ ∑ _i ∈ range d, 1 := by
          refine sum_le_sum fun i _ => ?_
          unfold Q
          apply (Polynomial.natDegree_sub_le _ _).trans
          refine max_le ((Polynomial.natDegree_sub_le _ _).trans ?_) ?_ <;>
            simp only [Polynomial.natDegree_C, Polynomial.natDegree_X] <;> decide
        _ = d := by simp
    have hdeg : P.natDegree < L := by
      unfold P
      refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
      refine lt_of_le_of_lt (Nat.add_le_add_right Polynomial.natDegree_mul_le _) ?_
      rw [Polynomial.natDegree_C, descPochhammer_natDegree]
      omega
    have heval (j : ℕ) : Polynomial.eval (j:ℝ) P =
        ker d (2*(M:ℝ) - j) * ((k.factorial:ℝ) * (j.choose k:ℝ)) := by
      simp only [P, Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      rfl
    have hzero := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg) 0
    rw [fwdDiff_iter_eq_sum_shift] at hzero
    simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, nsmul_eq_mul, mul_one, zero_add, Pi.zero_apply] at hzero
    apply mul_left_cancel₀ (show (-1:ℝ)^L * (k.factorial:ℝ) ≠ 0 by
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast Nat.factorial_ne_zero k))
    rw [mul_zero, mul_sum]
    refine Eq.trans (sum_congr rfl ?_) hzero
    intro j hj
    have hjL : j ≤ L := Nat.le_of_lt_succ (mem_range.mp hj)
    have hs : (-1:ℝ)^L * (-1:ℝ)^j = (-1:ℝ)^(L-j) := by
      calc
        _ = ((-1:ℝ)^(L-j) * (-1:ℝ)^j) * (-1:ℝ)^j := by
          rw [← pow_add _ (L-j) j, Nat.sub_add_cancel hjL]
        _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num
    rw [heval, ← hs, show wt d M j = (L.choose j : ℝ) * ker d (2*(M:ℝ) - j) from rfl]
    ring

  have gap_expand (d M : ℕ) (y : ℝ) :
      gap d M y = ∑ k ∈ range (2*M+2),
        (∑ j ∈ range (2*M+2), wt d M j * (-1:ℝ)^j * (j.choose k:ℝ)) * (y-1)^k := by
    simp only [sum_mul]
    rw [sum_comm]
    change (∑ j ∈ range (2*M+2), wt d M j * (-y)^j) = _
    refine sum_congr rfl ?_
    intro j hj
    have hexp : y^j = ∑ k ∈ range (2*M+2), (y-1)^k * (j.choose k:ℝ) := by
      calc
        y^j = (y-1+1)^j := by rw [sub_add_cancel]
        _ = ∑ k ∈ range (j+1), (y-1)^k * (j.choose k:ℝ) := by
          simp only [add_pow, one_pow, mul_one]
        _ = _ := by
          refine sum_subset (range_mono (mem_range.mp hj)) ?_
          intro k _ hk
          have hjk : j < k := by simp only [mem_range] at hk; omega
          rw [Nat.choose_eq_zero_of_lt hjk, Nat.cast_zero, mul_zero]
    rw [neg_pow, hexp, ← mul_assoc, mul_sum]
    exact sum_congr rfl fun k _ => by ring

  have gap_bound (d M : ℕ) (_hlo : d ≤ M) (hm : 3*M ≤ 4*d+1) (y : ℝ)
      (hy : 0 ≤ y) (hy1 : y ≤ 1)
      (hw : ∑ j ∈ range (2*M+2), |wt d M j| ≤ (2:ℝ)^(6*d+2)) :
      |gap d M y| ≤ (2:ℝ)^(9*d+4) * (1-y)^(2*M+1-d) := by
    let L := 2*M+1
    have hpos : 0 ≤ 1-y := sub_nonneg.mpr hy1
    have hs (j : ℕ) (hj : j ≤ L) : ∑ k ∈ range (L+1), (j.choose k:ℝ) ≤ (2:ℝ)^L := by
      rw [← Nat.cast_sum]
      have he : ∑ k ∈ range (L+1), j.choose k = 2^j := by
        rw [← Nat.sum_range_choose, eq_comm]
        refine sum_subset (range_mono (by omega)) ?_
        intro k _ hk
        simp only [mem_range] at hk
        exact Nat.choose_eq_zero_of_lt (by omega)
      rw [he, Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) hj
    rw [gap_expand]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ k ∈ range (L+1), (∑ j ∈ range (L+1), |wt d M j| * (j.choose k : ℝ)) * (1-y)^(L-d) := by
        apply sum_le_sum
        intro k _
        by_cases hk : k < L-d
        · have hdeg : k+d < L := by unfold L at *; omega
          rw [gap_moment_zero d M k hdeg, zero_mul, abs_zero]
          positivity
        rw [abs_mul, abs_pow, abs_sub_comm y, abs_of_nonneg hpos]
        refine mul_le_mul ((abs_sum_le_sum_abs _ _).trans ?_)
          (pow_le_pow_of_le_one hpos (sub_le_self _ hy) (le_of_not_gt hk)) (by positivity) (by positivity)
        exact sum_le_sum fun j _ => by rw [abs_mul, abs_mul, abs_neg_one_pow, mul_one,
          abs_of_nonneg (show 0 ≤ (j.choose k:ℝ) by positivity)]
      _ ≤ _ := by
        rw [← sum_mul, sum_comm]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc
          _ ≤ ∑ j ∈ range (L+1), |wt d M j| * (2:ℝ)^L := by
            refine sum_le_sum fun j hj => ?_
            rw [← mul_sum]
            exact mul_le_mul_of_nonneg_left (hs j (Nat.le_of_lt_succ (mem_range.mp hj))) (abs_nonneg _)
          _ ≤ (2:ℝ)^(6*d+2) * 2^L := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hw (by positivity)
          _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by unfold L; omega)
  have lattice (d n b : ℕ) (t : ℤ)
      (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) (hy2 : (b:ℝ)*y^2 = b-1)
      (hint : ∀ j ≤ 2*(d+n)+1, ∃ z : ℤ, wt d (d+n) j = (z : ℝ))
      (heven : ∀ i ≤ d+n, wt d (d+n) (2*i) =
        ((2*(d+n)+1).choose (2*i) : ℝ) * 4^d * ((d+n-i).choose d : ℝ))
      (hw : ∑ j ∈ range (2*(d+n)+2), |wt d (d+n) j| ≤ (2:ℝ)^(6*d+2)) :
      ∃ (z : ℤ) (Q : ℝ), 1 ≤ Q ∧ Q ≤ 2^(6*d+2) ∧
        (z:ℝ)*y = (b:ℝ)^n * (Q * ((t:ℝ)*y - 8*(b:ℝ)^d) + 8*(b:ℝ)^d * gap d (d+n) y) := by
    let M := d+n
    let Q := ∑ i ∈ range (M+1), wt d M (2*i) * (y^2)^i
    let P := ∑ i ∈ range (M+1), wt d M (2*i+1) * (y^2)^i
    have hg : gap d M y = Q - y*P := by
      unfold gap Q P
      rw [show 2*M+2 = 2*(M+1) by omega, split_pairs, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
      congr 1
      · apply sum_congr rfl
        intro i _
        rw [pow_mul, neg_sq]
      · apply sum_congr rfl
        intro i _
        rw [pow_succ, pow_mul, neg_sq]
        ring
    obtain ⟨q, hq⟩ : ∃ z : ℤ, (b:ℝ)^n * Q = z := by
      apply clear_powers b n M y hy2 (fun i => wt d M (2*i)) (fun i hi => hint _ (by omega))
      intro i hi hni
      rw [heven i hi, Nat.choose_eq_zero_of_lt (show d+n-i < d by omega)]
      simp
    obtain ⟨p, hp⟩ : ∃ z : ℤ, (b:ℝ)^M * P = z :=
      clear_powers b M M y hy2 (fun i => wt d M (2*i+1)) (fun i hi => hint _ (by omega))
        (fun i hi him => by omega)
    refine ⟨t*q-8*p, Q, ?_, ?_, ?_⟩
    · have h0 : 1 ≤ wt d M (2*0) * (y^2)^0 := by
        rw [heven 0 (by omega), pow_zero, mul_one, Nat.sub_zero]
        have h : 1 ≤ (↑((d+n).choose d) : ℝ) := by exact_mod_cast Nat.choose_pos (show d ≤ d+n by omega)
        simpa using one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n:=d)) h
      refine h0.trans (single_le_sum (f := fun i => wt d M (2*i) * (y^2)^i) ?_
        (mem_range.mpr (Nat.zero_lt_succ M)))
      intro i hi
      rw [heven i (Nat.le_of_lt_succ (mem_range.mp hi))]
      positivity
    · refine le_trans ?_ hw
      rw [show 2*(d+n)+2 = 2*(M+1) by omega, split_pairs]
      apply le_add_of_le_of_nonneg _ (sum_nonneg fun i _ => abs_nonneg _)
      apply sum_le_sum
      intro i _
      simpa only [mul_one] using mul_le_mul (le_abs_self (wt d M (2*i)))
        (pow_le_one₀ (sq_nonneg y) (pow_le_one₀ hy hy1) (n:=i)) (by positivity) (abs_nonneg _)
    · push_cast
      change _ = _ * (_ + _ * gap d M y)
      rw [← hq, ← hp, hg, show M = d+n from rfl, pow_add]
      ring
  have hM : 3*(D+N) ≤ 4*D+1 := by omega
  have hw := wt_mass D (D+N) hM
  obtain ⟨z, Q, hQ, hQ', hz⟩ := lattice D N B T Y hY hY1 hY2
    (wt_int D (D+N)) (wt_even D (D+N)) hw
  exact ⟨z, Q, gap D (D+N) Y, hQ, hQ', gap_bound D (D+N) (by omega) hM Y hY hY1 hw, hz⟩

/-- The approximation error decays faster than 1/c, while multiplying by
b^n still leaves the correction of order 1/c smaller than the lattice spacing. -/
theorem base_bound (d b c p : ℕ) (hd : 3 ≤ d) (hb : 2 ≤ b) (hc : 3 ≤ c)
    (hs : (∑ i ∈ range (2*d+1), b^i) = p) (he : p*(c+1) = c^5+1) : b < 2^80 := by
  by_contra! hbig
  have hb' : 2 ≤ (b:ℝ) := by exact_mod_cast hb
  have hb0 : 0 < (b:ℝ) := by linarith
  have hc0 : 0 < (c:ℝ) := by exact_mod_cast (show 0 < c by omega)
  let y := Real.sqrt (((b:ℝ)-1)/b)
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hy2 : (b:ℝ)*y^2 = b-1 := by
    unfold y
    rw [Real.sq_sqrt (div_nonneg (by linarith) hb0.le), mul_div_cancel₀ _ hb0.ne']
  obtain ⟨hhalf,hy1,hby,t,ht,ht',hlo,hhi⟩ := surd_gap d b c p hd hb hc hs he y hy hy2
  let n := (d+1)/3
  obtain ⟨z,Q,g,hQ,hQ',hg,hz⟩ := approx d n b rfl t y hy hy1 hy2
  obtain ⟨hm,hm'⟩ := margins d n hd rfl b c (by exact_mod_cast hbig) hc0 hlo hhi
  exact no_lattice d n b c y g _ Q z hb0 hc0 hhalf hQ hQ' ht ht'
    (gap_small d n b c y g hb0 hc0 hy1 hby hm hg) hm' hz

lemma nonsquare (p b q : ℕ) (hp : p.Prime) (hb : 2 ≤ b) (hq : 7 ≤ q)
    (hs : (∑ i ∈ range q, b^i) = p) (he : (b-1)*p+1 = b^q) : ¬ IsSquare b := by
  rintro ⟨a, ha⟩
  have ha2 : 2 ≤ a := by nlinarith
  have haq : 2 ≤ a^q := ha2.trans (Nat.le_self_pow (by omega) a)
  have hl : b^(q-1) ≤ p := by
    rw [← hs]
    exact single_le_sum (f := fun i => b^i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  have hlt : a^q+1 < p := by
    apply lt_of_lt_of_le _ hl
    rw [ha, ← sq, ← pow_mul]
    have := Nat.pow_lt_pow_right (by omega : 1 < a) (show q+1 < 2*(q-1) by omega)
    rw [pow_succ] at this
    nlinarith
  have heq : (a^q-1)*(a^q+1) = (b-1)*p := by
    rw [show b^q = a^q*a^q by rw [ha, mul_pow]] at he
    rw [Nat.sub_mul, one_mul, mul_add, mul_one, ← he]
    omega
  have hdiv : p ∣ (a^q-1)*(a^q+1) := by rw [heq]; exact dvd_mul_left _ _
  rcases hp.dvd_mul.mp hdiv with h | h <;> have := Nat.le_of_dvd (by omega) h <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a002383_R1_H2_R1.H1 := by
  intro h1 h2 p b c q hp hp15 hb hc hbc hq hq7 hs he hmod _
  have hp10 : p % 10 = 1 := by
    rw [← Nat.mod_mod_of_dvd p (dvd_mul_right 10 q), hmod]
  have hpow : (b-1)*p+1 = b^q := by
    rw [mul_comm, ← hs, geom_sum_mul_of_one_le (by omega : 1 ≤ b),
      Nat.sub_add_cancel (one_le_pow₀ (by omega : 1 ≤ b))]
  have hn := nonsquare p b q hp hb hq7 hs hpow
  obtain ⟨d, hd⟩ := hq.odd_of_ne_two (by omega)
  have hbound := base_bound d b c p (by omega) hb hc (by rwa [← hd]) he
  have hx : b ∣ b^(q/4) := by simpa using Nat.pow_dvd_pow b (show 1 ≤ q/4 by omega)
  rcases show q = 1+q/4*4 ∨ q = 3+q/4*4 by omega with h | h
  · apply h1 b c p _ hb hbound hn hbc hp hp15 hp10 he hx
    rw [hpow, ← pow_mul, ← pow_succ', show q/4*4+1 = q by omega]
  · apply h2 b c p _ hb hbound hn hbc hp hp15 hp10 he hx
    rw [hpow, ← pow_mul, ← pow_add, ← h]

end OMA.R_oeis_a002383_R1_H2_R1_H1_R1
