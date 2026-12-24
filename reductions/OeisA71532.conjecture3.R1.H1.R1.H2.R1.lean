import OMAReductions.R_OeisA71532_conjecture3_R1_H1_R1

/-!
# Pair the parity terms for powers of 3/2

Two consecutive signed floor parities cancel on six of the twelve equal
cells of the fractional part of (9/4)^j / 4. On the remaining cells their
sum is twice the signed discrepancy for two pairs of reflected intervals.
At both shell endpoints only a bounded number of terms require correction.
-/

namespace OMA.R_OeisA71532_conjecture3_R1_H1_R1_H2_R1

open Finset Filter OeisA71532
open scoped Topology

theorem residue_pair (q : ℕ) :
    -(-1 : ℤ)^(q/3) - (-1 : ℤ)^(q/2) =
    2*((if 10 ≤ q%12 then (1:ℤ) else if q%12<2 then -1 else 0) +
       (if q%12=3 then (1:ℤ) else if q%12=8 then -1 else 0)) := by
  rw [neg_one_pow_eq_pow_mod_two,neg_one_pow_eq_pow_mod_two (q/2)]
  have h3 : q/3%2=q%12/3%2 := by omega
  have h2 : q/2%2=q%12/2%2 := by omega
  rw [h3,h2]
  have h := Nat.mod_lt q (by decide : 0<12)
  interval_cases q%12 <;> decide

theorem paired_signs (j : ℕ) :
    let q := 3*9^j/4^j % 12;
    -(-1 : ℤ)^(3^(2*j)/2^(2*j)) - (-1 : ℤ)^(3^(2*j+1)/2^(2*j+1)) =
    2*((if 10 ≤ q then (1:ℤ) else if q<2 then -1 else 0) +
       (if q=3 then (1:ℤ) else if q=8 then -1 else 0)) := by
  dsimp only
  have ha : 3*(9^j)/4^j/3 = 3^(2*j)/2^(2*j) := by
    rw [Nat.div_div_eq_div_mul,pow_mul,pow_mul]
    change 3*9^j/(4^j*3)=9^j/4^j
    rw [Nat.mul_comm (4^j)]
    exact Nat.mul_div_mul_left _ _ (by decide)
  have hb : 3*(9^j)/4^j/2 = 3^(2*j+1)/2^(2*j+1) := by
    rw [Nat.div_div_eq_div_mul,pow_succ,pow_succ,pow_mul,pow_mul]
    change 3*9^j/(4^j*2)=9^j*3/(4^j*2)
    rw [Nat.mul_comm 3]
  rw [←ha,←hb]
  exact residue_pair _

theorem paired_prefix (v x y : ℕ → ℤ)
    (h : ∀ j, v (2*j) + v (2*j+1) = 2*(x j+y j)) (m : ℕ) :
    ∑ k ∈ range (2*m), v k = 2*((∑ j ∈ range m, x j)+(∑ j ∈ range m, y j)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ]
    simp only [Finset.sum_range_succ]
    linarith [h m,ih]

theorem original_prefix (n : ℕ) :
    a n = (∑ k ∈ range n, -(-1 : ℤ)^(3^k/2^k)) +
      (-(-1 : ℤ)^(3^n/2^n)) - (-(-1 : ℤ)^(3^0/2^0)) := by
  have he : Icc 1 n = (range (n+1)).erase 0 := by
    ext k
    simp only [mem_Icc,mem_erase,mem_range]
    omega
  have hz : 0 ∈ range (n+1) := mem_range.mpr (by omega)
  have h := sum_erase_add (range (n+1)) (fun k => -(-1 : ℤ)^(3^k/2^k)) hz
  rw [←he,sum_range_succ] at h
  rw [OeisA71532.a,← Finset.sum_neg_distrib]
  linarith

theorem halved_prefix_error (v x y : ℕ → ℤ) (hv : ∀ k, |v k|≤1)
    (h : ∀ j,v (2*j)+v (2*j+1)=2*(x j+y j)) (n : ℕ) :
    |(∑ k ∈ range n,v k) - 2*((∑ j ∈ range (n/2),x j)+(∑ j ∈ range (n/2),y j))| ≤ 1 := by
  rw [←paired_prefix v x y h]
  rcases (show n=2*(n/2) ∨ n=2*(n/2)+1 by omega) with he|ho
  · have he' := congrArg (fun t => ∑ k ∈ range t, v k) he
    change (∑ k ∈ range n, v k) = _ at he'
    rw [he']
    simp
  · have ho' := congrArg (fun t => ∑ k ∈ range t, v k) ho
    change (∑ k ∈ range n, v k) = _ at ho'
    rw [ho',sum_range_succ]
    simpa using hv (2*(n/2))

theorem orbit_bin (j : ℕ) :
    3*9^j/4^j%12 = 12*(9^j%4^(j+1))/4^(j+1) := by
  let N := 9^j
  let D := 4^(j+1)
  have hd : 0 < D := by dsimp [D]; positivity
  have hscale : 3*9^j/4^j = 12*N/D := by
    dsimp [N,D]
    rw [pow_succ]
    rw [show 12*9^j = (3*9^j)*4 by ring, Nat.mul_div_mul_right _ _ (by decide : 0<4)]
  rw [hscale]
  have decomp : 12*N = 12*(N%D)+D*(12*(N/D)) := by
    calc
      12*N = 12*(N%D + D*(N/D)) := by rw [Nat.mod_add_div]
      _ = _ := by ring
  have hlt : 12*(N%D)/D < 12 := (Nat.div_lt_iff_lt_mul hd).2 (by
    have h := Nat.mod_lt N hd
    omega)
  change 12*N/D%12 = 12*(N%D)/D
  rw [decomp, Nat.add_mul_div_left _ _ hd]
  simp [Nat.mod_eq_of_lt hlt]

/-- Cell number of the fractional part of the orbit, computed without rounding. -/
theorem real_orbit_bin (j : ℕ) :
    ⌊12 * Int.fract (((9 : ℝ)/4)^j / 4)⌋₊ = 3*9^j/4^j%12 := by
  let N := 9^j
  let D := 4^(j+1)
  have hd : 0 < D := by dsimp [D]; positivity
  have hd' : 0 < (D : ℝ) := by exact_mod_cast hd
  have scaled : ((9 : ℝ)/4)^j/4 = (N : ℝ)/D := by
    dsimp [N,D]
    push_cast
    rw [div_pow, pow_succ, div_div]
  have expand : (N : ℝ) = ((N%D : ℕ) : ℝ) + D*((N/D : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div N D).symm
  have hfrac : Int.fract ((N : ℝ)/D) = ((N%D : ℕ):ℝ)/D := by
    have quotient : (N : ℝ)/D = ((N%D : ℕ):ℝ)/D + ((N/D : ℕ):ℝ) := by
      field_simp
      linarith [expand]
    rw [quotient, Int.fract_add_natCast, Int.fract_eq_self.mpr]
    exact ⟨by positivity, (div_lt_one hd').mpr (by exact_mod_cast Nat.mod_lt N hd)⟩
  rw [scaled, hfrac, orbit_bin]
  change ⌊12 * (((N%D : ℕ):ℝ)/D)⌋₊ = 12*(N%D)/D
  rw [← mul_div_assoc, Nat.floor_div_natCast]
  have hc : (12 : ℝ)*((N%D : ℕ):ℝ) = ((12*(N%D) : ℕ):ℝ) := by push_cast; rfl
  rw [hc, Nat.floor_natCast]

/-- Removing the last incomplete pair and changing the indexing convention
cost at most two signed terms at either endpoint. -/
theorem endpoint_error (x y : ℕ → ℤ)
    (hp : ∀ j, -(-1 : ℤ)^(3^(2*j)/2^(2*j)) - (-1 : ℤ)^(3^(2*j+1)/2^(2*j+1))
      = 2*(x j+y j)) (n : ℕ) :
    |a n - 2*((∑ j ∈ range (n/2), x j) + (∑ j ∈ range (n/2), y j)) +
      (-(-1 : ℤ)^(3^0/2^0))| ≤ 2 := by
  let v (k : ℕ) : ℤ := -(-1 : ℤ)^(3^k/2^k)
  have hv (k : ℕ) : |v k| ≤ 1 := by simp [v, abs_pow]
  have pair (j : ℕ) : v (2*j)+v (2*j+1)=2*(x j+y j) := by
    simpa only [v, sub_eq_add_neg] using hp j
  have e := abs_le.mp (halved_prefix_error v x y hv pair n)
  have t := original_prefix n
  change a n = (∑ k ∈ range n, v k) + v n - v 0 at t
  change |a n - 2*((∑ j ∈ range (n/2), x j) + (∑ j ∈ range (n/2), y j)) + v 0| ≤ 2
  have b := abs_le.mp (hv n)
  rw [abs_le]
  omega

theorem negligible_error (F G : ℕ → ℝ) (h : ∀ n, |F n-G n| ≤ 4)
    (hg : Tendsto (fun n : ℕ => G n / Real.log (n : ℝ)^2) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => F n / Real.log (n : ℝ)^2) atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ => (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have upper : Tendsto (fun n : ℕ => (4 : ℝ)/Real.log (n : ℝ)^2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (hi.pow 2).const_mul (4 : ℝ)
  have diff : Tendsto (fun n : ℕ => (F n-G n)/Real.log (n : ℝ)^2) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) upper
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (Real.log (n : ℝ)))]
    exact div_le_div_of_nonneg_right (h n) (sq_nonneg _)
  simpa only [← add_div, sub_add_cancel, add_zero] using diff.add hg

/-- Comparison with the two signed residue counts over corresponding pair indices. -/
theorem shell_of_pairs (x y : ℕ → ℤ)
    (hp : ∀ j, -(-1 : ℤ)^(3^(2*j)/2^(2*j)) - (-1 : ℤ)^(3^(2*j+1)/2^(2*j+1))
      = 2*(x j+y j))
    (hx : Tendsto (fun n : ℕ =>
      (((∑ j ∈ range (n/2), x j)-(∑ j ∈ range (2^n.log2/2),x j) : ℤ) : ℝ) /
        Real.log (n : ℝ)^2) atTop (𝓝 0))
    (hy : Tendsto (fun n : ℕ =>
      (((∑ j ∈ range (n/2), y j)-(∑ j ∈ range (2^n.log2/2),y j) : ℤ) : ℝ) /
        Real.log (n : ℝ)^2) atTop (𝓝 0)) :
    OMA.R_OeisA71532_conjecture3_R1_H1_R1.H2 := by
  let X (m : ℕ) := ∑ j ∈ range (m/2), x j
  let Y (m : ℕ) := ∑ j ∈ range (m/2), y j
  let p (n : ℕ) := 2^n.log2
  let G (n : ℕ) : ℝ := 2*((((X n-X (p n)):ℤ):ℝ)+(((Y n-Y (p n)):ℤ):ℝ))
  apply negligible_error (fun n => (a n : ℝ) - a (p n)) G
  · intro n
    have h₁ := abs_le.mp (endpoint_error x y hp n)
    have h₂ := abs_le.mp (endpoint_error x y hp (p n))
    let c : ℤ := -(-1 : ℤ)^(3^0/2^0)
    change -2 ≤ a n - 2*(X n+Y n) + c ∧ a n - 2*(X n+Y n) + c ≤ 2 at h₁
    change -2 ≤ a (p n) - 2*(X (p n)+Y (p n)) + c ∧ a (p n) - 2*(X (p n)+Y (p n)) + c ≤ 2 at h₂
    have he : |(a n-a (p n))-2*((X n-X (p n))+(Y n-Y (p n)))| ≤ 4 := by
      rw [abs_le]
      omega
    dsimp only [G]
    exact_mod_cast he
  · have hsum := (hx.add hy).const_mul (2:ℝ)
    convert hsum using 1
    · funext n
      dsimp only [G,X,Y,p]
      ring
    · norm_num

/-- Discrepancy of visits to [5/6,1) versus [0,1/6) by the fractional
parts of (9/4)^j / 4, over the pair indices in each dyadic shell. -/
def H1 : Prop :=
  let b (j : ℕ) := ⌊12 * Int.fract (((9 : ℝ)/4)^j / 4)⌋₊
  let S (m : ℕ) : ℤ := ∑ j ∈ range m,
    if 10 ≤ b j then (1 : ℤ) else if b j < 2 then -1 else 0
  Tendsto (fun n : ℕ =>
    ((S (n/2) - S (2^n.log2/2) : ℤ) : ℝ) / Real.log (n : ℝ)^2) atTop (𝓝 0)

/-- Discrepancy of visits to [1/4,1/3) versus [2/3,3/4), on the same orbit. -/
def H2 : Prop :=
  let b (j : ℕ) := ⌊12 * Int.fract (((9 : ℝ)/4)^j / 4)⌋₊
  let S (m : ℕ) : ℤ := ∑ j ∈ range m,
    if b j = 3 then (1 : ℤ) else if b j = 8 then -1 else 0
  Tendsto (fun n : ℕ =>
    ((S (n/2) - S (2^n.log2/2) : ℤ) : ℝ) / Real.log (n : ℝ)^2) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_OeisA71532_conjecture3_R1_H1_R1.H2 := by
  intro hx hy
  let b (j : ℕ) := ⌊12 * Int.fract (((9 : ℝ)/4)^j / 4)⌋₊
  let x (j : ℕ) : ℤ := if 10 ≤ b j then 1 else if b j < 2 then -1 else 0
  let y (j : ℕ) : ℤ := if b j = 3 then 1 else if b j = 8 then -1 else 0
  apply shell_of_pairs x y _ hx hy
  intro j
  simpa only [x, y, b, real_orbit_bin] using paired_signs j

end OMA.R_OeisA71532_conjecture3_R1_H1_R1_H2_R1
