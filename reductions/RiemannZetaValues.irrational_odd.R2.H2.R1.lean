import OMAReductions.R_RiemannZetaValues_irrational_odd_R2
import Mathlib

/-!
Euler's transform gives rational enclosures of exponentially decreasing width.
A pair of adjacent Farey fractions surrounding one enclosure tests every
denominator up to the sum of their denominators minus one. The second step is
a purely finite arithmetic separation problem for arbitrarily large orders.
See https://dlmf.nist.gov/3.9. Credit: @romius
-/
open Finset Filter
open scoped Topology
namespace OMA.R_RiemannZetaValues_irrational_odd_R2_H2_R1

private theorem common_truncation {q : ℕ} (A R : ℕ → ℕ → ℚ) (Z : ℕ → ℝ)
    (ha : ∀ n, 0<n → Tendsto (fun M => (A n M:ℝ)) atTop (𝓝 (Z n)))
    (hr : ∀ n, Tendsto (fun M => (R n M:ℝ)) atTop (𝓝 0))
    (hgrid : ∀ n, (0<n ∧ 2^(2*n-1) ≤ q) → ∀ p : ℤ, (q:ℝ)*Z n ≠ p) :
    ∃ M : ℕ, 0<M ∧ ∀ n : ℕ, (0<n ∧ 2^(2*n-1) ≤ q) →
      (q:ℚ)*(A n M+R n M) < (⌊(q:ℚ)*A n M⌋:ℚ)+1 := by
  have each (n : ℕ) (hn : (0<n ∧ 2^(2*n-1) ≤ q)) : ∀ᶠ M : ℕ in atTop,
      (q:ℚ)*(A n M+R n M) < (⌊(q:ℚ)*A n M⌋:ℚ)+1 := by
    let w := (q:ℝ)*Z n
    have hne := hgrid n hn ⌊w⌋
    have hlow : (⌊w⌋:ℝ) < w := lt_of_le_of_ne (Int.floor_le _) (Ne.symm hne)
    have hup := Int.lt_floor_add_one w
    have l := (ha n hn.1).const_mul (q:ℝ)
    have u := ((ha n hn.1).add (hr n)).const_mul (q:ℝ)
    simp only [add_zero] at u
    filter_upwards [l.eventually_const_lt hlow,u.eventually_lt_const hup] with M hm hu
    have lowQ : (⌊w⌋:ℚ) < (q:ℚ)*A n M := by exact_mod_cast hm
    have upQ : (q:ℚ)*(A n M+R n M) < (⌊w⌋:ℚ)+1 := by exact_mod_cast hu
    have floors : ⌊w⌋ ≤ ⌊(q:ℚ)*A n M⌋ := Int.le_floor.mpr lowQ.le
    have castFloors : (⌊w⌋:ℚ) ≤ (⌊(q:ℚ)*A n M⌋:ℚ) := by exact_mod_cast floors
    exact upQ.trans_le (by linarith)
  have joined : ∀ᶠ M : ℕ in atTop, ∀ n ∈ range (q+1), (0<n ∧ 2^(2*n-1) ≤ q) →
      (q:ℚ)*(A n M+R n M) < (⌊(q:ℚ)*A n M⌋:ℚ)+1 := by
    refine (range (q+1)).eventually_all.mpr ?_
    intro n _
    by_cases hn : (0<n ∧ 2^(2*n-1) ≤ q)
    · filter_upwards [each n hn] with M hm using fun _ => hm
    · exact Eventually.of_forall fun _ h => False.elim (hn h)
  obtain ⟨M,hm,hM⟩ := ((eventually_ge_atTop (1:ℕ)).and joined).exists
  refine ⟨M,hm,fun n hn => hM n (mem_range.mpr ?_) hn⟩
  have h := Nat.lt_two_pow_self (n:=2*n-1)
  obtain ⟨hp,hq⟩ := hn
  omega

private theorem farey_gap {a b c d p q : ℤ} (hb : 0 < b) (hd : 0 < d)
    (det : b*c-a*d=1) (lower : a*q < b*p) (upper : d*p < c*q) : b+d ≤ q := by
  have low : 1 ≤ b*p-a*q := by omega
  have high : 1 ≤ c*q-d*p := by omega
  calc b+d ≤ b*(c*q-d*p)+d*(b*p-a*q) := by
         nlinarith only [mul_nonneg hb.le (sub_nonneg.mpr high),mul_nonneg hd.le (sub_nonneg.mpr low)]
       _ = (b*c-a*d)*q := by ring
       _ = q := by rw [det,one_mul]

private theorem excludes_grid {q : ℕ} (hq : 0<q) {Z : ℝ} {D U : ℚ} (hD : 0<D)
    (zlo : (U:ℝ) ≤ (D:ℝ)*Z) (zhi : (D:ℝ)*Z ≤ (U:ℝ)+1)
    {a b c d : ℤ} (hb : 0<b) (hd : 0<d) (det : b*c-a*d=1) (cap : (q:ℤ)<b+d)
    (lower : (a:ℚ)*D < b*U) (upper : (d:ℚ)*(U+1)<c*D) (p : ℤ) :
    (q:ℝ)*Z ≠ p := by
  have posD : (0:ℝ)<D := by exact_mod_cast hD
  have l : (a:ℝ)*D < b*(U:ℝ) := by exact_mod_cast lower
  have u : (d:ℝ)*((U:ℝ)+1)<c*D := by exact_mod_cast upper
  have lb : (a:ℝ)<b*Z := by
    refine lt_of_mul_lt_mul_right (a:=(D:ℝ)) ?_ posD.le
    have hh := l.trans_le (mul_le_mul_of_nonneg_left zlo (by exact_mod_cast hb.le))
    nlinarith only [hh]
  have ub : (d:ℝ)*Z<c := by
    refine lt_of_mul_lt_mul_right (a:=(D:ℝ)) ?_ posD.le
    have hh := lt_of_le_of_lt (mul_le_mul_of_nonneg_left zhi (by exact_mod_cast hd.le)) u
    nlinarith only [hh]
  intro eq
  have qpos : (0:ℝ)<q := by exact_mod_cast hq
  have hl : a*(q:ℤ)<b*p := by
    have hh := mul_lt_mul_of_pos_left lb qpos
    exact_mod_cast (show (a:ℝ)*q < b*p by nlinarith only [hh,congrArg (fun t : ℝ => (b:ℝ)*t) eq])
  have hu : d*p<c*(q:ℤ) := by
    have hh := mul_lt_mul_of_pos_left ub qpos
    exact_mod_cast (show (d:ℝ)*p < c*q by nlinarith only [hh,congrArg (fun t : ℝ => (d:ℝ)*t) eq])
  exact (not_le_of_gt cap) (farey_gap hb hd det hl hu)

-- Euler enclosure of the zeta series at every finite transform depth.
def H1 : Prop := ∀ n : ℕ, 0<n → ∀ N : ℕ,
  let s := 2*n+1
  let T (f : ℕ → ℚ) (k : ℕ) := f k - f (k+1)
  let U := ∑ j ∈ range N, (2:ℚ)^(N-(j+1)) * ((T^[j]) (fun k : ℕ => 1/((k:ℚ)+1)^s)) 0
  let D := (2:ℚ)^N * (1-2/(2:ℚ)^s)
  let Z := ∑' k : ℕ, (1:ℝ)/((k:ℝ)+1)^s
  (U:ℝ) ≤ (D:ℝ)*Z ∧ (D:ℝ)*Z ≤ (U:ℝ)+1

-- Integer Farey certificates for all orders and the finite set of eligible exponents.
def H2 : Prop := ∀ Q : ℕ, 0<Q → ∀ n : ℕ, 0<n → 2^(2*n-1) ≤ Q → ∃ N : ℕ,
  let s := 2*n+1
  let T (f : ℕ → ℚ) (k : ℕ) := f k - f (k+1)
  let U := ∑ j ∈ range N, (2:ℚ)^(N-(j+1)) * ((T^[j]) (fun k : ℕ => 1/((k:ℚ)+1)^s)) 0
  let D := (2:ℚ)^N * (1-2/(2:ℚ)^s)
  ∃ a b c d : ℤ, 0<b ∧ 0<d ∧ b*c-a*d=1 ∧ (Q:ℤ)<b+d ∧
    (a:ℚ)*D < b*U ∧ (d:ℚ)*(U+1)<c*D

theorem main : H1 → H2 → OMA.R_RiemannZetaValues_irrational_odd_R2.H2 := by
  intro analysis arithmetic q hq
  let A (n M : ℕ) := ∑ k ∈ range M, (1:ℚ)/((k:ℚ)+1)^(2*n+1)
  let R (n M : ℕ) := 1 / ((M:ℚ)*(M+1)^(2*n-1))
  let Z (n : ℕ) := ∑' k : ℕ, (1:ℝ)/((k:ℝ)+1)^(2*n+1)
  have ha (n : ℕ) (hn : 0<n) : Tendsto (fun M => (A n M:ℝ)) atTop (𝓝 (Z n)) := by
    have summ : Summable (fun k : ℕ => (1:ℝ)/((k:ℝ)+1)^(2*n+1)) := by
      simpa using (summable_nat_add_iff (f:=fun k : ℕ => (1:ℝ)/(k:ℝ)^(2*n+1)) 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by omega))
    simpa [A,Z,Rat.cast_sum] using summ.tendsto_sum_tsum_nat
  have hr (n : ℕ) : Tendsto (fun M => (R n M:ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero (fun M => by dsimp [R]; push_cast; positivity) (g:=fun M : ℕ => 1/(M:ℝ))
    · intro M
      by_cases h : M=0
      · simp [R,h]
      have hm : 0<(M:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
      have unit : 1 ≤ ((M:ℝ)+1)^(2*n-1) := one_le_pow₀ (by linarith)
      simp only [R,Rat.cast_div,Rat.cast_one,Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,Rat.cast_pow]
      apply one_div_le_one_div_of_le hm
      nlinarith only [mul_nonneg hm.le (sub_nonneg.mpr unit)]
    · exact tendsto_one_div_atTop_nhds_zero_nat
  have ng (n : ℕ) (hn : 0<n ∧ 2^(2*n-1) ≤ q) (p : ℤ) : (q:ℝ)*Z n ≠ p := by
    obtain ⟨N,a,b,c,d,hb,hd,det,cap,hl,hu⟩ := arithmetic q hq n hn.1 hn.2
    have e := analysis n hn.1 N
    have two : (2:ℚ)^2 ≤ 2^(2*n+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have less : (2:ℚ)/2^(2*n+1) < 1 := (div_lt_one (by positivity)).mpr (by norm_num at two; linarith)
    exact excludes_grid hq (mul_pos (pow_pos (by norm_num) N) (sub_pos.mpr less))
      e.1 e.2 hb hd det cap hl hu p
  obtain ⟨M,hm,hM⟩ := common_truncation A R Z ha hr ng
  exact ⟨M,hm,fun n hn hpow => hM n ⟨hn,hpow⟩⟩

end OMA.R_RiemannZetaValues_irrational_odd_R2_H2_R1
