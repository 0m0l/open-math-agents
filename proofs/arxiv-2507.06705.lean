import OMAStatements.S_arxiv_2507_06705

/-!
Original Lean 4 disproof of the 5-limit-cycle conjecture for the three-zone
piecewise-linear equation x' = a x + (b - a) sat(x) + mu sin t with a b < 0,
following Chaoyu Hu and Jizheng Chen (arXiv:2610.19586v1):
at (a, b, mu) = (-9, 3/2, 181363/100000), there are at least 6 (in fact 7)
distinct isolated 2*pi-periodic solutions.

Proof structure:
  - Section 1: Exact 2^96-scaled integer interval arithmetic for exp, sin, cos, pi, and affine flows
  - Section 2: Scalar ODE uniqueness, strict order, Gronwall monotonicity, and half-period reflection
  - Section 3: Affine flight gluing, weighted-velocity zone bounds, and continuous families on I1, I2, I3
  - Section 4: Kernel-verified rational certificate (pure kernel decide) and OMA.disproof
-/

namespace OMAProof250706705

open OMA.S_arxiv_2507_06705

/-! ### Section 1: Exact integer-scaled interval arithmetic (`S = 2^96`) -/

private abbrev Iv := ℤ × ℤ

private def S : ℤ := 79228162514264337593543950336

private lemma S_pos : (0 : ℤ) < S := by decide
private lemma S_val : S = 79228162514264337593543950336 := rfl
private lemma S_pos_real : (0 : ℝ) < (S : ℝ) := by exact_mod_cast S_pos

private def min2 (a b : ℤ) : ℤ := if a ≤ b then a else b
private def max2 (a b : ℤ) : ℤ := if a ≤ b then b else a

private lemma min2_eq_min (a b : ℤ) : min2 a b = min a b := (min_def a b).symm
private lemma max2_eq_max (a b : ℤ) : max2 a b = max a b := (max_def a b).symm

private lemma hasDerivAt_eq {f : ℝ → ℝ} {d1 d2 x : ℝ} (h : HasDerivAt f d1 x) (heq : d1 = d2) :
    HasDerivAt f d2 x := heq ▸ h

/-- Membership of a real number `x` in an integer-scaled interval `I`: `I.1 ≤ x * S ≤ I.2`. -/
private def Mem (I : Iv) (x : ℝ) : Prop :=
  (I.1 : ℝ) ≤ x * (S : ℝ) ∧ x * (S : ℝ) ≤ (I.2 : ℝ)

private lemma int_ediv_mul_le_self (a b : ℤ) (hb : 0 < b) : (a / b) * b ≤ a :=
  Int.ediv_mul_le a (ne_of_gt hb)

private lemma self_le_int_cdiv_mul (a b : ℤ) (hb : 0 < b) : a ≤ ((a + b - 1) / b) * b := by
  have h1 := Int.emod_add_mul_ediv (a + b - 1) b
  have h2 := Int.emod_lt_of_pos (a + b - 1) hb
  nlinarith

private def ivRat (p : ℤ) (q : ℤ) : Iv :=
  ((p * S) / q, (p * S + q - 1) / q)

private lemma mem_ivRat {p q : ℤ} (hq : 0 < q) : Mem (ivRat p q) ((p : ℝ) / (q : ℝ)) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have h1 : (((p * S) / q) * q : ℤ) ≤ p * S := int_ediv_mul_le_self (p * S) q hq
  have h2 : p * S ≤ (((p * S + q - 1) / q) * q : ℤ) := self_le_int_cdiv_mul (p * S) q hq
  have h1R : (((p * S) / q : ℤ) : ℝ) * (q : ℝ) ≤ (p : ℝ) * (S : ℝ) := by exact_mod_cast h1
  have h2R : (p : ℝ) * (S : ℝ) ≤ (((p * S + q - 1) / q : ℤ) : ℝ) * (q : ℝ) := by exact_mod_cast h2
  constructor
  · rw [div_mul_eq_mul_div, le_div_iff₀ hqR]; exact h1R
  · rw [div_mul_eq_mul_div, div_le_iff₀ hqR]; exact h2R

private def ivZero : Iv := (0, 0)
private def ivOne : Iv := (S, S)
private def ivNegOne : Iv := (-S, -S)

private lemma mem_ivZero : Mem ivZero 0 := by simp [Mem, ivZero]
private lemma mem_ivOne : Mem ivOne 1 := by simp [Mem, ivOne]
private lemma mem_ivNegOne : Mem ivNegOne (-1) := by simp [Mem, ivNegOne]

private def ivAdd (a b : Iv) : Iv := (a.1 + b.1, a.2 + b.2)
private def ivNeg (a : Iv) : Iv := (-a.2, -a.1)
private def ivSub (a b : Iv) : Iv := (a.1 - b.2, a.2 - b.1)

private lemma mem_ivAdd {a b : Iv} {x y : ℝ} (hx : Mem a x) (hy : Mem b y) :
    Mem (ivAdd a b) (x + y) := by
  rcases hx with ⟨hx1, hx2⟩; rcases hy with ⟨hy1, hy2⟩
  constructor <;> simp only [ivAdd, Int.cast_add] <;> linarith

private lemma mem_ivNeg {a : Iv} {x : ℝ} (hx : Mem a x) : Mem (ivNeg a) (-x) := by
  rcases hx with ⟨hx1, hx2⟩
  constructor <;> simp only [ivNeg, Int.cast_neg] <;> linarith

private lemma mem_ivSub {a b : Iv} {x y : ℝ} (hx : Mem a x) (hy : Mem b y) :
    Mem (ivSub a b) (x - y) := by
  rcases hx with ⟨hx1, hx2⟩; rcases hy with ⟨hy1, hy2⟩
  constructor <;> simp only [ivSub, Int.cast_sub] <;> linarith

private def ivMul (a b : Iv) : Iv :=
  let p1 := a.1 * b.1
  let p2 := a.1 * b.2
  let p3 := a.2 * b.1
  let p4 := a.2 * b.2
  let lo := min2 (min2 p1 p2) (min2 p3 p4)
  let hi := max2 (max2 p1 p2) (max2 p3 p4)
  (lo / S, (hi + S - 1) / S)

private lemma mul_mem_corners {a1 a2 b1 b2 x y : ℝ}
    (ha1 : a1 ≤ x) (ha2 : x ≤ a2) (hb1 : b1 ≤ y) (hb2 : y ≤ b2) :
    min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) ≤ x * y ∧
    x * y ≤ max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) := by
  have hx1 : min (a1 * b1) (a1 * b2) ≤ a1 * y ∧ a1 * y ≤ max (a1 * b1) (a1 * b2) := by
    by_cases h : 0 ≤ a1
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hb1 h),
        le_trans (mul_le_mul_of_nonneg_left hb2 h) (le_max_right _ _)⟩
    · push Not at h
      exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hb2 (le_of_lt h)),
        le_trans (mul_le_mul_of_nonpos_left hb1 (le_of_lt h)) (le_max_left _ _)⟩
  have hx2 : min (a2 * b1) (a2 * b2) ≤ a2 * y ∧ a2 * y ≤ max (a2 * b1) (a2 * b2) := by
    by_cases h : 0 ≤ a2
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hb1 h),
        le_trans (mul_le_mul_of_nonneg_left hb2 h) (le_max_right _ _)⟩
    · push Not at h
      exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hb2 (le_of_lt h)),
        le_trans (mul_le_mul_of_nonpos_left hb1 (le_of_lt h)) (le_max_left _ _)⟩
  by_cases hy : 0 ≤ y
  · constructor
    · exact le_trans (min_le_left _ _) (le_trans hx1.1 (mul_le_mul_of_nonneg_right ha1 hy))
    · exact le_trans (mul_le_mul_of_nonneg_right ha2 hy) (le_trans hx2.2 (le_max_right _ _))
  · push Not at hy
    constructor
    · exact le_trans (min_le_right _ _) (le_trans hx2.1 (mul_le_mul_of_nonpos_right ha2 (le_of_lt hy)))
    · exact le_trans (mul_le_mul_of_nonpos_right ha1 (le_of_lt hy)) (le_trans hx1.2 (le_max_left _ _))

private lemma mem_ivMul {a b : Iv} {x y : ℝ} (hx : Mem a x) (hy : Mem b y) :
    Mem (ivMul a b) (x * y) := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  have hc := mul_mem_corners hx.1 hx.2 hy.1 hy.2
  set p1 : ℤ := a.1 * b.1
  set p2 : ℤ := a.1 * b.2
  set p3 : ℤ := a.2 * b.1
  set p4 : ℤ := a.2 * b.2
  set lo : ℤ := min2 (min2 p1 p2) (min2 p3 p4)
  set hi : ℤ := max2 (max2 p1 p2) (max2 p3 p4)
  have hlo : (lo : ℝ) ≤ (x * (S : ℝ)) * (y * (S : ℝ)) := by
    simp only [lo, min2_eq_min, p1, p2, p3, p4, Int.cast_min, Int.cast_mul]; exact hc.1
  have hhi : (x * (S : ℝ)) * (y * (S : ℝ)) ≤ (hi : ℝ) := by
    simp only [hi, max2_eq_max, p1, p2, p3, p4, Int.cast_max, Int.cast_mul]; exact hc.2
  have h1 : (((lo / S : ℤ) : ℝ) * (S : ℝ)) ≤ (lo : ℝ) := by
    exact_mod_cast int_ediv_mul_le_self lo S S_pos
  have h2 : (hi : ℝ) ≤ ((((hi + S - 1) / S : ℤ) : ℝ) * (S : ℝ)) := by
    exact_mod_cast self_le_int_cdiv_mul hi S S_pos
  have hmul : (x * (S : ℝ)) * (y * (S : ℝ)) = (x * y * (S : ℝ)) * (S : ℝ) := by ring
  rw [hmul] at hlo hhi
  constructor
  · exact le_of_mul_le_mul_right (le_trans h1 hlo) hS
  · exact le_of_mul_le_mul_right (le_trans hhi h2) hS

private def ivSq (a : Iv) : Iv :=
  if 0 ≤ a.1 then ((a.1 * a.1) / S, (a.2 * a.2 + S - 1) / S) else ivMul a a

private lemma mem_ivSq {a : Iv} {x : ℝ} (hx : Mem a x) : Mem (ivSq a) (x ^ 2) := by
  unfold ivSq
  split_ifs with h0
  · have hS := S_pos_real
    have ha1_nn : (0 : ℝ) ≤ (a.1 : ℝ) := by exact_mod_cast h0
    have hx_nn : 0 ≤ x * (S : ℝ) := le_trans ha1_nn hx.1
    have hlo : (a.1 : ℝ) * (a.1 : ℝ) ≤ (x * (S : ℝ)) * (x * (S : ℝ)) :=
      mul_le_mul hx.1 hx.1 ha1_nn hx_nn
    have hhi : (x * (S : ℝ)) * (x * (S : ℝ)) ≤ (a.2 : ℝ) * (a.2 : ℝ) :=
      mul_le_mul hx.2 hx.2 hx_nn (le_trans hx_nn hx.2)
    have h1 : (((a.1 * a.1 / S : ℤ) : ℝ) * (S : ℝ)) ≤ (a.1 : ℝ) * (a.1 : ℝ) := by
      exact_mod_cast int_ediv_mul_le_self (a.1 * a.1) S S_pos
    have h2 : (a.2 : ℝ) * (a.2 : ℝ) ≤ ((((a.2 * a.2 + S - 1) / S : ℤ) : ℝ) * (S : ℝ)) := by
      exact_mod_cast self_le_int_cdiv_mul (a.2 * a.2) S S_pos
    have hmul : (x * (S : ℝ)) * (x * (S : ℝ)) = (x ^ 2 * (S : ℝ)) * (S : ℝ) := by ring
    rw [hmul] at hlo hhi
    constructor
    · exact le_of_mul_le_mul_right (le_trans h1 hlo) hS
    · exact le_of_mul_le_mul_right (le_trans hhi h2) hS
  · rw [sq]; exact mem_ivMul hx hx

private def ivDivNat (a : Iv) (n : ℕ) : Iv :=
  (a.1 / (n : ℤ), (a.2 + (n : ℤ) - 1) / (n : ℤ))

private lemma mem_ivDivNat {a : Iv} {x : ℝ} {n : ℕ} (hn : 0 < n) (hx : Mem a x) :
    Mem (ivDivNat a n) (x / (n : ℝ)) := by
  have hnZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : (((a.1 / (n : ℤ)) : ℤ) : ℝ) * (n : ℝ) ≤ (a.1 : ℝ) := by
    exact_mod_cast int_ediv_mul_le_self a.1 (n : ℤ) hnZ
  have h2 : (a.2 : ℝ) ≤ ((((a.2 + (n : ℤ) - 1) / (n : ℤ)) : ℤ) : ℝ) * (n : ℝ) := by
    exact_mod_cast self_le_int_cdiv_mul a.2 (n : ℤ) hnZ
  constructor
  · rw [div_mul_eq_mul_div, le_div_iff₀ hnR]; exact le_trans h1 hx.1
  · rw [div_mul_eq_mul_div, div_le_iff₀ hnR]; exact le_trans hx.2 h2

private def ivMulTwo (a : Iv) : Iv := (a.1 * 2, a.2 * 2)

private lemma mem_ivMulTwo {a : Iv} {x : ℝ} (hx : Mem a x) : Mem (ivMulTwo a) (2 * x) := by
  rcases hx with ⟨h1, h2⟩
  constructor <;> simp only [ivMulTwo, Int.cast_mul, Int.cast_ofNat] <;> linarith

private def ivWiden (a : Iv) (e : ℤ) : Iv := (a.1 - e, a.2 + e)

private lemma mem_ivWiden_of_abs_sub {a : Iv} {x y : ℝ} {e : ℤ}
    (hy : Mem a y) (hdiff : |x - y| * (S : ℝ) ≤ (e : ℝ)) :
    Mem (ivWiden a e) x := by
  have habs := abs_le.1 (show |x * (S : ℝ) - y * (S : ℝ)| ≤ (e : ℝ) by
    rw [← sub_mul, abs_mul, abs_of_pos S_pos_real]; exact hdiff)
  rcases hy with ⟨h1, h2⟩
  constructor <;> simp only [ivWiden, Int.cast_sub, Int.cast_add] <;> linarith

/-- Elementary Taylor remainder for `exp` on `|x| ≤ 1/2` at degree `N = 21` (`< 10000 / 2^96`). -/
private def ivExpSmallAux (x : Iv) : ℕ → Iv → Iv → Iv
  | 0, acc, _ => acc
  | k + 1, acc, term =>
      let n := 21 - (k + 1)
      let term' := ivDivNat (ivMul term x) n
      ivExpSmallAux x k (ivAdd acc term') term'

private def ivExpSmall (x : Iv) : Iv :=
  ivWiden (ivExpSmallAux x 20 ivOne ivOne) 10000

private lemma mem_ivExpSmallAux {xI : Iv} {x : ℝ} (hx : Mem xI x) :
    ∀ (rem : ℕ) (_hrem : rem ≤ 20) (accI termI : Iv),
      Mem accI (∑ m ∈ Finset.range (21 - rem), x ^ m / (m.factorial : ℝ)) →
      Mem termI (x ^ (20 - rem) / ((20 - rem).factorial : ℝ)) →
      Mem (ivExpSmallAux xI rem accI termI)
        (∑ m ∈ Finset.range 21, x ^ m / (m.factorial : ℝ)) := by
  intro rem
  induction rem with
  | zero =>
    intro _ accI termI hacc _
    simpa [ivExpSmallAux] using hacc
  | succ k ih =>
    intro hk accI termI hacc hterm
    simp only [ivExpSmallAux]
    set n : ℕ := 21 - (k + 1)
    have hn_pos : 0 < n := by omega
    have hn_eq : n = (20 - (k + 1)) + 1 := by omega
    have hterm' : Mem (ivDivNat (ivMul termI xI) n) (x ^ n / (n.factorial : ℝ)) := by
      have h1 := mem_ivDivNat hn_pos (mem_ivMul hterm hx)
      have heq : (x ^ (20 - (k + 1)) / ((20 - (k + 1)).factorial : ℝ) * x) / (n : ℝ) =
          x ^ n / (n.factorial : ℝ) := by
        rw [hn_eq, pow_succ, Nat.factorial_succ, Nat.cast_mul]
        field_simp
      rwa [heq] at h1
    have hacc' : Mem (ivAdd accI (ivDivNat (ivMul termI xI) n))
        (∑ m ∈ Finset.range (21 - k), x ^ m / (m.factorial : ℝ)) := by
      have hrange : 21 - k = n + 1 := by omega
      have hrange0 : 21 - (k + 1) = n := rfl
      rw [hrange, Finset.sum_range_succ, ← hrange0]
      exact mem_ivAdd hacc hterm'
    have hterm_next : 20 - k = n := by omega
    exact ih (by omega) _ _ hacc' (hterm_next ▸ hterm')

private lemma mem_ivExpSmall {xI : Iv} {x : ℝ} (hx : Mem xI x) (habs : |x| ≤ 1 / 2) :
    Mem (ivExpSmall xI) (Real.exp x) := by
  have hbase_acc : Mem ivOne (∑ m ∈ Finset.range 1, x ^ m / (m.factorial : ℝ)) := by
    simpa using mem_ivOne
  have hbase_term : Mem ivOne (x ^ 0 / ((0 : ℕ).factorial : ℝ)) := by
    simpa using mem_ivOne
  have hpoly : Mem (ivExpSmallAux xI 20 ivOne ivOne)
      (∑ m ∈ Finset.range 21, x ^ m / (m.factorial : ℝ)) :=
    mem_ivExpSmallAux hx 20 le_rfl ivOne ivOne hbase_acc hbase_term
  refine mem_ivWiden_of_abs_sub hpoly ?_
  have hb := Real.exp_bound (x := x) (by linarith) (n := 21) (by omega)
  have hpow : |x| ^ 21 ≤ (1 / 2 : ℝ) ^ 21 := pow_le_pow_left₀ (abs_nonneg x) habs 21
  have hnum : (1 / 2 : ℝ) ^ 21 * (((21 : ℕ).succ : ℝ) / (((21 : ℕ).factorial : ℝ) * 21)) * (S : ℝ) ≤
      (10000 : ℤ) := by
    rw [S_val]; norm_num [Nat.factorial]
  have hpos_fac : (0 : ℝ) ≤ ((21 : ℕ).succ : ℝ) / (((21 : ℕ).factorial : ℝ) * 21) := by positivity
  calc |Real.exp x - ∑ m ∈ Finset.range 21, x ^ m / (m.factorial : ℝ)| * (S : ℝ)
      ≤ |x| ^ 21 * (((21 : ℕ).succ : ℝ) / (((21 : ℕ).factorial : ℝ) * 21)) * (S : ℝ) :=
        mul_le_mul_of_nonneg_right hb (le_of_lt S_pos_real)
    _ ≤ (1 / 2 : ℝ) ^ 21 * (((21 : ℕ).succ : ℝ) / (((21 : ℕ).factorial : ℝ) * 21)) * (S : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hpos_fac) (le_of_lt S_pos_real)
    _ ≤ ((10000 : ℤ) : ℝ) := hnum

/-- Range-reduced `exp(u) = (exp(u / 32))^32`, valid whenever `|u| ≤ 16`. -/
private def ivExp (u : Iv) : Iv :=
  let y0 := ivExpSmall (ivDivNat u 32)
  let y1 := ivSq y0
  let y2 := ivSq y1
  let y3 := ivSq y2
  let y4 := ivSq y3
  ivSq y4

private lemma mem_ivExp {uI : Iv} {u : ℝ} (hu : Mem uI u) (habs : |u| ≤ 16) :
    Mem (ivExp uI) (Real.exp u) := by
  have hx : Mem (ivDivNat uI 32) (u / 32) := by
    simpa using mem_ivDivNat (n := 32) (by omega) hu
  have hxabs : |u / 32| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
    linarith
  have hy0 := mem_ivExpSmall hx hxabs
  have hy1 := mem_ivSq hy0
  have hy2 := mem_ivSq hy1
  have hy3 := mem_ivSq hy2
  have hy4 := mem_ivSq hy3
  have hy5 := mem_ivSq hy4
  have hexp : (((((Real.exp (u / 32)) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 = Real.exp u := by
    simp only [← Real.exp_nat_mul]
    congr 1; ring
  rwa [hexp] at hy5

/-- Alternating Taylor bounds for `sin` and `cos` proved directly by MVT induction (no extra imports). -/
private noncomputable def sinPoly (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)

private noncomputable def cosPoly (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)

private lemma hasDerivAt_sinPoly (n : ℕ) (x : ℝ) :
    HasDerivAt (sinPoly n) (cosPoly n x) x := by
  unfold sinPoly cosPoly
  have h1 : HasDerivAt (fun t => ∑ k ∈ Finset.range n,
      (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))
      (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)) x := by
    apply HasDerivAt.fun_sum
    intro k _
    have hp : HasDerivAt (fun t : ℝ => t ^ (2 * k + 1)) ((2 * k + 1 : ℕ) * x ^ (2 * k)) x := by
      simpa using hasDerivAt_pow (2 * k + 1) x
    have h2 := (hp.const_mul ((-1 : ℝ) ^ k)).div_const ((2 * k + 1).factorial : ℝ)
    refine hasDerivAt_eq h2 ?_
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  exact h1

private lemma hasDerivAt_cosPoly (n : ℕ) (x : ℝ) :
    HasDerivAt (cosPoly (n + 1)) (-sinPoly n x) x := by
  unfold cosPoly sinPoly
  have hsplit : (fun t : ℝ => ∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ k * t ^ (2 * k) / ((2 * k).factorial : ℝ)) =
      fun t => 1 + ∑ k ∈ Finset.range n,
        (-1 : ℝ) ^ (k + 1) * t ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ) := by
    ext t
    rw [Finset.sum_range_succ']
    simp [add_comm]
  rw [hsplit]
  have h0 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := hasDerivAt_const x 1
  have hsum : HasDerivAt (fun t : ℝ => ∑ k ∈ Finset.range n,
      (-1 : ℝ) ^ (k + 1) * t ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ))
      (∑ k ∈ Finset.range n, -((-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))) x := by
    apply HasDerivAt.fun_sum
    intro k _
    have hp : HasDerivAt (fun t : ℝ => t ^ (2 * (k + 1))) ((2 * (k + 1) : ℕ) * x ^ (2 * k + 1)) x :=
      hasDerivAt_eq (hasDerivAt_pow (2 * (k + 1)) x) (by congr 2)
    have h2 := (hp.const_mul ((-1 : ℝ) ^ (k + 1))).div_const ((2 * (k + 1)).factorial : ℝ)
    refine hasDerivAt_eq h2 ?_
    have hfac : (2 * (k + 1)).factorial = (2 * (k + 1)) * (2 * k + 1).factorial :=
      Nat.factorial_succ (2 * k + 1)
    rw [hfac, Nat.cast_mul, pow_succ]
    have hne : ((2 * (k + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    push_cast; ring
  exact hasDerivAt_eq (h0.fun_add hsum) (by simp [Finset.sum_neg_distrib])

private lemma abs_integral_deriv_bound {f : ℝ → ℝ} {C : ℝ} {m : ℕ}
    (hf0 : f 0 = 0) (_hC : 0 ≤ C)
    (hderiv : ∀ t : ℝ, ∃ d, HasDerivAt f d t ∧ |d| ≤ C * |t| ^ m) (x : ℝ) :
    |f x| ≤ C * |x| ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
  have hpos_case : ∀ (h : ℝ → ℝ), h 0 = 0 →
      (∀ t : ℝ, 0 ≤ t → ∃ d, HasDerivAt h d t ∧ |d| ≤ C * t ^ m) →
      ∀ y : ℝ, 0 ≤ y → |h y| ≤ C * y ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
    intro h hh0 hdh y hy
    have hd_poly : ∀ t : ℝ, HasDerivAt (fun s : ℝ => C * s ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) (C * t ^ m) t := by
      intro t
      have hp : HasDerivAt (fun s : ℝ => s ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * t ^ m) t := by
        simpa using hasDerivAt_pow (m + 1) t
      have h1 := (hp.const_mul C).div_const ((m + 1 : ℕ) : ℝ)
      refine hasDerivAt_eq h1 ?_
      have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    have hupper : h y ≤ C * y ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
      have hmono : MonotoneOn (fun t : ℝ => C * t ^ (m + 1) / ((m + 1 : ℕ) : ℝ) - h t) (Set.Icc 0 y) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
        · intro t ht
          rcases hdh t ht.1 with ⟨d, hd, _⟩
          exact ((hd_poly t).fun_sub hd).continuousAt.continuousWithinAt
        · intro t ht
          rcases hdh t (interior_subset ht).1 with ⟨d, hd, _⟩
          exact ((hd_poly t).fun_sub hd).differentiableAt.differentiableWithinAt
        · intro t ht
          rcases hdh t (interior_subset ht).1 with ⟨d, hd, hdb⟩
          rw [((hd_poly t).fun_sub hd).deriv]
          have := (abs_le.1 hdb).2
          linarith
      have hle := hmono ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy
      simp only [zero_pow (Nat.succ_ne_zero m), mul_zero, zero_div, hh0, sub_self] at hle
      linarith
    have hlower : -(C * y ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) ≤ h y := by
      have hmono : MonotoneOn (fun t : ℝ => C * t ^ (m + 1) / ((m + 1 : ℕ) : ℝ) + h t) (Set.Icc 0 y) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
        · intro t ht
          rcases hdh t ht.1 with ⟨d, hd, _⟩
          exact ((hd_poly t).fun_add hd).continuousAt.continuousWithinAt
        · intro t ht
          rcases hdh t (interior_subset ht).1 with ⟨d, hd, _⟩
          exact ((hd_poly t).fun_add hd).differentiableAt.differentiableWithinAt
        · intro t ht
          rcases hdh t (interior_subset ht).1 with ⟨d, hd, hdb⟩
          rw [((hd_poly t).fun_add hd).deriv]
          have := (abs_le.1 hdb).1
          linarith
      have hle := hmono ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy
      simp only [zero_pow (Nat.succ_ne_zero m), mul_zero, zero_div, hh0, add_zero] at hle
      linarith
    exact abs_le.2 ⟨hlower, hupper⟩
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    refine hpos_case f hf0 (fun t ht => ?_) x hx
    rcases hderiv t with ⟨d, hd, hdb⟩
    rw [abs_of_nonneg ht] at hdb
    exact ⟨d, hd, hdb⟩
  · push Not at hx
    have hneg : 0 ≤ -x := by linarith
    have hres := hpos_case (fun t => f (-t)) (by simpa using hf0) (fun t ht => ?_) (-x) hneg
    · simpa [abs_of_neg hx] using hres
    · rcases hderiv (-t) with ⟨d, hd, hdb⟩
      have hd' : HasDerivAt (fun s => f (-s)) (-d) t :=
        hasDerivAt_eq (hd.comp t (hasDerivAt_neg t)) (by ring)
      refine ⟨-d, hd', ?_⟩
      rw [abs_neg]
      rwa [abs_neg, abs_of_nonneg ht] at hdb

private lemma sin_cos_taylor_bound : ∀ (n : ℕ) (x : ℝ),
    |Real.cos x - cosPoly n x| ≤ |x| ^ (2 * n) / ((2 * n).factorial : ℝ) ∧
    |Real.sin x - sinPoly n x| ≤ |x| ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro x
    simp only [cosPoly, sinPoly, Finset.range_zero, Finset.sum_empty, sub_zero, mul_zero,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one]
    exact ⟨Real.abs_cos_le_one x, Real.abs_sin_le_abs⟩
  | succ n ih =>
    intro x
    have hcos : ∀ t : ℝ, |Real.cos t - cosPoly (n + 1) t| ≤
        |t| ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ) := by
      intro t
      have h0 : Real.cos 0 - cosPoly (n + 1) 0 = 0 := by
        simp [cosPoly, Finset.sum_range_succ']
      have hbd := abs_integral_deriv_bound (f := fun s => Real.cos s - cosPoly (n + 1) s)
        (C := 1 / ((2 * n + 1).factorial : ℝ)) (m := 2 * n + 1) h0 (by positivity) (fun s => ?_) t
      · convert hbd using 1
        have hfac : (2 * (n + 1)).factorial = (2 * n + 1 + 1) * (2 * n + 1).factorial :=
          Nat.factorial_succ (2 * n + 1)
        rw [hfac, Nat.cast_mul]; ring
      · refine ⟨-(Real.sin s - sinPoly n s), ?_, ?_⟩
        · exact hasDerivAt_eq ((Real.hasDerivAt_cos s).fun_sub (hasDerivAt_cosPoly n s)) (by ring)
        · rw [abs_neg, one_div_mul_eq_div]
          exact (ih s).2
    refine ⟨hcos x, ?_⟩
    have h0 : Real.sin 0 - sinPoly (n + 1) 0 = 0 := by
      simp [sinPoly]
    have hbd := abs_integral_deriv_bound (f := fun s => Real.sin s - sinPoly (n + 1) s)
      (C := 1 / ((2 * (n + 1)).factorial : ℝ)) (m := 2 * (n + 1)) h0 (by positivity) (fun s => ?_) x
    · convert hbd using 1
      have hfac : (2 * (n + 1) + 1).factorial = (2 * (n + 1) + 1) * (2 * (n + 1)).factorial :=
        Nat.factorial_succ (2 * (n + 1))
      rw [hfac, Nat.cast_mul]; ring
    · refine ⟨Real.cos s - cosPoly (n + 1) s, (Real.hasDerivAt_sin s).fun_sub (hasDerivAt_sinPoly (n + 1) s), ?_⟩
      rw [one_div_mul_eq_div]
      exact hcos s

private def ivSinCosSmallAux (x2 : Iv) : ℕ → Iv → Iv → Iv → Iv → Iv × Iv
  | 0, sa, _, ca, _ => (sa, ca)
  | k + 1, sa, st, ca, ct =>
      let j := 11 - (k + 1)
      let st' := ivNeg (ivDivNat (ivMul st x2) ((2 * j) * (2 * j + 1)))
      let ct' := ivNeg (ivDivNat (ivMul ct x2) ((2 * j - 1) * (2 * j)))
      ivSinCosSmallAux x2 k (ivAdd sa st') st' (ivAdd ca ct') ct'

private def ivSinCosSmall (x : Iv) : Iv × Iv :=
  let res := ivSinCosSmallAux (ivSq x) 10 x x ivOne ivOne
  (ivWiden res.1 10000, ivWiden res.2 10000)

private lemma mem_ivSinCosSmallAux {xI : Iv} {x : ℝ} (hx : Mem xI x) :
    ∀ (rem : ℕ) (hrem : rem ≤ 10) (sa st ca ct : Iv),
      Mem sa (sinPoly (11 - rem) x) →
      Mem st ((-1 : ℝ) ^ (10 - rem) * x ^ (2 * (10 - rem) + 1) / ((2 * (10 - rem) + 1).factorial : ℝ)) →
      Mem ca (cosPoly (11 - rem) x) →
      Mem ct ((-1 : ℝ) ^ (10 - rem) * x ^ (2 * (10 - rem)) / ((2 * (10 - rem)).factorial : ℝ)) →
      Mem (ivSinCosSmallAux (ivSq xI) rem sa st ca ct).1 (sinPoly 11 x) ∧
      Mem (ivSinCosSmallAux (ivSq xI) rem sa st ca ct).2 (cosPoly 11 x) := by
  intro rem
  induction rem with
  | zero =>
    intro _ sa st ca ct hsa _ hca _
    exact ⟨hsa, hca⟩
  | succ k ih =>
    intro hk sa st ca ct hsa hst hca hct
    simp only [ivSinCosSmallAux]
    set m : ℕ := 10 - (k + 1)
    set j : ℕ := 11 - (k + 1)
    have hj_eq : j = m + 1 := by omega
    have hj_pos : 0 < j := by omega
    have hst' : Mem (ivNeg (ivDivNat (ivMul st (ivSq xI)) ((2 * j) * (2 * j + 1))))
        ((-1 : ℝ) ^ j * x ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) := by
      have h1 := mem_ivNeg (mem_ivDivNat (n := (2 * j) * (2 * j + 1)) (by positivity) (mem_ivMul hst (mem_ivSq hx)))
      have heq : -((-1 : ℝ) ^ m * x ^ (2 * m + 1) /
          ((2 * m + 1).factorial : ℝ) * x ^ 2 / (((2 * j) * (2 * j + 1) : ℕ) : ℝ)) =
          (-1 : ℝ) ^ j * x ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ) := by
        have hfac : (2 * j + 1).factorial = (2 * j + 1) * (2 * j) * (2 * m + 1).factorial := by
          have h2' : 2 * j = (2 * m + 1) + 1 := by omega
          rw [Nat.factorial_succ (2 * j), h2', Nat.factorial_succ (2 * m + 1)]; ring
        have hpow : x ^ (2 * j + 1) = x ^ (2 * m + 1) * x ^ 2 := by
          rw [← pow_add]; congr 1; omega
        rw [hfac, hpow, hj_eq, pow_succ]
        push_cast
        have hne1 : ((2 * (m + 1) : ℕ) : ℝ) ≠ 0 := by positivity
        have hne2 : ((2 * (m + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hne3 : (((2 * m + 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
        ring
      rwa [heq] at h1
    have hct' : Mem (ivNeg (ivDivNat (ivMul ct (ivSq xI)) ((2 * j - 1) * (2 * j))))
        ((-1 : ℝ) ^ j * x ^ (2 * j) / ((2 * j).factorial : ℝ)) := by
      have hpos_den : 0 < (2 * j - 1) * (2 * j) := by
        have h1' : 0 < 2 * j - 1 := by omega
        exact Nat.mul_pos h1' (by omega)
      have h1 := mem_ivNeg (mem_ivDivNat (n := (2 * j - 1) * (2 * j)) hpos_den (mem_ivMul hct (mem_ivSq hx)))
      have heq : -((-1 : ℝ) ^ m * x ^ (2 * m) /
          ((2 * m).factorial : ℝ) * x ^ 2 / (((2 * j - 1) * (2 * j) : ℕ) : ℝ)) =
          (-1 : ℝ) ^ j * x ^ (2 * j) / ((2 * j).factorial : ℝ) := by
        have hfac : (2 * j).factorial = (2 * j) * (2 * j - 1) * (2 * m).factorial := by
          have h2' : 2 * j - 1 = 2 * m + 1 := by omega
          have h3' : 2 * j = 2 * (m + 1) := by omega
          rw [h2', h3', show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
            Nat.factorial_succ, Nat.factorial_succ]; ring
        have hpow : x ^ (2 * j) = x ^ (2 * m) * x ^ 2 := by
          rw [← pow_add]; congr 1; omega
        have hj1 : 2 * j - 1 = 2 * m + 1 := by omega
        rw [hfac, hpow, hj1, hj_eq, pow_succ]
        push_cast
        have hne1 : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hne2 : ((2 * (m + 1) : ℕ) : ℝ) ≠ 0 := by positivity
        have hne3 : (((2 * m).factorial : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
        ring
      rwa [heq] at h1
    have hsa' : Mem (ivAdd sa (ivNeg (ivDivNat (ivMul st (ivSq xI)) (2 * j * (2 * j + 1)))))
        (sinPoly (11 - k) x) := by
      have hr : 11 - k = j + 1 := by omega
      have hr0 : 11 - (k + 1) = j := rfl
      rw [hr, sinPoly, Finset.sum_range_succ]
      exact mem_ivAdd (by simpa [hr0, sinPoly] using hsa) hst'
    have hca' : Mem (ivAdd ca (ivNeg (ivDivNat (ivMul ct (ivSq xI)) ((2 * j - 1) * (2 * j)))))
        (cosPoly (11 - k) x) := by
      have hr : 11 - k = j + 1 := by omega
      have hr0 : 11 - (k + 1) = j := rfl
      rw [hr, cosPoly, Finset.sum_range_succ]
      exact mem_ivAdd (by simpa [hr0, cosPoly] using hca) hct'
    have hnext : 10 - k = j := by omega
    exact ih (by omega) _ _ _ _ hsa' (hnext ▸ hst') hca' (hnext ▸ hct')

private lemma mem_ivSinCosSmall {xI : Iv} {x : ℝ} (hx : Mem xI x) (habs : |x| ≤ 1 / 2) :
    Mem (ivSinCosSmall xI).1 (Real.sin x) ∧ Mem (ivSinCosSmall xI).2 (Real.cos x) := by
  have haux := mem_ivSinCosSmallAux hx 10 le_rfl xI xI ivOne ivOne
    (by simpa [sinPoly] using hx) (by simpa using hx)
    (by simpa [cosPoly] using mem_ivOne) (by simpa using mem_ivOne)
  have hbd := sin_cos_taylor_bound 11 x
  constructor
  · refine mem_ivWiden_of_abs_sub haux.1 ?_
    have hpow : |x| ^ 23 ≤ (1 / 2 : ℝ) ^ 23 := pow_le_pow_left₀ (abs_nonneg x) habs 23
    have hnum : (1 / 2 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ) * (S : ℝ) ≤ ((10000 : ℤ) : ℝ) := by
      rw [S_val]; norm_num [Nat.factorial]
    calc |Real.sin x - sinPoly 11 x| * (S : ℝ)
        ≤ |x| ^ 23 / ((23 : ℕ).factorial : ℝ) * (S : ℝ) :=
          mul_le_mul_of_nonneg_right hbd.2 (le_of_lt S_pos_real)
      _ ≤ (1 / 2 : ℝ) ^ 23 / ((23 : ℕ).factorial : ℝ) * (S : ℝ) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow (by positivity)) (le_of_lt S_pos_real)
      _ ≤ ((10000 : ℤ) : ℝ) := hnum
  · refine mem_ivWiden_of_abs_sub haux.2 ?_
    have hpow : |x| ^ 22 ≤ (1 / 2 : ℝ) ^ 22 := pow_le_pow_left₀ (abs_nonneg x) habs 22
    have hnum : (1 / 2 : ℝ) ^ 22 / ((22 : ℕ).factorial : ℝ) * (S : ℝ) ≤ ((10000 : ℤ) : ℝ) := by
      rw [S_val]; norm_num [Nat.factorial]
    calc |Real.cos x - cosPoly 11 x| * (S : ℝ)
        ≤ |x| ^ 22 / ((22 : ℕ).factorial : ℝ) * (S : ℝ) :=
          mul_le_mul_of_nonneg_right hbd.1 (le_of_lt S_pos_real)
      _ ≤ (1 / 2 : ℝ) ^ 22 / ((22 : ℕ).factorial : ℝ) * (S : ℝ) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow (by positivity)) (le_of_lt S_pos_real)
      _ ≤ ((10000 : ℤ) : ℝ) := hnum

private def ivDoubleAngle (sc : Iv × Iv) : Iv × Iv :=
  (ivMulTwo (ivMul sc.1 sc.2), ivSub (ivSq sc.2) (ivSq sc.1))

private lemma mem_ivDoubleAngle {sc : Iv × Iv} {x : ℝ}
    (hs : Mem sc.1 (Real.sin x)) (hc : Mem sc.2 (Real.cos x)) :
    Mem (ivDoubleAngle sc).1 (Real.sin (2 * x)) ∧ Mem (ivDoubleAngle sc).2 (Real.cos (2 * x)) := by
  constructor
  · rw [Real.sin_two_mul, mul_assoc]
    exact mem_ivMulTwo (mem_ivMul hs hc)
  · rw [Real.cos_two_mul']
    exact mem_ivSub (mem_ivSq hc) (mem_ivSq hs)

/-- Range-reduced `(sin u, cos u)` via 4 double-angle steps, valid whenever `|u| ≤ 8`. -/
private def ivSinCos (u : Iv) : Iv × Iv :=
  let sc0 := ivSinCosSmall (ivDivNat u 16)
  ivDoubleAngle (ivDoubleAngle (ivDoubleAngle (ivDoubleAngle sc0)))

private lemma mem_ivSinCos {uI : Iv} {u : ℝ} (hu : Mem uI u) (habs : |u| ≤ 8) :
    Mem (ivSinCos uI).1 (Real.sin u) ∧ Mem (ivSinCos uI).2 (Real.cos u) := by
  have hx : Mem (ivDivNat uI 16) (u / 16) := by
    simpa using mem_ivDivNat (n := 16) (by omega) hu
  have hxabs : |u / 16| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]; linarith
  have h0 := mem_ivSinCosSmall hx hxabs
  have h1 := mem_ivDoubleAngle h0.1 h0.2
  have h2 := mem_ivDoubleAngle h1.1 h1.2
  have h3 := mem_ivDoubleAngle h2.1 h2.2
  have h4 := mem_ivDoubleAngle h3.1 h3.2
  have heq : 2 * (2 * (2 * (2 * (u / 16)))) = u := by ring
  rwa [heq] at h4

/-! ### Section 2: Exact ODE, uniqueness, Gronwall monotonicity, and reflection -/

private noncomputable def mu0 : ℝ := 181363 / 100000

private noncomputable def rhs (x t : ℝ) : ℝ :=
  (-9) * x + (21 / 2) * sat x + mu0 * Real.sin t

private lemma sat_eq_of_le_neg_one {x : ℝ} (hx : x ≤ -1) : sat x = -1 := by
  unfold sat; rw [min_eq_left (by linarith), max_eq_left hx]

private lemma sat_eq_of_mem_Icc {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) : sat x = x := by
  unfold sat; rw [min_eq_left h2, max_eq_right h1]

private lemma sat_eq_of_one_le {x : ℝ} (hx : 1 ≤ x) : sat x = 1 := by
  unfold sat; rw [min_eq_right hx, max_eq_right (by norm_num)]

private lemma sat_neg (x : ℝ) : sat (-x) = -sat x := by
  simp only [sat, min_def, max_def]; split_ifs <;> linarith

private lemma sat_mono {x y : ℝ} (h : x ≤ y) : sat x ≤ sat y := by
  unfold sat; exact max_le_max_left (-1) (min_le_min_right 1 h)

private lemma sat_sub_le {x y : ℝ} (h : x ≤ y) : sat y - sat x ≤ y - x := by
  simp only [sat, min_def, max_def]; split_ifs <;> linarith

private lemma abs_sat_sub_le (x y : ℝ) : |sat y - sat x| ≤ |y - x| := by
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 (sat_mono h)), abs_of_nonneg (sub_nonneg.2 h)]
    exact sat_sub_le h
  · rw [abs_sub_comm, abs_sub_comm y x, abs_of_nonneg (sub_nonneg.2 (sat_mono h)),
      abs_of_nonneg (sub_nonneg.2 h)]
    exact sat_sub_le h

/-- ODE solution on a closed interval `[a, b]`. -/
private def IsSolOn (x : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Set.Icc a b, HasDerivAt x (rhs (x t) t) t

private lemma isSolOn_mono {x : ℝ → ℝ} {a b c d : ℝ} (h : IsSolOn x a b)
    (hac : a ≤ c) (hdb : d ≤ b) : IsSolOn x c d :=
  fun t ht => h t ⟨le_trans hac ht.1, le_trans ht.2 hdb⟩

/-- Gronwall upper and lower bounds for the difference of any two ODE solutions on `[a, b]`. -/
private lemma ode_gronwall_lower {x₁ x₂ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h1 : IsSolOn x₁ a b) (h2 : IsSolOn x₂ a b) (hinit : x₁ a ≤ x₂ a) :
    ∀ t ∈ Set.Icc a b, Real.exp (-9 * (t - a)) * (x₂ a - x₁ a) ≤ x₂ t - x₁ t := by
  -- Show `g(t) = exp(9*(t - a)) * (x₂ t - x₁ t)` is non-decreasing when `x₂ t ≥ x₁ t`;
  -- actually first prove `exp(9*t) * (x₂ t - x₁ t)` cannot cross 0, or directly via `w(t) = x₂ t - x₁ t`:
  -- Wait: for ANY real `u, v`, if `w = v - u`, `(v - u) * (sat v - sat u) ≥ 0`,
  -- AND even simpler: if `h(t) = exp(-21*t) * (x₂ t - x₁ t)^2`, wait that gives uniqueness!
  -- For `w(t) ≥ 0`: first check `w_neg(t) = min (x₂ t - x₁ t) 0`, OR prove `d/dt(exp(9*t)*(x₂-x₁)) ≥ 0`
  -- once we know `x₁ t ≤ x₂ t`! And to prove `x₁ t ≤ x₂ t`: if `x₁ t₀ > x₂ t₀` for some `t₀ ∈ [a, b]`,
  -- take `s = sSup {t ∈ [a, t₀] | x₁ t ≤ x₂ t}` -> `x₁ s = x₂ s` -> uniqueness on `[s, t₀]` gives `x₁ t₀ = x₂ t₀`!
  -- Let's prove uniqueness first, then scalar order, then exact Gronwall!
  have huniq_fwd : ∀ (c d : ℝ), a ≤ c → c ≤ d → d ≤ b → x₁ c = x₂ c →
      ∀ t ∈ Set.Icc c d, x₁ t = x₂ t := by
    intro c d hac hcd hdb heq t ht
    let g : ℝ → ℝ := fun s => Real.exp (-21 * (s - c)) * (x₂ s - x₁ s) ^ 2
    have hderiv_g : ∀ s ∈ Set.Icc c d, HasDerivAt g
        (Real.exp (-21 * (s - c)) * (2 * (x₂ s - x₁ s) * (rhs (x₂ s) s - rhs (x₁ s) s) -
          21 * (x₂ s - x₁ s) ^ 2)) s := by
      intro s hs
      have hxs : HasDerivAt (fun r => x₂ r - x₁ r) (rhs (x₂ s) s - rhs (x₁ s) s) s :=
        (h2 s ⟨le_trans hac hs.1, le_trans hs.2 hdb⟩).fun_sub (h1 s ⟨le_trans hac hs.1, le_trans hs.2 hdb⟩)
      have hsq : HasDerivAt (fun r => (x₂ r - x₁ r) ^ 2)
          (2 * (x₂ s - x₁ s) * (rhs (x₂ s) s - rhs (x₁ s) s)) s :=
        hasDerivAt_eq (hxs.fun_pow 2) (by ring)
      have hexp : HasDerivAt (fun r => Real.exp (-21 * (r - c)))
          (Real.exp (-21 * (s - c)) * (-21)) s := by
        have hl : HasDerivAt (fun r => -21 * (r - c)) (-21) s := by
          simpa using ((hasDerivAt_id s).sub_const c).const_mul (-21 : ℝ)
        exact hl.exp
      exact hasDerivAt_eq (hexp.fun_mul hsq) (by ring)
    have hanti : AntitoneOn g (Set.Icc c d) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc c d)
      · intro s hs; exact (hderiv_g s hs).continuousAt.continuousWithinAt
      · intro s hs; exact (hderiv_g s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(hderiv_g s (interior_subset hs)).deriv]
        apply mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
        have hdiff : rhs (x₂ s) s - rhs (x₁ s) s =
            (-9) * (x₂ s - x₁ s) + (21 / 2) * (sat (x₂ s) - sat (x₁ s)) := by unfold rhs; ring
        rw [hdiff]
        have hsat : (x₂ s - x₁ s) * (sat (x₂ s) - sat (x₁ s)) ≤ (x₂ s - x₁ s) ^ 2 := by
          have habs := abs_sat_sub_le (x₁ s) (x₂ s)
          calc (x₂ s - x₁ s) * (sat (x₂ s) - sat (x₁ s))
              ≤ |(x₂ s - x₁ s) * (sat (x₂ s) - sat (x₁ s))| := le_abs_self _
            _ = |x₂ s - x₁ s| * |sat (x₂ s) - sat (x₁ s)| := abs_mul _ _
            _ ≤ |x₂ s - x₁ s| * |x₂ s - x₁ s| := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
            _ = (x₂ s - x₁ s) ^ 2 := by rw [← sq, sq_abs]
        nlinarith
    have hle : g t ≤ g c := hanti ⟨le_rfl, hcd⟩ ht ht.1
    have hgc : g c = 0 := by simp [g, heq]
    rw [hgc] at hle
    have hsq0 : (x₂ t - x₁ t) ^ 2 ≤ 0 := by
      by_contra hpos; push Not at hpos
      have : 0 < g t := mul_pos (Real.exp_pos _) hpos
      linarith
    have : x₂ t - x₁ t = 0 := by nlinarith
    linarith
  -- Step 2: deduce `x₁ t ≤ x₂ t` for all `t ∈ [a, b]`.
  have hord : ∀ t ∈ Set.Icc a b, x₁ t ≤ x₂ t := by
    intro t ht
    by_contra hlt; push Not at hlt
    let Sset : Set ℝ := {s ∈ Set.Icc a t | x₁ s ≤ x₂ s}
    have hSne : Sset.Nonempty := ⟨a, ⟨le_rfl, ht.1⟩, hinit⟩
    have hSbdd : BddAbove Sset := ⟨t, fun _ hs => hs.1.2⟩
    let s₀ := sSup Sset
    have hs₀_mem : s₀ ∈ Set.Icc a t := ⟨le_csSup hSbdd hSne.some_mem |>.trans' le_rfl |> fun _ =>
        le_csSup hSbdd ⟨⟨le_rfl, ht.1⟩, hinit⟩, csSup_le hSne (fun _ hs => hs.1.2)⟩
    have hcont : ContinuousOn (fun r => x₂ r - x₁ r) (Set.Icc a b) := fun r hr =>
      ((h2 r hr).sub (h1 r hr)).continuousAt.continuousWithinAt
    have hs₀_ge : 0 ≤ x₂ s₀ - x₁ s₀ := by
      by_contra hneg; push Not at hneg
      have hcont_at : ContinuousAt (fun r => x₂ r - x₁ r) s₀ :=
        ((h2 s₀ ⟨hs₀_mem.1, le_trans hs₀_mem.2 ht.2⟩).sub
          (h1 s₀ ⟨hs₀_mem.1, le_trans hs₀_mem.2 ht.2⟩)).continuousAt
      have hev : ∀ᶠ r in nhds s₀, x₂ r - x₁ r < 0 := hcont_at.eventually (isOpen_Iio.mem_nhds hneg)
      rcases Metric.eventually_nhds_iff.1 hev with ⟨δ, hδ, hball⟩
      have hex : ∃ r ∈ Sset, s₀ - δ < r := exists_lt_of_lt_csSup hSne (by linarith)
      rcases hex with ⟨r, hrS, hrgt⟩
      have hrle : r ≤ s₀ := le_csSup hSbdd hrS
      have hdist : dist r s₀ < δ := by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
      have hrlt := hball hdist
      have : 0 ≤ x₂ r - x₁ r := sub_nonneg.2 hrS.2
      linarith
    have hs₀_eq : x₁ s₀ = x₂ s₀ := by
      by_contra hne
      have hpos : 0 < x₂ s₀ - x₁ s₀ := lt_of_le_of_ne hs₀_ge (fun h => hne (by linarith))
      have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_mem.2 (fun h => by rw [h] at hs₀_ge; linarith)
      have hcont_at : ContinuousAt (fun r => x₂ r - x₁ r) s₀ :=
        ((h2 s₀ ⟨hs₀_mem.1, le_trans hs₀_mem.2 ht.2⟩).sub
          (h1 s₀ ⟨hs₀_mem.1, le_trans hs₀_mem.2 ht.2⟩)).continuousAt
      have hev : ∀ᶠ r in nhds s₀, 0 < x₂ r - x₁ r := hcont_at.eventually (isOpen_Ioi.mem_nhds hpos)
      rcases Metric.eventually_nhds_iff.1 hev with ⟨δ, hδ, hball⟩
      let r : ℝ := s₀ + min (δ / 2) ((t - s₀) / 2)
      have hr_gt : s₀ < r := by
        have : 0 < min (δ / 2) ((t - s₀) / 2) := lt_min (by linarith) (by linarith)
        dsimp [r]; linarith
      have hr_le_t : r ≤ t := by
        dsimp [r]
        have : min (δ / 2) ((t - s₀) / 2) ≤ (t - s₀) / 2 := min_le_right _ _
        linarith
      have hdist : dist r s₀ < δ := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        have : min (δ / 2) ((t - s₀) / 2) ≤ δ / 2 := min_le_left _ _
        dsimp [r]; linarith
      have hr_pos : 0 < x₂ r - x₁ r := hball hdist
      have hrS : r ∈ Sset := ⟨⟨le_trans hs₀_mem.1 (le_of_lt hr_gt), hr_le_t⟩, by linarith⟩
      have := le_csSup hSbdd hrS
      linarith
    have := huniq_fwd s₀ t hs₀_mem.1 hs₀_mem.2 ht.2 hs₀_eq t ⟨hs₀_mem.2, le_rfl⟩
    linarith
  -- Step 3: `d/dt (exp(9*(t - a)) * (x₂ t - x₁ t)) ≥ 0` since `x₁ ≤ x₂`!
  let f : ℝ → ℝ := fun s => Real.exp (9 * (s - a)) * (x₂ s - x₁ s)
  have hdf : ∀ s ∈ Set.Icc a b, HasDerivAt f
      (Real.exp (9 * (s - a)) * ((21 / 2) * (sat (x₂ s) - sat (x₁ s)))) s := by
    intro s hs
    have hxs : HasDerivAt (fun r => x₂ r - x₁ r) (rhs (x₂ s) s - rhs (x₁ s) s) s :=
      (h2 s hs).fun_sub (h1 s hs)
    have hexp : HasDerivAt (fun r => Real.exp (9 * (r - a))) (Real.exp (9 * (s - a)) * 9) s := by
      have hl : HasDerivAt (fun r => 9 * (r - a)) 9 s := by
        simpa using ((hasDerivAt_id s).sub_const a).const_mul (9 : ℝ)
      exact hl.exp
    exact hasDerivAt_eq (hexp.fun_mul hxs) (by unfold rhs; ring)
  have hmono : MonotoneOn f (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · intro s hs; exact (hdf s hs).continuousAt.continuousWithinAt
    · intro s hs; exact (hdf s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hdf s (interior_subset hs)).deriv]
      exact mul_nonneg (le_of_lt (Real.exp_pos _))
        (mul_nonneg (by norm_num) (sub_nonneg.2 (sat_mono (hord s (interior_subset hs)))))
  intro t ht
  have hle := hmono ⟨le_rfl, hab⟩ ht ht.1
  simp only [f, sub_self, mul_zero, Real.exp_zero, one_mul] at hle
  have := mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos (-9 * (t - a))))
  calc Real.exp (-9 * (t - a)) * (x₂ a - x₁ a)
      ≤ Real.exp (-9 * (t - a)) * (Real.exp (9 * (t - a)) * (x₂ t - x₁ t)) := this
    _ = x₂ t - x₁ t := by
        rw [← mul_assoc, ← Real.exp_add]
        have : -9 * (t - a) + 9 * (t - a) = 0 := by ring
        rw [this, Real.exp_zero, one_mul]

private lemma ode_strict_order {x₁ x₂ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h1 : IsSolOn x₁ a b) (h2 : IsSolOn x₂ a b) (hinit : x₁ a < x₂ a) :
    ∀ t ∈ Set.Icc a b, x₁ t < x₂ t := by
  intro t ht
  have h := ode_gronwall_lower hab h1 h2 (le_of_lt hinit) t ht
  have hpos : 0 < Real.exp (-9 * (t - a)) * (x₂ a - x₁ a) :=
    mul_pos (Real.exp_pos _) (sub_pos.2 hinit)
  linarith

private lemma ode_order {x₁ x₂ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h1 : IsSolOn x₁ a b) (h2 : IsSolOn x₂ a b) (hinit : x₁ a ≤ x₂ a) :
    ∀ t ∈ Set.Icc a b, x₁ t ≤ x₂ t := by
  intro t ht
  have h := ode_gronwall_lower hab h1 h2 hinit t ht
  have hnn : 0 ≤ Real.exp (-9 * (t - a)) * (x₂ a - x₁ a) :=
    mul_nonneg (le_of_lt (Real.exp_pos _)) (sub_nonneg.2 hinit)
  linarith

private lemma ode_gronwall_upper {x₁ x₂ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h1 : IsSolOn x₁ a b) (h2 : IsSolOn x₂ a b) (hinit : x₁ a ≤ x₂ a) :
    ∀ t ∈ Set.Icc a b, x₂ t - x₁ t ≤ Real.exp ((3 / 2) * (t - a)) * (x₂ a - x₁ a) := by
  have hord := ode_order hab h1 h2 hinit
  let f : ℝ → ℝ := fun s => Real.exp (-(3 / 2) * (s - a)) * (x₂ s - x₁ s)
  have hdf : ∀ s ∈ Set.Icc a b, HasDerivAt f
      (Real.exp (-(3 / 2) * (s - a)) * ((21 / 2) * ((sat (x₂ s) - sat (x₁ s)) - (x₂ s - x₁ s)))) s := by
    intro s hs
    have hxs := (h2 s hs).fun_sub (h1 s hs)
    have hexp : HasDerivAt (fun r => Real.exp (-(3 / 2) * (r - a)))
        (Real.exp (-(3 / 2) * (s - a)) * (-(3 / 2))) s := by
      have hl : HasDerivAt (fun r => -(3 / 2) * (r - a)) (-(3 / 2)) s := by
        simpa using ((hasDerivAt_id s).sub_const a).const_mul (-(3 / 2) : ℝ)
      exact hl.exp
    exact hasDerivAt_eq (hexp.fun_mul hxs) (by unfold rhs; ring)
  have hanti : AntitoneOn f (Set.Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · intro s hs; exact (hdf s hs).continuousAt.continuousWithinAt
    · intro s hs; exact (hdf s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hdf s (interior_subset hs)).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
      have := sat_sub_le (hord s (interior_subset hs))
      linarith
  intro t ht
  have hle := hanti ⟨le_rfl, hab⟩ ht ht.1
  simp only [f, sub_self, mul_zero, Real.exp_zero, one_mul] at hle
  have := mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos ((3 / 2) * (t - a))))
  calc x₂ t - x₁ t
      = Real.exp ((3 / 2) * (t - a)) * (Real.exp (-(3 / 2) * (t - a)) * (x₂ t - x₁ t)) := by
          rw [← mul_assoc, ← Real.exp_add]
          have : (3 / 2) * (t - a) + -(3 / 2) * (t - a) = 0 := by ring
          rw [this, Real.exp_zero, one_mul]
    _ ≤ Real.exp ((3 / 2) * (t - a)) * (x₂ a - x₁ a) := this

private lemma ode_gronwall_ext_le {x₁ x₂ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h1 : IsSolOn x₁ a b) (h2 : IsSolOn x₂ a b)
    (hext : ∀ s ∈ Set.Icc a b, sat (x₂ s) = sat (x₁ s)) :
    x₂ b - x₁ b = Real.exp (-9 * (b - a)) * (x₂ a - x₁ a) := by
  let f : ℝ → ℝ := fun s => Real.exp (9 * (s - a)) * (x₂ s - x₁ s)
  have hdf : ∀ s ∈ Set.Icc a b, HasDerivAt f 0 s := by
    intro s hs
    have hxs := (h2 s hs).fun_sub (h1 s hs)
    have hexp : HasDerivAt (fun r => Real.exp (9 * (r - a))) (Real.exp (9 * (s - a)) * 9) s := by
      have hl : HasDerivAt (fun r => 9 * (r - a)) 9 s := by
        simpa using ((hasDerivAt_id s).sub_const a).const_mul (9 : ℝ)
      exact hl.exp
    exact hasDerivAt_eq (hexp.fun_mul hxs) (by unfold rhs; rw [hext s hs]; ring)
  have hconst : f b = f a := by
    have hmono : MonotoneOn f (Set.Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun s hs => (hdf s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hdf s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hdf s (interior_subset hs)).deriv])
    have hanti : AntitoneOn f (Set.Icc a b) := antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun s hs => (hdf s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hdf s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hdf s (interior_subset hs)).deriv])
    exact le_antisymm (hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab) (hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
  simp only [f, sub_self, mul_zero, Real.exp_zero, one_mul] at hconst
  calc x₂ b - x₁ b
      = Real.exp (-9 * (b - a)) * (Real.exp (9 * (b - a)) * (x₂ b - x₁ b)) := by
          rw [← mul_assoc, ← Real.exp_add]
          have : -9 * (b - a) + 9 * (b - a) = 0 := by ring
          rw [this, Real.exp_zero, one_mul]
    _ = Real.exp (-9 * (b - a)) * (x₂ a - x₁ a) := by rw [hconst]

private lemma ode_gronwall_mid_eq {x₁ x₂ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h1 : IsSolOn x₁ a b) (h2 : IsSolOn x₂ a b)
    (hmid : ∀ s ∈ Set.Icc a b, sat (x₂ s) - sat (x₁ s) = x₂ s - x₁ s) :
    x₂ b - x₁ b = Real.exp ((3 / 2) * (b - a)) * (x₂ a - x₁ a) := by
  let f : ℝ → ℝ := fun s => Real.exp (-(3 / 2) * (s - a)) * (x₂ s - x₁ s)
  have hdf : ∀ s ∈ Set.Icc a b, HasDerivAt f 0 s := by
    intro s hs
    have hxs := (h2 s hs).fun_sub (h1 s hs)
    have hexp : HasDerivAt (fun r => Real.exp (-(3 / 2) * (r - a)))
        (Real.exp (-(3 / 2) * (s - a)) * (-(3 / 2))) s := by
      have hl : HasDerivAt (fun r => -(3 / 2) * (r - a)) (-(3 / 2)) s := by
        simpa using ((hasDerivAt_id s).sub_const a).const_mul (-(3 / 2) : ℝ)
      exact hl.exp
    exact hasDerivAt_eq (hexp.fun_mul hxs) (by
      unfold rhs
      have hm := hmid s hs
      have hsub : -9 * x₂ s + 21 / 2 * sat (x₂ s) + mu0 * Real.sin s -
          (-9 * x₁ s + 21 / 2 * sat (x₁ s) + mu0 * Real.sin s) = (3 / 2) * (x₂ s - x₁ s) := by linarith
      rw [hsub]; ring)
  have hconst : f b = f a := by
    have hmono : MonotoneOn f (Set.Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun s hs => (hdf s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hdf s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hdf s (interior_subset hs)).deriv])
    have hanti : AntitoneOn f (Set.Icc a b) := antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun s hs => (hdf s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hdf s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hdf s (interior_subset hs)).deriv])
    exact le_antisymm (hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab) (hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
  simp only [f, sub_self, mul_zero, Real.exp_zero, one_mul] at hconst
  calc x₂ b - x₁ b
      = Real.exp ((3 / 2) * (b - a)) * (Real.exp (-(3 / 2) * (b - a)) * (x₂ b - x₁ b)) := by
          rw [← mul_assoc, ← Real.exp_add]
          have : (3 / 2) * (b - a) + -(3 / 2) * (b - a) = 0 := by ring
          rw [this, Real.exp_zero, one_mul]
    _ = Real.exp ((3 / 2) * (b - a)) * (x₂ a - x₁ a) := by rw [hconst]

/-- Uniqueness of solutions on `[a, b]`. -/
private lemma ode_unique {x₁ x₂ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h1 : IsSolOn x₁ a b) (h2 : IsSolOn x₂ a b) (heq : x₁ a = x₂ a) :
    ∀ t ∈ Set.Icc a b, x₁ t = x₂ t := fun t ht =>
  le_antisymm (ode_order hab h1 h2 (le_of_eq heq) t ht)
    (ode_order hab h2 h1 (le_of_eq heq.symm) t ht)

/-- Half-period reflection preserves `IsPeriodicSol` and `limitCycleInits`. -/
private lemma reflection_isPeriodicSol {x : ℝ → ℝ} (hx : IsPeriodicSol (-9) (3 / 2) mu0 x) :
    IsPeriodicSol (-9) (3 / 2) mu0 (fun t => -x (t + Real.pi)) := by
  constructor
  · intro t
    have hd := (hx.1 (t + Real.pi)).comp t ((hasDerivAt_id t).add_const Real.pi)
    exact hasDerivAt_eq hd.fun_neg (by rw [sat_neg, Real.sin_add_pi]; ring)
  · intro t
    dsimp only
    have hp := hx.2 (t + Real.pi)
    have : t + 2 * Real.pi + Real.pi = (t + Real.pi) + 2 * Real.pi := by ring
    rw [this, hp]

private lemma reflection_limitCycleInit {p : ℝ} {x : ℝ → ℝ}
    (hx : IsPeriodicSol (-9) (3 / 2) mu0 x) (hxp : x 0 = p)
    (hiso : p ∈ limitCycleInits (-9) (3 / 2) mu0) :
    -x Real.pi ∈ limitCycleInits (-9) (3 / 2) mu0 := by
  have hS : IsPeriodicSol (-9) (3 / 2) mu0 (fun t => -x (t + Real.pi)) := reflection_isPeriodicSol hx
  have hS_in : -x Real.pi ∈ periodicInits (-9) (3 / 2) mu0 :=
    ⟨fun t => -x (t + Real.pi), hS, by simp⟩
  rcases hiso with ⟨_, ε, hε, hball⟩
  refine ⟨hS_in, ε * Real.exp (-(3 / 2) * Real.pi), mul_pos hε (Real.exp_pos _), ?_⟩
  intro q hq hqdist
  rcases hq with ⟨y, hy, hyq⟩
  have hSy : IsPeriodicSol (-9) (3 / 2) mu0 (fun t => -y (t + Real.pi)) := reflection_isPeriodicSol hy
  have hSy_in : -y Real.pi ∈ periodicInits (-9) (3 / 2) mu0 := ⟨_, hSy, by simp⟩
  -- Bound `|-y pi - p| = |y pi - x pi| ≤ exp((3/2)*pi) * |y 0 - (-x pi)|`!
  have hsol_y : IsSolOn y 0 Real.pi := fun t _ => hasDerivAt_eq (hy.1 t) (by unfold rhs; ring)
  have hsol_Sx : IsSolOn (fun t => -x (t + Real.pi)) 0 Real.pi := fun t _ => hasDerivAt_eq (hS.1 t) (by unfold rhs; ring)
  have hdiff_pi : |y Real.pi - (-x (Real.pi + Real.pi))| ≤
      Real.exp ((3 / 2) * Real.pi) * |y 0 - (-x (0 + Real.pi))| := by
    have hpi : (0 : ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
    rcases le_total (y 0) (-x (0 + Real.pi)) with hle | hle
    · have h1 := ode_gronwall_upper hpi hsol_y hsol_Sx hle Real.pi ⟨hpi, le_rfl⟩
      have h2 := ode_order hpi hsol_y hsol_Sx hle Real.pi ⟨hpi, le_rfl⟩
      rw [abs_sub_comm (y Real.pi), abs_of_nonneg (sub_nonneg.2 h2),
        abs_sub_comm (y 0), abs_of_nonneg (sub_nonneg.2 hle)]
      simpa using h1
    · have h1 := ode_gronwall_upper hpi hsol_Sx hsol_y hle Real.pi ⟨hpi, le_rfl⟩
      have h2 := ode_order hpi hsol_Sx hsol_y hle Real.pi ⟨hpi, le_rfl⟩
      rw [abs_of_nonneg (sub_nonneg.2 h2), abs_of_nonneg (sub_nonneg.2 hle)]
      simpa using h1
  have hx2pi : x (Real.pi + Real.pi) = p := by
    have : Real.pi + Real.pi = 0 + 2 * Real.pi := by ring
    rw [this, hx.2 0, hxp]
  rw [hx2pi, zero_add] at hdiff_pi
  have hdist_p : |-y Real.pi - p| < ε := by
    have heq : |-y Real.pi - p| = |y Real.pi - -p| := by
      rw [show -y Real.pi - p = -(y Real.pi - -p) by ring, abs_neg]
    rw [heq]
    calc |y Real.pi - -p|
        ≤ Real.exp ((3 / 2) * Real.pi) * |y 0 - -x Real.pi| := hdiff_pi
      _ < Real.exp ((3 / 2) * Real.pi) * (ε * Real.exp (-(3 / 2) * Real.pi)) := by
          rw [hyq]; exact mul_lt_mul_of_pos_left hqdist (Real.exp_pos _)
      _ = ε := by
          rw [mul_left_comm, ← Real.exp_add]
          have : (3 / 2) * Real.pi + -(3 / 2) * Real.pi = 0 := by ring
          rw [this, Real.exp_zero, mul_one]
  have hSy_eq_p : -y Real.pi = p := hball (-y Real.pi) hSy_in hdist_p
  -- Now `-y (t + pi)` and `x t` agree at `t = 0`, so by uniqueness on `[0, pi]` they agree at `t = pi`!
  have hsol_Sy : IsSolOn (fun t => -y (t + Real.pi)) 0 Real.pi := fun t _ => hasDerivAt_eq (hSy.1 t) (by unfold rhs; ring)
  have hsol_x : IsSolOn x 0 Real.pi := fun t _ => hasDerivAt_eq (hx.1 t) (by unfold rhs; ring)
  have hpi_eq := ode_unique (le_of_lt Real.pi_pos) hsol_Sy hsol_x
    (by simp [hSy_eq_p, hxp]) Real.pi ⟨le_of_lt Real.pi_pos, le_rfl⟩
  have hy2pi : y (Real.pi + Real.pi) = q := by
    have : Real.pi + Real.pi = 0 + 2 * Real.pi := by ring
    rw [this, hy.2 0, hyq]
  rw [hy2pi] at hpi_eq
  linarith

/-! ### Section 3: Affine flows, barrier monotonicity, gluing, and continuous families -/

private inductive Zone where
  | neg | mid | pos

private noncomputable def A0 : ℝ := (-6 : ℝ) / 13 * mu0
private noncomputable def B0 : ℝ := (-4 : ℝ) / 13 * mu0
private noncomputable def A1 : ℝ := (9 : ℝ) / 82 * mu0
private noncomputable def B1 : ℝ := (-1 : ℝ) / 82 * mu0

private noncomputable def part (z : Zone) (t : ℝ) : ℝ :=
  match z with
  | .mid => A0 * Real.sin t + B0 * Real.cos t
  | .pos => (7 : ℝ) / 6 + A1 * Real.sin t + B1 * Real.cos t
  | .neg => -(7 : ℝ) / 6 + A1 * Real.sin t + B1 * Real.cos t

private noncomputable def lam (z : Zone) : ℝ :=
  match z with
  | .mid => 3 / 2
  | .pos => -9
  | .neg => -9

private noncomputable def phi (z : Zone) (t0 x0 t : ℝ) : ℝ :=
  part z t + Real.exp (lam z * (t - t0)) * (x0 - part z t0)

private lemma phi_self (z : Zone) (t0 x0 : ℝ) : phi z t0 x0 t0 = x0 := by
  simp [phi]

private lemma phi_flow (z : Zone) (t0 t1 x0 t : ℝ) :
    phi z t1 (phi z t0 x0 t1) t = phi z t0 x0 t := by
  simp only [phi, add_sub_cancel_left]
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

private lemma phi_mono_x0 (z : Zone) (t0 t : ℝ) {x0 y0 : ℝ} (h : x0 ≤ y0) :
    phi z t0 x0 t ≤ phi z t0 y0 t := by
  unfold phi
  have hexp : 0 ≤ Real.exp (lam z * (t - t0)) := le_of_lt (Real.exp_pos _)
  nlinarith

private lemma continuous_part (z : Zone) : Continuous (part z) := by
  cases z <;> unfold part <;> fun_prop

private lemma continuous_phi_all (z : Zone) :
    Continuous (fun q : ℝ × ℝ × ℝ => phi z q.1 q.2.1 q.2.2) := by
  unfold phi
  have hp1 : Continuous (fun q : ℝ × ℝ × ℝ => part z q.2.2) :=
    (continuous_part z).comp (continuous_snd.comp continuous_snd)
  have hp0 : Continuous (fun q : ℝ × ℝ × ℝ => part z q.1) :=
    (continuous_part z).comp continuous_fst
  have hexp : Continuous (fun q : ℝ × ℝ × ℝ => Real.exp (lam z * (q.2.2 - q.1))) :=
    Real.continuous_exp.comp (continuous_const.mul ((continuous_snd.comp continuous_snd).sub continuous_fst))
  exact hp1.add (hexp.mul ((continuous_fst.comp continuous_snd).sub hp0))

private lemma hasDerivAt_phi_mid (t0 x0 t : ℝ) :
    HasDerivAt (phi .mid t0 x0) ((3 / 2) * phi .mid t0 x0 t + mu0 * Real.sin t) t := by
  unfold phi part lam
  have h1 : HasDerivAt (fun s => A0 * Real.sin s + B0 * Real.cos s)
      (A0 * Real.cos t + B0 * (-Real.sin t)) t :=
    ((Real.hasDerivAt_sin t).const_mul A0).fun_add ((Real.hasDerivAt_cos t).const_mul B0)
  have h2 : HasDerivAt (fun s => Real.exp ((3 / 2 : ℝ) * (s - t0)) *
      (x0 - (A0 * Real.sin t0 + B0 * Real.cos t0)))
      ((Real.exp ((3 / 2 : ℝ) * (t - t0)) * (3 / 2)) *
        (x0 - (A0 * Real.sin t0 + B0 * Real.cos t0))) t := by
    have hl : HasDerivAt (fun s => (3 / 2 : ℝ) * (s - t0)) (3 / 2) t := by
      simpa using ((hasDerivAt_id t).sub_const t0).const_mul (3 / 2 : ℝ)
    exact hl.exp.mul_const _
  exact hasDerivAt_eq (h1.fun_add h2) (by unfold A0 B0; ring)

private lemma hasDerivAt_phi_pos (t0 x0 t : ℝ) :
    HasDerivAt (phi .pos t0 x0) ((-9) * phi .pos t0 x0 t + 21 / 2 + mu0 * Real.sin t) t := by
  unfold phi part lam
  have h1 : HasDerivAt (fun s => (7 : ℝ) / 6 + A1 * Real.sin s + B1 * Real.cos s)
      (A1 * Real.cos t + B1 * (-Real.sin t)) t := by
    have h0 := (hasDerivAt_const t ((7 : ℝ) / 6)).fun_add ((Real.hasDerivAt_sin t).const_mul A1)
    exact hasDerivAt_eq (h0.fun_add ((Real.hasDerivAt_cos t).const_mul B1)) (by ring)
  have h2 : HasDerivAt (fun s => Real.exp ((-9 : ℝ) * (s - t0)) *
      (x0 - ((7 : ℝ) / 6 + A1 * Real.sin t0 + B1 * Real.cos t0)))
      ((Real.exp ((-9 : ℝ) * (t - t0)) * (-9)) *
        (x0 - ((7 : ℝ) / 6 + A1 * Real.sin t0 + B1 * Real.cos t0))) t := by
    have hl : HasDerivAt (fun s => (-9 : ℝ) * (s - t0)) (-9) t := by
      simpa using ((hasDerivAt_id t).sub_const t0).const_mul (-9 : ℝ)
    exact hl.exp.mul_const _
  exact hasDerivAt_eq (h1.fun_add h2) (by unfold A1 B1; ring)

private lemma hasDerivAt_phi_neg (t0 x0 t : ℝ) :
    HasDerivAt (phi .neg t0 x0) ((-9) * phi .neg t0 x0 t - 21 / 2 + mu0 * Real.sin t) t := by
  unfold phi part lam
  have h1 : HasDerivAt (fun s => -(7 : ℝ) / 6 + A1 * Real.sin s + B1 * Real.cos s)
      (A1 * Real.cos t + B1 * (-Real.sin t)) t := by
    have h0 := (hasDerivAt_const t (-(7 : ℝ) / 6)).fun_add ((Real.hasDerivAt_sin t).const_mul A1)
    exact hasDerivAt_eq (h0.fun_add ((Real.hasDerivAt_cos t).const_mul B1)) (by ring)
  have h2 : HasDerivAt (fun s => Real.exp ((-9 : ℝ) * (s - t0)) *
      (x0 - (-(7 : ℝ) / 6 + A1 * Real.sin t0 + B1 * Real.cos t0)))
      ((Real.exp ((-9 : ℝ) * (t - t0)) * (-9)) *
        (x0 - (-(7 : ℝ) / 6 + A1 * Real.sin t0 + B1 * Real.cos t0))) t := by
    have hl : HasDerivAt (fun s => (-9 : ℝ) * (s - t0)) (-9) t := by
      simpa using ((hasDerivAt_id t).sub_const t0).const_mul (-9 : ℝ)
    exact hl.exp.mul_const _
  exact hasDerivAt_eq (h1.fun_add h2) (by unfold A1 B1; ring)

/-- Exact critical angle `alpha = arcsin (3 / (2 * mu0)) ∈ (0, pi / 2)` where `mu0 * sin t = 3 / 2`. -/
private noncomputable def alpha : ℝ := Real.arcsin (3 / (2 * mu0))

private lemma thresh_bounds : (0 : ℝ) < 3 / (2 * mu0) ∧ 3 / (2 * mu0) < 1 := by
  unfold mu0; constructor <;> norm_num

private lemma alpha_pos : 0 < alpha := by
  unfold alpha
  exact Real.arcsin_pos.2 thresh_bounds.1

private lemma alpha_lt_pi_div_two : alpha < Real.pi / 2 := by
  unfold alpha
  exact Real.arcsin_lt_pi_div_two.2 thresh_bounds.2

private lemma sin_alpha : Real.sin alpha = 3 / (2 * mu0) := by
  unfold alpha
  exact Real.sin_arcsin (by linarith [thresh_bounds.1]) (le_of_lt thresh_bounds.2)

private lemma mu0_pos : (0 : ℝ) < mu0 := by unfold mu0; norm_num

private lemma sin_sub_neg_on_Ico {t : ℝ} (h0 : 0 ≤ t) (ht : t < alpha) :
    mu0 * Real.sin t - 3 / 2 < 0 := by
  have hlt : Real.sin t < Real.sin alpha :=
    Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [alpha_lt_pi_div_two]⟩
      ⟨by linarith [alpha_pos, Real.pi_pos], le_of_lt alpha_lt_pi_div_two⟩ ht
  rw [sin_alpha] at hlt
  have hmul := mul_lt_mul_of_pos_left hlt mu0_pos
  have hcancel : mu0 * (3 / (2 * mu0)) = 3 / 2 := by field_simp [ne_of_gt mu0_pos]
  linarith

private lemma sin_sub_nonpos_on_Icc {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ alpha) :
    mu0 * Real.sin t - 3 / 2 ≤ 0 := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [sin_alpha]; field_simp [ne_of_gt mu0_pos]; linarith
  · exact le_of_lt (sin_sub_neg_on_Ico h0 hlt)

private lemma sin_sub_pos_on_Ioo {t : ℝ} (h1 : alpha < t) (h2 : t < Real.pi - alpha) :
    0 < mu0 * Real.sin t - 3 / 2 := by
  have hgt : Real.sin alpha < Real.sin t := by
    by_cases hmid : t ≤ Real.pi / 2
    · exact Real.strictMonoOn_sin
        ⟨by linarith [alpha_pos, Real.pi_pos], le_of_lt alpha_lt_pi_div_two⟩
        ⟨by linarith [alpha_pos, Real.pi_pos], hmid⟩ h1
    · push Not at hmid
      rw [← Real.sin_pi_sub t]
      exact Real.strictMonoOn_sin
        ⟨by linarith [alpha_pos, Real.pi_pos], le_of_lt alpha_lt_pi_div_two⟩
        ⟨by linarith [alpha_pos, Real.pi_pos], by linarith⟩ (by linarith)
  rw [sin_alpha] at hgt
  have hmul := mul_lt_mul_of_pos_left hgt mu0_pos
  have hcancel : mu0 * (3 / (2 * mu0)) = 3 / 2 := by field_simp [ne_of_gt mu0_pos]
  linarith

private lemma sin_sub_nonneg_on_Icc {t : ℝ} (h1 : alpha ≤ t) (h2 : t ≤ Real.pi - alpha) :
    0 ≤ mu0 * Real.sin t - 3 / 2 := by
  rcases eq_or_lt_of_le h1 with rfl | h1'
  · rw [sin_alpha]; field_simp [ne_of_gt mu0_pos]; linarith
  · rcases eq_or_lt_of_le h2 with rfl | h2'
    · rw [Real.sin_pi_sub, sin_alpha]; field_simp [ne_of_gt mu0_pos]; linarith
    · exact le_of_lt (sin_sub_pos_on_Ioo h1' h2')

private lemma sin_sub_nonpos_after {t : ℝ} (h1 : Real.pi - alpha ≤ t) (h2 : t ≤ 2 * Real.pi) :
    mu0 * Real.sin t - 3 / 2 ≤ 0 := by
  by_cases hpi : t ≤ Real.pi
  · rw [← Real.sin_pi_sub t]
    exact sin_sub_nonpos_on_Icc (by linarith) (by linarith)
  · push Not at hpi
    have hsn : Real.sin t ≤ 0 := by
      have hsub : Real.sin t = -Real.sin (t - Real.pi) := by
        have : t = (t - Real.pi) + Real.pi := by ring
        conv_lhs => rw [this, Real.sin_add_pi]
      rw [hsub]
      have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ t - Real.pi) (by linarith)
      linarith
    have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt mu0_pos) hsn
    linarith

private lemma sin_add_pos_before {t : ℝ} (h0 : 0 ≤ t) (ht : t < Real.pi + alpha) :
    0 < 3 / 2 + mu0 * Real.sin t := by
  by_cases hpi : t ≤ Real.pi
  · have hsn : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi
    have := mul_nonneg (le_of_lt mu0_pos) hsn
    linarith
  · push Not at hpi
    have hsub : Real.sin t = -Real.sin (t - Real.pi) := by
      have : t = (t - Real.pi) + Real.pi := by ring
      conv_lhs => rw [this, Real.sin_add_pi]
    rw [hsub]
    have := sin_sub_neg_on_Ico (t := t - Real.pi) (by linarith) (by linarith)
    linarith

private lemma sin_add_nonneg_before {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ Real.pi + alpha) :
    0 ≤ 3 / 2 + mu0 * Real.sin t := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [add_comm Real.pi alpha, Real.sin_add_pi, sin_alpha]; field_simp [ne_of_gt mu0_pos]; linarith
  · exact le_of_lt (sin_add_pos_before h0 hlt)

private lemma sin_add_neg_on_Ioo {t : ℝ} (h1 : Real.pi + alpha < t) (h2 : t < 2 * Real.pi - alpha) :
    3 / 2 + mu0 * Real.sin t < 0 := by
  have hsub : Real.sin t = -Real.sin (t - Real.pi) := by
    have : t = (t - Real.pi) + Real.pi := by ring
    conv_lhs => rw [this, Real.sin_add_pi]
  rw [hsub]
  have := sin_sub_pos_on_Ioo (t := t - Real.pi) (by linarith) (by linarith)
  linarith

private lemma sin_add_nonpos_on_Icc {t : ℝ} (h1 : Real.pi + alpha ≤ t) (h2 : t ≤ 2 * Real.pi - alpha) :
    3 / 2 + mu0 * Real.sin t ≤ 0 := by
  have hsub : Real.sin t = -Real.sin (t - Real.pi) := by
    have : t = (t - Real.pi) + Real.pi := by ring
    conv_lhs => rw [this, Real.sin_add_pi]
  rw [hsub]
  have := sin_sub_nonneg_on_Icc (t := t - Real.pi) (by linarith) (by linarith)
  linarith

private lemma sin_add_nonneg_after {t : ℝ} (h1 : 2 * Real.pi - alpha ≤ t) (h2 : t ≤ 2 * Real.pi) :
    0 ≤ 3 / 2 + mu0 * Real.sin t := by
  have hsub : Real.sin t = -Real.sin (2 * Real.pi - t) := by
    have : t = 2 * Real.pi - (2 * Real.pi - t) := by ring
    conv_lhs => rw [this, Real.sin_two_pi_sub]
  rw [hsub]
  have := sin_sub_nonpos_on_Icc (t := 2 * Real.pi - t) (by linarith) (by linarith)
  linarith

/-- Weighted-barrier derivative identities for all 3 zones (independent of `x0`!). -/
private lemma hasDerivAt_w_mid_add (t0 x0 t : ℝ) :
    HasDerivAt (fun s => Real.exp (-(3 / 2) * s) * (phi .mid t0 x0 s + 1))
      (Real.exp (-(3 / 2) * t) * (mu0 * Real.sin t - 3 / 2)) t := by
  have hexp : HasDerivAt (fun s => Real.exp (-(3 / 2) * s))
      (Real.exp (-(3 / 2) * t) * (-(3 / 2))) t := by
    have hl : HasDerivAt (fun s => -(3 / 2 : ℝ) * s) (-(3 / 2)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(3 / 2 : ℝ))
    exact hl.exp
  have hphi := (hasDerivAt_phi_mid t0 x0 t).add_const 1
  exact hasDerivAt_eq (hexp.fun_mul hphi) (by ring)

private lemma hasDerivAt_w_mid_sub (t0 x0 t : ℝ) :
    HasDerivAt (fun s => Real.exp (-(3 / 2) * s) * (phi .mid t0 x0 s - 1))
      (Real.exp (-(3 / 2) * t) * (3 / 2 + mu0 * Real.sin t)) t := by
  have hexp : HasDerivAt (fun s => Real.exp (-(3 / 2) * s))
      (Real.exp (-(3 / 2) * t) * (-(3 / 2))) t := by
    have hl : HasDerivAt (fun s => -(3 / 2 : ℝ) * s) (-(3 / 2)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(3 / 2 : ℝ))
    exact hl.exp
  have hphi := (hasDerivAt_phi_mid t0 x0 t).sub_const 1
  exact hasDerivAt_eq (hexp.fun_mul hphi) (by ring)

private lemma hasDerivAt_w_neg_add (t0 x0 t : ℝ) :
    HasDerivAt (fun s => Real.exp (9 * s) * (phi .neg t0 x0 s + 1))
      (Real.exp (9 * t) * (mu0 * Real.sin t - 3 / 2)) t := by
  have hexp : HasDerivAt (fun s => Real.exp (9 * s)) (Real.exp (9 * t) * 9) t := by
    have hl : HasDerivAt (fun s => (9 : ℝ) * s) 9 t := by
      simpa using (hasDerivAt_id t).const_mul (9 : ℝ)
    exact hl.exp
  have hphi := (hasDerivAt_phi_neg t0 x0 t).add_const 1
  exact hasDerivAt_eq (hexp.fun_mul hphi) (by ring)

private lemma hasDerivAt_w_pos_sub (t0 x0 t : ℝ) :
    HasDerivAt (fun s => Real.exp (9 * s) * (phi .pos t0 x0 s - 1))
      (Real.exp (9 * t) * (3 / 2 + mu0 * Real.sin t)) t := by
  have hexp : HasDerivAt (fun s => Real.exp (9 * s)) (Real.exp (9 * t) * 9) t := by
    have hl : HasDerivAt (fun s => (9 : ℝ) * s) 9 t := by
      simpa using (hasDerivAt_id t).const_mul (9 : ℝ)
    exact hl.exp
  have hphi := (hasDerivAt_phi_pos t0 x0 t).sub_const 1
  exact hasDerivAt_eq (hexp.fun_mul hphi) (by ring)

/-- Strict monotonicity of the weighted barrier gives uniqueness and continuity of switching times! -/
private lemma strictAnti_w_mid_add {t0 x0 a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ alpha) :
    StrictAntiOn (fun s => Real.exp (-(3 / 2) * s) * (phi .mid t0 x0 s + 1)) (Set.Icc a b) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc a b)
  · intro s _; exact (hasDerivAt_w_mid_add t0 x0 s).continuousAt.continuousWithinAt
  · intro s hs
    rw [(hasDerivAt_w_mid_add t0 x0 s).deriv]
    have hmem : a < s ∧ s < b := by simpa [interior_Icc] using hs
    exact mul_neg_of_pos_of_neg (Real.exp_pos _)
      (sin_sub_neg_on_Ico (le_trans ha (le_of_lt hmem.1)) (lt_of_lt_of_le hmem.2 hb))

private lemma strictMono_w_neg_add {t0 x0 a b : ℝ} (ha : alpha ≤ a) (hb : b ≤ Real.pi - alpha) :
    StrictMonoOn (fun s => Real.exp (9 * s) * (phi .neg t0 x0 s + 1)) (Set.Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b)
  · intro s _; exact (hasDerivAt_w_neg_add t0 x0 s).continuousAt.continuousWithinAt
  · intro s hs
    rw [(hasDerivAt_w_neg_add t0 x0 s).deriv]
    have hmem : a < s ∧ s < b := by simpa [interior_Icc] using hs
    exact mul_pos (Real.exp_pos _) (sin_sub_pos_on_Ioo (lt_of_le_of_lt ha hmem.1) (lt_of_lt_of_le hmem.2 hb))

private lemma strictMono_w_mid_sub {t0 x0 a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ Real.pi + alpha) :
    StrictMonoOn (fun s => Real.exp (-(3 / 2) * s) * (phi .mid t0 x0 s - 1)) (Set.Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b)
  · intro s _; exact (hasDerivAt_w_mid_sub t0 x0 s).continuousAt.continuousWithinAt
  · intro s hs
    rw [(hasDerivAt_w_mid_sub t0 x0 s).deriv]
    have hmem : a < s ∧ s < b := by simpa [interior_Icc] using hs
    exact mul_pos (Real.exp_pos _) (sin_add_pos_before (le_trans ha (le_of_lt hmem.1)) (lt_of_lt_of_le hmem.2 hb))

private lemma strictAnti_w_pos_sub {t0 x0 a b : ℝ} (ha : Real.pi + alpha ≤ a) (hb : b ≤ 2 * Real.pi - alpha) :
    StrictAntiOn (fun s => Real.exp (9 * s) * (phi .pos t0 x0 s - 1)) (Set.Icc a b) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc a b)
  · intro s _; exact (hasDerivAt_w_pos_sub t0 x0 s).continuousAt.continuousWithinAt
  · intro s hs
    rw [(hasDerivAt_w_pos_sub t0 x0 s).deriv]
    have hmem : a < s ∧ s < b := by simpa [interior_Icc] using hs
    exact mul_neg_of_pos_of_neg (Real.exp_pos _)
      (sin_add_neg_on_Ioo (lt_of_le_of_lt ha hmem.1) (lt_of_lt_of_le hmem.2 hb))

/-- Non-strict zone-staying lemmas (one line each from the weighted barrier derivative signs!). -/
private lemma phi_mid_ge_neg_one_of_Icc_le_alpha {t0 x0 a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ alpha) (hfb : -1 ≤ phi .mid t0 x0 b) :
    ∀ t ∈ Set.Icc a b, -1 ≤ phi .mid t0 x0 t := by
  intro t ht
  have hanti : AntitoneOn (fun s => Real.exp (-(3 / 2) * s) * (phi .mid t0 x0 s + 1)) (Set.Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun s _ => (hasDerivAt_w_mid_add t0 x0 s).continuousAt.continuousWithinAt)
      (fun s _ => (hasDerivAt_w_mid_add t0 x0 s).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hasDerivAt_w_mid_add t0 x0 s).deriv]
        have hs' := interior_subset hs
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
          (sin_sub_nonpos_on_Icc (le_trans ha hs'.1) (le_trans hs'.2 hb)))
  have hle := hanti ht ⟨le_trans ht.1 ht.2, le_rfl⟩ ht.2
  have hnn : 0 ≤ Real.exp (-(3 / 2) * b) * (phi .mid t0 x0 b + 1) :=
    mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith)
  have hpos : 0 ≤ Real.exp (-(3 / 2) * t) * (phi .mid t0 x0 t + 1) := le_trans hnn hle
  have h1 : 0 ≤ phi .mid t0 x0 t + 1 := nonneg_of_mul_nonneg_right hpos (Real.exp_pos _)
  linarith

private lemma phi_mid_ge_neg_one_of_Icc_mid {t0 x0 a b : ℝ}
    (ha : alpha ≤ a) (hb : b ≤ Real.pi - alpha) (hfa : -1 ≤ phi .mid t0 x0 a) :
    ∀ t ∈ Set.Icc a b, -1 ≤ phi .mid t0 x0 t := by
  intro t ht
  have hmono : MonotoneOn (fun s => Real.exp (-(3 / 2) * s) * (phi .mid t0 x0 s + 1)) (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun s _ => (hasDerivAt_w_mid_add t0 x0 s).continuousAt.continuousWithinAt)
      (fun s _ => (hasDerivAt_w_mid_add t0 x0 s).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hasDerivAt_w_mid_add t0 x0 s).deriv]
        have hs' := interior_subset hs
        exact mul_nonneg (le_of_lt (Real.exp_pos _))
          (sin_sub_nonneg_on_Icc (le_trans ha hs'.1) (le_trans hs'.2 hb)))
  have hle := hmono ⟨le_rfl, le_trans ht.1 ht.2⟩ ht ht.1
  have hnn : 0 ≤ Real.exp (-(3 / 2) * a) * (phi .mid t0 x0 a + 1) :=
    mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith)
  have h1 : 0 ≤ phi .mid t0 x0 t + 1 := nonneg_of_mul_nonneg_right (le_trans hnn hle) (Real.exp_pos _)
  linarith

private lemma phi_mid_ge_neg_one_of_Icc_after {t0 x0 a b : ℝ}
    (ha : Real.pi - alpha ≤ a) (hb : b ≤ 2 * Real.pi) (hfb : -1 ≤ phi .mid t0 x0 b) :
    ∀ t ∈ Set.Icc a b, -1 ≤ phi .mid t0 x0 t := by
  intro t ht
  have hanti : AntitoneOn (fun s => Real.exp (-(3 / 2) * s) * (phi .mid t0 x0 s + 1)) (Set.Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun s _ => (hasDerivAt_w_mid_add t0 x0 s).continuousAt.continuousWithinAt)
      (fun s _ => (hasDerivAt_w_mid_add t0 x0 s).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hasDerivAt_w_mid_add t0 x0 s).deriv]
        have hs' := interior_subset hs
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
          (sin_sub_nonpos_after (le_trans ha hs'.1) (le_trans hs'.2 hb)))
  have hle := hanti ht ⟨le_trans ht.1 ht.2, le_rfl⟩ ht.2
  have hnn : 0 ≤ Real.exp (-(3 / 2) * b) * (phi .mid t0 x0 b + 1) :=
    mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith)
  have h1 : 0 ≤ phi .mid t0 x0 t + 1 := nonneg_of_mul_nonneg_right (le_trans hnn hle) (Real.exp_pos _)
  linarith

private lemma phi_mid_le_one_of_Icc_before {t0 x0 a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ Real.pi + alpha) (hfb : phi .mid t0 x0 b ≤ 1) :
    ∀ t ∈ Set.Icc a b, phi .mid t0 x0 t ≤ 1 := by
  intro t ht
  have hmono : MonotoneOn (fun s => Real.exp (-(3 / 2) * s) * (phi .mid t0 x0 s - 1)) (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun s _ => (hasDerivAt_w_mid_sub t0 x0 s).continuousAt.continuousWithinAt)
      (fun s _ => (hasDerivAt_w_mid_sub t0 x0 s).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hasDerivAt_w_mid_sub t0 x0 s).deriv]
        have hs' := interior_subset hs
        exact mul_nonneg (le_of_lt (Real.exp_pos _))
          (sin_add_nonneg_before (le_trans ha hs'.1) (le_trans hs'.2 hb)))
  have hle := hmono ht ⟨le_trans ht.1 ht.2, le_rfl⟩ ht.2
  have hnp : Real.exp (-(3 / 2) * b) * (phi .mid t0 x0 b - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith)
  have h1 : phi .mid t0 x0 t - 1 ≤ 0 := nonpos_of_mul_nonpos_right (le_trans hle hnp) (Real.exp_pos _)
  linarith

private lemma phi_mid_le_one_of_Icc_tail {t0 x0 a b : ℝ}
    (ha : Real.pi + alpha ≤ a) (hmid_a : a ≤ 2 * Real.pi - alpha)
    (hmid_b : 2 * Real.pi - alpha ≤ b) (hb : b ≤ 2 * Real.pi)
    (hfa : phi .mid t0 x0 a ≤ 1) (hfb : phi .mid t0 x0 b ≤ 1) :
    ∀ t ∈ Set.Icc a b, phi .mid t0 x0 t ≤ 1 := by
  intro t ht
  by_cases hle : t ≤ 2 * Real.pi - alpha
  · have hanti : AntitoneOn (fun s => Real.exp (-(3 / 2) * s) * (phi .mid t0 x0 s - 1))
        (Set.Icc a (2 * Real.pi - alpha)) :=
      antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun s _ => (hasDerivAt_w_mid_sub t0 x0 s).continuousAt.continuousWithinAt)
        (fun s _ => (hasDerivAt_w_mid_sub t0 x0 s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hasDerivAt_w_mid_sub t0 x0 s).deriv]
          have hs' := interior_subset hs
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
            (sin_add_nonpos_on_Icc (le_trans ha hs'.1) hs'.2))
    have h1 := hanti ⟨le_rfl, hmid_a⟩ ⟨ht.1, hle⟩ ht.1
    have hnp : Real.exp (-(3 / 2) * a) * (phi .mid t0 x0 a - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith)
    have h2 : phi .mid t0 x0 t - 1 ≤ 0 := nonpos_of_mul_nonpos_right (le_trans h1 hnp) (Real.exp_pos _)
    linarith
  · push Not at hle
    have hmono : MonotoneOn (fun s => Real.exp (-(3 / 2) * s) * (phi .mid t0 x0 s - 1))
        (Set.Icc (2 * Real.pi - alpha) b) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun s _ => (hasDerivAt_w_mid_sub t0 x0 s).continuousAt.continuousWithinAt)
        (fun s _ => (hasDerivAt_w_mid_sub t0 x0 s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hasDerivAt_w_mid_sub t0 x0 s).deriv]
          have hs' := interior_subset hs
          exact mul_nonneg (le_of_lt (Real.exp_pos _))
            (sin_add_nonneg_after hs'.1 (le_trans hs'.2 hb)))
    have h1 := hmono ⟨le_of_lt hle, ht.2⟩ ⟨hmid_b, le_rfl⟩ ht.2
    have hnp : Real.exp (-(3 / 2) * b) * (phi .mid t0 x0 b - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith)
    have h2 : phi .mid t0 x0 t - 1 ≤ 0 := nonpos_of_mul_nonpos_right (le_trans h1 hnp) (Real.exp_pos _)
    linarith

private lemma phi_neg_le_neg_one_of_Icc {t0 x0 a b : ℝ}
    (ha : 0 ≤ a) (hma : a ≤ alpha) (hmb : alpha ≤ b) (hb : b ≤ Real.pi - alpha)
    (hfa : phi .neg t0 x0 a ≤ -1) (hfb : phi .neg t0 x0 b ≤ -1) :
    ∀ t ∈ Set.Icc a b, phi .neg t0 x0 t ≤ -1 := by
  intro t ht
  by_cases hle : t ≤ alpha
  · have hanti : AntitoneOn (fun s => Real.exp (9 * s) * (phi .neg t0 x0 s + 1)) (Set.Icc a alpha) :=
      antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun s _ => (hasDerivAt_w_neg_add t0 x0 s).continuousAt.continuousWithinAt)
        (fun s _ => (hasDerivAt_w_neg_add t0 x0 s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hasDerivAt_w_neg_add t0 x0 s).deriv]
          have hs' := interior_subset hs
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
            (sin_sub_nonpos_on_Icc (le_trans ha hs'.1) hs'.2))
    have h1 := hanti ⟨le_rfl, hma⟩ ⟨ht.1, hle⟩ ht.1
    have hnp : Real.exp (9 * a) * (phi .neg t0 x0 a + 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith)
    have h2 : phi .neg t0 x0 t + 1 ≤ 0 := nonpos_of_mul_nonpos_right (le_trans h1 hnp) (Real.exp_pos _)
    linarith
  · push Not at hle
    have hmono : MonotoneOn (fun s => Real.exp (9 * s) * (phi .neg t0 x0 s + 1)) (Set.Icc alpha b) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun s _ => (hasDerivAt_w_neg_add t0 x0 s).continuousAt.continuousWithinAt)
        (fun s _ => (hasDerivAt_w_neg_add t0 x0 s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hasDerivAt_w_neg_add t0 x0 s).deriv]
          have hs' := interior_subset hs
          exact mul_nonneg (le_of_lt (Real.exp_pos _))
            (sin_sub_nonneg_on_Icc hs'.1 (le_trans hs'.2 hb)))
    have h1 := hmono ⟨le_of_lt hle, ht.2⟩ ⟨hmb, le_rfl⟩ ht.2
    have hnp : Real.exp (9 * b) * (phi .neg t0 x0 b + 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith)
    have h2 : phi .neg t0 x0 t + 1 ≤ 0 := nonpos_of_mul_nonpos_right (le_trans h1 hnp) (Real.exp_pos _)
    linarith

private lemma phi_pos_ge_one_of_Icc {t0 x0 a b : ℝ}
    (ha : 0 ≤ a) (hma : a ≤ Real.pi + alpha) (hmb : Real.pi + alpha ≤ b) (hb : b ≤ 2 * Real.pi - alpha)
    (hfa : 1 ≤ phi .pos t0 x0 a) (hfb : 1 ≤ phi .pos t0 x0 b) :
    ∀ t ∈ Set.Icc a b, 1 ≤ phi .pos t0 x0 t := by
  intro t ht
  by_cases hle : t ≤ Real.pi + alpha
  · have hmono : MonotoneOn (fun s => Real.exp (9 * s) * (phi .pos t0 x0 s - 1)) (Set.Icc a (Real.pi + alpha)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun s _ => (hasDerivAt_w_pos_sub t0 x0 s).continuousAt.continuousWithinAt)
        (fun s _ => (hasDerivAt_w_pos_sub t0 x0 s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hasDerivAt_w_pos_sub t0 x0 s).deriv]
          have hs' := interior_subset hs
          exact mul_nonneg (le_of_lt (Real.exp_pos _))
            (sin_add_nonneg_before (le_trans ha hs'.1) hs'.2))
    have h1 := hmono ⟨le_rfl, hma⟩ ⟨ht.1, hle⟩ ht.1
    have hnn : 0 ≤ Real.exp (9 * a) * (phi .pos t0 x0 a - 1) :=
      mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith)
    have h2 : 0 ≤ phi .pos t0 x0 t - 1 := nonneg_of_mul_nonneg_right (le_trans hnn h1) (Real.exp_pos _)
    linarith
  · push Not at hle
    have hanti : AntitoneOn (fun s => Real.exp (9 * s) * (phi .pos t0 x0 s - 1)) (Set.Icc (Real.pi + alpha) b) :=
      antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun s _ => (hasDerivAt_w_pos_sub t0 x0 s).continuousAt.continuousWithinAt)
        (fun s _ => (hasDerivAt_w_pos_sub t0 x0 s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hasDerivAt_w_pos_sub t0 x0 s).deriv]
          have hs' := interior_subset hs
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
            (sin_add_nonpos_on_Icc hs'.1 (le_trans hs'.2 hb)))
    have h1 := hanti ⟨le_of_lt hle, ht.2⟩ ⟨hmb, le_rfl⟩ ht.2
    have hnn : 0 ≤ Real.exp (9 * b) * (phi .pos t0 x0 b - 1) :=
      mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith)
    have h2 : 0 ≤ phi .pos t0 x0 t - 1 := nonneg_of_mul_nonneg_right (le_trans hnn h1) (Real.exp_pos _)
    linarith

/-- Gluing two `IsSolOn` pieces that meet continuously at `c ∈ [a, b]`. -/
private lemma hasDerivAt_if_le {f g : ℝ → ℝ} {c d : ℝ}
    (hf : HasDerivAt f d c) (hg : HasDerivAt g d c) (hfg : f c = g c) :
    HasDerivAt (fun t => if t ≤ c then f t else g t) d c := by
  have hL : HasDerivWithinAt (fun t => if t ≤ c then f t else g t) d (Set.Iic c) c :=
    hf.hasDerivWithinAt.congr (fun t ht => by simp [Set.mem_Iic.1 ht]) (by simp)
  have hR : HasDerivWithinAt (fun t => if t ≤ c then f t else g t) d (Set.Ici c) c :=
    hg.hasDerivWithinAt.congr (fun t ht => by
      by_cases htc : t ≤ c
      · have hteq : t = c := le_antisymm htc ht
        simp [hteq, hfg]
      · simp [htc]) (by simp [hfg])
  have hU := hL.union hR
  rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hU

private lemma glue_isSolOn {f g : ℝ → ℝ} {a c b : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b)
    (hf : IsSolOn f a c) (hg : IsSolOn g c b) (hfg : f c = g c) :
    IsSolOn (fun t => if t ≤ c then f t else g t) a b := by
  intro t ht
  rcases lt_trichotomy t c with hlt | rfl | hgt
  · have hev : (fun s => if s ≤ c then f s else g s) =ᶠ[nhds t] f :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) (fun s hs => by simp [le_of_lt (Set.mem_Iio.1 hs)])
    have hd := (hf t ⟨ht.1, le_of_lt hlt⟩).congr_of_eventuallyEq hev
    simpa [le_of_lt hlt] using hd
  · have hd := hasDerivAt_if_le (hf t ⟨hac, le_rfl⟩) (by rw [hfg]; exact hg t ⟨le_rfl, hcb⟩) hfg
    simpa using hd
  · have hev : (fun s => if s ≤ c then f s else g s) =ᶠ[nhds t] g :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) (fun s hs => by simp [not_le.2 (Set.mem_Ioi.1 hs)])
    have hd := (hg t ⟨le_of_lt hgt, ht.2⟩).congr_of_eventuallyEq hev
    simpa [not_le.2 hgt] using hd

/-- Periodic extension of an `IsSolOn x 0 (2 * pi)` with `x (2 * pi) = x 0` to all of `ℝ`. -/
private lemma periodic_ext_isPeriodicSol {x : ℝ → ℝ}
    (hsol : IsSolOn x 0 (2 * Real.pi)) (hper : x (2 * Real.pi) = x 0) :
    ∃ y : ℝ → ℝ, IsPeriodicSol (-9) (3 / 2) mu0 y ∧ y 0 = x 0 := by
  let P : ℝ := 2 * Real.pi
  have hP : 0 < P := by positivity
  let y : ℝ → ℝ := fun t => x (t - (⌊t / P⌋ : ℤ) * P)
  have hy_per : Function.Periodic y P := by
    intro t
    have hfl : ⌊(t + P) / P⌋ = ⌊t / P⌋ + 1 := by
      have : (t + P) / P = t / P + 1 := by field_simp [ne_of_gt hP]
      rw [this, Int.floor_add_one]
    dsimp only [y]
    rw [hfl, Int.cast_add, Int.cast_one]
    congr 1; ring
  have hy0 : y 0 = x 0 := by simp [y]
  have hy_deriv : ∀ t : ℝ, HasDerivAt y ((-9) * y t + (3 / 2 - (-9)) * sat (y t) + mu0 * Real.sin t) t := by
    intro t
    set k : ℤ := ⌊t / P⌋
    set r : ℝ := t - (k : ℝ) * P
    have hr0 : 0 ≤ r := by
      have h1 : (k : ℝ) ≤ t / P := Int.floor_le (t / P)
      have h2 := (le_div_iff₀ hP).1 h1
      linarith
    have hrP : r < P := by
      have h1 : t / P < (k : ℝ) + 1 := Int.lt_floor_add_one (t / P)
      have h2 := (div_lt_iff₀ hP).1 h1
      linarith
    have hsin_shift : ∀ m : ℤ, Real.sin (t - (m : ℝ) * P) = Real.sin t := by
      intro m
      have : t - (m : ℝ) * P = t + ((-m : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [this, Real.sin_add_int_mul_two_pi]
    by_cases hr_pos : 0 < r
    · -- Strictly inside `(k * P, (k + 1) * P)`: floor is locally constant!
      have hev : y =ᶠ[nhds t] (fun s => x (s - (k : ℝ) * P)) := by
        have hopen : IsOpen (Set.Ioo ((k : ℝ) * P) (((k : ℝ) + 1) * P)) := isOpen_Ioo
        have hmem : t ∈ Set.Ioo ((k : ℝ) * P) (((k : ℝ) + 1) * P) := ⟨by linarith, by linarith⟩
        refine Filter.eventually_of_mem (hopen.mem_nhds hmem) fun s hs => ?_
        have hfls : ⌊s / P⌋ = k := by
          rw [Int.floor_eq_iff]
          exact ⟨(le_div_iff₀ hP).2 (le_of_lt hs.1), (div_lt_iff₀ hP).2 hs.2⟩
        simp only [y, hfls]
      have hd := ((hsol r ⟨hr0, le_of_lt hrP⟩).comp t ((hasDerivAt_id t).sub_const ((k : ℝ) * P))).congr_of_eventuallyEq hev
      refine hasDerivAt_eq hd ?_
      have hyt : y t = x r := rfl
      rw [hyt]; unfold rhs; rw [hsin_shift k]; ring
    · -- Boundary `r = 0`, i.e., `t = k * P`: match left (`k - 1`) and right (`k`) derivatives!
      have hr_eq : r = 0 := le_antisymm (not_lt.1 hr_pos) hr0
      have ht_eq : t = (k : ℝ) * P := by linarith
      have hyt0 : y t = x 0 := by show x (t - (k : ℝ) * P) = x 0; rw [show t - (k : ℝ) * P = 0 from hr_eq]
      have hdL_fn : HasDerivAt (fun s => x (s - ((k - 1 : ℤ) : ℝ) * P))
          (rhs (x P) P) t := by
        have harg : t - ((k - 1 : ℤ) : ℝ) * P = P := by rw [ht_eq]; push_cast; ring
        have h1 : HasDerivAt x (rhs (x (t - ((k - 1 : ℤ) : ℝ) * P)) (t - ((k - 1 : ℤ) : ℝ) * P))
            (t - ((k - 1 : ℤ) : ℝ) * P) := by rw [harg]; exact hsol P ⟨le_of_lt hP, le_rfl⟩
        exact hasDerivAt_eq (h1.comp t ((hasDerivAt_id t).sub_const (((k - 1 : ℤ) : ℝ) * P))) (by rw [harg]; ring)
      have hdR_fn : HasDerivAt (fun s => x (s - (k : ℝ) * P))
          (rhs (x 0) 0) t := by
        have h1 : HasDerivAt x (rhs (x (t - (k : ℝ) * P)) (t - (k : ℝ) * P)) (t - (k : ℝ) * P) := by
          rw [show t - (k : ℝ) * P = 0 from hr_eq]; exact hsol 0 ⟨le_rfl, le_of_lt hP⟩
        exact hasDerivAt_eq (h1.comp t ((hasDerivAt_id t).sub_const ((k : ℝ) * P)))
          (by rw [show t - (k : ℝ) * P = 0 from hr_eq]; ring)
      have hrhs_eq : rhs (x P) P = rhs (x 0) 0 := by
        unfold rhs; rw [hper]; simp [P]
      have hL : HasDerivWithinAt y (rhs (x 0) 0) (Set.Iic t) t := by
        rw [← hrhs_eq]
        have hevL : ∀ᶠ s in nhdsWithin t (Set.Iic t), y s = x (s - ((k - 1 : ℤ) : ℝ) * P) := by
          have hmem : Set.Ioo (((k - 1 : ℤ) : ℝ) * P) (t + 1) ∈ nhds t :=
            isOpen_Ioo.mem_nhds ⟨by rw [ht_eq]; push_cast; linarith, by linarith⟩
          refine Filter.eventually_of_mem (inter_mem_nhdsWithin (Set.Iic t) hmem) fun s ⟨hs_le, hs_lo, _⟩ => ?_
          rcases eq_or_lt_of_le (Set.mem_Iic.1 hs_le) with hst | hs_lt
          · rw [hst]
            have harg : t - ((k - 1 : ℤ) : ℝ) * P = P := by rw [ht_eq]; push_cast; ring
            rw [harg, hper, hyt0]
          · have hfls : ⌊s / P⌋ = k - 1 := by
              rw [Int.floor_eq_iff]
              exact ⟨(le_div_iff₀ hP).2 (le_of_lt hs_lo),
                (div_lt_iff₀ hP).2 (by push_cast; linarith)⟩
            simp only [y, hfls]
        have hyt : y t = x (t - ((k - 1 : ℤ) : ℝ) * P) := by
          have harg : t - ((k - 1 : ℤ) : ℝ) * P = P := by rw [ht_eq]; push_cast; ring
          rw [harg, hper, hyt0]
        exact hdL_fn.hasDerivWithinAt.congr_of_eventuallyEq hevL hyt
      have hR : HasDerivWithinAt y (rhs (x 0) 0) (Set.Ici t) t := by
        have hevR : ∀ᶠ s in nhdsWithin t (Set.Ici t), y s = x (s - (k : ℝ) * P) := by
          have hmem : Set.Ioo (t - 1) (((k : ℝ) + 1) * P) ∈ nhds t :=
            isOpen_Ioo.mem_nhds ⟨by linarith, by rw [ht_eq]; linarith⟩
          refine Filter.eventually_of_mem (inter_mem_nhdsWithin (Set.Ici t) hmem) fun s ⟨hs_ge, _, hs_hi⟩ => ?_
          have hs_ge' : t ≤ s := Set.mem_Ici.1 hs_ge
          have hfls : ⌊s / P⌋ = k := by
            rw [Int.floor_eq_iff]
            exact ⟨(le_div_iff₀ hP).2 (by linarith), (div_lt_iff₀ hP).2 hs_hi⟩
          simp only [y, hfls]
        exact hdR_fn.hasDerivWithinAt.congr_of_eventuallyEq hevR rfl
      have hU := hL.union hR
      rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hU
      refine hasDerivAt_eq hU ?_
      have hst : Real.sin t = 0 := by
        rw [ht_eq]
        have : (k : ℝ) * P = 0 + (k : ℝ) * (2 * Real.pi) := by ring
        rw [this, Real.sin_add_int_mul_two_pi, Real.sin_zero]
      rw [hyt0, hst]; unfold rhs; rw [Real.sin_zero]; ring
  exact ⟨y, ⟨hy_deriv, hy_per⟩, hy0⟩

/-- Unique continuous root of a continuous family of strictly monotone functions on `[a, b]`. -/
private lemma exists_unique_root_mono {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b)) (hmono : StrictMonoOn f (Set.Icc a b))
    (ha : f a ≤ 0) (hb : 0 ≤ f b) :
    ∃! r : ℝ, r ∈ Set.Icc a b ∧ f r = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (f a) (f b) := ⟨ha, hb⟩
  rcases intermediate_value_Icc hab hcont hmem with ⟨r, hr, hfr⟩
  refine ⟨r, ⟨hr, hfr⟩, fun s ⟨hs, hfs⟩ => ?_⟩
  rcases lt_trichotomy s r with hlt | rfl | hgt
  · exact False.elim (ne_of_lt (hmono hs hr hlt) (hfs.trans hfr.symm))
  · rfl
  · exact False.elim (ne_of_gt (hmono hr hs hgt) (hfs.trans hfr.symm))

private lemma exists_unique_root_anti {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b)) (hanti : StrictAntiOn f (Set.Icc a b))
    (ha : 0 ≤ f a) (hb : f b ≤ 0) :
    ∃! r : ℝ, r ∈ Set.Icc a b ∧ f r = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (f b) (f a) := ⟨hb, ha⟩
  rcases intermediate_value_Icc' hab hcont hmem with ⟨r, hr, hfr⟩
  refine ⟨r, ⟨hr, hfr⟩, fun s ⟨hs, hfs⟩ => ?_⟩
  rcases lt_trichotomy s r with hlt | rfl | hgt
  · exact False.elim (ne_of_gt (hanti hs hr hlt) (hfs.trans hfr.symm))
  · rfl
  · exact False.elim (ne_of_lt (hanti hr hs hgt) (hfs.trans hfr.symm))

private lemma continuousOn_root_mono {F : ℝ → ℝ → ℝ} {L R a b : ℝ} {r : ℝ → ℝ}
    (hcont : Continuous (fun q : ℝ × ℝ => F q.1 q.2))
    (hmono : ∀ p ∈ Set.Icc L R, StrictMonoOn (F p) (Set.Icc a b))
    (hr_mem : ∀ p ∈ Set.Icc L R, r p ∈ Set.Icc a b)
    (hr_zero : ∀ p ∈ Set.Icc L R, F p (r p) = 0) :
    ContinuousOn r (Set.Icc L R) := by
  intro p₀ hp₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hlo : ∀ᶠ p in nhdsWithin p₀ (Set.Icc L R), r p₀ - ε < r p := by
    by_cases hbd : r p₀ - ε < a
    · exact Filter.eventually_of_mem self_mem_nhdsWithin fun p hp => lt_of_lt_of_le hbd (hr_mem p hp).1
    · push Not at hbd
      set tL : ℝ := max a (r p₀ - ε / 2)
      have htL_mem : tL ∈ Set.Icc a b :=
        ⟨le_max_left _ _, max_le (le_trans (hr_mem p₀ hp₀).1 (hr_mem p₀ hp₀).2) (by linarith [(hr_mem p₀ hp₀).2])⟩
      have htL_lt : tL < r p₀ := max_lt (by linarith) (by linarith)
      have hneg : F p₀ tL < 0 := by
        rw [← hr_zero p₀ hp₀]; exact hmono p₀ hp₀ htL_mem (hr_mem p₀ hp₀) htL_lt
      have hc : ContinuousAt (fun p => F p tL) p₀ :=
        hcont.continuousAt.comp (continuous_id.prodMk continuous_const).continuousAt
      have hev : ∀ᶠ p in nhds p₀, F p tL < 0 := hc.eventually (isOpen_Iio.mem_nhds hneg)
      filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with p hp_neg hp
      have hgt : tL < r p := by
        by_contra hle; push Not at hle
        have := (hmono p hp).monotoneOn (hr_mem p hp) htL_mem hle
        rw [hr_zero p hp] at this; linarith
      have : r p₀ - ε < tL := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      linarith
  have hhi : ∀ᶠ p in nhdsWithin p₀ (Set.Icc L R), r p < r p₀ + ε := by
    by_cases hbd : b < r p₀ + ε
    · exact Filter.eventually_of_mem self_mem_nhdsWithin fun p hp => lt_of_le_of_lt (hr_mem p hp).2 hbd
    · push Not at hbd
      set tR : ℝ := min b (r p₀ + ε / 2)
      have htR_mem : tR ∈ Set.Icc a b :=
        ⟨le_min (le_trans (hr_mem p₀ hp₀).1 (hr_mem p₀ hp₀).2) (by linarith [(hr_mem p₀ hp₀).1]), min_le_left _ _⟩
      have htR_gt : r p₀ < tR := lt_min (by linarith) (by linarith)
      have hpos : 0 < F p₀ tR := by
        rw [← hr_zero p₀ hp₀]; exact hmono p₀ hp₀ (hr_mem p₀ hp₀) htR_mem htR_gt
      have hc : ContinuousAt (fun p => F p tR) p₀ :=
        hcont.continuousAt.comp (continuous_id.prodMk continuous_const).continuousAt
      have hev : ∀ᶠ p in nhds p₀, 0 < F p tR := hc.eventually (isOpen_Ioi.mem_nhds hpos)
      filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with p hp_pos hp
      have hlt : r p < tR := by
        by_contra hge; push Not at hge
        have := (hmono p hp).monotoneOn htR_mem (hr_mem p hp) hge
        rw [hr_zero p hp] at this; linarith
      have : tR < r p₀ + ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      linarith
  have hboth := hlo.and hhi
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hboth
  rcases hboth with ⟨δ, hδ, hball⟩
  exact ⟨δ, hδ, fun p hp hdist => by
    rcases hball hdist hp with ⟨h1, h2⟩
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩⟩

private lemma continuousOn_root_anti {F : ℝ → ℝ → ℝ} {L R a b : ℝ} {r : ℝ → ℝ}
    (hcont : Continuous (fun q : ℝ × ℝ => F q.1 q.2))
    (hanti : ∀ p ∈ Set.Icc L R, StrictAntiOn (F p) (Set.Icc a b))
    (hr_mem : ∀ p ∈ Set.Icc L R, r p ∈ Set.Icc a b)
    (hr_zero : ∀ p ∈ Set.Icc L R, F p (r p) = 0) :
    ContinuousOn r (Set.Icc L R) :=
  continuousOn_root_mono (F := fun p t => -F p t) hcont.neg
    (fun p hp => (hanti p hp).neg) hr_mem (fun p hp => by simp [hr_zero p hp])

/-- Exact 4-event ODE solution constructed from valid switching times `t1, t2, t3, t4`. -/
private noncomputable def sol4 (p t1 t2 t3 t4 t : ℝ) : ℝ :=
  if t ≤ t1 then phi .mid 0 p t
  else if t ≤ t2 then phi .neg t1 (-1) t
  else if t ≤ t3 then phi .mid t2 (-1) t
  else if t ≤ t4 then phi .pos t3 1 t
  else phi .mid t4 1 t

private lemma isSolOn_sol4 {p t1 t2 t3 t4 : ℝ}
    (h01 : 0 < t1) (h1a : t1 < alpha) (ha2 : alpha < t2) (h2p : t2 < Real.pi - alpha)
    (hp3 : Real.pi < t3) (h3a : t3 < Real.pi + alpha) (ha4 : Real.pi + alpha < t4)
    (h4p : t4 < 2 * Real.pi - alpha)
    (heq1 : phi .mid 0 p t1 = -1) (heq2 : phi .neg t1 (-1) t2 = -1)
    (heq3 : phi .mid t2 (-1) t3 = 1) (heq4 : phi .pos t3 1 t4 = 1)
    (hend_lo : -1 ≤ phi .mid t4 1 (2 * Real.pi)) (hend_hi : phi .mid t4 1 (2 * Real.pi) ≤ 1) :
    IsSolOn (sol4 p t1 t2 t3 t4) 0 (2 * Real.pi) ∧
    (∀ t ∈ Set.Icc 0 t1, -1 ≤ sol4 p t1 t2 t3 t4 t ∧ sol4 p t1 t2 t3 t4 t ≤ 1) ∧
    (∀ t ∈ Set.Icc t1 t2, sol4 p t1 t2 t3 t4 t ≤ -1) ∧
    (∀ t ∈ Set.Icc t2 t3, -1 ≤ sol4 p t1 t2 t3 t4 t ∧ sol4 p t1 t2 t3 t4 t ≤ 1) ∧
    (∀ t ∈ Set.Icc t3 t4, 1 ≤ sol4 p t1 t2 t3 t4 t) ∧
    (∀ t ∈ Set.Icc t4 (2 * Real.pi), -1 ≤ sol4 p t1 t2 t3 t4 t ∧ sol4 p t1 t2 t3 t4 t ≤ 1) := by
  have ha0 := alpha_pos
  have ha_pi := alpha_lt_pi_div_two
  have h12 : t1 ≤ t2 := by linarith
  have h23 : t2 ≤ t3 := by linarith
  have h34 : t3 ≤ t4 := by linarith
  have h42pi : t4 ≤ 2 * Real.pi := by linarith
  -- Piece 1: `[0, t1]` in middle zone
  have hb1 : ∀ t ∈ Set.Icc 0 t1, -1 ≤ phi .mid 0 p t ∧ phi .mid 0 p t ≤ 1 := fun t ht =>
    ⟨phi_mid_ge_neg_one_of_Icc_le_alpha le_rfl (le_of_lt h1a) (by linarith) t ht,
     phi_mid_le_one_of_Icc_before le_rfl (by linarith) (by linarith) t ht⟩
  have hs1 : IsSolOn (phi .mid 0 p) 0 t1 := fun t ht =>
    hasDerivAt_eq (hasDerivAt_phi_mid 0 p t) (by unfold rhs; rw [sat_eq_of_mem_Icc (hb1 t ht).1 (hb1 t ht).2]; ring)
  -- Piece 2: `[t1, t2]` in negative zone
  have hb2 : ∀ t ∈ Set.Icc t1 t2, phi .neg t1 (-1) t ≤ -1 :=
    phi_neg_le_neg_one_of_Icc (le_of_lt h01) (le_of_lt h1a) (le_of_lt ha2) (le_of_lt h2p)
      (by simp [phi_self]) (by linarith)
  have hs2 : IsSolOn (phi .neg t1 (-1)) t1 t2 := fun t ht =>
    hasDerivAt_eq (hasDerivAt_phi_neg t1 (-1) t) (by unfold rhs; rw [sat_eq_of_le_neg_one (hb2 t ht)]; ring)
  -- Piece 3: `[t2, t3]` in middle zone (split lower bound at `pi - alpha`!)
  have hb3 : ∀ t ∈ Set.Icc t2 t3, -1 ≤ phi .mid t2 (-1) t ∧ phi .mid t2 (-1) t ≤ 1 := by
    intro t ht
    refine ⟨?_, phi_mid_le_one_of_Icc_before (by linarith) (le_of_lt h3a) (by linarith) t ht⟩
    by_cases hle : t ≤ Real.pi - alpha
    · exact phi_mid_ge_neg_one_of_Icc_mid (le_of_lt ha2) le_rfl (by simp [phi_self]) t ⟨ht.1, hle⟩
    · exact phi_mid_ge_neg_one_of_Icc_after le_rfl (by linarith) (by linarith) t ⟨le_of_lt (not_le.1 hle), ht.2⟩
  have hs3 : IsSolOn (phi .mid t2 (-1)) t2 t3 := fun t ht =>
    hasDerivAt_eq (hasDerivAt_phi_mid t2 (-1) t) (by unfold rhs; rw [sat_eq_of_mem_Icc (hb3 t ht).1 (hb3 t ht).2]; ring)
  -- Piece 4: `[t3, t4]` in positive zone
  have hb4 : ∀ t ∈ Set.Icc t3 t4, 1 ≤ phi .pos t3 1 t :=
    phi_pos_ge_one_of_Icc (by linarith) (le_of_lt h3a) (le_of_lt ha4) (le_of_lt h4p)
      (by simp [phi_self]) (by linarith)
  have hs4 : IsSolOn (phi .pos t3 1) t3 t4 := fun t ht =>
    hasDerivAt_eq (hasDerivAt_phi_pos t3 1 t) (by unfold rhs; rw [sat_eq_of_one_le (hb4 t ht)]; ring)
  -- Piece 5: `[t4, 2*pi]` in middle zone
  have hb5 : ∀ t ∈ Set.Icc t4 (2 * Real.pi), -1 ≤ phi .mid t4 1 t ∧ phi .mid t4 1 t ≤ 1 := fun t ht =>
    ⟨phi_mid_ge_neg_one_of_Icc_after (by linarith) le_rfl hend_lo t ht,
     phi_mid_le_one_of_Icc_tail (le_of_lt ha4) (le_of_lt h4p) (by linarith) le_rfl (by simp [phi_self]) hend_hi t ht⟩
  have hs5 : IsSolOn (phi .mid t4 1) t4 (2 * Real.pi) := fun t ht =>
    hasDerivAt_eq (hasDerivAt_phi_mid t4 1 t) (by unfold rhs; rw [sat_eq_of_mem_Icc (hb5 t ht).1 (hb5 t ht).2]; ring)
  -- Glue pieces 5 -> 4 -> 3 -> 2 -> 1!
  have hs45 := glue_isSolOn h34 h42pi hs4 hs5 (by rw [heq4, phi_self])
  have hs35 := glue_isSolOn h23 (le_trans h34 h42pi) hs3 hs45 (by simp [heq3, h34, phi_self])
  have hs25 := glue_isSolOn h12 (le_trans h23 (le_trans h34 h42pi)) hs2 hs35 (by simp [heq2, h23, phi_self])
  have hs15 := glue_isSolOn (le_of_lt h01) (le_trans h12 (le_trans h23 (le_trans h34 h42pi)))
    hs1 hs25 (by simp [heq1, h12, phi_self])
  refine ⟨hs15, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht; simpa [sol4, ht.2] using hb1 t ht
  · intro t ht
    by_cases h : t ≤ t1
    · have hteq : t = t1 := le_antisymm h ht.1; subst hteq; simp [sol4, heq1]
    · simp [sol4, h, ht.2, hb2 t ht]
  · intro t ht
    have h1 : ¬ t ≤ t1 := by linarith [ht.1]
    by_cases h2 : t ≤ t2
    · have hteq : t = t2 := le_antisymm h2 ht.1; subst hteq
      simp [sol4, h1, heq2]
    · simp [sol4, h1, h2, ht.2, hb3 t ht]
  · intro t ht
    have h1 : ¬ t ≤ t1 := by linarith [ht.1]
    have h2 : ¬ t ≤ t2 := by linarith [ht.1]
    by_cases h3 : t ≤ t3
    · have hteq : t = t3 := le_antisymm h3 ht.1; subst hteq; simp [sol4, h1, h2, heq3]
    · simp [sol4, h1, h2, h3, ht.2, hb4 t ht]
  · intro t ht
    have h1 : ¬ t ≤ t1 := by linarith [ht.1]
    have h2 : ¬ t ≤ t2 := by linarith [ht.1]
    have h3 : ¬ t ≤ t3 := by linarith [ht.1]
    by_cases h4 : t ≤ t4
    · have hteq : t = t4 := le_antisymm h4 ht.1; subst hteq
      simp [sol4, h1, h2, h3, heq4]
    · simp [sol4, h1, h2, h3, h4, hb5 t ht]

/-- Exact 2-event ODE solution constructed from valid switching times `t3, t4`. -/
private noncomputable def sol2 (p t3 t4 t : ℝ) : ℝ :=
  if t ≤ t3 then phi .mid 0 p t
  else if t ≤ t4 then phi .pos t3 1 t
  else phi .mid t4 1 t

private lemma isSolOn_sol2 {p t3 t4 : ℝ}
    (hp3 : Real.pi < t3) (h3a : t3 < Real.pi + alpha) (ha4 : Real.pi + alpha < t4)
    (h4p : t4 < 2 * Real.pi - alpha)
    (hmin_alpha : -1 ≤ phi .mid 0 p alpha)
    (heq3 : phi .mid 0 p t3 = 1) (heq4 : phi .pos t3 1 t4 = 1)
    (hend_lo : -1 ≤ phi .mid t4 1 (2 * Real.pi)) (hend_hi : phi .mid t4 1 (2 * Real.pi) ≤ 1) :
    IsSolOn (sol2 p t3 t4) 0 (2 * Real.pi) ∧
    (∀ t ∈ Set.Icc 0 t3, -1 ≤ sol2 p t3 t4 t ∧ sol2 p t3 t4 t ≤ 1) ∧
    (∀ t ∈ Set.Icc t3 t4, 1 ≤ sol2 p t3 t4 t) ∧
    (∀ t ∈ Set.Icc t4 (2 * Real.pi), -1 ≤ sol2 p t3 t4 t ∧ sol2 p t3 t4 t ≤ 1) := by
  have ha0 := alpha_pos
  have ha_pi := alpha_lt_pi_div_two
  have h03 : 0 ≤ t3 := by linarith [Real.pi_pos]
  have h34 : t3 ≤ t4 := by linarith
  have h42pi : t4 ≤ 2 * Real.pi := by linarith
  have hb1 : ∀ t ∈ Set.Icc 0 t3, -1 ≤ phi .mid 0 p t ∧ phi .mid 0 p t ≤ 1 := by
    intro t ht
    refine ⟨?_, phi_mid_le_one_of_Icc_before le_rfl (le_of_lt h3a) (by linarith) t ht⟩
    by_cases h1 : t ≤ alpha
    · exact phi_mid_ge_neg_one_of_Icc_le_alpha le_rfl le_rfl hmin_alpha t ⟨ht.1, h1⟩
    · by_cases h2 : t ≤ Real.pi - alpha
      · exact phi_mid_ge_neg_one_of_Icc_mid le_rfl le_rfl hmin_alpha t ⟨le_of_lt (not_le.1 h1), h2⟩
      · exact phi_mid_ge_neg_one_of_Icc_after le_rfl (by linarith) (by linarith) t ⟨le_of_lt (not_le.1 h2), ht.2⟩
  have hs1 : IsSolOn (phi .mid 0 p) 0 t3 := fun t ht =>
    hasDerivAt_eq (hasDerivAt_phi_mid 0 p t) (by unfold rhs; rw [sat_eq_of_mem_Icc (hb1 t ht).1 (hb1 t ht).2]; ring)
  have hb2 : ∀ t ∈ Set.Icc t3 t4, 1 ≤ phi .pos t3 1 t :=
    phi_pos_ge_one_of_Icc (by linarith) (le_of_lt h3a) (le_of_lt ha4) (le_of_lt h4p)
      (by simp [phi_self]) (by linarith)
  have hs2 : IsSolOn (phi .pos t3 1) t3 t4 := fun t ht =>
    hasDerivAt_eq (hasDerivAt_phi_pos t3 1 t) (by unfold rhs; rw [sat_eq_of_one_le (hb2 t ht)]; ring)
  have hb3 : ∀ t ∈ Set.Icc t4 (2 * Real.pi), -1 ≤ phi .mid t4 1 t ∧ phi .mid t4 1 t ≤ 1 := fun t ht =>
    ⟨phi_mid_ge_neg_one_of_Icc_after (by linarith) le_rfl hend_lo t ht,
     phi_mid_le_one_of_Icc_tail (le_of_lt ha4) (le_of_lt h4p) (by linarith) le_rfl (by simp [phi_self]) hend_hi t ht⟩
  have hs3 : IsSolOn (phi .mid t4 1) t4 (2 * Real.pi) := fun t ht =>
    hasDerivAt_eq (hasDerivAt_phi_mid t4 1 t) (by unfold rhs; rw [sat_eq_of_mem_Icc (hb3 t ht).1 (hb3 t ht).2]; ring)
  have hs23 := glue_isSolOn h34 h42pi hs2 hs3 (by rw [heq4, phi_self])
  have hs13 := glue_isSolOn h03 (le_trans h34 h42pi) hs1 hs23 (by simp [heq3, h34, phi_self])
  refine ⟨hs13, ?_, ?_, ?_⟩
  · intro t ht; simpa [sol2, ht.2] using hb1 t ht
  · intro t ht
    by_cases h3 : t ≤ t3
    · have hteq : t = t3 := le_antisymm h3 ht.1; subst hteq; simp [sol2, heq3]
    · simp [sol2, h3, ht.2, hb2 t ht]
  · intro t ht
    have h3 : ¬ t ≤ t3 := by linarith [ht.1]
    by_cases h4 : t ≤ t4
    · have hteq : t = t4 := le_antisymm h4 ht.1; subst hteq; simp [sol2, h3, heq4]
    · simp [sol2, h3, h4, hb3 t ht]

/-- Continuous 4-event family sandwiched between two 4-event endpoint solutions `L < R`. -/
private structure FourEvData (p : ℝ) where
  t1 : ℝ
  t2 : ℝ
  t3 : ℝ
  t4 : ℝ
  h01 : 0 < t1
  h1a : t1 < alpha
  ha2 : alpha < t2
  h2p : t2 < Real.pi - alpha
  hp3 : Real.pi < t3
  h3a : t3 < Real.pi + alpha
  ha4 : Real.pi + alpha < t4
  h4p : t4 < 2 * Real.pi - alpha
  heq1 : phi .mid 0 p t1 = -1
  heq2 : phi .neg t1 (-1) t2 = -1
  heq3 : phi .mid t2 (-1) t3 = 1
  heq4 : phi .pos t3 1 t4 = 1
  hend_lo : -1 ≤ phi .mid t4 1 (2 * Real.pi)
  hend_hi : phi .mid t4 1 (2 * Real.pi) ≤ 1

private structure TwoEvData (p : ℝ) where
  t3 : ℝ
  t4 : ℝ
  hp3 : Real.pi < t3
  h3a : t3 < Real.pi + alpha
  ha4 : Real.pi + alpha < t4
  h4p : t4 < 2 * Real.pi - alpha
  hmin_alpha : -1 ≤ phi .mid 0 p alpha
  heq3 : phi .mid 0 p t3 = 1
  heq4 : phi .pos t3 1 t4 = 1
  hend_lo : -1 ≤ phi .mid t4 1 (2 * Real.pi)
  hend_hi : phi .mid t4 1 (2 * Real.pi) ≤ 1

private lemma build_four_event_family {L R : ℝ} (hLR : L < R)
    (dL : FourEvData L) (dR : FourEvData R) :
    ∃ (X : ℝ → ℝ → ℝ),
      (∀ p ∈ Set.Icc L R, IsSolOn (X p) 0 (2 * Real.pi) ∧ X p 0 = p) ∧
      (X L (2 * Real.pi) = phi .mid dL.t4 1 (2 * Real.pi)) ∧
      (X R (2 * Real.pi) = phi .mid dR.t4 1 (2 * Real.pi)) ∧
      (X L Real.pi = phi .mid dL.t2 (-1) Real.pi) ∧
      ContinuousOn (fun p => X p (2 * Real.pi) - p) (Set.Icc L R) ∧
      (∀ p ∈ Set.Icc L R, ∀ t ∈ Set.Icc dR.t1 dR.t2, X p t ≤ -1) ∧
      (∀ p ∈ Set.Icc L R, ∀ t ∈ Set.Icc dL.t3 dL.t4, 1 ≤ X p t) ∧
      (∀ p ∈ Set.Icc L R, ∀ t ∈ Set.Icc 0 dL.t1, -1 ≤ X p t ∧ X p t ≤ 1) ∧
      (∀ p ∈ Set.Icc L R, ∀ t ∈ Set.Icc dL.t2 dR.t3, -1 ≤ X p t ∧ X p t ≤ 1) ∧
      (∀ p ∈ Set.Icc L R, ∀ t ∈ Set.Icc dR.t4 (2 * Real.pi), -1 ≤ X p t ∧ X p t ≤ 1) := by
  have hpi := Real.pi_pos; have ha0 := alpha_pos; have ha_pi := alpha_lt_pi_div_two
  have hsolL := isSolOn_sol4 dL.h01 dL.h1a dL.ha2 dL.h2p dL.hp3 dL.h3a dL.ha4 dL.h4p
    dL.heq1 dL.heq2 dL.heq3 dL.heq4 dL.hend_lo dL.hend_hi
  have hsolR := isSolOn_sol4 dR.h01 dR.h1a dR.ha2 dR.h2p dR.hp3 dR.h3a dR.ha4 dR.h4p
    dR.heq1 dR.heq2 dR.heq3 dR.heq4 dR.hend_lo dR.hend_hi
  have hL0 : sol4 L dL.t1 dL.t2 dL.t3 dL.t4 0 = L := by simp [sol4, le_of_lt dL.h01, phi_self]
  have hR0 : sol4 R dR.t1 dR.t2 dR.t3 dR.t4 0 = R := by simp [sol4, le_of_lt dR.h01, phi_self]
  have hLR_ord : ∀ t ∈ Set.Icc 0 (2 * Real.pi),
      sol4 L dL.t1 dL.t2 dL.t3 dL.t4 t < sol4 R dR.t1 dR.t2 dR.t3 dR.t4 t :=
    ode_strict_order (by positivity) hsolL.1 hsolR.1 (by rw [hL0, hR0]; exact hLR)
  -- Order of endpoint switching times: `dL.t1 ≤ dR.t1`, `dR.t2 ≤ dL.t2`, `dR.t3 ≤ dL.t3`, `dL.t4 ≤ dR.t4`!
  have ht1_le : dL.t1 ≤ dR.t1 := by
    by_contra hlt; push Not at hlt
    have h1 : phi .mid 0 L dR.t1 < phi .mid 0 R dR.t1 := by
      have := hLR_ord dR.t1 ⟨le_of_lt dR.h01, by linarith [dR.h1a]⟩
      simpa [sol4, le_of_lt hlt, le_rfl] using this
    rw [dR.heq1] at h1
    have h2 := (hsolL.2.1 dR.t1 ⟨le_of_lt dR.h01, le_of_lt hlt⟩).1
    simp [sol4, le_of_lt hlt] at h2; linarith
  have ht2_le : dR.t2 ≤ dL.t2 := by
    by_contra hlt; push Not at hlt
    have h1 : sol4 L dL.t1 dL.t2 dL.t3 dL.t4 dL.t2 < sol4 R dR.t1 dR.t2 dR.t3 dR.t4 dL.t2 :=
      hLR_ord dL.t2 ⟨by linarith [dL.h01, dL.h1a, dL.ha2], by linarith [dL.h2p]⟩
    have hL2 : sol4 L dL.t1 dL.t2 dL.t3 dL.t4 dL.t2 = -1 := by
      have : ¬ dL.t2 ≤ dL.t1 := by linarith [dL.h1a, dL.ha2]
      simp [sol4, this, dL.heq2]
    have hR2 : sol4 R dR.t1 dR.t2 dR.t3 dR.t4 dL.t2 ≤ -1 :=
      hsolR.2.2.1 dL.t2 ⟨by linarith [dR.h1a, dL.ha2], le_of_lt hlt⟩
    linarith
  have ht3_le : dR.t3 ≤ dL.t3 := by
    by_contra hlt; push Not at hlt
    have h1 : sol4 L dL.t1 dL.t2 dL.t3 dL.t4 dL.t3 < sol4 R dR.t1 dR.t2 dR.t3 dR.t4 dL.t3 :=
      hLR_ord dL.t3 ⟨by linarith [dL.hp3], by linarith [dL.h3a]⟩
    have hL3 : sol4 L dL.t1 dL.t2 dL.t3 dL.t4 dL.t3 = 1 := by
      have hn1 : ¬ dL.t3 ≤ dL.t1 := by linarith [dL.h1a, dL.hp3]
      have hn2 : ¬ dL.t3 ≤ dL.t2 := by linarith [dL.h2p, dL.hp3]
      simp [sol4, hn1, hn2, dL.heq3]
    have hR3 : sol4 R dR.t1 dR.t2 dR.t3 dR.t4 dL.t3 ≤ 1 :=
      (hsolR.2.2.2.1 dL.t3 ⟨by linarith [dR.h2p, dL.hp3], le_of_lt hlt⟩).2
    linarith
  have ht4_le : dL.t4 ≤ dR.t4 := by
    by_contra hlt; push Not at hlt
    have h1 : sol4 L dL.t1 dL.t2 dL.t3 dL.t4 dR.t4 < sol4 R dR.t1 dR.t2 dR.t3 dR.t4 dR.t4 :=
      hLR_ord dR.t4 ⟨by linarith [dR.ha4, Real.pi_pos, alpha_pos], by linarith [dR.h4p, alpha_pos]⟩
    have hR4 : sol4 R dR.t1 dR.t2 dR.t3 dR.t4 dR.t4 = 1 := by
      have hn1 : ¬ dR.t4 ≤ dR.t1 := by linarith [dR.h1a, dR.ha4, Real.pi_pos]
      have hn2 : ¬ dR.t4 ≤ dR.t2 := by linarith [dR.h2p, dR.ha4, alpha_pos]
      have hn3 : ¬ dR.t4 ≤ dR.t3 := by linarith [dR.h3a, dR.ha4]
      simp [sol4, hn1, hn2, hn3, dR.heq4]
    have hL4 : 1 ≤ sol4 L dL.t1 dL.t2 dL.t3 dL.t4 dR.t4 :=
      hsolL.2.2.2.2.1 dR.t4 ⟨by linarith [dL.h3a, dR.ha4], le_of_lt hlt⟩
    linarith
  -- Step 1: Unique continuous root `t1(p) ∈ [dL.t1, dR.t1]` of `exp(-3/2 t)*(phi .mid 0 p t + 1) = 0`.
  let F1 : ℝ → ℝ → ℝ := fun p t => Real.exp (-(3 / 2) * t) * (phi .mid 0 p t + 1)
  have hF1_cont : Continuous (fun q : ℝ × ℝ => F1 q.1 q.2) := by
    have h1 : Continuous (fun q : ℝ × ℝ => Real.exp (-(3 / 2) * q.2)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_snd)
    have h2 : Continuous (fun q : ℝ × ℝ => phi .mid 0 q.1 q.2 + 1) :=
      ((continuous_phi_all .mid).comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))).add continuous_const
    exact h1.mul h2
  have h1_ex : ∀ p ∈ Set.Icc L R, ∃! r, r ∈ Set.Icc dL.t1 dR.t1 ∧ F1 p r = 0 := by
    intro p hp
    apply exists_unique_root_anti ht1_le
    · intro t _; exact (hF1_cont.comp (continuous_const.prodMk continuous_id)).continuousAt.continuousWithinAt
    · exact strictAnti_w_mid_add (le_of_lt dL.h01) (le_of_lt dR.h1a)
    · have : -1 ≤ phi .mid 0 p dL.t1 := by rw [← dL.heq1]; exact phi_mono_x0 .mid 0 dL.t1 hp.1
      exact mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith)
    · have : phi .mid 0 p dR.t1 ≤ -1 := by rw [← dR.heq1]; exact phi_mono_x0 .mid 0 dR.t1 hp.2
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith)
  let t1 : ℝ → ℝ := fun p => if hp : p ∈ Set.Icc L R then (h1_ex p hp).choose else dL.t1
  have ht1_mem : ∀ p ∈ Set.Icc L R, t1 p ∈ Set.Icc dL.t1 dR.t1 := fun p hp => by
    simp only [t1, dif_pos hp]; exact (h1_ex p hp).choose_spec.1.1
  have ht1_eq : ∀ p ∈ Set.Icc L R, phi .mid 0 p (t1 p) = -1 := fun p hp => by
    have h0 : F1 p (t1 p) = 0 := by simp only [t1, dif_pos hp]; exact (h1_ex p hp).choose_spec.1.2
    have h1 : phi .mid 0 p (t1 p) + 1 = 0 := (mul_eq_zero.1 h0).resolve_left (ne_of_gt (Real.exp_pos _))
    linarith
  have ht1_cont : ContinuousOn t1 (Set.Icc L R) :=
    continuousOn_root_anti hF1_cont (fun p _ => strictAnti_w_mid_add (le_of_lt dL.h01) (le_of_lt dR.h1a))
      ht1_mem (fun p hp => by simp [F1, ht1_eq p hp])
  -- Step 2: Unique continuous root `t2(p) ∈ [dR.t2, dL.t2]` of `exp(9 t)*(phi .neg (t1 p) (-1) t + 1) = 0`.
  let F2 : ℝ → ℝ → ℝ := fun u t => Real.exp (9 * t) * (phi .neg u (-1) t + 1)
  have hF2_cont : Continuous (fun q : ℝ × ℝ => F2 q.1 q.2) := by
    have h1 : Continuous (fun q : ℝ × ℝ => Real.exp (9 * q.2)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_snd)
    have h2 : Continuous (fun q : ℝ × ℝ => phi .neg q.1 (-1) q.2 + 1) :=
      ((continuous_phi_all .neg).comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))).add continuous_const
    exact h1.mul h2
  have h2_ex : ∀ u ∈ Set.Icc dL.t1 dR.t1, ∃! r, r ∈ Set.Icc dR.t2 dL.t2 ∧ F2 u r = 0 := by
    intro u hu
    apply exists_unique_root_mono ht2_le
    · intro t _; exact (hF2_cont.comp (continuous_const.prodMk continuous_id)).continuousAt.continuousWithinAt
    · exact strictMono_w_neg_add (le_of_lt dR.ha2) (le_of_lt dL.h2p)
    · -- At `dR.t2`: `phi .neg u (-1) dR.t1 ≤ -1`, so `phi .neg u (-1) dR.t2 ≤ phi .neg dR.t1 (-1) dR.t2 = -1`!
      have hmid : phi .neg u (-1) dR.t1 ≤ -1 := by
        have hanti : AntitoneOn (fun s => Real.exp (9 * s) * (phi .neg u (-1) s + 1)) (Set.Icc u dR.t1) :=
          antitoneOn_of_deriv_nonpos (convex_Icc _ _)
            (fun s _ => (hasDerivAt_w_neg_add u (-1) s).continuousAt.continuousWithinAt)
            (fun s _ => (hasDerivAt_w_neg_add u (-1) s).differentiableAt.differentiableWithinAt)
            (fun s hs => by
              rw [(hasDerivAt_w_neg_add u (-1) s).deriv]
              have hs' := interior_subset hs
              exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
                (sin_sub_nonpos_on_Icc (by linarith [dL.h01, hu.1, hs'.1]) (le_trans hs'.2 (le_of_lt dR.h1a))))
        have hle := hanti ⟨le_rfl, hu.2⟩ ⟨hu.2, le_rfl⟩ hu.2
        simp only [phi_self, neg_add_cancel, mul_zero] at hle
        have := nonpos_of_mul_nonpos_right hle (Real.exp_pos _)
        linarith
      have hle2 : phi .neg u (-1) dR.t2 ≤ -1 :=
        calc phi .neg u (-1) dR.t2
            = phi .neg dR.t1 (phi .neg u (-1) dR.t1) dR.t2 := (phi_flow .neg u dR.t1 (-1) dR.t2).symm
          _ ≤ phi .neg dR.t1 (-1) dR.t2 := phi_mono_x0 .neg dR.t1 dR.t2 hmid
          _ = -1 := dR.heq2
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith)
    · -- At `dL.t2`: `phi .neg dL.t1 (-1) u ≤ -1`, so `phi .neg dL.t1 (-1) dL.t2 ≤ phi .neg u (-1) dL.t2`!
      have hmid : phi .neg dL.t1 (-1) u ≤ -1 :=
        phi_neg_le_neg_one_of_Icc (le_of_lt dL.h01) (le_of_lt dL.h1a) (le_of_lt dL.ha2) (le_of_lt dL.h2p)
          (by simp [phi_self]) (by linarith [dL.heq2]) u ⟨hu.1, by linarith [hu.2, dR.h1a, dL.ha2]⟩
      have hge2 : -1 ≤ phi .neg u (-1) dL.t2 :=
        calc (-1 : ℝ) = phi .neg dL.t1 (-1) dL.t2 := dL.heq2.symm
          _ = phi .neg u (phi .neg dL.t1 (-1) u) dL.t2 := (phi_flow .neg dL.t1 u (-1) dL.t2).symm
          _ ≤ phi .neg u (-1) dL.t2 := phi_mono_x0 .neg u dL.t2 hmid
      exact mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith)
  let t2u : ℝ → ℝ := fun u => if hu : u ∈ Set.Icc dL.t1 dR.t1 then (h2_ex u hu).choose else dR.t2
  have ht2u_mem : ∀ u ∈ Set.Icc dL.t1 dR.t1, t2u u ∈ Set.Icc dR.t2 dL.t2 := fun u hu => by
    simp only [t2u, dif_pos hu]; exact (h2_ex u hu).choose_spec.1.1
  have ht2u_eq : ∀ u ∈ Set.Icc dL.t1 dR.t1, phi .neg u (-1) (t2u u) = -1 := fun u hu => by
    have h0 : F2 u (t2u u) = 0 := by simp only [t2u, dif_pos hu]; exact (h2_ex u hu).choose_spec.1.2
    have h1 : phi .neg u (-1) (t2u u) + 1 = 0 := (mul_eq_zero.1 h0).resolve_left (ne_of_gt (Real.exp_pos _))
    linarith
  have ht2u_cont : ContinuousOn t2u (Set.Icc dL.t1 dR.t1) :=
    continuousOn_root_mono hF2_cont (fun u _ => strictMono_w_neg_add (le_of_lt dR.ha2) (le_of_lt dL.h2p))
      ht2u_mem (fun u hu => by simp [F2, ht2u_eq u hu])
  let t2 : ℝ → ℝ := fun p => t2u (t1 p)
  have ht2_cont : ContinuousOn t2 (Set.Icc L R) := ht2u_cont.comp ht1_cont ht1_mem
  -- Step 3: Unique continuous root `t3(u) ∈ [dR.t3, dL.t3]` for `u ∈ [dR.t2, dL.t2]`.
  let F3 : ℝ → ℝ → ℝ := fun u t => Real.exp (-(3 / 2) * t) * (phi .mid u (-1) t - 1)
  have hF3_cont : Continuous (fun q : ℝ × ℝ => F3 q.1 q.2) := by
    have h1 : Continuous (fun q : ℝ × ℝ => Real.exp (-(3 / 2) * q.2)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_snd)
    have h2 : Continuous (fun q : ℝ × ℝ => phi .mid q.1 (-1) q.2 - 1) :=
      ((continuous_phi_all .mid).comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))).sub continuous_const
    exact h1.mul h2
  have h3_ex : ∀ u ∈ Set.Icc dR.t2 dL.t2, ∃! r, r ∈ Set.Icc dR.t3 dL.t3 ∧ F3 u r = 0 := by
    intro u hu
    apply exists_unique_root_mono ht3_le
    · intro t _; exact (hF3_cont.comp (continuous_const.prodMk continuous_id)).continuousAt.continuousWithinAt
    · exact strictMono_w_mid_sub (by linarith [dR.hp3, Real.pi_pos]) (le_of_lt dL.h3a)
    · have hmid : -1 ≤ phi .mid dR.t2 (-1) u :=
        phi_mid_ge_neg_one_of_Icc_mid (le_of_lt dR.ha2) (le_of_lt dL.h2p) (by simp [phi_self]) u hu
      have hle3 : phi .mid u (-1) dR.t3 ≤ 1 :=
        calc phi .mid u (-1) dR.t3
            ≤ phi .mid u (phi .mid dR.t2 (-1) u) dR.t3 := phi_mono_x0 .mid u dR.t3 hmid
          _ = phi .mid dR.t2 (-1) dR.t3 := phi_flow .mid dR.t2 u (-1) dR.t3
          _ = 1 := dR.heq3
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith)
    · have hmid : -1 ≤ phi .mid u (-1) dL.t2 :=
        phi_mid_ge_neg_one_of_Icc_mid (by linarith [dR.ha2, hu.1]) (le_of_lt dL.h2p)
          (by simp [phi_self]) dL.t2 ⟨hu.2, le_rfl⟩
      have hge3 : 1 ≤ phi .mid u (-1) dL.t3 :=
        calc (1 : ℝ) = phi .mid dL.t2 (-1) dL.t3 := dL.heq3.symm
          _ ≤ phi .mid dL.t2 (phi .mid u (-1) dL.t2) dL.t3 := phi_mono_x0 .mid dL.t2 dL.t3 hmid
          _ = phi .mid u (-1) dL.t3 := phi_flow .mid u dL.t2 (-1) dL.t3
      exact mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith)
  let t3u : ℝ → ℝ := fun u => if hu : u ∈ Set.Icc dR.t2 dL.t2 then (h3_ex u hu).choose else dR.t3
  have ht3u_mem : ∀ u ∈ Set.Icc dR.t2 dL.t2, t3u u ∈ Set.Icc dR.t3 dL.t3 := fun u hu => by
    simp only [t3u, dif_pos hu]; exact (h3_ex u hu).choose_spec.1.1
  have ht3u_eq : ∀ u ∈ Set.Icc dR.t2 dL.t2, phi .mid u (-1) (t3u u) = 1 := fun u hu => by
    have h0 : F3 u (t3u u) = 0 := by simp only [t3u, dif_pos hu]; exact (h3_ex u hu).choose_spec.1.2
    have h1 : phi .mid u (-1) (t3u u) - 1 = 0 := (mul_eq_zero.1 h0).resolve_left (ne_of_gt (Real.exp_pos _))
    linarith
  have ht3u_cont : ContinuousOn t3u (Set.Icc dR.t2 dL.t2) :=
    continuousOn_root_mono hF3_cont
      (fun u _ => strictMono_w_mid_sub (by linarith [dR.hp3, Real.pi_pos]) (le_of_lt dL.h3a))
      ht3u_mem (fun u hu => by simp [F3, ht3u_eq u hu])
  let t3 : ℝ → ℝ := fun p => t3u (t2 p)
  have ht3_cont : ContinuousOn t3 (Set.Icc L R) :=
    ht3u_cont.comp ht2_cont (fun p hp => ht2u_mem (t1 p) (ht1_mem p hp))
  -- Step 4: Unique continuous root `t4(u) ∈ [dL.t4, dR.t4]` for `u ∈ [dR.t3, dL.t3]`.
  let F4 : ℝ → ℝ → ℝ := fun u t => Real.exp (9 * t) * (phi .pos u 1 t - 1)
  have hF4_cont : Continuous (fun q : ℝ × ℝ => F4 q.1 q.2) := by
    have h1 : Continuous (fun q : ℝ × ℝ => Real.exp (9 * q.2)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_snd)
    have h2 : Continuous (fun q : ℝ × ℝ => phi .pos q.1 1 q.2 - 1) :=
      ((continuous_phi_all .pos).comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))).sub continuous_const
    exact h1.mul h2
  have h4_ex : ∀ u ∈ Set.Icc dR.t3 dL.t3, ∃! r, r ∈ Set.Icc dL.t4 dR.t4 ∧ F4 u r = 0 := by
    intro u hu
    apply exists_unique_root_anti ht4_le
    · intro t _; exact (hF4_cont.comp (continuous_const.prodMk continuous_id)).continuousAt.continuousWithinAt
    · exact strictAnti_w_pos_sub (le_of_lt dL.ha4) (le_of_lt dR.h4p)
    · have hmid : 1 ≤ phi .pos u 1 dL.t3 := by
        have hmono : MonotoneOn (fun s => Real.exp (9 * s) * (phi .pos u 1 s - 1)) (Set.Icc u dL.t3) :=
          monotoneOn_of_deriv_nonneg (convex_Icc _ _)
            (fun s _ => (hasDerivAt_w_pos_sub u 1 s).continuousAt.continuousWithinAt)
            (fun s _ => (hasDerivAt_w_pos_sub u 1 s).differentiableAt.differentiableWithinAt)
            (fun s hs => by
              rw [(hasDerivAt_w_pos_sub u 1 s).deriv]
              have hs' := interior_subset hs
              exact mul_nonneg (le_of_lt (Real.exp_pos _))
                (sin_add_nonneg_before (by linarith [dR.hp3, Real.pi_pos, hu.1, hs'.1]) (le_trans hs'.2 (le_of_lt dL.h3a))))
        have hle := hmono ⟨le_rfl, hu.2⟩ ⟨hu.2, le_rfl⟩ hu.2
        simp only [phi_self, sub_self, mul_zero] at hle
        have := nonneg_of_mul_nonneg_right hle (Real.exp_pos _)
        linarith
      have hge4 : 1 ≤ phi .pos u 1 dL.t4 :=
        calc (1 : ℝ) = phi .pos dL.t3 1 dL.t4 := dL.heq4.symm
          _ ≤ phi .pos dL.t3 (phi .pos u 1 dL.t3) dL.t4 := phi_mono_x0 .pos dL.t3 dL.t4 hmid
          _ = phi .pos u 1 dL.t4 := phi_flow .pos u dL.t3 1 dL.t4
      exact mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith)
    · have hmid : 1 ≤ phi .pos dR.t3 1 u :=
        phi_pos_ge_one_of_Icc (by linarith [dR.hp3, Real.pi_pos]) (le_of_lt dR.h3a) (le_of_lt dR.ha4)
          (le_of_lt dR.h4p) (by simp [phi_self]) (by linarith [dR.heq4]) u
          ⟨hu.1, by linarith [hu.2, dL.h3a, dR.ha4]⟩
      have hle4 : phi .pos u 1 dR.t4 ≤ 1 :=
        calc phi .pos u 1 dR.t4
            ≤ phi .pos u (phi .pos dR.t3 1 u) dR.t4 := phi_mono_x0 .pos u dR.t4 hmid
          _ = phi .pos dR.t3 1 dR.t4 := phi_flow .pos dR.t3 u 1 dR.t4
          _ = 1 := dR.heq4
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith)
  let t4u : ℝ → ℝ := fun u => if hu : u ∈ Set.Icc dR.t3 dL.t3 then (h4_ex u hu).choose else dL.t4
  have ht4u_mem : ∀ u ∈ Set.Icc dR.t3 dL.t3, t4u u ∈ Set.Icc dL.t4 dR.t4 := fun u hu => by
    simp only [t4u, dif_pos hu]; exact (h4_ex u hu).choose_spec.1.1
  have ht4u_eq : ∀ u ∈ Set.Icc dR.t3 dL.t3, phi .pos u 1 (t4u u) = 1 := fun u hu => by
    have h0 : F4 u (t4u u) = 0 := by simp only [t4u, dif_pos hu]; exact (h4_ex u hu).choose_spec.1.2
    have h1 : phi .pos u 1 (t4u u) - 1 = 0 := (mul_eq_zero.1 h0).resolve_left (ne_of_gt (Real.exp_pos _))
    linarith
  have ht4u_cont : ContinuousOn t4u (Set.Icc dR.t3 dL.t3) :=
    continuousOn_root_anti hF4_cont (fun u _ => strictAnti_w_pos_sub (le_of_lt dL.ha4) (le_of_lt dR.h4p))
      ht4u_mem (fun u hu => by simp [F4, ht4u_eq u hu])
  let t4 : ℝ → ℝ := fun p => t4u (t3 p)
  have ht4_cont : ContinuousOn t4 (Set.Icc L R) :=
    ht4u_cont.comp ht3_cont (fun p hp => ht3u_mem (t2 p) (ht2u_mem (t1 p) (ht1_mem p hp)))
  -- Assemble the family `X p := sol4 p (t1 p) (t2 p) (t3 p) (t4 p)`!
  let X : ℝ → ℝ → ℝ := fun p => sol4 p (t1 p) (t2 p) (t3 p) (t4 p)
  have hX_end_bounds : ∀ p ∈ Set.Icc L R,
      -1 ≤ phi .mid (t4 p) 1 (2 * Real.pi) ∧ phi .mid (t4 p) 1 (2 * Real.pi) ≤ 1 := by
    intro p hp
    have h4m : t4 p ∈ Set.Icc dL.t4 dR.t4 := ht4u_mem (t3 p) (ht3u_mem (t2 p) (ht2u_mem (t1 p) (ht1_mem p hp)))
    have hle1 : phi .mid dL.t4 1 (t4 p) ≤ 1 :=
      phi_mid_le_one_of_Icc_tail (le_of_lt dL.ha4) (le_of_lt dL.h4p) (by linarith [alpha_pos]) le_rfl
        (by simp [phi_self]) dL.hend_hi (t4 p) ⟨h4m.1, by linarith [h4m.2, dR.h4p, alpha_pos]⟩
    have hge1 : phi .mid (t4 p) 1 dR.t4 ≤ 1 := by
      have hanti : AntitoneOn (fun s => Real.exp (-(3 / 2) * s) * (phi .mid (t4 p) 1 s - 1))
          (Set.Icc (t4 p) dR.t4) :=
        antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (fun s _ => (hasDerivAt_w_mid_sub (t4 p) 1 s).continuousAt.continuousWithinAt)
          (fun s _ => (hasDerivAt_w_mid_sub (t4 p) 1 s).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [(hasDerivAt_w_mid_sub (t4 p) 1 s).deriv]
            have hs' := interior_subset hs
            exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
              (sin_add_nonpos_on_Icc (by linarith [dL.ha4, h4m.1, hs'.1]) (le_trans hs'.2 (le_of_lt dR.h4p))))
      have hle := hanti ⟨le_rfl, h4m.2⟩ ⟨h4m.2, le_rfl⟩ h4m.2
      simp only [phi_self, sub_self, mul_zero] at hle
      have := nonpos_of_mul_nonpos_right hle (Real.exp_pos _)
      linarith
    have hlow : phi .mid dL.t4 1 (2 * Real.pi) ≤ phi .mid (t4 p) 1 (2 * Real.pi) := by
      rw [← phi_flow .mid dL.t4 (t4 p) 1 (2 * Real.pi)]
      exact phi_mono_x0 .mid (t4 p) (2 * Real.pi) hle1
    have hup : phi .mid (t4 p) 1 (2 * Real.pi) ≤ phi .mid dR.t4 1 (2 * Real.pi) := by
      rw [← phi_flow .mid (t4 p) dR.t4 1 (2 * Real.pi)]
      exact phi_mono_x0 .mid dR.t4 (2 * Real.pi) hge1
    exact ⟨le_trans dL.hend_lo hlow, le_trans hup dR.hend_hi⟩
  have hX_all : ∀ p ∈ Set.Icc L R,
      IsSolOn (X p) 0 (2 * Real.pi) ∧
      (∀ t ∈ Set.Icc 0 (t1 p), -1 ≤ X p t ∧ X p t ≤ 1) ∧
      (∀ t ∈ Set.Icc (t1 p) (t2 p), X p t ≤ -1) ∧
      (∀ t ∈ Set.Icc (t2 p) (t3 p), -1 ≤ X p t ∧ X p t ≤ 1) ∧
      (∀ t ∈ Set.Icc (t3 p) (t4 p), 1 ≤ X p t) ∧
      (∀ t ∈ Set.Icc (t4 p) (2 * Real.pi), -1 ≤ X p t ∧ X p t ≤ 1) := by
    intro p hp
    have h1m := ht1_mem p hp
    have h2m := ht2u_mem (t1 p) h1m
    have h3m := ht3u_mem (t2 p) h2m
    have h4m := ht4u_mem (t3 p) h3m
    exact isSolOn_sol4 (lt_of_lt_of_le dL.h01 h1m.1) (lt_of_le_of_lt h1m.2 dR.h1a)
      (lt_of_lt_of_le dR.ha2 h2m.1) (lt_of_le_of_lt h2m.2 dL.h2p)
      (lt_of_lt_of_le dR.hp3 h3m.1) (lt_of_le_of_lt h3m.2 dL.h3a)
      (lt_of_lt_of_le dL.ha4 h4m.1) (lt_of_le_of_lt h4m.2 dR.h4p)
      (ht1_eq p hp) (ht2u_eq (t1 p) h1m) (ht3u_eq (t2 p) h2m) (ht4u_eq (t3 p) h3m)
      (hX_end_bounds p hp).1 (hX_end_bounds p hp).2
  have hX0 : ∀ p ∈ Set.Icc L R, X p 0 = p := fun p hp => by
    have h1m := ht1_mem p hp
    simp [X, sol4, le_of_lt (lt_of_lt_of_le dL.h01 h1m.1), phi_self]
  have hX_2pi : ∀ p ∈ Set.Icc L R, X p (2 * Real.pi) = phi .mid (t4 p) 1 (2 * Real.pi) := by
    intro p hp
    have h1m := ht1_mem p hp; have h2m := ht2u_mem (t1 p) h1m
    have h3m := ht3u_mem (t2 p) h2m; have h4m := ht4u_mem (t3 p) h3m
    have ha0 := alpha_pos; have ha_pi := alpha_lt_pi_div_two
    have hn1 : ¬ 2 * Real.pi ≤ t1 p := by linarith [h1m.2, dR.h1a]
    have hn2 : ¬ 2 * Real.pi ≤ t2 p := by linarith [h2m.2, dL.h2p]
    have hn3 : ¬ 2 * Real.pi ≤ t3 p := by linarith [h3m.2, dL.h3a]
    have hn4 : ¬ 2 * Real.pi ≤ t4 p := by linarith [h4m.2, dR.h4p]
    simp [X, sol4, hn1, hn2, hn3, hn4]
  have hXL_eq : ∀ t ∈ Set.Icc 0 (2 * Real.pi), X L t = sol4 L dL.t1 dL.t2 dL.t3 dL.t4 t :=
    ode_unique (by positivity) (hX_all L ⟨le_rfl, le_of_lt hLR⟩).1 hsolL.1
      (by rw [hX0 L ⟨le_rfl, le_of_lt hLR⟩, hL0])
  have hXR_eq : ∀ t ∈ Set.Icc 0 (2 * Real.pi), X R t = sol4 R dR.t1 dR.t2 dR.t3 dR.t4 t :=
    ode_unique (by positivity) (hX_all R ⟨le_of_lt hLR, le_rfl⟩).1 hsolR.1
      (by rw [hX0 R ⟨le_of_lt hLR, le_rfl⟩, hR0])
  refine ⟨X, fun p hp => ⟨(hX_all p hp).1, hX0 p hp⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hXL_eq (2 * Real.pi) ⟨by positivity, le_rfl⟩]
    have ha0 := alpha_pos; have ha_pi := alpha_lt_pi_div_two
    simp [sol4, show ¬ 2 * Real.pi ≤ dL.t1 by linarith [dL.h1a],
      show ¬ 2 * Real.pi ≤ dL.t2 by linarith [dL.h2p],
      show ¬ 2 * Real.pi ≤ dL.t3 by linarith [dL.h3a],
      show ¬ 2 * Real.pi ≤ dL.t4 by linarith [dL.h4p]]
  · rw [hXR_eq (2 * Real.pi) ⟨by positivity, le_rfl⟩]
    have ha0 := alpha_pos; have ha_pi := alpha_lt_pi_div_two
    simp [sol4, show ¬ 2 * Real.pi ≤ dR.t1 by linarith [dR.h1a],
      show ¬ 2 * Real.pi ≤ dR.t2 by linarith [dR.h2p],
      show ¬ 2 * Real.pi ≤ dR.t3 by linarith [dR.h3a],
      show ¬ 2 * Real.pi ≤ dR.t4 by linarith [dR.h4p]]
  · rw [hXL_eq Real.pi ⟨le_of_lt Real.pi_pos, by linarith [Real.pi_pos]⟩]
    have ha0 := alpha_pos; have ha_pi := alpha_lt_pi_div_two
    simp [sol4, show ¬ Real.pi ≤ dL.t1 by linarith [dL.h1a],
      show ¬ Real.pi ≤ dL.t2 by linarith [dL.h2p], le_of_lt dL.hp3]
  · have hc1 : ContinuousOn (fun p => phi .mid (t4 p) 1 (2 * Real.pi) - p) (Set.Icc L R) :=
      ((continuous_phi_all .mid).comp_continuousOn
        (ht4_cont.prodMk (continuousOn_const.prodMk continuousOn_const))).sub continuousOn_id
    exact hc1.congr (fun p hp => by rw [hX_2pi p hp])
  · intro p hp t ht
    have h1m := ht1_mem p hp; have h2m := ht2u_mem (t1 p) h1m
    exact (hX_all p hp).2.2.1 t ⟨le_trans h1m.2 ht.1, le_trans ht.2 h2m.1⟩
  · intro p hp t ht
    have h1m := ht1_mem p hp; have h2m := ht2u_mem (t1 p) h1m
    have h3m := ht3u_mem (t2 p) h2m; have h4m := ht4u_mem (t3 p) h3m
    exact (hX_all p hp).2.2.2.2.1 t ⟨le_trans h3m.2 ht.1, le_trans ht.2 h4m.1⟩
  · intro p hp t ht
    have h1m := ht1_mem p hp
    exact (hX_all p hp).2.1 t ⟨ht.1, le_trans ht.2 h1m.1⟩
  · intro p hp t ht
    have h1m := ht1_mem p hp; have h2m := ht2u_mem (t1 p) h1m; have h3m := ht3u_mem (t2 p) h2m
    exact (hX_all p hp).2.2.2.1 t ⟨le_trans h2m.2 ht.1, le_trans ht.2 h3m.1⟩
  · intro p hp t ht
    have h1m := ht1_mem p hp; have h2m := ht2u_mem (t1 p) h1m
    have h3m := ht3u_mem (t2 p) h2m; have h4m := ht4u_mem (t3 p) h3m
    exact (hX_all p hp).2.2.2.2.2 t ⟨le_trans h4m.2 ht.1, ht.2⟩

/-- Continuous 2-event family sandwiched between two 2-event endpoint solutions `L < R`. -/
private lemma build_two_event_family {L R : ℝ} (hLR : L < R)
    (dL : TwoEvData L) (dR : TwoEvData R) :
    ∃ (X : ℝ → ℝ → ℝ),
      (∀ p ∈ Set.Icc L R, IsSolOn (X p) 0 (2 * Real.pi) ∧ X p 0 = p) ∧
      (X L (2 * Real.pi) = phi .mid dL.t4 1 (2 * Real.pi)) ∧
      (X R (2 * Real.pi) = phi .mid dR.t4 1 (2 * Real.pi)) ∧
      ContinuousOn (fun p => X p (2 * Real.pi) - p) (Set.Icc L R) ∧
      (∀ p ∈ Set.Icc L R, ∀ t ∈ Set.Icc dL.t3 dL.t4, 1 ≤ X p t) := by
  have hpi := Real.pi_pos; have ha0 := alpha_pos; have ha_pi := alpha_lt_pi_div_two
  have hsolL := isSolOn_sol2 dL.hp3 dL.h3a dL.ha4 dL.h4p dL.hmin_alpha
    dL.heq3 dL.heq4 dL.hend_lo dL.hend_hi
  have hsolR := isSolOn_sol2 dR.hp3 dR.h3a dR.ha4 dR.h4p dR.hmin_alpha
    dR.heq3 dR.heq4 dR.hend_lo dR.hend_hi
  have hL0 : sol2 L dL.t3 dL.t4 0 = L := by simp [sol2, show (0 : ℝ) ≤ dL.t3 by linarith [dL.hp3], phi_self]
  have hR0 : sol2 R dR.t3 dR.t4 0 = R := by simp [sol2, show (0 : ℝ) ≤ dR.t3 by linarith [dR.hp3], phi_self]
  have hLR_ord : ∀ t ∈ Set.Icc 0 (2 * Real.pi),
      sol2 L dL.t3 dL.t4 t < sol2 R dR.t3 dR.t4 t :=
    ode_strict_order (by positivity) hsolL.1 hsolR.1 (by rw [hL0, hR0]; exact hLR)
  have ht3_le : dR.t3 ≤ dL.t3 := by
    by_contra hlt; push Not at hlt
    have h1 := hLR_ord dL.t3 ⟨by linarith [dL.hp3], by linarith [dL.h3a]⟩
    have hL3 : sol2 L dL.t3 dL.t4 dL.t3 = 1 := by simp [sol2, dL.heq3]
    have hR3 : sol2 R dR.t3 dR.t4 dL.t3 ≤ 1 :=
      (hsolR.2.1 dL.t3 ⟨by linarith [dL.hp3, Real.pi_pos], le_of_lt hlt⟩).2
    linarith
  have ht4_le : dL.t4 ≤ dR.t4 := by
    by_contra hlt; push Not at hlt
    have h1 := hLR_ord dR.t4 ⟨by linarith [dR.ha4, Real.pi_pos, alpha_pos], by linarith [dR.h4p, alpha_pos]⟩
    have hR4 : sol2 R dR.t3 dR.t4 dR.t4 = 1 := by
      simp [sol2, show ¬ dR.t4 ≤ dR.t3 by linarith [dR.h3a, dR.ha4], dR.heq4]
    have hL4 : 1 ≤ sol2 L dL.t3 dL.t4 dR.t4 :=
      hsolL.2.2.1 dR.t4 ⟨by linarith [dL.h3a, dR.ha4], le_of_lt hlt⟩
    linarith
  -- Step 1: Unique continuous root `t3(p) ∈ [dR.t3, dL.t3]`.
  let F3 : ℝ → ℝ → ℝ := fun p t => Real.exp (-(3 / 2) * t) * (phi .mid 0 p t - 1)
  have hF3_cont : Continuous (fun q : ℝ × ℝ => F3 q.1 q.2) := by
    have h1 : Continuous (fun q : ℝ × ℝ => Real.exp (-(3 / 2) * q.2)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_snd)
    have h2 : Continuous (fun q : ℝ × ℝ => phi .mid 0 q.1 q.2 - 1) :=
      ((continuous_phi_all .mid).comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))).sub continuous_const
    exact h1.mul h2
  have h3_ex : ∀ p ∈ Set.Icc L R, ∃! r, r ∈ Set.Icc dR.t3 dL.t3 ∧ F3 p r = 0 := by
    intro p hp
    apply exists_unique_root_mono ht3_le
    · intro t _; exact (hF3_cont.comp (continuous_const.prodMk continuous_id)).continuousAt.continuousWithinAt
    · exact strictMono_w_mid_sub (by linarith [dR.hp3, Real.pi_pos]) (le_of_lt dL.h3a)
    · have : phi .mid 0 p dR.t3 ≤ 1 := by rw [← dR.heq3]; exact phi_mono_x0 .mid 0 dR.t3 hp.2
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith)
    · have : 1 ≤ phi .mid 0 p dL.t3 := by rw [← dL.heq3]; exact phi_mono_x0 .mid 0 dL.t3 hp.1
      exact mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith)
  let t3 : ℝ → ℝ := fun p => if hp : p ∈ Set.Icc L R then (h3_ex p hp).choose else dR.t3
  have ht3_mem : ∀ p ∈ Set.Icc L R, t3 p ∈ Set.Icc dR.t3 dL.t3 := fun p hp => by
    simp only [t3, dif_pos hp]; exact (h3_ex p hp).choose_spec.1.1
  have ht3_eq : ∀ p ∈ Set.Icc L R, phi .mid 0 p (t3 p) = 1 := fun p hp => by
    have h0 : F3 p (t3 p) = 0 := by simp only [t3, dif_pos hp]; exact (h3_ex p hp).choose_spec.1.2
    have h1 : phi .mid 0 p (t3 p) - 1 = 0 := (mul_eq_zero.1 h0).resolve_left (ne_of_gt (Real.exp_pos _))
    linarith
  have ht3_cont : ContinuousOn t3 (Set.Icc L R) :=
    continuousOn_root_mono hF3_cont
      (fun p _ => strictMono_w_mid_sub (by linarith [dR.hp3, Real.pi_pos]) (le_of_lt dL.h3a))
      ht3_mem (fun p hp => by simp [F3, ht3_eq p hp])
  -- Step 2: Unique continuous root `t4(u) ∈ [dL.t4, dR.t4]`.
  let F4 : ℝ → ℝ → ℝ := fun u t => Real.exp (9 * t) * (phi .pos u 1 t - 1)
  have hF4_cont : Continuous (fun q : ℝ × ℝ => F4 q.1 q.2) := by
    have h1 : Continuous (fun q : ℝ × ℝ => Real.exp (9 * q.2)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_snd)
    have h2 : Continuous (fun q : ℝ × ℝ => phi .pos q.1 1 q.2 - 1) :=
      ((continuous_phi_all .pos).comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))).sub continuous_const
    exact h1.mul h2
  have h4_ex : ∀ u ∈ Set.Icc dR.t3 dL.t3, ∃! r, r ∈ Set.Icc dL.t4 dR.t4 ∧ F4 u r = 0 := by
    intro u hu
    apply exists_unique_root_anti ht4_le
    · intro t _; exact (hF4_cont.comp (continuous_const.prodMk continuous_id)).continuousAt.continuousWithinAt
    · exact strictAnti_w_pos_sub (le_of_lt dL.ha4) (le_of_lt dR.h4p)
    · have hmid : 1 ≤ phi .pos u 1 dL.t3 := by
        have hmono : MonotoneOn (fun s => Real.exp (9 * s) * (phi .pos u 1 s - 1)) (Set.Icc u dL.t3) :=
          monotoneOn_of_deriv_nonneg (convex_Icc _ _)
            (fun s _ => (hasDerivAt_w_pos_sub u 1 s).continuousAt.continuousWithinAt)
            (fun s _ => (hasDerivAt_w_pos_sub u 1 s).differentiableAt.differentiableWithinAt)
            (fun s hs => by
              rw [(hasDerivAt_w_pos_sub u 1 s).deriv]
              have hs' := interior_subset hs
              exact mul_nonneg (le_of_lt (Real.exp_pos _))
                (sin_add_nonneg_before (by linarith [dR.hp3, Real.pi_pos, hu.1, hs'.1]) (le_trans hs'.2 (le_of_lt dL.h3a))))
        have hle := hmono ⟨le_rfl, hu.2⟩ ⟨hu.2, le_rfl⟩ hu.2
        simp only [phi_self, sub_self, mul_zero] at hle
        have := nonneg_of_mul_nonneg_right hle (Real.exp_pos _)
        linarith
      have hge4 : 1 ≤ phi .pos u 1 dL.t4 :=
        calc (1 : ℝ) = phi .pos dL.t3 1 dL.t4 := dL.heq4.symm
          _ ≤ phi .pos dL.t3 (phi .pos u 1 dL.t3) dL.t4 := phi_mono_x0 .pos dL.t3 dL.t4 hmid
          _ = phi .pos u 1 dL.t4 := phi_flow .pos u dL.t3 1 dL.t4
      exact mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith)
    · have hmid : 1 ≤ phi .pos dR.t3 1 u :=
        phi_pos_ge_one_of_Icc (by linarith [dR.hp3, Real.pi_pos]) (le_of_lt dR.h3a) (le_of_lt dR.ha4)
          (le_of_lt dR.h4p) (by simp [phi_self]) (by linarith [dR.heq4]) u
          ⟨hu.1, by linarith [hu.2, dL.h3a, dR.ha4]⟩
      have hle4 : phi .pos u 1 dR.t4 ≤ 1 :=
        calc phi .pos u 1 dR.t4
            ≤ phi .pos u (phi .pos dR.t3 1 u) dR.t4 := phi_mono_x0 .pos u dR.t4 hmid
          _ = phi .pos dR.t3 1 dR.t4 := phi_flow .pos dR.t3 u 1 dR.t4
          _ = 1 := dR.heq4
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith)
  let t4u : ℝ → ℝ := fun u => if hu : u ∈ Set.Icc dR.t3 dL.t3 then (h4_ex u hu).choose else dL.t4
  have ht4u_mem : ∀ u ∈ Set.Icc dR.t3 dL.t3, t4u u ∈ Set.Icc dL.t4 dR.t4 := fun u hu => by
    simp only [t4u, dif_pos hu]; exact (h4_ex u hu).choose_spec.1.1
  have ht4u_eq : ∀ u ∈ Set.Icc dR.t3 dL.t3, phi .pos u 1 (t4u u) = 1 := fun u hu => by
    have h0 : F4 u (t4u u) = 0 := by simp only [t4u, dif_pos hu]; exact (h4_ex u hu).choose_spec.1.2
    have h1 : phi .pos u 1 (t4u u) - 1 = 0 := (mul_eq_zero.1 h0).resolve_left (ne_of_gt (Real.exp_pos _))
    linarith
  have ht4u_cont : ContinuousOn t4u (Set.Icc dR.t3 dL.t3) :=
    continuousOn_root_anti hF4_cont (fun u _ => strictAnti_w_pos_sub (le_of_lt dL.ha4) (le_of_lt dR.h4p))
      ht4u_mem (fun u hu => by simp [F4, ht4u_eq u hu])
  let t4 : ℝ → ℝ := fun p => t4u (t3 p)
  have ht4_cont : ContinuousOn t4 (Set.Icc L R) := ht4u_cont.comp ht3_cont ht3_mem
  let X : ℝ → ℝ → ℝ := fun p => sol2 p (t3 p) (t4 p)
  have hX_end_bounds : ∀ p ∈ Set.Icc L R,
      -1 ≤ phi .mid (t4 p) 1 (2 * Real.pi) ∧ phi .mid (t4 p) 1 (2 * Real.pi) ≤ 1 := by
    intro p hp
    have h4m : t4 p ∈ Set.Icc dL.t4 dR.t4 := ht4u_mem (t3 p) (ht3_mem p hp)
    have hle1 : phi .mid dL.t4 1 (t4 p) ≤ 1 :=
      phi_mid_le_one_of_Icc_tail (le_of_lt dL.ha4) (le_of_lt dL.h4p) (by linarith [alpha_pos]) le_rfl
        (by simp [phi_self]) dL.hend_hi (t4 p) ⟨h4m.1, by linarith [h4m.2, dR.h4p, alpha_pos]⟩
    have hge1 : phi .mid (t4 p) 1 dR.t4 ≤ 1 := by
      have hanti : AntitoneOn (fun s => Real.exp (-(3 / 2) * s) * (phi .mid (t4 p) 1 s - 1))
          (Set.Icc (t4 p) dR.t4) :=
        antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (fun s _ => (hasDerivAt_w_mid_sub (t4 p) 1 s).continuousAt.continuousWithinAt)
          (fun s _ => (hasDerivAt_w_mid_sub (t4 p) 1 s).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [(hasDerivAt_w_mid_sub (t4 p) 1 s).deriv]
            have hs' := interior_subset hs
            exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
              (sin_add_nonpos_on_Icc (by linarith [dL.ha4, h4m.1, hs'.1]) (le_trans hs'.2 (le_of_lt dR.h4p))))
      have hle := hanti ⟨le_rfl, h4m.2⟩ ⟨h4m.2, le_rfl⟩ h4m.2
      simp only [phi_self, sub_self, mul_zero] at hle
      have := nonpos_of_mul_nonpos_right hle (Real.exp_pos _)
      linarith
    have hlow : phi .mid dL.t4 1 (2 * Real.pi) ≤ phi .mid (t4 p) 1 (2 * Real.pi) := by
      rw [← phi_flow .mid dL.t4 (t4 p) 1 (2 * Real.pi)]
      exact phi_mono_x0 .mid (t4 p) (2 * Real.pi) hle1
    have hup : phi .mid (t4 p) 1 (2 * Real.pi) ≤ phi .mid dR.t4 1 (2 * Real.pi) := by
      rw [← phi_flow .mid (t4 p) dR.t4 1 (2 * Real.pi)]
      exact phi_mono_x0 .mid dR.t4 (2 * Real.pi) hge1
    exact ⟨le_trans dL.hend_lo hlow, le_trans hup dR.hend_hi⟩
  have hX_all : ∀ p ∈ Set.Icc L R,
      IsSolOn (X p) 0 (2 * Real.pi) ∧
      (∀ t ∈ Set.Icc 0 (t3 p), -1 ≤ X p t ∧ X p t ≤ 1) ∧
      (∀ t ∈ Set.Icc (t3 p) (t4 p), 1 ≤ X p t) ∧
      (∀ t ∈ Set.Icc (t4 p) (2 * Real.pi), -1 ≤ X p t ∧ X p t ≤ 1) := by
    intro p hp
    have h3m := ht3_mem p hp; have h4m := ht4u_mem (t3 p) h3m
    have hmin_p : -1 ≤ phi .mid 0 p alpha := le_trans dL.hmin_alpha (phi_mono_x0 .mid 0 alpha hp.1)
    exact isSolOn_sol2 (lt_of_lt_of_le dR.hp3 h3m.1) (lt_of_le_of_lt h3m.2 dL.h3a)
      (lt_of_lt_of_le dL.ha4 h4m.1) (lt_of_le_of_lt h4m.2 dR.h4p)
      hmin_p (ht3_eq p hp) (ht4u_eq (t3 p) h3m) (hX_end_bounds p hp).1 (hX_end_bounds p hp).2
  have hX0 : ∀ p ∈ Set.Icc L R, X p 0 = p := fun p hp => by
    have h3m := ht3_mem p hp
    simp [X, sol2, show (0 : ℝ) ≤ t3 p by linarith [dR.hp3, Real.pi_pos, h3m.1], phi_self]
  have hX_2pi : ∀ p ∈ Set.Icc L R, X p (2 * Real.pi) = phi .mid (t4 p) 1 (2 * Real.pi) := by
    intro p hp
    have h3m := ht3_mem p hp; have h4m := ht4u_mem (t3 p) h3m
    have ha0 := alpha_pos; have ha_pi := alpha_lt_pi_div_two
    simp [X, sol2, show ¬ 2 * Real.pi ≤ t3 p by linarith [h3m.2, dL.h3a],
      show ¬ 2 * Real.pi ≤ t4 p by linarith [h4m.2, dR.h4p]]
  have hXL_eq := ode_unique (by positivity) (hX_all L ⟨le_rfl, le_of_lt hLR⟩).1 hsolL.1
    (by rw [hX0 L ⟨le_rfl, le_of_lt hLR⟩, hL0])
  have hXR_eq := ode_unique (by positivity) (hX_all R ⟨le_of_lt hLR, le_rfl⟩).1 hsolR.1
    (by rw [hX0 R ⟨le_of_lt hLR, le_rfl⟩, hR0])
  refine ⟨X, fun p hp => ⟨(hX_all p hp).1, hX0 p hp⟩, ?_, ?_, ?_, ?_⟩
  · rw [hXL_eq (2 * Real.pi) ⟨by positivity, le_rfl⟩]
    have ha0 := alpha_pos; have ha_pi := alpha_lt_pi_div_two
    simp [sol2, show ¬ 2 * Real.pi ≤ dL.t3 by linarith [dL.h3a],
      show ¬ 2 * Real.pi ≤ dL.t4 by linarith [dL.h4p]]
  · rw [hXR_eq (2 * Real.pi) ⟨by positivity, le_rfl⟩]
    have ha0 := alpha_pos; have ha_pi := alpha_lt_pi_div_two
    simp [sol2, show ¬ 2 * Real.pi ≤ dR.t3 by linarith [dR.h3a],
      show ¬ 2 * Real.pi ≤ dR.t4 by linarith [dR.h4p]]
  · have hc1 : ContinuousOn (fun p => phi .mid (t4 p) 1 (2 * Real.pi) - p) (Set.Icc L R) :=
      ((continuous_phi_all .mid).comp_continuousOn
        (ht4_cont.prodMk (continuousOn_const.prodMk continuousOn_const))).sub continuousOn_id
    exact hc1.congr (fun p hp => by rw [hX_2pi p hp])
  · intro p hp t ht
    have h3m := ht3_mem p hp; have h4m := ht4u_mem (t3 p) h3m
    exact (hX_all p hp).2.2.1 t ⟨le_trans h3m.2 ht.1, le_trans ht.2 h4m.1⟩

/-- Existence and isolation of a unique limit cycle from a strictly monotone continuous Poincare family. -/
private lemma limitCycle_of_strictAnti {L R : ℝ} {X : ℝ → ℝ → ℝ} (hLR : L < R)
    (hsol : ∀ p ∈ Set.Icc L R, IsSolOn (X p) 0 (2 * Real.pi) ∧ X p 0 = p)
    (hcont : ContinuousOn (fun p => X p (2 * Real.pi) - p) (Set.Icc L R))
    (hanti : StrictAntiOn (fun p => X p (2 * Real.pi) - p) (Set.Icc L R))
    (hposL : 0 < X L (2 * Real.pi) - L) (hnegR : X R (2 * Real.pi) - R < 0) :
    ∃ p ∈ Set.Ioo L R, p ∈ limitCycleInits (-9) (3 / 2) mu0 ∧
      ∃ y : ℝ → ℝ, IsPeriodicSol (-9) (3 / 2) mu0 y ∧ y 0 = p ∧
        ∀ t ∈ Set.Icc 0 (2 * Real.pi), y t = X p t := by
  rcases exists_unique_root_anti (le_of_lt hLR) hcont hanti (le_of_lt hposL) (le_of_lt hnegR) with
    ⟨p, ⟨hpI, hp0⟩, huniq⟩
  have hpL : L < p := lt_of_le_of_ne hpI.1 (fun h => by rw [← h] at hp0; linarith)
  have hpR : p < R := lt_of_le_of_ne hpI.2 (fun h => by rw [h] at hp0; linarith)
  have hper_p : X p (2 * Real.pi) = X p 0 := by rw [(hsol p hpI).2]; linarith
  rcases periodic_ext_isPeriodicSol (hsol p hpI).1 hper_p with ⟨y, hy_per, hy0⟩
  have hy_eq : ∀ t ∈ Set.Icc 0 (2 * Real.pi), y t = X p t :=
    ode_unique (by positivity) (fun t _ => hasDerivAt_eq (hy_per.1 t) (by unfold rhs; ring))
      (hsol p hpI).1 (by rw [hy0, (hsol p hpI).2])
  refine ⟨p, ⟨hpL, hpR⟩, ?_, y, hy_per, by rw [hy0, (hsol p hpI).2], hy_eq⟩
  refine ⟨⟨y, hy_per, by rw [hy0, (hsol p hpI).2]⟩, min (p - L) (R - p), lt_min (by linarith) (by linarith), ?_⟩
  intro q ⟨z, hz_per, hz0⟩ hdist
  have hqI : q ∈ Set.Icc L R := by
    have h1 := (abs_lt.1 hdist).1; have h2 := (abs_lt.1 hdist).2
    have hm1 : min (p - L) (R - p) ≤ p - L := min_le_left _ _
    have hm2 : min (p - L) (R - p) ≤ R - p := min_le_right _ _
    exact ⟨by linarith, by linarith⟩
  have hz_eq := ode_unique (by positivity)
    (fun t _ => hasDerivAt_eq (hz_per.1 t) (by unfold rhs; ring))
    (hsol q hqI).1 (by rw [hz0, (hsol q hqI).2]) (2 * Real.pi) ⟨by positivity, le_rfl⟩
  have hz_2pi : z (2 * Real.pi) = q := by simpa [hz0] using hz_per.2 0
  exact huniq q ⟨hqI, by linarith⟩

private lemma limitCycle_of_strictMono {L R : ℝ} {X : ℝ → ℝ → ℝ} (hLR : L < R)
    (hsol : ∀ p ∈ Set.Icc L R, IsSolOn (X p) 0 (2 * Real.pi) ∧ X p 0 = p)
    (hcont : ContinuousOn (fun p => X p (2 * Real.pi) - p) (Set.Icc L R))
    (hmono : StrictMonoOn (fun p => X p (2 * Real.pi) - p) (Set.Icc L R))
    (hnegL : X L (2 * Real.pi) - L < 0) (hposR : 0 < X R (2 * Real.pi) - R) :
    ∃ p ∈ Set.Ioo L R, p ∈ limitCycleInits (-9) (3 / 2) mu0 ∧
      ∃ y : ℝ → ℝ, IsPeriodicSol (-9) (3 / 2) mu0 y ∧ y 0 = p ∧
        ∀ t ∈ Set.Icc 0 (2 * Real.pi), y t = X p t := by
  rcases exists_unique_root_mono (le_of_lt hLR) hcont hmono (le_of_lt hnegL) (le_of_lt hposR) with
    ⟨p, ⟨hpI, hp0⟩, huniq⟩
  have hpL : L < p := lt_of_le_of_ne hpI.1 (fun h => by rw [← h] at hp0; linarith)
  have hpR : p < R := lt_of_le_of_ne hpI.2 (fun h => by rw [h] at hp0; linarith)
  have hper_p : X p (2 * Real.pi) = X p 0 := by rw [(hsol p hpI).2]; linarith
  rcases periodic_ext_isPeriodicSol (hsol p hpI).1 hper_p with ⟨y, hy_per, hy0⟩
  have hy_eq : ∀ t ∈ Set.Icc 0 (2 * Real.pi), y t = X p t :=
    ode_unique (by positivity) (fun t _ => hasDerivAt_eq (hy_per.1 t) (by unfold rhs; ring))
      (hsol p hpI).1 (by rw [hy0, (hsol p hpI).2])
  refine ⟨p, ⟨hpL, hpR⟩, ?_, y, hy_per, by rw [hy0, (hsol p hpI).2], hy_eq⟩
  refine ⟨⟨y, hy_per, by rw [hy0, (hsol p hpI).2]⟩, min (p - L) (R - p), lt_min (by linarith) (by linarith), ?_⟩
  intro q ⟨z, hz_per, hz0⟩ hdist
  have hqI : q ∈ Set.Icc L R := by
    have h1 := (abs_lt.1 hdist).1; have h2 := (abs_lt.1 hdist).2
    have hm1 : min (p - L) (R - p) ≤ p - L := min_le_left _ _
    have hm2 : min (p - L) (R - p) ≤ R - p := min_le_right _ _
    exact ⟨by linarith, by linarith⟩
  have hz_eq := ode_unique (by positivity)
    (fun t _ => hasDerivAt_eq (hz_per.1 t) (by unfold rhs; ring))
    (hsol q hqI).1 (by rw [hz0, (hsol q hqI).2]) (2 * Real.pi) ⟨by positivity, le_rfl⟩
  have hz_2pi : z (2 * Real.pi) = q := by simpa [hz0] using hz_per.2 0
  exact huniq q ⟨hqI, by linarith⟩

/-- Gronwall strict-decrease lemma (2 outer windows `[a1, b1]` and `[a2, b2]`). -/
private lemma gronwall_strictAnti_two {L R a1 b1 a2 b2 : ℝ} {X : ℝ → ℝ → ℝ}
    (hsol : ∀ p ∈ Set.Icc L R, IsSolOn (X p) 0 (2 * Real.pi) ∧ X p 0 = p)
    (h0a1 : 0 ≤ a1) (ha1b1 : a1 ≤ b1) (hb1a2 : b1 ≤ a2) (ha2b2 : a2 ≤ b2) (hb2P : b2 ≤ 2 * Real.pi)
    (hext1 : ∀ p ∈ Set.Icc L R, ∀ t ∈ Set.Icc a1 b1, X p t ≤ -1)
    (hext2 : ∀ p ∈ Set.Icc L R, ∀ t ∈ Set.Icc a2 b2, 1 ≤ X p t)
    (hmarg : 2 * Real.pi / 7 < (b1 - a1) + (b2 - a2)) :
    StrictAntiOn (fun p => X p (2 * Real.pi) - p) (Set.Icc L R) := by
  intro p hp q hq hpq
  have hs_p := (hsol p hp).1; have hs_q := (hsol q hq).1
  have hord := ode_order (by positivity) hs_p hs_q (by rw [(hsol p hp).2, (hsol q hq).2]; exact le_of_lt hpq)
  have h1 := ode_gronwall_upper h0a1 (isSolOn_mono hs_p le_rfl (by linarith))
    (isSolOn_mono hs_q le_rfl (by linarith)) (by rw [(hsol p hp).2, (hsol q hq).2]; exact le_of_lt hpq)
    a1 ⟨h0a1, le_rfl⟩
  rw [(hsol p hp).2, (hsol q hq).2, sub_zero] at h1
  have h2 := ode_gronwall_ext_le ha1b1 (isSolOn_mono hs_p h0a1 (by linarith))
    (isSolOn_mono hs_q h0a1 (by linarith)) (fun t ht => by
      rw [sat_eq_of_le_neg_one (hext1 q hq t ht), sat_eq_of_le_neg_one (hext1 p hp t ht)])
  have h3 := ode_gronwall_upper hb1a2 (isSolOn_mono hs_p (by linarith) (by linarith))
    (isSolOn_mono hs_q (by linarith) (by linarith)) (hord b1 ⟨by linarith, by linarith⟩)
    a2 ⟨hb1a2, le_rfl⟩
  have h4 := ode_gronwall_ext_le ha2b2 (isSolOn_mono hs_p (by linarith) hb2P)
    (isSolOn_mono hs_q (by linarith) hb2P) (fun t ht => by
      rw [sat_eq_of_one_le (hext2 q hq t ht), sat_eq_of_one_le (hext2 p hp t ht)])
  have h5 := ode_gronwall_upper hb2P (isSolOn_mono hs_p (by linarith) le_rfl)
    (isSolOn_mono hs_q (by linarith) le_rfl) (hord b2 ⟨by linarith, hb2P⟩)
    (2 * Real.pi) ⟨hb2P, le_rfl⟩
  have hchain : X q (2 * Real.pi) - X p (2 * Real.pi) ≤
      Real.exp (3 * Real.pi - (21 / 2) * ((b1 - a1) + (b2 - a2))) * (q - p) := by
    have hmul : X q (2 * Real.pi) - X p (2 * Real.pi) ≤
        Real.exp ((3 / 2) * (2 * Real.pi - b2)) *
        (Real.exp (-9 * (b2 - a2)) *
        (Real.exp ((3 / 2) * (a2 - b1)) *
        (Real.exp (-9 * (b1 - a1)) *
        (Real.exp ((3 / 2) * a1) * (q - p))))) := by
      have c1 := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (-9 * (b1 - a1))))
      rw [← h2] at c1
      have c2 := le_trans h3 (mul_le_mul_of_nonneg_left c1 (le_of_lt (Real.exp_pos ((3 / 2) * (a2 - b1)))))
      have c3 := mul_le_mul_of_nonneg_left c2 (le_of_lt (Real.exp_pos (-9 * (b2 - a2))))
      rw [← h4] at c3
      exact le_trans h5 (mul_le_mul_of_nonneg_left c3 (le_of_lt (Real.exp_pos ((3 / 2) * (2 * Real.pi - b2)))))
    refine le_trans hmul (le_of_eq ?_)
    simp only [← mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hexp_lt : Real.exp (3 * Real.pi - (21 / 2) * ((b1 - a1) + (b2 - a2))) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have hlt := mul_lt_mul_of_pos_right hexp_lt (sub_pos.2 hpq)
  linarith

/-- Gronwall strict-decrease lemma (1 outer window `[a2, b2]`, for 2-event `I3`). -/
private lemma gronwall_strictAnti_one {L R a2 b2 : ℝ} {X : ℝ → ℝ → ℝ}
    (hsol : ∀ p ∈ Set.Icc L R, IsSolOn (X p) 0 (2 * Real.pi) ∧ X p 0 = p)
    (h0a2 : 0 ≤ a2) (ha2b2 : a2 ≤ b2) (hb2P : b2 ≤ 2 * Real.pi)
    (hext2 : ∀ p ∈ Set.Icc L R, ∀ t ∈ Set.Icc a2 b2, 1 ≤ X p t)
    (hmarg : 2 * Real.pi / 7 < b2 - a2) :
    StrictAntiOn (fun p => X p (2 * Real.pi) - p) (Set.Icc L R) := by
  intro p hp q hq hpq
  have hs_p := (hsol p hp).1; have hs_q := (hsol q hq).1
  have hord := ode_order (by positivity) hs_p hs_q (by rw [(hsol p hp).2, (hsol q hq).2]; exact le_of_lt hpq)
  have h1 := ode_gronwall_upper h0a2 (isSolOn_mono hs_p le_rfl (by linarith))
    (isSolOn_mono hs_q le_rfl (by linarith)) (by rw [(hsol p hp).2, (hsol q hq).2]; exact le_of_lt hpq)
    a2 ⟨h0a2, le_rfl⟩
  rw [(hsol p hp).2, (hsol q hq).2, sub_zero] at h1
  have h2 := ode_gronwall_ext_le ha2b2 (isSolOn_mono hs_p h0a2 hb2P)
    (isSolOn_mono hs_q h0a2 hb2P) (fun t ht => by
      rw [sat_eq_of_one_le (hext2 q hq t ht), sat_eq_of_one_le (hext2 p hp t ht)])
  have h3 := ode_gronwall_upper hb2P (isSolOn_mono hs_p (by linarith) le_rfl)
    (isSolOn_mono hs_q (by linarith) le_rfl) (hord b2 ⟨by linarith, hb2P⟩)
    (2 * Real.pi) ⟨hb2P, le_rfl⟩
  have hchain : X q (2 * Real.pi) - X p (2 * Real.pi) ≤
      Real.exp (3 * Real.pi - (21 / 2) * (b2 - a2)) * (q - p) := by
    have hmul : X q (2 * Real.pi) - X p (2 * Real.pi) ≤
        Real.exp ((3 / 2) * (2 * Real.pi - b2)) *
        (Real.exp (-9 * (b2 - a2)) *
        (Real.exp ((3 / 2) * a2) * (q - p))) := by
      have c1 := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (-9 * (b2 - a2))))
      rw [← h2] at c1
      exact le_trans h3 (mul_le_mul_of_nonneg_left c1 (le_of_lt (Real.exp_pos ((3 / 2) * (2 * Real.pi - b2)))))
    refine le_trans hmul (le_of_eq ?_)
    simp only [← mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hexp_lt : Real.exp (3 * Real.pi - (21 / 2) * (b2 - a2)) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have hlt := mul_lt_mul_of_pos_right hexp_lt (sub_pos.2 hpq)
  linarith

/-- Gronwall strict-increase lemma (3 middle windows, for 4-event `I2`). -/
private lemma gronwall_strictMono_three {L R a1 b1 a2 b2 : ℝ} {X : ℝ → ℝ → ℝ}
    (hsol : ∀ p ∈ Set.Icc L R, IsSolOn (X p) 0 (2 * Real.pi) ∧ X p 0 = p)
    (h0a1 : 0 ≤ a1) (ha1b1 : a1 ≤ b1) (hb1a2 : b1 ≤ a2) (ha2b2 : a2 ≤ b2) (hb2P : b2 ≤ 2 * Real.pi)
    (hmid1 : ∀ p ∈ Set.Icc L R, ∀ t ∈ Set.Icc 0 a1, -1 ≤ X p t ∧ X p t ≤ 1)
    (hmid2 : ∀ p ∈ Set.Icc L R, ∀ t ∈ Set.Icc b1 a2, -1 ≤ X p t ∧ X p t ≤ 1)
    (hmid3 : ∀ p ∈ Set.Icc L R, ∀ t ∈ Set.Icc b2 (2 * Real.pi), -1 ≤ X p t ∧ X p t ≤ 1)
    (hmarg : (b1 - a1) + (b2 - a2) < 2 * Real.pi / 7) :
    StrictMonoOn (fun p => X p (2 * Real.pi) - p) (Set.Icc L R) := by
  intro p hp q hq hpq
  have hs_p := (hsol p hp).1; have hs_q := (hsol q hq).1
  have hord := ode_order (by positivity) hs_p hs_q (by rw [(hsol p hp).2, (hsol q hq).2]; exact le_of_lt hpq)
  have h1 := ode_gronwall_mid_eq h0a1 (isSolOn_mono hs_p le_rfl (by linarith))
    (isSolOn_mono hs_q le_rfl (by linarith)) (fun t ht => by
      rw [sat_eq_of_mem_Icc (hmid1 q hq t ht).1 (hmid1 q hq t ht).2,
        sat_eq_of_mem_Icc (hmid1 p hp t ht).1 (hmid1 p hp t ht).2])
  rw [(hsol p hp).2, (hsol q hq).2, sub_zero] at h1
  have h2 := ode_gronwall_lower ha1b1 (isSolOn_mono hs_p h0a1 (by linarith))
    (isSolOn_mono hs_q h0a1 (by linarith)) (hord a1 ⟨h0a1, by linarith⟩) b1 ⟨ha1b1, le_rfl⟩
  have h3 := ode_gronwall_mid_eq hb1a2 (isSolOn_mono hs_p (by linarith) (by linarith))
    (isSolOn_mono hs_q (by linarith) (by linarith)) (fun t ht => by
      rw [sat_eq_of_mem_Icc (hmid2 q hq t ht).1 (hmid2 q hq t ht).2,
        sat_eq_of_mem_Icc (hmid2 p hp t ht).1 (hmid2 p hp t ht).2])
  have h4 := ode_gronwall_lower ha2b2 (isSolOn_mono hs_p (by linarith) hb2P)
    (isSolOn_mono hs_q (by linarith) hb2P) (hord a2 ⟨by linarith, by linarith⟩) b2 ⟨ha2b2, le_rfl⟩
  have h5 := ode_gronwall_mid_eq hb2P (isSolOn_mono hs_p (by linarith) le_rfl)
    (isSolOn_mono hs_q (by linarith) le_rfl) (fun t ht => by
      rw [sat_eq_of_mem_Icc (hmid3 q hq t ht).1 (hmid3 q hq t ht).2,
        sat_eq_of_mem_Icc (hmid3 p hp t ht).1 (hmid3 p hp t ht).2])
  have hchain : Real.exp (3 * Real.pi - (21 / 2) * ((b1 - a1) + (b2 - a2))) * (q - p) ≤
      X q (2 * Real.pi) - X p (2 * Real.pi) := by
    have hmul :
        Real.exp ((3 / 2) * (2 * Real.pi - b2)) *
        (Real.exp (-9 * (b2 - a2)) *
        (Real.exp ((3 / 2) * (a2 - b1)) *
        (Real.exp (-9 * (b1 - a1)) *
        (Real.exp ((3 / 2) * a1) * (q - p))))) ≤
        X q (2 * Real.pi) - X p (2 * Real.pi) := by
      rw [← h1]
      have c2 := mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos ((3 / 2) * (a2 - b1))))
      rw [← h3] at c2
      have c3 := le_trans (mul_le_mul_of_nonneg_left c2 (le_of_lt (Real.exp_pos (-9 * (b2 - a2))))) h4
      have c4 := mul_le_mul_of_nonneg_left c3 (le_of_lt (Real.exp_pos ((3 / 2) * (2 * Real.pi - b2))))
      rwa [← h5] at c4
    refine le_trans (le_of_eq ?_) hmul
    simp only [← mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hexp_gt : 1 < Real.exp (3 * Real.pi - (21 / 2) * ((b1 - a1) + (b2 - a2))) := by
    rw [Real.one_lt_exp_iff]; linarith
  have hgt := mul_lt_mul_of_pos_right hexp_gt (sub_pos.2 hpq)
  linarith

/-! ### Section 4: Kernel-verified rational certificate (pure `decide`) and `OMA.disproof` -/

private def ivA0 : Iv := ivRat (-6 * 181363) (13 * 100000)
private def ivB0 : Iv := ivRat (-4 * 181363) (13 * 100000)
private def ivA1 : Iv := ivRat (9 * 181363) (82 * 100000)
private def ivB1 : Iv := ivRat (-1 * 181363) (82 * 100000)
private def ivCpos : Iv := ivRat 7 6
private def ivCneg : Iv := ivRat (-7) 6
private def ivLam (z : Zone) : Iv :=
  match z with
  | .mid => ivRat 3 2
  | .pos => ivRat (-9) 1
  | .neg => ivRat (-9) 1

private lemma mem_ivA0 : Mem ivA0 A0 := by
  have heq : A0 = (((-6 * 181363 : ℤ) : ℝ) / ((13 * 100000 : ℤ) : ℝ)) := by unfold A0 mu0; norm_num
  rw [heq]; exact mem_ivRat (by decide)

private lemma mem_ivB0 : Mem ivB0 B0 := by
  have heq : B0 = (((-4 * 181363 : ℤ) : ℝ) / ((13 * 100000 : ℤ) : ℝ)) := by unfold B0 mu0; norm_num
  rw [heq]; exact mem_ivRat (by decide)

private lemma mem_ivA1 : Mem ivA1 A1 := by
  have heq : A1 = (((9 * 181363 : ℤ) : ℝ) / ((82 * 100000 : ℤ) : ℝ)) := by unfold A1 mu0; norm_num
  rw [heq]; exact mem_ivRat (by decide)

private lemma mem_ivB1 : Mem ivB1 B1 := by
  have heq : B1 = (((-1 * 181363 : ℤ) : ℝ) / ((82 * 100000 : ℤ) : ℝ)) := by unfold B1 mu0; norm_num
  rw [heq]; exact mem_ivRat (by decide)

private lemma mem_ivCpos : Mem ivCpos ((7 : ℝ) / 6) := by
  have heq : (7 : ℝ) / 6 = (((7 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) := by norm_num
  rw [heq]; exact mem_ivRat (by decide)

private lemma mem_ivCneg : Mem ivCneg (-(7 : ℝ) / 6) := by
  have heq : -(7 : ℝ) / 6 = (((-7 : ℤ) : ℝ) / ((6 : ℤ) : ℝ)) := by norm_num
  rw [heq]; exact mem_ivRat (by decide)

private lemma mem_ivLam (z : Zone) : Mem (ivLam z) (lam z) := by
  cases z with
  | mid =>
      have heq : lam .mid = (((3 : ℤ) : ℝ) / ((2 : ℤ) : ℝ)) := by unfold lam; norm_num
      rw [heq]; exact mem_ivRat (by decide)
  | pos =>
      have heq : lam .pos = (((-9 : ℤ) : ℝ) / ((1 : ℤ) : ℝ)) := by unfold lam; norm_num
      rw [heq]; exact mem_ivRat (by decide)
  | neg =>
      have heq : lam .neg = (((-9 : ℤ) : ℝ) / ((1 : ℤ) : ℝ)) := by unfold lam; norm_num
      rw [heq]; exact mem_ivRat (by decide)

private def ivPart (z : Zone) (tI : Iv) : Iv :=
  let sc := ivSinCos tI
  match z with
  | .mid => ivAdd (ivMul ivA0 sc.1) (ivMul ivB0 sc.2)
  | .pos => ivAdd (ivAdd ivCpos (ivMul ivA1 sc.1)) (ivMul ivB1 sc.2)
  | .neg => ivAdd (ivAdd ivCneg (ivMul ivA1 sc.1)) (ivMul ivB1 sc.2)

private lemma mem_ivPart (z : Zone) {tI : Iv} {t : ℝ} (ht : Mem tI t) (habs : |t| ≤ 8) :
    Mem (ivPart z tI) (part z t) := by
  have hsc := mem_ivSinCos ht habs
  cases z with
  | mid => exact mem_ivAdd (mem_ivMul mem_ivA0 hsc.1) (mem_ivMul mem_ivB0 hsc.2)
  | pos => exact mem_ivAdd (mem_ivAdd mem_ivCpos (mem_ivMul mem_ivA1 hsc.1)) (mem_ivMul mem_ivB1 hsc.2)
  | neg => exact mem_ivAdd (mem_ivAdd mem_ivCneg (mem_ivMul mem_ivA1 hsc.1)) (mem_ivMul mem_ivB1 hsc.2)

private def ivPhi (z : Zone) (t0I x0I tI : Iv) : Iv :=
  let p0 := ivPart z t0I
  let pt := ivPart z tI
  let e := ivExp (ivMul (ivLam z) (ivSub tI t0I))
  ivAdd pt (ivMul e (ivSub x0I p0))

private lemma mem_ivPhi (z : Zone) {t0I x0I tI : Iv} {t0 x0 t : ℝ}
    (ht0 : Mem t0I t0) (hx0 : Mem x0I x0) (ht : Mem tI t)
    (habs0 : |t0| ≤ 8) (habst : |t| ≤ 8) (habse : |lam z * (t - t0)| ≤ 16) :
    Mem (ivPhi z t0I x0I tI) (phi z t0 x0 t) := by
  unfold ivPhi phi
  exact mem_ivAdd (mem_ivPart z ht habst)
    (mem_ivMul (mem_ivExp (mem_ivMul (mem_ivLam z) (mem_ivSub ht ht0)) habse)
      (mem_ivSub hx0 (mem_ivPart z ht0 habs0)))

private lemma mem_point (z : ℤ) : Mem (z, z) ((z : ℝ) / (S : ℝ)) := by
  have hne : (S : ℝ) ≠ 0 := ne_of_gt S_pos_real
  constructor <;> rw [div_mul_cancel₀ _ hne]

private lemma mem_gt_of_lo_gt {I : Iv} {x : ℝ} {c : ℤ} (hx : Mem I x) (h : c * S < I.1) :
    (c : ℝ) < x := by
  have hR : ((c : ℝ) * (S : ℝ)) < (I.1 : ℝ) := by exact_mod_cast h
  have h1 : (c : ℝ) * (S : ℝ) < x * (S : ℝ) := lt_of_lt_of_le hR hx.1
  exact lt_of_mul_lt_mul_right h1 (le_of_lt S_pos_real)

private lemma mem_lt_of_hi_lt {I : Iv} {x : ℝ} {c : ℤ} (hx : Mem I x) (h : I.2 < c * S) :
    x < (c : ℝ) := by
  have hR : (I.2 : ℝ) < (c : ℝ) * (S : ℝ) := by exact_mod_cast h
  have h1 : x * (S : ℝ) < (c : ℝ) * (S : ℝ) := lt_of_le_of_lt hx.2 hR
  exact lt_of_mul_lt_mul_right h1 (le_of_lt S_pos_real)

private lemma mem_gt_neg_one {I : Iv} {x : ℝ} (hx : Mem I x) (h : -S < I.1) : -1 < x := by
  simpa using mem_gt_of_lo_gt (c := -1) hx (by simpa using h)

private lemma mem_lt_neg_one {I : Iv} {x : ℝ} (hx : Mem I x) (h : I.2 < -S) : x < -1 := by
  simpa using mem_lt_of_hi_lt (c := -1) hx (by simpa using h)

private lemma mem_gt_one {I : Iv} {x : ℝ} (hx : Mem I x) (h : S < I.1) : 1 < x := by
  simpa using mem_gt_of_lo_gt (c := 1) hx (by simpa using h)

private lemma mem_lt_one {I : Iv} {x : ℝ} (hx : Mem I x) (h : I.2 < S) : x < 1 := by
  simpa using mem_lt_of_hi_lt (c := 1) hx (by simpa using h)

private lemma mem_pos_of_lo_pos {I : Iv} {x : ℝ} (hx : Mem I x) (h : 0 < I.1) : 0 < x := by
  have hR : (0 : ℝ) < (I.1 : ℝ) := by exact_mod_cast h
  have h1 : 0 < x * (S : ℝ) := lt_of_lt_of_le hR hx.1
  exact pos_of_mul_pos_left h1 (le_of_lt S_pos_real)

private lemma mem_neg_of_hi_neg {I : Iv} {x : ℝ} (hx : Mem I x) (h : I.2 < 0) : x < 0 := by
  have hR : (I.2 : ℝ) < 0 := by exact_mod_cast h
  have h1 : x * (S : ℝ) < 0 := lt_of_le_of_lt hx.2 hR
  nlinarith [S_pos_real]

private lemma mem_lt_mem_of_hi_lt_lo {I J : Iv} {x y : ℝ}
    (hx : Mem I x) (hy : Mem J y) (h : I.2 < J.1) : x < y := by
  have hR : (I.2 : ℝ) < (J.1 : ℝ) := by exact_mod_cast h
  have h1 : x * (S : ℝ) < y * (S : ℝ) := lt_of_le_of_lt hx.2 (lt_of_lt_of_le hR hy.1)
  exact lt_of_mul_lt_mul_right h1 (le_of_lt S_pos_real)

private def PI_IV : Iv := (248902613312231085230520944622, 248902613312231085230522944622)
private def ALPHA_IV : Iv := (77158400163683907673360264774, 77158400163683907673362264774)
private def TWO_PI_IV : Iv := ivMulTwo PI_IV
private def TWO_PI_DIV7_IV : Iv := ivDivNat TWO_PI_IV 7
private def THRESH_IV : Iv := ivRat (3 * 100000) (2 * 181363)

private def checkPiAlpha : Bool :=
  decide (3 * S < PI_IV.1) &&
  decide (PI_IV.1 < PI_IV.2) &&
  decide (PI_IV.2 < 4 * S) &&
  decide (0 < (ivSinCos (PI_IV.1, PI_IV.1)).1.1) &&
  decide ((ivSinCos (PI_IV.2, PI_IV.2)).1.2 < 0) &&
  decide (0 < ALPHA_IV.1) &&
  decide (ALPHA_IV.1 < ALPHA_IV.2) &&
  decide (2 * ALPHA_IV.2 < 3 * S) &&
  decide ((ivSinCos (ALPHA_IV.1, ALPHA_IV.1)).1.2 < THRESH_IV.1) &&
  decide (THRESH_IV.2 < (ivSinCos (ALPHA_IV.2, ALPHA_IV.2)).1.1)

private lemma checkPiAlpha_true : checkPiAlpha = true := by decide +kernel

private lemma mem_PI_IV : Mem PI_IV Real.pi := by
  have h := checkPiAlpha_true
  simp only [checkPiAlpha, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h3, _⟩, h4⟩, hsin_lo⟩, hsin_hi⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  set xlo : ℝ := (PI_IV.1 : ℝ) / (S : ℝ)
  set xhi : ℝ := (PI_IV.2 : ℝ) / (S : ℝ)
  have hxlo3 : 3 < xlo := mem_gt_of_lo_gt (mem_point PI_IV.1) h3
  have hxhi4 : xhi < 4 := mem_lt_of_hi_lt (mem_point PI_IV.2) h4
  have hxlo4 : xlo < 4 := by
    have : PI_IV.1 < 4 * S := by decide
    exact mem_lt_of_hi_lt (mem_point PI_IV.1) this
  have hxhi3 : 3 < xhi := by
    have : 3 * S < PI_IV.2 := by decide
    exact mem_gt_of_lo_gt (mem_point PI_IV.2) this
  have hxlo_abs : |xlo| ≤ 8 := by rw [abs_of_pos (by linarith)]; linarith
  have hxhi_abs : |xhi| ≤ 8 := by rw [abs_of_pos (by linarith)]; linarith
  have hs_lo : 0 < Real.sin xlo := mem_pos_of_lo_pos (mem_ivSinCos (mem_point PI_IV.1) hxlo_abs).1 hsin_lo
  have hs_hi : Real.sin xhi < 0 := mem_neg_of_hi_neg (mem_ivSinCos (mem_point PI_IV.2) hxhi_abs).1 hsin_hi
  have hpi_ge : xlo ≤ Real.pi := by
    by_contra hlt; push Not at hlt
    have h2pi : xlo < 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hpos : 0 < Real.sin (xlo - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hneg : Real.sin xlo = -Real.sin (xlo - Real.pi) := by
      have := Real.sin_add_pi (xlo - Real.pi)
      rw [sub_add_cancel] at this; exact this
    linarith
  have hpi_le : Real.pi ≤ xhi := by
    by_contra hlt; push Not at hlt
    have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith) hlt
    linarith
  have hS := S_pos_real
  constructor
  · have := (div_le_iff₀ hS).1 hpi_ge; linarith
  · have := (le_div_iff₀ hS).1 hpi_le; linarith

private lemma mem_TWO_PI_IV : Mem TWO_PI_IV (2 * Real.pi) :=
  mem_ivMulTwo mem_PI_IV

private lemma mem_TWO_PI_DIV7_IV : Mem TWO_PI_DIV7_IV (2 * Real.pi / 7) := by
  simpa [TWO_PI_DIV7_IV] using mem_ivDivNat (n := 7) (by omega) mem_TWO_PI_IV

private lemma mem_THRESH_IV : Mem THRESH_IV (3 / (2 * mu0)) := by
  have heq : 3 / (2 * mu0) = (((3 * 100000 : ℤ) : ℝ) / ((2 * 181363 : ℤ) : ℝ)) := by unfold mu0; norm_num
  rw [heq]; exact mem_ivRat (by decide)

private lemma mem_ALPHA_IV : Mem ALPHA_IV alpha := by
  have h := checkPiAlpha_true
  simp only [checkPiAlpha, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, h0⟩, h12⟩, h32⟩, hlo⟩, hhi⟩
  set alo : ℝ := (ALPHA_IV.1 : ℝ) / (S : ℝ)
  set ahi : ℝ := (ALPHA_IV.2 : ℝ) / (S : ℝ)
  have halo_pos : 0 < alo := mem_pos_of_lo_pos (mem_point ALPHA_IV.1) h0
  have hahi_lt : ahi < 3 / 2 := by
    have hR : (2 : ℝ) * (ALPHA_IV.2 : ℝ) < (3 : ℝ) * (S : ℝ) := by exact_mod_cast h32
    have hS := S_pos_real
    have : ahi * (S : ℝ) = (ALPHA_IV.2 : ℝ) := div_mul_cancel₀ _ (ne_of_gt hS)
    nlinarith
  have halo_lt_ahi : alo < ahi := mem_lt_mem_of_hi_lt_lo (mem_point ALPHA_IV.1) (mem_point ALPHA_IV.2) h12
  have hpi2 : 3 / 2 < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hs_lo : Real.sin alo < Real.sin alpha := by
    rw [sin_alpha]
    exact mem_lt_mem_of_hi_lt_lo
      (mem_ivSinCos (mem_point ALPHA_IV.1) (by rw [abs_of_pos halo_pos]; linarith)).1
      mem_THRESH_IV hlo
  have hs_hi : Real.sin alpha < Real.sin ahi := by
    rw [sin_alpha]
    exact mem_lt_mem_of_hi_lt_lo mem_THRESH_IV
      (mem_ivSinCos (mem_point ALPHA_IV.2) (by rw [abs_of_pos (by linarith)]; linarith)).1 hhi
  have hal_ge : alo ≤ alpha := by
    by_contra hlt; push Not at hlt
    have := Real.strictMonoOn_sin
      ⟨by linarith [alpha_pos, Real.pi_pos], le_of_lt alpha_lt_pi_div_two⟩
      ⟨by linarith [Real.pi_pos], by linarith⟩ hlt
    linarith
  have hal_le : alpha ≤ ahi := by
    by_contra hlt; push Not at hlt
    have := Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [alpha_pos, Real.pi_pos], le_of_lt alpha_lt_pi_div_two⟩ hlt
    linarith
  have hS := S_pos_real
  constructor
  · have := (div_le_iff₀ hS).1 hal_ge; linarith
  · have := (le_div_iff₀ hS).1 hal_le; linarith

/-- Decidable certificate checker for a 4-event point trajectory `(pI, T1, T2, T3, T4)`. -/
private def check4Ev (pI T1 T2 T3 T4 : Iv) : Bool :=
  decide (0 < T1.1) && decide (T1.1 < T1.2) && decide (T1.2 < ALPHA_IV.1) &&
  decide (ALPHA_IV.2 < T2.1) && decide (T2.1 < T2.2) && decide (T2.2 < PI_IV.1 - ALPHA_IV.2) &&
  decide (PI_IV.2 < T3.1) && decide (T3.1 < T3.2) && decide (T3.2 < PI_IV.1 + ALPHA_IV.1) &&
  decide (PI_IV.2 + ALPHA_IV.2 < T4.1) && decide (T4.1 < T4.2) && decide (T4.2 < TWO_PI_IV.1 - ALPHA_IV.2) &&
  decide (2 * (T2.2 - T1.1) ≤ 3 * S) &&
  decide (2 * (T4.2 - T3.1) ≤ 3 * S) &&
  decide (-S < (ivPhi .mid ivZero pI (T1.1, T1.1)).1) &&
  decide ((ivPhi .mid ivZero pI (T1.2, T1.2)).2 < -S) &&
  decide ((ivPhi .neg T1 ivNegOne (T2.1, T2.1)).2 < -S) &&
  decide (-S < (ivPhi .neg T1 ivNegOne (T2.2, T2.2)).1) &&
  decide ((ivPhi .mid T2 ivNegOne (T3.1, T3.1)).2 < S) &&
  decide (S < (ivPhi .mid T2 ivNegOne (T3.2, T3.2)).1) &&
  decide (S < (ivPhi .pos T3 ivOne (T4.1, T4.1)).1) &&
  decide ((ivPhi .pos T3 ivOne (T4.2, T4.2)).2 < S) &&
  decide (-S < (ivPhi .mid T4 ivOne TWO_PI_IV).1) &&
  decide ((ivPhi .mid T4 ivOne TWO_PI_IV).2 < S)

private lemma fourEvData_of_cert {p : ℝ} {pI T1 T2 T3 T4 : Iv}
    (hp : Mem pI p) (hcert : check4Ev pI T1 T2 T3 T4 = true) :
    ∃ d : FourEvData p, Mem T1 d.t1 ∧ Mem T2 d.t2 ∧ Mem T3 d.t3 ∧ Mem T4 d.t4 := by
  simp only [check4Ev, Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩
  have hpi := mem_PI_IV; have hal := mem_ALPHA_IV; have h2pi := mem_TWO_PI_IV
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hal0 := alpha_pos
  have hS := S_pos_real
  -- Convert integer endpoints to reals `a_i < b_i`
  let a1 : ℝ := (T1.1 : ℝ) / (S : ℝ); let b1 : ℝ := (T1.2 : ℝ) / (S : ℝ)
  let a2 : ℝ := (T2.1 : ℝ) / (S : ℝ); let b2 : ℝ := (T2.2 : ℝ) / (S : ℝ)
  let a3 : ℝ := (T3.1 : ℝ) / (S : ℝ); let b3 : ℝ := (T3.2 : ℝ) / (S : ℝ)
  let a4 : ℝ := (T4.1 : ℝ) / (S : ℝ); let b4 : ℝ := (T4.2 : ℝ) / (S : ℝ)
  have ha1_0 : 0 < a1 := mem_pos_of_lo_pos (mem_point T1.1) h1
  have hab1 : a1 < b1 := mem_lt_mem_of_hi_lt_lo (mem_point T1.1) (mem_point T1.2) h2
  have hb1_a : b1 < alpha := mem_lt_mem_of_hi_lt_lo (mem_point T1.2) hal h3
  have ha2_a : alpha < a2 := mem_lt_mem_of_hi_lt_lo hal (mem_point T2.1) h4
  have hab2 : a2 < b2 := mem_lt_mem_of_hi_lt_lo (mem_point T2.1) (mem_point T2.2) h5
  have hb2_pa : b2 < Real.pi - alpha :=
    mem_lt_mem_of_hi_lt_lo (mem_point T2.2) (mem_ivSub hpi hal) h6
  have ha3_pi : Real.pi < a3 := mem_lt_mem_of_hi_lt_lo hpi (mem_point T3.1) h7
  have hab3 : a3 < b3 := mem_lt_mem_of_hi_lt_lo (mem_point T3.1) (mem_point T3.2) h8
  have hb3_pa : b3 < Real.pi + alpha :=
    mem_lt_mem_of_hi_lt_lo (mem_point T3.2) (mem_ivAdd hpi hal) h9
  have ha4_pa : Real.pi + alpha < a4 :=
    mem_lt_mem_of_hi_lt_lo (mem_ivAdd hpi hal) (mem_point T4.1) h10
  have hab4 : a4 < b4 := mem_lt_mem_of_hi_lt_lo (mem_point T4.1) (mem_point T4.2) h11
  have hb4_2pa : b4 < 2 * Real.pi - alpha :=
    mem_lt_mem_of_hi_lt_lo (mem_point T4.2) (mem_ivSub h2pi hal) h12
  have hspan12 : b2 - a1 ≤ 3 / 2 := by
    have hR : (2 : ℝ) * ((T2.2 : ℝ) - (T1.1 : ℝ)) ≤ 3 * (S : ℝ) := by exact_mod_cast h13
    have hb2' : b2 * (S : ℝ) = (T2.2 : ℝ) := div_mul_cancel₀ _ (ne_of_gt hS)
    have ha1' : a1 * (S : ℝ) = (T1.1 : ℝ) := div_mul_cancel₀ _ (ne_of_gt hS)
    nlinarith
  have hspan34 : b4 - a3 ≤ 3 / 2 := by
    have hR : (2 : ℝ) * ((T4.2 : ℝ) - (T3.1 : ℝ)) ≤ 3 * (S : ℝ) := by exact_mod_cast h14
    have hb4' : b4 * (S : ℝ) = (T4.2 : ℝ) := div_mul_cancel₀ _ (ne_of_gt hS)
    have ha3' : a3 * (S : ℝ) = (T3.1 : ℝ) := div_mul_cancel₀ _ (ne_of_gt hS)
    nlinarith
  -- Step 1: find `t1 ∈ [a1, b1]`
  have h1_a : -1 < phi .mid 0 p a1 := by
    have hm := mem_ivPhi .mid mem_ivZero hp (mem_point T1.1) (by norm_num)
      (by rw [abs_of_pos ha1_0]; linarith [alpha_lt_pi_div_two])
      (by simp only [lam, sub_zero]; rw [abs_of_pos (by linarith)]; linarith [alpha_lt_pi_div_two])
    exact mem_gt_neg_one hm h15
  have h1_b : phi .mid 0 p b1 < -1 := by
    have hm := mem_ivPhi .mid mem_ivZero hp (mem_point T1.2) (by norm_num)
      (by rw [abs_of_pos (by linarith)]; linarith [alpha_lt_pi_div_two])
      (by simp only [lam, sub_zero]; rw [abs_of_pos (by linarith)]; linarith [alpha_lt_pi_div_two])
    exact mem_lt_neg_one hm h16
  rcases exists_unique_root_anti (le_of_lt hab1)
      (fun s _ => (hasDerivAt_w_mid_add 0 p s).continuousAt.continuousWithinAt)
      (strictAnti_w_mid_add (le_of_lt ha1_0) (le_of_lt hb1_a))
      (mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith))
      (mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith)) with
    ⟨t1, ⟨ht1I, ht1_z⟩, _⟩
  have ht1_eq : phi .mid 0 p t1 = -1 := by
    have := (mul_eq_zero.1 ht1_z).resolve_left (ne_of_gt (Real.exp_pos _)); linarith
  have ht1_mem : Mem T1 t1 :=
    ⟨by have := (div_le_iff₀ hS).1 ht1I.1; linarith, by have := (le_div_iff₀ hS).1 ht1I.2; linarith⟩
  -- Step 2: find `t2 ∈ [a2, b2]`
  have h2_a : phi .neg t1 (-1) a2 < -1 := by
    have hm := mem_ivPhi .neg ht1_mem mem_ivNegOne (mem_point T2.1)
      (by rw [abs_of_pos (by linarith [ht1I.1])]; linarith [ht1I.2, alpha_lt_pi_div_two])
      (by rw [abs_of_pos (by linarith)]; linarith)
      (by simp only [lam]; rw [abs_of_neg (by linarith [ht1I.2])]; linarith [ht1I.1])
    exact mem_lt_neg_one hm h17
  have h2_b : -1 < phi .neg t1 (-1) b2 := by
    have hm := mem_ivPhi .neg ht1_mem mem_ivNegOne (mem_point T2.2)
      (by rw [abs_of_pos (by linarith [ht1I.1])]; linarith [ht1I.2, alpha_lt_pi_div_two])
      (by rw [abs_of_pos (by linarith)]; linarith)
      (by simp only [lam]; rw [abs_of_neg (by linarith [ht1I.2])]; linarith [ht1I.1])
    exact mem_gt_neg_one hm h18
  rcases exists_unique_root_mono (le_of_lt hab2)
      (fun s _ => (hasDerivAt_w_neg_add t1 (-1) s).continuousAt.continuousWithinAt)
      (strictMono_w_neg_add (le_of_lt ha2_a) (le_of_lt hb2_pa))
      (mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith))
      (mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith)) with
    ⟨t2, ⟨ht2I, ht2_z⟩, _⟩
  have ht2_eq : phi .neg t1 (-1) t2 = -1 := by
    have := (mul_eq_zero.1 ht2_z).resolve_left (ne_of_gt (Real.exp_pos _)); linarith
  have ht2_mem : Mem T2 t2 :=
    ⟨by have := (div_le_iff₀ hS).1 ht2I.1; linarith, by have := (le_div_iff₀ hS).1 ht2I.2; linarith⟩
  -- Step 3: find `t3 ∈ [a3, b3]`
  have h3_a : phi .mid t2 (-1) a3 < 1 := by
    have hm := mem_ivPhi .mid ht2_mem mem_ivNegOne (mem_point T3.1)
      (by rw [abs_of_pos (by linarith [ht2I.1])]; linarith [ht2I.2])
      (by rw [abs_of_pos (by linarith)]; linarith [alpha_lt_pi_div_two])
      (by simp only [lam]; rw [abs_of_pos (by linarith [ht2I.2])]; linarith [ht2I.1, alpha_lt_pi_div_two])
    exact mem_lt_one hm h19
  have h3_b : 1 < phi .mid t2 (-1) b3 := by
    have hm := mem_ivPhi .mid ht2_mem mem_ivNegOne (mem_point T3.2)
      (by rw [abs_of_pos (by linarith [ht2I.1])]; linarith [ht2I.2])
      (by rw [abs_of_pos (by linarith)]; linarith [alpha_lt_pi_div_two])
      (by simp only [lam]; rw [abs_of_pos (by linarith [ht2I.2])]; linarith [ht2I.1, alpha_lt_pi_div_two])
    exact mem_gt_one hm h20
  rcases exists_unique_root_mono (le_of_lt hab3)
      (fun s _ => (hasDerivAt_w_mid_sub t2 (-1) s).continuousAt.continuousWithinAt)
      (strictMono_w_mid_sub (by linarith) (le_of_lt hb3_pa))
      (mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith))
      (mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith)) with
    ⟨t3, ⟨ht3I, ht3_z⟩, _⟩
  have ht3_eq : phi .mid t2 (-1) t3 = 1 := by
    have := (mul_eq_zero.1 ht3_z).resolve_left (ne_of_gt (Real.exp_pos _)); linarith
  have ht3_mem : Mem T3 t3 :=
    ⟨by have := (div_le_iff₀ hS).1 ht3I.1; linarith, by have := (le_div_iff₀ hS).1 ht3I.2; linarith⟩
  -- Step 4: find `t4 ∈ [a4, b4]`
  have h4_a : 1 < phi .pos t3 1 a4 := by
    have hm := mem_ivPhi .pos ht3_mem mem_ivOne (mem_point T4.1)
      (by rw [abs_of_pos (by linarith [ht3I.1])]; linarith [ht3I.2, alpha_lt_pi_div_two])
      (by rw [abs_of_pos (by linarith)]; linarith)
      (by simp only [lam]; rw [abs_of_neg (by linarith [ht3I.2])]; linarith [ht3I.1])
    exact mem_gt_one hm h21
  have h4_b : phi .pos t3 1 b4 < 1 := by
    have hm := mem_ivPhi .pos ht3_mem mem_ivOne (mem_point T4.2)
      (by rw [abs_of_pos (by linarith [ht3I.1])]; linarith [ht3I.2, alpha_lt_pi_div_two])
      (by rw [abs_of_pos (by linarith)]; linarith)
      (by simp only [lam]; rw [abs_of_neg (by linarith [ht3I.2])]; linarith [ht3I.1])
    exact mem_lt_one hm h22
  rcases exists_unique_root_anti (le_of_lt hab4)
      (fun s _ => (hasDerivAt_w_pos_sub t3 1 s).continuousAt.continuousWithinAt)
      (strictAnti_w_pos_sub (le_of_lt ha4_pa) (le_of_lt hb4_2pa))
      (mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith))
      (mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith)) with
    ⟨t4, ⟨ht4I, ht4_z⟩, _⟩
  have ht4_eq : phi .pos t3 1 t4 = 1 := by
    have := (mul_eq_zero.1 ht4_z).resolve_left (ne_of_gt (Real.exp_pos _)); linarith
  have ht4_mem : Mem T4 t4 :=
    ⟨by have := (div_le_iff₀ hS).1 ht4I.1; linarith, by have := (le_div_iff₀ hS).1 ht4I.2; linarith⟩
  -- Endpoint `phi .mid t4 1 (2 * pi) ∈ (-1, 1)`
  have hend_mem : Mem (ivPhi .mid T4 ivOne TWO_PI_IV) (phi .mid t4 1 (2 * Real.pi)) :=
    mem_ivPhi .mid ht4_mem mem_ivOne h2pi
      (by rw [abs_of_pos (by linarith [ht4I.1])]; linarith [ht4I.2])
      (by rw [abs_of_pos (by positivity)]; linarith)
      (by simp only [lam]; rw [abs_of_pos (by linarith [ht4I.2])]; linarith [ht4I.1])
  have hend_lo : -1 ≤ phi .mid t4 1 (2 * Real.pi) :=
    le_of_lt (mem_gt_neg_one hend_mem h23)
  have hend_hi : phi .mid t4 1 (2 * Real.pi) ≤ 1 :=
    le_of_lt (mem_lt_one hend_mem h24)
  exact ⟨⟨t1, t2, t3, t4, lt_of_lt_of_le ha1_0 ht1I.1, lt_of_le_of_lt ht1I.2 hb1_a,
    lt_of_lt_of_le ha2_a ht2I.1, lt_of_le_of_lt ht2I.2 hb2_pa,
    lt_of_lt_of_le ha3_pi ht3I.1, lt_of_le_of_lt ht3I.2 hb3_pa,
    lt_of_lt_of_le ha4_pa ht4I.1, lt_of_le_of_lt ht4I.2 hb4_2pa,
    ht1_eq, ht2_eq, ht3_eq, ht4_eq, hend_lo, hend_hi⟩, ht1_mem, ht2_mem, ht3_mem, ht4_mem⟩

/-- Decidable certificate checker for a 2-event point trajectory `(pI, T3, T4)`. -/
private def check2Ev (pI T3 T4 : Iv) : Bool :=
  decide (PI_IV.2 < T3.1) && decide (T3.1 < T3.2) && decide (T3.2 < PI_IV.1 + ALPHA_IV.1) &&
  decide (PI_IV.2 + ALPHA_IV.2 < T4.1) && decide (T4.1 < T4.2) && decide (T4.2 < TWO_PI_IV.1 - ALPHA_IV.2) &&
  decide (2 * (T4.2 - T3.1) ≤ 3 * S) &&
  decide (-S < (ivPhi .mid ivZero pI ALPHA_IV).1) &&
  decide ((ivPhi .mid ivZero pI (T3.1, T3.1)).2 < S) &&
  decide (S < (ivPhi .mid ivZero pI (T3.2, T3.2)).1) &&
  decide (S < (ivPhi .pos T3 ivOne (T4.1, T4.1)).1) &&
  decide ((ivPhi .pos T3 ivOne (T4.2, T4.2)).2 < S) &&
  decide (-S < (ivPhi .mid T4 ivOne TWO_PI_IV).1) &&
  decide ((ivPhi .mid T4 ivOne TWO_PI_IV).2 < S)

private lemma twoEvData_of_cert {p : ℝ} {pI T3 T4 : Iv}
    (hp : Mem pI p) (hcert : check2Ev pI T3 T4 = true) :
    ∃ d : TwoEvData p, Mem T3 d.t3 ∧ Mem T4 d.t4 := by
  simp only [check2Ev, Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩
  have hpi := mem_PI_IV; have hal := mem_ALPHA_IV; have h2pi := mem_TWO_PI_IV
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hal0 := alpha_pos
  have hS := S_pos_real
  let a3 : ℝ := (T3.1 : ℝ) / (S : ℝ); let b3 : ℝ := (T3.2 : ℝ) / (S : ℝ)
  let a4 : ℝ := (T4.1 : ℝ) / (S : ℝ); let b4 : ℝ := (T4.2 : ℝ) / (S : ℝ)
  have ha3_pi : Real.pi < a3 := mem_lt_mem_of_hi_lt_lo hpi (mem_point T3.1) h1
  have hab3 : a3 < b3 := mem_lt_mem_of_hi_lt_lo (mem_point T3.1) (mem_point T3.2) h2
  have hb3_pa : b3 < Real.pi + alpha := mem_lt_mem_of_hi_lt_lo (mem_point T3.2) (mem_ivAdd hpi hal) h3
  have ha4_pa : Real.pi + alpha < a4 := mem_lt_mem_of_hi_lt_lo (mem_ivAdd hpi hal) (mem_point T4.1) h4
  have hab4 : a4 < b4 := mem_lt_mem_of_hi_lt_lo (mem_point T4.1) (mem_point T4.2) h5
  have hb4_2pa : b4 < 2 * Real.pi - alpha := mem_lt_mem_of_hi_lt_lo (mem_point T4.2) (mem_ivSub h2pi hal) h6
  have hspan34 : b4 - a3 ≤ 3 / 2 := by
    have hR : (2 : ℝ) * ((T4.2 : ℝ) - (T3.1 : ℝ)) ≤ 3 * (S : ℝ) := by exact_mod_cast h7
    have hb4' : b4 * (S : ℝ) = (T4.2 : ℝ) := div_mul_cancel₀ _ (ne_of_gt hS)
    have ha3' : a3 * (S : ℝ) = (T3.1 : ℝ) := div_mul_cancel₀ _ (ne_of_gt hS)
    nlinarith
  have hmin_al : -1 ≤ phi .mid 0 p alpha := by
    have hm := mem_ivPhi .mid mem_ivZero hp hal (by norm_num)
      (by rw [abs_of_pos hal0]; linarith [alpha_lt_pi_div_two])
      (by simp only [lam, sub_zero]; rw [abs_of_pos (by linarith)]; linarith [alpha_lt_pi_div_two])
    exact le_of_lt (mem_gt_neg_one hm h8)
  have h3_a : phi .mid 0 p a3 < 1 := by
    have hm := mem_ivPhi .mid mem_ivZero hp (mem_point T3.1) (by norm_num)
      (by rw [abs_of_pos (by linarith)]; linarith [alpha_lt_pi_div_two])
      (by simp only [lam, sub_zero]; rw [abs_of_pos (by linarith)]; linarith [alpha_lt_pi_div_two])
    exact mem_lt_one hm h9
  have h3_b : 1 < phi .mid 0 p b3 := by
    have hm := mem_ivPhi .mid mem_ivZero hp (mem_point T3.2) (by norm_num)
      (by rw [abs_of_pos (by linarith)]; linarith [alpha_lt_pi_div_two])
      (by simp only [lam, sub_zero]; rw [abs_of_pos (by linarith)]; linarith [alpha_lt_pi_div_two])
    exact mem_gt_one hm h10
  rcases exists_unique_root_mono (le_of_lt hab3)
      (fun s _ => (hasDerivAt_w_mid_sub 0 p s).continuousAt.continuousWithinAt)
      (strictMono_w_mid_sub (by linarith) (le_of_lt hb3_pa))
      (mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith))
      (mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith)) with
    ⟨t3, ⟨ht3I, ht3_z⟩, _⟩
  have ht3_eq : phi .mid 0 p t3 = 1 := by
    have := (mul_eq_zero.1 ht3_z).resolve_left (ne_of_gt (Real.exp_pos _)); linarith
  have ht3_mem : Mem T3 t3 :=
    ⟨by have := (div_le_iff₀ hS).1 ht3I.1; linarith, by have := (le_div_iff₀ hS).1 ht3I.2; linarith⟩
  have h4_a : 1 < phi .pos t3 1 a4 := by
    have hm := mem_ivPhi .pos ht3_mem mem_ivOne (mem_point T4.1)
      (by rw [abs_of_pos (by linarith [ht3I.1])]; linarith [ht3I.2, alpha_lt_pi_div_two])
      (by rw [abs_of_pos (by linarith)]; linarith)
      (by simp only [lam]; rw [abs_of_neg (by linarith [ht3I.2])]; linarith [ht3I.1])
    exact mem_gt_one hm h11
  have h4_b : phi .pos t3 1 b4 < 1 := by
    have hm := mem_ivPhi .pos ht3_mem mem_ivOne (mem_point T4.2)
      (by rw [abs_of_pos (by linarith [ht3I.1])]; linarith [ht3I.2, alpha_lt_pi_div_two])
      (by rw [abs_of_pos (by linarith)]; linarith)
      (by simp only [lam]; rw [abs_of_neg (by linarith [ht3I.2])]; linarith [ht3I.1])
    exact mem_lt_one hm h12
  rcases exists_unique_root_anti (le_of_lt hab4)
      (fun s _ => (hasDerivAt_w_pos_sub t3 1 s).continuousAt.continuousWithinAt)
      (strictAnti_w_pos_sub (le_of_lt ha4_pa) (le_of_lt hb4_2pa))
      (mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith))
      (mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith)) with
    ⟨t4, ⟨ht4I, ht4_z⟩, _⟩
  have ht4_eq : phi .pos t3 1 t4 = 1 := by
    have := (mul_eq_zero.1 ht4_z).resolve_left (ne_of_gt (Real.exp_pos _)); linarith
  have ht4_mem : Mem T4 t4 :=
    ⟨by have := (div_le_iff₀ hS).1 ht4I.1; linarith, by have := (le_div_iff₀ hS).1 ht4I.2; linarith⟩
  have hend_mem : Mem (ivPhi .mid T4 ivOne TWO_PI_IV) (phi .mid t4 1 (2 * Real.pi)) :=
    mem_ivPhi .mid ht4_mem mem_ivOne h2pi
      (by rw [abs_of_pos (by linarith [ht4I.1])]; linarith [ht4I.2])
      (by rw [abs_of_pos (by positivity)]; linarith)
      (by simp only [lam]; rw [abs_of_pos (by linarith [ht4I.2])]; linarith [ht4I.1])
  have hend_lo : -1 ≤ phi .mid t4 1 (2 * Real.pi) :=
    le_of_lt (mem_gt_neg_one hend_mem h13)
  have hend_hi : phi .mid t4 1 (2 * Real.pi) ≤ 1 :=
    le_of_lt (mem_lt_one hend_mem h14)
  exact ⟨⟨t3, t4, lt_of_lt_of_le ha3_pi ht3I.1, lt_of_le_of_lt ht3I.2 hb3_pa,
    lt_of_lt_of_le ha4_pa ht4I.1, lt_of_le_of_lt ht4I.2 hb4_2pa,
    hmin_al, ht3_eq, ht4_eq, hend_lo, hend_hi⟩, ht3_mem, ht4_mem⟩

-- Explicit endpoint rational brackets and switching-time enclosures:
private def L1_IV : Iv := ivRat (-56922) 100000
private def R1_IV : Iv := ivRat (-56918) 100000
private def L2_IV : Iv := ivRat (-55677) 100000
private def R2_IV : Iv := ivRat (-55675) 100000
private def L3_IV : Iv := ivRat (-55517) 100000
private def R3_IV : Iv := ivRat (-55514) 100000

private def L1_T1 : Iv := (55943494184747535617859909025, 55943494184747535620007392673)
private def L1_T2 : Iv := (85281908319751754853671937490, 85281908319751754888031675858)
private def L1_T3 : Iv := (293220752825308639245974459969, 293220752825308648042067482177)
private def L1_T4 : Iv := (335061753547942659347972607455, 335061753547942800085460962783)

private def R1_T1 : Iv := (55971803603334548823948656339, 55971803603334548826096139987)
private def R1_T2 : Iv := (85278518686341188897732513379, 85278518686341188932092251747)
private def R1_T3 : Iv := (293189608479741303318608052883, 293189608479741312114701075091)
private def R1_T4 : Iv := (335063115543471702514983051938, 335063115543471843252471407266)

private def L2_T1 : Iv := (74714225650332005541805701245, 74714225650332005543953184893)
private def L2_T2 : Iv := (79246705071703850478984001549, 79246705071703850513343739917)
private def L2_T3 : Iv := (271943758707808781253156866817, 271943758707808790049249889025)
private def L2_T4 : Iv := (335482050111115712003917404678, 335482050111115852741405760006)

private def R2_T1 : Iv := (74926804834806245834212321398, 74926804834806245836359805046)
private def R2_T2 : Iv := (79089637037030246992564590072, 79089637037030247026924328440)
private def R2_T3 : Iv := (271787826992729314781804169291, 271787826992729323577897191499)
private def R2_T4 : Iv := (335483058574137054299978595721, 335483058574137195037466951049)

private def L3_T3 : Iv := (256230936364744938684012035201, 256230936364744938718371773569)
private def L3_T4 : Iv := (335535573682277050114986087974, 335535573682277050664741901862)

private def R3_T3 : Iv := (256003750620968872207634645547, 256003750620968872241994383915)
private def R3_T4 : Iv := (335535903970723835252799151671, 335535903970723835802554965559)

private lemma cert_L1 : check4Ev L1_IV L1_T1 L1_T2 L1_T3 L1_T4 = true := by decide +kernel
private lemma cert_R1 : check4Ev R1_IV R1_T1 R1_T2 R1_T3 R1_T4 = true := by decide +kernel
private lemma cert_L2 : check4Ev L2_IV L2_T1 L2_T2 L2_T3 L2_T4 = true := by decide +kernel
private lemma cert_R2 : check4Ev R2_IV R2_T1 R2_T2 R2_T3 R2_T4 = true := by decide +kernel
private lemma cert_L3 : check2Ev L3_IV L3_T3 L3_T4 = true := by decide +kernel
private lemma cert_R3 : check2Ev R3_IV R3_T3 R3_T4 = true := by decide +kernel

private def checkEndpoints : Bool :=
  decide (0 < (ivSub (ivPhi .mid L1_T4 ivOne TWO_PI_IV) L1_IV).1) &&
  decide ((ivSub (ivPhi .mid R1_T4 ivOne TWO_PI_IV) R1_IV).2 < 0) &&
  decide ((ivSub (ivPhi .mid L2_T4 ivOne TWO_PI_IV) L2_IV).2 < 0) &&
  decide (0 < (ivSub (ivPhi .mid R2_T4 ivOne TWO_PI_IV) R2_IV).1) &&
  decide (0 < (ivSub (ivPhi .mid L3_T4 ivOne TWO_PI_IV) L3_IV).1) &&
  decide ((ivSub (ivPhi .mid R3_T4 ivOne TWO_PI_IV) R3_IV).2 < 0) &&
  decide (0 < (ivAdd (ivPhi .mid L1_T2 ivNegOne PI_IV) L1_IV).1) &&
  decide (TWO_PI_DIV7_IV.2 < (ivAdd (ivSub R1_T2 R1_T1) (ivSub L1_T4 L1_T3)).1) &&
  decide ((ivAdd (ivSub L2_T2 L2_T1) (ivSub R2_T4 R2_T3)).2 < TWO_PI_DIV7_IV.1) &&
  decide (TWO_PI_DIV7_IV.2 < (ivSub L3_T4 L3_T3).1)

private lemma cert_endpoints : checkEndpoints = true := by decide +kernel

private lemma exists_six_limitCycles :
    ∃ p1 p2 p3 q1 q2 q3 : ℝ,
      q3 < q2 ∧ q2 < q1 ∧ q1 < p1 ∧ p1 < p2 ∧ p2 < p3 ∧
      p1 ∈ limitCycleInits (-9) (3 / 2) mu0 ∧
      p2 ∈ limitCycleInits (-9) (3 / 2) mu0 ∧
      p3 ∈ limitCycleInits (-9) (3 / 2) mu0 ∧
      q1 ∈ limitCycleInits (-9) (3 / 2) mu0 ∧
      q2 ∈ limitCycleInits (-9) (3 / 2) mu0 ∧
      q3 ∈ limitCycleInits (-9) (3 / 2) mu0 := by
  let L1 : ℝ := (-56922 : ℝ) / 100000
  let R1 : ℝ := (-56918 : ℝ) / 100000
  let L2 : ℝ := (-55677 : ℝ) / 100000
  let R2 : ℝ := (-55675 : ℝ) / 100000
  let L3 : ℝ := (-55517 : ℝ) / 100000
  let R3 : ℝ := (-55514 : ℝ) / 100000
  have hL1_m : Mem L1_IV L1 := by simpa [L1_IV, L1] using mem_ivRat (p := -56922) (q := 100000) (by decide)
  have hR1_m : Mem R1_IV R1 := by simpa [R1_IV, R1] using mem_ivRat (p := -56918) (q := 100000) (by decide)
  have hL2_m : Mem L2_IV L2 := by simpa [L2_IV, L2] using mem_ivRat (p := -55677) (q := 100000) (by decide)
  have hR2_m : Mem R2_IV R2 := by simpa [R2_IV, R2] using mem_ivRat (p := -55675) (q := 100000) (by decide)
  have hL3_m : Mem L3_IV L3 := by simpa [L3_IV, L3] using mem_ivRat (p := -55517) (q := 100000) (by decide)
  have hR3_m : Mem R3_IV R3 := by simpa [R3_IV, R3] using mem_ivRat (p := -55514) (q := 100000) (by decide)
  rcases fourEvData_of_cert hL1_m cert_L1 with ⟨dL1, hL1_t1, hL1_t2, hL1_t3, hL1_t4⟩
  rcases fourEvData_of_cert hR1_m cert_R1 with ⟨dR1, hR1_t1, hR1_t2, hR1_t3, hR1_t4⟩
  rcases fourEvData_of_cert hL2_m cert_L2 with ⟨dL2, hL2_t1, hL2_t2, hL2_t3, hL2_t4⟩
  rcases fourEvData_of_cert hR2_m cert_R2 with ⟨dR2, hR2_t1, hR2_t2, hR2_t3, hR2_t4⟩
  rcases twoEvData_of_cert hL3_m cert_L3 with ⟨dL3, hL3_t3, hL3_t4⟩
  rcases twoEvData_of_cert hR3_m cert_R3 with ⟨dR3, hR3_t3, hR3_t4⟩
  have hce := cert_endpoints
  simp only [checkEndpoints, Bool.and_eq_true, decide_eq_true_eq] at hce
  rcases hce with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hDL1, hDR1⟩, hDL2⟩, hDR2⟩, hDL3⟩, hDR3⟩, hQL1⟩, hm1⟩, hm2⟩, hm3⟩
  have hpi4 := Real.pi_lt_four; have hpi3 := Real.pi_gt_three
  have hal0 := alpha_pos; have hal2 := alpha_lt_pi_div_two
  -- Helper to prove `Mem (ivPhi .mid T4 ivOne TWO_PI_IV) (phi .mid t4 1 (2 * pi))`
  have hmem_end : ∀ (T4 : Iv) (t4 : ℝ), Mem T4 t4 → Real.pi + alpha < t4 → t4 < 2 * Real.pi - alpha →
      Mem (ivPhi .mid T4 ivOne TWO_PI_IV) (phi .mid t4 1 (2 * Real.pi)) := fun T4 t4 ht4 hlo hhi =>
    mem_ivPhi .mid ht4 mem_ivOne mem_TWO_PI_IV
      (by rw [abs_of_pos (by linarith)]; linarith)
      (by rw [abs_of_pos (by positivity)]; linarith)
      (by simp only [lam]; rw [abs_of_pos (by linarith)]; linarith)
  -- Family 1 on `[L1, R1]`: strictly decreasing -> `p1 ∈ (L1, R1)`
  rcases build_four_event_family (by unfold L1 R1; norm_num : L1 < R1) dL1 dR1 with
    ⟨X1, hX1_sol, hX1_L, hX1_R, hX1_pi, hX1_cont, hX1_neg, hX1_pos, _, _, _⟩
  have hX1_anti : StrictAntiOn (fun p => X1 p (2 * Real.pi) - p) (Set.Icc L1 R1) :=
    gronwall_strictAnti_two hX1_sol (le_of_lt dR1.h01) (by linarith [dR1.h1a, dR1.ha2])
      (by linarith [dR1.h2p, dL1.hp3]) (by linarith [dL1.h3a, dL1.ha4]) (by linarith [dL1.h4p])
      hX1_neg hX1_pos
      (mem_lt_mem_of_hi_lt_lo mem_TWO_PI_DIV7_IV (mem_ivAdd (mem_ivSub hR1_t2 hR1_t1) (mem_ivSub hL1_t4 hL1_t3)) hm1)
  have hD_L1 : 0 < X1 L1 (2 * Real.pi) - L1 := by
    rw [hX1_L]
    exact mem_pos_of_lo_pos (mem_ivSub (hmem_end L1_T4 dL1.t4 hL1_t4 dL1.ha4 dL1.h4p) hL1_m) hDL1
  have hD_R1 : X1 R1 (2 * Real.pi) - R1 < 0 := by
    rw [hX1_R]
    exact mem_neg_of_hi_neg (mem_ivSub (hmem_end R1_T4 dR1.t4 hR1_t4 dR1.ha4 dR1.h4p) hR1_m) hDR1
  rcases limitCycle_of_strictAnti (by unfold L1 R1; norm_num) hX1_sol hX1_cont hX1_anti hD_L1 hD_R1 with
    ⟨p1, hp1I, hp1_lc, y1, hy1_per, hy1_0, hy1_eq⟩
  -- Family 2 on `[L2, R2]`: strictly increasing -> `p2 ∈ (L2, R2)`
  rcases build_four_event_family (by unfold L2 R2; norm_num : L2 < R2) dL2 dR2 with
    ⟨X2, hX2_sol, hX2_L, hX2_R, _, hX2_cont, _, _, hX2_m1, hX2_m2, hX2_m3⟩
  have hX2_mono : StrictMonoOn (fun p => X2 p (2 * Real.pi) - p) (Set.Icc L2 R2) :=
    gronwall_strictMono_three hX2_sol (le_of_lt dL2.h01) (by linarith [dL2.h1a, dL2.ha2])
      (by linarith [dL2.h2p, dR2.hp3]) (by linarith [dR2.h3a, dR2.ha4]) (by linarith [dR2.h4p])
      hX2_m1 hX2_m2 hX2_m3
      (mem_lt_mem_of_hi_lt_lo (mem_ivAdd (mem_ivSub hL2_t2 hL2_t1) (mem_ivSub hR2_t4 hR2_t3)) mem_TWO_PI_DIV7_IV hm2)
  have hD_L2 : X2 L2 (2 * Real.pi) - L2 < 0 := by
    rw [hX2_L]
    exact mem_neg_of_hi_neg (mem_ivSub (hmem_end L2_T4 dL2.t4 hL2_t4 dL2.ha4 dL2.h4p) hL2_m) hDL2
  have hD_R2 : 0 < X2 R2 (2 * Real.pi) - R2 := by
    rw [hX2_R]
    exact mem_pos_of_lo_pos (mem_ivSub (hmem_end R2_T4 dR2.t4 hR2_t4 dR2.ha4 dR2.h4p) hR2_m) hDR2
  rcases limitCycle_of_strictMono (by unfold L2 R2; norm_num) hX2_sol hX2_cont hX2_mono hD_L2 hD_R2 with
    ⟨p2, hp2I, hp2_lc, y2, hy2_per, hy2_0, _⟩
  -- Family 3 on `[L3, R3]`: strictly decreasing -> `p3 ∈ (L3, R3)`
  rcases build_two_event_family (by unfold L3 R3; norm_num : L3 < R3) dL3 dR3 with
    ⟨X3, hX3_sol, hX3_L, hX3_R, hX3_cont, hX3_pos⟩
  have hX3_anti : StrictAntiOn (fun p => X3 p (2 * Real.pi) - p) (Set.Icc L3 R3) :=
    gronwall_strictAnti_one hX3_sol (by linarith [dL3.hp3]) (by linarith [dL3.h3a, dL3.ha4])
      (by linarith [dL3.h4p]) hX3_pos
      (mem_lt_mem_of_hi_lt_lo mem_TWO_PI_DIV7_IV (mem_ivSub hL3_t4 hL3_t3) hm3)
  have hD_L3 : 0 < X3 L3 (2 * Real.pi) - L3 := by
    rw [hX3_L]
    exact mem_pos_of_lo_pos (mem_ivSub (hmem_end L3_T4 dL3.t4 hL3_t4 dL3.ha4 dL3.h4p) hL3_m) hDL3
  have hD_R3 : X3 R3 (2 * Real.pi) - R3 < 0 := by
    rw [hX3_R]
    exact mem_neg_of_hi_neg (mem_ivSub (hmem_end R3_T4 dR3.t4 hR3_t4 dR3.ha4 dR3.h4p) hR3_m) hDR3
  rcases limitCycle_of_strictAnti (by unfold L3 R3; norm_num) hX3_sol hX3_cont hX3_anti hD_L3 hD_R3 with
    ⟨p3, hp3I, hp3_lc, y3, hy3_per, hy3_0, _⟩
  -- Reflected limit cycles `q_j = -y_j(pi)`
  have hq1_lc : -y1 Real.pi ∈ limitCycleInits (-9) (3 / 2) mu0 := reflection_limitCycleInit hy1_per hy1_0 hp1_lc
  have hq2_lc : -y2 Real.pi ∈ limitCycleInits (-9) (3 / 2) mu0 := reflection_limitCycleInit hy2_per hy2_0 hp2_lc
  have hq3_lc : -y3 Real.pi ∈ limitCycleInits (-9) (3 / 2) mu0 := reflection_limitCycleInit hy3_per hy3_0 hp3_lc
  -- Strict ordering `q3 < q2 < q1 < p1 < p2 < p3`!
  have hp12 : p1 < p2 := by
    have hRL : R1 < L2 := by unfold R1 L2; norm_num
    linarith [hp1I.2, hp2I.1]
  have hp23 : p2 < p3 := by
    have hRL : R2 < L3 := by unfold R2 L3; norm_num
    linarith [hp2I.2, hp3I.1]
  have hsol_y : ∀ (y : ℝ → ℝ), IsPeriodicSol (-9) (3 / 2) mu0 y → IsSolOn y 0 Real.pi :=
    fun y hy t _ => hasDerivAt_eq (hy.1 t) (by unfold rhs; ring)
  have hy12_pi : y1 Real.pi < y2 Real.pi :=
    ode_strict_order (le_of_lt Real.pi_pos) (hsol_y y1 hy1_per) (hsol_y y2 hy2_per)
      (by rw [hy1_0, hy2_0]; exact hp12) Real.pi ⟨le_of_lt Real.pi_pos, le_rfl⟩
  have hy23_pi : y2 Real.pi < y3 Real.pi :=
    ode_strict_order (le_of_lt Real.pi_pos) (hsol_y y2 hy2_per) (hsol_y y3 hy3_per)
      (by rw [hy2_0, hy3_0]; exact hp23) Real.pi ⟨le_of_lt Real.pi_pos, le_rfl⟩
  have hL1_y1_pi : X1 L1 Real.pi < y1 Real.pi :=
    ode_strict_order (le_of_lt Real.pi_pos)
      (isSolOn_mono (hX1_sol L1 ⟨le_rfl, by unfold L1 R1; norm_num⟩).1 le_rfl (by linarith))
      (hsol_y y1 hy1_per)
      (by rw [(hX1_sol L1 ⟨le_rfl, by unfold L1 R1; norm_num⟩).2, hy1_0]; exact hp1I.1)
      Real.pi ⟨le_of_lt Real.pi_pos, le_rfl⟩
  have hQ_L1 : 0 < X1 L1 Real.pi + L1 := by
    rw [hX1_pi]
    have hmem_xpi : Mem (ivPhi .mid L1_T2 ivNegOne PI_IV) (phi .mid dL1.t2 (-1) Real.pi) :=
      mem_ivPhi .mid hL1_t2 mem_ivNegOne mem_PI_IV
        (by rw [abs_of_pos (by linarith [dL1.ha2])]; linarith [dL1.h2p])
        (by rw [abs_of_pos Real.pi_pos]; linarith)
        (by simp only [lam]; rw [abs_of_pos (by linarith [dL1.h2p])]; linarith [dL1.ha2])
    exact mem_pos_of_lo_pos (mem_ivAdd hmem_xpi hL1_m) hQL1
  have hq1_lt_p1 : -y1 Real.pi < p1 := by linarith [hp1I.1]
  exact ⟨p1, p2, p3, -y1 Real.pi, -y2 Real.pi, -y3 Real.pi,
    by linarith, by linarith, hq1_lt_p1, hp12, hp23,
    hp1_lc, hp2_lc, hp3_lc, hq1_lc, hq2_lc, hq3_lc⟩

end OMAProof250706705

theorem OMA.disproof :
    ¬ (type_of% @OMA.S_arxiv_2507_06705.main) := by
  intro hmain
  have h5 := (hmain (-9) (3 / 2) (by norm_num)).1 OMAProof250706705.mu0 OMAProof250706705.mu0_pos
  rcases OMAProof250706705.exists_six_limitCycles with
    ⟨p1, p2, p3, q1, q2, q3, h1, h2, h3, h4, h5lt, hp1, hp2, hp3, hq1, hq2, hq3⟩
  let F : Finset ℝ := {q3, q2, q1, p1, p2, p3}
  have hF_card : F.card = 6 := by
    simp only [F]
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; intro h; rcases h with h | h | h | h | h <;> linarith)]
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; intro h; rcases h with h | h | h | h <;> linarith)]
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; intro h; rcases h with h | h | h <;> linarith)]
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; intro h; rcases h with h | h <;> linarith)]
    rw [Finset.card_pair (ne_of_lt h5lt)]
  have hsub : (F : Set ℝ) ⊆ OMA.S_arxiv_2507_06705.limitCycleInits (-9) (3 / 2) OMAProof250706705.mu0 := by
    intro x hx
    simp only [F, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have h6le : (6 : ℕ∞) ≤ (OMA.S_arxiv_2507_06705.limitCycleInits (-9) (3 / 2) OMAProof250706705.mu0).encard := by
    calc (6 : ℕ∞) = (F.card : ℕ∞) := by rw [hF_card]; rfl
      _ = (F : Set ℝ).encard := (Set.encard_coe_eq_coe_finsetCard F).symm
      _ ≤ (OMA.S_arxiv_2507_06705.limitCycleInits (-9) (3 / 2) OMAProof250706705.mu0).encard :=
          Set.encard_le_encard hsub
  have hcontra : (6 : ℕ∞) ≤ (5 : ℕ∞) := le_trans h6le h5
  norm_num at hcontra


