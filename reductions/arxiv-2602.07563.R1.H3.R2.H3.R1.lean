import OMAReductions.R_arxiv_2602_07563_R1_H3_R2
import Mathlib

/-!
# Abel polynomials and a quadratic cutoff for Wästlund's matching recurrence

For any feasible n, if m ≥ 2k and m^k < 2(m-k)^k, the terminal value
does not vanish anywhere in the open half-plane Re z < mn/k.
In particular this holds for all m > 2k². Only the recurrence is needed.
The integral representation is a separate step of the original problem.

Divide each row by its first entry and a falling-factorial normalization.
In coordinates P_r(j) = choose(j,r) (m-r)^(j-r), one step has two parts.
* A rescaling by v^j changes the coefficients by an Abel matrix with
  nonpositive off-diagonal entries. Its absolute column weights at j=k
  are exactly (2 v^r - v^k) P_r(k).
* The row recurrence is diagonal in these coordinates. Its multipliers
  have modulus at most one in the indicated half-plane and preserve a₀.

The weighted sum of coefficient norms grows by at most v^(-k) each step.
Telescoping gives a bound strictly below twice the constant contribution,
which rules out cancellation. The remaining disk problems distinguish
m < 2k, where the sign estimate can fail, from the intermediate range.

Source: Johan Wästlund, arXiv:2602.07563, equations (30), (41) and
Conjecture 11. The parent reduction is by @thomasharvey94. The normalization
and treatment of the diagonal build on @jmillertasirio's PR 324311.
-/

open Finset

namespace OMA.R_arxiv_2602_07563_R1_H3_R2_H3_R1

/-- The near-square range. -/
def H1 : Prop :=
  ∀ k m n : ℕ, 5 ≤ k → k ≤ n → n ≤ m → m < 2*k →
    ∀ z : ℂ, ‖z‖ < ((m : ℝ) * n) / k →
      ∀ L : ℕ → ℕ → ℂ,
        L 0 0 = 1 →
        (∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ j : ℕ, j < i →
          (((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) - ((i - j : ℕ) : ℂ) * z) * L i j =
            ((n - k + i : ℕ) : ℂ) * L (i - 1) j +
              if j = 0 then 0
              else ((i - j + 1 : ℕ) : ℂ) * ((m - j : ℕ) : ℂ) * z * L i (j - 1) +
                ((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) * L (i - 1) (j - 1)) →
        (∀ i : ℕ, 1 ≤ i → i ≤ k →
          ((n - k + i : ℕ) : ℂ) * L i i =
            z * L i (i - 1) + ((n - k + i : ℕ) : ℂ) * L (i - 1) (i - 1)) →
        L k k ≠ 0

/-- Remaining rectangles up to the exact power cutoff. -/
def H2 : Prop :=
  ∀ k m n : ℕ, 5 ≤ k → k ≤ n → n ≤ m → 2*k ≤ m → m ≤ 2*k^2 → 2*(m-k)^k ≤ m^k →
    ∀ z : ℂ, ‖z‖ < ((m : ℝ) * n) / k →
      ∀ L : ℕ → ℕ → ℂ,
        L 0 0 = 1 →
        (∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ j : ℕ, j < i →
          (((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) - ((i - j : ℕ) : ℂ) * z) * L i j =
            ((n - k + i : ℕ) : ℂ) * L (i - 1) j +
              if j = 0 then 0
              else ((i - j + 1 : ℕ) : ℂ) * ((m - j : ℕ) : ℂ) * z * L i (j - 1) +
                ((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) * L (i - 1) (j - 1)) →
        (∀ i : ℕ, 1 ≤ i → i ≤ k →
          ((n - k + i : ℕ) : ℂ) * L i i =
            z * L i (i - 1) + ((n - k + i : ℕ) : ℂ) * L (i - 1) (i - 1)) →
        L k k ≠ 0

namespace MatchAbel

lemma pivot_pos {M : ℝ} {i r : ℕ} {w : ℂ} (hi : 0 < i) (hmi : (i:ℝ) < M) (hr : r ≤ i) (hw : 0 < w.re) :
    0 < (M * ((i:ℂ)-r) * w + ((M:ℂ)-i)*r).re := by
  have hM : 0 < M := lt_trans (by positivity) hmi
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
    mul_zero, zero_mul, sub_zero, add_zero]
  rcases eq_or_lt_of_le hr with e|e
  · subst r
    rw [sub_self, mul_zero, zero_mul, zero_add]
    exact mul_pos (sub_pos.mpr hmi) (by positivity)
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (mul_pos hM (sub_pos.mpr (by exact_mod_cast e))) hw)
      (mul_nonneg (sub_nonneg.mpr hmi.le) (by positivity))

lemma pivot_ne {M : ℝ} {i r : ℕ} {w : ℂ} (hi : 0 < i) (hmi : (i:ℝ) < M) (hr : r ≤ i) (hw : 0 < w.re) :
    M * ((i:ℂ)-r) * w + ((M:ℂ)-i)*r ≠ 0 :=
  fun h => by simpa [h] using pivot_pos hi hmi hr hw

lemma eigen_algebra (a b c g I J R U W : ℂ) (hn : U-R ≠ 0)
    (hb : (U-R)*J*c = (J-R)*b)
    (hg : (U*(I-R)*W+(U-I)*R)*g = U*(I-R)*W) :
    (U*(I-J)*W+(U-I)*J) * (g*a*b) - U*(1-W)*(U-I)*J * (g*a*c) =
      U*W*((I-J)*(a*b)+(U-I)*J*(a*c)) := by
  apply mul_left_cancel₀ hn
  linear_combination (U-J)*a*b*hg - U*(U-I)*a*((1-W)*g+W)*hb

set_option maxHeartbeats 1200000 in
lemma row_algebra (M N I J z w A B D E d e P X Y U V f g p q : ℂ)
    (hn : D*A*N ≠ 0)
    (hw : M*N*w = M*N-I*z)
    (ht : A*M*w = B)
    (hd : (I-J)*D = I*d)
    (he : J*D = (I-J+1)*(M-J)*E)
    (hc : J*D = I*(M-J)*e)
    (hf : D*A*f = X*(P*(M-I))) (hp : E*A*p = Y*P)
    (hg : d*B*g = U*(P*(M-I))) (hq : e*B*q = V*P)
    (hr : ((M-J)*N-(I-J)*z)*X =
      N*U+(I-J+1)*(M-J)*z*Y+(M-J)*N*V) :
    (M*(I-J)*w+(M-I)*J)*f - M*(1-w)*(M-I)*J*p =
      M*w*((I-J)*g+(M-I)*J*q) := by
  have ha : (M*(I-J)*w+(M-I)*J)*N = I*((M-J)*N-(I-J)*z) := by
    linear_combination (I-J)*hw
  have hb : M*(1-w)*N = I*z := by linear_combination -hw
  apply mul_left_cancel₀ hn
  calc
    _ = ((M*(I-J)*w+(M-I)*J)*N)*(D*A*f) -
        (M*(1-w)*N)*(M-I)*(J*D)*A*p := by ring
    _ = I*P*(M-I)*(N*U+(M-J)*N*V) := by
      rw [ha, hb, he, hf]
      linear_combination I*(M-I)*P*hr - I*z*(M-I)*(I-J+1)*(M-J)*hp
    _ = N*(A*M*w)*((I-J)*D)*g + N*(A*M*w)*(M-I)*(J*D)*q := by
      rw [ht, hd, hc]
      linear_combination -N*I*hg - N*(M-I)*I*(M-J)*hq
    _ = _ := by ring

lemma col_param {k m i : ℕ} (hm : 2*k ≤ m) (hi : i+1 ≤ k) :
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧ (1-v)*m ≤ 2 ∧
      v*((m:ℝ)-i) = (m:ℝ) - (↑(i+1:ℕ):ℝ) := by
  have hp : 0 < (m:ℝ)-i := sub_pos.mpr (by exact_mod_cast (by omega : i < m))
  have hq : 0 ≤ (m:ℝ)-↑(i+1:ℕ) := sub_nonneg.mpr
    (by exact_mod_cast (by omega : i+1 ≤ m))
  refine ⟨((m:ℝ)-↑(i+1:ℕ))/(m-i), div_nonneg hq hp.le, (div_le_one hp).mpr ?_, ?_,
    div_mul_cancel₀ _ hp.ne'⟩
  · push_cast
    linarith
  · have hab : (2:ℝ)*i ≤ m := by exact_mod_cast (by omega : 2*i ≤ m)
    push_cast
    field_simp
    linarith

lemma row_param {k m n i : ℕ} {z : ℂ} (hm : 0 < m) (hkn : k ≤ n) (hi : 0 < i) (hik : i ≤ k)
    (hz : z.re < (m:ℝ)*n/k) :
    ∃ w : ℂ, 0 < w.re ∧
      (m:ℂ)*(↑(n-k+i:ℕ):ℂ)*w = m*(↑(n-k+i:ℕ):ℂ)-(i:ℂ)*z := by
  have hk : 0 < k := by omega
  have hN : 0 < n-k+i := by omega
  have hpos : 0 < (m:ℝ)*(↑(n-k+i:ℕ):ℝ) := by positivity
  have hbound : (i:ℝ)*z.re < (m:ℝ)*(↑(n-k+i:ℕ):ℝ) := by
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_left hz (by positivity : (0:ℝ) < i)) ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0:ℝ) < k)]
    have hi' : (i:ℝ) ≤ k := by exact_mod_cast hik
    have hnk : 0 ≤ (n:ℝ) - k := sub_nonneg.mpr (by exact_mod_cast hkn)
    rw [Nat.cast_add, Nat.cast_sub hkn]
    linarith only [mul_nonneg (by positivity : (0:ℝ) ≤ m)
      (mul_nonneg (sub_nonneg.mpr hi') hnk)]
  refine ⟨1 - (↑((i:ℝ)/(m*↑(n-k+i:ℕ))) : ℂ)*z, ?_, ?_⟩
  · simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rw [div_mul_eq_mul_div]
    exact sub_pos.mpr ((div_lt_one hpos).mpr hbound)
  · push_cast
    have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have hN' : (↑(n-k:ℕ):ℂ) + i ≠ 0 := by
      rw [← Nat.cast_add]
      exact_mod_cast hN.ne'
    field_simp

/-- Bernoulli's inequality gives a simple quadratic cutoff. -/
lemma quadratic {k m : ℕ} (hkm : k ≤ m) (hm : 2*k^2 < m) :
    m^k < 2*(m-k)^k := by
  have hp : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hu : (k:ℝ) ≤ m := by exact_mod_cast hkm
  have ht : 2*(k:ℝ)^2 < m := by exact_mod_cast hm
  have hc : -2 ≤ -(k:ℝ)/m := (le_div_iff₀ hp).mpr (by linarith)
  have hf : (1:ℝ)/2 < 1 + k * (-(k:ℝ)/m) := by
    field_simp
    linarith
  have hb := hf.trans_le (one_add_mul_le_pow hc k)
  rw [show 1 + -(k:ℝ)/m = ((m:ℝ)-k)/m by field_simp; ring, div_pow,
    div_lt_div_iff₀ (by norm_num : (0:ℝ) < 2) (pow_pos hp k),
    one_mul, mul_comm _ (2:ℝ), ← Nat.cast_sub hkm] at hb
  exact_mod_cast hb

set_option maxHeartbeats 8000000 in
/-- A zero-free half-plane for Wästlund's recurrence in the wide range. -/
theorem wide :
    ∀ {k m n : ℕ} {z : ℂ} {L : ℕ → ℕ → ℂ},
      (L 0 0 = 1 ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ j : ℕ, j < i →
          (((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) - ((i - j : ℕ) : ℂ) * z) * L i j =
            ((n - k + i : ℕ) : ℂ) * L (i - 1) j +
              if j = 0 then 0
              else ((i - j + 1 : ℕ) : ℂ) * ((m - j : ℕ) : ℂ) * z * L i (j - 1) +
                ((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) * L (i - 1) (j - 1)) ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ k →
          ((n - k + i : ℕ) : ℂ) * L i i =
            z * L i (i - 1) + ((n - k + i : ℕ) : ℂ) * L (i - 1) (i - 1))) →
      0 < k → 2*k ≤ m → k ≤ n → m^k < 2*(m-k)^k →
      z.re < (m:ℝ)*n/k → L k k ≠ 0 := by
  /- Abel polynomials with unit spacing. -/
  let ab (x : ℝ) (j : ℕ) : ℝ := match j with
    | 0 => 1
    | n+1 => x * (x + (n+1 : ℕ))^n

  have ab_deriv (n : ℕ) (x : ℝ) :
      HasDerivAt (fun u => ab u (n+1)) ((↑(n+1 : ℕ) : ℝ) * ab (x+1) n) x := by
    cases n with
    | zero => simpa [ab] using hasDerivAt_id' x
    | succ n =>
      have hd := (hasDerivAt_id' x).mul
        (((hasDerivAt_id' x).add_const (↑(n+1+1 : ℕ) : ℝ)).fun_pow (n+1))
      convert hd using 1 <;> try rfl
      simp only [ab]
      rw [Nat.add_sub_cancel, pow_succ]
      push_cast
      ring

  /- Abel's binomial identity, proved by differentiation in x. -/
  have expansion (n : ℕ) (x y : ℝ) :
      ∑ j ∈ range (n+1), (n.choose j : ℝ) * ab x j * (y-j)^(n-j) = (x+y)^n := by
    induction n generalizing x y with
    | zero => simp [ab]
    | succ n ih =>
      let F (t : ℝ) :=
        ∑ j ∈ range (n+1), (↑((n+1).choose (j+1)) : ℝ) * ab t (j+1) * (y-(j+1:ℕ))^(n-j)
      have hd (t : ℝ) : HasDerivAt (fun u => F u - (u+y)^(n+1)) 0 t := by
        have hsum : HasDerivAt F
            (∑ j ∈ range (n+1), (↑((n+1).choose (j+1)) : ℝ) *
              ((↑(j+1:ℕ) : ℝ) * ab (t+1) j) * (y-(j+1:ℕ))^(n-j)) t := by
          apply HasDerivAt.fun_sum
          intro j _
          exact ((ab_deriv j t).const_mul _).mul_const _
        have h' := hsum.sub (((hasDerivAt_id' t).add_const y).fun_pow (n+1))
        convert h' using 1 <;> try rfl
        have ht := ih (t+1) (y-1)
        rw [show t+1+(y-1) = t+y by ring] at ht
        rw [Nat.add_sub_cancel, ← ht, mul_one, Finset.mul_sum]
        symm
        apply sub_eq_zero.mpr
        apply sum_congr rfl
        intro j _
        have h : ((n+1:ℕ) : ℝ) * n.choose j =
            ↑((n+1).choose (j+1)) * ((j+1:ℕ) : ℝ) := by
          exact_mod_cast Nat.add_one_mul_choose_eq n j
        rw [show y-((j+1:ℕ):ℝ) = y-1-j by push_cast; ring]
        linear_combination -ab (t+1) j * (y-1-j)^(n-j) * h
      have h := is_const_of_deriv_eq_zero
        (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) x 0
      have h0 : F 0 = 0 := by simp [F, ab]
      rw [h0, zero_add] at h
      rw [sum_range_succ']
      simp only [Nat.add_sub_add_right, Nat.choose_zero_right, Nat.cast_one,
        ab, Nat.cast_zero, sub_zero, Nat.sub_zero, one_mul]
      simp only [F, ab] at h
      linarith

  /- Common eigenbasis of the triangular row updates. -/
  let basis (M : ℝ) (j r : ℕ) : ℝ := j.choose r * (M-r)^(j-r)

  /- In this basis, multiplying the j-th coordinate by v^j is triangular. -/
  let mix (M v : ℝ) (s r : ℕ) : ℝ :=
    s.choose r * v^r * ab ((v-1)*(M-r)) (s-r)

  have basis_zero {M : ℝ} {j r : ℕ} (h : j < r) : basis M j r = 0 := by
    simp [basis, Nat.choose_eq_zero_of_lt h]

  have mix_zero {M v : ℝ} {s r : ℕ} (h : s < r) : mix M v s r = 0 := by
    simp [mix, Nat.choose_eq_zero_of_lt h]

  have basis_nn {M : ℝ} {j r : ℕ} (hm : (r:ℝ) ≤ M) : 0 ≤ basis M j r := by
    unfold basis
    exact mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hm) _)

  have mix_diag (M v : ℝ) (r : ℕ) : mix M v r r = v^r := by
    simp [mix, ab]

  have mix_formula (M v : ℝ) {j k : ℕ} (hj : j ≤ k) (r : ℕ) :
      ∑ s ∈ range (k+1), mix M v s r * basis M j s = v^j * basis M j r := by
    rw [← sum_subset (show range (j+1) ⊆ range (k+1) from range_mono (by omega))
          (show ∀ s ∈ range (k+1), s ∉ range (j+1) → mix M v s r * basis M j s = 0 from by
            intro s _ hn
            rw [basis_zero (show j < s by simp at hn; omega), mul_zero])]
    by_cases hr : j < r
    · rw [basis_zero hr, mul_zero]
      exact sum_eq_zero fun s hs => by rw [mix_zero (show s < r by simp at hs; omega), zero_mul]
    have hrj : r ≤ j := le_of_not_gt hr
    rw [← sum_range_add_sum_Ico _ (show r ≤ j+1 by omega)]
    rw [sum_eq_zero (s := range r) (fun s hs => by rw [mix_zero (mem_range.mp hs), zero_mul]),
        zero_add, sum_Ico_eq_sum_range, show j+1-r = j-r+1 by omega]
    calc
      _ = ((j.choose r:ℝ)*v^r) *
          ∑ a ∈ range (j-r+1), ((j-r).choose a:ℝ) * ab ((v-1)*(M-r)) a *
            (M-r-a)^(j-r-a) := by
        rw [mul_sum]
        refine sum_congr rfl fun a ha => ?_
        unfold mix basis
        have hc : (j.choose (r+a) : ℝ) * (r+a).choose r =
            (j.choose r : ℝ) * (j-r).choose a := by
          exact_mod_cast (by simpa using (Nat.choose_mul (n:=j) (Nat.le_add_right r a)) :
            j.choose (r+a) * (r+a).choose r = j.choose r * (j-r).choose a)
        rw [Nat.add_sub_cancel_left, ← Nat.sub_sub, Nat.cast_add, ← sub_sub]
        linear_combination v^r * ab ((v-1)*(M-r)) a * (M-r-a)^(j-r-a) * hc
      _ = _ := by
        rw [expansion, show (v-1)*(M-r)+(M-r)=v*(M-r) by ring, mul_pow]
        unfold basis
        conv_rhs => lhs; rw [← Nat.add_sub_of_le hrj, pow_add]
        ring

  have mix_nonpos {M v : ℝ} {r s : ℕ} (hv : 0 ≤ v) (hv1 : v ≤ 1) (hm : (r:ℝ) ≤ M)
      (hgap : (1-v)*M ≤ 2) (hne : s ≠ r) : mix M v s r ≤ 0 := by
    rcases lt_or_gt_of_ne hne with hl|hg
    · rw [mix_zero hl]
    have hx : (v-1)*(M-r) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hm)
    have hy : -2 ≤ (v-1)*(M-r) := by
      nlinarith [mul_nonneg (show 0 ≤ 1-v by linarith) (show 0 ≤ (r:ℝ) by positivity)]
    unfold mix
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    generalize hd : s-r = d
    cases d with
    | zero => omega
    | succ d =>
      simp only [ab]
      apply mul_nonpos_of_nonpos_of_nonneg hx
      cases d with
      | zero => simp
      | succ e =>
        apply pow_nonneg
        push_cast
        linarith [(show 0 ≤ (e:ℝ) by positivity)]

  have column_cost {M v : ℝ} {k r : ℕ} (hv : 0 ≤ v) (hv1 : v ≤ 1) (hM : (k:ℝ) ≤ M)
      (hgap : (1-v)*M ≤ 2) (hr : r ≤ k) :
      v^k * (∑ s ∈ range (k+1), |mix M v s r| * basis M k s) ≤ basis M k r := by
    have hrM := le_trans (Nat.cast_le.mpr hr) hM
    have hid :
        ∑ s ∈ range (k+1), |mix M v s r| * basis M k s =
        (2*v^r-v^k) * basis M k r := by
      have hterm : ∀ s, |mix M v s r| * basis M k s =
          (if r=s then 2*v^r*basis M k r else 0) - mix M v s r * basis M k s := by
        intro s
        by_cases he : r=s
        · subst s
          rw [if_pos rfl, mix_diag, abs_of_nonneg (pow_nonneg hv _)]
          ring
        · rw [if_neg he, abs_of_nonpos (mix_nonpos hv hv1 hrM hgap (Ne.symm he))]
          ring
      simp_rw [hterm]
      rw [sum_sub_distrib, mix_formula M v le_rfl r, sum_ite_eq, if_pos (mem_range.mpr (by omega))]
      ring
    rw [hid, ← mul_assoc]
    apply mul_le_of_le_one_left (basis_nn hrM)
    have hlt : v^r ≤ 1 := pow_le_one₀ hv hv1
    nlinarith [mul_le_of_le_one_right (pow_nonneg hv k) hlt, sq_nonneg (1-v^k)]

  let value (k : ℕ) (M : ℝ) (a : ℕ → ℂ) (j : ℕ) : ℂ :=
    ∑ r ∈ range (k+1), a r * (basis M j r : ℂ)

  let cost (k : ℕ) (M : ℝ) (a : ℕ → ℂ) : ℝ :=
    ∑ r ∈ range (k+1), ‖a r‖ * basis M k r

  let adjust (k : ℕ) (M v : ℝ) (a : ℕ → ℂ) (s : ℕ) : ℂ :=
    ∑ r ∈ range (k+1), a r * (mix M v s r : ℂ)

  have adjust_value {M v : ℝ} {k j : ℕ} (a : ℕ → ℂ) (hj : j ≤ k) :
      value k M (adjust k M v a) j = (v:ℂ)^j * value k M a j := by
    unfold value adjust
    simp_rw [sum_mul]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    simp_rw [mul_assoc]
    rw [← mul_sum]
    have h := congrArg (fun x : ℝ => (x:ℂ)) (mix_formula M v hj r)
    push_cast at h
    rw [h]
    ring

  have adjust_first (k : ℕ) (M v : ℝ) (a : ℕ → ℂ) : adjust k M v a 0 = a 0 := by
    unfold adjust
    rw [sum_eq_single_of_mem 0 (by simp)]
    · simp [mix_diag]
    intro b _ hb
    rw [mix_zero (Nat.pos_of_ne_zero hb)]
    simp

  have adjust_cost {M v : ℝ} {k : ℕ} (a : ℕ → ℂ) (hv : 0 ≤ v) (hv1 : v ≤ 1) (hM : (k:ℝ) ≤ M)
      (hgap : (1-v)*M ≤ 2) : v^k * cost k M (adjust k M v a) ≤ cost k M a := by
    have pn := pow_nonneg hv k
    unfold cost adjust
    calc
      _ ≤ v^k * ∑ s ∈ range (k+1), (∑ r ∈ range (k+1), ‖a r‖ * |mix M v s r|) *
          basis M k s := by
        apply mul_le_mul_of_nonneg_left _ pn
        refine sum_le_sum fun s hs => mul_le_mul_of_nonneg_right ?_
          (basis_nn (le_trans (Nat.cast_le.mpr (show s ≤ k by simpa using hs)) hM))
        apply (norm_sum_le _ _).trans
        simp [Complex.norm_real, Real.norm_eq_abs]
      _ = ∑ r ∈ range (k+1), ‖a r‖ * (v^k *
            ∑ s ∈ range (k+1), |mix M v s r| * basis M k s) := by
        simp_rw [sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      _ ≤ _ := by
        exact sum_le_sum fun r hr => mul_le_mul_of_nonneg_left
          (column_cost hv hv1 hM hgap (by simpa using hr)) (norm_nonneg _)

  have basis_rec (M : ℝ) (j r : ℕ) :
      (M-r) * j * basis M (j-1) r = (j-(r:ℝ)) * basis M j r := by
    cases j with
    | zero =>
      cases r with
      | zero => simp
      | succ r => simp [basis_zero]
    | succ j =>
      by_cases hr : r ≤ j
      · have hc : (j.choose r:ℝ) * ((j+1:ℕ) : ℝ) =
            ((j+1).choose r:ℝ) * (((j+1:ℕ):ℝ)-r) := by
          have h := congrArg (fun n : ℕ => (n:ℝ)) (Nat.choose_mul_succ_eq j r)
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at h
          exact h
        simp only [Nat.add_sub_cancel, basis, show j+1-r = j-r+1 by omega, pow_succ]
        linear_combination (M-r) * (M-r)^(j-r) * hc
      · have h : j < r := by omega
        rw [Nat.add_sub_cancel, basis_zero h, mul_zero]
        rcases eq_or_lt_of_le (show j+1 ≤ r from h) with e|e
        · rw [e, sub_self, zero_mul]
        · rw [basis_zero e, mul_zero]

  let gain (M : ℝ) (i : ℕ) (w : ℂ) (r : ℕ) : ℂ :=
    M * ((i:ℂ)-r) * w / (M * ((i:ℂ)-r) * w + ((M:ℂ)-i) * r)

  have norm_gain {M : ℝ} {i r : ℕ} {w : ℂ} (hi : 0 < i) (hmi : (i:ℝ) < M) (hr : r ≤ i) (hw : 0 < w.re) :
      ‖gain M i w r‖ ≤ 1 := by
    have hM : 0 ≤ M := le_trans (by positivity) hmi.le
    let a := M * ((i:ℂ)-r) * w
    let b := (M-(i:ℝ)) * r
    have ha : 0 ≤ a.re := by
      simp [a]
      exact mul_nonneg (mul_nonneg hM (sub_nonneg.mpr (by exact_mod_cast hr))) hw.le
    have hb : 0 ≤ b := mul_nonneg (sub_nonneg.mpr hmi.le) (by positivity)
    unfold gain
    rw [norm_div, div_le_one (norm_pos_iff.mpr (pivot_ne hi hmi hr hw))]
    rw [show ((M:ℂ)-i)*r = (b:ℂ) by simp [b]]
    change ‖a‖ ≤ ‖a + (b:ℂ)‖
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [mul_nonneg ha hb]

  have gain_zero {M : ℝ} {i : ℕ} {w : ℂ} (hi : 0 < i) (hmi : (i:ℝ) < M) (hw : 0 < w.re) :
      gain M i w 0 = 1 := by
    have h := pivot_ne hi hmi (Nat.zero_le i) hw
    simp only [Nat.cast_zero, mul_zero, add_zero] at h
    simp only [gain, Nat.cast_zero, mul_zero, add_zero, div_self h]

  let advance (i : ℕ) (M : ℝ) (w : ℂ) (a : ℕ → ℂ) (r : ℕ) : ℂ :=
    if r ≤ i then gain M i w r * a r else 0

  have advance_cost {M : ℝ} {k i : ℕ} {w : ℂ} (a : ℕ → ℂ) (hi : 0 < i) (hmi : (i:ℝ) < M)
      (hk : (k:ℝ) ≤ M) (hw : 0 < w.re) :
      cost k M (advance i M w a) ≤ cost k M a := by
    refine sum_le_sum fun r hr => mul_le_mul_of_nonneg_right ?_
      (basis_nn (le_trans (Nat.cast_le.mpr (show r ≤ k by simpa using hr)) hk))
    unfold advance
    split_ifs with h
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_gain hi hmi h hw)
    · simp

  /- Normalized version of the row of the matching recursion. -/
  let rowLaw (i : ℕ) (M : ℝ) (w : ℂ) (f g : ℕ → ℂ) : Prop :=
    ∀ j ≤ i,
      (M*((i:ℂ)-j)*w+((M:ℂ)-i)*j) * f j - M*(1-w)*((M:ℂ)-i)*j * f (j-1) =
      M*w*(((i:ℂ)-j)*g j+((M:ℂ)-i)*j*g (j-1))

  have eigen_law {M : ℝ} {i : ℕ} {w : ℂ} (k : ℕ) (a : ℕ → ℂ) (hi : 0 < i) (hmi : (i:ℝ) < M) (hw : 0 < w.re) :
      rowLaw i M w (value k M (advance i M w a)) (value k M a) := by
    intro j hj
    unfold value
    simp_rw [mul_sum]
    rw [← sum_sub_distrib, ← sum_add_distrib]
    simp_rw [mul_sum]
    refine sum_congr rfl fun r _ => ?_
    by_cases hr : r ≤ i
    · have hn : (M:ℂ)-r ≠ 0 := by
        have h : M-(r:ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr
          (lt_of_le_of_lt (Nat.cast_le.mpr hr) hmi))
        exact_mod_cast h
      have hb := congrArg (fun u : ℝ => (u:ℂ)) (basis_rec M j r)
      push_cast at hb
      have hg : (M*((i:ℂ)-r)*w+((M:ℂ)-i)*r)*gain M i w r = M*((i:ℂ)-r)*w :=
        mul_div_cancel₀ _ (pivot_ne hi hmi hr hw)
      simp only [advance, if_pos hr]
      exact eigen_algebra _ _ _ _ _ _ _ _ _ hn hb hg
    · rw [basis_zero (show j < r by omega), basis_zero (show j-1 < r by omega)]
      simp

  have unique_row {M : ℝ} {i j : ℕ} {w : ℂ} {f f' g : ℕ → ℂ} (hi : 0 < i) (hmi : (i:ℝ) < M) (hw : 0 < w.re)
      (hf : rowLaw i M w f g) (hf' : rowLaw i M w f' g) (hj : j ≤ i) :
      f j = f' j := by
    induction j with
    | zero =>
      apply mul_left_cancel₀ (pivot_ne hi hmi hj hw)
      have he := (hf 0 hj).trans (hf' 0 hj).symm
      simpa using he
    | succ j ih =>
      apply mul_left_cancel₀ (pivot_ne hi hmi hj hw)
      have he := (hf (j+1) hj).trans (hf' (j+1) hj).symm
      rw [Nat.add_sub_cancel, ih (by omega)] at he
      exact sub_left_inj.mp he

  /- Equation (41), with the diagonal separated as in (30). -/
  let Raw (k m n : ℕ) (z : ℂ) (L : ℕ → ℕ → ℂ) : Prop :=
    L 0 0 = 1 ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ j : ℕ, j < i →
      (((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) - ((i - j : ℕ) : ℂ) * z) * L i j =
        ((n - k + i : ℕ) : ℂ) * L (i - 1) j +
          if j = 0 then 0
          else ((i - j + 1 : ℕ) : ℂ) * ((m - j : ℕ) : ℂ) * z * L i (j - 1) +
            ((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) * L (i - 1) (j - 1)) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ k →
      ((n - k + i : ℕ) : ℂ) * L i i =
        z * L i (i - 1) + ((n - k + i : ℕ) : ℂ) * L (i - 1) (i - 1))

  have col_ne {k m n i : ℕ} {z : ℂ} {L : ℕ → ℕ → ℂ} (h : Raw k m n z L) (hi : i ≤ k) : L i 0 ≠ 0 := by
    induction i with
    | zero => rw [h.1]; exact one_ne_zero
    | succ i ih =>
      have e := h.2.1 (i+1) (by omega) hi 0 (by omega)
      simp only [if_true, add_zero, Nat.add_sub_cancel] at e
      intro he
      rw [he, mul_zero] at e
      have hN : ((n-k+(i+1):ℕ):ℂ) ≠ 0 := by exact_mod_cast (by omega : n-k+(i+1) ≠ 0)
      exact (mul_ne_zero hN (ih (by omega))) e.symm

  let den (m i j : ℕ) : ℂ :=
    (i.choose j : ℂ) * ∏ t ∈ range j, ((m:ℂ) - (↑(t+1:ℕ) : ℂ))

  have den_ne {m i j : ℕ} (hi : i < m) (hj : j ≤ i) : den m i j ≠ 0 := by
    refine mul_ne_zero (by exact_mod_cast (Nat.choose_pos hj).ne') ?_
    apply prod_ne_zero_iff.mpr
    intro t ht
    apply sub_ne_zero.mpr
    simp only [mem_range] at ht
    exact_mod_cast (by omega : m ≠ t+1)

  have den_down (m i j : ℕ) (hj : j ≤ i+1) :
      ((↑(i+1:ℕ):ℂ)-j)*den m (i+1) j = (↑(i+1:ℕ):ℂ) * den m i j := by
    unfold den
    rw [← mul_assoc, ← mul_assoc, ← Nat.cast_sub hj]
    congr 1
    exact_mod_cast (by simpa [mul_comm] using (Nat.choose_mul_succ_eq i j).symm :
        (i+1-j)*(i+1).choose j = (i+1)*i.choose j)

  have den_corner (m i j : ℕ) :
      (↑(j+1:ℕ):ℂ)*den m (i+1) (j+1) =
        (↑(i+1:ℕ):ℂ)*((m:ℂ)-(↑(j+1:ℕ):ℂ))*den m i j := by
    have hc := congrArg (fun t : ℕ => (t:ℂ)) (Nat.add_one_mul_choose_eq i j)
    rw [Nat.cast_mul, Nat.cast_mul] at hc
    simp only [den, prod_range_succ]
    linear_combination -((m:ℂ)-(↑(j+1:ℕ):ℂ)) *
      (∏ t ∈ range j, ((m:ℂ) - (↑(t+1:ℕ) : ℂ))) * hc

  have den_left (m i j : ℕ) (hj : j < i) :
      (↑(j+1:ℕ):ℂ)*den m i (j+1) =
        ((i:ℂ)-j)*((m:ℂ)-(↑(j+1:ℕ):ℂ))*den m i j := by
    have hc : ((i.choose (j+1):ℕ):ℂ) * (↑(j+1:ℕ):ℂ) =
        (i.choose j:ℂ)*((i:ℂ)-j) := by
      rw [← Nat.cast_sub hj.le]
      exact_mod_cast Nat.choose_succ_right_eq i j
    simp only [den, prod_range_succ]
    linear_combination ((m:ℂ)-(↑(j+1:ℕ):ℂ)) *
      (∏ t ∈ range j, ((m:ℂ) - (↑(t+1:ℕ) : ℂ))) * hc

  let scaled (m : ℕ) (L : ℕ → ℕ → ℂ) (i : ℕ) : ℕ → ℂ := fun j =>
    L i j * ((m:ℂ)-i)^j / (den m i j * L i 0)

  have scaled_mul {k m n i j : ℕ} {z : ℂ} {L : ℕ → ℕ → ℂ} (h : Raw k m n z L) (him : i < m) (hi : i ≤ k) (hj : j ≤ i) :
      den m i j * L i 0 * scaled m L i j = L i j * ((m:ℂ)-i)^j :=
    mul_div_cancel₀ _ (mul_ne_zero (den_ne him hj) (col_ne h hi))

  have scaled_start {k m n i : ℕ} {z : ℂ} {L : ℕ → ℕ → ℂ} (h : Raw k m n z L) (hi : i ≤ k) : scaled m L i 0 = 1 := by
    simp [scaled, den, div_self (col_ne h hi)]

  have parent_mul {k m n i : ℕ} {z : ℂ} {L : ℕ → ℕ → ℂ} (h : Raw k m n z L) (him : i < m) (hi : i ≤ k) (j : ℕ)
      (v : ℝ) (hv : (v:ℂ) * ((m:ℂ)-i) = (m:ℂ) - (↑(i+1:ℕ):ℂ)) :
      den m i j * L i 0 * ((v:ℂ)^j * scaled m L i j) =
        (if j ≤ i then L i j else 0) * ((m:ℂ)-(↑(i+1:ℕ):ℂ))^j := by
    split_ifs with hj
    · rw [← hv, mul_pow]
      linear_combination (v:ℂ)^j * scaled_mul h him hi hj
    · simp [den, Nat.choose_eq_zero_of_lt (lt_of_not_ge hj)]

  have join_eq {k m n i j : ℕ} {z : ℂ} {L : ℕ → ℕ → ℂ} (h : Raw k m n z L) (hm : k < m) (hi : i+1 ≤ k) (hj : j ≤ i)
      (N : ℂ) (hN : N = ((n-k+(i+1):ℕ):ℂ)) :
      (((m:ℂ)-(↑(j+1:ℕ):ℂ))*N - (((i+1:ℕ):ℂ)-(↑(j+1:ℕ):ℂ))*z) * L (i+1) (j+1) =
        N * (if j+1 ≤ i then L i (j+1) else 0) +
        (((i+1:ℕ):ℂ)-(↑(j+1:ℕ):ℂ)+1)*((m:ℂ)-(↑(j+1:ℕ):ℂ))*z*L (i+1) j +
        ((m:ℂ)-(↑(j+1:ℕ):ℂ))*N*L i j := by
    rcases hj.eq_or_lt with e|e
    · subst j
      have dg := h.2.2 (i+1) (by omega) hi
      simp only [← hN, Nat.add_sub_cancel] at dg
      rw [if_neg (by omega : ¬ i+1 ≤ i)]
      linear_combination ((m:ℂ)-(↑(i+1:ℕ):ℂ)) * dg
    · have hy : j+1 ≤ i+1 := by omega
      have hf := h.2.1 (i+1) (by omega) hi (j+1) (by omega)
      simp only [if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel, ← hN,
        Nat.cast_sub (show j+1 ≤ m by omega), Nat.cast_add, Nat.cast_one, Nat.cast_sub hy] at hf
      rw [if_pos (by omega : j+1 ≤ i)]
      push_cast
      linear_combination hf

  have shifted_law {k m n i : ℕ} {z : ℂ} {L : ℕ → ℕ → ℂ} (h : Raw k m n z L) (hm : k < m) (hi : i+1 ≤ k)
      (v : ℝ) (w N : ℂ) (hN : N = ((n-k+(i+1):ℕ):ℂ))
      (hv : (v:ℂ)*((m:ℂ)-i) = (m:ℂ) - (↑(i+1:ℕ):ℂ))
      (hw : (m:ℂ)*N*w = (m:ℂ)*N - (↑(i+1:ℕ):ℂ)*z) :
      rowLaw (i+1) m w (scaled m L (i+1)) (fun j => (v:ℂ)^j * scaled m L i j) := by
    have hn : N ≠ 0 := by
      rw [hN]
      exact_mod_cast (by omega : n-k+(i+1) ≠ 0)
    have ht : L (i+1) 0*m*w = L i 0 := by
      apply mul_left_cancel₀ hn
      have ht0 := h.2.1 (i+1) (by omega) hi 0 (by omega)
      simp only [if_true, add_zero, Nat.add_sub_cancel, Nat.sub_zero, ← hN] at ht0
      linear_combination L (i+1) 0 * hw + ht0
    intro j hj
    simp only [Complex.ofReal_natCast]
    cases j with
    | zero =>
      simp [scaled_start h hi, scaled_start h (by omega : i ≤ k)]
      ring
    | succ j =>
      rw [Nat.add_sub_cancel]
      have hf := scaled_mul h (hi.trans_lt hm) hi hj
      have hg := parent_mul h (by omega : i < m) (by omega) (j+1) v hv
      rw [pow_succ] at hf
      rw [pow_succ ((m:ℂ)-(↑(i+1:ℕ):ℂ))] at hg
      have he := den_left m (i+1) j (by omega)
      rw [show (↑(i+1:ℕ):ℂ)-j = (↑(i+1:ℕ):ℂ)-(↑(j+1:ℕ):ℂ)+1 by push_cast; ring] at he
      exact row_algebra _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (mul_ne_zero (mul_ne_zero (den_ne (hi.trans_lt hm) hj) (col_ne h hi)) hn)
        hw ht (den_down m i (j+1) hj) he (den_corner m i j)
        hf (scaled_mul h (hi.trans_lt hm) hi (by omega : j ≤ i+1)) hg
        (parent_mul h (by omega : i < m) (by omega) j v hv) (by rw [if_pos (by omega : j ≤ i)]; exact join_eq h hm hi (by omega : j ≤ i) N hN)

  have law_change {i : ℕ} {M : ℝ} {w : ℂ} {f g g' : ℕ → ℂ} (hi : 0 < i)
      (h : rowLaw i M w f g) (he : ∀ j < i, g j = g' j) : rowLaw i M w f g' := by
    intro j hj
    have hu : ((i:ℂ)-j)*g j = ((i:ℂ)-j)*g' j := by
      rcases hj.eq_or_lt with e|e
      · rw [e, sub_self, zero_mul, zero_mul]
      · rw [he j e]
    rw [h j hj, hu, he (j-1) (by omega)]

  have initial (m k : ℕ) :
      ∃ a : ℕ → ℂ, a 0 = 1 ∧ value k m a 0 = 1 ∧ cost k m a = (m:ℝ)^k := by
    refine ⟨fun r => if r = 0 then 1 else 0, by simp, ?_, ?_⟩
    · simp [value, basis]
    · unfold cost
      rw [sum_eq_single_of_mem 0 (by simp)]
      · simp [basis]
      intro r _ hr
      simp [hr]

  have represent {k m n i : ℕ} {z : ℂ} {L : ℕ → ℕ → ℂ} (h : Raw k m n z L) (hk : 0 < k) (hm : 2*k ≤ m) (hn : k ≤ n)
      (hz : z.re < (m:ℝ)*n/k) (hi : i ≤ k) :
      ∃ a : ℕ → ℂ, a 0 = 1 ∧ (∀ j ≤ i, scaled m L i j = value k m a j) ∧
        ((m:ℝ)-i)^k * cost k m a ≤ (m:ℝ)^k * (m:ℝ)^k := by
    have hkm : k < m := by omega
    have hkM : (k:ℝ) ≤ m := by exact_mod_cast hkm.le
    induction i with
    | zero =>
      obtain ⟨a, ha, hv, hc⟩ := initial m k
      refine ⟨a, ha, ?_, ?_⟩
      · intro j hj
        have he : j = 0 := by omega
        rw [he, hv, scaled_start h (by omega)]
      · simp [hc]
    | succ i ih =>
      obtain ⟨a, ha, hv, hc⟩ := ih (by omega)
      obtain ⟨v, hv0, hv1, hb, ht⟩ := col_param hm hi
      obtain ⟨w, hw, he⟩ := row_param (by omega : 0 < m) hn (by omega) hi hz
      let b := adjust k m v a
      let c := advance (i+1) m w b
      have hi0 : 0 < i+1 := by omega
      have hiM : (↑(i+1:ℕ):ℝ) < m := by exact_mod_cast (hi.trans_lt hkm)
      refine ⟨c, ?_, ?_, ?_⟩
      · simp only [c, advance, if_pos (Nat.zero_le (i+1)), gain_zero hi0 hiM hw,
          one_mul, b, adjust_first, ha]
      · have hp := shifted_law h hkm hi v w _ rfl (by exact_mod_cast ht) he
        have heq (j : ℕ) (hj : j < i+1) :
            (v:ℂ)^j * scaled m L i j = value k m b j := by
          rw [hv j (by omega)]
          exact (adjust_value a (show j ≤ k by omega)).symm
        intro j hj
        exact unique_row hi0 hiM hw (law_change hi0 hp heq)
          (eigen_law k b hi0 hiM hw) hj
      · have he1 : v^k * cost k m c ≤ cost k m a :=
          (mul_le_mul_of_nonneg_left (advance_cost b hi0 hiM hkM hw)
            (pow_nonneg hv0 k)).trans (adjust_cost a hv0 hv1 hkM hb)
        have hN : 0 ≤ ((m:ℝ)-i)^k :=
          pow_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : i ≤ m))) k
        rw [← ht, mul_pow, mul_comm (v^k), mul_assoc]
        exact (mul_le_mul_of_nonneg_left he1 hN).trans hc

  have zero_cost {k : ℕ} (a : ℕ → ℂ) {M : ℝ} (hM : (k:ℝ) ≤ M)
      (ha : a 0 = 1) (hz : value k M a k = 0) :
      2*M^k ≤ cost k M a := by
    have hpos : 0 ≤ M := le_trans (by positivity) hM
    unfold value at hz
    rw [sum_range_succ'] at hz
    have h0 : a 0 * (basis M k 0 : ℂ) = (M:ℂ)^k := by simp [ha, basis]
    rw [h0] at hz
    have hh := norm_sum_le (range k) (fun r => a (r+1) * (basis M k (r+1) : ℂ))
    rw [eq_neg_of_add_eq_zero_left hz, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hpos] at hh
    have ht : M^k ≤ ∑ r ∈ range k, ‖a (r+1)‖ * basis M k (r+1) := by
      apply hh.trans
      apply sum_le_sum
      intro r hr
      have h' : (↑(r+1:ℕ):ℝ) ≤ M :=
        le_trans (Nat.cast_le.mpr (mem_range.mp hr : r+1 ≤ k)) hM
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (basis_nn h')]
    unfold cost
    rw [sum_range_succ', ha, norm_one, one_mul, show basis M k 0 = M^k by simp [basis]]
    linarith

  intro k m n z L h hk hm hn hwidth hz
  obtain ⟨a, ha, he, hc⟩ := represent h hk hm hn hz (le_refl k)
  intro hzero
  have he0 : value k m a k = 0 := by
    rw [← he k le_rfl]
    simp [scaled, hzero]
  have hkm : (k:ℝ) ≤ m := by exact_mod_cast (by omega : k ≤ m)
  have hh := mul_le_mul_of_nonneg_left (zero_cost a hkm ha he0)
    (pow_nonneg (sub_nonneg.mpr hkm) k)
  have hp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hw : (m:ℝ)^k < 2*((m:ℝ)-k)^k := by
    rw [← Nat.cast_sub (by omega : k ≤ m)]
    exact_mod_cast hwidth
  linarith only [hh, hc, mul_lt_mul_of_pos_right hw (pow_pos hp k)]

end MatchAbel

theorem main : H1 → H2 → OMA.R_arxiv_2602_07563_R1_H3_R2.H3 := by
  intro small medium k m n hk hn hnm _ z hz L h0 ho hd
  rcases lt_or_ge m (2*k) with narrow|broad
  · exact small k m n hk hn hnm narrow z hz L h0 ho hd
  rcases lt_or_ge (m^k) (2*(m-k)^k) with wide|bounded
  · exact MatchAbel.wide ⟨h0, ho, hd⟩ (by omega) broad hn wide
      ((Complex.re_le_norm z).trans_lt hz)
  have hu : m ≤ 2*k^2 :=
    le_of_not_gt (fun h => not_lt_of_ge bounded (MatchAbel.quadratic (hn.trans hnm) h))
  exact medium k m n hk hn hnm broad hu bounded z hz L h0 ho hd

end OMA.R_arxiv_2602_07563_R1_H3_R2_H3_R1
