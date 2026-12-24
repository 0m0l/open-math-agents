import OMAReductions.R_arxiv_2602_07563_R1_H3_R2
import Mathlib

/-!
Normalize entries in each row by L i 0, m^j and the binomial coefficient.
In the normalized table we control forward differences at zero, of order r,
scaled by (2k)^r/r!. The zeroth coefficient is one. A contraction for the
higher coefficients absorbs the error terms when m ≥ 8k³. Newton's formula
then bounds the total change up to column k by a finite geometric sum.
-/

namespace Wide
noncomputable section
open Finset
abbrev Row := ℕ → ℂ
abbrev Table := ℕ → Row
variable {k m n i j r : ℕ} {z : ℂ} {L : Table}

def delta (f : Row) : Row := fun j => f (j+1) - f j
def J (f : Row) : Row := fun j => j * f j
def S (f : Row) : Row := fun j => j * f (j-1)

def df : ℕ → Row → ℂ
  | 0, f => f 0
  | r+1, f => df r (delta f)

def cf (k r : ℕ) (f : Row) : ℂ :=
  (2 * (k : ℂ))^r / (r.factorial : ℂ) * df r f

lemma df_congr (r : ℕ) (f g : Row) (h : ∀ j ≤ r, f j = g j) : df r f = df r g := by
  induction r generalizing f g with
  | zero => exact h 0 le_rfl
  | succ r ih =>
    apply ih (delta f) (delta g)
    intro j hj
    simp only [delta, h (j+1) (by omega), h j (by omega)]

lemma df_add (r : ℕ) (f g : Row) :
    df r (fun j => f j + g j) = df r f + df r g := by
  induction r generalizing f g with
  | zero => rfl
  | succ r ih =>
    rw [df, df, df, ← ih]
    congr 1
    funext j
    simp only [delta]
    ring

lemma df_mul (r : ℕ) (x : ℂ) (f : Row) :
    df r (fun j => x * f j) = x * df r f := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih =>
    rw [df, df, ← ih]
    congr 1
    funext j
    simp only [delta, mul_sub]

lemma df_S (r : ℕ) (f : Row) : df (r+1) (S f) = (r+1 : ℕ) * df r f := by
  have step (g : Row) : delta (S g) = fun j => S (delta g) j + g j := by
    funext j
    cases j with
    | zero => simp [delta, S]
    | succ j => simp [delta, S]; ring
  induction r generalizing f with
  | zero => simp [df, delta, S]
  | succ r ih =>
    rw [df, step, df_add, ih]
    simp only [df]
    push_cast
    ring

lemma df_J (r : ℕ) (f : Row) : df (r+1) (J f) = (r+1 : ℕ) * (df (r+1) f + df r f) := by
  have step (g : Row) : delta (J g) = fun j => J (delta g) j + (delta g j + g j) := by
    funext j
    simp [delta, J]
    ring
  induction r generalizing f with
  | zero => simp [df, delta, J]
  | succ r ih =>
    rw [df, step, df_add, ih, df_add]
    simp only [df]
    push_cast
    ring

lemma cf_add (k r : ℕ) (f g : Row) :
    cf k r (fun j => f j + g j) = cf k r f + cf k r g := by
  simp only [cf, df_add, mul_add]

lemma cf_mul (k r : ℕ) (x : ℂ) (f : Row) :
    cf k r (fun j => x * f j) = x * cf k r f := by
  rw [cf, df_mul, cf]
  ring

@[simp] lemma cf_zero (k : ℕ) (f : Row) : cf k 0 f = f 0 := by simp [cf, df]

lemma cf_S (k r : ℕ) (f : Row) : cf k (r+1) (S f) = 2 * k * cf k r f := by
  have h : ((r+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  simp only [cf, df_S, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  field_simp

lemma cf_J (k r : ℕ) (f : Row) :
    cf k (r+1) (J f) = (r+1 : ℕ) * cf k (r+1) f + 2 * k * cf k r f := by
  have h : ((r+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  simp only [cf, df_J, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  field_simp

/-- Reconstruct a row entry from its unscaled forward differences. -/
lemma newton (k : ℕ) (f : Row) : (∑ r ∈ range (k+1), (k.choose r : ℂ) * df r f) = f k := by
  induction k generalizing f with
  | zero => simp [df]
  | succ k ih =>
    rw [sum_range_succ']
    simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib]
    have h : (∑ r ∈ range (k+1), (k.choose (r+1) : ℂ) * df (r+1) f) + f 0 = f k := by
      rw [sum_range_succ]
      simpa [Nat.choose_eq_zero_of_lt, df] using
        ((sum_range_succ' (fun r => (k.choose r : ℂ) * df r f) k).symm.trans (ih f))
    simp only [df] at h
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, df, add_assoc, h, ih]
    simp [delta]

lemma endpoint (hk : 0 < k) (f : Row) (h0 : f 0 = 1)
    (h : ∀ r ≤ k, ‖cf k r f‖ ≤ 1) : f k ≠ 0 := by
  have terms (r : ℕ) (hr : r ≤ k) :
      ‖(k.choose r : ℂ) * df r f‖ ≤ (1/2 : ℝ)^r := by
    have hk' : 0 < (k : ℝ) := by positivity
    have hf : 0 < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
    have hc : (r.factorial : ℝ) * k.choose r ≤ (k : ℝ)^r := by
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose k r ▸
        Nat.descFactorial_le_pow k r : r.factorial * k.choose r ≤ k ^ r)
    have hh := h r hr
    rw [cf, norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_natCast,
      Complex.norm_natCast, show ‖(2 : ℂ)‖ = 2 by norm_num, div_mul_eq_mul_div, div_le_iff₀ hf, one_mul] at hh
    rw [norm_mul, Complex.norm_natCast, div_pow, one_pow, le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (pow_pos hk' r)
    calc
      _ = ((2 * (k:ℝ))^r * ‖df r f‖) * (k.choose r : ℝ) := by rw [mul_pow]; ring
      _ ≤ _ := by rw [mul_one]; exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans hc
  have geo (s : ℕ) : ∑ j ∈ range s, (1/2 : ℝ)^(j+1) < 1 := by
    suffices (∑ j ∈ range s, (1/2 : ℝ)^(j+1)) + (1/2:ℝ)^s = 1 by
      linarith [show (0:ℝ) < (1/2:ℝ)^s by positivity]
    induction s with
    | zero => simp
    | succ s ih => rw [sum_range_succ, pow_succ]; linarith
  have ht := newton k f
  rw [sum_range_succ'] at ht
  simp only [df, h0, Nat.choose_zero_right, Nat.cast_one, one_mul] at ht
  intro he
  rw [he] at ht
  have hb := (norm_sum_le _ _).trans (sum_le_sum (s := range k)
    (fun j hj => terms (j+1) (by simpa using mem_range.mp hj)))
  rw [show (∑ j ∈ range k, (k.choose (j+1) : ℂ) * df (j+1) f) = -1 from
    eq_neg_of_add_eq_zero_left ht, norm_neg, norm_one] at hb
  exact (geo k).not_ge hb

/-- The segment between N and N-i*x stays far enough from zero. -/
lemma segment (N a b : ℝ) (x : ℂ) (ha : 0 < a) (hb : 0 < b) (hle : b ≤ a)
    (hx : a * ‖x‖ ≤ N) :
    N * b ≤ a * ‖(N:ℂ) - ((a:ℂ) - b)*x‖ ∧
    (2*a-b) * ‖(N:ℂ) - a*x‖ ≤ 2*a * ‖(N:ℂ) - ((a:ℂ) - b)*x‖ := by
  have hn : 0 ≤ N := (by positivity : 0 ≤ a * ‖x‖).trans hx
  constructor
  · have h := norm_sub_norm_le (N:ℂ) (((a:ℂ) - b)*x)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn, norm_mul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)] at h
    rw [Complex.ofReal_sub] at h
    nlinarith [mul_le_mul_of_nonneg_left h ha.le,
      mul_le_mul_of_nonneg_left hx (show 0 ≤ a-b by linarith)]
  · apply le_of_sq_le_sq _ (by positivity)
    have hr : -‖x‖ ≤ x.re := (abs_le.mp (Complex.abs_re_le_norm x)).1
    have hu : 0 ≤ N + a * x.re := by nlinarith [mul_le_mul_of_nonneg_left hr ha.le]
    have hv : 0 ≤ N^2 - a^2 * Complex.normSq x := by
      rw [← Complex.sq_norm, ← mul_pow]
      exact sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) hx 2)
    have hpos : 0 ≤ b * (4*a-3*b) * (N^2 - a^2 * Complex.normSq x)
        + 2*b^2*N*(N+a*x.re) := by
      have : 0 ≤ 4*a-3*b := by linarith
      positivity
    rw [mul_pow, mul_pow, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im] at hpos ⊢
    linarith only [hpos]

/-- Scalar estimate for the shifted terms. The first order has no
second predecessor and thus needs only C = 2K. -/
private lemma budget (a b K M : ℝ) (hK : 5 ≤ K) (ha : a ≤ K) (hb : b ≤ a)
    (hb1 : 1 ≤ b) (hM : 8*K^3 ≤ M) (C : ℝ)
    (hc : (b = 1 ∧ C = 2*K) ∨ (2 ≤ b ∧ C = 6*K^2)) :
    3*K*a^2 + (a+2*b)*C ≤ M*b^2/2 := by
  have hp : 0 ≤ K := by linarith
  have hapos : 0 ≤ a := by linarith
  have hbp : 0 ≤ b := by linarith
  have hsq : 5*K^2 ≤ K^3 := by nlinarith [mul_le_mul_of_nonneg_right hK (sq_nonneg K)]
  have ht : 3*K*a^2 ≤ 3*K*K^2 := by gcongr
  have hlast : 4*K^3*b^2 ≤ M*b^2/2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hM (sq_nonneg b)]
  apply le_trans _ hlast
  rcases hc with ⟨rfl, rfl⟩ | ⟨hb2, rfl⟩
  · nlinarith [mul_le_mul_of_nonneg_right ha hp, mul_le_mul_of_nonneg_right hK hp]
  · have h1 := mul_le_mul_of_nonneg_right ha (sq_nonneg K)
    have h2 := mul_le_mul_of_nonneg_right hsq hbp
    have h3 := mul_le_mul_of_nonneg_left (show 9 + 12/5*b ≤ 4*b^2 by nlinarith)
      (pow_nonneg hp 3)
    linarith only [h1, h2, h3, ht]

/-- Write a for the row, b for the order, and X for the modulus of the
scaled parameter. P and Q are the norms in the segment estimate. Its
second inequality makes room for an error of size M*b*Q/2. -/
private lemma control (a b K M N X P Q C u : ℝ)
    (hK : 5 ≤ K) (ha : a ≤ K) (hb : b ≤ a) (hb1 : 1 ≤ b)
    (hM : 8*K^3 ≤ M) (hN : 0 < N) (hX : 0 ≤ X) (hP : 0 ≤ P) (hx : a*X ≤ N)
    (hq : N*b ≤ a*Q) (hp : (2*a-b)*P ≤ 2*a*Q)
    (hc : (b = 1 ∧ C = 2*K) ∨ (2 ≤ b ∧ C = 6*K^2))
    (hu : M*a*Q*u ≤ M*(a-b)*P + a*N*(b*u+2*K) + (a*X + P)*C) : u ≤ 1 := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hk0 : 0 < K := by linarith
  have hm0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hq0 : 0 < Q := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hq) ha0.le
  have hc0 : 0 ≤ C := by rcases hc with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> positivity
  have hp2 : P ≤ 2*Q := by
    apply le_of_mul_le_mul_left _ ha0
    nlinarith [mul_le_mul_of_nonneg_right hb hP]
  have hgap : M*(a-b)*P + M*b*Q/2 ≤ M*a*Q := by
    have h1 : (a-b)*P + b*Q/2 ≤ a*Q := by
      rcases le_total P Q with e|e
      · nlinarith [mul_le_mul_of_nonneg_left e (sub_nonneg.mpr hb)]
      · nlinarith [mul_le_mul_of_nonneg_left e hb0.le]
    linarith only [mul_le_mul_of_nonneg_left h1 hm0.le]
  have he : a*N*(b+2*K) + (a*X + P)*C ≤ M*b*Q/2 := by
    apply le_of_mul_le_mul_left _ hb0
    have h1 : b*(a*N*(b+2*K)) ≤ Q*(3*K*a^2) := by
      have h2 := mul_le_mul_of_nonneg_right (show b+2*K ≤ 3*K by linarith)
        (show 0 ≤ b*(a*N) by positivity)
      linarith only [h2, mul_le_mul_of_nonneg_left hq (show 0 ≤ 3*K*a by positivity)]
    have h2 : b*(a*X + P) ≤ Q*(a+2*b) := by
      linarith only [hq, mul_le_mul_of_nonneg_left hx hb0.le, mul_le_mul_of_nonneg_left hp2 hb0.le]
    linarith only [mul_le_mul_of_nonneg_left (budget a b K M hK ha hb hb1 hM C hc) hq0.le,
      h1, mul_le_mul_of_nonneg_right h2 hc0]
  by_contra! bad
  have hstrict := mul_lt_mul_of_pos_left bad
    (show 0 < M*(a-b)*P + a*N*(2*K) + (a*X + P)*C by
      have : 0 ≤ a-b := by linarith
      positivity)
  linarith only [hu, hstrict, mul_le_mul_of_nonneg_right
    (add_le_add hgap he) (show 0 ≤ u by linarith)]

/-- Row equation in the two shift operators. -/
def Law (i : ℕ) (M N x : ℂ) (f g : Row) : Prop :=
  let D := N - i*x
  ∀ j ≤ i,
    (M*i*D) * f j + (M*i*x) * J f j + (-(M*i*x)) * S f j =
    (M*i*D) * g j + (-(M*D)) * J g j + (M*D) * S g j +
    (i*N) * J f j + (-(i*x)) * J (S f) j + (-D) * J (S g) j

/-- Taking scaled differences diagonalizes J - S. Terms of lower order
enter through S, which shifts the order down by one. -/
lemma transformed (k : ℕ) {M N x : ℂ} {f g : Row}
    (he : Law i M N x f g) (hr : r+1 ≤ i) :
    M*i*(N-((i:ℂ)-(r+1:ℕ))*x)*cf k (r+1) f =
      M*((i:ℂ)-(r+1:ℕ))*(N-i*x)*cf k (r+1) g +
      i*N*cf k (r+1) (J f) - i*x*cf k (r+1) (J (S f)) -
      (N-i*x)*cf k (r+1) (J (S g)) := by
  unfold Law at he
  dsimp only at he
  have h := congrArg (fun v : ℂ => (2 * (k:ℂ))^(r+1) / ((r+1).factorial:ℂ) * v)
    (df_congr (r+1)
      (fun j => (M*i*(N-i*x)) * f j + (M*i*x) * J f j + (-(M*i*x)) * S f j)
      (fun j => (M*i*(N-i*x)) * g j + (-(M*(N-i*x))) * J g j + (M*(N-i*x)) * S g j +
        (i*N) * J f j + (-(i*x)) * J (S f) j + (-(N-i*x)) * J (S g) j)
      (fun j hj => he j (hj.trans hr)))
  simp only [df_add, df_mul, df_J, df_S] at h
  simp only [cf, df_J, df_S]
  linear_combination h

def err (k r : ℕ) : ℝ := if r = 0 then 2*k else 6*(k:ℝ)^2

lemma norm_J (k r : ℕ) (f : Row) (hf : ‖cf k r f‖ ≤ 1) :
    ‖cf k (r+1) (J f)‖ ≤ (↑(r+1 : ℕ) : ℝ) * ‖cf k (r+1) f‖ + 2 * k := by
  rw [cf_J]
  apply (norm_add_le _ _).trans
  simp only [norm_mul, Complex.norm_natCast, show ‖(2:ℂ)‖ = 2 by norm_num]
  apply add_le_add le_rfl
  exact mul_le_of_le_one_right (by positivity) hf

lemma norm_JS (hr : r+1 ≤ k) (f : Row)
    (hf : ∀ l ≤ r, ‖cf k l f‖ ≤ 1) :
    ‖cf k (r+1) (J (S f))‖ ≤ err k r := by
  rw [cf_J, cf_S]
  apply (norm_add_le _ _).trans
  simp only [norm_mul, Complex.norm_natCast, show ‖(2:ℂ)‖ = 2 by norm_num]
  have h : ‖cf k r f‖ ≤ 1 := hf _ le_rfl
  cases r with
  | zero =>
    have h0 : cf k 0 (S f) = 0 := by simp [S]
    rw [h0, norm_zero]
    simp only [err, if_true, Nat.zero_add, Nat.cast_one, one_mul, mul_zero, add_zero]
    exact mul_le_of_le_one_right (by positivity) h
  | succ t =>
    rw [cf_S, norm_mul, norm_mul, Complex.norm_natCast, show ‖(2:ℂ)‖ = 2 by norm_num]
    have h' := hf t (by omega)
    simp only [err, Nat.succ_ne_zero, if_false]
    apply le_trans (b := (k:ℝ)*(2*k*1) + 2*k*(2*k*1))
    · gcongr
    · exact le_of_eq (by ring)

private lemma advance (hk : 5 ≤ k) (hm : 8*k^3 ≤ m) (hi : i ≤ k)
    (hr : r+1 ≤ i) {f g : Row} {N : ℝ} (hN : 0 < N) (hx : (i:ℝ)*‖z‖ ≤ N)
    (he : Law i m N z f g) (hf : ∀ t ≤ r, ‖cf k t f‖ ≤ 1)
    (hg : ∀ t < i, ‖cf k t g‖ ≤ 1) : ‖cf k (r+1) f‖ ≤ 1 := by
  have ha : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have hb : (0:ℝ) < (↑(r+1:ℕ) : ℝ) := by exact_mod_cast (show 0 < r+1 by omega)
  have hle : (↑(r+1:ℕ) : ℝ) ≤ i := by exact_mod_cast hr
  obtain ⟨h1,h2⟩ := segment N i (r+1:ℕ) z ha hb hle hx
  have c : ((↑(r+1:ℕ) : ℝ) = 1 ∧ err k r = 2*k) ∨
      (2 ≤ (↑(r+1:ℕ) : ℝ) ∧ err k r = 6*(k:ℝ)^2) := by
    cases r with
    | zero => left; simp [err]
    | succ r => right; exact ⟨by exact_mod_cast (show 2 ≤ r+1+1 by omega), by simp [err]⟩
  apply control i (r+1:ℕ) k m N ‖z‖ ‖(N:ℂ) - i*z‖
    ‖(N:ℂ) - ((i:ℂ)-(r+1:ℕ))*z‖ (err k r) _
    (by exact_mod_cast hk) (by exact_mod_cast hi) hle
    (by exact_mod_cast (show 1 ≤ r+1 by omega)) (by exact_mod_cast hm)
    hN (norm_nonneg _) (norm_nonneg _) hx (by simpa using h1) (by simpa using h2) c
  have heq := congrArg norm (transformed k he hr)
  have hmain := (le_of_eq heq).trans (norm_sub_le _ _)
  have haux := hmain.trans (add_le_add_left (norm_sub_le _ _) _)
  have hfin := haux.trans (add_le_add_left (add_le_add_left (norm_add_le _ _) _) _)
  simp only [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hN, show ‖(i:ℂ) - (r+1:ℕ)‖ = (i:ℝ) - (↑(r+1:ℕ) : ℝ) by
      rw [← Complex.ofReal_natCast i, ← Complex.ofReal_natCast (r+1), ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)]] at hfin
  apply hfin.trans
  rw [add_mul]
  have ht : (m:ℝ)*(i-(↑(r+1:ℕ):ℝ))*‖(N:ℂ) - i*z‖ * ‖cf k (r+1) g‖ ≤
      (m:ℝ)*(i-(↑(r+1:ℕ):ℝ))*‖(N:ℂ) - i*z‖ := by
    rcases hr.eq_or_lt with h|h
    · simp [h]
    · have : 0 ≤ (i:ℝ)-(↑(r+1:ℕ):ℝ) := sub_nonneg.mpr hle
      exact mul_le_of_le_one_right (by positivity) (hg _ h)
  rw [← add_assoc]
  exact add_le_add (add_le_add (add_le_add ht
    (mul_le_mul_of_nonneg_left (norm_J k r f (hf _ le_rfl)) (by positivity)))
    (mul_le_mul_of_nonneg_left (norm_JS (hr.trans hi) f hf) (by positivity)))
    (mul_le_mul_of_nonneg_left (norm_JS (hr.trans hi) g (fun t h => hg t (by omega)))
      (norm_nonneg _))

def Raw (k m n : ℕ) (z : ℂ) (L : Table) : Prop :=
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

def coef (m : ℕ) (L : Table) (i j : ℕ) : ℂ :=
  (m:ℂ)^j * (i.choose j : ℂ) * L i 0

def scaled (m : ℕ) (L : Table) (i : ℕ) : Row := fun j => L i j / coef m L i j

lemma col_ne (h : Raw k m n z L) (hi : i ≤ k) : L i 0 ≠ 0 := by
  induction i with
  | zero => rw [h.1]; exact one_ne_zero
  | succ i ih =>
    have h' := h.2.1 (i+1) (by omega) hi 0 (by omega)
    simp only [if_true, add_zero, Nat.add_sub_cancel] at h'
    intro hz
    rw [hz, mul_zero] at h'
    exact mul_ne_zero (show ((n-k+(i+1):ℕ):ℂ) ≠ 0 by exact_mod_cast
      (show n-k+(i+1) ≠ 0 by omega)) (ih (by omega)) h'.symm

lemma coef_ne (h : Raw k m n z L) (hm : 0 < m) (hi : i ≤ k) (hj : j ≤ i) :
    coef m L i j ≠ 0 := by
  have hc := Nat.choose_pos hj
  unfold coef
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ ?_) ?_) (col_ne h hi)
  · exact_mod_cast hm.ne'
  · exact_mod_cast hc.ne'

lemma scaled_eq (h : Raw k m n z L) (hm : 0 < m) (hi : i ≤ k) (hj : j ≤ i) :
    coef m L i j * scaled m L i j = L i j :=
  mul_div_cancel₀ _ (coef_ne h hm hi hj)

lemma base_col (h : Raw k m n z L) (hi : i ≤ k) : scaled m L i 0 = 1 := by
  simp [scaled, coef, div_self (col_ne h hi)]

lemma cross (h : Raw k m n z L) (hi : i+1 ≤ k) (x : ℂ) (hx : m*x = z)
    (N : ℂ) (hN : N = ((n-k+(i+1):ℕ):ℂ)) :
    m * (N - ((i+1:ℕ):ℂ)*x) * L (i+1) 0 = N * L i 0 := by
  have h' := h.2.1 (i+1) (by omega) hi 0 (by omega)
  simp only [if_true, add_zero, Nat.sub_zero, Nat.add_sub_cancel, ← hN] at h'
  rw [← h', ← hx]
  ring

lemma binom_one (i j : ℕ) (h : j ≤ i+1) :
    (((i+1:ℕ):ℂ) - j) * ((i+1).choose j : ℂ) = ((i+1:ℕ):ℂ) * (i.choose j:ℂ) := by
  rw [mul_comm, mul_comm _ (i.choose j:ℂ), ← Nat.cast_sub h]
  exact_mod_cast (Nat.choose_mul_succ_eq i j).symm

lemma binom_two (i j : ℕ) :
    ((j+1:ℕ):ℂ) * ((i+1).choose (j+1) : ℂ) = ((i+1:ℕ):ℂ) * (i.choose j:ℂ) := by
  rw [mul_comm]
  exact_mod_cast (Nat.add_one_mul_choose_eq i j).symm

lemma binom_three (i j : ℕ) (h : j < i) :
    ((j+1:ℕ):ℂ) * (i.choose (j+1) : ℂ) = ((i:ℂ)-j) * (i.choose j:ℂ) := by
  rw [mul_comm, mul_comm _ (i.choose j:ℂ), ← Nat.cast_sub h.le]
  exact_mod_cast Nat.choose_succ_right_eq i j

lemma equation (h : Raw k m n z L) (hm : k ≤ m) (hi : i+1 ≤ k)
    (hj : j+1 ≤ i+1) (N : ℂ) (hN : N = ((n-k+(i+1):ℕ):ℂ)) :
    (((m:ℂ)-(↑(j+1:ℕ):ℂ))*N - (((i+1:ℕ):ℂ)-(↑(j+1:ℕ):ℂ))*z) * L (i+1) (j+1) =
    (if j < i then N * L i (j+1) else 0) +
    ((m:ℂ)-(↑(j+1:ℕ):ℂ)) * (((↑(i+1:ℕ):ℂ)-j)*z*L (i+1) j + N*L i j) := by
  rcases (show j ≤ i by omega).eq_or_lt with e|e
  · subst j
    have g := h.2.2 (i+1) (by omega) hi
    simp only [← hN, Nat.add_sub_cancel] at g
    rw [if_neg (lt_irrefl _)]
    push_cast at *
    linear_combination ((m:ℂ)-(i+1)) * g
  · have g := h.2.1 (i+1) (by omega) hi (j+1) (by omega)
    rw [if_pos e]
    simp only [if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel, ← hN,
      Nat.cast_add, Nat.cast_one, Nat.cast_sub (hj.trans (hi.trans hm)),
      Nat.cast_sub hj] at g
    push_cast
    linear_combination g

set_option maxHeartbeats 1200000 in
lemma law (h : Raw k m n z L) (hm : k ≤ m) (hi : i+1 ≤ k) (x : ℂ) (hx : m*x = z)
    (N : ℂ) (hN : N = ((n-k+(i+1):ℕ):ℂ)) :
    Law (i+1) m N x (scaled m L (i+1)) (scaled m L i) := by
  have hm0 : 0 < m := by omega
  have hi' : i ≤ k := by omega
  have hD := cross h hi x hx N hN
  let D := N - ((i+1:ℕ):ℂ)*x
  change m * D * L (i+1) 0 = _ at hD
  intro j hj
  cases j with
  | zero =>
    simp only [J, S, Nat.cast_zero, zero_mul, mul_zero, add_zero,
      base_col h hi, base_col h hi']
  | succ j =>
    let w := coef m L (i+1) (j+1)
    let f := scaled m L (i+1)
    let g := scaled m L i
    have A : w * f (j+1) = L (i+1) (j+1) := scaled_eq h hm0 hi hj
    have B : w * ((↑(j+1:ℕ):ℂ)*x) * f j = (((i+1:ℕ):ℂ)-j)*z*L (i+1) j := by
      rw [← scaled_eq h hm0 hi (show j ≤ i+1 by omega), ← hx]
      have hbin := binom_three (i+1) j (by omega)
      dsimp only [w, f, coef]
      rw [pow_succ]
      linear_combination ((m:ℂ)^j * L (i+1) 0 * m * x * scaled m L (i+1) j) * hbin
    have C : w * ((↑(j+1:ℕ):ℂ)*D) * g j = ((i+1:ℕ):ℂ)*N*L i j := by
      rw [← scaled_eq h hm0 hi' (show j ≤ i by omega)]
      dsimp only [w, g, coef]
      rw [pow_succ]
      linear_combination ((m:ℂ)^j * D * m * L (i+1) 0 * scaled m L i j) * (binom_two i j) +
        ((m:ℂ)^j * ((i+1:ℕ):ℂ) * (i.choose j:ℂ) * scaled m L i j) * hD
    have E : w * ((m:ℂ)*D*(((i+1:ℕ):ℂ)-(↑(j+1:ℕ):ℂ))) * g (j+1) =
        ((i+1:ℕ):ℂ)*(if j < i then N * L i (j+1) else 0) := by
      by_cases e : j < i
      · rw [if_pos e, ← scaled_eq h hm0 hi' (show j+1 ≤ i by omega)]
        dsimp only [w, g, coef]
        linear_combination
          ((m:ℂ)^(j+1) * m * D * L (i+1) 0 * scaled m L i (j+1)) * (binom_one i (j+1) hj) +
          ((m:ℂ)^(j+1) * ((i+1:ℕ):ℂ) * (i.choose (j+1):ℂ) * scaled m L i (j+1)) * hD
      · have : j = i := by omega
        simp [this]
    have q := equation h hm hi hj N hN
    apply mul_left_cancel₀ (show w ≠ 0 from coef_ne h hm0 hi hj)
    simp only [J, S, Nat.add_sub_cancel]
    dsimp only [D, f, g] at A B C E
    linear_combination
      ((i+1:ℕ):ℂ) * q +
      (((i+1:ℕ):ℂ) * (((m:ℂ)-(↑(j+1:ℕ):ℂ))*N - (((i+1:ℕ):ℂ)-(↑(j+1:ℕ):ℂ))*z)) * A -
      (((i+1:ℕ):ℂ) * ((m:ℂ)-(↑(j+1:ℕ):ℂ))) * B - ((m:ℂ)-(↑(j+1:ℕ):ℂ)) * C - E +
      (w * ((i+1:ℕ):ℂ) * (((i+1:ℕ):ℂ)-(↑(j+1:ℕ):ℂ)) * scaled m L (i+1) (j+1)) * (-hx)

lemma domain (hk : 5 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (hz : ‖z‖ < (m:ℝ)*n/k) (hi : i ≤ k) :
    (i:ℝ)*‖z/(m:ℂ)‖ ≤ ((n-k+i:ℕ):ℝ) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hf : (k:ℝ)*‖z/(m:ℂ)‖ ≤ n := by
    rw [norm_div, Complex.norm_natCast, ← mul_div_assoc, div_le_iff₀ hm0]
    linarith [(lt_div_iff₀ hk0).mp hz]
  apply le_of_mul_le_mul_left _ hk0
  rw [Nat.cast_add, Nat.cast_sub hn]
  have h1 : (i:ℝ) ≤ k := by exact_mod_cast hi
  have h2 : (k:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α := ℝ) i),
    mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

/-- Induct on rows, and within each row on the order of the difference. -/
lemma all_bounds (hk : 5 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (hM : 8*k^3 ≤ m) (hz : ‖z‖ < (m:ℝ)*n/k) (h : Raw k m n z L)
    (hi : i ≤ k) : ∀ r ≤ i, ‖cf k r (scaled m L i)‖ ≤ 1 := by
  induction i with
  | zero =>
    intro r hr
    rw [show r = 0 by omega, cf_zero, base_col h hi, norm_one]
  | succ i ih =>
    have hM0 : (m:ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have he := law h hm hi (z/(m:ℂ)) (mul_div_cancel₀ _ hM0)
      ((((n-k+(i+1):ℕ):ℝ)):ℂ) (by simp)
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih' =>
      intro hr
      cases r with
      | zero => rw [cf_zero, base_col h hi, norm_one]
      | succ t =>
        exact advance hk hM hi hr
          (by exact_mod_cast (show 0 < n-k+(i+1) by omega))
          (domain hk hm hn hz hi) he
          (fun l hl => ih' l (by omega) (by omega))
          (fun l hl => ih (by omega) l (by omega))

theorem wide (hk : 5 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (hM : 8*k^3 ≤ m) (hz : ‖z‖ < (m:ℝ)*n/k) (h : Raw k m n z L) : L k k ≠ 0 := by
  have ht := endpoint (show 0 < k by omega) (scaled m L k) (base_col h le_rfl)
    (all_bounds hk hm hn hM hz h le_rfl)
  intro he
  apply ht
  simp [scaled, he]

end
end Wide

theorem OMA.solution : OMA.R_arxiv_2602_07563_R1_H3_R2.H2 := by
  intro k m n hk hm hn hM z hz L init off diag
  exact Wide.wide hk hm hn hM hz (L := L) ⟨init, off, diag⟩
