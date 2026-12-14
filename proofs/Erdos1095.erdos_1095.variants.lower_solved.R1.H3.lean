import OMAReductions.R_Erdos1095_erdos_1095_variants_lower_solved_R1
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib


/-! Erdős 1095 `lower_solved`, hypothesis H3: definitions.

`H3stmt` is the reduction's `H3`, copied verbatim.
`KonyaginThm` is a weakened form of Konyagin's integer-point theorem (Mathematika 46 (1999),
Theorem 2 (4)), in the λ-form of van Doorn–Tang (arXiv:2606.19863, Theorem 4.1): the exponents
`1/(2r-1)`, `1/(r-1)`, `1/(2r)` are replaced by `1/(3r-2)`, `1/(2r-2)`, `1/(3r-1)`. -/

open Filter Real

namespace OMA.E1095

/-- Verbatim copy of `H3` from `reductions/Erdos1095.erdos_1095.variants.lower_solved.R1.lean`. -/
def H3stmt : Prop :=
  ∀ d : ℝ, 0 < d → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k ^ 3 ≤ n →
      (n : ℝ) < Real.exp (c * Real.log k ^ 2) →
      ∀ U : Finset ℕ, (∀ u ∈ U, k < u ∧ (u : ℝ) ≤ k + (k : ℝ) ^ (3 / 4 : ℝ) ∧
        ∃ v w : ℕ, 2 ≤ w ∧ (w : ℝ) ≤ (k : ℝ) ^ (1 / 40 : ℝ) ∧
          n * w < v * u ∧ v * u ≤ n * w + w * (u - k)) →
        (U.card : ℝ) < d * (k : ℝ) ^ (3 / 4 : ℝ)

/-- The three Konyagin terms (with the weakened exponents). -/
noncomputable def konT (r : ℕ) (W δ lam Dr Dr1 : ℝ) : ℝ :=
  (Dr * lam ^ r * W ^ 2) ^ ((3 * (r : ℝ) - 2)⁻¹) +
  (δ * W ^ 2 / (Dr * lam ^ r)) ^ ((2 * (r : ℝ) - 2)⁻¹) +
  (Dr1 * lam * W ^ 2 / Dr) ^ ((3 * (r : ℝ) - 1)⁻¹)

/-- Konyagin's theorem on integer points close to rationals of small height near a smooth curve. -/
def KonyaginThm : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 2 ≤ r → ∀ N W δ lam Dr Dr1 : ℝ, 0 < N → 1 ≤ W → 0 < δ → 1 ≤ lam →
    0 < Dr → 0 < Dr1 → ∀ f : ℝ → ℝ, ContDiffOn ℝ (r + 1 : ℕ) f (Set.Ioo (-1) (N + 1)) →
    (∀ x ∈ Set.Icc (0 : ℝ) N, Dr / 2 ≤ |deriv^[r] f x| ∧ |deriv^[r] f x| ≤ Dr ∧
        |deriv^[r + 1] f x| ≤ Dr1) →
    ∀ S : Finset ℤ, (∀ u ∈ S, 0 ≤ u ∧ (u : ℝ) ≤ N ∧
        ∃ (v : ℤ) (w : ℕ), 0 < w ∧ (w : ℝ) ≤ W ∧ |f u - (v : ℝ) / w| < δ) →
    (S.card : ℝ) ≤ C * N * konT r W δ lam Dr Dr1 + C * r * lam

/-- Iterated derivatives of `x ↦ n / (x + k)`. -/
theorem iter_deriv_recip (n k : ℝ) (j : ℕ) (x : ℝ) :
    deriv^[j] (fun y : ℝ => n * (y + k)⁻¹) x = n * ((-1) ^ j * j.factorial * (x + k) ^ (-1 - j : ℤ)) := by
  have h1 : ∀ j : ℕ, deriv^[j] (fun y : ℝ => n * (y + k)⁻¹) =
      fun y => n * deriv^[j] (fun y : ℝ => (1 * y + k)⁻¹) y := by
    intro j
    induction j with
    | zero => funext y; simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      funext y
      rw [Function.iterate_succ_apply']
      exact congrFun (deriv_const_mul_field' (v := fun y : ℝ => deriv^[j] (fun y : ℝ => (1 * y + k)⁻¹) y) n) y
  rw [h1, iter_deriv_inv_linear]
  simp

end OMA.E1095


/-! Konyagin, algebraic step: moments against polynomials, binomial shift. -/

open Polynomial Finset

namespace OMA.E1095.Kon

/-- Power moment of `b` at nodes `y`. -/
noncomputable def mom {n : ℕ} (b : Fin n → ℝ) (y : Fin n → ℕ) (p : ℕ) : ℝ :=
  ∑ i, b i * (y i : ℝ) ^ p

theorem mom_poly_le {n : ℕ} (b : Fin n → ℝ) (y : Fin n → ℕ) (s : ℕ)
    (hv : ∀ p < s, mom b y p = 0) (Q : ℝ[X]) (hQ : Q.natDegree ≤ s) :
    ∑ i, b i * Q.eval (y i : ℝ) = Q.coeff s * mom b y s := by
  have h1 : ∀ i, b i * Q.eval (y i : ℝ) =
      ∑ p ∈ range (s + 1), Q.coeff p * (b i * (y i : ℝ) ^ p) := by
    intro i
    rw [eval_eq_sum_range' (n := s + 1) (by omega), mul_sum]
    exact sum_congr rfl (fun p _ => by ring)
  rw [sum_congr rfl (fun i _ => h1 i), sum_comm, sum_range_succ]
  have h0 : ∑ p ∈ range s, ∑ i, Q.coeff p * (b i * (y i : ℝ) ^ p) = 0 := by
    apply sum_eq_zero
    intro p hp
    rw [← mul_sum]
    have := hv p (mem_range.1 hp)
    unfold mom at this
    rw [this, mul_zero]
  rw [h0, zero_add, ← mul_sum]
  rfl

theorem mom_poly_lt {n : ℕ} (b : Fin n → ℝ) (y : Fin n → ℕ) (s : ℕ)
    (hv : ∀ p < s, mom b y p = 0) (Q : ℝ[X]) (hQ : Q.natDegree < s) :
    ∑ i, b i * Q.eval (y i : ℝ) = 0 := by
  rw [mom_poly_le b y s hv Q hQ.le, coeff_eq_zero_of_natDegree_lt hQ, zero_mul]

theorem choose_eq_eval (y e : ℕ) :
    ((y.choose e : ℕ) : ℝ) = (descPochhammer ℝ e).eval (y : ℝ) / (e.factorial : ℝ) := by
  rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp

/-- The binomial shift: from a vector whose first nonzero moment is `s = r + e`, multiplying
by `C(y, e)` gives a vector whose moments below `r` vanish and whose binomial `r`-moment is nonzero. -/
theorem shift_moments {n : ℕ} (b : Fin n → ℝ) (y : Fin n → ℕ) (r e : ℕ)
    (hv : ∀ p < r + e, mom b y p = 0) (hs : mom b y (r + e) ≠ 0) :
    (∀ p < r, ∑ i, b i * ((y i).choose e : ℝ) * (y i : ℝ) ^ p = 0) ∧
    ∑ i, b i * ((y i).choose e : ℝ) * ((y i).choose r : ℝ) ≠ 0 := by
  have hfe : (e.factorial : ℝ) ≠ 0 := by positivity
  have hfr : (r.factorial : ℝ) ≠ 0 := by positivity
  constructor
  · intro p hp
    have hdeg : (descPochhammer ℝ e * X ^ p).natDegree < r + e := by
      rw [(monic_descPochhammer ℝ e).natDegree_mul' (by simp), descPochhammer_natDegree,
        natDegree_X_pow]
      omega
    have h := mom_poly_lt b y (r + e) hv _ hdeg
    have e1 : ∀ i, b i * ((y i).choose e : ℝ) * (y i : ℝ) ^ p =
        (b i * (descPochhammer ℝ e * X ^ p).eval (y i : ℝ)) / e.factorial := by
      intro i
      rw [choose_eq_eval, eval_mul, eval_pow, eval_X]
      ring
    rw [sum_congr rfl (fun i _ => e1 i), ← sum_div, h, zero_div]
  · have hm : (descPochhammer ℝ e * descPochhammer ℝ r).Monic :=
      (monic_descPochhammer ℝ e).mul (monic_descPochhammer ℝ r)
    have hdeg : (descPochhammer ℝ e * descPochhammer ℝ r).natDegree = r + e := by
      rw [(monic_descPochhammer ℝ e).natDegree_mul (monic_descPochhammer ℝ r),
        descPochhammer_natDegree, descPochhammer_natDegree]
      ring
    have h := mom_poly_le b y (r + e) hv _ hdeg.le
    rw [← hdeg, hm.coeff_natDegree, one_mul, hdeg] at h
    have e1 : ∀ i, b i * ((y i).choose e : ℝ) * ((y i).choose r : ℝ) =
        (b i * (descPochhammer ℝ e * descPochhammer ℝ r).eval (y i : ℝ)) /
          (e.factorial * r.factorial) := by
      intro i
      rw [choose_eq_eval, choose_eq_eval, eval_mul]
      field_simp
    rw [sum_congr rfl (fun i _ => e1 i), ← sum_div, h]
    exact div_ne_zero hs (mul_ne_zero hfe hfr)

/-- Vandermonde: a nonzero vector has a nonzero moment below the number of (distinct) nodes. -/
theorem exists_mom_ne {n : ℕ} (b : Fin n → ℝ) (y : Fin n → ℕ) (hy : Function.Injective y)
    (hb : b ≠ 0) : ∃ p < n, mom b y p ≠ 0 := by
  by_contra h
  push_neg at h
  apply hb
  have hdet : (Matrix.vandermonde (fun i => (y i : ℝ))).det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    intro i j hij
    exact hy (by simpa using hij)
  apply Matrix.eq_zero_of_vecMul_eq_zero hdet
  funext j
  have := h j j.isLt
  unfold mom at this
  simp only [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply]
  exact this

end OMA.E1095.Kon


/-! Konyagin, step: Siegel's lemma by pigeonhole, for the binomial moments. -/

open Finset

namespace OMA.E1095.Kon

theorem siegel (n r : ℕ) (hr : 1 ≤ r) (hn : 2 * r ≤ n) (y w : Fin n → ℕ) (H : ℕ) (hH : 1 ≤ H)
    (hP : ∏ p ∈ range r, (∑ i, w i * (y i).choose p + 1) ≤ H ^ r) :
    ∃ a : Fin n → ℤ, a ≠ 0 ∧ (∀ i, |a i| ≤ H) ∧
      ∀ p < r, ∑ i, a i * ((w i : ℤ) * ((y i).choose p : ℤ)) = 0 := by
  classical
  set S : ℕ → ℕ := fun p => ∑ i, w i * (y i).choose p with hS
  let g : (Fin n → ℕ) → (Fin r → ℕ) := fun x p => ∑ i, x i * (w i * (y i).choose p)
  let A : Finset (Fin n → ℕ) := Fintype.piFinset (fun _ => range (H + 1))
  let B : Finset (Fin r → ℕ) := Fintype.piFinset (fun p : Fin r => range (H * S p + 1))
  have hmaps : ∀ x ∈ A, g x ∈ B := by
    intro x hx
    rw [Fintype.mem_piFinset] at hx ⊢
    intro p
    rw [mem_range, Nat.lt_succ_iff]
    simp only [g, hS]
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have := mem_range.1 (hx i)
    exact Nat.mul_le_mul_right _ (by omega)
  have hcard : B.card < A.card := by
    have cA : A.card = (H + 1) ^ n := by simp [A]
    have cB : B.card = ∏ p : Fin r, (H * S p + 1) := by simp [B]
    rw [cA, cB]
    have e1 : H ^ r * ∏ p ∈ range r, (S p + 1) = ∏ p : Fin r, (H * (S p + 1)) := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
        Fin.prod_univ_eq_prod_range (fun p => S p + 1)]
    have h1 : ∏ p : Fin r, (H * S p + 1) ≤ H ^ r * ∏ p ∈ range r, (S p + 1) := by
      rw [e1]
      apply prod_le_prod'
      intro p _
      nlinarith
    have h2 : H ^ r * ∏ p ∈ range r, (S p + 1) ≤ H ^ n := by
      calc H ^ r * ∏ p ∈ range r, (S p + 1) ≤ H ^ r * H ^ r := Nat.mul_le_mul_left _ hP
        _ = H ^ (2 * r) := by ring
        _ ≤ H ^ n := Nat.pow_le_pow_right hH hn
    have h3 : H ^ n < (H + 1) ^ n := Nat.pow_lt_pow_left (by omega) (by omega)
    omega
  obtain ⟨x, hx, x', hx', hne, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  refine ⟨fun i => (x i : ℤ) - x' i, ?_, ?_, ?_⟩
  · intro h0
    apply hne
    funext i
    have := congrFun h0 i
    simp only [Pi.zero_apply, sub_eq_zero] at this
    exact_mod_cast this
  · intro i
    rw [Fintype.mem_piFinset] at hx hx'
    have h1 := mem_range.1 (hx i)
    have h2 := mem_range.1 (hx' i)
    rw [abs_le]
    constructor <;> push_cast <;> omega
  · intro p hp
    have := congrFun heq ⟨p, hp⟩
    simp only [g] at this
    have h' : (∑ i, (x i : ℤ) * ((w i : ℤ) * ((y i).choose p : ℤ))) =
        ∑ i, (x' i : ℤ) * ((w i : ℤ) * ((y i).choose p : ℤ)) := by exact_mod_cast this
    simp only [sub_mul, sum_sub_distrib, h', sub_self]

end OMA.E1095.Kon


/-! Konyagin, step: Taylor expansion with Lagrange remainder in the `deriv^[p]` form. -/

open Real

namespace OMA.E1095.Kon

theorem taylor_bound (f : ℝ → ℝ) (r : ℕ) (N : ℝ)
    (hf : ContDiffOn ℝ (r + 1 : ℕ) f (Set.Ioo (-1) (N + 1)))
    (c h D1 : ℝ) (hc : 0 ≤ c) (hh : 0 ≤ h) (hcN : c + h ≤ N)
    (hD : ∀ x ∈ Set.Icc (0 : ℝ) N, |deriv^[r + 1] f x| ≤ D1) :
    |f (c + h) - ∑ p ∈ Finset.range (r + 1), deriv^[p] f c * h ^ p / (p.factorial : ℝ)| ≤
      D1 * h ^ (r + 1) / ((r + 1).factorial : ℝ) := by
  rcases hh.eq_or_lt with h0 | hpos
  · subst h0
    have : ∑ p ∈ Finset.range (r + 1), deriv^[p] f c * (0:ℝ) ^ p / (p.factorial : ℝ)
        = f c := by
      rw [Finset.sum_range_succ', Finset.sum_eq_zero]
      · simp
      · intro i _
        simp
    rw [add_zero, this]
    simp
  · have hsub : Set.Icc c (c + h) ⊆ Set.Ioo (-1) (N + 1) := by
      intro x hx
      constructor <;> linarith [hx.1, hx.2]
    have hopen : IsOpen (Set.Ioo (-1 : ℝ) (N + 1)) := isOpen_Ioo
    have hCA : ∀ x ∈ Set.Icc c (c + h), ContDiffAt ℝ (r + 1 : ℕ) f x := fun x hx =>
      (hf.contDiffAt (hopen.mem_nhds (hsub hx)))
    have heq : ∀ k : ℕ, k ≤ r + 1 → ∀ x ∈ Set.Icc c (c + h),
        iteratedDerivWithin k f (Set.Icc c (c + h)) x = deriv^[k] f x := by
      intro k hk x hx
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
        ((hCA x hx).of_le (by exact_mod_cast hk)) hx, iteratedDeriv_eq_iterate]
    have hne : c ≠ c + h := by linarith
    have huI : Set.uIcc c (c + h) = Set.Icc c (c + h) := Set.uIcc_of_le (by linarith)
    have huO : Set.uIoo c (c + h) = Set.Ioo c (c + h) := by
      ext x; simp [Set.uIoo, Set.uIcc, min_eq_left (show c ≤ c + h by linarith),
        max_eq_right (show c ≤ c + h by linarith)]
    have hcd : ContDiffOn ℝ r f (Set.uIcc c (c + h)) := by
      rw [huI]
      exact (hf.mono hsub).of_le (by exact_mod_cast Nat.le_succ r)
    have hdiff : DifferentiableOn ℝ (iteratedDerivWithin r f (Set.uIcc c (c + h)))
        (Set.uIoo c (c + h)) := by
      rw [huI, huO]
      have : DifferentiableOn ℝ (deriv^[r] f) (Set.Ioo c (c + h)) := by
        intro x hx
        have hx' : x ∈ Set.Icc c (c + h) := Set.Ioo_subset_Icc_self hx
        have hk : ∀ k : ℕ, k ≤ r → ContDiffOn ℝ ((r + 1 - k : ℕ) : ℕ∞) (deriv^[k] f)
            (Set.Ioo (-1) (N + 1)) := by
          intro k
          induction k with
          | zero => intro _; simpa using hf
          | succ k ih =>
            intro hk
            have := (ih (by omega)).deriv_of_isOpen hopen (m := ((r + 1 - (k + 1) : ℕ) : ℕ∞))
              (by
                have : r + 1 - (k + 1) + 1 = r + 1 - k := by omega
                exact_mod_cast this.le)
            rw [Function.iterate_succ_apply']
            exact this
        have h1 := (hk r le_rfl)
        simp at h1
        exact (((h1.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds (hsub hx'))).differentiableWithinAt)
      refine this.congr ?_
      intro x hx
      exact heq r (Nat.le_succ r) x (Set.Ioo_subset_Icc_self hx)
    obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange (n := r) hne hcd hdiff
    rw [huO] at hx'
    rw [huI] at hrem
    have hx'I : x' ∈ Set.Icc c (c + h) := Set.Ioo_subset_Icc_self hx'
    rw [heq (r + 1) le_rfl x' hx'I] at hrem
    have hT : taylorWithinEval f r (Set.Icc c (c + h)) c (c + h) =
        ∑ p ∈ Finset.range (r + 1), deriv^[p] f c * h ^ p / (p.factorial : ℝ) := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl ?_
      intro k hk
      rw [heq k (by have := Finset.mem_range.1 hk; omega) c (Set.left_mem_Icc.2 (by linarith))]
      simp only [smul_eq_mul, add_sub_cancel_left]
      ring
    rw [hT] at hrem
    have hxD := hD x' ⟨by linarith [hx'I.1], by linarith [hx'I.2]⟩
    rw [hrem, add_sub_cancel_left, abs_div, abs_mul, abs_pow, abs_of_nonneg hpos.le,
      abs_of_pos (by positivity : (0:ℝ) < ((r+1).factorial : ℝ))]
    gcongr

end OMA.E1095.Kon


/-! Konyagin, step: a block of length `r X` (in a progression of step `l`) cannot contain `2r`
good points, under three smallness conditions. -/

open Finset Real

namespace OMA.E1095.Kon

theorem rX_pow_le (r p q : ℕ) (X : ℝ) (hX : 1 ≤ X) (hpq : p ≤ q) :
    ((r : ℝ) * X) ^ p / (p.factorial : ℝ) ≤ X ^ q * Real.exp r := by
  have h1 : ((r : ℝ) * X) ^ p / (p.factorial : ℝ) = X ^ p * ((r : ℝ) ^ p / (p.factorial : ℝ)) := by
    rw [mul_pow]; ring
  rw [h1]
  exact mul_le_mul (pow_le_pow_right₀ hX hpq) (Real.pow_div_factorial_le_exp (x := (r : ℝ)) (by positivity) p)
    (by positivity) (by positivity)

theorem choose_le_X (r y p q : ℕ) (X : ℝ) (hX : 1 ≤ X) (hy : (y : ℝ) ≤ r * X) (hpq : p ≤ q) :
    ((y.choose p : ℕ) : ℝ) ≤ X ^ q * Real.exp r := by
  calc ((y.choose p : ℕ) : ℝ) ≤ (y : ℝ) ^ p / (p.factorial : ℝ) := Nat.choose_le_pow_div p y
    _ ≤ ((r : ℝ) * X) ^ p / (p.factorial : ℝ) := by gcongr
    _ ≤ _ := rX_pow_le r p q X hX hpq

/-- Vanishing binomial moments imply vanishing power moments. -/
theorem bin_to_pow {n : ℕ} (b : Fin n → ℝ) (y : Fin n → ℕ) (s : ℕ)
    (hv : ∀ p < s, ∑ i, b i * ((y i).choose p : ℝ) = 0) : ∀ p < s, mom b y p = 0 := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro hp
    have hlow : ∀ q < p, mom b y q = 0 := fun q hq => ih q hq (by omega)
    have h := mom_poly_le b y p hlow (descPochhammer ℝ p) (by rw [descPochhammer_natDegree])
    have hc : (descPochhammer ℝ p).coeff p = 1 := by
      have := (monic_descPochhammer ℝ p).coeff_natDegree
      rwa [descPochhammer_natDegree] at this
    rw [hc, one_mul] at h
    rw [← h]
    have e1 : ∀ i, b i * (descPochhammer ℝ p).eval (y i : ℝ) =
        (p.factorial : ℝ) * (b i * ((y i).choose p : ℝ)) := by
      intro i
      rw [choose_eq_eval]
      field_simp
    rw [sum_congr rfl (fun i _ => e1 i), ← mul_sum, hv p hp, mul_zero]

theorem block_vec (r : ℕ) (hr : 2 ≤ r) (W X : ℝ) (hW : 1 ≤ W) (hX : 1 ≤ X)
    (y : Fin (2 * r) → ℕ) (hy : Function.Injective y) (hyM : ∀ i, (y i : ℝ) ≤ r * X)
    (w : Fin (2 * r) → ℕ) (hw : ∀ i, 0 < w i) (hwW : ∀ i, (w i : ℝ) ≤ W) :
    ∃ a' : Fin (2 * r) → ℤ,
      (∀ i, |(a' i : ℝ)| ≤ 6 * r * W * Real.exp r ^ 2 * X ^ (2 * r - 2)) ∧
      (∀ p < r, mom (fun i => (a' i : ℝ) * w i) y p = 0) ∧
      (∑ i, a' i * (w i : ℤ) * ((y i).choose r : ℤ)) ≠ 0 ∧
      mom (fun i => (a' i : ℝ) * w i) y r =
        (r.factorial : ℝ) * ((∑ i, a' i * (w i : ℤ) * ((y i).choose r : ℤ) : ℤ) : ℝ) := by
  classical
  have hr0 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hW0 : 0 < W := by linarith
  have hX0 : 0 < X := by linarith
  have hE1 : 1 ≤ Real.exp r := Real.one_le_exp (by positivity)
  -- Siegel
  set G : ℝ := 3 * r * W * Real.exp r * X ^ (r - 1) with hG
  have hXr1 : 1 ≤ X ^ (r - 1) := one_le_pow₀ hX
  have hG1 : 1 ≤ G := by
    rw [hG]
    have : (1 : ℝ) ≤ 3 * r * W := by nlinarith
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ (3 * r * W) * Real.exp r * X ^ (r - 1) := by gcongr
  set H : ℕ := ⌈G⌉₊ with hHdef
  have hGH : G ≤ H := Nat.le_ceil G
  have hH2 : (H : ℝ) ≤ 2 * G := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ G)
    linarith
  have hH1 : 1 ≤ H := by
    have : (1 : ℝ) ≤ H := le_trans hG1 hGH
    exact_mod_cast this
  have hP : ∏ p ∈ range r, (∑ i, w i * (y i).choose p + 1) ≤ H ^ r := by
    have hR : ((∏ p ∈ range r, (∑ i, w i * (y i).choose p + 1) : ℕ) : ℝ) ≤ ((H ^ r : ℕ) : ℝ) := by
      push_cast
      calc ∏ p ∈ range r, (∑ i, (w i : ℝ) * ((y i).choose p : ℝ) + 1)
          ≤ ∏ p ∈ range r, (H : ℝ) := by
            apply prod_le_prod (fun p _ => by positivity)
            intro p hp
            have hp' : p ≤ r - 1 := by have := mem_range.1 hp; omega
            have hsum : ∑ i, (w i : ℝ) * ((y i).choose p : ℝ) ≤
                ∑ _i : Fin (2 * r), W * (X ^ (r - 1) * Real.exp r) :=
              sum_le_sum (fun i _ => mul_le_mul (hwW i) (choose_le_X r (y i) p (r - 1) X hX (hyM i) hp')
                (by positivity) (by positivity))
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
            push_cast at hsum
            have : (1 : ℝ) ≤ r * W * Real.exp r * X ^ (r - 1) := by
              calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
                _ ≤ r * W * Real.exp r * X ^ (r - 1) := by gcongr; linarith
            nlinarith
        _ = (H : ℝ) ^ r := by rw [prod_const, card_range]
    exact_mod_cast hR
  obtain ⟨a, ha0, haH, hamom⟩ := siegel (2 * r) r (by omega) le_rfl y w H hH1 hP
  -- power moments of b = a w
  set b : Fin (2 * r) → ℝ := fun i => (a i : ℝ) * w i with hb
  have hbpow : ∀ p < r, mom b y p = 0 := by
    apply bin_to_pow
    intro p hp
    have := hamom p hp
    have h' : ((∑ i, a i * ((w i : ℤ) * ((y i).choose p : ℤ)) : ℤ) : ℝ) = 0 := by
      rw [this]; simp
    push_cast at h'
    rw [← h']
    exact sum_congr rfl (fun i _ => by simp only [hb]; ring)
  have hbne : b ≠ 0 := by
    intro h0
    apply ha0
    funext i
    have := congrFun h0 i
    simp only [hb, Pi.zero_apply, mul_eq_zero, Int.cast_eq_zero, Nat.cast_eq_zero] at this
    rcases this with h | h
    · exact h
    · exact absurd h (hw i).ne'
  have hex : ∃ p, p < 2 * r ∧ mom b y p ≠ 0 := by
    obtain ⟨p, hp, hp'⟩ := exists_mom_ne b y hy hbne
    exact ⟨p, hp, hp'⟩
  set s := Nat.find hex with hsdef
  have hs := Nat.find_spec hex
  rw [← hsdef] at hs
  have hsmin : ∀ p < s, mom b y p = 0 := by
    intro p hp
    have := Nat.find_min hex (hsdef ▸ hp)
    push_neg at this
    exact this (by omega)
  have hrs : r ≤ s := by
    by_contra h
    exact hs.2 (hbpow s (by omega))
  obtain ⟨e, he⟩ : ∃ e, s = r + e := ⟨s - r, by omega⟩
  have hre : r + e < 2 * r := by omega
  rw [he] at hsmin hs
  obtain ⟨P1, P2⟩ := shift_moments b y r e hsmin hs.2
  -- the shifted vector
  set a' : Fin (2 * r) → ℤ := fun i => a i * ((y i).choose e : ℤ) with ha'
  set Bint : ℤ := ∑ i, a' i * (w i : ℤ) * ((y i).choose r : ℤ) with hBint
  have hBreal : (Bint : ℝ) = ∑ i, b i * ((y i).choose e : ℝ) * ((y i).choose r : ℝ) := by
    rw [hBint]; push_cast
    exact sum_congr rfl (fun i _ => by simp only [ha', hb]; push_cast; ring)
  have hBne : Bint ≠ 0 := by
    intro h0
    apply P2
    rw [← hBreal, h0, Int.cast_zero]
  have hB1 : (1 : ℝ) ≤ |(Bint : ℝ)| := by
    have := Int.one_le_abs hBne
    rw [← Int.cast_abs]; exact_mod_cast this
  set b' : Fin (2 * r) → ℝ := fun i => b i * ((y i).choose e : ℝ) with hb'
  have hb'a : ∀ i, b' i = (a' i : ℝ) * w i := by
    intro i; simp only [hb', hb, ha']; push_cast; ring
  have hb'mom : ∀ p < r, mom b' y p = 0 := by
    intro p hp
    have := P1 p hp
    rw [← this]
    rfl
  have hb'r : mom b' y r = (r.factorial : ℝ) * Bint := by
    have h := mom_poly_le b' y r hb'mom (descPochhammer ℝ r) (by rw [descPochhammer_natDegree])
    have hc : (descPochhammer ℝ r).coeff r = 1 := by
      have := (monic_descPochhammer ℝ r).coeff_natDegree
      rwa [descPochhammer_natDegree] at this
    rw [hc, one_mul] at h
    rw [← h, hBreal, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [choose_eq_eval (y i) r]
    simp only [hb']
    field_simp
  refine ⟨a', fun i => ?_, fun p hp => ?_, hBne, ?_⟩
  · simp only [ha']
    push_cast
    rw [abs_mul, Nat.abs_cast]
    have h1 : |(a i : ℝ)| ≤ 2 * (3 * r * W * Real.exp r * X ^ (r - 1)) :=
      le_trans (by exact_mod_cast haH i) hH2
    have h2 := choose_le_X r (y i) e (r - 1) X hX (hyM i) (by omega)
    have e2 : X ^ (2 * r - 2) = X ^ (r - 1) * X ^ (r - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [e2]
    calc |(a i : ℝ)| * ((y i).choose e : ℝ) ≤ 2 * (3 * r * W * Real.exp r * X ^ (r - 1)) *
          (X ^ (r - 1) * Real.exp r) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by ring
  · rw [← hb'mom p hp]
    exact congrArg (fun z => mom z y p) (funext fun i => (hb'a i).symm)
  · rw [← hb'r]
    exact congrArg (fun z => mom z y r) (funext fun i => (hb'a i).symm)


theorem sum_card_const {n : ℕ} (q : ℝ) : ∑ _i : Fin n, q = n * q := by
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The Taylor main term collapses to the `r`-th term. -/
theorem taylor_collapse (r : ℕ) (n : ℕ) (b : Fin n → ℝ) (y : Fin n → ℕ) (d : ℕ → ℝ) (lr : ℝ)
    (hv : ∀ p < r, mom b y p = 0) (B : ℝ) (hB : mom b y r = (r.factorial : ℝ) * B) :
    ∑ i, b i * ∑ p ∈ range (r + 1), d p * (lr * y i) ^ p / (p.factorial : ℝ) =
      d r * lr ^ r * B := by
  have e1 : ∑ i, b i * ∑ p ∈ range (r + 1), d p * (lr * y i) ^ p / (p.factorial : ℝ) =
      ∑ p ∈ range (r + 1), d p * lr ^ p / (p.factorial : ℝ) * mom b y p := by
    simp only [mul_sum, mom]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro i _
    rw [mul_pow]; ring
  rw [e1, sum_range_succ, sum_eq_zero (fun p hp => by rw [hv p (mem_range.1 hp), mul_zero]),
    zero_add, hB]
  have : (r.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- Final arithmetic contradiction. -/
theorem final_step (Z : ℤ) (M0 Rs E Dl α : ℝ) (hZ : (Z : ℝ) = M0 + Rs - E)
    (hM0 : |M0| ≤ α) (hα : α ≤ 1 / 4) (hRs : |Rs| ≤ Dl / 8) (hE : |E| ≤ Dl / 8)
    (hDl : Dl ≤ 1 / 4) (hDl0 : 0 < Dl) (hlow : Dl / 2 ≤ |M0|) : False := by
  have h1 : |(Z : ℝ)| < 1 := by
    rw [hZ]
    have := abs_sub (M0 + Rs) E
    have := abs_add_le M0 Rs
    linarith
  have hZ0 : Z = 0 := by
    by_contra h
    have h2 := Int.one_le_abs h
    have : (1 : ℝ) ≤ |(Z : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast h2
    linarith
  rw [hZ0, Int.cast_zero] at hZ
  have e : M0 = E - Rs := by linarith
  have := abs_sub E Rs
  rw [e] at hlow
  linarith

theorem Y_ge_one (r : ℕ) (hr : 2 ≤ r) (W : ℝ) (hW : 1 ≤ W) :
    1 ≤ 12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3 := by
  have hr0 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
  have h2 : (1 : ℝ) ≤ W ^ 2 := by nlinarith
  have h3 : (1 : ℝ) ≤ Real.exp r ^ 3 := one_le_pow₀ (Real.one_le_exp (by positivity))
  calc (1 : ℝ) ≤ 12 * 1 * 1 * 1 := by norm_num
    _ ≤ _ := by gcongr

theorem block_false (r : ℕ) (hr : 2 ≤ r) (f : ℝ → ℝ) (N D D1 W δ X : ℝ)
    (hf : ContDiffOn ℝ (r + 1 : ℕ) f (Set.Ioo (-1) (N + 1)))
    (hder : ∀ x ∈ Set.Icc (0 : ℝ) N, D / 2 ≤ |deriv^[r] f x| ∧ |deriv^[r] f x| ≤ D ∧
        |deriv^[r + 1] f x| ≤ D1)
    (hD : 0 < D) (hW : 1 ≤ W) (hX : 1 ≤ X) (l : ℕ) (hl : 1 ≤ l) (c : ℤ) (hc : 0 ≤ c)
    (y : Fin (2 * r) → ℕ) (hy : Function.Injective y) (hyM : ∀ i, (y i : ℝ) ≤ r * X)
    (hyN : ∀ i, ((c : ℝ) + l * y i) ≤ N)
    (v : Fin (2 * r) → ℤ) (w : Fin (2 * r) → ℕ) (hw : ∀ i, 0 < w i) (hwW : ∀ i, (w i : ℝ) ≤ W)
    (hgood : ∀ i, |f ((c : ℝ) + l * y i) - v i / w i| < δ)
    (hA : 12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3 * ((l : ℝ) ^ r * D) * X ^ (3 * r - 2) ≤ 1 / 4)
    (hB : 12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3 * ((l : ℝ) ^ (r + 1) * D1) * X ^ (3 * r - 1) ≤
      (l : ℝ) ^ r * D / 8)
    (hC : 12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3 * δ * X ^ (2 * r - 2) ≤ (l : ℝ) ^ r * D / 8) :
    False := by
  have hW0 : 0 < W := by linarith
  have hX0 : 0 < X := by linarith
  have hE1 : 1 ≤ Real.exp r := Real.one_le_exp (by positivity)
  have hcN : (c : ℝ) ≤ N := by
    have := hyN ⟨0, by omega⟩
    have : (0 : ℝ) ≤ l * y ⟨0, by omega⟩ := by positivity
    linarith
  have hc0 : (0 : ℝ) ≤ c := by exact_mod_cast hc
  have hcI : (c : ℝ) ∈ Set.Icc (0 : ℝ) N := ⟨hc0, hcN⟩
  have hD1 : 0 ≤ D1 := le_trans (abs_nonneg _) (hder c hcI).2.2
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) (hgood ⟨0, by omega⟩).le
  obtain ⟨a', ha'K, hmom, hBne, hBr⟩ := block_vec r hr W X hW hX y hy hyM w hw hwW
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 6 * r * W * Real.exp r ^ 2 * X ^ (2 * r - 2) := ⟨_, rfl⟩
  obtain ⟨Bint, hBint⟩ : ∃ B : ℤ, B = ∑ i, a' i * (w i : ℤ) * ((y i).choose r : ℤ) := ⟨_, rfl⟩
  rw [← hBint] at hBne hBr
  obtain ⟨b', hb'⟩ : ∃ b' : Fin (2 * r) → ℝ, b' = fun i => (a' i : ℝ) * w i := ⟨_, rfl⟩
  rw [← hb'] at hmom hBr
  have hb'K : ∀ i, |b' i| ≤ K * W := by
    intro i
    rw [hb', abs_mul, Nat.abs_cast, hK]
    exact mul_le_mul (ha'K i) (hwW i) (by positivity) (by positivity)
  have hK2 : 2 * r * (K * W) = 12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 2 * X ^ (2 * r - 2) := by
    rw [hK]; ring
  have hK0 : 0 ≤ K * W := le_trans (abs_nonneg _) (hb'K ⟨0, by omega⟩)
  -- Taylor
  obtain ⟨T, hT⟩ : ∃ T : Fin (2 * r) → ℝ, T = fun i =>
      ∑ p ∈ range (r + 1), deriv^[p] f c * ((l : ℝ) * y i) ^ p / (p.factorial : ℝ) := ⟨_, rfl⟩
  have hTay : ∀ i, |f ((c : ℝ) + l * y i) - T i| ≤
      D1 * ((l : ℝ) * y i) ^ (r + 1) / ((r + 1).factorial : ℝ) := by
    intro i
    rw [hT]
    exact taylor_bound f r N hf c (l * y i) D1 hc0 (by positivity) (hyN i)
      (fun x hx => (hder x hx).2.2)
  have hsumT : ∑ i, b' i * T i = deriv^[r] f c * (l : ℝ) ^ r * Bint := by
    rw [hT]
    exact taylor_collapse r (2 * r) b' y (fun p => deriv^[p] f c) l hmom Bint hBr
  -- remainder
  have hRs : |∑ i, b' i * (f ((c : ℝ) + l * y i) - T i)| ≤ (l : ℝ) ^ r * D / 8 := by
    refine le_trans ?_ hB
    have hi : ∀ i, |b' i * (f ((c : ℝ) + l * y i) - T i)| ≤
        K * W * (D1 * ((l : ℝ) ^ (r + 1) * (X ^ (r + 1) * Real.exp r))) := by
      intro i
      rw [abs_mul]
      apply mul_le_mul (hb'K i) _ (abs_nonneg _) hK0
      refine (hTay i).trans ?_
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ hD1
      rw [mul_pow, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc (y i : ℝ) ^ (r + 1) / ((r + 1).factorial : ℝ) ≤
            ((r : ℝ) * X) ^ (r + 1) / ((r + 1).factorial : ℝ) := by gcongr; exact hyM i
        _ ≤ _ := rX_pow_le r (r + 1) (r + 1) X hX le_rfl
    calc _ ≤ ∑ i, |b' i * (f ((c : ℝ) + l * y i) - T i)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (2 * r), K * W * (D1 * ((l : ℝ) ^ (r + 1) * (X ^ (r + 1) * Real.exp r))) :=
          sum_le_sum (fun i _ => hi i)
      _ = 2 * r * (K * W) * (D1 * ((l : ℝ) ^ (r + 1) * (X ^ (r + 1) * Real.exp r))) := by
          rw [sum_card_const]; push_cast; ring
      _ = _ := by
          rw [hK2]
          have : X ^ (3 * r - 1) = X ^ (2 * r - 2) * X ^ (r + 1) := by
            rw [← pow_add]; congr 1; omega
          rw [this]; ring
  -- approximation error
  obtain ⟨Z, hZ⟩ : ∃ Z : ℤ, Z = ∑ i, a' i * v i := ⟨_, rfl⟩
  have hE : |∑ i, b' i * f ((c : ℝ) + l * y i) - Z| ≤ (l : ℝ) ^ r * D / 8 := by
    refine le_trans ?_ hC
    have e1 : ∑ i, b' i * f ((c : ℝ) + l * y i) - Z =
        ∑ i, (a' i : ℝ) * w i * (f ((c : ℝ) + l * y i) - v i / w i) := by
      rw [hZ]; push_cast
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      rw [hb']
      have : (w i : ℝ) ≠ 0 := by exact_mod_cast (hw i).ne'
      field_simp
    rw [e1]
    have hi : ∀ i, |(a' i : ℝ) * w i * (f ((c : ℝ) + l * y i) - v i / w i)| ≤ K * W * δ := by
      intro i
      rw [abs_mul]
      have : |(a' i : ℝ) * w i| ≤ K * W := by
        have := hb'K i; rw [hb'] at this; exact this
      exact mul_le_mul this (hgood i).le (abs_nonneg _) hK0
    calc _ ≤ ∑ i, |(a' i : ℝ) * w i * (f ((c : ℝ) + l * y i) - v i / w i)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (2 * r), K * W * δ := sum_le_sum (fun i _ => hi i)
      _ = 2 * r * (K * W) * δ := by rw [sum_card_const]; push_cast; ring
      _ = (12 * (r : ℝ) ^ 2 * W ^ 2 * X ^ (2 * r - 2) * δ) * Real.exp r ^ 2 := by rw [hK2]; ring
      _ ≤ (12 * (r : ℝ) ^ 2 * W ^ 2 * X ^ (2 * r - 2) * δ) * Real.exp r ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hE1 (by norm_num)) (by positivity)
      _ = _ := by ring
  -- main term
  have hBbd : |(Bint : ℝ)| ≤ 2 * r * (K * W) * (X ^ r * Real.exp r) := by
    have hBreal : (Bint : ℝ) = ∑ i, b' i * ((y i).choose r : ℝ) := by
      rw [hBint, hb']; push_cast
      exact sum_congr rfl (fun i _ => by ring)
    rw [hBreal]
    calc _ ≤ ∑ i, |b' i * ((y i).choose r : ℝ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (2 * r), K * W * (X ^ r * Real.exp r) := by
          apply sum_le_sum
          intro i _
          rw [abs_mul, Nat.abs_cast]
          exact mul_le_mul (hb'K i) (choose_le_X r (y i) r r X hX (hyM i) le_rfl) (by positivity)
            hK0
      _ = _ := by rw [sum_card_const]; push_cast; ring
  have hdr : |deriv^[r] f c| ≤ D := (hder c hcI).2.1
  have hdr2 : D / 2 ≤ |deriv^[r] f c| := (hder c hcI).1
  have hlp : (0 : ℝ) < (l : ℝ) ^ r := by positivity
  have hmain : |deriv^[r] f c * (l : ℝ) ^ r * Bint| ≤
      12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3 * ((l : ℝ) ^ r * D) * X ^ (3 * r - 2) := by
    rw [abs_mul, abs_mul, abs_of_pos hlp]
    rw [hK2] at hBbd
    have e3 : X ^ (3 * r - 2) = X ^ (2 * r - 2) * X ^ r := by
      rw [← pow_add]; congr 1; omega
    rw [e3]
    calc |deriv^[r] f c| * (l : ℝ) ^ r * |(Bint : ℝ)| ≤ D * (l : ℝ) ^ r *
          (12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 2 * X ^ (2 * r - 2) * (X ^ r * Real.exp r)) := by
          gcongr
      _ = _ := by ring
  have hB1 : (1 : ℝ) ≤ |(Bint : ℝ)| := by
    have := Int.one_le_abs hBne
    rw [← Int.cast_abs]; exact_mod_cast this
  have hlow : (l : ℝ) ^ r * D / 2 ≤ |deriv^[r] f c * (l : ℝ) ^ r * Bint| := by
    rw [abs_mul, abs_mul, abs_of_pos hlp]
    have h1 : D / 2 * (l : ℝ) ^ r ≤ |deriv^[r] f c| * (l : ℝ) ^ r :=
      mul_le_mul_of_nonneg_right hdr2 hlp.le
    have h2 : |deriv^[r] f c| * (l : ℝ) ^ r ≤ |deriv^[r] f c| * (l : ℝ) ^ r * |(Bint : ℝ)| := by
      have h0 : 0 ≤ |deriv^[r] f c| * (l : ℝ) ^ r := by positivity
      nlinarith
    linarith
  have hDl0 : 0 < (l : ℝ) ^ r * D := by positivity
  have hDl : (l : ℝ) ^ r * D ≤ 1 / 4 := by
    have hY := Y_ge_one r hr W hW
    have hXp : 1 ≤ X ^ (3 * r - 2) := one_le_pow₀ hX
    have h1 : (l : ℝ) ^ r * D ≤ 12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3 * ((l : ℝ) ^ r * D) :=
      le_mul_of_one_le_left hDl0.le hY
    have h2 : 12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3 * ((l : ℝ) ^ r * D) ≤
        12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3 * ((l : ℝ) ^ r * D) * X ^ (3 * r - 2) :=
      le_mul_of_one_le_right (by positivity) hXp
    linarith
  have hsplit : (Z : ℝ) = deriv^[r] f c * (l : ℝ) ^ r * Bint +
      ∑ i, b' i * (f ((c : ℝ) + l * y i) - T i) - (∑ i, b' i * f ((c : ℝ) + l * y i) - Z) := by
    rw [← hsumT]
    simp only [mul_sub, sum_sub_distrib]
    ring
  exact final_step Z _ _ _ ((l : ℝ) ^ r * D) _ hsplit hmain hA hRs hE hDl hDl0 hlow

end OMA.E1095.Kon


/-! Konyagin, step: counting by residue classes mod `l` and blocks of length `L`. -/

namespace OMA.E1095.Kon

theorem block_count (S : Finset ℤ) (N : ℝ) (hN : 0 ≤ N) (hS : ∀ u ∈ S, 0 ≤ u ∧ (u : ℝ) ≤ N)
    (l L B : ℕ) (hl : 0 < l) (hL : 0 < L)
    (hblock : ∀ c : ℤ, 0 ≤ c →
      (S.filter (fun u => ∃ y : ℕ, y < L ∧ u = c + (l : ℤ) * y)).card ≤ B) :
    (S.card : ℝ) ≤ B * (N / L + l) := by
  set K : ℕ := ⌊N / ((l : ℝ) * L)⌋₊ with hK
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hsub : S ⊆ (Finset.range l ×ˢ Finset.range (K + 1)).biUnion
      (fun p : ℕ × ℕ => S.filter (fun u => ∃ y : ℕ, y < L ∧
        u = ((p.1 : ℤ) + (l : ℤ) * L * p.2) + (l : ℤ) * y)) := by
    intro u hu
    obtain ⟨h0, hN'⟩ := hS u hu
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have h1 : n = n % l + l * (n / l) := (Nat.mod_add_div n l).symm
    have h2 : n / l = n / l % L + L * (n / l / L) := (Nat.mod_add_div (n / l) L).symm
    have h3 : n = n % l + l * L * (n / l / L) + l * (n / l % L) := by
      generalize n / l / L = a at *
      generalize n / l % L = b at *
      generalize n / l = q at *
      generalize n % l = r at *
      subst h2
      nlinarith
    have hk : n / l / L ≤ K := by
      rw [hK]
      apply Nat.le_floor
      rw [le_div_iff₀ (by positivity)]
      have a1 : n / l / L * L ≤ n / l := Nat.div_mul_le_self _ _
      have a2 : n / l * l ≤ n := Nat.div_mul_le_self _ _
      have a3 : n / l / L * L * l ≤ n := le_trans (Nat.mul_le_mul_right l a1) a2
      have a4 : ((n / l / L * L * l : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast a3
      push_cast at a4
      push_cast at hN'
      nlinarith
    simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_range, Finset.mem_filter]
    refine ⟨(n % l, n / l / L), ⟨Nat.mod_lt _ hl, by simp only; omega⟩, hu, n / l % L,
      Nat.mod_lt _ hL, ?_⟩
    simp only
    exact_mod_cast h3
  have hcard : S.card ≤ (l * (K + 1)) * B := by
    calc S.card ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_card_nsmul _ _ B (fun p _ => hblock _ (by positivity))
      _ = _ := by simp
  have hKle : (K : ℝ) ≤ N / ((l : ℝ) * L) := Nat.floor_le (by positivity)
  have hc : (S.card : ℝ) ≤ (l * (K + 1) : ℕ) * B := by exact_mod_cast hcard
  push_cast at hc
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  calc (S.card : ℝ) ≤ l * (K + 1) * B := hc
    _ ≤ l * (N / ((l : ℝ) * L) + 1) * B := by gcongr
    _ = B * (N / L + l) := by field_simp

end OMA.E1095.Kon


/-! Konyagin, final assembly: `konyagin : KonyaginThm`. -/

open Finset Real

namespace OMA.E1095.Kon

/-- From `X ≤ 1 / z^{1/k}` get `z X^k ≤ 1`. -/
theorem pow_le_of_le_rpow (k : ℕ) (hk : 0 < k) (kr : ℝ) (hkr : (k : ℝ) = kr) (z X : ℝ)
    (hz : 0 < z) (hX : 0 ≤ X) (h : X * z ^ kr⁻¹ ≤ 1) : z * X ^ k ≤ 1 := by
  have hq : (z ^ kr⁻¹) ^ k = z := by
    rw [← hkr]; exact Real.rpow_inv_natCast_pow hz.le hk.ne'
  have h1 : (X * z ^ kr⁻¹) ^ k ≤ 1 := pow_le_one₀ (by positivity) h
  rw [mul_pow, hq] at h1
  linarith

theorem term_bound (K Q Q' k c : ℝ) (hk : 0 < k) (hK0 : 0 ≤ K) (hK : K ≤ Real.exp (c * k))
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ Q') : (K * Q) ^ k⁻¹ ≤ Real.exp c * Q' ^ k⁻¹ := by
  rw [Real.mul_rpow hK0 hQ0]
  apply mul_le_mul _ (Real.rpow_le_rpow hQ0 hQ (by positivity)) (by positivity) (by positivity)
  calc K ^ k⁻¹ ≤ (Real.exp (c * k)) ^ k⁻¹ := Real.rpow_le_rpow hK0 hK (by positivity)
    _ = Real.exp c := by rw [← Real.exp_mul]; congr 1; field_simp

theorem exp_four_ge : (96 : ℝ) ≤ Real.exp 5 ∧ (48 : ℝ) ≤ Real.exp 4 := by
  have h := Real.exp_one_gt_d9
  have e5 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  have e4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have h0 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith
  constructor
  · rw [e5]; nlinarith [pow_le_pow_left₀ (by norm_num) h0 5]
  · rw [e4]; nlinarith [pow_le_pow_left₀ (by norm_num) h0 4]

theorem nat_le_exp (r : ℕ) : (r : ℝ) ≤ Real.exp r := by
  have := Real.add_one_le_exp (r : ℝ); linarith

theorem sq_le_exp (r : ℕ) : (r : ℝ) ^ 2 ≤ Real.exp (2 * r) := by
  rw [show (2 : ℝ) * r = r + r by ring, Real.exp_add, sq]
  exact mul_le_mul (nat_le_exp r) (nat_le_exp r) (by positivity) (by positivity)

theorem two_pow_le_exp (r : ℕ) : (2 : ℝ) ^ r ≤ Real.exp r := by
  rw [← Real.exp_one_rpow, Real.rpow_natCast]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) r

/-- No block of length `L ≤ r X` contains `2r` good points. -/
theorem block_le (r : ℕ) (hr : 2 ≤ r) (f : ℝ → ℝ) (N D D1 W δ X : ℝ)
    (hf : ContDiffOn ℝ (r + 1 : ℕ) f (Set.Ioo (-1) (N + 1)))
    (hder : ∀ x ∈ Set.Icc (0 : ℝ) N, D / 2 ≤ |deriv^[r] f x| ∧ |deriv^[r] f x| ≤ D ∧
        |deriv^[r + 1] f x| ≤ D1)
    (hD : 0 < D) (hW : 1 ≤ W) (hX : 1 ≤ X) (l : ℕ) (hl : 1 ≤ l) (L : ℕ) (hLX : (L : ℝ) ≤ r * X)
    (hA : 12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3 * ((l : ℝ) ^ r * D) * X ^ (3 * r - 2) ≤ 1 / 4)
    (hB : 12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3 * ((l : ℝ) ^ (r + 1) * D1) * X ^ (3 * r - 1) ≤
      (l : ℝ) ^ r * D / 8)
    (hC : 12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3 * δ * X ^ (2 * r - 2) ≤ (l : ℝ) ^ r * D / 8)
    (S : Finset ℤ) (hS : ∀ u ∈ S, 0 ≤ u ∧ (u : ℝ) ≤ N ∧
        ∃ (v : ℤ) (w : ℕ), 0 < w ∧ (w : ℝ) ≤ W ∧ |f u - (v : ℝ) / w| < δ)
    (c : ℤ) (hc : 0 ≤ c) :
    (S.filter (fun u => ∃ y : ℕ, y < L ∧ u = c + (l : ℤ) * y)).card ≤ 2 * r - 1 := by
  classical
  by_contra h
  have h2 : 2 * r ≤ (S.filter (fun u => ∃ y : ℕ, y < L ∧ u = c + (l : ℤ) * y)).card := by omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h2
  have hmem : ∀ i : Fin (2 * r), T.orderEmbOfFin hTcard i ∈
      S.filter (fun u => ∃ y : ℕ, y < L ∧ u = c + (l : ℤ) * y) :=
    fun i => hTsub (Finset.orderEmbOfFin_mem T hTcard i)
  have hY : ∀ i : Fin (2 * r), ∃ y : ℕ, y < L ∧ T.orderEmbOfFin hTcard i = c + (l : ℤ) * y :=
    fun i => (mem_filter.1 (hmem i)).2
  choose y hyL hyeq using hY
  have hS' : ∀ i : Fin (2 * r), ∃ (v : ℤ) (w : ℕ), 0 < w ∧ (w : ℝ) ≤ W ∧
      |f (T.orderEmbOfFin hTcard i) - (v : ℝ) / w| < δ :=
    fun i => (hS _ (mem_filter.1 (hmem i)).1).2.2
  choose v w hw hwW hgood using hS'
  have hcast : ∀ i, ((T.orderEmbOfFin hTcard i : ℤ) : ℝ) = (c : ℝ) + l * y i := by
    intro i; rw [hyeq i]; push_cast; ring
  have hyinj : Function.Injective y := by
    intro i j hij
    apply (T.orderEmbOfFin hTcard).injective
    rw [hyeq i, hyeq j, hij]
  apply block_false r hr f N D D1 W δ X hf hder hD hW hX l hl c hc y hyinj
    (fun i => le_trans (by exact_mod_cast (hyL i).le) hLX)
    (fun i => by rw [← hcast i]; exact (hS _ (mem_filter.1 (hmem i)).1).2.1)
    v w hw hwW (fun i => by rw [← hcast i]; exact hgood i) hA hB hC

/-- `|S| ≤ N + 1`. -/
theorem card_le_N (S : Finset ℤ) (N : ℝ) (hN : 0 ≤ N) (hS : ∀ u ∈ S, 0 ≤ u ∧ (u : ℝ) ≤ N) :
    (S.card : ℝ) ≤ N + 1 := by
  classical
  have := block_count S N hN hS 1 1 1 one_pos one_pos (by
    intro c _
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨y1, hy1, e1⟩ := (mem_filter.1 ha).2
    obtain ⟨y2, hy2, e2⟩ := (mem_filter.1 hb).2
    have : y1 = 0 := by omega
    have : y2 = 0 := by omega
    subst y1; subst y2
    rw [e1, e2])
  simpa using this

end OMA.E1095.Kon

namespace OMA.E1095

open Kon

theorem t_le_konT (r : ℕ) (hr : 2 ≤ r) (W δ lam Dr Dr1 : ℝ) (hW : 1 ≤ W) (hδ : 0 < δ)
    (hlam : 1 ≤ lam) (hDr : 0 < Dr) (hDr1 : 0 < Dr1) (l : ℕ) (hl1 : 1 ≤ l) (hll : (l : ℝ) ≤ lam)
    (hl2 : lam ≤ 2 * l) :
    (4 * (12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3) * ((l : ℝ) ^ r * Dr)) ^ (3 * (r : ℝ) - 2)⁻¹ +
    (8 * (12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3) * ((l : ℝ) ^ (r + 1) * Dr1) /
      ((l : ℝ) ^ r * Dr)) ^ (3 * (r : ℝ) - 1)⁻¹ +
    (8 * (12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3) * δ / ((l : ℝ) ^ r * Dr)) ^ (2 * (r : ℝ) - 2)⁻¹
      ≤ Real.exp 9 * konT r W δ lam Dr Dr1 := by
  have hr0 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
  have hE := exp_four_ge
  have hsq := sq_le_exp r
  have h2r := two_pow_le_exp r
  have hexp3 : Real.exp r ^ 3 = Real.exp (3 * r) := by
    rw [← Real.exp_nat_mul]; norm_num
  -- term 1
  have t1 : (4 * (12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3) * ((l : ℝ) ^ r * Dr)) ^
      (3 * (r : ℝ) - 2)⁻¹ ≤ Real.exp 6 * (Dr * lam ^ r * W ^ 2) ^ (3 * (r : ℝ) - 2)⁻¹ := by
    have e : 4 * (12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3) * ((l : ℝ) ^ r * Dr) =
        (48 * (r : ℝ) ^ 2 * Real.exp (3 * r)) * (W ^ 2 * (l : ℝ) ^ r * Dr) := by
      rw [hexp3]; ring
    rw [e]
    apply term_bound _ _ _ _ _ (by linarith) (by positivity) _ (by positivity)
    · have : (l : ℝ) ^ r ≤ lam ^ r := pow_le_pow_left₀ hl0.le hll r
      have h0 : 0 ≤ W ^ 2 * Dr := by positivity
      nlinarith
    · calc 48 * (r : ℝ) ^ 2 * Real.exp (3 * r) ≤ Real.exp 4 * Real.exp (2 * r) * Real.exp (3 * r) := by
            gcongr; exact hE.2
        _ = Real.exp (4 + 5 * r) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (6 * (3 * r - 2)) := Real.exp_le_exp.2 (by linarith)
  -- term 3 (the Dr1 term)
  have t3 : (8 * (12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3) * ((l : ℝ) ^ (r + 1) * Dr1) /
      ((l : ℝ) ^ r * Dr)) ^ (3 * (r : ℝ) - 1)⁻¹ ≤
      Real.exp 6 * (Dr1 * lam * W ^ 2 / Dr) ^ (3 * (r : ℝ) - 1)⁻¹ := by
    have e : 8 * (12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3) * ((l : ℝ) ^ (r + 1) * Dr1) /
        ((l : ℝ) ^ r * Dr) = (96 * (r : ℝ) ^ 2 * Real.exp (3 * r)) * (Dr1 * l * W ^ 2 / Dr) := by
      rw [hexp3]; field_simp; ring
    rw [e]
    apply term_bound _ _ _ _ _ (by linarith) (by positivity) _ (by positivity)
    · apply div_le_div_of_nonneg_right _ hDr.le
      have h0 : 0 ≤ Dr1 * W ^ 2 := by positivity
      nlinarith
    · calc 96 * (r : ℝ) ^ 2 * Real.exp (3 * r) ≤ Real.exp 5 * Real.exp (2 * r) * Real.exp (3 * r) := by
            gcongr; exact hE.1
        _ = Real.exp (5 + 5 * r) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (6 * (3 * r - 1)) := Real.exp_le_exp.2 (by linarith)
  -- term 2 (the delta term)
  have t2 : (8 * (12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3) * δ / ((l : ℝ) ^ r * Dr)) ^
      (2 * (r : ℝ) - 2)⁻¹ ≤ Real.exp 9 * (δ * W ^ 2 / (Dr * lam ^ r)) ^ (2 * (r : ℝ) - 2)⁻¹ := by
    have hlr : lam ^ r ≤ 2 ^ r * (l : ℝ) ^ r := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hl2 r
    have e : 8 * (12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3) * δ / ((l : ℝ) ^ r * Dr) =
        (96 * (r : ℝ) ^ 2 * Real.exp (3 * r) * 2 ^ r) * (δ * W ^ 2 / (Dr * (2 ^ r * (l : ℝ) ^ r))) := by
      rw [hexp3]; field_simp; norm_num
    rw [e]
    apply term_bound _ _ _ _ _ (by linarith) (by positivity) _ (by positivity)
    · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hlr hDr.le
    · calc 96 * (r : ℝ) ^ 2 * Real.exp (3 * r) * 2 ^ r ≤
            Real.exp 5 * Real.exp (2 * r) * Real.exp (3 * r) * Real.exp r := by
            gcongr; exact hE.1
        _ = Real.exp (5 + 6 * r) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (9 * (2 * r - 2)) := Real.exp_le_exp.2 (by linarith)
  have h69 : Real.exp 6 ≤ Real.exp 9 := Real.exp_le_exp.2 (by norm_num)
  have p1 : 0 ≤ (Dr * lam ^ r * W ^ 2) ^ (3 * (r : ℝ) - 2)⁻¹ := by positivity
  have p3 : 0 ≤ (Dr1 * lam * W ^ 2 / Dr) ^ (3 * (r : ℝ) - 1)⁻¹ := by positivity
  unfold konT
  nlinarith

set_option maxHeartbeats 800000 in
theorem konyagin : KonyaginThm := by
  refine ⟨4 * Real.exp 9, by positivity, ?_⟩
  intro r hr N W δ lam Dr Dr1 hN hW hδ hlam hDr hDr1 f hf hder S hS
  have hr0 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hE9 : 1 ≤ Real.exp 9 := Real.one_le_exp (by norm_num)
  obtain ⟨l, hl⟩ : ∃ l : ℕ, l = ⌊lam⌋₊ := ⟨_, rfl⟩
  have hl1 : 1 ≤ l := by rw [hl]; exact Nat.le_floor (by exact_mod_cast hlam)
  have hl0 : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hll : (l : ℝ) ≤ lam := by rw [hl]; exact Nat.floor_le (by linarith)
  have hl2 : lam ≤ 2 * l := by
    have := Nat.lt_floor_add_one lam
    rw [← hl] at this
    linarith
  have hS0 : ∀ u ∈ S, 0 ≤ u ∧ (u : ℝ) ≤ N := fun u hu => ⟨(hS u hu).1, (hS u hu).2.1⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = 12 * (r : ℝ) ^ 2 * W ^ 2 * Real.exp r ^ 3 := ⟨_, rfl⟩
  have hY1 : 1 ≤ Y := hY ▸ Y_ge_one r hr W hW
  have hDl0 : 0 < (l : ℝ) ^ r * Dr := by positivity
  obtain ⟨t1, ht1⟩ : ∃ t, t = (4 * Y * ((l : ℝ) ^ r * Dr)) ^ (3 * (r : ℝ) - 2)⁻¹ := ⟨_, rfl⟩
  obtain ⟨t3, ht3⟩ : ∃ t, t = (8 * Y * ((l : ℝ) ^ (r + 1) * Dr1) / ((l : ℝ) ^ r * Dr)) ^
    (3 * (r : ℝ) - 1)⁻¹ := ⟨_, rfl⟩
  obtain ⟨t2, ht2⟩ : ∃ t, t = (8 * Y * δ / ((l : ℝ) ^ r * Dr)) ^ (2 * (r : ℝ) - 2)⁻¹ := ⟨_, rfl⟩
  have hkon : t1 + t3 + t2 ≤ Real.exp 9 * konT r W δ lam Dr Dr1 := by
    rw [ht1, ht2, ht3, hY]; exact t_le_konT r hr W δ lam Dr Dr1 hW hδ hlam hDr hDr1 l hl1 hll hl2
  have ht1p : 0 < t1 := by rw [ht1]; positivity
  have ht2p : 0 < t2 := by rw [ht2]; positivity
  have ht3p : 0 < t3 := by rw [ht3]; positivity
  obtain ⟨t, ht⟩ : ∃ t, t = t1 + t3 + t2 := ⟨_, rfl⟩
  have htp : 0 < t := by rw [ht]; positivity
  have hkonT0 : 0 ≤ konT r W δ lam Dr Dr1 := by unfold konT; positivity
  by_cases ht1' : 1 ≤ t
  · -- trivial case
    have hcard := card_le_N S N hN.le hS0
    have hk : 1 ≤ Real.exp 9 * konT r W δ lam Dr Dr1 := by linarith
    have h1 : N ≤ 4 * Real.exp 9 * N * konT r W δ lam Dr Dr1 := by nlinarith
    have h2 : 1 ≤ 4 * Real.exp 9 * r * lam := by
      have : (1 : ℝ) ≤ r * lam := by nlinarith
      nlinarith
    linarith
  · push_neg at ht1'
    -- block length
    obtain ⟨L, hL⟩ : ∃ L : ℕ, L = ⌊(r : ℝ) / t⌋₊ := ⟨_, rfl⟩
    have hrt : (r : ℝ) ≤ r / t := by rw [le_div_iff₀ htp]; nlinarith
    have hLr : r ≤ L := by rw [hL]; exact Nat.le_floor hrt
    have hLle : (L : ℝ) ≤ r / t := by rw [hL]; exact Nat.floor_le (by positivity)
    have hLge : (r : ℝ) / t / 2 ≤ L := by
      have := Nat.lt_floor_add_one ((r : ℝ) / t)
      rw [← hL] at this
      have : (1 : ℝ) ≤ r / t := le_trans (by linarith) hrt
      linarith
    have hL0 : (0 : ℝ) < L := by
      have : (r : ℝ) ≤ L := by exact_mod_cast hLr
      linarith
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = L / r := ⟨_, rfl⟩
    have hX1 : 1 ≤ X := by
      rw [hX, le_div_iff₀ (by positivity)]; simpa using (show (r : ℝ) ≤ L by exact_mod_cast hLr)
    have hXt : X * t ≤ 1 := by
      rw [hX]
      have : (L : ℝ) * t ≤ r := by rwa [le_div_iff₀ htp] at hLle
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]; exact this
    have hLX : (L : ℝ) ≤ r * X := by rw [hX]; field_simp; exact le_rfl
    have hX0 : 0 ≤ X := by linarith
    -- the three conditions
    have hA : Y * ((l : ℝ) ^ r * Dr) * X ^ (3 * r - 2) ≤ 1 / 4 := by
      have := pow_le_of_le_rpow (3 * r - 2) (by omega) (3 * (r : ℝ) - 2)
        (by rw [Nat.cast_sub (by omega)]; push_cast; ring) (4 * Y * ((l : ℝ) ^ r * Dr)) X
        (by positivity) hX0 (by rw [← ht1]; exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hX0) hXt)
      linarith
    have hB : Y * ((l : ℝ) ^ (r + 1) * Dr1) * X ^ (3 * r - 1) ≤ (l : ℝ) ^ r * Dr / 8 := by
      have := pow_le_of_le_rpow (3 * r - 1) (by omega) (3 * (r : ℝ) - 1)
        (by rw [Nat.cast_sub (by omega)]; push_cast; ring)
        (8 * Y * ((l : ℝ) ^ (r + 1) * Dr1) / ((l : ℝ) ^ r * Dr)) X
        (by positivity) hX0 (by rw [← ht3]; exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hX0) hXt)
      rw [div_mul_eq_mul_div, div_le_one hDl0] at this
      linarith
    have hC : Y * δ * X ^ (2 * r - 2) ≤ (l : ℝ) ^ r * Dr / 8 := by
      have := pow_le_of_le_rpow (2 * r - 2) (by omega) (2 * (r : ℝ) - 2)
        (by rw [Nat.cast_sub (by omega)]; push_cast; ring)
        (8 * Y * δ / ((l : ℝ) ^ r * Dr)) X (by positivity) hX0 (by rw [← ht2]; exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hX0) hXt)
      rw [div_mul_eq_mul_div, div_le_one hDl0] at this
      linarith
    rw [hY] at hA hB hC
    have hcount := block_count S N hN.le hS0 l L (2 * r - 1) (by omega) (by exact_mod_cast hL0)
      (fun c hc => block_le r hr f N Dr Dr1 W δ X hf hder hDr hW hX1 l hl1 L hLX hA hB hC S hS c hc)
    have hB' : ((2 * r - 1 : ℕ) : ℝ) ≤ 2 * r := by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    have hNL : N / L ≤ 2 * t * N / r := by
      rw [div_le_div_iff₀ hL0 (by positivity)]
      have : (r : ℝ) ≤ 2 * t * L := by
        have := hLge
        rw [div_div, div_le_iff₀ (by positivity)] at this
        linarith
      nlinarith
    have hfin : (S.card : ℝ) ≤ 4 * t * N + 2 * r * lam := by
      calc (S.card : ℝ) ≤ ((2 * r - 1 : ℕ) : ℝ) * (N / L + l) := hcount
        _ ≤ 2 * r * (N / L + l) := mul_le_mul_of_nonneg_right hB' (by positivity)
        _ ≤ 2 * r * (2 * t * N / r + lam) := by gcongr
        _ = 4 * t * N + 2 * r * lam := by field_simp; ring
    have hk : t ≤ Real.exp 9 * konT r W δ lam Dr Dr1 := by rw [ht]; exact hkon
    have h1 : 4 * t * N ≤ 4 * Real.exp 9 * N * konT r W δ lam Dr Dr1 := by
      have := mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ 4 * N)
      linarith
    have h2 : 2 * r * lam ≤ 4 * Real.exp 9 * r * lam := by
      have : (0 : ℝ) ≤ r * lam := by positivity
      have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ 4 * Real.exp 9) this
      linarith
    linarith

end OMA.E1095


/-! Erdős 1095 `lower_solved`, H3 in the elementary range `k^{1.03} ≤ n ≤ k^{1.9}`.

For a fixed `w`, the numerator is forced to be `v = ⌊nw/u⌋ + 1`. There are at most
`n w N / k² + 2` such values. Each fiber has diameter at most `N (k+N)/n`, which gives
`|U| ≤ Σ_w (2kN/n + 1)(nwN/k² + 2) = o(k^{3/4})`
(van Doorn–Tang, arXiv:2606.19863, §3). -/

open Filter Real Finset

namespace OMA.E1095

end OMA.E1095


/-! Erdős 1095 `lower_solved`: `KonyaginThm → H3` on the whole range `k^{1.9} ≤ n < exp(c log² k)`.

Parameters: `t = k^{1/40}`, `N = t^{30}`, `W = t` and `δ = t^{-10}`.
`r` is the least `r ≥ 2` with `n r! ≤ k^r t^{35}`, and `λ^r = k^r t^{35}/(n r!)`, so `D_r λ^r = t^{-5}`
and `λ^r ≤ k`. All three Konyagin terms are then at most `(t^{-3})^{1/(2R)}`, with `R ≈ 2c log k`. -/

open Filter Real Finset

namespace OMA.E1095

theorem abs_iter_deriv_recip (n K : ℝ) (hn : 0 ≤ n) (j : ℕ) (x : ℝ) (hx : 0 < x + K) :
    |deriv^[j] (fun y : ℝ => n * (y + K)⁻¹) x| = n * j.factorial / (x + K) ^ (j + 1) := by
  rw [iter_deriv_recip]
  have : (x + K) ^ (-1 - (j : ℤ)) = ((x + K) ^ (j + 1))⁻¹ := by
    rw [show (-1 - (j : ℤ)) = -((j + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  rw [this, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg hn, Nat.abs_cast, abs_inv, abs_of_pos (pow_pos hx _)]
  ring

theorem lin_le_exp (a b m : ℝ) (hm : 0 < m) : ∃ M : ℝ, ∀ L ≥ M, a * L + b ≤ exp (L / m) := by
  refine ⟨max 1 (2 * m ^ 2 * (|a| + |b|)), fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hL2 : 2 * m ^ 2 * (|a| + |b|) ≤ L := le_trans (le_max_right _ _) hL
  have hq := quadratic_le_exp_of_nonneg (x := L / m) (by positivity)
  have h1 : (L / m) ^ 2 / 2 = L ^ 2 / (2 * m ^ 2) := by field_simp
  have h2 : (|a| + |b|) * L ≤ L ^ 2 / (2 * m ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hL2 (by linarith : (0 : ℝ) ≤ L)]
  have h3 : a * L + b ≤ (|a| + |b|) * L := by
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self a) (by linarith : (0 : ℝ) ≤ L),
      mul_le_mul_of_nonneg_left hL1 (abs_nonneg b), le_abs_self b]
  have : 0 ≤ 1 + L / m := by positivity
  linarith

theorem konT_le (r R : ℕ) (hr : 2 ≤ r) (hrR : r ≤ R) (t lam Dr Dr1 : ℝ) (ht : 1 < t)
    (hDr : 0 < Dr) (hDr1 : 0 < Dr1) (hlam : 1 ≤ lam) (h1 : Dr * lam ^ r = 1 / t ^ 5)
    (h3 : Dr1 * lam * t ^ 2 / Dr ≤ 1 / t ^ 3) :
    konT r t (1 / t ^ 10) lam Dr Dr1 ≤ 3 * (1 / t ^ 3) ^ ((3 * (R : ℝ))⁻¹) := by
  have ht0 : 0 < t := by linarith
  have hy0 : (0 : ℝ) < 1 / t ^ 3 := by positivity
  have hy1 : 1 / t ^ 3 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ ht.le
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hrR' : (r : ℝ) ≤ R := by exact_mod_cast hrR
  have key : ∀ e : ℝ, (3 * (R : ℝ))⁻¹ ≤ e → (1 / t ^ 3) ^ e ≤ (1 / t ^ 3) ^ ((3 * (R : ℝ))⁻¹) :=
    fun e he => rpow_le_rpow_of_exponent_ge hy0 hy1 he
  have e1 : Dr * lam ^ r * t ^ 2 = 1 / t ^ 3 := by rw [h1]; field_simp
  have e2 : 1 / t ^ 10 * t ^ 2 / (Dr * lam ^ r) = 1 / t ^ 3 := by rw [h1]; field_simp
  unfold konT
  rw [e1, e2]
  have k1 := key ((3 * (r : ℝ) - 2)⁻¹) (by apply inv_anti₀ (by linarith); linarith)
  have k2 := key ((2 * (r : ℝ) - 2)⁻¹) (by apply inv_anti₀ (by linarith); linarith)
  have k3 : (Dr1 * lam * t ^ 2 / Dr) ^ ((3 * (r : ℝ) - 1)⁻¹) ≤ (1 / t ^ 3) ^ ((3 * (R : ℝ))⁻¹) :=
    (rpow_le_rpow (by positivity) h3 (inv_nonneg.2 (by linarith))).trans
      (key _ (by apply inv_anti₀ (by linarith); linarith))
  linarith

theorem exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2)]

/-- The shifted point set and its goodness. -/
theorem kon_points (k n : ℕ) (t : ℝ) (ht1 : 1 < t) (hKt : (k : ℝ) = t ^ 40) (U : Finset ℕ)
    (hU : ∀ u ∈ U, k < u ∧ (u : ℝ) ≤ k + t ^ 30 ∧ ∃ v w : ℕ, 2 ≤ w ∧ (w : ℝ) ≤ t ∧
      n * w < v * u ∧ v * u ≤ n * w + w * (u - k)) :
    ∃ S : Finset ℤ, S.card = U.card ∧ ∀ s ∈ S, 0 ≤ s ∧ (s : ℝ) ≤ t ^ 30 ∧
      ∃ (v : ℤ) (w : ℕ), 0 < w ∧ (w : ℝ) ≤ t ∧
        |(fun y : ℝ => (n : ℝ) * (y + k)⁻¹) s - (v : ℝ) / w| < 1 / t ^ 10 := by
  have ht0 : 0 < t := by linarith
  refine ⟨U.image (fun u : ℕ => (u : ℤ) - k),
    card_image_of_injective _ (fun a b h => by simpa using h), ?_⟩
  intro s hs
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hs
  obtain ⟨h1u, h2u, v, w, hw2, hwW, hv1, hv2⟩ := hU u hu
  have hku : (k : ℝ) < u := by exact_mod_cast h1u
  refine ⟨by omega, ?_, v, w, by omega, hwW, ?_⟩
  · push_cast; linarith
  · simp only
    push_cast
    have hu0 : (0 : ℝ) < u := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      linarith
    have hw0 : (0 : ℝ) < w := by
      have : (2 : ℝ) ≤ w := by exact_mod_cast hw2
      linarith
    have e : ((u : ℝ) - k + k)⁻¹ = 1 / u := by rw [sub_add_cancel, one_div]
    rw [e]
    have hv1' : (n : ℝ) * w < v * u := by exact_mod_cast hv1
    have hv2' : (v : ℝ) * u ≤ n * w + w * (u - k) := by
      have := (Nat.cast_le (α := ℝ)).2 hv2
      push_cast [Nat.cast_sub h1u.le] at this; exact this
    have e2 : (n : ℝ) * (1 / u) - v / w = -((v * u - n * w) / (u * w)) := by
      field_simp; ring
    rw [e2, abs_neg, abs_of_pos (div_pos (by linarith) (by positivity)),
      div_lt_iff₀ (by positivity)]
    have hk10 : (k : ℝ) / t ^ 10 = t ^ 30 := by rw [hKt]; field_simp
    have hlt : (u : ℝ) - k < u / t ^ 10 := by
      have := div_lt_div_of_pos_right hku (by positivity : (0 : ℝ) < t ^ 10)
      linarith
    calc (v : ℝ) * u - n * w ≤ w * (u - k) := by linarith
      _ < w * (u / t ^ 10) := mul_lt_mul_of_pos_left hlt hw0
      _ = 1 / t ^ 10 * (u * w) := by ring

/-- Smoothness and derivative bounds of `y ↦ n/(y+k)` on `[0, t^{30}]`. -/
theorem kon_deriv (k n r : ℕ) (t : ℝ) (ht1 : 1 < t) (hKt : (k : ℝ) = t ^ 40) (hn : (0 : ℝ) < n)
    (hr : 2 * ((r : ℝ) + 1) ≤ t ^ 10) :
    ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) (fun y : ℝ => (n : ℝ) * (y + k)⁻¹)
      (Set.Ioo (-1) (t ^ 30 + 1)) ∧
    ∀ x ∈ Set.Icc (0 : ℝ) (t ^ 30),
      (n * r.factorial / (k : ℝ) ^ (r + 1)) / 2 ≤ |deriv^[r] (fun y : ℝ => (n : ℝ) * (y + k)⁻¹) x| ∧
      |deriv^[r] (fun y : ℝ => (n : ℝ) * (y + k)⁻¹) x| ≤ n * r.factorial / (k : ℝ) ^ (r + 1) ∧
      |deriv^[r + 1] (fun y : ℝ => (n : ℝ) * (y + k)⁻¹) x| ≤
        n * (r + 1).factorial / (k : ℝ) ^ (r + 1 + 1) := by
  have ht0 : 0 < t := by linarith
  have hk0 : (0 : ℝ) < k := by rw [hKt]; positivity
  have hxK : ∀ x : ℝ, -1 < x → 0 < x + k := by
    intro x hx
    have : (1 : ℝ) < t ^ 40 := one_lt_pow₀ ht1 (by norm_num)
    rw [hKt]; linarith
  refine ⟨?_, ?_⟩
  · apply contDiffOn_const.mul
    apply ContDiffOn.inv (contDiffOn_id.add contDiffOn_const)
    intro x hx; exact (hxK x hx.1).ne'
  have hk30 : (k : ℝ) * (1 / t ^ 10) = t ^ 30 := by rw [hKt]; field_simp
  intro x hx
  obtain ⟨hx0, hxN⟩ := hx
  have hxk : 0 < x + k := by linarith
  rw [abs_iter_deriv_recip _ _ hn.le _ _ hxk, abs_iter_deriv_recip _ _ hn.le _ _ hxk]
  have hkx : (k : ℝ) ≤ x + k := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [div_div]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have hb : x + k ≤ k * (1 + 1 / t ^ 10) := by rw [mul_add, mul_one, hk30]; linarith
    have hhalf : ((r + 1 : ℕ) : ℝ) * (1 / t ^ 10) ≤ 1 / 2 := by
      push_cast; rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    have ha : (1 + 1 / t ^ 10) ^ (r + 1) ≤ 2 := by
      calc (1 + 1 / t ^ 10) ^ (r + 1) ≤ (Real.exp (1 / t ^ 10)) ^ (r + 1) :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / t ^ 10)]) _
        _ = Real.exp (((r + 1 : ℕ) : ℝ) * (1 / t ^ 10)) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 hhalf
        _ ≤ 2 := exp_half_le_two
    calc (x + k) ^ (r + 1) ≤ (k * (1 + 1 / t ^ 10)) ^ (r + 1) := pow_le_pow_left₀ hxk.le hb _
      _ = (k : ℝ) ^ (r + 1) * (1 + 1 / t ^ 10) ^ (r + 1) := mul_pow _ _ _
      _ ≤ (k : ℝ) ^ (r + 1) * 2 := mul_le_mul_of_nonneg_left ha (by positivity)
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hk0.le hkx _)
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hk0.le hkx _)

/-- Choice of `r` (minimal) and `λ`. -/
theorem kon_choose (k n R : ℕ) (t : ℝ) (ht1 : 1 < t) (hKt : (k : ℝ) = t ^ 40)
    (hn1 : t ^ 76 ≤ n) (hR2 : 2 ≤ R) (hPR : (n : ℝ) * (R.factorial : ℝ) ≤ (k : ℝ) ^ R * t ^ 35) :
    ∃ r : ℕ, ∃ lam : ℝ, 2 ≤ r ∧ r ≤ R ∧ 1 ≤ lam ∧ lam ≤ t ^ 20 ∧
      (n * r.factorial / (k : ℝ) ^ (r + 1)) * lam ^ r = 1 / t ^ 5 := by
  classical
  have ht0 : 0 < t := by linarith
  have hk0 : (0 : ℝ) < k := by rw [hKt]; positivity
  have hex : ∃ r : ℕ, 2 ≤ r ∧ (n : ℝ) * (r.factorial : ℝ) ≤ (k : ℝ) ^ r * t ^ 35 :=
    ⟨R, hR2, hPR⟩
  obtain ⟨r, hrdef⟩ : ∃ r, r = Nat.find hex := ⟨_, rfl⟩
  have hspec := Nat.find_spec hex
  rw [← hrdef] at hspec
  obtain ⟨hr2, hrP⟩ := hspec
  have hrR : r ≤ R := hrdef ▸ Nat.find_min' hex ⟨hR2, hPR⟩
  have hmin : ∀ m < r, ¬ (2 ≤ m ∧ (n : ℝ) * (m.factorial : ℝ) ≤ (k : ℝ) ^ m * t ^ 35) :=
    fun m hm => Nat.find_min hex (hrdef ▸ hm)
  have hnr : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn1
  have hfr : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (k : ℝ) ^ r * t ^ 35 / (n * r.factorial) := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by rw [hB, le_div_iff₀ (by positivity)]; linarith
  have hBK : B ≤ k := by
    rw [hB, div_le_iff₀ (by positivity)]
    by_cases hr3 : r = 2
    · have h75 : (k : ℝ) * t ^ 35 ≤ n * 2 := by
        calc (k : ℝ) * t ^ 35 = t ^ 75 := by rw [hKt]; ring
          _ ≤ t ^ 76 := pow_le_pow_right₀ ht1.le (by norm_num)
          _ ≤ n := hn1
          _ ≤ n * 2 := by linarith
      rw [hr3, Nat.factorial_two]; push_cast
      calc (k : ℝ) ^ 2 * t ^ 35 = (k : ℝ) * ((k : ℝ) * t ^ 35) := by ring
        _ ≤ (k : ℝ) * ((n : ℝ) * 2) := mul_le_mul_of_nonneg_left h75 hk0.le
    · have h2m : 2 ≤ r - 1 := by omega
      have hlt : (k : ℝ) ^ (r - 1) * t ^ 35 < n * ((r - 1).factorial : ℝ) := by
        by_contra h; push_neg at h; exact hmin (r - 1) (by omega) ⟨h2m, h⟩
      have hfle : ((r - 1).factorial : ℝ) ≤ r.factorial := by
        exact_mod_cast Nat.factorial_le (by omega)
      have hkr : (k : ℝ) ^ r = k * (k : ℝ) ^ (r - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      calc (k : ℝ) ^ r * t ^ 35 = k * ((k : ℝ) ^ (r - 1) * t ^ 35) := by rw [hkr]; ring
        _ ≤ k * (n * ((r - 1).factorial : ℝ)) := mul_le_mul_of_nonneg_left hlt.le hk0.le
        _ ≤ k * (n * r.factorial) := by gcongr
  have hr0 : r ≠ 0 := by omega
  refine ⟨r, B ^ ((r : ℝ)⁻¹), hr2, hrR, Real.one_le_rpow hB1 (by positivity), ?_, ?_⟩
  · have hlamr : (B ^ ((r : ℝ)⁻¹)) ^ r = B := Real.rpow_inv_natCast_pow (by linarith) hr0
    have hlam1 : 1 ≤ B ^ ((r : ℝ)⁻¹) := Real.one_le_rpow hB1 (by positivity)
    have h2 : (B ^ ((r : ℝ)⁻¹)) ^ 2 ≤ (t ^ 20) ^ 2 := by
      calc (B ^ ((r : ℝ)⁻¹)) ^ 2 ≤ (B ^ ((r : ℝ)⁻¹)) ^ r := pow_le_pow_right₀ hlam1 hr2
        _ = B := hlamr
        _ ≤ k := hBK
        _ = (t ^ 20) ^ 2 := by rw [hKt]; ring
    by_contra h; push_neg at h
    have := pow_lt_pow_left₀ h (by positivity) (two_ne_zero)
    linarith
  · rw [Real.rpow_inv_natCast_pow (by linarith) hr0, hB, hKt]; field_simp; ring

theorem kon_h3 (k n r : ℕ) (t lam : ℝ) (ht1 : 1 < t) (hKt : (k : ℝ) = t ^ 40) (hn : (0 : ℝ) < n)
    (hlam1 : 1 ≤ lam) (hlamt : lam ≤ t ^ 20) (hr1 : (r : ℝ) + 1 ≤ t ^ 15) :
    (n * (r + 1).factorial / (k : ℝ) ^ (r + 1 + 1)) * lam * t ^ 2 /
      (n * r.factorial / (k : ℝ) ^ (r + 1)) ≤ 1 / t ^ 3 := by
  have ht0 : 0 < t := by linarith
  have hfr : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have e : (n * (r + 1).factorial / (k : ℝ) ^ (r + 1 + 1)) * lam * t ^ 2 /
      (n * r.factorial / (k : ℝ) ^ (r + 1)) = (r + 1) * lam * t ^ 2 / t ^ 40 := by
    rw [Nat.factorial_succ, hKt]; push_cast; field_simp; ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  calc ((r : ℝ) + 1) * lam * t ^ 2 * t ^ 3 ≤ t ^ 15 * t ^ 20 * t ^ 2 * t ^ 3 := by gcongr
    _ = 1 * t ^ 40 := by ring

theorem kon_PR (k n R : ℕ) (A t : ℝ) (hk0 : (0 : ℝ) < k) (ht1 : 1 < t)
    (hRe : (R : ℝ) ≤ Real.exp (Real.log k / 2)) (hRlo : A * Real.log k + 2 ≤ R)
    (hL1 : 1 ≤ Real.log k) (hn2 : (n : ℝ) < Real.exp (A / 2 * Real.log k ^ 2)) :
    (n : ℝ) * (R.factorial : ℝ) ≤ (k : ℝ) ^ R * t ^ 35 := by
  have hfac : (R.factorial : ℝ) ≤ Real.exp (R * (Real.log k / 2)) := by
    rw [Real.exp_nat_mul]
    calc (R.factorial : ℝ) ≤ (R : ℝ) ^ R := by exact_mod_cast Nat.factorial_le_pow R
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) hRe R
  have hKR : (k : ℝ) ^ R = Real.exp (R * Real.log k) := by
    rw [Real.exp_nat_mul, Real.exp_log hk0]
  have hcL : A / 2 * Real.log k ^ 2 ≤ R * (Real.log k / 2) := by
    have := mul_le_mul_of_nonneg_right hRlo (by linarith : (0 : ℝ) ≤ Real.log k)
    nlinarith
  calc (n : ℝ) * R.factorial
      ≤ Real.exp (A / 2 * Real.log k ^ 2) * Real.exp (R * (Real.log k / 2)) :=
        mul_le_mul hn2.le hfac (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (A / 2 * Real.log k ^ 2 + R * (Real.log k / 2)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (R * Real.log k) := Real.exp_le_exp.2 (by linarith)
    _ = (k : ℝ) ^ R := hKR.symm
    _ ≤ (k : ℝ) ^ R * t ^ 35 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht1.le)

theorem kon_eps (L Λ A ε t : ℝ) (R : ℕ) (hpow3 : t ^ 3 = Real.exp (3 * (L / 40))) (hε0 : 0 < ε)
    (hΛε : Real.log (1 / ε) ≤ Λ) (hΛ1 : 1 ≤ Λ) (hAΛ : A * Λ = 3 / 160)
    (hRhi : (R : ℝ) < A * L + 3) (hLΛ : 480 * Λ ≤ L) (hR2 : 2 ≤ R) :
    (1 / t ^ 3) ^ ((3 * (R : ℝ))⁻¹) ≤ ε := by
  have hRpos : (0 : ℝ) < R := by
    have : (2 : ℝ) ≤ R := by exact_mod_cast hR2
    linarith
  have key : Λ ≤ 3 * (L / 40) * (3 * (R : ℝ))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have hΛ0 : 0 < Λ := by linarith
    have h := mul_lt_mul_of_pos_left hRhi hΛ0
    have e : Λ * (A * L + 3) = 3 / 160 * L + 3 * Λ := by
      rw [mul_add, ← mul_assoc, mul_comm Λ A, hAΛ]; ring
    linarith
  rw [hpow3, one_div, ← Real.exp_neg, ← Real.exp_mul]
  calc _ ≤ Real.exp (Real.log ε) := Real.exp_le_exp.2 ?_
    _ = ε := Real.exp_log hε0
  have hlε : Real.log ε = -Real.log (1 / ε) := by rw [one_div, Real.log_inv, neg_neg]
  rw [hlε]
  have : -(3 * (L / 40)) * (3 * (R : ℝ))⁻¹ = -(3 * (L / 40) * (3 * (R : ℝ))⁻¹) := by ring
  rw [this]
  linarith

/-- Konyagin's theorem gives H3 on `k^{1.9} ≤ n < exp(c log² k)`. -/
theorem H3kon (hKon : KonyaginThm) : ∀ d : ℝ, 0 < d → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, (k : ℝ) ^ (19 / 10 : ℝ) ≤ n →
      (n : ℝ) < Real.exp (c * Real.log k ^ 2) →
      ∀ U : Finset ℕ, (∀ u ∈ U, k < u ∧ (u : ℝ) ≤ k + (k : ℝ) ^ (3 / 4 : ℝ) ∧
        ∃ v w : ℕ, 2 ≤ w ∧ (w : ℝ) ≤ (k : ℝ) ^ (1 / 40 : ℝ) ∧
          n * w < v * u ∧ v * u ≤ n * w + w * (u - k)) →
        (U.card : ℝ) < d * (k : ℝ) ^ (3 / 4 : ℝ) := by
  obtain ⟨C, hC, hK⟩ := hKon
  intro d hd
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = d / (6 * C) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = max 1 (Real.log (1 / ε)) := ⟨_, rfl⟩
  have hΛ1 : 1 ≤ Λ := hΛ ▸ le_max_left _ _
  have hΛε : Real.log (1 / ε) ≤ Λ := hΛ ▸ le_max_right _ _
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 3 / (160 * Λ) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  have hAΛ : A * Λ = 3 / 160 := by rw [hA]; field_simp
  refine ⟨A / 2, by positivity, ?_⟩
  obtain ⟨M2, hM2⟩ := lin_le_exp A 3 2 (by norm_num)
  obtain ⟨M3, hM3⟩ := lin_le_exp (2 * A) 8 4 (by norm_num)
  obtain ⟨M4, hM4⟩ := lin_le_exp (2 * C * A / d) (6 * C / d + 1) 4 (by norm_num)
  have hlog : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (max (max M2 M3) (max M4 (max (480 * Λ) 1)))]
    with k hkL
  intro n hn1 hn2 U hU
  have hL2 : M2 ≤ Real.log k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hkL
  have hL3 : M3 ≤ Real.log k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hkL
  have hL4 : M4 ≤ Real.log k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hkL
  have hLΛ : 480 * Λ ≤ Real.log k :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hkL
  have hL1 : 1 ≤ Real.log k :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hkL
  have hk0 : (0 : ℝ) < k := by
    rcases (Nat.cast_nonneg (α := ℝ) k).lt_or_eq with h | h
    · exact h
    · rw [← h, Real.log_zero] at hL1; norm_num at hL1
  obtain ⟨t, ht⟩ : ∃ t, t = Real.exp (Real.log k / 40) := ⟨_, rfl⟩
  have hpowt : ∀ m : ℕ, t ^ m = Real.exp ((m : ℝ) * (Real.log k / 40)) := by
    intro m; rw [ht, ← Real.exp_nat_mul]
  have hKt : (k : ℝ) = t ^ 40 := by
    rw [hpowt, show ((40 : ℕ) : ℝ) * (Real.log k / 40) = Real.log k by push_cast; ring,
      Real.exp_log hk0]
  have hrp : ∀ (y : ℝ) (m : ℕ), Real.log k * y = (m : ℝ) * (Real.log k / 40) →
      (k : ℝ) ^ y = t ^ m := by
    intro y m h; rw [Real.rpow_def_of_pos hk0, h, hpowt]
  have h34 : (k : ℝ) ^ (3 / 4 : ℝ) = t ^ 30 := hrp _ 30 (by push_cast; ring)
  have h140 : (k : ℝ) ^ (1 / 40 : ℝ) = t ^ 1 := hrp _ 1 (by push_cast; ring)
  have h19 : (k : ℝ) ^ (19 / 10 : ℝ) = t ^ 76 := hrp _ 76 (by push_cast; ring)
  have ht10 : t ^ 10 = Real.exp (Real.log k / 4) := by rw [hpowt]; congr 1; push_cast; ring
  have hpow3 : t ^ 3 = Real.exp (3 * (Real.log k / 40)) := by rw [hpowt]; push_cast; ring_nf
  have ht1 : 1 < t := by
    rw [ht]; have := Real.add_one_le_exp (Real.log k / 40); linarith
  have ht0 : 0 < t := by linarith
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ⌈A * Real.log k⌉₊ + 2 := ⟨_, rfl⟩
  have hAL0 : 0 ≤ A * Real.log k := by positivity
  have hRlo : A * Real.log k + 2 ≤ R := by
    rw [hR]; push_cast; linarith [Nat.le_ceil (A * Real.log k)]
  have hRhi : (R : ℝ) < A * Real.log k + 3 := by
    rw [hR]; push_cast; linarith [Nat.ceil_lt_add_one hAL0]
  have hR2 : 2 ≤ R := by rw [hR]; omega
  have h2R1 : 2 * ((R : ℝ) + 1) ≤ t ^ 10 := by rw [ht10]; linarith [hM3 _ hL3]
  have hPR := kon_PR k n R A t hk0 ht1 (by linarith [hM2 _ hL2]) hRlo hL1 hn2
  rw [h19] at hn1
  have hnr : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn1
  obtain ⟨r, lam, hr2, hrR, hlam1, hlamt, h1⟩ := kon_choose k n R t ht1 hKt hn1 hR2 hPR
  have hrR' : (r : ℝ) ≤ R := by exact_mod_cast hrR
  have hr10 : 2 * ((r : ℝ) + 1) ≤ t ^ 10 := by linarith
  have hr1 : (r : ℝ) + 1 ≤ t ^ 15 := by
    have : t ^ 10 ≤ t ^ 15 := pow_le_pow_right₀ ht1.le (by norm_num)
    linarith [pow_pos ht0 10]
  obtain ⟨hcont, hderiv⟩ := kon_deriv k n r t ht1 hKt hnr hr10
  simp only [h34, h140, pow_one] at hU
  obtain ⟨S, hcardS, hSgood⟩ := kon_points k n t ht1 hKt U hU
  have h3 := kon_h3 k n r t lam ht1 hKt hnr hlam1 hlamt hr1
  have hfr : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hmain := hK r hr2 (t ^ 30) t (1 / t ^ 10) lam _ _ (by positivity) ht1.le (by positivity)
    hlam1 (by positivity) (by positivity) (fun y : ℝ => (n : ℝ) * (y + k)⁻¹) hcont hderiv S hSgood
  have hkT := konT_le r R hr2 hrR t lam _ _ ht1 (by positivity) (by positivity) hlam1 h1 h3
  have hY := kon_eps (Real.log k) Λ A ε t R hpow3 hε0 hΛε hΛ1 hAΛ hRhi hLΛ hR2
  have hCR : C * r * lam < d / 2 * t ^ 30 := by
    have h4 := hM4 _ hL4
    rw [← ht10] at h4
    have hCR' : C * R < d / 2 * t ^ 10 := by
      have e : d / 2 * ((2 * C * A / d) * Real.log k + (6 * C / d + 1)) =
          C * (A * Real.log k + 3) + d / 2 := by field_simp; ring
      have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ d / 2)
      have := mul_lt_mul_of_pos_left hRhi hC
      linarith
    calc C * r * lam ≤ C * R * t ^ 20 := by gcongr
      _ < d / 2 * t ^ 10 * t ^ 20 := mul_lt_mul_of_pos_right hCR' (by positivity)
      _ = d / 2 * t ^ 30 := by ring
  rw [h34]
  calc (U.card : ℝ) = S.card := by rw [hcardS]
    _ ≤ C * t ^ 30 * konT r t (1 / t ^ 10) lam _ _ + C * r * lam := hmain
    _ ≤ C * t ^ 30 * (3 * ε) + C * r * lam := by gcongr; linarith [hkT, hY]
    _ < C * t ^ 30 * (3 * ε) + d / 2 * t ^ 30 := by linarith
    _ = d * t ^ 30 := by rw [hε]; field_simp; ring

end OMA.E1095


/-! Erdős 1095 `lower_solved`: H3 assembly.

* `H3_of_kon : KonyaginThm → H3stmt`, where `H3stmt` is the reduction's `H3` verbatim.
* `H3mid_of_kon : KonyaginThm → H3mid`. This covers `k^{1.03} ≤ n < k³`: the elementary count
  `H3elem` handles `n ≤ k^{1.9}` and Konyagin handles the rest.
* `H3low_of_H3mid : H3mid → ∀ c > 0, H3low c`, with `H3low` as in `h1/H1Split.lean`. -/

open Filter Real

namespace OMA.E1095

theorem rpow19_le_pow3 (k : ℕ) (hk : 1 ≤ k) : (k : ℝ) ^ (19 / 10 : ℝ) ≤ (k : ℝ) ^ 3 := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk) (by norm_num)

theorem H3_of_kon (hK : KonyaginThm) : H3stmt := by
  intro d hd
  obtain ⟨c, hc, hev⟩ := H3kon hK d hd
  refine ⟨c, hc, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with k hk hk1
  intro n hn3 hn2 U hU
  refine hk n ?_ hn2 U hU
  exact (rpow19_le_pow3 k hk1).trans (by exact_mod_cast hn3)

end OMA.E1095


/-! Erdős 1095 `lower_solved`, hypothesis H3, proved unconditionally from `konyagin`. -/

namespace OMA.E1095

theorem H3_proved : H3stmt := H3_of_kon konyagin

end OMA.E1095


theorem OMA.solution : OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1.H3 := OMA.E1095.H3_proved
