import OMAStatements.S_mo_506724
import Mathlib

-- Problem: mo-506724
-- Credit: @apullin
-- The two level-five rational maps are from R. S. Maier,
-- On rationally parametrized modular equations, Trans. Amer. Math. Soc. 361 (2009).
-- https://doi.org/10.1090/S0002-9947-07-04128-1
--
-- A common differential equation gives a Wronskian whose square, times S,
-- would have fractional Euler degree. Laurent coefficients rule this out.
-- The level-five specialization then vanishes, and a second pullback
-- identifies it with the value in the question.

open scoped BigOperators
open OMA.S_mo_506724

namespace OMA.Mo506724
noncomputable section

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

lemma poch_succ (x : ℚ_[5]) (n : ℕ) :
    pochhammer5 x (n + 1) = pochhammer5 x n * (x + n) :=
  Finset.prod_range_succ _ _

lemma poch_succ_left (x : ℚ_[5]) (n : ℕ) :
    pochhammer5 x (n + 1) = x * pochhammer5 (x + 1) n := by
  unfold pochhammer5
  rw [Finset.prod_range_succ', mul_comm]
  simp [Nat.cast_add, add_left_comm, add_comm]

lemma poch_norm_le (x : ℚ_[5]) (hx : ‖x‖ ≤ 1) (n : ℕ) :
    ‖pochhammer5 x n‖ ≤ ‖(n.factorial : ℚ_[5])‖ := by
  let z : ℤ_[5] := ⟨x, hx⟩
  have he : ∀ k : ℕ, ((Polynomial.eval z (ascPochhammer ℤ_[5] k) : ℤ_[5]) : ℚ_[5]) =
      pochhammer5 x k := by
    intro k
    induction k with
    | zero => simp [pochhammer5]
    | succ k ih =>
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, PadicInt.coe_mul, ih,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast,
        PadicInt.coe_add, PadicInt.coe_natCast, poch_succ]
  have h := PadicInt.norm_ascPochhammer_le n z
  change ‖((Polynomial.eval z (ascPochhammer ℤ_[5] n) : ℤ_[5]) : ℚ_[5])‖ ≤
    ‖((n.factorial : ℤ_[5]) : ℚ_[5])‖ at h
  simpa only [he, PadicInt.coe_natCast] using h

lemma inv_norm_nat_le (n : ℕ) (hn : n ≠ 0) :
    ‖((n : ℚ_[5])⁻¹)‖ ≤ (n : ℝ) := by
  rw [norm_inv, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hn),
    Padic.valuation_natCast, zpow_neg, inv_inv, zpow_natCast]
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
    ((padicValNat_dvd_iff _ n).2 (Or.inr le_rfl))

lemma poch_ne_zero (a d : ℕ) (ha : a ≠ 0) (hd : d ≠ 0) (n : ℕ) :
    pochhammer5 ((a : ℚ_[5]) / d) n ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have hdz : (d : ℚ_[5]) ≠ 0 := by exact_mod_cast hd
  have he : (a : ℚ_[5]) / d + i = ((a : ℚ_[5]) + i * d) / d := by
    field_simp
  rw [he]
  apply div_ne_zero _ hdz
  exact_mod_cast (show a + i * d ≠ 0 by omega)

lemma factorial_div_poch_le (a d : ℕ) (ha : a ≠ 0) (hd : d.Coprime 5) (n : ℕ) :
    ‖(n.factorial : ℚ_[5]) / pochhammer5 ((a : ℚ_[5]) / d) (n + 1)‖ ≤
      (a : ℝ) + d * n := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    norm_num at hd
  have hdz : (d : ℚ_[5]) ≠ 0 := by exact_mod_cast hd0
  induction n generalizing a with
  | zero =>
    simp only [Nat.factorial_zero, Nat.cast_one, show pochhammer5 ((a : ℚ_[5]) / d) 1 =
      (a : ℚ_[5]) / d by simp [pochhammer5], Nat.cast_zero, mul_zero, add_zero]
    rw [div_div_eq_mul_div, one_mul, div_eq_mul_inv, norm_mul,
      Padic.norm_natCast_eq_one_iff.mpr hd.symm, one_mul]
    exact inv_norm_nat_le a ha
  | succ n ih =>
    let x := (a : ℚ_[5]) / d
    have hx : x + 1 = (↑(a + d) : ℚ_[5]) / d := by
      push_cast
      dsimp [x]
      field_simp
    have hnz := poch_ne_zero a d ha hd0 (n + 1)
    have hxnz : pochhammer5 (x + 1) (n + 1) ≠ 0 := by
      rw [hx]
      exact poch_ne_zero _ _ (by omega) hd0 _
    have hrel : pochhammer5 x (n + 2) =
        (x + (n + 1 : ℕ)) * pochhammer5 x (n + 1) := by
      rw [poch_succ, mul_comm]
    have hrel' : pochhammer5 x (n + 2) = x * pochhammer5 (x + 1) (n + 1) :=
      poch_succ_left x (n + 1)
    have he : (↑(n + 1).factorial : ℚ_[5]) / pochhammer5 x (n + 2) =
        (n.factorial : ℚ_[5]) / pochhammer5 x (n + 1) -
          (n.factorial : ℚ_[5]) / pochhammer5 (x + 1) (n + 1) := by
      have hp : pochhammer5 x (n + 2) ≠ 0 := poch_ne_zero a d ha hd0 _
      symm
      apply (eq_div_iff hp).mpr
      rw [sub_mul]
      have h1 : (n.factorial : ℚ_[5]) / pochhammer5 x (n + 1) *
          pochhammer5 x (n + 2) = (n.factorial : ℚ_[5]) * (x + (n + 1 : ℕ)) := by
        rw [hrel, mul_left_comm, div_mul_cancel₀ _ hnz, mul_comm]
      have h2 : (n.factorial : ℚ_[5]) / pochhammer5 (x + 1) (n + 1) *
          pochhammer5 x (n + 2) = (n.factorial : ℚ_[5]) * x := by
        rw [hrel', mul_left_comm, div_mul_cancel₀ _ hxnz, mul_comm]
      rw [h1, h2, Nat.factorial_succ]
      push_cast
      ring
    change ‖(↑(n + 1).factorial : ℚ_[5]) / pochhammer5 x (n + 2)‖ ≤ _
    rw [he, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact (ih a ha).trans (by push_cast; nlinarith)
    · rw [norm_neg, hx]
      exact (ih (a + d) (by omega)).trans (by push_cast; nlinarith)

def hgCoeff (a b c : ℚ_[5]) (n : ℕ) : ℚ_[5] :=
  pochhammer5 a n * pochhammer5 b n / (pochhammer5 c n * n.factorial)

lemma hgCoeff_zero (a b c : ℚ_[5]) : hgCoeff a b c 0 = 1 := by
  simp [hgCoeff, pochhammer5]

lemma hgCoeff_step (a b c : ℚ_[5]) (hc : ∀ n, pochhammer5 c n ≠ 0)
    (n : ℕ) :
    (n + 1 : ℚ_[5]) * (c + n) * hgCoeff a b c (n + 1) =
      (a + n) * (b + n) * hgCoeff a b c n := by
  have hcn : c + n ≠ 0 := by
    have h := hc (n + 1)
    rw [poch_succ] at h
    exact (mul_ne_zero_iff.mp h).2
  have hn : (n.factorial : ℚ_[5]) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hs : (n + 1 : ℚ_[5]) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp only [hgCoeff, poch_succ a n, poch_succ b n, poch_succ c n,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hc n, hn, hcn, hs]

lemma hgCoeff_bound (a b : ℚ_[5]) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (c d : ℕ) (hc : c ≠ 0) (hd : d.Coprime 5) (n : ℕ) :
    ‖hgCoeff a b ((c : ℚ_[5]) / d) n‖ ≤ (c : ℝ) + d * n := by
  cases n with
  | zero =>
    rw [hgCoeff_zero, norm_one]
    exact_mod_cast (show 1 ≤ c by omega)
  | succ n =>
    have hdn : d ≠ 0 := by rintro rfl; norm_num at hd
    have hp := poch_ne_zero c d hc hdn (n+1)
    have hfn : (n.factorial : ℚ_[5]) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have hf : ((n+1).factorial : ℚ_[5]) ≠ 0 := by exact_mod_cast (n+1).factorial_ne_zero
    have h1 : ‖((n+1).factorial : ℚ_[5])‖ ≤ ‖(n.factorial : ℚ_[5])‖ := by
      rw [Nat.factorial_succ, Nat.cast_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)
    calc
      _ = ‖pochhammer5 a (n+1) / ((n+1).factorial : ℚ_[5])‖ *
          ‖pochhammer5 b (n+1) / ((n+1).factorial : ℚ_[5])‖ *
          ‖((n+1).factorial : ℚ_[5]) / pochhammer5 ((c : ℚ_[5]) / d) (n+1)‖ := by
            rw [← norm_mul, ← norm_mul]
            congr 1
            unfold hgCoeff
            field_simp
      _ ≤ 1 * 1 * ‖((n+1).factorial : ℚ_[5]) / pochhammer5 ((c : ℚ_[5]) / d) (n+1)‖ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (norm_nonneg _) zero_le_one) (norm_nonneg _)
        all_goals
          rw [norm_div, div_le_one (norm_pos_iff.mpr hf)]
          exact poch_norm_le _ (by assumption) _
      _ ≤ ‖(n.factorial : ℚ_[5]) / pochhammer5 ((c : ℚ_[5]) / d) (n+1)‖ := by
        rw [one_mul, one_mul, norm_div, norm_div]
        exact div_le_div_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ _ := (factorial_div_poch_le c d hc hd n).trans (by push_cast; nlinarith)

lemma hg_summable (a b : ℚ_[5]) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (c d : ℕ) (hc : c ≠ 0) (hd : d.Coprime 5)
    (x : ℚ_[5]) (hx : ‖x‖ < 1) :
    Summable (fun n : ℕ ↦ hgCoeff a b ((c : ℚ_[5]) / d) n * x^n) := by
  have hg := summable_geometric_of_lt_one (norm_nonneg x) hx
  have hl := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
    (r := ‖x‖) (by simpa only [Real.norm_of_nonneg (norm_nonneg x)] using hx)
  have he : Summable (fun n : ℕ ↦ ((c : ℝ) + d*n) * ‖x‖^n) := by
    have hl' : Summable (fun n : ℕ ↦ (n : ℝ)*‖x‖^n) := by simpa using hl
    have hsum := (hg.mul_left (c : ℝ)).add (hl'.mul_left (d : ℝ))
    have hfun : (fun n : ℕ ↦ ((c : ℝ) + d*n) * ‖x‖^n) =
        (fun n : ℕ ↦ (c : ℝ) * ‖x‖^n + (d : ℝ) * ((n : ℝ) * ‖x‖^n)) := by
      funext n
      ring
    rw [hfun]
    exact hsum
  apply he.of_norm_bounded
  intro n
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hgCoeff_bound a b ha hb c d hc hd n) (by positivity)

lemma norm_rat_of_coprime (a d : ℕ) (hd : d.Coprime 5) :
    ‖(a : ℚ_[5]) / d‖ ≤ 1 := by
  rw [norm_div, Padic.norm_natCast_eq_one_iff.mpr hd.symm, div_one]
  exact IsUltrametricDist.norm_natCast_le_one _ _

lemma target_converges : Summable term := by
  have harg : ‖(80 / 81 : ℚ_[5])‖ < 1 := by
    rw [norm_div, show ‖(81 : ℚ_[5])‖ = 1 from
      Padic.norm_natCast_eq_one_iff.mpr (by decide : (5 : ℕ).Coprime 81), div_one]
    exact Padic.norm_natCast_lt_one_iff.mpr (by decide : (5 : ℕ) ∣ 80)
  exact hg_summable (1/6) (2/3) (norm_rat_of_coprime 1 6 (by decide))
    (norm_rat_of_coprime 2 3 (by decide)) 5 6 (by decide) (by decide) (80/81) harg

end
end OMA.Mo506724


open scoped BigOperators NNReal LaurentPolynomial
open UniformSpace
open AddMonoidAlgebra

namespace OMA.Mo506724Laur
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev K := ℚ_[5]
abbrev LP := LaurentPolynomial K

def r : ℝ≥0 := ⟨Real.sqrt (1/5), Real.sqrt_nonneg _⟩

lemma r_pos : 0 < r := by
  change 0 < Real.sqrt (1/5)
  positivity

lemma r_ne : r ≠ 0 := ne_of_gt r_pos

lemma r_lt : r < 1 := by
  change Real.sqrt (1/5) < 1
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

def gauss (p : LP) : ℝ≥0 :=
  p.coeff.support.sup (fun i ↦ ‖p.coeff i‖₊ * r ^ i)

lemma weight_le (p : LP) (i : ℤ) : ‖p.coeff i‖₊ * r ^ i ≤ gauss p := by
  classical
  by_cases hi : i ∈ p.coeff.support
  · exact Finset.le_sup (f := fun j ↦ ‖p.coeff j‖₊ * r ^ j) hi
  · simp [Finsupp.notMem_support_iff.mp hi]

lemma gauss_le {p : LP} {c : ℝ≥0} (h : ∀ i, ‖p.coeff i‖₊ * r ^ i ≤ c) :
    gauss p ≤ c := Finset.sup_le fun i _ ↦ h i

lemma ultra_sum {F : Type*} [NormedRing F] [IsUltrametricDist F]
    {ι : Type*} (s : Finset ι) (f : ι → F) {b : ℝ≥0}
    (h : ∀ i ∈ s, ‖f i‖₊ ≤ b) : ‖∑ i ∈ s, f i‖₊ ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have he : ‖f i + ∑ j ∈ s, f j‖₊ ≤ max ‖f i‖₊ ‖∑ j ∈ s, f j‖₊ :=
      IsUltrametricDist.norm_add_le_max _ _
    exact he.trans (max_le (h i (Finset.mem_insert_self _ _)) (ih fun j hj ↦
      h j (Finset.mem_insert_of_mem hj)))

lemma gauss_add (p q : LP) : gauss (p + q) ≤ max (gauss p) (gauss q) := by
  apply gauss_le
  intro i
  rw [coeff_add]
  have he : ‖p.coeff i + q.coeff i‖₊ ≤ max ‖p.coeff i‖₊ ‖q.coeff i‖₊ :=
    IsUltrametricDist.norm_add_le_max _ _
  exact (mul_le_mul_of_nonneg_right he (zero_le)).trans (by
    rw [max_mul_of_nonneg _ _ (zero_le)]
    exact max_le_max (weight_le _ _) (weight_le _ _))

lemma gauss_mul (p q : LP) : gauss (p * q) ≤ gauss p * gauss q := by
  apply gauss_le
  intro i
  rw [coeff_mul_apply_left, Finsupp.sum]
  have hr : 0 < r ^ i := zpow_pos r_pos _
  rw [← le_div_iff₀ hr]
  apply ultra_sum
  intro j _
  rw [le_div_iff₀ hr, nnnorm_mul]
  have he : r ^ i = r ^ j * r ^ (-j + i) := by
    rw [← zpow_add₀ r_ne]
    congr 1
    omega
  rw [he]
  calc
    _ = (‖p.coeff j‖₊ * r ^ j) * (‖q.coeff (-j + i)‖₊ * r ^ (-j+i)) := by ring
    _ ≤ _ := mul_le_mul' (weight_le _ _) (weight_le _ _)

def gaussRingNorm : RingNorm LP where
  toFun p := gauss p
  map_zero' := by simp [gauss]
  add_le' p q := (show (gauss (p + q) : ℝ) ≤ max (gauss p : ℝ) (gauss q : ℝ) from
      gauss_add p q).trans (max_le (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_left (by positivity)))
  neg' p := by simp [gauss]
  mul_le' p q := gauss_mul p q
  eq_zero_of_map_eq_zero' p h := by
    apply LaurentPolynomial.ext
    intro i
    have hw := weight_le p i
    have hg : gauss p = 0 := NNReal.coe_eq_zero.mp h
    rw [hg, nonpos_iff_eq_zero, mul_eq_zero] at hw
    rcases hw with hw | hw
    · simpa using hw
    · exact ((zpow_pos r_pos i).ne' hw).elim

local instance : NormedRing LP := gaussRingNorm.toNormedRing

lemma norm_lp (p : LP) : ‖p‖ = gauss p := rfl

abbrev A := Completion LP

def embed : LP →+* A := Completion.coeRingHom

def C : K →+* A := embed.comp LaurentPolynomial.C

def T (i : ℤ) : A := embed (LaurentPolynomial.T i)

lemma gauss_single (i : ℤ) (a : K) :
    gauss (single i a : LP) = ‖a‖₊ * r ^ i := by
  classical
  by_cases ha : a = 0
  · simp [ha, gauss]
  · simp [gauss, Finsupp.support_single _ ha, -LaurentPolynomial.single_eq_C_mul_T]

lemma norm_C (a : K) : ‖C a‖ = ‖a‖ := by
  change ‖((LaurentPolynomial.C a : LP) : A)‖ = _
  rw [Completion.norm_coe, norm_lp]
  change (gauss (single 0 a) : ℝ) = _
  simp [gauss_single, -LaurentPolynomial.single_eq_C_mul_T]

local instance : NormOneClass A :=
  ⟨(map_one C : C 1 = 1) ▸ (norm_C 1).trans norm_one⟩

lemma norm_T (i : ℤ) : ‖T i‖ = (r : ℝ) ^ i := by
  change ‖((LaurentPolynomial.T i : LP) : A)‖ = _
  rw [Completion.norm_coe, norm_lp]
  change (gauss (single i 1) : ℝ) = _
  simp [gauss_single, -LaurentPolynomial.single_eq_C_mul_T]

lemma norm_add_A (x y : A) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  refine Completion.induction_on₂ x y (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro p q
  simpa only [← Completion.coe_add, Completion.norm_coe, norm_lp, NNReal.coe_max] using
    (show (gauss (p + q) : ℝ) ≤ (max (gauss p) (gauss q) : ℝ) from gauss_add p q)

def dLP : LP →+ LP where
  toFun p := ofCoeff (Finsupp.ofSupportFinite (fun i ↦ (i : K) * p.coeff i)
    (p.coeff.hasFiniteSupport.subset fun i hi ↦
      Function.mem_support.mpr fun h ↦ hi (by simp [h])))
  map_zero' := by ext; simp [Finsupp.ofSupportFinite_coe]
  map_add' p q := by ext; simp [mul_add, Finsupp.ofSupportFinite_coe]

lemma coeff_dLP (p : LP) (i : ℤ) : (dLP p).coeff i = (i : K) * p.coeff i := rfl

lemma dLP_mul (p q : LP) : dLP (p*q) = dLP p * q + p * dLP q := by
  induction p using LaurentPolynomial.induction_on' with
  | add p p' hp hp' => simp [add_mul, hp, hp', add_add_add_comm]
  | C_mul_T i a =>
    induction q using LaurentPolynomial.induction_on' with
    | add q q' hq hq' => simp [mul_add, hq, hq', add_add_add_comm]
    | C_mul_T j b =>
      simp only [← LaurentPolynomial.single_eq_C_mul_T]
      have he (k : ℤ) (v : K) : dLP (single k v) = single k ((k : K) * v) := by
        ext z
        by_cases hz : z = k <;> simp [coeff_dLP, hz, -LaurentPolynomial.single_eq_C_mul_T]
      simp only [single_mul_single, he, Int.cast_add]
      rw [← single_add]
      congr 1
      ring

lemma dLP_bound (p : LP) : ‖dLP p‖ ≤ ‖p‖ := by
  rw [norm_lp, norm_lp, NNReal.coe_le_coe]
  apply gauss_le
  intro i
  rw [coeff_dLP, nnnorm_mul, mul_assoc]
  have h : ‖(i : K)‖₊ ≤ 1 := Padic.norm_int_le_one _
  exact (mul_le_of_le_one_left (zero_le) h).trans (weight_le _ _)

lemma addContinuous {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (f : X →+ Y) {c : ℝ≥0} (h : ∀ x, ‖f x‖ ≤ c * ‖x‖) : Continuous f :=
  (LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [dist_eq_norm, map_sub] using h (x - y) : LipschitzWith c f).continuous

lemma cont_dLP : Continuous dLP := addContinuous dLP (c := 1) (by simpa using dLP_bound)

def D : A →+ A :=
  dLP.completion cont_dLP

lemma D_coe (p : LP) : D (p : A) = (dLP p : A) :=
  AddMonoidHom.completion_coe _ _ _

lemma cont_D : Continuous D := AddMonoidHom.continuous_completion _ _

lemma D_mul (x y : A) : D (x*y) = D x*y + x*D y := by
  refine Completion.induction_on₂ x y
    (isClosed_eq (cont_D.comp continuous_mul)
      (((cont_D.comp continuous_fst).mul continuous_snd).add
        (continuous_fst.mul (cont_D.comp continuous_snd)))) ?_
  intro p q
  rw [← Completion.coe_mul, D_coe, D_coe, D_coe, dLP_mul]
  push_cast
  rfl

lemma D_C (a : K) : D (C a) = 0 := by
  change D ((LaurentPolynomial.C a : LP) : A) = _
  rw [D_coe, ← Completion.coe_zero]
  congr 1
  apply LaurentPolynomial.ext
  intro i
  by_cases hi : i = 0 <;> simp [coeff_dLP, hi]

lemma D_T (i : ℤ) : D (T i) = C (i : K) * T i := by
  change D ((LaurentPolynomial.T i : LP) : A) =
    ((LaurentPolynomial.C (i : K) : LP) : A) * ((LaurentPolynomial.T i : LP) : A)
  rw [D_coe, ← Completion.coe_mul]
  congr 1
  apply LaurentPolynomial.ext
  intro j
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  by_cases hj : j = i
  · subst j; simp [coeff_dLP, LaurentPolynomial.T_apply, -LaurentPolynomial.single_eq_C_mul_T]
  · simp [coeff_dLP, LaurentPolynomial.T_apply, hj, Ne.symm hj, -LaurentPolynomial.single_eq_C_mul_T]

lemma T_add (i j : ℤ) : T (i+j) = T i * T j := by
  unfold T
  rw [LaurentPolynomial.T_add, map_mul]

lemma T_zero : T 0 = 1 := by simp [T]
lemma T_pow (i : ℤ) (n : ℕ) : T i ^ n = T ((n : ℤ) * i) := by simp [T, ← map_pow]

def coeffLP (i : ℤ) : LP →+ K where
  toFun p := p.coeff i
  map_zero' := by simp
  map_add' p q := by simp

lemma C_cont : Continuous C := addContinuous C.toAddMonoidHom (c := 1) (by
  intro a
  simp [norm_C])

lemma coeffLP_cont (i : ℤ) : Continuous (coeffLP i) := by
  apply addContinuous _ (c := (r ^ i)⁻¹)
  intro p
  rw [norm_lp]
  have hi : (0 : ℝ) < (r : ℝ)^i := by exact_mod_cast (zpow_pos r_pos i)
  change ‖p.coeff i‖ ≤ _
  rw [NNReal.coe_inv, NNReal.coe_zpow, inv_mul_eq_div, le_div_iff₀ hi]
  exact_mod_cast weight_le p i

def coeff (i : ℤ) : A →+ K :=
  (coeffLP i).extension (coeffLP_cont i)

lemma coeff_cont (i : ℤ) : Continuous (coeff i) := AddMonoidHom.continuous_extension _ _

lemma coeff_coe (p : LP) (i : ℤ) : coeff i (p : A) = p.coeff i :=
  AddMonoidHom.extension_coe _ _ _

lemma coeff_D (f : A) (i : ℤ) : coeff i (D f) = (i : K) * coeff i f := by
  refine Completion.induction_on f (isClosed_eq ((coeff_cont i).comp cont_D)
    (continuous_const.mul (coeff_cont i))) ?_
  intro p
  simp only [D_coe, coeff_coe, coeff_dLP]

lemma coeff_T_mul (i j : ℤ) (f : A) :
    coeff i (T j * f) = coeff (i-j) f := by
  refine Completion.induction_on f (isClosed_eq ((coeff_cont i).comp (continuous_const.mul
    continuous_id)) (coeff_cont _)) ?_
  intro p
  change coeff i (((LaurentPolynomial.T j : LP) : A) * (p : A)) = _
  rw [← Completion.coe_mul, coeff_coe, coeff_coe, LaurentPolynomial.T, coeff_single_mul_apply,
    one_mul, sub_eq_neg_add]

lemma coeff_C_mul (i : ℤ) (a : K) (f : A) :
    coeff i (C a * f) = a * coeff i f := by
  refine Completion.induction_on f (isClosed_eq ((coeff_cont i).comp (continuous_const.mul
    continuous_id)) (continuous_const.mul (coeff_cont i))) ?_
  intro p
  change coeff i (((LaurentPolynomial.C a : LP) : A) * (p : A)) = _
  rw [← Completion.coe_mul, coeff_coe, coeff_coe]
  exact coeff_single_zero_mul p a i

lemma coeff_C (a : K) (i : ℤ) : coeff i (C a) = if i = 0 then a else 0 := by
  change coeff i ((LaurentPolynomial.C a : LP) : A) = _
  rw [coeff_coe, LaurentPolynomial.C_apply]

lemma coeff_weight_le (f : A) (i : ℤ) : ‖coeff i f‖ * (r : ℝ)^i ≤ ‖f‖ := by
  refine Completion.induction_on f
    (isClosed_le ((continuous_norm.comp (coeff_cont i)).mul continuous_const) continuous_norm) ?_
  intro p
  rw [coeff_coe, Completion.norm_coe, norm_lp]
  exact_mod_cast weight_le p i

lemma eq_zero_of_coeff_zero {f : A} (h : ∀ i, coeff i f = 0) : f = 0 := by
  by_contra hf
  obtain ⟨p, hp⟩ := Completion.denseRange_coe.exists_dist_lt f
    (by positivity : 0 < ‖f‖ / 2)
  have hh : ‖(p : A) - f‖ < ‖f‖ / 2 := by
    rwa [← dist_eq_norm, dist_comm]
  have hpn : ‖(p : A)‖ ≤ ‖(p : A) - f‖ := by
    rw [Completion.norm_coe, norm_lp]
    change (gauss p : ℝ) ≤ (‖(p : A) - f‖₊ : ℝ)
    apply NNReal.coe_le_coe.mpr
    apply gauss_le
    intro i
    have hi := coeff_weight_le ((p : A) - f) i
    rw [map_sub, coeff_coe, h, sub_zero] at hi
    exact_mod_cast hi
  have hf' : ‖f‖ ≤ ‖(p : A)‖ + ‖(p : A) - f‖ := by
    calc
      _ = ‖(p : A) - ((p : A) - f)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := norm_sub_le _ _
  linarith

lemma no_eigen (a : K) (ha : ∀ i : ℤ, (i : K) ≠ a) (f : A) (h : D f = C a * f) : f = 0 := by
  apply eq_zero_of_coeff_zero
  intro i
  have he := congrArg (coeff i) h
  rw [coeff_D, coeff_C_mul, ← sub_eq_zero, ← sub_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (ha i))

section Eval
variable {E : Type*} [NormedField E] [NormedAlgebra K E] [IsUltrametricDist E]

def evLP (x : Eˣ) : LP →+* E := LaurentPolynomial.eval₂ (algebraMap K E) x

lemma evLP_bound (x : Eˣ) (hx : ‖(x : E)‖ = (r : ℝ)) (p : LP) :
    ‖evLP x p‖ ≤ ‖p‖ := by
  have hex : evLP x p = ∑ i ∈ p.coeff.support, evLP x (single i (p.coeff i)) := by
    rw [← map_sum]
    congr 1
    apply LaurentPolynomial.ext
    intro i
    rw [coeff_sum, Finset.sum_apply', Finset.sum_eq_single i]
    · rw [coeff_single, Finsupp.single_eq_same]
    · intro j _ hji
      rw [coeff_single, Finsupp.single_eq_of_ne hji.symm]
    · intro hi
      rw [coeff_single, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hi]
  rw [hex, norm_lp]
  rw [← coe_nnnorm]
  apply NNReal.coe_le_coe.mpr
  apply ultra_sum
  intro i _
  rw [evLP, LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.eval₂_C_mul_T]
  change ‖algebraMap K E (p.coeff i) * ((x^i : Eˣ) : E)‖₊ ≤ gauss p
  have he : ‖algebraMap K E (p.coeff i) * ((x^i : Eˣ) : E)‖ =
      (‖p.coeff i‖ * (r : ℝ)^i) := by
    rw [norm_mul, norm_algebraMap' E, Units.val_zpow_eq_zpow_val, norm_zpow, hx]
  apply NNReal.coe_le_coe.mp
  rw [coe_nnnorm, he]
  exact_mod_cast weight_le p i

lemma evLP_cont (x : Eˣ) (hx : ‖(x : E)‖ = (r : ℝ)) : Continuous (evLP x) :=
  addContinuous (evLP x).toAddMonoidHom (c := 1) (by simpa using evLP_bound x hx)

variable [CompleteSpace E]

def ev (x : Eˣ) (hx : ‖(x : E)‖ = (r : ℝ)) : A →+* E :=
  Completion.extensionHom (evLP x) (evLP_cont x hx)

lemma ev_cont (x : Eˣ) (hx : ‖(x : E)‖ = (r : ℝ)) : Continuous (ev x hx) :=
  Completion.continuous_extension

lemma ev_coe (x : Eˣ) (hx : ‖(x : E)‖ = (r : ℝ)) (p : LP) :
    ev x hx (p : A) = evLP x p := Completion.extensionHom_coe _ _ _

lemma ev_C (x : Eˣ) (hx : ‖(x : E)‖ = (r : ℝ)) (a : K) :
    ev x hx (C a) = algebraMap K E a := by
  change ev x hx ((LaurentPolynomial.C a : LP) : A) = _
  rw [ev_coe, evLP, LaurentPolynomial.eval₂_C]

lemma ev_T (x : Eˣ) (hx : ‖(x : E)‖ = (r : ℝ)) (i : ℤ) :
    ev x hx (T i) = (x : E)^i := by
  change ev x hx ((LaurentPolynomial.T i : LP) : A) = _
  rw [ev_coe, evLP, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val]

end Eval

open OMA.Mo506724

def Bdd (a : ℕ → K) : Prop := ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖a n‖ ≤ M * ((n : ℝ) + 1)

lemma bdd_hg (a b : K) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (c d : ℕ)
    (hc : c ≠ 0) (hd : d.Coprime 5) : Bdd (hgCoeff a b ((c : K)/d)) := by
  refine ⟨(c : ℝ) + d, by positivity, fun n ↦ (hgCoeff_bound a b ha hb c d hc hd n).trans ?_⟩
  nlinarith [show 0 ≤ (c : ℝ) * n by positivity]

lemma bdd_mul {a : ℕ → K} (ha : Bdd a) {m : ℕ → K} (hm : ∀ i, ‖m i‖ ≤ 1) :
    Bdd (fun i ↦ m i * a i) := by
  obtain ⟨M, hM, h⟩ := ha
  refine ⟨M, hM, ?_⟩
  intro n
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hm n)).trans (h n)

lemma bdd_scale {a : ℕ → K} (ha : Bdd a) (c : K) : Bdd (fun n ↦ c * a n) := by
  obtain ⟨M, hM, h⟩ := ha
  refine ⟨‖c‖*M, by positivity, fun n ↦ ?_⟩
  rw [norm_mul, mul_assoc]
  gcongr
  exact h n

lemma bdd_add {a b : ℕ → K} (ha : Bdd a) (hb : Bdd b) :
    Bdd (fun n ↦ a n + b n) := by
  obtain ⟨M, hM, h⟩ := ha
  obtain ⟨N, hN, h'⟩ := hb
  exact ⟨M+N, by positivity, fun n ↦ (norm_add_le _ _).trans (by
    rw [add_mul]; exact add_le_add (h n) (h' n))⟩

lemma bdd_tail {a : ℕ → K} (ha : Bdd a) : Bdd (fun n ↦ a (n+1)) := by
  obtain ⟨M, hM, h⟩ := ha
  refine ⟨2*M, by positivity, fun n ↦ (h (n+1)).trans ?_⟩
  push_cast
  nlinarith [show 0 ≤ M * n by positivity]

def next (a : ℕ → K) (n : ℕ) : K := (n+1 : ℕ) * a (n+1)

lemma bdd_next {a : ℕ → K} (ha : Bdd a) : Bdd (next a) :=
  bdd_mul (bdd_tail ha) (fun _ ↦ IsUltrametricDist.norm_natCast_le_one _ _)

def series (a : ℕ → K) (z : A) : A :=
  ∑' n : ℕ, C (a n) * z^n

lemma summable_linear_geometric {r' : ℝ} (hn : 0 ≤ r') (hr : r' < 1) (M : ℝ) :
    Summable (fun n : ℕ ↦ M * ((n : ℝ)+1) * r'^n) := by
  have h₁ := summable_geometric_of_lt_one hn hr
  have h₂ : Summable (fun n : ℕ ↦ (n : ℝ) * r'^n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
      (r := r') (by simpa only [Real.norm_of_nonneg hn] using hr)
  have he : (fun n : ℕ ↦ M * ((n : ℝ)+1) * r'^n) =
      (fun n : ℕ ↦ M * ((n : ℝ) * r'^n) + M * r'^n) := by
    funext n
    ring
  rw [he]
  exact (h₂.mul_left _).add (h₁.mul_left _)

lemma summable_series {a : ℕ → K} (ha : Bdd a) {z : A} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ C (a n) * z^n) := by
  obtain ⟨M,hM,h⟩ := ha
  apply (summable_linear_geometric (norm_nonneg z) hz M).of_norm_bounded
  intro n
  calc
    _ ≤ ‖C (a n)‖ * ‖z^n‖ := norm_mul_le _ _
    _ ≤ M * ((n : ℝ)+1) * ‖z‖^n :=
      mul_le_mul (by simpa only [norm_C] using h n) (norm_pow_le _ _) (norm_nonneg _)
        (by positivity)

lemma series_add {a b : ℕ → K} (ha : Bdd a) (hb : Bdd b) {z : A} (hz : ‖z‖ < 1) :
    series (fun n ↦ a n + b n) z = series a z + series b z := by
  simp only [series, map_add, add_mul]
  exact (summable_series ha hz).tsum_add (summable_series hb hz)

lemma series_smul {a : ℕ → K} (ha : Bdd a) (c : K) {z : A} (hz : ‖z‖ < 1) :
    series (fun n ↦ c * a n) z = C c * series a z := by
  simp only [series, map_mul, mul_assoc]
  exact (summable_series ha hz).tsum_mul_left _

lemma series_split {a : ℕ → K} (ha : Bdd a) {z : A} (hz : ‖z‖ < 1) :
    series a z = C (a 0) + z * series (fun n ↦ a (n+1)) z := by
  unfold series
  rw [(summable_series ha hz).tsum_eq_zero_add, pow_zero, mul_one, add_right_inj,
    ← (summable_series (bdd_tail ha) hz).tsum_mul_left]
  congr 1
  funext n
  rw [pow_succ]
  ring

lemma D_pow (z : A) (n : ℕ) :
    D (z^n) = (n : A) * z^(n-1) * D z := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, zero_mul]
    exact (map_one C : C 1 = 1) ▸ D_C 1
  | succ n ih =>
    rw [pow_succ, D_mul, ih, Nat.cast_succ]
    cases n with
    | zero => simp
    | succ n =>
      rw [show ((n+1+1 : ℕ) - 1) = n+1 by omega, show (n+1 : ℕ)-1 = n by omega, pow_succ]
      ring

lemma D_series {a : ℕ → K} (ha : Bdd a) {z : A} (hz : ‖z‖ < 1) :
    D (series a z) = D z * series (next a) z := by
  have hs := (summable_series ha hz).hasSum.map D cont_D
  unfold series
  rw [← hs.tsum_eq, hs.summable.tsum_eq_zero_add]
  simp only [Function.comp_apply, pow_zero, mul_one, D_C, zero_add]
  rw [← (summable_series (bdd_next ha) hz).tsum_mul_left]
  congr 1
  funext n
  rw [D_mul, D_C, zero_mul, zero_add, D_pow, next, Nat.add_sub_cancel, map_mul, map_natCast]
  push_cast
  ring

lemma z_mul_next_series {a : ℕ → K} (ha : Bdd a) {z : A} (hz : ‖z‖ < 1) :
    z * series (next a) z = series (fun n ↦ (n : K) * a n) z := by
  rw [series_split (bdd_mul ha (fun n ↦ IsUltrametricDist.norm_natCast_le_one _ n)) hz]
  simp only [Nat.cast_zero, zero_mul, map_zero, zero_add]
  rfl

lemma series_zero (a : ℕ → K) : series a 0 = C (a 0) := by
  unfold series
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

lemma two_z_next_series {a : ℕ → K} (ha : Bdd a) {z : A} (hz : ‖z‖ < 1) :
    z^2 * series (next (next a)) z = series (fun n ↦ (n : K) * ((n : K)-1) * a n) z := by
  let b : ℕ → K := fun n ↦ (n : K) * ((n : K)-1) * a n
  have hb : Bdd b := by
    have h : ∀ n : ℕ, ‖(n : K) * ((n : K)-1)‖ ≤ 1 := by
      intro n
      rw [norm_mul, sub_eq_add_neg]
      have h1 := IsUltrametricDist.norm_natCast_le_one K n
      have h2 : ‖(n : K) + -1‖ ≤ 1 :=
        (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 (by simp))
      exact mul_le_one₀ h1 (norm_nonneg _) h2
    exact bdd_mul ha h
  change _ = series b z
  rw [series_split hb hz]
  have h0 : b 0 = 0 := by simp [b]
  rw [h0, map_zero, zero_add, pow_two, mul_assoc, z_mul_next_series (bdd_next ha) hz]
  congr 2
  funext n
  simp only [b,next,Nat.cast_add,Nat.cast_one]
  ring

lemma hg_ode {u : ℕ → K} (hu : Bdd u) {z : A} (hz : ‖z‖ < 1) (a b c : K)
    (h : ∀ n : ℕ, ((n : K)+c) * next u n = ((n : K)+a)*((n : K)+b)*u n) :
    z*(1-z)*series (next (next u)) z + (C c-C (a+b+1)*z)*series (next u) z -
      C (a*b)*series u z = 0 := by
  have hl : z*series (next (next u)) z + C c*series (next u) z =
      series (fun n ↦ ((n : K)+c)*next u n) z := by
    rw [z_mul_next_series (bdd_next hu) hz, ← series_smul (bdd_next hu) _ hz,
      ← series_add (bdd_mul (bdd_next hu) (fun _ ↦ IsUltrametricDist.norm_natCast_le_one _ _))
        (bdd_scale (bdd_next hu) _) hz]
    congr 1
    funext n
    ring
  have hr : z^2*series (next (next u)) z + C (a+b+1)*(z*series (next u) z) +
      C (a*b)*series u z = series (fun n ↦ ((n : K)+a)*((n : K)+b)*u n) z := by
    rw [two_z_next_series hu hz, z_mul_next_series hu hz,
      ← series_smul (bdd_mul hu (fun _ ↦ IsUltrametricDist.norm_natCast_le_one _ _)) _ hz,
      ← series_smul hu _ hz,
      ← series_add ?_ (bdd_scale (bdd_mul hu (fun _ ↦ IsUltrametricDist.norm_natCast_le_one _ _)) _) hz,
      ← series_add ?_ (bdd_scale hu _) hz]
    · congr 1
      funext n
      ring
    · apply bdd_add _ (bdd_scale (bdd_mul hu (fun _ ↦ IsUltrametricDist.norm_natCast_le_one _ _)) _)
      apply bdd_mul hu
      intro i
      rw [norm_mul, sub_eq_add_neg]
      have hh := IsUltrametricDist.norm_natCast_le_one K i
      exact mul_le_one₀ hh (norm_nonneg _) ((IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le hh (by simp)))
    · apply bdd_mul hu
      intro i
      rw [norm_mul, sub_eq_add_neg]
      have hh := IsUltrametricDist.norm_natCast_le_one K i
      exact mul_le_one₀ hh (norm_nonneg _) ((IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le hh (by simp)))
  have he : series (fun n ↦ ((n : K)+c)*next u n) z =
      series (fun n ↦ ((n : K)+a)*((n : K)+b)*u n) z := by
    congr 1
    funext n
    exact h n
  linear_combination hl - hr + he


def posMap : Polynomial K →+* A × K :=
  (embed.comp Polynomial.toLaurent).prod Polynomial.constantCoeff

def good : Subring (A × K) := posMap.range.topologicalClosure

lemma posMap_mem (p : Polynomial K) : posMap p ∈ good :=
  Subring.le_topologicalClosure _ ⟨p,rfl⟩

lemma good_closed : IsClosed (good : Set (A × K)) := isClosed_closure

lemma good_C (a : K) : (C a, a) ∈ good := by
  simpa [posMap, C] using posMap_mem (Polynomial.C a)

def X : A := T 1

lemma good_X : (X, (0:K)) ∈ good := by
  simpa [posMap, X, T] using posMap_mem (Polynomial.X : Polynomial K)

lemma good_coeff {f : A} {b : K} (h : (f,b) ∈ good) :
    coeff 0 f = b ∧ ∀ i : ℤ, i < 0 → coeff i f = 0 := by
  have hb : ∀ p : Polynomial K,
      coeff 0 (posMap p).1 = (posMap p).2 := by
    intro p
    change coeff 0 (p.toLaurent : A) = _
    rw [coeff_coe, LaurentPolynomial.coeff_toLaurent]
    change (p.toFinsupp.coeff.mapDomain (Nat.castEmbedding : ℕ ↪ ℤ)) ((Nat.castEmbedding : ℕ ↪ ℤ) 0) = _
    rw [Finsupp.mapDomain_apply Nat.castEmbedding.injective]
    rfl
  constructor
  · have hc : IsClosed {p : A×K | coeff 0 p.1 = p.2} :=
      isClosed_eq ((coeff_cont 0).comp continuous_fst) continuous_snd
    apply closure_minimal ?_ hc h
    rintro y ⟨p,rfl⟩
    exact hb p
  · intro i hi
    have hc : IsClosed {p : A×K | coeff i p.1 = 0} :=
      isClosed_eq ((coeff_cont i).comp continuous_fst) continuous_const
    apply closure_minimal ?_ hc h
    rintro y ⟨p,rfl⟩
    change coeff i (p.toLaurent : A) = _
    rw [coeff_coe, ← Finsupp.notMem_support_iff, LaurentPolynomial.support_coeff_toLaurent]
    simp only [Finset.mem_map, Nat.castEmbedding_apply]
    push Not
    intro n _
    omega

set_option maxHeartbeats 1000000 in
lemma good_series {a : ℕ → K} (ha : Bdd a) {z : A} (hz : ‖z‖ < 1)
    (h : (z,(0:K)) ∈ good) : (series a z, a 0) ∈ good := by
  have hK : HasSum (fun n : ℕ ↦ a n * (0:K)^n) (a 0) := by
    have he := hasSum_single (f := fun n : ℕ ↦ a n * (0:K)^n) 0
      (fun n hn ↦ by simp [zero_pow hn])
    simpa using he
  have hA : HasSum (fun n : ℕ ↦ C (a n) * z^n) (series a z) :=
    (summable_series ha hz).hasSum
  have hs : HasSum (fun n : ℕ ↦ (C (a n) * z^n, a n * (0:K)^n)) (series a z,a 0) :=
    hA.prodMk hK
  apply good_closed.mem_of_tendsto hs.tendsto_sum_nat
  apply Filter.Eventually.of_forall
  intro n
  apply Subring.sum_mem
  intro i _
  change (C (a i), a i) * (z, (0:K))^i ∈ good
  exact good.mul_mem (good_C (a i)) (good.pow_mem h i)

lemma D_one : D 1 = 0 := by simpa using D_C 1

lemma D_nat (n : ℕ) : D (n : A) = 0 := by
  simpa using D_C (n : K)

lemma D_X : D X = X := by simp [X, D_T]

lemma D_scale (c : K) (f : A) : D (C c * f) = C c * D f := by simp [D_mul, D_C]

lemma norm_X : ‖X‖ = (r : ℝ) := by simp [X, norm_T]

lemma r_lt_R : (r : ℝ) < 1 := r_lt

lemma norm_pow_X (n : ℕ) : ‖X^n‖ = (r : ℝ)^n := by
  rw [X, T_pow, mul_one, norm_T, zpow_natCast]

def  geom (z : A) : A := series (fun _ ↦ 1) z

lemma bdd_one : Bdd (fun _ ↦ 1) := by
  refine ⟨1, by norm_num, fun n ↦ ?_⟩
  simp

lemma geom_inv {z : A} (hz : ‖z‖ < 1) : (1-z)*geom z = 1 := by
  have he := series_split bdd_one hz
  have he' : geom z = 1 + z * geom z := by simpa [geom] using he
  linear_combination he'

lemma norm_sum_A {ι : Type*} (s : Finset ι) (f : ι → A) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, ‖f i‖ ≤ b) : ‖∑ i ∈ s, f i‖ ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (norm_add_A _ _).trans (max_le (h i (Finset.mem_insert_self _ _))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)))

lemma norm_geom_le {z : A} (hz : ‖z‖ < 1) : ‖geom z‖ ≤ 1 := by
  have hS : HasSum (fun n : ℕ ↦ C 1*z^n) (geom z) := (summable_series bdd_one hz).hasSum
  apply le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hS.tendsto_sum_nat)
  apply Filter.Eventually.of_forall
  intro n
  apply norm_sum_A _ _ zero_le_one
  intro i _
  rw [map_one, one_mul]
  exact (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hz.le)

lemma qC_isUnit (a : K) (ha : a ≠ 0) : IsUnit (C a) :=
  (isUnit_iff_ne_zero.mpr ha).map C

lemma int_ne_fraction (i : ℤ) (a b : ℤ) (hb : b ≠ 0) (hn : ∀ j : ℤ, j*b ≠ a) :
    (i : K) ≠ (a : K)/(b : K) := by
  have hbn : (b : K) ≠ 0 := by exact_mod_cast hb
  intro he
  have he' := (eq_div_iff hbn).mp he
  exact hn i (by exact_mod_cast he')


def u0 : ℕ → K := hgCoeff (1/12) (1/12) (2/3)
def u1 : ℕ → K := hgCoeff (5/12) (5/12) (4/3)
def ut : ℕ → K := hgCoeff (1/6) (2/3) (5/6)

lemma bdd0 : Bdd u0 := bdd_hg (1/12) (1/12)
  (norm_rat_of_coprime 1 12 (by decide)) (norm_rat_of_coprime 1 12 (by decide))
  2 3 (by decide) (by decide)

lemma bdd1 : Bdd u1 := bdd_hg (5/12) (5/12)
  (norm_rat_of_coprime 5 12 (by decide)) (norm_rat_of_coprime 5 12 (by decide))
  4 3 (by decide) (by decide)

lemma bddt : Bdd ut := bdd_hg (1/6) (2/3)
  (norm_rat_of_coprime 1 6 (by decide)) (norm_rat_of_coprime 2 3 (by decide))
  5 6 (by decide) (by decide)

lemma npoc (c d : ℕ) (hc : c ≠ 0) (hd : d ≠ 0) :
    ∀ n, pochhammer5 ((c : K)/d) n ≠ 0 :=
  poch_ne_zero c d hc hd

lemma hg_next (a b c : K) (hc : ∀ n, pochhammer5 c n ≠ 0) (n : ℕ) :
    ((n : K)+c)*next (hgCoeff a b c) n = ((n : K)+a)*((n : K)+b)*hgCoeff a b c n := by
  unfold next
  push_cast
  simpa only [add_comm, mul_comm, mul_left_comm, mul_assoc] using hgCoeff_step a b c hc n

lemma scaled_hg (u : ℕ → K) (hu : Bdd u) {z : A} (hz : ‖z‖ < 1)
    (a b c : K) (h : ∀ n : ℕ, ((n : K)+c) * next u n = ((n : K)+a)*((n : K)+b)*u n)
    (m cn sn pn : ℕ) (hc : (m:K)*c = cn) (hs : (m:K)*(a+b+1) = sn)
    (hp : (m:K)*(a*b) = pn) :
    m*z*(1-z)*series (next (next u)) z + (cn-sn*z)*series (next u) z -
      pn*series u z = 0 := by
  have eh := hg_ode hu hz a b c h
  have hC : (m:A)*C c = cn := by simpa only [map_mul, map_natCast] using congrArg C hc
  have hS : (m:A)*C (a+b+1) = sn := by simpa only [map_mul, map_natCast] using congrArg C hs
  have hP : (m:A)*C (a*b) = pn := by simpa only [map_mul, map_natCast] using congrArg C hp
  linear_combination (m:A)*eh - series (next u) z*hC + z*series (next u) z*hS + series u z*hP

lemma ode0 {z : A} (hz : ‖z‖ < 1) :
    144*z*(1-z)*series (next (next u0)) z + (96-168*z)*series (next u0) z -
      series u0 z = 0 := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, one_mul] using
    scaled_hg u0 bdd0 hz (1/12) (1/12) (2/3) (hg_next _ _ _ (npoc 2 3 (by decide) (by decide)))
      144 96 168 1 (by norm_num) (by norm_num) (by norm_num)

lemma ode1 {z : A} (hz : ‖z‖ < 1) :
    144*z*(1-z)*series (next (next u1)) z + (192-264*z)*series (next u1) z -
      25*series u1 z = 0 := by
  exact scaled_hg u1 bdd1 hz (5/12) (5/12) (4/3)
    (hg_next _ _ _ (npoc 4 3 (by decide) (by decide)))
    144 192 264 25 (by norm_num) (by norm_num) (by norm_num)

lemma odet {z : A} (hz : ‖z‖ < 1) :
    18*z*(1-z)*series (next (next ut)) z + (15-33*z)*series (next ut) z -
      2*series ut z = 0 := by
  exact scaled_hg ut bddt hz (1/6) (2/3) (5/6)
    (hg_next _ _ _ (npoc 5 6 (by decide) (by decide)))
    18 15 33 2 (by norm_num) (by norm_num) (by norm_num)

lemma D2_series {u : ℕ → K} (hu : Bdd u) {z : A} (hz : ‖z‖ < 1) :
    D (D (series u z)) = D (D z) * series (next u) z + (D z)^2 * series (next (next u)) z := by
  rw [D_series hu hz, D_mul, D_series (bdd_next hu) hz]
  ring

lemma ode_pullback {u : ℕ → K} {z : A} (hu : Bdd u) (hz : ‖z‖ < 1)
    (M N O m n p g Lc : A)
    (h : m*z*(1-z)*series (next (next u)) z + n*series (next u) z -
      p*series u z = 0)
    (hp2 : M*g*(D z)^2 = Lc*(m*z*(1-z)))
    (hp1 : M*(g*D (D z) + 2*D g*D z) + N*g*D z = Lc*n)
    (hp0 : M*D (D g) + N*D g + O*g = -Lc*p) :
    M*D (D (g*series u z)) + N*D (g*series u z) + O*(g*series u z) = 0 := by
  simp only [D_mul, map_add, D_series hu hz, D_series (bdd_next hu) hz]
  linear_combination Lc*h + series (next (next u)) z*hp2 +
    series (next u) z*hp1 + series u z*hp0

lemma bc_step (a : K) (n : ℕ) :
    next (fun j ↦ pochhammer5 a j / j.factorial) n =
      (a+n)*(pochhammer5 a n / n.factorial) := by
  have h1 : (n.factorial : K) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h2 : ((n+1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  dsimp [next]
  rw [Nat.factorial_succ, Nat.cast_mul, poch_succ]
  field_simp

def bc (a : K) (n : ℕ) : K := pochhammer5 a n / n.factorial

lemma bdd_bc {a : K} (ha : ‖a‖ ≤ 1) : Bdd (bc a) := by
  refine ⟨1, zero_le_one, fun n ↦ ?_⟩
  have hn : (n.factorial : K) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h : ‖bc a n‖ ≤ 1 := by
    rw [bc, norm_div, div_le_one (norm_pos_iff.mpr hn)]
    exact poch_norm_le _ ha _
  exact h.trans (by simp)

lemma bc_zero (a : K) : bc a 0 = 1 := by simp [bc, pochhammer5]

lemma bin_ode {a : K} (ha : ‖a‖ ≤ 1) {z : A} (hz : ‖z‖ < 1) :
    (1-z)*D (series (bc a) z) = C a * D z * series (bc a) z := by
  have hb := bdd_bc ha
  have he : series (next (bc a)) z =
      C a * series (bc a) z + z * series (next (bc a)) z := by
    rw [z_mul_next_series hb hz, ← series_smul hb _ hz, ← series_add
      (bdd_scale hb a) (bdd_mul hb (fun _ ↦ IsUltrametricDist.norm_natCast_le_one _ _)) hz]
    congr 1
    funext n
    exact (bc_step a n).trans (by unfold bc; ring)
  rw [D_series hb hz]
  linear_combination D z * he


-- The two rational maps for X0(5). The common differential equation
-- follows from the polynomial certificates below.
def P : A := X^2+10*X+5
def Q : A := X^2+250*X+3125
def S : A := X^2+22*X+125
def R1 : A := X^2+4*X-1
def R2 : A := X^2-500*X-15625
def V (k : ℕ) : A := C (1/1728) * T (-(k : ℤ))
def J1 : A := P^3 * V 1
def J2 : A := Q^3 * V 5
def AA : A := 120*S-144*X*(X+11)

lemma DV (k : ℕ) : D (V k) = -(k : A)*V k := by
  rw [V, D_scale, D_T, Int.cast_neg, Int.cast_natCast, map_neg, map_natCast]
  ring

lemma XV (k : ℕ) : 1728*X^k*V k = 1 := by
  rw [X, T_pow, mul_one, V]
  have h1 : (1728 : A) * C (1/1728) = 1 := by
    rw [← map_ofNat C, ← map_mul]
    norm_num
  calc
    _ = (1728*C (1/1728))*(T (k : ℤ)*T (-(k:ℤ))) := by ring
    _ = 1 := by rw [← T_add, add_neg_cancel, T_zero, h1, mul_one]

lemma DP : D P = 2*X^2+10*X := by
  simp only [P, map_add, D_pow, D_X, D_mul, show D 5 = 0 by exact D_nat 5,
    show D 10 = 0 by exact D_nat 10, Nat.cast_ofNat, Nat.reduceSub]
  ring

lemma DQ : D Q = 2*X^2+250*X := by
  simp only [Q, map_add, D_pow, D_X, D_mul, show D 3125 = 0 by exact D_nat 3125,
    show D 250 = 0 by exact D_nat 250, Nat.cast_ofNat, Nat.reduceSub]
  ring

lemma DR1 : D R1 = 2*X^2+4*X := by
  simp only [R1, map_add, map_sub, D_pow, D_X, D_mul, D_one,
    show D 4 = 0 by exact D_nat 4, Nat.cast_ofNat, Nat.reduceSub]
  ring

lemma DR2 : D R2 = 2*X^2-500*X := by
  simp only [R2, map_sub, D_pow, D_X, D_mul, show D 15625 = 0 by exact D_nat 15625,
    show D 500 = 0 by exact D_nat 500, Nat.cast_ofNat, Nat.reduceSub]
  ring

lemma DS : D S = 2*X*(X+11) := by
  simp only [S, map_add, D_pow, D_X, D_mul, show D 125 = 0 by exact D_nat 125,
    show D 22 = 0 by exact D_nat 22, Nat.cast_ofNat, Nat.reduceSub]
  ring

lemma DJ1 : D J1 = 5*P^2*R1*V 1 := by
  rw [J1, D_mul, D_pow, DP, DV]
  simp only [Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one]
  unfold P R1
  ring

lemma DJ2 : D J2 = Q^2*R2*V 5 := by
  rw [J2, D_mul, D_pow, DQ, DV]
  simp only [Nat.reduceSub, Nat.cast_ofNat]
  unfold Q R2
  ring

lemma one_sub_J1 : 1-J1=-R1^2*S*V 1 := by
  have hf : P^3 - 1728*X = R1^2*S := by unfold P R1 S; ring
  have hv : 1728*X*V 1 = 1 := by simpa using XV 1
  unfold J1
  linear_combination -V 1*hf - hv

lemma one_sub_J2 : 1-J2=-R2^2*S*V 5 := by
  have hf : Q^3 - 1728*X^5 = R2^2*S := by unfold Q R2 S; ring
  unfold J2
  linear_combination -V 5*hf - XV 5

lemma r_sq : (r : ℝ)^2 = 1/5 := Real.sq_sqrt (by norm_num)

lemma norm5 : ‖(5:K)‖ = 1/5 := by
  simpa [one_div] using (Padic.norm_p (p := 5))

lemma natC_norm (n : ℕ) : ‖(n:A)‖ = ‖(n:K)‖ := by
  rw [← map_natCast C, norm_C]

lemma norm_number (n : ℕ) : ‖(n:A)‖ ≤ 1 := by
  rw [natC_norm]
  exact IsUltrametricDist.norm_natCast_le_one _ _

lemma norm_factor5 (n : ℕ) : ‖(5:A)*(n:A)‖ ≤ 1/5 := by
  calc
    _ ≤ ‖(5:A)‖*‖(n:A)‖ := norm_mul_le _ _
    _ ≤ ‖(5:A)‖ := mul_le_of_le_one_right (norm_nonneg _) (norm_number n)
    _ = _ := by simpa only [Nat.cast_ofNat] using (natC_norm 5).trans norm5

lemma normP : ‖P‖ ≤ (r : ℝ)^2 := by
  rw [P]
  refine (norm_add_A _ _).trans (max_le ((norm_add_A _ _).trans (max_le ?_ ?_)) ?_)
  · exact (norm_pow_X 2).le
  · have h : ‖(10:A)‖ ≤ 1/5 := by
      convert norm_factor5 2 using 2
      norm_num
    calc
      _ ≤ _ := norm_mul_le _ _
      _ ≤ (r : ℝ)^2 * 1 := by
        rw [r_sq]
        exact mul_le_mul h (norm_X ▸ r_lt_R.le) (norm_nonneg _) (by norm_num)
      _ = _ := mul_one _
  · rw [r_sq]
    simpa only [Nat.cast_ofNat] using (natC_norm 5).trans norm5 |>.le

lemma normQ : ‖Q‖ ≤ (r : ℝ)^2 := by
  rw [Q]
  refine (norm_add_A _ _).trans (max_le ((norm_add_A _ _).trans (max_le ?_ ?_)) ?_)
  · exact (norm_pow_X 2).le
  · have h : ‖(250:A)‖ ≤ 1/5 := by
      convert norm_factor5 50 using 2
      norm_num
    calc
      _ ≤ _ := norm_mul_le _ _
      _ ≤ (r : ℝ)^2 * 1 := by
        rw [r_sq]
        exact mul_le_mul h (norm_X ▸ r_lt_R.le) (norm_nonneg _) (by norm_num)
      _ = _ := mul_one _
  · rw [r_sq]
    simpa only [Nat.cast_ofNat, show (5:A)*625=3125 by norm_num] using norm_factor5 625

lemma normV (k : ℕ) : ‖V k‖ ≤ (r : ℝ)^(-(k:ℤ)) := by
  calc
    _ ≤ ‖C (1/1728)‖ * ‖T (-(k:ℤ))‖ := norm_mul_le _ _
    _ ≤ _ := by
      rw [norm_C, norm_T]
      exact mul_le_of_le_one_left (by positivity) (norm_rat_of_coprime 1 1728 (by decide))

lemma normJ_le (R : A) (hR : ‖R‖ ≤ (r : ℝ)^2) (k : ℕ) :
    ‖R^3*V k‖ ≤ (r : ℝ)^(6-(k:ℤ)) := by
  calc
    _ ≤ ‖R^3‖ * ‖V k‖ := norm_mul_le _ _
    _ ≤ ((r : ℝ)^2)^3 * (r : ℝ)^(-(k:ℤ)) :=
      mul_le_mul ((norm_pow_le _ _).trans (by gcongr)) (normV k) (norm_nonneg _)
        (by positivity)
    _ = _ := by
      rw [← pow_mul]
      change (r : ℝ)^6 * (r : ℝ)^(-(k:ℤ)) = _
      rw [← zpow_natCast (r:ℝ) 6, ← zpow_add₀ (by exact_mod_cast r_ne)]
      rfl

lemma normJ1 : ‖J1‖ < 1 := by
  apply (normJ_le P normP 1).trans_lt
  norm_num
  exact pow_lt_one₀ (by positivity) r_lt_R (by decide)

lemma normJ2 : ‖J2‖ < 1 := by
  apply (normJ_le Q normQ 5).trans_lt
  simpa using r_lt_R

lemma f5_ode : 144*S*D (D (series u0 J2)) - AA*D (series u0 J2) + Q*series u0 J2 = 0 := by
  have hh := ode_pullback bdd0 normJ2 (144*S) (-AA) Q 144 (96-168*J2) 1 1 (-Q) (by
    simpa only [one_mul] using ode0 normJ2) ?_ ?_ ?_
  · simpa only [one_mul, neg_mul, sub_eq_add_neg] using hh
  · rw [mul_one, DJ2, one_sub_J2, J2]
    ring
  · simp only [one_mul, mul_one, D_one, mul_zero, zero_mul, add_zero]
    conv_lhs =>
      rw [DJ2]
      simp only [D_mul, D_pow, DV, DQ, DR2, Nat.reduceSub, Nat.cast_ofNat]
    rw [J2]
    unfold AA S Q R2
    linear_combination -96*(X^2+250*X+3125)*XV 5
  · rw [D_one, map_zero]
    ring

lemma g5_ode :
    144*S*D (D (P*series u1 J1)) - AA*D (P*series u1 J1) + Q*(P*series u1 J1) = 0 := by
  have hh := ode_pullback bdd1 normJ1 (144*S) (-AA) Q 144 (192-264*J1) 25 P (-25*P^2)
    (ode1 normJ1) ?_ ?_ ?_
  · simpa only [neg_mul, sub_eq_add_neg] using hh
  · rw [DJ1, one_sub_J1, J1]
    ring
  · conv_lhs =>
      rw [DJ1]
      simp only [D_mul, D_pow, DV, DP, DR1, show D 5 = 0 by exact D_nat 5,
        Nat.reduceSub, Nat.cast_one, Nat.cast_ofNat]
    rw [J1]
    unfold AA S P R1
    linear_combination -4800*(X^2+10*X+5)^2*XV 1
  · rw [DP]
    simp only [D_mul, D_pow, map_add, D_X, Nat.reduceSub, Nat.cast_ofNat,
      show D 2 = 0 by exact D_nat 2, show D 10 = 0 by exact D_nat 10]
    unfold AA S Q P
    ring

def W : A := series u0 J2 * D (P*series u1 J1) - P*series u1 J1 * D (series u0 J2)

lemma W_generic (f g : A)
    (hf : 144*S*D (D f) - AA*D f + Q*f = 0)
    (hg : 144*S*D (D g) - AA*D g + Q*g = 0) :
    144*S*D (f*D g-g*D f) = AA*(f*D g-g*D f) := by
  simp only [map_sub, D_mul]
  linear_combination f*hg - g*hf

lemma W_eq : 144*S*D W = AA*W :=
  W_generic _ _ f5_ode g5_ode

lemma W_vanishes : S*W^2 = 0 := by
  apply no_eigen (5/3) (fun i ↦ int_ne_fraction i 5 3 (by decide) (by omega))
  have hu : IsUnit (144 : A) := by
    simpa only [map_ofNat] using qC_isUnit 144 (by norm_num)
  rw [← IsUnit.mul_right_inj hu]
  have he : (144 : A) * C (5/3) = 240 := by
    rw [← map_ofNat C, ← map_mul]
    have hh : (144:K)*(5/3)=240 := by norm_num
    rw [hh, map_ofNat]
  rw [D_mul, D_pow, DS, ← mul_assoc 144 (C (5/3)), he]
  simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one]
  have hw := W_eq
  unfold AA at hw
  linear_combination 2*W*hw


-- The pullback at the order-six point, after adjoining the square root of
-- the original argument. We verify it using the two differential equations.
def L3 : A := 1-X^2
def B3 : A := 5*X^2+1
def K3 : A := 2*X^2+X
def P3 : A := 5*X+4
def H3 : A := X*P3^3*(1+X)^2
def I3 : A := geom (X^2)
def J3 : A := C (-1/4) * H3 * I3^3
def H31 : A := -L3*D H3+3*D L3*H3
def H32 : A := L3*D H31-4*D L3*H31
def Bn1 : A := series (bc (1/4)) X
def Bn2 : A := series (bc (1/12)) (-X)
def G3 : A := Bn1*Bn2
def G32 : A := 6*L3*D K3+K3^2-6*K3*D L3

lemma normX_lt : ‖X‖ < 1 := norm_X ▸ r_lt_R
lemma normX2_lt : ‖X^2‖ < 1 := by rw [norm_pow_X]; exact pow_lt_one₀ (by positivity) r_lt_R (by decide)

lemma LI : L3*I3=1 := geom_inv normX2_lt
lemma L_unit : IsUnit L3 := isUnit_iff_exists.mpr ⟨I3, LI, by simpa only [mul_comm] using LI⟩

lemma nat_unit (n : ℕ) (hn : n ≠ 0) : IsUnit (n:A) := by
  simpa only [map_natCast] using qC_isUnit (n : K) (by exact_mod_cast hn)

lemma J3_eq : 4*L3^3*J3 = -H3 := by
  have h4 : (4 : A) * C (-1/4) = -1 := by
    rw [← map_ofNat C, ← map_mul]
    norm_num
  unfold J3
  calc
    _ = (4*C (-1/4)) * (L3*I3)^3 * H3 := by ring
    _ = _ := by rw [h4, LI]; ring

lemma DL3 : D L3 = -2*X^2 := by
  simp only [L3, map_sub, D_one, D_pow, D_X, Nat.reduceSub, Nat.cast_ofNat]
  ring

lemma DK3 : D K3 = 4*X^2+X := by
  simp only [K3, map_add, D_mul, D_X, D_pow, Nat.reduceSub, Nat.cast_ofNat,
    show D 2 = 0 by exact D_nat 2]
  ring

lemma DJ3_eq : 4*L3^4*D J3=H31 := by
  have h := congrArg D J3_eq
  simp only [D_mul, map_neg, D_pow, Nat.reduceSub, Nat.cast_ofNat,
    show D 4 = 0 by exact D_nat 4, zero_mul, zero_add] at h
  unfold H31
  linear_combination L3*h - 3*D L3*J3_eq

lemma D2J3_eq : 4*L3^5*D (D J3)=H32 := by
  have h := congrArg D DJ3_eq
  simp only [D_mul, D_pow, Nat.reduceSub, Nat.cast_ofNat,
    show D 4 = 0 by exact D_nat 4, zero_mul, zero_add] at h
  unfold H32
  linear_combination L3*h - 4*D L3*DJ3_eq

lemma normP3 : ‖P3‖ ≤ 1 :=
  (norm_add_A _ _).trans (max_le ((norm_mul_le _ _).trans
    (mul_le_one₀ (norm_number 5) (norm_nonneg _) normX_lt.le)) (norm_number 4))

lemma normH3 : ‖H3‖ ≤ ‖X‖ := by
  have hp : ‖P3^3‖ ≤ 1 := (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) normP3)
  have hx : ‖(1+X)^2‖ ≤ 1 := (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _)
    ((norm_add_A _ _).trans (max_le norm_one.le normX_lt.le)))
  unfold H3
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hx) |>.trans
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hp))

lemma normJ3 : ‖J3‖ < 1 := by
  apply lt_of_le_of_lt _ normX_lt
  have hi : ‖I3^3‖ ≤ 1 := (norm_pow_le _ _).trans
    (pow_le_one₀ (norm_nonneg _) (norm_geom_le normX2_lt))
  have hc : ‖C (-1/4)‖ ≤ 1 := by
    rw [norm_C, neg_div, norm_neg]
    exact norm_rat_of_coprime 1 4 (by decide)
  unfold J3
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hi) |>.trans
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hc)) |>.trans normH3

lemma gauge1 : 6*L3*D G3 = K3*G3 := by
  have e1 := bin_ode (norm_rat_of_coprime 1 4 (by decide)) normX_lt
  have e2 := bin_ode (norm_rat_of_coprime 1 12 (by decide))
    (show ‖-X‖ < 1 by simpa only [norm_neg] using normX_lt)
  change (1-X)*D Bn1 = C (1/4)*D X*Bn1 at e1
  change (1-(-X))*D Bn2 = C (1/12)*D (-X)*Bn2 at e2
  rw [D_X] at e1
  rw [map_neg, D_X] at e2
  have hc1 : (4 : A)*C (1/4) = 1 := by rw [← map_ofNat C, ← map_mul]; norm_num
  have hc2 : (12 : A)*C (1/12) = 1 := by rw [← map_ofNat C, ← map_mul]; norm_num
  have h1 : 4*(1-X)*D Bn1 = X*Bn1 := by
    linear_combination 4*e1 + X*Bn1*hc1
  have h2 : 12*(1+X)*D Bn2 = -X*Bn2 := by
    linear_combination 12*e2 - X*Bn2*hc2
  have hunit : IsUnit (2 : A) := nat_unit 2 (by decide)
  apply hunit.mul_right_injective
  rw [G3, D_mul]
  unfold L3 K3
  linear_combination 3*(1+X)*Bn2*h1+(1-X)*Bn1*h2

lemma gauge2 : 36*L3^2*D (D G3) = G32*G3 := by
  have hg := congrArg D gauge1
  simp only [D_mul, show D 6 = 0 by exact D_nat 6, zero_mul, zero_add] at hg
  unfold G32
  linear_combination 6*L3*hg+(K3-6*D L3)*gauge1

lemma H3_polys :
    H31^2 = 4*X*P3*H3*(4*L3^3+H3) ∧
    108*((K3-B3)*H31+3*H32) = -9*X*P3*(384*L3^3+168*H3) := by
  constructor <;>
    (simp only [H32, H31, H3, P3, K3, B3, L3, D_mul, D_pow, map_sub, map_neg, map_add, D_X, D_one,
       show D 5 = 0 by exact D_nat 5, show D 4 = 0 by exact D_nat 4,
       show D 3 = 0 by exact D_nat 3, show D 2 = 0 by exact D_nat 2,
       Nat.reduceSub, Nat.cast_ofNat,
       zero_mul, zero_add, add_zero, pow_one, map_zero]
     ring)

lemma j3_cert2 : L3^2*(D J3)^2 = -4*X*P3*J3*(1-J3) := by
  have h16 : IsUnit (16 : A) := nat_unit 16 (by decide)
  apply (h16.mul (L_unit.pow 6)).mul_right_injective
  have hh : H3 = -(4*L3^3*J3) := by rw [J3_eq, neg_neg]
  calc
    _ = (4*L3^4*D J3)^2 := by ring
    _ = 4*X*P3*H3*(4*L3^3+H3) := by rw [DJ3_eq, H3_polys.1]
    _ = _ := by rw [hh]; ring

lemma j3_cert1 : 108*L3*((K3-B3)*D J3+3*L3*D (D J3)) =
    -9*X*P3*(96-168*J3) := by
  have h4 : IsUnit (4 : A) := nat_unit 4 (by decide)
  apply (h4.mul (L_unit.pow 3)).mul_right_injective
  have hh : H3 = -(4*L3^3*J3) := by rw [J3_eq, neg_neg]
  calc
    _ = 108*((K3-B3)*(4*L3^4*D J3)+3*(4*L3^5*D (D J3))) := by ring
    _ = -9*X*P3*(384*L3^3+168*H3) := by rw [DJ3_eq, D2J3_eq, H3_polys.2]
    _ = _ := by rw [hh]; ring

lemma j3_cert0 : 9*G32-18*B3*K3-144*L3*X^2 = 9*X*P3 := by
  unfold G32
  rw [DK3, DL3]
  unfold B3 K3 L3 P3
  ring

def E3 (f : A) : A := 9*L3*D (D f) - 3*B3*D f - 4*X^2*f

lemma f3_ode : E3 (series ut (X^2)) = 0 := by
  have hd : D (X^2) = 2*X^2 := by
    simp only [D_pow, D_X, Nat.reduceSub, Nat.cast_ofNat]
    ring
  have hdd : D (D (X^2))=4*X^2 := by
    rw [hd, D_mul, hd, show D 2 = 0 by exact D_nat 2]
    ring
  have ho := ode_pullback bddt normX2_lt (9*L3) (-3*B3) (-4*X^2)
    18 (15-33*X^2) 2 1 (2*X^2) (odet normX2_lt) ?_ ?_ ?_
  · simpa only [E3, one_mul, neg_mul, sub_eq_add_neg] using ho
  · rw [hd]; unfold L3; ring
  · rw [hdd, hd, D_one]; unfold L3 B3; ring
  · rw [D_one, map_zero]; ring

lemma g3_ode : E3 (G3*series u0 J3) = 0 := by
  have h36 : IsUnit (36 : A) := nat_unit 36 (by decide)
  apply (h36.mul L_unit).mul_right_injective
  simp only [E3, D_mul, map_add, D_series bdd0 normJ3, D_series (bdd_next bdd0) normJ3, mul_zero]
  linear_combination -9*X*P3*G3*(ode0 normJ3) +
    (9*series u0 J3)*gauge2 +
    (108*L3*D J3*series (next u0) J3 - 18*B3*series u0 J3)*gauge1 +
    (324*G3*series (next (next u0)) J3)*j3_cert2 +
    (G3*series (next u0) J3)*j3_cert1+(G3*series u0 J3)*j3_cert0

lemma good_X2 : (X^2, (0:K)) ∈ good := by
  simpa only [Prod.pow_mk, zero_pow (by decide : (2:ℕ) ≠ 0)] using good.pow_mem good_X 2

lemma good_L3J : (J3, (0:K)) ∈ good := by
  have h1 : (1+X,(1:K)) ∈ good := by
    have hone : (1, (1:K)) ∈ good := by
      simpa only [map_one] using good_C 1
    simpa only [Prod.mk_add_mk, add_zero] using good.add_mem hone good_X
  have hP : (P3,(4:K)) ∈ good := by
    simpa only [P3, Prod.mk_mul_mk, Prod.mk_add_mk, mul_zero, zero_add, map_ofNat] using
      good.add_mem (good.mul_mem (good_C 5) good_X) (good_C 4)
  have h3 : (H3,(0:K)) ∈ good := by
    simpa [H3] using good.mul_mem (good.mul_mem good_X (good.pow_mem hP 3)) (good.pow_mem h1 2)
  have hI : (I3,(1:K)) ∈ good := good_series bdd_one normX2_lt good_X2
  simpa [J3] using good.mul_mem (good.mul_mem (good_C (-1/4)) h3) (good.pow_mem hI 3)

lemma good_G3 : (G3,(1:K)) ∈ good := by
  have hn : (-X,(0:K)) ∈ good := by simpa using good.neg_mem good_X
  have h1 : (Bn1,(1:K)) ∈ good := by
    simpa only [Bn1, bc_zero, Nat.cast_one, Nat.cast_ofNat] using
      good_series (bdd_bc (norm_rat_of_coprime 1 4 (by decide)))
      normX_lt good_X
  have h2 : (Bn2,(1:K)) ∈ good := by
    simpa only [Bn2, bc_zero, Nat.cast_one, Nat.cast_ofNat] using
      good_series (bdd_bc (norm_rat_of_coprime 1 12 (by decide)))
      (by simpa only [norm_neg] using normX_lt) hn
  simpa [G3] using good.mul_mem h1 h2

lemma eq_zero_from_ode3 (f : A) (hf : (f, (0:K)) ∈ good) (he : E3 f=0) : f=0 := by
  obtain ⟨hz, hn⟩ := good_coeff hf
  have hw : C 9 * D (D f) - C 3 * D f =
      T 2 * (C 9 * D (D f)+C 15*D f+C 4*f) := by
    have h2 : T 2 = X^2 := by rw [X, T_pow]; rfl
    rw [h2]
    simp only [map_ofNat]
    unfold E3 L3 B3 at he
    linear_combination he
  have hrec (i : ℤ) : 9*((i:K)*((i:K)*coeff i f))-3*((i:K)*coeff i f) =
      9*((((i-2:ℤ):K))*((((i-2:ℤ):K))*coeff (i-2) f)) +
        15*((((i-2:ℤ):K))*coeff (i-2) f) + 4*coeff (i-2) f := by
    have h := congrArg (coeff i) hw
    simpa only [map_sub, map_add, coeff_C_mul, coeff_D, coeff_T_mul] using h
  have hp (n : ℕ) : coeff (n:ℤ) f = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | n
      · exact hz
      have hl : coeff ((n+1:ℕ)-2:ℤ) f=0 := by
        by_cases h : ((n+1:ℕ):ℤ) < 2
        · exact hn _ (by omega)
        · have ht : (↑(n-1):ℤ) = ((n+1:ℕ):ℤ)-2 := by omega
          rw [← ht]
          exact ih (n-1) (by omega)
      have eq := hrec ((n+1:ℕ):ℤ)
      rw [hl] at eq
      simp only [mul_zero, add_zero] at eq
      let k : K := (((n+1:ℕ):ℤ):K)
      have hkn : k ≠ 0 := by
        dsimp [k]
        exact_mod_cast Nat.succ_ne_zero n
      have hd : 9*k-3 ≠ 0 := by
        dsimp [k]
        exact_mod_cast (show (9:ℤ)*(↑(n+1:ℕ):ℤ)-3 ≠ 0 by omega)
      have hm : (k*(9*k-3))*coeff ((n+1:ℕ):ℤ) f=0 := by
        change 9*(k*(k*coeff ((n+1:ℕ):ℤ) f))-3*(k*coeff ((n+1:ℕ):ℤ) f) = 0 at eq
        linear_combination eq
      exact (mul_eq_zero.mp hm).resolve_left (mul_ne_zero hkn hd)
  apply eq_zero_of_coeff_zero
  intro i
  by_cases hi : i < 0
  · exact hn i hi
  · rw [← Int.toNat_of_nonneg (le_of_not_gt hi)]
    exact hp i.toNat

lemma transformation :
    series ut (X^2) = G3*series u0 J3 := by
  apply sub_eq_zero.mp
  apply eq_zero_from_ode3
  · have h1 : (series ut (X^2), (1:K)) ∈ good := by
      simpa only [ut, hgCoeff_zero] using good_series bddt normX2_lt good_X2
    have h2 : (series u0 J3,(1:K)) ∈ good := by
      simpa only [u0, hgCoeff_zero] using good_series bdd0 normJ3 good_L3J
    simpa using good.sub_mem h1 (good.mul_mem good_G3 h2)
  · have e1 := f3_ode
    have e2 := g3_ode
    unfold E3 at *
    simp only [map_sub]
    linear_combination e1-e2

-- Evaluate the Laurent series at points of the same radius in a complete
-- extension. The two arguments of the common hypergeometric series agree.
abbrev E5 := ℂ_[5]

lemma ev_X (x : E5ˣ) (hx : ‖(x : E5)‖ = (r : ℝ)) : ev x hx X = (x : E5) := by
  simpa only [X, zpow_one] using ev_T x hx 1

lemma ev_series {a : ℕ → K} (ha : Bdd a) {z : A} (hz : ‖z‖ < 1)
    (x : E5ˣ) (hx : ‖(x : E5)‖ = (r : ℝ)) :
    ev x hx (series a z) = ∑' n : ℕ, algebraMap K E5 (a n) * (ev x hx z)^n := by
  have h := (summable_series ha hz).hasSum.map (ev x hx) (ev_cont x hx)
  simpa only [series, Function.comp_apply, map_mul, map_pow, ev_C] using h.tsum_eq.symm

lemma vanishes_at_t (t : E5ˣ) (ht : ‖(t : E5)‖ = (r : ℝ))
    (hp : (t : E5)^2+10*(t : E5)+5 = 0) : ev t ht (series u0 J2) = 0 := by
  have hP : ev t ht P = 0 := by
    simpa only [P, map_add, map_mul, map_pow, map_ofNat, ev_X] using hp
  have hS : ev t ht S ≠ 0 := by
    simp only [S, map_add, map_mul, map_pow, map_ofNat, ev_X]
    intro h
    have ht10 : (t : E5) = -10 := by linear_combination (1/12:E5)*(h-hp)
    rw [ht10] at hp
    norm_num at hp
  have hDP : ev t ht (D P) ≠ 0 := by
    rw [DP]
    simp only [map_add, map_mul, map_pow, map_ofNat, ev_X]
    rw [show 2*(t : E5)^2+10*(t : E5) = 2*(t : E5)*((t : E5)+5) by ring]
    refine mul_ne_zero (mul_ne_zero (by norm_num) (Units.ne_zero t)) ?_
    intro h
    have ht5 : (t : E5) = -5 := by linear_combination h
    rw [ht5] at hp
    norm_num at hp
  have hw := congrArg (ev t ht) W_vanishes
  rw [map_mul, map_pow, map_zero] at hw
  have hw0 : ev t ht W = 0 :=
    (pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)).mp ((mul_eq_zero.mp hw).resolve_left hS)
  have hJ1 : ev t ht J1 = 0 := by simp [J1, hP]
  have hF1 : ev t ht (series u1 J1) = 1 := by
    rw [ev_series bdd1 normJ1, hJ1, tsum_eq_single 0]
    · simp [u1, hgCoeff_zero]
    · intro n hn
      simp [zero_pow hn]
  have hW : ev t ht (series u0 J2) * ev t ht (D P) = 0 := by
    simpa only [W, D_mul, map_mul, map_sub, map_add, hP, hF1, mul_one, zero_mul,
      add_zero, sub_zero] using hw0
  exact (mul_eq_zero.mp hW).resolve_right hDP

lemma point_polynomial (t : E5) (hp : t^2+10*t+5 = 0) :
    2000*(t+13)^3 + (t+5)*(5*t+43)^3*(2*t+19)^2*t^5 = 0 := by
  have h1 : 2*t*(5*t+43) = -(3*t+5)*(t+13) := by
    linear_combination 13*hp
  have h2 : (3*t+5)^3 = 1440*t+800 := by
    linear_combination (27*t-135)*hp
  have h3 : (t+5)*(2*t+19)^2*t^2 = 45*t+425 := by
    linear_combination (4*t^3+56*t^2+161*t-85)*hp
  have h4 : (3*t+5)^3*((t+5)*(2*t+19)^2*t^2) = 16000 := by
    rw [h2, h3]
    linear_combination 64800*hp
  have h := calc
    8*((t+5)*(5*t+43)^3*(2*t+19)^2*t^5) =
        (2*t*(5*t+43))^3*((t+5)*(2*t+19)^2*t^2) := by ring
    _ = -16000*(t+13)^3 := by
      rw [h1]
      linear_combination -(t+13)^3*h4
  linear_combination (1/8:E5)*h

lemma eval_arguments_eq (xu tu : E5ˣ)
    (hx : ‖(xu : E5)‖ = (r : ℝ)) (ht : ‖(tu : E5)‖ = (r : ℝ))
    (hp : (tu : E5)^2+10*(tu : E5)+5 = 0)
    (hx_rel : (xu : E5) = 2*((tu : E5)+5)/9)
    (hx_sq : (xu : E5)^2 = (80/81 : E5)) :
    ev xu hx J3 = ev tu ht J2 := by
  let t : E5 := (tu : E5)
  let x : E5 := (xu : E5)
  have htX : ev tu ht X = t := ev_X tu ht
  have hxX : ev xu hx X = x := ev_X xu hx
  change t^2+10*t+5 = 0 at hp
  change x = 2*(t+5)/9 at hx_rel
  change x^2 = 80/81 at hx_sq
  have hQV := congrArg (ev tu ht) (XV 5)
  simp only [map_mul, map_pow, map_ofNat, map_one, htX] at hQV
  have hQ : t^2+250*t+3125 = 240*(t+13) := by linear_combination hp
  have h2 : t^5 * ev tu ht J2 = 8000*(t+13)^3 := by
    rw [J2, Q]
    simp only [map_mul, map_pow, map_add, map_ofNat, htX, hQ]
    linear_combination ((8000:E5)*(t+13)^3)*hQV
  have hL : 1-x^2 = (1/81:E5) := by rw [hx_sq]; norm_num
  have h3 := congrArg (ev xu hx) J3_eq
  simp only [L3, H3, P3, map_mul, map_pow, map_sub, map_add, map_one, map_ofNat,
    map_neg, hxX, hL] at h3
  have h3' : ev xu hx J3 = -4*(t+5)*(5*t+43)^3*(2*t+19)^2 := by
    rw [hx_rel] at h3
    linear_combination ((81:E5)^3/4)*h3
  apply (mul_right_injective₀ (pow_ne_zero 5 (Units.ne_zero tu) : t^5 ≠ 0))
  rw [h3']
  linear_combination -4*point_polynomial t hp-h2

lemma norm_nat_E5 (n : ℕ) : ‖(n : E5)‖ = ‖(n : K)‖ := by
  rw [← map_natCast (algebraMap K E5), norm_algebraMap' E5]

lemma norm_coprime_E5 (n : ℕ) (h : Nat.Coprime 5 n) : ‖(n : E5)‖ = 1 := by
  rw [norm_nat_E5]
  exact Padic.norm_natCast_eq_one_iff.mpr h

lemma point_hasSum : HasSum OMA.S_mo_506724.term 0 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (5 : E5) (n := 2) (by decide)
  let t : E5 := 2*s-5
  let x : E5 := 4*s/9
  have h5 : ‖(5 : E5)‖ = 1/5 := (norm_nat_E5 5).trans norm5
  have hsN : ‖s‖ = (r : ℝ) := by
    have h : ‖s‖^2 = 1/5 := by rw [← norm_pow, hs, h5]
    exact (Real.sqrt_sq (norm_nonneg s)).symm.trans (congrArg Real.sqrt h)
  have hr_pos : (0 : ℝ) < r := r_pos
  have hr5 : (1/5 : ℝ) < (r : ℝ) := by
    rw [← r_sq, pow_two]
    exact mul_lt_of_lt_one_right hr_pos r_lt_R
  have hn2 : ‖(2:E5)‖ = 1 := by
    simpa only [Nat.cast_ofNat] using norm_coprime_E5 2 (by decide)
  have h2 : ‖(2:E5)*s‖ = (r : ℝ) := by
    rw [norm_mul, hn2, one_mul, hsN]
  have h5' : ‖-(5:E5)‖ = 1/5 := by rw [norm_neg, h5]
  have htN : ‖t‖ = (r : ℝ) := by
    have hne : ‖(2:E5)*s‖ ≠ ‖-(5:E5)‖ := by rw [h2, h5']; exact hr5.ne'
    dsimp only [t]
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne,
      h2, h5', max_eq_left hr5.le]
  have hn4 : ‖(4:E5)‖ = 1 := by
    simpa only [Nat.cast_ofNat] using norm_coprime_E5 4 (by decide)
  have hn9 : ‖(9:E5)‖ = 1 := by
    simpa only [Nat.cast_ofNat] using norm_coprime_E5 9 (by decide)
  have hxN : ‖x‖ = (r : ℝ) := by
    dsimp only [x]
    rw [norm_div, norm_mul, hn4, hn9, one_mul, div_one, hsN]
  let tu := Units.mk0 t (norm_pos_iff.mp (htN.symm ▸ hr_pos))
  let xu := Units.mk0 x (norm_pos_iff.mp (hxN.symm ▸ hr_pos))
  have htu : ‖(tu : E5)‖ = (r : ℝ) := htN
  have hxu : ‖(xu : E5)‖ = (r : ℝ) := hxN
  have hp : t^2+10*t+5 = 0 := by dsimp [t]; linear_combination 4*hs
  have hx_rel : x = 2*(t+5)/9 := by dsimp [x,t]; ring
  have hx_sq : x^2 = (80/81:E5) := by dsimp [x]; linear_combination (16/81:E5)*hs
  have hzero := vanishes_at_t tu htu hp
  have harg := eval_arguments_eq xu tu hxu htu hp hx_rel hx_sq
  have hX2 : ev xu hxu (X^2) = (80/81:E5) := by
    rw [map_pow, ev_X]
    exact hx_sq
  have hzero' : ev xu hxu (series u0 J3) = 0 := by
    rw [ev_series bdd0 normJ3, harg, ← ev_series bdd0 normJ2]
    exact hzero
  have htrans := congrArg (ev xu hxu) transformation
  rw [map_mul, hzero', mul_zero, ev_series bddt normX2_lt, hX2] at htrans
  have hsum := target_converges.hasSum.map (algebraMap K E5) (continuous_algebraMap K E5)
  have hsume := hsum.tsum_eq
  have hmap (n : ℕ) : algebraMap K E5 (OMA.S_mo_506724.term n) =
      algebraMap K E5 (ut n) * (80/81:E5)^n := by
    change algebraMap K E5 (ut n * (80/81 : K)^n) = _
    simp only [map_mul, map_pow, map_div₀, map_ofNat]
  simp only [Function.comp_apply, hmap] at hsume
  have hK : (∑' n : ℕ, OMA.S_mo_506724.term n) = 0 :=
    (algebraMap K E5).injective (hsume.symm.trans (htrans.trans (map_zero _).symm))
  rw [← hK]
  exact target_converges.hasSum

end
end OMA.Mo506724Laur

theorem OMA.solution : type_of% @OMA.S_mo_506724.main := by
  exact OMA.Mo506724Laur.point_hasSum
