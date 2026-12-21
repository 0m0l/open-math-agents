import OMAReductions.R_mo_373935_R1

/-!
Proof of `OMA.R_mo_373935_R1.H2` (uniform bias-implies-rank equidistribution over prime fields,
with a polylogarithmic rank bound whenever `d < p`).

The proof proceeds in three regimes for a prime `p` and degree `d ≥ 1`:
1. `d = 1` (`Mo373935.isEquidistributed_of_totalDegree_one`): exact Fourier orthogonality gives
   exact equidistribution with rank threshold `0`.
2. `2 ≤ d < p` (`Mo373935MZ.polylog_rank_of_lt_prime`): we formalize the Moshkovitz-Zhu
   polynomial partition-rank vs. analytic-rank bound over `ZMod p` (algebraic slice/projection
   lemmas, Galois field extension lifting, and probabilistic union/sampling bounds), combined
   with multilinear polarization and the Gowers/Cauchy-Schwarz bias-to-analytic-rank inequality
   (`d! ≠ 0` in `ZMod p`) to obtain `R δ ≤ C * (1 + log (max 1 δ⁻¹)) ^ (d + 1)`.
3. `p ≤ d` (`Mo373935KL.qualitative_rank_of_prime`): we formalize the Kaufman-Lovett
   (`arXiv:0806.4535v2`) qualitative bias-implies-low-rank theorem over arbitrary prime fields
   via Bogdanov-Viola derivative approximation, well-founded colexicographic strong regularity,
   almost-independence of hypercube evaluations, and region-wise uniformity.
-/

open MvPolynomial (eval eval_C eval_X aeval_C aeval_X totalDegree_mul totalDegree_C totalDegree_add totalDegree_zero totalDegree_finsetSum totalDegree_finsetProd totalDegree_pow totalDegree_monomial_le totalDegree_eq_zero_iff_eq_C pderiv_mul monomial_eq as_sum finSuccEquiv support_eq_empty)
open Finset (univ mem_filter mem_univ sum_congr sum_eq_zero sum_le_sum sum_add_distrib sum_sub_distrib sum_neg_distrib sum_comm mul_sum sum_mul sum_const sum_filter sum_filter_add_sum_filter_not sum_bij card_bij sum_eq_single add_sum_erase ne_of_mem_erase card_univ card_le_card card_le_univ card_image_of_injective card_biUnion card_biUnion_le card_le_card_of_injOn card_product card_erase_of_mem mem_biUnion mem_erase mem_product exists_max_image sum_image sum_attach sum_coe_sort card_eq_zero card_eq_one eq_of_subset_of_card_le insert_erase erase_insert filter_mem_eq_inter univ_inter notMem_erase notMem_empty sum_lt_sum_of_nonempty card_filter_le sum_const_zero mem_range mem_attach mem_symmDiff card_map sum_map image_injective mem_image_of_mem exists_mem_eq_sup ssubset_univ_iff subset_singleton_iff sum_pair single_le_sum prod_congr sum_le_sum_of_subset card_lt_card prod_const card_empty sum_empty sum_insert prod_mul_distrib)
open Fintype (sum_equiv card_fin card_pi sum_prod_type card_congr card_coe equivFinOfCardEq card_prod card_ne_zero card_finset card_fun card_subtype_compl prod_sum)
open Function (update)
open Fin (sum_univ_add exists_succAbove_eq succAbove_ne castSucc_ne_last snoc_last snoc_castSucc cases_zero cases_succ succAboveEmb_apply elim0)
open Complex (ofReal_sum ofReal_pow ofReal_natCast norm_natCast norm_real ofReal_re)
open Real (log_pos log_pow log_nonneg log_le_log)
open ZMod (natCast_zmod_val)
open Equiv (coe_fn_mk)

open scoped BigOperators
open OMA.S_mo_373935
namespace Mo373935
noncomputable def addChar (p : ℕ) (a : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (p : ℂ))
lemma addChar_zero (p : ℕ) : addChar p 0 = 1 := by
  simp [addChar]
lemma addChar_add {p : ℕ} [NeZero p] (a b : ZMod p) :
    addChar p (a + b) = addChar p a * addChar p b := by
  unfold addChar
  rw [← Complex.exp_add]
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hval : ((a + b).val : ℕ) = (a.val + b.val) % p := ZMod.val_add a b
  have hdiv : a.val + b.val = p * ((a.val + b.val) / p) + (a.val + b.val) % p :=
    (Nat.div_add_mod (a.val + b.val) p).symm
  have hcast : ((a.val : ℂ) + (b.val : ℂ)) - ((a + b).val : ℂ) =
      (p : ℂ) * (((a.val + b.val) / p : ℕ) : ℂ) := by
    rw [hval]
    have : ((a.val + b.val : ℕ) : ℂ) =
        (p : ℂ) * (((a.val + b.val) / p : ℕ) : ℂ) + (((a.val + b.val) % p : ℕ) : ℂ) := by
      exact_mod_cast hdiv
    push_cast at this
    linear_combination this
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(((a.val + b.val) / p : ℕ) : ℤ), ?_⟩
  have h1 :
      2 * Real.pi * Complex.I * ((a + b).val : ℂ) / (p : ℂ) -
        (2 * Real.pi * Complex.I * (a.val : ℂ) / (p : ℂ) +
          2 * Real.pi * Complex.I * (b.val : ℂ) / (p : ℂ)) =
      -(2 * Real.pi * Complex.I * (((a.val + b.val) / p : ℕ) : ℂ)) := by
    have hmul :
        2 * Real.pi * Complex.I * (((a + b).val : ℂ) - ((a.val : ℂ) + (b.val : ℂ))) / (p : ℂ) =
        -(2 * Real.pi * Complex.I * (((a.val + b.val) / p : ℕ) : ℂ)) := by
      have : ((a + b).val : ℂ) - ((a.val : ℂ) + (b.val : ℂ)) =
          -((p : ℂ) * (((a.val + b.val) / p : ℕ) : ℂ)) := by
        linear_combination -hcast
      rw [this]
      field_simp [hp]
    linear_combination hmul
  simp only [Int.cast_neg, Int.cast_natCast]
  linear_combination h1
lemma norm_addChar (p : ℕ) (a : ZMod p) : ‖addChar p a‖ = 1 := by
  unfold addChar
  have h : 2 * Real.pi * Complex.I * (a.val : ℂ) / (p : ℂ) =
      ((2 * Real.pi * (a.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]
lemma addChar_neg {p : ℕ} [NeZero p] (a : ZMod p) :
    addChar p (-a) = starRingEnd ℂ (addChar p a) := by
  have h1 : addChar p (-a) * addChar p a = 1 := by
    rw [← addChar_add, neg_add_cancel, addChar_zero]
  have h2 : starRingEnd ℂ (addChar p a) * addChar p a = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_addChar]
    norm_num
  have hne : addChar p a ≠ 0 := by
    intro h0
    have := norm_addChar p a
    rw [h0, norm_zero] at this
    norm_num at this
  exact mul_right_cancel₀ hne (h1.trans h2.symm)
lemma addChar_sub {p : ℕ} [NeZero p] (a b : ZMod p) :
    addChar p (a - b) = addChar p a * starRingEnd ℂ (addChar p b) := by
  rw [sub_eq_add_neg, addChar_add, addChar_neg]
lemma addChar_one_ne_one {p : ℕ} [hp : Fact p.Prime] : addChar p 1 ≠ 1 := by
  unfold addChar
  have hp2 : 2 ≤ p := hp.out.two_le
  have hval : (1 : ZMod p).val = 1 := ZMod.val_one p
  rw [hval]
  intro h
  rw [Complex.exp_eq_one_iff] at h
  rcases h with ⟨k, hk⟩
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hk_im := congrArg Complex.im hk
  have h1 : 2 * Real.pi / (p : ℝ) = (k : ℝ) * (2 * Real.pi) := by
    have hL : (2 * ↑Real.pi * Complex.I * ↑(1 : ℕ) / (p : ℂ)).im = 2 * Real.pi / (p : ℝ) := by
      have : (2 * ↑Real.pi * Complex.I * ↑(1 : ℕ) / (p : ℂ)) =
          ((2 * Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.mul_I_im, ofReal_re]
    have hR : ((k : ℂ) * (2 * ↑Real.pi * Complex.I)).im = (k : ℝ) * (2 * Real.pi) := by
      have : (k : ℂ) * (2 * ↑Real.pi * Complex.I) =
          (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.mul_I_im, ofReal_re]
    rw [hL, hR] at hk_im
    exact hk_im
  have hkp : (k : ℝ) * (p : ℝ) = 1 := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hdiv_eq : (1 / (p : ℝ)) * (2 * Real.pi) = 2 * Real.pi / (p : ℝ) := by ring
    have : (1 / (p : ℝ)) * (2 * Real.pi) = (k : ℝ) * (2 * Real.pi) := hdiv_eq.trans h1
    have hk1 : 1 / (p : ℝ) = (k : ℝ) := mul_right_cancel₀ h2pi this
    field_simp [hppos.ne'] at hk1
    linarith
  have hk_int : k * (p : ℤ) = 1 := by exact_mod_cast hkp
  have hpdvd : (p : ℤ) ∣ 1 := ⟨k, by linarith⟩
  have hp1 : p ∣ 1 := Int.natCast_dvd_natCast.mp hpdvd
  have hle1 : p ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one hp1
  omega
lemma sum_addChar_eq_zero {p : ℕ} [hp : Fact p.Prime] :
    ∑ a : ZMod p, addChar p a = 0 := by
  have hshift : ∑ a : ZMod p, addChar p a = addChar p 1 * ∑ a : ZMod p, addChar p a := by
    rw [mul_sum]
    calc
      ∑ a : ZMod p, addChar p a = ∑ a : ZMod p, addChar p (1 + a) := by
        refine (sum_equiv (Equiv.addLeft (1 : ZMod p)) _ _ (fun _ => rfl)).symm
      _ = ∑ a : ZMod p, addChar p 1 * addChar p a := by
        refine sum_congr rfl fun a _ => addChar_add 1 a
  have hsub : (1 - addChar p 1) * ∑ a : ZMod p, addChar p a = 0 := by
    linear_combination hshift
  have hne : (1 : ℂ) - addChar p 1 ≠ 0 := sub_ne_zero.mpr addChar_one_ne_one.symm
  exact (mul_eq_zero.mp hsub).resolve_left hne
lemma sum_addChar_mul {p : ℕ} [hp : Fact p.Prime] (c : ZMod p) :
    ∑ a : ZMod p, addChar p (a * c) = if c = 0 then (p : ℂ) else 0 := by
  split_ifs with hc
  · subst hc
    simp [addChar_zero]
  · let e : ZMod p ≃ ZMod p := Equiv.mulRight₀ c hc
    have : ∑ a : ZMod p, addChar p (a * c) = ∑ b : ZMod p, addChar p b :=
      sum_equiv e _ _ (fun _ => rfl)
    rw [this, sum_addChar_eq_zero]
lemma norm_addChar_sub_one_ge {p : ℕ} [hp : Fact p.Prime] {c : ZMod p} (hc : c ≠ 0) :
    (4 : ℝ) / (p : ℝ) ≤ ‖addChar p c - 1‖ := by
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
  have hval_pos : 1 ≤ c.val := by
    have hne : c.val ≠ 0 := fun h0 => hc ((ZMod.val_eq_zero c).mp h0)
    omega
  have hval_lt : c.val < p := c.val_lt
  set θ : ℝ := Real.pi * (c.val : ℝ) / (p : ℝ) with hθ_def
  have hθ_pos : 0 < θ := by
    have : (0 : ℝ) < (c.val : ℝ) := by exact_mod_cast hval_pos
    positivity
  have hθ_lt : θ < Real.pi := by
    have h1 : (c.val : ℝ) < (p : ℝ) := by exact_mod_cast hval_lt
    have : (c.val : ℝ) / (p : ℝ) < 1 := (div_lt_one hppos).mpr h1
    rw [hθ_def, mul_div_assoc]
    nlinarith [Real.pi_pos]
  have hnorm : ‖addChar p c - 1‖ = 2 * Real.sin θ := by
    have hexp : addChar p c = Complex.exp ((2 * θ : ℝ) * Complex.I) := by
      unfold addChar
      congr 1
      rw [hθ_def]
      push_cast
      ring
    rw [hexp]
    have hfac : Complex.exp ((2 * θ : ℝ) * Complex.I) - 1 =
        Complex.exp ((θ : ℝ) * Complex.I) *
          (Complex.exp ((θ : ℝ) * Complex.I) - Complex.exp (-(θ : ℝ) * Complex.I)) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      have h1 : ((θ : ℝ) : ℂ) * Complex.I + ((θ : ℝ) : ℂ) * Complex.I =
          ((2 * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have h2 : ((θ : ℝ) : ℂ) * Complex.I + -((θ : ℝ) : ℂ) * Complex.I = 0 := by ring
      rw [h1, h2, Complex.exp_zero]
    have hsin : Complex.exp ((θ : ℝ) * Complex.I) - Complex.exp (-(θ : ℝ) * Complex.I) =
        ((2 * Real.sin θ : ℝ) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, show -((θ : ℝ) : ℂ) * Complex.I = ((-(θ : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I]
      push_cast
      rw [Complex.cos_neg, Complex.sin_neg]
      ring
    rw [hfac, hsin, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul,
      Complex.norm_I, mul_one, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt])]
  rw [hnorm]
  have hsin_lb : Real.sin (Real.pi / (p : ℝ)) ≤ Real.sin θ := by
    by_cases hhalf : θ ≤ Real.pi / 2
    · apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · linarith [Real.pi_pos, div_pos Real.pi_pos hppos]
      · exact hhalf
      · rw [hθ_def]
        have h1 : (1 : ℝ) ≤ (c.val : ℝ) := by exact_mod_cast hval_pos
        nlinarith [div_pos Real.pi_pos hppos,
          show Real.pi * (c.val : ℝ) / (p : ℝ) = (Real.pi / (p : ℝ)) * (c.val : ℝ) by ring]
    · push Not at hhalf
      rw [← Real.sin_pi_sub θ]
      apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · linarith [Real.pi_pos, div_pos Real.pi_pos hppos]
      · linarith
      · rw [hθ_def]
        have h1 : (c.val : ℝ) ≤ (p : ℝ) - 1 := by
          have : c.val + 1 ≤ p := hval_lt
          have : (c.val : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast this
          linarith
        have hsub : Real.pi - Real.pi * (c.val : ℝ) / (p : ℝ) =
            Real.pi * ((p : ℝ) - (c.val : ℝ)) / (p : ℝ) := by field_simp [hppos.ne']
        rw [hsub]
        have : (1 : ℝ) ≤ (p : ℝ) - (c.val : ℝ) := by linarith
        nlinarith [div_pos Real.pi_pos hppos,
          show Real.pi * ((p : ℝ) - (c.val : ℝ)) / (p : ℝ) =
            (Real.pi / (p : ℝ)) * ((p : ℝ) - (c.val : ℝ)) by ring]
  have hpi_div_le : Real.pi / (p : ℝ) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hp2
  have hlin : (2 / Real.pi) * (Real.pi / (p : ℝ)) ≤ Real.sin (Real.pi / (p : ℝ)) :=
    Real.mul_le_sin (div_nonneg Real.pi_pos.le hppos.le) hpi_div_le
  have hcalc : (2 / Real.pi) * (Real.pi / (p : ℝ)) = 2 / (p : ℝ) := by
    field_simp [Real.pi_pos.ne']
  have h4 : (4 : ℝ) / (p : ℝ) = 2 * (2 / (p : ℝ)) := by ring
  linarith
noncomputable def bias {p : ℕ} {α : Type*} [Fintype α] (f : α → ZMod p) : ℝ :=
  ‖((Fintype.card α : ℂ)⁻¹) * ∑ x : α, addChar p (f x)‖
lemma bias_nonneg {p : ℕ} {α : Type*} [Fintype α] (f : α → ZMod p) : 0 ≤ bias f :=
  norm_nonneg _
lemma bias_le_one {p : ℕ} {α : Type*} [Fintype α] [Nonempty α] (f : α → ZMod p) :
    bias f ≤ 1 := by
  unfold bias
  rw [norm_mul, norm_inv, norm_natCast]
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  calc
    (Fintype.card α : ℝ)⁻¹ * ‖∑ x : α, addChar p (f x)‖
        ≤ (Fintype.card α : ℝ)⁻¹ * ∑ x : α, ‖addChar p (f x)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = (Fintype.card α : ℝ)⁻¹ * (Fintype.card α : ℝ) := by
      simp [norm_addChar]
    _ = 1 := inv_mul_cancel₀ hcard.ne'
lemma bias_eq_div {p : ℕ} {α : Type*} [Fintype α] (f : α → ZMod p) :
    bias f = ‖∑ x : α, addChar p (f x)‖ / (Fintype.card α : ℝ) := by
  unfold bias
  rw [norm_mul, norm_inv, norm_natCast, div_eq_inv_mul]
lemma fourier_fibre_count {p : ℕ} [hp : Fact p.Prime] {α : Type*} [Fintype α]
    (f : α → ZMod p) (c : ZMod p) :
    ((univ.filter (fun x : α => f x = c)).card : ℂ) =
      (p : ℂ)⁻¹ * ∑ a : ZMod p, addChar p (-(a * c)) * ∑ x : α, addChar p (a * f x) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hsum :
      ∑ a : ZMod p, addChar p (-(a * c)) * ∑ x : α, addChar p (a * f x) =
      ∑ x : α, ∑ a : ZMod p, addChar p (a * (f x - c)) := by
    calc
      ∑ a : ZMod p, addChar p (-(a * c)) * ∑ x : α, addChar p (a * f x)
          = ∑ a : ZMod p, ∑ x : α, addChar p (-(a * c)) * addChar p (a * f x) := by
        refine sum_congr rfl fun a _ => mul_sum _ _ _
      _ = ∑ x : α, ∑ a : ZMod p, addChar p (-(a * c)) * addChar p (a * f x) :=
        sum_comm
      _ = ∑ x : α, ∑ a : ZMod p, addChar p (a * (f x - c)) := by
        refine sum_congr rfl fun x _ => sum_congr rfl fun a _ => ?_
        rw [← addChar_add]
        congr 1
        ring
  rw [hsum]
  have hinner :
      ∑ x : α, ∑ a : ZMod p, addChar p (a * (f x - c)) =
      (p : ℂ) * ((univ.filter (fun x : α => f x = c)).card : ℂ) := by
    have : ∀ x : α, ∑ a : ZMod p, addChar p (a * (f x - c)) =
        if f x = c then (p : ℂ) else 0 := by
      intro x
      simp only [sum_addChar_mul, sub_eq_zero]
    simp_rw [this]
    rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
  rw [hinner]
  field_simp [hp0]
lemma not_isEquidistributed_imp_exists_bias {p n : ℕ} [hp : Fact p.Prime] (hn : 0 < n)
    {P : MvPolynomial (Fin n) (ZMod p)} {δ : ℝ} (hδ : 0 < δ)
    (hnot : ¬IsEquidistributed P δ) :
    ∃ a : ZMod p, a ≠ 0 ∧
      δ / (p : ℝ) < bias (fun x : Fin n → ZMod p => eval x (MvPolynomial.C a * P)) := by
  unfold IsEquidistributed at hnot
  push Not at hnot
  rcases hnot with ⟨c, hc⟩
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hcard : (Fintype.card (Fin n → ZMod p) : ℝ) = (p : ℝ) ^ n := by
    simp [card_pi, ZMod.card]
  have hpow : (p : ℝ) ^ n = (p : ℝ) * (p : ℝ) ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ']
  have hdiff :
      ((univ.filter (fun x => eval x P = c)).card : ℂ) -
        ((p : ℂ) ^ (n - 1)) =
      (p : ℂ)⁻¹ * ∑ a ∈ univ.erase (0 : ZMod p),
        addChar p (-(a * c)) * ∑ x : Fin n → ZMod p, addChar p (a * eval x P) := by
    rw [fourier_fibre_count]
    rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p))]
    simp only [zero_mul, neg_zero, addChar_zero, one_mul, sum_const, card_univ,
      card_pi, ZMod.card, prod_const, card_fin, nsmul_eq_mul]
    push_cast
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hpowC : (p : ℂ) ^ n = (p : ℂ) * (p : ℂ) ^ (n - 1) := by
      cases n with
      | zero => omega
      | succ m => simp [pow_succ']
    rw [mul_add, hpowC, mul_one, ← mul_assoc, inv_mul_cancel₀ hp0, one_mul, add_sub_cancel_left]
  have hnorm_le :
      |((univ.filter (fun x => eval x P = c)).card : ℝ) -
          (p : ℝ) ^ (n - 1)| ≤
      (p : ℝ) ^ (n - 1) * ∑ a ∈ univ.erase (0 : ZMod p),
        bias (fun x : Fin n → ZMod p => eval x (MvPolynomial.C a * P)) := by
    have hcast :
        |((univ.filter (fun x => eval x P = c)).card : ℝ) -
            (p : ℝ) ^ (n - 1)| =
        ‖((univ.filter (fun x => eval x P = c)).card : ℂ) -
            (p : ℂ) ^ (n - 1)‖ := by
      have hof : ((((univ.filter (fun x => eval x P = c)).card : ℝ) -
          (p : ℝ) ^ (n - 1) : ℝ) : ℂ) =
          ((univ.filter (fun x => eval x P = c)).card : ℂ) -
            (p : ℂ) ^ (n - 1) := by
        rw [Complex.ofReal_sub, ofReal_natCast, ofReal_pow, ofReal_natCast]
      rw [← hof, norm_real, Real.norm_eq_abs]
    rw [hcast, hdiff, norm_mul, norm_inv, norm_natCast]
    calc
      (p : ℝ)⁻¹ * ‖∑ a ∈ univ.erase (0 : ZMod p),
          addChar p (-(a * c)) *
            ∑ x : Fin n → ZMod p, addChar p (a * eval x P)‖
          ≤ (p : ℝ)⁻¹ * ∑ a ∈ univ.erase (0 : ZMod p),
            ‖addChar p (-(a * c)) *
              ∑ x : Fin n → ZMod p, addChar p (a * eval x P)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = (p : ℝ)⁻¹ * ∑ a ∈ univ.erase (0 : ZMod p),
            (p : ℝ) ^ n *
              bias (fun x : Fin n → ZMod p =>
                eval x (MvPolynomial.C a * P)) := by
        congr 1
        refine sum_congr rfl fun a _ => ?_
        rw [norm_mul, norm_addChar, one_mul, bias_eq_div, hcard]
        have heval : ∀ x : Fin n → ZMod p,
            eval x (MvPolynomial.C a * P) = a * eval x P := by
          intro x; simp
        simp_rw [heval]
        have hpn : (p : ℝ) ^ n ≠ 0 := pow_ne_zero n hppos.ne'
        field_simp [hpn]
      _ = (p : ℝ) ^ (n - 1) * ∑ a ∈ univ.erase (0 : ZMod p),
            bias (fun x : Fin n → ZMod p =>
              eval x (MvPolynomial.C a * P)) := by
        rw [← mul_sum, hpow]
        field_simp [hppos.ne']
  have hsum_gt :
      δ < ∑ a ∈ univ.erase (0 : ZMod p),
        bias (fun x : Fin n → ZMod p => eval x (MvPolynomial.C a * P)) := by
    have hpow_pos : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by positivity
    nlinarith
  by_contra hall
  push Not at hall
  have hle :
      ∑ a ∈ univ.erase (0 : ZMod p),
        bias (fun x : Fin n → ZMod p => eval x (MvPolynomial.C a * P)) ≤
      ((univ.erase (0 : ZMod p)).card : ℝ) * (δ / (p : ℝ)) := by
    calc
      ∑ a ∈ univ.erase (0 : ZMod p),
          bias (fun x : Fin n → ZMod p => eval x (MvPolynomial.C a * P))
          ≤ ∑ _a ∈ univ.erase (0 : ZMod p), (δ / (p : ℝ)) := by
        refine sum_le_sum fun a ha => hall a (ne_of_mem_erase ha)
      _ = ((univ.erase (0 : ZMod p)).card : ℝ) * (δ / (p : ℝ)) := by
        rw [sum_const, nsmul_eq_mul]
  have hcard_er : ((univ.erase (0 : ZMod p)).card : ℝ) ≤ (p : ℝ) := by
    have : (univ.erase (0 : ZMod p)).card ≤ Fintype.card (ZMod p) :=
      card_le_univ _
    have h2 : ((univ.erase (0 : ZMod p)).card : ℝ) ≤ (Fintype.card (ZMod p) : ℝ) :=
      Nat.cast_le.mpr this
    simp only [ZMod.card] at h2
    exact h2
  have hprod : ((univ.erase (0 : ZMod p)).card : ℝ) * (δ / (p : ℝ)) ≤ δ := by
    calc
      ((univ.erase (0 : ZMod p)).card : ℝ) * (δ / (p : ℝ))
          ≤ (p : ℝ) * (δ / (p : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard_er (by positivity)
      _ = δ := mul_div_cancel₀ δ hppos.ne'
  linarith
lemma hasRankAtMost_C_mul_iff {p n d r : ℕ} [hp : Fact p.Prime] {a : ZMod p} (ha : a ≠ 0)
    (P : MvPolynomial (Fin n) (ZMod p)) :
    HasRankAtMost (MvPolynomial.C a * P) d r ↔ HasRankAtMost P d r := by
  constructor
  · rintro ⟨s, hs, Q, B, hdeg, hB⟩
    refine ⟨s, hs, Q, fun v => a⁻¹ * B v, hdeg, fun x => ?_⟩
    have hx := hB x
    simp only [map_mul, eval_C] at hx
    calc
      eval x P = a⁻¹ * (a * eval x P) := by
        rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      _ = a⁻¹ * B (fun i => eval x (Q i)) := by rw [hx]
  · rintro ⟨s, hs, Q, B, hdeg, hB⟩
    refine ⟨s, hs, Q, fun v => a * B v, hdeg, fun x => ?_⟩
    simp only [map_mul, eval_C, hB x]
lemma isEquidistributed_of_ge_p {p n : ℕ} [hp : Fact p.Prime] (hn : 0 < n)
    (P : MvPolynomial (Fin n) (ZMod p)) {δ : ℝ} (hδ : (p : ℝ) ≤ δ) :
    IsEquidistributed P δ := by
  intro c
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hpow_pos : (0 : ℝ) ≤ (p : ℝ) ^ (n - 1) := by positivity
  have hcard_le : ((univ.filter (fun x : Fin n → ZMod p =>
      eval x P = c)).card : ℝ) ≤ (p : ℝ) ^ n := by
    have h1 : (univ.filter (fun x : Fin n → ZMod p =>
        eval x P = c)).card ≤ Fintype.card (Fin n → ZMod p) :=
      card_le_univ _
    simpa [card_pi, ZMod.card] using (Nat.cast_le (α := ℝ)).mpr h1
  have hpow : (p : ℝ) ^ n = (p : ℝ) * (p : ℝ) ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ']
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_lt.le
  rw [abs_le]
  constructor
  · nlinarith [Nat.cast_nonneg (α := ℝ)
      (univ.filter (fun x : Fin n → ZMod p => eval x P = c)).card]
  · nlinarith
lemma isEquidistributed_of_totalDegree_one {p n : ℕ} [hp : Fact p.Prime] (hn : 0 < n)
    {P : MvPolynomial (Fin n) (ZMod p)} (hdeg : P.totalDegree = 1) {δ : ℝ} (hδ : 0 < δ) :
    IsEquidistributed P δ := by
  have hex : ∃ s ∈ P.support, s.sum (fun _ e => e) = 1 := by
    have hne : P.support.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, support_eq_empty] at h
      subst h
      simp at hdeg
    obtain ⟨s, hs, hmax⟩ := exists_mem_eq_sup P.support hne
      (fun s : Fin n →₀ ℕ => s.sum (fun _ e => e))
    refine ⟨s, hs, ?_⟩
    rw [← hdeg, MvPolynomial.totalDegree]
    exact hmax.symm
  rcases hex with ⟨s₀, hs₀, hs₀_sum⟩
  have hex_i : ∃ i₀ : Fin n, s₀ = Finsupp.single i₀ 1 := by
    have hne : s₀.support.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at h
      subst h
      simp at hs₀_sum
    obtain ⟨i₀, hi₀⟩ := hne
    have hval : s₀ i₀ = 1 := by
      have hge : 1 ≤ s₀ i₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀)
      have hle : s₀ i₀ ≤ s₀.sum (fun _ e => e) :=
        single_le_sum (f := fun i => s₀ i) (fun _ _ => Nat.zero_le _) hi₀
      omega
    refine ⟨i₀, ?_⟩
    ext i
    by_cases hi : i = i₀
    · subst hi; simp [hval]
    · simp only [Finsupp.single_eq_of_ne hi]
      by_contra hne0
      have hi_mem : i ∈ s₀.support := Finsupp.mem_support_iff.mpr hne0
      have h2 : s₀ i + s₀ i₀ ≤ s₀.sum (fun _ e => e) := by
        have hsub : ({i, i₀} : Finset (Fin n)) ⊆ s₀.support := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> assumption
        calc
          s₀ i + s₀ i₀ = ∑ j ∈ ({i, i₀} : Finset (Fin n)), s₀ j := by
            rw [sum_pair hi]
          _ ≤ ∑ j ∈ s₀.support, s₀ j := sum_le_sum_of_subset hsub
      have hge1 : 1 ≤ s₀ i := Nat.pos_of_ne_zero hne0
      omega
  rcases hex_i with ⟨i₀, rfl⟩
  set c₀ : ZMod p := MvPolynomial.coeff (Finsupp.single i₀ 1) P
  have hc₀ : c₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hs₀
  have hdecomp : ∃ R : (Fin n → ZMod p) → ZMod p,
      (∀ x v, R (update x i₀ v) = R x) ∧
      ∀ x, eval x P = c₀ * x i₀ + R x := by
    refine ⟨fun x => eval (update x i₀ 0) P, ?_, ?_⟩
    · intro x v
      simp only [Function.update_idem]
    · intro x
      dsimp only
      rw [as_sum P, map_sum, map_sum]
      simp only [MvPolynomial.eval_monomial, Finsupp.prod]
      have hterm : ∀ s ∈ P.support,
          MvPolynomial.coeff s P * ∏ i ∈ s.support, x i ^ s i =
          (if s = Finsupp.single i₀ 1 then c₀ * x i₀ else 0) +
          MvPolynomial.coeff s P * ∏ i ∈ s.support, (update x i₀ 0) i ^ s i := by
        intro s hs
        have hle1 : s.sum (fun _ e => e) ≤ 1 := by
          rw [← hdeg]
          exact Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum (fun _ e => e)) hs
        by_cases hs1 : s = Finsupp.single i₀ 1
        · subst hs1
          simp [c₀]
        · rw [if_neg hs1, zero_add]
          congr 1
          refine prod_congr rfl fun i hi => ?_
          have hne : i ≠ i₀ := by
            intro heq
            have hi' : i₀ ∈ s.support := heq ▸ hi
            have hge1 : 1 ≤ s i₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi')
            have hle' : s i₀ ≤ s.sum (fun _ e => e) :=
              single_le_sum (f := fun j => s j) (fun _ _ => Nat.zero_le _) hi'
            have hs_i0 : s i₀ = 1 := by omega
            apply hs1
            ext j
            by_cases hj : j = i₀
            · subst hj; simp [hs_i0]
            · simp only [Finsupp.single_eq_of_ne hj]
              by_contra hne0
              have hj_mem : j ∈ s.support := Finsupp.mem_support_iff.mpr hne0
              have hsub : ({j, i₀} : Finset (Fin n)) ⊆ s.support := by
                intro k hk
                simp only [Finset.mem_insert, Finset.mem_singleton] at hk
                rcases hk with rfl | rfl
                · exact hj_mem
                · exact hi'
              have h2 : s j + s i₀ ≤ s.sum (fun _ e => e) := by
                calc
                  s j + s i₀ = ∑ k ∈ ({j, i₀} : Finset (Fin n)), s k := by
                    rw [sum_pair hj]
                  _ ≤ ∑ k ∈ s.support, s k := sum_le_sum_of_subset hsub
              have : 1 ≤ s j := Nat.pos_of_ne_zero hne0
              omega
          simp [update, hne]
      calc
        ∑ s ∈ P.support, MvPolynomial.coeff s P * ∏ i ∈ s.support, x i ^ s i
            = ∑ s ∈ P.support, ((if s = Finsupp.single i₀ 1 then c₀ * x i₀ else 0) +
                MvPolynomial.coeff s P * ∏ i ∈ s.support, (update x i₀ 0) i ^ s i) :=
          sum_congr rfl hterm
        _ = (∑ s ∈ P.support, if s = Finsupp.single i₀ 1 then c₀ * x i₀ else 0) +
              ∑ s ∈ P.support, MvPolynomial.coeff s P *
                ∏ i ∈ s.support, (update x i₀ 0) i ^ s i :=
          sum_add_distrib
        _ = c₀ * x i₀ + ∑ s ∈ P.support, MvPolynomial.coeff s P *
                ∏ i ∈ s.support, (update x i₀ 0) i ^ s i := by
          simp [hs₀]
  rcases hdecomp with ⟨R, hR_ind, hR_eq⟩
  have hsum_zero : ∀ a : ZMod p, a ≠ 0 →
      ∑ x : Fin n → ZMod p, addChar p (a * eval x P) = 0 := by
    intro a ha
    have hshift :
        ∑ x : Fin n → ZMod p, addChar p (a * eval x P) =
        addChar p (a * c₀) *
          ∑ x : Fin n → ZMod p, addChar p (a * eval x P) := by
      rw [mul_sum]
      let e : (Fin n → ZMod p) ≃ (Fin n → ZMod p) :=
        { toFun := fun x => update x i₀ (x i₀ + 1)
          invFun := fun x => update x i₀ (x i₀ - 1)
          left_inv := fun x => by ext j; by_cases hj : j = i₀ <;> simp [update, hj]
          right_inv := fun x => by ext j; by_cases hj : j = i₀ <;> simp [update, hj] }
      calc
        ∑ x : Fin n → ZMod p, addChar p (a * eval x P)
            = ∑ x : Fin n → ZMod p, addChar p (a * eval (e x) P) :=
          (sum_equiv e _ _ (fun _ => rfl)).symm
        _ = ∑ x : Fin n → ZMod p, addChar p (a * c₀) * addChar p (a * eval x P) := by
          refine sum_congr rfl fun x _ => ?_
          rw [← addChar_add]
          congr 1
          rw [hR_eq (e x), hR_eq x]
          have h1 : e x i₀ = x i₀ + 1 := by simp [e]
          have h2 : R (e x) = R x := hR_ind x (x i₀ + 1)
          rw [h1, h2]
          ring
    have hac : a * c₀ ≠ 0 := mul_ne_zero ha hc₀
    have hne1 : addChar p (a * c₀) ≠ 1 := by
      intro h1
      have hpow_sum : ∑ k : ZMod p, addChar p (k * (a * c₀)) = (p : ℂ) := by
        have hk : ∀ k : ZMod p, addChar p (k * (a * c₀)) = 1 := by
          intro k
          have : k = (k.val : ZMod p) := (natCast_zmod_val k).symm
          rw [this]
          clear this
          induction k.val with
          | zero => simp [addChar_zero]
          | succ m ih =>
            push_cast
            rw [add_mul, one_mul, addChar_add, ih, h1, one_mul]
        simp [hk]
      rw [sum_addChar_mul, if_neg hac] at hpow_sum
      exact (Nat.cast_ne_zero.mpr hp.out.ne_zero) hpow_sum.symm
    have hsub : (1 - addChar p (a * c₀)) *
        ∑ x : Fin n → ZMod p, addChar p (a * eval x P) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne1.symm)
  intro c
  have hfib : ((univ.filter (fun x => eval x P = c)).card : ℂ) =
      (p : ℂ) ^ (n - 1) := by
    rw [fourier_fibre_count]
    rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p))]
    have hrest : ∑ a ∈ univ.erase (0 : ZMod p),
        addChar p (-(a * c)) * ∑ x : Fin n → ZMod p, addChar p (a * eval x P) = 0 := by
      refine sum_eq_zero fun a ha => ?_
      rw [hsum_zero a (ne_of_mem_erase ha), mul_zero]
    rw [hrest, add_zero]
    simp only [zero_mul, neg_zero, addChar_zero, one_mul, sum_const, card_univ,
      card_pi, ZMod.card, prod_const, card_fin, nsmul_eq_mul]
    push_cast
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hpowC : (p : ℂ) ^ n = (p : ℂ) * (p : ℂ) ^ (n - 1) := by
      cases n with
      | zero => omega
      | succ m => simp [pow_succ']
    rw [hpowC]
    field_simp [hp0]
  have hfibR : ((univ.filter (fun x => eval x P = c)).card : ℝ) =
      (p : ℝ) ^ (n - 1) := by
    have := congrArg Complex.re hfib
    have hL : (((univ.filter (fun x => eval x P = c)).card : ℂ)).re =
        ((univ.filter (fun x => eval x P = c)).card : ℝ) := by simp
    have hR : ((p : ℂ) ^ (n - 1)).re = (p : ℝ) ^ (n - 1) := by
      rw [← ofReal_natCast, ← ofReal_pow, ofReal_re]
    rw [hL, hR] at this
    exact this
  rw [hfibR, sub_self, abs_zero]
  positivity
lemma bias_sq_le_deriv {p : ℕ} [NeZero p] {α β : Type*} [AddCommGroup α]
    [Fintype α] [Fintype β] (h : α × β → ZMod p) :
    (bias h) ^ 2 ≤ bias (fun t : (α × β) × α => h (t.1.1, t.1.2) - h (t.1.1 + t.2, t.1.2)) := by
  by_cases hα : IsEmpty α
  · simp [bias]
  by_cases hβ : IsEmpty β
  · simp [bias]
  have : Nonempty α := not_isEmpty_iff.mp hα
  have : Nonempty β := not_isEmpty_iff.mp hβ
  have ha_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
  have hb_pos : (0 : ℝ) < (Fintype.card β : ℝ) := by exact_mod_cast Fintype.card_pos (α := β)
  have htriple :
      ∑ t : (α × β) × α, addChar p (h (t.1.1, t.1.2) - h (t.1.1 + t.2, t.1.2)) =
      ((∑ y : β, ‖∑ x : α, addChar p (h (x, y))‖ ^ 2 : ℝ) : ℂ) := by
    calc
      ∑ t : (α × β) × α, addChar p (h (t.1.1, t.1.2) - h (t.1.1 + t.2, t.1.2))
          = ∑ xy : α × β, ∑ z : α, addChar p (h (xy.1, xy.2) - h (xy.1 + z, xy.2)) :=
        sum_prod_type _
      _ = ∑ x : α, ∑ y : β, ∑ z : α, addChar p (h (x, y) - h (x + z, y)) :=
        sum_prod_type _
      _ = ∑ y : β, ∑ x : α, ∑ z : α, addChar p (h (x, y) - h (x + z, y)) :=
        sum_comm
      _ = ∑ y : β, (∑ x : α, addChar p (h (x, y))) *
            starRingEnd ℂ (∑ x' : α, addChar p (h (x', y))) := by
        refine sum_congr rfl fun y _ => ?_
        rw [map_sum, sum_mul]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        calc
          ∑ z : α, addChar p (h (x, y) - h (x + z, y))
              = ∑ x' : α, addChar p (h (x, y) - h (x', y)) :=
            sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
          _ = ∑ x' : α, addChar p (h (x, y)) * starRingEnd ℂ (addChar p (h (x', y))) :=
            sum_congr rfl fun x' _ => addChar_sub _ _
      _ = ((∑ y : β, ‖∑ x : α, addChar p (h (x, y))‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        refine sum_congr rfl fun y _ => ?_
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        norm_cast
  have hnorm_triple :
      ‖∑ t : (α × β) × α, addChar p (h (t.1.1, t.1.2) - h (t.1.1 + t.2, t.1.2))‖ =
      ∑ y : β, ‖∑ x : α, addChar p (h (x, y))‖ ^ 2 := by
    rw [htriple, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun y _ => sq_nonneg _)]
  have hcs :
      ‖∑ xy : α × β, addChar p (h xy)‖ ^ 2 ≤
      (Fintype.card β : ℝ) * ∑ y : β, ‖∑ x : α, addChar p (h (x, y))‖ ^ 2 := by
    have h1 : ‖∑ xy : α × β, addChar p (h xy)‖ ≤ ∑ y : β, ‖∑ x : α, addChar p (h (x, y))‖ := by
      rw [sum_prod_type, sum_comm]
      exact norm_sum_le _ _
    have h2 : (∑ y : β, ‖∑ x : α, addChar p (h (x, y))‖) ^ 2 ≤
        (Fintype.card β : ℝ) * ∑ y : β, ‖∑ x : α, addChar p (h (x, y))‖ ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := univ)
        (f := fun y : β => ‖∑ x : α, addChar p (h (x, y))‖)
      simpa using this
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  rw [bias_eq_div, bias_eq_div, hnorm_triple]
  simp only [card_prod, Nat.cast_mul]
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith
noncomputable def polyDeriv {K : Type*} [CommRing K] {n : ℕ}
    (a : Fin n → K) (P : MvPolynomial (Fin n) K) : MvPolynomial (Fin n) K :=
  MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (a i)) P - P
lemma eval_polyDeriv {K : Type*} [CommRing K] {n : ℕ}
    (a x : Fin n → K) (P : MvPolynomial (Fin n) K) :
    eval x (polyDeriv a P) =
      eval (x + a) P - eval x P := by
  unfold polyDeriv
  rw [map_sub]
  congr 1
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, map_add, eval_X, eval_C,
      Pi.add_apply] at hp ⊢
    rw [hp]
lemma totalDegree_polyDeriv_le {K : Type*} [CommRing K] {n d : ℕ}
    (a : Fin n → K) {P : MvPolynomial (Fin n) K} (hdeg : P.totalDegree ≤ d + 1) :
    (polyDeriv a P).totalDegree ≤ d := by
  unfold polyDeriv
  rw [as_sum P, map_sum, ← sum_sub_distrib]
  refine (totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro s hs
  have hs_le : s.sum (fun _ e => e) ≤ d + 1 :=
    (Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum (fun _ e => e)) hs).trans hdeg
  have hmon : MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (a i))
        (MvPolynomial.monomial s (MvPolynomial.coeff s P)) -
      MvPolynomial.monomial s (MvPolynomial.coeff s P) =
      MvPolynomial.C (MvPolynomial.coeff s P) *
        (∏ i ∈ s.support, (MvPolynomial.X i + MvPolynomial.C (a i)) ^ s i -
          ∏ i ∈ s.support, (MvPolynomial.X i) ^ s i) := by
    rw [monomial_eq, map_mul, aeval_C, Finsupp.prod, map_prod]
    simp only [map_pow, aeval_X, mul_sub]
    rfl
  rw [hmon]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  have hdeg_X : ∀ j : Fin n,
      (MvPolynomial.X j : MvPolynomial (Fin n) K).totalDegree ≤ 1 := by
    intro j
    rw [MvPolynomial.X]
    exact (totalDegree_monomial_le (Finsupp.single j 1) (1 : K)).trans (by simp)
  have hdeg_XC : ∀ j : Fin n,
      (MvPolynomial.X j + MvPolynomial.C (a j) : MvPolynomial (Fin n) K).totalDegree ≤ 1 := by
    intro j
    refine (totalDegree_add _ _).trans (max_le (hdeg_X j) ?_)
    rw [totalDegree_C]; exact Nat.zero_le 1
  have hprod : ∀ (S : Finset (Fin n)) (e : Fin n → ℕ),
      (∏ i ∈ S, (MvPolynomial.X i + MvPolynomial.C (a i)) ^ e i -
        ∏ i ∈ S, (MvPolynomial.X i) ^ e i).totalDegree ≤ (∑ i ∈ S, e i) - 1 := by
    intro S e
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj, sum_insert hj]
      set A := (MvPolynomial.X j + MvPolynomial.C (a j)) ^ e j
      set B := (MvPolynomial.X j : MvPolynomial (Fin n) K) ^ e j
      set U := ∏ i ∈ S, (MvPolynomial.X i + MvPolynomial.C (a i)) ^ e i
      set V := ∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) K) ^ e i
      have hsplit : A * U - B * V = (A - B) * U + B * (U - V) := by ring
      rw [hsplit]
      have hdeg_A : A.totalDegree ≤ e j := by
        refine (totalDegree_pow _ _).trans ?_
        exact (Nat.mul_le_mul_left (e j) (hdeg_XC j)).trans (by simp)
      have hdeg_B : B.totalDegree ≤ e j := by
        refine (totalDegree_pow _ _).trans ?_
        exact (Nat.mul_le_mul_left (e j) (hdeg_X j)).trans (by simp)
      have hdeg_U : U.totalDegree ≤ ∑ i ∈ S, e i := by
        refine (totalDegree_finsetProd _ _).trans ?_
        refine sum_le_sum fun i _ => ?_
        refine (totalDegree_pow _ _).trans ?_
        exact (Nat.mul_le_mul_left (e i) (hdeg_XC i)).trans (by simp)
      have hdeg_AB : (A - B).totalDegree ≤ e j - 1 := by
        dsimp only [A, B]
        clear A B U V hsplit hdeg_A hdeg_B hdeg_U ih
        induction (e j) with
        | zero => simp
        | succ m ihm =>
          have hstep :
              (MvPolynomial.X j + MvPolynomial.C (a j)) ^ (m + 1) - (MvPolynomial.X j) ^ (m + 1) =
              MvPolynomial.X j *
                ((MvPolynomial.X j + MvPolynomial.C (a j)) ^ m - (MvPolynomial.X j) ^ m) +
              MvPolynomial.C (a j) * (MvPolynomial.X j + MvPolynomial.C (a j)) ^ m := by
            rw [pow_succ', pow_succ']; ring
          rw [hstep]
          refine (totalDegree_add _ _).trans (max_le ?_ ?_)
          · cases m with
            | zero =>
              have h0 : ((MvPolynomial.X j + MvPolynomial.C (a j)) ^ 0 - (MvPolynomial.X j) ^ 0 :
                  MvPolynomial (Fin n) K) = 0 := by simp
              rw [h0, mul_zero, totalDegree_zero]
            | succ m' =>
              refine (totalDegree_mul _ _).trans ?_
              have hX : (MvPolynomial.X j : MvPolynomial (Fin n) K).totalDegree ≤ 1 := hdeg_X j
              omega
          · refine (totalDegree_mul _ _).trans ?_
            rw [totalDegree_C, zero_add]
            refine (totalDegree_pow _ _).trans ?_
            exact (Nat.mul_le_mul_left m (hdeg_XC j)).trans (by simp)
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · by_cases hej : e j = 0
        · simp [A, B, hej]
        · refine (totalDegree_mul _ _).trans ?_
          omega
      · by_cases hsumS : ∑ i ∈ S, e i = 0
        · have hUeq : U = V := by
            refine prod_congr rfl fun i hi => ?_
            have hei : e i = 0 := by
              have := single_le_sum (f := e) (fun _ _ => Nat.zero_le _) hi
              omega
            simp [hei]
          simp [hUeq]
        · refine (totalDegree_mul _ _).trans ?_
          omega
  exact (hprod s.support s).trans (by
    change s.sum (fun _ e => e) - 1 ≤ d
    omega)
lemma sum_finset_fin_succ {M : Type*} [AddCommMonoid M] {d : ℕ}
    (f : Finset (Fin (d + 1)) → M) :
    ∑ S : Finset (Fin (d + 1)), f S =
      ∑ T : Finset (Fin d), f (T.map Fin.castSuccEmb) +
      ∑ T : Finset (Fin d), f (insert (Fin.last d) (T.map Fin.castSuccEmb)) := by
  let e : Finset (Fin d) ⊕ Finset (Fin d) ≃ Finset (Fin (d + 1)) :=
    { toFun := Sum.elim (fun T => T.map Fin.castSuccEmb)
        (fun T => insert (Fin.last d) (T.map Fin.castSuccEmb))
      invFun := fun S =>
        if Fin.last d ∈ S then
          Sum.inr (univ.filter (fun j : Fin d => j.castSucc ∈ S))
        else
          Sum.inl (univ.filter (fun j : Fin d => j.castSucc ∈ S))
      left_inv := fun s => by
        cases s with
        | inl T =>
          have hnot : Fin.last d ∉ T.map Fin.castSuccEmb := by
            simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
            intro j _ hj; exact castSucc_ne_last j hj
          simp only [Sum.elim_inl, hnot, ↓reduceIte]
          congr 1
          ext j
          simp only [mem_filter, mem_univ, true_and, Finset.mem_map,
            Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right]
        | inr T =>
          simp only [Sum.elim_inr, Finset.mem_insert_self, ↓reduceIte]
          congr 1
          ext j
          have hne : j.castSucc ≠ Fin.last d := castSucc_ne_last j
          simp only [mem_filter, mem_univ, true_and, Finset.mem_insert, hne,
            false_or, Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right]
      right_inv := fun S => by
        by_cases hmem : Fin.last d ∈ S
        · simp only [hmem, ↓reduceIte, Sum.elim_inr]
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [hmem]
          · have hne : j.castSucc ≠ Fin.last d := castSucc_ne_last j
            simp only [Finset.mem_insert, hne, false_or, Finset.mem_map, Fin.castSuccEmb_apply,
              mem_filter, mem_univ, true_and, Fin.castSucc_inj, exists_eq_right]
        · simp only [hmem, ↓reduceIte, Sum.elim_inl]
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [Finset.mem_map, Fin.castSuccEmb_apply, hmem, iff_false,
              not_exists, not_and]
            intro j _ hj; exact castSucc_ne_last j hj
          · simp only [Finset.mem_map, Fin.castSuccEmb_apply, mem_filter, mem_univ,
              true_and, Fin.castSucc_inj, exists_eq_right] }
  rw [← sum_equiv e (fun x => f (e x)) f (fun _ => rfl), Fintype.sum_sum_type]
  rfl
lemma sum_finset_notMem_succAbove {M : Type*} [AddCommMonoid M] {m : ℕ} (k : Fin (m + 1))
    (f : Finset (Fin (m + 1)) → M) :
    ∑ T ∈ univ.filter (fun S : Finset (Fin (m + 1)) => k ∉ S), f T =
      ∑ U : Finset (Fin m), f (U.map k.succAboveEmb) := by
  symm
  refine sum_bij (fun U _ => U.map k.succAboveEmb) ?_ ?_ ?_ ?_
  · intro U _
    simp only [mem_filter, mem_univ, true_and, Finset.mem_map,
      succAboveEmb_apply, not_exists, not_and]
    intro j _ hj; exact succAbove_ne k j hj
  · intro U₁ _ U₂ _ hEq
    ext j
    have := Finset.ext_iff.mp hEq (k.succAbove j)
    simpa only [Finset.mem_map, succAboveEmb_apply,
      k.succAbove_right_injective.eq_iff, exists_eq_right] using this
  · intro T hT
    have hkT : k ∉ T := (mem_filter.mp hT).2
    refine ⟨univ.filter (fun j : Fin m => k.succAbove j ∈ T), mem_univ _, ?_⟩
    ext i
    by_cases hik : i = k
    · rw [hik]
      simp only [Finset.mem_map, succAboveEmb_apply, hkT, iff_false, not_exists, not_and]
      intro j _ hj; exact succAbove_ne k j hj
    · obtain ⟨j, rfl⟩ := exists_succAbove_eq hik
      simp only [Finset.mem_map, succAboveEmb_apply, mem_filter, mem_univ,
        true_and, k.succAbove_right_injective.eq_iff, exists_eq_right]
  · intro _ _; rfl
lemma iterFinDiff_eq_zero {K : Type*} [CommRing K] {n : ℕ} :
    ∀ {d : ℕ} (P : MvPolynomial (Fin n) K), P.totalDegree ≤ d →
    ∀ (x : Fin n → K) (y : Fin (d + 1) → Fin n → K),
      ∑ S : Finset (Fin (d + 1)), (-1 : K) ^ S.card *
        eval (x + ∑ i ∈ S, y i) P = 0 := by
  intro d
  induction d with
  | zero =>
    intro P hdeg x y
    have hP : P = MvPolynomial.C (MvPolynomial.coeff 0 P) :=
      totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hdeg)
    rw [hP]
    have hfin : (univ : Finset (Finset (Fin 1))) = {∅, {0}} := by
      ext S
      simp only [mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases h0 : (0 : Fin 1) ∈ S
      · right; ext i; fin_cases i; simp [h0]
      · left; ext i; fin_cases i; simp [h0]
    rw [hfin, sum_pair (by decide)]
    simp
  | succ d ih =>
    intro P hdeg x y
    let last : Fin (d + 2) := Fin.last (d + 1)
    rw [sum_finset_fin_succ]
    have hnot : ∀ T : Finset (Fin (d + 1)), last ∉ T.map Fin.castSuccEmb := by
      intro T
      simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
      intro j _ hj; exact castSucc_ne_last j hj
    have hstep :
        ∑ T : Finset (Fin (d + 1)),
          (-1 : K) ^ (T.map Fin.castSuccEmb).card *
            eval (x + ∑ i ∈ T.map Fin.castSuccEmb, y i) P +
        ∑ T : Finset (Fin (d + 1)),
          (-1 : K) ^ (insert last (T.map Fin.castSuccEmb)).card *
            eval (x + ∑ i ∈ insert last (T.map Fin.castSuccEmb), y i) P =
        - ∑ T : Finset (Fin (d + 1)), (-1 : K) ^ T.card *
            eval (x + ∑ i ∈ T, y i.castSucc) (polyDeriv (y last) P) := by
      rw [← sum_add_distrib, ← sum_neg_distrib]
      refine sum_congr rfl fun T _ => ?_
      rw [Finset.card_insert_of_notMem (hnot T), card_map,
        sum_insert (hnot T), sum_map, eval_polyDeriv, pow_succ]
      simp only [Fin.castSuccEmb_apply]
      have harg : x + (y last + ∑ i ∈ T, y i.castSucc) = x + ∑ i ∈ T, y i.castSucc + y last := by
        ext k; simp only [Pi.add_apply]; abel
      rw [harg]
      ring
    rw [hstep, ih (polyDeriv (y last) P) (totalDegree_polyDeriv_le (y last) hdeg) x (fun i => y i.castSucc)]
    simp
noncomputable def polarize {K : Type*} [CommRing K] {n : ℕ}
    (P : MvPolynomial (Fin n) K) (d : ℕ) (y : Fin d → Fin n → K) : K :=
  ∑ S : Finset (Fin d), (-1 : K) ^ (d - S.card) * eval (∑ i ∈ S, y i) P
lemma polarize_shift {K : Type*} [CommRing K] {n d : ℕ}
    {P : MvPolynomial (Fin n) K} (hdeg : P.totalDegree ≤ d)
    (x : Fin n → K) (y : Fin d → Fin n → K) :
    ∑ S : Finset (Fin d), (-1 : K) ^ (d - S.card) * eval (x + ∑ i ∈ S, y i) P =
      polarize P d y := by
  have hzero := iterFinDiff_eq_zero P hdeg 0 (Fin.snoc y x)
  rw [sum_finset_fin_succ] at hzero
  have hnot : ∀ T : Finset (Fin d), Fin.last d ∉ T.map Fin.castSuccEmb := by
    intro T
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    intro j _ hj; exact castSucc_ne_last j hj
  have h1 :
      ∑ T : Finset (Fin d), (-1 : K) ^ (T.map Fin.castSuccEmb).card *
        eval (0 + ∑ i ∈ T.map Fin.castSuccEmb, Fin.snoc y x i) P =
      ∑ T : Finset (Fin d), (-1 : K) ^ T.card * eval (∑ i ∈ T, y i) P := by
    refine sum_congr rfl fun T _ => ?_
    simp [sum_map]
  have h2 :
      ∑ T : Finset (Fin d), (-1 : K) ^ (insert (Fin.last d) (T.map Fin.castSuccEmb)).card *
        eval (0 + ∑ i ∈ insert (Fin.last d) (T.map Fin.castSuccEmb), Fin.snoc y x i) P =
      - ∑ T : Finset (Fin d), (-1 : K) ^ T.card * eval (x + ∑ i ∈ T, y i) P := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun T _ => ?_
    rw [Finset.card_insert_of_notMem (hnot T), card_map,
      sum_insert (hnot T), sum_map, zero_add, pow_succ]
    simp only [snoc_last, Fin.castSuccEmb_apply, snoc_castSucc]
    ring
  rw [h1, h2] at hzero
  have hsign : ∀ T : Finset (Fin d), (-1 : K) ^ (d - T.card) = (-1 : K) ^ d * (-1 : K) ^ T.card := by
    intro T
    have hle : T.card ≤ d := by simpa using card_le_univ T
    have hpow : (-1 : K) ^ d = (-1 : K) ^ (d - T.card) * (-1 : K) ^ T.card := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    calc
      (-1 : K) ^ (d - T.card) = (-1 : K) ^ (d - T.card) * ((-1 : K) ^ T.card * (-1 : K) ^ T.card) := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      _ = ((-1 : K) ^ (d - T.card) * (-1 : K) ^ T.card) * (-1 : K) ^ T.card := by ring
      _ = (-1 : K) ^ d * (-1 : K) ^ T.card := by rw [← hpow]
  unfold polarize
  simp_rw [hsign, mul_assoc, ← mul_sum]
  congr 1
  exact (eq_of_sub_eq_zero (by linear_combination hzero)).symm
lemma polarize_add_arg {K : Type*} [CommRing K] {n d : ℕ}
    {P : MvPolynomial (Fin n) K} (hdeg : P.totalDegree ≤ d)
    (y : Fin d → Fin n → K) (k : Fin d) (u v : Fin n → K) :
    polarize P d (update y k (u + v)) =
      polarize P d (update y k u) + polarize P d (update y k v) := by
  have hsplit : ∀ w : Fin n → K,
      polarize P d (update y k w) =
      ∑ T ∈ univ.filter (fun S : Finset (Fin d) => k ∉ S),
        (-1 : K) ^ (d - (T.card + 1)) *
          (eval (w + ∑ i ∈ T, y i) P - eval (∑ i ∈ T, y i) P) := by
    intro w
    unfold polarize
    rw [← sum_filter_add_sum_filter_not univ (fun S : Finset (Fin d) => k ∈ S)]
    have h1 :
        ∑ S ∈ univ.filter (fun S : Finset (Fin d) => k ∈ S),
          (-1 : K) ^ (d - S.card) * eval (∑ i ∈ S, update y k w i) P =
        ∑ T ∈ univ.filter (fun S : Finset (Fin d) => k ∉ S),
          (-1 : K) ^ (d - (T.card + 1)) * eval (w + ∑ i ∈ T, y i) P := by
      refine sum_bij (fun S _ => S.erase k) ?_ ?_ ?_ ?_
      · intro S _; simp
      · intro S₁ hS₁ S₂ hS₂ hEq
        have hk1 : k ∈ S₁ := (mem_filter.mp hS₁).2
        have hk2 : k ∈ S₂ := (mem_filter.mp hS₂).2
        rw [← insert_erase hk1, ← insert_erase hk2, hEq]
      · intro T hT
        have hkT : k ∉ T := (mem_filter.mp hT).2
        refine ⟨insert k T, by simp, erase_insert hkT⟩
      · intro S hS
        have hkS : k ∈ S := (mem_filter.mp hS).2
        have hkE : k ∉ S.erase k := notMem_erase k S
        have hsum_er : ∑ i ∈ S.erase k, update y k w i = ∑ i ∈ S.erase k, y i := by
          refine sum_congr rfl fun i hi => ?_
          rw [Function.update_of_ne (ne_of_mem_erase hi)]
        conv_lhs => rw [← insert_erase hkS]
        rw [Finset.card_insert_of_notMem hkE, sum_insert hkE, Function.update_self, hsum_er]
    have h2 :
        ∑ S ∈ univ.filter (fun S : Finset (Fin d) => k ∉ S),
          (-1 : K) ^ (d - S.card) * eval (∑ i ∈ S, update y k w i) P =
        ∑ T ∈ univ.filter (fun S : Finset (Fin d) => k ∉ S),
          (-1 : K) ^ (d - (T.card + 1)) * (- eval (∑ i ∈ T, y i) P) := by
      refine sum_congr rfl fun T hT => ?_
      have hkT : k ∉ T := (mem_filter.mp hT).2
      have hcard : T.card + 1 ≤ d := by
        have hsub : insert k T ⊆ univ := Finset.subset_univ _
        have := card_le_card hsub
        rw [Finset.card_insert_of_notMem hkT, card_univ, card_fin] at this
        exact this
      have hsum_eq : ∑ i ∈ T, update y k w i = ∑ i ∈ T, y i := by
        refine sum_congr rfl fun i hi => ?_
        have hne : i ≠ k := fun h => hkT (h ▸ hi)
        rw [Function.update_of_ne hne]
      rw [hsum_eq]
      have hpow : (-1 : K) ^ (d - T.card) = - ((-1 : K) ^ (d - (T.card + 1))) := by
        have hsub : d - T.card = (d - (T.card + 1)) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      rw [hpow]
      ring
    rw [h1, h2, ← sum_add_distrib]
    refine sum_congr rfl fun T _ => by ring
  rw [hsplit (u + v), hsplit u, hsplit v]
  have hdiff_eq :
      (∑ T ∈ univ.filter (fun S : Finset (Fin d) => k ∉ S),
        (-1 : K) ^ (d - (T.card + 1)) *
          (eval (u + v + ∑ i ∈ T, y i) P - eval (∑ i ∈ T, y i) P)) -
      ((∑ T ∈ univ.filter (fun S : Finset (Fin d) => k ∉ S),
        (-1 : K) ^ (d - (T.card + 1)) *
          (eval (u + ∑ i ∈ T, y i) P - eval (∑ i ∈ T, y i) P)) +
       (∑ T ∈ univ.filter (fun S : Finset (Fin d) => k ∉ S),
        (-1 : K) ^ (d - (T.card + 1)) *
          (eval (v + ∑ i ∈ T, y i) P - eval (∑ i ∈ T, y i) P))) =
      ∑ T ∈ univ.filter (fun S : Finset (Fin d) => k ∉ S),
        (-1 : K) ^ (d - (T.card + 1)) *
          (eval (u + ∑ i ∈ T, y i) (polyDeriv v P) -
            eval (∑ i ∈ T, y i) (polyDeriv v P)) := by
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun T _ => ?_
    rw [eval_polyDeriv, eval_polyDeriv]
    have h1 : u + ∑ i ∈ T, y i + v = u + v + ∑ i ∈ T, y i := by
      ext j; simp [add_assoc, add_comm, add_left_comm]
    have h2 : ∑ i ∈ T, y i + v = v + ∑ i ∈ T, y i := by
      ext j; simp [add_comm]
    rw [h1, h2]
    ring
  apply sub_eq_zero.mp
  rw [hdiff_eq]
  cases d with
  | zero => exact elim0 k
  | succ m =>
    have hdeg' : (polyDeriv v P).totalDegree ≤ m := totalDegree_polyDeriv_le v hdeg
    rw [sum_finset_notMem_succAbove k]
    have hsimp :
        ∑ U : Finset (Fin m), (-1 : K) ^ (m + 1 - ((U.map k.succAboveEmb).card + 1)) *
          (eval (u + ∑ i ∈ U.map k.succAboveEmb, y i) (polyDeriv v P) -
            eval (∑ i ∈ U.map k.succAboveEmb, y i) (polyDeriv v P)) =
        ∑ U : Finset (Fin m), (-1 : K) ^ (m - U.card) *
          (eval (u + ∑ i ∈ U, y (k.succAbove i)) (polyDeriv v P) -
            eval (∑ i ∈ U, y (k.succAbove i)) (polyDeriv v P)) := by
      refine sum_congr rfl fun U _ => ?_
      rw [card_map, sum_map]
      simp only [Nat.add_sub_add_right, succAboveEmb_apply]
    rw [hsimp]
    simp_rw [mul_sub]
    rw [sum_sub_distrib, polarize_shift hdeg' u (fun i => y (k.succAbove i))]
    unfold polarize
    exact sub_self _
lemma polarize_smul_arg {p n d : ℕ} [NeZero p]
    {P : MvPolynomial (Fin n) (ZMod p)} (hdeg : P.totalDegree ≤ d)
    (y : Fin d → Fin n → ZMod p) (k : Fin d) (c : ZMod p) (u : Fin n → ZMod p) :
    polarize P d (update y k (c • u)) =
      c * polarize P d (update y k u) := by
  have hzero : polarize P d (update y k 0) = 0 := by
    have h := polarize_add_arg hdeg y k 0 0
    rw [add_zero] at h
    linear_combination -h
  have hc : c = (c.val : ZMod p) := (natCast_zmod_val c).symm
  rw [hc]
  clear hc
  induction c.val with
  | zero => simp [hzero]
  | succ m ih =>
    push_cast
    rw [add_smul, one_smul, polarize_add_arg hdeg y k ((m : ZMod p) • u) u, ih]
    ring
lemma polarize_diag {K : Type*} [CommRing K] {n d : ℕ}
    {P : MvPolynomial (Fin n) K} (hdeg : P.totalDegree ≤ d) :
    ∃ W : MvPolynomial (Fin n) K, (d = 0 → W = 0) ∧ (0 < d → W.totalDegree < d) ∧
      ∀ x : Fin n → K,
        (d.factorial : K) * eval x P =
          polarize P d (fun _ => x) + eval x W := by
  have hpol_add : ∀ (P₁ P₂ : MvPolynomial (Fin n) K) y,
      polarize (P₁ + P₂) d y = polarize P₁ d y + polarize P₂ d y := by
    intro P₁ P₂ y
    unfold polarize
    simp_rw [map_add, mul_add, sum_add_distrib]
  have hpol_smul : ∀ (c : K) (Q : MvPolynomial (Fin n) K) y,
      polarize (MvPolynomial.C c * Q) d y = c * polarize Q d y := by
    intro c Q y
    unfold polarize
    simp_rw [map_mul, eval_C, mul_sum]
    refine sum_congr rfl fun S _ => by ring
  let P_top : MvPolynomial (Fin n) K :=
    ∑ s ∈ P.support.filter (fun s => s.sum (fun _ e => e) = d),
      MvPolynomial.monomial s (MvPolynomial.coeff s P)
  let P_low : MvPolynomial (Fin n) K :=
    ∑ s ∈ P.support.filter (fun s => s.sum (fun _ e => e) ≠ d),
      MvPolynomial.monomial s (MvPolynomial.coeff s P)
  have hP_split : P = P_top + P_low := by
    conv_lhs => rw [as_sum P]
    exact (sum_filter_add_sum_filter_not P.support (fun s => s.sum (fun _ e => e) = d) _).symm
  have hlow_zero : ∀ y, polarize P_low d y = 0 := by
    intro y
    have hpol_sum : ∀ (S : Finset (Fin n →₀ ℕ)) (f : (Fin n →₀ ℕ) → MvPolynomial (Fin n) K),
        polarize (∑ s ∈ S, f s) d y = ∑ s ∈ S, polarize (f s) d y := by
      intro S f
      induction S using Finset.induction_on with
      | empty => simp [polarize]
      | insert a S ha ih =>
        rw [sum_insert ha, hpol_add, ih, sum_insert ha]
    rw [hpol_sum]
    refine sum_eq_zero fun s hs => ?_
    have hs_mem : s ∈ P.support := (mem_filter.mp hs).1
    have hs_ne : s.sum (fun _ e => e) ≠ d := (mem_filter.mp hs).2
    have hs_le : s.sum (fun _ e => e) ≤ d :=
      (Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum (fun _ e => e)) hs_mem).trans hdeg
    have hs_lt : s.sum (fun _ e => e) < d := Nat.lt_of_le_of_ne hs_le hs_ne
    cases d with
    | zero => omega
    | succ m =>
      have hmd : (MvPolynomial.monomial s (MvPolynomial.coeff s P)).totalDegree ≤ m := by
        refine (totalDegree_monomial_le s (MvPolynomial.coeff s P)).trans ?_
        change s.sum (fun _ e => e) ≤ m
        omega
      have hz := iterFinDiff_eq_zero (MvPolynomial.monomial s (MvPolynomial.coeff s P)) hmd 0 y
      unfold polarize
      have hsign : ∀ S : Finset (Fin (m + 1)),
          (-1 : K) ^ (m + 1 - S.card) = (-1 : K) ^ (m + 1) * (-1 : K) ^ S.card := by
        intro S
        have hle : S.card ≤ m + 1 := by simpa using card_le_univ S
        have h1 : (-1 : K) ^ (m + 1) = (-1 : K) ^ (m + 1 - S.card) * (-1 : K) ^ S.card := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        calc
          (-1 : K) ^ (m + 1 - S.card)
              = (-1 : K) ^ (m + 1 - S.card) * ((-1 : K) ^ S.card * (-1 : K) ^ S.card) := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          _ = ((-1 : K) ^ (m + 1 - S.card) * (-1 : K) ^ S.card) * (-1 : K) ^ S.card := by ring
          _ = (-1 : K) ^ (m + 1) * (-1 : K) ^ S.card := by rw [← h1]
      simp_rw [hsign, mul_assoc, ← mul_sum]
      simpa using congrArg ((-1 : K) ^ (m + 1) * ·) hz
  have hstirling : ∑ S : Finset (Fin d), (-1 : K) ^ (d - S.card) * (S.card : K) ^ d =
      (d.factorial : K) := by
    have hstep1 :
        ∑ S : Finset (Fin d), (-1 : K) ^ (d - S.card) * (S.card : K) ^ d =
        ∑ S : Finset (Fin d), ∑ f : Fin d → Fin d,
          if (∀ i, f i ∈ S) then (-1 : K) ^ (d - S.card) else 0 := by
      refine sum_congr rfl fun S _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      have hbi : (univ.filter (fun f : Fin d → Fin d => ∀ i, f i ∈ S)).card =
          Fintype.card (Fin d → S) := by
        refine card_bij (fun f hf => fun i => ⟨f i, (mem_filter.mp hf).2 i⟩)
          (fun _ _ => mem_univ _) ?_ ?_
        · intro f₁ _ f₂ _ hEq
          funext i
          exact congrArg Subtype.val (congrFun hEq i)
        · intro g _
          exact ⟨fun i => (g i).1, by simp, by funext i; rfl⟩
      rw [hbi, card_fun, card_coe, card_fin]
      push_cast; rfl
    rw [hstep1, sum_comm]
    have hstep2 : ∀ f : Fin d → Fin d,
        (∑ S : Finset (Fin d), if (∀ i, f i ∈ S) then (-1 : K) ^ (d - S.card) else 0) =
        if Function.Bijective f then 1 else 0 := by
      intro f
      let R : Finset (Fin d) := univ.image f
      have hiff : ∀ S : Finset (Fin d), (∀ i, f i ∈ S) ↔ R ⊆ S := by
        intro S
        simp [R, Finset.subset_iff]
      simp_rw [hiff, ← sum_filter]
      by_cases hbij : Function.Bijective f
      · rw [if_pos hbij]
        have hRuniv : R = univ := by
          ext j
          simp only [R, Finset.mem_image, mem_univ, true_and, iff_true]
          exact hbij.2 j
        rw [hRuniv]
        have hfilt : univ.filter (fun S : Finset (Fin d) => univ ⊆ S) =
            {univ} := by
          ext S
          simp [Finset.univ_subset_iff]
        rw [hfilt, Finset.sum_singleton]
        simp
      · rw [if_neg hbij]
        have hRne : R ≠ univ := by
          intro heq
          apply hbij
          have hsurj : Function.Surjective f := by
            intro j
            have : j ∈ R := heq ▸ mem_univ j
            simpa [R] using this
          exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
        have hex : ∃ j : Fin d, j ∉ R := by
          by_contra h
          push Not at h
          exact hRne (Finset.eq_univ_of_forall h)
        rcases hex with ⟨j₀, hj₀⟩
        rw [← sum_filter_add_sum_filter_not _ (fun S : Finset (Fin d) => j₀ ∉ S)]
        have hpair :
            ∑ S ∈ (univ.filter (fun S : Finset (Fin d) => R ⊆ S)).filter (fun S => ¬j₀ ∉ S),
              (-1 : K) ^ (d - S.card) =
            - ∑ S ∈ (univ.filter (fun S : Finset (Fin d) => R ⊆ S)).filter (fun S => j₀ ∉ S),
              (-1 : K) ^ (d - S.card) := by
          rw [← sum_neg_distrib]
          refine sum_bij (fun S _ => S.erase j₀) ?_ ?_ ?_ ?_
          · intro S hS
            simp only [mem_filter, mem_univ, true_and, not_not] at hS ⊢
            exact ⟨fun a ha => mem_erase.mpr ⟨fun heq => hj₀ (heq ▸ ha), hS.1 ha⟩,
              notMem_erase j₀ S⟩
          · intro S₁ hS₁ S₂ hS₂ hEq
            have h1 : j₀ ∈ S₁ := by simpa using (mem_filter.mp hS₁).2
            have h2 : j₀ ∈ S₂ := by simpa using (mem_filter.mp hS₂).2
            rw [← insert_erase h1, ← insert_erase h2, hEq]
          · intro T hT
            simp only [mem_filter, mem_univ, true_and] at hT
            refine ⟨insert j₀ T, ?_, erase_insert hT.2⟩
            simp only [mem_filter, mem_univ, true_and, not_not]
            exact ⟨hT.1.trans (Finset.subset_insert j₀ T), Finset.mem_insert_self j₀ T⟩
          · intro S hS
            have hjS : j₀ ∈ S := by simpa using (mem_filter.mp hS).2
            have hle : S.card ≤ d := by simpa using card_le_univ S
            have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨j₀, hjS⟩
            have her : (S.erase j₀).card = S.card - 1 := card_erase_of_mem hjS
            rw [her]
            have hexp : d - (S.card - 1) = (d - S.card) + 1 := by omega
            rw [hexp, pow_succ]
            ring
        rw [hpair, add_neg_cancel]
    simp_rw [hstep2, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hcard_bij : (univ.filter (fun f : Fin d → Fin d => Function.Bijective f)).card =
        d.factorial := by
      have hbi : (univ.filter (fun f : Fin d → Fin d => Function.Bijective f)).card =
          Fintype.card (Equiv.Perm (Fin d)) := by
        refine card_bij (fun f hf => Equiv.ofBijective f (mem_filter.mp hf).2)
          (fun _ _ => mem_univ _) ?_ ?_
        · intro f₁ _ f₂ _ hEq
          funext i
          exact congrArg (fun e : Equiv.Perm (Fin d) => e i) hEq
        · intro e _
          exact ⟨e, mem_filter.mpr ⟨mem_univ _, e.bijective⟩, Equiv.ext fun _ => rfl⟩
      rw [hbi, Fintype.card_perm, card_fin]
    rw [hcard_bij]
  have htop_diag : ∀ x : Fin n → K,
      polarize P_top d (fun _ => x) = (d.factorial : K) * eval x P_top := by
    intro x
    have hpol_sum : ∀ (S : Finset (Fin n →₀ ℕ)) (f : (Fin n →₀ ℕ) → MvPolynomial (Fin n) K),
        polarize (∑ s ∈ S, f s) d (fun _ => x) = ∑ s ∈ S, polarize (f s) d (fun _ => x) := by
      intro S f
      induction S using Finset.induction_on with
      | empty => simp [polarize]
      | insert a S ha ih =>
        rw [sum_insert ha, hpol_add, ih, sum_insert ha]
    rw [hpol_sum, map_sum, mul_sum]
    refine sum_congr rfl fun s hs => ?_
    have hs_deg : s.sum (fun _ e => e) = d := (mem_filter.mp hs).2
    unfold polarize
    have hev : ∀ S : Finset (Fin d),
        eval (∑ _i ∈ S, x) (MvPolynomial.monomial s (MvPolynomial.coeff s P)) =
        (S.card : K) ^ d * eval x (MvPolynomial.monomial s (MvPolynomial.coeff s P)) := by
      intro S
      have hsumx : (∑ _i ∈ S, x) = fun j => (S.card : K) * x j := by
        ext j
        simp [Finset.sum_apply, nsmul_eq_mul]
      rw [hsumx, MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
      have hprod :
          (s.prod fun i e => ((S.card : K) * x i) ^ e) =
          (S.card : K) ^ (s.sum fun _ e => e) * (s.prod fun i e => x i ^ e) := by
        unfold Finsupp.prod Finsupp.sum
        simp_rw [mul_pow, prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rw [hprod, hs_deg]
      ring
    simp_rw [hev, ← mul_assoc, ← sum_mul, hstirling]
  refine ⟨MvPolynomial.C (d.factorial : K) * P_low, ?_, ?_, ?_⟩
  · intro hd
    subst hd
    have hfilt : P.support.filter (fun s => s.sum (fun _ e => e) ≠ 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro s hs
      have hle : s.sum (fun _ e => e) ≤ 0 :=
        (Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum (fun _ e => e)) hs).trans hdeg
      omega
    simp [P_low, hfilt]
  · intro hd
    refine (totalDegree_mul _ _).trans_lt ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetSum _ _).trans_lt ?_
    rw [Finset.sup_lt_iff hd]
    intro s hs
    have hs_mem : s ∈ P.support := (mem_filter.mp hs).1
    have hs_ne : s.sum (fun _ e => e) ≠ d := (mem_filter.mp hs).2
    have hs_le : s.sum (fun _ e => e) ≤ d :=
      (Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum (fun _ e => e)) hs_mem).trans hdeg
    exact (totalDegree_monomial_le s (MvPolynomial.coeff s P)).trans_lt
      (Nat.lt_of_le_of_ne hs_le hs_ne)
  · intro x
    rw [hP_split, map_add, mul_add, hpol_add, hlow_zero, add_zero, htop_diag x]
    simp
lemma bias_pow_le_polarize {p n d : ℕ} [hp : Fact p.Prime]
    {P : MvPolynomial (Fin n) (ZMod p)} (hdeg : P.totalDegree ≤ d) :
    (bias (fun x : Fin n → ZMod p => eval x P)) ^ (2 ^ d) ≤
      bias (polarize P d) := by
  let D : (k : ℕ) → (Fin n → ZMod p) × (Fin k → Fin n → ZMod p) → ZMod p :=
    fun k p_ => ∑ S : Finset (Fin k), (-1 : ZMod p) ^ (k - S.card) *
      eval (p_.1 + ∑ i ∈ S, p_.2 i) P
  have hind : ∀ k : ℕ, (bias (fun x : Fin n → ZMod p => eval x P)) ^ (2 ^ k) ≤
      bias (D k) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, pow_one]
      apply le_of_eq
      have hcard : Fintype.card ((Fin n → ZMod p) × (Fin 0 → Fin n → ZMod p)) =
          Fintype.card (Fin n → ZMod p) := by simp
      rw [bias_eq_div, bias_eq_div, hcard]
      congr 2
      let e : ((Fin n → ZMod p) × (Fin 0 → Fin n → ZMod p)) ≃ (Fin n → ZMod p) :=
        Equiv.prodUnique _ _
      exact (sum_equiv e (fun t => addChar p (D 0 t))
        (fun x => addChar p (eval x P)) (fun t => by
          simp [D, e, Finset.eq_empty_of_isEmpty])).symm
    | succ k ih =>
      have hsq : (bias (D k)) ^ 2 ≤
          bias (fun t : ((Fin n → ZMod p) × (Fin k → Fin n → ZMod p)) × (Fin n → ZMod p) =>
            D k (t.1.1, t.1.2) - D k (t.1.1 + t.2, t.1.2)) :=
        bias_sq_le_deriv (D k)
      have hpow_le : (bias (fun x : Fin n → ZMod p => eval x P)) ^ (2 ^ (k + 1)) ≤
          (bias (D k)) ^ 2 := by
        rw [pow_succ, pow_mul]
        exact pow_le_pow_left₀ (pow_nonneg (bias_nonneg _) _) ih 2
      refine hpow_le.trans (hsq.trans ?_)
      let e : (((Fin n → ZMod p) × (Fin k → Fin n → ZMod p)) × (Fin n → ZMod p)) ≃
          ((Fin n → ZMod p) × (Fin (k + 1) → Fin n → ZMod p)) :=
        { toFun := fun t => (t.1.1, Fin.snoc t.1.2 t.2)
          invFun := fun s => ((s.1, Fin.init s.2), s.2 (Fin.last k))
          left_inv := fun ⟨⟨x, y⟩, z⟩ => by
            ext <;> simp [Fin.init_snoc, snoc_last]
          right_inv := fun ⟨x, w⟩ => Prod.ext rfl (Fin.snoc_init_self w) }
      have hrel : ∀ t, D k (t.1.1, t.1.2) - D k (t.1.1 + t.2, t.1.2) = - D (k + 1) (e t) := by
        rintro ⟨⟨x, y⟩, z⟩
        simp only [e, coe_fn_mk, D]
        rw [sum_finset_fin_succ]
        have hnot : ∀ T : Finset (Fin k), Fin.last k ∉ T.map Fin.castSuccEmb := by
          intro T
          simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
          intro j _ hj; exact castSucc_ne_last j hj
        have h1 :
            ∑ T : Finset (Fin k),
              (-1 : ZMod p) ^ (k + 1 - (T.map Fin.castSuccEmb).card) *
                eval (x + ∑ i ∈ T.map Fin.castSuccEmb, Fin.snoc y z i) P =
            - ∑ T : Finset (Fin k),
              (-1 : ZMod p) ^ (k - T.card) * eval (x + ∑ i ∈ T, y i) P := by
          rw [← sum_neg_distrib]
          refine sum_congr rfl fun T _ => ?_
          have hle : T.card ≤ k := by simpa using card_le_univ T
          rw [card_map, sum_map]
          have hsub : k + 1 - T.card = (k - T.card) + 1 := by omega
          rw [hsub, pow_succ]
          simp only [Fin.castSuccEmb_apply, snoc_castSucc]
          ring
        have h2 :
            ∑ T : Finset (Fin k),
              (-1 : ZMod p) ^ (k + 1 - (insert (Fin.last k) (T.map Fin.castSuccEmb)).card) *
                eval (x + ∑ i ∈ insert (Fin.last k) (T.map Fin.castSuccEmb), Fin.snoc y z i) P =
            ∑ T : Finset (Fin k),
              (-1 : ZMod p) ^ (k - T.card) * eval (x + z + ∑ i ∈ T, y i) P := by
          refine sum_congr rfl fun T _ => ?_
          rw [Finset.card_insert_of_notMem (hnot T), card_map,
            sum_insert (hnot T), sum_map]
          simp only [snoc_last, Fin.castSuccEmb_apply, snoc_castSucc, Nat.add_sub_add_right]
          have harg : x + (z + ∑ i ∈ T, y i) = x + z + ∑ i ∈ T, y i := by
            ext j; simp [add_assoc]
          rw [harg]
        rw [h1, h2]
        ring
      rw [bias_eq_div, bias_eq_div, card_congr e]
      have hsum_conj :
          ∑ t : ((Fin n → ZMod p) × (Fin k → Fin n → ZMod p)) × (Fin n → ZMod p),
            addChar p (D k (t.1.1, t.1.2) - D k (t.1.1 + t.2, t.1.2)) =
          starRingEnd ℂ (∑ s, addChar p (D (k + 1) s)) := by
        rw [map_sum]
        refine sum_equiv e _ _ (fun t => ?_)
        rw [hrel t, addChar_neg]
      rw [hsum_conj, Complex.norm_conj]
  have hDd : bias (D d) = bias (polarize P d) := by
    rw [bias_eq_div, bias_eq_div]
    have hsum : ∑ t : (Fin n → ZMod p) × (Fin d → Fin n → ZMod p), addChar p (D d t) =
        (Fintype.card (Fin n → ZMod p) : ℂ) * ∑ y : Fin d → Fin n → ZMod p, addChar p (polarize P d y) := by
      rw [sum_prod_type]
      have hinner : ∀ x : Fin n → ZMod p,
          ∑ y : Fin d → Fin n → ZMod p, addChar p (D d (x, y)) =
          ∑ y : Fin d → Fin n → ZMod p, addChar p (polarize P d y) := by
        intro x
        refine sum_congr rfl fun y _ => ?_
        congr 1
        exact polarize_shift hdeg x y
      simp_rw [hinner, sum_const, card_univ, nsmul_eq_mul]
    rw [hsum, norm_mul, norm_natCast, card_prod, Nat.cast_mul]
    have hpos : (Fintype.card (Fin n → ZMod p) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (card_ne_zero)
    field_simp [hpos]
  rw [← hDd]
  exact hind d
end Mo373935
open scoped BigOperators Matrix
namespace Mo373935MZ
section MatrixIdentities
variable {K : Type*} [Field K]
lemma exists_linearIndependent_sub_emb {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {n : ℕ} (v : Fin n → V)
    (hspan : Submodule.span K (Set.range v) = ⊤) :
    ∃ J : Fin (Module.finrank K V) ↪ Fin n, LinearIndependent K (v ∘ J) := by
  classical
  obtain ⟨s, hs_sub, hs_sp, hs_li⟩ := exists_linearIndependent K (Set.range v)
  have hs_top : Submodule.span K s = ⊤ := hs_sp.trans hspan
  have hs_fin : s.Finite := (Set.finite_range v).subset hs_sub
  let _ : Fintype s := hs_fin.fintype
  let b : Module.Basis s K V :=
    Module.Basis.mk hs_li (by rw [Subtype.range_coe_subtype]; exact hs_top.ge)
  have hcard : Fintype.card s = Module.finrank K V := (Module.finrank_eq_card_basis b).symm
  let e : Fin (Module.finrank K V) ≃ s := (equivFinOfCardEq hcard).symm
  have hex : ∀ t : s, ∃ j : Fin n, v j = t.1 := fun t => hs_sub t.2
  choose g hg using hex
  have hg_inj : Function.Injective g := by
    intro t₁ t₂ hEq
    exact Subtype.ext (by rw [← hg t₁, ← hg t₂, hEq])
  refine ⟨⟨fun k => g (e k), hg_inj.comp e.injective⟩, ?_⟩
  have hcomp : v ∘ (fun k => g (e k)) = fun k => (e k).1 := by
    funext k; exact hg (e k)
  change LinearIndependent K (v ∘ fun k => g (e k))
  rw [hcomp]
  exact hs_li.comp e e.injective
lemma exists_submatrix_det_ne_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    ∃ (I : Fin A.rank ↪ Fin m) (J : Fin A.rank ↪ Fin n), (A.submatrix I J).det ≠ 0 := by
  classical
  let Vcol := LinearMap.range A.mulVecLin
  have hmem_col : ∀ j : Fin n, (fun i => A i j) ∈ Vcol := by
    intro j
    refine ⟨Pi.single j 1, ?_⟩
    ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  let colV : Fin n → Vcol := fun j => ⟨fun i => A i j, hmem_col j⟩
  have hspan_col : Submodule.span K (Set.range colV) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨w, x, rfl⟩ _
    have hw : (⟨A.mulVecLin x, ⟨x, rfl⟩⟩ : Vcol) = ∑ j : Fin n, x j • colV j := by
      ext i
      simp [colV, Matrix.mulVec, dotProduct, mul_comm]
    rw [hw]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨J₀, hJ₀_li⟩ := exists_linearIndependent_sub_emb colV hspan_col
  have hfin_eq : Module.finrank K Vcol = A.rank := rfl
  let J : Fin A.rank ↪ Fin n := (Fin.castOrderIso hfin_eq.symm).toEquiv.toEmbedding.trans J₀
  let B : Matrix (Fin m) (Fin A.rank) K := A.submatrix id J
  have hB_col_li : LinearIndependent K (fun k : Fin A.rank => B.col k) := by
    have h1 : LinearIndependent K (fun k : Fin A.rank => colV (J k)) :=
      hJ₀_li.comp (Fin.castOrderIso hfin_eq.symm).toEquiv
        (Fin.castOrderIso hfin_eq.symm).toEquiv.injective
    exact h1.map' Vcol.subtype Vcol.ker_subtype
  have hB_rank : B.rank = A.rank := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have hcard := linearIndependent_iff_card_eq_finrank_span.mp hB_col_li
    rw [Set.finrank, card_fin] at hcard
    exact hcard.symm
  have hrow_span : Submodule.span K (Set.range B.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row, hB_rank, Module.finrank_fin_fun]
  obtain ⟨I₀, hI₀_li⟩ := exists_linearIndependent_sub_emb B.row hrow_span
  have hfin_row : Module.finrank K (Fin A.rank → K) = A.rank := Module.finrank_fin_fun K
  let I : Fin A.rank ↪ Fin m := (Fin.castOrderIso hfin_row.symm).toEquiv.toEmbedding.trans I₀
  refine ⟨I, J, ?_⟩
  have hsub_li : LinearIndependent K (A.submatrix I J).row := by
    exact hI₀_li.comp (Fin.castOrderIso hfin_row.symm).toEquiv
      (Fin.castOrderIso hfin_row.symm).toEquiv.injective
  intro hdet0
  have hker : LinearMap.ker (A.submatrix I J)ᵀ.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hlin : ∑ i : Fin A.rank, v i • (A.submatrix I J).row i = 0 := by
      ext j
      have := congrFun hv j
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using this
    exact funext fun i => (Fintype.linearIndependent_iff.mp hsub_li v hlin) i
  have hdet_t : (A.submatrix I J)ᵀ.det = 0 := by rw [Matrix.det_transpose, hdet0]
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_t
  exact hv_ne ((LinearMap.ker_eq_bot'.mp hker) v hv_ker)
lemma rank_le_iff_minors_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (r : ℕ) :
    A.rank ≤ r ↔ ∀ (I : Fin (r + 1) ↪ Fin m) (J : Fin (r + 1) ↪ Fin n),
      (A.submatrix I J).det = 0 := by
  constructor
  · intro hle I J
    by_contra hne
    have hunit : IsUnit (A.submatrix I J) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)
    have hrank_eq : (A.submatrix I J).rank = r + 1 := by
      simpa using Matrix.rank_unit hunit.unit
    have hsub_le : (A.submatrix I J).rank ≤ A.rank := Matrix.rank_submatrix_le A I J
    omega
  · intro hall
    by_contra hgt
    push Not at hgt
    obtain ⟨I₀, J₀, hdet⟩ := exists_submatrix_det_ne_zero A
    let e : Fin (r + 1) ↪ Fin A.rank :=
      ⟨fun i => ⟨i.1, by omega⟩, fun a b h => Fin.ext (by simpa using h)⟩
    let M : Matrix (Fin (r + 1)) (Fin A.rank) K := (A.submatrix I₀ J₀).submatrix e id
    have hM_li : LinearIndependent K M.row := by
      have hfull : LinearIndependent K (A.submatrix I₀ J₀).row := by
        rw [Fintype.linearIndependent_iff]
        intro v hv
        have hmul : (A.submatrix I₀ J₀)ᵀ.mulVec v = 0 := by
          ext j
          have := congrFun hv j
          simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using this
        have hdet_t : (A.submatrix I₀ J₀)ᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
        have hv0 : v = 0 := by
          by_contra hne
          exact hdet_t (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hne, hmul⟩)
        intro i; rw [hv0]; rfl
      exact hfull.comp e e.injective
    have hM_rank : M.rank = r + 1 := by simpa using hM_li.rank_matrix
    obtain ⟨I₁, J₁, hdet₁⟩ := exists_submatrix_det_ne_zero M
    let I' : Fin (r + 1) ↪ Fin m :=
      (Fin.castOrderIso hM_rank.symm).toEquiv.toEmbedding.trans (I₁.trans (e.trans I₀))
    let J' : Fin (r + 1) ↪ Fin n :=
      (Fin.castOrderIso hM_rank.symm).toEquiv.toEmbedding.trans (J₁.trans J₀)
    have hdet' : (A.submatrix I' J').det ≠ 0 := by
      have hre : A.submatrix I' J' =
          (M.submatrix I₁ J₁).submatrix (Fin.castOrderIso hM_rank.symm).toEquiv
            (Fin.castOrderIso hM_rank.symm).toEquiv := by ext a b; rfl
      rw [hre, Matrix.det_submatrix_equiv_self]
      exact hdet₁
    exact hdet' (hall I' J')
lemma rank_map_eq {L : Type*} [Field L] (φ : K →+* L) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) :
    (A.map φ).rank = A.rank := by
  apply le_antisymm
  · rw [rank_le_iff_minors_zero]
    intro I J
    have hsub : (A.map φ).submatrix I J = φ.mapMatrix (A.submatrix I J) := rfl
    rw [hsub, ← RingHom.map_det φ, (rank_le_iff_minors_zero A A.rank).mp le_rfl I J, map_zero]
  · by_contra hlt
    push Not at hlt
    obtain ⟨I, J, hdet⟩ := exists_submatrix_det_ne_zero A
    cases hA : A.rank with
    | zero => omega
    | succ r =>
      have hle : (A.map φ).rank ≤ r := by omega
      let I' : Fin (r + 1) ↪ Fin m := (Fin.castOrderIso hA.symm).toEquiv.toEmbedding.trans I
      let J' : Fin (r + 1) ↪ Fin n := (Fin.castOrderIso hA.symm).toEquiv.toEmbedding.trans J
      have h0 : ((A.map φ).submatrix I' J').det = 0 :=
        (rank_le_iff_minors_zero (A.map φ) r).mp hle I' J'
      have hsub : (A.map φ).submatrix I' J' = φ.mapMatrix (A.submatrix I' J') := rfl
      rw [hsub, ← RingHom.map_det φ] at h0
      have h0' : (A.submatrix I' J').det = 0 := (map_eq_zero φ).mp h0
      have hre : A.submatrix I' J' =
          (A.submatrix I J).submatrix (Fin.castOrderIso hA.symm).toEquiv
            (Fin.castOrderIso hA.symm).toEquiv := by ext a b; rfl
      rw [hre, Matrix.det_submatrix_equiv_self] at h0'
      exact hdet h0'
lemma adjugate_eq_zero_of_rank_lt {r : ℕ} (M : Matrix (Fin r) (Fin r) K)
    (hr : M.rank + 1 < r) : M.adjugate = 0 := by
  ext i j
  rw [Matrix.adjugate_apply]
  let ei : Fin r → K := Pi.single i (1 : K)
  let N := M.updateRow j ei
  have hN_rank : N.rank ≤ M.rank + 1 := by
    rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
    have hle : Submodule.span K (Set.range N.row) ≤
        Submodule.span K (Set.range M.row) ⊔ Submodule.span K {ei} := by
      rw [Submodule.span_le]
      rintro v ⟨k, rfl⟩
      by_cases hk : k = j
      · subst hk
        apply Submodule.mem_sup_right
        have : N.row k = ei := by ext a; simp [N]
        rw [this]
        exact Submodule.subset_span (Set.mem_singleton _)
      · apply Submodule.mem_sup_left
        have : N.row k = M.row k := by ext a; simp [N, hk]
        rw [this]
        exact Submodule.subset_span ⟨k, rfl⟩
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span K (Set.range M.row)) (Submodule.span K {ei})
    have hmono := Submodule.finrank_mono hle
    have hsing : Module.finrank K (Submodule.span K {ei}) ≤ 1 := by
      by_cases h0 : ei = 0
      · rw [h0, Submodule.span_zero_singleton, finrank_bot]
        exact Nat.zero_le 1
      · rw [finrank_span_singleton h0]
    omega
  by_contra hne
  have hunit : IsUnit N := (Matrix.isUnit_iff_isUnit_det N).mpr (isUnit_iff_ne_zero.mpr hne)
  have hN_eq : N.rank = r := by simpa using Matrix.rank_unit hunit.unit
  omega
lemma adjugate_mul_submatrix_eq_zero_of_rank_eq {m n r : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (I : Fin r ↪ Fin m) (J : Fin r ↪ Fin n)
    (heq : (A.submatrix I J).rank = (A.submatrix I id).rank)
    (hlt : (A.submatrix I J).rank < r) :
    (A.submatrix I J).adjugate * A.submatrix I id = 0 := by
  have hle_col : Submodule.span K (Set.range (A.submatrix I J).col) ≤
      Submodule.span K (Set.range (A.submatrix I id).col) := by
    rw [Submodule.span_le]
    rintro v ⟨t, rfl⟩
    exact Submodule.subset_span ⟨J t, rfl⟩
  have hspan_eq : Submodule.span K (Set.range (A.submatrix I J).col) =
      Submodule.span K (Set.range (A.submatrix I id).col) := by
    apply Submodule.eq_of_le_of_finrank_eq hle_col
    rw [← Matrix.rank_eq_finrank_span_cols, ← Matrix.rank_eq_finrank_span_cols, heq]
  have hcol_mem : ∀ j : Fin n, ∃ c : Fin r → K, (A.submatrix I J).mulVec c = (A.submatrix I id).col j := by
    intro j
    have hj : (A.submatrix I id).col j ∈ Submodule.span K (Set.range (A.submatrix I J).col) := by
      rw [hspan_eq]
      exact Submodule.subset_span ⟨j, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hj
    rcases hj with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    ext i
    have := congrFun hc i
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this
  choose c hc using hcol_mem
  let M : Matrix (Fin r) (Fin n) K := fun k j => c j k
  have hfac : A.submatrix I id = A.submatrix I J * M := by
    ext i j
    rw [Matrix.mul_apply]
    have := congrFun (hc j) i
    simpa [Matrix.mulVec, dotProduct, Matrix.col_apply, M] using this.symm
  have hdet0 : (A.submatrix I J).det = 0 := by
    by_contra hne
    have hunit : IsUnit (A.submatrix I J) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)
    have hrk : (A.submatrix I J).rank = r := by simpa using Matrix.rank_unit hunit.unit
    omega
  rw [hfac, ← Matrix.mul_assoc, Matrix.adjugate_mul, hdet0, zero_smul, Matrix.zero_mul]
lemma submatrix_mul_adjugate_mul_eq_of_row_rank_eq {m n r : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (I : Fin r ↪ Fin m) (J : Fin r ↪ Fin n)
    (heq : A.rank = (A.submatrix I id).rank) :
    A.submatrix id J * (A.submatrix I J).adjugate * A.submatrix I id =
      (A.submatrix I J).det • A := by
  have hle_row : Submodule.span K (Set.range (A.submatrix I id).row) ≤
      Submodule.span K (Set.range A.row) := by
    rw [Submodule.span_le]
    rintro v ⟨t, rfl⟩
    exact Submodule.subset_span ⟨I t, rfl⟩
  have hspan_eq : Submodule.span K (Set.range (A.submatrix I id).row) =
      Submodule.span K (Set.range A.row) := by
    apply Submodule.eq_of_le_of_finrank_eq hle_row
    rw [← Matrix.rank_eq_finrank_span_row, ← Matrix.rank_eq_finrank_span_row, heq]
  have hrow_mem : ∀ i : Fin m, ∃ c : Fin r → K,
      ∑ t : Fin r, c t • (A.submatrix I id).row t = A.row i := by
    intro i
    have hi : A.row i ∈ Submodule.span K (Set.range (A.submatrix I id).row) := by
      rw [hspan_eq]
      exact Submodule.subset_span ⟨i, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun K).mp hi
  choose c hc using hrow_mem
  let M : Matrix (Fin m) (Fin r) K := fun i t => c i t
  have hfac : A = M * A.submatrix I id := by
    ext i j
    rw [Matrix.mul_apply]
    have := congrFun (hc i) j
    simpa [Matrix.row_apply, Matrix.submatrix_apply, M] using this.symm
  have hfacJ : A.submatrix id J = M * A.submatrix I J := by
    ext i t
    rw [Matrix.mul_apply]
    have := congrFun (hc i) (J t)
    simpa [Matrix.row_apply, Matrix.submatrix_apply, M] using this.symm
  calc
    A.submatrix id J * (A.submatrix I J).adjugate * A.submatrix I id
        = (M * A.submatrix I J) * (A.submatrix I J).adjugate * A.submatrix I id := by rw [hfacJ]
    _ = M * (A.submatrix I J * (A.submatrix I J).adjugate) * A.submatrix I id := by
        simp only [Matrix.mul_assoc]
    _ = M * ((A.submatrix I J).det • (1 : Matrix (Fin r) (Fin r) K)) * A.submatrix I id := by
        rw [Matrix.mul_adjugate]
    _ = (A.submatrix I J).det • (M * A.submatrix I id) := by
        simp [Matrix.mul_smul, Matrix.smul_mul]
    _ = (A.submatrix I J).det • A := by rw [← hfac]
lemma lemma_3_1_lt {m n r : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (I : Fin r ↪ Fin m) (J : Fin r ↪ Fin n) (hlt : A.rank < r) :
    (A.submatrix I J).adjugate * A.submatrix I id = 0 := by
  have h1 : (A.submatrix I J).rank ≤ (A.submatrix I id).rank :=
    Matrix.rank_submatrix_le (A.submatrix I id) id J
  have h2 : (A.submatrix I id).rank ≤ A.rank := Matrix.rank_submatrix_le A I id
  by_cases hsmall : (A.submatrix I J).rank + 1 < r
  · rw [adjugate_eq_zero_of_rank_lt _ hsmall, Matrix.zero_mul]
  · have heq : (A.submatrix I J).rank = (A.submatrix I id).rank := by omega
    exact adjugate_mul_submatrix_eq_zero_of_rank_eq A I J heq (by omega)
lemma lemma_3_1_le {m n r : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (I : Fin r ↪ Fin m) (J : Fin r ↪ Fin n) (hle : A.rank ≤ r) :
    A.submatrix id J * (A.submatrix I J).adjugate * A.submatrix I id =
      (A.submatrix I J).det • A := by
  have h1 : (A.submatrix I J).rank ≤ (A.submatrix I id).rank :=
    Matrix.rank_submatrix_le (A.submatrix I id) id J
  have h2 : (A.submatrix I id).rank ≤ A.rank := Matrix.rank_submatrix_le A I id
  by_cases hlt : (A.submatrix I id).rank < r
  · have hdet0 : (A.submatrix I J).det = 0 := by
      by_contra hne
      have hunit : IsUnit (A.submatrix I J) :=
        (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)
      have hrk : (A.submatrix I J).rank = r := by simpa using Matrix.rank_unit hunit.unit
      omega
    have hzero : (A.submatrix I J).adjugate * A.submatrix I id = 0 := by
      by_cases hsmall : (A.submatrix I J).rank + 1 < r
      · rw [adjugate_eq_zero_of_rank_lt _ hsmall, Matrix.zero_mul]
      · exact adjugate_mul_submatrix_eq_zero_of_rank_eq A I J (by omega) (by omega)
    rw [Matrix.mul_assoc, hzero, Matrix.mul_zero, hdet0, zero_smul]
  · have heq : A.rank = (A.submatrix I id).rank := by omega
    exact submatrix_mul_adjugate_mul_eq_of_row_rank_eq A I J heq
def matQ {R : Type*} [CommRing R] {n r : ℕ} (I J : Fin r ↪ Fin n)
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  fun a b => ∑ t : Fin r, if J t = a then ((A.submatrix I J).adjugate * A.submatrix I id) t b else 0
def matP {R : Type*} [CommRing R] {n r : ℕ} (I J : Fin r ↪ Fin n)
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  (A.submatrix I J).det • (1 : Matrix (Fin n) (Fin n) R) - matQ I J A
lemma mul_matQ_eq {R : Type*} [CommRing R] {n r : ℕ} (I J : Fin r ↪ Fin n)
    (A : Matrix (Fin n) (Fin n) R) :
    A * matQ I J A = A.submatrix id J * (A.submatrix I J).adjugate * A.submatrix I id := by
  rw [Matrix.mul_assoc]
  ext u b
  simp only [Matrix.mul_apply, matQ]
  calc
    ∑ a : Fin n, A u a * ∑ t : Fin r,
        (if J t = a then ((A.submatrix I J).adjugate * A.submatrix I id) t b else 0)
        = ∑ a : Fin n, ∑ t : Fin r,
            if J t = a then A u a * ((A.submatrix I J).adjugate * A.submatrix I id) t b else 0 := by
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun t _ => by split_ifs <;> simp
    _ = ∑ t : Fin r, ∑ a : Fin n,
          if J t = a then A u a * ((A.submatrix I J).adjugate * A.submatrix I id) t b else 0 :=
      sum_comm
    _ = ∑ t : Fin r, A u (J t) * ((A.submatrix I J).adjugate * A.submatrix I id) t b := by
      refine sum_congr rfl fun t _ => by
        simp only [Finset.sum_ite_eq, mem_univ, ↓reduceIte]
    _ = ∑ t : Fin r, A.submatrix id J u t *
          ((A.submatrix I J).adjugate * A.submatrix I id) t b := rfl
lemma lemma_3_2_lt {n r : ℕ} (I J : Fin r ↪ Fin n) (A : Matrix (Fin n) (Fin n) K)
    (hlt : A.rank < r) : matQ I J A = 0 ∧ matP I J A = 0 := by
  have hQ : matQ I J A = 0 := by
    ext a b
    simp [matQ, lemma_3_1_lt A I J hlt]
  have hdet : (A.submatrix I J).det = 0 := by
    by_contra hne
    have hunit : IsUnit (A.submatrix I J) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)
    have hrk : (A.submatrix I J).rank = r := by simpa using Matrix.rank_unit hunit.unit
    have hle : (A.submatrix I J).rank ≤ A.rank := Matrix.rank_submatrix_le A I J
    omega
  exact ⟨hQ, by simp [matP, hQ, hdet]⟩
lemma lemma_3_2_mul_eq_zero {n r : ℕ} (I J : Fin r ↪ Fin n) (A : Matrix (Fin n) (Fin n) K)
    (hle : A.rank ≤ r) : A * matP I J A = 0 := by
  rw [matP, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, mul_matQ_eq, lemma_3_1_le A I J hle,
    sub_self]
lemma lemma_3_2_range_eq_ker {n r : ℕ} (I J : Fin r ↪ Fin n) (A : Matrix (Fin n) (Fin n) K)
    (hr : A.rank = r) (hdet : (A.submatrix I J).det ≠ 0) :
    LinearMap.range (matP I J A).mulVecLin = LinearMap.ker A.mulVecLin := by
  have hle_sub : LinearMap.range (matP I J A).mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      lemma_3_2_mul_eq_zero I J A hr.le, Matrix.zero_mulVec]
  apply Submodule.eq_of_le_of_finrank_eq hle_sub
  apply le_antisymm (Submodule.finrank_mono hle_sub)
  have hker_dim : Module.finrank K (LinearMap.ker A.mulVecLin) = n - r := by
    have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    change A.rank + Module.finrank K (LinearMap.ker A.mulVecLin) = Module.finrank K (Fin n → K) at h
    rw [hr, Module.finrank_fin_fun] at h
    omega
  rw [hker_dim]
  let S : Finset (Fin n) := univ \ univ.image J
  have hScard : S.card = n - r := by
    rw [Finset.card_sdiff, Finset.inter_univ, card_univ, card_fin,
      card_image_of_injective _ J.injective, card_univ, card_fin]
  have hrow_li : LinearIndependent K (fun a : S => (matP I J A).row a.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have hcomp := congrFun hc a.1
    have hrow_eq : ∀ b : S, (matP I J A).row b.1 a.1 =
        if b = a then (A.submatrix I J).det else 0 := by
      intro b
      have hb_not : ∀ t : Fin r, J t ≠ b.1 := by
        intro t ht
        have hmem := b.2
        simp only [S, Finset.mem_sdiff, mem_univ, Finset.mem_image, true_and, not_exists] at hmem
        exact hmem t ht
      have hQ0 : matQ I J A b.1 a.1 = 0 := by
        simp [matQ, hb_not]
      simp only [Matrix.row_apply, matP, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        hQ0, sub_zero, smul_eq_mul]
      by_cases hba : b = a
      · subst hba; simp
      · have hne : b.1 ≠ a.1 := fun h => hba (Subtype.ext h)
        simp [hba, hne]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hrow_eq] at hcomp
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte] at hcomp
    exact (mul_eq_zero.mp hcomp).resolve_right hdet
  have hrank_ge : S.card ≤ (matP I J A).rank := by
    rw [Matrix.rank_eq_finrank_span_row]
    have hsub : Submodule.span K (Set.range (fun a : S => (matP I J A).row a.1)) ≤
        Submodule.span K (Set.range (matP I J A).row) := by
      rw [Submodule.span_le]
      rintro v ⟨a, rfl⟩
      exact Submodule.subset_span ⟨a.1, rfl⟩
    have hfin := linearIndependent_iff_card_eq_finrank_span.mp hrow_li
    rw [card_coe, Set.finrank] at hfin
    rw [hfin]
    exact Submodule.finrank_mono hsub
  change n - r ≤ (matP I J A).rank
  omega
end MatrixIdentities
section LocalRank
abbrev TensorIdx (d n : ℕ) := (Fin d → Fin n) × Fin n
abbrev Tensor (d n : ℕ) (K : Type*) := TensorIdx d n → K
def mapT {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L) {d n : ℕ}
    (T : Tensor d n K) : Tensor d n L :=
  fun idx => φ (T idx)
def evalT {K : Type*} [CommSemiring K] {d n : ℕ} (T : Tensor d n K)
    (x : Fin d → Fin n → K) : Fin n → K :=
  fun j => ∑ u : Fin d → Fin n, T (u, j) * ∏ k : Fin d, x k (u k)
def sliceLast {K : Type*} [CommSemiring K] {d n : ℕ} (T : Tensor (d + 1) n K)
    (v : Fin n → K) : Tensor d n K :=
  fun ⟨u, j⟩ => ∑ a : Fin n, T (Fin.snoc u a, j) * v a
def matSlice {K : Type*} [CommSemiring K] {d n : ℕ} (T : Tensor d n K)
    (x : Fin d → Fin n → K) (i : Fin d) : Matrix (Fin n) (Fin n) K :=
  fun j a => ∑ u : Fin d → Fin n,
    if u i = a then T (u, j) * ∏ k ∈ univ.erase i, x k (u k) else 0
lemma evalT_snoc {K : Type*} [CommSemiring K] {d n : ℕ} (T : Tensor (d + 1) n K)
    (x : Fin d → Fin n → K) (v : Fin n → K) :
    evalT (sliceLast T v) x = evalT T (Fin.snoc x v) := by
  ext j
  simp only [evalT, sliceLast]
  let e : (Fin d → Fin n) × Fin n ≃ (Fin (d + 1) → Fin n) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun u => (Fin.init u, u (Fin.last d))
      left_inv := fun ⟨u, a⟩ => by ext <;> simp [Fin.init_snoc, snoc_last]
      right_inv := fun u => Fin.snoc_init_self u }
  let xv : Fin (d + 1) → Fin n → K := Fin.snoc x v
  rw [← sum_equiv e (fun p => T (e p, j) * ∏ k : Fin (d + 1), xv k (e p k))
      (fun u => T (u, j) * ∏ k : Fin (d + 1), xv k (u k)) (fun _ => rfl)]
  rw [sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [Fin.prod_univ_castSucc]
  simp only [e, coe_fn_mk, xv, snoc_castSucc, snoc_last]
  ring
lemma matSlice_mulVec {K : Type*} [CommSemiring K] {d n : ℕ} (T : Tensor d n K)
    (x : Fin d → Fin n → K) (i : Fin d) (v : Fin n → K) :
    (matSlice T x i).mulVec v = evalT T (update x i v) := by
  ext j
  simp only [Matrix.mulVec, dotProduct, matSlice, evalT]
  calc
    ∑ a : Fin n,
        (∑ u : Fin d → Fin n,
          if u i = a then T (u, j) * ∏ k ∈ univ.erase i, x k (u k) else 0) * v a
        = ∑ a : Fin n, ∑ u : Fin d → Fin n,
            if u i = a then T (u, j) * (∏ k ∈ univ.erase i, x k (u k)) * v a else 0 := by
      refine sum_congr rfl fun a _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun u _ => by split_ifs <;> simp [mul_assoc]
    _ = ∑ u : Fin d → Fin n, ∑ a : Fin n,
          if u i = a then T (u, j) * (∏ k ∈ univ.erase i, x k (u k)) * v a else 0 :=
      sum_comm
    _ = ∑ u : Fin d → Fin n,
          T (u, j) * (∏ k ∈ univ.erase i, x k (u k)) * v (u i) := by
      refine sum_congr rfl fun u _ => by simp
    _ = ∑ u : Fin d → Fin n, T (u, j) * ∏ k : Fin d, update x i v k (u k) := by
      refine sum_congr rfl fun u _ => ?_
      rw [← Finset.mul_prod_erase univ _ (mem_univ i), Function.update_self]
      have hprod : ∏ k ∈ univ.erase i, update x i v k (u k) =
          ∏ k ∈ univ.erase i, x k (u k) := by
        refine prod_congr rfl fun k hk => ?_
        rw [Function.update_of_ne (ne_of_mem_erase hk)]
      rw [hprod]
      ring
lemma matSlice_indep {K : Type*} [CommSemiring K] {d n : ℕ} (T : Tensor d n K)
    (x : Fin d → Fin n → K) (i : Fin d) (v : Fin n → K) :
    matSlice T (update x i v) i = matSlice T x i := by
  ext j a
  simp only [matSlice]
  refine sum_congr rfl fun u _ => ?_
  split_ifs
  · congr 1
    refine prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hk)]
  · rfl
lemma matSlice_mapT {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L) {d n : ℕ}
    (T : Tensor d n K) (x : Fin d → Fin n → K) (i : Fin d) :
    matSlice (mapT φ T) (fun k a => φ (x k a)) i = (matSlice T x i).map φ := by
  ext j a
  simp only [matSlice, mapT, Matrix.map_apply, map_sum]
  refine sum_congr rfl fun u _ => ?_
  split_ifs
  · rw [map_mul, map_prod]
  · rw [map_zero]
lemma sliceLast_mapT {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L) {d n : ℕ}
    (T : Tensor (d + 1) n K) (v : Fin n → K) :
    sliceLast (mapT φ T) (fun a => φ (v a)) = mapT φ (sliceLast T v) := by
  ext ⟨u, j⟩
  simp only [sliceLast, mapT, map_sum, map_mul]
lemma matSlice_sliceLast {K : Type*} [CommSemiring K] {d n : ℕ} (T : Tensor (d + 1) n K)
    (v : Fin n → K) (x : Fin d → Fin n → K) (i : Fin d) :
    matSlice (sliceLast T v) x i = matSlice T (Fin.snoc x v) i.castSucc := by
  ext j a
  let ea : Fin n → K := Pi.single a (1 : K)
  let xv : Fin (d + 1) → Fin n → K := Fin.snoc x v
  have h1 := congrFun (matSlice_mulVec (sliceLast T v) x i ea) j
  have h2 := congrFun (matSlice_mulVec T xv i.castSucc ea) j
  have hupd : Fin.snoc (update x i ea) v = update xv i.castSucc ea := by
    ext k b
    refine Fin.lastCases ?_ (fun t => ?_) k
    · simp [xv, snoc_last, Function.update_of_ne (castSucc_ne_last i).symm]
    · by_cases ht : t = i
      · subst ht; simp [xv, snoc_castSucc]
      · simp [xv, snoc_castSucc, ht]
  rw [evalT_snoc, hupd, ← h2] at h1
  simpa [Matrix.mulVec, dotProduct, ea, Pi.single_apply, xv] using h1
lemma matSlice_zero {K : Type*} [CommSemiring K] {d n : ℕ} (x : Fin d → Fin n → K) (i : Fin d) :
    matSlice (0 : Tensor d n K) x i = 0 := by
  ext j a; simp [matSlice]
lemma sliceLast_zero {K : Type*} [CommSemiring K] {d n : ℕ} (T : Tensor (d + 1) n K) :
    sliceLast T 0 = 0 := by
  ext ⟨u, j⟩; simp [sliceLast]
def colexLe : ∀ {m : ℕ}, (Fin (m + 1) → ℕ) → (Fin (m + 1) → ℕ) → Prop
  | 0, a, b => a 0 ≤ b 0
  | m + 1, a, b =>
      a (Fin.last (m + 1)) < b (Fin.last (m + 1)) ∨
      (a (Fin.last (m + 1)) = b (Fin.last (m + 1)) ∧ colexLe (Fin.init a) (Fin.init b))
instance instDecidableColexLe : ∀ {m : ℕ} (a b : Fin (m + 1) → ℕ), Decidable (colexLe a b)
  | 0, a, b => inferInstanceAs (Decidable (a 0 ≤ b 0))
  | m + 1, a, b =>
      letI := instDecidableColexLe (Fin.init a) (Fin.init b)
      inferInstanceAs (Decidable (a (Fin.last (m + 1)) < b (Fin.last (m + 1)) ∨
        (a (Fin.last (m + 1)) = b (Fin.last (m + 1)) ∧ colexLe (Fin.init a) (Fin.init b))))
lemma colexLe_refl : ∀ {m : ℕ} (a : Fin (m + 1) → ℕ), colexLe a a
  | 0, _ => le_rfl
  | _ + 1, a => Or.inr ⟨rfl, colexLe_refl (Fin.init a)⟩
lemma colexLe_trans : ∀ {m : ℕ} {a b c : Fin (m + 1) → ℕ},
    colexLe a b → colexLe b c → colexLe a c
  | 0, _, _, _, h1, h2 => le_trans h1 h2
  | _ + 1, _, _, _, h1, h2 => by
    rcases h1 with h1 | ⟨he1, hi1⟩
    · rcases h2 with h2 | ⟨he2, _⟩
      · exact Or.inl (lt_trans h1 h2)
      · exact Or.inl (he2 ▸ h1)
    · rcases h2 with h2 | ⟨he2, hi2⟩
      · exact Or.inl (he1 ▸ h2)
      · exact Or.inr ⟨he1.trans he2, colexLe_trans hi1 hi2⟩
lemma colexLe_antisymm : ∀ {m : ℕ} {a b : Fin (m + 1) → ℕ},
    colexLe a b → colexLe b a → a = b
  | 0, a, b, h1, h2 => by
    ext i; fin_cases i; exact le_antisymm h1 h2
  | m + 1, a, b, h1, h2 => by
    have hlast : a (Fin.last (m + 1)) = b (Fin.last (m + 1)) := by
      rcases h1 with h1 | ⟨he1, _⟩ <;> rcases h2 with h2 | ⟨he2, _⟩ <;> omega
    have hinit : Fin.init a = Fin.init b := by
      rcases h1 with h1 | ⟨_, hi1⟩
      · omega
      · rcases h2 with h2 | ⟨_, hi2⟩
        · omega
        · exact colexLe_antisymm hi1 hi2
    ext i
    refine Fin.lastCases hlast (fun j => ?_) i
    exact congrFun hinit j
lemma colexLe_total : ∀ {m : ℕ} (a b : Fin (m + 1) → ℕ), colexLe a b ∨ colexLe b a
  | 0, a, b => le_total (a 0) (b 0)
  | m + 1, a, b => by
    rcases lt_trichotomy (a (Fin.last (m + 1))) (b (Fin.last (m + 1))) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases colexLe_total (Fin.init a) (Fin.init b) with h | h
      · exact Or.inl (Or.inr ⟨heq, h⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, h⟩)
    · exact Or.inr (Or.inl hgt)
lemma colexLe_zero : ∀ {m : ℕ} (r : Fin (m + 1) → ℕ), colexLe (fun _ => 0) r
  | 0, _ => Nat.zero_le _
  | m + 1, r => by
    by_cases h0 : r (Fin.last (m + 1)) = 0
    · exact Or.inr ⟨h0.symm, colexLe_zero (Fin.init r)⟩
    · exact Or.inl (Nat.pos_of_ne_zero h0)
lemma exists_colexMax {m : ℕ} (S : Finset (Fin (m + 1) → ℕ)) (hS : S.Nonempty) :
    ∃ r ∈ S, ∀ s ∈ S, colexLe s r := by
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | insert a T ha ih =>
    by_cases hT : T.Nonempty
    · obtain ⟨r, hrT, hmax⟩ := ih hT
      rcases colexLe_total a r with har | hra
      · refine ⟨r, Finset.mem_insert_of_mem hrT, fun s hs => ?_⟩
        rcases Finset.mem_insert.mp hs with rfl | hsT
        · exact har
        · exact hmax s hsT
      · refine ⟨a, Finset.mem_insert_self a T, fun s hs => ?_⟩
        rcases Finset.mem_insert.mp hs with rfl | hsT
        · exact colexLe_refl _
        · exact colexLe_trans (hmax s hsT) hra
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      subst hT
      exact ⟨a, Finset.mem_singleton_self a, fun s hs => by
        rcases Finset.mem_singleton.mp hs with rfl; exact colexLe_refl _⟩
noncomputable def colexMax {m : ℕ} (S : Finset (Fin (m + 1) → ℕ)) (hS : S.Nonempty) :
    Fin (m + 1) → ℕ :=
  Classical.choose (exists_colexMax S hS)
lemma colexMax_mem {m : ℕ} (S : Finset (Fin (m + 1) → ℕ)) (hS : S.Nonempty) :
    colexMax S hS ∈ S :=
  (Classical.choose_spec (exists_colexMax S hS)).1
lemma le_colexMax {m : ℕ} (S : Finset (Fin (m + 1) → ℕ)) (hS : S.Nonempty)
    {s : Fin (m + 1) → ℕ} (hs : s ∈ S) : colexLe s (colexMax S hS) :=
  (Classical.choose_spec (exists_colexMax S hS)).2 s hs
lemma colexMax_le_iff {m : ℕ} (S : Finset (Fin (m + 1) → ℕ)) (hS : S.Nonempty)
    (r : Fin (m + 1) → ℕ) :
    colexLe (colexMax S hS) r ↔ ∀ s ∈ S, colexLe s r :=
  ⟨fun h _ hs => colexLe_trans (le_colexMax S hS hs) h,
   fun h => h _ (colexMax_mem S hS)⟩
open scoped Classical in
noncomputable def LR_overAux (F : Type*) [Field F] :
    ∀ {m n : ℕ}, Tensor (m + 1) n F → (Fin (m + 1) → Fin n → F) →
      { r : Fin (m + 1) → ℕ // ∀ i, r i ≤ n }
  | 0, n, T, p =>
      ⟨fun _ => (matSlice T p 0).rank, fun _ => by
        simpa using Matrix.rank_le_width (matSlice T p 0)⟩
  | m + 1, n, T, p =>
      let box : Finset (Fin (m + 1) → ℕ) :=
        (univ : Finset (Fin (m + 1) → Fin (n + 1))).image (fun f i => (f i).1)
      let S : Finset (Fin (m + 1) → ℕ) :=
        box.filter (fun r => ∃ x : Fin n → F,
          (matSlice T p (Fin.last (m + 1))).mulVec x = 0 ∧
          (LR_overAux F (sliceLast T x) (Fin.init p)).1 = r)
      have hS_ne : S.Nonempty := by
        let r0 := LR_overAux F (sliceLast T 0) (Fin.init p)
        refine ⟨r0.1, mem_filter.mpr ⟨?_, 0, Matrix.mulVec_zero _, rfl⟩⟩
        rw [Finset.mem_image]
        exact ⟨fun i => ⟨r0.1 i, Nat.lt_succ_of_le (r0.2 i)⟩, mem_univ _, rfl⟩
      have hmem : colexMax S hS_ne ∈ box := (mem_filter.mp (colexMax_mem S hS_ne)).1
      ⟨Fin.snoc (colexMax S hS_ne) (matSlice T p (Fin.last (m + 1))).rank, fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [snoc_last]
          simpa using Matrix.rank_le_width (matSlice T p (Fin.last (m + 1)))
        · simp only [snoc_castSucc]
          rcases Finset.mem_image.mp hmem with ⟨f, _, hf⟩
          rw [← hf]
          exact Nat.lt_succ_iff.mp (f j).2⟩
noncomputable def LR_over (F : Type*) [Field F] {m n : ℕ}
    (T : Tensor (m + 1) n F) (p : Fin (m + 1) → Fin n → F) : Fin (m + 1) → ℕ :=
  (LR_overAux F T p).1
lemma LR_over_last (F : Type*) [Field F] {m n : ℕ}
    (T : Tensor (m + 1) n F) (p : Fin (m + 1) → Fin n → F) :
    LR_over F T p (Fin.last m) = (matSlice T p (Fin.last m)).rank := by
  cases m with
  | zero => rfl
  | succ m => simp [LR_over, LR_overAux]
open scoped Classical in
lemma LR_over_succ_le_iff (F : Type*) [Field F] {m n : ℕ}
    (T : Tensor (m + 2) n F) (p : Fin (m + 2) → Fin n → F) (r : Fin (m + 2) → ℕ) :
    colexLe (LR_over F T p) r ↔
      (matSlice T p (Fin.last (m + 1))).rank < r (Fin.last (m + 1)) ∨
      ((matSlice T p (Fin.last (m + 1))).rank = r (Fin.last (m + 1)) ∧
        ∀ x : Fin n → F, (matSlice T p (Fin.last (m + 1))).mulVec x = 0 →
          colexLe (LR_over F (sliceLast T x) (Fin.init p)) (Fin.init r)) := by
  conv_lhs => unfold LR_over LR_overAux
  dsimp only
  rw [colexLe, snoc_last, Fin.init_snoc]
  refine or_congr Iff.rfl (and_congr Iff.rfl ?_)
  refine (colexMax_le_iff _ _ _).trans ?_
  constructor
  · intro h x hx
    apply h
    rw [mem_filter]
    refine ⟨?_, x, hx, rfl⟩
    rw [Finset.mem_image]
    exact ⟨fun i => ⟨(LR_overAux F (sliceLast T x) (Fin.init p)).1 i,
      Nat.lt_succ_of_le ((LR_overAux F (sliceLast T x) (Fin.init p)).2 i)⟩,
      mem_univ _, rfl⟩
  · intro h s hs
    rcases (mem_filter.mp hs).2 with ⟨x, hx, rfl⟩
    exact h x hx
open scoped Classical in
lemma LR_over_succ_exists_ker (F : Type*) [Field F] {m n : ℕ}
    (T : Tensor (m + 2) n F) (p : Fin (m + 2) → Fin n → F) :
    ∃ x : Fin n → F, (matSlice T p (Fin.last (m + 1))).mulVec x = 0 ∧
      LR_over F (sliceLast T x) (Fin.init p) = Fin.init (LR_over F T p) := by
  have hmem := colexMax_mem
    (((univ : Finset (Fin (m + 1) → Fin (n + 1))).image (fun f i => (f i).1)).filter
      (fun r => ∃ x : Fin n → F, (matSlice T p (Fin.last (m + 1))).mulVec x = 0 ∧
        (LR_overAux F (sliceLast T x) (Fin.init p)).1 = r))
    (by
      let r0 := LR_overAux F (sliceLast T 0) (Fin.init p)
      refine ⟨r0.1, mem_filter.mpr ⟨?_, 0, Matrix.mulVec_zero _, rfl⟩⟩
      rw [Finset.mem_image]
      exact ⟨fun i => ⟨r0.1 i, Nat.lt_succ_of_le (r0.2 i)⟩, mem_univ _, rfl⟩)
  rcases (mem_filter.mp hmem).2 with ⟨x, hx, hEq⟩
  refine ⟨x, hx, ?_⟩
  conv_rhs => unfold LR_over LR_overAux
  dsimp only
  rw [Fin.init_snoc]
  exact hEq
lemma LR_over_zero_tensor (F : Type*) [Field F] :
    ∀ {m n : ℕ} (p : Fin (m + 1) → Fin n → F), LR_over F (0 : Tensor (m + 1) n F) p = 0
  | 0, _, p => by
    ext i; fin_cases i
    simp [LR_over, LR_overAux, matSlice_zero, Matrix.rank_zero]
  | m + 1, n, p => by
    apply colexLe_antisymm
    · rw [LR_over_succ_le_iff]
      right
      refine ⟨by simp [matSlice_zero, Matrix.rank_zero], fun x _ => ?_⟩
      have h0 : sliceLast (0 : Tensor (m + 2) n F) x = 0 := by ext ⟨u, j⟩; simp [sliceLast]
      rw [h0, LR_over_zero_tensor F (Fin.init p)]
      exact colexLe_refl _
    · exact colexLe_zero _
lemma LR_over_map_ge {K L : Type*} [Field K] [Field L] (φ : K →+* L) :
    ∀ {m n : ℕ} (T : Tensor (m + 1) n K) (p : Fin (m + 1) → Fin n → K),
      colexLe (LR_over K T p) (LR_over L (mapT φ T) (fun i a => φ (p i a)))
  | 0, _, T, p => by
    change (matSlice T p 0).rank ≤ (matSlice (mapT φ T) (fun i a => φ (p i a)) 0).rank
    rw [matSlice_mapT, rank_map_eq]
  | m + 1, n, T, p => by
    rw [LR_over_succ_le_iff]
    have hlast : (matSlice T p (Fin.last (m + 1))).rank =
        LR_over L (mapT φ T) (fun i a => φ (p i a)) (Fin.last (m + 1)) := by
      rw [LR_over_last, matSlice_mapT, rank_map_eq]
    right
    refine ⟨hlast, fun x hx => ?_⟩
    have hxL : (matSlice (mapT φ T) (fun i a => φ (p i a)) (Fin.last (m + 1))).mulVec (fun a => φ (x a)) = 0 := by
      rw [matSlice_mapT]
      ext j
      have h0 := congrFun hx j
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at h0 ⊢
      rw [← map_zero φ, ← h0, map_sum]
      refine sum_congr rfl fun a _ => (map_mul φ _ _).symm
    have h1 : colexLe (LR_over K (sliceLast T x) (Fin.init p))
        (LR_over L (mapT φ (sliceLast T x)) (fun i a => φ (Fin.init p i a))) :=
      LR_over_map_ge φ (sliceLast T x) (Fin.init p)
    have h2 : colexLe (LR_over L (sliceLast (mapT φ T) (fun a => φ (x a)))
          (Fin.init (fun i a => φ (p i a))))
        (Fin.init (LR_over L (mapT φ T) (fun i a => φ (p i a)))) := by
      have hle := colexLe_refl (LR_over L (mapT φ T) (fun i a => φ (p i a)))
      rw [LR_over_succ_le_iff] at hle
      rcases hle with hlt | ⟨_, hall⟩
      · rw [LR_over_last] at hlt; exact (lt_irrefl _ hlt).elim
      · exact hall (fun a => φ (x a)) hxL
    rw [sliceLast_mapT] at h2
    exact colexLe_trans h1 h2
lemma lemma_5_9 (F : Type*) [Field F] {m n : ℕ}
    (T : Tensor (m + 2) n F) (p : Fin (m + 2) → Fin n → F) (r : Fin (m + 2) → ℕ) :
    colexLe (LR_over F T p) r ↔
      (matSlice T p (Fin.last (m + 1))).rank ≤ r (Fin.last (m + 1)) ∧
      ∀ (I J : Fin (r (Fin.last (m + 1))) ↪ Fin n) (v : Fin n → F),
        colexLe (LR_over F (sliceLast T (matP I J (matSlice T p (Fin.last (m + 1))) *ᵥ v))
          (Fin.init p)) (Fin.init r) := by
  set A := matSlice T p (Fin.last (m + 1))
  set rd := r (Fin.last (m + 1))
  rw [LR_over_succ_le_iff]
  constructor
  · rintro (hlt | ⟨heq, hall⟩)
    · refine ⟨hlt.le, fun I J v => ?_⟩
      have hP0 := (lemma_3_2_lt I J A hlt).2
      rw [hP0, Matrix.zero_mulVec, sliceLast_zero, LR_over_zero_tensor]
      exact colexLe_zero _
    · refine ⟨heq.le, fun I J v => hall _ ?_⟩
      rw [Matrix.mulVec_mulVec, lemma_3_2_mul_eq_zero I J A heq.le, Matrix.zero_mulVec]
  · rintro ⟨hle, hall⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · right
      refine ⟨heq, fun x hx => ?_⟩
      obtain ⟨I₀, J₀, hdet₀⟩ := exists_submatrix_det_ne_zero A
      let I : Fin rd ↪ Fin n := (Fin.castOrderIso heq.symm).toEquiv.toEmbedding.trans I₀
      let J : Fin rd ↪ Fin n := (Fin.castOrderIso heq.symm).toEquiv.toEmbedding.trans J₀
      have hdet : (A.submatrix I J).det ≠ 0 := by
        have hre : A.submatrix I J =
            (A.submatrix I₀ J₀).submatrix (Fin.castOrderIso heq.symm).toEquiv
              (Fin.castOrderIso heq.symm).toEquiv := by ext a b; rfl
        rw [hre, Matrix.det_submatrix_equiv_self]
        exact hdet₀
      have hrange := lemma_3_2_range_eq_ker I J A heq hdet
      have hx_mem : x ∈ LinearMap.range (matP I J A).mulVecLin := by
        rw [hrange]; exact hx
      rcases hx_mem with ⟨v, hv⟩
      rw [← hv]
      exact hall I J v
end LocalRank
section Rigidity
lemma map_adjugate_eq {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S) {r : ℕ}
    (M : Matrix (Fin r) (Fin r) R) :
    M.adjugate.map ψ = (M.map ψ).adjugate := by
  ext i j
  simp only [Matrix.map_apply, Matrix.adjugate_apply]
  have h1 : ψ (M.updateRow j (Pi.single i 1)).det =
      ((M.updateRow j (Pi.single i 1)).map ψ).det := by
    simpa [RingHom.mapMatrix_apply] using RingHom.map_det ψ (M.updateRow j (Pi.single i 1))
  rw [h1]
  congr 1
  ext a b
  by_cases ha : a = j
  · subst ha
    by_cases hb : b = i
    · subst hb; simp
    · simp [hb]
  · simp [ha]
lemma map_matQ {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S) {n r : ℕ}
    (I J : Fin r ↪ Fin n) (A : Matrix (Fin n) (Fin n) R) :
    (matQ I J A).map ψ = matQ I J (A.map ψ) := by
  ext a b
  simp only [Matrix.map_apply, matQ, map_sum]
  refine sum_congr rfl fun t _ => ?_
  split_ifs
  · simp only [Matrix.mul_apply, map_sum, map_mul]
    refine sum_congr rfl fun k _ => ?_
    have hadj := congrFun (congrFun (map_adjugate_eq ψ (A.submatrix I J)) t) k
    simp only [Matrix.map_apply] at hadj
    have hsub : (A.submatrix I J).map ψ = (A.map ψ).submatrix I J := by ext u v; rfl
    rw [hsub] at hadj
    rw [hadj]
    rfl
  · rw [map_zero]
lemma map_matP {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S) {n r : ℕ}
    (I J : Fin r ↪ Fin n) (A : Matrix (Fin n) (Fin n) R) :
    (matP I J A).map ψ = matP I J (A.map ψ) := by
  ext a b
  simp only [Matrix.map_apply, matP, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub,
    map_mul]
  have hdet : ψ (A.submatrix I J).det = ((A.map ψ).submatrix I J).det := by
    have h1 : ψ (A.submatrix I J).det = ((A.submatrix I J).map ψ).det := by
      simpa [RingHom.mapMatrix_apply] using RingHom.map_det ψ (A.submatrix I J)
    have hsub : (A.submatrix I J).map ψ = (A.map ψ).submatrix I J := by ext u v; rfl
    rw [h1, hsub]
  have hQ := congrFun (congrFun (map_matQ ψ I J A) a) b
  simp only [Matrix.map_apply] at hQ
  rw [hdet, hQ]
  by_cases hab : a = b
  · subst hab; simp
  · simp [Matrix.one_apply_ne hab]
lemma totalDegree_X_le {σ K : Type*} [CommSemiring K] (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ K).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]
  simpa using totalDegree_monomial_le (Finsupp.single i 1) (1 : K)
lemma totalDegree_zsmul_le {σ K : Type*} [CommRing K] (z : ℤ) (f : MvPolynomial σ K) :
    (z • f).totalDegree ≤ f.totalDegree := by
  have h : z • f = MvPolynomial.C (z : K) * f := by
    rw [zsmul_eq_mul, map_intCast]
  rw [h]
  calc (MvPolynomial.C (z : K) * f).totalDegree
      ≤ (MvPolynomial.C (z : K)).totalDegree + f.totalDegree := totalDegree_mul _ _
    _ = f.totalDegree := by rw [totalDegree_C, zero_add]
lemma totalDegree_det_le {σ K : Type*} [CommRing K] {r : ℕ}
    (A : Matrix (Fin r) (Fin r) (MvPolynomial σ K)) (B : ℕ)
    (hB : ∀ i j, (A i j).totalDegree ≤ B) :
    A.det.totalDegree ≤ r * B := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro π _
  refine (totalDegree_zsmul_le _ _).trans ?_
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i : Fin r, (A (π i) i).totalDegree
      ≤ ∑ _i : Fin r, B := sum_le_sum fun i _ => hB (π i) i
    _ = r * B := by simp
lemma totalDegree_adjugate_le {σ K : Type*} [CommRing K] {r : ℕ}
    (A : Matrix (Fin r) (Fin r) (MvPolynomial σ K))
    (hA : ∀ i j, (A i j).totalDegree ≤ 1) (a b : Fin r) :
    (A.adjugate a b).totalDegree ≤ r - 1 := by
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro π _
  refine (totalDegree_zsmul_le _ _).trans ?_
  refine (totalDegree_finsetProd _ _).trans ?_
  let k0 : Fin r := π.symm b
  rw [← add_sum_erase univ _ (mem_univ k0)]
  have h0 : ((A.updateRow b (Pi.single a 1)) (π k0) k0).totalDegree = 0 := by
    have hπ : π k0 = b := π.apply_symm_apply b
    rw [hπ, Matrix.updateRow_self]
    by_cases hk : k0 = a
    · subst hk; simp
    · simp [Pi.single_eq_of_ne hk]
  rw [h0, zero_add]
  calc ∑ i ∈ univ.erase k0, ((A.updateRow b (Pi.single a 1)) (π i) i).totalDegree
      ≤ ∑ _i ∈ univ.erase k0, 1 := by
        refine sum_le_sum fun i hi => ?_
        have hne : π i ≠ b := by
          intro heq
          have : i = k0 := by
            have := congrArg π.symm heq
            simpa [k0] using this
          exact (ne_of_mem_erase hi) this
        rw [Matrix.updateRow_ne hne]
        exact hA (π i) i
    _ = r - 1 := by simp [card_erase_of_mem (mem_univ k0)]
lemma totalDegree_matQ_le {σ K : Type*} [CommRing K] {n r : ℕ}
    (I J : Fin r ↪ Fin n) (A : Matrix (Fin n) (Fin n) (MvPolynomial σ K))
    (hA : ∀ i j, (A i j).totalDegree ≤ 1) (a b : Fin n) :
    (matQ I J A a b).totalDegree ≤ r := by
  unfold matQ
  refine (totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro t _
  split_ifs
  · rw [Matrix.mul_apply]
    refine (totalDegree_finsetSum _ _).trans ?_
    rw [Finset.sup_le_iff]
    intro k _
    have hr : 1 ≤ r := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact elim0 t)
    refine (totalDegree_mul _ _).trans ?_
    have h1 := totalDegree_adjugate_le (A.submatrix I J) (fun u v => hA (I u) (J v)) t k
    have h2 : (A.submatrix I id k b).totalDegree ≤ 1 := hA (I k) b
    omega
  · simp
lemma totalDegree_matP_le {σ K : Type*} [CommRing K] {n r : ℕ}
    (I J : Fin r ↪ Fin n) (A : Matrix (Fin n) (Fin n) (MvPolynomial σ K))
    (hA : ∀ i j, (A i j).totalDegree ≤ 1) (a b : Fin n) :
    (matP I J A a b).totalDegree ≤ r := by
  unfold matP
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (totalDegree_matQ_le I J A hA a b))
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.one_apply_eq, mul_one]
    have h := totalDegree_det_le (A.submatrix I J) 1 (fun u v => hA (I u) (J v))
    simpa using h
  · simp [Matrix.one_apply_ne hab]
lemma totalDegree_eval₂_C_le {α β K : Type*} [CommSemiring K]
    (H : α → MvPolynomial β K) (B : ℕ) (hB : ∀ a, (H a).totalDegree ≤ B)
    (f : MvPolynomial α K) :
    (MvPolynomial.eval₂ MvPolynomial.C H f).totalDegree ≤ f.totalDegree * B := by
  change (MvPolynomial.eval₂Hom MvPolynomial.C H f).totalDegree ≤ f.totalDegree * B
  conv_lhs => rw [f.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro μ hμ
  change (MvPolynomial.eval₂ MvPolynomial.C H (MvPolynomial.monomial μ (f.coeff μ))).totalDegree ≤ _
  rw [MvPolynomial.eval₂_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  rw [Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ a ∈ μ.support, ((H a) ^ (μ a)).totalDegree
      ≤ ∑ a ∈ μ.support, μ a * B := by
        refine sum_le_sum fun a _ => ?_
        refine (totalDegree_pow _ _).trans ?_
        exact Nat.mul_le_mul_left (μ a) (hB a)
    _ = (μ.sum fun _ e => e) * B := by rw [← sum_mul, Finsupp.sum]
    _ ≤ f.totalDegree * B := by
        refine Nat.mul_le_mul_right B ?_
        exact MvPolynomial.le_totalDegree hμ
noncomputable def Tdeg {σ τ K : Type*} [CommSemiring K]
    (F : MvPolynomial σ (MvPolynomial τ K)) : ℕ :=
  F.support.sup (fun μ => (F.coeff μ).totalDegree)
lemma coeff_totalDegree_le_Tdeg {σ τ K : Type*} [CommSemiring K]
    (F : MvPolynomial σ (MvPolynomial τ K)) (μ : σ →₀ ℕ) :
    (F.coeff μ).totalDegree ≤ Tdeg F := by
  by_cases h : μ ∈ F.support
  · exact Finset.le_sup (f := fun ν => (F.coeff ν).totalDegree) h
  · rw [MvPolynomial.notMem_support_iff.mp h, totalDegree_zero]
    exact Nat.zero_le _
lemma Tdeg_le_iff {σ τ K : Type*} [CommSemiring K]
    (F : MvPolynomial σ (MvPolynomial τ K)) (B : ℕ) :
    Tdeg F ≤ B ↔ ∀ μ, (F.coeff μ).totalDegree ≤ B := by
  constructor
  · intro h μ; exact (coeff_totalDegree_le_Tdeg F μ).trans h
  · intro h; exact Finset.sup_le fun μ _ => h μ
lemma Tdeg_zero {σ τ K : Type*} [CommSemiring K] :
    Tdeg (0 : MvPolynomial σ (MvPolynomial τ K)) = 0 := by
  simp [Tdeg]
lemma Tdeg_C {σ τ K : Type*} [CommSemiring K] (c : MvPolynomial τ K) :
    Tdeg (MvPolynomial.C c : MvPolynomial σ (MvPolynomial τ K)) ≤ c.totalDegree := by
  classical
  rw [Tdeg_le_iff]
  intro μ
  rw [MvPolynomial.coeff_C]
  split_ifs <;> simp
lemma Tdeg_X {σ τ K : Type*} [CommSemiring K] (i : σ) :
    Tdeg (MvPolynomial.X i : MvPolynomial σ (MvPolynomial τ K)) = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  rw [Tdeg_le_iff]
  intro μ
  rw [MvPolynomial.coeff_X]
  split_ifs <;> simp
lemma Tdeg_add_le {σ τ K : Type*} [CommSemiring K]
    (F G : MvPolynomial σ (MvPolynomial τ K)) :
    Tdeg (F + G) ≤ max (Tdeg F) (Tdeg G) := by
  rw [Tdeg_le_iff]
  intro μ
  rw [MvPolynomial.coeff_add]
  exact (totalDegree_add _ _).trans
    (max_le_max (coeff_totalDegree_le_Tdeg F μ) (coeff_totalDegree_le_Tdeg G μ))
lemma Tdeg_mul_le {σ τ K : Type*} [CommSemiring K]
    (F G : MvPolynomial σ (MvPolynomial τ K)) :
    Tdeg (F * G) ≤ Tdeg F + Tdeg G := by
  classical
  rw [Tdeg_le_iff]
  intro μ
  rw [MvPolynomial.coeff_mul]
  refine (totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro x _
  exact (totalDegree_mul _ _).trans
    (Nat.add_le_add (coeff_totalDegree_le_Tdeg F x.1) (coeff_totalDegree_le_Tdeg G x.2))
lemma Tdeg_sum_le {ι σ τ K : Type*} [CommSemiring K]
    (s : Finset ι) (F : ι → MvPolynomial σ (MvPolynomial τ K)) (B : ℕ)
    (hB : ∀ i ∈ s, Tdeg (F i) ≤ B) :
    Tdeg (∑ i ∈ s, F i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Tdeg_zero]
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (Tdeg_add_le _ _).trans
      (max_le (hB a (Finset.mem_insert_self a s))
        (ih fun i hi => hB i (Finset.mem_insert_of_mem hi)))
lemma Tdeg_prod_le {ι σ τ K : Type*} [CommSemiring K]
    (s : Finset ι) (F : ι → MvPolynomial σ (MvPolynomial τ K)) :
    Tdeg (∏ i ∈ s, F i) ≤ ∑ i ∈ s, Tdeg (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : Tdeg (1 : MvPolynomial σ (MvPolynomial τ K)) ≤ 0 := by
      have : (1 : MvPolynomial σ (MvPolynomial τ K)) = MvPolynomial.C 1 := by simp
      rw [this]
      exact (Tdeg_C 1).trans (by simp)
    simpa using h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, sum_insert ha]
    exact (Tdeg_mul_le _ _).trans (Nat.add_le_add_left ih _)
lemma Tdeg_pow_le {σ τ K : Type*} [CommSemiring K]
    (F : MvPolynomial σ (MvPolynomial τ K)) (k : ℕ) :
    Tdeg (F ^ k) ≤ k * Tdeg F := by
  induction k with
  | zero =>
    have : (F ^ 0 : MvPolynomial σ (MvPolynomial τ K)) = MvPolynomial.C 1 := by simp
    rw [this]; simpa using (Tdeg_C (σ := σ) (1 : MvPolynomial τ K))
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (Tdeg_mul_le _ _).trans (Nat.add_le_add_right ih _)
lemma Tdeg_eval₂_le {α σ τ K : Type*} [CommSemiring K]
    (H : α → MvPolynomial σ (MvPolynomial τ K)) (B : ℕ) (hB : ∀ a, Tdeg (H a) ≤ B)
    (f : MvPolynomial α K) :
    Tdeg (MvPolynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C) H f) ≤ f.totalDegree * B := by
  change Tdeg (MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) H f) ≤ f.totalDegree * B
  conv_lhs => rw [f.as_sum, map_sum]
  refine Tdeg_sum_le f.support _ (f.totalDegree * B) fun μ hμ => ?_
  change Tdeg (MvPolynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C) H
    (MvPolynomial.monomial μ (f.coeff μ))) ≤ _
  rw [MvPolynomial.eval₂_monomial, RingHom.comp_apply]
  refine (Tdeg_mul_le _ _).trans ?_
  have hC : Tdeg (MvPolynomial.C (MvPolynomial.C (f.coeff μ)) :
      MvPolynomial σ (MvPolynomial τ K)) ≤ 0 := by
    exact (Tdeg_C _).trans (by simp)
  have hP : Tdeg (μ.prod fun a e => H a ^ e) ≤ f.totalDegree * B := by
    rw [Finsupp.prod]
    refine (Tdeg_prod_le _ _).trans ?_
    calc ∑ a ∈ μ.support, Tdeg (H a ^ μ a)
        ≤ ∑ a ∈ μ.support, μ a * B := by
          refine sum_le_sum fun a _ => ?_
          exact (Tdeg_pow_le _ _).trans (Nat.mul_le_mul_left (μ a) (hB a))
      _ = (μ.sum fun _ e => e) * B := by rw [← sum_mul, Finsupp.sum]
      _ ≤ f.totalDegree * B := Nat.mul_le_mul_right B (MvPolynomial.le_totalDegree hμ)
  omega
noncomputable def polyMatSlice {K : Type*} [CommSemiring K] {m n : ℕ}
    (p : Fin (m + 2) → Fin n → K) :
    Matrix (Fin n) (Fin n) (MvPolynomial (TensorIdx (m + 2) n) K) :=
  fun j a => ∑ u : Fin (m + 2) → Fin n,
    if u (Fin.last (m + 1)) = a then
      MvPolynomial.X (u, j) *
        MvPolynomial.C (∏ k ∈ univ.erase (Fin.last (m + 1)), p k (u k))
    else 0
lemma totalDegree_polyMatSlice_le {K : Type*} [CommSemiring K] {m n : ℕ}
    (p : Fin (m + 2) → Fin n → K) (j a : Fin n) :
    (polyMatSlice p j a).totalDegree ≤ 1 := by
  unfold polyMatSlice
  refine (totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro u _
  split_ifs
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, add_zero]
    exact totalDegree_X_le (u, j)
  · simp
lemma map_eval₂_polyMatSlice {K L : Type*} [CommSemiring K] [CommSemiring L] (φ : K →+* L)
    {m n : ℕ} (p : Fin (m + 2) → Fin n → K) (T : Tensor (m + 2) n L) :
    (polyMatSlice p).map (MvPolynomial.eval₂Hom φ T) =
      matSlice T (fun k a => φ (p k a)) (Fin.last (m + 1)) := by
  ext j a
  simp only [Matrix.map_apply, polyMatSlice, matSlice, map_sum]
  refine sum_congr rfl fun u _ => ?_
  split_ifs
  · simp only [map_mul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C,
      map_prod]
  · rw [map_zero]
noncomputable def polyRed {K : Type*} [CommRing K] {m n rd : ℕ}
    (p : Fin (m + 2) → Fin n → K) (I J : Fin rd ↪ Fin n) :
    TensorIdx (m + 1) n → MvPolynomial (Fin n) (MvPolynomial (TensorIdx (m + 2) n) K) :=
  fun ⟨u, j⟩ =>
    ∑ a : Fin n, ∑ b : Fin n,
      MvPolynomial.C (MvPolynomial.X (Fin.snoc u a, j) *
        matP I J (polyMatSlice p) a b) * MvPolynomial.X b
lemma Tdeg_polyRed_le {K : Type*} [CommRing K] {m n rd : ℕ}
    (p : Fin (m + 2) → Fin n → K) (I J : Fin rd ↪ Fin n) (idx : TensorIdx (m + 1) n) :
    Tdeg (polyRed p I J idx) ≤ rd + 1 := by
  rcases idx with ⟨u, j⟩
  unfold polyRed
  refine Tdeg_sum_le univ _ (rd + 1) fun a _ => ?_
  refine Tdeg_sum_le univ _ (rd + 1) fun b _ => ?_
  refine (Tdeg_mul_le _ _).trans ?_
  rw [Tdeg_X, add_zero]
  refine (Tdeg_C _).trans ?_
  refine (totalDegree_mul _ _).trans ?_
  have h1 := totalDegree_X_le (K := K) ((Fin.snoc u a, j) : TensorIdx (m + 2) n)
  have h2 := totalDegree_matP_le I J (polyMatSlice p) (totalDegree_polyMatSlice_le p) a b
  omega
lemma eval_eq_zero_imp_eq_zero {L : Type*} [Field L] [Infinite L] :
    ∀ {k : ℕ} (f : MvPolynomial (Fin k) L), (∀ x : Fin k → L, eval x f = 0) → f = 0
  | 0, f, hf => by
    have h0 := hf elim0
    ext μ
    have hμ : μ = 0 := Subsingleton.elim μ 0
    subst hμ
    rw [MvPolynomial.coeff_zero]
    rw [f.as_sum, map_sum] at h0
    have hsub : f.support ⊆ {0} := fun ν _ => Finset.mem_singleton.mpr (Subsingleton.elim ν 0)
    by_cases hmem : (0 : Fin 0 →₀ ℕ) ∈ f.support
    · have hsupp : f.support = {0} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hmem)
      rw [hsupp, Finset.sum_singleton, MvPolynomial.eval_monomial] at h0
      simpa using h0
    · exact MvPolynomial.notMem_support_iff.mp hmem
  | k + 1, f, hf => by
    classical
    by_contra hne
    let p : Polynomial (MvPolynomial (Fin k) L) := finSuccEquiv L k f
    have hp_ne : p ≠ 0 := fun hp0 => hne ((finSuccEquiv L k).injective (by simpa [p] using hp0))
    let g : MvPolynomial (Fin k) L := p.leadingCoeff
    have hg_ne : g ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
    have hex : ∃ x' : Fin k → L, eval x' g ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hg_ne (eval_eq_zero_imp_eq_zero g hall)
    obtain ⟨x', hx'⟩ := hex
    let q : Polynomial L := p.map (eval x')
    have hq_ne : q ≠ 0 := by
      intro hq0
      have hc := congrArg (fun r : Polynomial L => r.coeff p.natDegree) hq0
      simp only [q, Polynomial.coeff_map, Polynomial.coeff_zero] at hc
      exact hx' hc
    have hinf : (Set.univ : Set L).Infinite := Set.infinite_univ
    have hfin : (q.roots.toFinset : Set L).Finite := Finset.finite_toSet _
    obtain ⟨x0, _, hx0⟩ := (hinf.sdiff hfin).nonempty
    have hroot : q.eval x0 = 0 := by
      have h1 := hf (Fin.cons x0 x')
      have h2 : eval (Fin.cons x0 x') f = q.eval x0 := by
        simpa [p, q] using MvPolynomial.eval_eq_eval_mv_eval' x' x0 f
      rw [← h2]; exact h1
    have hmem : x0 ∈ q.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne]
      exact hroot
    exact hx0 hmem
lemma finSuccEquiv_natDegree_add_leadingCoeff_totalDegree_le {F : Type*} [Field F] {k : ℕ}
    (f : MvPolynomial (Fin (k + 1)) F) :
    (finSuccEquiv F k f).natDegree +
      (finSuccEquiv F k f).leadingCoeff.totalDegree ≤ f.totalDegree := by
  let p := finSuccEquiv F k f
  by_cases hp : p = 0
  · simp [p, hp]
  · have hlead : p.leadingCoeff = p.coeff p.natDegree := rfl
    by_cases hsupp : p.leadingCoeff.support = ∅
    · have h0 : p.leadingCoeff = 0 := support_eq_empty.mp hsupp
      exact (Polynomial.leadingCoeff_ne_zero.mpr hp h0).elim
    · have hne : p.leadingCoeff.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr hsupp
      obtain ⟨ν, hν, hν_eq⟩ :=
        exists_mem_eq_sup p.leadingCoeff.support hne (fun s : Fin k →₀ ℕ => s.sum fun _ e => e)
      have hdeg_eq : p.leadingCoeff.totalDegree = ν.sum fun _ e => e := by
        rw [MvPolynomial.totalDegree, hν_eq]
      rw [show (finSuccEquiv F k f).natDegree = p.natDegree from rfl,
        show (finSuccEquiv F k f).leadingCoeff.totalDegree = ν.sum fun _ e => e from hdeg_eq]
      let μ : Fin (k + 1) →₀ ℕ := Finsupp.cons p.natDegree ν
      have hcoeff : f.coeff μ = p.leadingCoeff.coeff ν := by
        change f.coeff (Finsupp.cons p.natDegree ν) = ((finSuccEquiv F k f).coeff p.natDegree).coeff ν
        exact (MvPolynomial.finSuccEquiv_coeff_coeff ν f p.natDegree).symm
      have hμ_mem : μ ∈ f.support := by
        rw [MvPolynomial.mem_support_iff, hcoeff]
        exact MvPolynomial.mem_support_iff.mp hν
      have hsum : (μ.sum fun _ e => e) = p.natDegree + ν.sum fun _ e => e := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
        rw [Fin.sum_univ_succ]
        simp [μ]
      rw [← hsum]
      exact MvPolynomial.le_totalDegree hμ_mem
open scoped Classical in
lemma schwartz_zippel {F : Type*} [Field F] [Fintype F] :
    ∀ {k : ℕ} (f : MvPolynomial (Fin k) F), f ≠ 0 →
      (univ.filter (fun x : Fin k → F => eval x f = 0)).card *
        Fintype.card F ≤ f.totalDegree * (Fintype.card F) ^ k
  | 0, f, hf => by
    have hex : ∀ x : Fin 0 → F, eval x f ≠ 0 := by
      intro x h0
      apply hf
      ext μ
      have hμ : μ = 0 := Subsingleton.elim μ 0
      subst hμ
      rw [MvPolynomial.coeff_zero]
      rw [f.as_sum, map_sum] at h0
      have hsub : f.support ⊆ {0} := fun ν _ => Finset.mem_singleton.mpr (Subsingleton.elim ν 0)
      by_cases hmem : (0 : Fin 0 →₀ ℕ) ∈ f.support
      · have hsupp : f.support = {0} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hmem)
        rw [hsupp, Finset.sum_singleton, MvPolynomial.eval_monomial] at h0
        simpa using h0
      · exact MvPolynomial.notMem_support_iff.mp hmem
    have hempty : univ.filter (fun x : Fin 0 → F => eval x f = 0) = ∅ := by
      ext x; simp [hex x]
    rw [hempty, card_empty, zero_mul]
    exact Nat.zero_le _
  | k + 1, f, hf => by
    classical
    let p : Polynomial (MvPolynomial (Fin k) F) := finSuccEquiv F k f
    have hp_ne : p ≠ 0 := fun hp0 => hf ((finSuccEquiv F k).injective (by simpa [p] using hp0))
    let d : ℕ := p.natDegree
    let g : MvPolynomial (Fin k) F := p.leadingCoeff
    have hg_ne : g ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
    let e : F × (Fin k → F) ≃ (Fin (k + 1) → F) :=
      { toFun := fun z => Fin.cons z.1 z.2
        invFun := fun x => (x 0, Fin.tail x)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun x => Fin.cons_self_tail x }
    let Z : Finset (F × (Fin k → F)) :=
      univ.filter (fun z => eval (e z) f = 0)
    have hcard_eq : (univ.filter (fun x : Fin (k + 1) → F => eval x f = 0)).card =
        Z.card := by
      symm
      refine card_bij (fun z _ => e z) ?_ ?_ ?_
      · intro z hz
        simp only [Z, mem_filter, mem_univ, true_and] at hz ⊢
        exact hz
      · intro z₁ _ z₂ _ h; exact e.injective h
      · intro x hx
        refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
        simp only [Z, mem_filter, mem_univ, true_and, e.apply_symm_apply] at hx ⊢
        exact hx
    rw [hcard_eq]
    let Z1 := Z.filter (fun z => eval z.2 g = 0)
    let Z2 := Z.filter (fun z => eval z.2 g ≠ 0)
    have hZ_split : Z.card ≤ Z1.card + Z2.card := by
      have hsub : Z ⊆ Z1 ∪ Z2 := by
        intro z hz
        by_cases h : eval z.2 g = 0
        · exact Finset.mem_union_left _ (mem_filter.mpr ⟨hz, h⟩)
        · exact Finset.mem_union_right _ (mem_filter.mpr ⟨hz, h⟩)
      exact (card_le_card hsub).trans (Finset.card_union_le _ _)
    let G0 : Finset (Fin k → F) := univ.filter (fun x' => eval x' g = 0)
    have hZ1_le : Z1.card ≤ Fintype.card F * G0.card := by
      have hsub : Z1 ⊆ (univ : Finset F) ×ˢ G0 := by
        intro ⟨x0, x'⟩ hz
        simp only [Z1, G0, mem_filter, mem_product, mem_univ, true_and] at hz ⊢
        exact hz.2
      exact (card_le_card hsub).trans (by simp [card_product])
    have hZ2_le : Z2.card ≤ d * (Fintype.card F) ^ k := by
      let fiber : (Fin k → F) → Finset F := fun x' =>
        if eval x' g ≠ 0 then
          univ.filter (fun x0 : F => eval (Fin.cons x0 x') f = 0)
        else ∅
      have hZ2_card : Z2.card ≤ ∑ x' : Fin k → F, (fiber x').card := by
        have hsub : Z2 ⊆ univ.biUnion (fun x' : Fin k → F => (fiber x').map
            ⟨fun x0 => (x0, x'), fun _ _ h => (Prod.mk.inj h).1⟩) := by
          intro ⟨x0, x'⟩ hz
          rw [mem_biUnion]
          refine ⟨x', mem_univ _, ?_⟩
          rw [Finset.mem_map]
          refine ⟨x0, ?_, rfl⟩
          simp only [Z2, Z, e, coe_fn_mk, mem_filter, mem_univ, true_and] at hz
          simp only [fiber, if_pos hz.2, mem_filter, mem_univ, true_and]
          exact hz.1
        refine (card_le_card hsub).trans ((card_biUnion_le).trans ?_)
        refine sum_le_sum fun x' _ => by simp
      refine hZ2_card.trans ?_
      calc ∑ x' : Fin k → F, (fiber x').card
          ≤ ∑ _x' : Fin k → F, d := by
            refine sum_le_sum fun x' _ => ?_
            simp only [fiber]
            split_ifs with hx'
            · let q : Polynomial F := p.map (eval x')
              have hq_ne : q ≠ 0 := by
                intro hq0
                have hc := congrArg (fun r : Polynomial F => r.coeff d) hq0
                simp only [q, Polynomial.coeff_map, Polynomial.coeff_zero] at hc
                exact hx' hc
              have hq_deg : q.natDegree ≤ d := Polynomial.natDegree_map_le
              have hsub_roots : univ.filter (fun x0 : F => eval (Fin.cons x0 x') f = 0) ⊆
                  q.roots.toFinset := by
                intro x0 hx0
                simp only [mem_filter, mem_univ, true_and] at hx0
                rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot]
                have hev : eval (Fin.cons x0 x') f = q.eval x0 := by
                  simpa [p, q] using MvPolynomial.eval_eq_eval_mv_eval' x' x0 f
                rw [← hev]; exact hx0
              calc (univ.filter (fun x0 : F => eval (Fin.cons x0 x') f = 0)).card
                  ≤ q.roots.toFinset.card := card_le_card hsub_roots
                _ ≤ q.roots.card := Multiset.toFinset_card_le _
                _ ≤ q.natDegree := Polynomial.card_roots' q
                _ ≤ d := hq_deg
            · simp
        _ = d * (Fintype.card F) ^ k := by
            simp [card_pi, mul_comm]
    have hIH := schwartz_zippel g hg_ne
    have hdeg := finSuccEquiv_natDegree_add_leadingCoeff_totalDegree_le f
    have h1 : Z1.card * Fintype.card F ≤ g.totalDegree * (Fintype.card F) ^ (k + 1) := by
      calc Z1.card * Fintype.card F
          ≤ (Fintype.card F * G0.card) * Fintype.card F := Nat.mul_le_mul_right _ hZ1_le
        _ = (G0.card * Fintype.card F) * Fintype.card F := by ring
        _ ≤ (g.totalDegree * (Fintype.card F) ^ k) * Fintype.card F := Nat.mul_le_mul_right _ hIH
        _ = g.totalDegree * (Fintype.card F) ^ (k + 1) := by rw [pow_succ]; ring
    have h2 : Z2.card * Fintype.card F ≤ d * (Fintype.card F) ^ (k + 1) := by
      calc Z2.card * Fintype.card F
          ≤ (d * (Fintype.card F) ^ k) * Fintype.card F := Nat.mul_le_mul_right _ hZ2_le
        _ = d * (Fintype.card F) ^ (k + 1) := by rw [pow_succ]; ring
    calc Z.card * Fintype.card F
        ≤ (Z1.card + Z2.card) * Fintype.card F := Nat.mul_le_mul_right _ hZ_split
      _ = Z1.card * Fintype.card F + Z2.card * Fintype.card F := Nat.add_mul _ _ _
      _ ≤ g.totalDegree * (Fintype.card F) ^ (k + 1) + d * (Fintype.card F) ^ (k + 1) :=
            Nat.add_le_add h1 h2
      _ = (d + g.totalDegree) * (Fintype.card F) ^ (k + 1) := by ring
      _ ≤ f.totalDegree * (Fintype.card F) ^ (k + 1) := Nat.mul_le_mul_right _ hdeg
theorem prop_5_10 {K : Type*} [Field K] :
    ∀ {m n : ℕ} (p : Fin (m + 1) → Fin n → K) (r : Fin (m + 1) → ℕ),
      ∃ S : Set (MvPolynomial (TensorIdx (m + 1) n) K),
        (∀ f ∈ S, f.totalDegree ≤ ∏ i : Fin (m + 1), (r i + 1)) ∧
        ∀ (L : Type*) [Field L] [Infinite L] (φ : K →+* L) (T : Tensor (m + 1) n L),
          colexLe (LR_over L T (fun i a => φ (p i a))) r ↔
            ∀ f ∈ S, MvPolynomial.eval₂ φ T f = 0
  | 0, n, p, r => by
    let M : Matrix (Fin n) (Fin n) (MvPolynomial (TensorIdx 1 n) K) :=
      fun j a => MvPolynomial.X (fun _ => a, j)
    let S : Set (MvPolynomial (TensorIdx 1 n) K) :=
      { f | ∃ I J : Fin (r 0 + 1) ↪ Fin n, f = (M.submatrix I J).det }
    refine ⟨S, ?_, ?_⟩
    · rintro f ⟨I, J, rfl⟩
      have h := totalDegree_det_le (M.submatrix I J) 1 (fun u v => totalDegree_X_le _)
      simpa using h
    · intro L _ _ φ T
      have hmat : M.map (MvPolynomial.eval₂Hom φ T) = matSlice T (fun i a => φ (p i a)) 0 := by
        ext j a
        change MvPolynomial.eval₂ φ T (MvPolynomial.X (fun _ => a, j)) =
          matSlice T (fun i a => φ (p i a)) 0 j a
        rw [MvPolynomial.eval₂_X]
        simp only [matSlice]
        have hu : ∀ u : Fin 1 → Fin n, (u 0 = a) ↔ u = (fun _ => a) := by
          intro u; constructor
          · intro h; funext i; fin_cases i; exact h
          · intro h; rw [h]
        have hsum : (∑ u : Fin 1 → Fin n, if u 0 = a then
            T (u, j) * ∏ k ∈ univ.erase (0 : Fin 1), φ (p k (u k)) else 0) =
            T (fun _ => a, j) := by
          have herase : univ.erase (0 : Fin 1) = ∅ := by
            ext k; fin_cases k; simp
          simp only [herase, Finset.prod_empty, mul_one]
          rw [sum_eq_single (fun _ => a)]
          · simp
          · intro u _ hne
            have h0 : u 0 ≠ a := fun h => hne ((hu u).mp h)
            simp [h0]
          · intro h; exact (h (mem_univ _)).elim
        exact hsum.symm
      change (matSlice T (fun i a => φ (p i a)) 0).rank ≤ r 0 ↔ _
      rw [rank_le_iff_minors_zero]
      constructor
      · rintro hall f ⟨I, J, rfl⟩
        have hdet : MvPolynomial.eval₂ φ T (M.submatrix I J).det =
            ((M.map (MvPolynomial.eval₂Hom φ T)).submatrix I J).det := by
          have h1 : MvPolynomial.eval₂Hom φ T (M.submatrix I J).det =
              ((M.submatrix I J).map (MvPolynomial.eval₂Hom φ T)).det := by
            simpa [RingHom.mapMatrix_apply] using
              RingHom.map_det (MvPolynomial.eval₂Hom φ T) (M.submatrix I J)
          exact h1.trans (by congr 1)
        rw [hdet, hmat]
        exact hall I J
      · intro hall I J
        have hdet : MvPolynomial.eval₂ φ T (M.submatrix I J).det =
            ((matSlice T (fun i a => φ (p i a)) 0).submatrix I J).det := by
          have h1 : MvPolynomial.eval₂Hom φ T (M.submatrix I J).det =
              ((M.submatrix I J).map (MvPolynomial.eval₂Hom φ T)).det := by
            simpa [RingHom.mapMatrix_apply] using
              RingHom.map_det (MvPolynomial.eval₂Hom φ T) (M.submatrix I J)
          exact h1.trans (by rw [← hmat]; congr 1)
        rw [← hdet]
        exact hall _ ⟨I, J, rfl⟩
  | m + 1, n, p, r => by
    obtain ⟨S', hS'_deg, hS'_iff⟩ := prop_5_10 (Fin.init p) (Fin.init r)
    set rd := r (Fin.last (m + 1))
    let S₁ : Set (MvPolynomial (TensorIdx (m + 2) n) K) :=
      { h | ∃ I J : Fin (rd + 1) ↪ Fin n, h = ((polyMatSlice p).submatrix I J).det }
    let S₂ : Set (MvPolynomial (TensorIdx (m + 2) n) K) :=
      { h | ∃ (f : MvPolynomial (TensorIdx (m + 1) n) K), f ∈ S' ∧
            ∃ (I J : Fin rd ↪ Fin n) (μ : Fin n →₀ ℕ),
              h = (MvPolynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C)
                (polyRed p I J) f).coeff μ }
    refine ⟨S₁ ∪ S₂, ?_, ?_⟩
    · rintro h (⟨I, J, rfl⟩ | ⟨f, hf, I, J, μ, rfl⟩)
      · have h1 : (((polyMatSlice p).submatrix I J).det).totalDegree ≤ rd + 1 := by
          have := totalDegree_det_le ((polyMatSlice p).submatrix I J) 1
            (fun u v => totalDegree_polyMatSlice_le p (I u) (J v))
          simpa using this
        have hprod : rd + 1 ≤ ∏ i : Fin (m + 2), (r i + 1) := by
          rw [Fin.prod_univ_castSucc]
          have hpos : 1 ≤ ∏ i : Fin (m + 1), (r i.castSucc + 1) :=
            Finset.one_le_prod' fun i _ => Nat.succ_le_succ (Nat.zero_le _)
          calc rd + 1 = 1 * (rd + 1) := (one_mul _).symm
            _ ≤ (∏ i : Fin (m + 1), (r i.castSucc + 1)) * (rd + 1) :=
                  Nat.mul_le_mul_right _ hpos
        exact h1.trans hprod
      · have h1 := coeff_totalDegree_le_Tdeg
          (MvPolynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C) (polyRed p I J) f) μ
        have h2 := Tdeg_eval₂_le (polyRed p I J) (rd + 1) (Tdeg_polyRed_le p I J) f
        have h3 := hS'_deg f hf
        calc ((MvPolynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C)
              (polyRed p I J) f).coeff μ).totalDegree
            ≤ f.totalDegree * (rd + 1) := h1.trans h2
          _ ≤ (∏ i : Fin (m + 1), (Fin.init r i + 1)) * (rd + 1) := Nat.mul_le_mul_right _ h3
          _ = ∏ i : Fin (m + 2), (r i + 1) := by
                conv_rhs => rw [Fin.prod_univ_castSucc]
                rfl
    · intro L _ _ φ T
      rw [lemma_5_9 L T (fun i a => φ (p i a)) r]
      have hS1_iff : (matSlice T (fun i a => φ (p i a)) (Fin.last (m + 1))).rank ≤ rd ↔
          ∀ h ∈ S₁, MvPolynomial.eval₂ φ T h = 0 := by
        rw [rank_le_iff_minors_zero]
        constructor
        · rintro hall h ⟨I, J, rfl⟩
          have hdet : MvPolynomial.eval₂ φ T ((polyMatSlice p).submatrix I J).det =
              (((polyMatSlice p).map (MvPolynomial.eval₂Hom φ T)).submatrix I J).det := by
            have h1 : MvPolynomial.eval₂Hom φ T ((polyMatSlice p).submatrix I J).det =
                (((polyMatSlice p).submatrix I J).map (MvPolynomial.eval₂Hom φ T)).det := by
              simpa [RingHom.mapMatrix_apply] using
                RingHom.map_det (MvPolynomial.eval₂Hom φ T) ((polyMatSlice p).submatrix I J)
            exact h1.trans (by congr 1)
          rw [hdet, map_eval₂_polyMatSlice]
          exact hall I J
        · intro hall I J
          have hdet : MvPolynomial.eval₂ φ T ((polyMatSlice p).submatrix I J).det =
              ((matSlice T (fun i a => φ (p i a)) (Fin.last (m + 1))).submatrix I J).det := by
            have h1 : MvPolynomial.eval₂Hom φ T ((polyMatSlice p).submatrix I J).det =
                (((polyMatSlice p).submatrix I J).map (MvPolynomial.eval₂Hom φ T)).det := by
              simpa [RingHom.mapMatrix_apply] using
                RingHom.map_det (MvPolynomial.eval₂Hom φ T) ((polyMatSlice p).submatrix I J)
            exact h1.trans (by rw [← map_eval₂_polyMatSlice]; congr 1)
          rw [← hdet]
          exact hall _ ⟨I, J, rfl⟩
      have hS2_iff :
          (∀ (I J : Fin rd ↪ Fin n) (v : Fin n → L),
            colexLe (LR_over L
              (sliceLast T (matP I J (matSlice T (fun i a => φ (p i a)) (Fin.last (m + 1))) *ᵥ v))
              (Fin.init (fun i a => φ (p i a)))) (Fin.init r)) ↔
          (∀ h ∈ S₂, MvPolynomial.eval₂ φ T h = 0) := by
        have hcomp : ∀ (f : MvPolynomial (TensorIdx (m + 1) n) K) (I J : Fin rd ↪ Fin n)
            (v : Fin n → L),
            eval v
              ((MvPolynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C) (polyRed p I J) f).map
                (MvPolynomial.eval₂Hom φ T)) =
            MvPolynomial.eval₂ φ
              (sliceLast T (matP I J (matSlice T (fun i a => φ (p i a)) (Fin.last (m + 1))) *ᵥ v))
              f := by
          intro f I J v
          let Φ : MvPolynomial (Fin n) (MvPolynomial (TensorIdx (m + 2) n) K) →+* L :=
            (eval v).comp (MvPolynomial.map (MvPolynomial.eval₂Hom φ T))
          change Φ (MvPolynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C) (polyRed p I J) f) = _
          rw [MvPolynomial.hom_eval₂]
          have hφ : Φ.comp (MvPolynomial.C.comp MvPolynomial.C) = φ := by
            ext c
            simp [Φ]
          have harg : (fun i => Φ (polyRed p I J i)) =
              sliceLast T (matP I J (matSlice T (fun i a => φ (p i a)) (Fin.last (m + 1))) *ᵥ v) := by
            funext ⟨u, j⟩
            simp only [polyRed, sliceLast, Matrix.mulVec, dotProduct,
              Φ, RingHom.comp_apply, map_sum, map_mul, MvPolynomial.map_C, eval_C,
              MvPolynomial.map_X, eval_X, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
            refine sum_congr rfl fun a _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun b _ => ?_
            have hP := congrFun (congrFun (map_matP (MvPolynomial.eval₂Hom φ T) I J (polyMatSlice p)) a) b
            rw [map_eval₂_polyMatSlice] at hP
            simp only [Matrix.map_apply, MvPolynomial.coe_eval₂Hom] at hP
            rw [hP]
            ring
          rw [hφ, harg]
        constructor
        · rintro hall h ⟨f, hf, I, J, μ, rfl⟩
          let G : MvPolynomial (Fin n) L :=
            (MvPolynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C) (polyRed p I J) f).map
              (MvPolynomial.eval₂Hom φ T)
          have hG0 : G = 0 := by
            apply eval_eq_zero_imp_eq_zero
            intro v
            rw [hcomp f I J v]
            exact (hS'_iff L φ _).mp (hall I J v) f hf
          have hc := congrArg (fun q : MvPolynomial (Fin n) L => q.coeff μ) hG0
          simpa [G, MvPolynomial.coeff_map] using hc
        · intro hall I J v
          rw [show Fin.init (fun i a => φ (p i a)) = fun i a => φ (Fin.init p i a) from rfl]
          rw [hS'_iff L φ]
          intro f hf
          rw [← hcomp f I J v]
          let G : MvPolynomial (Fin n) L :=
            (MvPolynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C) (polyRed p I J) f).map
              (MvPolynomial.eval₂Hom φ T)
          have hG0 : G = 0 := by
            ext μ
            simp only [G, MvPolynomial.coeff_map, MvPolynomial.coeff_zero, MvPolynomial.coe_eval₂Hom]
            exact hall _ ⟨f, hf, I, J, μ, rfl⟩
          change eval v G = 0
          rw [hG0, map_zero]
      rw [hS1_iff, hS2_iff]
      constructor
      · rintro ⟨h1, h2⟩ h (hm1 | hm2)
        · exact h1 h hm1
        · exact h2 h hm2
      · intro h
        exact ⟨fun f hf => h f (Or.inl hf), fun f hf => h f (Or.inr hf)⟩
lemma exists_ker_basis_matrix {F : Type*} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    ∃ (k : ℕ) (B : Matrix (Fin n) (Fin k) F),
      (∀ y : Fin k → F, A *ᵥ (B *ᵥ y) = 0) ∧
      Function.Injective (fun y : Fin k → F => B *ᵥ y) ∧
      (∀ x : Fin n → F, A *ᵥ x = 0 → ∃ y : Fin k → F, B *ᵥ y = x) ∧
      ∀ (L : Type*) [Field L] (φ : F →+* L) (x : Fin n → L),
        (A.map φ) *ᵥ x = 0 → ∃ y : Fin k → L, (B.map φ) *ᵥ y = x := by
  classical
  let Kker := LinearMap.ker A.mulVecLin
  let k := Module.finrank F Kker
  let b : Module.Basis (Fin k) F Kker := Module.finBasis F Kker
  let B : Matrix (Fin n) (Fin k) F := fun i t => (b t).1 i
  have hAB : ∀ y : Fin k → F, A *ᵥ (B *ᵥ y) = 0 := by
    intro y
    have hmem : B *ᵥ y ∈ Kker := by
      have hlin : B *ᵥ y = (∑ t : Fin k, y t • b t : Kker).1 := by
        ext i
        simp [B, Matrix.mulVec, dotProduct, mul_comm]
      rw [hlin]
      exact (∑ t : Fin k, y t • b t).2
    exact hmem
  have hinj : Function.Injective (fun y : Fin k → F => B *ᵥ y) := by
    intro y₁ y₂ hEq
    have hsub : (∑ t : Fin k, y₁ t • b t : Kker) = ∑ t : Fin k, y₂ t • b t := by
      apply Subtype.ext
      ext i
      have hi := congrFun hEq i
      simpa [B, Matrix.mulVec, dotProduct, mul_comm] using hi
    have hli := b.linearIndependent
    have hsub0 : ∑ t : Fin k, (y₁ t - y₂ t) • b t = 0 := by
      calc (∑ t : Fin k, (y₁ t - y₂ t) • b t : Kker)
          = ∑ t : Fin k, ((y₁ t • b t : Kker) - (y₂ t • b t : Kker)) :=
              sum_congr rfl fun t _ => sub_smul (y₁ t) (y₂ t) (b t)
        _ = (∑ t : Fin k, y₁ t • b t : Kker) - (∑ t : Fin k, y₂ t • b t : Kker) :=
              sum_sub_distrib _ _
        _ = 0 := sub_eq_zero.mpr hsub
    have hzero := (Fintype.linearIndependent_iff.mp hli) (fun t => y₁ t - y₂ t) hsub0
    funext t
    exact sub_eq_zero.mp (hzero t)
  have hsurj : ∀ x : Fin n → F, A *ᵥ x = 0 → ∃ y : Fin k → F, B *ᵥ y = x := by
    intro x hx
    let y : Fin k → F := fun t => b.repr ⟨x, hx⟩ t
    refine ⟨y, ?_⟩
    have hrep := b.sum_repr ⟨x, hx⟩
    ext i
    have hi := congrArg (fun v : Kker => v.1 i) hrep
    change (B *ᵥ y) i = (⟨x, hx⟩ : Kker).1 i
    rw [← hi]
    simp only [y, B, Matrix.mulVec, dotProduct, AddSubmonoidClass.coe_finsetSum,
      SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun t _ => mul_comm _ _
  have hBrank : B.rank = k := by
    have hkerB : LinearMap.ker B.mulVecLin = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      exact hinj
    have hnull := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [hkerB, finrank_bot, add_zero, Module.finrank_pi, card_fin] at hnull
    exact hnull
  refine ⟨k, B, hAB, hinj, hsurj, ?_⟩
  intro L _ φ x hx
  have hAB0 : A * B = 0 := by
    ext i t
    have h := congrFun (hAB (Pi.single t 1)) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using h
  have hABL : (A.map φ) * (B.map φ) = 0 := by
    ext i t
    have h := congrFun (congrFun hAB0 i) t
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.zero_apply] at h ⊢
    rw [← map_zero φ, ← h, map_sum]
    refine sum_congr rfl fun j _ => (map_mul φ _ _).symm
  have hle : LinearMap.range (B.map φ).mulVecLin ≤ LinearMap.ker (A.map φ).mulVecLin := by
    rintro _ ⟨y, rfl⟩
    change (A.map φ) *ᵥ ((B.map φ) *ᵥ y) = 0
    rw [Matrix.mulVec_mulVec, hABL, Matrix.zero_mulVec]
  have hfin_range : Module.finrank L (LinearMap.range (B.map φ).mulVecLin) = k := by
    change (B.map φ).rank = k
    rw [rank_map_eq, hBrank]
  have hfin_ker : Module.finrank L (LinearMap.ker (A.map φ).mulVecLin) = k := by
    have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have h2 := LinearMap.finrank_range_add_finrank_ker (A.map φ).mulVecLin
    rw [Module.finrank_pi, card_fin] at h1 h2
    have hrk : (A.map φ).rank = A.rank := rank_map_eq φ A
    change A.rank + k = n at h1
    change (A.map φ).rank + Module.finrank L (LinearMap.ker (A.map φ).mulVecLin) = n at h2
    omega
  have heq : LinearMap.range (B.map φ).mulVecLin = LinearMap.ker (A.map φ).mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hle (hfin_range.trans hfin_ker.symm)
  have hx_mem : x ∈ LinearMap.range (B.map φ).mulVecLin := by
    rw [heq]; exact hx
  exact hx_mem
open scoped Classical in
theorem cor_5_13 {F L : Type*} [Field F] [Fintype F] [Field L] [Infinite L] (φ : F →+* L)
    {m n : ℕ} (T : Tensor (m + 2) n F) (A : Matrix (Fin n) (Fin n) F)
    (p : Fin (m + 1) → Fin n → F) (r : Fin (m + 1) → ℕ)
    (hcnt : (univ.filter (fun x : Fin n → F => A *ᵥ x = 0 ∧
        colexLe (LR_over L (mapT φ (sliceLast T x)) (fun i a => φ (p i a))) r)).card *
        Fintype.card F >
      (∏ i : Fin (m + 1), (r i + 1)) *
        (univ.filter (fun x : Fin n → F => A *ᵥ x = 0)).card) :
    ∀ x : Fin n → L, (A.map φ) *ᵥ x = 0 →
      colexLe (LR_over L (sliceLast (mapT φ T) x) (fun i a => φ (p i a))) r := by
  classical
  obtain ⟨S, hS_deg, hS_iff⟩ := prop_5_10 p r
  obtain ⟨k, B, hAB, hBinj, hBsurj, hBsurjL⟩ := exists_ker_basis_matrix A
  have hKcard : (univ.filter (fun x : Fin n → F => A *ᵥ x = 0)).card =
      (Fintype.card F) ^ k := by
    have hbij : (univ : Finset (Fin k → F)).card =
        (univ.filter (fun x : Fin n → F => A *ᵥ x = 0)).card := by
      refine card_bij (fun y _ => B *ᵥ y) ?_ ?_ ?_
      · intro y _
        exact mem_filter.mpr ⟨mem_univ _, hAB y⟩
      · intro y₁ _ y₂ _ h; exact hBinj h
      · intro x hx
        obtain ⟨y, hy⟩ := hBsurj x (mem_filter.mp hx).2
        exact ⟨y, mem_univ _, hy⟩
    rw [← hbij, card_univ, card_pi]
    simp
  let H : TensorIdx (m + 1) n → MvPolynomial (Fin k) F := fun ⟨u, j⟩ =>
    ∑ a : Fin n, ∑ t : Fin k, MvPolynomial.C (T (Fin.snoc u a, j) * B a t) * MvPolynomial.X t
  have hH_deg : ∀ idx, (H idx).totalDegree ≤ 1 := by
    rintro ⟨u, j⟩
    refine (totalDegree_finsetSum _ _).trans ?_
    rw [Finset.sup_le_iff]; intro a _
    refine (totalDegree_finsetSum _ _).trans ?_
    rw [Finset.sup_le_iff]; intro t _
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact totalDegree_X_le t
  have hH_eval : ∀ (y : Fin k → F) (idx : TensorIdx (m + 1) n),
      eval y (H idx) = sliceLast T (B *ᵥ y) idx := by
    intro y ⟨u, j⟩
    simp only [H, sliceLast, Matrix.mulVec, dotProduct, map_sum, map_mul,
      eval_C, eval_X]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun t _ => by ring
  have hH_evalL : ∀ (y : Fin k → L) (idx : TensorIdx (m + 1) n),
      eval y ((H idx).map φ) = sliceLast (mapT φ T) ((B.map φ) *ᵥ y) idx := by
    intro y ⟨u, j⟩
    simp only [H, sliceLast, mapT, Matrix.mulVec, dotProduct, Matrix.map_apply,
      map_sum, map_mul, MvPolynomial.map_C, eval_C, MvPolynomial.map_X,
      eval_X]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun t _ => by ring
  intro x hx
  obtain ⟨y, rfl⟩ := hBsurjL L φ x hx
  rw [hS_iff L φ]
  intro f hf
  let g : MvPolynomial (Fin k) F := MvPolynomial.eval₂ MvPolynomial.C H f
  have hg_deg : g.totalDegree ≤ ∏ i : Fin (m + 1), (r i + 1) := by
    have h1 := totalDegree_eval₂_C_le H 1 hH_deg f
    have h2 := hS_deg f hf
    simpa using h1.trans (by simpa using h2)
  have hg_eval : ∀ w : Fin k → F,
      φ (eval w g) = MvPolynomial.eval₂ φ (mapT φ (sliceLast T (B *ᵥ w))) f := by
    intro w
    have h1 : eval w g = eval (sliceLast T (B *ᵥ w)) f := by
      change (eval w) (MvPolynomial.eval₂ MvPolynomial.C H f) = _
      rw [MvPolynomial.hom_eval₂]
      have hC : (eval w).comp MvPolynomial.C = RingHom.id F := by ext c; simp
      have hfun : (fun i => (eval w) (H i)) = sliceLast T (B *ᵥ w) := funext (hH_eval w)
      rw [hC, hfun]
      rfl
    rw [h1]
    change φ (MvPolynomial.eval₂ (RingHom.id F) (sliceLast T (B *ᵥ w)) f) = _
    rw [MvPolynomial.hom_eval₂]
    rfl
  have hg_zeros : (univ.filter (fun x : Fin n → F => A *ᵥ x = 0 ∧
      colexLe (LR_over L (mapT φ (sliceLast T x)) (fun i a => φ (p i a))) r)).card ≤
      (univ.filter (fun w : Fin k → F => eval w g = 0)).card := by
    have heq : (univ.filter (fun x : Fin n → F => A *ᵥ x = 0 ∧
        colexLe (LR_over L (mapT φ (sliceLast T x)) (fun i a => φ (p i a))) r)).card =
        (univ.filter (fun w : Fin k → F =>
          colexLe (LR_over L (mapT φ (sliceLast T (B *ᵥ w))) (fun i a => φ (p i a))) r)).card := by
      symm
      refine card_bij (fun w _ => B *ᵥ w) ?_ ?_ ?_
      · intro w hw
        simp only [mem_filter, mem_univ, true_and] at hw ⊢
        exact ⟨hAB w, hw⟩
      · intro w₁ _ w₂ _ h; exact hBinj h
      · intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx
        obtain ⟨w, hw⟩ := hBsurj x hx.1
        refine ⟨w, ?_, hw⟩
        simp only [mem_filter, mem_univ, true_and, hw]
        exact hx.2
    rw [heq]
    refine card_le_card fun w hw => ?_
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    have h0 := (hS_iff L φ (mapT φ (sliceLast T (B *ᵥ w)))).mp hw f hf
    rw [← hg_eval w] at h0
    exact φ.injective (by simpa using h0)
  have hg_zero : g = 0 := by
    by_contra hne
    have hsz := schwartz_zippel g hne
    have hlt1 : (univ.filter (fun w : Fin k → F => eval w g = 0)).card *
        Fintype.card F ≤ (∏ i : Fin (m + 1), (r i + 1)) * (Fintype.card F) ^ k :=
      hsz.trans (Nat.mul_le_mul_right _ hg_deg)
    have hlt2 : (univ.filter (fun x : Fin n → F => A *ᵥ x = 0 ∧
        colexLe (LR_over L (mapT φ (sliceLast T x)) (fun i a => φ (p i a))) r)).card *
        Fintype.card F ≤ (∏ i : Fin (m + 1), (r i + 1)) * (Fintype.card F) ^ k :=
      (Nat.mul_le_mul_right _ hg_zeros).trans hlt1
    rw [hKcard] at hcnt
    omega
  have hg_evalL : eval y (g.map φ) =
      MvPolynomial.eval₂ φ (sliceLast (mapT φ T) ((B.map φ) *ᵥ y)) f := by
    let Φ : MvPolynomial (Fin k) F →+* L := (eval y).comp (MvPolynomial.map φ)
    change Φ (MvPolynomial.eval₂ MvPolynomial.C H f) = _
    rw [MvPolynomial.hom_eval₂]
    have hC : Φ.comp MvPolynomial.C = φ := by ext c; simp [Φ]
    have hfun : (fun i => Φ (H i)) = sliceLast (mapT φ T) ((B.map φ) *ᵥ y) := funext (hH_evalL y)
    rw [hC, hfun]
  rw [← hg_evalL, hg_zero, map_zero, map_zero]
end Rigidity
section PartitionRank
def normLR : ∀ {m : ℕ}, (Fin (m + 1) → ℕ) → ℕ
  | 0, r => r 0
  | _ + 1, r => 2 * normLR (Fin.init r) + r (Fin.last _)
def IsRedTensor {R : Type*} [CommRing R] {m n : ℕ} (T : Tensor (m + 1) n R) : Prop :=
  ∃ (S : Finset (Fin (m + 1))), S.Nonempty ∧
    ∃ (A : (S → Fin n) → R) (B : ({i : Fin (m + 1) // i ∉ S} → Fin n) → Fin n → R),
      ∀ u j, T (u, j) = A (fun i => u i.1) * B (fun i => u i.1) j
def HasTensorPR {R : Type*} [CommRing R] {m n : ℕ} (T : Tensor (m + 1) n R) (r : ℕ) : Prop :=
  ∃ f : Fin r → Tensor (m + 1) n R, (∀ t, IsRedTensor (f t)) ∧ T = ∑ t : Fin r, f t
lemma IsRedTensor.zero {R : Type*} [CommRing R] {m n : ℕ} :
    IsRedTensor (0 : Tensor (m + 1) n R) :=
  ⟨{0}, Finset.singleton_nonempty 0, fun _ => 0, fun _ _ => 0, fun _ _ => by simp⟩
lemma IsRedTensor.smul {R : Type*} [CommRing R] {m n : ℕ} {T : Tensor (m + 1) n R}
    (c : R) (hT : IsRedTensor T) : IsRedTensor (c • T) := by
  rcases hT with ⟨S, hS, A, B, hEq⟩
  refine ⟨S, hS, fun v => c * A v, B, fun u j => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, hEq u j, mul_assoc]
lemma IsRedTensor.map {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S)
    {m n : ℕ} {T : Tensor (m + 1) n R} (hT : IsRedTensor T) :
    IsRedTensor (mapT ψ T) := by
  rcases hT with ⟨U, hU, A, B, hEq⟩
  refine ⟨U, hU, fun v => ψ (A v), fun w j => ψ (B w j), fun u j => ?_⟩
  simp only [mapT, hEq u j, map_mul]
lemma HasTensorPR.smul {R : Type*} [CommRing R] {m n r : ℕ} {T : Tensor (m + 1) n R}
    (c : R) (hT : HasTensorPR T r) : HasTensorPR (c • T) r := by
  rcases hT with ⟨f, hred, rfl⟩
  refine ⟨fun t => c • f t, fun t => (hred t).smul c, ?_⟩
  rw [Finset.smul_sum]
lemma HasTensorPR.map {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S)
    {m n r : ℕ} {T : Tensor (m + 1) n R} (hT : HasTensorPR T r) :
    HasTensorPR (mapT ψ T) r := by
  rcases hT with ⟨f, hred, rfl⟩
  refine ⟨fun t => mapT ψ (f t), fun t => (hred t).map ψ, ?_⟩
  ext idx
  simp only [mapT, Finset.sum_apply, map_sum]
lemma HasTensorPR.add {R : Type*} [CommRing R] {m n r₁ r₂ : ℕ}
    {T₁ T₂ : Tensor (m + 1) n R} (h₁ : HasTensorPR T₁ r₁) (h₂ : HasTensorPR T₂ r₂) :
    HasTensorPR (T₁ + T₂) (r₁ + r₂) := by
  rcases h₁ with ⟨f₁, hf₁, rfl⟩
  rcases h₂ with ⟨f₂, hf₂, rfl⟩
  let g : Fin (r₁ + r₂) → Tensor (m + 1) n R := fun t =>
    if h : t.1 < r₁ then f₁ ⟨t.1, h⟩ else f₂ ⟨t.1 - r₁, by omega⟩
  refine ⟨g, fun t => ?_, ?_⟩
  · dsimp only [g]
    split_ifs with h
    · exact hf₁ _
    · exact hf₂ _
  · rw [sum_univ_add]
    congr 1
    · refine sum_congr rfl fun t _ => ?_
      simp [g, t.2]
    · refine sum_congr rfl fun t _ => ?_
      have hnot : ¬(r₁ + t.1 < r₁) := by omega
      simp [g, hnot]
lemma HasTensorPR.mono {R : Type*} [CommRing R] {m n r₁ r₂ : ℕ}
    {T : Tensor (m + 1) n R} (hle : r₁ ≤ r₂) (hT : HasTensorPR T r₁) :
    HasTensorPR T r₂ := by
  rcases hT with ⟨f, hred, rfl⟩
  let g : Fin r₂ → Tensor (m + 1) n R := fun t =>
    if h : t.1 < r₁ then f ⟨t.1, h⟩ else 0
  refine ⟨g, fun t => ?_, ?_⟩
  · dsimp only [g]
    split_ifs
    · exact hred _
    · exact IsRedTensor.zero
  · funext ⟨u, j⟩
    simp only [Finset.sum_apply]
    have hpt : ∀ t : Fin r₂, g t (u, j) = if h : t.1 < r₁ then f ⟨t.1, h⟩ (u, j) else 0 := by
      intro t; dsimp only [g]; split_ifs <;> rfl
    simp_rw [hpt]
    symm
    rw [← sum_filter_add_sum_filter_not univ (fun t : Fin r₂ => t.1 < r₁)]
    have hzero : ∑ t ∈ univ.filter (fun t : Fin r₂ => ¬t.1 < r₁),
        (if h : t.1 < r₁ then f ⟨t.1, h⟩ (u, j) else 0) = 0 := by
      refine sum_eq_zero fun t ht => ?_
      have hnot : ¬t.1 < r₁ := (mem_filter.mp ht).2
      simp [hnot]
    rw [hzero, add_zero]
    refine sum_bij (fun t ht => (⟨t.1, (mem_filter.mp ht).2⟩ : Fin r₁)) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro a _ b _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro a _
      exact ⟨⟨a.1, lt_of_lt_of_le a.2 hle⟩, mem_filter.mpr ⟨mem_univ _, a.2⟩, rfl⟩
    · intro t ht
      have hlt : t.1 < r₁ := (mem_filter.mp ht).2
      simp [hlt]
noncomputable def gradT {R : Type*} [CommRing R] {m n : ℕ}
    (F : Tensor (m + 1) n (MvPolynomial (Fin n) R)) :
    Tensor (m + 2) n (MvPolynomial (Fin n) R) :=
  fun ⟨u, j⟩ => MvPolynomial.pderiv (u (Fin.last (m + 1))) (F (Fin.init u, j))
noncomputable def ratDerivNum {R : Type*} [CommRing R] {m n : ℕ}
    (F : Tensor (m + 1) n (MvPolynomial (Fin n) R)) (g : MvPolynomial (Fin n) R) :
    Tensor (m + 2) n (MvPolynomial (Fin n) R) :=
  fun ⟨u, j⟩ =>
    g * MvPolynomial.pderiv (u (Fin.last (m + 1))) (F (Fin.init u, j)) -
      F (Fin.init u, j) * MvPolynomial.pderiv (u (Fin.last (m + 1))) g
lemma HasTensorPR_ratDerivNum_of_red {R : Type*} [CommRing R] {m n : ℕ}
    (F : Tensor (m + 1) n (MvPolynomial (Fin n) R)) (g : MvPolynomial (Fin n) R)
    (hF : IsRedTensor F) :
    HasTensorPR (ratDerivNum F g) 2 := by
  rcases hF with ⟨S, hS, A, B, hEq⟩
  let S' : Finset (Fin (m + 2)) := S.map Fin.castSuccEmb
  let S'' : Finset (Fin (m + 2)) := insert (Fin.last (m + 1)) S'
  have hlast_not : Fin.last (m + 1) ∉ S' := by
    simp only [S', Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    intro i _ hi; exact castSucc_ne_last i hi
  have hS'_ne : S'.Nonempty := by
    obtain ⟨i0, hi0⟩ := hS
    exact ⟨i0.castSucc, Finset.mem_map_of_mem _ hi0⟩
  have hS''_ne : S''.Nonempty := Finset.insert_nonempty _ _
  let A₁ : (S'' → Fin n) → MvPolynomial (Fin n) R := fun v =>
    g * MvPolynomial.pderiv (v ⟨Fin.last (m + 1), Finset.mem_insert_self _ _⟩)
      (A fun i => v ⟨i.1.castSucc, Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ i.2)⟩)
  let B₁ : ({i : Fin (m + 2) // i ∉ S''} → Fin n) → Fin n → MvPolynomial (Fin n) R := fun w j =>
    B (fun i => w ⟨i.1.castSucc, by
      intro hmem
      rcases Finset.mem_insert.mp hmem with hlast | hmap
      · exact castSucc_ne_last i.1 hlast
      · rcases Finset.mem_map.mp hmap with ⟨t, ht, htEq⟩
        exact i.2 (Fin.castSucc_injective _ htEq ▸ ht)⟩) j
  let T₁ : Tensor (m + 2) n (MvPolynomial (Fin n) R) :=
    fun ⟨u, j⟩ => A₁ (fun i => u i.1) * B₁ (fun i => u i.1) j
  let A₂ : (S' → Fin n) → MvPolynomial (Fin n) R := fun v =>
    A fun i => v ⟨i.1.castSucc, Finset.mem_map_of_mem _ i.2⟩
  let B₂ : ({i : Fin (m + 2) // i ∉ S'} → Fin n) → Fin n → MvPolynomial (Fin n) R := fun w j =>
    let bval := B (fun i => w ⟨i.1.castSucc, by
      intro hmap
      rcases Finset.mem_map.mp hmap with ⟨t, ht, htEq⟩
      exact i.2 (Fin.castSucc_injective _ htEq ▸ ht)⟩) j
    let a := w ⟨Fin.last (m + 1), hlast_not⟩
    g * MvPolynomial.pderiv a bval - bval * MvPolynomial.pderiv a g
  let T₂ : Tensor (m + 2) n (MvPolynomial (Fin n) R) :=
    fun ⟨u, j⟩ => A₂ (fun i => u i.1) * B₂ (fun i => u i.1) j
  refine ⟨![T₁, T₂], fun t => ?_, ?_⟩
  · fin_cases t
    · exact ⟨S'', hS''_ne, A₁, B₁, fun _ _ => rfl⟩
    · exact ⟨S', hS'_ne, A₂, B₂, fun _ _ => rfl⟩
  · funext ⟨u, j⟩
    simp only [ratDerivNum, Fin.sum_univ_two, Finset.sum_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, T₁, T₂, A₁, B₁, A₂, B₂]
    rw [hEq (Fin.init u) j, pderiv_mul]
    simp only [Fin.init]
    ring
lemma HasTensorPR_ratDerivNum {R : Type*} [CommRing R] {m n r : ℕ}
    (F : Tensor (m + 1) n (MvPolynomial (Fin n) R)) (g : MvPolynomial (Fin n) R)
    (hF : HasTensorPR F r) :
    HasTensorPR (ratDerivNum F g) (2 * r) := by
  induction r generalizing F with
  | zero =>
    rcases hF with ⟨f, _, rfl⟩
    have h0 : (∑ t : Fin 0, f t) = 0 := by simp
    rw [h0]
    have hzero : ratDerivNum (0 : Tensor (m + 1) n (MvPolynomial (Fin n) R)) g = 0 := by
      ext ⟨u, j⟩; simp [ratDerivNum]
    rw [hzero]
    exact ⟨elim0, fun t => elim0 t, by simp⟩
  | succ r ih =>
    rcases hF with ⟨f, hred, rfl⟩
    have hlin : ratDerivNum (∑ i : Fin (r + 1), f i) g =
        ratDerivNum (∑ i : Fin r, f i.castSucc) g + ratDerivNum (f (Fin.last r)) g := by
      rw [Fin.sum_univ_castSucc]
      ext ⟨u, j⟩
      simp only [ratDerivNum, Pi.add_apply, map_add]
      ring
    rw [hlin]
    have h1 : HasTensorPR (ratDerivNum (∑ i : Fin r, f i.castSucc) g) (2 * r) :=
      ih (∑ i : Fin r, f i.castSucc) ⟨fun i => f i.castSucc, fun i => hred i.castSucc, rfl⟩
    have h2 : HasTensorPR (ratDerivNum (f (Fin.last r)) g) 2 :=
      HasTensorPR_ratDerivNum_of_red (f (Fin.last r)) g (hred (Fin.last r))
    simpa [Nat.mul_succ] using h1.add h2
noncomputable def polyRedQ {K : Type*} [CommRing K] {m n rd : ℕ}
    (p : Fin (m + 2) → Fin n → K) (I J : Fin rd ↪ Fin n) :
    Tensor (m + 1) n (MvPolynomial (Fin n) (MvPolynomial (TensorIdx (m + 2) n) K)) :=
  fun ⟨u, j⟩ =>
    ∑ a : Fin n, ∑ b : Fin n,
      MvPolynomial.C (MvPolynomial.X (Fin.snoc u a, j) *
        matQ I J (polyMatSlice p) a b) * MvPolynomial.X b
lemma HasTensorPR_gradT_polyRedQ {K : Type*} [CommRing K] {m n rd : ℕ}
    (p : Fin (m + 2) → Fin n → K) (I J : Fin rd ↪ Fin n) :
    HasTensorPR (gradT (polyRedQ p I J)) rd := by
  let R_T := MvPolynomial (TensorIdx (m + 2) n) K
  let A_sym := polyMatSlice p
  let M : Matrix (Fin rd) (Fin n) R_T := (A_sym.submatrix I J).adjugate * A_sym.submatrix I id
  let S : Finset (Fin (m + 2)) := {Fin.last (m + 1)}
  have hS_ne : S.Nonempty := Finset.singleton_nonempty _
  let piece : Fin rd → Tensor (m + 2) n (MvPolynomial (Fin n) R_T) := fun t ⟨u, j⟩ =>
    MvPolynomial.C (M t (u (Fin.last (m + 1)))) *
      MvPolynomial.C (MvPolynomial.X (Fin.snoc (Fin.init u) (J t), j))
  refine ⟨piece, fun t => ?_, ?_⟩
  · refine ⟨S, hS_ne,
      fun v => MvPolynomial.C (M t (v ⟨Fin.last (m + 1), Finset.mem_singleton_self _⟩)),
      fun w j => MvPolynomial.C (MvPolynomial.X
        (Fin.snoc (fun i : Fin (m + 1) => w ⟨i.castSucc, by
          simp only [S, Finset.mem_singleton]; exact castSucc_ne_last i⟩) (J t), j)),
      fun u j => rfl⟩
  · funext ⟨u, j⟩
    simp only [gradT, polyRedQ, Finset.sum_apply, piece]
    rw [map_sum]
    have hinner : ∀ a : Fin n,
        MvPolynomial.pderiv (u (Fin.last (m + 1)))
          (∑ b : Fin n, MvPolynomial.C (MvPolynomial.X (Fin.snoc (Fin.init u) a, j) *
            matQ I J A_sym a b) * MvPolynomial.X b) =
        MvPolynomial.C (MvPolynomial.X (Fin.snoc (Fin.init u) a, j) *
          matQ I J A_sym a (u (Fin.last (m + 1)))) := by
      intro a
      rw [map_sum]
      rw [sum_eq_single (u (Fin.last (m + 1)))]
      · rw [pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
          MvPolynomial.pderiv_X_self, mul_one]
      · intro b _ hne
        rw [pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
          MvPolynomial.pderiv_X, Pi.single_eq_of_ne hne, mul_zero]
      · intro h; exact (h (mem_univ _)).elim
    have hsum_eq : ∑ a : Fin n, MvPolynomial.pderiv (u (Fin.last (m + 1)))
          (∑ b : Fin n, MvPolynomial.C (MvPolynomial.X (Fin.snoc (Fin.init u) a, j) *
            matQ I J (polyMatSlice p) a b) * MvPolynomial.X b) =
        ∑ a : Fin n, MvPolynomial.C (MvPolynomial.X (Fin.snoc (Fin.init u) a, j) *
          matQ I J A_sym a (u (Fin.last (m + 1)))) :=
      sum_congr rfl fun a _ => hinner a
    rw [hsum_eq]
    calc ∑ a : Fin n, MvPolynomial.C (MvPolynomial.X (Fin.snoc (Fin.init u) a, j) *
            matQ I J A_sym a (u (Fin.last (m + 1))))
        = ∑ a : Fin n, ∑ t : Fin rd,
            if J t = a then MvPolynomial.C (MvPolynomial.X (Fin.snoc (Fin.init u) a, j) *
              M t (u (Fin.last (m + 1)))) else 0 := by
          refine sum_congr rfl fun a _ => ?_
          simp only [matQ, M, mul_sum]
          rw [map_sum]
          refine sum_congr rfl fun t _ => by split_ifs <;> simp
      _ = ∑ t : Fin rd, ∑ a : Fin n,
            if J t = a then MvPolynomial.C (MvPolynomial.X (Fin.snoc (Fin.init u) a, j) *
              M t (u (Fin.last (m + 1)))) else 0 := sum_comm
      _ = ∑ t : Fin rd, MvPolynomial.C (M t (u (Fin.last (m + 1)))) *
            MvPolynomial.C (MvPolynomial.X (Fin.snoc (Fin.init u) (J t), j)) := by
          refine sum_congr rfl fun t _ => ?_
          simp only [Finset.sum_ite_eq, mem_univ, ↓reduceIte, map_mul]
          exact mul_comm _ _
structure FormalRatTensor (K : Type*) [CommRing K] (m n : ℕ) where
  num : Tensor (m + 1) n (MvPolynomial (TensorIdx (m + 1) n) K)
  den : MvPolynomial (TensorIdx (m + 1) n) K
lemma pderiv_map_comm {R S σ : Type*} [CommSemiring R] [CommSemiring S] (ψ : R →+* S) (i : σ)
    (P : MvPolynomial σ R) :
    MvPolynomial.pderiv i (P.map ψ) = (MvPolynomial.pderiv i P).map ψ := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    classical
    simp only [map_mul, MvPolynomial.map_X, pderiv_mul, hp]
    by_cases hji : j = i
    · subst hji; simp
    · simp [MvPolynomial.pderiv_X, Pi.single_eq_of_ne hji]
theorem theorem_7_1 {K : Type*} [Field K] :
    ∀ {m n : ℕ} (p : Fin (m + 1) → Fin n → K) (r : Fin (m + 1) → ℕ),
      ∃ ℱ : Set (FormalRatTensor K m n),
        (∀ R ∈ ℱ, HasTensorPR R.num (normLR r)) ∧
        (∀ (L : Type*) [Field L] [Infinite L] (φ : K →+* L) (T : Tensor (m + 1) n L),
          colexLe (LR_over L T (fun i a => φ (p i a))) r →
          ∀ R ∈ ℱ, mapT (MvPolynomial.eval₂Hom φ T) R.num = (MvPolynomial.eval₂ φ T R.den) • T) ∧
        (∀ T : Tensor (m + 1) n K, LR_over K T p = r →
          ∃ R ∈ ℱ, eval T R.den ≠ 0)
  | 0, n, p, r => by
    let r0 : ℕ := r 0
    let M : Matrix (Fin n) (Fin n) (MvPolynomial (TensorIdx 1 n) K) :=
      fun j a => MvPolynomial.X (fun _ => a, j)
    let mkRat : (Fin r0 ↪ Fin n) → (Fin r0 ↪ Fin n) → FormalRatTensor K 0 n := fun I J =>
      { num := fun ⟨u, j⟩ =>
          (M.submatrix id J * (M.submatrix I J).adjugate * M.submatrix I id) j (u 0)
        den := (M.submatrix I J).det }
    let ℱ : Set (FormalRatTensor K 0 n) := { R | ∃ I J, R = mkRat I J }
    refine ⟨ℱ, ?_, ?_, ?_⟩
    · rintro R ⟨I, J, rfl⟩
      change HasTensorPR (mkRat I J).num r0
      let B_mat := (M.submatrix I J).adjugate * M.submatrix I id
      let piece : Fin r0 → Tensor 1 n (MvPolynomial (TensorIdx 1 n) K) := fun t ⟨u, j⟩ =>
        B_mat t (u 0) * M j (J t)
      refine ⟨piece, fun t => ?_, ?_⟩
      · refine ⟨univ, ⟨0, mem_univ 0⟩,
          fun v => B_mat t (v ⟨0, mem_univ 0⟩),
          fun _ j => M j (J t), fun u j => rfl⟩
      · funext ⟨u, j⟩
        simp only [Finset.sum_apply]
        change (M.submatrix id J * (M.submatrix I J).adjugate * M.submatrix I id) j (u 0) =
          ∑ t : Fin r0, piece t (u, j)
        rw [Matrix.mul_assoc]
        simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, piece, B_mat]
        refine sum_congr rfl fun t _ => mul_comm _ _
    · intro L _ _ φ T hle R hR
      rcases hR with ⟨I, J, rfl⟩
      have hmat : M.map (MvPolynomial.eval₂Hom φ T) = matSlice T (fun i a => φ (p i a)) 0 := by
        ext j a
        change MvPolynomial.eval₂ φ T (MvPolynomial.X (fun _ => a, j)) =
          matSlice T (fun i a => φ (p i a)) 0 j a
        rw [MvPolynomial.eval₂_X]
        simp only [matSlice]
        have hu : ∀ u : Fin 1 → Fin n, (u 0 = a) ↔ u = (fun _ => a) := by
          intro u; constructor
          · intro h; funext i; fin_cases i; exact h
          · intro h; rw [h]
        have hsum : (∑ u : Fin 1 → Fin n, if u 0 = a then
            T (u, j) * ∏ k ∈ univ.erase (0 : Fin 1), φ (p k (u k)) else 0) =
            T (fun _ => a, j) := by
          have herase : univ.erase (0 : Fin 1) = ∅ := by
            ext k; fin_cases k; simp
          simp only [herase, Finset.prod_empty, mul_one]
          rw [sum_eq_single (fun _ => a)]
          · simp
          · intro u _ hne
            have h0 : u 0 ≠ a := fun h => hne ((hu u).mp h)
            simp [h0]
          · intro h; exact (h (mem_univ _)).elim
        exact hsum.symm
      have hrk : (matSlice T (fun i a => φ (p i a)) 0).rank ≤ r0 := hle
      have hlem := lemma_3_1_le (matSlice T (fun i a => φ (p i a)) 0) I J hrk
      ext ⟨u, j⟩
      have hentry := congrFun (congrFun hlem j) (u 0)
      have hdet : MvPolynomial.eval₂ φ T (mkRat I J).den =
          ((matSlice T (fun i a => φ (p i a)) 0).submatrix I J).det := by
        change MvPolynomial.eval₂Hom φ T (M.submatrix I J).det = _
        have h1 : MvPolynomial.eval₂Hom φ T (M.submatrix I J).det =
            ((M.submatrix I J).map (MvPolynomial.eval₂Hom φ T)).det := by
          simpa [RingHom.mapMatrix_apply] using
            RingHom.map_det (MvPolynomial.eval₂Hom φ T) (M.submatrix I J)
        rw [h1, ← hmat]; congr 1
      have hT_eq : matSlice T (fun i a => φ (p i a)) 0 j (u 0) = T (u, j) := by
        have h := congrFun (congrFun hmat j) (u 0)
        rw [← h]
        change MvPolynomial.eval₂ φ T (MvPolynomial.X (fun _ => u 0, j)) = T (u, j)
        rw [MvPolynomial.eval₂_X]
        congr 1; exact Prod.ext (funext fun i => by fin_cases i; rfl) rfl
      have hnum : MvPolynomial.eval₂Hom φ T ((mkRat I J).num (u, j)) =
          ((matSlice T (fun i a => φ (p i a)) 0).submatrix id J *
            ((matSlice T (fun i a => φ (p i a)) 0).submatrix I J).adjugate *
            (matSlice T (fun i a => φ (p i a)) 0).submatrix I id) j (u 0) := by
        let ψ := MvPolynomial.eval₂Hom φ T
        have hmap_mul : ∀ {a b c : ℕ} (X : Matrix (Fin a) (Fin b) (MvPolynomial (TensorIdx 1 n) K))
            (Y : Matrix (Fin b) (Fin c) (MvPolynomial (TensorIdx 1 n) K)),
            (X * Y).map ψ = X.map ψ * Y.map ψ := by
          intro a b c X Y
          ext r s
          simp [Matrix.mul_apply, map_sum, map_mul]
        have h1 : ((M.submatrix id J * (M.submatrix I J).adjugate * M.submatrix I id).map ψ) =
            ((M.map ψ).submatrix id J * ((M.map ψ).submatrix I J).adjugate *
              (M.map ψ).submatrix I id) := by
          rw [hmap_mul, hmap_mul, map_adjugate_eq ψ (M.submatrix I J)]
          rfl
        have h2 := congrFun (congrFun h1 j) (u 0)
        rw [hmat] at h2
        exact h2
      simp only [mapT, Pi.smul_apply, smul_eq_mul]
      rw [hnum, hentry, Matrix.smul_apply, smul_eq_mul, hdet, hT_eq]
    · intro T hLR
      have hrk : (matSlice T p 0).rank = r0 := congrFun hLR 0
      obtain ⟨I₀, J₀, hdet₀⟩ := exists_submatrix_det_ne_zero (matSlice T p 0)
      let I : Fin r0 ↪ Fin n := (Fin.castOrderIso hrk.symm).toEquiv.toEmbedding.trans I₀
      let J : Fin r0 ↪ Fin n := (Fin.castOrderIso hrk.symm).toEquiv.toEmbedding.trans J₀
      refine ⟨mkRat I J, ⟨I, J, rfl⟩, ?_⟩
      have hmat : M.map (eval T) = matSlice T p 0 := by
        ext j a
        change eval T (MvPolynomial.X (fun _ => a, j)) = matSlice T p 0 j a
        rw [eval_X]
        simp only [matSlice]
        have hu : ∀ u : Fin 1 → Fin n, (u 0 = a) ↔ u = (fun _ => a) := by
          intro u; constructor
          · intro h; funext i; fin_cases i; exact h
          · intro h; rw [h]
        have herase : univ.erase (0 : Fin 1) = ∅ := by ext k; fin_cases k; simp
        simp only [herase, Finset.prod_empty, mul_one]
        symm
        rw [sum_eq_single (fun _ => a)]
        · simp
        · intro u _ hne
          have h0 : u 0 ≠ a := fun h => hne ((hu u).mp h)
          simp [h0]
        · intro h; exact (h (mem_univ _)).elim
      have hdet : eval T (mkRat I J).den = ((matSlice T p 0).submatrix I J).det := by
        have h1 : eval T (M.submatrix I J).det =
            ((M.submatrix I J).map (eval T)).det := by
          simpa [RingHom.mapMatrix_apply] using RingHom.map_det (eval T) (M.submatrix I J)
        rw [show (mkRat I J).den = (M.submatrix I J).det from rfl, h1, ← hmat]; congr 1
      rw [hdet]
      have hre : (matSlice T p 0).submatrix I J =
          ((matSlice T p 0).submatrix I₀ J₀).submatrix (Fin.castOrderIso hrk.symm).toEquiv
            (Fin.castOrderIso hrk.symm).toEquiv := by ext a b; rfl
      rw [hre, Matrix.det_submatrix_equiv_self]
      exact hdet₀
  | m + 1, n, p, r => by
    obtain ⟨ℱ', hℱ'_pr, hℱ'_id, hℱ'_def⟩ := theorem_7_1 (Fin.init p) (Fin.init r)
    set rd := r (Fin.last (m + 1))
    let R_T := MvPolynomial (TensorIdx (m + 2) n) K
    let R_Tv := MvPolynomial (Fin n) R_T
    let A_sym : Matrix (Fin n) (Fin n) R_T := polyMatSlice p
    let mkRat : FormalRatTensor K m n → (Fin rd ↪ Fin n) → (Fin rd ↪ Fin n) → (Fin n → K) →
        FormalRatTensor K (m + 1) n := fun R' I J y =>
      let c : R_T := (A_sym.submatrix I J).det
      let ψP : MvPolynomial (TensorIdx (m + 1) n) K →+* R_Tv :=
        MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) (polyRed p I J)
      let F_comp : Tensor (m + 1) n R_Tv := mapT ψP R'.num
      let g_comp : R_Tv := ψP R'.den
      let S_num : Tensor (m + 1) n R_Tv := F_comp + g_comp • polyRedQ p I J
      let S_den : R_Tv := MvPolynomial.C c * g_comp
      let evY : R_Tv →+* R_T := eval (fun b => MvPolynomial.C (y b))
      { num := mapT evY (ratDerivNum S_num S_den)
        den := evY (S_den ^ 2) }
    let ℱ : Set (FormalRatTensor K (m + 1) n) :=
      { R | ∃ R' ∈ ℱ', ∃ (I J : Fin rd ↪ Fin n) (y : Fin n → K), R = mkRat R' I J y }
    refine ⟨ℱ, ?_, ?_, ?_⟩
    ·
      rintro R ⟨R', hR', I, J, y, rfl⟩
      let c : R_T := (A_sym.submatrix I J).det
      let ψP : MvPolynomial (TensorIdx (m + 1) n) K →+* R_Tv :=
        MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) (polyRed p I J)
      let F_comp : Tensor (m + 1) n R_Tv := mapT ψP R'.num
      let g_comp : R_Tv := ψP R'.den
      let S_num : Tensor (m + 1) n R_Tv := F_comp + g_comp • polyRedQ p I J
      let S_den : R_Tv := MvPolynomial.C c * g_comp
      let evY : R_Tv →+* R_T := eval (fun b => MvPolynomial.C (y b))
      have hdecomp : ratDerivNum S_num S_den =
          ((MvPolynomial.C c : R_Tv) • ratDerivNum F_comp g_comp) +
          ((MvPolynomial.C c : R_Tv) * g_comp ^ 2) • gradT (polyRedQ p I J) := by
        funext ⟨u, j⟩
        simp only [ratDerivNum, gradT, S_num, S_den, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          map_add]
        dsimp only [R_Tv]
        rw [pderiv_mul, pderiv_mul, MvPolynomial.pderiv_C]
        ring
      have hPR1 : HasTensorPR ((MvPolynomial.C c : R_Tv) • ratDerivNum F_comp g_comp)
          (2 * normLR (Fin.init r)) :=
        (HasTensorPR_ratDerivNum F_comp g_comp ((hℱ'_pr R' hR').map ψP)).smul _
      have hPR2 : HasTensorPR (((MvPolynomial.C c : R_Tv) * g_comp ^ 2) • gradT (polyRedQ p I J)) rd :=
        (HasTensorPR_gradT_polyRedQ p I J).smul _
      have hPR_sum : HasTensorPR (ratDerivNum S_num S_den) (2 * normLR (Fin.init r) + rd) := by
        rw [hdecomp]
        exact hPR1.add hPR2
      exact hPR_sum.map evY
    ·
      intro L _ _ φ T hle R hR
      rcases hR with ⟨R', hR', I, J, y, rfl⟩
      let c : R_T := (A_sym.submatrix I J).det
      let ψP : MvPolynomial (TensorIdx (m + 1) n) K →+* R_Tv :=
        MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) (polyRed p I J)
      let F_comp : Tensor (m + 1) n R_Tv := mapT ψP R'.num
      let g_comp : R_Tv := ψP R'.den
      let S_num : Tensor (m + 1) n R_Tv := F_comp + g_comp • polyRedQ p I J
      let S_den : R_Tv := MvPolynomial.C c * g_comp
      let evY : R_Tv →+* R_T := eval (fun b => MvPolynomial.C (y b))
      let ψT : R_T →+* L := MvPolynomial.eval₂Hom φ T
      let sNum : Tensor (m + 1) n (MvPolynomial (Fin n) L) := mapT (MvPolynomial.map ψT) S_num
      let sDen : MvPolynomial (Fin n) L := S_den.map ψT
      let tSlice : Tensor (m + 1) n (MvPolynomial (Fin n) L) := fun ⟨w, j⟩ =>
        ∑ a : Fin n, MvPolynomial.C (T (Fin.snoc w a, j)) * MvPolynomial.X a
      let A_T : Matrix (Fin n) (Fin n) L := matSlice T (fun i a => φ (p i a)) (Fin.last (m + 1))
      have hcomp_eval : ∀ (h : MvPolynomial (TensorIdx (m + 1) n) K) (v : Fin n → L),
          eval v ((ψP h).map ψT) =
          MvPolynomial.eval₂ φ (sliceLast T (matP I J A_T *ᵥ v)) h := by
        intro h v
        let Φ : R_Tv →+* L := (eval v).comp (MvPolynomial.map ψT)
        change Φ (MvPolynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C) (polyRed p I J) h) = _
        rw [MvPolynomial.hom_eval₂]
        have hφ : Φ.comp (MvPolynomial.C.comp MvPolynomial.C) = φ := by
          ext a
          dsimp only [Φ, ψT, RingHom.comp_apply]
          rw [MvPolynomial.map_C, eval_C, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
        have harg : (fun i => Φ (polyRed p I J i)) = sliceLast T (matP I J A_T *ᵥ v) := by
          funext ⟨w, j⟩
          dsimp only [Φ, ψT, RingHom.comp_apply, polyRed, sliceLast, Matrix.mulVec, dotProduct]
          rw [map_sum, map_sum]
          refine sum_congr rfl fun a _ => ?_
          rw [map_sum, map_sum, mul_sum]
          refine sum_congr rfl fun b _ => ?_
          rw [map_mul, map_mul, MvPolynomial.map_C, eval_C,
            MvPolynomial.map_X, eval_X, map_mul, MvPolynomial.coe_eval₂Hom,
            MvPolynomial.eval₂_X]
          have hP := congrFun (congrFun (map_matP (MvPolynomial.eval₂Hom φ T) I J (polyMatSlice p)) a) b
          rw [map_eval₂_polyMatSlice] at hP
          simp only [Matrix.map_apply, MvPolynomial.coe_eval₂Hom] at hP
          dsimp only [A_T]
          rw [hP]
          ring
        rw [hφ, harg]
      have hQ_eval : ∀ (idx : TensorIdx (m + 1) n) (v : Fin n → L),
          eval v ((polyRedQ p I J idx).map ψT) =
          sliceLast T (matQ I J A_T *ᵥ v) idx := by
        rintro ⟨w, j⟩ v
        dsimp only [polyRedQ, sliceLast, Matrix.mulVec, dotProduct, ψT]
        rw [map_sum, map_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [map_sum, map_sum, mul_sum]
        refine sum_congr rfl fun b _ => ?_
        rw [map_mul, map_mul, MvPolynomial.map_C, eval_C,
          MvPolynomial.map_X, eval_X, map_mul, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X]
        have hQ := congrFun (congrFun (map_matQ (MvPolynomial.eval₂Hom φ T) I J (polyMatSlice p)) a) b
        rw [map_eval₂_polyMatSlice] at hQ
        simp only [Matrix.map_apply, MvPolynomial.coe_eval₂Hom] at hQ
        dsimp only [A_T]
        rw [hQ]
        ring
      have hc_eval : ψT c = (A_T.submatrix I J).det := by
        change MvPolynomial.eval₂Hom φ T ((polyMatSlice p).submatrix I J).det = _
        have h1 : MvPolynomial.eval₂Hom φ T ((polyMatSlice p).submatrix I J).det =
            (((polyMatSlice p).submatrix I J).map (MvPolynomial.eval₂Hom φ T)).det := by
          simpa [RingHom.mapMatrix_apply] using
            RingHom.map_det (MvPolynomial.eval₂Hom φ T) ((polyMatSlice p).submatrix I J)
        dsimp only [A_T]
        rw [h1, ← map_eval₂_polyMatSlice φ p T]; congr 1
      have hpoly_eq : ∀ idx : TensorIdx (m + 1) n, sNum idx = sDen * tSlice idx := by
        intro idx
        apply sub_eq_zero.mp
        apply eval_eq_zero_imp_eq_zero
        intro v
        rw [map_sub, map_mul]
        apply sub_eq_zero.mpr
        have hLR_slice : colexLe (LR_over L (sliceLast T (matP I J A_T *ᵥ v))
            (fun i a => φ (Fin.init p i a))) (Fin.init r) :=
          ((lemma_5_9 L T (fun i a => φ (p i a)) r).mp hle).2 I J v
        have hIH := hℱ'_id L φ (sliceLast T (matP I J A_T *ᵥ v)) hLR_slice R' hR'
        have hIH_idx := congrFun hIH idx
        simp only [mapT, Pi.smul_apply, smul_eq_mul, MvPolynomial.coe_eval₂Hom] at hIH_idx
        have hsNum_ev : eval v (sNum idx) =
            MvPolynomial.eval₂ φ (sliceLast T (matP I J A_T *ᵥ v)) R'.den *
              (sliceLast T (matP I J A_T *ᵥ v) idx + sliceLast T (matQ I J A_T *ᵥ v) idx) := by
          simp only [sNum, S_num, F_comp, g_comp, mapT, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            map_add, map_mul]
          rw [hcomp_eval (R'.num idx) v, hcomp_eval R'.den v, hQ_eval idx v, hIH_idx]
          ring
        have hsum_slice : sliceLast T (matP I J A_T *ᵥ v) idx + sliceLast T (matQ I J A_T *ᵥ v) idx =
            (A_T.submatrix I J).det * sliceLast T v idx := by
          rcases idx with ⟨w, j⟩
          simp only [sliceLast, Matrix.mulVec, dotProduct]
          rw [← sum_add_distrib]
          calc ∑ a : Fin n, (T (Fin.snoc w a, j) * ∑ b : Fin n, matP I J A_T a b * v b +
                  T (Fin.snoc w a, j) * ∑ b : Fin n, matQ I J A_T a b * v b)
              = ∑ a : Fin n, T (Fin.snoc w a, j) *
                  ∑ b : Fin n, (matP I J A_T a b + matQ I J A_T a b) * v b := by
                refine sum_congr rfl fun a _ => ?_
                rw [← mul_add, ← sum_add_distrib]
                congr 1; refine sum_congr rfl fun b _ => by ring
            _ = ∑ a : Fin n, T (Fin.snoc w a, j) * ((A_T.submatrix I J).det * v a) := by
                refine sum_congr rfl fun a _ => ?_
                congr 1
                have hPQ : ∀ b : Fin n, matP I J A_T a b + matQ I J A_T a b =
                    if a = b then (A_T.submatrix I J).det else 0 := by
                  intro b
                  simp only [matP, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
                    sub_add_cancel]
                  by_cases hab : a = b
                  · subst hab; simp
                  · rw [Matrix.one_apply_ne hab, mul_zero, if_neg hab]
                simp_rw [hPQ]
                rw [sum_eq_single a]
                · simp
                · intro b _ hne; simp [Ne.symm hne]
                · intro h; exact (h (mem_univ _)).elim
            _ = (A_T.submatrix I J).det * ∑ a : Fin n, T (Fin.snoc w a, j) * v a := by
                rw [mul_sum]
                refine sum_congr rfl fun a _ => by ring
        have htSlice_ev : eval v (tSlice idx) = sliceLast T v idx := by
          rcases idx with ⟨w, j⟩
          simp [tSlice, sliceLast]
        have hsDen_ev : eval v sDen =
            (A_T.submatrix I J).det * MvPolynomial.eval₂ φ (sliceLast T (matP I J A_T *ᵥ v)) R'.den := by
          simp only [sDen, S_den, g_comp, map_mul, MvPolynomial.map_C, eval_C]
          rw [hc_eval, hcomp_eval R'.den v]
        rw [hsNum_ev, hsum_slice, hsDen_ev, htSlice_ev]
        ring
      have hcomm_evY : ∀ P : R_Tv,
          ψT (evY P) = eval (fun b => φ (y b)) (P.map ψT) := by
        intro P
        let L1 : R_Tv →+* L := ψT.comp evY
        let L2 : R_Tv →+* L := (eval (fun b => φ (y b))).comp (MvPolynomial.map ψT)
        change L1 P = L2 P
        have hEq : L1 = L2 := by
          apply MvPolynomial.ringHom_ext
          · intro r; simp [L1, L2, evY]
          · intro b
            dsimp only [L1, L2, evY, ψT, RingHom.comp_apply]
            rw [eval_X, MvPolynomial.map_X, eval_X,
              MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
        rw [hEq]
      ext ⟨u, j⟩
      simp only [mkRat, mapT, Pi.smul_apply, smul_eq_mul]
      change ψT (evY (ratDerivNum S_num S_den (u, j))) = ψT (evY (S_den ^ 2)) * T (u, j)
      rw [hcomm_evY, hcomm_evY]
      have hderiv_map : (ratDerivNum S_num S_den (u, j)).map ψT =
          sDen ^ 2 * MvPolynomial.C (T (u, j)) := by
        simp only [ratDerivNum, map_sub, map_mul, ← pderiv_map_comm ψT]
        change sDen * MvPolynomial.pderiv (u (Fin.last (m + 1))) (sNum (Fin.init u, j)) -
          sNum (Fin.init u, j) * MvPolynomial.pderiv (u (Fin.last (m + 1))) sDen = _
        rw [hpoly_eq (Fin.init u, j), pderiv_mul]
        have htDeriv : MvPolynomial.pderiv (u (Fin.last (m + 1))) (tSlice (Fin.init u, j)) =
            MvPolynomial.C (T (u, j)) := by
          simp only [tSlice, map_sum]
          rw [sum_eq_single (u (Fin.last (m + 1)))]
          · rw [pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
              MvPolynomial.pderiv_X_self, mul_one, Fin.snoc_init_self]
          · intro a _ hne
            rw [pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
              MvPolynomial.pderiv_X, Pi.single_eq_of_ne hne, mul_zero]
          · intro h; exact (h (mem_univ _)).elim
        rw [htDeriv]
        ring
      rw [hderiv_map, map_mul, eval_C, map_pow, map_pow, map_pow]
    ·
      intro T hLR
      have hrk : (matSlice T p (Fin.last (m + 1))).rank = rd := by
        rw [← LR_over_last K T p, hLR]
      obtain ⟨I₀, J₀, hdet₀⟩ := exists_submatrix_det_ne_zero (matSlice T p (Fin.last (m + 1)))
      let I : Fin rd ↪ Fin n := (Fin.castOrderIso hrk.symm).toEquiv.toEmbedding.trans I₀
      let J : Fin rd ↪ Fin n := (Fin.castOrderIso hrk.symm).toEquiv.toEmbedding.trans J₀
      have hdet : ((matSlice T p (Fin.last (m + 1))).submatrix I J).det ≠ 0 := by
        have hre : (matSlice T p (Fin.last (m + 1))).submatrix I J =
            ((matSlice T p (Fin.last (m + 1))).submatrix I₀ J₀).submatrix
              (Fin.castOrderIso hrk.symm).toEquiv (Fin.castOrderIso hrk.symm).toEquiv := by
          ext a b; rfl
        rw [hre, Matrix.det_submatrix_equiv_self]
        exact hdet₀
      obtain ⟨x, hx_ker, hx_LR⟩ := LR_over_succ_exists_ker K T p
      rw [hLR] at hx_LR
      have hrange := lemma_3_2_range_eq_ker I J (matSlice T p (Fin.last (m + 1))) hrk hdet
      have hx_mem : x ∈ LinearMap.range (matP I J (matSlice T p (Fin.last (m + 1)))).mulVecLin := by
        rw [hrange]; exact hx_ker
      rcases hx_mem with ⟨y, hy⟩
      obtain ⟨R', hR', hg'_ne⟩ := hℱ'_def (sliceLast T x) hx_LR
      refine ⟨mkRat R' I J y, ⟨R', hR', I, J, y, rfl⟩, ?_⟩
      let c : R_T := (A_sym.submatrix I J).det
      let ψP : MvPolynomial (TensorIdx (m + 1) n) K →+* R_Tv :=
        MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) (polyRed p I J)
      let evY : R_Tv →+* R_T := eval (fun b => MvPolynomial.C (y b))
      let ψT : R_T →+* K := MvPolynomial.eval₂Hom (RingHom.id K) T
      have hcomm : ∀ P : R_Tv, ψT (evY P) = eval y (P.map ψT) := by
        intro P
        let L1 : R_Tv →+* K := ψT.comp evY
        let L2 : R_Tv →+* K := (eval y).comp (MvPolynomial.map ψT)
        change L1 P = L2 P
        have hEq : L1 = L2 := by
          apply MvPolynomial.ringHom_ext
          · intro a; simp [L1, L2, evY]
          · intro b
            dsimp only [L1, L2, evY, ψT, RingHom.comp_apply]
            rw [eval_X, MvPolynomial.map_X, eval_X,
              MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
            rfl
        rw [hEq]
      have hmatK : (polyMatSlice p).map ψT = matSlice T p (Fin.last (m + 1)) :=
        map_eval₂_polyMatSlice (RingHom.id K) p T
      have hcK : ψT c = ((matSlice T p (Fin.last (m + 1))).submatrix I J).det := by
        have h1 : ψT ((polyMatSlice p).submatrix I J).det =
            (((polyMatSlice p).submatrix I J).map ψT).det := by
          simpa [RingHom.mapMatrix_apply] using RingHom.map_det ψT ((polyMatSlice p).submatrix I J)
        rw [show c = ((polyMatSlice p).submatrix I J).det from rfl, h1, ← hmatK]; congr 1
      have hgK : eval y ((ψP R'.den).map ψT) = eval (sliceLast T x) R'.den := by
        let Φ : R_Tv →+* K := (eval y).comp (MvPolynomial.map ψT)
        change Φ (MvPolynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C) (polyRed p I J) R'.den) = _
        rw [MvPolynomial.hom_eval₂]
        have hφ : Φ.comp (MvPolynomial.C.comp MvPolynomial.C) = RingHom.id K := by
          ext a
          dsimp only [Φ, ψT, RingHom.comp_apply]
          rw [MvPolynomial.map_C, eval_C, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
        have harg : (fun i => Φ (polyRed p I J i)) = sliceLast T x := by
          funext ⟨w, j⟩
          rw [← hy]
          dsimp only [Φ, ψT, RingHom.comp_apply, polyRed, sliceLast]
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
          rw [map_sum, map_sum]
          refine sum_congr rfl fun a _ => ?_
          rw [map_sum, map_sum, mul_sum]
          refine sum_congr rfl fun b _ => ?_
          rw [map_mul, map_mul, MvPolynomial.map_C, eval_C,
            MvPolynomial.map_X, eval_X, map_mul, MvPolynomial.coe_eval₂Hom,
            MvPolynomial.eval₂_X]
          have hP := congrFun (congrFun (map_matP ψT I J (polyMatSlice p)) a) b
          rw [hmatK] at hP
          change MvPolynomial.eval₂ (RingHom.id K) T (matP I J (polyMatSlice p) a b) =
            matP I J (matSlice T p (Fin.last (m + 1))) a b at hP
          rw [hP]
          ring
        rw [hφ, harg]
        rfl
      change ψT (evY ((MvPolynomial.C c * ψP R'.den) ^ 2)) ≠ 0
      rw [hcomm, map_pow, map_mul, MvPolynomial.map_C, map_pow, map_mul, eval_C,
        hcK, hgK]
      exact pow_ne_zero 2 (mul_ne_zero hdet hg'_ne)
theorem theorem_1_2 {K L : Type*} [Field K] [Field L] [Infinite L] (φ : K →+* L)
    {m n : ℕ} (T : Tensor (m + 1) n K) (p : Fin (m + 1) → Fin n → K)
    (hstable : LR_over K T p = LR_over L (mapT φ T) (fun i a => φ (p i a))) :
    HasTensorPR T (normLR (LR_over K T p)) := by
  set r := LR_over K T p
  obtain ⟨ℱ, hℱ_pr, hℱ_id, hℱ_def⟩ := theorem_7_1 p r
  obtain ⟨R, hR, hden_ne⟩ := hℱ_def T rfl
  have hle : colexLe (LR_over L (mapT φ T) (fun i a => φ (p i a))) r := by
    rw [← hstable]; exact colexLe_refl r
  have hid := hℱ_id L φ (mapT φ T) hle R hR
  have heval_comm : ∀ h : MvPolynomial (TensorIdx (m + 1) n) K,
      MvPolynomial.eval₂ φ (mapT φ T) h = φ (eval T h) := by
    intro h
    change MvPolynomial.eval₂ φ (fun idx => φ (T idx)) h =
      φ (MvPolynomial.eval₂ (RingHom.id K) T h)
    rw [MvPolynomial.hom_eval₂]
    rfl
  have hK_eq : mapT (eval T) R.num = (eval T R.den) • T := by
    ext idx
    apply φ.injective
    have hidx := congrFun hid idx
    simp only [mapT, Pi.smul_apply, smul_eq_mul, MvPolynomial.coe_eval₂Hom, map_mul] at hidx ⊢
    rw [← heval_comm (R.num idx), ← heval_comm R.den]
    exact hidx
  have hT_eq : T = (eval T R.den)⁻¹ • mapT (eval T) R.num := by
    rw [hK_eq, smul_smul, inv_mul_cancel₀ hden_ne, one_smul]
  rw [hT_eq]
  exact ((hℱ_pr R hR).map (eval T)).smul _
noncomputable def ratFuncEmb (K : Type*) [Field K] : K →+* RatFunc K :=
  (algebraMap (Polynomial K) (RatFunc K)).comp Polynomial.C
lemma infinite_ratFunc (K : Type*) [Field K] : Infinite (RatFunc K) :=
  Infinite.of_injective (algebraMap (Polynomial K) (RatFunc K))
    (IsFractionRing.injective (Polynomial K) (RatFunc K))
end PartitionRank
end Mo373935MZ
namespace Mo373935MZ
open Mo373935
section AnalyticRank
open scoped Classical in
noncomputable def zeroSet {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (T : Tensor (m + 1) n F) : Finset (Fin (m + 1) → Fin n → F) :=
  univ.filter (fun x => evalT T x = 0)
lemma evalT_zero_vec {K : Type*} [CommSemiring K] {m n : ℕ} (T : Tensor (m + 1) n K) :
    evalT T (0 : Fin (m + 1) → Fin n → K) = 0 := by
  ext j
  simp only [evalT, Pi.zero_apply]
  refine sum_eq_zero fun u _ => ?_
  have hprod : (∏ k : Fin (m + 1), (0 : K)) = 0 :=
    Finset.prod_eq_zero (mem_univ (0 : Fin (m + 1))) rfl
  simp [hprod]
lemma zero_mem_zeroSet {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (T : Tensor (m + 1) n F) : (0 : Fin (m + 1) → Fin n → F) ∈ zeroSet T := by
  classical
  simp [zeroSet, evalT_zero_vec]
lemma zeroSet_card_pos {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (T : Tensor (m + 1) n F) : 0 < (zeroSet T).card :=
  Finset.card_pos.mpr ⟨0, zero_mem_zeroSet T⟩
lemma zeroSet_card_le {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (T : Tensor (m + 1) n F) : (zeroSet T).card ≤ (Fintype.card F) ^ ((m + 1) * n) := by
  calc (zeroSet T).card ≤ (univ : Finset (Fin (m + 1) → Fin n → F)).card :=
        card_le_univ _
    _ = (Fintype.card F) ^ ((m + 1) * n) := by
        simp [card_pi, pow_mul, mul_comm]
lemma field_card_ge_two (F : Type*) [Field F] [Fintype F] : 2 ≤ Fintype.card F :=
  Fintype.one_lt_card
lemma log_field_card_pos (F : Type*) [Field F] [Fintype F] :
    0 < Real.log (Fintype.card F : ℝ) := by
  have h2 : (1 : ℝ) < (Fintype.card F : ℝ) := by
    have := field_card_ge_two F
    exact_mod_cast (show 1 < Fintype.card F by omega)
  exact log_pos h2
noncomputable def AR {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (T : Tensor (m + 1) n F) : ℝ :=
  - Real.log (((zeroSet T).card : ℝ) / ((Fintype.card F : ℝ) ^ ((m + 1) * n))) /
    Real.log (Fintype.card F : ℝ)
lemma AR_nonneg {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (T : Tensor (m + 1) n F) : 0 ≤ AR T := by
  unfold AR
  have hq : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hlog : 0 < Real.log (Fintype.card F : ℝ) := log_field_card_pos F
  have hratio_pos : 0 < ((zeroSet T).card : ℝ) / ((Fintype.card F : ℝ) ^ ((m + 1) * n)) := by
    have hc : (0 : ℝ) < ((zeroSet T).card : ℝ) := by exact_mod_cast zeroSet_card_pos T
    positivity
  have hratio_le : ((zeroSet T).card : ℝ) / ((Fintype.card F : ℝ) ^ ((m + 1) * n)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast zeroSet_card_le T
  have hlog_le : Real.log (((zeroSet T).card : ℝ) / ((Fintype.card F : ℝ) ^ ((m + 1) * n))) ≤ 0 :=
    Real.log_nonpos hratio_pos.le hratio_le
  exact div_nonneg (neg_nonneg.mpr hlog_le) hlog.le
open scoped Classical in
lemma ker_card_eq_pow {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) :
    (univ.filter (fun x : Fin n → F => A *ᵥ x = 0)).card =
      (Fintype.card F) ^ (n - A.rank) := by
  let Kker := LinearMap.ker A.mulVecLin
  let b := Module.finBasis F Kker
  have hfin : A.rank + Module.finrank F Kker = n := by
    have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_pi, card_fin] at h
    exact h
  have hk : Module.finrank F Kker = n - A.rank := by omega
  have hcardK : Fintype.card Kker = (Fintype.card F) ^ (Module.finrank F Kker) := by
    rw [card_congr b.equivFun.toEquiv]
    simp [card_pi]
  have hsub : (univ.filter (fun x : Fin n → F => A *ᵥ x = 0)).card = Fintype.card Kker := by
    rw [← Fintype.card_subtype]
    exact card_congr (Equiv.refl _)
  rw [hsub, hcardK, hk]
open scoped Classical in
lemma prop_6_4 {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (T : Tensor (m + 1) n F) (i : Fin (m + 1)) :
    (∑ z ∈ zeroSet T, ((matSlice T z i).rank : ℝ)) / ((zeroSet T).card : ℝ) ≤ AR T := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hlogq : 0 < Real.log q := log_field_card_pos F
  let Vi : Finset (Fin (m + 1) → Fin n → F) := univ.filter (fun x => x i = 0)
  have hVi_card : (Vi.card : ℝ) = q ^ (m * n) := by
    let e : (Fin m → Fin n → F) ≃ {x : Fin (m + 1) → Fin n → F // x i = 0} :=
      { toFun := fun u => ⟨Fin.insertNth i 0 u, by simp⟩
        invFun := fun x => Fin.removeNth i x.1
        left_inv := fun u => by ext j a; simp [Fin.removeNth_insertNth]
        right_inv := fun x => by
          apply Subtype.ext
          funext j
          by_cases hj : j = i
          · subst hj; simp [x.2]
          · obtain ⟨t, rfl⟩ := exists_succAbove_eq hj
            simp [Fin.insertNth_apply_succAbove, Fin.removeNth] }
    have hnat : Vi.card = (Fintype.card F) ^ (m * n) := by
      have h1 : Vi.card = Fintype.card {x : Fin (m + 1) → Fin n → F // x i = 0} := by
        rw [← Fintype.card_subtype]
      rw [h1, ← card_congr e]
      simp only [card_pi, card_fin, prod_const, card_univ]
      rw [← pow_mul, mul_comm]
    dsimp only [q]
    exact_mod_cast hnat
  have hVi_pos : (0 : ℝ) < (Vi.card : ℝ) := by rw [hVi_card]; positivity
  have hZ_sum : ∀ f : (Fin (m + 1) → Fin n → F) → ℝ,
      (∀ z y, f (update z i y) = f z) →
      ∑ z ∈ zeroSet T, f z =
        ∑ x ∈ Vi, f x * ((univ.filter (fun y : Fin n → F => matSlice T x i *ᵥ y = 0)).card : ℝ) := by
    intro f hf
    have hbi : ∑ z ∈ zeroSet T, f z =
        ∑ x ∈ Vi, ∑ y ∈ univ.filter (fun y : Fin n → F => matSlice T x i *ᵥ y = 0),
          f (update x i y) := by
      rw [← Finset.sum_sigma (s := Vi)
        (t := fun x => univ.filter (fun y : Fin n → F => matSlice T x i *ᵥ y = 0))
        (f := fun q : (Σ _ : Fin (m + 1) → Fin n → F, Fin n → F) => f (update q.1 i q.2))]
      refine sum_bij (fun z _ => ⟨update z i 0, z i⟩) ?_ ?_ ?_ ?_
      · intro z hz
        simp only [zeroSet, mem_filter, mem_univ, true_and] at hz
        rw [Finset.mem_sigma]
        refine ⟨mem_filter.mpr ⟨mem_univ _, by simp⟩,
          mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        rw [matSlice_mulVec, Function.update_idem, Function.update_eq_self]
        exact hz
      · intro z₁ _ z₂ _ h
        have h1 := congrArg Sigma.fst h
        have h2 := congrArg Sigma.snd h
        funext j
        by_cases hj : j = i
        · subst hj; exact h2
        · have := congrFun h1 j
          simpa [Function.update_of_ne hj] using this
      · intro ⟨x, y⟩ hxy
        rw [Finset.mem_sigma] at hxy
        have hx0 : x i = 0 := (mem_filter.mp hxy.1).2
        have hy0 : matSlice T x i *ᵥ y = 0 := (mem_filter.mp hxy.2).2
        refine ⟨update x i y, ?_, ?_⟩
        · simp only [zeroSet, mem_filter, mem_univ, true_and]
          rw [← matSlice_mulVec]; exact hy0
        · apply Sigma.ext
          · funext j
            by_cases hj : j = i
            · subst hj; simp [hx0]
            · simp [Function.update_of_ne hj]
          · simp
      · intro z _
        simp only [Function.update_idem, Function.update_eq_self]
    rw [hbi]
    refine sum_congr rfl fun x _ => ?_
    have hconst : ∀ y, f (update x i y) = f x := fun y => hf x y
    simp_rw [hconst, sum_const, nsmul_eq_mul, mul_comm]
  let X : (Fin (m + 1) → Fin n → F) → ℝ := fun x => q ^ (- ((matSlice T x i).rank : ℝ))
  have hker_eq : ∀ x,
      ((univ.filter (fun y : Fin n → F => matSlice T x i *ᵥ y = 0)).card : ℝ) =
      q ^ n * X x := by
    intro x
    rw [ker_card_eq_pow]
    have hle : (matSlice T x i).rank ≤ n := by simpa using Matrix.rank_le_width (matSlice T x i)
    push_cast
    change q ^ (n - (matSlice T x i).rank) = q ^ n * q ^ (- ((matSlice T x i).rank : ℝ))
    rw [← Real.rpow_natCast q (n - (matSlice T x i).rank), ← Real.rpow_natCast q n,
      ← Real.rpow_add hq_pos]
    congr 1
    rw [Nat.cast_sub hle]
    ring
  have hZcard : ((zeroSet T).card : ℝ) = q ^ n * ∑ x ∈ Vi, X x := by
    have h := hZ_sum (fun _ => (1 : ℝ)) (fun _ _ => rfl)
    simp only [sum_const, nsmul_eq_mul, mul_one, one_mul] at h
    rw [h, mul_sum]
    exact sum_congr rfl fun x _ => hker_eq x
  have hRsum : ∑ z ∈ zeroSet T, ((matSlice T z i).rank : ℝ) =
      q ^ n * ∑ x ∈ Vi, ((matSlice T x i).rank : ℝ) * X x := by
    have h := hZ_sum (fun z => ((matSlice T z i).rank : ℝ))
      (fun z y => by rw [matSlice_indep])
    rw [h, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [hker_eq x]; ring
  let w : (Fin (m + 1) → Fin n → F) → ℝ := fun _ => (Vi.card : ℝ)⁻¹
  have hw_nonneg : ∀ x ∈ Vi, 0 ≤ w x := fun _ _ => inv_nonneg.mpr hVi_pos.le
  have hw_sum : ∑ x ∈ Vi, w x = 1 := by
    simp [w, sum_const, nsmul_eq_mul, mul_inv_cancel₀ hVi_pos.ne']
  have hX_mem : ∀ x ∈ Vi, X x ∈ Set.Ici (0 : ℝ) := fun x _ => (Real.rpow_pos_of_pos hq_pos _).le
  have hjensen := Real.convexOn_mul_log.map_sum_le hw_nonneg hw_sum hX_mem
  simp only [smul_eq_mul] at hjensen
  set μ : ℝ := ((zeroSet T).card : ℝ) / q ^ ((m + 1) * n)
  have hμ_eq : ∑ x ∈ Vi, w x * X x = μ := by
    simp only [w, ← mul_sum]
    have hpow : q ^ ((m + 1) * n) = q ^ (m * n) * q ^ n := by
      rw [← pow_add]; congr 1; ring
    dsimp only [μ]
    rw [hVi_card, hZcard, hpow]
    field_simp [hq_pos.ne']
  have hμ_pos : 0 < μ := by
    have hc : (0 : ℝ) < ((zeroSet T).card : ℝ) := by exact_mod_cast zeroSet_card_pos T
    positivity
  have hRHS_eq : ∑ x ∈ Vi, w x * (X x * Real.log (X x)) =
      - Real.log q * (∑ z ∈ zeroSet T, ((matSlice T z i).rank : ℝ)) / q ^ ((m + 1) * n) := by
    have hterm : ∀ x, X x * Real.log (X x) = - Real.log q * (((matSlice T x i).rank : ℝ) * X x) := by
      intro x
      dsimp only [X]
      rw [Real.log_rpow hq_pos]
      ring
    simp_rw [hterm]
    simp only [w, ← mul_sum]
    have hpow : q ^ ((m + 1) * n) = q ^ (m * n) * q ^ n := by
      rw [← pow_add]; congr 1; ring
    rw [hVi_card, hRsum, hpow]
    field_simp [hq_pos.ne']
  rw [hμ_eq, hRHS_eq] at hjensen
  have hZpos : (0 : ℝ) < ((zeroSet T).card : ℝ) := by exact_mod_cast zeroSet_card_pos T
  unfold AR
  change (∑ z ∈ zeroSet T, ((matSlice T z i).rank : ℝ)) / ((zeroSet T).card : ℝ) ≤
    - Real.log μ / Real.log q
  rw [le_div_iff₀ hlogq, div_mul_eq_mul_div, div_le_iff₀ hZpos]
  have hmul := mul_le_mul_of_nonneg_left hjensen (show (0 : ℝ) ≤ q ^ ((m + 1) * n) by positivity)
  have h1 : q ^ ((m + 1) * n) * (μ * Real.log μ) = ((zeroSet T).card : ℝ) * Real.log μ := by
    dsimp only [μ]
    field_simp [hq_pos.ne']
  have h2 : q ^ ((m + 1) * n) *
      (- Real.log q * (∑ z ∈ zeroSet T, ((matSlice T z i).rank : ℝ)) / q ^ ((m + 1) * n)) =
      - Real.log q * (∑ z ∈ zeroSet T, ((matSlice T z i).rank : ℝ)) := by
    field_simp [hq_pos.ne']
  rw [h1, h2] at hmul
  linarith
end AnalyticRank
section ProbLocalRank
def concatAt {α : Type*} {m : ℕ} (p x : Fin (m + 1) → α) (k : Fin (m + 2)) : Fin (m + 1) → α :=
  fun j => if j.1 < k.1 then p j else x j
lemma concatAt_last {α : Type*} {m : ℕ} (p x : Fin (m + 1) → α) :
    concatAt p x (Fin.last (m + 1)) = p := by
  funext j
  simp [concatAt, j.2]
lemma concatAt_castSucc_eq_update {α : Type*} {m : ℕ} (p x : Fin (m + 1) → α) (i : Fin (m + 1)) :
    concatAt p x i.castSucc = update (concatAt p x i.succ) i (x i) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [concatAt]
  · simp only [Function.update_of_ne hj, concatAt, Fin.val_castSucc, Fin.val_succ]
    have hne : j.1 ≠ i.1 := fun h => hj (Fin.ext h)
    by_cases hlt : j.1 < i.1
    · have hlt' : j.1 < i.1 + 1 := by omega
      simp [hlt, hlt']
    · have hnot' : ¬(j.1 < i.1 + 1) := by omega
      simp [hlt, hnot']
lemma concatAt_snoc {α : Type*} {m : ℕ} (p x : Fin (m + 2) → α) (j : Fin (m + 1)) :
    concatAt p x j.castSucc.succ =
      Fin.snoc (concatAt (Fin.init p) (Fin.init x) j.succ) (x (Fin.last (m + 1))) := by
  funext t
  refine Fin.lastCases ?_ (fun s => ?_) t
  · simp only [snoc_last, concatAt, Fin.val_last, Fin.val_succ, Fin.val_castSucc]
    have hnot : ¬(m + 1 < j.1 + 1) := by omega
    simp [hnot]
  · simp only [snoc_castSucc, concatAt, Fin.init, Fin.val_castSucc, Fin.val_succ]
noncomputable def rankVec {F : Type*} [Field F] {m n : ℕ}
    (T : Tensor (m + 1) n F) (p x : Fin (m + 1) → Fin n → F) : Fin (m + 1) → ℕ :=
  fun i => (matSlice T (concatAt p x i.succ) i).rank
lemma rankVec_zero {F : Type*} [Field F] {n : ℕ}
    (T : Tensor 1 n F) (p x : Fin 1 → Fin n → F) :
    rankVec T p x 0 = (matSlice T p 0).rank := by
  simp only [rankVec]
  have h : concatAt p x (0 : Fin 1).succ = p := concatAt_last p x
  rw [h]
lemma rankVec_last {F : Type*} [Field F] {m n : ℕ}
    (T : Tensor (m + 2) n F) (p x : Fin (m + 2) → Fin n → F) :
    rankVec T p x (Fin.last (m + 1)) = (matSlice T p (Fin.last (m + 1))).rank := by
  simp only [rankVec]
  have h : concatAt p x (Fin.last (m + 1)).succ = p := concatAt_last p x
  rw [h]
lemma rankVec_init {F : Type*} [Field F] {m n : ℕ}
    (T : Tensor (m + 2) n F) (p x : Fin (m + 2) → Fin n → F) :
    Fin.init (rankVec T p x) =
      rankVec (sliceLast T (x (Fin.last (m + 1)))) (Fin.init p) (Fin.init x) := by
  funext j
  simp only [Fin.init, rankVec]
  rw [concatAt_snoc, matSlice_sliceLast]
open scoped Classical in
noncomputable def stepW {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (T : Tensor (m + 1) n F) (p x : Fin (m + 1) → Fin n → F) (i : Fin (m + 1)) : ℝ :=
  if matSlice T (concatAt p x i.succ) i *ᵥ (x i) = 0 then
    ((univ.filter (fun y : Fin n → F =>
      matSlice T (concatAt p x i.succ) i *ᵥ y = 0)).card : ℝ)⁻¹
  else 0
lemma stepW_nonneg {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (T : Tensor (m + 1) n F) (p x : Fin (m + 1) → Fin n → F) (i : Fin (m + 1)) :
    0 ≤ stepW T p x i := by
  unfold stepW; split_ifs <;> positivity
lemma sum_stepW_update {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (T : Tensor (m + 1) n F) (p x : Fin (m + 1) → Fin n → F) (i : Fin (m + 1)) :
    ∑ y : Fin n → F, stepW T p (update x i y) i = 1 := by
  classical
  have hind : ∀ y : Fin n → F,
      matSlice T (concatAt p (update x i y) i.succ) i =
      matSlice T (concatAt p x i.succ) i := by
    intro y
    have hEq : concatAt p (update x i y) i.succ = concatAt p x i.succ := by
      funext j
      simp only [concatAt, Fin.val_succ]
      split_ifs with hlt
      · rfl
      · have hne : j ≠ i := fun h => hlt (by subst h; omega)
        exact Function.update_of_ne hne y x
    rw [hEq]
  let K := univ.filter (fun y : Fin n → F => matSlice T (concatAt p x i.succ) i *ᵥ y = 0)
  have hKpos : (0 : ℝ) < (K.card : ℝ) := by
    have h0 : (0 : Fin n → F) ∈ K := mem_filter.mpr ⟨mem_univ _, Matrix.mulVec_zero _⟩
    exact_mod_cast Finset.card_pos.mpr ⟨0, h0⟩
  calc ∑ y : Fin n → F, stepW T p (update x i y) i
      = ∑ y : Fin n → F, if y ∈ K then (K.card : ℝ)⁻¹ else 0 := by
        refine sum_congr rfl fun y _ => ?_
        simp only [stepW, hind y, Function.update_self, K, mem_filter, mem_univ,
          true_and]
    _ = ∑ _y ∈ K, (K.card : ℝ)⁻¹ := by rw [← sum_filter]; simp [K]
    _ = 1 := by simp [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hKpos.ne']
open scoped Classical in
noncomputable def truncW {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (T : Tensor (m + 1) n F) (p : Fin (m + 1) → Fin n → F)
    (k : Fin (m + 2)) (x : Fin (m + 1) → Fin n → F) : ℝ :=
  ∏ i : Fin (m + 1), if k.1 ≤ i.1 then stepW T p x i else if x i = 0 then 1 else 0
noncomputable def walkW {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (T : Tensor (m + 1) n F) (p x : Fin (m + 1) → Fin n → F) : ℝ :=
  ∏ i : Fin (m + 1), stepW T p x i
lemma walkW_nonneg {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (T : Tensor (m + 1) n F) (p x : Fin (m + 1) → Fin n → F) :
    0 ≤ walkW T p x :=
  Finset.prod_nonneg fun i _ => stepW_nonneg T p x i
lemma truncW_zero {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (T : Tensor (m + 1) n F) (p x : Fin (m + 1) → Fin n → F) :
    truncW T p 0 x = walkW T p x := by
  simp [truncW, walkW]
open scoped Classical in
lemma truncW_last {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (T : Tensor (m + 1) n F) (p x : Fin (m + 1) → Fin n → F) :
    truncW T p (Fin.last (m + 1)) x = if x = 0 then 1 else 0 := by
  unfold truncW
  have hle : ∀ i : Fin (m + 1), ¬((Fin.last (m + 1)).1 ≤ i.1) := fun i => by
    simp only [Fin.val_last]; omega
  conv_lhs =>
    arg 2; ext i; rw [if_neg (hle i)]
  split_ifs with hx
  · subst hx; simp
  · have hex : ∃ i : Fin (m + 1), x i ≠ 0 := by
      by_contra hall; push Not at hall; exact hx (funext hall)
    obtain ⟨i0, hi0⟩ := hex
    exact Finset.prod_eq_zero (mem_univ i0) (if_neg hi0)
open scoped Classical in
lemma walkW_succ_eq {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (T : Tensor (m + 2) n F) (p x : Fin (m + 2) → Fin n → F) :
    walkW T p x =
      (if matSlice T p (Fin.last (m + 1)) *ᵥ (x (Fin.last (m + 1))) = 0 then
        ((univ.filter (fun y : Fin n → F =>
          matSlice T p (Fin.last (m + 1)) *ᵥ y = 0)).card : ℝ)⁻¹
      else 0) *
      walkW (sliceLast T (x (Fin.last (m + 1)))) (Fin.init p) (Fin.init x) := by
  unfold walkW
  rw [Fin.prod_univ_castSucc, mul_comm]
  congr 1
  · simp only [stepW]
    have hlast : concatAt p x (Fin.last (m + 1)).succ = p := concatAt_last p x
    rw [hlast]
  · refine prod_congr rfl fun j _ => ?_
    simp only [stepW, Fin.init]
    rw [concatAt_snoc, matSlice_sliceLast]
    refine if_congr Iff.rfl ?_ rfl
    congr 2
lemma sum_truncW_step {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (T : Tensor (m + 1) n F) (p : Fin (m + 1) → Fin n → F) (i : Fin (m + 1))
    (g : (Fin (m + 1) → Fin n → F) → ℝ)
    (hg : ∀ x y, g (update x i y) = g x) :
    ∑ x : Fin (m + 1) → Fin n → F, truncW T p i.castSucc x * g x =
    ∑ x : Fin (m + 1) → Fin n → F, truncW T p i.succ x * g x := by
  classical
  let e : {x : Fin (m + 1) → Fin n → F // x i = 0} × (Fin n → F) ≃
      (Fin (m + 1) → Fin n → F) :=
    { toFun := fun ⟨x, y⟩ => update x.1 i y
      invFun := fun z => (⟨update z i 0, by simp⟩, z i)
      left_inv := fun ⟨⟨x, hx⟩, y⟩ => by
        apply Prod.ext
        · apply Subtype.ext; funext j
          by_cases hj : j = i
          · subst hj; simp [hx]
          · simp [Function.update_of_ne hj]
        · simp
      right_inv := fun z => by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj] }
  have hfactor : ∀ (x : Fin (m + 1) → Fin n → F) (y : Fin n → F), x i = 0 →
      truncW T p i.castSucc (update x i y) =
      stepW T p (update x i y) i * truncW T p i.succ x := by
    intro x y hx0
    unfold truncW
    rw [← Finset.mul_prod_erase univ _ (mem_univ i),
      ← Finset.mul_prod_erase univ _ (mem_univ i)]
    have hleft : (if (i.castSucc : Fin (m + 2)).1 ≤ i.1 then stepW T p (update x i y) i
        else if update x i y i = 0 then 1 else 0) = stepW T p (update x i y) i := by
      simp
    have hright : (if (i.succ : Fin (m + 2)).1 ≤ i.1 then stepW T p x i
        else if x i = 0 then 1 else 0) = 1 := by
      have hnot : ¬(i.1 + 1 ≤ i.1) := by omega
      simp [hnot, hx0]
    rw [hleft, hright, one_mul]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    have hne : j ≠ i := ne_of_mem_erase hj
    have hne_val : j.1 ≠ i.1 := fun h => hne (Fin.ext h)
    by_cases hlt : i.1 ≤ j.1
    · have hgt : i.1 + 1 ≤ j.1 := by omega
      simp only [Fin.val_castSucc, Fin.val_succ, if_pos hlt, if_pos hgt]
      have hconcat : concatAt p (update x i y) j.succ = concatAt p x j.succ := by
        funext t
        simp only [concatAt, Fin.val_succ]
        split_ifs with ht
        · rfl
        · have hti : t ≠ i := fun h => ht (by subst h; omega)
          exact Function.update_of_ne hti y x
      simp only [stepW, hconcat, Function.update_of_ne hne]
    · have hnot2 : ¬(i.1 + 1 ≤ j.1) := by omega
      simp only [Fin.val_castSucc, Fin.val_succ, if_neg hlt, if_neg hnot2,
        Function.update_of_ne hne]
  have hLHS : ∑ x : Fin (m + 1) → Fin n → F, truncW T p i.castSucc x * g x =
      ∑ x : {x : Fin (m + 1) → Fin n → F // x i = 0}, truncW T p i.succ x.1 * g x.1 := by
    rw [← sum_equiv e (fun q => truncW T p i.castSucc (e q) * g (e q))
      (fun z => truncW T p i.castSucc z * g z) (fun _ => rfl)]
    rw [sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    calc ∑ y : Fin n → F, truncW T p i.castSucc (update x.1 i y) * g (update x.1 i y)
        = ∑ y : Fin n → F, stepW T p (update x.1 i y) i * (truncW T p i.succ x.1 * g x.1) := by
          refine sum_congr rfl fun y _ => ?_
          rw [hfactor x.1 y x.2, hg x.1 y, mul_assoc]
      _ = (∑ y : Fin n → F, stepW T p (update x.1 i y) i) * (truncW T p i.succ x.1 * g x.1) := by
          rw [sum_mul]
      _ = truncW T p i.succ x.1 * g x.1 := by rw [sum_stepW_update, one_mul]
  have hRHS : ∑ x : Fin (m + 1) → Fin n → F, truncW T p i.succ x * g x =
      ∑ x : {x : Fin (m + 1) → Fin n → F // x i = 0}, truncW T p i.succ x.1 * g x.1 := by
    rw [← sum_equiv e (fun q => truncW T p i.succ (e q) * g (e q))
      (fun z => truncW T p i.succ z * g z) (fun _ => rfl)]
    rw [sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_eq_single (0 : Fin n → F)]
    · dsimp only [e, coe_fn_mk]
      have h0 : update x.1 i 0 = x.1 := by
        funext j; by_cases hj : j = i
        · subst hj; simp [x.2]
        · simp [Function.update_of_ne hj]
      rw [h0]
    · intro y _ hy
      dsimp only [e, coe_fn_mk]
      have hzero : truncW T p i.succ (update x.1 i y) = 0 := by
        unfold truncW
        refine Finset.prod_eq_zero (mem_univ i) ?_
        simp [hy]
      rw [hzero, zero_mul]
    · intro h; exact (h (mem_univ _)).elim
  rw [hLHS, hRHS]
lemma sum_walkW_eq_one {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (T : Tensor (m + 1) n F) (p : Fin (m + 1) → Fin n → F) :
    ∑ x : Fin (m + 1) → Fin n → F, walkW T p x = 1 := by
  classical
  have hind : ∀ k : ℕ, (hk : k ≤ m + 1) →
      ∑ x : Fin (m + 1) → Fin n → F, truncW T p ⟨k, Nat.lt_succ_of_le hk⟩ x =
      ∑ x : Fin (m + 1) → Fin n → F, walkW T p x := by
    intro k hk
    induction k with
    | zero => simp [truncW_zero]
    | succ k ih =>
      have hk' : k ≤ m + 1 := by omega
      have hstep := sum_truncW_step T p ⟨k, hk⟩ (fun _ => (1 : ℝ)) (fun _ _ => rfl)
      simp only [mul_one] at hstep
      rw [← ih hk']
      exact hstep.symm
  have hlast := hind (m + 1) le_rfl
  rw [← hlast]
  have h1 : (⟨m + 1, Nat.lt_succ_of_le le_rfl⟩ : Fin (m + 2)) = Fin.last (m + 1) := rfl
  rw [h1]
  simp_rw [truncW_last]
  simp
lemma sum_walkW_concatAt {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (T : Tensor (m + 1) n F) (p : Fin (m + 1) → Fin n → F) (k : Fin (m + 2))
    (f : (Fin (m + 1) → Fin n → F) → ℝ) :
    ∑ x : Fin (m + 1) → Fin n → F, walkW T p x * f (concatAt p x k) =
    ∑ x : Fin (m + 1) → Fin n → F, truncW T p k x * f (concatAt p x k) := by
  rcases k with ⟨k, hk⟩
  have hind : ∀ t : ℕ, (ht : t ≤ k) →
      ∑ x : Fin (m + 1) → Fin n → F, walkW T p x * f (concatAt p x ⟨k, hk⟩) =
      ∑ x : Fin (m + 1) → Fin n → F, truncW T p ⟨t, by omega⟩ x * f (concatAt p x ⟨k, hk⟩) := by
    intro t ht
    induction t with
    | zero => simp [truncW_zero]
    | succ t ih =>
      rw [ih (by omega)]
      have hlt : t < m + 1 := by omega
      refine sum_truncW_step T p ⟨t, hlt⟩ (fun x => f (concatAt p x ⟨k, hk⟩)) ?_
      intro x y
      congr 1
      funext j
      simp only [concatAt]
      split_ifs with hj
      · rfl
      · have hne : j ≠ ⟨t, hlt⟩ := by
          intro h; rw [h] at hj; dsimp at hj; omega
        exact Function.update_of_ne hne y x
  exact hind k le_rfl
open scoped Classical in
lemma claim_6_3 {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (T : Tensor (m + 1) n F) (k : Fin (m + 2)) (z : Fin (m + 1) → Fin n → F) :
    ∑ p ∈ zeroSet T, ∑ x : Fin (m + 1) → Fin n → F,
      ((zeroSet T).card : ℝ)⁻¹ * walkW T p x * (if concatAt p x k = z then 1 else 0) =
    if z ∈ zeroSet T then ((zeroSet T).card : ℝ)⁻¹ else 0 := by
  have htrunc : ∀ p, ∑ x : Fin (m + 1) → Fin n → F,
        ((zeroSet T).card : ℝ)⁻¹ * walkW T p x * (if concatAt p x k = z then 1 else 0) =
      ∑ x : Fin (m + 1) → Fin n → F,
        ((zeroSet T).card : ℝ)⁻¹ * truncW T p k x * (if concatAt p x k = z then 1 else 0) := by
    intro p
    simp_rw [mul_assoc, ← mul_sum]
    congr 1
    exact sum_walkW_concatAt T p k (fun w => if w = z then 1 else 0)
  simp_rw [htrunc]
  suffices hdown : ∀ d : ℕ, (hd : d ≤ m + 1) → ∀ z : Fin (m + 1) → Fin n → F,
      ∑ p ∈ zeroSet T, ∑ x : Fin (m + 1) → Fin n → F,
        ((zeroSet T).card : ℝ)⁻¹ * truncW T p ⟨m + 1 - d, by omega⟩ x *
          (if concatAt p x ⟨m + 1 - d, by omega⟩ = z then 1 else 0) =
      if z ∈ zeroSet T then ((zeroSet T).card : ℝ)⁻¹ else 0 by
    have h := hdown (m + 1 - k.1) (by omega) z
    have hk_eq : (⟨m + 1 - (m + 1 - k.1), by omega⟩ : Fin (m + 2)) = k := by
      apply Fin.ext; dsimp; omega
    simpa [hk_eq] using h
  intro d hd
  induction d with
  | zero =>
    intro z
    have hlast : (⟨m + 1 - 0, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := by
      apply Fin.ext; simp
    simp_rw [hlast, truncW_last, concatAt_last]
    have hinner : ∀ p, ∑ x : Fin (m + 1) → Fin n → F,
        ((zeroSet T).card : ℝ)⁻¹ * (if x = 0 then 1 else 0) * (if p = z then 1 else 0) =
        if p = z then ((zeroSet T).card : ℝ)⁻¹ else 0 := by
      intro p
      rw [sum_eq_single (0 : Fin (m + 1) → Fin n → F)]
      · simp only [if_true, mul_one]
        split_ifs <;> simp
      · intro x _ hx; simp [hx]
      · intro h; exact (h (mem_univ _)).elim
    simp_rw [hinner]
    by_cases hz : z ∈ zeroSet T
    · rw [if_pos hz, sum_eq_single z]
      · simp
      · intro p _ hp; simp [hp]
      · intro h; exact (h hz).elim
    · rw [if_neg hz]
      refine sum_eq_zero fun p hp => ?_
      have hne : p ≠ z := fun h => hz (h ▸ hp)
      simp [hne]
  | succ d ih =>
    intro z
    let i : Fin (m + 1) := ⟨m - d, by omega⟩
    have hcast : (⟨m + 1 - (d + 1), by omega⟩ : Fin (m + 2)) = i.castSucc := by
      apply Fin.ext; dsimp [i]; omega
    have hsucc : (⟨m + 1 - d, by omega⟩ : Fin (m + 2)) = i.succ := by
      apply Fin.ext; dsimp [i]; omega
    simp_rw [hcast]
    let Kz := univ.filter (fun w : Fin n → F => matSlice T z i *ᵥ w = 0)
    have hKz_pos : (0 : ℝ) < (Kz.card : ℝ) := by
      have h0 : (0 : Fin n → F) ∈ Kz := mem_filter.mpr ⟨mem_univ _, Matrix.mulVec_zero _⟩
      exact_mod_cast Finset.card_pos.mpr ⟨0, h0⟩
    let c_z : ℝ := if z ∈ zeroSet T then (Kz.card : ℝ)⁻¹ else 0
    have hterm : ∀ p x,
        truncW T p i.castSucc x * (if concatAt p x i.castSucc = z then 1 else 0) =
        c_z * (if x i = z i then
          truncW T p i.succ (update x i 0) *
            ∑ w : Fin n → F, (if concatAt p (update x i 0) i.succ = update z i w then 1 else 0)
        else 0) := by
      intro p x
      by_cases hEq : concatAt p x i.castSucc = z
      · have hxi : x i = z i := by
          have := congrFun hEq i
          simpa [concatAt] using this
        have hstep_z : stepW T p x i = c_z := by
          have hmat : matSlice T (concatAt p x i.succ) i = matSlice T z i := by
            rw [← hEq, concatAt_castSucc_eq_update, matSlice_indep]
          have hmul : matSlice T z i *ᵥ (z i) = evalT T z := by
            rw [matSlice_mulVec, Function.update_eq_self]
          simp only [stepW, hmat, hxi, hmul, c_z, Kz, zeroSet, mem_filter,
            mem_univ, true_and]
        have hprod_eq : truncW T p i.castSucc x =
            stepW T p x i * truncW T p i.succ (update x i 0) := by
          unfold truncW
          rw [← Finset.mul_prod_erase univ _ (mem_univ i),
            ← Finset.mul_prod_erase univ _ (mem_univ i)]
          have h1 : (if (i.castSucc : Fin (m + 2)).1 ≤ i.1 then stepW T p x i
              else if x i = 0 then 1 else 0) = stepW T p x i := by simp
          have h2 : (if (i.succ : Fin (m + 2)).1 ≤ i.1 then stepW T p (update x i 0) i
              else if update x i 0 i = 0 then 1 else 0) = 1 := by
            have hnot : ¬(i.1 + 1 ≤ i.1) := by omega
            simp [hnot]
          rw [h1, h2, one_mul]
          congr 1
          refine prod_congr rfl fun j hj => ?_
          have hne : j ≠ i := ne_of_mem_erase hj
          have hne_val : j.1 ≠ i.1 := fun h => hne (Fin.ext h)
          by_cases hle : i.1 ≤ j.1
          · have hgt : i.1 + 1 ≤ j.1 := by omega
            simp only [Fin.val_castSucc, Fin.val_succ, if_pos hle, if_pos hgt]
            have hcc : concatAt p (update x i 0) j.succ = concatAt p x j.succ := by
              funext t
              simp only [concatAt, Fin.val_succ]
              split_ifs with ht
              · rfl
              · have hti : t ≠ i := fun h => ht (by subst h; omega)
                exact Function.update_of_ne hti 0 x
            simp only [stepW, hcc, Function.update_of_ne hne]
          · have hnot2 : ¬(i.1 + 1 ≤ j.1) := by omega
            simp only [Fin.val_castSucc, Fin.val_succ, if_neg hle, if_neg hnot2,
              Function.update_of_ne hne]
        have hsum_w : (∑ w : Fin n → F,
            if concatAt p (update x i 0) i.succ = update z i w then (1 : ℝ) else 0) = 1 := by
          have hpi : concatAt p (update x i 0) i.succ = update z i (p i) := by
            funext j
            by_cases hj : j = i
            · subst hj; simp [concatAt]
            · simp only [Function.update_of_ne hj]
              rw [← hEq]
              simp only [concatAt, Fin.val_succ, Fin.val_castSucc]
              have hne : j.1 ≠ i.1 := fun h => hj (Fin.ext h)
              by_cases hlt : j.1 < i.1
              · have hlt' : j.1 < i.1 + 1 := by omega
                simp [hlt, hlt']
              · have hnot' : ¬(j.1 < i.1 + 1) := by omega
                simp [hlt, hnot', Function.update_of_ne hj]
          rw [hpi, sum_eq_single (p i)]
          · simp
          · intro w _ hw
            have hne : update z i (p i) ≠ update z i w := fun h =>
              hw.symm (by have := congrFun h i; simpa using this)
            simp [hne]
          · intro h; exact (h (mem_univ _)).elim
        rw [if_pos hEq, mul_one, hprod_eq, hstep_z, if_pos hxi, hsum_w, mul_one]
      · rw [if_neg hEq, mul_zero]
        by_cases hxi : x i = z i
        · rw [if_pos hxi]
          have hsum0 : (∑ w : Fin n → F,
              if concatAt p (update x i 0) i.succ = update z i w then (1 : ℝ) else 0) = 0 := by
            refine sum_eq_zero fun w _ => ?_
            split_ifs with hmatch
            · exfalso; apply hEq
              funext j
              by_cases hj : j = i
              · subst hj; simp [concatAt, hxi]
              · have hm := congrFun hmatch j
                simp only [Function.update_of_ne hj, concatAt, Fin.val_succ, Fin.val_castSucc] at hm ⊢
                have hne : j.1 ≠ i.1 := fun h => hj (Fin.ext h)
                by_cases hlt : j.1 < i.1
                · have hlt' : j.1 < i.1 + 1 := by omega
                  simpa [hlt, hlt'] using hm
                · have hnot' : ¬(j.1 < i.1 + 1) := by omega
                  simpa [hlt, hnot', Function.update_of_ne hj] using hm
            · rfl
          rw [hsum0, mul_zero, mul_zero]
        · rw [if_neg hxi, mul_zero]
    have hinner : ∀ p, ∑ x : Fin (m + 1) → Fin n → F,
        ((zeroSet T).card : ℝ)⁻¹ * truncW T p i.castSucc x * (if concatAt p x i.castSucc = z then 1 else 0) =
        c_z * ∑ w : Fin n → F, ∑ x' : Fin (m + 1) → Fin n → F,
          ((zeroSet T).card : ℝ)⁻¹ * truncW T p i.succ x' *
            (if concatAt p x' i.succ = update z i w then 1 else 0) := by
      intro p
      have hassoc : ∑ x : Fin (m + 1) → Fin n → F,
          ((zeroSet T).card : ℝ)⁻¹ * truncW T p i.castSucc x * (if concatAt p x i.castSucc = z then 1 else 0) =
          ∑ x : Fin (m + 1) → Fin n → F,
            ((zeroSet T).card : ℝ)⁻¹ * (truncW T p i.castSucc x * (if concatAt p x i.castSucc = z then 1 else 0)) :=
        sum_congr rfl fun x _ => mul_assoc _ _ _
      rw [hassoc]
      simp_rw [hterm p]
      let f_w : (Fin (m + 1) → Fin n → F) → ℝ := fun x' =>
        ((zeroSet T).card : ℝ)⁻¹ * truncW T p i.succ x' *
          ∑ w : Fin n → F, (if concatAt p x' i.succ = update z i w then 1 else 0)
      have hreidx : ∑ x : Fin (m + 1) → Fin n → F,
          ((zeroSet T).card : ℝ)⁻¹ * (c_z * if x i = z i then
            truncW T p i.succ (update x i 0) *
              ∑ w : Fin n → F, (if concatAt p (update x i 0) i.succ = update z i w then 1 else 0)
            else 0) =
          c_z * ∑ x' : Fin (m + 1) → Fin n → F, f_w x' := by
        rw [mul_sum]
        have hstep1 : ∀ x,
            ((zeroSet T).card : ℝ)⁻¹ * (c_z * if x i = z i then
              truncW T p i.succ (update x i 0) *
                ∑ w : Fin n → F, (if concatAt p (update x i 0) i.succ = update z i w then 1 else 0)
              else 0) =
            if x i = z i then c_z * f_w (update x i 0) else 0 := by
          intro x
          by_cases hx : x i = z i
          · rw [if_pos hx, if_pos hx]; dsimp only [f_w]; ring
          · rw [if_neg hx, if_neg hx]; ring
        rw [sum_congr rfl fun x _ => hstep1 x]
        have hstep2 : ∀ x', c_z * f_w x' = if x' i = 0 then c_z * f_w x' else 0 := by
          intro x'
          split_ifs with hx'
          · rfl
          · have h0 : truncW T p i.succ x' = 0 := by
              unfold truncW
              refine Finset.prod_eq_zero (mem_univ i) ?_
              simp [hx']
            simp [f_w, h0]
        conv_rhs => arg 2; ext x'; rw [hstep2 x']
        let e : (Fin (m + 1) → Fin n → F) ≃ (Fin (m + 1) → Fin n → F) :=
          { toFun := fun x => update x i (x i - z i)
            invFun := fun x' => update x' i (x' i + z i)
            left_inv := fun x => by
              funext j; by_cases hj : j = i
              · subst hj; simp
              · simp [Function.update_of_ne hj]
            right_inv := fun x' => by
              funext j; by_cases hj : j = i
              · subst hj; simp
              · simp [Function.update_of_ne hj] }
        refine sum_equiv e _ _ fun x => ?_
        have hiff : e x i = 0 ↔ x i = z i := by
          simp [e, sub_eq_zero]
        by_cases hx : x i = z i
        · have hex : e x i = 0 := hiff.mpr hx
          have heq : e x = update x i 0 := by
            funext j; by_cases hj : j = i
            · subst hj; simp [e, hx]
            · simp [e, Function.update_of_ne hj]
          rw [if_pos hx, if_pos hex, heq]
        · have hex : e x i ≠ 0 := fun h => hx (hiff.mp h)
          rw [if_neg hx, if_neg hex]
      rw [hreidx]
      congr 1
      have hcomm : ∑ x' : Fin (m + 1) → Fin n → F, f_w x' =
          ∑ x' : Fin (m + 1) → Fin n → F, ∑ w : Fin n → F,
            ((zeroSet T).card : ℝ)⁻¹ * truncW T p i.succ x' *
              (if concatAt p x' i.succ = update z i w then 1 else 0) :=
        sum_congr rfl fun x' _ => mul_sum _ _ _
      rw [hcomm, sum_comm]
    simp_rw [hinner, ← mul_sum]
    rw [sum_comm]
    have hIH_sum : ∑ w : Fin n → F, ∑ p ∈ zeroSet T, ∑ x' : Fin (m + 1) → Fin n → F,
        ((zeroSet T).card : ℝ)⁻¹ * truncW T p i.succ x' *
          (if concatAt p x' i.succ = update z i w then 1 else 0) =
        ∑ w : Fin n → F, if update z i w ∈ zeroSet T then ((zeroSet T).card : ℝ)⁻¹ else 0 := by
      refine sum_congr rfl fun w _ => ?_
      have h := ih (by omega) (update z i w)
      simpa [hsucc] using h
    rw [hIH_sum]
    have hKz_sum : (∑ w : Fin n → F,
        if update z i w ∈ zeroSet T then ((zeroSet T).card : ℝ)⁻¹ else 0) =
        (Kz.card : ℝ) * ((zeroSet T).card : ℝ)⁻¹ := by
      have hiff : ∀ w : Fin n → F, update z i w ∈ zeroSet T ↔ w ∈ Kz := by
        intro w
        simp only [zeroSet, Kz, mem_filter, mem_univ, true_and, matSlice_mulVec]
      simp_rw [hiff]
      rw [← sum_filter]
      simp [Kz, sum_const, nsmul_eq_mul]
    rw [hKz_sum]
    dsimp only [c_z]
    split_ifs with hz
    · rw [← mul_assoc, inv_mul_cancel₀ hKz_pos.ne', one_mul]
    · simp
lemma normLR_eq_weighted_sum : ∀ {m : ℕ} (r : Fin (m + 1) → ℕ),
    normLR r = ∑ i : Fin (m + 1), 2 ^ (m - i.1) * r i
  | 0, r => by simp [normLR]
  | m + 1, r => by
    rw [normLR, normLR_eq_weighted_sum (Fin.init r), mul_sum]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    simp only [Fin.init, Fin.val_last, Nat.sub_self, pow_zero, one_mul]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have hsub : m + 1 - i.1 = (m - i.1) + 1 := by omega
    rw [Fin.val_castSucc, hsub, pow_succ']
    ring
lemma sum_two_pow_eq (m : ℕ) : ∑ i : Fin (m + 1), (2 : ℝ) ^ (m - i.1) = 2 ^ (m + 1) - 1 := by
  induction m with
  | zero => simp; norm_num
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Nat.sub_self, pow_zero, Fin.val_castSucc]
    have hterm : ∀ i : Fin (m + 1), (2 : ℝ) ^ (m + 1 - i.1) = 2 * (2 : ℝ) ^ (m - i.1) := by
      intro i
      have hsub : m + 1 - i.1 = (m - i.1) + 1 := by omega
      rw [hsub, pow_succ']
    simp_rw [hterm, ← mul_sum, ih]
    ring
lemma exists_good_p {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (T : Tensor (m + 1) n F) :
    ∃ p ∈ zeroSet T,
      ∑ x : Fin (m + 1) → Fin n → F, walkW T p x * ((normLR (rankVec T p x) : ℕ) : ℝ) ≤
        ((2 : ℝ) ^ (m + 1) - 1) * AR T := by
  classical
  have hcoord : ∀ i : Fin (m + 1),
      ∑ p ∈ zeroSet T, ((zeroSet T).card : ℝ)⁻¹ *
        ∑ x : Fin (m + 1) → Fin n → F, walkW T p x * ((rankVec T p x i : ℕ) : ℝ) ≤ AR T := by
    intro i
    have hrewrite :
        ∑ p ∈ zeroSet T, ((zeroSet T).card : ℝ)⁻¹ *
          ∑ x : Fin (m + 1) → Fin n → F, walkW T p x * ((rankVec T p x i : ℕ) : ℝ) =
        (∑ z ∈ zeroSet T, ((matSlice T z i).rank : ℝ)) / ((zeroSet T).card : ℝ) := by
      have h1 : ∀ p x, ((zeroSet T).card : ℝ)⁻¹ * (walkW T p x * ((rankVec T p x i : ℕ) : ℝ)) =
          ∑ z : Fin (m + 1) → Fin n → F,
            (((zeroSet T).card : ℝ)⁻¹ * walkW T p x * (if concatAt p x i.succ = z then 1 else 0)) *
              ((matSlice T z i).rank : ℝ) := by
        intro p x
        rw [sum_eq_single (concatAt p x i.succ)]
        · simp [rankVec]; ring
        · intro z _ hz; simp [Ne.symm hz]
        · intro h; exact (h (mem_univ _)).elim
      calc ∑ p ∈ zeroSet T, ((zeroSet T).card : ℝ)⁻¹ *
              ∑ x : Fin (m + 1) → Fin n → F, walkW T p x * ((rankVec T p x i : ℕ) : ℝ)
          = ∑ p ∈ zeroSet T, ∑ x : Fin (m + 1) → Fin n → F,
              ∑ z : Fin (m + 1) → Fin n → F,
                (((zeroSet T).card : ℝ)⁻¹ * walkW T p x * (if concatAt p x i.succ = z then 1 else 0)) *
                  ((matSlice T z i).rank : ℝ) := by
            refine sum_congr rfl fun p _ => ?_
            rw [mul_sum]
            exact sum_congr rfl fun x _ => h1 p x
        _ = ∑ z : Fin (m + 1) → Fin n → F,
              (∑ p ∈ zeroSet T, ∑ x : Fin (m + 1) → Fin n → F,
                ((zeroSet T).card : ℝ)⁻¹ * walkW T p x * (if concatAt p x i.succ = z then 1 else 0)) *
              ((matSlice T z i).rank : ℝ) := by
            rw [sum_comm]
            calc ∑ x : Fin (m + 1) → Fin n → F, ∑ p ∈ zeroSet T, ∑ z : Fin (m + 1) → Fin n → F,
                    (((zeroSet T).card : ℝ)⁻¹ * walkW T p x * (if concatAt p x i.succ = z then 1 else 0)) *
                      ((matSlice T z i).rank : ℝ)
                = ∑ x : Fin (m + 1) → Fin n → F, ∑ z : Fin (m + 1) → Fin n → F, ∑ p ∈ zeroSet T,
                    (((zeroSet T).card : ℝ)⁻¹ * walkW T p x * (if concatAt p x i.succ = z then 1 else 0)) *
                      ((matSlice T z i).rank : ℝ) :=
                  sum_congr rfl fun _ _ => sum_comm
              _ = ∑ z : Fin (m + 1) → Fin n → F, ∑ x : Fin (m + 1) → Fin n → F, ∑ p ∈ zeroSet T,
                    (((zeroSet T).card : ℝ)⁻¹ * walkW T p x * (if concatAt p x i.succ = z then 1 else 0)) *
                      ((matSlice T z i).rank : ℝ) := sum_comm
              _ = ∑ z : Fin (m + 1) → Fin n → F,
                    (∑ p ∈ zeroSet T, ∑ x : Fin (m + 1) → Fin n → F,
                      ((zeroSet T).card : ℝ)⁻¹ * walkW T p x * (if concatAt p x i.succ = z then 1 else 0)) *
                    ((matSlice T z i).rank : ℝ) := by
                  refine sum_congr rfl fun z _ => ?_
                  rw [sum_comm, sum_mul]
                  refine sum_congr rfl fun p _ => by rw [sum_mul]
        _ = ∑ z : Fin (m + 1) → Fin n → F,
              (if z ∈ zeroSet T then ((zeroSet T).card : ℝ)⁻¹ else 0) * ((matSlice T z i).rank : ℝ) := by
            refine sum_congr rfl fun z _ => by rw [claim_6_3]
        _ = (∑ z ∈ zeroSet T, ((matSlice T z i).rank : ℝ)) / ((zeroSet T).card : ℝ) := by
            have hite : ∀ z, (if z ∈ zeroSet T then ((zeroSet T).card : ℝ)⁻¹ else 0) *
                ((matSlice T z i).rank : ℝ) =
                if z ∈ zeroSet T then ((matSlice T z i).rank : ℝ) / ((zeroSet T).card : ℝ) else 0 := by
              intro z; split_ifs <;> ring
            simp_rw [hite, ← sum_filter, filter_mem_eq_inter, univ_inter,
              ← Finset.sum_div]
    rw [hrewrite]
    exact prop_6_4 T i
  have havg : ∑ p ∈ zeroSet T, ((zeroSet T).card : ℝ)⁻¹ *
      (∑ x : Fin (m + 1) → Fin n → F, walkW T p x * ((normLR (rankVec T p x) : ℕ) : ℝ)) ≤
      ((2 : ℝ) ^ (m + 1) - 1) * AR T := by
    have hsplit : ∑ p ∈ zeroSet T, ((zeroSet T).card : ℝ)⁻¹ *
        (∑ x : Fin (m + 1) → Fin n → F, walkW T p x * ((normLR (rankVec T p x) : ℕ) : ℝ)) =
        ∑ i : Fin (m + 1), (2 : ℝ) ^ (m - i.1) *
          (∑ p ∈ zeroSet T, ((zeroSet T).card : ℝ)⁻¹ *
            ∑ x : Fin (m + 1) → Fin n → F, walkW T p x * ((rankVec T p x i : ℕ) : ℝ)) := by
      have hnorm : ∀ p x, ((normLR (rankVec T p x) : ℕ) : ℝ) =
          ∑ i : Fin (m + 1), (2 : ℝ) ^ (m - i.1) * ((rankVec T p x i : ℕ) : ℝ) := by
        intro p x; rw [normLR_eq_weighted_sum]; push_cast; rfl
      simp_rw [hnorm, mul_sum]
      calc ∑ p ∈ zeroSet T, ∑ x : Fin (m + 1) → Fin n → F, ∑ i : Fin (m + 1),
              ((zeroSet T).card : ℝ)⁻¹ * (walkW T p x * ((2 : ℝ) ^ (m - i.1) * ((rankVec T p x i : ℕ) : ℝ)))
          = ∑ p ∈ zeroSet T, ∑ i : Fin (m + 1), ∑ x : Fin (m + 1) → Fin n → F,
              ((zeroSet T).card : ℝ)⁻¹ * (walkW T p x * ((2 : ℝ) ^ (m - i.1) * ((rankVec T p x i : ℕ) : ℝ))) :=
            sum_congr rfl fun _ _ => sum_comm
        _ = ∑ i : Fin (m + 1), ∑ p ∈ zeroSet T, ∑ x : Fin (m + 1) → Fin n → F,
              ((zeroSet T).card : ℝ)⁻¹ * (walkW T p x * ((2 : ℝ) ^ (m - i.1) * ((rankVec T p x i : ℕ) : ℝ))) :=
            sum_comm
        _ = ∑ i : Fin (m + 1), ∑ p ∈ zeroSet T, ∑ x : Fin (m + 1) → Fin n → F,
              (2 : ℝ) ^ (m - i.1) * (((zeroSet T).card : ℝ)⁻¹ * (walkW T p x * ((rankVec T p x i : ℕ) : ℝ))) := by
            refine sum_congr rfl fun i _ => sum_congr rfl fun p _ =>
              sum_congr rfl fun x _ => by ring
    rw [hsplit]
    calc ∑ i : Fin (m + 1), (2 : ℝ) ^ (m - i.1) *
            (∑ p ∈ zeroSet T, ((zeroSet T).card : ℝ)⁻¹ *
              ∑ x : Fin (m + 1) → Fin n → F, walkW T p x * ((rankVec T p x i : ℕ) : ℝ))
        ≤ ∑ i : Fin (m + 1), (2 : ℝ) ^ (m - i.1) * AR T :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcoord i) (by positivity)
      _ = (∑ i : Fin (m + 1), (2 : ℝ) ^ (m - i.1)) * AR T := by rw [← sum_mul]
      _ = ((2 : ℝ) ^ (m + 1) - 1) * AR T := by rw [sum_two_pow_eq]
  by_contra hall
  push Not at hall
  have hZpos : (0 : ℝ) < ((zeroSet T).card : ℝ) := by exact_mod_cast zeroSet_card_pos T
  have hstrict : ((2 : ℝ) ^ (m + 1) - 1) * AR T <
      ∑ p ∈ zeroSet T, ((zeroSet T).card : ℝ)⁻¹ *
        (∑ x : Fin (m + 1) → Fin n → F, walkW T p x * ((normLR (rankVec T p x) : ℕ) : ℝ)) := by
    have hlt := sum_lt_sum_of_nonempty ⟨0, zero_mem_zeroSet T⟩
      (fun p hp => mul_lt_mul_of_pos_left (hall p hp) (inv_pos.mpr hZpos))
    simpa [sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hZpos.ne'] using hlt
  linarith
open scoped Classical in
def probColexLe {F : Type*} [Field F] [Fintype F] :
    ∀ {m n : ℕ}, Tensor (m + 1) n F → (Fin (m + 1) → Fin n → F) → ℝ → (Fin (m + 1) → ℕ) → Prop
  | 0, _, T, p, _, r => (matSlice T p 0).rank ≤ r 0
  | m + 1, n, T, p, δ, r =>
      (matSlice T p (Fin.last (m + 1))).rank < r (Fin.last (m + 1)) ∨
      ((matSlice T p (Fin.last (m + 1))).rank = r (Fin.last (m + 1)) ∧
        δ * ((univ.filter (fun x : Fin n → F =>
          matSlice T p (Fin.last (m + 1)) *ᵥ x = 0)).card : ℝ) ≤
        ((univ.filter (fun x : Fin n → F =>
          matSlice T p (Fin.last (m + 1)) *ᵥ x = 0 ∧
          probColexLe (sliceLast T x) (Fin.init p) δ (Fin.init r))).card : ℝ))
open scoped Classical in
lemma probColexLe_mono {F : Type*} [Field F] [Fintype F] :
    ∀ {m n : ℕ} {T : Tensor (m + 1) n F} {p : Fin (m + 1) → Fin n → F} {δ : ℝ}
      {r₁ r₂ : Fin (m + 1) → ℕ},
      colexLe r₁ r₂ → probColexLe T p δ r₁ → probColexLe T p δ r₂
  | 0, _, _, _, _, _, _, hle, hp => le_trans hp hle
  | m + 1, _, T, p, δ, r₁, r₂, hle, hp => by
    rcases hle with hlt | ⟨heq, hinit⟩
    · rcases hp with h1 | ⟨h1, _⟩
      · exact Or.inl (lt_trans h1 hlt)
      · exact Or.inl (h1 ▸ hlt)
    · rcases hp with h1 | ⟨h1, hcnt⟩
      · exact Or.inl (heq ▸ h1)
      · right
        refine ⟨h1.trans heq, hcnt.trans ?_⟩
        refine Nat.cast_le.mpr (card_le_card fun x hx => ?_)
        simp only [mem_filter, mem_univ, true_and] at hx ⊢
        exact ⟨hx.1, probColexLe_mono hinit hx.2⟩
open scoped Classical in
lemma exists_probColexLe {F : Type*} [Field F] [Fintype F] :
    ∀ {m n : ℕ} (T : Tensor (m + 1) n F) (p : Fin (m + 1) → Fin n → F)
      (S : Set (Fin (m + 1) → ℕ)) {δ : ℝ}, 0 < δ →
      ((m + 1 : ℕ) : ℝ) * δ ≤
        (∑ x : Fin (m + 1) → Fin n → F, if rankVec T p x ∈ S then walkW T p x else 0) →
      ∃ r ∈ S, colexLe r (LR_over F T p) ∧ probColexLe T p δ r
  | 0, n, T, p, S, δ, hδ, hmass => by
    classical
    have hpos : (0 : ℝ) <
        ∑ x : Fin 1 → Fin n → F, if rankVec T p x ∈ S then walkW T p x else 0 := by
      have h1 : (0 : ℝ) < ((0 + 1 : ℕ) : ℝ) * δ := by simpa using hδ
      linarith
    have hex : ∃ x : Fin 1 → Fin n → F, rankVec T p x ∈ S := by
      by_contra hall; push Not at hall
      have h0 : ∑ x : Fin 1 → Fin n → F, (if rankVec T p x ∈ S then walkW T p x else 0) = 0 :=
        sum_eq_zero fun x _ => if_neg (hall x)
      linarith
    obtain ⟨x, hx⟩ := hex
    have hr_eq : rankVec T p x = LR_over F T p := by
      funext i; fin_cases i
      exact rankVec_zero T p x
    rw [hr_eq] at hx
    exact ⟨LR_over F T p, hx, colexLe_refl _, le_rfl⟩
  | m + 1, n, T, p, S, δ, hδ, hmass => by
    classical
    set A := matSlice T p (Fin.last (m + 1))
    set rlast := A.rank
    let K := univ.filter (fun a : Fin n → F => A *ᵥ a = 0)
    have hKpos : (0 : ℝ) < (K.card : ℝ) := by
      have h0 : (0 : Fin n → F) ∈ K := mem_filter.mpr ⟨mem_univ _, Matrix.mulVec_zero _⟩
      exact_mod_cast Finset.card_pos.mpr ⟨0, h0⟩
    let Sa : (Fin n → F) → Set (Fin (m + 1) → ℕ) :=
      fun _ => { r' | Fin.snoc r' rlast ∈ S }
    let P : (Fin n → F) → ℝ := fun a =>
      ∑ x' : Fin (m + 1) → Fin n → F,
        if rankVec (sliceLast T a) (Fin.init p) x' ∈ Sa a then
          walkW (sliceLast T a) (Fin.init p) x'
        else 0
    have hP_le_one : ∀ a, P a ≤ 1 := by
      intro a
      calc P a ≤ ∑ x' : Fin (m + 1) → Fin n → F, walkW (sliceLast T a) (Fin.init p) x' := by
            refine sum_le_sum fun x' _ => ?_
            split_ifs
            · exact le_rfl
            · exact walkW_nonneg _ _ _
        _ = 1 := sum_walkW_eq_one _ _
    have hmass_eq : (∑ x : Fin (m + 2) → Fin n → F, if rankVec T p x ∈ S then walkW T p x else 0) =
        (K.card : ℝ)⁻¹ * ∑ a ∈ K, P a := by
      let e : (Fin (m + 1) → Fin n → F) × (Fin n → F) ≃ (Fin (m + 2) → Fin n → F) :=
        { toFun := fun q => Fin.snoc q.1 q.2
          invFun := fun x => (Fin.init x, x (Fin.last (m + 1)))
          left_inv := fun ⟨x', a⟩ => by ext <;> simp [Fin.init_snoc, snoc_last]
          right_inv := fun x => Fin.snoc_init_self x }
      rw [← sum_equiv e
        (fun q => if rankVec T p (e q) ∈ S then walkW T p (e q) else 0)
        (fun x => if rankVec T p x ∈ S then walkW T p x else 0) (fun _ => rfl)]
      rw [sum_prod_type, sum_comm, mul_sum]
      have hterm : ∀ a : Fin n → F,
          ∑ x' : Fin (m + 1) → Fin n → F,
            (if rankVec T p (Fin.snoc x' a) ∈ S then walkW T p (Fin.snoc x' a) else 0) =
          if a ∈ K then (K.card : ℝ)⁻¹ * P a else 0 := by
        intro a
        by_cases ha : a ∈ K
        · rw [if_pos ha, mul_sum]
          have ha0 : A *ᵥ a = 0 := (mem_filter.mp ha).2
          refine sum_congr rfl fun x' _ => ?_
          have hrv : rankVec T p (Fin.snoc x' a) =
              Fin.snoc (rankVec (sliceLast T a) (Fin.init p) x') rlast := by
            rw [← Fin.snoc_init_self (rankVec T p (Fin.snoc x' a)), rankVec_init, rankVec_last]
            simp [Fin.init_snoc, snoc_last, rlast, A]
          rw [hrv, walkW_succ_eq]
          simp only [snoc_last, Fin.init_snoc, A, K] at ha0 ⊢
          rw [if_pos ha0]
          change (if rankVec (sliceLast T a) (Fin.init p) x' ∈ Sa a then _ else 0) = _
          split_ifs <;> simp
        · rw [if_neg ha]
          have ha0 : A *ᵥ a ≠ 0 := fun h => ha (mem_filter.mpr ⟨mem_univ _, h⟩)
          refine sum_eq_zero fun x' _ => ?_
          rw [walkW_succ_eq]
          simp only [snoc_last, A] at ha0 ⊢
          rw [if_neg ha0, zero_mul]
          split_ifs <;> rfl
      simp only [e, coe_fn_mk]
      simp_rw [hterm, ← sum_filter, filter_mem_eq_inter, univ_inter]
    let Good := K.filter (fun a => ((m + 1 : ℕ) : ℝ) * δ ≤ P a)
    have hGood_card : δ * (K.card : ℝ) ≤ (Good.card : ℝ) := by
      have hsplit : ∑ a ∈ K, P a = ∑ a ∈ Good, P a + ∑ a ∈ K \ Good, P a := by
        have := Finset.sum_sdiff (Finset.filter_subset (fun a => ((m + 1 : ℕ) : ℝ) * δ ≤ P a) K)
          (f := P)
        linarith
      have h1 : ∑ a ∈ Good, P a ≤ (Good.card : ℝ) := by
        calc ∑ a ∈ Good, P a ≤ ∑ _a ∈ Good, (1 : ℝ) := sum_le_sum fun a _ => hP_le_one a
          _ = (Good.card : ℝ) := by simp
      have h2 : ∑ a ∈ K \ Good, P a ≤ ((K.card : ℝ)) * (((m + 1 : ℕ) : ℝ) * δ) := by
        calc ∑ a ∈ K \ Good, P a
            ≤ ∑ _a ∈ K \ Good, ((m + 1 : ℕ) : ℝ) * δ := by
              refine sum_le_sum fun a ha => ?_
              have hnot : ¬(((m + 1 : ℕ) : ℝ) * δ ≤ P a) := by
                intro hge
                exact (Finset.mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha).1, hge⟩)
              linarith
          _ = ((K \ Good).card : ℝ) * (((m + 1 : ℕ) : ℝ) * δ) := by
              simp [sum_const, nsmul_eq_mul]
          _ ≤ (K.card : ℝ) * (((m + 1 : ℕ) : ℝ) * δ) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast card_le_card Finset.sdiff_subset
      have htot : ((m + 2 : ℕ) : ℝ) * δ * (K.card : ℝ) ≤ ∑ a ∈ K, P a := by
        rw [hmass_eq] at hmass
        have := mul_le_mul_of_nonneg_right hmass hKpos.le
        field_simp [hKpos.ne'] at this
        linarith
      have hcast : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      nlinarith
    have hGood_ne : Good.Nonempty := by
      have hpos : (0 : ℝ) < (Good.card : ℝ) := lt_of_lt_of_le (mul_pos hδ hKpos) hGood_card
      exact Finset.card_pos.mp (by exact_mod_cast hpos)
    have hIH : ∀ a : {a : Fin n → F // a ∈ Good},
        ∃ r' ∈ Sa a.1,
          colexLe r' (LR_over F (sliceLast T a.1) (Fin.init p)) ∧
          probColexLe (sliceLast T a.1) (Fin.init p) δ r' := fun a =>
      exists_probColexLe (sliceLast T a.1) (Fin.init p) (Sa a.1) hδ (mem_filter.mp a.2).2
    choose ra hra_mem hra_lr hra_prob using hIH
    let Rset : Finset (Fin (m + 1) → ℕ) := Good.attach.image ra
    have hRset_ne : Rset.Nonempty := hGood_ne.attach.image ra
    let r' : Fin (m + 1) → ℕ := colexMax Rset hRset_ne
    let r : Fin (m + 2) → ℕ := Fin.snoc r' rlast
    have hr'_mem : r' ∈ Rset := colexMax_mem Rset hRset_ne
    rcases Finset.mem_image.mp hr'_mem with ⟨a0, _, ha0_eq⟩
    refine ⟨r, ?_, ?_, ?_⟩
    ·
      have hmem := hra_mem a0
      rw [ha0_eq] at hmem
      exact hmem
    ·
      dsimp only [r]
      rw [colexLe, snoc_last, Fin.init_snoc, LR_over_last]
      right
      refine ⟨rfl, ?_⟩
      rw [← ha0_eq]
      have ha0_ker : A *ᵥ a0.1 = 0 := (mem_filter.mp (mem_filter.mp a0.2).1).2
      have hstep : colexLe (LR_over F (sliceLast T a0.1) (Fin.init p)) (Fin.init (LR_over F T p)) := by
        have hrefl := colexLe_refl (LR_over F T p)
        rw [LR_over_succ_le_iff] at hrefl
        rcases hrefl with hlt | ⟨_, hall⟩
        · rw [LR_over_last] at hlt; exact (lt_irrefl _ hlt).elim
        · exact hall a0.1 ha0_ker
      exact colexLe_trans (hra_lr a0) hstep
    ·
      right
      refine ⟨by simp [r, rlast, A], hGood_card.trans ?_⟩
      exact_mod_cast card_le_card fun a ha => by
        have haK : A *ᵥ a = 0 := (mem_filter.mp (mem_filter.mp ha).1).2
        simp only [mem_filter, mem_univ, true_and]
        refine ⟨haK, ?_⟩
        rw [show Fin.init r = r' by simp [r]]
        have hle : colexLe (ra ⟨a, ha⟩) r' :=
          le_colexMax Rset hRset_ne (mem_image_of_mem ra (mem_attach _ _))
        exact probColexLe_mono hle (hra_prob ⟨a, ha⟩)
open scoped Classical in
lemma lemma_6_10 {F L : Type*} [Field F] [Fintype F] [Field L] [Infinite L] (φ : F →+* L) :
    ∀ {m n : ℕ} (T : Tensor (m + 1) n F) (p : Fin (m + 1) → Fin n → F)
      {δ : ℝ} (r : Fin (m + 1) → ℕ),
      probColexLe T p δ r →
      (∏ i : Fin (m + 1), ((r i + 1 : ℕ) : ℝ)) < δ * (Fintype.card F : ℝ) →
      colexLe (LR_over L (mapT φ T) (fun i a => φ (p i a))) r
  | 0, _, T, p, _, r, hprob, _ => by
    change (matSlice (mapT φ T) (fun i a => φ (p i a)) 0).rank ≤ r 0
    rw [matSlice_mapT, rank_map_eq]
    exact hprob
  | m + 1, n, T, p, δ, r, hprob, hF => by
    rw [LR_over_succ_le_iff, matSlice_mapT, rank_map_eq]
    rcases hprob with hlt | ⟨heq, hcnt⟩
    · exact Or.inl hlt
    · right
      refine ⟨heq, fun x hx => ?_⟩
      have hprod_init : (∏ i : Fin (m + 1), ((Fin.init r i + 1 : ℕ) : ℝ)) <
          δ * (Fintype.card F : ℝ) := by
        have h1 : (∏ i : Fin (m + 1), ((Fin.init r i + 1 : ℕ) : ℝ)) ≤
            ∏ i : Fin (m + 2), ((r i + 1 : ℕ) : ℝ) := by
          conv_rhs => rw [Fin.prod_univ_castSucc]
          have hlast_ge : (1 : ℝ) ≤ ((r (Fin.last (m + 1)) + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
          have hpos : (0 : ℝ) ≤ ∏ i : Fin (m + 1), ((r i.castSucc + 1 : ℕ) : ℝ) :=
            Finset.prod_nonneg fun _ _ => by positivity
          simp only [Fin.init]
          exact le_mul_of_one_le_right hpos hlast_ge
        exact lt_of_le_of_lt h1 hF
      set A := matSlice T p (Fin.last (m + 1))
      have hsub : univ.filter (fun a : Fin n → F =>
            A *ᵥ a = 0 ∧ probColexLe (sliceLast T a) (Fin.init p) δ (Fin.init r)) ⊆
          univ.filter (fun a : Fin n → F =>
            A *ᵥ a = 0 ∧ colexLe (LR_over L (mapT φ (sliceLast T a))
              (fun i b => φ (Fin.init p i b))) (Fin.init r)) := by
        intro a ha
        simp only [mem_filter, mem_univ, true_and] at ha ⊢
        exact ⟨ha.1, lemma_6_10 φ (sliceLast T a) (Fin.init p) (Fin.init r) ha.2 hprod_init⟩
      have hcard_ge : δ * ((univ.filter (fun a : Fin n → F => A *ᵥ a = 0)).card : ℝ) ≤
          ((univ.filter (fun a : Fin n → F =>
            A *ᵥ a = 0 ∧ colexLe (LR_over L (mapT φ (sliceLast T a))
              (fun i b => φ (Fin.init p i b))) (Fin.init r))).card : ℝ) :=
        hcnt.trans (by exact_mod_cast card_le_card hsub)
      have hKpos : (0 : ℝ) < ((univ.filter (fun a : Fin n → F => A *ᵥ a = 0)).card : ℝ) := by
        have h0 : (0 : Fin n → F) ∈ univ.filter (fun a : Fin n → F => A *ᵥ a = 0) :=
          mem_filter.mpr ⟨mem_univ _, Matrix.mulVec_zero _⟩
        exact_mod_cast Finset.card_pos.mpr ⟨0, h0⟩
      have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
      have hcor_real :
          ((∏ i : Fin (m + 1), (Fin.init r i + 1) : ℕ) : ℝ) *
            ((univ.filter (fun a : Fin n → F => A *ᵥ a = 0)).card : ℝ) <
          ((univ.filter (fun a : Fin n → F =>
            A *ᵥ a = 0 ∧ colexLe (LR_over L (mapT φ (sliceLast T a))
              (fun i b => φ (Fin.init p i b))) (Fin.init r))).card : ℝ) *
            (Fintype.card F : ℝ) := by
        have hcast : ((∏ i : Fin (m + 1), (Fin.init r i + 1) : ℕ) : ℝ) =
            ∏ i : Fin (m + 1), ((Fin.init r i + 1 : ℕ) : ℝ) := by push_cast; rfl
        rw [hcast]
        calc (∏ i : Fin (m + 1), ((Fin.init r i + 1 : ℕ) : ℝ)) *
                ((univ.filter (fun a : Fin n → F => A *ᵥ a = 0)).card : ℝ)
            < (δ * (Fintype.card F : ℝ)) *
                ((univ.filter (fun a : Fin n → F => A *ᵥ a = 0)).card : ℝ) :=
              mul_lt_mul_of_pos_right hprod_init hKpos
          _ = (δ * ((univ.filter (fun a : Fin n → F => A *ᵥ a = 0)).card : ℝ)) *
                (Fintype.card F : ℝ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hcard_ge hqpos.le
      have hcor_nat :
          (univ.filter (fun a : Fin n → F =>
            A *ᵥ a = 0 ∧ colexLe (LR_over L (mapT φ (sliceLast T a))
              (fun i b => φ (Fin.init p i b))) (Fin.init r))).card * Fintype.card F >
          (∏ i : Fin (m + 1), (Fin.init r i + 1)) *
            (univ.filter (fun a : Fin n → F => A *ᵥ a = 0)).card := by
        exact_mod_cast hcor_real
      exact cor_5_13 φ T A (Fin.init p) (Fin.init r) hcor_nat x hx
lemma coord_le_normLR : ∀ {m : ℕ} (r : Fin (m + 1) → ℕ) (i : Fin (m + 1)), r i ≤ normLR r
  | 0, r, i => by fin_cases i; exact le_rfl
  | m + 1, r, i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [normLR]; omega
    · have h := coord_le_normLR (Fin.init r) j
      simp only [normLR, Fin.init] at h ⊢
      omega
open scoped Classical in
theorem theorem_1_3 {F : Type*} [Field F] [Fintype F] {m n : ℕ}
    (T : Tensor (m + 1) n F)
    (hF : (2 : ℝ) * ((m + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ (m + 2) * (1 + AR T)) ^ (m + 1) <
      (Fintype.card F : ℝ)) :
    ∃ r : ℕ, (r : ℝ) ≤ (2 : ℝ) ^ (m + 2) * AR T ∧ HasTensorPR T r := by
  have : Infinite (RatFunc F) := infinite_ratFunc F
  let φ : F →+* RatFunc F := ratFuncEmb F
  obtain ⟨p, _, hp_exp⟩ := exists_good_p T
  set B : ℝ := 2 * (((2 : ℝ) ^ (m + 1) - 1) * AR T)
  have hAR0 : 0 ≤ AR T := AR_nonneg T
  have hB_le : B ≤ (2 : ℝ) ^ (m + 2) * AR T := by
    dsimp only [B]
    have hpow : 2 * ((2 : ℝ) ^ (m + 1) - 1) ≤ (2 : ℝ) ^ (m + 2) := by
      conv_rhs => rw [pow_succ']
      linarith
    nlinarith
  let S : Set (Fin (m + 1) → ℕ) := { r | (normLR r : ℝ) ≤ B }
  have hmarkov : (1 : ℝ) / 2 ≤
      ∑ x : Fin (m + 1) → Fin n → F, if rankVec T p x ∈ S then walkW T p x else 0 := by
    by_cases hB0 : B = 0
    ·
      have hall0 : ∀ x : Fin (m + 1) → Fin n → F,
          walkW T p x * ((normLR (rankVec T p x) : ℕ) : ℝ) = 0 := by
        have hsum0 : ∑ x : Fin (m + 1) → Fin n → F,
            walkW T p x * ((normLR (rankVec T p x) : ℕ) : ℝ) = 0 := by
          apply le_antisymm
          · linarith
          · exact Finset.sum_nonneg fun x _ => mul_nonneg (walkW_nonneg _ _ _) (Nat.cast_nonneg _)
        intro x
        exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
          mul_nonneg (walkW_nonneg _ _ _) (Nat.cast_nonneg _)).mp hsum0 x (mem_univ x)
      have heq1 : ∑ x : Fin (m + 1) → Fin n → F, (if rankVec T p x ∈ S then walkW T p x else 0) =
          ∑ x : Fin (m + 1) → Fin n → F, walkW T p x := by
        refine sum_congr rfl fun x _ => ?_
        by_cases hw : walkW T p x = 0
        · simp [hw]
        · have hnr : ((normLR (rankVec T p x) : ℕ) : ℝ) = 0 :=
            (mul_eq_zero.mp (hall0 x)).resolve_left hw
          have hmem : rankVec T p x ∈ S := by
            change (normLR (rankVec T p x) : ℝ) ≤ B
            linarith
          rw [if_pos hmem]
      rw [heq1, sum_walkW_eq_one]
      norm_num
    · have hBpos : 0 < B := lt_of_le_of_ne (by
        have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
        dsimp only [B]; nlinarith) (Ne.symm hB0)
      have hbad : B * (∑ x : Fin (m + 1) → Fin n → F,
          if rankVec T p x ∉ S then walkW T p x else 0) ≤ B / 2 := by
        calc B * (∑ x : Fin (m + 1) → Fin n → F, if rankVec T p x ∉ S then walkW T p x else 0)
            = ∑ x : Fin (m + 1) → Fin n → F,
                if rankVec T p x ∉ S then walkW T p x * B else 0 := by
              rw [mul_sum]
              refine sum_congr rfl fun x _ => by split_ifs <;> ring
          _ ≤ ∑ x : Fin (m + 1) → Fin n → F,
                walkW T p x * ((normLR (rankVec T p x) : ℕ) : ℝ) := by
              refine sum_le_sum fun x _ => ?_
              by_cases hmem : rankVec T p x ∈ S
              · rw [if_neg (not_not.mpr hmem)]
                exact mul_nonneg (walkW_nonneg _ _ _) (Nat.cast_nonneg _)
              · rw [if_pos hmem]
                have hgt : B < (normLR (rankVec T p x) : ℝ) :=
                  lt_of_not_ge (show ¬((normLR (rankVec T p x) : ℝ) ≤ B) from hmem)
                exact mul_le_mul_of_nonneg_left hgt.le (walkW_nonneg _ _ _)
          _ ≤ B / 2 := by dsimp only [B]; linarith
      have hbad_le : (∑ x : Fin (m + 1) → Fin n → F,
          if rankVec T p x ∉ S then walkW T p x else 0) ≤ 1 / 2 := by
        nlinarith
      have htot : (∑ x : Fin (m + 1) → Fin n → F, if rankVec T p x ∈ S then walkW T p x else 0) +
          (∑ x : Fin (m + 1) → Fin n → F, if rankVec T p x ∉ S then walkW T p x else 0) = 1 := by
        rw [← sum_add_distrib, ← sum_walkW_eq_one T p]
        refine sum_congr rfl fun x _ => by by_cases h : rankVec T p x ∈ S <;> simp [h]
      linarith
  set δ : ℝ := (1 : ℝ) / (2 * ((m + 2 : ℕ) : ℝ))
  have hδ : 0 < δ := by positivity
  have hmass : ((m + 1 : ℕ) : ℝ) * δ ≤
      ∑ x : Fin (m + 1) → Fin n → F, if rankVec T p x ∈ S then walkW T p x else 0 := by
    have hle : ((m + 1 : ℕ) : ℝ) * δ ≤ 1 / 2 := by
      dsimp only [δ]
      have hpos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      have h1 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (m + 1)
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact hle.trans hmarkov
  obtain ⟨r, hr_mem, hr_lr, hr_prob⟩ := exists_probColexLe T p S hδ hmass
  have hprod_lt : (∏ i : Fin (m + 1), ((r i + 1 : ℕ) : ℝ)) < δ * (Fintype.card F : ℝ) := by
    have hfactor : ∀ i : Fin (m + 1), ((r i + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m + 2) * (1 + AR T) := by
      intro i
      have h1 : (r i : ℝ) ≤ (normLR r : ℝ) := by exact_mod_cast coord_le_normLR r i
      have h2 : (normLR r : ℝ) ≤ B := hr_mem
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 2) := one_le_pow₀ (by norm_num)
      push_cast
      linarith
    calc (∏ i : Fin (m + 1), ((r i + 1 : ℕ) : ℝ))
        ≤ ∏ _i : Fin (m + 1), ((2 : ℝ) ^ (m + 2) * (1 + AR T)) :=
          Finset.prod_le_prod (fun _ _ => by positivity) (fun i _ => hfactor i)
      _ = ((2 : ℝ) ^ (m + 2) * (1 + AR T)) ^ (m + 1) := by simp
      _ < δ * (Fintype.card F : ℝ) := by
          dsimp only [δ]
          rw [one_div_mul_eq_div, lt_div_iff₀ (by positivity)]
          linarith
  have hLR_L_le : colexLe (LR_over (RatFunc F) (mapT φ T) (fun i a => φ (p i a))) r :=
    lemma_6_10 φ T p r hr_prob hprod_lt
  have hLR_K_le_L : colexLe (LR_over F T p) (LR_over (RatFunc F) (mapT φ T) (fun i a => φ (p i a))) :=
    LR_over_map_ge φ T p
  have hstable : LR_over F T p = LR_over (RatFunc F) (mapT φ T) (fun i a => φ (p i a)) :=
    colexLe_antisymm hLR_K_le_L (colexLe_trans hLR_L_le hr_lr)
  have hLR_eq_r : LR_over F T p = r :=
    colexLe_antisymm (colexLe_trans hLR_K_le_L hLR_L_le) hr_lr
  have hPR := theorem_1_2 φ T p hstable
  rw [hLR_eq_r] at hPR
  exact ⟨normLR r, hr_mem.trans hB_le, hPR⟩
end ProbLocalRank
section FieldExtension
lemma bias_prod_le_bias_sum_pow {p k M : ℕ} [hp : Fact p.Prime] {W : Type*}
    [AddCommGroup W] [Fintype W]
    (f : Fin M → (Fin k → W) → ZMod p)
    (hadd : ∀ (t : Fin M) (i : Fin k) (u : Fin k → W) (v w : W),
      f t (update u i (v + w)) =
        f t (update u i v) + f t (update u i w)) :
    (∏ t : Fin M, bias (f t)) ^ (2 ^ k) ≤ bias (fun u : Fin k → W => ∑ t : Fin M, f t u) := by
  have hex_shift : ∃ s : Fin M → Fin k → W,
      (∏ t : Fin M, bias (f t)) ≤ bias (fun u : Fin k → W => ∑ t : Fin M, f t (u + s t)) := by
    have hcardW : (0 : ℝ) < (Fintype.card (Fin k → W) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Fin k → W)
    have hcardS : (0 : ℝ) < (Fintype.card (Fin M → Fin k → W) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Fin M → Fin k → W)
    have havg_eq :
        ∏ t : Fin M, ((Fintype.card (Fin k → W) : ℂ)⁻¹ * ∑ z : Fin k → W, addChar p (f t z)) =
        (Fintype.card (Fin M → Fin k → W) : ℂ)⁻¹ *
          ∑ s : Fin M → Fin k → W,
            ((Fintype.card (Fin k → W) : ℂ)⁻¹ *
              ∑ u : Fin k → W, addChar p (∑ t : Fin M, f t (u + s t))) := by
      have hfor_u : ∀ u : Fin k → W,
          (∏ t : Fin M, ∑ z : Fin k → W, addChar p (f t z)) =
          ∑ s : Fin M → Fin k → W, addChar p (∑ t : Fin M, f t (u + s t)) := by
        intro u
        have htrans : ∀ t : Fin M,
            ∑ z : Fin k → W, addChar p (f t z) = ∑ z : Fin k → W, addChar p (f t (u + z)) := by
          intro t
          exact (sum_equiv (Equiv.addLeft u) _ _ (fun _ => rfl)).symm
        simp_rw [htrans]
        rw [prod_sum]
        refine sum_congr rfl fun s _ => ?_
        have hprod_char : ∀ (T : Finset (Fin M)) (g : Fin M → ZMod p),
            ∏ t ∈ T, addChar p (g t) = addChar p (∑ t ∈ T, g t) := by
          classical
          intro T g
          induction T using Finset.induction_on with
          | empty => simp [addChar_zero]
          | insert a T ha ih =>
            rw [Finset.prod_insert ha, sum_insert ha, addChar_add, ih]
        exact hprod_char univ (fun t => f t (u + s t))
      have hsum_u :
          (Fintype.card (Fin k → W) : ℂ) * (∏ t : Fin M, ∑ z : Fin k → W, addChar p (f t z)) =
          ∑ s : Fin M → Fin k → W, ∑ u : Fin k → W, addChar p (∑ t : Fin M, f t (u + s t)) := by
        rw [sum_comm]
        calc (Fintype.card (Fin k → W) : ℂ) * (∏ t : Fin M, ∑ z : Fin k → W, addChar p (f t z))
            = ∑ _u : Fin k → W, ∏ t : Fin M, ∑ z : Fin k → W, addChar p (f t z) := by
              simp [sum_const, nsmul_eq_mul]
          _ = ∑ u : Fin k → W, ∑ s : Fin M → Fin k → W, addChar p (∑ t : Fin M, f t (u + s t)) :=
              sum_congr rfl fun u _ => hfor_u u
      rw [prod_mul_distrib, prod_const, card_univ, card_fin]
      simp_rw [← mul_sum]
      rw [← hsum_u]
      have hcard_pi : (Fintype.card (Fin M → Fin k → W) : ℂ) =
          (Fintype.card (Fin k → W) : ℂ) ^ M := by
        rw [card_pi, prod_const, card_univ, card_fin]
        push_cast; rfl
      have hne : (Fintype.card (Fin k → W) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr card_ne_zero
      rw [hcard_pi, inv_pow]
      field_simp [hne]
    have hnorm_le : (∏ t : Fin M, bias (f t)) ≤
        (Fintype.card (Fin M → Fin k → W) : ℝ)⁻¹ *
          ∑ s : Fin M → Fin k → W, bias (fun u : Fin k → W => ∑ t : Fin M, f t (u + s t)) := by
      have hprod_norm : (∏ t : Fin M, bias (f t)) =
          ‖∏ t : Fin M, ((Fintype.card (Fin k → W) : ℂ)⁻¹ *
            ∑ z : Fin k → W, addChar p (f t z))‖ := by
        rw [norm_prod]; rfl
      rw [hprod_norm, havg_eq, norm_mul, norm_inv, norm_natCast]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    by_contra hall
    push Not at hall
    have hlt := sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin M → Fin k → W))
      (fun s _ => hall s)
    have hlt2 : (Fintype.card (Fin M → Fin k → W) : ℝ)⁻¹ *
        ∑ s : Fin M → Fin k → W, bias (fun u : Fin k → W => ∑ t : Fin M, f t (u + s t)) <
        ∏ t : Fin M, bias (f t) := by
      have hmul := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hcardS)
      simpa [sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcardS.ne'] using hmul
    linarith
  obtain ⟨s, hs⟩ := hex_shift
  have hcs : ∀ (r : ℕ) (hr : r ≤ k),
      (bias (fun u : Fin k → W => ∑ t : Fin M, f t (u + s t))) ^ (2 ^ r) ≤
      bias (fun (q : (Fin k → W) × (Fin r → W)) =>
        ∑ t : Fin M, f t (fun j : Fin k => if h : j.1 < r then q.2 ⟨j.1, h⟩ else q.1 j + s t j)) := by
    intro r hr
    induction r with
    | zero =>
      rw [pow_zero, pow_one]
      apply le_of_eq
      let e : ((Fin k → W) × (Fin 0 → W)) ≃ (Fin k → W) := Equiv.prodUnique _ _
      rw [bias_eq_div, bias_eq_div, card_congr e]
      congr 2
      refine (sum_equiv e
        (fun q : (Fin k → W) × (Fin 0 → W) =>
          addChar p (∑ t : Fin M, f t (fun j : Fin k => if h : j.1 < 0 then q.2 ⟨j.1, h⟩ else q.1 j + s t j)))
        (fun u : Fin k → W => addChar p (∑ t : Fin M, f t (u + s t)))
        (fun q => by
          apply congrArg (addChar p)
          refine sum_congr rfl fun t _ => ?_
          apply congrArg (f t)
          funext j; simp [e])).symm
    | succ r ih =>
      have hpow : (bias (fun u : Fin k → W => ∑ t : Fin M, f t (u + s t))) ^ (2 ^ (r + 1)) ≤
          (bias (fun (q : (Fin k → W) × (Fin r → W)) =>
            ∑ t : Fin M, f t (fun j : Fin k => if h : j.1 < r then q.2 ⟨j.1, h⟩ else q.1 j + s t j))) ^ 2 := by
        rw [pow_succ, pow_mul]
        exact pow_le_pow_left₀ (pow_nonneg (bias_nonneg _) _) (ih (by omega)) 2
      refine hpow.trans ?_
      let g : (Fin k → W) × (Fin r → W) → ZMod p := fun q =>
        ∑ t : Fin M, f t (fun j : Fin k => if h : j.1 < r then q.2 ⟨j.1, h⟩ else q.1 j + s t j)
      let i0 : Fin k := ⟨r, hr⟩
      let e1 : (W × (({j : Fin k // j ≠ i0} → W) × (Fin r → W))) ≃ ((Fin k → W) × (Fin r → W)) :=
        { toFun := fun ⟨w, u', h⟩ => (fun j => if hj : j = i0 then w else u' ⟨j, hj⟩, h)
          invFun := fun ⟨u, h⟩ => (u i0, fun j => u j.1, h)
          left_inv := fun ⟨w, u', h⟩ => by
            apply Prod.ext
            · simp
            · apply Prod.ext
              · funext ⟨j, hj⟩; simp [hj]
              · rfl
          right_inv := fun ⟨u, h⟩ => by
            apply Prod.ext
            · funext j; by_cases hj : j = i0 <;> simp [hj]
            · rfl }
      let g1 : W × (({j : Fin k // j ≠ i0} → W) × (Fin r → W)) → ZMod p := fun z => g (e1 z)
      have hbias_g : bias g = bias g1 := by
        rw [bias_eq_div, bias_eq_div, card_congr e1]
        congr 2
        exact (sum_equiv e1 _ _ (fun _ => rfl)).symm
      rw [hbias_g]
      have hsq := bias_sq_le_deriv g1
      refine hsq.trans (le_of_eq ?_)
      let e2 : ((W × (({j : Fin k // j ≠ i0} → W) × (Fin r → W))) × W) ≃
          ((Fin k → W) × (Fin (r + 1) → W)) :=
        { toFun := fun ⟨⟨w, u', h⟩, dw⟩ =>
            (fun j => if hj : j = i0 then w else u' ⟨j, hj⟩, Fin.snoc h dw)
          invFun := fun ⟨u, h'⟩ => ((u i0, fun j => u j.1, Fin.init h'), h' (Fin.last r))
          left_inv := fun ⟨⟨w, u', h⟩, dw⟩ => by
            apply Prod.ext
            · apply Prod.ext
              · simp
              · apply Prod.ext
                · funext ⟨j, hj⟩; simp [hj]
                · simp [Fin.init_snoc]
            · simp [snoc_last]
          right_inv := fun ⟨u, h'⟩ => by
            apply Prod.ext
            · funext j; by_cases hj : j = i0 <;> simp [hj]
            · exact Fin.snoc_init_self h' }
      have hdiff : ∀ z, g1 (z.1.1, z.1.2) - g1 (z.1.1 + z.2, z.1.2) =
          - (∑ t : Fin M, f t (fun j : Fin k =>
              if h : j.1 < r + 1 then (e2 z).2 ⟨j.1, h⟩ else (e2 z).1 j + s t j)) := by
        rintro ⟨⟨w, u', h⟩, dw⟩
        simp only [g1, g, e1, e2, coe_fn_mk, ← sum_sub_distrib, ← sum_neg_distrib]
        refine sum_congr rfl fun t _ => ?_
        let base : Fin k → W := fun j =>
          if hlt : j.1 < r then h ⟨j.1, hlt⟩
          else (if hj : j = i0 then w else u' ⟨j, hj⟩) + s t j
        have hA : (fun j : Fin k => if hlt : j.1 < r then h ⟨j.1, hlt⟩
            else (if hj : j = i0 then w else u' ⟨j, hj⟩) + s t j) =
            update base i0 (w + s t i0) := by
          funext j
          by_cases hj : j = i0
          · subst hj; simp [i0]
          · simp [Function.update_of_ne hj, base]
        have hB : (fun j : Fin k => if hlt : j.1 < r then h ⟨j.1, hlt⟩
            else (if hj : j = i0 then w + dw else u' ⟨j, hj⟩) + s t j) =
            update base i0 ((w + s t i0) + dw) := by
          funext j
          by_cases hj : j = i0
          · subst hj; simp [i0]; abel
          · simp [base, hj]
        have hC : (fun j : Fin k => if hlt : j.1 < r + 1 then (Fin.snoc h dw : Fin (r + 1) → W) ⟨j.1, hlt⟩
            else (if hj : j = i0 then w else u' ⟨j, hj⟩) + s t j) =
            update base i0 dw := by
          funext j
          by_cases hj : j = i0
          · subst hj
            have hlt : i0.1 < r + 1 := by simp [i0]
            have hlast : (⟨i0.1, hlt⟩ : Fin (r + 1)) = Fin.last r := by apply Fin.ext; simp [i0]
            simp [hlt, hlast, snoc_last]
          · simp only [Function.update_of_ne hj, base]
            have hne : j.1 ≠ r := fun h => hj (Fin.ext h)
            by_cases hlt : j.1 < r
            · have hlt' : j.1 < r + 1 := by omega
              have hcs : (⟨j.1, hlt'⟩ : Fin (r + 1)) = (⟨j.1, hlt⟩ : Fin r).castSucc := rfl
              rw [dif_pos hlt, dif_pos hlt', hcs, snoc_castSucc]
            · have hnot' : ¬(j.1 < r + 1) := by omega
              rw [dif_neg hlt, dif_neg hnot']
        rw [hA, hB, hC, hadd t i0 base (w + s t i0) dw]
        ring
      rw [bias_eq_div, bias_eq_div, card_congr e2]
      have hconj :
          ∑ z : (W × (({j : Fin k // j ≠ i0} → W) × (Fin r → W))) × W,
            addChar p (g1 (z.1.1, z.1.2) - g1 (z.1.1 + z.2, z.1.2)) =
          starRingEnd ℂ (∑ q : (Fin k → W) × (Fin (r + 1) → W),
            addChar p (∑ t : Fin M, f t (fun j : Fin k =>
              if h : j.1 < r + 1 then q.2 ⟨j.1, h⟩ else q.1 j + s t j))) := by
        rw [map_sum]
        refine sum_equiv e2 _ _ fun z => ?_
        rw [hdiff z, addChar_neg]
      rw [hconj, Complex.norm_conj]
  have hfull := hcs k le_rfl
  have hdrop : bias (fun (q : (Fin k → W) × (Fin k → W)) =>
        ∑ t : Fin M, f t (fun j : Fin k => if h : j.1 < k then q.2 ⟨j.1, h⟩ else q.1 j + s t j)) =
      bias (fun u : Fin k → W => ∑ t : Fin M, f t u) := by
    rw [bias_eq_div, bias_eq_div]
    have hsum :
        ∑ q : (Fin k → W) × (Fin k → W),
          addChar p (∑ t : Fin M, f t (fun j : Fin k => if h : j.1 < k then q.2 ⟨j.1, h⟩ else q.1 j + s t j)) =
        (Fintype.card (Fin k → W) : ℂ) * ∑ u : Fin k → W, addChar p (∑ t : Fin M, f t u) := by
      rw [sum_prod_type]
      have hinner : ∀ x : Fin k → W,
          ∑ u : Fin k → W, addChar p (∑ t : Fin M, f t (fun j : Fin k =>
            if h : j.1 < k then u ⟨j.1, h⟩ else x j + s t j)) =
          ∑ u : Fin k → W, addChar p (∑ t : Fin M, f t u) := by
        intro x
        refine sum_congr rfl fun u _ => ?_
        congr 1; refine sum_congr rfl fun t _ => ?_
        congr 1; funext j; simp [j.2]
      simp_rw [hinner, sum_const, card_univ, nsmul_eq_mul]
    rw [hsum, norm_mul, norm_natCast, card_prod, Nat.cast_mul]
    have hne : (Fintype.card (Fin k → W) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr card_ne_zero
    field_simp [hne]
  rw [hdrop] at hfull
  exact (pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => bias_nonneg _) hs (2 ^ k)).trans hfull
lemma sum_addChar_linearMap {p : ℕ} [hp : Fact p.Prime] {K : Type*} [AddCommGroup K]
    [Module (ZMod p) K] [Fintype K] (L : K →ₗ[ZMod p] ZMod p) (hL : ∃ a : K, L a ≠ 0) :
    ∑ a : K, addChar p (L a) = 0 := by
  obtain ⟨a0, ha0⟩ := hL
  let a1 : K := (L a0)⁻¹ • a0
  have h1 : L a1 = 1 := by simp [a1, inv_mul_cancel₀ ha0]
  have hshift : ∑ a : K, addChar p (L a) = addChar p 1 * ∑ a : K, addChar p (L a) := by
    rw [mul_sum]
    calc ∑ a : K, addChar p (L a)
        = ∑ a : K, addChar p (L (a1 + a)) :=
          (sum_equiv (Equiv.addLeft a1) _ _ (fun _ => rfl)).symm
      _ = ∑ a : K, addChar p 1 * addChar p (L a) := by
          refine sum_congr rfl fun a _ => by rw [map_add, h1, addChar_add]
  have hsub : (1 - addChar p 1) * ∑ a : K, addChar p (L a) = 0 := by linear_combination hshift
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr addChar_one_ne_one.symm)
lemma prop_8_2_galoisField {p ℓ m n : ℕ} [hp : Fact p.Prime] [Fintype (GaloisField p ℓ)]
    (hℓ : 1 ≤ ℓ) (T : Tensor (m + 1) n (ZMod p)) :
    let K := GaloisField p ℓ
    let ψ := algebraMap (ZMod p) K
    Fintype.card K = p ^ ℓ ∧
    (∀ r : ℕ, HasTensorPR (mapT ψ T) r → HasTensorPR T (ℓ * r)) ∧
    AR (mapT ψ T) ≤ (2 : ℝ) ^ (m + 2) * (ℓ : ℝ) ^ m * AR T := by
  classical
  let K := GaloisField p ℓ
  let ψ := algebraMap (ZMod p) K
  have hℓ0 : ℓ ≠ 0 := by omega
  have hcardK : Fintype.card K = p ^ ℓ := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p ℓ hℓ0
  have hfinrank : Module.finrank (ZMod p) K = ℓ := by
    have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := K)
    rw [ZMod.card, hcardK] at hc
    exact Nat.pow_right_injective hp.out.two_le hc.symm
  let b : Module.Basis (Fin ℓ) (ZMod p) K :=
    Module.finBasisOfFinrankEq (ZMod p) K hfinrank
  have h1_ne : (1 : K) ≠ 0 := one_ne_zero
  have hex_t0 : ∃ t0 : Fin ℓ, b.repr 1 t0 ≠ 0 := by
    by_contra hall; push Not at hall
    apply h1_ne
    rw [← b.sum_repr 1]
    simp [hall]
  obtain ⟨t0, ht0⟩ := hex_t0
  let φ_proj : K →ₗ[ZMod p] ZMod p := (b.repr 1 t0)⁻¹ • b.coord t0
  have hφ_one : φ_proj 1 = 1 := by
    simp [φ_proj, inv_mul_cancel₀ ht0]
  have hφ_ψ : ∀ c : ZMod p, φ_proj (ψ c) = c := by
    intro c
    have hsm : ψ c = c • (1 : K) := by rw [Algebra.smul_def, mul_one]
    rw [hsm, map_smul, hφ_one, smul_eq_mul, mul_one]
  refine ⟨hcardK, ?_, ?_⟩
  ·
    have hred_proj : ∀ U : Tensor (m + 1) n K, IsRedTensor U →
        HasTensorPR (fun idx => φ_proj (U idx) : Tensor (m + 1) n (ZMod p)) ℓ := by
      intro U hU
      rcases hU with ⟨S, hS, A, B, hEq⟩
      let piece : Fin ℓ → Tensor (m + 1) n (ZMod p) := fun t ⟨u, j⟩ =>
        φ_proj (A (fun i => u i.1) * b t) * b.repr (B (fun i => u i.1) j) t
      refine ⟨piece, fun t => ⟨S, hS, fun v => φ_proj (A v * b t),
        fun w j => b.repr (B w j) t, fun _ _ => rfl⟩, ?_⟩
      funext ⟨u, j⟩
      simp only [Finset.sum_apply, piece]
      rw [hEq u j]
      have hBexp : B (fun i => u i.1) j = ∑ t : Fin ℓ, (b.repr (B (fun i => u i.1) j) t) • b t :=
        (b.sum_repr _).symm
      conv_lhs => rw [hBexp]
      rw [mul_sum, map_sum]
      refine sum_congr rfl fun t _ => ?_
      have hsm : A (fun i => u i.1) * (b.repr (B (fun i => u i.1) j) t • b t) =
          (b.repr (B (fun i => u i.1) j) t) • (A (fun i => u i.1) * b t) := by
        rw [mul_smul_comm]
      rw [hsm, map_smul, smul_eq_mul, mul_comm]
    intro r hr
    rcases hr with ⟨f, hred, hf⟩
    have hT_proj : T = ∑ t : Fin r, (fun idx => φ_proj (f t idx) : Tensor (m + 1) n (ZMod p)) := by
      funext idx
      have hidx := congrFun hf idx
      simp only [mapT, Finset.sum_apply] at hidx ⊢
      rw [← hφ_ψ (T idx), hidx, map_sum]
    rw [hT_proj]
    have hsum_pr : ∀ (s : ℕ) (g : Fin s → Tensor (m + 1) n (ZMod p)),
        (∀ t, HasTensorPR (g t) ℓ) → HasTensorPR (∑ t : Fin s, g t) (ℓ * s) := by
      intro s
      induction s with
      | zero =>
        intro g _
        simp only [Nat.mul_zero, Finset.univ_eq_empty, sum_empty]
        exact ⟨elim0, fun t => elim0 t, by simp⟩
      | succ s ih =>
        intro g hg
        rw [Fin.sum_univ_castSucc, Nat.mul_succ]
        exact (ih (fun t => g t.castSucc) (fun t => hg t.castSucc)).add (hg (Fin.last s))
    exact hsum_pr r (fun t idx => φ_proj (f t idx)) (fun t => hred_proj (f t) (hred t))
  ·
    let θ : Fin ℓ → (Fin n → K) → (Fin n → ZMod p) := fun t v a => b.repr (v a) t
    let e_idx : Fin (ℓ ^ (m + 1)) ≃ (Fin (m + 1) → Fin ℓ) :=
      (equivFinOfCardEq (by simp [card_pi])).symm
    let F_form : Fin (ℓ ^ (m + 1)) → (Fin (m + 2) → Fin n → K) → ZMod p := fun idx z =>
      let τ := e_idx idx
      φ_proj ((∏ k : Fin (m + 1), b (τ k)) *
        ∑ j : Fin n, ψ (evalT T (fun k => θ (τ k) (z k.castSucc)) j) * z (Fin.last (m + 1)) j)
    have hsum_F : ∀ z : Fin (m + 2) → Fin n → K,
        ∑ idx : Fin (ℓ ^ (m + 1)), F_form idx z =
        φ_proj (∑ j : Fin n, evalT (mapT ψ T) (Fin.init z) j * z (Fin.last (m + 1)) j) := by
      intro z
      rw [sum_equiv e_idx _
        (fun τ : Fin (m + 1) → Fin ℓ =>
          φ_proj ((∏ k : Fin (m + 1), b (τ k)) *
            ∑ j : Fin n, ψ (evalT T (fun k => θ (τ k) (z k.castSucc)) j) * z (Fin.last (m + 1)) j))
        (fun _ => rfl)]
      rw [← map_sum]
      congr 1
      have hvec_exp : evalT (mapT ψ T) (Fin.init z) =
          fun j => ∑ τ : Fin (m + 1) → Fin ℓ,
            (∏ k : Fin (m + 1), b (τ k)) * ψ (evalT T (fun k => θ (τ k) (z k.castSucc)) j) := by
        funext j
        simp only [evalT, mapT, Fin.init, map_sum, map_mul, map_prod]
        have hprod_exp : ∀ u : Fin (m + 1) → Fin n,
            ∏ k : Fin (m + 1), z k.castSucc (u k) =
            ∑ τ : Fin (m + 1) → Fin ℓ,
              (∏ k : Fin (m + 1), b (τ k)) * ∏ k : Fin (m + 1), ψ (θ (τ k) (z k.castSucc) (u k)) := by
          intro u
          have hexp : ∀ k : Fin (m + 1),
              z k.castSucc (u k) = ∑ t : Fin ℓ, b t * ψ (θ t (z k.castSucc) (u k)) := by
            intro k
            conv_lhs => rw [← b.sum_repr (z k.castSucc (u k))]
            refine sum_congr rfl fun t _ => ?_
            simp [θ, Algebra.smul_def, mul_comm, ψ]
          simp_rw [hexp, prod_sum, prod_mul_distrib]
        conv_lhs =>
          arg 2; ext u; rw [hprod_exp u, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun τ _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun u _ => by ring
      rw [hvec_exp]
      dsimp only
      conv_rhs => arg 2; ext j; rw [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun τ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => by ring
    have hadd_F : ∀ (idx : Fin (ℓ ^ (m + 1))) (i : Fin (m + 2))
        (u : Fin (m + 2) → Fin n → K) (v w : Fin n → K),
        F_form idx (update u i (v + w)) =
          F_form idx (update u i v) + F_form idx (update u i w) := by
      intro idx i u v w
      dsimp only [F_form]
      rw [← map_add, ← mul_add, ← sum_add_distrib]
      congr 2
      refine sum_congr rfl fun j _ => ?_
      refine Fin.lastCases ?_ (fun i0 => ?_) i
      · simp only [Function.update_self, Pi.add_apply]
        have hupd : ∀ (k : Fin (m + 1)) (x : Fin n → K),
            update u (Fin.last (m + 1)) x k.castSucc = u k.castSucc :=
          fun k x => Function.update_of_ne (castSucc_ne_last k) x u
        simp_rw [hupd]
        ring
      · have hlast_ne : Fin.last (m + 1) ≠ i0.castSucc := (castSucc_ne_last i0).symm
        simp only [Function.update_of_ne hlast_ne, ← add_mul, ← map_add]
        congr 2
        have hlin : ∀ (t : Fin ℓ), θ t (v + w) = θ t v + θ t w := fun t => by
          funext a; simp [θ, map_add]
        have heval_add :
            evalT T (fun k => θ (e_idx idx k) (update u i0.castSucc (v + w) k.castSucc)) j =
            evalT T (fun k => θ (e_idx idx k) (update u i0.castSucc v k.castSucc)) j +
            evalT T (fun k => θ (e_idx idx k) (update u i0.castSucc w k.castSucc)) j := by
          simp only [evalT, ← sum_add_distrib]
          refine sum_congr rfl fun s _ => ?_
          rw [← mul_add]
          congr 1
          rw [← Finset.mul_prod_erase univ _ (mem_univ i0),
            ← Finset.mul_prod_erase univ _ (mem_univ i0),
            ← Finset.mul_prod_erase univ _ (mem_univ i0)]
          have hrest : ∀ x : Fin n → K,
              ∏ k ∈ univ.erase i0,
                θ (e_idx idx k) (update u i0.castSucc x k.castSucc) (s k) =
              ∏ k ∈ univ.erase i0, θ (e_idx idx k) (u k.castSucc) (s k) := by
            intro x
            refine prod_congr rfl fun k hk => ?_
            have hne : k.castSucc ≠ i0.castSucc :=
              fun h => ne_of_mem_erase hk (Fin.castSucc_injective _ h)
            rw [Function.update_of_ne hne]
          simp_rw [hrest, Function.update_self, hlin, Pi.add_apply]
          ring
        exact heval_add
    have hbias_dot : ∀ (w : (Fin (m + 1) → Fin n → K) → (Fin n → K)) (c : K), c ≠ 0 →
        bias (fun z : Fin (m + 2) → Fin n → K =>
          φ_proj (c * ∑ j : Fin n, w (Fin.init z) j * z (Fin.last (m + 1)) j)) =
        ((univ.filter (fun x : Fin (m + 1) → Fin n → K => w x = 0)).card : ℝ) /
          ((Fintype.card K : ℝ) ^ ((m + 1) * n)) := by
      intro w c hc
      let e : ((Fin (m + 1) → Fin n → K) × (Fin n → K)) ≃ (Fin (m + 2) → Fin n → K) :=
        { toFun := fun q => Fin.snoc q.1 q.2
          invFun := fun z => (Fin.init z, z (Fin.last (m + 1)))
          left_inv := fun ⟨x, y⟩ => by ext <;> simp [Fin.init_snoc, snoc_last]
          right_inv := fun z => Fin.snoc_init_self z }
      rw [bias_eq_div, ← sum_equiv e _ _ (fun _ => rfl), sum_prod_type]
      have hinner : ∀ x : Fin (m + 1) → Fin n → K,
          ∑ y : Fin n → K, addChar p (φ_proj (c * ∑ j : Fin n, w x j * y j)) =
          if w x = 0 then (Fintype.card K : ℂ) ^ n else 0 := by
        intro x
        have hprod : ∑ y : Fin n → K, addChar p (φ_proj (c * ∑ j : Fin n, w x j * y j)) =
            ∏ j : Fin n, ∑ a : K, addChar p (φ_proj (c * w x j * a)) := by
          rw [prod_sum]
          refine sum_congr rfl fun y _ => ?_
          rw [mul_sum, map_sum]
          have hprod_char : ∀ (S : Finset (Fin n)) (g : Fin n → ZMod p),
              addChar p (∑ j ∈ S, g j) = ∏ j ∈ S, addChar p (g j) := by
            intro S g
            induction S using Finset.induction_on with
            | empty => simp [addChar_zero]
            | insert a S ha ih =>
              rw [sum_insert ha, Finset.prod_insert ha, addChar_add, ih]
          rw [hprod_char]
          refine prod_congr rfl fun j _ => by rw [mul_assoc]
        rw [hprod]
        by_cases hwx : w x = 0
        · rw [if_pos hwx]
          simp [hwx, addChar_zero]
        · rw [if_neg hwx]
          have hex : ∃ j : Fin n, w x j ≠ 0 := by
            by_contra hall; push Not at hall; exact hwx (funext hall)
          obtain ⟨j0, hj0⟩ := hex
          refine Finset.prod_eq_zero (mem_univ j0) ?_
          let L : K →ₗ[ZMod p] ZMod p :=
            { toFun := fun a => φ_proj (c * w x j0 * a)
              map_add' := fun a₁ a₂ => by rw [mul_add, map_add]
              map_smul' := fun r a => by
                simp only [RingHom.id_apply, smul_eq_mul, Algebra.smul_def]
                rw [show c * w x j0 * (algebraMap (ZMod p) K r * a) =
                  algebraMap (ZMod p) K r * (c * w x j0 * a) by ring,
                  ← Algebra.smul_def, map_smul, smul_eq_mul] }
          have hL_ne : ∃ a : K, L a ≠ 0 := by
            refine ⟨(c * w x j0)⁻¹, ?_⟩
            have hne : c * w x j0 ≠ 0 := mul_ne_zero hc hj0
            change φ_proj (c * w x j0 * (c * w x j0)⁻¹) ≠ 0
            rw [mul_inv_cancel₀ hne, hφ_one]
            exact one_ne_zero
          exact sum_addChar_linearMap L hL_ne
      have hsimpl : ∀ x : Fin (m + 1) → Fin n → K, ∑ y : Fin n → K,
            addChar p (φ_proj (c * ∑ j : Fin n,
              w (Fin.init (Fin.snoc x y : Fin (m + 2) → Fin n → K)) j *
                (Fin.snoc x y : Fin (m + 2) → Fin n → K) (Fin.last (m + 1)) j)) =
          if w x = 0 then (Fintype.card K : ℂ) ^ n else 0 := by
        intro x
        simpa [Fin.init_snoc, snoc_last] using hinner x
      simp_rw [e, coe_fn_mk, hsimpl]
      rw [← sum_filter, sum_const, nsmul_eq_mul, norm_mul, norm_natCast,
        norm_pow, norm_natCast]
      have hcard_tot : (Fintype.card (Fin (m + 2) → Fin n → K) : ℝ) =
          (Fintype.card K : ℝ) ^ ((m + 1) * n) * (Fintype.card K : ℝ) ^ n := by
        have h1 : Fintype.card (Fin (m + 2) → Fin n → K) = (Fintype.card K) ^ ((m + 2) * n) := by
          simp [card_pi, pow_mul, mul_comm]
        rw [h1, ← pow_add]
        push_cast; congr 1; ring
      have hKpos : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr card_ne_zero
      rw [hcard_tot]
      field_simp [hKpos]
    have hbias_sum : bias (fun z : Fin (m + 2) → Fin n → K => ∑ idx, F_form idx z) =
        ((zeroSet (mapT ψ T)).card : ℝ) / ((Fintype.card K : ℝ) ^ ((m + 1) * n)) := by
      have hEq : (fun z : Fin (m + 2) → Fin n → K => ∑ idx, F_form idx z) =
          fun z : Fin (m + 2) → Fin n → K =>
            φ_proj (1 * ∑ j : Fin n, evalT (mapT ψ T) (Fin.init z) j * z (Fin.last (m + 1)) j) := by
        funext z; rw [hsum_F z, one_mul]
      rw [hEq]
      exact hbias_dot (evalT (mapT ψ T)) 1 one_ne_zero
    have hbias_each : ∀ idx : Fin (ℓ ^ (m + 1)),
        bias (F_form idx) = ((zeroSet T).card : ℝ) / ((p : ℝ) ^ ((m + 1) * n)) := by
      intro idx
      set τ := e_idx idx
      have hc_ne : (∏ k : Fin (m + 1), b (τ k)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k _ => b.ne_zero (τ k)
      have hdot := hbias_dot (fun x j => ψ (evalT T (fun k => θ (τ k) (x k)) j))
        (∏ k : Fin (m + 1), b (τ k)) hc_ne
      have hF_eq : F_form idx = fun z : Fin (m + 2) → Fin n → K =>
          φ_proj ((∏ k : Fin (m + 1), b (τ k)) *
            ∑ j : Fin n, ψ (evalT T (fun k => θ (τ k) (Fin.init z k)) j) * z (Fin.last (m + 1)) j) := rfl
      rw [hF_eq, hdot]
      have hpred : ∀ x : Fin (m + 1) → Fin n → K,
          (fun j : Fin n => ψ (evalT T (fun k => θ (τ k) (x k)) j)) = 0 ↔
          evalT T (fun k => θ (τ k) (x k)) = 0 := by
        intro x
        constructor
        · intro h; funext j
          have hj := congrFun h j
          exact ψ.injective (by simpa using hj)
        · intro h; funext j; simp [h]
      have hfilt_eq : univ.filter (fun x : Fin (m + 1) → Fin n → K =>
            (fun j : Fin n => ψ (evalT T (fun k => θ (τ k) (x k)) j)) = 0) =
          univ.filter (fun x : Fin (m + 1) → Fin n → K =>
            evalT T (fun k => θ (τ k) (x k)) = 0) := by
        ext x; simp [hpred]
      rw [hfilt_eq]
      let e_split : (Fin (m + 1) → Fin n → K) ≃
          (Fin (m + 1) → Fin n → ZMod p) × ((k : Fin (m + 1)) → Fin n → {t : Fin ℓ // t ≠ τ k} → ZMod p) :=
        { toFun := fun x =>
            (fun k a => b.repr (x k a) (τ k), fun k a t => b.repr (x k a) t.1)
          invFun := fun ⟨y, r⟩ k a =>
            ∑ t : Fin ℓ, (if h : t = τ k then y k a else r k a ⟨t, h⟩) • b t
          left_inv := fun x => by
            funext k a
            conv_rhs => rw [← b.sum_repr (x k a)]
            refine sum_congr rfl fun t _ => by split_ifs with ht <;> simp [ht]
          right_inv := fun ⟨y, r⟩ => by
            apply Prod.ext
            · funext k a
              simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
              rw [sum_eq_single (τ k)]
              · rw [dif_pos rfl, map_smul, b.repr_self]; simp
              · intro c _ hc
                rw [dif_neg hc, map_smul, b.repr_self]
                simp [hc]
              · intro h; exact (h (mem_univ _)).elim
            · funext k a ⟨t, ht⟩
              simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
              rw [sum_eq_single t]
              · rw [dif_neg ht, map_smul, b.repr_self]; simp
              · intro c _ hc
                split_ifs
                · rw [map_smul, b.repr_self]; simp [hc]
                · rw [map_smul, b.repr_self]; simp [hc]
              · intro h; exact (h (mem_univ _)).elim }
      have hcard_filt :
          (univ.filter (fun x : Fin (m + 1) → Fin n → K =>
            evalT T (fun k => θ (τ k) (x k)) = 0)).card =
          (zeroSet T).card *
            Fintype.card ((k : Fin (m + 1)) → Fin n → {t : Fin ℓ // t ≠ τ k} → ZMod p) := by
        have hbij : (univ.filter (fun x : Fin (m + 1) → Fin n → K =>
              evalT T (fun k => θ (τ k) (x k)) = 0)).card =
            ((zeroSet T) ×ˢ (univ : Finset ((k : Fin (m + 1)) → Fin n → {t : Fin ℓ // t ≠ τ k} → ZMod p))).card := by
          refine card_bij (fun x _ => e_split x) ?_ ?_ ?_
          · intro x hx
            simp only [mem_filter, mem_univ, true_and] at hx
            rw [mem_product]
            exact ⟨by simp only [zeroSet, mem_filter, mem_univ, true_and]; exact hx,
              mem_univ _⟩
          · intro x₁ _ x₂ _ h; exact e_split.injective h
          · intro ⟨y, r⟩ hmem
            rw [mem_product] at hmem
            refine ⟨e_split.symm (y, r), ?_, e_split.apply_symm_apply _⟩
            simp only [mem_filter, mem_univ, true_and]
            have hy : (e_split (e_split.symm (y, r))).1 = y := by rw [e_split.apply_symm_apply]
            have hθ : (fun k => θ (τ k) (e_split.symm (y, r) k)) = y := hy
            rw [hθ]
            have hy_mem := hmem.1
            simp only [zeroSet, mem_filter, mem_univ, true_and] at hy_mem
            exact hy_mem
        rw [hbij, card_product, card_univ]
      have hcard_tot : Fintype.card (Fin (m + 1) → Fin n → K) =
          Fintype.card (Fin (m + 1) → Fin n → ZMod p) *
            Fintype.card ((k : Fin (m + 1)) → Fin n → {t : Fin ℓ // t ≠ τ k} → ZMod p) := by
        rw [card_congr e_split, card_prod]
      have hKpow : (Fintype.card K) ^ ((m + 1) * n) = Fintype.card (Fin (m + 1) → Fin n → K) := by
        simp [card_pi, pow_mul, mul_comm]
      have hpPow : p ^ ((m + 1) * n) = Fintype.card (Fin (m + 1) → Fin n → ZMod p) := by
        simp [card_pi, ZMod.card, pow_mul, mul_comm]
      have hrem_ne : (Fintype.card ((k : Fin (m + 1)) → Fin n → {t : Fin ℓ // t ≠ τ k} → ZMod p) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr card_ne_zero
      rw [hcard_filt, show ((Fintype.card K : ℝ) ^ ((m + 1) * n)) =
          ((Fintype.card (Fin (m + 1) → Fin n → K) : ℕ) : ℝ) by exact_mod_cast hKpow,
        hcard_tot, show ((p : ℝ) ^ ((m + 1) * n)) =
          ((Fintype.card (Fin (m + 1) → Fin n → ZMod p) : ℕ) : ℝ) by exact_mod_cast hpPow]
      push_cast
      field_simp [hrem_ne]
    have hsub := bias_prod_le_bias_sum_pow F_form hadd_F
    rw [hbias_sum] at hsub
    simp_rw [hbias_each, prod_const, card_univ, card_fin] at hsub
    rw [← pow_mul] at hsub
    set rT : ℝ := ((zeroSet T).card : ℝ) / ((p : ℝ) ^ ((m + 1) * n))
    set rTK : ℝ := ((zeroSet (mapT ψ T)).card : ℝ) / ((Fintype.card K : ℝ) ^ ((m + 1) * n))
    have hrT_pos : 0 < rT := by
      have hc : (0 : ℝ) < ((zeroSet T).card : ℝ) := by exact_mod_cast zeroSet_card_pos T
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
      positivity
    have hrTK_pos : 0 < rTK := by
      have hc : (0 : ℝ) < ((zeroSet (mapT ψ T)).card : ℝ) := by
        exact_mod_cast zeroSet_card_pos (mapT ψ T)
      have hKpos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
      positivity
    have hlog_le : Real.log (rT ^ (ℓ ^ (m + 1) * 2 ^ (m + 2))) ≤ Real.log rTK :=
      log_le_log (pow_pos hrT_pos _) hsub
    rw [log_pow] at hlog_le
    have hlogK : Real.log (Fintype.card K : ℝ) = (ℓ : ℝ) * Real.log (p : ℝ) := by
      rw [hcardK, Nat.cast_pow, log_pow]
    have hlogp : 0 < Real.log (p : ℝ) := by
      have h1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
      exact log_pos h1
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
    unfold AR
    rw [ZMod.card]
    change -Real.log rTK / Real.log (Fintype.card K : ℝ) ≤
      (2 : ℝ) ^ (m + 2) * (ℓ : ℝ) ^ m * (-Real.log rT / Real.log (p : ℝ))
    rw [hlogK]
    rw [div_le_iff₀ (mul_pos hℓ_pos hlogp)]
    have hcast : ((ℓ ^ (m + 1) * 2 ^ (m + 2) : ℕ) : ℝ) =
        (2 : ℝ) ^ (m + 2) * (ℓ : ℝ) ^ m * (ℓ : ℝ) := by
      push_cast; rw [pow_succ]; ring
    rw [hcast] at hlog_le
    have hsimp : (2 : ℝ) ^ (m + 2) * (ℓ : ℝ) ^ m * (-Real.log rT / Real.log (p : ℝ)) *
        ((ℓ : ℝ) * Real.log (p : ℝ)) =
        -((2 : ℝ) ^ (m + 2) * (ℓ : ℝ) ^ m * (ℓ : ℝ) * Real.log rT) := by
      field_simp [hlogp.ne']
    rw [hsimp]
    linarith
lemma exists_ext_degree (m : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ X : ℝ, 0 ≤ X →
      let ℓ := ⌈A * (1 + Real.log (1 + X))⌉₊
      1 ≤ ℓ ∧
      (2 : ℝ) * ((m + 2 : ℕ) : ℝ) *
        ((2 : ℝ) ^ (m + 2) * (1 + (2 : ℝ) ^ (m + 2) * (ℓ : ℝ) ^ m * X)) ^ (m + 1) <
      (2 : ℝ) ^ ℓ := by
  let K0 : ℝ := 2 * ((m + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * m + 4)) ^ (m + 1)
  have hK0_pos : 0 < K0 := by positivity
  let k : ℕ := m * (m + 1) + 1
  have hlog2 : 0 < Real.log 2 := log_pos (by norm_num)
  let c1 : ℝ := 2 * ((m + 1 : ℕ) : ℝ) / Real.log 2
  let c2 : ℝ := K0 * (Nat.factorial k : ℝ) * (2 / Real.log 2) ^ k + 1
  let A : ℝ := max 1 (max c1 c2)
  refine ⟨A, le_max_left _ _, fun X hX => ?_⟩
  set ℓ : ℕ := ⌈A * (1 + Real.log (1 + X))⌉₊
  have hlogX : 0 ≤ Real.log (1 + X) := log_nonneg (by linarith)
  have hA1 : 1 ≤ A := le_max_left _ _
  have hAc1 : c1 ≤ A := (le_max_left c1 c2).trans (le_max_right _ _)
  have hAc2 : c2 ≤ A := (le_max_right c1 c2).trans (le_max_right _ _)
  have hℓ_ge_real : A * (1 + Real.log (1 + X)) ≤ (ℓ : ℝ) := Nat.le_ceil _
  have hℓ_ge_1 : 1 ≤ ℓ := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) := by nlinarith
    exact_mod_cast this
  refine ⟨hℓ_ge_1, ?_⟩
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
  have hℓ_ge_1r : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_ge_1
  have hLHS :
      (2 : ℝ) * ((m + 2 : ℕ) : ℝ) *
        ((2 : ℝ) ^ (m + 2) * (1 + (2 : ℝ) ^ (m + 2) * (ℓ : ℝ) ^ m * X)) ^ (m + 1) ≤
      K0 * (ℓ : ℝ) ^ (m * (m + 1)) * (1 + X) ^ (m + 1) := by
    have hinner : (2 : ℝ) ^ (m + 2) * (1 + (2 : ℝ) ^ (m + 2) * (ℓ : ℝ) ^ m * X) ≤
        (2 : ℝ) ^ (2 * m + 4) * (ℓ : ℝ) ^ m * (1 + X) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 2) * (ℓ : ℝ) ^ m :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hℓ_ge_1r)
      have h2 : (2 : ℝ) ^ (m + 2) * (2 : ℝ) ^ (m + 2) = (2 : ℝ) ^ (2 * m + 4) := by
        rw [← pow_add]; congr 1; omega
      calc (2 : ℝ) ^ (m + 2) * (1 + (2 : ℝ) ^ (m + 2) * (ℓ : ℝ) ^ m * X)
          = (2 : ℝ) ^ (m + 2) * 1 + ((2 : ℝ) ^ (m + 2) * (2 : ℝ) ^ (m + 2)) * (ℓ : ℝ) ^ m * X := by ring
        _ ≤ (2 : ℝ) ^ (m + 2) * ((2 : ℝ) ^ (m + 2) * (ℓ : ℝ) ^ m) +
              (2 : ℝ) ^ (2 * m + 4) * (ℓ : ℝ) ^ m * X := by
            rw [h2]; gcongr
        _ = (2 : ℝ) ^ (2 * m + 4) * (ℓ : ℝ) ^ m * (1 + X) := by
            rw [← mul_assoc, h2]; ring
    have hpow := pow_le_pow_left₀ (by positivity) hinner (m + 1)
    calc (2 : ℝ) * ((m + 2 : ℕ) : ℝ) *
            ((2 : ℝ) ^ (m + 2) * (1 + (2 : ℝ) ^ (m + 2) * (ℓ : ℝ) ^ m * X)) ^ (m + 1)
        ≤ (2 : ℝ) * ((m + 2 : ℕ) : ℝ) *
            ((2 : ℝ) ^ (2 * m + 4) * (ℓ : ℝ) ^ m * (1 + X)) ^ (m + 1) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = K0 * (ℓ : ℝ) ^ (m * (m + 1)) * (1 + X) ^ (m + 1) := by
          dsimp only [K0]
          rw [mul_pow, mul_pow, ← pow_mul]
          ring
  have hpart1 : (1 + X) ^ (m + 1) ≤ Real.exp ((ℓ : ℝ) * Real.log 2 / 2) := by
    have hexp_eq : (1 + X) ^ (m + 1) = Real.exp (((m + 1 : ℕ) : ℝ) * Real.log (1 + X)) := by
      rw [← log_pow, Real.exp_log (by positivity)]
    rw [hexp_eq]
    apply Real.exp_le_exp.mpr
    have h1 : c1 * Real.log (1 + X) ≤ (ℓ : ℝ) := by
      have : c1 * Real.log (1 + X) ≤ A * (1 + Real.log (1 + X)) := by nlinarith
      exact this.trans hℓ_ge_real
    have h2 : c1 * Real.log (1 + X) * Real.log 2 = 2 * ((m + 1 : ℕ) : ℝ) * Real.log (1 + X) := by
      dsimp only [c1]; field_simp [hlog2.ne']
    nlinarith
  have hpart2 : K0 * (ℓ : ℝ) ^ (m * (m + 1)) < Real.exp ((ℓ : ℝ) * Real.log 2 / 2) := by
    have hpow_le := Real.pow_div_factorial_le_exp ((ℓ : ℝ) * Real.log 2 / 2) (by positivity) k
    have hℓ_gt : K0 * (Nat.factorial k : ℝ) * (2 / Real.log 2) ^ k < (ℓ : ℝ) := by
      have h1 : c2 ≤ (ℓ : ℝ) := by
        have : c2 ≤ A * (1 + Real.log (1 + X)) := by nlinarith
        exact this.trans hℓ_ge_real
      dsimp only [c2] at h1
      linarith
    have hfact_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hlt : K0 * (ℓ : ℝ) ^ (m * (m + 1)) <
        ((ℓ : ℝ) * Real.log 2 / 2) ^ k / (Nat.factorial k : ℝ) := by
      rw [lt_div_iff₀ hfact_pos]
      have hk_eq : ((ℓ : ℝ) * Real.log 2 / 2) ^ k =
          (ℓ : ℝ) * (ℓ : ℝ) ^ (m * (m + 1)) * (Real.log 2 / 2) ^ k := by
        dsimp only [k]
        rw [mul_div_assoc, mul_pow, pow_succ']
      rw [hk_eq]
      have hmul := mul_lt_mul_of_pos_right hℓ_gt
        (show (0 : ℝ) < (ℓ : ℝ) ^ (m * (m + 1)) * (Real.log 2 / 2) ^ k by positivity)
      have hcancel : (2 / Real.log 2) ^ k * (Real.log 2 / 2) ^ k = 1 := by
        rw [← mul_pow]
        have : (2 / Real.log 2) * (Real.log 2 / 2) = 1 := by field_simp [hlog2.ne']
        rw [this, one_pow]
      have hrew : K0 * (Nat.factorial k : ℝ) * (2 / Real.log 2) ^ k *
          ((ℓ : ℝ) ^ (m * (m + 1)) * (Real.log 2 / 2) ^ k) =
          K0 * (ℓ : ℝ) ^ (m * (m + 1)) * (Nat.factorial k : ℝ) := by
        calc K0 * (Nat.factorial k : ℝ) * (2 / Real.log 2) ^ k *
              ((ℓ : ℝ) ^ (m * (m + 1)) * (Real.log 2 / 2) ^ k)
            = K0 * (ℓ : ℝ) ^ (m * (m + 1)) * (Nat.factorial k : ℝ) *
                ((2 / Real.log 2) ^ k * (Real.log 2 / 2) ^ k) := by ring
          _ = K0 * (ℓ : ℝ) ^ (m * (m + 1)) * (Nat.factorial k : ℝ) := by rw [hcancel, mul_one]
      linarith
    exact lt_of_lt_of_le hlt hpow_le
  have h2pow : (2 : ℝ) ^ ℓ = Real.exp ((ℓ : ℝ) * Real.log 2 / 2) * Real.exp ((ℓ : ℝ) * Real.log 2 / 2) := by
    rw [← Real.exp_add]
    have hadd : (ℓ : ℝ) * Real.log 2 / 2 + (ℓ : ℝ) * Real.log 2 / 2 = (ℓ : ℝ) * Real.log 2 := by ring
    rw [hadd, ← log_pow, Real.exp_log (by positivity)]
  rw [h2pow]
  have hstrict : K0 * (ℓ : ℝ) ^ (m * (m + 1)) * (1 + X) ^ (m + 1) <
      Real.exp ((ℓ : ℝ) * Real.log 2 / 2) * Real.exp ((ℓ : ℝ) * Real.log 2 / 2) := by
    calc K0 * (ℓ : ℝ) ^ (m * (m + 1)) * (1 + X) ^ (m + 1)
        < Real.exp ((ℓ : ℝ) * Real.log 2 / 2) * (1 + X) ^ (m + 1) :=
          mul_lt_mul_of_pos_right hpart2 (by positivity)
      _ ≤ Real.exp ((ℓ : ℝ) * Real.log 2 / 2) * Real.exp ((ℓ : ℝ) * Real.log 2 / 2) :=
          mul_le_mul_of_nonneg_left hpart1 (Real.exp_pos _).le
  exact lt_of_le_of_lt hLHS hstrict
theorem theorem_1_zmod (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p n : ℕ} [Fact p.Prime] (T : Tensor (m + 1) n (ZMod p)),
      ∃ r : ℕ, (r : ℝ) ≤ C * (1 + AR T) ^ (m + 2) ∧ HasTensorPR T r := by
  obtain ⟨A, hA1, hA⟩ := exists_ext_degree m
  let C : ℝ := (2 : ℝ) ^ (2 * m + 4) * (A + 1) ^ (m + 1)
  refine ⟨C, by positivity, ?_⟩
  intro p n hp T
  have hAR0 : 0 ≤ AR T := AR_nonneg T
  obtain ⟨hℓ1, h2lt⟩ := hA (AR T) hAR0
  set ℓ : ℕ := ⌈A * (1 + Real.log (1 + AR T))⌉₊
  let K := GaloisField p ℓ
  let : Fintype K := Fintype.ofFinite K
  let ψ := algebraMap (ZMod p) K
  obtain ⟨hcardK, hPR_ext, hAR_ext⟩ := prop_8_2_galoisField hℓ1 T
  have hcard_gt :
      (2 : ℝ) * ((m + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ (m + 2) * (1 + AR (mapT ψ T))) ^ (m + 1) <
      (Fintype.card K : ℝ) := by
    have hAR_ext0 : 0 ≤ AR (mapT ψ T) := AR_nonneg _
    have h1 : (2 : ℝ) * ((m + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ (m + 2) * (1 + AR (mapT ψ T))) ^ (m + 1) ≤
        (2 : ℝ) * ((m + 2 : ℕ) : ℝ) *
          ((2 : ℝ) ^ (m + 2) * (1 + (2 : ℝ) ^ (m + 2) * (ℓ : ℝ) ^ m * AR T)) ^ (m + 1) := by
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (2 : ℝ) ^ ℓ ≤ (Fintype.card K : ℝ) := by
      rw [hcardK, Nat.cast_pow]
      exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp.out.two_le) ℓ
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2lt h2)
  obtain ⟨rK, hrK_le, hrK_pr⟩ := theorem_1_3 (mapT ψ T) hcard_gt
  refine ⟨ℓ * rK, ?_, hPR_ext rK hrK_pr⟩
  have hℓ_le : (ℓ : ℝ) ≤ (A + 1) * (1 + AR T) := by
    have hceil : (ℓ : ℝ) < A * (1 + Real.log (1 + AR T)) + 1 :=
      Nat.ceil_lt_add_one (by
        have : 0 ≤ Real.log (1 + AR T) := log_nonneg (by linarith)
        positivity)
    have hlog_le : Real.log (1 + AR T) ≤ AR T := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + AR T by linarith)
      linarith
    nlinarith
  have hrK_bound : ((ℓ * rK : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * m + 4) * (ℓ : ℝ) ^ (m + 1) * AR T := by
    push_cast
    calc (ℓ : ℝ) * (rK : ℝ)
        ≤ (ℓ : ℝ) * ((2 : ℝ) ^ (m + 2) * AR (mapT ψ T)) :=
          mul_le_mul_of_nonneg_left hrK_le (Nat.cast_nonneg _)
      _ ≤ (ℓ : ℝ) * ((2 : ℝ) ^ (m + 2) * ((2 : ℝ) ^ (m + 2) * (ℓ : ℝ) ^ m * AR T)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAR_ext (by positivity))
            (Nat.cast_nonneg _)
      _ = (2 : ℝ) ^ (2 * m + 4) * (ℓ : ℝ) ^ (m + 1) * AR T := by
          have h2 : (2 : ℝ) ^ (m + 2) * (2 : ℝ) ^ (m + 2) = (2 : ℝ) ^ (2 * m + 4) := by
            rw [← pow_add]; congr 1; omega
          have hℓp : (ℓ : ℝ) * (ℓ : ℝ) ^ m = (ℓ : ℝ) ^ (m + 1) := (pow_succ' _ _).symm
          calc (ℓ : ℝ) * ((2 : ℝ) ^ (m + 2) * ((2 : ℝ) ^ (m + 2) * (ℓ : ℝ) ^ m * AR T))
              = ((2 : ℝ) ^ (m + 2) * (2 : ℝ) ^ (m + 2)) * ((ℓ : ℝ) * (ℓ : ℝ) ^ m) * AR T := by ring
            _ = (2 : ℝ) ^ (2 * m + 4) * (ℓ : ℝ) ^ (m + 1) * AR T := by rw [h2, hℓp]
  calc ((ℓ * rK : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ (2 * m + 4) * (ℓ : ℝ) ^ (m + 1) * AR T := hrK_bound
    _ ≤ (2 : ℝ) ^ (2 * m + 4) * ((A + 1) * (1 + AR T)) ^ (m + 1) * (1 + AR T) := by
        have h1 : (ℓ : ℝ) ^ (m + 1) ≤ ((A + 1) * (1 + AR T)) ^ (m + 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hℓ_le _
        have h2 : (2 : ℝ) ^ (2 * m + 4) * (ℓ : ℝ) ^ (m + 1) * AR T ≤
            (2 : ℝ) ^ (2 * m + 4) * ((A + 1) * (1 + AR T)) ^ (m + 1) * AR T :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hAR0
        have h3 : (2 : ℝ) ^ (2 * m + 4) * ((A + 1) * (1 + AR T)) ^ (m + 1) * AR T ≤
            (2 : ℝ) ^ (2 * m + 4) * ((A + 1) * (1 + AR T)) ^ (m + 1) * (1 + AR T) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        exact h2.trans h3
    _ = C * (1 + AR T) ^ (m + 2) := by
        dsimp only [C]
        rw [mul_pow, pow_succ]
        ring
end FieldExtension
section PolarizationBridge
open OMA.S_mo_373935
noncomputable def polarTensor {p n : ℕ} (m : ℕ) (P : MvPolynomial (Fin n) (ZMod p)) :
    Tensor (m + 1) n (ZMod p) :=
  fun ⟨u, j⟩ =>
    polarize P (m + 2) (Fin.snoc (fun k : Fin (m + 1) => Pi.single (u k) (1 : ZMod p))
      (Pi.single j (1 : ZMod p)))
lemma polarize_eq_dotProduct_evalT {p n : ℕ} [hp : Fact p.Prime] {m : ℕ}
    {P : MvPolynomial (Fin n) (ZMod p)} (hdeg : P.totalDegree ≤ m + 2)
    (z : Fin (m + 2) → Fin n → ZMod p) :
    polarize P (m + 2) z =
      ∑ j : Fin n, evalT (polarTensor m P) (Fin.init z) j * z (Fin.last (m + 1)) j := by
  have hexp : ∀ {d : ℕ} (g : (Fin d → Fin n → ZMod p) → ZMod p),
      (∀ (i : Fin d) (y : Fin d → Fin n → ZMod p) (v w : Fin n → ZMod p),
        g (update y i (v + w)) = g (update y i v) + g (update y i w)) →
      (∀ (i : Fin d) (y : Fin d → Fin n → ZMod p) (c : ZMod p) (v : Fin n → ZMod p),
        g (update y i (c • v)) = c * g (update y i v)) →
      ∀ y : Fin d → Fin n → ZMod p,
        g y = ∑ u : Fin d → Fin n,
          g (fun k => Pi.single (u k) (1 : ZMod p)) * ∏ k : Fin d, y k (u k) := by
    intro d g hadd hsmul
    have hind : ∀ (r : ℕ) (hr : r ≤ d) (y : Fin d → Fin n → ZMod p),
        g y = ∑ u : Fin r → Fin n,
          g (fun k : Fin d => if h : k.1 < r then Pi.single (u ⟨k.1, h⟩) (1 : ZMod p) else y k) *
            ∏ k : Fin r, y ⟨k.1, by omega⟩ (u k) := by
      intro r hr
      induction r with
      | zero =>
        intro y
        have h1 : (∑ u : Fin 0 → Fin n,
            g (fun k : Fin d => if h : k.1 < 0 then Pi.single (u ⟨k.1, h⟩) (1 : ZMod p) else y k) *
              ∏ k : Fin 0, y ⟨k.1, by omega⟩ (u k)) = g y := by
          rw [sum_eq_single elim0]
          · simp
          · intro u _ hu; exact (hu (Subsingleton.elim _ _)).elim
          · intro h; exact (h (mem_univ _)).elim
        exact h1.symm
      | succ r ih =>
        intro y
        rw [ih (by omega) y]
        let i0 : Fin d := ⟨r, hr⟩
        have hstep_u : ∀ u : Fin r → Fin n,
            g (fun k : Fin d => if h : k.1 < r then Pi.single (u ⟨k.1, h⟩) (1 : ZMod p) else y k) =
            ∑ a : Fin n, y i0 a *
              g (fun k : Fin d => if h : k.1 < r + 1 then
                Pi.single ((Fin.snoc u a : Fin (r + 1) → Fin n) ⟨k.1, h⟩) (1 : ZMod p) else y k) := by
          intro u
          let base : Fin d → Fin n → ZMod p := fun k =>
            if h : k.1 < r then Pi.single (u ⟨k.1, h⟩) (1 : ZMod p) else y k
          have hsum_vec : ∀ (S : Finset (Fin n)) (v : Fin n → ZMod p),
              g (update base i0 (∑ a ∈ S, v a • Pi.single a (1 : ZMod p))) =
              ∑ a ∈ S, v a * g (update base i0 (Pi.single a (1 : ZMod p))) := by
            classical
            intro S v
            induction S using Finset.induction_on with
            | empty =>
              simp only [sum_empty]
              have h0 : g (update base i0 0) = 0 := by
                have := hsmul i0 base 0 0
                simpa using this
              exact h0
            | insert a S ha ihS =>
              rw [sum_insert ha, sum_insert ha, hadd, hsmul, ihS]
          have hvec : y i0 = ∑ a : Fin n, y i0 a • Pi.single a (1 : ZMod p) := by
            funext b
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
            rw [sum_eq_single b]
            · simp
            · intro a _ hne; simp [Ne.symm hne]
            · intro h; exact (h (mem_univ _)).elim
          have hbase_eq : base = update base i0 (y i0) := by
            funext k; by_cases hk : k = i0
            · subst hk; simp [base, i0]
            · simp [Function.update_of_ne hk]
          change g base = _
          conv_lhs => rw [hbase_eq, hvec, hsum_vec]
          refine sum_congr rfl fun a _ => ?_
          apply congrArg (y i0 a * ·)
          apply congrArg g
          funext k
          by_cases hk : k = i0
          · subst hk
            have hlt : i0.1 < r + 1 := by simp [i0]
            have hlast : (⟨i0.1, hlt⟩ : Fin (r + 1)) = Fin.last r := by apply Fin.ext; simp [i0]
            simp [hlt, hlast, snoc_last]
          · simp only [Function.update_of_ne hk, base]
            have hne : k.1 ≠ r := fun h => hk (Fin.ext h)
            by_cases hlt : k.1 < r
            · have hlt' : k.1 < r + 1 := by omega
              have hcs : (⟨k.1, hlt'⟩ : Fin (r + 1)) = (⟨k.1, hlt⟩ : Fin r).castSucc := rfl
              rw [dif_pos hlt, dif_pos hlt', hcs, snoc_castSucc]
            · have hnot' : ¬(k.1 < r + 1) := by omega
              rw [dif_neg hlt, dif_neg hnot']
        simp_rw [hstep_u, sum_mul]
        let e : (Fin r → Fin n) × Fin n ≃ (Fin (r + 1) → Fin n) :=
          { toFun := fun q => Fin.snoc q.1 q.2
            invFun := fun w => (Fin.init w, w (Fin.last r))
            left_inv := fun ⟨u, a⟩ => by ext <;> simp [Fin.init_snoc, snoc_last]
            right_inv := fun w => Fin.snoc_init_self w }
        have hprod_sum : (∑ u : Fin r → Fin n, ∑ a : Fin n,
            y i0 a * g (fun k : Fin d => if h : k.1 < r + 1 then
              Pi.single ((Fin.snoc u a : Fin (r + 1) → Fin n) ⟨k.1, h⟩) (1 : ZMod p) else y k) *
            ∏ k : Fin r, y ⟨k.1, by omega⟩ (u k)) =
          ∑ q : (Fin r → Fin n) × Fin n,
            y i0 q.2 * g (fun k : Fin d => if h : k.1 < r + 1 then
              Pi.single ((Fin.snoc q.1 q.2 : Fin (r + 1) → Fin n) ⟨k.1, h⟩) (1 : ZMod p) else y k) *
            ∏ k : Fin r, y ⟨k.1, by omega⟩ (q.1 k) :=
          (sum_prod_type (fun q : (Fin r → Fin n) × Fin n =>
            y i0 q.2 * g (fun k : Fin d => if h : k.1 < r + 1 then
              Pi.single ((Fin.snoc q.1 q.2 : Fin (r + 1) → Fin n) ⟨k.1, h⟩) (1 : ZMod p) else y k) *
            ∏ k : Fin r, y ⟨k.1, by omega⟩ (q.1 k))).symm
        rw [hprod_sum]
        refine sum_equiv e _ _ fun ⟨u, a⟩ => ?_
        simp only [e, coe_fn_mk]
        rw [Fin.prod_univ_castSucc]
        simp only [snoc_castSucc, snoc_last, Fin.val_castSucc, Fin.val_last, i0]
        ring
    intro y
    have h := hind d le_rfl y
    simpa using h
  have h1 := hexp (polarize P (m + 2))
    (fun i y v w => polarize_add_arg hdeg y i v w)
    (fun i y c v => polarize_smul_arg hdeg y i c v) z
  rw [h1]
  let e : (Fin (m + 1) → Fin n) × Fin n ≃ (Fin (m + 2) → Fin n) :=
    { toFun := fun q => Fin.snoc q.1 q.2
      invFun := fun u => (Fin.init u, u (Fin.last (m + 1)))
      left_inv := fun ⟨u, j⟩ => by ext <;> simp [Fin.init_snoc, snoc_last]
      right_inv := fun u => Fin.snoc_init_self u }
  rw [← sum_equiv e _ _ (fun _ => rfl), sum_prod_type, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [evalT, polarTensor, Fin.init, sum_mul]
  refine sum_congr rfl fun u _ => ?_
  simp only [e, coe_fn_mk]
  rw [Fin.prod_univ_castSucc]
  simp only [snoc_castSucc, snoc_last]
  have hsnoc : (fun k : Fin (m + 2) => (Pi.single ((Fin.snoc u j : Fin (m + 2) → Fin n) k) (1 : ZMod p) : Fin n → ZMod p)) =
      Fin.snoc (fun k : Fin (m + 1) => (Pi.single (u k) (1 : ZMod p) : Fin n → ZMod p))
        (Pi.single j (1 : ZMod p) : Fin n → ZMod p) := by
    funext k
    refine Fin.lastCases ?_ (fun t => ?_) k
    · simp [snoc_last]
    · simp [snoc_castSucc]
  rw [hsnoc]
  ring
lemma bias_polarize_eq_zeroSet_ratio {p n : ℕ} [hp : Fact p.Prime] {m : ℕ}
    {P : MvPolynomial (Fin n) (ZMod p)} (hdeg : P.totalDegree ≤ m + 2) :
    bias (polarize P (m + 2)) =
      ((zeroSet (polarTensor m P)).card : ℝ) / ((p : ℝ) ^ ((m + 1) * n)) := by
  classical
  let e : ((Fin (m + 1) → Fin n → ZMod p) × (Fin n → ZMod p)) ≃
      (Fin (m + 2) → Fin n → ZMod p) :=
    { toFun := fun q => Fin.snoc q.1 q.2
      invFun := fun z => (Fin.init z, z (Fin.last (m + 1)))
      left_inv := fun ⟨x, y⟩ => by ext <;> simp [Fin.init_snoc, snoc_last]
      right_inv := fun z => Fin.snoc_init_self z }
  rw [bias_eq_div, ← sum_equiv e _ _ (fun _ => rfl), sum_prod_type]
  have hinner : ∀ x : Fin (m + 1) → Fin n → ZMod p,
      ∑ y : Fin n → ZMod p, addChar p (polarize P (m + 2) (Fin.snoc x y)) =
      if evalT (polarTensor m P) x = 0 then (p : ℂ) ^ n else 0 := by
    intro x
    have hdot : ∀ y : Fin n → ZMod p,
        polarize P (m + 2) (Fin.snoc x y) = ∑ j : Fin n, evalT (polarTensor m P) x j * y j := by
      intro y
      rw [polarize_eq_dotProduct_evalT hdeg]
      simp [Fin.init_snoc, snoc_last]
    simp_rw [hdot]
    have hprod : ∑ y : Fin n → ZMod p, addChar p (∑ j : Fin n, evalT (polarTensor m P) x j * y j) =
        ∏ j : Fin n, ∑ a : ZMod p, addChar p (a * evalT (polarTensor m P) x j) := by
      rw [prod_sum]
      refine sum_congr rfl fun y _ => ?_
      have hprod_char : ∀ (S : Finset (Fin n)) (g : Fin n → ZMod p),
          addChar p (∑ j ∈ S, g j) = ∏ j ∈ S, addChar p (g j) := by
        intro S g
        induction S using Finset.induction_on with
        | empty => simp [addChar_zero]
        | insert a S ha ih =>
          rw [sum_insert ha, Finset.prod_insert ha, addChar_add, ih]
      rw [hprod_char]
      refine prod_congr rfl fun j _ => by rw [mul_comm]
    rw [hprod]
    simp_rw [sum_addChar_mul]
    by_cases hx : evalT (polarTensor m P) x = 0
    · rw [if_pos hx]
      simp [hx]
    · rw [if_neg hx]
      have hex : ∃ j : Fin n, evalT (polarTensor m P) x j ≠ 0 := by
        by_contra hall; push Not at hall; exact hx (funext hall)
      obtain ⟨j0, hj0⟩ := hex
      exact Finset.prod_eq_zero (mem_univ j0) (if_neg hj0)
  simp_rw [e, coe_fn_mk, hinner]
  rw [← sum_filter, sum_const, nsmul_eq_mul, norm_mul, norm_natCast,
    norm_pow, norm_natCast]
  have hcard_tot : (Fintype.card (Fin (m + 2) → Fin n → ZMod p) : ℝ) =
      (p : ℝ) ^ ((m + 1) * n) * (p : ℝ) ^ n := by
    have h1 : Fintype.card (Fin (m + 2) → Fin n → ZMod p) = p ^ ((m + 2) * n) := by
      simp [card_pi, ZMod.card, pow_mul, mul_comm]
    rw [h1, ← pow_add]; push_cast; congr 1; ring
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hcard_eq : (univ.filter (fun x : Fin (m + 1) → Fin n → ZMod p =>
      evalT (polarTensor m P) x = 0)).card = (zeroSet (polarTensor m P)).card := by
    congr 1; ext x; simp [zeroSet]
  rw [hcard_tot, hcard_eq]
  field_simp [hp_ne]
lemma hasRankAtMost_of_hasTensorPR_polar {p n m r : ℕ} [hp : Fact p.Prime]
    {P : MvPolynomial (Fin n) (ZMod p)} (hdeg : P.totalDegree ≤ m + 2) (hltp : m + 2 < p)
    (hPR : HasTensorPR (polarTensor m P) r) :
    HasRankAtMost P (m + 2) (2 * r + 1) := by
  obtain ⟨W, _, hW_deg, hdiag⟩ := polarize_diag hdeg
  have hW_lt : W.totalDegree < m + 2 := hW_deg (by omega)
  rcases hPR with ⟨f, hred, hf⟩
  have hfactor : ∀ t : Fin r, ∃ Q₁ Q₂ : MvPolynomial (Fin n) (ZMod p),
      Q₁.totalDegree < m + 2 ∧ Q₂.totalDegree < m + 2 ∧
      ∀ x : Fin n → ZMod p,
        ∑ j : Fin n, evalT (f t) (fun _ => x) j * x j =
        eval x Q₁ * eval x Q₂ := by
    intro t
    rcases hred t with ⟨S, hS, A, B, hEq⟩
    let Q₁ : MvPolynomial (Fin n) (ZMod p) :=
      ∑ v : S → Fin n, MvPolynomial.C (A v) * ∏ i : S, MvPolynomial.X (v i)
    let Q₂ : MvPolynomial (Fin n) (ZMod p) :=
      ∑ w : {i : Fin (m + 1) // i ∉ S} → Fin n, ∑ j : Fin n,
        MvPolynomial.C (B w j) * (∏ i : {i : Fin (m + 1) // i ∉ S}, MvPolynomial.X (w i)) *
          MvPolynomial.X j
    have hQ1_deg : Q₁.totalDegree < m + 2 := by
      refine lt_of_le_of_lt (b := S.card) ((totalDegree_finsetSum _ _).trans ?_) ?_
      · exact Finset.sup_le fun v _ =>
          (totalDegree_mul _ _).trans (by
            rw [totalDegree_C, zero_add]
            refine (totalDegree_finsetProd _ _).trans ?_
            calc ∑ i : S, (MvPolynomial.X (v i) : MvPolynomial (Fin n) (ZMod p)).totalDegree
                ≤ ∑ _i : S, 1 := sum_le_sum fun i _ => totalDegree_X_le _
              _ = S.card := by simp)
      · have hle : S.card ≤ m + 1 := by simpa using card_le_univ S
        omega
    have hQ2_deg : Q₂.totalDegree < m + 2 := by
      refine lt_of_le_of_lt (b := Fintype.card {i : Fin (m + 1) // i ∉ S} + 1)
        ((totalDegree_finsetSum _ _).trans ?_) ?_
      · exact Finset.sup_le fun w _ =>
          (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ =>
            (totalDegree_mul _ _).trans (Nat.add_le_add
              ((totalDegree_mul _ _).trans (by
                rw [totalDegree_C, zero_add]
                refine (totalDegree_finsetProd _ _).trans ?_
                calc ∑ i : {i : Fin (m + 1) // i ∉ S},
                      (MvPolynomial.X (w i) : MvPolynomial (Fin n) (ZMod p)).totalDegree
                    ≤ ∑ _i : {i : Fin (m + 1) // i ∉ S}, 1 :=
                      sum_le_sum fun i _ => totalDegree_X_le _
                  _ = Fintype.card {i : Fin (m + 1) // i ∉ S} := by simp))
              (totalDegree_X_le j)))
      · have hcompl : Fintype.card {i : Fin (m + 1) // i ∉ S} = m + 1 - S.card := by
          rw [card_subtype_compl, card_fin, card_coe]
        have hpos : 1 ≤ S.card := Finset.card_pos.mpr hS
        have hle : S.card ≤ m + 1 := by simpa using card_le_univ S
        omega
    refine ⟨Q₁, Q₂, hQ1_deg, hQ2_deg, fun x => ?_⟩
    classical
    let e : (S → Fin n) × ({i : Fin (m + 1) // i ∉ S} → Fin n) ≃ (Fin (m + 1) → Fin n) :=
      { toFun := fun ⟨v, w⟩ i => if h : i ∈ S then v ⟨i, h⟩ else w ⟨i, h⟩
        invFun := fun u => (fun i => u i.1, fun i => u i.1)
        left_inv := fun ⟨v, w⟩ => by
          apply Prod.ext
          · funext ⟨i, hi⟩; simp [hi]
          · funext ⟨i, hi⟩; simp [hi]
        right_inv := fun u => by
          funext i; by_cases h : i ∈ S <;> simp [h] }
    have hprod_split : ∀ (v : S → Fin n) (w : {i : Fin (m + 1) // i ∉ S} → Fin n),
        ∏ k : Fin (m + 1), x (e (v, w) k) =
        (∏ i : S, x (v i)) * (∏ i : {i : Fin (m + 1) // i ∉ S}, x (w i)) := by
      intro v w
      rw [← Finset.prod_filter_mul_prod_filter_not univ (fun k : Fin (m + 1) => k ∈ S)]
      congr 1
      · refine Finset.prod_bij (fun k hk => (⟨k, (mem_filter.mp hk).2⟩ : S)) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro a _ b _ h; exact congrArg Subtype.val h
        · intro a _; exact ⟨a.1, mem_filter.mpr ⟨mem_univ _, a.2⟩, rfl⟩
        · intro k hk; simp [e, (mem_filter.mp hk).2]
      · refine Finset.prod_bij (fun k hk => (⟨k, (mem_filter.mp hk).2⟩ : {i // i ∉ S}))
          ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro a _ b _ h; exact congrArg Subtype.val h
        · intro a _; exact ⟨a.1, mem_filter.mpr ⟨mem_univ _, a.2⟩, rfl⟩
        · intro k hk; simp [e, (mem_filter.mp hk).2]
    have hLHS : ∑ j : Fin n, evalT (f t) (fun _ => x) j * x j =
        (∑ v : S → Fin n, A v * ∏ i : S, x (v i)) *
        (∑ w : {i : Fin (m + 1) // i ∉ S} → Fin n, ∑ j : Fin n,
          B w j * (∏ i : {i : Fin (m + 1) // i ∉ S}, x (w i)) * x j) := by
      simp only [evalT, sum_mul]
      rw [sum_comm]
      rw [← sum_equiv e _ _ (fun _ => rfl), sum_prod_type]
      refine sum_congr rfl fun v _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun w _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [hEq (e (v, w)) j, hprod_split v w]
      have hv : (fun i : S => e (v, w) i.1) = v := by funext ⟨i, hi⟩; simp [e, hi]
      have hw : (fun i : {i : Fin (m + 1) // i ∉ S} => e (v, w) i.1) = w := by
        funext ⟨i, hi⟩; simp [e, hi]
      rw [hv, hw]
      ring
    rw [hLHS]
    simp [Q₁, Q₂, map_sum, map_mul, map_prod]
  choose Q₁ Q₂ hQ1_deg hQ2_deg hQ_eq using hfactor
  let Q : Fin (2 * r + 1) → MvPolynomial (Fin n) (ZMod p) := fun idx =>
    if h1 : idx.1 < r then Q₁ ⟨idx.1, h1⟩
    else if h2 : idx.1 < 2 * r then Q₂ ⟨idx.1 - r, by omega⟩
    else W
  have hfact_ne : ((m + 2).factorial : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have hprime := hp.out.dvd_factorial.mp hdvd
    omega
  let B : (Fin (2 * r + 1) → ZMod p) → ZMod p := fun v =>
    ((m + 2).factorial : ZMod p)⁻¹ *
      (∑ t : Fin r, v ⟨t.1, by omega⟩ * v ⟨r + t.1, by omega⟩ + v ⟨2 * r, by omega⟩)
  refine ⟨2 * r + 1, le_rfl, Q, B, ?_, ?_⟩
  · intro idx
    dsimp only [Q]
    split_ifs
    · exact hQ1_deg _
    · exact hQ2_deg _
    · exact hW_lt
  · intro x
    have hpol_x : polarize P (m + 2) (fun _ => x) =
        ∑ t : Fin r, eval x (Q₁ t) * eval x (Q₂ t) := by
      rw [polarize_eq_dotProduct_evalT hdeg]
      have hinit : Fin.init (fun _ : Fin (m + 2) => x) = fun _ => x := rfl
      rw [hinit, hf]
      have hsum_evalT : ∀ j : Fin n,
          evalT (∑ t : Fin r, f t) (fun _ => x) j = ∑ t : Fin r, evalT (f t) (fun _ => x) j := by
        intro j
        simp only [evalT, Finset.sum_apply, sum_mul]
        exact sum_comm
      simp_rw [hsum_evalT, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun t _ => hQ_eq t x
    have hdiag_x := hdiag x
    rw [hpol_x] at hdiag_x
    have hB_eval : B (fun i => eval x (Q i)) =
        ((m + 2).factorial : ZMod p)⁻¹ *
          (∑ t : Fin r, eval x (Q₁ t) * eval x (Q₂ t) +
            eval x W) := by
      dsimp only [B]
      congr 1; congr 1
      · refine sum_congr rfl fun t _ => ?_
        have h1 : Q ⟨t.1, by omega⟩ = Q₁ t := by
          dsimp only [Q]; rw [dif_pos t.2]
        have h2 : Q ⟨r + t.1, by omega⟩ = Q₂ t := by
          dsimp only [Q]
          have hn1 : ¬(r + t.1 < r) := by omega
          have hlt2 : r + t.1 < 2 * r := by omega
          rw [dif_neg hn1, dif_pos hlt2]
          congr 1; apply Fin.ext; simp
        rw [h1, h2]
      · have h3 : Q ⟨2 * r, by omega⟩ = W := by
          dsimp only [Q]
          have hn1 : ¬(2 * r < r) := by omega
          have hn2 : ¬(2 * r < 2 * r) := by omega
          rw [dif_neg hn1, dif_neg hn2]
        rw [h3]
    rw [hB_eval, ← hdiag_x, ← mul_assoc, inv_mul_cancel₀ hfact_ne, one_mul]
theorem polylog_rank_of_lt_prime {p d : ℕ} (hp : p.Prime) (hd2 : 2 ≤ d) (hdp : d < p) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    ∃ (R : ℝ → ℕ) (C : ℝ) (e : ℕ), 0 < C ∧
      (∀ δ : ℝ, 0 < δ → (R δ : ℝ) ≤ C * (1 + Real.log (max 1 δ⁻¹)) ^ e) ∧
      (∀ δ : ℝ, 0 < δ → ∀ n : ℕ, 0 < n →
        ∀ P : MvPolynomial (Fin n) (ZMod p), P.totalDegree = d →
          ¬HasRankAtMost P d (R δ) → IsEquidistributed P δ) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  set m : ℕ := d - 2
  have hd_eq : d = m + 2 := by omega
  obtain ⟨C0, hC0_pos, hMZ⟩ := theorem_1_zmod m
  have hlogp_pos : 0 < Real.log (p : ℝ) := by
    have h1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    exact log_pos h1
  let K_ar : ℝ := (2 : ℝ) ^ d * (1 + Real.log (p : ℝ) / Real.log (p : ℝ) + 1 / Real.log (p : ℝ))
  have hKar_ge : 1 ≤ K_ar := by
    dsimp only [K_ar]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    have h2 : (0 : ℝ) < 1 / Real.log (p : ℝ) := by positivity
    have h3 : Real.log (p : ℝ) / Real.log (p : ℝ) = 1 := div_self hlogp_pos.ne'
    rw [h3]; nlinarith
  let R : ℝ → ℕ := fun δ =>
    2 * ⌈C0 * (K_ar * (1 + Real.log (max 1 δ⁻¹))) ^ (m + 2)⌉₊ + 1
  let C : ℝ := 2 * C0 * K_ar ^ (m + 2) + 3
  refine ⟨R, C, m + 2, by positivity, ?_, ?_⟩
  ·
    intro δ _
    set z : ℝ := 1 + Real.log (max 1 δ⁻¹)
    have hz : 1 ≤ z := by
      dsimp only [z]; linarith [log_nonneg (le_max_left (1 : ℝ) δ⁻¹)]
    have hz_pow : 1 ≤ z ^ (m + 2) := one_le_pow₀ hz
    have hceil : (⌈C0 * (K_ar * z) ^ (m + 2)⌉₊ : ℝ) < C0 * (K_ar * z) ^ (m + 2) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hceil_le : (⌈C0 * (K_ar * z) ^ (m + 2)⌉₊ : ℝ) ≤ C0 * K_ar ^ (m + 2) * z ^ (m + 2) + 1 := by
      have hmul : C0 * (K_ar * z) ^ (m + 2) = C0 * K_ar ^ (m + 2) * z ^ (m + 2) := by
        rw [mul_pow]; ring
      linarith
    change ((2 * ⌈C0 * (K_ar * z) ^ (m + 2)⌉₊ + 1 : ℕ) : ℝ) ≤ C * z ^ (m + 2)
    dsimp only [C]
    push_cast
    nlinarith
  ·
    intro δ hδ n hn P hdeg hnot
    by_cases hge : (p : ℝ) ≤ δ
    · exact isEquidistributed_of_ge_p hn P hge
    · push Not at hge
      by_contra hnot_eq
      obtain ⟨c, hc_ne, hbias_ge⟩ := not_isEquidistributed_imp_exists_bias hn hδ hnot_eq
      let cP : MvPolynomial (Fin n) (ZMod p) := MvPolynomial.C c * P
      have hcP_deg : cP.totalDegree ≤ m + 2 := by
        rw [← hd_eq]
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add, hdeg]
      have hbias_cP : δ / (p : ℝ) ≤ bias (fun x : Fin n → ZMod p => eval x cP) :=
        hbias_ge.le
      have hpol_bias : (δ / (p : ℝ)) ^ (2 ^ (m + 2)) ≤ bias (polarize cP (m + 2)) := by
        have h1 := pow_le_pow_left₀ (by positivity) hbias_cP (2 ^ (m + 2))
        exact h1.trans (bias_pow_le_polarize hcP_deg)
      let T : Tensor (m + 1) n (ZMod p) := polarTensor m cP
      rw [bias_polarize_eq_zeroSet_ratio hcP_deg] at hpol_bias
      have hAR_le : 1 + AR T ≤ K_ar * (1 + Real.log (max 1 δ⁻¹)) := by
        have hδp_pos : 0 < δ / (p : ℝ) := by
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
          positivity
        have hlog := log_le_log (pow_pos hδp_pos _) hpol_bias
        rw [log_pow] at hlog
        have hAR_ub : AR T ≤ ((2 ^ (m + 2) : ℕ) : ℝ) * (- Real.log (δ / (p : ℝ))) / Real.log (p : ℝ) := by
          unfold AR
          rw [ZMod.card]
          exact div_le_div_of_nonneg_right (by linarith) hlogp_pos.le
        have hneg_log : - Real.log (δ / (p : ℝ)) ≤ Real.log (p : ℝ) + Real.log (max 1 δ⁻¹) := by
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
          rw [Real.log_div hδ.ne' hp_pos.ne']
          have hinv : - Real.log δ = Real.log δ⁻¹ := (Real.log_inv δ).symm
          have hle : Real.log δ⁻¹ ≤ Real.log (max 1 δ⁻¹) :=
            log_le_log (inv_pos.mpr hδ) (le_max_right _ _)
          linarith
        have hAR_ub2 : AR T ≤ (2 : ℝ) ^ d * (1 + Real.log (max 1 δ⁻¹) / Real.log (p : ℝ)) := by
          have h2eq : ((2 ^ (m + 2) : ℕ) : ℝ) = (2 : ℝ) ^ d := by rw [hd_eq]; push_cast; rfl
          rw [h2eq] at hAR_ub
          calc AR T ≤ (2 : ℝ) ^ d * (- Real.log (δ / (p : ℝ))) / Real.log (p : ℝ) := hAR_ub
            _ ≤ (2 : ℝ) ^ d * (Real.log (p : ℝ) + Real.log (max 1 δ⁻¹)) / Real.log (p : ℝ) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hneg_log (by positivity))
                  hlogp_pos.le
            _ = (2 : ℝ) ^ d * (1 + Real.log (max 1 δ⁻¹) / Real.log (p : ℝ)) := by
                field_simp [hlogp_pos.ne']
        have hlogmax : 0 ≤ Real.log (max 1 δ⁻¹) := log_nonneg (le_max_left _ _)
        have h2d_ge : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
        have hdiv_self : Real.log (p : ℝ) / Real.log (p : ℝ) = 1 := div_self hlogp_pos.ne'
        dsimp only [K_ar]
        rw [hdiv_self]
        have h1 : (2 : ℝ) ^ d * (1 + Real.log (max 1 δ⁻¹) / Real.log (p : ℝ)) + 1 ≤
            (2 : ℝ) ^ d * (1 + 1 + 1 / Real.log (p : ℝ)) * (1 + Real.log (max 1 δ⁻¹)) := by
          have hterm : Real.log (max 1 δ⁻¹) / Real.log (p : ℝ) =
              (1 / Real.log (p : ℝ)) * Real.log (max 1 δ⁻¹) := by ring
          rw [hterm]
          nlinarith [div_pos one_pos hlogp_pos]
        linarith
      obtain ⟨r, hr_le, hr_pr⟩ := hMZ T
      have hr_le_ceil : r ≤ ⌈C0 * (K_ar * (1 + Real.log (max 1 δ⁻¹))) ^ (m + 2)⌉₊ := by
        have hbound : (r : ℝ) ≤ C0 * (K_ar * (1 + Real.log (max 1 δ⁻¹))) ^ (m + 2) := by
          refine hr_le.trans (mul_le_mul_of_nonneg_left ?_ hC0_pos.le)
          exact pow_le_pow_left₀ (by linarith [AR_nonneg T]) hAR_le (m + 2)
        exact Nat.cast_le.mp (hbound.trans (Nat.le_ceil _))
      have hcP_rank : HasRankAtMost cP d (2 * r + 1) := by
        rw [hd_eq]
        exact hasRankAtMost_of_hasTensorPR_polar hcP_deg (by omega) hr_pr
      have hP_rank : HasRankAtMost P d (2 * r + 1) :=
        (hasRankAtMost_C_mul_iff hc_ne P).mp hcP_rank
      have hle_R : 2 * r + 1 ≤ R δ := by
        dsimp only [R]; omega
      exact hnot (OMA.R_mo_373935_R1.rank_mono hle_R hP_rank)
end PolarizationBridge
end Mo373935MZ
namespace Mo373935KL
open Mo373935
open OMA.S_mo_373935
section IteratedDerivatives
def DerIter {p n : ℕ} (P : MvPolynomial (Fin n) (ZMod p)) :
    ℕ → Set (MvPolynomial (Fin n) (ZMod p))
  | 0 => {P}
  | t + 1 => {q | ∃ r ∈ DerIter P t, ∃ a : Fin n → ZMod p, q = polyDeriv a r}
lemma polyDeriv_eq_zero_of_totalDegree_zero {K : Type*} [CommRing K] {n : ℕ}
    (a : Fin n → K) {P : MvPolynomial (Fin n) K} (h0 : P.totalDegree = 0) :
    polyDeriv a P = 0 := by
  have hC := totalDegree_eq_zero_iff_eq_C.mp h0
  rw [hC, polyDeriv]
  simp
lemma totalDegree_polyDeriv_lt {K : Type*} [CommRing K] {n : ℕ}
    (a : Fin n → K) {P : MvPolynomial (Fin n) K} (hpos : 1 ≤ P.totalDegree) :
    (polyDeriv a P).totalDegree < P.totalDegree := by
  have hle : P.totalDegree ≤ (P.totalDegree - 1) + 1 := by omega
  have h := totalDegree_polyDeriv_le a hle
  omega
lemma totalDegree_add_le_of_mem_DerIter {p n : ℕ} {P : MvPolynomial (Fin n) (ZMod p)} :
    ∀ {t : ℕ} {q : MvPolynomial (Fin n) (ZMod p)},
      q ∈ DerIter P t → 1 ≤ q.totalDegree → q.totalDegree + t ≤ P.totalDegree
  | 0, q, hq, _ => by
      simp only [DerIter, Set.mem_singleton_iff] at hq
      subst hq; simp
  | t + 1, q, hq, hpos => by
      rcases hq with ⟨r, hr, a, rfl⟩
      have hr_pos : 1 ≤ r.totalDegree := by
        by_contra h0
        have hr0 : r.totalDegree = 0 := by omega
        rw [polyDeriv_eq_zero_of_totalDegree_zero a hr0, totalDegree_zero] at hpos
        omega
      have hlt := totalDegree_polyDeriv_lt a hr_pos
      have ih := totalDegree_add_le_of_mem_DerIter hr hr_pos
      omega
lemma totalDegree_le_of_mem_DerIter {p n : ℕ} {P : MvPolynomial (Fin n) (ZMod p)} :
    ∀ {t : ℕ} {q : MvPolynomial (Fin n) (ZMod p)},
      q ∈ DerIter P t → q.totalDegree ≤ P.totalDegree
  | 0, q, hq => by
      simp only [DerIter, Set.mem_singleton_iff] at hq
      subst hq; exact le_rfl
  | t + 1, q, hq => by
      rcases hq with ⟨r, hr, a, rfl⟩
      have ih := totalDegree_le_of_mem_DerIter hr
      by_cases hr0 : r.totalDegree = 0
      · rw [polyDeriv_eq_zero_of_totalDegree_zero a hr0, totalDegree_zero]
        exact Nat.zero_le _
      · exact (totalDegree_polyDeriv_lt a (by omega)).le.trans ih
lemma eval_polyDeriv_polyDeriv {K : Type*} [CommRing K] {n : ℕ}
    (a b x : Fin n → K) (P : MvPolynomial (Fin n) K) :
    eval x (polyDeriv b (polyDeriv a P)) =
      eval x (polyDeriv (a + b) P) -
      eval x (polyDeriv b P) -
      eval x (polyDeriv a P) := by
  simp only [eval_polyDeriv]
  have h1 : x + b + a = x + (a + b) := by ext j; simp only [Pi.add_apply]; abel
  rw [h1]
  ring
lemma exists_linComb_der_of_mem_DerIter {p n : ℕ} {P : MvPolynomial (Fin n) (ZMod p)} :
    ∀ {t : ℕ} (_ : 1 ≤ t) {q : MvPolynomial (Fin n) (ZMod p)}, q ∈ DerIter P t →
      ∃ (k : ℕ) (_ : k ≤ 3 ^ t) (a : Fin k → Fin n → ZMod p) (c : Fin k → ZMod p),
        ∀ x : Fin n → ZMod p,
          eval x q = ∑ i : Fin k, c i * eval x (polyDeriv (a i) P)
  | 0, ht, _, _ => (Nat.not_succ_le_zero 0 ht).elim
  | 1, _, q, hq => by
      rcases hq with ⟨r, hr, v, rfl⟩
      simp only [DerIter, Set.mem_singleton_iff] at hr
      subst hr
      refine ⟨1, by norm_num, fun _ => v, fun _ => 1, fun x => by simp⟩
  | t + 2, _, q, hq => by
      rcases hq with ⟨r, hr, b, rfl⟩
      obtain ⟨k, hk, a, c, hr_eq⟩ := exists_linComb_der_of_mem_DerIter (Nat.succ_le_succ (Nat.zero_le t)) hr
      refine ⟨k + k + k, ?_,
        fun idx =>
          if h1 : idx.1 < k then a ⟨idx.1, h1⟩ + b
          else if h2 : idx.1 < k + k then b
          else a ⟨idx.1 - (k + k), by omega⟩,
        fun idx =>
          if h1 : idx.1 < k then c ⟨idx.1, h1⟩
          else if h2 : idx.1 < k + k then -c ⟨idx.1 - k, by omega⟩
          else -c ⟨idx.1 - (k + k), by omega⟩,
        fun x => ?_⟩
      · have : 3 ^ (t + 2) = 3 * 3 ^ (t + 1) := by rw [pow_succ']
        omega
      · rw [eval_polyDeriv, hr_eq (x + b), hr_eq x, ← sum_sub_distrib]
        have h1 : ∀ i : Fin k,
            c i * eval (x + b) (polyDeriv (a i) P) -
              c i * eval x (polyDeriv (a i) P) =
            c i * eval x (polyDeriv (a i + b) P) +
              (-c i) * eval x (polyDeriv b P) +
              (-c i) * eval x (polyDeriv (a i) P) := by
          intro i
          have hd := eval_polyDeriv_polyDeriv (a i) b x P
          rw [eval_polyDeriv] at hd
          linear_combination c i * hd
        simp_rw [h1, sum_add_distrib]
        rw [sum_univ_add, sum_univ_add]
        congr 1
        · congr 1
          · refine sum_congr rfl fun i _ => ?_
            simp [i.2]
          · refine sum_congr rfl fun i _ => ?_
            have hn1 : ¬(k + i.1 < k) := by omega
            have h2 : k + i.1 < k + k := by omega
            simp only [Fin.val_castAdd, Fin.val_natAdd, dif_neg hn1, dif_pos h2]
            have hsub : k + i.1 - k = i.1 := by omega
            simp [hsub]
        · refine sum_congr rfl fun i _ => ?_
          have hn1 : ¬(k + k + i.1 < k) := by omega
          have hn2 : ¬(k + k + i.1 < k + k) := by omega
          simp only [Fin.val_natAdd, dif_neg hn1, dif_neg hn2]
          have hsub : k + k + i.1 - (k + k) = i.1 := by omega
          simp [hsub]
end IteratedDerivatives
section Lemma10
lemma kl_lemma_10 {p n : ℕ} [hp : Fact p.Prime] (P : MvPolynomial (Fin n) (ZMod p))
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hbias : δ ≤ bias (fun x : Fin n → ZMod p => eval x P)) :
    ∃ (s : ℕ) (_ : s ≤ ⌈(p : ℝ) ^ 2 / (4 * ε * δ ^ 2)⌉₊ + 1)
      (a : Fin s → Fin n → ZMod p) (F : (Fin s → ZMod p) → ZMod p),
      ((univ.filter (fun x : Fin n → ZMod p =>
          F (fun t => eval x (polyDeriv (a t) P)) ≠ eval x P)).card : ℝ) ≤
        ε * (p : ℝ) ^ n := by
  classical
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hcard : (Fintype.card (Fin n → ZMod p) : ℝ) = (p : ℝ) ^ n := by
    simp [card_pi, ZMod.card]
  have hcardC : (Fintype.card (Fin n → ZMod p) : ℂ) = (p : ℂ) ^ n := by
    simp [card_pi, ZMod.card]
  have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := by positivity
  set s : ℕ := ⌈(p : ℝ) ^ 2 / (4 * ε * δ ^ 2)⌉₊ + 1
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hs_ge : (p : ℝ) ^ 2 / (4 * ε * δ ^ 2) ≤ (s : ℝ) := by
    have h1 : (p : ℝ) ^ 2 / (4 * ε * δ ^ 2) ≤ (⌈(p : ℝ) ^ 2 / (4 * ε * δ ^ 2)⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h2 : (⌈(p : ℝ) ^ 2 / (4 * ε * δ ^ 2)⌉₊ : ℝ) ≤ (s : ℝ) := by
      dsimp only [s]; push_cast; linarith
    exact h1.trans h2
  let μ : ℂ := ((p : ℂ) ^ n)⁻¹ * ∑ x : Fin n → ZMod p, addChar p (eval x P)
  have hμ_norm : δ ≤ ‖μ‖ := by
    have hEq : bias (fun x : Fin n → ZMod p => eval x P) = ‖μ‖ := by
      unfold bias; rw [hcardC]
    rw [← hEq]; exact hbias
  let zval : (Fin s → ZMod p) → ℂ := fun v => (s : ℂ)⁻¹ * ∑ t : Fin s, addChar p (-(v t))
  let F : (Fin s → ZMod p) → ZMod p := fun v =>
    if h : ∃ c : ZMod p, ‖zval v - addChar p c * starRingEnd ℂ μ‖ < (2 : ℝ) * δ / (p : ℝ)
    then Classical.choose h else 0
  have hF_correct : ∀ (v : Fin s → ZMod p) (c₀ : ZMod p),
      ‖zval v - addChar p c₀ * starRingEnd ℂ μ‖ < (2 : ℝ) * δ / (p : ℝ) → F v = c₀ := by
    intro v c₀ hlt
    have hex : ∃ c : ZMod p, ‖zval v - addChar p c * starRingEnd ℂ μ‖ < (2 : ℝ) * δ / (p : ℝ) :=
      ⟨c₀, hlt⟩
    have hFv : F v = Classical.choose hex := dif_pos hex
    rw [hFv]
    set c₁ := Classical.choose hex
    have hc₁ : ‖zval v - addChar p c₁ * starRingEnd ℂ μ‖ < (2 : ℝ) * δ / (p : ℝ) :=
      Classical.choose_spec hex
    by_contra hne
    have hsep : (4 : ℝ) * δ / (p : ℝ) ≤
        ‖addChar p c₁ * starRingEnd ℂ μ - addChar p c₀ * starRingEnd ℂ μ‖ := by
      have hfac : addChar p c₁ * starRingEnd ℂ μ - addChar p c₀ * starRingEnd ℂ μ =
          addChar p c₀ * (addChar p (c₁ - c₀) - 1) * starRingEnd ℂ μ := by
        have hadd : addChar p c₀ * addChar p (c₁ - c₀) = addChar p c₁ := by
          rw [← addChar_add]; congr 1; ring
        calc addChar p c₁ * starRingEnd ℂ μ - addChar p c₀ * starRingEnd ℂ μ
            = (addChar p c₀ * addChar p (c₁ - c₀) - addChar p c₀) * starRingEnd ℂ μ := by
              rw [hadd]; ring
          _ = addChar p c₀ * (addChar p (c₁ - c₀) - 1) * starRingEnd ℂ μ := by ring
      rw [hfac, norm_mul, norm_mul, norm_addChar, one_mul, Complex.norm_conj]
      have hge1 : (4 : ℝ) / (p : ℝ) ≤ ‖addChar p (c₁ - c₀) - 1‖ :=
        norm_addChar_sub_one_ge (sub_ne_zero.mpr hne)
      have h4 : (4 : ℝ) * δ / (p : ℝ) = ((4 : ℝ) / (p : ℝ)) * δ := by ring
      rw [h4]
      exact mul_le_mul hge1 hμ_norm hδ.le (norm_nonneg _)
    have htri : ‖addChar p c₁ * starRingEnd ℂ μ - addChar p c₀ * starRingEnd ℂ μ‖ ≤
        ‖zval v - addChar p c₀ * starRingEnd ℂ μ‖ + ‖zval v - addChar p c₁ * starRingEnd ℂ μ‖ := by
      have hsub : addChar p c₁ * starRingEnd ℂ μ - addChar p c₀ * starRingEnd ℂ μ =
          (zval v - addChar p c₀ * starRingEnd ℂ μ) - (zval v - addChar p c₁ * starRingEnd ℂ μ) := by
        ring
      rw [hsub]
      exact norm_sub_le _ _
    have h24 : (2 : ℝ) * δ / (p : ℝ) + (2 : ℝ) * δ / (p : ℝ) = (4 : ℝ) * δ / (p : ℝ) := by ring
    linarith
  have hvar : ∀ x : Fin n → ZMod p,
      ((Fintype.card (Fin s → Fin n → ZMod p) : ℝ)⁻¹ *
        ∑ a : Fin s → Fin n → ZMod p,
          ‖zval (fun t => eval x (polyDeriv (a t) P)) -
            addChar p (eval x P) * starRingEnd ℂ μ‖ ^ 2) ≤ (s : ℝ)⁻¹ := by
    intro x
    let g : (Fin n → ZMod p) → ℂ := fun y =>
      addChar p (-eval x (polyDeriv y P)) -
        addChar p (eval x P) * starRingEnd ℂ μ
    have hg_mean : ∑ y : Fin n → ZMod p, g y = 0 := by
      have h1 : ∑ y : Fin n → ZMod p, addChar p (-eval x (polyDeriv y P)) =
          (p : ℂ) ^ n * (addChar p (eval x P) * starRingEnd ℂ μ) := by
        have hstep : ∀ y : Fin n → ZMod p,
            addChar p (-eval x (polyDeriv y P)) =
            addChar p (eval x P) * starRingEnd ℂ (addChar p (eval (x + y) P)) := by
          intro y
          rw [eval_polyDeriv, neg_sub, addChar_sub]
        simp_rw [hstep, ← mul_sum, ← map_sum]
        have hshift : ∑ y : Fin n → ZMod p, addChar p (eval (x + y) P) =
            ∑ z : Fin n → ZMod p, addChar p (eval z P) :=
          sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
        rw [hshift]
        dsimp only [μ]
        rw [map_mul, map_inv₀, map_pow, Complex.conj_natCast]
        have hpnC : (p : ℂ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
        field_simp [hpnC]
      simp only [g, sum_sub_distrib, h1, sum_const, card_univ,
        nsmul_eq_mul, hcardC, sub_self]
    have hg_sq : ∑ y : Fin n → ZMod p, ‖g y‖ ^ 2 ≤ (p : ℝ) ^ n := by
      have hC : ((∑ y : Fin n → ZMod p, ‖g y‖ ^ 2 : ℝ) : ℂ) =
          (p : ℂ) ^ n * (1 - ((‖μ‖ ^ 2 : ℝ) : ℂ)) := by
        have hterm : ∀ y : Fin n → ZMod p, ((‖g y‖ ^ 2 : ℝ) : ℂ) =
            1 - addChar p (-eval x (polyDeriv y P)) *
                  starRingEnd ℂ (addChar p (eval x P) * starRingEnd ℂ μ) -
                starRingEnd ℂ (addChar p (-eval x (polyDeriv y P))) *
                  (addChar p (eval x P) * starRingEnd ℂ μ) +
                ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
          intro y
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
          dsimp only [g]
          rw [map_sub, sub_mul, mul_sub, mul_sub]
          have h1 : addChar p (-eval x (polyDeriv y P)) *
              starRingEnd ℂ (addChar p (-eval x (polyDeriv y P))) = 1 := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_addChar]; norm_num
          have h2 : (addChar p (eval x P) * starRingEnd ℂ μ) *
              starRingEnd ℂ (addChar p (eval x P) * starRingEnd ℂ μ) =
              ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, norm_addChar, one_mul,
              Complex.norm_conj]
          rw [h1, h2]
          ring
        rw [ofReal_sum]
        simp_rw [hterm, sum_add_distrib, sum_sub_distrib]
        have hsum1 : ∑ y : Fin n → ZMod p, addChar p (-eval x (polyDeriv y P)) =
            (p : ℂ) ^ n * (addChar p (eval x P) * starRingEnd ℂ μ) := by
          have := hg_mean
          simp only [g, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
            hcardC, sub_eq_zero] at this
          exact this
        have hsum2 : ∑ y : Fin n → ZMod p,
            starRingEnd ℂ (addChar p (-eval x (polyDeriv y P))) =
            (p : ℂ) ^ n * starRingEnd ℂ (addChar p (eval x P) * starRingEnd ℂ μ) := by
          rw [← map_sum, hsum1, map_mul, map_pow, Complex.conj_natCast]
        simp_rw [← sum_mul, hsum1, hsum2, sum_const, card_univ, nsmul_eq_mul,
          hcardC, mul_one]
        have h2 : (addChar p (eval x P) * starRingEnd ℂ μ) *
            starRingEnd ℂ (addChar p (eval x P) * starRingEnd ℂ μ) =
            ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, norm_addChar, one_mul,
            Complex.norm_conj]
        have h3 : starRingEnd ℂ (addChar p (eval x P) * starRingEnd ℂ μ) *
            (addChar p (eval x P) * starRingEnd ℂ μ) = ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, h2]
        calc (p : ℂ) ^ n -
              (p : ℂ) ^ n * (addChar p (eval x P) * starRingEnd ℂ μ) *
                starRingEnd ℂ (addChar p (eval x P) * starRingEnd ℂ μ) -
              (p : ℂ) ^ n * starRingEnd ℂ (addChar p (eval x P) * starRingEnd ℂ μ) *
                (addChar p (eval x P) * starRingEnd ℂ μ) +
              (p : ℂ) ^ n * ((‖μ‖ ^ 2 : ℝ) : ℂ)
            = (p : ℂ) ^ n - (p : ℂ) ^ n * ((‖μ‖ ^ 2 : ℝ) : ℂ) -
              (p : ℂ) ^ n * ((‖μ‖ ^ 2 : ℝ) : ℂ) + (p : ℂ) ^ n * ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
              rw [mul_assoc, h2, mul_assoc, h3]
          _ = (p : ℂ) ^ n * (1 - ((‖μ‖ ^ 2 : ℝ) : ℂ)) := by ring
      have hre := congrArg Complex.re hC
      simp only [ofReal_re] at hre
      have hR : ((p : ℂ) ^ n * (1 - ((‖μ‖ ^ 2 : ℝ) : ℂ))).re = (p : ℝ) ^ n * (1 - ‖μ‖ ^ 2) := by
        have : ((p : ℂ) ^ n * (1 - ((‖μ‖ ^ 2 : ℝ) : ℂ))) =
            (((p : ℝ) ^ n * (1 - ‖μ‖ ^ 2) : ℝ) : ℂ) := by push_cast; ring
        rw [this, ofReal_re]
      rw [hR] at hre
      rw [hre]
      nlinarith [sq_nonneg ‖μ‖]
    have hdiff : ∀ a : Fin s → Fin n → ZMod p,
        zval (fun t => eval x (polyDeriv (a t) P)) -
          addChar p (eval x P) * starRingEnd ℂ μ =
        (s : ℂ)⁻¹ * ∑ t : Fin s, g (a t) := by
      intro a
      dsimp only [zval, g]
      rw [sum_sub_distrib, sum_const, card_univ, card_fin,
        nsmul_eq_mul, mul_sub]
      have hsC : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      field_simp [hsC]
    have hsum_sqC :
        ((∑ a : Fin s → Fin n → ZMod p, ‖∑ t : Fin s, g (a t)‖ ^ 2 : ℝ) : ℂ) =
        ∑ t₁ : Fin s, ∑ t₂ : Fin s,
          ∑ a : Fin s → Fin n → ZMod p, g (a t₁) * starRingEnd ℂ (g (a t₂)) := by
      rw [ofReal_sum]
      have h1 : ∀ a : Fin s → Fin n → ZMod p,
          ((‖∑ t : Fin s, g (a t)‖ ^ 2 : ℝ) : ℂ) =
          ∑ t₁ : Fin s, ∑ t₂ : Fin s, g (a t₁) * starRingEnd ℂ (g (a t₂)) := by
        intro a
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul]
        refine sum_congr rfl fun t₁ _ => mul_sum _ _ _
      simp_rw [h1]
      rw [sum_comm]
      refine sum_congr rfl fun t₁ _ => sum_comm
    have hcross : ∀ t₁ t₂ : Fin s, t₁ ≠ t₂ →
        ∑ a : Fin s → Fin n → ZMod p, g (a t₁) * starRingEnd ℂ (g (a t₂)) = 0 := by
      intro t₁ t₂ hne
      let e : ((Fin n → ZMod p) × ({t : Fin s // t ≠ t₁} → Fin n → ZMod p)) ≃
          (Fin s → Fin n → ZMod p) :=
        { toFun := fun ⟨v, r⟩ t => if h : t = t₁ then v else r ⟨t, h⟩
          invFun := fun a => (a t₁, fun t => a t.1)
          left_inv := fun ⟨v, r⟩ => by
            apply Prod.ext
            · simp
            · funext ⟨t, ht⟩; simp [ht]
          right_inv := fun a => by funext t; by_cases h : t = t₁ <;> simp [h] }
      rw [← sum_equiv e _ _ (fun _ => rfl), sum_prod_type, sum_comm]
      refine sum_eq_zero fun r _ => ?_
      have hpt : ∀ v : Fin n → ZMod p,
          g (e (v, r) t₁) * starRingEnd ℂ (g (e (v, r) t₂)) =
          g v * starRingEnd ℂ (g (r ⟨t₂, hne.symm⟩)) := by
        intro v; simp [e, hne.symm]
      simp_rw [hpt, ← sum_mul, hg_mean, zero_mul]
    have hdiag : ∀ t₁ : Fin s,
        ∑ a : Fin s → Fin n → ZMod p, g (a t₁) * starRingEnd ℂ (g (a t₁)) =
        (((Fintype.card ({t : Fin s // t ≠ t₁} → Fin n → ZMod p) : ℝ) *
          ∑ y : Fin n → ZMod p, ‖g y‖ ^ 2 : ℝ) : ℂ) := by
      intro t₁
      let e : ((Fin n → ZMod p) × ({t : Fin s // t ≠ t₁} → Fin n → ZMod p)) ≃
          (Fin s → Fin n → ZMod p) :=
        { toFun := fun ⟨v, r⟩ t => if h : t = t₁ then v else r ⟨t, h⟩
          invFun := fun a => (a t₁, fun t => a t.1)
          left_inv := fun ⟨v, r⟩ => by
            apply Prod.ext
            · simp
            · funext ⟨t, ht⟩; simp [ht]
          right_inv := fun a => by funext t; by_cases h : t = t₁ <;> simp [h] }
      rw [← sum_equiv e _ _ (fun _ => rfl), sum_prod_type]
      have hpt : ∀ v : Fin n → ZMod p,
          ∑ r : {t : Fin s // t ≠ t₁} → Fin n → ZMod p,
            g (e (v, r) t₁) * starRingEnd ℂ (g (e (v, r) t₁)) =
          (Fintype.card ({t : Fin s // t ≠ t₁} → Fin n → ZMod p) : ℂ) * ((‖g v‖ ^ 2 : ℝ) : ℂ) := by
        intro v
        have h1 : ∀ r : {t : Fin s // t ≠ t₁} → Fin n → ZMod p,
            g (e (v, r) t₁) * starRingEnd ℂ (g (e (v, r) t₁)) = ((‖g v‖ ^ 2 : ℝ) : ℂ) := by
          intro r
          simp only [e, coe_fn_mk, dite_true, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp_rw [h1, sum_const, card_univ, nsmul_eq_mul]
      simp_rw [hpt, ← mul_sum]
      rw [Complex.ofReal_mul, ofReal_natCast, ofReal_sum]
    have hsum_sqR :
        ∑ a : Fin s → Fin n → ZMod p, ‖∑ t : Fin s, g (a t)‖ ^ 2 ≤
        (s : ℝ) * (Fintype.card (Fin s → Fin n → ZMod p) : ℝ) := by
      have hcollapse :
          ((∑ a : Fin s → Fin n → ZMod p, ‖∑ t : Fin s, g (a t)‖ ^ 2 : ℝ) : ℂ) =
          ∑ t₁ : Fin s,
            (((Fintype.card ({t : Fin s // t ≠ t₁} → Fin n → ZMod p) : ℝ) *
              ∑ y : Fin n → ZMod p, ‖g y‖ ^ 2 : ℝ) : ℂ) := by
        rw [hsum_sqC]
        refine sum_congr rfl fun t₁ _ => ?_
        rw [sum_eq_single t₁]
        · exact hdiag t₁
        · intro t₂ _ hne; exact hcross t₁ t₂ (Ne.symm hne)
        · intro h; exact (h (mem_univ _)).elim
      have hre := congrArg Complex.re hcollapse
      simp only [ofReal_re, Complex.re_sum] at hre
      rw [hre]
      have hcard_split : ∀ t₁ : Fin s,
          (Fintype.card ({t : Fin s // t ≠ t₁} → Fin n → ZMod p) : ℝ) * (p : ℝ) ^ n =
          (Fintype.card (Fin s → Fin n → ZMod p) : ℝ) := by
        intro t₁
        let e : ((Fin n → ZMod p) × ({t : Fin s // t ≠ t₁} → Fin n → ZMod p)) ≃
            (Fin s → Fin n → ZMod p) :=
          { toFun := fun ⟨v, r⟩ t => if h : t = t₁ then v else r ⟨t, h⟩
            invFun := fun a => (a t₁, fun t => a t.1)
            left_inv := fun ⟨v, r⟩ => by
              apply Prod.ext
              · simp
              · funext ⟨t, ht⟩; simp [ht]
            right_inv := fun a => by funext t; by_cases h : t = t₁ <;> simp [h] }
        rw [← card_congr e, card_prod, Nat.cast_mul, hcard, mul_comm]
      calc ∑ t₁ : Fin s,
              (Fintype.card ({t : Fin s // t ≠ t₁} → Fin n → ZMod p) : ℝ) *
                ∑ y : Fin n → ZMod p, ‖g y‖ ^ 2
          ≤ ∑ t₁ : Fin s,
              (Fintype.card ({t : Fin s // t ≠ t₁} → Fin n → ZMod p) : ℝ) * (p : ℝ) ^ n :=
            sum_le_sum fun t₁ _ =>
              mul_le_mul_of_nonneg_left hg_sq (Nat.cast_nonneg _)
        _ = ∑ _t₁ : Fin s, (Fintype.card (Fin s → Fin n → ZMod p) : ℝ) :=
            sum_congr rfl fun t₁ _ => hcard_split t₁
        _ = (s : ℝ) * (Fintype.card (Fin s → Fin n → ZMod p) : ℝ) := by simp
    have hrew : ∀ a : Fin s → Fin n → ZMod p,
        ‖zval (fun t => eval x (polyDeriv (a t) P)) -
          addChar p (eval x P) * starRingEnd ℂ μ‖ ^ 2 =
        ((s : ℝ) ^ 2)⁻¹ * ‖∑ t : Fin s, g (a t)‖ ^ 2 := by
      intro a
      rw [hdiff a, norm_mul, norm_inv, norm_natCast, mul_pow, inv_pow]
    simp_rw [hrew, ← mul_sum]
    have hcardS_pos : (0 : ℝ) < (Fintype.card (Fin s → Fin n → ZMod p) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Fin s → Fin n → ZMod p)
    calc (Fintype.card (Fin s → Fin n → ZMod p) : ℝ)⁻¹ *
            (((s : ℝ) ^ 2)⁻¹ * ∑ a : Fin s → Fin n → ZMod p, ‖∑ t : Fin s, g (a t)‖ ^ 2)
        ≤ (Fintype.card (Fin s → Fin n → ZMod p) : ℝ)⁻¹ *
            (((s : ℝ) ^ 2)⁻¹ * ((s : ℝ) * (Fintype.card (Fin s → Fin n → ZMod p) : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_sqR (by positivity))
            (by positivity)
      _ = (s : ℝ)⁻¹ := by field_simp [hs_pos.ne', hcardS_pos.ne']
  have havg_err :
      (Fintype.card (Fin s → Fin n → ZMod p) : ℝ)⁻¹ *
        ∑ a : Fin s → Fin n → ZMod p,
          ((univ.filter (fun x : Fin n → ZMod p =>
            F (fun t => eval x (polyDeriv (a t) P)) ≠ eval x P)).card : ℝ) ≤
      ε * (p : ℝ) ^ n := by
    have hcheb : ∀ x : Fin n → ZMod p,
        (Fintype.card (Fin s → Fin n → ZMod p) : ℝ)⁻¹ *
          ((univ.filter (fun a : Fin s → Fin n → ZMod p =>
            F (fun t => eval x (polyDeriv (a t) P)) ≠ eval x P)).card : ℝ) ≤
        ε := by
      intro x
      have hthr_pos : (0 : ℝ) < ((2 : ℝ) * δ / (p : ℝ)) ^ 2 := by positivity
      have hmark : ((2 : ℝ) * δ / (p : ℝ)) ^ 2 *
          ((univ.filter (fun a : Fin s → Fin n → ZMod p =>
            F (fun t => eval x (polyDeriv (a t) P)) ≠ eval x P)).card : ℝ) ≤
          ∑ a : Fin s → Fin n → ZMod p,
            ‖zval (fun t => eval x (polyDeriv (a t) P)) -
              addChar p (eval x P) * starRingEnd ℂ μ‖ ^ 2 := by
        calc ((2 : ℝ) * δ / (p : ℝ)) ^ 2 *
              ((univ.filter (fun a : Fin s → Fin n → ZMod p =>
                F (fun t => eval x (polyDeriv (a t) P)) ≠ eval x P)).card : ℝ)
            = ∑ a : Fin s → Fin n → ZMod p,
                if F (fun t => eval x (polyDeriv (a t) P)) ≠ eval x P
                then ((2 : ℝ) * δ / (p : ℝ)) ^ 2 else 0 := by
              rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ a : Fin s → Fin n → ZMod p,
                ‖zval (fun t => eval x (polyDeriv (a t) P)) -
                  addChar p (eval x P) * starRingEnd ℂ μ‖ ^ 2 := by
              refine sum_le_sum fun a _ => ?_
              split_ifs with hbad
              · have hge : (2 : ℝ) * δ / (p : ℝ) ≤
                    ‖zval (fun t => eval x (polyDeriv (a t) P)) -
                      addChar p (eval x P) * starRingEnd ℂ μ‖ := by
                  by_contra hlt
                  push Not at hlt
                  exact hbad (hF_correct _ _ hlt)
                exact pow_le_pow_left₀ (by positivity) hge 2
              · exact sq_nonneg _
      have hcardS_pos : (0 : ℝ) < (Fintype.card (Fin s → Fin n → ZMod p) : ℝ) := by
        exact_mod_cast Fintype.card_pos (α := Fin s → Fin n → ZMod p)
      have h1 : ((2 : ℝ) * δ / (p : ℝ)) ^ 2 *
          ((Fintype.card (Fin s → Fin n → ZMod p) : ℝ)⁻¹ *
            ((univ.filter (fun a : Fin s → Fin n → ZMod p =>
              F (fun t => eval x (polyDeriv (a t) P)) ≠ eval x P)).card : ℝ)) ≤
          (s : ℝ)⁻¹ := by
        calc ((2 : ℝ) * δ / (p : ℝ)) ^ 2 *
              ((Fintype.card (Fin s → Fin n → ZMod p) : ℝ)⁻¹ *
                ((univ.filter (fun a : Fin s → Fin n → ZMod p =>
                  F (fun t => eval x (polyDeriv (a t) P)) ≠ eval x P)).card : ℝ))
            = (Fintype.card (Fin s → Fin n → ZMod p) : ℝ)⁻¹ *
                (((2 : ℝ) * δ / (p : ℝ)) ^ 2 *
                  ((univ.filter (fun a : Fin s → Fin n → ZMod p =>
                    F (fun t => eval x (polyDeriv (a t) P)) ≠ eval x P)).card : ℝ)) := by
              ring
          _ ≤ (Fintype.card (Fin s → Fin n → ZMod p) : ℝ)⁻¹ *
                ∑ a : Fin s → Fin n → ZMod p,
                  ‖zval (fun t => eval x (polyDeriv (a t) P)) -
                    addChar p (eval x P) * starRingEnd ℂ μ‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hmark (by positivity)
          _ ≤ (s : ℝ)⁻¹ := hvar x
      have h2 : (s : ℝ)⁻¹ ≤ ((2 : ℝ) * δ / (p : ℝ)) ^ 2 * ε := by
        have hs_mul : (p : ℝ) ^ 2 ≤ 4 * ε * δ ^ 2 * (s : ℝ) := by
          have := (div_le_iff₀ (show (0 : ℝ) < 4 * ε * δ ^ 2 by positivity)).mp hs_ge
          linarith
        rw [inv_le_iff_one_le_mul₀ hs_pos]
        have hEq : ((2 : ℝ) * δ / (p : ℝ)) ^ 2 * ε * (s : ℝ) =
            (4 * ε * δ ^ 2 * (s : ℝ)) / (p : ℝ) ^ 2 := by
          field_simp [hp_pos.ne']; ring
        rw [hEq, one_le_div (by positivity)]
        exact hs_mul
      nlinarith
    have hswap :
        ∑ a : Fin s → Fin n → ZMod p,
          ((univ.filter (fun x : Fin n → ZMod p =>
            F (fun t => eval x (polyDeriv (a t) P)) ≠ eval x P)).card : ℝ) =
        ∑ x : Fin n → ZMod p,
          ((univ.filter (fun a : Fin s → Fin n → ZMod p =>
            F (fun t => eval x (polyDeriv (a t) P)) ≠ eval x P)).card : ℝ) := by
      have hL : ∀ a : Fin s → Fin n → ZMod p,
          ((univ.filter (fun x : Fin n → ZMod p =>
            F (fun t => eval x (polyDeriv (a t) P)) ≠ eval x P)).card : ℝ) =
          ∑ x : Fin n → ZMod p,
            if F (fun t => eval x (polyDeriv (a t) P)) ≠ eval x P
            then (1 : ℝ) else 0 := fun a => by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have hR : ∀ x : Fin n → ZMod p,
          ((univ.filter (fun a : Fin s → Fin n → ZMod p =>
            F (fun t => eval x (polyDeriv (a t) P)) ≠ eval x P)).card : ℝ) =
          ∑ a : Fin s → Fin n → ZMod p,
            if F (fun t => eval x (polyDeriv (a t) P)) ≠ eval x P
            then (1 : ℝ) else 0 := fun x => by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      simp_rw [hL, hR]
      exact sum_comm
    rw [hswap, mul_sum]
    calc ∑ x : Fin n → ZMod p,
            (Fintype.card (Fin s → Fin n → ZMod p) : ℝ)⁻¹ *
              ((univ.filter (fun a : Fin s → Fin n → ZMod p =>
                F (fun t => eval x (polyDeriv (a t) P)) ≠ eval x P)).card : ℝ)
        ≤ ∑ _x : Fin n → ZMod p, ε := sum_le_sum fun x _ => hcheb x
      _ = ε * (p : ℝ) ^ n := by
          rw [sum_const, card_univ, nsmul_eq_mul, hcard, mul_comm]
  have hex_a : ∃ a : Fin s → Fin n → ZMod p,
      ((univ.filter (fun x : Fin n → ZMod p =>
        F (fun t => eval x (polyDeriv (a t) P)) ≠ eval x P)).card : ℝ) ≤
      ε * (p : ℝ) ^ n := by
    by_contra hall
    push Not at hall
    have hcardS_pos : (0 : ℝ) < (Fintype.card (Fin s → Fin n → ZMod p) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Fin s → Fin n → ZMod p)
    have hlt := sum_lt_sum_of_nonempty
      (Finset.univ_nonempty (α := Fin s → Fin n → ZMod p)) (fun a _ => hall a)
    have hmul := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hcardS_pos)
    rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hcardS_pos.ne', one_mul] at hmul
    linarith
  obtain ⟨a, ha⟩ := hex_a
  exact ⟨s, le_rfl, a, F, ha⟩
end Lemma10
section StrongRegularity
def vecSum {p n k : ℕ} (y : Fin k → Fin n → ZMod p) (I : Finset (Fin k)) : Fin n → ZMod p :=
  ∑ t ∈ I, y t
lemma vecSum_empty {p n k : ℕ} (y : Fin k → Fin n → ZMod p) : vecSum y ∅ = 0 := by
  simp [vecSum]
def prec {p n m : ℕ} (g : Fin m → MvPolynomial (Fin n) (ZMod p)) (j i : Fin m) : Prop :=
  (g j).totalDegree < (g i).totalDegree ∨
    ((g j).totalDegree = (g i).totalDegree ∧ j.1 < i.1)
lemma prec_irrefl {p n m : ℕ} (g : Fin m → MvPolynomial (Fin n) (ZMod p)) (i : Fin m) :
    ¬prec g i i := by
  unfold prec; omega
lemma prec_trans {p n m : ℕ} (g : Fin m → MvPolynomial (Fin n) (ZMod p)) {a b c : Fin m}
    (hab : prec g a b) (hbc : prec g b c) : prec g a c := by
  unfold prec at *
  omega
lemma deg_le_of_prec {p n m : ℕ} (g : Fin m → MvPolynomial (Fin n) (ZMod p)) {j i : Fin m}
    (h : prec g j i) : (g j).totalDegree ≤ (g i).totalDegree := by
  unfold prec at h; omega
def IsPreStrongReg {p n m : ℕ} (g : Fin m → MvPolynomial (Fin n) (ZMod p)) (Δ : Fin m → ℕ) : Prop :=
  (∀ i : Fin m, 1 ≤ Δ i ∧ Δ i ≤ (g i).totalDegree) ∧
  (∀ (k : ℕ) (i : Fin m) (I : Finset (Fin k)), Δ i < I.card →
    ∀ (x x' : Fin n → ZMod p) (y y' : Fin k → Fin n → ZMod p),
      (∀ (j : Fin m) (J : Finset (Fin k)),
        J ⊆ I → (J.card < I.card ∨ (J.card = I.card ∧ prec g j i)) →
        eval (x + vecSum y J) (g j) =
        eval (x' + vecSum y' J) (g j)) →
      eval (x + vecSum y I) (g i) =
      eval (x' + vecSum y' I) (g i))
def IsStrongReg {p n m : ℕ} (ℱ : ℕ → ℕ)
    (g : Fin m → MvPolynomial (Fin n) (ZMod p)) (Δ : Fin m → ℕ) : Prop :=
  IsPreStrongReg g Δ ∧
  (∀ (r : ℕ) (i₀ : Fin m) (I₀ : Finset (Fin r)), I₀.card ≤ Δ i₀ →
    ∀ (T : ℕ), T ≤ ℱ m →
    ∀ (h : Fin T → MvPolynomial (Fin n) (ZMod p)),
    (∀ α : Fin T, ∃ (j : Fin m) (a : Fin n → ZMod p),
      (g j).totalDegree ≤ (g i₀).totalDegree ∧ h α = polyDeriv a (g j)) →
    ¬(∀ (x x' : Fin n → ZMod p) (y y' : Fin r → Fin n → ZMod p),
        (∀ (j : Fin m) (J : Finset (Fin r)),
          J ⊆ I₀ → (J.card < I₀.card ∨ (J.card = I₀.card ∧ prec g j i₀)) →
          eval (x + vecSum y J) (g j) =
          eval (x' + vecSum y' J) (g j)) →
        (∀ (α : Fin T) (J : Finset (Fin r)), J ⊆ I₀ →
          eval (x + vecSum y J) (h α) =
          eval (x' + vecSum y' J) (h α)) →
        eval (x + vecSum y I₀) (g i₀) =
        eval (x' + vecSum y' I₀) (g i₀)))
def Refines {p n m m' : ℕ}
    (g' : Fin m' → MvPolynomial (Fin n) (ZMod p))
    (g : Fin m → MvPolynomial (Fin n) (ZMod p)) : Prop :=
  ∀ x x' : Fin n → ZMod p,
    (∀ j : Fin m', eval x (g' j) = eval x' (g' j)) →
    (∀ i : Fin m, eval x (g i) = eval x' (g i))
lemma Refines.refl {p n m : ℕ} (g : Fin m → MvPolynomial (Fin n) (ZMod p)) : Refines g g :=
  fun _ _ h => h
lemma Refines.trans {p n m₁ m₂ m₃ : ℕ}
    {g₃ : Fin m₃ → MvPolynomial (Fin n) (ZMod p)}
    {g₂ : Fin m₂ → MvPolynomial (Fin n) (ZMod p)}
    {g₁ : Fin m₁ → MvPolynomial (Fin n) (ZMod p)}
    (h₃₂ : Refines g₃ g₂) (h₂₁ : Refines g₂ g₁) : Refines g₃ g₁ :=
  fun x x' h => h₂₁ x x' (h₃₂ x x' h)
lemma eval_eq_of_totalDegree_lt_card {p n k : ℕ} (Q : MvPolynomial (Fin n) (ZMod p))
    (I : Finset (Fin k)) (hdeg : Q.totalDegree < I.card)
    (x x' : Fin n → ZMod p) (y y' : Fin k → Fin n → ZMod p)
    (hsub : ∀ J : Finset (Fin k), J ⊆ I → J.card < I.card →
      eval (x + vecSum y J) Q = eval (x' + vecSum y' J) Q) :
    eval (x + vecSum y I) Q = eval (x' + vecSum y' I) Q := by
  classical
  set r := I.card
  have hr : 1 ≤ r := by omega
  obtain ⟨e⟩ : Nonempty (Fin r ≃ I) := ⟨(equivFinOfCardEq (card_coe I)).symm⟩
  have hdeg' : Q.totalDegree ≤ r - 1 := by omega
  have hr_eq : (r - 1) + 1 = r := by omega
  let e' : Fin ((r - 1) + 1) ≃ I := (finCongr hr_eq).trans e
  have hz1 := iterFinDiff_eq_zero Q hdeg' x (fun t => y (e' t).1)
  have hz2 := iterFinDiff_eq_zero Q hdeg' x' (fun t => y' (e' t).1)
  rw [← add_sum_erase _ _ (mem_univ univ)] at hz1 hz2
  have hsum_eq :
      ∑ S ∈ (univ : Finset (Finset (Fin ((r - 1) + 1)))).erase univ,
        (-1 : ZMod p) ^ S.card * eval (x + ∑ t ∈ S, y (e' t).1) Q =
      ∑ S ∈ (univ : Finset (Finset (Fin ((r - 1) + 1)))).erase univ,
        (-1 : ZMod p) ^ S.card * eval (x' + ∑ t ∈ S, y' (e' t).1) Q := by
    refine sum_congr rfl fun S hS => ?_
    congr 1
    let J : Finset (Fin k) := S.image (fun t => (e' t).1)
    have hJ_sub : J ⊆ I := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨t, _, rfl⟩
      exact (e' t).2
    have hJ_card : J.card = S.card :=
      card_image_of_injective S fun t₁ t₂ h => e'.injective (Subtype.ext h)
    have hS_lt : S.card < r := by
      have hne : S ≠ univ := ne_of_mem_erase hS
      have hlt : S.card < (univ : Finset (Fin ((r - 1) + 1))).card :=
        card_lt_card (ssubset_univ_iff.mpr hne)
      simpa [hr_eq] using hlt
    have hsum1 : ∑ t ∈ S, y (e' t).1 = vecSum y J := by
      unfold vecSum
      exact (sum_image fun t₁ _ t₂ _ h => e'.injective (Subtype.ext h)).symm
    have hsum2 : ∑ t ∈ S, y' (e' t).1 = vecSum y' J := by
      unfold vecSum
      exact (sum_image fun t₁ _ t₂ _ h => e'.injective (Subtype.ext h)).symm
    rw [hsum1, hsum2]
    exact hsub J hJ_sub (by omega)
  have huniv1 : ∑ t : Fin ((r - 1) + 1), y (e' t).1 = vecSum y I := by
    unfold vecSum
    rw [← sum_coe_sort I]
    exact sum_equiv e' _ _ (fun _ => rfl)
  have huniv2 : ∑ t : Fin ((r - 1) + 1), y' (e' t).1 = vecSum y' I := by
    unfold vecSum
    rw [← sum_coe_sort I]
    exact sum_equiv e' _ _ (fun _ => rfl)
  rw [huniv1] at hz1
  rw [huniv2] at hz2
  have hmul : (-1 : ZMod p) ^ (univ : Finset (Fin ((r - 1) + 1))).card *
        eval (x + vecSum y I) Q =
      (-1 : ZMod p) ^ (univ : Finset (Fin ((r - 1) + 1))).card *
        eval (x' + vecSum y' I) Q := by
    linear_combination hz1 - hz2 - hsum_eq
  have hsq : (-1 : ZMod p) ^ (univ : Finset (Fin ((r - 1) + 1))).card *
      (-1 : ZMod p) ^ (univ : Finset (Fin ((r - 1) + 1))).card = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc eval (x + vecSum y I) Q
      = ((-1 : ZMod p) ^ (univ : Finset (Fin ((r - 1) + 1))).card *
          (-1 : ZMod p) ^ (univ : Finset (Fin ((r - 1) + 1))).card) *
          eval (x + vecSum y I) Q := by rw [hsq, one_mul]
    _ = (-1 : ZMod p) ^ (univ : Finset (Fin ((r - 1) + 1))).card *
          ((-1 : ZMod p) ^ (univ : Finset (Fin ((r - 1) + 1))).card *
            eval (x + vecSum y I) Q) := by ring
    _ = (-1 : ZMod p) ^ (univ : Finset (Fin ((r - 1) + 1))).card *
          ((-1 : ZMod p) ^ (univ : Finset (Fin ((r - 1) + 1))).card *
            eval (x' + vecSum y' I) Q) := by rw [hmul]
    _ = ((-1 : ZMod p) ^ (univ : Finset (Fin ((r - 1) + 1))).card *
          (-1 : ZMod p) ^ (univ : Finset (Fin ((r - 1) + 1))).card) *
          eval (x' + vecSum y' I) Q := by ring
    _ = eval (x' + vecSum y' I) Q := by rw [hsq, one_mul]
lemma kl_lemma_6 {p n m k : ℕ}
    {g : Fin m → MvPolynomial (Fin n) (ZMod p)} {Δ : Fin m → ℕ}
    (hpre : IsPreStrongReg g Δ)
    (x x' : Fin n → ZMod p) (y y' : Fin k → Fin n → ZMod p)
    (hagree : ∀ (j : Fin m) (J : Finset (Fin k)), J.card ≤ Δ j →
      eval (x + vecSum y J) (g j) = eval (x' + vecSum y' J) (g j)) :
    ∀ (i : Fin m) (I : Finset (Fin k)),
      eval (x + vecSum y I) (g i) = eval (x' + vecSum y' I) (g i) := by
  have hmain : ∀ (c : ℕ) (d : ℕ) (idx : ℕ) (i : Fin m) (I : Finset (Fin k)),
      I.card = c → (g i).totalDegree = d → i.1 = idx →
      eval (x + vecSum y I) (g i) = eval (x' + vecSum y' I) (g i) := by
    intro c
    induction c using Nat.strong_induction_on with
    | h c ihc =>
      intro d
      induction d using Nat.strong_induction_on with
      | h d ihd =>
        intro idx
        induction idx using Nat.strong_induction_on with
        | h idx ihidx =>
          intro i I hIc hgd hiidx
          by_cases hle : I.card ≤ Δ i
          · exact hagree i I hle
          · push Not at hle
            refine hpre.2 k i I hle x x' y y' fun j J _ hcond => ?_
            rcases hcond with hlt | ⟨heq, hprec⟩
            · exact ihc J.card (by omega) (g j).totalDegree j.1 j J rfl rfl rfl
            · rcases hprec with hdlt | ⟨hdeq, hilt⟩
              · exact ihd (g j).totalDegree (by omega) j.1 j J (heq.trans hIc) rfl rfl
              · exact ihidx j.1 (by omega) j J (heq.trans hIc) (hdeq.trans hgd) rfl
  intro i I
  exact hmain I.card (g i).totalDegree i.1 i I rfl rfl rfl
def colexLtD : ∀ {D : ℕ}, (Fin (D + 1) → ℕ) → (Fin (D + 1) → ℕ) → Prop
  | 0, u, v => u 0 < v 0
  | _ + 1, u, v =>
      u (Fin.last _) < v (Fin.last _) ∨
      (u (Fin.last _) = v (Fin.last _) ∧ colexLtD (Fin.init u) (Fin.init v))
lemma wf_colexLtD : ∀ {D : ℕ}, WellFounded (@colexLtD D)
  | 0 => InvImage.wf (fun v : Fin 1 → ℕ => v 0) Nat.lt_wfRel.wf
  | D + 1 => by
      have hprod : WellFounded (Prod.Lex (· < ·) (@colexLtD D)) :=
        WellFounded.prod_lex Nat.lt_wfRel.wf (wf_colexLtD (D := D))
      have hinv : WellFounded (InvImage (Prod.Lex (· < ·) (@colexLtD D))
          (fun v : Fin (D + 2) → ℕ => (v (Fin.last (D + 1)), Fin.init v))) :=
        InvImage.wf _ hprod
      refine Subrelation.wf (fun {u v} huv => ?_) hinv
      rcases huv with hlt | ⟨heq, hinit⟩
      · exact Prod.Lex.left _ _ hlt
      · change Prod.Lex (· < ·) (@colexLtD D) (u (Fin.last (D + 1)), Fin.init u)
          (v (Fin.last (D + 1)), Fin.init v)
        rw [heq]
        exact Prod.Lex.right _ hinit
def prof (D : ℕ) {p n m : ℕ} (g : Fin m → MvPolynomial (Fin n) (ZMod p)) (Δ : Fin m → ℕ) :
    Fin (D + 1) → ℕ :=
  fun d => ∑ i ∈ univ.filter (fun i : Fin m => (g i).totalDegree = d.1), Δ i
lemma card_le_sum_prof {p n m D : ℕ}
    {g : Fin m → MvPolynomial (Fin n) (ZMod p)} {Δ : Fin m → ℕ}
    (h1 : ∀ i : Fin m, 1 ≤ Δ i) (hD : ∀ i : Fin m, (g i).totalDegree ≤ D) :
    m ≤ ∑ d : Fin (D + 1), prof D g Δ d := by
  classical
  have hsum : ∑ d : Fin (D + 1), prof D g Δ d = ∑ i : Fin m, Δ i := by
    unfold prof
    have hrew : ∀ d : Fin (D + 1),
        ∑ i ∈ univ.filter (fun i : Fin m => (g i).totalDegree = d.1), Δ i =
        ∑ i : Fin m, if (g i).totalDegree = d.1 then Δ i else 0 := fun d => by
      rw [← sum_filter]
    simp_rw [hrew]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single (⟨(g i).totalDegree, Nat.lt_succ_of_le (hD i)⟩ : Fin (D + 1))]
    · simp
    · intro d _ hne
      have hnv : (g i).totalDegree ≠ d.1 := fun h => hne (Fin.ext h.symm)
      simp [hnv]
    · intro h; exact (h (mem_univ _)).elim
  rw [hsum]
  calc m = ∑ _i : Fin m, 1 := by simp
    _ ≤ ∑ i : Fin m, Δ i := sum_le_sum fun i _ => h1 i
def boundBox (D B : ℕ) : Finset (Fin (D + 1) → ℕ) :=
  Fintype.piFinset fun _ : Fin (D + 1) => Finset.range (B + 1)
lemma mem_boundBox {D B : ℕ} {v : Fin (D + 1) → ℕ} :
    v ∈ boundBox D B ↔ ∀ d : Fin (D + 1), v d ≤ B := by
  simp [boundBox, Fintype.mem_piFinset, mem_range]
noncomputable def nextProfiles (D : ℕ) (ℱ : ℕ → ℕ) (v : Fin (D + 1) → ℕ) :
    Finset (Fin (D + 1) → ℕ) := by
  classical
  exact (boundBox D (univ.sup v + ℱ (∑ j : Fin (D + 1), v j) * D)).filter
    (fun v' => colexLtD v' v)
noncomputable def regBound (D : ℕ) (ℱ : ℕ → ℕ) : (Fin (D + 1) → ℕ) → ℕ :=
  WellFounded.fix (wf_colexLtD (D := D)) fun v rec =>
    max (∑ j : Fin (D + 1), v j)
      ((nextProfiles D ℱ v).attach.sup fun v' =>
        rec v'.1 (by
          classical
          exact (mem_filter.mp v'.2).2))
lemma sum_le_regBound (D : ℕ) (ℱ : ℕ → ℕ) (v : Fin (D + 1) → ℕ) :
    ∑ j : Fin (D + 1), v j ≤ regBound D ℱ v := by
  rw [regBound, WellFounded.fix_eq]
  exact le_max_left _ _
lemma regBound_le_of_mem_nextProfiles (D : ℕ) (ℱ : ℕ → ℕ) {v v' : Fin (D + 1) → ℕ}
    (hv' : v' ∈ nextProfiles D ℱ v) :
    regBound D ℱ v' ≤ regBound D ℱ v := by
  conv_rhs => rw [regBound, WellFounded.fix_eq]
  refine le_trans ?_ (le_max_right _ _)
  exact Finset.le_sup (f := fun w : {w // w ∈ nextProfiles D ℱ v} => regBound D ℱ w.1)
    (mem_attach _ ⟨v', hv'⟩)
lemma colexLtD_of_drop_at : ∀ {D : ℕ} {u v : Fin (D + 1) → ℕ} (d₀ : Fin (D + 1)),
    u d₀ < v d₀ → (∀ d : Fin (D + 1), d₀.1 < d.1 → u d = v d) → colexLtD u v
  | 0, u, v, d₀, hlt, _ => by
      fin_cases d₀; exact hlt
  | D + 1, u, v, d₀, hlt, heq => by
      refine Fin.lastCases ?_ (fun d₀' => ?_) d₀ hlt heq
      · intro hlt _; exact Or.inl hlt
      · intro hlt heq
        right
        refine ⟨heq (Fin.last (D + 1)) d₀'.2, ?_⟩
        exact colexLtD_of_drop_at d₀' hlt (fun d hd => heq d.castSucc hd)
lemma strongReg_step {p n m D : ℕ} {P : MvPolynomial (Fin n) (ZMod p)}
    {ℱ : ℕ → ℕ} (hℱ_mono : Monotone ℱ)
    {g : Fin m → MvPolynomial (Fin n) (ZMod p)} {Δ : Fin m → ℕ}
    (hpre : IsPreStrongReg g Δ)
    (hD : ∀ i : Fin m, (g i).totalDegree ≤ D)
    (hDer : ∀ i : Fin m, ∃ t : ℕ, 1 ≤ t ∧ g i ∈ DerIter P t)
    (hnot : ¬IsStrongReg ℱ g Δ) :
    ∃ (m' : ℕ) (g' : Fin m' → MvPolynomial (Fin n) (ZMod p)) (Δ' : Fin m' → ℕ),
      IsPreStrongReg g' Δ' ∧
      Refines g' g ∧
      (∀ i : Fin m', (g' i).totalDegree ≤ D) ∧
      (∀ i : Fin m', ∃ t : ℕ, 1 ≤ t ∧ g' i ∈ DerIter P t) ∧
      prof D g' Δ' ∈ nextProfiles D ℱ (prof D g Δ) := by
  classical
  have hfail : ∃ (r : ℕ) (i₀ : Fin m) (I₀ : Finset (Fin r)), I₀.card ≤ Δ i₀ ∧
      ∃ (T : ℕ), T ≤ ℱ m ∧
      ∃ (h : Fin T → MvPolynomial (Fin n) (ZMod p)),
        (∀ α : Fin T, ∃ (j : Fin m) (a : Fin n → ZMod p),
          (g j).totalDegree ≤ (g i₀).totalDegree ∧ h α = polyDeriv a (g j)) ∧
        (∀ (x x' : Fin n → ZMod p) (y y' : Fin r → Fin n → ZMod p),
          (∀ (j : Fin m) (J : Finset (Fin r)),
            J ⊆ I₀ → (J.card < I₀.card ∨ (J.card = I₀.card ∧ prec g j i₀)) →
            eval (x + vecSum y J) (g j) =
            eval (x' + vecSum y' J) (g j)) →
          (∀ (α : Fin T) (J : Finset (Fin r)), J ⊆ I₀ →
            eval (x + vecSum y J) (h α) =
            eval (x' + vecSum y' J) (h α)) →
          eval (x + vecSum y I₀) (g i₀) =
          eval (x' + vecSum y' I₀) (g i₀)) := by
    unfold IsStrongReg at hnot
    push Not at hnot
    exact hnot hpre
  rcases hfail with ⟨r, i₀, I₀, hI₀_le, T, hT_le, h, hh_der, hwit⟩
  have hh_lt : ∀ α : Fin T, (h α).totalDegree < (g i₀).totalDegree := by
    intro α
    rcases hh_der α with ⟨j, a, hj_le, heq⟩
    rw [heq]
    have hj_pos : 1 ≤ (g j).totalDegree := le_trans (hpre.1 j).1 (hpre.1 j).2
    exact lt_of_lt_of_le (totalDegree_polyDeriv_lt a hj_pos) hj_le
  have hh_Der : ∀ α : Fin T, ∃ t : ℕ, 1 ≤ t ∧ h α ∈ DerIter P t := by
    intro α
    rcases hh_der α with ⟨j, a, _, heq⟩
    rw [heq]
    rcases hDer j with ⟨t, ht, hgj⟩
    exact ⟨t + 1, by omega, ⟨g j, hgj, a, rfl⟩⟩
  let nonConst : Finset (Fin T) := univ.filter (fun α : Fin T => 1 ≤ (h α).totalDegree)
  set T' : ℕ := nonConst.card
  have hT'_le : T' ≤ T := by
    simpa [T', nonConst] using card_filter_le (univ : Finset (Fin T))
      (fun α : Fin T => 1 ≤ (h α).totalDegree)
  let eT' : Fin T' ≃ nonConst := (equivFinOfCardEq (card_coe nonConst)).symm
  let h' : Fin T' → MvPolynomial (Fin n) (ZMod p) := fun β => h (eT' β).1
  have hh'_pos : ∀ β : Fin T', 1 ≤ (h' β).totalDegree := fun β =>
    (mem_filter.mp (eT' β).2).2
  have hh'_lt : ∀ β : Fin T', (h' β).totalDegree < (g i₀).totalDegree := fun β =>
    hh_lt (eT' β).1
  have hwit' : ∀ (x x' : Fin n → ZMod p) (y y' : Fin r → Fin n → ZMod p),
      (∀ (j : Fin m) (J : Finset (Fin r)),
        J ⊆ I₀ → (J.card < I₀.card ∨ (J.card = I₀.card ∧ prec g j i₀)) →
        eval (x + vecSum y J) (g j) =
        eval (x' + vecSum y' J) (g j)) →
      (∀ (β : Fin T') (J : Finset (Fin r)), J ⊆ I₀ →
        eval (x + vecSum y J) (h' β) =
        eval (x' + vecSum y' J) (h' β)) →
      eval (x + vecSum y I₀) (g i₀) =
      eval (x' + vecSum y' I₀) (g i₀) := by
    intro x x' y y' hg hh'
    refine hwit x x' y y' hg fun α J hJ => ?_
    by_cases h1 : 1 ≤ (h α).totalDegree
    · have hmem : α ∈ nonConst := mem_filter.mpr ⟨mem_univ _, h1⟩
      have hEq : h' (eT'.symm ⟨α, hmem⟩) = h α := by
        dsimp only [h']; rw [eT'.apply_symm_apply]
      rw [← hEq]
      exact hh' (eT'.symm ⟨α, hmem⟩) J hJ
    · have h0 : (h α).totalDegree = 0 := by omega
      rw [totalDegree_eq_zero_iff_eq_C.mp h0]
      simp
  have hm_le : m ≤ ∑ j : Fin (D + 1), prof D g Δ j :=
    card_le_sum_prof (fun i => (hpre.1 i).1) hD
  have hT'_bound : T' ≤ ℱ (∑ j : Fin (D + 1), prof D g Δ j) :=
    (hT'_le.trans hT_le).trans (hℱ_mono hm_le)
  have hsum_h' : ∀ d : Fin (D + 1),
      (∑ β ∈ univ.filter (fun β : Fin T' => (h' β).totalDegree = d.1),
        (h' β).totalDegree) ≤ ℱ (∑ j : Fin (D + 1), prof D g Δ j) * D := by
    intro d
    calc ∑ β ∈ univ.filter (fun β : Fin T' => (h' β).totalDegree = d.1), (h' β).totalDegree
        ≤ ∑ _β ∈ univ.filter (fun β : Fin T' => (h' β).totalDegree = d.1), D :=
          sum_le_sum fun β _ => (hh'_lt β).le.trans (hD i₀)
      _ = (univ.filter (fun β : Fin T' => (h' β).totalDegree = d.1)).card * D := by simp
      _ ≤ T' * D := Nat.mul_le_mul_right D (by
          simpa using card_filter_le (univ : Finset (Fin T'))
            (fun β : Fin T' => (h' β).totalDegree = d.1))
      _ ≤ ℱ (∑ j : Fin (D + 1), prof D g Δ j) * D := Nat.mul_le_mul_right D hT'_bound
  set d₀ : Fin (D + 1) := ⟨(g i₀).totalDegree, Nat.lt_succ_of_le (hD i₀)⟩
  by_cases hcard2 : 2 ≤ I₀.card
  ·
    let g' : Fin (m + T') → MvPolynomial (Fin n) (ZMod p) := fun u =>
      if hu : u.1 < m then g ⟨u.1, hu⟩ else h' ⟨u.1 - m, by omega⟩
    let Δ' : Fin (m + T') → ℕ := fun u =>
      if hu : u.1 < m then
        if (⟨u.1, hu⟩ : Fin m) = i₀ then I₀.card - 1 else Δ ⟨u.1, hu⟩
      else (h' ⟨u.1 - m, by omega⟩).totalDegree
    have hg'_old : ∀ j : Fin m, g' ⟨j.1, by omega⟩ = g j := fun j => by
      simp [g', j.2]
    have hg'_new : ∀ β : Fin T', g' ⟨m + β.1, by omega⟩ = h' β := fun β => by
      have hnot : ¬(m + β.1 < m) := by omega
      simp [g', hnot]
    have hprec_old : ∀ j₁ j₂ : Fin m, prec g j₁ j₂ →
        prec g' ⟨j₁.1, by omega⟩ ⟨j₂.1, by omega⟩ := by
      intro j₁ j₂ h12
      unfold prec at h12 ⊢
      simpa [hg'_old] using h12
    have hprec_new : ∀ β : Fin T', prec g' ⟨m + β.1, by omega⟩ ⟨i₀.1, by omega⟩ := by
      intro β
      left
      rw [hg'_new, hg'_old]
      exact hh'_lt β
    have hprec_congr : ∀ a b₁ b₂ : Fin (m + T'), b₁ = b₂ → prec g' a b₁ → prec g' a b₂ := by
      rintro a b _ rfl h; exact h
    refine ⟨m + T', g', Δ', ?_, ?_, ?_, ?_, ?_⟩
    ·
      refine ⟨fun u => ?_, fun k u I hI x x' y y' hagree => ?_⟩
      · dsimp only [g', Δ']
        split_ifs with hu hi
        · rw [hi]; exact ⟨by omega, by have := (hpre.1 i₀).2; omega⟩
        · exact hpre.1 ⟨u.1, hu⟩
        · exact ⟨hh'_pos _, le_rfl⟩
      · by_cases hu : u.1 < m
        · let j₀ : Fin m := ⟨u.1, hu⟩
          have hu_eq : u = ⟨j₀.1, by omega⟩ := Fin.ext rfl
          rw [hu_eq, hg'_old]
          by_cases hji : j₀ = i₀
          · rw [hji]
            have hu_i₀ : u = ⟨i₀.1, by omega⟩ := Fin.ext (show u.1 = i₀.1 from congrArg Fin.val hji)
            have hI_ge : I₀.card ≤ I.card := by
              have hΔ' : Δ' ⟨i₀.1, by omega⟩ = I₀.card - 1 := by simp [Δ', i₀.2]
              rw [hu_i₀, hΔ'] at hI
              omega
            obtain ⟨I₁, hI₁_sub, hI₁_card⟩ := Finset.exists_subset_card_eq hI_ge
            obtain ⟨σ⟩ : Nonempty (I₀ ≃ I₁) :=
              ⟨(equivFinOfCardEq (by simp [hI₁_card])).trans
                (equivFinOfCardEq (card_coe I₁)).symm⟩
            let x_sub : Fin n → ZMod p := x + vecSum y (I \ I₁)
            let x'_sub : Fin n → ZMod p := x' + vecSum y' (I \ I₁)
            let y_sub : Fin r → Fin n → ZMod p := fun t => if ht : t ∈ I₀ then y (σ ⟨t, ht⟩).1 else 0
            let y'_sub : Fin r → Fin n → ZMod p := fun t => if ht : t ∈ I₀ then y' (σ ⟨t, ht⟩).1 else 0
            have hK_eq : ∀ (J : Finset (Fin r)), J ⊆ I₀ →
                ∃ K : Finset (Fin k), K ⊆ I ∧ K.card + I₀.card = I.card + J.card ∧
                  x_sub + vecSum y_sub J = x + vecSum y K ∧
                  x'_sub + vecSum y'_sub J = x' + vecSum y' K := by
              intro J hJ
              let Jimg : Finset (Fin k) :=
                (I₀.attach.filter fun t => t.1 ∈ J).image fun t => (σ t).1
              have hJimg_sub : Jimg ⊆ I₁ := by
                intro a ha
                rcases Finset.mem_image.mp ha with ⟨t, _, rfl⟩
                exact (σ t).2
              have hJimg_card : Jimg.card = J.card := by
                have h1 : Jimg.card = (I₀.attach.filter fun t => t.1 ∈ J).card :=
                  card_image_of_injective _ fun t₁ t₂ h => σ.injective (Subtype.ext h)
                rw [h1]
                refine card_bij (fun t _ => t.1) ?_ ?_ ?_
                · intro t ht; exact (mem_filter.mp ht).2
                · intro t₁ _ t₂ _ h; exact Subtype.ext h
                · intro a ha
                  exact ⟨⟨a, hJ ha⟩, mem_filter.mpr ⟨mem_attach _ _, ha⟩, rfl⟩
              have hdisj : Disjoint (I \ I₁) Jimg :=
                Finset.disjoint_left.mpr fun a ha1 ha2 =>
                  (Finset.mem_sdiff.mp ha1).2 (hJimg_sub ha2)
              let K : Finset (Fin k) := (I \ I₁) ∪ Jimg
              have hK_sub : K ⊆ I :=
                Finset.union_subset Finset.sdiff_subset (hJimg_sub.trans hI₁_sub)
              have hK_card : K.card + I₀.card = I.card + J.card := by
                have hsdiff := Finset.card_sdiff_add_card_eq_card hI₁_sub
                rw [Finset.card_union_of_disjoint hdisj, hJimg_card]
                omega
              have hsum_y : ∀ (w : Fin k → Fin n → ZMod p),
                  ∑ t ∈ J, (if ht : t ∈ I₀ then w (σ ⟨t, ht⟩).1 else 0) = ∑ a ∈ Jimg, w a := by
                intro w
                rw [sum_image fun t₁ _ t₂ _ h => σ.injective (Subtype.ext h)]
                symm
                refine sum_bij (fun t _ => t.1) ?_ ?_ ?_ ?_
                · intro t ht; exact (mem_filter.mp ht).2
                · intro t₁ _ t₂ _ h; exact Subtype.ext h
                · intro a ha
                  exact ⟨⟨a, hJ ha⟩, mem_filter.mpr ⟨mem_attach _ _, ha⟩, rfl⟩
                · intro t _; simp [t.2]
              refine ⟨K, hK_sub, hK_card, ?_, ?_⟩
              · simp only [x_sub, vecSum, y_sub, hsum_y y, K, Finset.sum_union hdisj]
                ext a; simp [add_assoc]
              · simp only [x'_sub, vecSum, y'_sub, hsum_y y', K, Finset.sum_union hdisj]
                ext a; simp [add_assoc]
            obtain ⟨K_all, hK_sub, hK_card, hK1, hK2⟩ := hK_eq I₀ Finset.Subset.rfl
            have hK_eq_I : K_all = I :=
              eq_of_subset_of_card_le hK_sub (by omega)
            rw [hK_eq_I] at hK1 hK2
            rw [← hK1, ← hK2]
            refine hwit' x_sub x'_sub y_sub y'_sub ?_ ?_
            · intro j J hJ hcond
              obtain ⟨K, hKs, hKc, h1, h2⟩ := hK_eq J hJ
              rw [h1, h2, ← hg'_old j]
              refine hagree ⟨j.1, by omega⟩ K hKs ?_
              rcases hcond with hlt | ⟨heq, hpr⟩
              · exact Or.inl (by omega)
              · refine Or.inr ⟨by omega, ?_⟩
                exact hprec_congr _ _ _ hu_i₀.symm (hprec_old j i₀ hpr)
            · intro β J hJ
              obtain ⟨K, hKs, hKc, h1, h2⟩ := hK_eq J hJ
              rw [h1, h2, ← hg'_new β]
              refine hagree ⟨m + β.1, by omega⟩ K hKs ?_
              by_cases hlt : J.card < I₀.card
              · exact Or.inl (by omega)
              · have heq : J.card = I₀.card :=
                  le_antisymm (card_le_card hJ) (by omega)
                refine Or.inr ⟨by omega, ?_⟩
                exact hprec_congr _ _ _ hu_i₀.symm (hprec_new β)
          ·
            have hI' : Δ j₀ < I.card := by
              have hΔ' : Δ' ⟨j₀.1, by omega⟩ = Δ j₀ := by simp [Δ', j₀.2, hji]
              rw [hu_eq, hΔ'] at hI
              exact hI
            refine hpre.2 k j₀ I hI' x x' y y' fun j J hJ hcond => ?_
            rw [← hg'_old j]
            refine hagree ⟨j.1, by omega⟩ J hJ ?_
            rcases hcond with hlt | ⟨heq, hpr⟩
            · exact Or.inl hlt
            · refine Or.inr ⟨heq, ?_⟩
              exact hprec_congr _ _ _ hu_eq.symm (hprec_old j j₀ hpr)
        ·
          have hdeg_lt : (g' u).totalDegree < I.card := by
            have hEq : Δ' u = (g' u).totalDegree := by simp [Δ', g', hu]
            omega
          exact eval_eq_of_totalDegree_lt_card (g' u) I hdeg_lt x x' y y' fun J hJ hlt =>
            hagree u J hJ (Or.inl hlt)
    ·
      intro x x' hEq i
      rw [← hg'_old i]
      exact hEq ⟨i.1, by omega⟩
    ·
      intro u
      dsimp only [g']
      split_ifs with hu
      · exact hD ⟨u.1, hu⟩
      · exact (hh'_lt _).le.trans (hD i₀)
    ·
      intro u
      dsimp only [g']
      split_ifs with hu
      · exact hDer ⟨u.1, hu⟩
      · exact hh_Der _
    ·
      have hprof_split : ∀ d : Fin (D + 1),
          prof D g' Δ' d =
            (∑ i ∈ univ.filter (fun i : Fin m => (g i).totalDegree = d.1),
              if i = i₀ then I₀.card - 1 else Δ i) +
            (∑ β ∈ univ.filter (fun β : Fin T' => (h' β).totalDegree = d.1),
              (h' β).totalDegree) := by
        intro d
        unfold prof
        have hrew : ∀ (s : Finset (Fin (m + T'))) (f : Fin (m + T') → ℕ),
            ∑ u ∈ s.filter (fun u => (g' u).totalDegree = d.1), f u =
            ∑ u ∈ s, if (g' u).totalDegree = d.1 then f u else 0 := fun s f => by
          rw [← sum_filter]
        rw [hrew, sum_univ_add]
        congr 1
        · rw [← sum_filter]
          refine sum_congr ?_ fun i _ => ?_
          · ext i; simp [g']
          · simp [Δ', i.2]
        · rw [← sum_filter]
          refine sum_congr ?_ fun β _ => ?_
          · ext β; simp [g']
          · simp [Δ']
      rw [nextProfiles, mem_filter, mem_boundBox]
      refine ⟨fun d => ?_, colexLtD_of_drop_at d₀ ?_ ?_⟩
      · rw [hprof_split d]
        have h1 : (∑ i ∈ univ.filter (fun i : Fin m => (g i).totalDegree = d.1),
            if i = i₀ then I₀.card - 1 else Δ i) ≤ prof D g Δ d := by
          unfold prof
          refine sum_le_sum fun i _ => ?_
          split_ifs with hi
          · subst hi; omega
          · exact le_rfl
        have h2 : prof D g Δ d ≤ univ.sup (prof D g Δ) :=
          Finset.le_sup (mem_univ d)
        have h3 := hsum_h' d
        omega
      ·
        rw [hprof_split d₀]
        have hzero : (∑ β ∈ univ.filter (fun β : Fin T' => (h' β).totalDegree = d₀.1),
            (h' β).totalDegree) = 0 := by
          refine sum_eq_zero fun β hβ => ?_
          have heq : (h' β).totalDegree = (g i₀).totalDegree := (mem_filter.mp hβ).2
          have hlt := hh'_lt β
          omega
        rw [hzero, add_zero]
        have hi₀_mem : i₀ ∈ univ.filter (fun i : Fin m => (g i).totalDegree = d₀.1) :=
          mem_filter.mpr ⟨mem_univ _, rfl⟩
        unfold prof
        refine Finset.sum_lt_sum ?_ ⟨i₀, hi₀_mem, by simp; omega⟩
        intro i _
        split_ifs with hi
        · subst hi; omega
        · exact le_rfl
      ·
        intro d hd
        rw [hprof_split d]
        have hzero : (∑ β ∈ univ.filter (fun β : Fin T' => (h' β).totalDegree = d.1),
            (h' β).totalDegree) = 0 := by
          refine sum_eq_zero fun β hβ => ?_
          have heq : (h' β).totalDegree = d.1 := (mem_filter.mp hβ).2
          have hlt := hh'_lt β
          dsimp only [d₀] at hd
          omega
        rw [hzero, add_zero]
        unfold prof
        refine sum_congr rfl fun i hi => ?_
        have hne : i ≠ i₀ := by
          intro h; subst i
          have heq : (g i₀).totalDegree = d.1 := (mem_filter.mp hi).2
          dsimp only [d₀] at hd
          omega
        simp [hne]
  ·
    have hI₀_le1 : I₀.card ≤ 1 := by omega
    have hgi₀_det : ∀ x x' : Fin n → ZMod p,
        (∀ j : Fin m, prec g j i₀ → eval x (g j) = eval x' (g j)) →
        (∀ β : Fin T', eval x (h' β) = eval x' (h' β)) →
        eval x (g i₀) = eval x' (g i₀) := by
      intro x x' hg hh'
      by_cases h0 : I₀.card = 0
      · have hI₀_emp : I₀ = ∅ := card_eq_zero.mp h0
        have h := hwit' x x' 0 0
          (fun j J hJ hcond => by
            have hJe : J = ∅ := Finset.subset_empty.mp (hI₀_emp ▸ hJ)
            subst hJe
            rcases hcond with hlt | ⟨_, hpr⟩
            · omega
            · simpa [vecSum] using hg j hpr)
          (fun β J hJ => by
            have hJe : J = ∅ := Finset.subset_empty.mp (hI₀_emp ▸ hJ)
            subst hJe; simpa [vecSum] using hh' β)
        simpa [hI₀_emp, vecSum] using h
      · have h1 : I₀.card = 1 := by omega
        obtain ⟨t₀, ht₀⟩ := card_eq_one.mp h1
        let y_sub : Fin r → Fin n → ZMod p := fun t => if t = t₀ then x else 0
        let y'_sub : Fin r → Fin n → ZMod p := fun t => if t = t₀ then x' else 0
        have h := hwit' 0 0 y_sub y'_sub
          (fun j J hJ hcond => by
            rw [ht₀, subset_singleton_iff] at hJ
            rcases hJ with rfl | rfl
            · simp [vecSum]
            · rcases hcond with hlt | ⟨_, hpr⟩
              · simp [ht₀] at hlt
              · simpa [vecSum, y_sub, y'_sub] using hg j hpr)
          (fun β J hJ => by
            rw [ht₀, subset_singleton_iff] at hJ
            rcases hJ with rfl | rfl
            · simp [vecSum]
            · simpa [vecSum, y_sub, y'_sub] using hh' β)
        simpa [ht₀, vecSum, y_sub, y'_sub] using h
    obtain ⟨m1, hm1⟩ : ∃ m1, m = m1 + 1 := ⟨m - 1, by have := i₀.isLt; omega⟩
    subst hm1
    let g' : Fin (m1 + T') → MvPolynomial (Fin n) (ZMod p) := fun u =>
      if hu : u.1 < m1 then g (i₀.succAbove ⟨u.1, hu⟩) else h' ⟨u.1 - m1, by omega⟩
    let Δ' : Fin (m1 + T') → ℕ := fun u =>
      if hu : u.1 < m1 then Δ (i₀.succAbove ⟨u.1, hu⟩) else (h' ⟨u.1 - m1, by omega⟩).totalDegree
    have hg'_old : ∀ q : Fin m1, g' ⟨q.1, by omega⟩ = g (i₀.succAbove q) := fun q => by
      simp [g', q.2]
    have hg'_new : ∀ β : Fin T', g' ⟨m1 + β.1, by omega⟩ = h' β := fun β => by
      have hnot : ¬(m1 + β.1 < m1) := by omega
      simp [g', hnot]
    have hprec_old : ∀ q₁ q₂ : Fin m1, prec g (i₀.succAbove q₁) (i₀.succAbove q₂) →
        prec g' ⟨q₁.1, by omega⟩ ⟨q₂.1, by omega⟩ := by
      intro q₁ q₂ h12
      rcases h12 with hlt | ⟨heq, hidx⟩
      · left; simpa [hg'_old] using hlt
      · right
        refine ⟨by simpa [hg'_old] using heq, ?_⟩
        have hmono : StrictMono i₀.succAbove := Fin.strictMono_succAbove i₀
        have hlt_fin : q₁ < q₂ := by
          by_contra hge
          push Not at hge
          have : i₀.succAbove q₂ ≤ i₀.succAbove q₁ := hmono.monotone hge
          exact Nat.not_lt.mpr this hidx
        exact hlt_fin
    have hprec_congr : ∀ a b₁ b₂ : Fin (m1 + T'), b₁ = b₂ → prec g' a b₁ → prec g' a b₂ := by
      rintro a b _ rfl h; exact h
    refine ⟨m1 + T', g', Δ', ?_, ?_, ?_, ?_, ?_⟩
    ·
      refine ⟨fun u => ?_, fun k u I hI x x' y y' hagree => ?_⟩
      · dsimp only [g', Δ']
        split_ifs with hu
        · exact hpre.1 (i₀.succAbove ⟨u.1, hu⟩)
        · exact ⟨hh'_pos _, le_rfl⟩
      · by_cases hu : u.1 < m1
        · let q₀ : Fin m1 := ⟨u.1, hu⟩
          have hu_eq : u = ⟨q₀.1, by omega⟩ := Fin.ext rfl
          rw [hu_eq, hg'_old]
          have hI' : Δ (i₀.succAbove q₀) < I.card := by
            have hΔ' : Δ' ⟨q₀.1, by omega⟩ = Δ (i₀.succAbove q₀) := by simp [Δ', q₀.2]
            rw [hu_eq, hΔ'] at hI
            exact hI
          refine hpre.2 k (i₀.succAbove q₀) I hI' x x' y y' fun j J hJ hcond => ?_
          by_cases hji : j = i₀
          · subst j
            refine hgi₀_det (x + vecSum y J) (x' + vecSum y' J) ?_ ?_
            · intro q hq
              have hne : q ≠ i₀ := fun h => prec_irrefl g i₀ (by rwa [h] at hq)
              obtain ⟨q', rfl⟩ := exists_succAbove_eq hne
              rw [← hg'_old q']
              refine hagree ⟨q'.1, by omega⟩ J hJ ?_
              rcases hcond with hlt | ⟨heq, hpr⟩
              · exact Or.inl hlt
              · refine Or.inr ⟨heq, ?_⟩
                exact hprec_congr _ _ _ hu_eq.symm (hprec_old q' q₀ (prec_trans g hq hpr))
            · intro β
              rw [← hg'_new β]
              refine hagree ⟨m1 + β.1, by omega⟩ J hJ ?_
              rcases hcond with hlt | ⟨heq, hpr⟩
              · exact Or.inl hlt
              · refine Or.inr ⟨heq, ?_⟩
                refine hprec_congr _ _ _ hu_eq.symm (Or.inl ?_)
                rw [hg'_new, hg'_old]
                exact lt_of_lt_of_le (hh'_lt β) (deg_le_of_prec g hpr)
          · obtain ⟨q', rfl⟩ := exists_succAbove_eq hji
            rw [← hg'_old q']
            refine hagree ⟨q'.1, by omega⟩ J hJ ?_
            rcases hcond with hlt | ⟨heq, hpr⟩
            · exact Or.inl hlt
            · refine Or.inr ⟨heq, ?_⟩
              exact hprec_congr _ _ _ hu_eq.symm (hprec_old q' q₀ hpr)
        · have hdeg_lt : (g' u).totalDegree < I.card := by
            have hEq : Δ' u = (g' u).totalDegree := by simp [Δ', g', hu]
            omega
          exact eval_eq_of_totalDegree_lt_card (g' u) I hdeg_lt x x' y y' fun J hJ hlt =>
            hagree u J hJ (Or.inl hlt)
    ·
      intro x x' hEq i
      by_cases hi : i = i₀
      · subst i
        refine hgi₀_det x x' ?_ ?_
        · intro q hq
          have hne : q ≠ i₀ := fun h => prec_irrefl g i₀ (by rwa [h] at hq)
          obtain ⟨q', rfl⟩ := exists_succAbove_eq hne
          rw [← hg'_old q']
          exact hEq ⟨q'.1, by omega⟩
        · intro β
          rw [← hg'_new β]
          exact hEq ⟨m1 + β.1, by omega⟩
      · obtain ⟨q', rfl⟩ := exists_succAbove_eq hi
        rw [← hg'_old q']
        exact hEq ⟨q'.1, by omega⟩
    ·
      intro u
      dsimp only [g']
      split_ifs with hu
      · exact hD (i₀.succAbove ⟨u.1, hu⟩)
      · exact (hh'_lt _).le.trans (hD i₀)
    ·
      intro u
      dsimp only [g']
      split_ifs with hu
      · exact hDer (i₀.succAbove ⟨u.1, hu⟩)
      · exact hh_Der _
    ·
      have hprof_split : ∀ d : Fin (D + 1),
          prof D g' Δ' d =
            (∑ q : Fin m1, if (g (i₀.succAbove q)).totalDegree = d.1 then Δ (i₀.succAbove q) else 0) +
            (∑ β ∈ univ.filter (fun β : Fin T' => (h' β).totalDegree = d.1),
              (h' β).totalDegree) := by
        intro d
        unfold prof
        have hrew : ∀ (s : Finset (Fin (m1 + T'))) (f : Fin (m1 + T') → ℕ),
            ∑ u ∈ s.filter (fun u => (g' u).totalDegree = d.1), f u =
            ∑ u ∈ s, if (g' u).totalDegree = d.1 then f u else 0 := fun s f => by
          rw [← sum_filter]
        rw [hrew, sum_univ_add]
        congr 1
        · refine sum_congr rfl fun q _ => by simp [g', Δ', q.2]
        · rw [← sum_filter]
          refine sum_congr ?_ fun β _ => ?_
          · ext β; simp [g']
          · simp [Δ']
      have hprof_old_split : ∀ d : Fin (D + 1),
          prof D g Δ d =
            (if (g i₀).totalDegree = d.1 then Δ i₀ else 0) +
            (∑ q : Fin m1, if (g (i₀.succAbove q)).totalDegree = d.1 then Δ (i₀.succAbove q) else 0) := by
        intro d
        unfold prof
        rw [sum_filter]
        exact Fin.sum_univ_succAbove (fun i => if (g i).totalDegree = d.1 then Δ i else 0) i₀
      rw [nextProfiles, mem_filter, mem_boundBox]
      refine ⟨fun d => ?_, colexLtD_of_drop_at d₀ ?_ ?_⟩
      · rw [hprof_split d]
        have h1 : (∑ q : Fin m1, if (g (i₀.succAbove q)).totalDegree = d.1 then Δ (i₀.succAbove q) else 0) ≤
            prof D g Δ d := by
          rw [hprof_old_split d]; omega
        have h2 : prof D g Δ d ≤ univ.sup (prof D g Δ) :=
          Finset.le_sup (mem_univ d)
        have h3 := hsum_h' d
        omega
      · rw [hprof_split d₀, hprof_old_split d₀]
        have hzero : (∑ β ∈ univ.filter (fun β : Fin T' => (h' β).totalDegree = d₀.1),
            (h' β).totalDegree) = 0 := by
          refine sum_eq_zero fun β hβ => ?_
          have heq : (h' β).totalDegree = (g i₀).totalDegree := (mem_filter.mp hβ).2
          have hlt := hh'_lt β
          omega
        rw [hzero, add_zero]
        have hΔpos : 1 ≤ Δ i₀ := (hpre.1 i₀).1
        simp only [d₀, ↓reduceIte]
        omega
      · intro d hd
        rw [hprof_split d, hprof_old_split d]
        have hzero : (∑ β ∈ univ.filter (fun β : Fin T' => (h' β).totalDegree = d.1),
            (h' β).totalDegree) = 0 := by
          refine sum_eq_zero fun β hβ => ?_
          have heq : (h' β).totalDegree = d.1 := (mem_filter.mp hβ).2
          have hlt := hh'_lt β
          dsimp only [d₀] at hd
          omega
        have hne : (g i₀).totalDegree ≠ d.1 := by dsimp only [d₀] at hd; omega
        rw [hzero, add_zero, if_neg hne, zero_add]
lemma kl_lemma_5_aux {p n D : ℕ} {P : MvPolynomial (Fin n) (ZMod p)}
    {ℱ : ℕ → ℕ} (hℱ_mono : Monotone ℱ) (v : Fin (D + 1) → ℕ) :
    ∀ {m : ℕ} (g : Fin m → MvPolynomial (Fin n) (ZMod p)) (Δ : Fin m → ℕ),
      prof D g Δ = v →
      IsPreStrongReg g Δ →
      (∀ i : Fin m, (g i).totalDegree ≤ D) →
      (∀ i : Fin m, ∃ t : ℕ, 1 ≤ t ∧ g i ∈ DerIter P t) →
      ∃ (m' : ℕ) (_ : m' ≤ regBound D ℱ v)
        (g' : Fin m' → MvPolynomial (Fin n) (ZMod p)) (Δ' : Fin m' → ℕ),
        IsStrongReg ℱ g' Δ' ∧
        Refines g' g ∧
        (∀ i : Fin m', (g' i).totalDegree ≤ D) ∧
        (∀ i : Fin m', ∃ t : ℕ, 1 ≤ t ∧ g' i ∈ DerIter P t) := by
  induction v using (wf_colexLtD (D := D)).induction with
  | h v ih =>
    intro m g Δ hv hpre hD hDer
    by_cases hreg : IsStrongReg ℱ g Δ
    · have hm_le : m ≤ regBound D ℱ v := by
        calc m ≤ ∑ j : Fin (D + 1), prof D g Δ j := card_le_sum_prof (fun i => (hpre.1 i).1) hD
          _ = ∑ j : Fin (D + 1), v j := by rw [hv]
          _ ≤ regBound D ℱ v := sum_le_regBound D ℱ v
      exact ⟨m, hm_le, g, Δ, hreg, Refines.refl g, hD, hDer⟩
    · obtain ⟨m₁, g₁, Δ₁, hpre₁, href₁, hD₁, hDer₁, hmem₁⟩ :=
        strongReg_step hℱ_mono hpre hD hDer hreg
      rw [hv] at hmem₁
      have hlt₁ : colexLtD (prof D g₁ Δ₁) v := by
        classical
        exact (mem_filter.mp hmem₁).2
      obtain ⟨m', hm'_le, g', Δ', hreg', href', hD', hDer'⟩ :=
        ih (prof D g₁ Δ₁) hlt₁ g₁ Δ₁ rfl hpre₁ hD₁ hDer₁
      exact ⟨m', hm'_le.trans (regBound_le_of_mem_nextProfiles D ℱ hmem₁),
        g', Δ', hreg', href'.trans href₁, hD', hDer'⟩
lemma kl_lemma_5 {p D s : ℕ} (ℱ : ℕ → ℕ) (hℱ_mono : Monotone ℱ) :
    ∃ M : ℕ, ∀ {n : ℕ} {P : MvPolynomial (Fin n) (ZMod p)}
      (f : Fin s → MvPolynomial (Fin n) (ZMod p)),
      (∀ i : Fin s, (f i).totalDegree ≤ D) →
      (∀ i : Fin s, ∃ t : ℕ, 1 ≤ t ∧ f i ∈ DerIter P t) →
      ∃ (m : ℕ) (_ : m ≤ M)
        (g : Fin m → MvPolynomial (Fin n) (ZMod p)) (Δ : Fin m → ℕ),
        IsStrongReg ℱ g Δ ∧
        Refines g f ∧
        (∀ i : Fin m, (g i).totalDegree ≤ D) ∧
        (∀ i : Fin m, ∃ t : ℕ, 1 ≤ t ∧ g i ∈ DerIter P t) := by
  classical
  refine ⟨(boundBox D (s * D)).sup (regBound D ℱ), ?_⟩
  intro n P f hD hDer
  let nonConst : Finset (Fin s) := univ.filter (fun i : Fin s => 1 ≤ (f i).totalDegree)
  set m₀ : ℕ := nonConst.card
  let e₀ : Fin m₀ ≃ nonConst := (equivFinOfCardEq (card_coe nonConst)).symm
  let g₀ : Fin m₀ → MvPolynomial (Fin n) (ZMod p) := fun i => f (e₀ i).1
  let Δ₀ : Fin m₀ → ℕ := fun i => (g₀ i).totalDegree
  have hpre₀ : IsPreStrongReg g₀ Δ₀ := by
    refine ⟨fun i => ⟨(mem_filter.mp (e₀ i).2).2, le_rfl⟩,
      fun k i I hI x x' y y' hagree => ?_⟩
    exact eval_eq_of_totalDegree_lt_card (g₀ i) I hI x x' y y' fun J hJ hlt =>
      hagree i J hJ (Or.inl hlt)
  have href₀ : Refines g₀ f := by
    intro x x' hEq i
    by_cases h1 : 1 ≤ (f i).totalDegree
    · have hmem : i ∈ nonConst := mem_filter.mpr ⟨mem_univ _, h1⟩
      have hfeq : g₀ (e₀.symm ⟨i, hmem⟩) = f i := by dsimp only [g₀]; rw [e₀.apply_symm_apply]
      rw [← hfeq]
      exact hEq (e₀.symm ⟨i, hmem⟩)
    · have h0 : (f i).totalDegree = 0 := by omega
      rw [totalDegree_eq_zero_iff_eq_C.mp h0]
      simp
  have hD₀ : ∀ i : Fin m₀, (g₀ i).totalDegree ≤ D := fun i => hD (e₀ i).1
  have hDer₀ : ∀ i : Fin m₀, ∃ t : ℕ, 1 ≤ t ∧ g₀ i ∈ DerIter P t := fun i => hDer (e₀ i).1
  have hbox : prof D g₀ Δ₀ ∈ boundBox D (s * D) := by
    rw [mem_boundBox]
    intro d
    unfold prof
    calc ∑ i ∈ univ.filter (fun i : Fin m₀ => (g₀ i).totalDegree = d.1), Δ₀ i
        ≤ ∑ _i ∈ univ.filter (fun i : Fin m₀ => (g₀ i).totalDegree = d.1), D :=
          sum_le_sum fun i _ => hD₀ i
      _ = (univ.filter (fun i : Fin m₀ => (g₀ i).totalDegree = d.1)).card * D := by simp
      _ ≤ m₀ * D := Nat.mul_le_mul_right D (by
          simpa using card_filter_le (univ : Finset (Fin m₀))
            (fun i : Fin m₀ => (g₀ i).totalDegree = d.1))
      _ ≤ s * D := Nat.mul_le_mul_right D (by
          simpa [m₀, nonConst] using card_filter_le (univ : Finset (Fin s))
            (fun i : Fin s => 1 ≤ (f i).totalDegree))
  obtain ⟨m, hm_le, g, Δ, hreg, href, hDg, hDerg⟩ :=
    kl_lemma_5_aux hℱ_mono (prof D g₀ Δ₀) g₀ Δ₀ rfl hpre₀ hD₀ hDer₀
  exact ⟨m, hm_le.trans (Finset.le_sup hbox), g, Δ, hreg, href.trans href₀, hDg, hDerg⟩
end StrongRegularity
section AlmostIndependence
lemma fourier_joint_dist_close {p : ℕ} [hp : Fact p.Prime] {α ι : Type*}
    [Fintype α] [Fintype ι] [DecidableEq ι] (Φ : α → (ι → ZMod p))
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hbias : ∀ c : ι → ZMod p, c ≠ 0 →
      bias (fun y : α => ∑ e : ι, c e * Φ y e) ≤ γ / ((p : ℝ) ^ (Fintype.card ι)))
    (v : ι → ZMod p) :
    |((univ.filter (fun y : α => Φ y = v)).card : ℝ) -
        (Fintype.card α : ℝ) / ((p : ℝ) ^ (Fintype.card ι))| ≤
      γ * ((Fintype.card α : ℝ) / ((p : ℝ) ^ (Fintype.card ι))) := by
  classical
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpow_pos : (0 : ℝ) < (p : ℝ) ^ (Fintype.card ι) := by positivity
  have hpowC : ((p : ℂ) ^ (Fintype.card ι)) ≠ 0 := pow_ne_zero _ hpC
  have hcountC :
      ((univ.filter (fun y : α => Φ y = v)).card : ℂ) =
      ((p : ℂ) ^ (Fintype.card ι))⁻¹ *
        ∑ c : ι → ZMod p, addChar p (-(∑ e : ι, c e * v e)) *
          ∑ y : α, addChar p (∑ e : ι, c e * Φ y e) := by
    have hswap :
        ∑ c : ι → ZMod p, addChar p (-(∑ e : ι, c e * v e)) *
          ∑ y : α, addChar p (∑ e : ι, c e * Φ y e) =
        ∑ y : α, ∑ c : ι → ZMod p, addChar p (∑ e : ι, c e * (Φ y e - v e)) := by
      calc ∑ c : ι → ZMod p, addChar p (-(∑ e : ι, c e * v e)) *
              ∑ y : α, addChar p (∑ e : ι, c e * Φ y e)
          = ∑ c : ι → ZMod p, ∑ y : α,
              addChar p (-(∑ e : ι, c e * v e)) * addChar p (∑ e : ι, c e * Φ y e) :=
            sum_congr rfl fun _ _ => mul_sum _ _ _
        _ = ∑ y : α, ∑ c : ι → ZMod p,
              addChar p (-(∑ e : ι, c e * v e)) * addChar p (∑ e : ι, c e * Φ y e) :=
            sum_comm
        _ = ∑ y : α, ∑ c : ι → ZMod p, addChar p (∑ e : ι, c e * (Φ y e - v e)) := by
            refine sum_congr rfl fun y _ => sum_congr rfl fun c _ => ?_
            rw [← addChar_add]
            congr 1
            rw [← sum_neg_distrib, ← sum_add_distrib]
            refine sum_congr rfl fun e _ => by ring
    have hinner : ∀ y : α,
        ∑ c : ι → ZMod p, addChar p (∑ e : ι, c e * (Φ y e - v e)) =
        if Φ y = v then (p : ℂ) ^ (Fintype.card ι) else 0 := by
      intro y
      have hprod : ∑ c : ι → ZMod p, addChar p (∑ e : ι, c e * (Φ y e - v e)) =
          ∏ e : ι, ∑ a : ZMod p, addChar p (a * (Φ y e - v e)) := by
        rw [prod_sum]
        refine sum_congr rfl fun c _ => ?_
        have hpc : ∀ (S : Finset ι) (g : ι → ZMod p),
            addChar p (∑ e ∈ S, g e) = ∏ e ∈ S, addChar p (g e) := by
          intro S g
          induction S using Finset.induction_on with
          | empty => simp [addChar_zero]
          | insert a S ha ih =>
            rw [sum_insert ha, Finset.prod_insert ha, addChar_add, ih]
        exact hpc univ _
      rw [hprod]
      simp_rw [sum_addChar_mul]
      by_cases hy : Φ y = v
      · rw [if_pos hy]
        have h0 : ∀ e : ι, Φ y e - v e = 0 := fun e => by rw [hy, sub_self]
        simp [h0]
      · rw [if_neg hy]
        have hex : ∃ e : ι, Φ y e - v e ≠ 0 := by
          by_contra hall; push Not at hall
          apply hy; funext e; exact sub_eq_zero.mp (hall e)
        obtain ⟨e₀, he₀⟩ := hex
        exact Finset.prod_eq_zero (mem_univ e₀) (if_neg he₀)
    rw [hswap]
    simp_rw [hinner, ← sum_filter, sum_const, nsmul_eq_mul]
    field_simp [hpowC]
  have hdiffC :
      ((univ.filter (fun y : α => Φ y = v)).card : ℂ) -
        (Fintype.card α : ℂ) / ((p : ℂ) ^ (Fintype.card ι)) =
      ((p : ℂ) ^ (Fintype.card ι))⁻¹ *
        ∑ c ∈ univ.erase (0 : ι → ZMod p),
          addChar p (-(∑ e : ι, c e * v e)) * ∑ y : α, addChar p (∑ e : ι, c e * Φ y e) := by
    rw [hcountC, ← add_sum_erase _ _ (mem_univ (0 : ι → ZMod p))]
    simp only [Pi.zero_apply, zero_mul, sum_const_zero, neg_zero, addChar_zero, one_mul,
      sum_const, card_univ, nsmul_eq_mul, mul_one, mul_add, div_eq_inv_mul]
    ring
  have hcast :
      |((univ.filter (fun y : α => Φ y = v)).card : ℝ) -
          (Fintype.card α : ℝ) / ((p : ℝ) ^ (Fintype.card ι))| =
      ‖((univ.filter (fun y : α => Φ y = v)).card : ℂ) -
          (Fintype.card α : ℂ) / ((p : ℂ) ^ (Fintype.card ι))‖ := by
    have hof : ((((univ.filter (fun y : α => Φ y = v)).card : ℝ) -
        (Fintype.card α : ℝ) / ((p : ℝ) ^ (Fintype.card ι)) : ℝ) : ℂ) =
        ((univ.filter (fun y : α => Φ y = v)).card : ℂ) -
          (Fintype.card α : ℂ) / ((p : ℂ) ^ (Fintype.card ι)) := by
      push_cast; rfl
    rw [← hof, norm_real, Real.norm_eq_abs]
  rw [hcast, hdiffC, norm_mul, norm_inv, norm_pow, norm_natCast]
  calc ((p : ℝ) ^ (Fintype.card ι))⁻¹ *
          ‖∑ c ∈ univ.erase (0 : ι → ZMod p),
            addChar p (-(∑ e : ι, c e * v e)) * ∑ y : α, addChar p (∑ e : ι, c e * Φ y e)‖
      ≤ ((p : ℝ) ^ (Fintype.card ι))⁻¹ *
          ∑ c ∈ univ.erase (0 : ι → ZMod p),
            ‖addChar p (-(∑ e : ι, c e * v e)) * ∑ y : α, addChar p (∑ e : ι, c e * Φ y e)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ((p : ℝ) ^ (Fintype.card ι))⁻¹ *
          ∑ _c ∈ univ.erase (0 : ι → ZMod p),
            (Fintype.card α : ℝ) * (γ / ((p : ℝ) ^ (Fintype.card ι))) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun c hc => ?_) (by positivity)
        rw [norm_mul, norm_addChar, one_mul]
        have hbc := hbias c (ne_of_mem_erase hc)
        by_cases hα : Fintype.card α = 0
        · have : IsEmpty α := Fintype.card_eq_zero_iff.mp hα
          simp
        · have hα_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hα
          rw [bias_eq_div, div_le_iff₀ hα_pos] at hbc
          linarith
    _ = ((p : ℝ) ^ (Fintype.card ι))⁻¹ *
          (((univ.erase (0 : ι → ZMod p)).card : ℝ) *
            ((Fintype.card α : ℝ) * (γ / ((p : ℝ) ^ (Fintype.card ι))))) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ((p : ℝ) ^ (Fintype.card ι))⁻¹ *
          (((p : ℝ) ^ (Fintype.card ι)) *
            ((Fintype.card α : ℝ) * (γ / ((p : ℝ) ^ (Fintype.card ι))))) := by
        have hcard_le : ((univ.erase (0 : ι → ZMod p)).card : ℝ) ≤
            (p : ℝ) ^ (Fintype.card ι) := by
          have h1 : (univ.erase (0 : ι → ZMod p)).card ≤ Fintype.card (ι → ZMod p) :=
            card_le_univ _
          have h2 : Fintype.card (ι → ZMod p) = p ^ Fintype.card ι := by
            simp [ZMod.card]
          rw [h2] at h1
          exact_mod_cast h1
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcard_le (by positivity)) (by positivity)
    _ = γ * ((Fintype.card α : ℝ) / ((p : ℝ) ^ (Fintype.card ι))) := by
        field_simp [hpow_pos.ne']
lemma kl_lemma_9 {p n : ℕ} [hp : Fact p.Prime] :
    ∀ {r : ℕ} {β : Type*} [Fintype β]
      (h : (Fin r → Fin n → ZMod p) × β → ZMod p),
      (bias h) ^ (2 ^ r) ≤
        bias (fun q : ((Fin r → Fin n → ZMod p) × β) × (Fin r → Fin n → ZMod p) =>
          ∑ S : Finset (Fin r), (-1 : ZMod p) ^ S.card *
            h (fun t => if t ∈ S then q.1.1 t + q.2 t else q.1.1 t, q.1.2))
  | 0, β, _, h => by
      rw [pow_zero, pow_one]
      apply le_of_eq
      let e : (((Fin 0 → Fin n → ZMod p) × β) × (Fin 0 → Fin n → ZMod p)) ≃
          ((Fin 0 → Fin n → ZMod p) × β) := Equiv.prodUnique _ _
      rw [bias_eq_div, bias_eq_div, card_congr e]
      congr 2
      refine (sum_equiv e _ _ fun q => ?_).symm
      apply congrArg (addChar p)
      rw [sum_eq_single (∅ : Finset (Fin 0))]
      · simp only [card_empty, pow_zero, one_mul, notMem_empty, ↓reduceIte, e,
          Equiv.prodUnique_apply]
      · intro S _ hS; exact (hS (Finset.eq_empty_of_isEmpty S)).elim
      · intro hm; exact (hm (mem_univ _)).elim
  | r + 1, β, _, h => by
      let e1 : ((Fin r → Fin n → ZMod p) × ((Fin n → ZMod p) × β)) ≃
          ((Fin (r + 1) → Fin n → ZMod p) × β) :=
        { toFun := fun ⟨u, w, b⟩ => (Fin.snoc u w, b)
          invFun := fun ⟨y, b⟩ => (Fin.init y, y (Fin.last r), b)
          left_inv := fun ⟨u, w, b⟩ => by
            apply Prod.ext
            · simp [Fin.init_snoc]
            · apply Prod.ext <;> simp [snoc_last]
          right_inv := fun ⟨y, b⟩ => Prod.ext (Fin.snoc_init_self y) rfl }
      let h1 : (Fin r → Fin n → ZMod p) × ((Fin n → ZMod p) × β) → ZMod p := fun q => h (e1 q)
      have hbias1 : bias h = bias h1 := by
        rw [bias_eq_div, bias_eq_div, card_congr e1]
        congr 2
        exact (sum_equiv e1 _ _ fun _ => rfl).symm
      have hih := kl_lemma_9 (r := r) h1
      have hpow : (bias h) ^ (2 ^ (r + 1)) ≤
          (bias (fun q : ((Fin r → Fin n → ZMod p) × ((Fin n → ZMod p) × β)) ×
              (Fin r → Fin n → ZMod p) =>
            ∑ S : Finset (Fin r), (-1 : ZMod p) ^ S.card *
              h1 (fun t => if t ∈ S then q.1.1 t + q.2 t else q.1.1 t, q.1.2))) ^ 2 := by
        rw [hbias1, pow_succ, pow_mul]
        exact pow_le_pow_left₀ (pow_nonneg (bias_nonneg _) _) hih 2
      refine hpow.trans ?_
      let h2 : (Fin n → ZMod p) × (((Fin r → Fin n → ZMod p) × β) × (Fin r → Fin n → ZMod p)) →
          ZMod p := fun ⟨w, ⟨u, b⟩, z⟩ =>
        ∑ S : Finset (Fin r), (-1 : ZMod p) ^ S.card *
          h (Fin.snoc (fun t => if t ∈ S then u t + z t else u t) w, b)
      let e2 : ((Fin n → ZMod p) × (((Fin r → Fin n → ZMod p) × β) × (Fin r → Fin n → ZMod p))) ≃
          (((Fin r → Fin n → ZMod p) × ((Fin n → ZMod p) × β)) × (Fin r → Fin n → ZMod p)) :=
        { toFun := fun ⟨w, ⟨u, b⟩, z⟩ => ((u, w, b), z)
          invFun := fun ⟨⟨u, w, b⟩, z⟩ => (w, (u, b), z)
          left_inv := fun ⟨_, ⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl }
      have hbias2 :
          bias (fun q : ((Fin r → Fin n → ZMod p) × ((Fin n → ZMod p) × β)) ×
              (Fin r → Fin n → ZMod p) =>
            ∑ S : Finset (Fin r), (-1 : ZMod p) ^ S.card *
              h1 (fun t => if t ∈ S then q.1.1 t + q.2 t else q.1.1 t, q.1.2)) = bias h2 := by
        rw [bias_eq_div, bias_eq_div, card_congr e2]
        congr 2
        exact (sum_equiv e2 _ _ fun _ => rfl).symm
      rw [hbias2]
      have hsq := bias_sq_le_deriv h2
      refine hsq.trans (le_of_eq ?_)
      let e3 : (((Fin n → ZMod p) × (((Fin r → Fin n → ZMod p) × β) × (Fin r → Fin n → ZMod p))) ×
            (Fin n → ZMod p)) ≃
          (((Fin (r + 1) → Fin n → ZMod p) × β) × (Fin (r + 1) → Fin n → ZMod p)) :=
        { toFun := fun ⟨⟨w, ⟨u, b⟩, z⟩, dw⟩ => ((Fin.snoc u w, b), Fin.snoc z dw)
          invFun := fun ⟨⟨y, b⟩, z'⟩ =>
            ((y (Fin.last r), (Fin.init y, b), Fin.init z'), z' (Fin.last r))
          left_inv := fun ⟨⟨w, ⟨u, b⟩, z⟩, dw⟩ => by
            apply Prod.ext
            · apply Prod.ext
              · simp [snoc_last]
              · apply Prod.ext
                · exact Prod.ext (by simp [Fin.init_snoc]) rfl
                · simp [Fin.init_snoc]
            · simp [snoc_last]
          right_inv := fun ⟨⟨y, b⟩, z'⟩ =>
            Prod.ext (Prod.ext (Fin.snoc_init_self y) rfl) (Fin.snoc_init_self z') }
      rw [bias_eq_div, bias_eq_div, card_congr e3]
      congr 2
      refine sum_equiv e3 _ _ fun ⟨⟨w, ⟨u, b⟩, z⟩, dw⟩ => ?_
      apply congrArg (addChar p)
      dsimp only [h2, e3, coe_fn_mk]
      rw [sum_finset_fin_succ]
      have hnot : ∀ T : Finset (Fin r), Fin.last r ∉ T.map Fin.castSuccEmb := by
        intro T
        simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
        intro j _ hj; exact castSucc_ne_last j hj
      have hpart1 :
          ∑ T : Finset (Fin r), (-1 : ZMod p) ^ (T.map Fin.castSuccEmb).card *
            h (fun t => if t ∈ T.map Fin.castSuccEmb
              then (Fin.snoc u w : Fin (r + 1) → Fin n → ZMod p) t +
                   (Fin.snoc z dw : Fin (r + 1) → Fin n → ZMod p) t
              else (Fin.snoc u w : Fin (r + 1) → Fin n → ZMod p) t, b) =
          ∑ T : Finset (Fin r), (-1 : ZMod p) ^ T.card *
            h (Fin.snoc (fun t => if t ∈ T then u t + z t else u t) w, b) := by
        refine sum_congr rfl fun T _ => ?_
        rw [card_map]
        congr 2
        refine Prod.ext ?_ rfl
        funext t
        refine Fin.lastCases ?_ (fun j => ?_) t
        · simp [hnot T, snoc_last]
        · simp [snoc_castSucc]
      have hpart2 :
          ∑ T : Finset (Fin r), (-1 : ZMod p) ^ (insert (Fin.last r) (T.map Fin.castSuccEmb)).card *
            h (fun t => if t ∈ insert (Fin.last r) (T.map Fin.castSuccEmb)
              then (Fin.snoc u w : Fin (r + 1) → Fin n → ZMod p) t +
                   (Fin.snoc z dw : Fin (r + 1) → Fin n → ZMod p) t
              else (Fin.snoc u w : Fin (r + 1) → Fin n → ZMod p) t, b) =
          - ∑ T : Finset (Fin r), (-1 : ZMod p) ^ T.card *
            h (Fin.snoc (fun t => if t ∈ T then u t + z t else u t) (w + dw), b) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun T _ => ?_
        rw [Finset.card_insert_of_notMem (hnot T), card_map, pow_succ]
        have harg : (fun t : Fin (r + 1) =>
            if t ∈ insert (Fin.last r) (T.map Fin.castSuccEmb)
            then (Fin.snoc u w : Fin (r + 1) → Fin n → ZMod p) t +
                 (Fin.snoc z dw : Fin (r + 1) → Fin n → ZMod p) t
            else (Fin.snoc u w : Fin (r + 1) → Fin n → ZMod p) t) =
            Fin.snoc (fun t => if t ∈ T then u t + z t else u t) (w + dw) := by
          funext t
          refine Fin.lastCases ?_ (fun j => ?_) t
          · simp [snoc_last]
          · have hne : j.castSucc ≠ Fin.last r := castSucc_ne_last j
            simp [hne, snoc_castSucc]
        rw [harg]
        ring
      rw [hpart1, hpart2, sub_eq_add_neg]
def KLHyp (p D : ℕ) [Fact p.Prime] : Prop :=
  ∀ (δ : ℝ), 0 < δ →
    ∃ C : ℕ, ∀ (n : ℕ) (P : MvPolynomial (Fin n) (ZMod p)),
      P.totalDegree ≤ D →
      δ ≤ bias (fun x : Fin n → ZMod p => eval x P) →
      ∃ (s : ℕ) (_ : s ≤ C) (a : Fin s → Fin n → ZMod p),
        ∀ x x' : Fin n → ZMod p,
          (∀ t : Fin s, eval x (polyDeriv (a t) P) =
            eval x' (polyDeriv (a t) P)) →
          eval x P = eval x' P
lemma totalDegree_aeval_linear_le {K : Type*} [CommRing K] {n N : ℕ}
    (L : Fin n → MvPolynomial (Fin N) K) (hL : ∀ i, (L i).totalDegree ≤ 1)
    (Q : MvPolynomial (Fin n) K) :
    (MvPolynomial.aeval L Q).totalDegree ≤ Q.totalDegree := by
  conv_lhs => rw [as_sum Q, map_sum]
  refine (totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro s hs
  have hs_le : s.sum (fun _ e => e) ≤ Q.totalDegree :=
    Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum (fun _ e => e)) hs
  rw [monomial_eq, map_mul, aeval_C, MvPolynomial.algebraMap_eq,
    Finsupp.prod, map_prod]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ s.support, (MvPolynomial.aeval L (MvPolynomial.X i ^ s i)).totalDegree
      ≤ ∑ i ∈ s.support, s i := by
        refine sum_le_sum fun i _ => ?_
        rw [map_pow, aeval_X]
        have h1 := totalDegree_pow (L i) (s i)
        have h2 := hL i
        nlinarith
    _ = s.sum (fun _ e => e) := rfl
    _ ≤ Q.totalDegree := hs_le
lemma kl_lemma_7 {p D : ℕ} [hp : Fact p.Prime] (ih : KLHyp p D)
    (k : ℕ) (γ : ℕ → ℝ) (hγ : ∀ m : ℕ, 0 < γ m) :
    ∃ (ℱ : ℕ → ℕ), Monotone ℱ ∧
      ∀ {n m : ℕ} {g : Fin m → MvPolynomial (Fin n) (ZMod p)} {Δ : Fin m → ℕ},
        (∀ i : Fin m, (g i).totalDegree ≤ D) →
        IsStrongReg ℱ g Δ →
        ∀ (E : Finset (Fin m × Finset (Fin k))),
          (∀ e ∈ E, 1 ≤ e.2.card ∧ e.2.card ≤ Δ e.1) →
        ∀ (x_base : Finset (Fin k) → Fin n → ZMod p)
          (a_coeff : Finset (Fin k) → Fin k → ZMod p),
          (∀ I : Finset (Fin k), ∀ t ∈ I, a_coeff I t ≠ 0) →
        ∀ (v : E → ZMod p),
          |((univ.filter (fun y : Fin k → Fin n → ZMod p =>
              (fun e : E => eval
                (x_base e.1.2 + ∑ t ∈ e.1.2, a_coeff e.1.2 t • y t) (g e.1.1)) = v)).card : ℝ) -
            (p : ℝ) ^ (k * n) / ((p : ℝ) ^ E.card)| ≤
          γ m * ((p : ℝ) ^ (k * n) / ((p : ℝ) ^ E.card)) := by
  classical
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  let ρ : ℕ → ℝ := fun m => γ m / ((p : ℝ) ^ (m * 2 ^ k))
  have hρ_pos : ∀ m, 0 < ρ m := fun m => div_pos (hγ m) (by positivity)
  let ρ' : ℕ → ℝ := fun m => (ρ m) ^ (2 ^ k)
  have hρ'_pos : ∀ m, 0 < ρ' m := fun m => pow_pos (hρ_pos m) _
  choose C_ih hC_ih using fun m => ih (ρ' m) (hρ'_pos m)
  let ℱ₀ : ℕ → ℕ := fun m => C_ih m * m * 2 ^ k + 1
  let ℱ : ℕ → ℕ := fun m => (Finset.range (m + 1)).sup ℱ₀
  have hℱ_mono : Monotone ℱ := fun m₁ m₂ hle =>
    Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hle))
  have hℱ_ge : ∀ m, ℱ₀ m ≤ ℱ m := fun m =>
    Finset.le_sup (f := ℱ₀) (mem_range.mpr (Nat.lt_succ_self m))
  refine ⟨ℱ, hℱ_mono, ?_⟩
  intro n m g Δ hD hreg E hE x_base a_coeff ha v
  let Φ : (Fin k → Fin n → ZMod p) → (E → ZMod p) := fun y e =>
    eval (x_base e.1.2 + ∑ t ∈ e.1.2, a_coeff e.1.2 t • y t) (g e.1.1)
  have hcard_dom : (Fintype.card (Fin k → Fin n → ZMod p) : ℝ) = (p : ℝ) ^ (k * n) := by
    have hnat : Fintype.card (Fin k → Fin n → ZMod p) = p ^ (k * n) := by
      simp [card_pi, ZMod.card, ← pow_mul, mul_comm]
    exact_mod_cast hnat
  have hcard_E : Fintype.card E = E.card := card_coe E
  have hmain := fourier_joint_dist_close Φ (hγ m).le ?_ v
  · rw [hcard_dom, hcard_E] at hmain
    exact hmain
  intro c hc_ne
  have hE_le : E.card ≤ m * 2 ^ k := by
    calc E.card ≤ (univ : Finset (Fin m × Finset (Fin k))).card := card_le_univ _
      _ = m * 2 ^ k := by simp [card_prod, card_finset]
  have hρ_le : ρ m ≤ γ m / ((p : ℝ) ^ E.card) := by
    dsimp only [ρ]
    refine div_le_div_of_nonneg_left (hγ m).le (by positivity) ?_
    exact pow_le_pow_right₀ (by exact_mod_cast hp.out.one_lt.le) hE_le
  rw [hcard_E]
  refine le_trans ?_ hρ_le
  by_contra hgt
  push Not at hgt
  let suppE : Finset E := univ.filter (fun e : E => c e ≠ 0)
  have hsupp_ne : suppE.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hc_ne; funext e
    by_contra hce
    have : e ∈ suppE := mem_filter.mpr ⟨mem_univ _, hce⟩
    rw [hemp] at this; exact notMem_empty e this
  obtain ⟨e_max, he_max_mem, he_max_card⟩ :=
    exists_max_image suppE (fun e : E => e.1.2.card) hsupp_ne
  set I₀ : Finset (Fin k) := e_max.1.2
  set r : ℕ := I₀.card
  have hr_pos : 1 ≤ r := (hE e_max.1 e_max.2).1
  have hr_le_k : r ≤ k := by simpa [r] using card_le_univ I₀
  let coeffI₀ : Fin m → ZMod p := fun i =>
    if hm : (i, I₀) ∈ E then c ⟨(i, I₀), hm⟩ else 0
  let activeI₀ : Finset (Fin m) := univ.filter (fun i : Fin m => coeffI₀ i ≠ 0)
  have hact_ne : activeI₀.Nonempty := by
    refine ⟨e_max.1.1, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    have hm : (e_max.1.1, I₀) ∈ E := e_max.2
    have hne : c e_max ≠ 0 := (mem_filter.mp he_max_mem).2
    simpa [coeffI₀, hm] using hne
  obtain ⟨i₀, hi₀_mem, hi₀_max⟩ :=
    exists_max_image activeI₀ (fun i : Fin m => (g i).totalDegree * (m + 1) + i.1) hact_ne
  have hα_i₀_ne : coeffI₀ i₀ ≠ 0 := (mem_filter.mp hi₀_mem).2
  have hi₀_in_E : (i₀, I₀) ∈ E := by
    by_contra hnot
    exact hα_i₀_ne (dif_neg hnot)
  have hr_le_Δ : r ≤ Δ i₀ := (hE (i₀, I₀) hi₀_in_E).2
  have hα_prec : ∀ j : Fin m, coeffI₀ j ≠ 0 → j = i₀ ∨ prec g j i₀ := by
    intro j hj
    by_cases hjeq : j = i₀
    · exact Or.inl hjeq
    · right
      have hj_mem : j ∈ activeI₀ := mem_filter.mpr ⟨mem_univ _, hj⟩
      have hle := hi₀_max j hj_mem
      have hj_lt : j.1 < m + 1 := by omega
      have hi₀_lt : i₀.1 < m + 1 := by omega
      unfold prec
      by_cases hd : (g j).totalDegree < (g i₀).totalDegree
      · exact Or.inl hd
      · have hdeq : (g j).totalDegree = (g i₀).totalDegree := by nlinarith
        refine Or.inr ⟨hdeq, ?_⟩
        have hne_val : j.1 ≠ i₀.1 := fun h => hjeq (Fin.ext h)
        have hmul_eq : (g j).totalDegree * (m + 1) = (g i₀).totalDegree * (m + 1) := by rw [hdeq]
        omega
  let e_scale : (Fin k → Fin n → ZMod p) ≃ (Fin k → Fin n → ZMod p) :=
    { toFun := fun y t => if t ∈ I₀ then (a_coeff I₀ t)⁻¹ • y t else y t
      invFun := fun y t => if t ∈ I₀ then (a_coeff I₀ t) • y t else y t
      left_inv := fun y => by
        funext t; by_cases ht : t ∈ I₀
        · simp [ht, smul_smul, mul_inv_cancel₀ (ha I₀ t ht)]
        · simp [ht]
      right_inv := fun y => by
        funext t; by_cases ht : t ∈ I₀
        · simp [ht, smul_smul, inv_mul_cancel₀ (ha I₀ t ht)]
        · simp [ht] }
  let h_sc : (Fin k → Fin n → ZMod p) → ZMod p := fun y => ∑ e : E, c e * Φ (e_scale y) e
  have hbias_sc : bias h_sc = bias (fun y => ∑ e : E, c e * Φ y e) := by
    rw [bias_eq_div, bias_eq_div]
    refine congrArg (fun z : ℂ => ‖z‖ / (Fintype.card (Fin k → Fin n → ZMod p) : ℝ)) ?_
    exact sum_equiv e_scale _ _ fun _ => rfl
  let σ : Fin r ≃ I₀ := (equivFinOfCardEq (card_coe I₀)).symm
  let β := {t : Fin k // t ∉ I₀} → Fin n → ZMod p
  let e_split : ((Fin r → Fin n → ZMod p) × β) ≃ (Fin k → Fin n → ZMod p) :=
    { toFun := fun ⟨u, w⟩ t => if ht : t ∈ I₀ then u (σ.symm ⟨t, ht⟩) else w ⟨t, ht⟩
      invFun := fun y => (fun j => y (σ j).1, fun t => y t.1)
      left_inv := fun ⟨u, w⟩ => by
        apply Prod.ext
        · funext j; simp [(σ j).2]
        · funext ⟨t, ht⟩; simp [ht]
      right_inv := fun y => by
        funext t; by_cases ht : t ∈ I₀
        · simp [ht]
        · simp [ht] }
  let h_sp : (Fin r → Fin n → ZMod p) × β → ZMod p := fun q => h_sc (e_split q)
  have hbias_sp : bias h_sp = bias h_sc := by
    rw [bias_eq_div, bias_eq_div, card_congr e_split]
    refine congrArg (fun z : ℂ => ‖z‖ / (Fintype.card (Fin k → Fin n → ZMod p) : ℝ)) ?_
    exact sum_equiv e_split _ _ fun _ => rfl
  have hbias_deriv : ρ' m ≤
      bias (fun q : ((Fin r → Fin n → ZMod p) × β) × (Fin r → Fin n → ZMod p) =>
        ∑ S : Finset (Fin r), (-1 : ZMod p) ^ S.card *
          h_sp (fun j => if j ∈ S then q.1.1 j + q.2 j else q.1.1 j, q.1.2)) := by
    have hρ_le_one : ρ m ≤ 1 := by
      have hle1 : bias (fun y => ∑ e : E, c e * Φ y e) ≤ 1 := bias_le_one _
      linarith
    have h1 : ρ' m ≤ (ρ m) ^ (2 ^ r) := by
      dsimp only [ρ']
      exact pow_le_pow_of_le_one (hρ_pos m).le hρ_le_one (Nat.pow_le_pow_right (by norm_num) hr_le_k)
    have h2 : (ρ m) ^ (2 ^ r) ≤ (bias h_sp) ^ (2 ^ r) := by
      rw [hbias_sp, hbias_sc]
      exact pow_le_pow_left₀ (hρ_pos m).le hgt.le _
    exact h1.trans (h2.trans (kl_lemma_9 h_sp))
  have hderiv_eq : ∀ q : ((Fin r → Fin n → ZMod p) × β) × (Fin r → Fin n → ZMod p),
      (∑ S : Finset (Fin r), (-1 : ZMod p) ^ S.card *
        h_sp (fun j => if j ∈ S then q.1.1 j + q.2 j else q.1.1 j, q.1.2)) =
      ∑ i : Fin m, coeffI₀ i *
        ∑ S : Finset (Fin r), (-1 : ZMod p) ^ S.card *
          eval ((x_base I₀ + ∑ j : Fin r, q.1.1 j) + vecSum q.2 S) (g i) := by
    rintro ⟨⟨u, w⟩, z⟩
    dsimp only [h_sp, h_sc]
    have hmul : ∀ S : Finset (Fin r),
        (-1 : ZMod p) ^ S.card *
          ∑ e : E, c e * Φ (e_scale (e_split (fun j => if j ∈ S then u j + z j else u j, w))) e =
        ∑ e : E, (-1 : ZMod p) ^ S.card *
          (c e * Φ (e_scale (e_split (fun j => if j ∈ S then u j + z j else u j, w))) e) :=
      fun S => mul_sum _ _ _
    simp_rw [hmul]
    rw [sum_comm]
    have hcancel : ∀ e : E, e.1.2 ≠ I₀ →
        (∑ S : Finset (Fin r), (-1 : ZMod p) ^ S.card *
          (c e * Φ (e_scale (e_split (fun j => if j ∈ S then u j + z j else u j, w))) e)) = 0 := by
      intro e hneI
      by_cases hce : c e = 0
      · simp [hce]
      · have hcard_le : e.1.2.card ≤ r :=
          he_max_card e (mem_filter.mpr ⟨mem_univ _, hce⟩)
        have hnot_sub : ¬(I₀ ⊆ e.1.2) := by
          intro hsub
          exact hneI (eq_of_subset_of_card_le hsub hcard_le).symm
        obtain ⟨t₀, ht₀_I₀, ht₀_not⟩ := Finset.not_subset.mp hnot_sub
        let j₀ : Fin r := σ.symm ⟨t₀, ht₀_I₀⟩
        have hj₀_val : (σ j₀).1 = t₀ := by simp [j₀]
        have hindep : ∀ S : Finset (Fin r),
            Φ (e_scale (e_split (fun j => if j ∈ insert j₀ S then u j + z j else u j, w))) e =
            Φ (e_scale (e_split (fun j => if j ∈ S then u j + z j else u j, w))) e := by
          intro S
          dsimp only [Φ]
          apply congrArg (eval · (g e.1.1))
          apply congrArg (x_base e.1.2 + ·)
          refine sum_congr rfl fun t ht => ?_
          have hne_t : t ≠ t₀ := fun h => ht₀_not (h ▸ ht)
          congr 1
          dsimp only [e_scale, e_split, coe_fn_mk]
          by_cases htI : t ∈ I₀
          · simp only [htI, ↓reduceIte, ↓reduceDIte]
            have hne_j : σ.symm ⟨t, htI⟩ ≠ j₀ := by
              intro h; apply hne_t
              have := congrArg (fun a => (σ a).1) h
              simpa [hj₀_val] using this
            simp [hne_j]
          · simp [htI]
        rw [← sum_filter_add_sum_filter_not univ (fun S : Finset (Fin r) => j₀ ∉ S)]
        have hpair :
            ∑ S ∈ univ.filter (fun S : Finset (Fin r) => ¬j₀ ∉ S),
              (-1 : ZMod p) ^ S.card *
                (c e * Φ (e_scale (e_split (fun j => if j ∈ S then u j + z j else u j, w))) e) =
            - ∑ T ∈ univ.filter (fun S : Finset (Fin r) => j₀ ∉ S),
              (-1 : ZMod p) ^ T.card *
                (c e * Φ (e_scale (e_split (fun j => if j ∈ T then u j + z j else u j, w))) e) := by
          rw [← sum_neg_distrib]
          refine sum_bij (fun S _ => S.erase j₀) ?_ ?_ ?_ ?_
          · intro S _; simp
          · intro S₁ hS₁ S₂ hS₂ hEq
            have h1 : j₀ ∈ S₁ := by simpa using (mem_filter.mp hS₁).2
            have h2 : j₀ ∈ S₂ := by simpa using (mem_filter.mp hS₂).2
            rw [← insert_erase h1, ← insert_erase h2, hEq]
          · intro T hT
            have hnot_T : j₀ ∉ T := (mem_filter.mp hT).2
            exact ⟨insert j₀ T, by simp, erase_insert hnot_T⟩
          · intro S hS
            have hmem : j₀ ∈ S := by simpa using (mem_filter.mp hS).2
            have her : j₀ ∉ S.erase j₀ := notMem_erase j₀ S
            conv_lhs => rw [← insert_erase hmem]
            rw [Finset.card_insert_of_notMem her, pow_succ, hindep (S.erase j₀)]
            ring
        rw [hpair, add_neg_cancel]
    rw [← sum_filter_add_sum_filter_not univ (fun e : E => e.1.2 = I₀)]
    have hzero_rest :
        ∑ e ∈ univ.filter (fun e : E => ¬e.1.2 = I₀),
          ∑ S : Finset (Fin r), (-1 : ZMod p) ^ S.card *
            (c e * Φ (e_scale (e_split (fun j => if j ∈ S then u j + z j else u j, w))) e) = 0 :=
      sum_eq_zero fun e he => hcancel e (mem_filter.mp he).2
    rw [hzero_rest, add_zero]
    have hfor_I₀ : ∀ (i : Fin m) (hm : (i, I₀) ∈ E) (S : Finset (Fin r)),
        Φ (e_scale (e_split (fun j => if j ∈ S then u j + z j else u j, w))) ⟨(i, I₀), hm⟩ =
        eval ((x_base I₀ + ∑ j : Fin r, u j) + vecSum z S) (g i) := by
      intro i hm S
      dsimp only [Φ]
      apply congrArg (eval · (g i))
      have hsum_I₀ :
          (∑ t ∈ I₀, a_coeff I₀ t •
            e_scale (e_split (fun j => if j ∈ S then u j + z j else u j, w)) t) =
          (∑ j : Fin r, u j) + vecSum z S := by
        have hstep : ∀ t ∈ I₀,
            a_coeff I₀ t •
              e_scale (e_split (fun j => if j ∈ S then u j + z j else u j, w)) t =
            if h : t ∈ I₀ then
              if σ.symm ⟨t, h⟩ ∈ S then u (σ.symm ⟨t, h⟩) + z (σ.symm ⟨t, h⟩)
              else u (σ.symm ⟨t, h⟩)
            else 0 := by
          intro t ht
          dsimp only [e_scale, e_split, coe_fn_mk]
          simp [ht, smul_smul, mul_inv_cancel₀ (ha I₀ t ht)]
        rw [sum_congr rfl hstep, ← sum_coe_sort I₀]
        rw [← sum_equiv σ _ _ fun j => rfl]
        have hpt : ∀ j : Fin r,
            (if h : (σ j).1 ∈ I₀ then
              if σ.symm ⟨(σ j).1, h⟩ ∈ S then u (σ.symm ⟨(σ j).1, h⟩) + z (σ.symm ⟨(σ j).1, h⟩)
              else u (σ.symm ⟨(σ j).1, h⟩)
            else 0) = u j + if j ∈ S then z j else 0 := by
          intro j
          simp [(σ j).2]
          split_ifs <;> simp
        simp_rw [hpt, sum_add_distrib, ← sum_filter, filter_mem_eq_inter,
          univ_inter]
        rfl
      rw [hsum_I₀]
      ext a; simp [add_assoc]
    have hmatch :
        ∑ i : Fin m, coeffI₀ i *
          ∑ S : Finset (Fin r), (-1 : ZMod p) ^ S.card *
            eval ((x_base I₀ + ∑ j : Fin r, u j) + vecSum z S) (g i) =
        ∑ i ∈ univ.filter (fun i : Fin m => (i, I₀) ∈ E),
          coeffI₀ i * ∑ S : Finset (Fin r), (-1 : ZMod p) ^ S.card *
            eval ((x_base I₀ + ∑ j : Fin r, u j) + vecSum z S) (g i) := by
      rw [← sum_filter_add_sum_filter_not univ (fun i : Fin m => (i, I₀) ∈ E)]
      have h0 : ∑ i ∈ univ.filter (fun i : Fin m => ¬(i, I₀) ∈ E),
          coeffI₀ i * ∑ S : Finset (Fin r), (-1 : ZMod p) ^ S.card *
            eval ((x_base I₀ + ∑ j : Fin r, u j) + vecSum z S) (g i) = 0 := by
        refine sum_eq_zero fun i hi => ?_
        have hnot : (i, I₀) ∉ E := (mem_filter.mp hi).2
        simp [coeffI₀, hnot]
      rw [h0, add_zero]
    rw [hmatch]
    refine sum_bij (fun e _ => e.1.1) ?_ ?_ ?_ ?_
    · intro e he
      have hEq : e.1.2 = I₀ := (mem_filter.mp he).2
      exact mem_filter.mpr ⟨mem_univ _, hEq ▸ e.2⟩
    · intro e₁ he₁ e₂ he₂ hEq
      have h1 : e₁.1.2 = I₀ := (mem_filter.mp he₁).2
      have h2 : e₂.1.2 = I₀ := (mem_filter.mp he₂).2
      exact Subtype.ext (Prod.ext hEq (h1.trans h2.symm))
    · intro i hi
      have hm : (i, I₀) ∈ E := (mem_filter.mp hi).2
      exact ⟨⟨(i, I₀), hm⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
    · intro e he
      have hEq : e.1.2 = I₀ := (mem_filter.mp he).2
      have hm : (e.1.1, I₀) ∈ E := hEq ▸ e.2
      have he_eq : e = ⟨(e.1.1, I₀), hm⟩ := Subtype.ext (Prod.ext rfl hEq)
      rw [he_eq]
      simp only [coeffI₀, hm, ↓reduceDIte, mul_sum]
      refine sum_congr rfl fun S _ => ?_
      rw [hfor_I₀ e.1.1 hm S]; ring
  let H_fun : (Fin n → ZMod p) × (Fin r → Fin n → ZMod p) → ZMod p := fun ⟨W, z⟩ =>
    ∑ i : Fin m, coeffI₀ i *
      ∑ S : Finset (Fin r), (-1 : ZMod p) ^ S.card * eval (W + vecSum z S) (g i)
  have hbias_H : bias H_fun =
      bias (fun q : ((Fin r → Fin n → ZMod p) × β) × (Fin r → Fin n → ZMod p) =>
        ∑ S : Finset (Fin r), (-1 : ZMod p) ^ S.card *
          h_sp (fun j => if j ∈ S then q.1.1 j + q.2 j else q.1.1 j, q.1.2)) := by
    have hrew : (fun q : ((Fin r → Fin n → ZMod p) × β) × (Fin r → Fin n → ZMod p) =>
        ∑ S : Finset (Fin r), (-1 : ZMod p) ^ S.card *
          h_sp (fun j => if j ∈ S then q.1.1 j + q.2 j else q.1.1 j, q.1.2)) =
        fun q => H_fun (x_base I₀ + ∑ j : Fin r, q.1.1 j, q.2) := funext hderiv_eq
    rw [hrew]
    let j0 : Fin r := ⟨0, hr_pos⟩
    let Rest := ({j : Fin r // j ≠ j0} → Fin n → ZMod p) × β
    let eW : ((Fin n → ZMod p) × (Fin r → Fin n → ZMod p)) × Rest ≃
        (((Fin r → Fin n → ZMod p) × β) × (Fin r → Fin n → ZMod p)) :=
      { toFun := fun ⟨⟨W, z⟩, ⟨u_rest, w⟩⟩ =>
          ((fun j => if hj : j = j0 then
              W - x_base I₀ - ∑ t : {j : Fin r // j ≠ j0}, u_rest t
            else u_rest ⟨j, hj⟩, w), z)
        invFun := fun ⟨⟨u, w⟩, z⟩ =>
          ((x_base I₀ + ∑ j : Fin r, u j, z), (fun t => u t.1, w))
        left_inv := fun ⟨⟨W, z⟩, ⟨u_rest, w⟩⟩ => by
          apply Prod.ext
          · apply Prod.ext
            · dsimp only
              rw [← add_sum_erase _ _ (mem_univ j0)]
              have hrest_sum : ∑ j ∈ univ.erase j0,
                  (if hj : j = j0 then W - x_base I₀ - ∑ t : {j : Fin r // j ≠ j0}, u_rest t
                    else u_rest ⟨j, hj⟩) = ∑ t : {j : Fin r // j ≠ j0}, u_rest t := by
                refine sum_bij (fun j hj => (⟨j, ne_of_mem_erase hj⟩ : {j : Fin r // j ≠ j0}))
                  ?_ ?_ ?_ ?_
                · intro _ _; exact mem_univ _
                · intro a _ b _ h; exact congrArg Subtype.val h
                · intro ⟨j, hj⟩ _; exact ⟨j, mem_erase.mpr ⟨hj, mem_univ _⟩, rfl⟩
                · intro j hj; simp [ne_of_mem_erase hj]
              rw [hrest_sum, dif_pos rfl]
              ext a; simp
            · rfl
          · apply Prod.ext
            · funext ⟨j, hj⟩; simp [hj]
            · rfl
        right_inv := fun ⟨⟨u, w⟩, z⟩ => by
          apply Prod.ext
          · apply Prod.ext
            · funext j
              dsimp only
              by_cases hj : j = j0
              · subst hj
                rw [dif_pos rfl, ← add_sum_erase _ _ (mem_univ j0)]
                have hrest_sum : ∑ t : {j : Fin r // j ≠ j0}, u t.1 =
                    ∑ j ∈ univ.erase j0, u j := by
                  symm
                  refine sum_bij (fun j hj => (⟨j, ne_of_mem_erase hj⟩ : {j : Fin r // j ≠ j0}))
                    (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
                    (fun ⟨j, hj⟩ _ => ⟨j, mem_erase.mpr ⟨hj, mem_univ _⟩, rfl⟩)
                    (fun _ _ => rfl)
                rw [hrest_sum]
                ext a; simp
              · simp [hj]
            · rfl
          · rfl }
    have heW_val : ∀ p_ : ((Fin n → ZMod p) × (Fin r → Fin n → ZMod p)) × Rest,
        x_base I₀ + ∑ j : Fin r, (eW p_).1.1 j = p_.1.1 := by
      intro p_
      have := congrArg (fun x => x.1.1) (eW.left_inv p_)
      exact this
    have hsum_all :
        ∑ q : ((Fin r → Fin n → ZMod p) × β) × (Fin r → Fin n → ZMod p),
          addChar p (H_fun (x_base I₀ + ∑ j : Fin r, q.1.1 j, q.2)) =
        (Fintype.card Rest : ℂ) * ∑ a : (Fin n → ZMod p) × (Fin r → Fin n → ZMod p),
          addChar p (H_fun a) := by
      rw [← sum_equiv eW
        (fun p_ => addChar p (H_fun (x_base I₀ + ∑ j : Fin r, (eW p_).1.1 j, (eW p_).2)))
        (fun q => addChar p (H_fun (x_base I₀ + ∑ j : Fin r, q.1.1 j, q.2)))
        (fun _ => rfl), sum_prod_type, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      have hconst : ∀ b : Rest,
          addChar p (H_fun (x_base I₀ + ∑ j : Fin r, (eW (a, b)).1.1 j, (eW (a, b)).2)) =
          addChar p (H_fun a) := fun b => by
        rw [heW_val (a, b)]; rfl
      simp_rw [hconst, sum_const, card_univ, nsmul_eq_mul]
    rw [bias_eq_div, bias_eq_div, ← card_congr eW, hsum_all, norm_mul,
      norm_natCast, mul_comm (Fintype.card Rest : ℝ)]
    have hRne : (Fintype.card Rest : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr card_ne_zero
    simp only [card_prod, Nat.cast_mul]
    rw [mul_div_mul_right _ _ hRne]
  let Nv : ℕ := (r + 1) * n
  let eVar : (Fin (r + 1) × Fin n) ≃ Fin Nv :=
    (equivFinOfCardEq (by simp [Nv])).symm.symm
  let pack : (Fin n → ZMod p) × (Fin r → Fin n → ZMod p) ≃ (Fin Nv → ZMod p) :=
    { toFun := fun ⟨W, z⟩ idx =>
        let q := eVar.symm idx
        Fin.cases W z q.1 q.2
      invFun := fun v =>
        (fun a => v (eVar (0, a)), fun j a => v (eVar (j.succ, a)))
      left_inv := fun ⟨W, z⟩ => by
        apply Prod.ext
        · funext a; simp
        · funext j a; simp
      right_inv := fun v => by
        funext idx
        dsimp only
        rcases hq : eVar.symm idx with ⟨q1, q2⟩
        have hidx : eVar (q1, q2) = idx := by rw [← hq, eVar.apply_symm_apply]
        dsimp only
        refine Fin.cases ?_ (fun j => ?_) q1 hidx
        · intro h; simp only [cases_zero, h]
        · intro h; simp only [cases_succ, h] }
  let linSub (S : Finset (Fin r)) : Fin n → MvPolynomial (Fin Nv) (ZMod p) := fun a =>
    MvPolynomial.X (eVar (0, a)) + ∑ j ∈ S, MvPolynomial.X (eVar (j.succ, a))
  have hlin_deg : ∀ S a, (linSub S a).totalDegree ≤ 1 := by
    intro S a
    have hX : ∀ idx : Fin Nv, (MvPolynomial.X idx : MvPolynomial (Fin Nv) (ZMod p)).totalDegree ≤ 1 := by
      intro idx
      rw [MvPolynomial.X]
      exact (totalDegree_monomial_le _ _).trans (by simp)
    refine (totalDegree_add _ _).trans (max_le (hX _) ?_)
    refine (totalDegree_finsetSum _ _).trans ?_
    exact Finset.sup_le fun j _ => hX _
  let H_poly : MvPolynomial (Fin Nv) (ZMod p) :=
    ∑ i : Fin m, MvPolynomial.C (coeffI₀ i) *
      ∑ S : Finset (Fin r), MvPolynomial.C ((-1 : ZMod p) ^ S.card) *
        MvPolynomial.aeval (linSub S) (g i)
  have hH_deg : H_poly.totalDegree ≤ D := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun S _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_aeval_linear_le (linSub S) (hlin_deg S) (g i)).trans (hD i)
  have hH_eval : ∀ W z, eval (pack (W, z)) H_poly = H_fun (W, z) := by
    intro W z
    simp only [H_poly, H_fun, map_sum, map_mul, eval_C]
    refine sum_congr rfl fun i _ => ?_
    congr 1
    refine sum_congr rfl fun S _ => ?_
    congr 1
    have hsub_eval : ∀ Q : MvPolynomial (Fin n) (ZMod p),
        eval (pack (W, z)) (MvPolynomial.aeval (linSub S) Q) =
        eval (W + vecSum z S) Q := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
      | mul_X p₁ a hp₁ =>
        simp only [map_mul, aeval_X, eval_X, hp₁]
        congr 1
        simp only [linSub, map_add, map_sum, eval_X, pack, coe_fn_mk,
          Equiv.symm_apply_apply, cases_zero, cases_succ, Pi.add_apply, vecSum,
          Finset.sum_apply]
    exact hsub_eval (g i)
  have hbias_poly : ρ' m ≤ bias (fun v : Fin Nv → ZMod p => eval v H_poly) := by
    have hEq : bias (fun v : Fin Nv → ZMod p => eval v H_poly) = bias H_fun := by
      rw [bias_eq_div, bias_eq_div, card_congr pack]
      refine congrArg (fun z : ℂ => ‖z‖ / (Fintype.card (Fin Nv → ZMod p) : ℝ)) ?_
      exact (sum_equiv pack _ _ fun ⟨W, z⟩ => by rw [hH_eval W z]).symm
    rw [hEq, hbias_H]
    exact hbias_deriv
  obtain ⟨s, hs_le, shift, hshift_det⟩ := hC_ih m Nv H_poly hH_deg hbias_poly
  let activeDeg : Finset (Fin m) :=
    univ.filter (fun i : Fin m => (g i).totalDegree ≤ (g i₀).totalDegree)
  let Idx := Fin s × activeDeg × Finset (Fin r)
  set T : ℕ := Fintype.card Idx
  have hT_le : T ≤ ℱ m := by
    have h1 : T ≤ s * m * 2 ^ r := by
      dsimp only [T, Idx]
      simp only [card_prod, card_fin, card_finset, card_coe]
      have hact_le : activeDeg.card ≤ m := by simpa using card_le_univ activeDeg
      rw [mul_assoc]
      exact Nat.mul_le_mul_left s (Nat.mul_le_mul_right (2 ^ r) hact_le)
    have h2 : s * m * 2 ^ r ≤ C_ih m * m * 2 ^ k :=
      Nat.mul_le_mul (Nat.mul_le_mul_right m hs_le) (Nat.pow_le_pow_right (by norm_num) hr_le_k)
    have h3 : C_ih m * m * 2 ^ k ≤ ℱ₀ m := by dsimp only [ℱ₀]; omega
    exact (h1.trans h2).trans (h3.trans (hℱ_ge m))
  let eIdx : Fin T ≃ Idx := (Fintype.equivFin Idx).symm
  let u_sh (t : Fin s) : Fin n → ZMod p := (pack.symm (shift t)).1
  let v_sh (t : Fin s) : Fin r → Fin n → ZMod p := (pack.symm (shift t)).2
  let h_new : Fin T → MvPolynomial (Fin n) (ZMod p) := fun α =>
    let q := eIdx α
    polyDeriv (u_sh q.1 + vecSum (v_sh q.1) q.2.2) (g q.2.1.1)
  have hh_new_der : ∀ α : Fin T, ∃ (j : Fin m) (a : Fin n → ZMod p),
      (g j).totalDegree ≤ (g i₀).totalDegree ∧ h_new α = polyDeriv a (g j) := fun α =>
    ⟨(eIdx α).2.1.1, u_sh (eIdx α).1 + vecSum (v_sh (eIdx α).1) (eIdx α).2.2,
      (mem_filter.mp (eIdx α).2.1.2).2, rfl⟩
  refine hreg.2 r i₀ univ (by simpa using hr_le_Δ) T hT_le h_new hh_new_der ?_
  intro W W' z z' hg_agree hh_agree
  have hH_eq : H_fun (W, z) = H_fun (W', z') := by
    rw [← hH_eval W z, ← hH_eval W' z']
    refine hshift_det (pack (W, z)) (pack (W', z')) fun t => ?_
    rw [eval_polyDeriv, eval_polyDeriv]
    have hpack_add : ∀ (X : Fin n → ZMod p) (Y : Fin r → Fin n → ZMod p),
        pack (X, Y) + shift t = pack (X + u_sh t, Y + v_sh t) := by
      intro X Y
      have hsh : shift t = pack (u_sh t, v_sh t) := (pack.apply_symm_apply (shift t)).symm
      rw [hsh]
      funext idx
      simp only [pack, coe_fn_mk, Pi.add_apply]
      rcases eVar.symm idx with ⟨q1, q2⟩
      refine Fin.cases ?_ (fun j => ?_) q1 <;> simp
    rw [hpack_add W z, hpack_add W' z', hH_eval, hH_eval, hH_eval, hH_eval]
    dsimp only [H_fun]
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hα : coeffI₀ i = 0
    · simp [hα]
    · rw [← mul_sub, ← mul_sub, ← sum_sub_distrib, ← sum_sub_distrib]
      congr 1
      refine sum_congr rfl fun S _ => ?_
      rw [← mul_sub, ← mul_sub]
      congr 1
      have hdeg_le : (g i).totalDegree ≤ (g i₀).totalDegree := by
        rcases hα_prec i hα with rfl | hpr
        · exact le_rfl
        · exact deg_le_of_prec g hpr
      have hi_mem : i ∈ activeDeg := mem_filter.mpr ⟨mem_univ _, hdeg_le⟩
      have harg : ∀ (X : Fin n → ZMod p) (Y : Fin r → Fin n → ZMod p),
          X + u_sh t + vecSum (Y + v_sh t) S =
          (X + vecSum Y S) + (u_sh t + vecSum (v_sh t) S) := by
        intro X Y
        simp only [vecSum, Pi.add_apply, sum_add_distrib]
        ext a; simp; abel
      rw [harg W z, harg W' z', ← eval_polyDeriv, ← eval_polyDeriv]
      let α : Fin T := eIdx.symm (t, ⟨i, hi_mem⟩, S)
      have hα_eq : h_new α = polyDeriv (u_sh t + vecSum (v_sh t) S) (g i) := by
        dsimp only [h_new, α]; rw [eIdx.apply_symm_apply]
      rw [← hα_eq]
      exact hh_agree α S (Finset.subset_univ S)
  have hpeel : ∀ (X : Fin n → ZMod p) (Y : Fin r → Fin n → ZMod p),
      H_fun (X, Y) =
      coeffI₀ i₀ * ((-1 : ZMod p) ^ r * eval (X + vecSum Y univ) (g i₀)) +
      (coeffI₀ i₀ * ∑ S ∈ (univ : Finset (Finset (Fin r))).erase univ,
          (-1 : ZMod p) ^ S.card * eval (X + vecSum Y S) (g i₀) +
        ∑ i ∈ univ.erase i₀, coeffI₀ i *
          ∑ S : Finset (Fin r), (-1 : ZMod p) ^ S.card * eval (X + vecSum Y S) (g i)) := by
    intro X Y
    dsimp only [H_fun]
    rw [← add_sum_erase _ _ (mem_univ i₀)]
    rw [← add_sum_erase _ _ (mem_univ (univ : Finset (Fin r)))]
    simp only [card_univ, card_fin]
    ring
  have hrest_eq :
      (coeffI₀ i₀ * ∑ S ∈ (univ : Finset (Finset (Fin r))).erase univ,
          (-1 : ZMod p) ^ S.card * eval (W + vecSum z S) (g i₀) +
        ∑ i ∈ univ.erase i₀, coeffI₀ i *
          ∑ S : Finset (Fin r), (-1 : ZMod p) ^ S.card * eval (W + vecSum z S) (g i)) =
      (coeffI₀ i₀ * ∑ S ∈ (univ : Finset (Finset (Fin r))).erase univ,
          (-1 : ZMod p) ^ S.card * eval (W' + vecSum z' S) (g i₀) +
        ∑ i ∈ univ.erase i₀, coeffI₀ i *
          ∑ S : Finset (Fin r), (-1 : ZMod p) ^ S.card * eval (W' + vecSum z' S) (g i)) := by
    congr 1
    · congr 1
      refine sum_congr rfl fun S hS => ?_
      congr 1
      have hS_lt : S.card < (univ : Finset (Fin r)).card :=
        card_lt_card (ssubset_univ_iff.mpr (ne_of_mem_erase hS))
      exact hg_agree i₀ S (Finset.subset_univ S) (Or.inl hS_lt)
    · refine sum_congr rfl fun i hi => ?_
      by_cases hα : coeffI₀ i = 0
      · simp [hα]
      · congr 1
        refine sum_congr rfl fun S _ => ?_
        congr 1
        by_cases hS : S = univ
        · subst hS
          have hpr : prec g i i₀ := (hα_prec i hα).resolve_left (ne_of_mem_erase hi)
          exact hg_agree i univ (Finset.subset_univ _) (Or.inr ⟨rfl, hpr⟩)
        · have hS_lt : S.card < (univ : Finset (Fin r)).card :=
            card_lt_card (ssubset_univ_iff.mpr hS)
          exact hg_agree i S (Finset.subset_univ S) (Or.inl hS_lt)
  rw [hpeel W z, hpeel W' z'] at hH_eq
  have hmul : (coeffI₀ i₀ * (-1 : ZMod p) ^ r) * eval (W + vecSum z univ) (g i₀) =
      (coeffI₀ i₀ * (-1 : ZMod p) ^ r) * eval (W' + vecSum z' univ) (g i₀) := by
    linear_combination hH_eq - hrest_eq
  have hunit : coeffI₀ i₀ * (-1 : ZMod p) ^ r ≠ 0 :=
    mul_ne_zero hα_i₀_ne (pow_ne_zero r (neg_ne_zero.mpr one_ne_zero))
  exact mul_left_cancel₀ hunit hmul
def validPairs (m k : ℕ) (Δ : Fin m → ℕ) : Finset (Fin m × Finset (Fin k)) :=
  univ.filter fun e => 1 ≤ e.2.card ∧ e.2.card ≤ Δ e.1
lemma kl_cor_8 {p D : ℕ} [hp : Fact p.Prime] (ih : KLHyp p D)
    (k : ℕ) (γ : ℕ → ℝ) (hγ : ∀ m : ℕ, 0 < γ m) :
    ∃ (ℱ : ℕ → ℕ), Monotone ℱ ∧
      ∀ {n m : ℕ} {g : Fin m → MvPolynomial (Fin n) (ZMod p)} {Δ : Fin m → ℕ},
        (∀ i : Fin m, (g i).totalDegree ≤ D) →
        IsStrongReg ℱ g Δ →
        ∀ (x x' : Fin n → ZMod p) (y' : Fin k → Fin n → ZMod p),
          (∀ i : Fin m, eval x (g i) = eval x' (g i)) →
          |((univ.filter (fun y : Fin k → Fin n → ZMod p =>
              ∀ (i : Fin m) (I : Finset (Fin k)),
                eval (x + vecSum y I) (g i) =
                eval (x' + vecSum y' I) (g i))).card : ℝ) -
            (p : ℝ) ^ (k * n) / ((p : ℝ) ^ (validPairs m k Δ).card)| ≤
          γ m * ((p : ℝ) ^ (k * n) / ((p : ℝ) ^ (validPairs m k Δ).card)) := by
  classical
  obtain ⟨ℱ, hℱ_mono, hL7⟩ := kl_lemma_7 ih k γ hγ
  refine ⟨ℱ, hℱ_mono, ?_⟩
  intro n m g Δ hD hreg x x' y' hx
  let E := validPairs m k Δ
  have hE : ∀ e ∈ E, 1 ≤ e.2.card ∧ e.2.card ≤ Δ e.1 := fun e he => (mem_filter.mp he).2
  let v : E → ZMod p := fun e => eval (x' + vecSum y' e.1.2) (g e.1.1)
  have h7 := hL7 hD hreg E hE (fun _ => x) (fun _ _ => 1) (fun _ _ _ => one_ne_zero) v
  have hfilt :
      (univ.filter (fun y : Fin k → Fin n → ZMod p =>
        ∀ (i : Fin m) (I : Finset (Fin k)),
          eval (x + vecSum y I) (g i) =
          eval (x' + vecSum y' I) (g i))) =
      (univ.filter (fun y : Fin k → Fin n → ZMod p =>
        (fun e : E => eval (x + ∑ t ∈ e.1.2, (1 : ZMod p) • y t) (g e.1.1)) = v)) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, one_smul]
    constructor
    · intro hall; funext e; exact hall e.1.1 e.1.2
    · intro heq
      refine kl_lemma_6 hreg.1 x x' y y' fun j J hJ => ?_
      by_cases h0 : J.card = 0
      · have hJe : J = ∅ := card_eq_zero.mp h0
        subst hJe; simpa [vecSum] using hx j
      · have hm : (j, J) ∈ E := by
          simp only [E, validPairs, mem_filter, mem_univ, true_and]
          exact ⟨by omega, hJ⟩
        exact congrFun heq ⟨(j, J), hm⟩
  rw [hfilt]
  exact h7
end AlmostIndependence
section Theorem2
noncomputable def region {p n m : ℕ} [NeZero p] (g : Fin m → MvPolynomial (Fin n) (ZMod p))
    (c : Fin m → ZMod p) : Finset (Fin n → ZMod p) :=
  univ.filter fun x => ∀ i : Fin m, eval x (g i) = c i
lemma kl_lemma_12 {p n m : ℕ} [hp : Fact p.Prime]
    {g : Fin m → MvPolynomial (Fin n) (ZMod p)} {Δ : Fin m → ℕ}
    (h1 : ∀ i : Fin m, 1 ≤ Δ i)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_lt : γ < ((p : ℝ) ^ m)⁻¹)
    (hcor1 : ∀ (x x' : Fin n → ZMod p) (y' : Fin 1 → Fin n → ZMod p),
      (∀ i : Fin m, eval x (g i) = eval x' (g i)) →
      |((univ.filter (fun y : Fin 1 → Fin n → ZMod p =>
          ∀ (i : Fin m) (I : Finset (Fin 1)),
            eval (x + vecSum y I) (g i) =
            eval (x' + vecSum y' I) (g i))).card : ℝ) -
        (p : ℝ) ^ (1 * n) / ((p : ℝ) ^ (validPairs m 1 Δ).card)| ≤
      γ * ((p : ℝ) ^ (1 * n) / ((p : ℝ) ^ (validPairs m 1 Δ).card))) :
    ∀ c : Fin m → ZMod p,
      |((region g c).card : ℝ) - (p : ℝ) ^ n / ((p : ℝ) ^ m)| ≤
        γ * ((p : ℝ) ^ n / ((p : ℝ) ^ m)) := by
  classical
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hVP1 : (validPairs m 1 Δ).card = m := by
    have hbij : (validPairs m 1 Δ).card = (univ : Finset (Fin m)).card := by
      refine card_bij (fun e _ => e.1) (fun _ _ => mem_univ _) ?_ ?_
      · intro e₁ he₁ e₂ he₂ hEq
        have h1c : e₁.2.card = 1 := by
          have := (mem_filter.mp he₁).2.1
          have := card_le_univ e₁.2
          simp at this; omega
        have h2c : e₂.2.card = 1 := by
          have := (mem_filter.mp he₂).2.1
          have := card_le_univ e₂.2
          simp at this; omega
        have h1e : e₁.2 = {0} := by
          obtain ⟨a, ha⟩ := card_eq_one.mp h1c; fin_cases a; exact ha
        have h2e : e₂.2 = {0} := by
          obtain ⟨a, ha⟩ := card_eq_one.mp h2c; fin_cases a; exact ha
        exact Prod.ext hEq (h1e.trans h2e.symm)
      · intro i _
        exact ⟨(i, {0}), mem_filter.mpr ⟨mem_univ _, by simp, by simpa using h1 i⟩, rfl⟩
    simpa using hbij
  have hnonempty : ∀ c : Fin m → ZMod p, (region g c).Nonempty →
      |((region g c).card : ℝ) - (p : ℝ) ^ n / ((p : ℝ) ^ m)| ≤
        γ * ((p : ℝ) ^ n / ((p : ℝ) ^ m)) := by
    intro c ⟨x, hx⟩
    have hxc : ∀ i : Fin m, eval x (g i) = c i := by
      simpa only [region, mem_filter, mem_univ, true_and] using hx
    have hc1 := hcor1 x x 0 (fun _ => rfl)
    rw [hVP1, one_mul] at hc1
    have hcard_eq :
        (univ.filter (fun y : Fin 1 → Fin n → ZMod p =>
          ∀ (i : Fin m) (I : Finset (Fin 1)),
            eval (x + vecSum y I) (g i) =
            eval (x + vecSum (0 : Fin 1 → Fin n → ZMod p) I) (g i))).card =
        (region g c).card := by
      refine card_bij (fun y _ => x + y 0) ?_ ?_ ?_
      · intro y hy
        have hall := (mem_filter.mp hy).2
        simp only [region, mem_filter, mem_univ, true_and]
        intro i
        have h := hall i {0}
        simpa [vecSum, hxc i] using h
      · intro y₁ _ y₂ _ hEq
        funext j; fin_cases j
        exact add_left_cancel hEq
      · intro z hz
        have hzc : ∀ i : Fin m, eval z (g i) = c i := by
          simpa only [region, mem_filter, mem_univ, true_and] using hz
        refine ⟨fun _ => z - x, mem_filter.mpr ⟨mem_univ _, fun i I => ?_⟩, by simp⟩
        by_cases h0 : (0 : Fin 1) ∈ I
        · have hI : I = {0} := by ext a; fin_cases a; simp [h0]
          subst hI; simp [vecSum, hzc i, hxc i]
        · have hI : I = ∅ := by ext a; fin_cases a; simp [h0]
          subst hI; simp [vecSum]
    rw [← hcard_eq]
    exact hc1
  intro c₀
  by_cases hne : (region g c₀).Nonempty
  · exact hnonempty c₀ hne
  · exfalso
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have htot : ∑ c : Fin m → ZMod p, ((region g c).card : ℝ) = (p : ℝ) ^ n := by
      have hnat : ∑ c : Fin m → ZMod p, (region g c).card = Fintype.card (Fin n → ZMod p) := by
        have h1 : ∀ c : Fin m → ZMod p,
            (region g c).card = ∑ x : Fin n → ZMod p,
              if (fun i => eval x (g i)) = c then (1 : ℕ) else 0 := by
          intro c
          have hfeq : region g c =
              univ.filter (fun x : Fin n → ZMod p => (fun i => eval x (g i)) = c) := by
            ext x; simp only [region, mem_filter, mem_univ, true_and, funext_iff]
          rw [hfeq, Finset.card_eq_sum_ones, sum_filter]
        simp_rw [h1]
        rw [sum_comm]
        have h2 : ∀ x : Fin n → ZMod p,
            (∑ c : Fin m → ZMod p, if (fun i => eval x (g i)) = c then (1 : ℕ) else 0) = 1 := by
          intro x
          rw [sum_eq_single (fun i => eval x (g i))]
          · simp
          · intro c _ hc; simp [Ne.symm hc]
          · intro h; exact (h (mem_univ _)).elim
        simp [h2]
      have hcard : Fintype.card (Fin n → ZMod p) = p ^ n := by simp [card_pi, ZMod.card]
      rw [hcard] at hnat
      exact_mod_cast hnat
    have hupper : ∑ c : Fin m → ZMod p, ((region g c).card : ℝ) ≤
        (((p : ℝ) ^ m - 1) * (1 + γ)) * ((p : ℝ) ^ n / ((p : ℝ) ^ m)) := by
      rw [← add_sum_erase _ _ (mem_univ c₀), hne, card_empty, Nat.cast_zero,
        zero_add]
      calc ∑ c ∈ univ.erase c₀, ((region g c).card : ℝ)
          ≤ ∑ _c ∈ univ.erase c₀, (1 + γ) * ((p : ℝ) ^ n / ((p : ℝ) ^ m)) := by
            refine sum_le_sum fun c _ => ?_
            by_cases hne' : (region g c).Nonempty
            · have := (abs_le.mp (hnonempty c hne')).2
              linarith
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne']
              simp; positivity
        _ = ((univ.erase c₀).card : ℝ) * ((1 + γ) * ((p : ℝ) ^ n / ((p : ℝ) ^ m))) := by
            rw [sum_const, nsmul_eq_mul]
        _ = (((p : ℝ) ^ m - 1) * (1 + γ)) * ((p : ℝ) ^ n / ((p : ℝ) ^ m)) := by
            have hcard_er : ((univ.erase c₀).card : ℝ) = (p : ℝ) ^ m - 1 := by
              have h1 : (univ.erase c₀).card = p ^ m - 1 := by
                rw [card_erase_of_mem (mem_univ c₀), card_univ,
                  card_pi, prod_const, card_univ, card_fin, ZMod.card]
              have hge1 : 1 ≤ p ^ m := Nat.one_le_pow m p hp.out.pos
              rw [h1, Nat.cast_sub hge1]; push_cast; rfl
            rw [hcard_er]; ring
    have hpm_pos : (0 : ℝ) < (p : ℝ) ^ m := by positivity
    have hlt1 : ((p : ℝ) ^ m - 1) * (1 + γ) < (p : ℝ) ^ m := by
      have h1 : γ * (p : ℝ) ^ m < 1 := by
        calc γ * (p : ℝ) ^ m < ((p : ℝ) ^ m)⁻¹ * (p : ℝ) ^ m :=
              mul_lt_mul_of_pos_right hγ_lt hpm_pos
          _ = 1 := inv_mul_cancel₀ hpm_pos.ne'
      nlinarith
    have hstrict : (((p : ℝ) ^ m - 1) * (1 + γ)) * ((p : ℝ) ^ n / ((p : ℝ) ^ m)) < (p : ℝ) ^ n := by
      have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := by positivity
      calc (((p : ℝ) ^ m - 1) * (1 + γ)) * ((p : ℝ) ^ n / ((p : ℝ) ^ m))
          < (p : ℝ) ^ m * ((p : ℝ) ^ n / ((p : ℝ) ^ m)) :=
            mul_lt_mul_of_pos_right hlt1 (by positivity)
        _ = (p : ℝ) ^ n := mul_div_cancel₀ _ hpm_pos.ne'
    linarith
lemma kl_lemma_14_part2 {p n m d : ℕ} [hp : Fact p.Prime]
    {g : Fin m → MvPolynomial (Fin n) (ZMod p)} {Δ : Fin m → ℕ}
    (h1 : ∀ i : Fin m, 1 ≤ Δ i)
    {γ : ℝ} (_hγ_pos : 0 < γ)
    (hL7 : ∀ (E : Finset (Fin m × Finset (Fin (2 * d + 1)))),
      (∀ e ∈ E, 1 ≤ e.2.card ∧ e.2.card ≤ Δ e.1) →
      ∀ (x_base : Finset (Fin (2 * d + 1)) → Fin n → ZMod p)
        (a_coeff : Finset (Fin (2 * d + 1)) → Fin (2 * d + 1) → ZMod p),
        (∀ I : Finset (Fin (2 * d + 1)), ∀ t ∈ I, a_coeff I t ≠ 0) →
      ∀ (v : E → ZMod p),
        |((univ.filter (fun w : Fin (2 * d + 1) → Fin n → ZMod p =>
            (fun e : E => eval
              (x_base e.1.2 + ∑ t ∈ e.1.2, a_coeff e.1.2 t • w t) (g e.1.1)) = v)).card : ℝ) -
          (p : ℝ) ^ ((2 * d + 1) * n) / ((p : ℝ) ^ E.card)| ≤
        γ * ((p : ℝ) ^ ((2 * d + 1) * n) / ((p : ℝ) ^ E.card)))
    (c : Fin m → ZMod p) (x : Fin n → ZMod p) (_hx : x ∈ region g c)
    (I₀ : Finset (Fin (d + 1))) (hI₀ : I₀.Nonempty) :
    ((univ.filter (fun q : (Fin (d + 1) → Fin n → ZMod p) × (Fin (d + 1) → Fin n → ZMod p) =>
        vecSum q.1 I₀ = vecSum q.2 I₀ ∧
        (∀ I : Finset (Fin (d + 1)), x + vecSum q.1 I ∈ region g c) ∧
        (∀ I : Finset (Fin (d + 1)), x + vecSum q.2 I ∈ region g c))).card : ℝ) ≤
      (1 + γ) * ((p : ℝ) ^ ((2 * d + 1) * n) /
        ((p : ℝ) ^ (2 * (validPairs m (d + 1) Δ).card - m))) := by
  classical
  obtain ⟨s, hs⟩ := hI₀
  let e_rest : Fin d ≃ {t : Fin (d + 1) // t ≠ s} :=
    { toFun := fun u => ⟨s.succAbove u, succAbove_ne s u⟩
      invFun := fun ⟨t, ht⟩ => Classical.choose (exists_succAbove_eq ht)
      left_inv := fun u => by
        dsimp only
        exact Fin.succAbove_right_injective (Classical.choose_spec (exists_succAbove_eq (succAbove_ne s u)))
      right_inv := fun ⟨t, ht⟩ => Subtype.ext (Classical.choose_spec (exists_succAbove_eq ht)) }
  let idx_s : Fin (2 * d + 1) := ⟨0, by omega⟩
  let idx_Y : Fin (d + 1) → Fin (2 * d + 1) := fun t =>
    if ht : t = s then idx_s else ⟨1 + (e_rest.symm ⟨t, ht⟩).1, by omega⟩
  let idx_Z : Fin (d + 1) → Fin (2 * d + 1) := fun t =>
    if ht : t = s then idx_s else ⟨1 + d + (e_rest.symm ⟨t, ht⟩).1, by omega⟩
  have hidx_Y_inj : Function.Injective idx_Y := by
    intro t₁ t₂ hEq
    dsimp only [idx_Y] at hEq
    split_ifs at hEq with h1 h2 h2
    · exact h1.trans h2.symm
    · exfalso; have := congrArg Fin.val hEq; dsimp [idx_s] at this; omega
    · exfalso; have := congrArg Fin.val hEq; dsimp [idx_s] at this; omega
    · have hv : (e_rest.symm ⟨t₁, h1⟩).1 = (e_rest.symm ⟨t₂, h2⟩).1 := by
        have := congrArg Fin.val hEq; dsimp at this; omega
      have hsub := e_rest.symm.injective (Fin.ext hv)
      exact congrArg Subtype.val hsub
  have hidx_Z_inj : Function.Injective idx_Z := by
    intro t₁ t₂ hEq
    dsimp only [idx_Z] at hEq
    split_ifs at hEq with h1 h2 h2
    · exact h1.trans h2.symm
    · exfalso; have := congrArg Fin.val hEq; dsimp [idx_s] at this; omega
    · exfalso; have := congrArg Fin.val hEq; dsimp [idx_s] at this; omega
    · have hv : (e_rest.symm ⟨t₁, h1⟩).1 = (e_rest.symm ⟨t₂, h2⟩).1 := by
        have := congrArg Fin.val hEq; dsimp at this; omega
      have hsub := e_rest.symm.injective (Fin.ext hv)
      exact congrArg Subtype.val hsub
  have hidx_disj : ∀ t₁ t₂ : Fin (d + 1), idx_Y t₁ = idx_Z t₂ → t₁ = s ∧ t₂ = s := by
    intro t₁ t₂ hEq
    dsimp only [idx_Y, idx_Z] at hEq
    split_ifs at hEq with h1 h2 h2
    · exact ⟨h1, h2⟩
    · exfalso; have := congrArg Fin.val hEq; dsimp [idx_s] at this; omega
    · exfalso; have := congrArg Fin.val hEq; dsimp [idx_s] at this; omega
    · exfalso; have := congrArg Fin.val hEq; dsimp at this
      have := (e_rest.symm ⟨t₁, h1⟩).isLt; omega
  let fromW_Y : (Fin (2 * d + 1) → Fin n → ZMod p) → (Fin (d + 1) → Fin n → ZMod p) := fun w t =>
    if ht : t = s then w idx_s - ∑ u ∈ I₀.erase s, w (idx_Y u) else w (idx_Y t)
  let fromW_Z : (Fin (2 * d + 1) → Fin n → ZMod p) → (Fin (d + 1) → Fin n → ZMod p) := fun w t =>
    if ht : t = s then w idx_s - ∑ u ∈ I₀.erase s, w (idx_Z u) else w (idx_Z t)
  let toW : (Fin (d + 1) → Fin n → ZMod p) × (Fin (d + 1) → Fin n → ZMod p) →
      (Fin (2 * d + 1) → Fin n → ZMod p) := fun ⟨y, z⟩ idx =>
    if h0 : idx.1 = 0 then vecSum y I₀
    else if h1 : idx.1 < 1 + d then y (e_rest ⟨idx.1 - 1, by omega⟩).1
    else z (e_rest ⟨idx.1 - (1 + d), by omega⟩).1
  have htoW_Y : ∀ y z t, t ≠ s → toW (y, z) (idx_Y t) = y t := by
    intro y z t ht
    have hlt : 1 + (e_rest.symm ⟨t, ht⟩).1 < 1 + d := by have := (e_rest.symm ⟨t, ht⟩).isLt; omega
    have hne0 : 1 + (e_rest.symm ⟨t, ht⟩).1 ≠ 0 := by omega
    simp only [toW, idx_Y, dif_neg ht, hne0, ↓reduceDIte, hlt]
    have hfin : (⟨1 + (e_rest.symm ⟨t, ht⟩).1 - 1, by omega⟩ : Fin d) = e_rest.symm ⟨t, ht⟩ := by
      apply Fin.ext; simp
    rw [hfin, e_rest.apply_symm_apply]
  have htoW_Z : ∀ y z t, t ≠ s → toW (y, z) (idx_Z t) = z t := by
    intro y z t ht
    have hne0 : 1 + d + (e_rest.symm ⟨t, ht⟩).1 ≠ 0 := by omega
    have hnot1 : ¬(1 + d + (e_rest.symm ⟨t, ht⟩).1 < 1 + d) := by omega
    simp only [toW, idx_Z, dif_neg ht, hne0, hnot1, ↓reduceDIte]
    have hfin : (⟨1 + d + (e_rest.symm ⟨t, ht⟩).1 - (1 + d), by omega⟩ : Fin d) = e_rest.symm ⟨t, ht⟩ := by
      apply Fin.ext; simp
    rw [hfin, e_rest.apply_symm_apply]
  have hfrom_to : ∀ y z, vecSum y I₀ = vecSum z I₀ →
      fromW_Y (toW (y, z)) = y ∧ fromW_Z (toW (y, z)) = z := by
    intro y z heq
    constructor
    · funext t; by_cases ht : t = s
      · subst t
        simp only [fromW_Y, dif_pos rfl]
        have h0 : toW (y, z) idx_s = vecSum y I₀ := by simp [toW, idx_s]
        have her : ∑ u ∈ I₀.erase s, toW (y, z) (idx_Y u) = ∑ u ∈ I₀.erase s, y u :=
          sum_congr rfl fun u hu => htoW_Y y z u (ne_of_mem_erase hu)
        rw [h0, her, vecSum, ← add_sum_erase _ _ hs]
        ext a; simp
      · simp only [fromW_Y, dif_neg ht]; exact htoW_Y y z t ht
    · funext t; by_cases ht : t = s
      · subst t
        simp only [fromW_Z, dif_pos rfl]
        have h0 : toW (y, z) idx_s = vecSum z I₀ := by simp [toW, idx_s, heq]
        have her : ∑ u ∈ I₀.erase s, toW (y, z) (idx_Z u) = ∑ u ∈ I₀.erase s, z u :=
          sum_congr rfl fun u hu => htoW_Z y z u (ne_of_mem_erase hu)
        rw [h0, her, vecSum, ← add_sum_erase _ _ hs]
        ext a; simp
      · simp only [fromW_Z, dif_neg ht]; exact htoW_Z y z t ht
  let invT : Finset (Fin (d + 1)) → Finset (Fin (d + 1)) := fun I =>
    if s ∈ I then insert s (symmDiff (I.erase s) (I₀.erase s)) else I
  have hinvT_invol : ∀ I, invT (invT I) = I := by
    intro I
    by_cases hsI : s ∈ I
    · have hnot_sd : s ∉ symmDiff (I.erase s) (I₀.erase s) := by
        simp [mem_symmDiff]
      dsimp only [invT]
      rw [if_pos hsI, if_pos (Finset.mem_insert_self s _), erase_insert hnot_sd,
        symmDiff_symmDiff_cancel_right, insert_erase hsI]
    · simp [invT, hsI]
  let coeffI (T : Finset (Fin (d + 1))) (t : Fin (d + 1)) : ZMod p :=
    if s ∈ T ∧ t ∈ I₀.erase s then -1 else 1
  have hcoeff_ne : ∀ T t, coeffI T t ≠ 0 := by
    intro T t; dsimp only [coeffI]; split_ifs
    · exact neg_ne_zero.mpr one_ne_zero
    · exact one_ne_zero
  have hexpand : ∀ (idx : Fin (d + 1) → Fin (2 * d + 1)) (_hidx_s : idx s = idx_s)
      (w : Fin (2 * d + 1) → Fin n → ZMod p) (T : Finset (Fin (d + 1))),
      vecSum (fun t => if t = s then w idx_s - ∑ u ∈ I₀.erase s, w (idx u) else w (idx t)) (invT T) =
      ∑ t ∈ T, coeffI T t • w (idx t) := by
    intro idx hidx_s w T
    by_cases hsT : s ∈ T
    · have hsI : s ∈ invT T := by simp [invT, hsT]
      have hnot_sd : s ∉ symmDiff (T.erase s) (I₀.erase s) := by simp [mem_symmDiff]
      have hI_er : (invT T).erase s = symmDiff (T.erase s) (I₀.erase s) := by
        simp [invT, hsT, erase_insert hnot_sd]
      unfold vecSum
      rw [← add_sum_erase _ _ hsI, hI_er]
      have hs_val : (if s = s then w idx_s - ∑ u ∈ I₀.erase s, w (idx u) else w (idx s)) =
          w (idx s) - ∑ u ∈ I₀.erase s, w (idx u) := by simp [hidx_s]
      have hrest : ∑ u ∈ symmDiff (T.erase s) (I₀.erase s),
            (if u = s then w idx_s - ∑ v ∈ I₀.erase s, w (idx v) else w (idx u)) =
          ∑ u ∈ symmDiff (T.erase s) (I₀.erase s), w (idx u) :=
        sum_congr rfl fun u hu => by
          have hne : u ≠ s := fun h => hnot_sd (h ▸ hu)
          simp [hne]
      rw [hs_val, hrest, ← add_sum_erase _ _ hsT]
      have hc_s : coeffI T s = 1 := by simp [coeffI]
      rw [hc_s, one_smul]
      ext a
      simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : ∀ S : Finset (Fin (d + 1)),
          ∑ u ∈ S, w (idx u) a = ∑ u : Fin (d + 1), if u ∈ S then w (idx u) a else 0 :=
        fun S => by rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      have h2 : ∑ u ∈ T.erase s, coeffI T u * w (idx u) a =
          ∑ u : Fin (d + 1), if u ∈ T.erase s then coeffI T u * w (idx u) a else 0 := by
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      rw [h1 (I₀.erase s), h1 (symmDiff (T.erase s) (I₀.erase s)), h2]
      have hcomb :
          (w (idx s) a - (∑ u : Fin (d + 1), if u ∈ I₀.erase s then w (idx u) a else 0)) +
            (∑ u : Fin (d + 1), if u ∈ symmDiff (T.erase s) (I₀.erase s) then w (idx u) a else 0) =
          w (idx s) a + ∑ u : Fin (d + 1),
            ((if u ∈ symmDiff (T.erase s) (I₀.erase s) then w (idx u) a else 0) -
              (if u ∈ I₀.erase s then w (idx u) a else 0)) := by
        rw [sum_sub_distrib]; ring
      rw [hcomb]
      congr 1
      refine sum_congr rfl fun u _ => ?_
      by_cases hT : u ∈ T.erase s <;> by_cases hI : u ∈ I₀.erase s
      · rw [if_neg (by rw [mem_symmDiff]; tauto), if_pos hI, if_pos hT]
        dsimp only [coeffI]; rw [if_pos ⟨hsT, hI⟩]; ring
      · rw [if_pos (by rw [mem_symmDiff]; tauto), if_neg hI, if_pos hT]
        dsimp only [coeffI]; rw [if_neg (by tauto)]; ring
      · rw [if_pos (by rw [mem_symmDiff]; tauto), if_pos hI, if_neg hT]; ring
      · rw [if_neg (by rw [mem_symmDiff]; tauto), if_neg hI, if_neg hT]; ring
    · simp only [invT, hsT, ↓reduceIte, vecSum]
      refine sum_congr rfl fun t ht => ?_
      have hne : t ≠ s := fun h => hsT (h ▸ ht)
      simp [coeffI, hsT, hne]
  have hexpand_Y : ∀ (w : Fin (2 * d + 1) → Fin n → ZMod p) (T : Finset (Fin (d + 1))),
      vecSum (fromW_Y w) (invT T) = ∑ t ∈ T, coeffI T t • w (idx_Y t) := fun w T =>
    hexpand idx_Y (by simp [idx_Y]) w T
  have hexpand_Z : ∀ (w : Fin (2 * d + 1) → Fin n → ZMod p) (T : Finset (Fin (d + 1))),
      vecSum (fromW_Z w) (invT T) = ∑ t ∈ T, coeffI T t • w (idx_Z t) := fun w T =>
    hexpand idx_Z (by simp [idx_Z]) w T
  let VP := validPairs m (d + 1) Δ
  let mapY : Fin m × Finset (Fin (d + 1)) → Fin m × Finset (Fin (2 * d + 1)) :=
    fun e => (e.1, e.2.image idx_Y)
  let mapZ : Fin m × Finset (Fin (d + 1)) → Fin m × Finset (Fin (2 * d + 1)) :=
    fun e => (e.1, e.2.image idx_Z)
  let E_Y : Finset (Fin m × Finset (Fin (2 * d + 1))) := VP.image mapY
  let E_Z : Finset (Fin m × Finset (Fin (2 * d + 1))) := VP.image mapZ
  let E_all : Finset (Fin m × Finset (Fin (2 * d + 1))) := E_Y ∪ E_Z
  have hEY_card : E_Y.card = VP.card := by
    refine card_image_of_injective VP fun ⟨i₁, T₁⟩ ⟨i₂, T₂⟩ hEq => ?_
    have hi : i₁ = i₂ := congrArg Prod.fst hEq
    have hT : T₁.image idx_Y = T₂.image idx_Y := congrArg Prod.snd hEq
    exact Prod.ext hi (image_injective hidx_Y_inj hT)
  have hEZ_card : E_Z.card = VP.card := by
    refine card_image_of_injective VP fun ⟨i₁, T₁⟩ ⟨i₂, T₂⟩ hEq => ?_
    have hi : i₁ = i₂ := congrArg Prod.fst hEq
    have hT : T₁.image idx_Z = T₂.image idx_Z := congrArg Prod.snd hEq
    exact Prod.ext hi (image_injective hidx_Z_inj hT)
  have hInter_eq : E_Y ∩ E_Z = univ.image (fun i : Fin m => (i, ({idx_s} : Finset (Fin (2 * d + 1))))) := by
    ext ⟨i, S⟩
    simp only [Finset.mem_inter, E_Y, E_Z, Finset.mem_image, mem_univ, true_and, mapY, mapZ]
    constructor
    · rintro ⟨⟨⟨i₁, T₁⟩, h1m, h1e⟩, ⟨⟨i₂, T₂⟩, _, h2e⟩⟩
      have hi1 : i₁ = i := congrArg Prod.fst h1e
      have hS1 : T₁.image idx_Y = S := congrArg Prod.snd h1e
      have hS2 : T₂.image idx_Z = S := congrArg Prod.snd h2e
      have hT1_ne : T₁.Nonempty := by
        have h1pos : 1 ≤ T₁.card :=
          (mem_filter.mp (show (i₁, T₁) ∈ validPairs m (d + 1) Δ from h1m)).2.1
        exact Finset.card_pos.mp (by omega)
      have hS_sub : S = {idx_s} := by
        ext a
        simp only [Finset.mem_singleton]
        constructor
        · intro ha
          rw [← hS1, Finset.mem_image] at ha
          rcases ha with ⟨t₁, _, rfl⟩
          have ha2 : idx_Y t₁ ∈ T₂.image idx_Z := hS2 ▸ hS1 ▸ mem_image_of_mem idx_Y ‹_›
          rcases Finset.mem_image.mp ha2 with ⟨t₂, _, hEq⟩
          have ⟨hts1, _⟩ := hidx_disj t₁ t₂ hEq.symm
          simp [hts1, idx_Y]
        · intro ha; subst ha
          obtain ⟨t₁, ht₁⟩ := hT1_ne
          have ha2 : idx_Y t₁ ∈ T₂.image idx_Z := hS2 ▸ hS1 ▸ mem_image_of_mem idx_Y ht₁
          rcases Finset.mem_image.mp ha2 with ⟨t₂, _, hEq⟩
          have ⟨hts1, _⟩ := hidx_disj t₁ t₂ hEq.symm
          have hmem : idx_Y t₁ ∈ S := hS1 ▸ mem_image_of_mem idx_Y ht₁
          simpa [hts1, idx_Y] using hmem
      exact ⟨i, Prod.ext rfl hS_sub.symm⟩
    · rintro ⟨i', hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      have hm : (i', {s}) ∈ VP :=
        mem_filter.mpr ⟨mem_univ _, by simp, by simpa using h1 i'⟩
      refine ⟨⟨(i', {s}), hm, Prod.ext rfl (by simp [idx_Y])⟩,
        ⟨(i', {s}), hm, Prod.ext rfl (by simp [idx_Z])⟩⟩
  have hInter_card : (E_Y ∩ E_Z).card = m := by
    rw [hInter_eq, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
      card_univ, card_fin]
  have hEall_card : E_all.card = 2 * VP.card - m := by
    have hu := Finset.card_union_add_card_inter E_Y E_Z
    rw [hEY_card, hEZ_card, hInter_card] at hu
    dsimp only [E_all]; omega
  have hEall_valid : ∀ e ∈ E_all, 1 ≤ e.2.card ∧ e.2.card ≤ Δ e.1 := by
    intro e he
    rcases Finset.mem_union.mp he with heY | heZ
    · rcases Finset.mem_image.mp heY with ⟨⟨i, T⟩, hm, rfl⟩
      have hT := (mem_filter.mp hm).2
      simpa [mapY, card_image_of_injective T hidx_Y_inj] using hT
    · rcases Finset.mem_image.mp heZ with ⟨⟨i, T⟩, hm, rfl⟩
      have hT := (mem_filter.mp hm).2
      simpa [mapZ, card_image_of_injective T hidx_Z_inj] using hT
  let a_coeff : Finset (Fin (2 * d + 1)) → Fin (2 * d + 1) → ZMod p := fun S a =>
    if hY : ∃ T : Finset (Fin (d + 1)), T.image idx_Y = S then
      let T := Classical.choose hY
      if ha : ∃ t ∈ T, idx_Y t = a then coeffI T (Classical.choose ha) else 1
    else if hZ : ∃ T : Finset (Fin (d + 1)), T.image idx_Z = S then
      let T := Classical.choose hZ
      if ha : ∃ t ∈ T, idx_Z t = a then coeffI T (Classical.choose ha) else 1
    else 1
  have ha_ne : ∀ S a, a ∈ S → a_coeff S a ≠ 0 := by
    intro S a _
    dsimp only [a_coeff]
    split_ifs <;> first | exact hcoeff_ne _ _ | exact one_ne_zero
  have hsum_Y : ∀ (w : Fin (2 * d + 1) → Fin n → ZMod p) (T : Finset (Fin (d + 1))),
      ∑ a ∈ T.image idx_Y, a_coeff (T.image idx_Y) a • w a = vecSum (fromW_Y w) (invT T) := by
    intro w T
    rw [sum_image (fun t₁ _ t₂ _ h => hidx_Y_inj h), hexpand_Y w T]
    refine sum_congr rfl fun t ht => ?_
    congr 1
    have hY : ∃ T' : Finset (Fin (d + 1)), T'.image idx_Y = T.image idx_Y := ⟨T, rfl⟩
    have hTeq : Classical.choose hY = T :=
      image_injective hidx_Y_inj (Classical.choose_spec hY)
    dsimp only [a_coeff]
    rw [dif_pos hY]
    have ha : ∃ t' ∈ Classical.choose hY, idx_Y t' = idx_Y t := ⟨t, hTeq.symm ▸ ht, rfl⟩
    rw [dif_pos ha]
    have ht_eq : Classical.choose ha = t := hidx_Y_inj (Classical.choose_spec ha).2
    rw [ht_eq, hTeq]
  have hsum_Z : ∀ (w : Fin (2 * d + 1) → Fin n → ZMod p) (T : Finset (Fin (d + 1))),
      T.Nonempty →
      ∑ a ∈ T.image idx_Z, a_coeff (T.image idx_Z) a • w a = vecSum (fromW_Z w) (invT T) := by
    intro w T hTne
    rw [sum_image (fun t₁ _ t₂ _ h => hidx_Z_inj h), hexpand_Z w T]
    by_cases hY : ∃ T' : Finset (Fin (d + 1)), T'.image idx_Y = T.image idx_Z
    ·
      rcases hY with ⟨T', hT'⟩
      have hT_eq : T = {s} := by
        ext t; simp only [Finset.mem_singleton]
        constructor
        · intro ht
          have hmem : idx_Z t ∈ T'.image idx_Y := hT' ▸ mem_image_of_mem idx_Z ht
          rcases Finset.mem_image.mp hmem with ⟨t', _, hEq⟩
          exact (hidx_disj t' t hEq).2
        · intro ht; subst ht
          obtain ⟨t₀, ht₀⟩ := hTne
          have hmem : idx_Z t₀ ∈ T'.image idx_Y := hT' ▸ mem_image_of_mem idx_Z ht₀
          rcases Finset.mem_image.mp hmem with ⟨t', _, hEq⟩
          have ⟨_, hs0⟩ := hidx_disj t' t₀ hEq
          exact hs0 ▸ ht₀
      subst hT_eq
      simp only [Finset.sum_singleton]
      congr 1
      have hT'eq : Classical.choose (⟨T', hT'⟩ : ∃ T', T'.image idx_Y = ({s} : Finset _).image idx_Z) = {s} := by
        have hspec := Classical.choose_spec (⟨T', hT'⟩ : ∃ T', T'.image idx_Y = ({s} : Finset _).image idx_Z)
        have hEq : (Classical.choose (⟨T', hT'⟩ : ∃ T', T'.image idx_Y = ({s} : Finset _).image idx_Z)).image idx_Y =
            ({s} : Finset (Fin (d + 1))).image idx_Y := by
          rw [hspec]; simp [idx_Y, idx_Z]
        exact image_injective hidx_Y_inj hEq
      dsimp only [a_coeff]
      rw [dif_pos ⟨T', hT'⟩]
      have ha : ∃ t' ∈ Classical.choose (⟨T', hT'⟩ : ∃ T', T'.image idx_Y = ({s} : Finset _).image idx_Z),
          idx_Y t' = idx_Z s := ⟨s, hT'eq.symm ▸ Finset.mem_singleton_self s, by simp [idx_Y, idx_Z]⟩
      rw [dif_pos ha]
      have hts : Classical.choose ha = s := by
        set x0 := Classical.choose ha
        have hmem : x0 ∈ Classical.choose (⟨T', hT'⟩ : ∃ T', T'.image idx_Y = ({s} : Finset _).image idx_Z) :=
          (Classical.choose_spec ha).1
        rw [hT'eq, Finset.mem_singleton] at hmem
        exact hmem
      rw [hts, hT'eq]
    · refine sum_congr rfl fun t ht => ?_
      congr 1
      have hZ : ∃ T' : Finset (Fin (d + 1)), T'.image idx_Z = T.image idx_Z := ⟨T, rfl⟩
      have hTeq : Classical.choose hZ = T :=
        image_injective hidx_Z_inj (Classical.choose_spec hZ)
      dsimp only [a_coeff]
      rw [dif_neg hY, dif_pos hZ]
      have ha : ∃ t' ∈ Classical.choose hZ, idx_Z t' = idx_Z t := ⟨t, hTeq.symm ▸ ht, rfl⟩
      rw [dif_pos ha]
      have ht_eq : Classical.choose ha = t := hidx_Z_inj (Classical.choose_spec ha).2
      rw [ht_eq, hTeq]
  let v : E_all → ZMod p := fun e => c e.1.1
  have h7 := hL7 E_all hEall_valid (fun _ => x) a_coeff ha_ne v
  rw [hEall_card] at h7
  have hupper := (abs_le.mp h7).2
  have hcard_le :
      (univ.filter (fun q : (Fin (d + 1) → Fin n → ZMod p) × (Fin (d + 1) → Fin n → ZMod p) =>
        vecSum q.1 I₀ = vecSum q.2 I₀ ∧
        (∀ I : Finset (Fin (d + 1)), x + vecSum q.1 I ∈ region g c) ∧
        (∀ I : Finset (Fin (d + 1)), x + vecSum q.2 I ∈ region g c))).card ≤
      (univ.filter (fun w : Fin (2 * d + 1) → Fin n → ZMod p =>
        (fun e : E_all => eval
          (x + ∑ a ∈ e.1.2, a_coeff e.1.2 a • w a) (g e.1.1)) = v)).card := by
    refine card_le_card_of_injOn toW ?_ ?_
    · intro ⟨y, z⟩ hq
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hq ⊢
      rcases hq with ⟨heq, hYall, hZall⟩
      obtain ⟨hfY, hfZ⟩ := hfrom_to y z heq
      funext ⟨e, he⟩
      dsimp only [v]
      rcases Finset.mem_union.mp he with heY | heZ
      · rcases Finset.mem_image.mp heY with ⟨⟨i, T⟩, _, rfl⟩
        dsimp only [mapY]
        rw [hsum_Y (toW (y, z)) T, hfY]
        have hmem := hYall (invT T)
        simp only [region, mem_filter, mem_univ, true_and] at hmem
        exact hmem i
      · rcases Finset.mem_image.mp heZ with ⟨⟨i, T⟩, hTm, rfl⟩
        dsimp only [mapZ]
        have hTne : T.Nonempty := Finset.card_pos.mp (by
          have h1 : 1 ≤ T.card := (mem_filter.mp hTm).2.1
          omega)
        rw [hsum_Z (toW (y, z)) T hTne, hfZ]
        have hmem := hZall (invT T)
        simp only [region, mem_filter, mem_univ, true_and] at hmem
        exact hmem i
    · intro ⟨y₁, z₁⟩ h1 ⟨y₂, z₂⟩ h2 hEq
      have heq1 := (mem_filter.mp h1).2.1
      have heq2 := (mem_filter.mp h2).2.1
      obtain ⟨hY1, hZ1⟩ := hfrom_to y₁ z₁ heq1
      obtain ⟨hY2, hZ2⟩ := hfrom_to y₂ z₂ heq2
      exact Prod.ext (by rw [← hY1, ← hY2, hEq]) (by rw [← hZ1, ← hZ2, hEq])
  have hcast_le :
      ((univ.filter (fun q : (Fin (d + 1) → Fin n → ZMod p) × (Fin (d + 1) → Fin n → ZMod p) =>
        vecSum q.1 I₀ = vecSum q.2 I₀ ∧
        (∀ I : Finset (Fin (d + 1)), x + vecSum q.1 I ∈ region g c) ∧
        (∀ I : Finset (Fin (d + 1)), x + vecSum q.2 I ∈ region g c))).card : ℝ) ≤
      ((univ.filter (fun w : Fin (2 * d + 1) → Fin n → ZMod p =>
        (fun e : E_all => eval
          (x + ∑ a ∈ e.1.2, a_coeff e.1.2 a • w a) (g e.1.1)) = v)).card : ℝ) :=
    Nat.cast_le.mpr hcard_le
  linarith
lemma kl_lemma_13 {p n m d : ℕ} [hp : Fact p.Prime]
    {P : MvPolynomial (Fin n) (ZMod p)} (hP_deg : P.totalDegree ≤ d)
    {g : Fin m → MvPolynomial (Fin n) (ZMod p)} {Δ : Fin m → ℕ}
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_small : γ ≤ 1 / 8)
    (c : Fin m → ZMod p) (b : ZMod p)
    (hR_size : |((region g c).card : ℝ) - (p : ℝ) ^ n / ((p : ℝ) ^ m)| ≤
      γ * ((p : ℝ) ^ n / ((p : ℝ) ^ m)))
    (h14_1 : ∀ x ∈ region g c,
      |((univ.filter (fun y : Fin (d + 1) → Fin n → ZMod p =>
          ∀ I : Finset (Fin (d + 1)), x + vecSum y I ∈ region g c)).card : ℝ) -
        (p : ℝ) ^ ((d + 1) * n) / ((p : ℝ) ^ (validPairs m (d + 1) Δ).card)| ≤
      γ * ((p : ℝ) ^ ((d + 1) * n) / ((p : ℝ) ^ (validPairs m (d + 1) Δ).card)))
    (h14_2 : ∀ x ∈ region g c, ∀ I₀ : Finset (Fin (d + 1)), I₀.Nonempty →
      ((univ.filter (fun q : (Fin (d + 1) → Fin n → ZMod p) × (Fin (d + 1) → Fin n → ZMod p) =>
          vecSum q.1 I₀ = vecSum q.2 I₀ ∧
          (∀ I : Finset (Fin (d + 1)), x + vecSum q.1 I ∈ region g c) ∧
          (∀ I : Finset (Fin (d + 1)), x + vecSum q.2 I ∈ region g c))).card : ℝ) ≤
        (1 + γ) * ((p : ℝ) ^ ((2 * d + 1) * n) /
          ((p : ℝ) ^ (2 * (validPairs m (d + 1) Δ).card - m))))
    (hN_ge_m : m ≤ 2 * (validPairs m (d + 1) Δ).card)
    (hbad_le : (((region g c).filter (fun x => eval x P ≠ b)).card : ℝ) ≤
      (1 / (4 * (2 : ℝ) ^ (2 * (d + 1)))) * ((region g c).card : ℝ)) :
    ∀ x ∈ region g c, eval x P = b := by
  classical
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  set N := (validPairs m (d + 1) Δ).card
  let B : Finset (Fin n → ZMod p) := (region g c).filter (fun x => eval x P ≠ b)
  intro x hx
  by_contra hne
  let A_R : Finset (Fin (d + 1) → Fin n → ZMod p) :=
    univ.filter (fun y => ∀ I : Finset (Fin (d + 1)), x + vecSum y I ∈ region g c)
  set M_R : ℝ := (p : ℝ) ^ ((d + 1) * n) / ((p : ℝ) ^ N)
  have hMR_pos : 0 < M_R := by positivity
  have hAR_lb : (1 - γ) * M_R ≤ (A_R.card : ℝ) := by
    have := (abs_le.mp (h14_1 x hx)).1; linarith
  have hAB_ub : ∀ I₀ : Finset (Fin (d + 1)), I₀.Nonempty →
      ((A_R.filter (fun y => x + vecSum y I₀ ∈ B)).card : ℝ) <
      (1 / ((2 : ℝ) ^ (d + 1))) * (A_R.card : ℝ) := by
    intro I₀ hI₀
    let A_B := A_R.filter (fun y => x + vecSum y I₀ ∈ B)
    have hsplit : (A_B.card : ℝ) =
        ∑ x₀ ∈ B, ((A_R.filter (fun y => x + vecSum y I₀ = x₀)).card : ℝ) := by
      have hnat : A_B.card = ∑ x₀ ∈ B, (A_R.filter (fun y => x + vecSum y I₀ = x₀)).card := by
        have h1 : A_B.card = ∑ y ∈ A_R, if x + vecSum y I₀ ∈ B then 1 else 0 := by
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        have h2 : ∀ x₀ ∈ B, (A_R.filter (fun y => x + vecSum y I₀ = x₀)).card =
            ∑ y ∈ A_R, if x + vecSum y I₀ = x₀ then 1 else 0 := fun x₀ _ => by
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        rw [h1, sum_congr rfl h2, sum_comm]
        refine sum_congr rfl fun y _ => ?_
        by_cases hmem : x + vecSum y I₀ ∈ B
        · rw [if_pos hmem, sum_eq_single (x + vecSum y I₀)]
          · simp
          · intro x₀ _ hx₀; simp [Ne.symm hx₀]
          · intro h; exact (h hmem).elim
        · rw [if_neg hmem]
          symm
          refine sum_eq_zero fun x₀ hx₀ => ?_
          have hne' : x + vecSum y I₀ ≠ x₀ := fun h => hmem (h ▸ hx₀)
          simp [hne']
      exact_mod_cast hnat
    have hcs : (A_B.card : ℝ) ^ 2 ≤
        (B.card : ℝ) * ∑ x₀ ∈ B, ((A_R.filter (fun y => x + vecSum y I₀ = x₀)).card : ℝ) ^ 2 := by
      rw [hsplit]
      exact sq_sum_le_card_mul_sum_sq
    have hsum_sq_le :
        ∑ x₀ ∈ B, ((A_R.filter (fun y => x + vecSum y I₀ = x₀)).card : ℝ) ^ 2 ≤
        ((univ.filter (fun q : (Fin (d + 1) → Fin n → ZMod p) × (Fin (d + 1) → Fin n → ZMod p) =>
          vecSum q.1 I₀ = vecSum q.2 I₀ ∧
          (∀ I : Finset (Fin (d + 1)), x + vecSum q.1 I ∈ region g c) ∧
          (∀ I : Finset (Fin (d + 1)), x + vecSum q.2 I ∈ region g c))).card : ℝ) := by
      have hnat :
          ∑ x₀ ∈ B, (A_R.filter (fun y => x + vecSum y I₀ = x₀)).card ^ 2 ≤
          (univ.filter (fun q : (Fin (d + 1) → Fin n → ZMod p) × (Fin (d + 1) → Fin n → ZMod p) =>
            vecSum q.1 I₀ = vecSum q.2 I₀ ∧
            (∀ I : Finset (Fin (d + 1)), x + vecSum q.1 I ∈ region g c) ∧
            (∀ I : Finset (Fin (d + 1)), x + vecSum q.2 I ∈ region g c))).card := by
        have hrew : ∑ x₀ ∈ B, (A_R.filter (fun y => x + vecSum y I₀ = x₀)).card ^ 2 =
            (univ.filter (fun q : (Fin (d + 1) → Fin n → ZMod p) × (Fin (d + 1) → Fin n → ZMod p) =>
              x + vecSum q.1 I₀ ∈ B ∧
              vecSum q.1 I₀ = vecSum q.2 I₀ ∧
              (∀ I : Finset (Fin (d + 1)), x + vecSum q.1 I ∈ region g c) ∧
              (∀ I : Finset (Fin (d + 1)), x + vecSum q.2 I ∈ region g c))).card := by
          have h1 : ∀ x₀ ∈ B, (A_R.filter (fun y => x + vecSum y I₀ = x₀)).card ^ 2 =
              ((A_R.filter (fun y => x + vecSum y I₀ = x₀)) ×ˢ
                (A_R.filter (fun z => x + vecSum z I₀ = x₀))).card := fun x₀ _ => by
            rw [card_product, sq]
          rw [sum_congr rfl h1, ← card_biUnion]
          · congr 1; ext ⟨y, z⟩
            simp only [mem_biUnion, mem_product, mem_filter, mem_univ,
              true_and, A_R]
            constructor
            · rintro ⟨x₀, hx₀, ⟨hy, hy0⟩, ⟨hz, hz0⟩⟩
              exact ⟨hy0 ▸ hx₀, add_left_cancel (hy0.trans hz0.symm), hy, hz⟩
            · rintro ⟨hB, heq, hy, hz⟩
              exact ⟨x + vecSum y I₀, hB, ⟨hy, rfl⟩, ⟨hz, by rw [heq]⟩⟩
          · intro x₁ _ x₂ _ hne_x
            refine Finset.disjoint_left.mpr fun ⟨y, z⟩ h1 h2 => ?_
            simp only [mem_product, mem_filter] at h1 h2
            exact hne_x (h1.1.2.symm.trans h2.1.2)
        rw [hrew]
        refine card_le_card fun q hq => ?_
        simp only [mem_filter, mem_univ, true_and] at hq ⊢
        exact hq.2
      exact_mod_cast hnat
    have hR_ub : ((region g c).card : ℝ) ≤ (1 + γ) * ((p : ℝ) ^ n / ((p : ℝ) ^ m)) := by
      have := (abs_le.mp hR_size).2; linarith
    have hB_ub : (B.card : ℝ) ≤ (1 / (4 * (2 : ℝ) ^ (2 * (d + 1)))) * (1 + γ) * ((p : ℝ) ^ n / ((p : ℝ) ^ m)) := by
      have h1 : (B.card : ℝ) ≤ (1 / (4 * (2 : ℝ) ^ (2 * (d + 1)))) * ((region g c).card : ℝ) := hbad_le
      calc (B.card : ℝ) ≤ (1 / (4 * (2 : ℝ) ^ (2 * (d + 1)))) * ((region g c).card : ℝ) := h1
        _ ≤ (1 / (4 * (2 : ℝ) ^ (2 * (d + 1)))) * ((1 + γ) * ((p : ℝ) ^ n / ((p : ℝ) ^ m))) :=
            mul_le_mul_of_nonneg_left hR_ub (by positivity)
        _ = (1 / (4 * (2 : ℝ) ^ (2 * (d + 1)))) * (1 + γ) * ((p : ℝ) ^ n / ((p : ℝ) ^ m)) := by ring
    have hpow_alg :
        ((p : ℝ) ^ n / ((p : ℝ) ^ m)) * ((p : ℝ) ^ ((2 * d + 1) * n) / ((p : ℝ) ^ (2 * N - m))) =
        M_R ^ 2 := by
      dsimp only [M_R]
      rw [div_pow, div_mul_div_comm, ← pow_add, ← pow_add, ← pow_mul, ← pow_mul]
      have hnum : n + (2 * d + 1) * n = (d + 1) * n * 2 := by ring
      have hden : m + (2 * N - m) = N * 2 := by omega
      rw [hnum, hden]
    have hsq_ub : (A_B.card : ℝ) ^ 2 ≤
        (1 / (4 * (2 : ℝ) ^ (2 * (d + 1)))) * (1 + γ) ^ 2 * M_R ^ 2 := by
      calc (A_B.card : ℝ) ^ 2
          ≤ (B.card : ℝ) *
              ((1 + γ) * ((p : ℝ) ^ ((2 * d + 1) * n) / ((p : ℝ) ^ (2 * N - m)))) :=
            hcs.trans (mul_le_mul_of_nonneg_left (hsum_sq_le.trans (h14_2 x hx I₀ hI₀))
              (Nat.cast_nonneg _))
        _ ≤ ((1 / (4 * (2 : ℝ) ^ (2 * (d + 1)))) * (1 + γ) * ((p : ℝ) ^ n / ((p : ℝ) ^ m))) *
              ((1 + γ) * ((p : ℝ) ^ ((2 * d + 1) * n) / ((p : ℝ) ^ (2 * N - m)))) :=
            mul_le_mul_of_nonneg_right hB_ub (by positivity)
        _ = (1 / (4 * (2 : ℝ) ^ (2 * (d + 1)))) * (1 + γ) ^ 2 *
              (((p : ℝ) ^ n / ((p : ℝ) ^ m)) *
                ((p : ℝ) ^ ((2 * d + 1) * n) / ((p : ℝ) ^ (2 * N - m)))) := by ring
        _ = (1 / (4 * (2 : ℝ) ^ (2 * (d + 1)))) * (1 + γ) ^ 2 * M_R ^ 2 := by rw [hpow_alg]
    have hcoeff_lt : (1 / (4 * (2 : ℝ) ^ (2 * (d + 1)))) * (1 + γ) ^ 2 <
        (1 / ((2 : ℝ) ^ (d + 1))) ^ 2 * (1 - γ) ^ 2 := by
      have h2pow : (2 : ℝ) ^ (2 * (d + 1)) = ((2 : ℝ) ^ (d + 1)) ^ 2 := by
        rw [← pow_mul]; congr 1; ring
      rw [h2pow, div_pow, one_pow]
      have hpos_d : (0 : ℝ) < ((2 : ℝ) ^ (d + 1)) ^ 2 := by positivity
      have hγ_ineq : (1 + γ) ^ 2 / 4 < (1 - γ) ^ 2 := by nlinarith
      have hrew1 : 1 / (4 * ((2 : ℝ) ^ (d + 1)) ^ 2) * (1 + γ) ^ 2 =
          ((1 + γ) ^ 2 / 4) / ((2 : ℝ) ^ (d + 1)) ^ 2 := by ring
      have hrew2 : 1 / ((2 : ℝ) ^ (d + 1)) ^ 2 * (1 - γ) ^ 2 =
          (1 - γ) ^ 2 / ((2 : ℝ) ^ (d + 1)) ^ 2 := by ring
      rw [hrew1, hrew2]
      exact div_lt_div_of_pos_right hγ_ineq hpos_d
    have hsq_strict : (A_B.card : ℝ) ^ 2 < ((1 / ((2 : ℝ) ^ (d + 1))) * (A_R.card : ℝ)) ^ 2 := by
      have h1mγ : (0 : ℝ) ≤ 1 - γ := by linarith
      calc (A_B.card : ℝ) ^ 2
          ≤ (1 / (4 * (2 : ℝ) ^ (2 * (d + 1)))) * (1 + γ) ^ 2 * M_R ^ 2 := hsq_ub
        _ < (1 / ((2 : ℝ) ^ (d + 1))) ^ 2 * (1 - γ) ^ 2 * M_R ^ 2 :=
            mul_lt_mul_of_pos_right hcoeff_lt (pow_pos hMR_pos 2)
        _ = ((1 / ((2 : ℝ) ^ (d + 1))) * ((1 - γ) * M_R)) ^ 2 := by ring
        _ ≤ ((1 / ((2 : ℝ) ^ (d + 1))) * (A_R.card : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left hAR_lb (by positivity)) 2
    by_contra hge
    push Not at hge
    have := pow_le_pow_left₀ (by positivity) hge 2
    linarith
  let NE : Finset (Finset (Fin (d + 1))) := univ.erase ∅
  have hNE_card : NE.card < 2 ^ (d + 1) := by
    have h1 : NE.card = 2 ^ (d + 1) - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, card_finset,
        card_fin]
    have h2 : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ 2 (by norm_num)
    omega
  have hbad_union :
      ((A_R.filter (fun y => ∃ I₀ ∈ NE, x + vecSum y I₀ ∈ B)).card : ℝ) < (A_R.card : ℝ) := by
    have hsub : A_R.filter (fun y => ∃ I₀ ∈ NE, x + vecSum y I₀ ∈ B) ⊆
        NE.biUnion (fun I₀ => A_R.filter (fun y => x + vecSum y I₀ ∈ B)) := by
      intro y hy
      simp only [mem_filter, mem_biUnion] at hy ⊢
      rcases hy.2 with ⟨I₀, hI₀, hB⟩
      exact ⟨I₀, hI₀, hy.1, hB⟩
    have hcard_le : ((A_R.filter (fun y => ∃ I₀ ∈ NE, x + vecSum y I₀ ∈ B)).card : ℝ) ≤
        ∑ I₀ ∈ NE, ((A_R.filter (fun y => x + vecSum y I₀ ∈ B)).card : ℝ) := by
      have hnat := (card_le_card hsub).trans card_biUnion_le
      exact_mod_cast hnat
    have hAR_pos : (0 : ℝ) < (A_R.card : ℝ) := lt_of_lt_of_le (mul_pos (by linarith) hMR_pos) hAR_lb
    have hsum_lt : ∑ I₀ ∈ NE, ((A_R.filter (fun y => x + vecSum y I₀ ∈ B)).card : ℝ) < (A_R.card : ℝ) := by
      have hNE_ne : NE.Nonempty := ⟨{0}, mem_erase.mpr ⟨Finset.singleton_ne_empty _, mem_univ _⟩⟩
      calc ∑ I₀ ∈ NE, ((A_R.filter (fun y => x + vecSum y I₀ ∈ B)).card : ℝ)
          < ∑ _I₀ ∈ NE, (1 / ((2 : ℝ) ^ (d + 1))) * (A_R.card : ℝ) :=
            sum_lt_sum_of_nonempty hNE_ne fun I₀ hI₀ =>
              hAB_ub I₀ (Finset.nonempty_iff_ne_empty.mpr (ne_of_mem_erase hI₀))
        _ = (NE.card : ℝ) * ((1 / ((2 : ℝ) ^ (d + 1))) * (A_R.card : ℝ)) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ((2 : ℝ) ^ (d + 1)) * ((1 / ((2 : ℝ) ^ (d + 1))) * (A_R.card : ℝ)) := by
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hNE_card.le) (by positivity)
        _ = (A_R.card : ℝ) := by field_simp
    exact lt_of_le_of_lt hcard_le hsum_lt
  have hex_good : ∃ y ∈ A_R, ∀ I₀ ∈ NE, x + vecSum y I₀ ∉ B := by
    by_contra hall; push Not at hall
    have heq : A_R.filter (fun y => ∃ I₀ ∈ NE, x + vecSum y I₀ ∈ B) = A_R := by
      ext y; simp only [mem_filter, and_iff_left_iff_imp]; exact hall y
    rw [heq] at hbad_union
    exact lt_irrefl _ hbad_union
  obtain ⟨y, hy_AR, hy_good⟩ := hex_good
  have hzero := iterFinDiff_eq_zero P hP_deg x y
  rw [← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin (d + 1))))] at hzero
  have hval_b : ∑ S ∈ NE, (-1 : ZMod p) ^ S.card * eval (x + ∑ i ∈ S, y i) P =
      b * ∑ S ∈ NE, (-1 : ZMod p) ^ S.card := by
    rw [mul_sum]
    refine sum_congr rfl fun S hS => ?_
    have hmem_R : x + vecSum y S ∈ region g c := (mem_filter.mp hy_AR).2 S
    have hnotB : x + vecSum y S ∉ B := hy_good S hS
    have hPb : eval (x + vecSum y S) P = b := by
      by_contra hnb
      exact hnotB (mem_filter.mpr ⟨hmem_R, hnb⟩)
    change (-1 : ZMod p) ^ S.card * eval (x + vecSum y S) P = _
    rw [hPb]; ring
  have hsum_signs : (1 : ZMod p) + ∑ S ∈ NE, (-1 : ZMod p) ^ S.card = 0 := by
    have h1 : (1 : ZMod p) + ∑ S ∈ NE, (-1 : ZMod p) ^ S.card =
        ∑ S : Finset (Fin (d + 1)), (-1 : ZMod p) ^ S.card := by
      rw [← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin (d + 1))))]; simp [NE]
    rw [h1]
    have hbin : ∑ S : Finset (Fin (d + 1)), (-1 : ZMod p) ^ S.card = ((-1 : ZMod p) + 1) ^ (d + 1) := by
      have := (Finset.prod_add (fun _ : Fin (d + 1) => (-1 : ZMod p)) (fun _ => (1 : ZMod p)) univ).symm
      simp only [prod_const, card_univ, card_fin, one_pow, mul_one,
        Finset.powerset_univ] at this
      exact this
    rw [hbin, neg_add_cancel, zero_pow (Nat.succ_ne_zero d)]
  simp only [card_empty, pow_zero, one_mul, sum_empty, add_zero] at hzero
  change eval x P + ∑ S ∈ NE, (-1 : ZMod p) ^ S.card * eval (x + ∑ i ∈ S, y i) P = 0 at hzero
  rw [hval_b] at hzero
  have hPb : eval x P = b := by linear_combination hzero - b * hsum_signs
  exact hne hPb
lemma kl_lemma_15 {p n m d : ℕ} [hp : Fact p.Prime]
    {P : MvPolynomial (Fin n) (ZMod p)} (hP_deg : P.totalDegree ≤ d)
    {g : Fin m → MvPolynomial (Fin n) (ZMod p)} {Δ : Fin m → ℕ}
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_small : γ ≤ 1 / 2)
    (hR_size : ∀ c : Fin m → ZMod p,
      |((region g c).card : ℝ) - (p : ℝ) ^ n / ((p : ℝ) ^ m)| ≤
        γ * ((p : ℝ) ^ n / ((p : ℝ) ^ m)))
    (hcor : ∀ (x x' : Fin n → ZMod p) (y' : Fin (d + 1) → Fin n → ZMod p),
      (∀ i : Fin m, eval x (g i) = eval x' (g i)) →
      |((univ.filter (fun y : Fin (d + 1) → Fin n → ZMod p =>
          ∀ (i : Fin m) (I : Finset (Fin (d + 1))),
            eval (x + vecSum y I) (g i) =
            eval (x' + vecSum y' I) (g i))).card : ℝ) -
        (p : ℝ) ^ ((d + 1) * n) / ((p : ℝ) ^ (validPairs m (d + 1) Δ).card)| ≤
      γ * ((p : ℝ) ^ ((d + 1) * n) / ((p : ℝ) ^ (validPairs m (d + 1) Δ).card)))
    (hbad_regions :
      ((univ.filter (fun c : Fin m → ZMod p =>
        ¬∃ b : ZMod p, ∀ x ∈ region g c, eval x P = b)).card : ℝ) ≤
      (1 / (4 * (2 : ℝ) ^ (d + 1))) * (p : ℝ) ^ m) :
    ∀ x x' : Fin n → ZMod p,
      (∀ i : Fin m, eval x (g i) = eval x' (g i)) →
      eval x P = eval x' P := by
  classical
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  let BadC : Finset (Fin m → ZMod p) :=
    univ.filter (fun c => ¬∃ b : ZMod p, ∀ x ∈ region g c, eval x P = b)
  let BadX : Finset (Fin n → ZMod p) :=
    univ.filter (fun z => (fun i => eval z (g i)) ∈ BadC)
  have hBadX_le : (BadX.card : ℝ) ≤ ((1 + γ) / (4 * (2 : ℝ) ^ (d + 1))) * (p : ℝ) ^ n := by
    have hsplit : (BadX.card : ℝ) = ∑ c ∈ BadC, ((region g c).card : ℝ) := by
      have hnat : BadX.card = ∑ c ∈ BadC, (region g c).card := by
        rw [← card_biUnion]
        · congr 1; ext z
          simp only [BadX, region, mem_filter, mem_univ, true_and, mem_biUnion]
          constructor
          · intro hz; exact ⟨fun i => eval z (g i), hz, fun _ => rfl⟩
          · rintro ⟨c, hc, hzc⟩
            have hce : (fun i => eval z (g i)) = c := funext hzc
            rwa [hce]
        · intro c₁ _ c₂ _ hne
          refine Finset.disjoint_left.mpr fun z h1 h2 => ?_
          simp only [region, mem_filter, mem_univ, true_and] at h1 h2
          apply hne; funext i
          exact (h1 i).symm.trans (h2 i)
      exact_mod_cast hnat
    rw [hsplit]
    calc ∑ c ∈ BadC, ((region g c).card : ℝ)
        ≤ ∑ _c ∈ BadC, (1 + γ) * ((p : ℝ) ^ n / ((p : ℝ) ^ m)) :=
          sum_le_sum fun c _ => by have := (abs_le.mp (hR_size c)).2; linarith
      _ = (BadC.card : ℝ) * ((1 + γ) * ((p : ℝ) ^ n / ((p : ℝ) ^ m))) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ((1 / (4 * (2 : ℝ) ^ (d + 1))) * (p : ℝ) ^ m) * ((1 + γ) * ((p : ℝ) ^ n / ((p : ℝ) ^ m))) :=
          mul_le_mul_of_nonneg_right hbad_regions (by positivity)
      _ = ((1 + γ) / (4 * (2 : ℝ) ^ (d + 1))) * (p : ℝ) ^ n := by field_simp
  intro x x' hx
  let NE : Finset (Finset (Fin (d + 1))) := univ.erase ∅
  have hNE_card : NE.card < 2 ^ (d + 1) := by
    have h1 : NE.card = 2 ^ (d + 1) - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, card_finset,
        card_fin]
    have h2 : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ 2 (by norm_num)
    omega
  have hbad_y' : ∀ I ∈ NE,
      ((univ.filter (fun y' : Fin (d + 1) → Fin n → ZMod p =>
        x' + vecSum y' I ∈ BadX)).card : ℝ) =
      (p : ℝ) ^ (d * n) * (BadX.card : ℝ) := by
    intro I hI
    obtain ⟨t₀, ht₀⟩ := Finset.nonempty_iff_ne_empty.mpr (ne_of_mem_erase hI)
    let e : (Fin (d + 1) → Fin n → ZMod p) ≃ (Fin n → ZMod p) × ({t : Fin (d + 1) // t ≠ t₀} → Fin n → ZMod p) :=
      { toFun := fun y' => (x' + vecSum y' I, fun t => y' t.1)
        invFun := fun ⟨z, r⟩ t =>
          if ht : t = t₀ then z - x' - ∑ u ∈ (I.erase t₀).attach, r ⟨u.1, ne_of_mem_erase u.2⟩
          else r ⟨t, ht⟩
        left_inv := fun y' => by
          funext t; by_cases ht : t = t₀
          · subst t
            simp only [dif_pos rfl, vecSum]
            rw [← add_sum_erase _ _ ht₀, sum_attach (I.erase t₀) (fun u => y' u)]
            ext a; simp
          · simp [ht]
        right_inv := fun ⟨z, r⟩ => by
          apply Prod.ext
          · dsimp only [vecSum]
            rw [← add_sum_erase _ _ ht₀]
            have hrest : ∑ u ∈ I.erase t₀,
                (if ht : u = t₀ then z - x' - ∑ v ∈ (I.erase t₀).attach, r ⟨v.1, ne_of_mem_erase v.2⟩
                  else r ⟨u, ht⟩) =
                ∑ u ∈ (I.erase t₀).attach, r ⟨u.1, ne_of_mem_erase u.2⟩ := by
              rw [← sum_attach (I.erase t₀)]
              refine sum_congr rfl fun u _ => ?_
              simp [ne_of_mem_erase u.2]
            rw [hrest, dif_pos rfl]
            ext a; simp only [Pi.add_apply, Pi.sub_apply]; abel
          · funext ⟨t, ht⟩; simp [ht] }
    have hnat :
        (univ.filter (fun y' : Fin (d + 1) → Fin n → ZMod p =>
          x' + vecSum y' I ∈ BadX)).card =
        BadX.card * Fintype.card ({t : Fin (d + 1) // t ≠ t₀} → Fin n → ZMod p) := by
      have hbij : (univ.filter (fun y' : Fin (d + 1) → Fin n → ZMod p =>
            x' + vecSum y' I ∈ BadX)).card =
          (BadX ×ˢ (univ : Finset ({t : Fin (d + 1) // t ≠ t₀} → Fin n → ZMod p))).card := by
        refine card_bij (fun y' _ => e y') ?_ ?_ ?_
        · intro y' hy'
          rw [mem_product]
          exact ⟨(mem_filter.mp hy').2, mem_univ _⟩
        · intro y₁ _ y₂ _ h; exact e.injective h
        · intro ⟨z, r⟩ hmem
          rw [mem_product] at hmem
          refine ⟨e.symm (z, r), ?_, e.apply_symm_apply _⟩
          have hz : x' + vecSum (e.symm (z, r)) I = z :=
            congrArg Prod.fst (e.apply_symm_apply (z, r))
          exact mem_filter.mpr ⟨mem_univ _, hz.symm ▸ hmem.1⟩
      rw [hbij, card_product, card_univ]
    have hrest_card : Fintype.card ({t : Fin (d + 1) // t ≠ t₀} → Fin n → ZMod p) = p ^ (d * n) := by
      simp only [card_fun, ZMod.card, card_fin]
      have hc : Fintype.card {t : Fin (d + 1) // t ≠ t₀} = d := by
        rw [card_subtype_compl, card_fin, Fintype.card_unique]; omega
      rw [hc, ← pow_mul, mul_comm]
    rw [hnat, hrest_card, Nat.cast_mul, mul_comm]; push_cast; rfl
  have hex_y' : ∃ y' : Fin (d + 1) → Fin n → ZMod p, ∀ I ∈ NE, x' + vecSum y' I ∉ BadX := by
    by_contra hall; push Not at hall
    have hcov : (univ : Finset (Fin (d + 1) → Fin n → ZMod p)) ⊆
        NE.biUnion (fun I => univ.filter fun y' => x' + vecSum y' I ∈ BadX) := by
      intro y' _
      obtain ⟨I, hI, hB⟩ := hall y'
      exact mem_biUnion.mpr ⟨I, hI, mem_filter.mpr ⟨mem_univ _, hB⟩⟩
    have htot_le : ((p : ℝ) ^ ((d + 1) * n)) ≤
        ∑ I ∈ NE, ((univ.filter (fun y' : Fin (d + 1) → Fin n → ZMod p =>
          x' + vecSum y' I ∈ BadX)).card : ℝ) := by
      have hnat := (card_le_card hcov).trans card_biUnion_le
      have hcard : (univ : Finset (Fin (d + 1) → Fin n → ZMod p)).card = p ^ ((d + 1) * n) := by
        simp [card_pi, ZMod.card, ← pow_mul, mul_comm]
      rw [hcard] at hnat
      exact_mod_cast hnat
    have hpow_mul : (p : ℝ) ^ (d * n) * (p : ℝ) ^ n = (p : ℝ) ^ ((d + 1) * n) := by
      rw [← pow_add]; congr 1; ring
    have hsum_lt : ∑ I ∈ NE, ((univ.filter (fun y' : Fin (d + 1) → Fin n → ZMod p =>
          x' + vecSum y' I ∈ BadX)).card : ℝ) < (p : ℝ) ^ ((d + 1) * n) := by
      calc ∑ I ∈ NE, ((univ.filter (fun y' : Fin (d + 1) → Fin n → ZMod p =>
              x' + vecSum y' I ∈ BadX)).card : ℝ)
          = ∑ _I ∈ NE, (p : ℝ) ^ (d * n) * (BadX.card : ℝ) :=
            sum_congr rfl fun I hI => hbad_y' I hI
        _ = (NE.card : ℝ) * ((p : ℝ) ^ (d * n) * (BadX.card : ℝ)) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ((2 : ℝ) ^ (d + 1)) * ((p : ℝ) ^ (d * n) * (((1 + γ) / (4 * (2 : ℝ) ^ (d + 1))) * (p : ℝ) ^ n)) := by
            exact mul_le_mul (by exact_mod_cast hNE_card.le)
              (mul_le_mul_of_nonneg_left hBadX_le (by positivity)) (by positivity) (by positivity)
        _ = ((1 + γ) / 4) * ((p : ℝ) ^ (d * n) * (p : ℝ) ^ n) := by field_simp
        _ = ((1 + γ) / 4) * (p : ℝ) ^ ((d + 1) * n) := by rw [hpow_mul]
        _ < 1 * (p : ℝ) ^ ((d + 1) * n) :=
            mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = (p : ℝ) ^ ((d + 1) * n) := one_mul _
    linarith
  obtain ⟨y', hy'⟩ := hex_y'
  have hc8 := hcor x x' y' hx
  have hpos_cnt : (0 : ℝ) < ((univ.filter (fun y : Fin (d + 1) → Fin n → ZMod p =>
      ∀ (i : Fin m) (I : Finset (Fin (d + 1))),
        eval (x + vecSum y I) (g i) =
        eval (x' + vecSum y' I) (g i))).card : ℝ) := by
    have hlb := (abs_le.mp hc8).1
    have hM : (0 : ℝ) < (p : ℝ) ^ ((d + 1) * n) / ((p : ℝ) ^ (validPairs m (d + 1) Δ).card) := by
      positivity
    nlinarith
  have hpos_nat : 0 < (univ.filter (fun y : Fin (d + 1) → Fin n → ZMod p =>
      ∀ (i : Fin m) (I : Finset (Fin (d + 1))),
        eval (x + vecSum y I) (g i) =
        eval (x' + vecSum y' I) (g i))).card := by
    exact_mod_cast hpos_cnt
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos_nat
  have hy_eq := (mem_filter.mp hy).2
  have hP_agree : ∀ I ∈ NE,
      eval (x + vecSum y I) P = eval (x' + vecSum y' I) P := by
    intro I hI
    have hnotBad : (fun i => eval (x' + vecSum y' I) (g i)) ∉ BadC := by
      intro hmem
      exact hy' I hI (mem_filter.mpr ⟨mem_univ _, hmem⟩)
    have hgood : ∃ b : ZMod p, ∀ z ∈ region g (fun i => eval (x' + vecSum y' I) (g i)),
        eval z P = b := by
      by_contra hnot
      exact hnotBad (mem_filter.mpr ⟨mem_univ _, hnot⟩)
    obtain ⟨b, hb⟩ := hgood
    have h1 : eval (x + vecSum y I) P = b :=
      hb (x + vecSum y I) (by simp only [region, mem_filter, mem_univ, true_and]; exact fun i => hy_eq i I)
    have h2 : eval (x' + vecSum y' I) P = b :=
      hb (x' + vecSum y' I) (by simp [region])
    exact h1.trans h2.symm
  have hz1 := iterFinDiff_eq_zero P hP_deg x y
  have hz2 := iterFinDiff_eq_zero P hP_deg x' y'
  rw [← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin (d + 1))))] at hz1 hz2
  simp only [card_empty, pow_zero, one_mul, sum_empty, add_zero] at hz1 hz2
  change eval x P + ∑ I ∈ NE, (-1 : ZMod p) ^ I.card * eval (x + ∑ i ∈ I, y i) P = 0 at hz1
  change eval x' P + ∑ I ∈ NE, (-1 : ZMod p) ^ I.card * eval (x' + ∑ i ∈ I, y' i) P = 0 at hz2
  have hsum_eq :
      ∑ I ∈ NE, (-1 : ZMod p) ^ I.card * eval (x + ∑ i ∈ I, y i) P =
      ∑ I ∈ NE, (-1 : ZMod p) ^ I.card * eval (x' + ∑ i ∈ I, y' i) P :=
    sum_congr rfl fun I hI => by congr 1; exact hP_agree I hI
  linear_combination hz1 - hz2 - hsum_eq
theorem kl_theorem_2 (p d : ℕ) [hp : Fact p.Prime] : KLHyp p d := by
  induction d with
  | zero =>
    intro δ _
    refine ⟨0, fun n P hdeg _ => ⟨0, le_rfl, elim0, fun x x' _ => ?_⟩⟩
    rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hdeg)]
    simp
  | succ d ih =>
    intro δ hδ
    classical
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
    let γ : ℕ → ℝ := fun m => 1 / (8 * (p : ℝ) ^ m * (2 : ℝ) ^ (2 * (d + 1) + 2))
    have hγ_pos : ∀ m, 0 < γ m := fun m => by positivity
    have hγ_le_eighth : ∀ m, γ m ≤ 1 / 8 := fun m => by
      dsimp only [γ]
      have h1 : (1 : ℝ) ≤ (p : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast hp.out.one_lt.le)
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * (d + 1) + 2) := one_le_pow₀ (by norm_num)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hγ_lt_inv : ∀ m, γ m < ((p : ℝ) ^ m)⁻¹ := fun m => by
      dsimp only [γ]
      rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * (d + 1) + 2) := one_le_pow₀ (by norm_num)
      have hpm : (0 : ℝ) < (p : ℝ) ^ m := by positivity
      nlinarith
    obtain ⟨ℱ₁, hℱ₁_mono, hcor1⟩ := kl_cor_8 ih 1 γ hγ_pos
    obtain ⟨ℱ₂, hℱ₂_mono, hcor2⟩ := kl_cor_8 ih (d + 2) γ hγ_pos
    obtain ⟨ℱ₃, hℱ₃_mono, hL7_3⟩ := kl_lemma_7 ih (2 * (d + 1) + 1) γ hγ_pos
    let ℱ : ℕ → ℕ := fun m => max (ℱ₁ m) (max (ℱ₂ m) (ℱ₃ m))
    have hℱ_mono : Monotone ℱ := fun a b h =>
      max_le_max (hℱ₁_mono h) (max_le_max (hℱ₂_mono h) (hℱ₃_mono h))
    have hreg_mono : ∀ {n m : ℕ} {ℱa ℱb : ℕ → ℕ}
        {g : Fin m → MvPolynomial (Fin n) (ZMod p)} {Δ : Fin m → ℕ},
        (∀ t, ℱa t ≤ ℱb t) → IsStrongReg ℱb g Δ → IsStrongReg ℱa g Δ := by
      intro n m ℱa ℱb g Δ hle hb
      exact ⟨hb.1, fun r i₀ I₀ hI T hT h hh => hb.2 r i₀ I₀ hI T (hT.trans (hle m)) h hh⟩
    let ε_d : ℝ := 1 / (32 * (2 : ℝ) ^ (3 * (d + 2)))
    have hε_pos : 0 < ε_d := by positivity
    set s_max : ℕ := ⌈(p : ℝ) ^ 2 / (4 * ε_d * δ ^ 2)⌉₊ + 1
    choose M_of hM_of using fun s : Fin (s_max + 1) => kl_lemma_5 (p := p) (D := d) (s := s.1) ℱ hℱ_mono
    let M_max : ℕ := univ.sup M_of
    refine ⟨M_max * 3 ^ (d + 1), ?_⟩
    intro n P hP_deg hbias
    obtain ⟨s, hs_le, a, F, happrox⟩ := kl_lemma_10 P hδ hε_pos hbias
    let f : Fin s → MvPolynomial (Fin n) (ZMod p) := fun t => polyDeriv (a t) P
    have hf_deg : ∀ t : Fin s, (f t).totalDegree ≤ d := fun t =>
      totalDegree_polyDeriv_le (a t) hP_deg
    have hf_der : ∀ t : Fin s, ∃ k : ℕ, 1 ≤ k ∧ f t ∈ DerIter P k := fun t =>
      ⟨1, le_rfl, ⟨P, Set.mem_singleton P, a t, rfl⟩⟩
    obtain ⟨m, hm_le, g, Δ, hreg, href, hg_deg, hg_der⟩ :=
      hM_of ⟨s, Nat.lt_succ_of_le hs_le⟩ f hf_deg hf_der
    have hm_max : m ≤ M_max := hm_le.trans (Finset.le_sup (mem_univ (⟨s, Nat.lt_succ_of_le hs_le⟩ : Fin (s_max + 1))))
    have hreg1 : IsStrongReg ℱ₁ g Δ := hreg_mono (fun t => le_max_left _ _) hreg
    have hreg2 : IsStrongReg ℱ₂ g Δ := hreg_mono (fun t => (le_max_left _ _).trans (le_max_right _ _)) hreg
    have hreg3 : IsStrongReg ℱ₃ g Δ := hreg_mono (fun t => (le_max_right _ _).trans (le_max_right _ _)) hreg
    let H' : (Fin m → ZMod p) → ZMod p := fun c =>
      if h : ∃ x : Fin n → ZMod p, (fun i => eval x (g i)) = c
      then F (fun t => eval (Classical.choose h) (f t))
      else 0
    have hH'_eq : ∀ x : Fin n → ZMod p,
        H' (fun i => eval x (g i)) = F (fun t => eval x (f t)) := by
      intro x
      have hex : ∃ y : Fin n → ZMod p, (fun i => eval y (g i)) =
          (fun i => eval x (g i)) := ⟨x, rfl⟩
      dsimp only [H']
      rw [dif_pos hex]
      congr 1; funext t
      exact href (Classical.choose hex) x (fun i => congrFun (Classical.choose_spec hex) i) t
    have happrox_g :
        ((univ.filter (fun x : Fin n → ZMod p =>
          H' (fun i => eval x (g i)) ≠ eval x P)).card : ℝ) ≤
        ε_d * (p : ℝ) ^ n := by
      simpa [hH'_eq] using happrox
    have hR_size : ∀ c : Fin m → ZMod p,
        |((region g c).card : ℝ) - (p : ℝ) ^ n / ((p : ℝ) ^ m)| ≤
          γ m * ((p : ℝ) ^ n / ((p : ℝ) ^ m)) :=
      kl_lemma_12 (fun i => (hreg.1.1 i).1) (hγ_pos m) (hγ_lt_inv m)
        (fun x x' y' hx => hcor1 hg_deg hreg1 x x' y' hx)
    have hN_ge_m : m ≤ 2 * (validPairs m (d + 2) Δ).card := by
      have hle : m ≤ (validPairs m (d + 2) Δ).card := by
        have h1 : (univ : Finset (Fin m)).card ≤ (validPairs m (d + 2) Δ).card := by
          refine card_le_card_of_injOn (fun i : Fin m => (i, ({0} : Finset (Fin (d + 2))))) ?_ ?_
          · intro i _
            simp only [Finset.mem_coe, validPairs, mem_filter, mem_univ, true_and,
              Finset.card_singleton]
            exact ⟨le_rfl, (hreg.1.1 i).1⟩
          · intro i₁ _ i₂ _ hEq; exact congrArg Prod.fst hEq
        simpa using h1
      omega
    let BadC : Finset (Fin m → ZMod p) :=
      univ.filter (fun c => ¬∃ b : ZMod p, ∀ x ∈ region g c, eval x P = b)
    have hbad_each : ∀ c ∈ BadC,
        (1 / (4 * (2 : ℝ) ^ (2 * (d + 2)))) * ((region g c).card : ℝ) <
        (((region g c).filter (fun x => eval x P ≠ H' c)).card : ℝ) := by
      intro c hc
      by_contra hle; push Not at hle
      have hgood := kl_lemma_13 hP_deg (hγ_pos m) (hγ_le_eighth m) c (H' c) (hR_size c)
        (fun x hx => by
          have h := hcor2 hg_deg hreg2 x x 0 (fun _ => rfl)
          have hxc : ∀ i : Fin m, eval x (g i) = c i := by
            simpa only [region, mem_filter, mem_univ, true_and] using hx
          have hfilt :
              univ.filter (fun y : Fin (d + 2) → Fin n → ZMod p =>
                ∀ I : Finset (Fin (d + 2)), x + vecSum y I ∈ region g c) =
              univ.filter (fun y : Fin (d + 2) → Fin n → ZMod p =>
                ∀ (i : Fin m) (I : Finset (Fin (d + 2))),
                  eval (x + vecSum y I) (g i) =
                  eval (x + vecSum (0 : Fin (d + 2) → Fin n → ZMod p) I) (g i)) := by
            ext y; simp only [mem_filter, mem_univ, true_and, region, vecSum,
              Pi.zero_apply, sum_const_zero, add_zero, hxc]
            exact ⟨fun h i I => h I i, fun h I i => h i I⟩
          rw [hfilt]; exact h)
        (fun x hx I₀ hI₀ =>
          kl_lemma_14_part2 (fun i => (hreg.1.1 i).1) (hγ_pos m)
            (fun E hE xb ac hac vv => hL7_3 hg_deg hreg3 E hE xb ac hac vv) c x hx I₀ hI₀)
        hN_ge_m hle
      exact (mem_filter.mp hc).2 ⟨H' c, hgood⟩
    have hbad_count : (BadC.card : ℝ) ≤ (1 / (4 * (2 : ℝ) ^ (d + 2))) * (p : ℝ) ^ m := by
      have hsum_err : ∑ c ∈ BadC,
          (((region g c).filter (fun x => eval x P ≠ H' c)).card : ℝ) ≤ ε_d * (p : ℝ) ^ n := by
        have hnat : ∑ c ∈ BadC, ((region g c).filter (fun x => eval x P ≠ H' c)).card ≤
            (univ.filter (fun x : Fin n → ZMod p =>
              H' (fun i => eval x (g i)) ≠ eval x P)).card := by
          rw [← card_biUnion]
          · refine card_le_card fun x hx => ?_
            simp only [mem_biUnion, mem_filter, mem_univ, true_and, region] at hx ⊢
            rcases hx with ⟨c, _, hxc, hne⟩
            have hc_eq : (fun i => eval x (g i)) = c := funext hxc
            rw [hc_eq]; exact hne.symm
          · intro c₁ _ c₂ _ hne
            refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
            simp only [mem_filter, region, mem_univ, true_and] at h1 h2
            apply hne; funext i; exact (h1.1 i).symm.trans (h2.1 i)
        rw [← Nat.cast_sum]
        exact (Nat.cast_le.mpr hnat).trans happrox_g
      have hlb : (BadC.card : ℝ) *
          ((1 / (4 * (2 : ℝ) ^ (2 * (d + 2)))) * ((1 - γ m) * ((p : ℝ) ^ n / ((p : ℝ) ^ m)))) ≤
          ε_d * (p : ℝ) ^ n := by
        calc (BadC.card : ℝ) *
              ((1 / (4 * (2 : ℝ) ^ (2 * (d + 2)))) * ((1 - γ m) * ((p : ℝ) ^ n / ((p : ℝ) ^ m))))
            = ∑ _c ∈ BadC, (1 / (4 * (2 : ℝ) ^ (2 * (d + 2)))) *
                ((1 - γ m) * ((p : ℝ) ^ n / ((p : ℝ) ^ m))) := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ c ∈ BadC, (((region g c).filter (fun x => eval x P ≠ H' c)).card : ℝ) := by
              refine sum_le_sum fun c hc => ?_
              have hRc : (1 - γ m) * ((p : ℝ) ^ n / ((p : ℝ) ^ m)) ≤ ((region g c).card : ℝ) := by
                have := (abs_le.mp (hR_size c)).1; linarith
              exact (mul_le_mul_of_nonneg_left hRc (by positivity)).trans (hbad_each c hc).le
          _ ≤ ε_d * (p : ℝ) ^ n := hsum_err
      have h1mγ : (1 : ℝ) / 2 ≤ 1 - γ m := by linarith [hγ_le_eighth m]
      have hlb2 : (BadC.card : ℝ) *
          ((1 / (8 * (2 : ℝ) ^ (2 * (d + 2)))) * ((p : ℝ) ^ n / ((p : ℝ) ^ m))) ≤
          ε_d * (p : ℝ) ^ n := by
        have hstep : (1 / (8 * (2 : ℝ) ^ (2 * (d + 2)))) * ((p : ℝ) ^ n / ((p : ℝ) ^ m)) ≤
            (1 / (4 * (2 : ℝ) ^ (2 * (d + 2)))) * ((1 - γ m) * ((p : ℝ) ^ n / ((p : ℝ) ^ m))) := by
          have h1 : (1 / (8 * (2 : ℝ) ^ (2 * (d + 2)))) =
              (1 / (4 * (2 : ℝ) ^ (2 * (d + 2)))) * (1 / 2) := by ring
          rw [h1, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h1mγ (by positivity)) (by positivity)
        exact (mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)).trans hlb
      have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := by positivity
      have hpm_pos : (0 : ℝ) < (p : ℝ) ^ m := by positivity
      have hfac_pos : (0 : ℝ) < (1 / (8 * (2 : ℝ) ^ (2 * (d + 2)))) * ((p : ℝ) ^ n / ((p : ℝ) ^ m)) := by
        positivity
      have hdiv := (le_div_iff₀ hfac_pos).mpr hlb2
      have hratio : ε_d * (p : ℝ) ^ n /
          ((1 / (8 * (2 : ℝ) ^ (2 * (d + 2)))) * ((p : ℝ) ^ n / ((p : ℝ) ^ m))) =
          (1 / (4 * (2 : ℝ) ^ (d + 2))) * (p : ℝ) ^ m := by
        dsimp only [ε_d]
        have hpow3 : (2 : ℝ) ^ (3 * (d + 2)) = (2 : ℝ) ^ (2 * (d + 2)) * (2 : ℝ) ^ (d + 2) := by
          rw [← pow_add]; congr 1; ring
        rw [hpow3]
        field_simp [hpn_pos.ne', hpm_pos.ne']
        ring
      rw [hratio] at hdiv
      exact hdiv
    have hg_det : ∀ x x' : Fin n → ZMod p,
        (∀ i : Fin m, eval x (g i) = eval x' (g i)) →
        eval x P = eval x' P :=
      kl_lemma_15 hP_deg (hγ_pos m) ((hγ_le_eighth m).trans (by norm_num)) hR_size
        (fun x x' y' hx => hcor2 hg_deg hreg2 x x' y' hx) hbad_count
    have hexpand_g : ∀ i : Fin m,
        ∃ (a_i : Fin (3 ^ (d + 1)) → Fin n → ZMod p),
          ∀ x x' : Fin n → ZMod p,
            (∀ j : Fin (3 ^ (d + 1)), eval x (polyDeriv (a_i j) P) =
              eval x' (polyDeriv (a_i j) P)) →
            eval x (g i) = eval x' (g i) := by
      intro i
      rcases hg_der i with ⟨t, ht1, hgt⟩
      have hpos_gi : 1 ≤ (g i).totalDegree := le_trans (hreg.1.1 i).1 (hreg.1.1 i).2
      have ht_le : t ≤ d + 1 := by
        have := totalDegree_add_le_of_mem_DerIter hgt hpos_gi
        omega
      obtain ⟨k, hk_le, ak, ck, hlin⟩ := exists_linComb_der_of_mem_DerIter ht1 hgt
      have hk_le' : k ≤ 3 ^ (d + 1) := hk_le.trans (Nat.pow_le_pow_right (by norm_num) ht_le)
      refine ⟨fun j => if h : j.1 < k then ak ⟨j.1, h⟩ else 0, fun x x' hEq => ?_⟩
      rw [hlin x, hlin x']
      refine sum_congr rfl fun j _ => ?_
      congr 1
      have h := hEq ⟨j.1, lt_of_lt_of_le j.2 hk_le'⟩
      simpa [j.2] using h
    choose a_g ha_g using hexpand_g
    let eFlat : Fin (m * 3 ^ (d + 1)) ≃ Fin m × Fin (3 ^ (d + 1)) := finProdFinEquiv.symm
    refine ⟨m * 3 ^ (d + 1), Nat.mul_le_mul_right _ hm_max,
      fun idx => a_g (eFlat idx).1 (eFlat idx).2, fun x x' hEq => ?_⟩
    refine hg_det x x' fun i => ha_g i x x' fun j => ?_
    have h := hEq (eFlat.symm (i, j))
    simpa using h
theorem qualitative_rank_of_prime {p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    ∃ R : ℝ → ℕ,
      ∀ δ : ℝ, 0 < δ → ∀ n : ℕ, 0 < n →
        ∀ P : MvPolynomial (Fin n) (ZMod p), P.totalDegree = d →
          ¬HasRankAtMost P d (R δ) → IsEquidistributed P δ := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  classical
  let R : ℝ → ℕ := fun δ =>
    if hδ : 0 < δ then
      Classical.choose (kl_theorem_2 p d (δ / (p : ℝ))
        (div_pos hδ (by exact_mod_cast hp.pos)))
    else 0
  refine ⟨R, fun δ hδ n hn P hdeg hnot => ?_⟩
  by_cases hge : (p : ℝ) ≤ δ
  · exact isEquidistributed_of_ge_p hn P hge
  · by_contra hnot_eq
    obtain ⟨c, hc_ne, hbias_gt⟩ := not_isEquidistributed_imp_exists_bias hn hδ hnot_eq
    let cP : MvPolynomial (Fin n) (ZMod p) := MvPolynomial.C c * P
    have hcP_deg : cP.totalDegree ≤ d := by
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add, hdeg]
    have hspec := Classical.choose_spec (kl_theorem_2 p d (δ / (p : ℝ))
      (div_pos hδ (by exact_mod_cast hp.pos)))
    obtain ⟨s, hs_le, a, hdet⟩ := hspec n cP hcP_deg hbias_gt.le
    have hR_eq : R δ = Classical.choose (kl_theorem_2 p d (δ / (p : ℝ))
        (div_pos hδ (by exact_mod_cast hp.pos))) := dif_pos hδ
    let Q : Fin s → MvPolynomial (Fin n) (ZMod p) := fun t => polyDeriv (a t) cP
    let B : (Fin s → ZMod p) → ZMod p := fun v =>
      if h : ∃ x : Fin n → ZMod p, (fun t => eval x (Q t)) = v
      then eval (Classical.choose h) cP else 0
    have hcP_rank : HasRankAtMost cP d (R δ) := by
      refine ⟨s, hR_eq ▸ hs_le, Q, B, ?_, ?_⟩
      · intro t
        by_cases h0 : cP.totalDegree = 0
        · rw [show Q t = 0 from polyDeriv_eq_zero_of_totalDegree_zero (a t) h0,
            totalDegree_zero]
          omega
        · exact lt_of_lt_of_le (totalDegree_polyDeriv_lt (a t) (by omega)) hcP_deg
      · intro x
        have hex : ∃ y : Fin n → ZMod p, (fun t => eval y (Q t)) =
            (fun t => eval x (Q t)) := ⟨x, rfl⟩
        dsimp only [B]
        rw [dif_pos hex]
        exact hdet x (Classical.choose hex) (fun t => (congrFun (Classical.choose_spec hex) t).symm)
    exact hnot ((hasRankAtMost_C_mul_iff hc_ne P).mp hcP_rank)
end Theorem2
end Mo373935KL

theorem OMA.solution : OMA.R_mo_373935_R1.H2 := by
  intro p d hp hd
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases hd1 : d = 1
  · subst hd1
    refine ⟨fun _ => 0, fun δ hδ n hn P hdeg _ _ =>
      Mo373935.isEquidistributed_of_totalDegree_one hn hdeg hδ, fun _ =>
      ⟨1, 0, zero_lt_one, fun _ _ => by simp⟩⟩
  · by_cases hdp : d < p
    · obtain ⟨R, C, e, hC, hbound, heq⟩ := Mo373935MZ.polylog_rank_of_lt_prime hp (by omega) hdp
      exact ⟨R, fun δ hδ n hn P hdeg _ hnot => heq δ hδ n hn P hdeg hnot,
        fun _ => ⟨C, e, hC, hbound⟩⟩
    · obtain ⟨R, heq⟩ := Mo373935KL.qualitative_rank_of_prime (d := d) hp hd
      exact ⟨R, fun δ hδ n hn P hdeg _ hnot => heq δ hδ n hn P hdeg hnot,
        fun hlt => (hdp hlt).elim⟩
