import OMAStatements.S_mo_227342

open OMA.S_mo_227342
open MvPolynomial Filter

namespace OMA.P_mo_227342

variable {n p : ℕ} [Fact p.Prime]

noncomputable def slice (j : Fin n) (b : Fin n → ℤ_[p]) (f : MvPolynomial (Fin n) ℤ) :
    Polynomial ℤ_[p] :=
  MvPolynomial.aeval (fun i => if i = j then Polynomial.X else Polynomial.C (b i)) f

lemma slice_eval (j : Fin n) (b : Fin n → ℤ_[p]) (f : MvPolynomial (Fin n) ℤ) (z : ℤ_[p]) :
    Polynomial.aeval z (slice j b f) = MvPolynomial.aeval (Function.update b j z) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [slice]
  | add f g hf hg =>
    simp [slice] at hf hg
    simp [slice, hf, hg]
  | mul_X f i hf =>
    simp [slice] at hf
    by_cases hi : i = j <;> simp [slice, hf, hi, Function.update]

lemma slice_deriv (j : Fin n) (b : Fin n → ℤ_[p]) (f : MvPolynomial (Fin n) ℤ) :
    Polynomial.derivative (slice j b f) = slice j b (pderiv j f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [slice, pderiv_C]
  | add f g hf hg =>
    simp [slice] at hf hg
    simp [slice, hf, hg]
  | mul_X f i hf =>
    simp only [slice] at hf
    by_cases hi : i = j <;>
      simp [slice, hf, hi, pderiv_mul, Polynomial.derivative_mul, Pi.single_apply, add_comm, mul_comm]

lemma cont (f : MvPolynomial (Fin n) ℤ) :
    Continuous (fun b : Fin n → ℤ_[p] => MvPolynomial.aeval b f) := by
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  exact MvPolynomial.continuous_eval _

lemma unit_near {a b : ℤ_[p]} (ha : IsUnit a) (h : ‖b - a‖ < 1) : IsUnit b := by
  rw [PadicInt.isUnit_iff] at ha ⊢
  have he : b = (b - a) + a := by ring
  rw [he, PadicInt.norm_add_eq_max_of_ne (by rw [ha]; exact ne_of_lt h), ha, max_eq_right h.le]

lemma local_root (f : MvPolynomial (Fin n) ℤ) (a : Fin n → ℤ_[p]) (j : Fin n)
    (hu : ∀ i, IsUnit (a i)) (hf : MvPolynomial.aeval a f = 0)
    (hd : MvPolynomial.aeval a (pderiv j f) ≠ 0) :
    ∃ k : ℕ, ∀ b : Fin n → ℤ_[p], b j = a j →
      (∀ i, ‖b i - a i‖ ≤ ((p : ℝ)⁻¹)^k) →
      ∃ c : Fin n → ℤ_[p], (∀ i, IsUnit (c i)) ∧ MvPolynomial.aeval c f = 0 ∧
        ∀ i, i ≠ j → c i = b i := by
  let r := ‖MvPolynomial.aeval a (pderiv j f)‖
  have hr : 0 < r := norm_pos_iff.mpr hd
  obtain ⟨d₁, hd₁, h₁⟩ := Metric.continuousAt_iff.mp (cont (p := p) f).continuousAt
    (r^2) (by positivity)
  obtain ⟨d₂, hd₂, h₂⟩ := Metric.continuousAt_iff.mp (cont (p := p) (pderiv j f)).continuousAt
    r hr
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (lt_min (lt_min hd₁ hd₂) zero_lt_one)
    ((inv_lt_one₀ (by positivity : (0 : ℝ) < p)).2 hp)
  refine ⟨k, fun b hb hclose => ?_⟩
  have hdist : dist b a < min (min d₁ d₂) 1 := (dist_pi_lt_iff (by positivity)).2
    (fun i => by rw [dist_eq_norm]; exact (hclose i).trans_lt hk)
  have h₃ := h₁ (show dist b a < d₁ from hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have h₄ := h₂ (show dist b a < d₂ from hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have he : Function.update b j (a j) = b := by rw [← hb, Function.update_eq_self]
  have hn : ‖MvPolynomial.aeval b (pderiv j f)‖ = r := by
    let x := MvPolynomial.aeval b (pderiv j f)
    let y := MvPolynomial.aeval a (pderiv j f)
    change ‖x‖ = ‖y‖
    have hh : ‖x - y‖ < ‖y‖ := by simpa [dist_eq_norm, r, x, y] using h₄
    have hxy : x = (x-y)+y := by ring
    conv_lhs => rw [hxy]
    rw [PadicInt.norm_add_eq_max_of_ne (ne_of_lt hh), max_eq_right hh.le]
  have hs : ‖Polynomial.aeval (a j) (slice j b f)‖ <
      ‖Polynomial.aeval (a j) (Polynomial.derivative (slice j b f))‖ ^ 2 := by
    rw [slice_deriv, slice_eval, slice_eval, he, hn]
    simpa [dist_eq_norm, hf] using h₃
  obtain ⟨z, hz, hza, _⟩ := hensels_lemma hs
  rw [slice_deriv, slice_eval, he, hn] at hza
  rw [slice_eval] at hz
  refine ⟨Function.update b j z, ?_, hz, fun i hi => Function.update_of_ne hi ..⟩
  intro i
  by_cases hi : i = j
  · subst i
    rw [Function.update_self]
    exact unit_near (hu j) (hza.trans_le (PadicInt.norm_le_one _))
  · rw [Function.update_of_ne hi]
    exact unit_near (hu i) ((hclose i).trans_lt (hk.trans_le (min_le_right _ _)))

end OMA.P_mo_227342

open OMA.P_mo_227342

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_227342.main := by
  classical
  intro n p _ f ⟨a, hu, hf, j, hd⟩
  obtain ⟨k, hk⟩ := local_root f a j hu hf hd
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hn : n = (n-1)+1 := by have := j.isLt; omega
  let C : ℝ := ((p : ℝ)^k)^(n-1)
  have hC : 0 < C := by dsimp [C]; positivity
  have H : ∀ᶠ t : ℕ in atTop, C⁻¹ ≤ density p t f := by
    filter_upwards [eventually_ge_atTop k] with t ht
    let s := t-k
    have hks : k+s = t := Nat.add_sub_of_le ht
    let I := {i : Fin n // i ≠ j}
    let B := I → Fin (p^s)
    let b (v : B) (i : Fin n) : ℤ_[p] :=
      if h : i = j then a i else a i + (p : ℤ_[p])^k * ((v ⟨i,h⟩).val : ℤ_[p])
    have hb (v : B) : ∃ c : Fin n → ℤ_[p], (∀ i, IsUnit (c i)) ∧ MvPolynomial.aeval c f = 0 ∧
        ∀ i, i ≠ j → c i = b v i := by
      apply hk (b v) (by simp [b])
      intro i
      by_cases hi : i = j
      · simp [b, hi]
      · simp only [b, dif_neg hi, add_sub_cancel_left, norm_mul, norm_pow, PadicInt.norm_p]
        exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
    choose c hc hcf hcb using hb
    let F (v : B) : {x : Fin n → ZMod (p^t) // (∀ i, IsUnit (x i)) ∧
        MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom (ZMod (p^t))) f) = 0} :=
      ⟨fun i => PadicInt.toZModPow t (c v i), fun i => (hc v i).map (PadicInt.toZModPow t), by
        have h := congrArg (PadicInt.toZModPow t) (hcf v)
        rw [MvPolynomial.map_aeval, map_zero] at h
        rw [← MvPolynomial.eval₂_eq_eval_map]
        change MvPolynomial.eval₂ ((PadicInt.toZModPow t).comp (Int.castRingHom ℤ_[p])) _ f = 0 at h
        rw [RingHom.ext_int ((PadicInt.toZModPow t).comp (Int.castRingHom ℤ_[p])) (Int.castRingHom (ZMod (p^t)))] at h
        exact h⟩
    have hF : Function.Injective F := by
      intro v w hvw
      funext i
      have he := congrArg (fun x => x.val i.val) hvw
      change PadicInt.toZModPow t (c v i.val) = PadicInt.toZModPow t (c w i.val) at he
      rw [hcb _ _ i.property, hcb _ _ i.property] at he
      simp only [b, dif_neg i.property, map_add, map_mul, map_pow, map_natCast, add_right_inj] at he
      simp only [← Nat.cast_pow, ← Nat.cast_mul] at he
      change ((p^k * (v i).val : ℕ) : ZMod (p^t)) = ((p^k * (w i).val : ℕ) : ZMod (p^t)) at he
      have hlt (u : B) : p^k * (u i).val < p^t := by
        rw [← hks, pow_add]
        exact Nat.mul_lt_mul_of_pos_left (u i).isLt (pow_pos hp _)
      have hval := congrArg ZMod.val he
      rw [ZMod.val_natCast_of_lt (hlt v), ZMod.val_natCast_of_lt (hlt w)] at hval
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left (pow_pos hp k) hval)
    have hcard : Nat.card B ≤ nu p t f := Nat.card_le_card_of_injective F hF
    have hI : Fintype.card I = n-1 := by
      dsimp [I]
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    rw [Nat.card_eq_fintype_card] at hcard
    change Fintype.card (I → Fin (p^s)) ≤ _ at hcard
    rw [Fintype.card_pi] at hcard
    simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ, hI] at hcard
    have hcard' : ((p : ℝ)^s) ^ (n-1) ≤ (nu p t f : ℝ) := by
      exact_mod_cast hcard
    have htot : (0 : ℝ) < Nat.totient (p^t) := by exact_mod_cast Nat.totient_pos.mpr (pow_pos hp t)
    have hden : (Nat.totient (p^t) : ℝ)^n ≤ ((p : ℝ)^t)^n := by
      gcongr
      exact_mod_cast Nat.totient_le (p^t)
    rw [density, le_div_iff₀ (pow_pos htot _)]
    calc
      C⁻¹ * (Nat.totient (p^t) : ℝ)^n ≤ C⁻¹ * ((p : ℝ)^t)^n := by gcongr
      _ = (p : ℝ)^t * ((p : ℝ)^s)^(n-1) := by
        have hpower : ((p : ℝ)^t)^(n-1) = C * ((p : ℝ)^s)^(n-1) := by
          rw [← hks, pow_add, mul_pow]
        rw [show ((p : ℝ)^t)^n = ((p : ℝ)^t)^(n-1) * (p : ℝ)^t by conv_lhs => rw [hn, pow_succ], hpower]
        field_simp
        <;> ring
      _ ≤ (p : ℝ)^t * (nu p t f : ℝ) := by gcongr
  exact ⟨⟨C⁻¹, inv_pos.mpr hC, H⟩, fun L hL => (inv_pos.mpr hC).trans_le (ge_of_tendsto hL H)⟩
