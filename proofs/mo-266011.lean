import OMAStatements.S_mo_266011
import Mathlib

namespace OMA_H_S
open MvPolynomial
variable {k : Type} [Field k]

-- weighted degree vanishing: substitution arguments via coefficients
lemma deg01_F (f : MvPolynomial (Fin 4) k) (h : ∀ d ∈ f.support, d 0 = 0 ∧ d 1 = 0 ∧ d 2 + d 3 = 3) :
    IsWeightedHomogeneous (![1,1,0,0] : Fin 4 → ℕ) f 0 := by
  intro d hd
  have := h d (mem_support_iff.2 hd)
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_four, this.1, this.2.1]

lemma bihom_wh (a b : ℕ) (p : MvPolynomial (Fin 4) k) (h : ∀ d ∈ p.support, d 0 + d 1 = a ∧ d 2 + d 3 = b) :
    IsWeightedHomogeneous (![1,1,0,0] : Fin 4 → ℕ) p a := by
  intro d hd
  have := h d (mem_support_iff.2 hd)
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_four, this.1]

lemma low_zero (w : Fin 4 → ℕ) (F G : MvPolynomial (Fin 4) k) (hF : IsWeightedHomogeneous w F 3)
    (hF0 : F ≠ 0) (a : ℕ) (ha : a < 3) (h : IsWeightedHomogeneous w (F * G) a) :
    F * G = 0 := by
  classical
  by_contra hne
  have hG : G ≠ 0 := right_ne_zero_of_mul hne
  have key : ∃ n, weightedHomogeneousComponent w n G ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hG
    ext d
    have := congrArg (coeff d) (hc (Finsupp.weight w d))
    rw [coeff_weightedHomogeneousComponent] at this
    simpa using this
  obtain ⟨n, hn⟩ := key
  have h1 : weightedHomogeneousComponent w (3+n) (F*G) = 0 :=
    h.weightedHomogeneousComponent_ne _ (by omega)
  have h2 : weightedHomogeneousComponent w (3+n) (F*G)
      = F * weightedHomogeneousComponent w n G := by
    conv_lhs => rw [← sum_weightedHomogeneousComponent w G]
    rw [mul_finsum, map_finsum]
    · rw [finsum_eq_single _ n]
      · exact (hF.mul (weightedHomogeneousComponent_isWeightedHomogeneous _ _)).weightedHomogeneousComponent_same
      · intro m hm
        exact (hF.mul (weightedHomogeneousComponent_isWeightedHomogeneous m G)).weightedHomogeneousComponent_ne _ (by omega)
    · refine (weightedHomogeneousComponent_finsupp (w := w) G).subset (fun m hm => ?_)
      rw [Function.mem_support] at hm ⊢
      intro h0
      apply hm
      show F * weightedHomogeneousComponent w m G = 0
      rw [h0, mul_zero]
  rw [h1] at h2
  exact mul_ne_zero hF0 hn h2.symm

lemma yw (a b : ℕ) (p : MvPolynomial (Fin 4) k) (h : ∀ d ∈ p.support, d 0 + d 1 = a ∧ d 2 + d 3 = b) :
    IsWeightedHomogeneous (![0,0,1,1] : Fin 4 → ℕ) p b := by
  intro d hd
  have := h d (mem_support_iff.2 hd)
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_four, this.2]

lemma back (a b : ℕ) (p : MvPolynomial (Fin 4) k)
    (hx : IsWeightedHomogeneous (![1,1,0,0] : Fin 4 → ℕ) p a)
    (hy : IsWeightedHomogeneous (![0,0,1,1] : Fin 4 → ℕ) p b) :
    ∀ d ∈ p.support, d 0 + d 1 = a ∧ d 2 + d 3 = b := by
  intro d hd
  have h1 := hx (mem_support_iff.1 hd)
  have h2 := hy (mem_support_iff.1 hd)
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_four] at h1 h2
  exact ⟨h1, h2⟩

end OMA_H_S

open MvPolynomial OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_266011.main := by
  intro k _ f₀ f₁ f₂ f₃ h0 h1 h2 h3 hf0 hf3
  intro F bihom I
  classical
  have w0 := deg01_F f₀ h0
  have w1 := deg01_F f₁ h1
  have w2 := deg01_F f₂ h2
  have w3 := deg01_F f₃ h3
  have X0 : IsWeightedHomogeneous (![1,1,0,0] : Fin 4 → ℕ) (X 0 : MvPolynomial (Fin 4) k) 1 :=
    isWeightedHomogeneous_X _ _ _
  have X1 : IsWeightedHomogeneous (![1,1,0,0] : Fin 4 → ℕ) (X 1 : MvPolynomial (Fin 4) k) 1 :=
    isWeightedHomogeneous_X _ _ _
  have wF : IsWeightedHomogeneous (![1,1,0,0] : Fin 4 → ℕ) F 3 :=
    ((((X0.pow 3).mul w0).add (((X0.pow 2).mul X1).mul w1)).add ((X0.mul (X1.pow 2)).mul w2)).add
      ((X1.pow 3).mul w3)
  -- evaluate at x0 = 0 / x1 = 0
  have z : ∀ (i : Fin 4) (f : MvPolynomial (Fin 4) k), (i = 0 ∨ i = 1) → (∀ d ∈ f.support, d 0 = 0 ∧ d 1 = 0 ∧ d 2 + d 3 = 3) →
      aeval (fun j => if j = i then (0 : MvPolynomial (Fin 4) k) else X j) f = f := by
    intro i f hi hf
    conv_rhs => rw [← aeval_X_left_apply f]
    refine eval₂Hom_congr' rfl (fun j hj _ => ?_) rfl
    obtain ⟨d, hd, hjd⟩ := mem_vars j |>.1 hj
    have := hf d hd
    have : j ≠ i := by
      rintro rfl
      rcases hi with rfl | rfl <;> simp [this.1, this.2.1] at hjd
    simp [this]
  have hF0 : F ≠ 0 := by
    intro h
    have := congrArg (aeval (fun j => if j = (1:Fin 4) then (0 : MvPolynomial (Fin 4) k) else X j)) h
    simp [F, X_ne_zero] at this
    exact hf0 ((z 1 f₀ (Or.inr rfl) h0).symm.trans this)
  have pX0 : Prime (X 0 : MvPolynomial (Fin 4) k) := X_prime
  have pX1 : Prime (X 1 : MvPolynomial (Fin 4) k) := X_prime
  have n0 : ¬ (X 0 : MvPolynomial (Fin 4) k) ∣ F := by
    rintro ⟨c, hc⟩
    have := congrArg (aeval (fun j => if j = (0:Fin 4) then (0 : MvPolynomial (Fin 4) k) else X j)) hc
    simp [F, X_ne_zero] at this
    exact hf3 ((z 0 f₃ (Or.inl rfl) h3).symm.trans this)
  have n1 : ¬ (X 1 : MvPolynomial (Fin 4) k) ∣ F := by
    rintro ⟨c, hc⟩
    have := congrArg (aeval (fun j => if j = (1:Fin 4) then (0 : MvPolynomial (Fin 4) k) else X j)) hc
    simp [F, X_ne_zero] at this
    exact hf0 ((z 1 f₀ (Or.inr rfl) h0).symm.trans this)
  have cancel : ∀ (x : MvPolynomial (Fin 4) k), Prime x → ¬ x ∣ F → ∀ (N : ℕ) (g : MvPolynomial (Fin 4) k),
      F ∣ x ^ N * g → F ∣ g := by
    intro x px nx N g ⟨c, hc⟩
    have : x ^ N ∣ c := px.pow_dvd_of_dvd_mul_left N nx ⟨g, hc.symm⟩
    obtain ⟨e, he⟩ := this
    refine ⟨e, mul_left_cancel₀ (pow_ne_zero N px.ne_zero) ?_⟩
    rw [hc, he]; ring
  have memI : ∀ g, g ∈ I ↔ F ∣ g := fun g => Ideal.mem_span_singleton
  have low : ∀ (a : ℕ) (g : MvPolynomial (Fin 4) k), a < 3 → IsWeightedHomogeneous (![1,1,0,0] : Fin 4 → ℕ) g a →
      F ∣ g → g = 0 := by
    rintro a g ha hg ⟨c, rfl⟩
    exact low_zero _ F c wF hF0 a ha hg
  refine ⟨?_, ?_, ?_, fun m hm => by omega⟩
  · intro m hm d₀ d₁ P Q hP hQ ⟨N, hN⟩
    have h := (memI _).1 hN
    rw [mul_pow, mul_assoc] at h
    have h := cancel _ pX1 n1 N _ (cancel _ pX0 n0 N _ h)
    have Y : ∀ (i : Fin 4), (i = 0 ∨ i = 1) → ∀ n : ℕ,
        IsWeightedHomogeneous (![0,0,1,1] : Fin 4 → ℕ) ((X i : MvPolynomial (Fin 4) k) ^ n) 0 := by
      intro i hi n
      have : IsWeightedHomogeneous (![0,0,1,1] : Fin 4 → ℕ) (X i : MvPolynomial (Fin 4) k) 0 := by
        have := isWeightedHomogeneous_X k (![0,0,1,1] : Fin 4 → ℕ) i
        rcases hi with rfl | rfl <;> simpa using this
      simpa using this.pow n
    have hH : IsWeightedHomogeneous (![0,0,1,1] : Fin 4 → ℕ) (X 1 ^ d₁ * P - X 0 ^ d₀ * Q) m := by
      have a := (Y 1 (Or.inr rfl) d₁).mul (yw _ _ P hP)
      have b := (Y 0 (Or.inl rfl) d₀).mul (yw _ _ Q hQ)
      rw [zero_add] at a b
      exact a.sub b
    have H0 : X 1 ^ d₁ * P - X 0 ^ d₀ * Q = 0 := by
      obtain ⟨c, hc⟩ := h
      rw [hc] at hH ⊢
      have wFy : IsWeightedHomogeneous (![0,0,1,1] : Fin 4 → ℕ) F 3 := by
        have y3 : ∀ f : MvPolynomial (Fin 4) k, (∀ d ∈ f.support, d 0 = 0 ∧ d 1 = 0 ∧ d 2 + d 3 = 3) →
            IsWeightedHomogeneous (![0,0,1,1] : Fin 4 → ℕ) f 3 := fun f hf =>
          yw 0 3 f (fun d hd => by have := hf d hd; omega)
        have a := (Y 0 (Or.inl rfl) 3).mul (y3 _ h0)
        have b := ((Y 0 (Or.inl rfl) 2).mul (Y 1 (Or.inr rfl) 1)).mul (y3 _ h1)
        have c' := ((Y 0 (Or.inl rfl) 1).mul (Y 1 (Or.inr rfl) 2)).mul (y3 _ h2)
        have d := (Y 1 (Or.inr rfl) 3).mul (y3 _ h3)
        simp only [pow_one, zero_add, add_zero] at a b c' d
        exact ((a.add b).add c').add d
      exact low_zero _ F c wFy hF0 m (by omega) hH
    have E := sub_eq_zero.1 H0
    have nx : ¬ (X 0 : MvPolynomial (Fin 4) k) ∣ X 1 ^ d₁ := by
      intro hd
      have := pX0.dvd_of_dvd_pow hd
      rw [X_dvd_X] at this
      exact absurd this (by decide)
    obtain ⟨r, hr⟩ : X 0 ^ d₀ ∣ P := pX0.pow_dvd_of_dvd_mul_left d₀ nx ⟨Q, E⟩
    have hQr : Q = X 1 ^ d₁ * r := by
      refine mul_left_cancel₀ (pow_ne_zero d₀ pX0.ne_zero) ?_
      rw [← E, hr]; ring
    refine ⟨r, ?_, 0, ?_, ?_⟩
    · intro d hd
      have : Finsupp.single 0 d₀ + d ∈ P.support := by
        rw [mem_support_iff, hr, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
        exact mem_support_iff.1 hd
      have := hP _ this
      simp at this
      omega
    · simp [hr]
    · simp [hQr]
  · intro m r₁ r₂ hr₁ hr₂ ⟨N, hN⟩
    have := cancel _ pX0 n0 N _ ((memI _).1 hN)
    exact sub_eq_zero.1 (low 0 _ (by omega) ((bihom_wh 0 m r₁ hr₁).sub (bihom_wh 0 m r₂ hr₂)) this)
  · intro m hm
    have y2 : IsWeightedHomogeneous (![1,1,0,0] : Fin 4 → ℕ) (X 2 ^ (m-3) : MvPolynomial (Fin 4) k) 0 := by
      have : IsWeightedHomogeneous (![1,1,0,0] : Fin 4 → ℕ) (X 2 : MvPolynomial (Fin 4) k) 0 :=
        isWeightedHomogeneous_X _ _ _
      simpa using this.pow (m-3)
    have y2' : IsWeightedHomogeneous (![0,0,1,1] : Fin 4 → ℕ) (X 2 ^ (m-3) : MvPolynomial (Fin 4) k) (m-3) := by
      have : IsWeightedHomogeneous (![0,0,1,1] : Fin 4 → ℕ) (X 2 : MvPolynomial (Fin 4) k) 1 :=
        isWeightedHomogeneous_X _ _ _
      simpa using this.pow (m-3)
    have x0' : IsWeightedHomogeneous (![0,0,1,1] : Fin 4 → ℕ) (X 0 : MvPolynomial (Fin 4) k) 0 :=
      isWeightedHomogeneous_X _ _ _
    have x1' : IsWeightedHomogeneous (![0,0,1,1] : Fin 4 → ℕ) (X 1 : MvPolynomial (Fin 4) k) 0 :=
      isWeightedHomogeneous_X _ _ _
    have y3 : ∀ f : MvPolynomial (Fin 4) k, (∀ d ∈ f.support, d 0 = 0 ∧ d 1 = 0 ∧ d 2 + d 3 = 3) →
        IsWeightedHomogeneous (![0,0,1,1] : Fin 4 → ℕ) f 3 := fun f hf =>
      yw 0 3 f (fun d hd => by have := hf d hd; omega)
    have e : m - 3 + 3 = m := by omega
    have Px : IsWeightedHomogeneous (![1,1,0,0] : Fin 4 → ℕ) (X 2 ^ (m-3) * (X 0 * X 1 * f₂ + X 1 ^ 2 * f₃)) 2 :=
      y2.mul (((X0.mul X1).mul w2).add ((X1.pow 2).mul w3))
    have Py : IsWeightedHomogeneous (![0,0,1,1] : Fin 4 → ℕ) (X 2 ^ (m-3) * (X 0 * X 1 * f₂ + X 1 ^ 2 * f₃)) m := by
      have a := (x0'.mul x1').mul (y3 _ h2)
      have b := (x1'.pow 2).mul (y3 _ h3)
      simp only [smul_zero, zero_add, add_zero] at a b
      have := y2'.mul (a.add b)
      rwa [e] at this
    have Qx : IsWeightedHomogeneous (![1,1,0,0] : Fin 4 → ℕ) (-(X 2 ^ (m-3) * (X 0 * f₀ + X 1 * f₁))) 1 :=
      (weightedHomogeneousSubmodule k _ 1).neg_mem (y2.mul ((X0.mul w0).add (X1.mul w1)))
    have Qy : IsWeightedHomogeneous (![0,0,1,1] : Fin 4 → ℕ) (-(X 2 ^ (m-3) * (X 0 * f₀ + X 1 * f₁))) m := by
      have a := x0'.mul (y3 _ h0)
      have b := x1'.mul (y3 _ h1)
      simp only [zero_add] at a b
      have := y2'.mul (a.add b)
      rw [e] at this
      exact (weightedHomogeneousSubmodule k _ m).neg_mem this
    refine ⟨2, 1, _, _, back _ _ _ Px Py, back _ _ _ Qx Qy, (memI _).2 ⟨X 2 ^ (m-3), by simp only [F]; ring⟩, ?_⟩
    rintro ⟨r, hr, N, hN⟩
    have h := cancel _ pX0 n0 N _ ((memI _).1 hN)
    have hx : IsWeightedHomogeneous (![1,1,0,0] : Fin 4 → ℕ) (X 0 ^ 2 * r) 2 := by
      have := (X0.pow 2).mul (bihom_wh 0 m r hr)
      simpa using this
    have E := sub_eq_zero.1 (low 2 _ (by omega) (Px.sub hx) h)
    have := congrArg (aeval (fun j => if j = (0:Fin 4) then (0 : MvPolynomial (Fin 4) k) else X j)) E
    simp [X_ne_zero] at this
    exact hf3 ((z 0 f₃ (Or.inl rfl) h3).symm.trans this)
