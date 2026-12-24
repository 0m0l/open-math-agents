import OMAReductions.R_oeis_a004109_R1


namespace OMA.CubicH1
open Finset

section Nil
variable {A : Type*} [CommRing A] [Algebra ℚ A]

theorem exp_log_one_add (y : A) (hy : y ^ 4 = 0) :
    IsNilpotent.exp (y - algebraMap ℚ A (1/2) * y^2 + algebraMap ℚ A (1/3) * y^3) = 1 + y := by
  have hz : (y - algebraMap ℚ A (1/2)*y^2 + algebraMap ℚ A (1/3)*y^3)^4 = 0 := by
    have : (y - algebraMap ℚ A (1/2)*y^2 + algebraMap ℚ A (1/3)*y^3)^4 =
      y^4 * (1 - algebraMap ℚ A (1/2)*y + algebraMap ℚ A (1/3)*y^2)^4 := by ring
    rw [this, hy, zero_mul]
  rw [IsNilpotent.exp_eq_sum hz]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Algebra.smul_def]
  norm_num
  have hK : algebraMap ℚ A (1/6) + algebraMap ℚ A (1/3) - 2 * algebraMap ℚ A (1/2) ^ 2 = 0 := by
    have := congrArg (algebraMap ℚ A) (show (1/6:ℚ) + 1/3 - 2*(1/2)^2 = 0 by norm_num)
    simpa only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_zero] using this
  set h := algebraMap ℚ A (1/2)
  set t := algebraMap ℚ A (1/3)
  set x := algebraMap ℚ A (1/6)
  linear_combination y^3 * hK + ((-3)*h*x + (2)*h*t + (1)*h^3 + (3)*y*t*x + (3)*y*h^2*x + (-2)*y*h^2*t + (-6)*y^2*h*t*x + (1)*y^2*h*t^2 + (-1)*y^2*h^3*x + (3)*y^3*t^2*x + (3)*y^3*h^2*t*x + (-3)*y^4*h*t^2*x + (1)*y^5*t^3*x) * hy

theorem exp_cubic (x a b c : A) (hx : x ^ 4 = 0) :
    IsNilpotent.exp (a * x + b * x^2 + c * x^3) = 1 + a * x
      + (algebraMap ℚ A (1/2) * a^2 + b) * x^2 + (algebraMap ℚ A (1/6) * a^3 + a * b + c) * x^3 := by
  have hz : (a * x + b * x^2 + c * x^3)^4 = 0 := by
    have : (a * x + b * x^2 + c * x^3)^4 = x^4 * (a + b*x + c*x^2)^4 := by ring
    rw [this, hx, zero_mul]
  rw [IsNilpotent.exp_eq_sum hz]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Algebra.smul_def]
  norm_num
  have h2 : 2 * algebraMap ℚ A (1/2) = 1 := by
    have := congrArg (algebraMap ℚ A) (show (2:ℚ) * (1/2) = 1 by norm_num)
    simpa only [map_mul, map_ofNat, map_one] using this
  set h := algebraMap ℚ A (1/2)
  set s := algebraMap ℚ A (1/6)
  linear_combination (a*b*x^3) * h2 + ((1)*b^2*h + (2)*a*c*h + (3)*a^2*b*s + (2)*x*b*c*h + (3)*x*a*b^2*s + (3)*x*a^2*c*s + (1)*x^2*c^2*h + (1)*x^2*b^3*s + (6)*x^2*a*b*c*s + (3)*x^3*b^2*c*s + (3)*x^3*a*c^2*s + (3)*x^4*b*c^2*s + (1)*x^5*c^3*s) * hx


theorem exp_sum' {ι : Type*} (s : Finset ι) (f : ι → A) (hf : ∀ i ∈ s, IsNilpotent (f i)) :
    IsNilpotent.exp (∑ i ∈ s, f i) = ∏ i ∈ s, IsNilpotent.exp (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [IsNilpotent.exp_zero]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj,
      IsNilpotent.exp_add_of_commute (Commute.all _ _) (hf j (by simp))
        (isNilpotent_sum fun i hi => hf i (by simp [hi])), ih (fun i hi => hf i (by simp [hi]))]

theorem pair_sum {V : Type*} [Fintype V] [LinearOrder V] (a : V → A) :
    2 * ∑ p ∈ (univ.filter fun p : V × V => p.1 < p.2), a p.1 * a p.2
      = (∑ i, a i)^2 - ∑ i, a i ^ 2 := by
  have hsq : (∑ i, a i)^2 = ∑ p : V × V, a p.1 * a p.2 := by
    rw [sq, Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
  have hsplit : ∀ p : V × V, a p.1 * a p.2 = (if p.1 < p.2 then a p.1 * a p.2 else 0)
      + (if p.2 < p.1 then a p.1 * a p.2 else 0) + (if p.1 = p.2 then a p.1 * a p.2 else 0) := by
    intro p
    rcases lt_trichotomy p.1 p.2 with h|h|h
    · simp [h, not_lt.mpr h.le, h.ne]
    · simp [h]
    · simp [h, not_lt.mpr h.le, h.ne']
  have hswap : ∑ p ∈ (univ.filter fun p : V × V => p.2 < p.1), a p.1 * a p.2
      = ∑ p ∈ (univ.filter fun p : V × V => p.1 < p.2), a p.1 * a p.2 := by
    refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_ <;> simp [mul_comm]
  have hdiag : ∑ p ∈ (univ.filter fun p : V × V => p.1 = p.2), a p.1 * a p.2 = ∑ i, a i ^ 2 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp [sq]
  have htot : ∑ p : V × V, a p.1 * a p.2 =
      ∑ p ∈ (univ.filter fun p : V × V => p.1 < p.2), a p.1 * a p.2
      + ∑ p ∈ (univ.filter fun p : V × V => p.2 < p.1), a p.1 * a p.2
      + ∑ p ∈ (univ.filter fun p : V × V => p.1 = p.2), a p.1 * a p.2 := by
    rw [Finset.sum_congr rfl (fun p _ => hsplit p), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter]
  rw [hsq, htot, hswap, hdiag]
  ring

end Nil

def mom (c : ℚ) (a : ℕ) : ℚ :=
  if Even a then c ^ (a/2) * (a.factorial : ℚ) / ((a/2).factorial : ℚ) else 0

theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (K : ℕ) :
    ∑ a ∈ range (2*K), f a = ∑ k ∈ range K, (f (2*k) + f (2*k+1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2*(K+1) = 2*K+1+1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    abel

theorem mom_even (c : ℚ) (k : ℕ) : mom c (2*k) / ((2*k).factorial : ℚ) = c^k / k.factorial := by
  have h : Even (2*k) := even_two_mul k
  simp only [mom, h, if_true, Nat.mul_div_cancel_left k (by norm_num : 0 < 2)]
  have : ((2*k).factorial : ℚ) ≠ 0 := by positivity
  field_simp

theorem mom_odd (c : ℚ) (k : ℕ) : mom c (2*k+1) = 0 := by
  simp [mom]

section Nil2
variable {A : Type*} [CommRing A] [Algebra ℚ A]

theorem momsum (t : A) (K : ℕ) (hK : t ^ K = 0) (c : ℚ) :
    ∑ a ∈ range K, (mom c a / a.factorial) • t ^ a = IsNilpotent.exp (algebraMap ℚ A c * t^2) := by
  have h1 : (algebraMap ℚ A c * t^2)^K = 0 := by
    rw [mul_pow, ← pow_mul, pow_eq_zero_of_le (by omega) hK, mul_zero]
  rw [IsNilpotent.exp_eq_sum h1]
  have h2 : ∑ a ∈ range K, (mom c a / a.factorial) • t ^ a
      = ∑ a ∈ range (2*K), (mom c a / a.factorial) • t ^ a := by
    rw [show 2*K = K + K by ring, sum_range_add]
    simp [pow_add, hK]
  rw [h2, sum_range_two_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [mom_even, mom_odd, zero_div, zero_smul, add_zero, mul_pow, ← pow_mul, ← map_pow,
    ← Algebra.smul_def, smul_smul]
  congr 1
  ring


theorem exp_add4 (a b c d : A) (ha : IsNilpotent a) (hb : IsNilpotent b) (hc : IsNilpotent c)
    (hd : IsNilpotent d) :
    IsNilpotent.exp (a + b + c + d) =
      IsNilpotent.exp a * IsNilpotent.exp b * IsNilpotent.exp c * IsNilpotent.exp d := by
  have hab := (Commute.all a b).isNilpotent_add ha hb
  have habc := (Commute.all _ c).isNilpotent_add hab hc
  rw [IsNilpotent.exp_add_of_commute (Commute.all _ _) habc hd,
    IsNilpotent.exp_add_of_commute (Commute.all _ _) hab hc,
    IsNilpotent.exp_add_of_commute (Commute.all _ _) ha hb]

theorem nil_mul (a b : A) (hb : IsNilpotent b) : IsNilpotent (a * b) :=
  (Commute.all a b).isNilpotent_mul_left hb

theorem nil_log (y : A) (hy : y ^ 4 = 0) :
    IsNilpotent (y - algebraMap ℚ A (1/2) * y^2 + algebraMap ℚ A (1/3) * y^3) := by
  refine ⟨4, ?_⟩
  have : (y - algebraMap ℚ A (1/2)*y^2 + algebraMap ℚ A (1/3)*y^3)^4 =
      y^4 * (1 - algebraMap ℚ A (1/2)*y + algebraMap ℚ A (1/3)*y^2)^4 := by ring
  rw [this, hy, zero_mul]

theorem cst_H : 2 * algebraMap ℚ A (1/2) = 1 := by
  have := congrArg (algebraMap ℚ A) (show (2:ℚ) * (1/2) = 1 by norm_num)
  simpa only [map_mul, map_ofNat, map_one] using this

theorem cst_k1 : algebraMap ℚ A (-1/2) + algebraMap ℚ A (1/2) = 0 := by
  rw [← map_add]; norm_num

theorem cst_k2 : algebraMap ℚ A (-1/4) + algebraMap ℚ A (1/2) ^ 2 = 0 := by
  rw [← map_pow, ← map_add]; norm_num

theorem cst_k3 : algebraMap ℚ A (1/6) - algebraMap ℚ A (1/3) * algebraMap ℚ A (1/2) = 0 := by
  rw [← map_mul, ← map_sub]; norm_num

theorem nil_add (a b : A) (ha : IsNilpotent a) (hb : IsNilpotent b) : IsNilpotent (a + b) :=
  (Commute.all a b).isNilpotent_add ha hb

theorem nil_of_pow4 (y : A) (hy : y ^ 4 = 0) : IsNilpotent y := ⟨4, hy⟩

end Nil2

open MvPolynomial

section Poly
variable (N : ℕ)

noncomputable def e3 : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => 3)

theorem e3_apply (i : Fin N) : e3 N i = 3 := by simp [e3]

def lam (m : (Fin N ⊕ Fin 3) →₀ ℕ) : ℚ :=
  if ∀ i, m (Sum.inl i) = 3 then
    mom (1/2) (m (Sum.inr 0)) * mom (-1/4) (m (Sum.inr 1)) * mom (1/6) (m (Sum.inr 2)) else 0

def mq (m : Fin 3 →₀ ℕ) : ℚ := mom (1/2) (m 0) * mom (-1/4) (m 1) * mom (1/6) (m 2)

noncomputable def Lam : MvPolynomial (Fin N ⊕ Fin 3) ℚ →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (lam N) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

noncomputable def Mq : MvPolynomial (Fin 3) ℚ →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ mq ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

theorem Lam_monomial (m : (Fin N ⊕ Fin 3) →₀ ℕ) (a : ℚ) : Lam N (monomial m a) = a * lam N m := by
  simp [Lam, Finsupp.linearCombination_single, ← single_eq_monomial, mul_comm]

theorem Mq_monomial (m : Fin 3 →₀ ℕ) (a : ℚ) : Mq (monomial m a) = a * mq m := by
  simp [Mq, Finsupp.linearCombination_single, ← single_eq_monomial, mul_comm]

theorem lam_mapDomain (a : Fin 3 →₀ ℕ) (b : Fin N →₀ ℕ) :
    lam N (Finsupp.mapDomain Sum.inr a + Finsupp.mapDomain Sum.inl b) =
      if b = e3 N then mq a else 0 := by
  have hl : ∀ i, ((Finsupp.mapDomain Sum.inr a + Finsupp.mapDomain Sum.inl b : (Fin N ⊕ Fin 3) →₀ ℕ)) (Sum.inl i) = b i := by
    intro i
    simp [Finsupp.mapDomain_apply Sum.inl_injective, Finsupp.mapDomain_of_notMem_range]
  have hr : ∀ j, ((Finsupp.mapDomain Sum.inr a + Finsupp.mapDomain Sum.inl b : (Fin N ⊕ Fin 3) →₀ ℕ)) (Sum.inr j) = a j := by
    intro j
    simp [Finsupp.mapDomain_apply Sum.inr_injective, Finsupp.mapDomain_of_notMem_range]
  have hb : (∀ i, b i = 3) ↔ b = e3 N := by
    constructor
    · intro h; ext i; rw [h, e3_apply]
    · rintro rfl i; exact e3_apply N i
  simp only [lam, hl, hr, hb, mq]

theorem Lam_rename (q : MvPolynomial (Fin 3) ℚ) (h : MvPolynomial (Fin N) ℚ) :
    Lam N (rename Sum.inr q * rename Sum.inl h) = Mq q * coeff (e3 N) h := by
  induction q using MvPolynomial.induction_on' with
  | monomial a r =>
    induction h using MvPolynomial.induction_on' with
    | monomial b r' =>
      rw [rename_monomial, rename_monomial, monomial_mul, Lam_monomial, Mq_monomial, coeff_monomial,
        lam_mapDomain]
      split_ifs <;> ring
    | add p q hp hq => rw [map_add, mul_add, map_add, hp, hq, coeff_add, mul_add]
  | add p q hp hq => rw [map_add, add_mul, map_add, hp, hq, map_add, add_mul]

noncomputable def I : Ideal (MvPolynomial (Fin N ⊕ Fin 3) ℚ) :=
  Ideal.span (Set.range fun i : Fin N => X (Sum.inl i) ^ 4)

theorem Lam_mul_X4 (c : MvPolynomial (Fin N ⊕ Fin 3) ℚ) (i : Fin N) :
    Lam N (c * X (Sum.inl i) ^ 4) = 0 := by
  induction c using MvPolynomial.induction_on' with
  | monomial m r =>
    rw [X_pow_eq_monomial, monomial_mul, Lam_monomial, lam, if_neg, mul_zero]
    intro h
    have := h i
    simp at this
  | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]

theorem Lam_I (p : MvPolynomial (Fin N ⊕ Fin 3) ℚ) (hp : p ∈ I N) : Lam N p = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
  simp [map_sum, Lam_mul_X4]

theorem Lam_eq_of (p q : MvPolynomial (Fin N ⊕ Fin 3) ℚ)
    (h : Ideal.Quotient.mk (I N) p = Ideal.Quotient.mk (I N) q) : Lam N p = Lam N q := by
  have := Lam_I N _ (Ideal.Quotient.eq.mp h)
  rwa [map_sub, sub_eq_zero] at this

end Poly

section Quot
variable (N : ℕ)

abbrev RQ := MvPolynomial (Fin N ⊕ Fin 3) ℚ ⧸ I N

noncomputable abbrev piq : MvPolynomial (Fin N ⊕ Fin 3) ℚ →ₐ[ℚ] RQ N := Ideal.Quotient.mkₐ ℚ (I N)

noncomputable abbrev xq (i : Fin N) : RQ N := piq N (X (Sum.inl i))

theorem xq_pow4 (i : Fin N) : xq N i ^ 4 = 0 := by
  rw [xq, ← map_pow, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨i, rfl⟩

theorem xq_nil (i : Fin N) : IsNilpotent (xq N i) := ⟨4, xq_pow4 N i⟩

theorem xq_pow_nil (i : Fin N) (k : ℕ) (hk : 0 < k) : IsNilpotent (xq N i ^ k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ]
  exact nil_mul _ _ (xq_nil N i)

theorem psum_nil (k : ℕ) (hk : 0 < k) : IsNilpotent (∑ i, xq N i ^ k) :=
  isNilpotent_sum fun i _ => xq_pow_nil N i k hk


def Pairs : Finset (Fin N × Fin N) := univ.filter fun p : Fin N × Fin N => p.1 < p.2

theorem graph_side :
    piq N (rename Sum.inl (∏ p ∈ Pairs N, (1 + X p.1 * X p.2))) =
      IsNilpotent.exp (algebraMap ℚ (RQ N) (1/2) * (∑ i, xq N i)^2) *
      IsNilpotent.exp (algebraMap ℚ (RQ N) (-1/2) * (∑ i, xq N i ^ 2)) *
      IsNilpotent.exp (algebraMap ℚ (RQ N) (-1/4) * (∑ i, xq N i ^ 2)^2) *
      IsNilpotent.exp (algebraMap ℚ (RQ N) (1/6) * (∑ i, xq N i ^ 3)^2) := by
  have hy : ∀ p : Fin N × Fin N, (xq N p.1 * xq N p.2)^4 = 0 := by
    intro p; rw [mul_pow, xq_pow4, zero_mul]
  simp only [map_prod, map_add, map_one, map_mul, rename_X]
  rw [prod_congr rfl (fun p _ => (exp_log_one_add _ (hy p)).symm),
    ← exp_sum' _ _ (fun p _ => nil_log _ (hy p))]
  have hs : IsNilpotent (∑ i, xq N i) := isNilpotent_sum fun i _ => xq_nil N i
  rw [← exp_add4 _ _ _ _ (nil_mul _ _ (hs.pow_succ 1)) (nil_mul _ _ (psum_nil N 2 (by norm_num)))
    (nil_mul _ _ ((psum_nil N 2 (by norm_num)).pow_succ 1))
    (nil_mul _ _ ((psum_nil N 3 (by norm_num)).pow_succ 1))]
  congr 1
  have e1 := pair_sum (xq N)
  have e2 := pair_sum (fun i => xq N i ^ 2)
  have e3 := pair_sum (fun i => xq N i ^ 3)
  have h4 : ∑ i, (xq N i ^ 2) ^ 2 = 0 := by
    simp [← pow_mul, xq_pow4]
  have h6 : ∑ i, (xq N i ^ 3) ^ 2 = 0 := by
    simp [← pow_mul, show ∀ i, xq N i ^ (3*2) = 0 from fun i => by
      rw [show 3*2 = 4 + 2 by norm_num, pow_add, xq_pow4, zero_mul]]
  rw [h4] at e2
  rw [h6] at e3
  simp only [mul_pow] at *
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
  unfold Pairs
  linear_combination (-(∑ p ∈ univ.filter (fun p : Fin N × Fin N => p.1 < p.2), xq N p.1 * xq N p.2)
      + algebraMap ℚ (RQ N) (1/2) * (∑ p ∈ univ.filter (fun p : Fin N × Fin N => p.1 < p.2), xq N p.1 ^ 2 * xq N p.2 ^ 2)
      - algebraMap ℚ (RQ N) (1/3) * (∑ p ∈ univ.filter (fun p : Fin N × Fin N => p.1 < p.2), xq N p.1 ^ 3 * xq N p.2 ^ 3))
      * (cst_H (A := RQ N))
    + algebraMap ℚ (RQ N) (1/2) * e1 - algebraMap ℚ (RQ N) (1/2) ^ 2 * e2
    + algebraMap ℚ (RQ N) (1/3) * algebraMap ℚ (RQ N) (1/2) * e3
    - (∑ i, xq N i ^ 2) * (cst_k1 (A := RQ N)) - (∑ i, xq N i ^ 2) ^ 2 * (cst_k2 (A := RQ N))
    - (∑ i, xq N i ^ 3) ^ 2 * (cst_k3 (A := RQ N))


noncomputable def phi : ℕ → MvPolynomial (Fin 3) ℚ
  | 0 => 1
  | 1 => X 0
  | 2 => C (1/2) * X 0 ^ 2 + (X 1 - C (1/2))
  | 3 => C (1/6) * X 0 ^ 3 + X 0 * (X 1 - C (1/2)) + X 2
  | _ => 0

noncomputable def Pv : MvPolynomial (Fin N ⊕ Fin 3) ℚ :=
  ∏ i : Fin N, ∑ k ∈ range 4, rename Sum.inr (phi k) * X (Sum.inl i) ^ k

noncomputable abbrev Zq : RQ N := piq N (X (Sum.inr 0))
noncomputable abbrev Wq : RQ N := piq N (X (Sum.inr 1))
noncomputable abbrev Uq : RQ N := piq N (X (Sum.inr 2))

theorem vertex_side :
    piq N (Pv N) =
      IsNilpotent.exp (Zq N * ∑ i, xq N i) *
      IsNilpotent.exp (Wq N * ∑ i, xq N i ^ 2) *
      IsNilpotent.exp (Uq N * ∑ i, xq N i ^ 3) *
      IsNilpotent.exp (algebraMap ℚ (RQ N) (-1/2) * (∑ i, xq N i ^ 2)) := by
  have hi : ∀ i, piq N (∑ k ∈ range 4, rename Sum.inr (phi k) * X (Sum.inl i) ^ k) =
      IsNilpotent.exp (Zq N * xq N i + (Wq N - algebraMap ℚ (RQ N) (1/2)) * xq N i ^ 2
        + Uq N * xq N i ^ 3) := by
    intro i
    rw [exp_cubic _ _ _ _ (xq_pow4 N i)]
    simp only [sum_range_succ, sum_range_zero, phi, map_add, map_mul, map_pow, map_sub, map_one,
      rename_X, MvPolynomial.algHom_C, AlgHom.commutes, pow_zero, zero_add, mul_one, pow_one]
  have hn : ∀ i ∈ (univ : Finset (Fin N)), IsNilpotent (Zq N * xq N i
      + (Wq N - algebraMap ℚ (RQ N) (1/2)) * xq N i ^ 2 + Uq N * xq N i ^ 3) := by
    intro i _
    exact nil_add _ _ (nil_add _ _ (nil_mul _ _ (xq_nil N i)) (nil_mul _ _ (xq_pow_nil N i 2 (by norm_num))))
      (nil_mul _ _ (xq_pow_nil N i 3 (by norm_num)))
  rw [Pv, map_prod, prod_congr rfl (fun i _ => hi i), ← exp_sum' _ _ hn]
  have hs : IsNilpotent (∑ i, xq N i) := isNilpotent_sum fun i _ => xq_nil N i
  rw [← exp_add4 _ _ _ _ (nil_mul _ _ hs) (nil_mul _ _ (psum_nil N 2 (by norm_num)))
    (nil_mul _ _ (psum_nil N 3 (by norm_num))) (nil_mul _ _ (psum_nil N 2 (by norm_num)))]
  congr 1
  rw [sum_congr rfl (fun i _ => show Zq N * xq N i + (Wq N - algebraMap ℚ (RQ N) (1/2)) * xq N i ^ 2
      + Uq N * xq N i ^ 3 = Zq N * xq N i + Wq N * xq N i ^ 2 + Uq N * xq N i ^ 3
        + algebraMap ℚ (RQ N) (-1/2) * xq N i ^ 2 by
      linear_combination (-(xq N i ^ 2)) * (cst_k1 (A := RQ N)))]
  simp only [sum_add_distrib, ← mul_sum]


noncomputable def s0 : MvPolynomial (Fin N) ℚ := ∑ i, X i
noncomputable def p20 : MvPolynomial (Fin N) ℚ := ∑ i, X i ^ 2
noncomputable def p30 : MvPolynomial (Fin N) ℚ := ∑ i, X i ^ 3

noncomputable def Smu (K : ℕ) (c : ℚ) (t : MvPolynomial (Fin N) ℚ) : MvPolynomial (Fin N) ℚ :=
  ∑ a ∈ range K, (mom c a / a.factorial) • t ^ a

noncomputable def F0 (K : ℕ) : MvPolynomial (Fin N) ℚ :=
  ∑ k ∈ range K, (k.factorial : ℚ)⁻¹ • (C (-1/2) * p20 N) ^ k

noncomputable def Ez (K : ℕ) (j : Fin 3) (t : MvPolynomial (Fin N) ℚ) :
    MvPolynomial (Fin N ⊕ Fin 3) ℚ :=
  ∑ a ∈ range K, (a.factorial : ℚ)⁻¹ • (X (Sum.inr j) * rename Sum.inl t) ^ a

noncomputable def Qg (K : ℕ) : MvPolynomial (Fin N ⊕ Fin 3) ℚ :=
  rename Sum.inl (Smu N K (1/2) (s0 N) * Smu N K (-1/4) (p20 N) * Smu N K (1/6) (p30 N) * F0 N K)

noncomputable def Qv (K : ℕ) : MvPolynomial (Fin N ⊕ Fin 3) ℚ :=
  Ez N K 0 (s0 N) * Ez N K 1 (p20 N) * Ez N K 2 (p30 N) * rename Sum.inl (F0 N K)

theorem piq_s0 : piq N (rename Sum.inl (s0 N)) = ∑ i, xq N i := by
  simp only [s0, map_sum, rename_X, map_pow]
theorem piq_p20 : piq N (rename Sum.inl (p20 N)) = ∑ i, xq N i ^ 2 := by
  simp only [p20, map_sum, rename_X, map_pow]
theorem piq_p30 : piq N (rename Sum.inl (p30 N)) = ∑ i, xq N i ^ 3 := by
  simp only [p30, map_sum, rename_X, map_pow]

theorem exists_K : ∃ K, (∑ i, xq N i) ^ K = 0 ∧ (∑ i, xq N i ^ 2) ^ K = 0 ∧
    (∑ i, xq N i ^ 3) ^ K = 0 := by
  obtain ⟨k1, h1⟩ : IsNilpotent (∑ i, xq N i) := isNilpotent_sum fun i _ => xq_nil N i
  obtain ⟨k2, h2⟩ := psum_nil N 2 (by norm_num)
  obtain ⟨k3, h3⟩ := psum_nil N 3 (by norm_num)
  exact ⟨k1 + k2 + k3, pow_eq_zero_of_le (by omega) h1, pow_eq_zero_of_le (by omega) h2,
    pow_eq_zero_of_le (by omega) h3⟩

theorem piq_Smu (K : ℕ) (c : ℚ) (t : MvPolynomial (Fin N) ℚ) (ht : (piq N (rename Sum.inl t)) ^ K = 0) :
    piq N (rename Sum.inl (Smu N K c t)) =
      IsNilpotent.exp (algebraMap ℚ (RQ N) c * (piq N (rename Sum.inl t)) ^ 2) := by
  rw [← momsum _ K ht c, Smu]
  simp [map_sum, map_smul, map_pow]

theorem piq_F0 (K : ℕ) (ht : (∑ i, xq N i ^ 2) ^ K = 0) :
    piq N (rename Sum.inl (F0 N K)) =
      IsNilpotent.exp (algebraMap ℚ (RQ N) (-1/2) * (∑ i, xq N i ^ 2)) := by
  have h : (algebraMap ℚ (RQ N) (-1/2) * (∑ i, xq N i ^ 2)) ^ K = 0 := by
    rw [mul_pow, ht, mul_zero]
  rw [IsNilpotent.exp_eq_sum h, F0]
  simp only [map_sum, map_smul, map_pow, map_mul, ← piq_p20, MvPolynomial.algHom_C, AlgHom.commutes]

theorem piq_Ez (K : ℕ) (j : Fin 3) (t : MvPolynomial (Fin N) ℚ)
    (ht : (piq N (rename Sum.inl t)) ^ K = 0) :
    piq N (Ez N K j t) = IsNilpotent.exp (piq N (X (Sum.inr j)) * piq N (rename Sum.inl t)) := by
  have h : (piq N (X (Sum.inr j)) * piq N (rename Sum.inl t)) ^ K = 0 := by
    rw [mul_pow, ht, mul_zero]
  rw [IsNilpotent.exp_eq_sum h, Ez]
  simp only [map_sum, map_smul, map_pow, map_mul]


theorem Mq_X (a b c : ℕ) :
    Mq (X 0 ^ a * X 1 ^ b * X 2 ^ c) = mom (1/2) a * mom (-1/4) b * mom (1/6) c := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, monomial_mul,
    Mq_monomial, mq]
  simp [Finsupp.single_apply]

theorem mom_zero (c : ℚ) : mom c 0 = 1 := by simp [mom]

theorem Mq_one : Mq (1 : MvPolynomial (Fin 3) ℚ) = 1 := by
  have := Mq_X 0 0 0
  simp only [pow_zero, mul_one, mom_zero] at this
  exact this

theorem Lam_inl (h : MvPolynomial (Fin N) ℚ) : Lam N (rename Sum.inl h) = coeff (e3 N) h := by
  have := Lam_rename N 1 h
  rwa [map_one, one_mul, Mq_one, one_mul] at this

theorem triple_sum {P : Type*} [CommSemiring P] (s : Finset ℕ) (f g h : ℕ → P) (F : P) :
    (∑ a ∈ s, f a) * (∑ b ∈ s, g b) * (∑ c ∈ s, h c) * F
      = ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, f a * g b * h c * F := by
  rw [sum_mul_sum, sum_mul, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul, sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum, sum_mul]

theorem Qv_expand (K : ℕ) : Qv N K = ∑ a ∈ range K, ∑ b ∈ range K, ∑ c ∈ range K,
    ((a.factorial : ℚ)⁻¹ * (b.factorial : ℚ)⁻¹ * (c.factorial : ℚ)⁻¹) •
      (rename Sum.inr (X 0 ^ a * X 1 ^ b * X 2 ^ c) *
        rename Sum.inl (s0 N ^ a * p20 N ^ b * p30 N ^ c * F0 N K)) := by
  rw [Qv, Ez, Ez, Ez, triple_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [show ((c.factorial : ℚ)⁻¹ * ((b.factorial : ℚ)⁻¹ * (a.factorial : ℚ)⁻¹)) =
    (a.factorial : ℚ)⁻¹ * (b.factorial : ℚ)⁻¹ * (c.factorial : ℚ)⁻¹ by ring]
  exact congrArg _ (by simp only [map_mul, map_pow, rename_X]; ring)

theorem G_expand (K : ℕ) : Smu N K (1/2) (s0 N) * Smu N K (-1/4) (p20 N) * Smu N K (1/6) (p30 N) * F0 N K
    = ∑ a ∈ range K, ∑ b ∈ range K, ∑ c ∈ range K,
    ((mom (1/2) a / a.factorial) * (mom (-1/4) b / b.factorial) * (mom (1/6) c / c.factorial)) •
      (s0 N ^ a * p20 N ^ b * p30 N ^ c * F0 N K) := by
  rw [Smu, Smu, Smu, triple_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm, mul_comm (mom (-1/4) b / _)]

theorem Lam_Qv (K : ℕ) : Lam N (Qv N K) = Lam N (Qg N K) := by
  rw [Qv_expand, Qg, Lam_inl, G_expand]
  simp only [map_sum, map_smul, Lam_rename, Mq_X, coeff_sum, coeff_smul, smul_eq_mul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  ring


theorem Lam_eq_of' (p q : MvPolynomial (Fin N ⊕ Fin 3) ℚ) (h : piq N p = piq N q) :
    Lam N p = Lam N q := by
  apply Lam_eq_of
  simpa only [piq, Ideal.Quotient.mkₐ_eq_mk] using h

theorem Lam_main : Lam N (rename Sum.inl (∏ p ∈ Pairs N, (1 + X p.1 * X p.2))) = Lam N (Pv N) := by
  obtain ⟨K, h1, h2, h3⟩ := exists_K N
  have h1' : (piq N (rename Sum.inl (s0 N))) ^ K = 0 := by rw [piq_s0]; exact h1
  have h2' : (piq N (rename Sum.inl (p20 N))) ^ K = 0 := by rw [piq_p20]; exact h2
  have h3' : (piq N (rename Sum.inl (p30 N))) ^ K = 0 := by rw [piq_p30]; exact h3
  have hg : piq N (rename Sum.inl (∏ p ∈ Pairs N, (1 + X p.1 * X p.2))) = piq N (Qg N K) := by
    rw [graph_side, Qg, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
      piq_Smu N K _ _ h1', piq_Smu N K _ _ h2', piq_Smu N K _ _ h3', piq_F0 N K h2,
      piq_s0, piq_p20, piq_p30]
    ring
  have hv : piq N (Pv N) = piq N (Qv N K) := by
    rw [vertex_side, Qv, map_mul, map_mul, map_mul, piq_Ez N K _ _ h1', piq_Ez N K _ _ h2',
      piq_Ez N K _ _ h3', piq_F0 N K h2, piq_s0, piq_p20, piq_p30]
  rw [Lam_eq_of' N _ _ hg, Lam_eq_of' N _ _ hv, Lam_Qv]


theorem coeff_prod_X (κ : Fin N → ℕ) :
    coeff (e3 N) (∏ i, (X i : MvPolynomial (Fin N) ℚ) ^ κ i) = if κ = (fun _ => 3) then 1 else 0 := by
  have hm : (∏ i, (X i : MvPolynomial (Fin N) ℚ) ^ κ i) =
      monomial (∑ i, Finsupp.single i (κ i)) 1 := by
    rw [monomial_sum_one]
    simp [X_pow_eq_monomial]
  rw [hm, coeff_monomial]
  have : (∑ i, Finsupp.single i (κ i)) = e3 N ↔ κ = fun _ => 3 := by
    constructor
    · intro h
      funext i
      have := congrArg (fun f => f i) h
      simpa [Finsupp.finsetSum_apply, Finsupp.single_apply, e3_apply] using this
    · rintro rfl
      ext i
      simp [Finsupp.finsetSum_apply, Finsupp.single_apply, e3_apply]
  simp only [this]

theorem Lam_Pv : Lam N (Pv N) = Mq (phi 3 ^ N) := by
  have hterm : ∀ κ : Fin N → ℕ, Lam N (∏ i, (rename Sum.inr (phi (κ i)) * X (Sum.inl i) ^ κ i)) =
      if κ = (fun _ => 3) then Mq (phi 3 ^ N) else 0 := by
    intro κ
    rw [prod_mul_distrib,
      show (∏ i, rename Sum.inr (phi (κ i))) = rename Sum.inr (∏ i, phi (κ i)) by rw [map_prod],
      show (∏ i, (X (Sum.inl i) : MvPolynomial (Fin N ⊕ Fin 3) ℚ) ^ κ i) =
        rename Sum.inl (∏ i, X i ^ κ i) by simp [map_prod, rename_X]]
    rw [Lam_rename, coeff_prod_X]
    split_ifs with h
    · subst h
      simp [prod_const]
    · simp
  rw [Pv, prod_univ_sum, map_sum, sum_congr rfl (fun κ _ => hterm κ)]
  simp [Fintype.mem_piFinset]


def fterm (N l j t : ℕ) : ℚ :=
  (N.choose l * (N-l).choose j * (N-l-j).choose t : ℚ) * (-1/2)^l * (1/6)^(N-l-j-t) *
    mom (1/2) (l + j + 3*(N-l-j-t)) * mom (-1/4) j * mom (1/6) t

theorem Mq_term (a b : ℚ) (l j t r n1 n2 n3 : ℕ) :
    Mq ((C a * X 0) ^ l * ((X 0 * X 1) ^ j * ((X 2) ^ t * (C b * X 0 ^ 3) ^ r * (n3 : MvPolynomial (Fin 3) ℚ))
      * (n2 : MvPolynomial (Fin 3) ℚ)) * (n1 : MvPolynomial (Fin 3) ℚ))
      = (n1 * n2 * n3 : ℚ) * a ^ l * b ^ r * mom (1/2) (l + j + 3 * r) * mom (-1/4) j * mom (1/6) t := by
  have : (C a * X 0) ^ l * ((X 0 * X 1) ^ j * ((X 2) ^ t * (C b * X 0 ^ 3) ^ r * (n3 : MvPolynomial (Fin 3) ℚ))
      * (n2 : MvPolynomial (Fin 3) ℚ)) * (n1 : MvPolynomial (Fin 3) ℚ)
      = C ((n1 * n2 * n3 : ℚ) * a ^ l * b ^ r) * (X 0 ^ (l + j + 3 * r) * X 1 ^ j * X 2 ^ t) := by
    simp only [map_mul, map_pow, map_natCast]
    ring
  rw [this, C_mul', map_smul, Mq_X, smul_eq_mul]
  ring

theorem Mq_phi : Mq (phi 3 ^ N) =
    ∑ l ∈ range (N+1), ∑ j ∈ range (N-l+1), ∑ t ∈ range (N-l-j+1), fterm N l j t := by
  have hphi : phi 3 = C (-1/2) * X 0 + (X 0 * X 1 + (X 2 + C (1/6) * X 0 ^ 3)) := by
    have : (C (-1/2) : MvPolynomial (Fin 3) ℚ) = -C (1/2) := by rw [← map_neg]; norm_num
    simp only [phi]
    rw [this]
    ring
  rw [hphi, add_pow, map_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [add_pow, mul_sum, sum_mul, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [add_pow, mul_sum, sum_mul, mul_sum, sum_mul, map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [Mq_term, fterm]

end Quot



section GraphC
variable (N : ℕ)

def degE (E : Finset (Fin N × Fin N)) (v : Fin N) : ℕ :=
  Finset.card (E.filter (fun p => p.1 = v)) + Finset.card (E.filter (fun p => p.2 = v))

theorem coeff_Pg : coeff (e3 N) (∏ p ∈ Pairs N, (1 + X p.1 * X p.2 : MvPolynomial (Fin N) ℚ)) =
    Finset.card ((Pairs N).powerset.filter (fun E => ∀ v, degE N E v = 3)) := by
  rw [prod_one_add, coeff_sum]
  have hE : ∀ E : Finset (Fin N × Fin N), coeff (e3 N) (∏ p ∈ E, (X p.1 * X p.2 : MvPolynomial (Fin N) ℚ))
      = if (∀ v, degE N E v = 3) then 1 else 0 := by
    intro E
    have hm : (∏ p ∈ E, (X p.1 * X p.2 : MvPolynomial (Fin N) ℚ)) =
        monomial (∑ p ∈ E, (Finsupp.single p.1 1 + Finsupp.single p.2 1)) 1 := by
      rw [monomial_sum_one]
      refine prod_congr rfl fun p _ => ?_
      rw [X, X, monomial_mul, mul_one]
    rw [hm, coeff_monomial]
    have hev : ∀ v, (∑ p ∈ E, (Finsupp.single p.1 1 + Finsupp.single p.2 1) : Fin N →₀ ℕ) v = degE N E v := by
      intro v
      simp [Finsupp.finsetSum_apply, Finsupp.single_apply, degE, sum_add_distrib]
    have : (∑ p ∈ E, (Finsupp.single p.1 1 + Finsupp.single p.2 1)) = e3 N ↔ ∀ v, degE N E v = 3 := by
      constructor
      · intro h v
        rw [← hev, h, e3_apply]
      · intro h
        ext v
        rw [hev, h, e3_apply]
    simp only [this]
  rw [sum_congr rfl (fun E _ => hE E), sum_boole]


end GraphC

end OMA.CubicH1

namespace OMA.CubicH1
open Finset

section Graph
variable (N : ℕ)

open Classical in
noncomputable def edgesOf (G : SimpleGraph (Fin N)) : Finset (Fin N × Fin N) :=
  (Pairs N).filter (fun p => G.Adj p.1 p.2)

open Classical in
theorem deg_eq (G : SimpleGraph (Fin N)) (v : Fin N) :
    (G.neighborFinset v).card = degE N (edgesOf N G) v := by
  have h1 : Finset.card ((edgesOf N G).filter (fun p => p.1 = v)) = Finset.card (univ.filter (fun w => G.Adj v w ∧ v < w)) := by
    refine Finset.card_nbij' (fun p => p.2) (fun w => (v, w)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [edgesOf, Pairs, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
      obtain ⟨⟨a1, a2⟩, a3⟩ := hp
      subst a3
      exact ⟨a2, a1⟩
    · intro w hw
      simp only [edgesOf, Pairs, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
      exact ⟨⟨hw.2, hw.1⟩, trivial⟩
    · intro p hp
      simp only [edgesOf, Pairs, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
      exact Prod.ext hp.2.symm rfl
    · intro w _
      rfl
  have h2 : Finset.card ((edgesOf N G).filter (fun p => p.2 = v)) = Finset.card (univ.filter (fun w => G.Adj v w ∧ ¬ v < w)) := by
    refine Finset.card_nbij' (fun p => p.1) (fun w => (w, v)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [edgesOf, Pairs, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
      obtain ⟨⟨a1, a2⟩, a3⟩ := hp
      subst a3
      exact ⟨a2.symm, not_lt.mpr a1.le⟩
    · intro w hw
      simp only [edgesOf, Pairs, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw ⊢
      exact ⟨⟨lt_of_le_of_ne (not_lt.mp hw.2) (G.ne_of_adj hw.1).symm, hw.1.symm⟩, trivial⟩
    · intro p hp
      simp only [edgesOf, Pairs, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
      exact Prod.ext rfl hp.2.symm
    · intro w _
      rfl
  rw [degE, h1, h2, ← filter_filter, ← filter_filter, card_filter_add_card_filter_not,
    SimpleGraph.neighborFinset_eq_filter]


open Classical in
theorem edges_fromRel (E : Finset (Fin N × Fin N)) (hE : E ⊆ Pairs N) :
    edgesOf N (SimpleGraph.fromRel (fun a b => (a, b) ∈ E)) = E := by
  ext p
  simp only [edgesOf, mem_filter, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hp, _, h | h⟩
    · exact h
    · have h1 := hE h
      simp only [Pairs, mem_filter, mem_univ, true_and] at hp h1
      exact absurd hp (lt_asymm h1)
  · intro h
    have hp := hE h
    refine ⟨hp, ?_, Or.inl h⟩
    simp only [Pairs, mem_filter, mem_univ, true_and] at hp
    exact hp.ne

open Classical in
theorem fromRel_edges (G : SimpleGraph (Fin N)) :
    SimpleGraph.fromRel (fun a b => (a, b) ∈ edgesOf N G) = G := by
  ext a b
  simp only [SimpleGraph.fromRel_adj, edgesOf, Pairs, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
    · exact h
    · exact h.symm
  · intro h
    refine ⟨G.ne_of_adj h, ?_⟩
    rcases lt_or_gt_of_ne (G.ne_of_adj h) with h' | h'
    · exact Or.inl ⟨h', h⟩
    · exact Or.inr ⟨h', h.symm⟩

open Classical in
theorem card_graphs :
    Finset.card (univ.filter fun G : SimpleGraph (Fin N) => ∀ v, (G.neighborFinset v).card = 3) =
      Finset.card ((Pairs N).powerset.filter (fun E => ∀ v, degE N E v = 3)) := by
  refine Finset.card_bij' (fun G _ => edgesOf N G)
    (fun E _ => SimpleGraph.fromRel (fun a b => (a, b) ∈ E)) ?_ ?_ ?_ ?_
  · intro G hG
    simp only [mem_filter, mem_univ, true_and, mem_powerset] at hG ⊢
    refine ⟨filter_subset _ _, fun v => ?_⟩
    rw [← deg_eq]
    exact hG v
  · intro E hE
    simp only [mem_filter, mem_univ, true_and, mem_powerset] at hE ⊢
    intro v
    rw [deg_eq, edges_fromRel N E hE.1]
    exact hE.2 v
  · intro G _
    exact fromRel_edges N G
  · intro E hE
    simp only [mem_filter, mem_powerset] at hE
    exact edges_fromRel N E hE.1

end Graph

end OMA.CubicH1

namespace OMA.CubicH1
open Finset Filter
open scoped Topology

-- asymptotics part

theorem mom_step (m : ℕ) : mom (1/2) (2*(m+1)) = (2*m+1 : ℚ) * mom (1/2) (2*m) := by
  have h1 : Even (2*(m+1)) := even_two_mul _
  have h2 : Even (2*m) := even_two_mul _
  simp only [mom, h1, h2, if_true, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  rw [show 2*(m+1) = 2*m+1+1 by ring, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ m]
  push_cast
  field_simp
  ring

theorem mom_prod (m h : ℕ) :
    mom (1/2) (2*(m+h)) = mom (1/2) (2*m) * ∏ i ∈ range h, ((2*(m+h) : ℚ) - 1 - 2*i) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [prod_range_succ', show m + (h+1) = (m+h)+1 by ring, mom_step, ih]
    push_cast
    have : ∏ i ∈ range h, ((2*((m:ℚ)+((h:ℚ)+1))) - 1 - 2*((i:ℚ)+1)) = ∏ i ∈ range h, (2*((m:ℚ)+h) - 1 - 2*i) :=
      prod_congr rfl fun i _ => by ring
    rw [this]
    ring

theorem desc_prod (N k : ℕ) (hk : k ≤ N) :
    (∏ i ∈ range k, ((N : ℚ) - i)) * ((N - k).factorial : ℚ) = (N.factorial : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ]
    have h1 : N - k = (N - (k+1)) + 1 := by omega
    rw [← ih (by omega), h1, Nat.factorial_succ]
    push_cast
    rw [show ((N - (k+1) : ℕ) : ℚ) = (N : ℚ) - k - 1 by rw [Nat.cast_sub (by omega)]; push_cast; ring]
    ring

theorem choose3 (N l j t : ℕ) (h : l + j + t ≤ N) :
    (N.choose l * (N-l).choose j * (N-l-j).choose t : ℚ) * (l.factorial * j.factorial * t.factorial)
      * ((N-l-j-t).factorial : ℚ) = (N.factorial : ℚ) := by
  have e1 := Nat.choose_mul_factorial_mul_factorial (show l ≤ N by omega)
  have e2 := Nat.choose_mul_factorial_mul_factorial (show j ≤ N - l by omega)
  have e3 := Nat.choose_mul_factorial_mul_factorial (show t ≤ N - l - j by omega)
  have : N.factorial = N.choose l * (N-l).choose j * (N-l-j).choose t * (l.factorial * j.factorial * t.factorial) * (N-l-j-t).factorial := by
    rw [← e1, ← e2, ← e3]; ring
  rw [this]; push_cast; ring


theorem mom_half_pos (m : ℕ) : 0 < mom (1/2) (2*m) := by
  have h : Even (2*m) := even_two_mul m
  simp only [mom, h, if_true]
  positivity

theorem P2_pos (n h : ℕ) (hh : h ≤ 3*n) : 0 < ∏ i ∈ range h, ((6*n : ℚ) - 1 - 2*i) := by
  apply prod_pos
  intro i hi
  have : i + 1 ≤ 3*n := by simp at hi; omega
  have : ((i:ℚ) + 1) ≤ 3*n := by exact_mod_cast this
  linarith

theorem closed (n l d e : ℕ) (hk : l + 2*d + 2*e ≤ 2*n) :
    fterm (2*n) l (2*d) (2*e) * 6^(2*n) / mom (1/2) (6*n) =
      (∏ i ∈ range (l+2*d+2*e), (((2*n : ℕ) : ℚ) - i)) * 6^(l+2*d+2*e) /
        (∏ i ∈ range (l+2*d+2*e+e), ((6*n : ℚ) - 1 - 2*i))
      * ((-1/2)^l / l.factorial) * ((-1/4)^d / d.factorial) * ((1/6)^e / e.factorial) := by
  set k := l + 2*d + 2*e with hkdef
  set h := k + e with hhdef
  have hh : h ≤ 3*n := by omega
  have hr : 2*n - l - 2*d - 2*e = 2*n - k := by omega
  have ha : l + 2*d + 3*(2*n - k) = 2*(3*n - h) := by omega
  have hm := mom_prod (3*n - h) h
  rw [show 3*n - h + h = 3*n by omega] at hm
  have hm' : ∏ i ∈ range h, ((2*(((3*n - h : ℕ) : ℚ) + h)) - 1 - 2*i) = ∏ i ∈ range h, ((6*n : ℚ) - 1 - 2*i) := by
    refine prod_congr rfl fun i _ => ?_
    rw [Nat.cast_sub hh]; push_cast; ring
  rw [hm', show 2*(3*n) = 6*n by ring] at hm
  have hC := choose3 (2*n) l (2*d) (2*e) hk
  have hD := desc_prod (2*n) k hk
  rw [hr] at hC
  have hν := mom_even (-1/4) d
  have hρ := mom_even (1/6) e
  have hP2 := P2_pos n h hh
  have h6 : (6:ℚ)^(2*n) = 6^k * 6^(2*n-k) := by rw [← pow_add]; congr 1; omega
  have hf : ∀ m : ℕ, (m.factorial : ℚ) ≠ 0 := fun m => by positivity
  have hX : ((2*n).choose l * (2*n-l).choose (2*d) * (2*n-l-2*d).choose (2*e) : ℚ) =
      (∏ i ∈ range k, (((2*n : ℕ) : ℚ) - i)) / (l.factorial * (2*d).factorial * (2*e).factorial) := by
    rw [eq_div_iff (by positivity)]
    have hr0 : ((2*n-k).factorial : ℚ) ≠ 0 := hf _
    apply mul_right_cancel₀ hr0
    rw [hC, hD]
  have hν' : mom (-1/4) (2*d) = (-1/4)^d / d.factorial * (2*d).factorial := by
    rw [← hν]; field_simp
  have hρ' : mom (1/6) (2*e) = (1/6)^e / e.factorial * (2*e).factorial := by
    rw [← hρ]; field_simp
  have hmom := mom_half_pos (3*n - h)
  unfold fterm
  rw [hr, ha, hm, hX, hν', hρ', h6, one_div_pow]
  field_simp


noncomputable def Qf (n k e : ℕ) : ℝ :=
  (∏ i ∈ range k, ((2*n : ℝ) - i)) * 6^k / ∏ i ∈ range (k+e), ((6*n : ℝ) - 1 - 2*i)

theorem Qf_eq (n k e : ℕ) : Qf n k e =
    (∏ i ∈ range k, (6*((2*n:ℝ) - i) / (6*n - 1 - 2*i))) *
      ∏ i ∈ range e, (1 / ((6*n:ℝ) - 1 - 2*(k+i))) := by
  rw [Qf, prod_range_add, prod_div_distrib, prod_mul_distrib, prod_const, card_range,
    prod_div_distrib, prod_const_one]
  push_cast
  ring

theorem tendsto_lin (c : ℝ) : Tendsto (fun n : ℕ => (6*n:ℝ) - c) atTop atTop := by
  simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-c)
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 6))

theorem factor_tendsto (i : ℕ) :
    Tendsto (fun n : ℕ => 6*((2*n:ℝ) - i) / (6*n - 1 - 2*i)) atTop (𝓝 2) := by
  have h0 : Tendsto (fun n : ℕ => (2 - 2*(i:ℝ)) / ((6*n:ℝ) - (1 + 2*i))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_lin _)
  have h1 := h0.const_add 2
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [(tendsto_lin (1 + 2*(i:ℝ))).eventually_gt_atTop 0] with n hn
  have hn' : (6*n:ℝ) - 1 - 2*i ≠ 0 := by linarith
  have hn'' : (6*n:ℝ) - (1 + 2*i) ≠ 0 := by linarith
  field_simp
  ring

theorem factor2_tendsto (k i : ℕ) :
    Tendsto (fun n : ℕ => 1 / ((6*n:ℝ) - 1 - 2*(k+i))) atTop (𝓝 0) := by
  have := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_lin (1 + 2*((k:ℝ)+i)))
  refine this.congr' (Eventually.of_forall fun n => ?_)
  simp only
  congr 1
  ring

theorem Qf_tendsto (k e : ℕ) :
    Tendsto (fun n => Qf n k e) atTop (𝓝 (if e = 0 then 2^k else 0)) := by
  simp_rw [Qf_eq]
  have hA : Tendsto (fun n : ℕ => ∏ i ∈ range k, (6*((2*n:ℝ) - i) / (6*n - 1 - 2*i)))
      atTop (𝓝 (∏ i ∈ range k, (2:ℝ))) := tendsto_finsetProd _ fun i _ => factor_tendsto i
  have hB : Tendsto (fun n : ℕ => ∏ i ∈ range e, (1 / ((6*n:ℝ) - 1 - 2*(k+i))))
      atTop (𝓝 (∏ i ∈ range e, (0:ℝ))) := tendsto_finsetProd _ fun i _ => factor2_tendsto k i
  have := hA.mul hB
  rw [prod_const, prod_const, card_range, card_range] at this
  convert this using 2
  rcases Nat.eq_zero_or_pos e with he | he
  · simp [he]
  · simp [he.ne', zero_pow he.ne']

theorem Qf_bound (n k e : ℕ) (hn : 1 ≤ n) (hk : k ≤ 2*n) (hke : k + e ≤ 3*n) :
    0 ≤ Qf n k e ∧ Qf n k e ≤ 3^k := by
  rw [Qf_eq]
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hA : ∀ i ∈ range k, 0 ≤ 6*((2*n:ℝ) - i) / (6*n - 1 - 2*i) ∧
      6*((2*n:ℝ) - i) / (6*n - 1 - 2*i) ≤ 3 := by
    intro i hi
    have hi' : i + 1 ≤ 2*n := by simp at hi; omega
    have hir : (i:ℝ) + 1 ≤ 2*n := by exact_mod_cast hi'
    have hD : 0 < (6*n:ℝ) - 1 - 2*i := by linarith
    constructor
    · apply div_nonneg <;> linarith
    · rw [div_le_iff₀ hD]; linarith
  have hB : ∀ i ∈ range e, 0 ≤ 1 / ((6*n:ℝ) - 1 - 2*(k+i)) ∧ 1 / ((6*n:ℝ) - 1 - 2*(k+i)) ≤ 1 := by
    intro i hi
    have hi' : k + i + 1 ≤ 3*n := by simp at hi; omega
    have hir : (k:ℝ) + i + 1 ≤ 3*n := by exact_mod_cast hi'
    have hD : 1 ≤ (6*n:ℝ) - 1 - 2*(k+i) := by linarith
    constructor
    · apply div_nonneg <;> linarith
    · rw [div_le_iff₀ (by linarith)]; linarith
  have hA0 : 0 ≤ ∏ i ∈ range k, (6*((2*n:ℝ) - i) / (6*n - 1 - 2*i)) :=
    prod_nonneg fun i hi => (hA i hi).1
  have hA3 : ∏ i ∈ range k, (6*((2*n:ℝ) - i) / (6*n - 1 - 2*i)) ≤ 3^k := by
    have := prod_le_prod (fun i hi => (hA i hi).1) (fun i hi => (hA i hi).2)
    simpa using this
  have hB0 : 0 ≤ ∏ i ∈ range e, (1 / ((6*n:ℝ) - 1 - 2*(k+i))) :=
    prod_nonneg fun i hi => (hB i hi).1
  have hB1 : ∏ i ∈ range e, (1 / ((6*n:ℝ) - 1 - 2*(k+i))) ≤ 1 :=
    prod_le_one (fun i hi => (hB i hi).1) (fun i hi => (hB i hi).2)
  refine ⟨mul_nonneg hA0 hB0, ?_⟩
  calc _ ≤ (3:ℝ)^k * 1 := mul_le_mul hA3 hB1 hB0 (by positivity)
    _ = 3^k := mul_one _


noncomputable def cc (x : ℕ × ℕ × ℕ) : ℝ :=
  ((-1/2:ℝ)^x.1 / x.1.factorial) * ((-1/4:ℝ)^x.2.1 / x.2.1.factorial) * ((1/6:ℝ)^x.2.2 / x.2.2.factorial)

noncomputable def Fn (n : ℕ) (x : ℕ × ℕ × ℕ) : ℝ :=
  ((fterm (2*n) x.1 (2*x.2.1) (2*x.2.2) : ℚ) : ℝ) * 6^(2*n) / ((mom (1/2) (6*n) : ℚ) : ℝ)

theorem fterm_zero (N l j t : ℕ) (h : N < l + j + t) : fterm N l j t = 0 := by
  unfold fterm
  by_cases h1 : N < l
  · simp [Nat.choose_eq_zero_of_lt h1]
  by_cases h2 : N - l < j
  · simp [Nat.choose_eq_zero_of_lt h2]
  have h3 : N - l - j < t := by omega
  simp [Nat.choose_eq_zero_of_lt h3]

theorem Fn_zero (n : ℕ) (x : ℕ × ℕ × ℕ) (h : 2*n < x.1 + 2*x.2.1 + 2*x.2.2) : Fn n x = 0 := by
  simp [Fn, fterm_zero _ _ _ _ h]

theorem Fn_closed (n : ℕ) (x : ℕ × ℕ × ℕ) (h : x.1 + 2*x.2.1 + 2*x.2.2 ≤ 2*n) :
    Fn n x = Qf n (x.1 + 2*x.2.1 + 2*x.2.2) x.2.2 * cc x := by
  obtain ⟨l, d, e⟩ := x
  have hq := congrArg (fun q : ℚ => (q : ℝ)) (closed n l d e h)
  push_cast at hq
  rw [Fn, Qf, cc]
  rw [hq]
  ring

noncomputable def bnd (x : ℕ × ℕ × ℕ) : ℝ :=
  ((3/2:ℝ)^x.1 / x.1.factorial) * (((9/4:ℝ)^x.2.1 / x.2.1.factorial) * ((3/2:ℝ)^x.2.2 / x.2.2.factorial))

theorem bnd_nonneg (x : ℕ × ℕ × ℕ) : 0 ≤ bnd x := by
  unfold bnd; positivity

theorem cc_abs (x : ℕ × ℕ × ℕ) : 3^(x.1 + 2*x.2.1 + 2*x.2.2) * |cc x| = bnd x := by
  obtain ⟨l, d, e⟩ := x
  have a1 : |(-1/2:ℝ)^l / l.factorial| = (1/2)^l / l.factorial := by
    rw [abs_div, abs_pow, Nat.abs_cast]; norm_num
  have a2 : |(-1/4:ℝ)^d / d.factorial| = (1/4)^d / d.factorial := by
    rw [abs_div, abs_pow, Nat.abs_cast]; norm_num
  have a3 : |(1/6:ℝ)^e / e.factorial| = (1/6)^e / e.factorial := by
    rw [abs_div, abs_pow, Nat.abs_cast]; norm_num
  simp only [cc, bnd]
  rw [abs_mul, abs_mul, a1, a2, a3]
  rw [pow_add, pow_add, pow_mul, pow_mul]
  have e1 : (3:ℝ)^l * (1/2)^l = (3/2)^l := by rw [← mul_pow]; norm_num
  have e2 : ((3:ℝ)^2)^d * (1/4)^d = (9/4)^d := by rw [← mul_pow]; norm_num
  have e3 : ((3:ℝ)^2)^e * (1/6)^e = (3/2)^e := by rw [← mul_pow]; norm_num
  rw [← e1, ← e2, ← e3]
  ring

theorem Fn_bound (n : ℕ) (hn : 1 ≤ n) (x : ℕ × ℕ × ℕ) : ‖Fn n x‖ ≤ bnd x := by
  by_cases h : x.1 + 2*x.2.1 + 2*x.2.2 ≤ 2*n
  · rw [Fn_closed n x h, Real.norm_eq_abs, abs_mul]
    obtain ⟨h0, h3⟩ := Qf_bound n (x.1 + 2*x.2.1 + 2*x.2.2) x.2.2 hn h (by omega)
    rw [abs_of_nonneg h0, ← cc_abs]
    exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
  · rw [Fn_zero n x (by omega), norm_zero]
    exact bnd_nonneg x

noncomputable def Gl (x : ℕ × ℕ × ℕ) : ℝ :=
  if x.2.2 = 0 then ((-1:ℝ)^x.1 / x.1.factorial) * ((-1:ℝ)^x.2.1 / x.2.1.factorial) else 0

theorem Fn_tendsto (x : ℕ × ℕ × ℕ) : Tendsto (fun n => Fn n x) atTop (𝓝 (Gl x)) := by
  have h1 := (Qf_tendsto (x.1 + 2*x.2.1 + 2*x.2.2) x.2.2).mul_const (cc x)
  have hG : (if x.2.2 = 0 then (2:ℝ)^(x.1 + 2*x.2.1 + 2*x.2.2) else 0) * cc x = Gl x := by
    obtain ⟨l, d, e⟩ := x
    simp only [Gl, cc]
    split_ifs with he
    · subst he
      have e1 : (2:ℝ)^l * (-1/2)^l = (-1)^l := by rw [← mul_pow]; norm_num
      have e2 : ((2:ℝ)^2)^d * (-1/4)^d = (-1)^d := by rw [← mul_pow]; norm_num
      rw [mul_zero, add_zero, pow_add, pow_mul, ← e1, ← e2]
      simp
      ring
    · simp
  rw [hG] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (x.1 + 2*x.2.1 + 2*x.2.2)] with n hn
  rw [Fn_closed n x (by omega)]

theorem summable_bnd : Summable bnd := by
  have ha := Real.summable_pow_div_factorial (3/2)
  have hb := Real.summable_pow_div_factorial (9/4)
  have hbc := Summable.mul_of_nonneg hb ha (fun _ => by positivity) (fun _ => by positivity)
  have := Summable.mul_of_nonneg ha hbc (fun _ => by positivity) (fun _ => by positivity)
  exact this

theorem tsum_Gl : ∑' x, Gl x = Real.exp (-2) := by
  have hA : HasSum (fun l : ℕ => (-1:ℝ)^l / l.factorial) (Real.exp (-1)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (-1 : ℝ)
  have hAn : Summable (fun l : ℕ => ‖(-1:ℝ)^l / l.factorial‖) := by
    refine (Real.summable_pow_div_factorial 1).congr fun l => ?_
    simp [norm_div]
  have hC : HasSum (fun e : ℕ => if e = 0 then (1:ℝ) else 0) 1 := hasSum_ite_eq 0 1
  have hCn : Summable (fun e : ℕ => ‖if e = 0 then (1:ℝ) else 0‖) := by
    refine (hasSum_ite_eq 0 (1:ℝ)).summable.congr fun e => ?_
    split_ifs <;> simp
  have hBCn : Summable (fun y : ℕ × ℕ => ‖(-1:ℝ)^y.1 / y.1.factorial * (if y.2 = 0 then (1:ℝ) else 0)‖) := by
    have := summable_mul_of_summable_norm (f := fun l : ℕ => ‖(-1:ℝ)^l / l.factorial‖)
      (g := fun e : ℕ => ‖if e = 0 then (1:ℝ) else 0‖) (by simpa using hAn) (by simpa using hCn)
    exact this.congr fun y => (norm_mul _ _).symm
  have h1 := tsum_mul_tsum_of_summable_norm hAn hBCn
  have h2 := tsum_mul_tsum_of_summable_norm hAn hCn
  rw [hA.tsum_eq, hC.tsum_eq, mul_one] at h2
  rw [hA.tsum_eq, ← h2] at h1
  have hG : ∀ x : ℕ × ℕ × ℕ, Gl x = (-1:ℝ)^x.1 / x.1.factorial *
      ((-1:ℝ)^x.2.1 / x.2.1.factorial * (if x.2.2 = 0 then (1:ℝ) else 0)) := by
    intro x; simp only [Gl]; split_ifs <;> ring
  rw [tsum_congr hG, ← h1, ← Real.exp_add]
  norm_num

theorem tsum_Fn_tendsto : Tendsto (fun n => ∑' x, Fn n x) atTop (𝓝 (Real.exp (-2))) := by
  rw [← tsum_Gl]
  refine tendsto_tsum_of_dominated_convergence summable_bnd Fn_tendsto ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact Fn_bound n hn

theorem sum_range_two_mul' {M : Type*} [AddCommMonoid M] (f : ℕ → M) (K : ℕ) :
    ∑ a ∈ range (2*K), f a = ∑ k ∈ range K, (f (2*k) + f (2*k+1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2*(K+1) = 2*K+1+1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    abel

theorem fterm_odd_j (N l d t : ℕ) : fterm N l (2*d+1) t = 0 := by
  simp [fterm, mom_odd]

theorem fterm_odd_t (N l j e : ℕ) : fterm N l j (2*e+1) = 0 := by
  simp [fterm, mom_odd]

theorem tri_box (N : ℕ) :
    ∑ l ∈ range (N+1), ∑ j ∈ range (N-l+1), ∑ t ∈ range (N-l-j+1), fterm N l j t =
      ∑ l ∈ range (N+1), ∑ d ∈ range (N+1), ∑ e ∈ range (N+1), fterm N l (2*d) (2*e) := by
  refine sum_congr rfl fun l hl => ?_
  have hl' : l ≤ N := by simp at hl; omega
  have step1 : ∑ j ∈ range (N-l+1), ∑ t ∈ range (N-l-j+1), fterm N l j t =
      ∑ j ∈ range (2*(N+1)), ∑ t ∈ range (2*(N+1)), fterm N l j t := by
    rw [← sum_subset (range_subset_range.mpr (show N - l + 1 ≤ 2*(N+1) by omega))]
    · refine sum_congr rfl fun j hj => ?_
      have hj' : j ≤ N - l := by simp at hj; omega
      refine sum_subset (range_subset_range.mpr (by omega)) fun t _ ht => ?_
      simp at ht
      exact fterm_zero _ _ _ _ (by omega)
    · intro j _ hj
      simp at hj
      exact sum_eq_zero fun t _ => fterm_zero _ _ _ _ (by omega)
  rw [step1, sum_range_two_mul']
  refine sum_congr rfl fun d _ => ?_
  rw [sum_range_two_mul', sum_range_two_mul']
  simp [fterm_odd_j, fterm_odd_t]

theorem tsum_Fn (n : ℕ) : ∑' x, Fn n x =
    ((∑ l ∈ range (2*n+1), ∑ j ∈ range (2*n-l+1), ∑ t ∈ range (2*n-l-j+1), fterm (2*n) l j t : ℚ) : ℝ)
      * 6^(2*n) / ((mom (1/2) (6*n) : ℚ) : ℝ) := by
  rw [tri_box]
  rw [tsum_eq_sum (s := range (2*n+1) ×ˢ (range (2*n+1) ×ˢ range (2*n+1)))]
  · rw [sum_product, Rat.cast_sum, sum_mul, sum_div]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_product, Rat.cast_sum, sum_mul, sum_div]
    refine sum_congr rfl fun d _ => ?_
    rw [Rat.cast_sum, sum_mul, sum_div]
    rfl
  · intro x hx
    apply Fn_zero
    simp only [mem_product, mem_range, not_and_or, not_lt] at hx
    omega

end OMA.CubicH1

namespace OMA.CubicH1
open Finset Filter
open scoped Topology

theorem mom_six (n : ℕ) : ((mom (1/2) (6*n) : ℚ) : ℝ) =
    (1/2 : ℝ)^(3*n) * ((6*n).factorial : ℝ) / ((3*n).factorial : ℝ) := by
  have he : Even (6*n) := ⟨3*n, by ring⟩
  have hd : 6*n/2 = 3*n := by omega
  simp only [mom, he, if_true, hd]
  push_cast
  ring

open Classical in
theorem count_eq (n : ℕ) :
    ((Finset.card (univ.filter fun G : SimpleGraph (Fin (2*n)) =>
      ∀ v, (G.neighborFinset v).card = 3) : ℕ) : ℚ) =
    ∑ l ∈ range (2*n+1), ∑ j ∈ range (2*n-l+1), ∑ t ∈ range (2*n-l-j+1), fterm (2*n) l j t := by
  rw [card_graphs, ← coeff_Pg, ← Lam_inl, Lam_main, Lam_Pv, Mq_phi]

end OMA.CubicH1

theorem OMA.solution : OMA.R_oeis_a004109_R1.H1 := by
  unfold OMA.R_oeis_a004109_R1.H1
  intro g
  have key : ∀ n : ℕ, (g n : ℝ) / ((6*n).factorial / ((3*n).factorial * (2 : ℝ)^(3*n) * 6^(2*n)))
      = ∑' x, OMA.CubicH1.Fn n x := by
    intro n
    have hc := OMA.CubicH1.count_eq n
    rw [OMA.CubicH1.tsum_Fn, OMA.CubicH1.mom_six, ← hc, one_div_pow]
    have h3 : (0:ℝ) < (3*n).factorial := by positivity
    have h6 : (0:ℝ) < (6*n).factorial := by positivity
    simp only [g]
    push_cast
    field_simp
  simp_rw [key]
  exact OMA.CubicH1.tsum_Fn_tendsto
