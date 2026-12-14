import OMAStatements.S_mo_383589

open scoped Polynomial

open Polynomial in
private theorem bounded_bezout {f g : ℂ[X]} (hf : 0 < f.natDegree)
    (hc : IsCoprime f g) {n : ℕ} (hn : f.natDegree + g.natDegree ≤ n)
    (w : ℂ[X]) (hw : w.natDegree ≤ n) :
    ∃ a b : ℂ[X], w = f * a + g * b ∧
      a.natDegree + f.natDegree ≤ n ∧ b.natDegree + g.natDegree ≤ n := by
  obtain ⟨u, v, huv⟩ := hc
  let t := w * v
  let b := t % f
  let a := w * u + g * (t / f)
  have hmod : b + f * (t / f) = t := by
    exact EuclideanDomain.mod_add_div t f
  have hab : w = f * a + g * b := by
    calc
      w = w * (u * f + v * g) := by rw [huv, mul_one]
      _ = f * a + g * b := by
        dsimp [a]
        linear_combination -g * hmod
  have hb : b.natDegree < f.natDegree := Polynomial.natDegree_mod_lt _ hf.ne'
  have hb' : b.natDegree + g.natDegree ≤ n := by omega
  refine ⟨a, b, hab, ?_, hb'⟩
  by_cases ha : a = 0
  · simp [ha]
    omega
  have hf' : f ≠ 0 := by rintro rfl; simp at hf
  have hdeg : (f * a).natDegree ≤ n := by
    rw [show f * a = w - g * b by linear_combination -hab]
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le hw (Polynomial.natDegree_mul_le.trans (by omega)))
  rw [Polynomial.natDegree_mul hf' ha] at hdeg
  omega

private theorem affine_lower (h : ℕ → ℕ) (D K : ℕ) (b : ℤ)
    (he : ∃ N : ℕ, ∀ n ≥ N, (h n : ℤ) = (D : ℤ) * (n : ℤ) + b)
    (hc : ∀ n ≥ K, (h (n + 2) : ℤ) + h n ≤ 2 * (h (n + 1) : ℤ)) :
    -(D : ℤ) * K ≤ b := by
  obtain ⟨N, hN⟩ := he
  have hslope (n : ℕ) (hn : K ≤ n) : (h n : ℤ) + D ≤ h (n + 1) := by
    by_contra! hbad
    have hincr (i : ℕ) : (h (n + i + 1) : ℤ) - h (n + i) < D := by
      induction i with
      | zero => simpa using (show (h (n + 1) : ℤ) - h n < D by omega)
      | succ i ih =>
        have hh := hc (n + i) (by omega)
        rw [show n + (i + 1) + 1 = n + i + 2 by omega,
          show n + (i + 1) = n + i + 1 by omega]
        omega
    have hlarge := hincr N
    rw [hN (n + N + 1) (by omega), hN (n + N) (by omega)] at hlarge
    push_cast at hlarge
    linarith
  have hgrowth (i : ℕ) : (D : ℤ) * i ≤ h (K + i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hh := hslope (K + i) (by omega)
      rw [show K + (i + 1) = K + i + 1 by omega]
      push_cast
      linarith
  have hh := hgrowth N
  rw [hN (K + N) (by omega)] at hh
  push_cast at hh
  linarith

/-- Modulo the first multiplication image, the second multiplication map kills
the first image from the preceding filtered piece. Rank-nullity gives concavity. -/
private theorem filtration_step {M : Type*} [AddCommGroup M] [Module ℂ M]
    (A B C : Submodule ℂ M) [Module.Finite ℂ A] [Module.Finite ℂ B] [Module.Finite ℂ C]
    (s t : M →ₗ[ℂ] M) (hs : Function.Injective s) (hst : ∀ x, t (s x) = s (t x))
    (hAB : A.map s ≤ B) (htAB : A.map t ≤ B) (hBC : B.map s ⊔ B.map t = C) :
    Module.finrank ℂ C + Module.finrank ℂ A ≤ 2 * Module.finrank ℂ B := by
  let S := B.map s
  let q := S.mkQ
  let f : B →ₗ[ℂ] M ⧸ S := q.comp (t.comp B.subtype)
  let g : C →ₗ[ℂ] M ⧸ S := q.comp C.subtype
  have hSC : S ≤ C := hBC ▸ le_sup_left
  have hTC : B.map t ≤ C := hBC ▸ le_sup_right
  have hrange : LinearMap.range f = LinearMap.range g := by
    ext z
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨⟨t v, hTC ⟨v, v.property, rfl⟩⟩, rfl⟩
    · rintro ⟨v, rfl⟩
      have hv : (v : M) ∈ B.map s ⊔ B.map t := hBC.symm ▸ v.property
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hv
      obtain ⟨u, hu, rfl⟩ := hb
      refine ⟨⟨u, hu⟩, ?_⟩
      change q (t u) = q (v : M)
      have ha0 : q a = 0 := (Submodule.Quotient.mk_eq_zero S).mpr ha
      rw [← hab, map_add, ha0, zero_add]
  have hker : LinearMap.ker g = S.comap C.subtype := by
    ext v
    change q (v : M) = 0 ↔ (v : M) ∈ S
    exact Submodule.Quotient.mk_eq_zero S
  have hker' : (A.map s).comap B.subtype ≤ LinearMap.ker f := by
    intro v hv
    obtain ⟨u, hu, he⟩ := hv
    rw [LinearMap.mem_ker]
    change q (t (v : M)) = 0
    apply (Submodule.Quotient.mk_eq_zero S).mpr
    change s u = (v : M) at he
    rw [← he, hst]
    exact ⟨t u, htAB ⟨u, hu, rfl⟩, rfl⟩
  have hg := g.finrank_range_add_finrank_ker
  have hf := f.finrank_range_add_finrank_ker
  have hgker : Module.finrank ℂ (LinearMap.ker g) = Module.finrank ℂ B := by
    rw [hker, (Submodule.comapSubtypeEquivOfLe hSC).finrank_eq]
    change Module.finrank ℂ (B.map s) = Module.finrank ℂ B
    rw [← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj (hs.comp Subtype.val_injective)
  have hfker := Submodule.finrank_mono hker'
  rw [(Submodule.comapSubtypeEquivOfLe hAB).finrank_eq] at hfker
  have hA : Module.finrank ℂ (A.map s) = Module.finrank ℂ A := by
    rw [← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj (hs.comp Subtype.val_injective)
  rw [hA] at hfker
  rw [hrange] at hf
  rw [hgker] at hg
  omega

open OMA.S_mo_383589 MvPolynomial

private noncomputable def boundedQuotient (I : Ideal SpacePolynomial) (n : ℕ) :
    Submodule ℂ (SpacePolynomial ⧸ I) :=
  (restrictTotalDegree (Fin 3) ℂ n).map (Ideal.Quotient.mkₐ ℂ I).toLinearMap

private instance (I : Ideal SpacePolynomial) (n : ℕ) :
    Module.Finite ℂ (boundedQuotient I n) := by
  unfold boundedQuotient
  infer_instance

private theorem boundedQuotient_mul (I : Ideal SpacePolynomial)
    (L : SpacePolynomial) (hL : L.totalDegree ≤ 1) (n : ℕ) :
    (boundedQuotient I n).map (LinearMap.mul ℂ _ (Ideal.Quotient.mk I L)) ≤
      boundedQuotient I (n + 1) := by
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  have hp' := (mem_restrictTotalDegree _ _ _).mp hp
  refine ⟨L * p, (mem_restrictTotalDegree _ _ _).mpr ?_, ?_⟩
  · exact (totalDegree_mul _ _).trans (by omega)
  · exact map_mul (Ideal.Quotient.mk I) L p

private theorem hilbert_intercept_of_division {V : Set AffinePoint}
    {D K : ℕ} {b : ℤ}
    (hV : ∃ N : ℕ, ∀ n ≥ N, (hilbertFunction V n : ℤ) = (D : ℤ) * (n : ℤ) + b)
    (L T : SpacePolynomial) (hL : L.totalDegree ≤ 1) (hT : T.totalDegree ≤ 1)
    (hreg : ∀ p, L * p ∈ vanishingIdeal ℂ V → p ∈ vanishingIdeal ℂ V)
    (hdiv : ∀ n ≥ K, ∀ P : SpacePolynomial, P.totalDegree ≤ n + 2 →
      ∃ a b r : SpacePolynomial, a.totalDegree ≤ n + 1 ∧ b.totalDegree ≤ n + 1 ∧
        r ∈ vanishingIdeal ℂ V ∧ P = L * a + T * b + r) :
    -(D : ℤ) * K ≤ b := by
  apply affine_lower (hilbertFunction V) D K b hV
  intro n hn
  let I := vanishingIdeal ℂ V
  let s := LinearMap.mul ℂ (SpacePolynomial ⧸ I) (Ideal.Quotient.mk I L)
  let t := LinearMap.mul ℂ (SpacePolynomial ⧸ I) (Ideal.Quotient.mk I T)
  have hs : Function.Injective s := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    rintro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Submodule.mem_bot]
    change s (Ideal.Quotient.mk I p) = 0 at hx
    change Ideal.Quotient.mk I L * Ideal.Quotient.mk I p = 0 at hx
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hreg p hx)
  have hst (x : SpacePolynomial ⧸ I) : t (s x) = s (t x) := by
    change Ideal.Quotient.mk I T * (Ideal.Quotient.mk I L * x) =
      Ideal.Quotient.mk I L * (Ideal.Quotient.mk I T * x)
    ring
  have hBC : (boundedQuotient I (n + 1)).map s ⊔ (boundedQuotient I (n + 1)).map t =
      boundedQuotient I (n + 2) := by
    refine le_antisymm (sup_le (boundedQuotient_mul I L hL (n + 1))
      (boundedQuotient_mul I T hT (n + 1))) ?_
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨a, b', r, ha, hb', hr, hP'⟩ :=
      hdiv n hn P ((mem_restrictTotalDegree _ _ _).mp hP)
    refine Submodule.mem_sup.mpr ⟨s (Ideal.Quotient.mk I a),
      ⟨_, ⟨a, (mem_restrictTotalDegree _ _ _).mpr ha, rfl⟩, rfl⟩,
      t (Ideal.Quotient.mk I b'),
      ⟨_, ⟨b', (mem_restrictTotalDegree _ _ _).mpr hb', rfl⟩, rfl⟩, ?_⟩
    change Ideal.Quotient.mk I L * Ideal.Quotient.mk I a +
      Ideal.Quotient.mk I T * Ideal.Quotient.mk I b' = Ideal.Quotient.mk I P
    rw [hP', map_add, map_add, map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hr, add_zero]
  have h := filtration_step (boundedQuotient I n) (boundedQuotient I (n + 1))
    (boundedQuotient I (n + 2)) s t hs hst (boundedQuotient_mul I L hL n)
    (boundedQuotient_mul I T hT n) hBC
  change hilbertFunction V (n + 2) + hilbertFunction V n ≤ 2 * hilbertFunction V (n + 1) at h
  exact_mod_cast h

private theorem subst_degree {ι κ : Type*} (v : ι → MvPolynomial κ ℂ)
    (hv : ∀ i, (v i).totalDegree ≤ 1) (p : MvPolynomial ι ℂ) :
    (aeval v p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [MvPolynomial.aeval_monomial]
  have hprod : (∏ i ∈ d.support, v i ^ d i).totalDegree ≤ d.sum (fun _ e => e) := by
    apply (totalDegree_finsetProd _ _).trans
    exact Finset.sum_le_sum fun i _ =>
      (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hv i))
  exact (totalDegree_mul _ _).trans (by
    simpa [MvPolynomial.algebraMap_eq, Finsupp.prod] using hprod.trans (le_totalDegree hd))

private theorem eval_difference_dvd {ι : Type*} (v : ι → MvPolynomial ι ℂ)
    (i : ι) (hv : ∀ j ≠ i, v j = X j) (p : MvPolynomial ι ℂ) :
    X i - v i ∣ p - aeval v p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, show p + q - (aeval v p + aeval v q) =
      (p - aeval v p) + (q - aeval v q) by ring]
    exact dvd_add hp hq
  | mul_X p j hp =>
    rw [map_mul, aeval_X, show p * X j - aeval v p * v j =
      (p - aeval v p) * X j + aeval v p * (X j - v j) by ring]
    have hd : X i - v i ∣ X j - v j := by
      by_cases h : j = i
      · subst j
        exact dvd_rfl
      · rw [hv j h, sub_self]
        exact dvd_zero _
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hd _)

private theorem bounded_difference {ι : Type*} (v : ι → MvPolynomial ι ℂ)
    (i : ι) (hv : ∀ j ≠ i, v j = X j) (hd : ∀ j, (v j).totalDegree ≤ 1)
    (hl : (X i - v i).totalDegree = 1) {n : ℕ} (p : MvPolynomial ι ℂ)
    (hp : p.totalDegree ≤ n + 1) :
    ∃ q, q.totalDegree ≤ n ∧ p - aeval v p = (X i - v i) * q := by
  obtain ⟨q, hq⟩ := eval_difference_dvd v i hv p
  refine ⟨q, ?_, hq⟩
  by_cases h : q = 0
  · simp [h]
  have hL : X i - v i ≠ 0 := by
    intro h0
    rw [h0, totalDegree_zero] at hl
    omega
  have hh := (totalDegree_add p (-aeval v p)).trans
    (max_le hp (by simpa using (subst_degree v hd p).trans hp))
  rw [← sub_eq_add_neg, hq, totalDegree_mul_of_isDomain hL h, hl] at hh
  omega

private theorem polynomial_product_degree {ι : Type*} (s : Finset ι)
    (f : ι → ℂ[X]) (k : ι → ℕ) (hk : ∀ i ∈ s, (f i).natDegree ≤ k i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, k i ∧
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, k i) = ∏ i ∈ s, (f i).coeff (k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    obtain ⟨h₁, h₂⟩ := ih (fun i hi => hk i (Finset.mem_insert_of_mem hi))
    have h₃ := hk a (Finset.mem_insert_self a s)
    exact ⟨Polynomial.natDegree_mul_le_of_le h₃ h₁,
      (Polynomial.coeff_mul_add_eq_of_natDegree_le h₃ h₁).trans (by rw [h₂])⟩

private theorem line_monomial {ι : Type*} (u v : ι → ℂ) (d : ι →₀ ℕ) (a : ℂ) :
    let f := aeval (fun i => Polynomial.C (u i) + Polynomial.C (v i) * Polynomial.X)
      (monomial d a)
    f.natDegree ≤ d.degree ∧ f.coeff d.degree = eval v (monomial d a) := by
  let w := fun i => Polynomial.C (u i) + Polynomial.C (v i) * Polynomial.X
  have hw (i : ι) : (w i).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      (Polynomial.natDegree_mul_le.trans (by simp)))
  have hc (i : ι) : (w i).coeff 1 = v i := by
    simp [w, Polynomial.coeff_add, Polynomial.coeff_C]
  change (aeval w (monomial d a)).natDegree ≤ d.degree ∧ _
  rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_apply]
  obtain ⟨h₁, h₂⟩ := polynomial_product_degree d.support (fun i => w i ^ d i) d
    (fun i _ => by simpa using Polynomial.natDegree_pow_le_of_le (d i) (hw i))
  simp only [Finsupp.prod]
  refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans h₁, ?_⟩
  rw [Polynomial.coeff_C_mul, show d.degree = ∑ i ∈ d.support, d i from rfl, h₂,
    eval_monomial]
  simp only [Algebra.algebraMap_self_apply, Finsupp.prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by
    simpa [hc] using (Polynomial.coeff_pow_of_natDegree_le (m := d i) (hw i))

private theorem line_eval_degree {ι : Type*} (u v : ι → ℂ) (p : MvPolynomial ι ℂ) :
    (aeval (fun i => Polynomial.C (u i) + Polynomial.C (v i) * Polynomial.X) p).natDegree
      ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd =>
    (line_monomial u v d _).1.trans (le_totalDegree hd)

private theorem line_eval_top {ι : Type*} (u v : ι → ℂ) (p : MvPolynomial ι ℂ) :
    (aeval (fun i => Polynomial.C (u i) + Polynomial.C (v i) * Polynomial.X) p).coeff
      p.totalDegree = eval v (homogeneousComponent p.totalDegree p) := by
  classical
  let w := fun i => Polynomial.C (u i) + Polynomial.C (v i) * Polynomial.X
  have hp := congrArg (fun P => (aeval w P).coeff p.totalDegree) p.as_sum
  change (aeval w p).coeff p.totalDegree = _
  rw [hp, map_sum, Polynomial.finsetSum_coeff, homogeneousComponent_apply, map_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h := line_monomial u v d (coeff d p)
  by_cases he : d.degree = p.totalDegree
  · simpa only [he, if_pos] using h.2
  · rw [if_neg he]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (h.1.trans_lt
      (lt_of_le_of_ne (le_totalDegree hd) he))

private theorem univariate_subst_degree {ι : Type*} (z : MvPolynomial ι ℂ)
    (hz : z.totalDegree ≤ 1) (r : ℂ[X]) :
    (Polynomial.aeval z r).totalDegree ≤ r.natDegree := by
  classical
  conv_lhs => rw [← r.sum_monomial_eq, Polynomial.sum, map_sum]
  refine totalDegree_finsetSum_le fun k hk => ?_
  rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  simpa using (totalDegree_pow z k).trans
    ((by simpa using Nat.mul_le_mul_left k hz : k * z.totalDegree ≤ k).trans
      (Polynomial.le_natDegree_of_mem_supp k hk))

private noncomputable def restrictLine (u v : AffinePoint) : SpacePolynomial →ₐ[ℂ] ℂ[X] :=
  aeval (fun i => Polynomial.C (u i) + Polynomial.C (v i) * Polynomial.X)

private noncomputable def lineParameter (u v : AffinePoint) : SpacePolynomial :=
  C ((v 2)⁻¹) * (X 2 - C (u 2))

private noncomputable def replaceCoordinate (u v : AffinePoint) (i : Fin 3) : SpacePolynomial :=
  C (u i) + C (v i) * lineParameter u v

private noncomputable def lineEquation (u v : AffinePoint) (i : Fin 3) : SpacePolynomial :=
  X i - replaceCoordinate u v i

private theorem parameter_degree (u v : AffinePoint) :
    (lineParameter u v).totalDegree ≤ 1 := by
  unfold lineParameter
  exact (totalDegree_mul _ _).trans (by simpa using totalDegree_sub_C_le (X 2) (u 2))

private theorem replacement_degree (u v : AffinePoint) (i : Fin 3) :
    (replaceCoordinate u v i).totalDegree ≤ 1 := by
  unfold replaceCoordinate
  exact (totalDegree_add _ _).trans (max_le (by simp)
    ((totalDegree_mul _ _).trans (by simpa using parameter_degree u v)))

private theorem restrict_parameter (u v : AffinePoint) (hv : v 2 ≠ 0) :
    restrictLine u v (lineParameter u v) = Polynomial.X := by
  simp only [restrictLine, lineParameter, map_mul, map_sub, aeval_X, aeval_C,
    Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply, add_sub_cancel_left]
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hv, map_one, one_mul]

private theorem replace_last (u v : AffinePoint) (hv : v 2 ≠ 0) :
    replaceCoordinate u v 2 = X 2 := by
  unfold replaceCoordinate lineParameter
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hv, map_one, one_mul]
  ring

private theorem line_equation_degree (u v : AffinePoint) (i : Fin 3) (hi : i ≠ 2) :
    (lineEquation u v i).totalDegree = 1 := by
  have hl : (lineEquation u v i).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (by simp) (replacement_degree u v i))
  refine le_antisymm hl (Nat.one_le_iff_ne_zero.mpr ?_)
  intro h0
  let c := (lineEquation u v i).coeff 0
  have hc : lineEquation u v i = C c := totalDegree_eq_zero_iff_eq_C.mp h0
  have happ (a : ℂ) : eval (fun j => if j = i then a else 0) (lineEquation u v i) = c := by
    rw [hc, eval_C]
  have ha := happ 0
  have hb := happ 1
  simp [lineEquation, replaceCoordinate, lineParameter, Ne.symm hi] at ha hb
  have h : (1 : ℂ) = 0 := by linear_combination hb - ha
  exact one_ne_zero h

private theorem eliminate_line {u v : AffinePoint} (hv : v 2 ≠ 0)
    {n : ℕ} (p : SpacePolynomial) (hp : p.totalDegree ≤ n + 1)
    (hzero : restrictLine u v p = 0) :
    ∃ a b : SpacePolynomial, a.totalDegree ≤ n ∧ b.totalDegree ≤ n ∧
      p = lineEquation u v 0 * a + lineEquation u v 1 * b := by
  let w (i j : Fin 3) := if j = i then replaceCoordinate u v i else X j
  have hdeg (i j : Fin 3) : (w i j).totalDegree ≤ 1 := by
    by_cases he : j = i
    · simp [w, he, replacement_degree]
    · simp [w, he]
  have heq (i : Fin 3) : X i - w i i = lineEquation u v i := by simp [w, lineEquation]
  have hdeg' (i : Fin 3) (hi : i ≠ 2) : (X i - w i i).totalDegree = 1 := by
    rw [heq, line_equation_degree u v i hi]
  obtain ⟨a, ha, ha'⟩ := bounded_difference (w 0) 0 (by simp +contextual [w])
    (hdeg 0) (hdeg' 0 (by decide)) p hp
  obtain ⟨b, hb, hb'⟩ := bounded_difference (w 1) 1 (by simp +contextual [w])
    (hdeg 1) (hdeg' 1 (by decide)) (aeval (w 0) p) ((subst_degree _ (hdeg 0) _).trans hp)
  have hcomp : (aeval (w 1)).comp (aeval (w 0)) =
      (Polynomial.aeval (lineParameter u v)).comp (restrictLine u v) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [w, replaceCoordinate, lineParameter, restrictLine, Polynomial.aeval_C,
        MvPolynomial.algebraMap_eq]
    · simp [w, replaceCoordinate, lineParameter, restrictLine, Polynomial.aeval_C,
        MvPolynomial.algebraMap_eq]
    · simpa [w, restrictLine, replaceCoordinate, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
        using (replace_last u v hv).symm
  have hfinal : aeval (w 1) (aeval (w 0) p) = 0 := by
    change ((aeval (w 1)).comp (aeval (w 0))) p = 0
    rw [hcomp, AlgHom.comp_apply, hzero, map_zero]
  rw [heq] at ha' hb'
  refine ⟨a, b, ha, hb, ?_⟩
  linear_combination ha' + hb' + hfinal

private theorem plane_dimension (k : ℕ) :
    (k + 1) ^ 2 ≤ Module.finrank ℂ (restrictTotalDegree (Fin 2) ℂ (2 * k)) := by
  classical
  let exponent (ij : Fin (k + 1) × Fin (k + 1)) : Fin 2 →₀ ℕ :=
    Finsupp.single 0 ij.1.val + Finsupp.single 1 ij.2.val
  have hinj : Function.Injective exponent := by
    intro ij ab h
    apply Prod.ext
    · apply Fin.ext
      simpa [exponent, Finsupp.single_apply, show (0 : Fin 2) ≠ 1 by decide,
        show (1 : Fin 2) ≠ 0 by decide] using congrArg (fun e : Fin 2 →₀ ℕ => e 0) h
    · apply Fin.ext
      simpa [exponent, Finsupp.single_apply, show (0 : Fin 2) ≠ 1 by decide,
        show (1 : Fin 2) ≠ 0 by decide] using congrArg (fun e : Fin 2 →₀ ℕ => e 1) h
  let fam (ij : Fin (k + 1) × Fin (k + 1)) : restrictTotalDegree (Fin 2) ℂ (2 * k) :=
    ⟨monomial (exponent ij) (1 : ℂ), (mem_restrictTotalDegree _ _ _).mpr (by
      rw [totalDegree_monomial _ one_ne_zero]
      dsimp only [exponent]
      rw [Finsupp.sum_add_index']
      · simp only [Finsupp.sum_single_index]
        have hi := ij.1.isLt
        have hj := ij.2.isLt
        omega
      · simp
      · simp)⟩
  have hl : LinearIndependent ℂ fam := by
    have hh := (basisMonomials (Fin 2) ℂ).linearIndependent.comp exponent hinj
    exact LinearIndependent.of_comp (restrictTotalDegree (Fin 2) ℂ (2 * k)).subtype hh
  simpa [Fintype.card_prod, pow_two] using hl.fintype_card_le_finrank

set_option maxHeartbeats 800000 in
/-- Bivariate polynomials grow quadratically in dimension. Their images after
projection to a curve lie in a filtration of linear growth. -/
private theorem projection_relation {V : Set AffinePoint} {D : ℕ} {b : ℤ}
    (hV : ∃ N : ℕ, ∀ n ≥ N, (hilbertFunction V n : ℤ) = (D : ℤ) * (n : ℤ) + b)
    (w : Fin 2 → SpacePolynomial) (hw : ∀ i, (w i).totalDegree ≤ 1) :
    ∃ R : MvPolynomial (Fin 2) ℂ, R ≠ 0 ∧ aeval w R ∈ vanishingIdeal ℂ V := by
  obtain ⟨N, hN⟩ := hV
  let k := N + 2 * D + b.natAbs + 1
  let I := vanishingIdeal ℂ V
  let W := restrictTotalDegree (Fin 2) ℂ (2 * k)
  let f₀ : W →ₗ[ℂ] SpacePolynomial ⧸ I :=
    ((Ideal.Quotient.mkₐ ℂ I).comp (MvPolynomial.aeval w)).toLinearMap.comp W.subtype
  have hf₀ (r : W) : f₀ r ∈ boundedQuotient I (2 * k) := by
    have hr : (r : MvPolynomial (Fin 2) ℂ).totalDegree ≤ 2 * k :=
      (mem_restrictTotalDegree _ _ _).mp r.property
    let P : SpacePolynomial := MvPolynomial.aeval w (r : MvPolynomial (Fin 2) ℂ)
    have hP : P.totalDegree ≤ 2 * k :=
      (subst_degree w hw (r : MvPolynomial (Fin 2) ℂ)).trans hr
    have hm : P ∈ restrictTotalDegree (Fin 3) ℂ (2 * k) :=
      (mem_restrictTotalDegree (Fin 3) (2 * k) P).mpr hP
    change f₀ r ∈ (restrictTotalDegree (Fin 3) ℂ (2 * k)).map
      (Ideal.Quotient.mkₐ ℂ I).toLinearMap
    exact Submodule.mem_map.mpr ⟨P, hm, rfl⟩
  let f : W →ₗ[ℂ] boundedQuotient I (2 * k) := f₀.codRestrict _ hf₀
  have hdim : (hilbertFunction V (2 * k) : ℤ) < (k + 1 : ℤ)^2 := by
    rw [hN (2 * k) (by dsimp [k]; omega)]
    push_cast
    have hk : (k : ℤ) = (N : ℤ) + 2 * (D : ℤ) + (b.natAbs : ℤ) + 1 := by
      dsimp [k]
    have hD : 2 * (D : ℤ) ≤ (k : ℤ) := by omega
    have hb : b < (k : ℤ) := by
      have habs : b ≤ (b.natAbs : ℤ) := Int.le_natAbs
      omega
    have hmul := mul_nonneg (show 0 ≤ (k : ℤ) by positivity)
      (show 0 ≤ (k : ℤ) - 2 * D by omega)
    nlinarith
  by_contra! h
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro r hr
    rw [LinearMap.mem_ker] at hr
    have hm := congrArg Subtype.val hr
    change Ideal.Quotient.mk I (aeval w (r : MvPolynomial (Fin 2) ℂ)) = 0 at hm
    have hv := Ideal.Quotient.eq_zero_iff_mem.mp hm
    rw [Submodule.mem_bot]
    apply Subtype.ext
    by_contra! hn
    exact h _ hn hv
  have hf' := LinearMap.finrank_le_finrank_of_injective hf
  change Module.finrank ℂ (restrictTotalDegree (Fin 2) ℂ (2 * k)) ≤
    hilbertFunction V (2 * k) at hf'
  have hlow : ((k + 1 : ℕ) ^ 2 : ℤ) ≤ hilbertFunction V (2 * k) :=
    Int.ofNat_le.mpr ((plane_dimension k).trans hf')
  push_cast at hlow
  omega

private theorem nonzero_eval_exists {ι : Type*} {p : MvPolynomial ι ℂ} (hp : p ≠ 0) :
    ∃ x : ι → ℂ, eval x p ≠ 0 := by
  by_contra! h
  exact hp (MvPolynomial.funext (by simpa using h))

private theorem top_part_ne_zero {p : SpacePolynomial} (hp : p ≠ 0) :
    homogeneousComponent p.totalDegree p ≠ 0 := by
  classical
  obtain ⟨d, hd, hdeg⟩ := Finset.exists_mem_eq_sup p.support
    (support_nonempty.mpr hp) (fun d => d.degree)
  intro h
  have hz := congrArg (coeff d) h
  have he : d.degree = p.totalDegree := hdeg.symm
  rw [coeff_homogeneousComponent, if_pos he, coeff_zero] at hz
  exact (mem_support_iff.mp hd) hz

private theorem eval_restrict_line (u v : AffinePoint) (t : ℂ) (P : SpacePolynomial) :
    Polynomial.aeval t (restrictLine u v P) = aeval (fun i => u i + v i * t) P := by
  have h : (Polynomial.aeval t).comp (restrictLine u v) =
      aeval (fun i => u i + v i * t) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [restrictLine]
  exact DFunLike.congr_fun h P

private theorem hilbert_intercept_union {U V : Set AffinePoint}
    (hU : (vanishingIdeal ℂ U).IsPrime) (hV : (vanishingIdeal ℂ V).IsPrime)
    {F G : SpacePolynomial} (hF : 0 < F.totalDegree) (hG : 0 < G.totalDegree)
    (hZ : U ∪ V = {x | eval x F = 0 ∧ eval x G = 0})
    {D : ℕ} {b : ℤ}
    (hD : ∃ N : ℕ, ∀ n ≥ N, (hilbertFunction (U ∪ V) n : ℤ) = (D : ℤ) * (n : ℤ) + b) :
    -(D : ℤ) * (F.totalDegree + G.totalDegree : ℕ) ≤ b := by
  classical
  have hF₀ : F ≠ 0 := by rintro rfl; simp at hF
  have hG₀ : G ≠ 0 := by rintro rfl; simp at hG
  obtain ⟨v, hv'⟩ := nonzero_eval_exists
    (mul_ne_zero (mul_ne_zero (top_part_ne_zero hF₀) (top_part_ne_zero hG₀))
      (X_ne_zero (2 : Fin 3)))
  simp only [map_mul, eval_X, mul_ne_zero_iff] at hv'
  obtain ⟨⟨hvF, hvG⟩, hv⟩ := hv'
  obtain ⟨x, hx⟩ : U.Nonempty := Set.nonempty_iff_ne_empty.mpr (fun he =>
    hU.ne_top (he ▸ vanishingIdeal_empty))
  obtain ⟨y, hy⟩ : V.Nonempty := Set.nonempty_iff_ne_empty.mpr (fun he =>
    hV.ne_top (he ▸ vanishingIdeal_empty))
  let W (i : Fin 2) : SpacePolynomial :=
    X (Fin.castSucc i) - C (v (Fin.castSucc i) / v 2) * X 2
  let proj (p : AffinePoint) (i : Fin 2) := aeval p (W i)
  have hW (i : Fin 2) : (W i).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (by simp)
      ((totalDegree_mul _ _).trans (by simp)))
  obtain ⟨R, hR, hRZ⟩ := projection_relation hD W hW
  let R₀ : MvPolynomial (Fin 2) ℂ := X 0 - C (proj x 0)
  let R₁ : MvPolynomial (Fin 2) ℂ := X 0 - C (proj y 0)
  have hlin (c : ℂ) : (X 0 - C c : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
    intro h
    have h' := congrArg (coeff (Finsupp.single 0 1)) h
    have hn : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
      intro hz
      have := congrArg (fun d : Fin 2 →₀ ℕ => d 0) hz
      simp at this
    simp [X, coeff_C, coeff_monomial, hn] at h'
  obtain ⟨a, ha'⟩ := nonzero_eval_exists (mul_ne_zero (mul_ne_zero hR (hlin _)) (hlin _))
    (p := R * R₀ * R₁)
  simp only [map_mul, R₀, R₁, map_sub, eval_X, eval_C, mul_ne_zero_iff] at ha'
  obtain ⟨⟨haR, hax⟩, hay⟩ := ha'
  let u : AffinePoint := ![a 0, a 1, 0]
  have hu₂ : u 2 = 0 := rfl
  have hu (i : Fin 2) : u i.castSucc = a i := by fin_cases i <;> rfl
  have hproj (t : ℂ) : proj (fun i => u i + v i * t) = a := by
    funext i
    simp only [proj, W, map_sub, map_mul, aeval_X, aeval_C, Algebra.algebraMap_self_apply, hu₂,
      hu, zero_add]
    field_simp
    ring
  have hmiss (t : ℂ) : (fun i => u i + v i * t) ∉ U ∪ V := by
    intro ht
    have hzero := (mem_vanishingIdeal_iff.mp hRZ) _ ht
    have hhom : (aeval (fun i => u i + v i * t)).comp (aeval W) =
        aeval (proj (fun i => u i + v i * t)) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [proj]
    have hzero' : eval a R = 0 := by
      change (aeval a) R = 0
      rw [← hproj t, ← hhom]
      exact hzero
    exact haR hzero'
  have hfdeg : (restrictLine u v F).natDegree = F.totalDegree := by
    apply Polynomial.eq_natDegree_of_le_mem_support (line_eval_degree u v F)
    apply Polynomial.mem_support_iff.mpr
    simpa only [restrictLine, line_eval_top] using hvF
  have hgdeg : (restrictLine u v G).natDegree = G.totalDegree := by
    apply Polynomial.eq_natDegree_of_le_mem_support (line_eval_degree u v G)
    apply Polynomial.mem_support_iff.mpr
    simpa only [restrictLine, line_eval_top] using hvG
  have hc : IsCoprime (restrictLine u v F) (restrictLine u v G) := by
    rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) ℂ]
    intro t
    by_contra! h
    apply hmiss t
    rw [hZ]
    exact ⟨(eval_restrict_line u v t F) ▸ h.1, (eval_restrict_line u v t G) ▸ h.2⟩
  let L := lineEquation u v 0
  let T := lineEquation u v 1
  have hl (p : AffinePoint) : aeval p L = proj p 0 - a 0 := by
    simp [L, proj, W, lineEquation, replaceCoordinate, lineParameter, hu₂,
      u, div_eq_mul_inv]
    ring
  have hlU : L ∉ vanishingIdeal ℂ U := by
    intro h
    have h' : aeval x L = 0 := (mem_vanishingIdeal_iff.mp h) x hx
    rw [hl] at h'
    exact hax (sub_eq_zero.mpr (sub_eq_zero.mp h').symm)
  have hlV : L ∉ vanishingIdeal ℂ V := by
    intro h
    have h' : aeval y L = 0 := (mem_vanishingIdeal_iff.mp h) y hy
    rw [hl] at h'
    exact hay (sub_eq_zero.mpr (sub_eq_zero.mp h').symm)
  have hreg (p : SpacePolynomial) (h : L * p ∈ vanishingIdeal ℂ (U ∪ V)) :
      p ∈ vanishingIdeal ℂ (U ∪ V) := by
    have hpu := (hU.mem_or_mem (vanishingIdeal_anti_mono Set.subset_union_left h)).resolve_left hlU
    have hpv := (hV.mem_or_mem (vanishingIdeal_anti_mono Set.subset_union_right h)).resolve_left hlV
    exact mem_vanishingIdeal_iff.mpr (fun p hp =>
      hp.elim (fun hu => mem_vanishingIdeal_iff.mp hpu p hu)
        (fun hv => mem_vanishingIdeal_iff.mp hpv p hv))
  have hFV : F ∈ vanishingIdeal ℂ (U ∪ V) := by
    rw [mem_vanishingIdeal_iff]
    intro p hp
    rw [hZ] at hp
    exact hp.1
  have hGV : G ∈ vanishingIdeal ℂ (U ∪ V) := by
    rw [mem_vanishingIdeal_iff]
    intro p hp
    rw [hZ] at hp
    exact hp.2
  refine hilbert_intercept_of_division hD L T
    ((line_equation_degree u v 0 (by decide)).le)
    ((line_equation_degree u v 1 (by decide)).le) hreg ?_
  intro n hn P hP
  obtain ⟨a', b', hab, hda, hdb⟩ := bounded_bezout (hfdeg.symm ▸ hF) hc
    (n := n + 2) (by rw [hfdeg, hgdeg]; omega) (restrictLine u v P)
    ((line_eval_degree u v P).trans hP)
  let lift : ℂ[X] →ₐ[ℂ] SpacePolynomial := Polynomial.aeval (lineParameter u v)
  let Q := F * lift a' + G * lift b'
  have hQ : Q.totalDegree ≤ n + 2 := by
    rw [hfdeg] at hda
    rw [hgdeg] at hdb
    exact (totalDegree_add _ _).trans (max_le
      ((totalDegree_mul _ _).trans (by
        have h := univariate_subst_degree _ (parameter_degree u v) a'
        dsimp only [lift]
        omega))
      ((totalDegree_mul _ _).trans (by
        have h := univariate_subst_degree _ (parameter_degree u v) b'
        dsimp only [lift]
        omega)))
  have hLift (p : ℂ[X]) : restrictLine u v (lift p) = p := by
    rw [show restrictLine u v (lift p) = Polynomial.aeval
      (restrictLine u v (lineParameter u v)) p from (Polynomial.aeval_algHom_apply _ _ _).symm,
      restrict_parameter u v hv, Polynomial.aeval_X_left_apply]
  have hZero : restrictLine u v (P - Q) = 0 := by
    simp only [Q, map_sub, map_add, map_mul, hLift]
    exact sub_eq_zero.mpr hab
  obtain ⟨A, B, hA, hB, hAB⟩ := eliminate_line hv (n := n + 1) (P - Q)
    ((totalDegree_sub _ _).trans (max_le hP hQ)) hZero
  refine ⟨A, B, Q, hA, hB, ?_, ?_⟩
  · exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hFV) (Ideal.mul_mem_right _ _ hGV)
  · exact sub_eq_iff_eq_add.mp hAB

private noncomputable def evalOnVariety {V : Set AffinePoint} (x : V) :
    (SpacePolynomial ⧸ vanishingIdeal ℂ V) →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ _ (aeval (x : AffinePoint)) fun _ h =>
    mem_vanishingIdeal_iff.mp h x x.property

private theorem evalOnVariety_separates {V : Set AffinePoint}
    (z : SpacePolynomial ⧸ vanishingIdeal ℂ V) (hz : ∀ x : V, evalOnVariety x z = 0) :
    z = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_vanishingIdeal_iff.mpr
    (fun x hx => hz ⟨x, hx⟩))

private theorem boundedQuotient_mono (I : Ideal SpacePolynomial) {n m : ℕ} (h : n ≤ m) :
    boundedQuotient I n ≤ boundedQuotient I m := by
  apply Submodule.map_mono
  intro p hp
  exact (mem_restrictTotalDegree _ _ _).mpr ((mem_restrictTotalDegree _ _ _).mp hp |>.trans h)

/-- Choose independent point evaluations that leave a one-dimensional kernel.
Multiplication by a nonzero element of that kernel embeds the original filtered
piece into the kernel of the same evaluations in twice the degree. -/
private theorem hilbert_double {V : Set AffinePoint} (hV : (vanishingIdeal ℂ V).IsPrime)
    (n : ℕ) (hn : 0 < hilbertFunction V n) :
    2 * hilbertFunction V n ≤ hilbertFunction V (n + n) + 1 := by
  classical
  let I := vanishingIdeal ℂ V
  let : I.IsPrime := hV
  let A := boundedQuotient I n
  let B := boundedQuotient I (n + n)
  let eA (x : V) : Module.Dual ℂ A := (evalOnVariety x).toLinearMap.comp A.subtype
  let eB (x : V) : Module.Dual ℂ B := (evalOnVariety x).toLinearMap.comp B.subtype
  have hfull : Submodule.span ℂ (Set.range eA) = ⊤ := by
    let E := Submodule.span ℂ (Set.range eA)
    have hbot : E.dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      rw [Submodule.mem_bot]
      apply Subtype.ext
      apply evalOnVariety_separates
      intro x
      exact (Submodule.mem_dualCoannihilator z).mp hz (eA x) (Submodule.subset_span ⟨x, rfl⟩)
    have hdim := Subspace.finrank_add_finrank_dualCoannihilator_eq E
    rw [hbot, finrank_bot, add_zero] at hdim
    apply Submodule.eq_top_of_finrank_eq
    rw [Subspace.dual_finrank_eq]
    exact hdim
  have hex := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range eA)
  rw [hfull, finrank_top, Subspace.dual_finrank_eq] at hex
  obtain ⟨f, hf, _, hfi⟩ := hex
  let r := Module.finrank ℂ A
  let ix : Fin (r - 1) ↪ Fin r := Fin.castLEEmb (Nat.sub_le _ _)
  choose pts hpts using hf
  let EA := Submodule.span ℂ (Set.range fun i : Fin (r - 1) => eA (pts (ix i)))
  let EB := Submodule.span ℂ (Set.range fun i : Fin (r - 1) => eB (pts (ix i)))
  have hliA : LinearIndependent ℂ (fun i : Fin (r - 1) => eA (pts (ix i))) := by
    simpa only [Function.comp_def, hpts] using hfi.comp ix ix.injective
  have hliB : LinearIndependent ℂ (fun i : Fin (r - 1) => eB (pts (ix i))) := by
    let incl := Submodule.inclusion (boundedQuotient_mono I (Nat.le_add_right n n))
    exact LinearIndependent.of_comp incl.dualMap hliA
  have hEA : Module.finrank ℂ EA = r - 1 := by
    simpa [EA] using (finrank_span_eq_card hliA)
  have hEB : Module.finrank ℂ EB = r - 1 := by
    simpa [EB] using (finrank_span_eq_card hliB)
  have hdimA := Subspace.finrank_add_finrank_dualCoannihilator_eq EA
  have hdimB := Subspace.finrank_add_finrank_dualCoannihilator_eq EB
  change 0 < r at hn
  change Module.finrank ℂ EA + Module.finrank ℂ EA.dualCoannihilator = r at hdimA
  have hpos : 0 < Module.finrank ℂ EA.dualCoannihilator := by omega
  obtain ⟨z, hz⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ) (M := EA.dualCoannihilator)).mp hpos
  have hz₀ : ((z : A) : SpacePolynomial ⧸ I) ≠ 0 := by
    exact fun h => hz (Subtype.ext (Subtype.ext h))
  let fmul : A →ₗ[ℂ] B :=
    ((LinearMap.mul ℂ _ ((z : A) : SpacePolynomial ⧸ I)).comp A.subtype).codRestrict B
      (fun p => by
        obtain ⟨P, hP, hp⟩ := p.property
        obtain ⟨Z, hZ, hz'⟩ := (z : A).property
        refine ⟨Z * P, (mem_restrictTotalDegree _ _ _).mpr ?_, ?_⟩
        · exact (totalDegree_mul _ _).trans (add_le_add
            ((mem_restrictTotalDegree _ _ _).mp hZ) ((mem_restrictTotalDegree _ _ _).mp hP))
        · change Ideal.Quotient.mk I (Z * P) = ((z : A) : SpacePolynomial ⧸ I) * p
          rw [map_mul]
          exact congrArg₂ (· * ·) hz' hp)
  have hfmem (p : A) : fmul p ∈ EB.dualCoannihilator := by
    change fmul p ∈ (EB.dualCoannihilator : Set B)
    rw [show EB = Submodule.span ℂ (Set.range (fun i : Fin (r - 1) => eB (pts (ix i)))) by rfl,
      Submodule.coe_dualCoannihilator_span]
    rintro _ ⟨i, rfl⟩
    change evalOnVariety (pts (ix i)) (((z : A) : SpacePolynomial ⧸ I) * p) = 0
    have hz' := (Submodule.mem_dualCoannihilator (z : A)).mp z.property
      (eA (pts (ix i))) (Submodule.subset_span ⟨i, rfl⟩)
    change evalOnVariety (pts (ix i)) ((z : A) : SpacePolynomial ⧸ I) = 0 at hz'
    rw [map_mul, hz', zero_mul]
  have hinj : Function.Injective (fmul.codRestrict EB.dualCoannihilator hfmem) := by
    intro p q hpq
    apply Subtype.ext
    exact mul_left_cancel₀ hz₀ (congrArg (fun e : EB.dualCoannihilator => ((e : B) :
      SpacePolynomial ⧸ I)) hpq)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  change r ≤ Module.finrank ℂ EB.dualCoannihilator at hle
  change 2 * r ≤ Module.finrank ℂ B + 1
  omega

private theorem hilbert_intercept_prime {V : Set AffinePoint} {D : ℕ} {b : ℤ}
    (hV : (vanishingIdeal ℂ V).IsPrime)
    (hD : ∃ N : ℕ, ∀ n ≥ N, (hilbertFunction V n : ℤ) = (D : ℤ) * (n : ℤ) + b) :
    b ≤ 1 := by
  obtain ⟨N, hN⟩ := hD
  by_cases h : 0 < hilbertFunction V N
  · have h' := hilbert_double hV N h
    have hi : 2 * (hilbertFunction V N : ℤ) ≤ (hilbertFunction V (N + N) : ℤ) + 1 := by
      exact_mod_cast h'
    rw [hN N le_rfl, hN (N + N) (by omega)] at hi
    push_cast at hi
    linarith
  · have h' : hilbertFunction V N = 0 := by omega
    have hi := hN N le_rfl
    rw [h', Nat.cast_zero] at hi
    have hnonneg : 0 ≤ (D : ℤ) * (N : ℤ) := by positivity
    omega
/-- Rank-nullity applied to bounded polynomial spaces compares the union,
the two components, and any subset of their intersection. -/
private theorem hilbert_union_points (U V S : Set AffinePoint) (hS : S ⊆ U ∩ V) (n : ℕ) :
    hilbertFunction (U ∪ V) n + hilbertFunction S n ≤
      hilbertFunction U n + hilbertFunction V n := by
  let W := restrictTotalDegree (Fin 3) ℂ n
  let f (T : Set AffinePoint) := (Ideal.Quotient.mkₐ ℂ (vanishingIdeal ℂ T)).toLinearMap.comp W.subtype
  let K (T : Set AffinePoint) := LinearMap.ker (f T)
  have hK (T : Set AffinePoint) (p : W) :
      p ∈ K T ↔ (p : SpacePolynomial) ∈ vanishingIdeal ℂ T := by
    change Ideal.Quotient.mk (vanishingIdeal ℂ T) (p : SpacePolynomial) = 0 ↔ _
    exact Ideal.Quotient.eq_zero_iff_mem
  have hinf : K (U ∪ V) = K U ⊓ K V := by
    ext p
    change p ∈ K (U ∪ V) ↔ p ∈ K U ∧ p ∈ K V
    simp only [hK, mem_vanishingIdeal_iff]
    exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩,
      fun h x hx => hx.elim (h.1 x) (h.2 x)⟩
  have hsup : K U ⊔ K V ≤ K S := by
    refine sup_le (fun p hp => (hK S p).mpr ?_) (fun p hp => (hK S p).mpr ?_)
    · exact vanishingIdeal_anti_mono (hS.trans Set.inter_subset_left) ((hK U p).mp hp)
    · exact vanishingIdeal_anti_mono (hS.trans Set.inter_subset_right) ((hK V p).mp hp)
  have hd (T : Set AffinePoint) :
      hilbertFunction T n + Module.finrank ℂ (K T) = Module.finrank ℂ W := by
    unfold hilbertFunction
    rw [← LinearMap.range_domRestrict]
    exact (f T).finrank_range_add_finrank_ker
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (K U) (K V)
  rw [← hinf] at hh
  have hle := Submodule.finrank_mono hsup
  have := hd (U ∪ V)
  have := hd S
  have := hd U
  have := hd V
  omega

private theorem interpolate_point (S : Finset AffinePoint) (p : S) :
    ∃ P : SpacePolynomial, ∀ q : S, eval (q : AffinePoint) P = if q = p then 1 else 0 := by
  classical
  have hex (q : AffinePoint) (hq : q ≠ (p : AffinePoint)) :
      ∃ j : Fin 3, (p : AffinePoint) j ≠ q j := by
    by_contra! h
    exact hq (funext (fun j => (h j).symm))
  let j (q : AffinePoint) :=
    if hq : q ≠ (p : AffinePoint) then Classical.choose (hex q hq) else 0
  let A (q : AffinePoint) : SpacePolynomial :=
    C (((p : AffinePoint) (j q) - q (j q))⁻¹) * (X (j q) - C (q (j q)))
  refine ⟨∏ q ∈ S.erase (p : AffinePoint), A q, ?_⟩
  intro q
  rw [map_prod]
  split_ifs with hq
  · subst q
    apply Finset.prod_eq_one
    intro r hr
    have hr' := (Finset.mem_erase.mp hr).1
    have hne := Classical.choose_spec (hex r hr')
    simp only [A, map_mul, eval_C, map_sub, eval_X, j, dif_pos hr']
    exact inv_mul_cancel₀ (sub_ne_zero.mpr hne)
  · have hq' : (q : AffinePoint) ≠ (p : AffinePoint) := fun h => hq (Subtype.ext h)
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hq', q.property⟩)
    simp [A]

private theorem hilbert_finite_points (S : Finset AffinePoint) :
    ∃ N : ℕ, ∀ n ≥ N, S.card ≤ hilbertFunction (S : Set AffinePoint) n := by
  classical
  choose P hP using interpolate_point S
  refine ⟨S.attach.sup (fun p => (P p).totalDegree), ?_⟩
  intro n hn
  let A := boundedQuotient (vanishingIdeal ℂ (S : Set AffinePoint)) n
  let e : A →ₗ[ℂ] (S → ℂ) := LinearMap.pi fun x : S =>
    (evalOnVariety (V := (S : Set AffinePoint)) x).toLinearMap.comp A.subtype
  let v (p : S) : A := ⟨Ideal.Quotient.mk _ (P p), ⟨P p, (mem_restrictTotalDegree _ _ _).mpr
    ((Finset.le_sup (f := fun p => (P p).totalDegree) (Finset.mem_attach S p)).trans hn), rfl⟩⟩
  have hv (p : S) : e (v p) = Pi.basisFun ℂ (↑S) p := by
    funext q
    rw [Pi.basisFun_apply, Pi.single_apply]
    change eval (q : AffinePoint) (P p) = _
    rw [hP p q]
  have hli : LinearIndependent ℂ v := by
    apply LinearIndependent.of_comp e
    rw [show (e ∘ v) = ⇑(Pi.basisFun ℂ (↑S)) from funext hv]
    exact (Pi.basisFun ℂ (↑S)).linearIndependent
  change S.card ≤ Module.finrank ℂ A
  simpa only [Fintype.card_coe] using hli.fintype_card_le_finrank

private theorem intersection_bound {U V : Set AffinePoint} {d : ℕ}
    (hU : IsAffineCurve U d) (hV : IsAffineCurve V d) (hUV : HasCurveDegree (U ∪ V) (2 * d))
    (S : Finset AffinePoint) (hS : (S : Set AffinePoint) ⊆ U ∩ V)
    {F G : SpacePolynomial} (hF : 0 < F.totalDegree) (hG : 0 < G.totalDegree)
    (hZ : U ∪ V = {x | eval x F = 0 ∧ eval x G = 0}) :
    (S.card : ℤ) ≤ 2 + (2 * d : ℕ) * (F.totalDegree + G.totalDegree : ℕ) := by
  obtain ⟨_, hU, _, bU, NU, hNU⟩ := hU
  obtain ⟨_, hV, _, bV, NV, hNV⟩ := hV
  obtain ⟨_, bUV, NUV, hNUV⟩ := hUV
  obtain ⟨NS, hNS⟩ := hilbert_finite_points S
  let n := NU + NV + NUV + NS
  have hu := hNU n (by dsimp [n]; omega)
  have hv := hNV n (by dsimp [n]; omega)
  have huv := hNUV n (by dsimp [n]; omega)
  have hfinite := hNS n (by dsimp [n]; omega)
  have hsum := hilbert_union_points U V _ hS n
  have hi : (hilbertFunction (U ∪ V) n : ℤ) + (S.card : ℤ) ≤
      (hilbertFunction U n : ℤ) + (hilbertFunction V n : ℤ) := by
    exact_mod_cast (show hilbertFunction (U ∪ V) n + S.card ≤
      hilbertFunction U n + hilbertFunction V n by omega)
  rw [hu, hv, huv] at hi
  have hbU := hilbert_intercept_prime hU ⟨NU, hNU⟩
  have hbV := hilbert_intercept_prime hV ⟨NV, hNV⟩
  have hbUV := hilbert_intercept_union hU hV hF hG hZ ⟨NUV, hNUV⟩
  push_cast at hi hbUV ⊢
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383589.main) := by
  rintro ⟨c, C, hc, _, h⟩
  obtain ⟨M, hM⟩ := exists_nat_gt ((8 * C + 2) / (4 * c))
  obtain ⟨m, hm, hm₀, U, V, _, hU, hV, hUV, ⟨S, hS, hcard⟩,
    F, G, hF, hG, hFbound, hGbound, hZ⟩ := h M
  have hupper := intersection_bound hU hV hUV S hS hF hG hZ
  have hupper' : (S.card : ℝ) ≤
      2 + (2 * (2 * (m : ℝ)^2)) * ((F.totalDegree : ℝ) + (G.totalDegree : ℝ)) := by
    exact_mod_cast hupper
  have hlower : 4 * c * (m : ℝ)^4 ≤ (S.card : ℝ) := by
    push_cast at hcard
    nlinarith [hcard]
  have hdeg : (F.totalDegree : ℝ) + (G.totalDegree : ℝ) ≤ 2 * (C * (m : ℝ)) := by
    linarith
  have hpoly := mul_le_mul_of_nonneg_left hdeg
    (show (0 : ℝ) ≤ 2 * (2 * (m : ℝ)^2) by positivity)
  have hm₁ : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm₀
  have hm₃ : (1 : ℝ) ≤ (m : ℝ)^3 := one_le_pow₀ hm₁
  have hlarge : 8 * C + 2 < 4 * c * (m : ℝ) := by
    have hmM : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h' := (div_lt_iff₀ (by positivity : 0 < 4 * c)).mp (hM.trans_le hmM)
    simpa only [mul_comm (m : ℝ)] using h'
  have hcontr := mul_lt_mul_of_pos_right hlarge (show (0 : ℝ) < (m : ℝ)^3 by positivity)
  nlinarith
