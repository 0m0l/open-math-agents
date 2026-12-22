import OMAStatements.S_oeis_a215041

open Polynomial
open OMA.S_oeis_a215041 (δ r disc a)

private noncomputable def a215041_zeta (n : ℕ) : ℂ :=
  Complex.exp ((Real.pi / (n : ℝ) : ℝ) * Complex.I)

private lemma a215041_zeta_primitive {n : ℕ} (hn : 2 ≤ n) :
    IsPrimitiveRoot (a215041_zeta n) (2 * n) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  convert Complex.isPrimitiveRoot_exp (2 * n) (by omega) using 2
  simp only [a215041_zeta, Complex.ofReal_div, Complex.ofReal_natCast,
    Nat.cast_mul, Nat.cast_ofNat]
  congr 1
  field_simp

private lemma a215041_zeta_add_inv (n : ℕ) :
    a215041_zeta n + (a215041_zeta n)⁻¹ = ((2 * Real.cos (Real.pi / (n : ℝ)) : ℝ) : ℂ) := by
  simp only [a215041_zeta, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos]
  rw [← Complex.exp_neg]
  unfold Complex.cos
  ring_nf

private lemma a215041_cyclotomic_minpoly {m : ℕ} (hm : 0 < m) {z : ℂ}
    (hz : IsPrimitiveRoot z m) : minpoly ℚ z = cyclotomic m ℚ := by
  let : NeZero (m : ℂ) := ⟨by exact_mod_cast hm.ne'⟩
  symm
  apply minpoly.eq_of_irreducible_of_monic (cyclotomic.irreducible_rat hm) _ (cyclotomic.monic _ _)
  rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
  exact (isRoot_cyclotomic_iff.mpr hz)

private lemma a215041_real_minpoly (n : ℕ) :
    OMA.S_oeis_a215041.C n = minpoly ℚ (a215041_zeta n + (a215041_zeta n)⁻¹) := by
  rw [a215041_zeta_add_inv]
  exact (minpoly.algHom_eq (IsScalarTower.toAlgHom ℚ ℝ ℂ)
    (IsScalarTower.toAlgHom ℚ ℝ ℂ).injective _).symm

open IntermediateField
open scoped IntermediateField

private lemma a215041_zeta_not_real {n : ℕ} (hn : 2 ≤ n) : 0 < (a215041_zeta n).im := by
  have h : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn' : (0 : ℝ) < n := by linarith
  have hp : Real.pi / n < Real.pi := (div_lt_iff₀ hn').2 (by nlinarith [Real.pi_pos])
  simpa [a215041_zeta, Complex.exp_im, Complex.mul_re, Complex.mul_im] using
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hn') hp

private lemma a215041_mem_real {n : ℕ} {K : Type*} [Field K] [Algebra ℚ K]
    (ι : K →ₐ[ℚ] ℂ) {t : K}
    (ht : ι t = ((2 * Real.cos (Real.pi / (n : ℝ)) : ℝ) : ℂ))
    (x : ℚ⟮t⟯) : (ι x.val).im = 0 := by
  obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ x.val).1 x.property
  rw [hpq, map_div₀, ← aeval_algHom_apply, ← aeval_algHom_apply, ht]
  let f := IsScalarTower.toAlgHom ℚ ℝ ℂ
  change ((aeval (f _) p) / (aeval (f _) q)).im = 0
  rw [aeval_algHom_apply, aeval_algHom_apply, ← map_div₀]
  exact Complex.ofReal_im _

private lemma a215041_quad_monic {F : Type*} [Field F] (t : F) :
    (X ^ 2 - Polynomial.C t * X + 1 : Polynomial F).Monic := by
  rw [show (X ^ 2 - Polynomial.C t * X + 1 : Polynomial F) = X ^ 2 - (Polynomial.C t * X - 1) by ring]
  apply monic_X_pow_sub
  refine lt_of_le_of_lt (degree_sub_le _ _) ?_
  rw [max_lt_iff]
  constructor
  · exact lt_of_le_of_lt (degree_mul_le _ _) (by
      have ht := degree_C_le (a := t)
      rw [degree_X]
      exact lt_of_le_of_lt (add_le_add ht (le_refl (1 : WithBot ℕ))) (by norm_num))
  · simp

private lemma a215041_quad_degree {F : Type*} [Field F] (t : F) :
    (X ^ 2 - Polynomial.C t * X + 1 : Polynomial F).natDegree = 2 := by
  have h : (Polynomial.C t * X - 1 : Polynomial F).natDegree < 2 := by
    refine lt_of_le_of_lt (natDegree_sub_le _ _) ?_
    rw [max_lt_iff]
    constructor
    · exact lt_of_le_of_lt (natDegree_mul_le) (by simp)
    · simp
  rw [show (X ^ 2 - Polynomial.C t * X + 1 : Polynomial F) = X ^ 2 - (Polynomial.C t * X - 1) by ring]
  rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using h)]
  simp

private lemma a215041_finrank_quad {n : ℕ} (hn : 2 ≤ n) {K : Type*} [Field K] [Algebra ℚ K]
    [Module.Finite ℚ K] (b : PowerBasis ℚ K) (ι : K →ₐ[ℚ] ℂ)
    (hι : ι b.gen = a215041_zeta n) :
    Module.finrank ↥ℚ⟮b.gen + b.gen⁻¹⟯ K = 2 := by
  let z := b.gen
  let t := z + z⁻¹
  let F := ℚ⟮t⟯
  let tF : F := AdjoinSimple.gen ℚ t
  change Module.finrank F K = 2
  have hz : z ≠ 0 := by
    intro hz
    have := a215041_zeta_not_real hn
    rw [← hι, show b.gen = z from rfl, hz, map_zero, Complex.zero_im] at this
    exact (lt_irrefl _ this)
  have ht : ι t = ((2 * Real.cos (Real.pi / (n : ℝ)) : ℝ) : ℂ) := by
    simp only [t, z, map_add, map_inv₀, hι, a215041_zeta_add_inv]
  have ht' : algebraMap F K tF = t := rfl
  let q : F[X] := X ^ 2 - Polynomial.C tF * X + 1
  have hq : q.natDegree = 2 := a215041_quad_degree tF
  have hirr : Irreducible q := by
    apply (irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).2
    apply Multiset.eq_zero_of_forall_notMem
    intro x hx
    have hxq := isRoot_of_mem_roots hx
    have hxq' : x ^ 2 - tF * x + 1 = 0 := by
      simpa [q, IsRoot] using hxq
    let u := (ι x.val).re
    have hxreal : (ι x.val).im = 0 := a215041_mem_real ι ht x
    have hxu : ((u : ℝ) : ℂ) = ι x.val := by
      apply Complex.ext <;> simp [u, hxreal]
    have hxe := congrArg (fun y : F => ι y.val) hxq'
    change ι ((algebraMap F K) (x ^ 2 - tF * x + 1)) = ι ((algebraMap F K) 0) at hxe
    simp only [map_add, map_sub, map_one, map_mul, map_pow, map_zero, ht', ht] at hxe
    change (ι x.val) ^ 2 - _ * ι x.val + 1 = 0 at hxe
    rw [← hxu] at hxe
    have he : u ^ 2 - (2 * Real.cos (Real.pi / (n : ℝ))) * u + 1 = 0 := by exact_mod_cast hxe
    have hs : 0 < Real.sin (Real.pi / (n : ℝ)) := by
      simpa [a215041_zeta, Complex.exp_im, Complex.mul_re, Complex.mul_im] using a215041_zeta_not_real hn
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi / (n : ℝ)),
      sq_nonneg (u - Real.cos (Real.pi / (n : ℝ))), sq_pos_of_pos hs]
  have hmin : minpoly F z = q := by
    symm
    apply minpoly.eq_of_irreducible_of_monic hirr ?_ (a215041_quad_monic _)
    simp only [q, map_add, map_sub, map_one, map_pow, map_mul, aeval_X, aeval_C, ht', t]
    field_simp
    ring
  have htop : F⟮z⟯ = ⊤ := by
    have hle : (Algebra.adjoin ℚ {z}) ≤ ((F⟮z⟯).restrictScalars ℚ).toSubalgebra := by
      exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr (mem_adjoin_simple_self F z))
    rw [b.adjoin_gen_eq_top] at hle
    ext x
    constructor
    · intro _
      trivial
    · intro _
      exact hle (show x ∈ (⊤ : Subalgebra ℚ K) from trivial)
  have hd := IntermediateField.adjoin.finrank ((b.isIntegral_gen).tower_top (A := F))
  rw [htop, hmin, hq] at hd
  rw [← (IntermediateField.topEquiv (F := F) (E := K)).toLinearEquiv.finrank_eq]
  exact hd

private noncomputable def a215041_lift {F : Type*} [Field F] (p : F[X]) : F[X] :=
  ∑ i ∈ Finset.range (p.natDegree + 1),
    Polynomial.C (p.coeff i) * (X ^ 2 + 1) ^ i * X ^ (p.natDegree - i)

private lemma a215041_lift_eval {F E : Type*} [Field F] [Field E] [Algebra F E]
    (p : F[X]) {x : E} (hx : x ≠ 0) :
    aeval x (a215041_lift p) = x ^ p.natDegree * aeval (x + x⁻¹) p := by
  rw [aeval_def (x := x + x⁻¹), eval₂_eq_sum_range, Finset.mul_sum]
  unfold a215041_lift
  rw [_root_.map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hid : i ≤ p.natDegree := by simpa using hi
  simp only [map_mul, map_add, map_one, map_pow, aeval_X, aeval_C]
  have h₁ : x ^ 2 + 1 = x * (x + x⁻¹) := by field_simp
  rw [h₁, mul_pow]
  calc
    _ = (x ^ (p.natDegree - i) * x ^ i) *
        (algebraMap F E (p.coeff i) * (x + x⁻¹) ^ i) := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hid]

private lemma a215041_lift_monic {F : Type*} [Field F] {p : F[X]} (hp : p.Monic) :
    (a215041_lift p).Monic ∧ (a215041_lift p).natDegree = 2 * p.natDegree := by
  let d := p.natDegree
  let P : ℕ → F[X] := fun i => Polynomial.C (p.coeff i) * (X ^ 2 + 1) ^ i * X ^ (d - i)
  have hm : (X ^ 2 + 1 : F[X]).Monic := by
    rw [← sub_neg_eq_add]
    apply monic_X_pow_sub
    simp
  have hd : (X ^ 2 + 1 : F[X]).natDegree = 2 := by
    rw [← sub_neg_eq_add]
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simp
  have he : P d = (X ^ 2 + 1) ^ d := by
    change Polynomial.C p.leadingCoeff * _ * _ = _
    simp [hp.leadingCoeff]
  have hP : ∀ i < d, (P i).natDegree ≤ d + i := by
    intro i hi
    calc
      (P i).natDegree ≤ (Polynomial.C (p.coeff i) * (X ^ 2 + 1) ^ i).natDegree +
          (X ^ (d - i) : F[X]).natDegree := natDegree_mul_le
      _ ≤ (Polynomial.C (p.coeff i)).natDegree + ((X ^ 2 + 1 : F[X]) ^ i).natDegree +
          (X ^ (d - i) : F[X]).natDegree := by gcongr; exact natDegree_mul_le
      _ = d + i := by rw [natDegree_C, zero_add, natDegree_pow, hd, natDegree_X_pow]; omega
  have hdeg : (P d).natDegree = 2 * d := by rw [he, natDegree_pow, hd, Nat.mul_comm]
  have hlt : d = 0 ∨ (∑ i ∈ Finset.range d, P i).natDegree < 2 * d := by
    by_cases hd0 : d = 0
    · exact Or.inl hd0
    right
    have hs : (∑ i ∈ Finset.range d, P i).natDegree ≤ 2 * d - 1 := by
      apply natDegree_sum_le_of_forall_le _ _
      intro i hi
      have hi' := Finset.mem_range.mp hi
      exact (hP i hi').trans (by omega)
    omega
  change (∑ i ∈ Finset.range (d + 1), P i).Monic ∧
    (∑ i ∈ Finset.range (d + 1), P i).natDegree = 2 * d
  rw [Finset.sum_range_succ]
  rcases hlt with h0 | hlt
  · simp [h0, show P 0 = 1 by simpa [h0] using he]
  · have hmP : (P d).Monic := he.symm ▸ hm.pow d
    refine ⟨hmP.add_of_right ?_, ?_⟩
    · rw [degree_eq_natDegree hmP.ne_zero]
      apply lt_of_le_of_lt (degree_le_natDegree)
      exact_mod_cast (show (∑ i ∈ Finset.range d, P i).natDegree < (P d).natDegree by omega)
    · rw [add_comm, natDegree_add_eq_left_of_natDegree_lt (by omega), hdeg]

private lemma a215041_lift_deriv {p : ℚ[X]} {x : ℂ} (hx : x ≠ 0)
    (ht : aeval (x + x⁻¹) p = 0) :
    aeval x (a215041_lift p).derivative =
      x ^ p.natDegree * (1 - 1 / x ^ 2) * aeval (x + x⁻¹) p.derivative := by
  let q := p.map (algebraMap ℚ ℂ)
  have hq : q.eval (x + x⁻¹) = 0 := by
    simpa only [q, aeval_def, eval₂_eq_eval_map] using ht
  have hid : HasDerivAt (fun y : ℂ => y) 1 x := hasDerivAt_id x
  have hinv : HasDerivAt (fun y : ℂ => y⁻¹) (-(1 : ℂ) / x ^ 2) x := hid.inv hx
  have hsum : HasDerivAt (fun y : ℂ => y + y⁻¹) (1 - 1 / x ^ 2) x := by
    convert hid.add hinv using 1 <;> try rfl
    rw [sub_eq_add_neg, neg_div]
  have hpow : HasDerivAt (fun y : ℂ => y ^ p.natDegree)
      ((p.natDegree : ℂ) * x ^ (p.natDegree - 1) * 1) x := hid.pow p.natDegree
  have hcomp : HasDerivAt (fun y : ℂ => q.eval (y + y⁻¹))
      (q.derivative.eval (x + x⁻¹) * (1 - 1 / x ^ 2)) x := by
    have hc : HasDerivAt (fun y : ℂ => q.eval y) (q.derivative.eval (x + x⁻¹)) (x + x⁻¹) :=
      q.hasDerivAt _
    exact hc.comp x hsum
  have hconv :
      HasDerivAt (fun y : ℂ => y ^ p.natDegree * q.eval (y + y⁻¹))
        (x ^ p.natDegree * (1 - 1 / x ^ 2) * q.derivative.eval (x + x⁻¹)) x := by
    have hd : x ^ p.natDegree * (1 - 1 / x ^ 2) * q.derivative.eval (x + x⁻¹) =
        (↑p.natDegree * x ^ (p.natDegree - 1) * 1) * q.eval (x + x⁻¹) +
           x ^ p.natDegree * (q.derivative.eval (x + x⁻¹) * (1 - 1 / x ^ 2)) := by
      rw [hq, mul_zero, zero_add]
      ring
    rw [hd]
    exact hpow.mul hcomp
  have hev : (fun y : ℂ => ((a215041_lift p).map (algebraMap ℚ ℂ)).eval y) =ᶠ[nhds x]
      (fun y : ℂ => y ^ p.natDegree * q.eval (y + y⁻¹)) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    simpa only [q, aeval_def, eval₂_eq_eval_map] using a215041_lift_eval p hy
  have hl := ((a215041_lift p).map (algebraMap ℚ ℂ)).hasDerivAt x
  simpa only [q, aeval_def, eval₂_eq_eval_map, derivative_map] using
    hl.unique (hconv.congr_of_eventuallyEq hev)

private lemma a215041_degree_lift {n : ℕ} (hn : 2 ≤ n) {K : Type*} [Field K] [Algebra ℚ K]
    (b : PowerBasis ℚ K) (ι : K →ₐ[ℚ] ℂ) (hι : ι b.gen = a215041_zeta n)
    (hmin : minpoly ℚ b.gen = cyclotomic (2 * n) ℚ) :
    minpoly ℚ (b.gen + b.gen⁻¹) = OMA.S_oeis_a215041.C n ∧
      2 * δ n = (2 * n).totient ∧
      a215041_lift (OMA.S_oeis_a215041.C n) = cyclotomic (2 * n) ℚ := by
  let : Module.Finite ℚ K := b.finite
  let z := b.gen
  let t := z + z⁻¹
  let F := ℚ⟮t⟯
  let p := OMA.S_oeis_a215041.C n
  have ht : ι t = a215041_zeta n + (a215041_zeta n)⁻¹ := by simp [t, z, hι]
  have hC : minpoly ℚ t = p := by
    rw [← minpoly.algHom_eq ι ι.injective t, ht, ← a215041_real_minpoly]
  have hz : z ≠ 0 := fun h =>
    (a215041_zeta_primitive hn).ne_zero (by omega) (by simpa [z, hι] using congrArg ι h)
  have hδ : 2 * δ n = (2 * n).totient := by
    have hrel := a215041_finrank_quad hn b ι hι
    have hF := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ℚ) t)
    have hmul := Module.finrank_mul_finrank ℚ F K
    change Module.finrank F K = 2 at hrel
    change Module.finrank ℚ F = _ at hF
    rw [hF, hrel, b.finrank, ← b.natDegree_minpoly, hmin, natDegree_cyclotomic, hC,
      Nat.mul_comm] at hmul
    exact hmul
  have hp : p.Monic := by rw [← hC]; exact minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ) t)
  have hl := a215041_lift_monic hp
  refine ⟨hC, hδ, eq_of_monic_of_dvd_of_natDegree_le (cyclotomic.monic _ _) hl.1 ?_ ?_⟩
  · rw [← hmin]
    apply minpoly.dvd ℚ z
    rw [a215041_lift_eval p hz]
    change z ^ p.natDegree * aeval t p = 0
    rw [← hC, minpoly.aeval, mul_zero]
  · rw [hl.2, natDegree_cyclotomic]
    exact hδ.le

private lemma a215041_fin_prod {d e : ℕ} (h : d = e) (v : Fin e → ℂ) :
    (∏ i, ∏ j > i, (v (finCongr h j) - v (finCongr h i)) ^ 2) =
      ∏ i, ∏ j > i, (v j - v i) ^ 2 := by
  subst e
  rfl

private lemma a215041_disc_powerbasis {n : ℕ} {F : Type*} [Field F] [Algebra ℚ F]
    (b : PowerBasis ℚ F) (hb : minpoly ℚ b.gen = OMA.S_oeis_a215041.C n) :
    disc n = algebraMap ℚ ℂ (Algebra.discr ℚ b.basis) := by
  classical
  let : Module.Finite ℚ F := b.finite
  let p := OMA.S_oeis_a215041.C n
  let q := p.map (algebraMap ℚ ℂ)
  let l := q.roots.toList
  have hp : p.Monic := by rw [show p = _ from hb.symm]; exact minpoly.monic b.isIntegral_gen
  have hq := hp.map (algebraMap ℚ ℂ)
  have hdim : b.dim = δ n := by rw [← b.natDegree_minpoly, hb]; rfl
  have hlen : l.length = δ n := by
    rw [Multiset.length_toList, ← (IsAlgClosed.splits q).natDegree_eq_card_roots]
    exact hp.natDegree_map _
  have hl : l.Nodup := by
    have hi : Irreducible p := by rw [show p = _ from hb.symm]; exact minpoly.irreducible b.isIntegral_gen
    have hd := nodup_roots (hi.separable.map (f := algebraMap ℚ ℂ))
    rw [← Multiset.coe_toList q.roots] at hd
    exact hd
  have hr (i : Fin (δ n)) : r n i = l[i.val]'(by omega) := by
    change l.getD i.val 0 = _
    exact List.getD_eq_getElem _ _ (by have := i.isLt; omega)
  have hr_mem (i : Fin (δ n)) : r n i ∈ q.roots := by
    rw [← Multiset.mem_toList, hr]
    exact List.getElem_mem _
  let e' : Fin (δ n) → {y : ℂ // aeval y (minpoly ℚ b.gen) = 0} :=
    fun i => ⟨r n i, by
      rw [hb, aeval_def, eval₂_eq_eval_map]
      exact isRoot_of_mem_roots (hr_mem i)⟩
  have he : Function.Bijective e' := by
    constructor
    · intro i j h
      have hh := congrArg Subtype.val h
      change r n i = r n j at hh
      rw [hr, hr] at hh
      exact Fin.ext (hl.getElem_inj_iff.mp hh)
    · intro y
      have hy : q.IsRoot y.val := by
        have hh : aeval y.val p = 0 := by simpa only [← hb, p] using y.property
        simpa only [q, IsRoot, aeval_def, eval₂_eq_eval_map] using hh
      have hym : y.val ∈ l := Multiset.mem_toList.mpr ((mem_roots hq.ne_zero).mpr hy)
      obtain ⟨i, hi, hv⟩ := List.mem_iff_getElem.mp hym
      exact ⟨⟨i, by omega⟩, Subtype.ext (by simpa only [e', hr] using hv)⟩
  let e := (finCongr hdim).trans ((Equiv.ofBijective e' he).trans b.liftEquiv.symm)
  have he_r (i : Fin b.dim) : e i b.gen = r n (finCongr hdim i) := by
    change b.liftEquiv.symm (e' (finCongr hdim i)) b.gen = _
    rw [PowerBasis.liftEquiv_symm_apply, PowerBasis.lift_gen]
  rw [Algebra.discr_powerBasis_eq_prod ℚ ℂ b e, disc, Matrix.det_vandermonde, ← Finset.prod_pow]
  simp only [he_r, ← Finset.prod_pow]
  exact (a215041_fin_prod hdim (r n)).symm

private lemma a215041_real_roots {n : ℕ} (hn : 2 ≤ n)
    (hlift : a215041_lift (OMA.S_oeis_a215041.C n) = cyclotomic (2 * n) ℚ)
    {u : ℂ} (hu : aeval u (OMA.S_oeis_a215041.C n) = 0) :
    ((u.re : ℝ) : ℂ) = u := by
  have hd := a215041_quad_degree u
  let q : ℂ[X] := X ^ 2 - Polynomial.C u * X + 1
  have hq : q.degree ≠ 0 := by
    rw [degree_eq_natDegree (a215041_quad_monic u).ne_zero]
    change ((q.natDegree : ℕ) : WithBot ℕ) ≠ 0
    rw [show q.natDegree = 2 from hd]
    decide
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_root q hq
  have hv' : v ^ 2 - u * v + 1 = 0 := by simpa [q, IsRoot] using hv
  have hv0 : v ≠ 0 := by
    intro hh
    norm_num [hh] at hv'
  have hvu : v + v⁻¹ = u := by
    apply (mul_right_cancel₀ hv0)
    rw [add_mul, inv_mul_cancel₀ hv0, ← pow_two]
    linear_combination hv'
  have hcyc := a215041_lift_eval (OMA.S_oeis_a215041.C n) hv0
  rw [hlift, hvu, hu, mul_zero, aeval_def, eval₂_eq_eval_map, map_cyclotomic] at hcyc
  let : NeZero ((2 * n : ℕ) : ℂ) := ⟨by exact_mod_cast (show 2 * n ≠ 0 by omega)⟩
  have hprim : IsPrimitiveRoot v (2 * n) := isRoot_cyclotomic_iff.mp hcyc
  have hNorm : ‖v‖ = 1 := hprim.norm'_eq_one (by omega)
  have hc : v⁻¹ = (starRingEnd ℂ) v := by simp [Complex.inv_def, Complex.normSq_eq_norm_sq, hNorm]
  have hcu : (starRingEnd ℂ) u = u := by
    rw [← hvu, map_add, map_inv₀, ← hc, inv_inv, add_comm]
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp hcu
  simp [hr]

private lemma a215041_disc_nonneg {n : ℕ} (hn : 2 ≤ n)
    (hlift : a215041_lift (OMA.S_oeis_a215041.C n) = cyclotomic (2 * n) ℚ)
    {D : ℚ} (hD : disc n = algebraMap ℚ ℂ D)
    (hp : (OMA.S_oeis_a215041.C n).Monic) : 0 ≤ D := by
  let p := OMA.S_oeis_a215041.C n
  let q := p.map (algebraMap ℚ ℂ)
  let l := q.roots.toList
  have hl : l.length = δ n := by
    rw [Multiset.length_toList, ← (IsAlgClosed.splits q).natDegree_eq_card_roots]
    exact hp.natDegree_map _
  have hr (i : Fin (δ n)) : (((r n i).re : ℝ) : ℂ) = r n i := by
    apply a215041_real_roots hn hlift
    have hi : i.val < l.length := by rw [hl]; exact i.isLt
    have hri : r n i ∈ q.roots := by
      rw [← Multiset.mem_toList]
      change l.getD i.val 0 ∈ l
      rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi
    rw [aeval_def, eval₂_eq_eval_map]
    exact isRoot_of_mem_roots hri
  have hrs : disc n = ((Matrix.vandermonde (fun i => (r n i).re)).det ^ 2 : ℝ) := by
    simp only [disc, Matrix.det_vandermonde, Complex.ofReal_pow, Complex.ofReal_prod,
      Complex.ofReal_sub, hr]
  have h := Complex.ofReal_injective (by
    rw [← hrs, hD]
    push_cast
    rfl : (((D : ℝ) : ℂ)) = _)
  exact_mod_cast (h.symm ▸ sq_nonneg (Matrix.vandermonde (fun i => (r n i).re)).det)

private lemma a215041_cyclotomic_discr {m : ℕ} [NeZero m] {K : Type*} [Field K] [CharZero K]
    [NumberField K] [IsCyclotomicExtension {m} ℚ K] {z : K} (hz : IsPrimitiveRoot z m) :
    Algebra.discr ℚ (hz.powerBasis ℚ).basis = (NumberField.discr K : ℚ) := by
  let b := hz.powerBasis ℚ
  let c := hz.integralPowerBasis
  let O := NumberField.RingOfIntegers K
  let S := nonZeroDivisors ℤ
  let c' := c.basis.localizationLocalization ℚ S K
  have hdc : Algebra.discr ℚ c' = (NumberField.discr K : ℚ) := by
    rw [Algebra.discr_localizationLocalization ℤ S K, NumberField.discr_eq_discr]
    rfl
  have hdim : c.dim = b.dim := by
    rw [← b.finrank, Module.finrank_eq_card_basis c', Fintype.card_fin]
  rw [← hdc, ← Algebra.discr_reindex ℚ b.basis (finCongr hdim.symm)]
  congr 1
  funext i
  rw [Function.comp_apply, Module.Basis.localizationLocalization_apply, c.basis_eq_pow, b.basis_eq_pow,
    map_pow, IsPrimitiveRoot.integralPowerBasis_gen, IsPrimitiveRoot.powerBasis_gen]
  change z ^ i.val = ((hz.toInteger : O) : K) ^ i.val
  rfl

private lemma a215041_discr_squared {n : ℕ} (hn : 2 ≤ n) {K : Type*} [Field K] [Algebra ℚ K]
    (b : PowerBasis ℚ K) (ι : K →ₐ[ℚ] ℂ) (hι : ι b.gen = a215041_zeta n)
    (hmin : minpoly ℚ b.gen = cyclotomic (2 * n) ℚ)
    (hnorm : Algebra.norm ℚ b.gen = 1) :
    ∃ D : ℚ, disc n = algebraMap ℚ ℂ D ∧ 0 ≤ D ∧ 2 * δ n = (2 * n).totient ∧
      |Algebra.discr ℚ b.basis| = D ^ 2 * |Algebra.norm ℚ (b.gen ^ 2 - 1)| := by
  let : Module.Finite ℚ K := b.finite
  let z := b.gen
  let t := z + z⁻¹
  let F := ℚ⟮t⟯
  let : Algebra ℚ F := F.algebra'
  let p := OMA.S_oeis_a215041.C n
  have htInt : IsIntegral ℚ t := Algebra.IsIntegral.isIntegral t
  let f : PowerBasis ℚ F := IntermediateField.adjoin.powerBasis htInt
  have hgen : algebraMap F K f.gen = t := rfl
  have hrel : Module.finrank F K = 2 := a215041_finrank_quad hn b ι hι
  obtain ⟨hp, hd, hlift⟩ := a215041_degree_lift hn b ι hι hmin
  have hp' : minpoly ℚ f.gen = p := by
    rw [← minpoly.algHom_eq F.val F.val.injective, show F.val f.gen = t from hgen]
    exact hp
  let D := Algebra.discr ℚ f.basis
  have hD : disc n = algebraMap ℚ ℂ D := a215041_disc_powerbasis f hp'
  have hpM : p.Monic := hp' ▸ minpoly.monic f.isIntegral_gen
  have hD0 : 0 ≤ D := a215041_disc_nonneg hn hlift hD hpM
  refine ⟨D, hD, hD0, hd, ?_⟩
  let y : F := aeval f.gen p.derivative
  have hzι : ι z ≠ 0 := by
    rw [hι]
    exact (a215041_zeta_primitive hn).ne_zero (by omega)
  have hrt : aeval (ι z + (ι z)⁻¹) p = 0 := by
    rw [← map_inv₀, ← map_add, aeval_algHom_apply]
    change ι (aeval t p) = 0
    rw [show p = minpoly ℚ t from hp.symm, minpoly.aeval, map_zero]
  have heval : aeval z (minpoly ℚ z).derivative =
      z ^ p.natDegree * ((z ^ 2 - 1) / z ^ 2) * algebraMap F K y := by
    apply ι.injective
    have e := a215041_lift_deriv hzι hrt
    rw [hlift, ← hmin] at e
    have hy : algebraMap F K y = aeval t p.derivative := by
      change F.val (aeval f.gen p.derivative) = _
      rw [← aeval_algHom_apply, show F.val f.gen = t from hgen]
    rw [hy]
    simp only [map_mul, map_pow, map_div₀, map_sub, map_one]
    change ι (aeval z (minpoly ℚ z).derivative) = (ι z) ^ p.natDegree *
      (((ι z) ^ 2 - 1) / (ι z) ^ 2) * ι (aeval t p.derivative)
    rw [← aeval_algHom_apply, ← aeval_algHom_apply, show ι t = ι z + (ι z)⁻¹ by
      exact (map_add ι _ _).trans (congrArg _ (map_inv₀ ι z))]
    rw [show ((ι z) ^ 2 - 1) / (ι z) ^ 2 = 1 - 1 / (ι z) ^ 2 by
      rw [sub_div, div_self (pow_ne_zero _ hzι)]]
    exact e
  have hnorm' : Algebra.norm ℚ (algebraMap F K y) = (Algebra.norm ℚ y) ^ 2 := by
    rw [← Algebra.norm_norm (R := ℚ) (S := F), Algebra.norm_algebraMap, hrel, map_pow]
  have hDsq : D ^ 2 = (Algebra.norm ℚ y) ^ 2 := by
    let : Module.Finite ℚ F := f.finite
    unfold D y
    rw [Algebra.discr_powerBasis_eq_norm ℚ f, hp', mul_pow]
    simp [← pow_mul]
  rw [Algebra.discr_powerBasis_eq_norm ℚ b]
  change |(-1 : ℚ) ^ _ * Algebra.norm ℚ (aeval z (minpoly ℚ z).derivative)| = _
  have hz : z ≠ 0 := fun hh => hzι (by rw [hh, map_zero])
  have hN : Algebra.norm ℚ ((z ^ 2 - 1) / z ^ 2) = Algebra.norm ℚ (z ^ 2 - 1) := by
    have hh := congrArg (Algebra.norm ℚ) (div_mul_cancel₀ (z ^ 2 - 1) (pow_ne_zero 2 hz))
    simpa only [map_mul, map_pow, show Algebra.norm ℚ z = 1 from hnorm, one_pow, mul_one] using hh
  rw [heval, map_mul, map_mul, map_pow, hN, show Algebra.norm ℚ z = 1 from hnorm,
    one_pow, one_mul, hnorm', hDsq]
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul,
    abs_of_nonneg (sq_nonneg (Algebra.norm ℚ y)), mul_comm]

private lemma a215041_norm_square_sub_one {n : ℕ} (hn : 2 ≤ n) [NeZero (2 * n)]
    {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {2 * n} ℚ K]
    {z : K} (hz : IsPrimitiveRoot z (2 * n)) :
    |Algebra.norm ℚ (z ^ 2 - 1)| =
      |((Polynomial.eval 1 (cyclotomic n ℤ) : ℤ) : ℚ)| ^ (if 2 ∣ n then 2 else 1) := by
  let : NumberField K := IsCyclotomicExtension.numberField {2 * n} ℚ K
  let : NeZero n := ⟨by omega⟩
  have hdim := IsCyclotomicExtension.Rat.finrank (2 * n) K
  have hz2 : IsPrimitiveRoot (z ^ 2) n := by
    convert hz.pow_of_dvd (p := 2) (by decide) (dvd_mul_right 2 n) using 1
    omega
  by_cases hn2 : n = 2
  · subst n
    rw [hz2.eq_neg_one_of_two_right, show (-1 : K) - 1 = algebraMap ℚ K (-2) by simp; norm_num,
      Algebra.norm_algebraMap, hdim]
    norm_num [cyclotomic_two, show Nat.totient 4 = 2 by decide]
  let L := ℚ⟮z ^ 2⟯
  let w : L := AdjoinSimple.gen ℚ (z ^ 2)
  let : IsCyclotomicExtension {n} ℚ L := hz2.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hw : IsPrimitiveRoot w n := by
    apply (IsPrimitiveRoot.map_iff_of_injective (f := L.val) L.val.injective).1
    exact hz2
  have hwN := hw.sub_one_norm_eq_eval_cyclotomic (K := ℚ) (by omega) (cyclotomic.irreducible_rat (by omega))
  have hrel : Module.finrank L K = if 2 ∣ n then 2 else 1 := by
    have hl := IsCyclotomicExtension.Rat.finrank n L
    have hm := Module.finrank_mul_finrank ℚ L K
    rw [hl, hdim] at hm
    apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr (by omega : 0 < n))
    rw [hm]
    split_ifs with h
    · rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two h, Nat.mul_comm]
    · rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two h]
      simp
  have hmap : algebraMap L K (w - 1) = z ^ 2 - 1 := rfl
  rw [← hmap, ← Algebra.norm_norm (R := ℚ) (S := L), Algebra.norm_algebraMap, map_pow,
    hwN, hrel, abs_pow]

private lemma a215041_field_formula {n : ℕ} (hn : 2 ≤ n) :
    ∃ D : ℚ, disc n = algebraMap ℚ ℂ D ∧ 0 ≤ D ∧ 2 * δ n = (2 * n).totient ∧
      ((2 * n : ℕ) : ℚ) ^ (2 * n).totient /
        (↑(∏ p ∈ (2 * n).primeFactors, p ^ ((2 * n).totient / (p - 1))) : ℚ) =
      D ^ 2 * |((Polynomial.eval 1 (cyclotomic n ℤ) : ℤ) : ℚ)| ^ (if 2 ∣ n then 2 else 1) := by
  let : NeZero (2 * n) := ⟨by omega⟩
  let : NeZero ((2 * n : ℕ) : ℚ) := ⟨by exact_mod_cast (show 2 * n ≠ 0 by omega)⟩
  let K := CyclotomicField (2 * n) ℚ
  let : Field K := inferInstanceAs (Field (CyclotomicField (2 * n) ℚ))
  let : CharZero K := inferInstanceAs (CharZero (CyclotomicField (2 * n) ℚ))
  let : IsCyclotomicExtension {2 * n} ℚ K :=
    CyclotomicField.isCyclotomicExtension (2 * n) ℚ
  let : NumberField K := IsCyclotomicExtension.numberField {2 * n} ℚ K
  let : NeZero ((2 * n : ℕ) : K) := ⟨by exact_mod_cast (show 2 * n ≠ 0 by omega)⟩
  let z : K := IsCyclotomicExtension.zeta (2 * n) ℚ K
  have hz : IsPrimitiveRoot z (2 * n) := IsCyclotomicExtension.zeta_spec _ _ _
  let b := hz.powerBasis ℚ
  have hb : b.gen = z := hz.powerBasis_gen ℚ
  have hirr := cyclotomic.irreducible_rat (by omega : 0 < 2 * n)
  have hmin : minpoly ℚ b.gen = cyclotomic (2 * n) ℚ := by
    rw [hb]
    exact (hz.minpoly_eq_cyclotomic_of_irreducible hirr).symm
  have hx : aeval (a215041_zeta n) (minpoly ℚ b.gen) = 0 := by
    rw [hmin, ← a215041_cyclotomic_minpoly (by omega) (a215041_zeta_primitive hn)]
    exact minpoly.aeval ℚ _
  let ι := b.lift (a215041_zeta n) hx
  have hnz : Algebra.norm ℚ b.gen = 1 := by
    rw [hb, hz.norm_of_cyclotomic_irreducible hirr, if_neg (by omega)]
  obtain ⟨D, hD, hnonneg, hdeg, hd⟩ :=
    a215041_discr_squared hn b ι (b.lift_gen _ _) hmin hnz
  rw [show Algebra.discr ℚ b.basis = (NumberField.discr K : ℚ) from a215041_cyclotomic_discr hz,
    hb, a215041_norm_square_sub_one hn hz] at hd
  refine ⟨D, hD, hnonneg, hdeg, ?_⟩
  rw [← hd, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast,
    IsCyclotomicExtension.Rat.natAbs_discr (2 * n) K,
    Nat.cast_div_charZero (Nat.prod_primeFactors_pow_totient_ediv_dvd (by omega)), Nat.cast_pow]

private noncomputable def a215041_prod (n d : ℕ) : ℕ :=
  (n.primeFactors.filter (fun p => p ≠ 2)).prod (fun p => p ^ (d / (p - 1)))

private noncomputable def a215041_correction (n : ℕ) : ℚ :=
  |((Polynomial.eval 1 (cyclotomic n ℤ) : ℤ) : ℚ)| ^ (if 2 ∣ n then 2 else 1)

private lemma a215041_finish {n B : ℕ} (hn : 2 ≤ n)
    (hB : (a215041_prod n (2 * δ n) : ℚ) * a215041_correction n = (B : ℚ)^2) :
    a n = (B : ℂ) := by
  obtain ⟨D, hD, hDnonneg, hdeg, hfield⟩ := a215041_field_formula hn
  let P := a215041_prod n (2 * δ n)
  have hP : (0 : ℚ) < P := by
    exact_mod_cast (show 0 < P by
      unfold P a215041_prod
      apply Finset.prod_pos
      intro p hp
      exact pow_pos (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.pos _)
  have hnQ : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsets : (2 * n).primeFactors.erase 2 = n.primeFactors.filter (fun p => p ≠ 2) := by
    rw [Nat.primeFactors_mul (by decide) (by omega), Nat.prime_two.primeFactors]
    ext p
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
    tauto
  have h2 : 2 ∈ (2 * n).primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, dvd_mul_right 2 n, by omega⟩
  have hprod :
      (∏ p ∈ (2 * n).primeFactors, p ^ ((2 * n).totient / (p - 1))) = P * 2 ^ (2 * δ n) := by
    rw [← hdeg, ← Finset.prod_erase_mul _ _ h2, hsets]
    simp only [P, a215041_prod, Nat.reduceSub, Nat.div_one]
  have hfrac : (n : ℚ) ^ (2 * δ n) / P = D ^ 2 * a215041_correction n := by
    rw [hprod, ← hdeg, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow] at hfield
    change _ = D ^ 2 * a215041_correction n at hfield
    rw [mul_comm (P : ℚ), mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num : (2:ℚ) ≠ 0))] at hfield
    exact hfield
  have hDne : D ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0), zero_mul] at hfrac
    exact (div_pos (pow_pos hnQ _) hP).ne' hfrac
  let A := (n : ℚ)^δ n / D
  have hAsq : A^2 = (B : ℚ)^2 := by
    have hmul := (div_eq_iff hP.ne').mp hfrac
    unfold A
    rw [div_pow, ← pow_mul, mul_comm (δ n) 2]
    apply (div_eq_iff (pow_ne_zero _ hDne)).mpr
    rw [hmul, ← hB]
    change D ^ 2 * a215041_correction n * (P : ℚ) =
      P * a215041_correction n * D ^ 2
    ring
  have hA : A = (B : ℚ) := by
    have hp : 0 ≤ A := div_nonneg (pow_nonneg hnQ.le _) hDnonneg
    have hz : (A - B) * (A + B) = 0 := by linear_combination hAsq
    rcases mul_eq_zero.mp hz with h | h
    · exact sub_eq_zero.mp h
    · have hBnonneg : (0 : ℚ) ≤ B := Nat.cast_nonneg B
      linarith
  rw [← map_natCast (algebraMap ℚ ℂ)]
  rw [← hA]
  simp only [A, map_div₀, map_pow, map_natCast, a, hD]

private lemma a215041_prod_primepow {p k d : ℕ} (hp : Nat.Prime p) (hk : k ≠ 0) :
    a215041_prod (p ^ k) d = if p = 2 then 1 else p ^ (d / (p - 1)) := by
  unfold a215041_prod
  rw [Nat.primeFactors_pow p hk, hp.primeFactors]
  split_ifs with h2 <;> simp [Finset.filter_singleton, h2]

private lemma a215041_correction_primepow {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) :
    a215041_correction (p ^ k) = (p : ℚ) ^ (if p = 2 then 2 else 1) := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  have he : Polynomial.eval 1 (cyclotomic (p ^ k) ℤ) = (p : ℤ) := by
    simpa only [show k - 1 + 1 = k by omega] using
      (Polynomial.eval_one_cyclotomic_prime_pow (R := ℤ) (p := p) (k - 1))
  have hd : 2 ∣ p ^ k ↔ p = 2 := by
    constructor
    · intro hd
      exact (hp.dvd_iff_eq (by decide : 2 ≠ 1)).mp (Nat.prime_two.dvd_of_dvd_pow hd)
    · rintro rfl
      exact dvd_pow_self _ (by omega)
  simp only [a215041_correction, he, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg p : (0 : ℚ) ≤ p), hd]

private lemma a215041_correction_other {n : ℕ} (hn : 2 ≤ n) (hnp : ¬IsPrimePow n) :
    a215041_correction n = 1 := by
  have h : ∀ {p : ℕ}, Nat.Prime p → ∀ k : ℕ, p ^ k ≠ n := by
    intro p hp k hk
    apply hnp
    refine (isPrimePow_nat_iff n).2 ⟨p, k, hp, ?_, hk⟩
    by_contra! h
    rw [show k = 0 by omega, pow_zero] at hk
    omega
  unfold a215041_correction
  rw [Polynomial.eval_one_cyclotomic_not_prime_pow h]
  simp

private lemma a215041_odd_exp_dvd {n p : ℕ} (hn : 2 ≤ n) (hnp : ¬IsPrimePow n)
    (hdeg : 2 * δ n = (2 * n).totient)
    (hp : p.Prime) (hpn : p ∣ n) : p - 1 ∣ δ n := by
  by_cases he : 2 ∣ n
  · rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two he] at hdeg
    have h : δ n = n.totient := by omega
    rw [h, ← Nat.totient_prime hp]
    exact Nat.totient_dvd_of_dvd hpn
  · have hq : ∃ q, q.Prime ∧ q ∣ n ∧ q ≠ p := by
      by_contra! hall
      have hnpow : n = p ^ n.primeFactorsList.length :=
        Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (fun h hd => hall _ h hd)
      apply hnp
      apply (isPrimePow_nat_iff n).2
      refine ⟨p, n.primeFactorsList.length, hp, ?_, hnpow.symm⟩
      by_contra! hz
      rw [show n.primeFactorsList.length = 0 by omega, pow_zero] at hnpow
      omega
    obtain ⟨q, hq, hqn, hqp⟩ := hq
    have hcop := (Nat.coprime_primes hp hq).2 hqp.symm
    have hdiv : p * q ∣ n := hcop.mul_dvd_of_dvd_of_dvd hpn hqn
    have hh : (p - 1) * (q - 1) ∣ (2 * n).totient := by
      rw [← Nat.totient_prime hp, ← Nat.totient_prime hq, ← Nat.totient_mul hcop]
      exact Nat.totient_dvd_of_dvd (hdiv.trans (dvd_mul_left n 2))
    have hq2 : q ≠ 2 := fun h => he (h ▸ hqn)
    obtain ⟨j, hj⟩ := hq.odd_of_ne_two hq2
    have hj' : q - 1 = 2 * j := by omega
    obtain ⟨k, hk⟩ := hh
    refine ⟨j * k, ?_⟩
    have heq : 2 * δ n = 2 * ((p - 1) * (j * k)) := by
      rw [hdeg, hk, hj']
      ring
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a215041.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have hn : 2 ≤ 2 ^ k := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
    apply a215041_finish (B := 2) hn
    rw [a215041_prod_primepow Nat.prime_two (by omega),
      a215041_correction_primepow Nat.prime_two hk]
    norm_num
  · intro p k hp hp2 hk
    have hn : 2 ≤ p ^ k :=
      hp.two_le.trans (by simpa using Nat.pow_le_pow_right hp.pos hk)
    obtain ⟨_, _, _, hdeg, _⟩ := a215041_field_formula hn
    have hn2 : ¬ 2 ∣ p ^ k := fun h => hp2
      ((hp.dvd_iff_eq (by decide : 2 ≠ 1)).mp (Nat.prime_two.dvd_of_dvd_pow h))
    have hd : (2 * δ (p ^ k)) / (p - 1) = p ^ (k - 1) := by
      rw [hdeg, Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two hn2,
        Nat.totient_prime_pow hp (by omega), show 2 - 1 = 1 by decide, one_mul, Nat.mul_comm]
      exact Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt (by have := hp.two_le; omega))
    have hpodd : Odd (p ^ (k - 1)) := (hp.odd_of_ne_two hp2).pow
    have hhalf : (p ^ (k - 1) + 1) / 2 * 2 = p ^ (k - 1) + 1 := by
      obtain ⟨t, ht⟩ := hpodd
      omega
    apply a215041_finish hn
    rw [a215041_prod_primepow hp (by omega), a215041_correction_primepow hp hk, if_neg hp2,
      if_neg hp2, hd]
    push_cast
    rw [← pow_add, ← pow_mul, hhalf]
  · intro n hn hnp
    obtain ⟨_, _, _, hdeg, _⟩ := a215041_field_formula hn
    change a n = (a215041_prod n (δ n) : ℂ)
    apply a215041_finish hn
    rw [a215041_correction_other hn hnp, mul_one, ← Nat.cast_pow]
    congr 1
    unfold a215041_prod
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro p hp
    have hm := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1
    have hd := a215041_odd_exp_dvd hn hnp hdeg hm.1 hm.2.1
    rw [Nat.mul_div_assoc 2 hd, Nat.mul_comm, pow_mul]
