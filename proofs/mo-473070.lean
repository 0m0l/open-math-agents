import OMAStatements.S_mo_473070
import Mathlib

open OMA.S_mo_473070

private noncomputable def oddRealRoot (n : ℕ) (hodd : Odd n) (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ ((1 : ℝ) / (n : ℝ)) else -((-x) ^ ((1 : ℝ) / (n : ℝ)))

private lemma oddRealRoot_pow (n : ℕ) (hodd : Odd n) (x : ℝ) :
    (oddRealRoot n hodd x) ^ n = x := by
  have hn_pos : (0 : ℝ) < n := by
    exact_mod_cast (by obtain ⟨k, rfl⟩ := hodd; omega : 0 < n)
  unfold oddRealRoot
  split_ifs with hx
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel (ne_of_gt hn_pos), Real.rpow_one]
  · have hnx : 0 ≤ -x := by linarith
    rw [hodd.neg_pow, ← Real.rpow_natCast, ← Real.rpow_mul hnx,
      one_div_mul_cancel (ne_of_gt hn_pos), Real.rpow_one, neg_neg]

private lemma cyclicAlg_scale_equiv (R : Type) [CommRing R] (n : ℕ) (f : R) (c u : Rˣ)
    (hu : u ^ n = c) :
    Nonempty (cyclicAlg R n f ≃ₐ[R] cyclicAlg R n ((c : R) * f)) := by
  let I1 : Ideal (Polynomial R) := Ideal.span {Polynomial.X ^ n - Polynomial.C f}
  let I2 : Ideal (Polynomial R) := Ideal.span {Polynomial.X ^ n - Polynomial.C ((c : R) * f)}
  have huc : (u : R) ^ n = (c : R) := by exact_mod_cast congrArg Units.val hu
  have huinv : ((u⁻¹ : Rˣ) : R) ^ n * (c : R) = 1 := by
    rw [← huc, ← mul_pow, show ((u⁻¹ : Rˣ) : R) * (u : R) = 1 from u.inv_mul, one_pow]
  let fwdP : Polynomial R →ₐ[R] (Polynomial R ⧸ I2) :=
    (Ideal.Quotient.mkₐ R I2).comp (Polynomial.aeval (Polynomial.C ((u⁻¹ : Rˣ) : R) * Polynomial.X))
  have hfwd_ker : ∀ p ∈ I1, fwdP p = 0 := by
    intro p hp
    change p ∈ RingHom.ker fwdP.toRingHom
    refine Ideal.span_le.mpr ?_ hp
    intro q hq; rw [Set.mem_singleton_iff] at hq; subst hq
    change fwdP (Polynomial.X ^ n - Polynomial.C f) = 0
    have hmk : Ideal.Quotient.mk I2 (Polynomial.X ^ n) =
        Ideal.Quotient.mk I2 (Polynomial.C ((c : R) * f)) := by
      rw [← sub_eq_zero, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [map_sub, map_pow]
    have hX : fwdP Polynomial.X = Ideal.Quotient.mk I2 (Polynomial.C ((u⁻¹ : Rˣ) : R) * Polynomial.X) := by
      simp [fwdP]
    have hC : fwdP (Polynomial.C f) = Ideal.Quotient.mk I2 (Polynomial.C f) := by
      simp [fwdP, Polynomial.algebraMap_eq]
    rw [hX, hC, ← map_pow, mul_pow, ← Polynomial.C_pow, map_mul, hmk,
      ← map_mul, ← Polynomial.C_mul, ← mul_assoc, huinv, one_mul, sub_self]
  let bwdP : Polynomial R →ₐ[R] (Polynomial R ⧸ I1) :=
    (Ideal.Quotient.mkₐ R I1).comp (Polynomial.aeval (Polynomial.C (u : R) * Polynomial.X))
  have hbwd_ker : ∀ p ∈ I2, bwdP p = 0 := by
    intro p hp
    change p ∈ RingHom.ker bwdP.toRingHom
    refine Ideal.span_le.mpr ?_ hp
    intro q hq; rw [Set.mem_singleton_iff] at hq; subst hq
    change bwdP (Polynomial.X ^ n - Polynomial.C ((c : R) * f)) = 0
    have hmk : Ideal.Quotient.mk I1 (Polynomial.X ^ n) =
        Ideal.Quotient.mk I1 (Polynomial.C f) := by
      rw [← sub_eq_zero, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [map_sub, map_pow]
    have hX : bwdP Polynomial.X = Ideal.Quotient.mk I1 (Polynomial.C (u : R) * Polynomial.X) := by
      simp [bwdP]
    have hC : bwdP (Polynomial.C ((c : R) * f)) = Ideal.Quotient.mk I1 (Polynomial.C ((c : R) * f)) := by
      simp [bwdP, Polynomial.algebraMap_eq]
    rw [hX, hC, ← map_pow, mul_pow, ← Polynomial.C_pow, map_mul, hmk,
      ← map_mul, ← Polynomial.C_mul, huc, sub_self]
  let fwd : (Polynomial R ⧸ I1) →ₐ[R] (Polynomial R ⧸ I2) := Ideal.Quotient.liftₐ I1 fwdP hfwd_ker
  let bwd : (Polynomial R ⧸ I2) →ₐ[R] (Polynomial R ⧸ I1) := Ideal.Quotient.liftₐ I2 bwdP hbwd_ker
  refine ⟨AlgEquiv.ofAlgHom fwd bwd ?_ ?_⟩
  · apply Ideal.Quotient.algHom_ext
    apply Polynomial.algHom_ext
    change fwd (bwd (Ideal.Quotient.mk I2 Polynomial.X)) = Ideal.Quotient.mk I2 Polynomial.X
    have hb : bwd (Ideal.Quotient.mk I2 Polynomial.X) =
        Ideal.Quotient.mk I1 (Polynomial.C (u : R) * Polynomial.X) := by
      change bwdP Polynomial.X = _; simp [bwdP]
    have hf : fwd (Ideal.Quotient.mk I1 (Polynomial.C (u : R) * Polynomial.X)) =
        Ideal.Quotient.mk I2 (Polynomial.C (u : R) * (Polynomial.C ((u⁻¹ : Rˣ) : R) * Polynomial.X)) := by
      change fwdP (Polynomial.C (u : R) * Polynomial.X) = _
      simp [fwdP, map_mul, Polynomial.algebraMap_eq]
    rw [hb, hf, ← mul_assoc, ← Polynomial.C_mul, u.mul_inv, Polynomial.C_1, one_mul]
  · apply Ideal.Quotient.algHom_ext
    apply Polynomial.algHom_ext
    change bwd (fwd (Ideal.Quotient.mk I1 Polynomial.X)) = Ideal.Quotient.mk I1 Polynomial.X
    have hf : fwd (Ideal.Quotient.mk I1 Polynomial.X) =
        Ideal.Quotient.mk I2 (Polynomial.C ((u⁻¹ : Rˣ) : R) * Polynomial.X) := by
      change fwdP Polynomial.X = _; simp [fwdP]
    have hb : bwd (Ideal.Quotient.mk I2 (Polynomial.C ((u⁻¹ : Rˣ) : R) * Polynomial.X)) =
        Ideal.Quotient.mk I1 (Polynomial.C ((u⁻¹ : Rˣ) : R) * (Polynomial.C (u : R) * Polynomial.X)) := by
      change bwdP (Polynomial.C ((u⁻¹ : Rˣ) : R) * Polynomial.X) = _
      simp [bwdP, map_mul, Polynomial.algebraMap_eq]
    rw [hf, hb, ← mul_assoc, ← Polynomial.C_mul, u.inv_mul, Polynomial.C_1, one_mul]

private lemma cyclicAlg_basis (R : Type) [CommRing R] [Nontrivial R] (n : ℕ) (hn : 1 ≤ n)
    (f : R) :
    ∃ e : (Fin n → R) ≃ₗ[R] cyclicAlg R n f,
      ∀ i : Fin n, e (Pi.single i 1) =
        Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ n - Polynomial.C f}) (Polynomial.X ^ i.1) := by
  let g : Polynomial R := Polynomial.X ^ n - Polynomial.C f
  have hg_monic : g.Monic := by
    apply Polynomial.monic_X_pow_sub
    by_cases hf : f = 0
    · simp [hf]
    · simp [Polynomial.degree_C hf]; exact_mod_cast hn
  have hg_deg : g.natDegree = n := by
    simpa [g] using Polynomial.natDegree_X_pow_sub_C (n := n) f (by omega)
  let I : Ideal (Polynomial R) := Ideal.span {g}
  let toFun : (Fin n → R) →ₗ[R] cyclicAlg R n f :=
    { toFun := fun v => Ideal.Quotient.mk I (∑ i : Fin n, Polynomial.C (v i) * Polynomial.X ^ i.1)
      map_add' := fun u v => by
        rw [← map_add]; congr 1; simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc,
          ← Finset.mul_sum]
        have h := Algebra.smul_def r ((Ideal.Quotient.mk I) (∑ i : Fin n, Polynomial.C (v i) * Polynomial.X ^ i.1))
        rw [h]; rfl }
  have hbij : Function.Bijective toFun := by
    constructor
    · intro u v huv
      rw [← sub_eq_zero, ← map_sub] at huv
      have hmem : (∑ i : Fin n, Polynomial.C ((u - v) i) * Polynomial.X ^ i.1) ∈ I :=
        Ideal.Quotient.eq_zero_iff_mem.mp huv
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
      have h0 : ∑ i : Fin n, Polynomial.C ((u - v) i) * Polynomial.X ^ i.1 = 0 := by
        by_contra hne
        have hle_deg : (∑ i : Fin n, Polynomial.C ((u - v) i) * Polynomial.X ^ i.1).natDegree ≤ n - 1 := by
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
          simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            mul_ite, mul_one, mul_zero]
          exact Finset.sum_eq_zero fun i _ => by simp [show k ≠ i.1 by omega]
        have hlt : (∑ i : Fin n, Polynomial.C ((u - v) i) * Polynomial.X ^ i.1).natDegree < n := by omega
        have hq_ne : q ≠ 0 := fun h0q => hne (by rw [hq, h0q, mul_zero])
        have hge : n ≤ (g * q).natDegree := by
          have hmul_lc : g.leadingCoeff * q.leadingCoeff ≠ 0 := by
            rw [hg_monic.leadingCoeff, one_mul]; exact Polynomial.leadingCoeff_ne_zero.mpr hq_ne
          rw [Polynomial.natDegree_mul' hmul_lc, hg_deg]; omega
        rw [← hq] at hge
        exact not_lt_of_ge hge hlt
      funext i
      have hc := congrArg (fun p : Polynomial R => p.coeff i.1) h0
      simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at hc
      rw [Finset.sum_eq_single i] at hc
      · simp only [↓reduceIte, Pi.sub_apply] at hc; exact sub_eq_zero.mp hc
      · intro j _ hj; simp [show i.1 ≠ j.1 from fun h => hj (Fin.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      let r := p %ₘ g
      refine ⟨fun i => r.coeff i.1, ?_⟩
      change Ideal.Quotient.mk I (∑ i : Fin n, Polynomial.C (r.coeff i.1) * Polynomial.X ^ i.1) =
        Ideal.Quotient.mk I p
      have hr_eq : ∑ i : Fin n, Polynomial.C (r.coeff i.1) * Polynomial.X ^ i.1 = r := by
        ext k
        simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          mul_ite, mul_one, mul_zero]
        by_cases hk : k < n
        · rw [Finset.sum_eq_single ⟨k, hk⟩]
          · simp
          · intro j _ hj; simp [show k ≠ j.1 from fun h => hj (Fin.ext h.symm)]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero]
          · symm
            apply Polynomial.coeff_eq_zero_of_degree_lt
            by_cases hr0 : r = 0
            · simp [hr0]
            · have hlt := Polynomial.degree_modByMonic_lt p hg_monic
              rw [Polynomial.degree_eq_natDegree hg_monic.ne_zero, hg_deg] at hlt
              exact lt_of_lt_of_le hlt (by exact_mod_cast le_of_not_gt hk)
          · intro j _; simp [show k ≠ j.1 by omega]
      rw [hr_eq, ← sub_eq_zero, ← map_sub]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      have hdiv := Polynomial.modByMonic_add_div p g
      have hsub : r - p = -(g * (p /ₘ g)) := by
        change p %ₘ g - p = -(g * (p /ₘ g))
        calc p %ₘ g - p = p %ₘ g - (p %ₘ g + g * (p /ₘ g)) := by rw [hdiv]
          _ = -(g * (p /ₘ g)) := by ring
      rw [hsub]
      exact neg_mem (Ideal.mem_span_singleton.mpr ⟨p /ₘ g, rfl⟩)
  refine ⟨LinearEquiv.ofBijective toFun hbij, fun i => ?_⟩
  change Ideal.Quotient.mk I (∑ j : Fin n, Polynomial.C (Pi.single (M := fun _ => R) i 1 j) * Polynomial.X ^ j.1) = _
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, map_one, one_mul]
  · intro j _ hj; rw [Pi.single_eq_of_ne hj, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem OMA.solution : type_of% @OMA.S_mo_473070.main := by
  refine ⟨?_, ?_, ?_, cyclicAlg_scale_equiv, ?_, ?_, ?_, ?_, ?_, cyclicAlg_basis⟩
  · intro K _ _ n hn c
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (c : K) (by omega : 0 < n)
    have hne : w ≠ 0 := fun h0 => c.ne_zero (by rw [← hw, h0, zero_pow (by omega)])
    exact ⟨Units.mk0 w hne, Units.ext (by simpa using hw)⟩
  · intro n hn
    constructor
    · intro h
      by_contra hnot
      have hev : Even n := Nat.not_odd_iff_even.mp hnot
      obtain ⟨u, hu⟩ := h (-1)
      have hv : (u : ℝ) ^ n = -1 := by simpa using congrArg Units.val hu
      have hnn : 0 ≤ (u : ℝ) ^ n := hev.pow_nonneg (u : ℝ)
      linarith
    · intro hodd c
      let r := oddRealRoot n hodd (c : ℝ)
      have hr : r ^ n = (c : ℝ) := oddRealRoot_pow n hodd (c : ℝ)
      have hne : r ≠ 0 := fun h0 => c.ne_zero (by rw [← hr, h0, zero_pow (by obtain ⟨k, rfl⟩ := hodd; omega)])
      exact ⟨Units.mk0 r hne, Units.ext (by simpa using hr)⟩
  · intro n hn hev
    let sgn : ℝˣ →* Multiplicative (ZMod 2) :=
      { toFun := fun u => if 0 < (u : ℝ) then 1 else Multiplicative.ofAdd 1
        map_one' := by simp
        map_mul' := fun a b => by
          by_cases ha : 0 < (a : ℝ) <;> by_cases hb : 0 < (b : ℝ)
          · simp [ha, hb, mul_pos ha hb]
          · have hnb : (b : ℝ) < 0 := lt_of_le_of_ne (le_of_not_gt hb) b.ne_zero
            simp [ha, hb, not_lt_of_gt (mul_neg_of_pos_of_neg ha hnb)]
          · have hna : (a : ℝ) < 0 := lt_of_le_of_ne (le_of_not_gt ha) a.ne_zero
            simp [ha, hb, not_lt_of_gt (mul_neg_of_neg_of_pos hna hb)]
          · have hna : (a : ℝ) < 0 := lt_of_le_of_ne (le_of_not_gt ha) a.ne_zero
            have hnb : (b : ℝ) < 0 := lt_of_le_of_ne (le_of_not_gt hb) b.ne_zero
            simp only [ha, hb, ↓reduceIte, Units.val_mul, mul_pos_of_neg_of_neg hna hnb]
            apply Multiplicative.toAdd.injective; decide }
    have hker : (powMonoidHom n : ℝˣ →* ℝˣ).range = sgn.ker := by
      ext u
      constructor
      · rintro ⟨v, rfl⟩
        change sgn (v ^ n) = 1
        have hpos : 0 < (v : ℝ) ^ n := hev.pow_pos v.ne_zero
        simp [sgn, hpos]
      · intro hu
        have hpos : 0 < (u : ℝ) := by
          by_contra hnot
          change sgn u = 1 at hu
          simp [sgn, hnot] at hu
        let r : ℝ := (u : ℝ) ^ ((1 : ℝ) / (n : ℝ))
        have hr_pos : 0 < r := Real.rpow_pos_of_pos hpos _
        have hr_pow : r ^ n = (u : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hpos),
            one_div_mul_cancel (by exact_mod_cast (by omega : n ≠ 0)), Real.rpow_one]
        exact ⟨Units.mk0 r (ne_of_gt hr_pos), Units.ext (by simpa using hr_pow)⟩
    have hsurj : Function.Surjective sgn := by
      intro z
      have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases hz2 (Multiplicative.toAdd z) with h | h
      · exact ⟨1, by apply Multiplicative.toAdd.injective; rw [h]; simp [sgn]⟩
      · exact ⟨-1, by apply Multiplicative.toAdd.injective; rw [h]; change Multiplicative.toAdd (if (0 : ℝ) < -1 then 1 else Multiplicative.ofAdd 1) = 1; rw [if_neg (by norm_num)]; rfl⟩
    rw [hker]
    have e := QuotientGroup.quotientKerEquivOfSurjective sgn hsurj
    rw [Nat.card_congr e.toEquiv]
    change Nat.card (ZMod 2) = 2
    rw [Nat.card_eq_fintype_card, ZMod.card]
  · intro hnot
    apply hnot
    let ev0 : Polynomial ℝ →+* ℝ := Polynomial.evalRingHom 0
    let evP : Polynomial (Polynomial ℝ) →+* ℝ := Polynomial.eval₂RingHom ev0 1
    refine ⟨Ideal.Quotient.lift _ evP ?_, trivial⟩
    intro p hp
    change p ∈ RingHom.ker evP
    refine Ideal.span_le.mpr ?_ hp
    intro q hq; rw [Set.mem_singleton_iff] at hq; subst hq
    simp [evP, ev0, realB]
  · rintro ⟨φ, _⟩
    let I : Ideal (Polynomial (Polynomial ℝ)) := Ideal.span {Polynomial.X ^ 2 - Polynomial.C (-realB)}
    let x : ℝ := φ (Ideal.Quotient.mk I (Polynomial.C Polynomial.X))
    let y : ℝ := φ (Ideal.Quotient.mk I Polynomial.X)
    have h0 : Ideal.Quotient.mk I (Polynomial.X ^ 2 - Polynomial.C (-realB)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    have hmk : Ideal.Quotient.mk I (Polynomial.X ^ 2 - Polynomial.C (-realB)) =
        (Ideal.Quotient.mk I Polynomial.X) ^ 2 + (Ideal.Quotient.mk I (Polynomial.C Polynomial.X)) ^ 2 + 1 := by
      rw [show (-realB : Polynomial ℝ) = -(Polynomial.X ^ 2 + 1) from rfl, sub_eq_add_neg,
        ← Polynomial.C_neg, neg_neg, Polynomial.C_add, Polynomial.C_pow, Polynomial.C_1,
        map_add, map_add, map_pow, map_pow, map_one, add_assoc]
    have hφ : y ^ 2 + x ^ 2 + 1 = 0 := by
      have h1 := congrArg φ h0
      rw [hmk, map_zero, map_add, map_add, map_pow, map_pow, map_one] at h1
      exact h1
    nlinarith
  · refine ⟨fun e => ?_⟩
    let ev0 : Polynomial ℝ →+* ℝ := Polynomial.evalRingHom 0
    let evP : Polynomial (Polynomial ℝ) →+* ℝ := Polynomial.eval₂RingHom ev0 1
    have hker : ∀ p ∈ Ideal.span ({Polynomial.X ^ 2 - Polynomial.C realB} : Set (Polynomial (Polynomial ℝ))),
        evP p = 0 := by
      intro p hp; change p ∈ RingHom.ker evP; refine Ideal.span_le.mpr ?_ hp
      intro q hq; rw [Set.mem_singleton_iff] at hq; subst hq
      simp [evP, ev0, realB]
    let pt : cyclicAlg (Polynomial ℝ) 2 realB →+* ℝ := Ideal.Quotient.lift _ evP hker
    let φ : cyclicAlg (Polynomial ℝ) 2 (-realB) →+* ℝ :=
      pt.comp e.symm.toRingHom
    let I : Ideal (Polynomial (Polynomial ℝ)) := Ideal.span {Polynomial.X ^ 2 - Polynomial.C (-realB)}
    let x : ℝ := φ (Ideal.Quotient.mk I (Polynomial.C Polynomial.X))
    let y : ℝ := φ (Ideal.Quotient.mk I Polynomial.X)
    have h0 : Ideal.Quotient.mk I (Polynomial.X ^ 2 - Polynomial.C (-realB)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    have hmk : Ideal.Quotient.mk I (Polynomial.X ^ 2 - Polynomial.C (-realB)) =
        (Ideal.Quotient.mk I Polynomial.X) ^ 2 + (Ideal.Quotient.mk I (Polynomial.C Polynomial.X)) ^ 2 + 1 := by
      rw [show (-realB : Polynomial ℝ) = -(Polynomial.X ^ 2 + 1) from rfl, sub_eq_add_neg,
        ← Polynomial.C_neg, neg_neg, Polynomial.C_add, Polynomial.C_pow, Polynomial.C_1,
        map_add, map_add, map_pow, map_pow, map_one, add_assoc]
    have hφ : y ^ 2 + x ^ 2 + 1 = 0 := by
      have h1 := congrArg φ h0
      rw [hmk, map_zero, map_add, map_add, map_pow, map_pow, map_one] at h1
      exact h1
    nlinarith
  · constructor
    · exact ⟨1, 0, 1, Or.inl one_ne_zero, by norm_num⟩
    · rintro ⟨x, y, z, hne, heq⟩
      have hx : x = 0 := by nlinarith
      have hy : y = 0 := by nlinarith
      have hz : z = 0 := by nlinarith
      rcases hne with h | h | h <;> contradiction
  · intro n hodd c f
    let r : ℝ := oddRealRoot n hodd (c : ℝ)
    have hr : r ^ n = (c : ℝ) := oddRealRoot_pow n hodd (c : ℝ)
    have hne : r ≠ 0 := fun h0 => c.ne_zero (by rw [← hr, h0, zero_pow (by obtain ⟨k, rfl⟩ := hodd; omega)])
    let cP : (Polynomial ℝ)ˣ := Units.map Polynomial.C.toMonoidHom c
    let uP : (Polynomial ℝ)ˣ := Units.map Polynomial.C.toMonoidHom (Units.mk0 r hne)
    have huP : uP ^ n = cP := by
      apply Units.ext; change (Polynomial.C r) ^ n = Polynomial.C (c : ℝ)
      rw [← map_pow, hr]
    exact cyclicAlg_scale_equiv (Polynomial ℝ) n f cP uP huP
