import OMAStatements.S_mo_32524
import Mathlib

open LaurentPolynomial

private noncomputable def cuspidalSubalg (k : Type) [Field k] :
    Subalgebra k (LaurentPolynomial k) :=
  Algebra.adjoin k ({T (R := k) 2, T (R := k) 3} : Set (LaurentPolynomial k))

private lemma mem_nonneg_of_mem_cuspidal {k : Type} [Field k] {f : LaurentPolynomial k}
    (hf : f ∈ cuspidalSubalg k) : ∀ n : ℤ, n < 0 → f.coeff n = 0 := by
  let S : Subalgebra k (LaurentPolynomial k) :=
    { carrier := { g | ∀ n : ℤ, n < 0 → g.coeff n = 0 }
      mul_mem' := by
        intro a b ha hb n hn
        rw [AddMonoidAlgebra.coeff_mul]
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
        dsimp only
        split_ifs with hxy
        · by_cases hx0 : x < 0
          · rw [ha x hx0, zero_mul]
          · have hy0 : y < 0 := by omega
            rw [hb y hy0, mul_zero]
        · rfl
      one_mem' := by
        intro n hn
        rw [show (1 : LaurentPolynomial k) = T 0 from T_zero.symm, T, AddMonoidAlgebra.coeff_single]
        exact Finsupp.single_eq_of_ne (ne_of_lt hn)
      add_mem' := by
        intro a b ha hb n hn
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha n hn, hb n hn, add_zero]
      zero_mem' := fun _ _ => by simp
      algebraMap_mem' := by
        intro c n hn
        rw [← C_eq_algebraMap, C_apply]
        simp [ne_of_lt hn] }
  have hle : cuspidalSubalg k ≤ S := by
    refine Algebra.adjoin_le ?_
    intro g hg n hn
    rcases hg with rfl | rfl
    · rw [T, AddMonoidAlgebra.coeff_single]; exact Finsupp.single_eq_of_ne (by omega)
    · rw [T, AddMonoidAlgebra.coeff_single]; exact Finsupp.single_eq_of_ne (by omega)
  exact hle hf

private noncomputable def cuspEval {k : Type} [Field k] :
    MvPolynomial (Fin 2) k →ₐ[k] LaurentPolynomial k :=
  MvPolynomial.aeval ![T 2, T 3]

private lemma cuspEval_mem_range {k : Type} [Field k] (P : MvPolynomial (Fin 2) k) :
    cuspEval P ∈ cuspidalSubalg k := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [show cuspEval (MvPolynomial.C c) = algebraMap k (LaurentPolynomial k) c by
      simp [cuspEval]]
    exact (cuspidalSubalg k).algebraMap_mem c
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    fin_cases i
    · change cuspEval (MvPolynomial.X (0 : Fin 2)) ∈ cuspidalSubalg k
      have hx : cuspEval (MvPolynomial.X (0 : Fin 2)) = T (R := k) 2 := by simp [cuspEval]
      rw [hx]
      exact Algebra.subset_adjoin (Set.mem_insert _ _)
    · change cuspEval (MvPolynomial.X (1 : Fin 2)) ∈ cuspidalSubalg k
      have hy : cuspEval (MvPolynomial.X (1 : Fin 2)) = T (R := k) 3 := by simp [cuspEval]
      rw [hy]
      exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)

private lemma mod_cusp_decomp {k : Type} [Field k] (P : MvPolynomial (Fin 2) k) :
    let I : Ideal (MvPolynomial (Fin 2) k) :=
      Ideal.span ({MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3} : Set (MvPolynomial (Fin 2) k))
    ∃ A B : Polynomial k,
      P - (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) A +
        MvPolynomial.X 1 * Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) B) ∈ I := by
  intro I
  have hy2 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) k) ^ 2 -
      MvPolynomial.X 0 ^ 3 ∈ I := Ideal.subset_span rfl
  induction P using MvPolynomial.induction_on with
  | C c => refine ⟨Polynomial.C c, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨A₁, B₁, h₁⟩ := hp
    obtain ⟨A₂, B₂, h₂⟩ := hq
    refine ⟨A₁ + A₂, B₁ + B₂, ?_⟩
    convert I.add_mem h₁ h₂ using 1
    simp [map_add]; ring
  | mul_X p i hp =>
    obtain ⟨A, B, h⟩ := hp
    fin_cases i
    · refine ⟨A * Polynomial.X, B * Polynomial.X, ?_⟩
      convert I.mul_mem_right (MvPolynomial.X 0) h using 1
      simp [map_mul]; ring
    · refine ⟨B * Polynomial.X ^ 3, A, ?_⟩
      have h1 := I.mul_mem_right (MvPolynomial.X 1) h
      have h2 := I.mul_mem_right (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) B) hy2
      convert I.add_mem h1 h2 using 1
      simp [map_mul, map_pow]; ring

private lemma aeval_T2_coeff {k : Type} [Field k] (A : Polynomial k) :
    ∀ m : ℤ,
      (Polynomial.aeval (T (R := k) 2) A).coeff m =
        if m % 2 = 0 ∧ 0 ≤ m then A.coeff (m / 2).toNat else 0 := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq =>
    intro m
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp m, hq m]
    split_ifs <;> simp
  | monomial n c =>
    intro m
    rw [Polynomial.aeval_monomial, ← C_eq_algebraMap, T_pow, ← single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Polynomial.coeff_monomial]
    by_cases hmn : (n * 2 : ℤ) = m
    · subst hmn
      have hmod : (n * 2 : ℤ) % 2 = 0 := by omega
      have hnn : (0 : ℤ) ≤ n * 2 := by omega
      have hdiv : ((n * 2 : ℤ) / 2).toNat = n := by omega
      simp [hmod, hnn]
    · rw [if_neg hmn]
      split_ifs with hcond hcn
      · exfalso; apply hmn
        have : (m / 2).toNat = n := hcn.symm
        omega
      · rfl
      · rfl

private lemma laurent_deriv_exists {k : Type} [Field k] :
    ∃ D : Derivation k (LaurentPolynomial k) (LaurentPolynomial k), D (T 1) = 1 := by
  let g : ℤ → k →ₗ[k] LaurentPolynomial k := fun n =>
    { toFun := fun c => C (c * (n : k)) * T (n - 1)
      map_add' := fun c₁ c₂ => by rw [add_mul, map_add, add_mul]
      map_smul' := fun r c => by
        simp only [smul_eq_mul, RingHom.id_apply, mul_assoc, map_mul, Algebra.smul_def,
          ← C_eq_algebraMap] }
  let coeffLM : LaurentPolynomial k →ₗ[k] (ℤ →₀ k) :=
    { toFun := fun x => x.coeff
      map_add' := fun _ _ => rfl
      map_smul' := fun c x => by
        rw [RingHom.id_apply]
        ext n
        rw [Finsupp.smul_apply, smul_eq_mul, Algebra.smul_def, ← C_eq_algebraMap,
          show (C c : LaurentPolynomial k) = AddMonoidAlgebra.single 0 c from rfl,
          AddMonoidAlgebra.coeff_mul]
        simp_rw [Finsupp.sum]
        by_cases h0 : (0 : ℤ) ∈ (AddMonoidAlgebra.single (0 : ℤ) c).coeff.support
        · rw [Finset.sum_eq_single (0 : ℤ)]
          · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
            by_cases hn : n ∈ x.coeff.support
            · rw [Finset.sum_eq_single n]
              · simp
              · intro v _ hvn; simp [hvn]
              · intro h; exact (h hn).elim
            · rw [Finset.sum_eq_zero]
              · exact (mul_eq_zero_of_right _ (Finsupp.notMem_support_iff.mp hn)).symm
              · intro v hv; simp [show v ≠ n from fun he => hn (he ▸ hv)]
          · intro u _ hu0; simp [hu0]
          · intro h; exact (h h0).elim
        · have hc0 : c = 0 := by simpa using h0
          subst hc0
          simp }
  let f : LaurentPolynomial k →ₗ[k] LaurentPolynomial k := (Finsupp.lsum k g).comp coeffLM
  have hf_single : ∀ (n : ℤ) (c : k),
      f (AddMonoidAlgebra.single n c) = C (c * (n : k)) * T (n - 1) := by
    intro n c
    change (Finsupp.lsum k g) (Finsupp.single n c) = _
    simp [g]
  have hf_one : f 1 = 0 := by
    rw [show (1 : LaurentPolynomial k) = AddMonoidAlgebra.single 0 1 from rfl, hf_single]
    simp
  have hf_mul : ∀ a b : LaurentPolynomial k, f (a * b) = a • f b + b • f a := by
    intro a b
    have hsum : ∀ x : LaurentPolynomial k, x = x.coeff.sum AddMonoidAlgebra.single := by
      intro x
      ext n
      rw [Finsupp.sum]
      rw [show (∑ i ∈ x.coeff.support, AddMonoidAlgebra.single i (x.coeff i)).coeff n =
          ∑ i ∈ x.coeff.support, (AddMonoidAlgebra.single i (x.coeff i)).coeff n by
        induction x.coeff.support using Finset.induction_on with
        | empty => simp
        | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi,
            AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]]
      simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hn : n ∈ x.coeff.support
      · rw [Finset.sum_eq_single n]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact (h hn).elim
      · rw [Finset.sum_eq_zero]
        · have : x.coeff n = 0 := Finsupp.notMem_support_iff.mp hn
          exact this
        · intro i hi; simp [show i ≠ n from fun h => hn (h ▸ hi)]
    have hlin : ∀ (s : Finset ℤ) (h : ℤ → LaurentPolynomial k),
        f (∑ i ∈ s, h i) = ∑ i ∈ s, f (h i) := fun s h => map_sum f h s
    have hsmul_sum : ∀ (s : Finset ℤ) (h : ℤ → LaurentPolynomial k) (c : LaurentPolynomial k),
        c • (∑ i ∈ s, h i) = ∑ i ∈ s, c • h i := fun s h c => Finset.smul_sum
    have hsingle_mul : ∀ (m n : ℤ) (c d : k),
        f (AddMonoidAlgebra.single m c * AddMonoidAlgebra.single n d) =
          AddMonoidAlgebra.single m c • f (AddMonoidAlgebra.single n d) +
            AddMonoidAlgebra.single n d • f (AddMonoidAlgebra.single m c) := by
      intro m n c d
      rw [AddMonoidAlgebra.single_mul_single, hf_single, hf_single, hf_single]
      simp only [smul_eq_mul, Int.cast_add, mul_add, map_add, add_mul]
      rw [show (AddMonoidAlgebra.single m c : LaurentPolynomial k) = C c * T m from
            single_eq_C_mul_T c m,
          show (AddMonoidAlgebra.single n d : LaurentPolynomial k) = C d * T n from
            single_eq_C_mul_T d n]
      have h1 : C (c * d * n) * T (m + n - 1) = C c * T m * (C (d * n) * T (n - 1)) := by
        rw [show m + n - 1 = m + (n - 1) by ring, T_add, map_mul, map_mul, map_mul]; ring
      have h2 : C (c * d * m) * T (m + n - 1) = C d * T n * (C (c * m) * T (m - 1)) := by
        rw [show m + n - 1 = n + (m - 1) by ring, T_add, map_mul, map_mul, map_mul]; ring
      rw [h1, h2]; abel
    conv_lhs => rw [hsum a, hsum b, Finsupp.sum, Finsupp.sum]
    conv_rhs => rw [hsum a, hsum b, Finsupp.sum, Finsupp.sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum, hsingle_mul, Finset.sum_add_distrib,
      Finset.smul_sum, Finset.sum_smul]
    congr 1
    rw [Finset.sum_comm]
  refine ⟨{ toLinearMap := f, map_one_eq_zero' := hf_one, leibniz' := hf_mul }, ?_⟩
  change f (T 1) = 1
  rw [T, hf_single]
  simp [T_zero]

private lemma loc_equiv_of_unit {k : Type} [Field k]
    (s : cuspidalSubalg k) (hs_unit : IsUnit (s : LaurentPolynomial k))
    (uL : (Localization.Away s)ˣ)
    (hux : (uL : Localization.Away s) ^ 2 =
      algebraMap (cuspidalSubalg k) (Localization.Away s)
        ⟨T 2, Algebra.subset_adjoin (Set.mem_insert _ _)⟩)
    (huy : (uL : Localization.Away s) ^ 3 =
      algebraMap (cuspidalSubalg k) (Localization.Away s)
        ⟨T 3, Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)⟩)
    (hto_u : (IsLocalization.Away.lift s (g := algebraMap (cuspidalSubalg k) (LaurentPolynomial k)) hs_unit)
        (uL : Localization.Away s) = T 1) :
    Nonempty (Localization.Away s ≃ₐ[cuspidalSubalg k] LaurentPolynomial k) := by
  let R := cuspidalSubalg k
  let xR : R := ⟨T 2, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  let yR : R := ⟨T 3, Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)⟩
  let toL : Localization.Away s →ₐ[R] LaurentPolynomial k :=
    { toRingHom := IsLocalization.Away.lift s (g := algebraMap R (LaurentPolynomial k)) hs_unit
      commutes' := fun r => IsLocalization.Away.lift_eq s hs_unit r }
  let fromLk : LaurentPolynomial k →ₐ[k] Localization.Away s :=
    AddMonoidAlgebra.lift k (Localization.Away s) ℤ
      { toFun := fun n => ((uL ^ Multiplicative.toAdd n : (Localization.Away s)ˣ) :
          Localization.Away s)
        map_one' := by simp
        map_mul' := fun a b => by simp [toAdd_mul, zpow_add] }
  have hfrom_T : ∀ n : ℤ, fromLk (T n) = ((uL ^ n : (Localization.Away s)ˣ) :
      Localization.Away s) := fun n => by
    rw [T]
    change (AddMonoidAlgebra.lift k (Localization.Away s) ℤ _ )
      (AddMonoidAlgebra.single n (1 : k)) = _
    rw [AddMonoidAlgebra.lift_single]
    simp
  have hfrom_x : fromLk (T 2) = algebraMap R (Localization.Away s) xR := by
    rw [hfrom_T]; simpa [xR] using hux
  have hfrom_y : fromLk (T 3) = algebraMap R (Localization.Away s) yR := by
    rw [hfrom_T]; simpa [yR] using huy
  have hcomm_R : ∀ g : LaurentPolynomial k, ∀ hg : g ∈ R,
      fromLk g = algebraMap R (Localization.Away s) ⟨g, hg⟩ := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with rfl | rfl
      · exact hfrom_x
      · exact hfrom_y
    | algebraMap c =>
      rw [AlgHom.commutes]
      exact (IsScalarTower.algebraMap_apply k R (Localization.Away s) c).symm
    | add a b ha hb iha ihb =>
      rw [map_add, iha, ihb, ← map_add]; rfl
    | mul a b ha hb iha ihb =>
      rw [map_mul, iha, ihb, ← map_mul]; rfl
  let fromL : LaurentPolynomial k →ₐ[R] Localization.Away s :=
    { toRingHom := fromLk.toRingHom
      commutes' := fun ⟨g, hg⟩ => hcomm_R g hg }
  have hTU : IsUnit (T (R := k) 1) :=
    isUnit_iff_exists_inv.mpr ⟨T (-1), by rw [← T_add]; simp [T_zero]⟩
  let Tu : (LaurentPolynomial k)ˣ := hTU.unit
  have hTu_val : (Tu : LaurentPolynomial k) = T 1 := hTU.unit_spec
  have hTu_zpow : ∀ n : ℤ, ((Tu ^ n : (LaurentPolynomial k)ˣ) : LaurentPolynomial k) = T n := by
    intro n
    induction n using Int.induction_on with
    | zero => simp [T_zero]
    | succ m ih =>
      rw [zpow_add_one, Units.val_mul, ih, hTu_val, ← T_add]
    | pred m ih =>
      have hinv : ((Tu⁻¹ : (LaurentPolynomial k)ˣ) : LaurentPolynomial k) = T (-1) := by
        apply mul_left_cancel₀ hTU.ne_zero
        rw [← hTu_val, Units.mul_inv, hTu_val, ← T_add]; simp [T_zero]
      rw [zpow_sub_one, Units.val_mul, ih, hinv, ← T_add]
      congr 1
  have hmap_u : Units.map toL.toMonoidHom uL = Tu := by
    apply Units.ext
    change toL (uL : Localization.Away s) = (Tu : LaurentPolynomial k)
    rw [hTu_val]
    exact hto_u
  refine ⟨AlgEquiv.ofAlgHom toL fromL ?_ ?_⟩
  · apply AlgHom.ext; intro g
    change toL (fromLk g) = g
    have hsum : g = g.coeff.sum AddMonoidAlgebra.single := by
      ext n
      rw [Finsupp.sum]
      rw [show (∑ i ∈ g.coeff.support, AddMonoidAlgebra.single i (g.coeff i)).coeff n =
          ∑ i ∈ g.coeff.support, (AddMonoidAlgebra.single i (g.coeff i)).coeff n by
        induction g.coeff.support using Finset.induction_on with
        | empty => simp
        | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi,
            AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]]
      simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hn : n ∈ g.coeff.support
      · rw [Finset.sum_eq_single n]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact (h hn).elim
      · rw [Finset.sum_eq_zero]
        · exact Finsupp.notMem_support_iff.mp hn
        · intro i hi; simp [show i ≠ n from fun h => hn (h ▸ hi)]
    rw [hsum, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [single_eq_C_mul_T, map_mul, map_mul, hfrom_T]
    have hc : toL (fromLk (C (g.coeff n))) = C (g.coeff n) := by
      rw [C_eq_algebraMap, AlgHom.commutes]
      change toL (algebraMap R (Localization.Away s) (algebraMap k R (g.coeff n))) = _
      rw [AlgHom.commutes]
      rfl
    rw [hc]
    congr 1
    have hpow := congrArg (fun v : (LaurentPolynomial k)ˣ =>
      ((v ^ n : (LaurentPolynomial k)ˣ) : LaurentPolynomial k)) hmap_u
    rw [hTu_zpow] at hpow
    have hpow' : toL ((uL ^ n : (Localization.Away s)ˣ) : Localization.Away s) = T n := by
      have hm := congrArg (fun v : (LaurentPolynomial k)ˣ => (v : LaurentPolynomial k))
        (map_zpow (Units.map toL.toMonoidHom) uL n)
      exact hm.trans hpow
    exact hpow'
  · apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers s)
    ext r
    simp

theorem OMA.solution : type_of% @OMA.S_mo_32524.main := by
  intro k _
  dsimp only
  set x : LaurentPolynomial k := T 2
  set y : LaurentPolynomial k := T 3
  set R : Subalgebra k (LaurentPolynomial k) := Algebra.adjoin k ({x, y} : Set (LaurentPolynomial k))
  set xR : R := ⟨x, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  set yR : R := ⟨y, Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)⟩
  -- Part 1: k[x, y] / (y² - x³) ≃ₐ[k] R
  have h1 : Nonempty ((MvPolynomial (Fin 2) k ⧸
      Ideal.span ({MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3} :
        Set (MvPolynomial (Fin 2) k))) ≃ₐ[k] R) := by
    let I : Ideal (MvPolynomial (Fin 2) k) :=
      Ideal.span ({MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3} : Set (MvPolynomial (Fin 2) k))
    let f : MvPolynomial (Fin 2) k →ₐ[k] R :=
      (cuspEval (k := k)).codRestrict R cuspEval_mem_range
    have hI_le : I ≤ RingHom.ker f.toRingHom := by
      rw [Ideal.span_le]
      intro g hg
      rw [Set.mem_singleton_iff] at hg
      subst hg
      show f (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3) = 0
      apply Subtype.ext
      show cuspEval (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3) = 0
      simp only [cuspEval, map_sub, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_one,
        Matrix.cons_val_zero, T_pow]
      norm_num
    let φ : (MvPolynomial (Fin 2) k ⧸ I) →ₐ[k] R :=
      Ideal.Quotient.liftₐ I f hI_le
    have hsurj : Function.Surjective φ := by
      intro ⟨g, hg⟩
      have hle : R ≤ (cuspEval (k := k)).range := by
        refine Algebra.adjoin_le ?_
        intro z hz
        rcases hz with rfl | rfl
        · exact ⟨MvPolynomial.X 0, by simp [cuspEval, x]⟩
        · exact ⟨MvPolynomial.X 1, by simp [cuspEval, y]⟩
      obtain ⟨P, hP⟩ := hle hg
      refine ⟨Ideal.Quotient.mk I P, Subtype.ext ?_⟩
      change cuspEval P = g
      exact hP
    have hinj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro q hq
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨A, B, hAB⟩ := mod_cusp_decomp P
      have hfP : cuspEval P = 0 := congrArg Subtype.val hq
      have hred : cuspEval (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) A +
          MvPolynomial.X (1 : Fin 2) *
            Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) B) = 0 := by
        have hsub0 : cuspEval (P - (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) A +
            MvPolynomial.X (1 : Fin 2) *
              Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) B)) = 0 :=
          congrArg Subtype.val (hI_le hAB)
        rw [map_sub, hfP, zero_sub, neg_eq_zero] at hsub0
        exact hsub0
      have hAB_eq : Polynomial.aeval (T (R := k) 2) A +
          T 3 * Polynomial.aeval (T (R := k) 2) B = 0 := by
        have hcomp : ∀ Q : Polynomial k,
            cuspEval (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) Q) =
              Polynomial.aeval (T (R := k) 2) Q := fun Q => by
          rw [← Polynomial.aeval_algHom_apply]
          simp [cuspEval]
        rw [map_add, map_mul, hcomp A, hcomp B,
          show cuspEval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) k) = T 3 by
            simp [cuspEval]] at hred
        exact hred
      have hT3_mul : ∀ (g : LaurentPolynomial k) (m : ℤ),
          (T (R := k) 3 * g).coeff m = g.coeff (m - 3) := by
        intro g m
        rw [T, AddMonoidAlgebra.coeff_mul]
        simp_rw [Finsupp.sum]
        by_cases h3 : (3 : ℤ) ∈ (AddMonoidAlgebra.single 3 (1 : k) : LaurentPolynomial k).coeff.support
        · rw [Finset.sum_eq_single 3]
          · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
            by_cases hvm : m - 3 ∈ g.coeff.support
            · rw [Finset.sum_eq_single (m - 3)]
              · simp [one_mul]
              · intro v _ hv; simp [show (3 : ℤ) + v ≠ m by omega]
              · intro h; exact (h hvm).elim
            · rw [Finset.sum_eq_zero]
              · exact (Finsupp.notMem_support_iff.mp hvm).symm
              · intro v hv; simp [show (3 : ℤ) + v ≠ m by intro heq; exact hvm (by rwa [show m - 3 = v by omega])]
          · intro u hu hu3
            simp [hu3.symm]
          · intro h; exact (h h3).elim
        · simp at h3
      have hA0 : A = 0 := by
        ext n
        have hcoeff := congrArg (fun g : LaurentPolynomial k => g.coeff (2 * n : ℤ)) hAB_eq
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_zero,
          Finsupp.zero_apply, aeval_T2_coeff,
          hT3_mul, aeval_T2_coeff, if_pos (by omega), if_neg (by omega), add_zero] at hcoeff
        simpa using hcoeff
      have hB0 : B = 0 := by
        ext n
        have hcoeff := congrArg (fun g : LaurentPolynomial k => g.coeff (2 * n + 3 : ℤ)) hAB_eq
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_zero,
          Finsupp.zero_apply, hA0, map_zero,
          AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, zero_add, hT3_mul,
          aeval_T2_coeff, if_pos (by omega)] at hcoeff
        simpa using hcoeff
      rw [hA0, hB0, map_zero, mul_zero, add_zero, sub_zero] at hAB
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hAB
    exact ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩
  have hy2 : yR ^ 2 = xR ^ 3 := Subtype.ext (by simp [xR, yR, x, y, T_pow])
  have hunit_x : IsUnit (x : LaurentPolynomial k) :=
    isUnit_iff_exists_inv.mpr ⟨T (-2), by dsimp only [x]; rw [← T_add]; simp [T_zero]⟩
  have hunit_y : IsUnit (y : LaurentPolynomial k) :=
    isUnit_iff_exists_inv.mpr ⟨T (-3), by dsimp only [y]; rw [← T_add]; simp [T_zero]⟩
  -- Part 2: Localization.Away xR ≃ₐ[R] k[t, t⁻¹]
  have h2 : Nonempty (Localization.Away xR ≃ₐ[R] LaurentPolynomial k) := by
    let xinv : Localization.Away xR := IsLocalization.Away.invSelf xR
    have hxinv : algebraMap R (Localization.Away xR) xR * xinv = 1 :=
      IsLocalization.Away.mul_invSelf xR
    let t : Localization.Away xR := algebraMap R (Localization.Away xR) yR * xinv
    let ti : Localization.Away xR := t * xinv
    have htti : t * ti = 1 := by
      calc t * ti = algebraMap R (Localization.Away xR) (yR ^ 2) * xinv ^ 3 := by
              simp only [t, ti, map_pow]; ring
        _ = (algebraMap R (Localization.Away xR) xR * xinv) ^ 3 := by
              rw [hy2, map_pow]; ring
        _ = 1 := by rw [hxinv, one_pow]
    let uL : (Localization.Away xR)ˣ := ⟨t, ti, htti, mul_comm t ti ▸ htti⟩
    have hux : (uL : Localization.Away xR) ^ 2 = algebraMap R (Localization.Away xR) xR := by
      calc t ^ 2 = algebraMap R (Localization.Away xR) (yR ^ 2) * xinv ^ 2 := by
              simp only [t, map_pow]; ring
        _ = algebraMap R (Localization.Away xR) xR *
              (algebraMap R (Localization.Away xR) xR * xinv) ^ 2 := by
              rw [hy2, map_pow]; ring
        _ = algebraMap R (Localization.Away xR) xR := by rw [hxinv, one_pow, mul_one]
    have huy : (uL : Localization.Away xR) ^ 3 = algebraMap R (Localization.Away xR) yR := by
      calc t ^ 3 = t * t ^ 2 := by ring
        _ = t * algebraMap R (Localization.Away xR) xR := by rw [hux]
        _ = algebraMap R (Localization.Away xR) yR *
              (algebraMap R (Localization.Away xR) xR * xinv) := by simp only [t]; ring
        _ = algebraMap R (Localization.Away xR) yR := by rw [hxinv, mul_one]
    refine loc_equiv_of_unit xR hunit_x uL hux huy ?_
    set toL : Localization.Away xR →+* LaurentPolynomial k :=
      IsLocalization.Away.lift xR (g := algebraMap R (LaurentPolynomial k)) hunit_x
    have hmul1 : T 2 * toL xinv = 1 := by
      have := congrArg toL hxinv
      rw [map_mul, map_one, IsLocalization.Away.lift_eq xR hunit_x xR] at this
      exact this
    calc toL t = toL (algebraMap R (Localization.Away xR) yR) * toL xinv := map_mul _ _ _
      _ = T 3 * toL xinv := by rw [IsLocalization.Away.lift_eq xR hunit_x yR]; rfl
      _ = T 1 * (T 2 * toL xinv) := by rw [show (3 : ℤ) = 1 + 2 by norm_num, T_add]; ring
      _ = T 1 := by rw [hmul1, mul_one]
  -- Part 3: Localization.Away yR ≃ₐ[R] k[t, t⁻¹]
  have h3 : Nonempty (Localization.Away yR ≃ₐ[R] LaurentPolynomial k) := by
    let yinv : Localization.Away yR := IsLocalization.Away.invSelf yR
    have hyinv : algebraMap R (Localization.Away yR) yR * yinv = 1 :=
      IsLocalization.Away.mul_invSelf yR
    let t : Localization.Away yR := algebraMap R (Localization.Away yR) (xR ^ 2) * yinv
    let ti : Localization.Away yR := algebraMap R (Localization.Away yR) xR * yinv
    have htti : t * ti = 1 := by
      calc t * ti = algebraMap R (Localization.Away yR) (xR ^ 3) * yinv ^ 2 := by
              simp only [t, ti, map_pow]; ring
        _ = (algebraMap R (Localization.Away yR) yR * yinv) ^ 2 := by
              rw [← hy2, map_pow]; ring
        _ = 1 := by rw [hyinv, one_pow]
    let uL : (Localization.Away yR)ˣ := ⟨t, ti, htti, mul_comm t ti ▸ htti⟩
    have hux : (uL : Localization.Away yR) ^ 2 = algebraMap R (Localization.Away yR) xR := by
      calc t ^ 2 = algebraMap R (Localization.Away yR) xR *
              (algebraMap R (Localization.Away yR) (xR ^ 3) * yinv ^ 2) := by
              simp only [t, map_pow]; ring
        _ = algebraMap R (Localization.Away yR) xR *
              (algebraMap R (Localization.Away yR) yR * yinv) ^ 2 := by
              rw [← hy2, map_pow]; ring
        _ = algebraMap R (Localization.Away yR) xR := by rw [hyinv, one_pow, mul_one]
    have huy : (uL : Localization.Away yR) ^ 3 = algebraMap R (Localization.Away yR) yR := by
      calc t ^ 3 = t * t ^ 2 := by ring
        _ = t * algebraMap R (Localization.Away yR) xR := by rw [hux]
        _ = algebraMap R (Localization.Away yR) (xR ^ 3) * yinv := by
              simp only [t, map_pow]; ring
        _ = algebraMap R (Localization.Away yR) yR *
              (algebraMap R (Localization.Away yR) yR * yinv) := by
              rw [← hy2, map_pow]; ring
        _ = algebraMap R (Localization.Away yR) yR := by rw [hyinv, mul_one]
    refine loc_equiv_of_unit yR hunit_y uL hux huy ?_
    set toL : Localization.Away yR →+* LaurentPolynomial k :=
      IsLocalization.Away.lift yR (g := algebraMap R (LaurentPolynomial k)) hunit_y
    have hmul1 : T 3 * toL yinv = 1 := by
      have := congrArg toL hyinv
      rw [map_mul, map_one, IsLocalization.Away.lift_eq yR hunit_y yR] at this
      exact this
    calc toL t = toL (algebraMap R (Localization.Away yR) (xR ^ 2)) * toL yinv := map_mul _ _ _
      _ = T 4 * toL yinv := by
            rw [IsLocalization.Away.lift_eq yR hunit_y (xR ^ 2)]
            simp [xR, x, T_pow]
      _ = T 1 * (T 3 * toL yinv) := by rw [show (4 : ℤ) = 1 + 3 by norm_num, T_add]; ring
      _ = T 1 := by rw [hmul1, mul_one]
  -- Part 4: ¬ Module.Finite R (KaehlerDifferential k (LaurentPolynomial k))
  have h4 : ¬ Module.Finite R (KaehlerDifferential k (LaurentPolynomial k)) := by
    classical
    intro hfin
    obtain ⟨D, hD⟩ := laurent_deriv_exists (k := k)
    let φL : KaehlerDifferential k (LaurentPolynomial k) →ₗ[LaurentPolynomial k]
        LaurentPolynomial k := D.liftKaehlerDifferential
    have hsurj : Function.Surjective φL := by
      intro g
      refine ⟨g • KaehlerDifferential.D k (LaurentPolynomial k) (T 1), ?_⟩
      rw [map_smul, show φL (KaehlerDifferential.D k (LaurentPolynomial k) (T 1)) = 1 from
        (congrFun (congrArg DFunLike.coe D.liftKaehlerDifferential_comp) (T 1)).trans hD,
        smul_eq_mul, mul_one]
    have hfinL : Module.Finite R (LaurentPolynomial k) :=
      Module.Finite.of_surjective (φL.restrictScalars R) hsurj
    obtain ⟨s, hs⟩ := hfinL.fg_top
    let M : ℤ := s.fold min 0 fun g => g.coeff.support.fold min 0 id
    have hmin_s : ∀ g ∈ s, ∀ n : ℤ, n < M → g.coeff n = 0 := by
      intro g hg n hn
      by_contra hne
      have hn_mem : n ∈ g.coeff.support := Finsupp.mem_support_iff.mpr hne
      have hfold_le : ∀ {α : Type} (t : Finset α) (f : α → ℤ) (a : α),
          a ∈ t → t.fold min 0 f ≤ f a := by
        intro α t f a ha
        induction t using Finset.induction_on with
        | empty => simp at ha
        | insert b u hb ih =>
          simp only [Finset.fold_insert hb, min_le_iff]
          rcases Finset.mem_insert.mp ha with rfl | hu
          · exact Or.inl le_rfl
          · exact Or.inr (ih hu)
      have h1 : g.coeff.support.fold min 0 id ≤ n := hfold_le g.coeff.support id n hn_mem
      have h2 : M ≤ g.coeff.support.fold min 0 id :=
        hfold_le s (fun h => h.coeff.support.fold min 0 id) g hg
      omega
    have hspan_zero : ∀ g ∈ Submodule.span R (s : Set (LaurentPolynomial k)),
        ∀ n : ℤ, n < M → g.coeff n = 0 := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem g hg => exact hmin_s g hg
      | zero => intro _ _; simp
      | add a b _ _ ha hb =>
        intro n hn; rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha n hn, hb n hn, add_zero]
      | smul r a _ ha =>
        intro n hn
        change ((r : LaurentPolynomial k) * a).coeff n = 0
        rw [AddMonoidAlgebra.coeff_mul]
        refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
        dsimp only
        split_ifs with huv
        · by_cases hu : u < 0
          · rw [mem_nonneg_of_mem_cuspidal r.2 u hu, zero_mul]
          · have hv : v < M := by omega
            rw [ha v hv, mul_zero]
        · rfl
    have hmem : T (R := k) (M - 1) ∈ Submodule.span R (s : Set (LaurentPolynomial k)) := by
      rw [hs]; trivial
    have hz := hspan_zero _ hmem (M - 1) (by omega)
    rw [T, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hz
    exact one_ne_zero hz
  exact ⟨h1, h2, h3, h4⟩
