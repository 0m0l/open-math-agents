import OMAStatements.S_mo_457472
import Mathlib.Algebra.Module.Injective
import Mathlib.CategoryTheory.Localization.Opposite
import Mathlib.Data.Rat.Floor
import Mathlib.RingTheory.Flat.Localization

universe u v w

open CategoryTheory CategoryTheory.Limits Polynomial

/-! ### Part 1a: Concrete affine elliptic curve ring `ℚ[x, y] / (y^2 - (x^3 - x))` -/

private structure EAff : Type where
  fst : ℚ[X]
  snd : ℚ[X]

private noncomputable def eAffCubic : ℚ[X] := X ^ 3 - X

private theorem eAff_ext {a b : EAff} (h₁ : a.fst = b.fst) (h₂ : a.snd = b.snd) : a = b := by
  cases a; cases b; cases h₁; cases h₂; rfl

private noncomputable instance eAffCommRing : CommRing EAff where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add a b := ⟨a.fst + b.fst, a.snd + b.snd⟩
  neg a := ⟨-a.fst, -a.snd⟩
  sub a b := ⟨a.fst - b.fst, a.snd - b.snd⟩
  nsmul n a := ⟨n • a.fst, n • a.snd⟩
  zsmul n a := ⟨n • a.fst, n • a.snd⟩
  mul a b := ⟨a.fst * b.fst + a.snd * b.snd * eAffCubic, a.fst * b.snd + a.snd * b.fst⟩
  add_assoc a b c := eAff_ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := eAff_ext (zero_add _) (zero_add _)
  add_zero a := eAff_ext (add_zero _) (add_zero _)
  add_comm a b := eAff_ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel a := eAff_ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg a b := eAff_ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero a := eAff_ext (zero_smul ℕ a.fst) (zero_smul ℕ a.snd)
  nsmul_succ n a := eAff_ext (succ_nsmul a.fst n) (succ_nsmul a.snd n)
  zsmul_zero' a := eAff_ext (zero_smul ℤ a.fst) (zero_smul ℤ a.snd)
  zsmul_succ' n a := eAff_ext (SubNegMonoid.zsmul_succ' n a.fst) (SubNegMonoid.zsmul_succ' n a.snd)
  zsmul_neg' n a := eAff_ext (SubNegMonoid.zsmul_neg' n a.fst) (SubNegMonoid.zsmul_neg' n a.snd)
  left_distrib a b c := eAff_ext
    (by show a.fst * (b.fst + c.fst) + a.snd * (b.snd + c.snd) * eAffCubic =
          (a.fst * b.fst + a.snd * b.snd * eAffCubic) +
          (a.fst * c.fst + a.snd * c.snd * eAffCubic); ring)
    (by show a.fst * (b.snd + c.snd) + a.snd * (b.fst + c.fst) =
          (a.fst * b.snd + a.snd * b.fst) + (a.fst * c.snd + a.snd * c.fst); ring)
  right_distrib a b c := eAff_ext
    (by show (a.fst + b.fst) * c.fst + (a.snd + b.snd) * c.snd * eAffCubic =
          (a.fst * c.fst + a.snd * c.snd * eAffCubic) +
          (b.fst * c.fst + b.snd * c.snd * eAffCubic); ring)
    (by show (a.fst + b.fst) * c.snd + (a.snd + b.snd) * c.fst =
          (a.fst * c.snd + a.snd * c.fst) + (b.fst * c.snd + b.snd * c.fst); ring)
  zero_mul a := eAff_ext
    (by show 0 * a.fst + 0 * a.snd * eAffCubic = 0; ring)
    (by show 0 * a.snd + 0 * a.fst = 0; ring)
  mul_zero a := eAff_ext
    (by show a.fst * 0 + a.snd * 0 * eAffCubic = 0; ring)
    (by show a.fst * 0 + a.snd * 0 = 0; ring)
  mul_assoc a b c := eAff_ext
    (by show (a.fst * b.fst + a.snd * b.snd * eAffCubic) * c.fst +
          (a.fst * b.snd + a.snd * b.fst) * c.snd * eAffCubic =
          a.fst * (b.fst * c.fst + b.snd * c.snd * eAffCubic) +
          a.snd * (b.fst * c.snd + b.snd * c.fst) * eAffCubic; ring)
    (by show (a.fst * b.fst + a.snd * b.snd * eAffCubic) * c.snd +
          (a.fst * b.snd + a.snd * b.fst) * c.fst =
          a.fst * (b.fst * c.snd + b.snd * c.fst) +
          a.snd * (b.fst * c.fst + b.snd * c.snd * eAffCubic); ring)
  one_mul a := eAff_ext
    (by show 1 * a.fst + 0 * a.snd * eAffCubic = a.fst; ring)
    (by show 1 * a.snd + 0 * a.fst = a.snd; ring)
  mul_one a := eAff_ext
    (by show a.fst * 1 + a.snd * 0 * eAffCubic = a.fst; ring)
    (by show a.fst * 0 + a.snd * 1 = a.snd; ring)
  mul_comm a b := eAff_ext
    (by show a.fst * b.fst + a.snd * b.snd * eAffCubic =
          b.fst * a.fst + b.snd * a.snd * eAffCubic; ring)
    (by show a.fst * b.snd + a.snd * b.fst = b.fst * a.snd + b.snd * a.fst; ring)

private noncomputable def xE : EAff := ⟨X, 0⟩
private noncomputable def yE : EAff := ⟨0, 1⟩

private theorem eAff_rel : yE ^ 2 = xE ^ 3 - xE := by
  have hy2 : yE ^ 2 = yE * yE := sq yE
  have hx3 : xE ^ 3 = xE * xE * xE := by ring
  rw [hy2, hx3]
  refine eAff_ext ?_ ?_
  · change (0 * 0 + 1 * 1 * eAffCubic : ℚ[X]) =
      ((X * X + 0 * 0 * eAffCubic) * X + (X * 0 + 0 * X) * 0 * eAffCubic) - X
    unfold eAffCubic; ring
  · change (0 * 1 + 1 * 0 : ℚ[X]) =
      ((X * X + 0 * 0 * eAffCubic) * 0 + (X * 0 + 0 * X) * X) - 0
    ring

private noncomputable def eAffNorm (a : EAff) : ℚ[X] :=
  a.fst ^ 2 - a.snd ^ 2 * eAffCubic

private theorem eAffNorm_mul (a b : EAff) : eAffNorm (a * b) = eAffNorm a * eAffNorm b := by
  change (a.fst * b.fst + a.snd * b.snd * eAffCubic) ^ 2 -
      (a.fst * b.snd + a.snd * b.fst) ^ 2 * eAffCubic =
    (a.fst ^ 2 - a.snd ^ 2 * eAffCubic) * (b.fst ^ 2 - b.snd ^ 2 * eAffCubic)
  ring

private theorem eAffCubic_ne_zero : eAffCubic ≠ 0 := by
  intro h
  have h1 : (eAffCubic).eval 2 = 0 := by rw [h, eval_zero]
  have h2 : eAffCubic.eval 2 = ((6 : ℕ) : ℚ) := by
    simp only [eAffCubic, eval_sub, eval_pow, eval_X]; ring
  exact absurd (Nat.cast_eq_zero.mp (h2.symm.trans h1)) (by omega)

private theorem eAffCubic_natDegree : eAffCubic.natDegree = 3 := by
  unfold eAffCubic
  have hlt : (-X : ℚ[X]).natDegree < (X ^ 3 : ℚ[X]).natDegree := by
    rw [natDegree_neg, natDegree_X, natDegree_X_pow]; omega
  rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt hlt]
  exact natDegree_X_pow 3

private theorem eAff_no_common_gen (α c₁ c₂ : EAff)
    (h₁ : c₁ * α = xE) (h₂ : c₂ * α = yE) (h0 : α.fst.eval 0 = 0) : False := by
  have hdvd : eAffNorm α ∣ (X : ℚ[X]) := by
    refine ⟨eAffNorm c₁ * X + eAffNorm c₂, ?_⟩
    have n1 : eAffNorm α * eAffNorm c₁ = X ^ 2 := by
      rw [mul_comm, ← eAffNorm_mul, h₁]
      show X ^ 2 - 0 ^ 2 * eAffCubic = X ^ 2; ring
    have n2 : eAffNorm α * eAffNorm c₂ = -(X ^ 3 - X) := by
      rw [mul_comm, ← eAffNorm_mul, h₂]
      show 0 ^ 2 - 1 ^ 2 * (X ^ 3 - X) = -(X ^ 3 - X); ring
    calc
      (X : ℚ[X]) = X ^ 2 * X + -(X ^ 3 - X) := by ring
      _ = eAffNorm α * eAffNorm c₁ * X + eAffNorm α * eAffNorm c₂ := by rw [n1, n2]
      _ = eAffNorm α * (eAffNorm c₁ * X + eAffNorm c₂) := by ring
  have hne : eAffNorm α ≠ 0 := fun h => X_ne_zero (zero_dvd_iff.mp (h ▸ hdvd))
  have hdeg : (eAffNorm α).natDegree ≤ 1 := by
    calc
      (eAffNorm α).natDegree ≤ (X : ℚ[X]).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd X_ne_zero
      _ = 1 := natDegree_X
  by_cases hg : α.snd = 0
  · have hfn : eAffNorm α = α.fst ^ 2 := by
      show α.fst ^ 2 - α.snd ^ 2 * eAffCubic = α.fst ^ 2; rw [hg]; ring
    have hfne : α.fst ≠ 0 := fun hf => hne (by rw [hfn, hf]; ring)
    have hfdeg : α.fst.natDegree = 0 := by
      rw [hfn, natDegree_pow] at hdeg
      omega
    have hfc : α.fst = C (α.fst.coeff 0) := eq_C_of_natDegree_eq_zero hfdeg
    have hc0 : α.fst.coeff 0 = 0 := by
      rw [hfc, eval_C] at h0
      exact h0
    exact hfne (hfc.trans (by rw [hc0, map_zero]))
  · have hg2 : α.snd ^ 2 ≠ 0 := pow_ne_zero 2 hg
    have hterm_deg : (-(α.snd ^ 2 * eAffCubic)).natDegree = 2 * α.snd.natDegree + 3 := by
      rw [natDegree_neg, natDegree_mul hg2 eAffCubic_ne_zero, natDegree_pow, eAffCubic_natDegree]
    have hge3 : 3 ≤ (eAffNorm α).natDegree := by
      unfold eAffNorm
      rw [sub_eq_add_neg]
      by_cases hf : α.fst = 0
      · rw [hf, zero_pow (by omega), zero_add, hterm_deg]
        omega
      · have hf_deg : (α.fst ^ 2).natDegree = 2 * α.fst.natDegree := natDegree_pow α.fst 2
        rcases lt_or_gt_of_ne (show (α.fst ^ 2).natDegree ≠ (-(α.snd ^ 2 * eAffCubic)).natDegree by
            omega) with hlt | hgt
        · rw [natDegree_add_eq_right_of_natDegree_lt hlt]
          omega
        · rw [natDegree_add_eq_left_of_natDegree_lt hgt]
          omega
    omega

/-! ### Part 1b: Elliptic-curve product ring `R₀` and filtered localization system in `Type u` -/

private abbrev BasePoly : Type u :=
  MvPolynomial (ULift.{u} (ℕ × Bool)) (ULift.{u} ℚ)

private noncomputable def xVar (m : ℕ) : BasePoly.{u} :=
  MvPolynomial.X (ULift.up (m, false))

private noncomputable def yVar (m : ℕ) : BasePoly.{u} :=
  MvPolynomial.X (ULift.up (m, true))

private noncomputable def baseIdeal : Ideal BasePoly.{u} :=
  Ideal.span (Set.range (fun m : ℕ => yVar.{u} m ^ 2 - (xVar.{u} m ^ 3 - xVar.{u} m)))

private def BaseRing : Type u :=
  BasePoly.{u} ⧸ baseIdeal.{u}

private noncomputable instance baseRingCommRing : CommRing BaseRing.{u} :=
  Ideal.Quotient.commRing baseIdeal.{u}

private noncomputable def xBar (m : ℕ) : BaseRing.{u} :=
  Ideal.Quotient.mk baseIdeal.{u} (xVar.{u} m)

private noncomputable def yBar (m : ℕ) : BaseRing.{u} :=
  Ideal.Quotient.mk baseIdeal.{u} (yVar.{u} m)

private theorem baseRing_rel (m : ℕ) : yBar.{u} m ^ 2 = xBar.{u} m ^ 3 - xBar.{u} m := by
  rw [sub_eq_zero.symm]
  change Ideal.Quotient.mk baseIdeal.{u} (yVar.{u} m ^ 2 - (xVar.{u} m ^ 3 - xVar.{u} m)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨m, rfl⟩

private noncomputable def prodX : ℕ → BaseRing.{u}
  | 0 => 1
  | n + 1 => prodX n * xBar.{u} n

private theorem prodX_dvd_of_le {n m : ℕ} (h : n ≤ m) : prodX.{u} n ∣ prodX.{u} m := by
  induction h with
  | refl => exact dvd_refl _
  | @step k _ ih => exact dvd_mul_of_dvd_left ih _

private theorem xBar_dvd_prodX {m n : ℕ} (h : m < n) : xBar.{u} m ∣ prodX.{u} n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · exact dvd_mul_of_dvd_left (ih hlt) _
    · exact dvd_mul_left _ _

private abbrev StageRing (n : ℕ) : Type u :=
  Localization.Away (prodX.{u} n)

private noncomputable def allXSubmonoid : Submonoid BaseRing.{u} :=
  Submonoid.closure (Set.range xBar.{u})

private abbrev LimitRing : Type u :=
  Localization allXSubmonoid.{u}

private theorem xBar_mem_allX (m : ℕ) : xBar.{u} m ∈ allXSubmonoid.{u} :=
  Submonoid.subset_closure ⟨m, rfl⟩

private theorem prodX_mem_allX (n : ℕ) : prodX.{u} n ∈ allXSubmonoid.{u} := by
  induction n with
  | zero => exact allXSubmonoid.{u}.one_mem
  | succ k ih => exact allXSubmonoid.{u}.mul_mem ih (xBar_mem_allX.{u} k)

private theorem isUnit_stageMap {n m : ℕ} (h : n ≤ m) :
    IsUnit (algebraMap BaseRing.{u} (StageRing.{u} m) (prodX.{u} n)) := by
  rcases prodX_dvd_of_le.{u} h with ⟨c, hc⟩
  have hu : IsUnit (algebraMap BaseRing.{u} (StageRing.{u} m) (prodX.{u} m)) :=
    IsLocalization.Away.algebraMap_isUnit (prodX.{u} m)
  have heq : algebraMap BaseRing.{u} (StageRing.{u} m) (prodX.{u} m) =
      algebraMap BaseRing.{u} (StageRing.{u} m) (prodX.{u} n) *
        algebraMap BaseRing.{u} (StageRing.{u} m) c :=
    (congrArg (algebraMap BaseRing.{u} (StageRing.{u} m)) hc).trans (map_mul _ _ _)
  rw [heq] at hu
  exact isUnit_of_mul_isUnit_left hu

private noncomputable def stageHom {n m : ℕ} (h : n ≤ m) : StageRing.{u} n →+* StageRing.{u} m :=
  IsLocalization.Away.lift (prodX.{u} n) (isUnit_stageMap.{u} h)

private theorem stageHom_algebraMap {n m : ℕ} (h : n ≤ m) (r : BaseRing.{u}) :
    stageHom.{u} h (algebraMap BaseRing.{u} (StageRing.{u} n) r) =
      algebraMap BaseRing.{u} (StageRing.{u} m) r :=
  IsLocalization.Away.lift_eq (prodX.{u} n) (isUnit_stageMap.{u} h) r

private theorem stageHom_id (n : ℕ) : stageHom.{u} (le_refl n) = RingHom.id (StageRing.{u} n) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (prodX.{u} n))
  ext r
  exact stageHom_algebraMap.{u} (le_refl n) r

private theorem stageHom_comp {n m l : ℕ} (h₁ : n ≤ m) (h₂ : m ≤ l) :
    (stageHom.{u} h₂).comp (stageHom.{u} h₁) = stageHom.{u} (le_trans h₁ h₂) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (prodX.{u} n))
  ext r
  change stageHom.{u} h₂ (stageHom.{u} h₁ (algebraMap BaseRing.{u} (StageRing.{u} n) r)) =
    stageHom.{u} (le_trans h₁ h₂) (algebraMap BaseRing.{u} (StageRing.{u} n) r)
  rw [stageHom_algebraMap, stageHom_algebraMap, stageHom_algebraMap]

private noncomputable def toLimitHom (n : ℕ) : StageRing.{u} n →+* LimitRing.{u} :=
  IsLocalization.Away.lift (prodX.{u} n)
    (IsLocalization.map_units LimitRing.{u} ⟨prodX.{u} n, prodX_mem_allX.{u} n⟩)

private theorem toLimitHom_algebraMap (n : ℕ) (r : BaseRing.{u}) :
    toLimitHom.{u} n (algebraMap BaseRing.{u} (StageRing.{u} n) r) =
      algebraMap BaseRing.{u} LimitRing.{u} r :=
  IsLocalization.Away.lift_eq (prodX.{u} n) _ r

private theorem toLimitHom_comp {n m : ℕ} (h : n ≤ m) :
    (toLimitHom.{u} m).comp (stageHom.{u} h) = toLimitHom.{u} n := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (prodX.{u} n))
  ext r
  change toLimitHom.{u} m (stageHom.{u} h (algebraMap BaseRing.{u} (StageRing.{u} n) r)) =
    toLimitHom.{u} n (algebraMap BaseRing.{u} (StageRing.{u} n) r)
  rw [stageHom_algebraMap, toLimitHom_algebraMap, toLimitHom_algebraMap]

/-- Every transition map `stageHom h` realizes `StageRing m` as a localization of `StageRing n`,
hence is flat. -/
private theorem stageHom_flat {n m : ℕ} (h : n ≤ m) :
    @Module.Flat (StageRing.{u} n) (StageRing.{u} m) _ _
      (RingHom.toAlgebra (stageHom.{u} h)).toModule := by
  let _ : Algebra (StageRing.{u} n) (StageRing.{u} m) := RingHom.toAlgebra (stageHom.{u} h)
  let M : Submonoid (StageRing.{u} n) :=
    Submonoid.powers (algebraMap BaseRing.{u} (StageRing.{u} n) (prodX.{u} m))
  have hloc : IsLocalization M (StageRing.{u} m) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, k, rfl⟩
      change IsUnit (stageHom.{u} h (algebraMap BaseRing.{u} (StageRing.{u} n) (prodX.{u} m) ^ k))
      rw [map_pow, stageHom_algebraMap]
      exact (IsLocalization.Away.algebraMap_isUnit (prodX.{u} m)).pow k
    · intro z
      rcases IsLocalization.Away.surj (prodX.{u} m) z with ⟨k, r, hr⟩
      refine ⟨(algebraMap BaseRing.{u} (StageRing.{u} n) r,
        ⟨algebraMap BaseRing.{u} (StageRing.{u} n) (prodX.{u} m) ^ k, k, rfl⟩), ?_⟩
      change z * stageHom.{u} h (algebraMap BaseRing.{u} (StageRing.{u} n) (prodX.{u} m) ^ k) =
        stageHom.{u} h (algebraMap BaseRing.{u} (StageRing.{u} n) r)
      rw [map_pow, stageHom_algebraMap, stageHom_algebraMap]
      exact hr
    · intro a b hab
      change stageHom.{u} h a = stageHom.{u} h b at hab
      rcases IsLocalization.Away.surj (prodX.{u} n) a with ⟨ka, ra, hra⟩
      rcases IsLocalization.Away.surj (prodX.{u} n) b with ⟨kb, rb, hrb⟩
      let pn := algebraMap BaseRing.{u} (StageRing.{u} n) (prodX.{u} n)
      have h1 : stageHom.{u} h (algebraMap BaseRing.{u} (StageRing.{u} n)
          (ra * prodX.{u} n ^ kb)) =
          stageHom.{u} h (algebraMap BaseRing.{u} (StageRing.{u} n)
          (rb * prodX.{u} n ^ ka)) := by
        calc
          _ = stageHom.{u} h (algebraMap BaseRing.{u} (StageRing.{u} n) ra) *
              stageHom.{u} h (pn ^ kb) := by rw [map_mul, map_pow, map_mul]
          _ = stageHom.{u} h (a * pn ^ ka) * stageHom.{u} h (pn ^ kb) := by rw [← hra]
          _ = stageHom.{u} h (b * pn ^ kb) * stageHom.{u} h (pn ^ ka) := by
            simp only [map_mul, hab]; ring
          _ = stageHom.{u} h (algebraMap BaseRing.{u} (StageRing.{u} n) rb) *
              stageHom.{u} h (pn ^ ka) := by rw [hrb]
          _ = _ := by rw [← map_mul, ← map_pow, ← map_mul]
      rw [stageHom_algebraMap, stageHom_algebraMap] at h1
      rcases IsLocalization.Away.exists_of_eq (prodX.{u} m) h1 with ⟨k, hk⟩
      refine ⟨⟨algebraMap BaseRing.{u} (StageRing.{u} n) (prodX.{u} m) ^ k, k, rfl⟩, ?_⟩
      have hu : IsUnit (pn ^ ka * pn ^ kb) :=
        ((IsLocalization.Away.algebraMap_isUnit (prodX.{u} n)).pow ka).mul
          ((IsLocalization.Away.algebraMap_isUnit (prodX.{u} n)).pow kb)
      apply hu.mul_right_cancel
      have hmap := congrArg (algebraMap BaseRing.{u} (StageRing.{u} n)) hk
      simp only [map_mul, map_pow] at hmap
      calc
        _ = (a * pn ^ ka) * pn ^ kb *
            algebraMap BaseRing.{u} (StageRing.{u} n) (prodX.{u} m) ^ k := by ring
        _ = algebraMap BaseRing.{u} (StageRing.{u} n) (prodX.{u} m) ^ k *
            (algebraMap BaseRing.{u} (StageRing.{u} n) ra * pn ^ kb) := by rw [hra]; ring
        _ = algebraMap BaseRing.{u} (StageRing.{u} n) (prodX.{u} m) ^ k *
            (algebraMap BaseRing.{u} (StageRing.{u} n) rb * pn ^ ka) := hmap
        _ = (b * pn ^ kb) * pn ^ ka *
            algebraMap BaseRing.{u} (StageRing.{u} n) (prodX.{u} m) ^ k := by rw [← hrb]; ring
        _ = _ := by ring
  exact IsLocalization.flat (StageRing.{u} m) M

/-- Every colimit leg `toLimitHom n` realizes `LimitRing` as a localization of `StageRing n`,
hence is flat. -/
private theorem toLimitHom_flat (n : ℕ) :
    @Module.Flat (StageRing.{u} n) LimitRing.{u} _ _
      (RingHom.toAlgebra (toLimitHom.{u} n)).toModule := by
  let _ : Algebra (StageRing.{u} n) LimitRing.{u} := RingHom.toAlgebra (toLimitHom.{u} n)
  let M : Submonoid (StageRing.{u} n) :=
    allXSubmonoid.{u}.map (algebraMap BaseRing.{u} (StageRing.{u} n))
  have hloc : IsLocalization M LimitRing.{u} := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, s, hs, rfl⟩
      change IsUnit (toLimitHom.{u} n (algebraMap BaseRing.{u} (StageRing.{u} n) s))
      rw [toLimitHom_algebraMap]
      exact IsLocalization.map_units LimitRing.{u} ⟨s, hs⟩
    · intro z
      rcases IsLocalization.surj allXSubmonoid.{u} z with ⟨⟨r, s⟩, hr⟩
      refine ⟨(algebraMap BaseRing.{u} (StageRing.{u} n) r,
        ⟨algebraMap BaseRing.{u} (StageRing.{u} n) s.1, s.1, s.2, rfl⟩), ?_⟩
      change z * toLimitHom.{u} n (algebraMap BaseRing.{u} (StageRing.{u} n) s.1) =
        toLimitHom.{u} n (algebraMap BaseRing.{u} (StageRing.{u} n) r)
      rw [toLimitHom_algebraMap, toLimitHom_algebraMap]
      exact hr
    · intro a b hab
      change toLimitHom.{u} n a = toLimitHom.{u} n b at hab
      rcases IsLocalization.Away.surj (prodX.{u} n) a with ⟨ka, ra, hra⟩
      rcases IsLocalization.Away.surj (prodX.{u} n) b with ⟨kb, rb, hrb⟩
      let pn := algebraMap BaseRing.{u} (StageRing.{u} n) (prodX.{u} n)
      have h1 : algebraMap BaseRing.{u} LimitRing.{u} (ra * prodX.{u} n ^ kb) =
          algebraMap BaseRing.{u} LimitRing.{u} (rb * prodX.{u} n ^ ka) := by
        rw [← toLimitHom_algebraMap n, ← toLimitHom_algebraMap n]
        calc
          _ = toLimitHom.{u} n (a * pn ^ ka) * toLimitHom.{u} n (pn ^ kb) := by
            rw [map_mul, map_pow, map_mul, ← hra]
          _ = toLimitHom.{u} n (b * pn ^ kb) * toLimitHom.{u} n (pn ^ ka) := by
            simp only [map_mul, hab]; ring
          _ = _ := by rw [hrb, ← map_mul, ← map_pow, ← map_mul]
      rcases IsLocalization.exists_of_eq (M := allXSubmonoid.{u}) h1 with ⟨c, hc⟩
      refine ⟨⟨algebraMap BaseRing.{u} (StageRing.{u} n) c.1, c.1, c.2, rfl⟩, ?_⟩
      have hu : IsUnit (pn ^ ka * pn ^ kb) :=
        ((IsLocalization.Away.algebraMap_isUnit (prodX.{u} n)).pow ka).mul
          ((IsLocalization.Away.algebraMap_isUnit (prodX.{u} n)).pow kb)
      apply hu.mul_right_cancel
      have hmap := congrArg (algebraMap BaseRing.{u} (StageRing.{u} n)) hc
      simp only [map_mul, map_pow] at hmap
      calc
        _ = algebraMap BaseRing.{u} (StageRing.{u} n) c.1 *
            ((a * pn ^ ka) * pn ^ kb) := by ring
        _ = algebraMap BaseRing.{u} (StageRing.{u} n) c.1 *
            (algebraMap BaseRing.{u} (StageRing.{u} n) ra * pn ^ kb) := by rw [hra]
        _ = algebraMap BaseRing.{u} (StageRing.{u} n) c.1 *
            (algebraMap BaseRing.{u} (StageRing.{u} n) rb * pn ^ ka) := hmap
        _ = algebraMap BaseRing.{u} (StageRing.{u} n) c.1 *
            ((b * pn ^ kb) * pn ^ ka) := by rw [← hrb]
        _ = _ := by ring
  exact IsLocalization.flat LimitRing.{u} M

/-! ### Part 1c: Filtered index category in `Type v`, `Category.{w}` and colimit proof -/

private structure NatIdx : Type v where
  val : ℕ

private instance natIdxCategory : Category.{w} NatIdx.{v} where
  Hom a b := ULift.{w} (PLift (a.val ≤ b.val))
  id a := ⟨⟨le_refl a.val⟩⟩
  comp f g := ⟨⟨le_trans f.down.down g.down.down⟩⟩

private instance natIdxNonempty : IsFilteredOrEmpty NatIdx.{v} where
  cocone_objs a b := ⟨⟨max a.val b.val⟩, ⟨⟨le_max_left _ _⟩⟩, ⟨⟨le_max_right _ _⟩⟩, trivial⟩
  cocone_maps {_ b} _ _ := ⟨b, ⟨⟨le_refl b.val⟩⟩, rfl⟩

private instance natIdxFiltered : IsFiltered NatIdx.{v} where
  nonempty := ⟨⟨0⟩⟩

private noncomputable def ringDiagram : NatIdx.{v} ⥤ CommRingCat.{u} where
  obj a := CommRingCat.of (StageRing.{u} a.val)
  map f := CommRingCat.ofHom (stageHom.{u} f.down.down)
  map_id a := CommRingCat.hom_ext (stageHom_id.{u} a.val)
  map_comp f g := CommRingCat.hom_ext (stageHom_comp.{u} f.down.down g.down.down).symm

private noncomputable def ringCocone : Cocone ringDiagram.{u, v, w} where
  pt := CommRingCat.of LimitRing.{u}
  ι :=
    { app := fun a => CommRingCat.ofHom (toLimitHom.{u} a.val)
      naturality := fun _ _ f =>
        (CommRingCat.hom_ext (toLimitHom_comp.{u} f.down.down)).trans (Category.comp_id _).symm }

private theorem allX_dvd_prodX_pow {s : BaseRing.{u}} (hs : s ∈ allXSubmonoid.{u}) :
    ∃ (n k : ℕ), s ∣ prodX.{u} n ^ k := by
  refine Submonoid.closure_induction (fun x hx => ?_) ⟨0, 0, dvd_refl 1⟩
    (fun x y _ _ ⟨n₁, k₁, h₁⟩ ⟨n₂, k₂, h₂⟩ => ?_) hs
  · rcases hx with ⟨m, rfl⟩
    exact ⟨m + 1, 1, by rw [pow_one]; exact xBar_dvd_prodX.{u} (Nat.lt_succ_self m)⟩
  · refine ⟨max n₁ n₂, k₁ + k₂, ?_⟩
    rw [pow_add]
    exact mul_dvd_mul
      (dvd_trans h₁ (pow_dvd_pow_of_dvd (prodX_dvd_of_le.{u} (le_max_left _ _)) k₁))
      (dvd_trans h₂ (pow_dvd_pow_of_dvd (prodX_dvd_of_le.{u} (le_max_right _ _)) k₂))

private noncomputable def ringCoconeIsColimit : IsColimit ringCocone.{u, v, w} where
  desc t :=
    CommRingCat.ofHom
      (IsLocalization.lift (M := allXSubmonoid.{u})
        (g := (t.ι.app ⟨0⟩).hom.comp (algebraMap BaseRing.{u} (StageRing.{u} 0)))
        (by
          rintro ⟨s, hs⟩
          rcases allX_dvd_prodX_pow.{u} hs with ⟨n, k, d, hd⟩
          have h0n : ∀ z : StageRing.{u} 0,
              (t.ι.app ⟨0⟩).hom z = (t.ι.app ⟨n⟩).hom (stageHom.{u} (Nat.zero_le n) z) :=
            fun z => congrArg (fun ψ : ringDiagram.{u, v, w}.obj ⟨0⟩ ⟶ t.pt => ψ.hom z)
              (t.w ⟨⟨Nat.zero_le n⟩⟩).symm
          let f0 : BaseRing.{u} →+* t.pt :=
            (t.ι.app ⟨0⟩).hom.comp (algebraMap BaseRing.{u} (StageRing.{u} 0))
          have hu : IsUnit (f0 (prodX.{u} n ^ k)) := by
            change IsUnit ((t.ι.app ⟨0⟩).hom
              (algebraMap BaseRing.{u} (StageRing.{u} 0) (prodX.{u} n ^ k)))
            rw [h0n, stageHom_algebraMap, map_pow]
            have hun : IsUnit (algebraMap BaseRing.{u} (StageRing.{u} n) (prodX.{u} n)) :=
              IsLocalization.Away.algebraMap_isUnit (prodX.{u} n)
            exact (hun.pow k).map (t.ι.app ⟨n⟩).hom
          rw [hd, map_mul] at hu
          exact isUnit_of_mul_isUnit_left hu))
  fac t a := by
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (R := BaseRing.{u}) (Submonoid.powers (prodX.{u} a.val))
      (S := StageRing.{u} a.val)
    refine RingHom.ext fun r => ?_
    change IsLocalization.lift _ (toLimitHom.{u} a.val
        (algebraMap BaseRing.{u} (StageRing.{u} a.val) r)) =
      (t.ι.app a).hom (algebraMap BaseRing.{u} (StageRing.{u} a.val) r)
    rw [toLimitHom_algebraMap, IsLocalization.lift_eq]
    have h0a : (t.ι.app ⟨0⟩).hom (algebraMap BaseRing.{u} (StageRing.{u} 0) r) =
        (t.ι.app a).hom (stageHom.{u} (Nat.zero_le a.val)
          (algebraMap BaseRing.{u} (StageRing.{u} 0) r)) :=
      congrArg (fun ψ : ringDiagram.{u, v, w}.obj ⟨0⟩ ⟶ t.pt =>
        ψ.hom (algebraMap BaseRing.{u} (StageRing.{u} 0) r))
        (t.w ⟨⟨Nat.zero_le a.val⟩⟩).symm
    exact h0a.trans (congrArg (t.ι.app a).hom (stageHom_algebraMap.{u} (Nat.zero_le a.val) r))
  uniq t f hf := by
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (R := BaseRing.{u}) allXSubmonoid.{u} (S := LimitRing.{u})
    refine RingHom.ext fun r => ?_
    change f.hom (algebraMap BaseRing.{u} LimitRing.{u} r) =
      IsLocalization.lift _ (algebraMap BaseRing.{u} LimitRing.{u} r)
    rw [IsLocalization.lift_eq, ← toLimitHom_algebraMap 0 r, ← hf ⟨0⟩]
    rfl

/-! ### Part 1d: The `2 × 2` idempotents `E_m`, splitting over `LimitRing`,
  non-splitting on `k_N` -/

private def idempEnd {R : Type u} [CommRing R] (x y : R) : (Bool → R) →ₗ[R] (Bool → R) where
  toFun v b :=
    match b with
    | false => x ^ 2 * v false - y * v true
    | true => x * y * v false + (1 - x ^ 2) * v true
  map_add' v w := funext fun b => by
    cases b
    · show x ^ 2 * (v false + w false) - y * (v true + w true) =
        (x ^ 2 * v false - y * v true) + (x ^ 2 * w false - y * w true); ring
    · show x * y * (v false + w false) + (1 - x ^ 2) * (v true + w true) =
        (x * y * v false + (1 - x ^ 2) * v true) + (x * y * w false + (1 - x ^ 2) * w true); ring
  map_smul' r v := funext fun b => by
    cases b
    · show x ^ 2 * (r * v false) - y * (r * v true) = r * (x ^ 2 * v false - y * v true); ring
    · show x * y * (r * v false) + (1 - x ^ 2) * (r * v true) =
        r * (x * y * v false + (1 - x ^ 2) * v true); ring

private theorem idempEnd_idem {R : Type u} [CommRing R] {x y : R} (h : y ^ 2 = x ^ 3 - x)
    (v : Bool → R) :
    idempEnd x y (idempEnd x y v) = idempEnd x y v := by
  funext b
  cases b
  · change x ^ 2 * (x ^ 2 * v false - y * v true) -
        y * (x * y * v false + (1 - x ^ 2) * v true) =
      x ^ 2 * v false - y * v true
    calc
      x ^ 2 * (x ^ 2 * v false - y * v true) -
          y * (x * y * v false + (1 - x ^ 2) * v true) =
          (x ^ 4 - x * y ^ 2) * v false - y * v true := by ring
      _ = (x ^ 4 - x * (x ^ 3 - x)) * v false - y * v true := by rw [h]
      _ = x ^ 2 * v false - y * v true := by ring
  · change x * y * (x ^ 2 * v false - y * v true) +
        (1 - x ^ 2) * (x * y * v false + (1 - x ^ 2) * v true) =
      x * y * v false + (1 - x ^ 2) * v true
    calc
      x * y * (x ^ 2 * v false - y * v true) +
          (1 - x ^ 2) * (x * y * v false + (1 - x ^ 2) * v true) =
          x * y * v false + (-x * y ^ 2 + (1 - x ^ 2) ^ 2) * v true := by ring
      _ = x * y * v false + (-x * (x ^ 3 - x) + (1 - x ^ 2) ^ 2) * v true := by rw [h]
      _ = x * y * v false + (1 - x ^ 2) * v true := by ring

private def pairVec {R : Type u} (a b : R) : Bool → R
  | false => a
  | true => b

private theorem idempEnd_xy {R : Type u} [CommRing R] {x y : R} (h : y ^ 2 = x ^ 3 - x) :
    idempEnd x y (pairVec x y) = pairVec x y := by
  funext b
  cases b
  · change x ^ 2 * x - y * y = x
    calc
      x ^ 2 * x - y * y = x ^ 3 - y ^ 2 := by ring
      _ = x ^ 3 - (x ^ 3 - x) := by rw [h]
      _ = x := by ring
  · change x * y * x + (1 - x ^ 2) * y = y
    ring

private theorem idempEnd_rel {R : Type u} [CommRing R] {x y : R} (h : y ^ 2 = x ^ 3 - x)
    (v : Bool → R) :
    x * (idempEnd x y v true) = y * (idempEnd x y v false) := by
  change x * (x * y * v false + (1 - x ^ 2) * v true) =
    y * (x ^ 2 * v false - y * v true)
  calc
    x * (x * y * v false + (1 - x ^ 2) * v true) =
        x ^ 2 * y * v false - (x ^ 3 - x) * v true := by ring
    _ = x ^ 2 * y * v false - y ^ 2 * v true := by rw [h]
    _ = y * (x ^ 2 * v false - y * v true) := by ring

/-- When `x` is a unit (as holds for all `m` over `LimitRing`), `range (idempEnd x y)` is free of
rank `1`. -/
private noncomputable def idempRangeEquivOfUnit {R : Type u} [CommRing R] {x y : R}
    (h : y ^ 2 = x ^ 3 - x) (u : Rˣ) (hu : (u : R) = x) :
    R ≃ₗ[R] LinearMap.range (idempEnd x y) where
  toFun r :=
    ⟨r • pairVec x y, r • pairVec x y, by rw [map_smul, idempEnd_xy h]⟩
  map_add' r₁ r₂ := Subtype.ext (add_smul r₁ r₂ _)
  map_smul' r₁ r₂ := Subtype.ext (mul_smul r₁ r₂ _)
  invFun w := ↑u⁻¹ * w.1 false
  left_inv r := by
    change ↑u⁻¹ * (r * x) = r
    rw [← hu, ← mul_assoc, mul_comm (↑u⁻¹ : R) r, mul_assoc, Units.inv_mul, mul_one]
  right_inv w := by
    rcases w with ⟨_, ⟨v, rfl⟩⟩
    apply Subtype.ext
    funext b
    cases b
    · change ↑u⁻¹ * idempEnd x y v false * x = idempEnd x y v false
      rw [← hu, mul_right_comm, Units.inv_mul, one_mul]
    · change ↑u⁻¹ * idempEnd x y v false * y = idempEnd x y v true
      rw [mul_assoc, mul_comm (idempEnd x y v false) y, ← idempEnd_rel h v, ← hu,
        ← mul_assoc, Units.inv_mul, one_mul]

/-- Specialization `StageRing N →+* EAff` sending `(x_N, y_N) ↦ (xE, yE)` and `(x_m, y_m) ↦ (-1, 0)`
for `m ≠ N`. -/
private noncomputable def specBase (N : ℕ) : BaseRing.{u} →+* EAff :=
  let polyHom : BasePoly.{u} →+* EAff :=
    MvPolynomial.eval₂Hom
      { toFun := fun q => ⟨C q.down, 0⟩
        map_zero' := eAff_ext C_0 rfl
        map_one' := eAff_ext C_1 rfl
        map_add' := fun a b => eAff_ext (map_add C a.down b.down) (add_zero 0).symm
        map_mul' := fun a b =>
          eAff_ext
            ((map_mul C a.down b.down).trans
              (by change C a.down * C b.down = C a.down * C b.down + 0 * 0 * eAffCubic; ring))
            (by change (0 : ℚ[X]) = C a.down * 0 + 0 * C b.down; ring) }
      (fun v =>
        if v.down.1 = N then
          (if v.down.2 then yE else xE)
        else
          (if v.down.2 then (0 : EAff) else (-1 : EAff)))
  Ideal.Quotient.lift baseIdeal.{u} polyHom (by
    intro p hp
    refine Submodule.span_induction (fun z hz => ?_) (map_zero polyHom)
      (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun a b _ hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]) hp
    rcases hz with ⟨m, rfl⟩
    simp only [polyHom, xVar, yVar, map_sub, map_pow, MvPolynomial.eval₂Hom_X']
    by_cases hm : m = N
    · rw [if_pos hm, if_pos hm]; exact sub_eq_zero.mpr eAff_rel
    · rw [if_neg hm, if_neg hm]
      show (0 : EAff) ^ 2 - ((-1 : EAff) ^ 3 - (-1 : EAff)) = 0; ring)

private theorem specBase_isUnit_prodX (N : ℕ) : IsUnit (specBase.{u} N (prodX.{u} N)) := by
  have hprod : ∀ k : ℕ, k ≤ N → specBase.{u} N (prodX.{u} k) = (-1 : EAff) ^ k := by
    intro k hk
    induction k with
    | zero => exact map_one (specBase.{u} N)
    | succ j ih =>
      have hjN : j ≠ N := by omega
      have hxj : specBase.{u} N (xBar.{u} j) = -1 :=
        (Ideal.Quotient.lift_mk baseIdeal.{u} _ _).trans
          (by simp only [xVar, MvPolynomial.eval₂Hom_X', if_neg hjN]; rfl)
      rw [prodX, map_mul, ih (Nat.le_of_succ_le hk), hxj, pow_succ]
  rw [hprod N (le_refl N)]
  exact (IsUnit.neg isUnit_one).pow N

private noncomputable def specStage (N : ℕ) : StageRing.{u} N →+* EAff :=
  IsLocalization.Away.lift (prodX.{u} N) (specBase_isUnit_prodX.{u} N)

private theorem specStage_xN (N : ℕ) :
    specStage.{u} N (algebraMap BaseRing.{u} (StageRing.{u} N) (xBar.{u} N)) = xE :=
  (IsLocalization.Away.lift_eq (prodX.{u} N) (specBase_isUnit_prodX.{u} N) (xBar.{u} N)).trans
    ((Ideal.Quotient.lift_mk baseIdeal.{u} _ _).trans
      (by simp only [xVar, MvPolynomial.eval₂Hom_X']; rfl))

private theorem specStage_yN (N : ℕ) :
    specStage.{u} N (algebraMap BaseRing.{u} (StageRing.{u} N) (yBar.{u} N)) = yE :=
  (IsLocalization.Away.lift_eq (prodX.{u} N) (specBase_isUnit_prodX.{u} N) (yBar.{u} N)).trans
    ((Ideal.Quotient.lift_mk baseIdeal.{u} _ _).trans
      (by simp only [yVar, MvPolynomial.eval₂Hom_X']; rfl))

/-- For every `N : ℕ`, `range (idempEnd x_N y_N)` over `StageRing N` is NOT free of rank `1`. -/
private theorem stage_idemp_not_rank_one (N : ℕ)
    (e : StageRing.{u} N ≃ₗ[StageRing.{u} N]
      LinearMap.range
        (idempEnd (algebraMap BaseRing.{u} (StageRing.{u} N) (xBar.{u} N))
          (algebraMap BaseRing.{u} (StageRing.{u} N) (yBar.{u} N)))) : False := by
  let xN := algebraMap BaseRing.{u} (StageRing.{u} N) (xBar.{u} N)
  let yN := algebraMap BaseRing.{u} (StageRing.{u} N) (yBar.{u} N)
  have hrel : yN ^ 2 = xN ^ 3 - xN := by
    simp only [xN, yN, ← map_pow, ← map_sub, baseRing_rel]
  let φ := specStage.{u} N
  have hφx : φ xN = xE := specStage_xN.{u} N
  have hφy : φ yN = yE := specStage_yN.{u} N
  let gen := e 1
  have hgen_idem : idempEnd xN yN gen.1 = gen.1 := by
    rcases gen.2 with ⟨v, hv⟩
    rw [← hv, idempEnd_idem hrel]
  have hdiv : ∀ w : LinearMap.range (idempEnd xN yN),
      φ (e.symm w) * φ (gen.1 false) = φ (w.1 false) := by
    intro w
    have hw : (e.symm w) • gen = w := by
      change (e.symm w) • e 1 = w
      rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply]
    have hw0 : e.symm w * gen.1 false = w.1 false := congrFun (congrArg Subtype.val hw) false
    rw [← map_mul, hw0]
  let w₁ : LinearMap.range (idempEnd xN yN) :=
    ⟨pairVec xN yN, pairVec xN yN, idempEnd_xy hrel⟩
  let w₂ : LinearMap.range (idempEnd xN yN) :=
    ⟨idempEnd xN yN (pairVec 0 (-1)), pairVec 0 (-1), rfl⟩
  have hw₁ : φ (e.symm w₁) * φ (gen.1 false) = xE := (hdiv w₁).trans hφx
  have hw₂ : φ (e.symm w₂) * φ (gen.1 false) = yE := by
    refine (hdiv w₂).trans ?_
    have hw2f : w₂.1 false = yN := by
      change xN ^ 2 * 0 - yN * (-1) = yN
      ring
    rw [hw2f, hφy]
  have h0 : (φ (gen.1 false)).fst.eval 0 = 0 := by
    have h0eq : gen.1 false = xN ^ 2 * gen.1 false - yN * gen.1 true :=
      (congrFun hgen_idem false).symm
    have hφ0 : φ (gen.1 false) = xE * xE * φ (gen.1 false) - yE * φ (gen.1 true) := by
      conv_lhs => rw [h0eq]
      rw [sq, map_sub, map_mul, map_mul, map_mul, hφx, hφy]
    have hfst : (φ (gen.1 false)).fst =
        (X * X + 0 * 0 * eAffCubic) * (φ (gen.1 false)).fst +
          (X * 0 + 0 * X) * (φ (gen.1 false)).snd * eAffCubic -
        (0 * (φ (gen.1 true)).fst + 1 * (φ (gen.1 true)).snd * eAffCubic) :=
      congrArg EAff.fst hφ0
    rw [hfst]
    simp only [eAffCubic, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_zero, eval_one]
    ring
  exact eAff_no_common_gen (φ (gen.1 false)) (φ (e.symm w₁)) (φ (e.symm w₂)) hw₁ hw₂ h0

/-- Divisible abelian group `ℚ / ℤ` lifted to `Type u`. -/
private structure QModZ : Type u where
  down : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

private instance qModZAddCommGroup : AddCommGroup QModZ.{u} where
  zero := ⟨0⟩
  add a b := ⟨a.down + b.down⟩
  neg a := ⟨-a.down⟩
  sub a b := ⟨a.down - b.down⟩
  nsmul n a := ⟨n • a.down⟩
  zsmul n a := ⟨n • a.down⟩
  add_assoc a b c := congrArg QModZ.mk (add_assoc a.down b.down c.down)
  zero_add a := congrArg QModZ.mk (zero_add a.down)
  add_zero a := congrArg QModZ.mk (add_zero a.down)
  add_comm a b := congrArg QModZ.mk (add_comm a.down b.down)
  neg_add_cancel a := congrArg QModZ.mk (neg_add_cancel a.down)
  sub_eq_add_neg a b := congrArg QModZ.mk (sub_eq_add_neg a.down b.down)
  nsmul_zero a := congrArg QModZ.mk (zero_smul ℕ a.down)
  nsmul_succ n a := congrArg QModZ.mk (succ_nsmul a.down n)
  zsmul_zero' a := congrArg QModZ.mk (zero_smul ℤ a.down)
  zsmul_succ' n a := congrArg QModZ.mk (SubNegMonoid.zsmul_succ' n a.down)
  zsmul_neg' n a := congrArg QModZ.mk (SubNegMonoid.zsmul_neg' n a.down)

private noncomputable def qModZDiv (x : QModZ.{u}) (n : ℤ) : QModZ.{u} :=
  ⟨QuotientAddGroup.mk (Quotient.out x.down / (n : ℚ))⟩

private theorem qModZDiv_cancel {n : ℤ} (x : QModZ.{u}) (hn : n ≠ 0) : n • qModZDiv x n = x := by
  apply congrArg QModZ.mk
  change n • QuotientAddGroup.mk (Quotient.out x.down / (n : ℚ)) = x.down
  rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hn)]
  exact Quotient.out_eq x.down

private theorem qModZ_baer : Module.Baer ℤ QModZ.{u} := by
  intro I g
  rcases IsPrincipalIdealRing.principal I with ⟨k, rfl⟩
  by_cases hk : k = 0
  · refine ⟨0, fun m hm => ?_⟩
    rcases Ideal.mem_span_singleton.mp hm with ⟨c, rfl⟩
    have h0 : (⟨k * c, hm⟩ : Ideal.span ({k} : Set ℤ)) = 0 :=
      Subtype.ext (by show k * c = 0; rw [hk, zero_mul])
    exact (map_zero g).symm.trans (congrArg g h0).symm
  · let y := qModZDiv (g ⟨k, Ideal.subset_span rfl⟩) k
    refine ⟨{
      toFun := fun m => m • y
      map_add' := fun a b => add_smul a b y
      map_smul' := fun a b => mul_smul a b y }, fun m hm => ?_⟩
    rcases Ideal.mem_span_singleton.mp hm with ⟨c, rfl⟩
    change (k * c) • y = g ⟨k * c, hm⟩
    have hkc : (⟨k * c, hm⟩ : Ideal.span ({k} : Set ℤ)) = c • ⟨k, Ideal.subset_span rfl⟩ :=
      Subtype.ext (mul_comm k c)
    rw [hkc, mul_comm k c, mul_smul, qModZDiv_cancel _ hk, map_zsmul]

private theorem qModZ_mk_ne_zero {q : ℚ} (h0 : 0 < q) (h1 : q < 1) :
    (⟨QuotientAddGroup.mk q⟩ : QModZ.{u}) ≠ 0 := by
  intro h
  have hmem : q ∈ AddSubgroup.zmultiples (1 : ℚ) :=
    (QuotientAddGroup.eq_zero_iff q).mp (congrArg QModZ.down h)
  rcases AddSubgroup.mem_zmultiples_iff.mp hmem with ⟨k, hk⟩
  rw [zsmul_eq_mul, mul_one] at hk
  rw [← hk] at h0 h1
  have hk0 : (0 : ℤ) < k := by exact_mod_cast h0
  have hk1 : k < (1 : ℤ) := by exact_mod_cast h1
  omega

private theorem qModZ_sep_zmod {V : Type u} [AddCommGroup V] {v : V} (hv : v ≠ 0) :
    ∃ ψ : V →ₗ[ℤ] QModZ.{u}, ψ v ≠ 0 := by
  let S : Submodule ℤ V := Submodule.span ℤ {v}
  have hsub : ∃ ψ₀ : S →ₗ[ℤ] QModZ.{u}, ψ₀ ⟨v, Submodule.subset_span rfl⟩ ≠ 0 := by
    by_cases htor : ∃ n : ℕ, 0 < n ∧ (n : ℤ) • v = 0
    · classical
      let m : ℕ := Nat.find htor
      have hm_spec : 0 < m ∧ (m : ℤ) • v = 0 := Nat.find_spec htor
      have hm_gt1 : 1 < m := by
        rcases hm_spec with ⟨hm0, hmv⟩
        by_contra hle
        have hm1 : m = 1 := by omega
        rw [hm1] at hmv
        exact hv (by simpa using hmv)
      have hdvd : ∀ k : ℤ, k • v = 0 → (m : ℤ) ∣ k := by
        intro k hk
        have hmpos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm_spec.1
        have hrem : (k % (m : ℤ)) • v = 0 := by
          have heq : k % (m : ℤ) = k - (m : ℤ) * (k / (m : ℤ)) := Int.emod_def k (m : ℤ)
          rw [heq, sub_smul, hk, mul_comm, mul_smul, hm_spec.2, smul_zero, sub_zero]
        have hr0 : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k (ne_of_gt hmpos)
        have hrlt : k % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos k hmpos
        by_cases hrz : k % (m : ℤ) = 0
        · exact Int.dvd_of_emod_eq_zero hrz
        · let r : ℕ := (k % (m : ℤ)).toNat
          have hr_eq : (r : ℤ) = k % (m : ℤ) := Int.toNat_of_nonneg hr0
          have hr_pos : 0 < r := by omega
          have hr_lt_m : r < m := by omega
          have hr_v : (r : ℤ) • v = 0 := hr_eq.symm ▸ hrem
          exact absurd (Nat.find_min' htor ⟨hr_pos, hr_v⟩) (not_le_of_gt hr_lt_m)
      have hmem : ∀ s : S, ∃ k : ℤ, k • v = s.1 := fun s => by
        rcases Submodule.mem_span_singleton.mp s.2 with ⟨k, hk⟩
        exact ⟨k, hk⟩
      let mkVal : ℤ → QModZ.{u} := fun k => ⟨QuotientAddGroup.mk ((k : ℚ) / (m : ℚ))⟩
      have hwd : ∀ a b : ℤ, a • v = b • v → mkVal a = mkVal b := by
        intro a b hab
        have hsub0 : (a - b) • v = 0 := by rw [sub_smul, hab, sub_self]
        rcases hdvd (a - b) hsub0 with ⟨t, ht⟩
        apply congrArg QModZ.mk
        have hba : b - a = (m : ℤ) * (-t) := by rw [mul_neg, ← ht, neg_sub]
        rw [QuotientAddGroup.eq, ← sub_eq_neg_add, ← sub_div, ← Int.cast_sub, hba,
          Int.cast_mul, Int.cast_natCast,
          mul_div_cancel_left₀ _ (by exact_mod_cast (ne_of_gt hm_spec.1))]
        exact AddSubgroup.mem_zmultiples_iff.mpr ⟨-t, by rw [zsmul_eq_mul, mul_one]⟩
      refine ⟨{
        toFun := fun s => mkVal (Classical.choose (hmem s))
        map_add' := fun s₁ s₂ => by
          have h1 := Classical.choose_spec (hmem s₁)
          have h2 := Classical.choose_spec (hmem s₂)
          have h12 := Classical.choose_spec (hmem (s₁ + s₂))
          rw [hwd _ (Classical.choose (hmem s₁) + Classical.choose (hmem s₂))
            (by rw [h12, add_smul, h1, h2]; rfl)]
          apply congrArg QModZ.mk
          change QuotientAddGroup.mk _ = QuotientAddGroup.mk _ + QuotientAddGroup.mk _
          rw [Int.cast_add, add_div, QuotientAddGroup.mk_add]
        map_smul' := fun c s => by
          have h1 := Classical.choose_spec (hmem s)
          have hc := Classical.choose_spec (hmem (c • s))
          rw [hwd _ (c * Classical.choose (hmem s))
            (by rw [hc, mul_smul, h1]; rfl)]
          apply congrArg QModZ.mk
          change QuotientAddGroup.mk _ = c • QuotientAddGroup.mk _
          rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, Int.cast_mul, mul_div_assoc] }, ?_⟩
      change mkVal (Classical.choose (hmem ⟨v, _⟩)) ≠ 0
      rw [hwd _ 1 ((Classical.choose_spec (hmem ⟨v, _⟩)).trans (one_smul ℤ v).symm)]
      have hmQ : (1 : ℚ) < (m : ℚ) := by exact_mod_cast hm_gt1
      have hm0 : (0 : ℚ) < (m : ℚ) := lt_trans zero_lt_one hmQ
      have h1q : (((1 : ℤ) : ℚ) / (m : ℚ)) = (1 : ℚ) / (m : ℚ) := by rw [Int.cast_one]
      exact qModZ_mk_ne_zero (h1q.symm ▸ div_pos zero_lt_one hm0)
        (h1q.symm ▸ (div_lt_one hm0).mpr hmQ)
    · have hinj : ∀ a b : ℤ, a • v = b • v → a = b := by
        intro a b hab
        by_contra hne
        have hsub0 : (a - b) • v = 0 := by rw [sub_smul, hab, sub_self]
        have habs : (a - b).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hne)
        have habs_v : ((a - b).natAbs : ℤ) • v = 0 := by
          rcases Int.natAbs_eq (a - b) with he | he
          · rw [← he]; exact hsub0
          · have : ((a - b).natAbs : ℤ) = -(a - b) := by omega
            rw [this, neg_smul, hsub0, neg_zero]
        exact htor ⟨(a - b).natAbs, Nat.pos_of_ne_zero habs, habs_v⟩
      have hmem : ∀ s : S, ∃ k : ℤ, k • v = s.1 := fun s =>
        Submodule.mem_span_singleton.mp s.2
      let mkVal : ℤ → QModZ.{u} := fun k => ⟨QuotientAddGroup.mk ((k : ℚ) / 2)⟩
      refine ⟨{
        toFun := fun s => mkVal (Classical.choose (hmem s))
        map_add' := fun s₁ s₂ => by
          have heq : Classical.choose (hmem (s₁ + s₂)) =
              Classical.choose (hmem s₁) + Classical.choose (hmem s₂) :=
            hinj _ _ (by
              rw [Classical.choose_spec (hmem (s₁ + s₂)), add_smul,
                Classical.choose_spec (hmem s₁), Classical.choose_spec (hmem s₂)]; rfl)
          rw [heq]
          apply congrArg QModZ.mk
          change QuotientAddGroup.mk _ = QuotientAddGroup.mk _ + QuotientAddGroup.mk _
          rw [Int.cast_add, add_div, QuotientAddGroup.mk_add]
        map_smul' := fun c s => by
          have heq : Classical.choose (hmem (c • s)) = c * Classical.choose (hmem s) :=
            hinj _ _ (by
              rw [Classical.choose_spec (hmem (c • s)), mul_smul,
                Classical.choose_spec (hmem s)]; rfl)
          rw [heq]
          apply congrArg QModZ.mk
          change QuotientAddGroup.mk _ = c • QuotientAddGroup.mk _
          rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, Int.cast_mul, mul_div_assoc] }, ?_⟩
      change mkVal (Classical.choose (hmem ⟨v, _⟩)) ≠ 0
      have he1 : Classical.choose (hmem ⟨v, Submodule.subset_span rfl⟩) = 1 :=
        hinj _ _ ((Classical.choose_spec (hmem ⟨v, _⟩)).trans (one_smul ℤ v).symm)
      rw [he1]
      have h2Q : (1 : ℚ) < (2 : ℚ) := one_lt_two
      have h20 : (0 : ℚ) < (2 : ℚ) := lt_trans zero_lt_one h2Q
      have h1q : (((1 : ℤ) : ℚ) / (2 : ℚ)) = (1 : ℚ) / (2 : ℚ) := by rw [Int.cast_one]
      exact qModZ_mk_ne_zero (h1q.symm ▸ div_pos zero_lt_one h20)
        (h1q.symm ▸ (div_lt_one h20).mpr h2Q)
  rcases hsub with ⟨ψ₀, hψ₀⟩
  rcases qModZ_baer.extension_property_addMonoidHom S.subtype.toAddMonoidHom
      Subtype.val_injective ψ₀.toAddMonoidHom with ⟨ψ, hψ⟩
  refine ⟨ψ.toIntLinearMap, ?_⟩
  intro h0
  exact hψ₀ ((DFunLike.congr_fun hψ ⟨v, Submodule.subset_span rfl⟩).symm.trans h0)

/-- Coinduced injective cogenerator `Hom_ℤ(R, ℚ/ℤ)` in `Module R`, living in `Type u`. -/
private structure InjCogen (R : Type u) [CommRing R] : Type u where
  fn : R →ₗ[ℤ] QModZ.{u}

private instance injCogenAddCommGroup (R : Type u) [CommRing R] : AddCommGroup (InjCogen.{u} R)
    where
  zero := ⟨0⟩
  add a b := ⟨a.fn + b.fn⟩
  neg a := ⟨-a.fn⟩
  sub a b := ⟨a.fn - b.fn⟩
  nsmul n a := ⟨n • a.fn⟩
  zsmul n a := ⟨n • a.fn⟩
  add_assoc a b c := congrArg InjCogen.mk (add_assoc a.fn b.fn c.fn)
  zero_add a := congrArg InjCogen.mk (zero_add a.fn)
  add_zero a := congrArg InjCogen.mk (add_zero a.fn)
  add_comm a b := congrArg InjCogen.mk (add_comm a.fn b.fn)
  neg_add_cancel a := congrArg InjCogen.mk (neg_add_cancel a.fn)
  sub_eq_add_neg a b := congrArg InjCogen.mk (sub_eq_add_neg a.fn b.fn)
  nsmul_zero a := congrArg InjCogen.mk (zero_smul ℕ a.fn)
  nsmul_succ n a := congrArg InjCogen.mk (succ_nsmul a.fn n)
  zsmul_zero' a := congrArg InjCogen.mk (zero_smul ℤ a.fn)
  zsmul_succ' n a := congrArg InjCogen.mk (SubNegMonoid.zsmul_succ' n a.fn)
  zsmul_neg' n a := congrArg InjCogen.mk (SubNegMonoid.zsmul_neg' n a.fn)

private instance injCogenModule (R : Type u) [CommRing R] : Module R (InjCogen.{u} R) where
  smul r φ :=
    ⟨{ toFun := fun s => φ.fn (r * s)
       map_add' := fun s₁ s₂ => by rw [mul_add, map_add]
       map_smul' := fun k s => by rw [mul_smul_comm, map_zsmul]; rfl }⟩
  one_smul φ := congrArg InjCogen.mk (LinearMap.ext fun s => by
    change φ.fn (1 * s) = φ.fn s; rw [one_mul])
  mul_smul r₁ r₂ φ := congrArg InjCogen.mk (LinearMap.ext fun s => by
    change φ.fn (r₁ * r₂ * s) = φ.fn (r₂ * (r₁ * s))
    rw [mul_comm r₁ r₂, mul_assoc])
  smul_zero _ := congrArg InjCogen.mk (LinearMap.ext fun _ => rfl)
  smul_add _ _ _ := congrArg InjCogen.mk (LinearMap.ext fun _ => rfl)
  add_smul r₁ r₂ φ := congrArg InjCogen.mk (LinearMap.ext fun s => by
    change φ.fn ((r₁ + r₂) * s) = φ.fn (r₁ * s) + φ.fn (r₂ * s)
    rw [add_mul, map_add])
  zero_smul φ := congrArg InjCogen.mk (LinearMap.ext fun s => by
    show φ.fn (0 * s) = 0; rw [zero_mul, map_zero])

/-- Extension of `R`-linear maps into `InjCogen R` along any injective `R`-linear map. -/
private theorem injCogen_extend {R : Type u} [CommRing R] {U V : Type u}
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    (i : U →ₗ[R] V) (hi : Function.Injective i) (f : U →ₗ[R] InjCogen.{u} R) :
    ∃ g : V →ₗ[R] InjCogen.{u} R, g.comp i = f := by
  let iZ : U →ₗ[ℤ] V := i.restrictScalars ℤ
  let f1 : U →ₗ[ℤ] QModZ.{u} :=
    { toFun := fun u => (f u).fn 1
      map_add' := fun u₁ u₂ => by rw [map_add]; rfl
      map_smul' := fun k u => by rw [map_zsmul]; rfl }
  rcases qModZ_baer.extension_property_addMonoidHom iZ.toAddMonoidHom hi f1.toAddMonoidHom with
    ⟨g1, hg1⟩
  refine ⟨{
    toFun := fun v =>
      ⟨{ toFun := fun r => g1 (r • v)
         map_add' := fun r₁ r₂ => by rw [add_smul, map_add]
         map_smul' := fun k r => by
           change g1 ((k • r) • v) = k • g1 (r • v)
           rw [smul_assoc, map_zsmul] }⟩
    map_add' := fun v₁ v₂ => congrArg InjCogen.mk (LinearMap.ext fun r => by
      change g1 (r • (v₁ + v₂)) = g1 (r • v₁) + g1 (r • v₂)
      rw [smul_add, map_add])
    map_smul' := fun r v => congrArg InjCogen.mk (LinearMap.ext fun s => by
      show g1 (s • (r • v)) = g1 ((r * s) • v)
      rw [smul_smul, mul_comm]) }, ?_⟩
  refine LinearMap.ext fun u => congrArg InjCogen.mk (LinearMap.ext fun r => ?_)
  show g1 (r • i u) = (f u).fn r
  rw [← map_smul i r u]
  refine (DFunLike.congr_fun hg1 (r • u)).trans ?_
  show (f (r • u)).fn 1 = (f u).fn r
  rw [map_smul]
  show (f u).fn (r * 1) = (f u).fn r
  rw [mul_one]

/-- Separation from any submodule: if `v ∉ range d`, some `φ : V →ₗ[R] InjCogen R` vanishes on
`range d` with `φ v ≠ 0`. -/
private theorem injCogen_sep_range {R : Type u} [CommRing R] {U V : Type u}
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    (d : U →ₗ[R] V) {v : V} (hv : v ∉ LinearMap.range d) :
    ∃ φ : V →ₗ[R] InjCogen.{u} R, φ.comp d = 0 ∧ φ v ≠ 0 := by
  let p := (LinearMap.range d).mkQ
  have hpv : p v ≠ 0 := fun h0 => hv ((Submodule.Quotient.mk_eq_zero _).mp h0)
  rcases qModZ_sep_zmod hpv with ⟨ψ, hψ⟩
  refine ⟨{
    toFun := fun w =>
      ⟨{ toFun := fun r => ψ (p (r • w))
         map_add' := fun r₁ r₂ => by rw [add_smul, map_add, map_add]
         map_smul' := fun k r => by
           change ψ (p ((k • r) • w)) = k • ψ (p (r • w))
           rw [smul_assoc, map_zsmul, map_smul] }⟩
    map_add' := fun w₁ w₂ => congrArg InjCogen.mk (LinearMap.ext fun r => by
      change ψ (p (r • (w₁ + w₂))) = ψ (p (r • w₁)) + ψ (p (r • w₂))
      rw [smul_add, map_add, map_add])
    map_smul' := fun r w => congrArg InjCogen.mk (LinearMap.ext fun s => by
      show ψ (p (s • (r • w))) = ψ (p ((r * s) • w))
      rw [smul_smul, mul_comm]) }, ?_, ?_⟩
  · refine LinearMap.ext fun u => congrArg InjCogen.mk (LinearMap.ext fun r => ?_)
    show ψ (p (r • d u)) = 0
    rw [← map_smul d r u]
    have h0 : p (d (r • u)) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨r • u, rfl⟩
    rw [h0, map_zero]
  · intro h0
    have h1 : ψ (p ((1 : R) • v)) = 0 := congrArg (fun k : InjCogen.{u} R => k.fn 1) h0
    rw [one_smul] at h1
    exact hψ h1

section FlatBaseChange

open CategoryTheory OMA.S_mo_457472

private theorem koszulSign_sq (p : ℤ) : koszulSign p * koszulSign p = 1 := by
  unfold koszulSign
  by_cases hp : Even p
  · rw [if_pos hp]; rfl
  · rw [if_neg hp]; rfl

private theorem koszulSign_smul_smul {R : Type u} [CommRing R] {M : Type u}
    [AddCommGroup M] [Module R M] (p : ℤ) (m : M) :
    koszulSign p • (koszulSign p • m) = m := by
  rw [← mul_smul, koszulSign_sq, one_smul]

private theorem koszulSign_add (a b : ℤ) :
    koszulSign (a + b) = koszulSign a * koszulSign b := by
  unfold koszulSign
  by_cases ha : Even a
  · by_cases hb : Even b
    · rw [if_pos ha, if_pos hb, if_pos (ha.add hb)]; rfl
    · rw [if_pos ha, if_neg hb, if_neg (fun h => hb ((Int.even_add.mp h).mp ha))]; rfl
  · by_cases hb : Even b
    · rw [if_neg ha, if_pos hb, if_neg (fun h => ha ((Int.even_add.mp h).mpr hb))]; rfl
    · rw [if_neg ha, if_neg hb, if_pos (Int.even_add.mpr (iff_of_false ha hb))]; rfl

private theorem cochainCast_apply_diff {R : Type u} [CommRing R] (M : CochainMod.{u} R)
    {a b : ℤ} (h : a = b) (x : M.obj a) :
    M.diff b (cochainCast M h x) = cochainCast M (congrArg (· + 1) h) (M.diff a x) := by
  cases h; rfl

private theorem cochainCast_trans {R : Type u} [CommRing R] (M : CochainMod.{u} R)
    {a b c : ℤ} (h₁ : a = b) (h₂ : b = c) (x : M.obj a) :
    cochainCast M h₂ (cochainCast M h₁ x) = cochainCast M (h₁.trans h₂) x := by
  cases h₁; cases h₂; rfl

private theorem cochainCast_self {R : Type u} [CommRing R] (M : CochainMod.{u} R)
    {a : ℤ} (h : a = a) (x : M.obj a) : cochainCast M h x = x := rfl

private theorem cochainCast_eq_zero {R : Type u} [CommRing R] (M : CochainMod.{u} R)
    {a b : ℤ} (h : a = b) {x : M.obj a} : cochainCast M h x = 0 ↔ x = 0 := by
  cases h; exact Iff.rfl

private def mkCochainIso {R : Type u} [CommRing R] {M N : CochainMod.{u} R}
    (e : ∀ n : ℤ, M.obj n ≃ₗ[R] N.obj n)
    (hc : ∀ (n : ℤ) (x : M.obj n), e (n + 1) (M.diff n x) = N.diff n (e n x)) :
    M ≅ N where
  hom := { app := fun n => (e n).toLinearMap, comm := hc }
  inv :=
    { app := fun n => (e n).symm.toLinearMap
      comm := fun n y => (e (n + 1)).injective (by
        exact ((e (n +
            1)).apply_symm_apply _).trans ((congrArg (N.diff n) ((e n).apply_symm_apply
              y)).symm.trans (hc n ((e n).symm y)).symm)) }
  hom_inv_id := by
    change CochainHom.mk _ _ = CochainHom.mk _ _
    congr; funext n; ext x; exact (e n).symm_apply_apply x
  inv_hom_id := by
    change CochainHom.mk _ _ = CochainHom.mk _ _
    congr; funext n; ext y; exact (e n).apply_symm_apply y

private theorem isAcyclic_of_iso {R : Type u} [CommRing R] {M N : CochainMod.{u} R}
    (e : M ≅ N) (hM : IsAcyclic M) : IsAcyclic N := by
  have hinv_hom : ∀ (k : ℤ) (y : N.obj k), e.hom.app k (e.inv.app k y) = y := fun k y =>
    congrArg (fun f : CochainHom N N => f.app k y) e.inv_hom_id
  intro n y hy
  have hx : M.diff (n + 1) (e.inv.app (n + 1) y) = 0 := by
    rw [← e.inv.comm (n + 1) y, hy, map_zero]
  obtain ⟨w, hw⟩ := hM n _ hx
  refine ⟨e.hom.app n w, ?_⟩
  rw [← e.hom.comm n w, hw, hinv_hom]

private theorem isQuasiIso_of_iso {R : Type u} [CommRing R] {M N : CochainMod.{u} R}
    (e : M ≅ N) : IsQuasiIso e.hom := by
  have hhom_inv : ∀ (k : ℤ) (x : M.obj k), e.inv.app k (e.hom.app k x) = x := fun k x =>
    congrArg (fun f : CochainHom M M => f.app k x) e.hom_inv_id
  have hinv_hom : ∀ (k : ℤ) (y : N.obj k), e.hom.app k (e.inv.app k y) = y := fun k y =>
    congrArg (fun f : CochainHom N N => f.app k y) e.inv_hom_id
  refine ⟨fun n y hy => ⟨e.inv.app (n + 1) y, 0, ?_, ?_⟩, fun n x _ ⟨z, hz⟩ => ⟨e.inv.app n z, ?_⟩⟩
  · rw [← e.inv.comm (n + 1) y, hy, map_zero]
  · rw [hinv_hom, map_zero, add_zero]
  · rw [← e.inv.comm n z, hz, hhom_inv]

private theorem isQuasiIso_iff_cone_acyclic {R : Type u} [CommRing R]
    {M N : CochainMod.{u} R} (f : CochainHom M N) :
    IsQuasiIso f ↔ IsAcyclic (coneCochain f) := by
  constructor
  · rintro ⟨hsurj, hinj⟩ n ⟨y, x⟩ hxy
    have h1 : N.diff (n + 1) y + f.app (n + 1 + 1) x = 0 := congrArg Prod.fst hxy
    have h2 : M.diff (n + 1 + 1) x = 0 := neg_eq_zero.mp (congrArg Prod.snd hxy)
    have hny : N.diff (n + 1) (-y) = f.app (n + 1 + 1) x := by
      apply add_left_cancel (a := N.diff (n + 1) y)
      rw [← map_add, add_neg_cancel, map_zero]; exact h1.symm
    obtain ⟨w₀, hw₀⟩ := hinj (n + 1) x h2 ⟨-y, hny⟩
    have hy' : N.diff (n + 1) (y + f.app (n + 1) w₀) = 0 := by
      rw [map_add, ← f.comm (n + 1) w₀, hw₀]; exact h1
    obtain ⟨x₁, z, hx₁, hxz⟩ := hsurj n (y + f.app (n + 1) w₀) hy'
    refine ⟨(z, x₁ - w₀), Prod.ext ?_ ?_⟩
    · show N.diff n z + f.app (n + 1) (x₁ - w₀) = y
      rw [map_sub]; apply add_right_cancel (b := f.app (n + 1) w₀)
      calc N.diff n z + (f.app (n + 1) x₁ - f.app (n + 1) w₀) + f.app (n + 1) w₀
          = f.app (n + 1) x₁ + N.diff n z := by abel
        _ = y + f.app (n + 1) w₀ := hxz
    · show -M.diff (n + 1) (x₁ - w₀) = x
      rw [map_sub, hx₁, zero_sub, neg_neg, hw₀]
  · intro hc
    refine ⟨fun n y hy => ?_, fun n x hx ⟨z, hz⟩ => ?_⟩
    · have h0 : (coneCochain f).diff (n + 1) (y, 0) = 0 :=
        Prod.ext (by show N.diff (n + 1) y + f.app (n + 1 + 1) 0 = 0; rw [hy, map_zero, add_zero])
          (by show -M.diff (n + 1 + 1) 0 = 0; rw [map_zero, neg_zero])
      obtain ⟨⟨z, w⟩, hzw⟩ := hc n (y, 0) h0
      exact ⟨w, z, neg_eq_zero.mp (congrArg Prod.snd hzw),
        (add_comm _ _).trans (congrArg Prod.fst hzw)⟩
    · have aux : ∀ (k : ℤ) (x₀ : M.obj (k + 1 + 1)) (z₀ : N.obj (k + 1)),
          M.diff (k + 1 + 1) x₀ = 0 → N.diff (k + 1) z₀ = f.app (k + 1 + 1) x₀ →
          ∃ w : M.obj (k + 1), M.diff (k + 1) w = x₀ := fun k x₀ z₀ hx₀ hz₀ => by
        have h0 : (coneCochain f).diff (k + 1) (-z₀, x₀) = 0 :=
          Prod.ext (by show N.diff (k + 1) (-z₀) + f.app (k + 1 + 1) x₀ = 0
                       rw [map_neg, hz₀, neg_add_cancel])
            (by show -M.diff (k + 1 + 1) x₀ = 0; rw [hx₀, neg_zero])
        obtain ⟨⟨_, w⟩, hzw⟩ := hc k (-z₀, x₀) h0
        refine ⟨-w, ?_⟩
        rw [map_neg]; exact congrArg Prod.snd hzw
      have he : n - 1 + 1 = n := sub_add_cancel n 1
      let x₀ : M.obj (n - 1 + 1 + 1) := cochainCast M (congrArg (· + 1) he.symm) x
      let z₀ : N.obj (n - 1 + 1) := cochainCast N he.symm z
      have hx₀ : M.diff (n - 1 + 1 + 1) x₀ = 0 := by
        rw [cochainCast_apply_diff, hx, map_zero]
      have hz₀ : N.diff (n - 1 + 1) z₀ = f.app (n - 1 + 1 + 1) x₀ := by
        exact (@Eq.rec ℤ n (fun t e =>
          N.diff t (cochainCast N e z) = f.app (t + 1) (cochainCast M (congrArg (· + 1) e) x))
          hz (n - 1 + 1) he.symm)
      obtain ⟨w, hw⟩ := aux (n - 1) x₀ z₀ hx₀ hz₀
      refine ⟨cochainCast M he w, ?_⟩
      rw [cochainCast_apply_diff, hw, cochainCast_trans]; rfl

private theorem tmul_eq1 {R S A B : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module S B]
    (f g : TensorProduct R S A →ₗ[S] B) (h : ∀ (s : S) (a : A), f (s ⊗ₜ[R] a) = g (s ⊗ₜ[R] a))
    (x : TensorProduct R S A) : f x = g x :=
  TensorProduct.induction_on x ((map_zero f).trans (map_zero g).symm) h
    (fun u v hu hv => (map_add f u v).trans ((congrArg₂ (· + ·) hu hv).trans (map_add g u v).symm))

private theorem tmul_eq2 {R S A B C : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module S C]
    (f g : TensorProduct R S A →ₗ[S] TensorProduct R S B →ₗ[S] C)
    (h : ∀ (s₁ : S) (a : A) (s₂ : S) (b : B),
      f (s₁ ⊗ₜ[R] a) (s₂ ⊗ₜ[R] b) = g (s₁ ⊗ₜ[R] a) (s₂ ⊗ₜ[R] b))
    (x : TensorProduct R S A) (y : TensorProduct R S B) : f x y = g x y :=
  congrArg (fun k : TensorProduct R S B →ₗ[S] C => k y)
    (tmul_eq1 f g (fun s₁ a => LinearMap.ext (tmul_eq1 (f (s₁ ⊗ₜ[R] a)) (g (s₁ ⊗ₜ[R] a))
      (h s₁ a))) x)

private theorem tmul_eq3 {R S A B C D : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    [AddCommGroup D] [Module S D]
    (f g : TensorProduct R S A →ₗ[S] TensorProduct R S B →ₗ[S] TensorProduct R S C →ₗ[S] D)
    (h : ∀ s₁ a s₂ b s₃ c,
      f (s₁ ⊗ₜ[R] a) (s₂ ⊗ₜ[R] b) (s₃ ⊗ₜ[R] c) = g (s₁ ⊗ₜ[R] a) (s₂ ⊗ₜ[R] b) (s₃ ⊗ₜ[R] c))
    (x : TensorProduct R S A) (y : TensorProduct R S B) (z : TensorProduct R S C) :
    f x y z = g x y z :=
  congrArg (fun k : TensorProduct R S C →ₗ[S] D => k z)
    (tmul_eq2 f g (fun s₁ a s₂ b => LinearMap.ext
      (tmul_eq1 (f (s₁ ⊗ₜ[R] a) (s₂ ⊗ₜ[R] b)) (g (s₁ ⊗ₜ[R] a) (s₂ ⊗ₜ[R] b))
        (h s₁ a s₂ b))) x y)

private theorem baseChange_eq_lTensor {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (f : A →ₗ[R] B) (x : TensorProduct R S A) :
    LinearMap.baseChange S f x = LinearMap.lTensor S f x := by
  refine TensorProduct.induction_on x (by rw [map_zero, map_zero])
    (fun _ _ => rfl) (fun _ _ h₁ h₂ => ?_)
  rw [map_add, map_add, h₁, h₂]

private theorem flat_baseChange_isAcyclic {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (hflat : @Module.Flat R S _ _ (RingHom.toAlgebra φ).toModule)
    {C : CochainMod.{u} R} (hC : IsAcyclic C) :
    IsAcyclic (baseChangeCochain φ C) :=
  let _ : Algebra R S := RingHom.toAlgebra φ
  fun n x hx => by
    have hex : Function.Exact (C.diff n) (C.diff (n + 1)) := fun b =>
      ⟨fun hb => hC n b hb, fun ⟨a, ha⟩ => by rw [← ha]; exact C.diff_diff n a⟩
    have hexS : Function.Exact (LinearMap.lTensor S (C.diff n))
        (LinearMap.lTensor S (C.diff (n + 1))) :=
      let _ : Module.Flat R S := hflat; Module.Flat.lTensor_exact S hex
    have hx' : LinearMap.lTensor S (C.diff (n + 1)) x = 0 :=
      (baseChange_eq_lTensor (C.diff (n + 1)) x).symm.trans hx
    obtain ⟨y, hy⟩ := (hexS x).mp hx'
    exact ⟨y, (baseChange_eq_lTensor (C.diff n) y).trans hy⟩

private noncomputable def baseChangeCochainMap {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) {M N : CochainMod.{u} R} (f : CochainHom M N) :
    CochainHom (baseChangeCochain φ M) (baseChangeCochain φ N) :=
  let _ : Algebra R S := RingHom.toAlgebra φ
  { app := fun n => LinearMap.baseChange S (f.app n)
    comm := fun n x => by
      change LinearMap.baseChange S (f.app (n + 1)) (LinearMap.baseChange S (M.diff n) x) =
        LinearMap.baseChange S (N.diff n) (LinearMap.baseChange S (f.app n) x)
      refine TensorProduct.induction_on x
        (by rw [map_zero, map_zero, map_zero, map_zero])
        (fun s m => ?_) (fun u v hu hv => ?_)
      · exact congrArg (s ⊗ₜ[R] ·) (f.comm n m)
      · simp only [map_add, hu, hv] }

private noncomputable def baseChangeCochainFunctor {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) : CochainMod.{u} R ⥤ CochainMod.{u} S where
  obj := baseChangeCochain φ
  map := baseChangeCochainMap φ
  map_id M :=
    let _ : Algebra R S := RingHom.toAlgebra φ
    by
    change CochainHom.mk _ _ = CochainHom.mk _ _
    congr; funext n; apply LinearMap.ext; intro x
    exact TensorProduct.induction_on x (map_zero _) (fun _ _ => rfl)
      (fun a b h₁ h₂ => (map_add (LinearMap.baseChange S LinearMap.id) a b).trans
        (congrArg₂ (· + ·) h₁ h₂))
  map_comp {X Y Z} f g :=
    let _ : Algebra R S := RingHom.toAlgebra φ
    by
    change CochainHom.mk _ _ = CochainHom.mk _ _
    congr; funext n; apply LinearMap.ext; intro x
    let L := LinearMap.baseChange S ((g.app n).comp (f.app n))
    let K := (LinearMap.baseChange S (g.app n)).comp (LinearMap.baseChange S (f.app n))
    change L x = K x
    exact TensorProduct.induction_on x ((map_zero L).trans (map_zero K).symm) (fun _ _ => rfl)
      (fun a b h₁ h₂ =>
        (map_add L a b).trans ((congrArg₂ (· + ·) h₁ h₂).trans (map_add K a b).symm))

private noncomputable def baseChangeProdEquiv {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (A B : Type u) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] :
    TensorProduct R S (A × B) ≃ₗ[S] TensorProduct R S A × TensorProduct R S B := by
  let p1 := LinearMap.baseChange S (LinearMap.fst R A B)
  let p2 := LinearMap.baseChange S (LinearMap.snd R A B)
  let i1 := LinearMap.baseChange S (LinearMap.inl R A B)
  let i2 := LinearMap.baseChange S (LinearMap.inr R A B)
  have h11 : ∀ w, p1 (i1 w) = w := tmul_eq1 (p1.comp i1) LinearMap.id (fun _ _ => rfl)
  have h21 : ∀ w, p2 (i1 w) = 0 := tmul_eq1 (p2.comp i1) 0 (fun s _ => TensorProduct.tmul_zero B s)
  have h12 : ∀ w, p1 (i2 w) = 0 := tmul_eq1 (p1.comp i2) 0 (fun s _ => TensorProduct.tmul_zero A s)
  have h22 : ∀ w, p2 (i2 w) = w := tmul_eq1 (p2.comp i2) LinearMap.id (fun _ _ => rfl)
  refine LinearEquiv.ofLinearMap (LinearMap.prod p1 p2) (LinearMap.coprod i1 i2)
    (LinearMap.ext (fun ⟨u, v⟩ => Prod.ext ?_ ?_))
    (LinearMap.ext (fun w => TensorProduct.induction_on w (map_zero _)
      (fun s ab => by
        show s ⊗ₜ[R] (ab.1, (0 : B)) + s ⊗ₜ[R] ((0 : A), ab.2) = s ⊗ₜ[R] ab
        rw [← TensorProduct.tmul_add]; congr 1
        exact Prod.ext (add_zero ab.1) (zero_add ab.2))
      (fun x y hx hy => by rw [map_add]; exact congrArg₂ (· + ·) hx hy)))
  · show p1 (i1 u + i2 v) = u
    rw [map_add, h11 u, h12 v]; exact add_zero u
  · show p2 (i1 u + i2 v) = v
    rw [map_add, h21 u, h22 v]; exact zero_add v

private noncomputable def baseChangeConeIso {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) {M N : CochainMod.{u} R} (f : CochainHom M N) :
    baseChangeCochain φ (coneCochain f) ≅ coneCochain (baseChangeCochainMap φ f) :=
  let _ : Algebra R S := RingHom.toAlgebra φ
  mkCochainIso
    (fun n => baseChangeProdEquiv (R := R) (S := S) (N.obj n) (M.obj (n + 1)))
    (fun n x => tmul_eq1
      ((baseChangeProdEquiv (R := R) (S := S) (N.obj (n + 1)) (M.obj (n + 1 + 1))).toLinearMap.comp
        (LinearMap.baseChange S ((coneCochain f).diff n)))
      (((coneCochain (baseChangeCochainMap φ f)).diff n).comp
        (baseChangeProdEquiv (R := R) (S := S) (N.obj n) (M.obj (n + 1))).toLinearMap)
      (fun s _ => Prod.ext (TensorProduct.tmul_add s _ _) (TensorProduct.tmul_neg s _)) x)

private theorem flat_baseChange_isQuasiIso {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (hflat : @Module.Flat R S _ _ (RingHom.toAlgebra φ).toModule)
    {M N : CochainMod.{u} R} {f : CochainHom M N} (hf : IsQuasiIso f) :
    IsQuasiIso (baseChangeCochainMap φ f) := by
  rw [isQuasiIso_iff_cone_acyclic] at hf ⊢
  exact isAcyclic_of_iso (baseChangeConeIso φ f) (flat_baseChange_isAcyclic φ hflat hf)

private theorem flat_baseChange_quasiEquiv {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (hflat : @Module.Flat R S _ _ (RingHom.toAlgebra φ).toModule)
    {Q₁ Q₂ : DGCat.{u} R} {F : Q₁ ⟶ Q₂} (hF : quasiEquiv R F) :
    quasiEquiv S (baseChangeMap φ F) :=
  let _ : Algebra R S := RingHom.toAlgebra φ
  by
  refine ⟨fun x y => flat_baseChange_isQuasiIso φ hflat (hF.1 x y), fun y => ?_⟩
  obtain ⟨x, u, v, h₁, h₂, hu, hv, hh₁, hh₂⟩ := hF.2 y
  refine ⟨x, (1 : S) ⊗ₜ[R] u, (1 : S) ⊗ₜ[R] v, (1 : S) ⊗ₜ[R] h₁, (1 : S) ⊗ₜ[R] h₂,
    ?_, ?_, ?_, ?_⟩
  · show (1 : S) ⊗ₜ[R] (Q₂.hom (F.onObj x) y).diff 0 u = 0
    rw [hu, TensorProduct.tmul_zero]
  · show (1 : S) ⊗ₜ[R] (Q₂.hom y (F.onObj x)).diff 0 v = 0
    rw [hv, TensorProduct.tmul_zero]
  · change ((1 : S) * 1) ⊗ₜ[R] Q₂.comp (zero_add 0) v u - (1 : S) ⊗ₜ[R] Q₂.idElem (F.onObj x) =
      (1 : S) ⊗ₜ[R] (Q₂.hom (F.onObj x) (F.onObj x)).diff (-1) h₁
    rw [mul_one, ← hh₁, TensorProduct.tmul_sub]
  · change ((1 : S) * 1) ⊗ₜ[R] Q₂.comp (zero_add 0) u v - (1 : S) ⊗ₜ[R] Q₂.idElem y =
      (1 : S) ⊗ₜ[R] (Q₂.hom y y).diff (-1) h₂
    rw [mul_one, ← hh₂, TensorProduct.tmul_sub]

private structure ResWrap {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (M : Type u) [AddCommGroup M] [Module S M] where
  val : M

private instance resWrapAdd {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (M : Type u) [AddCommGroup M] [Module S M] :
    AddCommGroup (ResWrap φ M) where
  add a b := ⟨a.1 + b.1⟩
  zero := ⟨0⟩
  neg a := ⟨-a.1⟩
  sub a b := ⟨a.1 - b.1⟩
  nsmul k a := ⟨k • a.1⟩
  zsmul k a := ⟨k • a.1⟩
  add_assoc _ _ _ := congrArg ResWrap.mk (add_assoc _ _ _)
  zero_add _ := congrArg ResWrap.mk (zero_add _)
  add_zero _ := congrArg ResWrap.mk (add_zero _)
  neg_add_cancel _ := congrArg ResWrap.mk (neg_add_cancel _)
  add_comm _ _ := congrArg ResWrap.mk (add_comm _ _)
  sub_eq_add_neg _ _ := congrArg ResWrap.mk (sub_eq_add_neg _ _)
  nsmul_zero _ := congrArg ResWrap.mk (zero_smul ℕ _)
  nsmul_succ k a := congrArg ResWrap.mk (succ_nsmul a.1 k)
  zsmul_zero' _ := congrArg ResWrap.mk (zero_smul ℤ _)
  zsmul_succ' k a := congrArg ResWrap.mk (SubNegMonoid.zsmul_succ' k a.1)
  zsmul_neg' k a := congrArg ResWrap.mk (SubNegMonoid.zsmul_neg' k a.1)

private instance resWrapMod {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (M : Type u) [AddCommGroup M] [Module S M] :
    Module R (ResWrap φ M) where
  smul r a := ⟨φ r • a.1⟩
  one_smul a := congrArg ResWrap.mk (by show φ 1 • a.1 = a.1; rw [map_one, one_smul])
  mul_smul r s a := congrArg ResWrap.mk (by show φ (r * s) • a.1 = φ r • (φ s • a.1); rw [map_mul,
    mul_smul])
  smul_zero r := congrArg ResWrap.mk (smul_zero (φ r))
  smul_add r a b := congrArg ResWrap.mk (smul_add (φ r) a.1 b.1)
  add_smul r s a :=
    congrArg ResWrap.mk (by show φ (r + s) • a.1 = φ r • a.1 + φ s • a.1; rw [map_add, add_smul])
  zero_smul a := congrArg ResWrap.mk (by show φ 0 • a.1 = 0; rw [map_zero, zero_smul])

private instance resWrapModS {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (M : Type u) [AddCommGroup M] [Module S M] :
    Module S (ResWrap φ M) where
  smul s a := ⟨s • a.1⟩
  one_smul a := congrArg ResWrap.mk (one_smul S a.1)
  mul_smul s t a := congrArg ResWrap.mk (mul_smul s t a.1)
  smul_zero s := congrArg ResWrap.mk (smul_zero s)
  smul_add s a b := congrArg ResWrap.mk (smul_add s a.1 b.1)
  add_smul s t a := congrArg ResWrap.mk (add_smul s t a.1)
  zero_smul a := congrArg ResWrap.mk (zero_smul S a.1)

private theorem baseChange_isHProjective {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) {P : CochainMod.{u} R} (hP : IsHProjective P) :
    IsHProjective (baseChangeCochain φ P) :=
  let _ : Algebra R S := RingHom.toAlgebra φ
  fun A hA f => by
    let AR : CochainMod.{u} R :=
      { obj := fun n => ResWrap φ (A.obj n)
        diff := fun n =>
          { toFun := fun a => ⟨A.diff n a.1⟩
            map_add' := fun a b => congrArg ResWrap.mk (map_add (A.diff n) a.1 b.1)
            map_smul' := fun r a => congrArg ResWrap.mk (map_smul (A.diff n) (φ r) a.1) }
        diff_diff := fun n a => congrArg ResWrap.mk (A.diff_diff n a.1) }
    have hAR : IsAcyclic AR := fun n x hx => by
      obtain ⟨y, hy⟩ := hA n x.1 (congrArg ResWrap.val hx)
      exact ⟨⟨y⟩, congrArg ResWrap.mk hy⟩
    let f₀ : CochainHom P AR :=
      { app := fun n =>
          { toFun := fun p => ⟨f.app n ((1 : S) ⊗ₜ[R] p)⟩
            map_add' := fun a b =>
              congrArg ResWrap.mk ((congrArg (f.app n) (TensorProduct.tmul_add (1 : S) a b)).trans
                (map_add (f.app n) _ _))
            map_smul' := fun r a => congrArg ResWrap.mk (by
              show f.app n ((1 : S) ⊗ₜ[R] (r • a)) = φ r • f.app n ((1 : S) ⊗ₜ[R] a)
              rw [← TensorProduct.smul_tmul]
              exact (congrArg (f.app n) (show (r • (1 : S)) ⊗ₜ[R] a =
                  φ r • ((1 : S) ⊗ₜ[R] a) from rfl)).trans
                (map_smul (f.app n) (φ r) ((1 : S) ⊗ₜ[R] a))) }
        comm := fun n p => congrArg ResWrap.mk (f.comm n ((1 : S) ⊗ₜ[R] p)) }
    obtain ⟨h₀, hh₀⟩ := hP AR hAR f₀
    let h : ∀ n : ℤ, TensorProduct R S (P.obj (n + 1)) →ₗ[S] A.obj n := fun n =>
      let _ : IsScalarTower R S (ResWrap φ (A.obj n)) :=
        IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
      let unW : ResWrap φ (A.obj n) →ₗ[S] A.obj n :=
        { toFun := ResWrap.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      unW.comp (TensorProduct.AlgebraTensorModule.lift
        { toFun := fun s =>
            { toFun := fun p => s • h₀ n p
              map_add' := fun a b => by rw [map_add, smul_add]
              map_smul' := fun r a => by
                rw [map_smul]; exact congrArg ResWrap.mk (smul_comm s (φ r) (h₀ n a).1) }
          map_add' := fun s₁ s₂ => LinearMap.ext (fun p => add_smul s₁ s₂ (h₀ n p))
          map_smul' := fun s₁ s₂ => LinearMap.ext (fun p => mul_smul s₁ s₂ (h₀ n p)) })
    refine ⟨h, fun n x => ?_⟩
    show f.app (n + 1) x - 0 =
      ((A.diff n).comp (h n) + (h (n + 1)).comp (LinearMap.baseChange S (P.diff (n + 1)))) x
    rw [sub_zero]
    refine tmul_eq1 (f.app (n + 1)) _ (fun s p => ?_) x
    have h1 : f.app (n + 1) (s ⊗ₜ[R] p) = s • f.app (n + 1) ((1 : S) ⊗ₜ[R] p) := by
      refine (congrArg (f.app (n + 1)) ?_).trans (map_smul (f.app (n + 1)) s ((1 : S) ⊗ₜ[R] p))
      show s ⊗ₜ[R] p = (s * 1) ⊗ₜ[R] p; rw [mul_one]
    have h2 : f.app (n + 1) ((1 : S) ⊗ₜ[R] p) =
        A.diff n (h₀ n p).1 + (h₀ (n + 1) (P.diff (n + 1) p)).1 :=
      (sub_zero _).symm.trans (congrArg ResWrap.val (hh₀ n p))
    show f.app (n + 1) (s ⊗ₜ[R] p) =
      A.diff n (s • (h₀ n p).1) + s • (h₀ (n + 1) (P.diff (n + 1) p)).1
    rw [h1, h2, smul_add, map_smul]

private theorem baseChange_isLocHProj {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) {Q : DGCat.{u} R} (hQ : IsLocHProj Q) :
    IsLocHProj (baseChange φ Q) :=
  fun x y => baseChange_isHProjective φ (hQ x y)

private noncomputable def baseChangeZeroIso {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) : baseChangeCochain φ (zeroCochain R) ≅ zeroCochain S :=
  let _ : Algebra R S := RingHom.toAlgebra φ
  by
  refine mkCochainIso (fun _ =>
    { toFun := fun _ => PUnit.unit
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun _ => 0
      left_inv := tmul_eq1 (0 : TensorProduct R S PUnit →ₗ[S] TensorProduct R S PUnit)
        LinearMap.id (fun s u => by
          show (0 : TensorProduct R S PUnit) = s ⊗ₜ[R] u
          rw [Subsingleton.elim u 0, TensorProduct.tmul_zero])
      right_inv := fun _ => PUnit.ext _ _ })
    (fun _ _ => rfl)

private noncomputable def baseChangeUnitIso {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) : baseChangeCochain φ (unitCochain R) ≅ unitCochain S :=
  let _ : Algebra R S := RingHom.toAlgebra φ
  mkCochainIso (fun n => by
  let ev : TensorProduct R S (PLift (n = 0) → R) →ₗ[S] (PLift (n = 0) → S) :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun s =>
          { toFun := fun (f : PLift (n = 0) → R) (h : PLift (n = 0)) => f h • s
            map_add' := fun a b => funext (fun h => add_smul (a h) (b h) s)
            map_smul' := fun r a => funext (fun h => by
              show (r * a h) • s = r • (a h • s); exact mul_smul r (a h) s) }
        map_add' := fun s₁ s₂ => LinearMap.ext (fun f => funext (fun h => smul_add (f h) s₁ s₂))
        map_smul' := fun s₁ s₂ => LinearMap.ext (fun f => funext (fun h => by
          show f h • (s₁ * s₂) = s₁ * (f h • s₂)
          rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm])) }
  let bk : (PLift (n = 0) → S) →ₗ[S] TensorProduct R S (PLift (n = 0) → R) :=
    { toFun := fun g => if hn : n = 0 then g ⟨hn⟩ ⊗ₜ[R] (fun _ => (1 : R)) else 0
      map_add' := fun a b => by
        by_cases hn : n = 0
        · simp only [dif_pos hn]; exact TensorProduct.add_tmul (a ⟨hn⟩) (b ⟨hn⟩) _
        · simp only [dif_neg hn, add_zero]
      map_smul' := fun s a => by
        by_cases hn : n = 0
        · simp only [dif_pos hn, RingHom.id_apply]; rfl
        · simp only [dif_neg hn, smul_zero] }
  refine LinearEquiv.ofLinearMap ev bk (LinearMap.ext (fun g => funext (fun ⟨hn⟩ => ?_)))
    (LinearMap.ext (tmul_eq1 (bk.comp ev) LinearMap.id (fun s f => ?_)))
  · change ev (if h : n = 0 then g ⟨h⟩ ⊗ₜ[R] (fun _ => (1 : R)) else 0) ⟨hn⟩ = g ⟨hn⟩
    rw [dif_pos hn]; exact one_smul R (g ⟨hn⟩)
  · by_cases hn : n = 0
    · show (if h : n = 0 then (f ⟨h⟩ • s) ⊗ₜ[R] (fun _ : PLift (n = 0) => (1 : R)) else 0) =
        s ⊗ₜ[R] f
      rw [dif_pos hn]
      refine (TensorProduct.smul_tmul (f ⟨hn⟩) s _).trans (congrArg (s ⊗ₜ[R] ·) ?_)
      exact funext (fun (h : PLift (n = 0)) => by
        have eh : (⟨hn⟩ : PLift (n = 0)) = h := rfl
        show f ⟨hn⟩ * 1 = f h
        rw [mul_one, eh])
    · show (if h : n = 0 then (f ⟨h⟩ • s) ⊗ₜ[R] (fun _ : PLift (n = 0) => (1 : R)) else 0) =
        s ⊗ₜ[R] f
      rw [dif_neg hn]
      have hf : f = 0 := funext (fun ⟨h⟩ => (hn h).elim)
      rw [hf, TensorProduct.tmul_zero])
    (fun _ x => by
      change _ = (0 : (unitCochain S).obj _)
      rw [show (baseChangeCochain φ (unitCochain R)).diff _ x = 0 from
        tmul_eq1 (LinearMap.baseChange S 0) 0 (fun _ _ => TensorProduct.tmul_zero _ _) x, map_zero])

private noncomputable def baseChangeShiftIso {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (C : CochainMod.{u} R) (k : ℤ) :
    baseChangeCochain φ (shiftCochain C k) ≅ shiftCochain (baseChangeCochain φ C) k :=
  let _ : Algebra R S := RingHom.toAlgebra φ
  by
  refine mkCochainIso (fun n => LinearEquiv.refl S (TensorProduct R S (C.obj (n + k))))
    (fun n x => ?_)
  refine tmul_eq1
    (LinearMap.baseChange S ((shiftCochain C k).diff n))
    (koszulSign k • (cochainCast (baseChangeCochain φ C) (add_right_comm n k 1)).comp
      (LinearMap.baseChange S (C.diff (n + k))))
    (fun s m => ?_) x
  show s ⊗ₜ[R] (koszulSign k • cochainCast C (add_right_comm n k 1) (C.diff (n + k) m)) =
    koszulSign k • cochainCast (baseChangeCochain φ C) (add_right_comm n k 1)
      (s ⊗ₜ[R] C.diff (n + k) m)
  refine (map_zsmul (TensorProduct.mk R S _ s) (koszulSign k) _).trans (congrArg (koszulSign k • ·)
      ?_)
  exact (@Eq.rec ℤ (n + k + 1)
    (fun t e => s ⊗ₜ[R] cochainCast C e (C.diff (n + k) m) =
      cochainCast (baseChangeCochain φ C) e (s ⊗ₜ[R] C.diff (n + k) m))
    rfl (n + 1 + k) (add_right_comm n k 1))

private theorem flat_baseChange_isPerfectComplex {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (hflat : @Module.Flat R S _ _ (RingHom.toAlgebra φ).toModule)
    {C : CochainMod.{u} R} (hC : IsPerfectComplex R C) :
    IsPerfectComplex S (baseChangeCochain φ C) := by
  let G : CochainMod.{u} R ⥤ (cochainQuasiIso S).Localization :=
    baseChangeCochainFunctor φ ⋙ (cochainQuasiIso S).Q
  have hG : (cochainQuasiIso R).IsInvertedBy G := fun _ _ f hf =>
    Localization.inverts (cochainQuasiIso S).Q (cochainQuasiIso S) _
      (flat_baseChange_isQuasiIso φ hflat hf)
  let L : (cochainQuasiIso R).Localization ⥤ (cochainQuasiIso S).Localization :=
    Localization.lift G hG (cochainQuasiIso R).Q
  have eL : ∀ X : CochainMod.{u} R,
      L.obj ((cochainQuasiIso R).Q.obj X) ≅
        (cochainQuasiIso S).Q.obj (baseChangeCochain φ X) :=
    fun X => (Localization.fac G hG (cochainQuasiIso R).Q).app X
  have isoQ : ∀ {X Y : CochainMod.{u} S}, (X ≅ Y) →
      Nonempty ((cochainQuasiIso S).Q.obj X ≅ (cochainQuasiIso S).Q.obj Y) :=
    fun e => ⟨(cochainQuasiIso S).Q.mapIso e⟩
  induction hC with
  | zero => exact .ofIso .zero (isoQ (baseChangeZeroIso φ).symm)
  | unit => exact .ofIso .unit (isoQ (baseChangeUnitIso φ).symm)
  | shift k _ ih => exact .ofIso (.shift k ih) (isoQ (baseChangeShiftIso φ _ k).symm)
  | cone f _ _ ih₁ ih₂ => exact .ofIso (.cone _ ih₁ ih₂) (isoQ (baseChangeConeIso φ f).symm)
  | ofIso _ he ih =>
      obtain ⟨e⟩ := he
      exact .ofIso ih ⟨(eL _).symm ≪≫ L.mapIso e ≪≫ eL _⟩
  | retract i r hir _ ih =>
      refine .retract ((eL _).inv ≫ L.map i ≫ (eL _).hom)
        ((eL _).inv ≫ L.map r ≫ (eL _).hom) ?_ ih
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [← Category.assoc (L.map i), ← L.map_comp, hir, L.map_id, Category.id_comp,
        Iso.inv_hom_id]

private theorem isPerfectComplex_of_quasiIso_right {R : Type u} [CommRing R]
    {M N : CochainMod.{u} R} (f : CochainHom M N) (hf : IsQuasiIso f)
    (hN : IsPerfectComplex R N) : IsPerfectComplex R M := by
  have _ : IsIso ((cochainQuasiIso R).Q.map f) :=
    Localization.inverts (cochainQuasiIso R).Q (cochainQuasiIso R) f hf
  exact .ofIso hN ⟨(asIso ((cochainQuasiIso R).Q.map f)).symm⟩

private theorem isPerfectComplex_of_quasiIso_left {R : Type u} [CommRing R]
    {M N : CochainMod.{u} R} (f : CochainHom M N) (hf : IsQuasiIso f)
    (hM : IsPerfectComplex R M) : IsPerfectComplex R N := by
  have _ : IsIso ((cochainQuasiIso R).Q.map f) :=
    Localization.inverts (cochainQuasiIso R).Q (cochainQuasiIso R) f hf
  exact .ofIso hM ⟨asIso ((cochainQuasiIso R).Q.map f)⟩

private theorem isLocallyProper_of_quasiEquiv {R : Type u} [CommRing R]
    {Q T : DGCat.{u} R} (p : Q ⟶ T) (hp : quasiEquiv R p) (hT : IsLocallyProper T) :
    IsLocallyProper Q :=
  fun x y => isPerfectComplex_of_quasiIso_right (p.onHom x y) (hp.1 x y) (hT (p.onObj x) (p.onObj
    y))

private theorem flat_baseChange_isLocallyProper {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (hflat : @Module.Flat R S _ _ (RingHom.toAlgebra φ).toModule)
    {Q : DGCat.{u} R} (hQ : IsLocallyProper Q) :
    IsLocallyProper (baseChange φ Q) :=
  fun x y => flat_baseChange_isPerfectComplex φ hflat (hQ x y)

private def bilinAssocL {S A B C AB D : Type u} [CommRing S]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup AB] [AddCommGroup D]
    [Module S A] [Module S B] [Module S C] [Module S AB] [Module S D]
    (b1 : AB →ₗ[S] C →ₗ[S] D) (bpq : A →ₗ[S] B →ₗ[S] AB) :
    A →ₗ[S] B →ₗ[S] C →ₗ[S] D where
  toFun u := b1.comp (bpq u)
  map_add' u v := LinearMap.ext (fun p => LinearMap.ext (fun q =>
    (congrArg (fun k => b1 k q) (LinearMap.map_add₂ bpq u v p)).trans
      (LinearMap.map_add₂ b1 (bpq u p) (bpq v p) q)))
  map_smul' s u := LinearMap.ext (fun p => LinearMap.ext (fun q =>
    (congrArg (fun k => b1 k q) (LinearMap.map_smul₂ bpq s u p)).trans
      (LinearMap.map_smul₂ b1 s (bpq u p) q)))

private def bilinAssocR {S A B C BC D : Type u} [CommRing S]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup BC] [AddCommGroup D]
    [Module S A] [Module S B] [Module S C] [Module S BC] [Module S D]
    (b2 : A →ₗ[S] BC →ₗ[S] D) (bqr : B →ₗ[S] C →ₗ[S] BC) :
    A →ₗ[S] B →ₗ[S] C →ₗ[S] D where
  toFun u := bqr.compr₂ (b2 u)
  map_add' u v := LinearMap.ext (fun p => LinearMap.ext (fun q =>
    LinearMap.map_add₂ b2 u v (bqr p q)))
  map_smul' s u := LinearMap.ext (fun p => LinearMap.ext (fun q =>
    LinearMap.map_smul₂ b2 s u (bqr p q)))

private noncomputable def baseChangeBimod {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) {Q : DGCat.{u} R} (B : DGBimodule Q) :
    DGBimodule (baseChange φ Q) where
  val x y := baseChangeCochain φ (B.val x y)
  actL h := let _ : Algebra R S := RingHom.toAlgebra φ; baseChangeBilin (B.actL h)
  actR h := let _ : Algebra R S := RingHom.toAlgebra φ; baseChangeBilin (B.actR h)
  actL_id x y q u :=
    let _ : Algebra R S := RingHom.toAlgebra φ
    tmul_eq1 (baseChangeBilin (B.actL (x := x) (y := y) (y' := y) (zero_add q))
        ((1 : S) ⊗ₜ[R] Q.idElem y)) LinearMap.id
      (fun s b => congrArg₂ (TensorProduct.tmul R) (one_mul s) (B.actL_id x y q b)) u
  actR_id x y p u :=
    let _ : Algebra R S := RingHom.toAlgebra φ
    tmul_eq1 ((baseChangeBilin (B.actR (x' := x) (x := x) (y := y) (add_zero p))).flip
        ((1 : S) ⊗ₜ[R] Q.idElem x)) LinearMap.id
      (fun s b => congrArg₂ (TensorProduct.tmul R) (mul_one s) (B.actR_id x y p b)) u
  actL_comp {x y₀ y₁ y₂ _ _ _ _ _ _} hpq hqr h₁ h₂ g₁ g₂ b :=
    let _ : Algebra R S := RingHom.toAlgebra φ
    tmul_eq3
      (bilinAssocL (baseChangeBilin (B.actL (x := x) (y := y₀) (y' := y₂) h₁))
        (baseChangeBilin (Q.comp (x := y₀) (y := y₁) (z := y₂) hpq)))
      (bilinAssocR (baseChangeBilin (B.actL (x := x) (y := y₁) (y' := y₂) h₂))
        (baseChangeBilin (B.actL (x := x) (y := y₀) (y' := y₁) hqr)))
      (fun s₁ u₁ s₂ u₂ s₃ u₃ => congrArg₂ (TensorProduct.tmul R) (mul_assoc s₁ s₂ s₃)
        (B.actL_comp hpq hqr h₁ h₂ u₁ u₂ u₃)) g₁ g₂ b
  actR_comp {x₀ x₁ x₂ y _ _ _ _ _ _} hpq hqr h₁ h₂ b f₁ f₂ :=
    let _ : Algebra R S := RingHom.toAlgebra φ
    tmul_eq3
      (bilinAssocL (baseChangeBilin (B.actR (x' := x₀) (x := x₁) (y := y) h₁))
        (baseChangeBilin (B.actR (x' := x₁) (x := x₂) (y := y) hpq)))
      (bilinAssocR (baseChangeBilin (B.actR (x' := x₀) (x := x₂) (y := y) h₂))
        (baseChangeBilin (Q.comp (x := x₀) (y := x₁) (z := x₂) hqr)))
      (fun s₁ u₁ s₂ u₂ s₃ u₃ => congrArg₂ (TensorProduct.tmul R) (mul_assoc s₁ s₂ s₃)
        (B.actR_comp hpq hqr h₁ h₂ u₁ u₂ u₃)) b f₁ f₂
  actL_actR {x' x y y' _ _ _ _ _ _} hpq hqr h₁ h₂ g b f :=
    let _ : Algebra R S := RingHom.toAlgebra φ
    tmul_eq3
      (bilinAssocL (baseChangeBilin (B.actR (x' := x') (x := x) (y := y') h₁))
        (baseChangeBilin (B.actL (x := x) (y := y) (y' := y') hpq)))
      (bilinAssocR (baseChangeBilin (B.actL (x := x') (y := y) (y' := y') h₂))
        (baseChangeBilin (B.actR (x' := x') (x := x) (y := y) hqr)))
      (fun s₁ u₁ s₂ u₂ s₃ u₃ => congrArg₂ (TensorProduct.tmul R) (mul_assoc s₁ s₂ s₃)
        (B.actL_actR hpq hqr h₁ h₂ u₁ u₂ u₃)) g b f
  diff_actL {x y y' p q pq} h g b :=
    let _ : Algebra R S := RingHom.toAlgebra φ
    let h1 : (p + 1) + q = pq + 1 := (add_right_comm p 1 q).trans (congrArg (· + 1) h)
    let h2 : p + (q + 1) = pq + 1 := (add_assoc p q 1).symm.trans (congrArg (· + 1) h)
    let K1 : TensorProduct R S ((Q.hom y y').obj p) →ₗ[S]
        TensorProduct R S ((B.val x y).obj q) →ₗ[S]
        TensorProduct R S ((B.val x y').obj (pq + 1)) :=
      (baseChangeBilin (B.actL h1)).comp (LinearMap.baseChange S ((Q.hom y y').diff p))
    let K2 : TensorProduct R S ((Q.hom y y').obj p) →ₗ[S]
        TensorProduct R S ((B.val x y).obj q) →ₗ[S]
        TensorProduct R S ((B.val x y').obj (pq + 1)) :=
      LinearMap.flip ((LinearMap.flip (baseChangeBilin (B.actL h2))).comp
        (LinearMap.baseChange S ((B.val x y).diff q)))
    tmul_eq2 ((baseChangeBilin (B.actL h)).compr₂ (LinearMap.baseChange S ((B.val x y').diff pq)))
      (K1 + koszulSign p • K2)
      (fun s₁ u₁ s₂ u₂ =>
        (congrArg ((s₁ * s₂) ⊗ₜ[R] ·) (B.diff_actL h u₁ u₂)).trans
          ((TensorProduct.tmul_add _ _ _).trans
            (congrArg (_ + ·) (map_zsmul (TensorProduct.mk R S _ (s₁ * s₂)) _ _)))) g b
  diff_actR {x' x y p q pq} h b f :=
    let _ : Algebra R S := RingHom.toAlgebra φ
    let h1 : (p + 1) + q = pq + 1 := (add_right_comm p 1 q).trans (congrArg (· + 1) h)
    let h2 : p + (q + 1) = pq + 1 := (add_assoc p q 1).symm.trans (congrArg (· + 1) h)
    let K1 : TensorProduct R S ((B.val x y).obj p) →ₗ[S]
        TensorProduct R S ((Q.hom x' x).obj q) →ₗ[S]
        TensorProduct R S ((B.val x' y).obj (pq + 1)) :=
      (baseChangeBilin (B.actR h1)).comp (LinearMap.baseChange S ((B.val x y).diff p))
    let K2 : TensorProduct R S ((B.val x y).obj p) →ₗ[S]
        TensorProduct R S ((Q.hom x' x).obj q) →ₗ[S]
        TensorProduct R S ((B.val x' y).obj (pq + 1)) :=
      LinearMap.flip ((LinearMap.flip (baseChangeBilin (B.actR h2))).comp
        (LinearMap.baseChange S ((Q.hom x' x).diff q)))
    tmul_eq2 ((baseChangeBilin (B.actR h)).compr₂ (LinearMap.baseChange S ((B.val x' y).diff pq)))
      (K1 + koszulSign p • K2)
      (fun s₁ u₁ s₂ u₂ =>
        (congrArg ((s₁ * s₂) ⊗ₜ[R] ·) (B.diff_actR h u₁ u₂)).trans
          ((TensorProduct.tmul_add _ _ _).trans
            (congrArg (_ + ·) (map_zsmul (TensorProduct.mk R S _ (s₁ * s₂)) _ _)))) b f

private noncomputable def baseChangeBimodMap {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) {Q : DGCat.{u} R} {B₁ B₂ : DGBimodule Q} (u : B₁ ⟶ B₂) :
    baseChangeBimod φ B₁ ⟶ baseChangeBimod φ B₂ where
  app x y := baseChangeCochainMap φ (u.app x y)
  comm_actL {x y y' _ q pq} h g b :=
    let _ : Algebra R S := RingHom.toAlgebra φ
    tmul_eq2 ((baseChangeBilin (B₁.actL (x := x) (y := y) (y' := y') h)).compr₂
        (LinearMap.baseChange S ((u.app x y').app pq)))
      (LinearMap.flip ((LinearMap.flip (baseChangeBilin (B₂.actL h))).comp
        (LinearMap.baseChange S ((u.app x y).app q))))
      (fun s₁ v₁ s₂ v₂ => congrArg ((s₁ * s₂) ⊗ₜ[R] ·) (u.comm_actL h v₁ v₂)) g b
  comm_actR {x' x y p _ pq} h b f :=
    let _ : Algebra R S := RingHom.toAlgebra φ
    tmul_eq2 ((baseChangeBilin (B₁.actR (x' := x') (x := x) (y := y) h)).compr₂
        (LinearMap.baseChange S ((u.app x' y).app pq)))
      ((baseChangeBilin (B₂.actR h)).comp (LinearMap.baseChange S ((u.app x y).app p)))
      (fun s₁ v₁ s₂ v₂ => congrArg ((s₁ * s₂) ⊗ₜ[R] ·) (u.comm_actR h v₁ v₂)) b f

private noncomputable def baseChangeBimodFunctor {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (Q : DGCat.{u} R) : DGBimodule Q ⥤ DGBimodule (baseChange φ Q) where
  obj := baseChangeBimod φ
  map := baseChangeBimodMap φ
  map_id B := by
    change DGBimoduleHom.mk _ _ _ = DGBimoduleHom.mk _ _ _
    congr; funext x y; exact (baseChangeCochainFunctor φ).map_id (B.val x y)
  map_comp u v := by
    change DGBimoduleHom.mk _ _ _ = DGBimoduleHom.mk _ _ _
    congr; funext x y; exact (baseChangeCochainFunctor φ).map_comp (u.app x y) (v.app x y)

private def mkBimodIso {R : Type u} [CommRing R] {T : DGCat.{u} R}
    {B₁ B₂ : DGBimodule T}
    (e : ∀ (x y : T.Obj) (n : ℤ), (B₁.val x y).obj n ≃ₗ[R] (B₂.val x y).obj n)
    (hd : ∀ (x y : T.Obj) (n : ℤ) (b : (B₁.val x y).obj n),
      e x y (n + 1) ((B₁.val x y).diff n b) = (B₂.val x y).diff n (e x y n b))
    (hL : ∀ {x y y' : T.Obj} {p q pq : ℤ} (h : p + q = pq)
      (g : (T.hom y y').obj p) (b : (B₁.val x y).obj q),
      e x y' pq (B₁.actL h g b) = B₂.actL h g (e x y q b))
    (hR : ∀ {x' x y : T.Obj} {p q pq : ℤ} (h : p + q = pq)
      (b : (B₁.val x y).obj p) (f : (T.hom x' x).obj q),
      e x' y pq (B₁.actR h b f) = B₂.actR h (e x y p b) f) :
    B₁ ≅ B₂ where
  hom :=
    { app := fun x y => { app := fun n => (e x y n).toLinearMap, comm := hd x y }
      comm_actL := hL
      comm_actR := hR }
  inv :=
    { app := fun x y =>
        { app := fun n => (e x y n).symm.toLinearMap
          comm := fun n b => (e x y (n + 1)).injective
            (((e x y (n + 1)).apply_symm_apply _).trans
              ((congrArg ((B₂.val x y).diff n) ((e x y n).apply_symm_apply b)).symm.trans
                (hd x y n ((e x y n).symm b)).symm)) }
      comm_actL := fun {x y y' _ q pq} h g b => (e x y' pq).injective
        (((e x y' pq).apply_symm_apply _).trans
          ((hL h g ((e x y q).symm b)).trans
            (congrArg (B₂.actL h g) ((e x y q).apply_symm_apply b))).symm)
      comm_actR := fun {x' x y p _ pq} h b f => (e x' y pq).injective
        (((e x' y pq).apply_symm_apply _).trans
          ((hR h ((e x y p).symm b) f).trans
            (congrArg (fun k => B₂.actR h k f) ((e x y p).apply_symm_apply b))).symm) }
  hom_inv_id := by
    change DGBimoduleHom.mk _ _ _ = DGBimoduleHom.mk _ _ _
    congr; funext x y; change CochainHom.mk _ _ = CochainHom.mk _ _
    congr; funext n; ext b; exact (e x y n).symm_apply_apply b
  inv_hom_id := by
    change DGBimoduleHom.mk _ _ _ = DGBimoduleHom.mk _ _ _
    congr; funext x y; change CochainHom.mk _ _ = CochainHom.mk _ _
    congr; funext n; ext b; exact (e x y n).apply_symm_apply b

private noncomputable def bcTmul {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (M : CochainMod.{u} R) {n : ℤ} (s : S) (a : M.obj n) :
    (baseChangeCochain φ M).obj n :=
  let _ : Algebra R S := RingHom.toAlgebra φ
  s ⊗ₜ[R] a

private theorem bcTmul_add {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (M : CochainMod.{u} R) {n : ℤ} (s : S) (a b : M.obj n) :
    bcTmul φ M s (a + b) = bcTmul φ M s a + bcTmul φ M s b :=
  let _ : Algebra R S := RingHom.toAlgebra φ
  TensorProduct.tmul_add s a b

private theorem bcTmul_add_left {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (M : CochainMod.{u} R) {n : ℤ} (s₁ s₂ : S) (a : M.obj n) :
    bcTmul φ M (s₁ + s₂) a = bcTmul φ M s₁ a + bcTmul φ M s₂ a :=
  let _ : Algebra R S := RingHom.toAlgebra φ
  TensorProduct.add_tmul s₁ s₂ a

private theorem bcTmul_smul_right {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (M : CochainMod.{u} R) {n : ℤ} (s : S) (r : R) (a : M.obj n) :
    bcTmul φ M s (r • a) = φ r • bcTmul φ M s a :=
  let _ : Algebra R S := RingHom.toAlgebra φ
  (TensorProduct.smul_tmul r s a).symm.trans (congrArg (· ⊗ₜ[R] a) (Algebra.smul_def r s))

private theorem bcTmul_mul_left {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (M : CochainMod.{u} R) {n : ℤ} (s₁ s₂ : S) (a : M.obj n) :
    bcTmul φ M (s₁ * s₂) a = s₁ • bcTmul φ M s₂ a :=
  rfl

private theorem bcTmul_zsmul {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (M : CochainMod.{u} R) {n : ℤ} (s : S) (k : ℤ) (a : M.obj n) :
    bcTmul φ M s (k • a) = k • bcTmul φ M s a :=
  let _ : Algebra R S := RingHom.toAlgebra φ
  map_zsmul (TensorProduct.mk R S (M.obj n) s) k a

private noncomputable def bcTensorStep {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (M N : CochainMod.{u} R) (n : ℤ) (s : S) :
    (tensorCochain M N).obj n →ₗ[R]
      ResWrap φ ((tensorCochain (baseChangeCochain φ M) (baseChangeCochain φ N)).obj n) :=
  let MS := baseChangeCochain φ M
  let NS := baseChangeCochain φ N
  DirectSum.toModule R (Bideg n) (ResWrap φ ((tensorCochain MS NS).obj n)) (fun c =>
    TensorProduct.lift
      { toFun := fun a =>
          { toFun := fun b =>
              ⟨tensorIncl MS NS c.2 (bcTmul φ M s a) (bcTmul φ N 1 b)⟩
            map_add' := fun b₁ b₂ => congrArg ResWrap.mk (by
              show tensorIncl MS NS c.2 (bcTmul φ M s a) (bcTmul φ N 1 (b₁ + b₂)) = _
              rw [bcTmul_add, map_add]; rfl)
            map_smul' := fun r b => congrArg ResWrap.mk (by
              show tensorIncl MS NS c.2 (bcTmul φ M s a) (bcTmul φ N 1 (r • b)) =
                φ r • tensorIncl MS NS c.2 (bcTmul φ M s a) (bcTmul φ N 1 b)
              rw [bcTmul_smul_right, map_smul]) }
        map_add' := fun a₁ a₂ => LinearMap.ext (fun b => congrArg ResWrap.mk (by
          show tensorIncl MS NS c.2 (bcTmul φ M s (a₁ + a₂)) (bcTmul φ N 1 b) = _
          rw [bcTmul_add, LinearMap.map_add₂]; rfl))
        map_smul' := fun r a => LinearMap.ext (fun b => congrArg ResWrap.mk (by
          show tensorIncl MS NS c.2 (bcTmul φ M s (r • a)) (bcTmul φ N 1 b) =
            φ r • tensorIncl MS NS c.2 (bcTmul φ M s a) (bcTmul φ N 1 b)
          rw [bcTmul_smul_right, LinearMap.map_smul₂])) })

private theorem bcTensorStep_incl {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (M N : CochainMod.{u} R) (n : ℤ) (s : S)
    (c : Bideg n) (a : M.obj c.1.1) (b : N.obj c.1.2) :
    (bcTensorStep φ M N n s (tensorIncl M N c.2 a b)).val =
      tensorIncl (baseChangeCochain φ M) (baseChangeCochain φ N) c.2
        (bcTmul φ M s a) (bcTmul φ N 1 b) :=
  congrArg ResWrap.val (DirectSum.toModule_lof R
    (M := fun d : Bideg n => TensorProduct R (M.obj d.1.1) (N.obj d.1.2))
    (N := ResWrap φ ((tensorCochain (baseChangeCochain φ M) (baseChangeCochain φ N)).obj n))
    (φ := _) c (a ⊗ₜ[R] b))

private noncomputable def bcTensorFwd {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (M N : CochainMod.{u} R) (n : ℤ) :
    (baseChangeCochain φ (tensorCochain M N)).obj n →ₗ[S]
      (tensorCochain (baseChangeCochain φ M) (baseChangeCochain φ N)).obj n :=
  let _ : Algebra R S := RingHom.toAlgebra φ
  let TS := (tensorCochain (baseChangeCochain φ M) (baseChangeCochain φ N)).obj n
  let _ : IsScalarTower R S (ResWrap φ TS) := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let unW : ResWrap φ TS →ₗ[S] TS :=
    { toFun := ResWrap.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  unW.comp (TensorProduct.AlgebraTensorModule.lift
    { toFun := bcTensorStep φ M N n
      map_add' := fun s₁ s₂ => DirectSum.linearMap_ext R (fun (c : Bideg n) =>
        TensorProduct.ext' (fun a b => congrArg ResWrap.mk
          ((bcTensorStep_incl φ M N n (s₁ + s₂) c a b).trans
            ((congrArg (fun u => tensorIncl (baseChangeCochain φ M) (baseChangeCochain φ N) c.2 u
                (bcTmul φ N 1 b)) (bcTmul_add_left φ M s₁ s₂ a)).trans
              ((LinearMap.map_add₂ (tensorIncl (baseChangeCochain φ M) (baseChangeCochain φ N) c.2)
                  (bcTmul φ M s₁ a) (bcTmul φ M s₂ a) (bcTmul φ N 1 b)).trans
                (congrArg₂ (· + ·)
                  (bcTensorStep_incl φ M N n s₁ c a b).symm
                  (bcTensorStep_incl φ M N n s₂ c a b).symm))))))
      map_smul' := fun s₁ s₂ => DirectSum.linearMap_ext R (fun (c : Bideg n) =>
        TensorProduct.ext' (fun a b => congrArg ResWrap.mk
          ((bcTensorStep_incl φ M N n (s₁ * s₂) c a b).trans
            ((congrArg (fun u => tensorIncl (baseChangeCochain φ M) (baseChangeCochain φ N) c.2 u
                (bcTmul φ N 1 b)) (bcTmul_mul_left φ M s₁ s₂ a)).trans
              ((LinearMap.map_smul₂ (tensorIncl (baseChangeCochain φ M) (baseChangeCochain φ N) c.2)
                  s₁ (bcTmul φ M s₂ a) (bcTmul φ N 1 b)).trans
                (congrArg (s₁ • ·)
                  (bcTensorStep_incl φ M N n s₂ c a b).symm)))))) })

private theorem bcTensorFwd_incl {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (M N : CochainMod.{u} R) (n : ℤ) (s : S)
    (c : Bideg n) (a : M.obj c.1.1) (b : N.obj c.1.2) :
    bcTensorFwd φ M N n (bcTmul φ (tensorCochain M N) s (tensorIncl M N c.2 a b)) =
      tensorIncl (baseChangeCochain φ M) (baseChangeCochain φ N) c.2
        (bcTmul φ M s a) (bcTmul φ N 1 b) :=
  bcTensorStep_incl φ M N n s c a b

private noncomputable def bcTensorInv {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (M N : CochainMod.{u} R) (n : ℤ) :
    (tensorCochain (baseChangeCochain φ M) (baseChangeCochain φ N)).obj n →ₗ[S]
      (baseChangeCochain φ (tensorCochain M N)).obj n :=
  let _ : Algebra R S := RingHom.toAlgebra φ
  DirectSum.toModule S (Bideg n) (TensorProduct R S ((tensorCochain M N).obj n)) (fun c =>
    TensorProduct.lift (baseChangeBilin (S := S) (tensorIncl M N c.2)))

private theorem bcTensorInv_incl {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (M N : CochainMod.{u} R) (n : ℤ) (c : Bideg n)
    (s₁ : S) (a : M.obj c.1.1) (s₂ : S) (b : N.obj c.1.2) :
    bcTensorInv φ M N n
        (tensorIncl (baseChangeCochain φ M) (baseChangeCochain φ N) c.2
          (bcTmul φ M s₁ a) (bcTmul φ N s₂ b)) =
      bcTmul φ (tensorCochain M N) (s₁ * s₂) (tensorIncl M N c.2 a b) :=
  let _ : Algebra R S := RingHom.toAlgebra φ
  DirectSum.toModule_lof S
    (M := fun d : Bideg n =>
      TensorProduct S ((baseChangeCochain φ M).obj d.1.1) ((baseChangeCochain φ N).obj d.1.2))
    (N := TensorProduct R S ((tensorCochain M N).obj n))
    (φ := fun d => TensorProduct.lift (baseChangeBilin (S := S) (tensorIncl M N d.2)))
    c (bcTmul φ M s₁ a ⊗ₜ[S] bcTmul φ N s₂ b)

private theorem tensorIncl_smul_swap {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (M N : CochainMod.{u} R) {p q n : ℤ} (h : p + q = n)
    (s₁ : S) (a : M.obj p) (s₂ : S) (b : N.obj q) :
    tensorIncl (baseChangeCochain φ M) (baseChangeCochain φ N) h
        (bcTmul φ M (s₁ * s₂) a) (bcTmul φ N 1 b) =
      tensorIncl (baseChangeCochain φ M) (baseChangeCochain φ N) h
        (bcTmul φ M s₁ a) (bcTmul φ N s₂ b) := by
  have e1 : bcTmul φ M (s₁ * s₂) a = s₂ • bcTmul φ M s₁ a := by
    rw [mul_comm s₁ s₂, bcTmul_mul_left]
  have e2 : bcTmul φ N s₂ b = s₂ • bcTmul φ N 1 b := by
    rw [← bcTmul_mul_left, mul_one]
  rw [e1, e2, LinearMap.map_smul₂, map_smul]

private noncomputable def baseChangeTensorEquiv {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (M N : CochainMod.{u} R) (n : ℤ) :
    (baseChangeCochain φ (tensorCochain M N)).obj n ≃ₗ[S]
      (tensorCochain (baseChangeCochain φ M) (baseChangeCochain φ N)).obj n :=
  let _ : Algebra R S := RingHom.toAlgebra φ
  LinearEquiv.ofLinearMap (bcTensorFwd φ M N n) (bcTensorInv φ M N n)
    (DirectSum.linearMap_ext S (fun (c : Bideg n) => TensorProduct.ext' (fun u v =>
      let MS := baseChangeCochain φ M
      let NS := baseChangeCochain φ N
      tmul_eq2
        ((tensorIncl MS NS c.2).compr₂ ((bcTensorFwd φ M N n).comp (bcTensorInv φ M N n)))
        (tensorIncl MS NS c.2)
        (fun s₁ a s₂ b =>
          (congrArg (bcTensorFwd φ M N n) (bcTensorInv_incl φ M N n c s₁ a s₂ b)).trans
            ((bcTensorFwd_incl φ M N n (s₁ * s₂) c a b).trans
              (tensorIncl_smul_swap φ M N c.2 s₁ a s₂ b))) u v)))
    (LinearMap.ext (tmul_eq1 ((bcTensorInv φ M N n).comp (bcTensorFwd φ M N n)) LinearMap.id
      (fun s z => by
        let wInv : TensorProduct R S ((tensorCochain M N).obj n) →ₗ[R]
            ResWrap φ (TensorProduct R S ((tensorCochain M N).obj n)) :=
          { toFun := fun t => ⟨t⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        let invR : ResWrap φ ((tensorCochain (baseChangeCochain φ M)
              (baseChangeCochain φ N)).obj n) →ₗ[R]
            ResWrap φ (TensorProduct R S ((tensorCochain M N).obj n)) :=
          { toFun := fun t => ⟨bcTensorInv φ M N n t.1⟩
            map_add' := fun a b => congrArg ResWrap.mk (map_add _ a.1 b.1)
            map_smul' := fun r a => congrArg ResWrap.mk (map_smul _ (φ r) a.1) }
        have heq : invR.comp (bcTensorStep φ M N n s) =
            wInv.comp (TensorProduct.mk R S ((tensorCochain M N).obj n) s) :=
          DirectSum.linearMap_ext R (fun (c : Bideg n) => TensorProduct.ext' (fun a b =>
            congrArg ResWrap.mk
              ((congrArg (bcTensorInv φ M N n) (bcTensorStep_incl φ M N n s c a b)).trans
                ((bcTensorInv_incl φ M N n c s a 1 b).trans
                  (congrArg (fun t => bcTmul φ (tensorCochain M N) t (tensorIncl M N c.2 a b))
                    (mul_one s))))))
        exact congrArg (fun K => (K z).1) heq)))

private def mkResLin {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    {M V : Type u} [AddCommGroup M] [Module R M] [AddCommGroup V] [Module S V]
    (fn : M → V) (ha : ∀ a b, fn (a + b) = fn a + fn b)
    (hs : ∀ r a, fn (r • a) = φ r • fn a) : M →ₗ[R] ResWrap φ V where
  toFun m := ⟨fn m⟩
  map_add' a b := congrArg ResWrap.mk (ha a b)
  map_smul' r a := congrArg ResWrap.mk (hs r a)

private theorem tensorDiff_incl {R : Type u} [CommRing R]
    (M N : CochainMod.{u} R) {n : ℤ} (c : Bideg n) (a : M.obj c.1.1) (b : N.obj c.1.2) :
    tensorDiff M N n (tensorIncl M N c.2 a b) =
      tensorIncl M N ((add_right_comm c.1.1 1 c.1.2).trans (congrArg (· + 1) c.2))
        (M.diff c.1.1 a) b +
      koszulSign c.1.1 • tensorIncl M N
        ((add_assoc c.1.1 c.1.2 1).symm.trans (congrArg (· + 1) c.2))
        a (N.diff c.1.2 b) :=
  DirectSum.toModule_lof R
    (M := fun d : Bideg n => TensorProduct R (M.obj d.1.1) (N.obj d.1.2))
    (N := (tensorCochain M N).obj (n + 1)) (φ := _) c (a ⊗ₜ[R] b)

private theorem repActL_incl {R : Type u} [CommRing R] (T : DGCat.{u} R)
    (y₀ x₀ x y y' : T.Obj) {p q pq : ℤ} (h : p + q = pq) (g : (T.hom y y').obj p)
    (c : Bideg q) (a : (T.hom y₀ y).obj c.1.1) (b : (T.hom x x₀).obj c.1.2) :
    (repBimodule T y₀ x₀).actL h g (tensorIncl (T.hom y₀ y) (T.hom x x₀) c.2 a b) =
      tensorIncl (T.hom y₀ y') (T.hom x x₀)
        ((add_assoc p c.1.1 c.1.2).trans ((congrArg (p + ·) c.2).trans h))
        (T.comp rfl g a) b :=
  DirectSum.toModule_lof R
    (M := fun d : Bideg q => TensorProduct R ((T.hom y₀ y).obj d.1.1) ((T.hom x x₀).obj d.1.2))
    (N := ((repBimodule T y₀ x₀).val x y').obj pq) (φ := _) c (a ⊗ₜ[R] b)

private theorem repActR_incl {R : Type u} [CommRing R] (T : DGCat.{u} R)
    (y₀ x₀ x' x y : T.Obj) {p q pq : ℤ} (h : p + q = pq)
    (c : Bideg p) (a : (T.hom y₀ y).obj c.1.1) (b : (T.hom x x₀).obj c.1.2)
    (f : (T.hom x' x).obj q) :
    (repBimodule T y₀ x₀).actR h (tensorIncl (T.hom y₀ y) (T.hom x x₀) c.2 a b) f =
      tensorIncl (T.hom y₀ y) (T.hom x' x₀)
        ((add_assoc c.1.1 c.1.2 q).symm.trans ((congrArg (· + q) c.2).trans h))
        a (T.comp rfl b f) :=
  DirectSum.toModule_lof R
    (M := fun d : Bideg p => TensorProduct R ((T.hom y₀ y).obj d.1.1) ((T.hom x x₀).obj d.1.2))
    (N := ((repBimodule T y₀ x₀).val x' y).obj pq) (φ := _) c (a ⊗ₜ[R] b)

private theorem bcTensorFwd_diff {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (M N : CochainMod.{u} R) (n : ℤ)
    (w : (baseChangeCochain φ (tensorCochain M N)).obj n) :
    bcTensorFwd φ M N (n + 1) ((baseChangeCochain φ (tensorCochain M N)).diff n w) =
      tensorDiff (baseChangeCochain φ M) (baseChangeCochain φ N) n (bcTensorFwd φ M N n w) :=
  let _ : Algebra R S := RingHom.toAlgebra φ
  tmul_eq1 ((bcTensorFwd φ M N (n + 1)).comp (LinearMap.baseChange S (tensorDiff M N n)))
    ((tensorDiff (baseChangeCochain φ M) (baseChangeCochain φ N) n).comp (bcTensorFwd φ M N n))
    (fun s z => by
      let L1 := mkResLin φ (fun t => bcTensorFwd φ M N (n + 1)
          (bcTmul φ (tensorCochain M N) s (tensorDiff M N n t)))
        (fun a b => (congrArg (fun k => bcTensorFwd φ _ _ _ (bcTmul φ _ _ k)) (map_add _ a b)).trans
          ((congrArg (bcTensorFwd φ _ _ _) (bcTmul_add φ _ _ _ _)).trans (map_add _ _ _)))
        (fun r a => (congrArg (fun k =>
          bcTensorFwd φ _ _ _ (bcTmul φ _ _ k)) (map_smul _ r a)).trans
          ((congrArg (bcTensorFwd φ _ _ _) (bcTmul_smul_right φ _ _ r _)).trans (map_smul _ (φ r)
            _)))
      let L2 := mkResLin φ (fun t => tensorDiff (baseChangeCochain φ M) (baseChangeCochain φ N) n
          (bcTensorFwd φ M N n (bcTmul φ (tensorCochain M N) s t)))
        (fun a b => (congrArg (fun k =>
          tensorDiff _ _ n (bcTensorFwd φ M N n k)) (bcTmul_add φ _ s a b)).trans
          ((congrArg (tensorDiff _ _ n) (map_add _ _ _)).trans (map_add _ _ _)))
        (fun r a => (congrArg (fun k =>
          tensorDiff _ _ n (bcTensorFwd φ M N n k)) (bcTmul_smul_right φ _ s r a)).trans
          ((congrArg (tensorDiff _ _ n) (map_smul _ (φ r) _)).trans (map_smul _ (φ r) _)))
      have hL : L1 = L2 := DirectSum.linearMap_ext R (fun (c : Bideg n) =>
        TensorProduct.ext' (fun a b => congrArg ResWrap.mk (by
          let c1 : Bideg (n + 1) :=
            ⟨(c.1.1 + 1, c.1.2), (add_right_comm c.1.1 1 c.1.2).trans (congrArg (· + 1) c.2)⟩
          let c2 : Bideg (n + 1) :=
            ⟨(c.1.1, c.1.2 + 1), (add_assoc c.1.1 c.1.2 1).symm.trans (congrArg (· + 1) c.2)⟩
          show bcTensorFwd φ M N (n + 1)
              (bcTmul φ (tensorCochain M N) s (tensorDiff M N n (tensorIncl M N c.2 a b))) =
            tensorDiff (baseChangeCochain φ M) (baseChangeCochain φ N) n
              (bcTensorFwd φ M N n (bcTmul φ (tensorCochain M N) s (tensorIncl M N c.2 a b)))
          let u1 : (tensorCochain M N).obj (n + 1) :=
            tensorIncl M N c1.2 (M.diff c.1.1 a) b
          let u2 : (tensorCochain M N).obj (n + 1) :=
            tensorIncl M N c2.2 a (N.diff c.1.2 b)
          have hd0 : tensorDiff M N n (tensorIncl M N c.2 a b) = u1 + koszulSign c.1.1 • u2 :=
            tensorDiff_incl M N c a b
          refine (congrArg (fun k => bcTensorFwd φ M N (n + 1) (bcTmul φ (tensorCochain M N) s k))
            hd0).trans ?_
          refine ((congrArg (bcTensorFwd φ M N (n + 1))
            ((bcTmul_add φ (tensorCochain M N) s u1 (koszulSign c.1.1 • u2)).trans
              (congrArg (_ +
                ·) (bcTmul_zsmul φ (tensorCochain M N) s (koszulSign c.1.1) u2)))).trans
            ((map_add (bcTensorFwd φ M N (n + 1)) _ _).trans
              (congrArg (_ + ·) (map_zsmul (bcTensorFwd φ M N (n +
                1)) (koszulSign c.1.1) _)))).trans ?_
          rw [bcTensorFwd_incl φ M N (n + 1) s c1 (M.diff c.1.1 a) b,
            bcTensorFwd_incl φ M N (n + 1) s c2 a (N.diff c.1.2 b),
            bcTensorFwd_incl φ M N n s c a b]
          exact (tensorDiff_incl (baseChangeCochain φ M) (baseChangeCochain φ N) c
            (bcTmul φ M s a) (bcTmul φ N 1 b)).symm)))
      exact congrArg (fun K => (K z).1) hL) w

private noncomputable def baseChangeRepBimodIso {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (Q : DGCat.{u} R) (y₀ x₀ : Q.Obj) :
    baseChangeBimod φ (repBimodule Q y₀ x₀) ≅ repBimodule (baseChange φ Q) y₀ x₀ :=
  let _ : Algebra R S := RingHom.toAlgebra φ
  mkBimodIso (fun x y n => baseChangeTensorEquiv φ (Q.hom y₀ y) (Q.hom x x₀) n)
    (fun x y n w => bcTensorFwd_diff φ (Q.hom y₀ y) (Q.hom x x₀) n w)
    (fun {x y y' : Q.Obj} {p q pq} h g w =>
      tmul_eq2 ((baseChangeBilin ((repBimodule Q y₀ x₀).actL (x := x) (y := y) (y' := y') h)).compr₂
          (bcTensorFwd φ (Q.hom y₀ y') (Q.hom x x₀) pq))
        (LinearMap.flip ((LinearMap.flip ((repBimodule (baseChange φ Q) y₀ x₀).actL h)).comp
          (bcTensorFwd φ (Q.hom y₀ y) (Q.hom x x₀) q)))
        (fun s₁ g₀ s₂ z => by
          let T1 := tensorCochain (Q.hom y₀ y') (Q.hom x x₀)
          let T0 := tensorCochain (Q.hom y₀ y) (Q.hom x x₀)
          let L1 := mkResLin φ (fun t => bcTensorFwd φ (Q.hom y₀ y') (Q.hom x x₀) pq
              (bcTmul φ T1 (s₁ * s₂) ((repBimodule Q y₀ x₀).actL h g₀ t)))
            (fun a b => (congrArg (fun k =>
              bcTensorFwd φ _ _ _ (bcTmul φ _ _ k)) (map_add _ a b)).trans
              ((congrArg (bcTensorFwd φ _ _ _) (bcTmul_add φ _ _ _ _)).trans (map_add _ _ _)))
            (fun r a => (congrArg (fun k =>
              bcTensorFwd φ _ _ _ (bcTmul φ _ _ k)) (map_smul _ r a)).trans
              ((congrArg (bcTensorFwd φ _ _ _) (bcTmul_smul_right φ _ _ r _)).trans (map_smul _ (φ
                r) _)))
          let L2 := mkResLin φ (fun t => (repBimodule (baseChange φ Q) y₀ x₀).actL
              (x := x) (y := y) (y' := y') h (bcTmul φ (Q.hom y y') s₁ g₀)
              (bcTensorFwd φ (Q.hom y₀ y) (Q.hom x x₀) q (bcTmul φ T0 s₂ t)))
            (fun a b => (congrArg (fun k =>
              (repBimodule (baseChange φ Q) y₀ x₀).actL h (bcTmul φ (Q.hom y y') s₁ g₀) (bcTensorFwd
                φ _ _ q k)) (bcTmul_add φ T0 s₂ a b)).trans
              ((congrArg ((repBimodule (baseChange φ Q) y₀ x₀).actL h (bcTmul φ (Q.hom y y') s₁ g₀))
                (map_add _ _ _)).trans (map_add _ _ _)))
            (fun r a => (congrArg (fun k =>
              (repBimodule (baseChange φ Q) y₀ x₀).actL h (bcTmul φ (Q.hom y y') s₁ g₀) (bcTensorFwd
                φ _ _ q k)) (bcTmul_smul_right φ T0 s₂ r a)).trans
              ((congrArg ((repBimodule (baseChange φ Q) y₀ x₀).actL h (bcTmul φ (Q.hom y y') s₁ g₀))
                (map_smul _ (φ r) _)).trans (map_smul _ (φ r) _)))
          have hL : L1 = L2 := DirectSum.linearMap_ext R (fun (c : Bideg q) =>
            TensorProduct.ext' (fun a b => congrArg ResWrap.mk (by
              let c' : Bideg pq := ⟨(p + c.1.1, c.1.2),
                (add_assoc p c.1.1 c.1.2).trans ((congrArg (p + ·) c.2).trans h)⟩
              exact ((congrArg (fun v => bcTensorFwd φ (Q.hom y₀ y') (Q.hom x x₀) pq
                  (bcTmul φ T1 (s₁ * s₂) v)) (repActL_incl Q y₀ x₀ x y y' h g₀ c a b)).trans
                (bcTensorFwd_incl φ (Q.hom y₀ y') (Q.hom x x₀) pq (s₁ * s₂) c'
                  (Q.comp rfl g₀ a) b)).trans
                ((repActL_incl (baseChange φ Q) y₀ x₀ x y y' h (bcTmul φ (Q.hom y y') s₁ g₀) c
                    (bcTmul φ (Q.hom y₀ y) s₂ a) (bcTmul φ (Q.hom x x₀) 1 b)).symm.trans
                  (congrArg ((repBimodule (baseChange φ Q) y₀ x₀).actL h
                      (bcTmul φ (Q.hom y y') s₁ g₀))
                    (bcTensorFwd_incl φ (Q.hom y₀ y) (Q.hom x x₀) q s₂ c a b).symm)))))
          exact congrArg (fun K => (K z).1) hL) g w)
    (fun {x' x y : Q.Obj} {p q pq} h w f =>
      tmul_eq2 ((baseChangeBilin ((repBimodule Q y₀ x₀).actR (x' := x') (x := x) (y := y) h)).compr₂
          (bcTensorFwd φ (Q.hom y₀ y) (Q.hom x' x₀) pq))
        (((repBimodule (baseChange φ Q) y₀ x₀).actR h).comp
          (bcTensorFwd φ (Q.hom y₀ y) (Q.hom x x₀) p))
        (fun s₁ z s₂ f₀ => by
          let T1 := tensorCochain (Q.hom y₀ y) (Q.hom x' x₀)
          let T0 := tensorCochain (Q.hom y₀ y) (Q.hom x x₀)
          let L1 := mkResLin φ (fun t => bcTensorFwd φ (Q.hom y₀ y) (Q.hom x' x₀) pq
              (bcTmul φ T1 (s₁ * s₂) ((repBimodule Q y₀ x₀).actR h t f₀)))
            (fun a b => (congrArg (fun k =>
              bcTensorFwd φ _ _ _ (bcTmul φ _ _ k)) (LinearMap.map_add₂ ((repBimodule Q y₀ x₀).actR
                h) a b f₀)).trans
              ((congrArg (bcTensorFwd φ _ _ _) (bcTmul_add φ _ _ _ _)).trans (map_add _ _ _)))
            (fun r a => (congrArg (fun k =>
              bcTensorFwd φ _ _ _ (bcTmul φ _ _ k)) (LinearMap.map_smul₂ ((repBimodule Q y₀ x₀).actR
                h) r a f₀)).trans
              ((congrArg (bcTensorFwd φ _ _ _) (bcTmul_smul_right φ _ _ r _)).trans (map_smul _ (φ
                r) _)))
          let L2 := mkResLin φ (fun t => (repBimodule (baseChange φ Q) y₀ x₀).actR
              (x' := x') (x := x) (y := y) h
              (bcTensorFwd φ (Q.hom y₀ y) (Q.hom x x₀) p (bcTmul φ T0 s₁ t))
              (bcTmul φ (Q.hom x' x) s₂ f₀))
            (fun a b => (congrArg (fun k =>
              (repBimodule (baseChange φ Q) y₀ x₀).actR h (bcTensorFwd φ _ _ p k) (bcTmul φ (Q.hom
                x' x) s₂ f₀)) (bcTmul_add φ T0 s₁ a b)).trans
              ((congrArg (fun k =>
                (repBimodule (baseChange φ Q) y₀ x₀).actR h k (bcTmul φ (Q.hom x' x) s₂ f₀))
                  (map_add _ _ _)).trans (LinearMap.map_add₂ _ _ _ _)))
            (fun r a => (congrArg (fun k =>
              (repBimodule (baseChange φ Q) y₀ x₀).actR h (bcTensorFwd φ _ _ p k) (bcTmul φ (Q.hom
                x' x) s₂ f₀)) (bcTmul_smul_right φ T0 s₁ r a)).trans
              ((congrArg (fun k =>
                (repBimodule (baseChange φ Q) y₀ x₀).actR h k (bcTmul φ (Q.hom x' x) s₂ f₀))
                  (map_smul _ (φ r) _)).trans (LinearMap.map_smul₂ _ (φ r) _ _)))
          have hL : L1 = L2 := DirectSum.linearMap_ext R (fun (c : Bideg p) =>
            TensorProduct.ext' (fun a b => congrArg ResWrap.mk (by
              let c' : Bideg pq := ⟨(c.1.1, c.1.2 + q),
                (add_assoc c.1.1 c.1.2 q).symm.trans ((congrArg (· + q) c.2).trans h)⟩
              have eL := (congrArg (fun v => bcTensorFwd φ (Q.hom y₀ y) (Q.hom x' x₀) pq
                  (bcTmul φ T1 (s₁ * s₂) v)) (repActR_incl Q y₀ x₀ x' x y h c a b f₀)).trans
                (bcTensorFwd_incl φ (Q.hom y₀ y) (Q.hom x' x₀) pq (s₁ * s₂) c' a (Q.comp rfl b f₀))
              have eR := congrArg (fun v => (repBimodule (baseChange φ Q) y₀ x₀).actR h v
                  (bcTmul φ (Q.hom x' x) s₂ f₀))
                (bcTensorFwd_incl φ (Q.hom y₀ y) (Q.hom x x₀) p s₁ c a b)
              refine eL.trans ((((tensorIncl_smul_swap φ (Q.hom y₀ y) (Q.hom x' x₀) c'.2
                s₁ a s₂ (Q.comp rfl b f₀)).trans ?_).trans
                (repActR_incl (baseChange φ Q) y₀ x₀ x' x y h c (bcTmul φ (Q.hom y₀ y) s₁ a)
                  (bcTmul φ (Q.hom x x₀) 1 b) (bcTmul φ (Q.hom x' x) s₂ f₀)).symm).trans eR.symm)
              exact congrArg (tensorIncl (baseChangeCochain φ (Q.hom y₀ y))
                  (baseChangeCochain φ (Q.hom x' x₀)) c'.2 (bcTmul φ (Q.hom y₀ y) s₁ a))
                (congrArg (fun t => bcTmul φ (Q.hom x' x₀) t (Q.comp rfl b f₀))
                  (one_mul s₂).symm))))
          exact congrArg (fun K => (K z).1) hL) w f)

private noncomputable def baseChangeZeroBimodIso {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (Q : DGCat.{u} R) :
    baseChangeBimod φ (zeroBimodule Q) ≅ zeroBimodule (baseChange φ Q) :=
  mkBimodIso
    (fun _ _ n =>
      let e := baseChangeZeroIso φ
      { toFun := e.hom.app n
        map_add' := map_add _
        map_smul' := map_smul _
        invFun := e.inv.app n
        left_inv := fun w => congrArg (fun f : CochainHom _ _ => f.app n w) e.hom_inv_id
        right_inv := fun w => congrArg (fun f : CochainHom _ _ => f.app n w) e.inv_hom_id })
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

private noncomputable def baseChangeShiftBimodIso {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) {Q : DGCat.{u} R} (B : DGBimodule Q) (k : ℤ) :
    baseChangeBimod φ (shiftBimodule B k) ≅ shiftBimodule (baseChangeBimod φ B) k :=
  let _ : Algebra R S := RingHom.toAlgebra φ
  mkBimodIso
    (fun x y n => LinearEquiv.refl S (TensorProduct R S ((B.val x y).obj (n + k))))
    (fun x y n w => (baseChangeShiftIso φ (B.val x y) k).hom.comm n w)
    (fun {x y y' p q pq} h g w =>
      let h' : p + (q + k) = pq + k := (add_assoc p q k).symm.trans (congrArg (· + k) h)
      tmul_eq2 (baseChangeBilin (koszulSign (p * k) • B.actL (x := x) (y := y) (y' := y') h'))
        (koszulSign (p * k) • baseChangeBilin (B.actL (x := x) (y := y) (y' := y') h'))
        (fun s₁ v₁ s₂ v₂ =>
          by exact bcTmul_zsmul φ (B.val x y') (s₁ * s₂) (koszulSign (p * k)) (B.actL h' v₁ v₂))
        g w)
    (fun _ _ _ => rfl)

private noncomputable def baseChangeConeBimodIso {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) {Q : DGCat.{u} R} {B₁ B₂ : DGBimodule Q} (u : B₁ ⟶ B₂) :
    baseChangeBimod φ (coneBimodule u) ≅ coneBimodule (baseChangeBimodMap φ u) :=
  let _ : Algebra R S := RingHom.toAlgebra φ
  mkBimodIso
    (fun x y n =>
      baseChangeProdEquiv (R := R) (S := S) ((B₂.val x y).obj n) ((B₁.val x y).obj (n + 1)))
    (fun x y n w => (baseChangeConeIso φ (u.app x y)).hom.comm n w)
    (fun {x y y' : Q.Obj} {p q pq} h g w => by
      let e1 := baseChangeProdEquiv (R := R) (S :=
          S) ((B₂.val x y').obj pq) ((B₁.val x y').obj (pq + 1))
      let e0 := baseChangeProdEquiv (R := R) (S :=
          S) ((B₂.val x y).obj q) ((B₁.val x y).obj (q + 1))
      exact tmul_eq2 ((baseChangeBilin ((coneBimodule u).actL (x := x) (y := y) (y' :=
          y') h)).compr₂
          e1.toLinearMap)
        (LinearMap.flip ((LinearMap.flip ((coneBimodule (baseChangeBimodMap φ u)).actL h)).comp
          e0.toLinearMap))
        (fun s₁ v₁ s₂ v₂ => Prod.ext rfl
          (map_zsmul (TensorProduct.mk R S _ (s₁ * s₂)) (koszulSign p)
            (B₁.actL ((add_assoc p q 1).symm.trans (congrArg (· + 1) h)) v₁ v₂.2))) g w)
    (fun {x' x y : Q.Obj} {p q pq} h w f => by
      let e1 := baseChangeProdEquiv (R := R) (S :=
          S) ((B₂.val x' y).obj pq) ((B₁.val x' y).obj (pq + 1))
      let e0 := baseChangeProdEquiv (R := R) (S :=
          S) ((B₂.val x y).obj p) ((B₁.val x y).obj (p + 1))
      exact tmul_eq2 ((baseChangeBilin ((coneBimodule u).actR (x' := x') (x := x) (y :=
          y) h)).compr₂
          e1.toLinearMap)
        (((coneBimodule (baseChangeBimodMap φ u)).actR h).comp e0.toLinearMap)
        (fun _ _ _ _ => rfl) w f)

private theorem flat_baseChange_isPerfectBimodule {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (hflat : @Module.Flat R S _ _ (RingHom.toAlgebra φ).toModule)
    {Q : DGCat.{u} R} {B : DGBimodule Q} (hB : IsPerfectBimodule Q B) :
    IsPerfectBimodule (baseChange φ Q) (baseChangeBimod φ B) := by
  let QB := baseChange φ Q
  let G : DGBimodule Q ⥤ (dgBimodQuasiIso QB).Localization :=
    baseChangeBimodFunctor φ Q ⋙ (dgBimodQuasiIso QB).Q
  have hG : (dgBimodQuasiIso Q).IsInvertedBy G := fun _ _ u hu =>
    Localization.inverts (dgBimodQuasiIso QB).Q (dgBimodQuasiIso QB) _
      (fun x y => flat_baseChange_isQuasiIso φ hflat (hu x y))
  let L : (dgBimodQuasiIso Q).Localization ⥤ (dgBimodQuasiIso QB).Localization :=
    Localization.lift G hG (dgBimodQuasiIso Q).Q
  have eL : ∀ X : DGBimodule Q,
      L.obj ((dgBimodQuasiIso Q).Q.obj X) ≅
        (dgBimodQuasiIso QB).Q.obj (baseChangeBimod φ X) :=
    fun X => (Localization.fac G hG (dgBimodQuasiIso Q).Q).app X
  have isoQ : ∀ {X Y : DGBimodule QB}, (X ≅ Y) →
      Nonempty ((dgBimodQuasiIso QB).Q.obj X ≅ (dgBimodQuasiIso QB).Q.obj Y) :=
    fun e => ⟨(dgBimodQuasiIso QB).Q.mapIso e⟩
  induction hB with
  | zero => exact .ofIso .zero (isoQ (baseChangeZeroBimodIso φ Q).symm)
  | rep y₀ x₀ =>
      exact .ofIso (IsPerfectBimodule.rep (T := QB) y₀ x₀)
        (isoQ (baseChangeRepBimodIso φ Q y₀ x₀).symm)
  | shift k _ ih => exact .ofIso (.shift k ih) (isoQ (baseChangeShiftBimodIso φ _ k).symm)
  | cone u _ _ ih₁ ih₂ => exact .ofIso (.cone _ ih₁ ih₂) (isoQ (baseChangeConeBimodIso φ u).symm)
  | ofIso _ he ih =>
      obtain ⟨e⟩ := he
      exact .ofIso ih ⟨(eL _).symm ≪≫ L.mapIso e ≪≫ eL _⟩
  | retract i r hir _ ih =>
      refine .retract ((eL _).inv ≫ L.map i ≫ (eL _).hom)
        ((eL _).inv ≫ L.map r ≫ (eL _).hom) ?_ ih
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [← Category.assoc (L.map i), ← L.map_comp, hir, L.map_id, Category.id_comp,
        Iso.inv_hom_id]

private theorem flat_baseChange_isSmooth_hproj {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (hflat : @Module.Flat R S _ _ (RingHom.toAlgebra φ).toModule)
    {Q : DGCat.{u} R} (hQ : IsLocHProj Q) (hdiag : IsPerfectBimodule Q (diagBimodule Q)) :
    IsSmooth (baseChange φ Q) := by
  refine ⟨baseChange φ Q, 𝟙 (baseChange φ Q), baseChange_isLocHProj φ hQ, ?_, ?_⟩
  · refine ⟨fun x y => isQuasiIso_of_iso (Iso.refl _), fun x => ?_⟩
    let Q' := baseChange φ Q
    refine ⟨x, Q'.idElem x, Q'.idElem x, 0, 0, Q'.id_closed x, Q'.id_closed x, ?_, ?_⟩ <;>
      exact ((congrArg (· - Q'.idElem x) (Q'.id_comp 0 (Q'.idElem x))).trans
        (sub_self (Q'.idElem x))).trans
        (show (0 : (Q'.hom x x).obj 0) = (Q'.hom x x).diff (-1) 0 from
          (map_zero ((Q'.hom x x).diff (-1))).symm)
  · have hperf := flat_baseChange_isPerfectBimodule φ hflat hdiag
    have eDiag : baseChangeBimod φ (diagBimodule Q) ≅ diagBimodule (baseChange φ Q) :=
      mkBimodIso (fun x y n => LinearEquiv.refl S _)
        (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    exact .ofIso hperf ⟨(dgBimodQuasiIso (baseChange φ Q)).Q.mapIso eDiag⟩

end FlatBaseChange

section SmoothCompactGen

open CategoryTheory OMA.S_mo_457472

private theorem koszulSign_succ (p : ℤ) : koszulSign (p + 1) = -koszulSign p := by
  rw [koszulSign_add]
  have h1 : koszulSign 1 = -1 := if_neg Int.not_even_one
  rw [h1, mul_neg_one]

private theorem koszulSign_neg (p : ℤ) : koszulSign (-p) = koszulSign p := by
  unfold koszulSign; simp only [even_neg]

private theorem koszulSign_ne_zero (p : ℤ) : koszulSign p ≠ 0 := by
  unfold koszulSign
  by_cases h : Even p
  · rw [if_pos h]; omega
  · rw [if_neg h]; omega

private def quarterSign (b : ℤ) : ℤ :=
  if b % 4 = 0 ∨ b % 4 = 1 then 1 else -1

private theorem quarterSign_sq (b : ℤ) : quarterSign b * quarterSign b = 1 := by
  unfold quarterSign
  by_cases h : b % 4 = 0 ∨ b % 4 = 1
  · rw [if_pos h]; rfl
  · rw [if_neg h]; rfl

private theorem quarterSign_succ (b : ℤ) :
    quarterSign (b + 1) = koszulSign b * quarterSign b := by
  have hev : ∀ k : ℤ, koszulSign k = if k % 2 = 0 then 1 else -1 := fun k => by
    unfold koszulSign
    by_cases h : Even k
    · rw [if_pos h, if_pos (Int.even_iff.mp h)]
    · rw [if_neg h, if_neg (fun e => h (Int.even_iff.mpr e))]
  rw [hev]
  unfold quarterSign
  have hm : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rcases hm with h | h | h | h
  · have h1 : (b + 1) % 4 = 1 := by omega
    have h2 : b % 2 = 0 := by omega
    rw [h, h1, h2]; rfl
  · have h1 : (b + 1) % 4 = 2 := by omega
    have h2 : b % 2 = 1 := by omega
    rw [h, h1, h2]; rfl
  · have h1 : (b + 1) % 4 = 3 := by omega
    have h2 : b % 2 = 0 := by omega
    rw [h, h1, h2]; rfl
  · have h1 : (b + 1) % 4 = 0 := by omega
    have h2 : b % 2 = 1 := by omega
    rw [h, h1, h2]; rfl

private theorem isAcyclic_exact {R : Type u} [CommRing R] {C : CochainMod.{u} R}
    (hC : IsAcyclic C) {a b : ℤ} (hab : a + 1 = b) (x : C.obj b) (hx : C.diff b x = 0) :
    ∃ y : C.obj a, cochainCast C hab (C.diff a y) = x := by
  cases hab; exact hC a x hx

private theorem shift_isAcyclic {R : Type u} [CommRing R] {C : CochainMod.{u} R}
    (hC : IsAcyclic C) (k : ℤ) : IsAcyclic (shiftCochain C k) := by
  intro n x hx
  let x' : C.obj (n + 1 + k) := x
  have hx' : C.diff (n + 1 + k) x' = 0 := by
    have h1 : koszulSign k •
        cochainCast C (add_right_comm (n + 1) k 1) (C.diff (n + 1 + k) x') = 0 := hx
    have h2 : cochainCast C (add_right_comm (n + 1) k 1) (C.diff (n + 1 + k) x') = 0 := by
      have h3 : koszulSign k • (koszulSign k • cochainCast C (add_right_comm (n + 1) k 1)
          (C.diff (n + 1 + k) x')) = 0 := by rw [h1, smul_zero]
      rwa [koszulSign_smul_smul (R := R)] at h3
    have h4 := congrArg (cochainCast C (add_right_comm (n + 1) k 1).symm) h2
    rwa [cochainCast_trans, cochainCast_self, map_zero] at h4
  obtain ⟨y, hy⟩ := isAcyclic_exact hC (add_right_comm n k 1) x' hx'
  refine ⟨koszulSign k • y, ?_⟩
  show koszulSign k • cochainCast C (add_right_comm n k 1) (C.diff (n + k) (koszulSign k • y)) = x'
  rw [map_zsmul (C.diff (n + k)), map_zsmul (cochainCast C (add_right_comm n k 1)),
      koszulSign_smul_smul (R := R), hy]

private theorem isAcyclic_of_quasiIso_left {R : Type u} [CommRing R]
    {M N : CochainMod.{u} R} {f : CochainHom M N} (hf : IsQuasiIso f) (hN : IsAcyclic N) :
    IsAcyclic M := fun n x hx =>
  hf.2 n x hx (hN n (f.app (n + 1) x) (by rw [← f.comm, hx, map_zero]))

private theorem isAcyclic_of_quasiIso_right {R : Type u} [CommRing R]
    {M N : CochainMod.{u} R} {f : CochainHom M N} (hf : IsQuasiIso f) (hM : IsAcyclic M) :
    IsAcyclic N := by
  intro n y hy
  obtain ⟨x, z, hx, hxz⟩ := hf.1 n y hy
  obtain ⟨w, hw⟩ := hM n x hx
  refine ⟨f.app n w + z, ?_⟩
  rw [map_add, ← f.comm, hw, hxz]

private def injDualCochain {R : Type u} [CommRing R] (C : CochainMod.{u} R) :
    CochainMod.{u} R where
  obj n := C.obj (-n) →ₗ[R] InjCogen.{u} R
  diff n :=
    let e : -(n + 1) + 1 = -n := by omega
    { toFun := fun φ => φ.comp ((cochainCast C e).comp (C.diff (-(n + 1))))
      map_add' := fun _ _ => LinearMap.ext (fun _ => rfl)
      map_smul' := fun _ _ => LinearMap.ext (fun _ => rfl) }
  diff_diff n φ := LinearMap.ext (fun x => by
    show φ (cochainCast C _ (C.diff (-(n + 1)) (cochainCast C _ (C.diff (-(n + 1 + 1)) x)))) = 0
    rw [cochainCast_apply_diff, C.diff_diff, map_zero, map_zero, map_zero])

private theorem injDual_isAcyclic {R : Type u} [CommRing R] {C : CochainMod.{u} R}
    (hC : IsAcyclic C) : IsAcyclic (injDualCochain C) := by
  intro n (φ : C.obj (-(n + 1)) →ₗ[R] InjCogen.{u} R) hφ
  let k : ℤ := -(n + 1)
  have hker : ∀ x : C.obj k, C.diff k x = 0 → φ x = 0 := fun x hx => by
    obtain ⟨y, hy⟩ := isAcyclic_exact hC (show -(n + 1 + 1) + 1 = k by omega) x hx
    rw [← hy]
    exact congrArg (fun f : C.obj (-(n + 1 + 1)) →ₗ[R] InjCogen.{u} R => f y) hφ
  let U := LinearMap.range (C.diff k)
  have hwd : ∀ x₁ x₂ : C.obj k, C.diff k x₁ = C.diff k x₂ → φ x₁ = φ x₂ := fun x₁ x₂ he =>
    sub_eq_zero.mp (by rw [← map_sub]; exact hker (x₁ - x₂) (by rw [map_sub, he, sub_self]))
  let ψ₀ : U →ₗ[R] InjCogen.{u} R :=
    { toFun := fun u => φ (Classical.choose u.2)
      map_add' := fun u₁ u₂ => by
        rw [← map_add]
        exact hwd _ _ (by
          rw [map_add, Classical.choose_spec u₁.2,
              Classical.choose_spec u₂.2]; exact Classical.choose_spec (u₁ + u₂).2)
      map_smul' := fun r u => by
        rw [← map_smul]
        exact hwd _ _ (by rw [map_smul,
            Classical.choose_spec u.2]; exact Classical.choose_spec (r • u).2) }
  obtain ⟨ψ, hψ⟩ := injCogen_extend U.subtype Subtype.val_injective ψ₀
  have he : -n = k + 1 := by omega
  refine ⟨ψ.comp (cochainCast C he), LinearMap.ext (fun x => ?_)⟩
  show ψ (cochainCast C he (cochainCast C _ (C.diff k x))) = φ x
  rw [cochainCast_trans, cochainCast_self]
  have h1 : ψ (U.subtype ⟨C.diff k x, x, rfl⟩) = ψ₀ ⟨C.diff k x, x, rfl⟩ :=
    DFunLike.congr_fun hψ ⟨C.diff k x, x, rfl⟩
  exact h1.trans (hwd _ x (Classical.choose_spec (⟨x, rfl⟩ : C.diff k x ∈ U)))

private theorem isAcyclic_of_injDual {R : Type u} [CommRing R] {C : CochainMod.{u} R}
    (h : IsAcyclic (injDualCochain C)) : IsAcyclic C := by
  intro n x hx
  by_contra hnr
  have hnr' : x ∉ LinearMap.range (C.diff n) := fun ⟨y, hy⟩ => hnr ⟨y, hy⟩
  obtain ⟨φ, hφ0, hφx⟩ := injCogen_sep_range (C.diff n) hnr'
  let m : ℤ := -(n + 2)
  have hm1 : -(m + 1) = n + 1 := by omega
  let φ' : C.obj (-(m + 1)) →ₗ[R] InjCogen.{u} R := φ.comp (cochainCast C hm1)
  have hc : (injDualCochain C).diff (m + 1) φ' = 0 := LinearMap.ext (fun y => by
    show φ (cochainCast C hm1 (cochainCast C _ (C.diff (-(m + 1 + 1)) y))) = 0
    rw [cochainCast_trans]
    have he : -(m + 1 + 1) = n := by omega
    exact (@Eq.rec ℤ n (fun t _ => ∀ (z : C.obj t) (et : t + 1 = n + 1),
      φ (cochainCast C et (C.diff t z)) = 0)
      (fun z _ => DFunLike.congr_fun hφ0 z) _ he.symm y _))
  obtain ⟨ψ : C.obj (-m) →ₗ[R] InjCogen.{u} R, hψ⟩ := h m φ' hc
  apply hφx
  have heval := congrArg (fun f : C.obj (-(m + 1)) →ₗ[R] InjCogen.{u} R =>
      f (cochainCast C hm1.symm x)) hψ
  have hlhs : ψ (cochainCast C (by omega) (C.diff (-(m + 1)) (cochainCast C hm1.symm x))) = 0 := by
    rw [cochainCast_apply_diff, hx, map_zero, map_zero, map_zero]
  have hrhs : φ' (cochainCast C hm1.symm x) = φ x := by
    show φ (cochainCast C hm1 (cochainCast C hm1.symm x)) = φ x
    rw [cochainCast_trans]; rfl
  exact (hrhs.symm.trans heval.symm).trans hlhs

private def homCochain {R : Type u} [CommRing R] (P E : CochainMod.{u} R) :
    CochainMod.{u} R where
  obj n := ∀ a : ℤ, P.obj a →ₗ[R] E.obj (a + n)
  diff n :=
    { toFun := fun α a =>
        (cochainCast E (add_assoc a n 1)).comp ((E.diff (a + n)).comp (α a)) -
          koszulSign n •
            (cochainCast E ((add_right_comm a 1 n).trans (add_assoc a n 1))).comp ((α (a +
              1)).comp (P.diff a))
      map_add' := fun α₁ α₂ => funext (fun a => LinearMap.ext (fun x => by
        let c1 := cochainCast E (add_assoc a n 1)
        let c2 := cochainCast E ((add_right_comm a 1 n).trans (add_assoc a n 1))
        show c1 (E.diff (a + n) (α₁ a x + α₂ a x)) -
            koszulSign n • c2 (α₁ (a + 1) (P.diff a x) + α₂ (a + 1) (P.diff a x)) =
          (c1 (E.diff (a + n) (α₁ a x)) - koszulSign n • c2 (α₁ (a + 1) (P.diff a x))) +
            (c1 (E.diff (a + n) (α₂ a x)) - koszulSign n • c2 (α₂ (a + 1) (P.diff a x)))
        rw [map_add, map_add, map_add, smul_add]; abel))
      map_smul' := fun r α => funext (fun a => LinearMap.ext (fun x => by
        let c1 := cochainCast E (add_assoc a n 1)
        let c2 := cochainCast E ((add_right_comm a 1 n).trans (add_assoc a n 1))
        show c1 (E.diff (a + n) (r • α a x)) - koszulSign n • c2 (r • α (a + 1) (P.diff a x)) =
          r • (c1 (E.diff (a + n) (α a x)) - koszulSign n • c2 (α (a + 1) (P.diff a x)))
        rw [map_smul, map_smul, map_smul, smul_sub, smul_comm (koszulSign n) r])) }
  diff_diff n α := funext (fun a => LinearMap.ext (fun x => by
    let c1a := cochainCast E (add_assoc a n 1)
    let c2a := cochainCast E ((add_right_comm a 1 n).trans (add_assoc a n 1))
    let c1b := cochainCast E (add_assoc a (n + 1) 1)
    let c2b := cochainCast E ((add_right_comm a 1 (n + 1)).trans (add_assoc a (n + 1) 1))
    let c1c := cochainCast E (add_assoc (a + 1) n 1)
    let c2c := cochainCast E ((add_right_comm (a + 1) 1 n).trans (add_assoc (a + 1) n 1))
    show c1b (E.diff (a + (n + 1)) (c1a (E.diff (a + n) (α a x)) -
          koszulSign n • c2a (α (a + 1) (P.diff a x)))) -
        koszulSign (n + 1) • c2b (c1c (E.diff (a + 1 + n) (α (a + 1) (P.diff a x))) -
          koszulSign n • c2c (α (a + 1 + 1) (P.diff (a + 1) (P.diff a x)))) = 0
    rw [P.diff_diff, map_zero, map_zero, smul_zero, sub_zero, map_sub, map_sub,
      map_zsmul (E.diff _), map_zsmul c1b, cochainCast_apply_diff, E.diff_diff, map_zero,
      map_zero, zero_sub, cochainCast_apply_diff, cochainCast_trans, cochainCast_trans,
      koszulSign_succ, neg_smul]
    exact sub_self _))

private theorem homCochain_isAcyclic {R : Type u} [CommRing R] {P E : CochainMod.{u} R}
    (hP : IsHProjective P) (hE : IsAcyclic E) : IsAcyclic (homCochain P E) := by
  intro n (α : ∀ a : ℤ, P.obj a →ₗ[R] E.obj (a + (n + 1))) hα
  have hcomm : ∀ (a : ℤ) (x : P.obj a),
      α (a + 1) (P.diff a x) = (shiftCochain E (n + 1)).diff a (α a x) := fun a x => by
    have h0 : ((homCochain P E).diff (n + 1) α a) x = 0 :=
      congrArg (fun γ : ∀ b : ℤ, P.obj b →ₗ[R] E.obj (b + (n + 1 + 1)) => γ a x) hα
    have h1 : cochainCast E (add_assoc a (n + 1) 1) (E.diff (a + (n + 1)) (α a x)) =
        koszulSign (n + 1) •
          cochainCast E ((add_right_comm a 1 (n + 1)).trans (add_assoc a (n + 1) 1)) (α (a +
            1) (P.diff a x)) :=
      sub_eq_zero.mp h0
    have h2 := congrArg (fun w =>
      koszulSign (n + 1) • cochainCast E ((add_right_comm a 1 (n + 1)).trans (add_assoc a (n +
        1) 1)).symm w) h1
    simp only [map_zsmul, koszulSign_smul_smul (R := R), cochainCast_trans, cochainCast_self] at h2
    exact h2.symm
  let f : CochainHom P (shiftCochain E (n + 1)) := { app := α, comm := hcomm }
  obtain ⟨s, hs⟩ := hP (shiftCochain E (n + 1)) (shift_isAcyclic hE (n + 1)) f
  let β : (homCochain P E).obj n := fun b =>
    koszulSign (n + 1) •
      (cochainCast E (show b - 1 + (n + 1) = b + n by omega)).comp
        ((s (b - 1)).comp (cochainCast P (sub_add_cancel b 1).symm))
  refine ⟨β, funext (fun b => LinearMap.ext (fun x => ?_))⟩
  have hsb := hs (b - 1) (cochainCast P (sub_add_cancel b 1).symm x)
  have hsb' : α b x =
      koszulSign (n + 1) •
        cochainCast E (show b - 1 + (n + 1) + 1 = b + (n + 1) by omega)
          (E.diff (b - 1 + (n + 1)) (s (b - 1) (cochainCast P (sub_add_cancel b 1).symm x))) +
      cochainCast E (show b - 1 + 1 + (n + 1) = b + (n + 1) by omega)
        (s (b - 1 + 1) (P.diff (b - 1 + 1) (cochainCast P (sub_add_cancel b 1).symm x))) := by
    have he : b - 1 + 1 = b := sub_add_cancel b 1
    have h0 : α (b - 1 + 1) (cochainCast P he.symm x) =
        (shiftCochain E (n + 1)).diff (b - 1) (s (b - 1) (cochainCast P he.symm x)) +
          s (b - 1 + 1) (P.diff (b - 1 + 1) (cochainCast P he.symm x)) :=
      (sub_zero _).symm.trans hsb
    have h1 := congrArg (cochainCast E (congrArg (· + (n + 1)) he)) h0
    have hl : cochainCast E (congrArg (· + (n + 1)) he)
        (α (b - 1 + 1) (cochainCast P he.symm x)) = α b x :=
      @Eq.rec ℤ b (fun t et => cochainCast E (congrArg (· + (n + 1)) et.symm)
        (α t (cochainCast P et x)) = α b x) rfl (b - 1 + 1) he.symm
    have hadd : cochainCast E (congrArg (· + (n + 1)) he)
        ((shiftCochain E (n + 1)).diff (b - 1) (s (b - 1) (cochainCast P he.symm x)) +
          s (b - 1 + 1) (P.diff (b - 1 + 1) (cochainCast P he.symm x))) =
        koszulSign (n + 1) • cochainCast E (show b - 1 + (n + 1) + 1 = b + (n + 1) by omega)
          (E.diff (b - 1 + (n + 1)) (s (b - 1) (cochainCast P he.symm x))) +
        cochainCast E (congrArg (· + (n + 1)) he)
          (s (b - 1 + 1) (P.diff (b - 1 + 1) (cochainCast P he.symm x))) := by
      refine (map_add (cochainCast E (congrArg (· + (n + 1)) he)) _ _).trans (congrArg (· + _) ?_)
      change cochainCast E _ (koszulSign (n + 1) • cochainCast E _ _) = _
      rw [map_zsmul, cochainCast_trans]
    exact hl.symm.trans (h1.trans hadd)
  have hsign : -(koszulSign n * koszulSign (n + 1)) = 1 := by
    rw [koszulSign_succ, mul_neg, neg_neg, koszulSign_sq]
  have hdβ : ((homCochain P E).diff n β b) x =
      koszulSign (n + 1) •
        cochainCast E (show b - 1 + (n + 1) + 1 = b + (n + 1) by omega)
          (E.diff (b - 1 + (n + 1)) (s (b - 1) (cochainCast P (sub_add_cancel b 1).symm x))) +
      cochainCast E (show b - 1 + 1 + (n + 1) = b + (n + 1) by omega)
        (s (b - 1 + 1) (P.diff (b - 1 + 1) (cochainCast P (sub_add_cancel b 1).symm x))) := by
    change cochainCast E (add_assoc b n 1) (E.diff (b + n)
        (koszulSign (n + 1) • cochainCast E _ (s (b - 1) (cochainCast P _ x)))) -
      koszulSign n • cochainCast E _
        (koszulSign (n + 1) • cochainCast E _ (s (b + 1 - 1) (cochainCast P _ (P.diff b x)))) = _
    let s1 : E.obj (b - 1 + (n + 1)) := s (b - 1) (cochainCast P (by omega) x)
    let s2 : E.obj (b + 1 - 1 + (n + 1)) := s (b + 1 - 1) (cochainCast P (by omega) (P.diff b x))
    change cochainCast E (add_assoc b n 1) (E.diff (b + n)
        (koszulSign (n + 1) • cochainCast E _ s1)) -
      koszulSign n • cochainCast E _ (koszulSign (n + 1) • cochainCast E _ s2) = _
    rw [map_zsmul, map_zsmul, map_zsmul, cochainCast_apply_diff E _ s1, cochainCast_trans,
      cochainCast_trans, ← mul_smul, sub_eq_add_neg, ← neg_smul, hsign,
      one_smul, cochainCast_apply_diff]
    congr 1
    have he2 : b + 1 - 1 = b - 1 + 1 := by omega
    exact (@Eq.rec ℤ (b + 1 - 1) (fun t _ => ∀ (ec : b + 1 = t + 1)
      (ee : t + (n + 1) = b + (n + 1)),
      cochainCast E (show b + 1 - 1 + (n + 1) = b + (n + 1) by omega) s2 =
        cochainCast E ee (s t (cochainCast P ec (P.diff b x))))
      (fun _ _ => rfl) (b - 1 + 1) he2 _ _)
  exact hdβ.trans hsb'.symm

private theorem prod_isAcyclic {R : Type u} [CommRing R] {J : Type u}
    (F : J → CochainMod.{u} R) (hF : ∀ j, IsAcyclic (F j)) :
    IsAcyclic
      { obj := fun n => ∀ j : J, (F j).obj n
        diff := fun n =>
          { toFun := fun f j => (F j).diff n (f j)
            map_add' := fun _ _ => funext (fun j => map_add ((F j).diff n) _ _)
            map_smul' := fun r _ => funext (fun j => map_smul ((F j).diff n) r _) }
        diff_diff := fun n f => funext (fun j => (F j).diff_diff n (f j)) } := by
  intro n f hf
  have hfj : ∀ j, ∃ y : (F j).obj n, (F j).diff n y = f j := fun j =>
    hF j n (f j) (congrFun hf j)
  exact ⟨fun j => Classical.choose (hfj j), funext (fun j => Classical.choose_spec (hfj j))⟩

private theorem ses_isAcyclic {R : Type u} [CommRing R] {A B C : CochainMod.{u} R}
    (i : CochainHom A B) (p : CochainHom B C)
    (hi : ∀ n, Function.Injective (i.app n))
    (hp : ∀ n, Function.Surjective (p.app n))
    (hex : ∀ (n : ℤ) (b : B.obj n), p.app n b = 0 ↔ ∃ a : A.obj n, i.app n a = b)
    (hA : IsAcyclic A) (hC : IsAcyclic C) : IsAcyclic B := by
  intro n b hb
  have hpb : C.diff (n + 1) (p.app (n + 1) b) = 0 := by rw [← p.comm, hb, map_zero]
  obtain ⟨c₀, hc₀⟩ := hC n _ hpb
  obtain ⟨b₀, hb₀⟩ := hp n c₀
  have hker : p.app (n + 1) (b - B.diff n b₀) = 0 := by
    rw [map_sub, p.comm, hb₀, hc₀, sub_self]
  obtain ⟨a, ha⟩ := (hex (n + 1) _).mp hker
  have hda : A.diff (n + 1) a = 0 := hi (n + 1 + 1) (by
    rw [i.comm, ha, map_sub, hb, B.diff_diff, sub_zero, map_zero])
  obtain ⟨a₀, ha₀⟩ := hA n a hda
  refine ⟨b₀ + i.app n a₀, ?_⟩
  rw [map_add, ← i.comm, ha₀, ha, add_sub_cancel]

private structure InvLimElem {R : Type u} [CommRing R]
    (E : ℕ → CochainMod.{u} R) (π : ∀ r : ℕ, CochainHom (E (r + 1)) (E r)) (n : ℤ) where
  val : ∀ r : ℕ, (E r).obj n
  prop : ∀ r : ℕ, (π r).app n (val (r + 1)) = val r

private theorem InvLimElem.ext' {R : Type u} [CommRing R]
    {E : ℕ → CochainMod.{u} R} {π : ∀ r : ℕ, CochainHom (E (r + 1)) (E r)} {n : ℤ}
    {a b : InvLimElem E π n} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

private instance invLimAdd {R : Type u} [CommRing R]
    (E : ℕ → CochainMod.{u} R) (π : ∀ r : ℕ, CochainHom (E (r + 1)) (E r)) (n : ℤ) :
    AddCommGroup (InvLimElem E π n) where
  add a b := ⟨a.val + b.val, fun r => by simp only [Pi.add_apply, map_add, a.prop r, b.prop r]⟩
  zero := ⟨0, fun _ => map_zero _⟩
  neg a := ⟨-a.val, fun r => by simp only [Pi.neg_apply, map_neg, a.prop r]⟩
  sub a b := ⟨a.val - b.val, fun r => by simp only [Pi.sub_apply, map_sub, a.prop r, b.prop r]⟩
  nsmul k a := ⟨k • a.val, fun r => by simp only [Pi.smul_apply, map_nsmul, a.prop r]⟩
  zsmul k a := ⟨k • a.val, fun r => by simp only [Pi.smul_apply, map_zsmul, a.prop r]⟩
  add_assoc _ _ _ := InvLimElem.ext' (add_assoc _ _ _)
  zero_add _ := InvLimElem.ext' (zero_add _)
  add_zero _ := InvLimElem.ext' (add_zero _)
  neg_add_cancel _ := InvLimElem.ext' (neg_add_cancel _)
  add_comm _ _ := InvLimElem.ext' (add_comm _ _)
  sub_eq_add_neg _ _ := InvLimElem.ext' (sub_eq_add_neg _ _)
  nsmul_zero _ := InvLimElem.ext' (zero_smul ℕ _)
  nsmul_succ k a := InvLimElem.ext' (succ_nsmul a.val k)
  zsmul_zero' _ := InvLimElem.ext' (zero_smul ℤ _)
  zsmul_succ' k a := InvLimElem.ext' (SubNegMonoid.zsmul_succ' k a.val)
  zsmul_neg' k a := InvLimElem.ext' (SubNegMonoid.zsmul_neg' k a.val)

private instance invLimMod {R : Type u} [CommRing R]
    (E : ℕ → CochainMod.{u} R) (π : ∀ r : ℕ, CochainHom (E (r + 1)) (E r)) (n : ℤ) :
    Module R (InvLimElem E π n) where
  smul s a := ⟨s • a.val, fun r => by simp only [Pi.smul_apply, map_smul, a.prop r]⟩
  one_smul _ := InvLimElem.ext' (one_smul R _)
  mul_smul _ _ _ := InvLimElem.ext' (mul_smul _ _ _)
  smul_zero _ := InvLimElem.ext' (smul_zero _)
  smul_add _ _ _ := InvLimElem.ext' (smul_add _ _ _)
  add_smul _ _ _ := InvLimElem.ext' (add_smul _ _ _)
  zero_smul _ := InvLimElem.ext' (zero_smul R _)

private def invLimCochain {R : Type u} [CommRing R]
    (E : ℕ → CochainMod.{u} R) (π : ∀ r : ℕ, CochainHom (E (r + 1)) (E r)) :
    CochainMod.{u} R where
  obj n := InvLimElem E π n
  diff n :=
    { toFun := fun a => ⟨fun r => (E r).diff n (a.val r), fun r => by
        rw [(π r).comm, a.prop r]⟩
      map_add' := fun _ _ => InvLimElem.ext' (funext (fun _ => map_add _ _ _))
      map_smul' := fun _ _ => InvLimElem.ext' (funext (fun _ => map_smul _ _ _)) }
  diff_diff n a := InvLimElem.ext' (funext (fun r => (E r).diff_diff n (a.val r)))

private theorem invLim_isAcyclic {R : Type u} [CommRing R]
    (E : ℕ → CochainMod.{u} R) (π : ∀ r : ℕ, CochainHom (E (r + 1)) (E r))
    (hπ : ∀ (r : ℕ) (n : ℤ), Function.Surjective ((π r).app n))
    (hE : ∀ r : ℕ, IsAcyclic (E r)) :
    IsAcyclic (invLimCochain E π) := by
  intro n a ha
  let a' : InvLimElem E π (n + 1) := a
  have hda : ∀ r, (E r).diff (n + 1) (a'.val r) = 0 := fun r =>
    congrFun (congrArg InvLimElem.val ha) r
  have step : ∀ (r : ℕ) (y : { w : (E r).obj n // (E r).diff n w = a'.val r }),
      ∃ y' : { w : (E (r + 1)).obj n // (E (r + 1)).diff n w = a'.val (r + 1) },
        (π r).app n y'.1 = y.1 := fun r ⟨y, hy⟩ => by
    obtain ⟨w₀, hw₀⟩ := hE (r + 1) n (a'.val (r + 1)) (hda (r + 1))
    have hdiff : (E r).diff n (y - (π r).app n w₀) = 0 :=
      (((E r).diff n).map_sub y ((π r).app n w₀)).trans
        ((congrArg₂ (· - ·) hy (((π r).comm n w₀).symm.trans
          ((congrArg ((π r).app (n + 1)) hw₀).trans (a'.prop r)))).trans (sub_self (a'.val r)))
    obtain ⟨g₀, hg₀⟩ := isAcyclic_exact (hE r) (sub_add_cancel n 1) _ hdiff
    obtain ⟨g₁, hg₁⟩ := hπ r (n - 1) g₀
    let he : n - 1 + 1 = n := sub_add_cancel n 1
    let dg₁ : (E (r + 1)).obj n := cochainCast (E (r + 1)) he ((E (r + 1)).diff (n - 1) g₁)
    have hdd : (E (r + 1)).diff n dg₁ = 0 :=
      (cochainCast_apply_diff (E (r + 1)) he ((E (r + 1)).diff (n - 1) g₁)).trans
        ((congrArg (cochainCast (E (r + 1)) _) ((E (r + 1)).diff_diff (n - 1) g₁)).trans
          (map_zero _))
    have hc : (π r).app n dg₁ =
        cochainCast (E r) he ((π r).app (n - 1 + 1) ((E (r + 1)).diff (n - 1) g₁)) :=
      @Eq.rec ℤ (n - 1 + 1) (fun t et =>
        (π r).app t (cochainCast (E (r + 1)) et ((E (r + 1)).diff (n - 1) g₁)) =
          cochainCast (E r) et ((π r).app (n - 1 + 1) ((E (r + 1)).diff (n - 1) g₁))) rfl n he
    have hπd : (π r).app n dg₁ = y - (π r).app n w₀ :=
      hc.trans ((congrArg (cochainCast (E r) he)
        (((π r).comm (n - 1) g₁).trans (congrArg ((E r).diff (n - 1)) hg₁))).trans hg₀)
    exact ⟨⟨w₀ + dg₁, (((E (r + 1)).diff n).map_add w₀ dg₁).trans
        ((congrArg₂ (· + ·) hw₀ hdd).trans (add_zero _))⟩,
      (((π r).app n).map_add w₀ dg₁).trans
        ((congrArg ((π r).app n w₀ + ·) hπd).trans (add_sub_cancel _ _))⟩
  obtain ⟨y₀, hy₀⟩ := hE 0 n (a'.val 0) (hda 0)
  let seq : ∀ r : ℕ, { w : (E r).obj n // (E r).diff n w = a'.val r } :=
    Nat.rec ⟨y₀, hy₀⟩ (fun r yr => Classical.choose (step r yr))
  exact ⟨⟨fun r => (seq r).1, fun r => Classical.choose_spec (step r (seq r))⟩,
    InvLimElem.ext' (funext (fun r => (seq r).2))⟩

private structure DualElem {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (N : RightDGMod Q) (z : Q.Obj) (B : DGBimodule Q) (n : ℤ) where
  fn : ∀ (y : Q.Obj) (p q : ℤ), p + q = -n →
    (N.val y).obj p →ₗ[R] (B.val z y).obj q →ₗ[R] InjCogen.{u} R
  bal : ∀ {y y' : Q.Obj} {p r q pr rq : ℤ}
    (hpr : p + r = pr) (hrq : r + q = rq) (h₁ : pr + q = -n) (h₂ : p + rq = -n)
    (x : (N.val y').obj p) (g : (Q.hom y y').obj r) (b : (B.val z y).obj q),
    fn y pr q h₁ (N.act hpr x g) b = fn y' p rq h₂ x (B.actL hrq g b)

private theorem DualElem.ext' {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    {N : RightDGMod Q} {z : Q.Obj} {B : DGBimodule Q} {n : ℤ}
    {α β : DualElem N z B n}
    (h : ∀ y p q hpq x b, α.fn y p q hpq x b = β.fn y p q hpq x b) : α = β := by
  cases α; cases β; congr; funext y p q hpq; ext x b; exact h y p q hpq x b

private instance dualElemAdd {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (N : RightDGMod Q) (z : Q.Obj) (B : DGBimodule Q) (n : ℤ) :
    AddCommGroup (DualElem N z B n) where
  add α β := ⟨fun y p q h => α.fn y p q h + β.fn y p q h,
    fun hpr hrq h₁ h₂ x g b => congrArg₂ (· + ·)
      (α.bal hpr hrq h₁ h₂ x g b) (β.bal hpr hrq h₁ h₂ x g b)⟩
  zero := ⟨fun _ _ _ _ => 0, fun _ _ _ _ _ _ _ => rfl⟩
  neg α := ⟨fun y p q h => -α.fn y p q h,
    fun hpr hrq h₁ h₂ x g b => congrArg Neg.neg (α.bal hpr hrq h₁ h₂ x g b)⟩
  sub α β := ⟨fun y p q h => α.fn y p q h - β.fn y p q h,
    fun hpr hrq h₁ h₂ x g b => congrArg₂ (· - ·)
      (α.bal hpr hrq h₁ h₂ x g b) (β.bal hpr hrq h₁ h₂ x g b)⟩
  nsmul k α := ⟨fun y p q h => k • α.fn y p q h,
    fun hpr hrq h₁ h₂ x g b => congrArg (k • ·) (α.bal hpr hrq h₁ h₂ x g b)⟩
  zsmul k α := ⟨fun y p q h => k • α.fn y p q h,
    fun hpr hrq h₁ h₂ x g b => congrArg (k • ·) (α.bal hpr hrq h₁ h₂ x g b)⟩
  add_assoc _ _ _ := DualElem.ext' (fun _ _ _ _ _ _ => add_assoc _ _ _)
  zero_add _ := DualElem.ext' (fun _ _ _ _ _ _ => zero_add _)
  add_zero _ := DualElem.ext' (fun _ _ _ _ _ _ => add_zero _)
  neg_add_cancel _ := DualElem.ext' (fun _ _ _ _ _ _ => neg_add_cancel _)
  add_comm _ _ := DualElem.ext' (fun _ _ _ _ _ _ => add_comm _ _)
  sub_eq_add_neg _ _ := DualElem.ext' (fun _ _ _ _ _ _ => sub_eq_add_neg _ _)
  nsmul_zero _ := DualElem.ext' (fun _ _ _ _ _ _ => zero_smul ℕ _)
  nsmul_succ k α := DualElem.ext' (fun y p q h x b => succ_nsmul (α.fn y p q h x b) k)
  zsmul_zero' _ := DualElem.ext' (fun _ _ _ _ _ _ => zero_smul ℤ _)
  zsmul_succ' k α := DualElem.ext' (fun y p q h x b =>
    SubNegMonoid.zsmul_succ' k (α.fn y p q h x b))
  zsmul_neg' k α := DualElem.ext' (fun y p q h x b =>
    SubNegMonoid.zsmul_neg' k (α.fn y p q h x b))

private instance dualElemModule {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (N : RightDGMod Q) (z : Q.Obj) (B : DGBimodule Q) (n : ℤ) :
    Module R (DualElem N z B n) where
  smul r α :=
    { fn := fun y p q h => r • α.fn y p q h
      bal := fun hpr hrq h₁ h₂ x g b => congrArg (r • ·) (α.bal hpr hrq h₁ h₂ x g b) }
  one_smul _ := DualElem.ext' (fun _ _ _ _ _ _ => one_smul R _)
  mul_smul r s _ := DualElem.ext' (fun _ _ _ _ _ _ => mul_smul r s _)
  smul_zero _ := DualElem.ext' (fun _ _ _ _ _ _ => rfl)
  smul_add r _ _ := DualElem.ext' (fun _ _ _ _ _ _ => smul_add r _ _)
  add_smul r s _ := DualElem.ext' (fun _ _ _ _ _ _ => add_smul r s _)
  zero_smul _ := DualElem.ext' (fun _ _ _ _ _ _ => zero_smul R _)

private def dualDiffFn {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    {N : RightDGMod Q} {z : Q.Obj} {B : DGBimodule Q} {n : ℤ}
    (α : DualElem N z B n) (y : Q.Obj) (p q : ℤ) (h : p + q = -(n + 1)) :
    (N.val y).obj p →ₗ[R] (B.val z y).obj q →ₗ[R] InjCogen.{u} R :=
  (α.fn y (p + 1) q (by omega)).comp ((N.val y).diff p) +
    koszulSign p • LinearMap.flip ((LinearMap.flip (α.fn y p (q + 1) (by omega))).comp
      ((B.val z y).diff q))

private theorem dualDiffFn_apply {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    {N : RightDGMod Q} {z : Q.Obj} {B : DGBimodule Q} {n : ℤ}
    (α : DualElem N z B n) (y : Q.Obj) (p q : ℤ) (h : p + q = -(n + 1))
    (x : (N.val y).obj p) (b : (B.val z y).obj q) :
    dualDiffFn α y p q h x b =
      α.fn y (p + 1) q (by omega) ((N.val y).diff p x) b +
      koszulSign p • α.fn y p (q + 1) (by omega) x ((B.val z y).diff q b) :=
  rfl

private def dualDiffElem {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (N : RightDGMod Q) (z : Q.Obj) (B : DGBimodule Q) (n : ℤ)
    (α : DualElem N z B n) : DualElem N z B (n + 1) where
  fn := dualDiffFn α
  bal {y y' p r q pr rq} hpr hrq h₁ h₂ x g b := by
    rw [dualDiffFn_apply, dualDiffFn_apply, N.diff_act hpr x g, B.diff_actL hrq g b,
      LinearMap.map_add₂, map_zsmul (α.fn y (pr + 1) q _), map_add, map_zsmul]
    change (α.fn y (pr + 1) q _ _ b + (koszulSign p • α.fn y (pr + 1) q _ _) b) + _ = _
    rw [LinearMap.smul_apply,
      α.bal ((add_right_comm p 1 r).trans (congrArg (· + 1) hpr)) hrq
        (by omega) (by omega) _ g b,
      α.bal ((add_assoc p r 1).symm.trans (congrArg (· + 1) hpr))
        ((add_right_comm r 1 q).trans (congrArg (· + 1) hrq))
        (by omega) (by omega) x _ b,
      α.bal hpr ((add_assoc r q 1).symm.trans (congrArg (· + 1) hrq))
        (by omega) (by omega) x g _,
      smul_add, ← mul_smul, ← koszulSign_add, hpr]
    abel

private def dualityCochain {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (N : RightDGMod Q) (z : Q.Obj) (B : DGBimodule Q) : CochainMod.{u} R where
  obj n := DualElem N z B n
  diff n :=
    { toFun := dualDiffElem N z B n
      map_add' := fun α₁ α₂ => DualElem.ext' (fun y p q h x b => by
        show dualDiffFn (α₁ + α₂) y p q h x b =
          dualDiffFn α₁ y p q h x b + dualDiffFn α₂ y p q h x b
        simp only [dualDiffFn_apply]
        change (α₁.fn y (p + 1) q _ _ b + α₂.fn y (p + 1) q _ _ b) +
          koszulSign p • (α₁.fn y p (q + 1) _ x _ + α₂.fn y p (q + 1) _ x _) = _
        rw [smul_add]; abel)
      map_smul' := fun r α => DualElem.ext' (fun y p q h x b => by
        show dualDiffFn (r • α) y p q h x b = r • dualDiffFn α y p q h x b
        simp only [dualDiffFn_apply]
        change r • α.fn y (p + 1) q _ _ b + koszulSign p • (r • α.fn y p (q + 1) _ x _) = _
        rw [smul_add, smul_comm (koszulSign p) r]) }
  diff_diff n α := DualElem.ext' (fun y p q h x b => by
    show dualDiffFn (dualDiffElem N z B n α) y p q h x b = 0
    rw [dualDiffFn_apply]
    change dualDiffFn α y (p + 1) q (by omega) ((N.val y).diff p x) b +
      koszulSign p • dualDiffFn α y p (q + 1) (by omega) x ((B.val z y).diff q b) = 0
    rw [dualDiffFn_apply, dualDiffFn_apply, (N.val y).diff_diff, (B.val z y).diff_diff,
      LinearMap.map_zero₂, zero_add, map_zero, smul_zero, add_zero,
      koszulSign_succ, neg_smul, neg_add_cancel])

private def dualityBimodMap {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (N : RightDGMod Q) (z : Q.Obj) {B₁ B₂ : DGBimodule Q} (u : B₁ ⟶ B₂) :
    CochainHom (dualityCochain N z B₂) (dualityCochain N z B₁) where
  app _ :=
    { toFun := fun α =>
        { fn := fun y p q h =>
            LinearMap.flip ((LinearMap.flip (α.fn y p q h)).comp ((u.app z y).app q))
          bal := fun hpr hrq h₁ h₂ x g b =>
            (α.bal hpr hrq h₁ h₂ x g _).trans
              (congrArg (α.fn _ _ _ h₂ x) (u.comm_actL hrq g b)).symm }
      map_add' := fun _ _ => DualElem.ext' (fun _ _ _ _ _ _ => rfl)
      map_smul' := fun _ _ => DualElem.ext' (fun _ _ _ _ _ _ => rfl) }
  comm _ α := DualElem.ext' (fun y p q _ x b =>
    congrArg (_ + ·) (congrArg (koszulSign p • α.fn y p (q + 1) _ x ·)
      (((u.app z y).comm q b).symm)))

private def dualityFunctor {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (N : RightDGMod Q) (z : Q.Obj) : (DGBimodule Q)ᵒᵖ ⥤ CochainMod.{u} R where
  obj B := dualityCochain N z B.unop
  map u := dualityBimodMap N z u.unop
  map_id _ := rfl
  map_comp _ _ := rfl

private def dualityModMap {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    {N₁ N₂ : RightDGMod Q} (z : Q.Obj) (B : DGBimodule Q) (v : N₁ ⟶ N₂) :
    CochainHom (dualityCochain N₂ z B) (dualityCochain N₁ z B) where
  app _ :=
    { toFun := fun α =>
        { fn := fun y p q h => (α.fn y p q h).comp ((v.app y).app p)
          bal := fun hpr hrq h₁ h₂ x g b =>
            (congrArg (fun k => α.fn _ _ _ h₁ k b) (v.comm_act hpr x g)).trans
              (α.bal hpr hrq h₁ h₂ _ g b) }
      map_add' := fun _ _ => DualElem.ext' (fun _ _ _ _ _ _ => rfl)
      map_smul' := fun _ _ => DualElem.ext' (fun _ _ _ _ _ _ => rfl) }
  comm _ α := DualElem.ext' (fun y p q _ x b =>
    congrArg (· + _) (congrArg (fun k => α.fn y (p + 1) q _ k b) (((v.app y).comm p x).symm)))

private theorem duality_zero_isAcyclic {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (N : RightDGMod Q) (z : Q.Obj) : IsAcyclic (dualityCochain N z (zeroBimodule Q)) := by
  intro n α _
  refine ⟨0, DualElem.ext' (fun y p q h x b => ?_)⟩
  have hb : b = 0 := PUnit.ext b 0
  have hL : (((dualityCochain N z (zeroBimodule Q)).diff n) 0).fn y p q h x b = 0 := by
    show dualDiffFn 0 y p q h x b = 0
    rw [dualDiffFn_apply]
    show (0 : InjCogen.{u} R) + koszulSign p • (0 : InjCogen.{u} R) = 0
    rw [smul_zero, add_zero]
  exact hL.trans (by rw [hb, map_zero])

private theorem duality_shift_isAcyclic {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (N : RightDGMod Q) (z : Q.Obj) {B : DGBimodule Q} (k : ℤ)
    (hB : IsAcyclic (dualityCochain N z B)) :
    IsAcyclic (dualityCochain N z (shiftBimodule B k)) := by
  have e : shiftCochain (dualityCochain N z B) (-k) ≅
      dualityCochain N z (shiftBimodule B k) :=
    mkCochainIso
      (fun n =>
        { toFun := fun α =>
            { fn := fun y p q h =>
                koszulSign (p * k) • α.fn y p (q + k) (by omega)
              bal := fun {y y' p r q pr rq} hpr hrq h₁ h₂ x g b => by
                let α' : DualElem N z B (n + -k) := α
                let b' : (B.val z y).obj (q + k) := b
                show koszulSign (pr * k) • α'.fn y pr (q + k) _ (N.act hpr x g) b' =
                  koszulSign (p * k) • α'.fn y' p (rq + k) _ x
                    (koszulSign (r * k) • B.actL (show r + (q + k) = rq + k by omega) g b')
                rw [map_zsmul, ← mul_smul, ← koszulSign_add, ← add_mul, hpr]
                exact congrArg (koszulSign (pr * k) • ·) (α'.bal hpr _ _ _ x g b') }
          map_add' := fun α₁ α₂ => DualElem.ext' (fun y p q _ x b =>
            smul_add (koszulSign (p * k))
              (α₁.fn y p (q + k) (by omega) x b) (α₂.fn y p (q + k) (by omega) x b))
          map_smul' := fun r α => DualElem.ext' (fun y p q _ x b =>
            smul_comm (koszulSign (p * k)) r (α.fn y p (q + k) (by omega) x b))
          invFun := fun β =>
            { fn := fun y p q h =>
                koszulSign (p * k) •
                  LinearMap.flip ((LinearMap.flip (β.fn y p (q - k) (by omega))).comp
                    (cochainCast (B.val z y) (sub_add_cancel q k).symm))
              bal := fun {y y' p r q pr rq} hpr hrq h₁ h₂ x g b => by
                have hact : (shiftBimodule B k).actL (show r + (q - k) = rq - k by omega) g
                    (cochainCast (B.val z y) (sub_add_cancel q k).symm b) =
                    koszulSign (r * k) •
                      cochainCast (B.val z y') (sub_add_cancel rq k).symm (B.actL hrq g b) := by
                  show koszulSign (r * k) • B.actL _ g (cochainCast (B.val z y) _ b) = _
                  congr 1
                  have eq1 : q - k + k = q := sub_add_cancel q k
                  have eq2 : rq - k + k = rq := sub_add_cancel rq k
                  exact (@Eq.rec ℤ q (fun t et => ∀ (u : ℤ) (eu : rq = u) (ht : r + t = u),
                    B.actL ht g (cochainCast (B.val z y) et b) =
                      cochainCast (B.val z y') eu (B.actL hrq g b))
                    (fun u eu => by cases eu; intro _; rfl) _ eq1.symm _ eq2.symm _)
                let β' : DualElem N z (shiftBimodule B k) n := β
                let cb : ((shiftBimodule B k).val z y').obj (rq - k) :=
                  cochainCast (B.val z y') (sub_add_cancel rq k).symm (B.actL hrq g b)
                have hact' : (shiftBimodule B k).actL (show r + (q - k) = rq - k by omega) g
                    (cochainCast (B.val z y) (sub_add_cancel q k).symm b) =
                    koszulSign (r * k) • cb := hact
                have hb := (β'.bal hpr (show r + (q - k) = rq - k by omega)
                  (by omega) (by omega) x g
                  (cochainCast (B.val z y) (sub_add_cancel q k).symm b)).trans
                    ((congrArg (β'.fn y' p (rq - k) (by omega) x) hact').trans
                      (map_zsmul (β'.fn y' p (rq - k) (by omega) x) (koszulSign (r * k)) cb))
                show koszulSign (pr * k) •
                    β'.fn y pr (q - k) _ (N.act hpr x g)
                      (cochainCast (B.val z y) (sub_add_cancel q k).symm b) =
                  koszulSign (p * k) •
                    β'.fn y' p (rq - k) _ x
                      (cochainCast (B.val z y') (sub_add_cancel rq k).symm (B.actL hrq g b))
                have hks : koszulSign ((pr + r) * k) = koszulSign (p * k) := by
                  rw [← hpr, show (p + r + r) * k = p * k + (r * k + r * k) by ring,
                    koszulSign_add, koszulSign_add, koszulSign_sq, mul_one]
                rw [hb, ← mul_smul, ← koszulSign_add, ← add_mul, hks] }
          left_inv := fun α => DualElem.ext' (fun y p q h x b => by
            let α' : DualElem N z B (n + -k) := α
            show koszulSign (p * k) • (koszulSign (p * k) •
              α'.fn y p (q - k + k) (by omega) x
                (cochainCast (B.val z y) (sub_add_cancel q k).symm b)) =
              α'.fn y p q h x b
            rw [koszulSign_smul_smul (R := R)]
            have eq1 : q - k + k = q := sub_add_cancel q k
            exact (@Eq.rec ℤ q (fun t et => ∀ ht : p + t = -(n + -k),
              α'.fn y p t ht x (cochainCast (B.val z y) et b) = α'.fn y p q h x b)
              (fun _ => rfl) _ eq1.symm _))
          right_inv := fun β => DualElem.ext' (fun y p q h x b => by
            let β' : DualElem N z (shiftBimodule B k) n := β
            let b' : (B.val z y).obj (q + k) := b
            let cb' : ((shiftBimodule B k).val z y).obj (q + k - k) :=
              cochainCast (B.val z y) (sub_add_cancel (q + k) k).symm b'
            show koszulSign (p * k) • (koszulSign (p * k) •
              β'.fn y p (q + k - k) (by omega) x cb') = β'.fn y p q h x b
            rw [koszulSign_smul_smul (R := R)]
            have eq1 : q + k - k = q := add_sub_cancel_right q k
            exact (@Eq.rec ℤ q (fun t _ => ∀ (ht : p + t = -n) (eb : q + k = t + k),
              β'.fn y p t ht x (cochainCast (B.val z y) eb b') = β'.fn y p q h x b)
              (fun _ _ => rfl) _ eq1.symm _ _)) })
      (fun n α => DualElem.ext' (fun y p q h x b => by
        let α' : DualElem N z B (n + -k) := α
        let b' : (B.val z y).obj (q + k) := b
        have hcast : ∀ (m₁ m₂ : ℤ) (em : m₁ = m₂) (γ : DualElem N z B m₁)
            (h₁ : p + (q + k) = -m₁) (h₂ : p + (q + k) = -m₂),
            (cochainCast (dualityCochain N z B) em γ).fn y p (q + k) h₂ x b' =
              γ.fn y p (q + k) h₁ x b' := by
          intro m₁ m₂ em; cases em; intro _ _ _; rfl
        have hcb : ∀ (q₁ q₂ : ℤ) (eq' : q₁ = q₂) (w : (B.val z y).obj q₁)
            (h₁ : p + q₁ = -(n + -k)) (h₂ : p + q₂ = -(n + -k)),
            α'.fn y p q₂ h₂ x (cochainCast (B.val z y) eq' w) = α'.fn y p q₁ h₁ x w := by
          intro q₁ q₂ eq'; cases eq'; intro _ _ _; rfl
        let dα : DualElem N z B (n + -k + 1) := (dualityCochain N z B).diff (n + -k) α
        let cdα : DualElem N z B (n + 1 + -k) :=
          cochainCast (dualityCochain N z B) (add_right_comm n (-k) 1) dα
        have hcc : cdα.fn y p (q + k) (by omega) x b' = dα.fn y p (q + k) (by omega) x b' :=
          hcast (n + -k + 1) (n + 1 + -k) (add_right_comm n (-k) 1) dα (by omega) (by omega)
        show koszulSign (p * k) • (koszulSign (-k) • cdα.fn y p (q + k) (by omega) x b') =
          koszulSign ((p + 1) * k) • α'.fn y (p + 1) (q + k) _ ((N.val y).diff p x) b' +
            koszulSign p • (koszulSign (p * k) • α'.fn y p (q + 1 + k) _ x
              (koszulSign k • cochainCast (B.val z y) (add_right_comm q k 1)
                ((B.val z y).diff (q + k) b')))
        have hcb' := hcb (q + k + 1) (q + 1 + k) (add_right_comm q k 1)
          ((B.val z y).diff (q + k) b') (by omega) (by omega)
        rw [hcc, koszulSign_neg]
        change koszulSign (p * k) • (koszulSign k •
            (α'.fn y (p + 1) (q + k) _ ((N.val y).diff p x) b' +
              koszulSign p • α'.fn y p (q + k + 1) _ x ((B.val z y).diff (q + k) b'))) = _
        rw [smul_add, smul_add, map_zsmul (α'.fn y p (q + 1 + k) _ x), hcb']
        congr 1
        · rw [← mul_smul, ← koszulSign_add, add_one_mul]
        · rw [← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul]
          congr 1; ring))
  exact isAcyclic_of_iso e (shift_isAcyclic hB (-k))

private theorem duality_cone_isAcyclic {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (N : RightDGMod Q) (z : Q.Obj) {B₁ B₂ : DGBimodule Q} (u : B₁ ⟶ B₂)
    (h₁ : IsAcyclic (dualityCochain N z B₁)) (h₂ : IsAcyclic (dualityCochain N z B₂)) :
    IsAcyclic (dualityCochain N z (coneBimodule u)) := by
  let inlU : B₂ ⟶ coneBimodule u :=
    { app := fun x y =>
        { app := fun n => LinearMap.inl R ((B₂.val x y).obj n) ((B₁.val x y).obj (n + 1))
          comm := fun n a => Prod.ext
            ((add_zero ((B₂.val x y).diff n a)).symm.trans
              (congrArg ((B₂.val x y).diff n a + ·) (map_zero ((u.app x y).app (n + 1))).symm))
            (neg_zero.symm.trans (congrArg Neg.neg (map_zero ((B₁.val x y).diff (n + 1))).symm)) }
      comm_actL := fun {_ _ _ p q _} h g _ => Prod.ext rfl
        ((smul_zero (koszulSign p)).symm.trans (congrArg (koszulSign p • ·)
          (map_zero (B₁.actL ((add_assoc p q 1).symm.trans (congrArg (· + 1) h)) g)).symm))
      comm_actR := fun _ _ _ => Prod.ext rfl (LinearMap.map_zero₂ _ _).symm }
  let projU : coneBimodule u ⟶ shiftBimodule B₁ 1 :=
    { app := fun x y =>
        { app := fun n => LinearMap.snd R ((B₂.val x y).obj n) ((B₁.val x y).obj (n + 1))
          comm := fun n b =>
            let d₂ := (B₁.val x y).diff (n + 1) b.2
            (neg_one_smul ℤ d₂).symm.trans
              (congrArg (· • d₂) (if_neg Int.not_even_one).symm) }
      comm_actL := fun {_ _ _ p q _} h g b =>
        congrArg (fun t => koszulSign t •
          B₁.actL ((add_assoc p q 1).symm.trans (congrArg (· + 1) h)) g b.2) (mul_one p).symm
      comm_actR := fun _ _ _ => rfl }
  refine ses_isAcyclic (dualityBimodMap N z projU) (dualityBimodMap N z inlU)
    (fun n α₁ α₂ h => DualElem.ext' (fun y p q hpq x b =>
      congrArg (fun γ : DualElem N z (coneBimodule u) n => γ.fn y p q hpq x (0, b)) h))
    (fun n β => ⟨{
        fn := fun y p q hpq =>
          LinearMap.flip ((LinearMap.flip (β.fn y p q hpq)).comp (LinearMap.fst R _ _))
        bal := fun hpr hrq h₁ h₂ x g b => β.bal hpr hrq h₁ h₂ x g b.1 },
      DualElem.ext' (fun _ _ _ _ _ _ => rfl)⟩)
    (fun n γ => ⟨fun h0 => ⟨{
        fn := fun y p q hpq =>
          LinearMap.flip ((LinearMap.flip (γ.fn y p q hpq)).comp (LinearMap.inr R _ _))
        bal := fun {_ _ _ r q _ _} hpr hrq h₁ h₂ x g b =>
          let γ' : DualElem N z (coneBimodule u) n := γ
          let b' : (B₁.val z _).obj (q + 1) := b
          (γ'.bal hpr hrq h₁ h₂ x g (0, b')).trans (congrArg (γ'.fn _ _ _ h₂ x)
            (Prod.ext (map_zero _) (congrArg
              (fun k => koszulSign k • B₁.actL
                ((add_assoc r q 1).symm.trans (congrArg (· + 1) hrq)) g b')
              (mul_one r).symm))) },
      DualElem.ext' (fun y p q hpq x b => by
        have hfst : γ.fn y p q hpq x (b.1, 0) = 0 :=
          congrArg (fun δ : DualElem N z B₂ n => δ.fn y p q hpq x b.1) h0
        have hsplit : b = (b.1, 0) + (0, b.2) := Prod.ext (add_zero _).symm (zero_add _).symm
        exact ((congrArg (γ.fn y p q hpq x) hsplit).trans
          (((γ.fn y p q hpq x).map_add _ _).trans
            ((congrArg (· + _) hfst).trans (zero_add _)))).symm)⟩,
      fun ⟨α, hα⟩ =>
        let α' : DualElem N z (shiftBimodule B₁ 1) n := α
        DualElem.ext' (fun y p q hpq x b =>
          (congrArg (fun δ : DualElem N z B₂ n => δ.fn y p q hpq x b)
            (congrArg ((dualityBimodMap N z inlU).app n) hα.symm)).trans
            (map_zero (α'.fn y p q hpq x)))⟩)
    (duality_shift_isAcyclic N z 1 h₁) h₂

private theorem duality_diag_imp_acyclic {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (N : RightDGMod Q) (z : Q.Obj)
    (h : IsAcyclic (dualityCochain N z (diagBimodule Q))) : IsAcyclic (N.val z) := by
  have e : dualityCochain N z (diagBimodule Q) ≅ injDualCochain (N.val z) :=
    mkCochainIso
      (fun n =>
        { toFun := fun α => (α.fn z (-n) 0 (add_zero _)).flip (Q.idElem z)
          map_add' := fun _ _ => LinearMap.ext (fun _ => rfl)
          map_smul' := fun _ _ => LinearMap.ext (fun _ => rfl)
          invFun := fun φ =>
            let φ' : (N.val z).obj (-n) →ₗ[R] InjCogen.{u} R := φ
            { fn := fun y p q hpq => (N.act hpq).compr₂ φ'
              bal := fun hpr hrq h₁ h₂ x g b =>
                congrArg φ' (N.act_comp hpr hrq h₁ h₂ x g b) }
          left_inv := fun α => DualElem.ext' (fun y p q hpq x b => by
            let α' : DualElem N z (diagBimodule Q) n := α
            exact (α'.bal hpq (add_zero q) (add_zero (-n)) hpq x b (Q.idElem z)).trans
              (congrArg (α'.fn y p q hpq x) (Q.comp_id q b)))
          right_inv := fun φ => LinearMap.ext (fun x => by
            let φ' : (N.val z).obj (-n) →ₗ[R] InjCogen.{u} R := φ
            exact congrArg φ' (N.act_id z (-n) x)) })
      (fun n α => LinearMap.ext (fun x => by
        let α' : DualElem N z (diagBimodule Q) n := α
        let idz : ((diagBimodule Q).val z z).obj 0 := Q.idElem z
        let didz : ((diagBimodule Q).val z z).obj (0 + 1) := (Q.hom z z).diff 0 (Q.idElem z)
        have hz0 : α'.fn z (-(n + 1)) (0 + 1) (by omega) x didz = 0 :=
          (congrArg (α'.fn z (-(n + 1)) (0 + 1) (by omega) x) (Q.id_closed z)).trans (map_zero _)
        show α'.fn z (-(n + 1) + 1) 0 (by omega) ((N.val z).diff (-(n + 1)) x) idz +
            koszulSign (-(n + 1)) • α'.fn z (-(n + 1)) (0 + 1) (by omega) x didz =
          α'.fn z (-n) 0 (add_zero (-n))
            (cochainCast (N.val z) _ ((N.val z).diff (-(n + 1)) x)) idz
        rw [hz0, smul_zero, add_zero]
        have he : -(n + 1) + 1 = -n := by omega
        exact (@Eq.rec ℤ (-(n + 1) + 1) (fun t et => ∀ ht : t + 0 = -n,
          α'.fn z (-(n + 1) + 1) 0 (by omega) ((N.val z).diff (-(n + 1)) x) idz =
            α'.fn z t 0 ht (cochainCast (N.val z) et ((N.val z).diff (-(n + 1)) x)) idz)
          (fun _ => rfl) (-n) he (add_zero (-n)))))
  exact isAcyclic_of_injDual (isAcyclic_of_iso e h)

private def repDualTerm {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (N : RightDGMod Q) (z y₀ x₀ : Q.Obj) (n : ℤ)
    (γ : ∀ k : ℤ, (Q.hom z x₀).obj k →ₗ[R] ((N.val y₀).obj (-(k + n)) →ₗ[R] InjCogen.{u} R))
    (y : Q.Obj) (p q : ℤ) (hpq : p + q = -n) (x : (N.val y).obj p) (c : Bideg q) :
    TensorProduct R ((Q.hom y₀ y).obj c.1.1) ((Q.hom z x₀).obj c.1.2) →ₗ[R] InjCogen.{u} R :=
  let ha : p + c.1.1 = -(c.1.2 + n) := by have := c.2; omega
  TensorProduct.lift
    { toFun := fun g => quarterSign c.1.2 • (γ c.1.2).flip (N.act ha x g)
      map_add' := fun g₁ g₂ => LinearMap.ext (fun f => by
        show quarterSign c.1.2 • γ c.1.2 f (N.act ha x (g₁ + g₂)) =
          quarterSign c.1.2 • γ c.1.2 f (N.act ha x g₁) +
            quarterSign c.1.2 • γ c.1.2 f (N.act ha x g₂)
        rw [map_add, map_add, smul_add])
      map_smul' := fun r g => LinearMap.ext (fun f => by
        show quarterSign c.1.2 • γ c.1.2 f (N.act ha x (r • g)) =
          r • (quarterSign c.1.2 • γ c.1.2 f (N.act ha x g))
        rw [map_smul, map_smul, smul_comm]) }

private noncomputable def repDualMap {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (N : RightDGMod Q) (z y₀ x₀ : Q.Obj) (n : ℤ)
    (γ : ∀ k : ℤ, (Q.hom z x₀).obj k →ₗ[R] ((N.val y₀).obj (-(k + n)) →ₗ[R] InjCogen.{u} R))
    (y : Q.Obj) (p q : ℤ) (hpq : p + q = -n) (x : (N.val y).obj p) :
    ((repBimodule Q y₀ x₀).val z y).obj q →ₗ[R] InjCogen.{u} R :=
  DirectSum.toModule R (Bideg q) _ (repDualTerm N z y₀ x₀ n γ y p q hpq x)

private theorem repDualMap_incl {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (N : RightDGMod Q) (z y₀ x₀ : Q.Obj) (n : ℤ)
    (γ : ∀ k : ℤ, (Q.hom z x₀).obj k →ₗ[R] ((N.val y₀).obj (-(k + n)) →ₗ[R] InjCogen.{u} R))
    (y : Q.Obj) (p q : ℤ) (hpq : p + q = -n) (x : (N.val y).obj p) (c : Bideg q)
    (g : (Q.hom y₀ y).obj c.1.1) (f : (Q.hom z x₀).obj c.1.2) :
    repDualMap N z y₀ x₀ n γ y p q hpq x (tensorIncl (Q.hom y₀ y) (Q.hom z x₀) c.2 g f) =
      quarterSign c.1.2 • γ c.1.2 f
        (N.act (show p + c.1.1 = -(c.1.2 + n) by have := c.2; omega) x g) :=
  DirectSum.toModule_lof R
    (M := fun d : Bideg q => TensorProduct R ((Q.hom y₀ y).obj d.1.1) ((Q.hom z x₀).obj d.1.2))
    (N := InjCogen.{u} R) (φ := repDualTerm N z y₀ x₀ n γ y p q hpq x) c (g ⊗ₜ[R] f)

private noncomputable def repDualElem {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (N : RightDGMod Q) (z y₀ x₀ : Q.Obj) (n : ℤ)
    (γ : ∀ k : ℤ, (Q.hom z x₀).obj k →ₗ[R] ((N.val y₀).obj (-(k + n)) →ₗ[R] InjCogen.{u} R)) :
    DualElem N z (repBimodule Q y₀ x₀) n where
  fn y p q hpq :=
    { toFun := repDualMap N z y₀ x₀ n γ y p q hpq
      map_add' := fun x₁ x₂ => DirectSum.linearMap_ext R (fun (c : Bideg q) =>
        TensorProduct.ext' (fun g f =>
          let ha : p + c.1.1 = -(c.1.2 + n) := by have := c.2; omega
          let v₁ : InjCogen.{u} R := γ c.1.2 f (N.act ha x₁ g)
          let v₂ : InjCogen.{u} R := γ c.1.2 f (N.act ha x₂ g)
          (repDualMap_incl N z y₀ x₀ n γ y p q hpq (x₁ + x₂) c g f).trans
            ((congrArg (fun u => quarterSign c.1.2 • γ c.1.2 f u)
              (LinearMap.map_add₂ (N.act ha) x₁ x₂ g)).trans
              ((congrArg (quarterSign c.1.2 • ·)
                (map_add (γ c.1.2 f) (N.act ha x₁ g) (N.act ha x₂ g))).trans
                ((smul_add (quarterSign c.1.2) v₁ v₂).trans (congrArg₂ (· + ·)
                  (repDualMap_incl N z y₀ x₀ n γ y p q hpq x₁ c g f).symm
                  (repDualMap_incl N z y₀ x₀ n γ y p q hpq x₂ c g f).symm))))))
      map_smul' := fun r x => DirectSum.linearMap_ext R (fun (c : Bideg q) =>
        TensorProduct.ext' (fun g f =>
          let ha : p + c.1.1 = -(c.1.2 + n) := by have := c.2; omega
          let v : InjCogen.{u} R := γ c.1.2 f (N.act ha x g)
          (repDualMap_incl N z y₀ x₀ n γ y p q hpq (r • x) c g f).trans
            ((congrArg (fun u => quarterSign c.1.2 • γ c.1.2 f u)
              (LinearMap.map_smul₂ (N.act ha) r x g)).trans
              ((congrArg (quarterSign c.1.2 • ·) (map_smul (γ c.1.2 f) r (N.act ha x g))).trans
                ((smul_comm (quarterSign c.1.2) r v).trans (congrArg (r • ·)
                  (repDualMap_incl N z y₀ x₀ n γ y p q hpq x c g f).symm)))))) }
  bal {y y' p r q pr rq} hpr hrq h₁ h₂ x g₀ b := DFunLike.congr_fun
    (f := repDualMap N z y₀ x₀ n γ y pr q h₁ (N.act hpr x g₀))
    (g := (repDualMap N z y₀ x₀ n γ y' p rq h₂ x).comp ((repBimodule Q y₀ x₀).actL hrq g₀))
    (DirectSum.linearMap_ext R (fun (c : Bideg q) => TensorProduct.ext' (fun g f =>
      let c' : Bideg rq := ⟨(r + c.1.1, c.1.2),
        (add_assoc r c.1.1 c.1.2).trans ((congrArg (r + ·) c.2).trans hrq)⟩
      (repDualMap_incl N z y₀ x₀ n γ y pr q h₁ (N.act hpr x g₀) c g f).trans
        ((congrArg (fun u => quarterSign c.1.2 • γ c.1.2 f u)
          (N.act_comp hpr rfl (by have := c.2; omega) (by have := c.2; omega) x g₀ g)).trans
          ((repDualMap_incl N z y₀ x₀ n γ y' p rq h₂ x c' (Q.comp rfl g₀ g) f).symm.trans
            (congrArg (repDualMap N z y₀ x₀ n γ y' p rq h₂ x)
              (repActL_incl Q y₀ x₀ z y y' hrq g₀ c g f).symm)))))) b

private theorem duality_rep_isAcyclic {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (N : RightDGMod Q) (z y₀ x₀ : Q.Obj)
    (hP : IsHProjective (Q.hom z x₀)) (hN : IsAcyclic (N.val y₀)) :
    IsAcyclic (dualityCochain N z (repBimodule Q y₀ x₀)) := by
  let B := repBimodule Q y₀ x₀
  let E := injDualCochain (N.val y₀)
  let mkLin : ∀ (n : ℤ) (α : DualElem N z B n) (k : ℤ),
      (Q.hom z x₀).obj k →ₗ[R] ((N.val y₀).obj (-(k + n)) →ₗ[R] InjCogen.{u} R) :=
    fun n α k =>
      let hpq : -(k + n) + k = -n := by omega
      let bMap : (Q.hom z x₀).obj k →ₗ[R] (B.val z y₀).obj k :=
        tensorIncl (Q.hom y₀ y₀) (Q.hom z x₀) (zero_add k) (Q.idElem y₀)
      quarterSign k • (LinearMap.flip (α.fn y₀ (-(k + n)) k hpq)).comp bMap
  have e : homCochain (Q.hom z x₀) E ≅ dualityCochain N z B :=
    mkCochainIso
      (fun n =>
        { toFun := repDualElem N z y₀ x₀ n
          map_add' := fun γ₁ γ₂ => DualElem.ext' (fun y p q hpq x b => DFunLike.congr_fun
            (f := repDualMap N z y₀ x₀ n (γ₁ + γ₂) y p q hpq x)
            (g := repDualMap N z y₀ x₀ n γ₁ y p q hpq x + repDualMap N z y₀ x₀ n γ₂ y p q hpq x)
            (DirectSum.linearMap_ext R (fun (c : Bideg q) => TensorProduct.ext' (fun g f => by
              change repDualMap N z y₀ x₀ n (γ₁ + γ₂) y p q hpq x
                  (tensorIncl (Q.hom y₀ y) (Q.hom z x₀) c.2 g f) =
                repDualMap N z y₀ x₀ n γ₁ y p q hpq x
                  (tensorIncl (Q.hom y₀ y) (Q.hom z x₀) c.2 g f) +
                repDualMap N z y₀ x₀ n γ₂ y p q hpq x
                  (tensorIncl (Q.hom y₀ y) (Q.hom z x₀) c.2 g f)
              rw [repDualMap_incl N z y₀ x₀ n (γ₁ + γ₂) y p q hpq x c g f,
                repDualMap_incl N z y₀ x₀ n γ₁ y p q hpq x c g f,
                repDualMap_incl N z y₀ x₀ n γ₂ y p q hpq x c g f]
              exact smul_add (quarterSign c.1.2) _ _))) b)
          map_smul' := fun r γ => DualElem.ext' (fun y p q hpq x b => DFunLike.congr_fun
            (f := repDualMap N z y₀ x₀ n (r • γ) y p q hpq x)
            (g := r • repDualMap N z y₀ x₀ n γ y p q hpq x)
            (DirectSum.linearMap_ext R (fun (c : Bideg q) => TensorProduct.ext' (fun g f => by
              change repDualMap N z y₀ x₀ n (r • γ) y p q hpq x
                  (tensorIncl (Q.hom y₀ y) (Q.hom z x₀) c.2 g f) =
                r • repDualMap N z y₀ x₀ n γ y p q hpq x
                  (tensorIncl (Q.hom y₀ y) (Q.hom z x₀) c.2 g f)
              rw [repDualMap_incl N z y₀ x₀ n (r • γ) y p q hpq x c g f,
                repDualMap_incl N z y₀ x₀ n γ y p q hpq x c g f]
              exact smul_comm (quarterSign c.1.2) r _))) b)
          invFun := mkLin n
          left_inv := fun γ => funext (fun k => LinearMap.ext (fun f => LinearMap.ext (fun u => by
            let c0 : Bideg k := ⟨(0, k), zero_add k⟩
            let γk : (Q.hom z x₀).obj k →ₗ[R]
                ((N.val y₀).obj (-(k + n)) →ₗ[R] InjCogen.{u} R) := γ k
            show quarterSign k • repDualMap N z y₀ x₀ n γ y₀ (-(k + n)) k (by omega) u
                (tensorIncl (Q.hom y₀ y₀) (Q.hom z x₀) c0.2 (Q.idElem y₀) f) = γk f u
            rw [repDualMap_incl N z y₀ x₀ n γ y₀ (-(k + n)) k _ u c0,
              ← mul_smul, quarterSign_sq, one_smul]
            exact congrArg (γk f) (N.act_id y₀ (-(k + n)) u))))
          right_inv := fun α => DualElem.ext' (fun y p q hpq x b => DFunLike.congr_fun
            (f := repDualMap N z y₀ x₀ n (mkLin n α) y p q hpq x)
            (g := α.fn y p q hpq x)
            (DirectSum.linearMap_ext R (fun (c : Bideg q) => TensorProduct.ext' (fun g f => by
              let α' : DualElem N z B n := α
              change repDualMap N z y₀ x₀ n (mkLin n α) y p q hpq x
                  (tensorIncl (Q.hom y₀ y) (Q.hom z x₀) c.2 g f) =
                α'.fn y p q hpq x (tensorIncl (Q.hom y₀ y) (Q.hom z x₀) c.2 g f)
              rw [repDualMap_incl N z y₀ x₀ n (mkLin n α) y p q hpq x c]
              change quarterSign c.1.2 • (quarterSign c.1.2 •
                α'.fn y₀ (-(c.1.2 + n)) c.1.2 (by have := c.2; omega)
                  (N.act (show p + c.1.1 = -(c.1.2 + n) by have := c.2; omega) x g)
                  (tensorIncl (Q.hom y₀ y₀) (Q.hom z x₀) (zero_add c.1.2) (Q.idElem y₀) f)) = _
              have hbal := α'.bal (show p + c.1.1 = -(c.1.2 + n) by have := c.2; omega) c.2
                (by have := c.2; omega) hpq x g
                (tensorIncl (Q.hom y₀ y₀) (Q.hom z x₀) (zero_add c.1.2) (Q.idElem y₀) f)
              rw [← mul_smul, quarterSign_sq, one_smul]
              refine hbal.trans ?_
              congr 1
              rw [repActL_incl Q y₀ x₀ z y₀ y c.2 g ⟨(0, c.1.2), zero_add c.1.2⟩ (Q.idElem y₀) f]
              have hcomp : Q.comp (add_zero c.1.1) g (Q.idElem y₀) = g := Q.comp_id c.1.1 g
              exact (@Eq.rec ℤ c.1.1 (fun t et => ∀ (ht : t + c.1.2 = q) (g' : (Q.hom y₀ y).obj t),
                g' = cochainCast (Q.hom y₀ y) et g →
                tensorIncl (Q.hom y₀ y) (Q.hom z x₀) ht g' f =
                  tensorIncl (Q.hom y₀ y) (Q.hom z x₀) c.2 g f)
                (fun _ _ hg => by rw [hg]; rfl) (c.1.1 + 0) (add_zero c.1.1).symm _
                (Q.comp (rfl : c.1.1 + 0 = c.1.1 + 0) g (Q.idElem y₀))
                (by
                  have ea : c.1.1 + 0 = c.1.1 := add_zero c.1.1
                  exact (@Eq.rec ℤ (c.1.1 + 0) (fun t et => ∀ ht : c.1.1 + 0 = t,
                    Q.comp rfl g (Q.idElem y₀) =
                      cochainCast (Q.hom y₀ y) et.symm (Q.comp ht g (Q.idElem y₀)))
                    (fun _ => rfl) c.1.1 ea (add_zero c.1.1)).trans
                    (congrArg (cochainCast (Q.hom y₀ y) ea.symm) hcomp)))))) b) })
      (fun n γ => DualElem.ext' (fun y p q hpq x b => by
        let γ' : ∀ k : ℤ, (Q.hom z x₀).obj k →ₗ[R]
            ((N.val y₀).obj (-(k + n)) →ₗ[R] InjCogen.{u} R) := γ
        let dγ : ∀ k : ℤ, (Q.hom z x₀).obj k →ₗ[R]
            ((N.val y₀).obj (-(k + (n + 1))) →ₗ[R] InjCogen.{u} R) :=
          (homCochain (Q.hom z x₀) E).diff n γ
        let lhs : (B.val z y).obj q →ₗ[R] InjCogen.{u} R :=
          repDualMap N z y₀ x₀ (n + 1) dγ y p q hpq x
        let rhs : (B.val z y).obj q →ₗ[R] InjCogen.{u} R :=
          repDualMap N z y₀ x₀ n γ' y (p + 1) q (by omega) ((N.val y).diff p x) +
            koszulSign p • (repDualMap N z y₀ x₀ n γ' y p (q + 1) (by omega) x).comp
              ((B.val z y).diff q)
        exact DFunLike.congr_fun (f := lhs) (g := rhs)
          (DirectSum.linearMap_ext R (fun (c : Bideg q) => TensorProduct.ext' (fun g f => by
            let c1 : Bideg (q + 1) := ⟨(c.1.1 + 1, c.1.2),
              (add_right_comm c.1.1 1 c.1.2).trans (congrArg (· + 1) c.2)⟩
            let c2 : Bideg (q + 1) := ⟨(c.1.1, c.1.2 + 1),
              (add_assoc c.1.1 c.1.2 1).symm.trans (congrArg (· + 1) c.2)⟩
            change lhs (tensorIncl (Q.hom y₀ y) (Q.hom z x₀) c.2 g f) =
              rhs (tensorIncl (Q.hom y₀ y) (Q.hom z x₀) c.2 g f)
            have hl := repDualMap_incl N z y₀ x₀ (n + 1) dγ y p q hpq x c g f
            have hdB : (B.val z y).diff q (tensorIncl (Q.hom y₀ y) (Q.hom z x₀) c.2 g f) =
                tensorIncl (Q.hom y₀ y) (Q.hom z x₀) c1.2 ((Q.hom y₀ y).diff c.1.1 g) f +
                koszulSign c.1.1 •
                  tensorIncl (Q.hom y₀ y) (Q.hom z x₀) c2.2 g ((Q.hom z x₀).diff c.1.2 f) :=
              tensorDiff_incl (Q.hom y₀ y) (Q.hom z x₀) c g f
            have hr1 := repDualMap_incl N z y₀ x₀ n γ' y (p + 1) q (by omega)
              ((N.val y).diff p x) c g f
            have hr2 := repDualMap_incl N z y₀ x₀ n γ' y p (q + 1) (by omega) x c1
              ((Q.hom y₀ y).diff c.1.1 g) f
            have hr3 := repDualMap_incl N z y₀ x₀ n γ' y p (q + 1) (by omega) x c2
              g ((Q.hom z x₀).diff c.1.2 f)
            have hact_cast : ∀ (m₁ m₂ : ℤ) (em : m₁ = m₂) (hm₁ : p + c.1.1 = m₁)
                (φ : (N.val y₀).obj m₂ →ₗ[R] InjCogen.{u} R),
                φ (cochainCast (N.val y₀) em (N.act hm₁ x g)) =
                  φ (N.act (hm₁.trans em) x g) := by
              intro m₁ m₂ em; cases em; intro _ _; rfl
            have hdiff_cast : ∀ (m : ℤ) (em : -(c.1.2 + (n + 1)) + 1 = m)
                (hm : p + c.1.1 = -(c.1.2 + (n + 1))),
                cochainCast (N.val y₀) em ((N.val y₀).diff (-(c.1.2 + (n + 1))) (N.act hm x g)) =
                  N.act (show p + 1 + c.1.1 = m by omega) ((N.val y).diff p x) g +
                    koszulSign p • N.act (show p + (c.1.1 + 1) = m by omega)
                      x ((Q.hom y₀ y).diff c.1.1 g) := by
              intro m em hm; rw [N.diff_act hm x g]; cases em; rfl
            have hdγ : dγ c.1.2 f
                (N.act (show p + c.1.1 = -(c.1.2 + (n + 1)) by have := c.2; omega) x g) =
                γ' c.1.2 f (N.act (show p + 1 + c.1.1 = -(c.1.2 + n) by have := c.2; omega)
                    ((N.val y).diff p x) g) +
                  koszulSign p • γ' c.1.2 f
                    (N.act (show p + (c.1.1 + 1) = -(c.1.2 + n) by have := c.2; omega)
                      x ((Q.hom y₀ y).diff c.1.1 g)) -
                  koszulSign n • γ' (c.1.2 + 1) ((Q.hom z x₀).diff c.1.2 f)
                    (N.act (show p + c.1.1 = -(c.1.2 + 1 + n) by have := c.2; omega) x g) := by
              let u := N.act (show p + c.1.1 = -(c.1.2 + (n + 1)) by have := c.2; omega) x g
              have hc1 : ∀ (a₁ a₂ : ℤ) (ea : a₁ = a₂) (ψ : E.obj a₁)
                  (w : (N.val y₀).obj (-a₂)),
                  (show (N.val y₀).obj (-a₂) →ₗ[R] InjCogen.{u} R from cochainCast E ea ψ) w =
                    (show (N.val y₀).obj (-a₁) →ₗ[R] InjCogen.{u} R from ψ)
                      (cochainCast (N.val y₀) (congrArg Neg.neg ea.symm) w) := by
                intro a₁ a₂ ea; cases ea; intro _ _; rfl
              have t1 := hc1 (c.1.2 + n + 1) (c.1.2 + (n + 1)) (add_assoc c.1.2 n 1)
                (E.diff (c.1.2 + n) (γ' c.1.2 f)) u
              have t2 := hc1 (c.1.2 + 1 + n) (c.1.2 + (n + 1))
                ((add_right_comm c.1.2 1 n).trans (add_assoc c.1.2 n 1))
                (γ' (c.1.2 + 1) ((Q.hom z x₀).diff c.1.2 f)) u
              refine (congrArg₂ (· - ·) t1 (congrArg (koszulSign n • ·) t2)).trans ?_
              change γ' c.1.2 f (cochainCast (N.val y₀) _
                  ((N.val y₀).diff (-(c.1.2 + n + 1)) (cochainCast (N.val y₀) _ u))) -
                koszulSign n • γ' (c.1.2 + 1) ((Q.hom z x₀).diff c.1.2 f)
                  (cochainCast (N.val y₀) _ u) = _
              rw [cochainCast_apply_diff, cochainCast_trans,
                hdiff_cast (-(c.1.2 + n)) (by omega) _, map_add, map_zsmul, hact_cast]
            show lhs (tensorIncl (Q.hom y₀ y) (Q.hom z x₀) c.2 g f) =
              repDualMap N z y₀ x₀ n γ' y (p + 1) q (by omega) ((N.val y).diff p x)
                (tensorIncl (Q.hom y₀ y) (Q.hom z x₀) c.2 g f) +
              koszulSign p • repDualMap N z y₀ x₀ n γ' y p (q + 1) (by omega) x
                ((B.val z y).diff q (tensorIncl (Q.hom y₀ y) (Q.hom z x₀) c.2 g f))
            let rdm := repDualMap N z y₀ x₀ n γ' y p (q + 1) (by omega) x
            have hdB' : rdm ((B.val z y).diff q (tensorIncl (Q.hom y₀ y) (Q.hom z x₀) c.2 g f)) =
                rdm (tensorIncl (Q.hom y₀ y) (Q.hom z x₀) c1.2 ((Q.hom y₀ y).diff c.1.1 g) f) +
                  koszulSign c.1.1 •
                    rdm (tensorIncl (Q.hom y₀ y) (Q.hom z x₀) c2.2 g
                      ((Q.hom z x₀).diff c.1.2 f)) :=
              (congrArg rdm hdB).trans
                ((map_add rdm _ _).trans (congrArg (_ + ·) (map_zsmul rdm _ _)))
            rw [hl, hdγ, hdB', hr1, hr2, hr3, smul_sub, smul_add, smul_add,
              smul_comm (quarterSign c.1.2) (koszulSign p), sub_eq_add_neg, add_assoc]
            congr 2
            rw [quarterSign_succ, smul_smul, smul_smul, smul_smul, ← neg_smul]
            congr 1
            have hrel : p + c.1.1 = -c.1.2 + (-n) + (-1) := by have := c.2; omega
            have hs : koszulSign p * koszulSign c.1.1 * koszulSign c.1.2 = -koszulSign n := by
              rw [← koszulSign_add, hrel, koszulSign_add, koszulSign_add,
                show koszulSign (-1) = -1 by rw [koszulSign_neg]; exact if_neg Int.not_even_one,
                koszulSign_neg, koszulSign_neg]
              have hring : koszulSign c.1.2 * koszulSign n * -1 * koszulSign c.1.2 =
                  (koszulSign c.1.2 * koszulSign c.1.2) * (-koszulSign n) := by ring
              exact hring.trans
                ((congrArg (· * (-koszulSign n)) (koszulSign_sq c.1.2)).trans (one_mul _))
            have h1 : -(quarterSign c.1.2 * koszulSign n) =
                (-koszulSign n) * quarterSign c.1.2 := by ring
            exact h1.trans ((congrArg (· * quarterSign c.1.2) hs.symm).trans
              (mul_assoc (koszulSign p * koszulSign c.1.1) (koszulSign c.1.2)
                (quarterSign c.1.2)))))) b))
  exact isAcyclic_of_iso e (homCochain_isAcyclic hP (injDual_isAcyclic hN))

private def yonedaMod {R : Type u} [CommRing R] (T : DGCat.{u} R) (w : T.Obj) :
    RightDGMod T where
  val x := T.hom x w
  act h := T.comp h
  act_id _ p g := T.comp_id p g
  act_comp hpq hqr h₁ h₂ a g f := T.comp_assoc hpq hqr h₁ h₂ a g f
  diff_act h a f := T.diff_comp h a f

private def coneMod {R : Type u} [CommRing R] {T : DGCat.{u} R} {M₁ M₂ : RightDGMod T}
    (u : M₁ ⟶ M₂) : RightDGMod T where
  val x := coneCochain (u.app x)
  act {_ _ p q pq} h :=
    let h1 : (p + 1) + q = pq + 1 := (add_right_comm p 1 q).trans (congrArg (· + 1) h)
    LinearMap.mk₂ R (fun m f => (M₂.act h m.1 f, M₁.act h1 m.2 f))
      (fun a b f => Prod.ext (LinearMap.map_add₂ _ a.1 b.1 f) (LinearMap.map_add₂ _ a.2 b.2 f))
      (fun r a f => Prod.ext (LinearMap.map_smul₂ _ r a.1 f) (LinearMap.map_smul₂ _ r a.2 f))
      (fun a f₁ f₂ => Prod.ext (map_add _ f₁ f₂) (map_add _ f₁ f₂))
      (fun r a f => Prod.ext (map_smul _ r f) (map_smul _ r f))
  act_id x p m := Prod.ext (M₂.act_id x p m.1) (M₁.act_id x (p + 1) m.2)
  act_comp hpq hqr h₁ h₂ m g f :=
    Prod.ext (M₂.act_comp hpq hqr h₁ h₂ m.1 g f)
      (M₁.act_comp ((add_right_comm _ 1 _).trans (congrArg (· + 1) hpq)) hqr
        ((add_right_comm _ 1 _).trans (congrArg (· + 1) h₁))
        ((add_right_comm _ 1 _).trans (congrArg (· + 1) h₂)) m.2 g f)
  diff_act {x y p q pq} h m f := by
    let m₁ : (M₂.val y).obj p := m.1
    let m₂ : (M₁.val y).obj (p + 1) := m.2
    refine Prod.ext ?_ ?_
    · show (M₂.val x).diff pq (M₂.act h m₁ f) + (u.app x).app (pq + 1) (M₁.act _ m₂ f) =
        M₂.act _ ((M₂.val y).diff p m₁ + (u.app y).app (p + 1) m₂) f +
          koszulSign p • M₂.act _ m₁ ((T.hom x y).diff q f)
      rw [M₂.diff_act h m₁ f, u.comm_act _ m₂ f, LinearMap.map_add₂]; abel
    · show -(M₁.val x).diff (pq + 1) (M₁.act _ m₂ f) =
        M₁.act _ (-(M₁.val y).diff (p + 1) m₂) f +
          koszulSign p • M₁.act _ m₂ ((T.hom x y).diff q f)
      rw [M₁.diff_act _ m₂ f, neg_add, LinearMap.map_neg₂, koszulSign_succ, neg_smul, neg_neg]

private def coneModInl {R : Type u} [CommRing R] {T : DGCat.{u} R} {M₁ M₂ : RightDGMod T}
    (u : M₁ ⟶ M₂) : M₂ ⟶ coneMod u where
  app x :=
    { app := fun n => LinearMap.inl R ((M₂.val x).obj n) ((M₁.val x).obj (n + 1))
      comm := fun n a => Prod.ext
        ((add_zero ((M₂.val x).diff n a)).symm.trans
          (congrArg ((M₂.val x).diff n a + ·) (map_zero ((u.app x).app (n + 1))).symm))
        (neg_zero.symm.trans (congrArg Neg.neg (map_zero ((M₁.val x).diff (n + 1))).symm)) }
  comm_act _ _ _ := Prod.ext rfl (LinearMap.map_zero₂ _ _).symm

private theorem duality_yonedaShift_isAcyclic {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (w z : Q.Obj) (k : ℤ) {B : DGBimodule Q} (hB : IsAcyclic (B.val z w)) :
    IsAcyclic (dualityCochain (shiftMod (yonedaMod Q w) k) z B) := by
  let E := injDualCochain (shiftCochain (B.val z w) k)
  have e : E ≅ dualityCochain (shiftMod (yonedaMod Q w) k) z B :=
    mkCochainIso
      (fun n =>
        { toFun := fun φ =>
            { fn := fun y p q hpq =>
                (B.actL (show (p + k) + q = -n + k by omega)).compr₂ φ
              bal := fun {_ _ p r _ pr _} hpr hrq _ _ x g b => by
                let φ' : (B.val z w).obj (-n + k) →ₗ[R] InjCogen.{u} R := φ
                exact congrArg φ'
                  (B.actL_comp (show (p + k) + r = pr + k by omega) hrq _ _ x g b) }
          map_add' := fun _ _ => DualElem.ext' (fun _ _ _ _ _ _ => rfl)
          map_smul' := fun _ _ => DualElem.ext' (fun _ _ _ _ _ _ => rfl)
          invFun := fun α =>
            α.fn w (-k) (-n + k) (by omega)
              (cochainCast (Q.hom w w) (neg_add_cancel k).symm (Q.idElem w))
          left_inv := fun φ => LinearMap.ext (fun b => by
            let φ' : (B.val z w).obj (-n + k) →ₗ[R] InjCogen.{u} R := φ
            show φ' (B.actL _ (cochainCast (Q.hom w w) (neg_add_cancel k).symm (Q.idElem w)) b) =
              φ' b
            congr 1
            have he : -k + k = 0 := neg_add_cancel k
            exact (@Eq.rec ℤ 0 (fun t et => ∀ ht : t + (-n + k) = -n + k,
              B.actL ht (cochainCast (Q.hom w w) et (Q.idElem w)) b = b)
              (fun _ => B.actL_id z w (-n + k) b) (-k + k) he.symm _))
          right_inv := fun α => DualElem.ext' (fun y p q hpq g b => by
            have he : -k + k = 0 := neg_add_cancel k
            have hact : (shiftMod (yonedaMod Q w) k).act (show -k + (p + k) = p by omega)
                (cochainCast (Q.hom w w) he.symm (Q.idElem w)) g = g := by
              show Q.comp _ (cochainCast (Q.hom w w) he.symm (Q.idElem w)) g = g
              exact (@Eq.rec ℤ 0 (fun t et => ∀ ht : t + (p + k) = p + k,
                Q.comp ht (cochainCast (Q.hom w w) et (Q.idElem w)) g = g)
                (fun _ => Q.id_comp (p + k) g) (-k + k) he.symm _)
            exact (α.bal (show -k + (p + k) = p by omega)
              (show (p + k) + q = -n + k by omega) hpq (by omega)
              (cochainCast (Q.hom w w) he.symm (Q.idElem w)) g b).symm.trans
              (congrArg (fun u => α.fn y p q hpq u b) hact)) })
      (fun n φ => DualElem.ext' (fun y p q hpq g b => by
        let φ' : (B.val z w).obj (-n + k) →ₗ[R] InjCogen.{u} R := φ
        let g' : (Q.hom y w).obj (p + k) := g
        let hbg : (p + k) + q = -(n + 1) + k := by omega
        let eB : -(n + 1) + k + 1 = -(n + 1) + 1 + k := add_right_comm (-(n + 1)) k 1
        let dφ : (B.val z w).obj (-(n + 1) + k) →ₗ[R] InjCogen.{u} R := E.diff n φ
        let eA : -(n + 1) + 1 = -n := by omega
        let eC : -(n + 1) + 1 + k = -n + k := congrArg (· + k) eA
        have hsc : ∀ (a₁ a₂ : ℤ) (ea : a₁ = a₂) (v : (B.val z w).obj (a₁ + k)),
            cochainCast (shiftCochain (B.val z w) k) ea v =
              cochainCast (B.val z w) (congrArg (· + k) ea) v := by
          intro a₁ a₂ ea; cases ea; intro _; rfl
        let db := (B.val z w).diff (-(n + 1) + k) (B.actL hbg g' b)
        have hLHS : dφ (B.actL hbg g' b) =
            koszulSign k • φ' (cochainCast (B.val z w) (eB.trans eC) db) :=
          (congrArg φ' (hsc (-(n + 1) + 1) (-n) eA
            (koszulSign k • cochainCast (B.val z w) eB db))).trans
            ((congrArg φ' (map_zsmul (cochainCast (B.val z w) eC) (koszulSign k) _)).trans
              ((map_zsmul φ' (koszulSign k) _).trans
                (congrArg (fun v => koszulSign k • φ' v)
                  (cochainCast_trans (B.val z w) eB eC db))))
        refine hLHS.trans ?_
        show koszulSign k • φ' (cochainCast (B.val z w) (by omega)
            ((B.val z w).diff (-(n + 1) + k) (B.actL hbg g' b))) =
          φ' (B.actL (show (p + 1 + k) + q = -n + k by omega)
            (koszulSign k • cochainCast (Q.hom y w) (add_right_comm p k 1)
              ((Q.hom y w).diff (p + k) g')) b) +
            koszulSign p • φ' (B.actL (show (p + k) + (q + 1) = -n + k by omega)
              g' ((B.val z y).diff q b))
        have hbz : B.actL (show (p + 1 + k) + q = -n + k by omega)
            (koszulSign k • cochainCast (Q.hom y w) (add_right_comm p k 1)
              ((Q.hom y w).diff (p + k) g')) b =
            koszulSign k • B.actL (show (p + 1 + k) + q = -n + k by omega)
              (cochainCast (Q.hom y w) (add_right_comm p k 1)
                ((Q.hom y w).diff (p + k) g')) b :=
          DFunLike.congr_fun (map_zsmul (B.actL (show (p + 1 + k) + q = -n + k by omega))
            (koszulSign k) (cochainCast (Q.hom y w) (add_right_comm p k 1)
              ((Q.hom y w).diff (p + k) g'))) b
        rw [B.diff_actL hbg g' b, map_add, map_add, smul_add, hbz,
          map_zsmul (cochainCast (B.val z w) _), map_zsmul φ', map_zsmul φ']
        congr 1
        · refine congrArg (fun v => koszulSign k • φ' v) ?_
          have e1 : -(n + 1) + k + 1 = -n + k := by omega
          have e2 : p + k + 1 = p + 1 + k := add_right_comm p k 1
          exact @Eq.rec ℤ (p + k + 1) (fun t et => ∀ (u : ℤ) (eu : -(n + 1) + k + 1 = u)
            (h1 : p + k + 1 + q = -(n + 1) + k + 1) (h2 : t + q = u),
            cochainCast (B.val z w) eu (B.actL h1 ((Q.hom y w).diff (p + k) g') b) =
              B.actL h2 (cochainCast (Q.hom y w) et ((Q.hom y w).diff (p + k) g')) b)
            (fun u eu => by cases eu; intro _ _; rfl) (p + 1 + k) e2 (-n + k) e1 _ _
        · rw [← mul_smul, koszulSign_add, mul_comm (koszulSign p) (koszulSign k), ← mul_assoc,
            koszulSign_sq, one_mul]
          refine congrArg (fun v => koszulSign p • φ' v) ?_
          have e1 : -(n + 1) + k + 1 = -n + k := by omega
          exact @Eq.rec ℤ (-(n + 1) + k + 1) (fun u eu =>
            ∀ (h1 : p + k + (q + 1) = -(n + 1) + k + 1) (h2 : p + k + (q + 1) = u),
            cochainCast (B.val z w) eu (B.actL h1 g' ((B.val z y).diff q b)) =
              B.actL h2 g' ((B.val z y).diff q b))
            (fun _ _ => rfl) (-n + k) e1 _ _))
  exact isAcyclic_of_iso e (injDual_isAcyclic (shift_isAcyclic hB k))

private noncomputable def sigmaModIncl {R : Type u} [CommRing R] {T : DGCat.{u} R} {J : Type u}
    (F : J → RightDGMod T) (j : J) : F j ⟶ sigmaMod F where
  app x :=
    let _ : DecidableEq J := Classical.decEq J
    { app := fun n => DirectSum.lof R J (fun i => ((F i).val x).obj n) j
      comm := fun n a => (DirectSum.toModule_lof R (M := fun i => ((F i).val x).obj n)
        (N := DirectSum J (fun i => ((F i).val x).obj (n + 1)))
        (φ := fun i => (DirectSum.lof R J (fun k => ((F k).val x).obj (n + 1)) i).comp
          (((F i).val x).diff n)) j a).symm }
  comm_act {x y p _ pq} h a f :=
    let _ : DecidableEq J := Classical.decEq J
    (DirectSum.toModule_lof R (M := fun i => ((F i).val y).obj p)
      (φ := fun i => (DirectSum.lof R J (fun k => ((F k).val x).obj pq) i).comp
        (((F i).act h).flip f)) j a).symm

private noncomputable def sigmaModDesc {R : Type u} [CommRing R] {T : DGCat.{u} R}
    {J : Type u} {F : J → RightDGMod T} {M : RightDGMod T}
    (φ : ∀ j : J, F j ⟶ M) : sigmaMod F ⟶ M :=
  let _ : DecidableEq J := Classical.decEq J
  { app := fun x =>
      { app := fun n => DirectSum.toModule R J ((M.val x).obj n) (fun j => ((φ j).app x).app n)
        comm := fun n m => DFunLike.congr_fun
          (f := (DirectSum.toModule R J ((M.val x).obj (n + 1))
            (fun i => ((φ i).app x).app (n + 1))).comp (((sigmaMod F).val x).diff n))
          (g := ((M.val x).diff n).comp
            (DirectSum.toModule R J ((M.val x).obj n) (fun i => ((φ i).app x).app n)))
          (DirectSum.linearMap_ext R (fun j =>
          LinearMap.ext (fun a => by
            have e1 : DirectSum.toModule R J ((M.val x).obj (n + 1))
                (fun i => ((φ i).app x).app (n + 1))
                (((sigmaMod F).val x).diff n
                  (DirectSum.lof R J (fun i => ((F i).val x).obj n) j a)) =
                ((φ j).app x).app (n + 1) (((F j).val x).diff n a) := by
              have hd : ((sigmaMod F).val x).diff n
                  (DirectSum.lof R J (fun i => ((F i).val x).obj n) j a) =
                  DirectSum.lof R J (fun i => ((F i).val x).obj (n + 1)) j
                    (((F j).val x).diff n a) :=
                DirectSum.toModule_lof R (M := fun i => ((F i).val x).obj n)
                  (N := DirectSum J (fun i => ((F i).val x).obj (n + 1))) (φ := _) j a
              exact (congrArg _ hd).trans
                (DirectSum.toModule_lof R (M := fun i => ((F i).val x).obj (n + 1))
                  (N := (M.val x).obj (n + 1)) (φ := fun i => ((φ i).app x).app (n + 1)) j _)
            have e2 : (M.val x).diff n
                (DirectSum.toModule R J ((M.val x).obj n) (fun i => ((φ i).app x).app n)
                  (DirectSum.lof R J (fun i => ((F i).val x).obj n) j a)) =
                (M.val x).diff n (((φ j).app x).app n a) :=
              congrArg ((M.val x).diff n)
                (DirectSum.toModule_lof R (M := fun i => ((F i).val x).obj n)
                  (N := (M.val x).obj n) (φ := fun i => ((φ i).app x).app n) j a)
            exact e1.trans ((((φ j).app x).comm n a).trans e2.symm)))) m }
    comm_act := fun {x y p q pq} h m f => by
      let L1 : DirectSum J (fun i => ((F i).val y).obj p) →ₗ[R] (M.val x).obj pq :=
        (DirectSum.toModule R J ((M.val x).obj pq) (fun i => ((φ i).app x).app pq)).comp
          (((sigmaMod F).act h).flip f)
      let L2 : DirectSum J (fun i => ((F i).val y).obj p) →ₗ[R] (M.val x).obj pq :=
        ((M.act h).flip f).comp
          (DirectSum.toModule R J ((M.val y).obj p) (fun i => ((φ i).app y).app p))
      have heq : L1 = L2 := DirectSum.linearMap_ext R (fun j => LinearMap.ext (fun a => by
        have ha : (sigmaMod F).act h (DirectSum.lof R J (fun i => ((F i).val y).obj p) j a) f =
            DirectSum.lof R J (fun i => ((F i).val x).obj pq) j ((F j).act h a f) :=
          ((sigmaModIncl F j).comm_act h a f).symm
        have e1 : L1 (DirectSum.lof R J (fun i => ((F i).val y).obj p) j a) =
            ((φ j).app x).app pq ((F j).act h a f) :=
          (congrArg (DirectSum.toModule R J ((M.val x).obj pq) _) ha).trans
            (DirectSum.toModule_lof R (M := fun i => ((F i).val x).obj pq)
              (N := (M.val x).obj pq) (φ := fun i => ((φ i).app x).app pq) j _)
        have e2 : L2 (DirectSum.lof R J (fun i => ((F i).val y).obj p) j a) =
            M.act h (((φ j).app y).app p a) f :=
          congrArg (fun k => M.act h k f)
            (DirectSum.toModule_lof R (M := fun i => ((F i).val y).obj p)
              (N := (M.val y).obj p) (φ := fun i => ((φ i).app y).app p) j a)
        exact e1.trans (((φ j).comm_act h a f).trans e2.symm)))
      exact DFunLike.congr_fun heq m }

private theorem duality_sigma_isAcyclic {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    {J : Type u} (F : J → RightDGMod Q) (z : Q.Obj) (B : DGBimodule Q)
    (hF : ∀ j : J, IsAcyclic (dualityCochain (F j) z B)) :
    IsAcyclic (dualityCochain (sigmaMod F) z B) := by
  let _ : DecidableEq J := Classical.decEq J
  let P : CochainMod.{u} R :=
    { obj := fun n => ∀ j : J, DualElem (F j) z B n
      diff := fun n =>
        { toFun := fun α j => (dualityCochain (F j) z B).diff n (α j)
          map_add' := fun _ _ => funext (fun j => map_add _ _ _)
          map_smul' := fun r _ => funext (fun j => map_smul _ r _) }
      diff_diff := fun n α => funext (fun j => (dualityCochain (F j) z B).diff_diff n (α j)) }
  have e : P ≅ dualityCochain (sigmaMod F) z B :=
    mkCochainIso
      (fun n =>
        { toFun := fun α =>
            { fn := fun y p q hpq =>
                DirectSum.toModule R J _ (fun j => (α j).fn y p q hpq)
              bal := fun {y y' p r q pr rq} hpr hrq h₁ h₂ m g b => by
                let L1 : DirectSum J (fun i => ((F i).val y').obj p) →ₗ[R] InjCogen.{u} R :=
                  ((DirectSum.toModule R J _ (fun j => (α j).fn y pr q h₁)).flip b).comp
                    (((sigmaMod F).act hpr).flip g)
                let L2 : DirectSum J (fun i => ((F i).val y').obj p) →ₗ[R] InjCogen.{u} R :=
                  (DirectSum.toModule R J _ (fun j => (α j).fn y' p rq h₂)).flip (B.actL hrq g b)
                have heq : L1 = L2 := DirectSum.linearMap_ext R (fun j => LinearMap.ext (fun a => by
                  have h1 : (sigmaMod F).act hpr
                      (DirectSum.lof R J (fun i => ((F i).val y').obj p) j a) g =
                      DirectSum.lof R J (fun i => ((F i).val y).obj pr) j ((F j).act hpr a g) :=
                    DirectSum.toModule_lof R (M := fun i => ((F i).val y').obj p)
                      (φ := fun i => (DirectSum.lof R J (fun k => ((F k).val y).obj pr) i).comp
                        (((F i).act hpr).flip g)) j a
                  let α' : ∀ i, DualElem (F i) z B n := α
                  let tL := DirectSum.toModule R J _ (fun i => (α' i).fn y pr q h₁)
                  exact (congrArg (fun v => tL v b) h1).trans
                    ((DFunLike.congr_fun (DirectSum.toModule_lof R
                        (M := fun i => ((F i).val y).obj pr)
                        (φ := fun i => (α' i).fn y pr q h₁) j ((F j).act hpr a g)) b).trans
                      (((α' j).bal hpr hrq h₁ h₂ a g b).trans
                        (DFunLike.congr_fun (DirectSum.toModule_lof R
                          (M := fun i => ((F i).val y').obj p)
                          (φ := fun i => (α' i).fn y' p rq h₂) j a) (B.actL hrq g b)).symm))))
                exact congrArg (fun K => K m) heq }
          map_add' := fun α₁ α₂ => DualElem.ext' (fun y p q hpq m b => by
            have heq : DirectSum.toModule R J _ (fun j => (α₁ j + α₂ j).fn y p q hpq) =
                DirectSum.toModule R J _ (fun j => (α₁ j).fn y p q hpq) +
                  DirectSum.toModule R J _ (fun j => (α₂ j).fn y p q hpq) :=
              DirectSum.linearMap_ext R (fun j => LinearMap.ext (fun a => by
                simp only [LinearMap.comp_apply, LinearMap.add_apply, DirectSum.toModule_lof]; rfl))
            exact congrArg (fun K => K m b) heq)
          map_smul' := fun r α => DualElem.ext' (fun y p q hpq m b => by
            have heq : DirectSum.toModule R J _ (fun j => (r • α j).fn y p q hpq) =
                r • DirectSum.toModule R J _ (fun j => (α j).fn y p q hpq) :=
              DirectSum.linearMap_ext R (fun j => LinearMap.ext (fun a => by
                simp only [LinearMap.comp_apply, LinearMap.smul_apply,
                    DirectSum.toModule_lof]; rfl))
            exact congrArg (fun K => K m b) heq)
          invFun := fun β j => (dualityModMap z B (sigmaModIncl F j)).app n β
          left_inv := fun α => funext (fun j => DualElem.ext' (fun y p q hpq a b =>
            DFunLike.congr_fun
              (DirectSum.toModule_lof R (M := fun i => ((F i).val y).obj p)
                (φ := fun i => (α i).fn y p q hpq) j a) b))
          right_inv := fun β => DualElem.ext' (fun y p q hpq m b => by
            let M0 : J → Type u := fun i => ((F i).val y).obj p
            have heq : DirectSum.toModule R J _
                (fun j => (β.fn y p q hpq).comp (DirectSum.lof R J M0 j)) = β.fn y p q hpq :=
              DirectSum.linearMap_ext R (fun j => LinearMap.ext (fun a =>
                DirectSum.toModule_lof R (M := M0)
                  (φ := fun i => (β.fn y p q hpq).comp (DirectSum.lof R J M0 i)) j a))
            exact DFunLike.congr_fun (DFunLike.congr_fun heq m) b) })
      (fun n α => DualElem.ext' (fun y p q hpq m b => by
        let M0 : J → Type u := fun i => ((F i).val y).obj p
        let M1 : J → Type u := fun i => ((F i).val y).obj (p + 1)
        let d0 : DirectSum J M0 →ₗ[R] DirectSum J M1 := ((sigmaMod F).val y).diff p
        let L1 : DirectSum J M0 →ₗ[R] InjCogen.{u} R :=
          (DirectSum.toModule R J _ (fun j =>
            ((dualityCochain (F j) z B).diff n (α j)).fn y p q hpq)).flip b
        let L2 : DirectSum J M0 →ₗ[R] InjCogen.{u} R :=
          ((DirectSum.toModule R J _ (fun j => (α j).fn y (p + 1) q (by omega))).flip b).comp d0 +
          koszulSign p • (DirectSum.toModule R J _
            (fun j => (α j).fn y p (q + 1) (by omega))).flip ((B.val z y).diff q b)
        have heq : L1 = L2 := DirectSum.linearMap_ext R (fun j => LinearMap.ext (fun a => by
          have hd : d0 (DirectSum.lof R J M0 j a) =
              DirectSum.lof R J M1 j (((F j).val y).diff p a) :=
            DirectSum.toModule_lof R (M := M0) (N := DirectSum J M1)
              (φ := fun i => (DirectSum.lof R J M1 i).comp (((F i).val y).diff p)) j a
          have h1 : L1 (DirectSum.lof R J M0 j a) =
              ((dualityCochain (F j) z B).diff n (α j)).fn y p q hpq a b :=
            DFunLike.congr_fun
              (DirectSum.toModule_lof R (M := M0)
                (φ := fun i => ((dualityCochain (F i) z B).diff n (α i)).fn y p q hpq) j a) b
          let α' : ∀ i, DualElem (F i) z B n := α
          have h2 : L2 (DirectSum.lof R J M0 j a) =
              (α' j).fn y (p + 1) q (by omega) (((F j).val y).diff p a) b +
              koszulSign p • (α' j).fn y p (q + 1) (by omega) a ((B.val z y).diff q b) :=
            congrArg₂ (· + ·)
              ((congrArg (fun v =>
                (DirectSum.toModule R J _ (fun i => (α' i).fn y (p + 1) q (by omega))) v b)
                  hd).trans
                (DFunLike.congr_fun (DirectSum.toModule_lof R (M := M1)
                  (φ := fun i => (α' i).fn y (p + 1) q (by omega)) j (((F j).val y).diff p a)) b))
              (congrArg (koszulSign p • ·)
                (DFunLike.congr_fun (DirectSum.toModule_lof R (M := M0)
                  (φ := fun i => (α' i).fn y p (q + 1) (by omega)) j a) ((B.val z y).diff q b)))
          exact h1.trans h2.symm))
        exact congrArg (fun K => K m) heq))
  exact isAcyclic_of_iso e (prod_isAcyclic (fun j => dualityCochain (F j) z B) hF)

private theorem duality_coneMod_surj {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    {M₁ M₂ : RightDGMod Q} (u : M₁ ⟶ M₂) (z : Q.Obj) (B : DGBimodule Q) (n : ℤ) :
    Function.Surjective ((dualityModMap z B (coneModInl u)).app n) := fun β =>
  let β' : DualElem M₂ z B n := β
  ⟨{ fn := fun y p q hpq => (β'.fn y p q hpq).comp (LinearMap.fst R _ _)
     bal := fun hpr hrq h₁ h₂ m g b => β'.bal hpr hrq h₁ h₂ m.1 g b },
   DualElem.ext' (fun _ _ _ _ _ _ => rfl)⟩

private theorem duality_coneMod_isAcyclic {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    {M₁ M₂ : RightDGMod Q} (u : M₁ ⟶ M₂) (z : Q.Obj) (B : DGBimodule Q)
    (h₁ : IsAcyclic (dualityCochain M₁ z B)) (h₂ : IsAcyclic (dualityCochain M₂ z B)) :
    IsAcyclic (dualityCochain (coneMod u) z B) := by
  let K : CochainMod.{u} R := shiftCochain (dualityCochain M₁ z B) (-1)
  let inlK : CochainHom K (dualityCochain (coneMod u) z B) :=
    { app := fun n =>
        { toFun := fun α =>
            { fn := fun y p q hpq =>
                (α.fn y (p + 1) q (by omega)).comp (LinearMap.snd R _ _)
              bal := fun hpr hrq h₁ h₂ m g b => α.bal _ hrq _ _ m.2 g b }
          map_add' := fun _ _ => DualElem.ext' (fun _ _ _ _ _ _ => rfl)
          map_smul' := fun _ _ => DualElem.ext' (fun _ _ _ _ _ _ => rfl) }
      comm := fun n α => DualElem.ext' (fun y p q hpq m b => by
        let α' : DualElem M₁ z B (n + -1) := α
        let m₂ : (M₁.val y).obj (p + 1) := m.2
        have hc : ∀ (t₁ t₂ : ℤ) (et : t₁ = t₂) (γ : DualElem M₁ z B t₁)
            (h1 : p + 1 + q = -t₁) (h2 : p + 1 + q = -t₂),
            (cochainCast (dualityCochain M₁ z B) et γ).fn y (p + 1) q h2 m₂ b =
              γ.fn y (p + 1) q h1 m₂ b := by
          intro t₁ t₂ et; cases et; intro _ _ _; rfl
        let dα : DualElem M₁ z B (n + -1 + 1) := (dualityCochain M₁ z B).diff (n + -1) α
        let cdα : DualElem M₁ z B (n + 1 + -1) :=
          cochainCast (dualityCochain M₁ z B) (add_right_comm n (-1) 1) dα
        have hcc : cdα.fn y (p + 1) q (by omega) m₂ b = dα.fn y (p + 1) q (by omega) m₂ b :=
          hc (n + -1 + 1) (n + 1 + -1) (add_right_comm n (-1) 1) dα (by omega) (by omega)
        show koszulSign (-1) • cdα.fn y (p + 1) q (by omega) m₂ b =
          α'.fn y (p + 1 + 1) q _ (-(M₁.val y).diff (p + 1) m₂) b +
            koszulSign p • α'.fn y (p + 1) (q + 1) _ m₂ ((B.val z y).diff q b)
        rw [hcc, koszulSign_neg,
          show koszulSign 1 = -1 from if_neg Int.not_even_one, neg_one_smul]
        change -(α'.fn y (p + 1 + 1) q _ ((M₁.val y).diff (p + 1) m₂) b +
          koszulSign (p + 1) • α'.fn y (p + 1) (q + 1) _ m₂ ((B.val z y).diff q b)) = _
        rw [neg_add, map_neg, LinearMap.neg_apply, koszulSign_succ, neg_smul, neg_neg]) }
  refine ses_isAcyclic inlK (dualityModMap z B (coneModInl u))
    (fun n α₁ α₂ h => DualElem.ext' (fun y p q hpq x b => by
      have he : p - 1 + 1 = p := sub_add_cancel p 1
      have h0 := congrArg (fun γ : DualElem (coneMod u) z B n =>
        γ.fn y (p - 1) q (by omega) (0, cochainCast (M₁.val y) he.symm x) b) h
      exact (@Eq.rec ℤ p (fun t et => ∀ ht : t + q = -(n + -1),
        α₁.fn y t q ht (cochainCast (M₁.val y) et x) b =
          α₂.fn y t q ht (cochainCast (M₁.val y) et x) b →
        α₁.fn y p q hpq x b = α₂.fn y p q hpq x b)
        (fun _ h' => h') (p - 1 + 1) he.symm (by omega) h0)))
    (duality_coneMod_surj u z B)
    (fun n γ => ⟨fun h0 =>
      ⟨{ fn := fun y p q hpq =>
           let he : p - 1 + 1 = p := sub_add_cancel p 1
           (γ.fn y (p - 1) q (by omega)).comp
             ((LinearMap.inr R _ _).comp (cochainCast (M₁.val y) he.symm))
         bal := fun {y y' p r q pr rq} hpr hrq h₁ h₂ x g b => by
           have he1 : p - 1 + 1 = p := sub_add_cancel p 1
           have he2 : pr - 1 + 1 = pr := sub_add_cancel pr 1
           have hact : (coneMod u).act (show (p - 1) + r = pr - 1 by omega)
               (0, cochainCast (M₁.val y') he1.symm x) g =
               (0, cochainCast (M₁.val y) he2.symm (M₁.act hpr x g)) := by
             refine Prod.ext (LinearMap.map_zero₂ _ g) ?_
             show M₁.act _ (cochainCast (M₁.val y') he1.symm x) g = _
             exact (@Eq.rec ℤ p (fun t et => ∀ (s : ℤ) (es : pr = s) (ht : t + r = s),
               M₁.act ht (cochainCast (M₁.val y') et x) g =
                 cochainCast (M₁.val y) es (M₁.act hpr x g))
               (fun s es => by cases es; intro _; rfl) _ he1.symm _ he2.symm _)
           let γ' : DualElem (coneMod u) z B n := γ
           exact (congrArg (fun t => γ'.fn y (pr - 1) q (by omega) t b) hact.symm).trans
             (γ'.bal _ hrq _ _ _ g b) },
       DualElem.ext' (fun y p q hpq m b => by
         let γ' : DualElem (coneMod u) z B n := γ
         have hfst : γ'.fn y p q hpq (m.1, 0) b = 0 := by
           have h0' := congrArg (fun δ : DualElem M₂ z B n => δ.fn y p q hpq m.1 b) h0
           exact (rfl : γ'.fn y p q hpq (m.1, 0) b =
             (((dualityModMap z B (coneModInl u)).app n γ).fn y p q hpq m.1 b)).trans h0'
         have hsplit : m = (m.1, 0) + (0, m.2) := Prod.ext (add_zero _).symm (zero_add _).symm
         have hrhs : γ'.fn y p q hpq m b = γ'.fn y p q hpq (0, m.2) b :=
           (congrArg (fun t => γ'.fn y p q hpq t b) hsplit).trans
             ((DFunLike.congr_fun ((γ'.fn y p q hpq).map_add _ _) b).trans
               ((congrArg (· + _) hfst).trans (zero_add _)))
         have he : p + 1 - 1 = p := add_sub_cancel_right p 1
         exact (@Eq.rec ℤ p (fun t _ => ∀ (et : p + 1 = t + 1) (ht : t + q = -n),
           γ'.fn y t q ht (0, cochainCast (M₁.val y) et m.2) b = γ'.fn y p q hpq (0, m.2) b)
           (fun _ _ => rfl) (p + 1 - 1) he.symm _ _).trans hrhs.symm)⟩,
     fun ⟨α, hα⟩ => DualElem.ext' (fun y p q hpq x b => by
       have h1 : (((dualityModMap z B (coneModInl u)).app n γ).fn y p q hpq x b) =
           γ.fn y p q hpq (x, 0) b := rfl
       have hx := congrArg (fun δ : DualElem (coneMod u) z B n => δ.fn y p q hpq (x, 0) b) hα
       have h0 : ((inlK.app n) α).fn y p q hpq (x, 0) b = 0 := by
         let α' : DualElem M₁ z B (n + -1) := α
         show α'.fn y (p + 1) q (by omega) 0 b = 0
         rw [map_zero]; rfl
       exact h1.trans (hx.symm.trans h0))⟩)
    (shift_isAcyclic h₁ (-1)) h₂

private def yonedaShiftHom {R : Type u} [CommRing R] {T : DGCat.{u} R}
    {M : RightDGMod T} (w : T.Obj) (k : ℤ) (z : (M.val w).obj k)
    (hz : (M.val w).diff k z = 0) :
    shiftMod (yonedaMod T w) (-k) ⟶ M where
  app x :=
    { app := fun n => M.act (show k + (n + -k) = n by omega) z
      comm := fun n (g : (T.hom x w).obj (n + -k)) => by
        have hd := M.diff_act (show k + (n + -k) = n by omega) z g
        rw [hz, LinearMap.map_zero₂, zero_add] at hd
        refine Eq.trans ?_ hd.symm
        change M.act _ z (koszulSign (-k) • cochainCast (T.hom x w) (add_right_comm n (-k) 1)
          ((T.hom x w).diff (n + -k) g)) = _
        rw [map_zsmul, koszulSign_neg]
        congr 1
        have he : n + -k + 1 = n + 1 + -k := add_right_comm n (-k) 1
        exact (@Eq.rec ℤ (n + -k + 1) (fun t et => ∀ (h1 : k + t = n + 1)
          (h2 : k + (n + -k + 1) = n + 1),
          M.act h1 z (cochainCast (T.hom x w) et ((T.hom x w).diff (n + -k) g)) =
            M.act h2 z ((T.hom x w).diff (n + -k) g))
          (fun _ _ => rfl) (n + 1 + -k) he _ _) }
  comm_act {x y p q pq} h g f :=
    (M.act_comp (show k + (p + -k) = p by omega)
      ((add_right_comm p (-k) q).trans (congrArg (· + -k) h)) h
      (show k + (pq + -k) = pq by omega) z g f).symm

private theorem yonedaShiftHom_id {R : Type u} [CommRing R] {T : DGCat.{u} R}
    {M : RightDGMod T} (w : T.Obj) (k : ℤ) (z : (M.val w).obj k)
    (hz : (M.val w).diff k z = 0) :
    ((yonedaShiftHom w k z hz).app w).app k
      (cochainCast (T.hom w w) (add_neg_cancel k).symm (T.idElem w)) = z := by
  show M.act _ z (cochainCast (T.hom w w) (add_neg_cancel k).symm (T.idElem w)) = z
  have he : k + -k = 0 := add_neg_cancel k
  exact (@Eq.rec ℤ 0 (fun t et => ∀ ht : k + t = k,
    M.act ht z (cochainCast (T.hom w w) et (T.idElem w)) = z)
    (fun _ => M.act_id w k z) (k + -k) he.symm _)

private structure CellPair {R : Type u} [CommRing R] {Q : DGCat.{u} R} (M : RightDGMod Q) where
  mod : RightDGMod Q
  aug : mod ⟶ M
  acyc : ∀ (z : Q.Obj) (B : DGBimodule Q), (∀ a b, IsAcyclic (B.val a b)) →
    IsAcyclic (dualityCochain mod z B)

private noncomputable def cellInit {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (M : RightDGMod Q) : CellPair M :=
  let J : Type u := { t : Σ (w : Q.Obj) (k : ℤ), (M.val w).obj k //
    (M.val t.1).diff t.2.1 t.2.2 = 0 }
  let F : J → RightDGMod Q := fun j => shiftMod (yonedaMod Q j.1.1) (-j.1.2.1)
  { mod := sigmaMod F
    aug := sigmaModDesc (fun j => yonedaShiftHom j.1.1 j.1.2.1 j.1.2.2 j.2)
    acyc := fun z B hB => duality_sigma_isAcyclic F z B
      (fun j => duality_yonedaShift_isAcyclic j.1.1 z (-j.1.2.1) (hB z j.1.1)) }

private def cellKillIdx {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    {M : RightDGMod Q} (P : CellPair M) : Type u :=
  { t : Σ (w : Q.Obj) (k : ℤ), (P.mod.val w).obj (k + 1) //
    (P.mod.val t.1).diff (t.2.1 + 1) t.2.2 = 0 ∧
    ∃ v : (M.val t.1).obj t.2.1, (M.val t.1).diff t.2.1 v =
      ((P.aug.app t.1).app (t.2.1 + 1)) t.2.2 }

private def cellKillFam {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    {M : RightDGMod Q} (P : CellPair M) (j : cellKillIdx P) : RightDGMod Q :=
  shiftMod (yonedaMod Q j.1.1) (-(j.1.2.1 + 1))

private noncomputable def cellKillMap {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    {M : RightDGMod Q} (P : CellPair M) : sigmaMod (cellKillFam P) ⟶ P.mod :=
  sigmaModDesc (fun j => yonedaShiftHom j.1.1 (j.1.2.1 + 1) (-j.1.2.2)
    (by rw [map_neg, j.2.1, neg_zero]))

private noncomputable def cellLiftJ {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    {M : RightDGMod Q} (P : CellPair M) (x : Q.Obj) (n : ℤ) :
    ((sigmaMod (cellKillFam P)).val x).obj (n + 1) →ₗ[R] (M.val x).obj n :=
  let _ : DecidableEq (cellKillIdx P) := Classical.decEq (cellKillIdx P)
  DirectSum.toModule R (cellKillIdx P) _ (fun j =>
    M.act (show j.1.2.1 + (n + 1 + -(j.1.2.1 + 1)) = n by omega) (Classical.choose j.2.2))

private noncomputable def cellNextAug {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    {M : RightDGMod Q} (P : CellPair M) : coneMod (cellKillMap P) ⟶ M :=
  let J := cellKillIdx P
  let _ : DecidableEq J := Classical.decEq J
  let Fk := cellKillFam P
  let kill := cellKillMap P
  let liftJ := cellLiftJ P
  { app := fun x =>
      { app := fun n =>
          ((P.aug.app x).app n).comp (LinearMap.fst R _ _) -
            (liftJ x n).comp (LinearMap.snd R _ _)
        comm := fun n mc => by
              let mc₁ : (P.mod.val x).obj n := mc.1
              let mc₂ : ((sigmaMod Fk).val x).obj (n + 1) := mc.2
              show ((P.aug.app x).app (n + 1)) ((P.mod.val x).diff n mc₁ +
                  (kill.app x).app (n + 1) mc₂) -
                liftJ x (n + 1) (-((sigmaMod Fk).val x).diff (n + 1) mc₂) =
                (M.val x).diff n (((P.aug.app x).app n) mc₁ - liftJ x n mc₂)
              have hln : liftJ x (n + 1) (-((sigmaMod Fk).val x).diff (n + 1) mc₂) =
                  -liftJ x (n + 1) (((sigmaMod Fk).val x).diff (n + 1) mc₂) := map_neg _ _
              rw [map_add, (P.aug.app x).comm n mc₁, hln,
                sub_neg_eq_add, map_sub, add_assoc, sub_eq_add_neg ((M.val x).diff n _)]
              congr 1
              let L1 : DirectSum J (fun j => ((Fk j).val x).obj (n + 1)) →ₗ[R]
                  (M.val x).obj (n + 1) :=
                ((P.aug.app x).app (n + 1)).comp ((kill.app x).app (n + 1)) +
                  (liftJ x (n + 1)).comp (((sigmaMod Fk).val x).diff (n + 1))
              let L2 : DirectSum J (fun j => ((Fk j).val x).obj (n + 1)) →ₗ[R]
                  (M.val x).obj (n + 1) :=
                -((M.val x).diff n).comp (liftJ x n)
              have heq : L1 = L2 := DirectSum.linearMap_ext R (fun j => LinearMap.ext (fun g => by
                let w₀ : Q.Obj := j.1.1
                let k : ℤ := j.1.2.1
                let z₀ : (P.mod.val w₀).obj (k + 1) := j.1.2.2
                let g' : (Q.hom x w₀).obj (n + 1 + -(k + 1)) := g
                let v : (M.val w₀).obj k := Classical.choose j.2.2
                have hv : (M.val w₀).diff k v = ((P.aug.app w₀).app (k + 1)) z₀ :=
                  Classical.choose_spec j.2.2
                let gj := DirectSum.lof R J (fun i => ((Fk i).val x).obj (n + 1)) j g
                have hkill : (kill.app x).app (n + 1) gj =
                    P.mod.act (show (k + 1) + (n + 1 + -(k + 1)) = n + 1 by omega) (-z₀) g' :=
                  DirectSum.toModule_lof R (M := fun i => ((Fk i).val x).obj (n + 1))
                    (N := (P.mod.val x).obj (n + 1)) (φ := _) j g
                have hds : ((sigmaMod Fk).val x).diff (n + 1) gj =
                    DirectSum.lof R J (fun i => ((Fk i).val x).obj (n + 1 + 1)) j
                      (((Fk j).val x).diff (n + 1) g) :=
                  DirectSum.toModule_lof R (M := fun i => ((Fk i).val x).obj (n + 1))
                    (N := DirectSum J (fun i => ((Fk i).val x).obj (n + 1 + 1))) (φ := _) j g
                have hl1 : liftJ x n gj =
                    M.act (show k + (n + 1 + -(k + 1)) = n by omega) v g' :=
                  DirectSum.toModule_lof R (M := fun i => ((Fk i).val x).obj (n + 1))
                    (N := (M.val x).obj n) (φ := _) j g
                let dg : (Q.hom x w₀).obj (n + 1 + 1 + -(k + 1)) :=
                  koszulSign (-(k + 1)) •
                    cochainCast (Q.hom x w₀) (add_right_comm (n + 1) (-(k + 1)) 1)
                      ((Q.hom x w₀).diff (n + 1 + -(k + 1)) g')
                have hl2 : liftJ x (n + 1)
                    (DirectSum.lof R J (fun i => ((Fk i).val x).obj (n + 1 + 1)) j
                      (((Fk j).val x).diff (n + 1) g)) =
                    M.act (show k + (n + 1 + 1 + -(k + 1)) = n + 1 by omega) v dg :=
                  DirectSum.toModule_lof R (M := fun i => ((Fk i).val x).obj (n + 1 + 1))
                    (N := (M.val x).obj (n + 1)) (φ := _) j _
                let tm₁ : (M.val x).obj (n + 1) :=
                  M.act (show k + 1 + (n + 1 + -(k + 1)) = n + 1 by omega)
                    ((M.val w₀).diff k v) g'
                let tm₂ : (M.val x).obj (n + 1) :=
                  koszulSign k • M.act (show k + (n + 1 + -(k + 1) + 1) = n + 1 by omega) v
                    ((Q.hom x w₀).diff (n + 1 + -(k + 1)) g')
                have hk' : ((P.aug.app x).app (n + 1)) ((kill.app x).app (n + 1) gj) = -tm₁ := by
                  have hpa := P.aug.comm_act
                    (show (k + 1) + (n + 1 + -(k + 1)) = n + 1 by omega) z₀ g'
                  rw [hkill, LinearMap.map_neg₂, map_neg, hpa, ← hv]
                have hdg : M.act (show k + (n + 1 + 1 + -(k + 1)) = n + 1 by omega) v dg =
                    -tm₂ := by
                  show M.act (show k + (n + 1 + 1 + -(k + 1)) = n + 1 by omega) v
                    (koszulSign (-(k + 1)) •
                      cochainCast (Q.hom x w₀) (add_right_comm (n + 1) (-(k + 1)) 1)
                        ((Q.hom x w₀).diff (n + 1 + -(k + 1)) g')) = -tm₂
                  rw [map_zsmul, koszulSign_neg, koszulSign_succ, neg_smul]
                  refine congrArg (fun t => -(koszulSign k • t)) ?_
                  have he : n + 1 + -(k + 1) + 1 = n + 1 + 1 + -(k + 1) :=
                    add_right_comm (n + 1) (-(k + 1)) 1
                  exact @Eq.rec ℤ (n + 1 + -(k + 1) + 1) (fun t et =>
                    ∀ (h1 : k + t = n + 1) (h2 : k + (n + 1 + -(k + 1) + 1) = n + 1),
                    M.act h1 v (cochainCast (Q.hom x w₀) et
                      ((Q.hom x w₀).diff (n + 1 + -(k + 1)) g')) =
                      M.act h2 v ((Q.hom x w₀).diff (n + 1 + -(k + 1)) g'))
                    (fun _ _ => rfl) _ he _ _
                exact (congrArg₂ (· + ·) hk'
                  ((congrArg (liftJ x (n + 1)) hds).trans (hl2.trans hdg))).trans
                    ((neg_add tm₁ tm₂).symm.trans (congrArg Neg.neg
                      ((M.diff_act (show k + (n + 1 + -(k + 1)) = n by omega) v g').symm.trans
                        (congrArg ((M.val x).diff n) hl1.symm))))))
              exact congrArg (fun K => K mc.2) heq }
    comm_act := fun {x y p q pq} h mc f => by
          let mc₁ : (P.mod.val y).obj p := mc.1
          let mc₂ : ((sigmaMod Fk).val y).obj (p + 1) := mc.2
          let h1eq : (p + 1) + q = pq + 1 := (add_right_comm p 1 q).trans (congrArg (· + 1) h)
          change ((P.aug.app x).app pq) (P.mod.act h mc₁ f) -
              liftJ x pq ((sigmaMod Fk).act h1eq mc₂ f) =
            M.act h (((P.aug.app y).app p) mc₁ - liftJ y p mc₂) f
          have hmr : M.act h (((P.aug.app y).app p) mc₁ - liftJ y p mc₂) f =
              ((P.aug.app x).app pq) (P.mod.act h mc₁ f) - M.act h (liftJ y p mc₂) f :=
            (LinearMap.map_sub₂ (M.act h) _ _ f).trans
              (congrArg (· - _) (P.aug.comm_act h mc₁ f).symm)
          rw [hmr]; congr 1
          have heq : (liftJ x pq).comp (((sigmaMod Fk).act
                ((add_right_comm p 1 q).trans (congrArg (· + 1) h))).flip f) =
              ((M.act h).flip f).comp (liftJ y p) :=
            DirectSum.linearMap_ext R (fun j => LinearMap.ext (fun g => by
              have hfq : (p + 1 + -(j.1.2.1 + 1)) + q = pq + 1 + -(j.1.2.1 + 1) := by omega
              let h1eq := (add_right_comm p 1 q).trans (congrArg (· + 1) h)
              have h1 : (sigmaMod Fk).act h1eq
                  (DirectSum.lof R J (fun i => ((Fk i).val y).obj (p + 1)) j g) f =
                  DirectSum.lof R J (fun i => ((Fk i).val x).obj (pq + 1)) j (Q.comp hfq g f) :=
                ((sigmaModIncl Fk j).comm_act h1eq g f).symm
              have e1 : liftJ x pq ((sigmaMod Fk).act
                  ((add_right_comm p 1 q).trans (congrArg (· + 1) h))
                  (DirectSum.lof R J (fun i => ((Fk i).val y).obj (p + 1)) j g) f) =
                  M.act (show j.1.2.1 + (pq + 1 + -(j.1.2.1 + 1)) = pq by omega)
                    (Classical.choose j.2.2) (Q.comp hfq g f) :=
                (congrArg (liftJ x pq) h1).trans
                  (DirectSum.toModule_lof R (M := fun i : J => ((Fk i).val x).obj (pq + 1))
                    (N := (M.val x).obj pq) (φ := _) j (Q.comp hfq g f))
              have e2 : liftJ y p (DirectSum.lof R J (fun i => ((Fk i).val y).obj (p + 1)) j g) =
                  M.act (show j.1.2.1 + (p + 1 + -(j.1.2.1 + 1)) = p by omega)
                    (Classical.choose j.2.2) g :=
                DirectSum.toModule_lof R (M := fun i : J => ((Fk i).val y).obj (p + 1))
                  (N := (M.val y).obj p) (φ := _) j g
              exact e1.trans ((M.act_comp _ hfq h _ (Classical.choose j.2.2) g f).symm.trans
                (congrArg (fun t => M.act h t f) e2.symm))))
          exact congrArg (fun K => K mc.2) heq }
private noncomputable def cellNext {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    {M : RightDGMod Q} (P : CellPair M) : CellPair M :=
  { mod := coneMod (cellKillMap P)
    aug := cellNextAug P
    acyc := fun z B hB =>
      duality_coneMod_isAcyclic (cellKillMap P) z B
        (duality_sigma_isAcyclic (cellKillFam P) z B (fun j =>
          duality_yonedaShift_isAcyclic j.1.1 z (-(j.1.2.1 + 1)) (hB z j.1.1)))
        (P.acyc z B hB) }

private theorem cellNext_aug_inl {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    {M : RightDGMod Q} (P : CellPair M) (x : Q.Obj) (n : ℤ) (a : (P.mod.val x).obj n) :
    (((cellNext P).aug.app x).app n) (a, 0) = ((P.aug.app x).app n) a :=
  let z₀ : ((sigmaMod (cellKillFam P)).val x).obj (n + 1) := 0
  have he : (((cellNext P).aug.app x).app n) (a, z₀) =
      ((P.aug.app x).app n) a - cellLiftJ P x n z₀ := rfl
  he.trans ((congrArg (fun t => ((P.aug.app x).app n) a - t) (map_zero (cellLiftJ P x n))).trans
    (sub_zero (((P.aug.app x).app n) a)))

private noncomputable def cellSeq {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (M : RightDGMod Q) : ℕ → CellPair M
  | 0 => cellInit M
  | r + 1 => cellNext (cellSeq M r)

private noncomputable def cellStep {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (M : RightDGMod Q) (r : ℕ) : (cellSeq M r).mod ⟶ (cellSeq M (r + 1)).mod :=
  coneModInl (cellKillMap (cellSeq M r))

private theorem cellStep_inj {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (M : RightDGMod Q) (r : ℕ) (x : Q.Obj) (n : ℤ) :
    Function.Injective (((cellStep M r).app x).app n) :=
  fun _ _ h => congrArg Prod.fst h

private noncomputable def cellIter {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (M : RightDGMod Q) : ∀ {r s : ℕ}, r ≤ s → ((cellSeq M r).mod ⟶ (cellSeq M s).mod)
  | _, 0, h => by cases Nat.eq_zero_of_le_zero h; exact 𝟙 _
  | r, s + 1, h =>
      if he : r = s + 1 then he ▸ 𝟙 _
      else cellIter M (Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne h he)) ≫ cellStep M s

private theorem cellIter_refl {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (M : RightDGMod Q) : ∀ r : ℕ, cellIter M (le_refl r) = 𝟙 _
  | 0 => rfl
  | _ + 1 => dif_pos rfl

private theorem cellIter_succ {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (M : RightDGMod Q) {r s : ℕ} (h : r ≤ s) :
    cellIter M (Nat.le_succ_of_le h) = cellIter M h ≫ cellStep M s :=
  dif_neg (Nat.ne_of_lt (Nat.lt_succ_of_le h))

private theorem cellIter_comp {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (M : RightDGMod Q) {r s t : ℕ} (h₁ : r ≤ s) (h₂ : s ≤ t) :
    cellIter M h₁ ≫ cellIter M h₂ = cellIter M (h₁.trans h₂) := by
  induction t with
  | zero =>
      cases Nat.eq_zero_of_le_zero h₂
      cases Nat.eq_zero_of_le_zero h₁
      exact Category.id_comp _
  | succ t ih =>
      by_cases he : s = t + 1
      · subst he; rw [cellIter_refl, Category.comp_id]
      · have hst : s ≤ t := Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne h₂ he)
        rw [cellIter_succ M hst, ← Category.assoc, ih hst, cellIter_succ M (h₁.trans hst)]

private theorem cellIter_inj {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (M : RightDGMod Q) {r s : ℕ} (h : r ≤ s) (x : Q.Obj) (n : ℤ) :
    Function.Injective (((cellIter M h).app x).app n) := by
  induction s with
  | zero =>
      cases Nat.eq_zero_of_le_zero h; exact Function.injective_id
  | succ s ih =>
      by_cases he : r = s + 1
      · subst he; rw [cellIter_refl]; exact Function.injective_id
      · have hrs : r ≤ s := Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne h he)
        rw [cellIter_succ M hrs]
        exact (cellStep_inj M s x n).comp (ih hrs)

private theorem cellIter_aug {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (M : RightDGMod Q) {r s : ℕ} (h : r ≤ s) :
    cellIter M h ≫ (cellSeq M s).aug = (cellSeq M r).aug := by
  induction s with
  | zero =>
      cases Nat.eq_zero_of_le_zero h; exact Category.id_comp _
  | succ s ih =>
      by_cases he : r = s + 1
      · subst he; rw [cellIter_refl]; exact Category.id_comp _
      · have hrs : r ≤ s := Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne h he)
        rw [cellIter_succ M hrs, Category.assoc]
        have hstep : cellStep M s ≫ (cellSeq M (s + 1)).aug = (cellSeq M s).aug := by
          change RightDGModHom.mk _ _ = RightDGModHom.mk _ _
          congr; funext x; change CochainHom.mk _ _ = CochainHom.mk _ _
          congr; funext n; ext a
          exact cellNext_aug_inl (cellSeq M s) x n a
        rw [hstep, ih hrs]

private def cellSetoid {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (M : RightDGMod Q) (x : Q.Obj) (n : ℤ) :
    Setoid (Σ r : ℕ, (((cellSeq M r).mod).val x).obj n) where
  r u v :=
    ((cellIter M (Nat.le_max_left u.1 v.1)).app x).app n u.2 =
      ((cellIter M (Nat.le_max_right u.1 v.1)).app x).app n v.2
  iseqv :=
    { refl := fun _ => rfl
      symm := fun {u v} h => by
        have hm : max v.1 u.1 = max u.1 v.1 := Nat.max_comm v.1 u.1
        have hc : ∀ (t : ℕ) (ht : t = max u.1 v.1) (hu : u.1 ≤ t) (hv : v.1 ≤ t),
            ((cellIter M hv).app x).app n v.2 = ((cellIter M hu).app x).app n u.2 := by
          intro t ht; subst ht; intro _ _; exact h.symm
        exact hc _ hm _ _
      trans := fun {u v w} h₁ h₂ => by
        let T := max (max u.1 v.1) (max v.1 w.1)
        have ap : ∀ {a b : ℕ} (h : a ≤ b) (h' : b ≤ T) (z : (((cellSeq M a).mod).val x).obj n),
            ((cellIter M h').app x).app n (((cellIter M h).app x).app n z) =
              ((cellIter M (h.trans h')).app x).app n z := fun h h' z => by
          rw [← cellIter_comp M h h']; rfl
        have e1 := congrArg (((cellIter M (Nat.le_max_left (max u.1 v.1) (max v.1 w.1))).app x).app
            n) h₁
        have e2 := congrArg (((cellIter M (Nat.le_max_right (max u.1 v.1) (max v.1 w.1))).app x).app
            n) h₂
        simp only [ap] at e1 e2
        have e3 : ((cellIter M (show u.1 ≤ T by omega)).app x).app n u.2 =
            ((cellIter M (show w.1 ≤ T by omega)).app x).app n w.2 := e1.trans e2
        apply cellIter_inj M (show max u.1 w.1 ≤ T by omega) x n
        rw [ap, ap]; exact e3 }

private theorem cellRel_of_eq {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (M : RightDGMod Q) (x : Q.Obj) (n : ℤ) {r s t : ℕ} (hr : r ≤ t) (hs : s ≤ t)
    {a : (((cellSeq M r).mod).val x).obj n} {b : (((cellSeq M s).mod).val x).obj n}
    (h : ((cellIter M hr).app x).app n a = ((cellIter M hs).app x).app n b) :
    @Quotient.mk _ (cellSetoid M x n) ⟨r, a⟩ = Quotient.mk (cellSetoid M x n) ⟨s, b⟩ := by
  apply Quotient.sound
  apply cellIter_inj M (Nat.max_le.mpr ⟨hr, hs⟩) x n
  have ap : ∀ {p q : ℕ} (h₁ : p ≤ q) (h₂ : q ≤ t) (z : (((cellSeq M p).mod).val x).obj n),
      ((cellIter M h₂).app x).app n (((cellIter M h₁).app x).app n z) =
        ((cellIter M (h₁.trans h₂)).app x).app n z := fun h₁ h₂ z => by
    rw [← cellIter_comp M h₁ h₂]; rfl
  rw [ap, ap]; exact h

private structure CellElem {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (M : RightDGMod Q) (x : Q.Obj) (n : ℤ) where
  q : Quotient (cellSetoid M x n)

private theorem cellIter_apply_comp {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (M : RightDGMod Q) (x : Q.Obj) (n : ℤ) {a b c : ℕ} (h₁ : a ≤ b) (h₂ : b ≤ c)
    (z : (((cellSeq M a).mod).val x).obj n) :
    ((cellIter M h₂).app x).app n (((cellIter M h₁).app x).app n z) =
      ((cellIter M (h₁.trans h₂)).app x).app n z :=
  congrArg (fun k : (cellSeq M a).mod ⟶ (cellSeq M c).mod => (k.app x).app n z)
    (cellIter_comp M h₁ h₂)

private theorem cellIter_apply_refl {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (M : RightDGMod Q) (x : Q.Obj) (n : ℤ) (a : ℕ)
    (z : (((cellSeq M a).mod).val x).obj n) :
    ((cellIter M (le_refl a)).app x).app n z = z :=
  congrArg (fun k : (cellSeq M a).mod ⟶ (cellSeq M a).mod => (k.app x).app n z)
    (cellIter_refl M a)

private noncomputable instance cellElemAdd {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (M : RightDGMod Q) (x : Q.Obj) (n : ℤ) : AddCommGroup (CellElem M x n) :=
  let mkE : (Σ r : ℕ, (((cellSeq M r).mod).val x).obj n) → CellElem M x n :=
    fun u => ⟨Quotient.mk (cellSetoid M x n) u⟩
  let addFn : CellElem M x n → CellElem M x n → CellElem M x n := fun a b =>
    Quotient.liftOn₂ a.q b.q
      (fun u v => mkE ⟨max u.1 v.1,
        ((cellIter M (Nat.le_max_left u.1 v.1)).app x).app n u.2 +
        ((cellIter M (Nat.le_max_right u.1 v.1)).app x).app n v.2⟩)
      (fun u₁ v₁ u₂ v₂ (hu : _ = _) (hv : _ = _) => congrArg CellElem.mk (by
        let K := max (max u₁.1 v₁.1) (max u₂.1 v₂.1)
        refine cellRel_of_eq M x n (Nat.le_max_left _ _) (Nat.le_max_right _ _) ?_
        simp only [map_add, cellIter_apply_comp]
        have hu' : ((cellIter M (show u₁.1 ≤ K by omega)).app x).app n u₁.2 =
            ((cellIter M (show u₂.1 ≤ K by omega)).app x).app n u₂.2 := by
          have k : max u₁.1 u₂.1 ≤ K := by
            show max u₁.1 u₂.1 ≤ max (max u₁.1 v₁.1) (max u₂.1 v₂.1); omega
          rw [← cellIter_apply_comp M x n (Nat.le_max_left u₁.1 u₂.1) k,
            ← cellIter_apply_comp M x n (Nat.le_max_right u₁.1 u₂.1) k, hu]
        have hv' : ((cellIter M (show v₁.1 ≤ K by omega)).app x).app n v₁.2 =
            ((cellIter M (show v₂.1 ≤ K by omega)).app x).app n v₂.2 := by
          have k : max v₁.1 v₂.1 ≤ K := by
            show max v₁.1 v₂.1 ≤ max (max u₁.1 v₁.1) (max u₂.1 v₂.1); omega
          rw [← cellIter_apply_comp M x n (Nat.le_max_left v₁.1 v₂.1) k,
            ← cellIter_apply_comp M x n (Nat.le_max_right v₁.1 v₂.1) k, hv]
        exact congrArg₂ (· + ·) hu' hv'))
  let negFn : CellElem M x n → CellElem M x n := fun a =>
    Quotient.liftOn a.q (fun u => mkE ⟨u.1, -u.2⟩)
      (fun _ _ (h : _ = _) => congrArg CellElem.mk (Quotient.sound (by
        show _ = _; rw [map_neg, map_neg, h])))
  let zeroE : CellElem M x n := mkE ⟨0, 0⟩
  { add := addFn
    zero := zeroE
    neg := negFn
    nsmul := fun k a => Quotient.liftOn a.q (fun u => mkE ⟨u.1, k • u.2⟩)
      (fun _ _ (h : _ = _) => congrArg CellElem.mk (Quotient.sound (by
        show _ = _; rw [map_nsmul, map_nsmul, h])))
    zsmul := fun k a => Quotient.liftOn a.q (fun u => mkE ⟨u.1, k • u.2⟩)
      (fun _ _ (h : _ = _) => congrArg CellElem.mk (Quotient.sound (by
        show _ = _; rw [map_zsmul, map_zsmul, h])))
    nsmul_zero := fun ⟨a⟩ => Quotient.inductionOn a (fun u =>
      congrArg CellElem.mk (cellRel_of_eq M x n (le_refl u.1) (Nat.zero_le u.1)
        (by simp only [zero_smul, map_zero])))
    nsmul_succ := fun k ⟨a⟩ => Quotient.inductionOn a (fun u =>
      congrArg CellElem.mk (cellRel_of_eq M x n (le_refl u.1) (Nat.max_le.mpr ⟨le_rfl, le_rfl⟩)
        (by simp only [succ_nsmul, map_add, cellIter_apply_comp, cellIter_apply_refl])))
    zsmul_zero' := fun ⟨a⟩ => Quotient.inductionOn a (fun u =>
      congrArg CellElem.mk (cellRel_of_eq M x n (le_refl u.1) (Nat.zero_le u.1)
        (by simp only [zero_smul, map_zero])))
    zsmul_succ' := fun k ⟨a⟩ => Quotient.inductionOn a (fun u =>
      congrArg CellElem.mk (cellRel_of_eq M x n (le_refl u.1) (Nat.max_le.mpr ⟨le_rfl, le_rfl⟩)
        (by simp only [SubNegMonoid.zsmul_succ', map_add, cellIter_apply_comp,
          cellIter_apply_refl])))
    zsmul_neg' := fun k ⟨a⟩ => Quotient.inductionOn a (fun u =>
      congrArg CellElem.mk (Quotient.sound (by
        show _ = _; rw [SubNegMonoid.zsmul_neg', map_neg])))
    add_assoc := fun ⟨a⟩ ⟨b⟩ ⟨c⟩ => Quotient.inductionOn₃ a b c (fun u v w =>
      congrArg CellElem.mk (cellRel_of_eq M x n (le_refl _)
        (show max u.1 (max v.1 w.1) ≤ max (max u.1 v.1) w.1 by omega)
        (by simp only [map_add, cellIter_apply_comp]; exact add_assoc _ _ _)))
    zero_add := fun ⟨a⟩ => Quotient.inductionOn a (fun u =>
      congrArg CellElem.mk (cellRel_of_eq M x n (Nat.max_le.mpr ⟨Nat.zero_le u.1, le_rfl⟩)
        (le_refl u.1) (by
          let hm : max 0 u.1 ≤ u.1 := Nat.max_le.mpr ⟨Nat.zero_le u.1, le_rfl⟩
          have h0 : (((cellIter M (Nat.le_max_left 0 u.1)).app x).app n) 0 +
              (((cellIter M (Nat.le_max_right 0 u.1)).app x).app n) u.2 =
              (((cellIter M (Nat.le_max_right 0 u.1)).app x).app n) u.2 :=
            (congrArg (· + _) (map_zero _)).trans (zero_add _)
          have hc := congrArg (fun f => ((f.app x).app n) u.2)
            (cellIter_comp M (Nat.le_max_right 0 u.1) hm)
          exact (congrArg (((cellIter M hm).app x).app n) h0).trans hc)))
    add_zero := fun ⟨a⟩ => Quotient.inductionOn a (fun u =>
      congrArg CellElem.mk (cellRel_of_eq M x n (Nat.max_le.mpr ⟨le_rfl, Nat.zero_le u.1⟩)
        (le_refl u.1) (by
          let hm : max u.1 0 ≤ u.1 := Nat.max_le.mpr ⟨le_rfl, Nat.zero_le u.1⟩
          have h0 : (((cellIter M (Nat.le_max_left u.1 0)).app x).app n) u.2 +
              (((cellIter M (Nat.le_max_right u.1 0)).app x).app n) 0 =
              (((cellIter M (Nat.le_max_left u.1 0)).app x).app n) u.2 :=
            (congrArg (_ + ·) (map_zero _)).trans (add_zero _)
          have hc := congrArg (fun f => ((f.app x).app n) u.2)
            (cellIter_comp M (Nat.le_max_left u.1 0) hm)
          exact (congrArg (((cellIter M hm).app x).app n) h0).trans hc)))
    neg_add_cancel := fun ⟨a⟩ => Quotient.inductionOn a (fun u =>
      congrArg CellElem.mk (cellRel_of_eq M x n (Nat.max_le.mpr ⟨le_rfl, le_rfl⟩)
        (Nat.zero_le u.1) (by simp only [map_neg, neg_add_cancel, map_zero])))
    add_comm := fun ⟨a⟩ ⟨b⟩ => Quotient.inductionOn₂ a b (fun u v =>
      congrArg CellElem.mk (cellRel_of_eq M x n (le_refl (max u.1 v.1))
        (show max v.1 u.1 ≤ max u.1 v.1 by omega)
        (by simp only [map_add, cellIter_apply_comp]; exact add_comm _ _))) }

private noncomputable instance cellElemModule {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (M : RightDGMod Q) (x : Q.Obj) (n : ℤ) : Module R (CellElem M x n) where
  smul r a := Quotient.liftOn a.q
    (fun u => ⟨Quotient.mk (cellSetoid M x n) ⟨u.1, r • u.2⟩⟩)
    (fun _ _ (h : _ = _) => congrArg CellElem.mk (Quotient.sound (by
      show _ = _; rw [map_smul, map_smul, h])))
  one_smul := fun ⟨a⟩ => Quotient.inductionOn a (fun u =>
    congrArg CellElem.mk (Quotient.sound (by show _ = _; rw [one_smul])))
  mul_smul r s := fun ⟨a⟩ => Quotient.inductionOn a (fun u =>
    congrArg CellElem.mk (Quotient.sound (by show _ = _; rw [mul_smul])))
  smul_zero r := congrArg CellElem.mk (Quotient.sound (by show _ = _; rw [smul_zero]))
  smul_add r := fun ⟨a⟩ ⟨b⟩ => Quotient.inductionOn₂ a b (fun u v =>
    congrArg CellElem.mk (Quotient.sound (by show _ = _; simp only [map_smul, smul_add])))
  add_smul r s := fun ⟨a⟩ => Quotient.inductionOn a (fun u =>
    congrArg CellElem.mk (cellRel_of_eq M x n (le_refl u.1) (Nat.max_le.mpr ⟨le_rfl, le_rfl⟩)
      (by simp only [add_smul, map_add, cellIter_apply_comp, cellIter_apply_refl])))
  zero_smul := fun ⟨a⟩ => Quotient.inductionOn a (fun u =>
    congrArg CellElem.mk (cellRel_of_eq M x n (le_refl u.1) (Nat.zero_le u.1)
      (by simp only [zero_smul, map_zero])))

private noncomputable def cellMkLin {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (M : RightDGMod Q) (x : Q.Obj) (n : ℤ) (r : ℕ) :
    (((cellSeq M r).mod).val x).obj n →ₗ[R] CellElem M x n where
  toFun w := ⟨Quotient.mk (cellSetoid M x n) ⟨r, w⟩⟩
  map_add' _ _ := congrArg CellElem.mk (cellRel_of_eq M x n (le_refl r)
    (Nat.max_le.mpr ⟨le_rfl, le_rfl⟩)
    (by simp only [map_add, cellIter_apply_comp, cellIter_apply_refl]))
  map_smul' _ _ := rfl

private noncomputable def cellResDiff {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (M : RightDGMod Q) (x : Q.Obj) (n : ℤ) :
    CellElem M x n →ₗ[R] CellElem M x (n + 1) where
  toFun a := Quotient.liftOn a.q
    (fun u => cellMkLin M x (n + 1) u.1 ((((cellSeq M u.1).mod).val x).diff n u.2))
    (fun u v (huv : _ = _) => congrArg CellElem.mk (Quotient.sound (by
      show (((cellIter M (Nat.le_max_left u.1 v.1)).app x).app (n + 1)) _ =
        (((cellIter M (Nat.le_max_right u.1 v.1)).app x).app (n + 1)) _
      rw [((cellIter M (Nat.le_max_left u.1 v.1)).app x).comm,
        ((cellIter M (Nat.le_max_right u.1 v.1)).app x).comm, huv])))
  map_add' := fun ⟨a⟩ ⟨b⟩ => Quotient.inductionOn₂ a b (fun u v => by
    let l1 := Nat.le_max_left u.1 v.1
    let l2 := Nat.le_max_right u.1 v.1
    let w := max u.1 v.1
    show cellMkLin M x (n + 1) w ((((cellSeq M w).mod).val x).diff n
        (((cellIter M l1).app x).app n u.2 + ((cellIter M l2).app x).app n v.2)) = _
    rw [map_add, map_add, ← ((cellIter M l1).app x).comm, ← ((cellIter M l2).app x).comm]
    refine congrArg₂ (· + ·)
      (congrArg CellElem.mk (cellRel_of_eq M x (n + 1) (le_refl w) l1 ?_))
      (congrArg CellElem.mk (cellRel_of_eq M x (n + 1) (le_refl w) l2 ?_))
    · rw [cellIter_refl]; rfl
    · rw [cellIter_refl]; rfl)
  map_smul' := fun r ⟨a⟩ => Quotient.inductionOn a (fun u => by
    show cellMkLin M x (n + 1) u.1 ((((cellSeq M u.1).mod).val x).diff n (r • u.2)) =
      r • cellMkLin M x (n + 1) u.1 ((((cellSeq M u.1).mod).val x).diff n u.2)
    rw [map_smul, map_smul])

private noncomputable def cellResCochain {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (M : RightDGMod Q) (x : Q.Obj) : CochainMod.{u} R where
  obj n := CellElem M x n
  diff n := cellResDiff M x n
  diff_diff n := fun ⟨a⟩ => Quotient.inductionOn a (fun u => by
    show cellMkLin M x (n + 1 + 1) u.1
        ((((cellSeq M u.1).mod).val x).diff (n + 1)
          ((((cellSeq M u.1).mod).val x).diff n u.2)) = 0
    rw [(((cellSeq M u.1).mod).val x).diff_diff, map_zero])

private noncomputable def cellResAct {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (M : RightDGMod Q) {x y : Q.Obj} {p q pq : ℤ} (h : p + q = pq) :
    CellElem M y p →ₗ[R] (Q.hom x y).obj q →ₗ[R] CellElem M x pq where
  toFun a :=
    { toFun := fun f => Quotient.liftOn a.q
        (fun u => cellMkLin M x pq u.1 (((cellSeq M u.1).mod).act h u.2 f))
        (fun u v (huv : _ = _) => congrArg CellElem.mk (Quotient.sound (by
          show (((cellIter M (Nat.le_max_left u.1 v.1)).app x).app pq) _ =
            (((cellIter M (Nat.le_max_right u.1 v.1)).app x).app pq) _
          rw [(cellIter M (Nat.le_max_left u.1 v.1)).comm_act h,
            (cellIter M (Nat.le_max_right u.1 v.1)).comm_act h, huv])))
      map_add' := fun f₁ f₂ => by
        cases a with | mk q => exact Quotient.inductionOn q (fun u => by
          show cellMkLin M x pq u.1 (((cellSeq M u.1).mod).act h u.2 (f₁ + f₂)) =
            cellMkLin M x pq u.1 (((cellSeq M u.1).mod).act h u.2 f₁) +
              cellMkLin M x pq u.1 (((cellSeq M u.1).mod).act h u.2 f₂)
          rw [map_add, map_add])
      map_smul' := fun r f => by
        cases a with | mk q => exact Quotient.inductionOn q (fun u => by
          show cellMkLin M x pq u.1 (((cellSeq M u.1).mod).act h u.2 (r • f)) =
            r • cellMkLin M x pq u.1 (((cellSeq M u.1).mod).act h u.2 f)
          rw [map_smul, map_smul]) }
  map_add' := fun ⟨a⟩ ⟨b⟩ => Quotient.inductionOn₂ a b (fun u v => LinearMap.ext (fun f => by
    let l1 := Nat.le_max_left u.1 v.1
    let l2 := Nat.le_max_right u.1 v.1
    let w := max u.1 v.1
    have hu : cellMkLin M y p u.1 u.2 = cellMkLin M y p w (((cellIter M l1).app y).app p u.2) :=
      congrArg CellElem.mk (cellRel_of_eq M y p l1 (le_refl w) (by rw [cellIter_refl]; rfl))
    have hv : cellMkLin M y p v.1 v.2 = cellMkLin M y p w (((cellIter M l2).app y).app p v.2) :=
      congrArg CellElem.mk (cellRel_of_eq M y p l2 (le_refl w) (by rw [cellIter_refl]; rfl))
    have hsum : (⟨Quotient.mk _ u⟩ : CellElem M y p) + ⟨Quotient.mk _ v⟩ =
        cellMkLin M y p w
          (((cellIter M l1).app y).app p u.2 + ((cellIter M l2).app y).app p v.2) :=
      (congrArg₂ (· + ·) hu hv).trans (map_add (cellMkLin M y p w) _ _).symm
    have hux : cellMkLin M x pq w
        (((cellSeq M w).mod).act h (((cellIter M l1).app y).app p u.2) f) =
        cellMkLin M x pq u.1 (((cellSeq M u.1).mod).act h u.2 f) := by
      rw [← (cellIter M l1).comm_act h]
      exact congrArg CellElem.mk (cellRel_of_eq M x pq (le_refl w) l1 (by rw [cellIter_refl]; rfl))
    have hvx : cellMkLin M x pq w
        (((cellSeq M w).mod).act h (((cellIter M l2).app y).app p v.2) f) =
        cellMkLin M x pq v.1 (((cellSeq M v.1).mod).act h v.2 f) := by
      rw [← (cellIter M l2).comm_act h]
      exact congrArg CellElem.mk (cellRel_of_eq M x pq (le_refl w) l2 (by rw [cellIter_refl]; rfl))
    have hL : cellMkLin M x pq w (((cellSeq M w).mod).act h
        (((cellIter M l1).app y).app p u.2 + ((cellIter M l2).app y).app p v.2) f) =
        cellMkLin M x pq u.1 (((cellSeq M u.1).mod).act h u.2 f) +
          cellMkLin M x pq v.1 (((cellSeq M v.1).mod).act h v.2 f) := by
      rw [LinearMap.map_add₂, map_add, hux, hvx]
    rw [hsum]; exact hL))
  map_smul' := fun r ⟨a⟩ => Quotient.inductionOn a (fun u => LinearMap.ext (fun f => by
    have hsm : r • (⟨Quotient.mk _ u⟩ : CellElem M y p) = cellMkLin M y p u.1 (r • u.2) :=
      (map_smul (cellMkLin M y p u.1) r u.2).symm
    rw [hsm]
    show cellMkLin M x pq u.1 (((cellSeq M u.1).mod).act h (r • u.2) f) =
      r • cellMkLin M x pq u.1 (((cellSeq M u.1).mod).act h u.2 f)
    rw [LinearMap.map_smul₂, map_smul]))

private noncomputable def cellRes {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (M : RightDGMod Q) : RightDGMod Q where
  val x := cellResCochain M x
  act h := cellResAct M h
  act_id x p := fun ⟨a⟩ => Quotient.inductionOn a (fun u =>
    congrArg (cellMkLin M x p u.1) (((cellSeq M u.1).mod).act_id x p u.2))
  act_comp hpq hqr h₁ h₂ := fun ⟨a⟩ g f => Quotient.inductionOn a (fun u =>
    congrArg (cellMkLin M _ _ u.1) (((cellSeq M u.1).mod).act_comp hpq hqr h₁ h₂ u.2 g f))
  diff_act {_ _ p _ pq} h := fun ⟨a⟩ f => Quotient.inductionOn a (fun u => by
    show cellMkLin M _ (pq + 1) u.1
        ((((cellSeq M u.1).mod).val _).diff pq (((cellSeq M u.1).mod).act h u.2 f)) = _
    rw [((cellSeq M u.1).mod).diff_act h, map_add, map_zsmul]; rfl)

private noncomputable def cellToRes {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (M : RightDGMod Q) (r : ℕ) : (cellSeq M r).mod ⟶ cellRes M where
  app x :=
    { app := fun n => cellMkLin M x n r
      comm := fun _ _ => rfl }
  comm_act _ _ _ := rfl

private theorem cellStep_toRes {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (M : RightDGMod Q) (r : ℕ) : cellStep M r ≫ cellToRes M (r + 1) = cellToRes M r := by
  change RightDGModHom.mk _ _ = RightDGModHom.mk _ _
  congr; funext x; change CochainHom.mk _ _ = CochainHom.mk _ _
  congr; funext n; apply LinearMap.ext; intro a
  exact congrArg CellElem.mk (cellRel_of_eq M x n (le_refl (r + 1)) (Nat.le_succ r) (by
    rw [cellIter_apply_refl, cellIter_succ M (le_refl r), cellIter_refl M r, Category.id_comp]))

private noncomputable def cellResAug {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (M : RightDGMod Q) : cellRes M ⟶ M where
  app x :=
    { app := fun n =>
        { toFun := fun a => Quotient.liftOn a.q
            (fun u => (((cellSeq M u.1).aug).app x).app n u.2)
            (fun u v (h : _ = _) => by
              have e1 := congrArg (fun k : (cellSeq M u.1).mod ⟶ M => (k.app x).app n u.2)
                (cellIter_aug M (Nat.le_max_left u.1 v.1))
              have e2 := congrArg (fun k : (cellSeq M v.1).mod ⟶ M => (k.app x).app n v.2)
                (cellIter_aug M (Nat.le_max_right u.1 v.1))
              exact e1.symm.trans ((congrArg (((cellSeq M (max u.1 v.1)).aug.app x).app n) h).trans
                  e2))
          map_add' := fun ⟨a⟩ ⟨b⟩ => Quotient.inductionOn₂ a b (fun u v => by
            have e1 := congrArg (fun k : (cellSeq M u.1).mod ⟶ M => (k.app x).app n u.2)
              (cellIter_aug M (Nat.le_max_left u.1 v.1))
            have e2 := congrArg (fun k : (cellSeq M v.1).mod ⟶ M => (k.app x).app n v.2)
              (cellIter_aug M (Nat.le_max_right u.1 v.1))
            exact (map_add (((cellSeq M (max u.1 v.1)).aug.app x).app n) _ _).trans
              (congrArg₂ (· + ·) e1 e2))
          map_smul' := fun r ⟨a⟩ => Quotient.inductionOn a (fun u => map_smul _ r u.2) }
      comm := fun n ⟨a⟩ => Quotient.inductionOn a (fun u =>
        (((cellSeq M u.1).aug).app x).comm n u.2) }
  comm_act h := fun ⟨a⟩ f => Quotient.inductionOn a (fun u =>
    ((cellSeq M u.1).aug).comm_act h u.2 f)

private theorem cellResAug_isQuasiIso {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (M : RightDGMod Q) : dgModQuasiIso Q (cellResAug M) := by
  intro x
  refine ⟨fun n y hy => ?_, fun n a ha ⟨v, hv⟩ => ?_⟩
  · let J0 : Type u := { t : Σ (w : Q.Obj) (k : ℤ), (M.val w).obj k //
      (M.val t.1).diff t.2.1 t.2.2 = 0 }
    let _ : DecidableEq J0 := Classical.decEq J0
    let F0 : J0 → RightDGMod Q := fun j => shiftMod (yonedaMod Q j.1.1) (-j.1.2.1)
    let j₀ : J0 := ⟨⟨x, n + 1, y⟩, hy⟩
    let idCast : ((F0 j₀).val x).obj (n + 1) :=
      cochainCast (Q.hom x x) (add_neg_cancel (n + 1)).symm (Q.idElem x)
    let a₀ : (((cellSeq M 0).mod).val x).obj (n + 1) :=
      DirectSum.lof R J0 (fun i => ((F0 i).val x).obj (n + 1)) j₀ idCast
    have hda : (((cellSeq M 0).mod).val x).diff (n + 1) a₀ = 0 := by
      have h1 : (((cellSeq M 0).mod).val x).diff (n + 1) a₀ =
          DirectSum.lof R J0 (fun i => ((F0 i).val x).obj (n + 1 + 1)) j₀
            (((F0 j₀).val x).diff (n + 1) idCast) :=
        (((sigmaModIncl F0 j₀).app x).comm (n + 1) idCast).symm
      rw [h1]
      have hid : ((F0 j₀).val x).diff (n + 1) idCast = 0 := by
        show koszulSign (-(n + 1)) • cochainCast (Q.hom x x) _
          ((Q.hom x x).diff (n + 1 + -(n + 1)) idCast) = 0
        rw [cochainCast_apply_diff, Q.id_closed x, map_zero, map_zero, smul_zero]
      rw [hid]
      exact (DirectSum.lof R J0 (fun i => ((F0 i).val x).obj (n + 1 + 1)) j₀).map_zero
    have haug : (((cellSeq M 0).aug).app x).app (n + 1) a₀ = y := by
      have h1 : (((cellSeq M 0).aug).app x).app (n + 1) a₀ =
          ((yonedaShiftHom x (n + 1) y hy).app x).app (n + 1) idCast :=
        DirectSum.toModule_lof R (M := fun i => ((F0 i).val x).obj (n + 1))
          (N := (M.val x).obj (n + 1)) (φ := _) j₀ idCast
      exact h1.trans (yonedaShiftHom_id x (n + 1) y hy)
    refine ⟨((cellToRes M 0).app x).app (n + 1) a₀, 0, ?_, ?_⟩
    · rw [← ((cellToRes M 0).app x).comm, hda, map_zero]
    · rw [map_zero, add_zero]; exact haug
  · cases a with | mk aq =>
    refine Quotient.inductionOn aq (fun u ha hv => ?_) ha hv
    rcases u with ⟨r, z⟩
    have hdz : (((cellSeq M r).mod).val x).diff (n + 1) z = 0 := by
      have hrel : (cellSetoid M x (n + 1 + 1)).r
          ⟨r, (((cellSeq M r).mod).val x).diff (n + 1) z⟩ ⟨0, 0⟩ :=
        Quotient.exact (congrArg CellElem.q ha)
      apply cellIter_inj M (Nat.le_max_left r 0) x (n + 1 + 1)
      rw [map_zero]; exact hrel.trans (map_zero _)
    let P := cellSeq M r
    let Jr := cellKillIdx P
    let _ : DecidableEq Jr := Classical.decEq Jr
    let Fr := cellKillFam P
    let j₁ : Jr := ⟨⟨x, n, z⟩, hdz, ⟨v, hv⟩⟩
    let idCast : ((Fr j₁).val x).obj (n + 1) :=
      cochainCast (Q.hom x x) (add_neg_cancel (n + 1)).symm (Q.idElem x)
    let l₁ : ((sigmaMod Fr).val x).obj (n + 1) :=
      DirectSum.lof R Jr (fun i => ((Fr i).val x).obj (n + 1)) j₁ idCast
    let w₁ : (((cellSeq M (r + 1)).mod).val x).obj n := (0, -l₁)
    have hk : ((cellKillMap P).app x).app (n + 1) l₁ = -z :=
      (DirectSum.toModule_lof R (M := fun i => ((Fr i).val x).obj (n + 1))
        (N := (P.mod.val x).obj (n + 1)) (φ := _) j₁ idCast).trans
        (yonedaShiftHom_id x (n + 1) (-z) _)
    have hid : ((Fr j₁).val x).diff (n + 1) idCast = 0 := by
      show koszulSign (-(n + 1)) • cochainCast (Q.hom x x) _
        ((Q.hom x x).diff (n + 1 + -(n + 1)) idCast) = 0
      rw [cochainCast_apply_diff, Q.id_closed x, map_zero, map_zero, smul_zero]
    have h1 : ((sigmaMod Fr).val x).diff (n + 1) l₁ = 0 :=
      (((sigmaModIncl Fr j₁).app x).comm (n + 1) idCast).symm.trans
        ((congrArg (DirectSum.lof R Jr (fun i => ((Fr i).val x).obj (n + 1 + 1)) j₁) hid).trans
          (map_zero _))
    have hdw : (((cellSeq M (r + 1)).mod).val x).diff n w₁ = (z, 0) :=
      Prod.ext
        ((congrArg (· + ((cellKillMap P).app x).app (n + 1) (-l₁))
          (map_zero ((P.mod.val x).diff n))).trans ((zero_add _).trans
            ((map_neg (((cellKillMap P).app x).app (n + 1)) l₁).trans
              ((congrArg Neg.neg hk).trans (neg_neg z)))))
        ((congrArg Neg.neg ((map_neg (((sigmaMod Fr).val x).diff (n + 1)) l₁).trans
          (congrArg Neg.neg h1))).trans (neg_neg (0 : ((sigmaMod Fr).val x).obj (n + 1 + 1))))
    refine ⟨((cellToRes M (r + 1)).app x).app n w₁, ?_⟩
    exact (((cellToRes M (r + 1)).app x).comm n w₁).symm.trans
      ((congrArg (((cellToRes M (r + 1)).app x).app (n + 1)) hdw).trans
        (congrArg (fun K : (cellSeq M r).mod ⟶ cellRes M => (K.app x).app (n + 1) z)
          (cellStep_toRes M r)))

private theorem duality_cellRes_acyclic {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (M : RightDGMod Q) (z : Q.Obj) {B : DGBimodule Q}
    (hB : ∀ a b, IsAcyclic (B.val a b)) :
    IsAcyclic (dualityCochain (cellRes M) z B) := by
  let E : ℕ → CochainMod.{u} R := fun r => dualityCochain (cellSeq M r).mod z B
  let π : ∀ r : ℕ, CochainHom (E (r + 1)) (E r) :=
    fun r => dualityModMap z B (cellStep M r)
  have hlim := invLim_isAcyclic E π
    (fun r n => duality_coneMod_surj (cellKillMap (cellSeq M r)) z B n)
    (fun r => (cellSeq M r).acyc z B hB)
  have hcompat : ∀ {n : ℤ} (α : ∀ r, DualElem (cellSeq M r).mod z B n),
      (∀ r, (π r).app n (α (r + 1)) = α r) →
      ∀ {r s : ℕ} (h : r ≤ s) (y : Q.Obj) (p q : ℤ) (hpq : p + q = -n)
        (a : (((cellSeq M r).mod).val y).obj p) (b : (B.val z y).obj q),
        (α s).fn y p q hpq (((cellIter M h).app y).app p a) b = (α r).fn y p q hpq a b := by
    intro n α hα r s h
    induction s with
    | zero =>
        cases Nat.eq_zero_of_le_zero h
        exact fun y p q hpq a b => congrArg (fun K : (cellSeq M 0).mod ⟶ (cellSeq M 0).mod =>
          (α 0).fn y p q hpq ((K.app y).app p a) b) (cellIter_refl M 0)
    | succ s ih =>
        intro y p q hpq a b
        by_cases he : r = s + 1
        · subst he
          exact congrArg (fun K : (cellSeq M (s + 1)).mod ⟶ (cellSeq M (s + 1)).mod =>
            (α (s + 1)).fn y p q hpq ((K.app y).app p a) b) (cellIter_refl M (s + 1))
        · have hrs : r ≤ s := Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne h he)
          have hstep : (α (s + 1)).fn y p q hpq (((cellIter M h).app y).app p a) b =
              (α (s + 1)).fn y p q hpq
                (((cellStep M s).app y).app p (((cellIter M hrs).app y).app p a)) b :=
            congrArg (fun K : (cellSeq M r).mod ⟶ (cellSeq M (s + 1)).mod =>
              (α (s + 1)).fn y p q hpq ((K.app y).app p a) b) (cellIter_succ M hrs)
          have hs : (α (s + 1)).fn y p q hpq
              (((cellStep M s).app y).app p (((cellIter M hrs).app y).app p a)) b =
              (α s).fn y p q hpq (((cellIter M hrs).app y).app p a) b :=
            congrArg (fun γ : DualElem (cellSeq M s).mod z B n => γ.fn y p q hpq _ b) (hα s)
          exact hstep.trans (hs.trans (ih hrs y p q hpq a b))
  intro n β hβ
  let β' : DualElem (cellRes M) z B (n + 1) := β
  let aSeq : InvLimElem E π (n + 1) :=
    ⟨fun r => (dualityModMap z B (cellToRes M r)).app (n + 1) β,
     fun r => DualElem.ext' (fun y p q hpq a b =>
       congrArg (fun K : (cellSeq M r).mod ⟶ cellRes M =>
         β'.fn y p q hpq ((K.app y).app p a) b) (cellStep_toRes M r))⟩
  have hda : ∀ r, (E r).diff (n + 1) (aSeq.1 r) = 0 := fun r =>
    ((dualityModMap z B (cellToRes M r)).comm (n + 1) β).symm.trans
      ((congrArg ((dualityModMap z B (cellToRes M r)).app (n + 1 + 1)) hβ).trans (map_zero _))
  obtain ⟨γ, hγ⟩ := hlim n aSeq (InvLimElem.ext' (funext hda))
  let γ' : InvLimElem E π n := γ
  let γd : ∀ r, DualElem (cellSeq M r).mod z B n := γ'.val
  let γp : ∀ r, (π r).app n (γd (r + 1)) = γd r := γ'.prop
  refine ⟨{
    fn := fun y p q hpq =>
      { toFun := fun ⟨mq⟩ =>
          { toFun := fun b => Quotient.liftOn mq
              (fun u => (γd u.1).fn y p q hpq u.2 b)
              (fun u v huv =>
                ((hcompat γd γp (Nat.le_max_left u.1 v.1) y p q hpq u.2 b).symm.trans
                  (congrArg (fun m' => (γd (max u.1 v.1)).fn y p q hpq m' b) huv)).trans
                  (hcompat γd γp (Nat.le_max_right u.1 v.1) y p q hpq v.2 b))
            map_add' := fun b₁ b₂ => Quotient.inductionOn mq (fun u =>
              ((γd u.1).fn y p q hpq u.2).map_add b₁ b₂)
            map_smul' := fun r b => Quotient.inductionOn mq (fun u =>
              ((γd u.1).fn y p q hpq u.2).map_smul r b) }
        map_add' := fun ⟨q₁⟩ ⟨q₂⟩ => LinearMap.ext (fun b =>
          Quotient.inductionOn₂ q₁ q₂ (fun u v =>
            (DFunLike.congr_fun (((γd (max u.1 v.1)).fn y p q hpq).map_add _ _) b).trans
              (congrArg₂ (· + ·)
                (hcompat γd γp (Nat.le_max_left u.1 v.1) y p q hpq u.2 b)
                (hcompat γd γp (Nat.le_max_right u.1 v.1) y p q hpq v.2 b))))
        map_smul' := fun r ⟨mq⟩ => LinearMap.ext (fun b => Quotient.inductionOn mq (fun u =>
          DFunLike.congr_fun (((γd u.1).fn y p q hpq).map_smul r u.2) b)) }
    bal := fun hpr hrq h₁ h₂ ⟨mq⟩ g b =>
      Quotient.inductionOn mq (fun u => (γd u.1).bal hpr hrq h₁ h₂ u.2 g b) },
    DualElem.ext' (fun y p q hpq ⟨mq⟩ b => Quotient.inductionOn mq (fun u =>
      congrArg (fun δ : DualElem (cellSeq M u.1).mod z B (n + 1) => δ.fn y p q hpq u.2 b)
        (congrFun (congrArg InvLimElem.val hγ) u.1)))⟩

private theorem duality_cellRes_quasiIso {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (M : RightDGMod Q) (z : Q.Obj) {B₁ B₂ : DGBimodule Q} {u : B₁ ⟶ B₂}
    (hu : dgBimodQuasiIso Q u) :
    IsQuasiIso (dualityBimodMap (cellRes M) z u) := by
  have hcone : IsAcyclic (dualityCochain (cellRes M) z (coneBimodule u)) :=
    duality_cellRes_acyclic M z (fun a b => (isQuasiIso_iff_cone_acyclic (u.app a b)).mp (hu a b))
  rw [isQuasiIso_iff_cone_acyclic]
  let N := cellRes M
  have e : shiftCochain (dualityCochain N z (coneBimodule u)) 1 ≅
      coneCochain (dualityBimodMap N z u) :=
    mkCochainIso
      (fun n =>
        { toFun := fun α =>
            ({ fn := fun y p q hpq =>
                 koszulSign p •
                   LinearMap.flip ((LinearMap.flip (α.fn y p (q - 1) (by omega))).comp
                     ((LinearMap.inr R _ _).comp
                       (cochainCast (B₁.val z y) (sub_add_cancel q 1).symm)))
               bal := fun {y y' p r q pr rq} hpr hrq h₁ h₂ m g b => by
                 let α' : DualElem N z (coneBimodule u) (n + 1) := α
                 have he1 : q - 1 + 1 = q := sub_add_cancel q 1
                 have he2 : rq - 1 + 1 = rq := sub_add_cancel rq 1
                 have hact : (coneBimodule u).actL (show r + (q - 1) = rq - 1 by omega) g
                     (0, cochainCast (B₁.val z y) he1.symm b) =
                     (0, koszulSign r • cochainCast (B₁.val z y') he2.symm (B₁.actL hrq g b)) := by
                   refine Prod.ext (map_zero _) ?_
                   show koszulSign r • B₁.actL _ g (cochainCast (B₁.val z y) he1.symm b) = _
                   congr 1
                   exact (@Eq.rec ℤ q (fun t et => ∀ (s : ℤ) (es : rq = s) (ht : r + t = s),
                     B₁.actL ht g (cochainCast (B₁.val z y) et b) =
                       cochainCast (B₁.val z y') es (B₁.actL hrq g b))
                     (fun s es => by cases es; intro _; rfl) _ he1.symm _ he2.symm _)
                 have hb := (α'.bal hpr (show r + (q - 1) = rq - 1 by omega)
                   (by omega) (by omega) m g (0, cochainCast (B₁.val z y) he1.symm b)).trans
                   (congrArg (α'.fn y' p (rq - 1) (by omega) m) hact)
                 have hsm : (0, koszulSign r •
                     cochainCast (B₁.val z y') he2.symm (B₁.actL hrq g b)) =
                     koszulSign r • ((0 : (B₂.val z y').obj (rq - 1)),
                       cochainCast (B₁.val z y') he2.symm (B₁.actL hrq g b)) :=
                   Prod.ext (smul_zero (koszulSign r)).symm rfl
                 let cb₁ : ((coneBimodule u).val z y).obj (q - 1) :=
                   (0, cochainCast (B₁.val z y) he1.symm b)
                 let cb₂ : ((coneBimodule u).val z y').obj (rq - 1) :=
                   (0, cochainCast (B₁.val z y') he2.symm (B₁.actL hrq g b))
                 have hb' : α'.fn y pr (q - 1) (by omega) (N.act hpr m g) cb₁ =
                     koszulSign r • α'.fn y' p (rq - 1) (by omega) m cb₂ :=
                   hb.trans ((congrArg (α'.fn y' p (rq - 1) (by omega) m) hsm).trans
                     (map_zsmul (α'.fn y' p (rq - 1) (by omega) m) _ _))
                 show koszulSign pr • α'.fn y pr (q - 1) (by omega) (N.act hpr m g) cb₁ =
                   koszulSign p • α'.fn y' p (rq - 1) (by omega) m cb₂
                 have hks : koszulSign (pr + r) = koszulSign p :=
                   (congrArg koszulSign ((congrArg (· + r) hpr.symm).trans (add_assoc p r r))).trans
                     ((koszulSign_add p (r + r)).trans ((congrArg (koszulSign p * ·)
                       ((koszulSign_add r r).trans (koszulSign_sq r))).trans (mul_one _)))
                 rw [hb', ← mul_smul, ← koszulSign_add, hks] },
             { fn := fun y p q hpq =>
                 -LinearMap.flip ((LinearMap.flip (α.fn y p q hpq)).comp (LinearMap.inl R _ _))
               bal := fun {y y' p r q pr rq} hpr hrq h₁ h₂ m g b =>
                 let α' : DualElem N z (coneBimodule u) (n + 1) := α
                 have h0 : (coneBimodule u).actL hrq g (b, 0) = (B₂.actL hrq g b, 0) :=
                   Prod.ext rfl ((congrArg (koszulSign r • ·)
                     (map_zero (B₁.actL (show r + (q + 1) = rq + 1 by omega) g))).trans
                       (smul_zero (koszulSign r)))
                 congrArg Neg.neg ((α'.bal hpr hrq h₁ h₂ m g (b, 0)).trans
                   (congrArg (α'.fn y' p rq h₂ m) h0)) })
          map_add' := fun α₁ α₂ => Prod.ext
            (DualElem.ext' (fun y p q _ m b =>
              let cb : ((coneBimodule u).val z y).obj (q - 1) :=
                (0, cochainCast (B₁.val z y) (sub_add_cancel q 1).symm b)
              smul_add (koszulSign p) (α₁.fn y p (q - 1) (by omega) m cb)
                (α₂.fn y p (q - 1) (by omega) m cb)))
            (DualElem.ext' (fun y p q hpq m b =>
              neg_add (α₁.fn y p q hpq m (b, 0)) (α₂.fn y p q hpq m (b, 0))))
          map_smul' := fun r α => Prod.ext
            (DualElem.ext' (fun y p q _ m b => smul_comm (koszulSign p) r
              (α.fn y p (q - 1) (by omega) m
                (0, cochainCast (B₁.val z y) (sub_add_cancel q 1).symm b))))
            (DualElem.ext' (fun y p q hpq m b =>
              (smul_neg r (α.fn y p q hpq m (b, 0))).symm))
          invFun := fun β =>
            { fn := fun y p q hpq =>
                koszulSign p •
                  LinearMap.flip ((LinearMap.flip (β.1.fn y p (q + 1) (by omega))).comp
                    (LinearMap.snd R _ _)) -
                LinearMap.flip ((LinearMap.flip (β.2.fn y p q hpq)).comp (LinearMap.fst R _ _))
              bal := fun {y y' p r q pr rq} hpr hrq h₁ h₂ m g b => by
                let b1 : DualElem N z B₁ n := β.1
                let b2 : DualElem N z B₂ (n + 1) := β.2
                let b₁ : (B₂.val z y).obj q := b.1
                let b₂ : (B₁.val z y).obj (q + 1) := b.2
                show koszulSign pr • b1.fn y pr (q + 1) _ (N.act hpr m g) b₂ -
                    b2.fn y pr q _ (N.act hpr m g) b₁ =
                  koszulSign p • b1.fn y' p (rq + 1) _ m ((coneBimodule u).actL hrq g b).2 -
                    b2.fn y' p rq _ m ((coneBimodule u).actL hrq g b).1
                congr 1
                · show koszulSign pr • b1.fn y pr (q + 1) _ (N.act hpr m g) b₂ =
                    koszulSign p • b1.fn y' p (rq + 1) _ m
                      (koszulSign r • B₁.actL (show r + (q + 1) = rq + 1 by omega) g b₂)
                  rw [map_zsmul, ← mul_smul, ← koszulSign_add, hpr,
                    b1.bal hpr _ _ _ m g b₂]
                · exact b2.bal hpr hrq h₁ h₂ m g b₁ }
          left_inv := fun α => DualElem.ext' (fun y p q hpq m b => by
            let α' : DualElem N z (coneBimodule u) (n + 1) := α
            let he : q + 1 - 1 = q := add_sub_cancel_right q 1
            let cb₂ : ((coneBimodule u).val z y).obj (q + 1 - 1) :=
              (0, cochainCast (B₁.val z y) (sub_add_cancel (q + 1) 1).symm b.2)
            let cb₀ : ((coneBimodule u).val z y).obj q := (0, b.2)
            let cb₁ : ((coneBimodule u).val z y).obj q := (b.1, 0)
            have hc : α'.fn y p (q + 1 - 1) (by omega) m cb₂ = α'.fn y p q hpq m cb₀ :=
              @Eq.rec ℤ q (fun t _ => ∀ (et : q + 1 = t + 1) (ht : p + t = -(n + 1)),
                α'.fn y p t ht m (0, cochainCast (B₁.val z y) et b.2) =
                  α'.fn y p q hpq m cb₀) (fun _ _ => rfl) _ he.symm _ _
            show koszulSign p • (koszulSign p • α'.fn y p (q + 1 - 1) (by omega) m cb₂) -
                (-(α'.fn y p q hpq m cb₁)) = α'.fn y p q hpq m b
            rw [koszulSign_smul_smul (R := R), hc, sub_neg_eq_add, add_comm,
              ← (α'.fn y p q hpq m).map_add]
            exact congrArg (α'.fn y p q hpq m) (Prod.ext (add_zero b.1) (zero_add b.2)))
          right_inv := fun β =>
            let b1 : DualElem N z B₁ n := β.1
            let b2 : DualElem N z B₂ (n + 1) := β.2
            Prod.ext
              (DualElem.ext' (fun y p q hpq m b => by
                show koszulSign p • (koszulSign p •
                    b1.fn y p (q - 1 + 1) (by omega) m
                      (cochainCast (B₁.val z y) (sub_add_cancel q 1).symm b) -
                    b2.fn y p (q - 1) (by omega) m 0) = b1.fn y p q hpq m b
                rw [map_zero, sub_zero, koszulSign_smul_smul (R := R)]
                have he : q - 1 + 1 = q := sub_add_cancel q 1
                exact (@Eq.rec ℤ q (fun t et => ∀ ht : p + t = -n,
                  b1.fn y p t ht m (cochainCast (B₁.val z y) et b) = b1.fn y p q hpq m b)
                  (fun _ => rfl) _ he.symm _)))
              (DualElem.ext' (fun y p q hpq m b => by
                show -(koszulSign p • b1.fn y p (q + 1) (by omega) m 0 -
                    b2.fn y p q hpq m b) = b2.fn y p q hpq m b
                rw [map_zero, smul_zero, zero_sub, neg_neg])) })
      (fun n α => by
        let α' : DualElem N z (coneBimodule u) (n + 1) := α
        have h1 : koszulSign 1 = -1 := if_neg Int.not_even_one
        have hca : ∀ (t₁ t₂ : ℤ) (et : t₁ = t₂) (γ : DualElem N z (coneBimodule u) t₁)
            (y : Q.Obj) (p q : ℤ) (h₁ : p + q = -t₁) (h₂ : p + q = -t₂)
            (m : (N.val y).obj p) (b : ((coneBimodule u).val z y).obj q),
            (cochainCast (dualityCochain N z (coneBimodule u)) et γ).fn y p q h₂ m b =
              γ.fn y p q h₁ m b := by
          intro t₁ t₂ et; cases et; intro _ _ _ _ _ _ _ _; rfl
        let dα : DualElem N z (coneBimodule u) (n + 1 + 1) :=
          (dualityCochain N z (coneBimodule u)).diff (n + 1) α
        let cdα : DualElem N z (coneBimodule u) (n + 1 + 1) :=
          cochainCast (dualityCochain N z (coneBimodule u)) (add_right_comm n 1 1) dα
        refine Prod.ext
          (DualElem.ext' (fun y p q hpq m b => by
            let bc : (B₁.val z y).obj (q - 1 + 1) :=
              cochainCast (B₁.val z y) (sub_add_cancel q 1).symm b
            let cbc : ((coneBimodule u).val z y).obj (q - 1) := (0, bc)
            let cbd : ((coneBimodule u).val z y).obj (q + 1 - 1) :=
              (0, cochainCast (B₁.val z y) (sub_add_cancel (q + 1) 1).symm
                ((B₁.val z y).diff q b))
            let cub : ((coneBimodule u).val z y).obj q := ((u.app z y).app q b, 0)
            let c₁ : ((coneBimodule u).val z y).obj (q - 1 + 1) :=
              ((u.app z y).app (q - 1 + 1) bc, 0)
            let c₂ : ((coneBimodule u).val z y).obj (q - 1 + 1) :=
              (0, (B₁.val z y).diff (q - 1 + 1) bc)
            let f₁ : ((coneBimodule u).val z y).obj (q - 1 + 1) →ₗ[R] InjCogen.{u} R :=
              α'.fn y p (q - 1 + 1) (by omega) m
            let vA : InjCogen.{u} R :=
              α'.fn y (p + 1) (q - 1) (by omega) ((N.val y).diff p m) cbc
            let vB : InjCogen.{u} R := α'.fn y p (q + 1 - 1) (by omega) m cbd
            let vC : InjCogen.{u} R := α'.fn y p q hpq m cub
            have hca1 : cdα.fn y p (q - 1) (by omega) m cbc =
                dα.fn y p (q - 1) (by omega) m cbc :=
              hca (n + 1 + 1) (n + 1 + 1) (add_right_comm n 1 1) dα
                y p (q - 1) (by omega) (by omega) m cbc
            have harg : ((coneBimodule u).val z y).diff (q - 1) cbc = c₁ - c₂ :=
              Prod.ext ((congrArg (· + (u.app z y).app (q - 1 + 1) bc)
                ((B₂.val z y).diff (q - 1)).map_zero).trans
                ((zero_add _).trans (sub_zero _).symm)) (zero_sub _).symm
            have hd1 : dα.fn y p (q - 1) (by omega) m cbc =
                vA + koszulSign p • (f₁ c₁ - f₁ c₂) :=
              congrArg (fun t => vA + koszulSign p • t)
                ((congrArg f₁ harg).trans (f₁.map_sub c₁ c₂))
            have he : q - 1 + 1 = q := sub_add_cancel q 1
            have hvB : f₁ c₂ = vB :=
              @Eq.rec ℤ q (fun t et => ∀ (s : ℤ) (es : q = s) (es1 : q + 1 = s + 1)
                (ht : p + t = -(n + 1)) (hs : p + s = -(n + 1)),
                α'.fn y p t ht m (0, (B₁.val z y).diff t (cochainCast (B₁.val z y) et b)) =
                  α'.fn y p s hs m (0, cochainCast (B₁.val z y) es1 ((B₁.val z y).diff q b)))
                (fun s es => by cases es; intro _ _ _; rfl)
                (q - 1 + 1) he.symm (q + 1 - 1) (add_sub_cancel_right q 1).symm _ _ _
            have hvC : f₁ c₁ = vC :=
              @Eq.rec ℤ q (fun t et => ∀ ht : p + t = -(n + 1),
                α'.fn y p t ht m ((u.app z y).app t (cochainCast (B₁.val z y) et b), 0) =
                  α'.fn y p q hpq m cub)
                (fun _ => rfl) (q - 1 + 1) he.symm _
            show koszulSign p • (koszulSign 1 • cdα.fn y p (q - 1) (by omega) m cbc) =
              (koszulSign (p + 1) • vA + koszulSign p • (koszulSign p • vB)) + (-vC)
            rw [h1, neg_one_smul, smul_neg, hca1, hd1, hvC, hvB, smul_add,
              koszulSign_smul_smul (R := R), koszulSign_smul_smul (R := R), neg_add, ← neg_smul,
              ← koszulSign_succ, neg_sub, sub_eq_add_neg, ← add_assoc]))
          (DualElem.ext' (fun y p q hpq m b => by
            let cb0 : ((coneBimodule u).val z y).obj q := (b, 0)
            let cdb : ((coneBimodule u).val z y).obj (q + 1) := ((B₂.val z y).diff q b, 0)
            let vA : InjCogen.{u} R := α'.fn y (p + 1) q (by omega) ((N.val y).diff p m) cb0
            let vB : InjCogen.{u} R := α'.fn y p (q + 1) (by omega) m cdb
            have hca2 : cdα.fn y p q (by omega) m cb0 = dα.fn y p q (by omega) m cb0 :=
              hca (n + 1 + 1) (n + 1 + 1) (add_right_comm n 1 1) dα
                y p q (by omega) (by omega) m cb0
            have harg : ((coneBimodule u).val z y).diff q cb0 = cdb :=
              Prod.ext ((congrArg ((B₂.val z y).diff q b + ·)
                ((u.app z y).app (q + 1)).map_zero).trans (add_zero _))
                ((congrArg Neg.neg (((B₁.val z y).diff (q + 1)).map_zero)).trans neg_zero)
            have hd2 : dα.fn y p q (by omega) m cb0 = vA + koszulSign p • vB :=
              congrArg (fun t => vA + koszulSign p • α'.fn y p (q + 1) (by omega) m t) harg
            show -(koszulSign 1 • cdα.fn y p q (by omega) m cb0) =
              -(-vA + koszulSign p • (-vB))
            rw [h1, neg_one_smul, neg_neg, hca2, hd2, smul_neg, neg_add, neg_neg, neg_neg])))
  exact isAcyclic_of_iso e (shift_isAcyclic hcone 1)

private def cohomSetoid {R : Type u} [CommRing R] (C : CochainMod.{u} R) (n : ℤ) :
    Setoid { x : C.obj (n + 1) // C.diff (n + 1) x = 0 } where
  r a b := ∃ y : C.obj n, C.diff n y = a.1 - b.1
  iseqv :=
    { refl := fun a => ⟨0, by rw [map_zero, sub_self]⟩
      symm := fun ⟨y, hy⟩ => ⟨-y, by rw [map_neg, hy, neg_sub]⟩
      trans := fun ⟨y₁, h₁⟩ ⟨y₂, h₂⟩ => ⟨y₁ + y₂, by rw [map_add, h₁, h₂]; abel⟩ }

private def cohomFunctor {R : Type u} [CommRing R] (n : ℤ) :
    CochainMod.{u} R ⥤ Type u where
  obj C := Quotient (cohomSetoid C n)
  map {M N} f := TypeCat.ofHom (Quotient.lift
    (fun a => Quotient.mk (cohomSetoid N n)
      ⟨f.app (n + 1) a.1, by rw [← f.comm (n + 1) a.1, a.2, map_zero]⟩)
    (fun a b h => by
      obtain ⟨y, hy⟩ : ∃ y : M.obj n, M.diff n y = a.1 - b.1 := h
      exact Quotient.sound ⟨f.app n y, by rw [← f.comm n y, hy, map_sub]⟩))
  map_id _ := by ext q; exact Quotient.inductionOn q (fun _ => rfl)
  map_comp _ _ := by ext q; exact Quotient.inductionOn q (fun _ => rfl)

private theorem cohomFunctor_inverts {R : Type u} [CommRing R] (n : ℤ) :
    (cochainQuasiIso R).IsInvertedBy (cohomFunctor.{u} n) := by
  intro M N f hf
  rw [CategoryTheory.isIso_iff_bijective]
  refine ⟨fun (q₁ q₂ : Quotient (cohomSetoid M n)) h => ?_,
    fun (q : Quotient (cohomSetoid N n)) => ?_⟩
  · refine Quotient.inductionOn₂ q₁ q₂ (fun a b h => ?_) h
    obtain ⟨z, hz⟩ : ∃ z : N.obj n, N.diff n z = f.app (n + 1) a.1 - f.app (n + 1) b.1 :=
      Quotient.exact h
    rw [← map_sub] at hz
    obtain ⟨w, hw⟩ := hf.2 n (a.1 - b.1) (by rw [map_sub, a.2, b.2, sub_zero]) ⟨z, hz⟩
    exact Quotient.sound ⟨w, hw⟩
  · refine Quotient.inductionOn q (fun b => ?_)
    obtain ⟨x, z, hx, hxz⟩ := hf.1 n b.1 b.2
    exact ⟨Quotient.mk (cohomSetoid M n) ⟨x, hx⟩,
      Quotient.sound ⟨-z, by rw [map_neg, ← hxz]; abel⟩⟩

private theorem isAcyclic_iff_cohom_subsingleton {R : Type u} [CommRing R]
    (C : CochainMod.{u} R) :
    IsAcyclic C ↔ ∀ n : ℤ, Subsingleton ((cohomFunctor n).obj C) := by
  refine ⟨fun hC n => ⟨fun (q₁ q₂ : Quotient (cohomSetoid C n)) =>
      Quotient.inductionOn₂ q₁ q₂ (fun a b =>
        Quotient.sound (hC n (a.1 - b.1) (by rw [map_sub, a.2, b.2, sub_zero])))⟩,
    fun hs n x hx => ?_⟩
  have hq : (Quotient.mk (cohomSetoid C n) ⟨x, hx⟩ : Quotient (cohomSetoid C n)) =
      Quotient.mk (cohomSetoid C n) ⟨0, map_zero _⟩ := (hs n).elim _ _
  obtain ⟨y, hy⟩ : ∃ y : C.obj n, C.diff n y = x - 0 := Quotient.exact hq
  rw [sub_zero] at hy
  exact ⟨y, hy⟩

private theorem isSmooth_finite_detectors {R : Type u} [CommRing R] {Q : DGCat.{u} R}
    (hQ : IsLocHProj Q) {B : DGBimodule Q} (hB : IsPerfectBimodule Q B) :
    ∃ S : Finset Q.Obj, ∀ M : RightDGMod Q,
      (∀ y ∈ S, IsAcyclic (M.val y)) →
      ∀ z : Q.Obj, IsAcyclic (dualityCochain (cellRes M) z B) := by
  let _ : DecidableEq Q.Obj := Classical.decEq Q.Obj
  have liftDual : ∀ (M : RightDGMod Q) (z : Q.Obj) (n : ℤ),
      ∃ H : ((dgBimodQuasiIso Q).Localization)ᵒᵖ ⥤ Type u,
        ∀ X : DGBimodule Q,
          Nonempty (H.obj (Opposite.op ((dgBimodQuasiIso Q).Q.obj X)) ≅
            (cohomFunctor n).obj (dualityCochain (cellRes M) z X)) := fun M z n => by
    let F : (DGBimodule Q)ᵒᵖ ⥤ Type u := dualityFunctor (cellRes M) z ⋙ cohomFunctor n
    have hF : (dgBimodQuasiIso Q).op.IsInvertedBy F := fun _ _ u hu =>
      cohomFunctor_inverts n _ (duality_cellRes_quasiIso M z hu)
    exact ⟨Localization.lift F hF (dgBimodQuasiIso Q).Q.op,
      fun X => ⟨(Localization.fac F hF (dgBimodQuasiIso Q).Q.op).app (Opposite.op X)⟩⟩
  induction hB with
  | zero => exact ⟨∅, fun M _ z => duality_zero_isAcyclic (cellRes M) z⟩
  | rep y₀ x₀ =>
      refine ⟨{y₀}, fun M hM z => duality_rep_isAcyclic (cellRes M) z y₀ x₀ (hQ z x₀) ?_⟩
      exact isAcyclic_of_quasiIso_left (cellResAug_isQuasiIso M y₀)
        (hM y₀ (Finset.mem_singleton_self y₀))
  | shift k _ ih =>
      obtain ⟨S, hS⟩ := ih
      exact ⟨S, fun M hM z => duality_shift_isAcyclic (cellRes M) z k (hS M hM z)⟩
  | cone u _ _ ih₁ ih₂ =>
      obtain ⟨S₁, hS₁⟩ := ih₁
      obtain ⟨S₂, hS₂⟩ := ih₂
      exact ⟨S₁ ∪ S₂, fun M hM z => duality_cone_isAcyclic (cellRes M) z u
        (hS₁ M (fun y hy => hM y (Finset.mem_union_left S₂ hy)) z)
        (hS₂ M (fun y hy => hM y (Finset.mem_union_right S₁ hy)) z)⟩
  | @ofIso B₁ B₂ _ he ih =>
      obtain ⟨S, hS⟩ := ih
      obtain ⟨e⟩ := he
      refine ⟨S, fun M hM z => (isAcyclic_iff_cohom_subsingleton _).mpr (fun n => ?_)⟩
      have h1 := (isAcyclic_iff_cohom_subsingleton _).mp (hS M hM z) n
      obtain ⟨H, hH⟩ := liftDual M z n
      obtain ⟨e₁⟩ := hH B₁
      obtain ⟨e₂⟩ := hH B₂
      let tot : (cohomFunctor n).obj (dualityCochain (cellRes M) z B₂) ≅
          (cohomFunctor n).obj (dualityCochain (cellRes M) z B₁) :=
        e₂.symm ≪≫ H.mapIso e.op ≪≫ e₁
      exact ⟨fun a b => by
        have hinj : Function.Injective tot.hom := fun x y h => by
          have := congrArg tot.inv h
          have hx : ConcreteCategory.hom tot.inv (ConcreteCategory.hom tot.hom x) = x :=
          ConcreteCategory.congr_hom tot.hom_inv_id x
          have hy : ConcreteCategory.hom tot.inv (ConcreteCategory.hom tot.hom y) = y :=
          ConcreteCategory.congr_hom tot.hom_inv_id y
          rwa [hx, hy] at this
        exact hinj (h1.elim _ _)⟩
  | @retract B₁ B₂ i r hir _ ih =>
      obtain ⟨S, hS⟩ := ih
      refine ⟨S, fun M hM z => (isAcyclic_iff_cohom_subsingleton _).mpr (fun n => ?_)⟩
      have h1 := (isAcyclic_iff_cohom_subsingleton _).mp (hS M hM z) n
      obtain ⟨H, hH⟩ := liftDual M z n
      obtain ⟨e₁⟩ := hH B₁
      obtain ⟨e₂⟩ := hH B₂
      let sec : (cohomFunctor n).obj (dualityCochain (cellRes M) z B₂) ⟶
          (cohomFunctor n).obj (dualityCochain (cellRes M) z B₁) :=
        e₂.inv ≫ H.map r.op ≫ e₁.hom
      let ret : (cohomFunctor n).obj (dualityCochain (cellRes M) z B₁) ⟶
          (cohomFunctor n).obj (dualityCochain (cellRes M) z B₂) :=
        e₁.inv ≫ H.map i.op ≫ e₂.hom
      have hsr : sec ≫ ret = 𝟙 _ := by
        simp only [sec, ret, Category.assoc, Iso.hom_inv_id_assoc]
        rw [← Category.assoc (H.map r.op), ← H.map_comp, ← op_comp, hir, op_id, H.map_id,
          Category.id_comp, Iso.inv_hom_id]
      exact ⟨fun a b => by
        have ha : ConcreteCategory.hom ret (ConcreteCategory.hom sec a) = a :=
          ConcreteCategory.congr_hom hsr a
        have hb : ConcreteCategory.hom ret (ConcreteCategory.hom sec b) = b :=
          ConcreteCategory.congr_hom hsr b
        rw [← ha, ← hb, h1.elim (sec a) (sec b)]⟩

private def yonedaHom {R : Type u} [CommRing R] {T : DGCat.{u} R}
    {M : RightDGMod T} (w : T.Obj) (z : (M.val w).obj 0) (hz : (M.val w).diff 0 z = 0) :
    yonedaMod T w ⟶ M where
  app x :=
    { app := fun n => M.act (zero_add n) z
      comm := fun n g => by
        have hd := M.diff_act (zero_add n) z g
        have h1 : koszulSign 0 = 1 := if_pos Even.zero
        have h0 : M.act ((add_right_comm 0 1 n).trans (congrArg (· + 1) (zero_add n)))
            ((M.val w).diff 0 z) g = 0 := by rw [hz]; exact LinearMap.map_zero₂ _ g
        rw [h0, zero_add, h1, one_smul] at hd
        exact hd.symm }
  comm_act h g f := (M.act_comp (zero_add _) h h (zero_add _) z g f).symm

private def cylYoneda {R : Type u} [CommRing R] (T : DGCat.{u} R) (w : T.Obj) :
    RightDGMod T where
  val x :=
    { obj := fun n => (T.hom x w).obj n × (T.hom x w).obj n × (T.hom x w).obj (n + 1)
      diff := fun n =>
        { toFun := fun t =>
            ((T.hom x w).diff n t.1 - t.2.2,
             (T.hom x w).diff n t.2.1 + t.2.2,
             -(T.hom x w).diff (n + 1) t.2.2)
          map_add' := fun a b => Prod.ext (by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
            (Prod.ext (by simp only [Prod.snd_add, Prod.fst_add, map_add]; abel)
              (by simp only [Prod.snd_add, map_add, neg_add]))
          map_smul' := fun r a => Prod.ext
            (by show (T.hom x w).diff n (r • a.1) - r • a.2.2 =
                  r • ((T.hom x w).diff n a.1 - a.2.2)
                rw [map_smul, smul_sub])
            (Prod.ext
              (by show (T.hom x w).diff n (r • a.2.1) + r • a.2.2 =
                    r • ((T.hom x w).diff n a.2.1 + a.2.2)
                  rw [map_smul, smul_add])
              (by show -(T.hom x w).diff (n + 1) (r • a.2.2) =
                    r • (-(T.hom x w).diff (n + 1) a.2.2)
                  rw [map_smul, smul_neg])) }
      diff_diff := fun n t => Prod.ext
        (by show (T.hom x w).diff (n + 1) ((T.hom x w).diff n t.1 - t.2.2) -
              (-(T.hom x w).diff (n + 1) t.2.2) = 0
            rw [map_sub, (T.hom x w).diff_diff, zero_sub, sub_self])
        (Prod.ext
          (by show (T.hom x w).diff (n + 1) ((T.hom x w).diff n t.2.1 + t.2.2) +
                (-(T.hom x w).diff (n + 1) t.2.2) = 0
              rw [map_add, (T.hom x w).diff_diff, zero_add, add_neg_cancel])
          (by show -(T.hom x w).diff (n + 1 + 1) (-(T.hom x w).diff (n + 1) t.2.2) = 0
              rw [map_neg, (T.hom x w).diff_diff, neg_zero, neg_zero])) }
  act {_ _ p q pq} h :=
    let h1 : (p + 1) + q = pq + 1 := (add_right_comm p 1 q).trans (congrArg (· + 1) h)
    LinearMap.mk₂ R (fun t g => (T.comp h t.1 g, T.comp h t.2.1 g, T.comp h1 t.2.2 g))
      (fun a b g => Prod.ext (LinearMap.map_add₂ _ _ _ g)
        (Prod.ext (LinearMap.map_add₂ _ _ _ g) (LinearMap.map_add₂ _ _ _ g)))
      (fun r a g => Prod.ext (LinearMap.map_smul₂ _ r _ g)
        (Prod.ext (LinearMap.map_smul₂ _ r _ g) (LinearMap.map_smul₂ _ r _ g)))
      (fun _ g₁ g₂ => Prod.ext (map_add _ g₁ g₂) (Prod.ext (map_add _ g₁ g₂) (map_add _ g₁ g₂)))
      (fun r _ g => Prod.ext (map_smul _ r g) (Prod.ext (map_smul _ r g) (map_smul _ r g)))
  act_id x p t := Prod.ext (T.comp_id p t.1)
    (Prod.ext (T.comp_id p t.2.1) (T.comp_id (p + 1) t.2.2))
  act_comp hpq hqr h₁ h₂ t g f := Prod.ext (T.comp_assoc hpq hqr h₁ h₂ t.1 g f)
    (Prod.ext (T.comp_assoc hpq hqr h₁ h₂ t.2.1 g f)
      (T.comp_assoc ((add_right_comm _ 1 _).trans (congrArg (· + 1) hpq)) hqr
        ((add_right_comm _ 1 _).trans (congrArg (· + 1) h₁))
        ((add_right_comm _ 1 _).trans (congrArg (· + 1) h₂)) t.2.2 g f))
  diff_act {x y p q pq} h t g := Prod.ext
    (by show (T.hom x w).diff pq (T.comp h t.1 g) - T.comp _ t.2.2 g =
          T.comp _ ((T.hom y w).diff p t.1 - t.2.2) g +
            koszulSign p • T.comp _ t.1 ((T.hom x y).diff q g)
        rw [T.diff_comp h t.1 g, LinearMap.map_sub₂]; abel)
    (Prod.ext
      (by show (T.hom x w).diff pq (T.comp h t.2.1 g) + T.comp _ t.2.2 g =
            T.comp _ ((T.hom y w).diff p t.2.1 + t.2.2) g +
              koszulSign p • T.comp _ t.2.1 ((T.hom x y).diff q g)
          rw [T.diff_comp h t.2.1 g, LinearMap.map_add₂]; abel)
      (by show -(T.hom x w).diff (pq + 1) (T.comp _ t.2.2 g) =
            T.comp _ (-(T.hom y w).diff (p + 1) t.2.2) g +
              koszulSign p • T.comp _ t.2.2 ((T.hom x y).diff q g)
          rw [T.diff_comp _ t.2.2 g, neg_add, LinearMap.map_neg₂, koszulSign_succ,
            neg_smul, neg_neg]))

private theorem cochainHom_ext {R : Type u} [CommRing R] {M N : CochainMod.{u} R}
    {f g : CochainHom M N} (h : ∀ (n : ℤ) (m : M.obj n), f.app n m = g.app n m) : f = g := by
  cases f; cases g; congr; funext n; exact LinearMap.ext (h n)

private theorem rightDGModHom_ext {R : Type u} [CommRing R] {T : DGCat.{u} R}
    {M N : RightDGMod T} {u v : M ⟶ N}
    (h : ∀ (x : T.Obj) (n : ℤ) (m : (M.val x).obj n), (u.app x).app n m = (v.app x).app n m) :
    u = v := by
  cases u; cases v; congr; funext x; exact cochainHom_ext (h x)

private theorem sigmaMod_ext {R : Type u} [CommRing R] {T : DGCat.{u} R}
    {I : Type u} {A : I → RightDGMod T} {N : RightDGMod T} {u v : sigmaMod A ⟶ N}
    (h : ∀ i : I, sigmaModIncl A i ≫ u = sigmaModIncl A i ≫ v) : u = v :=
  let _ : DecidableEq I := Classical.decEq I
  rightDGModHom_ext (fun x n => DFunLike.congr_fun
    (DirectSum.linearMap_ext R (fun i => LinearMap.ext (fun a =>
      congrArg (fun k : A i ⟶ N => (k.app x).app n a) (h i)))))

private theorem sigmaModIncl_desc {R : Type u} [CommRing R] {T : DGCat.{u} R}
    {I : Type u} {A : I → RightDGMod T} {N : RightDGMod T} (f : ∀ i : I, A i ⟶ N) (i : I) :
    sigmaModIncl A i ≫ sigmaModDesc f = f i :=
  let _ : DecidableEq I := Classical.decEq I
  rightDGModHom_ext (fun x n a =>
    DirectSum.toModule_lof R (M := fun j => ((A j).val x).obj n)
      (N := (N.val x).obj n) (φ := fun j => ((f j).app x).app n) i a)

private theorem sigmaMod_diff_lof {R : Type u} [CommRing R] {T : DGCat.{u} R}
    {I : Type u} (A : I → RightDGMod T) (x : T.Obj) (n : ℤ) (i : I)
    (a : ((A i).val x).obj n) :
    let _ : DecidableEq I := Classical.decEq I
    ((sigmaMod A).val x).diff n (DirectSum.lof R I (fun j => ((A j).val x).obj n) i a) =
      DirectSum.lof R I (fun j => ((A j).val x).obj (n + 1)) i (((A i).val x).diff n a) :=
  (((sigmaModIncl A i).app x).comm n a).symm

private theorem sigmaMod_component_lof {R : Type u} [CommRing R]
    {I : Type u} [DecidableEq I] (M : I → Type u) [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)] (i j : I) (a : M j) :
    DirectSum.component R I M i (DirectSum.lof R I M j a) =
      if h : j = i then h ▸ a else 0 := by
  by_cases h : j = i
  · subst h; rw [dif_pos rfl]; exact DirectSum.component.lof_self R j a
  · rw [dif_neg h]
    exact DFinsupp.single_eq_of_ne (Ne.symm h)

private theorem sigmaMod_diff_comp {R : Type u} [CommRing R] {T : DGCat.{u} R}
    {I : Type u} (A : I → RightDGMod T) (x : T.Obj) (n : ℤ) (i : I)
    (t : ((sigmaMod A).val x).obj n) :
    let _ : DecidableEq I := Classical.decEq I
    DirectSum.component R I (fun j => ((A j).val x).obj (n + 1)) i
        (((sigmaMod A).val x).diff n t) =
      ((A i).val x).diff n (DirectSum.component R I (fun j => ((A j).val x).obj n) i t) := by
  let _ : DecidableEq I := Classical.decEq I
  let M1 : I → Type u := fun j => ((A j).val x).obj (n + 1)
  let M0 : I → Type u := fun j => ((A j).val x).obj n
  let c1 : DirectSum I M1 →ₗ[R] M1 i := DirectSum.component R I M1 i
  let c0 : DirectSum I M0 →ₗ[R] M0 i := DirectSum.component R I M0 i
  have heq : c1.comp (((sigmaMod A).val x).diff n) = (((A i).val x).diff n).comp c0 :=
    DirectSum.linearMap_ext R (fun j => LinearMap.ext (fun a => by
      have hd : ((sigmaMod A).val x).diff n (DirectSum.lof R I M0 j a) =
          DirectSum.lof R I M1 j (((A j).val x).diff n a) := sigmaMod_diff_lof A x n j a
      have e1 : c1 (((sigmaMod A).val x).diff n (DirectSum.lof R I M0 j a)) =
          DirectSum.component R I M1 i (DirectSum.lof R I M1 j (((A j).val x).diff n a)) :=
        congrArg c1 hd
      refine e1.trans ?_
      have eL := sigmaMod_component_lof (R := R) M1 i j (((A j).val x).diff n a)
      have eR := sigmaMod_component_lof (R := R) M0 i j a
      refine eL.trans (Eq.trans ?_ (congrArg (((A i).val x).diff n) eR.symm))
      by_cases h : j = i
      · subst h; rw [dif_pos rfl, dif_pos rfl]
      · simp only [dif_neg h, map_zero]))
  exact DFunLike.congr_fun heq t

private theorem subSigmaIncl_lof {R : Type u} [CommRing R] {T : DGCat.{u} R}
    {J : Type u} (F : J → RightDGMod T) (S : Finset J)
    (x : T.Obj) (n : ℤ) (s : {j : J // j ∈ S}) (v : ((F s.1).val x).obj n) :
    let _ : DecidableEq J := Classical.decEq J
    let _ : DecidableEq {j : J // j ∈ S} := Classical.decEq _
    ((subSigmaIncl F S).app x).app n
        (DirectSum.lof R {j : J // j ∈ S} (fun t => ((F t.1).val x).obj n) s v) =
      DirectSum.lof R J (fun j => ((F j).val x).obj n) s.1 v :=
  let _ : DecidableEq J := Classical.decEq J
  let _ : DecidableEq {j : J // j ∈ S} := Classical.decEq _
  DirectSum.toModule_lof R (M := fun t : {j : J // j ∈ S} => ((F t.1).val x).obj n)
    (N := DirectSum J (fun j => ((F j).val x).obj n))
    (φ := fun t => DirectSum.lof R J (fun j => ((F j).val x).obj n) t.1) s v

private theorem dfinsupp_support_finset {I : Type u} {β : I → Type u}
    [∀ i, AddCommGroup (β i)] (x : DirectSum I β) :
    ∃ S : Finset I, ∀ i : I, i ∉ S → x i = 0 := by
  let _ : DecidableEq I := Classical.decEq I
  let _ : ∀ (i : I) (a : β i), Decidable (a ≠ 0) := fun _ _ => Classical.dec _
  let xf : Π₀ i, β i := x
  refine ⟨xf.support, fun i hi => ?_⟩
  by_contra hne
  exact hi ((DFinsupp.mem_support_toFun xf i).mpr hne)

private theorem genHom_eq_of_coboundary {R : Type u} [CommRing R] {T : DGCat.{u} R}
    {I : Type u} (w : I → T.Obj) {M : RightDGMod T}
    (f g : sigmaMod (fun i : I => yonedaMod T (w i)) ⟶ M)
    (hf : ∀ i : I, ∃ y : (M.val (w i)).obj (-1),
      (M.val (w i)).diff (-1) y =
        ((sigmaModIncl (fun j : I => yonedaMod T (w j)) i ≫ f).app (w i)).app 0 (T.idElem (w i)) -
        ((sigmaModIncl (fun j : I => yonedaMod T (w j)) i ≫ g).app (w i)).app 0 (T.idElem (w i))) :
    (dgModQuasiIso T).Q.map f = (dgModQuasiIso T).Q.map g := by
  let _ : DecidableEq I := Classical.decEq I
  let FY : I → RightDGMod T := fun i => yonedaMod T (w i)
  let FC : I → RightDGMod T := fun i => cylYoneda T (w i)
  let i0s : ∀ i : I, FY i ⟶ FC i := fun i =>
    { app := fun x =>
        { app := fun n =>
            { toFun := fun a => (a, 0, 0)
              map_add' := fun a b => Prod.ext rfl (Prod.ext (add_zero 0).symm (add_zero 0).symm)
              map_smul' := fun r a =>
                Prod.ext rfl (Prod.ext (smul_zero r).symm (smul_zero r).symm) }
          comm := fun n a => Prod.ext (sub_zero _).symm
            (Prod.ext ((add_zero _).trans (map_zero ((T.hom x (w i)).diff n))).symm
              ((congrArg Neg.neg (map_zero ((T.hom x (w i)).diff (n + 1)))).trans neg_zero).symm) }
      comm_act := fun _ _ g => Prod.ext rfl
        (Prod.ext (LinearMap.map_zero₂ _ g).symm (LinearMap.map_zero₂ _ g).symm) }
  let i1s : ∀ i : I, FY i ⟶ FC i := fun i =>
    { app := fun x =>
        { app := fun n =>
            { toFun := fun b => (0, b, 0)
              map_add' := fun a b => Prod.ext (add_zero 0).symm (Prod.ext rfl (add_zero 0).symm)
              map_smul' := fun r a =>
                Prod.ext (smul_zero r).symm (Prod.ext rfl (smul_zero r).symm) }
          comm := fun n b => Prod.ext
            ((sub_zero _).trans (map_zero ((T.hom x (w i)).diff n))).symm
            (Prod.ext (add_zero _).symm
              ((congrArg Neg.neg (map_zero ((T.hom x (w i)).diff (n + 1)))).trans neg_zero).symm) }
      comm_act := fun _ _ g => Prod.ext (LinearMap.map_zero₂ _ g).symm
        (Prod.ext rfl (LinearMap.map_zero₂ _ g).symm) }
  let ps : ∀ i : I, FC i ⟶ FY i := fun i =>
    { app := fun x =>
        { app := fun n =>
            { toFun := fun t => t.1 + t.2.1
              map_add' := fun a b => by
                change (a.1 + b.1) + (a.2.1 + b.2.1) = (a.1 + a.2.1) + (b.1 + b.2.1); abel
              map_smul' := fun r a => (smul_add r a.1 a.2.1).symm }
          comm := fun n t => by
            show ((T.hom x (w i)).diff n t.1 - t.2.2) + ((T.hom x (w i)).diff n t.2.1 + t.2.2) =
              (T.hom x (w i)).diff n (t.1 + t.2.1)
            rw [map_add]; abel }
      comm_act := fun h t g => (LinearMap.map_add₂ (T.comp h) t.1 t.2.1 g).symm }
  let I0 : sigmaMod FY ⟶ sigmaMod FC := sigmaModDesc (fun i => i0s i ≫ sigmaModIncl FC i)
  let I1 : sigmaMod FY ⟶ sigmaMod FC := sigmaModDesc (fun i => i1s i ≫ sigmaModIncl FC i)
  let P : sigmaMod FC ⟶ sigmaMod FY := sigmaModDesc (fun i => ps i ≫ sigmaModIncl FY i)
  have hI0P : I0 ≫ P = 𝟙 _ := sigmaMod_ext (fun i => by
    rw [Category.comp_id, ← Category.assoc, sigmaModIncl_desc, Category.assoc,
      sigmaModIncl_desc, ← Category.assoc]
    have h3 : i0s i ≫ ps i = 𝟙 (FY i) := rightDGModHom_ext (fun _ _ a => add_zero a)
    rw [h3, Category.id_comp])
  have hI1P : I1 ≫ P = 𝟙 _ := sigmaMod_ext (fun i => by
    rw [Category.comp_id, ← Category.assoc, sigmaModIncl_desc, Category.assoc,
      sigmaModIncl_desc, ← Category.assoc]
    have h3 : i1s i ≫ ps i = 𝟙 (FY i) := rightDGModHom_ext (fun _ _ b => zero_add b)
    rw [h3, Category.id_comp])
  have hPqi : dgModQuasiIso T P := by
    intro x
    refine ⟨fun n y hy => ⟨((I0.app x).app (n + 1)) y, 0, ?_, ?_⟩,
      fun n t ht ⟨u, hu⟩ => ?_⟩
    · rw [← (I0.app x).comm, hy, map_zero]
    · rw [map_zero, add_zero]
      exact congrArg (fun k : sigmaMod FY ⟶ sigmaMod FY => (k.app x).app (n + 1) y) hI0P
    · let cFC : ∀ (m : ℤ) (i : I), ((sigmaMod FC).val x).obj m →ₗ[R] ((FC i).val x).obj m :=
        fun m i => DirectSum.component R I (fun j => ((FC j).val x).obj m) i
      let cFY : ∀ (m : ℤ) (i : I), ((sigmaMod FY).val x).obj m →ₗ[R] ((FY i).val x).obj m :=
        fun m i => DirectSum.component R I (fun j => ((FY j).val x).obj m) i
      have hsupp : ∀ i : I, ((FC i).val x).diff (n + 1) (cFC (n + 1) i t) = 0 ∧
          (T.hom x (w i)).diff n (cFY n i u) =
            (cFC (n + 1) i t).1 + (cFC (n + 1) i t).2.1 := fun i => by
        have hdi := (congrArg (cFC (n + 1 + 1) i) ht).symm.trans (sigmaMod_diff_comp FC x (n +
            1) i t)
        rw [map_zero] at hdi
        have hdu := sigmaMod_diff_comp FY x n i u
        rw [hu] at hdu
        have hpi : cFY (n + 1) i ((P.app x).app (n + 1) t) =
            (cFC (n + 1) i t).1 + (cFC (n + 1) i t).2.1 := by
          have heq : (cFY (n + 1) i).comp ((P.app x).app (n + 1)) =
              (((ps i).app x).app (n + 1)).comp (cFC (n + 1) i) :=
            DirectSum.linearMap_ext R (fun j => LinearMap.ext (fun a => by
              have hp : (P.app x).app (n + 1)
                  (DirectSum.lof R I (fun k => ((FC k).val x).obj (n + 1)) j a) =
                  DirectSum.lof R I (fun k => ((FY k).val x).obj (n + 1)) j (a.1 + a.2.1) :=
                congrArg (fun k : FC j ⟶ sigmaMod FY => (k.app x).app (n + 1) a)
                  (sigmaModIncl_desc (fun k => ps k ≫ sigmaModIncl FY k) j)
              refine (congrArg (cFY (n + 1) i) hp).trans ?_
              have eL := sigmaMod_component_lof (R := R)
                (fun k => ((FY k).val x).obj (n + 1)) i j (a.1 + a.2.1)
              have eR := sigmaMod_component_lof (R := R)
                (fun k => ((FC k).val x).obj (n + 1)) i j a
              refine eL.trans (Eq.trans ?_ (congrArg (((ps i).app x).app (n + 1)) eR.symm))
              by_cases hij : j = i
              · subst hij; rw [dif_pos rfl, dif_pos rfl]; rfl
              · simp only [dif_neg hij, map_zero]))
          exact DFunLike.congr_fun heq t
        exact ⟨hdi.symm, hdu.symm.trans hpi⟩
      obtain ⟨St, hSt⟩ := dfinsupp_support_finset (I := I)
        (β := fun j => ((FC j).val x).obj (n + 1)) t
      obtain ⟨Su, _⟩ := dfinsupp_support_finset (I := I)
        (β := fun j => ((FY j).val x).obj n) u
      let S : Finset I := St ∪ Su
      let sol : ((sigmaMod FC).val x).obj n :=
        Finset.sum S (fun i => DirectSum.lof R I (fun j => ((FC j).val x).obj n) i
          (0, cFY n i u, -(cFC (n + 1) i t).1))
      refine ⟨sol, ?_⟩
      have hterm : ∀ i : I, ((FC i).val x).diff n (0, cFY n i u, -(cFC (n + 1) i t).1) =
          cFC (n + 1) i t := fun i => by
        have h1 : (T.hom x (w i)).diff (n + 1) (cFC (n + 1) i t).1 -
            (cFC (n + 1) i t).2.2 = 0 := congrArg Prod.fst (hsupp i).1
        have hc : (cFC (n + 1) i t).2.2 = (T.hom x (w i)).diff (n + 1) (cFC (n + 1) i t).1 :=
          (sub_eq_zero.mp h1).symm
        have hb : (T.hom x (w i)).diff n (cFY n i u) - (cFC (n + 1) i t).1 =
            (cFC (n + 1) i t).2.1 := sub_eq_of_eq_add' (hsupp i).2
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · show (T.hom x (w i)).diff n 0 - (-(cFC (n + 1) i t).1) = (cFC (n + 1) i t).1
          rw [map_zero, zero_sub, neg_neg]
        · show (T.hom x (w i)).diff n (cFY n i u) + (-(cFC (n + 1) i t).1) =
            (cFC (n + 1) i t).2.1
          rw [← sub_eq_add_neg, hb]
        · show -(T.hom x (w i)).diff (n + 1) (-(cFC (n + 1) i t).1) = (cFC (n + 1) i t).2.2
          rw [map_neg, neg_neg, hc]
      have hds : ((sigmaMod FC).val x).diff n sol =
          Finset.sum S (fun i => DirectSum.lof R I (fun j => ((FC j).val x).obj (n + 1)) i
            (cFC (n + 1) i t)) :=
        (map_sum (((sigmaMod FC).val x).diff n) _ S).trans
          (Finset.sum_congr rfl (fun i _ =>
            (sigmaMod_diff_lof FC x n i _).trans (congrArg _ (hterm i))))
      rw [hds]
      apply DFinsupp.ext; intro i
      refine (map_sum (cFC (n + 1) i) _ S).trans ?_
      by_cases hi : i ∈ S
      · rw [Finset.sum_eq_single i
          (fun j _ hji => by
            show DirectSum.component R I _ i (DirectSum.lof R I _ j _) = 0
            rw [sigmaMod_component_lof, dif_neg hji])
          (fun h => (h hi).elim)]
        exact DirectSum.component.lof_self R i _
      · rw [Finset.sum_eq_zero (fun j hj => by
          have hji : j ≠ i := fun e => hi (e ▸ hj)
          show DirectSum.component R I _ i (DirectSum.lof R I _ j _) = 0
          rw [sigmaMod_component_lof, dif_neg hji])]
        exact (hSt i (fun h => hi (Finset.mem_union_left _ h))).symm
  let Hs : ∀ i : I, FC i ⟶ M := fun i =>
    let y := Classical.choose (hf i)
    let zf := ((sigmaModIncl FY i ≫ f).app (w i)).app 0 (T.idElem (w i))
    let zg := ((sigmaModIncl FY i ≫ g).app (w i)).app 0 (T.idElem (w i))
    have hy : (M.val (w i)).diff (-1) y = zf - zg := Classical.choose_spec (hf i)
    have hzf : (M.val (w i)).diff 0 zf = 0 := by
      exact (((sigmaModIncl FY i ≫ f).app (w i)).comm 0 (T.idElem (w i))).symm.trans
        ((congrArg _ (T.id_closed (w i))).trans (map_zero _))
    have hzg : (M.val (w i)).diff 0 zg = 0 := by
      exact (((sigmaModIncl FY i ≫ g).app (w i)).comm 0 (T.idElem (w i))).symm.trans
        ((congrArg _ (T.id_closed (w i))).trans (map_zero _))
    { app := fun x =>
        { app := fun n =>
            { toFun := fun t =>
                M.act (zero_add n) zf t.1 + M.act (zero_add n) zg t.2.1 -
                  M.act (show -1 + (n + 1) = n by omega) y t.2.2
              map_add' := fun a b => by
                change M.act _ zf (a.1 + b.1) + M.act _ zg (a.2.1 + b.2.1) -
                  M.act _ y (a.2.2 + b.2.2) = _
                rw [map_add, map_add, map_add]; abel
              map_smul' := fun r a => by
                change M.act _ zf (r • a.1) + M.act _ zg (r • a.2.1) - M.act _ y (r • a.2.2) =
                  r • (M.act _ zf a.1 + M.act _ zg a.2.1 - M.act _ y a.2.2)
                rw [map_smul, map_smul, map_smul, smul_sub, smul_add] }
          comm := fun n (t : (T.hom x (w i)).obj n × (T.hom x (w i)).obj n × (T.hom x (w i)).obj (n
            + 1)) => by
            show M.act (zero_add (n + 1)) zf ((T.hom x (w i)).diff n t.1 - t.2.2) +
                M.act (zero_add (n + 1)) zg ((T.hom x (w i)).diff n t.2.1 + t.2.2) -
                M.act _ y (-(T.hom x (w i)).diff (n + 1) t.2.2) =
              (M.val x).diff n
                (M.act (zero_add n) zf t.1 + M.act (zero_add n) zg t.2.1 - M.act _ y t.2.2)
            have h0 : koszulSign 0 = 1 := if_pos Even.zero
            have hm1 : koszulSign (-1) = -1 := by
              rw [koszulSign_neg]; exact if_neg Int.not_even_one
            have da1 := M.diff_act (zero_add n) zf t.1
            have da2 := M.diff_act (zero_add n) zg t.2.1
            have da3 := M.diff_act (show -1 + (n + 1) = n by omega) y t.2.2
            rw [hzf, LinearMap.map_zero₂, zero_add, h0, one_smul] at da1
            rw [hzg, LinearMap.map_zero₂, zero_add, h0, one_smul] at da2
            rw [hm1, neg_one_smul] at da3
            have hyt : M.act (show (-1 + 1) + (n + 1) = n + 1 by omega)
                ((M.val (w i)).diff (-1) y) t.2.2 =
                M.act (zero_add (n + 1)) zf t.2.2 - M.act (zero_add (n + 1)) zg t.2.2 := by
              have e : M.act (show (-1 + 1) + (n + 1) = n + 1 by omega)
                  ((M.val (w i)).diff (-1) y) t.2.2 =
                  M.act (zero_add (n + 1)) (zf - zg) t.2.2 := by rw [hy]
              exact e.trans (LinearMap.map_sub₂ (M.act (zero_add (n + 1))) zf zg t.2.2)
            rw [hyt] at da3
            have hlhs : M.act (zero_add (n + 1)) zf ((T.hom x (w i)).diff n t.1 - t.2.2) +
                M.act (zero_add (n + 1)) zg ((T.hom x (w i)).diff n t.2.1 + t.2.2) -
                M.act (show -1 + (n + 1 + 1) = n + 1 by omega) y
                  (-(T.hom x (w i)).diff (n + 1) t.2.2) =
                (M.act (zero_add (n + 1)) zf ((T.hom x (w i)).diff n t.1) -
                  M.act (zero_add (n + 1)) zf t.2.2) +
                (M.act (zero_add (n + 1)) zg ((T.hom x (w i)).diff n t.2.1) +
                  M.act (zero_add (n + 1)) zg t.2.2) -
                (-M.act (show -1 + (n + 1 + 1) = n + 1 by omega) y
                  ((T.hom x (w i)).diff (n + 1) t.2.2)) := by
              rw [map_sub, map_add, map_neg]
            have hrhs : (M.val x).diff n
                (M.act (zero_add n) zf t.1 + M.act (zero_add n) zg t.2.1 -
                  M.act (show -1 + (n + 1) = n by omega) y t.2.2) =
                (M.val x).diff n (M.act (zero_add n) zf t.1) +
                  (M.val x).diff n (M.act (zero_add n) zg t.2.1) -
                  (M.val x).diff n (M.act (show -1 + (n + 1) = n by omega) y t.2.2) := by
              rw [map_sub, map_add]
            rw [hlhs, hrhs, da1, da2, da3]; abel }
      comm_act := fun h t a => by
        show M.act _ zf (T.comp h t.1 a) + M.act _ zg (T.comp h t.2.1 a) -
            M.act _ y (T.comp _ t.2.2 a) =
          M.act h (M.act _ zf t.1 + M.act _ zg t.2.1 - M.act _ y t.2.2) a
        rw [LinearMap.map_sub₂, LinearMap.map_add₂, M.act_comp, M.act_comp, M.act_comp] }
  let H : sigmaMod FC ⟶ M := sigmaModDesc Hs
  have hI0H : I0 ≫ H = f := sigmaMod_ext (fun i => by
    rw [← Category.assoc, sigmaModIncl_desc, Category.assoc, sigmaModIncl_desc]
    refine rightDGModHom_ext (fun x n a => ?_)
    let fi := sigmaModIncl FY i ≫ f
    show M.act (zero_add n) _ a + M.act _ _ 0 - M.act _ _ 0 = (fi.app x).app n a
    rw [map_zero, map_zero, add_zero, sub_zero, ← fi.comm_act (zero_add n) (T.idElem (w i)) a]
    exact congrArg ((fi.app x).app n) (T.id_comp n a))
  have hI1H : I1 ≫ H = g := sigmaMod_ext (fun i => by
    rw [← Category.assoc, sigmaModIncl_desc, Category.assoc, sigmaModIncl_desc]
    refine rightDGModHom_ext (fun x n b => ?_)
    let gi := sigmaModIncl FY i ≫ g
    show M.act _ _ 0 + M.act (zero_add n) _ b - M.act _ _ 0 = (gi.app x).app n b
    rw [map_zero, map_zero, zero_add, sub_zero, ← gi.comm_act (zero_add n) (T.idElem (w i)) b]
    exact congrArg ((gi.app x).app n) (T.id_comp n b))
  have _ : IsIso ((dgModQuasiIso T).Q.map P) :=
    Localization.inverts (dgModQuasiIso T).Q (dgModQuasiIso T) P hPqi
  have hQI : (dgModQuasiIso T).Q.map I0 = (dgModQuasiIso T).Q.map I1 := by
    rw [← cancel_mono ((dgModQuasiIso T).Q.map P), ← Functor.map_comp, ← Functor.map_comp,
      hI0P, hI1P]
  rw [← hI0H, ← hI1H, Functor.map_comp, Functor.map_comp, hQI]

private structure GoodObj {R : Type u} [CommRing R] (T : DGCat.{u} R)
    {I : Type u} (w : I → T.Obj) where
  mod : RightDGMod T

private noncomputable instance goodObjCategory {R : Type u} [CommRing R] (T : DGCat.{u} R)
    {I : Type u} (w : I → T.Obj) : Category (GoodObj T w) where
  Hom A B :=
    let G := sigmaMod (fun i : I => yonedaMod T (w i))
    { φ : (dgModQuasiIso T).Q.obj A.mod ⟶ (dgModQuasiIso T).Q.obj B.mod //
      ∀ f : G ⟶ A.mod, ∃ g : G ⟶ B.mod,
        (dgModQuasiIso T).Q.map f ≫ φ = (dgModQuasiIso T).Q.map g }
  id A := ⟨𝟙 _, fun f => ⟨f, Category.comp_id _⟩⟩
  comp u v := ⟨u.1 ≫ v.1, fun f => by
    obtain ⟨g₁, hg₁⟩ := u.2 f
    obtain ⟨g₂, hg₂⟩ := v.2 g₁
    exact ⟨g₂, by rw [← Category.assoc, hg₁, hg₂]⟩⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

private theorem derivedHom_from_gen_surj {R : Type u} [CommRing R] {T : DGCat.{u} R}
    {I : Type u} (w : I → T.Obj) (N : RightDGMod T)
    (φ : (dgModQuasiIso T).Q.obj (sigmaMod (fun i : I => yonedaMod T (w i))) ⟶
      (dgModQuasiIso T).Q.obj N) :
    ∃ g : sigmaMod (fun i : I => yonedaMod T (w i)) ⟶ N, (dgModQuasiIso T).Q.map g = φ := by
  let _ : DecidableEq I := Classical.decEq I
  let FY : I → RightDGMod T := fun i => yonedaMod T (w i)
  let G := sigmaMod FY
  let W := dgModQuasiIso T
  let F : RightDGMod T ⥤ GoodObj T w :=
    { obj := fun M => ⟨M⟩
      map := fun u => ⟨W.Q.map u, fun f => ⟨f ≫ u, (W.Q.map_comp f u).symm⟩⟩
      map_id := fun M => Subtype.ext (W.Q.map_id M)
      map_comp := fun u v => Subtype.ext (W.Q.map_comp u v) }
  have hF : W.IsInvertedBy F := fun M₁ M₂ u hu => by
    have _ : IsIso (W.Q.map u) := Localization.inverts W.Q W u hu
    have liftBack : ∀ g : G ⟶ M₂, ∃ f : G ⟶ M₁,
        W.Q.map g ≫ inv (W.Q.map u) = W.Q.map f := fun g => by
      have hi : ∀ i : I, ∃ (x : (M₁.val (w i)).obj 0) (y : (M₂.val (w i)).obj (-1)),
          (M₁.val (w i)).diff 0 x = 0 ∧
            (u.app (w i)).app 0 x -
              ((sigmaModIncl FY i ≫ g).app (w i)).app 0 (T.idElem (w i)) =
              (M₂.val (w i)).diff (-1) y := fun i => by
        let zi := ((sigmaModIncl FY i ≫ g).app (w i)).app 0 (T.idElem (w i))
        have hzi : (M₂.val (w i)).diff 0 zi = 0 := by
          have hc := ((sigmaModIncl FY i ≫ g).app (w i)).comm 0 (T.idElem (w i))
          have hid : ((FY i).val (w i)).diff 0 (T.idElem (w i)) = 0 := T.id_closed (w i)
          rw [← hc, hid, map_zero]
        have he : (-1 : ℤ) + 1 = 0 := neg_add_cancel 1
        obtain ⟨x₀, y₀, hx₀, hxy₀⟩ := (hu (w i)).1 (-1)
          (cochainCast (M₂.val (w i)) he.symm zi) (by rw [cochainCast_apply_diff, hzi, map_zero])
        refine ⟨cochainCast (M₁.val (w i)) he x₀, -y₀,
          by rw [cochainCast_apply_diff, hx₀, map_zero], ?_⟩
        have h1 := congrArg (cochainCast (M₂.val (w i)) he) hxy₀
        rw [map_add, cochainCast_trans, cochainCast_self] at h1
        have h2 : cochainCast (M₂.val (w i)) he ((u.app (w i)).app (-1 + 1) x₀) =
            (u.app (w i)).app 0 (cochainCast (M₁.val (w i)) he x₀) :=
          @Eq.rec ℤ (-1 + 1) (fun t et => cochainCast (M₂.val (w i)) et
            ((u.app (w i)).app (-1 + 1) x₀) =
            (u.app (w i)).app t (cochainCast (M₁.val (w i)) et x₀)) rfl 0 he
        let dy : (M₂.val (w i)).obj 0 :=
          cochainCast (M₂.val (w i)) he ((M₂.val (w i)).diff (-1) y₀)
        have h1' : (u.app (w i)).app 0 (cochainCast (M₁.val (w i)) he x₀) + dy = zi :=
          (congrArg (· + dy) h2.symm).trans h1
        have hsub : (u.app (w i)).app 0 (cochainCast (M₁.val (w i)) he x₀) - zi = -dy := by
          rw [← h1']; abel
        exact hsub.trans (map_neg ((M₂.val (w i)).diff (-1)) y₀).symm
      let f : G ⟶ M₁ := sigmaModDesc (fun i =>
        yonedaHom (w i) (Classical.choose (hi i)) (Classical.choose_spec (Classical.choose_spec (hi
          i))).1)
      have hfu : W.Q.map (f ≫ u) = W.Q.map g :=
        genHom_eq_of_coboundary w (f ≫ u) g (fun i => by
          obtain ⟨y, _, hxy⟩ := Classical.choose_spec (hi i)
          refine ⟨y, hxy.symm.trans ?_⟩
          congr 1
          have e1 : ((sigmaModIncl FY i ≫ f).app (w i)).app 0 (T.idElem (w i)) =
              M₁.act (zero_add 0) (Classical.choose (hi i)) (T.idElem (w i)) :=
            congrArg (fun k : FY i ⟶ M₁ => (k.app (w i)).app 0 (T.idElem (w i)))
              (sigmaModIncl_desc _ i)
          show (u.app (w i)).app 0 (Classical.choose (hi i)) =
            (u.app (w i)).app 0 (((sigmaModIncl FY i ≫ f).app (w i)).app 0 (T.idElem (w i)))
          rw [e1, M₁.act_id])
      refine ⟨f, ?_⟩
      rw [← hfu, W.Q.map_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    exact ⟨⟨⟨inv (W.Q.map u), liftBack⟩,
      Subtype.ext (IsIso.hom_inv_id _), Subtype.ext (IsIso.inv_hom_id _)⟩⟩
  let L : W.Localization ⥤ GoodObj T w := Localization.lift F hF W.Q
  let eL : ∀ M, L.obj (W.Q.obj M) ≅ ⟨M⟩ := fun M => (Localization.fac F hF W.Q).app M
  let mor : (⟨G⟩ : GoodObj T w) ⟶ ⟨N⟩ := (eL G).inv ≫ L.map φ ≫ (eL N).hom
  have hmor : mor.1 = φ := by
    let U : GoodObj T w ⥤ W.Localization :=
      { obj := fun A => W.Q.obj A.mod
        map := fun α => α.1
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    let nat : L ⋙ U ≅ 𝟭 W.Localization :=
      Localization.liftNatIso W.Q W (W.Q ⋙ L ⋙ U) (W.Q ⋙ 𝟭 W.Localization)
        (L ⋙ U) (𝟭 W.Localization)
        (NatIso.ofComponents (fun M => U.mapIso (eL M)) (fun u => by
          have hn := (Localization.fac F hF W.Q).hom.naturality u
          exact congrArg Subtype.val hn))
    have hnat := nat.hom.naturality φ
    have heG : nat.hom.app (W.Q.obj G) = ((eL G).hom).1 := by
      refine (Localization.liftNatTrans_app W.Q W (W.Q ⋙ L ⋙ U) (W.Q ⋙ 𝟭 W.Localization)
        (L ⋙ U) (𝟭 W.Localization) _ G).trans ?_
      exact (Category.id_comp _).trans (Category.comp_id _)
    have heN : nat.hom.app (W.Q.obj N) = ((eL N).hom).1 := by
      refine (Localization.liftNatTrans_app W.Q W (W.Q ⋙ L ⋙ U) (W.Q ⋙ 𝟭 W.Localization)
        (L ⋙ U) (𝟭 W.Localization) _ N).trans ?_
      exact (Category.id_comp _).trans (Category.comp_id _)
    have hinvG : ((eL G).inv).1 ≫ ((eL G).hom).1 = 𝟙 (W.Q.obj G) :=
      congrArg Subtype.val (eL G).inv_hom_id
    show ((eL G).inv).1 ≫ (L.map φ).1 ≫ ((eL N).hom).1 = φ
    change (L.map φ).1 ≫ nat.hom.app (W.Q.obj N) = nat.hom.app (W.Q.obj G) ≫ φ at hnat
    rw [heG, heN] at hnat
    rw [hnat, ← Category.assoc, hinvG, Category.id_comp]
  obtain ⟨g, hg⟩ := mor.2 (𝟙 G)
  refine ⟨g, hg.symm.trans ?_⟩
  rw [W.Q.map_id, Category.id_comp, hmor]

private theorem finite_yoneda_isCompactObj {R : Type u} [CommRing R] (T : DGCat.{u} R)
    {I : Type u} [Finite I] (w : I → T.Obj) :
    IsCompactObj T (sigmaMod (fun i : I => yonedaMod T (w i))) := by
  let _ : DecidableEq I := Classical.decEq I
  let _ : Fintype I := Fintype.ofFinite I
  let FY : I → RightDGMod T := fun i => yonedaMod T (w i)
  intro J F φ
  let _ : DecidableEq J := Classical.decEq J
  obtain ⟨g, rfl⟩ := derivedHom_from_gen_surj w (sigmaMod F) φ
  let zi : ∀ i : I, ((sigmaMod F).val (w i)).obj 0 :=
    fun i => ((sigmaModIncl FY i ≫ g).app (w i)).app 0 (T.idElem (w i))
  let _ : ∀ (j : J) (x : T.Obj) (n : ℤ) (a : ((F j).val x).obj n), Decidable (a ≠ 0) :=
    fun _ _ _ _ => Classical.dec _
  have hsup : ∀ i : I, ∃ Si : Finset J, ∀ j : J, j ∉ Si →
      DirectSum.component R J (fun k => ((F k).val (w i)).obj 0) j (zi i) = 0 :=
    fun i => dfinsupp_support_finset (I := J) (β := fun k => ((F k).val (w i)).obj 0) (zi i)
  let S : Finset J := Finset.univ.biUnion (fun i : I => Classical.choose (hsup i))
  let _ : DecidableEq {j : J // j ∈ S} := Classical.decEq _
  let FS : {j : J // j ∈ S} → RightDGMod T := fun s => F s.1
  let ziS : ∀ i : I, ((sigmaMod FS).val (w i)).obj 0 := fun i =>
    Finset.sum S.attach (fun s =>
      DirectSum.lof R {j : J // j ∈ S} (fun t =>
        ((F t.1).val (w i)).obj 0) s (DirectSum.component R J (fun j =>
          ((F j).val (w i)).obj 0) s.1 (zi i)))
  have hincl : ∀ i : I, ((subSigmaIncl F S).app (w i)).app 0 (ziS i) = zi i := fun i => by
    have hsum : ((subSigmaIncl F S).app (w i)).app 0 (ziS i) =
        Finset.sum S.attach (fun s => DirectSum.lof R J (fun j => ((F j).val (w i)).obj 0) s.1
          (DirectSum.component R J (fun j => ((F j).val (w i)).obj 0) s.1 (zi i))) :=
      (map_sum (((subSigmaIncl F S).app (w i)).app 0) _ S.attach).trans
        (Finset.sum_congr rfl (fun s _ => subSigmaIncl_lof F S (w i) 0 s _))
    rw [hsum]
    apply DFinsupp.ext; intro j
    let cj := DirectSum.component R J (fun k => ((F k).val (w i)).obj 0) j
    change cj (Finset.sum S.attach _) = cj (zi i)
    rw [map_sum]
    by_cases hj : j ∈ S
    · rw [Finset.sum_eq_single (⟨j, hj⟩ : {k : J // k ∈ S})
        (fun s _ hs => by
          have hne : s.1 ≠ j := fun e => hs (Subtype.ext e)
          show DirectSum.component R J _ j (DirectSum.lof R J _ s.1 _) = 0
          rw [sigmaMod_component_lof, dif_neg hne])
        (fun h => (h (Finset.mem_attach S ⟨j, hj⟩)).elim)]
      exact DirectSum.component.lof_self R j _
    · rw [Finset.sum_eq_zero (fun s _ => by
        have hne : s.1 ≠ j := fun e => hj (e ▸ s.2)
        show DirectSum.component R J _ j (DirectSum.lof R J _ s.1 _) = 0
        rw [sigmaMod_component_lof, dif_neg hne])]
      exact (Classical.choose_spec (hsup i) j
        (fun h => hj (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩))).symm
  have hinclInj : ∀ (x : T.Obj) (n : ℤ),
      Function.Injective (((subSigmaIncl F S).app x).app n) := fun x n a b h => by
    apply DFinsupp.ext; intro s
    let L1 : ((sigmaMod FS).val x).obj n →ₗ[R] ((F s.1).val x).obj n :=
      (DirectSum.component R J (fun j => ((F j).val x).obj n) s.1).comp
        (((subSigmaIncl F S).app x).app n)
    let L2 : ((sigmaMod FS).val x).obj n →ₗ[R] ((F s.1).val x).obj n :=
      DirectSum.component R {j : J // j ∈ S} (fun t => ((F t.1).val x).obj n) s
    have heq : L1 = L2 := DirectSum.linearMap_ext R (fun t => LinearMap.ext (fun v => by
      refine (congrArg (DirectSum.component R J (fun j => ((F j).val x).obj n) s.1)
        (subSigmaIncl_lof F S x n t v)).trans ?_
      refine (sigmaMod_component_lof (R := R) (fun j => ((F j).val x).obj n) s.1 t.1 v).trans
        (Eq.trans ?_ (sigmaMod_component_lof (R := R)
          (fun k : {j : J // j ∈ S} => ((F k.1).val x).obj n) s t v).symm)
      by_cases hts : t = s
      · subst hts; rw [dif_pos rfl, dif_pos rfl]
      · have hne : t.1 ≠ s.1 := fun e => hts (Subtype.ext e)
        rw [dif_neg hne, dif_neg hts]))
    exact (DFunLike.congr_fun heq a).symm.trans
      ((congrArg (DirectSum.component R J _ s.1) h).trans (DFunLike.congr_fun heq b))
  have hziS : ∀ i : I, ((sigmaMod FS).val (w i)).diff 0 (ziS i) = 0 := fun i =>
    hinclInj (w i) (0 + 1) (by
      rw [map_zero]
      refine (((subSigmaIncl F S).app (w i)).comm 0 (ziS i)).trans ?_
      rw [hincl i]
      have hc := ((sigmaModIncl FY i ≫ g).app (w i)).comm 0 (T.idElem (w i))
      have hid : ((FY i).val (w i)).diff 0 (T.idElem (w i)) = 0 := T.id_closed (w i)
      exact (hc.symm.trans (congrArg _ hid)).trans (map_zero _))
  let g₀ : sigmaMod FY ⟶ sigmaMod FS := sigmaModDesc (fun i => yonedaHom (w i) (ziS i) (hziS i))
  have hg₀ : g₀ ≫ subSigmaIncl F S = g := sigmaMod_ext (fun i => by
    rw [← Category.assoc, sigmaModIncl_desc]
    refine rightDGModHom_ext (fun x n a => ?_)
    show ((subSigmaIncl F S).app x).app n ((sigmaMod FS).act (zero_add n) (ziS i) a) =
      ((sigmaModIncl FY i ≫ g).app x).app n a
    refine ((subSigmaIncl F S).comm_act (zero_add n) (ziS i) a).trans ?_
    rw [hincl i]
    exact ((sigmaModIncl FY i ≫ g).comm_act (zero_add n) (T.idElem (w i)) a).symm.trans
      (congrArg (((sigmaModIncl FY i ≫ g).app x).app n) (T.id_comp n a)))
  exact ⟨S, (dgModQuasiIso T).Q.map g₀, by rw [← Functor.map_comp, hg₀]⟩

private def resDGMod {R : Type u} [CommRing R] {Q T : DGCat.{u} R}
    (p : Q ⟶ T) (M : RightDGMod T) : RightDGMod Q where
  val y := M.val (p.onObj y)
  act {x y a b ab} h :=
    LinearMap.flip ((LinearMap.flip (M.act h)).comp ((p.onHom x y).app b))
  act_id x a m := by
    show M.act (add_zero a) m ((p.onHom x x).app 0 (Q.idElem x)) = m
    rw [p.map_id, M.act_id]
  act_comp hpq hqr h₁ h₂ m g f := by
    show M.act h₁ (M.act hpq m ((p.onHom _ _).app _ g)) ((p.onHom _ _).app _ f) =
      M.act h₂ m ((p.onHom _ _).app _ (Q.comp hqr g f))
    rw [p.map_comp hqr g f, M.act_comp hpq hqr h₁ h₂]
  diff_act h m f := by
    show (M.val _).diff _ (M.act h m ((p.onHom _ _).app _ f)) =
      M.act _ ((M.val _).diff _ m) ((p.onHom _ _).app _ f) +
        koszulSign _ • M.act _ m ((p.onHom _ _).app _ ((Q.hom _ _).diff _ f))
    rw [(p.onHom _ _).comm, M.diff_act h]

private theorem isAcyclic_of_h0Iso {R : Type u} [CommRing R] {T : DGCat.{u} R}
    (M : RightDGMod T) {x y : T.Obj} (hxy : IsH0Iso T x y) (hx : IsAcyclic (M.val x)) :
    IsAcyclic (M.val y) := by
  obtain ⟨u, v, _, h₂, hu, hv, _, hh₂⟩ := hxy
  intro n m hm
  have hmu : (M.val x).diff (n + 1) (M.act (add_zero (n + 1)) m u) = 0 := by
    rw [M.diff_act (add_zero (n + 1)) m u, hm, hu, LinearMap.map_zero₂, map_zero,
      smul_zero, add_zero]
  obtain ⟨w, hw⟩ := hx n _ hmu
  have hmv : M.act (add_zero (n + 1)) (M.act (add_zero (n + 1)) m u) v =
      m + M.act (add_zero (n + 1)) m ((T.hom y y).diff (-1) h₂) := by
    rw [M.act_comp (add_zero (n + 1)) (zero_add 0) (add_zero (n + 1)) (add_zero (n + 1)),
      ← sub_eq_iff_eq_add']
    have hid := M.act_id y (n + 1) m
    exact (congrArg (M.act (add_zero (n + 1)) m _ - ·) hid.symm).trans
      ((map_sub (M.act (add_zero (n + 1)) m) _ _).symm.trans (congrArg _ hh₂))
  have hdh : (M.val y).diff n (M.act (show (n + 1) + (-1) = n by omega) m h₂) =
      koszulSign (n + 1) • M.act (add_zero (n + 1)) m ((T.hom y y).diff (-1) h₂) := by
    rw [M.diff_act _ m h₂, hm, LinearMap.map_zero₂, zero_add]
  refine ⟨M.act (add_zero n) w v -
      koszulSign (n + 1) • M.act (show (n + 1) + (-1) = n by omega) m h₂, ?_⟩
  rw [map_sub, M.diff_act (add_zero n) w v, hv, map_zero, smul_zero, add_zero,
    map_zsmul, hdh, koszulSign_smul_smul (R := R)]
  have heq : M.act (add_zero (n + 1)) ((M.val x).diff n w) v =
      M.act (add_zero (n + 1)) (M.act (add_zero (n + 1)) m u) v := by rw [hw]
  exact (congrArg (· - _) heq).trans ((congrArg (· - _) hmv).trans (add_sub_cancel_right _ _))

private theorem isSmooth_hasCompactGenerator {R : Type u} [CommRing R]
    {T : DGCat.{u} R} (hT : IsSmooth T) : HasCompactGenerator T := by
  obtain ⟨Q, p, hQ, hp, hdiag⟩ := hT
  obtain ⟨S, hS⟩ := isSmooth_finite_detectors hQ hdiag
  let I : Type u := { y : Q.Obj // y ∈ S }
  let _ : DecidableEq I := Classical.decEq I
  let w : I → T.Obj := fun i => p.onObj i.1
  let FY : I → RightDGMod T := fun i => yonedaMod T (w i)
  let G : RightDGMod T := sigmaMod FY
  refine ⟨G, finite_yoneda_isCompactObj T w, fun M hzero x => ?_⟩
  have hacycS : ∀ y ∈ S, IsAcyclic (M.val (p.onObj y)) := by
    intro y hy n m hm
    let i₀ : I := ⟨y, hy⟩
    let k : ℤ := n + 1
    let mk0 : ((shiftMod M k).val (w i₀)).obj 0 :=
      cochainCast (M.val (w i₀)) (zero_add k).symm m
    have hmk0 : ((shiftMod M k).val (w i₀)).diff 0 mk0 = 0 := by
      show koszulSign k • cochainCast (M.val (w i₀)) _
        ((M.val (w i₀)).diff (0 + k) mk0) = 0
      rw [cochainCast_apply_diff, hm, map_zero, map_zero, smul_zero]
    let fFun : ∀ i : I, FY i ⟶ shiftMod M k := fun i =>
      if hi : i = i₀ then hi ▸ yonedaHom (w i₀) mk0 hmk0
      else RightDGModHom.zero (FY i) (shiftMod M k)
    let f : G ⟶ shiftMod M k := sigmaModDesc fFun
    have hQf : (dgModQuasiIso T).Q.map f =
        (dgModQuasiIso T).Q.map (RightDGModHom.zero G (shiftMod M k)) :=
      hzero k ((dgModQuasiIso T).Q.map f)
    let evF : RightDGMod T ⥤ Type u :=
      { obj := fun N => (cohomFunctor (-1)).obj (N.val (w i₀))
        map := fun u => (cohomFunctor (-1)).map (u.app (w i₀))
        map_id := fun N => (cohomFunctor (-1)).map_id (N.val (w i₀))
        map_comp := fun u v => (cohomFunctor (-1)).map_comp (u.app (w i₀)) (v.app (w i₀)) }
    have hevF : (dgModQuasiIso T).IsInvertedBy evF := fun _ _ u hu =>
      cohomFunctor_inverts (-1) _ (hu (w i₀))
    let Lev : (dgModQuasiIso T).Localization ⥤ Type u :=
      Localization.lift evF hevF (dgModQuasiIso T).Q
    let facEv := Localization.fac evF hevF (dgModQuasiIso T).Q
    have hmap : evF.map f = evF.map (RightDGModHom.zero G (shiftMod M k)) := by
      have n1 := facEv.hom.naturality f
      have n2 := facEv.hom.naturality (RightDGModHom.zero G (shiftMod M k))
      have eq1 : facEv.hom.app G ≫ evF.map f =
          facEv.hom.app G ≫ evF.map (RightDGModHom.zero G (shiftMod M k)) := by
        rw [← n1, ← n2]; exact congrArg (fun t => Lev.map t ≫ facEv.hom.app (shiftMod M k)) hQf
      rwa [cancel_epi (facEv.hom.app G)] at eq1
    let gId0 : (G.val (w i₀)).obj 0 :=
      DirectSum.lof R I (fun j => ((FY j).val (w i₀)).obj 0) i₀ (T.idElem (w i₀))
    have hgId0 : (G.val (w i₀)).diff 0 gId0 = 0 :=
      (sigmaMod_diff_lof FY (w i₀) 0 i₀ (T.idElem (w i₀))).trans
        ((congrArg _ (T.id_closed (w i₀))).trans (map_zero _))
    let gId : (G.val (w i₀)).obj (-1 + 1) := gId0
    have hgId : (G.val (w i₀)).diff (-1 + 1) gId = 0 := hgId0
    have hq := ConcreteCategory.congr_hom hmap
      (Quotient.mk (cohomSetoid (G.val (w i₀)) (-1)) ⟨gId, hgId⟩)
    obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ((shiftMod M k).val (w i₀)).obj (-1),
        ((shiftMod M k).val (w i₀)).diff (-1) z₀ =
          (f.app (w i₀)).app (-1 + 1) gId -
            ((RightDGModHom.zero G (shiftMod M k)).app (w i₀)).app (-1 + 1) gId :=
      Quotient.exact hq
    have hval : (f.app (w i₀)).app 0 gId0 = mk0 := by
      have hf0 := congrArg (fun fn : FY i₀ ⟶ shiftMod M k =>
          (fn.app (w i₀)).app 0 (T.idElem (w i₀))) (sigmaModIncl_desc fFun i₀)
      change (f.app (w i₀)).app 0 gId0 = _ at hf0
      have hfi : fFun i₀ = yonedaHom (w i₀) mk0 hmk0 := dif_pos rfl
      exact hf0.trans ((congrArg (fun fn : FY i₀ ⟶ shiftMod M k =>
        (fn.app (w i₀)).app 0 (T.idElem (w i₀))) hfi).trans
        ((shiftMod M k).act_id (w i₀) 0 mk0))
    have hz1 : ((shiftMod M k).val (w i₀)).diff (-1) z₀ = mk0 :=
      hz₀.trans ((sub_zero ((f.app (w i₀)).app 0 gId0)).trans hval)
    have he2 : (-1 : ℤ) + k = n := by omega
    let z₀' : (M.val (w i₀)).obj (-1 + k) := z₀
    refine ⟨koszulSign k • cochainCast (M.val (w i₀)) he2 z₀', ?_⟩
    refine (map_zsmul ((M.val (w i₀)).diff n) (koszulSign k) _).trans ?_
    rw [cochainCast_apply_diff (M.val (w i₀)) he2 z₀']
    change koszulSign k • cochainCast (M.val (w i₀)) (add_right_comm (-1) k 1)
        ((M.val (w i₀)).diff (-1 + k) z₀) =
      cochainCast (M.val (w i₀)) (zero_add k).symm m at hz1
    have hfin := congrArg (cochainCast (M.val (w i₀)) (zero_add k)) hz1
    simp only [map_zsmul, cochainCast_trans, cochainCast_self] at hfin
    exact hfin
  have hacycQ : ∀ y : Q.Obj, IsAcyclic (M.val (p.onObj y)) := fun y =>
    isAcyclic_of_quasiIso_right (cellResAug_isQuasiIso (resDGMod p M) y)
      (duality_diag_imp_acyclic (cellRes (resDGMod p M)) y
        (hS (resDGMod p M) hacycS y))
  obtain ⟨y, hy⟩ := hp.2 x
  exact isAcyclic_of_h0Iso M hy (hacycQ y)

end SmoothCompactGen

section DisproofAssembly

open CategoryTheory CategoryTheory.Limits OMA.S_mo_457472

private noncomputable def baseChangeFunctor {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) : DGCat.{u} R ⥤ DGCat.{u} S where
  obj := baseChange φ
  map := baseChangeMap φ
  map_id Q :=
    let _ : Algebra R S := RingHom.toAlgebra φ
    by
      change DGFunctor.mk _ _ _ _ = DGFunctor.mk _ _ _ _
      congr; funext (x : Q.Obj) (y : Q.Obj)
      exact (baseChangeCochainFunctor φ).map_id (Q.hom x y)
  map_comp F G :=
    let _ : Algebra R S := RingHom.toAlgebra φ
    by
      change DGFunctor.mk _ _ _ _ = DGFunctor.mk _ _ _ _
      congr; funext (x : _) (y : _)
      exact (baseChangeCochainFunctor φ).map_comp (F.onHom x y) (G.onHom (F.onObj x) (F.onObj y))

private noncomputable def flatDerivedBaseChange {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (hflat : @Module.Flat R S _ _ (RingHom.toAlgebra φ).toModule) :
    DerivedBaseChange.{u} φ :=
  let G : DGCat.{u} R ⥤ HoDGCat.{u} S := baseChangeFunctor φ ⋙ (quasiEquiv S).Q
  have hG : (quasiEquiv R).IsInvertedBy G := fun _ _ F hF =>
    Localization.inverts (quasiEquiv S).Q (quasiEquiv S) _
      (flat_baseChange_quasiEquiv φ hflat hF)
  let fac := Localization.fac G hG (quasiEquiv R).Q
  { functor := Localization.lift G hG (quasiEquiv R).Q
    map_sp := fun T ⟨⟨Q, p, hQ, hp, hdiag⟩, hloc, _⟩ => by
      have hsm : IsSmooth (baseChange φ Q) := flat_baseChange_isSmooth_hproj φ hflat hQ hdiag
      have hlp : IsLocallyProper (baseChange φ Q) :=
        flat_baseChange_isLocallyProper φ hflat (isLocallyProper_of_quasiEquiv p hp hloc)
      have _ : IsIso ((quasiEquiv R).Q.map p) :=
        Localization.inverts (quasiEquiv R).Q (quasiEquiv R) p hp
      exact ⟨baseChange φ Q, ⟨hsm, hlp, isSmooth_hasCompactGenerator hsm⟩,
        ⟨(Localization.lift G hG (quasiEquiv R).Q).mapIso (asIso ((quasiEquiv R).Q.map p)).symm ≪≫
          fac.app Q⟩⟩
    app := fun Q _ => fac.app Q
    naturality := fun _ _ F => fac.hom.naturality F }

private theorem baseChangeId_isIso {R : Type u} [CommRing R] {φ : R →+* R}
    (hφ : φ = RingHom.id R) (Q : DGCat.{u} R) : IsIso (baseChangeId hφ Q) := by
  subst hφ
  let invF : Q ⟶ baseChange (RingHom.id R) Q :=
    { onObj := id
      onHom := fun x y =>
        { app := fun n => (TensorProduct.lid R ((Q.hom x y).obj n)).symm.toLinearMap
          comm := fun _ _ => rfl }
      map_id := fun _ => rfl
      map_comp := fun h g f => by
        show (1 : R) ⊗ₜ[R] Q.comp h g f = ((1 : R) * 1) ⊗ₜ[R] Q.comp h g f
        rw [mul_one] }
  refine ⟨⟨invF, ?_, ?_⟩⟩
  · change DGFunctor.mk _ _ _ _ = DGFunctor.mk _ _ _ _
    congr; funext x y; change CochainHom.mk _ _ = CochainHom.mk _ _
    congr; funext n; apply LinearMap.ext; intro u
    exact (TensorProduct.lid R ((Q.hom x y).obj n)).symm_apply_apply u
  · change DGFunctor.mk _ _ _ _ = DGFunctor.mk _ _ _ _
    congr; funext x y; change CochainHom.mk _ _ = CochainHom.mk _ _
    congr; funext n; apply LinearMap.ext; intro u
    exact (TensorProduct.lid R ((Q.hom x y).obj n)).apply_symm_apply u

private theorem baseChangeComp_isIso {R S₁ S₂ : Type u} [CommRing R] [CommRing S₁] [CommRing S₂]
    {φ₁ : R →+* S₁} {φ₂ : S₁ →+* S₂} {φ₁₂ : R →+* S₂} (hφ : φ₂.comp φ₁ = φ₁₂)
    (Q : DGCat.{u} R) : IsIso (baseChangeComp hφ Q) := by
  subst hφ
  let _ : Algebra R S₁ := RingHom.toAlgebra φ₁
  let _ : Algebra S₁ S₂ := RingHom.toAlgebra φ₂
  let _ : Algebra R S₂ := RingHom.toAlgebra (φ₂.comp φ₁)
  let _ : IsScalarTower R S₁ S₂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let eqv : ∀ (x y : Q.Obj) (n : ℤ),
      TensorProduct S₁ S₂ (TensorProduct R S₁ ((Q.hom x y).obj n)) ≃ₗ[S₂]
        TensorProduct R S₂ ((Q.hom x y).obj n) := fun x y n =>
    TensorProduct.AlgebraTensorModule.cancelBaseChange R S₁ S₂ S₂ ((Q.hom x y).obj n)
  let invF : baseChange (φ₂.comp φ₁) Q ⟶ baseChange φ₂ (baseChange φ₁ Q) :=
    { onObj := id
      onHom := fun (x y : Q.Obj) =>
        { app := fun n => (eqv x y n).symm.toLinearMap
          comm := fun n u => (eqv x y (n + 1)).injective
            (((eqv x y (n + 1)).apply_symm_apply _).trans
              ((congrArg (((baseChange (φ₂.comp φ₁) Q).hom x y).diff n)
                ((eqv x y n).apply_symm_apply u)).symm.trans
                (((baseChangeCompStd φ₁ φ₂ Q).onHom x y).comm n ((eqv x y n).symm u)).symm)) }
      map_id := fun (x : Q.Obj) => (eqv x x 0).injective
        (((eqv x x 0).apply_symm_apply _).trans ((baseChangeCompStd φ₁ φ₂ Q).map_id x).symm)
      map_comp := fun {x y z : Q.Obj} {p q pq} h g f => (eqv x z pq).injective
        (((eqv x z pq).apply_symm_apply _).trans
          ((congrArg₂ (fun a b => (baseChange (φ₂.comp φ₁) Q).comp h a b)
            ((eqv y z p).apply_symm_apply g).symm ((eqv x y q).apply_symm_apply f).symm).trans
            ((baseChangeCompStd φ₁ φ₂ Q).map_comp h
              ((eqv y z p).symm g) ((eqv x y q).symm f)).symm)) }
  refine ⟨⟨invF, ?_, ?_⟩⟩
  · change DGFunctor.mk _ _ _ _ = DGFunctor.mk _ _ _ _
    congr; funext x y; change CochainHom.mk _ _ = CochainHom.mk _ _
    congr; funext n; apply LinearMap.ext; intro u
    exact (eqv x y n).symm_apply_apply u
  · change DGFunctor.mk _ _ _ _ = DGFunctor.mk _ _ _ _
    congr; funext x y; change CochainHom.mk _ _ = CochainHom.mk _ _
    congr; funext n; apply LinearMap.ext; intro u
    exact (eqv x y n).apply_symm_apply u

private theorem baseChangeId_natural {R : Type u} [CommRing R]
    {φ : R →+* R} (hφ : φ = RingHom.id R) {Q₁ Q₂ : DGCat.{u} R} (F : Q₁ ⟶ Q₂) :
    baseChangeMap φ F ≫ baseChangeId hφ Q₂ = baseChangeId hφ Q₁ ≫ F := by
  subst hφ
  change DGFunctor.mk _ _ _ _ = DGFunctor.mk _ _ _ _
  congr; funext x y; change CochainHom.mk _ _ = CochainHom.mk _ _
  congr; funext n; apply LinearMap.ext
  let _ : Algebra R R := Algebra.id R
  exact tmul_eq1
    (((baseChangeId rfl Q₂).onHom (F.onObj x) (F.onObj y)).app n ∘ₗ ((baseChangeMap (RingHom.id R)
      F).onHom x y).app n)
    ((F.onHom x y).app n ∘ₗ ((baseChangeId rfl Q₁).onHom x y).app n)
    (fun r m => (map_smul ((F.onHom x y).app n) r m).symm)

private theorem baseChangeComp_natural {R S₁ S₂ : Type u} [CommRing R] [CommRing S₁] [CommRing S₂]
    {φ₁ : R →+* S₁} {φ₂ : S₁ →+* S₂} {φ₁₂ : R →+* S₂} (hφ : φ₂.comp φ₁ = φ₁₂)
    {Q₁ Q₂ : DGCat.{u} R} (F : Q₁ ⟶ Q₂) :
    baseChangeMap φ₂ (baseChangeMap φ₁ F) ≫ baseChangeComp hφ Q₂ =
      baseChangeComp hφ Q₁ ≫ baseChangeMap φ₁₂ F := by
  subst hφ
  let _ : Algebra R S₁ := RingHom.toAlgebra φ₁
  let _ : Algebra S₁ S₂ := RingHom.toAlgebra φ₂
  let _ : Algebra R S₂ := RingHom.toAlgebra (φ₂.comp φ₁)
  change DGFunctor.mk _ _ _ _ = DGFunctor.mk _ _ _ _
  congr; funext x y; change CochainHom.mk _ _ = CochainHom.mk _ _
  congr; funext n; apply LinearMap.ext
  let L : TensorProduct S₁ S₂ (TensorProduct R S₁ ((Q₁.hom x y).obj n)) →ₗ[S₂]
      TensorProduct R S₂ ((Q₂.hom (F.onObj x) (F.onObj y)).obj n) :=
    ((baseChangeComp (φ₁ := φ₁) (φ₂ := φ₂) rfl Q₂).onHom (F.onObj x) (F.onObj y)).app n ∘ₗ
      ((baseChangeMap φ₂ (baseChangeMap φ₁ F)).onHom x y).app n
  let K : TensorProduct S₁ S₂ (TensorProduct R S₁ ((Q₁.hom x y).obj n)) →ₗ[S₂]
      TensorProduct R S₂ ((Q₂.hom (F.onObj x) (F.onObj y)).obj n) :=
    ((baseChangeMap (φ₂.comp φ₁) F).onHom x y).app n ∘ₗ
      ((baseChangeComp rfl Q₁).onHom x y).app n
  exact tmul_eq1 L K (fun s₂ w => TensorProduct.induction_on w
    (by
      have hz : (s₂ ⊗ₜ[S₁] (0 : TensorProduct R S₁ ((Q₁.hom x y).obj n))) = 0 :=
        TensorProduct.tmul_zero _ s₂
      rw [hz, L.map_zero, K.map_zero])
    (fun _ _ => rfl)
    (fun a b ha hb => by
      have hadd : (s₂ ⊗ₜ[S₁] (a + b)) = s₂ ⊗ₜ[S₁] a + s₂ ⊗ₜ[S₁] b :=
        TensorProduct.tmul_add s₂ a b
      rw [hadd, L.map_add, K.map_add, ha, hb]))

private theorem baseChange_left_unit {R S : Type u} [CommRing R] [CommRing S]
    {ι : R →+* R} {φ φ' : R →+* S} (hι : ι = RingHom.id R) (hcomp : φ.comp ι = φ')
    (hφ : φ = φ') (Q : DGCat.{u} R) :
    baseChangeComp hcomp Q =
      baseChangeMap φ (baseChangeId hι Q) ≫
        (show baseChange φ Q ⟶ baseChange φ' Q from hφ ▸ 𝟙 (baseChange φ Q)) := by
  subst hι; subst hφ
  let _ : Algebra R R := Algebra.id R
  let _ : Algebra R S := RingHom.toAlgebra φ
  change DGFunctor.mk _ _ _ _ = DGFunctor.mk _ _ _ _
  congr; funext x y; change CochainHom.mk _ _ = CochainHom.mk _ _
  congr; funext n; apply LinearMap.ext
  let A := (Q.hom x y).obj n
  let L : TensorProduct R S (TensorProduct R R A) →ₗ[S] TensorProduct R S A :=
    ((baseChangeComp hcomp Q).onHom x y).app n
  let K : TensorProduct R S (TensorProduct R R A) →ₗ[S] TensorProduct R S A :=
    ((baseChangeMap φ (baseChangeId rfl Q) ≫ 𝟙 (baseChange φ Q)).onHom x y).app n
  exact tmul_eq1 L K (fun s w => TensorProduct.induction_on w
    (by
      have hz : (s ⊗ₜ[R] (0 : TensorProduct R R A)) = 0 := TensorProduct.tmul_zero _ s
      rw [hz, L.map_zero, K.map_zero])
    (fun r m => by
      show (φ r * s) ⊗ₜ[R] m = s ⊗ₜ[R] (r • m)
      rw [← TensorProduct.smul_tmul r s m, Algebra.smul_def]; rfl)
    (fun a b ha hb => by
      have hadd : (s ⊗ₜ[R] (a + b)) = s ⊗ₜ[R] a + s ⊗ₜ[R] b := TensorProduct.tmul_add s a b
      rw [hadd, L.map_add, K.map_add, ha, hb]))

private theorem baseChange_right_unit {R S : Type u} [CommRing R] [CommRing S]
    {φ φ' : R →+* S} {ι : S →+* S} (hι : ι = RingHom.id S) (hcomp : ι.comp φ = φ')
    (hφ : φ = φ') (Q : DGCat.{u} R) :
    baseChangeComp hcomp Q =
      baseChangeId hι (baseChange φ Q) ≫
        (show baseChange φ Q ⟶ baseChange φ' Q from hφ ▸ 𝟙 (baseChange φ Q)) := by
  subst hι; subst hφ
  let _ : Algebra R S := RingHom.toAlgebra φ
  let _ : Algebra S S := Algebra.id S
  change DGFunctor.mk _ _ _ _ = DGFunctor.mk _ _ _ _
  congr; funext x y; change CochainHom.mk _ _ = CochainHom.mk _ _
  congr; funext n; apply LinearMap.ext
  let A := (Q.hom x y).obj n
  let L : TensorProduct S S (TensorProduct R S A) →ₗ[S] TensorProduct R S A :=
    ((baseChangeComp hcomp Q).onHom x y).app n
  let K : TensorProduct S S (TensorProduct R S A) →ₗ[S] TensorProduct R S A :=
    ((baseChangeId rfl (baseChange φ Q) ≫ 𝟙 (baseChange φ Q)).onHom x y).app n
  exact tmul_eq1 L K (fun s₂ w => TensorProduct.induction_on w
    (by
      have hz : (s₂ ⊗ₜ[S] (0 : TensorProduct R S A)) = 0 := TensorProduct.tmul_zero _ s₂
      rw [hz, L.map_zero, K.map_zero])
    (fun s₁ m => by
      show (s₁ * s₂) ⊗ₜ[R] m = (s₂ * s₁) ⊗ₜ[R] m
      rw [mul_comm])
    (fun a b ha hb => by
      have hadd : (s₂ ⊗ₜ[S] (a + b)) = s₂ ⊗ₜ[S] a + s₂ ⊗ₜ[S] b := TensorProduct.tmul_add s₂ a b
      rw [hadd, L.map_add, K.map_add, ha, hb]))

private theorem baseChange_pentagon {R₀ R₁ R₂ R₃ : Type u}
    [CommRing R₀] [CommRing R₁] [CommRing R₂] [CommRing R₃]
    {φ₁ : R₀ →+* R₁} {φ₂ : R₁ →+* R₂} {φ₃ : R₂ →+* R₃}
    {φ₁₂ : R₀ →+* R₂} {φ₂₃ : R₁ →+* R₃} {φ₁₂₃ : R₀ →+* R₃}
    (h₁₂ : φ₂.comp φ₁ = φ₁₂) (h₂₃ : φ₃.comp φ₂ = φ₂₃)
    (hL : φ₃.comp φ₁₂ = φ₁₂₃) (hR : φ₂₃.comp φ₁ = φ₁₂₃) (Q : DGCat.{u} R₀) :
    baseChangeMap φ₃ (baseChangeComp h₁₂ Q) ≫ baseChangeComp hL Q =
      baseChangeComp h₂₃ (baseChange φ₁ Q) ≫ baseChangeComp hR Q := by
  subst h₁₂; subst h₂₃; subst hL
  let _ : Algebra R₀ R₁ := RingHom.toAlgebra φ₁
  let _ : Algebra R₁ R₂ := RingHom.toAlgebra φ₂
  let _ : Algebra R₂ R₃ := RingHom.toAlgebra φ₃
  let _ : Algebra R₀ R₂ := RingHom.toAlgebra (φ₂.comp φ₁)
  let _ : Algebra R₁ R₃ := RingHom.toAlgebra (φ₃.comp φ₂)
  let _ : Algebra R₀ R₃ := RingHom.toAlgebra (φ₃.comp (φ₂.comp φ₁))
  change DGFunctor.mk _ _ _ _ = DGFunctor.mk _ _ _ _
  congr; funext x y; change CochainHom.mk _ _ = CochainHom.mk _ _
  congr; funext n; apply LinearMap.ext
  let A := (Q.hom x y).obj n
  let L : TensorProduct R₂ R₃ (TensorProduct R₁ R₂ (TensorProduct R₀ R₁ A)) →ₗ[R₃]
      TensorProduct R₀ R₃ A :=
    ((baseChangeComp rfl Q).onHom x y).app n ∘ₗ
      ((baseChangeMap φ₃ (baseChangeComp rfl Q)).onHom x y).app n
  let K : TensorProduct R₂ R₃ (TensorProduct R₁ R₂ (TensorProduct R₀ R₁ A)) →ₗ[R₃]
      TensorProduct R₀ R₃ A :=
    ((baseChangeComp hR Q).onHom x y).app n ∘ₗ
      ((baseChangeComp rfl (baseChange φ₁ Q)).onHom x y).app n
  exact tmul_eq1 L K (fun s₃ w₂ => TensorProduct.induction_on w₂
    (by
      have hz : (s₃ ⊗ₜ[R₂] (0 : TensorProduct R₁ R₂ (TensorProduct R₀ R₁ A))) = 0 :=
        TensorProduct.tmul_zero _ s₃
      rw [hz, L.map_zero, K.map_zero])
    (fun s₂ w₁ => TensorProduct.induction_on w₁
      (by
        have hz1 : (s₂ ⊗ₜ[R₁] (0 : TensorProduct R₀ R₁ A)) = 0 := TensorProduct.tmul_zero _ s₂
        have hz2 : (s₃ ⊗ₜ[R₂] (0 : TensorProduct R₁ R₂ (TensorProduct R₀ R₁ A))) = 0 :=
          TensorProduct.tmul_zero _ s₃
        rw [hz1, hz2, L.map_zero, K.map_zero])
      (fun s₁ m => by
        show (φ₃ (φ₂ s₁ * s₂) * s₃) ⊗ₜ[R₀] m = (φ₃ (φ₂ s₁) * (φ₃ s₂ * s₃)) ⊗ₜ[R₀] m
        rw [map_mul, mul_assoc])
      (fun a b ha hb => by
        have ha1 : (s₂ ⊗ₜ[R₁] (a + b)) = s₂ ⊗ₜ[R₁] a + s₂ ⊗ₜ[R₁] b :=
          TensorProduct.tmul_add s₂ a b
        have ha2 : (s₃ ⊗ₜ[R₂] (s₂ ⊗ₜ[R₁] a + s₂ ⊗ₜ[R₁] b)) =
            s₃ ⊗ₜ[R₂] (s₂ ⊗ₜ[R₁] a) + s₃ ⊗ₜ[R₂] (s₂ ⊗ₜ[R₁] b) :=
          TensorProduct.tmul_add s₃ _ _
        rw [ha1, ha2, L.map_add, K.map_add, ha, hb]))
    (fun a b ha hb => by
      have ha2 : (s₃ ⊗ₜ[R₂] (a + b)) = s₃ ⊗ₜ[R₂] a + s₃ ⊗ₜ[R₂] b :=
        TensorProduct.tmul_add s₃ a b
      rw [ha2, L.map_add, K.map_add, ha, hb]))

private theorem stageFlat {i j : NatIdx.{v}} (u : i ⟶ j) :
    @Module.Flat (ringDiagram.{u, v, w}.obj i) (ringDiagram.{u, v, w}.obj j) _ _
      (RingHom.toAlgebra (ringDiagram.{u, v, w}.map u).hom).toModule :=
  stageHom_flat.{u} u.down.down

private theorem colimFlat (i : NatIdx.{v}) :
    @Module.Flat (ringDiagram.{u, v, w}.obj i) ringCocone.{u, v, w}.pt _ _
      (RingHom.toAlgebra (ringCocone.{u, v, w}.ι.app i).hom).toModule :=
  toLimitHom_flat.{u} i.val

private noncomputable def flatStep {i j : NatIdx.{v}}
    (u : i ⟶ j) : DerivedBaseChange.{u} (ringDiagram.{u, v, w}.map u).hom :=
  flatDerivedBaseChange (ringDiagram.{u, v, w}.map u).hom (stageFlat.{u, v, w} u)

private noncomputable def flatToColim (i : NatIdx.{v}) :
    DerivedBaseChange.{u} (ringCocone.{u, v, w}.ι.app i).hom :=
  flatDerivedBaseChange (ringCocone.{u, v, w}.ι.app i).hom (colimFlat.{u, v, w} i)

private noncomputable def flatFac {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (hφ : @Module.Flat R S _ _ (RingHom.toAlgebra φ).toModule) :
    (quasiEquiv R).Q ⋙ (flatDerivedBaseChange φ hφ).functor ≅
      baseChangeFunctor φ ⋙ (quasiEquiv S).Q :=
  Localization.fac (baseChangeFunctor φ ⋙ (quasiEquiv S).Q)
    (fun _ _ _ hF => Localization.inverts (quasiEquiv S).Q (quasiEquiv S) _
      (flat_baseChange_quasiEquiv φ hφ hF)) (quasiEquiv R).Q

private noncomputable def flatMkStepId (i : NatIdx.{v}) :
    (flatStep.{u, v, w} (𝟙 i)).functor ≅ 𝟭 (HoDGCat.{u} (ringDiagram.{u, v, w}.obj i)) :=
  let K := ringDiagram.{u, v, w}
  let Wi := quasiEquiv (K.obj i)
  let hφ : (K.map (𝟙 i)).hom = RingHom.id (K.obj i) := congrArg CommRingCat.Hom.hom (K.map_id i)
  let fi := flatFac (K.map (𝟙 i)).hom (stageFlat.{u, v, w} (𝟙 i))
  Localization.liftNatIso Wi.Q Wi
    (Wi.Q ⋙ (flatStep.{u, v, w} (𝟙 i)).functor) (Wi.Q ⋙ 𝟭 _)
    (flatStep.{u, v, w} (𝟙 i)).functor (𝟭 _)
    (NatIso.ofComponents
      (fun Q => fi.app Q ≪≫ Wi.Q.mapIso (@asIso _ _ _ _ _ (baseChangeId_isIso hφ Q)))
      (fun {Q₁ Q₂} F =>
        let hn := fi.hom.naturality F
        let hbc : Wi.Q.map (baseChangeMap (K.map (𝟙 i)).hom F) ≫ Wi.Q.map (baseChangeId hφ Q₂) =
            Wi.Q.map (baseChangeId hφ Q₁) ≫ Wi.Q.map F :=
          (Wi.Q.map_comp _ _).symm.trans
            ((congrArg Wi.Q.map (baseChangeId_natural hφ F)).trans (Wi.Q.map_comp _ _))
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) hbc).trans (Category.assoc _ _ _).symm)))))

private noncomputable def flatMkCompIso {R S₁ S₂ : Type u} [CommRing R] [CommRing S₁] [CommRing S₂]
    {φ₁ : R →+* S₁} {φ₂ : S₁ →+* S₂} {φ₁₂ : R →+* S₂}
    (h₁ : @Module.Flat R S₁ _ _ (RingHom.toAlgebra φ₁).toModule)
    (h₂ : @Module.Flat S₁ S₂ _ _ (RingHom.toAlgebra φ₂).toModule)
    (h₁₂ : @Module.Flat R S₂ _ _ (RingHom.toAlgebra φ₁₂).toModule)
    (hφ : φ₂.comp φ₁ = φ₁₂) :
    (flatDerivedBaseChange φ₁ h₁).functor ⋙ (flatDerivedBaseChange φ₂ h₂).functor ≅
      (flatDerivedBaseChange φ₁₂ h₁₂).functor :=
  let WR := quasiEquiv R
  let WS₁ := quasiEquiv S₁
  let WS₂ := quasiEquiv S₂
  let D₁ := flatDerivedBaseChange φ₁ h₁
  let D₂ := flatDerivedBaseChange φ₂ h₂
  let D₁₂ := flatDerivedBaseChange φ₁₂ h₁₂
  let f₁ := flatFac φ₁ h₁
  let f₂ := flatFac φ₂ h₂
  let f₁₂ := flatFac φ₁₂ h₁₂
  Localization.liftNatIso WR.Q WR
    (WR.Q ⋙ (D₁.functor ⋙ D₂.functor)) (WR.Q ⋙ D₁₂.functor)
    (D₁.functor ⋙ D₂.functor) D₁₂.functor
    (NatIso.ofComponents
      (fun Q =>
        D₂.functor.mapIso (f₁.app Q) ≪≫ f₂.app (baseChange φ₁ Q) ≪≫
          WS₂.Q.mapIso (@asIso _ _ _ _ _ (baseChangeComp_isIso hφ Q)) ≪≫ (f₁₂.app Q).symm)
      (fun {Q₁ Q₂} F =>
        let g₁ : D₁.functor.obj (WR.Q.obj Q₁) ⟶ WS₁.Q.obj (baseChange φ₁ Q₁) := f₁.hom.app Q₁
        let g₂ : D₁.functor.obj (WR.Q.obj Q₂) ⟶ WS₁.Q.obj (baseChange φ₁ Q₂) := f₁.hom.app Q₂
        let a₁ := D₂.functor.map g₁
        let a₂ : D₂.functor.obj (WS₁.Q.obj (baseChange φ₁ Q₁)) ⟶
          WS₂.Q.obj (baseChange φ₂ (baseChange φ₁ Q₁)) := f₂.hom.app (baseChange φ₁ Q₁)
        let a₃ := WS₂.Q.map (baseChangeComp hφ Q₁)
        let a₄ : WS₂.Q.obj (baseChange φ₁₂ Q₁) ⟶ D₁₂.functor.obj (WR.Q.obj Q₁) := f₁₂.inv.app Q₁
        let b₁ := D₂.functor.map g₂
        let b₂ : D₂.functor.obj (WS₁.Q.obj (baseChange φ₁ Q₂)) ⟶
          WS₂.Q.obj (baseChange φ₂ (baseChange φ₁ Q₂)) := f₂.hom.app (baseChange φ₁ Q₂)
        let b₃ := WS₂.Q.map (baseChangeComp hφ Q₂)
        let b₄ : WS₂.Q.obj (baseChange φ₁₂ Q₂) ⟶ D₁₂.functor.obj (WR.Q.obj Q₂) := f₁₂.inv.app Q₂
        let m₀ := D₂.functor.map (D₁.functor.map (WR.Q.map F))
        let m₁ := D₂.functor.map (WS₁.Q.map (baseChangeMap φ₁ F))
        let m₂ := WS₂.Q.map (baseChangeMap φ₂ (baseChangeMap φ₁ F))
        let m₃ := WS₂.Q.map (baseChangeMap φ₁₂ F)
        let m₄ := D₁₂.functor.map (WR.Q.map F)
        let n₁ : m₀ ≫ b₁ = a₁ ≫ m₁ :=
          (D₂.functor.map_comp (D₁.functor.map (WR.Q.map F)) g₂).symm.trans
            ((congrArg D₂.functor.map (f₁.hom.naturality F)).trans
              (D₂.functor.map_comp g₁ (WS₁.Q.map (baseChangeMap φ₁ F))))
        let n₂ : m₁ ≫ b₂ = a₂ ≫ m₂ := f₂.hom.naturality (baseChangeMap φ₁ F)
        let n₃ : m₂ ≫ b₃ = a₃ ≫ m₃ :=
          (WS₂.Q.map_comp _ _).symm.trans
            ((congrArg WS₂.Q.map (baseChangeComp_natural hφ F)).trans (WS₂.Q.map_comp _ _))
        let n₄ : m₃ ≫ b₄ = a₄ ≫ m₄ := f₁₂.inv.naturality F
        let t₃ : m₂ ≫ b₃ ≫ b₄ = a₃ ≫ a₄ ≫ m₄ :=
          (Category.assoc m₂ b₃ b₄).symm.trans ((congrArg (· ≫ b₄) n₃).trans
            ((Category.assoc a₃ m₃ b₄).trans (congrArg (a₃ ≫ ·) n₄)))
        let t₂ : m₁ ≫ b₂ ≫ b₃ ≫ b₄ = a₂ ≫ a₃ ≫ a₄ ≫ m₄ :=
          (Category.assoc m₁ b₂ (b₃ ≫ b₄)).symm.trans ((congrArg (· ≫ (b₃ ≫ b₄)) n₂).trans
            ((Category.assoc a₂ m₂ (b₃ ≫ b₄)).trans (congrArg (a₂ ≫ ·) t₃)))
        let t₁ : m₀ ≫ b₁ ≫ b₂ ≫ b₃ ≫ b₄ = a₁ ≫ a₂ ≫ a₃ ≫ a₄ ≫ m₄ :=
          (Category.assoc m₀ b₁ (b₂ ≫ b₃ ≫ b₄)).symm.trans
            ((congrArg (· ≫ (b₂ ≫ b₃ ≫ b₄)) n₁).trans
              ((Category.assoc a₁ m₁ (b₂ ≫ b₃ ≫ b₄)).trans (congrArg (a₁ ≫ ·) t₂)))
        let eR : a₁ ≫ a₂ ≫ a₃ ≫ a₄ ≫ m₄ = (a₁ ≫ a₂ ≫ a₃ ≫ a₄) ≫ m₄ :=
          ((Category.assoc a₁ (a₂ ≫ a₃ ≫ a₄) m₄).trans (congrArg (a₁ ≫ ·)
            ((Category.assoc a₂ (a₃ ≫ a₄) m₄).trans
              (congrArg (a₂ ≫ ·) (Category.assoc a₃ a₄ m₄))))).symm
        t₁.trans eR))

private theorem flatMkStepId_app (i : NatIdx.{v})
    (Q : DGCat.{u} (ringDiagram.{u, v, w}.obj i)) :
    (flatMkStepId.{u, v, w} i).hom.app ((quasiEquiv (ringDiagram.{u, v, w}.obj i)).Q.obj Q) =
      (flatFac (ringDiagram.{u, v, w}.map (𝟙 i)).hom (stageFlat.{u, v, w} (𝟙 i))).hom.app Q ≫
        (quasiEquiv (ringDiagram.{u, v, w}.obj i)).Q.map
          (baseChangeId (congrArg CommRingCat.Hom.hom (ringDiagram.{u, v, w}.map_id i)) Q) :=
  let Wi := quasiEquiv (ringDiagram.{u, v, w}.obj i)
  (Localization.liftNatTrans_app Wi.Q Wi
    (Wi.Q ⋙ (flatStep.{u, v, w} (𝟙 i)).functor) (Wi.Q ⋙ 𝟭 _)
    (flatStep.{u, v, w} (𝟙 i)).functor (𝟭 _) _ Q).trans
      ((Category.id_comp _).trans (Category.comp_id _))

private theorem flatMkCompIso_app {R S₁ S₂ : Type u} [CommRing R] [CommRing S₁] [CommRing S₂]
    {φ₁ : R →+* S₁} {φ₂ : S₁ →+* S₂} {φ₁₂ : R →+* S₂}
    (h₁ : @Module.Flat R S₁ _ _ (RingHom.toAlgebra φ₁).toModule)
    (h₂ : @Module.Flat S₁ S₂ _ _ (RingHom.toAlgebra φ₂).toModule)
    (h₁₂ : @Module.Flat R S₂ _ _ (RingHom.toAlgebra φ₁₂).toModule)
    (hφ : φ₂.comp φ₁ = φ₁₂) (Q : DGCat.{u} R) :
    (flatMkCompIso h₁ h₂ h₁₂ hφ).hom.app ((quasiEquiv R).Q.obj Q) =
      (flatDerivedBaseChange φ₂ h₂).functor.map ((flatFac φ₁ h₁).hom.app Q) ≫
        (flatFac φ₂ h₂).hom.app (baseChange φ₁ Q) ≫
          (quasiEquiv S₂).Q.map (baseChangeComp hφ Q) ≫ (flatFac φ₁₂ h₁₂).inv.app Q :=
  (Localization.liftNatTrans_app (quasiEquiv R).Q (quasiEquiv R)
    ((quasiEquiv R).Q ⋙ ((flatDerivedBaseChange φ₁ h₁).functor ⋙
      (flatDerivedBaseChange φ₂ h₂).functor))
    ((quasiEquiv R).Q ⋙ (flatDerivedBaseChange φ₁₂ h₁₂).functor)
    ((flatDerivedBaseChange φ₁ h₁).functor ⋙ (flatDerivedBaseChange φ₂ h₂).functor)
    (flatDerivedBaseChange φ₁₂ h₁₂).functor _ Q).trans
      ((Category.id_comp _).trans (Category.comp_id _))

private theorem flatFun_nat {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (hφ : @Module.Flat R S _ _ (RingHom.toAlgebra φ).toModule)
    {Q₁ Q₂ : DGCat.{u} R} (F : Q₁ ⟶ Q₂) :
    (flatDerivedBaseChange φ hφ).functor.map ((quasiEquiv R).Q.map F) =
      (flatFac φ hφ).hom.app Q₁ ≫ (quasiEquiv S).Q.map (baseChangeMap φ F) ≫
        (flatFac φ hφ).inv.app Q₂ :=
  let ff := flatFac φ hφ
  let hn : (flatDerivedBaseChange φ hφ).functor.map ((quasiEquiv R).Q.map F) ≫ ff.hom.app Q₂ =
    ff.hom.app Q₁ ≫ (quasiEquiv S).Q.map (baseChangeMap φ F) := ff.hom.naturality F
  (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) (Iso.hom_inv_id_app ff Q₂).symm).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ff.inv.app Q₂) hn).trans (Category.assoc _ _ _))))

private theorem flatCancelIso {R : Type u} [CommRing R] {a b x : HoDGCat.{u} R}
    (e : a ≅ b) (k : b ⟶ x) : e.inv ≫ e.hom ≫ k = k :=
  ((Category.assoc e.inv e.hom k).symm.trans
    (congrArg (· ≫ k) e.inv_hom_id)).trans (Category.id_comp k)

private theorem flatCancelMap {R S : Type u} [CommRing R] [CommRing S]
    (G : HoDGCat.{u} R ⥤ HoDGCat.{u} S) {a b : HoDGCat.{u} R} (e : a ≅ b)
    {x : HoDGCat.{u} S} (k : G.obj b ⟶ x) :
    G.map e.inv ≫ G.map e.hom ≫ k = k :=
  ((Category.assoc (G.map e.inv) (G.map e.hom) k).symm.trans (congrArg (· ≫ k)
    ((G.map_comp e.inv e.hom).symm.trans
      ((congrArg G.map e.inv_hom_id).trans (G.map_id b))))).trans
    (Category.id_comp k)

private theorem flatComp3Assoc {R : Type u} [CommRing R] {x₀ x₁ x₂ x₃ x₄ : HoDGCat.{u} R}
    (a₁ : x₀ ⟶ x₁) (a₂ : x₁ ⟶ x₂) (a₃ : x₂ ⟶ x₃) (b : x₃ ⟶ x₄) :
    (a₁ ≫ a₂ ≫ a₃) ≫ b = a₁ ≫ a₂ ≫ a₃ ≫ b :=
  (Category.assoc a₁ (a₂ ≫ a₃) b).trans (congrArg (a₁ ≫ ·) (Category.assoc a₂ a₃ b))

private theorem flatComp4Assoc {R : Type u} [CommRing R] {x₀ x₁ x₂ x₃ x₄ x₅ : HoDGCat.{u} R}
    (a₁ : x₀ ⟶ x₁) (a₂ : x₁ ⟶ x₂) (a₃ : x₂ ⟶ x₃) (a₄ : x₃ ⟶ x₄) (b : x₄ ⟶ x₅) :
    (a₁ ≫ a₂ ≫ a₃ ≫ a₄) ≫ b = a₁ ≫ a₂ ≫ a₃ ≫ a₄ ≫ b :=
  (Category.assoc a₁ (a₂ ≫ a₃ ≫ a₄) b).trans
    (congrArg (a₁ ≫ ·) (flatComp3Assoc a₂ a₃ a₄ b))

private theorem flatMapComp4 {R S : Type u} [CommRing R] [CommRing S]
    (G : HoDGCat.{u} R ⥤ HoDGCat.{u} S) {x₀ x₁ x₂ x₃ x₄ : HoDGCat.{u} R}
    (a₁ : x₀ ⟶ x₁) (a₂ : x₁ ⟶ x₂) (a₃ : x₂ ⟶ x₃) (a₄ : x₃ ⟶ x₄) :
    G.map (a₁ ≫ a₂ ≫ a₃ ≫ a₄) = G.map a₁ ≫ G.map a₂ ≫ G.map a₃ ≫ G.map a₄ :=
  (G.map_comp a₁ (a₂ ≫ a₃ ≫ a₄)).trans (congrArg (G.map a₁ ≫ ·)
    ((G.map_comp a₂ (a₃ ≫ a₄)).trans (congrArg (G.map a₂ ≫ ·) (G.map_comp a₃ a₄))))

private theorem flatQMapCompAssoc {R : Type u} [CommRing R] {Q₁ Q₂ Q₃ : DGCat.{u} R}
    {x : HoDGCat.{u} R} (F : Q₁ ⟶ Q₂) (G : Q₂ ⟶ Q₃) (k : (quasiEquiv R).Q.obj Q₃ ⟶ x) :
    (quasiEquiv R).Q.map F ≫ (quasiEquiv R).Q.map G ≫ k =
      (quasiEquiv R).Q.map (F ≫ G) ≫ k :=
  (Category.assoc ((quasiEquiv R).Q.map F) ((quasiEquiv R).Q.map G) k).symm.trans
    (congrArg (· ≫ k) ((quasiEquiv R).Q.map_comp F G).symm)

private theorem flatMkCompIso_eq {i j l : NatIdx.{v}} {f : i ⟶ j} {g : j ⟶ l}
    {fg₁ fg₂ : i ⟶ l} (hfg : fg₁ = fg₂)
    (hc : (ringDiagram.{u, v, w}.map g).hom.comp (ringDiagram.{u, v, w}.map f).hom =
      (ringDiagram.{u, v, w}.map fg₁).hom)
    (X : HoDGCat.{u} (ringDiagram.{u, v, w}.obj i)) :
    (flatMkCompIso (stageFlat.{u, v, w} f) (stageFlat.{u, v, w} g)
        (stageFlat.{u, v, w} fg₁) hc).hom.app X ≫
      (eqToIso (congrArg (fun t => (flatStep.{u, v, w} t).functor) hfg)).hom.app X =
      (flatMkCompIso (stageFlat.{u, v, w} f) (stageFlat.{u, v, w} g)
        (stageFlat.{u, v, w} fg₂)
        (hc.trans (congrArg (fun t => (ringDiagram.{u, v, w}.map t).hom) hfg))).hom.app X := by
  cases hfg
  exact Category.comp_id _

private theorem flatLeftUnit_app {R S : Type u} [CommRing R] [CommRing S]
    {ι : R →+* R} {φ : R →+* S}
    (hι : @Module.Flat R R _ _ (RingHom.toAlgebra ι).toModule)
    (hφ : @Module.Flat R S _ _ (RingHom.toAlgebra φ).toModule)
    (hid : ι = RingHom.id R) (hc : φ.comp ι = φ) (Q : DGCat.{u} R) :
    (flatMkCompIso hι hφ hφ hc).hom.app ((quasiEquiv R).Q.obj Q) =
      (flatDerivedBaseChange φ hφ).functor.map
        ((flatFac ι hι).hom.app Q ≫ (quasiEquiv R).Q.map (baseChangeId hid Q)) := by
  let Dι := (flatDerivedBaseChange ι hι).functor
  let Dφ := (flatDerivedBaseChange φ hφ).functor
  let WR := quasiEquiv R
  let WS := quasiEquiv S
  let fι := flatFac ι hι
  let fφ := flatFac φ hφ
  let a : Dι.obj (WR.Q.obj Q) ⟶ WR.Q.obj (baseChange ι Q) := fι.hom.app Q
  let b : WR.Q.obj (baseChange ι Q) ⟶ WR.Q.obj Q := WR.Q.map (baseChangeId hid Q)
  have hbc : baseChangeComp hc Q = baseChangeMap φ (baseChangeId hid Q) :=
    (baseChange_left_unit hid hc rfl Q).trans (Category.comp_id _)
  have eL : (flatMkCompIso hι hφ hφ hc).hom.app (WR.Q.obj Q) =
      Dφ.map a ≫ fφ.hom.app (baseChange ι Q) ≫
        WS.Q.map (baseChangeMap φ (baseChangeId hid Q)) ≫ fφ.inv.app Q :=
    (flatMkCompIso_app hι hφ hφ hc Q).trans
      (congrArg (fun m : baseChange φ (baseChange ι Q) ⟶ baseChange φ Q =>
        Dφ.map a ≫ fφ.hom.app (baseChange ι Q) ≫ WS.Q.map m ≫ fφ.inv.app Q) hbc)
  have eR : Dφ.map (a ≫ b) =
      Dφ.map a ≫ fφ.hom.app (baseChange ι Q) ≫
        WS.Q.map (baseChangeMap φ (baseChangeId hid Q)) ≫ fφ.inv.app Q :=
    (Dφ.map_comp a b).trans
      (congrArg (Dφ.map a ≫ ·) (flatFun_nat φ hφ (baseChangeId hid Q)))
  exact eL.trans eR.symm

private theorem flatRightUnit_app {i j : NatIdx.{v}} (f : i ⟶ j)
    (hc : (ringDiagram.{u, v, w}.map (𝟙 j)).hom.comp (ringDiagram.{u, v, w}.map f).hom =
      (ringDiagram.{u, v, w}.map f).hom)
    (Q : DGCat.{u} (ringDiagram.{u, v, w}.obj i)) :
    (flatMkCompIso (stageFlat.{u, v, w} f) (stageFlat.{u, v, w} (𝟙 j))
        (stageFlat.{u, v, w} f) hc).hom.app
        ((quasiEquiv (ringDiagram.{u, v, w}.obj i)).Q.obj Q) =
      (flatMkStepId.{u, v, w} j).hom.app
        ((flatStep.{u, v, w} f).functor.obj
          ((quasiEquiv (ringDiagram.{u, v, w}.obj i)).Q.obj Q)) := by
  let K := ringDiagram.{u, v, w}
  let qi := (quasiEquiv (K.obj i)).Q.obj Q
  let Wj := quasiEquiv (K.obj j)
  let hid : (K.map (𝟙 j)).hom = RingHom.id (K.obj j) := congrArg CommRingCat.Hom.hom (K.map_id j)
  let Q' := baseChange (K.map f).hom Q
  let ff := flatFac (K.map f).hom (stageFlat.{u, v, w} f)
  let fj := flatFac (K.map (𝟙 j)).hom (stageFlat.{u, v, w} (𝟙 j))
  let Df := (flatStep.{u, v, w} f).functor
  let Dj := (flatStep.{u, v, w} (𝟙 j)).functor
  let sj := (flatMkStepId.{u, v, w} j).hom
  let a : Df.obj qi ⟶ Wj.Q.obj Q' := ff.hom.app Q
  let b : Wj.Q.obj Q' ⟶ Df.obj qi := ff.inv.app Q
  have hbc : baseChangeComp hc Q = baseChangeId hid Q' :=
    (baseChange_right_unit hid hc rfl Q).trans (Category.comp_id _)
  have eL : (flatMkCompIso (stageFlat.{u, v, w} f) (stageFlat.{u, v, w} (𝟙 j))
        (stageFlat.{u, v, w} f) hc).hom.app qi =
      Dj.map a ≫ fj.hom.app Q' ≫ Wj.Q.map (baseChangeId hid Q') ≫ b :=
    (flatMkCompIso_app (stageFlat.{u, v, w} f) (stageFlat.{u, v, w} (𝟙 j))
      (stageFlat.{u, v, w} f) hc Q).trans
      (congrArg (fun m : baseChange (K.map (𝟙 j)).hom Q' ⟶ Q' =>
        Dj.map a ≫ fj.hom.app Q' ≫ Wj.Q.map m ≫ b) hbc)
  have h1 : sj.app (Df.obj qi) ≫ a = Dj.map a ≫ sj.app (Wj.Q.obj Q') :=
    (sj.naturality a).symm
  have eR1 : sj.app (Df.obj qi) = Dj.map a ≫ sj.app (Wj.Q.obj Q') ≫ b :=
    (Category.comp_id (sj.app (Df.obj qi))).symm.trans
      ((congrArg (sj.app (Df.obj qi) ≫ ·) (Iso.hom_inv_id_app ff Q).symm).trans
        ((Category.assoc (sj.app (Df.obj qi)) a b).symm.trans
          ((congrArg (· ≫ b) h1).trans (Category.assoc (Dj.map a) (sj.app (Wj.Q.obj Q')) b))))
  have eR2 : sj.app (Wj.Q.obj Q') ≫ b =
      fj.hom.app Q' ≫ Wj.Q.map (baseChangeId hid Q') ≫ b :=
    (congrArg (· ≫ b) (flatMkStepId_app.{u, v, w} j Q')).trans
      (Category.assoc (fj.hom.app Q') (Wj.Q.map (baseChangeId hid Q')) b)
  exact eL.trans (eR1.trans (congrArg (Dj.map a ≫ ·) eR2)).symm

private theorem flatComp2_app {R₀ R₁ R₂ R₃ : Type u}
    [CommRing R₀] [CommRing R₁] [CommRing R₂] [CommRing R₃]
    {φ₁ : R₀ →+* R₁} {φ₂ : R₁ →+* R₂} {φ₃ : R₂ →+* R₃}
    {φ₁₂ : R₀ →+* R₂} {φ₁₂₃ : R₀ →+* R₃}
    (h₁ : @Module.Flat R₀ R₁ _ _ (RingHom.toAlgebra φ₁).toModule)
    (h₂ : @Module.Flat R₁ R₂ _ _ (RingHom.toAlgebra φ₂).toModule)
    (h₃ : @Module.Flat R₂ R₃ _ _ (RingHom.toAlgebra φ₃).toModule)
    (h₁₂ : @Module.Flat R₀ R₂ _ _ (RingHom.toAlgebra φ₁₂).toModule)
    (h₁₂₃ : @Module.Flat R₀ R₃ _ _ (RingHom.toAlgebra φ₁₂₃).toModule)
    (hc₁₂ : φ₂.comp φ₁ = φ₁₂) (hcL : φ₃.comp φ₁₂ = φ₁₂₃) (Q : DGCat.{u} R₀) :
    (flatDerivedBaseChange φ₃ h₃).functor.map
        ((flatMkCompIso h₁ h₂ h₁₂ hc₁₂).hom.app ((quasiEquiv R₀).Q.obj Q)) ≫
      (flatMkCompIso h₁₂ h₃ h₁₂₃ hcL).hom.app ((quasiEquiv R₀).Q.obj Q) =
      (flatDerivedBaseChange φ₃ h₃).functor.map
          ((flatDerivedBaseChange φ₂ h₂).functor.map ((flatFac φ₁ h₁).hom.app Q)) ≫
        (flatDerivedBaseChange φ₃ h₃).functor.map ((flatFac φ₂ h₂).hom.app (baseChange φ₁ Q)) ≫
          (flatFac φ₃ h₃).hom.app (baseChange φ₂ (baseChange φ₁ Q)) ≫
            (quasiEquiv R₃).Q.map (baseChangeMap φ₃ (baseChangeComp hc₁₂ Q) ≫
              baseChangeComp hcL Q) ≫
              (flatFac φ₁₂₃ h₁₂₃).inv.app Q := by
  let D₁ := (flatDerivedBaseChange φ₁ h₁).functor
  let D₂ := (flatDerivedBaseChange φ₂ h₂).functor
  let D₃ := (flatDerivedBaseChange φ₃ h₃).functor
  let D₁₂ := (flatDerivedBaseChange φ₁₂ h₁₂).functor
  let D₁₂₃ := (flatDerivedBaseChange φ₁₂₃ h₁₂₃).functor
  let q₀ := (quasiEquiv R₀).Q.obj Q
  let W₁ := quasiEquiv R₁
  let W₂ := quasiEquiv R₂
  let W₃ := quasiEquiv R₃
  let f₁ := flatFac φ₁ h₁
  let f₂ := flatFac φ₂ h₂
  let f₃ := flatFac φ₃ h₃
  let f₁₂ := flatFac φ₁₂ h₁₂
  let f₁₂₃ := flatFac φ₁₂₃ h₁₂₃
  let Q₁ := baseChange φ₁ Q
  let Q₂ := baseChange φ₂ Q₁
  let Q₁₂ := baseChange φ₁₂ Q
  let a₁ : D₁.obj q₀ ⟶ W₁.Q.obj Q₁ := f₁.hom.app Q
  let a₂ : D₂.obj (W₁.Q.obj Q₁) ⟶ W₂.Q.obj Q₂ := f₂.hom.app Q₁
  let m₁ : Q₂ ⟶ Q₁₂ := baseChangeComp hc₁₂ Q
  let m₂ : baseChange φ₃ Q₁₂ ⟶ baseChange φ₁₂₃ Q := baseChangeComp hcL Q
  let a₃ : W₂.Q.obj Q₂ ⟶ W₂.Q.obj Q₁₂ := W₂.Q.map m₁
  let a₄ : W₂.Q.obj Q₁₂ ⟶ D₁₂.obj q₀ := f₁₂.inv.app Q
  let b₁ : D₁₂.obj q₀ ⟶ W₂.Q.obj Q₁₂ := f₁₂.hom.app Q
  let tail : W₃.Q.obj (baseChange φ₃ Q₁₂) ⟶ D₁₂₃.obj q₀ := W₃.Q.map m₂ ≫ f₁₂₃.inv.app Q
  let r : D₃.obj (W₂.Q.obj Q₁₂) ⟶ D₁₂₃.obj q₀ := f₃.hom.app Q₁₂ ≫ tail
  let lhs₁ := D₃.map ((flatMkCompIso h₁ h₂ h₁₂ hc₁₂).hom.app q₀)
  let lhs₂ := (flatMkCompIso h₁₂ h₃ h₁₂₃ hcL).hom.app q₀
  let exp₁ := D₃.map (D₂.map a₁) ≫ D₃.map a₂ ≫ D₃.map a₃ ≫ D₃.map a₄
  have hA : lhs₁ = exp₁ :=
    (congrArg D₃.map (flatMkCompIso_app h₁ h₂ h₁₂ hc₁₂ Q)).trans
      (flatMapComp4 D₃ (D₂.map a₁) a₂ a₃ a₄)
  have hB : lhs₂ = D₃.map b₁ ≫ r := flatMkCompIso_app h₁₂ h₃ h₁₂₃ hcL Q
  have s1 : lhs₁ ≫ lhs₂ = exp₁ ≫ (D₃.map b₁ ≫ r) :=
    (congrArg (· ≫ lhs₂) hA).trans (congrArg (exp₁ ≫ ·) hB)
  let c₁ : D₃.obj (W₂.Q.obj Q₂) ⟶ W₃.Q.obj (baseChange φ₃ Q₂) := f₃.hom.app Q₂
  let c₂ : W₃.Q.obj (baseChange φ₃ Q₂) ⟶ W₃.Q.obj (baseChange φ₃ Q₁₂) :=
    W₃.Q.map (baseChangeMap φ₃ m₁)
  let c₃ : W₃.Q.obj (baseChange φ₃ Q₁₂) ⟶ D₃.obj (W₂.Q.obj Q₁₂) := f₃.inv.app Q₁₂
  have s2 : D₃.map a₃ ≫ r = c₁ ≫ W₃.Q.map (baseChangeMap φ₃ m₁ ≫ m₂) ≫ f₁₂₃.inv.app Q :=
    (congrArg (· ≫ r) (flatFun_nat φ₃ h₃ m₁)).trans
      ((flatComp3Assoc c₁ c₂ c₃ r).trans (congrArg (c₁ ≫ ·)
        ((congrArg (c₂ ≫ ·) (flatCancelIso (f₃.app Q₁₂) tail)).trans
          (flatQMapCompAssoc (baseChangeMap φ₃ m₁) m₂ (f₁₂₃.inv.app Q)))))
  exact s1.trans ((flatComp4Assoc (D₃.map (D₂.map a₁)) (D₃.map a₂) (D₃.map a₃) (D₃.map a₄)
    (D₃.map b₁ ≫ r)).trans
      (congrArg (fun z => D₃.map (D₂.map a₁) ≫ D₃.map a₂ ≫ z)
        ((congrArg (D₃.map a₃ ≫ ·) (flatCancelMap D₃ (f₁₂.app Q) r)).trans s2)))

private theorem flatComp2R_app {R₀ R₁ R₂ R₃ : Type u}
    [CommRing R₀] [CommRing R₁] [CommRing R₂] [CommRing R₃]
    {φ₁ : R₀ →+* R₁} {φ₂ : R₁ →+* R₂} {φ₃ : R₂ →+* R₃}
    {φ₂₃ : R₁ →+* R₃} {φ₁₂₃ : R₀ →+* R₃}
    (h₁ : @Module.Flat R₀ R₁ _ _ (RingHom.toAlgebra φ₁).toModule)
    (h₂ : @Module.Flat R₁ R₂ _ _ (RingHom.toAlgebra φ₂).toModule)
    (h₃ : @Module.Flat R₂ R₃ _ _ (RingHom.toAlgebra φ₃).toModule)
    (h₂₃ : @Module.Flat R₁ R₃ _ _ (RingHom.toAlgebra φ₂₃).toModule)
    (h₁₂₃ : @Module.Flat R₀ R₃ _ _ (RingHom.toAlgebra φ₁₂₃).toModule)
    (hc₂₃ : φ₃.comp φ₂ = φ₂₃) (hcR : φ₂₃.comp φ₁ = φ₁₂₃) (Q : DGCat.{u} R₀) :
    (flatMkCompIso h₂ h₃ h₂₃ hc₂₃).hom.app
        ((flatDerivedBaseChange φ₁ h₁).functor.obj ((quasiEquiv R₀).Q.obj Q)) ≫
      (flatMkCompIso h₁ h₂₃ h₁₂₃ hcR).hom.app ((quasiEquiv R₀).Q.obj Q) =
      (flatDerivedBaseChange φ₃ h₃).functor.map
          ((flatDerivedBaseChange φ₂ h₂).functor.map ((flatFac φ₁ h₁).hom.app Q)) ≫
        (flatDerivedBaseChange φ₃ h₃).functor.map ((flatFac φ₂ h₂).hom.app (baseChange φ₁ Q)) ≫
          (flatFac φ₃ h₃).hom.app (baseChange φ₂ (baseChange φ₁ Q)) ≫
            (quasiEquiv R₃).Q.map (baseChangeComp hc₂₃ (baseChange φ₁ Q) ≫
              baseChangeComp hcR Q) ≫
              (flatFac φ₁₂₃ h₁₂₃).inv.app Q := by
  let D₁ := (flatDerivedBaseChange φ₁ h₁).functor
  let D₂ := (flatDerivedBaseChange φ₂ h₂).functor
  let D₃ := (flatDerivedBaseChange φ₃ h₃).functor
  let D₂₃ := (flatDerivedBaseChange φ₂₃ h₂₃).functor
  let D₁₂₃ := (flatDerivedBaseChange φ₁₂₃ h₁₂₃).functor
  let q₀ := (quasiEquiv R₀).Q.obj Q
  let W₁ := quasiEquiv R₁
  let W₂ := quasiEquiv R₂
  let W₃ := quasiEquiv R₃
  let f₁ := flatFac φ₁ h₁
  let f₂ := flatFac φ₂ h₂
  let f₃ := flatFac φ₃ h₃
  let f₂₃ := flatFac φ₂₃ h₂₃
  let f₁₂₃ := flatFac φ₁₂₃ h₁₂₃
  let Q₁ := baseChange φ₁ Q
  let Q₂ := baseChange φ₂ Q₁
  let a₁ : D₁.obj q₀ ⟶ W₁.Q.obj Q₁ := f₁.hom.app Q
  let a₂ : D₂.obj (W₁.Q.obj Q₁) ⟶ W₂.Q.obj Q₂ := f₂.hom.app Q₁
  let b₁ : D₃.obj (W₂.Q.obj Q₂) ⟶ W₃.Q.obj (baseChange φ₃ Q₂) := f₃.hom.app Q₂
  let m₁ : baseChange φ₃ Q₂ ⟶ baseChange φ₂₃ Q₁ := baseChangeComp hc₂₃ Q₁
  let m₂ : baseChange φ₂₃ Q₁ ⟶ baseChange φ₁₂₃ Q := baseChangeComp hcR Q
  let b₃ : W₃.Q.obj (baseChange φ₂₃ Q₁) ⟶ D₂₃.obj (W₁.Q.obj Q₁) := f₂₃.inv.app Q₁
  let tail : W₃.Q.obj (baseChange φ₂₃ Q₁) ⟶ D₁₂₃.obj q₀ := W₃.Q.map m₂ ≫ f₁₂₃.inv.app Q
  let r : D₂₃.obj (W₁.Q.obj Q₁) ⟶ D₁₂₃.obj q₀ := f₂₃.hom.app Q₁ ≫ tail
  let c₂₃ := (flatMkCompIso h₂ h₃ h₂₃ hc₂₃).hom
  let cR := (flatMkCompIso h₁ h₂₃ h₁₂₃ hcR).hom
  have hnat : c₂₃.app (D₁.obj q₀) ≫ D₂₃.map a₁ = D₃.map (D₂.map a₁) ≫ c₂₃.app (W₁.Q.obj Q₁) :=
    (c₂₃.naturality a₁).symm
  have s1 : c₂₃.app (D₁.obj q₀) ≫ cR.app q₀ = D₃.map (D₂.map a₁) ≫ c₂₃.app (W₁.Q.obj Q₁) ≫ r :=
    (congrArg (c₂₃.app (D₁.obj q₀) ≫ ·) (flatMkCompIso_app h₁ h₂₃ h₁₂₃ hcR Q)).trans
      ((Category.assoc (c₂₃.app (D₁.obj q₀)) (D₂₃.map a₁) r).symm.trans
        ((congrArg (· ≫ r) hnat).trans
          (Category.assoc (D₃.map (D₂.map a₁)) (c₂₃.app (W₁.Q.obj Q₁)) r)))
  have s2 : c₂₃.app (W₁.Q.obj Q₁) ≫ r =
      D₃.map a₂ ≫ b₁ ≫ W₃.Q.map (m₁ ≫ m₂) ≫ f₁₂₃.inv.app Q :=
    (congrArg (· ≫ r) (flatMkCompIso_app h₂ h₃ h₂₃ hc₂₃ Q₁)).trans
      ((flatComp4Assoc (D₃.map a₂) b₁ (W₃.Q.map m₁) b₃ r).trans
        (congrArg (fun z => D₃.map a₂ ≫ b₁ ≫ z)
          ((congrArg (W₃.Q.map m₁ ≫ ·) (flatCancelIso (f₂₃.app Q₁) tail)).trans
            (flatQMapCompAssoc m₁ m₂ (f₁₂₃.inv.app Q)))))
  exact s1.trans (congrArg (D₃.map (D₂.map a₁) ≫ ·) s2)

private theorem flatPentagon_app {R₀ R₁ R₂ R₃ : Type u}
    [CommRing R₀] [CommRing R₁] [CommRing R₂] [CommRing R₃]
    {φ₁ : R₀ →+* R₁} {φ₂ : R₁ →+* R₂} {φ₃ : R₂ →+* R₃}
    {φ₁₂ : R₀ →+* R₂} {φ₂₃ : R₁ →+* R₃} {φ₁₂₃ : R₀ →+* R₃}
    (h₁ : @Module.Flat R₀ R₁ _ _ (RingHom.toAlgebra φ₁).toModule)
    (h₂ : @Module.Flat R₁ R₂ _ _ (RingHom.toAlgebra φ₂).toModule)
    (h₃ : @Module.Flat R₂ R₃ _ _ (RingHom.toAlgebra φ₃).toModule)
    (h₁₂ : @Module.Flat R₀ R₂ _ _ (RingHom.toAlgebra φ₁₂).toModule)
    (h₂₃ : @Module.Flat R₁ R₃ _ _ (RingHom.toAlgebra φ₂₃).toModule)
    (h₁₂₃ : @Module.Flat R₀ R₃ _ _ (RingHom.toAlgebra φ₁₂₃).toModule)
    (hc₁₂ : φ₂.comp φ₁ = φ₁₂) (hc₂₃ : φ₃.comp φ₂ = φ₂₃)
    (hcL : φ₃.comp φ₁₂ = φ₁₂₃) (hcR : φ₂₃.comp φ₁ = φ₁₂₃) (X : HoDGCat.{u} R₀) :
    (flatDerivedBaseChange φ₃ h₃).functor.map
        ((flatMkCompIso h₁ h₂ h₁₂ hc₁₂).hom.app X) ≫
      (flatMkCompIso h₁₂ h₃ h₁₂₃ hcL).hom.app X =
      (flatMkCompIso h₂ h₃ h₂₃ hc₂₃).hom.app
        ((flatDerivedBaseChange φ₁ h₁).functor.obj X) ≫
      (flatMkCompIso h₁ h₂₃ h₁₂₃ hcR).hom.app X := by
  let D₁ := (flatDerivedBaseChange φ₁ h₁).functor
  let D₂ := (flatDerivedBaseChange φ₂ h₂).functor
  let D₃ := (flatDerivedBaseChange φ₃ h₃).functor
  let D₁₂₃ := (flatDerivedBaseChange φ₁₂₃ h₁₂₃).functor
  let F₁ := (D₁ ⋙ D₂) ⋙ D₃
  let t₁ : F₁ ⟶ D₁₂₃ :=
    Functor.whiskerRight (flatMkCompIso h₁ h₂ h₁₂ hc₁₂).hom D₃ ≫
      (flatMkCompIso h₁₂ h₃ h₁₂₃ hcL).hom
  let t₂ : F₁ ⟶ D₁₂₃ :=
    Functor.whiskerLeft D₁ (flatMkCompIso h₂ h₃ h₂₃ hc₂₃).hom ≫
      (flatMkCompIso h₁ h₂₃ h₁₂₃ hcR).hom
  have ht : t₁ = t₂ :=
    Localization.natTrans_ext (quasiEquiv R₀).Q (quasiEquiv R₀) fun Q => by
      let q₀ := (quasiEquiv R₀).Q.obj Q
      let Q₁ := baseChange φ₁ Q
      let Q₂ := baseChange φ₂ Q₁
      let a₁ : D₁.obj q₀ ⟶ (quasiEquiv R₁).Q.obj Q₁ := (flatFac φ₁ h₁).hom.app Q
      let a₂ : D₂.obj ((quasiEquiv R₁).Q.obj Q₁) ⟶ (quasiEquiv R₂).Q.obj Q₂ :=
        (flatFac φ₂ h₂).hom.app Q₁
      let p₃ : D₃.obj ((quasiEquiv R₂).Q.obj Q₂) ⟶ (quasiEquiv R₃).Q.obj (baseChange φ₃ Q₂) :=
        (flatFac φ₃ h₃).hom.app Q₂
      let p₅ : (quasiEquiv R₃).Q.obj (baseChange φ₁₂₃ Q) ⟶ D₁₂₃.obj q₀ :=
        (flatFac φ₁₂₃ h₁₂₃).inv.app Q
      exact (flatComp2_app h₁ h₂ h₃ h₁₂ h₁₂₃ hc₁₂ hcL Q).trans
        ((congrArg (fun m : baseChange φ₃ Q₂ ⟶ baseChange φ₁₂₃ Q =>
          D₃.map (D₂.map a₁) ≫ D₃.map a₂ ≫ p₃ ≫ (quasiEquiv R₃).Q.map m ≫ p₅)
          (baseChange_pentagon hc₁₂ hc₂₃ hcL hcR Q)).trans
          (flatComp2R_app h₁ h₂ h₃ h₂₃ h₁₂₃ hc₂₃ hcR Q).symm)
  exact congrArg (fun t => t.app X) ht

private theorem flatSys_left_unitor {i j : NatIdx.{v}} (u : i ⟶ j)
    (X : HoDGCat.{u} (ringDiagram.{u, v, w}.obj i)) :
    (flatMkCompIso (stageFlat.{u, v, w} (𝟙 i)) (stageFlat.{u, v, w} u)
        (stageFlat.{u, v, w} (𝟙 i ≫ u))
        (congrArg CommRingCat.Hom.hom (ringDiagram.{u, v, w}.map_comp (𝟙 i) u)).symm).hom.app X ≫
      (eqToIso (congrArg (fun t => (flatStep.{u, v, w} t).functor)
        (Category.id_comp u))).hom.app X =
      (flatStep.{u, v, w} u).functor.map ((flatMkStepId.{u, v, w} i).hom.app X) := by
  let K := ringDiagram.{u, v, w}
  let hc₀ := (congrArg CommRingCat.Hom.hom (K.map_comp (𝟙 i) u)).symm
  let hc := hc₀.trans (congrArg (fun t => (K.map t).hom) (Category.id_comp u))
  let t₁ : (flatStep.{u, v, w} (𝟙 i)).functor ⋙ (flatStep.{u, v, w} u).functor ⟶
      (flatStep.{u, v, w} u).functor :=
    (flatMkCompIso (stageFlat.{u, v, w} (𝟙 i)) (stageFlat.{u, v, w} u)
      (stageFlat.{u, v, w} u) hc).hom
  let t₂ : (flatStep.{u, v, w} (𝟙 i)).functor ⋙ (flatStep.{u, v, w} u).functor ⟶
      (flatStep.{u, v, w} u).functor :=
    Functor.whiskerRight (flatMkStepId.{u, v, w} i).hom (flatStep.{u, v, w} u).functor
  have ht : t₁ = t₂ :=
    Localization.natTrans_ext (quasiEquiv (K.obj i)).Q (quasiEquiv (K.obj i)) fun Q =>
      (flatLeftUnit_app (stageFlat.{u, v, w} (𝟙 i)) (stageFlat.{u, v, w} u)
        (congrArg CommRingCat.Hom.hom (K.map_id i)) hc Q).trans
        (congrArg (flatStep.{u, v, w} u).functor.map (flatMkStepId_app.{u, v, w} i Q).symm)
  exact (flatMkCompIso_eq (Category.id_comp u) hc₀ X).trans (congrArg (fun t => t.app X) ht)

private theorem flatSys_right_unitor {i j : NatIdx.{v}} (u : i ⟶ j)
    (X : HoDGCat.{u} (ringDiagram.{u, v, w}.obj i)) :
    (flatMkCompIso (stageFlat.{u, v, w} u) (stageFlat.{u, v, w} (𝟙 j))
        (stageFlat.{u, v, w} (u ≫ 𝟙 j))
        (congrArg CommRingCat.Hom.hom (ringDiagram.{u, v, w}.map_comp u (𝟙 j))).symm).hom.app X ≫
      (eqToIso (congrArg (fun t => (flatStep.{u, v, w} t).functor)
        (Category.comp_id u))).hom.app X =
      (flatMkStepId.{u, v, w} j).hom.app ((flatStep.{u, v, w} u).functor.obj X) := by
  let K := ringDiagram.{u, v, w}
  let hc₀ := (congrArg CommRingCat.Hom.hom (K.map_comp u (𝟙 j))).symm
  let hc := hc₀.trans (congrArg (fun t => (K.map t).hom) (Category.comp_id u))
  let t₁ : (flatStep.{u, v, w} u).functor ⋙ (flatStep.{u, v, w} (𝟙 j)).functor ⟶
      (flatStep.{u, v, w} u).functor :=
    (flatMkCompIso (stageFlat.{u, v, w} u) (stageFlat.{u, v, w} (𝟙 j))
      (stageFlat.{u, v, w} u) hc).hom
  let t₂ : (flatStep.{u, v, w} u).functor ⋙ (flatStep.{u, v, w} (𝟙 j)).functor ⟶
      (flatStep.{u, v, w} u).functor :=
    Functor.whiskerLeft (flatStep.{u, v, w} u).functor (flatMkStepId.{u, v, w} j).hom
  have ht : t₁ = t₂ :=
    Localization.natTrans_ext (quasiEquiv (K.obj i)).Q (quasiEquiv (K.obj i)) fun Q =>
      flatRightUnit_app.{u, v, w} u hc Q
  exact (flatMkCompIso_eq (Category.comp_id u) hc₀ X).trans (congrArg (fun t => t.app X) ht)

private theorem flatSys_pentagon {i₀ i₁ i₂ i₃ : NatIdx.{v}}
    (u : i₀ ⟶ i₁) (v : i₁ ⟶ i₂) (w' : i₂ ⟶ i₃)
    (X : HoDGCat.{u} (ringDiagram.{u, v, w}.obj i₀)) :
    let K := ringDiagram.{u, v, w}
    (flatStep.{u, v, w} w').functor.map
        ((flatMkCompIso (stageFlat.{u, v, w} u) (stageFlat.{u, v, w} v)
          (stageFlat.{u, v, w} (u ≫ v))
          (congrArg CommRingCat.Hom.hom (K.map_comp u v)).symm).hom.app X) ≫
      (flatMkCompIso (stageFlat.{u, v, w} (u ≫ v)) (stageFlat.{u, v, w} w')
        (stageFlat.{u, v, w} ((u ≫ v) ≫ w'))
        (congrArg CommRingCat.Hom.hom (K.map_comp (u ≫ v) w')).symm).hom.app X ≫
      (eqToIso (congrArg (fun t => (flatStep.{u, v, w} t).functor)
        (Category.assoc u v w'))).hom.app X =
      (flatMkCompIso (stageFlat.{u, v, w} v) (stageFlat.{u, v, w} w')
        (stageFlat.{u, v, w} (v ≫ w'))
        (congrArg CommRingCat.Hom.hom (K.map_comp v w')).symm).hom.app
          ((flatStep.{u, v, w} u).functor.obj X) ≫
      (flatMkCompIso (stageFlat.{u, v, w} u) (stageFlat.{u, v, w} (v ≫ w'))
        (stageFlat.{u, v, w} (u ≫ v ≫ w'))
        (congrArg CommRingCat.Hom.hom (K.map_comp u (v ≫ w'))).symm).hom.app X :=
  let K := ringDiagram.{u, v, w}
  let hcUV := (congrArg CommRingCat.Hom.hom (K.map_comp u v)).symm
  let hcUVW := (congrArg CommRingCat.Hom.hom (K.map_comp (u ≫ v) w')).symm
  (congrArg ((flatStep.{u, v, w} w').functor.map
      ((flatMkCompIso (stageFlat.{u, v, w} u) (stageFlat.{u, v, w} v)
        (stageFlat.{u, v, w} (u ≫ v)) hcUV).hom.app X) ≫ ·)
    (flatMkCompIso_eq (Category.assoc u v w') hcUVW X)).trans
    (flatPentagon_app (stageFlat.{u, v, w} u) (stageFlat.{u, v, w} v)
      (stageFlat.{u, v, w} w') (stageFlat.{u, v, w} (u ≫ v))
      (stageFlat.{u, v, w} (v ≫ w')) (stageFlat.{u, v, w} (u ≫ v ≫ w'))
      hcUV (congrArg CommRingCat.Hom.hom (K.map_comp v w')).symm
      (hcUVW.trans (congrArg (fun t => (K.map t).hom) (Category.assoc u v w')))
      (congrArg CommRingCat.Hom.hom (K.map_comp u (v ≫ w'))).symm X)

private theorem flatSys_toColim_id (i : NatIdx.{v})
    (X : HoDGCat.{u} (ringDiagram.{u, v, w}.obj i)) :
    (flatMkCompIso (stageFlat.{u, v, w} (𝟙 i)) (colimFlat.{u, v, w} i)
        (colimFlat.{u, v, w} i)
        (congrArg CommRingCat.Hom.hom (ringCocone.{u, v, w}.w (𝟙 i)))).hom.app X =
      (flatToColim.{u, v, w} i).functor.map ((flatMkStepId.{u, v, w} i).hom.app X) := by
  let K := ringDiagram.{u, v, w}
  let c := ringCocone.{u, v, w}
  let hc : (c.ι.app i).hom.comp (K.map (𝟙 i)).hom = (c.ι.app i).hom :=
    congrArg CommRingCat.Hom.hom (c.w (𝟙 i))
  let t₁ : (flatStep.{u, v, w} (𝟙 i)).functor ⋙ (flatToColim.{u, v, w} i).functor ⟶
      (flatToColim.{u, v, w} i).functor :=
    (flatMkCompIso (stageFlat.{u, v, w} (𝟙 i)) (colimFlat.{u, v, w} i)
      (colimFlat.{u, v, w} i) hc).hom
  let t₂ : (flatStep.{u, v, w} (𝟙 i)).functor ⋙ (flatToColim.{u, v, w} i).functor ⟶
      (flatToColim.{u, v, w} i).functor :=
    Functor.whiskerRight (flatMkStepId.{u, v, w} i).hom (flatToColim.{u, v, w} i).functor
  have ht : t₁ = t₂ :=
    Localization.natTrans_ext (quasiEquiv (K.obj i)).Q (quasiEquiv (K.obj i)) fun Q =>
      (@flatLeftUnit_app (K.obj i) c.pt _ _ (K.map (𝟙 i)).hom (c.ι.app i).hom
        (stageFlat.{u, v, w} (𝟙 i)) (colimFlat.{u, v, w} i)
        (congrArg CommRingCat.Hom.hom (K.map_id i)) hc Q).trans
        (congrArg (flatToColim.{u, v, w} i).functor.map (flatMkStepId_app.{u, v, w} i Q).symm)
  exact congrArg (fun t => t.app X) ht

private theorem flatSys_toColim_comp {i j l : NatIdx.{v}} (u : i ⟶ j) (v : j ⟶ l)
    (X : HoDGCat.{u} (ringDiagram.{u, v, w}.obj i)) :
    let K := ringDiagram.{u, v, w}
    let c := ringCocone.{u, v, w}
    (flatMkCompIso (stageFlat.{u, v, w} v) (colimFlat.{u, v, w} l) (colimFlat.{u, v, w} j)
        (congrArg CommRingCat.Hom.hom (c.w v))).hom.app ((flatStep.{u, v, w} u).functor.obj X) ≫
      (flatMkCompIso (stageFlat.{u, v, w} u) (colimFlat.{u, v, w} j) (colimFlat.{u, v, w} i)
        (congrArg CommRingCat.Hom.hom (c.w u))).hom.app X =
      (flatToColim.{u, v, w} l).functor.map
        ((flatMkCompIso (stageFlat.{u, v, w} u) (stageFlat.{u, v, w} v)
          (stageFlat.{u, v, w} (u ≫ v))
          (congrArg CommRingCat.Hom.hom (K.map_comp u v)).symm).hom.app X) ≫
      (flatMkCompIso (stageFlat.{u, v, w} (u ≫ v)) (colimFlat.{u, v, w} l)
        (colimFlat.{u, v, w} i) (congrArg CommRingCat.Hom.hom (c.w (u ≫ v)))).hom.app X :=
  let K := ringDiagram.{u, v, w}
  let c := ringCocone.{u, v, w}
  (@flatPentagon_app (K.obj i) (K.obj j) (K.obj l) c.pt _ _ _ _
    (K.map u).hom (K.map v).hom (c.ι.app l).hom
    (K.map (u ≫ v)).hom (c.ι.app j).hom (c.ι.app i).hom
    (stageFlat.{u, v, w} u) (stageFlat.{u, v, w} v) (colimFlat.{u, v, w} l)
    (stageFlat.{u, v, w} (u ≫ v)) (colimFlat.{u, v, w} j) (colimFlat.{u, v, w} i)
    (congrArg CommRingCat.Hom.hom (K.map_comp u v)).symm
    (congrArg CommRingCat.Hom.hom (c.w v))
    (congrArg CommRingCat.Hom.hom (c.w (u ≫ v)))
    (congrArg CommRingCat.Hom.hom (c.w u)) X).symm

private noncomputable def flatSystem :
    FilteredBaseChangeSystem.{u, v, w} ringDiagram.{u, v, w} ringCocone.{u, v, w} where
  step u := flatStep.{u, v, w} u
  stepId := flatMkStepId.{u, v, w}
  stepId_app i Q _ := flatMkStepId_app.{u, v, w} i Q
  stepComp u v := flatMkCompIso (stageFlat.{u, v, w} u) (stageFlat.{u, v, w} v)
    (stageFlat.{u, v, w} (u ≫ v))
    (congrArg CommRingCat.Hom.hom (ringDiagram.{u, v, w}.map_comp u v)).symm
  stepComp_app u v Q _ _ :=
    flatMkCompIso_app (stageFlat.{u, v, w} u) (stageFlat.{u, v, w} v)
      (stageFlat.{u, v, w} (u ≫ v))
      (congrArg CommRingCat.Hom.hom (ringDiagram.{u, v, w}.map_comp u v)).symm Q
  left_unitor u X := flatSys_left_unitor.{u, v, w} u X
  right_unitor u X := flatSys_right_unitor.{u, v, w} u X
  pentagon u v w' X := flatSys_pentagon.{u, v, w} u v w' X
  toColim := flatToColim.{u, v, w}
  toColimComp u := flatMkCompIso (stageFlat.{u, v, w} u) (colimFlat.{u, v, w} _)
    (colimFlat.{u, v, w} _) (congrArg CommRingCat.Hom.hom (ringCocone.{u, v, w}.w u))
  toColimComp_app u Q _ _ :=
    flatMkCompIso_app (stageFlat.{u, v, w} u) (colimFlat.{u, v, w} _)
      (colimFlat.{u, v, w} _) (congrArg CommRingCat.Hom.hom (ringCocone.{u, v, w}.w u)) Q
  toColim_id i X := flatSys_toColim_id.{u, v, w} i X
  toColim_comp u v X := flatSys_toColim_comp.{u, v, w} u v X

private def degZeroCochain (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M] :
    CochainMod.{u} R where
  obj n := PLift (n = 0) → M
  diff _ := 0
  diff_diff _ _ := rfl

private def degZeroMap {R : Type u} [CommRing R] {M N : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    CochainHom (degZeroCochain R M) (degZeroCochain R N) where
  app _ :=
    { toFun := fun g h => f (g h)
      map_add' := fun a b => funext (fun h => map_add f (a h) (b h))
      map_smul' := fun r a => funext (fun h => map_smul f r (a h)) }
  comm _ _ := funext (fun _ => map_zero f)

private theorem degZero_unit_hproj (R : Type u) [CommRing R] :
    IsHProjective (degZeroCochain R R) := by
  intro A hA f
  have he : (-1 : ℤ) + 1 = 0 := rfl
  have hz : A.diff (-1 + 1) (f.app 0 (fun _ => (1 : R))) = 0 :=
    (f.comm 0 (fun _ => (1 : R))).symm.trans (map_zero (f.app 1))
  obtain ⟨y, hy⟩ := hA (-1) (f.app 0 (fun _ => (1 : R))) hz
  let mkH : ∀ n : ℤ, ((degZeroCochain R R).obj (n + 1)) →ₗ[R] A.obj n := fun n =>
    if hn : n = -1 then
      { toFun := fun g => g ⟨congrArg (· + 1) hn⟩ • (cochainCast A hn.symm y)
        map_add' := fun _ _ => add_smul _ _ _
        map_smul' := fun r _ => mul_smul r _ _ }
    else 0
  refine ⟨mkH, fun n g => ?_⟩
  by_cases hn : n = -1
  · subst hn
    have hmk1 : mkH (-1) g = g ⟨he⟩ • y := by simp only [mkH, dif_pos rfl]; rfl
    have hmk2 : mkH (-1 + 1) 0 = 0 := map_zero _
    change f.app 0 g - 0 = A.diff (-1) (mkH (-1) g) + mkH (-1 + 1) 0
    rw [sub_zero, hmk1, hmk2, add_zero, map_smul, hy]
    have hg : g = g ⟨he⟩ • (fun _ : PLift ((0 : ℤ) = 0) => (1 : R)) :=
      funext (fun _ => (mul_one _).symm)
    exact (congrArg (f.app 0) hg).trans (map_smul (f.app 0) (g ⟨he⟩) _)
  · have hn1 : n + 1 ≠ 0 := by omega
    have hg : g = 0 := funext (fun ⟨h⟩ => (hn1 h).elim)
    change f.app (n + 1) g - 0 = A.diff n (mkH n g) + mkH (n + 1) 0
    rw [hg, map_zero, map_zero, map_zero, map_zero, sub_self, add_zero]

private theorem degZero_prod_hproj {R : Type u} [CommRing R] {M N : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (hM : IsHProjective (degZeroCochain R M)) (hN : IsHProjective (degZeroCochain R N)) :
    IsHProjective (degZeroCochain R (M × N)) := by
  intro A hA f
  obtain ⟨sM, hsM⟩ := hM A hA (f.comp (degZeroMap (LinearMap.inl R M N)))
  obtain ⟨sN, hsN⟩ := hN A hA (f.comp (degZeroMap (LinearMap.inr R M N)))
  let p1 : ∀ k, (degZeroCochain R (M × N)).obj k →ₗ[R] (degZeroCochain R M).obj k :=
    (degZeroMap (LinearMap.fst R M N)).app
  let p2 : ∀ k, (degZeroCochain R (M × N)).obj k →ₗ[R] (degZeroCochain R N).obj k :=
    (degZeroMap (LinearMap.snd R M N)).app
  refine ⟨fun n => (sM n).comp (p1 (n + 1)) + (sN n).comp (p2 (n + 1)), fun n g => ?_⟩
  have h1 := hsM n (p1 (n + 1) g)
  have h2 := hsN n (p2 (n + 1) g)
  have hsplit : g = (degZeroMap (LinearMap.inl R M N)).app (n + 1) (p1 (n + 1) g) +
      (degZeroMap (LinearMap.inr R M N)).app (n + 1) (p2 (n + 1) g) :=
    funext (fun h => Prod.ext (add_zero (g h).1).symm (zero_add (g h).2).symm)
  change f.app (n + 1) g - 0 =
    A.diff n (sM n (p1 (n + 1) g) + sN n (p2 (n + 1) g)) +
      (sM (n + 1) (p1 (n + 1 + 1) 0) + sN (n + 1) (p2 (n + 1 + 1) 0))
  change f.app (n + 1) ((degZeroMap (LinearMap.inl R M N)).app (n + 1) (p1 (n + 1) g)) - 0 =
    A.diff n (sM n (p1 (n + 1) g)) + sM (n + 1) 0 at h1
  change f.app (n + 1) ((degZeroMap (LinearMap.inr R M N)).app (n + 1) (p2 (n + 1) g)) - 0 =
    A.diff n (sN n (p2 (n + 1) g)) + sN (n + 1) 0 at h2
  rw [sub_zero, (sM (n + 1)).map_zero, add_zero] at h1
  rw [sub_zero, (sN (n + 1)).map_zero, add_zero] at h2
  rw [sub_zero, (p1 (n + 1 + 1)).map_zero, (p2 (n + 1 + 1)).map_zero,
    (sM (n + 1)).map_zero, (sN (n + 1)).map_zero, add_zero, add_zero]
  exact (congrArg (f.app (n + 1)) hsplit).trans
    ((map_add (f.app (n + 1)) _ _).trans ((congrArg₂ (· + ·) h1 h2).trans (map_add _ _ _).symm))

private theorem degZero_prod_perfect {R : Type u} [CommRing R] {M N : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (hM : IsPerfectComplex R (degZeroCochain R M)) (hN : IsPerfectComplex R (degZeroCochain R N)) :
    IsPerfectComplex R (degZeroCochain R (M × N)) := by
  let zf : CochainHom (shiftCochain (degZeroCochain R N) (-1)) (degZeroCochain R M) :=
    CochainHom.zero _ _
  have hc : IsPerfectComplex R (coneCochain zf) := .cone zf (.shift (-1) hN) hM
  have e : coneCochain zf ≅ degZeroCochain R (M × N) :=
    mkCochainIso
      (fun n =>
        { toFun := fun ab h => (ab.1 h, ab.2 ⟨by have := h.down; omega⟩)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun g => (fun h => (g h).1, fun h => (g ⟨by have := h.down; omega⟩).2)
          left_inv := fun _ => Prod.ext (funext (fun ⟨_⟩ => rfl)) (funext (fun ⟨_⟩ => rfl))
          right_inv := fun _ => funext (fun ⟨_⟩ => rfl) })
      (fun n ab => funext (fun ⟨hn⟩ => Prod.ext
        (show (0 : M) + 0 = 0 from add_zero 0)
        (by
          have hz : (shiftCochain (degZeroCochain R N) (-1)).diff (n + 1) ab.2 = 0 :=
            let M0 := (degZeroCochain R N).obj (n + 1 + 1 + -1)
            let hc0 : cochainCast (degZeroCochain R N) (add_right_comm (n + 1) (-1) 1) 0 = 0 :=
              map_zero _
            let hs0 : koszulSign (-1) • (0 : M0) = (0 : M0) := smul_zero (koszulSign (-1))
            (congrArg (fun g : M0 => koszulSign (-1) • g) hc0).trans hs0
          exact (congrArg (fun g : (degZeroCochain R N).obj (n + 1 + 1 + -1) =>
            (-g) ⟨by omega⟩) hz).trans neg_zero)))
  exact .ofIso hc ⟨(cochainQuasiIso R).Q.mapIso e⟩

private theorem degZero_retract_hproj_perfect {R : Type u} [CommRing R] {M F : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup F] [Module R F]
    (i : M →ₗ[R] F) (r : F →ₗ[R] M) (hir : r.comp i = LinearMap.id)
    (hFh : IsHProjective (degZeroCochain R F)) (hFp : IsPerfectComplex R (degZeroCochain R F)) :
    IsHProjective (degZeroCochain R M) ∧ IsPerfectComplex R (degZeroCochain R M) := by
  have hcomp : (degZeroMap i : degZeroCochain R M ⟶ degZeroCochain R F) ≫ degZeroMap r =
      𝟙 (degZeroCochain R M) := by
    change CochainHom.mk _ _ = CochainHom.mk _ _
    congr; funext n; apply LinearMap.ext; intro g; funext h
    exact DFunLike.congr_fun hir (g h)
  refine ⟨fun A hA f => ?_,
    .retract ((cochainQuasiIso R).Q.map (degZeroMap i))
      ((cochainQuasiIso R).Q.map (degZeroMap r))
      (((cochainQuasiIso R).Q.map_comp (degZeroMap i) (degZeroMap r)).symm.trans
        ((congrArg (cochainQuasiIso R).Q.map hcomp).trans
          ((cochainQuasiIso R).Q.map_id _))) hFp⟩
  obtain ⟨s, hs⟩ := hFh A hA (f.comp (degZeroMap r))
  refine ⟨fun n => (s n).comp ((degZeroMap i).app (n + 1)), fun n g => ?_⟩
  have h1 := hs n ((degZeroMap i).app (n + 1) g)
  have hfg : ((f.comp (degZeroMap r)).app (n + 1)) ((degZeroMap i).app (n + 1) g) =
      f.app (n + 1) g :=
    congrArg (f.app (n + 1)) (funext (fun h => DFunLike.congr_fun hir (g h)))
  have hz : ((degZeroMap i).app (n + 1 + 1)) (((degZeroCochain R M).diff (n + 1)) g) =
      ((degZeroCochain R F).diff (n + 1)) (((degZeroMap i).app (n + 1)) g) := map_zero _
  exact (congrArg (· - (0 : A.obj (n + 1))) hfg.symm).trans
    (h1.trans (congrArg (fun w => A.diff n (s n ((degZeroMap i).app (n + 1) g)) + s (n + 1) w)
      hz.symm))

private abbrev R0 : Type u := StageRing.{u} 0

private noncomputable def x0 (m : ℕ) : R0.{u} :=
  algebraMap BaseRing.{u} R0.{u} (xBar.{u} m)

private noncomputable def y0 (m : ℕ) : R0.{u} :=
  algebraMap BaseRing.{u} R0.{u} (yBar.{u} m)

private theorem xy0_rel (m : ℕ) : y0.{u} m ^ 2 = x0.{u} m ^ 3 - x0.{u} m := by
  simp only [x0, y0, ← map_pow, ← map_sub, baseRing_rel]

private noncomputable def projMod : Option ℕ → Type u
  | none => R0.{u}
  | some m => LinearMap.range (idempEnd (x0.{u} m) (y0.{u} m))

private noncomputable instance projModAdd : ∀ o : Option ℕ, AddCommGroup (projMod.{u} o)
  | none => inferInstanceAs (AddCommGroup R0.{u})
  | some m => inferInstanceAs (AddCommGroup (LinearMap.range (idempEnd (x0.{u} m) (y0.{u} m))))

private noncomputable instance projModModule : ∀ o : Option ℕ, Module R0.{u} (projMod.{u} o)
  | none => inferInstanceAs (Module R0.{u} R0.{u})
  | some m => inferInstanceAs (Module R0.{u} (LinearMap.range (idempEnd (x0.{u} m) (y0.{u} m))))

private noncomputable def projEmb : ∀ o : Option ℕ, projMod.{u} o →ₗ[R0.{u}] (Bool → R0.{u})
  | none =>
      { toFun := fun r b => if b then 0 else r
        map_add' := fun _ _ => funext (fun b => by cases b; exact rfl; exact (add_zero 0).symm)
        map_smul' := fun r _ => funext (fun b => by cases b; exact rfl; exact (smul_zero r).symm) }
  | some m => (LinearMap.range (idempEnd (x0.{u} m) (y0.{u} m))).subtype

private noncomputable def projRet : ∀ o : Option ℕ, (Bool → R0.{u}) →ₗ[R0.{u}] projMod.{u} o
  | none =>
      { toFun := fun v => v false
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  | some m => (idempEnd (x0.{u} m) (y0.{u} m)).rangeRestrict

private theorem projRet_emb (o : Option ℕ) (u : projMod.{u} o) :
    projRet.{u} o (projEmb.{u} o u) = u := by
  cases o with
  | none => rfl
  | some m =>
      obtain ⟨v, hv⟩ := u.2
      apply Subtype.ext
      show idempEnd (x0.{u} m) (y0.{u} m) u.1 = u.1
      rw [← hv]; exact idempEnd_idem (xy0_rel m) v

private theorem hom_projMod_hproj_perfect (a b : Option ℕ) :
    IsHProjective (degZeroCochain R0.{u} (projMod.{u} a →ₗ[R0.{u}] projMod.{u} b)) ∧
      IsPerfectComplex R0.{u} (degZeroCochain R0.{u} (projMod.{u} a →ₗ[R0.{u}] projMod.{u} b)) := by
  let F := (R0.{u} × R0.{u}) × (R0.{u} × R0.{u})
  have h1h : IsHProjective (degZeroCochain R0.{u} R0.{u}) := degZero_unit_hproj R0.{u}
  have h1p : IsPerfectComplex R0.{u} (degZeroCochain R0.{u} R0.{u}) := .unit
  have hFh : IsHProjective (degZeroCochain R0.{u} F) :=
    degZero_prod_hproj (degZero_prod_hproj h1h h1h) (degZero_prod_hproj h1h h1h)
  have hFp : IsPerfectComplex R0.{u} (degZeroCochain R0.{u} F) :=
    degZero_prod_perfect (degZero_prod_perfect h1p h1p) (degZero_prod_perfect h1p h1p)
  let eF : Bool → R0.{u} := fun k => if k then 0 else 1
  let eT : Bool → R0.{u} := fun k => if k then 1 else 0
  let evIJ : (Bool → R0.{u}) → Bool →
      (projMod.{u} a →ₗ[R0.{u}] projMod.{u} b) →ₗ[R0.{u}] R0.{u} := fun v k =>
    { toFun := fun φ => projEmb b (φ (projRet a v)) k
      map_add' := fun φ₁ φ₂ => by
        show projEmb b (φ₁ (projRet a v) + φ₂ (projRet a v)) k = _
        rw [map_add]; rfl
      map_smul' := fun s φ₁ => by
        show projEmb b (s • φ₁ (projRet a v)) k = _
        rw [map_smul]; rfl }
  let i : (projMod.{u} a →ₗ[R0.{u}] projMod.{u} b) →ₗ[R0.{u}] F :=
    LinearMap.prod (LinearMap.prod (evIJ eF false) (evIJ eF true))
      (LinearMap.prod (evIJ eT false) (evIJ eT true))
  let r : F →ₗ[R0.{u}] (projMod.{u} a →ₗ[R0.{u}] projMod.{u} b) :=
    { toFun := fun t =>
        (projRet b).comp
          ({ toFun := fun v k =>
               if k then v false * t.1.2 + v true * t.2.2
               else v false * t.1.1 + v true * t.2.1
             map_add' := fun u v => funext (fun k => by cases k <;> simp only [↓reduceIte,
               Bool.false_eq_true, Pi.add_apply] <;> ring)
             map_smul' := fun s u => funext (fun k => by cases k <;> simp only [↓reduceIte,
               Bool.false_eq_true, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring) } ∘ₗ
            projEmb a)
      map_add' := fun s t => LinearMap.ext (fun u => by
        change projRet b _ = projRet b _ + projRet b _
        rw [← map_add]; congr 1; funext k
        cases k
        · change projEmb a u false * (s.1.1 + t.1.1) + projEmb a u true * (s.2.1 + t.2.1) =
            (projEmb a u false * s.1.1 + projEmb a u true * s.2.1) +
            (projEmb a u false * t.1.1 + projEmb a u true * t.2.1)
          rw [mul_add, mul_add, add_add_add_comm]
        · change projEmb a u false * (s.1.2 + t.1.2) + projEmb a u true * (s.2.2 + t.2.2) =
            (projEmb a u false * s.1.2 + projEmb a u true * s.2.2) +
            (projEmb a u false * t.1.2 + projEmb a u true * t.2.2)
          rw [mul_add, mul_add, add_add_add_comm])
      map_smul' := fun s t => LinearMap.ext (fun u => by
        change projRet b _ = s • projRet b _
        rw [← map_smul]; congr 1; funext k
        cases k
        · change projEmb a u false * (s * t.1.1) + projEmb a u true * (s * t.2.1) =
            s * (projEmb a u false * t.1.1 + projEmb a u true * t.2.1)
          rw [mul_left_comm (projEmb a u false), mul_left_comm (projEmb a u true), ← mul_add]
        · change projEmb a u false * (s * t.1.2) + projEmb a u true * (s * t.2.2) =
            s * (projEmb a u false * t.1.2 + projEmb a u true * t.2.2)
          rw [mul_left_comm (projEmb a u false), mul_left_comm (projEmb a u true), ← mul_add]) }
  refine degZero_retract_hproj_perfect i r (LinearMap.ext (fun φ => LinearMap.ext (fun u => ?_)))
    hFh hFp
  have hdec : projEmb a u = projEmb a u false • eF + projEmb a u true • eT := funext (fun k => by
    cases k
    · show projEmb a u false = projEmb a u false * 1 + projEmb a u true * 0
      rw [mul_one, mul_zero, add_zero]
    · show projEmb a u true = projEmb a u false * 0 + projEmb a u true * 1
      rw [mul_zero, mul_one, zero_add])
  show projRet b _ = φ u
  have hvec : (fun k : Bool =>
      if k then
        projEmb a u false * projEmb b (φ (projRet a eF)) true +
          projEmb a u true * projEmb b (φ (projRet a eT)) true
      else
        projEmb a u false * projEmb b (φ (projRet a eF)) false +
          projEmb a u true * projEmb b (φ (projRet a eT)) false) =
      projEmb b (φ (projRet a (projEmb a u))) := by
    conv_rhs => rw [hdec, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
      map_add, map_smul, map_smul]
    funext k; cases k <;> rfl
  refine (congrArg (projRet b) hvec).trans ?_
  rw [projRet_emb a u, projRet_emb b (φ u)]

private def endDGCat (R : Type u) [CommRing R] (I : Type u)
    (P : I → Type u) [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)] : DGCat.{u} R where
  Obj := I
  hom a b := degZeroCochain R (P a →ₗ[R] P b)
  idElem _ := fun _ => LinearMap.id
  id_closed _ := rfl
  comp {_ _ _ p q pq} h :=
    { toFun := fun g =>
        { toFun := fun f h0 =>
            if hp : p = 0 then (g ⟨hp⟩).comp (f ⟨by have := h0.down; omega⟩) else 0
          map_add' := fun _ _ => funext (fun _ => by
            by_cases hp : p = 0
            · simp only [dif_pos hp]; exact LinearMap.comp_add _ _ _
            · simp only [dif_neg hp]; exact (add_zero 0).symm)
          map_smul' := fun r _ => funext (fun _ => by
            by_cases hp : p = 0
            · simp only [dif_pos hp]; exact LinearMap.comp_smul _ r _
            · simp only [dif_neg hp]; exact (smul_zero r).symm) }
      map_add' := fun _ _ => LinearMap.ext (fun _ => funext (fun _ => by
        by_cases hp : p = 0
        · simp only [dif_pos hp]; exact LinearMap.add_comp _ _ _
        · simp only [dif_neg hp]; exact (add_zero 0).symm))
      map_smul' := fun r _ => LinearMap.ext (fun _ => funext (fun _ => by
        by_cases hp : p = 0
        · simp only [dif_pos hp]; exact LinearMap.smul_comp r _ _
        · simp only [dif_neg hp]; exact (smul_zero r).symm)) }
  comp_id p g := funext (fun ⟨hp⟩ => dif_pos hp)
  id_comp _ _ := funext (fun _ => rfl)
  comp_assoc {_ _ _ _ p q _ pq _ _} hpq _ _ _ a b c := funext (fun ⟨h0⟩ => by
    show (if hpq0 : pq = 0 then (if hp : p = 0 then (a ⟨hp⟩).comp (b ⟨by omega⟩) else 0).comp
        (c ⟨by omega⟩) else 0) =
      if hp : p = 0 then (a ⟨hp⟩).comp (if hq : q = 0 then (b ⟨hq⟩).comp (c ⟨by omega⟩) else 0)
      else 0
    by_cases hp : p = 0
    · by_cases hq : q = 0
      · have hpq0 : pq = 0 := by omega
        rw [dif_pos hpq0, dif_pos hp, dif_pos hp, dif_pos hq, LinearMap.comp_assoc]
      · have hpq0 : pq ≠ 0 := by omega
        rw [dif_neg hpq0, dif_pos hp, dif_neg hq, LinearMap.comp_zero]
    · by_cases hpq0 : pq = 0
      · rw [dif_pos hpq0, dif_neg hp, dif_neg hp, LinearMap.zero_comp]
      · rw [dif_neg hpq0, dif_neg hp])
  diff_comp {a b c p _ _} _ g _ := funext (fun h0 => by
    show (0 : P a →ₗ[R] P c) =
      (if hp1 : p + 1 = 0 then (0 : P b →ₗ[R] P c).comp _ else 0) +
      koszulSign p • (if hp0 : p = 0 then (g ⟨hp0⟩).comp (0 : P a →ₗ[R] P b) else 0)
    have e1 : ∀ (hp1 : p + 1 = 0) (f0 : P a →ₗ[R] P b),
        (0 : P b →ₗ[R] P c).comp f0 = 0 := fun _ _ => LinearMap.zero_comp _
    by_cases h1 : p + 1 = 0
    · by_cases h2 : p = 0
      · omega
      · rw [dif_pos h1, dif_neg h2, e1 h1, smul_zero, add_zero]
    · by_cases h2 : p = 0
      · rw [dif_neg h1, dif_pos h2, LinearMap.comp_zero, smul_zero, add_zero]
      · rw [dif_neg h1, dif_neg h2, smul_zero, add_zero])

private noncomputable def catA : DGCat.{u} R0.{u} :=
  endDGCat R0.{u} (ULift.{u} Unit) (fun _ => projMod.{u} none)

private noncomputable def catB : DGCat.{u} R0.{u} :=
  endDGCat R0.{u} (ULift.{u} (Option ℕ)) (fun o => projMod.{u} o.down)

private noncomputable def inclAB : catA.{u} ⟶ catB.{u} where
  onObj _ := ULift.up none
  onHom _ _ := CochainHom.id _
  map_id _ := rfl
  map_comp _ _ _ := rfl

private noncomputable def endCompPair {I : Type u} (i₀ : I) (P : I → Option ℕ) (a b : I)
    {n : ℤ} (c : Bideg n) :
    TensorProduct R0.{u}
      (PLift (c.1.1 = 0) → (projMod.{u} (P i₀) →ₗ[R0.{u}] projMod.{u} (P b)))
      (PLift (c.1.2 = 0) → (projMod.{u} (P a) →ₗ[R0.{u}] projMod.{u} (P i₀))) →ₗ[R0.{u}]
    (PLift (n = 0) → (projMod.{u} (P a) →ₗ[R0.{u}] projMod.{u} (P b))) :=
  TensorProduct.lift
    { toFun := fun g =>
        { toFun := fun f hn =>
            if hc1 : c.1.1 = 0 then
              (g ⟨hc1⟩).comp (f ⟨by have := c.2; have := hn.down; omega⟩)
            else 0
          map_add' := fun _ _ => funext (fun _ => by
            by_cases hc1 : c.1.1 = 0
            · simp only [dif_pos hc1]; exact LinearMap.comp_add _ _ _
            · simp only [dif_neg hc1]; exact (add_zero 0).symm)
          map_smul' := fun s _ => funext (fun _ => by
            by_cases hc1 : c.1.1 = 0
            · simp only [dif_pos hc1]; exact LinearMap.comp_smul _ s _
            · simp only [dif_neg hc1]; exact (smul_zero s).symm) }
      map_add' := fun _ _ => LinearMap.ext (fun _ => funext (fun _ => by
        by_cases hc1 : c.1.1 = 0
        · simp only [dif_pos hc1]; exact LinearMap.add_comp _ _ _
        · simp only [dif_neg hc1]; exact (add_zero 0).symm))
      map_smul' := fun s _ => LinearMap.ext (fun _ => funext (fun _ => by
        by_cases hc1 : c.1.1 = 0
        · simp only [dif_pos hc1]; exact LinearMap.smul_comp s _ _
        · simp only [dif_neg hc1]; exact (smul_zero s).symm)) }

private noncomputable def endRepFwd {I : Type u} (i₀ : I) (P : I → Option ℕ)
    (a b : I) (n : ℤ) :
    let T := endDGCat R0.{u} I (fun i => projMod.{u} (P i))
    ((repBimodule T i₀ i₀).val a b).obj n →ₗ[R0.{u}] ((diagBimodule T).val a b).obj n :=
  DirectSum.toModule R0.{u} (Bideg n) _ (endCompPair i₀ P a b)

private theorem endRepFwd_incl {I : Type u} (i₀ : I) (P : I → Option ℕ)
    (a b : I) {n : ℤ} (c : Bideg n)
    (g : PLift (c.1.1 = 0) → (projMod.{u} (P i₀) →ₗ[R0.{u}] projMod.{u} (P b)))
    (f : PLift (c.1.2 = 0) → (projMod.{u} (P a) →ₗ[R0.{u}] projMod.{u} (P i₀))) :
    endRepFwd i₀ P a b n
      (tensorIncl ((endDGCat R0.{u} I (fun i => projMod.{u} (P i))).hom i₀ b)
        ((endDGCat R0.{u} I (fun i => projMod.{u} (P i))).hom a i₀) c.2 g f) =
      endCompPair i₀ P a b c (g ⊗ₜ[R0.{u}] f) :=
  DirectSum.toModule_lof R0.{u}
    (M := fun d : Bideg n => TensorProduct R0.{u}
      (PLift (d.1.1 = 0) → (projMod.{u} (P i₀) →ₗ[R0.{u}] projMod.{u} (P b)))
      (PLift (d.1.2 = 0) → (projMod.{u} (P a) →ₗ[R0.{u}] projMod.{u} (P i₀))))
    (N := PLift (n = 0) → (projMod.{u} (P a) →ₗ[R0.{u}] projMod.{u} (P b)))
    (φ := endCompPair i₀ P a b) c (g ⊗ₜ[R0.{u}] f)

private noncomputable def endSingleK (k : Bool) : R0.{u} →ₗ[R0.{u}] (Bool → R0.{u}) where
  toFun r j := if j = k then r else 0
  map_add' r₁ r₂ := funext (fun j => by
    by_cases hj : j = k
    · simp only [Pi.add_apply, if_pos hj]
    · simp only [Pi.add_apply, if_neg hj, add_zero])
  map_smul' s r := funext (fun j => by
    by_cases hj : j = k
    · dsimp; rw [if_pos hj, if_pos hj]
    · dsimp; rw [if_neg hj, if_neg hj, mul_zero])

private noncomputable def endPrK {I : Type u} (i₀ : I) (P : I → Option ℕ)
    (eI0 : R0.{u} ≃ₗ[R0.{u}] projMod.{u} (P i₀)) (o : Option ℕ) (k : Bool) :
    projMod.{u} o →ₗ[R0.{u}] projMod.{u} (P i₀) :=
  eI0.toLinearMap.comp ({ toFun := fun v => v k, map_add' := fun _ _ => rfl,
                          map_smul' := fun _ _ => rfl } ∘ₗ projEmb o)

private noncomputable def endMkG {I : Type u} (i₀ : I) (P : I → Option ℕ)
    (eI0 : R0.{u} ≃ₗ[R0.{u}] projMod.{u} (P i₀)) (a b : I) (n : ℤ) (k : Bool) :
    let T := endDGCat R0.{u} I (fun i => projMod.{u} (P i))
    ((diagBimodule T).val a b).obj n →ₗ[R0.{u}] (T.hom i₀ b).obj n :=
  { toFun := fun φ hn =>
      (φ hn).comp ((projRet (P a)).comp (endSingleK.{u} k ∘ₗ eI0.symm.toLinearMap))
    map_add' := fun _ _ => funext (fun _ => LinearMap.add_comp _ _ _)
    map_smul' := fun _ _ => funext (fun _ => LinearMap.smul_comp _ _ _) }

private noncomputable def endRepSec {I : Type u} (i₀ : I) (P : I → Option ℕ)
    (eI0 : R0.{u} ≃ₗ[R0.{u}] projMod.{u} (P i₀)) (a b : I) (n : ℤ) :
    let T := endDGCat R0.{u} I (fun i => projMod.{u} (P i))
    ((diagBimodule T).val a b).obj n →ₗ[R0.{u}] ((repBimodule T i₀ i₀).val a b).obj n :=
  let T := endDGCat R0.{u} I (fun i => projMod.{u} (P i))
  ((tensorIncl (T.hom i₀ b) (T.hom a i₀) (add_zero n)).flip
      (fun _ => endPrK i₀ P eI0 (P a) false)).comp (endMkG i₀ P eI0 a b n false) +
    ((tensorIncl (T.hom i₀ b) (T.hom a i₀) (add_zero n)).flip
      (fun _ => endPrK i₀ P eI0 (P a) true)).comp (endMkG i₀ P eI0 a b n true)

private noncomputable def endRepRet (I : Type u) (i₀ : I) (P : I → Option ℕ) :
    let T := endDGCat R0.{u} I (fun i => projMod.{u} (P i))
    repBimodule T i₀ i₀ ⟶ diagBimodule T :=
  let T := endDGCat R0.{u} I (fun i => projMod.{u} (P i))
  { app := fun a b =>
      { app := endRepFwd i₀ P a b
        comm := fun n u => DFunLike.congr_fun
          (f := (endRepFwd i₀ P a b (n + 1)).comp (tensorDiff (T.hom i₀ b) (T.hom a i₀) n))
          (g := (0 : ((repBimodule T i₀ i₀).val a b).obj n →ₗ[R0.{u}]
            ((diagBimodule T).val a b).obj (n + 1)))
          (DirectSum.linearMap_ext R0.{u} (fun (c : Bideg n) =>
            TensorProduct.ext' (fun g f => by
              change endRepFwd i₀ P a b (n + 1)
                  (tensorDiff (T.hom i₀ b) (T.hom a i₀) n (tensorIncl _ _ c.2 g f)) = 0
              rw [tensorDiff_incl (T.hom i₀ b) (T.hom a i₀) c g f]
              have z1 : (T.hom i₀ b).diff c.1.1 g = 0 := rfl
              have z2 : (T.hom a i₀).diff c.1.2 f = 0 := rfl
              rw [z1, z2, LinearMap.map_zero₂, map_zero, smul_zero, add_zero]
              exact map_zero (endRepFwd i₀ P a b (n + 1))))) u }
    comm_actL := fun {a b b' p q pq} h g₀ u => DFunLike.congr_fun
      (f := (endRepFwd i₀ P a b' pq).comp ((repBimodule T i₀ i₀).actL h g₀))
      (g := (T.comp h g₀).comp (endRepFwd i₀ P a b q))
      (DirectSum.linearMap_ext R0.{u} (fun (c : Bideg q) => TensorProduct.ext' (fun g f => by
        let c' : Bideg pq := ⟨(p + c.1.1, c.1.2),
          (add_assoc p c.1.1 c.1.2).trans ((congrArg (p + ·) c.2).trans h)⟩
        change endRepFwd i₀ P a b' pq
            ((repBimodule T i₀ i₀).actL h g₀ (tensorIncl _ _ c.2 g f)) =
          T.comp h g₀ (endRepFwd i₀ P a b q (tensorIncl _ _ c.2 g f))
        refine (congrArg (endRepFwd i₀ P a b' pq)
          (repActL_incl T i₀ i₀ a b b' h g₀ c g f)).trans
          ((endRepFwd_incl i₀ P a b' c' (T.comp rfl g₀ g) f).trans
            (Eq.trans ?_ (congrArg (T.comp h g₀) (endRepFwd_incl i₀ P a b c g f)).symm))
        funext ⟨hpq⟩
        by_cases hp : p = 0
        · by_cases hc1 : c.1.1 = 0
          · have hpc : p + c.1.1 = 0 := by omega
            have hq : q = 0 := by have := c.2; omega
            change (if h1 : p + c.1.1 = 0 then
                (if h2 : p = 0 then (g₀ ⟨h2⟩).comp (g ⟨by omega⟩) else 0).comp (f ⟨by omega⟩)
              else 0) =
              if h2 : p = 0 then (g₀ ⟨h2⟩).comp
                (if h3 : c.1.1 = 0 then (g ⟨h3⟩).comp (f ⟨by omega⟩) else 0) else 0
            rw [dif_pos hpc, dif_pos hp, dif_pos hp, dif_pos hc1, LinearMap.comp_assoc]
          · have hpc : p + c.1.1 ≠ 0 := by omega
            change (if h1 : p + c.1.1 = 0 then _ else 0) =
              if h2 : p = 0 then (g₀ ⟨h2⟩).comp (if h3 : c.1.1 = 0 then _ else 0) else 0
            rw [dif_neg hpc, dif_pos hp, dif_neg hc1, LinearMap.comp_zero]
        · by_cases hpc : p + c.1.1 = 0
          · change (if h1 : p + c.1.1 = 0 then
                (if h2 : p = 0 then _ else (0 : _ →ₗ[R0.{u}] _)).comp _ else 0) =
              if h2 : p = 0 then _ else 0
            rw [dif_pos hpc, dif_neg hp, dif_neg hp, LinearMap.zero_comp]
          · change (if h1 : p + c.1.1 = 0 then _ else 0) = if h2 : p = 0 then _ else 0
            rw [dif_neg hpc, dif_neg hp]))) u
    comm_actR := fun {a' a b p q pq} h u f₀ => DFunLike.congr_fun
      (f := (endRepFwd i₀ P a' b pq).comp (((repBimodule T i₀ i₀).actR h).flip f₀))
      (g := ((T.comp h).flip f₀).comp (endRepFwd i₀ P a b p))
      (DirectSum.linearMap_ext R0.{u} (fun (c : Bideg p) => TensorProduct.ext' (fun g f => by
        let c' : Bideg pq := ⟨(c.1.1, c.1.2 + q),
          (add_assoc c.1.1 c.1.2 q).symm.trans ((congrArg (· + q) c.2).trans h)⟩
        change endRepFwd i₀ P a' b pq
            ((repBimodule T i₀ i₀).actR h (tensorIncl _ _ c.2 g f) f₀) =
          T.comp h (endRepFwd i₀ P a b p (tensorIncl _ _ c.2 g f)) f₀
        refine (congrArg (endRepFwd i₀ P a' b pq)
          (repActR_incl T i₀ i₀ a' a b h c g f f₀)).trans
          ((endRepFwd_incl i₀ P a' b c' g (T.comp rfl f f₀)).trans
            (Eq.trans ?_
              (congrArg (fun w => T.comp h w f₀) (endRepFwd_incl i₀ P a b c g f)).symm))
        funext ⟨hpq⟩
        by_cases hc1 : c.1.1 = 0
        · by_cases hp : p = 0
          · have hc2 : c.1.2 = 0 := by have := c.2; omega
            change (if h1 : c.1.1 = 0 then (g ⟨h1⟩).comp
                (if h2 : c.1.2 = 0 then (f ⟨h2⟩).comp (f₀ ⟨by omega⟩) else 0) else 0) =
              if h3 : p = 0 then
                (if h1 : c.1.1 = 0 then (g ⟨h1⟩).comp (f ⟨by omega⟩) else 0).comp
                  (f₀ ⟨by omega⟩) else 0
            rw [dif_pos hc1, dif_pos hc2, dif_pos hp, dif_pos hc1, LinearMap.comp_assoc]
          · have hc2 : c.1.2 ≠ 0 := by have := c.2; omega
            change (if h1 : c.1.1 = 0 then (g ⟨h1⟩).comp
                (if h2 : c.1.2 = 0 then _ else 0) else 0) =
              if h3 : p = 0 then _ else 0
            rw [dif_pos hc1, dif_neg hc2, dif_neg hp, LinearMap.comp_zero]
        · by_cases hp : p = 0
          · change (if h1 : c.1.1 = 0 then _ else 0) =
              if h3 : p = 0 then
                (if h1 : c.1.1 = 0 then _ else (0 : _ →ₗ[R0.{u}] _)).comp _ else 0
            rw [dif_neg hc1, dif_pos hp, dif_neg hc1, LinearMap.zero_comp]
          · change (if h1 : c.1.1 = 0 then _ else 0) = if h3 : p = 0 then _ else 0
            rw [dif_neg hc1, dif_neg hp]))) u }

private theorem cochainHom_ext' {R : Type u} [CommRing R] {M N : CochainMod.{u} R}
    {f g : CochainHom M N} (h : ∀ (n : ℤ) (x : M.obj n), f.app n x = g.app n x) : f = g := by
  cases f with | mk fa _ =>
  cases g with | mk ga _ =>
  have h1 : fa = ga := funext (fun n => LinearMap.ext (h n))
  subst h1; rfl

private theorem dgBimod_ext {R : Type u} [CommRing R] {T : DGCat.{u} R}
    {B₁ B₂ : DGBimodule T} {f g : B₁ ⟶ B₂}
    (h : ∀ (a b : T.Obj) (n : ℤ) (x : (B₁.val a b).obj n),
      (f.app a b).app n x = (g.app a b).app n x) : f = g := by
  cases f with | mk fa _ _ =>
  cases g with | mk ga _ _ =>
  have h1 : fa = ga := funext (fun a => funext (fun b => cochainHom_ext' (h a b)))
  subst h1; rfl

private noncomputable def endRepSecMor (I : Type u) (i₀ : I)
    (P : I → Option ℕ) (eI0 : R0.{u} ≃ₗ[R0.{u}] projMod.{u} (P i₀)) :
    let T := endDGCat R0.{u} I (fun i => projMod.{u} (P i))
    diagBimodule T ⟶ repBimodule T i₀ i₀ :=
  let T := endDGCat R0.{u} I (fun i => projMod.{u} (P i))
  { app := fun a b =>
      { app := endRepSec i₀ P eI0 a b
        comm := fun n φ =>
          let d0 : ∀ k : Bool, tensorDiff (T.hom i₀ b) (T.hom a i₀) n
              (tensorIncl (T.hom i₀ b) (T.hom a i₀) (add_zero n)
                (endMkG i₀ P eI0 a b n k φ) (fun _ => endPrK i₀ P eI0 (P a) k)) = 0 := fun k =>
            (tensorDiff_incl (T.hom i₀ b) (T.hom a i₀) ⟨(n, 0), add_zero n⟩
              (endMkG i₀ P eI0 a b n k φ) (fun _ => endPrK i₀ P eI0 (P a) k)).trans
              ((congrArg₂ (· + ·)
                (LinearMap.map_zero₂ (tensorIncl (T.hom i₀ b) (T.hom a i₀)
                  ((add_right_comm n 1 0).trans (congrArg (· + 1) (add_zero n))))
                  (fun _ => endPrK i₀ P eI0 (P a) k))
                ((congrArg (koszulSign n • ·)
                  (map_zero (tensorIncl (T.hom i₀ b) (T.hom a i₀)
                    ((add_assoc n 0 1).symm.trans (congrArg (· + 1) (add_zero n)))
                    (endMkG i₀ P eI0 a b n k φ)))).trans (smul_zero _))).trans (add_zero 0))
          Eq.symm ((((tensorDiff (T.hom i₀ b) (T.hom a i₀) n).map_add _ _).trans
            ((congrArg₂ (· + ·) (d0 false) (d0 true)).trans (add_zero 0))).trans
            (endRepSec i₀ P eI0 a b (n + 1)).map_zero.symm) }
    comm_actL := fun {a b b' p q pq} h g₀ φ =>
      let step : ∀ k : Bool, (repBimodule T i₀ i₀).actL h g₀
          (tensorIncl (T.hom i₀ b) (T.hom a i₀) (add_zero q)
            (endMkG i₀ P eI0 a b q k φ) (fun _ => endPrK i₀ P eI0 (P a) k)) =
          tensorIncl (T.hom i₀ b') (T.hom a i₀) (add_zero pq)
            (endMkG i₀ P eI0 a b' pq k (T.comp h g₀ φ))
            (fun _ => endPrK i₀ P eI0 (P a) k) := fun k => by
        subst h
        refine (repActL_incl T i₀ i₀ a b b' rfl g₀ ⟨(q, 0), add_zero q⟩
          (endMkG i₀ P eI0 a b q k φ) (fun _ => endPrK i₀ P eI0 (P a) k)).trans ?_
        have hg : T.comp (rfl : p + q = p + q) g₀ (endMkG i₀ P eI0 a b q k φ) =
            endMkG i₀ P eI0 a b' (p + q) k (T.comp (rfl : p + q = p + q) g₀ φ) :=
          funext (fun ⟨hpq⟩ => by
            let s := (projRet (P a)).comp (endSingleK.{u} k ∘ₗ eI0.symm.toLinearMap)
            by_cases hp : p = 0
            · have hq : q = 0 := by omega
              have hL : (T.comp (rfl : p + q = p + q) g₀ (endMkG i₀ P eI0 a b q k φ)) ⟨hpq⟩ =
                  (g₀ ⟨hp⟩).comp ((φ ⟨hq⟩).comp s) := dif_pos hp
              have hR : ((T.comp (rfl : p + q = p + q) g₀ φ) ⟨hpq⟩).comp s =
                  ((g₀ ⟨hp⟩).comp (φ ⟨hq⟩)).comp s := congrArg (· ∘ₗ s) (dif_pos hp)
              exact hL.trans ((LinearMap.ext (fun _ => rfl)).trans hR.symm)
            · have hL : (T.comp (rfl : p + q = p + q) g₀ (endMkG i₀ P eI0 a b q k φ)) ⟨hpq⟩ = 0 :=
                dif_neg hp
              have hR : ((T.comp (rfl : p + q = p + q) g₀ φ) ⟨hpq⟩).comp s = 0 :=
                (congrArg (· ∘ₗ s) (dif_neg hp)).trans (LinearMap.zero_comp s)
              exact hL.trans hR.symm)
        exact congrArg (fun g => tensorIncl (T.hom i₀ b') (T.hom a i₀) (add_zero (p + q)) g
          (fun _ => endPrK i₀ P eI0 (P a) k)) hg
      Eq.symm ((((repBimodule T i₀ i₀).actL h g₀).map_add _ _).trans
        (congrArg₂ (· + ·) (step false) (step true)))
    comm_actR := fun {a' a b p q pq} h φ f₀ => by
      let aa' : I := a'; let aa : I := a; let bb : I := b
      let singleK := endSingleK.{u}
      let iK : ∀ o : Option ℕ, Bool → R0.{u} →ₗ[R0.{u}] projMod.{u} o :=
        fun o k => (projRet o).comp (singleK k)
      let prMap : ∀ o : Option ℕ, Bool → projMod.{u} o →ₗ[R0.{u}] projMod.{u} (P i₀) :=
        endPrK i₀ P eI0
      let sF := tensorIncl (T.hom i₀ b) (T.hom a i₀) (add_zero p)
        (endMkG i₀ P eI0 a b p false φ) (fun _ => prMap (P a) false)
      let sT := tensorIncl (T.hom i₀ b) (T.hom a i₀) (add_zero p)
        (endMkG i₀ P eI0 a b p true φ) (fun _ => prMap (P a) true)
      have hRHS : (repBimodule T i₀ i₀).actR h (endRepSec i₀ P eI0 a b p φ) f₀ =
          tensorIncl (T.hom i₀ b) (T.hom a' i₀)
              ((add_assoc p 0 q).symm.trans ((congrArg (· + q) (add_zero p)).trans h))
              (endMkG i₀ P eI0 a b p false φ) (T.comp rfl (fun _ => prMap (P a) false) f₀) +
            tensorIncl (T.hom i₀ b) (T.hom a' i₀)
              ((add_assoc p 0 q).symm.trans ((congrArg (· + q) (add_zero p)).trans h))
              (endMkG i₀ P eI0 a b p true φ) (T.comp rfl (fun _ => prMap (P a) true) f₀) :=
        (LinearMap.map_add₂ ((repBimodule T i₀ i₀).actR h) sF sT f₀).trans
          (congrArg₂ (· + ·)
            (repActR_incl T i₀ i₀ a' a b h ⟨(p, 0), add_zero p⟩
              (endMkG i₀ P eI0 a b p false φ) (fun _ => prMap (P a) false) f₀)
            (repActR_incl T i₀ i₀ a' a b h ⟨(p, 0), add_zero p⟩
              (endMkG i₀ P eI0 a b p true φ) (fun _ => prMap (P a) true) f₀))
      refine Eq.trans ?_ hRHS.symm
      have decV : ∀ (o : Option ℕ) (u : projMod.{u} o),
          iK o false (projEmb o u false) + iK o true (projEmb o u true) = u := fun o u => by
        show projRet o _ + projRet o _ = u
        rw [← (projRet o).map_add]
        have hs : singleK false (projEmb o u false) + singleK true (projEmb o u true) =
            projEmb o u := by
          funext j; cases j; exact add_zero _; exact zero_add _
        rw [hs, projRet_emb o u]
      have smulIK : ∀ (o : Option ℕ) (k : Bool) (r : R0.{u}),
          iK o k r = r • iK o k 1 := fun o k r => by
        show projRet o (singleK k r) = r • projRet o (singleK k 1)
        rw [← (projRet o).map_smul]; congr 1; funext j
        by_cases hj : j = k
        · show (if j = k then r else 0) = r * (if j = k then 1 else 0)
          rw [if_pos hj, if_pos hj, mul_one]
        · show (if j = k then r else 0) = r * (if j = k then 1 else 0)
          rw [if_neg hj, if_neg hj, mul_zero]
      by_cases hq : q = 0
      · subst hq
        have hpq : p = pq := (add_zero p).symm.trans h
        subst hpq
        let f00 : projMod.{u} (P aa') →ₗ[R0.{u}] projMod.{u} (P aa) := f₀ ⟨rfl⟩
        let cK : Bool → Bool → R0.{u} :=
          fun j k => projEmb (P aa) (f00 (iK (P aa') k 1)) j
        let pK : Bool → (T.hom a' i₀).obj 0 := fun k _ => prMap (P aa') k
        have eR : ∀ j : Bool,
            T.comp (zero_add 0) (fun _ => prMap (P aa) j) f₀ =
              cK j false • pK false + cK j true • pK true := fun j =>
          funext (fun _ => LinearMap.ext (fun (u : projMod.{u} (P aa')) =>
            eI0.symm.injective (by
              have hu : u = projEmb (P aa') u false • iK (P aa') false 1 +
                  projEmb (P aa') u true • iK (P aa') true 1 :=
                ((congrArg₂ (· + ·) (smulIK (P aa') false (projEmb (P aa') u false))
                  (smulIK (P aa') true (projEmb (P aa') u true))).symm.trans
                  (decV (P aa') u)).symm
              have hL1 : eI0.symm (eI0 (projEmb (P aa) (f00 u) j)) =
                  projEmb (P aa') u false * cK j false +
                    projEmb (P aa') u true * cK j true :=
                (eI0.symm_apply_apply _).trans
                  ((congrArg (fun z => projEmb (P aa) (f00 z) j) hu).trans
                    ((congrArg (fun z => projEmb (P aa) z j)
                        ((f00.map_add _ _).trans (congrArg₂ (· + ·)
                          (f00.map_smul _ _) (f00.map_smul _ _)))).trans
                      (congrArg (fun w : Bool → R0.{u} => w j)
                        (((projEmb (P aa)).map_add _ _).trans (congrArg₂ (· + ·)
                          ((projEmb (P aa)).map_smul _ _)
                          ((projEmb (P aa)).map_smul _ _))))))
              have hR1 : eI0.symm (cK j false • eI0 (projEmb (P aa') u false) +
                  cK j true • eI0 (projEmb (P aa') u true)) =
                  cK j false * projEmb (P aa') u false +
                    cK j true * projEmb (P aa') u true :=
                (eI0.symm.map_add _ _).trans (congrArg₂ (· + ·)
                  ((eI0.symm.map_smul _ _).trans
                    (congrArg (cK j false * ·) (eI0.symm_apply_apply _)))
                  ((eI0.symm.map_smul _ _).trans
                    (congrArg (cK j true * ·) (eI0.symm_apply_apply _))))
              have hcomm : projEmb (P aa') u false * cK j false +
                  projEmb (P aa') u true * cK j true =
                  cK j false * projEmb (P aa') u false +
                    cK j true * projEmb (P aa') u true :=
                congrArg₂ (· + ·) (mul_comm _ _) (mul_comm _ _)
              exact hL1.trans (hcomm.trans hR1.symm))))
        let gK : Bool → (T.hom i₀ bb).obj p := fun j => endMkG i₀ P eI0 aa bb p j φ
        let gL : Bool → (T.hom i₀ bb).obj p :=
          fun k => endMkG i₀ P eI0 aa' bb p k (T.comp h φ f₀)
        have eL : ∀ k : Bool, gL k = cK false k • gK false + cK true k • gK true := fun k =>
          funext (fun ⟨hp⟩ => by
            subst hp
            exact LinearMap.ext (fun (v : projMod.{u} (P i₀)) => by
              let φ0 : projMod.{u} (P aa) →ₗ[R0.{u}] projMod.{u} (P bb) := φ ⟨rfl⟩
              let r : R0.{u} := eI0.symm v
              have hd : f00 (iK (P aa') k 1) =
                  cK false k • iK (P aa) false 1 + cK true k • iK (P aa) true 1 :=
                ((congrArg₂ (· + ·) (smulIK (P aa) false (cK false k))
                  (smulIK (P aa) true (cK true k))).symm.trans
                  (decV (P aa) (f00 (iK (P aa') k 1)))).symm
              have h1 : φ0 (f00 (iK (P aa') k r)) =
                  φ0 (r • (cK false k • iK (P aa) false 1 + cK true k • iK (P aa) true 1)) :=
                congrArg φ0 ((congrArg f00 (smulIK (P aa') k r)).trans
                  ((f00.map_smul r (iK (P aa') k 1)).trans (congrArg (r • ·) hd)))
              have h2 : r • (cK false k • iK (P aa) false 1 + cK true k • iK (P aa) true 1) =
                  cK false k • iK (P aa) false r + cK true k • iK (P aa) true r :=
                (smul_add r _ _).trans (congrArg₂ (· + ·)
                  ((smul_comm r (cK false k) (iK (P aa) false 1)).trans
                    (congrArg (cK false k • ·) (smulIK (P aa) false r).symm))
                  ((smul_comm r (cK true k) (iK (P aa) true 1)).trans
                    (congrArg (cK true k • ·) (smulIK (P aa) true r).symm)))
              have h3 : φ0 (cK false k • iK (P aa) false r + cK true k • iK (P aa) true r) =
                  cK false k • φ0 (iK (P aa) false r) + cK true k • φ0 (iK (P aa) true r) :=
                (φ0.map_add _ _).trans (congrArg₂ (· + ·)
                  (φ0.map_smul (cK false k) (iK (P aa) false r))
                  (φ0.map_smul (cK true k) (iK (P aa) true r)))
              exact h1.trans ((congrArg φ0 h2).trans h3)))
        let ti := tensorIncl (T.hom i₀ b) (T.hom a' i₀) (add_zero p)
        have eLF : ti (gL false) (pK false) =
            cK false false • ti (gK false) (pK false) +
              cK true false • ti (gK true) (pK false) :=
          (congrArg (fun g => ti g (pK false)) (eL false)).trans
            ((LinearMap.map_add₂ ti _ _ (pK false)).trans (congrArg₂ (· + ·)
              (LinearMap.map_smul₂ ti (cK false false) (gK false) (pK false))
              (LinearMap.map_smul₂ ti (cK true false) (gK true) (pK false))))
        have eLT : ti (gL true) (pK true) =
            cK false true • ti (gK false) (pK true) +
              cK true true • ti (gK true) (pK true) :=
          (congrArg (fun g => ti g (pK true)) (eL true)).trans
            ((LinearMap.map_add₂ ti _ _ (pK true)).trans (congrArg₂ (· + ·)
              (LinearMap.map_smul₂ ti (cK false true) (gK false) (pK true))
              (LinearMap.map_smul₂ ti (cK true true) (gK true) (pK true))))
        have eRF : ti (gK false) (T.comp (zero_add 0) (fun _ => prMap (P aa) false) f₀) =
            cK false false • ti (gK false) (pK false) +
              cK false true • ti (gK false) (pK true) :=
          (congrArg (ti (gK false)) (eR false)).trans
            (((ti (gK false)).map_add _ _).trans (congrArg₂ (· + ·)
              ((ti (gK false)).map_smul (cK false false) (pK false))
              ((ti (gK false)).map_smul (cK false true) (pK true))))
        have eRT : ti (gK true) (T.comp (zero_add 0) (fun _ => prMap (P aa) true) f₀) =
            cK true false • ti (gK true) (pK false) +
              cK true true • ti (gK true) (pK true) :=
          (congrArg (ti (gK true)) (eR true)).trans
            (((ti (gK true)).map_add _ _).trans (congrArg₂ (· + ·)
              ((ti (gK true)).map_smul (cK true false) (pK false))
              ((ti (gK true)).map_smul (cK true true) (pK true))))
        exact (congrArg₂ (· + ·) eLF eLT).trans
          ((add_add_add_comm _ _ _ _).trans (congrArg₂ (· + ·) eRF eRT).symm)
      · have hL : T.comp h φ f₀ = 0 := by
          funext ⟨hpq⟩
          by_cases hp : p = 0
          · exact absurd (by omega : q = 0) hq
          · exact dif_neg hp
        have hR : ∀ j : Bool, T.comp (rfl : 0 + q = 0 + q) (fun _ => prMap (P aa) j) f₀ = 0 :=
          fun _ => funext (fun ⟨h0q⟩ => absurd (by omega : q = 0) hq)
        let ti1 := tensorIncl (T.hom i₀ b) (T.hom a' i₀) (add_zero pq)
        let ti2 := tensorIncl (T.hom i₀ b) (T.hom a' i₀)
          ((add_assoc p 0 q).symm.trans ((congrArg (· + q) (add_zero p)).trans h))
        have zL : ∀ k : Bool, ti1 (endMkG i₀ P eI0 aa' bb pq k (T.comp h φ f₀))
            (fun _ => prMap (P aa') k) = 0 := fun k =>
          (congrArg (fun g => ti1 (endMkG i₀ P eI0 aa' bb pq k g) (fun _ => prMap (P aa') k))
            hL).trans ((congrArg (fun g => ti1 g (fun _ => prMap (P aa') k))
              (endMkG i₀ P eI0 aa' bb pq k).map_zero).trans (LinearMap.map_zero₂ ti1 _))
        have zR : ∀ j : Bool, ti2 (endMkG i₀ P eI0 aa bb p j φ)
            (T.comp rfl (fun _ => prMap (P aa) j) f₀) = 0 := fun j =>
          (congrArg (ti2 (endMkG i₀ P eI0 aa bb p j φ)) (hR j)).trans
            (ti2 (endMkG i₀ P eI0 aa bb p j φ)).map_zero
        exact ((congrArg₂ (· + ·) (zL false) (zL true)).trans (add_zero 0)).trans
          ((congrArg₂ (· + ·) (zR false) (zR true)).trans (add_zero 0)).symm }

private theorem endDGCat_isSmoothProper (I : Type u) (i₀ : I)
    (P : I → Option ℕ) (eI0 : R0.{u} ≃ₗ[R0.{u}] projMod.{u} (P i₀)) :
    IsSmoothProper (endDGCat R0.{u} I (fun i => projMod.{u} (P i))) := by
  let T := endDGCat R0.{u} I (fun i => projMod.{u} (P i))
  have hproj : IsLocHProj T := fun a b => (hom_projMod_hproj_perfect (P a) (P b)).1
  have hloc : IsLocallyProper T := fun a b => (hom_projMod_hproj_perfect (P a) (P b)).2
  have hsm : IsSmooth T := by
    refine ⟨T, 𝟙 T, hproj, ⟨fun _ _ => isQuasiIso_of_iso (Iso.refl _), fun x =>
      ⟨x, T.idElem x, T.idElem x, 0, 0, rfl, rfl,
        by rw [T.id_comp 0 (T.idElem x)]; exact sub_self (T.idElem x),
        by rw [T.id_comp 0 (T.idElem x)]; exact sub_self (T.idElem x)⟩⟩, ?_⟩
    let ret : repBimodule T i₀ i₀ ⟶ diagBimodule T := endRepRet I i₀ P
    let sec : diagBimodule T ⟶ repBimodule T i₀ i₀ := endRepSecMor I i₀ P eI0
    have hsr : sec ≫ ret = 𝟙 (diagBimodule T) := dgBimod_ext (fun a b n φ => by
          let aa : I := a; let bb : I := b
          funext ⟨hn⟩; subst hn
          let eAdd : endRepFwd i₀ P aa bb 0 (endRepSec i₀ P eI0 aa bb 0 φ) =
              endCompPair i₀ P aa bb ⟨(0, 0), add_zero 0⟩
                  (endMkG i₀ P eI0 aa bb 0 false φ ⊗ₜ[R0.{u}]
                    (fun _ => endPrK i₀ P eI0 (P aa) false)) +
                endCompPair i₀ P aa bb ⟨(0, 0), add_zero 0⟩
                  (endMkG i₀ P eI0 aa bb 0 true φ ⊗ₜ[R0.{u}]
                    (fun _ => endPrK i₀ P eI0 (P aa) true)) :=
            ((endRepFwd i₀ P aa bb 0).map_add _ _).trans (congrArg₂ (· + ·)
              (endRepFwd_incl i₀ P aa bb ⟨(0, 0), add_zero 0⟩
                (endMkG i₀ P eI0 aa bb 0 false φ) (fun _ => endPrK i₀ P eI0 (P aa) false))
              (endRepFwd_incl i₀ P aa bb ⟨(0, 0), add_zero 0⟩
                (endMkG i₀ P eI0 aa bb 0 true φ) (fun _ => endPrK i₀ P eI0 (P aa) true)))
          refine (congrArg (fun k => k ⟨rfl⟩) eAdd).trans ?_
          apply LinearMap.ext; intro (u : projMod.{u} (P aa))
          let φ0 : projMod.{u} (P aa) →ₗ[R0.{u}] projMod.{u} (P bb) := φ ⟨rfl⟩
          have eF : (fun j : Bool =>
              if j = false then eI0.symm (eI0 (projEmb (P aa) u false)) else 0) =
              (fun j : Bool => if j = false then projEmb (P aa) u false else 0) := by
            funext j; cases j; exact eI0.symm_apply_apply _; rfl
          have eT : (fun j : Bool =>
              if j = true then eI0.symm (eI0 (projEmb (P aa) u true)) else 0) =
              (fun j : Bool => if j = true then projEmb (P aa) u true else 0) := by
            funext j; cases j; rfl; exact eI0.symm_apply_apply _
          have hs : ((fun j : Bool => if j = false then projEmb (P aa) u false else 0) +
              (fun j : Bool =>
                if j = true then projEmb (P aa) u true else 0)) = projEmb (P aa) u := by
            funext j; cases j; exact add_zero _; exact zero_add _
          exact ((congrArg₂ (· + ·)
              (congrArg (fun t => φ0 (projRet (P aa) t)) eF)
              (congrArg (fun t => φ0 (projRet (P aa) t)) eT)).trans
            (φ0.map_add _ _).symm).trans
              (congrArg φ0 (((projRet (P aa)).map_add _ _).symm.trans
                ((congrArg (projRet (P aa)) hs).trans (projRet_emb (P aa) u)))))
    have hcomp : (dgBimodQuasiIso T).Q.map sec ≫ (dgBimodQuasiIso T).Q.map ret =
        𝟙 ((dgBimodQuasiIso T).Q.obj (diagBimodule T)) :=
      ((dgBimodQuasiIso T).Q.map_comp sec ret).symm.trans
        ((congrArg (dgBimodQuasiIso T).Q.map hsr).trans
          ((dgBimodQuasiIso T).Q.map_id (diagBimodule T)))
    have hrep : IsPerfectBimodule T (repBimodule T i₀ i₀) :=
      @IsPerfectBimodule.rep R0.{u} _ T i₀ i₀
    exact @IsPerfectBimodule.retract R0.{u} _ T (repBimodule T i₀ i₀) (diagBimodule T)
      ((dgBimodQuasiIso T).Q.map sec) ((dgBimodQuasiIso T).Q.map ret) hcomp hrep
  exact ⟨hsm, hloc, isSmooth_hasCompactGenerator hsm⟩

private theorem catA_sp : IsSmoothProper catA.{u} :=
  endDGCat_isSmoothProper (ULift.{u} Unit) ⟨()⟩ (fun _ => none) (LinearEquiv.refl R0.{u} R0.{u})

private theorem catB_sp : IsSmoothProper catB.{u} :=
  endDGCat_isSmoothProper (ULift.{u} (Option ℕ)) ⟨none⟩ ULift.down (LinearEquiv.refl R0.{u} R0.{u})

private theorem inclAB_limit_quasiEquiv :
    quasiEquiv LimitRing.{u} (baseChangeMap (toLimitHom.{u} 0) inclAB.{u}) :=
  let _ : Algebra R0.{u} LimitRing.{u} := RingHom.toAlgebra (toLimitHom.{u} 0)
  ⟨fun x y => by
    have hid : (baseChangeMap (toLimitHom.{u} 0) inclAB.{u}).onHom x y =
        𝟙 ((baseChange (toLimitHom.{u} 0) catA.{u}).hom x y) :=
      (baseChangeCochainFunctor (toLimitHom.{u} 0)).map_id (catA.{u}.hom x y)
    rw [hid]; exact isQuasiIso_of_iso (Iso.refl _),
   fun b => by
    refine ⟨ULift.up (), ?_⟩
    cases hb : (b : ULift.{u} (Option ℕ)).down with
    | none =>
        have hbe : b = ⟨none⟩ := ULift.ext _ _ hb
        subst hbe
        let BL := baseChange (toLimitHom.{u} 0) catB.{u}
        exact ⟨BL.idElem ⟨none⟩, BL.idElem ⟨none⟩, 0, 0, BL.id_closed _, BL.id_closed _,
          by
            exact ((congrArg (· - BL.idElem _) (BL.id_comp 0 (BL.idElem _))).trans
              (sub_self _)).trans (map_zero _).symm,
          by
            exact ((congrArg (· - BL.idElem _) (BL.id_comp 0 (BL.idElem _))).trans
              (sub_self _)).trans (map_zero _).symm⟩
    | some m =>
        have hbe : b = ⟨some m⟩ := ULift.ext _ _ hb
        subst hbe
        let β : projMod.{u} none →ₗ[R0.{u}] projMod.{u} (some m) :=
          { toFun := fun (r : R0.{u}) =>
              ⟨r • pairVec (x0.{u} m) (y0.{u} m), r • pairVec (x0.{u} m) (y0.{u} m),
                (map_smul (idempEnd (x0.{u} m) (y0.{u} m)) r _).trans
                  (congrArg (r • ·) (idempEnd_xy (xy0_rel m)))⟩
            map_add' := fun (r₁ r₂ : R0.{u}) => Subtype.ext (add_smul r₁ r₂ _)
            map_smul' := fun (r₁ r₂ : R0.{u}) => Subtype.ext (mul_smul r₁ r₂ _) }
        let α : projMod.{u} (some m) →ₗ[R0.{u}] projMod.{u} none :=
          { toFun := fun v => v.1 false
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hαβ : α.comp β = x0.{u} m • LinearMap.id := LinearMap.ext (fun (r : R0.{u}) => by
          show r * x0.{u} m = x0.{u} m * r; exact mul_comm r _)
        have hβα : β.comp α = x0.{u} m • LinearMap.id := LinearMap.ext (fun v => by
          apply Subtype.ext
          obtain ⟨w, hw⟩ := v.2
          have hrel := idempEnd_rel (xy0_rel m) w
          rw [hw] at hrel
          funext b; cases b
          · show v.1 false * x0.{u} m = x0.{u} m * v.1 false; exact mul_comm _ _
          · show v.1 false * y0.{u} m = x0.{u} m * v.1 true
            exact (mul_comm (v.1 false) (y0.{u} m)).trans hrel.symm)
        have hunit : IsUnit (toLimitHom.{u} 0 (x0.{u} m)) := by
          simp only [x0, toLimitHom_algebraMap]
          exact IsLocalization.map_units LimitRing.{u} ⟨xBar.{u} m, xBar_mem_allX m⟩
        obtain ⟨ux, hux⟩ := hunit
        let u : ((baseChange (toLimitHom.{u} 0) catB.{u}).hom ⟨none⟩ ⟨some m⟩).obj 0 :=
          (1 : LimitRing.{u}) ⊗ₜ[R0.{u}] (fun _ => β)
        let v : ((baseChange (toLimitHom.{u} 0) catB.{u}).hom ⟨some m⟩ ⟨none⟩).obj 0 :=
          (↑ux⁻¹ : LimitRing.{u}) ⊗ₜ[R0.{u}] (fun _ => α)
        refine ⟨u, v, 0, 0, ?_, ?_, ?_, ?_⟩
        · show (1 : LimitRing.{u}) ⊗ₜ[R0.{u}] (0 : _) = 0; exact TensorProduct.tmul_zero _ _
        · show (↑ux⁻¹ : LimitRing.{u}) ⊗ₜ[R0.{u}] (0 : _) = 0; exact TensorProduct.tmul_zero _ _
        · rw [map_zero, sub_eq_zero]
          have hc : (catB.{u}.comp (zero_add 0)) (fun _ => α) (fun _ => β) =
              x0.{u} m • catB.{u}.idElem ⟨none⟩ := funext (fun _ => hαβ)
          have hbc : ((baseChange (toLimitHom.{u} 0) catB.{u}).comp (zero_add 0)) v u =
              (↑ux⁻¹ * (1 : LimitRing.{u})) ⊗ₜ[R0.{u}]
                ((catB.{u}.comp (zero_add 0)) (fun _ => α) (fun _ => β)) := rfl
          refine hbc.trans ?_
          rw [mul_one, hc, ← TensorProduct.smul_tmul]
          refine congrArg (· ⊗ₜ[R0.{u}] catB.{u}.idElem ⟨none⟩) ?_
          show toLimitHom.{u} 0 (x0.{u} m) * ↑ux⁻¹ = 1
          rw [← hux]; exact ux.mul_inv
        · rw [map_zero, sub_eq_zero]
          have hc : (catB.{u}.comp (zero_add 0)) (fun _ => β) (fun _ => α) =
              x0.{u} m • catB.{u}.idElem ⟨some m⟩ := funext (fun _ => hβα)
          have hbc : ((baseChange (toLimitHom.{u} 0) catB.{u}).comp (zero_add 0)) u v =
              ((1 : LimitRing.{u}) * ↑ux⁻¹) ⊗ₜ[R0.{u}]
                ((catB.{u}.comp (zero_add 0)) (fun _ => β) (fun _ => α)) := rfl
          refine hbc.trans ?_
          rw [one_mul, hc, ← TensorProduct.smul_tmul]
          refine congrArg (· ⊗ₜ[R0.{u}] catB.{u}.idElem ⟨some m⟩) ?_
          show toLimitHom.{u} 0 (x0.{u} m) * ↑ux⁻¹ = 1
          rw [← hux]; exact ux.mul_inv⟩

private def natHom {a b : ℕ} (h : a ≤ b) : (⟨a⟩ : NatIdx.{v}) ⟶ ⟨b⟩ :=
  ULift.up (PLift.up h)

private structure StageRaw
    (sys : FilteredBaseChangeSystem.{u, v, w} ringDiagram.{u, v, w} ringCocone.{u, v, w})
    (A B : SPGrothendieck sys) where
  stg : ℕ
  hA : A.idx.val ≤ stg
  hB : B.idx.val ≤ stg
  mor : (sys.step (natHom.{v, w} hA)).functor.obj A.obj.1 ⟶
    (sys.step (natHom.{v, w} hB)).functor.obj B.obj.1

private noncomputable def stagePush
    (sys : FilteredBaseChangeSystem.{u, v, w} ringDiagram.{u, v, w} ringCocone.{u, v, w})
    {A B : SPGrothendieck sys} (s : StageRaw sys A B) {m : ℕ} (hm : s.stg ≤ m) :
    (sys.step (natHom.{v, w} (s.hA.trans hm))).functor.obj A.obj.1 ⟶
      (sys.step (natHom.{v, w} (s.hB.trans hm))).functor.obj B.obj.1 :=
  (sys.stepComp (natHom.{v, w} s.hA) (natHom.{v, w} hm)).inv.app A.obj.1 ≫
    (sys.step (natHom.{v, w} hm)).functor.map s.mor ≫
    (sys.stepComp (natHom.{v, w} s.hB) (natHom.{v, w} hm)).hom.app B.obj.1

private theorem stagePush_id
    (sys : FilteredBaseChangeSystem.{u, v, w} ringDiagram.{u, v, w} ringCocone.{u, v, w})
    {A B : SPGrothendieck sys} (s : StageRaw sys A B) :
    stagePush sys s (le_refl s.stg) = s.mor := by
  let S0 : NatIdx.{v} := ⟨s.stg⟩
  have hrA := sys.right_unitor (natHom.{v, w} s.hA) A.obj.1
  have hrB := sys.right_unitor (natHom.{v, w} s.hB) B.obj.1
  simp only [eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id] at hrA hrB
  have hrA' : (sys.stepComp (natHom.{v, w} s.hA) (𝟙 S0)).inv.app A.obj.1 =
      (sys.stepId S0).inv.app _ := by
    rw [← cancel_epi ((sys.stepComp (natHom.{v, w} s.hA) (𝟙 S0)).hom.app A.obj.1)]
    exact (Iso.hom_inv_id_app (sys.stepComp (natHom.{v, w} s.hA) (𝟙 S0)) A.obj.1).trans
      ((Iso.hom_inv_id_app (sys.stepId S0) _).symm.trans
        (congrArg (· ≫ _) hrA.symm))
  change (sys.stepComp (natHom.{v, w} s.hA) (𝟙 S0)).inv.app A.obj.1 ≫
    (sys.step (𝟙 S0)).functor.map s.mor ≫
    (sys.stepComp (natHom.{v, w} s.hB) (𝟙 S0)).hom.app B.obj.1 = s.mor
  exact (congrArg (· ≫ _) hrA').trans
    ((congrArg (_ ≫ ·) (congrArg (_ ≫ ·) hrB)).trans
      ((congrArg (_ ≫ ·) ((sys.stepId S0).hom.naturality s.mor)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ s.mor) (Iso.inv_hom_id_app (sys.stepId S0) _)).trans
            (Category.id_comp s.mor)))))

private theorem stagePush_id_mor
    (sys : FilteredBaseChangeSystem.{u, v, w} ringDiagram.{u, v, w} ringCocone.{u, v, w})
    (A : SPGrothendieck sys) {m : ℕ} (hm : A.idx.val ≤ m) :
    stagePush sys ⟨A.idx.val, le_rfl, le_rfl, 𝟙 _⟩ hm = 𝟙 _ := by
  dsimp only [stagePush]
  exact (congrArg (_ ≫ ·) ((congrArg (· ≫ _) ((sys.step (natHom.{v, w} hm)).functor.map_id _)).trans
    (Category.id_comp _))).trans (Iso.inv_hom_id_app _ _)

private theorem stagePush_comp
    (sys : FilteredBaseChangeSystem.{u, v, w} ringDiagram.{u, v, w} ringCocone.{u, v, w})
    {A B : SPGrothendieck sys} (s : StageRaw sys A B) {m l : ℕ} (h₁ : s.stg ≤ m) (h₂ : m ≤ l) :
    stagePush sys ⟨m, s.hA.trans h₁, s.hB.trans h₁, stagePush sys s h₁⟩ h₂ =
      stagePush sys s (h₁.trans h₂) := by
  let uA : A.idx ⟶ ⟨s.stg⟩ := natHom.{v, w} s.hA
  let uB : B.idx ⟶ ⟨s.stg⟩ := natHom.{v, w} s.hB
  let v : (⟨s.stg⟩ : NatIdx.{v}) ⟶ ⟨m⟩ := natHom.{v, w} h₁
  let w' : (⟨m⟩ : NatIdx.{v}) ⟶ ⟨l⟩ := natHom.{v, w} h₂
  have pA := sys.pentagon uA v w' A.obj.1
  have pB := sys.pentagon uB v w' B.obj.1
  simp only [eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id] at pA pB
  have pA' : (sys.stepComp (uA ≫ v) w').inv.app A.obj.1 ≫
      (sys.step w').functor.map ((sys.stepComp uA v).inv.app A.obj.1) =
      (sys.stepComp uA (v ≫ w')).inv.app A.obj.1 ≫
        (sys.stepComp v w').inv.app ((sys.step uA).functor.obj A.obj.1) := by
    let lhsH := (sys.step w').functor.map ((sys.stepComp uA v).hom.app A.obj.1) ≫
      (sys.stepComp (uA ≫ v) w').hom.app A.obj.1
    have hmulL : lhsH ≫ ((sys.stepComp (uA ≫ v) w').inv.app A.obj.1 ≫
        (sys.step w').functor.map ((sys.stepComp uA v).inv.app A.obj.1)) = 𝟙 _ := by
      dsimp only [lhsH]
      rw [Category.assoc, Iso.hom_inv_id_app_assoc, ← (sys.step w').functor.map_comp,
        Iso.hom_inv_id_app, (sys.step w').functor.map_id]
    have hmulR : lhsH ≫ ((sys.stepComp uA (v ≫ w')).inv.app A.obj.1 ≫
        (sys.stepComp v w').inv.app ((sys.step uA).functor.obj A.obj.1)) = 𝟙 _ := by
      have hp : lhsH ≫ (sys.stepComp uA (v ≫ w')).inv.app A.obj.1 ≫
          (sys.stepComp v w').inv.app ((sys.step uA).functor.obj A.obj.1) =
          ((sys.stepComp v w').hom.app ((sys.step uA).functor.obj A.obj.1) ≫
            (sys.stepComp uA (v ≫ w')).hom.app A.obj.1) ≫
            (sys.stepComp uA (v ≫ w')).inv.app A.obj.1 ≫
            (sys.stepComp v w').inv.app ((sys.step uA).functor.obj A.obj.1) :=
        congrArg (· ≫ _) pA
      refine hp.trans ?_
      rw [Category.assoc]
      exact (congrArg ((sys.stepComp v w').hom.app _ ≫ ·)
        (Iso.hom_inv_id_app_assoc (sys.stepComp uA (v ≫ w')) A.obj.1
          ((sys.stepComp v w').inv.app ((sys.step uA).functor.obj A.obj.1)))).trans
        (Iso.hom_inv_id_app (sys.stepComp v w') ((sys.step uA).functor.obj A.obj.1))
    have _ : IsIso ((sys.step w').functor.map ((sys.stepComp uA v).hom.app A.obj.1)) :=
      Functor.map_isIso (sys.step w').functor _
    have _ : Epi lhsH := epi_comp _ _
    exact (cancel_epi lhsH).mp (hmulL.trans hmulR.symm)
  dsimp only [stagePush]
  have eL : (sys.stepComp (natHom.{v, w} (s.hA.trans h₁)) w').inv.app A.obj.1 ≫
      (sys.step w').functor.map ((sys.stepComp uA v).inv.app A.obj.1 ≫
        (sys.step v).functor.map s.mor ≫ (sys.stepComp uB v).hom.app B.obj.1) ≫
      (sys.stepComp (natHom.{v, w} (s.hB.trans h₁)) w').hom.app B.obj.1 =
      ((sys.stepComp (uA ≫ v) w').inv.app A.obj.1 ≫
        (sys.step w').functor.map ((sys.stepComp uA v).inv.app A.obj.1)) ≫
        (sys.step w').functor.map ((sys.step v).functor.map s.mor) ≫
        ((sys.step w').functor.map ((sys.stepComp uB v).hom.app B.obj.1) ≫
          (sys.stepComp (uB ≫ v) w').hom.app B.obj.1) := by
    simp only [Functor.map_comp, Category.assoc]; rfl
  refine eL.trans ?_
  rw [pA', pB]
  simp only [Category.assoc]
  congr 1
  have hn : (sys.stepComp v w').inv.app ((sys.step uA).functor.obj A.obj.1) ≫
      (sys.step w').functor.map ((sys.step v).functor.map s.mor) =
      (sys.step (v ≫ w')).functor.map s.mor ≫
        (sys.stepComp v w').inv.app ((sys.step uB).functor.obj B.obj.1) :=
    ((sys.stepComp v w').inv.naturality s.mor).symm
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hn).trans
      ((Category.assoc _ _ _).trans
        (congrArg ((sys.step (v ≫ w')).functor.map s.mor ≫ ·)
          (Iso.inv_hom_id_app_assoc (sys.stepComp v w')
            ((sys.step uB).functor.obj B.obj.1) _))))

private def stageRawSetoid
    (sys : FilteredBaseChangeSystem.{u, v, w} ringDiagram.{u, v, w} ringCocone.{u, v, w})
    (A B : SPGrothendieck sys) : Setoid (StageRaw sys A B) where
  r s₁ s₂ := ∃ (m : ℕ) (h₁ : s₁.stg ≤ m) (h₂ : s₂.stg ≤ m),
    stagePush sys s₁ h₁ = stagePush sys s₂ h₂
  iseqv :=
    { refl := fun s => ⟨s.stg, le_rfl, le_rfl, rfl⟩
      symm := fun ⟨m, h₁, h₂, h⟩ => ⟨m, h₂, h₁, h.symm⟩
      trans := fun {s₁ s₂ s₃} ⟨m₁, a₁, a₂, ha⟩ ⟨m₂, b₂, b₃, hb⟩ => by
        let M := max m₁ m₂
        have k₁ : m₁ ≤ M := Nat.le_max_left m₁ m₂
        have k₂ : m₂ ≤ M := Nat.le_max_right m₁ m₂
        refine ⟨M, a₁.trans k₁, b₃.trans k₂, ?_⟩
        rw [← stagePush_comp sys s₁ a₁ k₁, ← stagePush_comp sys s₃ b₃ k₂]
        have e1 : stagePush sys ⟨m₁, _, _, stagePush sys s₁ a₁⟩ k₁ =
            stagePush sys ⟨m₁, _, _, stagePush sys s₂ a₂⟩ k₁ := by rw [ha]
        have e2 : stagePush sys ⟨m₂, _, _, stagePush sys s₂ b₂⟩ k₂ =
            stagePush sys ⟨m₂, _, _, stagePush sys s₃ b₃⟩ k₂ := by rw [hb]
        rw [e1, stagePush_comp, ← e2, stagePush_comp] }

private noncomputable def stageRawComp
    (sys : FilteredBaseChangeSystem.{u, v, w} ringDiagram.{u, v, w} ringCocone.{u, v, w})
    {A B C : SPGrothendieck sys} (s₁ : StageRaw sys A B) (s₂ : StageRaw sys B C) :
    StageRaw sys A C :=
  ⟨max s₁.stg s₂.stg, s₁.hA.trans (Nat.le_max_left _ _), s₂.hB.trans (Nat.le_max_right _ _),
    stagePush sys s₁ (Nat.le_max_left _ _) ≫ stagePush sys s₂ (Nat.le_max_right _ _)⟩

private theorem stagePush_rawComp
    (sys : FilteredBaseChangeSystem.{u, v, w} ringDiagram.{u, v, w} ringCocone.{u, v, w})
    {A B C : SPGrothendieck sys} (s₁ : StageRaw sys A B) (s₂ : StageRaw sys B C)
    {l : ℕ} (hl : max s₁.stg s₂.stg ≤ l) :
    stagePush sys (stageRawComp sys s₁ s₂) hl =
      stagePush sys s₁ ((Nat.le_max_left _ _).trans hl) ≫
        stagePush sys s₂ ((Nat.le_max_right _ _).trans hl) := by
  rw [← stagePush_comp sys s₁ (Nat.le_max_left _ _) hl,
    ← stagePush_comp sys s₂ (Nat.le_max_right _ _) hl]
  unfold stageRawComp stagePush
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_app_assoc]

private structure StageQuotObj
    (sys : FilteredBaseChangeSystem.{u, v, w} ringDiagram.{u, v, w} ringCocone.{u, v, w}) where
  val : SPGrothendieck sys

private noncomputable instance stageQuotCat
    (sys : FilteredBaseChangeSystem.{u, v, w} ringDiagram.{u, v, w} ringCocone.{u, v, w}) :
    Category (StageQuotObj sys) where
  Hom A B := Quotient (stageRawSetoid sys A.val B.val)
  id A := Quotient.mk _ ⟨A.val.idx.val, le_rfl, le_rfl, 𝟙 _⟩
  comp {A B C} := Quotient.lift₂
    (fun s₁ s₂ => Quotient.mk (stageRawSetoid sys A.val C.val) (stageRawComp sys s₁ s₂))
    (fun s₁ s₂ t₁ t₂ ⟨m₁, a₁, b₁, h₁⟩ ⟨m₂, a₂, b₂, h₂⟩ => Quotient.sound (by
      let M := max (max m₁ m₂) (max (max s₁.stg s₂.stg) (max t₁.stg t₂.stg))
      have hm1 : max s₁.stg s₂.stg ≤ M := (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
      have hm2 : max t₁.stg t₂.stg ≤ M := (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)
      have k1 : m₁ ≤ M := (Nat.le_max_left _ _).trans (Nat.le_max_left _ _)
      have k2 : m₂ ≤ M := (Nat.le_max_right _ _).trans (Nat.le_max_left _ _)
      refine ⟨M, hm1, hm2, (stagePush_rawComp sys s₁ s₂ hm1).trans
        ((congrArg₂ (· ≫ ·) ?_ ?_).trans (stagePush_rawComp sys t₁ t₂ hm2).symm)⟩
      · rw [← stagePush_comp sys s₁ a₁ k1, ← stagePush_comp sys t₁ b₁ k1, h₁]
      · rw [← stagePush_comp sys s₂ a₂ k2, ← stagePush_comp sys t₂ b₂ k2, h₂]))
  id_comp {A B} q := Quotient.inductionOn q (fun s => Quotient.sound
    ⟨max A.val.idx.val s.stg, le_rfl, Nat.le_max_right _ _,
      (stagePush_rawComp sys _ s le_rfl).trans
        ((congrArg (· ≫ _) (stagePush_id_mor sys A.val (Nat.le_max_left _ _))).trans
          (Category.id_comp _))⟩)
  comp_id {A B} q := Quotient.inductionOn q (fun s => Quotient.sound
    ⟨max s.stg B.val.idx.val, le_rfl, Nat.le_max_left _ _,
      (stagePush_rawComp sys s _ le_rfl).trans
        ((congrArg (_ ≫ ·) (stagePush_id_mor sys B.val (Nat.le_max_right _ _))).trans
          (Category.comp_id _))⟩)
  assoc {A B C D} q₁ q₂ q₃ := Quotient.inductionOn₃ q₁ q₂ q₃ (fun s₁ s₂ s₃ => Quotient.sound (by
    let M := max (max s₁.stg s₂.stg) s₃.stg
    have hR : max s₁.stg (max s₂.stg s₃.stg) ≤ M := by
      show max s₁.stg (max s₂.stg s₃.stg) ≤ max (max s₁.stg s₂.stg) s₃.stg; omega
    have h23 : max s₂.stg s₃.stg ≤ M := (Nat.le_max_right _ _).trans hR
    refine ⟨M, le_rfl, hR, ?_⟩
    exact ((stagePush_rawComp sys (stageRawComp sys s₁ s₂) s₃ le_rfl).trans
      ((congrArg (· ≫ _) (stagePush_rawComp sys s₁ s₂ (Nat.le_max_left _ _))).trans
        (Category.assoc _ _ _))).trans
      ((stagePush_rawComp sys s₁ (stageRawComp sys s₂ s₃) hR).trans
        (congrArg (_ ≫ ·) (stagePush_rawComp sys s₂ s₃ h23))).symm))

private noncomputable def stageMorRaw
    (sys : FilteredBaseChangeSystem.{u, v, w} ringDiagram.{u, v, w} ringCocone.{u, v, w})
    {A B : SPGrothendieck sys} (f : SPGrothendieckHom sys A B) : StageRaw sys A B :=
  ⟨B.idx.val, f.base.down.down, le_rfl, f.fiber ≫ (sys.stepId B.idx).inv.app B.obj.1⟩

private noncomputable def stageInvRaw
    (sys : FilteredBaseChangeSystem.{u, v, w} ringDiagram.{u, v, w} ringCocone.{u, v, w})
    {A B : SPGrothendieck sys} (f : SPGrothendieckHom sys A B) (hf : IsIso f.fiber) :
    StageRaw sys B A :=
  ⟨B.idx.val, le_rfl, f.base.down.down,
    (sys.stepId B.idx).hom.app B.obj.1 ≫ @CategoryTheory.inv _ _ _ _ f.fiber hf⟩

private theorem reflect_iso_to_stage
    (sys : FilteredBaseChangeSystem.{u, v, w} ringDiagram.{u, v, w} ringCocone.{u, v, w})
    (X Y : HoSmoothProperDGCat.{u} ((ringDiagram.{u, v, w}).obj ⟨0⟩))
    (e : (spCocartesian sys).Q.obj ⟨⟨0⟩, X⟩ ≅ (spCocartesian sys).Q.obj ⟨⟨0⟩, Y⟩) :
    ∃ N : ℕ, Nonempty
      ((sys.step (natHom.{v, w} (Nat.zero_le N))).functor.obj X.1 ≅
       (sys.step (natHom.{v, w} (Nat.zero_le N))).functor.obj Y.1) := by
  let F : SPGrothendieck sys ⥤ StageQuotObj sys :=
    { obj := fun A => ⟨A⟩
      map := fun f => Quotient.mk _ (stageMorRaw sys f)
      map_id := fun A => Quotient.sound (by
        let rId : StageRaw sys A A :=
          ⟨A.idx.val, le_rfl, le_rfl, 𝟙 ((sys.step (natHom.{v, w} le_rfl)).functor.obj A.obj.1)⟩
        refine ⟨A.idx.val, le_rfl, le_rfl,
          (stagePush_id sys (stageMorRaw sys (𝟙 A))).trans
            (Eq.trans ?_ (stagePush_id sys rId).symm)⟩
        exact Iso.hom_inv_id_app (sys.stepId A.idx) A.obj.1)
      map_comp := fun {A B C} f g => Quotient.sound (by
        have hBC : max B.idx.val C.idx.val ≤ C.idx.val :=
          Nat.max_le.mpr ⟨g.base.down.down, le_rfl⟩
        refine ⟨C.idx.val, le_rfl, hBC, ?_⟩
        have hl := sys.left_unitor g.base B.obj.1
        simp only [eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id] at hl
        have hcancel : (sys.step g.base).functor.map ((sys.stepId B.idx).inv.app B.obj.1) ≫
            (sys.stepComp (natHom.{v, w} (le_refl B.idx.val)) g.base).hom.app B.obj.1 = 𝟙 _ := by
          change (sys.step g.base).functor.map ((sys.stepId B.idx).inv.app B.obj.1) ≫
            (sys.stepComp (𝟙 B.idx) g.base).hom.app B.obj.1 = 𝟙 _
          rw [hl, ← (sys.step g.base).functor.map_comp, Iso.inv_hom_id_app,
            (sys.step g.base).functor.map_id]
        have h1 : stagePush sys (stageMorRaw sys f) g.base.down.down =
            (sys.stepComp f.base g.base).inv.app A.obj.1 ≫
              (sys.step g.base).functor.map f.fiber :=
          congrArg ((sys.stepComp f.base g.base).inv.app A.obj.1 ≫ ·)
            (((congrArg (· ≫ _) ((sys.step g.base).functor.map_comp
              f.fiber ((sys.stepId B.idx).inv.app B.obj.1))).trans
                (Category.assoc _ _ _)).trans
                  ((congrArg (_ ≫ ·) hcancel).trans (Category.comp_id _)))
        have h2 : (stageMorRaw sys (f ≫ g)).mor =
            stagePush sys (stageMorRaw sys f) g.base.down.down ≫ (stageMorRaw sys g).mor :=
          (Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
              ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (stageMorRaw sys g).mor) h1.symm)))
        have hL := stagePush_id sys (stageMorRaw sys (f ≫ g))
        have hR := stagePush_rawComp sys (stageMorRaw sys f) (stageMorRaw sys g) hBC
        have hG := stagePush_id sys (stageMorRaw sys g)
        exact hL.trans (h2.trans ((congrArg (_ ≫ ·) hG.symm).trans hR.symm))) }
  have hF : (spCocartesian sys).IsInvertedBy F := fun A B f hf => by
    have _ : IsIso f.fiber := hf
    have hBB : max B.idx.val B.idx.val ≤ B.idx.val := Nat.max_le.mpr ⟨le_rfl, le_rfl⟩
    refine ⟨⟨Quotient.mk _ (stageInvRaw sys f hf),
      Quotient.sound ⟨B.idx.val, hBB, f.base.down.down, ?_⟩,
      Quotient.sound ⟨B.idx.val, hBB, le_rfl, ?_⟩⟩⟩
    · have hR := stagePush_rawComp sys (stageMorRaw sys f) (stageInvRaw sys f hf) hBB
      have h1 := stagePush_id sys (stageMorRaw sys f)
      have h2 := stagePush_id sys (stageInvRaw sys f hf)
      have hI := stagePush_id_mor sys A f.base.down.down
      have hm : (stageMorRaw sys f).mor ≫ (stageInvRaw sys f hf).mor = 𝟙 _ :=
        (Category.assoc _ _ _).trans
          ((congrArg (f.fiber ≫ ·)
            (Iso.inv_hom_id_app_assoc (sys.stepId B.idx) B.obj.1 (inv f.fiber))).trans
            (IsIso.hom_inv_id f.fiber))
      exact hR.trans ((congrArg₂ (· ≫ ·) h1 h2).trans (hm.trans hI.symm))
    · have hR := stagePush_rawComp sys (stageInvRaw sys f hf) (stageMorRaw sys f) hBB
      have h1 := stagePush_id sys (stageInvRaw sys f hf)
      have h2 := stagePush_id sys (stageMorRaw sys f)
      have hI := stagePush_id_mor sys B le_rfl
      have hm : (stageInvRaw sys f hf).mor ≫ (stageMorRaw sys f).mor = 𝟙 _ :=
        (Category.assoc _ _ _).trans
          ((congrArg ((sys.stepId B.idx).hom.app B.obj.1 ≫ ·)
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ _) (IsIso.inv_hom_id f.fiber)).trans (Category.id_comp _)))).trans
            (Iso.hom_inv_id_app (sys.stepId B.idx) B.obj.1))
      exact hR.trans ((congrArg₂ (· ≫ ·) h1 h2).trans (hm.trans hI.symm))
  let L := Localization.lift F hF (spCocartesian sys).Q
  let fac := Localization.fac F hF (spCocartesian sys).Q
  let A0 : SPGrothendieck sys := ⟨⟨0⟩, X⟩
  let B0 : SPGrothendieck sys := ⟨⟨0⟩, Y⟩
  let eQ : F.obj A0 ≅ F.obj B0 := (fac.app A0).symm ≪≫ L.mapIso e ≪≫ fac.app B0
  obtain ⟨sf, hsf⟩ := Quotient.exists_rep eQ.hom
  obtain ⟨sg, hsg⟩ := Quotient.exists_rep eQ.inv
  have hfg : (Quotient.mk _ sf : F.obj A0 ⟶ F.obj B0) ≫ Quotient.mk _ sg = 𝟙 (F.obj A0) := by
    rw [hsf, hsg, eQ.hom_inv_id]
  have hgf : (Quotient.mk _ sg : F.obj B0 ⟶ F.obj A0) ≫ Quotient.mk _ sf = 𝟙 (F.obj B0) := by
    rw [hsg, hsf, eQ.inv_hom_id]
  obtain ⟨m₁, hm₁l, hm₁r, he₁⟩ := Quotient.exact hfg
  obtain ⟨m₂, hm₂l, hm₂r, he₂⟩ := Quotient.exact hgf
  let N := max m₁ m₂
  have hk₁ : m₁ ≤ N := Nat.le_max_left m₁ m₂
  have hk₂ : m₂ ≤ N := Nat.le_max_right m₁ m₂
  have hfgN : max sf.stg sg.stg ≤ N := hm₁l.trans hk₁
  have hgfN : max sg.stg sf.stg ≤ N := hm₂l.trans hk₂
  refine ⟨N, ⟨
    { hom := stagePush sys sf ((Nat.le_max_left sf.stg sg.stg).trans hfgN)
      inv := stagePush sys sg ((Nat.le_max_right sf.stg sg.stg).trans hfgN)
      hom_inv_id := by
        let idA : StageRaw sys A0 A0 :=
          ⟨0, le_rfl, le_rfl, 𝟙 ((sys.step (natHom.{v, w} le_rfl)).functor.obj A0.obj.1)⟩
        have he₁' : stagePush sys (stageRawComp sys sf sg) hm₁l = stagePush sys idA hm₁r := he₁
        have e1 : stagePush sys (A := A0) (B := A0)
            ⟨m₁, Nat.zero_le m₁, Nat.zero_le m₁,
              stagePush sys (stageRawComp sys sf sg) hm₁l⟩ hk₁ =
            stagePush sys (A := A0) (B := A0)
              ⟨m₁, Nat.zero_le m₁, Nat.zero_le m₁, stagePush sys idA hm₁r⟩ hk₁ := by
          rw [he₁']
        exact (stagePush_rawComp sys sf sg hfgN).symm.trans
          ((stagePush_comp sys (stageRawComp sys sf sg) hm₁l hk₁).symm.trans
            (e1.trans ((stagePush_comp sys idA hm₁r hk₁).trans
              (stagePush_id_mor sys A0 (Nat.zero_le N)))))
      inv_hom_id := by
        let idB : StageRaw sys B0 B0 :=
          ⟨0, le_rfl, le_rfl, 𝟙 ((sys.step (natHom.{v, w} le_rfl)).functor.obj B0.obj.1)⟩
        have he₂' : stagePush sys (stageRawComp sys sg sf) hm₂l = stagePush sys idB hm₂r := he₂
        have e2 : stagePush sys (A := B0) (B := B0)
            ⟨m₂, Nat.zero_le m₂, Nat.zero_le m₂,
              stagePush sys (stageRawComp sys sg sf) hm₂l⟩ hk₂ =
            stagePush sys (A := B0) (B := B0)
              ⟨m₂, Nat.zero_le m₂, Nat.zero_le m₂, stagePush sys idB hm₂r⟩ hk₂ := by
          rw [he₂']
        exact (stagePush_rawComp sys sg sf hgfN).symm.trans
          ((stagePush_comp sys (stageRawComp sys sg sf) hm₂l hk₂).symm.trans
            (e2.trans ((stagePush_comp sys idB hm₂r hk₂).trans
              (stagePush_id_mor sys B0 (Nat.zero_le N))))) }⟩⟩

private def h0Setoid {R : Type u} [CommRing R] (T : DGCat.{u} R) : Setoid T.Obj where
  r := IsH0Iso T
  iseqv :=
    { refl := fun x => ⟨T.idElem x, T.idElem x, 0, 0, T.id_closed x, T.id_closed x,
        by rw [T.id_comp, sub_self, map_zero], by rw [T.id_comp, sub_self, map_zero]⟩
      symm := fun ⟨u, v, h₁, h₂, hu, hv, hh₁, hh₂⟩ => ⟨v, u, h₂, h₁, hv, hu, hh₂, hh₁⟩
      trans := fun {x y z} ⟨u₁, v₁, a₁, a₂, hu₁, hv₁, ha₁, ha₂⟩
          ⟨u₂, v₂, b₁, b₂, hu₂, hv₂, hb₁, hb₂⟩ => by
        have h0 : koszulSign 0 = 1 := if_pos Even.zero
        have dcomp0 : ∀ {p q r : T.Obj} (g : (T.hom q r).obj 0) (f : (T.hom p q).obj 0),
            (T.hom q r).diff 0 g = 0 → (T.hom p q).diff 0 f = 0 →
            (T.hom p r).diff 0 (T.comp (zero_add 0) g f) = 0 := fun g f hg hf => by
          rw [T.diff_comp (zero_add 0) g f, hg, hf, LinearMap.map_zero₂, map_zero,
            smul_zero, add_zero]
        have dl : ∀ {p q r : T.Obj} (g : (T.hom q r).obj 0) (h : (T.hom p q).obj (-1)),
            (T.hom q r).diff 0 g = 0 →
            (T.hom p r).diff (-1) (T.comp (zero_add (-1)) g h) =
              T.comp (zero_add 0) g ((T.hom p q).diff (-1) h) := fun g h hg => by
          have hd := T.diff_comp (zero_add (-1)) g h
          rw [hg, LinearMap.map_zero₂, zero_add, h0, one_smul] at hd
          exact hd
        have dr : ∀ {p q r : T.Obj} (h : (T.hom q r).obj (-1)) (f : (T.hom p q).obj 0),
            (T.hom p q).diff 0 f = 0 →
            (T.hom p r).diff (-1) (T.comp (add_zero (-1)) h f) =
              T.comp (zero_add 0) ((T.hom q r).diff (-1) h) f := fun h f hf => by
          have hd := T.diff_comp (add_zero (-1)) h f
          rw [hf, map_zero, smul_zero, add_zero] at hd
          exact hd
        refine ⟨T.comp (zero_add 0) u₂ u₁, T.comp (zero_add 0) v₁ v₂,
          T.comp (add_zero (-1)) (T.comp (zero_add (-1)) v₁ b₁) u₁ + a₁,
          T.comp (add_zero (-1)) (T.comp (zero_add (-1)) u₂ a₂) v₂ + b₂,
          dcomp0 u₂ u₁ hu₂ hu₁, dcomp0 v₁ v₂ hv₁ hv₂, ?_, ?_⟩
        · rw [map_add, dr _ u₁ hu₁, dl v₁ b₁ hv₁, ← hb₁, map_sub, LinearMap.map_sub₂,
            T.comp_id, ← ha₁,
            T.comp_assoc (zero_add 0) (zero_add 0) (zero_add 0) (zero_add 0) v₁ v₂,
            ← T.comp_assoc (zero_add 0) (zero_add 0) (zero_add 0) (zero_add 0) v₂ u₂ u₁,
            ← T.comp_assoc (zero_add 0) (zero_add 0) (zero_add 0) (zero_add 0) v₁ _ u₁]
          abel
        · rw [map_add, dr _ v₂ hv₂, dl u₂ a₂ hu₂, ← ha₂, map_sub, LinearMap.map_sub₂,
            T.comp_id, ← hb₂,
            T.comp_assoc (zero_add 0) (zero_add 0) (zero_add 0) (zero_add 0) u₂ u₁,
            ← T.comp_assoc (zero_add 0) (zero_add 0) (zero_add 0) (zero_add 0) u₁ v₁ v₂,
            ← T.comp_assoc (zero_add 0) (zero_add 0) (zero_add 0) (zero_add 0) u₂ _ v₂]
          abel }

private theorem map_isH0Iso {R : Type u} [CommRing R] {T₁ T₂ : DGCat.{u} R}
    (F : T₁ ⟶ T₂) {x y : T₁.Obj} (h : IsH0Iso T₁ x y) :
    IsH0Iso T₂ (F.onObj x) (F.onObj y) := by
  obtain ⟨u, v, h₁, h₂, hu, hv, hh₁, hh₂⟩ := h
  refine ⟨(F.onHom x y).app 0 u, (F.onHom y x).app 0 v,
    (F.onHom x x).app (-1) h₁, (F.onHom y y).app (-1) h₂,
    by rw [← (F.onHom x y).comm, hu, map_zero],
    by rw [← (F.onHom y x).comm, hv, map_zero], ?_, ?_⟩
  · rw [← F.map_comp, ← F.map_id, ← map_sub, hh₁]; exact (F.onHom x x).comm (-1) h₁
  · rw [← F.map_comp, ← F.map_id, ← map_sub, hh₂]; exact (F.onHom y y).comm (-1) h₂

private theorem quasiIso_zero {R : Type u} [CommRing R] {M N : CochainMod.{u} R}
    {f : CochainHom M N} (hf : IsQuasiIso f) :
    (∀ y : N.obj 0, N.diff 0 y = 0 →
      ∃ (x : M.obj 0) (z : N.obj (-1)),
        M.diff 0 x = 0 ∧ f.app 0 x + cochainCast N (neg_add_cancel 1) (N.diff (-1) z) = y) ∧
    (∀ x : M.obj 0, M.diff 0 x = 0 →
      (∃ z : N.obj (-1), cochainCast N (neg_add_cancel 1) (N.diff (-1) z) = f.app 0 x) →
      ∃ w : M.obj (-1), cochainCast M (neg_add_cancel 1) (M.diff (-1) w) = x) := by
  have he : (-1 : ℤ) + 1 = 0 := neg_add_cancel 1
  refine ⟨fun y hy => ?_, fun x hx ⟨z, hz⟩ => ?_⟩
  · obtain ⟨x₀, z, hx₀, hxz⟩ := hf.1 (-1) (cochainCast N he.symm y)
      (by rw [cochainCast_apply_diff, hy, map_zero])
    refine ⟨cochainCast M he x₀, z, by rw [cochainCast_apply_diff, hx₀, map_zero], ?_⟩
    have h1 := congrArg (cochainCast N he) hxz
    rw [map_add, cochainCast_trans, cochainCast_self] at h1
    have h2 : cochainCast N he (f.app (-1 + 1) x₀) = f.app 0 (cochainCast M he x₀) :=
      @Eq.rec ℤ (-1 + 1) (fun t et => cochainCast N et (f.app (-1 + 1) x₀) =
        f.app t (cochainCast M et x₀)) rfl 0 he
    exact (congrArg (· + _) h2.symm).trans h1
  · have hz' : N.diff (-1) z = f.app (-1 + 1) (cochainCast M he.symm x) := by
      have h1 := congrArg (cochainCast N he.symm) hz
      rw [cochainCast_trans, cochainCast_self] at h1
      exact h1.trans (@Eq.rec ℤ 0 (fun t et => cochainCast N et (f.app 0 x) =
        f.app t (cochainCast M et x)) rfl (-1 + 1) he.symm)
    obtain ⟨w, hw⟩ := hf.2 (-1) (cochainCast M he.symm x)
      (by rw [cochainCast_apply_diff, hx, map_zero]) ⟨z, hz'⟩
    exact ⟨w, by rw [hw, cochainCast_trans, cochainCast_self]⟩

private theorem reflect_isH0Iso {R : Type u} [CommRing R] {T₁ T₂ : DGCat.{u} R}
    (F : T₁ ⟶ T₂) (hF : quasiEquiv R F) {x y : T₁.Obj}
    (h : IsH0Iso T₂ (F.onObj x) (F.onObj y)) : IsH0Iso T₁ x y := by
  obtain ⟨u₂, v₂, h₁, h₂, hu₂, hv₂, hh₁, hh₂⟩ := h
  have hh₁' : T₂.comp (zero_add 0) v₂ u₂ - T₂.idElem (F.onObj x) = _ := hh₁
  have hh₂' : T₂.comp (zero_add 0) u₂ v₂ - T₂.idElem (F.onObj y) = _ := hh₂
  have h0 : koszulSign 0 = 1 := if_pos Even.zero
  have c0 : ∀ {C : CochainMod.{u} R} (z : C.obj (-1)),
      cochainCast C (neg_add_cancel 1) (C.diff (-1) z) = C.diff (-1) z := fun _ => rfl
  obtain ⟨u, b₁, hu, hub⟩ := (quasiIso_zero (hF.1 x y)).1 u₂ hu₂
  obtain ⟨v, b₂, hv, hvb⟩ := (quasiIso_zero (hF.1 y x)).1 v₂ hv₂
  have dl2 : ∀ {p q r : T₂.Obj} (g : (T₂.hom q r).obj 0) (b : (T₂.hom p q).obj (-1)),
      (T₂.hom q r).diff 0 g = 0 →
      (T₂.hom p r).diff (-1) (T₂.comp (zero_add (-1)) g b) =
        T₂.comp (zero_add 0) g (cochainCast _ (neg_add_cancel 1) ((T₂.hom p q).diff (-1) b)) :=
    fun g b hg => by
      have hd := T₂.diff_comp (zero_add (-1)) g b
      rw [hg, LinearMap.map_zero₂, zero_add, h0, one_smul] at hd; exact hd
  have dr2 : ∀ {p q r : T₂.Obj} (b : (T₂.hom q r).obj (-1)) (f : (T₂.hom p q).obj 0),
      (T₂.hom p q).diff 0 f = 0 →
      (T₂.hom p r).diff (-1) (T₂.comp (add_zero (-1)) b f) =
        T₂.comp (zero_add 0) (cochainCast _ (neg_add_cancel 1) ((T₂.hom q r).diff (-1) b)) f :=
    fun b f hf => by
      have hd := T₂.diff_comp (add_zero (-1)) b f
      rw [hf, map_zero, smul_zero, add_zero] at hd; exact hd
  have hfu : (T₂.hom (F.onObj x) (F.onObj y)).diff 0 ((F.onHom x y).app 0 u) = 0 := by
    rw [← (F.onHom x y).comm 0 u, hu, map_zero]
  have hfv : (T₂.hom (F.onObj y) (F.onObj x)).diff 0 ((F.onHom y x).app 0 v) = 0 := by
    rw [← (F.onHom y x).comm 0 v, hv, map_zero]
  have hz₁ : (T₁.hom x x).diff 0 (T₁.comp (zero_add 0) v u - T₁.idElem x) = 0 := by
    rw [map_sub, T₁.diff_comp (zero_add 0) v u, hv, hu, LinearMap.map_zero₂, map_zero,
      smul_zero, add_zero, T₁.id_closed, sub_self]
  have hz₂ : (T₁.hom y y).diff 0 (T₁.comp (zero_add 0) u v - T₁.idElem y) = 0 := by
    rw [map_sub, T₁.diff_comp (zero_add 0) u v, hu, hv, LinearMap.map_zero₂, map_zero,
      smul_zero, add_zero, T₁.id_closed, sub_self]
  have eu : cochainCast _ (neg_add_cancel 1) ((T₂.hom (F.onObj x) (F.onObj y)).diff (-1) b₁) =
      u₂ - (F.onHom x y).app 0 u := eq_sub_of_add_eq' hub
  have ev : cochainCast _ (neg_add_cancel 1) ((T₂.hom (F.onObj y) (F.onObj x)).diff (-1) b₂) =
      v₂ - (F.onHom y x).app 0 v := eq_sub_of_add_eq' hvb
  have alg : ∀ {G : Type u} [AddCommGroup G] (a b c e : G),
      a - e - (b - c) - (a - b) = c - e := fun _ _ _ _ => by abel
  let fu0 := (F.onHom x y).app 0 u
  let fv0 := (F.onHom y x).app 0 v
  obtain ⟨c₁, hc₁⟩ := (quasiIso_zero (hF.1 x x)).2 (T₁.comp (zero_add 0) v u - T₁.idElem x) hz₁
    ⟨h₁ - T₂.comp (zero_add (-1)) fv0 b₁ - T₂.comp (add_zero (-1)) b₂ u₂, by
      have p1 : (T₂.hom (F.onObj x) (F.onObj x)).diff (-1) (T₂.comp (zero_add (-1)) fv0 b₁) =
          T₂.comp (zero_add 0) fv0 u₂ - T₂.comp (zero_add 0) fv0 fu0 :=
        (dl2 fv0 b₁ hfv).trans ((congrArg (T₂.comp (zero_add 0) fv0) eu).trans
          ((T₂.comp (zero_add 0) fv0).map_sub u₂ fu0))
      have p2 : (T₂.hom (F.onObj x) (F.onObj x)).diff (-1) (T₂.comp (add_zero (-1)) b₂ u₂) =
          T₂.comp (zero_add 0) v₂ u₂ - T₂.comp (zero_add 0) fv0 u₂ :=
        (dr2 b₂ u₂ hu₂).trans ((congrArg (fun t => T₂.comp (zero_add 0) t u₂) ev).trans
          (LinearMap.map_sub₂ (T₂.comp (zero_add 0)) v₂ fv0 u₂))
      have p3 : (F.onHom x x).app 0 (T₁.comp (zero_add 0) v u - T₁.idElem x) =
          T₂.comp (zero_add 0) fv0 fu0 - T₂.idElem (F.onObj x) :=
        (((F.onHom x x).app 0).map_sub _ _).trans
          (congrArg₂ (· - ·) (F.map_comp (zero_add 0) v u) (F.map_id x))
      rw [c0, map_sub, map_sub, ← hh₁', p1, p2, p3]
      exact alg _ _ _ _⟩
  obtain ⟨c₂, hc₂⟩ := (quasiIso_zero (hF.1 y y)).2 (T₁.comp (zero_add 0) u v - T₁.idElem y) hz₂
    ⟨h₂ - T₂.comp (zero_add (-1)) fu0 b₂ - T₂.comp (add_zero (-1)) b₁ v₂, by
      have q1 : (T₂.hom (F.onObj y) (F.onObj y)).diff (-1) (T₂.comp (zero_add (-1)) fu0 b₂) =
          T₂.comp (zero_add 0) fu0 v₂ - T₂.comp (zero_add 0) fu0 fv0 :=
        (dl2 fu0 b₂ hfu).trans ((congrArg (T₂.comp (zero_add 0) fu0) ev).trans
          ((T₂.comp (zero_add 0) fu0).map_sub v₂ fv0))
      have q2 : (T₂.hom (F.onObj y) (F.onObj y)).diff (-1) (T₂.comp (add_zero (-1)) b₁ v₂) =
          T₂.comp (zero_add 0) u₂ v₂ - T₂.comp (zero_add 0) fu0 v₂ :=
        (dr2 b₁ v₂ hv₂).trans ((congrArg (fun t => T₂.comp (zero_add 0) t v₂) eu).trans
          (LinearMap.map_sub₂ (T₂.comp (zero_add 0)) u₂ fu0 v₂))
      have q3 : (F.onHom y y).app 0 (T₁.comp (zero_add 0) u v - T₁.idElem y) =
          T₂.comp (zero_add 0) fu0 fv0 - T₂.idElem (F.onObj y) :=
        (((F.onHom y y).app 0).map_sub _ _).trans
          (congrArg₂ (· - ·) (F.map_comp (zero_add 0) u v) (F.map_id y))
      rw [c0, map_sub, map_sub, ← hh₂', q1, q2, q3]
      exact alg _ _ _ _⟩
  exact ⟨u, v, c₁, c₂, hu, hv, hc₁.symm, hc₂.symm⟩

private theorem h0Iso_of_hoIso {R : Type u} [CommRing R] {T₁ T₂ : DGCat.{u} R}
    (e : (quasiEquiv R).Q.obj T₁ ≅ (quasiEquiv R).Q.obj T₂)
    (hsub : Subsingleton T₁.Obj) (x y : T₂.Obj) : IsH0Iso T₂ x y := by
  let pi0 : DGCat.{u} R ⥤ Type u :=
    { obj := fun T => Quotient (h0Setoid T)
      map := fun {T₁ T₂} F => TypeCat.ofHom (Quotient.lift
        (fun a => Quotient.mk (h0Setoid T₂) (F.onObj a))
        (fun _ _ h => Quotient.sound (map_isH0Iso F h)))
      map_id := fun _ => by ext q; exact Quotient.inductionOn q (fun _ => rfl)
      map_comp := fun _ _ => by ext q; exact Quotient.inductionOn q (fun _ => rfl) }
  have hpi0 : (quasiEquiv R).IsInvertedBy pi0 := fun _ _ F hF => by
    rw [CategoryTheory.isIso_iff_bijective]
    refine ⟨fun q₁ q₂ h => Quotient.inductionOn₂ q₁ q₂
        (fun a b h => Quotient.sound (reflect_isH0Iso F hF (Quotient.exact h))) h,
      fun q => Quotient.inductionOn q (fun b => by
        obtain ⟨a, ha⟩ := hF.2 b
        exact ⟨Quotient.mk _ a, Quotient.sound ha⟩)⟩
  let L := Localization.lift pi0 hpi0 (quasiEquiv R).Q
  let fac := Localization.fac pi0 hpi0 (quasiEquiv R).Q
  let tot : pi0.obj T₂ ≅ pi0.obj T₁ := (fac.app T₂).symm ≪≫ L.mapIso e.symm ≪≫ fac.app T₁
  have hs1 : Subsingleton (pi0.obj T₁) :=
    ⟨fun q₁ q₂ => Quotient.inductionOn₂ q₁ q₂ (fun a b => congrArg (Quotient.mk _) (hsub.elim a b))⟩
  have hqx : tot.hom (Quotient.mk (h0Setoid T₂) x) = tot.hom (Quotient.mk (h0Setoid T₂) y) :=
    hs1.elim _ _
  have hxy : (Quotient.mk (h0Setoid T₂) x : pi0.obj T₂) = Quotient.mk (h0Setoid T₂) y := by
    have h1 := congrArg tot.inv hqx
    have hx : tot.inv (tot.hom (Quotient.mk (h0Setoid T₂) x)) = Quotient.mk (h0Setoid T₂) x :=
      ConcreteCategory.congr_hom tot.hom_inv_id _
    have hy : tot.inv (tot.hom (Quotient.mk (h0Setoid T₂) y)) = Quotient.mk (h0Setoid T₂) y :=
      ConcreteCategory.congr_hom tot.hom_inv_id _
    exact hx.symm.trans (h1.trans hy)
  exact Quotient.exact hxy

private noncomputable def stageEF : Bool → R0.{u} := fun b => if b then 0 else 1

private noncomputable def stageET : Bool → R0.{u} := fun b => if b then 1 else 0

private noncomputable abbrev StageQN (N : ℕ) :=
  LinearMap.range (idempEnd
    (algebraMap BaseRing.{u} (StageRing.{u} N) (xBar.{u} N))
    (algebraMap BaseRing.{u} (StageRing.{u} N) (yBar.{u} N)))

private theorem stageMapIdem (N : ℕ) (v : Bool → R0.{u}) :
    (fun b : Bool => stageHom.{u} (Nat.zero_le N) (idempEnd (x0.{u} N) (y0.{u} N) v b)) =
      idempEnd
        (algebraMap BaseRing.{u} (StageRing.{u} N) (xBar.{u} N))
        (algebraMap BaseRing.{u} (StageRing.{u} N) (yBar.{u} N))
        (fun b => stageHom.{u} (Nat.zero_le N) (v b)) :=
  let φ := stageHom.{u} (Nat.zero_le N)
  let hφx : φ (x0.{u} N) = algebraMap BaseRing.{u} (StageRing.{u} N) (xBar.{u} N) :=
    stageHom_algebraMap (Nat.zero_le N) (xBar.{u} N)
  let hφy : φ (y0.{u} N) = algebraMap BaseRing.{u} (StageRing.{u} N) (yBar.{u} N) :=
    stageHom_algebraMap (Nat.zero_le N) (yBar.{u} N)
  have hx2 : φ (x0.{u} N ^ 2) = algebraMap BaseRing.{u} (StageRing.{u} N) (xBar.{u} N) ^ 2 :=
    (map_pow φ (x0.{u} N) 2).trans (congrArg (· ^ 2) hφx)
  funext (fun b => Bool.casesOn b
    ((map_sub φ _ _).trans (congrArg₂ (· - ·)
      ((map_mul φ _ _).trans (congrArg (· * φ (v false)) hx2))
      ((map_mul φ _ _).trans (congrArg (· * φ (v true)) hφy))))
    ((map_add φ _ _).trans (congrArg₂ (· + ·)
      ((map_mul φ _ _).trans (congrArg (· * φ (v false))
        ((map_mul φ _ _).trans (congrArg₂ (· * ·) hφx hφy))))
      ((map_mul φ _ _).trans (congrArg (· * φ (v true))
        ((map_sub φ _ _).trans (congrArg₂ (· - ·) (map_one φ) hx2)))))))

private noncomputable def stageMapP (N : ℕ) (p : projMod.{u} (some N)) : StageQN.{u} N :=
  let p' : LinearMap.range (idempEnd (x0.{u} N) (y0.{u} N)) := p
  ⟨fun b => stageHom.{u} (Nat.zero_le N) (p'.1 b),
    Exists.elim p'.2 (fun (v : Bool → R0.{u}) hv =>
      ⟨fun b => stageHom.{u} (Nat.zero_le N) (v b),
        (stageMapIdem.{u} N v).symm.trans
          (congrArg (fun (w : Bool → R0.{u}) (b : Bool) =>
            stageHom.{u} (Nat.zero_le N) (w b)) hv)⟩)⟩

private noncomputable def stageEvTo (N : ℕ) :
    let _ : Algebra R0.{u} (StageRing.{u} N) := RingHom.toAlgebra (stageHom.{u} (Nat.zero_le N))
    TensorProduct R0.{u} (StageRing.{u} N)
      ((catB.{u}.hom (ULift.up none) (ULift.up (some N))).obj 0) →ₗ[StageRing.{u} N]
      (StageRing.{u} N →ₗ[StageRing.{u} N] StageQN.{u} N) :=
  let SN := StageRing.{u} N
  let r1 : R0.{u} := 1
  let φ : R0.{u} →+* SN := stageHom.{u} (Nat.zero_le N)
  let _ : Algebra R0.{u} SN := RingHom.toAlgebra φ
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun s =>
        { toFun := fun f =>
            { toFun := fun t => (t * s) • stageMapP.{u} N (f ⟨rfl⟩ r1)
              map_add' := fun t₁ t₂ =>
                (congrArg (· • stageMapP.{u} N (f ⟨rfl⟩ r1)) (add_mul t₁ t₂ s)).trans
                  (add_smul (t₁ * s) (t₂ * s) _)
              map_smul' := fun t₁ t₂ =>
                (congrArg (· • stageMapP.{u} N (f ⟨rfl⟩ r1)) (mul_assoc t₁ t₂ s)).trans
                  (mul_smul t₁ (t₂ * s) _) }
          map_add' := fun f₁ f₂ => LinearMap.ext (fun t => Subtype.ext (funext (fun b =>
            (congrArg ((t * s) * ·) (map_add φ ((f₁ ⟨rfl⟩ r1).1 b) ((f₂ ⟨rfl⟩ r1).1 b))).trans
              (mul_add (t * s) _ _))))
          map_smul' := fun r f => LinearMap.ext (fun t => Subtype.ext (funext (fun b =>
            (congrArg ((t * s) * ·) (map_mul φ r ((f ⟨rfl⟩ r1).1 b))).trans
              (mul_left_comm (t * s) (φ r) _)))) }
      map_add' := fun s₁ s₂ => LinearMap.ext (fun f => LinearMap.ext (fun t =>
        (congrArg (· • stageMapP.{u} N (f ⟨rfl⟩ r1)) (mul_add t s₁ s₂)).trans
          (add_smul (t * s₁) (t * s₂) _)))
      map_smul' := fun s₁ s₂ => LinearMap.ext (fun f => LinearMap.ext (fun t =>
        (congrArg (· • stageMapP.{u} N (f ⟨rfl⟩ r1)) (mul_left_comm t s₁ s₂)).trans
          (mul_smul s₁ (t * s₂) _))) }

private noncomputable def stageEvFrom (N : ℕ) :
    let _ : Algebra R0.{u} (StageRing.{u} N) := RingHom.toAlgebra (stageHom.{u} (Nat.zero_le N))
    TensorProduct R0.{u} (StageRing.{u} N)
      ((catB.{u}.hom (ULift.up (some N)) (ULift.up none)).obj 0) →ₗ[StageRing.{u} N]
      (StageQN.{u} N →ₗ[StageRing.{u} N] StageRing.{u} N) :=
  let SN := StageRing.{u} N
  let φ : R0.{u} →+* SN := stageHom.{u} (Nat.zero_le N)
  let _ : Algebra R0.{u} SN := RingHom.toAlgebra φ
  let pF := projRet (some N) stageEF.{u}
  let pT := projRet (some N) stageET.{u}
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun s =>
        { toFun := fun g =>
            { toFun := fun q => s * (q.1 false * φ (g ⟨rfl⟩ pF) + q.1 true * φ (g ⟨rfl⟩ pT))
              map_add' := fun q₁ q₂ =>
                (congrArg (s * ·) ((congrArg₂ (· + ·)
                  (add_mul (q₁.1 false) (q₂.1 false) (φ (g ⟨rfl⟩ pF)))
                  (add_mul (q₁.1 true) (q₂.1 true) (φ (g ⟨rfl⟩ pT)))).trans
                  (add_add_add_comm _ _ _ _))).trans (mul_add s _ _)
              map_smul' := fun t q =>
                (congrArg (s * ·) ((congrArg₂ (· + ·)
                  (mul_assoc t (q.1 false) (φ (g ⟨rfl⟩ pF)))
                  (mul_assoc t (q.1 true) (φ (g ⟨rfl⟩ pT)))).trans
                  (mul_add t _ _).symm)).trans (mul_left_comm s t _) }
          map_add' := fun g₁ g₂ => LinearMap.ext (fun q =>
            (congrArg (s * ·) ((congrArg₂ (· + ·)
              ((congrArg (q.1 false * ·) (map_add φ (g₁ ⟨rfl⟩ pF) (g₂ ⟨rfl⟩ pF))).trans
                (mul_add (q.1 false) _ _))
              ((congrArg (q.1 true * ·) (map_add φ (g₁ ⟨rfl⟩ pT) (g₂ ⟨rfl⟩ pT))).trans
                (mul_add (q.1 true) _ _))).trans (add_add_add_comm _ _ _ _))).trans
              (mul_add s _ _))
          map_smul' := fun r g => LinearMap.ext (fun q =>
            (congrArg (s * ·) ((congrArg₂ (· + ·)
              ((congrArg (q.1 false * ·) (map_mul φ r (g ⟨rfl⟩ pF))).trans
                (mul_left_comm (q.1 false) (φ r) _))
              ((congrArg (q.1 true * ·) (map_mul φ r (g ⟨rfl⟩ pT))).trans
                (mul_left_comm (q.1 true) (φ r) _))).trans (mul_add (φ r) _ _).symm)).trans
              (mul_left_comm s (φ r) _)) }
      map_add' := fun s₁ s₂ => LinearMap.ext (fun _ => LinearMap.ext (fun _ => add_mul s₁ s₂ _))
      map_smul' := fun s₁ s₂ =>
        LinearMap.ext (fun _ => LinearMap.ext (fun _ => mul_assoc s₁ s₂ _)) }

private noncomputable def stageEvNone (N : ℕ) :
    let _ : Algebra R0.{u} (StageRing.{u} N) := RingHom.toAlgebra (stageHom.{u} (Nat.zero_le N))
    TensorProduct R0.{u} (StageRing.{u} N)
      ((catB.{u}.hom (ULift.up none) (ULift.up none)).obj 0) →ₗ[StageRing.{u} N]
      (StageRing.{u} N →ₗ[StageRing.{u} N] StageRing.{u} N) :=
  let SN := StageRing.{u} N
  let r1 : R0.{u} := 1
  let φ : R0.{u} →+* SN := stageHom.{u} (Nat.zero_le N)
  let _ : Algebra R0.{u} SN := RingHom.toAlgebra φ
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun s =>
        { toFun := fun f => LinearMap.lsmul SN SN (s * φ (f ⟨rfl⟩ r1))
          map_add' := fun f₁ f₂ => LinearMap.ext (fun t =>
            (congrArg (· * t) ((congrArg (s * ·) (map_add φ (f₁ ⟨rfl⟩ r1) (f₂ ⟨rfl⟩ r1))).trans
              (mul_add s _ _))).trans (add_mul _ _ t))
          map_smul' := fun r f => LinearMap.ext (fun t =>
            (congrArg (· * t) ((congrArg (s * ·) (map_mul φ r (f ⟨rfl⟩ r1))).trans
              (mul_left_comm s (φ r) _))).trans (mul_assoc (φ r) _ t)) }
      map_add' := fun s₁ s₂ => LinearMap.ext (fun f => LinearMap.ext (fun t =>
        (congrArg (· * t) (add_mul s₁ s₂ (φ (f ⟨rfl⟩ r1)))).trans (add_mul _ _ t)))
      map_smul' := fun s₁ s₂ => LinearMap.ext (fun f => LinearMap.ext (fun t =>
        (congrArg (· * t) (mul_assoc s₁ s₂ (φ (f ⟨rfl⟩ r1)))).trans (mul_assoc s₁ _ t))) }

private noncomputable def stageEvSome (N : ℕ) :
    let _ : Algebra R0.{u} (StageRing.{u} N) := RingHom.toAlgebra (stageHom.{u} (Nat.zero_le N))
    TensorProduct R0.{u} (StageRing.{u} N)
      ((catB.{u}.hom (ULift.up (some N)) (ULift.up (some N))).obj 0) →ₗ[StageRing.{u} N]
      (StageQN.{u} N →ₗ[StageRing.{u} N] StageQN.{u} N) :=
  let SN := StageRing.{u} N
  let φ : R0.{u} →+* SN := stageHom.{u} (Nat.zero_le N)
  let _ : Algebra R0.{u} SN := RingHom.toAlgebra φ
  let pF := projRet (some N) stageEF.{u}
  let pT := projRet (some N) stageET.{u}
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun s =>
        { toFun := fun f =>
            { toFun := fun q =>
                (s * q.1 false) • stageMapP.{u} N (f ⟨rfl⟩ pF) +
                  (s * q.1 true) • stageMapP.{u} N (f ⟨rfl⟩ pT)
              map_add' := fun q₁ q₂ => Subtype.ext (funext (fun b =>
                (congrArg₂ (· + ·)
                  ((congrArg (· * φ ((f ⟨rfl⟩ pF).1 b)) (mul_add s (q₁.1 false) (q₂.1 false))).trans
                    (add_mul _ _ _))
                  ((congrArg (· * φ ((f ⟨rfl⟩ pT).1 b)) (mul_add s (q₁.1 true) (q₂.1 true))).trans
                    (add_mul _ _ _))).trans (add_add_add_comm _ _ _ _)))
              map_smul' := fun t q => Subtype.ext (funext (fun b =>
                (congrArg₂ (· + ·)
                  ((congrArg (· * φ ((f ⟨rfl⟩ pF).1 b)) (mul_left_comm s t (q.1 false))).trans
                    (mul_assoc t _ _))
                  ((congrArg (· * φ ((f ⟨rfl⟩ pT).1 b)) (mul_left_comm s t (q.1 true))).trans
                    (mul_assoc t _ _))).trans (mul_add t _ _).symm)) }
          map_add' := fun f₁ f₂ => LinearMap.ext (fun q => Subtype.ext (funext (fun b =>
            (congrArg₂ (· + ·)
              ((congrArg ((s * q.1 false) * ·)
                (map_add φ ((f₁ ⟨rfl⟩ pF).1 b) ((f₂ ⟨rfl⟩ pF).1 b))).trans (mul_add _ _ _))
              ((congrArg ((s * q.1 true) * ·)
                (map_add φ ((f₁ ⟨rfl⟩ pT).1 b) ((f₂ ⟨rfl⟩ pT).1 b))).trans (mul_add _ _ _))).trans
              (add_add_add_comm _ _ _ _))))
          map_smul' := fun r f => LinearMap.ext (fun q => Subtype.ext (funext (fun b =>
            (congrArg₂ (· + ·)
              ((congrArg ((s * q.1 false) * ·) (map_mul φ r ((f ⟨rfl⟩ pF).1 b))).trans
                (mul_left_comm (s * q.1 false) (φ r) _))
              ((congrArg ((s * q.1 true) * ·) (map_mul φ r ((f ⟨rfl⟩ pT).1 b))).trans
                (mul_left_comm (s * q.1 true) (φ r) _))).trans (mul_add (φ r) _ _).symm))) }
      map_add' := fun s₁ s₂ => LinearMap.ext (fun f => LinearMap.ext (fun q =>
        Subtype.ext (funext (fun b =>
          (congrArg₂ (· + ·)
            ((congrArg (· * φ ((f ⟨rfl⟩ pF).1 b)) (add_mul s₁ s₂ (q.1 false))).trans
              (add_mul _ _ _))
            ((congrArg (· * φ ((f ⟨rfl⟩ pT).1 b)) (add_mul s₁ s₂ (q.1 true))).trans
              (add_mul _ _ _))).trans (add_add_add_comm _ _ _ _)))))
      map_smul' := fun s₁ s₂ => LinearMap.ext (fun f => LinearMap.ext (fun q =>
        Subtype.ext (funext (fun b =>
          (congrArg₂ (· + ·)
            ((congrArg (· * φ ((f ⟨rfl⟩ pF).1 b)) (mul_assoc s₁ s₂ (q.1 false))).trans
              (mul_assoc s₁ _ _))
            ((congrArg (· * φ ((f ⟨rfl⟩ pT).1 b)) (mul_assoc s₁ s₂ (q.1 true))).trans
              (mul_assoc s₁ _ _))).trans (mul_add s₁ _ _).symm)))) }

private noncomputable def rankOneEquivOfStageH0Iso (N : ℕ)
    (h : IsH0Iso (baseChange (stageHom.{u} (Nat.zero_le N)) catB.{u})
      (ULift.up none) (ULift.up (some N))) :
    StageRing.{u} N ≃ₗ[StageRing.{u} N] StageQN.{u} N :=
  let SN := StageRing.{u} N
  let r1 : R0.{u} := 1
  let φ : R0.{u} →+* SN := stageHom.{u} (Nat.zero_le N)
  let _ : Algebra R0.{u} SN := RingHom.toAlgebra φ
  let xN : SN := algebraMap BaseRing.{u} SN (xBar.{u} N)
  let yN : SN := algebraMap BaseRing.{u} SN (yBar.{u} N)
  let eF := stageEF.{u}
  let eT := stageET.{u}
  let evTo := stageEvTo.{u} N
  let evFrom := stageEvFrom.{u} N
  let evNone := stageEvNone.{u} N
  let evSome := stageEvSome.{u} N
  by
    let u := Classical.choose h
    have hv := Classical.choose_spec h
    let v := Classical.choose hv
    have hpair : (evTo u).comp (evFrom v) = LinearMap.id ∧
        (evFrom v).comp (evTo u) = LinearMap.id := by
      obtain ⟨h₁, h₂, _, _, hh₁, hh₂⟩ := Classical.choose_spec hv
      have hd0 : ∀ (a b : catB.{u}.Obj)
          (w : ((baseChange φ catB.{u}).hom a b).obj (-1)),
          ((baseChange φ catB.{u}).hom a b).diff (-1) w = 0 := fun a b w => by
        change LinearMap.baseChange SN (0 : (catB.{u}.hom a b).obj (-1) →ₗ[R0.{u}] _) w = 0
        refine TensorProduct.induction_on w (map_zero _)
          (fun s _ => TensorProduct.tmul_zero _ s)
          (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
      rw [hd0 _ _ h₁, sub_eq_zero] at hh₁
      rw [hd0 _ _ h₂, sub_eq_zero] at hh₂
      have evTo_app : ∀ (s : SN)
          (f : (catB.{u}.hom (ULift.up none) (ULift.up (some N))).obj 0) (t : SN) (b : Bool),
          ((evTo (s ⊗ₜ[R0.{u}] f)) t).1 b =
            (t * s) * φ (((f ⟨rfl⟩ : R0.{u} →ₗ[R0.{u}] projMod.{u} (some N)) r1).1 b) :=
        fun s f t b => by
          have h1 : evTo (s ⊗ₜ[R0.{u}] f) t = (t * s) • stageMapP.{u} N (f ⟨rfl⟩ r1) := by
            dsimp only [evTo, stageEvTo]; rw [TensorProduct.AlgebraTensorModule.lift_tmul]; rfl
          exact (congrArg (fun z : StageQN.{u} N => z.1 b) h1).trans rfl
      have evFrom_app : ∀ (s : SN)
          (g : (catB.{u}.hom (ULift.up (some N)) (ULift.up none)).obj 0) (q : StageQN.{u} N),
          (evFrom (s ⊗ₜ[R0.{u}] g)) q =
            s * (q.1 false *
                  φ ((g ⟨rfl⟩ : projMod.{u} (some N) →ₗ[R0.{u}] R0.{u}) (projRet (some N) eF)) +
                 q.1 true *
                  φ ((g ⟨rfl⟩ : projMod.{u} (some N) →ₗ[R0.{u}] R0.{u}) (projRet (some N) eT))) :=
        fun s g q => by
          dsimp only [evFrom, stageEvFrom]; rw [TensorProduct.AlgebraTensorModule.lift_tmul]; rfl
      have evNone_app : ∀ (s : SN)
          (f : (catB.{u}.hom (ULift.up none) (ULift.up none)).obj 0) (t : SN),
          (evNone (s ⊗ₜ[R0.{u}] f)) t =
            (s * φ ((f ⟨rfl⟩ : R0.{u} →ₗ[R0.{u}] R0.{u}) r1)) * t :=
        fun s f t => by
          dsimp only [evNone, stageEvNone]; rw [TensorProduct.AlgebraTensorModule.lift_tmul]; rfl
      have evSome_app : ∀ (s : SN)
          (f : (catB.{u}.hom (ULift.up (some N)) (ULift.up (some N))).obj 0)
          (q : StageQN.{u} N) (b : Bool),
          ((evSome (s ⊗ₜ[R0.{u}] f)) q).1 b =
            (s * q.1 false) * φ (((f ⟨rfl⟩ : projMod.{u} (some N) →ₗ[R0.{u}] projMod.{u} (some N))
              (projRet (some N) eF)).1 b) +
            (s * q.1 true) * φ (((f ⟨rfl⟩ : projMod.{u} (some N) →ₗ[R0.{u}] projMod.{u} (some N))
              (projRet (some N) eT)).1 b) :=
        fun s f q b => by
          have h1 : evSome (s ⊗ₜ[R0.{u}] f) q =
              (s * q.1 false) • stageMapP.{u} N (f ⟨rfl⟩ (projRet (some N) eF)) +
                (s * q.1 true) • stageMapP.{u} N (f ⟨rfl⟩ (projRet (some N) eT)) := by
            dsimp only [evSome, stageEvSome]; rw [TensorProduct.AlgebraTensorModule.lift_tmul]; rfl
          exact (congrArg (fun z : StageQN.{u} N => z.1 b) h1).trans rfl
      have hcomp1 : ∀ (v' : TensorProduct R0.{u} SN ((catB.{u}.hom (ULift.up (some N)) (ULift.up
          none)).obj 0))
          (u' : TensorProduct R0.{u} SN ((catB.{u}.hom (ULift.up none) (ULift.up (some N))).obj 0)),
          (evFrom v').comp (evTo u') =
            evNone (baseChangeBilin (catB.{u}.comp (zero_add 0)) v' u') := fun v' u' => by
        refine TensorProduct.induction_on v'
          (by rw [map_zero, LinearMap.map_zero₂, map_zero, LinearMap.zero_comp])
          (fun s₂ g => ?_)
          (fun a c ha hc => by
            rw [map_add, LinearMap.add_comp, LinearMap.map_add₂, map_add, ha, hc])
        refine TensorProduct.induction_on u'
          (by rw [map_zero, map_zero, map_zero, LinearMap.comp_zero])
          (fun s₁ f => LinearMap.ext (fun t => by
            let f00 : R0.{u} →ₗ[R0.{u}] projMod.{u} (some N) := f ⟨rfl⟩
            let g00 : projMod.{u} (some N) →ₗ[R0.{u}] R0.{u} := g ⟨rfl⟩
            have hp : f00 r1 =
                (f00 r1).1 false • projRet (some N) eF +
                  (f00 r1).1 true • projRet (some N) eT := by
              have hdec : (f00 r1).1 =
                  (f00 r1).1 false • eF + (f00 r1).1 true • eT := funext (fun b => by
                cases b
                · show (f00 r1).1 false = (f00 r1).1 false * 1 + (f00 r1).1 true * 0
                  rw [mul_one, mul_zero, add_zero]
                · show (f00 r1).1 true = (f00 r1).1 false * 0 + (f00 r1).1 true * 1
                  rw [mul_zero, mul_one, zero_add])
              exact (projRet_emb (some N) (f00 r1)).symm.trans
                ((congrArg (projRet (some N)) hdec).trans
                  (((projRet (some N)).map_add _ _).trans (congrArg₂ (· + ·)
                    ((projRet (some N)).map_smul _ _) ((projRet (some N)).map_smul _ _))))
            have hL1 : (evFrom (s₂ ⊗ₜ[R0.{u}] g)) ((evTo (s₁ ⊗ₜ[R0.{u}] f)) t) =
                s₂ * (((t * s₁) * φ ((f00 r1).1 false)) * φ (g00 (projRet (some N) eF)) +
                  ((t * s₁) * φ ((f00 r1).1 true)) * φ (g00 (projRet (some N) eT))) := by
              rw [evFrom_app, evTo_app, evTo_app]; rfl
            have hR1 : (evNone (baseChangeBilin (catB.{u}.comp (zero_add 0))
                (s₂ ⊗ₜ[R0.{u}] g) (s₁ ⊗ₜ[R0.{u}] f))) t =
                ((s₂ * s₁) * φ (g00 (f00 r1))) * t :=
              evNone_app (s₂ * s₁) (catB.{u}.comp (zero_add 0) g f) t
            have hgf : φ (g00 (f00 r1)) =
                φ ((f00 r1).1 false) * φ (g00 (projRet (some N) eF)) +
                  φ ((f00 r1).1 true) * φ (g00 (projRet (some N) eT)) := by
              rw [congrArg (fun p => φ (g00 p)) hp, g00.map_add, g00.map_smul, g00.map_smul,
                smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
            refine hL1.trans (Eq.trans ?_ hR1.symm)
            rw [hgf, mul_assoc (t * s₁), mul_assoc (t * s₁), ← mul_add (t * s₁),
              ← mul_assoc s₂, mul_comm t s₁, ← mul_assoc s₂, mul_right_comm (s₂ * s₁) t]))
          (fun a c ha hc => by
            rw [map_add, LinearMap.comp_add, map_add, map_add, ha, hc])
      have hcomp2 : ∀ (u' : TensorProduct R0.{u} SN ((catB.{u}.hom (ULift.up none) (ULift.up (some
          N))).obj 0))
          (v' : TensorProduct R0.{u} SN ((catB.{u}.hom (ULift.up (some N)) (ULift.up none)).obj 0)),
          (evTo u').comp (evFrom v') =
            evSome (baseChangeBilin (catB.{u}.comp (zero_add 0)) u' v') := fun u' v' => by
        refine TensorProduct.induction_on u'
          (by rw [map_zero, LinearMap.map_zero₂, map_zero, LinearMap.zero_comp])
          (fun s₁ f => ?_)
          (fun a c ha hc => by
            rw [map_add, LinearMap.add_comp, LinearMap.map_add₂, map_add, ha, hc])
        refine TensorProduct.induction_on v'
          (by rw [map_zero, map_zero, map_zero, LinearMap.comp_zero])
          (fun s₂ g => LinearMap.ext (fun q => Subtype.ext (funext (fun b => by
            let f00 : R0.{u} →ₗ[R0.{u}] projMod.{u} (some N) := f ⟨rfl⟩
            let g00 : projMod.{u} (some N) →ₗ[R0.{u}] R0.{u} := g ⟨rfl⟩
            have hfl : ∀ k : Bool,
                φ ((f00 (g00 (projRet (some N) (if k then eT else eF)))).1 b) =
                  φ (g00 (projRet (some N) (if k then eT else eF))) * φ ((f00 r1).1 b) :=
              fun k =>
                let rk : R0.{u} := g00 (projRet (some N) (if k then eT else eF))
                let heq : f00 rk = rk • f00 r1 :=
                  (congrArg f00 (mul_one rk).symm).trans (f00.map_smul rk r1)
                (congrArg (fun p : projMod.{u} (some N) => φ (p.1 b)) heq).trans
                  (map_mul φ rk ((f00 r1).1 b))
            have hF0 := hfl false; simp only [Bool.false_eq_true, ↓reduceIte] at hF0
            have hT0 := hfl true; simp only [↓reduceIte] at hT0
            have hL : ((evTo (s₁ ⊗ₜ[R0.{u}] f)) ((evFrom (s₂ ⊗ₜ[R0.{u}] g)) q)).1 b =
                ((s₂ * (q.1 false * φ (g00 (projRet (some N) eF)) +
                  q.1 true * φ (g00 (projRet (some N) eT)))) * s₁) * φ ((f00 r1).1 b) := by
              rw [evTo_app, evFrom_app]; rfl
            have hR : ((evSome (baseChangeBilin (catB.{u}.comp (zero_add 0))
                (s₁ ⊗ₜ[R0.{u}] f) (s₂ ⊗ₜ[R0.{u}] g))) q).1 b =
                ((s₁ * s₂) * q.1 false) * φ ((f00 (g00 (projRet (some N) eF))).1 b) +
                  ((s₁ * s₂) * q.1 true) * φ ((f00 (g00 (projRet (some N) eT))).1 b) :=
              evSome_app (s₁ * s₂) (catB.{u}.comp (zero_add 0) f g) q b
            refine hL.trans (Eq.trans ?_ hR.symm)
            rw [hF0, hT0, mul_comm (s₂ * _) s₁, ← mul_assoc s₁ s₂, mul_add (s₁ * s₂), add_mul,
              ← mul_assoc (s₁ * s₂), ← mul_assoc (s₁ * s₂),
              mul_assoc ((s₁ * s₂) * q.1 false), mul_assoc ((s₁ * s₂) * q.1 true)]))))
          (fun a c ha hc => by
            rw [map_add, LinearMap.comp_add, map_add, map_add, ha, hc])
      refine ⟨?_, ?_⟩
      · refine (hcomp2 u v).trans ((congrArg evSome hh₂).trans ?_)
        apply LinearMap.ext; intro q; apply Subtype.ext; funext b
        obtain ⟨w, hw⟩ := q.2
        have hrelN : yN ^ 2 = xN ^ 3 - xN := by
          simp only [xN, yN, ← map_pow, ← map_sub, baseRing_rel]
        have hidem : idempEnd xN yN q.1 = q.1 := by rw [← hw]; exact idempEnd_idem hrelN w
        have hF1 : (fun k => φ ((projRet (some N) eF).1 k)) = idempEnd xN yN (fun k => φ (eF k)) :=
          stageMapIdem.{u} N eF
        have hT1 : (fun k => φ ((projRet (some N) eT).1 k)) = idempEnd xN yN (fun k => φ (eT k)) :=
          stageMapIdem.{u} N eT
        have hq : q.1 = q.1 false • (fun k : Bool => φ (eF k)) +
            q.1 true • (fun k : Bool => φ (eT k)) := funext (fun k => by
          cases k
          · show q.1 false = q.1 false * φ 1 + q.1 true * φ 0
            rw [map_one, map_zero, mul_one, mul_zero, add_zero]
          · show q.1 true = q.1 false * φ 0 + q.1 true * φ 1
            rw [map_zero, map_one, mul_zero, mul_one, zero_add])
        have hval : (1 * q.1 false) * φ ((projRet (some N) eF).1 b) +
            (1 * q.1 true) * φ ((projRet (some N) eT).1 b) = idempEnd xN yN q.1 b := by
          rw [one_mul, one_mul, congrFun hF1 b, congrFun hT1 b]
          conv_rhs => rw [hq, map_add, map_smul, map_smul]
          rfl
        exact (evSome_app 1 (catB.{u}.idElem (ULift.up (some N))) q b).trans
          (hval.trans (congrFun hidem b))
      · refine (hcomp1 v u).trans ((congrArg evNone hh₁).trans ?_)
        apply LinearMap.ext; intro t
        refine (evNone_app 1 (catB.{u}.idElem (ULift.up none)) t).trans ?_
        show ((1 : SN) * φ 1) * t = t
        rw [map_one, mul_one, one_mul]
    exact LinearEquiv.ofLinearMap (evTo u) (evFrom v) hpair.1 hpair.2

end DisproofAssembly

private theorem main_false_step
    (sys : OMA.S_mo_457472.FilteredBaseChangeSystem.{u, v, w}
      ringDiagram.{u, v, w} ringCocone.{u, v, w})
    (heq : (OMA.S_mo_457472.colimComparison sys).IsEquivalence) : False := by
  let i0 : NatIdx.{v} := ⟨0⟩
  let W0 := OMA.S_mo_457472.quasiEquiv (ringDiagram.{u, v, w}.obj i0)
  let objA : OMA.S_mo_457472.HoSmoothProperDGCat.{u} (ringDiagram.{u, v, w}.obj i0) :=
    ⟨W0.Q.obj catA.{u}, catA.{u}, catA_sp.{u}, ⟨Iso.refl _⟩⟩
  let objB : OMA.S_mo_457472.HoSmoothProperDGCat.{u} (ringDiagram.{u, v, w}.obj i0) :=
    ⟨W0.Q.obj catB.{u}, catB.{u}, catB_sp.{u}, ⟨Iso.refl _⟩⟩
  let gA : OMA.S_mo_457472.SPGrothendieck sys := ⟨i0, objA⟩
  let gB : OMA.S_mo_457472.SPGrothendieck sys := ⟨i0, objB⟩
  let f0 : gA ⟶ gB :=
    OMA.S_mo_457472.SPGrothendieckHom.mk (A := gA) (B := gB) (𝟙 i0)
      ((sys.stepId i0).hom.app objA.1 ≫ W0.Q.map inclAB.{u})
  have hprojA : OMA.S_mo_457472.IsLocHProj catA.{u} :=
    fun _ _ => (hom_projMod_hproj_perfect none none).1
  have hprojB : OMA.S_mo_457472.IsLocHProj catB.{u} :=
    fun (a b : ULift.{u} (Option ℕ)) => (hom_projMod_hproj_perfect a.down b.down).1
  have hmap : ((OMA.S_mo_457472.grothendieckToColim sys).map f0 :
      (sys.toColim i0).functor.obj objA.1 ⟶ (sys.toColim i0).functor.obj objB.1) =
      (sys.toColim i0).functor.map (W0.Q.map inclAB.{u}) :=
    (congrArg ((sys.toColimComp (𝟙 i0)).inv.app objA.1 ≫ ·)
      ((sys.toColim i0).functor.map_comp ((sys.stepId i0).hom.app objA.1)
        (W0.Q.map inclAB.{u}))).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun k => ((sys.toColimComp (𝟙 i0)).inv.app objA.1 ≫ k) ≫
            (sys.toColim i0).functor.map (W0.Q.map inclAB.{u}))
          (sys.toColim_id i0 objA.1).symm).trans
          ((congrArg (· ≫ (sys.toColim i0).functor.map (W0.Q.map inclAB.{u}))
            (Iso.inv_hom_id_app (sys.toColimComp (𝟙 i0)) objA.1)).trans
            (Category.id_comp _))))
  let Wc := OMA.S_mo_457472.quasiEquiv ringCocone.{u, v, w}.pt
  have hqi : IsIso (Wc.Q.map
      (OMA.S_mo_457472.baseChangeMap (ringCocone.{u, v, w}.ι.app i0).hom inclAB.{u})) :=
    CategoryTheory.Localization.inverts Wc.Q Wc _ inclAB_limit_quasiEquiv.{u}
  let eMap : (sys.toColim i0).functor.obj objA.1 ≅ (sys.toColim i0).functor.obj objB.1 :=
    (sys.toColim i0).app catA.{u} hprojA ≪≫ @CategoryTheory.asIso _ _ _ _ _ hqi ≪≫
      ((sys.toColim i0).app catB.{u} hprojB).symm
  have hnat := (sys.toColim i0).naturality hprojA hprojB inclAB.{u}
  have hfm : (sys.toColim i0).functor.map (W0.Q.map inclAB.{u}) = eMap.hom :=
    (Category.comp_id _).symm.trans
      ((congrArg (_ ≫ ·) ((sys.toColim i0).app catB.{u} hprojB).hom_inv_id.symm).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ ((sys.toColim i0).app catB.{u} hprojB).inv) hnat).trans
            (Category.assoc _ _ _))))
  have hf0_iso : IsIso ((OMA.S_mo_457472.grothendieckToColim sys).map f0) :=
    ⟨⟨(eMap.inv : (OMA.S_mo_457472.grothendieckToColim sys).obj gB ⟶
        (OMA.S_mo_457472.grothendieckToColim sys).obj gA),
      (congrArg (· ≫ eMap.inv) (hmap.trans hfm)).trans eMap.hom_inv_id,
      (congrArg (eMap.inv ≫ ·) (hmap.trans hfm)).trans eMap.inv_hom_id⟩⟩
  have hinv : (OMA.S_mo_457472.spCocartesian sys).IsInvertedBy
      (OMA.S_mo_457472.grothendieckToColim sys) := fun A B f hf => by
    have _ : IsIso f.fiber := hf
    have hi : IsIso ((sys.toColimComp f.base).inv.app A.obj.1 ≫
        (sys.toColim B.idx).functor.map f.fiber) :=
      @IsIso.comp_isIso _ _ _ _ _
        ((sys.toColimComp f.base).inv.app A.obj.1)
        ((sys.toColim B.idx).functor.map f.fiber)
        inferInstance (Functor.map_isIso (sys.toColim B.idx).functor f.fiber)
    exact Exists.elim hi.out (fun g hg =>
      ⟨⟨(g : (OMA.S_mo_457472.grothendieckToColim sys).obj B ⟶
          (OMA.S_mo_457472.grothendieckToColim sys).obj A), hg.1, hg.2⟩⟩)
  let fac := CategoryTheory.Localization.fac (OMA.S_mo_457472.grothendieckToColim sys)
    hinv (OMA.S_mo_457472.spCocartesian sys).Q
  let eC := fac.app gA ≪≫ @CategoryTheory.asIso _ _ _ _ _ hf0_iso ≪≫ (fac.app gB).symm
  have hn := fac.hom.naturality f0
  have he : (OMA.S_mo_457472.colimComparison sys).map
      ((OMA.S_mo_457472.spCocartesian sys).Q.map f0) = eC.hom :=
    (Category.comp_id _).symm.trans
      ((congrArg (_ ≫ ·) (Iso.hom_inv_id_app fac gB).symm).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ fac.inv.app gB) hn).trans (Category.assoc _ _ _))))
  have hcomp_iso : IsIso ((OMA.S_mo_457472.colimComparison sys).map
      ((OMA.S_mo_457472.spCocartesian sys).Q.map f0)) :=
    ⟨⟨eC.inv,
      (congrArg (· ≫ eC.inv) he).trans eC.hom_inv_id,
      (congrArg (eC.inv ≫ ·) he).trans eC.inv_hom_id⟩⟩
  let F := OMA.S_mo_457472.colimComparison sys
  let m := (OMA.S_mo_457472.spCocartesian sys).Q.map f0
  have hQ_iso : IsIso m :=
    Exists.elim hcomp_iso.out (fun g hg =>
      Exists.elim (heq.full.map_surjective g) (fun k hk =>
        ⟨⟨k,
          heq.faithful.map_injective ((F.map_comp m k).trans
            ((congrArg (F.map m ≫ ·) hk).trans (hg.1.trans (F.map_id _).symm))),
          heq.faithful.map_injective ((F.map_comp k m).trans
            ((congrArg (· ≫ F.map m) hk).trans (hg.2.trans (F.map_id _).symm)))⟩⟩))
  obtain ⟨N, ⟨eN⟩⟩ := reflect_iso_to_stage sys objA objB
    (@CategoryTheory.asIso _ _ _ _ m hQ_iso)
  let uN : i0 ⟶ ⟨N⟩ := natHom.{v, w} (Nat.zero_le N)
  let WN := OMA.S_mo_457472.quasiEquiv (ringDiagram.{u, v, w}.obj ⟨N⟩)
  let eHo : WN.Q.obj (OMA.S_mo_457472.baseChange (ringDiagram.{u, v, w}.map uN).hom catA.{u}) ≅
      WN.Q.obj (OMA.S_mo_457472.baseChange (ringDiagram.{u, v, w}.map uN).hom catB.{u}) :=
    ((sys.step uN).app catA.{u} hprojA).symm ≪≫ eN ≪≫ (sys.step uN).app catB.{u} hprojB
  have hsub : Subsingleton
      (OMA.S_mo_457472.baseChange (ringDiagram.{u, v, w}.map uN).hom catA.{u}).Obj :=
    ⟨fun a b => ULift.ext _ _ (Subsingleton.elim a.down b.down)⟩
  have h0iso : OMA.S_mo_457472.IsH0Iso
      (OMA.S_mo_457472.baseChange (stageHom.{u} (Nat.zero_le N)) catB.{u})
      (ULift.up none) (ULift.up (some N)) :=
    h0Iso_of_hoIso eHo hsub (ULift.up none) (ULift.up (some N))
  exact stage_idemp_not_rank_one.{u} N (rankOneEquivOfStageH0Iso.{u} N h0iso)

private theorem main_false :
    ¬ (∀ (I : Type v) [Category.{w} I] [IsFiltered I]
        (K : I ⥤ CommRingCat.{u}) (c : Cocone K),
        IsColimit c →
        ∀ (sys : OMA.S_mo_457472.FilteredBaseChangeSystem.{u, v, w} K c),
          (OMA.S_mo_457472.colimComparison sys).IsEquivalence) :=
  fun hmain => main_false_step.{u, v, w} flatSystem.{u, v, w}
    (hmain NatIdx.{v} ringDiagram.{u, v, w} ringCocone.{u, v, w}
      ringCoconeIsColimit.{u, v, w} flatSystem.{u, v, w})

/-- The canonical functor
`Colim_{i ∈ I} (- ⊗^L_{k_i} k) : Colim_{i ∈ I} Ho(smooth proper dg-cat / k_i) ⥤
Ho(smooth proper dg-cat / k)` is not in general an equivalence of categories for a filtered system
of commutative rings with colimit `k`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_457472.main) :=
  main_false
