import OMAStatements.S_mo_405366
import Mathlib

open OMA.S_mo_405366

private def bE1 {K : Type} [Field K] : StringAlg K := ⟨1, 0, 0, 0, 0⟩
private def bE2 {K : Type} [Field K] : StringAlg K := ⟨0, 1, 0, 0, 0⟩
private def bA {K : Type} [Field K] : StringAlg K := ⟨0, 0, 1, 0, 0⟩
private def bB {K : Type} [Field K] : StringAlg K := ⟨0, 0, 0, 1, 0⟩
private def bC {K : Type} [Field K] : StringAlg K := ⟨0, 0, 0, 0, 1⟩

private lemma stringAlg_decomp {K : Type} [Field K] (x : StringAlg K) :
    x = x.e1 • bE1 + x.e2 • bE2 + x.a • bA + x.b • bB + x.c • bC := by
  cases x
  change StringAlg.mk _ _ _ _ _ =
    saAdd (saAdd (saAdd (saAdd (saSmul _ bE1) (saSmul _ bE2)) (saSmul _ bA)) (saSmul _ bB))
      (saSmul _ bC)
  simp only [saAdd, saSmul, bE1, bE2, bA, bB, bC, StringAlg.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

private def stringAlgEquiv (K : Type) [Field K] : StringAlg K ≃ₗ[K] (Fin 5 → K) where
  toFun x := ![x.e1, x.e2, x.a, x.b, x.c]
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4⟩
  left_inv x := by cases x; rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' x y := by cases x; cases y; ext i; fin_cases i <;> rfl
  map_smul' k x := by cases x; ext i; fin_cases i <;> rfl

private lemma finrank_stringAlg (K : Type) [Field K] : Module.finrank K (StringAlg K) = 5 := by
  rw [(stringAlgEquiv K).finrank_eq, Module.finrank_fin_fun]

private lemma central_idempotent_stringAlg {K : Type} [Field K] (z : StringAlg K)
    (hcomm : ∀ x, z * x = x * z) (hidem : z * z = z) : z = 0 ∨ z = 1 := by
  have hc := hcomm bC
  have heq12 : z.e2 = z.e1 := by
    have h4 := congrArg StringAlg.c hc
    change z.e2 * 1 + z.c * 0 = 0 * z.c + 1 * z.e1 at h4
    simpa using h4
  have h1 := congrArg StringAlg.e1 hidem
  have ha := congrArg StringAlg.a hidem
  have hb := congrArg StringAlg.b hidem
  have hc2 := congrArg StringAlg.c hidem
  change z.e1 * z.e1 = z.e1 at h1
  change z.e1 * z.a + z.a * z.e1 = z.a at ha
  change z.e2 * z.b + z.b * z.e2 = z.b at hb
  change z.e2 * z.c + z.c * z.e1 = z.c at hc2
  have h01 : z.e1 = 0 ∨ z.e1 = 1 := by
    have : z.e1 * (z.e1 - 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rcases h01 with h0 | h1'
  · left
    have h2 : z.e2 = 0 := by rw [heq12, h0]
    have ha0 : z.a = 0 := by rw [h0] at ha; simpa using ha.symm
    have hb0 : z.b = 0 := by rw [h2] at hb; simpa using hb.symm
    have hc0 : z.c = 0 := by rw [h0, h2] at hc2; simpa using hc2.symm
    cases z
    change StringAlg.mk _ _ _ _ _ = StringAlg.mk _ _ _ _ _
    simp_all
  · right
    have h2 : z.e2 = 1 := by rw [heq12, h1']
    have ha0 : z.a = 0 := by rw [h1'] at ha; linear_combination ha
    have hb0 : z.b = 0 := by rw [h2] at hb; linear_combination hb
    have hc0 : z.c = 0 := by rw [h1', h2] at hc2; linear_combination hc2
    cases z
    change StringAlg.mk _ _ _ _ _ = StringAlg.mk _ _ _ _ _
    simp_all

private abbrev stdDim : Fin 8 → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | 4 => 2
  | 5 => 3
  | 6 => 3
  | 7 => 4

private structure StdMod (K : Type) (i : Fin 8) where
  val : Fin (stdDim i) → K

private instance {K : Type} [Field K] (i : Fin 8) : Zero (StdMod K i) := ⟨⟨0⟩⟩
private instance {K : Type} [Field K] (i : Fin 8) : Add (StdMod K i) := ⟨fun x y => ⟨x.val + y.val⟩⟩
private instance {K : Type} [Field K] (i : Fin 8) : Neg (StdMod K i) := ⟨fun x => ⟨-x.val⟩⟩
private instance {K : Type} [Field K] (i : Fin 8) : Sub (StdMod K i) := ⟨fun x y => ⟨x.val - y.val⟩⟩

private instance {K : Type} [Field K] (i : Fin 8) : AddCommGroup (StdMod K i) where
  add_assoc x y z := by cases x; cases y; cases z; exact congrArg StdMod.mk (add_assoc _ _ _)
  zero_add x := by cases x; exact congrArg StdMod.mk (zero_add _)
  add_zero x := by cases x; exact congrArg StdMod.mk (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by cases x; exact congrArg StdMod.mk (neg_add_cancel _)
  add_comm x y := by cases x; cases y; exact congrArg StdMod.mk (add_comm _ _)
  sub_eq_add_neg x y := by cases x; cases y; exact congrArg StdMod.mk (sub_eq_add_neg _ _)

private instance {K : Type} [Field K] (i : Fin 8) : Module K (StdMod K i) where
  smul k x := ⟨k • x.val⟩
  one_smul x := by cases x; exact congrArg StdMod.mk (one_smul _ _)
  mul_smul a b x := by cases x; exact congrArg StdMod.mk (mul_smul _ _ _)
  smul_zero _ := congrArg StdMod.mk (smul_zero _)
  smul_add a x y := by cases x; cases y; exact congrArg StdMod.mk (smul_add _ _ _)
  add_smul a b x := by cases x; exact congrArg StdMod.mk (add_smul _ _ _)
  zero_smul x := by cases x; exact congrArg StdMod.mk (zero_smul _ _)

private def stdAction {K : Type} [Field K] :
    (i : Fin 8) → StringAlg K → (Fin (stdDim i) → K) → (Fin (stdDim i) → K)
  | 0, x, v => ![x.e1 * v 0]
  | 1, x, v => ![x.e2 * v 0]
  | 2, x, v => ![x.e1 * v 0, x.e1 * v 1 + x.a * v 0]
  | 3, x, v => ![x.e1 * v 0, x.e2 * v 1 + x.c * v 0]
  | 4, x, v => ![x.e2 * v 0, x.e2 * v 1 + x.b * v 0]
  | 5, x, v => ![x.e1 * v 0, x.e1 * v 1 + x.a * v 0, x.e2 * v 2 + x.c * v 0]
  | 6, x, v => ![x.e1 * v 0, x.e2 * v 1, x.e2 * v 2 + x.c * v 0 + x.b * v 1]
  | 7, x, v => ![x.e1 * v 0, x.e1 * v 1 + x.a * v 0, x.e2 * v 2, x.e2 * v 3 + x.c * v 0 + x.b * v 2]

private instance {K : Type} [Field K] (i : Fin 8) : Module (StringAlg K) (StdMod K i) where
  smul x v := ⟨stdAction i x v.val⟩
  one_smul v := by
    cases v with | mk v =>
    apply congrArg StdMod.mk; ext j
    fin_cases i <;> fin_cases j <;> (change _ = _; simp [stdAction]; try ring)
  mul_smul x y v := by
    cases x; cases y; cases v with | mk v =>
    apply congrArg StdMod.mk; ext j
    fin_cases i <;> fin_cases j <;> (change _ = _; simp [stdAction]; ring)
  smul_zero x := by
    apply congrArg StdMod.mk; ext j
    fin_cases i <;> fin_cases j <;> (change _ = 0; simp [stdAction])
  smul_add x u v := by
    cases u; cases v
    apply congrArg StdMod.mk; ext j
    fin_cases i <;> fin_cases j <;> (change _ = _ + _; simp [stdAction]; ring)
  add_smul x y v := by
    cases x; cases y; cases v with | mk v =>
    apply congrArg StdMod.mk; ext j
    fin_cases i <;> fin_cases j <;> (change _ = _ + _; simp [stdAction]; ring)
  zero_smul v := by
    cases v with | mk v =>
    apply congrArg StdMod.mk; ext j
    fin_cases i <;> fin_cases j <;> (change _ = 0; simp [stdAction])

private instance {K : Type} [Field K] (i : Fin 8) :
    IsScalarTower K (StringAlg K) (StdMod K i) where
  smul_assoc k x v := by
    cases x; cases v with | mk v =>
    apply congrArg StdMod.mk; ext j
    fin_cases i <;> fin_cases j <;> (change _ = k * _; simp [stdAction]; ring)

private def stdModEquiv {K : Type} [Field K] (i : Fin 8) :
    StdMod K i ≃ₗ[K] (Fin (stdDim i) → K) where
  toFun v := v.val
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma stdMod_finite {K : Type} [Field K] (i : Fin 8) : Module.Finite K (StdMod K i) :=
  Module.Finite.equiv (stdModEquiv i).symm

private lemma stdMod_nontrivial {K : Type} [Field K] (i : Fin 8) : Nontrivial (StdMod K i) := by
  refine ⟨⟨⟨fun _ => 1⟩, ⟨fun _ => 0⟩, fun h => ?_⟩⟩
  have hpos : 0 < stdDim i := by fin_cases i <;> decide
  have := congrFun (congrArg StdMod.val h) ⟨0, hpos⟩
  exact one_ne_zero this

private def mkAlgHom {K : Type} [Field K]
    {M N : Type} [AddCommGroup M] [Module K M] [Module (StringAlg K) M] [IsScalarTower K (StringAlg K) M]
    [AddCommGroup N] [Module K N] [Module (StringAlg K) N] [IsScalarTower K (StringAlg K) N]
    (f : M →ₗ[K] N)
    (he1 : ∀ m, f ((bE1 : StringAlg K) • m) = (bE1 : StringAlg K) • f m)
    (he2 : ∀ m, f ((bE2 : StringAlg K) • m) = (bE2 : StringAlg K) • f m)
    (ha : ∀ m, f ((bA : StringAlg K) • m) = (bA : StringAlg K) • f m)
    (hb : ∀ m, f ((bB : StringAlg K) • m) = (bB : StringAlg K) • f m)
    (hc : ∀ m, f ((bC : StringAlg K) • m) = (bC : StringAlg K) • f m) : M →ₗ[StringAlg K] N where
  toFun := f
  map_add' := f.map_add
  map_smul' x m := by
    rw [stringAlg_decomp x]
    simp only [add_smul, smul_assoc, map_add, map_smul, he1, he2, ha, hb, hc, RingHom.id_apply]

private lemma equiv_of_retract {A M R : Type} [Ring A] [AddCommGroup M] [Module A M]
    [AddCommGroup R] [Module A R] (hM : IsIndecomposable A M) (hR : Nontrivial R)
    (ι : R →ₗ[A] M) (r : M →ₗ[A] R) (hri : ∀ x, r (ι x) = x) : Nonempty (M ≃ₗ[A] R) := by
  have hcompl : IsCompl (LinearMap.range ι) (LinearMap.ker r) := by
    constructor
    · rw [disjoint_iff]
      ext m
      simp only [Submodule.mem_inf, LinearMap.mem_range, LinearMap.mem_ker, Submodule.mem_bot]
      constructor
      · rintro ⟨⟨x, rfl⟩, hrm⟩
        have hx : x = 0 := by rwa [hri] at hrm
        simp [hx]
      · rintro rfl
        exact ⟨⟨0, map_zero ι⟩, map_zero r⟩
    · rw [codisjoint_iff]
      ext m
      simp only [Submodule.mem_top, iff_true]
      have hdecomp : m = ι (r m) + (m - ι (r m)) := by abel
      rw [hdecomp]
      refine Submodule.add_mem_sup ⟨r m, rfl⟩ ?_
      rw [LinearMap.mem_ker, map_sub, hri, sub_self]
  have hne : LinearMap.range ι ≠ ⊥ := by
    obtain ⟨x, hx⟩ := exists_ne (0 : R)
    intro hbot
    have hix : ι x = 0 := by
      have hmem : ι x ∈ LinearMap.range ι := ⟨x, rfl⟩
      rw [hbot] at hmem
      exact hmem
    have hx0 : x = 0 := by
      have h := hri x
      rw [hix, map_zero] at h
      exact h.symm
    exact hx hx0
  have hker : LinearMap.ker r = ⊥ := (hM.2 _ _ hcompl).resolve_left hne
  refine ⟨LinearEquiv.ofBijective r ⟨LinearMap.ker_eq_bot.mp hker, fun x => ⟨ι x, hri x⟩⟩⟩

private lemma exists_dual_of_not_mem {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (W : Submodule K V) {v : V} (hv : v ∉ W) :
    ∃ φ : V →ₗ[K] K, φ v = 1 ∧ ∀ w ∈ W, φ w = 0 := by
  let q : V ⧸ W := W.mkQ v
  have hq : q ≠ 0 := fun h => hv ((Submodule.Quotient.mk_eq_zero W).mp h)
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl (Submodule.span K ({q} : Set (V ⧸ W)))
  let e : K ≃ₗ[K] Submodule.span K ({q} : Set (V ⧸ W)) :=
    LinearEquiv.toSpanNonzeroSingleton K (V ⧸ W) q hq
  let φ : V →ₗ[K] K := e.symm.toLinearMap.comp ((Submodule.projectionOnto _ _ hU).comp W.mkQ)
  refine ⟨φ, ?_, ?_⟩
  · have hqmem : q ∈ Submodule.span K ({q} : Set (V ⧸ W)) := Submodule.subset_span (Set.mem_singleton q)
    have hproj : Submodule.projectionOnto _ _ hU q = ⟨q, hqmem⟩ :=
      Submodule.projectionOnto_apply_left hU ⟨q, hqmem⟩
    have he1 : e 1 = ⟨q, hqmem⟩ := by ext; simp [e, LinearEquiv.toSpanNonzeroSingleton]
    simp only [φ, LinearMap.comp_apply]
    change e.symm (Submodule.projectionOnto _ _ hU q) = 1
    rw [hproj, ← he1, LinearEquiv.symm_apply_apply]
  · intro w hw
    simp only [φ, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero W).mpr hw, map_zero]

private lemma exists_factor_through {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (φ : V →ₗ[K] K) (hker : LinearMap.ker T ≤ LinearMap.ker φ) :
    ∃ β : V →ₗ[K] K, ∀ x, β (T x) = φ x := by
  let β₀ : LinearMap.range T →ₗ[K] K :=
    (Submodule.liftQ (LinearMap.ker T) φ hker).comp T.quotKerEquivRange.symm.toLinearMap
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl (LinearMap.range T)
  refine ⟨β₀.comp (Submodule.projectionOnto _ _ hU), fun x => ?_⟩
  simp only [LinearMap.comp_apply]
  have hproj : Submodule.projectionOnto _ _ hU (T x) = ⟨T x, ⟨x, rfl⟩⟩ :=
    Submodule.projectionOnto_apply_left hU ⟨T x, ⟨x, rfl⟩⟩
  rw [hproj]
  simp only [β₀, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have h1 : T.quotKerEquivRange.symm ⟨T x, ⟨x, rfl⟩⟩ = (LinearMap.ker T).mkQ x := by
    apply T.quotKerEquivRange.injective
    rw [LinearEquiv.apply_symm_apply]
    rfl
  rw [h1]
  rfl

private lemma indecomposable_iso_stdMod {K : Type} [Field K]
    (M : Type) [AddCommGroup M] [Module K M] [Module (StringAlg K) M]
    [IsScalarTower K (StringAlg K) M] (hM : IsIndecomposable (StringAlg K) M) :
    ∃ i : Fin 8, Nonempty (M ≃ₗ[StringAlg K] StdMod K i) := by
  let E1 : M →ₗ[K] M := DistribMulAction.toLinearMap K M bE1
  let E2 : M →ₗ[K] M := DistribMulAction.toLinearMap K M bE2
  let LA : M →ₗ[K] M := DistribMulAction.toLinearMap K M bA
  let LB : M →ₗ[K] M := DistribMulAction.toLinearMap K M bB
  let LC : M →ₗ[K] M := DistribMulAction.toLinearMap K M bC
  have h12 : ∀ m : M, E1 m + E2 m = m := fun m => by
    change bE1 • m + bE2 • m = m
    rw [← add_smul, show (bE1 : StringAlg K) + bE2 = 1 by first | (change saMul _ _ = _; simp only [saMul, bE1, bE2, bA, bB, bC, saZero, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩) | (change saAdd _ _ = _; simp only [saAdd, bE1, bE2, saOne, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩), one_smul]
  have he11 : ∀ m : M, E1 (E1 m) = E1 m := fun m => by
    change bE1 • (bE1 • m) = bE1 • m
    rw [← mul_smul, show (bE1 : StringAlg K) * bE1 = bE1 by first | (change saMul _ _ = _; simp only [saMul, bE1, bE2, bA, bB, bC, saZero, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩) | (change saAdd _ _ = _; simp only [saAdd, bE1, bE2, saOne, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩)]
  have he22 : ∀ m : M, E2 (E2 m) = E2 m := fun m => by
    change bE2 • (bE2 • m) = bE2 • m
    rw [← mul_smul, show (bE2 : StringAlg K) * bE2 = bE2 by first | (change saMul _ _ = _; simp only [saMul, bE1, bE2, bA, bB, bC, saZero, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩) | (change saAdd _ _ = _; simp only [saAdd, bE1, bE2, saOne, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩)]
  have he12 : ∀ m : M, E1 (E2 m) = 0 := fun m => by
    change bE1 • (bE2 • m) = 0
    rw [← mul_smul, show (bE1 : StringAlg K) * bE2 = 0 by first | (change saMul _ _ = _; simp only [saMul, bE1, bE2, bA, bB, bC, saZero, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩) | (change saAdd _ _ = _; simp only [saAdd, bE1, bE2, saOne, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩), zero_smul]
  have he21 : ∀ m : M, E2 (E1 m) = 0 := fun m => by
    change bE2 • (bE1 • m) = 0
    rw [← mul_smul, show (bE2 : StringAlg K) * bE1 = 0 by first | (change saMul _ _ = _; simp only [saMul, bE1, bE2, bA, bB, bC, saZero, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩) | (change saAdd _ _ = _; simp only [saAdd, bE1, bE2, saOne, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩), zero_smul]
  have hae1 : ∀ m : M, LA (E1 m) = LA m := fun m => by
    change bA • (bE1 • m) = bA • m
    rw [← mul_smul, show (bA : StringAlg K) * bE1 = bA by first | (change saMul _ _ = _; simp only [saMul, bE1, bE2, bA, bB, bC, saZero, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩) | (change saAdd _ _ = _; simp only [saAdd, bE1, bE2, saOne, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩)]
  have he1a : ∀ m : M, E1 (LA m) = LA m := fun m => by
    change bE1 • (bA • m) = bA • m
    rw [← mul_smul, show (bE1 : StringAlg K) * bA = bA by first | (change saMul _ _ = _; simp only [saMul, bE1, bE2, bA, bB, bC, saZero, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩) | (change saAdd _ _ = _; simp only [saAdd, bE1, bE2, saOne, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩)]
  have hae2 : ∀ m : M, LA (E2 m) = 0 := fun m => by
    change bA • (bE2 • m) = 0
    rw [← mul_smul, show (bA : StringAlg K) * bE2 = 0 by first | (change saMul _ _ = _; simp only [saMul, bE1, bE2, bA, bB, bC, saZero, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩) | (change saAdd _ _ = _; simp only [saAdd, bE1, bE2, saOne, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩), zero_smul]
  have he2a : ∀ m : M, E2 (LA m) = 0 := fun m => by
    change bE2 • (bA • m) = 0
    rw [← mul_smul, show (bE2 : StringAlg K) * bA = 0 by first | (change saMul _ _ = _; simp only [saMul, bE1, bE2, bA, bB, bC, saZero, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩) | (change saAdd _ _ = _; simp only [saAdd, bE1, bE2, saOne, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩), zero_smul]
  have hbe2 : ∀ m : M, LB (E2 m) = LB m := fun m => by
    change bB • (bE2 • m) = bB • m
    rw [← mul_smul, show (bB : StringAlg K) * bE2 = bB by first | (change saMul _ _ = _; simp only [saMul, bE1, bE2, bA, bB, bC, saZero, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩) | (change saAdd _ _ = _; simp only [saAdd, bE1, bE2, saOne, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩)]
  have he2b : ∀ m : M, E2 (LB m) = LB m := fun m => by
    change bE2 • (bB • m) = bB • m
    rw [← mul_smul, show (bE2 : StringAlg K) * bB = bB by first | (change saMul _ _ = _; simp only [saMul, bE1, bE2, bA, bB, bC, saZero, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩) | (change saAdd _ _ = _; simp only [saAdd, bE1, bE2, saOne, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩)]
  have hbe1 : ∀ m : M, LB (E1 m) = 0 := fun m => by
    change bB • (bE1 • m) = 0
    rw [← mul_smul, show (bB : StringAlg K) * bE1 = 0 by first | (change saMul _ _ = _; simp only [saMul, bE1, bE2, bA, bB, bC, saZero, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩) | (change saAdd _ _ = _; simp only [saAdd, bE1, bE2, saOne, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩), zero_smul]
  have he1b : ∀ m : M, E1 (LB m) = 0 := fun m => by
    change bE1 • (bB • m) = 0
    rw [← mul_smul, show (bE1 : StringAlg K) * bB = 0 by first | (change saMul _ _ = _; simp only [saMul, bE1, bE2, bA, bB, bC, saZero, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩) | (change saAdd _ _ = _; simp only [saAdd, bE1, bE2, saOne, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩), zero_smul]
  have hce1 : ∀ m : M, LC (E1 m) = LC m := fun m => by
    change bC • (bE1 • m) = bC • m
    rw [← mul_smul, show (bC : StringAlg K) * bE1 = bC by first | (change saMul _ _ = _; simp only [saMul, bE1, bE2, bA, bB, bC, saZero, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩) | (change saAdd _ _ = _; simp only [saAdd, bE1, bE2, saOne, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩)]
  have he2c : ∀ m : M, E2 (LC m) = LC m := fun m => by
    change bE2 • (bC • m) = bC • m
    rw [← mul_smul, show (bE2 : StringAlg K) * bC = bC by first | (change saMul _ _ = _; simp only [saMul, bE1, bE2, bA, bB, bC, saZero, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩) | (change saAdd _ _ = _; simp only [saAdd, bE1, bE2, saOne, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩)]
  have hce2 : ∀ m : M, LC (E2 m) = 0 := fun m => by
    change bC • (bE2 • m) = 0
    rw [← mul_smul, show (bC : StringAlg K) * bE2 = 0 by first | (change saMul _ _ = _; simp only [saMul, bE1, bE2, bA, bB, bC, saZero, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩) | (change saAdd _ _ = _; simp only [saAdd, bE1, bE2, saOne, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩), zero_smul]
  have he1c : ∀ m : M, E1 (LC m) = 0 := fun m => by
    change bE1 • (bC • m) = 0
    rw [← mul_smul, show (bE1 : StringAlg K) * bC = 0 by first | (change saMul _ _ = _; simp only [saMul, bE1, bE2, bA, bB, bC, saZero, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩) | (change saAdd _ _ = _; simp only [saAdd, bE1, bE2, saOne, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩), zero_smul]
  have haa : ∀ m : M, LA (LA m) = 0 := fun m => by
    change bA • (bA • m) = 0
    rw [← mul_smul, show (bA : StringAlg K) * bA = 0 by first | (change saMul _ _ = _; simp only [saMul, bE1, bE2, bA, bB, bC, saZero, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩) | (change saAdd _ _ = _; simp only [saAdd, bE1, bE2, saOne, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩), zero_smul]
  have hbb : ∀ m : M, LB (LB m) = 0 := fun m => by
    change bB • (bB • m) = 0
    rw [← mul_smul, show (bB : StringAlg K) * bB = 0 by first | (change saMul _ _ = _; simp only [saMul, bE1, bE2, bA, bB, bC, saZero, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩) | (change saAdd _ _ = _; simp only [saAdd, bE1, bE2, saOne, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩), zero_smul]
  have hca : ∀ m : M, LC (LA m) = 0 := fun m => by
    change bC • (bA • m) = 0
    rw [← mul_smul, show (bC : StringAlg K) * bA = 0 by first | (change saMul _ _ = _; simp only [saMul, bE1, bE2, bA, bB, bC, saZero, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩) | (change saAdd _ _ = _; simp only [saAdd, bE1, bE2, saOne, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩), zero_smul]
  have hbc : ∀ m : M, LB (LC m) = 0 := fun m => by
    change bB • (bC • m) = 0
    rw [← mul_smul, show (bB : StringAlg K) * bC = 0 by first | (change saMul _ _ = _; simp only [saMul, bE1, bE2, bA, bB, bC, saZero, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩) | (change saAdd _ _ = _; simp only [saAdd, bE1, bE2, saOne, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩), zero_smul]
  have hac : ∀ m : M, LA (LC m) = 0 := fun m => by
    change bA • (bC • m) = 0
    rw [← mul_smul, show (bA : StringAlg K) * bC = 0 by first | (change saMul _ _ = _; simp only [saMul, bE1, bE2, bA, bB, bC, saZero, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩) | (change saAdd _ _ = _; simp only [saAdd, bE1, bE2, saOne, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩), zero_smul]
  have hcb : ∀ m : M, LC (LB m) = 0 := fun m => by
    change bC • (bB • m) = 0
    rw [← mul_smul, show (bC : StringAlg K) * bB = 0 by first | (change saMul _ _ = _; simp only [saMul, bE1, bE2, bA, bB, bC, saZero, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩) | (change saAdd _ _ = _; simp only [saAdd, bE1, bE2, saOne, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩), zero_smul]
  have hab : ∀ m : M, LA (LB m) = 0 := fun m => by
    change bA • (bB • m) = 0
    rw [← mul_smul, show (bA : StringAlg K) * bB = 0 by first | (change saMul _ _ = _; simp only [saMul, bE1, bE2, bA, bB, bC, saZero, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩) | (change saAdd _ _ = _; simp only [saAdd, bE1, bE2, saOne, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩), zero_smul]
  have hba : ∀ m : M, LB (LA m) = 0 := fun m => by
    change bB • (bA • m) = 0
    rw [← mul_smul, show (bB : StringAlg K) * bA = 0 by first | (change saMul _ _ = _; simp only [saMul, bE1, bE2, bA, bB, bC, saZero, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩) | (change saAdd _ _ = _; simp only [saAdd, bE1, bE2, saOne, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩), zero_smul]
  have hcc : ∀ m : M, LC (LC m) = 0 := fun m => by
    change bC • (bC • m) = 0
    rw [← mul_smul, show (bC : StringAlg K) * bC = 0 by first | (change saMul _ _ = _; simp only [saMul, bE1, bE2, bA, bB, bC, saZero, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩) | (change saAdd _ _ = _; simp only [saAdd, bE1, bE2, saOne, StringAlg.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩), zero_smul]
  let cKerA : Submodule K M := Submodule.map LC (LinearMap.ker LA)
  let imB : Submodule K M := LinearMap.range LB
  let imC : Submodule K M := LinearMap.range LC
  -- Case 1: `¬ (imB ⊓ imC ≤ cKerA)` -> StdMod K 7
  by_cases hC1 : ¬ (imB ⊓ imC ≤ cKerA)
  · obtain ⟨z, ⟨⟨w0, hw0⟩, ⟨v0, hv0⟩⟩, hznot⟩ := SetLike.not_le_iff_exists.mp hC1
    obtain ⟨δ, hδz, hδker⟩ := exists_dual_of_not_mem cKerA hznot
    have hkerle : LinearMap.ker LA ≤ LinearMap.ker (δ.comp LC) := fun x hx => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      exact hδker (LC x) ⟨x, hx, rfl⟩
    obtain ⟨β, hβA⟩ := exists_factor_through LA (δ.comp LC) hkerle
    let β' : M →ₗ[K] K := β.comp E1
    let δ' : M →ₗ[K] K := δ.comp E2
    have hβ'A : ∀ m, β' (LA m) = δ' (LC m) := fun m => by
      simp only [β', δ', LinearMap.comp_apply, he1a, he2c, hβA]
    have hδ'z : δ' z = 1 := by simp only [δ', LinearMap.comp_apply]; rw [← hv0, he2c, hv0, hδz]
    let v : M := E1 v0 - β' (E1 v0) • LA v0
    let w : M := E2 w0 - δ' (E2 w0) • z
    have hE1v : E1 v = v := by simp [v, he11, he1a]
    have hE2v : E2 v = 0 := by simp [v, he21, he2a]
    have hE1w : E1 w = 0 := by simp [w, he12, ← hv0, he1c]
    have hE2w : E2 w = w := by simp [w, he22, ← hv0, he2c]
    have hE1z : E1 z = 0 := by rw [← hv0, he1c]
    have hE2z : E2 z = z := by rw [← hv0, he2c]
    have hcv : LC v = z := by simp [v, hce1, hca, hv0]
    have hbw : LB w = z := by simp [w, hbe2, ← hv0, hbc, hw0]
    have hAv : LA v = LA v0 := by simp [v, hae1, haa]
    have hβ'v : β' v = 0 := by
      simp only [v, map_sub, map_smul, smul_eq_mul, hβ'A, hv0, hδ'z, mul_one, sub_self]
    have hδ'w : δ' w = 0 := by
      simp only [w, map_sub, map_smul, smul_eq_mul, hδ'z, mul_one, sub_self]
    let ιK : StdMod K 7 →ₗ[K] M :=
      { toFun := fun u => u.val 0 • v + u.val 1 • LA v + u.val 2 • w + u.val 3 • z
        map_add' := fun u₁ u₂ => by simp only [add_smul]; abel
        map_smul' := fun k u => by simp only [smul_add, smul_smul, RingHom.id_apply]; rfl }
    let ι : StdMod K 7 →ₗ[StringAlg K] M := mkAlgHom ιK
      (fun u => by
        change (u.val 0 • v + u.val 1 • LA v + 0 • w + 0 • z) = E1 (ιK u)
        simp [ιK, hE1v, he1a, hE1w, hE1z])
      (fun u => by
        change (0 • v + 0 • LA v + u.val 2 • w + u.val 3 • z) = E2 (ιK u)
        simp [ιK, hE2v, he2a, hE2w, hE2z])
      (fun u => by
        change (0 • v + u.val 0 • LA v + 0 • w + 0 • z) = LA (ιK u)
        simp [ιK, haa, ← hE2w, hae2, ← hcv, hac])
      (fun u => by
        change (0 • v + 0 • LA v + 0 • w + u.val 2 • z) = LB (ιK u)
        simp [ιK, ← hE1v, hbe1, hba, hbw, ← hcv, hbc])
      (fun u => by
        change (0 • v + 0 • LA v + 0 • w + u.val 0 • z) = LC (ιK u)
        simp [ιK, hcv, hca, ← hE2w, hce2, ← hcv, hcc])
    let rK : M →ₗ[K] StdMod K 7 :=
      { toFun := fun m => ⟨![δ' (LC m), β' m, δ' (LB m), δ' m]⟩
        map_add' := fun m₁ m₂ => by congr 1; ext j; fin_cases j <;> simp [map_add]
        map_smul' := fun k m => by congr 1; ext j; fin_cases j <;> simp [map_smul] }
    let r : M →ₗ[StringAlg K] StdMod K 7 := mkAlgHom rK
      (fun m => by
        congr 1; ext j; fin_cases j <;>
          (change _ = _; simp [rK, stdAction, bE1, β', δ', hce1, he11, hbe1, he21]))
      (fun m => by
        congr 1; ext j; fin_cases j <;>
          (change _ = _; simp [rK, stdAction, bE2, β', δ', hce2, he12, hbe2, he22]))
      (fun m => by
        congr 1; ext j; fin_cases j <;>
          (change _ = _; simp [rK, stdAction, bA, δ', hca, hβ'A, hba, he2a]))
      (fun m => by
        congr 1; ext j; fin_cases j <;>
          (change _ = _; simp [rK, stdAction, bB, β', δ', hcb, he1b, hbb, he2b]))
      (fun m => by
        congr 1; ext j; fin_cases j <;>
          (change _ = _; simp [rK, stdAction, bC, β', δ', hcc, he1c, hbc, he2c]))
    have hri : ∀ u : StdMod K 7, r (ι u) = u := by
      intro u; cases u with | mk u =>
      congr 1; ext j
      fin_cases j
      · change δ' (LC (ιK ⟨u⟩)) = u 0
        simp [ιK, hcv, hca, ← hE2w, hce2, ← hcv, hcc, hδ'z]
      · change β' (ιK ⟨u⟩) = u 1
        simp [ιK, hβ'v, hβ'A, hcv, hδ'z, β', hE1w, hE1z]
      · change δ' (LB (ιK ⟨u⟩)) = u 2
        simp [ιK, ← hE1v, hbe1, hba, hbw, ← hcv, hbc, hδ'z]
      · change δ' (ιK ⟨u⟩) = u 3
        simp [ιK, δ', hE2v, he2a, hδ'w, hδ'z]
    exact ⟨7, equiv_of_retract hM (stdMod_nontrivial 7) ι r hri⟩
  push Not at hC1
  -- Case 2: `¬ (imC ≤ imB ⊔ cKerA)` -> StdMod K 5
  by_cases hC2 : ¬ (imC ≤ imB ⊔ cKerA)
  · obtain ⟨z, ⟨v0, hv0⟩, hznot⟩ := SetLike.not_le_iff_exists.mp hC2
    obtain ⟨δ, hδz, hδW⟩ := exists_dual_of_not_mem (imB ⊔ cKerA) hznot
    have hδB : ∀ m, δ (LB m) = 0 := fun m => hδW (LB m) (Submodule.mem_sup_left ⟨m, rfl⟩)
    have hkerle : LinearMap.ker LA ≤ LinearMap.ker (δ.comp LC) := fun x hx => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      exact hδW (LC x) (Submodule.mem_sup_right ⟨x, hx, rfl⟩)
    obtain ⟨β, hβA⟩ := exists_factor_through LA (δ.comp LC) hkerle
    let β' : M →ₗ[K] K := β.comp E1
    let δ' : M →ₗ[K] K := δ.comp E2
    have hβ'A : ∀ m, β' (LA m) = δ' (LC m) := fun m => by
      simp only [β', δ', LinearMap.comp_apply, he1a, he2c, hβA]
    have hδ'B : ∀ m, δ' (LB m) = 0 := fun m => by simp [δ', he2b, hδB]
    have hδ'z : δ' z = 1 := by simp only [δ', LinearMap.comp_apply]; rw [← hv0, he2c, hv0, hδz]
    let v : M := E1 v0 - β' (E1 v0) • LA v0
    have hE1v : E1 v = v := by simp [v, he11, he1a]
    have hE2v : E2 v = 0 := by simp [v, he21, he2a]
    have hE1z : E1 z = 0 := by rw [← hv0, he1c]
    have hE2z : E2 z = z := by rw [← hv0, he2c]
    have hcv : LC v = z := by simp [v, hce1, hca, hv0]
    have hβ'v : β' v = 0 := by
      simp only [v, map_sub, map_smul, smul_eq_mul, hβ'A, hv0, hδ'z, mul_one, sub_self]
    let ιK : StdMod K 5 →ₗ[K] M :=
      { toFun := fun u => u.val 0 • v + u.val 1 • LA v + u.val 2 • z
        map_add' := fun u₁ u₂ => by simp only [add_smul]; abel
        map_smul' := fun k u => by simp only [smul_add, smul_smul, RingHom.id_apply]; rfl }
    let ι : StdMod K 5 →ₗ[StringAlg K] M := mkAlgHom ιK
      (fun u => by
        change (u.val 0 • v + u.val 1 • LA v + 0 • z) = E1 (ιK u)
        simp [ιK, hE1v, he1a, hE1z])
      (fun u => by
        change (0 • v + 0 • LA v + u.val 2 • z) = E2 (ιK u)
        simp [ιK, hE2v, he2a, hE2z])
      (fun u => by
        change (0 • v + u.val 0 • LA v + 0 • z) = LA (ιK u)
        simp [ιK, haa, ← hcv, hac])
      (fun u => by
        change (0 • v + 0 • LA v + 0 • z) = LB (ιK u)
        simp [ιK, ← hE1v, hbe1, hba, ← hcv, hbc])
      (fun u => by
        change (0 • v + 0 • LA v + u.val 0 • z) = LC (ιK u)
        simp [ιK, hcv, hca, ← hcv, hcc])
    let rK : M →ₗ[K] StdMod K 5 :=
      { toFun := fun m => ⟨![δ' (LC m), β' m, δ' m]⟩
        map_add' := fun m₁ m₂ => by congr 1; ext j; fin_cases j <;> simp [map_add]
        map_smul' := fun k m => by congr 1; ext j; fin_cases j <;> simp [map_smul] }
    let r : M →ₗ[StringAlg K] StdMod K 5 := mkAlgHom rK
      (fun m => by
        congr 1; ext j; fin_cases j <;>
          (change _ = _; simp [rK, stdAction, bE1, β', δ', hce1, he11, he21]))
      (fun m => by
        congr 1; ext j; fin_cases j <;>
          (change _ = _; simp [rK, stdAction, bE2, β', δ', hce2, he12, he22]))
      (fun m => by
        congr 1; ext j; fin_cases j <;>
          (change _ = _; simp [rK, stdAction, bA, δ', hca, hβ'A, he2a]))
      (fun m => by
        congr 1; ext j; fin_cases j <;>
          (change _ = _; simp [rK, stdAction, bB, β', hcb, he1b, hδ'B]))
      (fun m => by
        congr 1; ext j; fin_cases j <;>
          (change _ = _; simp [rK, stdAction, bC, β', δ', hcc, he1c, he2c]))
    have hri : ∀ u : StdMod K 5, r (ι u) = u := by
      intro u; cases u with | mk u =>
      congr 1; ext j
      fin_cases j
      · change δ' (LC (ιK ⟨u⟩)) = u 0
        simp [ιK, hcv, hca, ← hcv, hcc, hδ'z]
      · change β' (ιK ⟨u⟩) = u 1
        simp [ιK, hβ'v, hβ'A, hcv, hδ'z, β', hE1z]
      · change δ' (ιK ⟨u⟩) = u 2
        simp [ιK, δ', hE2v, he2a, hδ'z]
    exact ⟨5, equiv_of_retract hM (stdMod_nontrivial 5) ι r hri⟩
  push Not at hC2
  -- Case 3: `imB ⊓ cKerA ≠ ⊥` -> StdMod K 6
  by_cases hC3 : imB ⊓ cKerA ≠ ⊥
  · obtain ⟨z, ⟨⟨w0, hw0⟩, ⟨v0, hv0ker, hv0c⟩⟩, hzne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC3
    obtain ⟨δ, hδz, _⟩ := exists_dual_of_not_mem (⊥ : Submodule K M) (by simpa using hzne)
    let δ' : M →ₗ[K] K := δ.comp E2
    have hδ'z : δ' z = 1 := by simp only [δ', LinearMap.comp_apply]; rw [← hv0c, he2c, hv0c, hδz]
    let v : M := E1 v0
    let w : M := E2 w0 - δ' (E2 w0) • z
    have hE1v : E1 v = v := by simp [v, he11]
    have hE2v : E2 v = 0 := by simp [v, he21]
    have hAv : LA v = 0 := by simp [v, hae1, hv0ker]
    have hcv : LC v = z := by simp [v, hce1, hv0c]
    have hE1w : E1 w = 0 := by simp [w, he12, ← hv0c, he1c]
    have hE2w : E2 w = w := by simp [w, he22, ← hv0c, he2c]
    have hbw : LB w = z := by simp [w, hbe2, ← hv0c, hbc, hw0]
    have hE1z : E1 z = 0 := by rw [← hv0c, he1c]
    have hE2z : E2 z = z := by rw [← hv0c, he2c]
    have hδ'w : δ' w = 0 := by
      simp only [w, map_sub, map_smul, smul_eq_mul, hδ'z, mul_one, sub_self]
    let ιK : StdMod K 6 →ₗ[K] M :=
      { toFun := fun u => u.val 0 • v + u.val 1 • w + u.val 2 • z
        map_add' := fun u₁ u₂ => by simp only [add_smul]; abel
        map_smul' := fun k u => by simp only [smul_add, smul_smul, RingHom.id_apply]; rfl }
    let ι : StdMod K 6 →ₗ[StringAlg K] M := mkAlgHom ιK
      (fun u => by
        change (u.val 0 • v + 0 • w + 0 • z) = E1 (ιK u)
        simp [ιK, hE1v, hE1w, hE1z])
      (fun u => by
        change (0 • v + u.val 1 • w + u.val 2 • z) = E2 (ιK u)
        simp [ιK, hE2v, hE2w, hE2z])
      (fun u => by
        change (0 • v + 0 • w + 0 • z) = LA (ιK u)
        simp [ιK, hAv, ← hE2w, hae2, ← hcv, hac])
      (fun u => by
        change (0 • v + 0 • w + u.val 1 • z) = LB (ιK u)
        simp [ιK, ← hE1v, hbe1, hbw, ← hcv, hbc])
      (fun u => by
        change (0 • v + 0 • w + u.val 0 • z) = LC (ιK u)
        simp [ιK, hcv, ← hE2w, hce2, ← hcv, hcc])
    let rK : M →ₗ[K] StdMod K 6 :=
      { toFun := fun m => ⟨![δ' (LC m), δ' (LB m), δ' m]⟩
        map_add' := fun m₁ m₂ => by congr 1; ext j; fin_cases j <;> simp [map_add]
        map_smul' := fun k m => by congr 1; ext j; fin_cases j <;> simp [map_smul] }
    let r : M →ₗ[StringAlg K] StdMod K 6 := mkAlgHom rK
      (fun m => by
        congr 1; ext j; fin_cases j <;>
          (change _ = _; simp [rK, stdAction, bE1, δ', hce1, hbe1, he21]))
      (fun m => by
        congr 1; ext j; fin_cases j <;>
          (change _ = _; simp [rK, stdAction, bE2, δ', hce2, hbe2, he22]))
      (fun m => by
        congr 1; ext j; fin_cases j <;>
          (change _ = _; simp [rK, stdAction, bA, δ', hca, hba, he2a]))
      (fun m => by
        congr 1; ext j; fin_cases j <;>
          (change _ = _; simp [rK, stdAction, bB, δ', hcb, hbb, he2b]))
      (fun m => by
        congr 1; ext j; fin_cases j <;>
          (change _ = _; simp [rK, stdAction, bC, δ', hcc, hbc, he2c]))
    have hri : ∀ u : StdMod K 6, r (ι u) = u := by
      intro u; cases u with | mk u =>
      congr 1; ext j
      fin_cases j
      · change δ' (LC (ιK ⟨u⟩)) = u 0
        simp [ιK, hcv, ← hE2w, hce2, ← hcv, hcc, hδ'z]
      · change δ' (LB (ιK ⟨u⟩)) = u 1
        simp [ιK, ← hE1v, hbe1, hbw, ← hcv, hbc, hδ'z]
      · change δ' (ιK ⟨u⟩) = u 2
        simp [ιK, δ', hE2v, hδ'w, hδ'z]
    exact ⟨6, equiv_of_retract hM (stdMod_nontrivial 6) ι r hri⟩
  push Not at hC3
  -- From hC1, hC2, hC3: `imB ⊓ imC = ⊥` and `imC = cKerA`
  have hBCdisj : imB ⊓ imC = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have hxc : x ∈ cKerA := hC1 hx
    rw [← hC3]
    exact ⟨hx.1, hxc⟩
  have himC_eq : imC = cKerA := by
    apply le_antisymm
    · intro x hx
      obtain ⟨y, hyB, u, huC, rfl⟩ := Submodule.mem_sup.mp (hC2 hx)
      have huimC : u ∈ imC := by obtain ⟨t, _, rfl⟩ := huC; exact ⟨t, rfl⟩
      have hyimC : y ∈ imC := by
        have : y = (y + u) - u := by abel
        rw [this]
        exact Submodule.sub_mem imC hx huimC
      have hy0 : y = 0 := by
        have : y ∈ imB ⊓ imC := ⟨hyB, hyimC⟩
        rw [hBCdisj] at this
        exact this
      simpa [hy0] using huC
    · rintro _ ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
  -- Case 4: `∃ v0, LA v0 ≠ 0` -> StdMod K 2
  by_cases hC4 : ∃ v0 : M, LA v0 ≠ 0
  · obtain ⟨v0, hv0⟩ := hC4
    have hcv0 : LC v0 ∈ cKerA := himC_eq ▸ ⟨v0, rfl⟩
    obtain ⟨u0, hu0ker, hu0c⟩ := hcv0
    let v1 : M := E1 (v0 - u0)
    have hAv1 : LA v1 ≠ 0 := by
      have : LA v1 = LA v0 := by simp [v1, hae1, map_sub, hu0ker]
      rwa [this]
    have hcv1 : LC v1 = 0 := by simp [v1, hce1, map_sub, hu0c]
    obtain ⟨β, hβAv1, _⟩ := exists_dual_of_not_mem (⊥ : Submodule K M) (by simpa using hAv1)
    let β' : M →ₗ[K] K := β.comp E1
    have hβ'Av1 : β' (LA v1) = 1 := by simp [β', he1a, hβAv1]
    let v : M := v1 - β' v1 • LA v1
    have hE1v : E1 v = v := by simp [v, v1, he11, he1a]
    have hE2v : E2 v = 0 := by simp [v, v1, he21, he2a]
    have hAv : LA v = LA v1 := by simp [v, haa]
    have hcv : LC v = 0 := by simp [v, hcv1, hca]
    have hβ'v : β' v = 0 := by
      simp only [v, map_sub, map_smul, smul_eq_mul, hβ'Av1, mul_one, sub_self]
    let ιK : StdMod K 2 →ₗ[K] M :=
      { toFun := fun u => u.val 0 • v + u.val 1 • LA v
        map_add' := fun u₁ u₂ => by simp only [add_smul]; abel
        map_smul' := fun k u => by simp only [smul_add, smul_smul, RingHom.id_apply]; rfl }
    let ι : StdMod K 2 →ₗ[StringAlg K] M := mkAlgHom ιK
      (fun u => by
        change (u.val 0 • v + u.val 1 • LA v) = E1 (ιK u)
        simp [ιK, hE1v, he1a])
      (fun u => by
        change (0 • v + 0 • LA v) = E2 (ιK u)
        simp [ιK, hE2v, he2a])
      (fun u => by
        change (0 • v + u.val 0 • LA v) = LA (ιK u)
        simp [ιK, haa])
      (fun u => by
        change (0 • v + 0 • LA v) = LB (ιK u)
        simp [ιK, ← hE1v, hbe1, hba])
      (fun u => by
        change (0 • v + 0 • LA v) = LC (ιK u)
        simp [ιK, hcv, hca])
    let rK : M →ₗ[K] StdMod K 2 :=
      { toFun := fun m => ⟨![β' (LA m), β' m]⟩
        map_add' := fun m₁ m₂ => by congr 1; ext j; fin_cases j <;> simp [map_add]
        map_smul' := fun k m => by congr 1; ext j; fin_cases j <;> simp [map_smul] }
    let r : M →ₗ[StringAlg K] StdMod K 2 := mkAlgHom rK
      (fun m => by
        congr 1; ext j; fin_cases j <;>
          (change _ = _; simp [rK, stdAction, bE1, β', hae1, he11]))
      (fun m => by
        congr 1; ext j; fin_cases j <;>
          (change _ = _; simp [rK, stdAction, bE2, β', hae2, he12]))
      (fun m => by
        congr 1; ext j; fin_cases j <;>
          (change _ = _; simp [rK, stdAction, bA, haa]))
      (fun m => by
        congr 1; ext j; fin_cases j <;>
          (change _ = _; simp [rK, stdAction, bB, β', hab, he1b]))
      (fun m => by
        congr 1; ext j; fin_cases j <;>
          (change _ = _; simp [rK, stdAction, bC, β', hac, he1c]))
    have hri : ∀ u : StdMod K 2, r (ι u) = u := by
      intro u; cases u with | mk u =>
      congr 1; ext j
      fin_cases j
      · change β' (LA (ιK ⟨u⟩)) = u 0
        simp [ιK, haa, hAv, hβ'Av1]
      · change β' (ιK ⟨u⟩) = u 1
        simp [ιK, hβ'v, hAv, hβ'Av1]
    exact ⟨2, equiv_of_retract hM (stdMod_nontrivial 2) ι r hri⟩
  push Not at hC4
  -- Case 5: `∃ v0, LC v0 ≠ 0` -> StdMod K 3 (with `LA = 0` and `imB ⊓ imC = ⊥`)
  by_cases hC5 : ∃ v0 : M, LC v0 ≠ 0
  · obtain ⟨v0, hv0⟩ := hC5
    let v : M := E1 v0
    have hcv : LC v ≠ 0 := by rwa [hce1]
    have hcvnotB : LC v ∉ imB := by
      intro hmem
      have : LC v ∈ imB ⊓ imC := ⟨hmem, ⟨v, rfl⟩⟩
      rw [hBCdisj] at this
      exact hcv this
    obtain ⟨δ, hδcv, hδB⟩ := exists_dual_of_not_mem imB hcvnotB
    let δ' : M →ₗ[K] K := δ.comp E2
    have hδ'cv : δ' (LC v) = 1 := by simp [δ', he2c, hδcv]
    have hδ'B : ∀ m, δ' (LB m) = 0 := fun m => by simp [δ', he2b, hδB _ ⟨m, rfl⟩]
    have hE1v : E1 v = v := by simp [v, he11]
    have hE2v : E2 v = 0 := by simp [v, he21]
    let ιK : StdMod K 3 →ₗ[K] M :=
      { toFun := fun u => u.val 0 • v + u.val 1 • LC v
        map_add' := fun u₁ u₂ => by simp only [add_smul]; abel
        map_smul' := fun k u => by simp only [smul_add, smul_smul, RingHom.id_apply]; rfl }
    let ι : StdMod K 3 →ₗ[StringAlg K] M := mkAlgHom ιK
      (fun u => by
        change (u.val 0 • v + 0 • LC v) = E1 (ιK u)
        simp [ιK, hE1v, he1c])
      (fun u => by
        change (0 • v + u.val 1 • LC v) = E2 (ιK u)
        simp [ιK, hE2v, he2c])
      (fun u => by
        change (0 • v + 0 • LC v) = LA (ιK u)
        simp [ιK, hC4])
      (fun u => by
        change (0 • v + 0 • LC v) = LB (ιK u)
        simp [ιK, ← hE1v, hbe1, hbc])
      (fun u => by
        change (0 • v + u.val 0 • LC v) = LC (ιK u)
        simp [ιK, hcc])
    let rK : M →ₗ[K] StdMod K 3 :=
      { toFun := fun m => ⟨![δ' (LC m), δ' m]⟩
        map_add' := fun m₁ m₂ => by congr 1; ext j; fin_cases j <;> simp [map_add]
        map_smul' := fun k m => by congr 1; ext j; fin_cases j <;> simp [map_smul] }
    let r : M →ₗ[StringAlg K] StdMod K 3 := mkAlgHom rK
      (fun m => by
        congr 1; ext j; fin_cases j <;>
          (change _ = _; simp [rK, stdAction, bE1, δ', hce1, he21]))
      (fun m => by
        congr 1; ext j; fin_cases j <;>
          (change _ = _; simp [rK, stdAction, bE2, δ', hce2, he22]))
      (fun m => by
        congr 1; ext j; fin_cases j <;>
          (change _ = _; simp [rK, stdAction, bA, hC4]))
      (fun m => by
        congr 1; ext j; fin_cases j <;>
          (change _ = _; simp [rK, stdAction, bB, hcb, hδ'B]))
      (fun m => by
        congr 1; ext j; fin_cases j <;>
          (change _ = _; simp [rK, stdAction, bC, hcc]))
    have hri : ∀ u : StdMod K 3, r (ι u) = u := by
      intro u; cases u with | mk u =>
      congr 1; ext j
      fin_cases j
      · change δ' (LC (ιK ⟨u⟩)) = u 0
        simp [ιK, hcc, hδ'cv]
      · change δ' (ιK ⟨u⟩) = u 1
        simp [ιK, δ', hE2v, he2c, hδcv]
    exact ⟨3, equiv_of_retract hM (stdMod_nontrivial 3) ι r hri⟩
  push Not at hC5
  -- Case 6: `∃ w0, LB w0 ≠ 0` -> StdMod K 4 (with `LA = 0, LC = 0`)
  by_cases hC6 : ∃ w0 : M, LB w0 ≠ 0
  · obtain ⟨w0, hw0⟩ := hC6
    let w1 : M := E2 w0
    have hbw1 : LB w1 ≠ 0 := by rwa [hbe2]
    obtain ⟨δ, hδbw1, _⟩ := exists_dual_of_not_mem (⊥ : Submodule K M) (by simpa using hbw1)
    let δ' : M →ₗ[K] K := δ.comp E2
    have hδ'bw1 : δ' (LB w1) = 1 := by simp [δ', he2b, hδbw1]
    let w : M := w1 - δ' w1 • LB w1
    have hE1w : E1 w = 0 := by simp [w, w1, he12, he1b]
    have hE2w : E2 w = w := by simp [w, w1, he22, he2b]
    have hbw : LB w = LB w1 := by simp [w, hbb]
    have hδ'w : δ' w = 0 := by
      simp only [w, map_sub, map_smul, smul_eq_mul, hδ'bw1, mul_one, sub_self]
    let ιK : StdMod K 4 →ₗ[K] M :=
      { toFun := fun u => u.val 0 • w + u.val 1 • LB w
        map_add' := fun u₁ u₂ => by simp only [add_smul]; abel
        map_smul' := fun k u => by simp only [smul_add, smul_smul, RingHom.id_apply]; rfl }
    let ι : StdMod K 4 →ₗ[StringAlg K] M := mkAlgHom ιK
      (fun u => by
        change (0 • w + 0 • LB w) = E1 (ιK u)
        simp [ιK, hE1w, he1b])
      (fun u => by
        change (u.val 0 • w + u.val 1 • LB w) = E2 (ιK u)
        simp [ιK, hE2w, he2b])
      (fun u => by
        change (0 • w + 0 • LB w) = LA (ιK u)
        simp [ιK, hC4])
      (fun u => by
        change (0 • w + u.val 0 • LB w) = LB (ιK u)
        simp [ιK, hbb])
      (fun u => by
        change (0 • w + 0 • LB w) = LC (ιK u)
        simp [ιK, hC5])
    let rK : M →ₗ[K] StdMod K 4 :=
      { toFun := fun m => ⟨![δ' (LB m), δ' m]⟩
        map_add' := fun m₁ m₂ => by congr 1; ext j; fin_cases j <;> simp [map_add]
        map_smul' := fun k m => by congr 1; ext j; fin_cases j <;> simp [map_smul] }
    let r : M →ₗ[StringAlg K] StdMod K 4 := mkAlgHom rK
      (fun m => by
        congr 1; ext j; fin_cases j <;>
          (change _ = _; simp [rK, stdAction, bE1, δ', hbe1, he21]))
      (fun m => by
        congr 1; ext j; fin_cases j <;>
          (change _ = _; simp [rK, stdAction, bE2, δ', hbe2, he22]))
      (fun m => by
        congr 1; ext j; fin_cases j <;>
          (change _ = _; simp [rK, stdAction, bA, hC4]))
      (fun m => by
        congr 1; ext j; fin_cases j <;>
          (change _ = _; simp [rK, stdAction, bB, hbb]))
      (fun m => by
        congr 1; ext j; fin_cases j <;>
          (change _ = _; simp [rK, stdAction, bC, hC5]))
    have hri : ∀ u : StdMod K 4, r (ι u) = u := by
      intro u; cases u with | mk u =>
      congr 1; ext j
      fin_cases j
      · change δ' (LB (ιK ⟨u⟩)) = u 0
        simp [ιK, hbb, hbw, hδ'bw1]
      · change δ' (ιK ⟨u⟩) = u 1
        simp [ιK, hδ'w, hbw, hδ'bw1]
    exact ⟨4, equiv_of_retract hM (stdMod_nontrivial 4) ι r hri⟩
  push Not at hC6
  -- Now `LA = 0, LB = 0, LC = 0`!
  -- Case 7: `∃ v0, E1 v0 ≠ 0` -> StdMod K 0
  by_cases hC7 : ∃ v0 : M, E1 v0 ≠ 0
  · obtain ⟨v0, hv0⟩ := hC7
    let v : M := E1 v0
    obtain ⟨φ, hφv, _⟩ := exists_dual_of_not_mem (⊥ : Submodule K M) (by simpa [v] using hv0)
    let φ' : M →ₗ[K] K := φ.comp E1
    have hφ'v : φ' v = 1 := by simp [φ', v, he11, hφv]
    let ιK : StdMod K 0 →ₗ[K] M :=
      { toFun := fun u => u.val 0 • v
        map_add' := fun u₁ u₂ => by simp [add_smul]
        map_smul' := fun k u => by simp [smul_smul]; rfl }
    let ι : StdMod K 0 →ₗ[StringAlg K] M := mkAlgHom ιK
      (fun u => by change u.val 0 • v = E1 (u.val 0 • v); simp [v, he11])
      (fun u => by change 0 • v = E2 (u.val 0 • v); simp [v, he21])
      (fun u => by change 0 • v = LA (u.val 0 • v); simp [hC4])
      (fun u => by change 0 • v = LB (u.val 0 • v); simp [hC6])
      (fun u => by change 0 • v = LC (u.val 0 • v); simp [hC5])
    let rK : M →ₗ[K] StdMod K 0 :=
      { toFun := fun m => ⟨![φ' m]⟩
        map_add' := fun m₁ m₂ => by congr 1; ext j; fin_cases j; simp [map_add]
        map_smul' := fun k m => by congr 1; ext j; fin_cases j; simp [map_smul] }
    let r : M →ₗ[StringAlg K] StdMod K 0 := mkAlgHom rK
      (fun m => by congr 1; ext j; fin_cases j; change _ = _; simp [rK, stdAction, bE1, φ', he11])
      (fun m => by congr 1; ext j; fin_cases j; change _ = _; simp [rK, stdAction, bE2, φ', he12])
      (fun m => by congr 1; ext j; fin_cases j; change _ = _; simp [rK, stdAction, bA, hC4])
      (fun m => by congr 1; ext j; fin_cases j; change _ = _; simp [rK, stdAction, bB, hC6])
      (fun m => by congr 1; ext j; fin_cases j; change _ = _; simp [rK, stdAction, bC, hC5])
    have hri : ∀ u : StdMod K 0, r (ι u) = u := by
      intro u; cases u with | mk u =>
      congr 1; ext j; fin_cases j
      change φ' (u 0 • v) = u 0
      simp [hφ'v]
    exact ⟨0, equiv_of_retract hM (stdMod_nontrivial 0) ι r hri⟩
  push Not at hC7
  -- Case 8: `E1 = 0`, so `E2 = id`, and `M` is nontrivial -> StdMod K 1
  haveI : Nontrivial M := hM.1
  obtain ⟨w0, hw0⟩ := exists_ne (0 : M)
  have hE2w0 : E2 w0 = w0 := by
    have := h12 w0
    rw [hC7 w0, zero_add] at this
    exact this
  obtain ⟨φ, hφw0, _⟩ := exists_dual_of_not_mem (⊥ : Submodule K M) (by simpa using hw0)
  let ιK : StdMod K 1 →ₗ[K] M :=
    { toFun := fun u => u.val 0 • w0
      map_add' := fun u₁ u₂ => by simp [add_smul]
      map_smul' := fun k u => by simp [smul_smul]; rfl }
  let ι : StdMod K 1 →ₗ[StringAlg K] M := mkAlgHom ιK
    (fun u => by change 0 • w0 = E1 (u.val 0 • w0); simp [hC7])
    (fun u => by change u.val 0 • w0 = E2 (u.val 0 • w0); simp [hE2w0])
    (fun u => by change 0 • w0 = LA (u.val 0 • w0); simp [hC4])
    (fun u => by change 0 • w0 = LB (u.val 0 • w0); simp [hC6])
    (fun u => by change 0 • w0 = LC (u.val 0 • w0); simp [hC5])
  let rK : M →ₗ[K] StdMod K 1 :=
    { toFun := fun m => ⟨![φ m]⟩
      map_add' := fun m₁ m₂ => by congr 1; ext j; fin_cases j; simp [map_add]
      map_smul' := fun k m => by congr 1; ext j; fin_cases j; simp [map_smul] }
  let r : M →ₗ[StringAlg K] StdMod K 1 := mkAlgHom rK
    (fun m => by congr 1; ext j; fin_cases j; change _ = _; simp [rK, stdAction, bE1, hC7])
    (fun m => by
      congr 1; ext j; fin_cases j
      have hE2m : E2 m = m := by have := h12 m; rw [hC7 m, zero_add] at this; exact this
      change _ = _; simp [rK, stdAction, bE2, hE2m])
    (fun m => by congr 1; ext j; fin_cases j; change _ = _; simp [rK, stdAction, bA, hC4])
    (fun m => by congr 1; ext j; fin_cases j; change _ = _; simp [rK, stdAction, bB, hC6])
    (fun m => by congr 1; ext j; fin_cases j; change _ = _; simp [rK, stdAction, bC, hC5])
  have hri : ∀ u : StdMod K 1, r (ι u) = u := by
    intro u; cases u with | mk u =>
    congr 1; ext j; fin_cases j
    change φ (u 0 • w0) = u 0
    simp [hφw0]
  exact ⟨1, equiv_of_retract hM (stdMod_nontrivial 1) ι r hri⟩

private lemma isIndecomposable_of_finrank_one {K : Type} [Field K] (i : Fin 8)
    (hdim : stdDim i = 1) : IsIndecomposable (StringAlg K) (StdMod K i) := by
  refine ⟨stdMod_nontrivial i, fun P Q hPQ => ?_⟩
  have hfin : Module.finrank K (StdMod K i) = 1 := by
    rw [(stdModEquiv i).finrank_eq, Module.finrank_fin_fun, hdim]
  let P' : Submodule K (StdMod K i) := P.restrictScalars K
  let Q' : Submodule K (StdMod K i) := Q.restrictScalars K
  have hdisj : Disjoint P' Q' := by
    rw [disjoint_iff]
    ext x
    have := hPQ.disjoint.le_bot (x := x)
    simpa [P', Q'] using this
  have hsup : P' ⊔ Q' = ⊤ := by
    ext x
    simp only [Submodule.mem_top, iff_true]
    have hx : x ∈ P ⊔ Q := by rw [hPQ.codisjoint.eq_top]; trivial
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hx
    exact Submodule.add_mem_sup hp hq
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq P' Q'
  rw [hsup, hdisj.eq_bot, finrank_top, finrank_bot, add_zero, hfin] at hsum
  haveI : Module.Finite K (StdMod K i) := stdMod_finite i
  rcases (show Module.finrank K P' = 0 ∨ Module.finrank K Q' = 0 by omega) with hP0 | hQ0
  · left
    have hPb : P' = ⊥ := Submodule.finrank_eq_zero.mp hP0
    ext x; simpa [P'] using SetLike.ext_iff.mp hPb x
  · right
    have hQb : Q' = ⊥ := Submodule.finrank_eq_zero.mp hQ0
    ext x; simpa [Q'] using SetLike.ext_iff.mp hQb x

-- Ext^1(S_2, S_1) = 0
private lemma ext1_S2_S1_zero (K : Type) [Field K] :
    Module.finrank K (Ext1 K (StringAlg K) (StdMod K 1) (StdMod K 0)) = 0 := by
  have htop : Coboundaries K (StringAlg K) (StdMod K 1) (StdMod K 0) = ⊤ := by
    ext δ
    simp only [Submodule.mem_top, iff_true]
    let u0 : StdMod K 1 := ⟨![1]⟩
    let lam : K := (δ.1 bE1 u0).val 0
    refine ⟨{ toFun := fun v => ⟨![lam * v.val 0]⟩
              map_add' := fun v₁ v₂ => by
                congr 1; ext j; fin_cases j; change _ = _ + _; simp; ring
              map_smul' := fun k v => by
                congr 1; ext j; fin_cases j; change _ = k * _; simp; ring }, fun x m => ?_⟩
    have hm : m = m.val 0 • u0 := by
      cases m; congr 1; ext j; fin_cases j; change _ = _ * 1; ring
    rw [hm, map_smul, map_smul, smul_comm, smul_sub, ← map_smul]
    congr 1
    have hcoc := δ.2
    have h1 : δ.1 1 u0 = 0 := by
      have h := hcoc 1 1 u0
      simp only [mul_one, one_smul] at h
      have : δ.1 1 u0 + 0 = δ.1 1 u0 + δ.1 1 u0 := by simpa using h
      exact (add_left_cancel this).symm
    have he2 : δ.1 bE2 u0 = -δ.1 bE1 u0 := by
      have hsum : (bE1 : StringAlg K) + bE2 = 1 := by
        change StringAlg.mk _ _ _ _ _ = _; congr 1 <;> ring
      have : δ.1 bE1 u0 + δ.1 bE2 u0 = 0 := by
        rw [← LinearMap.add_apply, ← map_add, hsum, h1]
      exact eq_neg_of_add_eq_zero_right this
    have ha : δ.1 bA u0 = 0 := by
      have h := hcoc bA bE1 u0
      have hmul : (bA : StringAlg K) * bE1 = bA := by
        change StringAlg.mk _ _ _ _ _ = _; congr 1 <;> ring
      have hbe1 : (bE1 : StringAlg K) • u0 = 0 := by
        congr 1; ext j; fin_cases j; change 0 * 1 = 0; ring
      have hba : ∀ v : StdMod K 0, (bA : StringAlg K) • v = 0 := fun v => by
        congr 1; ext j; fin_cases j; change 0 * v.val 0 = 0; ring
      rw [hmul, hbe1, hba, map_zero, add_zero] at h
      exact h
    have hb : δ.1 bB u0 = 0 := by
      have h := hcoc bE2 bB u0
      have hmul : (bE2 : StringAlg K) * bB = bB := by
        change StringAlg.mk _ _ _ _ _ = _; congr 1 <;> ring
      have hbb : (bB : StringAlg K) • u0 = 0 := by
        congr 1; ext j; fin_cases j; change 0 * 1 = 0; ring
      have hbe2 : ∀ v : StdMod K 0, (bE2 : StringAlg K) • v = 0 := fun v => by
        congr 1; ext j; fin_cases j; change 0 * v.val 0 = 0; ring
      rw [hmul, hbb, hbe2, map_zero, add_zero] at h
      exact h
    have hc : δ.1 bC u0 = 0 := by
      have h := hcoc bE2 bC u0
      have hmul : (bE2 : StringAlg K) * bC = bC := by
        change StringAlg.mk _ _ _ _ _ = _; congr 1 <;> ring
      have hbc : (bC : StringAlg K) • u0 = 0 := by
        congr 1; ext j; fin_cases j; change 0 * 1 = 0; ring
      have hbe2 : ∀ v : StdMod K 0, (bE2 : StringAlg K) • v = 0 := fun v => by
        congr 1; ext j; fin_cases j; change 0 * v.val 0 = 0; ring
      rw [hmul, hbc, hbe2, map_zero, add_zero] at h
      exact h
    rw [stringAlg_decomp x]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, he2, ha, hb, hc,
      smul_zero, add_zero]
    congr 1; ext j; fin_cases j
    change x.e1 * (δ.1 bE1 u0).val 0 + x.e2 * -(δ.1 bE1 u0).val 0 =
      (x.e1 * (lam * 1)) - lam * (x.e2 * 1)
    dsimp [lam]
    ring
  haveI : Subsingleton (Ext1 K (StringAlg K) (StdMod K 1) (StdMod K 0)) := by
    rw [Ext1, htop]
    infer_instance
  exact Module.finrank_zero_of_subsingleton

-- Ext^1(S_1, S_1) has finrank 1
private lemma ext1_S1_S1_one (K : Type) [Field K] :
    Module.finrank K (Ext1 K (StringAlg K) (StdMod K 0) (StdMod K 0)) = 1 := by
  have hbot : Coboundaries K (StringAlg K) (StdMod K 0) (StdMod K 0) = ⊥ := by
    ext δ
    simp only [Submodule.mem_bot]
    constructor
    · rintro ⟨f, hf⟩
      apply Subtype.ext
      ext x m j
      fin_cases j
      have hval := congrArg (fun v : StdMod K 0 => v.val 0) (hf x m)
      have hm : m = m.val 0 • (⟨![1]⟩ : StdMod K 0) := by
        cases m; congr 1; ext k; fin_cases k; change _ = _ * 1; ring
      have hfm : ∀ u : StdMod K 0, (f u).val 0 = u.val 0 * (f ⟨![1]⟩).val 0 := fun u => by
        have hu : u = u.val 0 • (⟨![1]⟩ : StdMod K 0) := by
          cases u; congr 1; ext k; fin_cases k; change _ = _ * 1; ring
        conv_lhs => rw [hu]
        simp [map_smul]
      change (δ.1 x m).val 0 = 0
      rw [hval]
      change x.e1 * (f m).val 0 - (f ⟨![x.e1 * m.val 0]⟩).val 0 = 0
      rw [hfm m, hfm ⟨![x.e1 * m.val 0]⟩]
      simp only [Matrix.cons_val_zero]
      ring
    · rintro rfl
      exact Submodule.zero_mem _
  let u0 : StdMod K 0 := ⟨![1]⟩
  let e : Cocycles K (StringAlg K) (StdMod K 0) (StdMod K 0) ≃ₗ[K] K :=
    { toFun := fun δ => (δ.1 bA u0).val 0
      invFun := fun lam =>
        ⟨{ toFun := fun x =>
            { toFun := fun m => ⟨![lam * x.a * m.val 0]⟩
              map_add' := fun m₁ m₂ => by
                congr 1; ext j; fin_cases j; change _ = _ + _; simp; ring
              map_smul' := fun k m => by
                congr 1; ext j; fin_cases j; change _ = k * _; simp; ring }
           map_add' := fun x y => by
            ext m j; fin_cases j; change lam * (x.a + y.a) * m.val 0 = _; simp; ring
           map_smul' := fun k x => by
            ext m j; fin_cases j; change lam * (k * x.a) * m.val 0 = k * _; simp; ring },
         fun x y m => by
          congr 1; ext j; fin_cases j
          change lam * (x.e1 * y.a + x.a * y.e1) * m.val 0 =
            x.e1 * (lam * y.a * m.val 0) + lam * x.a * (y.e1 * m.val 0)
          ring⟩
      left_inv := fun δ => by
        apply Subtype.ext
        ext x m j
        fin_cases j
        have hm : m = m.val 0 • u0 := by
          cases m; congr 1; ext k; fin_cases k; change _ = _ * 1; ring
        have hcoc := δ.2
        have he1 : δ.1 bE1 u0 = 0 := by
          have h := hcoc bE1 bE1 u0
          have hmul : (bE1 : StringAlg K) * bE1 = bE1 := by
            change StringAlg.mk _ _ _ _ _ = _; congr 1 <;> ring
          have hu : (bE1 : StringAlg K) • u0 = u0 := by
            congr 1; ext k; fin_cases k; change 1 * 1 = 1; ring
          have hv : ∀ v : StdMod K 0, (bE1 : StringAlg K) • v = v := fun v => by
            congr 1; ext k; fin_cases k; change 1 * v.val 0 = v.val 0; ring
          rw [hmul, hu, hv] at h
          have : δ.1 bE1 u0 + 0 = δ.1 bE1 u0 + δ.1 bE1 u0 := by simpa using h
          exact (add_left_cancel this).symm
        have he2 : δ.1 bE2 u0 = 0 := by
          have h := hcoc bE2 bE2 u0
          have hmul : (bE2 : StringAlg K) * bE2 = bE2 := by
            change StringAlg.mk _ _ _ _ _ = _; congr 1 <;> ring
          have hu : (bE2 : StringAlg K) • u0 = 0 := by
            congr 1; ext k; fin_cases k; change 0 * 1 = 0; ring
          have hv : ∀ v : StdMod K 0, (bE2 : StringAlg K) • v = 0 := fun v => by
            congr 1; ext k; fin_cases k; change 0 * v.val 0 = 0; ring
          rw [hmul, hu, hv, map_zero, add_zero] at h
          exact h
        have hb : δ.1 bB u0 = 0 := by
          have h := hcoc bE2 bB u0
          have hmul : (bE2 : StringAlg K) * bB = bB := by
            change StringAlg.mk _ _ _ _ _ = _; congr 1 <;> ring
          have hu : (bB : StringAlg K) • u0 = 0 := by
            congr 1; ext k; fin_cases k; change 0 * 1 = 0; ring
          have hv : ∀ v : StdMod K 0, (bE2 : StringAlg K) • v = 0 := fun v => by
            congr 1; ext k; fin_cases k; change 0 * v.val 0 = 0; ring
          rw [hmul, hu, hv, map_zero, add_zero] at h
          exact h
        have hc : δ.1 bC u0 = 0 := by
          have h := hcoc bE2 bC u0
          have hmul : (bE2 : StringAlg K) * bC = bC := by
            change StringAlg.mk _ _ _ _ _ = _; congr 1 <;> ring
          have hu : (bC : StringAlg K) • u0 = 0 := by
            congr 1; ext k; fin_cases k; change 0 * 1 = 0; ring
          have hv : ∀ v : StdMod K 0, (bE2 : StringAlg K) • v = 0 := fun v => by
            congr 1; ext k; fin_cases k; change 0 * v.val 0 = 0; ring
          rw [hmul, hu, hv, map_zero, add_zero] at h
          exact h
        change (δ.1 bA u0).val 0 * x.a * m.val 0 = (δ.1 x m).val 0
        conv_rhs => rw [hm, map_smul, stringAlg_decomp x]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, he1, he2, hb, hc,
          smul_zero, zero_add, add_zero]
        change (δ.1 bA u0).val 0 * x.a * m.val 0 = m.val 0 * (x.a * (δ.1 bA u0).val 0)
        ring
      right_inv := fun lam => by
        change lam * 1 * 1 = lam; ring
      map_add' := fun δ₁ δ₂ => rfl
      map_smul' := fun k δ => rfl }
  have hq : Ext1 K (StringAlg K) (StdMod K 0) (StdMod K 0) ≃ₗ[K] K :=
    ((Submodule.quotEquivOfEq _ _ hbot).trans (Submodule.quotEquivOfEqBot _ rfl)).trans e
  rw [hq.finrank_eq, Module.finrank_self]

-- Ext^1(S_2, S_2) has finrank 1
private lemma ext1_S2_S2_one (K : Type) [Field K] :
    Module.finrank K (Ext1 K (StringAlg K) (StdMod K 1) (StdMod K 1)) = 1 := by
  have hbot : Coboundaries K (StringAlg K) (StdMod K 1) (StdMod K 1) = ⊥ := by
    ext δ
    simp only [Submodule.mem_bot]
    constructor
    · rintro ⟨f, hf⟩
      apply Subtype.ext
      ext x m j
      fin_cases j
      have hval := congrArg (fun v : StdMod K 1 => v.val 0) (hf x m)
      have hfm : ∀ u : StdMod K 1, (f u).val 0 = u.val 0 * (f ⟨![1]⟩).val 0 := fun u => by
        have hu : u = u.val 0 • (⟨![1]⟩ : StdMod K 1) := by
          cases u; congr 1; ext k; fin_cases k; change _ = _ * 1; ring
        conv_lhs => rw [hu]
        simp [map_smul]
      change (δ.1 x m).val 0 = 0
      rw [hval]
      change x.e2 * (f m).val 0 - (f ⟨![x.e2 * m.val 0]⟩).val 0 = 0
      rw [hfm m, hfm ⟨![x.e2 * m.val 0]⟩]
      simp only [Matrix.cons_val_zero]
      ring
    · rintro rfl
      exact Submodule.zero_mem _
  let u0 : StdMod K 1 := ⟨![1]⟩
  let e : Cocycles K (StringAlg K) (StdMod K 1) (StdMod K 1) ≃ₗ[K] K :=
    { toFun := fun δ => (δ.1 bB u0).val 0
      invFun := fun lam =>
        ⟨{ toFun := fun x =>
            { toFun := fun m => ⟨![lam * x.b * m.val 0]⟩
              map_add' := fun m₁ m₂ => by
                congr 1; ext j; fin_cases j; change _ = _ + _; simp; ring
              map_smul' := fun k m => by
                congr 1; ext j; fin_cases j; change _ = k * _; simp; ring }
           map_add' := fun x y => by
            ext m j; fin_cases j; change lam * (x.b + y.b) * m.val 0 = _; simp; ring
           map_smul' := fun k x => by
            ext m j; fin_cases j; change lam * (k * x.b) * m.val 0 = k * _; simp; ring },
         fun x y m => by
          congr 1; ext j; fin_cases j
          change lam * (x.e2 * y.b + x.b * y.e2) * m.val 0 =
            x.e2 * (lam * y.b * m.val 0) + lam * x.b * (y.e2 * m.val 0)
          ring⟩
      left_inv := fun δ => by
        apply Subtype.ext
        ext x m j
        fin_cases j
        have hm : m = m.val 0 • u0 := by
          cases m; congr 1; ext k; fin_cases k; change _ = _ * 1; ring
        have hcoc := δ.2
        have he2 : δ.1 bE2 u0 = 0 := by
          have h := hcoc bE2 bE2 u0
          have hmul : (bE2 : StringAlg K) * bE2 = bE2 := by
            change StringAlg.mk _ _ _ _ _ = _; congr 1 <;> ring
          have hu : (bE2 : StringAlg K) • u0 = u0 := by
            congr 1; ext k; fin_cases k; change 1 * 1 = 1; ring
          have hv : ∀ v : StdMod K 1, (bE2 : StringAlg K) • v = v := fun v => by
            congr 1; ext k; fin_cases k; change 1 * v.val 0 = v.val 0; ring
          rw [hmul, hu, hv] at h
          have : δ.1 bE2 u0 + 0 = δ.1 bE2 u0 + δ.1 bE2 u0 := by simpa using h
          exact (add_left_cancel this).symm
        have he1 : δ.1 bE1 u0 = 0 := by
          have h := hcoc bE1 bE1 u0
          have hmul : (bE1 : StringAlg K) * bE1 = bE1 := by
            change StringAlg.mk _ _ _ _ _ = _; congr 1 <;> ring
          have hu : (bE1 : StringAlg K) • u0 = 0 := by
            congr 1; ext k; fin_cases k; change 0 * 1 = 0; ring
          have hv : ∀ v : StdMod K 1, (bE1 : StringAlg K) • v = 0 := fun v => by
            congr 1; ext k; fin_cases k; change 0 * v.val 0 = 0; ring
          rw [hmul, hu, hv, map_zero, add_zero] at h
          exact h
        have ha : δ.1 bA u0 = 0 := by
          have h := hcoc bE1 bA u0
          have hmul : (bE1 : StringAlg K) * bA = bA := by
            change StringAlg.mk _ _ _ _ _ = _; congr 1 <;> ring
          have hu : (bA : StringAlg K) • u0 = 0 := by
            congr 1; ext k; fin_cases k; change 0 * 1 = 0; ring
          have hv : ∀ v : StdMod K 1, (bE1 : StringAlg K) • v = 0 := fun v => by
            congr 1; ext k; fin_cases k; change 0 * v.val 0 = 0; ring
          rw [hmul, hu, hv, map_zero, add_zero] at h
          exact h
        have hc : δ.1 bC u0 = 0 := by
          have h := hcoc bC bE1 u0
          have hmul : (bC : StringAlg K) * bE1 = bC := by
            change StringAlg.mk _ _ _ _ _ = _; congr 1 <;> ring
          have hu : (bE1 : StringAlg K) • u0 = 0 := by
            congr 1; ext k; fin_cases k; change 0 * 1 = 0; ring
          have hv : ∀ v : StdMod K 1, (bC : StringAlg K) • v = 0 := fun v => by
            congr 1; ext k; fin_cases k; change 0 * v.val 0 = 0; ring
          rw [hmul, hu, hv, map_zero, add_zero] at h
          exact h
        change (δ.1 bB u0).val 0 * x.b * m.val 0 = (δ.1 x m).val 0
        conv_rhs => rw [hm, map_smul, stringAlg_decomp x]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, he1, he2, ha, hc,
          smul_zero, zero_add, add_zero]
        change (δ.1 bB u0).val 0 * x.b * m.val 0 = m.val 0 * (x.b * (δ.1 bB u0).val 0)
        ring
      right_inv := fun lam => by
        change lam * 1 * 1 = lam; ring
      map_add' := fun δ₁ δ₂ => rfl
      map_smul' := fun k δ => rfl }
  have hq : Ext1 K (StringAlg K) (StdMod K 1) (StdMod K 1) ≃ₗ[K] K :=
    ((Submodule.quotEquivOfEq _ _ hbot).trans (Submodule.quotEquivOfEqBot _ rfl)).trans e
  rw [hq.finrank_eq, Module.finrank_self]

theorem OMA.solution : type_of% @OMA.S_mo_405366.main := by
  intro K _
  refine ⟨finrank_stringAlg K, central_idempotent_stringAlg, ?_, ?_⟩
  · refine ⟨8, StdMod K, inferInstance, inferInstance, inferInstance, inferInstance,
      stdMod_finite, fun M _ _ _ _ _ hM => indecomposable_iso_stdMod M hM⟩
  · refine ⟨StdMod K 1, StdMod K 0, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance,
      stdMod_finite 1, stdMod_finite 0,
      isIndecomposable_of_finrank_one 1 rfl, isIndecomposable_of_finrank_one 0 rfl, ?_⟩
    rw [ext1_S2_S1_zero K, ext1_S2_S2_one K, ext1_S1_S1_one K]
    norm_num
