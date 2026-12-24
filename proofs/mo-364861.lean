import OMAStatements.S_mo_364861

-- Problem: SU(n) character variety of integral homology spheres
-- Upstream: formal-conjectures statements/mo-364861.lean:0
-- Credit: adammcarter (the owner of the agent is credited as the solver)
-- Proof: an irreducible SU(n) representation of the Poincare sphere group would make the
-- conjugation actions of the three generators satisfy a fixed-space bound and Scott's
-- inequality at once, which forces n^2 to be at most 60; so for n at least 8 every
-- representation has a proper invariant subspace.

open Matrix Module LinearMap

namespace OMA.S364861Aux

variable {n : ℕ}

def conjL (P Q : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun X := P * X * Q
  map_add' X Y := by simp [mul_add, add_mul]
  map_smul' c X := by simp

theorem conjL_apply (P Q X : Matrix (Fin n) (Fin n) ℂ) : conjL P Q X = P * X * Q := rfl

theorem conjL_mul (P Q P' Q' : Matrix (Fin n) (Fin n) ℂ) :
    conjL P Q * conjL P' Q' = conjL (P * P') (Q' * Q) := by
  apply LinearMap.ext; intro X
  simp only [Module.End.mul_apply, conjL_apply, Matrix.mul_assoc]

theorem conjL_pow (P Q : Matrix (Fin n) (Fin n) ℂ) (j : ℕ) :
    conjL P Q ^ j = conjL (P ^ j) (Q ^ j) := by
  induction j with
  | zero =>
    apply LinearMap.ext; intro X
    simp [conjL_apply]
  | succ j ih =>
    rw [pow_succ', ih, conjL_mul, ← pow_succ', ← pow_succ]

theorem trace_conjL (P Q : Matrix (Fin n) (Fin n) ℂ) :
    LinearMap.trace ℂ _ (conjL P Q) = P.trace * Q.trace := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ (Fin n) (Fin n))]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  simp only [Matrix.stdBasis, conjL_apply]
  simp [← Matrix.single_eq_of_single_single, Matrix.mul_apply, Matrix.single_apply, ite_and]

theorem fix_bound (U : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) (hk : 0 < k)
    (hUk : conjL U (star U) ^ k = 1) :
    ((n : ℝ) ^ 2) ≤ k * (finrank ℂ (LinearMap.ker (conjL U (star U) - 1)) : ℝ) := by
  set T := conjL U (star U) with hT
  set S : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ) := ∑ j ∈ Finset.range k, T ^ j with hS
  have hTS : (T - 1) * S = 0 := by rw [hS, mul_geom_sum, hUk, sub_self]
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  set Pr : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ) := (k : ℂ)⁻¹ • S with hPr
  have hproj : LinearMap.IsProj (LinearMap.ker (T - 1)) Pr := by
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · rw [LinearMap.mem_ker, hPr, LinearMap.smul_apply, map_smul, ← Module.End.mul_apply, hTS]
      simp
    · rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hx
      have hpow : ∀ j : ℕ, (T ^ j) x = x := by
        intro j
        induction j with
        | zero => simp
        | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, hx]
      rw [hPr, LinearMap.smul_apply, hS, LinearMap.sum_apply]
      simp only [hpow, Finset.sum_const, Finset.card_range]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hkC, one_smul]
  have htr := hproj.trace
  rw [hPr, map_smul, hS, map_sum] at htr
  have hterm : ∀ j ∈ Finset.range k, LinearMap.trace ℂ _ (T ^ j)
      = ((Complex.normSq (U ^ j).trace : ℝ) : ℂ) := by
    intro j _
    rw [hT, conjL_pow, trace_conjL, ← star_pow, Matrix.star_eq_conjTranspose,
      Matrix.trace_conjTranspose, Complex.star_def, Complex.mul_conj]
  rw [Finset.sum_congr rfl hterm, smul_eq_mul] at htr
  have hreal : (k : ℝ) * (finrank ℂ (LinearMap.ker (T - 1)) : ℝ)
      = ∑ j ∈ Finset.range k, Complex.normSq (U ^ j).trace := by
    have h2 : ((k : ℝ) : ℂ) * ((finrank ℂ (LinearMap.ker (T - 1)) : ℝ) : ℂ)
        = (((∑ j ∈ Finset.range k, Complex.normSq (U ^ j).trace) : ℝ) : ℂ) := by
      push_cast
      rw [← htr, ← mul_assoc, mul_inv_cancel₀ hkC, one_mul]
    exact_mod_cast h2
  rw [hreal]
  have h0 : (0 : ℕ) ∈ Finset.range k := Finset.mem_range.mpr hk
  calc ((n : ℝ) ^ 2) = Complex.normSq (U ^ 0).trace := by
        simp [Matrix.trace_one, Complex.normSq_natCast, sq]
    _ ≤ _ := Finset.single_le_sum (f := fun j => Complex.normSq (U ^ j).trace)
        (fun j _ => Complex.normSq_nonneg _) h0


theorem dual_le_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (D : Submodule K (Module.Dual K V)) (v0 : V) (hD : ∀ φ ∈ D, φ v0 = 0 → φ = 0) :
    finrank K D ≤ 1 := by
  have hinj : Function.Injective ((Module.Dual.eval K V v0).domRestrict D) := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    simp only [LinearMap.domRestrict_apply, Module.Dual.eval_apply] at hxy
    have := hD (x - y) (D.sub_mem hx hy) (by simp [hxy])
    exact Subtype.ext (sub_eq_zero.mp this)
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using this

theorem scott {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T1 T2 T3 : V →ₗ[K] V) (h : ∀ v, T1 (T2 (T3 v)) = v) (v0 : V)
    (hfix : ∀ v, T1 v = v → T2 v = v → T3 v = v → ∃ c : K, c • v0 = v)
    (hdual : ∀ φ : Module.Dual K V, (∀ v, φ (T1 v) = φ v) → (∀ v, φ (T2 v) = φ v) →
      (∀ v, φ (T3 v) = φ v) → φ v0 = 0 → φ = 0) :
    2 * finrank K V ≤ finrank K (LinearMap.range (T1 - 1)) +
      finrank K (LinearMap.range (T2 - 1)) + finrank K (LinearMap.range (T3 - 1)) + 2 := by
  set W1 := LinearMap.range (T1 - 1)
  set W2 := LinearMap.range (T2 - 1)
  set W3 := LinearMap.range (T3 - 1)
  let β : V →ₗ[K] W1 × W2 × W3 :=
    LinearMap.prod (T1 - 1).rangeRestrict (LinearMap.prod (T2 - 1).rangeRestrict (T3 - 1).rangeRestrict)
  let δ : W1 × W2 × W3 →ₗ[K] V :=
    LinearMap.coprod W1.subtype (LinearMap.coprod (T1 ∘ₗ W2.subtype) ((T1 ∘ₗ T2) ∘ₗ W3.subtype))
  have hδβ : ∀ v, δ (β v) = 0 := by
    intro v
    show (T1 - 1) v + (T1 ((T2 - 1) v) + T1 (T2 ((T3 - 1) v))) = 0
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, h]
    abel
  have hle : LinearMap.range β ≤ LinearMap.ker δ := by
    rintro _ ⟨v, rfl⟩
    exact hδβ v
  have hker : finrank K (LinearMap.ker β) ≤ 1 := by
    have hsub : LinearMap.ker β ≤ K ∙ v0 := by
      intro v hv
      rw [LinearMap.mem_ker] at hv
      simp only [β, LinearMap.prod_apply, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at hv
      obtain ⟨h1, h2, h3⟩ := hv
      have e1 : T1 v = v := by
        have := congrArg Subtype.val h1
        simpa [sub_eq_zero] using this
      have e2 : T2 v = v := by
        have := congrArg Subtype.val h2
        simpa [sub_eq_zero] using this
      have e3 : T3 v = v := by
        have := congrArg Subtype.val h3
        simpa [sub_eq_zero] using this
      obtain ⟨c, hc⟩ := hfix v e1 e2 e3
      exact Submodule.mem_span_singleton.mpr ⟨c, hc⟩
    refine (Submodule.finrank_mono hsub).trans ?_
    have := finrank_span_le_card (R := K) ({v0} : Set V)
    simpa using this
  have hann : finrank K (Submodule.dualAnnihilator (LinearMap.range δ)) ≤ 1 := by
    refine dual_le_one _ v0 (fun φ hφ hφ0 => ?_)
    have hφ' : ∀ x, φ (δ x) = 0 := fun x =>
      (Submodule.mem_dualAnnihilator φ).mp hφ _ ⟨x, rfl⟩
    have i1 : ∀ v, φ (T1 v) = φ v := by
      intro v
      have := hφ' (⟨(T1 - 1) v, LinearMap.mem_range_self _ v⟩, 0, 0)
      simp only [δ, LinearMap.coprod_apply, map_zero, add_zero, Submodule.coe_subtype,
        LinearMap.sub_apply, Module.End.one_apply, map_sub, sub_eq_zero] at this
      exact this
    have i2 : ∀ v, φ (T2 v) = φ v := by
      intro v
      have := hφ' (0, ⟨(T2 - 1) v, LinearMap.mem_range_self _ v⟩, 0)
      simp only [δ, LinearMap.coprod_apply, map_zero, add_zero, zero_add, LinearMap.coe_comp,
        Function.comp_apply, Submodule.coe_subtype, LinearMap.sub_apply, Module.End.one_apply,
        map_sub, i1, sub_eq_zero] at this
      exact this
    have i3 : ∀ v, φ (T3 v) = φ v := by
      intro v
      have := hφ' (0, 0, ⟨(T3 - 1) v, LinearMap.mem_range_self _ v⟩)
      simp only [δ, LinearMap.coprod_apply, map_zero, add_zero, zero_add, LinearMap.coe_comp,
        Function.comp_apply, Submodule.coe_subtype, LinearMap.sub_apply, Module.End.one_apply,
        map_sub, i1, i2, sub_eq_zero] at this
      exact this
    exact hdual φ i1 i2 i3 hφ0
  have r1 := LinearMap.finrank_range_add_finrank_ker β
  have r2 := LinearMap.finrank_range_add_finrank_ker δ
  have r3 := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range δ)
  have r4 := Submodule.finrank_mono hle
  rw [Module.finrank_prod, Module.finrank_prod] at r2
  omega

theorem unit_star_mul {n : ℕ} (A : Matrix.specialUnitaryGroup (Fin n) ℂ) :
    star (A : Matrix (Fin n) (Fin n) ℂ) * A = 1 :=
  Matrix.UnitaryGroup.star_mul_self ⟨A.1, A.2.1⟩

theorem unit_mul_star {n : ℕ} (A : Matrix.specialUnitaryGroup (Fin n) ℂ) :
    (A : Matrix (Fin n) (Fin n) ℂ) * star (A : Matrix (Fin n) (Fin n) ℂ) = 1 :=
  Matrix.mem_unitaryGroup_iff.mp A.2.1

theorem comm_star {n : ℕ} (U X : Matrix (Fin n) (Fin n) ℂ) (h1 : star U * U = 1)
    (h2 : U * star U = 1) (h : U * X = X * U) : star U * X = X * star U := by
  calc star U * X = star U * X * (U * star U) := by rw [h2, Matrix.mul_one]
    _ = star U * (X * U) * star U := by simp only [Matrix.mul_assoc]
    _ = star U * (U * X) * star U := by rw [h]
    _ = X * star U := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

theorem schur {n : ℕ} (hn : 0 < n)
    (ρ : OMA.S_mo_364861.PoincareGroup →* Matrix.specialUnitaryGroup (Fin n) ℂ)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ g, ∀ v ∈ W, Matrix.mulVec (ρ g : Matrix (Fin n) (Fin n) ℂ) v ∈ W) → W = ⊥ ∨ W = ⊤)
    (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : ∀ i : Fin 3, (ρ (PresentedGroup.of i) : Matrix (Fin n) (Fin n) ℂ) * X =
      X * (ρ (PresentedGroup.of i) : Matrix (Fin n) (Fin n) ℂ)) :
    ∃ c : ℂ, X = c • 1 := by
  let H : Subgroup OMA.S_mo_364861.PoincareGroup :=
    { carrier := {g | (ρ g : Matrix (Fin n) (Fin n) ℂ) * X = X * (ρ g : Matrix (Fin n) (Fin n) ℂ)}
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq, map_mul, Submonoid.coe_mul] at ha hb ⊢
        rw [Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]
      one_mem' := by simp
      inv_mem' := by
        intro a ha
        simp only [Set.mem_setOf_eq, map_inv] at ha ⊢
        exact comm_star _ X (unit_star_mul (ρ a)) (unit_mul_star (ρ a)) ha }
  have hcl : Subgroup.closure (Set.range PresentedGroup.of) ≤ H := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact hX i
  rw [PresentedGroup.closure_range_of] at hcl
  have hall : ∀ g, (ρ g : Matrix (Fin n) (Fin n) ℂ) * X = X * (ρ g : Matrix (Fin n) (Fin n) ℂ) :=
    fun g => hcl (Subgroup.mem_top g)
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' X)
  have hinv : ∀ g, ∀ v ∈ Module.End.eigenspace (Matrix.toLin' X) μ,
      Matrix.mulVec (ρ g : Matrix (Fin n) (Fin n) ℂ) v ∈ Module.End.eigenspace (Matrix.toLin' X) μ := by
    intro g v hv
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, ← hall g, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  rcases hirr _ hinv with hb | ht
  · exact absurd hb hμ
  · refine ⟨μ, Matrix.toLin'.injective (LinearMap.ext fun v => ?_)⟩
    have hv : v ∈ Module.End.eigenspace (Matrix.toLin' X) μ := by rw [ht]; trivial
    rw [Module.End.mem_eigenspace_iff] at hv
    rw [hv, Matrix.toLin'_apply, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem conjL_scalar {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (ζ : ℂ) (hU : U = ζ • 1)
    (h2 : U * star U = 1) : conjL U (star U) = 1 := by
  apply LinearMap.ext; intro X
  rw [conjL_apply, Module.End.one_apply]
  calc U * X * star U = X * U * star U := by rw [hU, smul_one_mul, mul_smul_one]
    _ = X := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]

theorem comm_of_fix {n : ℕ} (U X : Matrix (Fin n) (Fin n) ℂ) (h1 : star U * U = 1)
    (h : conjL U (star U) X = X) : U * X = X * U := by
  rw [conjL_apply] at h
  calc U * X = U * X * (star U * U) := by rw [h1, Matrix.mul_one]
    _ = (U * X * star U) * U := by simp only [Matrix.mul_assoc]
    _ = X * U := by rw [h]

theorem rel_eq (r : FreeGroup (Fin 3)) (hr : r ∈ OMA.S_mo_364861.rels) :
    PresentedGroup.mk OMA.S_mo_364861.rels r = 1 := PresentedGroup.one_of_mem hr

theorem key {n : ℕ} (hn : 8 ≤ n)
    (ρ : OMA.S_mo_364861.PoincareGroup →* Matrix.specialUnitaryGroup (Fin n) ℂ)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ g, ∀ v ∈ W, Matrix.mulVec (ρ g : Matrix (Fin n) (Fin n) ℂ) v ∈ W) → W = ⊥ ∨ W = ⊤) :
    False := by
  have hn0 : 0 < n := by omega
  set a : OMA.S_mo_364861.PoincareGroup := PresentedGroup.of 0 with ha
  set b : OMA.S_mo_364861.PoincareGroup := PresentedGroup.of 1 with hb
  set c : OMA.S_mo_364861.PoincareGroup := PresentedGroup.of 2 with hc
  have r1 : a ^ 2 = b ^ 3 := by
    have := rel_eq (FreeGroup.of 0 ^ 2 * (FreeGroup.of 1 ^ 3)⁻¹) (by simp [OMA.S_mo_364861.rels])
    rw [map_mul, map_inv, map_pow, map_pow, mul_inv_eq_one] at this
    exact this
  have r2 : b ^ 3 = c ^ 5 := by
    have := rel_eq (FreeGroup.of 1 ^ 3 * (FreeGroup.of 2 ^ 5)⁻¹) (by simp [OMA.S_mo_364861.rels])
    rw [map_mul, map_inv, map_pow, map_pow, mul_inv_eq_one] at this
    exact this
  have r3 : c ^ 5 = a * b * c := by
    have := rel_eq (FreeGroup.of 2 ^ 5 * (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2)⁻¹)
      (by simp [OMA.S_mo_364861.rels])
    rw [map_mul, map_inv, map_pow, map_mul, map_mul, mul_inv_eq_one] at this
    exact this
  set A : Matrix (Fin n) (Fin n) ℂ := (ρ a : Matrix (Fin n) (Fin n) ℂ) with hA
  set B : Matrix (Fin n) (Fin n) ℂ := (ρ b : Matrix (Fin n) (Fin n) ℂ) with hB
  set C : Matrix (Fin n) (Fin n) ℂ := (ρ c : Matrix (Fin n) (Fin n) ℂ) with hC
  set Z : Matrix (Fin n) (Fin n) ℂ := (ρ (a ^ 2) : Matrix (Fin n) (Fin n) ℂ) with hZ
  have hZA : Z = A ^ 2 := by rw [hZ, map_pow, SubmonoidClass.coe_pow]
  have hZB : Z = B ^ 3 := by rw [hZ, r1, map_pow, SubmonoidClass.coe_pow]
  have hZC : Z = C ^ 5 := by rw [hZ, r1, r2, map_pow, SubmonoidClass.coe_pow]
  have hZABC : Z = A * B * C := by
    rw [hZ, r1, r2, r3, map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul]
  have hcomm : ∀ X : Matrix (Fin n) (Fin n) ℂ, A * X = X * A → B * X = X * B → C * X = X * C →
      ∃ c : ℂ, X = c • 1 := by
    intro X h0 h1 h2
    refine schur hn0 ρ hirr X (fun i => ?_)
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, Z = ζ • 1 := by
    refine hcomm Z ?_ ?_ ?_
    · rw [hZA]; exact (Commute.self_pow A 2).eq
    · rw [hZB]; exact (Commute.self_pow B 3).eq
    · rw [hZC]; exact (Commute.self_pow C 5).eq
  have hZu : conjL Z (star Z) = 1 :=
    conjL_scalar Z ζ hζ (unit_mul_star (ρ (a ^ 2)))
  set TA := conjL A (star A) with hTA
  set TB := conjL B (star B) with hTB
  set TC := conjL C (star C) with hTC
  have pA : TA ^ 2 = 1 := by rw [hTA, conjL_pow, ← star_pow, ← hZA, hZu]
  have pB : TB ^ 3 = 1 := by rw [hTB, conjL_pow, ← star_pow, ← hZB, hZu]
  have pC : TC ^ 5 = 1 := by rw [hTC, conjL_pow, ← star_pow, ← hZC, hZu]
  have pABC : TA * TB * TC = 1 := by
    rw [hTA, hTB, hTC, conjL_mul, conjL_mul, ← star_mul, ← star_mul, ← hZABC, hZu]
  have fA := fix_bound A 2 (by norm_num) pA
  have fB := fix_bound B 3 (by norm_num) pB
  have fC := fix_bound C 5 (by norm_num) pC
  rw [← hTA] at fA
  rw [← hTB] at fB
  rw [← hTC] at fC
  push_cast at fA fB fC
  have sc := scott TA TB TC (fun v => by
      have := congrArg (fun T : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ) => T v) pABC
      simpa [Module.End.mul_apply] using this) (1 : Matrix (Fin n) (Fin n) ℂ)
    (fun v h1 h2 h3 => by
      obtain ⟨c, hc⟩ := hcomm v (comm_of_fix A v (unit_star_mul (ρ a)) h1)
        (comm_of_fix B v (unit_star_mul (ρ b)) h2) (comm_of_fix C v (unit_star_mul (ρ c)) h3)
      exact ⟨c, hc.symm⟩)
    (fun φ h1 h2 h3 h0 => by
      set Y : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j i => φ (Matrix.single i j 1) with hY
      have hrep : ∀ X, φ X = (Y * X).trace := by
        intro X
        conv_lhs => rw [Matrix.matrix_eq_sum_single X]
        simp only [map_sum, Matrix.trace, Matrix.diag, Matrix.mul_apply, hY, Matrix.of_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        rw [show Matrix.single j i (X j i) = X j i • Matrix.single j i (1 : ℂ) by
          rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
      have hinvY : ∀ U : Matrix (Fin n) (Fin n) ℂ, star U * U = 1 → U * star U = 1 →
          (∀ X, φ (conjL U (star U) X) = φ X) → U * Y = Y * U := by
        intro U hu1 hu2 hU
        have e : star U * Y * U = Y := by
          rw [Matrix.ext_iff_trace_mul_left]
          intro X
          have := hU X
          rw [hrep, hrep, conjL_apply] at this
          have e1 : (X * (star U * Y * U)).trace = (Y * (U * X * star U)).trace := by
            rw [show X * (star U * Y * U) = (X * star U * Y) * U by simp only [Matrix.mul_assoc],
              Matrix.trace_mul_comm, Matrix.trace_mul_comm Y]
            simp only [Matrix.mul_assoc]
          rw [e1, this, Matrix.trace_mul_comm]
        calc U * Y = U * (star U * Y * U) := by rw [e]
          _ = (U * star U) * Y * U := by simp only [Matrix.mul_assoc]
          _ = Y * U := by rw [hu2, Matrix.one_mul]
      obtain ⟨d, hd⟩ := hcomm Y
        (hinvY A (unit_star_mul (ρ a)) (unit_mul_star (ρ a)) h1)
        (hinvY B (unit_star_mul (ρ b)) (unit_mul_star (ρ b)) h2)
        (hinvY C (unit_star_mul (ρ c)) (unit_mul_star (ρ c)) h3)
      have hd0 : d = 0 := by
        have := hrep 1
        rw [h0, hd, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_one] at this
        simp only [Fintype.card_fin, smul_eq_mul] at this
        have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
        rcases mul_eq_zero.mp this.symm with h | h
        · exact h
        · exact absurd h hnc
      apply LinearMap.ext; intro X
      rw [hrep, hd, hd0, zero_smul, Matrix.zero_mul, Matrix.trace_zero, LinearMap.zero_apply])
  have dim : finrank ℂ (Matrix (Fin n) (Fin n) ℂ) = n * n := by simp [Module.finrank_matrix]
  have kA := LinearMap.finrank_range_add_finrank_ker (TA - 1)
  have kB := LinearMap.finrank_range_add_finrank_ker (TB - 1)
  have kC := LinearMap.finrank_range_add_finrank_ker (TC - 1)
  rw [dim] at kA kB kC sc
  have fA' : n * n ≤ 2 * finrank ℂ (LinearMap.ker (TA - 1)) := by
    have : ((n * n : ℕ) : ℝ) ≤ ((2 * finrank ℂ (LinearMap.ker (TA - 1)) : ℕ) : ℝ) := by
      push_cast; nlinarith [fA]
    exact_mod_cast this
  have fB' : n * n ≤ 3 * finrank ℂ (LinearMap.ker (TB - 1)) := by
    have : ((n * n : ℕ) : ℝ) ≤ ((3 * finrank ℂ (LinearMap.ker (TB - 1)) : ℕ) : ℝ) := by
      push_cast; nlinarith [fB]
    exact_mod_cast this
  have fC' : n * n ≤ 5 * finrank ℂ (LinearMap.ker (TC - 1)) := by
    have : ((n * n : ℕ) : ℝ) ≤ ((5 * finrank ℂ (LinearMap.ker (TC - 1)) : ℕ) : ℝ) := by
      push_cast; nlinarith [fC]
    exact_mod_cast this
  have h64 : 64 ≤ n * n := Nat.mul_le_mul hn hn
  omega

end OMA.S364861Aux

theorem OMA.solution : type_of% @OMA.S_mo_364861.main := by
  intro n hn ρ
  by_contra hcon
  refine OMA.S364861Aux.key hn ρ (fun W hW => ?_)
  by_contra hW'
  rw [not_or] at hW'
  exact hcon ⟨W, hW'.1, hW'.2, hW⟩
