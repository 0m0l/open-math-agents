import OMAStatements.S_mo_336319
import Mathlib

open OMA.S_mo_336319

universe u

theorem OMA.alg (A : Type u) [Ring A] [Algebra ℂ A] (Y T X : A)
    (hT : Y * T - T * Y = (2 : ℂ) • T) (hX : Y * X - X * Y = (2 : ℂ) • X)
    (hmem : X ∈ Algebra.adjoin ℂ {T}) : ∃ c : ℂ, X = c • T := by
  obtain ⟨D, hD⟩ : ∃ D : Module.End ℂ A, ∀ x, D x = Y * x - x * Y :=
    ⟨LinearMap.mulLeft ℂ Y - LinearMap.mulRight ℂ Y, fun x => rfl⟩
  have hpow : ∀ n : ℕ, D (T ^ n) = (2 * n : ℂ) • T ^ n := by
    intro n
    induction n with
    | zero => rw [hD]; simp
    | succ n ih =>
      rw [hD] at ih ⊢
      have e1 : Y * T ^ n = T ^ n * Y + (2 * n : ℂ) • T ^ n := by rw [← ih]; abel
      have e2 : Y * T = T * Y + (2 : ℂ) • T := by rw [← hT]; abel
      rw [pow_succ, ← mul_assoc, e1, add_mul, mul_assoc (T ^ n) Y T, e2, mul_add, smul_mul_assoc,
        mul_smul_comm, ← mul_assoc]
      push_cast
      module
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := hmem
  have hp' : X = Polynomial.aeval T p := hp.symm
  have hW : ∀ n : ℕ, n ≠ 1 → T ^ n ∈ ⨆ (μ : ℂ) (_ : μ ≠ 2), Module.End.eigenspace D μ := by
    intro n hn
    refine Submodule.mem_iSup_of_mem (2 * n : ℂ) (Submodule.mem_iSup_of_mem ?_ ?_)
    · intro h
      have : (n : ℂ) = 1 := by linear_combination h / 2
      exact hn (by exact_mod_cast this)
    · rw [Module.End.mem_eigenspace_iff]
      exact hpow n
  have hsum : X - p.coeff 1 • T ∈ ⨆ (μ : ℂ) (_ : μ ≠ 2), Module.End.eigenspace D μ := by
    rw [hp', Polynomial.aeval_eq_sum_range' (n := p.natDegree + 2) (by omega),
      ← Finset.add_sum_erase _ _ (Finset.mem_range.2 (by omega : 1 < p.natDegree + 2)), pow_one,
      add_sub_cancel_left]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (hW i (Finset.ne_of_mem_erase hi))
  have h2 : X - p.coeff 1 • T ∈ Module.End.eigenspace D 2 := by
    rw [Module.End.mem_eigenspace_iff, map_sub, map_smul, hD, hD, hX, hT, smul_sub, smul_comm]
  have hdisj := (Module.End.eigenspaces_iSupIndep D) 2
  have hz := Submodule.disjoint_def.1 hdisj _ h2 hsum
  exact ⟨p.coeff 1, sub_eq_zero.1 hz⟩

theorem OMA.e_ne : (e : L) ≠ 0 := by
  intro h
  have := congrArg (fun x : L => x.val 0 1) h
  simp [e] at this

theorem OMA.he : ⁅(LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℂ) : L), e⁆
    = (2 : ℂ) • e := by
  apply Subtype.ext
  rw [LieAlgebra.SpecialLinear.sl_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [e, Matrix.mul_apply, Matrix.single_apply] <;> norm_num

theorem OMA.cent (y : L) : ⁅e, y⁆ = 0 ↔ ∃ a : ℂ, y = a • e := by
  constructor
  · intro hy
    have hv := congrArg Subtype.val hy
    rw [LieAlgebra.SpecialLinear.sl_bracket] at hv
    have h00 := congrFun (congrFun hv 0) 0
    have h01 := congrFun (congrFun hv 0) 1
    have htr : Matrix.trace y.val = 0 := y.property
    rw [Matrix.trace_fin_two] at htr
    simp [e, Matrix.mul_apply, Matrix.single_apply] at h00 h01
    have h11 : y.val 1 1 = 0 := by linear_combination (htr + h01) / 2
    have h00' : y.val 0 0 = 0 := by linear_combination (htr - h01) / 2
    refine ⟨y.val 0 1, ?_⟩
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e, h00, h11, h00']
  · rintro ⟨a, rfl⟩
    rw [lie_smul, lie_self, smul_zero]

theorem OMA.part2 (V : Type u) [AddCommGroup V] [Module ℂ V] [LieRingModule (L × L) V]
    [LieModule ℂ (L × L) V] (hinj : Function.Injective (LieModule.toEnd ℂ (L × L) V)) :
    LieModule.toEnd ℂ (L × L) V (e, 0) ∉
      Algebra.adjoin ℂ {LieModule.toEnd ℂ (L × L) V (e, e)} := by
  intro hmem
  obtain ⟨h, hh⟩ : ∃ h : L, ⁅h, e⁆ = (2 : ℂ) • e := ⟨_, OMA.he⟩
  have c1 : ⁅((h, h) : L × L), ((e, e) : L × L)⁆ = (2 : ℂ) • ((e, e) : L × L) := by
    rw [LieAlgebra.Prod.bracket_apply]
    simp [hh]
  have c2 : ⁅((h, h) : L × L), ((e, 0) : L × L)⁆ = (2 : ℂ) • ((e, 0) : L × L) := by
    rw [LieAlgebra.Prod.bracket_apply]
    simp [hh]
  have hT : LieModule.toEnd ℂ (L × L) V (h, h) * LieModule.toEnd ℂ (L × L) V (e, e)
      - LieModule.toEnd ℂ (L × L) V (e, e) * LieModule.toEnd ℂ (L × L) V (h, h)
      = (2 : ℂ) • LieModule.toEnd ℂ (L × L) V (e, e) := by
    apply LinearMap.ext
    intro v
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LieModule.toEnd_apply_apply]
    rw [← lie_lie, c1, smul_lie]
  have hX : LieModule.toEnd ℂ (L × L) V (h, h) * LieModule.toEnd ℂ (L × L) V (e, 0)
      - LieModule.toEnd ℂ (L × L) V (e, 0) * LieModule.toEnd ℂ (L × L) V (h, h)
      = (2 : ℂ) • LieModule.toEnd ℂ (L × L) V (e, 0) := by
    apply LinearMap.ext
    intro v
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LieModule.toEnd_apply_apply]
    rw [← lie_lie, c2, smul_lie]
  obtain ⟨c, hc⟩ := OMA.alg (Module.End ℂ V) _ _ _ hT hX hmem
  have h3 : LieModule.toEnd ℂ (L × L) V (e, 0) = LieModule.toEnd ℂ (L × L) V (c • ((e, e) : L × L)) := by
    rw [map_smul, hc]
  have h4 := hinj h3
  rw [Prod.smul_mk, Prod.mk.injEq] at h4
  exact OMA.e_ne (by rw [h4.1, ← h4.2])

theorem OMA.solution : type_of% @OMA.S_mo_336319.main := by
  refine ⟨?_, fun V _ _ _ _ hinj => OMA.part2 V hinj⟩
  intro y
  rw [LieAlgebra.Prod.bracket_apply, Prod.mk_eq_zero, OMA.cent, OMA.cent]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨a, b, Prod.ext ha hb⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
