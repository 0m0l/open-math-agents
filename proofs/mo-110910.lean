import OMAStatements.S_mo_110910

open OMA.S_mo_110910

namespace OMA.P_mo_110910

noncomputable section

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

abbrev R := MonoidAlgebra ℤ_[3] PUnit
abbrev K := ℚ_[3]
abbrev F := ZMod 3
abbrev M := K × F

def coefficients : R ≃+* ℤ_[3] :=
  MonoidAlgebra.uniqueRingEquiv PUnit

def residue : R →+* F :=
  PadicInt.toZMod.comp coefficients.toRingHom

local instance : Module R K :=
  ((algebraMap ℤ_[3] K).comp coefficients.toRingHom).toModule

local instance : Module R F := residue.toModule

lemma residue_surjective : Function.Surjective residue := by
  intro x
  refine ⟨coefficients.symm (x.val : ℤ_[3]), ?_⟩
  change PadicInt.toZMod (coefficients (coefficients.symm (x.val : ℤ_[3]))) = x
  rw [coefficients.apply_symm_apply, map_natCast, ZMod.natCast_zmod_val]

lemma residue_simple : IsSimpleModule R F := by
  let : RingHomSurjective residue := ⟨residue_surjective⟩
  let f : F →ₛₗ[residue] F :=
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (f.isSimpleModule_iff_of_bijective Function.bijective_id).mpr inferInstance

lemma product_decomposable : Decomposable R M := by
  refine ⟨LinearMap.range (LinearMap.inl R K F), LinearMap.range (LinearMap.inr R K F),
    ?_, ?_, LinearMap.isCompl_range_inl_inr⟩
  · intro h
    have hzero := DFunLike.congr_fun (LinearMap.range_eq_bot.mp h) (1 : K)
    have hfst := congrArg Prod.fst hzero
    exact one_ne_zero hfst
  · intro h
    have hzero := DFunLike.congr_fun (LinearMap.range_eq_bot.mp h) (1 : F)
    have hsnd := congrArg Prod.snd hzero
    exact one_ne_zero hsnd

/-- Multiplication by a positive power of three has image the kernel of the second projection. -/
lemma powerSubmodule_eq_ker (k : ℕ) (hk : 0 < k) :
    pPowerSubmodule R M 3 k = LinearMap.ker (LinearMap.snd R K F) := by
  ext x
  rw [pPowerSubmodule, LinearMap.mem_range, LinearMap.mem_ker]
  change (∃ y : M, (3 ^ k : ℕ) • y = x) ↔ x.2 = 0
  constructor
  · rintro ⟨y, rfl⟩
    change (3 ^ k : ℕ) • y.2 = 0
    rw [nsmul_eq_mul, Nat.cast_pow, ZMod.natCast_self, zero_pow (Nat.ne_of_gt hk), zero_mul]
  · intro hx
    let d : K := (3 : K) ^ k
    have hd : d ≠ 0 := pow_ne_zero k (by norm_num)
    refine ⟨(d⁻¹ * x.1, 0), Prod.ext ?_ ?_⟩
    · change (3 ^ k : ℕ) • (d⁻¹ * x.1) = x.1
      rw [nsmul_eq_mul, Nat.cast_pow]
      change d * (d⁻¹ * x.1) = x.1
      rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
    · change (3 ^ k : ℕ) • (0 : F) = x.2
      rw [smul_zero, hx]

def reductionEquiv (k : ℕ) (hk : 0 < k) : Reduction R M 3 k ≃ₗ[R] F := by
  change (M ⧸ pPowerSubmodule R M 3 k) ≃ₗ[R] F
  rw [powerSubmodule_eq_ker k hk]
  exact (LinearMap.snd R K F).quotKerEquivOfSurjective (fun x => ⟨(0, x), rfl⟩)

lemma reduction_indecomposable (k : ℕ) (hk : 0 < k) :
    Indecomposable R (Reduction R M 3 k) := by
  let : IsSimpleModule R (Reduction R M 3 k) :=
    ((reductionEquiv k hk).isSimpleModule_iff).mpr residue_simple
  refine ⟨IsSimpleModule.nontrivial R (Reduction R M 3 k), ?_⟩
  rintro ⟨U, V, hU, hV, hUV⟩
  have hUt := (eq_bot_or_eq_top U).resolve_left hU
  exact hV (by simpa [hUt] using hUV.disjoint)

theorem both_equivalences_fail :
    (¬ (Decomposable R M ↔ ∃ k : ℕ, 0 < k ∧ Decomposable R (Reduction R M 3 k))) ∧
    (¬ (Indecomposable R M ↔ ∃ k : ℕ, 0 < k ∧ Indecomposable R (Reduction R M 3 k))) := by
  constructor
  · intro h
    obtain ⟨k, hk, hDecomp⟩ := h.mp product_decomposable
    exact (reduction_indecomposable k hk).2 hDecomp
  · intro h
    exact (h.mpr ⟨1, Nat.one_pos, reduction_indecomposable 1 Nat.one_pos⟩).2
      product_decomposable

theorem counterexample : ¬ (type_of% @OMA.S_mo_110910.main) := by
  intro h
  exact both_equivalences_fail.1 (h 3 PUnit M).1

end

end OMA.P_mo_110910

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_110910.main) :=
  OMA.P_mo_110910.counterexample
