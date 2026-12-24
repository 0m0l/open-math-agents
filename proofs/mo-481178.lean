import OMAStatements.S_mo_481178
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_481178.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Reflexivity of finite free modules vs torsion non-reflexivity of ZMod 2
    intro R _
    refine ⟨fun d ↦ (Module.evalEquiv R (Fin d → R)).bijective, ?_, ?_⟩
    · intro f
      ext x
      have h2 : (2 : ℤ) • x = 0 := by fin_cases x <;> decide
      have h0 : (2 : ℤ) * f x = 0 := by
        have h := show (2 : ℤ) • f x = 0 by rw [← map_zsmul, h2, map_zero]
        simpa [zsmul_eq_mul] using h
      exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
    · intro e hinj
      have hsub : Subsingleton (Module.Dual ℤ (Module.Dual ℤ (ZMod 2))) := by
        refine ⟨fun φ ψ ↦ ?_⟩
        ext f
        have hf : f = 0 := by
          ext x
          have h2 : (2 : ℤ) • x = 0 := by fin_cases x <;> decide
          have h0 : (2 : ℤ) * f x = 0 := by
            have h := show (2 : ℤ) • f x = 0 by rw [← map_zsmul, h2, map_zero]
            simpa [zsmul_eq_mul] using h
          exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
        rw [hf, map_zero, map_zero]
      have h01 : e 0 = e 1 := Subsingleton.elim _ _
      exact absurd (hinj h01) (by decide)
  · -- 2. Cartier index r divides every m with m • K ∈ Cart
    intro Cl _ Cart K r hr hr_mem hmin m
    constructor
    · intro hm
      have hrem : (m % (r : ℤ)) • K ∈ Cart := by
        have hdiv : m = (r : ℤ) * (m / (r : ℤ)) + m % (r : ℤ) := (Int.mul_ediv_add_emod m r).symm
        have hmul : ((r : ℤ) * (m / (r : ℤ))) • K ∈ Cart := by
          rw [mul_comm, mul_zsmul]
          exact Cart.zsmul_mem (by simpa [natCast_zsmul] using hr_mem) (m / (r : ℤ))
        have hsub : (m % (r : ℤ)) • K = m • K - ((r : ℤ) * (m / (r : ℤ))) • K := by
          have : m • K = ((r : ℤ) * (m / (r : ℤ))) • K + (m % (r : ℤ)) • K := by
            rw [← add_zsmul, ← hdiv]
          exact eq_sub_of_add_eq' this.symm
        rw [hsub]
        exact Cart.sub_mem hm hmul
      have hnn : 0 ≤ m % (r : ℤ) := Int.emod_nonneg m (by omega)
      have hlt : m % (r : ℤ) < (r : ℤ) := Int.emod_lt_of_pos m (by omega)
      by_cases h0 : m % (r : ℤ) = 0
      · exact Int.dvd_of_emod_eq_zero h0
      · set k : ℕ := (m % (r : ℤ)).toNat
        have hk_cast : (k : ℤ) = m % (r : ℤ) := Int.toNat_of_nonneg hnn
        have hk_ge1 : 1 ≤ k := by omega
        have hk_lt : k < r := by omega
        have hk_mem : k • K ∈ Cart := by
          rw [← natCast_zsmul, hk_cast]; exact hrem
        exact absurd hk_mem (hmin k hk_ge1 hk_lt)
    · rintro ⟨q, rfl⟩
      rw [mul_comm, mul_zsmul]
      exact Cart.zsmul_mem (by simpa [natCast_zsmul] using hr_mem) q
  · -- 3. Singularity discrepancy hierarchy and strict separations
    intro ι a
    refine ⟨fun h i ↦ le_of_lt (h i), fun h i ↦ by linarith [h i], fun h i ↦ le_of_lt (h i),
      le_rfl, lt_irrefl 0, by norm_num, by norm_num, le_rfl, lt_irrefl (-1)⟩
  · -- 4. Intersection sign invariance under positive Cartier multiple r >= 1
    intro r x hr
    have hrpos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
    refine ⟨⟨fun h ↦ by nlinarith, fun h ↦ mul_pos hrpos h⟩,
      ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left (ne_of_gt hrpos), fun h ↦ by rw [h, mul_zero]⟩,
      ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hrpos h⟩⟩
