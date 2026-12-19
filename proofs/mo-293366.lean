import OMAStatements.S_mo_293366
import Mathlib

/-!
Pick m, n with e m ≠ 0 and e n ≠ 0. For a simple module M, a • (e m) = 0 holds exactly when
e b a e = 0 for every b: if a e m = 0 then e b a e = c e acts on m as c • e m = 0, so c = 0;
if a e m ≠ 0 it generates M, so e m = b a e m and e m = e e m = (e b a e) m = 0.
Hence the maps a ↦ a • e m and a ↦ a • e n from A have the same kernel; both are surjective,
so M ≃ A / ker ≃ N.
-/

theorem OMA.solution : type_of% @OMA.S_mo_293366.main := by
  intro k A M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e hee hc ⟨m, hm⟩ ⟨n, hn⟩
  have hM : ∀ a : A, a • (e • m) = 0 ↔ ∀ b : A, e * b * a * e = 0 := by
    intro a
    constructor
    · intro ha b
      obtain ⟨c, hcb⟩ := hc (b * a)
      have h1 : (e * (b * a) * e) • m = 0 := by
        rw [mul_smul, mul_smul, mul_smul, ha, smul_zero, smul_zero]
      rw [hcb, mul_smul, algebraMap_smul] at h1
      have hc0 : c = 0 := by
        by_contra hc0
        exact hm ((smul_eq_zero.1 h1).resolve_left hc0)
      rw [mul_assoc e b a, hcb, hc0, map_zero, zero_mul]
    · intro hb
      by_contra ha
      have hmem : e • m ∈ Submodule.span A {a • (e • m)} := by
        rw [IsSimpleModule.span_singleton_eq_top A ha]
        exact Submodule.mem_top
      obtain ⟨b, hb'⟩ := Submodule.mem_span_singleton.1 hmem
      apply hm
      calc e • m = (e * e) • m := by rw [hee]
        _ = e • (b • (a • (e • m))) := by rw [hb', mul_smul]
        _ = (e * b * a * e) • m := by rw [mul_smul, mul_smul, mul_smul]
        _ = 0 := by rw [hb b, zero_smul]
  have hN : ∀ a : A, a • (e • n) = 0 ↔ ∀ b : A, e * b * a * e = 0 := by
    intro a
    constructor
    · intro ha b
      obtain ⟨c, hcb⟩ := hc (b * a)
      have h1 : (e * (b * a) * e) • n = 0 := by
        rw [mul_smul, mul_smul, mul_smul, ha, smul_zero, smul_zero]
      rw [hcb, mul_smul, algebraMap_smul] at h1
      have hc0 : c = 0 := by
        by_contra hc0
        exact hn ((smul_eq_zero.1 h1).resolve_left hc0)
      rw [mul_assoc e b a, hcb, hc0, map_zero, zero_mul]
    · intro hb
      by_contra ha
      have hmem : e • n ∈ Submodule.span A {a • (e • n)} := by
        rw [IsSimpleModule.span_singleton_eq_top A ha]
        exact Submodule.mem_top
      obtain ⟨b, hb'⟩ := Submodule.mem_span_singleton.1 hmem
      apply hn
      calc e • n = (e * e) • n := by rw [hee]
        _ = e • (b • (a • (e • n))) := by rw [hb', mul_smul]
        _ = (e * b * a * e) • n := by rw [mul_smul, mul_smul, mul_smul]
        _ = 0 := by rw [hb b, zero_smul]
  have hker : LinearMap.ker (LinearMap.toSpanSingleton A M (e • m)) =
      LinearMap.ker (LinearMap.toSpanSingleton A N (e • n)) := by
    ext a
    rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply,
      LinearMap.toSpanSingleton_apply, hM, hN]
  exact ⟨((LinearMap.quotKerEquivOfSurjective _
      (IsSimpleModule.toSpanSingleton_surjective A hm)).symm.trans
    (Submodule.quotEquivOfEq _ _ hker)).trans
      (LinearMap.quotKerEquivOfSurjective _ (IsSimpleModule.toSpanSingleton_surjective A hn))⟩
