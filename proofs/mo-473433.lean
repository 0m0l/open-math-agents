import OMAStatements.S_mo_473433

open OMA.S_mo_473433

namespace OMA.P_mo_473433

universe u

/-- Over ℤ/4ℤ, a vector in a free module killed by 2 is twice a vector. -/
lemma free_double {I : Type u} (x : I →₀ ZMod 4) (hx : (2 : ZMod 4) • x = 0) :
    ∃ y : I →₀ ZMod 4, (2 : ZMod 4) • y = x := by
  let half : ZMod 4 → ZMod 4 := fun a => if a = 2 then 1 else 0
  have half_spec : ∀ a : ZMod 4, 2 * a = 0 → 2 * half a = a := by decide
  refine ⟨Finsupp.mapRange half (by decide) x, Finsupp.ext fun i => ?_⟩
  have hi : (2 : ZMod 4) * x i = 0 := by
    simpa only [Finsupp.smul_apply, Finsupp.zero_apply, smul_eq_mul]
      using DFunLike.congr_fun hx i
  simpa only [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
    using half_spec (x i) hi

/-- A finite free resolution preserves the equality of the kernel and image of doubling. -/
lemma resolution_double (n : ℕ) (M : ModuleCat.{u} (ZMod 4)) (h : HasFreeResolution n M)
    (x : M) (hx : (2 : ZMod 4) • x = 0) : ∃ y : M, (2 : ZMod 4) • y = x := by
  induction n generalizing M with
  | zero =>
    obtain ⟨I, ⟨e⟩⟩ := h
    have hpre : (2 : ZMod 4) • e.symm x = 0 := by rw [← map_smul, hx, map_zero]
    obtain ⟨y, hy⟩ := free_double (e.symm x) hpre
    exact ⟨e y, by rw [← map_smul, hy, e.apply_symm_apply]⟩
  | succ n ih =>
    obtain ⟨I, d, hd, hk⟩ := h
    obtain ⟨v, hv⟩ := hd x
    let z : d.ker := ⟨(2 : ZMod 4) • v, by
      change d ((2 : ZMod 4) • v) = 0
      rw [map_smul, hv, hx]⟩
    have htwo : (2 : ZMod 4) * 2 = 0 := by decide
    have hz : (2 : ZMod 4) • z = 0 := by
      apply Subtype.ext
      change (2 : ZMod 4) • ((2 : ZMod 4) • v) = 0
      rw [smul_smul, htwo, zero_smul]
    obtain ⟨w, hw⟩ := ih (ModuleCat.of (ZMod 4) d.ker) hk z hz
    have hw' : (2 : ZMod 4) • (w : I →₀ ZMod 4) = (2 : ZMod 4) • v :=
      congrArg Subtype.val hw
    obtain ⟨y, hy⟩ := free_double (v - (w : I →₀ ZMod 4)) (by rw [smul_sub, hw', sub_self])
    have hwd : d w = 0 := w.property
    refine ⟨d y, ?_⟩
    rw [← map_smul, hy, map_sub, hv, hwd, sub_zero]

/-- Reduction modulo 2 makes ℤ/2ℤ a finite ℤ/4ℤ-module. -/
lemma no_finite_resolution
    (h : ∀ M : ModuleCat.{u} (ZMod 4), Finite M → ∃ n : ℕ, HasFreeResolution n M) :
    False := by
  let r : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
  letI : Module (ZMod 4) (ZMod 2) := r.toModule
  let M := ModuleCat.of (ZMod 4) (ULift.{u} (ZMod 2))
  have hr : r 2 = 0 := by decide
  obtain ⟨n, hn⟩ := h M (by change Finite (ULift.{u} (ZMod 2)); infer_instance)
  let x : M := ULift.up 1
  have hx : (2 : ZMod 4) • x = 0 := by
    apply ULift.ext
    change r 2 * (1 : ZMod 2) = 0
    rw [hr, zero_mul]
  obtain ⟨y, hy⟩ := resolution_double n M hn x hx
  have he : r 2 * (ULift.down y) = (1 : ZMod 2) := congrArg ULift.down hy
  rw [hr, zero_mul] at he
  exact zero_ne_one he

end OMA.P_mo_473433

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_473433.main) :=
  OMA.P_mo_473433.no_finite_resolution
