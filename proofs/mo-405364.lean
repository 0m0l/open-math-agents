import OMAStatements.S_mo_405364
import Mathlib

namespace OMA.S_mo_405364.Proof

open OMA.S_mo_405364

lemma cyc_apply {i j : Interval} {g : HomZero i j} (hg : g ∈ Cycles i j) (l : Interval)
    (x : Kernel i l) : ((g.2 l x : Kernel j l) : Stalk) = g.1 • (x : Stalk) := by
  have h := congrFun (LinearMap.mem_ker.1 hg) l
  have h2 := LinearMap.congr_fun h x
  simp only [differential, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
    LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.smul_apply,
    LinearMap.zero_apply] at h2
  exact sub_eq_zero.1 (by simpa using h2)

lemma cyc_ne {j k : Interval} (hjk : j ≠ k) {g : HomZero j k} (hg : g ∈ Cycles j k) :
    g.1 = 0 := by
  have hmem : (Pi.single 0 1 : Stalk) ∈ Kernel j k := by
    simp [Kernel, augmentation, hjk]
  have h := cyc_apply hg k ⟨_, hmem⟩
  have hk : ((g.2 k ⟨_, hmem⟩ : Kernel k k) : Stalk) ∈ (augmentation k k).ker :=
    (g.2 k ⟨_, hmem⟩).2
  rw [h, LinearMap.mem_ker] at hk
  simpa [augmentation] using hk

end OMA.S_mo_405364.Proof

open OMA.S_mo_405364 OMA.S_mo_405364.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_405364.main := by
  refine ⟨fun i j => (Submodule.exists_isCompl (Boundaries i j)).choose,
    fun i j => (Submodule.exists_isCompl (Boundaries i j)).choose_spec, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [LinearMap.mem_ker]
    ext k x t
    simp [differential, identity]
  · intro i j k g f hg hf
    rw [LinearMap.mem_ker]
    ext l x t
    have e := cyc_apply hg l (f.2 l x)
    have e2 := cyc_apply hf l x
    simp only [differential, compZero, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
      LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      Pi.zero_apply]
    rw [e, e2, smul_smul, sub_self]; rfl
  · intro i j k g f hg hf
    by_cases hjk : j = k
    · subst hjk
      exact Submodule.smul_mem _ _ hf
    · have : g.1 = 0 := cyc_ne hjk hg
      simp only [compLeft, this, zero_smul]
      exact Submodule.zero_mem _
  · intro i j k g f hg hf
    by_cases hij : i = j
    · subst hij
      have hfeq : compRight (k := k) g f = f.1 • g := by
        funext l
        ext x t
        have e := cyc_apply hf l x
        simp only [compRight, LinearMap.comp_apply, LinearMap.smul_apply]
        have : f.2 l x = f.1 • x := Subtype.ext (by rw [e]; rfl)
        rw [this, map_smul]; rfl
      rw [hfeq]
      exact Submodule.smul_mem _ _ hg
    · have h0 : f.1 = 0 := cyc_ne hij hf
      have hfeq : compRight (k := k) g f = 0 := by
        funext l
        ext x t
        have e := cyc_apply hf l x
        rw [h0, zero_smul] at e
        have : f.2 l x = 0 := Subtype.ext e
        simp [compRight, this]
      rw [hfeq]
      exact Submodule.zero_mem _
