import OMAStatements.S_mo_374930
import Mathlib

open OMA.S_mo_374930

namespace M374930

universe u

variable (k G : Type u) [Field k] [Group G]

noncomputable def reg : Representation k G (G →₀ k) where
  toFun g := Finsupp.lmapDomain k k (fun x => g * x)
  map_one' := by
    apply Finsupp.lhom_ext
    intro a b
    simp [Finsupp.mapDomain_single]
  map_mul' g h := by
    apply Finsupp.lhom_ext
    intro a b
    simp [Finsupp.mapDomain_single, mul_assoc]

noncomputable def aug : (G →₀ k) →ₗ[k] k := Finsupp.linearCombination k (fun _ : G => (1 : k))

theorem aug_reg (g : G) (v : G →₀ k) : aug k G (reg k G g v) = aug k G v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single a c => simp [reg, aug, Finsupp.mapDomain_single]

noncomputable def augI : (reg k G).IntertwiningMap (Representation.trivial k G k) :=
  ⟨aug k G, fun g => LinearMap.ext fun v => by
    simp only [LinearMap.comp_apply]
    rw [aug_reg]
    simp⟩

theorem reg_apply (g : G) (v : G →₀ k) (x : G) : reg k G g v (g * x) = v x := by
  show Finsupp.mapDomain (fun y => g * y) v (g * x) = v x
  exact Finsupp.mapDomain_apply (mul_right_injective g) v x

end M374930

open M374930

theorem OMA.solution : type_of% @OMA.S_mo_374930.main := by
  intro k G _ _ _ _ _ hbasis
  constructor
  · intro hex
    obtain ⟨K0, hK0c, hK0o, -⟩ := hbasis Set.univ Filter.univ_mem
    have hsurj : Function.Surjective (augI k G) := by
      intro c
      refine ⟨Finsupp.single 1 c, ?_⟩
      show aug k G (Finsupp.single 1 c) = c
      simp [aug]
    have hw : IsSmoothVector (Representation.trivial k G k) (1 : k) :=
      ⟨K0, hK0c, hK0o, fun g _ => by simp⟩
    obtain ⟨v, ⟨K, hKc, hKo, hfix⟩, hv⟩ := hex (G →₀ k) k (reg k G) _ (augI k G) hsurj 1 hw
    have hv0 : v ≠ 0 := by
      rintro rfl
      have : (augI k G) 0 = (1 : k) := hv
      simp at this
    obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hv0
    have hfin : (K : Set G).Finite := by
      apply ((v.support.finite_toSet).image (fun s => s * x⁻¹)).subset
      intro g hg
      refine ⟨g * x, ?_, by simp⟩
      have h1 := reg_apply k G g v x
      rw [hfix g hg] at h1
      simp only [Finset.mem_coe, Finsupp.mem_support_iff] at hx ⊢
      rw [h1]; exact hx
    apply discreteTopology_of_isOpen_singleton_one
    have hcl : IsClosed ((K : Set G) \ {1}) := (hfin.subset Set.diff_subset).isClosed
    have heq : ({1} : Set G) = (K : Set G) ∩ ((K : Set G) \ {1})ᶜ := by
      ext g
      simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_diff,
        SetLike.mem_coe]
      constructor
      · rintro rfl; exact ⟨K.one_mem, fun h => h.2 rfl⟩
      · rintro ⟨h1, h2⟩
        by_contra hne
        exact h2 ⟨h1, hne⟩
    rw [heq]
    exact hKo.inter hcl.isOpen_compl
  · intro hdisc V W _ _ _ _ ρ σ f hf w _
    obtain ⟨v, rfl⟩ := hf w
    refine ⟨v, ⟨⊥, ?_, isOpen_discrete _, ?_⟩, rfl⟩
    · rw [Subgroup.coe_bot]; exact isCompact_singleton
    · intro g hg
      rw [Subgroup.mem_bot] at hg
      subst hg
      simp
