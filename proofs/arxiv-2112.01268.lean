import OMAStatements.S_arxiv_2112_01268
import Mathlib

private lemma orbitSum_fixed {H V : Type} [Group H] [Fintype H] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V) (x : V) : (∑ g : H, ρ g x) ∈ ρ.invariants := by
  intro a
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft a) (fun g => ρ a (ρ g x)) (fun g => ρ g x) ?_
  intro g
  simp [map_mul]

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_01268.main := by
  classical
  intro H V _ _ _ _ _ ρ ω ha hn hi
  let U := ρ.invariants
  let W := ω.orthogonal U
  have hc : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let p := fun x : V => (Fintype.card H : ℂ)⁻¹ • ∑ g : H, ρ g x
  have pu (x : V) : p x ∈ U := U.smul_mem _ (orbitSum_fixed ρ x)
  have pair (x : V) (u : V) (hu : u ∈ U) (g : H) : ω u (ρ g x) = ω u x := by
    have h : ρ g u = u := hu g
    simpa only [h] using hi g u x
  have pp (x u : V) (hu : u ∈ U) : ω u (p x) = ω u x := by
    simp [p, map_sum, pair x u hu, hc, nsmul_eq_mul]
  have dis : Disjoint U W := by
    apply Submodule.disjoint_def.mpr
    intro x hx hw
    apply hn.1
    intro y
    rw [← pp y x hx]
    exact ha.isRefl _ _ (hw (p y) (pu y))
  have rem (x : V) : x - p x ∈ W := by
    intro u hu
    simp [map_sub, pp x u hu]
  have comp : IsCompl U W := by
    refine ⟨dis, codisjoint_iff.mpr ?_⟩
    apply top_unique
    intro x _
    exact Submodule.mem_sup.mpr ⟨p x, pu x, x - p x, rem x, by abel⟩
  have hu := (LinearMap.BilinForm.restrict_nondegenerate_iff_isCompl_orthogonal ha.isRefl).2 comp
  refine ⟨hu, ?_, comp, ?_, ?_⟩
  · apply (LinearMap.BilinForm.restrict_nondegenerate_iff_isCompl_orthogonal ha.isRefl).2
    rw [LinearMap.BilinForm.orthogonal_orthogonal hn ha.isRefl]
    exact comp.symm
  · intro g x hx u h
    by_contra h_c; push_neg at h_c
    simp_all [U, W, p]
  · intro T ht hs
    have lew : T ≤ W := by
      intro x hx
      have hp : p x ∈ T := T.smul_mem _ (T.sum_mem fun g _ => hs g x hx)
      have hz := Submodule.disjoint_def.mp ht.disjoint (p x) (pu x) hp
      intro u h
      change ω u x = 0
      rw [← pp x u h, hz, map_zero]
    apply le_antisymm lew
    intro x hx
    obtain ⟨u, au, t, at', he⟩ := Submodule.mem_sup.mp (show x ∈ U ⊔ T by rw [ht.sup_eq_top]; trivial)
    have uw : u ∈ W := by simpa [← he] using W.sub_mem hx (lew at')
    have := Submodule.disjoint_def.mp dis u au uw
    simpa [this] using he ▸ (show u + t ∈ T by simpa [this] using at')
