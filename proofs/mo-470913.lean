import OMAStatements.S_mo_470913

open Set OMA.S_mo_470913

namespace CutProof

universe v
variable {X : Type*} {A B : Type v} {U : A → Set X} {V : B → Set X}
  {p q : A →₀ ℤ} {S : Set X}

lemma outside (h : Inside U p S) {a : A} {x : X} (hx : x ∈ U a)
    (hn : x ∉ S) : p a = 0 := by
  by_contra hp
  exact hn (h a hp hx)

lemma boundary [TopologicalSpace X] {D : (A →₀ ℤ) →+ (B →₀ ℤ)}
    (hD : Faces U V D) (hs : IsClosed S) (hp : Inside U p S) :
    Inside V (D p) S := by
  intro b hb x hx
  by_contra hn
  apply hb
  rw [← Finsupp.sum_single p, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro a ha
  have hz : D (Finsupp.single a 1) b = 0 := by
    by_contra h
    exact hn (closure_minimal (hp a (Finsupp.mem_support_iff.mp ha)) hs (hD a b h hx))
  rw [← Finsupp.smul_single_one, map_zsmul, Finsupp.smul_apply, hz, smul_zero]

end CutProof

open CutProof

theorem OMA.solution : type_of% @OMA.S_mo_470913.main := by
  classical
  intro X inst A B C U V D d f T t c z w hf ht hT had hD hd hc hz h0 hw
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro a ha
    by_contra hn
    exact ha (Finsupp.filter_apply_neg _ _ hn)
  · intro a ha x hx
    change t ≤ f x
    by_contra! hlt
    have hsub : U a ⊆ {y | f y ≤ t} := by
      intro y hy
      change f y ≤ t
      by_contra! hgt
      obtain ⟨u, hu, he⟩ := (had a).1.intermediate_value hx hy hf.continuousOn
        (show t ∈ Icc (f x) (f y) from ⟨hlt.le, hgt.le⟩)
      exact hlt.ne ((had a).2 ⟨u, hu, he⟩ x hx)
    apply ha
    rw [Finsupp.sub_apply, lowerCut, Finsupp.filter_apply, if_pos hsub, sub_self]
  · intro l hl
    have he : D (c - l) = w - (D l + z) := by
      rw [map_sub, hc]
      abel
    refine ⟨?_, by rw [map_add, hd, hz, add_zero], by abel, he⟩
    have hlo := boundary hD (isClosed_le hf (continuous_const (y := t))) hl.1
    have hhi := boundary hD (isClosed_le (continuous_const (y := t)) hf) hl.2
    intro b hb x hx
    change f x = t
    apply le_antisymm
    · by_contra! h
      have ez : z b = 0 := outside h0 hx (fun e => h.not_ge (le_trans (le_of_eq e) ht))
      exact hb (by rw [Finsupp.add_apply, outside hlo hx h.not_ge, ez, add_zero])
    · by_contra! h
      have ew : w b = 0 := outside hw hx (fun e => h.not_ge (le_trans hT (ge_of_eq e)))
      have eq := outside hhi hx h.not_ge
      rw [he, Finsupp.sub_apply, ew, zero_sub, neg_eq_zero] at eq
      exact hb eq
  · intro s l r hst hl hr
    refine ⟨?_, by rw [map_sub]; abel⟩
    intro a ha x hx
    constructor
    · by_contra! h
      have e₁ := outside hl.2 hx h.not_ge
      have e₂ := outside hr.2 hx (h.trans_le hst).not_ge
      rw [Finsupp.sub_apply, sub_eq_zero] at e₁ e₂
      exact ha (by rw [Finsupp.sub_apply, ← e₁, ← e₂, sub_self])
    · by_contra! h
      exact ha (by rw [Finsupp.sub_apply, outside hr.1 hx h.not_ge,
        outside hl.1 hx (hst.trans_lt h).not_ge, sub_self])
