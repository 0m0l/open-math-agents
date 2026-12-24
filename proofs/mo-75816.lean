import OMAStatements.S_mo_75816

open OMA.S_mo_75816

namespace OMA.P_mo_75816

abbrev P := Equiv.Perm (Fin 3)

abbrev φ0 : (⊤ : Subgroup P) →* MulAut (⊤ : Subgroup P) := MulAut.conj

abbrev N := Subgroup.normalClosure (relators (⊤ : Subgroup P) (⊤ : Subgroup P) φ0)

abbrev q : Monoid.Coprod P P →* (Monoid.Coprod P P ⧸ N) := QuotientGroup.mk' N

lemma key (a b : P) :
    (q (Monoid.Coprod.inr b))⁻¹ * q (Monoid.Coprod.inl a) * q (Monoid.Coprod.inr b) =
      q (Monoid.Coprod.inl (b * a * b⁻¹)) := by
  have hr : (Monoid.Coprod.inr b)⁻¹ * Monoid.Coprod.inl a * Monoid.Coprod.inr b *
      (Monoid.Coprod.inl (b * a * b⁻¹))⁻¹ ∈ N := by
    apply Subgroup.subset_normalClosure
    exact ⟨⟨a, trivial⟩, ⟨b, trivial⟩, rfl⟩
  generalize b * a * b⁻¹ = c at hr
  have h1 : q ((Monoid.Coprod.inr b)⁻¹ * Monoid.Coprod.inl a * Monoid.Coprod.inr b *
      (Monoid.Coprod.inl c)⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr hr
  simp only [map_mul, map_inv] at h1
  exact mul_inv_eq_one.mp h1

lemma key2 (g h1 h2 : P) :
    q (Monoid.Coprod.inl ((h1 * h2) * g * (h1 * h2)⁻¹)) =
      q (Monoid.Coprod.inl ((h2 * h1) * g * (h2 * h1)⁻¹)) := by
  rw [← key, show h2 * h1 * g * (h2 * h1)⁻¹ = h2 * (h1 * g * h1⁻¹) * h2⁻¹ by group, ← key, ← key]
  simp only [map_mul, mul_inv_rev, mul_assoc]

end OMA.P_mo_75816

open OMA.P_mo_75816 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_75816.main) := by
  intro hmain
  have hinj := hmain P P φ0
  have e := key2 (Equiv.swap 0 1) (Equiv.swap 0 1) (Equiv.swap 1 2)
  have := hinj e
  revert this
  decide
