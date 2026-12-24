import OMAStatements.S_oeis_a208296

open OMA.S_oeis_a208296

namespace OMA.P_oeis_a208296

lemma units_three (a : (ZMod 3)ˣ) : a = 1 ∨ a = -1 := by
  have h : ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ x = -1 := by decide
  rcases h (a : ZMod 3) (Units.ne_zero a) with h1 | h2
  · exact Or.inl (Units.ext h1)
  · exact Or.inr (Units.ext h2)

end OMA.P_oeis_a208296

open OMA.P_oeis_a208296

theorem OMA.solution : type_of% @OMA.S_oeis_a208296.main := by
  intro p hp _
  by_cases h3 : p = 3
  · subst p
    haveI : IsCyclic (ZMod (3 * 3))ˣ :=
      ZMod.isCyclic_units_of_prime_pow 3 (by decide) (by decide) 2
    exact isCyclic_of_surjective (QuotientGroup.mk' (signs (3 * 3)))
      (QuotientGroup.mk'_surjective _)
  have hc : Nat.Coprime 3 p := Nat.prime_three.coprime_iff_not_dvd.mpr
    (fun hd => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm)
  let e : (ZMod (3 * p))ˣ ≃* (ZMod 3)ˣ × (ZMod p)ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder hc).toMulEquiv).trans MulEquiv.prodUnits
  have hn : e (-1) = (-1, -1) := by
    apply Prod.ext
    · apply Units.ext
      change ((ZMod.chineseRemainder hc) (-1)).1 = -1
      rw [map_neg, map_one]
      rfl
    · apply Units.ext
      change ((ZMod.chineseRemainder hc) (-1)).2 = -1
      rw [map_neg, map_one]
      rfl
  let f : (ZMod p)ˣ →* ModdUnits (3 * p) :=
    (QuotientGroup.mk' (signs (3 * p))).comp
      (e.symm.toMonoidHom.comp (MonoidHom.inr _ _))
  haveI : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
  apply isCyclic_of_surjective f
  intro y
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (signs (3 * p)) y
  rcases units_three (e u).1 with h | h
  · refine ⟨(e u).2, ?_⟩
    change QuotientGroup.mk' _ (e.symm (1, (e u).2)) = QuotientGroup.mk' _ u
    congr 1
    apply e.injective
    rw [MulEquiv.apply_symm_apply]
    exact Prod.ext h.symm rfl
  · refine ⟨-(e u).2, ?_⟩
    change QuotientGroup.mk' (signs _) (e.symm (1, -(e u).2)) =
      QuotientGroup.mk' (signs _) u
    apply (QuotientGroup.mk'_eq_mk' _).2
    refine ⟨-1, Subgroup.mem_zpowers _, ?_⟩
    apply e.injective
    rw [map_mul, MulEquiv.apply_symm_apply, hn]
    exact Prod.ext (by simp [h]) (by simp)
