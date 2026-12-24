import OMAStatements.S_mo_35259

open OMA.S_mo_35259

theorem OMA.solution : type_of% @OMA.S_mo_35259.main := by
  intro n w
  let S := Set.range fun σ : Equiv.Perm (Fin n) => w ∘ σ
  have hs : S ⊆ permutohedron w := subset_convexHull ℝ S
  have hc : Convex ℝ (permutohedron w) := convex_convexHull ℝ S
  refine ⟨⟨w, hs ⟨Equiv.refl _, rfl⟩⟩, (Set.finite_range _).isCompact_convexHull ℝ,
    hc, ?_, ?_⟩
  · intro τ
    change convexHull ℝ S ⊆ {x | x ∘ τ ∈ permutohedron w}
    refine convexHull_min ?_ ?_
    · rintro _ ⟨σ, rfl⟩
      exact hs ⟨τ.trans σ, rfl⟩
    · intro x hx y hy a b ha hb hab
      exact hc hx hy ha hb hab
  · change convexHull ℝ S ⊆ {x | ∑ i, x i = ∑ i, w i}
    refine convexHull_min ?_ ?_
    · rintro _ ⟨σ, rfl⟩
      exact Equiv.sum_comp σ w
    · intro x hx y hy a b ha hb hab
      simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum] at hx hy ⊢
      rw [hx, hy, ← add_mul, hab, one_mul]
