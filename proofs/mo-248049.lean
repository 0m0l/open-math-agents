import OMAStatements.S_mo_248049

namespace OMA.S_mo_248049

lemma feas_pt (x y w : Bool) :
    (binary w ≤ binary x ∧ binary w ≤ binary y ∧ binary x + binary y - 1 ≤ binary w) ↔
      w = (x && y) := by
  cases x <;> cases y <;> cases w <;> norm_num [binary]

lemma feas_iff {m : ℕ} (z : Fin m → Bool) (w : Fin m → Fin m → Bool) :
    feasible z w ↔ ∀ i j, w i j = (z i && z j) := by
  unfold feasible
  simp only [feas_pt]

lemma lin_eq {m : ℕ} (a : Fin m → Fin m → ℝ) (z : Fin m → Bool) :
    linear a (fun i j => z i && z j) = quadratic a z := by
  unfold linear quadratic
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  cases h1 : z i <;> cases h2 : z j <;> simp [binary, h1, h2]

lemma lin_feas {m : ℕ} (a : Fin m → Fin m → ℝ) (z : Fin m → Bool) (w : Fin m → Fin m → Bool)
    (h : feasible z w) : linear a w = quadratic a z := by
  rw [feas_iff] at h
  have : w = fun i j => z i && z j := funext fun i => funext fun j => h i j
  subst this
  exact lin_eq a z

end OMA.S_mo_248049

open OMA.S_mo_248049 in
theorem OMA.solution : type_of% @OMA.S_mo_248049.main := by
  intro m a b _ _ h₀
  refine ⟨feas_iff, ?_⟩
  obtain ⟨zOpt, hzm, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun z : Fin m → Bool => 0 < quadratic a z ∧ 0 < quadratic b z))
    (fun z => quadratic a z / quadratic b z)
    (by obtain ⟨z, hz⟩ := h₀; exact ⟨z, by simpa using hz⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hzm hmax
  refine ⟨zOpt, hzm, ?_⟩
  dsimp only
  intro t
  have key : ∀ z w, feasible z w → 0 < linear a w → 0 < linear b w →
      linear a w ≤ quadratic a zOpt / quadratic b zOpt * linear b w := by
    intro z w hf ha hb
    rw [lin_feas a z w hf] at ha ⊢
    rw [lin_feas b z w hf] at hb ⊢
    have := hmax z ⟨ha, hb⟩
    rwa [div_le_iff₀ hb] at this
  have fz : feasible zOpt (fun i j => zOpt i && zOpt j) := (feas_iff _ _).2 fun _ _ => rfl
  have ea := lin_eq a zOpt
  have eb := lin_eq b zOpt
  have hdiv : quadratic a zOpt / quadratic b zOpt * quadratic b zOpt = quadratic a zOpt :=
    div_mul_cancel₀ _ hzm.2.ne'
  constructor
  · constructor
    · intro ht
      refine ⟨zOpt, _, fz, ea ▸ hzm.1, eb ▸ hzm.2, ?_⟩
      rw [ea, eb]
      nlinarith [hzm.2]
    · rintro ⟨z, w, hf, ha, hb, hpos⟩
      have := key z w hf ha hb
      by_contra hc
      rw [not_lt] at hc
      nlinarith
  · constructor
    · intro ht
      refine ⟨⟨zOpt, _, fz, ea ▸ hzm.1, eb ▸ hzm.2, ?_⟩, ?_⟩
      · rw [ea, eb, ht]; linarith
      · intro z w hf ha hb
        have := key z w hf ha hb
        rw [ht]; linarith
    · rintro ⟨⟨z, w, hf, ha, hb, h0⟩, hall⟩
      have h1 := key z w hf ha hb
      have h2 := hall zOpt _ fz (ea ▸ hzm.1) (eb ▸ hzm.2)
      rw [ea, eb] at h2
      apply le_antisymm
      · nlinarith
      · nlinarith [hzm.2]
