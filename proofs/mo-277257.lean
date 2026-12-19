import OMAStatements.S_mo_277257

open OMA.S_mo_277257

theorem OMA.solution : type_of% @OMA.S_mo_277257.main := by
  classical
  intro k A ι σ _ _ _ _ x e hgen g
  have coord (c : σ → k) (j : σ) :
      (e.repr (g * ∑ s, c s • e s)) j =
        ∑ s, c s * (e.repr (g * e s)) j := by
    simp only [Finset.mul_sum, Algebra.mul_smul_comm, map_sum, map_smul,
      Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul]
  constructor
  · intro h i
    obtain ⟨w, hw⟩ := h (x i) 1
    rw [mul_one] at hw
    refine ⟨fun s => e.repr w s, fun j => ?_⟩
    rw [hw, ← coord, e.sum_repr]
  · intro h
    have hx (i : ι) : ∃ w : A, x i * g = g * w := by
      obtain ⟨c, hc⟩ := h i
      refine ⟨∑ s, c s • e s, e.repr.injective ?_⟩
      ext j
      exact (hc j).trans (coord c j).symm
    have hall (a : A) : ∃ w : A, a * g = g * w := by
      have ha : a ∈ Algebra.adjoin k (Set.range x) := by
        rw [hgen]
        trivial
      refine Algebra.adjoin_induction (p := fun b _ => ∃ w : A, b * g = g * w)
        ?_ ?_ ?_ ?_ ha
      · rintro b ⟨i, rfl⟩
        exact hx i
      · intro r
        exact ⟨algebraMap k A r, Algebra.commutes r g⟩
      · intro a b _ _ ha hb
        obtain ⟨u, hu⟩ := ha
        obtain ⟨v, hv⟩ := hb
        exact ⟨u + v, by rw [add_mul, hu, hv, mul_add]⟩
      · intro a b _ _ ha hb
        obtain ⟨u, hu⟩ := ha
        obtain ⟨v, hv⟩ := hb
        refine ⟨u * v, ?_⟩
        calc
          (a * b) * g = a * (b * g) := mul_assoc _ _ _
          _ = a * (g * v) := by rw [hv]
          _ = (a * g) * v := (mul_assoc _ _ _).symm
          _ = g * (u * v) := by rw [hu, mul_assoc]
    intro a z
    obtain ⟨w, hw⟩ := hall a
    exact ⟨w * z, by rw [← mul_assoc, hw, mul_assoc]⟩
