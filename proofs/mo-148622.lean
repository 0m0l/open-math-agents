import OMAStatements.S_mo_148622

open OMA.S_mo_148622
open scoped TensorProduct DirectSum

namespace OMA.P_mo_148622

universe u
variable {R : Type u} [CommRing R]
variable {I M N : ℤ → ModuleCat.{u} R}

lemma twist_zero_of_cochain (D : Operations I M N) (w : WordIndex) {n : ℤ}
    (hw : w.degree = n) (k : ℕ)
    (h : twistingCochain (I := I) (w.middle.take k) = 0) :
    twistTerm D w hw k = 0 := by
  simp [twistTerm, h, TensorProduct.map_zero_left, TensorProduct.map_zero_right]

lemma twist_zero_of_index (D : Operations I M N) (p q : ℤ) (is : List ℤ)
    {n : ℤ} (hw : (⟨p, is, q⟩ : WordIndex).degree = n) (k : ℕ)
    (hk : k ∈ Finset.range (is.length + 1)) (hne : k ≠ 1) :
    twistTerm D ⟨p, is, q⟩ hw k = 0 := by
  apply twist_zero_of_cochain
  rcases k with _ | (_ | k)
  · cases is <;> rfl
  · exact (hne rfl).elim
  · rcases is with _ | ⟨i, _ | ⟨j, is⟩⟩
    · simp only [Finset.mem_range, List.length_nil] at hk
      omega
    · simp only [Finset.mem_range, List.length_cons, List.length_nil] at hk
      omega
    · rfl

lemma twist_one (D : Operations I M N) (p q i : ℤ) (is : List ℤ) {n : ℤ}
    (hw : (⟨p, i :: is, q⟩ : WordIndex).degree = n) :
    twistTerm D ⟨p, i :: is, q⟩ hw 1 = firstFace D p q (i :: is) hw := by
  have hsplit :
      (TensorProduct.map (twistingCochain (I := I) [i])
        (LinearMap.id : Tail I N q is →ₗ[R] Tail I N q is)).comp
        (deconcat q (i :: is) 1) = LinearMap.id := by
    apply TensorProduct.ext'
    intro x t
    simp only [deconcat, twistingCochain]
    change TensorProduct.map (TensorProduct.rid R (I i)).toLinearMap
        (LinearMap.id : Tail I N q is →ₗ[R] Tail I N q is)
        ((TensorProduct.assoc R (I i) R (Tail I N q is)).symm
          (TensorProduct.map (LinearMap.id : I i →ₗ[R] I i)
            (TensorProduct.lid R (Tail I N q is)).symm.toLinearMap (x ⊗ₜ[R] t))) =
        x ⊗ₜ[R] t
    simp [TensorProduct.map_tmul]
  have hd : (⟨p + i, is, q⟩ : WordIndex).degree = n - 1 := by
    simp only [WordIndex.degree, tailDegree] at hw ⊢
    omega
  let f := (includeWord I M N ⟨p + i, is, q⟩ hd).comp
    (TensorProduct.map (D.right p i) (LinearMap.id : Tail I N q is →ₗ[R] Tail I N q is))
  let g := (TensorProduct.assoc R (M p) (I i) (Tail I N q is)).symm.toLinearMap
  change p.negOnePow • (f.comp (g.comp (TensorProduct.map (LinearMap.id : M p →ₗ[R] M p)
      ((TensorProduct.map (twistingCochain (I := I) [i]) LinearMap.id).comp
        (deconcat q (i :: is) 1))))) = p.negOnePow • (f.comp g)
  rw [hsplit]
  change p.negOnePow • (f.comp (g.comp (TensorProduct.map
      (LinearMap.id : M p →ₗ[R] M p)
      (LinearMap.id : (I i ⊗[R] Tail I N q is) →ₗ[R] (I i ⊗[R] Tail I N q is))))) =
    p.negOnePow • (f.comp g)
  rw [TensorProduct.map_id, LinearMap.comp_id]

lemma firstFace_eq_sum (D : Operations I M N) (p q : ℤ) (is : List ℤ)
    {n : ℤ} (hw : (⟨p, is, q⟩ : WordIndex).degree = n) :
    firstFace D p q is hw =
      ∑ k ∈ Finset.range (is.length + 1), twistTerm D ⟨p, is, q⟩ hw k := by
  cases is with
  | nil =>
      rw [show ([] : List ℤ).length + 1 = 1 from rfl, Finset.sum_range_one]
      exact (twist_zero_of_index D p q [] hw 0 (by simp) (by decide)).symm
  | cons i is =>
      rw [Finset.sum_eq_single 1]
      · exact (twist_one D p q i is hw).symm
      · exact fun k hk hne => twist_zero_of_index D p q (i :: is) hw k hk hne
      · simp

lemma differential_comparison (D : Operations I M N) (n : ℤ) :
    barDifferential D n = twistedDifferential D n := by
  apply DirectSum.linearMap_ext
  rintro ⟨⟨p, is, q⟩, hw⟩
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, barDifferential, twistedDifferential, DirectSum.toModule_lof]
  rw [firstFace_eq_sum]

end OMA.P_mo_148622

theorem OMA.solution : type_of% @OMA.S_mo_148622.main := by
  intro R inst I M N D n
  exact OMA.P_mo_148622.differential_comparison D n
