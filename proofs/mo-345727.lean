import OMAStatements.S_mo_345727

-- Credit: @mjkang-estrella

namespace OMA.P_mo_345727

open OMA.S_mo_345727
open AddMonoidAlgebra

variable {k : Type} [CommRing k]

/-- elements supported in `C`. -/
noncomputable def P (k : Type) [CommRing k] (C : Set (ℤ × ℤ)) : Submodule k (L k) :=
  (Finsupp.supported k k C).comap (AddMonoidAlgebra.coeffLinearEquiv k (S := k) (M := ℤ × ℤ)).toLinearMap

lemma mem_P {C : Set (ℤ × ℤ)} (f : L k) : f ∈ P k C ↔ (↑f.coeff.support : Set (ℤ × ℤ)) ⊆ C := by
  simp [P, Finsupp.mem_supported]

lemma P_inter (A B : Set (ℤ × ℤ)) : P k (A ∩ B) = P k A ⊓ P k B := by
  simp [P, Finsupp.supported_inter, Submodule.comap_inf]

lemma P_union (A B : Set (ℤ × ℤ)) : P k (A ∪ B) = P k A ⊔ P k B := by
  simp only [P, Finsupp.supported_union]
  rw [Submodule.comap_equiv_eq_map_symm, Submodule.comap_equiv_eq_map_symm,
    Submodule.comap_equiv_eq_map_symm, Submodule.map_sup]

lemma single_mem_P {C : Set (ℤ × ℤ)} {g : ℤ × ℤ} (h : g ∈ C) (r : k) : single g r ∈ P k C := by
  rw [mem_P, coeff_single]
  intro x hx
  have := Finsupp.support_single_subset hx
  simp at this; subst this; exact h

lemma adjoin_eq (gs : Set (ℤ × ℤ)) :
    Subalgebra.toSubmodule (Algebra.adjoin k ((fun g => single g (1 : k)) '' gs)) =
      P k (AddSubmonoid.closure gs) := by
  classical
  apply le_antisymm
  · intro f hf
    simp only [Subalgebra.mem_toSubmodule] at hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      exact single_mem_P (AddSubmonoid.subset_closure hg) 1
    | algebraMap r =>
      rw [AddMonoidAlgebra.coe_algebraMap]
      exact single_mem_P (AddSubmonoid.zero_mem _) _
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [mem_P] at hx hy ⊢
      refine (Finset.coe_subset.mpr (support_coeff_mul_subset x y)).trans ?_
      intro z hz
      simp only [Finset.coe_add, Set.mem_add] at hz
      obtain ⟨a, ha, b, hb, rfl⟩ := hz
      exact add_mem (hx ha) (hy hb)
  · intro f hf
    rw [mem_P] at hf
    have hspan := mem_span_support_coeff f
    have : Submodule.span k (of' k (ℤ × ℤ) '' f.coeff.support) ≤
        Subalgebra.toSubmodule (Algebra.adjoin k ((fun g => single g (1 : k)) '' gs)) := by
      rw [Submodule.span_le]
      rintro _ ⟨g, hg, rfl⟩
      have hg' : g ∈ AddSubmonoid.closure gs := hf hg
      simp only [of'_apply, SetLike.mem_coe, Subalgebra.mem_toSubmodule]
      clear hg
      induction hg' using AddSubmonoid.closure_induction with
      | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
      | zero => exact one_mem _
      | add a b _ _ ha hb =>
        have := mul_mem ha hb
        rwa [single_mul_single, one_mul] at this
    exact this hspan

lemma map_shift (C : Set (ℤ × ℤ)) (g : ℤ × ℤ) :
    (P k C).map (LinearMap.mulLeft k (single g (1 : k))) = P k {p | p - g ∈ C} := by
  classical
  apply le_antisymm
  · rintro _ ⟨f, hf, rfl⟩
    rw [SetLike.mem_coe, mem_P] at hf
    rw [mem_P]
    simp only [LinearMap.mulLeft_apply]
    intro z hz
    have := support_coeff_single_mul_subset f 1 g hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp this
    have := hf ha
    simp only [Set.mem_ofPred_eq] at this ⊢
    simpa using this
  · intro f hf
    refine ⟨single (-g) 1 * f, ?_, ?_⟩
    · rw [mem_P] at hf
      rw [SetLike.mem_coe, mem_P]
      intro z hz
      have := support_coeff_single_mul_subset f 1 (-g) hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp this
      have := hf ha
      simp only [Set.mem_ofPred_eq] at this
      convert this using 1; abel
    · show single g 1 * (single (-g) 1 * f) = f
      rw [← mul_assoc, single_mul_single, add_neg_cancel, one_mul, ← AddMonoidAlgebra.one_def, one_mul]

/-- membership in a finitely generated cone, `⊆` direction by induction. -/
lemma closure_le_of {gs : Set (ℤ × ℤ)} {Q : ℤ × ℤ → Prop} (h0 : Q 0)
    (hadd : ∀ a b, Q a → Q b → Q (a + b)) (hg : ∀ g ∈ gs, Q g) :
    ∀ p ∈ AddSubmonoid.closure gs, Q p := by
  intro p hp
  induction hp using AddSubmonoid.closure_induction with
  | mem x hx => exact hg x hx
  | zero => exact h0
  | add a b _ _ ha hb => exact hadd a b ha hb

lemma nsmul_mem_cl {gs : Set (ℤ × ℤ)} {g : ℤ × ℤ} (hg : g ∈ gs) (n : ℕ) :
    n • g ∈ AddSubmonoid.closure gs :=
  nsmul_mem (AddSubmonoid.subset_closure hg) n

lemma C1 : (AddSubmonoid.closure {((1 : ℤ), (0 : ℤ)), (0, 1)} : Set (ℤ × ℤ)) =
    {p | 0 ≤ p.1 ∧ 0 ≤ p.2} := by
  ext ⟨a, b⟩
  constructor
  · intro h
    exact closure_le_of (Q := fun p => 0 ≤ p.1 ∧ 0 ≤ p.2) (by simp)
      (fun x y hx hy => by simp only [Prod.fst_add, Prod.snd_add]; omega)
      (by simp) _ h
  · rintro ⟨ha, hb⟩
    have : ((a, b) : ℤ × ℤ) = a.toNat • ((1 : ℤ), (0 : ℤ)) + b.toNat • ((0 : ℤ), (1 : ℤ)) := by
      ext <;> simp <;> omega
    rw [SetLike.mem_coe, this]
    exact add_mem (nsmul_mem_cl (by simp) _) (nsmul_mem_cl (by simp) _)

lemma C2 : (AddSubmonoid.closure {((1 : ℤ), (1 : ℤ)), (0, -1)} : Set (ℤ × ℤ)) =
    {p | 0 ≤ p.1 ∧ p.2 ≤ p.1} := by
  ext ⟨a, b⟩
  constructor
  · intro h
    exact closure_le_of (Q := fun p => 0 ≤ p.1 ∧ p.2 ≤ p.1) (by simp)
      (fun x y hx hy => by simp only [Prod.fst_add, Prod.snd_add]; omega)
      (by simp) _ h
  · rintro ⟨ha, hb⟩
    have : ((a, b) : ℤ × ℤ) = a.toNat • ((1 : ℤ), (1 : ℤ)) + (a - b).toNat • ((0 : ℤ), (-1 : ℤ)) := by
      ext <;> simp <;> omega
    rw [SetLike.mem_coe, this]
    exact add_mem (nsmul_mem_cl (by simp) _) (nsmul_mem_cl (by simp) _)

lemma C12 : (AddSubmonoid.closure {((1 : ℤ), (0 : ℤ)), (0, 1), (0, -1)} : Set (ℤ × ℤ)) =
    {p | 0 ≤ p.1} := by
  ext ⟨a, b⟩
  constructor
  · intro h
    exact closure_le_of (Q := fun p => 0 ≤ p.1) (by simp)
      (fun x y hx hy => by simp only [Prod.fst_add]; omega)
      (by simp) _ h
  · intro ha
    simp only [Set.mem_ofPred_eq] at ha
    have : ((a, b) : ℤ × ℤ) = a.toNat • ((1 : ℤ), (0 : ℤ)) + (b.toNat • ((0 : ℤ), (1 : ℤ)) +
        (-b).toNat • ((0 : ℤ), (-1 : ℤ))) := by
      ext <;> simp <;> omega
    rw [SetLike.mem_coe, this]
    exact add_mem (nsmul_mem_cl (by simp) _)
      (add_mem (nsmul_mem_cl (by simp) _) (nsmul_mem_cl (by simp) _))

lemma CY : (AddSubmonoid.closure {((1 : ℤ), (0 : ℤ)), (1, 1)} : Set (ℤ × ℤ)) =
    {p | 0 ≤ p.2 ∧ p.2 ≤ p.1} := by
  ext ⟨a, b⟩
  constructor
  · intro h
    exact closure_le_of (Q := fun p => 0 ≤ p.2 ∧ p.2 ≤ p.1) (by simp)
      (fun x y hx hy => by simp only [Prod.fst_add, Prod.snd_add]; omega)
      (by simp) _ h
  · rintro ⟨ha, hb⟩
    have : ((a, b) : ℤ × ℤ) = (a - b).toNat • ((1 : ℤ), (0 : ℤ)) + b.toNat • ((1 : ℤ), (1 : ℤ)) := by
      ext <;> simp <;> omega
    rw [SetLike.mem_coe, this]
    exact add_mem (nsmul_mem_cl (by simp) _) (nsmul_mem_cl (by simp) _)

lemma closure_coe (gs : Set (ℤ × ℤ)) (D : Set (ℤ × ℤ))
    (h : (AddSubmonoid.closure gs : Set (ℤ × ℤ)) = D) :
    Subalgebra.toSubmodule (Algebra.adjoin k ((fun g => single g (1 : k)) '' gs)) = P k D := by
  rw [adjoin_eq, ← h]

lemma eO1 : O₁ k = P k {p | 0 ≤ p.1 ∧ 0 ≤ p.2} := by
  rw [← closure_coe _ _ C1] <;> simp [O₁, X, T, mono, Set.image_insert_eq]
lemma eO2 : O₂ k = P k {p | 0 ≤ p.1 ∧ p.2 ≤ p.1} := by
  rw [← closure_coe _ _ C2] <;> simp [O₂, Y, X, T, S, mono, Set.image_insert_eq, single_mul_single]
lemma eO12 : O₁₂ k = P k {p | 0 ≤ p.1} := by
  rw [← closure_coe _ _ C12] <;> simp [O₁₂, X, T, S, mono, Set.image_insert_eq]
lemma eOY : OY k = P k {p | 0 ≤ p.2 ∧ p.2 ≤ p.1} := by
  rw [← closure_coe _ _ CY] <;> simp [OY, Y, X, T, mono, Set.image_insert_eq, single_mul_single]
lemma eW2 : W₂ k = P k {p | 0 ≤ p.1 ∧ p.2 ≤ p.1 - 1} := by
  rw [W₂, eO2, S, mono, map_shift]
  congr 1; ext ⟨a, b⟩; simp
lemma eWY : WY k = P k {p | 0 ≤ p.2 ∧ p.2 ≤ p.1 - 1} := by
  rw [WY, eOY, X, mono, map_shift]
  congr 1; ext ⟨a, b⟩; simp

end OMA.P_mo_345727

open OMA.S_mo_345727 OMA.P_mo_345727 in
theorem OMA.solution : type_of% @OMA.S_mo_345727.main := by
  intro k _
  rw [eO1, eO2, eOY, eO12, eW2, eWY, ← P_inter, ← P_union, ← P_inter, ← P_union]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 1 <;> ext ⟨a, b⟩ <;> simp <;> omega
