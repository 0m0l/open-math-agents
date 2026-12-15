import OMAStatements.S_mo_333928

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_333928_R1

open OMA.S_mo_333928
open MvPolynomial

/-- For a unitriangular map, including independent permutations of input and output
coordinates, the output field is the whole rational function field. -/
def H1 : Prop :=
  ∀ (F : Fin 3 → MvPolynomial (Fin 3) ℂ) (σ τ : Equiv.Perm (Fin 3))
    (P : MvPolynomial (Fin 2) ℂ) (Q : MvPolynomial (Fin 1) ℂ),
    F (τ 0) = X (σ 0) + rename (fun i : Fin 2 => σ i.succ) P →
    F (τ 1) = X (σ 1) + rename (fun _ : Fin 1 => σ 2) Q →
    F (τ 2) = X (σ 2) →
    sub F = ⊤

/-- For the complementary Keller maps, bound the cardinal rank by the squared degree
of each coordinate. The finite cardinal bound also implies finite dimensionality. -/
def H2 : Prop :=
  ∀ F : Fin 3 → MvPolynomial (Fin 3) ℂ,
    (∃ c : ℂ, c ≠ 0 ∧ jac F = C c) →
    (¬ ∃ (σ τ : Equiv.Perm (Fin 3))
        (P : MvPolynomial (Fin 2) ℂ) (Q : MvPolynomial (Fin 1) ℂ),
      F (τ 0) = X (σ 0) + rename (fun i : Fin 2 => σ i.succ) P ∧
      F (τ 1) = X (σ 1) + rename (fun _ : Fin 1 => σ 2) Q ∧
      F (τ 2) = X (σ 2)) →
    ∀ i : Fin 3, Module.rank (sub F) K ≤ (((F i).totalDegree ^ 2 : ℕ) : Cardinal)

lemma rename_image_mem {ι : Type*} (S : IntermediateField ℂ K)
    (f : ι → Fin 3) (h : ∀ i, algebraMap (MvPolynomial (Fin 3) ℂ) K (X (f i)) ∈ S)
    (P : MvPolynomial ι ℂ) : algebraMap (MvPolynomial (Fin 3) ℂ) K (rename f P) ∈ S := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [rename_C]
    exact (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin 3) ℂ) K).commutes a ▸
      S.algebraMap_mem a
  | add p q hp hq =>
    rw [map_add, map_add]
    exact S.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, rename_X]
    exact S.mul_mem hp (h i)

/-- Successive substitution recovers the last, middle, then first variable. -/
theorem unitriangular_case : H1 := by
  intro F σ τ P Q h₀ h₁ h₂
  let a := algebraMap (MvPolynomial (Fin 3) ℂ) K
  have hf (i : Fin 3) : a (F i) ∈ sub F :=
    IntermediateField.subset_adjoin ℂ _ ⟨i, rfl⟩
  have hz : a (X (σ 2)) ∈ sub F := h₂ ▸ hf (τ 2)
  have hy : a (X (σ 1)) ∈ sub F := by
    have hq := rename_image_mem (sub F) (fun _ : Fin 1 => σ 2) (fun _ => hz) Q
    have hs := (sub F).sub_mem (hf (τ 1)) hq
    rwa [h₁, map_add, add_sub_cancel_right] at hs
  have hx : a (X (σ 0)) ∈ sub F := by
    have hP : ∀ i : Fin 2, a (X (σ i.succ)) ∈ sub F := by
      intro i
      fin_cases i
      · exact hy
      · exact hz
    have hp := rename_image_mem (sub F) (fun i : Fin 2 => σ i.succ) hP P
    have hs := (sub F).sub_mem (hf (τ 0)) hp
    rwa [h₀, map_add, add_sub_cancel_right] at hs
  have hv (i : Fin 3) : a (X i) ∈ sub F := by
    obtain ⟨j, rfl⟩ := σ.surjective i
    fin_cases j
    · exact hx
    · exact hy
    · exact hz
  have hpol (p : MvPolynomial (Fin 3) ℂ) : a p ∈ sub F := by
    simpa using rename_image_mem (sub F) id hv p
  apply top_unique
  intro w _
  obtain ⟨u, v, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 3) ℂ) w
  exact (sub F).div_mem (hpol u) (hpol v)

private lemma degree_pos {F : Fin 3 → MvPolynomial (Fin 3) ℂ}
    (hj : ∃ c : ℂ, c ≠ 0 ∧ jac F = C c) (i : Fin 3) : 0 < (F i).totalDegree := by
  obtain ⟨c, hc, he⟩ := hj
  by_contra! h
  have hconst := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
  have hz : jac F = 0 := by
    unfold jac
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    change pderiv j (F i) = 0
    rw [hconst]
    exact pderiv_C
  exact hc ((C_injective (Fin 3) ℂ) (by rw [map_zero]; exact he.symm.trans hz))

theorem main : H1 → H2 → type_of% @OMA.S_mo_333928.main := by
  classical
  intro htri hrest F hj
  by_cases ht : ∃ (σ τ : Equiv.Perm (Fin 3))
      (P : MvPolynomial (Fin 2) ℂ) (Q : MvPolynomial (Fin 1) ℂ),
    F (τ 0) = X (σ 0) + rename (fun i : Fin 2 => σ i.succ) P ∧
    F (τ 1) = X (σ 1) + rename (fun _ : Fin 1 => σ 2) Q ∧
    F (τ 2) = X (σ 2)
  · obtain ⟨σ, τ, P, Q, h₀, h₁, h₂⟩ := ht
    have hfull := htri F σ τ P Q h₀ h₁ h₂
    have hr : Module.finrank (sub F) K = 1 := by
      rw [hfull, IntermediateField.finrank_top]
    refine ⟨FiniteDimensional.of_finrank_pos (by rw [hr]; decide), ?_⟩
    rw [hr]
    have hd : 0 < min (min (F 0).totalDegree (F 1).totalDegree) (F 2).totalDegree :=
      lt_min (lt_min (degree_pos hj 0) (degree_pos hj 1)) (degree_pos hj 2)
    exact Nat.succ_le_of_lt (pow_pos hd _)
  · have hr := hrest F hj ht
    let hfinite : FiniteDimensional (sub F) K := Module.rank_lt_aleph0_iff.mp
      ((hr 0).trans_lt Cardinal.natCast_lt_aleph0)
    refine ⟨inferInstance, ?_⟩
    have hb (i : Fin 3) : Module.finrank (sub F) K ≤ (F i).totalDegree ^ 2 :=
      FiniteDimensional.finrank_le_iff_rank_le.mpr (hr i)
    simp only [min_def]
    split_ifs <;> first | exact hb 0 | exact hb 1 | exact hb 2

end OMA.R_mo_333928_R1
