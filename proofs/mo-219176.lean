import OMAStatements.S_mo_219176
import Mathlib

-- Problem: mo-219176
-- Upstream: https://mathoverflow.net/questions/219176
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux219176
open Equiv Matrix

lemma pm_apply {n : ℕ} (σ : Perm (Fin n)) (a b : Fin n) :
    σ.permMatrix ℂ a b = if σ a = b then 1 else 0 := by
  simp [Equiv.toPEquiv_apply, PEquiv.toMatrix_apply]

lemma isRefl_swap {n : ℕ} {i j : Fin n} (h : i ≠ j) : OMA.S_mo_219176.IsRefl (swap i j) := by
  unfold OMA.S_mo_219176.IsRefl
  apply le_antisymm
  · have : (swap i j).permMatrix ℂ - 1 =
        vecMulVec (Pi.single i 1 - Pi.single j 1) (Pi.single j 1 - Pi.single i 1) := by
      ext a b
      rw [Matrix.sub_apply, pm_apply, one_apply, vecMulVec_apply, swap_apply_def]
      simp only [Pi.sub_apply, Pi.single_apply]
      by_cases hai : a = i <;> by_cases haj : a = j <;> by_cases hbi : b = i <;>
        by_cases hbj : b = j <;> subst_vars <;> simp [Ne.symm h, *] <;> simp_all [eq_comm]
    rw [this]; exact rank_vecMulVec_le _ _
  · have hs : ((swap i j).permMatrix ℂ - 1).submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => i) = -1 := by
      ext a b
      have hab : a = b := Subsingleton.elim a b
      subst hab
      simp [swap_apply_left, Ne.symm h]
    have := rank_submatrix_le ((swap i j).permMatrix ℂ - 1) (fun _ : Fin 1 => i) (fun _ : Fin 1 => i)
    rw [hs, rank_of_isUnit _ (isUnit_one (M := Matrix (Fin 1) (Fin 1) ℂ)).neg] at this
    simpa using this

def stabLt (n k : ℕ) : Subgroup (Perm (Fin n)) where
  carrier := {g | ∀ x : Fin n, x.val < k ↔ (g x).val < k}
  mul_mem' := by
    intro a b ha hb x
    rw [hb x, ha (b x)]; rfl
  one_mem' := by intro x; simp
  inv_mem' := by
    intro a ha x
    rw [ha (a⁻¹ x)]; simp

def fixGe (n k : ℕ) : Subgroup (Perm (Fin n)) where
  carrier := {g | ∀ x : Fin n, k ≤ x.val → g x = x}
  mul_mem' := by
    intro a b ha hb x hx
    simp only [Perm.mul_apply] at *
    rw [hb x hx, ha x hx]
  one_mem' := by intro x _; simp
  inv_mem' := by
    intro a ha x hx
    exact Perm.inv_eq_iff_eq.mpr (ha x hx).symm

lemma v2 (m : ℕ) : ((2 : Fin (m+4)) : ℕ) = 2 := by simp
lemma v3 (m : ℕ) : ((3 : Fin (m+4)) : ℕ) = 3 := by simp
lemma v1 (m : ℕ) : ((1 : Fin (m+4)) : ℕ) = 1 := by simp
lemma v0 (m : ℕ) : ((0 : Fin (m+4)) : ℕ) = 0 := by simp

lemma swap_mem_stabLt {n k : ℕ} {a b : Fin n} (h : a.val < k ↔ b.val < k) :
    swap a b ∈ stabLt n k := by
  intro x
  rw [swap_apply_def]
  split_ifs with h1 h2
  · subst h1; exact h
  · subst h2; exact h.symm
  · exact Iff.rfl

lemma swap_mem_fixGe {n k : ℕ} {a b : Fin n} (ha : a.val < k) (hb : b.val < k) :
    swap a b ∈ fixGe n k := by
  intro x hx
  apply swap_apply_of_ne_of_ne
  · intro e; subst e; omega
  · intro e; subst e; omega

def L (m : ℕ) : Subgroup (Perm (Fin (m + 4))) :=
  stabLt (m + 4) 2 ⊓ stabLt (m + 4) 4 ⊓ fixGe (m + 4) 4

lemma H_le_L (m : ℕ) : OMA.S_mo_219176.H m ≤ L m := by
  unfold OMA.S_mo_219176.H
  rw [Subgroup.closure_le]
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl
  · refine ⟨⟨swap_mem_stabLt ?_, swap_mem_stabLt ?_⟩, swap_mem_fixGe ?_ ?_⟩ <;> simp only [v0, v1] <;> omega
  · refine ⟨⟨swap_mem_stabLt ?_, swap_mem_stabLt ?_⟩, swap_mem_fixGe ?_ ?_⟩ <;> simp only [v2, v3] <;> omega

lemma conj_mem (m : ℕ) (f : Perm (Fin (m + 4))) (h0 : f 0 = 2) (h1 : f 1 = 3) (h2 : f 2 = 0)
    (h3 : f 3 = 1) : ∀ h ∈ OMA.S_mo_219176.H m, f * h * f⁻¹ ∈ OMA.S_mo_219176.H m := by
  have : OMA.S_mo_219176.H m ≤ (OMA.S_mo_219176.H m).comap (MulAut.conj f).toMonoidHom := by
    conv_lhs => unfold OMA.S_mo_219176.H
    rw [Subgroup.closure_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    simp only [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    unfold OMA.S_mo_219176.H
    rcases hg with rfl | rfl
    · rw [← swap_apply_apply, h0, h1]
      exact Subgroup.subset_closure (by simp)
    · rw [← swap_apply_apply, h2, h3]
      exact Subgroup.subset_closure (by simp)
  intro h hh
  have := this hh
  simpa using this

lemma norm_refl_mem (m : ℕ) (g : Perm (Fin (m + 4)))
    (hg : g ∈ Subgroup.normalizer (OMA.S_mo_219176.H m : Set (Perm (Fin (m + 4)))))
    (hr : OMA.S_mo_219176.IsRefl g) : g ∈ stabLt (m + 4) 2 := by
  have hs : swap (g 0) (g 1) ∈ OMA.S_mo_219176.H m := by
    rw [swap_apply_apply]
    have := (Subgroup.mem_normalizer_iff.mp hg (swap 0 1)).mp
      (Subgroup.subset_closure (by simp))
    exact this
  have hL := H_le_L m hs
  have h01 : (0 : Fin (m + 4)) ≠ 1 := by
    intro e; have := congrArg Fin.val e; simp only [v0, v1] at this; omega
  have hne : g 0 ≠ g 1 := fun e => h01 (g.injective e)
  obtain ⟨⟨hA, hB⟩, hC⟩ := hL
  have ha4 : (g 0).val < 4 := by
    by_contra hc
    have := hC (g 0) (by omega)
    rw [swap_apply_left] at this
    exact hne this.symm
  have hb4 : (g 1).val < 4 := by
    by_contra hc
    have := hC (g 1) (by omega)
    rw [swap_apply_right] at this
    exact hne this
  have hab : (g 0).val < 2 ↔ (g 1).val < 2 := by
    have := hA (g 0)
    rwa [swap_apply_left] at this
  have hne' : (g 0).val ≠ (g 1).val := fun e => hne (Fin.ext e)
  by_cases h0 : (g 0).val < 2
  · have h1 := hab.mp h0
    intro x
    constructor
    · intro hx
      rcases (show x = 0 ∨ x = 1 by
        rcases (by omega : x.val = 0 ∨ x.val = 1) with e | e
        · left; exact Fin.ext (by rw [e, v0])
        · right; exact Fin.ext (by rw [e, v1])) with rfl | rfl
      · exact h0
      · exact h1
    · intro hx
      by_contra hxn
      have : (g x).val = (g 0).val ∨ (g x).val = (g 1).val := by omega
      rcases this with e | e
      · have := g.injective (Fin.ext e); subst this; simp only [v0] at hxn; omega
      · have := g.injective (Fin.ext e); subst this; simp only [v1] at hxn; omega
  · exfalso
    have h1 : ¬ (g 1).val < 2 := fun h => h0 (hab.mpr h)
    have hg00 : g 0 ≠ 0 := fun e => h0 (by rw [e, v0]; omega)
    have hg01 : g 0 ≠ 1 := fun e => h0 (by rw [e, v1]; omega)
    have hg10 : g 1 ≠ 0 := fun e => h1 (by rw [e, v0]; omega)
    have hg11 : g 1 ≠ 1 := fun e => h1 (by rw [e, v1]; omega)
    have hsub : (g.permMatrix ℂ - 1).submatrix ![(0 : Fin (m + 4)), 1] ![(0 : Fin (m + 4)), 1]
        = -1 := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.sub_apply, one_apply, hg00, hg01, hg10, hg11, h01, Ne.symm h01]
    have := rank_submatrix_le (g.permMatrix ℂ - 1) ![(0 : Fin (m + 4)), 1] ![(0 : Fin (m + 4)), 1]
    rw [hsub, rank_of_isUnit _ (isUnit_one (M := Matrix (Fin 2) (Fin 2) ℂ)).neg] at this
    unfold OMA.S_mo_219176.IsRefl at hr
    rw [hr] at this
    simp at this

end OMA.Aux219176

theorem OMA.solution : type_of% @OMA.S_mo_219176.main := by
  intro m
  open OMA.Aux219176 OMA.S_mo_219176 in
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_top_iff, ← Equiv.Perm.closure_isSwap]
    apply Subgroup.closure_mono
    rintro g ⟨x, y, hxy, rfl⟩
    exact isRefl_swap hxy
  · apply le_antisymm
    · conv_lhs => unfold H
      rw [Subgroup.closure_le]
      intro g hg
      apply Subgroup.subset_closure
      refine ⟨Subgroup.subset_closure hg, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl
      · apply isRefl_swap; intro e; have := congrArg Fin.val e; simp only [v0, v1] at this; omega
      · apply isRefl_swap; intro e; have := congrArg Fin.val e; simp only [v2, v3] at this; omega
    · rw [Subgroup.closure_le]
      intro g hg
      exact hg.1
  · intro heq
    have hle : Subgroup.closure {g | g ∈ Subgroup.normalizer (H m : Set (Equiv.Perm (Fin (m + 4))))
        ∧ IsRefl g} ≤ stabLt (m + 4) 2 := by
      rw [Subgroup.closure_le]
      intro g hg
      exact norm_refl_mem m g hg.1 hg.2
    have ne : ∀ a b : Fin (m + 4), a.val ≠ b.val → a ≠ b := fun a b h e => h (congrArg Fin.val e)
    have n01 := ne 0 1 (by simp only [v0, v1]; omega)
    have n02 := ne 0 2 (by simp only [v0, v2]; omega)
    have n03 := ne 0 3 (by simp only [v0, v3]; omega)
    have n12 := ne 1 2 (by simp only [v1, v2]; omega)
    have n13 := ne 1 3 (by simp only [v1, v3]; omega)
    have n23 := ne 2 3 (by simp only [v2, v3]; omega)
    set c : Equiv.Perm (Fin (m + 4)) := Equiv.swap 0 2 * Equiv.swap 1 3 with hc
    have hci : c⁻¹ = Equiv.swap 1 3 * Equiv.swap 0 2 := by
      rw [hc, mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv]
    have hcN : c ∈ Subgroup.normalizer (H m : Set (Equiv.Perm (Fin (m + 4)))) := by
      rw [Subgroup.mem_normalizer_iff]
      intro h
      constructor
      · intro hh
        apply conj_mem m c _ _ _ _ h hh <;>
          simp [hc, Equiv.swap_apply_of_ne_of_ne, n01, n03, n12, n23, n01.symm,
            n03.symm, n12.symm, n23.symm]
      · intro hh
        have := conj_mem m c⁻¹ ?_ ?_ ?_ ?_ _ hh
        · simpa [mul_assoc] using this
        all_goals simp [hci, Equiv.swap_apply_of_ne_of_ne, n01, n03, n12, n23, n01.symm,
            n03.symm, n12.symm, n23.symm]
    rw [heq] at hle
    have hc0 : c 0 = 2 := by simp [hc, Equiv.swap_apply_of_ne_of_ne, n01, n03]
    have := (hle hcN 0).mp (by rw [v0]; omega)
    rw [hc0, v2] at this
    omega
