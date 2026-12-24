import OMAStatements.S_mo_68623
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_68623_pf

open OMA.S_mo_68623

theorem sup_eq (a : ℤ) : leftChart ⊔ rightChart a =
    Finsupp.supported ℂ ℂ (Set.Ici (0:ℤ) ∪ Set.Iic a) := by
  unfold leftChart rightChart
  rw [Finsupp.supported_union]

theorem inf_eq (a : ℤ) : leftChart ⊓ rightChart a =
    Finsupp.supported ℂ ℂ (Set.Ici (0:ℤ) ∩ Set.Iic a) := by
  unfold leftChart rightChart
  rw [Finsupp.supported_inter]

theorem single_not_mem (a : ℤ) (ha : a ≤ -2) :
    Finsupp.single (-1 : ℤ) (1 : ℂ) ∉ leftChart ⊔ rightChart a := by
  rw [sup_eq, Finsupp.mem_supported, Finsupp.support_single _ one_ne_zero]
  intro h
  have := h (by simp : (-1:ℤ) ∈ (({-1} : Finset ℤ) : Set ℤ))
  simp only [Set.mem_union, Set.mem_Ici, Set.mem_Iic] at this
  omega

theorem part1 : ∀ (V : Type) [Fintype V] (d val : V → ℕ),
      (∑ v, d v) = 1 → (∑ v, val v) + 2 = 2 * Fintype.card V →
      (∀ v, d v = 0 → 3 ≤ val v) → Fintype.card V = 1 := by
  intro V _ d val hd hv h3
  classical
  have hne : ∃ v0, d v0 ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at hd
  obtain ⟨v0, hv0⟩ := hne
  have hle : ∀ v, v ≠ v0 → d v = 0 := by
    intro v hv
    have := Finset.sum_le_sum_of_subset (f := d) (Finset.subset_univ ({v, v0} : Finset V))
    rw [Finset.sum_pair hv, hd] at this
    omega
  have hs : ∑ v ∈ Finset.univ.erase v0, 3 ≤ ∑ v ∈ Finset.univ.erase v0, val v :=
    Finset.sum_le_sum (fun v hv => h3 v (hle v (Finset.ne_of_mem_erase hv)))
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hs
  have hsplit := Finset.add_sum_erase Finset.univ val (Finset.mem_univ v0)
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v0⟩
  simp only [smul_eq_mul] at hs
  have : Fintype.card V - 1 + 1 = Fintype.card V := Nat.sub_add_cancel hpos
  nlinarith

end OMA.S_mo_68623_pf

open OMA.S_mo_68623 OMA.S_mo_68623_pf in
theorem OMA.solution : type_of% @OMA.S_mo_68623.main := by
  refine ⟨part1, ?_, ?_, ?_⟩
  · rw [Ne, Submodule.Quotient.mk_eq_zero]
    exact single_not_mem _ (by norm_num)
  · intro a
    constructor
    · intro h
      by_contra ha
      push Not at ha
      have htop : leftChart ⊔ rightChart a = ⊤ := by
        rw [sup_eq, eq_top_iff]
        intro x _
        rw [Finsupp.mem_supported]
        intro i _
        simp only [Set.mem_union, Set.mem_Ici, Set.mem_Iic]
        omega
      obtain ⟨x, y, hxy⟩ := h.exists_pair_ne
      apply hxy
      induction x using Submodule.Quotient.induction_on
      induction y using Submodule.Quotient.induction_on
      rw [Submodule.Quotient.eq, htop]
      exact Submodule.mem_top
    · intro ha
      refine ⟨⟨Submodule.Quotient.mk (Finsupp.single (-1 : ℤ) (1 : ℂ)), 0, ?_⟩⟩
      rw [Ne, Submodule.Quotient.mk_eq_zero]
      exact single_not_mem _ ha
  · intro f hf
    have hsub : Subsingleton (H0 (-1)) := by
      constructor
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      rw [inf_eq] at hx hy
      have e : ∀ z : Laurent, z ∈ Finsupp.supported ℂ ℂ (Set.Ici (0:ℤ) ∩ Set.Iic (-1)) → z = 0 := by
        intro z hz
        rw [Finsupp.mem_supported] at hz
        ext i
        by_contra hi
        have := hz (Finsupp.mem_support_iff.mpr hi)
        simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iic] at this
        omega
      apply Subtype.ext
      simp [e x hx, e y hy]
    have hmem : Finsupp.single (0 : ℤ) (1 : ℂ) ∈ leftChart ⊓ rightChart 0 := by
      rw [inf_eq, Finsupp.mem_supported, Finsupp.support_single _ one_ne_zero]
      simp
    obtain ⟨x, hx⟩ := hf ⟨_, hmem⟩
    have h0 : f x = 0 := by rw [Subsingleton.elim x 0, map_zero]
    rw [h0] at hx
    have := congrArg (fun z => (Subtype.val z) 0) hx
    simp at this
