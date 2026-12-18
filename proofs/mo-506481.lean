import OMAStatements.S_mo_506481
import Mathlib

namespace OMA_mo_506481

open OMA.S_mo_506481 commutatorElement

private lemma eq_one_of_mem_lowerCentralSeries {H : Type*} [Group H]
    (hres : IsResiduallyNilpotent H) (x : H)
    (hx : ∀ n : ℕ, x ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup H) n) : x = 1 := by
  by_contra hx1
  obtain ⟨N, _, hnilp, hxN⟩ := hres x hx1
  obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hnilp
  apply hxN
  rw [← QuotientGroup.eq_one_iff, ← Subgroup.mem_bot, ← hn,
    ← Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N),
    ← Subgroup.map_lowerCentralSeries]
  exact Subgroup.mem_map_of_mem _ (hx n)

private def singleElem {A G : Type*} [Group A] [Group G] [DecidableEq G] (a : A) :
    RestrictedWreathProduct A G :=
  ⟨⟨fun h => if h = 1 then a else 1, 1⟩,
    (Set.finite_singleton (1 : G)).subset fun _ hg => by_contra fun hne => hg (if_neg hne)⟩

private lemma exists_mem_lowerCentralSeries {A G : Type*} [Group A] [Group G] [Infinite G]
    [DecidableEq G] (a : A) (n : ℕ) :
    ∃ w : RestrictedWreathProduct A G,
      w ∈ Subgroup.lowerCentralSeries ⊤ n ∧ w.1.right = 1 ∧ w.1.left 1 = a := by
  induction n with
  | zero => exact ⟨singleElem a, Subgroup.mem_top _, rfl, by simp [singleElem]⟩
  | succ n ih =>
    obtain ⟨w, hw_mem, hw_r, hw_1⟩ := ih
    obtain ⟨u, _, hu⟩ := (Set.infinite_univ.sdiff w.2).nonempty
    let m : RestrictedWreathProduct A G := ⟨⟨1, u⁻¹⟩, show {h : G | (1 : G → A) h ≠ 1}.Finite by simp⟩
    refine ⟨⁅w, m⁆, Subgroup.commutator_mem_commutator hw_mem (Subgroup.mem_top _), ?_⟩
    simp_all [commutatorElement_def, m]

end OMA_mo_506481

open OMA_mo_506481 commutatorElement in
theorem OMA.solution : type_of% @OMA.S_mo_506481.main := by
  intro A G _ _ _ hres a b
  classical
  have h1 : singleElem (G := G) ⁅a, b⁆ = 1 := by
    refine eq_one_of_mem_lowerCentralSeries hres _ fun n => ?_
    obtain ⟨w, hw_mem, hw_r, hw_1⟩ := exists_mem_lowerCentralSeries (G := G) a n
    have hcomm : ⁅w, singleElem (G := G) b⁆ = singleElem (G := G) ⁅a, b⁆ := by
      apply Subtype.ext
      ext h
      · by_cases h1 : h = 1 <;> simp_all [commutatorElement_def, singleElem]
      · simp [commutatorElement_def, hw_r, singleElem]
    rw [← hcomm]
    exact Subgroup.lowerCentralSeries_antitone _ n.le_succ
      (Subgroup.commutator_mem_commutator hw_mem (Subgroup.mem_top _))
  have := congrArg (fun w => w.1.left 1) h1
  exact commutatorElement_eq_one_iff_mul_comm.mp (by simpa [singleElem] using this)
