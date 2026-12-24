import OMAStatements.S_mo_403668
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Data.Fintype.Card

open OMA.S_mo_403668

namespace OMA.P_mo_403668

noncomputable def lower {n : ℕ} (x : Config n) (j : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun k => x.val k < x.val j)

theorem mem_lower {n : ℕ} {x : Config n} {j k : Fin n} :
    k ∈ lower x j ↔ x.val k < x.val j := by
  classical
  simp [lower]

noncomputable def rank {n : ℕ} (x : Config n) (j : Fin n) : Fin n :=
  ⟨(lower x j).card, by
    have hsub : lower x j ⊆ Finset.univ := Finset.subset_univ _
    have h := Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset hsub).2
        ⟨j, Finset.mem_univ j, fun hj => (lt_irrefl _) (mem_lower.mp hj)⟩)
    simpa using h⟩

theorem rank_lt {n : ℕ} {x : Config n} {i j : Fin n} (h : x.val i < x.val j) :
    rank x i < rank x j := by
  have hsub : lower x i ⊆ lower x j :=
    fun _ hk => mem_lower.mpr ((mem_lower.mp hk).trans h)
  exact Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset hsub).2
      ⟨i, mem_lower.mpr h, fun hi => (lt_irrefl _) (mem_lower.mp hi)⟩)

theorem rank_injective {n : ℕ} (x : Config n) : Function.Injective (rank x) := by
  intro i j hij
  apply x.property
  rcases lt_trichotomy (x.val i) (x.val j) with h | h | h
  · exact ((ne_of_lt (rank_lt h)) hij).elim
  · exact h
  · exact ((ne_of_lt (rank_lt h)) hij.symm).elim

theorem rank_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Config n) (j : Fin n) :
    rank ⟨fun i => x.val (σ⁻¹ i), x.property.comp σ⁻¹.injective⟩ j =
      rank x (σ⁻¹ j) := by
  let y : Config n := ⟨fun i => x.val (σ⁻¹ i), x.property.comp σ⁻¹.injective⟩
  have heq : (lower x (σ⁻¹ j)).map σ.toEmbedding = lower y j := by
    ext k
    simp only [Finset.mem_map_equiv, mem_lower]
    rfl
  apply Fin.ext
  change (lower y j).card = (lower x (σ⁻¹ j)).card
  rw [← heq, Finset.card_map]

end OMA.P_mo_403668

open OMA.P_mo_403668

theorem OMA.solution : type_of% @OMA.S_mo_403668.main := by
  intro n _
  let A : Config n → Matrix (Fin n) (Fin n) ℂ :=
    fun x => (1 : Matrix (Fin n) (Fin n) ℂ).submatrix id (rank x)
  refine ⟨A, ?_, ?_, ?_⟩
  · intro x
    let e := Equiv.ofBijective (rank x) (rank_injective x).bijective_of_finite
    change IsUnit (((1 : Matrix (Fin n) (Fin n) ℂ).submatrix id e).det)
    rw [Matrix.det_permute', Matrix.det_one, mul_one]
    exact (Equiv.Perm.sign e).isUnit.map (Int.castRingHom ℂ)
  · intro σ x
    funext i j
    change (1 : Matrix (Fin n) (Fin n) ℂ) i
      (rank ⟨fun k => x.val (σ⁻¹ k), x.property.comp σ⁻¹.injective⟩ j) =
      (1 : Matrix (Fin n) (Fin n) ℂ) i (rank x (σ⁻¹ j))
    rw [rank_perm]
  · intro x
    let U : Set (Config n) :=
      ⋂ i : Fin n, ⋂ j : Fin n, {y | x.val i < x.val j → y.val i < y.val j}
    refine ⟨U, ?_, ?_, ?_⟩
    · apply isOpen_iInter_of_finite
      intro i
      apply isOpen_iInter_of_finite
      intro j
      by_cases h : x.val i < x.val j
      · simpa only [h, true_implies] using
          (isOpen_lt ((continuous_apply i).comp continuous_subtype_val)
            ((continuous_apply j).comp continuous_subtype_val) :
            IsOpen {y : Config n | y.val i < y.val j})
      · simp [h]
    · simp [U]
    · intro y hy
      have hxy : ∀ i j : Fin n, x.val i < x.val j → y.val i < y.val j := by
        simpa only [U, Set.mem_iInter, Set.mem_setOf_eq] using hy
      funext i j
      have heq : lower y j = lower x j := by
        ext k
        simp only [mem_lower]
        refine ⟨?_, hxy k j⟩
        intro h
        rcases lt_trichotomy (x.val k) (x.val j) with h' | h' | h'
        · exact h'
        · exact ((lt_irrefl _) (by simpa only [x.property h'] using h)).elim
        · exact ((lt_asymm h) (hxy j k h')).elim
      have hr : rank y j = rank x j := Fin.ext (congrArg Finset.card heq)
      change (1 : Matrix (Fin n) (Fin n) ℂ) i (rank y j) =
        (1 : Matrix (Fin n) (Fin n) ℂ) i (rank x j)
      rw [hr]
