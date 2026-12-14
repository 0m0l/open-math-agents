import OMAStatements.S_mo_92869
import Mathlib

open SimpleGraph

theorem OMA.solution : type_of% @OMA.S_mo_92869.main := by
  intro V _ _ G _ htrans ⟨iso⟩
  have hdeg_eq : ∀ u w : V, G.degree u = G.degree w := by
    intro u w
    obtain ⟨e, rfl⟩ := htrans u w
    exact (e.degree_eq u).symm
  have hdeg_formula : ∀ v : V, 2 * G.degree v + 1 = Fintype.card V := by
    intro v
    have hcard_iso : G.degree v = (Finset.univ.filter fun x : V => iso v ≠ x ∧ ¬ G.Adj (iso v) x).card := by
      rw [← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun x _ => iso x) ?_ ?_ ?_
      · intro x hx
        rw [mem_neighborFinset] at hx
        rw [Finset.mem_filter]
        have hadj : Gᶜ.Adj (iso v) (iso x) := (iso.map_rel_iff).2 hx
        exact ⟨Finset.mem_univ _, hadj.1, hadj.2⟩
      · intro x₁ _ x₂ _ h
        exact iso.injective h
      · intro y hy
        rw [Finset.mem_filter] at hy
        refine ⟨iso.symm y, ?_, iso.apply_symm_apply y⟩
        rw [mem_neighborFinset]
        have hadj : Gᶜ.Adj (iso v) (iso (iso.symm y)) := by
          rw [iso.apply_symm_apply]
          exact ⟨hy.2.1, hy.2.2⟩
        exact (iso.map_rel_iff).1 hadj
    have hpart :
        (Finset.univ.filter fun x : V => G.Adj (iso v) x).card +
        (Finset.univ.filter fun x : V => iso v ≠ x ∧ ¬ G.Adj (iso v) x).card + 1 =
        Fintype.card V := by
      have h1 :
          (Finset.univ.filter fun x : V => G.Adj (iso v) x) ∪
          (Finset.univ.filter fun x : V => iso v ≠ x ∧ ¬ G.Adj (iso v) x) ∪
          {iso v} = Finset.univ := by
        ext x
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, iff_true]
        by_cases hx : x = iso v
        · exact Or.inr hx
        · by_cases ha : G.Adj (iso v) x
          · exact Or.inl (Or.inl ha)
          · exact Or.inl (Or.inr ⟨Ne.symm hx, ha⟩)
      have hd1 : Disjoint
          (Finset.univ.filter fun x : V => G.Adj (iso v) x)
          (Finset.univ.filter fun x : V => iso v ≠ x ∧ ¬ G.Adj (iso v) x) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_filter] at hx1 hx2
        exact hx2.2.2 hx1.2
      have hd2 : Disjoint
          ((Finset.univ.filter fun x : V => G.Adj (iso v) x) ∪
            (Finset.univ.filter fun x : V => iso v ≠ x ∧ ¬ G.Adj (iso v) x))
          {iso v} := by
        rw [Finset.disjoint_singleton_right]
        simp
      have hc := congrArg Finset.card h1
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        Finset.card_singleton, Finset.card_univ] at hc
      exact hc
    have hdeg_iso : (Finset.univ.filter fun x : V => G.Adj (iso v) x).card = G.degree (iso v) := by
      rw [← card_neighborFinset_eq_degree]
      congr 1
      ext x
      simp [mem_neighborFinset]
    rw [hdeg_iso, ← hcard_iso, ← hdeg_eq v (iso v)] at hpart
    omega
  refine ⟨?_, hdeg_formula⟩
  by_cases hV : IsEmpty V
  · left
    exact Fintype.card_eq_zero
  · right
    obtain ⟨v₀⟩ := not_isEmpty_iff.mp hV
    have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
    have hconst : ∑ v : V, G.degree v = Fintype.card V * G.degree v₀ := by
      calc
        ∑ v : V, G.degree v = ∑ _v : V, G.degree v₀ :=
          Finset.sum_congr rfl fun v _ => hdeg_eq v v₀
        _ = Fintype.card V * G.degree v₀ := by
          simp
    rw [hconst] at hsum
    have hf := hdeg_formula v₀
    have hd_even : G.degree v₀ % 2 = 0 := by
      have h1 : (2 * G.degree v₀ + 1) * G.degree v₀ = 2 * G.edgeFinset.card := by
        rw [hf]
        exact hsum
      have hmod := congrArg (· % 2) h1
      simp [Nat.mul_mod, Nat.add_mod] at hmod
      exact hmod
    omega
