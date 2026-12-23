import FormalConjectures.Paper.BollobasEldridgeCatlinConjecture
import Mathlib.Data.Finset.Max

/-!
# Reducing large-order subcubic packing to the nonmatching case

Credit: @bigdegenenergy.
-/
namespace OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2

open BollobasEldridgeCatlinConjecture

/-- The matching case needs no degree-product assumption. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G₁ G₂ : SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj],
    7 ≤ Fintype.card V → G₁.maxDegree ≤ 3 → G₂.maxDegree ≤ 1 → Packs G₁ G₂

/-- The remaining large-order packing problem, where the second graph is not a matching. -/
def H2 : Prop :=
  ∃ n₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (G₁ G₂ : SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj],
    n₀ ≤ Fintype.card V → G₁.maxDegree ≤ 3 → 2 ≤ G₂.maxDegree →
    (G₁.maxDegree + 1) * (G₂.maxDegree + 1) ≤ Fintype.card V + 1 → Packs G₁ G₂

section MatchingProof

private lemma matching_mate {V : Type} [Fintype V] [DecidableEq V]
    (M : SimpleGraph V) [DecidableRel M.Adj] (hM : M.maxDegree ≤ 1) :
    ∃ m : V → V, Function.Involutive m ∧ ∀ ⦃x y⦄, M.Adj x y → m x = y := by
  classical
  have unique_neighbor {x y z : V} (hy : M.Adj x y) (hz : M.Adj x z) : y = z := by
    have hc : (M.neighborFinset x).card ≤ 1 := by
      rw [M.card_neighborFinset_eq_degree]
      exact (M.degree_le_maxDegree x).trans hM
    exact Finset.card_le_one_iff.mp hc (by simpa using hy) (by simpa using hz)
  let m (x : V) : V := if h : ∃ y, M.Adj x y then Classical.choose h else x
  have hm {x y : V} (h : M.Adj x y) : m x = y := by
    dsimp only [m]
    rw [dif_pos (show ∃ z, M.Adj x z from ⟨y, h⟩)]
    exact unique_neighbor (Classical.choose_spec (show ∃ z, M.Adj x z from ⟨y, h⟩)) h
  refine ⟨m, ?_, fun _ _ h => hm h⟩
  intro x
  by_cases hx : ∃ y, M.Adj x y
  · obtain ⟨y, hy⟩ := hx
    rw [hm hy, hm hy.symm]
  · have he : m x = x := dif_neg hx
    rw [he, he]

/-- Prove the matching hypothesis independently by minimizing the number of conflicted vertices. -/
lemma matching_case : H1 := by
  intro V _ _ G M _ _ hn hG hM
  classical
  obtain ⟨m, hm, hmate⟩ := matching_mate M hM
  let bad (p : Equiv.Perm V) (x : V) : Prop :=
    M.Adj x (m x) ∧ G.Adj (p x) (p (m x))
  let C (p : Equiv.Perm V) : Finset V := Finset.univ.filter (bad p)
  have mem_C (p : Equiv.Perm V) (x : V) : x ∈ C p ↔ bad p x := by simp [C]
  obtain ⟨p, -, hmin⟩ := Finset.exists_min_image
    (Finset.univ : Finset (Equiv.Perm V)) (fun q => (C q).card)
    ⟨Equiv.refl V, Finset.mem_univ _⟩
  apply Packs.symm
  refine ⟨p, ?_⟩
  intro u v huv hp
  have hmu : m u = v := hmate huv
  have huv' : u ≠ v := huv.ne
  let A := Finset.univ.filter fun w => G.Adj (p v) (p w)
  let B := Finset.univ.filter fun w => G.Adj (p u) (p (m w))
  have mem_A (x : V) : x ∈ A ↔ G.Adj (p v) (p x) := by simp [A]
  have mem_B (x : V) : x ∈ B ↔ G.Adj (p u) (p (m x)) := by simp [B]
  have bound (x : V) : (G.neighborFinset x).card ≤ 3 := by
    rw [G.card_neighborFinset_eq_degree]
    exact (G.degree_le_maxDegree x).trans hG
  have hA : A.card ≤ 3 := by
    refine (Finset.card_le_card_of_injOn p ?_ (fun _ _ _ _ h => p.injective h)).trans
      (bound (p v))
    intro x hx
    exact (G.mem_neighborFinset (p v) (p x)).mpr ((mem_A x).mp hx)
  have hB : B.card ≤ 3 := by
    refine (Finset.card_le_card_of_injOn (fun x => p (m x)) ?_
      (fun _ _ _ _ h => hm.injective (p.injective h))).trans (bound (p u))
    intro x hx
    exact (G.mem_neighborFinset (p u) (p (m x))).mpr ((mem_B x).mp hx)
  have huA : u ∈ A := (mem_A u).mpr hp.symm
  have huB : u ∈ B := (mem_B u).mpr (by rwa [hmu])
  -- Both forbidden sets contain `u`, so we can erase `u` from `B` and still exclude it.
  let F := insert v (A ∪ B.erase u)
  have hF : F.card ≤ 6 := by
    have he := Finset.card_erase_lt_of_mem huB
    have ha := Finset.card_union_le A (B.erase u)
    have hi := Finset.card_insert_le v (A ∪ B.erase u)
    change (insert v (A ∪ B.erase u)).card ≤ 6
    omega
  have hlt : F.card < (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]
    omega
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hwv : w ≠ v := fun h => hw (Finset.mem_insert.mpr (Or.inl h))
  have hwA : w ∉ A := fun h => hw (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
  have hwu : w ≠ u := fun h => hwA (h ▸ huA)
  have hwB : w ∉ B := fun h => hw (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hwu, h⟩)))
  let q := (Equiv.swap u w).trans p
  have qu : q u = p w := by simp [q]
  have qw : q w = p u := by simp [q]
  have unchanged (x : V) (hx : x ≠ u) (hx' : x ≠ w) : q x = p x := by
    simp [q, Equiv.swap_apply_of_ne_of_ne hx hx']
  have good_u : ¬ bad q u := by
    intro hb
    have h := hb.2
    rw [qu, hmu, unchanged v huv'.symm hwv.symm] at h
    exact hwA ((mem_A w).mpr h.symm)
  have good_w : ¬ bad q w := by
    intro hb
    have hwu' : m w ≠ u := by
      intro he
      exact hwv (by rw [← hmu, ← he, hm w])
    have hww' : m w ≠ w := fun he => hb.1.ne he.symm
    have h := hb.2
    rw [qw, unchanged (m w) hwu' hww'] at h
    exact hwB ((mem_B w).mpr h)
  have bad_mate (x : V) (h : bad q x) : bad q (m x) := by
    change M.Adj (m x) (m (m x)) ∧ G.Adj (q (m x)) (q (m (m x)))
    rw [hm x]
    exact ⟨h.1.symm, h.2.symm⟩
  have hsub : C q ⊆ (C p).erase u := by
    intro x hx
    have hb := (mem_C q x).mp hx
    have hmb := bad_mate x hb
    have hxu : x ≠ u := fun he => good_u (he ▸ hb)
    have hxw : x ≠ w := fun he => good_w (he ▸ hb)
    have hmxu : m x ≠ u := fun he => good_u (he ▸ hmb)
    have hmxw : m x ≠ w := fun he => good_w (he ▸ hmb)
    refine Finset.mem_erase.mpr ⟨hxu, (mem_C p x).mpr ⟨hb.1, ?_⟩⟩
    have h := hb.2
    rwa [unchanged x hxu hxw, unchanged (m x) hmxu hmxw] at h
  have huc : u ∈ C p := (mem_C p u).mpr (by
    change M.Adj u (m u) ∧ G.Adj (p u) (p (m u))
    rw [hmu]
    exact ⟨huv, hp⟩)
  exact (Nat.not_lt_of_ge (hmin q (Finset.mem_univ _)))
    ((Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem huc))

end MatchingProof

theorem main : H1 → H2 → type_of% @BollobasEldridgeCatlinConjecture.bollobas_eldridge_catlin_conjecture.variants.maxDegree_three_large_n := by
  intro hMatching hRemainder
  obtain ⟨N, hN⟩ := hRemainder
  refine ⟨max 7 N, ?_⟩
  intro V _ _ G₁ G₂ _ _ hn h₁ hprod
  by_cases h₂ : G₂.maxDegree ≤ 1
  · exact hMatching G₁ G₂ ((le_max_left 7 N).trans hn) h₁ h₂
  · exact hN G₁ G₂ ((le_max_right 7 N).trans hn) h₁ (by omega) hprod

end OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2
