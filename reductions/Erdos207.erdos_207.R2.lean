import FormalConjectures.ErdosProblems.«207»

/-!
# Affine special case of Erdős Problem 207

Credit: @bigdegenenergy
-/

namespace OMA.R_Erdos207_erdos_207_R2

open Filter Finset

/-- At orders that are powers of three, one design handles both girth parameters 2 and 3. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ H : Finset (Finset (Fin (3 ^ k))),
    H.IsBlockDesign 2 3 ∧ ∀ E ⊆ H,
      2 ≤ E.card → E.card ≤ 3 → E.card + 3 ≤ (E.biUnion id).card

/-- The remaining orders for parameters 2 and 3, and all orders for parameters at least 4. -/
def H2 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ᶠ n : ℕ in atTop,
    (n % 6 = 1 ∨ n % 6 = 3) → (4 ≤ g ∨ ¬ ∃ k : ℕ, n = 3 ^ k) →
      ∃ H : Finset (Finset (Fin n)), H.IsBlockDesign 2 3 ∧ ∀ E ⊆ H,
        2 ≤ E.card → E.card ≤ g → E.card + 3 ≤ (E.biUnion id).card

section

/-- The third point on the affine line through `x` and `y` is `-(x+y)`. -/
private lemma affine_design (k : ℕ) :
    ∃ H : Finset (Finset (Fin (3 ^ k))), H.IsBlockDesign 2 3 := by
  let V := Fin k → ZMod 3
  let e : Fin (3 ^ k) ≃ V := (Fintype.equivFinOfCardEq (α := V) (by
    simp [V, ZMod.card])).symm
  let H : Finset (Finset (Fin (3 ^ k))) :=
    univ.filter (fun A => A.card = 3 ∧ (∑ x ∈ A, e x) = 0)
  have memH (A : Finset (Fin (3 ^ k))) :
      A ∈ H ↔ A.card = 3 ∧ (∑ x ∈ A, e x) = 0 := by simp [H]
  have sumTriple {x y z : Fin (3 ^ k)} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
      (∑ w ∈ ({x, y, z} : Finset _), e w) = e x + e y + e z := by
    rw [sum_insert (by simp [hxy, hxz]), sum_insert (by simpa using hyz),
      sum_singleton, add_assoc]
  have diagZ : ∀ a : ZMod 3, -(a + a) = a := by decide
  have diag (a : V) : -(a + a) = a := by
    funext i
    exact diagZ (a i)
  refine ⟨H, fun A hA => ((memH A).mp hA).1, ?_⟩
  intro S hS
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hS
  let z := e.symm (-(e x + e y))
  have hz : e z = -(e x + e y) := e.apply_symm_apply _
  have hxz : x ≠ z := by
    intro h
    rw [← h] at hz
    have he : e x + e x = e x + e y := neg_injective ((diag (e x)).trans hz)
    exact hxy (e.injective (add_left_cancel he))
  have hyz : y ≠ z := by
    intro h
    rw [← h] at hz
    have he : e y + e y = e x + e y := neg_injective ((diag (e y)).trans hz)
    exact hxy (e.injective (add_right_cancel he).symm)
  refine ⟨{x, y, z}, ⟨(memH _).mpr ⟨card_triple_eq_three_iff.mpr ⟨hxy, hxz, hyz⟩, ?_⟩,
    by simp [insert_subset]⟩, ?_⟩
  · rw [sumTriple hxy hxz hyz, hz, add_neg_cancel]
  · intro A hA
    obtain ⟨hc, hs⟩ := (memH A).mp hA.1
    obtain ⟨w, hw, rfl⟩ := exists_eq_insert_iff.mpr ⟨hA.2, by simp [card_pair hxy, hc]⟩
    have hxw : x ≠ w := by simpa [eq_comm] using (fun h : w = x => hw (by simp [h]))
    have hyw : y ≠ w := by simpa [eq_comm] using (fun h : w = y => hw (by simp [h]))
    have hABC : insert w ({x, y} : Finset _) = {x, y, w} := by
      ext t
      simp only [mem_insert, mem_singleton]
      tauto
    rw [hABC, sumTriple hxy hxw hyw] at hs
    have he : e w = -(e x + e y) := by
      apply add_left_cancel (a := e x + e y)
      rw [hs, add_neg_cancel]
    rw [hABC, e.injective (he.trans hz.symm)]

/-- In any Steiner triple system, two blocks cover at least five points, and three cover six. -/
private lemma small_families {V : Type*} [DecidableEq V] {H : Finset (Finset V)}
    (hH : H.IsBlockDesign 2 3) (E : Finset (Finset V)) (hE : E ⊆ H)
    (hlo : 2 ≤ E.card) (hhi : E.card ≤ 3) : E.card + 3 ≤ (E.biUnion id).card := by
  have small (A B : Finset V) (hA : A ∈ E) (hB : B ∈ E) (hne : A ≠ B) :
      (A ∩ B).card ≤ 1 := by
    by_contra! h
    obtain ⟨S, hS, hc⟩ := le_card_iff_exists_subset_card.mp (show 2 ≤ (A ∩ B).card by omega)
    exact hne ((hH.2 S hc).unique ⟨hE hA, hS.trans inter_subset_left⟩
      ⟨hE hB, hS.trans inter_subset_right⟩)
  have edgeSubset (A : Finset V) (hA : A ∈ E) : A ⊆ E.biUnion id := by
    intro x hx
    exact mem_biUnion.mpr ⟨A, hA, hx⟩
  have two (A B : Finset V) (hA : A ∈ E) (hB : B ∈ E) (hne : A ≠ B) :
      5 ≤ (A ∪ B).card := by
    have h := card_union_add_card_inter A B
    have hI := small A B hA hB hne
    rw [hH.1 A (hE hA), hH.1 B (hE hB)] at h
    omega
  by_cases h2 : E.card = 2
  · obtain ⟨A, hA, B, hB, hne⟩ := one_lt_card.mp (show 1 < E.card by omega)
    rw [h2]
    exact (two A B hA hB hne).trans (card_le_card (union_subset (edgeSubset A hA) (edgeSubset B hB)))
  · have h3 : E.card = 3 := by omega
    obtain ⟨A, B, C, hab, hac, hbc, hEq⟩ := card_eq_three.mp h3
    have hA : A ∈ E := by simp [hEq]
    have hB : B ∈ E := by simp [hEq]
    have hC : C ∈ E := by simp [hEq]
    have hI : ((A ∪ B) ∩ C).card ≤ 2 := by
      rw [union_inter_distrib_right]
      have h := card_union_le (A ∩ C) (B ∩ C)
      have ha := small A C hA hC hac
      have hb := small B C hB hC hbc
      omega
    have h := card_union_add_card_inter (A ∪ B) C
    rw [hH.1 C (hE hC)] at h
    have hAB := two A B hA hB hab
    have hsub := card_le_card (union_subset
      (union_subset (edgeSubset A hA) (edgeSubset B hB)) (edgeSubset C hC))
    omega

lemma affine_special_case : H1 := by
  intro k
  obtain ⟨H, hH⟩ := affine_design k
  exact ⟨H, hH, fun E hE hlo hhi => small_families hH E hE hlo hhi⟩

end

/-- Use the threshold of the remainder; on the affine orders no threshold is needed. -/
theorem main : H1 → H2 → type_of% @Erdos207.erdos_207 := by
  intro h1 h2 g hg
  filter_upwards [h2 g hg] with n hn hadm
  by_cases hhigh : 4 ≤ g
  · exact hn hadm (Or.inl hhigh)
  by_cases hp : ∃ k : ℕ, n = 3 ^ k
  · obtain ⟨k, rfl⟩ := hp
    obtain ⟨H, hH, hsmall⟩ := h1 k
    exact ⟨H, hH, fun E hE hlo hhi => hsmall E hE hlo (hhi.trans (by omega))⟩
  · exact hn hadm (Or.inr hp)

end OMA.R_Erdos207_erdos_207_R2
