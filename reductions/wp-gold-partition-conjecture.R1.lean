import OMAStatements.S_wp_gold_partition_conjecture

/-!
# Reduction of the Gold Partition Conjecture

A first comparison with minority count at least 8/19 of the total suffices
by the Kahn–Saks bound on the larger branch. A strict majority triangle
also suffices by transitivity in each linear extension.

References: J. Kahn and M. Saks, Balancing poset extensions, Order 1 (1984),
113–126, doi:10.1007/BF00565647. M. Peczarski, The Gold Partition Conjecture,
Order 23 (2006), 89–95, doi:10.1007/s11083-006-9033-1.
-/

namespace OMA.R_wp_gold_partition_conjecture_R1

open OMA.S_wp_gold_partition_conjecture

/-- Kahn–Saks balance applied after fixing the first outcome. -/
def H1 : Prop :=
  ∀ (α : Type) [Fintype α] [PartialOrder α] (x y : α),
    2 ≤ numExt α [(x, y)] →
    ∃ u v : α, u ≠ v ∧
      11 * numExt α [(x, y), (u, v)] ≤ 8 * numExt α [(x, y)] ∧
      11 * numExt α [(x, y), (v, u)] ≤ 8 * numExt α [(x, y)]

/-- In the low-balance, triangle-free regime find two majority comparisons
whose joint count is at most the larger of their two minority counts. -/
def H2 : Prop :=
  ∀ (α : Type) [Fintype α] [PartialOrder α],
    (∃ x y : α, ¬ x ≤ y ∧ ¬ y ≤ x) →
    (∀ x y : α, x ≠ y →
      19 * min (numExt α [(x, y)]) (numExt α [(y, x)]) < 8 * numExt α []) →
    (¬ ∃ x y z : α,
      numExt α [(y, x)] < numExt α [(x, y)] ∧
      numExt α [(z, y)] < numExt α [(y, z)] ∧
      numExt α [(x, z)] < numExt α [(z, x)]) →
    ∃ x y u v : α, x ≠ y ∧ u ≠ v ∧
      numExt α [(y, x)] ≤ numExt α [(x, y)] ∧
      numExt α [(v, u)] ≤ numExt α [(y, x)] ∧
      numExt α [(x, y), (u, v)] ≤ numExt α [(y, x)]

variable {α : Type} [Fintype α] [PartialOrder α]

/-- Every extension lies on exactly one side of a comparison. -/
private theorem split_count {x y : α} (h : x ≠ y) :
    numExt α [] = numExt α [(x, y)] + numExt α [(y, x)] := by
  classical
  let L := {σ : α ≃ Fin (Fintype.card α) // ∀ a b, a < b → σ a < σ b}
  let before (σ : L) := σ.val x < σ.val y
  have oriented (a b : α) : numExt α [(a,b)] = Nat.card {σ : L // σ.val a < σ.val b} := by
    unfold numExt
    apply Nat.card_congr
    refine (Equiv.subtypeEquivRight ?_).trans (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun σ : α ≃ Fin (Fintype.card α) => ∀ i j, i < j → σ i < σ j)
      (fun σ => σ a < σ b)).symm
    intro σ
    simp
  have base : numExt α [] = Nat.card L := by
    unfold numExt
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (by intro σ; simp)
  have backwards : Nat.card {σ : L // σ.val y < σ.val x} = Nat.card {σ : L // ¬ before σ} := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro σ
    exact ⟨fun ht => not_lt_of_gt ht, fun hn => lt_of_le_of_ne (le_of_not_gt hn)
      (fun he => h (σ.val.injective he.symm))⟩
  rw [base, oriented, oriented, backwards, ← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl before).symm

/-- Inclusion of the sets of extensions gives a count inequality. -/
private theorem count_le {s t : List (α × α)}
    (h : ∀ σ : α ≃ Fin (Fintype.card α),
      (∀ c ∈ s, σ c.1 < σ c.2) → ∀ c ∈ t, σ c.1 < σ c.2) :
    numExt α s ≤ numExt α t := by
  unfold numExt
  exact Nat.card_le_card_of_injective
    (fun e => ⟨e.val, e.property.1, h e.val e.property.2⟩)
    (fun _ _ he => Subtype.ext (Subtype.mk.inj he))

private theorem first_bound (p q : α × α) : numExt α [p,q] ≤ numExt α [p] := by
  apply count_le
  intro σ h
  simpa using h p (by simp)

private theorem second_bound (p q : α × α) : numExt α [p,q] ≤ numExt α [q] := by
  apply count_le
  intro σ h
  simpa using h q (by simp)

private theorem chain_bound (x y z : α) :
    numExt α [(x,y),(y,z)] ≤ numExt α [(x,z)] := by
  apply count_le
  intro σ h
  simpa using lt_trans (h (x,y) (by simp)) (h (y,z) (by simp))

/-- The smaller first branch is automatic. Only the two children of the
larger branch need separate upper bounds. -/
private theorem four_outcomes {x y u v : α} (hxy : x ≠ y)
    (hmajor : numExt α [(y,x)] ≤ numExt α [(x,y)])
    (hf : numExt α [(x,y),(u,v)] ≤ numExt α [(y,x)])
    (hr : numExt α [(x,y),(v,u)] ≤ numExt α [(y,x)]) :
    ∀ p ∈ [(x,y),(y,x)], ∀ q ∈ [(u,v),(v,u)],
      numExt α [] ≥ numExt α [p] + numExt α [p,q] := by
  intro p hp q hq
  have total := split_count hxy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl
  · rcases hq with rfl | rfl <;> omega
  · have := first_bound (y,x) q
    omega

private theorem from_triangle {x y z : α}
    (hxy : numExt α [(y,x)] < numExt α [(x,y)])
    (hyz : numExt α [(z,y)] < numExt α [(y,z)])
    (hnext : numExt α [(z,y)] ≤ numExt α [(y,x)])
    (hprev : numExt α [(x,z)] ≤ numExt α [(y,x)]) :
    ∃ a b c d : α, a ≠ b ∧ c ≠ d ∧
      ∀ p ∈ [(a,b),(b,a)], ∀ q ∈ [(c,d),(d,c)],
        numExt α [] ≥ numExt α [p] + numExt α [p,q] := by
  have hne : x ≠ y := by rintro rfl; exact (lt_irrefl _ hxy)
  have hne' : y ≠ z := by rintro rfl; exact (lt_irrefl _ hyz)
  exact ⟨x, y, y, z, hne, hne', four_outcomes hne hxy.le
    ((chain_bound x y z).trans hprev) ((second_bound (x,y) (z,y)).trans hnext)⟩

private theorem from_balance (hs : H1) {x y : α} (hxy : x ≠ y)
    (hmajor : numExt α [(y,x)] ≤ numExt α [(x,y)])
    (hbal : 8 * numExt α [] ≤ 19 * numExt α [(y,x)]) :
    ∃ u v : α, u ≠ v ∧
      ∀ p ∈ [(x,y),(y,x)], ∀ q ∈ [(u,v),(v,u)],
        numExt α [] ≥ numExt α [p] + numExt α [p,q] := by
  have total := split_count hxy
  by_cases hn : 2 ≤ numExt α [(x,y)]
  · obtain ⟨u,v,huv,hf,hr⟩ := hs α x y hn
    exact ⟨u,v,huv,four_outcomes hxy hmajor (by omega) (by omega)⟩
  · have heq : numExt α [(x,y)] ≤ numExt α [(y,x)] := by omega
    exact ⟨x,y,hxy,four_outcomes hxy hmajor ((first_bound _ _).trans heq)
      ((first_bound _ _).trans heq)⟩

theorem main : H1 → H2 → type_of% @OMA.S_wp_gold_partition_conjecture.main := by
  classical
  intro hs hard α _ _ hnc
  by_cases high : ∃ x y : α, x ≠ y ∧
      8 * numExt α [] ≤ 19 * min (numExt α [(x,y)]) (numExt α [(y,x)])
  · obtain ⟨x,y,hxy,h⟩ := high
    rcases le_total (numExt α [(y,x)]) (numExt α [(x,y)]) with hm | hm
    · obtain ⟨u,v,hu,hq⟩ := from_balance hs hxy hm (by simpa [min_eq_right hm] using h)
      exact ⟨x,y,u,v,hxy,hu,hq⟩
    · obtain ⟨u,v,hu,hq⟩ := from_balance hs hxy.symm hm (by simpa [min_eq_left hm] using h)
      exact ⟨y,x,u,v,hxy.symm,hu,hq⟩
  by_cases cycle : ∃ x y z : α,
      numExt α [(y,x)] < numExt α [(x,y)] ∧ numExt α [(z,y)] < numExt α [(y,z)] ∧
      numExt α [(x,z)] < numExt α [(z,x)]
  · obtain ⟨x,y,z,ha,hb,hc⟩ := cycle
    by_cases hab : numExt α [(z,y)] ≤ numExt α [(y,x)]
    · by_cases hac : numExt α [(x,z)] ≤ numExt α [(y,x)]
      · exact from_triangle ha hb hab hac
      · exact from_triangle hc ha (by omega) (by omega)
    · by_cases hbc : numExt α [(x,z)] ≤ numExt α [(z,y)]
      · exact from_triangle hb hc hbc (by omega)
      · exact from_triangle hc ha (by omega) (by omega)
  obtain ⟨x,y,u,v,hxy,huv,hm,hr,hf⟩ := hard α hnc
    (fun x y hxy => lt_of_not_ge (fun h => high ⟨x,y,hxy,h⟩)) cycle
  exact ⟨x,y,u,v,hxy,huv,four_outcomes hxy hm hf ((second_bound (x,y) (v,u)).trans hr)⟩

end OMA.R_wp_gold_partition_conjecture_R1
