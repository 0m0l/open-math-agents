import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4_H2_R3

/-! Split the incidence count according to whether two points share an anchor. -/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R3_H2_R2

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R3_H2_R4 (four_lines_finite)

/-- Count lines with a shared anchor by charging a pair of their points to it.
Each anchor has at most twice the anchor set size in assigned secants. -/
def H1 : Prop :=
  ∀ V B : Finset ℝ², Disjoint V B →
    NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
    ∀ f g : ℝ² → AffineSubspace ℝ ℝ²,
      Set.InjOn f V → Set.InjOn g V → Disjoint (V.image f) (V.image g) →
      (∀ p ∈ V, p ∈ f p ∧ p ∈ g p) →
      (∀ M ∈ V.image f ∪ V.image g, ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ M = line[ℝ, a, b]) →
      let A := (four_lines_finite V).toFinset
      let collision := fun L : AffineSubspace ℝ ℝ² => ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ x ∈ L ∧ y ∈ L ∧
        ∃ a ∈ B, (a ∈ f x ∨ a ∈ g x) ∧ (a ∈ f y ∨ a ∈ g y)
      4 * (A.filter collision).card ≤ 64 * B.card * V.card

/-- Count only four-point lines whose four sets of incident anchors are disjoint. -/
def H2 : Prop :=
  ∀ K d : ℕ, ∃ N : ℕ, ∀ V B : Finset ℝ², N ≤ V.card →
    Disjoint V B → NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
    B.card ^ 2 ≤ K * V.card →
    ∀ f g : ℝ² → AffineSubspace ℝ ℝ²,
      Set.InjOn f V → Set.InjOn g V → Disjoint (V.image f) (V.image g) →
      (∀ p ∈ V, p ∈ f p ∧ p ∈ g p) →
      (∀ M ∈ V.image f ∪ V.image g, ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ M = line[ℝ, a, b]) →
      let A := (four_lines_finite V).toFinset
      let collision := fun L : AffineSubspace ℝ ℝ² => ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ x ∈ L ∧ y ∈ L ∧
        ∃ a ∈ B, (a ∈ f x ∨ a ∈ g x) ∧ (a ∈ f y ∨ a ∈ g y)
      d * 4 * (A.filter (fun L => ¬ collision L)).card < V.card ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R3.H2 := by
  classical
  intro charge clean K d
  obtain ⟨N, hN⟩ := clean K (2*d)
  let c := 128*d
  refine ⟨max N (c^2*K+1), ?_⟩
  intro V B hn hd hnc hb f g hf hg hfg hmem hspan
  have hlarge := (le_max_right N _).trans hn
  have hbsmall : c * B.card < V.card := by
    by_contra! h
    have hs := Nat.mul_le_mul h h
    have ht := Nat.mul_le_mul_left (c^2) hb
    nlinarith only [hs, ht, Nat.mul_le_mul_right V.card hlarge, show 0 < V.card by omega]
  let A := (four_lines_finite V).toFinset
  let collision := fun L : AffineSubspace ℝ ℝ² => ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ x ∈ L ∧ y ∈ L ∧
        ∃ a ∈ B, (a ∈ f x ∨ a ∈ g x) ∧ (a ∈ f y ∨ a ∈ g y)
  have hbad := charge V B hd hnc f g hf hg hfg hmem hspan
  change 4 * (A.filter collision).card ≤ 64 * B.card * V.card at hbad
  have hgood := hN V B ((le_max_left _ _).trans hn) hd hnc hb f g hf hg hfg hmem hspan
  change 2*d*4*(A.filter (fun L => ¬ collision L)).card < V.card^2 at hgood
  have hpart := Finset.card_filter_add_card_filter_not (s := A) collision
  have hpos : 0 < V.card := by omega
  have htotal : d * (4*A.card) < V.card^2 := by
    have h1 := Nat.mul_le_mul_left (2*d) hbad
    have h2 := Nat.mul_lt_mul_of_pos_right hbsmall hpos
    dsimp [c] at h2
    nlinarith only [h1, h2, hgood, congrArg (fun n : ℕ => 8*d*n) hpart]
  by_contra! hall
  have hsum := Finset.sum_le_sum (s := V) hall
  have hcount : (∑ p ∈ V, (A.filter (fun L => p ∈ L)).card) = 4*A.card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    calc
      _ = ∑ L ∈ A, 4 := by
        apply Finset.sum_congr rfl
        intro L hL
        rw [← Finset.card_filter]
        exact OMA.R_Erdos101_erdos_101_R3_H2_R4.four_points ((Set.Finite.mem_toFinset _).mp hL)
      _ = _ := by simp [Nat.mul_comm]
  change (∑ _p ∈ V, V.card) ≤ ∑ p ∈ V, d * (A.filter (fun L => p ∈ L)).card at hsum
  rw [← Finset.mul_sum, hcount] at hsum
  exact (not_lt_of_ge (by simpa [pow_two] using hsum)) htotal

end OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R3_H2_R2
