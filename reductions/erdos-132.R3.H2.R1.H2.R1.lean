import OMAReductions.R_erdos_132_R3_H2_R1

-- Credit: @NONO6202
-- Fixed-M specialization of the chain and circle deletion argument.
-- https://github.com/NONO6202/open-math-agents/blob/9c3b55f4c31e9da13c7b161b70fe128e67817677/power.pdf
namespace OMA.R_erdos_132_R3_H2_R1_H2_R1
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open Filter
open scoped Classical

/-- Extract a positive-density convex chain. A narrow forward sector gives
at most two points of the chain at any prescribed distance from a pin. -/
def H1 : Prop :=
  ∀ M : ℕ, ∃ C : ℕ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (A : Finset (EuclideanSpace ℝ (Fin 2))) (D r : ℝ),
    A.card = n → (∃ a ∈ A, ∃ b ∈ A, dist a b = D) →
    (∀ p ∈ A, ∀ q ∈ A, dist p q ≤ D) →
    D/2 < r → A.card < pairMultiplicity A r → (rareDistances A).card < M →
    (A.offDiag.image (fun p => dist p.1 p.2)).card ≤ n ∧
    ∃ P ⊆ A, n ≤ C * P.card ∧
      (∀ x ∈ P, x ∉ convexHull ℝ (↑(P.erase x) : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∀ x ∈ P, ∀ d : ℝ, (P.filter (fun y => dist x y = d)).card ≤ 2)

/-- Delete a vanishing fraction so circle occupancies are at most n^(10/13).
The exponent lies strictly between 3/4 and 15/19. -/
def H2 : Prop :=
  ∀ M L : ℕ, ∀ᶠ n : ℕ in atTop, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
    A.card = n → (rareDistances A).card < M →
    ∃ E ⊆ A, L * E.card ≤ n ∧
      ∀ z : EuclideanSpace ℝ (Fin 2), ∀ d : ℝ,
        ((A \ E).filter (fun y => dist z y = d)).card ^ 13 ≤ n ^ 10

/-- The triple matching and motion energy estimate on a cleaned set.
Here n is just a distance budget. No rarity or diameter assumptions. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ᶠ n : ℕ in atTop, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
    P.card ≤ n → (P.offDiag.image (fun p => dist p.1 p.2)).card ≤ n →
    (∀ x ∈ P, x ∉ convexHull ℝ (↑(P.erase x) : Set (EuclideanSpace ℝ (Fin 2)))) →
    (∀ x ∈ P, ∀ d : ℝ, (P.filter (fun y => dist x y = d)).card ≤ 2) →
    (∀ z : EuclideanSpace ℝ (Fin 2), ∀ d : ℝ,
      (P.filter (fun y => dist z y = d)).card ^ 13 ≤ n ^ 10) →
    P.card ^ 19 ≤ B * n ^ 18

theorem main : H1 → H2 → H3 → OMA.R_erdos_132_R3_H2_R1.H2 := by
  intro extract prune energy M
  obtain ⟨C, _, hC⟩ := extract M
  obtain ⟨B, hB⟩ := energy
  filter_upwards [hC, prune M (2*C), hB, eventually_gt_atTop ((2*C)^19 * B)]
    with n layer remove bound large
  intro A D r size diam upper long rich
  by_contra! few
  obtain ⟨budget, P, sub, dense, extreme, pinned⟩ :=
    layer A D r size diam upper long rich few
  obtain ⟨E, _, small, circles⟩ := remove A size few
  let Q := P \ E
  have qp : Q ⊆ P := Finset.sdiff_subset
  have qa := Finset.Subset.trans qp sub
  have clean : Q ⊆ A \ E := by
    intro y hy
    exact Finset.mem_sdiff.mpr ⟨qa hy, (Finset.mem_sdiff.mp hy).2⟩
  have density : n ≤ 2*C*Q.card := by
    have h : P.card ≤ Q.card + E.card := by
      have hp : P ⊆ Q ∪ E := by
        intro x hx
        by_cases he : x ∈ E
        · exact Finset.mem_union_right _ he
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, he⟩)
      exact (Finset.card_le_card hp).trans (Finset.card_union_le _ _)
    nlinarith [Nat.mul_le_mul_left C h]
  have qbound : Q.card ^ 19 ≤ B * n ^ 18 := by
    apply bound Q ((Finset.card_le_card qa).trans_eq size)
    · refine le_trans (Finset.card_le_card (Finset.image_subset_image ?_)) budget
      intro p hp
      obtain ⟨hx, hy, ne⟩ := Finset.mem_offDiag.mp hp
      exact Finset.mem_offDiag.mpr ⟨qa hx, qa hy, ne⟩
    · intro x hx h
      apply extreme x (qp hx)
      apply convexHull_mono (𝕜 := ℝ) _ h
      intro y hy
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, qp (Finset.mem_erase.mp hy).2⟩
    · intro x hx d
      exact (Finset.card_le_card (Finset.filter_subset_filter _ qp)).trans (pinned x (qp hx) d)
    · intro z d
      exact (Nat.pow_le_pow_left (Finset.card_le_card
        (Finset.filter_subset_filter _ clean)) 13).trans (circles z d)
  have pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) large
  have bad : n * n^18 ≤ (2*C)^19 * B * n^18 := by
    calc
      _ = n^19 := by ring
      _ ≤ (2*C*Q.card)^19 := Nat.pow_le_pow_left density _
      _ = (2*C)^19 * Q.card^19 := by rw [mul_pow]
      _ ≤ (2*C)^19 * (B*n^18) := Nat.mul_le_mul_left _ qbound
      _ = _ := by rw [mul_assoc]
  exact (not_lt_of_ge bad) (Nat.mul_lt_mul_of_pos_right large (pow_pos pos _))

end OMA.R_erdos_132_R3_H2_R1_H2_R1
