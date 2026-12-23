import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3

/-! A fixed anchor has at most two possible apices on each line to another anchor.
A maximal packing of disjoint anchor sets thus turns a heavy common link into
a fan whose four-point witnesses are pairwise disjoint. A second packing
retains distinct side lines in both pencils through the base edge. -/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R2

open EuclideanGeometry Finset
open scoped BigOperators Classical

def H1 : Prop :=
  ∀ (T B A : Finset ℝ²) (W : ℝ² → Finset ℝ²),
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → A ⊆ T \ B →
    (∀ p ∈ A, (W p).card = 4 ∧ ∀ b ∈ W p, b ∈ B ∧
      ∃ d ∈ B, d ≠ b ∧ p ∈ line[ℝ, b, d]) →
    ∃ Q ⊆ A, (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → Disjoint (W p) (W q)) ∧
      A.card ≤ 8 * B.card * Q.card

def H2 : Prop :=
  ∀ (T Q : Finset ℝ²) (v w : ℝ²), NonCollinearFor 5 (T : Set ℝ²) → Q ⊆ T →
    ∃ R ⊆ Q, (∀ p ∈ R, ∀ q ∈ R, p ≠ q →
      line[ℝ,v,p] ≠ line[ℝ,v,q] ∧ line[ℝ,w,p] ≠ line[ℝ,w,q]) ∧ Q.card ≤ 8 * R.card

def H3 : Prop :=
  ∀ c C : ℕ, 25 ≤ c →
    ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) →
      B ⊆ T → B.card ^ 2 ≤ C * T.card →
      K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
      ∀ W : ℝ² → Finset ℝ²,
        (∀ p ∈ T \ B, (W p).card = 4 ∧ ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
          W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
          line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) →
        let Δ := ((T \ B).powersetCard 3).filter (fun s : Finset ℝ² =>
          ¬ Collinear ℝ (s : Set ℝ²) ∧
          ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
            line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
            (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
              p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))
        ∀ v ∈ T \ B, 3 * T.card ^ 2 ≤ c * (Δ.filter (fun s => v ∈ s)).card →
        2 * ((T \ B).filter (fun p => p ≠ v ∧
          line[ℝ, v, p] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card ≤ T.card →
        ∀ w ∈ T \ B, w ≠ v →
        line[ℝ, v, w] ∈ linesWithPointsFor 4 (T : Set ℝ²) →
        (∀ a ∈ B, a ∉ line[ℝ, v, w]) →
        Disjoint (W v) (W w) →
        (W v ∪ W w).card = 8 →
        let A := (T \ B).filter (fun u =>
          u ≠ v ∧ u ≠ w ∧ ({v, w, u} : Finset ℝ²) ∈ Δ)
        12 * T.card ≤ c * A.card →
        ∀ Q ⊆ A, (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → Disjoint (W p) (W q)) →
          A.card ≤ 8 * B.card * Q.card →
          ∀ R ⊆ Q, (∀ p ∈ R, ∀ q ∈ R, p ≠ q →
            line[ℝ,v,p] ≠ line[ℝ,v,q] ∧ line[ℝ,w,p] ≠ line[ℝ,w,q]) →
            Q.card ≤ 8 * R.card →
          c ^ 2 * ∑ u ∈ T \ B, (Δ.filter (fun s => u ∈ s)).card ^ 2 < 9 * T.card ^ 5

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3.H3 := by
  intro pack pencils fan c C hc
  obtain ⟨K, N, hn⟩ := fan c C hc
  refine ⟨K, N, ?_⟩
  intro T B hN hcol hBT hB2 hord W hW Δ v hv hdeg hnb w hw hwv hline havo hdis hcard hcodeg
  let A := (T \ B).filter (fun u => u ≠ v ∧ u ≠ w ∧ ({v,w,u} : Finset ℝ²) ∈ Δ)
  have hAT : A ⊆ T \ B := Finset.filter_subset _ _
  have hproper : ∀ p ∈ A, (W p).card = 4 ∧ ∀ b ∈ W p, b ∈ B ∧
      ∃ d ∈ B, d ≠ b ∧ p ∈ line[ℝ, b, d] := by
    intro p hp
    obtain ⟨h4, a, ha, b, hb, x, hx, y, hy, he, hab, hxy, _, hpab, hpxy⟩ := hW p (hAT hp)
    refine ⟨h4, ?_⟩
    intro z hz
    rw [he] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨ha, b, hb, Ne.symm hab, hpab⟩
    · exact ⟨hb, a, ha, hab, by rwa [AffineSubspace.affineSpan_pair_comm]⟩
    · exact ⟨hx, y, hy, Ne.symm hxy, hpxy⟩
    · exact ⟨hy, x, hx, hxy, by rwa [AffineSubspace.affineSpan_pair_comm]⟩
  obtain ⟨Q, hQA, hd, hsize⟩ := pack T B A W hcol hBT hAT hproper
  have hQT : Q ⊆ T := fun p hp => (Finset.mem_sdiff.mp (hAT (hQA hp))).1
  obtain ⟨R, hRQ, hrays, hr⟩ := pencils T Q v w hcol hQT
  exact hn T B hN hcol hBT hB2 hord W hW v hv hdeg hnb w hw hwv hline havo hdis hcard
    hcodeg Q hQA hd hsize R hRQ hrays hr

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R2
