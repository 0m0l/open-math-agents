import OMAReductions.R_Erdos32_erdos_32_R3

namespace OMA.R_Erdos32_erdos_32_R3_H2_R1

open Filter Asymptotics
open scoped Classical

/-- Diagonal compactness for binary sequences. Each prefix of the limit
occurs at arbitrarily late stages, by repeated infinite pigeonhole. -/
def H1 : Prop :=
  ∀ S : ℕ → Finset ℕ, ∃ A : Set ℕ, ∀ N : ℕ, ∃ m ≥ N,
    ∀ a ≤ N, a ∈ A ↔ a ∈ S m

/-- Finite approximate covers. The same budget controls all initial
segments, but different horizons need not give compatible choices.
E records the even integers left uncovered by the finite shifts. -/
def H2 : Prop :=
  ∃ b : ℕ → ℕ, (fun N : ℕ => (b N : ℝ)) =o[atTop] (fun N : ℕ => (Real.log N)^2) ∧
    ∀ m : ℕ, ∃ S E : Finset ℕ,
      (∀ a ∈ S, 1 ≤ a) ∧
      (∀ n : ℕ, 4 ≤ n → n ≤ m → Even n → n ∈ E ∨
        ∃ p, p.Prime ∧ ∃ a ∈ S, n = p + a) ∧
      ∀ N : ℕ, N ≤ m →
        (S.filter (· ≤ N)).card + (E.filter (· ≤ N + 2)).card ≤ b N

theorem main : H1 → H2 → OMA.R_Erdos32_erdos_32_R3.H2 := by
  classical
  rintro compact ⟨b, hb, h⟩
  choose S E hpos hcov hsize using h
  let T := fun m : ℕ => S m ∪ ((E m).filter (4 ≤ ·)).image (fun n => n - 2)
  obtain ⟨A, hA⟩ := compact T
  refine ⟨A, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨m, _, hm⟩ := hA a
    rcases Finset.mem_union.mp ((hm a le_rfl).mp ha) with hs | he
    · exact hpos m a hs
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp he
      have := (Finset.mem_filter.mp hn).2
      omega
  · refine eventually_atTop.mpr ⟨4, fun n hn hen => ?_⟩
    obtain ⟨m, hmn, hm⟩ := hA n
    rcases hcov m n hn hmn hen with he | ⟨p, hp, a, ha, eq⟩
    · refine ⟨2, Nat.prime_two, n - 2, (hm _ (by omega)).mpr ?_, by omega⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨n, Finset.mem_filter.mpr ⟨he, hn⟩, rfl⟩)
    · exact ⟨p, hp, a, (hm a (by omega)).mpr (Finset.mem_union_left _ ha), eq⟩
  · apply IsLittleO.of_bound
    intro c hc
    filter_upwards [hb.bound hc] with N hN
    obtain ⟨m, hmn, hm⟩ := hA N
    let U := (S m).filter (· ≤ N)
    let V := (E m).filter (· ≤ N + 2)
    have sub : ((Finset.Icc 1 N).filter (· ∈ A)) ⊆ U ∪ V.image (fun n => n - 2) := by
      intro a ha
      obtain ⟨hi, ha⟩ := Finset.mem_filter.mp ha
      have hle := (Finset.mem_Icc.mp hi).2
      rcases Finset.mem_union.mp ((hm a hle).mp ha) with hs | he
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, hle⟩)
      · obtain ⟨n, hn, eq⟩ := Finset.mem_image.mp he
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨n, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, by omega⟩, eq⟩)
    have bound : ((Finset.Icc 1 N).filter (· ∈ A)).card ≤ b N :=
      (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
        ((Nat.add_le_add_left Finset.card_image_le U.card).trans (hsize m N hmn)))
    simp only [Real.norm_of_nonneg (Nat.cast_nonneg _)] at hN ⊢
    exact le_trans (Nat.cast_le.mpr bound) hN

end OMA.R_Erdos32_erdos_32_R3_H2_R1
