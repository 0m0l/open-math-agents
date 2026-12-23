import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H1_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H2.R1.H1.R1.H2.R1`

Clean 4-way greedy minimal-odd-cycle split (`r_o = 0`, `r_o = 1` with `L_1 = 11`,
`r_o = 1` with `L_1 >= 13`, and `r_o >= 2`) of `NoDenseFree33`:
every `C_9`-free simple graph `G` on `Fin 33` with independence number `alpha(G) <= 13`
satisfies `sum_v deg_G(v) <= 350` (`e(G) <= 175`).
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H1_R1_H2_R1

open SimpleGraph
open Classical

/-- Case `r_o = 0`: `G` has no odd cycle of length `>= 9` and `alpha(G) <= 13`. -/
def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 33),
    (∀ c : ℕ, 9 ≤ c → Odd c → ¬ (cycleGraph c ⊑ G)) →
    (∀ S : Finset (Fin 33), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ 13) →
    ∑ v : Fin 33, (Finset.univ.filter (G.Adj v)).card ≤ 350

/-- Case `r_o = 1`, `L_1 = 11`: `G` is `C_9`-free with `alpha(G) <= 13`, contains a `C_11`,
and removing `V(C_11)` leaves no odd cycle of length `>= 11`. -/
def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 33),
    ¬ (cycleGraph 9 ⊑ G) →
    (∀ S : Finset (Fin 33), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ 13) →
    ∀ f : Copy (cycleGraph 11) G,
      (∀ c : ℕ, 11 ≤ c → Odd c → ¬ (cycleGraph c ⊑ G.induce (Set.range f)ᶜ)) →
      ∑ v : Fin 33, (Finset.univ.filter (G.Adj v)).card ≤ 350

/-- Case `r_o = 1`, `L_1 >= 13`: `G` has a minimal odd cycle `O_1` of length `L >= 13`
(no odd cycle of length in `[9, L)`), `alpha(G) <= 13`, and `G \ O_1` has no odd cycle `>= 11`. -/
def H3 : Prop :=
  ∀ G : SimpleGraph (Fin 33),
    (∀ S : Finset (Fin 33), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ 13) →
    ∀ L : ℕ, 13 ≤ L → Odd L →
    (∀ c : ℕ, 9 ≤ c → c < L → Odd c → ¬ (cycleGraph c ⊑ G)) →
    ∀ f : Copy (cycleGraph L) G,
      (∀ c : ℕ, 11 ≤ c → Odd c → ¬ (cycleGraph c ⊑ G.induce (Set.range f)ᶜ)) →
      ∑ v : Fin 33, (Finset.univ.filter (G.Adj v)).card ≤ 350

/-- Case `r_o >= 2`: `G` has two vertex-disjoint minimal odd cycles `O_1` (length `L_1 >= 11`)
and `O_2` (length `L_2 >= L_1`, minimal in `G \ O_1`), with `alpha(G) <= 13`. -/
def H4 : Prop :=
  ∀ G : SimpleGraph (Fin 33),
    (∀ S : Finset (Fin 33), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ 13) →
    ∀ L1 L2 : ℕ, 11 ≤ L1 → L1 ≤ L2 → Odd L1 → Odd L2 →
    (∀ c : ℕ, 9 ≤ c → c < L1 → Odd c → ¬ (cycleGraph c ⊑ G)) →
    ∀ f1 : Copy (cycleGraph L1) G,
      (∀ c : ℕ, 9 ≤ c → c < L2 → Odd c → ¬ (cycleGraph c ⊑ G.induce (Set.range f1)ᶜ)) →
      Copy (cycleGraph L2) (G.induce (Set.range f1)ᶜ) →
      ∑ v : Fin 33, (Finset.univ.filter (G.Adj v)).card ≤ 350

section Helpers

private lemma copy_induce_to_graph {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Set V} (f : Copy H (G.induce S)) : H ⊑ G := by
  refine ⟨⟨⟨fun x => (f x).1, ?_⟩, ?_⟩⟩
  · intro u v huv
    exact f.toHom.map_rel huv
  · intro u v huv
    exact f.injective (Subtype.ext huv)

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 G hC9 hAlpha
  by_cases hEx1 : ∃ L : ℕ, 11 ≤ L ∧ Odd L ∧ cycleGraph L ⊑ G
  · have hSpec1 := Nat.find_spec hEx1
    have hMin1_raw : ∀ c : ℕ, c < Nat.find hEx1 → ¬ (11 ≤ c ∧ Odd c ∧ cycleGraph c ⊑ G) :=
      fun c hc => Nat.find_min hEx1 hc
    generalize Nat.find hEx1 = L1 at hSpec1 hMin1_raw
    have hL1_ge : 11 ≤ L1 := hSpec1.1
    have hL1_odd : Odd L1 := hSpec1.2.1
    obtain ⟨f1⟩ := hSpec1.2.2
    have hMin1 : ∀ c : ℕ, 9 ≤ c → c < L1 → Odd c → ¬ (cycleGraph c ⊑ G) := by
      intro c hc9 hcLt hcOdd hcCopy
      by_cases hc11 : 11 ≤ c
      · exact hMin1_raw c hcLt ⟨hc11, hcOdd, hcCopy⟩
      · have hcEq : c = 9 := by
          rcases hcOdd with ⟨m, hm⟩
          omega
        subst hcEq
        exact hC9 hcCopy
    by_cases hEx2 : ∃ L : ℕ, 11 ≤ L ∧ Odd L ∧ cycleGraph L ⊑ G.induce (Set.range f1)ᶜ
    · have hSpec2 := Nat.find_spec hEx2
      have hMin2_raw : ∀ c : ℕ, c < Nat.find hEx2 →
          ¬ (11 ≤ c ∧ Odd c ∧ cycleGraph c ⊑ G.induce (Set.range f1)ᶜ) :=
        fun c hc => Nat.find_min hEx2 hc
      generalize Nat.find hEx2 = L2 at hSpec2 hMin2_raw
      have hL2_ge : 11 ≤ L2 := hSpec2.1
      have hL2_odd : Odd L2 := hSpec2.2.1
      obtain ⟨f2⟩ := hSpec2.2.2
      have hL1_le_L2 : L1 ≤ L2 := by
        by_contra hNotLe
        have hGt : L2 < L1 := Nat.lt_of_not_ge hNotLe
        exact hMin1 L2 (by omega) hGt hL2_odd (copy_induce_to_graph f2)
      have hMin2 : ∀ c : ℕ, 9 ≤ c → c < L2 → Odd c → ¬ (cycleGraph c ⊑ G.induce (Set.range f1)ᶜ) := by
        intro c hc9 hcLt hcOdd hcCopy
        by_cases hc11 : 11 ≤ c
        · exact hMin2_raw c hcLt ⟨hc11, hcOdd, hcCopy⟩
        · have hcEq : c = 9 := by
            rcases hcOdd with ⟨m, hm⟩
            omega
          subst hcEq
          obtain ⟨fc⟩ := hcCopy
          exact hC9 (copy_induce_to_graph fc)
      exact h4 G hAlpha L1 L2 hL1_ge hL1_le_L2 hL1_odd hL2_odd hMin1 f1 hMin2 f2
    · have hNo2 : ∀ c : ℕ, 11 ≤ c → Odd c → ¬ (cycleGraph c ⊑ G.induce (Set.range f1)ᶜ) := by
        intro c hc11 hcOdd hcCopy
        exact hEx2 ⟨c, hc11, hcOdd, hcCopy⟩
      by_cases hEq11 : L1 = 11
      · subst hEq11
        exact h2 G hC9 hAlpha f1 hNo2
      · have hL1_13 : 13 ≤ L1 := by
          rcases hL1_odd with ⟨m, hm⟩
          omega
        exact h3 G hAlpha L1 hL1_13 hL1_odd hMin1 f1 hNo2
  · apply h1 G _ hAlpha
    intro c hc9 hcOdd hcCopy
    by_cases hc11 : 11 ≤ c
    · exact hEx1 ⟨c, hc11, hcOdd, hcCopy⟩
    · have hcEq : c = 9 := by
        rcases hcOdd with ⟨m, hm⟩
        omega
      subst hcEq
      exact hC9 hcCopy

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H1_R1_H2_R1
