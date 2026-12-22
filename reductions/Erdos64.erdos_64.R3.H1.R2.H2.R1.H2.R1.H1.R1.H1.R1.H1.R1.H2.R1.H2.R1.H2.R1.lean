import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

namespace OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph

/-- The specified marked subgraph occurs. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),
    G.Reachable a b → G.dist a b = 2 → Fintype.card V ≤ 21 →
    (∀ v, 2 ≤ G.degree v) → (∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) →
    G.degree a ≤ 2 → G.degree b ≤ 2 →
    (∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) →
    (∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False) →
    (¬ (∃ xs : List V, xs.length = 7 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(2,1),(3,0),(4,3),(5,1),(5,4),(6,4)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) →
    (¬ (∃ xs : List V, xs.length = 6 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(2,1),(3,0),(4,1),(4,3),(5,4)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) →
    (¬ (∃ xs : List V, xs.length = 8 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(2,1),(3,0),(4,3),(5,4),(6,4),(7,1),(7,5)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) →
    (∃ xs : List V, xs.length = 10 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(2,1),(3,0),(4,3),(5,4),(6,4),(6,5),(7,1),(8,5),(9,6)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

/-- The specified marked subgraph is absent in the current case. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),
    G.Reachable a b → G.dist a b = 2 → Fintype.card V ≤ 21 →
    (∀ v, 2 ≤ G.degree v) → (∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) →
    G.degree a ≤ 2 → G.degree b ≤ 2 →
    (∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) →
    (∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False) →
    (¬ (∃ xs : List V, xs.length = 7 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(2,1),(3,0),(4,3),(5,1),(5,4),(6,4)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) →
    (¬ (∃ xs : List V, xs.length = 6 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(2,1),(3,0),(4,1),(4,3),(5,4)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) →
    (¬ (∃ xs : List V, xs.length = 8 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(2,1),(3,0),(4,3),(5,4),(6,4),(7,1),(7,5)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) →
    (¬ (∃ xs : List V, xs.length = 10 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(2,1),(3,0),(4,3),(5,4),(6,4),(6,5),(7,1),(8,5),(9,6)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro present absent V _ G _ a b conn distance cap floor ordinary atA atB near independent absent0 absent1 absent2
  by_cases found : (∃ xs : List V, xs.length = 10 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(2,1),(3,0),(4,3),(5,4),(6,4),(6,5),(7,1),(8,5),(9,6)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))
  · exact present V G a b conn distance cap floor ordinary atA atB near independent absent0 absent1 absent2 found
  · exact absent V G a b conn distance cap floor ordinary atA atB near independent absent0 absent1 absent2 found

end OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
