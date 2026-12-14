import OMAReductions.R_Erdos19_erdos_19_R2_H1_R1

namespace OMA.R_Erdos19_erdos_19_R2_H1_R1_H2_R1

open Finset

def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))) (b : Finset (Fin n)),
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (L.filter (fun a => 3 ≤ a.card)).card = 4 →
  b ∈ L → 3 ≤ b.card → (∀ a ∈ L, 3 ≤ a.card → a.card ≤ b.card) →
  b.card < n - b.card + 4 →
  n ≤ 23 → n - b.card < 11 →
  (n, b.card) ∈ [(3,3),(4,3),(5,3),(5,4),(6,3),(6,4),(7,3),(7,4),(7,5),(8,3),(8,4),(8,5),(9,3),(9,4),(9,5),(9,6),(10,3)] →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))) (b : Finset (Fin n)),
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (L.filter (fun a => 3 ≤ a.card)).card = 4 →
  b ∈ L → 3 ≤ b.card → (∀ a ∈ L, 3 ≤ a.card → a.card ≤ b.card) →
  b.card < n - b.card + 4 →
  n ≤ 23 → n - b.card < 11 →
  (n, b.card) ∈ [(10,4),(10,5),(10,6),(11,3),(11,4),(11,5),(11,6),(11,7),(12,3),(12,4),(12,5),(12,6),(12,7),(13,3),(13,4),(13,5),(13,6)] →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

def H3 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))) (b : Finset (Fin n)),
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (L.filter (fun a => 3 ≤ a.card)).card = 4 →
  b ∈ L → 3 ≤ b.card → (∀ a ∈ L, 3 ≤ a.card → a.card ≤ b.card) →
  b.card < n - b.card + 4 →
  n ≤ 23 → n - b.card < 11 →
  (n, b.card) ∈ [(13,7),(13,8),(14,4),(14,5),(14,6),(14,7),(14,8),(15,5),(15,6),(15,7),(15,8),(15,9),(16,6),(16,7),(16,8),(16,9)] →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

def H4 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))) (b : Finset (Fin n)),
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (L.filter (fun a => 3 ≤ a.card)).card = 4 →
  b ∈ L → 3 ≤ b.card → (∀ a ∈ L, 3 ≤ a.card → a.card ≤ b.card) →
  b.card < n - b.card + 4 →
  n ≤ 23 → n - b.card < 11 →
  (n, b.card) ∈ [(17,7),(17,8),(17,9),(17,10),(18,8),(18,9),(18,10),(19,9),(19,10),(19,11),(20,10),(20,11),(21,11),(21,12),(22,12),(23,13)] →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H1_R1.H2 := by
  intro h1 h2 h3 h4 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd
  have hsle : b.card ≤ n := by
    simpa using Finset.card_le_univ b
  have hnlo : 3 ≤ n := by omega
  have hshi : b.card ≤ 23 := by omega
  have hm : (n, b.card) ∈ [(3,3),(4,3),(5,3),(5,4),(6,3),(6,4),(7,3),(7,4),(7,5),(8,3),(8,4),(8,5),(9,3),(9,4),(9,5),(9,6),(10,3),(10,4),(10,5),(10,6),(11,3),(11,4),(11,5),(11,6),(11,7),(12,3),(12,4),(12,5),(12,6),(12,7),(13,3),(13,4),(13,5),(13,6),(13,7),(13,8),(14,4),(14,5),(14,6),(14,7),(14,8),(15,5),(15,6),(15,7),(15,8),(15,9),(16,6),(16,7),(16,8),(16,9),(17,7),(17,8),(17,9),(17,10),(18,8),(18,9),(18,10),(19,9),(19,10),(19,11),(20,10),(20,11),(21,11),(21,12),(22,12),(23,13)] := by
    interval_cases n <;> interval_cases b.card <;> first | omega | decide
  simp at hm
  rcases hm with hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase
  · obtain ⟨hne, hbs⟩ := hcase
    exact h1 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h1 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h1 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h1 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h1 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h1 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h1 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h1 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h1 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h1 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h1 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h1 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h1 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h1 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h1 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h1 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h1 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h2 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h2 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h2 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h2 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h2 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h2 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h2 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h2 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h2 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h2 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h2 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h2 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h2 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h2 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h2 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h2 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h2 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h3 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h3 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h3 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h3 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h3 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h3 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h3 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h3 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h3 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h3 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h3 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h3 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h3 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h3 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h3 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h3 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h4 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h4 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h4 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h4 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h4 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h4 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h4 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h4 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h4 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h4 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h4 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h4 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h4 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h4 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h4 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])
  · obtain ⟨hne, hbs⟩ := hcase
    exact h4 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd (by simpa [hne, hbs])

end OMA.R_Erdos19_erdos_19_R2_H1_R1_H2_R1
