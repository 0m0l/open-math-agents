import OMAReductions.R_Erdos19_erdos_19_R2_H1_R1_H3_R1

namespace OMA.R_Erdos19_erdos_19_R2_H1_R1_H3_R1_H1_R1

open Finset

def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))) (b : Finset (Fin n)),
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (L.filter (fun a => 3 ≤ a.card)).card = 5 →
  b ∈ L → 3 ≤ b.card → (∀ a ∈ L, 3 ≤ a.card → a.card ≤ b.card) →
  b.card < n - b.card + 5 →
  n ≤ 28 → n - b.card < 13 →
  (n, b.card) ∈ [(3,3),(4,3),(4,4),(5,3),(5,4),(6,3),(6,4)] →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))) (b : Finset (Fin n)),
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (L.filter (fun a => 3 ≤ a.card)).card = 5 →
  b ∈ L → 3 ≤ b.card → (∀ a ∈ L, 3 ≤ a.card → a.card ≤ b.card) →
  b.card < n - b.card + 5 →
  n ≤ 28 → n - b.card < 13 →
  (n, b.card) ∈ [(6,5),(7,3),(7,4),(7,5),(8,3),(8,4),(8,5)] →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

def H3 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))) (b : Finset (Fin n)),
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (L.filter (fun a => 3 ≤ a.card)).card = 5 →
  b ∈ L → 3 ≤ b.card → (∀ a ∈ L, 3 ≤ a.card → a.card ≤ b.card) →
  b.card < n - b.card + 5 →
  n ≤ 28 → n - b.card < 13 →
  (n, b.card) ∈ [(8,6),(9,3),(9,4),(9,5),(9,6),(10,3)] →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

def H4 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))) (b : Finset (Fin n)),
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (L.filter (fun a => 3 ≤ a.card)).card = 5 →
  b ∈ L → 3 ≤ b.card → (∀ a ∈ L, 3 ≤ a.card → a.card ≤ b.card) →
  b.card < n - b.card + 5 →
  n ≤ 28 → n - b.card < 13 →
  (n, b.card) ∈ [(10,4),(10,5),(10,6),(10,7),(11,3),(11,4)] →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H1_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 n L b hs hlin hcov hk hb hb3 hmax hdef hn hd hcset
  simp at hcset
  have hm := hcset
  rcases hm with hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase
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

end OMA.R_Erdos19_erdos_19_R2_H1_R1_H3_R1_H1_R1
