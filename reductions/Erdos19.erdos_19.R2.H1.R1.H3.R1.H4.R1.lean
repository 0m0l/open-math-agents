import OMAReductions.R_Erdos19_erdos_19_R2_H1_R1_H3_R1

namespace OMA.R_Erdos19_erdos_19_R2_H1_R1_H3_R1_H4_R1

open Finset

def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))) (b : Finset (Fin n)),
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (L.filter (fun a => 3 ≤ a.card)).card = 5 →
  b ∈ L → 3 ≤ b.card → (∀ a ∈ L, 3 ≤ a.card → a.card ≤ b.card) →
  b.card < n - b.card + 5 →
  n ≤ 28 → n - b.card < 13 →
  (n, b.card) ∈ [(19,11),(20,8),(20,9),(20,10),(20,11),(20,12),(21,9)] →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

def H2 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))) (b : Finset (Fin n)),
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (L.filter (fun a => 3 ≤ a.card)).card = 5 →
  b ∈ L → 3 ≤ b.card → (∀ a ∈ L, 3 ≤ a.card → a.card ≤ b.card) →
  b.card < n - b.card + 5 →
  n ≤ 28 → n - b.card < 13 →
  (n, b.card) ∈ [(21,10),(21,11),(21,12),(22,10),(22,11),(22,12),(22,13)] →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

def H3 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))) (b : Finset (Fin n)),
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (L.filter (fun a => 3 ≤ a.card)).card = 5 →
  b ∈ L → 3 ≤ b.card → (∀ a ∈ L, 3 ≤ a.card → a.card ≤ b.card) →
  b.card < n - b.card + 5 →
  n ≤ 28 → n - b.card < 13 →
  (n, b.card) ∈ [(23,11),(23,12),(23,13),(24,12),(24,13),(24,14)] →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

def H4 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))) (b : Finset (Fin n)),
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (L.filter (fun a => 3 ≤ a.card)).card = 5 →
  b ∈ L → 3 ≤ b.card → (∀ a ∈ L, 3 ≤ a.card → a.card ≤ b.card) →
  b.card < n - b.card + 5 →
  n ≤ 28 → n - b.card < 13 →
  (n, b.card) ∈ [(25,13),(25,14),(26,14),(26,15),(27,15),(28,16)] →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H1_R1_H3_R1.H4 := by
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

end OMA.R_Erdos19_erdos_19_R2_H1_R1_H3_R1_H4_R1
