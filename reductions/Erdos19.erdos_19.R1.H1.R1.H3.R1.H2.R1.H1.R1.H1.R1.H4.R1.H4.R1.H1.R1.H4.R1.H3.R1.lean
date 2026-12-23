import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H1.R1.H4.R1.H3.R1` (`n = 13`, `1x5 + exact 2x4-hit share5`, residual `3`-blocks)

Splits `H4.R1.H3` into two disjoint sub-leaves:
- `H1`: exists a `3`-block disjoint from `b_1` hitting one of `b_2, b_3` and avoiding the other (`3hit6only`);
- `H2`: every `3`-block disjoint from `b_1` hits both `b_2` and `b_3` outside `b_2 ∩ b_3` (`3hit68`).
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1

open Finset
open scoped Classical

/-- H1: `3hit6only`, exists a `3`-block disjoint from `b_1` hitting `b_2` and avoiding `b_3`. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  6 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L, ∃ t ∈ L,
    b₁.card = 5 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧ t.card = 3 ∧ b₂ ≠ b₃ ∧
    (b₁ ∩ b₂).Nonempty ∧ (b₁ ∩ b₃).Nonempty ∧ (b₂ ∩ b₃).Nonempty ∧
    Disjoint b₁ (b₂ ∩ b₃) ∧ Disjoint t b₁ ∧ (t ∩ b₂).Nonempty ∧ Disjoint t b₃ ∧
    (∀ s ∈ L, s.card = 3 → (s ∩ (b₁ ∪ b₂ ∪ b₃)).Nonempty) ∧
    (∀ s ∈ L, s.card = 3 → Disjoint s b₁ → Disjoint s (b₂ ∩ b₃)) ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b ≠ b₃ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: `3hit68`, every `3`-block disjoint from `b_1` hits both `b_2` and `b_3` outside `b_2 ∩ b_3`. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  6 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L, ∃ t ∈ L,
    b₁.card = 5 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧ t.card = 3 ∧ b₂ ≠ b₃ ∧
    (b₁ ∩ b₂).Nonempty ∧ (b₁ ∩ b₃).Nonempty ∧ (b₂ ∩ b₃).Nonempty ∧
    Disjoint b₁ (b₂ ∩ b₃) ∧ Disjoint t b₁ ∧
    (∀ s ∈ L, s.card = 3 → Disjoint s b₁ →
      (s ∩ b₂).Nonempty ∧ (s ∩ b₃).Nonempty ∧ Disjoint s (b₂ ∩ b₃)) ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b ≠ b₃ → b.card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1.H3 := by
  intro h1 h2 L L3 hsize hlin hcov hge6 hle13 hLlo hLhi hspec
  obtain ⟨b₁, hb₁L, b₂, hb₂L, b₃, hb₃L, t0, ht0L, hb₁5, hb₂4, hb₃4, ht03, hb23,
    hb12, hb13, hb23i, hdisj1, hdt01, hno1, hno2, hother3⟩ := hspec
  by_cases hc3a : ∃ t ∈ L, t.card = 3 ∧ Disjoint t b₁ ∧ (t ∩ b₂).Nonempty ∧ Disjoint t b₃
  · obtain ⟨t, htL, ht3, hdt1, ht2, hdt3⟩ := hc3a
    exact h1 L hsize hlin hcov hge6 hle13 hLlo hLhi
      ⟨b₁, hb₁L, b₂, hb₂L, b₃, hb₃L, t, htL, hb₁5, hb₂4, hb₃4, ht3, hb23,
        hb12, hb13, hb23i, hdisj1, hdt1, ht2, hdt3, hno1, hno2, hother3⟩
  · by_cases hc3b : ∃ t ∈ L, t.card = 3 ∧ Disjoint t b₁ ∧ (t ∩ b₃).Nonempty ∧ Disjoint t b₂
    · obtain ⟨t, htL, ht3, hdt1, ht3i, hdt2⟩ := hc3b
      have hno1' : ∀ s ∈ L, s.card = 3 → (s ∩ (b₁ ∪ b₃ ∪ b₂)).Nonempty := by
        intro s hsL hs3
        have heq : b₁ ∪ b₃ ∪ b₂ = b₁ ∪ b₂ ∪ b₃ := by
          rw [union_assoc, union_comm b₃ b₂, ← union_assoc]
        rw [heq]; exact hno1 s hsL hs3
      have hno2' : ∀ s ∈ L, s.card = 3 → Disjoint s b₁ → Disjoint s (b₃ ∩ b₂) := by
        intro s hsL hs3 hds1; rw [inter_comm]; exact hno2 s hsL hs3 hds1
      exact h1 L hsize hlin hcov hge6 hle13 hLlo hLhi
        ⟨b₁, hb₁L, b₃, hb₃L, b₂, hb₂L, t, htL, hb₁5, hb₃4, hb₂4, ht3, hb23.symm,
          hb13, hb12, by rw [inter_comm]; exact hb23i, by rw [inter_comm]; exact hdisj1,
          hdt1, ht3i, hdt2, hno1', hno2', fun b hb h1' h3' h2' => hother3 b hb h1' h2' h3'⟩
    · have hall_68 : ∀ s ∈ L, s.card = 3 → Disjoint s b₁ →
          (s ∩ b₂).Nonempty ∧ (s ∩ b₃).Nonempty ∧ Disjoint s (b₂ ∩ b₃) := by
        intro s hsL hs3 hds1
        have h23 : (s ∩ b₂).Nonempty ∨ (s ∩ b₃).Nonempty := by
          obtain ⟨x, hx⟩ := hno1 s hsL hs3
          have hxs := (mem_inter.mp hx).1
          have hxu := (mem_inter.mp hx).2
          simp only [mem_union] at hxu
          rcases hxu with (hx1 | hx2) | hx3
          · exact (disjoint_left.mp hds1 hxs hx1).elim
          · exact Or.inl ⟨x, mem_inter.mpr ⟨hxs, hx2⟩⟩
          · exact Or.inr ⟨x, mem_inter.mpr ⟨hxs, hx3⟩⟩
        have hs2 : (s ∩ b₂).Nonempty := by
          rcases h23 with h | h
          · exact h
          · rw [← not_disjoint_iff_nonempty_inter]
            intro hd; exact hc3b ⟨s, hsL, hs3, hds1, h, hd⟩
        have hs3i : (s ∩ b₃).Nonempty := by
          rcases h23 with h | h
          · rw [← not_disjoint_iff_nonempty_inter]
            intro hd; exact hc3a ⟨s, hsL, hs3, hds1, h, hd⟩
          · exact h
        exact ⟨hs2, hs3i, hno2 s hsL hs3 hds1⟩
      exact h2 L hsize hlin hcov hge6 hle13 hLlo hLhi
        ⟨b₁, hb₁L, b₂, hb₂L, b₃, hb₃L, t0, ht0L, hb₁5, hb₂4, hb₃4, ht03, hb23,
          hb12, hb13, hb23i, hdisj1, hdt01, hall_68, hother3⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1
