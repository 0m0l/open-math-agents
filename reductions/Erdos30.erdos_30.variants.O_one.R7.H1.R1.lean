import OMAReductions.R_Erdos30_erdos_30_variants_O_one_R7

namespace OMA.R_Erdos30_erdos_30_variants_O_one_R7_H1_R1

open RuzsaGap

/-- Every complete period covers all exponent classes. -/
def H1 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (g : (ZMod p)ˣ) (a : ℕ),
    p - 1 ≤ (((Finset.Ico a (a + (p - 1) * p)).filter fun x : ℕ => (x : ZMod p) = (g : ZMod p) ^ (x % (p - 1)))).card

theorem full_period : H1 := by
  intro p hp g a
  have hs : Finset.range (p - 1) ⊆
      (((Finset.Ico a (a + (p - 1) * p)).filter fun x : ℕ => (x : ZMod p) = (g : ZMod p) ^ (x % (p - 1)))).image (fun x => x % (p - 1)) := by
    intro k hk
    obtain ⟨x, hl, hr, he, hx⟩ := exists_point hp g a k (Finset.mem_range.mp hk)
    exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨hl, hr⟩, by rw [he, hx]⟩, he⟩
  simpa using (Finset.card_le_card hs).trans Finset.card_image_le

/-- Sparse interval problem for modular exponentials. For p = m + r, the
excess length is (2r-1)m + r(r-1). Allow r + C hits in that interval.
The prime, primitive root and starting position can all vary with m. -/
def H2 : Prop :=
  ∃ d C : ℕ, ∀ m : ℕ, (∀ q : ℕ, q.Prime → q ≤ m → q + d < m) →
    ∃ p : ℕ, p.Prime ∧ m < p ∧ ∃ g : (ZMod p)ˣ, orderOf g = p - 1 ∧
      ∃ a : ℕ, (((Finset.Ico a (a + ((p - 1) * p - m ^ 2))).filter fun x : ℕ => (x : ZMod p) = (g : ZMod p) ^ (x % (p - 1)))).card ≤ p - m + C

/-- Translate the retained part of a period into an initial interval. -/
lemma retained {p : ℕ} (hp : p.Prime) (g : (ZMod p)ˣ) (hg : orderOf g = p - 1)
    (T N : ℕ) (hn : N ≤ (p - 1) * p) :
    (((Finset.Ico T (T + N)).filter fun x : ℕ => (x : ZMod p) = (g : ZMod p) ^ (x % (p - 1)))).card ≤ Erdos30.h N := by
  let P : ℕ → Prop := fun x => (x : ZMod p) = (g : ZMod p) ^ (x % (p - 1))
  let A : Finset ℕ := (Finset.Icc 1 N).filter (fun y => P (y + T - 1))
  have hsid : IsSidon (A : Set ℕ) := by
    intro y1 h1 y2 h2 y3 h3 y4 h4 hs
    simp only [A, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc] at h1 h2 h3 h4
    have := sidon_core hp g hg T (x := y1 + T - 1) (y := y3 + T - 1) (u := y2 + T - 1)
      (w := y4 + T - 1) h1.2 h3.2 h2.2 h4.2 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  have hs : ((Finset.Ico T (T + N)).filter fun x : ℕ => (x : ZMod p) = (g : ZMod p) ^ (x % (p - 1))) ⊆ A.image (fun y => y + T - 1) := by
    intro x hx
    obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1
    have he : x + 1 - T + T - 1 = x := by omega
    refine Finset.mem_image.mpr ⟨x + 1 - T, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, he⟩
    rw [he]
    exact (Finset.mem_filter.mp hx).2
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans
    (le_h_of_fits (Finset.filter_subset _ _) hsid))

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_variants_O_one_R7.H1 := by
  rintro hfull ⟨d, C, h⟩
  refine ⟨d, C + 1, ?_⟩
  intro m hm
  obtain ⟨p, hp, hmp, g, hg, a, ha⟩ := h m hm
  have hn : m ^ 2 ≤ (p - 1) * p := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) hmp.le
  let T := a + ((p - 1) * p - m ^ 2)
  have hs : ((Finset.Ico a (a + (p - 1) * p)).filter fun x : ℕ => (x : ZMod p) = (g : ZMod p) ^ (x % (p - 1))) ⊆ ((Finset.Ico a T).filter fun x : ℕ => (x : ZMod p) = (g : ZMod p) ^ (x % (p - 1))) ∪ ((Finset.Ico T (T + m ^ 2)).filter fun x : ℕ => (x : ZMod p) = (g : ZMod p) ^ (x % (p - 1))) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico] at hx ⊢
    unfold T
    by_cases ht : x < a + ((p - 1) * p - m ^ 2)
    · exact Or.inl ⟨⟨hx.1.1, ht⟩, hx.2⟩
    · exact Or.inr ⟨⟨by omega, by omega⟩, hx.2⟩
  have hb := (hfull p hp g a).trans ((Finset.card_le_card hs).trans (Finset.card_union_le _ _))
  have hr := retained hp g hg T (m ^ 2) hn
  change (((Finset.Ico a T).filter fun x : ℕ => (x : ZMod p) = (g : ZMod p) ^ (x % (p - 1)))).card ≤ p - m + C at ha
  omega

end OMA.R_Erdos30_erdos_30_variants_O_one_R7_H1_R1
