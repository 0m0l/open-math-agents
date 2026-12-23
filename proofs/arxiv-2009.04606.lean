import OMAStatements.S_arxiv_2009_04606
import Mathlib

namespace OMA.X200904606
open OMA.S_arxiv_2009_04606 SimpleGraph

theorem turCol (n k : ℕ) (hk : 0 < k) : (turanGraph n k).Colorable k :=
  ⟨Coloring.mk (fun v => (⟨v % k, Nat.mod_lt _ hk⟩ : Fin k))
    (fun {v w} hadj heq => (turanGraph_adj.1 hadj) (by simpa using congrArg Fin.val heq))⟩

theorem embed (k : ℕ) (hk : 0 < k) (H : FiniteGraph) (hc : H.2.Colorable k) :
    H.2 ⊑ turanGraph (k * H.1) k := by
  obtain ⟨c⟩ := hc
  refine ⟨⟨⟨fun v => ⟨(c v : ℕ) + k * v, ?_⟩, ?_⟩, ?_⟩⟩
  · have h1 := (c v).2
    have h2 := v.2
    nlinarith
  · intro v w hvw
    rw [turanGraph_adj]
    show ((c v : ℕ) + k * v) % k ≠ ((c w : ℕ) + k * w) % k
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (c v).2,
      Nat.mod_eq_of_lt (c w).2]
    intro h
    exact c.valid hvw (Fin.ext h)
  · intro v w h
    have h' : (c v : ℕ) + k * v = (c w : ℕ) + k * w := by simpa using congrArg Fin.val h
    have hm := congrArg (· % k) h'
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (c v).2,
      Nat.mod_eq_of_lt (c w).2] at hm
    have : k * (v : ℕ) = k * w := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hk this)

theorem admIff (F : Set FiniteGraph) (k : ℕ) (hk : 0 < k) :
    admissible F k ↔ ∀ H ∈ F, ¬ H.2.Colorable k := by
  constructor
  · intro h H hH hc
    obtain ⟨G, hT, hF⟩ := h (k * H.1)
    exact hF H hH ((embed k hk H hc).trans hT)
  · intro h n
    refine ⟨turanGraph n k, IsContained.refl _, fun H hH hc => h H hH ?_⟩
    obtain ⟨f⟩ := hc
    obtain ⟨c⟩ := turCol n k hk
    exact ⟨c.comp f.toHom⟩

theorem leOfLt (k : ℕ) (a : ℕ∞) (ha : a < (k : ℕ∞) + 1) : a ≤ k := by
  induction a using ENat.recTopCoe with
  | top => exact absurd ha (not_lt.2 le_top)
  | coe j =>
    have : j < k + 1 := by exact_mod_cast ha
    exact_mod_cast (by omega : j ≤ k)

end OMA.X200904606

open OMA.S_arxiv_2009_04606 OMA.X200904606 SimpleGraph in
theorem OMA.solution : type_of% @OMA.S_arxiv_2009_04606.main := by
  intro F
  unfold abstractChromatic
  set m := sInf ((fun G : FiniteGraph => G.2.chromaticNumber) '' F) with hm
  have key : ∀ k : ℕ, 0 < k → (admissible F k ↔ (k : ℕ∞) < m) := by
    intro k hk
    rw [admIff F k hk]
    constructor
    · intro h
      by_contra hc
      push Not at hc
      have hlt : m < (k : ℕ∞) + 1 := lt_of_le_of_lt hc (by exact_mod_cast Nat.lt_succ_self k)
      obtain ⟨a, ⟨H, hH, rfl⟩, ha⟩ := sInf_lt_iff.1 hlt
      apply h H hH
      rw [← chromaticNumber_le_iff_colorable]
      exact leOfLt k _ ha
    · intro h H hH hc
      have h1 : m ≤ H.2.chromaticNumber := sInf_le ⟨H, hH, rfl⟩
      have h2 := (chromaticNumber_le_iff_colorable).2 hc
      exact absurd (lt_of_lt_of_le h (h1.trans h2)) (lt_irrefl _)
  have hA : {r : ℕ∞ | r = 0 ∨ ∃ k : ℕ, 0 < k ∧ r = k ∧ admissible F k} =
      {r : ℕ∞ | r = 0 ∨ ∃ k : ℕ, 0 < k ∧ r = k ∧ (k : ℕ∞) < m} := by
    ext r
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro (h | ⟨k, hk, rfl, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨k, hk, rfl, (key k hk).1 h⟩
    · rintro (h | ⟨k, hk, rfl, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨k, hk, rfl, (key k hk).2 h⟩
  rw [hA]
  by_cases hmt : m = ⊤
  · rw [hmt]
    have hs : sSup {r : ℕ∞ | r = 0 ∨ ∃ k : ℕ, 0 < k ∧ r = k ∧ (k : ℕ∞) < ⊤} = ⊤ := by
      rw [sSup_eq_top]
      intro b hb
      obtain ⟨j, rfl⟩ := ENat.ne_top_iff_exists.1 hb.ne
      exact ⟨((j + 1 : ℕ) : ℕ∞), Or.inr ⟨j + 1, by omega, rfl, ENat.coe_lt_top _⟩,
        by exact_mod_cast Nat.lt_succ_self j⟩
    rw [hs]
    simp
  · obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.1 hmt
    rw [← hj]
    have hg : IsGreatest {r : ℕ∞ | r = 0 ∨ ∃ k : ℕ, 0 < k ∧ r = k ∧ (k : ℕ∞) < j}
        ((j - 1 : ℕ) : ℕ∞) := by
      constructor
      · by_cases hj1 : j - 1 = 0
        · left; simp [hj1]
        · right
          exact ⟨j - 1, by omega, rfl, by exact_mod_cast (by omega : j - 1 < j)⟩
      · rintro r (rfl | ⟨k, hk, rfl, hkj⟩)
        · exact bot_le
        · have : k < j := by exact_mod_cast hkj
          exact_mod_cast (by omega : k ≤ j - 1)
    rw [hg.csSup_eq]
    rcases Nat.eq_zero_or_pos j with rfl | hjp
    · simp
    · have e : ((j - 1 : ℕ) : ℕ∞) + 1 = (j : ℕ∞) := by
        have : j - 1 + 1 = j := by omega
        exact_mod_cast this
      rw [e]
      exact (max_eq_left (by exact_mod_cast hjp)).symm
