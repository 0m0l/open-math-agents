import OMAStatements.S_arxiv_2001_06995
import Mathlib

/-!
# Reduction of arxiv-2001.06995: base cases v = 1, 7 and prime/composite split for v ≥ 13

Proves `OMA.S_arxiv_2001_06995.main` unconditionally for `v = 1` (vacuous) and `v = 7`
(showing any cyclic STS(7) has base block `{0, 1, 3}` or `{0, 1, 5}` and taking `{1, 2, 4}`
or `{5, 6, 3}` respectively), and reduces `v ≥ 13` to prime `v` (`H1`) and composite `v` (`H2`).
-/

namespace OMA.R_arxiv_2001_06995_R1

open OMA.S_arxiv_2001_06995

private lemma v1_case (blocks : Finset (Finset (ZMod 1)))
    (hblocks : IsCyclicSteinerTripleSystem blocks) :
    ∃ reps : Finset (Finset (ZMod 1)), IsSymmetricRepresentativeFamily blocks reps := by
  have hempty : blocks = ∅ := by
    ext B
    simp only [Finset.notMem_empty, iff_false]
    intro hB
    have hc : B.card = 3 := hblocks.1 B hB
    have hle : B.card ≤ Fintype.card (ZMod 1) := Finset.card_le_univ B
    rw [ZMod.card 1] at hle
    omega
  subst hempty
  refine ⟨∅, ?_⟩
  refine ⟨Finset.Subset.refl _, ?_, ?_, ?_, ?_⟩ <;> simp

private lemma translate_mem {v : ℕ} {blocks : Finset (Finset (ZMod v))}
    (h : IsCyclicSteinerTripleSystem blocks) {B : Finset (ZMod v)} (hB : B ∈ blocks) (a : ZMod v) :
    translate a B ∈ blocks :=
  h.2.2 B hB a

private lemma v7_case (blocks : Finset (Finset (ZMod 7)))
    (hblocks : IsCyclicSteinerTripleSystem blocks) :
    ∃ reps : Finset (Finset (ZMod 7)), IsSymmetricRepresentativeFamily blocks reps := by
  obtain ⟨B0, ⟨hB0_mem, h0_mem, h1_mem⟩, hB0_uniq⟩ := hblocks.2.1 0 1 (by decide)
  have hB0_card : B0.card = 3 := hblocks.1 B0 hB0_mem
  have hsub_ne : (B0 \ {0, 1}).card = 1 := by
    have h01 : ({0, 1} : Finset (ZMod 7)) ⊆ B0 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    rw [Finset.card_sdiff_of_subset h01, hB0_card]
    decide
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hsub_ne
  have hx_mem : x ∈ B0 := (Finset.sdiff_subset (by rw [hx_eq]; exact Finset.mem_singleton_self x))
  have hx_ne0 : x ≠ 0 := by
    intro h
    have : x ∈ B0 \ {0, 1} := by rw [hx_eq]; exact Finset.mem_singleton_self x
    rw [Finset.mem_sdiff] at this
    exact this.2 (by simp [h])
  have hx_ne1 : x ≠ 1 := by
    intro h
    have : x ∈ B0 \ {0, 1} := by rw [hx_eq]; exact Finset.mem_singleton_self x
    rw [Finset.mem_sdiff] at this
    exact this.2 (by simp [h])
  have hB0_eq : B0 = {0, 1, x} := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hz
      by_cases hz0 : z = 0
      · exact Or.inl hz0
      · by_cases hz1 : z = 1
        · exact Or.inr (Or.inl hz1)
        · right; right
          have : z ∈ B0 \ {0, 1} := Finset.mem_sdiff.mpr ⟨hz, by simp [hz0, hz1]⟩
          rw [hx_eq, Finset.mem_singleton] at this
          exact this
    · rintro (rfl | rfl | rfl) <;> assumption
  have hnot2 : x ≠ 2 := by
    intro h; subst h
    have heq := hB0_uniq (translate 6 B0) ⟨translate_mem hblocks hB0_mem 6,
      by rw [hB0_eq]; decide, by rw [hB0_eq]; decide⟩
    have h2 : (2 : ZMod 7) ∈ translate 6 B0 := by rw [heq, hB0_eq]; decide
    rw [hB0_eq] at h2
    revert h2; decide
  have hnot4 : x ≠ 4 := by
    intro h; subst h
    obtain ⟨B4, _, hB4_uniq⟩ := hblocks.2.1 0 4 (by decide)
    have h4_mem : (4 : ZMod 7) ∈ B0 := by rw [hB0_eq]; decide
    have heq1 : B0 = B4 := hB4_uniq B0 ⟨hB0_mem, h0_mem, h4_mem⟩
    have heq2 : translate 3 B0 = B4 := hB4_uniq (translate 3 B0) ⟨translate_mem hblocks hB0_mem 3,
      by rw [hB0_eq]; decide, by rw [hB0_eq]; decide⟩
    have h1 : (1 : ZMod 7) ∈ translate 3 B0 := by rw [heq2, ← heq1, hB0_eq]; decide
    rw [hB0_eq] at h1
    revert h1; decide
  have hnot6 : x ≠ 6 := by
    intro h; subst h
    have heq := hB0_uniq (translate 1 B0) ⟨translate_mem hblocks hB0_mem 1,
      by rw [hB0_eq]; decide, by rw [hB0_eq]; decide⟩
    have h6 : (6 : ZMod 7) ∈ translate 1 B0 := by rw [heq, hB0_eq]; decide
    rw [hB0_eq] at h6
    revert h6; decide
  have hx35 : x = 3 ∨ x = 5 := by
    fin_cases x
    · exact absurd rfl hx_ne0
    · exact absurd rfl hx_ne1
    · exact absurd rfl hnot2
    · exact Or.inl rfl
    · exact absurd rfl hnot4
    · exact Or.inr rfl
    · exact absurd rfl hnot6
  rcases hx35 with rfl | rfl
  · let R : Finset (ZMod 7) := {1, 2, 4}
    have hR_eq : R = translate 1 B0 := by rw [hB0_eq]; decide
    have hR_mem : R ∈ blocks := hR_eq ▸ translate_mem hblocks hB0_mem 1
    have hex : ∀ u v : ZMod 7, u ≠ v → ∃ a : ZMod 7, u ∈ translate a R ∧ v ∈ translate a R := by
      decide
    refine ⟨{R}, ?_, ?_, ?_, ?_, ?_⟩
    · intro B hB; simp only [Finset.mem_singleton] at hB; subst hB; exact hR_mem
    · intro B hB
      have hBc : B.card = 3 := hblocks.1 B hB
      obtain ⟨u, v, huv, huB, hvB⟩ : ∃ u v : ZMod 7, u ≠ v ∧ u ∈ B ∧ v ∈ B := by
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
        have hpos : 0 < (B.erase u).card := by rw [Finset.card_erase_of_mem hu]; omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
        exact ⟨u, v, (Finset.mem_erase.mp hv).1.symm, hu, (Finset.mem_erase.mp hv).2⟩
      obtain ⟨a, hua, hva⟩ := hex u v huv
      have htr_mem : translate a R ∈ blocks := translate_mem hblocks hR_mem a
      obtain ⟨_, _, hB1_uniq⟩ := hblocks.2.1 u v huv
      have hB_eq : B = translate a R := by
        rw [hB1_uniq B ⟨hB, huB, hvB⟩, ← hB1_uniq (translate a R) ⟨htr_mem, hua, hva⟩]
      refine ⟨R, ⟨Finset.mem_singleton_self R, a, hB_eq.symm⟩, ?_⟩
      rintro R' ⟨hR', _⟩
      exact Finset.mem_singleton.mp hR'
    · intro B hB C hC hBC
      simp only [Finset.mem_singleton] at hB hC
      exact absurd (hB.trans hC.symm) hBC
    · intro B hB; simp only [Finset.mem_singleton] at hB; subst hB; decide
    · intro B hB C hC y hy
      simp only [Finset.mem_singleton] at hB hC; subst hB; subst hC
      revert y hy; decide
  · let R : Finset (ZMod 7) := {5, 6, 3}
    have hR_eq : R = translate 5 B0 := by rw [hB0_eq]; decide
    have hR_mem : R ∈ blocks := hR_eq ▸ translate_mem hblocks hB0_mem 5
    have hex : ∀ u v : ZMod 7, u ≠ v → ∃ a : ZMod 7, u ∈ translate a R ∧ v ∈ translate a R := by
      decide
    refine ⟨{R}, ?_, ?_, ?_, ?_, ?_⟩
    · intro B hB; simp only [Finset.mem_singleton] at hB; subst hB; exact hR_mem
    · intro B hB
      have hBc : B.card = 3 := hblocks.1 B hB
      obtain ⟨u, v, huv, huB, hvB⟩ : ∃ u v : ZMod 7, u ≠ v ∧ u ∈ B ∧ v ∈ B := by
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
        have hpos : 0 < (B.erase u).card := by rw [Finset.card_erase_of_mem hu]; omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
        exact ⟨u, v, (Finset.mem_erase.mp hv).1.symm, hu, (Finset.mem_erase.mp hv).2⟩
      obtain ⟨a, hua, hva⟩ := hex u v huv
      have htr_mem : translate a R ∈ blocks := translate_mem hblocks hR_mem a
      obtain ⟨_, _, hB1_uniq⟩ := hblocks.2.1 u v huv
      have hB_eq : B = translate a R := by
        rw [hB1_uniq B ⟨hB, huB, hvB⟩, ← hB1_uniq (translate a R) ⟨htr_mem, hua, hva⟩]
      refine ⟨R, ⟨Finset.mem_singleton_self R, a, hB_eq.symm⟩, ?_⟩
      rintro R' ⟨hR', _⟩
      exact Finset.mem_singleton.mp hR'
    · intro B hB C hC hBC
      simp only [Finset.mem_singleton] at hB hC
      exact absurd (hB.trans hC.symm) hBC
    · intro B hB; simp only [Finset.mem_singleton] at hB; subst hB; decide
    · intro B hB C hC y hy
      simp only [Finset.mem_singleton] at hB hC; subst hB; subst hC
      revert y hy; decide

def H1 : Prop :=
  ∀ v : ℕ, 13 ≤ v → v % 6 = 1 → v.Prime →
    ∀ blocks : Finset (Finset (ZMod v)),
      IsCyclicSteinerTripleSystem blocks →
      ∃ reps : Finset (Finset (ZMod v)), IsSymmetricRepresentativeFamily blocks reps

def H2 : Prop :=
  ∀ v : ℕ, 13 ≤ v → v % 6 = 1 → ¬ v.Prime →
    ∀ blocks : Finset (Finset (ZMod v)),
      IsCyclicSteinerTripleSystem blocks →
      ∃ reps : Finset (Finset (ZMod v)), IsSymmetricRepresentativeFamily blocks reps

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2001_06995.main := by
  intro h1 h2 v hv blocks hblocks
  by_cases hlt : v < 13
  · have hv17 : v = 1 ∨ v = 7 := by omega
    rcases hv17 with rfl | rfl
    · exact v1_case blocks hblocks
    · exact v7_case blocks hblocks
  · have hge : 13 ≤ v := by omega
    by_cases hp : v.Prime
    · exact h1 v hge hv hp blocks hblocks
    · exact h2 v hge hv hp blocks hblocks

end OMA.R_arxiv_2001_06995_R1
