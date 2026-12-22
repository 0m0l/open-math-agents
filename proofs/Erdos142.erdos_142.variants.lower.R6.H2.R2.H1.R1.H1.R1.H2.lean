import OMAReductions.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H1_R1_H1_R1
import Mathlib

/-! Varnavides-type averaging over affine intervals in ZMod p. -/

open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2_H1_R1_H1_R1.H2 := by
  intro p hp hp5 E hE M δ hδ hδM hF
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  set Q := (E ×ˢ E).filter (fun z => 2 * z.2 - z.1 ∈ E ∧ 3 * z.2 - 2 * z.1 ∈ E) with hQ
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; norm_num at hδM
    · exact h
  have hM0 : (0:ℝ) < M := by exact_mod_cast hMpos
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hMpos
  have hdiag : E.card ≤ Q.card := by
    apply Finset.card_le_card_of_injOn (fun x => (x, x))
    · intro x hx
      simp only [hQ, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx ⊢
      refine ⟨⟨hx, hx⟩, ?_, ?_⟩
      · have : (2:ZMod p) * x - x = x := by ring
        rw [this]; exact hx
      · have : (3:ZMod p) * x - 2 * x = x := by ring
        rw [this]; exact hx
    · intro x _ y _ h
      simpa using congrArg Prod.fst h
  by_cases hpM : p ≤ M
  · have hpMr : (p:ℝ) ≤ M := by exact_mod_cast hpM
    have h1 : (p:ℝ) ^ 2 / (M:ℝ) ^ 4 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h2 : (p:ℝ) ^ 2 ≤ (M:ℝ) ^ 2 := by gcongr
      have h3 : (M:ℝ) ^ 2 ≤ (M:ℝ) ^ 4 := by
        have : (1:ℝ) ≤ (M:ℝ) ^ 2 := by nlinarith
        nlinarith
      linarith
    have hE1 : (1:ℝ) ≤ E.card := by exact_mod_cast hE
    have hEQ : (E.card:ℝ) ≤ Q.card := by exact_mod_cast hdiag
    linarith
  push Not at hpM
  let S : ZMod p × ZMod p → Finset ℕ :=
    fun g => (range M).filter (fun i => g.1 + g.2 * (i : ZMod p) ∈ E)
  have hsum_b : ∀ b : ZMod p, ∑ a : ZMod p, (S (a, b)).card = M * E.card := by
    intro b
    simp only [S, Finset.card_filter]
    rw [Finset.sum_comm]
    have : ∀ i ∈ range M,
        ∑ a : ZMod p, (if a + b * (i : ZMod p) ∈ E then 1 else 0) = E.card := by
      intro i _
      rw [Fintype.sum_equiv (Equiv.addRight (b * (i : ZMod p)))
        (fun a => if a + b * (i : ZMod p) ∈ E then 1 else 0)
        (fun x => if x ∈ E then 1 else 0) (fun _ => rfl)]
      rw [Finset.sum_boole]
      simp
    rw [Finset.sum_congr rfl this]
    simp
  set T : Finset (ZMod p × ZMod p) := (univ : Finset (ZMod p)) ×ˢ (univ.erase 0) with hT
  have hTcard : T.card = p * (p - 1) := by
    simp [hT, Finset.card_product, Finset.card_erase_of_mem, ZMod.card]
  have hTsum : ∑ g ∈ T, (S g).card = (p - 1) * (M * E.card) := by
    rw [hT, Finset.sum_product_right]
    rw [Finset.sum_congr rfl (fun b _ => hsum_b b)]
    simp [Finset.card_erase_of_mem, ZMod.card]
  set G := T.filter (fun g => δ * M ≤ 2 * ((S g).card : ℝ)) with hG
  have hSle : ∀ g, (S g).card ≤ M := fun g => by
    simpa using Finset.card_filter_le (range M) (fun i => g.1 + g.2 * (i : ZMod p) ∈ E)
  have hp1 : ((p - 1 : ℕ) : ℝ) = (p:ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  -- averaging
  have havg : ((p:ℝ) - 1) * (M * E.card) ≤ G.card * M + T.card * (δ * M / 2) := by
    have h0 : ((∑ g ∈ T, (S g).card : ℕ) : ℝ) = ((p:ℝ) - 1) * (M * E.card) := by
      rw [hTsum]; push_cast [hp1]; ring
    rw [← h0]
    push_cast
    rw [← Finset.sum_filter_add_sum_filter_not T (fun g => δ * M ≤ 2 * ((S g).card : ℝ))]
    gcongr
    · calc ∑ x ∈ G, ((S x).card : ℝ) ≤ ∑ x ∈ G, (M : ℝ) :=
            Finset.sum_le_sum (fun g _ => by exact_mod_cast hSle g)
        _ = G.card * M := by simp
    · calc ∑ x ∈ T.filter (fun g => ¬ δ * M ≤ 2 * ((S g).card : ℝ)), ((S x).card : ℝ)
            ≤ ∑ x ∈ T.filter (fun g => ¬ δ * M ≤ 2 * ((S g).card : ℝ)), (δ * M / 2) :=
            Finset.sum_le_sum (fun g hg => by
              simp only [Finset.mem_filter] at hg; linarith [hg.2])
        _ ≤ ∑ x ∈ T, (δ * M / 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by linarith)
        _ = T.card * (δ * M / 2) := by simp
  -- injection
  have hch : ∀ g ∈ G, ∃ id : ℕ × ℕ, 0 < id.2 ∧ ∀ j : ℕ, j < 4 → id.1 + j * id.2 ∈ S g := by
    intro g hg
    simp only [hG, Finset.mem_filter] at hg
    obtain ⟨a, d, hd, h⟩ := hF (S g) (Finset.filter_subset _ _) hg.2
    exact ⟨(a, d), hd, h⟩
  choose! f hf0 hf using hch
  have hGQ : G.card ≤ Q.card * (M * M) := by
    have := Finset.card_le_card_of_injOn
      (s := G) (t := Q ×ˢ (range M ×ˢ range M))
      (fun g => ((g.1 + g.2 * ((f g).1 : ZMod p),
        g.1 + g.2 * (((f g).1 + (f g).2 : ℕ) : ZMod p)), f g)) ?_ ?_
    · simpa [Finset.card_product] using this
    · intro g hg
      have hg' : g ∈ G := hg
      have h0 := hf g hg' 0 (by norm_num)
      have h1 := hf g hg' 1 (by norm_num)
      have h2 := hf g hg' 2 (by norm_num)
      have h3 := hf g hg' 3 (by norm_num)
      simp only [S, Finset.mem_filter, Finset.mem_range] at h0 h1 h2 h3
      simp only [Finset.mem_coe, Finset.mem_product, hQ, Finset.mem_filter, Finset.mem_range]
      push_cast at h0 h1 h2 h3 ⊢
      refine ⟨⟨⟨by simpa using h0.2, by simpa using h1.2⟩, ?_, ?_⟩, by simpa using h0.1, ?_⟩
      · have e : 2 * (g.1 + g.2 * (((f g).1 : ZMod p) + ((f g).2 : ZMod p))) -
            (g.1 + g.2 * ((f g).1 : ZMod p)) =
            g.1 + g.2 * (((f g).1 : ZMod p) + 2 * ((f g).2 : ZMod p)) := by ring
        rw [e]; exact h2.2
      · have e : 3 * (g.1 + g.2 * (((f g).1 : ZMod p) + ((f g).2 : ZMod p))) -
            2 * (g.1 + g.2 * ((f g).1 : ZMod p)) =
            g.1 + g.2 * (((f g).1 : ZMod p) + 3 * ((f g).2 : ZMod p)) := by ring
        rw [e]; exact h3.2
      · have := h1.1; simp at this; omega
    · intro g hg g' hg' heq
      have hg1 : g ∈ G := hg
      simp only [Prod.mk.injEq] at heq
      obtain ⟨⟨hx, hy⟩, hfe⟩ := heq
      rw [hfe] at hx hy
      have hdM : (f g').2 < M := by
        have h1 := hf g hg1 1 (by norm_num)
        simp only [S, Finset.mem_filter, Finset.mem_range] at h1
        rw [hfe] at h1; omega
      have hd0 : ((f g').2 : ZMod p) ≠ 0 := by
        have hpos := hf0 g hg1
        rw [hfe] at hpos
        intro h
        rw [ZMod.natCast_eq_zero_iff] at h
        have := Nat.le_of_dvd hpos h
        omega
      push_cast at hy
      have hb : g.2 * ((f g').2 : ZMod p) = g'.2 * ((f g').2 : ZMod p) := by
        linear_combination hy - hx
      have hb' : g.2 = g'.2 := mul_right_cancel₀ hd0 hb
      have ha : g.1 = g'.1 := by
        rw [hb'] at hx; linear_combination hx
      exact Prod.ext ha hb'
  -- final arithmetic
  have hEM : 4 * (p:ℝ) ≤ E.card * M := by
    rw [hδ] at hδM
    rw [div_mul_eq_mul_div, le_div_iff₀ hp0] at hδM
    linarith
  have hTr : (T.card : ℝ) * (δ * M / 2) = ((p:ℝ) - 1) * (M * E.card) / 2 := by
    rw [hTcard, hδ]; push_cast [hp1]; field_simp
  have hGr : ((p:ℝ) - 1) * E.card / 2 ≤ G.card := by
    have : ((p:ℝ) - 1) * (M * E.card) / 2 ≤ G.card * M := by linarith
    have h' : (((p:ℝ) - 1) * E.card / 2) * M ≤ G.card * M := by linarith
    exact le_of_mul_le_mul_right h' hM0
  have hGQr : (G.card : ℝ) ≤ Q.card * ((M:ℝ) * M) := by exact_mod_cast hGQ
  have hp5r : (5:ℝ) ≤ p := by exact_mod_cast hp5
  rw [div_le_iff₀ (by positivity)]
  have hE0 : (0:ℝ) ≤ E.card := by positivity
  have hQ0 : (0:ℝ) ≤ Q.card := by positivity
  have key : 2 * (p:ℝ) * (p - 1) * M ≤ Q.card * M ^ 4 := by
    have a1 : ((p:ℝ) - 1) * E.card / 2 * (M * M) ≤ Q.card * (M * M) * (M * M) := by
      have := mul_le_mul_of_nonneg_right (hGr.trans hGQr) (by positivity : (0:ℝ) ≤ M * M)
      exact this
    have a2 : ((p:ℝ) - 1) * (4 * p) * M / 2 ≤ ((p:ℝ) - 1) * E.card / 2 * (M * M) := by
      have : ((p:ℝ) - 1) * (4 * p) * M ≤ ((p:ℝ) - 1) * (E.card * M) * M := by
        have hp1' : (0:ℝ) ≤ p - 1 := by linarith
        gcongr
      nlinarith
    nlinarith
  have f0 : (0:ℝ) ≤ 2 * p * (p - 1) := by nlinarith
  have f1 : 2 * (p:ℝ) * (p - 1) ≤ 2 * p * (p - 1) * M := by nlinarith
  have f2 : (p:ℝ) ^ 2 ≤ 2 * p * (p - 1) := by nlinarith
  linarith
