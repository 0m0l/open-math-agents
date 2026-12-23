import OMAReductions.R_oeis_a263998_R1_H2_R1_H1_R1
import Mathlib

lemma card_pm (a : ℕ) : (({(a : ℤ), -(a : ℤ)} : Finset ℤ).card : ℤ) = 2 - (if a = 0 then 1 else 0) := by
  by_cases h : a = 0
  · subst h; simp
  · rw [Finset.card_pair (by omega), if_neg h]; norm_num

theorem OMA.solution : OMA.R_oeis_a263998_R1_H2_R1_H1_R1.H2 := by
  intro n r hrn hr
  set A := (Finset.Icc (-(r : ℤ)) (r : ℤ) ×ˢ Finset.Icc (-(r : ℤ)) (r : ℤ)).filter
      (fun xy : ℤ × ℤ ↦ xy.1 ^ 2 + 2 * xy.2 ^ 2 = (r : ℤ)) with hA
  set B := (Finset.range (n.sqrt + 1) ×ˢ Finset.range (n.sqrt + 1)).filter
      (fun xy : ℕ × ℕ ↦ (xy.1 : ℤ) ^ 2 + 2 * (xy.2 : ℤ) ^ 2 = (r : ℤ)) with hB
  let g : ℤ × ℤ → ℕ × ℕ := fun xy => (xy.1.natAbs, xy.2.natAbs)
  have hmaps : ∀ xy ∈ A, g xy ∈ B := by
    intro xy hxy
    simp only [hA, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hxy
    simp only [hB, g, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Int.natCast_natAbs,
      sq_abs]
    have hx2 : xy.1.natAbs * xy.1.natAbs ≤ n := by
      have : ((xy.1.natAbs * xy.1.natAbs : ℕ) : ℤ) ≤ n := by
        push_cast
        rw [← sq, sq_abs]
        nlinarith [sq_nonneg xy.2]
      exact_mod_cast this
    have hy2 : xy.2.natAbs * xy.2.natAbs ≤ n := by
      have : ((xy.2.natAbs * xy.2.natAbs : ℕ) : ℤ) ≤ n := by
        push_cast
        rw [← sq, sq_abs]
        nlinarith [sq_nonneg xy.1, sq_nonneg xy.2]
      exact_mod_cast this
    refine ⟨⟨?_, ?_⟩, hxy.2⟩
    · exact Nat.lt_succ_of_le (Nat.le_sqrt.mpr hx2)
    · exact Nat.lt_succ_of_le (Nat.le_sqrt.mpr hy2)
  have hfib : ∀ b ∈ B, A.filter (fun xy => g xy = b) =
      ({(b.1 : ℤ), -(b.1 : ℤ)} : Finset ℤ) ×ˢ ({(b.2 : ℤ), -(b.2 : ℤ)} : Finset ℤ) := by
    intro b hb
    simp only [hB, Finset.mem_filter] at hb
    have he := hb.2
    have h1 : (b.1 : ℤ) ≤ r := by nlinarith [sq_nonneg (b.2 : ℤ), sq_nonneg ((b.1 : ℤ) - 1)]
    have h2 : (b.2 : ℤ) ≤ r := by nlinarith [sq_nonneg (b.1 : ℤ), sq_nonneg ((b.2 : ℤ) - 1)]
    ext ⟨x, y⟩
    simp only [hA, g, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton, Prod.ext_iff, Int.natAbs_eq_iff]
    constructor
    · rintro ⟨_, hx, hy⟩
      exact ⟨hx, hy⟩
    · rintro ⟨hx, hy⟩
      refine ⟨?_, hx, hy⟩
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      all_goals refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩ <;> simp only [neg_sq, he]
  have hcard : (A.card : ℤ) = ∑ b ∈ B, ((2 : ℤ) - (if b.1 = 0 then 1 else 0)) * (2 - (if b.2 = 0 then 1 else 0)) := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    push_cast
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [hfib b hb, Finset.card_product]
    push_cast
    rw [card_pm, card_pm]
  have hnot00 : ∀ b ∈ B, ¬ (b.1 = 0 ∧ b.2 = 0) := by
    intro b hb h
    simp only [hB, Finset.mem_filter] at hb
    rw [h.1, h.2] at hb
    have := hb.2
    push_cast at this
    omega
  have hexp : ∀ b ∈ B, ((2 : ℤ) - (if b.1 = 0 then 1 else 0)) * (2 - (if b.2 = 0 then 1 else 0)) =
      4 - 2 * (if b.1 = 0 then 1 else 0) - 2 * (if b.2 = 0 then 1 else 0) := by
    intro b hb
    have := hnot00 b hb
    by_cases h1 : b.1 = 0 <;> by_cases h2 : b.2 = 0 <;> simp_all
  rw [hcard, Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.sum_boole, Finset.sum_boole]
  have hX : ((B.filter (fun b => b.1 = 0)).card : ℤ) = if 2 * (r / 2).sqrt ^ 2 = r then 1 else 0 := by
    split_ifs with h
    · have : B.filter (fun b => b.1 = 0) = {(0, (r / 2).sqrt)} := by
        ext ⟨x, y⟩
        simp only [hB, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨_, _⟩, he⟩, rfl⟩
          refine ⟨rfl, ?_⟩
          push_cast at he
          have he' : 2 * (y * y) = r := by
            have : ((2 * (y * y) : ℕ) : ℤ) = r := by push_cast; nlinarith
            exact_mod_cast this
          have : r / 2 = y * y := by omega
          rw [this, Nat.sqrt_eq]
        · rintro ⟨rfl, rfl⟩
          refine ⟨⟨⟨by omega, ?_⟩, ?_⟩, rfl⟩
          · exact Nat.lt_succ_of_le (Nat.sqrt_le_sqrt (by omega))
          · push_cast
            have : ((2 * (r / 2).sqrt ^ 2 : ℕ) : ℤ) = r := by exact_mod_cast h
            push_cast at this
            linarith
      rw [this]; simp
    · have : B.filter (fun b => b.1 = 0) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        rintro ⟨x, y⟩ hxy
        simp only [hB, Finset.mem_filter] at hxy
        obtain ⟨⟨_, he⟩, rfl⟩ := hxy
        push_cast at he
        have he' : 2 * (y * y) = r := by
          have : ((2 * (y * y) : ℕ) : ℤ) = r := by push_cast; nlinarith
          exact_mod_cast this
        have : r / 2 = y * y := by omega
        apply h
        rw [this, Nat.sqrt_eq]
        rw [← he']; ring
      rw [this]; simp
  have hY : ((B.filter (fun b => b.2 = 0)).card : ℤ) = if r.sqrt ^ 2 = r then 1 else 0 := by
    split_ifs with h
    · have : B.filter (fun b => b.2 = 0) = {(r.sqrt, 0)} := by
        ext ⟨x, y⟩
        simp only [hB, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨_, _⟩, he⟩, rfl⟩
          refine ⟨?_, rfl⟩
          push_cast at he
          have he' : x * x = r := by
            have : ((x * x : ℕ) : ℤ) = r := by push_cast; nlinarith
            exact_mod_cast this
          rw [← he', Nat.sqrt_eq]
        · rintro ⟨rfl, rfl⟩
          refine ⟨⟨⟨?_, by omega⟩, ?_⟩, rfl⟩
          · exact Nat.lt_succ_of_le (Nat.sqrt_le_sqrt hrn)
          · push_cast
            have : ((r.sqrt ^ 2 : ℕ) : ℤ) = r := by exact_mod_cast h
            push_cast at this
            linarith
      rw [this]; simp
    · have : B.filter (fun b => b.2 = 0) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        rintro ⟨x, y⟩ hxy
        simp only [hB, Finset.mem_filter] at hxy
        obtain ⟨⟨_, he⟩, rfl⟩ := hxy
        push_cast at he
        have he' : x * x = r := by
          have : ((x * x : ℕ) : ℤ) = r := by push_cast; nlinarith
          exact_mod_cast this
        apply h
        rw [← he', Nat.sqrt_eq]; ring
      rw [this]; simp
  rw [hX, hY]
  simp only [nsmul_eq_mul]
  ring
