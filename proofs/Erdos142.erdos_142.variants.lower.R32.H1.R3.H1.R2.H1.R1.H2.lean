import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H1_R1
import Mathlib

/-! A finite Varnavides counting argument for monochromatic triples. -/

open Finset

-- Credit: @mjkang-estrella
-- KNOWN. Count affine copies as suggested in the reduction's H2 description.
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H1_R1.H2 := by
  intro N M q hM hfit hq force c
  let S := Icc 1 (N / 2) ×ˢ Icc 1 (N / (2*M))
  choose a b hab using fun p : ℕ × ℕ => force (fun i => c (p.1 + i * p.2))
  let f (p : ℕ × ℕ) := (p.1 + a p * p.2, b p * p.2)
  let col (p : ℕ × ℕ) := c (f p).1
  let F (j : Fin q) := S.filter fun p => col p = j
  obtain ⟨j, _, hj⟩ := exists_max_image univ (fun i => (F i).card)
    ⟨⟨0, hq⟩, mem_univ _⟩
  have avg : S.card ≤ q * (F j).card := by
    calc
      _ = ∑ i : Fin q, (F i).card :=
        card_eq_sum_card_fiberwise (f := col) (fun _ _ => mem_univ _)
      _ ≤ ∑ _i : Fin q, (F j).card := sum_le_sum hj
      _ = _ := by simp
  refine ⟨j, ?_⟩
  let A := (Icc 1 N).filter fun x => c x = j
  let T := (A ×ˢ Icc 1 N).filter fun p =>
    p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A
  change (N : ℝ)^2 / (16 * (q : ℝ) * (M : ℝ)^3) ≤ (T.card : ℝ)
  -- Remember the two indices along with the triple to recover the affine copy.
  have count : (F j).card ≤ T.card * (M * M) := by
    let I := Icc 1 M
    suffices (F j).card ≤ (T ×ˢ (I ×ˢ I)).card by
      simpa [I, Nat.card_Icc] using this
    apply card_le_card_of_injOn (fun p => (f p, a p, b p))
    · intro p hp
      obtain ⟨hpS, hpj⟩ := mem_filter.mp hp
      obtain ⟨ha, hb, hlen, hmid, hend⟩ := hab p
      obtain ⟨hx, hd⟩ := mem_product.mp hpS
      obtain ⟨hx1, hx2⟩ := mem_Icc.mp hx
      obtain ⟨hd1, hd2⟩ := mem_Icc.mp hd
      have hs : 0 < b p * p.2 := Nat.mul_pos hb hd1
      have hbound : p.1 + (a p + 2*b p) * p.2 ≤ N := by
        have h := (Nat.mul_le_mul hlen hd2)
        have h' := Nat.mul_div_le N (2*M)
        rw [mul_assoc] at h'
        omega
      rw [add_mul, mul_assoc] at hbound
      change c (p.1 + a p * p.2) = j at hpj
      rw [add_mul, ← add_assoc] at hmid
      rw [add_mul, mul_assoc, ← add_assoc] at hend
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, ?_, ?_⟩,
        mem_product.mpr ⟨mem_Icc.mpr ?_, mem_Icc.mpr ?_⟩⟩
      · exact mem_filter.mpr ⟨mem_Icc.mpr (by dsimp [f]; omega), hpj⟩
      · exact mem_Icc.mpr (by dsimp [f]; omega)
      · exact mem_filter.mpr ⟨mem_Icc.mpr (by dsimp [f]; omega), hmid.symm.trans hpj⟩
      · exact mem_filter.mpr ⟨mem_Icc.mpr (by dsimp [f]; omega), hend.symm.trans hpj⟩
      · change 1 ≤ a p ∧ a p ≤ M
        omega
      · change 1 ≤ b p ∧ b p ≤ M
        omega
    · intro p _ r _ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨⟨hx, hd⟩, ha, hb⟩ := he
      rw [← hb] at hd
      have hd' := Nat.eq_of_mul_eq_mul_left (hab p).2.1 hd
      rw [ha, hd'] at hx
      exact Prod.ext (Nat.add_right_cancel hx) hd'
  have hX : N ≤ 4 * (N / 2) := by omega
  have hD : N ≤ 4 * M * (N / (2*M)) := by
    have h := Nat.lt_div_mul_add (a := N) (show 0 < 2*M by omega)
    rw [show 4*M*(N/(2*M)) = 2*((N/(2*M))*(2*M)) by ring]
    omega
  have bound : N^2 ≤ T.card * (16 * q * M^3) := by
    calc
      _ ≤ 4 * (N / 2) * (4 * M * (N / (2*M))) := by
        rw [sq]; exact Nat.mul_le_mul hX hD
      _ = 16 * M * S.card := by simp [S, Nat.card_Icc]; ring
      _ ≤ 16 * M * (q * (T.card * (M * M))) :=
        Nat.mul_le_mul_left _ (avg.trans (Nat.mul_le_mul_left q count))
      _ = _ := by ring
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 16 * q * (M : ℝ)^3)).2
  exact_mod_cast bound
