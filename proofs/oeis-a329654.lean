import OMAStatements.S_oeis_a329654
import Mathlib

noncomputable section
namespace A329654
open Filter Topology

private def base : ℕ → ℝ | 0 => 1 | 1 => 1 | n + 2 => ((n : ℝ) + 2) * base (n + 1) / base n
private def sc (t : ℝ) (n : ℕ) : ℝ :=
  if n % 6 = 0 then t else if n % 6 = 1 then 1 else if n % 6 = 2 then t⁻¹
  else if n % 6 = 3 then t⁻¹ else if n % 6 = 4 then 1 else t

theorem dis : ¬ (type_of% @OMA.S_oeis_a329654.main) := by
  intro H
  obtain ⟨c, hc⟩ := H base (by norm_num [base]) (by norm_num [base]) (fun _ => rfl)
  have go (t : ℝ) (ht : t ≠ 0) : ∃ d : ℕ → ℝ,
      ((∀ i, 0 < i → i < 7 → Tendsto (fun n => sc t (6 * n + i) * base (6 * n + i) / ((6 * n + i : ℕ) : ℝ)) atTop (𝓝 (d i))) ∧
        (∀ i j, 0 < i → i < j → j < 7 → d i ≠ d j)) ∧ ∀ i, 0 < i → i < 7 → d i = sc t i * c i := by
    have hs (n : ℕ) : sc t n ≠ 0 := by unfold sc; split_ifs <;> simp_all
    have hm (n : ℕ) : sc t (n + 2) * sc t n = sc t (n + 1) := by
      have : n % 6 < 6 := Nat.mod_lt _ (by decide)
      unfold sc; rw [show (n + 1) % 6 = (n % 6 + 1) % 6 by omega, show (n + 2) % 6 = (n % 6 + 2) % 6 by omega]
      interval_cases h : n % 6 <;> norm_num [h, ht] <;> field_simp
    obtain ⟨d, hd⟩ := H (fun n => sc t n * base n) (by simpa [sc, base] using ht) (by norm_num [sc, base]) fun n => by
      dsimp only; rw [base, (eq_div_iff (hs n)).2 (hm n)]; simp only [div_eq_mul_inv, mul_inv_rev]; ring
    refine ⟨d, hd, fun i hi hi' => tendsto_nhds_unique (hd.1 i hi hi') ?_⟩
    convert tendsto_const_nhds.mul (hc.1 i hi hi') using 1
    funext n; dsimp only; rw [show sc t (6 * n + i) = sc t i by simp only [sc, show (6 * n + i) % 6 = i % 6 by omega]]; ring
  have hp : c 1 ≠ 0 ∧ c 2 ≠ 0 ∨ c 4 ≠ 0 ∧ c 5 ≠ 0 := by
    by_cases h1 : c 1 = 0
    · exact Or.inr ⟨fun h4 => hc.2 1 4 (by decide) (by decide) (by decide) (h1.trans h4.symm),
        fun h5 => hc.2 1 5 (by decide) (by decide) (by decide) (h1.trans h5.symm)⟩
    · by_cases h2 : c 2 = 0
      · exact Or.inr ⟨fun h4 => hc.2 2 4 (by decide) (by decide) (by decide) (h2.trans h4.symm),
          fun h5 => hc.2 2 5 (by decide) (by decide) (by decide) (h2.trans h5.symm)⟩
      · exact Or.inl ⟨h1, h2⟩
  rcases hp with ⟨h1, h2⟩ | ⟨h4, h5⟩
  · obtain ⟨d, hd, he⟩ := go (c 2 / c 1) (div_ne_zero h2 h1)
    apply hd.2 1 2 (by decide) (by decide) (by decide)
    rw [he 1 (by decide) (by decide), he 2 (by decide) (by decide)]; norm_num [sc]; field_simp
  · obtain ⟨d, hd, he⟩ := go (c 4 / c 5) (div_ne_zero h4 h5)
    apply hd.2 4 5 (by decide) (by decide) (by decide)
    rw [he 4 (by decide) (by decide), he 5 (by decide) (by decide)]; norm_num [sc]; field_simp

end A329654

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a329654.main) := A329654.dis
