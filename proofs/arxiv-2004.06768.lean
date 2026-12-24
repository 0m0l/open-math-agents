import OMAStatements.S_arxiv_2004_06768
import Mathlib

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

lemma OMA.P2004.sigma_snd (n : ℕ) : σ 1 n = ∑ q ∈ n.divisorsAntidiagonal, q.2 := by
  rw [Nat.sum_divisorsAntidiagonal' (fun _ y => y), sigma_one_apply]

lemma OMA.P2004.sigma_fst (n : ℕ) : σ 1 n = ∑ q ∈ n.divisorsAntidiagonal, q.1 := by
  rw [Nat.sum_divisorsAntidiagonal (fun x _ => x), sigma_one_apply]

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_06768.main := by
  intro d hd
  have hR : ∀ p : ℕ × ℕ, σ 1 p.1 * σ 1 p.2 =
      ∑ q ∈ p.1.divisorsAntidiagonal ×ˢ p.2.divisorsAntidiagonal, q.1.2 * q.2.1 := by
    intro p
    rw [OMA.P2004.sigma_snd p.1, OMA.P2004.sigma_fst p.2, Finset.sum_mul_sum, Finset.sum_product]
  simp_rw [hR]
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij' (fun x _ => (x.2.1.1, x.2.1.2, x.2.2.1, x.2.2.2))
    (fun x _ => ⟨(x.1 * x.2.1, x.2.2.1 * x.2.2.2), ((x.1, x.2.1), (x.2.2.1, x.2.2.2))⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨p1, p2⟩, ⟨⟨a, m⟩, ⟨b, n⟩⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
      Finset.mem_product, Nat.mem_divisorsAntidiagonal] at hx
    obtain ⟨⟨hs, h1, h2⟩, ⟨ham, -⟩, ⟨hbn, -⟩⟩ := hx
    subst ham hbn
    have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
    have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at h2)
    have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at h2)
    have h3 : a ≤ a * m := Nat.le_mul_of_pos_right a hm
    have h4 : m ≤ a * m := Nat.le_mul_of_pos_left m ha
    have h5 : b ≤ b * n := Nat.le_mul_of_pos_right b hn
    have h6 : n ≤ b * n := Nat.le_mul_of_pos_left n hb
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    omega
  · rintro ⟨a, m, b, n⟩ hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    obtain ⟨⟨⟨ha, -⟩, ⟨hm, -⟩, ⟨hb, -⟩, ⟨hn, -⟩⟩, hs⟩ := hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
      Finset.mem_product, Nat.mem_divisorsAntidiagonal]
    exact ⟨⟨hs, Nat.mul_pos ha hm, Nat.mul_pos hb hn⟩, ⟨trivial, (Nat.mul_pos ha hm).ne'⟩,
      ⟨trivial, (Nat.mul_pos hb hn).ne'⟩⟩
  · rintro ⟨⟨p1, p2⟩, ⟨⟨a, m⟩, ⟨b, n⟩⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_product, Nat.mem_divisorsAntidiagonal] at hx
    obtain ⟨-, ⟨ham, -⟩, ⟨hbn, -⟩⟩ := hx
    subst ham hbn
    rfl
  · rintro ⟨a, m, b, n⟩ _
    rfl
  · rintro ⟨⟨p1, p2⟩, ⟨⟨a, m⟩, ⟨b, n⟩⟩⟩ _
    rfl
