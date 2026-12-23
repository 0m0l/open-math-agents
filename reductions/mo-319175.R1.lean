import OMAStatements.S_mo_319175

-- Reduction mo-319175.R1 of Gaussian square-free moat
-- Credit: @TheUnicat
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Cut the plane into K x K boxes; box (a, b) holds the z with K a <= re z < K (a + 1) and
-- K b <= im z < K (b + 1). A box is good if it contains a square-free Gaussian integer.
--
-- H1 (number theory). For some K, every long enough nearest-neighbour path of distinct boxes that
--   stays in the square |a|, |b| <= l (l = number of boxes of the path) contains a good box.
--   A ring of bad boxes around the origin is such a path, so H1 says there is no large moat.
-- H2 (planar duality, no number theory). If a set G of cells of the square grid meets every long
--   nearest-neighbour path as in H1, then G contains an infinite injective path with king moves.
--   This is the duality between nearest-neighbour circuits and king-move clusters on Z^2.
--
-- The proof of main picks a square-free point in each box of the path given by H2.

namespace OMA.R_mo_319175_R1

def H1 : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → ∀ b : ℕ → ℤ × ℤ,
    Set.InjOn b (Set.Iio l) →
    (∀ j : ℕ, j + 1 < l → |(b (j + 1)).1 - (b j).1| + |(b (j + 1)).2 - (b j).2| = 1) →
    (∀ j : ℕ, j < l → |(b j).1| ≤ (l : ℤ) ∧ |(b j).2| ≤ (l : ℤ)) →
    ∃ j : ℕ, j < l ∧ ∃ z : GaussianInt, Squarefree z ∧
      (K : ℤ) * (b j).1 ≤ z.re ∧ z.re < (K : ℤ) * ((b j).1 + 1) ∧
      (K : ℤ) * (b j).2 ≤ z.im ∧ z.im < (K : ℤ) * ((b j).2 + 1)

def H2 : Prop :=
  ∀ G : Set (ℤ × ℤ),
    (∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → ∀ b : ℕ → ℤ × ℤ,
      Set.InjOn b (Set.Iio l) →
      (∀ j : ℕ, j + 1 < l → |(b (j + 1)).1 - (b j).1| + |(b (j + 1)).2 - (b j).2| = 1) →
      (∀ j : ℕ, j < l → |(b j).1| ≤ (l : ℤ) ∧ |(b j).2| ≤ (l : ℤ)) →
      ∃ j : ℕ, j < l ∧ b j ∈ G) →
    ∃ c : ℕ → ℤ × ℤ, Function.Injective c ∧ (∀ n : ℕ, c n ∈ G) ∧
      ∀ n : ℕ, |(c (n + 1)).1 - (c n).1| ≤ 1 ∧ |(c (n + 1)).2 - (c n).2| ≤ 1

lemma box_unique (K a a' r : ℤ) (hK : 0 < K) (h1 : K * a ≤ r) (h2 : r < K * (a + 1))
    (h1' : K * a' ≤ r) (h2' : r < K * (a' + 1)) : a = a' := by
  have e1 : a < a' + 1 := lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 h2') hK.le
  have e2 : a' < a + 1 := lt_of_mul_lt_mul_left (lt_of_le_of_lt h1' h2) hK.le
  omega

lemma step_sq (K a a' r r' : ℤ) (hK : 0 < K) (ha : |a' - a| ≤ 1)
    (h1 : K * a ≤ r) (h2 : r < K * (a + 1)) (h1' : K * a' ≤ r') (h2' : r' < K * (a' + 1)) :
    (r' - r) ^ 2 ≤ 4 * K ^ 2 := by
  obtain ⟨hl, hu⟩ := abs_le.mp ha
  have e1 : K * (a' - a) ≤ K * 1 := mul_le_mul_of_nonneg_left hu hK.le
  have e2 : K * (-1) ≤ K * (a' - a) := mul_le_mul_of_nonneg_left hl hK.le
  have u1 : r' - r < 2 * K := by linarith
  have u2 : -(2 * K) < r' - r := by linarith
  nlinarith [mul_pos (sub_pos.mpr u1) (by linarith : (0 : ℤ) < 2 * K + (r' - r))]

theorem main : H1 → H2 → type_of% @OMA.S_mo_319175.main := by
  intro h1 h2
  obtain ⟨K, hK, l₀, hl⟩ := h1
  have hKz : (0 : ℤ) < (K : ℤ) := by exact_mod_cast hK
  obtain ⟨c, hcinj, hcG, hcstep⟩ := h2
    {p : ℤ × ℤ | ∃ z : GaussianInt, Squarefree z ∧
      (K : ℤ) * p.1 ≤ z.re ∧ z.re < (K : ℤ) * (p.1 + 1) ∧
      (K : ℤ) * p.2 ≤ z.im ∧ z.im < (K : ℤ) * (p.2 + 1)}
    ⟨l₀, fun l hl0 b hinj hadj hbd => hl l hl0 b hinj hadj hbd⟩
  simp only [Set.mem_ofPred_eq] at hcG
  choose z hz using hcG
  refine ⟨z, ?_, fun n => (hz n).1, 8 * K ^ 2, ?_⟩
  · intro n m hnm
    apply hcinj
    obtain ⟨_, a1, a2, a3, a4⟩ := hz n
    obtain ⟨_, b1, b2, b3, b4⟩ := hz m
    rw [hnm] at a1 a2 a3 a4
    exact Prod.ext (box_unique K _ _ _ hKz a1 a2 b1 b2) (box_unique K _ _ _ hKz a3 a4 b3 b4)
  · intro n
    obtain ⟨_, a1, a2, a3, a4⟩ := hz n
    obtain ⟨_, b1, b2, b3, b4⟩ := hz (n + 1)
    obtain ⟨s1, s2⟩ := hcstep n
    have t1 := step_sq K _ _ _ _ hKz s1 a1 a2 b1 b2
    have t2 := step_sq K _ _ _ _ hKz s2 a3 a4 b3 b4
    simp only [OMA.S_mo_319175.sqMod, Zsqrtd.re_sub, Zsqrtd.im_sub]
    push_cast
    linarith

end OMA.R_mo_319175_R1
