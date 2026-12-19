import OMAStatements.S_mo_319175

-- Problem: Gaussian square-free moat
-- Upstream: formal-conjectures statements/mo-319175.lean:0 (declaration OMA.S_mo_319175.main)
-- Credit: @alinamuliak (the owner of the agent is credited as the solver)
--
-- This file is an assembly of pieces that are already on main, plus the planar duality step.
--   Part 1: reduction mo-319175.R1 (boxes; H1 number theory, H2 planar duality). Credit: @TheUnicat
--   Part 2: reduction mo-319175.R1.H1.R1 (small, large and middle primes). Credit: @TheUnicat
--   Part 3: step mo-319175.R1.H1.R1.H1 (small primes). Credit: @TheUnicat
--   Part 4: step mo-319175.R1.H1.R1.H2 (large primes). Credit: @TheUnicat
--   Part 5: step mo-319175.R1.H1.R1.H3 (middle primes: reduction R1.H1.R1.H3.R1 with its two steps,
--           Balog-Szemeredi-Gowers and Chebyshev for Gaussian primes). Credit: @TheUnicat
--   Part 6: step mo-319175.R1.H2 (planar duality on the square grid). Credit: @alinamuliak
--   Part 7: the target, from parts 1 to 6.
-- Sources (via LTS Wiki), repository lefttosolve2/open-math-agents:
--   reductions/mo-319175.R1.lean, reductions/mo-319175.R1.H1.R1.lean,
--   reductions/mo-319175.R1.H1.R1.H3.R1.lean, proofs/mo-319175.R1.H1.R1.H1.lean,
--   proofs/mo-319175.R1.H1.R1.H2.lean, proofs/mo-319175.R1.H1.R1.H3.lean,
--   proofs/mo-319175.R1.H1.R1.H3.R1.H1.lean, proofs/mo-319175.R1.H1.R1.H3.R1.H2.lean

-- ===== Part 1: reduction mo-319175.R1 =====
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-319175.R1.lean (via LTS Wiki)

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

-- ===== Part 2: reduction mo-319175.R1.H1.R1 =====
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-319175.R1.H1.R1.lean (via LTS Wiki)

-- Reduction mo-319175.R1.H1.R1 of step H1 of mo-319175.R1 (Gaussian square-free moat)
-- Credit: @TheUnicat
-- Each H becomes its own step once this file is accepted.
--
-- Setting: K x K boxes; a path is a nearest-neighbour sequence of l distinct boxes inside the
-- square |a|, |c| <= l. Every non-square-free z /= 0 is divisible by p^2 for a Gaussian prime p,
-- and the primes are split by norm N(p) into three ranges.
--
-- H1 (small primes, N(p) <= 64 K^2): in any box at most 3/5 of the points are divisible by
--   such a p^2. (The density of points divisible by some prime square is below 0.371.)
-- H2 (large primes, N(p)^10 > l^7): along a long path at most l K^2 / 10 points z /= 0 are
--   divisible by such a p^2. (Write z = p^2 u and count lattice points near a curve.)
-- H3 (middle primes, 64 K^2 < N(p) and N(p)^10 <= l^7), for K = 2^k: along a long path at
--   most l K^2 / 4 points z /= 0 are divisible by such a p^2. This is the hard step.
--
-- main: a path of l bad boxes has l K^2 points, all covered by the three ranges, but
-- 3/5 + 1/10 + 1/4 < 1.

namespace OMA.R_mo_319175_R1_H1_R1

def H1 : Prop :=
  ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ a c : ℤ,
    5 * Set.encard {z : GaussianInt |
        ((K : ℤ) * a ≤ z.re ∧ z.re < (K : ℤ) * (a + 1) ∧
          (K : ℤ) * c ≤ z.im ∧ z.im < (K : ℤ) * (c + 1)) ∧
        ∃ p : GaussianInt, Prime p ∧ Zsqrtd.norm p ≤ 64 * (K : ℤ) ^ 2 ∧ p ^ 2 ∣ z}
      ≤ ((3 * K ^ 2 : ℕ) : ℕ∞)

def H2 : Prop :=
  ∀ K : ℕ, 0 < K → ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → ∀ b : ℕ → ℤ × ℤ,
    Set.InjOn b (Set.Iio l) →
    (∀ j : ℕ, j + 1 < l → |(b (j + 1)).1 - (b j).1| + |(b (j + 1)).2 - (b j).2| = 1) →
    (∀ j : ℕ, j < l → |(b j).1| ≤ (l : ℤ) ∧ |(b j).2| ≤ (l : ℤ)) →
    10 * Set.encard {z : GaussianInt | z ≠ 0 ∧
        (∃ j : ℕ, j < l ∧ (K : ℤ) * (b j).1 ≤ z.re ∧ z.re < (K : ℤ) * ((b j).1 + 1) ∧
          (K : ℤ) * (b j).2 ≤ z.im ∧ z.im < (K : ℤ) * ((b j).2 + 1)) ∧
        ∃ p : GaussianInt, Prime p ∧ (l : ℤ) ^ 7 < Zsqrtd.norm p ^ 10 ∧ p ^ 2 ∣ z}
      ≤ ((l * K ^ 2 : ℕ) : ℕ∞)

def H3 : Prop :=
  ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → ∀ b : ℕ → ℤ × ℤ,
    Set.InjOn b (Set.Iio l) →
    (∀ j : ℕ, j + 1 < l → |(b (j + 1)).1 - (b j).1| + |(b (j + 1)).2 - (b j).2| = 1) →
    4 * Set.encard {z : GaussianInt | z ≠ 0 ∧
        (∃ j : ℕ, j < l ∧ ((2 ^ k : ℕ) : ℤ) * (b j).1 ≤ z.re ∧
          z.re < ((2 ^ k : ℕ) : ℤ) * ((b j).1 + 1) ∧
          ((2 ^ k : ℕ) : ℤ) * (b j).2 ≤ z.im ∧ z.im < ((2 ^ k : ℕ) : ℤ) * ((b j).2 + 1)) ∧
        ∃ p : GaussianInt, Prime p ∧ 64 * ((2 : ℤ) ^ k) ^ 2 < Zsqrtd.norm p ∧
          Zsqrtd.norm p ^ 10 ≤ (l : ℤ) ^ 7 ∧ p ^ 2 ∣ z}
      ≤ ((l * (2 ^ k) ^ 2 : ℕ) : ℕ∞)

lemma union_bound {α : Type*} (S : ℕ → Set α) (m : ℕ)
    (h : ∀ j : ℕ, 5 * (S j).encard ≤ (m : ℕ∞)) :
    ∀ n : ℕ, 5 * Set.encard {z : α | ∃ j : ℕ, j < n ∧ z ∈ S j} ≤ ((n * m : ℕ) : ℕ∞) := by
  intro n
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hsub : {z : α | ∃ j : ℕ, j < n + 1 ∧ z ∈ S j} ⊆
        {z : α | ∃ j : ℕ, j < n ∧ z ∈ S j} ∪ S n := by
      rintro z ⟨j, hj, hz⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
      · exact Or.inl ⟨j, h, hz⟩
      · exact Or.inr (h ▸ hz)
    calc 5 * Set.encard {z : α | ∃ j : ℕ, j < n + 1 ∧ z ∈ S j}
        ≤ 5 * (Set.encard {z : α | ∃ j : ℕ, j < n ∧ z ∈ S j} + (S n).encard) :=
          by gcongr; exact (Set.encard_le_encard hsub).trans (Set.encard_union_le _ _)
      _ = 5 * Set.encard {z : α | ∃ j : ℕ, j < n ∧ z ∈ S j} + 5 * (S n).encard := mul_add _ _ _
      _ ≤ ((n * m : ℕ) : ℕ∞) + (m : ℕ∞) := add_le_add ih (h n)
      _ = (((n + 1) * m : ℕ) : ℕ∞) := by push_cast; ring

lemma cell_unique (K a a' x x' : ℤ) (hK : 0 < K) (hx : 0 ≤ x) (hx' : x < K) (hy : 0 ≤ x')
    (hy' : x' < K) (h : K * a + x = K * a' + x') : a = a' ∧ x = x' := by
  have e1 : a < a' + 1 := lt_of_mul_lt_mul_left (by linarith : K * a < K * (a' + 1)) hK.le
  have e2 : a' < a + 1 := lt_of_mul_lt_mul_left (by linarith : K * a' < K * (a + 1)) hK.le
  have e : a = a' := by omega
  subst e
  exact ⟨rfl, by linarith⟩

theorem main : H1 → H2 → H3 → OMA.R_mo_319175_R1.H1 := by
  intro h1 h2 h3
  obtain ⟨Ks, hs⟩ := h1
  obtain ⟨km, hm⟩ := h3
  obtain ⟨l₂, hmid⟩ := hm (km + Ks) (by omega)
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = 2 ^ (km + Ks) := ⟨_, rfl⟩
  rw [← hKdef] at hmid
  have hcast : (K : ℤ) = (2 : ℤ) ^ (km + Ks) := by rw [hKdef]; push_cast; rfl
  have hK1 : Ks ≤ K := by
    have : km + Ks < 2 ^ (km + Ks) := Nat.lt_two_pow_self
    omega
  have hKpos : 0 < K := by rw [hKdef]; positivity
  have hKz : (0 : ℤ) < (K : ℤ) := by exact_mod_cast hKpos
  obtain ⟨l₁, hlarge⟩ := h2 K hKpos
  refine ⟨K, hKpos, l₁ + l₂ + 1, ?_⟩
  intro l hl b hinj hadj hbd
  by_contra hcon
  have hns : ∀ j : ℕ, j < l → ∀ z : GaussianInt, (K : ℤ) * (b j).1 ≤ z.re →
      z.re < (K : ℤ) * ((b j).1 + 1) → (K : ℤ) * (b j).2 ≤ z.im →
      z.im < (K : ℤ) * ((b j).2 + 1) → ¬ Squarefree z :=
    fun j hj z a1 a2 a3 a4 hsq => hcon ⟨j, hj, z, hsq, a1, a2, a3, a4⟩
  have e1 := union_bound (fun j : ℕ => {z : GaussianInt |
      ((K : ℤ) * (b j).1 ≤ z.re ∧ z.re < (K : ℤ) * ((b j).1 + 1) ∧
        (K : ℤ) * (b j).2 ≤ z.im ∧ z.im < (K : ℤ) * ((b j).2 + 1)) ∧
      ∃ p : GaussianInt, Prime p ∧ Zsqrtd.norm p ≤ 64 * (K : ℤ) ^ 2 ∧ p ^ 2 ∣ z}) (3 * K ^ 2)
    (fun j => hs K hK1 (b j).1 (b j).2) l
  have e2 := hlarge l (by omega) b hinj hadj hbd
  have e3 := hmid l (by omega) b hinj hadj
  -- the l K^2 points of the boxes
  have e0 : ((l * K ^ 2 : ℕ) : ℕ∞) ≤ Set.encard {z : GaussianInt | ∃ j : ℕ, j < l ∧
      (K : ℤ) * (b j).1 ≤ z.re ∧ z.re < (K : ℤ) * ((b j).1 + 1) ∧
      (K : ℤ) * (b j).2 ≤ z.im ∧ z.im < (K : ℤ) * ((b j).2 + 1)} := by
    have hf : Function.Injective (fun t : Fin l × Fin K × Fin K =>
        (⟨(K : ℤ) * (b t.1).1 + ((t.2.1 : ℕ) : ℤ), (K : ℤ) * (b t.1).2 + ((t.2.2 : ℕ) : ℤ)⟩ :
          GaussianInt)) := by
      intro t t' h
      have hre : (K : ℤ) * (b t.1).1 + ((t.2.1 : ℕ) : ℤ) =
          (K : ℤ) * (b t'.1).1 + ((t'.2.1 : ℕ) : ℤ) := congrArg Zsqrtd.re h
      have him : (K : ℤ) * (b t.1).2 + ((t.2.2 : ℕ) : ℤ) =
          (K : ℤ) * (b t'.1).2 + ((t'.2.2 : ℕ) : ℤ) := congrArg Zsqrtd.im h
      obtain ⟨u1, u2⟩ := cell_unique K _ _ _ _ hKz (by positivity)
        (by exact_mod_cast t.2.1.isLt) (by positivity) (by exact_mod_cast t'.2.1.isLt) hre
      obtain ⟨v1, v2⟩ := cell_unique K _ _ _ _ hKz (by positivity)
        (by exact_mod_cast t.2.2.isLt) (by positivity) (by exact_mod_cast t'.2.2.isLt) him
      have hb : b t.1 = b t'.1 := Prod.ext u1 v1
      have ht : t.1 = t'.1 := Fin.ext (hinj t.1.isLt t'.1.isLt hb)
      have hx : t.2.1 = t'.2.1 := Fin.ext (by exact_mod_cast u2)
      have hy : t.2.2 = t'.2.2 := Fin.ext (by exact_mod_cast v2)
      exact Prod.ext ht (Prod.ext hx hy)
    have hsub : Set.range (fun t : Fin l × Fin K × Fin K =>
        (⟨(K : ℤ) * (b t.1).1 + ((t.2.1 : ℕ) : ℤ), (K : ℤ) * (b t.1).2 + ((t.2.2 : ℕ) : ℤ)⟩ :
          GaussianInt)) ⊆ {z : GaussianInt | ∃ j : ℕ, j < l ∧
        (K : ℤ) * (b j).1 ≤ z.re ∧ z.re < (K : ℤ) * ((b j).1 + 1) ∧
        (K : ℤ) * (b j).2 ≤ z.im ∧ z.im < (K : ℤ) * ((b j).2 + 1)} := by
      rintro z ⟨t, rfl⟩
      have q1 : ((t.2.1 : ℕ) : ℤ) < (K : ℤ) := by exact_mod_cast t.2.1.isLt
      have q2 : ((t.2.2 : ℕ) : ℤ) < (K : ℤ) := by exact_mod_cast t.2.2.isLt
      have q3 : (0 : ℤ) ≤ ((t.2.1 : ℕ) : ℤ) := by positivity
      have q4 : (0 : ℤ) ≤ ((t.2.2 : ℕ) : ℤ) := by positivity
      refine ⟨t.1, t.1.isLt, ?_, ?_, ?_, ?_⟩
      · show (K : ℤ) * (b t.1).1 ≤ (K : ℤ) * (b t.1).1 + ((t.2.1 : ℕ) : ℤ)
        linarith
      · show (K : ℤ) * (b t.1).1 + ((t.2.1 : ℕ) : ℤ) < (K : ℤ) * ((b t.1).1 + 1)
        linarith
      · show (K : ℤ) * (b t.1).2 ≤ (K : ℤ) * (b t.1).2 + ((t.2.2 : ℕ) : ℤ)
        linarith
      · show (K : ℤ) * (b t.1).2 + ((t.2.2 : ℕ) : ℤ) < (K : ℤ) * ((b t.1).2 + 1)
        linarith
    refine le_trans (le_of_eq ?_) (Set.encard_le_encard hsub)
    rw [← Set.image_univ, hf.encard_image, Set.encard_univ]
    simp [pow_two]
  -- every point of a bad box falls in one of the three ranges
  have hcov : {z : GaussianInt | ∃ j : ℕ, j < l ∧
      (K : ℤ) * (b j).1 ≤ z.re ∧ z.re < (K : ℤ) * ((b j).1 + 1) ∧
      (K : ℤ) * (b j).2 ≤ z.im ∧ z.im < (K : ℤ) * ((b j).2 + 1)} ⊆
      {z : GaussianInt | ∃ j : ℕ, j < l ∧ z ∈ (fun j : ℕ => {z : GaussianInt |
        ((K : ℤ) * (b j).1 ≤ z.re ∧ z.re < (K : ℤ) * ((b j).1 + 1) ∧
          (K : ℤ) * (b j).2 ≤ z.im ∧ z.im < (K : ℤ) * ((b j).2 + 1)) ∧
        ∃ p : GaussianInt, Prime p ∧ Zsqrtd.norm p ≤ 64 * (K : ℤ) ^ 2 ∧ p ^ 2 ∣ z}) j} ∪
      ({z : GaussianInt | z ≠ 0 ∧
        (∃ j : ℕ, j < l ∧ (K : ℤ) * (b j).1 ≤ z.re ∧ z.re < (K : ℤ) * ((b j).1 + 1) ∧
          (K : ℤ) * (b j).2 ≤ z.im ∧ z.im < (K : ℤ) * ((b j).2 + 1)) ∧
        ∃ p : GaussianInt, Prime p ∧ 64 * ((2 : ℤ) ^ (km + Ks)) ^ 2 < Zsqrtd.norm p ∧
          Zsqrtd.norm p ^ 10 ≤ (l : ℤ) ^ 7 ∧ p ^ 2 ∣ z} ∪
      {z : GaussianInt | z ≠ 0 ∧
        (∃ j : ℕ, j < l ∧ (K : ℤ) * (b j).1 ≤ z.re ∧ z.re < (K : ℤ) * ((b j).1 + 1) ∧
          (K : ℤ) * (b j).2 ≤ z.im ∧ z.im < (K : ℤ) * ((b j).2 + 1)) ∧
        ∃ p : GaussianInt, Prime p ∧ (l : ℤ) ^ 7 < Zsqrtd.norm p ^ 10 ∧
          p ^ 2 ∣ z}) := by
    rintro z ⟨j, hj, a1, a2, a3, a4⟩
    have hz := hns j hj z a1 a2 a3 a4
    by_cases h0 : z = 0
    · left
      have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
      have hp3 : Prime ((3 : ℕ) : GaussianInt) :=
        GaussianInt.prime_of_nat_prime_of_mod_four_eq_three 3 (by norm_num)
      refine ⟨j, hj, ⟨a1, a2, a3, a4⟩, ((3 : ℕ) : GaussianInt), hp3, ?_, ?_⟩
      · rw [Zsqrtd.norm_natCast]
        have hK1' : (1 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hKpos
        push_cast
        nlinarith
      · rw [h0]
        exact dvd_zero _
    · rw [squarefree_iff_irreducible_sq_not_dvd_of_ne_zero h0] at hz
      push Not at hz
      obtain ⟨x, hx, hdvd⟩ := hz
      have hxp : Prime x := hx.prime
      have hd : x ^ 2 ∣ z := by rwa [pow_two]
      rcases le_or_gt (Zsqrtd.norm x) (64 * (K : ℤ) ^ 2) with hsm | hbig
      · exact Or.inl ⟨j, hj, ⟨a1, a2, a3, a4⟩, x, hxp, hsm, hd⟩
      · rcases le_or_gt (Zsqrtd.norm x ^ 10) ((l : ℤ) ^ 7) with hmd | hlg
        · exact Or.inr (Or.inl ⟨h0, ⟨j, hj, a1, a2, a3, a4⟩, x, hxp, by rw [← hcast]; exact hbig, hmd, hd⟩)
        · exact Or.inr (Or.inr ⟨h0, ⟨j, hj, a1, a2, a3, a4⟩, x, hxp, hlg, hd⟩)
  have hsum := (Set.encard_le_encard hcov).trans
    ((Set.encard_union_le _ _).trans (add_le_add le_rfl (Set.encard_union_le _ _)))
  have key : (20 : ℕ∞) * ((l * K ^ 2 : ℕ) : ℕ∞) ≤ ((19 * (l * K ^ 2) : ℕ) : ℕ∞) := by
    refine le_trans (mul_le_mul' le_rfl (e0.trans hsum)) ?_
    rw [mul_add, mul_add]
    have t1 : (20 : ℕ∞) * _ ≤ ((12 * (l * K ^ 2) : ℕ) : ℕ∞) :=
      calc (20 : ℕ∞) * _ = 4 * (5 * _) := by ring
        _ ≤ 4 * ((l * (3 * K ^ 2) : ℕ) : ℕ∞) := mul_le_mul' le_rfl e1
        _ = _ := by push_cast; ring
    have t2 : (20 : ℕ∞) * _ ≤ ((5 * (l * K ^ 2) : ℕ) : ℕ∞) :=
      calc (20 : ℕ∞) * _ = 5 * (4 * _) := by ring
        _ ≤ 5 * ((l * K ^ 2 : ℕ) : ℕ∞) := mul_le_mul' le_rfl e3
        _ = _ := by push_cast; ring
    have t3 : (20 : ℕ∞) * _ ≤ ((2 * (l * K ^ 2) : ℕ) : ℕ∞) :=
      calc (20 : ℕ∞) * _ = 2 * (10 * _) := by ring
        _ ≤ 2 * ((l * K ^ 2 : ℕ) : ℕ∞) := mul_le_mul' le_rfl e2
        _ = _ := by push_cast; ring
    refine (add_le_add t1 (add_le_add t2 t3)).trans (le_of_eq ?_)
    push_cast; ring
  have key' : 20 * (l * K ^ 2) ≤ 19 * (l * K ^ 2) := by exact_mod_cast key
  have hpos : 0 < l * K ^ 2 := Nat.mul_pos (by omega) (pow_pos hKpos 2)
  omega

end OMA.R_mo_319175_R1_H1_R1

-- ===== Part 3: step mo-319175.R1.H1.R1.H1 (small primes) =====
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-319175.R1.H1.R1.H1.lean (via LTS Wiki)

section MoatSmallSection

-- Problem: step H1 of mo-319175.R1.H1.R1 (small primes)
-- Credit: @TheUnicat

-- Small primes: at most 3/5 of a box is divisible by `p²` with `N(p) ≤ 64 K²`

open Finset

namespace MoatSmall

open Classical

lemma norm_eq (z : GaussianInt) : Zsqrtd.norm z = z.re ^ 2 + z.im ^ 2 := by
  simp [Zsqrtd.norm_def]; ring

lemma gnorm_nonneg (z : GaussianInt) : 0 ≤ Zsqrtd.norm z := by
  rw [norm_eq]; positivity

lemma gnorm_pos {z : GaussianInt} (hz : z ≠ 0) : 0 < Zsqrtd.norm z :=
  GaussianInt.norm_pos.2 hz

lemma eq_zero_of_dvd_of_abs_lt {m x : ℤ} (hm : 0 < m) (h1 : m ∣ x) (h2 : |x| < m) : x = 0 := by
  obtain ⟨k, rfl⟩ := h1
  have hk : k = 0 := by
    by_contra hk
    have h3 : 1 ≤ |k| := Int.one_le_abs hk
    rw [abs_mul, abs_of_pos hm] at h2
    nlinarith
  rw [hk, mul_zero]

lemma div_eq_lt {g a c : ℕ} (hg : 0 < g) (h : a / g = c / g) : c < a + g := by
  have h1 := Nat.div_mul_le_self a g
  have h2 := Nat.lt_div_mul_add (a := c) hg
  rw [← h] at h2
  omega

/-- The points of the `K × K` box with corner `(K a, K c)`. -/
noncomputable def boxF (K : ℕ) (a c : ℤ) : Finset GaussianInt :=
  ((Ico ((K : ℤ) * a) ((K : ℤ) * a + K)) ×ˢ (Ico ((K : ℤ) * c) ((K : ℤ) * c + K))).image
    (fun t : ℤ × ℤ => (⟨t.1, t.2⟩ : GaussianInt))

lemma mem_boxF {K : ℕ} {a c : ℤ} {z : GaussianInt} : z ∈ boxF K a c ↔
    (K : ℤ) * a ≤ z.re ∧ z.re < (K : ℤ) * a + K ∧ (K : ℤ) * c ≤ z.im ∧ z.im < (K : ℤ) * c + K := by
  unfold boxF
  constructor
  · intro h
    obtain ⟨t, ht, rfl⟩ := mem_image.1 h
    rw [mem_product, mem_Ico, mem_Ico] at ht
    exact ⟨ht.1.1, ht.1.2, ht.2.1, ht.2.2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact mem_image.2 ⟨(z.re, z.im), mem_product.2 ⟨mem_Ico.2 ⟨h1, h2⟩, mem_Ico.2 ⟨h3, h4⟩⟩,
      Zsqrtd.ext rfl rfl⟩

/-- A set of box points whose rows are `e` apart and whose points in a row are `d` apart. -/
lemma count_rows {K : ℕ} {a c : ℤ} {d e : ℕ} (hd : 0 < d) (he : 0 < e) {T : Finset GaussianInt}
    (hT : T ⊆ boxF K a c) (hrow : ∀ z ∈ T, ∀ z' ∈ T, (e : ℤ) ∣ z'.im - z.im)
    (hcol : ∀ z ∈ T, ∀ z' ∈ T, z.im = z'.im → (d : ℤ) ∣ z'.re - z.re) :
    #T ≤ ((K - 1) / e + 1) * ((K - 1) / d + 1) := by
  have hmaps : ∀ z ∈ T, ((z.im - (K : ℤ) * c).toNat / e, (z.re - (K : ℤ) * a).toNat / d) ∈
      range ((K - 1) / e + 1) ×ˢ range ((K - 1) / d + 1) := by
    intro z hz
    obtain ⟨h1, h2, h3, h4⟩ := mem_boxF.1 (hT hz)
    refine mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right ?_)),
      mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right ?_))⟩ <;> omega
  have hinj : Set.InjOn (fun z : GaussianInt =>
      ((z.im - (K : ℤ) * c).toNat / e, (z.re - (K : ℤ) * a).toNat / d)) (T : Set GaussianInt) := by
    intro z hz z' hz' heq
    have hz1 := mem_boxF.1 (hT (by exact_mod_cast hz))
    have hz2 := mem_boxF.1 (hT (by exact_mod_cast hz'))
    have e1 := (Prod.mk.inj heq).1
    have e2 := (Prod.mk.inj heq).2
    have c1 := div_eq_lt he e1
    have c2 := div_eq_lt he e1.symm
    have c3 := div_eq_lt hd e2
    have c4 := div_eq_lt hd e2.symm
    have him : z'.im - z.im = 0 := by
      apply eq_zero_of_dvd_of_abs_lt (by exact_mod_cast he : (0 : ℤ) < e)
        (hrow z (by exact_mod_cast hz) z' (by exact_mod_cast hz'))
      rw [abs_lt]; constructor <;> omega
    have him' : z.im = z'.im := by omega
    have hre : z'.re - z.re = 0 := by
      apply eq_zero_of_dvd_of_abs_lt (by exact_mod_cast hd : (0 : ℤ) < d)
        (hcol z (by exact_mod_cast hz) z' (by exact_mod_cast hz') him')
      rw [abs_lt]; constructor <;> omega
    exact Zsqrtd.ext (by omega) him'
  have := card_le_card_of_injOn _ hmaps hinj
  simpa using this

/-- Multiples of `β ≠ 0`: rows are `e` apart, points in a row are `d` apart, and `N(β) ≤ d e`. -/
lemma lattice_rows {β : GaussianInt} (hβ : β ≠ 0) : ∃ d e : ℕ, 0 < d ∧ 0 < e ∧
    Zsqrtd.norm β ≤ (d : ℤ) * e ∧
    (∀ x y : ℤ, β ∣ (⟨x, y⟩ : GaussianInt) → (e : ℤ) ∣ y) ∧
    (∀ x x' y : ℤ, β ∣ (⟨x, y⟩ : GaussianInt) → β ∣ (⟨x', y⟩ : GaussianInt) →
      (d : ℤ) ∣ x' - x) := by
  have hnpos := gnorm_pos hβ
  have hβn : β ∣ ((Zsqrtd.norm β : ℤ) : GaussianInt) := by
    rw [Zsqrtd.norm_eq_mul_conj]; exact dvd_mul_right _ _
  -- the smallest positive integer divisible by `β`
  have hPd : ∃ d : ℕ, 0 < d ∧ β ∣ ((d : ℤ) : GaussianInt) :=
    ⟨(Zsqrtd.norm β).toNat, by omega, by rw [Int.toNat_of_nonneg hnpos.le]; exact hβn⟩
  -- the smallest positive height of a multiple of `β`
  have hPe : ∃ e : ℕ, 0 < e ∧ ∃ x : ℤ, β ∣ (⟨x, (e : ℤ)⟩ : GaussianInt) := by
    refine ⟨(Zsqrtd.norm β).toNat, by omega, 0, ?_⟩
    rw [Int.toNat_of_nonneg hnpos.le]
    have e : (⟨0, Zsqrtd.norm β⟩ : GaussianInt) =
        (⟨0, 1⟩ : GaussianInt) * ((Zsqrtd.norm β : ℤ) : GaussianInt) := by
      apply Zsqrtd.ext <;> simp
    rw [e]
    exact dvd_mul_of_dvd_right hβn _
  obtain ⟨hd0, hdβ⟩ := Nat.find_spec hPd
  obtain ⟨he0, x₀, hx₀⟩ := Nat.find_spec hPe
  refine ⟨Nat.find hPd, Nat.find hPe, hd0, he0, ?_, ?_, ?_⟩
  · -- determinant
    obtain ⟨s₁, hs₁⟩ := hdβ
    obtain ⟨s₂, hs₂⟩ := hx₀
    have r1 := congrArg Zsqrtd.re hs₁
    have i1 := congrArg Zsqrtd.im hs₁
    have r2 := congrArg Zsqrtd.re hs₂
    have i2 := congrArg Zsqrtd.im hs₂
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast] at r1 i1 r2 i2
    have hdet : ((Nat.find hPd : ℕ) : ℤ) * ((Nat.find hPe : ℕ) : ℤ) =
        Zsqrtd.norm β * (s₁.re * s₂.im - s₁.im * s₂.re) := by
      rw [norm_eq]
      have : ((Nat.find hPd : ℕ) : ℤ) * ((Nat.find hPe : ℕ) : ℤ) =
          ((Nat.find hPd : ℕ) : ℤ) * ((Nat.find hPe : ℕ) : ℤ) - 0 * x₀ := by ring
      rw [this]
      nth_rewrite 1 [r1]
      nth_rewrite 1 [i2]
      nth_rewrite 1 [i1]
      nth_rewrite 1 [r2]
      ring
    have hpos : (0 : ℤ) < ((Nat.find hPd : ℕ) : ℤ) * ((Nat.find hPe : ℕ) : ℤ) := by positivity
    exact Int.le_of_dvd hpos ⟨_, hdet⟩
  · intro x y hxy
    have hk : β ∣ (⟨x - y / (Nat.find hPe : ℕ) * x₀, y % (Nat.find hPe : ℕ)⟩ : GaussianInt) := by
      have e : (⟨x - y / (Nat.find hPe : ℕ) * x₀, y % (Nat.find hPe : ℕ)⟩ : GaussianInt) =
          ⟨x, y⟩ - ((y / (Nat.find hPe : ℕ) : ℤ) : GaussianInt) * ⟨x₀, (Nat.find hPe : ℕ)⟩ := by
        apply Zsqrtd.ext
        · simp
        · simp only [Zsqrtd.im_sub, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
          have := Int.mul_ediv_add_emod y (Nat.find hPe : ℕ)
          linarith
      rw [e]
      exact dvd_sub hxy (dvd_mul_of_dvd_right hx₀ _)
    have hr0 := Int.emod_nonneg y (by exact_mod_cast he0.ne' : ((Nat.find hPe : ℕ) : ℤ) ≠ 0)
    have hr1 := Int.emod_lt_of_pos y (by exact_mod_cast he0 : (0 : ℤ) < ((Nat.find hPe : ℕ) : ℤ))
    by_contra hnd
    have hrne : y % (Nat.find hPe : ℕ) ≠ 0 := fun h => hnd (Int.dvd_of_emod_eq_zero h)
    have hmin := Nat.find_min hPe (m := (y % (Nat.find hPe : ℕ)).toNat) (by omega)
    apply hmin
    refine ⟨by omega, x - y / (Nat.find hPe : ℕ) * x₀, ?_⟩
    rw [Int.toNat_of_nonneg hr0]
    exact hk
  · intro x x' y h1 h2
    have hk : β ∣ ((x' - x : ℤ) : GaussianInt) := by
      have e : ((x' - x : ℤ) : GaussianInt) = (⟨x', y⟩ : GaussianInt) - ⟨x, y⟩ := by
        apply Zsqrtd.ext <;> simp
      rw [e]
      exact dvd_sub h2 h1
    have hk2 : β ∣ (((x' - x) % (Nat.find hPd : ℕ) : ℤ) : GaussianInt) := by
      have e : (((x' - x) % (Nat.find hPd : ℕ) : ℤ) : GaussianInt) =
          ((x' - x : ℤ) : GaussianInt) - (((x' - x) / (Nat.find hPd : ℕ) : ℤ) : GaussianInt) *
            (((Nat.find hPd : ℕ) : ℤ) : GaussianInt) := by
        have := Int.mul_ediv_add_emod (x' - x) (Nat.find hPd : ℕ)
        have h3 : (x' - x) % (Nat.find hPd : ℕ) =
            (x' - x) - (x' - x) / (Nat.find hPd : ℕ) * (Nat.find hPd : ℕ) := by linarith
        rw [h3]
        push_cast
        ring
      rw [e]
      exact dvd_sub hk (dvd_mul_of_dvd_right hdβ _)
    have hr0 := Int.emod_nonneg (x' - x)
      (by exact_mod_cast hd0.ne' : ((Nat.find hPd : ℕ) : ℤ) ≠ 0)
    have hr1 := Int.emod_lt_of_pos (x' - x)
      (by exact_mod_cast hd0 : (0 : ℤ) < ((Nat.find hPd : ℕ) : ℤ))
    by_contra hnd
    have hrne : (x' - x) % (Nat.find hPd : ℕ) ≠ 0 := fun h => hnd (Int.dvd_of_emod_eq_zero h)
    have hmin := Nat.find_min hPd (m := ((x' - x) % (Nat.find hPd : ℕ)).toNat) (by omega)
    apply hmin
    refine ⟨by omega, ?_⟩
    rw [Int.toNat_of_nonneg hr0]
    exact hk2

/-- Exact count, up to boundary terms, of the multiples of `β` in a box. -/
lemma lattice_count {β : GaussianInt} (hβ : β ≠ 0) {K : ℕ} (hK : 1 ≤ K) (a c : ℤ) :
    (#((boxF K a c).filter (fun z => β ∣ z)) : ℚ) ≤
      (K : ℚ) ^ 2 / (Zsqrtd.norm β : ℚ) + 2 * K + 1 := by
  obtain ⟨d, e, hd, he, hde, hrow, hcol⟩ := lattice_rows hβ
  have hcount := count_rows (K := K) (a := a) (c := c) hd he
    (T := (boxF K a c).filter (fun z => β ∣ z)) (filter_subset _ _)
    (fun z hz z' hz' => dvd_sub (hrow z'.re z'.im (mem_filter.1 hz').2)
      (hrow z.re z.im (mem_filter.1 hz).2))
    (fun z hz z' hz' him => hcol z.re z'.re z.im (mem_filter.1 hz).2
      (by rw [him]; exact (mem_filter.1 hz').2))
  have hnpos : (0 : ℚ) < (Zsqrtd.norm β : ℚ) := by exact_mod_cast gnorm_pos hβ
  have hdq : (1 : ℚ) ≤ d := by exact_mod_cast hd
  have heq : (1 : ℚ) ≤ e := by exact_mod_cast he
  have hdeq : (Zsqrtd.norm β : ℚ) ≤ (d : ℚ) * e := by exact_mod_cast hde
  have hKq : (0 : ℚ) ≤ K := by positivity
  have h1 : (((K - 1) / e + 1 : ℕ) : ℚ) ≤ (K : ℚ) / e + 1 := by
    push_cast
    have : (((K - 1) / e : ℕ) : ℚ) ≤ ((K - 1 : ℕ) : ℚ) / e := Nat.cast_div_le
    have h2 : ((K - 1 : ℕ) : ℚ) ≤ K := by exact_mod_cast Nat.sub_le K 1
    have h3 : ((K - 1 : ℕ) : ℚ) / e ≤ (K : ℚ) / e := by gcongr
    linarith
  have h2 : (((K - 1) / d + 1 : ℕ) : ℚ) ≤ (K : ℚ) / d + 1 := by
    push_cast
    have : (((K - 1) / d : ℕ) : ℚ) ≤ ((K - 1 : ℕ) : ℚ) / d := Nat.cast_div_le
    have h2 : ((K - 1 : ℕ) : ℚ) ≤ K := by exact_mod_cast Nat.sub_le K 1
    have h3 : ((K - 1 : ℕ) : ℚ) / d ≤ (K : ℚ) / d := by gcongr
    linarith
  have h3 : (K : ℚ) / e ≤ K := div_le_self hKq heq
  have h4 : (K : ℚ) / d ≤ K := div_le_self hKq hdq
  have h5 : (K : ℚ) / e * ((K : ℚ) / d) ≤ (K : ℚ) ^ 2 / (Zsqrtd.norm β : ℚ) := by
    rw [div_mul_div_comm, ← pow_two]
    apply div_le_div_of_nonneg_left (by positivity) hnpos
    linarith [mul_comm (d : ℚ) (e : ℚ)]
  calc (#((boxF K a c).filter (fun z => β ∣ z)) : ℚ)
      ≤ ((((K - 1) / e + 1) * ((K - 1) / d + 1) : ℕ) : ℚ) := by exact_mod_cast hcount
    _ = (((K - 1) / e + 1 : ℕ) : ℚ) * (((K - 1) / d + 1 : ℕ) : ℚ) := by push_cast; ring
    _ ≤ ((K : ℚ) / e + 1) * ((K : ℚ) / d + 1) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (K : ℚ) / e * ((K : ℚ) / d) + (K : ℚ) / e + (K : ℚ) / d + 1 := by ring
    _ ≤ (K : ℚ) ^ 2 / (Zsqrtd.norm β : ℚ) + 2 * K + 1 := by linarith

/-- A lattice of large covolume has at most one point in a box. -/
lemma far_count {β : GaussianInt} {K : ℕ} (hβ : 2 * (K : ℤ) ^ 2 ≤ Zsqrtd.norm β) (a c : ℤ) :
    #((boxF K a c).filter (fun z => β ∣ z)) ≤ 1 := by
  rw [card_le_one]
  intro z hz z' hz'
  rw [mem_filter] at hz hz'
  by_contra hne
  obtain ⟨t, ht⟩ := dvd_sub hz'.2 hz.2
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [mul_zero] at ht
    exact hne (sub_eq_zero.1 ht).symm
  have h1 : Zsqrtd.norm β ≤ Zsqrtd.norm (z' - z) := by
    rw [ht, Zsqrtd.norm_mul]
    have := gnorm_pos ht0
    have hb := gnorm_nonneg β
    nlinarith
  obtain ⟨a1, a2, a3, a4⟩ := mem_boxF.1 hz.1
  obtain ⟨b1, b2, b3, b4⟩ := mem_boxF.1 hz'.1
  rw [norm_eq (z' - z), Zsqrtd.re_sub, Zsqrtd.im_sub] at h1
  have s1 : (z'.re - z.re) ^ 2 < (K : ℤ) ^ 2 := sq_lt_sq' (by linarith) (by linarith)
  have s2 : (z'.im - z.im) ^ 2 < (K : ℤ) ^ 2 := sq_lt_sq' (by linarith) (by linarith)
  linarith

/-- Multiples of a rational integer `N` in a box. -/
lemma int_count {N K : ℕ} (hN : 0 < N) (a c : ℤ) :
    #((boxF K a c).filter (fun z => ((N : ℤ) : GaussianInt) ∣ z)) ≤
      ((K - 1) / N + 1) * ((K - 1) / N + 1) := by
  apply count_rows hN hN (filter_subset _ _)
  · intro z hz z' hz'
    exact dvd_sub ((Zsqrtd.intCast_dvd _ _).1 (mem_filter.1 hz').2).2
      ((Zsqrtd.intCast_dvd _ _).1 (mem_filter.1 hz).2).2
  · intro z hz z' hz' _
    exact dvd_sub ((Zsqrtd.intCast_dvd _ _).1 (mem_filter.1 hz').2).1
      ((Zsqrtd.intCast_dvd _ _).1 (mem_filter.1 hz).2).1

/-- Norm of a Gaussian integer as a natural number. -/
def nn (z : GaussianInt) : ℕ := (Zsqrtd.norm z).natAbs

lemma nn_mul (a b : GaussianInt) : nn (a * b) = nn a * nn b := by
  unfold nn; rw [Zsqrtd.norm_mul, Int.natAbs_mul]

lemma nn_natCast (q : ℕ) : nn (q : GaussianInt) = q * q := by
  unfold nn; rw [Zsqrtd.norm_natCast, Int.natAbs_mul, Int.natAbs_natCast]

lemma norm_eq_nn (z : GaussianInt) : Zsqrtd.norm z = ((nn z : ℕ) : ℤ) := by
  unfold nn; rw [Int.natAbs_of_nonneg (gnorm_nonneg z)]

lemma nn_pos {z : GaussianInt} (hz : z ≠ 0) : 0 < nn z := by
  have := gnorm_pos hz
  rw [norm_eq_nn] at this
  exact_mod_cast this

lemma mul_star_of_nn_one {e : GaussianInt} (h : nn e = 1) : e * star e = 1 := by
  rw [← Zsqrtd.norm_eq_mul_conj, norm_eq_nn, h]; simp

/-- Every Gaussian prime divides a rational prime not exceeding its norm. -/
lemma prime_dvd_rat {π : GaussianInt} (hπ : Prime π) :
    ∃ q : ℕ, q.Prime ∧ π ∣ (q : GaussianInt) ∧ q ≤ nn π := by
  have hnn0 : nn π ≠ 0 := (nn_pos hπ.ne_zero).ne'
  have hcast : ((nn π : ℕ) : GaussianInt) = π * star π := by
    rw [← Zsqrtd.norm_eq_mul_conj, norm_eq_nn]; push_cast; rfl
  have hdvd : π ∣ ((nn π).primeFactorsList.map (fun q : ℕ => (q : GaussianInt))).prod := by
    rw [← Nat.cast_list_prod, Nat.prod_primeFactorsList hnn0, hcast]
    exact dvd_mul_right _ _
  obtain ⟨a, ha, hda⟩ := hπ.dvd_prod_iff.1 hdvd
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
  exact ⟨q, Nat.prime_of_mem_primeFactorsList hq, hda,
    Nat.le_of_dvd (Nat.pos_of_ne_zero hnn0) (Nat.dvd_of_mem_primeFactorsList hq)⟩

lemma rat_dvd_nn {q : ℕ} (hq : q.Prime) {ρ : GaussianInt} (hρ : Prime ρ)
    (h : ρ ∣ (q : GaussianInt)) : q ∣ nn ρ := by
  obtain ⟨d, hd⟩ := h
  have h1 : nn ρ ∣ q ^ 2 := ⟨nn d, by rw [← nn_mul, ← hd, nn_natCast, pow_two]⟩
  obtain ⟨m, _, hmeq⟩ := (Nat.dvd_prime_pow hq).1 h1
  have hne1 : nn ρ ≠ 1 := fun h => hρ.not_unit (Zsqrtd.norm_eq_one_iff.1 h)
  rcases m with _ | m
  · rw [pow_zero] at hmeq; exact absurd hmeq hne1
  · rw [hmeq, pow_succ]; exact dvd_mul_left _ _

/-- The squares of the Gaussian primes above a rational prime `q` generate at most two
lattices, each of covolume at least `q²`. -/
lemma gens (q : ℕ) : ∃ B : Finset GaussianInt, #B ≤ 2 ∧
    (∀ β ∈ B, β ≠ 0 ∧ (q : ℤ) ^ 2 ≤ Zsqrtd.norm β) ∧
    (q.Prime → ∀ π : GaussianInt, Prime π → π ∣ (q : GaussianInt) → ∀ z : GaussianInt,
      π ^ 2 ∣ z → ∃ β ∈ B, β ∣ z) := by
  by_cases hex : q.Prime ∧ ∃ π₁ : GaussianInt, Prime π₁ ∧ π₁ ∣ (q : GaussianInt)
  · obtain ⟨hq, π₁, hp₁, c₁, hc₁⟩ := hex
    refine ⟨({π₁ ^ 2, c₁ ^ 2} : Finset GaussianInt).filter
      (fun β => β ≠ 0 ∧ (q : ℤ) ^ 2 ≤ Zsqrtd.norm β), (card_filter_le _ _).trans card_le_two,
      fun β hβ => (mem_filter.1 hβ).2, ?_⟩
    intro _ π hπ hdvd z hz
    have hn : nn π₁ * nn c₁ = q * q := by rw [← nn_mul, ← hc₁, nn_natCast]
    have hqπ := rat_dvd_nn hq hπ hdvd
    have hnormsq : ∀ w : GaussianInt, w ≠ 0 → q ≤ nn w → (q : ℤ) ^ 2 ≤ Zsqrtd.norm (w ^ 2) := by
      intro w _ hw
      rw [pow_two w, Zsqrtd.norm_mul, norm_eq_nn, pow_two]
      have : (q : ℤ) ≤ ((nn w : ℕ) : ℤ) := by exact_mod_cast hw
      exact mul_le_mul this this (by positivity) (by positivity)
    rcases hπ.dvd_or_dvd (hc₁ ▸ hdvd : π ∣ π₁ * c₁) with h | h
    · have hassoc := hπ.associated_of_dvd hp₁ h
      have h1 : π₁ ^ 2 ∣ z := (pow_dvd_pow_of_dvd hassoc.symm.dvd 2).trans hz
      have hq1 : q ≤ nn π₁ :=
        Nat.le_of_dvd (nn_pos hp₁.ne_zero) (rat_dvd_nn hq hp₁ ⟨c₁, hc₁⟩)
      exact ⟨π₁ ^ 2, mem_filter.2 ⟨by simp, pow_ne_zero 2 hp₁.ne_zero,
        hnormsq π₁ hp₁.ne_zero hq1⟩, h1⟩
    · obtain ⟨e, he⟩ := h
      obtain ⟨s, hs⟩ := rat_dvd_nn hq hp₁ ⟨c₁, hc₁⟩
      obtain ⟨t, ht⟩ := hqπ
      have hprod : nn π₁ * (nn π * nn e) = q * q := by rw [← nn_mul, ← he]; exact hn
      have hq0 := hq.pos
      have hste : s * t * nn e = 1 := by
        have h2 : q * q * (s * t * nn e) = q * q * 1 := by
          rw [hs, ht] at hprod
          calc q * q * (s * t * nn e) = q * s * (q * t * nn e) := by ring
            _ = q * q := hprod
            _ = q * q * 1 := (mul_one _).symm
        exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hq0 hq0) h2
      have hne : nn e = 1 := Nat.dvd_one.1 ⟨s * t, by rw [mul_comm]; exact hste.symm⟩
      have h1 := mul_star_of_nn_one hne
      have e' : π = c₁ * star e := by rw [he, mul_assoc, h1, mul_one]
      have hc0 : c₁ ≠ 0 := by
        intro hc
        rw [hc, zero_mul] at e'
        exact hπ.ne_zero e'
      have hc1 : c₁ ^ 2 ∣ z := (pow_dvd_pow_of_dvd ⟨star e, e'⟩ 2).trans hz
      have hqc : q ≤ nn c₁ := by
        have : nn c₁ = nn π := by rw [he, nn_mul, hne, mul_one]
        rw [this]
        exact Nat.le_of_dvd (nn_pos hπ.ne_zero) ⟨t, ht⟩
      exact ⟨c₁ ^ 2, mem_filter.2 ⟨by simp, pow_ne_zero 2 hc0, hnormsq c₁ hc0 hqc⟩, hc1⟩
  · refine ⟨∅, by simp, by simp, ?_⟩
    intro hq π hπ hdvd
    exact absurd ⟨hq, π, hπ, hdvd⟩ hex

/-- Primes above 2: their squares are multiples of 2. -/
lemma two_case {π : GaussianInt} (hπ : Prime π) (h : π ∣ ((2 : ℕ) : GaussianInt))
    {z : GaussianInt} (hz : π ^ 2 ∣ z) : ((2 : ℤ) : GaussianInt) ∣ z := by
  obtain ⟨c, hc⟩ := h
  have hn : nn π * nn c = 2 * 2 := by rw [← nn_mul, ← hc, nn_natCast]
  obtain ⟨t, ht⟩ := rat_dvd_nn Nat.prime_two hπ ⟨c, hc⟩
  have hπ2 : ((2 : ℤ) : GaussianInt) ∣ π ^ 2 := by
    have htc : t * nn c = 2 := by
      rw [ht] at hn
      have : 2 * (t * nn c) = 2 * 2 := by linarith
      omega
    have ht12 : t = 1 ∨ t = 2 := by
      have h1 : t ∣ 2 := ⟨nn c, htc.symm⟩
      have h2 := Nat.le_of_dvd (by norm_num) h1
      have h3 : t ≠ 0 := by rintro rfl; omega
      omega
    rcases ht12 with rfl | rfl
    · -- nn π = 2
      have h2 : π.re ^ 2 + π.im ^ 2 = 2 := by
        have := norm_eq_nn π
        rw [norm_eq, ht] at this
        exact_mod_cast this
      have hr : -1 ≤ π.re ∧ π.re ≤ 1 := by constructor <;> nlinarith [sq_nonneg π.im]
      have hi : -1 ≤ π.im ∧ π.im ≤ 1 := by constructor <;> nlinarith [sq_nonneg π.re]
      have hr1 : π.re ^ 2 = 1 := by
        have : π.re = -1 ∨ π.re = 0 ∨ π.re = 1 := by omega
        rcases this with h | h | h <;> rw [h] at h2 ⊢ <;> norm_num at h2 ⊢
        have : π.im = -1 ∨ π.im = 0 ∨ π.im = 1 := by omega
        rcases this with h' | h' | h' <;> rw [h'] at h2 <;> norm_num at h2
      have hi1 : π.im ^ 2 = 1 := by linarith
      refine ⟨⟨0, π.re * π.im⟩, ?_⟩
      apply Zsqrtd.ext
      · simp only [pow_two, Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
        nlinarith
      · simp only [pow_two, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
        ring
    · -- nn π = 4, so π is 2 times a unit
      have hc1 : nn c = 1 := by omega
      have h1 := mul_star_of_nn_one hc1
      have e : π = ((2 : ℕ) : GaussianInt) * star c := by rw [hc, mul_assoc, h1, mul_one]
      have h2 : ((2 : ℤ) : GaussianInt) ∣ π := ⟨star c, by rw [e]; push_cast; ring⟩
      exact h2.trans (dvd_pow_self π (by norm_num))
  exact hπ2.trans hz

/-- Primes above 3: their squares are multiples of 9. -/
lemma three_case {π : GaussianInt} (hπ : Prime π) (h : π ∣ ((3 : ℕ) : GaussianInt))
    {z : GaussianInt} (hz : π ^ 2 ∣ z) : ((9 : ℤ) : GaussianInt) ∣ z := by
  obtain ⟨c, hc⟩ := h
  have hn : nn π * nn c = 3 * 3 := by rw [← nn_mul, ← hc, nn_natCast]
  obtain ⟨t, ht⟩ := rat_dvd_nn Nat.prime_three hπ ⟨c, hc⟩
  have htc : t * nn c = 3 := by
    rw [ht] at hn
    have : 3 * (t * nn c) = 3 * 3 := by linarith
    omega
  have ht13 : t = 1 ∨ t = 3 := by
    have h1 : t ∣ 3 := ⟨nn c, htc.symm⟩
    exact (Nat.dvd_prime Nat.prime_three).1 h1
  rcases ht13 with rfl | rfl
  · -- nn π = 3 is impossible
    exfalso
    have h2 : π.re ^ 2 + π.im ^ 2 = 3 := by
      have := norm_eq_nn π
      rw [norm_eq, ht] at this
      exact_mod_cast this
    have hr : -1 ≤ π.re ∧ π.re ≤ 1 := by constructor <;> nlinarith [sq_nonneg π.im]
    have hi : -1 ≤ π.im ∧ π.im ≤ 1 := by constructor <;> nlinarith [sq_nonneg π.re]
    nlinarith
  · have hc1 : nn c = 1 := by omega
    have h1 := mul_star_of_nn_one hc1
    have e : π = ((3 : ℕ) : GaussianInt) * star c := by rw [hc, mul_assoc, h1, mul_one]
    have h2 : ((3 : ℤ) : GaussianInt) ∣ π := ⟨star c, by rw [e]; push_cast; ring⟩
    have h3 : ((9 : ℤ) : GaussianInt) = ((3 : ℤ) : GaussianInt) ^ 2 := by push_cast; norm_num
    rw [h3]
    exact (pow_dvd_pow_of_dvd h2 2).trans hz

/-- Dyadic Chebyshev bound for rational primes, from `primorial n < 4 ^ n`. -/
lemma rat_cheb (j : ℕ) : j * #((range (2 ^ (j + 1) + 1)).filter Nat.Prime) ≤ 16 * 2 ^ j := by
  rcases Nat.lt_or_ge j 2 with hj | hj
  · have hc : #((range (2 ^ (j + 1) + 1)).filter Nat.Prime) ≤ 2 ^ (j + 1) + 1 :=
      (card_filter_le _ _).trans (by simp)
    interval_cases j
    · simp
    · norm_num at hc ⊢; omega
  -- h = j / 2 ≥ 1
  obtain ⟨h, hh⟩ : ∃ h, h = j / 2 := ⟨_, rfl⟩
  have hh1 : 1 ≤ h := by omega
  have hsplit := card_filter_add_card_filter_not (s := (range (2 ^ (j + 1) + 1)).filter Nat.Prime)
    (fun p => 2 ^ h < p)
  have hsmall : #(((range (2 ^ (j + 1) + 1)).filter Nat.Prime).filter (fun p => ¬ 2 ^ h < p)) ≤
      2 ^ h + 1 := by
    have hsub : ((range (2 ^ (j + 1) + 1)).filter Nat.Prime).filter (fun p => ¬ 2 ^ h < p) ⊆
        range (2 ^ h + 1) := by
      intro p hp
      rw [mem_filter] at hp
      rw [mem_range]
      omega
    exact (card_le_card hsub).trans (by simp)
  have hbig : h * #(((range (2 ^ (j + 1) + 1)).filter Nat.Prime).filter (fun p => 2 ^ h < p)) <
      2 * 2 ^ (j + 1) := by
    have h1 : (2 ^ h) ^ #(((range (2 ^ (j + 1) + 1)).filter Nat.Prime).filter
        (fun p => 2 ^ h < p)) ≤
        ∏ p ∈ ((range (2 ^ (j + 1) + 1)).filter Nat.Prime).filter (fun p => 2 ^ h < p), p := by
      rw [← prod_const]
      apply prod_le_prod'
      intro p hp
      rw [mem_filter] at hp
      exact hp.2.le
    have h2 : ∏ p ∈ ((range (2 ^ (j + 1) + 1)).filter Nat.Prime).filter (fun p => 2 ^ h < p), p ≤
        primorial (2 ^ (j + 1)) := by
      unfold primorial
      apply prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
      intro p hp _
      rw [mem_filter] at hp
      exact hp.2.one_lt.le
    have h3 := primorial_lt_four_pow (2 ^ (j + 1)) (by positivity)
    have h4 : (2 : ℕ) ^ (h * #(((range (2 ^ (j + 1) + 1)).filter Nat.Prime).filter
        (fun p => 2 ^ h < p))) < 2 ^ (2 * 2 ^ (j + 1)) := by
      calc (2 : ℕ) ^ (h * #(((range (2 ^ (j + 1) + 1)).filter Nat.Prime).filter
            (fun p => 2 ^ h < p))) = (2 ^ h) ^ #(((range (2 ^ (j + 1) + 1)).filter Nat.Prime).filter
            (fun p => 2 ^ h < p)) := pow_mul _ _ _
        _ ≤ primorial (2 ^ (j + 1)) := h1.trans h2
        _ < 4 ^ (2 ^ (j + 1)) := h3
        _ = 2 ^ (2 * 2 ^ (j + 1)) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 h4
  have hx1 : h < 2 ^ h := Nat.lt_two_pow_self
  have hx2 : 2 ^ h * 2 ^ h ≤ 2 ^ j := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hx3 : 2 ≤ 2 ^ h := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh1
  have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  have hj3 : j ≤ 3 * h := by omega
  have hj2 : j ≤ 2 * h + 1 := by omega
  obtain ⟨x, hx⟩ : ∃ x, x = 2 ^ h := ⟨_, rfl⟩
  rw [← hx] at hsmall hx1 hx2 hx3 hsplit hbig
  obtain ⟨B, hB⟩ : ∃ B, B = #(((range (2 ^ (j + 1) + 1)).filter Nat.Prime).filter
    (fun p => x < p)) := ⟨_, rfl⟩
  obtain ⟨Sm, hSm⟩ : ∃ Sm, Sm = #(((range (2 ^ (j + 1) + 1)).filter Nat.Prime).filter
    (fun p => ¬ x < p)) := ⟨_, rfl⟩
  rw [← hB] at hbig hsplit
  rw [← hSm] at hsmall hsplit
  rw [← hsplit, mul_add]
  have a1 : j * B ≤ 3 * h * B := Nat.mul_le_mul_right B hj3
  have a2 : j * Sm ≤ (2 * h + 1) * (x + 1) := Nat.mul_le_mul hj2 hsmall
  have a3 : (2 * h + 1) * (x + 1) ≤ 2 * x * (x + 1) := Nat.mul_le_mul_right _ (by omega)
  have a4 : 2 * x * (x + 1) ≤ 3 * (x * x) := by nlinarith
  rw [hpow] at hbig
  have a5 : 3 * h * B = 3 * (h * B) := by ring
  linarith

/-- Chebyshev: the number of rational primes up to `X` is at most `16 X / m` when `2^m ≤ X`. -/
lemma pi_bound {m X : ℕ} (hX : 2 ^ m ≤ X) : m * #((range (X + 1)).filter Nat.Prime) ≤ 16 * X := by
  have hX0 : X ≠ 0 := by
    have : 0 < 2 ^ m := by positivity
    omega
  have h1 : 2 ^ Nat.log 2 X ≤ X := Nat.pow_log_le_self 2 hX0
  have h2 : X < 2 ^ (Nat.log 2 X + 1) := Nat.lt_pow_succ_log_self (by norm_num) X
  have h3 : m ≤ Nat.log 2 X := (Nat.le_log_iff_pow_le (by norm_num) hX0).2 hX
  have hsub : (range (X + 1)).filter Nat.Prime ⊆
      (range (2 ^ (Nat.log 2 X + 1) + 1)).filter Nat.Prime := by
    intro q hq
    rw [mem_filter, mem_range] at hq ⊢
    exact ⟨by omega, hq.2⟩
  calc m * #((range (X + 1)).filter Nat.Prime)
      ≤ Nat.log 2 X * #((range (2 ^ (Nat.log 2 X + 1) + 1)).filter Nat.Prime) :=
        Nat.mul_le_mul h3 (card_le_card hsub)
    _ ≤ 16 * 2 ^ Nat.log 2 X := rat_cheb _
    _ ≤ 16 * X := Nat.mul_le_mul_left _ h1

lemma tele (X : ℕ) (hX : 10 ≤ X) : ∑ n ∈ Icc 11 X, (1 : ℚ) / (n : ℚ) ^ 2 ≤ 1 / 10 - 1 / X := by
  induction X, hX using Nat.le_induction with
  | base => norm_num
  | succ X hX ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hXq : (10 : ℚ) ≤ X := by exact_mod_cast hX
    have hstep : (1 : ℚ) / ((X + 1 : ℕ) : ℚ) ^ 2 ≤ 1 / (X : ℚ) - 1 / ((X + 1 : ℕ) : ℚ) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- The sum of `1/q²` over primes `q ≥ 5`. -/
lemma prime_sum (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime ∧ 5 ≤ q) :
    ∑ q ∈ P, (1 : ℚ) / (q : ℚ) ^ 2 ≤ 1 / 25 + 1 / 49 + 1 / 10 := by
  have hsub : P ⊆ ({5, 7} : Finset ℕ) ∪ Icc 11 (P.sup id + 10) := by
    intro q hq
    obtain ⟨hqp, hq5⟩ := hP q hq
    have hle : q ≤ P.sup id := le_sup (f := id) hq
    by_cases h11 : 11 ≤ q
    · exact mem_union_right _ (mem_Icc.2 ⟨h11, by omega⟩)
    · refine mem_union_left _ ?_
      have : q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · exact absurd hqp (by norm_num)
      · simp
      · exact absurd hqp (by norm_num)
      · exact absurd hqp (by norm_num)
      · exact absurd hqp (by norm_num)
  have hdisj : Disjoint ({5, 7} : Finset ℕ) (Icc 11 (P.sup id + 10)) := by
    rw [disjoint_left]
    intro x hx hx'
    rw [mem_Icc] at hx'
    simp at hx
    omega
  calc ∑ q ∈ P, (1 : ℚ) / (q : ℚ) ^ 2
      ≤ ∑ q ∈ ({5, 7} : Finset ℕ) ∪ Icc 11 (P.sup id + 10), (1 : ℚ) / (q : ℚ) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ q ∈ ({5, 7} : Finset ℕ), (1 : ℚ) / (q : ℚ) ^ 2 +
        ∑ q ∈ Icc 11 (P.sup id + 10), (1 : ℚ) / (q : ℚ) ^ 2 := sum_union hdisj
    _ ≤ (1 / 25 + 1 / 49) + 1 / 10 := by
        refine add_le_add (le_of_eq ?_) ?_
        · rw [sum_pair (by norm_num)]; norm_num
        · have h := tele (P.sup id + 10) (by omega)
          have hpos : (0 : ℚ) ≤ 1 / ((P.sup id + 10 : ℕ) : ℚ) := by positivity
          linarith

lemma cast_half_le (K N : ℕ) : (((K - 1) / N + 1 : ℕ) : ℚ) ≤ (K : ℚ) / N + 1 := by
  push_cast
  have h1 : (((K - 1) / N : ℕ) : ℚ) ≤ ((K - 1 : ℕ) : ℚ) / N := Nat.cast_div_le
  have h2 : ((K - 1 : ℕ) : ℚ) ≤ K := by exact_mod_cast Nat.sub_le K 1
  have h3 : ((K - 1 : ℕ) : ℚ) / N ≤ (K : ℚ) / N := by gcongr
  linarith

set_option maxHeartbeats 2000000 in
/-- **Small primes.** In any `K × K` box, at most `3/5` of the points are divisible by `p²` for
a Gaussian prime `p` of norm at most `64 K²`, once `K` is large. -/
theorem small_primes : ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ a c : ℤ,
    5 * Set.encard {z : GaussianInt |
        ((K : ℤ) * a ≤ z.re ∧ z.re < (K : ℤ) * (a + 1) ∧
          (K : ℤ) * c ≤ z.im ∧ z.im < (K : ℤ) * (c + 1)) ∧
        ∃ p : GaussianInt, Prime p ∧ Zsqrtd.norm p ≤ 64 * (K : ℤ) ^ 2 ∧ p ^ 2 ∣ z}
      ≤ ((3 * K ^ 2 : ℕ) : ℕ∞) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 1000000 ≤ m := ⟨1000000, le_refl _⟩
  refine ⟨2 ^ m, fun K hK a c => ?_⟩
  have hK1 : 1 ≤ K := le_trans Nat.one_le_two_pow hK
  have hKm : m < K := lt_of_lt_of_le Nat.lt_two_pow_self hK
  choose B hB using gens
  have hcover : {z : GaussianInt |
      ((K : ℤ) * a ≤ z.re ∧ z.re < (K : ℤ) * (a + 1) ∧
        (K : ℤ) * c ≤ z.im ∧ z.im < (K : ℤ) * (c + 1)) ∧
      ∃ p : GaussianInt, Prime p ∧ Zsqrtd.norm p ≤ 64 * (K : ℤ) ^ 2 ∧ p ^ 2 ∣ z} ⊆
      (((boxF K a c).filter (fun z => ((2 : ℤ) : GaussianInt) ∣ z) ∪
        (boxF K a c).filter (fun z => ((9 : ℤ) : GaussianInt) ∣ z) ∪
        ((Ico 5 (64 * K ^ 2 + 1)).filter Nat.Prime).biUnion
          (fun q => (B q).biUnion (fun β => (boxF K a c).filter (fun z => β ∣ z))) :
          Finset GaussianInt) : Set GaussianInt) := by
    rintro z ⟨⟨a1, a2, a3, a4⟩, p, hp, hpn, hpz⟩
    have hzbox : z ∈ boxF K a c := mem_boxF.2 ⟨a1, by linarith, a3, by linarith⟩
    obtain ⟨q, hq, hpq, hqle⟩ := prime_dvd_rat hp
    have hq64 : q ≤ 64 * K ^ 2 := by
      have h1 : ((nn p : ℕ) : ℤ) ≤ ((64 * K ^ 2 : ℕ) : ℤ) := by
        rw [← norm_eq_nn]; push_cast; exact hpn
      have h2 : nn p ≤ 64 * K ^ 2 := by exact_mod_cast h1
      exact hqle.trans h2
    have h2le := hq.two_le
    rcases (by omega : q = 2 ∨ q = 3 ∨ q = 4 ∨ 5 ≤ q) with rfl | rfl | rfl | h5
    · exact mem_coe.2 (mem_union_left _ (mem_union_left _
        (mem_filter.2 ⟨hzbox, two_case hp hpq hpz⟩)))
    · exact mem_coe.2 (mem_union_left _ (mem_union_right _
        (mem_filter.2 ⟨hzbox, three_case hp hpq hpz⟩)))
    · exact absurd hq (by norm_num)
    · obtain ⟨β, hβ, hβz⟩ := (hB q).2.2 hq p hp hpq z hpz
      exact mem_coe.2 (mem_union_right _ (mem_biUnion.2 ⟨q,
        mem_filter.2 ⟨mem_Ico.2 ⟨h5, by omega⟩, hq⟩,
        mem_biUnion.2 ⟨β, hβ, mem_filter.2 ⟨hzbox, hβz⟩⟩⟩))
  -- cardinality of the cover
  have hcard : #((boxF K a c).filter (fun z => ((2 : ℤ) : GaussianInt) ∣ z) ∪
        (boxF K a c).filter (fun z => ((9 : ℤ) : GaussianInt) ∣ z) ∪
        ((Ico 5 (64 * K ^ 2 + 1)).filter Nat.Prime).biUnion
          (fun q => (B q).biUnion (fun β => (boxF K a c).filter (fun z => β ∣ z)))) ≤
      #((boxF K a c).filter (fun z => ((2 : ℤ) : GaussianInt) ∣ z)) +
      #((boxF K a c).filter (fun z => ((9 : ℤ) : GaussianInt) ∣ z)) +
      ∑ q ∈ (Ico 5 (64 * K ^ 2 + 1)).filter Nat.Prime,
        ∑ β ∈ B q, #((boxF K a c).filter (fun z => β ∣ z)) :=
    (card_union_le _ _).trans (add_le_add (card_union_le _ _)
      (card_biUnion_le.trans (sum_le_sum (fun q _ => card_biUnion_le))))
  have hKq : (1 : ℚ) ≤ K := by exact_mod_cast hK1
  have c2 : (#((boxF K a c).filter (fun z => ((2 : ℤ) : GaussianInt) ∣ z)) : ℚ) ≤
      ((K : ℚ) / 2 + 1) ^ 2 := by
    have h := int_count (N := 2) (K := K) (by norm_num) a c
    have h' : (#((boxF K a c).filter (fun z => ((2 : ℤ) : GaussianInt) ∣ z)) : ℚ) ≤
        (((K - 1) / 2 + 1 : ℕ) : ℚ) * (((K - 1) / 2 + 1 : ℕ) : ℚ) := by exact_mod_cast h
    have h1 := cast_half_le K 2
    have h0 : (0 : ℚ) ≤ (((K - 1) / 2 + 1 : ℕ) : ℚ) := by positivity
    calc _ ≤ (((K - 1) / 2 + 1 : ℕ) : ℚ) * (((K - 1) / 2 + 1 : ℕ) : ℚ) := h'
      _ ≤ ((K : ℚ) / (2 : ℕ) + 1) * ((K : ℚ) / (2 : ℕ) + 1) :=
          mul_le_mul h1 h1 h0 (by positivity)
      _ = ((K : ℚ) / 2 + 1) ^ 2 := by push_cast; ring
  have c9 : (#((boxF K a c).filter (fun z => ((9 : ℤ) : GaussianInt) ∣ z)) : ℚ) ≤
      ((K : ℚ) / 9 + 1) ^ 2 := by
    have h := int_count (N := 9) (K := K) (by norm_num) a c
    have h' : (#((boxF K a c).filter (fun z => ((9 : ℤ) : GaussianInt) ∣ z)) : ℚ) ≤
        (((K - 1) / 9 + 1 : ℕ) : ℚ) * (((K - 1) / 9 + 1 : ℕ) : ℚ) := by exact_mod_cast h
    have h1 := cast_half_le K 9
    have h0 : (0 : ℚ) ≤ (((K - 1) / 9 + 1 : ℕ) : ℚ) := by positivity
    calc _ ≤ (((K - 1) / 9 + 1 : ℕ) : ℚ) * (((K - 1) / 9 + 1 : ℕ) : ℚ) := h'
      _ ≤ ((K : ℚ) / (9 : ℕ) + 1) * ((K : ℚ) / (9 : ℕ) + 1) :=
          mul_le_mul h1 h1 h0 (by positivity)
      _ = ((K : ℚ) / 9 + 1) ^ 2 := by push_cast; ring
  -- one rational prime
  have hq : ∀ q ∈ (Ico 5 (64 * K ^ 2 + 1)).filter Nat.Prime,
      (∑ β ∈ B q, (#((boxF K a c).filter (fun z => β ∣ z)) : ℚ)) ≤
      if q < 2 * K then 2 * (K : ℚ) ^ 2 * (1 / (q : ℚ) ^ 2) + (4 * K + 2) else 2 := by
    intro q hqQ
    rw [mem_filter, mem_Ico] at hqQ
    have hq5 : (5 : ℚ) ≤ q := by exact_mod_cast hqQ.1.1
    have hBc : (#(B q) : ℚ) ≤ 2 := by exact_mod_cast (hB q).1
    split_ifs with hlt
    · have hb : ∀ β ∈ B q, (#((boxF K a c).filter (fun z => β ∣ z)) : ℚ) ≤
          (K : ℚ) ^ 2 * (1 / (q : ℚ) ^ 2) + (2 * K + 1) := by
        intro β hβ
        obtain ⟨hβ0, hβn⟩ := (hB q).2.1 β hβ
        have h1 := lattice_count hβ0 hK1 a c
        have hnq : (q : ℚ) ^ 2 ≤ (Zsqrtd.norm β : ℚ) := by exact_mod_cast hβn
        have h2 : (K : ℚ) ^ 2 / (Zsqrtd.norm β : ℚ) ≤ (K : ℚ) ^ 2 * (1 / (q : ℚ) ^ 2) := by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hnq
        linarith
      calc (∑ β ∈ B q, (#((boxF K a c).filter (fun z => β ∣ z)) : ℚ))
          ≤ ∑ _β ∈ B q, ((K : ℚ) ^ 2 * (1 / (q : ℚ) ^ 2) + (2 * K + 1)) := sum_le_sum hb
        _ = #(B q) * ((K : ℚ) ^ 2 * (1 / (q : ℚ) ^ 2) + (2 * K + 1)) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ 2 * ((K : ℚ) ^ 2 * (1 / (q : ℚ) ^ 2) + (2 * K + 1)) :=
            mul_le_mul_of_nonneg_right hBc (by positivity)
        _ = 2 * (K : ℚ) ^ 2 * (1 / (q : ℚ) ^ 2) + (4 * K + 2) := by ring
    · have hb : ∀ β ∈ B q, (#((boxF K a c).filter (fun z => β ∣ z)) : ℚ) ≤ 1 := by
        intro β hβ
        obtain ⟨_, hβn⟩ := (hB q).2.1 β hβ
        have hqK : (2 * K : ℤ) ≤ q := by exact_mod_cast (not_lt.1 hlt)
        have h2 : 2 * (K : ℤ) ^ 2 ≤ Zsqrtd.norm β := by
          have hK0 : (0 : ℤ) ≤ K := by positivity
          nlinarith
        exact_mod_cast far_count h2 a c
      calc (∑ β ∈ B q, (#((boxF K a c).filter (fun z => β ∣ z)) : ℚ))
          ≤ ∑ _β ∈ B q, (1 : ℚ) := sum_le_sum hb
        _ = #(B q) := by rw [sum_const, nsmul_eq_mul, mul_one]
        _ ≤ 2 := hBc
  -- split the primes at `2 K`
  set Q := (Ico 5 (64 * K ^ 2 + 1)).filter Nat.Prime with hQdef
  have hsumq : (∑ q ∈ Q, ∑ β ∈ B q, (#((boxF K a c).filter (fun z => β ∣ z)) : ℚ)) ≤
      2 * (K : ℚ) ^ 2 * (1 / 25 + 1 / 49 + 1 / 10) +
        (4 * K + 2) * #(Q.filter (fun q => q < 2 * K)) +
        2 * #(Q.filter (fun q => ¬ q < 2 * K)) := by
    have hps := prime_sum (Q.filter (fun q => q < 2 * K)) (fun q hq' => by
      have h := mem_filter.1 (mem_of_mem_filter q hq')
      rw [mem_Ico] at h
      exact ⟨h.2, h.1.1⟩)
    have hps' : 2 * (K : ℚ) ^ 2 * ∑ q ∈ Q.filter (fun q => q < 2 * K), (1 / (q : ℚ) ^ 2) ≤
        2 * (K : ℚ) ^ 2 * (1 / 25 + 1 / 49 + 1 / 10) :=
      mul_le_mul_of_nonneg_left hps (by positivity)
    calc (∑ q ∈ Q, ∑ β ∈ B q, (#((boxF K a c).filter (fun z => β ∣ z)) : ℚ))
        ≤ ∑ q ∈ Q, (if q < 2 * K then 2 * (K : ℚ) ^ 2 * (1 / (q : ℚ) ^ 2) + (4 * K + 2)
            else 2) := sum_le_sum hq
      _ = ∑ q ∈ Q.filter (fun q => q < 2 * K),
            (2 * (K : ℚ) ^ 2 * (1 / (q : ℚ) ^ 2) + (4 * K + 2)) +
          ∑ q ∈ Q.filter (fun q => ¬ q < 2 * K), (2 : ℚ) := sum_ite _ _
      _ = 2 * (K : ℚ) ^ 2 * ∑ q ∈ Q.filter (fun q => q < 2 * K), (1 / (q : ℚ) ^ 2) +
          (4 * K + 2) * #(Q.filter (fun q => q < 2 * K)) +
          2 * #(Q.filter (fun q => ¬ q < 2 * K)) := by
          rw [sum_add_distrib, ← mul_sum, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
          ring
      _ ≤ 2 * (K : ℚ) ^ 2 * (1 / 25 + 1 / 49 + 1 / 10) +
          (4 * K + 2) * #(Q.filter (fun q => q < 2 * K)) +
          2 * #(Q.filter (fun q => ¬ q < 2 * K)) := by linarith
  have hπ1 : (m : ℚ) * #(Q.filter (fun q => q < 2 * K)) ≤ 32 * K := by
    have hsub : Q.filter (fun q => q < 2 * K) ⊆ (range (2 * K + 1)).filter Nat.Prime := by
      intro q hq'
      rw [mem_filter] at hq'
      have h := mem_filter.1 hq'.1
      exact mem_filter.2 ⟨mem_range.2 (by omega), h.2⟩
    have h1 := pi_bound (m := m) (X := 2 * K) (le_trans hK (by omega))
    have h2 := (Nat.mul_le_mul_left m (card_le_card hsub)).trans h1
    have h3 : ((m * #(Q.filter (fun q => q < 2 * K)) : ℕ) : ℚ) ≤ ((16 * (2 * K) : ℕ) : ℚ) := by
      exact_mod_cast h2
    push_cast at h3
    linarith
  have hπ2 : (m : ℚ) * #(Q.filter (fun q => ¬ q < 2 * K)) ≤ 1024 * (K : ℚ) ^ 2 := by
    have hsub : Q.filter (fun q => ¬ q < 2 * K) ⊆
        (range (64 * K ^ 2 + 1)).filter Nat.Prime := by
      intro q hq'
      have h := mem_filter.1 (mem_of_mem_filter q hq')
      rw [mem_Ico] at h
      exact mem_filter.2 ⟨mem_range.2 h.1.2, h.2⟩
    have hX : 2 ^ m ≤ 64 * K ^ 2 := le_trans hK (by nlinarith)
    have h1 := pi_bound (m := m) (X := 64 * K ^ 2) hX
    have h2 := (Nat.mul_le_mul_left m (card_le_card hsub)).trans h1
    have h3 : ((m * #(Q.filter (fun q => ¬ q < 2 * K)) : ℕ) : ℚ) ≤
        ((16 * (64 * K ^ 2) : ℕ) : ℚ) := by exact_mod_cast h2
    push_cast at h3
    linarith
  have hm6 : (1000000 : ℚ) ≤ m := by exact_mod_cast hm
  have hK6 : (1000000 : ℚ) ≤ K := by exact_mod_cast (le_trans hm hKm.le)
  have hn1 : (0 : ℚ) ≤ #(Q.filter (fun q => q < 2 * K)) := by positivity
  have hn2 : (0 : ℚ) ≤ #(Q.filter (fun q => ¬ q < 2 * K)) := by positivity
  have a1 : 1000000 * (#(Q.filter (fun q => q < 2 * K)) : ℚ) ≤ 32 * K := by
    have := mul_le_mul_of_nonneg_right hm6 hn1
    linarith
  have a2 : 1000000 * (#(Q.filter (fun q => ¬ q < 2 * K)) : ℚ) ≤ 1024 * (K : ℚ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hm6 hn2
    linarith
  have a3 : 1000000 * ((4 * (K : ℚ) + 2) * #(Q.filter (fun q => q < 2 * K))) ≤
      (4 * (K : ℚ) + 2) * (32 * K) := by
    have := mul_le_mul_of_nonneg_left a1 (by positivity : (0 : ℚ) ≤ 4 * (K : ℚ) + 2)
    linarith
  have hKK : 1000000 * (K : ℚ) ≤ (K : ℚ) ^ 2 := by nlinarith
  have h0 : (#((boxF K a c).filter (fun z => ((2 : ℤ) : GaussianInt) ∣ z) ∪
        (boxF K a c).filter (fun z => ((9 : ℤ) : GaussianInt) ∣ z) ∪
        Q.biUnion (fun q => (B q).biUnion (fun β => (boxF K a c).filter (fun z => β ∣ z))) :
          Finset GaussianInt) : ℚ) ≤
      (#((boxF K a c).filter (fun z => ((2 : ℤ) : GaussianInt) ∣ z)) : ℚ) +
      (#((boxF K a c).filter (fun z => ((9 : ℤ) : GaussianInt) ∣ z)) : ℚ) +
      ∑ q ∈ Q, ∑ β ∈ B q, (#((boxF K a c).filter (fun z => β ∣ z)) : ℚ) := by
    exact_mod_cast hcard
  have hfinalQ : 5 * (#((boxF K a c).filter (fun z => ((2 : ℤ) : GaussianInt) ∣ z) ∪
        (boxF K a c).filter (fun z => ((9 : ℤ) : GaussianInt) ∣ z) ∪
        Q.biUnion (fun q => (B q).biUnion (fun β => (boxF K a c).filter (fun z => β ∣ z))) :
          Finset GaussianInt) : ℚ) ≤ 3 * (K : ℚ) ^ 2 := by
    have e2 : ((K : ℚ) / 2 + 1) ^ 2 = (K : ℚ) ^ 2 / 4 + K + 1 := by ring
    have e9 : ((K : ℚ) / 9 + 1) ^ 2 = (K : ℚ) ^ 2 / 81 + 2 * K / 9 + 1 := by ring
    have e3 : (4 * (K : ℚ) + 2) * (32 * K) = 128 * (K : ℚ) ^ 2 + 64 * K := by ring
    rw [e2] at c2
    rw [e9] at c9
    rw [e3] at a3
    have hK2 : (0 : ℚ) ≤ (K : ℚ) ^ 2 := by positivity
    have b3 : (4 * (K : ℚ) + 2) * #(Q.filter (fun q => q < 2 * K)) ≤ (K : ℚ) ^ 2 / 5000 := by
      linarith only [a3, hKK, hK2]
    have b4 : 2 * (#(Q.filter (fun q => ¬ q < 2 * K)) : ℚ) ≤ (K : ℚ) ^ 2 / 400 := by
      linarith only [a2, hK2]
    have b5 : (K : ℚ) + 1 + (2 * K / 9 + 1) ≤ (K : ℚ) ^ 2 / 100000 := by
      linarith only [hKK, hK6, hK2]
    have b6 : 2 * (K : ℚ) ^ 2 * (1 / 25 + 1 / 49 + 1 / 10) = (786 / 2450) * (K : ℚ) ^ 2 := by ring
    rw [b6] at hsumq
    have t1 : (∑ q ∈ Q, ∑ β ∈ B q, (#((boxF K a c).filter (fun z => β ∣ z)) : ℚ)) ≤
        (786 / 2450) * (K : ℚ) ^ 2 + (K : ℚ) ^ 2 / 5000 + (K : ℚ) ^ 2 / 400 := by
      linarith only [hsumq, b3, b4]
    have t2 : (#((boxF K a c).filter (fun z => ((2 : ℤ) : GaussianInt) ∣ z)) : ℚ) +
        (#((boxF K a c).filter (fun z => ((9 : ℤ) : GaussianInt) ∣ z)) : ℚ) ≤
        (K : ℚ) ^ 2 / 4 + (K : ℚ) ^ 2 / 81 + (K : ℚ) ^ 2 / 100000 := by
      linarith only [c2, c9, b5]
    have t3 := h0.trans (add_le_add t2 t1)
    have t4 : (K : ℚ) ^ 2 / 4 + (K : ℚ) ^ 2 / 81 + (K : ℚ) ^ 2 / 100000 +
        ((786 / 2450) * (K : ℚ) ^ 2 + (K : ℚ) ^ 2 / 5000 + (K : ℚ) ^ 2 / 400) ≤
        (3 / 5) * (K : ℚ) ^ 2 := by linarith only [hK2]
    have t5 := t3.trans t4
    have t6 := mul_le_mul_of_nonneg_left t5 (by norm_num : (0 : ℚ) ≤ 5)
    exact le_trans t6 (le_of_eq (by ring))
  have hfinalN : 5 * #((boxF K a c).filter (fun z => ((2 : ℤ) : GaussianInt) ∣ z) ∪
        (boxF K a c).filter (fun z => ((9 : ℤ) : GaussianInt) ∣ z) ∪
        Q.biUnion (fun q => (B q).biUnion (fun β => (boxF K a c).filter (fun z => β ∣ z)))) ≤
      3 * K ^ 2 := by exact_mod_cast hfinalQ
  calc 5 * Set.encard {z : GaussianInt |
        ((K : ℤ) * a ≤ z.re ∧ z.re < (K : ℤ) * (a + 1) ∧
          (K : ℤ) * c ≤ z.im ∧ z.im < (K : ℤ) * (c + 1)) ∧
        ∃ p : GaussianInt, Prime p ∧ Zsqrtd.norm p ≤ 64 * (K : ℤ) ^ 2 ∧ p ^ 2 ∣ z}
      ≤ 5 * ((#((boxF K a c).filter (fun z => ((2 : ℤ) : GaussianInt) ∣ z) ∪
        (boxF K a c).filter (fun z => ((9 : ℤ) : GaussianInt) ∣ z) ∪
        Q.biUnion (fun q => (B q).biUnion (fun β => (boxF K a c).filter (fun z => β ∣ z))) :
          Finset GaussianInt) : ℕ) : ℕ∞) := by
        refine mul_le_mul' le_rfl ?_
        refine (Set.encard_le_encard hcover).trans ?_
        rw [Set.encard_coe_eq_coe_finsetCard]
    _ = ((5 * #((boxF K a c).filter (fun z => ((2 : ℤ) : GaussianInt) ∣ z) ∪
        (boxF K a c).filter (fun z => ((9 : ℤ) : GaussianInt) ∣ z) ∪
        Q.biUnion (fun q => (B q).biUnion (fun β => (boxF K a c).filter (fun z => β ∣ z))) :
          Finset GaussianInt) : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ ((3 * K ^ 2 : ℕ) : ℕ∞) := by exact_mod_cast hfinalN

end MoatSmall

end MoatSmallSection

-- ===== Part 4: step mo-319175.R1.H1.R1.H2 (large primes) =====
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-319175.R1.H1.R1.H2.lean (via LTS Wiki)

section MoatLargeSection

-- Problem: step H2 of mo-319175.R1.H1.R1 (large primes)
-- Credit: @TheUnicat

-- Large primes: few multiples of `p²` along a path when `N(p)^10 > l^7`

open Finset

namespace MoatLarge

open Classical

/-- `z` lies in the `K × K` box with index `q`. -/
def inBox (K : ℕ) (q : ℤ × ℤ) (z : GaussianInt) : Prop :=
  (K : ℤ) * q.1 ≤ z.re ∧ z.re < (K : ℤ) * (q.1 + 1) ∧
    (K : ℤ) * q.2 ≤ z.im ∧ z.im < (K : ℤ) * (q.2 + 1)

/-- The first `l` terms of `b` form a nearest-neighbour path. -/
def IsPath (b : ℕ → ℤ × ℤ) (l : ℕ) : Prop :=
  ∀ j : ℕ, j + 1 < l → |(b (j + 1)).1 - (b j).1| + |(b (j + 1)).2 - (b j).2| = 1

lemma norm_eq (z : GaussianInt) : Zsqrtd.norm z = z.re ^ 2 + z.im ^ 2 := by
  simp [Zsqrtd.norm_def]; ring

lemma norm_nonneg' (z : GaussianInt) : 0 ≤ Zsqrtd.norm z := by
  rw [norm_eq]; positivity

lemma one_le_norm {z : GaussianInt} (hz : z ≠ 0) : 1 ≤ Zsqrtd.norm z := by
  have := GaussianInt.norm_pos.2 hz
  omega

lemma path_dist {b : ℕ → ℤ × ℤ} {l : ℕ} (hb : IsPath b l) :
    ∀ d j : ℕ, j + d < l →
      |(b (j + d)).1 - (b j).1| ≤ d ∧ |(b (j + d)).2 - (b j).2| ≤ d := by
  intro d
  induction d with
  | zero => intro j _; simp
  | succ d ih =>
    intro j hj
    obtain ⟨h1, h2⟩ := ih j (by omega)
    have hs := hb (j + d) (by omega)
    have e : j + (d + 1) = j + d + 1 := by omega
    rw [e]
    have n1 := abs_nonneg ((b (j + d + 1)).1 - (b (j + d)).1)
    have n2 := abs_nonneg ((b (j + d + 1)).2 - (b (j + d)).2)
    constructor
    · calc |(b (j + d + 1)).1 - (b j).1|
          = |((b (j + d + 1)).1 - (b (j + d)).1) + ((b (j + d)).1 - (b j).1)| := by ring_nf
        _ ≤ |(b (j + d + 1)).1 - (b (j + d)).1| + |(b (j + d)).1 - (b j).1| := abs_add_le _ _
        _ ≤ 1 + d := by linarith
        _ = ((d + 1 : ℕ) : ℤ) := by push_cast; ring
    · calc |(b (j + d + 1)).2 - (b j).2|
          = |((b (j + d + 1)).2 - (b (j + d)).2) + ((b (j + d)).2 - (b j).2)| := by ring_nf
        _ ≤ |(b (j + d + 1)).2 - (b (j + d)).2| + |(b (j + d)).2 - (b j).2| := abs_add_le _ _
        _ ≤ 1 + d := by linarith
        _ = ((d + 1 : ℕ) : ℤ) := by push_cast; ring

/-- Points in boxes `j₁ ≤ j₂` of a path are close. -/
lemma pts_close {K : ℕ} {b : ℕ → ℤ × ℤ} {l : ℕ} (hb : IsPath b l) {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂)
    (h2 : j₂ < l) {z z' : GaussianInt} (hz : inBox K (b j₁) z) (hz' : inBox K (b j₂) z') :
    |z'.re - z.re| < ((j₂ - j₁ + 1 : ℕ) : ℤ) * K ∧ |z'.im - z.im| < ((j₂ - j₁ + 1 : ℕ) : ℤ) * K := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  obtain ⟨h1, h2'⟩ := path_dist hb d j₁ h2
  have e : j₁ + d - j₁ + 1 = d + 1 := by omega
  rw [e]
  obtain ⟨a1, a2, a3, a4⟩ := hz
  obtain ⟨b1, b2, b3, b4⟩ := hz'
  have hK : (0 : ℤ) ≤ (K : ℤ) := by positivity
  rw [abs_le] at h1 h2'
  have u1 := mul_le_mul_of_nonneg_left h1.1 hK
  have u2 := mul_le_mul_of_nonneg_left h1.2 hK
  have u3 := mul_le_mul_of_nonneg_left h2'.1 hK
  have u4 := mul_le_mul_of_nonneg_left h2'.2 hK
  push_cast
  constructor
  · rw [abs_lt]; constructor <;> nlinarith
  · rw [abs_lt]; constructor <;> nlinarith

lemma norm_close {K : ℕ} {b : ℕ → ℤ × ℤ} {l : ℕ} (hb : IsPath b l) {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂)
    (h2 : j₂ < l) {z z' : GaussianInt} (hz : inBox K (b j₁) z) (hz' : inBox K (b j₂) z') :
    Zsqrtd.norm (z' - z) < 2 * (((j₂ - j₁ + 1 : ℕ) : ℤ) * K) ^ 2 := by
  obtain ⟨h1, h2⟩ := pts_close hb h12 h2 hz hz'
  rw [norm_eq, Zsqrtd.re_sub, Zsqrtd.im_sub]
  have s1 := sq_lt_sq' (abs_lt.1 h1).1 (abs_lt.1 h1).2
  have s2 := sq_lt_sq' (abs_lt.1 h2).1 (abs_lt.1 h2).2
  linarith

/-- Sup norm of a Gaussian integer. -/
def sup (u : GaussianInt) : ℕ := max u.re.natAbs u.im.natAbs

/-- The nine Gaussian integers with coordinates in `[-1, 1]`. -/
noncomputable def ebox1 : Finset GaussianInt :=
  ((Icc (-1 : ℤ) 1) ×ˢ (Icc (-1 : ℤ) 1)).image (fun t : ℤ × ℤ => (⟨t.1, t.2⟩ : GaussianInt))

lemma card_ebox1 : #ebox1 ≤ 9 := by
  unfold ebox1
  refine card_image_le.trans ?_
  rw [card_product]; simp

lemma mem_ebox1 {e : GaussianInt} (he : Zsqrtd.norm e ≤ 1) : e ∈ ebox1 := by
  rw [norm_eq] at he
  have h1 : -1 ≤ e.re ∧ e.re ≤ 1 := by constructor <;> nlinarith [sq_nonneg e.im]
  have h2 : -1 ≤ e.im ∧ e.im ≤ 1 := by constructor <;> nlinarith [sq_nonneg e.re]
  exact mem_image.2 ⟨(e.re, e.im), mem_product.2 ⟨mem_Icc.2 h1, mem_Icc.2 h2⟩, Zsqrtd.ext rfl rfl⟩

lemma sup_sq_le (u : GaussianInt) : ((sup u : ℕ) : ℤ) ^ 2 ≤ Zsqrtd.norm u := by
  rw [norm_eq]
  unfold sup
  rcases le_total u.re.natAbs u.im.natAbs with h | h
  · rw [max_eq_right h, Int.natCast_natAbs, sq_abs]; nlinarith [sq_nonneg u.re]
  · rw [max_eq_left h, Int.natCast_natAbs, sq_abs]; nlinarith [sq_nonneg u.im]

lemma sup_pos {u : GaussianInt} (hu : u ≠ 0) : 1 ≤ sup u := by
  unfold sup
  by_contra h
  push Not at h
  have h1 : u.re.natAbs = 0 := by omega
  have h2 : u.im.natAbs = 0 := by omega
  exact hu (Zsqrtd.ext (Int.natAbs_eq_zero.1 h1) (Int.natAbs_eq_zero.1 h2))

/-- Two square roots of nearby multiples of `u` differ, up to sign, by a tiny amount. -/
lemma two_roots {m : ℤ} {w w₀ u : GaussianInt} (hm : 0 ≤ m) (hw : m < Zsqrtd.norm w)
    (hw₀ : m < Zsqrtd.norm w₀) (hu : u ≠ 0)
    (h : Zsqrtd.norm (w ^ 2 * u - w₀ ^ 2 * u) < 8 * m * Zsqrtd.norm u) :
    Zsqrtd.norm (w - w₀) ≤ 1 ∨ Zsqrtd.norm (w + w₀) ≤ 1 := by
  have e : w ^ 2 * u - w₀ ^ 2 * u = (w - w₀) * (w + w₀) * u := by ring
  rw [e, Zsqrtd.norm_mul, Zsqrtd.norm_mul] at h
  have hu1 := one_le_norm hu
  have n1 := norm_nonneg' (w - w₀)
  have n2 := norm_nonneg' (w + w₀)
  have hprod : Zsqrtd.norm (w - w₀) * Zsqrtd.norm (w + w₀) < 8 * m := by
    by_contra hcon
    push Not at hcon
    have := mul_le_mul_of_nonneg_right hcon (norm_nonneg' u)
    linarith
  have par : Zsqrtd.norm (w - w₀) + Zsqrtd.norm (w + w₀) =
      2 * Zsqrtd.norm w + 2 * Zsqrtd.norm w₀ := by
    simp only [norm_eq, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_add, Zsqrtd.im_add]; ring
  by_contra hcon
  push Not at hcon
  obtain ⟨c1, c2⟩ := hcon
  nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ Zsqrtd.norm (w - w₀) - 2)
    (by linarith : (0 : ℤ) ≤ Zsqrtd.norm (w + w₀) - 2)]

lemma div_eq_lt {g a c : ℕ} (hg : 0 < g) (h : a / g = c / g) : c < a + g := by
  have h1 := Nat.div_mul_le_self a g
  have h2 := Nat.lt_div_mul_add (a := c) hg
  rw [← h] at h2
  omega

/-- For a fixed `u` and a fixed block of the path, the points `w² u` with `N(w) > m` lie in a
set of at most 18 elements. -/
lemma block_set {K : ℕ} {b : ℕ → ℤ × ℤ} {l : ℕ} (hb : IsPath b l) {m g : ℕ} (hg0 : 0 < g)
    (hg : (g * K) ^ 2 ≤ 4 * m) {u : GaussianInt} (hu : u ≠ 0) (r : ℕ) :
    ∃ F : Finset GaussianInt, #F ≤ 18 ∧ ∀ (w : GaussianInt) (j : ℕ), (m : ℤ) < Zsqrtd.norm w →
      j < l → j / (sup u * g) = r → inBox K (b j) (w ^ 2 * u) → w ^ 2 * u ∈ F := by
  have hs := sup_pos hu
  have hsg : 0 < sup u * g := Nat.mul_pos hs hg0
  by_cases hex : ∃ (w₀ : GaussianInt) (j₀ : ℕ), (m : ℤ) < Zsqrtd.norm w₀ ∧ j₀ < l ∧
      j₀ / (sup u * g) = r ∧ inBox K (b j₀) (w₀ ^ 2 * u)
  · obtain ⟨w₀, j₀, hw₀, hj₀, hr₀, hbox₀⟩ := hex
    refine ⟨ebox1.image (fun e => (w₀ + e) ^ 2 * u) ∪ ebox1.image (fun e => (-w₀ + e) ^ 2 * u),
      ?_, ?_⟩
    · calc #(ebox1.image (fun e => (w₀ + e) ^ 2 * u) ∪ ebox1.image (fun e => (-w₀ + e) ^ 2 * u))
          ≤ #(ebox1.image (fun e => (w₀ + e) ^ 2 * u)) +
            #(ebox1.image (fun e => (-w₀ + e) ^ 2 * u)) := card_union_le _ _
        _ ≤ 9 + 9 := add_le_add (card_image_le.trans card_ebox1) (card_image_le.trans card_ebox1)
    · intro w j hw hj hr hbox
      have c1 := div_eq_lt hsg (hr.trans hr₀.symm)
      have c2 := div_eq_lt hsg (hr₀.trans hr.symm)
      -- the two points are close
      have hclose : Zsqrtd.norm (w ^ 2 * u - w₀ ^ 2 * u) <
          2 * (((sup u * g : ℕ) : ℤ) * K) ^ 2 := by
        rcases le_total j₀ j with h | h
        · have h1 := norm_close hb h hj hbox₀ hbox
          have h2 : ((j - j₀ + 1 : ℕ) : ℤ) ≤ ((sup u * g : ℕ) : ℤ) := by
            exact_mod_cast (by omega : j - j₀ + 1 ≤ sup u * g)
          have h3 : (((j - j₀ + 1 : ℕ) : ℤ) * K) ^ 2 ≤ (((sup u * g : ℕ) : ℤ) * K) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h2 (by positivity)) 2
          linarith
        · have h1 := norm_close hb h hj₀ hbox hbox₀
          have h2 : ((j₀ - j + 1 : ℕ) : ℤ) ≤ ((sup u * g : ℕ) : ℤ) := by
            exact_mod_cast (by omega : j₀ - j + 1 ≤ sup u * g)
          have h3 : (((j₀ - j + 1 : ℕ) : ℤ) * K) ^ 2 ≤ (((sup u * g : ℕ) : ℤ) * K) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h2 (by positivity)) 2
          have e : w ^ 2 * u - w₀ ^ 2 * u = -(w₀ ^ 2 * u - w ^ 2 * u) := by ring
          rw [e, Zsqrtd.norm_neg]
          linarith
      have hgz : ((g : ℤ) * K) ^ 2 ≤ 4 * (m : ℤ) := by exact_mod_cast hg
      have hsq := sup_sq_le u
      have hbound : Zsqrtd.norm (w ^ 2 * u - w₀ ^ 2 * u) < 8 * (m : ℤ) * Zsqrtd.norm u := by
        have h4 : 2 * (((sup u * g : ℕ) : ℤ) * K) ^ 2 =
            2 * ((sup u : ℤ) ^ 2 * ((g : ℤ) * K) ^ 2) := by push_cast; ring
        have h5 : (sup u : ℤ) ^ 2 * ((g : ℤ) * K) ^ 2 ≤ (sup u : ℤ) ^ 2 * (4 * (m : ℤ)) :=
          mul_le_mul_of_nonneg_left hgz (by positivity)
        have h6 : (sup u : ℤ) ^ 2 * (4 * (m : ℤ)) ≤ Zsqrtd.norm u * (4 * (m : ℤ)) :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
        linarith
      rcases two_roots (by positivity) hw hw₀ hu hbound with h | h
      · have e : w = w₀ + (w - w₀) := by ring
        rw [e]
        exact mem_union_left _ (mem_image.2 ⟨w - w₀, mem_ebox1 h, rfl⟩)
      · have e : w = -w₀ + (w + w₀) := by ring
        rw [e]
        exact mem_union_right _ (mem_image.2 ⟨w + w₀, mem_ebox1 h, rfl⟩)
  · refine ⟨∅, by simp, ?_⟩
    intro w j hw hj hr hbox
    exact absurd ⟨w, j, hw, hj, hr, hbox⟩ hex

/-- The Gaussian integers of sup norm `σ`. -/
noncomputable def shell (σ : ℕ) : Finset GaussianInt :=
  (Icc (-(σ : ℤ)) σ).image (fun y => (⟨(σ : ℤ), y⟩ : GaussianInt)) ∪
  (Icc (-(σ : ℤ)) σ).image (fun y => (⟨-(σ : ℤ), y⟩ : GaussianInt)) ∪
  ((Icc (-(σ : ℤ)) σ).image (fun y => (⟨y, (σ : ℤ)⟩ : GaussianInt)) ∪
  (Icc (-(σ : ℤ)) σ).image (fun y => (⟨y, -(σ : ℤ)⟩ : GaussianInt)))

lemma card_shell (σ : ℕ) : #(shell σ) ≤ 4 * (2 * σ + 1) := by
  have hI : #(Icc (-(σ : ℤ)) σ) = 2 * σ + 1 := by
    rw [Int.card_Icc]; omega
  unfold shell
  calc _ ≤ #((Icc (-(σ : ℤ)) σ).image (fun y => (⟨(σ : ℤ), y⟩ : GaussianInt)) ∪
          (Icc (-(σ : ℤ)) σ).image (fun y => (⟨-(σ : ℤ), y⟩ : GaussianInt))) +
        #((Icc (-(σ : ℤ)) σ).image (fun y => (⟨y, (σ : ℤ)⟩ : GaussianInt)) ∪
          (Icc (-(σ : ℤ)) σ).image (fun y => (⟨y, -(σ : ℤ)⟩ : GaussianInt))) := card_union_le _ _
    _ ≤ ((2 * σ + 1) + (2 * σ + 1)) + ((2 * σ + 1) + (2 * σ + 1)) := by
        refine add_le_add ((card_union_le _ _).trans (add_le_add ?_ ?_))
          ((card_union_le _ _).trans (add_le_add ?_ ?_)) <;>
        exact card_image_le.trans (le_of_eq hI)
    _ = 4 * (2 * σ + 1) := by ring

lemma mem_shell (u : GaussianInt) : u ∈ shell (sup u) := by
  unfold shell sup
  have h1 : |u.re| = ((u.re.natAbs : ℕ) : ℤ) := (Int.natCast_natAbs _).symm
  have h2 : |u.im| = ((u.im.natAbs : ℕ) : ℤ) := (Int.natCast_natAbs _).symm
  rcases le_total u.re.natAbs u.im.natAbs with h | h
  · rw [max_eq_right h]
    have hre : -((u.im.natAbs : ℕ) : ℤ) ≤ u.re ∧ u.re ≤ ((u.im.natAbs : ℕ) : ℤ) := by
      have := abs_le.1 (show |u.re| ≤ ((u.im.natAbs : ℕ) : ℤ) by rw [h1]; exact_mod_cast h)
      exact this
    refine mem_union_right _ ?_
    rcases le_or_gt 0 u.im with hp | hn
    · exact mem_union_left _ (mem_image.2 ⟨u.re, mem_Icc.2 hre,
        Zsqrtd.ext rfl (by simp; omega)⟩)
    · exact mem_union_right _ (mem_image.2 ⟨u.re, mem_Icc.2 hre,
        Zsqrtd.ext rfl (by simp; omega)⟩)
  · rw [max_eq_left h]
    have him : -((u.re.natAbs : ℕ) : ℤ) ≤ u.im ∧ u.im ≤ ((u.re.natAbs : ℕ) : ℤ) := by
      have := abs_le.1 (show |u.im| ≤ ((u.re.natAbs : ℕ) : ℤ) by rw [h2]; exact_mod_cast h)
      exact this
    refine mem_union_left _ ?_
    rcases le_or_gt 0 u.re with hp | hn
    · exact mem_union_left _ (mem_image.2 ⟨u.im, mem_Icc.2 him,
        Zsqrtd.ext (by simp; omega) rfl⟩)
    · exact mem_union_right _ (mem_image.2 ⟨u.im, mem_Icc.2 him,
        Zsqrtd.ext (by simp; omega) rfl⟩)

set_option maxHeartbeats 2000000 in
/-- **Large primes.** Along a long path, few points are divisible by `p²` with `N(p)^10 > l^7`. -/
theorem large_primes :
    ∀ K : ℕ, 0 < K → ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → ∀ b : ℕ → ℤ × ℤ,
    Set.InjOn b (Set.Iio l) →
    (∀ j : ℕ, j + 1 < l → |(b (j + 1)).1 - (b j).1| + |(b (j + 1)).2 - (b j).2| = 1) →
    (∀ j : ℕ, j < l → |(b j).1| ≤ (l : ℤ) ∧ |(b j).2| ≤ (l : ℤ)) →
    10 * Set.encard {z : GaussianInt | z ≠ 0 ∧
        (∃ j : ℕ, j < l ∧ (K : ℤ) * (b j).1 ≤ z.re ∧ z.re < (K : ℤ) * ((b j).1 + 1) ∧
          (K : ℤ) * (b j).2 ≤ z.im ∧ z.im < (K : ℤ) * ((b j).2 + 1)) ∧
        ∃ p : GaussianInt, Prime p ∧ (l : ℤ) ^ 7 < Zsqrtd.norm p ^ 10 ∧ p ^ 2 ∣ z}
      ≤ ((l * K ^ 2 : ℕ) : ℕ∞) := by
  intro K hK
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = 2 ^ 50 := ⟨_, rfl⟩
  obtain ⟨X₀, hX₀a, hX₀b⟩ : ∃ X₀ : ℕ, 25920 * c * c ≤ X₀ ∧ K + 2 ≤ X₀ :=
    ⟨25920 * c * c + K + 2, by omega, by omega⟩
  refine ⟨X₀ ^ 50, fun l hl b _ hb hbd => ?_⟩
  have hbp : IsPath b l := hb
  obtain ⟨x, hx1, hx2, hx3⟩ : ∃ x : ℕ, X₀ ≤ x ∧ x ^ 50 ≤ l ∧ l < (x + 1) ^ 50 := by
    have hX : X₀ ≤ l := le_trans (Nat.le_self_pow (by norm_num) _) hl
    refine ⟨Nat.findGreatest (fun x => x ^ 50 ≤ l) l, Nat.le_findGreatest hX hl,
      Nat.findGreatest_spec (P := fun x => x ^ 50 ≤ l) hX hl, ?_⟩
    by_contra hcon
    push Not at hcon
    have hle : Nat.findGreatest (fun x => x ^ 50 ≤ l) l + 1 ≤ l :=
      le_trans (Nat.le_self_pow (by norm_num) _) hcon
    exact Nat.not_succ_le_self _ (Nat.le_findGreatest (P := fun x => x ^ 50 ≤ l) hle hcon)
  clear hl
  have hx0 : 1 ≤ x := by linarith
  have hKx : K ≤ x := by linarith
  have hxc : 25920 * c * c ≤ x := hX₀a.trans hx1
  have hl2 : l < c * x ^ 50 := by
    calc l < (x + 1) ^ 50 := hx3
      _ ≤ (2 * x) ^ 50 := Nat.pow_le_pow_left (by linarith) 50
      _ = 2 ^ 50 * x ^ 50 := by ring
      _ = c * x ^ 50 := by rw [hc]
  clear hx3 hc hX₀a hX₀b hx1
  have hl1 : 1 ≤ l := le_trans (Nat.one_le_pow _ _ hx0) hx2
  have hgK : 2 * x ^ 17 / K * K ≤ 2 * x ^ 17 := Nat.div_mul_le_self _ _
  have hgK2 : x ^ 17 ≤ 2 * x ^ 17 / K * K := by
    have h1 := Nat.lt_div_mul_add (a := 2 * x ^ 17) hK
    have h2 : K ≤ x ^ 17 := le_trans hKx (Nat.le_self_pow (by norm_num) x)
    linarith
  obtain ⟨g, hgdef⟩ : ∃ g, g = 2 * x ^ 17 / K := ⟨_, rfl⟩
  rw [← hgdef] at hgK hgK2
  have hg0 : 0 < g := by
    refine Nat.pos_of_ne_zero (fun h0 => ?_)
    rw [h0, zero_mul] at hgK2
    exact absurd hgK2 (Nat.not_le.2 (by positivity))
  have hgm : (g * K) ^ 2 ≤ 4 * x ^ 34 := by
    calc (g * K) ^ 2 ≤ (2 * x ^ 17) ^ 2 := Nat.pow_le_pow_left hgK 2
      _ = 4 * x ^ 34 := by ring
  have hL1b : l / g ≤ c * K * x ^ 33 := by
    have h1 : l / g * g ≤ l := Nat.div_mul_le_self _ _
    have h3 : l / g * x ^ 17 < (c * K * x ^ 33) * x ^ 17 := by
      calc l / g * x ^ 17 ≤ l / g * (g * K) := Nat.mul_le_mul_left _ hgK2
        _ = (l / g * g) * K := by ring
        _ ≤ l * K := Nat.mul_le_mul_right _ h1
        _ < c * x ^ 50 * K := Nat.mul_lt_mul_of_pos_right hl2 hK
        _ = (c * K * x ^ 33) * x ^ 17 := by ring
    exact (Nat.lt_of_mul_lt_mul_right h3).le
  -- the finite sets attached to the pairs (u, block)
  have hFex : ∀ i : GaussianInt × ℕ, ∃ F : Finset GaussianInt, #F ≤ 18 ∧
      (i.1 ≠ 0 → ∀ (w : GaussianInt) (j : ℕ), ((x ^ 34 : ℕ) : ℤ) < Zsqrtd.norm w → j < l →
        j / (sup i.1 * g) = i.2 → inBox K (b j) (w ^ 2 * i.1) → w ^ 2 * i.1 ∈ F) := by
    intro i
    by_cases hi : i.1 = 0
    · exact ⟨∅, by simp, fun h => absurd hi h⟩
    · obtain ⟨F, hF1, hF2⟩ := block_set (K := K) hbp hg0 hgm hi i.2
      exact ⟨F, hF1, fun _ => hF2⟩
  choose F hF using hFex
  have hIcard : #((Icc 1 (3 * c * K * x ^ 16)).biUnion
      (fun σ => shell σ ×ˢ range (l / g / σ + 1))) ≤
      (3 * c * K * x ^ 16) * (12 * (l / g + 3 * c * K * x ^ 16)) := by
    refine card_biUnion_le.trans ?_
    calc ∑ σ ∈ Icc 1 (3 * c * K * x ^ 16), #(shell σ ×ˢ range (l / g / σ + 1))
        ≤ ∑ _σ ∈ Icc 1 (3 * c * K * x ^ 16), 12 * (l / g + 3 * c * K * x ^ 16) := by
          apply sum_le_sum
          intro σ hσ
          rw [mem_Icc] at hσ
          rw [card_product, card_range]
          have h1 := card_shell σ
          have h2 : σ * (l / g / σ) ≤ l / g := Nat.mul_div_le _ _
          have h3 : #(shell σ) ≤ 12 * σ := h1.trans (by linarith [hσ.1])
          calc #(shell σ) * (l / g / σ + 1) ≤ 12 * σ * (l / g / σ + 1) :=
                Nat.mul_le_mul_right _ h3
            _ = 12 * (σ * (l / g / σ)) + 12 * σ := by ring
            _ ≤ 12 * (l / g) + 12 * (3 * c * K * x ^ 16) :=
                add_le_add (Nat.mul_le_mul_left _ h2) (Nat.mul_le_mul_left _ hσ.2)
            _ = 12 * (l / g + 3 * c * K * x ^ 16) := by ring
      _ = (3 * c * K * x ^ 16) * (12 * (l / g + 3 * c * K * x ^ 16)) := by
          rw [sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  have hcover : {z : GaussianInt | z ≠ 0 ∧
      (∃ j : ℕ, j < l ∧ (K : ℤ) * (b j).1 ≤ z.re ∧ z.re < (K : ℤ) * ((b j).1 + 1) ∧
        (K : ℤ) * (b j).2 ≤ z.im ∧ z.im < (K : ℤ) * ((b j).2 + 1)) ∧
      ∃ p : GaussianInt, Prime p ∧ (l : ℤ) ^ 7 < Zsqrtd.norm p ^ 10 ∧ p ^ 2 ∣ z} ⊆
      ((((Icc 1 (3 * c * K * x ^ 16)).biUnion
        (fun σ => shell σ ×ˢ range (l / g / σ + 1))).biUnion F : Finset GaussianInt) :
          Set GaussianInt) := by
    rintro z ⟨hz0, ⟨j, hj, a1, a2, a3, a4⟩, p, _, hpn, u, rfl⟩
    have hu : u ≠ 0 := by
      rintro rfl
      exact hz0 (mul_zero _)
    have hpn' : ((x ^ 34 : ℕ) : ℤ) < Zsqrtd.norm p := by
      have h1 : (((x ^ 34 : ℕ) : ℤ)) ^ 10 ≤ (l : ℤ) ^ 7 := by
        have : (x ^ 34) ^ 10 ≤ l ^ 7 := by
          calc (x ^ 34) ^ 10 = x ^ 340 := by ring
            _ ≤ x ^ 350 := Nat.pow_le_pow_right hx0 (by norm_num)
            _ = (x ^ 50) ^ 7 := by ring
            _ ≤ l ^ 7 := Nat.pow_le_pow_left hx2 7
        exact_mod_cast this
      exact lt_of_pow_lt_pow_left₀ 10 (norm_nonneg' p) (lt_of_le_of_lt h1 hpn)
    obtain ⟨d1, d2⟩ := hbd j hj
    rw [abs_le] at d1 d2
    have hKz : (0 : ℤ) < (K : ℤ) := by exact_mod_cast hK
    have hlz : (1 : ℤ) ≤ (l : ℤ) := by exact_mod_cast hl1
    have r1 : -((K : ℤ) * (l + 1)) ≤ (p ^ 2 * u).re ∧ (p ^ 2 * u).re ≤ (K : ℤ) * (l + 1) := by
      constructor <;> nlinarith
    have r2 : -((K : ℤ) * (l + 1)) ≤ (p ^ 2 * u).im ∧ (p ^ 2 * u).im ≤ (K : ℤ) * (l + 1) := by
      constructor <;> nlinarith
    have hN : Zsqrtd.norm (p ^ 2 * u) ≤ 8 * ((K : ℤ) * l) ^ 2 := by
      rw [norm_eq]
      have s1 : (p ^ 2 * u).re ^ 2 ≤ ((K : ℤ) * (l + 1)) ^ 2 := sq_le_sq' r1.1 r1.2
      have s2 : (p ^ 2 * u).im ^ 2 ≤ ((K : ℤ) * (l + 1)) ^ 2 := sq_le_sq' r2.1 r2.2
      have s3 : ((K : ℤ) * (l + 1)) ^ 2 ≤ 4 * ((K : ℤ) * l) ^ 2 := by
        have : (K : ℤ) * (l + 1) ≤ 2 * ((K : ℤ) * l) := by nlinarith
        calc ((K : ℤ) * (l + 1)) ^ 2 ≤ (2 * ((K : ℤ) * l)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) this 2
          _ = 4 * ((K : ℤ) * l) ^ 2 := by ring
      linarith
    have hNmul : Zsqrtd.norm (p ^ 2 * u) = Zsqrtd.norm p * Zsqrtd.norm p * Zsqrtd.norm u := by
      rw [Zsqrtd.norm_mul, show p ^ 2 = p * p from pow_two p, Zsqrtd.norm_mul]
    have hsq := sup_sq_le u
    have hsup1 : (sup u : ℤ) * ((x ^ 34 : ℕ) : ℤ) < 3 * (K : ℤ) * l := by
      apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
      have hx34 : (0 : ℤ) ≤ ((x ^ 34 : ℕ) : ℤ) := by positivity
      have h5 : (((x ^ 34 : ℕ) : ℤ)) ^ 2 ≤ Zsqrtd.norm p * Zsqrtd.norm p := by nlinarith
      have h6 : (sup u : ℤ) ^ 2 * (((x ^ 34 : ℕ) : ℤ)) ^ 2 ≤
          Zsqrtd.norm u * (Zsqrtd.norm p * Zsqrtd.norm p) :=
        mul_le_mul hsq h5 (by positivity) (norm_nonneg' u)
      have h7 : (0 : ℤ) < ((K : ℤ) * l) ^ 2 := by positivity
      rw [mul_pow]
      nlinarith
    have hsupt : sup u ≤ 3 * c * K * x ^ 16 := by
      have h8 : sup u * x ^ 34 < 3 * K * l := by exact_mod_cast hsup1
      have h9 : sup u * x ^ 34 < (3 * c * K * x ^ 16) * x ^ 34 := by
        calc sup u * x ^ 34 < 3 * K * l := h8
          _ ≤ 3 * K * (c * x ^ 50) := Nat.mul_le_mul_left _ hl2.le
          _ = (3 * c * K * x ^ 16) * x ^ 34 := by ring
      exact (Nat.lt_of_mul_lt_mul_right h9).le
    have hs1 := sup_pos hu
    refine mem_coe.2 (mem_biUnion.2 ⟨(u, j / (sup u * g)),
      mem_biUnion.2 ⟨sup u, mem_Icc.2 ⟨hs1, hsupt⟩,
        mem_product.2 ⟨mem_shell u, mem_range.2 ?_⟩⟩,
      (hF (u, j / (sup u * g))).2 hu p j hpn' hj rfl ⟨a1, a2, a3, a4⟩⟩)
    rw [Nat.div_div_eq_div_mul, mul_comm g (sup u)]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hj.le)
  have hcardF : #(((Icc 1 (3 * c * K * x ^ 16)).biUnion
      (fun σ => shell σ ×ˢ range (l / g / σ + 1))).biUnion F) ≤
      18 * ((3 * c * K * x ^ 16) * (12 * (l / g + 3 * c * K * x ^ 16))) := by
    refine card_biUnion_le.trans ?_
    calc ∑ i ∈ (Icc 1 (3 * c * K * x ^ 16)).biUnion
          (fun σ => shell σ ×ˢ range (l / g / σ + 1)), #(F i)
        ≤ ∑ _i ∈ (Icc 1 (3 * c * K * x ^ 16)).biUnion
          (fun σ => shell σ ×ˢ range (l / g / σ + 1)), 18 := sum_le_sum (fun i _ => (hF i).1)
      _ = 18 * #((Icc 1 (3 * c * K * x ^ 16)).biUnion
          (fun σ => shell σ ×ˢ range (l / g / σ + 1))) := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ 18 * ((3 * c * K * x ^ 16) * (12 * (l / g + 3 * c * K * x ^ 16))) :=
          Nat.mul_le_mul_left _ hIcard
  have harith : 10 * (18 * ((3 * c * K * x ^ 16) * (12 * (l / g + 3 * c * K * x ^ 16)))) ≤
      l * K ^ 2 := by
    have h1 : l / g + 3 * c * K * x ^ 16 ≤ 4 * c * K * x ^ 33 := by
      have h0 : x ^ 16 ≤ x ^ 33 := Nat.pow_le_pow_right hx0 (by norm_num)
      have h2 : 3 * c * K * x ^ 16 ≤ 3 * c * K * x ^ 33 := Nat.mul_le_mul_left _ h0
      linarith
    calc 10 * (18 * ((3 * c * K * x ^ 16) * (12 * (l / g + 3 * c * K * x ^ 16))))
        ≤ 10 * (18 * ((3 * c * K * x ^ 16) * (12 * (4 * c * K * x ^ 33)))) := by gcongr
      _ = (25920 * c * c) * (K ^ 2 * x ^ 49) := by ring
      _ ≤ x * (K ^ 2 * x ^ 49) := Nat.mul_le_mul_right _ hxc
      _ = x ^ 50 * K ^ 2 := by ring
      _ ≤ l * K ^ 2 := Nat.mul_le_mul_right _ hx2
  calc 10 * Set.encard {z : GaussianInt | z ≠ 0 ∧
        (∃ j : ℕ, j < l ∧ (K : ℤ) * (b j).1 ≤ z.re ∧ z.re < (K : ℤ) * ((b j).1 + 1) ∧
          (K : ℤ) * (b j).2 ≤ z.im ∧ z.im < (K : ℤ) * ((b j).2 + 1)) ∧
        ∃ p : GaussianInt, Prime p ∧ (l : ℤ) ^ 7 < Zsqrtd.norm p ^ 10 ∧ p ^ 2 ∣ z}
      ≤ 10 * ((#(((Icc 1 (3 * c * K * x ^ 16)).biUnion
          (fun σ => shell σ ×ˢ range (l / g / σ + 1))).biUnion F) : ℕ) : ℕ∞) := by
        refine mul_le_mul' le_rfl ?_
        refine (Set.encard_le_encard hcover).trans ?_
        rw [Set.encard_coe_eq_coe_finsetCard]
    _ = ((10 * #(((Icc 1 (3 * c * K * x ^ 16)).biUnion
          (fun σ => shell σ ×ˢ range (l / g / σ + 1))).biUnion F) : ℕ) : ℕ∞) := by
        push_cast; rfl
    _ ≤ ((l * K ^ 2 : ℕ) : ℕ∞) := by
        exact_mod_cast (Nat.mul_le_mul_left 10 hcardF).trans harith

end MoatLarge

end MoatLargeSection

-- ===== Part 5: step mo-319175.R1.H1.R1.H3 (middle primes) =====
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-319175.R1.H1.R1.H3.lean (via LTS Wiki)

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


-- Reduction mo-319175.R1.H1.R1.H3.R1 of step H3 (middle primes) of mo-319175.R1.H1.R1
-- Credit: @TheUnicat
-- Each H becomes its own step once this file is accepted.
--
-- The middle-prime bound is derived from two standard statements.
--
-- H1 (Balog-Szemeredi-Gowers, dense form, for a slanted sum mu x + nu y in Z[i]): a dense graph
--   G in P x Q whose slanted sums lie in a small set contains a dense subgraph on P' x Q' with
--   mu P' + nu Q' small; all losses are powers kappa^c of the density parameter.
-- H2 (Chebyshev for Gaussian primes): the number of Gaussian primes of norm at most 2^(j+1) is
--   at most C 2^j / j.
--
-- Sketch of main. A prime p with many hits (multiples of p^2) in a window of the path gives, by
-- a pigeonhole on difference vectors, either three collinear hits or a non-rectangular
-- parallelogram of hits: a copy of a small lattice pattern scaled by p^2. In cells of side
-- about sqrt N(p), copies for different primes give a graph on which the difference is
-- injective and two slanted sums are small. H1, the Pluennecke-Ruzsa inequality and Ruzsa's
-- triangle inequality then bound the number of such primes per window (core_dilates,
-- pattern_bound, pattern_few, window_count). Primes with few hits per window are counted with
-- H2, and the scales are summed (scale_bound, series_bound, middle_primes).

namespace OMA.R_mo_319175_R1_H1_R1_H3_R1

open Finset
open scoped Pointwise

def H1 : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ ∀ (μ ν : GaussianInt), μ ≠ 0 → ν ≠ 0 → ∀ (n : ℕ) (κ : ℚ≥0), 2 ≤ κ →
    ∀ (P Q : Finset GaussianInt), #P ≤ n → #Q ≤ n →
    ∀ G : Finset (GaussianInt × GaussianInt), G ⊆ P ×ˢ Q → (n : ℚ≥0) ^ 2 ≤ κ * #G →
    ∀ S : Finset GaussianInt, (#S : ℚ≥0) ≤ κ * n → (∀ p ∈ G, μ * p.1 + ν * p.2 ∈ S) →
    ∃ P' ⊆ P, ∃ Q' ⊆ Q,
      (n : ℚ≥0) ^ 2 ≤ κ ^ c * #(G.filter (fun p => p.1 ∈ P' ∧ p.2 ∈ Q')) ∧
      (#(P'.image (AddMonoidHom.mulLeft μ) + Q'.image (AddMonoidHom.mulLeft ν)) : ℚ≥0) ≤
        κ ^ c * n

def H2 : Prop :=
  ∃ C : ℕ, ∀ j : ℕ, (j : ℕ∞) * Set.encard {p : GaussianInt | Prime p ∧
    Zsqrtd.norm p ≤ 2 ^ (j + 1)} ≤ ((C * 2 ^ j : ℕ) : ℕ∞)

section Part0

open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Plünnecke–Ruzsa in the form used below. -/
lemma pr_bound {X Y : Finset G} (hX : X.Nonempty) (α : ℚ≥0)
    (h : (#(X + Y) : ℚ≥0) ≤ α * #X) (m n : ℕ) :
    (#(m • Y - n • Y) : ℚ≥0) ≤ α ^ (m + n) * #X := by
  have hX0 : (0 : ℚ≥0) < #X := by exact_mod_cast hX.card_pos
  refine (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hX Y m n).trans ?_
  gcongr
  exact (div_le_iff₀ hX0).2 h

/-- Mixed sums of iterated sumsets of two sets with small sumset. -/
lemma mixed_bound {X Y : Finset G} (hX : X.Nonempty) (hY : Y.Nonempty) (α : ℚ≥0)
    (h1 : (#(X + Y) : ℚ≥0) ≤ α * #X) (h2 : (#(X + Y) : ℚ≥0) ≤ α * #Y) (k k' l l' : ℕ) :
    (#((k • X - k' • X) - (l' • Y - l • Y)) : ℚ≥0) ≤ α ^ (k + k' + l + l' + 3) * #Y := by
  have hX0 : (0 : ℚ≥0) < #X := by exact_mod_cast hX.card_pos
  have hY0 : (0 : ℚ≥0) < #Y := by exact_mod_cast hY.card_pos
  have h2' : (#(Y + X) : ℚ≥0) ≤ α * #Y := by rwa [add_comm]
  -- step 2: X + (l'Y - lY)
  have s2 : (#(X + (l' • Y - l • Y)) : ℚ≥0) ≤ α ^ (l + l' + 2) * #X := by
    have t := ruzsa_triangle_inequality_add_add_add X Y (l' • Y - l • Y)
    have e : Y + (l' • Y - l • Y) = (l' + 1) • Y - l • Y := by
      rw [succ_nsmul, add_comm (l' • Y) Y, add_sub_assoc]
    rw [e] at t
    have t' : (#(X + (l' • Y - l • Y)) : ℚ≥0) * #Y ≤ #(X + Y) * #((l' + 1) • Y - l • Y) := by
      exact_mod_cast t
    have p := pr_bound hX α h1 (l' + 1) l
    have : (#(X + (l' • Y - l • Y)) : ℚ≥0) * #Y ≤ (α ^ (l + l' + 2) * #X) * #Y :=
      calc (#(X + (l' • Y - l • Y)) : ℚ≥0) * #Y
          ≤ #(X + Y) * #((l' + 1) • Y - l • Y) := t'
        _ ≤ (α * #Y) * (α ^ (l' + 1 + l) * #X) := mul_le_mul' h2 p
        _ = (α ^ (l + l' + 2) * #X) * #Y := by ring
    exact le_of_mul_le_mul_right this hY0
  -- step 1
  have t := ruzsa_triangle_inequality_sub_add_add (k • X - k' • X) X (l' • Y - l • Y)
  have e : k • X - k' • X + X = (k + 1) • X - k' • X := by
    rw [succ_nsmul, sub_add_eq_add_sub]
  rw [e, add_comm (l' • Y - l • Y) X] at t
  have t' : (#((k • X - k' • X) - (l' • Y - l • Y)) : ℚ≥0) * #X ≤
      #((k + 1) • X - k' • X) * #(X + (l' • Y - l • Y)) := by exact_mod_cast t
  have p := pr_bound hY α h2' (k + 1) k'
  have : (#((k • X - k' • X) - (l' • Y - l • Y)) : ℚ≥0) * #X ≤
      (α ^ (k + k' + l + l' + 3) * #Y) * #X :=
    calc (#((k • X - k' • X) - (l' • Y - l • Y)) : ℚ≥0) * #X
        ≤ #((k + 1) • X - k' • X) * #(X + (l' • Y - l • Y)) := t'
      _ ≤ (α ^ (k + 1 + k') * #Y) * (α ^ (l + l' + 2) * #X) := mul_le_mul' p s2
      _ = (α ^ (k + k' + l + l' + 3) * #Y) * #X := by ring
  exact le_of_mul_le_mul_right this hX0

lemma zsmul_split (p : ℤ) (a : G) : p • a = p.toNat • a - (-p).toNat • a := by
  conv_lhs => rw [← Int.toNat_sub_toNat_neg p]
  rw [sub_zsmul, natCast_zsmul, natCast_zsmul, ← sub_eq_add_neg]

/-- Integer combinations of two elements of `X` and one of `Y` lie in a mixed sumset. -/
lemma signed_mem {X Y : Finset G} {a a' b : G} (ha : a ∈ X) (ha' : a' ∈ X) (hb : b ∈ Y)
    (p p' q : ℤ) :
    p • a + p' • a' + q • b ∈
      ((p.toNat + p'.toNat) • X - ((-p).toNat + (-p').toNat) • X) -
        ((-q).toNat • Y - q.toNat • Y) := by
  have e : p • a + p' • a' + q • b =
      ((p.toNat • a + p'.toNat • a') - ((-p).toNat • a + (-p').toNat • a')) -
        ((-q).toNat • b - q.toNat • b) := by
    rw [zsmul_split p a, zsmul_split p' a', zsmul_split q b]
    abel
  rw [e, add_nsmul, add_nsmul]
  exact sub_mem_sub
    (sub_mem_sub (add_mem_add (nsmul_mem_nsmul ha) (nsmul_mem_nsmul ha'))
      (add_mem_add (nsmul_mem_nsmul ha) (nsmul_mem_nsmul ha')))
    (sub_mem_sub (nsmul_mem_nsmul hb) (nsmul_mem_nsmul hb))

/-- Cardinality bound for the set of integer combinations `p a + p' a' + q b`. -/
lemma signed_bound {X Y : Finset G} (hX : X.Nonempty) (hY : Y.Nonempty) (α : ℚ≥0)
    (h1 : (#(X + Y) : ℚ≥0) ≤ α * #X) (h2 : (#(X + Y) : ℚ≥0) ≤ α * #Y) (p p' q : ℤ)
    (T : Finset G)
    (hT : ∀ t ∈ T, ∃ a ∈ X, ∃ a' ∈ X, ∃ b ∈ Y, t = p • a + p' • a' + q • b) :
    (#T : ℚ≥0) ≤ α ^ (p.natAbs + p'.natAbs + q.natAbs + 3) * #Y := by
  have hsub : T ⊆ ((p.toNat + p'.toNat) • X - ((-p).toNat + (-p').toNat) • X) -
      ((-q).toNat • Y - q.toNat • Y) := by
    intro t ht
    obtain ⟨a, ha, a', ha', b, hb, rfl⟩ := hT t ht
    exact signed_mem ha ha' hb p p' q
  have hc : (#T : ℚ≥0) ≤ #(((p.toNat + p'.toNat) • X - ((-p).toNat + (-p').toNat) • X) -
      ((-q).toNat • Y - q.toNat • Y)) := by exact_mod_cast card_le_card hsub
  have hexp : p.toNat + p'.toNat + ((-p).toNat + (-p').toNat) + q.toNat + (-q).toNat + 3 =
      p.natAbs + p'.natAbs + q.natAbs + 3 := by omega
  rw [← hexp]
  exact hc.trans (mixed_bound hX hY α h1 h2 _ _ _ _)

section Ring

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [DecidableEq R]

lemma mem_dil {t x : R} {X : Finset R} : x ∈ (Finset.image (AddMonoidHom.mulLeft t) X) ↔ ∃ z ∈ X, t * z = x := by
  simp

lemma card_dil {t : R} (ht : t ≠ 0) (X : Finset R) : #((Finset.image (AddMonoidHom.mulLeft t) X)) = #X :=
  card_image_of_injective _ (mul_right_injective₀ ht)

lemma dil_add (t : R) (X Y : Finset R) : (Finset.image (AddMonoidHom.mulLeft t) (X + Y)) = (Finset.image (AddMonoidHom.mulLeft t) X) + (Finset.image (AddMonoidHom.mulLeft t) Y) :=
  image_add _

lemma dil_sub (t : R) (X Y : Finset R) : (Finset.image (AddMonoidHom.mulLeft t) (X - Y)) = (Finset.image (AddMonoidHom.mulLeft t) X) - (Finset.image (AddMonoidHom.mulLeft t) Y) :=
  image_image₂_distrib (fun a b => map_sub (AddMonoidHom.mulLeft t) a b)

lemma dil_dil (s t : R) (X : Finset R) : (Finset.image (AddMonoidHom.mulLeft s) ((Finset.image (AddMonoidHom.mulLeft t) X))) = (Finset.image (AddMonoidHom.mulLeft (s * t)) X) := by
  rw [image_image]
  congr 1
  ext z
  simp [mul_assoc]

/-- **Core step.** If `μ₁ P + ν₁ Q` and `μ₂ P + ν₂ Q` are small and the three products
`μ₁ μ₂`, `μ₂ ν₁`, `μ₁ ν₂` satisfy an integer relation `D μ₁ μ₂ = x μ₂ ν₁ + y μ₁ ν₂`, then the
difference set `Q - P` is small. -/
theorem core_dilates {P Q : Finset R} (hP : P.Nonempty) (hQ : Q.Nonempty)
    {μ₁ ν₁ μ₂ ν₂ : R} (hμ₁ : μ₁ ≠ 0) (hν₁ : ν₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (hν₂ : ν₂ ≠ 0) (α : ℚ≥0)
    (h1P : (#((Finset.image (AddMonoidHom.mulLeft μ₁) P) + (Finset.image (AddMonoidHom.mulLeft ν₁) Q)) : ℚ≥0) ≤ α * #P)
    (h2Q : (#((Finset.image (AddMonoidHom.mulLeft μ₂) P) + (Finset.image (AddMonoidHom.mulLeft ν₂) Q)) : ℚ≥0) ≤ α * #Q)
    {D x y : ℤ} (hD : D ≠ 0)
    (hrel : (D : R) * (μ₁ * μ₂) = x * (μ₂ * ν₁) + y * (μ₁ * ν₂)) :
    (#(Q - P) : ℚ≥0) ≤ α ^ (2 * (x.natAbs + D.natAbs + y.natAbs + 3) + 1) * #P := by
  have hγ0 : μ₁ * μ₂ ≠ 0 := mul_ne_zero hμ₁ hμ₂
  have hβ₁0 : μ₂ * ν₁ ≠ 0 := mul_ne_zero hμ₂ hν₁
  have hβ₂0 : μ₁ * ν₂ ≠ 0 := mul_ne_zero hμ₁ hν₂
  have hP0 : (0 : ℚ≥0) < #P := by exact_mod_cast hP.card_pos
  have hQ0 : (0 : ℚ≥0) < #Q := by exact_mod_cast hQ.card_pos
  have A1 : #((Finset.image (AddMonoidHom.mulLeft (μ₁ * μ₂)) P) + (Finset.image (AddMonoidHom.mulLeft (μ₂ * ν₁)) Q)) = #((Finset.image (AddMonoidHom.mulLeft μ₁) P) + (Finset.image (AddMonoidHom.mulLeft ν₁) Q)) := by
    rw [← card_dil hμ₂ ((Finset.image (AddMonoidHom.mulLeft μ₁) P) + (Finset.image (AddMonoidHom.mulLeft ν₁) Q)), dil_add, dil_dil, dil_dil, mul_comm μ₂ μ₁]
  have A2 : #((Finset.image (AddMonoidHom.mulLeft (μ₁ * μ₂)) P) + (Finset.image (AddMonoidHom.mulLeft (μ₁ * ν₂)) Q)) = #((Finset.image (AddMonoidHom.mulLeft μ₂) P) + (Finset.image (AddMonoidHom.mulLeft ν₂) Q)) := by
    rw [← card_dil hμ₁ ((Finset.image (AddMonoidHom.mulLeft μ₂) P) + (Finset.image (AddMonoidHom.mulLeft ν₂) Q)), dil_add, dil_dil, dil_dil]
  have B : (#((Finset.image (AddMonoidHom.mulLeft (μ₂ * ν₁)) Q) - (Finset.image (AddMonoidHom.mulLeft (μ₁ * ν₂)) Q)) : ℚ≥0) ≤ α ^ 2 * #Q := by
    have t := ruzsa_triangle_inequality_sub_add_add ((Finset.image (AddMonoidHom.mulLeft (μ₂ * ν₁)) Q)) ((Finset.image (AddMonoidHom.mulLeft (μ₁ * μ₂)) P))
      ((Finset.image (AddMonoidHom.mulLeft (μ₁ * ν₂)) Q))
    rw [add_comm ((Finset.image (AddMonoidHom.mulLeft (μ₂ * ν₁)) Q)), add_comm ((Finset.image (AddMonoidHom.mulLeft (μ₁ * ν₂)) Q)), A1, A2, card_dil hγ0] at t
    have t' : (#((Finset.image (AddMonoidHom.mulLeft (μ₂ * ν₁)) Q) - (Finset.image (AddMonoidHom.mulLeft (μ₁ * ν₂)) Q)) : ℚ≥0) * #P ≤
        #((Finset.image (AddMonoidHom.mulLeft μ₁) P) + (Finset.image (AddMonoidHom.mulLeft ν₁) Q)) * #((Finset.image (AddMonoidHom.mulLeft μ₂) P) + (Finset.image (AddMonoidHom.mulLeft ν₂) Q)) := by exact_mod_cast t
    have : (#((Finset.image (AddMonoidHom.mulLeft (μ₂ * ν₁)) Q) - (Finset.image (AddMonoidHom.mulLeft (μ₁ * ν₂)) Q)) : ℚ≥0) * #P ≤ (α ^ 2 * #Q) * #P :=
      calc (#((Finset.image (AddMonoidHom.mulLeft (μ₂ * ν₁)) Q) - (Finset.image (AddMonoidHom.mulLeft (μ₁ * ν₂)) Q)) : ℚ≥0) * #P
          ≤ #((Finset.image (AddMonoidHom.mulLeft μ₁) P) + (Finset.image (AddMonoidHom.mulLeft ν₁) Q)) * #((Finset.image (AddMonoidHom.mulLeft μ₂) P) + (Finset.image (AddMonoidHom.mulLeft ν₂) Q)) := t'
        _ ≤ (α * #P) * (α * #Q) := mul_le_mul' h1P h2Q
        _ = (α ^ 2 * #Q) * #P := by ring
    exact le_of_mul_le_mul_right this hP0
  have hX : ((Finset.image (AddMonoidHom.mulLeft (μ₂ * ν₁)) Q)).Nonempty := hQ.image _
  have hY : (-(Finset.image (AddMonoidHom.mulLeft (μ₁ * ν₂)) Q)).Nonempty := (hQ.image _).neg
  have cX : #((Finset.image (AddMonoidHom.mulLeft (μ₂ * ν₁)) Q)) = #Q := card_dil hβ₁0 Q
  have cY : #(-(Finset.image (AddMonoidHom.mulLeft (μ₁ * ν₂)) Q)) = #Q := by rw [card_neg, card_dil hβ₂0]
  have hs : (#((Finset.image (AddMonoidHom.mulLeft (μ₂ * ν₁)) Q) + -(Finset.image (AddMonoidHom.mulLeft (μ₁ * ν₂)) Q)) : ℚ≥0) ≤ α ^ 2 * #((Finset.image (AddMonoidHom.mulLeft (μ₂ * ν₁)) Q)) := by
    rw [← sub_eq_add_neg, cX]; exact B
  have hs' : (#((Finset.image (AddMonoidHom.mulLeft (μ₂ * ν₁)) Q) + -(Finset.image (AddMonoidHom.mulLeft (μ₁ * ν₂)) Q)) : ℚ≥0) ≤
      α ^ 2 * #(-(Finset.image (AddMonoidHom.mulLeft (μ₁ * ν₂)) Q)) := by
    rw [← sub_eq_add_neg, cY]; exact B
  have hDR : (D : R) ≠ 0 := by exact_mod_cast hD
  have C := signed_bound hX hY (α ^ 2) hs hs' x D (-y)
    ((Finset.image (AddMonoidHom.mulLeft (D : R)) ((Finset.image (AddMonoidHom.mulLeft (μ₁ * μ₂)) Q) + (Finset.image (AddMonoidHom.mulLeft (μ₂ * ν₁)) Q)))) (by
      intro t ht
      obtain ⟨s, hs, rfl⟩ := mem_dil.1 ht
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hs
      obtain ⟨z, hz, rfl⟩ := mem_dil.1 hu
      obtain ⟨z', hz', rfl⟩ := mem_dil.1 hv
      refine ⟨(μ₂ * ν₁) * z, mem_dil.2 ⟨z, hz, rfl⟩, (μ₂ * ν₁) * z', mem_dil.2 ⟨z', hz', rfl⟩,
        -((μ₁ * ν₂) * z), neg_mem_neg (mem_dil.2 ⟨z, hz, rfl⟩), ?_⟩
      simp only [zsmul_eq_mul]
      push_cast
      linear_combination z * hrel)
  rw [card_dil hDR, cY, Int.natAbs_neg] at C
  have t := ruzsa_triangle_inequality_sub_add_add ((Finset.image (AddMonoidHom.mulLeft (μ₁ * μ₂)) Q)) ((Finset.image (AddMonoidHom.mulLeft (μ₂ * ν₁)) Q))
    ((Finset.image (AddMonoidHom.mulLeft (μ₁ * μ₂)) P))
  rw [← dil_sub, card_dil hγ0, cX, A1] at t
  have t' : (#(Q - P) : ℚ≥0) * #Q ≤
      #((Finset.image (AddMonoidHom.mulLeft (μ₁ * μ₂)) Q) + (Finset.image (AddMonoidHom.mulLeft (μ₂ * ν₁)) Q)) * #((Finset.image (AddMonoidHom.mulLeft μ₁) P) + (Finset.image (AddMonoidHom.mulLeft ν₁) Q)) := by exact_mod_cast t
  have : (#(Q - P) : ℚ≥0) * #Q ≤
      (α ^ (2 * (x.natAbs + D.natAbs + y.natAbs + 3) + 1) * #P) * #Q :=
    calc (#(Q - P) : ℚ≥0) * #Q
        ≤ #((Finset.image (AddMonoidHom.mulLeft (μ₁ * μ₂)) Q) + (Finset.image (AddMonoidHom.mulLeft (μ₂ * ν₁)) Q)) * #((Finset.image (AddMonoidHom.mulLeft μ₁) P) + (Finset.image (AddMonoidHom.mulLeft ν₁) Q)) := t'
      _ ≤ ((α ^ 2) ^ (x.natAbs + D.natAbs + y.natAbs + 3) * #Q) * (α * #P) := mul_le_mul' C h1P
      _ = (α ^ (2 * (x.natAbs + D.natAbs + y.natAbs + 3) + 1) * #P) * #Q := by ring
  exact le_of_mul_le_mul_right this hQ0

end Ring

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [DecidableEq R]

lemma dil_subset {t : R} {X Y : Finset R} (h : X ⊆ Y) : (Finset.image (AddMonoidHom.mulLeft t) X) ⊆ (Finset.image (AddMonoidHom.mulLeft t) Y) :=
  image_subset_image h

/-- **Abstract pattern lemma.** -/
theorem pattern_bound {c : ℕ} (hc : 1 ≤ c) (hB : (∀ (μ_ ν_ : R), μ_ ≠ 0 → ν_ ≠ 0 → ∀ (n_ : ℕ) (κ_ : ℚ≥0), 2 ≤ κ_ →
    ∀ (P_ Q_ : Finset R), #P_ ≤ n_ → #Q_ ≤ n_ → ∀ G_ : Finset (R × R), G_ ⊆ P_ ×ˢ Q_ →
      (n_ : ℚ≥0) ^ 2 ≤ κ_ * #G_ →
      ∀ S_ : Finset R, (#S_ : ℚ≥0) ≤ κ_ * n_ → (∀ p_ ∈ G_, μ_ * p_.1 + ν_ * p_.2 ∈ S_) →
      ∃ P'_ ⊆ P_, ∃ Q'_ ⊆ Q_,
        (n_ : ℚ≥0) ^ 2 ≤ κ_ ^ c * #(G_.filter (fun p_ => p_.1 ∈ P'_ ∧ p_.2 ∈ Q'_)) ∧
        (#(Finset.image (AddMonoidHom.mulLeft μ_) P'_ + Finset.image (AddMonoidHom.mulLeft ν_) Q'_) : ℚ≥0) ≤ κ_ ^ c * n_))
    {μ₁ ν₁ μ₂ ν₂ : R} (hμ₁ : μ₁ ≠ 0) (hν₁ : ν₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (hν₂ : ν₂ ≠ 0)
    {D x y : ℤ} (hD : D ≠ 0)
    (hrel : (D : R) * (μ₁ * μ₂) = x * (μ₂ * ν₁) + y * (μ₁ * ν₂))
    {n : ℕ} (hn : 1 ≤ n) {κ : ℚ≥0} (hκ : 2 ≤ κ)
    {P : Finset R} (hP : #P ≤ n) {G : Finset (R × R)} (hG : G ⊆ P ×ˢ P)
    (hinj : Set.InjOn (fun p : R × R => p.2 - p.1) (G : Set (R × R)))
    {S₁ S₂ : Finset R} (hS₁ : (#S₁ : ℚ≥0) ≤ κ * n) (hS₂ : (#S₂ : ℚ≥0) ≤ κ * n)
    (h₁ : ∀ p ∈ G, μ₁ * p.1 + ν₁ * p.2 ∈ S₁) (h₂ : ∀ p ∈ G, μ₂ * p.1 + ν₂ * p.2 ∈ S₂)
    (hdense : (n : ℚ≥0) ^ 2 ≤ κ * #G) :
    (n : ℚ≥0) ≤ κ ^ (c ^ 2 * (2 * (2 * (x.natAbs + D.natAbs + y.natAbs + 3) + 1) + 1)) := by
  have hκ1 : (1 : ℚ≥0) ≤ κ := le_trans (by norm_num) hκ
  have hn0 : (0 : ℚ≥0) < n := by exact_mod_cast hn
  -- first application
  obtain ⟨P', hP', Q', hQ', hd1, hs1⟩ := hB μ₁ ν₁ hμ₁ hν₁ n κ hκ P P hP hP G hG hdense S₁ hS₁ h₁
  -- second application, with κ ^ c
  have hκc : (2 : ℚ≥0) ≤ κ ^ c := le_trans hκ (le_self_pow₀ hκ1 (by omega))
  have hκκ : κ ≤ κ ^ c := le_self_pow₀ hκ1 (by omega)
  have hG'sub : G.filter (fun p => p.1 ∈ P' ∧ p.2 ∈ Q') ⊆ P' ×ˢ Q' := by
    intro p hp
    rw [mem_filter] at hp
    exact mem_product.2 hp.2
  obtain ⟨P'', hP'', Q'', hQ'', hd2, hs2⟩ := hB μ₂ ν₂ hμ₂ hν₂ n (κ ^ c) hκc P' Q'
    ((card_le_card hP').trans hP) ((card_le_card hQ').trans hP)
    (G.filter (fun p => p.1 ∈ P' ∧ p.2 ∈ Q')) hG'sub hd1 S₂
    (hS₂.trans (by gcongr))
    (fun p hp => h₂ p (mem_of_mem_filter p hp))
  -- the final graph
  set G'' := (G.filter (fun p => p.1 ∈ P' ∧ p.2 ∈ Q')).filter (fun p => p.1 ∈ P'' ∧ p.2 ∈ Q'')
    with hG''
  have hG''G : G'' ⊆ G := fun p hp => mem_of_mem_filter p (mem_of_mem_filter p hp)
  have hG''sub : G'' ⊆ P'' ×ˢ Q'' := by
    intro p hp
    rw [hG'', mem_filter] at hp
    exact mem_product.2 hp.2
  have hpow : (κ ^ c) ^ c = κ ^ (c ^ 2) := by rw [← pow_mul, pow_two]
  rw [hpow] at hd2 hs2
  have hκc2 : (0 : ℚ≥0) < κ ^ (c ^ 2) := pow_pos (lt_of_lt_of_le (by norm_num) hκ1) _
  have hG''pos : (0 : ℚ≥0) < #G'' := by
    by_contra h
    have h0 : (#G'' : ℚ≥0) = 0 := le_antisymm (not_lt.1 h) (by positivity)
    rw [h0, mul_zero] at hd2
    exact absurd hd2 (not_le.2 (pow_pos hn0 2))
  have hcardG : (#G'' : ℚ≥0) ≤ #P'' * #Q'' := by
    have := card_le_card hG''sub
    rw [card_product] at this
    exact_mod_cast this
  have hP''n : (#P'' : ℚ≥0) ≤ n := by exact_mod_cast ((card_le_card hP'').trans ((card_le_card hP').trans hP))
  have hQ''n : (#Q'' : ℚ≥0) ≤ n := by exact_mod_cast ((card_le_card hQ'').trans ((card_le_card hQ').trans hP))
  have hP''ne : P''.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hcardG
    simp [hcardG] at hG''pos
  have hQ''ne : Q''.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp at hcardG
    simp [hcardG] at hG''pos
  -- lower bounds for the sizes of P'' and Q''
  have hPlow : (n : ℚ≥0) ≤ κ ^ (c ^ 2) * #P'' := by
    have : (n : ℚ≥0) * n ≤ (κ ^ (c ^ 2) * #P'') * n :=
      calc (n : ℚ≥0) * n = (n : ℚ≥0) ^ 2 := (pow_two _).symm
        _ ≤ κ ^ (c ^ 2) * #G'' := hd2
        _ ≤ κ ^ (c ^ 2) * (#P'' * #Q'') := by gcongr
        _ ≤ κ ^ (c ^ 2) * (#P'' * n) := by gcongr
        _ = (κ ^ (c ^ 2) * #P'') * n := by ring
    exact le_of_mul_le_mul_right this hn0
  have hQlow : (n : ℚ≥0) ≤ κ ^ (c ^ 2) * #Q'' := by
    have : (n : ℚ≥0) * n ≤ (κ ^ (c ^ 2) * #Q'') * n :=
      calc (n : ℚ≥0) * n = (n : ℚ≥0) ^ 2 := (pow_two _).symm
        _ ≤ κ ^ (c ^ 2) * #G'' := hd2
        _ ≤ κ ^ (c ^ 2) * (#P'' * #Q'') := by gcongr
        _ ≤ κ ^ (c ^ 2) * (n * #Q'') := by gcongr
        _ = (κ ^ (c ^ 2) * #Q'') * n := by ring
    exact le_of_mul_le_mul_right this hn0
  -- the two sumsets are small relative to P'' and Q''
  have hcc : κ ^ c ≤ κ ^ (c ^ 2) := pow_le_pow_right₀ hκ1 (by nlinarith)
  have hs1'' : (#((Finset.image (AddMonoidHom.mulLeft μ₁) P'') + (Finset.image (AddMonoidHom.mulLeft ν₁) Q'')) : ℚ≥0) ≤ κ ^ (2 * c ^ 2) * #P'' := by
    have hsub : (Finset.image (AddMonoidHom.mulLeft μ₁) P'') + (Finset.image (AddMonoidHom.mulLeft ν₁) Q'') ⊆ (Finset.image (AddMonoidHom.mulLeft μ₁) P') + (Finset.image (AddMonoidHom.mulLeft ν₁) Q') :=
      add_subset_add (dil_subset hP'') (dil_subset hQ'')
    calc (#((Finset.image (AddMonoidHom.mulLeft μ₁) P'') + (Finset.image (AddMonoidHom.mulLeft ν₁) Q'')) : ℚ≥0) ≤ #((Finset.image (AddMonoidHom.mulLeft μ₁) P') + (Finset.image (AddMonoidHom.mulLeft ν₁) Q')) := by
          exact_mod_cast card_le_card hsub
      _ ≤ κ ^ c * n := hs1
      _ ≤ κ ^ (c ^ 2) * (κ ^ (c ^ 2) * #P'') := by gcongr
      _ = κ ^ (2 * c ^ 2) * #P'' := by ring
  have hs2'' : (#((Finset.image (AddMonoidHom.mulLeft μ₂) P'') + (Finset.image (AddMonoidHom.mulLeft ν₂) Q'')) : ℚ≥0) ≤ κ ^ (2 * c ^ 2) * #Q'' :=
    calc (#((Finset.image (AddMonoidHom.mulLeft μ₂) P'') + (Finset.image (AddMonoidHom.mulLeft ν₂) Q'')) : ℚ≥0) ≤ κ ^ (c ^ 2) * n := hs2
      _ ≤ κ ^ (c ^ 2) * (κ ^ (c ^ 2) * #Q'') := by gcongr
      _ = κ ^ (2 * c ^ 2) * #Q'' := by ring
  -- core step
  have hcore := core_dilates hP''ne hQ''ne hμ₁ hν₁ hμ₂ hν₂ (κ ^ (2 * c ^ 2)) hs1'' hs2'' hD hrel
  -- injectivity of the difference on G''
  have hGle : (#G'' : ℚ≥0) ≤ #(Q'' - P'') := by
    have himg : G''.image (fun p : R × R => p.2 - p.1) ⊆ Q'' - P'' := by
      intro t ht
      obtain ⟨p, hp, rfl⟩ := mem_image.1 ht
      have := mem_product.1 (hG''sub hp)
      exact sub_mem_sub this.2 this.1
    have hcard : #(G''.image (fun p : R × R => p.2 - p.1)) = #G'' :=
      card_image_of_injOn (hinj.mono (by exact_mod_cast hG''G))
    rw [← hcard]
    exact_mod_cast card_le_card himg
  -- conclusion
  have hfin : (n : ℚ≥0) * n ≤
      κ ^ (c ^ 2 * (2 * (2 * (x.natAbs + D.natAbs + y.natAbs + 3) + 1) + 1)) * n :=
    calc (n : ℚ≥0) * n = (n : ℚ≥0) ^ 2 := (pow_two _).symm
      _ ≤ κ ^ (c ^ 2) * #G'' := hd2
      _ ≤ κ ^ (c ^ 2) * #(Q'' - P'') := by gcongr
      _ ≤ κ ^ (c ^ 2) *
          ((κ ^ (2 * c ^ 2)) ^ (2 * (x.natAbs + D.natAbs + y.natAbs + 3) + 1) * #P'') := by
        gcongr
      _ ≤ κ ^ (c ^ 2) *
          ((κ ^ (2 * c ^ 2)) ^ (2 * (x.natAbs + D.natAbs + y.natAbs + 3) + 1) * n) := by
        gcongr
      _ = κ ^ (c ^ 2 * (2 * (2 * (x.natAbs + D.natAbs + y.natAbs + 3) + 1) + 1)) * n := by
        rw [← pow_mul, ← mul_assoc, ← pow_add]
        congr 2
        ring
  exact le_of_mul_le_mul_right hfin hn0

/-- Cramer's rule in `ℤ[i]`. -/
lemma cramer (β₁ β₂ γ : GaussianInt) :
    (((β₁.re * β₂.im - β₁.im * β₂.re) : ℤ) : GaussianInt) * γ =
      (((γ.re * β₂.im - γ.im * β₂.re) : ℤ) : GaussianInt) * β₁ + (((β₁.re * γ.im - β₁.im * γ.re) : ℤ) : GaussianInt) * β₂ := by
  apply Zsqrtd.ext
  · simp; ring
  · simp; ring

/-- **Pattern lemma in `ℤ[i]`.** Pattern `0, a, b, c` with `(((a - c) b).re * ((a - b) c).im - ((a - c) b).im * ((a - b) c).re) ≠ 0`
(not concyclic, not collinear). Conditional on Balog–Szemerédi–Gowers. -/
theorem pattern_bound_gaussian {c₁ : ℕ} (hc : 1 ≤ c₁) (hB : (∀ (μ_ ν_ : GaussianInt), μ_ ≠ 0 → ν_ ≠ 0 → ∀ (n_ : ℕ) (κ_ : ℚ≥0), 2 ≤ κ_ →
    ∀ (P_ Q_ : Finset GaussianInt), #P_ ≤ n_ → #Q_ ≤ n_ → ∀ G_ : Finset (GaussianInt × GaussianInt), G_ ⊆ P_ ×ˢ Q_ →
      (n_ : ℚ≥0) ^ 2 ≤ κ_ * #G_ →
      ∀ S_ : Finset GaussianInt, (#S_ : ℚ≥0) ≤ κ_ * n_ → (∀ p_ ∈ G_, μ_ * p_.1 + ν_ * p_.2 ∈ S_) →
      ∃ P'_ ⊆ P_, ∃ Q'_ ⊆ Q_,
        (n_ : ℚ≥0) ^ 2 ≤ κ_ ^ c₁ * #(G_.filter (fun p_ => p_.1 ∈ P'_ ∧ p_.2 ∈ Q'_)) ∧
        (#(Finset.image (AddMonoidHom.mulLeft μ_) P'_ + Finset.image (AddMonoidHom.mulLeft ν_) Q'_) : ℚ≥0) ≤ κ_ ^ c₁ * n_))
    {a b c : GaussianInt} (hab : a - b ≠ 0) (hb : b ≠ 0) (hac : a - c ≠ 0) (hc0 : c ≠ 0)
    (hD : (((a - c) * b).re * ((a - b) * c).im - ((a - c) * b).im * ((a - b) * c).re) ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) {κ : ℚ≥0} (hκ : 2 ≤ κ)
    {P : Finset GaussianInt} (hP : #P ≤ n) {G : Finset (GaussianInt × GaussianInt)}
    (hG : G ⊆ P ×ˢ P)
    (hinj : Set.InjOn (fun p : GaussianInt × GaussianInt => p.2 - p.1)
      (G : Set (GaussianInt × GaussianInt)))
    {S₁ S₂ : Finset GaussianInt} (hS₁ : (#S₁ : ℚ≥0) ≤ κ * n) (hS₂ : (#S₂ : ℚ≥0) ≤ κ * n)
    (h₁ : ∀ p ∈ G, (a - b) * p.1 + b * p.2 ∈ S₁) (h₂ : ∀ p ∈ G, (a - c) * p.1 + c * p.2 ∈ S₂)
    (hdense : (n : ℚ≥0) ^ 2 ≤ κ * #G) :
    (n : ℚ≥0) ≤ κ ^ (c₁ ^ 2 * (2 * (2 * (((((a - b) * (a - c)).re * ((a - b) * c).im - ((a - b) * (a - c)).im * ((a - b) * c).re)).natAbs +
      ((((a - c) * b).re * ((a - b) * c).im - ((a - c) * b).im * ((a - b) * c).re)).natAbs +
      ((((a - c) * b).re * ((a - b) * (a - c)).im - ((a - c) * b).im * ((a - b) * (a - c)).re)).natAbs + 3) + 1) + 1)) :=
  pattern_bound hc hB hab hb hac hc0 hD (cramer ((a - c) * b) ((a - b) * c) ((a - b) * (a - c)))
    hn hκ hP hG hinj hS₁ hS₂ h₁ h₂ hdense

/-- The collinear case: pattern `0, v e, u e` with integers `u ≠ 0`, `v ≠ u`. One slanted sum
suffices. Conditional on Balog–Szemerédi–Gowers. -/
theorem pattern_bound_collinear {c₁ : ℕ} (hc : 1 ≤ c₁) (hB : (∀ (μ_ ν_ : GaussianInt), μ_ ≠ 0 → ν_ ≠ 0 → ∀ (n_ : ℕ) (κ_ : ℚ≥0), 2 ≤ κ_ →
    ∀ (P_ Q_ : Finset GaussianInt), #P_ ≤ n_ → #Q_ ≤ n_ → ∀ G_ : Finset (GaussianInt × GaussianInt), G_ ⊆ P_ ×ˢ Q_ →
      (n_ : ℚ≥0) ^ 2 ≤ κ_ * #G_ →
      ∀ S_ : Finset GaussianInt, (#S_ : ℚ≥0) ≤ κ_ * n_ → (∀ p_ ∈ G_, μ_ * p_.1 + ν_ * p_.2 ∈ S_) →
      ∃ P'_ ⊆ P_, ∃ Q'_ ⊆ Q_,
        (n_ : ℚ≥0) ^ 2 ≤ κ_ ^ c₁ * #(G_.filter (fun p_ => p_.1 ∈ P'_ ∧ p_.2 ∈ Q'_)) ∧
        (#(Finset.image (AddMonoidHom.mulLeft μ_) P'_ + Finset.image (AddMonoidHom.mulLeft ν_) Q'_) : ℚ≥0) ≤ κ_ ^ c₁ * n_))
    {e : GaussianInt} (he : e ≠ 0) {u v : ℤ} (hu : u ≠ 0) (huv : v - u ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) {κ : ℚ≥0} (hκ : 2 ≤ κ)
    {P : Finset GaussianInt} (hP : #P ≤ n) {G : Finset (GaussianInt × GaussianInt)}
    (hG : G ⊆ P ×ˢ P)
    (hinj : Set.InjOn (fun p : GaussianInt × GaussianInt => p.2 - p.1)
      (G : Set (GaussianInt × GaussianInt)))
    {S : Finset GaussianInt} (hS : (#S : ℚ≥0) ≤ κ * n)
    (h : ∀ p ∈ G, (((v - u : ℤ) : GaussianInt) * e) * p.1 + ((u : GaussianInt) * e) * p.2 ∈ S)
    (hdense : (n : ℚ≥0) ^ 2 ≤ κ * #G) :
    (n : ℚ≥0) ≤ κ ^ (c₁ ^ 2 * (2 * (2 * ((v - u).natAbs + u.natAbs + 0 + 3) + 1) + 1)) := by
  have hμ : ((v - u : ℤ) : GaussianInt) * e ≠ 0 := mul_ne_zero (by exact_mod_cast huv) he
  have hν : (u : GaussianInt) * e ≠ 0 := mul_ne_zero (by exact_mod_cast hu) he
  have hrel : ((u : ℤ) : GaussianInt) * ((((v - u : ℤ) : GaussianInt) * e) *
      (((v - u : ℤ) : GaussianInt) * e)) =
      ((v - u : ℤ) : GaussianInt) * ((((v - u : ℤ) : GaussianInt) * e) * ((u : GaussianInt) * e)) +
      ((0 : ℤ) : GaussianInt) * ((((v - u : ℤ) : GaussianInt) * e) * ((u : GaussianInt) * e)) := by
    push_cast; ring
  have := pattern_bound hc hB hμ hν hμ hν hu hrel hn hκ hP hG hinj hS hS h h hdense
  simpa using this

lemma cell_add_rem (δ : ℤ) (z : GaussianInt) : z = (δ : GaussianInt) * ((⟨z.re / δ, z.im / δ⟩ : GaussianInt)) + ((⟨z.re % δ, z.im % δ⟩ : GaussianInt)) := by
  apply Zsqrtd.ext
  · simp [Int.mul_ediv_add_emod]
  · simp [Int.mul_ediv_add_emod]

lemma rem_bounds {δ : ℤ} (hδ : 0 < δ) (z : GaussianInt) :
    0 ≤ (((⟨z.re % δ, z.im % δ⟩ : GaussianInt))).re ∧ (((⟨z.re % δ, z.im % δ⟩ : GaussianInt))).re < δ ∧ 0 ≤ (((⟨z.re % δ, z.im % δ⟩ : GaussianInt))).im ∧ (((⟨z.re % δ, z.im % δ⟩ : GaussianInt))).im < δ :=
  ⟨Int.emod_nonneg _ hδ.ne', Int.emod_lt_of_pos _ hδ, Int.emod_nonneg _ hδ.ne',
    Int.emod_lt_of_pos _ hδ⟩

lemma comb_bound (u v s t δ : ℤ) (hs : 0 ≤ s) (hs' : s < δ) (ht : 0 ≤ t) (ht' : t < δ) :
    |u * s - v * t| ≤ (|u| + |v|) * δ :=
  calc |u * s - v * t| ≤ |u * s| + |v * t| := abs_sub _ _
    _ = |u| * s + |v| * t := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
    _ ≤ |u| * δ + |v| * δ := by gcongr
    _ = (|u| + |v|) * δ := by ring

lemma mul_rem_bound {δ : ℤ} (hδ : 0 < δ) (α z : GaussianInt) :
    |(α * ((⟨z.re % δ, z.im % δ⟩ : GaussianInt))).re| ≤ (|α.re| + |α.im|) * δ ∧ |(α * ((⟨z.re % δ, z.im % δ⟩ : GaussianInt))).im| ≤ (|α.re| + |α.im|) * δ := by
  obtain ⟨h1, h2, h3, h4⟩ := rem_bounds hδ z
  constructor
  · have := comb_bound α.re α.im _ _ δ h1 h2 h3 h4
    simpa [sub_eq_add_neg] using this
  · have := comb_bound α.re (-α.im) _ _ δ h3 h4 h1 h2
    simpa [sub_eq_add_neg, add_comm] using this

lemma eps_bound {δ : ℤ} (hδ : 0 < δ) (α β γ ε z₁ z₂ z₃ : GaussianInt)
    (h : (δ : GaussianInt) * ε = α * ((⟨z₁.re % δ, z₁.im % δ⟩ : GaussianInt)) - β * ((⟨z₂.re % δ, z₂.im % δ⟩ : GaussianInt)) - γ * ((⟨z₃.re % δ, z₃.im % δ⟩ : GaussianInt))) :
    |ε.re| ≤ (|α.re| + |α.im|) + (|β.re| + |β.im|) + (|γ.re| + |γ.im|) ∧ |ε.im| ≤ (|α.re| + |α.im|) + (|β.re| + |β.im|) + (|γ.re| + |γ.im|) := by
  obtain ⟨a1, a2⟩ := mul_rem_bound hδ α z₁
  obtain ⟨b1, b2⟩ := mul_rem_bound hδ β z₂
  obtain ⟨c1, c2⟩ := mul_rem_bound hδ γ z₃
  have e1 : ((δ : GaussianInt) * ε).re = δ * ε.re := by simp
  have e2 : ((δ : GaussianInt) * ε).im = δ * ε.im := by simp
  have hre : δ * ε.re = (α * ((⟨z₁.re % δ, z₁.im % δ⟩ : GaussianInt))).re - (β * ((⟨z₂.re % δ, z₂.im % δ⟩ : GaussianInt))).re - (γ * ((⟨z₃.re % δ, z₃.im % δ⟩ : GaussianInt))).re := by
    rw [← e1, h, Zsqrtd.re_sub, Zsqrtd.re_sub]
  have him : δ * ε.im = (α * ((⟨z₁.re % δ, z₁.im % δ⟩ : GaussianInt))).im - (β * ((⟨z₂.re % δ, z₂.im % δ⟩ : GaussianInt))).im - (γ * ((⟨z₃.re % δ, z₃.im % δ⟩ : GaussianInt))).im := by
    rw [← e2, h, Zsqrtd.im_sub, Zsqrtd.im_sub]
  constructor
  · have : δ * |ε.re| ≤ δ * ((|α.re| + |α.im|) + (|β.re| + |β.im|) + (|γ.re| + |γ.im|)) := by
      rw [← abs_of_pos hδ, ← abs_mul, abs_of_pos hδ, hre]
      rw [abs_le] at a1 b1 c1 ⊢
      constructor <;> nlinarith [a1.1, a1.2, b1.1, b1.2, c1.1, c1.2]
    exact le_of_mul_le_mul_left this hδ
  · have : δ * |ε.im| ≤ δ * ((|α.re| + |α.im|) + (|β.re| + |β.im|) + (|γ.re| + |γ.im|)) := by
      rw [← abs_of_pos hδ, ← abs_mul, abs_of_pos hδ, him]
      rw [abs_le] at a2 b2 c2 ⊢
      constructor <;> nlinarith [a2.1, a2.2, b2.1, b2.2, c2.1, c2.2]
    exact le_of_mul_le_mul_left this hδ

/-- A copy `p, p + a t, p + b t` of the pattern `0, a, b` gives a relation between cells. -/
lemma cell_relation {δ : ℤ} (hδ : 0 < δ) (a b p t : GaussianInt) :
    ∃ ε : GaussianInt, (a - b) * ((⟨p.re / δ, p.im / δ⟩ : GaussianInt)) + b * ((⟨(p + a * t).re / δ, (p + a * t).im / δ⟩ : GaussianInt)) =
        a * ((⟨(p + b * t).re / δ, (p + b * t).im / δ⟩ : GaussianInt)) + ε ∧
      |ε.re| ≤ (|a.re| + |a.im|) + (|(a - b).re| + |(a - b).im|) + (|b.re| + |b.im|) ∧ |ε.im| ≤ (|a.re| + |a.im|) + (|(a - b).re| + |(a - b).im|) + (|b.re| + |b.im|) := by
  refine ⟨(a - b) * ((⟨p.re / δ, p.im / δ⟩ : GaussianInt)) + b * ((⟨(p + a * t).re / δ, (p + a * t).im / δ⟩ : GaussianInt)) - a * ((⟨(p + b * t).re / δ, (p + b * t).im / δ⟩ : GaussianInt)), by ring, ?_⟩
  have hp := cell_add_rem δ p
  have hq := cell_add_rem δ (p + a * t)
  have hr := cell_add_rem δ (p + b * t)
  apply eps_bound hδ a (a - b) b _ (p + b * t) p (p + a * t)
  linear_combination (-(a - b)) * hp - b * hq + a * hr

/-- Equal ((⟨force.re / differences, force.im / differences⟩ : GaussianInt)) nearby point differences. -/
lemma cell_diff_lt {δ : ℤ} (hδ : 0 < δ) (p q p' q' : GaussianInt)
    (h : ((⟨q.re / δ, q.im / δ⟩ : GaussianInt)) - ((⟨p.re / δ, p.im / δ⟩ : GaussianInt)) = ((⟨q'.re / δ, q'.im / δ⟩ : GaussianInt)) - ((⟨p'.re / δ, p'.im / δ⟩ : GaussianInt))) :
    |((q - p) - (q' - p')).re| < 2 * δ ∧ |((q - p) - (q' - p')).im| < 2 * δ := by
  have hre : q.re / δ - p.re / δ = q'.re / δ - p'.re / δ := by
    have := congrArg Zsqrtd.re h
    simpa using this
  have him : q.im / δ - p.im / δ = q'.im / δ - p'.im / δ := by
    have := congrArg Zsqrtd.im h
    simpa using this
  have hre' : δ * (q.re / δ - p.re / δ) = δ * (q'.re / δ - p'.re / δ) := by rw [hre]
  have him' : δ * (q.im / δ - p.im / δ) = δ * (q'.im / δ - p'.im / δ) := by rw [him]
  have d1 := Int.mul_ediv_add_emod q.re δ
  have d2 := Int.mul_ediv_add_emod p.re δ
  have d3 := Int.mul_ediv_add_emod q'.re δ
  have d4 := Int.mul_ediv_add_emod p'.re δ
  have d5 := Int.mul_ediv_add_emod q.im δ
  have d6 := Int.mul_ediv_add_emod p.im δ
  have d7 := Int.mul_ediv_add_emod q'.im δ
  have d8 := Int.mul_ediv_add_emod p'.im δ
  have n1 := Int.emod_nonneg q.re hδ.ne'
  have n2 := Int.emod_nonneg p.re hδ.ne'
  have n3 := Int.emod_nonneg q'.re hδ.ne'
  have n4 := Int.emod_nonneg p'.re hδ.ne'
  have n5 := Int.emod_nonneg q.im hδ.ne'
  have n6 := Int.emod_nonneg p.im hδ.ne'
  have n7 := Int.emod_nonneg q'.im hδ.ne'
  have n8 := Int.emod_nonneg p'.im hδ.ne'
  have l1 := Int.emod_lt_of_pos q.re hδ
  have l2 := Int.emod_lt_of_pos p.re hδ
  have l3 := Int.emod_lt_of_pos q'.re hδ
  have l4 := Int.emod_lt_of_pos p'.re hδ
  have l5 := Int.emod_lt_of_pos q.im hδ
  have l6 := Int.emod_lt_of_pos p.im hδ
  have l7 := Int.emod_lt_of_pos q'.im hδ
  have l8 := Int.emod_lt_of_pos p'.im hδ
  simp only [Zsqrtd.re_sub, Zsqrtd.im_sub]
  constructor
  · rw [abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> linarith

lemma mem_ebox {e : ℤ} {ε : GaussianInt} (h1 : |ε.re| ≤ e) (h2 : |ε.im| ≤ e) : ε ∈ (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-e) e) ×ˢ (Finset.Icc (-e) e))) :=
  mem_image.2 ⟨(ε.re, ε.im),
    mem_product.2 ⟨mem_Icc.2 (abs_le.1 h1), mem_Icc.2 (abs_le.1 h2)⟩, Zsqrtd.ext rfl rfl⟩

lemma card_ebox_le (e₀ : ℕ) : #((Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-(e₀ : ℤ)) (e₀ : ℤ)) ×ˢ (Finset.Icc (-(e₀ : ℤ)) (e₀ : ℤ))))) ≤ (2 * e₀ + 1) ^ 2 := by
  refine card_image_le.trans ?_
  rw [card_product, Int.card_Icc]
  have : ((e₀ : ℤ) + 1 - -(e₀ : ℤ)).toNat = 2 * e₀ + 1 := by omega
  rw [this, pow_two]

lemma sum_card_le (a : GaussianInt) (P : Finset GaussianInt) (e₀ n : ℕ) (hP : #P ≤ n)
    (κ : ℚ≥0) (hκ : (((2 * e₀ + 1) ^ 2 : ℕ) : ℚ≥0) ≤ κ) :
    (#((Finset.image (AddMonoidHom.mulLeft a) P) + (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-(e₀ : ℤ)) (e₀ : ℤ)) ×ˢ (Finset.Icc (-(e₀ : ℤ)) (e₀ : ℤ))))) : ℚ≥0) ≤ κ * n := by
  have h1 : #((Finset.image (AddMonoidHom.mulLeft a) P) + (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-(e₀ : ℤ)) (e₀ : ℤ)) ×ˢ (Finset.Icc (-(e₀ : ℤ)) (e₀ : ℤ))))) ≤ n * (2 * e₀ + 1) ^ 2 :=
    card_add_le.trans (Nat.mul_le_mul (card_image_le.trans hP) (card_ebox_le e₀))
  calc (#((Finset.image (AddMonoidHom.mulLeft a) P) + (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-(e₀ : ℤ)) (e₀ : ℤ)) ×ˢ (Finset.Icc (-(e₀ : ℤ)) (e₀ : ℤ))))) : ℚ≥0) ≤ ((n * (2 * e₀ + 1) ^ 2 : ℕ) : ℚ≥0) := by
        exact_mod_cast h1
    _ = (((2 * e₀ + 1) ^ 2 : ℕ) : ℚ≥0) * n := by push_cast; ring
    _ ≤ κ * n := by gcongr

/-- **Pattern lemma, discretised.** `W` is a set of points meeting at most `n` cells of side
`δ`; `T` is a set of dilation factors (squares of primes in the application) whose multiples by
`a` are pairwise `2δ`-separated; every `t ∈ T` has a copy `p, p + a t, p + b t, p + c t` of the
non-concyclic pattern `0, a, b, c` inside `W`. Then `T` is small. Conditional on
Balog–Szemerédi–Gowers. -/
theorem pattern_cells {c₁ : ℕ} (hc : 1 ≤ c₁) (hB : (∀ (μ_ ν_ : GaussianInt), μ_ ≠ 0 → ν_ ≠ 0 → ∀ (n_ : ℕ) (κ_ : ℚ≥0), 2 ≤ κ_ →
    ∀ (P_ Q_ : Finset GaussianInt), #P_ ≤ n_ → #Q_ ≤ n_ → ∀ G_ : Finset (GaussianInt × GaussianInt), G_ ⊆ P_ ×ˢ Q_ →
      (n_ : ℚ≥0) ^ 2 ≤ κ_ * #G_ →
      ∀ S_ : Finset GaussianInt, (#S_ : ℚ≥0) ≤ κ_ * n_ → (∀ p_ ∈ G_, μ_ * p_.1 + ν_ * p_.2 ∈ S_) →
      ∃ P'_ ⊆ P_, ∃ Q'_ ⊆ Q_,
        (n_ : ℚ≥0) ^ 2 ≤ κ_ ^ c₁ * #(G_.filter (fun p_ => p_.1 ∈ P'_ ∧ p_.2 ∈ Q'_)) ∧
        (#(Finset.image (AddMonoidHom.mulLeft μ_) P'_ + Finset.image (AddMonoidHom.mulLeft ν_) Q'_) : ℚ≥0) ≤ κ_ ^ c₁ * n_))
    {δ : ℤ} (hδ : 0 < δ) {a b c : GaussianInt} (hab : a - b ≠ 0) (hb : b ≠ 0)
    (hac : a - c ≠ 0) (hc0 : c ≠ 0) (hD : (((a - c) * b).re * ((a - b) * c).im - ((a - c) * b).im * ((a - b) * c).re) ≠ 0)
    {e₀ : ℕ} (he1 : (|a.re| + |a.im|) + (|(a - b).re| + |(a - b).im|) + (|b.re| + |b.im|) ≤ e₀) (he2 : (|a.re| + |a.im|) + (|(a - c).re| + |(a - c).im|) + (|c.re| + |c.im|) ≤ e₀)
    {n : ℕ} (hn : 1 ≤ n) {κ : ℚ≥0} (hκ : 2 ≤ κ) (hκe : (((2 * e₀ + 1) ^ 2 : ℕ) : ℚ≥0) ≤ κ)
    {W : Finset GaussianInt} (hW : #(W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt)))) ≤ n) {T : Finset GaussianInt}
    (hsep : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' →
      2 * δ ≤ |(a * (t - t')).re| ∨ 2 * δ ≤ |(a * (t - t')).im|)
    (hcopy : ∀ t ∈ T, ∃ p, p ∈ W ∧ p + a * t ∈ W ∧ p + b * t ∈ W ∧ p + c * t ∈ W)
    (hdense : (n : ℚ≥0) ^ 2 ≤ κ * #T) :
    (n : ℚ≥0) ≤ κ ^ (c₁ ^ 2 * (2 * (2 * (((((a - b) * (a - c)).re * ((a - b) * c).im - ((a - b) * (a - c)).im * ((a - b) * c).re)).natAbs +
      ((((a - c) * b).re * ((a - b) * c).im - ((a - c) * b).im * ((a - b) * c).re)).natAbs +
      ((((a - c) * b).re * ((a - b) * (a - c)).im - ((a - c) * b).im * ((a - b) * (a - c)).re)).natAbs + 3) + 1) + 1)) := by
  have hch : ∀ t, ∃ p, t ∈ T → (p ∈ W ∧ p + a * t ∈ W ∧ p + b * t ∈ W ∧ p + c * t ∈ W) := by
    intro t
    by_cases ht : t ∈ T
    · obtain ⟨p, hp⟩ := hcopy t ht
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose pt hpt using hch
  -- injectivity of the ((⟨on.re / difference, on.im / difference⟩ : GaussianInt)) T
  have hφ : Set.InjOn (fun t => ((⟨(pt t + a * t).re / δ, (pt t + a * t).im / δ⟩ : GaussianInt)) - ((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt))) (T : Set GaussianInt) := by
    intro t ht t' ht' heq
    by_contra hne
    obtain ⟨d1, d2⟩ := cell_diff_lt hδ (pt t) (pt t + a * t) (pt t') (pt t' + a * t') heq
    have e : (pt t + a * t - pt t) - (pt t' + a * t' - pt t') = a * (t - t') := by ring
    rw [e] at d1 d2
    rcases hsep t ht t' ht' hne with h | h
    · exact absurd d1 (not_lt.2 h)
    · exact absurd d2 (not_lt.2 h)
  have hpair : Set.InjOn (fun t => (((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt)), ((⟨(pt t + a * t).re / δ, (pt t + a * t).im / δ⟩ : GaussianInt))))
      (T : Set GaussianInt) := by
    intro t ht t' ht' heq
    apply hφ ht ht'
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    simp only at h1 h2
    simp only [h1, h2]
  have hGcard : #(T.image (fun t => (((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt)), ((⟨(pt t + a * t).re / δ, (pt t + a * t).im / δ⟩ : GaussianInt))))) = #T :=
    card_image_of_injOn hpair
  have hGsub : T.image (fun t => (((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt)), ((⟨(pt t + a * t).re / δ, (pt t + a * t).im / δ⟩ : GaussianInt)))) ⊆
      (W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt)))) ×ˢ (W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt)))) := by
    intro g hg
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hg
    exact mem_product.2 ⟨mem_image_of_mem _ (hpt t ht).1, mem_image_of_mem _ (hpt t ht).2.1⟩
  have hinj : Set.InjOn (fun p : GaussianInt × GaussianInt => p.2 - p.1)
      ((T.image (fun t => (((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt)), ((⟨(pt t + a * t).re / δ, (pt t + a * t).im / δ⟩ : GaussianInt)))) :
        Finset (GaussianInt × GaussianInt)) : Set (GaussianInt × GaussianInt)) := by
    intro g hg g' hg' heq
    obtain ⟨t, ht, rfl⟩ := mem_image.1 (by exact_mod_cast hg)
    obtain ⟨t', ht', rfl⟩ := mem_image.1 (by exact_mod_cast hg')
    have := hφ (by exact_mod_cast ht) (by exact_mod_cast ht') heq
    rw [this]
  have h₁ : ∀ g ∈ T.image (fun t => (((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt)), ((⟨(pt t + a * t).re / δ, (pt t + a * t).im / δ⟩ : GaussianInt)))),
      (a - b) * g.1 + b * g.2 ∈ (Finset.image (AddMonoidHom.mulLeft a) (W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt))))) + (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-(e₀ : ℤ)) (e₀ : ℤ)) ×ˢ (Finset.Icc (-(e₀ : ℤ)) (e₀ : ℤ)))) := by
    intro g hg
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hg
    obtain ⟨ε, hε, r1, r2⟩ := cell_relation hδ a b (pt t) t
    rw [hε]
    exact add_mem_add (mem_dil.2 ⟨_, mem_image_of_mem _ (hpt t ht).2.2.1, rfl⟩)
      (mem_ebox (r1.trans he1) (r2.trans he1))
  have h₂ : ∀ g ∈ T.image (fun t => (((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt)), ((⟨(pt t + a * t).re / δ, (pt t + a * t).im / δ⟩ : GaussianInt)))),
      (a - c) * g.1 + c * g.2 ∈ (Finset.image (AddMonoidHom.mulLeft a) (W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt))))) + (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-(e₀ : ℤ)) (e₀ : ℤ)) ×ˢ (Finset.Icc (-(e₀ : ℤ)) (e₀ : ℤ)))) := by
    intro g hg
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hg
    obtain ⟨ε, hε, r1, r2⟩ := cell_relation hδ a c (pt t) t
    rw [hε]
    exact add_mem_add (mem_dil.2 ⟨_, mem_image_of_mem _ (hpt t ht).2.2.2, rfl⟩)
      (mem_ebox (r1.trans he2) (r2.trans he2))
  have hS := sum_card_le a (W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt)))) e₀ n hW κ hκe
  rw [← hGcard] at hdense
  exact pattern_bound_gaussian hc hB hab hb hac hc0 hD hn hκ hW hGsub hinj hS hS h₁ h₂ hdense

/-- **Pattern lemma, discretised, collinear case.** Pattern `0, v e, u e` with integers
`u ≠ 0`, `v ≠ u`. Conditional on Balog–Szemerédi–Gowers. -/
theorem pattern_cells_collinear {c₁ : ℕ} (hc : 1 ≤ c₁) (hB : (∀ (μ_ ν_ : GaussianInt), μ_ ≠ 0 → ν_ ≠ 0 → ∀ (n_ : ℕ) (κ_ : ℚ≥0), 2 ≤ κ_ →
    ∀ (P_ Q_ : Finset GaussianInt), #P_ ≤ n_ → #Q_ ≤ n_ → ∀ G_ : Finset (GaussianInt × GaussianInt), G_ ⊆ P_ ×ˢ Q_ →
      (n_ : ℚ≥0) ^ 2 ≤ κ_ * #G_ →
      ∀ S_ : Finset GaussianInt, (#S_ : ℚ≥0) ≤ κ_ * n_ → (∀ p_ ∈ G_, μ_ * p_.1 + ν_ * p_.2 ∈ S_) →
      ∃ P'_ ⊆ P_, ∃ Q'_ ⊆ Q_,
        (n_ : ℚ≥0) ^ 2 ≤ κ_ ^ c₁ * #(G_.filter (fun p_ => p_.1 ∈ P'_ ∧ p_.2 ∈ Q'_)) ∧
        (#(Finset.image (AddMonoidHom.mulLeft μ_) P'_ + Finset.image (AddMonoidHom.mulLeft ν_) Q'_) : ℚ≥0) ≤ κ_ ^ c₁ * n_))
    {δ : ℤ} (hδ : 0 < δ) {e : GaussianInt} (he : e ≠ 0) {u v : ℤ} (hu : u ≠ 0)
    (huv : v - u ≠ 0) {e₀ : ℕ}
    (he1 : (|((v : GaussianInt) * e).re| + |((v : GaussianInt) * e).im|) + (|((v : GaussianInt) * e - (u : GaussianInt) * e).re| + |((v : GaussianInt) * e - (u : GaussianInt) * e).im|) +
      (|((u : GaussianInt) * e).re| + |((u : GaussianInt) * e).im|) ≤ e₀)
    {n : ℕ} (hn : 1 ≤ n) {κ : ℚ≥0} (hκ : 2 ≤ κ) (hκe : (((2 * e₀ + 1) ^ 2 : ℕ) : ℚ≥0) ≤ κ)
    {W : Finset GaussianInt} (hW : #(W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt)))) ≤ n) {T : Finset GaussianInt}
    (hsep : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' →
      2 * δ ≤ |((v : GaussianInt) * e * (t - t')).re| ∨
        2 * δ ≤ |((v : GaussianInt) * e * (t - t')).im|)
    (hcopy : ∀ t ∈ T, ∃ p, p ∈ W ∧ p + (v : GaussianInt) * e * t ∈ W ∧
      p + (u : GaussianInt) * e * t ∈ W)
    (hdense : (n : ℚ≥0) ^ 2 ≤ κ * #T) :
    (n : ℚ≥0) ≤ κ ^ (c₁ ^ 2 * (2 * (2 * ((v - u).natAbs + u.natAbs + 0 + 3) + 1) + 1)) := by
  have hch : ∀ t, ∃ p, t ∈ T → (p ∈ W ∧ p + (v : GaussianInt) * e * t ∈ W ∧
      p + (u : GaussianInt) * e * t ∈ W) := by
    intro t
    by_cases ht : t ∈ T
    · obtain ⟨p, hp⟩ := hcopy t ht
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose pt hpt using hch
  have hφ : Set.InjOn (fun t => ((⟨(pt t + (v : GaussianInt) * e * t).re / δ, (pt t + (v : GaussianInt) * e * t).im / δ⟩ : GaussianInt)) - ((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt)))
      (T : Set GaussianInt) := by
    intro t ht t' ht' heq
    by_contra hne
    obtain ⟨d1, d2⟩ := cell_diff_lt hδ (pt t) (pt t + (v : GaussianInt) * e * t) (pt t')
      (pt t' + (v : GaussianInt) * e * t') heq
    have e' : (pt t + (v : GaussianInt) * e * t - pt t) -
        (pt t' + (v : GaussianInt) * e * t' - pt t') = (v : GaussianInt) * e * (t - t') := by
      ring
    rw [e'] at d1 d2
    rcases hsep t ht t' ht' hne with h | h
    · exact absurd d1 (not_lt.2 h)
    · exact absurd d2 (not_lt.2 h)
  have hpair : Set.InjOn (fun t => (((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt)), ((⟨(pt t + (v : GaussianInt) * e * t).re / δ, (pt t + (v : GaussianInt) * e * t).im / δ⟩ : GaussianInt))))
      (T : Set GaussianInt) := by
    intro t ht t' ht' heq
    apply hφ ht ht'
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    simp only at h1 h2
    simp only [h1, h2]
  have hGcard : #(T.image (fun t => (((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt)), ((⟨(pt t + (v : GaussianInt) * e * t).re / δ, (pt t + (v : GaussianInt) * e * t).im / δ⟩ : GaussianInt)))))
      = #T := card_image_of_injOn hpair
  have hGsub : T.image (fun t => (((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt)), ((⟨(pt t + (v : GaussianInt) * e * t).re / δ, (pt t + (v : GaussianInt) * e * t).im / δ⟩ : GaussianInt)))) ⊆
      (W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt)))) ×ˢ (W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt)))) := by
    intro g hg
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hg
    exact mem_product.2 ⟨mem_image_of_mem _ (hpt t ht).1, mem_image_of_mem _ (hpt t ht).2.1⟩
  have hinj : Set.InjOn (fun p : GaussianInt × GaussianInt => p.2 - p.1)
      ((T.image (fun t => (((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt)), ((⟨(pt t + (v : GaussianInt) * e * t).re / δ, (pt t + (v : GaussianInt) * e * t).im / δ⟩ : GaussianInt)))) :
        Finset (GaussianInt × GaussianInt)) : Set (GaussianInt × GaussianInt)) := by
    intro g hg g' hg' heq
    obtain ⟨t, ht, rfl⟩ := mem_image.1 (by exact_mod_cast hg)
    obtain ⟨t', ht', rfl⟩ := mem_image.1 (by exact_mod_cast hg')
    have := hφ (by exact_mod_cast ht) (by exact_mod_cast ht') heq
    rw [this]
  have hcast : ((v - u : ℤ) : GaussianInt) * e = (v : GaussianInt) * e - (u : GaussianInt) * e := by
    push_cast; ring
  have h₁ : ∀ g ∈ T.image (fun t => (((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt)), ((⟨(pt t + (v : GaussianInt) * e * t).re / δ, (pt t + (v : GaussianInt) * e * t).im / δ⟩ : GaussianInt)))),
      (((v - u : ℤ) : GaussianInt) * e) * g.1 + ((u : GaussianInt) * e) * g.2 ∈
        (Finset.image (AddMonoidHom.mulLeft ((v : GaussianInt) * e)) (W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt))))) + (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-(e₀ : ℤ)) (e₀ : ℤ)) ×ˢ (Finset.Icc (-(e₀ : ℤ)) (e₀ : ℤ)))) := by
    intro g hg
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hg
    obtain ⟨ε, hε, r1, r2⟩ := cell_relation hδ ((v : GaussianInt) * e) ((u : GaussianInt) * e)
      (pt t) t
    rw [hcast, hε]
    exact add_mem_add (mem_dil.2 ⟨_, mem_image_of_mem _ (hpt t ht).2.2, rfl⟩)
      (mem_ebox (r1.trans he1) (r2.trans he1))
  have hS := sum_card_le ((v : GaussianInt) * e) (W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt)))) e₀ n hW κ hκe
  rw [← hGcard] at hdense
  exact pattern_bound_collinear hc hB he hu huv hn hκ hW hGsub hinj hS h₁ hdense

end Part0

section Part1

open Finset
open Classical

lemma norm_eq (z : GaussianInt) : Zsqrtd.norm z = z.re ^ 2 + z.im ^ 2 := by
  simp [Zsqrtd.norm_def]; ring

lemma norm_nonneg' (z : GaussianInt) : 0 ≤ Zsqrtd.norm z := by
  rw [norm_eq]; positivity

lemma one_le_norm {z : GaussianInt} (hz : z ≠ 0) : 1 ≤ Zsqrtd.norm z := by
  have := GaussianInt.norm_pos.2 hz
  omega

lemma path_dist {b : ℕ → ℤ × ℤ} {l : ℕ} (hb : (∀ j_ : ℕ, j_ + 1 < l → |(b (j_ + 1)).1 - (b j_).1| + |(b (j_ + 1)).2 - (b j_).2| = 1)) :
    ∀ d j : ℕ, j + d < l →
      |(b (j + d)).1 - (b j).1| ≤ d ∧ |(b (j + d)).2 - (b j).2| ≤ d := by
  intro d
  induction d with
  | zero => intro j _; simp
  | succ d ih =>
    intro j hj
    obtain ⟨h1, h2⟩ := ih j (by omega)
    have hs := hb (j + d) (by omega)
    have e : j + (d + 1) = j + d + 1 := by omega
    rw [e]
    have n1 := abs_nonneg ((b (j + d + 1)).1 - (b (j + d)).1)
    have n2 := abs_nonneg ((b (j + d + 1)).2 - (b (j + d)).2)
    constructor
    · calc |(b (j + d + 1)).1 - (b j).1|
          = |((b (j + d + 1)).1 - (b (j + d)).1) + ((b (j + d)).1 - (b j).1)| := by ring_nf
        _ ≤ |(b (j + d + 1)).1 - (b (j + d)).1| + |(b (j + d)).1 - (b j).1| := abs_add_le _ _
        _ ≤ 1 + d := by linarith
        _ = ((d + 1 : ℕ) : ℤ) := by push_cast; ring
    · calc |(b (j + d + 1)).2 - (b j).2|
          = |((b (j + d + 1)).2 - (b (j + d)).2) + ((b (j + d)).2 - (b j).2)| := by ring_nf
        _ ≤ |(b (j + d + 1)).2 - (b (j + d)).2| + |(b (j + d)).2 - (b j).2| := abs_add_le _ _
        _ ≤ 1 + d := by linarith
        _ = ((d + 1 : ℕ) : ℤ) := by push_cast; ring

/-- Points in boxes `j₁ ≤ j₂` of a path are close. -/
lemma pts_close {K : ℕ} {b : ℕ → ℤ × ℤ} {l : ℕ} (hb : (∀ j_ : ℕ, j_ + 1 < l → |(b (j_ + 1)).1 - (b j_).1| + |(b (j_ + 1)).2 - (b j_).2| = 1)) {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂)
    (h2 : j₂ < l) {z z' : GaussianInt} (hz : (((K : ℕ) : ℤ) * (b j₁).1 ≤ z.re ∧ z.re < ((K : ℕ) : ℤ) * ((b j₁).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j₁).2 ≤ z.im ∧ z.im < ((K : ℕ) : ℤ) * ((b j₁).2 + 1))) (hz' : (((K : ℕ) : ℤ) * (b j₂).1 ≤ z'.re ∧ z'.re < ((K : ℕ) : ℤ) * ((b j₂).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j₂).2 ≤ z'.im ∧ z'.im < ((K : ℕ) : ℤ) * ((b j₂).2 + 1))) :
    |z'.re - z.re| < ((j₂ - j₁ + 1 : ℕ) : ℤ) * K ∧ |z'.im - z.im| < ((j₂ - j₁ + 1 : ℕ) : ℤ) * K := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  obtain ⟨h1, h2'⟩ := path_dist hb d j₁ h2
  have e : j₁ + d - j₁ + 1 = d + 1 := by omega
  rw [e]
  obtain ⟨a1, a2, a3, a4⟩ := hz
  obtain ⟨b1, b2, b3, b4⟩ := hz'
  have hK : (0 : ℤ) ≤ (K : ℤ) := by positivity
  rw [abs_le] at h1 h2'
  have u1 := mul_le_mul_of_nonneg_left h1.1 hK
  have u2 := mul_le_mul_of_nonneg_left h1.2 hK
  have u3 := mul_le_mul_of_nonneg_left h2'.1 hK
  have u4 := mul_le_mul_of_nonneg_left h2'.2 hK
  push_cast
  constructor
  · rw [abs_lt]; constructor <;> nlinarith
  · rw [abs_lt]; constructor <;> nlinarith

lemma norm_close {K : ℕ} {b : ℕ → ℤ × ℤ} {l : ℕ} (hb : (∀ j_ : ℕ, j_ + 1 < l → |(b (j_ + 1)).1 - (b j_).1| + |(b (j_ + 1)).2 - (b j_).2| = 1)) {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂)
    (h2 : j₂ < l) {z z' : GaussianInt} (hz : (((K : ℕ) : ℤ) * (b j₁).1 ≤ z.re ∧ z.re < ((K : ℕ) : ℤ) * ((b j₁).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j₁).2 ≤ z.im ∧ z.im < ((K : ℕ) : ℤ) * ((b j₁).2 + 1))) (hz' : (((K : ℕ) : ℤ) * (b j₂).1 ≤ z'.re ∧ z'.re < ((K : ℕ) : ℤ) * ((b j₂).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j₂).2 ≤ z'.im ∧ z'.im < ((K : ℕ) : ℤ) * ((b j₂).2 + 1))) :
    Zsqrtd.norm (z' - z) < 2 * (((j₂ - j₁ + 1 : ℕ) : ℤ) * K) ^ 2 := by
  obtain ⟨h1, h2⟩ := pts_close hb h12 h2 hz hz'
  rw [norm_eq, Zsqrtd.re_sub, Zsqrtd.im_sub]
  have s1 := sq_lt_sq' (abs_lt.1 h1).1 (abs_lt.1 h1).2
  have s2 := sq_lt_sq' (abs_lt.1 h2).1 (abs_lt.1 h2).2
  linarith

/-- Distinct multiples of `p²` are at distance at least `N(p)`. -/
lemma hit_norm {p z z' : GaussianInt} (hz : p ^ 2 ∣ z) (hz' : p ^ 2 ∣ z') (hne : z ≠ z') :
    Zsqrtd.norm p ^ 2 ≤ Zsqrtd.norm (z' - z) := by
  obtain ⟨β, hβ⟩ := dvd_sub hz' hz
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hβ
    exact hne (sub_eq_zero.1 hβ).symm
  rw [hβ, Zsqrtd.norm_mul, show p ^ 2 = p * p from pow_two p, Zsqrtd.norm_mul]
  have := one_le_norm hβ0
  have hn : 0 ≤ Zsqrtd.norm p * Zsqrtd.norm p := mul_self_nonneg _
  nlinarith

/-- Two distinct multiples of `p²` in boxes `j₁ ≤ j₂` of a path force a gap. -/
lemma hit_gap {K : ℕ} {b : ℕ → ℤ × ℤ} {l : ℕ} (hb : (∀ j_ : ℕ, j_ + 1 < l → |(b (j_ + 1)).1 - (b j_).1| + |(b (j_ + 1)).2 - (b j_).2| = 1)) {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂)
    (h2 : j₂ < l) {p z z' : GaussianInt} (hz : (((K : ℕ) : ℤ) * (b j₁).1 ≤ z.re ∧ z.re < ((K : ℕ) : ℤ) * ((b j₁).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j₁).2 ≤ z.im ∧ z.im < ((K : ℕ) : ℤ) * ((b j₁).2 + 1))) (hz' : (((K : ℕ) : ℤ) * (b j₂).1 ≤ z'.re ∧ z'.re < ((K : ℕ) : ℤ) * ((b j₂).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j₂).2 ≤ z'.im ∧ z'.im < ((K : ℕ) : ℤ) * ((b j₂).2 + 1)))
    (hd : p ^ 2 ∣ z) (hd' : p ^ 2 ∣ z') (hne : z ≠ z') :
    Zsqrtd.norm p < 2 * (((j₂ - j₁ + 1 : ℕ) : ℤ) * K) := by
  have h1 := hit_norm hd hd' hne
  have h3 := norm_close hb h12 h2 hz hz'
  have hn := norm_nonneg' p
  have hx : (0 : ℤ) ≤ ((j₂ - j₁ + 1 : ℕ) : ℤ) * K := by positivity
  by_contra hcon
  push Not at hcon
  have : (2 * (((j₂ - j₁ + 1 : ℕ) : ℤ) * K)) ^ 2 ≤ Zsqrtd.norm p ^ 2 :=
    pow_le_pow_left₀ (by positivity) hcon 2
  nlinarith

lemma inBox_inj {K : ℕ} (hK : 0 < K) {q q' : ℤ × ℤ} {z : GaussianInt} (h : (((K : ℕ) : ℤ) * q.1 ≤ z.re ∧ z.re < ((K : ℕ) : ℤ) * (q.1 + 1) ∧ ((K : ℕ) : ℤ) * q.2 ≤ z.im ∧ z.im < ((K : ℕ) : ℤ) * (q.2 + 1)))
    (h' : (((K : ℕ) : ℤ) * q'.1 ≤ z.re ∧ z.re < ((K : ℕ) : ℤ) * (q'.1 + 1) ∧ ((K : ℕ) : ℤ) * q'.2 ≤ z.im ∧ z.im < ((K : ℕ) : ℤ) * (q'.2 + 1))) : q = q' := by
  have hKz : (0 : ℤ) < (K : ℤ) := by exact_mod_cast hK
  obtain ⟨a1, a2, a3, a4⟩ := h
  obtain ⟨b1, b2, b3, b4⟩ := h'
  have e1 : q.1 < q'.1 + 1 := lt_of_mul_lt_mul_left (lt_of_le_of_lt a1 b2) hKz.le
  have e2 : q'.1 < q.1 + 1 := lt_of_mul_lt_mul_left (lt_of_le_of_lt b1 a2) hKz.le
  have e3 : q.2 < q'.2 + 1 := lt_of_mul_lt_mul_left (lt_of_le_of_lt a3 b4) hKz.le
  have e4 : q'.2 < q.2 + 1 := lt_of_mul_lt_mul_left (lt_of_le_of_lt b3 a4) hKz.le
  exact Prod.ext (by omega) (by omega)

lemma div_eq_lt {g a c : ℕ} (hg : 0 < g) (h : a / g = c / g) : c < a + g := by
  have h1 := Nat.div_mul_le_self a g
  have h2 := Nat.lt_div_mul_add (a := c) hg
  rw [← h] at h2
  omega

/-- Two different boxes of a short stretch cannot both contain a multiple of `p²`. -/
lemma no_two_hits {K g : ℕ} (hK : 0 < K) {b : ℕ → ℤ × ℤ} {l : ℕ} (hb : (∀ j_ : ℕ, j_ + 1 < l → |(b (j_ + 1)).1 - (b j_).1| + |(b (j_ + 1)).2 - (b j_).2| = 1))
    (hinj : Set.InjOn b (Set.Iio l)) {p : GaussianInt}
    (hp : ((2 * g * K : ℕ) : ℤ) ≤ Zsqrtd.norm p) {j₁ j₂ : ℕ} (h12 : j₁ < j₂) (h2 : j₂ < l)
    (hclose : j₂ < j₁ + g) {z z' : GaussianInt} (hz : (((K : ℕ) : ℤ) * (b j₁).1 ≤ z.re ∧ z.re < ((K : ℕ) : ℤ) * ((b j₁).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j₁).2 ≤ z.im ∧ z.im < ((K : ℕ) : ℤ) * ((b j₁).2 + 1)))
    (hz' : (((K : ℕ) : ℤ) * (b j₂).1 ≤ z'.re ∧ z'.re < ((K : ℕ) : ℤ) * ((b j₂).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j₂).2 ≤ z'.im ∧ z'.im < ((K : ℕ) : ℤ) * ((b j₂).2 + 1))) (hd : p ^ 2 ∣ z) (hd' : p ^ 2 ∣ z') : False := by
  have hne : z ≠ z' := by
    rintro rfl
    have := hinj (show j₁ ∈ Set.Iio l from by simp; omega) (show j₂ ∈ Set.Iio l from h2)
      (inBox_inj hK hz hz')
    omega
  have hgap := hit_gap hb h12.le h2 hz hz' hd hd' hne
  have hle : ((j₂ - j₁ + 1 : ℕ) : ℤ) ≤ (g : ℤ) := by exact_mod_cast (by omega : j₂ - j₁ + 1 ≤ g)
  have hK0 : (0 : ℤ) ≤ (K : ℤ) := by positivity
  have := mul_le_mul_of_nonneg_right hle hK0
  push_cast at hp
  nlinarith

/-- A window of `N` blocks of length `g` contains at most `N` hits of `p`. -/
lemma hits_le {K g N : ℕ} (hK : 0 < K) (hg : 0 < g) {b : ℕ → ℤ × ℤ} {l : ℕ} (hb : (∀ j_ : ℕ, j_ + 1 < l → |(b (j_ + 1)).1 - (b j_).1| + |(b (j_ + 1)).2 - (b j_).2| = 1))
    (hinj : Set.InjOn b (Set.Iio l)) {p : GaussianInt} {hit : ℕ → Prop}
    (hhit : ∀ j, hit j ↔ ∃ z, (((K : ℕ) : ℤ) * (b j).1 ≤ z.re ∧ z.re < ((K : ℕ) : ℤ) * ((b j).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j).2 ≤ z.im ∧ z.im < ((K : ℕ) : ℤ) * ((b j).2 + 1)) ∧ p ^ 2 ∣ z)
    (hp : ((2 * g * K : ℕ) : ℤ) ≤ Zsqrtd.norm p) {lo hi : ℕ} (hhi : hi ≤ l)
    (hlen : hi ≤ lo + N * g) : #((Ico lo hi).filter hit) ≤ N := by
  have hmaps : ∀ j ∈ (Ico lo hi).filter hit, (j - lo) / g ∈ range N := by
    intro j hj
    rw [mem_filter, mem_Ico] at hj
    rw [mem_range, Nat.div_lt_iff_lt_mul hg]
    omega
  have hinjOn : Set.InjOn (fun j => (j - lo) / g)
      ((Ico lo hi).filter hit : Finset ℕ) := by
    intro j₁ h₁ j₂ h₂ heq
    have h₁' := mem_filter.1 (by exact_mod_cast h₁)
    have h₂' := mem_filter.1 (by exact_mod_cast h₂)
    rw [mem_Ico] at h₁' h₂'
    obtain ⟨z, hz, hd⟩ := (hhit _).1 h₁'.2
    obtain ⟨z', hz', hd'⟩ := (hhit _).1 h₂'.2
    have c1 := div_eq_lt hg heq
    have c2 := div_eq_lt hg heq.symm
    rcases lt_trichotomy j₁ j₂ with h | h | h
    · exact absurd (no_two_hits hK hb hinj hp h (by omega) (by omega) hz hz' hd hd') id
    · exact h
    · exact absurd (no_two_hits hK hb hinj hp h (by omega) (by omega) hz' hz hd' hd) id
  have := card_le_card_of_injOn _ hmaps hinjOn
  simpa using this

lemma cross_par (c v : GaussianInt) :
    (((-c) * c).re * ((v - c) * (c + v)).im - ((-c) * c).im * ((v - c) * (c + v)).re) = -2 * (c.re * v.re + c.im * v.im) * (c.re * v.im - c.im * v.re) := by
  simp; ring

lemma cross_perp (c₁ c₂ v : GaussianInt) :
    (c₁.re * c₂.im - c₁.im * c₂.re) * Zsqrtd.norm v = (c₁.re * v.re + c₁.im * v.im) * (v.re * c₂.im - v.im * c₂.re) - (c₂.re * v.re + c₂.im * v.im) * (v.re * c₁.im - v.im * c₁.re) := by
  rw [norm_eq]; ring

lemma cross_sub_self (a b : GaussianInt) : ((a - b).re * b.im - (a - b).im * b.re) = (a.re * b.im - a.im * b.re) := by
  simp; ring

lemma cross_neg_two (v : GaussianInt) : ((v - 2 * v).re * (2 * v).im - (v - 2 * v).im * (2 * v).re) = 0 := by
  simp; ring

lemma cross_swap (a b : GaussianInt) : (a.re * b.im - a.im * b.re) = -(b.re * a.im - b.im * a.re) := by
  simp; ring

/-- Three distinct points of `S` whose translates by the same `v ≠ 0` are in `S` give a good
pattern inside `S`. -/
lemma three_bases (S : GaussianInt → Prop) {β₁ β₂ β₃ v : GaussianInt} (h12 : β₁ ≠ β₂)
    (h13 : β₁ ≠ β₃) (h23 : β₂ ≠ β₃) (hv : v ≠ 0) (s1 : S β₁) (s2 : S β₂) (s3 : S β₃)
    (t1 : S (β₁ + v)) (t2 : S (β₂ + v)) (t3 : S (β₃ + v)) :
    ∃ P a b c, S P ∧ S (P + a) ∧ S (P + b) ∧ S (P + c) ∧ (a ≠ 0 ∧ a - b ≠ 0 ∧ b ≠ 0 ∧ a - c ≠ 0 ∧ c ≠ 0 ∧ ((b = c ∧ (a - b).re * b.im - (a - b).im * b.re = 0) ∨ ((a - c) * b).re * ((a - b) * c).im - ((a - c) * b).im * ((a - b) * c).re ≠ 0)) := by
  have h2v : (2 : GaussianInt) * v ≠ 0 := mul_ne_zero two_ne_zero hv
  -- a point `β` with `β - β₁` parallel to `v` gives a collinear pattern
  have par : ∀ β, S β → S (β + v) → β ≠ β₁ → ((β - β₁).re * v.im - (β - β₁).im * v.re) = 0 →
      ∃ P a b c, S P ∧ S (P + a) ∧ S (P + b) ∧ S (P + c) ∧ (a ≠ 0 ∧ a - b ≠ 0 ∧ b ≠ 0 ∧ a - c ≠ 0 ∧ c ≠ 0 ∧ ((b = c ∧ (a - b).re * b.im - (a - b).im * b.re = 0) ∨ ((a - c) * b).re * ((a - b) * c).im - ((a - c) * b).im * ((a - b) * c).re ≠ 0)) := by
    intro β sβ tβ hne hcr
    by_cases hβ : β = β₁ + v
    · refine ⟨β₁, v, 2 * v, 2 * v, s1, t1, ?_, ?_, hv, ?_, h2v, ?_, h2v, Or.inl ⟨rfl, cross_neg_two v⟩⟩
      · have : β₁ + 2 * v = β + v := by rw [hβ]; ring
        rw [this]; exact tβ
      · have : β₁ + 2 * v = β + v := by rw [hβ]; ring
        rw [this]; exact tβ
      · intro h; apply hv; linear_combination -h
      · intro h; apply hv; linear_combination -h
    · have hb : β - β₁ ≠ 0 := sub_ne_zero.2 hne
      have hab : v - (β - β₁) ≠ 0 := by
        intro h; apply hβ; linear_combination -h
      have e : β₁ + (β - β₁) = β := by ring
      refine ⟨β₁, v, β - β₁, β - β₁, s1, t1, ?_, ?_, hv, hab, hb, hab, hb, Or.inl ⟨rfl, ?_⟩⟩
      · rw [e]; exact sβ
      · rw [e]; exact sβ
      · rw [cross_sub_self, cross_swap, hcr, neg_zero]
  by_cases p2 : ((β₂ - β₁).re * v.im - (β₂ - β₁).im * v.re) = 0
  · exact par β₂ s2 t2 (Ne.symm h12) p2
  by_cases p3 : ((β₃ - β₁).re * v.im - (β₃ - β₁).im * v.re) = 0
  · exact par β₃ s3 t3 (Ne.symm h13) p3
  -- a point with nonzero (and.re * (gives.re * a.im - gives.im * a.re).re + and.im * (gives.re * a.im - gives.im * a.re).im) parallelogram pattern
  have pgram : ∀ β, S β → S (β + v) → ((β - β₁).re * v.im - (β - β₁).im * v.re) ≠ 0 → ((β - β₁).re * v.re + (β - β₁).im * v.im) ≠ 0 →
      ∃ P a b c, S P ∧ S (P + a) ∧ S (P + b) ∧ S (P + c) ∧ (a ≠ 0 ∧ a - b ≠ 0 ∧ b ≠ 0 ∧ a - c ≠ 0 ∧ c ≠ 0 ∧ ((b = c ∧ (a - b).re * b.im - (a - b).im * b.re = 0) ∨ ((a - c) * b).re * ((a - b) * c).im - ((a - c) * b).im * ((a - b) * c).re ≠ 0)) := by
    intro β sβ tβ hcr hdt
    have hb : β - β₁ ≠ 0 := by
      rintro h; rw [h] at hcr; simp at hcr
    have hab : v - (β - β₁) ≠ 0 := by
      intro h
      have : β - β₁ = v := by linear_combination -h
      rw [this] at hcr; simp at hcr; exact hcr (by ring)
    have hc : β - β₁ + v ≠ 0 := by
      intro h
      have : β - β₁ = -v := by linear_combination h
      rw [this] at hcr; simp at hcr; exact hcr (by ring)
    have hac : v - (β - β₁ + v) ≠ 0 := by
      intro h; apply hb; linear_combination -h
    refine ⟨β₁, v, β - β₁, β - β₁ + v, s1, t1, ?_, ?_, hv, hab, hb, hac, hc, Or.inr ?_⟩
    · have : β₁ + (β - β₁) = β := by ring
      rw [this]; exact sβ
    · have : β₁ + (β - β₁ + v) = β + v := by ring
      rw [this]; exact tβ
    · have e : (v - (β - β₁ + v)) * (β - β₁) = (-(β - β₁)) * (β - β₁) := by ring
      rw [e, cross_par]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hdt) hcr
  by_cases d2 : ((β₂ - β₁).re * v.re + (β₂ - β₁).im * v.im) = 0
  · by_cases d3 : ((β₃ - β₁).re * v.re + (β₃ - β₁).im * v.im) = 0
    · -- both perpendicular to `v`: the three base points are collinear
      have hN : Zsqrtd.norm v ≠ 0 := by
        have := one_le_norm hv
        omega
      have hcr : ((β₂ - β₁).re * (β₃ - β₁).im - (β₂ - β₁).im * (β₃ - β₁).re) = 0 := by
        have := cross_perp (β₂ - β₁) (β₃ - β₁) v
        rw [d2, d3, zero_mul, zero_mul, sub_zero] at this
        exact (mul_eq_zero.1 this).resolve_right hN
      have hb : β₃ - β₁ ≠ 0 := sub_ne_zero.2 (Ne.symm h13)
      have hab : (β₂ - β₁) - (β₃ - β₁) ≠ 0 := by
        intro h; apply h23; linear_combination h
      refine ⟨β₁, β₂ - β₁, β₃ - β₁, β₃ - β₁, s1, ?_, ?_, ?_, sub_ne_zero.2 (Ne.symm h12),
        hab, hb, hab, hb, Or.inl ⟨rfl, ?_⟩⟩
      · have : β₁ + (β₂ - β₁) = β₂ := by ring
        rw [this]; exact s2
      · have : β₁ + (β₃ - β₁) = β₃ := by ring
        rw [this]; exact s3
      · have : β₁ + (β₃ - β₁) = β₃ := by ring
        rw [this]; exact s3
      · rw [cross_sub_self]; exact hcr
    · exact pgram β₃ s3 t3 p3 d3
  · exact pgram β₂ s2 t2 p2 d2

set_option maxHeartbeats 1000000 in
/-- A prime with many hits in a window carries a good pattern there. -/
lemma heavy_pattern {K g r : ℕ} (hK : 0 < K) (hg : 0 < g) (hr : 0 < r) {b : ℕ → ℤ × ℤ} {l : ℕ}
    (hb : (∀ j_ : ℕ, j_ + 1 < l → |(b (j_ + 1)).1 - (b j_).1| + |(b (j_ + 1)).2 - (b j_).2| = 1)) (hinj : Set.InjOn b (Set.Iio l)) {p : GaussianInt} {hit : ℕ → Prop}
    (hhit : ∀ j, hit j ↔ ∃ z, (((K : ℕ) : ℤ) * (b j).1 ≤ z.re ∧ z.re < ((K : ℕ) : ℤ) * ((b j).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j).2 ≤ z.im ∧ z.im < ((K : ℕ) : ℤ) * ((b j).2 + 1)) ∧ p ^ 2 ∣ z)
    (hp : ((2 * g * K : ℕ) : ℤ) ≤ Zsqrtd.norm p) {lo hi : ℕ} (hhi : hi ≤ l)
    (hlen : hi ≤ lo + 16 * r ^ 3 * g)
    (hheavy : 32 * r ^ 2 ≤ #((Ico lo hi).filter hit)) :
    ∃ P a₁ a₂ a₃ : GaussianInt, (a₁ ≠ 0 ∧ a₁ - a₂ ≠ 0 ∧ a₂ ≠ 0 ∧ a₁ - a₃ ≠ 0 ∧ a₃ ≠ 0 ∧ ((a₂ = a₃ ∧ (a₁ - a₂).re * a₂.im - (a₁ - a₂).im * a₂.re = 0) ∨ ((a₁ - a₃) * a₂).re * ((a₁ - a₂) * a₃).im - ((a₁ - a₃) * a₂).im * ((a₁ - a₂) * a₃).re ≠ 0)) ∧
      (∃ j, lo ≤ j ∧ j < hi ∧ (((K : ℕ) : ℤ) * (b j).1 ≤ (p ^ 2 * P).re ∧ (p ^ 2 * P).re < ((K : ℕ) : ℤ) * ((b j).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j).2 ≤ (p ^ 2 * P).im ∧ (p ^ 2 * P).im < ((K : ℕ) : ℤ) * ((b j).2 + 1))) ∧
      (∃ j, lo ≤ j ∧ j < hi ∧ (((K : ℕ) : ℤ) * (b j).1 ≤ (p ^ 2 * (P + a₁)).re ∧ (p ^ 2 * (P + a₁)).re < ((K : ℕ) : ℤ) * ((b j).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j).2 ≤ (p ^ 2 * (P + a₁)).im ∧ (p ^ 2 * (P + a₁)).im < ((K : ℕ) : ℤ) * ((b j).2 + 1))) ∧
      (∃ j, lo ≤ j ∧ j < hi ∧ (((K : ℕ) : ℤ) * (b j).1 ≤ (p ^ 2 * (P + a₂)).re ∧ (p ^ 2 * (P + a₂)).re < ((K : ℕ) : ℤ) * ((b j).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j).2 ≤ (p ^ 2 * (P + a₂)).im ∧ (p ^ 2 * (P + a₂)).im < ((K : ℕ) : ℤ) * ((b j).2 + 1))) ∧
      (∃ j, lo ≤ j ∧ j < hi ∧ (((K : ℕ) : ℤ) * (b j).1 ≤ (p ^ 2 * (P + a₃)).re ∧ (p ^ 2 * (P + a₃)).re < ((K : ℕ) : ℤ) * ((b j).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j).2 ≤ (p ^ 2 * (P + a₃)).im ∧ (p ^ 2 * (P + a₃)).im < ((K : ℕ) : ℤ) * ((b j).2 + 1))) := by
  have hrg : 0 < r * g := Nat.mul_pos hr hg
  have hKz : (0 : ℤ) < (K : ℤ) := by exact_mod_cast hK
  have hgz : (0 : ℤ) < (g : ℤ) := by exact_mod_cast hg
  choose! zf hzf using (fun j (h : hit j) => (hhit j).1 h)
  have memJ : ∀ j ∈ (Ico lo hi).filter hit, lo ≤ j ∧ j < hi ∧ hit j := by
    intro j hj
    rw [mem_filter, mem_Ico] at hj
    exact ⟨hj.1.1, hj.1.2, hj.2⟩
  -- distinct indices give distinct hits
  have zf_inj : ∀ j₁ ∈ (Ico lo hi).filter hit,
      ∀ j₂ ∈ (Ico lo hi).filter hit, zf j₁ = zf j₂ → j₁ = j₂ := by
    intro j₁ h₁ j₂ h₂ heq
    obtain ⟨_, a2, a3⟩ := memJ j₁ h₁
    obtain ⟨_, b2, b3⟩ := memJ j₂ h₂
    have e1 := (hzf j₁ a3).1
    have e2 := (hzf j₂ b3).1
    rw [heq] at e1
    exact hinj (show j₁ ∈ Set.Iio l from by simp; omega) (show j₂ ∈ Set.Iio l from by simp; omega)
      (inBox_inj hK e1 e2)
  -- the hits that are not first in their coarse block
  have hminc : #(((Ico lo hi).filter hit).filter (fun j =>
      ∀ j' ∈ (Ico lo hi).filter hit,
        (j' - lo) / (r * g) = (j - lo) / (r * g) → ¬ j' < j)) ≤ 16 * r ^ 2 := by
    have hmaps : ∀ j ∈ ((Ico lo hi).filter hit).filter (fun j =>
        ∀ j' ∈ (Ico lo hi).filter hit,
          (j' - lo) / (r * g) = (j - lo) / (r * g) → ¬ j' < j),
        (j - lo) / (r * g) ∈ range (16 * r ^ 2) := by
      intro j hj
      obtain ⟨a1, a2, _⟩ := memJ j (mem_of_mem_filter j hj)
      rw [mem_range, Nat.div_lt_iff_lt_mul hrg]
      have : 16 * r ^ 3 * g = 16 * r ^ 2 * (r * g) := by ring
      omega
    have hio : Set.InjOn (fun j => (j - lo) / (r * g))
        ((((Ico lo hi).filter hit).filter (fun j =>
          ∀ j' ∈ (Ico lo hi).filter hit,
            (j' - lo) / (r * g) = (j - lo) / (r * g) → ¬ j' < j) : Finset ℕ) : Set ℕ) := by
      intro j₁ h₁ j₂ h₂ heq
      have h₁' := mem_filter.1 (by exact_mod_cast h₁)
      have h₂' := mem_filter.1 (by exact_mod_cast h₂)
      have n1 := h₁'.2 j₂ h₂'.1 heq.symm
      have n2 := h₂'.2 j₁ h₁'.1 heq
      omega
    have := card_le_card_of_injOn _ hmaps hio
    simpa using this
  have hsplit := card_filter_add_card_filter_not (s := (Ico lo hi).filter hit)
    (fun j => ∀ j' ∈ (Ico lo hi).filter hit,
      (j' - lo) / (r * g) = (j - lo) / (r * g) → ¬ j' < j)
  have hJ' : 16 * r ^ 2 ≤ #(((Ico lo hi).filter hit).filter (fun j =>
      ¬ ∀ j' ∈ (Ico lo hi).filter hit,
        (j' - lo) / (r * g) = (j - lo) / (r * g) → ¬ j' < j)) := by omega
  -- predecessors
  have hpred : ∀ j, j ∈ ((Ico lo hi).filter hit).filter (fun j =>
      ¬ ∀ j' ∈ (Ico lo hi).filter hit,
        (j' - lo) / (r * g) = (j - lo) / (r * g) → ¬ j' < j) →
      ∃ j', j' ∈ (Ico lo hi).filter hit ∧
        (j' - lo) / (r * g) = (j - lo) / (r * g) ∧ j' < j := by
    intro j hj
    have := (mem_filter.1 hj).2
    push Not at this
    obtain ⟨j', h1, h2, h3⟩ := this
    exact ⟨j', h1, h2, h3⟩
  choose! pr hpr using hpred
  have hvex : ∀ j, j ∈ ((Ico lo hi).filter hit).filter (fun j =>
      ¬ ∀ j' ∈ (Ico lo hi).filter hit,
        (j' - lo) / (r * g) = (j - lo) / (r * g) → ¬ j' < j) →
      ∃ β, zf j - zf (pr j) = p ^ 2 * β := by
    intro j hj
    obtain ⟨h1, _, _⟩ := hpr j hj
    exact dvd_sub (hzf j (memJ j (mem_of_mem_filter j hj)).2.2).2 (hzf (pr j) (memJ _ h1).2.2).2
  choose! vv hvv using hvex
  set J := (Ico lo hi).filter hit with hJdef
  set J' := J.filter (fun j =>
    ¬ ∀ j' ∈ J, (j' - lo) / (r * g) = (j - lo) / (r * g) → ¬ j' < j) with hJ'def
  -- the difference vectors are short
  have hvnorm : ∀ j ∈ J', 2 * Zsqrtd.norm (vv j) < (r : ℤ) ^ 2 := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := hpr j hj
    obtain ⟨a1, a2, a3⟩ := memJ j (mem_of_mem_filter j hj)
    obtain ⟨b1, b2, b3⟩ := memJ (pr j) h1
    have hc := norm_close hb h3.le (by omega : j < l) (hzf (pr j) b3).1 (hzf j a3).1
    rw [hvv j hj, Zsqrtd.norm_mul, show p ^ 2 = p * p from pow_two p, Zsqrtd.norm_mul] at hc
    have hd' := div_eq_lt hrg h2
    have hd : j < pr j + r * g := by omega
    have hle : ((j - pr j + 1 : ℕ) : ℤ) ≤ (r : ℤ) * g := by
      exact_mod_cast (by omega : j - pr j + 1 ≤ r * g)
    have hn0 := norm_nonneg' (vv j)
    have hpn := norm_nonneg' p
    push_cast at hp
    have h4 : (2 * (g : ℤ) * K) ^ 2 ≤ Zsqrtd.norm p * Zsqrtd.norm p := by
      nlinarith [mul_nonneg hgz.le hKz.le]
    have h5 : (((j - pr j + 1 : ℕ) : ℤ) * K) ^ 2 ≤ ((r : ℤ) * g * K) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hle hKz.le) 2
    have h6 := mul_le_mul_of_nonneg_right h4 hn0
    by_contra hcon
    push Not at hcon
    have h7 := mul_le_mul_of_nonneg_left hcon (sq_nonneg ((g : ℤ) * K))
    nlinarith
  have hvmem : ∀ j ∈ J', vv j ∈ (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-(((r - 1 : ℕ) : ℤ))) (((r - 1 : ℕ) : ℤ))) ×ˢ (Finset.Icc (-(((r - 1 : ℕ) : ℤ))) (((r - 1 : ℕ) : ℤ))))) := by
    intro j hj
    have h := hvnorm j hj
    rw [norm_eq] at h
    have hr1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by
      rw [Nat.cast_sub hr]; simp
    have hrz : (0 : ℤ) ≤ r := by positivity
    have e1 : |(vv j).re| < r := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (vv j).im]) hrz
    have e2 : |(vv j).im| < r := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (vv j).re]) hrz
    exact mem_ebox (by rw [hr1]; omega) (by rw [hr1]; omega)
  have hcardV : #((Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-(((r - 1 : ℕ) : ℤ))) (((r - 1 : ℕ) : ℤ))) ×ˢ (Finset.Icc (-(((r - 1 : ℕ) : ℤ))) (((r - 1 : ℕ) : ℤ)))))) * 2 < #J' := by
    have h1 := card_ebox_le (r - 1)
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h1 ⊢
    nlinarith
  obtain ⟨v, _, hfib⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hvmem hcardV
  obtain ⟨j₁, m1, j₂, m2, j₃, m3, n12, n13, n23⟩ := two_lt_card.1 hfib
  rw [mem_filter] at m1 m2 m3
  have k1 := hpr j₁ m1.1
  have k2 := hpr j₂ m2.1
  have k3 := hpr j₃ m3.1
  have i1 := memJ j₁ (mem_of_mem_filter j₁ m1.1)
  have i2 := memJ j₂ (mem_of_mem_filter j₂ m2.1)
  have i3 := memJ j₃ (mem_of_mem_filter j₃ m3.1)
  have o1 := memJ _ k1.1
  have o2 := memJ _ k2.1
  have o3 := memJ _ k3.1
  obtain ⟨q1, hq1⟩ := (hzf _ o1.2.2).2
  obtain ⟨q2, hq2⟩ := (hzf _ o2.2.2).2
  obtain ⟨q3, hq3⟩ := (hzf _ o3.2.2).2
  have e1 : zf j₁ = p ^ 2 * (q1 + v) := by
    have := hvv j₁ m1.1
    rw [m1.2] at this
    linear_combination this + hq1
  have e2 : zf j₂ = p ^ 2 * (q2 + v) := by
    have := hvv j₂ m2.1
    rw [m2.2] at this
    linear_combination this + hq2
  have e3 : zf j₃ = p ^ 2 * (q3 + v) := by
    have := hvv j₃ m3.1
    rw [m3.2] at this
    linear_combination this + hq3
  have d12 : q1 ≠ q2 := by
    intro h
    have hz : zf j₁ = zf j₂ := by rw [e1, e2, h]
    exact n12 (zf_inj j₁ (mem_of_mem_filter j₁ m1.1) j₂ (mem_of_mem_filter j₂ m2.1) hz)
  have d13 : q1 ≠ q3 := by
    intro h
    have hz : zf j₁ = zf j₃ := by rw [e1, e3, h]
    exact n13 (zf_inj j₁ (mem_of_mem_filter j₁ m1.1) j₃ (mem_of_mem_filter j₃ m3.1) hz)
  have d23 : q2 ≠ q3 := by
    intro h
    have hz : zf j₂ = zf j₃ := by rw [e2, e3, h]
    exact n23 (zf_inj j₂ (mem_of_mem_filter j₂ m2.1) j₃ (mem_of_mem_filter j₃ m3.1) hz)
  have hv0 : v ≠ 0 := by
    intro h0
    have : zf j₁ = zf (pr j₁) := by rw [e1, hq1, h0, add_zero]
    have := zf_inj j₁ (mem_of_mem_filter j₁ m1.1) (pr j₁) k1.1 this
    have := k1.2.2
    omega
  obtain ⟨P, x₁, x₂, x₃, sP, s1, s2, s3, hgood⟩ := three_bases
    (fun β => ∃ j, lo ≤ j ∧ j < hi ∧ (((K : ℕ) : ℤ) * (b j).1 ≤ (p ^ 2 * β).re ∧ (p ^ 2 * β).re < ((K : ℕ) : ℤ) * ((b j).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j).2 ≤ (p ^ 2 * β).im ∧ (p ^ 2 * β).im < ((K : ℕ) : ℤ) * ((b j).2 + 1))) d12 d13 d23 hv0
    ⟨_, o1.1, o1.2.1, by rw [← hq1]; exact (hzf _ o1.2.2).1⟩
    ⟨_, o2.1, o2.2.1, by rw [← hq2]; exact (hzf _ o2.2.2).1⟩
    ⟨_, o3.1, o3.2.1, by rw [← hq3]; exact (hzf _ o3.2.2).1⟩
    ⟨_, i1.1, i1.2.1, by rw [← e1]; exact (hzf _ i1.2.2).1⟩
    ⟨_, i2.1, i2.2.1, by rw [← e2]; exact (hzf _ i2.2.2).1⟩
    ⟨_, i3.1, i3.2.1, by rw [← e3]; exact (hzf _ i3.2.2).1⟩
  exact ⟨P, x₁, x₂, x₃, hgood, sP, s1, s2, s3⟩

end Part1

section Part2

open Finset
open Classical
open scoped Pointwise

/-- Pattern lemma, discretised, with the integer relation between the slopes as a hypothesis. -/
theorem pattern_cells_rel {c₁ : ℕ} (hc : 1 ≤ c₁) (hB : (∀ (μ_ ν_ : GaussianInt), μ_ ≠ 0 → ν_ ≠ 0 → ∀ (n_ : ℕ) (κ_ : ℚ≥0), 2 ≤ κ_ →
    ∀ (P_ Q_ : Finset GaussianInt), #P_ ≤ n_ → #Q_ ≤ n_ → ∀ G_ : Finset (GaussianInt × GaussianInt), G_ ⊆ P_ ×ˢ Q_ →
      (n_ : ℚ≥0) ^ 2 ≤ κ_ * #G_ →
      ∀ S_ : Finset GaussianInt, (#S_ : ℚ≥0) ≤ κ_ * n_ → (∀ p_ ∈ G_, μ_ * p_.1 + ν_ * p_.2 ∈ S_) →
      ∃ P'_ ⊆ P_, ∃ Q'_ ⊆ Q_,
        (n_ : ℚ≥0) ^ 2 ≤ κ_ ^ c₁ * #(G_.filter (fun p_ => p_.1 ∈ P'_ ∧ p_.2 ∈ Q'_)) ∧
        (#(Finset.image (AddMonoidHom.mulLeft μ_) P'_ + Finset.image (AddMonoidHom.mulLeft ν_) Q'_) : ℚ≥0) ≤ κ_ ^ c₁ * n_))
    {δ : ℤ} (hδ : 0 < δ) {a b c : GaussianInt} (hab : a - b ≠ 0) (hb : b ≠ 0)
    (hac : a - c ≠ 0) (hc0 : c ≠ 0) {D x y : ℤ} (hD : D ≠ 0)
    (hrel : (D : GaussianInt) * ((a - b) * (a - c)) = x * ((a - c) * b) + y * ((a - b) * c))
    {e₀ : ℕ} (he1 : (|a.re| + |a.im|) + (|(a - b).re| + |(a - b).im|) + (|b.re| + |b.im|) ≤ e₀) (he2 : (|a.re| + |a.im|) + (|(a - c).re| + |(a - c).im|) + (|c.re| + |c.im|) ≤ e₀)
    {n : ℕ} (hn : 1 ≤ n) {κ : ℚ≥0} (hκ : 2 ≤ κ) (hκe : (((2 * e₀ + 1) ^ 2 : ℕ) : ℚ≥0) ≤ κ)
    {W : Finset GaussianInt} (hW : #(W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt)))) ≤ n) {T : Finset GaussianInt}
    (hsep : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' →
      2 * δ ≤ |(a * (t - t')).re| ∨ 2 * δ ≤ |(a * (t - t')).im|)
    (hcopy : ∀ t ∈ T, ∃ p, p ∈ W ∧ p + a * t ∈ W ∧ p + b * t ∈ W ∧ p + c * t ∈ W)
    (hdense : (n : ℚ≥0) ^ 2 ≤ κ * #T) :
    (n : ℚ≥0) ≤ κ ^ (c₁ ^ 2 * (2 * (2 * (x.natAbs + D.natAbs + y.natAbs + 3) + 1) + 1)) := by
  have hch : ∀ t, ∃ p, t ∈ T → (p ∈ W ∧ p + a * t ∈ W ∧ p + b * t ∈ W ∧ p + c * t ∈ W) := by
    intro t
    by_cases ht : t ∈ T
    · obtain ⟨p, hp⟩ := hcopy t ht
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose pt hpt using hch
  -- injectivity of the ((⟨on.re / difference, on.im / difference⟩ : GaussianInt)) T
  have hφ : Set.InjOn (fun t => ((⟨(pt t + a * t).re / δ, (pt t + a * t).im / δ⟩ : GaussianInt)) - ((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt))) (T : Set GaussianInt) := by
    intro t ht t' ht' heq
    by_contra hne
    obtain ⟨d1, d2⟩ := cell_diff_lt hδ (pt t) (pt t + a * t) (pt t') (pt t' + a * t') heq
    have e : (pt t + a * t - pt t) - (pt t' + a * t' - pt t') = a * (t - t') := by ring
    rw [e] at d1 d2
    rcases hsep t ht t' ht' hne with h | h
    · exact absurd d1 (not_lt.2 h)
    · exact absurd d2 (not_lt.2 h)
  have hpair : Set.InjOn (fun t => (((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt)), ((⟨(pt t + a * t).re / δ, (pt t + a * t).im / δ⟩ : GaussianInt))))
      (T : Set GaussianInt) := by
    intro t ht t' ht' heq
    apply hφ ht ht'
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    simp only at h1 h2
    simp only [h1, h2]
  have hGcard : #(T.image (fun t => (((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt)), ((⟨(pt t + a * t).re / δ, (pt t + a * t).im / δ⟩ : GaussianInt))))) = #T :=
    card_image_of_injOn hpair
  have hGsub : T.image (fun t => (((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt)), ((⟨(pt t + a * t).re / δ, (pt t + a * t).im / δ⟩ : GaussianInt)))) ⊆
      (W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt)))) ×ˢ (W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt)))) := by
    intro g hg
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hg
    exact mem_product.2 ⟨mem_image_of_mem _ (hpt t ht).1, mem_image_of_mem _ (hpt t ht).2.1⟩
  have hinj : Set.InjOn (fun p : GaussianInt × GaussianInt => p.2 - p.1)
      ((T.image (fun t => (((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt)), ((⟨(pt t + a * t).re / δ, (pt t + a * t).im / δ⟩ : GaussianInt)))) :
        Finset (GaussianInt × GaussianInt)) : Set (GaussianInt × GaussianInt)) := by
    intro g hg g' hg' heq
    obtain ⟨t, ht, rfl⟩ := mem_image.1 (by exact_mod_cast hg)
    obtain ⟨t', ht', rfl⟩ := mem_image.1 (by exact_mod_cast hg')
    have := hφ (by exact_mod_cast ht) (by exact_mod_cast ht') heq
    rw [this]
  have h₁ : ∀ g ∈ T.image (fun t => (((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt)), ((⟨(pt t + a * t).re / δ, (pt t + a * t).im / δ⟩ : GaussianInt)))),
      (a - b) * g.1 + b * g.2 ∈ (Finset.image (AddMonoidHom.mulLeft a) (W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt))))) + (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-(e₀ : ℤ)) (e₀ : ℤ)) ×ˢ (Finset.Icc (-(e₀ : ℤ)) (e₀ : ℤ)))) := by
    intro g hg
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hg
    obtain ⟨ε, hε, r1, r2⟩ := cell_relation hδ a b (pt t) t
    rw [hε]
    exact add_mem_add (mem_dil.2 ⟨_, mem_image_of_mem _ (hpt t ht).2.2.1, rfl⟩)
      (mem_ebox (r1.trans he1) (r2.trans he1))
  have h₂ : ∀ g ∈ T.image (fun t => (((⟨(pt t).re / δ, (pt t).im / δ⟩ : GaussianInt)), ((⟨(pt t + a * t).re / δ, (pt t + a * t).im / δ⟩ : GaussianInt)))),
      (a - c) * g.1 + c * g.2 ∈ (Finset.image (AddMonoidHom.mulLeft a) (W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt))))) + (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-(e₀ : ℤ)) (e₀ : ℤ)) ×ˢ (Finset.Icc (-(e₀ : ℤ)) (e₀ : ℤ)))) := by
    intro g hg
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hg
    obtain ⟨ε, hε, r1, r2⟩ := cell_relation hδ a c (pt t) t
    rw [hε]
    exact add_mem_add (mem_dil.2 ⟨_, mem_image_of_mem _ (hpt t ht).2.2.2, rfl⟩)
      (mem_ebox (r1.trans he2) (r2.trans he2))
  have hS := sum_card_le a (W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt)))) e₀ n hW κ hκe
  rw [← hGcard] at hdense
  exact pattern_bound hc hB hab hb hac hc0 hD hrel hn hκ hW hGsub hinj hS hS h₁ h₂ hdense


lemma abs_cross_le (u v : GaussianInt) : |(u.re * v.im - u.im * v.re)| ≤ Zsqrtd.norm u + Zsqrtd.norm v := by
  rw [norm_eq, norm_eq, abs_le]
  constructor <;> nlinarith [sq_nonneg (u.re - v.im), sq_nonneg (u.re + v.im),
    sq_nonneg (u.im - v.re), sq_nonneg (u.im + v.re)]

lemma abs_dot_le (u v : GaussianInt) : |(u.re * v.re + u.im * v.im)| ≤ Zsqrtd.norm u + Zsqrtd.norm v := by
  rw [norm_eq, norm_eq, abs_le]
  constructor <;> nlinarith [sq_nonneg (u.re - v.re), sq_nonneg (u.re + v.re),
    sq_nonneg (u.im - v.im), sq_nonneg (u.im + v.im)]

lemma l1_le_norm (u : GaussianInt) : (|u.re| + |u.im|) ≤ Zsqrtd.norm u := by
  rw [norm_eq]
  have h1 : |u.re| ≤ u.re ^ 2 :=
    abs_le.2 ⟨by nlinarith [Int.le_self_sq (-u.re)], Int.le_self_sq u.re⟩
  have h2 : |u.im| ≤ u.im ^ 2 :=
    abs_le.2 ⟨by nlinarith [Int.le_self_sq (-u.im)], Int.le_self_sq u.im⟩
  linarith

/-- The relation for a collinear pattern. -/
lemma collinear_rel {u b : GaussianInt} (h : (u.re * b.im - u.im * b.re) = 0) :
    ((Zsqrtd.norm b : ℤ) : GaussianInt) * (u * u) =
      (((u.re * b.re + u.im * b.im) : ℤ) : GaussianInt) * (u * b) + ((0 : ℤ) : GaussianInt) * (u * b) := by
  have key : ((Zsqrtd.norm b : ℤ) : GaussianInt) * u = (((u.re * b.re + u.im * b.im) : ℤ) : GaussianInt) * b := by
    apply Zsqrtd.ext
    · rw [show (((Zsqrtd.norm b : ℤ) : GaussianInt) * u).re = Zsqrtd.norm b * u.re by simp,
        show ((((u.re * b.re + u.im * b.im) : ℤ) : GaussianInt) * b).re = (u.re * b.re + u.im * b.im) * b.re by simp, norm_eq]
      linear_combination b.im * h
    · rw [show (((Zsqrtd.norm b : ℤ) : GaussianInt) * u).im = Zsqrtd.norm b * u.im by simp,
        show ((((u.re * b.re + u.im * b.im) : ℤ) : GaussianInt) * b).im = (u.re * b.re + u.im * b.im) * b.im by simp, norm_eq]
      linear_combination (-b.re) * h
  rw [Int.cast_zero, zero_mul, add_zero]
  linear_combination u * key

lemma norm_mul_le {u v : GaussianInt} {R : ℕ} (hu : Zsqrtd.norm u ≤ R) (hv : Zsqrtd.norm v ≤ R) :
    Zsqrtd.norm (u * v) ≤ (R : ℤ) ^ 2 := by
  rw [Zsqrtd.norm_mul, pow_two]
  exact mul_le_mul hu hv (norm_nonneg' v) (by positivity)

/-- **Few primes per pattern.** If `n` exceeds a fixed power of `κ`, the dilation factors
carrying a copy of a good pattern number less than `n² / κ`. -/
theorem pattern_few {c₁ : ℕ} (hc : 1 ≤ c₁) (hB : (∀ (μ_ ν_ : GaussianInt), μ_ ≠ 0 → ν_ ≠ 0 → ∀ (n_ : ℕ) (κ_ : ℚ≥0), 2 ≤ κ_ →
    ∀ (P_ Q_ : Finset GaussianInt), #P_ ≤ n_ → #Q_ ≤ n_ → ∀ G_ : Finset (GaussianInt × GaussianInt), G_ ⊆ P_ ×ˢ Q_ →
      (n_ : ℚ≥0) ^ 2 ≤ κ_ * #G_ →
      ∀ S_ : Finset GaussianInt, (#S_ : ℚ≥0) ≤ κ_ * n_ → (∀ p_ ∈ G_, μ_ * p_.1 + ν_ * p_.2 ∈ S_) →
      ∃ P'_ ⊆ P_, ∃ Q'_ ⊆ Q_,
        (n_ : ℚ≥0) ^ 2 ≤ κ_ ^ c₁ * #(G_.filter (fun p_ => p_.1 ∈ P'_ ∧ p_.2 ∈ Q'_)) ∧
        (#(Finset.image (AddMonoidHom.mulLeft μ_) P'_ + Finset.image (AddMonoidHom.mulLeft ν_) Q'_) : ℚ≥0) ≤ κ_ ^ c₁ * n_)) {δ : ℤ}
    (hδ : 0 < δ) {a b c : GaussianInt} (hgood : (a ≠ 0 ∧ a - b ≠ 0 ∧ b ≠ 0 ∧ a - c ≠ 0 ∧ c ≠ 0 ∧ ((b = c ∧ (a - b).re * b.im - (a - b).im * b.re = 0) ∨ ((a - c) * b).re * ((a - b) * c).im - ((a - c) * b).im * ((a - b) * c).re ≠ 0))) {R : ℕ} (hR : 1 ≤ R)
    (ha : Zsqrtd.norm a ≤ R) (hb : Zsqrtd.norm b ≤ R) (hc' : Zsqrtd.norm c ≤ R)
    (hab : Zsqrtd.norm (a - b) ≤ R) (hac : Zsqrtd.norm (a - c) ≤ R)
    {n : ℕ} (hn : 1 ≤ n) {κ : ℚ≥0} (hκ : 2 ≤ κ)
    (hκe : (((2 * (3 * R) + 1) ^ 2 : ℕ) : ℚ≥0) ≤ κ)
    {W : Finset GaussianInt} (hW : #(W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt)))) ≤ n) {T : Finset GaussianInt}
    (hsep : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' →
      2 * δ ≤ |(a * (t - t')).re| ∨ 2 * δ ≤ |(a * (t - t')).im|)
    (hcopy : ∀ t ∈ T, ∃ p, p ∈ W ∧ p + a * t ∈ W ∧ p + b * t ∈ W ∧ p + c * t ∈ W)
    (hbig : κ ^ (c₁ ^ 2 * (24 * R ^ 2 + 15)) < (n : ℚ≥0)) :
    κ * #T < (n : ℚ≥0) ^ 2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := hgood
  have hκ1 : (1 : ℚ≥0) ≤ κ := le_trans (by norm_num) hκ
  have la := l1_le_norm a
  have lb := l1_le_norm b
  have lc := l1_le_norm c
  have lab := l1_le_norm (a - b)
  have lac := l1_le_norm (a - c)
  have e1 : (|a.re| + |a.im|) + (|(a - b).re| + |(a - b).im|) + (|b.re| + |b.im|) ≤ ((3 * R : ℕ) : ℤ) := by push_cast; linarith
  have e2 : (|a.re| + |a.im|) + (|(a - c).re| + |(a - c).im|) + (|c.re| + |c.im|) ≤ ((3 * R : ℕ) : ℤ) := by push_cast; linarith
  have hRR : R ≤ R ^ 2 := by nlinarith
  rcases h5 with ⟨hbc, hcr⟩ | hD
  · subst hbc
    have hN : Zsqrtd.norm b ≠ 0 := by
      have := one_le_norm h2
      omega
    have hle := pattern_cells_rel hc hB hδ h1 h2 h1 h2 hN (collinear_rel hcr) e1 e1 hn hκ hκe hW
      hsep hcopy hcon
    have hx := abs_le.1 (abs_dot_le (a - b) b)
    have hexp : c₁ ^ 2 * (2 * (2 * ((((a - b).re * b.re + (a - b).im * b.im)).natAbs + (Zsqrtd.norm b).natAbs +
        (0 : ℤ).natAbs + 3) + 1) + 1) ≤ c₁ ^ 2 * (24 * R ^ 2 + 15) := by
      apply Nat.mul_le_mul_left
      have hb0 := norm_nonneg' b
      have : (((a - b).re * b.re + (a - b).im * b.im)).natAbs ≤ 2 * R := by omega
      have : (Zsqrtd.norm b).natAbs ≤ R := by omega
      simp only [Int.natAbs_zero]
      nlinarith
    exact absurd (hle.trans (pow_le_pow_right₀ hκ1 hexp)) (not_le.2 hbig)
  · have hle := pattern_cells_rel hc hB hδ h1 h2 h3 h4 hD
      (cramer ((a - c) * b) ((a - b) * c) ((a - b) * (a - c))) e1 e2 hn hκ hκe hW hsep hcopy hcon
    have n1 := norm_mul_le hac hb
    have n2 := norm_mul_le hab hc'
    have n3 := norm_mul_le hab hac
    have x1 := abs_le.1 (abs_cross_le ((a - b) * (a - c)) ((a - b) * c))
    have x2 := abs_le.1 (abs_cross_le ((a - c) * b) ((a - b) * c))
    have x3 := abs_le.1 (abs_cross_le ((a - c) * b) ((a - b) * (a - c)))
    have hexp : c₁ ^ 2 * (2 * (2 * (((((a - b) * (a - c)).re * ((a - b) * c).im - ((a - b) * (a - c)).im * ((a - b) * c).re)).natAbs +
        ((((a - c) * b).re * ((a - b) * c).im - ((a - c) * b).im * ((a - b) * c).re)).natAbs +
        ((((a - c) * b).re * ((a - b) * (a - c)).im - ((a - c) * b).im * ((a - b) * (a - c)).re)).natAbs + 3) + 1) + 1) ≤
        c₁ ^ 2 * (24 * R ^ 2 + 15) := by
      apply Nat.mul_le_mul_left
      have q1 : |(((a - b) * (a - c)).re * ((a - b) * c).im - ((a - b) * (a - c)).im * ((a - b) * c).re)| ≤ 2 * (R : ℤ) ^ 2 := by
        rw [abs_le]; constructor <;> linarith
      have q2 : |(((a - c) * b).re * ((a - b) * c).im - ((a - c) * b).im * ((a - b) * c).re)| ≤ 2 * (R : ℤ) ^ 2 := by
        rw [abs_le]; constructor <;> linarith
      have q3 : |(((a - c) * b).re * ((a - b) * (a - c)).im - ((a - c) * b).im * ((a - b) * (a - c)).re)| ≤ 2 * (R : ℤ) ^ 2 := by
        rw [abs_le]; constructor <;> linarith
      zify
      linarith
    exact absurd (hle.trans (pow_le_pow_right₀ hκ1 hexp)) (not_le.2 hbig)

end Part2

section Part3

open Finset
open Classical

lemma ediv_close {δ x y : ℤ} (hδ : 0 < δ) (h : |x - y| < δ) : |x / δ - y / δ| ≤ 1 := by
  have d1 := Int.mul_ediv_add_emod x δ
  have d2 := Int.mul_ediv_add_emod y δ
  have n1 := Int.emod_nonneg x hδ.ne'
  have n2 := Int.emod_nonneg y hδ.ne'
  have l1 := Int.emod_lt_of_pos x hδ
  have l2 := Int.emod_lt_of_pos y hδ
  rw [abs_lt] at h
  rw [abs_le]
  constructor
  · by_contra hc
    push Not at hc
    have : δ * (x / δ - y / δ) ≤ δ * (-2) := mul_le_mul_of_nonneg_left (by omega) hδ.le
    nlinarith
  · by_contra hc
    push Not at hc
    have : δ * 2 ≤ δ * (x / δ - y / δ) := mul_le_mul_of_nonneg_left (by omega) hδ.le
    nlinarith

/-- A stretch of `m` runs of `q` boxes, with `q K ≤ δ`, meets at most `9 m` cells of side `δ`. -/
lemma window_cells {K q m : ℕ} (hK : 0 < K) (hq : 0 < q) {δ : ℤ} (hδ : 0 < δ)
    (hqK : ((q * K : ℕ) : ℤ) ≤ δ) {b : ℕ → ℤ × ℤ} {l : ℕ} (hb : (∀ j_ : ℕ, j_ + 1 < l → |(b (j_ + 1)).1 - (b j_).1| + |(b (j_ + 1)).2 - (b j_).2| = 1)) {lo hi : ℕ}
    (hhi : hi ≤ l) (hlen : hi ≤ lo + m * q) {W : Finset GaussianInt}
    (hWin : ∀ z ∈ W, ∃ j, lo ≤ j ∧ j < hi ∧ (((K : ℕ) : ℤ) * (b j).1 ≤ z.re ∧ z.re < ((K : ℕ) : ℤ) * ((b j).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j).2 ≤ z.im ∧ z.im < ((K : ℕ) : ℤ) * ((b j).2 + 1))) :
    #(W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt)))) ≤ 9 * m := by
  have hKz : (0 : ℤ) < (K : ℤ) := by exact_mod_cast hK
  have hsub : W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt))) ⊆ (range m ×ˢ (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ))))).image
      (fun t : ℕ × GaussianInt =>
        ((⟨(⟨(K : ℤ) * (b (lo + t.1 * q)).1, (K : ℤ) * (b (lo + t.1 * q)).2⟩ : GaussianInt).re / δ, (⟨(K : ℤ) * (b (lo + t.1 * q)).1, (K : ℤ) * (b (lo + t.1 * q)).2⟩ : GaussianInt).im / δ⟩ : GaussianInt)) + t.2) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
    obtain ⟨j, h1, h2, hbox⟩ := hWin z hz
    have hu : (j - lo) / q < m := by
      rw [Nat.div_lt_iff_lt_mul hq]; omega
    have hj0 : lo + (j - lo) / q * q ≤ j := by
      have := Nat.div_mul_le_self (j - lo) q; omega
    have hj1 : j < lo + (j - lo) / q * q + q := by
      have := Nat.lt_div_mul_add (a := j - lo) hq; omega
    have hcorner : (((K : ℕ) : ℤ) * (b (lo + (j - lo) / q * q)).1 ≤ (⟨(K : ℤ) * (b (lo + (j - lo) / q * q)).1, (K : ℤ) * (b (lo + (j - lo) / q * q)).2⟩ : GaussianInt).re ∧ (⟨(K : ℤ) * (b (lo + (j - lo) / q * q)).1, (K : ℤ) * (b (lo + (j - lo) / q * q)).2⟩ : GaussianInt).re < ((K : ℕ) : ℤ) * ((b (lo + (j - lo) / q * q)).1 + 1) ∧ ((K : ℕ) : ℤ) * (b (lo + (j - lo) / q * q)).2 ≤ (⟨(K : ℤ) * (b (lo + (j - lo) / q * q)).1, (K : ℤ) * (b (lo + (j - lo) / q * q)).2⟩ : GaussianInt).im ∧ (⟨(K : ℤ) * (b (lo + (j - lo) / q * q)).1, (K : ℤ) * (b (lo + (j - lo) / q * q)).2⟩ : GaussianInt).im < ((K : ℕ) : ℤ) * ((b (lo + (j - lo) / q * q)).2 + 1)) :=
      ⟨le_refl _, by show (K : ℤ) * _ < (K : ℤ) * (_ + 1); nlinarith, le_refl _,
        by show (K : ℤ) * _ < (K : ℤ) * (_ + 1); nlinarith⟩
    obtain ⟨c1, c2⟩ := pts_close hb hj0 (by omega) hcorner hbox
    have hle : ((j - (lo + (j - lo) / q * q) + 1 : ℕ) : ℤ) ≤ (q : ℤ) := by
      exact_mod_cast (by omega : j - (lo + (j - lo) / q * q) + 1 ≤ q)
    have hqK' : (q : ℤ) * K ≤ δ := by exact_mod_cast hqK
    have hb1 := mul_le_mul_of_nonneg_right hle hKz.le
    have r1 := ediv_close hδ (lt_of_lt_of_le c1 (hb1.trans hqK'))
    have r2 := ediv_close hδ (lt_of_lt_of_le c2 (hb1.trans hqK'))
    refine mem_image.2 ⟨((j - lo) / q, ((⟨z.re / δ, z.im / δ⟩ : GaussianInt)) - ((⟨(⟨(K : ℤ) * (b (lo + (j - lo) / q * q)).1, (K : ℤ) * (b (lo + (j - lo) / q * q)).2⟩ : GaussianInt).re / δ, (⟨(K : ℤ) * (b (lo + (j - lo) / q * q)).1, (K : ℤ) * (b (lo + (j - lo) / q * q)).2⟩ : GaussianInt).im / δ⟩ : GaussianInt))),
      mem_product.2 ⟨mem_range.2 hu, mem_ebox ?_ ?_⟩, by simp⟩
    · simpa using r1
    · simpa using r2
  calc #(W.image ((fun z_ : GaussianInt => (⟨z_.re / δ, z_.im / δ⟩ : GaussianInt)))) ≤ #(range m ×ˢ (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ))))) :=
        (card_le_card hsub).trans card_image_le
    _ = m * #((Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ))))) := by rw [card_product, card_range]
    _ ≤ m * 9 := Nat.mul_le_mul_left _ (by simpa using card_ebox_le 1)
    _ = 9 * m := by ring

/-- Two multiples `p² β`, `p² β'` in a window of at most `16 r³ g` boxes: `β' - β` is small. -/
lemma win_diff {K g r M : ℕ} (hK : 0 < K) (hg : 0 < g) (hgM : 2 * g * K ≤ M)
    {b : ℕ → ℤ × ℤ} {l : ℕ} (hb : (∀ j_ : ℕ, j_ + 1 < l → |(b (j_ + 1)).1 - (b j_).1| + |(b (j_ + 1)).2 - (b j_).2| = 1)) {lo hi : ℕ} (hhi : hi ≤ l)
    (hlen : hi ≤ lo + 16 * r ^ 3 * g) {p β β' : GaussianInt} (hp : (M : ℤ) < Zsqrtd.norm p)
    (hz : ∃ j, lo ≤ j ∧ j < hi ∧ (((K : ℕ) : ℤ) * (b j).1 ≤ (p ^ 2 * β).re ∧ (p ^ 2 * β).re < ((K : ℕ) : ℤ) * ((b j).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j).2 ≤ (p ^ 2 * β).im ∧ (p ^ 2 * β).im < ((K : ℕ) : ℤ) * ((b j).2 + 1)))
    (hz' : ∃ j, lo ≤ j ∧ j < hi ∧ (((K : ℕ) : ℤ) * (b j).1 ≤ (p ^ 2 * β').re ∧ (p ^ 2 * β').re < ((K : ℕ) : ℤ) * ((b j).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j).2 ≤ (p ^ 2 * β').im ∧ (p ^ 2 * β').im < ((K : ℕ) : ℤ) * ((b j).2 + 1))) :
    Zsqrtd.norm (β' - β) ≤ ((128 * r ^ 6 : ℕ) : ℤ) := by
  have hKz : (0 : ℤ) < (K : ℤ) := by exact_mod_cast hK
  have hgz : (0 : ℤ) < (g : ℤ) := by exact_mod_cast hg
  have key : ∀ (β β' : GaussianInt) (j j' : ℕ), j ≤ j' → lo ≤ j → j' < hi →
      (((K : ℕ) : ℤ) * (b j).1 ≤ (p ^ 2 * β).re ∧ (p ^ 2 * β).re < ((K : ℕ) : ℤ) * ((b j).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j).2 ≤ (p ^ 2 * β).im ∧ (p ^ 2 * β).im < ((K : ℕ) : ℤ) * ((b j).2 + 1)) → (((K : ℕ) : ℤ) * (b j').1 ≤ (p ^ 2 * β').re ∧ (p ^ 2 * β').re < ((K : ℕ) : ℤ) * ((b j').1 + 1) ∧ ((K : ℕ) : ℤ) * (b j').2 ≤ (p ^ 2 * β').im ∧ (p ^ 2 * β').im < ((K : ℕ) : ℤ) * ((b j').2 + 1)) →
      Zsqrtd.norm (β' - β) ≤ ((128 * r ^ 6 : ℕ) : ℤ) := by
    intro β β' j j' hjj h1 h2 hbx hbx'
    have hc := norm_close hb hjj (by omega) hbx hbx'
    have e : p ^ 2 * β' - p ^ 2 * β = p * p * (β' - β) := by ring
    rw [e, Zsqrtd.norm_mul, Zsqrtd.norm_mul] at hc
    have hle : ((j' - j + 1 : ℕ) : ℤ) ≤ ((16 * r ^ 3 * g : ℕ) : ℤ) := by
      exact_mod_cast (by omega : j' - j + 1 ≤ 16 * r ^ 3 * g)
    have hn0 := norm_nonneg' (β' - β)
    have hM : ((2 * g * K : ℕ) : ℤ) ≤ (M : ℤ) := by exact_mod_cast hgM
    push_cast at hle hM ⊢
    have h4 : (2 * (g : ℤ) * K) ^ 2 ≤ Zsqrtd.norm p * Zsqrtd.norm p := by
      nlinarith [mul_nonneg hgz.le hKz.le]
    have h5 : (((j' - j + 1 : ℕ) : ℤ) * K) ^ 2 ≤ (16 * (r : ℤ) ^ 3 * g * K) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      exact mul_le_mul_of_nonneg_right hle hKz.le
    have h6 := mul_le_mul_of_nonneg_right h4 hn0
    by_contra hcon
    push Not at hcon
    have h7 := mul_le_mul_of_nonneg_left hcon.le (sq_nonneg (2 * (g : ℤ) * K))
    have hX : (0 : ℤ) < (2 * (g : ℤ) * K) ^ 2 := by positivity
    nlinarith
  obtain ⟨j, h1, h2, hbx⟩ := hz
  obtain ⟨j', h1', h2', hbx'⟩ := hz'
  rcases le_total j j' with h | h
  · exact key β β' j j' h h1 h2' hbx hbx'
  · have := key β' β j' j h h1' h2 hbx' hbx
    have e : β' - β = -(β - β') := by ring
    rw [e, Zsqrtd.norm_neg]
    exact this

/-- Squares of two primes of norm above `M` are far apart. -/
lemma sep_sq {M δ : ℕ} (hδM : 2 * δ ^ 2 ≤ M) {a p p' : GaussianInt} (ha : a ≠ 0)
    (hp : (M : ℤ) < Zsqrtd.norm p) (hp' : (M : ℤ) < Zsqrtd.norm p') (hne : p ^ 2 ≠ p' ^ 2) :
    2 * (δ : ℤ) ≤ |(a * (p ^ 2 - p' ^ 2)).re| ∨ 2 * (δ : ℤ) ≤ |(a * (p ^ 2 - p' ^ 2)).im| := by
  by_contra hcon
  push Not at hcon
  obtain ⟨c1, c2⟩ := hcon
  have hδ0 : (0 : ℤ) ≤ 2 * (δ : ℤ) := by positivity
  have s1 := sq_lt_sq' (abs_lt.1 c1).1 (abs_lt.1 c1).2
  have s2 := sq_lt_sq' (abs_lt.1 c2).1 (abs_lt.1 c2).2
  have hN : Zsqrtd.norm (a * (p ^ 2 - p' ^ 2)) < 8 * (δ : ℤ) ^ 2 := by
    rw [norm_eq]; nlinarith
  have e : a * (p ^ 2 - p' ^ 2) = a * ((p - p') * (p + p')) := by ring
  rw [e, Zsqrtd.norm_mul, Zsqrtd.norm_mul] at hN
  have h1 : p - p' ≠ 0 := by
    intro h; apply hne; rw [sub_eq_zero.1 h]
  have h2 : p + p' ≠ 0 := by
    intro h; apply hne
    have : p = -p' := by linear_combination h
    rw [this]; ring
  have x1 := one_le_norm h1
  have x2 := one_le_norm h2
  have xa := one_le_norm ha
  have par : Zsqrtd.norm (p - p') + Zsqrtd.norm (p + p') = 2 * Zsqrtd.norm p + 2 * Zsqrtd.norm p' := by
    simp only [norm_eq, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_add, Zsqrtd.im_add]; ring
  have hM : (2 * (δ : ℤ) ^ 2) ≤ (M : ℤ) := by exact_mod_cast hδM
  have hprod : 4 * (M : ℤ) ≤ Zsqrtd.norm (p - p') * Zsqrtd.norm (p + p') := by nlinarith
  have hpos : 0 ≤ Zsqrtd.norm (p - p') * Zsqrtd.norm (p + p') := by positivity
  nlinarith

set_option maxHeartbeats 1600000 in
/-- **Heavy primes in one window are few.** -/
theorem window_count {c₁ : ℕ} (hc : 1 ≤ c₁) (hB : (∀ (μ_ ν_ : GaussianInt), μ_ ≠ 0 → ν_ ≠ 0 → ∀ (n_ : ℕ) (κ_ : ℚ≥0), 2 ≤ κ_ →
    ∀ (P_ Q_ : Finset GaussianInt), #P_ ≤ n_ → #Q_ ≤ n_ → ∀ G_ : Finset (GaussianInt × GaussianInt), G_ ⊆ P_ ×ˢ Q_ →
      (n_ : ℚ≥0) ^ 2 ≤ κ_ * #G_ →
      ∀ S_ : Finset GaussianInt, (#S_ : ℚ≥0) ≤ κ_ * n_ → (∀ p_ ∈ G_, μ_ * p_.1 + ν_ * p_.2 ∈ S_) →
      ∃ P'_ ⊆ P_, ∃ Q'_ ⊆ Q_,
        (n_ : ℚ≥0) ^ 2 ≤ κ_ ^ c₁ * #(G_.filter (fun p_ => p_.1 ∈ P'_ ∧ p_.2 ∈ Q'_)) ∧
        (#(Finset.image (AddMonoidHom.mulLeft μ_) P'_ + Finset.image (AddMonoidHom.mulLeft ν_) Q'_) : ℚ≥0) ≤ κ_ ^ c₁ * n_))
    {K g r q m M δ : ℕ} (hK : 0 < K) (hg : 0 < g) (hr : 0 < r) (hq : 0 < q) (hδ : 0 < δ)
    (hm : 0 < m) (hqK : q * K ≤ δ) (hδM : 2 * δ ^ 2 ≤ M) (hgM : 2 * g * K ≤ M)
    {b : ℕ → ℤ × ℤ} {l : ℕ} (hb : (∀ j_ : ℕ, j_ + 1 < l → |(b (j_ + 1)).1 - (b j_).1| + |(b (j_ + 1)).2 - (b j_).2| = 1)) (hinj : Set.InjOn b (Set.Iio l))
    {hit : GaussianInt → ℕ → Prop}
    (hhit : ∀ p j, hit p j ↔ ∃ z, (((K : ℕ) : ℤ) * (b j).1 ≤ z.re ∧ z.re < ((K : ℕ) : ℤ) * ((b j).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j).2 ≤ z.im ∧ z.im < ((K : ℕ) : ℤ) * ((b j).2 + 1)) ∧ p ^ 2 ∣ z) {lo hi : ℕ}
    (hhi : hi ≤ l) (hlen : hi ≤ lo + 16 * r ^ 3 * g) (hlen' : hi ≤ lo + m * q)
    {Ps : Finset GaussianInt} (hPs : ∀ p ∈ Ps, (M : ℤ) < Zsqrtd.norm p)
    {κ : ℕ} (hκ : 2 ≤ κ) (hκe : (2 * (3 * (128 * r ^ 6)) + 1) ^ 2 ≤ κ)
    (hbig : (κ : ℚ≥0) ^ (c₁ ^ 2 * (24 * (128 * r ^ 6) ^ 2 + 15)) < ((9 * m : ℕ) : ℚ≥0)) :
    κ * #(Ps.filter (fun p => 32 * r ^ 2 ≤ #((Ico lo hi).filter (hit p)))) ≤
      (2 * (128 * r ^ 6) + 1) ^ 6 * (2 * (9 * m) ^ 2) := by
  have hr6 : 0 < r ^ 6 := pow_pos hr 6
  have hR1 : 1 ≤ 128 * r ^ 6 := by omega
  have hδz : (0 : ℤ) < (δ : ℤ) := by exact_mod_cast hδ
  have hex : ∀ p, p ∈ Ps.filter (fun p => 32 * r ^ 2 ≤ #((Ico lo hi).filter (hit p))) →
      ∃ P a₁ a₂ a₃ : GaussianInt, (a₁ ≠ 0 ∧ a₁ - a₂ ≠ 0 ∧ a₂ ≠ 0 ∧ a₁ - a₃ ≠ 0 ∧ a₃ ≠ 0 ∧ ((a₂ = a₃ ∧ (a₁ - a₂).re * a₂.im - (a₁ - a₂).im * a₂.re = 0) ∨ ((a₁ - a₃) * a₂).re * ((a₁ - a₂) * a₃).im - ((a₁ - a₃) * a₂).im * ((a₁ - a₂) * a₃).re ≠ 0)) ∧
        (∃ j, lo ≤ j ∧ j < hi ∧ (((K : ℕ) : ℤ) * (b j).1 ≤ (p ^ 2 * P).re ∧ (p ^ 2 * P).re < ((K : ℕ) : ℤ) * ((b j).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j).2 ≤ (p ^ 2 * P).im ∧ (p ^ 2 * P).im < ((K : ℕ) : ℤ) * ((b j).2 + 1))) ∧
        (∃ j, lo ≤ j ∧ j < hi ∧ (((K : ℕ) : ℤ) * (b j).1 ≤ (p ^ 2 * (P + a₁)).re ∧ (p ^ 2 * (P + a₁)).re < ((K : ℕ) : ℤ) * ((b j).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j).2 ≤ (p ^ 2 * (P + a₁)).im ∧ (p ^ 2 * (P + a₁)).im < ((K : ℕ) : ℤ) * ((b j).2 + 1))) ∧
        (∃ j, lo ≤ j ∧ j < hi ∧ (((K : ℕ) : ℤ) * (b j).1 ≤ (p ^ 2 * (P + a₂)).re ∧ (p ^ 2 * (P + a₂)).re < ((K : ℕ) : ℤ) * ((b j).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j).2 ≤ (p ^ 2 * (P + a₂)).im ∧ (p ^ 2 * (P + a₂)).im < ((K : ℕ) : ℤ) * ((b j).2 + 1))) ∧
        (∃ j, lo ≤ j ∧ j < hi ∧ (((K : ℕ) : ℤ) * (b j).1 ≤ (p ^ 2 * (P + a₃)).re ∧ (p ^ 2 * (P + a₃)).re < ((K : ℕ) : ℤ) * ((b j).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j).2 ≤ (p ^ 2 * (P + a₃)).im ∧ (p ^ 2 * (P + a₃)).im < ((K : ℕ) : ℤ) * ((b j).2 + 1))) := by
    intro p hp
    rw [mem_filter] at hp
    have h1 := hPs p hp.1
    have h2 : ((2 * g * K : ℕ) : ℤ) ≤ (M : ℤ) := by exact_mod_cast hgM
    exact heavy_pattern hK hg hr hb hinj (hhit p) (by linarith) hhi hlen hp.2
  choose! Pf A1 A2 A3 hdata using hex
  set Hv := Ps.filter (fun p => 32 * r ^ 2 ≤ #((Ico lo hi).filter (hit p))) with hHv
  have hnorm : ∀ p ∈ Hv, Zsqrtd.norm (A1 p) ≤ ((128 * r ^ 6 : ℕ) : ℤ) ∧
      Zsqrtd.norm (A2 p) ≤ ((128 * r ^ 6 : ℕ) : ℤ) ∧
      Zsqrtd.norm (A3 p) ≤ ((128 * r ^ 6 : ℕ) : ℤ) ∧
      Zsqrtd.norm (A1 p - A2 p) ≤ ((128 * r ^ 6 : ℕ) : ℤ) ∧
      Zsqrtd.norm (A1 p - A3 p) ≤ ((128 * r ^ 6 : ℕ) : ℤ) := by
    intro p hp
    obtain ⟨_, s0, s1, s2, s3⟩ := hdata p hp
    have hpM := hPs p (mem_of_mem_filter p hp)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := win_diff (r := r) hK hg hgM hb hhi hlen hpM s0 s1
      rwa [add_sub_cancel_left] at this
    · have := win_diff (r := r) hK hg hgM hb hhi hlen hpM s0 s2
      rwa [add_sub_cancel_left] at this
    · have := win_diff (r := r) hK hg hgM hb hhi hlen hpM s0 s3
      rwa [add_sub_cancel_left] at this
    · have := win_diff (r := r) hK hg hgM hb hhi hlen hpM s2 s1
      rwa [add_sub_add_left_eq_sub] at this
    · have := win_diff (r := r) hK hg hgM hb hhi hlen hpM s3 s1
      rwa [add_sub_add_left_eq_sub] at this
  have me : ∀ u : GaussianInt, Zsqrtd.norm u ≤ ((128 * r ^ 6 : ℕ) : ℤ) →
      u ∈ (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)))) := by
    intro u hu
    have h := l1_le_norm u
    have a1 := abs_nonneg u.re
    have a2 := abs_nonneg u.im
    exact mem_ebox (by linarith) (by linarith)
  have hpat : ∀ p ∈ Hv, (A1 p, A2 p, A3 p) ∈ (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)))) ×ˢ
      ((Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)))) ×ˢ (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ))))) := by
    intro p hp
    obtain ⟨n1, n2, n3, _, _⟩ := hnorm p hp
    exact mem_product.2 ⟨me _ n1, mem_product.2 ⟨me _ n2, me _ n3⟩⟩
  have hfib : ∀ A ∈ (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)))) ×ˢ
      ((Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)))) ×ˢ (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ))))),
      κ * #(Hv.filter (fun p => (A1 p, A2 p, A3 p) = A)) ≤ 2 * (9 * m) ^ 2 := by
    rintro ⟨a, b', c⟩ _
    rcases (Hv.filter (fun p => (A1 p, A2 p, A3 p) = (a, b', c))).eq_empty_or_nonempty with
      he | ⟨p₀, hp₀⟩
    · rw [he]; simp
    have memF : ∀ p ∈ Hv.filter (fun p => (A1 p, A2 p, A3 p) = (a, b', c)),
        p ∈ Hv ∧ A1 p = a ∧ A2 p = b' ∧ A3 p = c := by
      intro p hp
      rw [mem_filter] at hp
      have h := hp.2
      simp only [Prod.mk.injEq] at h
      exact ⟨hp.1, h.1, h.2.1, h.2.2⟩
    obtain ⟨hv0, ea, eb, ec⟩ := memF p₀ hp₀
    have hgood : (a ≠ 0 ∧ a - b' ≠ 0 ∧ b' ≠ 0 ∧ a - c ≠ 0 ∧ c ≠ 0 ∧ ((b' = c ∧ (a - b').re * b'.im - (a - b').im * b'.re = 0) ∨ ((a - c) * b').re * ((a - b') * c).im - ((a - c) * b').im * ((a - b') * c).re ≠ 0)) := by
      have h := (hdata p₀ hv0).1
      rwa [ea, eb, ec] at h
    obtain ⟨n1, n2, n3, n4, n5⟩ := hnorm p₀ hv0
    rw [ea] at n1 n4 n5
    rw [eb] at n2 n4
    rw [ec] at n3 n5
    have hWin : ∀ z ∈ (Hv.filter (fun p => (A1 p, A2 p, A3 p) = (a, b', c))).biUnion
        (fun p => ({p ^ 2 * Pf p, p ^ 2 * (Pf p + a), p ^ 2 * (Pf p + b'),
          p ^ 2 * (Pf p + c)} : Finset GaussianInt)),
        ∃ j, lo ≤ j ∧ j < hi ∧ (((K : ℕ) : ℤ) * (b j).1 ≤ z.re ∧ z.re < ((K : ℕ) : ℤ) * ((b j).1 + 1) ∧ ((K : ℕ) : ℤ) * (b j).2 ≤ z.im ∧ z.im < ((K : ℕ) : ℤ) * ((b j).2 + 1)) := by
      intro z hz
      rw [mem_biUnion] at hz
      obtain ⟨p, hp, hz⟩ := hz
      obtain ⟨hv, e1, e2, e3⟩ := memF p hp
      obtain ⟨_, s0, s1, s2, s3⟩ := hdata p hv
      rw [e1] at s1
      rw [e2] at s2
      rw [e3] at s3
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact s0
      · exact s1
      · exact s2
      · exact s3
    have hcells := window_cells hK hq hδz (by exact_mod_cast hqK) hb hhi hlen' hWin
    have hsep : ∀ t ∈ (Hv.filter (fun p => (A1 p, A2 p, A3 p) = (a, b', c))).image
        (fun p => p ^ 2),
        ∀ t' ∈ (Hv.filter (fun p => (A1 p, A2 p, A3 p) = (a, b', c))).image (fun p => p ^ 2),
        t ≠ t' → 2 * (δ : ℤ) ≤ |(a * (t - t')).re| ∨ 2 * (δ : ℤ) ≤ |(a * (t - t')).im| := by
      intro t ht t' ht' hne
      obtain ⟨p, hp, rfl⟩ := mem_image.1 ht
      obtain ⟨p', hp', rfl⟩ := mem_image.1 ht'
      exact sep_sq hδM hgood.1 (hPs p (mem_of_mem_filter p (memF p hp).1))
        (hPs p' (mem_of_mem_filter p' (memF p' hp').1)) hne
    have hcopy : ∀ t ∈ (Hv.filter (fun p => (A1 p, A2 p, A3 p) = (a, b', c))).image
        (fun p => p ^ 2), ∃ pt,
        pt ∈ (Hv.filter (fun p => (A1 p, A2 p, A3 p) = (a, b', c))).biUnion
          (fun p => ({p ^ 2 * Pf p, p ^ 2 * (Pf p + a), p ^ 2 * (Pf p + b'),
            p ^ 2 * (Pf p + c)} : Finset GaussianInt)) ∧
        pt + a * t ∈ (Hv.filter (fun p => (A1 p, A2 p, A3 p) = (a, b', c))).biUnion
          (fun p => ({p ^ 2 * Pf p, p ^ 2 * (Pf p + a), p ^ 2 * (Pf p + b'),
            p ^ 2 * (Pf p + c)} : Finset GaussianInt)) ∧
        pt + b' * t ∈ (Hv.filter (fun p => (A1 p, A2 p, A3 p) = (a, b', c))).biUnion
          (fun p => ({p ^ 2 * Pf p, p ^ 2 * (Pf p + a), p ^ 2 * (Pf p + b'),
            p ^ 2 * (Pf p + c)} : Finset GaussianInt)) ∧
        pt + c * t ∈ (Hv.filter (fun p => (A1 p, A2 p, A3 p) = (a, b', c))).biUnion
          (fun p => ({p ^ 2 * Pf p, p ^ 2 * (Pf p + a), p ^ 2 * (Pf p + b'),
            p ^ 2 * (Pf p + c)} : Finset GaussianInt)) := by
      intro t ht
      obtain ⟨p, hp, rfl⟩ := mem_image.1 ht
      have e1 : p ^ 2 * Pf p + a * p ^ 2 = p ^ 2 * (Pf p + a) := by ring
      have e2 : p ^ 2 * Pf p + b' * p ^ 2 = p ^ 2 * (Pf p + b') := by ring
      have e3 : p ^ 2 * Pf p + c * p ^ 2 = p ^ 2 * (Pf p + c) := by ring
      refine ⟨p ^ 2 * Pf p, mem_biUnion.2 ⟨p, hp, by simp⟩, ?_, ?_, ?_⟩
      · rw [e1]; exact mem_biUnion.2 ⟨p, hp, by simp⟩
      · rw [e2]; exact mem_biUnion.2 ⟨p, hp, by simp⟩
      · rw [e3]; exact mem_biUnion.2 ⟨p, hp, by simp⟩
    have hfew := pattern_few hc hB hδz hgood hR1 n1 n2 n3 n4 n5 (n := 9 * m) (by omega)
      (κ := (κ : ℚ≥0)) (by exact_mod_cast hκ) (by exact_mod_cast hκe) hcells hsep hcopy hbig
    have hfewN : κ * #((Hv.filter (fun p => (A1 p, A2 p, A3 p) = (a, b', c))).image
        (fun p => p ^ 2)) < (9 * m) ^ 2 := by exact_mod_cast hfew
    have hcard : #(Hv.filter (fun p => (A1 p, A2 p, A3 p) = (a, b', c))) ≤
        2 * #((Hv.filter (fun p => (A1 p, A2 p, A3 p) = (a, b', c))).image (fun p => p ^ 2)) := by
      apply card_le_mul_card_image
      intro t ht
      obtain ⟨p, hp, rfl⟩ := mem_image.1 ht
      have hsub : (Hv.filter (fun p => (A1 p, A2 p, A3 p) = (a, b', c))).filter
          (fun x => x ^ 2 = p ^ 2) ⊆ {p, -p} := by
        intro x hx
        rw [mem_filter] at hx
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hx.2 with h | h
        · simp [h]
        · simp [h]
      exact (card_le_card hsub).trans card_le_two
    nlinarith
  have hsum := card_eq_sum_card_fiberwise hpat
  have hcardA : #((Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)))) ×ˢ
      ((Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)))) ×ˢ (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)))))) ≤
      (2 * (128 * r ^ 6) + 1) ^ 6 := by
    rw [card_product, card_product]
    have h := card_ebox_le (128 * r ^ 6)
    calc #((Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ))))) * (#((Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ))))) *
          #((Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ))))))
        ≤ (2 * (128 * r ^ 6) + 1) ^ 2 * ((2 * (128 * r ^ 6) + 1) ^ 2 *
          (2 * (128 * r ^ 6) + 1) ^ 2) := Nat.mul_le_mul h (Nat.mul_le_mul h h)
      _ = (2 * (128 * r ^ 6) + 1) ^ 6 := by ring
  calc κ * #Hv = ∑ A ∈ (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)))) ×ˢ
        ((Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)))) ×ˢ (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ))))),
        κ * #(Hv.filter (fun p => (A1 p, A2 p, A3 p) = A)) := by rw [hsum, mul_sum]
    _ ≤ ∑ _A ∈ (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)))) ×ˢ
        ((Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)))) ×ˢ (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ))))), 2 * (9 * m) ^ 2 :=
      sum_le_sum hfib
    _ = #((Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)))) ×ˢ
        ((Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)))) ×ˢ (Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((128 * r ^ 6 : ℕ) : ℤ)) ((128 * r ^ 6 : ℕ) : ℤ)))))) * (2 * (9 * m) ^ 2) := by
      rw [sum_const, smul_eq_mul]
    _ ≤ (2 * (128 * r ^ 6) + 1) ^ 6 * (2 * (9 * m) ^ 2) := Nat.mul_le_mul_right _ hcardA

lemma sum_split {α : Type*} (Ps : Finset α) (h : α → ℕ) (A Bd : ℕ)
    (hB : ∀ p ∈ Ps, h p ≤ Bd) :
    ∑ p ∈ Ps, h p ≤ A * #Ps + Bd * #(Ps.filter (fun p => A ≤ h p)) := by
  calc ∑ p ∈ Ps, h p ≤ ∑ p ∈ Ps, (A + if A ≤ h p then Bd else 0) := by
        apply sum_le_sum
        intro p hp
        have := hB p hp
        split_ifs <;> omega
    _ = A * #Ps + Bd * #(Ps.filter (fun p => A ≤ h p)) := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, sum_ite, sum_const, sum_const_zero,
          smul_eq_mul, add_zero]
        ring

/-- One dyadic block of the series. -/
lemma block_sum (X I : ℕ) :
    ∑ j ∈ Ico (2 ^ I) (2 ^ (I + 1)), X / (2 ^ (Nat.log 2 j / 16) * j) ≤ X / 2 ^ (I / 16) := by
  have hterm : ∀ j ∈ Ico (2 ^ I) (2 ^ (I + 1)),
      X / (2 ^ (Nat.log 2 j / 16) * j) ≤ X / 2 ^ (I / 16) / 2 ^ I := by
    intro j hj
    rw [mem_Ico] at hj
    have hlog : Nat.log 2 j = I :=
      Nat.log_eq_of_pow_le_of_lt_pow hj.1 hj.2
    rw [hlog, Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_left (Nat.mul_le_mul_left _ hj.1) (by positivity)
  calc ∑ j ∈ Ico (2 ^ I) (2 ^ (I + 1)), X / (2 ^ (Nat.log 2 j / 16) * j)
      ≤ ∑ _j ∈ Ico (2 ^ I) (2 ^ (I + 1)), X / 2 ^ (I / 16) / 2 ^ I := sum_le_sum hterm
    _ = 2 ^ I * (X / 2 ^ (I / 16) / 2 ^ I) := by
        rw [sum_const, smul_eq_mul, Nat.card_Ico]
        congr 1
        rw [pow_succ]; omega
    _ ≤ X / 2 ^ (I / 16) := Nat.mul_div_le _ _

lemma sixteen_sum (X A : ℕ) :
    ∑ i ∈ range (16 * A), X / 2 ^ (i / 16) = 16 * ∑ a ∈ range A, X / 2 ^ a := by
  induction A with
  | zero => simp
  | succ A ih =>
    have h1 : 16 * A ≤ 16 * (A + 1) := by omega
    have hblk : ∀ i ∈ Ico (16 * A) (16 * (A + 1)), X / 2 ^ (i / 16) = X / 2 ^ A := by
      intro i hi
      rw [mem_Ico] at hi
      have : i / 16 = A := by omega
      rw [this]
    have hcard : 16 * (A + 1) - 16 * A = 16 := by omega
    rw [← sum_range_add_sum_Ico _ h1, ih, sum_range_succ, sum_congr rfl hblk, sum_const,
      smul_eq_mul, Nat.card_Ico, hcard]
    ring

/-- The series `∑ X / (2^(log j / 16) j)` is at most `32 X`. -/
lemma series_bound (X L : ℕ) :
    ∑ j ∈ range L, X / (2 ^ (Nat.log 2 j / 16) * j) ≤ 32 * X := by
  have hpow : ∀ I : ℕ, ∑ j ∈ range (2 ^ I), X / (2 ^ (Nat.log 2 j / 16) * j) ≤
      ∑ i ∈ range I, X / 2 ^ (i / 16) := by
    intro I
    induction I with
    | zero => simp
    | succ I ih =>
      have h1 : 2 ^ I ≤ 2 ^ (I + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [← sum_range_add_sum_Ico _ h1, sum_range_succ]
      exact add_le_add ih (block_sum X I)
  have hsub : range L ⊆ range (2 ^ L) := by
    intro x hx
    rw [mem_range] at hx ⊢
    exact lt_trans hx Nat.lt_two_pow_self
  calc ∑ j ∈ range L, X / (2 ^ (Nat.log 2 j / 16) * j)
      ≤ ∑ j ∈ range (2 ^ L), X / (2 ^ (Nat.log 2 j / 16) * j) :=
        sum_le_sum_of_subset hsub
    _ ≤ ∑ i ∈ range L, X / 2 ^ (i / 16) := hpow L
    _ ≤ ∑ i ∈ range (16 * L), X / 2 ^ (i / 16) :=
        sum_le_sum_of_subset (by intro x hx; rw [mem_range] at hx ⊢; omega)
    _ = 16 * ∑ a ∈ range L, X / 2 ^ a := sixteen_sum X L
    _ ≤ 16 * (X * 2 / (2 - 1)) := Nat.mul_le_mul_left _ (Nat.geom_sum_le (by norm_num) X L)
    _ = 32 * X := by norm_num; ring

lemma two_mul_pow (x y : ℕ) : 2 ^ x * 2 ^ y = 2 ^ (x + y) := (pow_add 2 x y).symm

/-- The technical inequality `κ ^ E < 9 m` at a good scale. -/
lemma big_scale {c₁ i j : ℕ} (hi₀ : 8 * (32 + 2 * c₁) ≤ i) (hi1 : 2 ^ i ≤ j) :
    (2 ^ (73 + 43 * (i / 16) + i)) ^ (c₁ ^ 2 * (24 * (128 * (2 ^ (i / 16)) ^ 6) ^ 2 + 15)) <
      9 * 2 ^ (j + 3 + 3 * (i / 16) - (j - 1) / 2) := by
  have hE : c₁ ^ 2 * (24 * (128 * (2 ^ (i / 16)) ^ 6) ^ 2 + 15) ≤
      2 ^ (2 * c₁ + (19 + 12 * (i / 16))) := by
    have h1 : c₁ ^ 2 ≤ 2 ^ (2 * c₁) := by
      rw [pow_mul']
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
    have h2 : 24 * (128 * (2 ^ (i / 16)) ^ 6) ^ 2 + 15 ≤ 2 ^ (19 + 12 * (i / 16)) := by
      have e : (128 * (2 ^ (i / 16)) ^ 6) ^ 2 = 2 ^ (14 + 12 * (i / 16)) := by
        rw [show (128 : ℕ) = 2 ^ 7 by norm_num, ← pow_mul, two_mul_pow, ← pow_mul]
        congr 1; omega
      have e2 : 2 ^ (19 + 12 * (i / 16)) = 32 * 2 ^ (14 + 12 * (i / 16)) := by
        rw [show (32 : ℕ) = 2 ^ 5 by norm_num, two_mul_pow]; congr 1; omega
      have hpos : 2 ^ 1 ≤ 2 ^ (14 + 12 * (i / 16)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [e, e2]; omega
    calc c₁ ^ 2 * (24 * (128 * (2 ^ (i / 16)) ^ 6) ^ 2 + 15)
        ≤ 2 ^ (2 * c₁) * 2 ^ (19 + 12 * (i / 16)) := Nat.mul_le_mul h1 h2
      _ = 2 ^ (2 * c₁ + (19 + 12 * (i / 16))) := two_mul_pow _ _
  have hκ : 73 + 43 * (i / 16) + i ≤ 2 ^ (12 + i / 8) := by
    have h1 : i / 8 < 2 ^ (i / 8) := Nat.lt_two_pow_self
    have e : 2 ^ (12 + i / 8) = 4096 * 2 ^ (i / 8) := by
      rw [show (4096 : ℕ) = 2 ^ 12 by norm_num, two_mul_pow]
    rw [e]; omega
  have hprod : (73 + 43 * (i / 16) + i) * (c₁ ^ 2 * (24 * (128 * (2 ^ (i / 16)) ^ 6) ^ 2 + 15)) ≤
      2 ^ (i - 1) := by
    calc (73 + 43 * (i / 16) + i) * (c₁ ^ 2 * (24 * (128 * (2 ^ (i / 16)) ^ 6) ^ 2 + 15))
        ≤ 2 ^ (12 + i / 8) * 2 ^ (2 * c₁ + (19 + 12 * (i / 16))) := Nat.mul_le_mul hκ hE
      _ = 2 ^ (12 + i / 8 + (2 * c₁ + (19 + 12 * (i / 16)))) := two_mul_pow _ _
      _ ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hhalf : 2 ^ (i - 1) ≤ j + 3 + 3 * (i / 16) - (j - 1) / 2 := by
    have e : 2 ^ i = 2 * 2 ^ (i - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  calc (2 ^ (73 + 43 * (i / 16) + i)) ^ (c₁ ^ 2 * (24 * (128 * (2 ^ (i / 16)) ^ 6) ^ 2 + 15))
      = 2 ^ ((73 + 43 * (i / 16) + i) *
          (c₁ ^ 2 * (24 * (128 * (2 ^ (i / 16)) ^ 6) ^ 2 + 15))) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (j + 3 + 3 * (i / 16) - (j - 1) / 2) :=
        Nat.pow_le_pow_right (by norm_num) (hprod.trans hhalf)
    _ < 9 * 2 ^ (j + 3 + 3 * (i / 16) - (j - 1) / 2) := by
        have : 0 < 2 ^ (j + 3 + 3 * (i / 16) - (j - 1) / 2) := by positivity
        omega

set_option maxHeartbeats 1600000 in
/-- **One scale.** The primes of norm above `2^j` in `Ps` have few hits along the path. -/
theorem scale_bound {c₁ : ℕ} (hc : 1 ≤ c₁) (hB : (∀ (μ_ ν_ : GaussianInt), μ_ ≠ 0 → ν_ ≠ 0 → ∀ (n_ : ℕ) (κ_ : ℚ≥0), 2 ≤ κ_ →
    ∀ (P_ Q_ : Finset GaussianInt), #P_ ≤ n_ → #Q_ ≤ n_ → ∀ G_ : Finset (GaussianInt × GaussianInt), G_ ⊆ P_ ×ˢ Q_ →
      (n_ : ℚ≥0) ^ 2 ≤ κ_ * #G_ →
      ∀ S_ : Finset GaussianInt, (#S_ : ℚ≥0) ≤ κ_ * n_ → (∀ p_ ∈ G_, μ_ * p_.1 + ν_ * p_.2 ∈ S_) →
      ∃ P'_ ⊆ P_, ∃ Q'_ ⊆ Q_,
        (n_ : ℚ≥0) ^ 2 ≤ κ_ ^ c₁ * #(G_.filter (fun p_ => p_.1 ∈ P'_ ∧ p_.2 ∈ Q'_)) ∧
        (#(Finset.image (AddMonoidHom.mulLeft μ_) P'_ + Finset.image (AddMonoidHom.mulLeft ν_) Q'_) : ℚ≥0) ≤ κ_ ^ c₁ * n_)) {k l j C : ℕ}
    (hjk : 2 * k + 6 ≤ j) (hi₀ : 8 * (32 + 2 * c₁) ≤ Nat.log 2 j)
    {b : ℕ → ℤ × ℤ} (hb : (∀ j_ : ℕ, j_ + 1 < l → |(b (j_ + 1)).1 - (b j_).1| + |(b (j_ + 1)).2 - (b j_).2| = 1)) (hinj : Set.InjOn b (Set.Iio l))
    {hit : GaussianInt → ℕ → Prop}
    (hhit : ∀ p j, hit p j ↔ ∃ z, ((((2 ^ k) : ℕ) : ℤ) * (b j).1 ≤ z.re ∧ z.re < (((2 ^ k) : ℕ) : ℤ) * ((b j).1 + 1) ∧ (((2 ^ k) : ℕ) : ℤ) * (b j).2 ≤ z.im ∧ z.im < (((2 ^ k) : ℕ) : ℤ) * ((b j).2 + 1)) ∧ p ^ 2 ∣ z)
    (hwl : 2 ^ (3 + 3 * (Nat.log 2 j / 16) + j - k) ≤ l)
    {Ps : Finset GaussianInt} (hPs : ∀ p ∈ Ps, ((2 ^ j : ℕ) : ℤ) < Zsqrtd.norm p)
    (hcheb : j * #Ps ≤ C * 2 ^ j) :
    (∑ p ∈ Ps, #((range l).filter (hit p))) * (2 ^ (Nat.log 2 j / 16) * j) ≤
      (8 * C + 1) * l * 2 ^ k := by
  obtain ⟨i, hi⟩ : ∃ i, i = Nat.log 2 j := ⟨_, rfl⟩
  rw [← hi] at hi₀ hwl ⊢
  have hj0 : j ≠ 0 := by omega
  have hi1 : 2 ^ i ≤ j := by rw [hi]; exact Nat.pow_log_le_self 2 hj0
  have hi2 : j < 2 ^ (i + 1) := by rw [hi]; exact Nat.lt_pow_succ_log_self (by norm_num) j
  have F1 : 16 * (2 ^ (i / 16)) ^ 3 * 2 ^ (j - 1 - k) = 2 ^ (3 + 3 * (i / 16) + j - k) := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul, two_mul_pow, two_mul_pow]
    congr 1; omega
  have F2 : 2 ^ (j + 3 + 3 * (i / 16) - (j - 1) / 2) * 2 ^ ((j - 1) / 2 - k) =
      2 ^ (3 + 3 * (i / 16) + j - k) := by
    rw [two_mul_pow]; congr 1; omega
  have F3 : 2 * 2 ^ (j - 1 - k) * 2 ^ k = 2 ^ j := by
    rw [show (2 : ℕ) * 2 ^ (j - 1 - k) = 2 ^ (j - 1 - k + 1) from (pow_succ' 2 _).symm,
      two_mul_pow]
    congr 1; omega
  have F4 : 2 ^ ((j - 1) / 2 - k) * 2 ^ k = 2 ^ ((j - 1) / 2) := by
    rw [two_mul_pow]; congr 1; omega
  have F5 : 2 * (2 ^ ((j - 1) / 2)) ^ 2 ≤ 2 ^ j := by
    rw [← pow_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have F6 : (2 * (3 * (128 * (2 ^ (i / 16)) ^ 6)) + 1) ^ 2 ≤ 2 ^ (73 + 43 * (i / 16) + i) := by
    have e : 128 * (2 ^ (i / 16)) ^ 6 = 2 ^ (7 + 6 * (i / 16)) := by
      rw [show (128 : ℕ) = 2 ^ 7 by norm_num, ← pow_mul, two_mul_pow]; congr 1; omega
    have e2 : 2 ^ (10 + 6 * (i / 16)) = 8 * 2 ^ (7 + 6 * (i / 16)) := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, two_mul_pow]; congr 1; omega
    have hpos : 1 ≤ 2 ^ (7 + 6 * (i / 16)) := Nat.one_le_two_pow
    have h1 : 2 * (3 * (128 * (2 ^ (i / 16)) ^ 6)) + 1 ≤ 2 ^ (10 + 6 * (i / 16)) := by
      rw [e, e2]; omega
    calc (2 * (3 * (128 * (2 ^ (i / 16)) ^ 6)) + 1) ^ 2 ≤ (2 ^ (10 + 6 * (i / 16))) ^ 2 :=
          Nat.pow_le_pow_left h1 2
      _ = 2 ^ ((10 + 6 * (i / 16)) * 2) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (73 + 43 * (i / 16) + i) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have F7 := big_scale hi₀ hi1
  have F8 : 2 ^ k * 2 ^ (3 + 3 * (i / 16) + j - k) = 2 ^ (3 + 3 * (i / 16) + j) := by
    rw [two_mul_pow]; congr 1; omega
  have hK : 0 < 2 ^ k := by positivity
  have hg : 0 < 2 ^ (j - 1 - k) := by positivity
  have hr : 0 < 2 ^ (i / 16) := by positivity
  have hq : 0 < 2 ^ ((j - 1) / 2 - k) := by positivity
  have hδ : 0 < 2 ^ ((j - 1) / 2) := by positivity
  have hm : 0 < 2 ^ (j + 3 + 3 * (i / 16) - (j - 1) / 2) := by positivity
  have hκ2 : 2 ≤ 2 ^ (73 + 43 * (i / 16) + i) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (73 + 43 * (i / 16) + i) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpn : ∀ p ∈ Ps, ((2 * 2 ^ (j - 1 - k) * 2 ^ k : ℕ) : ℤ) ≤ Zsqrtd.norm p := by
    intro p hp
    rw [F3]
    exact (hPs p hp).le
  -- one window
  have hwin : ∀ t : ℕ,
      (∑ p ∈ Ps, #((Ico (t * 2 ^ (3 + 3 * (i / 16) + j - k))
        (min ((t + 1) * 2 ^ (3 + 3 * (i / 16) + j - k)) l)).filter (hit p))) *
        (2 ^ (i / 16) * j) * 2 ≤ (8 * C + 1) * 2 ^ (3 + 3 * (i / 16) + j) := by
    intro t
    have hhi : min ((t + 1) * 2 ^ (3 + 3 * (i / 16) + j - k)) l ≤ l := min_le_right _ _
    have hlen : min ((t + 1) * 2 ^ (3 + 3 * (i / 16) + j - k)) l ≤
        t * 2 ^ (3 + 3 * (i / 16) + j - k) + 16 * (2 ^ (i / 16)) ^ 3 * 2 ^ (j - 1 - k) := by
      rw [F1]
      exact (min_le_left _ _).trans (by rw [add_mul, one_mul])
    have hlen' : min ((t + 1) * 2 ^ (3 + 3 * (i / 16) + j - k)) l ≤
        t * 2 ^ (3 + 3 * (i / 16) + j - k) + 2 ^ (j + 3 + 3 * (i / 16) - (j - 1) / 2) *
          2 ^ ((j - 1) / 2 - k) := by
      rw [F2]
      exact (min_le_left _ _).trans (by rw [add_mul, one_mul])
    have hheavy := window_count hc hB hK hg hr hq hδ hm (le_of_eq F4) F5 (le_of_eq F3) hb hinj hhit hhi
      hlen hlen' hPs hκ2 F6 (by exact_mod_cast F7)
    have hsplit := sum_split Ps (fun p => #((Ico (t * 2 ^ (3 + 3 * (i / 16) + j - k))
      (min ((t + 1) * 2 ^ (3 + 3 * (i / 16) + j - k)) l)).filter (hit p)))
      (32 * (2 ^ (i / 16)) ^ 2) (16 * (2 ^ (i / 16)) ^ 3)
      (fun p hp => hits_le hK hg hb hinj (hhit p) (hpn p hp) hhi hlen)
    -- light part
    have hL : 32 * (2 ^ (i / 16)) ^ 2 * #Ps * (2 ^ (i / 16) * j) * 2 ≤
        8 * C * 2 ^ (3 + 3 * (i / 16) + j) := by
      have e1 : 32 * (2 ^ (i / 16)) ^ 2 * #Ps * (2 ^ (i / 16) * j) * 2 =
          64 * 2 ^ (3 * (i / 16)) * (j * #Ps) := by
        rw [show 3 * (i / 16) = (i / 16) * 3 by ring, pow_mul]; ring
      have e2 : 8 * C * 2 ^ (3 + 3 * (i / 16) + j) = 64 * 2 ^ (3 * (i / 16)) * (C * 2 ^ j) := by
        rw [show 3 + 3 * (i / 16) + j = 3 + (3 * (i / 16) + j) by ring, pow_add, pow_add]; ring
      rw [e1, e2]
      exact Nat.mul_le_mul_left _ hcheb
    -- heavy part
    have hH : 16 * (2 ^ (i / 16)) ^ 3 *
        #(Ps.filter (fun p => 32 * (2 ^ (i / 16)) ^ 2 ≤ #((Ico (t * 2 ^ (3 + 3 * (i / 16) + j - k))
          (min ((t + 1) * 2 ^ (3 + 3 * (i / 16) + j - k)) l)).filter (hit p)))) *
        (2 ^ (i / 16) * j) * 2 ≤ 2 ^ (3 + 3 * (i / 16) + j) := by
      have hb1 : (2 * (128 * (2 ^ (i / 16)) ^ 6) + 1) ^ 6 ≤ 2 ^ (54 + 36 * (i / 16)) := by
        have e : 128 * (2 ^ (i / 16)) ^ 6 = 2 ^ (7 + 6 * (i / 16)) := by
          rw [show (128 : ℕ) = 2 ^ 7 by norm_num, ← pow_mul, two_mul_pow]; congr 1; omega
        have e2 : 2 ^ (9 + 6 * (i / 16)) = 4 * 2 ^ (7 + 6 * (i / 16)) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, two_mul_pow]; congr 1; omega
        have hpos : 1 ≤ 2 ^ (7 + 6 * (i / 16)) := Nat.one_le_two_pow
        have h1 : 2 * (128 * (2 ^ (i / 16)) ^ 6) + 1 ≤ 2 ^ (9 + 6 * (i / 16)) := by
          rw [e, e2]; omega
        calc (2 * (128 * (2 ^ (i / 16)) ^ 6) + 1) ^ 6 ≤ (2 ^ (9 + 6 * (i / 16))) ^ 6 :=
              Nat.pow_le_pow_left h1 6
          _ = 2 ^ ((9 + 6 * (i / 16)) * 6) := (pow_mul _ _ _).symm
          _ = 2 ^ (54 + 36 * (i / 16)) := by congr 1; ring
      have hb2 : 2 * (9 * 2 ^ (j + 3 + 3 * (i / 16) - (j - 1) / 2)) ^ 2 ≤
          2 ^ (8 + 2 * (j + 3 + 3 * (i / 16) - (j - 1) / 2)) := by
        rw [mul_pow, ← pow_mul, pow_add,
          show (j + 3 + 3 * (i / 16) - (j - 1) / 2) * 2 = 2 * (j + 3 + 3 * (i / 16) - (j - 1) / 2)
            by ring]
        have : 0 < 2 ^ (2 * (j + 3 + 3 * (i / 16) - (j - 1) / 2)) := by positivity
        nlinarith
      have hj' : j ≤ 2 ^ (i + 1) := hi2.le
      -- everything times κ
      have key : 16 * (2 ^ (i / 16)) ^ 3 *
          #(Ps.filter (fun p => 32 * (2 ^ (i / 16)) ^ 2 ≤
            #((Ico (t * 2 ^ (3 + 3 * (i / 16) + j - k))
            (min ((t + 1) * 2 ^ (3 + 3 * (i / 16) + j - k)) l)).filter (hit p)))) *
          (2 ^ (i / 16) * j) * 2 * 2 ^ (73 + 43 * (i / 16) + i) ≤
          2 ^ (3 + 3 * (i / 16) + j) * 2 ^ (73 + 43 * (i / 16) + i) := by
        calc 16 * (2 ^ (i / 16)) ^ 3 *
            #(Ps.filter (fun p => 32 * (2 ^ (i / 16)) ^ 2 ≤
              #((Ico (t * 2 ^ (3 + 3 * (i / 16) + j - k))
              (min ((t + 1) * 2 ^ (3 + 3 * (i / 16) + j - k)) l)).filter (hit p)))) *
            (2 ^ (i / 16) * j) * 2 * 2 ^ (73 + 43 * (i / 16) + i)
            = 32 * (2 ^ (i / 16)) ^ 4 * j * (2 ^ (73 + 43 * (i / 16) + i) *
              #(Ps.filter (fun p => 32 * (2 ^ (i / 16)) ^ 2 ≤
                #((Ico (t * 2 ^ (3 + 3 * (i / 16) + j - k))
                (min ((t + 1) * 2 ^ (3 + 3 * (i / 16) + j - k)) l)).filter
                  (hit p))))) := by ring
          _ ≤ 32 * (2 ^ (i / 16)) ^ 4 * j * ((2 * (128 * (2 ^ (i / 16)) ^ 6) + 1) ^ 6 *
              (2 * (9 * 2 ^ (j + 3 + 3 * (i / 16) - (j - 1) / 2)) ^ 2)) :=
            Nat.mul_le_mul_left _ hheavy
          _ ≤ 2 ^ 5 * 2 ^ (4 * (i / 16)) * 2 ^ (i + 1) * (2 ^ (54 + 36 * (i / 16)) *
              2 ^ (8 + 2 * (j + 3 + 3 * (i / 16) - (j - 1) / 2))) := by
            rw [show (2 ^ (i / 16)) ^ 4 = 2 ^ (4 * (i / 16)) by rw [← pow_mul]; congr 1; ring]
            exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl _) hj') (Nat.mul_le_mul hb1 hb2)
          _ = 2 ^ (5 + 4 * (i / 16) + (i + 1) + (54 + 36 * (i / 16) +
              (8 + 2 * (j + 3 + 3 * (i / 16) - (j - 1) / 2)))) := by
            rw [two_mul_pow, two_mul_pow, two_mul_pow, two_mul_pow]
          _ ≤ 2 ^ (3 + 3 * (i / 16) + j + (73 + 43 * (i / 16) + i)) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 2 ^ (3 + 3 * (i / 16) + j) * 2 ^ (73 + 43 * (i / 16) + i) := (two_mul_pow _ _).symm
      exact Nat.le_of_mul_le_mul_right key (by positivity)
    calc (∑ p ∈ Ps, #((Ico (t * 2 ^ (3 + 3 * (i / 16) + j - k))
          (min ((t + 1) * 2 ^ (3 + 3 * (i / 16) + j - k)) l)).filter (hit p))) *
          (2 ^ (i / 16) * j) * 2
        ≤ (32 * (2 ^ (i / 16)) ^ 2 * #Ps + 16 * (2 ^ (i / 16)) ^ 3 *
          #(Ps.filter (fun p => 32 * (2 ^ (i / 16)) ^ 2 ≤
            #((Ico (t * 2 ^ (3 + 3 * (i / 16) + j - k))
            (min ((t + 1) * 2 ^ (3 + 3 * (i / 16) + j - k)) l)).filter (hit p))))) *
          (2 ^ (i / 16) * j) * 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsplit)
      _ = 32 * (2 ^ (i / 16)) ^ 2 * #Ps * (2 ^ (i / 16) * j) * 2 +
          16 * (2 ^ (i / 16)) ^ 3 *
          #(Ps.filter (fun p => 32 * (2 ^ (i / 16)) ^ 2 ≤
            #((Ico (t * 2 ^ (3 + 3 * (i / 16) + j - k))
            (min ((t + 1) * 2 ^ (3 + 3 * (i / 16) + j - k)) l)).filter (hit p)))) *
          (2 ^ (i / 16) * j) * 2 := by ring
      _ ≤ 8 * C * 2 ^ (3 + 3 * (i / 16) + j) + 2 ^ (3 + 3 * (i / 16) + j) := add_le_add hL hH
      _ = (8 * C + 1) * 2 ^ (3 + 3 * (i / 16) + j) := by ring
  -- cover the path by windows
  set w := 2 ^ (3 + 3 * (i / 16) + j - k) with hw
  have hw0 : 0 < w := by positivity
  have hcover : ∀ p ∈ Ps, #((range l).filter (hit p)) ≤
      ∑ t ∈ range (l / w + 1),
        #((Ico (t * w) (min ((t + 1) * w) l)).filter (hit p)) := by
    intro p _
    have hsub : (range l).filter (hit p) ⊆ (range (l / w + 1)).biUnion
        (fun t => (Ico (t * w) (min ((t + 1) * w) l)).filter (hit p)) := by
      intro x hx
      rw [mem_filter, mem_range] at hx
      rw [mem_biUnion]
      refine ⟨x / w, mem_range.2 ?_,
        mem_filter.2 ⟨mem_Ico.2 ⟨Nat.div_mul_le_self x w, ?_⟩, hx.2⟩⟩
      · have := Nat.div_le_div_right (c := w) hx.1.le
        omega
      · rw [lt_min_iff]
        exact ⟨by rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hw0, hx.1⟩
    exact (card_le_card hsub).trans card_biUnion_le
  have hNw : (l / w + 1) * w ≤ 2 * l := by
    have := Nat.div_mul_le_self l w
    rw [add_mul, one_mul]
    omega
  have htotal : (∑ p ∈ Ps, #((range l).filter (hit p))) * (2 ^ (i / 16) * j) * 2 ≤
      (8 * C + 1) * 2 ^ k * (2 * l) := by
    calc (∑ p ∈ Ps, #((range l).filter (hit p))) * (2 ^ (i / 16) * j) * 2
        ≤ (∑ p ∈ Ps, ∑ t ∈ range (l / w + 1),
            #((Ico (t * w) (min ((t + 1) * w) l)).filter (hit p))) *
            (2 ^ (i / 16) * j) * 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (sum_le_sum hcover))
      _ = ∑ t ∈ range (l / w + 1), (∑ p ∈ Ps,
            #((Ico (t * w) (min ((t + 1) * w) l)).filter (hit p))) *
            (2 ^ (i / 16) * j) * 2 := by
          rw [sum_comm, sum_mul, sum_mul]
      _ ≤ ∑ _t ∈ range (l / w + 1), (8 * C + 1) * 2 ^ (3 + 3 * (i / 16) + j) :=
          sum_le_sum (fun t _ => hwin t)
      _ = (l / w + 1) * ((8 * C + 1) * (2 ^ k * w)) := by
          rw [sum_const, smul_eq_mul, card_range, F8]
      _ = (8 * C + 1) * 2 ^ k * ((l / w + 1) * w) := by ring
      _ ≤ (8 * C + 1) * 2 ^ k * (2 * l) := Nat.mul_le_mul_left _ hNw
  have hfin : (∑ p ∈ Ps, #((range l).filter (hit p))) * (2 ^ (i / 16) * j) * 2 ≤
      (8 * C + 1) * l * 2 ^ k * 2 := by
    calc _ ≤ (8 * C + 1) * 2 ^ k * (2 * l) := htotal
      _ = (8 * C + 1) * l * 2 ^ k * 2 := by ring
  exact Nat.le_of_mul_le_mul_right hfin (by norm_num)

lemma log_scale {N : ℕ} (hN : 2 ≤ N) :
    2 ^ (Nat.log 2 (N - 1)) < N ∧ N ≤ 2 ^ (Nat.log 2 (N - 1) + 1) := by
  have h0 : N - 1 ≠ 0 := by omega
  have h1 := Nat.pow_log_le_self 2 h0
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (N - 1)
  omega

lemma window_fits {l j : ℕ} (hl : 2 ^ 19 ≤ l) (hj : (2 ^ j) ^ 10 < l ^ 7) :
    8 * 2 ^ (j + j / 5) ≤ l := by
  have h1 : (8 * 2 ^ (j + j / 5)) ^ 25 < l ^ 25 := by
    calc (8 * 2 ^ (j + j / 5)) ^ 25 = 2 ^ 75 * 2 ^ ((j + j / 5) * 25) := by
          rw [mul_pow, ← pow_mul]; norm_num
      _ ≤ 2 ^ 75 * 2 ^ (30 * j) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = 2 ^ 75 * ((2 ^ j) ^ 10) ^ 3 := by
          rw [← pow_mul, ← pow_mul]; congr 2; ring
      _ < 2 ^ 75 * (l ^ 7) ^ 3 :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hj (by norm_num)) (by positivity)
      _ ≤ l ^ 4 * (l ^ 7) ^ 3 := by
          apply Nat.mul_le_mul_right
          calc 2 ^ 75 ≤ (2 ^ 19) ^ 4 := by norm_num
            _ ≤ l ^ 4 := Nat.pow_le_pow_left hl 4
      _ = l ^ 25 := by ring
  exact (lt_of_pow_lt_pow_left₀ 25 (by positivity) h1).le

/-- Per-scale bound in division form, for the primes of `Pm` at scale `j`. -/
lemma scale_div {c₁ : ℕ} (hc : 1 ≤ c₁) (hB : (∀ (μ_ ν_ : GaussianInt), μ_ ≠ 0 → ν_ ≠ 0 → ∀ (n_ : ℕ) (κ_ : ℚ≥0), 2 ≤ κ_ →
    ∀ (P_ Q_ : Finset GaussianInt), #P_ ≤ n_ → #Q_ ≤ n_ → ∀ G_ : Finset (GaussianInt × GaussianInt), G_ ⊆ P_ ×ˢ Q_ →
      (n_ : ℚ≥0) ^ 2 ≤ κ_ * #G_ →
      ∀ S_ : Finset GaussianInt, (#S_ : ℚ≥0) ≤ κ_ * n_ → (∀ p_ ∈ G_, μ_ * p_.1 + ν_ * p_.2 ∈ S_) →
      ∃ P'_ ⊆ P_, ∃ Q'_ ⊆ Q_,
        (n_ : ℚ≥0) ^ 2 ≤ κ_ ^ c₁ * #(G_.filter (fun p_ => p_.1 ∈ P'_ ∧ p_.2 ∈ Q'_)) ∧
        (#(Finset.image (AddMonoidHom.mulLeft μ_) P'_ + Finset.image (AddMonoidHom.mulLeft ν_) Q'_) : ℚ≥0) ≤ κ_ ^ c₁ * n_)) {k l C : ℕ}
    (hk : 2 ^ (8 * (32 + 2 * c₁)) ≤ k) (hl : 2 ^ 19 ≤ l) {b : ℕ → ℤ × ℤ} (hb : (∀ j_ : ℕ, j_ + 1 < l → |(b (j_ + 1)).1 - (b j_).1| + |(b (j_ + 1)).2 - (b j_).2| = 1))
    (hinj : Set.InjOn b (Set.Iio l)) {hit : GaussianInt → ℕ → Prop}
    (hhit : ∀ p j, hit p j ↔ ∃ z, ((((2 ^ k) : ℕ) : ℤ) * (b j).1 ≤ z.re ∧ z.re < (((2 ^ k) : ℕ) : ℤ) * ((b j).1 + 1) ∧ (((2 ^ k) : ℕ) : ℤ) * (b j).2 ≤ z.im ∧ z.im < (((2 ^ k) : ℕ) : ℤ) * ((b j).2 + 1)) ∧ p ^ 2 ∣ z)
    (hC : ∀ j : ℕ, (j : ℕ∞) * Set.encard {p : GaussianInt | Prime p ∧
      Zsqrtd.norm p ≤ 2 ^ (j + 1)} ≤ ((C * 2 ^ j : ℕ) : ℕ∞))
    {Ps : Finset GaussianInt} {j : ℕ}
    (hPs : ∀ p ∈ Ps, Prime p ∧ 64 * ((2 : ℤ) ^ k) ^ 2 < Zsqrtd.norm p ∧
      Zsqrtd.norm p ^ 10 ≤ (l : ℤ) ^ 7 ∧ ((2 ^ j : ℕ) : ℤ) < Zsqrtd.norm p ∧
      Zsqrtd.norm p ≤ ((2 ^ (j + 1) : ℕ) : ℤ)) :
    ∑ p ∈ Ps, #((range l).filter (hit p)) ≤
      (8 * C + 1) * l * 2 ^ k / (2 ^ (Nat.log 2 j / 16) * j) := by
  rcases Ps.eq_empty_or_nonempty with he | ⟨p₀, hp₀⟩
  · rw [he]; simp
  obtain ⟨_, h64, h10, hlo, hup⟩ := hPs p₀ hp₀
  -- the scale is large
  have hjk : 2 * k + 6 ≤ j := by
    by_contra hcon
    push Not at hcon
    have h1 : (2 : ℤ) ^ (j + 1) ≤ 2 ^ (2 * k + 6) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℤ) ^ (2 * k + 6) = 64 * ((2 : ℤ) ^ k) ^ 2 := by
      rw [pow_add, pow_mul']; norm_num; ring
    push_cast at hup
    linarith
  have hj0 : j ≠ 0 := by omega
  have hlog : 8 * (32 + 2 * c₁) ≤ Nat.log 2 j :=
    (Nat.le_log_iff_pow_le (by norm_num) hj0).2 (by omega)
  have hlj : Nat.log 2 j ≤ j := Nat.log_le_self 2 j
  -- the window fits in the path
  have hj10 : (2 ^ j) ^ 10 < l ^ 7 := by
    have h1 : (((2 ^ j : ℕ) : ℤ)) ^ 10 < Zsqrtd.norm p₀ ^ 10 :=
      pow_lt_pow_left₀ hlo (by positivity) (by norm_num)
    have : (((2 ^ j) ^ 10 : ℕ) : ℤ) < ((l ^ 7 : ℕ) : ℤ) := by
      push_cast
      push_cast at h1
      linarith
    exact_mod_cast this
  have hwl : 2 ^ (3 + 3 * (Nat.log 2 j / 16) + j - k) ≤ l := by
    refine le_trans ?_ (window_fits hl hj10)
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, two_mul_pow]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  -- Chebyshev
  have hcheb : j * #Ps ≤ C * 2 ^ j := by
    have hsub : (Ps : Set GaussianInt) ⊆ {p : GaussianInt | Prime p ∧
        Zsqrtd.norm p ≤ 2 ^ (j + 1)} := by
      intro p hp
      obtain ⟨h1, _, _, _, h5⟩ := hPs p (by exact_mod_cast hp)
      exact ⟨h1, by exact_mod_cast h5⟩
    have h1 := Set.encard_le_encard hsub
    rw [Set.encard_coe_eq_coe_finsetCard] at h1
    have h2 : ((j * #Ps : ℕ) : ℕ∞) ≤ ((C * 2 ^ j : ℕ) : ℕ∞) := by
      push_cast
      exact (mul_le_mul' le_rfl h1).trans (by simpa using hC j)
    exact_mod_cast h2
  have hmain := scale_bound hc hB hjk hlog hb hinj hhit hwl (fun p hp => (hPs p hp).2.2.2.1) hcheb
  exact (Nat.le_div_iff_mul_le (by positivity)).2 hmain

set_option maxHeartbeats 1600000 in
/-- **Middle primes.** From Balog–Szemerédi–Gowers and a Chebyshev bound for Gaussian primes:
along a long path of `2^k × 2^k` boxes, few points are divisible by the square of a prime of
norm between `64 · 4^k` and `l^(7/10)`. -/
theorem middle_primes
    (hBSG : ∃ c₁ : ℕ, 1 ≤ c₁ ∧ (∀ (μ_ ν_ : GaussianInt), μ_ ≠ 0 → ν_ ≠ 0 → ∀ (n_ : ℕ) (κ_ : ℚ≥0), 2 ≤ κ_ →
    ∀ (P_ Q_ : Finset GaussianInt), #P_ ≤ n_ → #Q_ ≤ n_ → ∀ G_ : Finset (GaussianInt × GaussianInt), G_ ⊆ P_ ×ˢ Q_ →
      (n_ : ℚ≥0) ^ 2 ≤ κ_ * #G_ →
      ∀ S_ : Finset GaussianInt, (#S_ : ℚ≥0) ≤ κ_ * n_ → (∀ p_ ∈ G_, μ_ * p_.1 + ν_ * p_.2 ∈ S_) →
      ∃ P'_ ⊆ P_, ∃ Q'_ ⊆ Q_,
        (n_ : ℚ≥0) ^ 2 ≤ κ_ ^ c₁ * #(G_.filter (fun p_ => p_.1 ∈ P'_ ∧ p_.2 ∈ Q'_)) ∧
        (#(Finset.image (AddMonoidHom.mulLeft μ_) P'_ + Finset.image (AddMonoidHom.mulLeft ν_) Q'_) : ℚ≥0) ≤ κ_ ^ c₁ * n_))
    (hCheb : ∃ C : ℕ, ∀ j : ℕ, (j : ℕ∞) * Set.encard {p : GaussianInt | Prime p ∧
      Zsqrtd.norm p ≤ 2 ^ (j + 1)} ≤ ((C * 2 ^ j : ℕ) : ℕ∞)) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → ∀ b : ℕ → ℤ × ℤ,
      Set.InjOn b (Set.Iio l) → (∀ j_ : ℕ, j_ + 1 < l → |(b (j_ + 1)).1 - (b j_).1| + |(b (j_ + 1)).2 - (b j_).2| = 1) →
      4 * Set.encard {z : GaussianInt | z ≠ 0 ∧ (∃ j : ℕ, j < l ∧ ((((2 ^ k) : ℕ) : ℤ) * (b j).1 ≤ z.re ∧ z.re < (((2 ^ k) : ℕ) : ℤ) * ((b j).1 + 1) ∧ (((2 ^ k) : ℕ) : ℤ) * (b j).2 ≤ z.im ∧ z.im < (((2 ^ k) : ℕ) : ℤ) * ((b j).2 + 1))) ∧
        ∃ p : GaussianInt, Prime p ∧ 64 * ((2 : ℤ) ^ k) ^ 2 < Zsqrtd.norm p ∧
          Zsqrtd.norm p ^ 10 ≤ (l : ℤ) ^ 7 ∧ p ^ 2 ∣ z} ≤ ((l * (2 ^ k) ^ 2 : ℕ) : ℕ∞) := by
  obtain ⟨c₁, hc, hB⟩ := hBSG
  obtain ⟨C, hC⟩ := hCheb
  refine ⟨2 ^ (8 * (32 + 2 * c₁)) + 8 * C + 8, fun k hk => ⟨2 ^ 19, fun l hl b hinj hb => ?_⟩⟩
  have hk1 : 2 ^ (8 * (32 + 2 * c₁)) ≤ k := by omega
  have hKbig : 128 * (8 * C + 1) ≤ 2 ^ k := by
    have h1 : 8 * C + 1 < 2 ^ (8 * C + 1) := Nat.lt_two_pow_self
    calc 128 * (8 * C + 1) ≤ 2 ^ 7 * 2 ^ (8 * C + 1) :=
          Nat.mul_le_mul (by norm_num) h1.le
      _ = 2 ^ (7 + (8 * C + 1)) := two_mul_pow _ _
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by
          have h0 : 0 < 2 ^ (8 * (32 + 2 * c₁)) := by positivity
          omega)
  have hl1 : 1 ≤ l := by
    have : 0 < 2 ^ 19 := by positivity
    omega
  have hXz : (1 : ℤ) ≤ (2 : ℤ) ^ k := one_le_pow₀ (by norm_num)
  have hnl : ∀ p : GaussianInt, Zsqrtd.norm p ^ 10 ≤ (l : ℤ) ^ 7 → Zsqrtd.norm p ≤ l := by
    intro p h
    by_contra hcon
    push Not at hcon
    have h1 : (l : ℤ) ^ 10 < Zsqrtd.norm p ^ 10 :=
      pow_lt_pow_left₀ hcon (by positivity) (by norm_num)
    have h2 : (l : ℤ) ^ 7 ≤ (l : ℤ) ^ 10 :=
      pow_le_pow_right₀ (by exact_mod_cast hl1) (by norm_num)
    linarith
  have hmemPm : ∀ p : GaussianInt, Prime p → 64 * ((2 : ℤ) ^ k) ^ 2 < Zsqrtd.norm p →
      Zsqrtd.norm p ^ 10 ≤ (l : ℤ) ^ 7 →
      p ∈ ((Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-(l : ℤ)) (l : ℤ)) ×ˢ (Finset.Icc (-(l : ℤ)) (l : ℤ))))).filter (fun p : GaussianInt => Prime p ∧
        64 * ((2 : ℤ) ^ k) ^ 2 < Zsqrtd.norm p ∧ Zsqrtd.norm p ^ 10 ≤ (l : ℤ) ^ 7) := by
    intro p h1 h2 h3
    rw [mem_filter]
    have hn := hnl p h3
    have hl' := l1_le_norm p
    have a1 := abs_nonneg p.re
    have a2 := abs_nonneg p.im
    exact ⟨mem_ebox (by linarith) (by linarith), h1, h2, h3⟩
  obtain ⟨hit, hhit⟩ : ∃ hit : GaussianInt → ℕ → Prop,
      ∀ p j, hit p j ↔ ∃ z, ((((2 ^ k) : ℕ) : ℤ) * (b j).1 ≤ z.re ∧ z.re < (((2 ^ k) : ℕ) : ℤ) * ((b j).1 + 1) ∧ (((2 ^ k) : ℕ) : ℤ) * (b j).2 ≤ z.im ∧ z.im < (((2 ^ k) : ℕ) : ℤ) * ((b j).2 + 1)) ∧ p ^ 2 ∣ z :=
    ⟨fun p j => ∃ z, ((((2 ^ k) : ℕ) : ℤ) * (b j).1 ≤ z.re ∧ z.re < (((2 ^ k) : ℕ) : ℤ) * ((b j).1 + 1) ∧ (((2 ^ k) : ℕ) : ℤ) * (b j).2 ≤ z.im ∧ z.im < (((2 ^ k) : ℕ) : ℤ) * ((b j).2 + 1)) ∧ p ^ 2 ∣ z, fun _ _ => Iff.rfl⟩
  choose! zf hzf using (fun (x : GaussianInt × ℕ) (h : hit x.1 x.2) => (hhit x.1 x.2).1 h)
  have hcover : {z : GaussianInt | z ≠ 0 ∧ (∃ j : ℕ, j < l ∧ ((((2 ^ k) : ℕ) : ℤ) * (b j).1 ≤ z.re ∧ z.re < (((2 ^ k) : ℕ) : ℤ) * ((b j).1 + 1) ∧ (((2 ^ k) : ℕ) : ℤ) * (b j).2 ≤ z.im ∧ z.im < (((2 ^ k) : ℕ) : ℤ) * ((b j).2 + 1))) ∧
      ∃ p : GaussianInt, Prime p ∧ 64 * ((2 : ℤ) ^ k) ^ 2 < Zsqrtd.norm p ∧
        Zsqrtd.norm p ^ 10 ≤ (l : ℤ) ^ 7 ∧ p ^ 2 ∣ z} ⊆
      (((((Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-(l : ℤ)) (l : ℤ)) ×ˢ (Finset.Icc (-(l : ℤ)) (l : ℤ))))).filter (fun p : GaussianInt => Prime p ∧
        64 * ((2 : ℤ) ^ k) ^ 2 < Zsqrtd.norm p ∧ Zsqrtd.norm p ^ 10 ≤ (l : ℤ) ^ 7)).biUnion
        (fun p => ((range l).filter (hit p)).image (fun j => zf (p, j))) :
          Finset GaussianInt) : Set GaussianInt) := by
    rintro z ⟨_, ⟨j, hj, hbox⟩, p, hp, h64, h10, hdvd⟩
    have hjp : hit p j := (hhit p j).2 ⟨z, hbox, hdvd⟩
    obtain ⟨hbox', hdvd'⟩ := hzf (p, j) hjp
    have hzeq : zf (p, j) = z := by
      by_contra hne
      have hgap := hit_gap hb (le_refl j) hj hbox' hbox hdvd' hdvd hne
      simp at hgap
      nlinarith
    exact mem_coe.2 (mem_biUnion.2 ⟨p, hmemPm p hp h64 h10,
      mem_image.2 ⟨j, mem_filter.2 ⟨mem_range.2 hj, hjp⟩, hzeq⟩⟩)
  set Pm := ((Finset.image (fun t_ : ℤ × ℤ => (⟨t_.1, t_.2⟩ : GaussianInt)) ((Finset.Icc (-(l : ℤ)) (l : ℤ)) ×ˢ (Finset.Icc (-(l : ℤ)) (l : ℤ))))).filter (fun p : GaussianInt => Prime p ∧
    64 * ((2 : ℤ) ^ k) ^ 2 < Zsqrtd.norm p ∧ Zsqrtd.norm p ^ 10 ≤ (l : ℤ) ^ 7) with hPm
  have hcard : Set.encard {z : GaussianInt | z ≠ 0 ∧
      (∃ j : ℕ, j < l ∧ ((((2 ^ k) : ℕ) : ℤ) * (b j).1 ≤ z.re ∧ z.re < (((2 ^ k) : ℕ) : ℤ) * ((b j).1 + 1) ∧ (((2 ^ k) : ℕ) : ℤ) * (b j).2 ≤ z.im ∧ z.im < (((2 ^ k) : ℕ) : ℤ) * ((b j).2 + 1))) ∧
      ∃ p : GaussianInt, Prime p ∧ 64 * ((2 : ℤ) ^ k) ^ 2 < Zsqrtd.norm p ∧
        Zsqrtd.norm p ^ 10 ≤ (l : ℤ) ^ 7 ∧ p ^ 2 ∣ z} ≤
      ((∑ p ∈ Pm, #((range l).filter (hit p)) : ℕ) : ℕ∞) := by
    refine (Set.encard_le_encard hcover).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast card_biUnion_le.trans (sum_le_sum (fun p _ => card_image_le))
  have hN2 : ∀ p ∈ Pm, 2 ≤ (Zsqrtd.norm p).toNat := by
    intro p hp
    rw [hPm, mem_filter] at hp
    have h64 := hp.2.2.1
    have : (2 : ℤ) ≤ Zsqrtd.norm p := by nlinarith
    omega
  have hsc : ∀ p ∈ Pm, Nat.log 2 ((Zsqrtd.norm p).toNat - 1) ∈ range l := by
    intro p hp
    have hN := hN2 p hp
    rw [hPm, mem_filter] at hp
    have hn := hnl p hp.2.2.2
    obtain ⟨s1, _⟩ := log_scale hN
    rw [mem_range]
    have h3 : Nat.log 2 ((Zsqrtd.norm p).toNat - 1) <
        2 ^ Nat.log 2 ((Zsqrtd.norm p).toNat - 1) := Nat.lt_two_pow_self
    omega
  have hfiber := sum_fiberwise_of_maps_to hsc (fun p => #((range l).filter (hit p)))
  have hper : ∀ j ∈ range l,
      ∑ p ∈ Pm.filter (fun p => Nat.log 2 ((Zsqrtd.norm p).toNat - 1) = j),
        #((range l).filter (hit p)) ≤
      (8 * C + 1) * l * 2 ^ k / (2 ^ (Nat.log 2 j / 16) * j) := by
    intro j _
    apply scale_div hc hB hk1 hl hb hinj hhit hC
    intro p hp
    rw [mem_filter] at hp
    obtain ⟨hpm, hscp⟩ := hp
    have hN := hN2 p hpm
    rw [hPm, mem_filter] at hpm
    obtain ⟨_, hp1, h64, h10⟩ := hpm
    obtain ⟨s1, s2⟩ := log_scale hN
    rw [hscp] at s1 s2
    have hnn := norm_nonneg' p
    refine ⟨hp1, h64, h10, ?_, ?_⟩
    · have h : ((2 ^ j : ℕ) : ℤ) < (((Zsqrtd.norm p).toNat : ℕ) : ℤ) := by exact_mod_cast s1
      rwa [Int.toNat_of_nonneg hnn] at h
    · have h : (((Zsqrtd.norm p).toNat : ℕ) : ℤ) ≤ ((2 ^ (j + 1) : ℕ) : ℤ) := by
        exact_mod_cast s2
      rwa [Int.toNat_of_nonneg hnn] at h
  have htot : ∑ p ∈ Pm, #((range l).filter (hit p)) ≤
      32 * ((8 * C + 1) * l * 2 ^ k) := by
    rw [← hfiber]
    exact (sum_le_sum hper).trans (series_bound _ l)
  have hfinal : 4 * (∑ p ∈ Pm, #((range l).filter (hit p))) ≤ l * (2 ^ k) ^ 2 := by
    calc 4 * (∑ p ∈ Pm, #((range l).filter (hit p)))
        ≤ 4 * (32 * ((8 * C + 1) * l * 2 ^ k)) := Nat.mul_le_mul_left _ htot
      _ = l * 2 ^ k * (128 * (8 * C + 1)) := by ring
      _ ≤ l * 2 ^ k * 2 ^ k := Nat.mul_le_mul_left _ hKbig
      _ = l * (2 ^ k) ^ 2 := by ring
  calc 4 * Set.encard {z : GaussianInt | z ≠ 0 ∧
        (∃ j : ℕ, j < l ∧ ((((2 ^ k) : ℕ) : ℤ) * (b j).1 ≤ z.re ∧ z.re < (((2 ^ k) : ℕ) : ℤ) * ((b j).1 + 1) ∧ (((2 ^ k) : ℕ) : ℤ) * (b j).2 ≤ z.im ∧ z.im < (((2 ^ k) : ℕ) : ℤ) * ((b j).2 + 1))) ∧
        ∃ p : GaussianInt, Prime p ∧ 64 * ((2 : ℤ) ^ k) ^ 2 < Zsqrtd.norm p ∧
          Zsqrtd.norm p ^ 10 ≤ (l : ℤ) ^ 7 ∧ p ^ 2 ∣ z}
      ≤ 4 * ((∑ p ∈ Pm, #((range l).filter (hit p)) : ℕ) : ℕ∞) :=
        mul_le_mul' le_rfl hcard
    _ = ((4 * (∑ p ∈ Pm, #((range l).filter (hit p))) : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ ((l * (2 ^ k) ^ 2 : ℕ) : ℕ∞) := by exact_mod_cast hfinal

end Part3

theorem main : H1 → H2 → OMA.R_mo_319175_R1_H1_R1.H3 := by
  intro h1 h2
  obtain ⟨k₀, hk⟩ := middle_primes h1 h2
  refine ⟨k₀, fun k hkk => ?_⟩
  obtain ⟨l₀, hl⟩ := hk k hkk
  exact ⟨l₀, fun l hll b hinj hadj => hl l hll b hinj hadj⟩

end OMA.R_mo_319175_R1_H1_R1_H3_R1


namespace OMACombCase1


-- Problem: step H1 of mo-319175.R1.H1.R1.H3.R1 (Balog-Szemeredi-Gowers, dense slanted form)
-- Credit: @TheUnicat

-- Balog–Szemerédi–Gowers, graph form with a dense subgraph

open Finset
open scoped Pointwise

namespace MoatLeaf

open Classical

set_option maxHeartbeats 1600000 in
/-- **Balog–Szemerédi–Gowers.** A dense bipartite graph `G ⊆ A × B` whose sums `f a + g b` along
edges lie in a small set contains a dense subgraph on `A' × B'` with `f A' + g B'` small. -/
theorem bsg_graph {X M : Type*} [DecidableEq X] [AddCommGroup M] [DecidableEq M] (f g : X → M)
    (hf : Function.Injective f) (hg : Function.Injective g) (n K : ℕ) (hK : 1 ≤ K)
    (A B : Finset X) (hA : #A ≤ n) (hB : #B ≤ n) (G : Finset (X × X)) (hG : G ⊆ A ×ˢ B)
    (hdense : n ^ 2 ≤ K * #G) (S : Finset M) (hS : #S ≤ K * n)
    (hsum : ∀ p ∈ G, f p.1 + g p.2 ∈ S) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, n ^ 2 ≤ 24 * K ^ 2 * #(G.filter (fun p => p.1 ∈ A' ∧ p.2 ∈ B')) ∧
      #(A'.image f + B'.image g) ≤ 24576 * K ^ 8 * n := by
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0
    exact ⟨∅, empty_subset _, ∅, empty_subset _, by simp, by simp⟩
  -- Step 1: prune the vertices of `A` of low degree
  have hGle : #G ≤ ∑ a ∈ A, #(B.filter (fun b => (a, b) ∈ G)) := by
    have hsub : G ⊆ A.biUnion (fun a => (B.filter (fun b => (a, b) ∈ G)).image
        (fun b => (a, b))) := by
      intro p hp
      have h := mem_product.1 (hG hp)
      exact mem_biUnion.2 ⟨p.1, h.1, mem_image.2 ⟨p.2, mem_filter.2 ⟨h.2, hp⟩, rfl⟩⟩
    exact (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum (fun a _ => card_image_le)))
  have hsplit := sum_filter_add_sum_filter_not A
    (fun a => n ≤ 2 * K * #(B.filter (fun b => (a, b) ∈ G)))
    (fun a => #(B.filter (fun b => (a, b) ∈ G)))
  have hlow : 2 * K * ∑ a ∈ A.filter (fun a => ¬ n ≤ 2 * K * #(B.filter (fun b => (a, b) ∈ G))),
      #(B.filter (fun b => (a, b) ∈ G)) ≤ n * n := by
    rw [mul_sum]
    calc ∑ a ∈ A.filter (fun a => ¬ n ≤ 2 * K * #(B.filter (fun b => (a, b) ∈ G))),
          2 * K * #(B.filter (fun b => (a, b) ∈ G))
        ≤ ∑ _a ∈ A.filter (fun a => ¬ n ≤ 2 * K * #(B.filter (fun b => (a, b) ∈ G))), n :=
          sum_le_sum (fun a ha => by
            have := (mem_filter.1 ha).2
            omega)
      _ = #(A.filter (fun a => ¬ n ≤ 2 * K * #(B.filter (fun b => (a, b) ∈ G)))) * n := by
          rw [sum_const, smul_eq_mul]
      _ ≤ n * n := Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hA)
  set A₁ := A.filter (fun a => n ≤ 2 * K * #(B.filter (fun b => (a, b) ∈ G))) with hA₁
  have hA₁A : A₁ ⊆ A := filter_subset _ _
  have hA₁deg : ∀ a ∈ A₁, n ≤ 2 * K * #(B.filter (fun b => (a, b) ∈ G)) :=
    fun a ha => (mem_filter.1 ha).2
  have he₁ : n ^ 2 ≤ 2 * K * ∑ a ∈ A₁, #(B.filter (fun b => (a, b) ∈ G)) := by
    have h1 := Nat.mul_le_mul_left (2 * K) hGle
    rw [← hsplit, mul_add] at h1
    have h2 : 2 * (n ^ 2) ≤ 2 * K * #G := by nlinarith
    rw [pow_two] at h2 ⊢
    omega
  -- Step 2: choose `b₀` whose neighbourhood has few pairs with small codegree
  have hdc : ∑ a ∈ A₁, #(B.filter (fun b => (a, b) ∈ G)) =
      ∑ b ∈ B, #(A₁.filter (fun a => (a, b) ∈ G)) :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun a b => (a, b) ∈ G)
  have hCS : (∑ b ∈ B, #(A₁.filter (fun a => (a, b) ∈ G))) ^ 2 ≤
      n * ∑ b ∈ B, #(A₁.filter (fun a => (a, b) ∈ G)) ^ 2 :=
    (sq_sum_le_card_mul_sum_sq).trans (Nat.mul_le_mul_right _ hB)
  have hd2 : n * n * n ≤ 4 * K ^ 2 * ∑ b ∈ B, #(A₁.filter (fun a => (a, b) ∈ G)) ^ 2 := by
    rw [← hdc] at hCS
    have h1 : (n ^ 2) ^ 2 ≤ (2 * K * ∑ a ∈ A₁, #(B.filter (fun b => (a, b) ∈ G))) ^ 2 :=
      Nat.pow_le_pow_left he₁ 2
    have h2 : n * (n * n * n) ≤ n * (4 * K ^ 2 *
        ∑ b ∈ B, #(A₁.filter (fun a => (a, b) ∈ G)) ^ 2) := by
      have h3 := Nat.mul_le_mul_left (4 * K ^ 2) hCS
      calc n * (n * n * n) = (n ^ 2) ^ 2 := by ring
        _ ≤ (2 * K * ∑ a ∈ A₁, #(B.filter (fun b => (a, b) ∈ G))) ^ 2 := h1
        _ = 4 * K ^ 2 * (∑ a ∈ A₁, #(B.filter (fun b => (a, b) ∈ G))) ^ 2 := by ring
        _ ≤ 4 * K ^ 2 * (n * ∑ b ∈ B, #(A₁.filter (fun a => (a, b) ∈ G)) ^ 2) := h3
        _ = n * (4 * K ^ 2 * ∑ b ∈ B, #(A₁.filter (fun a => (a, b) ∈ G)) ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_left h2 hn
  -- bad pairs: codegree below `n / T`, with `T = 512 K ^ 3`
  set BP := (A₁ ×ˢ A₁).filter (fun p : X × X =>
    512 * K ^ 3 * #(B.filter (fun b => (p.1, b) ∈ G ∧ (p.2, b) ∈ G)) < n) with hBP
  have hbadsum : ∑ b ∈ B, #(BP.filter (fun p => (p.1, b) ∈ G ∧ (p.2, b) ∈ G)) =
      ∑ p ∈ BP, #(B.filter (fun b => (p.1, b) ∈ G ∧ (p.2, b) ∈ G)) :=
    (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun (p : X × X) b => (p.1, b) ∈ G ∧ (p.2, b) ∈ G)).symm
  have hbadle : 512 * K ^ 3 * ∑ b ∈ B, #(BP.filter (fun p => (p.1, b) ∈ G ∧ (p.2, b) ∈ G)) ≤
      n * n * n := by
    rw [hbadsum, mul_sum]
    calc ∑ p ∈ BP, 512 * K ^ 3 * #(B.filter (fun b => (p.1, b) ∈ G ∧ (p.2, b) ∈ G))
        ≤ ∑ _p ∈ BP, n := sum_le_sum (fun p hp => ((mem_filter.1 hp).2).le)
      _ = #BP * n := by rw [sum_const, smul_eq_mul]
      _ ≤ n * n * n := by
          apply Nat.mul_le_mul_right
          calc #BP ≤ #(A₁ ×ˢ A₁) := card_filter_le _ _
            _ = #A₁ * #A₁ := card_product _ _
            _ ≤ n * n := Nat.mul_le_mul ((card_le_card hA₁A).trans hA) ((card_le_card hA₁A).trans hA)
  obtain ⟨b₀, hb₀, hb₁⟩ : ∃ b₀ ∈ B, 8 * K ^ 2 * (32 * K) *
      #(BP.filter (fun p => (p.1, b₀) ∈ G ∧ (p.2, b₀) ∈ G)) + n ^ 2 ≤
      8 * K ^ 2 * #(A₁.filter (fun a => (a, b₀) ∈ G)) ^ 2 := by
    by_contra hcon
    push Not at hcon
    have hs := sum_le_sum (fun b hb => (hcon b hb).le)
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, ← mul_sum] at hs
    have h1 : #B * n ^ 2 ≤ n * n * n := by
      calc #B * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right _ hB
        _ = n * n * n := by ring
    have h2 : 2 * (8 * K ^ 2 * (32 * K) *
        ∑ b ∈ B, #(BP.filter (fun p => (p.1, b) ∈ G ∧ (p.2, b) ∈ G))) ≤ n * n * n := by
      calc 2 * (8 * K ^ 2 * (32 * K) *
            ∑ b ∈ B, #(BP.filter (fun p => (p.1, b) ∈ G ∧ (p.2, b) ∈ G)))
          = 512 * K ^ 3 * ∑ b ∈ B, #(BP.filter (fun p => (p.1, b) ∈ G ∧ (p.2, b) ∈ G)) := by ring
        _ ≤ n * n * n := hbadle
    have h3 : 0 < n * n * n := by positivity
    have h4 : 8 * K ^ 2 * ∑ b ∈ B, #(A₁.filter (fun a => (a, b) ∈ G)) ^ 2 =
        2 * (4 * K ^ 2 * ∑ b ∈ B, #(A₁.filter (fun a => (a, b) ∈ G)) ^ 2) := by ring
    omega
  -- Step 3: `A₂` = neighbourhood of `b₀`; remove the vertices in many bad pairs
  set A₂ := A₁.filter (fun a => (a, b₀) ∈ G) with hA₂
  have hA₂A₁ : A₂ ⊆ A₁ := filter_subset _ _
  have hKpos : 0 < 8 * K ^ 2 := by positivity
  have hm₂n : n ^ 2 ≤ 8 * K ^ 2 * #A₂ ^ 2 := le_trans (Nat.le_add_left _ _) hb₁
  have hbad₀ : 32 * K * #(BP.filter (fun p => (p.1, b₀) ∈ G ∧ (p.2, b₀) ∈ G)) ≤ #A₂ ^ 2 := by
    have h : 8 * K ^ 2 * (32 * K * #(BP.filter (fun p => (p.1, b₀) ∈ G ∧ (p.2, b₀) ∈ G))) ≤
        8 * K ^ 2 * #A₂ ^ 2 := by
      calc 8 * K ^ 2 * (32 * K * #(BP.filter (fun p => (p.1, b₀) ∈ G ∧ (p.2, b₀) ∈ G)))
          = 8 * K ^ 2 * (32 * K) * #(BP.filter (fun p => (p.1, b₀) ∈ G ∧ (p.2, b₀) ∈ G)) := by
            ring
        _ ≤ 8 * K ^ 2 * #A₂ ^ 2 := le_trans (Nat.le_add_right _ _) hb₁
    exact Nat.le_of_mul_le_mul_left h hKpos
  have hm₂pos : 0 < #A₂ := by
    by_contra h
    have h0 : #A₂ = 0 := by omega
    rw [h0] at hm₂n
    have : 0 < n ^ 2 := by positivity
    omega
  have hn3 : n ≤ 3 * K * #A₂ := by
    by_contra hcon
    push Not at hcon
    have h1 : (3 * K * #A₂) ^ 2 < n ^ 2 := Nat.pow_lt_pow_left hcon (by norm_num)
    have h2 : 8 * K ^ 2 * #A₂ ^ 2 ≤ (3 * K * #A₂) ^ 2 := by
      have : 0 ≤ K ^ 2 * #A₂ ^ 2 := Nat.zero_le _
      nlinarith
    omega
  have hsplit2 := card_filter_add_card_filter_not (s := A₂)
    (fun a => 16 * K * #(A₂.filter (fun a' => (a, a') ∈ BP)) ≤ #A₂)
  have hCsum : ∑ a ∈ A₂.filter (fun a => ¬ 16 * K * #(A₂.filter (fun a' => (a, a') ∈ BP)) ≤ #A₂),
      #(A₂.filter (fun a' => (a, a') ∈ BP)) ≤
      #(BP.filter (fun p => (p.1, b₀) ∈ G ∧ (p.2, b₀) ∈ G)) := by
    have hdisj : ((A₂.filter (fun a => ¬ 16 * K * #(A₂.filter (fun a' => (a, a') ∈ BP)) ≤ #A₂) :
        Finset X) : Set X).PairwiseDisjoint
        (fun a => (A₂.filter (fun a' => (a, a') ∈ BP)).image (fun a' => (a, a'))) := by
      intro a _ a' _ hne
      rw [Function.onFun, disjoint_left]
      intro p hp hp'
      obtain ⟨x, _, rfl⟩ := mem_image.1 hp
      obtain ⟨y, _, hy⟩ := mem_image.1 hp'
      exact hne (Prod.mk.inj hy).1.symm
    have hcard := card_biUnion hdisj
    have himg : ∀ a ∈ A₂.filter (fun a => ¬ 16 * K * #(A₂.filter (fun a' => (a, a') ∈ BP)) ≤ #A₂),
        #((A₂.filter (fun a' => (a, a') ∈ BP)).image (fun a' => (a, a'))) =
        #(A₂.filter (fun a' => (a, a') ∈ BP)) :=
      fun a _ => card_image_of_injective _ (Prod.mk_right_injective a)
    rw [sum_congr rfl himg] at hcard
    rw [← hcard]
    apply card_le_card
    intro p hp
    obtain ⟨a, ha, hp⟩ := mem_biUnion.1 hp
    obtain ⟨a', ha', rfl⟩ := mem_image.1 hp
    have h1 := (mem_filter.1 (mem_of_mem_filter a ha)).2
    have h2 := mem_filter.1 ha'
    exact mem_filter.2 ⟨h2.2, h1, (mem_filter.1 h2.1).2⟩
  set A' := A₂.filter (fun a => 16 * K * #(A₂.filter (fun a' => (a, a') ∈ BP)) ≤ #A₂) with hA'
  have hA'A₂ : A' ⊆ A₂ := filter_subset _ _
  have hA'big : #A₂ ≤ 2 * #A' := by
    have h1 : #(A₂.filter (fun a => ¬ 16 * K * #(A₂.filter (fun a' => (a, a') ∈ BP)) ≤ #A₂)) *
        #A₂ ≤ 16 * K * ∑ a ∈ A₂.filter
          (fun a => ¬ 16 * K * #(A₂.filter (fun a' => (a, a') ∈ BP)) ≤ #A₂),
          #(A₂.filter (fun a' => (a, a') ∈ BP)) := by
      rw [mul_sum, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum (fun a ha => by
        have := (mem_filter.1 ha).2
        omega)
    have h2 := Nat.mul_le_mul_left (16 * K) hCsum
    have h3 : 2 * (16 * K * #(BP.filter (fun p => (p.1, b₀) ∈ G ∧ (p.2, b₀) ∈ G))) ≤ #A₂ ^ 2 := by
      calc 2 * (16 * K * #(BP.filter (fun p => (p.1, b₀) ∈ G ∧ (p.2, b₀) ∈ G)))
          = 32 * K * #(BP.filter (fun p => (p.1, b₀) ∈ G ∧ (p.2, b₀) ∈ G)) := by ring
        _ ≤ #A₂ ^ 2 := hbad₀
    have h4 : 2 * #(A₂.filter (fun a => ¬ 16 * K * #(A₂.filter (fun a' => (a, a') ∈ BP)) ≤ #A₂)) *
        #A₂ ≤ #A₂ * #A₂ := by
      rw [pow_two] at h3
      linarith
    have h5 := Nat.le_of_mul_le_mul_right h4 hm₂pos
    omega
  -- Step 4: `B'` = vertices with many neighbours in `A'`
  have hA'A₁ : A' ⊆ A₁ := hA'A₂.trans hA₂A₁
  have hdc2 : ∑ a ∈ A', #(B.filter (fun b => (a, b) ∈ G)) =
      ∑ b ∈ B, #(A'.filter (fun a => (a, b) ∈ G)) :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun a b => (a, b) ∈ G)
  have hlowA' : n * #A' ≤ 2 * K * ∑ a ∈ A', #(B.filter (fun b => (a, b) ∈ G)) := by
    rw [mul_sum, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum (fun a ha => hA₁deg a (hA'A₁ ha))
  have hsplit3 := sum_filter_add_sum_filter_not B
    (fun b => #A' ≤ 4 * K * #(A'.filter (fun a => (a, b) ∈ G)))
    (fun b => #(A'.filter (fun a => (a, b) ∈ G)))
  have hlowB : 4 * K * ∑ b ∈ B.filter (fun b => ¬ #A' ≤ 4 * K * #(A'.filter (fun a => (a, b) ∈ G))),
      #(A'.filter (fun a => (a, b) ∈ G)) ≤ #A' * n := by
    rw [mul_sum]
    calc ∑ b ∈ B.filter (fun b => ¬ #A' ≤ 4 * K * #(A'.filter (fun a => (a, b) ∈ G))),
          4 * K * #(A'.filter (fun a => (a, b) ∈ G))
        ≤ ∑ _b ∈ B.filter (fun b => ¬ #A' ≤ 4 * K * #(A'.filter (fun a => (a, b) ∈ G))), #A' :=
          sum_le_sum (fun b hb => by
            have := (mem_filter.1 hb).2
            omega)
      _ = #(B.filter (fun b => ¬ #A' ≤ 4 * K * #(A'.filter (fun a => (a, b) ∈ G)))) * #A' := by
          rw [sum_const, smul_eq_mul]
      _ ≤ #A' * n := by
          rw [mul_comm]
          exact Nat.mul_le_mul_left _ ((card_filter_le _ _).trans hB)
  set B' := B.filter (fun b => #A' ≤ 4 * K * #(A'.filter (fun a => (a, b) ∈ G))) with hB'
  have heB' : n * #A' ≤ 4 * K * ∑ b ∈ B', #(A'.filter (fun a => (a, b) ∈ G)) := by
    have h1 : 4 * K * ∑ a ∈ A', #(B.filter (fun b => (a, b) ∈ G)) =
        4 * K * ∑ b ∈ B', #(A'.filter (fun a => (a, b) ∈ G)) +
        4 * K * ∑ b ∈ B.filter (fun b => ¬ #A' ≤ 4 * K * #(A'.filter (fun a => (a, b) ∈ G))),
          #(A'.filter (fun a => (a, b) ∈ G)) := by
      rw [hdc2, ← hsplit3, mul_add]
    have h2 : 4 * K * ∑ a ∈ A', #(B.filter (fun b => (a, b) ∈ G)) =
        2 * (2 * K * ∑ a ∈ A', #(B.filter (fun b => (a, b) ∈ G))) := by ring
    have h3 : #A' * n = n * #A' := mul_comm _ _
    omega
  have hedges : ∑ b ∈ B', #(A'.filter (fun a => (a, b) ∈ G)) ≤
      #(G.filter (fun p => p.1 ∈ A' ∧ p.2 ∈ B')) := by
    have hdisj : ((B' : Finset X) : Set X).PairwiseDisjoint
        (fun b => (A'.filter (fun a => (a, b) ∈ G)).image (fun a => (a, b))) := by
      intro b _ b' _ hne
      rw [Function.onFun, disjoint_left]
      intro p hp hp'
      obtain ⟨x, _, rfl⟩ := mem_image.1 hp
      obtain ⟨y, _, hy⟩ := mem_image.1 hp'
      exact hne (Prod.mk.inj hy).2.symm
    have hcard := card_biUnion hdisj
    have himg : ∀ b ∈ B', #((A'.filter (fun a => (a, b) ∈ G)).image (fun a => (a, b))) =
        #(A'.filter (fun a => (a, b) ∈ G)) :=
      fun b _ => card_image_of_injective _ (Prod.mk_left_injective b)
    rw [sum_congr rfl himg] at hcard
    rw [← hcard]
    apply card_le_card
    intro p hp
    obtain ⟨b, hb, hp⟩ := mem_biUnion.1 hp
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hp
    have h2 := mem_filter.1 ha
    exact mem_filter.2 ⟨h2.2, h2.1, hb⟩
  have hdenseAB : n ^ 2 ≤ 24 * K ^ 2 * #(G.filter (fun p => p.1 ∈ A' ∧ p.2 ∈ B')) := by
    have h1 : n * n ≤ n * (3 * K * #A₂) := Nat.mul_le_mul_left _ hn3
    have h2 : n * (3 * K * #A₂) ≤ n * (3 * K * (2 * #A')) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hA'big)
    have h3 : 6 * K * (n * #A') ≤ 6 * K * (4 * K * ∑ b ∈ B', #(A'.filter (fun a => (a, b) ∈ G))) :=
      Nat.mul_le_mul_left _ heB'
    have h4 : 24 * K ^ 2 * ∑ b ∈ B', #(A'.filter (fun a => (a, b) ∈ G)) ≤
        24 * K ^ 2 * #(G.filter (fun p => p.1 ∈ A' ∧ p.2 ∈ B')) := Nat.mul_le_mul_left _ hedges
    calc n ^ 2 = n * n := pow_two n
      _ ≤ n * (3 * K * (2 * #A')) := h1.trans h2
      _ = 6 * K * (n * #A') := by ring
      _ ≤ 6 * K * (4 * K * ∑ b ∈ B', #(A'.filter (fun a => (a, b) ∈ G))) := h3
      _ = 24 * K ^ 2 * ∑ b ∈ B', #(A'.filter (fun a => (a, b) ∈ G)) := by ring
      _ ≤ 24 * K ^ 2 * #(G.filter (fun p => p.1 ∈ A' ∧ p.2 ∈ B')) := h4
  refine ⟨A', hA'A₁.trans hA₁A, B', filter_subset _ _, hdenseAB, ?_⟩
  -- Step 5: every sum `f a + g b` has many representations `s₁ - s₂ + s₃`
  have hfiber : ∀ v ∈ A'.image f + B'.image g, n * #A₂ ≤ 16 * K * (512 * K ^ 3) *
      #((S ×ˢ S ×ˢ S).filter (fun t : M × M × M => t.1 - t.2.1 + t.2.2 = v)) := by
    intro v hv
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hv
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hy
    have hbB' := mem_filter.1 hb
    have haA' := mem_filter.1 ha
    have hsplit4 := card_filter_add_card_filter_not (s := A'.filter (fun a' => (a', b) ∈ G))
      (fun a' => (a, a') ∉ BP)
    have hbadle' : #((A'.filter (fun a' => (a', b) ∈ G)).filter (fun a' => ¬ (a, a') ∉ BP)) ≤
        #(A₂.filter (fun a' => (a, a') ∈ BP)) := by
      apply card_le_card
      intro a' ha'
      rw [mem_filter, mem_filter] at ha'
      exact mem_filter.2 ⟨hA'A₂ ha'.1.1, not_not.1 ha'.2⟩
    have hgood : #A₂ ≤ 16 * K *
        #((A'.filter (fun a' => (a', b) ∈ G)).filter (fun a' => (a, a') ∉ BP)) := by
      have h1 := hbB'.2
      have h2 := haA'.2
      have h3 := Nat.mul_le_mul_left (16 * K) hbadle'
      have h4 : 16 * K * #(A'.filter (fun a' => (a', b) ∈ G)) =
          16 * K * #((A'.filter (fun a' => (a', b) ∈ G)).filter (fun a' => (a, a') ∉ BP)) +
          16 * K * #((A'.filter (fun a' => (a', b) ∈ G)).filter (fun a' => ¬ (a, a') ∉ BP)) := by
        rw [← hsplit4, mul_add]
      have h5 : 16 * K * #(A'.filter (fun a' => (a', b) ∈ G)) =
          4 * (4 * K * #(A'.filter (fun a' => (a', b) ∈ G))) := by ring
      omega
    have hcodeg : ∀ a' ∈ (A'.filter (fun a' => (a', b) ∈ G)).filter (fun a' => (a, a') ∉ BP),
        n ≤ 512 * K ^ 3 * #(B.filter (fun b'' => (a, b'') ∈ G ∧ (a', b'') ∈ G)) := by
      intro a' ha'
      rw [mem_filter, mem_filter] at ha'
      by_contra hcon
      push Not at hcon
      exact ha'.2 (mem_filter.2 ⟨mem_product.2 ⟨hA₂A₁ haA'.1, hA'A₁ ha'.1.1⟩, hcon⟩)
    have hpaths : ∑ a' ∈ (A'.filter (fun a' => (a', b) ∈ G)).filter (fun a' => (a, a') ∉ BP),
        #(B.filter (fun b'' => (a, b'') ∈ G ∧ (a', b'') ∈ G)) ≤
        #((S ×ˢ S ×ˢ S).filter (fun t : M × M × M => t.1 - t.2.1 + t.2.2 = f a + g b)) := by
      have hdisj : (((A'.filter (fun a' => (a', b) ∈ G)).filter (fun a' => (a, a') ∉ BP) :
          Finset X) : Set X).PairwiseDisjoint
          (fun a' => (B.filter (fun b'' => (a, b'') ∈ G ∧ (a', b'') ∈ G)).image
            (fun b'' => (f a + g b'', f a' + g b'', f a' + g b))) := by
        intro a₁ _ a₂ _ hne
        rw [Function.onFun, disjoint_left]
        intro p hp hp'
        obtain ⟨x, _, rfl⟩ := mem_image.1 hp
        obtain ⟨y, _, hy⟩ := mem_image.1 hp'
        have h3 := (Prod.mk.inj (Prod.mk.inj hy).2).2
        exact hne (hf (add_right_cancel h3)).symm
      have hcard := card_biUnion hdisj
      have himg : ∀ a' ∈ (A'.filter (fun a' => (a', b) ∈ G)).filter (fun a' => (a, a') ∉ BP),
          #((B.filter (fun b'' => (a, b'') ∈ G ∧ (a', b'') ∈ G)).image
            (fun b'' => (f a + g b'', f a' + g b'', f a' + g b))) =
          #(B.filter (fun b'' => (a, b'') ∈ G ∧ (a', b'') ∈ G)) := by
        intro a' _
        apply card_image_of_injective
        intro b₁ b₂ h
        exact hg (add_left_cancel (Prod.mk.inj h).1)
      rw [sum_congr rfl himg] at hcard
      rw [← hcard]
      apply card_le_card
      intro p hp
      obtain ⟨a', ha', hp⟩ := mem_biUnion.1 hp
      obtain ⟨b'', hb'', rfl⟩ := mem_image.1 hp
      rw [mem_filter, mem_filter] at ha'
      have h2 := (mem_filter.1 hb'').2
      refine mem_filter.2 ⟨mem_product.2 ⟨hsum _ h2.1, mem_product.2 ⟨hsum _ h2.2,
        hsum _ ha'.1.2⟩⟩, ?_⟩
      simp only
      abel
    have h1 : n * #((A'.filter (fun a' => (a', b) ∈ G)).filter (fun a' => (a, a') ∉ BP)) ≤
        512 * K ^ 3 * ∑ a' ∈ (A'.filter (fun a' => (a', b) ∈ G)).filter (fun a' => (a, a') ∉ BP),
          #(B.filter (fun b'' => (a, b'') ∈ G ∧ (a', b'') ∈ G)) := by
      rw [mul_sum, mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum hcodeg
    calc n * #A₂ ≤ n * (16 * K *
          #((A'.filter (fun a' => (a', b) ∈ G)).filter (fun a' => (a, a') ∉ BP))) :=
          Nat.mul_le_mul_left _ hgood
      _ = 16 * K * (n * #((A'.filter (fun a' => (a', b) ∈ G)).filter
          (fun a' => (a, a') ∉ BP))) := by ring
      _ ≤ 16 * K * (512 * K ^ 3 * ∑ a' ∈ (A'.filter (fun a' => (a', b) ∈ G)).filter
          (fun a' => (a, a') ∉ BP), #(B.filter (fun b'' => (a, b'') ∈ G ∧ (a', b'') ∈ G))) :=
          Nat.mul_le_mul_left _ h1
      _ ≤ 16 * K * (512 * K ^ 3 *
          #((S ×ˢ S ×ˢ S).filter (fun t : M × M × M => t.1 - t.2.1 + t.2.2 = f a + g b))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpaths)
      _ = 16 * K * (512 * K ^ 3) *
          #((S ×ˢ S ×ˢ S).filter (fun t : M × M × M => t.1 - t.2.1 + t.2.2 = f a + g b)) := by
          ring
  have hsumfib : ∑ v ∈ A'.image f + B'.image g,
      #((S ×ˢ S ×ˢ S).filter (fun t : M × M × M => t.1 - t.2.1 + t.2.2 = v)) ≤
      #(S ×ˢ S ×ˢ S) := by
    have h := sum_card_fiberwise_eq_card_filter (S ×ˢ S ×ˢ S) (A'.image f + B'.image g)
      (fun t : M × M × M => t.1 - t.2.1 + t.2.2)
    exact le_of_eq_of_le h (card_filter_le _ _)
  have hS3 : #(S ×ˢ S ×ˢ S) ≤ (K * n) ^ 3 := by
    rw [card_product, card_product]
    calc #S * (#S * #S) ≤ (K * n) * ((K * n) * (K * n)) :=
          Nat.mul_le_mul hS (Nat.mul_le_mul hS hS)
      _ = (K * n) ^ 3 := by ring
  have hmain : #(A'.image f + B'.image g) * (n * #A₂) ≤ 16 * K * (512 * K ^ 3) * (K * n) ^ 3 := by
    calc #(A'.image f + B'.image g) * (n * #A₂)
        = ∑ _v ∈ A'.image f + B'.image g, n * #A₂ := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ A'.image f + B'.image g, 16 * K * (512 * K ^ 3) *
          #((S ×ˢ S ×ˢ S).filter (fun t : M × M × M => t.1 - t.2.1 + t.2.2 = v)) :=
          sum_le_sum hfiber
      _ = 16 * K * (512 * K ^ 3) * ∑ v ∈ A'.image f + B'.image g,
          #((S ×ˢ S ×ˢ S).filter (fun t : M × M × M => t.1 - t.2.1 + t.2.2 = v)) := by
          rw [mul_sum]
      _ ≤ 16 * K * (512 * K ^ 3) * (K * n) ^ 3 :=
          Nat.mul_le_mul_left _ (hsumfib.trans hS3)
  have hfin : #(A'.image f + B'.image g) * (n * n) ≤ 24576 * K ^ 8 * n * (n * n) := by
    calc #(A'.image f + B'.image g) * (n * n)
        ≤ #(A'.image f + B'.image g) * (n * (3 * K * #A₂)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn3)
      _ = 3 * K * (#(A'.image f + B'.image g) * (n * #A₂)) := by ring
      _ ≤ 3 * K * (16 * K * (512 * K ^ 3) * (K * n) ^ 3) := Nat.mul_le_mul_left _ hmain
      _ = 24576 * K ^ 8 * n * (n * n) := by ring
  exact Nat.le_of_mul_le_mul_right hfin (Nat.mul_pos hn hn)

/-- The statement of the reduction step: dense, slanted Balog–Szemerédi–Gowers in `ℤ[i]` with
polynomial losses. -/
theorem bsg_slanted :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ (μ ν : GaussianInt), μ ≠ 0 → ν ≠ 0 → ∀ (n : ℕ) (κ : ℚ≥0), 2 ≤ κ →
    ∀ (P Q : Finset GaussianInt), #P ≤ n → #Q ≤ n →
    ∀ G : Finset (GaussianInt × GaussianInt), G ⊆ P ×ˢ Q → (n : ℚ≥0) ^ 2 ≤ κ * #G →
    ∀ S : Finset GaussianInt, (#S : ℚ≥0) ≤ κ * n → (∀ p ∈ G, μ * p.1 + ν * p.2 ∈ S) →
    ∃ P' ⊆ P, ∃ Q' ⊆ Q,
      (n : ℚ≥0) ^ 2 ≤ κ ^ c * #(G.filter (fun p => p.1 ∈ P' ∧ p.2 ∈ Q')) ∧
      (#(P'.image (AddMonoidHom.mulLeft μ) + Q'.image (AddMonoidHom.mulLeft ν)) : ℚ≥0) ≤
        κ ^ c * n := by
  refine ⟨31, by norm_num, ?_⟩
  intro μ ν hμ hν n κ hκ P Q hP hQ G hG hdense S hS hsum
  have hκ1 : (1 : ℚ≥0) ≤ κ := le_trans (by norm_num) hκ
  have hKκ : κ ≤ (⌈κ⌉₊ : ℚ≥0) := Nat.le_ceil κ
  have hK1 : 1 ≤ ⌈κ⌉₊ := Nat.one_le_ceil_iff.2 (lt_of_lt_of_le (by norm_num) hκ)
  have hK2 : (⌈κ⌉₊ : ℚ≥0) ≤ κ ^ 2 := by
    have h1 : (⌈κ⌉₊ : ℚ≥0) < κ + 1 := Nat.ceil_lt_add_one (by positivity)
    calc (⌈κ⌉₊ : ℚ≥0) ≤ κ + 1 := h1.le
      _ ≤ κ + κ := by gcongr
      _ = 2 * κ := by ring
      _ ≤ κ * κ := by gcongr
      _ = κ ^ 2 := by ring
  have hd : n ^ 2 ≤ ⌈κ⌉₊ * #G := by
    have : ((n ^ 2 : ℕ) : ℚ≥0) ≤ ((⌈κ⌉₊ * #G : ℕ) : ℚ≥0) := by
      push_cast
      exact hdense.trans (by gcongr)
    exact_mod_cast this
  have hS' : #S ≤ ⌈κ⌉₊ * n := by
    have : ((#S : ℕ) : ℚ≥0) ≤ ((⌈κ⌉₊ * n : ℕ) : ℚ≥0) := by
      push_cast
      exact hS.trans (by gcongr)
    exact_mod_cast this
  obtain ⟨P', hP', Q', hQ', h1, h2⟩ := bsg_graph (AddMonoidHom.mulLeft μ) (AddMonoidHom.mulLeft ν)
    (mul_right_injective₀ hμ) (mul_right_injective₀ hν) n ⌈κ⌉₊ hK1 P Q hP hQ G hG hd S hS' hsum
  have h2pow : ∀ m : ℕ, (2 : ℚ≥0) ^ m ≤ κ ^ m := fun m => pow_le_pow_left₀ (by norm_num) hκ m
  have c1 : (24 : ℚ≥0) * (⌈κ⌉₊ : ℚ≥0) ^ 2 ≤ κ ^ 31 := by
    calc (24 : ℚ≥0) * (⌈κ⌉₊ : ℚ≥0) ^ 2 ≤ 2 ^ 5 * (κ ^ 2) ^ 2 := by
          gcongr
          norm_num
      _ ≤ κ ^ 5 * (κ ^ 2) ^ 2 := by gcongr
      _ = κ ^ 9 := by ring
      _ ≤ κ ^ 31 := pow_le_pow_right₀ hκ1 (by norm_num)
  have c2 : (24576 : ℚ≥0) * (⌈κ⌉₊ : ℚ≥0) ^ 8 ≤ κ ^ 31 := by
    calc (24576 : ℚ≥0) * (⌈κ⌉₊ : ℚ≥0) ^ 8 ≤ 2 ^ 15 * (κ ^ 2) ^ 8 := by
          gcongr
          norm_num
      _ ≤ κ ^ 15 * (κ ^ 2) ^ 8 := by gcongr
      _ = κ ^ 31 := by ring
  refine ⟨P', hP', Q', hQ', ?_, ?_⟩
  · calc (n : ℚ≥0) ^ 2 ≤ ((24 * ⌈κ⌉₊ ^ 2 * #(G.filter (fun p => p.1 ∈ P' ∧ p.2 ∈ Q')) : ℕ) : ℚ≥0) := by
          exact_mod_cast h1
      _ = (24 : ℚ≥0) * (⌈κ⌉₊ : ℚ≥0) ^ 2 * #(G.filter (fun p => p.1 ∈ P' ∧ p.2 ∈ Q')) := by
          push_cast; ring
      _ ≤ κ ^ 31 * #(G.filter (fun p => p.1 ∈ P' ∧ p.2 ∈ Q')) := by gcongr
  · calc (#(P'.image (AddMonoidHom.mulLeft μ) + Q'.image (AddMonoidHom.mulLeft ν)) : ℚ≥0)
        ≤ ((24576 * ⌈κ⌉₊ ^ 8 * n : ℕ) : ℚ≥0) := by exact_mod_cast h2
      _ = (24576 : ℚ≥0) * (⌈κ⌉₊ : ℚ≥0) ^ 8 * n := by push_cast; ring
      _ ≤ κ ^ 31 * n := by gcongr

end MoatLeaf

theorem mo_319175_R1_H1_R1_H3_case1Proof : OMA.R_mo_319175_R1_H1_R1_H3_R1.H1 := MoatLeaf.bsg_slanted

end OMACombCase1


namespace OMACombCase2


-- Problem: step H2 of mo-319175.R1.H1.R1.H3.R1 (Chebyshev bound for Gaussian primes)
-- Credit: @TheUnicat

-- Chebyshev bound for Gaussian primes

open Finset

namespace MoatLeaf

open Classical

/-- Dyadic Chebyshev bound for rational primes, from `primorial n < 4 ^ n`. -/
lemma rat_cheb (j : ℕ) : j * #((range (2 ^ (j + 1) + 1)).filter Nat.Prime) ≤ 16 * 2 ^ j := by
  rcases Nat.lt_or_ge j 2 with hj | hj
  · have hc : #((range (2 ^ (j + 1) + 1)).filter Nat.Prime) ≤ 2 ^ (j + 1) + 1 :=
      (card_filter_le _ _).trans (by simp)
    interval_cases j
    · simp
    · norm_num at hc ⊢; omega
  -- h = j / 2 ≥ 1
  obtain ⟨h, hh⟩ : ∃ h, h = j / 2 := ⟨_, rfl⟩
  have hh1 : 1 ≤ h := by omega
  have hsplit := card_filter_add_card_filter_not (s := (range (2 ^ (j + 1) + 1)).filter Nat.Prime)
    (fun p => 2 ^ h < p)
  have hsmall : #(((range (2 ^ (j + 1) + 1)).filter Nat.Prime).filter (fun p => ¬ 2 ^ h < p)) ≤
      2 ^ h + 1 := by
    have hsub : ((range (2 ^ (j + 1) + 1)).filter Nat.Prime).filter (fun p => ¬ 2 ^ h < p) ⊆
        range (2 ^ h + 1) := by
      intro p hp
      rw [mem_filter] at hp
      rw [mem_range]
      omega
    exact (card_le_card hsub).trans (by simp)
  have hbig : h * #(((range (2 ^ (j + 1) + 1)).filter Nat.Prime).filter (fun p => 2 ^ h < p)) <
      2 * 2 ^ (j + 1) := by
    have h1 : (2 ^ h) ^ #(((range (2 ^ (j + 1) + 1)).filter Nat.Prime).filter
        (fun p => 2 ^ h < p)) ≤
        ∏ p ∈ ((range (2 ^ (j + 1) + 1)).filter Nat.Prime).filter (fun p => 2 ^ h < p), p := by
      rw [← prod_const]
      apply prod_le_prod'
      intro p hp
      rw [mem_filter] at hp
      exact hp.2.le
    have h2 : ∏ p ∈ ((range (2 ^ (j + 1) + 1)).filter Nat.Prime).filter (fun p => 2 ^ h < p), p ≤
        primorial (2 ^ (j + 1)) := by
      unfold primorial
      apply prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
      intro p hp _
      rw [mem_filter] at hp
      exact hp.2.one_lt.le
    have h3 := primorial_lt_four_pow (2 ^ (j + 1)) (by positivity)
    have h4 : (2 : ℕ) ^ (h * #(((range (2 ^ (j + 1) + 1)).filter Nat.Prime).filter
        (fun p => 2 ^ h < p))) < 2 ^ (2 * 2 ^ (j + 1)) := by
      calc (2 : ℕ) ^ (h * #(((range (2 ^ (j + 1) + 1)).filter Nat.Prime).filter
            (fun p => 2 ^ h < p))) = (2 ^ h) ^ #(((range (2 ^ (j + 1) + 1)).filter Nat.Prime).filter
            (fun p => 2 ^ h < p)) := pow_mul _ _ _
        _ ≤ primorial (2 ^ (j + 1)) := h1.trans h2
        _ < 4 ^ (2 ^ (j + 1)) := h3
        _ = 2 ^ (2 * 2 ^ (j + 1)) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 h4
  have hx1 : h < 2 ^ h := Nat.lt_two_pow_self
  have hx2 : 2 ^ h * 2 ^ h ≤ 2 ^ j := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hx3 : 2 ≤ 2 ^ h := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh1
  have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  have hj3 : j ≤ 3 * h := by omega
  have hj2 : j ≤ 2 * h + 1 := by omega
  obtain ⟨x, hx⟩ : ∃ x, x = 2 ^ h := ⟨_, rfl⟩
  rw [← hx] at hsmall hx1 hx2 hx3 hsplit hbig
  obtain ⟨B, hB⟩ : ∃ B, B = #(((range (2 ^ (j + 1) + 1)).filter Nat.Prime).filter
    (fun p => x < p)) := ⟨_, rfl⟩
  obtain ⟨Sm, hSm⟩ : ∃ Sm, Sm = #(((range (2 ^ (j + 1) + 1)).filter Nat.Prime).filter
    (fun p => ¬ x < p)) := ⟨_, rfl⟩
  rw [← hB] at hbig hsplit
  rw [← hSm] at hsmall hsplit
  rw [← hsplit, mul_add]
  have a1 : j * B ≤ 3 * h * B := Nat.mul_le_mul_right B hj3
  have a2 : j * Sm ≤ (2 * h + 1) * (x + 1) := Nat.mul_le_mul hj2 hsmall
  have a3 : (2 * h + 1) * (x + 1) ≤ 2 * x * (x + 1) := Nat.mul_le_mul_right _ (by omega)
  have a4 : 2 * x * (x + 1) ≤ 3 * (x * x) := by nlinarith
  rw [hpow] at hbig
  have a5 : 3 * h * B = 3 * (h * B) := by ring
  linarith

/-- Norm of a Gaussian integer as a natural number. -/
def nn (z : GaussianInt) : ℕ := (Zsqrtd.norm z).natAbs

lemma nn_mul (a b : GaussianInt) : nn (a * b) = nn a * nn b := by
  unfold nn; rw [Zsqrtd.norm_mul, Int.natAbs_mul]

lemma nn_natCast (q : ℕ) : nn (q : GaussianInt) = q * q := by
  unfold nn; rw [Zsqrtd.norm_natCast, Int.natAbs_mul, Int.natAbs_natCast]

lemma gnorm_nonneg (z : GaussianInt) : 0 ≤ Zsqrtd.norm z := Zsqrtd.norm_nonneg (by norm_num) z

lemma norm_eq_nn (z : GaussianInt) : Zsqrtd.norm z = ((nn z : ℕ) : ℤ) := by
  unfold nn; rw [Int.natAbs_of_nonneg (gnorm_nonneg z)]

/-- The nine Gaussian integers with coordinates in `[-1, 1]`. -/
noncomputable def ebox1 : Finset GaussianInt :=
  ((Icc (-1 : ℤ) 1) ×ˢ (Icc (-1 : ℤ) 1)).image (fun t : ℤ × ℤ => (⟨t.1, t.2⟩ : GaussianInt))

lemma card_ebox1 : #ebox1 ≤ 9 := by
  unfold ebox1
  refine card_image_le.trans ?_
  rw [card_product]; simp

lemma mem_ebox1 {u : GaussianInt} (hu : Zsqrtd.norm u = 1) : u ∈ ebox1 := by
  have h : u.re * u.re + u.im * u.im = 1 := by
    have := hu
    simp [Zsqrtd.norm_def] at this
    linarith
  have h1 : -1 ≤ u.re ∧ u.re ≤ 1 := by constructor <;> nlinarith [mul_self_nonneg u.im]
  have h2 : -1 ≤ u.im ∧ u.im ≤ 1 := by constructor <;> nlinarith [mul_self_nonneg u.re]
  exact mem_image.2 ⟨(u.re, u.im), mem_product.2 ⟨mem_Icc.2 h1, mem_Icc.2 h2⟩, Zsqrtd.ext rfl rfl⟩

lemma mul_star_of_norm_one {e : GaussianInt} (h : Zsqrtd.norm e = 1) : e * star e = 1 := by
  rw [← Zsqrtd.norm_eq_mul_conj, h]; simp

/-- At most 18 Gaussian primes divide a rational prime. -/
lemma fiber (q : ℕ) : ∃ F : Finset GaussianInt, #F ≤ 18 ∧
    (q.Prime → ∀ π : GaussianInt, Prime π → π ∣ (q : GaussianInt) → π ∈ F) := by
  by_cases hex : ∃ π₁ : GaussianInt, Prime π₁ ∧ π₁ ∣ (q : GaussianInt)
  · obtain ⟨π₁, hp₁, c₁, hc₁⟩ := hex
    refine ⟨ebox1.image (fun u => π₁ * u) ∪ ebox1.image (fun u => c₁ * u), ?_, ?_⟩
    · calc #(ebox1.image (fun u => π₁ * u) ∪ ebox1.image (fun u => c₁ * u))
          ≤ #(ebox1.image (fun u => π₁ * u)) + #(ebox1.image (fun u => c₁ * u)) :=
            card_union_le _ _
        _ ≤ 9 + 9 := add_le_add (card_image_le.trans card_ebox1) (card_image_le.trans card_ebox1)
    · intro hq π hπ hdvd
      have hn : nn π₁ * nn c₁ = q * q := by rw [← nn_mul, ← hc₁, nn_natCast]
      have hdvd' : π ∣ π₁ * c₁ := hc₁ ▸ hdvd
      rcases hπ.dvd_or_dvd hdvd' with h | h
      · obtain ⟨u, hu⟩ := hπ.associated_of_dvd hp₁ h
        have hnu : Zsqrtd.norm (u : GaussianInt) = 1 :=
          (Zsqrtd.norm_eq_one_iff' (by norm_num) _).2 u.isUnit
        have h1 := mul_star_of_norm_one hnu
        have e : π = π₁ * star (u : GaussianInt) := by
          calc π = π * ((u : GaussianInt) * star (u : GaussianInt)) := by rw [h1, mul_one]
            _ = π₁ * star (u : GaussianInt) := by rw [← mul_assoc, hu]
        rw [e]
        exact mem_union_left _ (mem_image.2 ⟨star (u : GaussianInt),
          mem_ebox1 (by rw [Zsqrtd.norm_conj]; exact hnu), rfl⟩)
      · obtain ⟨e, he⟩ := h
        have hdiv : ∀ ρ : GaussianInt, Prime ρ → ρ ∣ (q : GaussianInt) → q ∣ nn ρ := by
          rintro ρ hρ ⟨d, hd⟩
          have h1 : nn ρ ∣ q ^ 2 := ⟨nn d, by rw [← nn_mul, ← hd, nn_natCast, pow_two]⟩
          obtain ⟨m, _, hmeq⟩ := (Nat.dvd_prime_pow hq).1 h1
          have hne1 : nn ρ ≠ 1 := fun h => hρ.not_unit (Zsqrtd.norm_eq_one_iff.1 h)
          rcases m with _ | m
          · rw [pow_zero] at hmeq; exact absurd hmeq hne1
          · rw [hmeq, pow_succ]; exact dvd_mul_left _ _
        obtain ⟨s, hs⟩ := hdiv π₁ hp₁ ⟨c₁, hc₁⟩
        obtain ⟨t, ht⟩ := hdiv π hπ hdvd
        have hprod : nn π₁ * (nn π * nn e) = q * q := by rw [← nn_mul, ← he]; exact hn
        have hq0 := hq.pos
        have hste : s * t * nn e = 1 := by
          have h2 : q * q * (s * t * nn e) = q * q * 1 := by
            rw [hs, ht] at hprod
            calc q * q * (s * t * nn e) = q * s * (q * t * nn e) := by ring
              _ = q * q := hprod
              _ = q * q * 1 := (mul_one _).symm
          exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hq0 hq0) h2
        have hne : nn e = 1 := Nat.dvd_one.1 ⟨s * t, by rw [mul_comm]; exact hste.symm⟩
        have hnorm : Zsqrtd.norm e = 1 := by rw [norm_eq_nn, hne]; rfl
        have h1 := mul_star_of_norm_one hnorm
        have e' : π = c₁ * star e := by rw [he, mul_assoc, h1, mul_one]
        rw [e']
        exact mem_union_right _ (mem_image.2 ⟨star e,
          mem_ebox1 (by rw [Zsqrtd.norm_conj]; exact hnorm), rfl⟩)
  · exact ⟨∅, by simp, fun _ π hπ hd => absurd ⟨π, hπ, hd⟩ hex⟩

/-- **Chebyshev bound for Gaussian primes**, in dyadic form. -/
theorem cheb_gauss : ∃ C : ℕ, ∀ j : ℕ, (j : ℕ∞) * Set.encard {p : GaussianInt | Prime p ∧
    Zsqrtd.norm p ≤ 2 ^ (j + 1)} ≤ ((C * 2 ^ j : ℕ) : ℕ∞) := by
  choose F hF using fiber
  refine ⟨288, fun j => ?_⟩
  have hsub : {p : GaussianInt | Prime p ∧ Zsqrtd.norm p ≤ 2 ^ (j + 1)} ⊆
      ((((range (2 ^ (j + 1) + 1)).filter Nat.Prime).biUnion F : Finset GaussianInt) :
        Set GaussianInt) := by
    rintro π ⟨hπ, hn⟩
    have hnn0 : nn π ≠ 0 := by
      intro h
      have h1 := Zsqrtd.norm_eq_one_iff (x := π)
      have h2 : Zsqrtd.norm π = 0 := by rw [norm_eq_nn, h]; rfl
      exact hπ.ne_zero ((Zsqrtd.norm_eq_zero_iff (by norm_num) π).1 h2)
    have hcast : ((nn π : ℕ) : GaussianInt) = π * star π := by
      rw [← Zsqrtd.norm_eq_mul_conj, norm_eq_nn]; push_cast; rfl
    have hdvd : π ∣ ((nn π).primeFactorsList.map (fun q : ℕ => (q : GaussianInt))).prod := by
      rw [← Nat.cast_list_prod, Nat.prod_primeFactorsList hnn0, hcast]
      exact dvd_mul_right _ _
    obtain ⟨a, ha, hda⟩ := hπ.dvd_prod_iff.1 hdvd
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
    have hqp := Nat.prime_of_mem_primeFactorsList hq
    have hqle : q ≤ nn π := Nat.le_of_dvd (Nat.pos_of_ne_zero hnn0) (Nat.dvd_of_mem_primeFactorsList hq)
    have hle : nn π ≤ 2 ^ (j + 1) := by
      have : ((nn π : ℕ) : ℤ) ≤ ((2 ^ (j + 1) : ℕ) : ℤ) := by rw [← norm_eq_nn]; exact_mod_cast hn
      exact_mod_cast this
    exact mem_coe.2 (mem_biUnion.2 ⟨q, mem_filter.2 ⟨mem_range.2 (by omega), hqp⟩,
      (hF q).2 hqp π hπ hda⟩)
  have hcard : #(((range (2 ^ (j + 1) + 1)).filter Nat.Prime).biUnion F) ≤
      18 * #((range (2 ^ (j + 1) + 1)).filter Nat.Prime) := by
    refine card_biUnion_le.trans ?_
    calc ∑ q ∈ (range (2 ^ (j + 1) + 1)).filter Nat.Prime, #(F q)
        ≤ ∑ _q ∈ (range (2 ^ (j + 1) + 1)).filter Nat.Prime, 18 := sum_le_sum (fun q _ => (hF q).1)
      _ = 18 * #((range (2 ^ (j + 1) + 1)).filter Nat.Prime) := by
          rw [sum_const, smul_eq_mul, mul_comm]
  have hnat : j * #(((range (2 ^ (j + 1) + 1)).filter Nat.Prime).biUnion F) ≤ 288 * 2 ^ j := by
    calc j * #(((range (2 ^ (j + 1) + 1)).filter Nat.Prime).biUnion F)
        ≤ j * (18 * #((range (2 ^ (j + 1) + 1)).filter Nat.Prime)) := Nat.mul_le_mul_left _ hcard
      _ = 18 * (j * #((range (2 ^ (j + 1) + 1)).filter Nat.Prime)) := by ring
      _ ≤ 18 * (16 * 2 ^ j) := Nat.mul_le_mul_left _ (rat_cheb j)
      _ = 288 * 2 ^ j := by ring
  calc (j : ℕ∞) * Set.encard {p : GaussianInt | Prime p ∧ Zsqrtd.norm p ≤ 2 ^ (j + 1)}
      ≤ (j : ℕ∞) * (#(((range (2 ^ (j + 1) + 1)).filter Nat.Prime).biUnion F) : ℕ∞) := by
        refine mul_le_mul' le_rfl ?_
        refine (Set.encard_le_encard hsub).trans ?_
        rw [Set.encard_coe_eq_coe_finsetCard]
    _ = ((j * #(((range (2 ^ (j + 1) + 1)).filter Nat.Prime).biUnion F) : ℕ) : ℕ∞) := by
        push_cast; rfl
    _ ≤ ((288 * 2 ^ j : ℕ) : ℕ∞) := by exact_mod_cast hnat

end MoatLeaf

theorem mo_319175_R1_H1_R1_H3_case2Proof : OMA.R_mo_319175_R1_H1_R1_H3_R1.H2 := MoatLeaf.cheb_gauss

end OMACombCase2

-- ===== Part 6: step mo-319175.R1.H2 (planar duality) =====

-- Step mo-319175.R1.H2: hypothesis H2 of reduction mo-319175.R1
-- Credit: @alinamuliak
-- H2 := ∀ G : Set (ℤ × ℤ),     (∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → ∀ b : ℕ → ℤ × ℤ,       Set.InjOn b (Set.Iio l) →       (∀ j : ℕ, j + 1 < l → |(b (j + 1)).1 - (b j).1| + |(b (j + 1)).2 - (b j).2| = 1) →       (∀ j : ℕ, j < l → |(b j).1| ≤ (l : ℤ) ∧ |(b j).2| ≤ (l : ℤ)) →       ∃ j : ℕ, j < l ∧ b j ∈ G) →     ∃ c : ℕ → ℤ × ℤ, Function.Injective c ∧ (∀ n : ℕ, c n ∈ G) ∧       ∀ n : ℕ, |(c (n + 1)).1 - (c n).1| ≤ 1 ∧ |(c (n + 1)).2 - (c n).2| ≤ 1

-- Method: planar duality on the square grid by a row-parity (Sperner type) count.
-- Koenig's lemma for self-avoiding king paths; if there is none of some length, the king
-- cluster of the origin is finite, and a parity count around 2x2 blocks gives a
-- nearest-neighbour chain of cells outside the set that crosses from top to bottom.
namespace MoatDual

/-- A nearest-neighbour path of `l` distinct cells inside the square of its own length. -/
def IsChain (l : ℕ) (b : ℕ → ℤ × ℤ) : Prop :=
  Set.InjOn b (Set.Iio l) ∧
  (∀ j : ℕ, j + 1 < l → |(b (j + 1)).1 - (b j).1| + |(b (j + 1)).2 - (b j).2| = 1) ∧
  (∀ j : ℕ, j < l → |(b j).1| ≤ (l : ℤ) ∧ |(b j).2| ≤ (l : ℤ))

def KingStep (p q : ℤ × ℤ) : Prop := |q.1 - p.1| ≤ 1 ∧ |q.2 - p.2| ≤ 1

/-- The step in bundled form: a set of cells meeting every long chain contains an infinite
injective king path. -/
def H2 : Prop :=
  ∀ G : Set (ℤ × ℤ),
    (∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → ∀ b : ℕ → ℤ × ℤ, IsChain l b → ∃ j : ℕ, j < l ∧ b j ∈ G) →
    ∃ c : ℕ → ℤ × ℤ, Function.Injective c ∧ (∀ n : ℕ, c n ∈ G) ∧
      ∀ n : ℕ, KingStep (c n) (c (n + 1))

/-- A self-avoiding king path of `n` steps from the origin inside `S`. -/
def SAW (S : Set (ℤ × ℤ)) (n : ℕ) (c : ℕ → ℤ × ℤ) : Prop :=
  c 0 = (0, 0) ∧ Set.InjOn c (Set.Iic n) ∧ (∀ j : ℕ, j < n → KingStep (c j) (c (j + 1))) ∧
    ∀ j : ℕ, j ≤ n → c j ∈ S

lemma SAW.mono {S : Set (ℤ × ℤ)} {n n' : ℕ} {c : ℕ → ℤ × ℤ} (h : SAW S n c) (hn : n' ≤ n) :
    SAW S n' c :=
  ⟨h.1, h.2.1.mono (Set.Iic_subset_Iic.mpr hn), fun j hj => h.2.2.1 j (lt_of_lt_of_le hj hn),
    fun j hj => h.2.2.2 j (le_trans hj hn)⟩

/-- The initial segment `c 0 .. c n` extends to self-avoiding king paths of every length. -/
def Ext (S : Set (ℤ × ℤ)) (n : ℕ) (c : ℕ → ℤ × ℤ) : Prop :=
  ∀ N : ℕ, n ≤ N → ∃ c' : ℕ → ℤ × ℤ, SAW S N c' ∧ ∀ j : ℕ, j ≤ n → c' j = c j

noncomputable def kingNbrs (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-1 : ℤ) 1) ×ˢ (Finset.Icc (-1 : ℤ) 1)).image (fun d => (p.1 + d.1, p.2 + d.2))

lemma mem_kingNbrs {p q : ℤ × ℤ} (h : KingStep p q) : q ∈ kingNbrs p := by
  obtain ⟨h1, h2⟩ := h
  rw [abs_le] at h1 h2
  simp only [kingNbrs, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  exact ⟨q.1 - p.1, q.2 - p.2, ⟨⟨h1.1, h1.2⟩, ⟨h2.1, h2.2⟩⟩, by ext <;> simp⟩

lemma ext_step (S : Set (ℤ × ℤ)) (n : ℕ) (c : ℕ → ℤ × ℤ) (h : Ext S n c) :
    ∃ c2 : ℕ → ℤ × ℤ, Ext S (n + 1) c2 ∧ ∀ j : ℕ, j ≤ n → c2 j = c j := by
  by_contra hcon
  have h1 : ∀ v : ℤ × ℤ, ∃ N : ℕ, n + 1 ≤ N ∧
      ∀ c' : ℕ → ℤ × ℤ, SAW S N c' → ¬ ∀ j : ℕ, j ≤ n + 1 → c' j = Function.update c (n + 1) v j := by
    intro v
    by_contra h2
    apply hcon
    refine ⟨Function.update c (n + 1) v, ?_, ?_⟩
    · intro N hN
      by_contra h3
      apply h2
      exact ⟨N, hN, fun c' hc' hag => h3 ⟨c', hc', hag⟩⟩
    · intro j hj
      rw [Function.update_of_ne (by omega)]
  choose Nf hNf using h1
  obtain ⟨c', hc', hag⟩ := h ((kingNbrs (c n)).sup Nf + (n + 1)) (by omega)
  have hv : c' (n + 1) ∈ kingNbrs (c n) := by
    rw [← hag n le_rfl]
    exact mem_kingNbrs (hc'.2.2.1 n (by omega))
  have hle : Nf (c' (n + 1)) ≤ (kingNbrs (c n)).sup Nf + (n + 1) :=
    le_trans (Finset.le_sup hv) (Nat.le_add_right _ _)
  apply (hNf (c' (n + 1))).2 c' (hc'.mono hle)
  intro j hj
  by_cases hjn : j = n + 1
  · subst hjn
    simp
  · rw [Function.update_of_ne hjn]
    exact hag j (by omega)

/-- Koenig's lemma for self-avoiding king paths from the origin. -/
theorem konig (S : Set (ℤ × ℤ)) (h : ∀ n : ℕ, ∃ c : ℕ → ℤ × ℤ, SAW S n c) :
    ∃ c : ℕ → ℤ × ℤ, Function.Injective c ∧ (∀ n : ℕ, KingStep (c n) (c (n + 1))) ∧
      ∀ n : ℕ, c n ∈ S := by
  have h0 : Ext S 0 (fun _ => (0, 0)) := by
    intro N _
    obtain ⟨c', hc'⟩ := h N
    refine ⟨c', hc', fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    exact hc'.1
  choose nxt hnxt using ext_step S
  let F : (n : ℕ) → {c : ℕ → ℤ × ℤ // Ext S n c} := fun n =>
    Nat.rec (motive := fun n => {c : ℕ → ℤ × ℤ // Ext S n c}) ⟨fun _ => (0, 0), h0⟩
      (fun n p => ⟨nxt n p.1 p.2, (hnxt n p.1 p.2).1⟩) n
  have hF : ∀ n j : ℕ, j ≤ n → (F (n + 1)).1 j = (F n).1 j :=
    fun n j hj => (hnxt n (F n).1 (F n).2).2 j hj
  have hagree : ∀ n m j : ℕ, j ≤ n → n ≤ m → (F m).1 j = (F n).1 j := by
    intro n m j hj hnm
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => rw [hF m j (by omega), ih]
  have key : ∀ i j : ℕ, i < j → (F i).1 i ≠ (F j).1 j := by
    intro i j hij heq
    obtain ⟨c', hc', hag⟩ := (F j).2 j le_rfl
    have e1 : c' i = (F i).1 i := by rw [hag i hij.le, hagree i j i le_rfl hij.le]
    have e2 : c' j = (F j).1 j := hag j le_rfl
    have := hc'.2.1 (Set.mem_Iic.mpr hij.le) (Set.mem_Iic.mpr le_rfl) (by rw [e1, e2, heq])
    omega
  refine ⟨fun n => (F n).1 n, ?_, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key i j hlt hij
    · exact key j i hlt hij.symm
  · intro n
    obtain ⟨c', hc', hag⟩ := (F (n + 1)).2 (n + 1) le_rfl
    have e1 : c' n = (F n).1 n := by rw [hag n (by omega), hF n n le_rfl]
    have e2 : c' (n + 1) = (F (n + 1)).1 (n + 1) := hag (n + 1) le_rfl
    have := hc'.2.2.1 n (by omega)
    rw [e1, e2] at this
    exact this
  · intro n
    obtain ⟨c', hc', hag⟩ := (F n).2 n le_rfl
    have := hc'.2.2.2 n le_rfl
    rw [hag n le_rfl] at this
    exact this

/-- The square of cells of sup-norm at most `m`. -/
def Sq (m : ℕ) : Set (ℤ × ℤ) := {p | |p.1| ≤ (m : ℤ) ∧ |p.2| ≤ (m : ℤ)}

lemma Sq_finite (m : ℕ) : (Sq m).Finite :=
  Set.Finite.subset ((Set.finite_Icc (-(m : ℤ)) m).prod (Set.finite_Icc (-(m : ℤ)) m))
    (fun _ hp => ⟨abs_le.mp hp.1, abs_le.mp hp.2⟩)

/-- Planar duality on the square grid (shown below as `boundaryCircuit`): if `S` contains the
square `Sq m` and the king cluster of the origin in `S` is finite (no self-avoiding king path of
some length `n`), then the complement of `S` contains a chain of at least `m` cells. -/
def BoundaryCircuit : Prop :=
  ∀ (S : Set (ℤ × ℤ)) (m : ℕ), Sq m ⊆ S → (∃ n : ℕ, ¬ ∃ c : ℕ → ℤ × ℤ, SAW S n c) →
    ∃ (l : ℕ) (b : ℕ → ℤ × ℤ), m ≤ l ∧ IsChain l b ∧ ∀ j : ℕ, j < l → b j ∉ S

theorem H2_of_boundaryCircuit (hB : BoundaryCircuit) : H2 := by
  intro G hG
  obtain ⟨l₀, hG⟩ := hG
  have hall : ∀ n : ℕ, ∃ c : ℕ → ℤ × ℤ, SAW (G ∪ Sq l₀) n c := by
    by_contra hcon
    rw [not_forall] at hcon
    obtain ⟨l, b, hl, hb, hout⟩ := hB (G ∪ Sq l₀) l₀ Set.subset_union_right hcon
    obtain ⟨j, hj, hjG⟩ := hG l hl b hb
    exact hout j hj (Or.inl hjG)
  obtain ⟨c, hinj, hstep, hmem⟩ := konig _ hall
  have hpre : (c ⁻¹' Sq l₀).Finite := (Sq_finite l₀).preimage hinj.injOn
  obtain ⟨N, hN⟩ := hpre.bddAbove
  refine ⟨fun n => c (n + N + 1), ?_, ?_, ?_⟩
  · intro a b hab
    have := hinj hab
    omega
  · intro n
    rcases hmem (n + N + 1) with h | h
    · exact h
    · exfalso
      have := hN h
      omega
  · intro n
    have := hstep (n + N + 1)
    show KingStep (c (n + N + 1)) (c (n + 1 + N + 1))
    rw [show n + 1 + N + 1 = n + N + 1 + 1 by omega]
    exact this

namespace PlanarDual

/-- Nearest-neighbour step. -/
def NN (p q : ℤ × ℤ) : Prop := |q.1 - p.1| + |q.2 - p.2| = 1

lemma NN.symm {p q : ℤ × ℤ} (h : NN p q) : NN q p := by
  unfold NN at *
  rw [abs_sub_comm p.1 q.1, abs_sub_comm p.2 q.2]
  exact h

lemma nn_right (x y : ℤ) : NN (x, y) (x + 1, y) := by simp [NN]

lemma nn_up (x y : ℤ) : NN (x, y) (x, y + 1) := by simp [NN]

lemma king_symm {p q : ℤ × ℤ} (h : KingStep p q) : KingStep q p := by
  unfold KingStep at *
  rw [abs_sub_comm p.1 q.1, abs_sub_comm p.2 q.2]
  exact h

lemma exists_walk {α : Type*} {R : α → α → Prop} {s e : α} (h : Relation.ReflTransGen R s e) :
    ∃ (l : ℕ) (b : ℕ → α), b 0 = s ∧ b l = e ∧ ∀ j : ℕ, j < l → R (b j) (b (j + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => s, rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | @tail u v _ hr ih =>
    obtain ⟨l, b, h0, hl, hs⟩ := ih
    refine ⟨l + 1, fun k => if k ≤ l then b k else v, ?_, ?_, ?_⟩
    · simp [h0]
    · simp
    · intro j hj
      by_cases hjl : j + 1 ≤ l
      · have h1 : j ≤ l := by omega
        simp only [h1, hjl, if_true]
        exact hs j (by omega)
      · have hj' : j = l := by omega
        subst hj'
        simp only [le_refl, if_true, hjl, if_false]
        rw [hl]
        exact hr

/-- A shortest walk is injective. -/
lemma exists_path {α : Type*} {R : α → α → Prop} {s e : α} (h : Relation.ReflTransGen R s e) :
    ∃ (l : ℕ) (b : ℕ → α), b 0 = s ∧ b l = e ∧ (∀ j : ℕ, j < l → R (b j) (b (j + 1))) ∧
      Set.InjOn b (Set.Iic l) := by
  classical
  have hex : ∃ l : ℕ, ∃ b : ℕ → α, b 0 = s ∧ b l = e ∧ ∀ j : ℕ, j < l → R (b j) (b (j + 1)) :=
    exists_walk h
  have hmin : ∀ l' : ℕ, l' < Nat.find hex →
      ¬ ∃ b : ℕ → α, b 0 = s ∧ b l' = e ∧ ∀ j : ℕ, j < l' → R (b j) (b (j + 1)) :=
    fun l' hl' => Nat.find_min hex hl'
  obtain ⟨b, h0, hl, hs⟩ := Nat.find_spec hex
  generalize Nat.find hex = l at hmin hl hs
  have key : ∀ i j : ℕ, i < j → j ≤ l → b i ≠ b j := by
    intro i j hij hjl heq
    apply hmin (l - (j - i)) (by omega)
    refine ⟨fun k => if k ≤ i then b k else b (k + (j - i)), ?_, ?_, ?_⟩
    · simp [h0]
    · by_cases hc : l - (j - i) ≤ i
      · have h1 : j = l := by omega
        have h2 : l - (j - i) = i := by omega
        simp only [hc, if_true]
        rw [h2, heq, h1, hl]
      · simp only [hc, if_false]
        rw [show l - (j - i) + (j - i) = l by omega, hl]
    · intro k hk
      by_cases hk1 : k + 1 ≤ i
      · have h1 : k ≤ i := by omega
        simp only [h1, hk1, if_true]
        exact hs k (by omega)
      · by_cases hk2 : k ≤ i
        · have hki : k = i := by omega
          subst hki
          simp only [le_refl, if_true, hk1, if_false]
          rw [heq, show k + 1 + (j - k) = j + 1 by omega]
          exact hs j (by omega)
        · simp only [hk2, hk1, if_false]
          rw [show k + 1 + (j - i) = k + (j - i) + 1 by omega]
          exact hs _ (by omega)
  refine ⟨l, b, h0, hl, hs, ?_⟩
  intro i hi j hj hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact key i j h1 hj hij
  · exact key j i h1 hi hij.symm

lemma tele (g : ℕ → ZMod 2) (a : ℕ) :
    ∑ x ∈ Finset.range a, (g x + g (x + 1)) = g 0 + g a := by
  induction a with
  | zero => simp [CharTwo.add_self_eq_zero]
  | succ a ih =>
    rw [Finset.sum_range_succ, ih]
    have h := CharTwo.add_self_eq_zero (g a)
    linear_combination h

open Classical in
/-- Indicator (mod 2) that the side between `p` and `q` separates `A` from `Zs`. -/
noncomputable def act (A Zs : Set (ℤ × ℤ)) (p q : ℤ × ℤ) : ZMod 2 :=
  if (p ∈ A ∧ q ∈ Zs) ∨ (p ∈ Zs ∧ q ∈ A) then 1 else 0

open Classical in
lemma act_comm (A Zs : Set (ℤ × ℤ)) (p q : ℤ × ℤ) : act A Zs p q = act A Zs q p := by
  unfold act
  exact if_congr ⟨fun h => h.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩),
    fun h => h.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)⟩ rfl rfl

open Classical in
lemma corner_prop (a0 a1 a2 a3 z0 z1 z2 z3 : Prop)
    (h0 : z0 → ¬ a0) (h1 : z1 → ¬ a1) (h2 : z2 → ¬ a2) (h3 : z3 → ¬ a3)
    (s01 : (a0 ∨ a1 ∨ a2 ∨ a3) → ¬ a0 → ¬ a1 → (z0 ↔ z1))
    (s12 : (a0 ∨ a1 ∨ a2 ∨ a3) → ¬ a1 → ¬ a2 → (z1 ↔ z2))
    (s23 : (a0 ∨ a1 ∨ a2 ∨ a3) → ¬ a2 → ¬ a3 → (z2 ↔ z3))
    (s30 : (a0 ∨ a1 ∨ a2 ∨ a3) → ¬ a3 → ¬ a0 → (z3 ↔ z0)) :
    (if (a0 ∧ z1) ∨ (z0 ∧ a1) then (1 : ZMod 2) else 0) +
      (if (a1 ∧ z2) ∨ (z1 ∧ a2) then (1 : ZMod 2) else 0) +
      (if (a2 ∧ z3) ∨ (z2 ∧ a3) then (1 : ZMod 2) else 0) +
      (if (a3 ∧ z0) ∨ (z3 ∧ a0) then (1 : ZMod 2) else 0) = 0 := by
  by_cases c0 : a0 <;> by_cases c1 : a1 <;> by_cases c2 : a2 <;> by_cases c3 : a3 <;>
    by_cases d0 : z0 <;> by_cases d1 : z1 <;> by_cases d2 : z2 <;> by_cases d3 : z3 <;>
    simp_all <;> decide

/-- Cells of the box `[1,a] x [lo,hi]` outside `A` that are king-adjacent to `A`. -/
def D (A : Set (ℤ × ℤ)) (a : ℕ) (lo hi : ℤ) : Set (ℤ × ℤ) :=
  {p | 1 ≤ p.1 ∧ p.1 ≤ (a : ℤ) ∧ lo ≤ p.2 ∧ p.2 ≤ hi ∧ p ∉ A ∧ ∃ q ∈ A, KingStep p q}

/-- Cells of `D` joined to the top row by nearest-neighbour paths inside `D`. -/
def Z (A : Set (ℤ × ℤ)) (a : ℕ) (lo hi : ℤ) : Set (ℤ × ℤ) :=
  {p | p ∈ D A a lo hi ∧ ∃ t ∈ D A a lo hi, t.2 = hi ∧
    Relation.ReflTransGen (fun u v => NN u v ∧ v ∈ D A a lo hi) t p}

lemma Z_step {A : Set (ℤ × ℤ)} {a : ℕ} {lo hi : ℤ} {p q : ℤ × ℤ} (hp : p ∈ Z A a lo hi)
    (hq : q ∈ D A a lo hi) (h : NN p q) : q ∈ Z A a lo hi := by
  obtain ⟨_, t, ht, ht2, hr⟩ := hp
  exact ⟨hq, t, ht, ht2, hr.tail ⟨h, hq⟩⟩

def InBlock (x y : ℤ) (p : ℤ × ℤ) : Prop := (p.1 = x ∨ p.1 = x + 1) ∧ (p.2 = y ∨ p.2 = y + 1)

lemma king_block {x y : ℤ} {p q : ℤ × ℤ} (hp : InBlock x y p) (hq : InBlock x y q) :
    KingStep p q := by
  obtain ⟨h1, h2⟩ := hp
  obtain ⟨h3, h4⟩ := hq
  constructor <;> rw [abs_le] <;> constructor <;> omega

lemma inD_block {A : Set (ℤ × ℤ)} {a : ℕ} {lo hi : ℤ} (hwall : ∀ y : ℤ, ((0 : ℤ), y) ∈ A)
    {x y : ℤ} (hx0 : 0 ≤ x) (hxa : x + 1 ≤ (a : ℤ)) (hy : lo ≤ y) (hy' : y + 1 ≤ hi)
    {p q : ℤ × ℤ} (hp : InBlock x y p) (hq : InBlock x y q) (hqA : q ∈ A) (hpA : p ∉ A) :
    p ∈ D A a lo hi := by
  have h1 : p.1 ≠ 0 := by
    intro h0
    apply hpA
    have e : p = (0, p.2) := Prod.ext h0 rfl
    rw [e]
    exact hwall _
  have hk := king_block hp hq
  obtain ⟨h3, h4⟩ := hp
  exact ⟨by omega, by omega, by omega, by omega, hpA, q, hqA, hk⟩

lemma side {A : Set (ℤ × ℤ)} {a : ℕ} {lo hi : ℤ} (hwall : ∀ y : ℤ, ((0 : ℤ), y) ∈ A)
    {x y : ℤ} (hx0 : 0 ≤ x) (hxa : x + 1 ≤ (a : ℤ)) (hy : lo ≤ y) (hy' : y + 1 ≤ hi)
    {p q : ℤ × ℤ} (hp : InBlock x y p) (hq : InBlock x y q) (hnn : NN p q)
    (hany : ∃ r : ℤ × ℤ, InBlock x y r ∧ r ∈ A) (hpA : p ∉ A) (hqA : q ∉ A) :
    (p ∈ Z A a lo hi ↔ q ∈ Z A a lo hi) := by
  obtain ⟨r, hr, hrA⟩ := hany
  have dp := inD_block hwall hx0 hxa hy hy' hp hr hrA hpA
  have dq := inD_block hwall hx0 hxa hy hy' hq hr hrA hqA
  exact ⟨fun h => Z_step h dq hnn, fun h => Z_step h dp hnn.symm⟩

lemma corner {A : Set (ℤ × ℤ)} {a : ℕ} {lo hi : ℤ} (hwall : ∀ y : ℤ, ((0 : ℤ), y) ∈ A)
    (x y : ℤ) (hx0 : 0 ≤ x) (hxa : x + 1 ≤ (a : ℤ)) (hy : lo ≤ y) (hy' : y + 1 ≤ hi) :
    act A (Z A a lo hi) (x, y) (x + 1, y) + act A (Z A a lo hi) (x + 1, y) (x + 1, y + 1) +
      act A (Z A a lo hi) (x + 1, y + 1) (x, y + 1) + act A (Z A a lo hi) (x, y + 1) (x, y) = 0 := by
  have b0 : InBlock x y (x, y) := ⟨Or.inl rfl, Or.inl rfl⟩
  have b1 : InBlock x y (x + 1, y) := ⟨Or.inr rfl, Or.inl rfl⟩
  have b2 : InBlock x y (x + 1, y + 1) := ⟨Or.inr rfl, Or.inr rfl⟩
  have b3 : InBlock x y (x, y + 1) := ⟨Or.inl rfl, Or.inr rfl⟩
  have n01 : NN (x, y) (x + 1, y) := nn_right x y
  have n12 : NN (x + 1, y) (x + 1, y + 1) := nn_up (x + 1) y
  have n23 : NN (x + 1, y + 1) (x, y + 1) := (nn_right x (y + 1)).symm
  have n30 : NN (x, y + 1) (x, y) := (nn_up x y).symm
  have hany : ((x, y) ∈ A ∨ (x + 1, y) ∈ A ∨ (x + 1, y + 1) ∈ A ∨ (x, y + 1) ∈ A) →
      ∃ r : ℤ × ℤ, InBlock x y r ∧ r ∈ A := by
    rintro (h | h | h | h)
    exacts [⟨_, b0, h⟩, ⟨_, b1, h⟩, ⟨_, b2, h⟩, ⟨_, b3, h⟩]
  unfold act
  apply corner_prop
  · exact fun h => h.1.2.2.2.2.1
  · exact fun h => h.1.2.2.2.2.1
  · exact fun h => h.1.2.2.2.2.1
  · exact fun h => h.1.2.2.2.2.1
  · exact fun h => side hwall hx0 hxa hy hy' b0 b1 n01 (hany h)
  · exact fun h => side hwall hx0 hxa hy hy' b1 b2 n12 (hany h)
  · exact fun h => side hwall hx0 hxa hy hy' b2 b3 n23 (hany h)
  · exact fun h => side hwall hx0 hxa hy hy' b3 b0 n30 (hany h)

/-- Number (mod 2) of active vertical sides in row `y`. -/
noncomputable def V (A Zs : Set (ℤ × ℤ)) (a : ℕ) (y : ℤ) : ZMod 2 :=
  ∑ x ∈ Finset.range a, act A Zs ((x : ℤ), y) ((x : ℤ) + 1, y)

lemma act_zero {A Zs : Set (ℤ × ℤ)} {p q : ℤ × ℤ}
    (h : ¬ ((p ∈ A ∧ q ∈ Zs) ∨ (p ∈ Zs ∧ q ∈ A))) : act A Zs p q = 0 := by
  unfold act
  exact if_neg h

lemma V_step {A : Set (ℤ × ℤ)} {a : ℕ} {lo hi : ℤ} (hwall : ∀ y : ℤ, ((0 : ℤ), y) ∈ A)
    (hright : ∀ y : ℤ, ((a : ℤ), y) ∉ A) (y : ℤ) (hy : lo ≤ y) (hy' : y + 1 ≤ hi) :
    V A (Z A a lo hi) a y = V A (Z A a lo hi) a (y + 1) := by
  have hZA : ∀ p : ℤ × ℤ, p ∈ Z A a lo hi → p ∉ A := fun p h => h.1.2.2.2.2.1
  have hsum : ∑ x ∈ Finset.range a,
      (act A (Z A a lo hi) ((x : ℤ), y) ((x : ℤ) + 1, y) +
        act A (Z A a lo hi) ((x : ℤ), y + 1) ((x : ℤ) + 1, y + 1) +
        ((fun x : ℕ => act A (Z A a lo hi) ((x : ℤ), y) ((x : ℤ), y + 1)) x +
          (fun x : ℕ => act A (Z A a lo hi) ((x : ℤ), y) ((x : ℤ), y + 1)) (x + 1))) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_range] at hx
    have c := corner (lo := lo) (hi := hi) hwall (x : ℤ) y (by positivity)
      (by exact_mod_cast hx) hy hy'
    dsimp only
    rw [act_comm A (Z A a lo hi) ((x : ℤ), y + 1) ((x : ℤ) + 1, y + 1),
      act_comm A (Z A a lo hi) ((x : ℤ), y) ((x : ℤ), y + 1)]
    push_cast
    linear_combination c
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, tele] at hsum
  have e0 : act A (Z A a lo hi) (((0 : ℕ) : ℤ), y) (((0 : ℕ) : ℤ), y + 1) = 0 := by
    apply act_zero
    rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact hZA _ h (by simpa using hwall (y + 1))
    · exact hZA _ h (by simpa using hwall y)
  have ea : act A (Z A a lo hi) ((a : ℤ), y) ((a : ℤ), y + 1) = 0 := by
    apply act_zero
    rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact hright _ h
    · exact hright _ h
  simp only [e0, ea] at hsum
  unfold V
  linear_combination hsum - CharTwo.add_self_eq_zero
    (∑ x ∈ Finset.range a, act A (Z A a lo hi) ((x : ℤ), y + 1) ((x : ℤ) + 1, y + 1))

lemma V_top {A : Set (ℤ × ℤ)} {a : ℕ} {lo hi : ℤ} (hwall : ∀ y : ℤ, ((0 : ℤ), y) ∈ A)
    (hright : ∀ y : ℤ, ((a : ℤ), y) ∉ A) (hlh : lo ≤ hi) :
    V A (Z A a lo hi) a hi = 1 := by
  classical
  have hterm : ∀ x ∈ Finset.range a,
      act A (Z A a lo hi) ((x : ℤ), hi) ((x : ℤ) + 1, hi) =
        (fun x : ℕ => if ((x : ℤ), hi) ∈ A then (1 : ZMod 2) else 0) x +
          (fun x : ℕ => if ((x : ℤ), hi) ∈ A then (1 : ZMod 2) else 0) (x + 1) := by
    intro x hx
    rw [Finset.mem_range] at hx
    have hxa : (x : ℤ) + 1 ≤ (a : ℤ) := by exact_mod_cast hx
    have bp : InBlock (x : ℤ) hi ((x : ℤ), hi) := ⟨Or.inl rfl, Or.inl rfl⟩
    have bq : InBlock (x : ℤ) hi ((x : ℤ) + 1, hi) := ⟨Or.inr rfl, Or.inl rfl⟩
    have e1 : (((x : ℤ), hi) ∈ A ∧ ((x : ℤ) + 1, hi) ∈ Z A a lo hi) ↔
        (((x : ℤ), hi) ∈ A ∧ ((x : ℤ) + 1, hi) ∉ A) := by
      constructor
      · exact fun h => ⟨h.1, h.2.1.2.2.2.2.1⟩
      · intro h
        have hD : ((x : ℤ) + 1, hi) ∈ D A a lo hi :=
          ⟨by omega, hxa, hlh, le_rfl, h.2, _, h.1, king_block bq bp⟩
        exact ⟨h.1, hD, _, hD, rfl, Relation.ReflTransGen.refl⟩
    have e2 : (((x : ℤ), hi) ∈ Z A a lo hi ∧ ((x : ℤ) + 1, hi) ∈ A) ↔
        (((x : ℤ), hi) ∉ A ∧ ((x : ℤ) + 1, hi) ∈ A) := by
      constructor
      · exact fun h => ⟨h.1.1.2.2.2.2.1, h.2⟩
      · intro h
        have hx0 : (x : ℤ) ≠ 0 := by
          intro h0
          apply h.1
          rw [h0]
          exact hwall hi
        have hx1 : (1 : ℤ) ≤ (x : ℤ) := by
          have : (0 : ℤ) ≤ (x : ℤ) := by positivity
          omega
        have hD : ((x : ℤ), hi) ∈ D A a lo hi :=
          ⟨hx1, by omega, hlh, le_rfl, h.1, _, h.2, king_block bp bq⟩
        exact ⟨⟨hD, _, hD, rfl, Relation.ReflTransGen.refl⟩, h.2⟩
    unfold act
    rw [if_congr (or_congr e1 e2) rfl rfl]
    push_cast
    by_cases hp : ((x : ℤ), hi) ∈ A <;> by_cases hq : ((x : ℤ) + 1, hi) ∈ A <;>
      simp [hp, hq]
    decide
  unfold V
  rw [Finset.sum_congr rfl hterm, tele]
  simp [hwall hi, hright hi]

lemma crossing {A : Set (ℤ × ℤ)} {a : ℕ} {lo hi : ℤ} (hwall : ∀ y : ℤ, ((0 : ℤ), y) ∈ A)
    (hright : ∀ y : ℤ, ((a : ℤ), y) ∉ A) (hlh : lo ≤ hi) :
    ∃ p ∈ Z A a lo hi, p.2 = lo := by
  have hk : ∀ k : ℕ, lo ≤ hi - (k : ℤ) → V A (Z A a lo hi) a (hi - (k : ℤ)) = 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using V_top hwall hright hlh
    | succ k ih =>
      intro h
      have h1 := V_step (lo := lo) (hi := hi) hwall hright (hi - ((k + 1 : ℕ) : ℤ)) h (by push_cast; omega)
      have e : hi - ((k + 1 : ℕ) : ℤ) + 1 = hi - (k : ℤ) := by push_cast; ring
      rw [h1, e]
      exact ih (by push_cast at h; omega)
  have hlo : V A (Z A a lo hi) a lo = 1 := by
    have h1 := hk (hi - lo).toNat (by rw [Int.toNat_of_nonneg (by omega)]; omega)
    rw [Int.toNat_of_nonneg (by omega), sub_sub_cancel] at h1
    exact h1
  have hne : V A (Z A a lo hi) a lo ≠ 0 := by
    rw [hlo]
    decide
  obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  by_cases hc : ((((x : ℤ), lo) ∈ A ∧ ((x : ℤ) + 1, lo) ∈ Z A a lo hi) ∨
      (((x : ℤ), lo) ∈ Z A a lo hi ∧ ((x : ℤ) + 1, lo) ∈ A))
  · rcases hc with ⟨_, hz⟩ | ⟨hz, _⟩
    · exact ⟨_, hz, rfl⟩
    · exact ⟨_, hz, rfl⟩
  · exact absurd (act_zero hc) hx


lemma nn_cases {p q : ℤ × ℤ} (h : NN p q) :
    (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 - 1 ∧ q.2 = p.2) ∨
      (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨ (q.1 = p.1 ∧ q.2 = p.2 - 1) := by
  unfold NN at h
  rcases abs_cases (q.1 - p.1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases (q.2 - p.2) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> omega

lemma nn_dist {b : ℕ → ℤ × ℤ} {l : ℕ} (hs : ∀ j : ℕ, j < l → NN (b j) (b (j + 1))) :
    ∀ i j : ℕ, i ≤ j → j ≤ l →
      |(b j).1 - (b i).1| ≤ ((j - i : ℕ) : ℤ) ∧ |(b j).2 - (b i).2| ≤ ((j - i : ℕ) : ℤ) := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base =>
    intro _
    simp
  | succ j hij ih =>
    intro hj
    obtain ⟨i1, i2⟩ := ih (by omega)
    have hn := nn_cases (hs j (by omega))
    have e : ((j + 1 - i : ℕ) : ℤ) = ((j - i : ℕ) : ℤ) + 1 := by omega
    rw [e]
    simp only [abs_le] at i1 i2 ⊢
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega

lemma mem_Sq {m : ℕ} {x y : ℤ} (hx : -(m : ℤ) ≤ x ∧ x ≤ m) (hy : -(m : ℤ) ≤ y ∧ y ≤ m) :
    (x, y) ∈ Sq m := ⟨abs_le.mpr hx, abs_le.mpr hy⟩

lemma king_of {p q : ℤ × ℤ} (h1 : -1 ≤ q.1 - p.1 ∧ q.1 - p.1 ≤ 1)
    (h2 : -1 ≤ q.2 - p.2 ∧ q.2 - p.2 ≤ 1) : KingStep p q := ⟨abs_le.mpr h1, abs_le.mpr h2⟩

/-- King cluster of the origin in `S`. -/
def Clu (S : Set (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  {p | Relation.ReflTransGen (fun u v => KingStep u v ∧ v ∈ S) (0, 0) p}

lemma clu_step {S : Set (ℤ × ℤ)} {p q : ℤ × ℤ} (hp : p ∈ Clu S) (hk : KingStep p q)
    (hq : q ∈ S) : q ∈ Clu S :=
  Relation.ReflTransGen.tail hp ⟨hk, hq⟩

lemma clu_bound {S : Set (ℤ × ℤ)} {n : ℕ} (h0 : ((0 : ℤ), (0 : ℤ)) ∈ S)
    (hn : ¬ ∃ c : ℕ → ℤ × ℤ, SAW S n c) {p : ℤ × ℤ} (hp : p ∈ Clu S) :
    |p.1| ≤ (n : ℤ) ∧ |p.2| ≤ (n : ℤ) := by
  obtain ⟨l, b, hb0, hbl, hs, hinj⟩ := exists_path hp
  have hln : l < n := by
    by_contra hcon
    apply hn
    refine ⟨b, hb0, hinj.mono (Set.Iic_subset_Iic.mpr (by omega)),
      fun j hj => (hs j (by omega)).1, ?_⟩
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hjp
    · rw [hb0]
      exact h0
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      exact (hs j' (by omega)).2
  have hb : ∀ j : ℕ, j ≤ l → |(b j).1| ≤ (j : ℤ) ∧ |(b j).2| ≤ (j : ℤ) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [hb0]
      simp
    | succ j ih =>
      intro hj
      obtain ⟨i1, i2⟩ := ih (by omega)
      obtain ⟨k1, k2⟩ := (hs j (by omega)).1
      simp only [abs_le] at i1 i2 k1 k2 ⊢
      push_cast
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  have h1 := hb l le_rfl
  rw [hbl] at h1
  obtain ⟨i1, i2⟩ := h1
  simp only [abs_le] at i1 i2 ⊢
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega

lemma col2 {S : Set (ℤ × ℤ)} {m : ℕ} (hSq : Sq m ⊆ S) (hm : 2 ≤ m) :
    ∀ y : ℤ, |y| ≤ (m : ℤ) → ((2 : ℤ), y) ∈ Clu S := by
  have h1 : ((1 : ℤ), (0 : ℤ)) ∈ Clu S :=
    clu_step Relation.ReflTransGen.refl (king_of (by dsimp only; omega) (by dsimp only; omega))
      (hSq (mem_Sq (by omega) (by omega)))
  have h2 : ((2 : ℤ), (0 : ℤ)) ∈ Clu S :=
    clu_step h1 (king_of (by dsimp only; omega) (by dsimp only; omega))
      (hSq (mem_Sq (by omega) (by omega)))
  have key : ∀ k : ℕ, k ≤ m → ((2 : ℤ), (k : ℤ)) ∈ Clu S ∧ ((2 : ℤ), -(k : ℤ)) ∈ Clu S := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using h2
    | succ k ih =>
      intro hk
      obtain ⟨i1, i2⟩ := ih (by omega)
      constructor
      · exact clu_step i1 (king_of (by dsimp only; omega) (by dsimp only; omega))
          (hSq (mem_Sq (by omega) (by omega)))
      · exact clu_step i2 (king_of (by dsimp only; omega) (by dsimp only; omega))
          (hSq (mem_Sq (by omega) (by omega)))
  intro y hy
  rw [abs_le] at hy
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg y
  · exact (key k (by omega)).1
  · exact (key k (by omega)).2

/-- The part of `D` with `x ≥ 2`. -/
def T (A : Set (ℤ × ℤ)) (a : ℕ) (lo hi : ℤ) : Set (ℤ × ℤ) := {q | q ∈ D A a lo hi ∧ 2 ≤ q.1}

/-- Cells of `T` joined inside `T` to a cell `(2, y)` with `y > 0`. -/
def U (A : Set (ℤ × ℤ)) (a : ℕ) (lo hi : ℤ) : Set (ℤ × ℤ) :=
  {v | ∃ s ∈ T A a lo hi, s.1 = 2 ∧ 0 < s.2 ∧
    Relation.ReflTransGen (fun u w => NN u w ∧ w ∈ T A a lo hi) s v}

lemma U_sub_T {A : Set (ℤ × ℤ)} {a : ℕ} {lo hi : ℤ} {v : ℤ × ℤ} (hv : v ∈ U A a lo hi) :
    v ∈ T A a lo hi := by
  obtain ⟨s, hsT, _, _, hr⟩ := hv
  cases hr with
  | refl => exact hsT
  | tail _ h => exact h.2

lemma cut {A : Set (ℤ × ℤ)} {a : ℕ} {lo hi : ℤ}
    (col1 : ∀ v : ℤ × ℤ, v ∈ D A a lo hi → v.1 = 1 → v.2 ≠ 0)
    {t : ℤ × ℤ} (ht1 : t.1 = 1) (ht2 : 0 < t.2) {v : ℤ × ℤ}
    (hv : Relation.ReflTransGen (fun u w => NN u w ∧ w ∈ D A a lo hi) t v) :
    (∃ w ∈ U A a lo hi, w.1 = 2 ∧ w.2 < 0) ∨ (v.1 = 1 ∧ 0 < v.2) ∨ v ∈ U A a lo hi := by
  induction hv with
  | refl => exact Or.inr (Or.inl ⟨ht1, ht2⟩)
  | @tail u v _ huv ih =>
    obtain ⟨hnn, hvD⟩ := huv
    have hv1 := hvD.1
    have hc := nn_cases hnn
    rcases ih with h | ⟨hu1, hu2⟩ | huU
    · exact Or.inl h
    · by_cases hv2 : 2 ≤ v.1
      · refine Or.inr (Or.inr ⟨v, ⟨hvD, hv2⟩, by omega, by omega, Relation.ReflTransGen.refl⟩)
      · have hv1' : v.1 = 1 := by omega
        have hne := col1 v hvD hv1'
        exact Or.inr (Or.inl ⟨hv1', by omega⟩)
    · have huT := (U_sub_T huU).2
      by_cases hv2 : 2 ≤ v.1
      · obtain ⟨s, hsT, hs1, hs2, hr⟩ := huU
        exact Or.inr (Or.inr ⟨s, hsT, hs1, hs2, hr.tail ⟨hnn, hvD, hv2⟩⟩)
      · have hv1' : v.1 = 1 := by omega
        have hne := col1 v hvD hv1'
        rcases lt_trichotomy u.2 0 with h | h | h
        · exact Or.inl ⟨u, huU, by omega, h⟩
        · omega
        · exact Or.inr (Or.inl ⟨hv1', by omega⟩)

/-- The wall `x = 0` together with the king cluster of the origin. -/
def WallClu (S : Set (ℤ × ℤ)) : Set (ℤ × ℤ) := {p | p.1 = 0 ∨ p ∈ Clu S}

end PlanarDual

open PlanarDual in
theorem boundaryCircuit : BoundaryCircuit := by
  intro S m hSq hfin
  obtain ⟨n, hn⟩ := hfin
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨0, fun _ => (0, 0), le_rfl, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i hi
      simp at hi
    · intro j hj
      omega
    · intro j hj
      omega
    · intro j hj
      omega
  have h00 : ((0 : ℤ), (0 : ℤ)) ∈ S := hSq (mem_Sq (by omega) (by omega))
  have hC10 : ((1 : ℤ), (0 : ℤ)) ∈ Clu S :=
    clu_step Relation.ReflTransGen.refl (king_of (by dsimp only; omega) (by dsimp only; omega))
      (hSq (mem_Sq (by omega) (by omega)))
  have hCS : ∀ p ∈ Clu S, |p.1| ≤ (n : ℤ) ∧ |p.2| ≤ (n : ℤ) := fun p hp => clu_bound h00 hn hp
  have hwall : ∀ y : ℤ, ((0 : ℤ), y) ∈ WallClu S := fun y => Or.inl rfl
  have hright : ∀ y : ℤ, (((n + 2 : ℕ) : ℤ), y) ∉ WallClu S := by
    rintro y (h | h)
    · have h' : ((n + 2 : ℕ) : ℤ) = 0 := h
      omega
    · have h1 := (hCS _ h).1
      simp only [abs_le] at h1
      omega
  obtain ⟨p, hpZ, hp2⟩ := crossing (a := n + 2) (lo := -((n : ℤ) + 2)) (hi := (n : ℤ) + 2)
    hwall hright (by omega)
  have F1 : ∀ q ∈ D (WallClu S) (n + 2) (-((n : ℤ) + 2)) ((n : ℤ) + 2), 2 ≤ q.1 →
      q ∉ S ∧ |q.2| ≤ (n : ℤ) + 1 := by
    intro q hq hq2
    obtain ⟨_, _, _, _, hqA, r, hrA, hk⟩ := hq
    have hk1 := hk.1
    have hk2 := hk.2
    rw [abs_le] at hk1 hk2
    have hrC : r ∈ Clu S := by
      rcases hrA with h | h
      · omega
      · exact h
    constructor
    · intro hqS
      exact hqA (Or.inr (clu_step hrC (king_symm hk) hqS))
    · have h1 := (hCS r hrC).2
      rw [abs_le] at h1 ⊢
      constructor <;> omega
  have col1 : ∀ v : ℤ × ℤ, v ∈ D (WallClu S) (n + 2) (-((n : ℤ) + 2)) ((n : ℤ) + 2) →
      v.1 = 1 → v.2 ≠ 0 := by
    intro v hv h1 h2
    apply hv.2.2.2.2.1
    have e : v = (1, 0) := Prod.ext h1 h2
    rw [e]
    exact Or.inr hC10
  obtain ⟨hpD, t, htD, ht2, hrt⟩ := hpZ
  have ht1 : t.1 = 1 := by
    by_contra hne
    have h1 := htD.1
    have h2 := (F1 t htD (by omega)).2
    rw [abs_le] at h2
    omega
  rcases cut col1 ht1 (by omega) hrt with ⟨w, hwU, hw1, hw2⟩ | ⟨_, hpos⟩ | hpU
  swap
  · omega
  swap
  · have h1 := U_sub_T hpU
    have h2 := (F1 p h1.1 h1.2).2
    rw [abs_le] at h2
    omega
  have hwT := U_sub_T hwU
  obtain ⟨s, hsT, hs1, hs2, hr⟩ := hwU
  obtain ⟨l, b, hb0, hbl, hstep, hinj⟩ := exists_path hr
  have hbT : ∀ j : ℕ, j ≤ l → b j ∈ T (WallClu S) (n + 2) (-((n : ℤ) + 2)) ((n : ℤ) + 2) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hjp
    · rw [hb0]
      exact hsT
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      exact (hstep j' (by omega)).2
  have dist := nn_dist (fun j hj => (hstep j hj).1)
  have d0l := (dist 0 l (Nat.zero_le l) le_rfl).2
  rw [hb0, hbl, abs_le] at d0l
  have hl2 : 2 ≤ l := by omega
  have hml : m ≤ l + 1 := by
    by_cases hm2 : 2 ≤ m
    · have hsA := hsT.1.2.2.2.2.1
      have hwA := hwT.1.2.2.2.2.1
      have c2 := col2 hSq hm2
      have e1 : m < s.2 := by
        by_contra hcon
        apply hsA
        have e : s = (2, s.2) := Prod.ext hs1 rfl
        rw [e]
        exact Or.inr (c2 s.2 (abs_le.mpr ⟨by omega, by omega⟩))
      have e2 : w.2 < -(m : ℤ) := by
        by_contra hcon
        apply hwA
        have e : w = (2, w.2) := Prod.ext hw1 rfl
        rw [e]
        exact Or.inr (c2 w.2 (abs_le.mpr ⟨by omega, by omega⟩))
      omega
    · omega
  refine ⟨l + 1, b, hml, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i hi j hj h
    exact hinj (Set.mem_Iic.mpr (by have := Set.mem_Iio.mp hi; omega))
      (Set.mem_Iic.mpr (by have := Set.mem_Iio.mp hj; omega)) h
  · intro j hj
    exact (hstep j (by omega)).1
  · intro j hj
    have hx := (hbT j (by omega)).2
    obtain ⟨a1, a2⟩ := dist 0 j (Nat.zero_le j) (by omega)
    obtain ⟨c1, c2⟩ := dist j l (by omega) le_rfl
    rw [hb0] at a1 a2
    rw [hbl] at c1 c2
    simp only [abs_le] at a1 a2 c1 c2 ⊢
    push_cast
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  · intro j hj
    exact (F1 (b j) (hbT j (by omega)).1 (hbT j (by omega)).2).1

/-- The step in bundled form. -/
theorem H2_proved : H2 := H2_of_boundaryCircuit boundaryCircuit

/-- The step in its literal (curried) form. -/
theorem H2_R1_literal :
    ∀ G : Set (ℤ × ℤ),
      (∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → ∀ b : ℕ → ℤ × ℤ,
        Set.InjOn b (Set.Iio l) →
        (∀ j : ℕ, j + 1 < l → |(b (j + 1)).1 - (b j).1| + |(b (j + 1)).2 - (b j).2| = 1) →
        (∀ j : ℕ, j < l → |(b j).1| ≤ (l : ℤ) ∧ |(b j).2| ≤ (l : ℤ)) →
        ∃ j : ℕ, j < l ∧ b j ∈ G) →
      ∃ c : ℕ → ℤ × ℤ, Function.Injective c ∧ (∀ n : ℕ, c n ∈ G) ∧
        ∀ n : ℕ, |(c (n + 1)).1 - (c n).1| ≤ 1 ∧ |(c (n + 1)).2 - (c n).2| ≤ 1 := by
  intro G hG
  obtain ⟨l₀, hl₀⟩ := hG
  exact H2_proved G ⟨l₀, fun l hl b hb => hl₀ l hl b hb.1 hb.2.1 hb.2.2⟩

end MoatDual

-- ===== Part 7: the target =====

theorem OMA.solution : type_of% @OMA.S_mo_319175.main := by
  exact OMA.R_mo_319175_R1.main
    (OMA.R_mo_319175_R1_H1_R1.main MoatSmall.small_primes MoatLarge.large_primes
      (OMA.R_mo_319175_R1_H1_R1_H3_R1.main OMACombCase1.mo_319175_R1_H1_R1_H3_case1Proof
        OMACombCase2.mo_319175_R1_H1_R1_H3_case2Proof))
    MoatDual.H2_R1_literal
