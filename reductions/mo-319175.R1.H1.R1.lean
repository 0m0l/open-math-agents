import OMAReductions.R_mo_319175_R1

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
