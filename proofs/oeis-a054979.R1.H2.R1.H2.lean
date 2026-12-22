import OMAReductions.R_oeis_a054979_R1_H2_R1
import Mathlib

-- No odd e-perfect number (Straus and Subbarao). For odd k = prod p ^ a_p with sigmaE k = 2 k,
-- the local factors S(p, a) = sum over b dividing a of p ^ b multiply to 2 k, so exactly one of
-- them (at p0) is even; every other exponent is then not 2, since S(p, 2) = p (p + 1) is even.
-- Local ratios: S(p, a) / p ^ a <= p / (p - 1) always, and <= 1 + 1 / (p (p - 1)) when a is not 2.
-- The product of 1 + 1 / (p (p - 1)) over odd p >= s + 2 telescopes against g(x) = 2x / (2x + 1)
-- to at most 1 / g(s). If p0 = 3: 2 <= 3/2 * 7/6 < 2; otherwise 2 <= 5/4 * 3/2 < 2.

namespace OddEPerfect

open Finset

/-- The local factor of the exponential divisor sum. -/
def S (p a : ℕ) : ℕ := ∑ b ∈ a.divisors, p ^ b

/-- Upper bound for the local ratio when the exponent is not two. -/
noncomputable def f (x : ℕ) : ℚ := ((x : ℚ) ^ 2 - x + 1) / ((x : ℚ) * ((x : ℚ) - 1))

/-- Telescoping weight. -/
noncomputable def g (x : ℕ) : ℚ := 2 * (x : ℚ) / (2 * (x : ℚ) + 1)

lemma S_two (p : ℕ) : S p 2 = p + p ^ 2 := by
  simp [S, Nat.Prime.divisors Nat.prime_two]

lemma divisors_sub_range (a : ℕ) : a.divisors ⊆ range (a + 1) := by
  intro b hb
  rw [mem_range]
  have := Nat.divisor_le hb
  omega

lemma divisors_sub_ne_two (a : ℕ) (ha : a ≠ 2) : a.divisors ⊆ insert a (range (a - 1)) := by
  intro b hb
  rw [Nat.mem_divisors] at hb
  obtain ⟨⟨c, hc⟩, ha0⟩ := hb
  rw [mem_insert, mem_range]
  rcases Nat.lt_or_ge c 2 with h | h
  · interval_cases c
    · simp at hc; omega
    · left; simp [hc]
  · right
    have hb1 : 1 ≤ b := by
      rcases Nat.eq_zero_or_pos b with h0 | h0
      · subst h0; simp at hc; omega
      · exact h0
    have h2 : 2 * b ≤ a := by rw [hc]; nlinarith
    omega

lemma S_cast (p a : ℕ) : (S p a : ℚ) = ∑ b ∈ a.divisors, (p : ℚ) ^ b := by
  simp [S]

lemma bound_gen (p a : ℕ) (hp : 2 ≤ p) :
    (S p a : ℚ) * ((p : ℚ) - 1) ≤ (p : ℚ) ^ (a + 1) := by
  have hx : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have h1 : (S p a : ℚ) ≤ ∑ b ∈ range (a + 1), (p : ℚ) ^ b := by
    rw [S_cast]
    exact sum_le_sum_of_subset_of_nonneg (divisors_sub_range a)
      (fun i _ _ => by positivity)
  have h2 := geom_sum_mul (p : ℚ) (a + 1)
  have h3 : 0 ≤ (p : ℚ) - 1 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right h1 h3]

lemma bound_ne_two (p a : ℕ) (hp : 2 ≤ p) (ha1 : 1 ≤ a) (ha : a ≠ 2) :
    (S p a : ℚ) * ((p : ℚ) * ((p : ℚ) - 1)) ≤ (p : ℚ) ^ a * ((p : ℚ) ^ 2 - p + 1) := by
  have hx : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hnot : a ∉ range (a - 1) := by simp
  have h1 : (S p a : ℚ) ≤ (p : ℚ) ^ a + ∑ b ∈ range (a - 1), (p : ℚ) ^ b := by
    rw [S_cast, ← sum_insert hnot]
    exact sum_le_sum_of_subset_of_nonneg (divisors_sub_ne_two a ha)
      (fun i _ _ => by positivity)
  have h2 := geom_sum_mul (p : ℚ) (a - 1)
  have h4 : (p : ℚ) * (p : ℚ) ^ (a - 1) = (p : ℚ) ^ a := by
    rw [← pow_succ']; congr 1; omega
  have h3 : 0 ≤ (p : ℚ) * ((p : ℚ) - 1) := by nlinarith
  have h5 : 0 ≤ (p : ℚ) ^ a := by positivity
  have h6 := mul_le_mul_of_nonneg_right h1 h3
  nlinarith

lemma g_pos (x : ℕ) (hx : 1 ≤ x) : 0 < g x := by
  have : (1 : ℚ) ≤ x := by exact_mod_cast hx
  unfold g; positivity

lemma g_le_one (x : ℕ) : g x ≤ 1 := by
  unfold g
  rw [div_le_one (by positivity)]
  linarith

lemma g_mono {x y : ℕ} (h : x ≤ y) : g x ≤ g y := by
  unfold g
  have hxy : (x : ℚ) ≤ y := by exact_mod_cast h
  have hx0 : (0 : ℚ) ≤ x := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma f_nonneg (x : ℕ) (hx : 2 ≤ x) : 0 ≤ f x := by
  have : (2 : ℚ) ≤ x := by exact_mod_cast hx
  unfold f
  apply div_nonneg <;> nlinarith

lemma key (M : ℕ) (hM : 3 ≤ M) : f M * g (M - 2) ≤ g M := by
  have hm : (3 : ℚ) ≤ M := by exact_mod_cast hM
  unfold f g
  rw [Nat.cast_sub (by omega)]
  push_cast
  rw [div_mul_div_comm, div_le_div_iff₀ (by
    apply mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by positivity)]
  nlinarith [sq_nonneg ((M : ℚ)), mul_pos (by linarith : (0 : ℚ) < M) (by linarith : (0 : ℚ) < M)]

lemma tele (s : ℕ) (hs : 1 ≤ s) (T : Finset ℕ) :
    (∀ p ∈ T, Odd p ∧ s + 2 ≤ p) → ∀ x : ℕ, s ≤ x → (∀ p ∈ T, p ≤ x) →
      ∏ p ∈ T, f p ≤ g x / g s := by
  induction T using Finset.induction_on_max with
  | empty =>
    intro _ x hx _
    rw [prod_empty, le_div_iff₀ (g_pos s hs), one_mul]
    exact g_mono hx
  | insert M T hlt ih =>
    intro hT x hx hTx
    have hMT : M ∉ T := fun h => lt_irrefl M (hlt M h)
    rw [prod_insert hMT]
    have hM := hT M (mem_insert_self M T)
    obtain ⟨⟨i, hi⟩, hM2⟩ := hM
    have hrest : ∀ p ∈ T, p ≤ M - 2 := by
      intro p hp
      obtain ⟨⟨j, hj⟩, _⟩ := hT p (mem_insert_of_mem hp)
      have := hlt p hp
      omega
    have ih' := ih (fun p hp => hT p (mem_insert_of_mem hp)) (M - 2) (by omega) hrest
    have hf := f_nonneg M (by omega)
    have hgs := g_pos s hs
    calc f M * ∏ p ∈ T, f p ≤ f M * (g (M - 2) / g s) := mul_le_mul_of_nonneg_left ih' hf
      _ = (f M * g (M - 2)) / g s := by ring
      _ ≤ g M / g s := div_le_div_of_nonneg_right (key M (by omega)) hgs.le
      _ ≤ g x / g s := div_le_div_of_nonneg_right (g_mono (hTx M (mem_insert_self M T))) hgs.le

lemma tele' (s : ℕ) (hs : 1 ≤ s) (T : Finset ℕ) (hT : ∀ p ∈ T, Odd p ∧ s + 2 ≤ p)
    (x : ℕ) (hx : s ≤ x) (hTx : ∀ p ∈ T, p ≤ x) : ∏ p ∈ T, f p ≤ 1 / g s :=
  (tele s hs T hT x hx hTx).trans (div_le_div_of_nonneg_right (g_le_one x) (g_pos s hs).le)

theorem no_odd (k : ℕ) (hk : OMA.S_oeis_a054979.IsEPerfect k) : Even k := by
  obtain ⟨hk0, hk⟩ := hk
  by_contra hev
  have hodd : Odd k := Nat.not_even_iff_odd.mp hev
  set P := k.primeFactors with hPdef
  have hkS : ∏ p ∈ P, S p (k.factorization p) = 2 * k := hk
  have hPodd : ∀ p ∈ P, Odd p ∧ 3 ≤ p ∧ p ≤ k := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have ho : Odd p := hodd.of_dvd_nat hpd
    have h2 := hpp.two_le
    obtain ⟨i, hi⟩ := ho
    refine ⟨⟨i, hi⟩, by omega, Nat.le_of_dvd hk0 hpd⟩
  have he1 : ∀ p ∈ P, 1 ≤ k.factorization p := by
    intro p hp
    have : p ∈ k.factorization.support := by rw [Nat.support_factorization]; exact hp
    rw [Finsupp.mem_support_iff] at this
    omega
  -- some local factor is even
  have h2dvd : 2 ∣ ∏ p ∈ P, S p (k.factorization p) := by rw [hkS]; exact dvd_mul_right 2 k
  obtain ⟨p0, hp0P, hp0⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h2dvd
  -- all other local factors are odd
  have hother : ∀ p ∈ P.erase p0, ¬ 2 ∣ S p (k.factorization p) := by
    intro p hp h2
    have hdiv : 2 * 2 ∣ ∏ q ∈ P, S q (k.factorization q) := by
      rw [← mul_prod_erase P _ hp0P]
      exact mul_dvd_mul hp0 (h2.trans (dvd_prod_of_mem _ hp))
    rw [hkS] at hdiv
    obtain ⟨c, hc⟩ := hdiv
    obtain ⟨i, hi⟩ := hodd
    omega
  have hne2 : ∀ p ∈ P.erase p0, k.factorization p ≠ 2 := by
    intro p hp h
    apply hother p hp
    rw [h, S_two, show p + p ^ 2 = p * (p + 1) by ring]
    exact (Nat.even_mul_succ_self p).two_dvd
  -- the ratio identity
  have hkprod : (k : ℚ) = ∏ p ∈ P, (p : ℚ) ^ (k.factorization p) := by
    have h := Nat.prod_factorization_pow_eq_self hk0.ne'
    rw [Finsupp.prod, Nat.support_factorization] at h
    conv_lhs => rw [← h]
    push_cast
    rfl
  have hSprod : (2 : ℚ) * k = ∏ p ∈ P, (S p (k.factorization p) : ℚ) := by
    exact_mod_cast hkS.symm
  have hkpos : (0 : ℚ) < k := by exact_mod_cast hk0
  set r : ℕ → ℚ := fun p => (S p (k.factorization p) : ℚ) / (p : ℚ) ^ (k.factorization p)
    with hr
  have hrprod : ∏ p ∈ P, r p = 2 := by
    rw [hr, prod_div_distrib, ← hSprod, ← hkprod]
    field_simp
  have hrnn : ∀ p ∈ P, 0 ≤ r p := fun p _ => by rw [hr]; positivity
  have hrf : ∀ p ∈ P.erase p0, r p ≤ f p := by
    intro p hp
    have hpP := mem_of_mem_erase hp
    obtain ⟨_, h3, _⟩ := hPodd p hpP
    have h3' : (3 : ℚ) ≤ p := by exact_mod_cast h3
    have hb := bound_ne_two p (k.factorization p) (by omega) (he1 p hpP) (hne2 p hp)
    rw [hr, f]
    dsimp only
    rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
    linarith
  have hr0 : r p0 ≤ (p0 : ℚ) / ((p0 : ℚ) - 1) := by
    obtain ⟨_, h3, _⟩ := hPodd p0 hp0P
    have h3' : (3 : ℚ) ≤ p0 := by exact_mod_cast h3
    have hb := bound_gen p0 (k.factorization p0) (by omega)
    rw [hr]
    dsimp only
    rw [div_le_div_iff₀ (by positivity) (by linarith), pow_succ] at *
    linarith
  have hsplit : r p0 * ∏ p ∈ P.erase p0, r p = 2 := by
    rw [mul_prod_erase P r hp0P, hrprod]
  have hle : ∏ p ∈ P.erase p0, r p ≤ ∏ p ∈ P.erase p0, f p :=
    prod_le_prod (fun p hp => hrnn p (mem_of_mem_erase hp)) hrf
  have hr0nn := hrnn p0 hp0P
  have hfnn : 0 ≤ ∏ p ∈ P.erase p0, f p :=
    prod_nonneg (fun p hp => f_nonneg p (by have := (hPodd p (mem_of_mem_erase hp)).2.1; omega))
  obtain ⟨_, hp03, hp0k⟩ := hPodd p0 hp0P
  by_cases h3 : p0 = 3
  · -- the even factor sits at 3: the remaining primes are at least 5
    have hT : ∀ p ∈ P.erase p0, Odd p ∧ 3 + 2 ≤ p := by
      intro p hp
      have hne := ne_of_mem_erase hp
      obtain ⟨⟨i, hi⟩, h3p, _⟩ := hPodd p (mem_of_mem_erase hp)
      refine ⟨⟨i, hi⟩, ?_⟩
      omega
    have hB := tele' 3 (by norm_num) (P.erase p0) hT k (by omega)
      (fun p hp => (hPodd p (mem_of_mem_erase hp)).2.2)
    have hg3 : (1 : ℚ) / g 3 = 7 / 6 := by unfold g; norm_num
    rw [hg3] at hB
    have hr0' : r p0 ≤ 3 / 2 := by
      rw [h3] at hr0 ⊢; norm_num at hr0; linarith
    nlinarith [mul_le_mul hr0' (hle.trans hB) (prod_nonneg
      (fun p hp => hrnn p (mem_of_mem_erase hp))) (by norm_num : (0 : ℚ) ≤ 3 / 2)]
  · have hp05 : 5 ≤ p0 := by
      obtain ⟨⟨i, hi⟩, _, _⟩ := hPodd p0 hp0P
      omega
    have hT : ∀ p ∈ P.erase p0, Odd p ∧ 1 + 2 ≤ p := by
      intro p hp
      obtain ⟨ho, h3p, _⟩ := hPodd p (mem_of_mem_erase hp)
      exact ⟨ho, by omega⟩
    have hB := tele' 1 (by norm_num) (P.erase p0) hT k (by omega)
      (fun p hp => (hPodd p (mem_of_mem_erase hp)).2.2)
    have hg1 : (1 : ℚ) / g 1 = 3 / 2 := by unfold g; norm_num
    rw [hg1] at hB
    have h5 : (5 : ℚ) ≤ p0 := by exact_mod_cast hp05
    have hr0' : r p0 ≤ 5 / 4 := by
      refine hr0.trans ?_
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    nlinarith [mul_le_mul hr0' (hle.trans hB) (prod_nonneg
      (fun p hp => hrnn p (mem_of_mem_erase hp))) (by norm_num : (0 : ℚ) ≤ 5 / 4)]

end OddEPerfect

theorem OMA.solution : OMA.R_oeis_a054979_R1_H2_R1.H2 := by
  intro k hk
  exact OddEPerfect.no_odd k hk
