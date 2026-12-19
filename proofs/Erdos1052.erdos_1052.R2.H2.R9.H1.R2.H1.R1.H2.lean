import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1
import Mathlib

/-!
Step Erdos1052.erdos_1052.R2.H2.R9.H1.R2.H1.R1.H2 (credit: @lennyRug).
Induction on the length bound `B`.  If `C ≤ D` there is no solution.  Otherwise, for `a > D` the
required ratio is at least `1 + 1/(4D)`, which bounds the least element `p` of `S` by `4 D 2^B`;
removing `p` gives a solution of the same shape for `(C p, D (1 + p), B - 1)`.
-/

namespace OMA.FinRatio

/-- `(1 + 1/p)^n ≤ 1 + (2^n - 1)/p`, cleared of denominators. -/
lemma pow_bound (p n : ℕ) (hp : 0 < p) : (1 + p) ^ n * p + p ^ n ≤ p ^ n * (p + 2 ^ n) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨t, ht⟩ : ∃ t, 2 ^ n = t + 1 :=
      ⟨2 ^ n - 1, by have := Nat.one_le_two_pow (n := n); omega⟩
    simp only [pow_succ]
    rw [ht] at ih ⊢
    generalize (1 + (s + 1)) ^ n = A at *
    generalize (s + 1) ^ n = X at *
    have h1 := Nat.mul_le_mul_left (s + 2) ih
    nlinarith [h1, Nat.zero_le (X * s * t)]

lemma base_eq (a C D : ℕ) (hD : 0 < D) (h : (2 ^ a + 1) * D = 2 ^ a * C) : a ≤ D := by
  by_contra hlt
  push_neg at hlt
  have h2 : D < 2 ^ a := lt_trans hlt Nat.lt_two_pow_self
  have hd : 2 ^ a ∣ D := by
    have : 2 ^ a ∣ 2 ^ a * D + D := ⟨C, by linarith⟩
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).1 this
  exact absurd (Nat.le_of_dvd hD hd) (by omega)

/-- The exponents admitting a solution with at most `B` factors. -/
def sol (C D B : ℕ) : Set ℕ :=
  {a : ℕ | ∃ S : Finset ℕ, S.card ≤ B ∧ (∀ p ∈ S, 0 < p) ∧
    (2 ^ a + 1) * D * (∏ p ∈ S, (1 + p)) = (2 ^ a * C) * ∏ p ∈ S, p}

lemma key_bound (a C D : ℕ) (S : Finset ℕ) (p n : ℕ) (hD : 0 < D) (hCD : D < C) (ha : D < a)
    (hS : ∀ q ∈ S, 0 < q) (hp0 : 0 < p) (hmin : ∀ q ∈ S, p ≤ q) (hn : S.card = n)
    (h : (2 ^ a + 1) * D * (∏ q ∈ S, (1 + q)) = (2 ^ a * C) * ∏ q ∈ S, q) :
    p ≤ 4 * D * 2 ^ n := by
  have hprod : (∏ q ∈ S, (1 + q)) * p ^ n ≤ (1 + p) ^ n * ∏ q ∈ S, q := by
    rw [← hn, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun q hq => by nlinarith [hmin q hq])
  have hQ : 0 < ∏ q ∈ S, q := Finset.prod_pos hS
  have h2a : 2 * D + 2 ≤ 2 ^ a := by
    have h1 : 2 ^ (D + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    have h3 : D < 2 ^ D := Nat.lt_two_pow_self
    rw [pow_succ] at h1
    omega
  have s1 : 2 ^ a * C * p ^ n ≤ (2 ^ a + 1) * D * (1 + p) ^ n := by
    have : (2 ^ a * C * p ^ n) * ∏ q ∈ S, q ≤ ((2 ^ a + 1) * D * (1 + p) ^ n) * ∏ q ∈ S, q := by
      calc (2 ^ a * C * p ^ n) * ∏ q ∈ S, q = ((2 ^ a * C) * ∏ q ∈ S, q) * p ^ n := by ring
        _ = (2 ^ a + 1) * D * ((∏ q ∈ S, (1 + q)) * p ^ n) := by rw [← h]; ring
        _ ≤ (2 ^ a + 1) * D * ((1 + p) ^ n * ∏ q ∈ S, q) := Nat.mul_le_mul_left _ hprod
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right this hQ
  have s2 : (4 * D + 1) * ((2 ^ a + 1) * D) ≤ 4 * D * (2 ^ a * C) := by
    have hC : D + 1 ≤ C := hCD
    have e1 : 4 * D * (2 ^ a * (D + 1)) ≤ 4 * D * (2 ^ a * C) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hC)
    have e2 := Nat.mul_le_mul_left D h2a
    generalize 2 ^ a = E at *
    nlinarith [e1, e2]
  have s3 : (4 * D + 1) * p ^ n ≤ 4 * D * (1 + p) ^ n := by
    have : ((4 * D + 1) * p ^ n) * ((2 ^ a + 1) * D) ≤ (4 * D * (1 + p) ^ n) * ((2 ^ a + 1) * D) := by
      calc ((4 * D + 1) * p ^ n) * ((2 ^ a + 1) * D)
          = ((4 * D + 1) * ((2 ^ a + 1) * D)) * p ^ n := by ring
        _ ≤ (4 * D * (2 ^ a * C)) * p ^ n := Nat.mul_le_mul_right _ s2
        _ = 4 * D * (2 ^ a * C * p ^ n) := by ring
        _ ≤ 4 * D * ((2 ^ a + 1) * D * (1 + p) ^ n) := Nat.mul_le_mul_left _ s1
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right this (by positivity)
  have s4 := pow_bound p n hp0
  have hX : 0 < p ^ n := by positivity
  by_contra hcon
  push_neg at hcon
  have s5 : p ^ n * (p + 4 * D) ≤ p ^ n * (4 * D * 2 ^ n) := by
    have e1 := Nat.mul_le_mul_right p s3
    have e2 := Nat.mul_le_mul_left (4 * D) s4
    generalize (1 + p) ^ n = A at *
    generalize p ^ n = X at *
    generalize 2 ^ n = T at *
    nlinarith [e1, e2]
  have := Nat.le_of_mul_le_mul_left s5 hX
  omega

theorem sol_finite : ∀ (B C D : ℕ), 0 < C → 0 < D → (sol C D B).Finite := by
  intro B
  induction B with
  | zero =>
    intro C D hC hD
    apply (Set.finite_Iic D).subset
    rintro a ⟨S, hcard, -, h⟩
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst hS
    simp only [Finset.prod_empty, mul_one] at h
    exact base_eq a C D hD h
  | succ B ih =>
    intro C D hC hD
    rcases Nat.lt_or_ge D C with hCD | hCD
    · have hfin : (Set.Iic D ∪ ⋃ p ∈ Finset.Icc 1 (4 * D * 2 ^ (B + 1)),
          sol (C * p) (D * (1 + p)) B).Finite := by
        apply (Set.finite_Iic D).union
        exact Set.Finite.biUnion (Finset.finite_toSet _)
          (fun p hp => ih _ _ (Nat.mul_pos hC (Finset.mem_Icc.mp hp).1) (by positivity))
      apply hfin.subset
      rintro a ⟨S, hcard, hpos, h⟩
      by_cases ha : a ≤ D
      · exact Or.inl ha
      · right
        push_neg at ha
        have hne : S.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          rintro rfl
          simp only [Finset.prod_empty, mul_one] at h
          exact absurd (base_eq a C D hD h) (by omega)
        obtain ⟨p, hpS, hmin⟩ := Finset.exists_min_image S id hne
        have hp0 := hpos p hpS
        have hb : p ≤ 4 * D * 2 ^ S.card :=
          key_bound a C D S p S.card hD hCD ha hpos hp0 (fun q hq => hmin q hq) rfl h
        have hb' : p ≤ 4 * D * 2 ^ (B + 1) :=
          hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hcard))
        simp only [Set.mem_iUnion, Finset.mem_coe]
        refine ⟨p, Finset.mem_Icc.mpr ⟨hp0, hb'⟩, S.erase p, ?_,
          fun q hq => hpos q (Finset.mem_of_mem_erase hq), ?_⟩
        · rw [Finset.card_erase_of_mem hpS]
          omega
        · rw [← Finset.mul_prod_erase S (fun q => 1 + q) hpS,
            ← Finset.mul_prod_erase S (fun q => q) hpS] at h
          calc (2 ^ a + 1) * (D * (1 + p)) * ∏ q ∈ S.erase p, (1 + q)
              = (2 ^ a + 1) * D * ((1 + p) * ∏ q ∈ S.erase p, (1 + q)) := by ring
            _ = (2 ^ a * C) * (p * ∏ q ∈ S.erase p, q) := h
            _ = _ := by ring
    · apply Set.finite_empty.subset
      rintro a ⟨S, -, hpos, h⟩
      exfalso
      have h1 : ∏ q ∈ S, q ≤ ∏ q ∈ S, (1 + q) :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun q _ => by omega)
      have h2 : 0 < ∏ q ∈ S, (1 + q) := Finset.prod_pos (fun q _ => by omega)
      have h3 : (2 ^ a * C) * ∏ q ∈ S, q < (2 ^ a + 1) * D * ∏ q ∈ S, (1 + q) := by
        calc (2 ^ a * C) * ∏ q ∈ S, q ≤ (2 ^ a * D) * ∏ q ∈ S, (1 + q) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hCD) h1
          _ < (2 ^ a + 1) * D * ∏ q ∈ S, (1 + q) := by
              apply Nat.mul_lt_mul_of_pos_right _ h2
              nlinarith
      rw [h] at h3
      exact lt_irrefl _ h3

end OMA.FinRatio

open OMA.FinRatio in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1.H2 := by
  intro C D B hC hD
  exact sol_finite B C D hC hD
