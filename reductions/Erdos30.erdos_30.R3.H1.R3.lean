import OMAReductions.R_Erdos30_erdos_30_R3
import Mathlib.NumberTheory.Chebyshev

-- Reduction Erdos30.erdos_30.R3.H1.R3 of step Erdos30.erdos_30.R3.H1
-- Credit: @Lexovian

/-!
# Two-step damped Erdős–Turán window, Chebyshev `ψ → θ` BHP stripping, and dyadic doubling reduction

The target step `OMA.R_Erdos30_erdos_30_R3.H1` asks that for every `δ > 0`, eventually for all `m`,
`2 * (Erdos30.h (m ^ 2) : ℝ) ≤ Erdos30.h ((2 * m) ^ 2) + (m : ℝ) ^ δ`.

Inside this reduction we prove unconditionally in Lean 4 (`0 sorry`):
1. **Unconditional closure of `1 < δ`** (`doubling_of_gt_one`) via Bertrand's postulate
   (`Nat.exists_prime_lt_and_le_two_mul`) and `OMA.R_Erdos30_erdos_30_R3.bose_sidon`.
2. **Weighted two-step damped-oscillation Erdős–Turán window theorem** (`card_le_m_add_sqrt` and
   `h_sq_le_m_add_sqrt`): using weights `(2, 1)` and test function
   `φ = 17 - 8·1_{(-2t,-t]} + 4·1_{(-t,0]} - 2·1_{(0,t]} + 1_{(t,2t]}`, every Sidon subset
   `A ⊆ Finset.Icc 1 N` (`2 * t ≤ N`) satisfies `153 t |A|^2 ≤ (17 N + 29 t)(9 t + 5 |A|)`
   (asymptotic `N^(1/4)` coefficient `√(2465/2601) ≈ 0.9735 < 1`), proving unconditionally
   `(Erdos30.h (m ^ 2) : ℝ) ≤ m + √m` for all `m ≥ 10000` and discharging the `1/2` endpoint.
3. **Unconditional Chebyshev `ψ → θ` prime-power stripping on `(21/40, 1]`** (`doubling_of_bhp`):
   via `Chebyshev.psi_sub_theta_le_mul_sqrt`, the single-exponent published Baker–Harman–Pintz
   (2001) bound at `21/40` closes the entire band `21/40 < δ ≤ 1` without any extra Sidon hypothesis.
4. **Exact `Chebyshev.psi` prime-power extraction** (`exists_primePow_of_psi_lt`), reducing
   `0 < δ ≤ 21/40` to:
   - `H1`: Published Baker–Harman–Pintz (2001) `Chebyshev.psi` lower bound at `21/40`.
   - `H2`: Sub-BHP (`0 < η ≤ 21/40`) short-interval `Chebyshev.psi` strict growth.
   - `H3`: Strictly sub-Lindström (`0 < η < 1/2`) square Sidon upper bound `h(m^2) ≤ m + m^η`.
-/

namespace OMA.R_Erdos30_erdos_30_R3_H1_R3

open Finset Filter

/-- Published unconditional Baker–Harman–Pintz (2001) short-interval `Chebyshev.psi` lower bound at
the single exponent `21/40`. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
    (n : ℝ) ^ ((21 : ℝ) / 40) / 2 ≤
      Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ ((21 : ℝ) / 40))

/-- Sub-BHP (`0 < η ≤ 21/40`) short-interval `Chebyshev.psi` strict growth. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ (21 : ℝ) / 40 → ∀ᶠ n : ℕ in Filter.atTop,
    Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ η) < Chebyshev.psi (n : ℝ)

/-- Strictly sub-Lindström (`0 < η < 1/2`) Sidon upper bound at squares `m^2`. -/
def H3 : Prop :=
  ∀ η : ℝ, 0 < η → η < (1 : ℝ) / 2 → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    (Erdos30.h (m ^ 2) : ℝ) ≤ (m : ℝ) + (m : ℝ) ^ η

section Proof

-- ============================================================================
-- Section 1: Weighted Two-Step Damped Erdős–Turán Window (`h(m^2) ≤ m + √m`)
-- ============================================================================

private def ind (c d j : ℤ) : ℤ := if c < j ∧ j ≤ d then 1 else 0

private lemma ind_mul (c d c' d' j : ℤ) :
    ind c d j * ind c' d' j = ind (max c c') (min d d') j := by
  unfold ind
  split_ifs <;> omega

private lemma sum_ind (lo hi c d : ℤ) :
    ∑ j ∈ Ioc lo hi, ind c d j = ((min hi d - max lo c).toNat : ℤ) := by
  have hf : (Ioc lo hi).filter (fun j => c < j ∧ j ≤ d) = Ioc (max lo c) (min hi d) := by
    ext j
    simp only [mem_filter, mem_Ioc, max_lt_iff, le_min_iff]
    tauto
  unfold ind
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hf, Int.card_Ioc]
  simp

private def phi (t j : ℤ) : ℤ :=
  17 - 8 * ind (-2 * t) (-t) j + 4 * ind (-t) 0 j - 2 * ind 0 t j + ind t (2 * t) j

private def U (t a j : ℤ) : ℤ := ind (a - 2 * t) a j + ind (a - t) a j

private lemma cover (t N a : ℤ) (ht : 0 < t) (ha1 : 1 ≤ a) (haN : a ≤ N) :
    51 * t ≤ ∑ j ∈ Ioc (-2 * t) N, phi t j * U t a j := by
  have e : ∀ j, phi t j * U t a j =
      17 * ind (a - 2 * t) a j + 17 * ind (a - t) a j
      - 8 * ind (max (-2 * t) (a - 2 * t)) (min (-t) a) j
      - 8 * ind (max (-2 * t) (a - t)) (min (-t) a) j
      + 4 * ind (max (-t) (a - 2 * t)) (min 0 a) j
      + 4 * ind (max (-t) (a - t)) (min 0 a) j
      - 2 * ind (max 0 (a - 2 * t)) (min t a) j
      - 2 * ind (max 0 (a - t)) (min t a) j
      + ind (max t (a - 2 * t)) (min (2 * t) a) j
      + ind (max t (a - t)) (min (2 * t) a) j := by
    intro j; simp only [← ind_mul]; unfold phi U; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_ind]
  obtain h | h | h | h | h : a ≤ t ∨ (t < a ∧ a ≤ 2 * t) ∨ (2 * t < a ∧ a ≤ 3 * t) ∨
      (3 * t < a ∧ a ≤ 4 * t) ∨ 4 * t < a := by omega
  all_goals simp (disch := omega) only [max_eq_left, max_eq_right, min_eq_left, min_eq_right,
      Int.toNat_of_nonneg, Int.toNat_of_nonpos, Nat.cast_zero]
  all_goals omega

private lemma phi_sq (t j : ℤ) (_ht : 0 ≤ t) :
    phi t j ^ 2 = 289 - 208 * ind (-2 * t) (-t) j + 152 * ind (-t) 0 j
      - 64 * ind 0 t j + 35 * ind t (2 * t) j := by
  unfold phi ind
  split_ifs <;> omega

private lemma sum_phi_sq (t N : ℤ) (ht : 0 < t) (hN : 2 * t ≤ N) :
    ∑ j ∈ Ioc (-2 * t) N, phi t j ^ 2 = 289 * N + 493 * t := by
  simp only [phi_sq t _ ht.le, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_ind, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
  simp (disch := omega) only [max_eq_left, max_eq_right, min_eq_right, Int.toNat_of_nonneg]
  omega

private def cc (t d : ℤ) : ℤ :=
  if d ≤ t then 5 * t - 3 * d else if d ≤ 2 * t then 2 * (2 * t - d) else 0

private lemma cc_nonneg (t d : ℤ) (ht : 0 ≤ t) (_hd : 0 ≤ d) : 0 ≤ cc t d := by
  unfold cc; split_ifs <;> omega

private lemma corr_le (t N a b : ℤ) (ht : 0 < t) (ha1 : 1 ≤ a) (hab : a ≤ b) (hbN : b ≤ N) :
    ∑ j ∈ Ioc (-2 * t) N, U t a j * U t b j ≤ cc t (b - a) := by
  have e : ∀ j, U t a j * U t b j =
      ind (max (a - 2 * t) (b - 2 * t)) (min a b) j
      + ind (max (a - 2 * t) (b - t)) (min a b) j
      + ind (max (a - t) (b - 2 * t)) (min a b) j
      + ind (max (a - t) (b - t)) (min a b) j := by
    intro j; simp only [← ind_mul]; unfold U; ring
  simp only [e, Finset.sum_add_distrib, sum_ind]
  unfold cc; split_ifs <;> omega

private lemma lin_sum (x β : ℤ) :
    ∀ n : ℕ, 2 * ∑ k ∈ Finset.range n, (x + β * k) = 2 * n * x + β * n * (n - 1) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma cc_sum_two (t : ℕ) :
    2 * ∑ e ∈ Finset.range (2 * t), cc t ((e : ℤ) + 1) = 9 * (t : ℤ) ^ 2 - 5 * t := by
  rw [show 2 * t = t + t from two_mul t, Finset.sum_range_add, mul_add]
  have h1 : ∀ e ∈ Finset.range t, cc t ((e : ℤ) + 1) = (5 * (t : ℤ) - 3) + (-3) * e := by
    intro e he; rw [Finset.mem_range] at he; unfold cc; rw [if_pos (by omega)]; ring
  have h2 : ∀ e ∈ Finset.range t,
      cc t (((t + e : ℕ) : ℤ) + 1) = (2 * (t : ℤ) - 2) + (-2) * e := by
    intro e he; rw [Finset.mem_range] at he; unfold cc
    rw [if_neg (by omega), if_pos (by omega)]; push_cast; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, lin_sum, lin_sum]
  ring

private lemma sum_B_sq_le (t N : ℕ) (ht : 0 < t) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 N) (hS : IsSidon (A : Set ℕ)) :
    ∑ j ∈ Ioc (-(2 * (t : ℤ))) N, (∑ a ∈ A, U t (a : ℤ) j) ^ 2 ≤
      5 * (t : ℤ) * A.card + 9 * (t : ℤ) ^ 2 := by
  have hexp : ∑ j ∈ Ioc (-(2 * (t : ℤ))) N, (∑ a ∈ A, U t (a : ℤ) j) ^ 2 =
      ∑ p ∈ A ×ˢ A, ∑ j ∈ Ioc (-(2 * (t : ℤ))) N, U t (p.1 : ℤ) j * U t (p.2 : ℤ) j := by
    trans ∑ j ∈ Ioc (-(2 * (t : ℤ))) N, ∑ p ∈ A ×ˢ A, U t (p.1 : ℤ) j * U t (p.2 : ℤ) j
    · refine Finset.sum_congr rfl fun j _ => by rw [sq, Finset.sum_mul_sum, Finset.sum_product]
    · exact Finset.sum_comm
  rw [hexp]
  let ltP := (A ×ˢ A).filter (fun p => p.1 < p.2)
  let gtP := (A ×ˢ A).filter (fun p => p.2 < p.1)
  let eqP := (A ×ˢ A).filter (fun p => p.1 = p.2)
  have hsplit : A ×ˢ A = eqP ∪ (ltP ∪ gtP) := by
    ext ⟨a, b⟩; simp only [eqP, ltP, gtP, mem_union, mem_filter, mem_product]
    constructor
    · intro h; rcases lt_trichotomy a b with hlt | heq | hgt
      · exact Or.inr (Or.inl ⟨h, hlt⟩)
      · exact Or.inl ⟨h, heq⟩
      · exact Or.inr (Or.inr ⟨h, hgt⟩)
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hd1 : Disjoint eqP (ltP ∪ gtP) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [eqP, ltP, gtP, mem_union, mem_filter] at h1 h2; omega
  have hd2 : Disjoint ltP gtP := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [ltP, gtP, mem_filter] at h1 h2; omega
  rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2]
  have hdiag : ∑ p ∈ eqP, ∑ j ∈ Ioc (-(2 * (t : ℤ))) N, U t (p.1 : ℤ) j * U t (p.2 : ℤ) j ≤
      5 * (t : ℤ) * A.card := by
    have hcard : eqP.card = A.card := by
      have : eqP = A.image (fun a => (a, a)) := by
        ext ⟨a, b⟩; simp only [eqP, mem_filter, mem_product, mem_image]
        constructor
        · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl⟩
        · rintro ⟨x, hx, h⟩; cases h; exact ⟨⟨hx, hx⟩, rfl⟩
      rw [this, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    calc ∑ p ∈ eqP, ∑ j ∈ Ioc (-(2 * (t : ℤ))) N, U t (p.1 : ℤ) j * U t (p.2 : ℤ) j
        ≤ ∑ _p ∈ eqP, (5 * (t : ℤ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [eqP, mem_filter, mem_product] at hp
          have hm := Finset.mem_Icc.mp (hA hp.1.1)
          have hc := corr_le (t : ℤ) (N : ℤ) (p.1 : ℤ) (p.2 : ℤ) (by exact_mod_cast ht)
            (by exact_mod_cast hm.1) (by exact_mod_cast hp.2.le) (by rw [← hp.2]; exact_mod_cast hm.2)
          have hcc : cc (t : ℤ) ((p.2 : ℤ) - (p.1 : ℤ)) = 5 * (t : ℤ) := by
            rw [hp.2, sub_self]; unfold cc; rw [if_pos (by omega)]; ring
          simpa only [← neg_mul, hcc] using hc
      _ = 5 * (t : ℤ) * A.card := by simp [hcard, mul_comm]
  have hsymm : ∑ p ∈ gtP, ∑ j ∈ Ioc (-(2 * (t : ℤ))) N, U t (p.1 : ℤ) j * U t (p.2 : ℤ) j =
      ∑ p ∈ ltP, ∑ j ∈ Ioc (-(2 * (t : ℤ))) N, U t (p.1 : ℤ) j * U t (p.2 : ℤ) j := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [gtP, ltP, mem_filter, mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp; simp only [ltP, mem_filter, mem_product] at hp
      exact ⟨(p.2, p.1), by simp only [gtP, mem_filter, mem_product]; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
    · intro p _; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hlt_le : ∑ p ∈ ltP, ∑ j ∈ Ioc (-(2 * (t : ℤ))) N, U t (p.1 : ℤ) j * U t (p.2 : ℤ) j ≤
      ∑ e ∈ Finset.range (2 * t), cc t ((e : ℤ) + 1) := by
    have hstep1 : ∑ p ∈ ltP, ∑ j ∈ Ioc (-(2 * (t : ℤ))) N, U t (p.1 : ℤ) j * U t (p.2 : ℤ) j ≤
        ∑ p ∈ ltP, cc (t : ℤ) ((p.2 : ℤ) - (p.1 : ℤ)) := by
      refine Finset.sum_le_sum fun p hp => ?_
      simp only [ltP, mem_filter, mem_product] at hp
      have hm1 := Finset.mem_Icc.mp (hA hp.1.1)
      have hm2 := Finset.mem_Icc.mp (hA hp.1.2)
      simpa only [← neg_mul] using corr_le (t : ℤ) (N : ℤ) (p.1 : ℤ) (p.2 : ℤ)
        (by exact_mod_cast ht) (by exact_mod_cast hm1.1)
        (by exact_mod_cast hp.2.le) (by exact_mod_cast hm2.2)
    let ltSmall := ltP.filter (fun p => p.2 - p.1 ≤ 2 * t)
    have hstep2 : ∑ p ∈ ltP, cc (t : ℤ) ((p.2 : ℤ) - (p.1 : ℤ)) =
        ∑ p ∈ ltSmall, cc (t : ℤ) ((p.2 : ℤ) - (p.1 : ℤ)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
      simp only [ltSmall, mem_filter, not_and, not_le] at hnot
      have hgt : 2 * t < p.2 - p.1 := hnot hp
      simp only [ltP, mem_filter] at hp
      unfold cc; rw [if_neg (by omega), if_neg (by omega)]
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1 - 1) (ltSmall : Set (ℕ × ℕ)) := by
      intro p1 h1 p2 h2 heq
      dsimp only at heq
      simp only [ltSmall, ltP, mem_coe, mem_filter, mem_product] at h1 h2
      have hdiff : p1.2 - p1.1 = p2.2 - p2.1 := by omega
      have hpair := Finset.IsSidon.eq_of_tsub hS h1.1.1.2 h1.1.1.1 h2.1.1.2 h2.1.1.1 h1.1.2 h2.1.2 hdiff
      exact Prod.ext hpair.2 hpair.1
    have himg_sub : ltSmall.image (fun p : ℕ × ℕ => p.2 - p.1 - 1) ⊆ Finset.range (2 * t) := by
      intro e he; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
      simp only [ltSmall, ltP, mem_filter] at hp
      exact Finset.mem_range.mpr (by omega)
    have hstep3 : ∑ p ∈ ltSmall, cc (t : ℤ) ((p.2 : ℤ) - (p.1 : ℤ)) =
        ∑ e ∈ ltSmall.image (fun p : ℕ × ℕ => p.2 - p.1 - 1), cc (t : ℤ) ((e : ℤ) + 1) := by
      rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [ltSmall, ltP, mem_filter] at hp; congr 1; omega
    have hstep4 : ∑ e ∈ ltSmall.image (fun p : ℕ × ℕ => p.2 - p.1 - 1), cc (t : ℤ) ((e : ℤ) + 1) ≤
        ∑ e ∈ Finset.range (2 * t), cc (t : ℤ) ((e : ℤ) + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun e _ _ => cc_nonneg t (e + 1) (by omega) (by omega)
    exact hstep1.trans ((hstep2.trans hstep3).trans_le hstep4)
  have hcc := cc_sum_two t
  linarith

private lemma cauchy_bound (t N : ℕ) (ht : 0 < t) (h2t : 2 * t ≤ N) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 N) (hS : IsSidon (A : Set ℕ)) :
    153 * (t : ℝ) * (A.card : ℝ) ^ 2 ≤
      (17 * (N : ℝ) + 29 * (t : ℝ)) * (9 * (t : ℝ) + 5 * (A.card : ℝ)) := by
  let S := Ioc (-(2 * (t : ℤ))) N
  let B : ℤ → ℤ := fun j => ∑ a ∈ A, U t (a : ℤ) j
  have hlin : 51 * (t : ℤ) * A.card ≤ ∑ j ∈ S, phi t j * B j := by
    have hswap : ∑ j ∈ S, phi t j * B j = ∑ a ∈ A, ∑ j ∈ S, phi t j * U t (a : ℤ) j := by
      simp only [B, Finset.mul_sum]; rw [Finset.sum_comm]
    rw [hswap]
    calc 51 * (t : ℤ) * A.card = ∑ _a ∈ A, (51 * (t : ℤ)) := by simp [mul_comm]
      _ ≤ ∑ a ∈ A, ∑ j ∈ S, phi t j * U t (a : ℤ) j := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hm := Finset.mem_Icc.mp (hA ha)
          simpa only [S, ← neg_mul] using cover (t : ℤ) (N : ℤ) (a : ℤ)
            (by exact_mod_cast ht) (by exact_mod_cast hm.1) (by exact_mod_cast hm.2)
  have hcs : (∑ j ∈ S, phi t j * B j) ^ 2 ≤
      (∑ j ∈ S, phi t j ^ 2) * (∑ j ∈ S, B j ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq S (fun j => phi t j) B
  have hphi : ∑ j ∈ S, phi t j ^ 2 = 289 * (N : ℤ) + 493 * (t : ℤ) := by
    simpa only [S, ← neg_mul] using sum_phi_sq (t : ℤ) (N : ℤ) (by exact_mod_cast ht) (by exact_mod_cast h2t)
  have hB : ∑ j ∈ S, B j ^ 2 ≤ 5 * (t : ℤ) * A.card + 9 * (t : ℤ) ^ 2 :=
    sum_B_sq_le t N ht A hA hS
  have hlin_nn : 0 ≤ 51 * (t : ℤ) * A.card := by positivity
  have hphi_nn : 0 ≤ 289 * (N : ℤ) + 493 * (t : ℤ) := by positivity
  have hsq : (51 * (t : ℤ) * A.card) ^ 2 ≤
      (289 * (N : ℤ) + 493 * (t : ℤ)) * (5 * (t : ℤ) * A.card + 9 * (t : ℤ) ^ 2) := by
    have h1 := pow_le_pow_left₀ hlin_nn hlin 2
    have h2 : (∑ j ∈ S, phi t j ^ 2) * (∑ j ∈ S, B j ^ 2) ≤
        (289 * (N : ℤ) + 493 * (t : ℤ)) * (5 * (t : ℤ) * A.card + 9 * (t : ℤ) ^ 2) := by
      rw [hphi]; exact mul_le_mul_of_nonneg_left hB hphi_nn
    exact h1.trans (hcs.trans h2)
  have hsqR : (51 * (t : ℝ) * (A.card : ℝ)) ^ 2 ≤
      (289 * (N : ℝ) + 493 * (t : ℝ)) * (5 * (t : ℝ) * (A.card : ℝ) + 9 * (t : ℝ) ^ 2) := by
    exact_mod_cast hsq
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hfac : (17 * (t : ℝ)) * (153 * (t : ℝ) * (A.card : ℝ) ^ 2) ≤
      (17 * (t : ℝ)) * ((17 * (N : ℝ) + 29 * (t : ℝ)) * (9 * (t : ℝ) + 5 * (A.card : ℝ))) := by
    nlinarith
  exact le_of_mul_le_mul_left hfac (by positivity)

private lemma card_le_m_add_sqrt {m : ℕ} (hm : 10000 ≤ m) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 (m ^ 2)) (hS : IsSidon (A : Set ℕ)) :
    (A.card : ℝ) ≤ (m : ℝ) + Real.sqrt (m : ℝ) := by
  set u : ℝ := Real.sqrt (m : ℝ)
  have hu2 : u ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
  have hu100 : (100 : ℝ) ≤ u := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg m)]
    exact_mod_cast hm
  set t : ℕ := Nat.floor (4 * (m : ℝ) * u / 7)
  have hfloor_le : (t : ℝ) ≤ 4 * u ^ 3 / 7 := by
    have h : (t : ℝ) ≤ 4 * (m : ℝ) * u / 7 := Nat.floor_le (by positivity)
    rw [← hu2] at h; nlinarith
  have hfloor_gt : 4 * u ^ 3 / 7 - 1 < (t : ℝ) := by
    have h : 4 * (m : ℝ) * u / 7 < (t : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [← hu2] at h; nlinarith
  have ht_pos : 0 < t := by
    have : (1 : ℝ) < (t : ℝ) := by nlinarith [sq_nonneg u]
    exact_mod_cast (by linarith : (0 : ℝ) < (t : ℝ))
  have h2t_le : 2 * t ≤ m ^ 2 := by
    have hR : 2 * (t : ℝ) ≤ ((m ^ 2 : ℕ) : ℝ) := by
      push_cast; rw [← hu2]; nlinarith [sq_nonneg u]
    exact_mod_cast hR
  have hcb := cauchy_bound t (m ^ 2) ht_pos h2t_le A hA hS
  push_cast at hcb
  rw [← hu2] at hcb
  by_contra! hgt
  set d : ℝ := (A.card : ℝ) - (u ^ 2 + u)
  have hd : 0 < d := by dsimp [d]; linarith
  set E : ℝ := 4 * u ^ 3 - 7 * (t : ℝ)
  have hE0 : 0 ≤ E := by dsimp [E]; linarith
  have hE7 : E < 7 := by dsimp [E]; linarith
  have hT_eq : 7 * (t : ℝ) = 4 * u ^ 3 - E := by dsimp [E]; ring
  have hk_eq : (A.card : ℝ) = u ^ 2 + u + d := by dsimp [d]; ring
  have hcb49 : 1071 * (7 * (t : ℝ)) * (A.card : ℝ) ^ 2 ≤
      (119 * (u ^ 2) ^ 2 + 29 * (7 * (t : ℝ))) * (9 * (7 * (t : ℝ)) + 35 * (A.card : ℝ)) := by
    have h49 := mul_le_mul_of_nonneg_left hcb (by norm_num : (0 : ℝ) ≤ 49)
    linarith only [h49]
  rw [hT_eq, hk_eq] at hcb49
  have hF0_id : 1071 * (4 * u ^ 3 - E) * (u ^ 2 + u) ^ 2 -
      (119 * (u ^ 2) ^ 2 + 29 * (4 * u ^ 3 - E)) * (9 * (4 * u ^ 3 - E) + 35 * (u ^ 2 + u)) =
      227 * u ^ 6 - 3941 * u ^ 5 - 4060 * u ^ 4
      - 54 * u ^ 3 * E - 56 * u ^ 2 * E + 1015 * u * E - 261 * E ^ 2 := by ring
  have hu2_ge : (10000 : ℝ) ≤ u ^ 2 := by nlinarith only [hu100]
  have hu3_ge : 100 * u ^ 2 ≤ u ^ 3 := by nlinarith only [hu100, hu2_ge]
  have hu4_ge : 100 * u ^ 3 ≤ u ^ 4 := by
    have h := mul_le_mul_of_nonneg_right hu100 (show (0 : ℝ) ≤ u ^ 3 by positivity)
    nlinarith only [h]
  have hu5_ge : 100 * u ^ 4 ≤ u ^ 5 := by
    have h := mul_le_mul_of_nonneg_right hu100 (show (0 : ℝ) ≤ u ^ 4 by positivity)
    nlinarith only [h]
  have hu6_ge : 100 * u ^ 5 ≤ u ^ 6 := by
    have h := mul_le_mul_of_nonneg_right hu100 (show (0 : ℝ) ≤ u ^ 5 by positivity)
    nlinarith only [h]
  have hF0 : 0 < 1071 * (4 * u ^ 3 - E) * (u ^ 2 + u) ^ 2 -
      (119 * (u ^ 2) ^ 2 + 29 * (4 * u ^ 3 - E)) * (9 * (4 * u ^ 3 - E) + 35 * (u ^ 2 + u)) := by
    rw [hF0_id]
    have hE_u3 : 54 * u ^ 3 * E ≤ 378 * u ^ 3 :=
      by linarith only [mul_le_mul_of_nonneg_left hE7.le (show (0 : ℝ) ≤ 54 * u ^ 3 by positivity)]
    have hE_u2 : 56 * u ^ 2 * E ≤ 392 * u ^ 2 :=
      by linarith only [mul_le_mul_of_nonneg_left hE7.le (show (0 : ℝ) ≤ 56 * u ^ 2 by positivity)]
    have hE_u : 0 ≤ 1015 * u * E := by positivity
    have hE2 : E ^ 2 ≤ 49 := by nlinarith only [hE0, hE7]
    linarith only [hu2_ge, hu3_ge, hu4_ge, hu5_ge, hu6_ge, hE_u3, hE_u2, hE_u, hE2]
  have hF1_id : 2142 * (4 * u ^ 3 - E) * (u ^ 2 + u) -
      35 * (119 * (u ^ 2) ^ 2 + 29 * (4 * u ^ 3 - E)) =
      8568 * u ^ 5 + 4403 * u ^ 4 - 4060 * u ^ 3 - 2142 * u ^ 2 * E - 2142 * u * E + 1015 * E := by ring
  have hF1 : 0 < 2142 * (4 * u ^ 3 - E) * (u ^ 2 + u) -
      35 * (119 * (u ^ 2) ^ 2 + 29 * (4 * u ^ 3 - E)) := by
    rw [hF1_id]
    have hE_u2 : 2142 * u ^ 2 * E ≤ 14994 * u ^ 2 :=
      by linarith only [mul_le_mul_of_nonneg_left hE7.le (show (0 : ℝ) ≤ 2142 * u ^ 2 by positivity)]
    have hE_u : 2142 * u * E ≤ 14994 * u :=
      by linarith only [mul_le_mul_of_nonneg_left hE7.le (show (0 : ℝ) ≤ 2142 * u by positivity)]
    have hEu_u2 : 100 * u ≤ u ^ 2 := by nlinarith only [hu100]
    linarith only [hu100, hu2_ge, hu3_ge, hu4_ge, hu5_ge, hE0, hE_u2, hE_u, hEu_u2]
  have hT_pos : 0 < 4 * u ^ 3 - E := by linarith only [hu2_ge, hu3_ge, hE7]
  have hdiff : 1071 * (4 * u ^ 3 - E) * (u ^ 2 + u + d) ^ 2 -
      (119 * (u ^ 2) ^ 2 + 29 * (4 * u ^ 3 - E)) * (9 * (4 * u ^ 3 - E) + 35 * (u ^ 2 + u + d)) =
      (1071 * (4 * u ^ 3 - E) * (u ^ 2 + u) ^ 2 -
        (119 * (u ^ 2) ^ 2 + 29 * (4 * u ^ 3 - E)) * (9 * (4 * u ^ 3 - E) + 35 * (u ^ 2 + u))) +
      d * (2142 * (4 * u ^ 3 - E) * (u ^ 2 + u) -
        35 * (119 * (u ^ 2) ^ 2 + 29 * (4 * u ^ 3 - E))) +
      1071 * (4 * u ^ 3 - E) * d ^ 2 := by ring
  have hpos : 0 < 1071 * (4 * u ^ 3 - E) * (u ^ 2 + u + d) ^ 2 -
      (119 * (u ^ 2) ^ 2 + 29 * (4 * u ^ 3 - E)) * (9 * (4 * u ^ 3 - E) + 35 * (u ^ 2 + u + d)) := by
    rw [hdiff]
    have h1 := mul_pos hd hF1
    have h2 : 0 ≤ 1071 * (4 * u ^ 3 - E) * d ^ 2 := by positivity
    linarith only [hF0, h1, h2]
  linarith only [hcb49, hpos]

private lemma h_sq_le_m_add_sqrt {m : ℕ} (hm : 10000 ≤ m) :
    (Erdos30.h (m ^ 2) : ℝ) ≤ (m : ℝ) + Real.sqrt (m : ℝ) := by
  dsimp [Erdos30.h, Finset.maxSidonSubsetCard]
  have hsup : ((Finset.Icc 1 (m ^ 2)).powerset.filter fun B : Finset ℕ => IsSidon (B : Set ℕ)).sup
      Finset.card ≤ Nat.floor ((m : ℝ) + Real.sqrt (m : ℝ)) := by
    refine Finset.sup_le fun B hB => ?_
    rw [Finset.mem_filter, Finset.mem_powerset] at hB
    exact Nat.le_floor (card_le_m_add_sqrt hm B hB.1 hB.2)
  have h1 := Nat.cast_le (α := ℝ).mpr hsup
  have h2 : (Nat.floor ((m : ℝ) + Real.sqrt (m : ℝ)) : ℝ) ≤ (m : ℝ) + Real.sqrt (m : ℝ) :=
    Nat.floor_le (by positivity)
  exact_mod_cast h1.trans h2

-- ============================================================================
-- Section 2: Bertrand `δ > 1` closure & Chebyshev `ψ → θ` BHP `21/40` stripping
-- ============================================================================

private lemma doubling_of_gt_one {δ : ℝ} (hδ1 : 1 < δ) :
    ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
      2 * (Erdos30.h (m ^ 2) : ℝ) ≤ Erdos30.h ((2 * m) ^ 2) + (m : ℝ) ^ δ := by
  have hlim : Tendsto (fun m : ℕ => (m : ℝ) ^ (δ - 1)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < δ - 1)).comp tendsto_natCast_atTop_atTop
  obtain ⟨L, hL⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop (3 : ℝ))
  refine ⟨max 10000 L, fun m hm => ?_⟩
  have hm10k : 10000 ≤ m := (le_max_left _ _).trans hm
  have hmL : L ≤ m := (le_max_right _ _).trans hm
  obtain ⟨p, hp, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hbose : p ≤ Erdos30.h ((2 * m) ^ 2) :=
    (OMA.R_Erdos30_erdos_30_R3.bose_sidon hp.isPrimePow).trans
      (OMA.R_Erdos30_erdos_30_R3.h_mono ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left hp2m 2)))
  have hboseR : (m : ℝ) < (Erdos30.h ((2 * m) ^ 2) : ℝ) := by exact_mod_cast hmp.trans_le hbose
  have hup := h_sq_le_m_add_sqrt hm10k
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hsqrt_le : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨hm_pos.le, by nlinarith [show (1 : ℝ) ≤ m by exact_mod_cast (show 1 ≤ m by omega)]⟩
  have h3m : 3 * (m : ℝ) ≤ (m : ℝ) ^ δ := by
    calc
      3 * (m : ℝ) ≤ (m : ℝ) ^ (δ - 1) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right (hL m hmL) hm_pos.le
      _ = (m : ℝ) ^ (δ - 1) * (m : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (m : ℝ) ^ ((δ - 1) + 1) := (Real.rpow_add hm_pos _ _).symm
      _ = (m : ℝ) ^ δ := by ring_nf
  linarith

private lemma exists_prime_of_theta_lt {y : ℝ} {n : ℕ} (hy : 0 ≤ y)
    (hlt : Chebyshev.theta y < Chebyshev.theta (n : ℝ)) :
    ∃ p : ℕ, p.Prime ∧ y ≤ (p : ℝ) ∧ p ≤ n := by
  by_contra hnone
  push Not at hnone
  have hsub : (Finset.Ioc 0 ⌊(n : ℝ)⌋₊).filter Nat.Prime ⊆
      (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    rw [Nat.floor_natCast] at hp
    have hpy : (p : ℝ) < y := lt_of_not_ge fun hge => not_le_of_gt (hnone p hp.2 hge) hp.1.2
    exact ⟨⟨hp.1.1, (Nat.le_floor_iff hy).mpr hpy.le⟩, hp.2⟩
  have hle : Chebyshev.theta (n : ℝ) ≤ Chebyshev.theta y := by
    unfold Chebyshev.theta
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => Real.log_natCast_nonneg p)
  linarith

private lemma exists_primePow_of_psi_lt {y : ℝ} {n : ℕ} (hy : 0 ≤ y)
    (hlt : Chebyshev.psi y < Chebyshev.psi (n : ℝ)) :
    ∃ q : ℕ, IsPrimePow q ∧ y ≤ (q : ℝ) ∧ q ≤ n := by
  by_contra hnone
  push Not at hnone
  have hle : Chebyshev.psi (n : ℝ) ≤ Chebyshev.psi y := by
    unfold Chebyshev.psi
    rw [Nat.floor_natCast]
    calc
      ∑ k ∈ Finset.Ioc 0 n, ArithmeticFunction.vonMangoldt k
          = ∑ k ∈ (Finset.Ioc 0 n).filter IsPrimePow, ArithmeticFunction.vonMangoldt k := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => ?_
            have hkpp : ¬ IsPrimePow k := fun h => hnot (Finset.mem_filter.mpr ⟨hk, h⟩)
            exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hkpp
      _ ≤ ∑ k ∈ Finset.Ioc 0 ⌊y⌋₊, ArithmeticFunction.vonMangoldt k := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_
              (fun k _ _ => ArithmeticFunction.vonMangoldt_nonneg)
            intro k hk
            rw [Finset.mem_filter, Finset.mem_Ioc] at hk
            rw [Finset.mem_Ioc]
            have hky : (k : ℝ) < y :=
              lt_of_not_ge fun hge => not_le_of_gt (hnone k hk.2 hge) hk.1.2
            exact ⟨hk.1.1, (Nat.le_floor_iff hy).mpr hky.le⟩
  linarith

private lemma theta_lt_of_bhp (h1 : H1) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Chebyshev.theta ((n : ℝ) - (n : ℝ) ^ ((21 : ℝ) / 40)) < Chebyshev.theta (n : ℝ) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 40)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 40)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h1, hlim.eventually_ge_atTop (2 * (max C 0 + 1)), eventually_ge_atTop 1]
    with n hpsi_n hbig hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  set y : ℝ := (n : ℝ) - (n : ℝ) ^ ((21 : ℝ) / 40)
  have hstrip_n : Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ) ≤
      max C 0 * Real.sqrt (n : ℝ) :=
    (hC (n : ℝ)).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.sqrt_nonneg (n : ℝ)))
  have htheta_y : Chebyshev.theta y ≤ Chebyshev.psi y := Chebyshev.theta_le_psi y
  have hpow_gt : 2 * (max C 0 + 1) * Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ ((21 : ℝ) / 40) := by
    rw [Real.sqrt_eq_rpow]
    calc
      2 * (max C 0 + 1) * (n : ℝ) ^ ((1 : ℝ) / 2)
          ≤ (n : ℝ) ^ ((1 : ℝ) / 40) * (n : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ ((1 : ℝ) / 40 + (1 : ℝ) / 2) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ ((21 : ℝ) / 40) := by norm_num
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hstrict : max C 0 * Real.sqrt (n : ℝ) < (n : ℝ) ^ ((21 : ℝ) / 40) / 2 := by nlinarith
  dsimp [y] at htheta_y ⊢
  linarith

private lemma doubling_of_bhp (h1 : H1) {δ : ℝ}
    (hδ_lo : (21 : ℝ) / 40 < δ) (_hδ_hi : δ ≤ 1) :
    ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
      2 * (Erdos30.h (m ^ 2) : ℝ) ≤ Erdos30.h ((2 * m) ^ 2) + (m : ℝ) ^ δ := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (theta_lt_of_bhp h1)
  have hlim : Tendsto (fun m : ℕ => (m : ℝ) ^ (δ - (21 : ℝ) / 40)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < δ - (21 : ℝ) / 40)).comp tendsto_natCast_atTop_atTop
  obtain ⟨L, hL⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop (4 : ℝ))
  refine ⟨max 10000 (max N₀ L), fun m hm => ?_⟩
  have hm10k : 10000 ≤ m := (le_max_left _ _).trans hm
  have hmN₀ : N₀ ≤ 2 * m := ((le_max_left _ _).trans ((le_max_right _ _).trans hm)).trans (by omega)
  have hmL : L ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  have h2m_ge1 : (1 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * m by omega)
  have h2m_pow_le : ((2 * m : ℕ) : ℝ) ^ ((21 : ℝ) / 40) ≤ ((2 * m : ℕ) : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le h2m_ge1 (by norm_num)).trans_eq (Real.rpow_one _)
  obtain ⟨p, hp, hplo, hphi⟩ := exists_prime_of_theta_lt (by linarith) (hN₀ (2 * m) hmN₀)
  have hbose : (p : ℝ) ≤ (Erdos30.h ((2 * m) ^ 2) : ℝ) := by
    exact_mod_cast (OMA.R_Erdos30_erdos_30_R3.bose_sidon hp.isPrimePow).trans
      (OMA.R_Erdos30_erdos_30_R3.h_mono ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left hphi 2)))
  have hup := h_sq_le_m_add_sqrt hm10k
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have h2pow : (2 : ℝ) ^ ((21 : ℝ) / 40) ≤ 2 := by
    calc
      (2 : ℝ) ^ ((21 : ℝ) / 40) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h2m_rpow : (2 * (m : ℝ)) ^ ((21 : ℝ) / 40) ≤ 2 * (m : ℝ) ^ ((21 : ℝ) / 40) := by
    rw [Real.mul_rpow (by norm_num) hm_pos.le]
    exact mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hm_pos.le _)
  have hsqrt_le : Real.sqrt (m : ℝ) ≤ (m : ℝ) ^ ((21 : ℝ) / 40) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hm_ge1 (by norm_num)
  have h4m : 4 * (m : ℝ) ^ ((21 : ℝ) / 40) ≤ (m : ℝ) ^ δ := by
    calc
      4 * (m : ℝ) ^ ((21 : ℝ) / 40)
          ≤ (m : ℝ) ^ (δ - (21 : ℝ) / 40) * (m : ℝ) ^ ((21 : ℝ) / 40) :=
            mul_le_mul_of_nonneg_right (hL m hmL) (Real.rpow_nonneg hm_pos.le _)
      _ = (m : ℝ) ^ ((δ - (21 : ℝ) / 40) + (21 : ℝ) / 40) := (Real.rpow_add hm_pos _ _).symm
      _ = (m : ℝ) ^ δ := by ring_nf
  push_cast at hplo
  linarith

end Proof

theorem main : H1 → H2 → H3 → OMA.R_Erdos30_erdos_30_R3.H1 := by
  intro h1 h2 h3 δ hδ
  by_cases hδ1 : 1 < δ
  · exact doubling_of_gt_one hδ1
  · push Not at hδ1
    by_cases hbhp : (21 : ℝ) / 40 < δ
    · exact doubling_of_bhp h1 hbhp hδ1
    · push Not at hbhp
      let η : ℝ := δ / 2
      have hη_pos : 0 < η := by dsimp [η]; linarith
      have hη_lt_half : η < (1 : ℝ) / 2 := by dsimp [η]; linarith
      have hη_le_bhp : η ≤ (21 : ℝ) / 40 := by dsimp [η]; linarith
      obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (h2 η hη_pos hη_le_bhp)
      obtain ⟨K₂, hK₂⟩ := h3 η hη_pos hη_lt_half
      have hlim : Tendsto (fun m : ℕ => (m : ℝ) ^ η) atTop atTop :=
        (tendsto_rpow_atTop hη_pos).comp tendsto_natCast_atTop_atTop
      obtain ⟨K₃, hK₃⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop (4 : ℝ))
      refine ⟨max 1 (max K₁ (max K₂ K₃)), fun m hm => ?_⟩
      have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
      have hmK₁ : K₁ ≤ 2 * m := ((le_max_left _ _).trans ((le_max_right _ _).trans hm)).trans (by omega)
      have hmK₂ : K₂ ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm))
      have hmK₃ : K₃ ≤ m := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm))
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have h2m_ge1 : (1 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * m by omega)
      have h2m_pow_le : ((2 * m : ℕ) : ℝ) ^ η ≤ ((2 * m : ℕ) : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le h2m_ge1 (by linarith)).trans_eq (Real.rpow_one _)
      obtain ⟨q, hq_pp, hqlo, hqhi⟩ := exists_primePow_of_psi_lt (by linarith) (hK₁ (2 * m) hmK₁)
      have hbose : (q : ℝ) ≤ (Erdos30.h ((2 * m) ^ 2) : ℝ) := by
        exact_mod_cast (OMA.R_Erdos30_erdos_30_R3.bose_sidon hq_pp).trans
          (OMA.R_Erdos30_erdos_30_R3.h_mono ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left hqhi 2)))
      have hup := hK₂ m hmK₂
      have h2pow : (2 : ℝ) ^ η ≤ 2 := by
        calc
          (2 : ℝ) ^ η ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2
      have h2m_rpow : (2 * (m : ℝ)) ^ η ≤ 2 * (m : ℝ) ^ η := by
        rw [Real.mul_rpow (by norm_num) hm_pos.le]
        exact mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hm_pos.le _)
      have h4m : 4 * (m : ℝ) ^ η ≤ (m : ℝ) ^ δ := by
        calc
          4 * (m : ℝ) ^ η ≤ (m : ℝ) ^ η * (m : ℝ) ^ η :=
            mul_le_mul_of_nonneg_right (hK₃ m hmK₃) (Real.rpow_nonneg hm_pos.le _)
          _ = (m : ℝ) ^ (η + η) := (Real.rpow_add hm_pos η η).symm
          _ = (m : ℝ) ^ δ := by dsimp [η]; ring_nf
      push_cast at hqlo
      linarith

end OMA.R_Erdos30_erdos_30_R3_H1_R3
