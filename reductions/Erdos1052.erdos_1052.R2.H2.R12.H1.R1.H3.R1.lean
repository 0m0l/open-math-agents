import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R1
import Mathlib

/-!
# Forced `17 | c`, `17`-adic LTE, and `17 ^ k * c'` Exponential Collapse for `a % 8 = 4` (`R2.H2.R12.H1.R1.H3`)

We reduce `OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R1.H3` (finiteness of core-consuming binary
exponents `a % 8 = 4` with `1 < d | c` and `17 | d \/ 17 in T` over all odd powerful cores `c`)
into four pairwise-disjoint, syntactically bidirectionally sound hypotheses `H1..H4`.

## Architecture
1. **Unconditional `17 | c`, `Even (v_17(c))`, and empty kills for `not 3 | c`:**
   - Any core admitting an outside odd prime square `r ^ 2 | sigma(c)` closes as `Set.finite_empty`.
   - Whenever `not 3 | c`, `17 in T subseteq S` is impossible (`3 ^ 2 | 17 + 1` contradicts
     `no_sq_dvd_shift_multi`), forcing `17 | d | c` unconditionally (which also closes `c = 1`).
   - Moreover `17 % 9 = 8` forces `9 | 1 + 17 ^ e` for every `Odd e`, contradicting `hnosq` for
     `r = 3`, so `Even (c.factorization 17)` is forced unconditionally.
2. **Exact `17`-adic Lifting-the-Exponent (`seventeen_pow_dvd_one_add_two_pow`):**
   For `a % 8 = 4`, `17 ^ k | a -> 17 ^ (k + 1) | 1 + 2 ^ a`, ruling out `17 ^ (c.factorization 17) | a`
   whenever `17 | c`.
3. **Generalized `p0 ^ k0 * c'` Exponential Collapse & One-Stone `graham_mod8_4_not3`:**
   - Generalizing `exp_mix_bound_ge1` from `3 ^ k3` to any prime power `p0 ^ k0` with `p0 < C1`
     factors `c = 17 ^ k17 * c'` (`not 17 | c'`), bounding `17` via `fiber_quad_bound_q` and `c'`
     via `exp_core_leaf_bound_ge1_p0`.
   - **Non-locked (`H1`, `beta 3 = 56 / 41`):** Every `p in S` with `3 | p + 1` satisfies
     `p | 1 + 2 ^ a` and `41 <= p` (since `p % 8 = 1`, `p % 3 = 2`, `p != 17`), closing all
     low-weight cores (including `c = 17 ^ 2, ..., 17 ^ 14`) AND all `k17 <= 10`, `1 <= omega(c')`
     cores passing `(C1, C2) = (200, 75)` (`1.9955 < 2`).
   - **Locked-large (`H2`, `beta 3 = 64 / 45`, `23 <= p1`):** Closes all low-weight cores
     (including `c = 17 ^ 2`) via uniform `beta p1 = 2 * (p1 + 1) / (2 * p1 - 1)`.
   - **Locked-small (`H3`):** `not 9 | p1 + 1` forces `p1 = 5 \/ p1 = 11` and `3 in S`.
   - **`3 | c` (`H4`):** Carries `hnosq`, `20 <= a`, `3 notin S`, `sum_{r in S} v_3(1 + r) <= v_3(c)`,
     and `17 | c -> not 17 ^ (c.factorization 17) | a`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R1_H3_R1

open scoped BigOperators

section RationalBounds

private theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1)
    (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

private theorem B_anti {x y : ℕ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    ((y : ℚ) + 1) / ((y : ℚ) - 1) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
  have hx' : (2 : ℚ) ≤ x := by exact_mod_cast hx
  have hxy' : (x : ℚ) ≤ y := by exact_mod_cast hxy
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem step_ge {c t p : ℕ} {x y : ℚ} (ht : 2 ≤ t) (hpt : t ≤ p)
    (hx : x ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hy : (1 + 1 / (c : ℚ)) * (((t : ℚ) + 1) / ((t : ℚ) - 1)) ≤ y) :
    (1 + 1 / (c : ℚ)) * x ≤ y :=
  (mul_le_mul_of_nonneg_left (hx.trans (B_anti ht hpt)) (by positivity)).trans hy

private theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ r ∈ P.filter (fun r => g r ∉ P), β r := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r, hrP, hrmin⟩ : ∃ r ∈ P, ∀ p ∈ P, r ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgr : g r ∉ P := fun h => absurd (hrmin _ h) (not_le.mpr (hlt r hrP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase r → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase r) (by rw [Finset.card_erase_of_mem hrP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hrL : r ∈ P.filter (fun r => g r ∉ P) := Finset.mem_filter.mpr ⟨hrP, hgr⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun r => g r ∉ P)).erase r, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hr0 : (0 : ℚ) ≤ 1 + 1 / (r : ℚ) := by positivity
    have key : (1 + 1 / (r : ℚ)) * ∏ x ∈ (P.erase r).filter (fun x => g x ∉ P.erase r), β x ≤
        β r * ∏ x ∈ (P.filter (fun r => g r ∉ P)).erase r, β x := by
      by_cases hpar : ∃ p ∈ P, g p = r
      · obtain ⟨p, hpP, hpr⟩ := hpar
        have hpne : p ≠ r := by
          intro h
          have := hlt p hpP (hpr ▸ hrP)
          omega
        have hset : (P.erase r).filter (fun x => g x ∉ P.erase r) =
            insert p ((P.filter (fun r => g r ∉ P)).erase r) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxr, hxP⟩, hx⟩
            by_cases hgx : g x = r
            · left
              exact (hinj p hpP x hxP (hpr ▸ hrP) (hpr.trans hgx.symm)).symm
            · right
              exact ⟨hxr, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxr, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpr h⟩
            · exact ⟨⟨hxr, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun r => g r ∉ P)).erase r := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpr ▸ hrP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpr ▸ hrP)
        rwa [hpr] at this
      · have hset : (P.erase r).filter (fun x => g x ∉ P.erase r) =
            (P.filter (fun r => g r ∉ P)).erase r := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxr, hxP⟩, hx⟩
            exact ⟨hxr, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxr, hxP, hx⟩
            exact ⟨⟨hxr, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ r hrP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (r : ℚ)) * ∏ p ∈ P.erase r, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hrP).symm
      _ ≤ (1 + 1 / (r : ℚ)) * ∏ x ∈ (P.erase r).filter (fun x => g x ∉ P.erase r), β x :=
          mul_le_mul_of_nonneg_left ih' hr0
      _ ≤ β r * ∏ x ∈ (P.filter (fun r => g r ∉ P)).erase r, β x := key
      _ = ∏ r ∈ P.filter (fun r => g r ∉ P), β r := Finset.mul_prod_erase _ β hrL

private theorem tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a →
    (∀ r ∈ Q, a ≤ r) →
    (∀ r ∈ Q, ∀ r' ∈ Q, r < r' → 2 * r + 1 ≤ r') →
    ∏ r ∈ Q, (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r, hrQ, hrmin⟩ : ∃ r ∈ Q, ∀ p ∈ Q, r ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have har : a ≤ r := hge r hrQ
    have ih' := ih (Q.erase r) (2 * r + 1) (by rw [Finset.card_erase_of_mem hrQ, hcard]; rfl)
      (by omega)
      (fun x hx => hdbl r hrQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hrmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    have har' : (a : ℚ) ≤ r := by exact_mod_cast har
    have hB0 : (0 : ℚ) ≤ ((r : ℚ) + 1) / ((r : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hrQ]
    calc ((r : ℚ) + 1) / ((r : ℚ) - 1) * ∏ x ∈ Q.erase r, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((r : ℚ) + 1) / ((r : ℚ) - 1) *
            ((((2 * r + 1 : ℕ) : ℚ) + 1) / (((2 * r + 1 : ℕ) : ℚ) - 3)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ ((r : ℚ) + 1) / ((r : ℚ) - 3) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

private theorem quad_tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 3 ≤ a →
    (∀ r ∈ Q, a ≤ r) →
    (∀ r ∈ Q, ∀ r' ∈ Q, r < r' → 4 * r + 3 ≤ r') →
    ∏ r ∈ Q, (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤ (3 * (a : ℚ) + 3) / (3 * (a : ℚ) - 5) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    have ha' : (3 : ℚ) ≤ a := by exact_mod_cast ha
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hquad
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r, hrQ, hrmin⟩ : ∃ r ∈ Q, ∀ p ∈ Q, r ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have har : a ≤ r := hge r hrQ
    have ih' := ih (Q.erase r) (4 * r + 3) (by rw [Finset.card_erase_of_mem hrQ, hcard]; rfl)
      (by omega)
      (fun x hx => hquad r hrQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hrmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hquad x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have ha' : (3 : ℚ) ≤ a := by exact_mod_cast ha
    have har' : (a : ℚ) ≤ r := by exact_mod_cast har
    have hB0 : (0 : ℚ) ≤ ((r : ℚ) + 1) / ((r : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hrQ]
    calc ((r : ℚ) + 1) / ((r : ℚ) - 1) * ∏ x ∈ Q.erase r, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((r : ℚ) + 1) / ((r : ℚ) - 1) *
            ((3 * ((4 * r + 3 : ℕ) : ℚ) + 3) / (3 * ((4 * r + 3 : ℕ) : ℚ) - 5)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ (3 * (r : ℚ) + 3) / (3 * (r : ℚ) - 5) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ (3 * (a : ℚ) + 3) / (3 * (a : ℚ) - 5) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

private theorem bernoulli_sub_one_div {m : ℕ} (hm : 2 ≤ m) :
    ∀ k : ℕ, 1 - (k : ℚ) / (m : ℚ) ≤ (1 - 1 / (m : ℚ)) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
    have hpos : (0 : ℚ) ≤ 1 - 1 / (m : ℚ) := by
      have : (1 : ℚ) / m ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have hmul := mul_le_mul_of_nonneg_right ih hpos
    rw [pow_succ]
    have hstep : 1 - ((k + 1 : ℕ) : ℚ) / (m : ℚ) ≤ (1 - (k : ℚ) / (m : ℚ)) * (1 - 1 / (m : ℚ)) := by
      push_cast
      have hsq : (0 : ℚ) ≤ (k : ℚ) / (m : ℚ) * (1 / (m : ℚ)) := by positivity
      linarith [show (1 - (k : ℚ) / (m : ℚ)) * (1 - 1 / (m : ℚ)) =
          1 - ((k : ℚ) + 1) / (m : ℚ) + (k : ℚ) / (m : ℚ) * (1 / (m : ℚ)) by ring]
    exact hstep.trans hmul

private theorem bernoulli_inv_pow {m e : ℕ} (hm : 2 ≤ m) (hge : e + 1 ≤ m) :
    ((m : ℚ) / ((m : ℚ) - 1)) ^ e ≤ (m : ℚ) / ((m : ℚ) - e) := by
  have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have hge' : (e : ℚ) + 1 ≤ m := by exact_mod_cast hge
  have hmpos : (0 : ℚ) < m := by linarith
  have hmme : (0 : ℚ) < (m : ℚ) - e := by linarith
  have hbern := bernoulli_sub_one_div hm e
  have hlhs : 1 - (e : ℚ) / (m : ℚ) = ((m : ℚ) - e) / (m : ℚ) := by field_simp
  have hbase : 1 - 1 / (m : ℚ) = ((m : ℚ) - 1) / (m : ℚ) := by field_simp
  rw [hlhs, hbase] at hbern
  have hdiv_pos : (0 : ℚ) < ((m : ℚ) - e) / (m : ℚ) := div_pos hmme hmpos
  have hrec : ((((m : ℚ) - 1) / (m : ℚ)) ^ e)⁻¹ ≤ (((m : ℚ) - e) / (m : ℚ))⁻¹ :=
    inv_anti₀ hdiv_pos hbern
  have heq1 : ((((m : ℚ) - 1) / (m : ℚ)) ^ e)⁻¹ = ((m : ℚ) / ((m : ℚ) - 1)) ^ e := by
    rw [← inv_pow, inv_div]
  have heq2 : (((m : ℚ) - e) / (m : ℚ))⁻¹ = (m : ℚ) / ((m : ℚ) - e) := inv_div _ _
  rwa [heq1, heq2] at hrec

private theorem exists_minOddFac :
    ∃ g : ℕ → ℕ, ∀ p : ℕ,
      g p ∣ p + 1 ∧
      (g p = 1 → ∃ k, p + 1 = 2 ^ k) ∧
      (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → g p ≤ c) := by
  refine ⟨fun p => Nat.minFac ((p + 1) / 2 ^ (p + 1).factorization 2), fun p => ?_⟩
  beta_reduce
  have hN : p + 1 ≠ 0 := by omega
  have hmul := Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
  have hodvd : (p + 1) / 2 ^ (p + 1).factorization 2 ∣ p + 1 := Dvd.intro_left _ hmul
  refine ⟨(Nat.minFac_dvd _).trans hodvd, ?_, ?_, ?_⟩
  · intro h
    have h1 : (p + 1) / 2 ^ (p + 1).factorization 2 = 1 := Nat.minFac_eq_one_iff.mp h
    exact ⟨(p + 1).factorization 2, by rw [h1, mul_one] at hmul; exact hmul.symm⟩
  · intro h
    have ho1 : (p + 1) / 2 ^ (p + 1).factorization 2 ≠ 1 :=
      fun h' => h (Nat.minFac_eq_one_iff.mpr h')
    refine ⟨Nat.minFac_prime ho1, fun h2 => ?_⟩
    have hd := Nat.minFac_dvd ((p + 1) / 2 ^ (p + 1).factorization 2)
    rw [h2] at hd
    exact Nat.not_dvd_ordCompl Nat.prime_two hN hd
  · intro c hc hc2 hcd
    apply Nat.minFac_le_of_dvd hc.two_le
    have h1 : c ∣ 2 ^ (p + 1).factorization 2 * ((p + 1) / 2 ^ (p + 1).factorization 2) := by
      rw [hmul]; exact hcd
    exact (Nat.Coprime.dvd_mul_left
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes hc Nat.prime_two).mpr hc2))).mp h1

private theorem mersenne_small {r k : ℕ} (hr : r.Prime) (hk : r + 1 = 2 ^ k) (hlt : r < 8191) :
    r = 3 ∨ r = 7 ∨ r = 31 ∨ r = 127 := by
  have hr2 := hr.two_le
  have hk2 : 2 ≤ k := by
    by_contra h
    interval_cases k <;> omega
  have hk13 : k < 13 := by
    by_contra h
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain rfl : r = 2 ^ k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hr)


private theorem weierstrass_one_sub_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℚ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
    have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x s)
    have ih' := ih (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => ha1 i (Finset.mem_insert_of_mem hi))
    have hS0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i hi => ha0 i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hxs, Finset.prod_insert hxs]
    have hmul : (1 - a x) * (1 - ∑ i ∈ s, a i) ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left ih' (by linarith)
    have hstep : 1 - (a x + ∑ i ∈ s, a i) ≤ (1 - a x) * (1 - ∑ i ∈ s, a i) := by
      have hprod : 0 ≤ a x * ∑ i ∈ s, a i := mul_nonneg hx0 hS0
      linarith [show (1 - a x) * (1 - ∑ i ∈ s, a i) =
          1 - (a x + ∑ i ∈ s, a i) + a x * ∑ i ∈ s, a i by ring]
    exact hstep.trans hmul

private theorem prod_inv_one_sub_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℚ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i < 1) (hsum : ∑ i ∈ s, a i < 1) :
    ∏ i ∈ s, (1 / (1 - a i)) ≤ 1 / (1 - ∑ i ∈ s, a i) := by
  have hw := weierstrass_one_sub_le s a ha0 (fun i hi => (ha1 i hi).le)
  have hpos : 0 < 1 - ∑ i ∈ s, a i := by linarith
  have hinv := inv_anti₀ hpos hw
  have hprod : ∏ i ∈ s, (1 / (1 - a i)) = (∏ i ∈ s, (1 - a i))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => one_div _
  rw [hprod, one_div]
  exact hinv

private theorem geom_inv_sum_le {q : ℕ} (hq : 2 ≤ q) (e : ℕ) :
    ∑ i ∈ Finset.range (e + 1), (1 / (q : ℚ)) ^ i ≤ (q : ℚ) / ((q : ℚ) - 1) := by
  have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have hq0 : (q : ℚ) ≠ 0 := by linarith
  have htel : ∀ n : ℕ, ((q : ℚ) - 1) * ∑ i ∈ Finset.range n, (1 / (q : ℚ)) ^ i =
      (q : ℚ) * (1 - (1 / (q : ℚ)) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      field_simp
      ring
  have h1 := htel (e + 1)
  have hpow0 : (0 : ℚ) ≤ (1 / (q : ℚ)) ^ (e + 1) := by positivity
  rw [le_div_iff₀ (by linarith)]
  nlinarith only [h1, hq', hpow0]

private theorem sum_inv_divisors_le : ∀ c : ℕ, c ≠ 0 →
    ∑ d ∈ c.divisors, (1 : ℚ) / (d : ℚ) ≤ ∏ q ∈ c.primeFactors, ((q : ℚ) / ((q : ℚ) - 1)) := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro hc0
    by_cases hc1 : c = 1
    · subst hc1; simp
    · set q := c.minFac
      have hqp : q.Prime := Nat.minFac_prime hc1
      have hq2 : 2 ≤ q := hqp.two_le
      have hqd : q ∣ c := Nat.minFac_dvd c
      set e := c.factorization q
      have he1 : 1 ≤ e := hqp.factorization_pos_of_dvd hc0 hqd
      set c' := c / q ^ e
      have hmul : q ^ e * c' = c := Nat.ordProj_mul_ordCompl_eq_self c q
      have hc'0 : c' ≠ 0 := fun h => hc0 (by rw [← hmul, h, mul_zero])
      have hqnc' : ¬ q ∣ c' := Nat.not_dvd_ordCompl hqp hc0
      have hqpow2 : 2 ≤ q ^ e := by
        calc 2 ≤ q := hq2
          _ = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ e := Nat.pow_le_pow_right hqp.pos he1
      have hc'lt : c' < c := by
        have hc'pos : 1 ≤ c' := Nat.pos_of_ne_zero hc'0
        nlinarith only [hmul, hqpow2, hc'pos]
      have hpf_eq : c.primeFactors = insert q c'.primeFactors := by
        ext p
        simp only [Nat.mem_primeFactors, Finset.mem_insert]
        constructor
        · rintro ⟨hpp, hpd, _⟩
          rw [← hmul] at hpd
          rcases hpp.dvd_mul.mp hpd with h1 | h2
          · left; exact (Nat.prime_dvd_prime_iff_eq hpp hqp).mp (hpp.dvd_of_dvd_pow h1)
          · right; exact ⟨hpp, h2, hc'0⟩
        · rintro (rfl | ⟨hpp, hpd, _⟩)
          · exact ⟨hqp, hqd, hc0⟩
          · exact ⟨hpp, hpd.trans (Dvd.intro_left _ hmul), hc0⟩
      have hqnot : q ∉ c'.primeFactors := fun h => hqnc' (Nat.dvd_of_mem_primeFactors h)
      set S_prod := Finset.range (e + 1) ×ˢ c'.divisors
      have hsub : c.divisors ⊆ S_prod.image (fun x => q ^ x.1 * x.2) := by
        intro d hd
        obtain ⟨hdc, _⟩ := Nat.mem_divisors.mp hd
        have hd0 : d ≠ 0 := fun h => hc0 (zero_dvd_iff.mp (h ▸ hdc))
        set i := d.factorization q
        set d' := d / q ^ i
        have hdmul : q ^ i * d' = d := Nat.ordProj_mul_ordCompl_eq_self d q
        have hqnd' : ¬ q ∣ d' := Nat.not_dvd_ordCompl hqp hd0
        have hi_le : i ≤ e :=
          (hqp.pow_dvd_iff_le_factorization hc0).mp ((Dvd.intro _ hdmul).trans hdc)
        have hd'c' : d' ∣ c' := by
          have hd'c : d' ∣ q ^ e * c' := hmul ▸ (Dvd.intro_left _ hdmul).trans hdc
          have hcopd' : Nat.Coprime d' (q ^ e) := (hqp.coprime_iff_not_dvd.mpr hqnd').symm.pow_right e
          exact (hcopd'.dvd_mul_left).mp hd'c
        exact Finset.mem_image.mpr ⟨(i, d'),
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Nat.mem_divisors.mpr ⟨hd'c', hc'0⟩⟩,
          hdmul⟩
      have hinj : Set.InjOn (fun x : ℕ × ℕ => q ^ x.1 * x.2) (S_prod : Set (ℕ × ℕ)) := by
        rintro ⟨i₁, d₁⟩ h₁ ⟨i₂, d₂⟩ h₂ heq
        dsimp only at heq
        have hd₁c' : d₁ ∣ c' := (Nat.mem_divisors.mp (Finset.mem_product.mp h₁).2).1
        have hd₂c' : d₂ ∣ c' := (Nat.mem_divisors.mp (Finset.mem_product.mp h₂).2).1
        have hd₁0 : d₁ ≠ 0 := fun h => hc'0 (zero_dvd_iff.mp (h ▸ hd₁c'))
        have hd₂0 : d₂ ≠ 0 := fun h => hc'0 (zero_dvd_iff.mp (h ▸ hd₂c'))
        have hqnd₁ : ¬ q ∣ d₁ := fun h => hqnc' (h.trans hd₁c')
        have hqnd₂ : ¬ q ∣ d₂ := fun h => hqnc' (h.trans hd₂c')
        have hf1 : (q ^ i₁ * d₁).factorization q = i₁ := by
          rw [Nat.factorization_mul (pow_ne_zero _ hqp.ne_zero) hd₁0, Finsupp.add_apply,
            hqp.factorization_pow, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hqnd₁, add_zero]
        have hf2 : (q ^ i₂ * d₂).factorization q = i₂ := by
          rw [Nat.factorization_mul (pow_ne_zero _ hqp.ne_zero) hd₂0, Finsupp.add_apply,
            hqp.factorization_pow, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hqnd₂, add_zero]
        have hi : i₁ = i₂ := by rw [← hf1, heq, hf2]
        subst hi
        have hd : d₁ = d₂ := Nat.eq_of_mul_eq_mul_left (pow_pos hqp.pos _) heq
        subst hd
        rfl
      have hsum_le : ∑ d ∈ c.divisors, (1 : ℚ) / (d : ℚ) ≤
          ∑ x ∈ S_prod, (1 : ℚ) / ((q ^ x.1 * x.2 : ℕ) : ℚ) := by
        calc ∑ d ∈ c.divisors, (1 : ℚ) / (d : ℚ)
            ≤ ∑ d ∈ S_prod.image (fun x : ℕ × ℕ => q ^ x.1 * x.2), (1 : ℚ) / (d : ℚ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ = ∑ x ∈ S_prod, (1 : ℚ) / ((q ^ x.1 * x.2 : ℕ) : ℚ) :=
              Finset.sum_image (f := fun d : ℕ => (1 : ℚ) / (d : ℚ)) hinj
      have hsum_fac : ∑ x ∈ S_prod, (1 : ℚ) / ((q ^ x.1 * x.2 : ℕ) : ℚ) =
          (∑ i ∈ Finset.range (e + 1), (1 / (q : ℚ)) ^ i) *
          (∑ d' ∈ c'.divisors, (1 : ℚ) / (d' : ℚ)) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d' _ => ?_
        have hcast : ((q ^ i * d' : ℕ) : ℚ) = (q : ℚ) ^ i * (d' : ℚ) := by push_cast; ring
        rw [hcast, one_div_pow, one_div_mul_one_div]
      have hih := ih c' hc'lt hc'0
      have hgeom := geom_inv_sum_le hq2 e
      have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq2
      rw [hpf_eq, Finset.prod_insert hqnot]
      calc ∑ d ∈ c.divisors, (1 : ℚ) / (d : ℚ)
          ≤ (∑ i ∈ Finset.range (e + 1), (1 / (q : ℚ)) ^ i) *
              (∑ d' ∈ c'.divisors, (1 : ℚ) / (d' : ℚ)) := hsum_fac ▸ hsum_le
        _ ≤ ((q : ℚ) / ((q : ℚ) - 1)) * ∏ p ∈ c'.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) :=
            mul_le_mul hgeom hih (Finset.sum_nonneg fun _ _ => by positivity)
              (div_nonneg (by linarith) (by linarith))

private theorem odd_Ioc_double_card_le (u : ℕ) :
    2 * ((Finset.Ioc u (2 * u)).filter Odd).card ≤ u := by
  have hsub : (Finset.Ioc u (2 * u)).filter Odd ⊆
      (Finset.Ico ((u + 1) / 2) u).image (fun j => 2 * j + 1) := by
    intro n hn
    obtain ⟨hmem, ⟨j, hj⟩⟩ := Finset.mem_filter.mp hn
    obtain ⟨hgt, hle⟩ := Finset.mem_Ioc.mp hmem
    exact Finset.mem_image.mpr ⟨j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hj.symm⟩
  have hc := (Finset.card_le_card hsub).trans (Finset.card_image_le)
  rw [Nat.card_Ico] at hc
  omega

private theorem odd_Ioc_dyadic_card {Q B : ℕ} (hQodd : Odd Q) (hB : 1 ≤ B) :
    2 * ((Finset.Ioc Q (2 ^ B * Q)).filter Odd).card + 1 = (2 ^ B - 1) * Q := by
  obtain ⟨k, rfl⟩ := hQodd
  obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
  set M := 2 ^ B' * (2 * k + 1)
  have hpowM : 2 ^ (B' + 1) * (2 * k + 1) = 2 * M := by dsimp [M]; rw [pow_succ]; ring
  set S_idx := Finset.Ico (k + 1) M
  have heq : (Finset.Ioc (2 * k + 1) (2 ^ (B' + 1) * (2 * k + 1))).filter Odd =
      S_idx.image (fun j => 2 * j + 1) := by
    rw [hpowM]
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image, S_idx, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hgt, hle⟩, ⟨j, rfl⟩⟩
      exact ⟨j, ⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨j, ⟨hlo, hhi⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, ⟨j, rfl⟩⟩
  have hinj : Function.Injective (fun j : ℕ => 2 * j + 1) := by
    intro a b h; dsimp only at h; omega
  rw [heq, Finset.card_image_of_injective _ hinj, Nat.card_Ico]
  have h1 : 1 ≤ 2 ^ B' := Nat.one_le_pow _ _ (by norm_num)
  have hle : k + 1 ≤ M := by
    have hMge : 2 * k + 1 ≤ M := Nat.le_mul_of_pos_left (2 * k + 1) (by omega)
    omega
  have hsub : (2 ^ (B' + 1) - 1) * (2 * k + 1) = 2 * M - (2 * k + 1) := by
    rw [Nat.sub_mul, one_mul, hpowM]
  rw [hsub]
  omega

private theorem dyadic_block_prod_le {Q : ℕ} (hQ5 : 5 ≤ Q) :
    ∀ B : ℕ, ∏ n ∈ (Finset.Ioc Q (2 ^ B * Q)).filter Odd,
        ((Q : ℚ) * (n : ℚ) / ((Q : ℚ) * (n : ℚ) - 1)) ≤
      ((2 * (Q : ℚ)) / (2 * (Q : ℚ) - 1)) ^ B := by
  intro B
  induction B with
  | zero =>
    simp
  | succ B ih =>
    set u := 2 ^ B * Q
    set I_prev := (Finset.Ioc Q u).filter Odd
    set I_blk := (Finset.Ioc u (2 * u)).filter Odd
    have hpow : 2 ^ (B + 1) * Q = 2 * u := by dsimp [u]; rw [pow_succ]; ring
    have hu_ge : Q ≤ u := by
      have h1 : 1 ≤ 2 ^ B := Nat.one_le_pow _ _ (by norm_num)
      exact Nat.le_mul_of_pos_left Q (by omega)
    have hunion : (Finset.Ioc Q (2 ^ (B + 1) * Q)).filter Odd = I_prev ∪ I_blk := by
      ext n
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc, I_prev, I_blk, hpow]
      constructor
      · rintro ⟨⟨hgt, hle⟩, hodd⟩
        by_cases hnu : n ≤ u
        · left; exact ⟨⟨hgt, hnu⟩, hodd⟩
        · right; exact ⟨⟨by omega, hle⟩, hodd⟩
      · rintro (⟨⟨hgt, hle⟩, hodd⟩ | ⟨⟨hgt, hle⟩, hodd⟩)
        · exact ⟨⟨hgt, by omega⟩, hodd⟩
        · exact ⟨⟨by omega, hle⟩, hodd⟩
    have hdisj : Disjoint I_prev I_blk := Finset.disjoint_left.mpr fun n h1 h2 => by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
      omega
    have hblk_le : ∏ n ∈ I_blk, ((Q : ℚ) * (n : ℚ) / ((Q : ℚ) * (n : ℚ) - 1)) ≤
        (2 * (Q : ℚ)) / (2 * (Q : ℚ) - 1) := by
      set M := u * Q
      set k := I_blk.card
      have h2k : 2 * k ≤ u := odd_Ioc_double_card_le u
      have h2Qk : 2 * Q * k ≤ M := by
        calc 2 * Q * k = (2 * k) * Q := by ring
          _ ≤ u * Q := Nat.mul_le_mul_right Q h2k
      have hM2 : 2 ≤ M := by
        calc 2 ≤ 5 * 5 := by norm_num
          _ ≤ u * Q := Nat.mul_le_mul (by omega) hQ5
      have hk1 : k + 1 ≤ M := by
        have h10k : 10 * k ≤ M := by
          calc 10 * k = 2 * 5 * k := by ring
            _ ≤ 2 * Q * k := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hQ5)
            _ ≤ M := h2Qk
        omega
      have hQ' : (5 : ℚ) ≤ Q := by exact_mod_cast hQ5
      have hM' : (2 : ℚ) ≤ M := by exact_mod_cast hM2
      have hk' : (k : ℚ) + 1 ≤ M := by exact_mod_cast hk1
      have h2Qk' : 2 * (Q : ℚ) * (k : ℚ) ≤ (M : ℚ) := by exact_mod_cast h2Qk
      have hstep : ∏ n ∈ I_blk, ((Q : ℚ) * (n : ℚ) / ((Q : ℚ) * (n : ℚ) - 1)) ≤
          ∏ _n ∈ I_blk, ((M : ℚ) / ((M : ℚ) - 1)) := by
        refine Finset.prod_le_prod (fun n hn => ?_) fun n hn => ?_
        · have hng : u < n := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
          have hn' : (5 : ℚ) ≤ n := by exact_mod_cast (by omega : 5 ≤ n)
          exact div_nonneg (by positivity) (by nlinarith only [hQ', hn'])
        · have hng : u < n := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
          have hMn_nat : M ≤ Q * n := by
            calc M = Q * u := by dsimp [M]; ring
              _ ≤ Q * n := Nat.mul_le_mul_left Q (by omega)
          have hMn : (M : ℚ) ≤ (Q : ℚ) * (n : ℚ) := by exact_mod_cast hMn_nat
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith only [hMn]
      rw [Finset.prod_const] at hstep
      have hfrac : (M : ℚ) / ((M : ℚ) - k) ≤ (2 * (Q : ℚ)) / (2 * (Q : ℚ) - 1) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith only [h2Qk']
      exact (hstep.trans (bernoulli_inv_pow hM2 hk1)).trans hfrac
    have hQ' : (5 : ℚ) ≤ Q := by exact_mod_cast hQ5
    have hblk_pos : 0 ≤ ∏ n ∈ I_blk, ((Q : ℚ) * (n : ℚ) / ((Q : ℚ) * (n : ℚ) - 1)) :=
      Finset.prod_nonneg fun n hn => by
        have hng : u < n := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
        have hn' : (5 : ℚ) ≤ n := by exact_mod_cast (by omega : 5 ≤ n)
        exact div_nonneg (by positivity) (by nlinarith only [hQ', hn'])
    rw [hunion, Finset.prod_union hdisj, pow_succ]
    exact mul_le_mul ih hblk_le hblk_pos (pow_nonneg (div_nonneg (by linarith) (by linarith)) B)

private theorem dyadic_prod_le {Q B : ℕ} {P : Finset ℕ}
    (hQ5 : 5 ≤ Q) (hQodd : Odd Q) (hB1 : 1 ≤ B) (hB2Q : B + 1 ≤ 2 * Q)
    (hP : ∀ p ∈ P, Odd p ∧ Q < p)
    (hcard : 2 * P.card + 1 ≤ (2 ^ B - 1) * Q) :
    ∏ p ∈ P, ((Q : ℚ) * (p : ℚ) / ((Q : ℚ) * (p : ℚ) - 1)) ≤
      (2 * (Q : ℚ)) / (2 * (Q : ℚ) - B) := by
  classical
  set Iall := (Finset.Ioc Q (2 ^ B * Q)).filter Odd
  have hIcard : 2 * Iall.card + 1 = (2 ^ B - 1) * Q := odd_Ioc_dyadic_card hQodd hB1
  have hPI : P.card ≤ Iall.card := by omega
  let f : ℕ → ℚ := fun n => (Q : ℚ) * (n : ℚ) / ((Q : ℚ) * (n : ℚ) - 1)
  have hf_pos : ∀ n, Q < n → 0 ≤ f n := fun n hgt => by
    have hQ' : (5 : ℚ) ≤ Q := by exact_mod_cast hQ5
    have hn' : (5 : ℚ) ≤ n := by exact_mod_cast (by omega : 5 ≤ n)
    exact div_nonneg (by positivity) (by nlinarith only [hQ', hn'])
  have hf_anti : ∀ a b : ℕ, 2 ≤ a → a ≤ b → f b ≤ f a := fun a b ha hab => by
    have hQ' : (5 : ℚ) ≤ Q := by exact_mod_cast hQ5
    have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
    have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
    dsimp [f]
    rw [div_le_div_iff₀ (by nlinarith only [hQ', ha', hab']) (by nlinarith only [hQ', ha'])]
    nlinarith only [hQ', hab']
  set M := 2 ^ B * Q
  have hM2 : 2 ≤ M := by
    have h1 : 1 ≤ 2 ^ B := Nat.one_le_pow _ _ (by norm_num)
    have hQM : Q ≤ M := Nat.le_mul_of_pos_left Q (by omega)
    omega
  have hc0_ge1 : (1 : ℚ) ≤ f M := by
    have hQ' : (5 : ℚ) ≤ Q := by exact_mod_cast hQ5
    have hM' : (2 : ℚ) ≤ M := by exact_mod_cast hM2
    dsimp [f]
    rw [one_le_div (by nlinarith only [hQ', hM'])]
    linarith
  have hP_split : ∏ p ∈ P, f p = (∏ p ∈ P \ Iall, f p) * (∏ p ∈ P ∩ Iall, f p) := by
    conv_lhs => rw [← Finset.sdiff_union_inter P Iall]
    exact Finset.prod_union (Finset.disjoint_sdiff_inter P Iall)
  have hI_split : ∏ n ∈ Iall, f n = (∏ n ∈ Iall \ P, f n) * (∏ n ∈ P ∩ Iall, f n) := by
    conv_lhs => rw [← Finset.sdiff_union_inter Iall P]
    rw [Finset.prod_union (Finset.disjoint_sdiff_inter Iall P), Finset.inter_comm]
  have hcard_sdiff : (P \ Iall).card ≤ (Iall \ P).card := by
    have h1 := Finset.card_sdiff_add_card_inter P Iall
    have h2 := Finset.card_sdiff_add_card_inter Iall P
    rw [Finset.inter_comm] at h2
    omega
  have hA_le : ∏ p ∈ P \ Iall, f p ≤ (f M) ^ (P \ Iall).card := by
    calc ∏ p ∈ P \ Iall, f p
        ≤ ∏ _p ∈ P \ Iall, f M := by
          refine Finset.prod_le_prod (fun p hp => hf_pos p (hP p (Finset.mem_sdiff.mp hp).1).2) fun p hp => ?_
          obtain ⟨hpP, hpI⟩ := Finset.mem_sdiff.mp hp
          obtain ⟨hodd, hgt⟩ := hP p hpP
          have hpM : M ≤ p := by
            by_contra hlt
            exact hpI (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, by omega⟩, hodd⟩)
          exact hf_anti M p hM2 hpM
      _ = (f M) ^ (P \ Iall).card := Finset.prod_const _
  have hB_ge : (f M) ^ (Iall \ P).card ≤ ∏ n ∈ Iall \ P, f n := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod (fun _ _ => le_trans (by norm_num) hc0_ge1) fun n hn => ?_
    have hnI := (Finset.mem_sdiff.mp hn).1
    obtain ⟨hgt, hle⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hnI).1
    exact hf_anti n M (by omega) hle
  have hswap : ∏ p ∈ P, f p ≤ ∏ n ∈ Iall, f n := by
    rw [hP_split, hI_split]
    have hinter_pos : 0 ≤ ∏ x ∈ P ∩ Iall, f x :=
      Finset.prod_nonneg fun x hx => hf_pos x (hP x (Finset.mem_inter.mp hx).1).2
    exact mul_le_mul_of_nonneg_right
      ((hA_le.trans (pow_le_pow_right₀ hc0_ge1 hcard_sdiff)).trans hB_ge) hinter_pos
  have hdyad := dyadic_block_prod_le hQ5 B
  have hbern := bernoulli_inv_pow (m := 2 * Q) (e := B) (by omega) hB2Q
  have hcast : ((2 * Q : ℕ) : ℚ) = 2 * (Q : ℚ) := by push_cast; ring
  rw [hcast] at hbern
  exact (hswap.trans hdyad).trans hbern

end RationalBounds

section ModularAndBalance

private theorem two_dvd_succ_of_prime_ne_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 2 ∣ p + 1 := by
  rcases hp.eq_two_or_odd with h | h
  · exact absurd h hp2
  · omega

private theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 := two_dvd_succ_of_prime_ne_two hp hp2
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

private theorem child_cases_self {N d : ℕ} (hN0 : N ≠ 0) (hN : 2 ∣ N)
    (hd : d.Prime) (hd2 : d ≠ 2) (hdN : d ∣ N)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ N → d ≤ r) :
    (∃ i, N = d * 2 ^ i) ∨ 2 * d * d ≤ N := by
  obtain ⟨k, rfl⟩ := hdN
  have hk0 : k ≠ 0 := by rintro rfl; simp at hN0
  have hmul := Nat.ordProj_mul_ordCompl_eq_self k 2
  by_cases ho1 : k / 2 ^ k.factorization 2 = 1
  · left
    refine ⟨k.factorization 2, ?_⟩
    rw [ho1, mul_one] at hmul
    rw [hmul]
  · right
    have hq := Nat.minFac_prime ho1
    have hqo : (k / 2 ^ k.factorization 2).minFac ∣ k / 2 ^ k.factorization 2 := Nat.minFac_dvd _
    have hodd : ¬ 2 ∣ k / 2 ^ k.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two hk0
    have hq2 : (k / 2 ^ k.factorization 2).minFac ≠ 2 := fun h => by
      have h' := hqo; rw [h] at h'; exact hodd h'
    have hok : k / 2 ^ k.factorization 2 ∣ k := Dvd.intro_left _ hmul
    have hopos : 0 < k / 2 ^ k.factorization 2 :=
      Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hmul; exact hk0 hmul.symm
    have hdq : d ≤ (k / 2 ^ k.factorization 2).minFac :=
      hmin _ hq hq2 ((hqo.trans hok).mul_left d)
    have hdo : d ≤ k / 2 ^ k.factorization 2 := hdq.trans (Nat.minFac_le hopos)
    have hcop2d : Nat.Coprime 2 d := (Nat.coprime_primes Nat.prime_two hd).mpr (Ne.symm hd2)
    have h2k : 2 ∣ k := (Nat.Coprime.dvd_mul_left hcop2d).mp hN
    have hcop : Nat.Coprime 2 (k / 2 ^ k.factorization 2) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
    have h2o : 2 * (k / 2 ^ k.factorization 2) ≤ k :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2k hok)
    calc 2 * d * d = d * (2 * d) := by ring
      _ ≤ d * (2 * (k / 2 ^ k.factorization 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hdo)
      _ ≤ d * k := Nat.mul_le_mul_left _ h2o

private theorem R7_basic {p : ℕ} (hp : p.Prime) (h7 : 7 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1)
    (h5 : ¬ 5 ∣ p + 1) (h49 : ¬ 7 ^ 2 ∣ p + 1) (hne : p ≠ 13) : 181 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  have h14 : 14 ∣ p + 1 := by omega
  obtain ⟨j, hj⟩ := h14
  have hj13 : j < 13 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 14 * j - 1 := by omega
  interval_cases j <;> first | omega | (norm_num at hp)

private theorem R13_basic {p : ℕ} (hp : p.Prime) (hd : 13 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 13 ≤ r) : 103 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi3 : i < 3 := by
      by_contra hc; have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> norm_num at hp
  · omega

private theorem R31_no61 {p : ℕ} (hp : p.Prime) (hd : 31 ∣ p + 1) (hne : p ≠ 61)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 31 ≤ r) : 991 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi5 : i < 5 := by
      by_contra hc; have : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> first | exact hne rfl | norm_num at hp
  · omega

private theorem R61 {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 61 ≤ r) : 487 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi3 : i < 3 := by
      by_contra hc; have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> norm_num at hp
  · omega

private theorem R127 {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 127 ≤ r) : 32257 ≤ p := by
  by_contra hlt
  have h2 := two_dvd_succ_of_prime_ne_two hp (by rintro rfl; omega)
  rcases child_cases_self (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi8 : i < 8 := by
      by_contra hc; have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> norm_num at hp
  · omega

private theorem no_sq_dvd_lhs_multi {a c r : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ ¬ x ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * c * ∏ x ∈ S, x)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c) :
    ¬ r ^ 2 ∣ (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        ∏ x ∈ S, (1 + x) := by
  intro hsq
  rw [hbal] at hsq
  have hcop2 : Nat.Coprime (r ^ 2) (2 ^ (a + 1)) :=
    ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow _ _
  have hcopc : Nat.Coprime (r ^ 2) c := (hr.coprime_iff_not_dvd.mpr hrc).pow_left 2
  have hsqS : r ^ 2 ∣ ∏ x ∈ S, x :=
    (Nat.Coprime.dvd_mul_left (hcop2.mul_right hcopc)).mp hsq
  have hrS : r ∈ S := by
    have hd : r ∣ ∏ x ∈ S, x := (dvd_pow_self r (by norm_num)).trans hsqS
    obtain ⟨x, hxS, hrx⟩ := hr.prime.exists_mem_finset_dvd hd
    rwa [(Nat.prime_dvd_prime_iff_eq hr (hS x hxS).1).mp hrx]
  rw [← Finset.mul_prod_erase S (fun x => x) hrS, pow_two] at hsqS
  have hdrest : r ∣ ∏ x ∈ S.erase r, x :=
    (Nat.mul_dvd_mul_iff_left hr.pos).mp hsqS
  obtain ⟨x, hxE, hrx⟩ := hr.prime.exists_mem_finset_dvd hdrest
  exact (Finset.ne_of_mem_erase hxE).symm
    ((Nat.prime_dvd_prime_iff_eq hr (hS x (Finset.mem_of_mem_erase hxE)).1).mp hrx)

private theorem no_sq_dvd_shift_multi {a c r p : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ ¬ x ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * c * ∏ x ∈ S, x)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c) (hp : p ∈ S) : ¬ r ^ 2 ∣ p + 1 := fun h =>
  no_sq_dvd_lhs_multi hS hbal hr hr2 hrc
    (dvd_mul_of_dvd_right ((by rwa [add_comm] : r ^ 2 ∣ 1 + p).trans
      (Finset.dvd_prod_of_mem (fun x => 1 + x) hp)) _)

private theorem mem_S_of_dvd_lhs_multi {a c r : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ ¬ x ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * c * ∏ x ∈ S, x)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c)
    (hd : r ∣ (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        ∏ x ∈ S, (1 + x)) : r ∈ S := by
  rw [hbal] at hd
  have hcop2 : Nat.Coprime r (2 ^ (a + 1)) :=
    ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_right _
  have hcopc : Nat.Coprime r c := hr.coprime_iff_not_dvd.mpr hrc
  have hdS : r ∣ ∏ x ∈ S, x :=
    (Nat.Coprime.dvd_mul_left (hcop2.mul_right hcopc)).mp hd
  obtain ⟨x, hxS, hrx⟩ := hr.prime.exists_mem_finset_dvd hdS
  rwa [(Nat.prime_dvd_prime_iff_eq hr (hS x hxS).1).mp hrx]

private theorem child_mem_S_multi {a c r p : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ ¬ x ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * c * ∏ x ∈ S, x)
    (hp : p ∈ S) (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c) (hd : r ∣ p + 1) : r ∈ S :=
  mem_S_of_dvd_lhs_multi hS hbal hr hr2 hrc
    (dvd_mul_of_dvd_right ((by rwa [add_comm] : r ∣ 1 + p).trans
      (Finset.dvd_prod_of_mem (fun x => 1 + x) hp)) _)

private theorem child_inj_multi {a c r p p' : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ ¬ x ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * c * ∏ x ∈ S, x)
    (hp : p ∈ S) (hp' : p' ∈ S) (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c)
    (hd : r ∣ p + 1) (hd' : r ∣ p' + 1) : p = p' := by
  by_contra hne
  apply no_sq_dvd_lhs_multi hS hbal hr hr2 hrc
  apply dvd_mul_of_dvd_right
  have h1 : r ∣ 1 + p := by rwa [add_comm]
  have h2 : r ∣ 1 + p' := by rwa [add_comm]
  have hp'E : p' ∈ S.erase p := Finset.mem_erase.mpr ⟨Ne.symm hne, hp'⟩
  have hprod : (1 + p) * (1 + p') ∣ ∏ x ∈ S, (1 + x) := by
    rw [← Finset.mul_prod_erase S (fun x => 1 + x) hp]
    exact mul_dvd_mul_left _ (Finset.dvd_prod_of_mem (fun x => 1 + x) hp'E)
  rw [pow_two]
  exact (mul_dvd_mul h1 h2).trans hprod

private theorem seed_disjoint_child_multi {a c r p : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ ¬ x ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * c * ∏ x ∈ S, x)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrc : ¬ r ∣ c) (hseed : r ∣ 2 ^ a + 1) (hp : p ∈ S) :
    ¬ r ∣ p + 1 := by
  intro hd
  apply no_sq_dvd_lhs_multi hS hbal hr hr2 hrc
  have h1 : r ∣ (2 ^ a + 1) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) :=
    dvd_mul_of_dvd_left hseed _
  have h2 : r ∣ ∏ x ∈ S, (1 + x) :=
    (by rwa [add_comm] at hd : r ∣ 1 + p).trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hp)
  rw [pow_two]
  exact mul_dvd_mul h1 h2

private theorem core_leaf_prod_dvd_c {a c : ℕ} {S Lc : Finset ℕ} {g : ℕ → ℕ}
    (hLc_sub : Lc ⊆ S) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p)
    (hLc : ∀ r ∈ Lc, (g r).Prime ∧ g r ≠ 2 ∧ g r ∣ c ∧ g r ∣ r + 1) :
    ∏ r ∈ Lc, g r ∣ c := by
  have hdvd_shift : ∏ r ∈ Lc, g r ∣ ∏ p ∈ S, (1 + p) := by
    have h1 : ∏ r ∈ Lc, g r ∣ ∏ r ∈ Lc, (1 + r) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun r hr => by rw [add_comm]; exact (hLc r hr).2.2.2
    exact h1.trans (Finset.prod_dvd_prod_of_subset Lc S (fun p => 1 + p) hLc_sub)
  have hdvd_lhs : ∏ r ∈ Lc, g r ∣
      (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) * ∏ p ∈ S, (1 + p) :=
    dvd_mul_of_dvd_right hdvd_shift _
  rw [hbal] at hdvd_lhs
  have hcop2 : Nat.Coprime (∏ r ∈ Lc, g r) (2 ^ (a + 1)) :=
    Nat.coprime_prod_left_iff.mpr fun r hr =>
      ((Nat.coprime_primes (hLc r hr).1 Nat.prime_two).mpr (hLc r hr).2.1).pow_right _
  have hcopS : Nat.Coprime (∏ r ∈ Lc, g r) (∏ p ∈ S, p) :=
    Nat.coprime_prod_left_iff.mpr fun r hr =>
      Nat.coprime_prod_right_iff.mpr fun p hp =>
        (Nat.coprime_primes (hLc r hr).1 (hS p hp).1).mpr fun heq =>
          (hS p hp).2.2 (heq ▸ (hLc r hr).2.2.1)
  have hrearr : 2 ^ (a + 1) * c * ∏ p ∈ S, p = c * (2 ^ (a + 1) * ∏ p ∈ S, p) := by ring
  rw [hrearr] at hdvd_lhs
  exact (Nat.Coprime.dvd_mul_right (hcop2.mul_right hcopS)).mp hdvd_lhs

private theorem fiber_card_le_fac {c q : ℕ} {Lc : Finset ℕ} {g : ℕ → ℕ}
    (hc0 : c ≠ 0) (hq : q.Prime) (hdvd : ∏ r ∈ Lc, g r ∣ c) :
    (Lc.filter (fun r => g r = q)).card ≤ c.factorization q := by
  have hsub : Lc.filter (fun r => g r = q) ⊆ Lc := Finset.filter_subset _ _
  have hqpow : q ^ (Lc.filter (fun r => g r = q)).card ∣ ∏ r ∈ Lc, g r := by
    have h1 : ∏ r ∈ Lc.filter (fun r => g r = q), g r = q ^ (Lc.filter (fun r => g r = q)).card := by
      rw [Finset.prod_congr rfl (fun r hr => (Finset.mem_filter.mp hr).2), Finset.prod_const]
    rw [← h1]
    exact Finset.prod_dvd_prod_of_subset _ _ g hsub
  exact (hq.pow_dvd_iff_le_factorization hc0).mp (hqpow.trans hdvd)

private theorem multi_balance_rat {a c : ℕ} {S : Finset ℕ} (hc0 : c ≠ 0)
    (hpos : ∀ p ∈ S, 0 < p)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) :
    ((1 + 1 / (2 : ℚ) ^ a) *
      ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) *
      ∏ p ∈ S, (1 + 1 / (p : ℚ)) = 2 := by
  have hcast : ((2 : ℚ) ^ a + 1) *
      (∏ q ∈ c.primeFactors, (1 + (q : ℚ) ^ c.factorization q)) *
      (∏ p ∈ S, (1 + (p : ℚ))) = (2 : ℚ) ^ (a + 1) * (c : ℚ) * ∏ p ∈ S, (p : ℚ) := by
    have h := congrArg (fun n : ℕ => (n : ℚ)) hbal
    push_cast at h
    exact h
  have hprodS_pos : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have eprodS : ∏ p ∈ S, (1 + 1 / (p : ℚ)) =
      (∏ p ∈ S, (1 + (p : ℚ))) / ∏ p ∈ S, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hpos p hp).ne'
    field_simp
    ring
  have hcfac : (c : ℚ) = ∏ q ∈ c.primeFactors, (q : ℚ) ^ c.factorization q := by
    have h := congrArg (fun n : ℕ => (n : ℚ)) (Nat.prod_factorization_pow_eq_self hc0).symm
    push_cast at h
    exact h
  have eprodC : ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) =
      (∏ q ∈ c.primeFactors, (1 + (q : ℚ) ^ c.factorization q)) / (c : ℚ) := by
    rw [hcfac, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos.ne'
    field_simp
    ring
  have hcpos : (0 : ℚ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc0
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  rw [eprodS, eprodC]
  field_simp
  rw [pow_succ] at hcast
  linarith

end ModularAndBalance

section UnifiedExponentialCollapse

private theorem quad_leaf_bound_q {q : ℕ} {P : Finset ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hP : ∀ r ∈ P, r.Prime ∧ (∃ i, r + 1 = q * 2 ^ i) ∧ r % 3 ≠ 2) :
    ∏ r ∈ P, (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤
      if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4)
      else 3 * (q : ℚ) / (3 * (q : ℚ) - 2) := by
  have hquad : ∀ r ∈ P, ∀ r' ∈ P, r < r' → 4 * r + 3 ≤ r' := by
    intro r hr r' hr' hlt
    obtain ⟨hrp, ⟨i, hi⟩, hr3⟩ := hP r hr
    obtain ⟨hr'p, ⟨j, hj⟩, hr'3⟩ := hP r' hr'
    have hqpos : 0 < q := hq.pos
    have hij : i < j := by
      by_contra hle
      have hpow : 2 ^ j ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := Nat.mul_le_mul_left q hpow
      omega
    have hr_gt3 : 3 < r := by
      have hi1 : 1 ≤ i := by
        by_contra h0
        have hi0 : i = 0 := by omega
        rw [hi0, pow_zero, mul_one] at hi
        have h2 := two_dvd_succ_of_prime_ne_two hrp (by intro h2; rw [h2] at hi; omega)
        have hqodd : q % 2 = 1 := by
          rcases hq.eq_two_or_odd with h | h <;> omega
        omega
      have : 2 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hi1
        simpa using this
      have := Nat.mul_le_mul_left q this
      omega
    have hr_mod1 : r % 3 = 1 := by
      have h3n : r % 3 ≠ 0 := fun h0 => by
        have h3r : 3 ∣ r := Nat.dvd_of_mod_eq_zero h0
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hrp).mp h3r
        omega
      omega
    have hij2 : i + 2 ≤ j := by
      by_contra hlt2
      have hjeq : j = i + 1 := by omega
      rw [hjeq, pow_succ] at hj
      have hr'eq : r' + 1 = 2 * (r + 1) := by linarith
      have hr'0 : r' % 3 = 0 := by omega
      have h3r' : 3 ∣ r' := Nat.dvd_of_mod_eq_zero hr'0
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hr'p).mp h3r'
      omega
    have h4pow : 4 * 2 ^ i ≤ 2 ^ j := by
      calc 4 * 2 ^ i = 2 ^ (i + 2) := by rw [pow_add]; ring
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hij2
    have := Nat.mul_le_mul_left q h4pow
    linarith
  have hq' : (5 : ℚ) ≤ q := by exact_mod_cast hq5
  split_ifs with hq1
  · have hge : ∀ r ∈ P, 2 * q - 1 ≤ r := by
      intro r hr
      obtain ⟨hrp, ⟨i, hi⟩, _⟩ := hP r hr
      have hi1 : 1 ≤ i := by
        by_contra h0
        have hi0 : i = 0 := by omega
        rw [hi0, pow_zero, mul_one] at hi
        have h2 := two_dvd_succ_of_prime_ne_two hrp (by intro h2; rw [h2] at hi; omega)
        have hqodd : q % 2 = 1 := by
          rcases hq.eq_two_or_odd with h | h <;> omega
        omega
      have h2pow : 2 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hi1
        simpa using this
      have := Nat.mul_le_mul_left q h2pow
      omega
    have htb := quad_tail_bound P.card P (2 * q - 1) rfl (by omega) hge hquad
    have hcast : ((2 * q - 1 : ℕ) : ℚ) = 2 * (q : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast] at htb
    have heq : (3 * (2 * (q : ℚ) - 1) + 3) / (3 * (2 * (q : ℚ) - 1) - 5) =
        3 * (q : ℚ) / (3 * (q : ℚ) - 4) := by
      rw [div_eq_div_iff (by linarith) (by linarith)]; ring
    rwa [heq] at htb
  · have hge : ∀ r ∈ P, 4 * q - 1 ≤ r := by
      intro r hr
      obtain ⟨hrp, ⟨i, hi⟩, hr3⟩ := hP r hr
      have hq2 : q % 3 = 2 := by
        have h3n : q % 3 ≠ 0 := fun h0 => by
          have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp (Nat.dvd_of_mod_eq_zero h0)
          omega
        omega
      have hi2 : 2 ≤ i := by
        by_contra hlt2
        interval_cases i
        · rw [pow_zero, mul_one] at hi
          have h2 := two_dvd_succ_of_prime_ne_two hrp (by intro h2; rw [h2] at hi; omega)
          have hqodd : q % 2 = 1 := by
            rcases hq.eq_two_or_odd with h | h <;> omega
          omega
        · rw [pow_one] at hi
          have hr0 : r % 3 = 0 := by omega
          have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hrp).mp (Nat.dvd_of_mod_eq_zero hr0)
          omega
      have h4pow : 4 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hi2
        simpa using this
      have := Nat.mul_le_mul_left q h4pow
      omega
    have htb := quad_tail_bound P.card P (4 * q - 1) rfl (by omega) hge hquad
    have hcast : ((4 * q - 1 : ℕ) : ℚ) = 4 * (q : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast] at htb
    have heq : (3 * (4 * (q : ℚ) - 1) + 3) / (3 * (4 * (q : ℚ) - 1) - 5) =
        3 * (q : ℚ) / (3 * (q : ℚ) - 2) := by
      rw [div_eq_div_iff (by linarith) (by linarith)]; ring
    rwa [heq] at htb

private theorem fiber_quad_bound_q {c q : ℕ} {Lc : Finset ℕ} {g : ℕ → ℕ}
    (hc0 : c ≠ 0) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hLc : ∀ r ∈ Lc, r.Prime ∧ r ≠ 2 ∧ g r ∣ r + 1 ∧
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ∣ r + 1 → g r ≤ d))
    (hdvd : ∏ r ∈ Lc, g r ∣ c) :
    ∏ r ∈ Lc.filter (fun r => g r = q), (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤
      (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4)
       else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
      (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q) := by
  classical
  set F := Lc.filter (fun r => g r = q)
  set P := F.filter (fun r => ∃ i, r + 1 = q * 2 ^ i)
  set Q := F.filter (fun r => ¬ ∃ i, r + 1 = q * 2 ^ i)
  have hsplit : ∏ r ∈ F, (((r : ℚ) + 1) / ((r : ℚ) - 1)) =
      (∏ r ∈ P, (((r : ℚ) + 1) / ((r : ℚ) - 1))) *
      (∏ r ∈ Q, (((r : ℚ) + 1) / ((r : ℚ) - 1))) :=
    (Finset.prod_filter_mul_prod_filter_not F (fun r => ∃ i, r + 1 = q * 2 ^ i)
      (fun r => ((r : ℚ) + 1) / ((r : ℚ) - 1))).symm
  have hP_le : ∏ r ∈ P, (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤
      if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4)
      else 3 * (q : ℚ) / (3 * (q : ℚ) - 2) := by
    apply quad_leaf_bound_q hq hq5
    intro r hr
    have hrF := (Finset.mem_filter.mp hr).1
    have hpow := (Finset.mem_filter.mp hr).2
    have hrLc := (Finset.mem_filter.mp hrF).1
    have hgr := (Finset.mem_filter.mp hrF).2
    obtain ⟨hrp, _, _, hmin⟩ := hLc r hrLc
    refine ⟨hrp, hpow, ?_⟩
    intro hr3
    have h3d : 3 ∣ r + 1 := by omega
    have := hmin 3 (by norm_num) (by norm_num) h3d
    omega
  have hq' : (5 : ℚ) ≤ q := by exact_mod_cast hq5
  have hQ_le : ∏ r ∈ Q, (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤
      ((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q := by
    have hstep : ∏ r ∈ Q, (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤
        ∏ _r ∈ Q, ((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) := by
      refine Finset.prod_le_prod (fun r hr => ?_) fun r hr => ?_
      · have hrp := (hLc r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1
        have hr2 : (2 : ℚ) ≤ r := by exact_mod_cast hrp.two_le
        exact div_nonneg (by linarith) (by linarith)
      · have hrF := (Finset.mem_filter.mp hr).1
        have hnotpow := (Finset.mem_filter.mp hr).2
        have hrLc := (Finset.mem_filter.mp hrF).1
        have hgr := (Finset.mem_filter.mp hrF).2
        obtain ⟨hrp, hr2, hgd, hmin⟩ := hLc r hrLc
        have h2d := two_dvd_succ_of_prime_ne_two hrp hr2
        have hqd : q ∣ r + 1 := hgr ▸ hgd
        have hminq : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∣ r + 1 → q ≤ d := fun d hd hd2 hdd =>
          hgr ▸ hmin d hd hd2 hdd
        have h2qq : 2 * q * q ≤ r + 1 := by
          rcases child_cases_self (Nat.succ_ne_zero r) h2d hq (by omega) hqd hminq with hpow | hge
          · exact absurd hpow hnotpow
          · exact hge
        have h2qq' : 2 * (q : ℚ) ^ 2 ≤ (r : ℚ) + 1 := by
          have : (2 * q * q : ℕ) ≤ r + 1 := h2qq
          have hcast : ((2 * q * q : ℕ) : ℚ) ≤ ((r + 1 : ℕ) : ℚ) := by exact_mod_cast this
          push_cast at hcast
          nlinarith
        rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
        nlinarith
    rw [Finset.prod_const] at hstep
    have hcard : Q.card ≤ c.factorization q :=
      (Finset.card_le_card (Finset.filter_subset _ F)).trans (fiber_card_le_fac hc0 hq hdvd)
    have hbase : (1 : ℚ) ≤ (q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1) := by
      rw [one_le_div (by nlinarith)]; linarith
    exact hstep.trans (pow_le_pow_right₀ hbase hcard)
  have hQ_pos : (0 : ℚ) ≤ ∏ r ∈ Q, (((r : ℚ) + 1) / ((r : ℚ) - 1)) :=
    Finset.prod_nonneg fun r hr => by
      have hrp := (hLc r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1
      have hr2 : (2 : ℚ) ≤ r := by exact_mod_cast hrp.two_le
      exact div_nonneg (by linarith) (by linarith)
  have hP_rhs_pos : (0 : ℚ) ≤
      (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4)
       else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) := by
    split_ifs <;> exact div_nonneg (by linarith) (by linarith)
  rw [hsplit]
  exact mul_le_mul hP_le hQ_le hQ_pos hP_rhs_pos

private theorem quad_fiber_div_bound {d : ℕ} {P : Finset ℕ}
    (hd5 : 5 ≤ d) (hd_odd : Odd d)
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2 ∧ r % 3 ≠ 2 ∧ ∃ i, r + 1 = d * 2 ^ i) :
    ∏ r ∈ P, (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤ 1 / (1 - 4 / (3 * (d : ℚ))) := by
  have hd_pos : 0 < d := by omega
  have hquad : ∀ r ∈ P, ∀ r' ∈ P, r < r' → 4 * r + 3 ≤ r' := by
    intro r hr r' hr' hlt
    obtain ⟨hrp, hr2, hr3, ⟨i, hi⟩⟩ := hP r hr
    obtain ⟨hr'p, _, _, ⟨j, hj⟩⟩ := hP r' hr'
    have hij : i < j := by
      by_contra hle
      have hpow : 2 ^ j ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := Nat.mul_le_mul_left d hpow
      omega
    have hi1 : 1 ≤ i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      rw [hi0, pow_zero, mul_one] at hi
      have h2 := two_dvd_succ_of_prime_ne_two hrp hr2
      obtain ⟨m, hm⟩ := hd_odd
      omega
    have hr_gt3 : 3 < r := by
      have : 2 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hi1
        simpa using this
      have := Nat.mul_le_mul_left d this
      omega
    have hr_mod1 : r % 3 = 1 := by
      have h3n : r % 3 ≠ 0 := fun h0 => by
        have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hrp).mp (Nat.dvd_of_mod_eq_zero h0)
        omega
      omega
    have hij2 : i + 2 ≤ j := by
      by_contra hlt2
      have hjeq : j = i + 1 := by omega
      rw [hjeq, pow_succ] at hj
      have hr'eq : r' + 1 = 2 * (r + 1) := by linarith
      have hr'0 : r' % 3 = 0 := by omega
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hr'p).mp (Nat.dvd_of_mod_eq_zero hr'0)
      omega
    have h4pow : 4 * 2 ^ i ≤ 2 ^ j := by
      calc 4 * 2 ^ i = 2 ^ (i + 2) := by rw [pow_add]; ring
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hij2
    have := Nat.mul_le_mul_left d h4pow
    linarith
  have hge : ∀ r ∈ P, 2 * d - 1 ≤ r := by
    intro r hr
    obtain ⟨hrp, hr2, _, ⟨i, hi⟩⟩ := hP r hr
    have hi1 : 1 ≤ i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      rw [hi0, pow_zero, mul_one] at hi
      have h2 := two_dvd_succ_of_prime_ne_two hrp hr2
      obtain ⟨m, hm⟩ := hd_odd
      omega
    have h2pow : 2 ≤ 2 ^ i := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hi1
      simpa using this
    have := Nat.mul_le_mul_left d h2pow
    omega
  have htb := quad_tail_bound P.card P (2 * d - 1) rfl (by omega) hge hquad
  have hd' : (5 : ℚ) ≤ d := by exact_mod_cast hd5
  have hcast : ((2 * d - 1 : ℕ) : ℚ) = 2 * (d : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at htb
  have heq1 : (3 * (2 * (d : ℚ) - 1) + 3) / (3 * (2 * (d : ℚ) - 1) - 5) =
      (3 * (d : ℚ)) / (3 * (d : ℚ) - 4) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]; ring
  have heq2 : (3 * (d : ℚ)) / (3 * (d : ℚ) - 4) = 1 / (1 - 4 / (3 * (d : ℚ))) := by
    have hsub : 1 - 4 / (3 * (d : ℚ)) = (3 * (d : ℚ) - 4) / (3 * (d : ℚ)) := by
      have hd0 : (3 * (d : ℚ)) ≠ 0 := by linarith
      field_simp
    rw [hsub, one_div_div]
  rwa [heq1, heq2] at htb

private theorem mersenne_tail_le {Q : Finset ℕ}
    (hQ : ∀ r ∈ Q, 8191 ≤ r ∧ ∃ k, r + 1 = 2 ^ k) :
    ∏ r ∈ Q, (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤ 2048 / 2047 := by
  have hdbl : ∀ r ∈ Q, ∀ r' ∈ Q, r < r' → 2 * r + 1 ≤ r' := by
    intro r hr r' hr' hlt
    obtain ⟨_, i, hi⟩ := hQ r hr
    obtain ⟨_, j, hj⟩ := hQ r' hr'
    have hij : i + 1 ≤ j := by
      by_contra hle
      have : 2 ^ j ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hpow : 2 * 2 ^ i ≤ 2 ^ j := by
      calc 2 * 2 ^ i = 2 ^ (i + 1) := by rw [pow_succ]; ring
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hij
    omega
  exact (tail_bound Q.card Q 8191 rfl (by norm_num) (fun r hr => (hQ r hr).1) hdbl).trans (by norm_num)

private theorem g_eq_one_of_pow_two {g : ℕ → ℕ} {p k : ℕ}
    (hg : g p ∣ p + 1 ∧ (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2))
    (hpow : p + 1 = 2 ^ k) : g p = 1 := by
  by_contra hne
  obtain ⟨hgp, hg2⟩ := hg.2 hne
  exact hg2 ((Nat.prime_dvd_prime_iff_eq hgp Nat.prime_two).mp
    (Nat.Prime.dvd_of_dvd_pow hgp (hpow ▸ hg.1)))

private theorem exp_shift_bound_ge1 {c' C1 : ℕ} (hC1 : 4 ≤ C1)
    (hc'_pow : ∀ p ∈ c'.primeFactors, 2 ≤ c'.factorization p)
    (hc'_card : 1 ≤ c'.primeFactors.card)
    (hbig1 : ∀ q ∈ c'.primeFactors, C1 * c'.primeFactors.card ≤ q) :
    ∏ q ∈ c'.primeFactors, (1 + 1 / ((q : ℚ) ^ c'.factorization q)) ≤
      ((C1 : ℚ) ^ 2) / ((C1 : ℚ) ^ 2 - 1) := by
  set ω := c'.primeFactors.card
  set m := C1 * ω
  have hm_ge4 : 4 ≤ m := by
    calc 4 = 4 * 1 := by norm_num
      _ ≤ C1 * ω := Nat.mul_le_mul hC1 hc'_card
  have hm2 : 2 ≤ m ^ 2 := by
    calc 2 ≤ 4 * 4 := by norm_num
      _ ≤ m * m := Nat.mul_le_mul hm_ge4 hm_ge4
      _ = m ^ 2 := (sq m).symm
  have hmω : ω + 1 ≤ m ^ 2 := by
    have h1 : 4 * ω ≤ m := Nat.mul_le_mul_right ω hC1
    have h2 : m ≤ m ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left m (by omega)
    omega
  have hstep : ∏ q ∈ c'.primeFactors, (1 + 1 / ((q : ℚ) ^ c'.factorization q)) ≤
      ∏ _q ∈ c'.primeFactors, (((m ^ 2 : ℕ) : ℚ) / (((m ^ 2 : ℕ) : ℚ) - 1)) := by
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun q hq => ?_
    have hqm : m ≤ q := hbig1 q hq
    have hqm' : (m : ℚ) ≤ q := by exact_mod_cast hqm
    have hm' : (4 : ℚ) ≤ m := by exact_mod_cast hm_ge4
    have hq2_le : (q : ℚ) ^ 2 ≤ (q : ℚ) ^ c'.factorization q :=
      pow_le_pow_right₀ (by linarith) (hc'_pow q hq)
    have hm2_le : ((m ^ 2 : ℕ) : ℚ) ≤ (q : ℚ) ^ 2 := by
      have : m ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hqm 2
      exact_mod_cast this
    have h1 : 1 + 1 / ((q : ℚ) ^ c'.factorization q) ≤ 1 + 1 / ((m ^ 2 : ℕ) : ℚ) := by
      linarith [one_div_le_one_div_of_le (by positivity) (hm2_le.trans hq2_le)]
    have h2 : 1 + 1 / ((m ^ 2 : ℕ) : ℚ) ≤ ((m ^ 2 : ℕ) : ℚ) / (((m ^ 2 : ℕ) : ℚ) - 1) := by
      have hm2' : (2 : ℚ) ≤ (m ^ 2 : ℕ) := by exact_mod_cast hm2
      rw [show 1 + 1 / ((m ^ 2 : ℕ) : ℚ) = (((m ^ 2 : ℕ) : ℚ) + 1) / ((m ^ 2 : ℕ) : ℚ) by field_simp]
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith only [hm2']
    exact h1.trans h2
  rw [Finset.prod_const] at hstep
  have hC1' : (4 : ℚ) ≤ C1 := by exact_mod_cast hC1
  have hω' : (1 : ℚ) ≤ ω := by exact_mod_cast hc'_card
  have hfrac : ((m ^ 2 : ℕ) : ℚ) / (((m ^ 2 : ℕ) : ℚ) - ω) ≤
      ((C1 : ℚ) ^ 2) / ((C1 : ℚ) ^ 2 - 1) := by
    have hmcast : ((m ^ 2 : ℕ) : ℚ) = (C1 : ℚ) ^ 2 * (ω : ℚ) ^ 2 := by dsimp [m]; push_cast; ring
    have hd1 : (0 : ℚ) < (C1 : ℚ) ^ 2 * (ω : ℚ) ^ 2 - ω := by
      have hsq : (16 : ℚ) ≤ (C1 : ℚ) ^ 2 := by nlinarith only [hC1']
      have hprod : 16 * (ω : ℚ) ≤ (C1 : ℚ) ^ 2 * (ω : ℚ) ^ 2 := by nlinarith only [hsq, hω']
      linarith
    have hd2 : (0 : ℚ) < (C1 : ℚ) ^ 2 - 1 := by nlinarith only [hC1']
    rw [hmcast, div_le_div_iff₀ hd1 hd2]
    have hdiff : ((C1 : ℚ) ^ 2) * ((C1 : ℚ) ^ 2 * (ω : ℚ) ^ 2 - (ω : ℚ)) -
        ((C1 : ℚ) ^ 2 * (ω : ℚ) ^ 2) * ((C1 : ℚ) ^ 2 - 1) =
        (C1 : ℚ) ^ 2 * (ω : ℚ) * ((ω : ℚ) - 1) := by ring
    have hnonneg : (0 : ℚ) ≤ (C1 : ℚ) ^ 2 * (ω : ℚ) * ((ω : ℚ) - 1) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  exact (hstep.trans (bernoulli_inv_pow hm2 hmω)).trans hfrac

private theorem exp_pure_bound_ge1 {c' C1 : ℕ} {S Lc' : Finset ℕ} {g : ℕ → ℕ}
    (hC1 : 4 ≤ C1) (hc'_odd : Odd c') (h3c' : ¬ 3 ∣ c') (hc'_card : 1 ≤ c'.primeFactors.card)
    (hbig1 : ∀ q ∈ c'.primeFactors, C1 * c'.primeFactors.card ≤ q)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hg : ∀ p : ℕ, g p ∣ p + 1 ∧ (g p = 1 → ∃ k, p + 1 = 2 ^ k) ∧
      (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2) ∧
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ∣ p + 1 → g p ≤ d))
    (hLc'_sub : Lc' ⊆ S)
    (hLc'_core : ∀ r ∈ Lc', (g r).Prime ∧ g r ≠ 2 ∧ g r ∣ c' ∧ g r ∣ r + 1) :
    ∏ r ∈ Lc'.filter (fun r => (r + 1) / 2 ^ (r + 1).factorization 2 ∣ c'),
        (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤
      (3 * ((C1 : ℚ) - 1)) / (3 * (C1 : ℚ) - 7) := by
  classical
  have hc'0 : c' ≠ 0 := by rintro rfl; obtain ⟨m, hm⟩ := hc'_odd; omega
  set ω := c'.primeFactors.card
  let oddPart : ℕ → ℕ := fun r => (r + 1) / 2 ^ (r + 1).factorization 2
  set Lpure := Lc'.filter (fun r => oddPart r ∣ c')
  have hmap : ∀ r ∈ Lpure, oddPart r ∈ c'.divisors.erase 1 := by
    intro r hr
    obtain ⟨hrLc, hodd_dvd⟩ := Finset.mem_filter.mp hr
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (r + 1) 2
    have hgp := (hLc'_core r hrLc).1
    have hg2 := (hLc'_core r hrLc).2.1
    have hgd := (hLc'_core r hrLc).2.2.2
    have hg_odd : g r ∣ oddPart r := by
      have h1 : g r ∣ 2 ^ (r + 1).factorization 2 * oddPart r := by
        change g r ∣ 2 ^ (r + 1).factorization 2 * ((r + 1) / 2 ^ (r + 1).factorization 2)
        rw [hmul]; exact hgd
      exact (Nat.Coprime.dvd_mul_left
        (Nat.Coprime.pow_right _ ((Nat.coprime_primes hgp Nat.prime_two).mpr hg2))).mp h1
    have hne1 : oddPart r ≠ 1 := fun h1 => by rw [h1] at hg_odd; exact hgp.not_dvd_one hg_odd
    exact Finset.mem_erase.mpr ⟨hne1, Nat.mem_divisors.mpr ⟨hodd_dvd, hc'0⟩⟩
  have hfib : ∏ r ∈ Lpure, (((r : ℚ) + 1) / ((r : ℚ) - 1)) =
      ∏ d ∈ c'.divisors.erase 1, ∏ r ∈ Lpure.filter (fun r => oddPart r = d),
        (((r : ℚ) + 1) / ((r : ℚ) - 1)) :=
    (Finset.prod_fiberwise_of_maps_to hmap (fun r => ((r : ℚ) + 1) / ((r : ℚ) - 1))).symm
  have hfib_le : ∏ d ∈ c'.divisors.erase 1, ∏ r ∈ Lpure.filter (fun r => oddPart r = d),
        (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤
      ∏ d ∈ c'.divisors.erase 1, (1 / (1 - 4 / (3 * (d : ℚ)))) := by
    refine Finset.prod_le_prod (fun d _ => Finset.prod_nonneg fun r hr => ?_) fun d hd => ?_
    · have hrS := hLc'_sub (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
      have hr2 : (2 : ℚ) ≤ r := by exact_mod_cast (hS r hrS).1.two_le
      exact div_nonneg (by linarith) (by linarith)
    · obtain ⟨hd1, hdmem⟩ := Finset.mem_erase.mp hd
      have hdc : d ∣ c' := (Nat.mem_divisors.mp hdmem).1
      have hd_odd : Odd d := by
        obtain ⟨m, hm⟩ := hc'_odd
        refine Nat.odd_iff.mpr ?_
        by_contra h
        have h2c : 2 ∣ c' := (Nat.dvd_of_mod_eq_zero (by omega : d % 2 = 0)).trans hdc
        obtain ⟨r, hr⟩ := h2c
        omega
      have hd3 : ¬ 3 ∣ d := fun h => h3c' (h.trans hdc)
      have hd5 : 5 ≤ d := by
        have h3m : d % 3 ≠ 0 := fun h => hd3 (Nat.dvd_of_mod_eq_zero h)
        obtain ⟨m, hm⟩ := hd_odd
        omega
      apply quad_fiber_div_bound hd5 hd_odd
      intro r hr
      obtain ⟨hrP, hrd⟩ := Finset.mem_filter.mp hr
      have hrLc := (Finset.mem_filter.mp hrP).1
      have hrS := hLc'_sub hrLc
      have hgr_ge5 : 5 ≤ g r := by
        have hgp := (hLc'_core r hrLc).1
        have hg2 := (hLc'_core r hrLc).2.1
        have hg3 : g r ≠ 3 := fun h => h3c' (h ▸ (hLc'_core r hrLc).2.2.1)
        have := hgp.two_le
        by_contra hlt
        have h4 : g r = 4 := by omega
        rw [h4] at hgp
        norm_num at hgp
      have hr3 : r % 3 ≠ 2 := fun h2 => by
        have := (hg r).2.2.2 3 (by norm_num) (by norm_num) (by omega)
        omega
      refine ⟨(hS r hrS).1, (hS r hrS).2, hr3, (r + 1).factorization 2, ?_⟩
      have hmul := Nat.ordProj_mul_ordCompl_eq_self (r + 1) 2
      change 2 ^ (r + 1).factorization 2 * oddPart r = r + 1 at hmul
      rw [hrd, mul_comm] at hmul
      exact hmul.symm
  have hC1' : (4 : ℚ) ≤ C1 := by exact_mod_cast hC1
  have hprod_pf : ∏ q ∈ c'.primeFactors, ((q : ℚ) / ((q : ℚ) - 1)) ≤
      (C1 : ℚ) / ((C1 : ℚ) - 1) := by
    set m := C1 * ω
    have hm_ge4 : 4 ≤ m := by
      calc 4 = 4 * 1 := by norm_num
        _ ≤ C1 * ω := Nat.mul_le_mul hC1 hc'_card
    have hm2 : 2 ≤ m := by omega
    have hmω : ω + 1 ≤ m := by
      have : 4 * ω ≤ m := Nat.mul_le_mul_right ω hC1
      omega
    have hstep : ∏ q ∈ c'.primeFactors, ((q : ℚ) / ((q : ℚ) - 1)) ≤
        ∏ _q ∈ c'.primeFactors, ((m : ℚ) / ((m : ℚ) - 1)) := by
      refine Finset.prod_le_prod (fun q hq => ?_) fun q hq => ?_
      · have hq' : (4 : ℚ) ≤ q := by exact_mod_cast (hm_ge4.trans (hbig1 q hq))
        exact div_nonneg (by linarith) (by linarith)
      · have hqm : (m : ℚ) ≤ q := by exact_mod_cast hbig1 q hq
        have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm2
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith only [hqm]
    rw [Finset.prod_const] at hstep
    have hωpos : (0 : ℚ) < ω := by exact_mod_cast (by omega : 0 < ω)
    have heq : (m : ℚ) / ((m : ℚ) - ω) = (C1 : ℚ) / ((C1 : ℚ) - 1) := by
      have hmcast : (m : ℚ) = (C1 : ℚ) * (ω : ℚ) := by dsimp [m]; push_cast; ring
      have hd : (0 : ℚ) < (C1 : ℚ) * (ω : ℚ) - ω := by nlinarith only [hC1', hωpos]
      rw [hmcast, div_eq_div_iff (ne_of_gt hd) (by linarith)]
      ring
    exact (hstep.trans (bernoulli_inv_pow hm2 hmω)).trans (le_of_eq heq)
  have hsum_er : ∑ d ∈ c'.divisors.erase 1, (4 : ℚ) / (3 * (d : ℚ)) ≤ 4 / (3 * ((C1 : ℚ) - 1)) := by
    have h1mem : 1 ∈ c'.divisors := Nat.mem_divisors.mpr ⟨one_dvd c', hc'0⟩
    have hsum_div := (sum_inv_divisors_le c' hc'0).trans hprod_pf
    have hsplit1 : (1 : ℚ) + ∑ d ∈ c'.divisors.erase 1, (1 : ℚ) / (d : ℚ) =
        ∑ d ∈ c'.divisors, (1 : ℚ) / (d : ℚ) := by
      have := Finset.add_sum_erase c'.divisors (fun d => (1 : ℚ) / (d : ℚ)) h1mem
      simpa using this
    have hinv_le : ∑ d ∈ c'.divisors.erase 1, (1 : ℚ) / (d : ℚ) ≤ 1 / ((C1 : ℚ) - 1) := by
      have h1 : (C1 : ℚ) / ((C1 : ℚ) - 1) - 1 = 1 / ((C1 : ℚ) - 1) := by
        rw [div_sub_one (by linarith)]; ring
      linarith
    have hrew : ∑ d ∈ c'.divisors.erase 1, (4 : ℚ) / (3 * (d : ℚ)) =
        (4 / 3 : ℚ) * ∑ d ∈ c'.divisors.erase 1, (1 : ℚ) / (d : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by rw [div_mul_div_comm, mul_one]
    rw [hrew]
    have hmul := mul_le_mul_of_nonneg_left hinv_le (by norm_num : (0 : ℚ) ≤ 4 / 3)
    have heq4 : (4 / 3 : ℚ) * (1 / ((C1 : ℚ) - 1)) = 4 / (3 * ((C1 : ℚ) - 1)) := by
      rw [div_mul_div_comm, mul_one]
    linarith
  have hsum_lt1 : ∑ d ∈ c'.divisors.erase 1, (4 : ℚ) / (3 * (d : ℚ)) < 1 := by
    have hlt : (4 : ℚ) / (3 * ((C1 : ℚ) - 1)) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    linarith
  have hw := prod_inv_one_sub_le (c'.divisors.erase 1) (fun d => (4 : ℚ) / (3 * (d : ℚ)))
    (fun _ _ => by positivity)
    (fun d hd => by
      obtain ⟨hd1, hdmem⟩ := Finset.mem_erase.mp hd
      have hdc : d ∣ c' := (Nat.mem_divisors.mp hdmem).1
      have hd0 : d ≠ 0 := fun h => hc'0 (zero_dvd_iff.mp (h ▸ hdc))
      have hd2 : 2 ≤ d := by omega
      have hd' : (2 : ℚ) ≤ d := by exact_mod_cast hd2
      rw [div_lt_one (by linarith)]; linarith)
    hsum_lt1
  have hfinal : 1 / (1 - ∑ d ∈ c'.divisors.erase 1, (4 : ℚ) / (3 * (d : ℚ))) ≤
      (3 * ((C1 : ℚ) - 1)) / (3 * (C1 : ℚ) - 7) := by
    have hpos1 : (0 : ℚ) < 1 - 4 / (3 * ((C1 : ℚ) - 1)) := by
      have : (4 : ℚ) / (3 * ((C1 : ℚ) - 1)) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    have hanti : 1 / (1 - ∑ d ∈ c'.divisors.erase 1, (4 : ℚ) / (3 * (d : ℚ))) ≤
        1 / (1 - 4 / (3 * ((C1 : ℚ) - 1))) :=
      one_div_le_one_div_of_le hpos1 (by linarith)
    have heq : 1 / (1 - 4 / (3 * ((C1 : ℚ) - 1))) = (3 * ((C1 : ℚ) - 1)) / (3 * (C1 : ℚ) - 7) := by
      have hsub : 1 - 4 / (3 * ((C1 : ℚ) - 1)) = (3 * (C1 : ℚ) - 7) / (3 * ((C1 : ℚ) - 1)) := by
        rw [one_sub_div (by linarith)]; ring
      rw [hsub, one_div_div]
    rwa [heq] at hanti
  exact ((hfib ▸ hfib_le).trans hw).trans hfinal

private theorem exp_mix_bound_ge1_p0 {c c' p0 k0 a C1 C2 : ℕ} {S Lc' : Finset ℕ} {g : ℕ → ℕ}
    (hp0 : p0.Prime) (hp0_ne2 : p0 ≠ 2) (hp0_lt : p0 < C1)
    (hC2 : 2 ≤ C2) (hC2_le : C2 ≤ C1)
    (hc_eq : c = p0 ^ k0 * c') (hc'_odd : Odd c') (h3c' : ¬ 3 ∣ c')
    (hc'_card : 1 ≤ c'.primeFactors.card)
    (hbig : ∀ q ∈ c'.primeFactors,
      C1 * c'.primeFactors.card ≤ q ∧
      2 * (∑ p ∈ c'.primeFactors, c'.factorization p) + 1 ≤ (2 ^ (q / C2) - 1) * q)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p)
    (hg : ∀ p : ℕ, g p ∣ p + 1 ∧ (g p = 1 → ∃ k, p + 1 = 2 ^ k) ∧
      (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2) ∧
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ∣ p + 1 → g p ≤ d))
    (hLc'_sub : Lc' ⊆ S)
    (hLc'_core : ∀ r ∈ Lc', (g r).Prime ∧ g r ≠ 2 ∧ g r ∣ c' ∧ g r ∣ r + 1)
    (hdvd_c' : ∏ r ∈ Lc', g r ∣ c') :
    ∏ r ∈ Lc'.filter (fun r => ¬ (r + 1) / 2 ^ (r + 1).factorization 2 ∣ c'),
        (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤
      (2 * (C2 : ℚ)) / (2 * (C2 : ℚ) - 1) := by
  classical
  have hc'0 : c' ≠ 0 := by rintro rfl; obtain ⟨m, hm⟩ := hc'_odd; omega
  set Ω' := ∑ p ∈ c'.primeFactors, c'.factorization p
  have hne : c'.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  set Q := c'.primeFactors.min' hne
  have hQ_mem : Q ∈ c'.primeFactors := Finset.min'_mem c'.primeFactors hne
  have hQ_le : ∀ q ∈ c'.primeFactors, Q ≤ q := fun q hq => Finset.min'_le c'.primeFactors q hq
  have hQp : Q.Prime := Nat.prime_of_mem_primeFactors hQ_mem
  have hQd : Q ∣ c' := Nat.dvd_of_mem_primeFactors hQ_mem
  have hQ2 : Q ≠ 2 := fun h2 => by
    rw [h2] at hQd; obtain ⟨m, hm⟩ := hc'_odd; obtain ⟨t, ht⟩ := hQd; omega
  have hQodd : Odd Q := by
    rcases hQp.eq_two_or_odd with h | h; exact absurd h hQ2; exact Nat.odd_iff.mpr h
  have hQ_big := hbig Q hQ_mem
  have hC1_le_Q : C1 ≤ Q := by
    calc C1 = C1 * 1 := by ring
      _ ≤ C1 * c'.primeFactors.card := Nat.mul_le_mul_left C1 hc'_card
      _ ≤ Q := hQ_big.1
  have hQ5 : 5 ≤ Q := by
    have hQ3 : Q ≠ 3 := fun h3 => h3c' (h3 ▸ hQd)
    obtain ⟨m, hm⟩ := hQodd
    have := hQp.two_le
    omega
  set B := Q / C2
  have hB1 : 1 ≤ B := Nat.div_pos (by omega) (by omega)
  have hC2B : C2 * B ≤ Q := Nat.mul_div_le Q C2
  have hB2Q : B + 1 ≤ 2 * Q := by
    have : 2 * B ≤ Q := by
      calc 2 * B ≤ C2 * B := Nat.mul_le_mul_right B hC2
        _ ≤ Q := hC2B
    omega
  let oddPart : ℕ → ℕ := fun r => (r + 1) / 2 ^ (r + 1).factorization 2
  set Lmix := Lc'.filter (fun r => ¬ oddPart r ∣ c')
  have hLc'_card : Lc'.card ≤ Ω' := by
    have hmap : ∀ r ∈ Lc', g r ∈ c'.primeFactors := fun r hr =>
      Nat.mem_primeFactors.mpr ⟨(hLc'_core r hr).1, (hLc'_core r hr).2.2.1, hc'0⟩
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    exact Finset.sum_le_sum fun q hq =>
      fiber_card_le_fac hc'0 (Nat.prime_of_mem_primeFactors hq) hdvd_c'
  have hex_out : ∀ r ∈ Lmix, ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c ∧ p ∣ r + 1 := by
    intro r hr
    obtain ⟨hrLc, hndvd'⟩ := Finset.mem_filter.mp hr
    have hrS := hLc'_sub hrLc
    set m := oddPart r
    have hm_dvd_r1 : m ∣ r + 1 := Dvd.intro_left _ (Nat.ordProj_mul_ordCompl_eq_self (r + 1) 2)
    have hm0 : m ≠ 0 := fun h => by
      have := Nat.ordProj_mul_ordCompl_eq_self (r + 1) 2
      change 2 ^ (r + 1).factorization 2 * m = r + 1 at this
      rw [h, mul_zero] at this
      omega
    have h2nm : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero r)
    have hQ_le_g : Q ≤ g r := hQ_le (g r)
      (Nat.mem_primeFactors.mpr ⟨(hLc'_core r hrLc).1, (hLc'_core r hrLc).2.2.1, hc'0⟩)
    have hp0nm : ¬ p0 ∣ m := fun hp0m => by
      have hle := (hg r).2.2.2 p0 hp0 hp0_ne2 (hp0m.trans hm_dvd_r1)
      omega
    have hndvd : ¬ m ∣ c := fun hmc => by
      rw [hc_eq] at hmc
      have hcop_p0 : Nat.Coprime m (p0 ^ k0) :=
        ((hp0.coprime_iff_not_dvd.mpr hp0nm).symm).pow_right k0
      exact hndvd' ((hcop_p0.dvd_mul_left).mp hmc)
    by_contra hnone
    push Not at hnone
    have hall_c : ∀ p ∈ m.primeFactors, p ∣ c := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      have hp2 : p ≠ 2 := fun h => h2nm (h ▸ hpd)
      by_contra hpnc
      exact hnone p hpp hp2 hpnc (hpd.trans hm_dvd_r1)
    have hcop2 : Nat.Coprime m (2 ^ (a + 1)) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr h2nm).symm.pow_right _
    have hcopS : Nat.Coprime m (∏ x ∈ S, x) :=
      Nat.coprime_prod_right_iff.mpr fun x hx =>
        ((hS x hx).1.coprime_iff_not_dvd.mpr fun hxm =>
          (hS x hx).2.2 (hall_c x (Nat.mem_primeFactors.mpr ⟨(hS x hx).1, hxm, hm0⟩))).symm
    have hmdvd_lhs : m ∣ (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        ∏ x ∈ S, (1 + x) :=
      dvd_mul_of_dvd_right ((by rwa [add_comm] : m ∣ 1 + r).trans
        (Finset.dvd_prod_of_mem (fun x => 1 + x) hrS)) _
    rw [hbal] at hmdvd_lhs
    have hrearr : 2 ^ (a + 1) * c * ∏ x ∈ S, x = c * (2 ^ (a + 1) * ∏ x ∈ S, x) := by ring
    rw [hrearr] at hmdvd_lhs
    exact hndvd ((Nat.Coprime.dvd_mul_right (hcop2.mul_right hcopS)).mp hmdvd_lhs)
  let pick : ℕ → ℕ := fun r =>
    if h : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c ∧ p ∣ r + 1 then Classical.choose h else 0
  have hpick : ∀ r ∈ Lmix, (pick r).Prime ∧ pick r ≠ 2 ∧ ¬ pick r ∣ c ∧ pick r ∣ r + 1 := by
    intro r hr
    have h := hex_out r hr
    dsimp [pick]
    rw [dif_pos h]
    exact Classical.choose_spec h
  have hinj : Set.InjOn pick (Lmix : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    obtain ⟨hp, hp2, hpnc, hpd₁⟩ := hpick r₁ hr₁
    have hpd₂ : pick r₁ ∣ r₂ + 1 := heq ▸ (hpick r₂ hr₂).2.2.2
    exact child_inj_multi hS hbal (hLc'_sub (Finset.mem_filter.mp hr₁).1)
      (hLc'_sub (Finset.mem_filter.mp hr₂).1) hp hp2 hpnc hpd₁ hpd₂
  set P := Lmix.image pick
  have hP_card : P.card ≤ Ω' := by
    rw [Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card (Finset.filter_subset _ Lc')).trans hLc'_card
  have hc'_dvd_c : c' ∣ c := Dvd.intro_left _ hc_eq.symm
  have hP_prop : ∀ p ∈ P, Odd p ∧ Q < p := by
    intro p hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hpp, hp2, hpnc, hpd⟩ := hpick r hr
    have hrLc := (Finset.mem_filter.mp hr).1
    have hgr_le : g r ≤ pick r := (hg r).2.2.2 (pick r) hpp hp2 hpd
    have hQ_le_g : Q ≤ g r := hQ_le (g r)
      (Nat.mem_primeFactors.mpr ⟨(hLc'_core r hrLc).1, (hLc'_core r hrLc).2.2.1, hc'0⟩)
    have hne : g r ≠ pick r := fun h => hpnc (h ▸ ((hLc'_core r hrLc).2.2.1.trans hc'_dvd_c))
    have hpodd : Odd (pick r) := by
      rcases hpp.eq_two_or_odd with h | h; exact absurd h hp2; exact Nat.odd_iff.mpr h
    exact ⟨hpodd, by omega⟩
  have hQ' : (5 : ℚ) ≤ Q := by exact_mod_cast hQ5
  have hmix_le : ∏ r ∈ Lmix, (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤
      ∏ p ∈ P, ((Q : ℚ) * (p : ℚ) / ((Q : ℚ) * (p : ℚ) - 1)) := by
    calc ∏ r ∈ Lmix, (((r : ℚ) + 1) / ((r : ℚ) - 1))
        ≤ ∏ r ∈ Lmix, ((Q : ℚ) * (pick r : ℚ) / ((Q : ℚ) * (pick r : ℚ) - 1)) := by
          refine Finset.prod_le_prod (fun r hr => ?_) fun r hr => ?_
          · have hrS := hLc'_sub (Finset.mem_filter.mp hr).1
            have hr2 : (2 : ℚ) ≤ r := by exact_mod_cast (hS r hrS).1.two_le
            exact div_nonneg (by linarith) (by linarith)
          · have hrLc := (Finset.mem_filter.mp hr).1
            have hrS := hLc'_sub hrLc
            obtain ⟨hpp, hp2, hpnc, hpd⟩ := hpick r hr
            have h2d := two_dvd_succ_of_prime_ne_two (hS r hrS).1 (hS r hrS).2.1
            have hgp := (hLc'_core r hrLc).1
            have hg2 := (hLc'_core r hrLc).2.1
            have hgd := (hLc'_core r hrLc).2.2.2
            have hne : g r ≠ pick r := fun h => hpnc (h ▸ ((hLc'_core r hrLc).2.2.1.trans hc'_dvd_c))
            have hcop1 : Nat.Coprime 2 (g r) := (Nat.coprime_primes Nat.prime_two hgp).mpr hg2.symm
            have h2g_dvd : 2 * g r ∣ r + 1 := hcop1.mul_dvd_of_dvd_of_dvd h2d hgd
            have hcop2 : Nat.Coprime (2 * g r) (pick r) :=
              ((Nat.coprime_primes Nat.prime_two hpp).mpr hp2.symm).mul_left
                ((Nat.coprime_primes hgp hpp).mpr hne)
            have h2gp_dvd : 2 * g r * pick r ∣ r + 1 := hcop2.mul_dvd_of_dvd_of_dvd h2g_dvd hpd
            have h2gp_le : 2 * g r * pick r ≤ r + 1 := Nat.le_of_dvd (Nat.succ_pos r) h2gp_dvd
            have hQ_le_g : Q ≤ g r := hQ_le (g r)
              (Nat.mem_primeFactors.mpr ⟨hgp, (hLc'_core r hrLc).2.2.1, hc'0⟩)
            have h2Qp : 2 * Q * pick r ≤ r + 1 :=
              (Nat.mul_le_mul_right (pick r) (Nat.mul_le_mul_left 2 hQ_le_g)).trans h2gp_le
            have h2Qp' : 2 * (Q : ℚ) * (pick r : ℚ) ≤ (r : ℚ) + 1 := by exact_mod_cast h2Qp
            have hp' : (2 : ℚ) ≤ pick r := by exact_mod_cast hpp.two_le
            have hQp_ge10 : (10 : ℚ) ≤ (Q : ℚ) * (pick r : ℚ) := by nlinarith only [hQ', hp']
            rw [div_le_div_iff₀ (by linarith) (by linarith)]
            nlinarith only [h2Qp']
      _ = ∏ p ∈ P, ((Q : ℚ) * (p : ℚ) / ((Q : ℚ) * (p : ℚ) - 1)) :=
          (Finset.prod_image (f := fun p : ℕ => (Q : ℚ) * (p : ℚ) / ((Q : ℚ) * (p : ℚ) - 1)) hinj).symm
  have hdyad := dyadic_prod_le hQ5 hQodd hB1 hB2Q hP_prop (by have := hQ_big.2; omega)
  have hQ_C2 : (2 * (Q : ℚ)) / (2 * (Q : ℚ) - B) ≤ (2 * (C2 : ℚ)) / (2 * (C2 : ℚ) - 1) := by
    have hC2' : (2 : ℚ) ≤ C2 := by exact_mod_cast hC2
    have hC2B' : (C2 : ℚ) * (B : ℚ) ≤ (Q : ℚ) := by exact_mod_cast hC2B
    have hB2Q' : (B : ℚ) + 1 ≤ 2 * (Q : ℚ) := by exact_mod_cast hB2Q
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith only [hC2B']
  exact (hmix_le.trans hdyad).trans hQ_C2

private theorem exp_core_leaf_bound_ge1_p0 {c c' p0 k0 a C1 C2 : ℕ} {S Lc' : Finset ℕ} {g : ℕ → ℕ}
    (hp0 : p0.Prime) (hp0_ne2 : p0 ≠ 2) (hp0_lt : p0 < C1)
    (hC1 : 4 ≤ C1) (hC2 : 2 ≤ C2) (hC2_le : C2 ≤ C1)
    (hc_eq : c = p0 ^ k0 * c') (hc'_odd : Odd c') (h3c' : ¬ 3 ∣ c')
    (hc'_pow : ∀ p ∈ c'.primeFactors, 2 ≤ c'.factorization p)
    (hc'_card : 1 ≤ c'.primeFactors.card)
    (hbig : ∀ q ∈ c'.primeFactors,
      C1 * c'.primeFactors.card ≤ q ∧
      2 * (∑ p ∈ c'.primeFactors, c'.factorization p) + 1 ≤ (2 ^ (q / C2) - 1) * q)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p)
    (hg : ∀ p : ℕ, g p ∣ p + 1 ∧ (g p = 1 → ∃ k, p + 1 = 2 ^ k) ∧
      (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2) ∧
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ∣ p + 1 → g p ≤ d))
    (hLc'_sub : Lc' ⊆ S)
    (hLc'_core : ∀ r ∈ Lc', (g r).Prime ∧ g r ≠ 2 ∧ g r ∣ c' ∧ g r ∣ r + 1)
    (hdvd_c' : ∏ r ∈ Lc', g r ∣ c') :
    (∏ q ∈ c'.primeFactors, (1 + 1 / ((q : ℚ) ^ c'.factorization q))) *
      (∏ r ∈ Lc', (((r : ℚ) + 1) / ((r : ℚ) - 1))) ≤
    (((C1 : ℚ) ^ 2) / ((C1 : ℚ) ^ 2 - 1)) *
      ((3 * ((C1 : ℚ) - 1)) / (3 * (C1 : ℚ) - 7)) *
      ((2 * (C2 : ℚ)) / (2 * (C2 : ℚ) - 1)) := by
  classical
  have hP1 := exp_shift_bound_ge1 hC1 hc'_pow hc'_card (fun q hq => (hbig q hq).1)
  have hP2 := exp_pure_bound_ge1 hC1 hc'_odd h3c' hc'_card (fun q hq => (hbig q hq).1)
    (fun p hp => ⟨(hS p hp).1, (hS p hp).2.1⟩) hg hLc'_sub hLc'_core
  have hP3 := exp_mix_bound_ge1_p0 hp0 hp0_ne2 hp0_lt hC2 hC2_le hc_eq hc'_odd h3c' hc'_card hbig
    hS hbal hg hLc'_sub hLc'_core hdvd_c'
  have hsplit : ∏ r ∈ Lc', (((r : ℚ) + 1) / ((r : ℚ) - 1)) =
      (∏ r ∈ Lc'.filter (fun r => (r + 1) / 2 ^ (r + 1).factorization 2 ∣ c'),
        (((r : ℚ) + 1) / ((r : ℚ) - 1))) *
      (∏ r ∈ Lc'.filter (fun r => ¬ (r + 1) / 2 ^ (r + 1).factorization 2 ∣ c'),
        (((r : ℚ) + 1) / ((r : ℚ) - 1))) :=
    (Finset.prod_filter_mul_prod_filter_not Lc'
      (fun r => (r + 1) / 2 ^ (r + 1).factorization 2 ∣ c')
      (fun r => ((r : ℚ) + 1) / ((r : ℚ) - 1))).symm
  have hP2_pos : 0 ≤ ∏ r ∈ Lc'.filter (fun r => (r + 1) / 2 ^ (r + 1).factorization 2 ∣ c'),
      (((r : ℚ) + 1) / ((r : ℚ) - 1)) :=
    Finset.prod_nonneg fun r hr => by
      have hrS := hLc'_sub (Finset.mem_filter.mp hr).1
      have hr2 : (2 : ℚ) ≤ r := by exact_mod_cast (hS r hrS).1.two_le
      exact div_nonneg (by linarith) (by linarith)
  have hP3_pos : 0 ≤ ∏ r ∈ Lc'.filter (fun r => ¬ (r + 1) / 2 ^ (r + 1).factorization 2 ∣ c'),
      (((r : ℚ) + 1) / ((r : ℚ) - 1)) :=
    Finset.prod_nonneg fun r hr => by
      have hrS := hLc'_sub (Finset.mem_filter.mp hr).1
      have hr2 : (2 : ℚ) ≤ r := by exact_mod_cast (hS r hrS).1.two_le
      exact div_nonneg (by linarith) (by linarith)
  have hC1' : (4 : ℚ) ≤ C1 := by exact_mod_cast hC1
  have h1pos : 0 ≤ ((C1 : ℚ) ^ 2) / ((C1 : ℚ) ^ 2 - 1) :=
    div_nonneg (by positivity) (by nlinarith only [hC1'])
  have h2pos : 0 ≤ (3 * ((C1 : ℚ) - 1)) / (3 * (C1 : ℚ) - 7) :=
    div_nonneg (by linarith) (by linarith)
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul (mul_le_mul hP1 hP2 hP2_pos h1pos) hP3 hP3_pos (mul_nonneg h1pos h2pos)

private theorem graham_mod8_4_not3 {c a : ℕ} {S : Finset ℕ} {b3 : ℚ}
    (hc_odd : Odd c) (h3c : ¬ 3 ∣ c) (h17c : 17 ∣ c)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p)
    (hcase :
      (b3 = 56 / 41 ∧ (∀ p ∈ S, 3 ∣ p + 1 → p ∣ 2 ^ a + 1 ∧ 41 ≤ p)) ∨
      (b3 = 64 / 45 ∧ (∀ p ∈ S, 3 ∣ p + 1 → 23 ≤ p))) :
    let M := b3 * (if 7 ∣ c then (1 : ℚ) else 64 / 51) *
      (if 31 ∣ c then (1 : ℚ) else 256 / 243) *
      (if 127 ∣ c then (1 : ℚ) else 127 / 126) * (2048 / 2047)
    ((2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ a) * M *
      ∏ q ∈ c.primeFactors, ((1 + 1 / ((q : ℚ) ^ c.factorization q)) *
        (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4)
         else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
        (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q))) ∧
    (∀ c' C1 C2 : ℕ, 17 < C1 → 2 ≤ C2 → C2 ≤ C1 →
      c = 17 ^ c.factorization 17 * c' → ¬ 17 ∣ c' →
      (∀ p ∈ c'.primeFactors, 2 ≤ c'.factorization p) →
      1 ≤ c'.primeFactors.card →
      (∀ q ∈ c'.primeFactors,
        C1 * c'.primeFactors.card ≤ q ∧
        2 * (∑ p ∈ c'.primeFactors, c'.factorization p) + 1 ≤ (2 ^ (q / C2) - 1) * q) →
      (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ a) * M *
        ((1 + 1 / ((17 : ℚ) ^ c.factorization 17)) * (51 / 49) * ((289 / 288 : ℚ) ^ c.factorization 17)) *
        ((((C1 : ℚ) ^ 2) / ((C1 : ℚ) ^ 2 - 1)) *
         ((3 * ((C1 : ℚ) - 1)) / (3 * (C1 : ℚ) - 7)) *
         ((2 * (C2 : ℚ)) / (2 * (C2 : ℚ) - 1)))) := by
  classical
  have hc0 : c ≠ 0 := by rintro rfl; obtain ⟨m, hm⟩ := hc_odd; omega
  obtain ⟨g, hg⟩ := exists_minOddFac
  let β : ℕ → ℚ := fun p =>
    if p = 3 then b3
    else if p = 7 then 64 / 51
    else if p = 13 then 56 / 51
    else if p = 31 then 256 / 243
    else if p = 61 then 248 / 243
    else if p = 127 then 127 / 126
    else if 3 ∣ p + 1 then
      if b3 = 56 / 41 then 1 + 1 / (p : ℚ) else 2 * ((p : ℚ) + 1) / (2 * (p : ℚ) - 1)
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hβ_base : ∀ p ∈ S, 1 + 1 / (p : ℚ) ≤ β p := by
    intro p hp
    have hp2 : 2 ≤ p := (hS p hp).1.two_le
    have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp2
    dsimp [β]
    split_ifs with h3 h7 h13 h31 h61 h127 h3p hb
    · subst h3; rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
    · subst h7; norm_num
    · subst h13; norm_num
    · subst h31; norm_num
    · subst h61; norm_num
    · subst h127; norm_num
    · exact le_rfl
    · rw [show (1 : ℚ) + 1 / (p : ℚ) = ((p : ℚ) + 1) / (p : ℚ) by field_simp]
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith only [hp']
    · exact one_add_le_B hp2
  have hβ_le_B : ∀ p ∈ S, p ≠ 3 → p ≠ 7 → p ≠ 31 → p ≠ 127 →
      β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp h3 h7 h31 h127
    have hp2 : 2 ≤ p := (hS p hp).1.two_le
    have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp2
    dsimp [β]
    rw [if_neg h3, if_neg h7, if_neg h31, if_neg h127]
    split_ifs with h13 h61 h3p hb
    · subst h13; norm_num
    · subst h61; norm_num
    · exact one_add_le_B hp2
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith only [hp']
    · exact le_rfl
  have hβ_step : ∀ p ∈ S, g p ∈ S → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p) := by
    intro p hp hgp
    have hp_prime := (hS p hp).1
    have hp_ne2 := (hS p hp).2.1
    have hgp_ne1 : g p ≠ 1 := fun h1 => by have := (hS _ hgp).1.two_le; omega
    have hgp_prime := (hS _ hgp).1
    have hgp_ne2 := (hS _ hgp).2.1
    have hgp_nc := (hS _ hgp).2.2
    have hp_ne3 : p ≠ 3 := fun h => hgp_ne1 (h ▸ g_eq_one_of_pow_two ⟨(hg 3).1, (hg 3).2.2.1⟩ (by norm_num : 3 + 1 = 2 ^ 2))
    have hp_ne7 : p ≠ 7 := fun h => hgp_ne1 (h ▸ g_eq_one_of_pow_two ⟨(hg 7).1, (hg 7).2.2.1⟩ (by norm_num : 7 + 1 = 2 ^ 3))
    have hp_ne31 : p ≠ 31 := fun h => hgp_ne1 (h ▸ g_eq_one_of_pow_two ⟨(hg 31).1, (hg 31).2.2.1⟩ (by norm_num : 31 + 1 = 2 ^ 5))
    have hp_ne127 : p ≠ 127 := fun h => hgp_ne1 (h ▸ g_eq_one_of_pow_two ⟨(hg 127).1, (hg 127).2.2.1⟩ (by norm_num : 127 + 1 = 2 ^ 7))
    by_cases hg3 : g p = 3
    · rw [hg3]
      have h3p : 3 ∣ p + 1 := hg3 ▸ (hg p).1
      have hp_ne13 : p ≠ 13 := fun h => by rw [h] at h3p; omega
      have hp_ne61 : p ≠ 61 := fun h => by rw [h] at h3p; omega
      have hβ3 : β 3 = b3 := by simp [β]
      have hβp : β p = if b3 = 56 / 41 then 1 + 1 / (p : ℚ) else 2 * ((p : ℚ) + 1) / (2 * (p : ℚ) - 1) := by
        dsimp [β]
        rw [if_neg hp_ne3, if_neg hp_ne7, if_neg hp_ne13, if_neg hp_ne31,
          if_neg hp_ne61, if_neg hp_ne127, if_pos h3p]
      rw [hβ3, hβp]
      rcases hcase with ⟨rfl, hnl⟩ | ⟨rfl, hlk⟩
      · rw [if_pos rfl]
        have hp41 : (41 : ℚ) ≤ p := by exact_mod_cast (hnl p hp h3p).2
        have hinv : 1 / (p : ℚ) ≤ 1 / 41 := one_div_le_one_div_of_le (by norm_num) hp41
        norm_num at hinv ⊢
        linarith
      · rw [if_neg (by norm_num)]
        have hp23 : (23 : ℚ) ≤ p := by exact_mod_cast hlk p hp h3p
        have hrew : (1 + 1 / ((3 : ℕ) : ℚ)) * (2 * ((p : ℚ) + 1) / (2 * (p : ℚ) - 1)) =
            (8 * ((p : ℚ) + 1)) / (3 * (2 * (p : ℚ) - 1)) := by
          push_cast
          rw [show (1 : ℚ) + 1 / 3 = 4 / 3 by norm_num, div_mul_div_comm]
          congr 1; ring
        rw [hrew, div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
    · by_cases hg7 : g p = 7
      · rw [hg7]
        have hβ7 : β 7 = 64 / 51 := by simp [β]
        rw [hβ7]
        by_cases hp13 : p = 13
        · subst hp13; dsimp [β]; norm_num
        · have h3n : ¬ 3 ∣ p + 1 := fun h => by
            have := (hg p).2.2.2 3 (by norm_num) (by norm_num) h; omega
          have h5n : ¬ 5 ∣ p + 1 := fun h => by
            have := (hg p).2.2.2 5 (by norm_num) (by norm_num) h; omega
          have h49n : ¬ 7 ^ 2 ∣ p + 1 :=
            no_sq_dvd_shift_multi hS hbal (by norm_num) (by norm_num) (hg7 ▸ hgp_nc) hp
          have hp181 := R7_basic hp_prime (hg7 ▸ (hg p).1) h3n h5n h49n hp13
          exact step_ge (by norm_num) hp181 (hβ_le_B p hp hp_ne3 hp_ne7 hp_ne31 hp_ne127) (by norm_num)
      · by_cases hg13 : g p = 13
        · rw [hg13]
          have hβ13 : β 13 = 56 / 51 := by simp [β]
          rw [hβ13]
          have hp103 := R13_basic hp_prime (hg13 ▸ (hg p).1) (fun r hr hr2 hrd =>
            hg13 ▸ (hg p).2.2.2 r hr hr2 hrd)
          exact step_ge (by norm_num) hp103 (hβ_le_B p hp hp_ne3 hp_ne7 hp_ne31 hp_ne127) (by norm_num)
        · by_cases hg31 : g p = 31
          · rw [hg31]
            have hβ31 : β 31 = 256 / 243 := by simp [β]
            rw [hβ31]
            by_cases hp61 : p = 61
            · subst hp61; dsimp [β]; norm_num
            · have hp991 := R31_no61 hp_prime (hg31 ▸ (hg p).1) hp61 (fun r hr hr2 hrd =>
                hg31 ▸ (hg p).2.2.2 r hr hr2 hrd)
              exact step_ge (by norm_num) hp991 (hβ_le_B p hp hp_ne3 hp_ne7 hp_ne31 hp_ne127) (by norm_num)
          · by_cases hg61 : g p = 61
            · rw [hg61]
              have hβ61 : β 61 = 248 / 243 := by simp [β]
              rw [hβ61]
              have hp487 := R61 hp_prime (hg61 ▸ (hg p).1) (fun r hr hr2 hrd =>
                hg61 ▸ (hg p).2.2.2 r hr hr2 hrd)
              exact step_ge (by norm_num) hp487 (hβ_le_B p hp hp_ne3 hp_ne7 hp_ne31 hp_ne127) (by norm_num)
            · by_cases hg127 : g p = 127
              · rw [hg127]
                have hβ127 : β 127 = 127 / 126 := by simp [β]
                rw [hβ127]
                have hp32257 := R127 hp_prime (hg127 ▸ (hg p).1) (fun r hr hr2 hrd =>
                  hg127 ▸ (hg p).2.2.2 r hr hr2 hrd)
                exact step_ge (by norm_num) hp32257 (hβ_le_B p hp hp_ne3 hp_ne7 hp_ne31 hp_ne127) (by norm_num)
              · by_cases hg3d : 3 ∣ g p + 1
                · rcases hcase with ⟨rfl, hnl⟩ | ⟨rfl, hlk⟩
                  · exact absurd (hg p).1
                      (seed_disjoint_child_multi hS hbal hgp_prime hgp_ne2 hgp_nc (hnl (g p) hgp hg3d).1 hp)
                  · have hgp23 : 23 ≤ g p := hlk (g p) hgp hg3d
                    have hβgp : β (g p) = 2 * (((g p : ℕ) : ℚ) + 1) / (2 * ((g p : ℕ) : ℚ) - 1) := by
                      dsimp [β]
                      rw [if_neg hg3, if_neg hg7, if_neg hg13, if_neg hg31,
                        if_neg hg61, if_neg hg127, if_pos hg3d, if_neg (by norm_num)]
                    rw [hβgp]
                    have h2d := two_dvd_succ_of_prime_ne_two hp_prime hp_ne2
                    have hcop : Nat.Coprime 2 (g p) :=
                      (Nat.coprime_primes Nat.prime_two hgp_prime).mpr hgp_ne2.symm
                    obtain ⟨k, hk⟩ := hcop.mul_dvd_of_dvd_of_dvd h2d (hg p).1
                    have hk2 : 2 ≤ k := by
                      by_contra hlt
                      have hk_eq : k = 1 := by
                        by_contra hne1
                        have hk0 : k = 0 := by omega
                        rw [hk0, mul_zero] at hk
                        omega
                      rw [hk_eq, mul_one] at hk
                      have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
                      have hp3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp_prime).mp h3p).symm
                      omega
                    have h4gp : 4 * g p ≤ p + 1 := by
                      calc 4 * g p = 2 * g p * 2 := by ring
                        _ ≤ 2 * g p * k := Nat.mul_le_mul_left _ hk2
                        _ = p + 1 := hk.symm
                    have h4gp' : 4 * ((g p : ℕ) : ℚ) ≤ (p : ℚ) + 1 := by exact_mod_cast h4gp
                    have hgp23' : (23 : ℚ) ≤ g p := by exact_mod_cast hgp23
                    have hstep_B : (1 + 1 / ((g p : ℕ) : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
                        2 * (((g p : ℕ) : ℚ) + 1) / (2 * ((g p : ℕ) : ℚ) - 1) := by
                      have h1 : (1 + 1 / ((g p : ℕ) : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) =
                          ((((g p : ℕ) : ℚ) + 1) * ((p : ℚ) + 1)) / (((g p : ℕ) : ℚ) * ((p : ℚ) - 1)) := by
                        rw [show (1 : ℚ) + 1 / ((g p : ℕ) : ℚ) = (((g p : ℕ) : ℚ) + 1) / ((g p : ℕ) : ℚ) by
                              have hgp0 : ((g p : ℕ) : ℚ) ≠ 0 := by linarith
                              field_simp,
                          div_mul_div_comm]
                      rw [h1, div_le_div_iff₀ (by nlinarith only [hgp23', h4gp']) (by linarith)]
                      nlinarith only [h4gp', hgp23']
                    exact (mul_le_mul_of_nonneg_left
                      (hβ_le_B p hp hp_ne3 hp_ne7 hp_ne31 hp_ne127) (by positivity)).trans hstep_B
                · have hβgp : β (g p) = ((g p : ℚ) + 1) / ((g p : ℚ) - 1) := by
                    dsimp [β]
                    rw [if_neg hg3, if_neg hg7, if_neg hg13, if_neg hg31,
                      if_neg hg61, if_neg hg127, if_neg hg3d]
                  rw [hβgp]
                  exact (mul_le_mul_of_nonneg_left
                    (hβ_le_B p hp hp_ne3 hp_ne7 hp_ne31 hp_ne127) (by positivity)).trans
                    (B_step hgp_prime.two_le (two_mul_le hgp_prime hgp_ne2 hp_prime hp_ne2 (hg p).1))
  have hpos : ∀ p ∈ S, 0 < p := fun p hp => (hS p hp).1.pos
  have hlt : ∀ p ∈ S, g p ∈ S → g p < p := fun p hp hgp => by
    have h2 : 2 * g p ≤ p + 1 := two_mul_le (hS _ hgp).1 (hS _ hgp).2.1 (hS p hp).1 (hS p hp).2.1 (hg p).1
    have hgp3 : 3 ≤ g p := by have := (hS _ hgp).1.two_le; have := (hS _ hgp).2.1; omega
    omega
  have hinj : ∀ p ∈ S, ∀ p' ∈ S, g p ∈ S → g p = g p' → p = p' := fun p hp p' hp' hgp heq =>
    child_inj_multi hS hbal hp hp' (hS _ hgp).1 (hS _ hgp).2.1 (hS _ hgp).2.2
      (hg p).1 (heq ▸ (hg p').1)
  have hpb := path_bound g β S.card S rfl hpos hlt hinj hβ_base hβ_step
  set L := S.filter (fun r => g r ∉ S)
  set LM := S.filter (fun r => g r ∉ S ∧ g r = 1)
  set Lc := S.filter (fun r => g r ∉ S ∧ g r ≠ 1)
  have hL_split : ∏ r ∈ L, β r = (∏ r ∈ LM, β r) * (∏ r ∈ Lc, β r) := by
    have hLM_eq : L.filter (fun r => g r = 1) = LM := by ext r; simp [L, LM, and_assoc]
    have hLc_eq : L.filter (fun r => g r ≠ 1) = Lc := by ext r; simp [L, Lc, and_assoc]
    rw [← hLM_eq, ← hLc_eq]
    exact (Finset.prod_filter_mul_prod_filter_not L (fun r => g r = 1) β).symm
  have hLc_sub : Lc ⊆ S := fun r hr => (Finset.mem_filter.mp hr).1
  have hLc_core : ∀ r ∈ Lc, (g r).Prime ∧ g r ≠ 2 ∧ g r ∣ c ∧ g r ∣ r + 1 := by
    intro r hr
    obtain ⟨hrS, hgnS, hg1⟩ := Finset.mem_filter.mp hr
    obtain ⟨hgp, hg2⟩ := (hg r).2.2.1 hg1
    refine ⟨hgp, hg2, ?_, (hg r).1⟩
    by_contra hnc
    exact hgnS (child_mem_S_multi hS hbal hrS hgp hg2 hnc (hg r).1)
  have hdvd_c : ∏ r ∈ Lc, g r ∣ c := core_leaf_prod_dvd_c hLc_sub hS hbal hLc_core
  have hβ_pos : ∀ r ∈ S, 0 ≤ β r := fun r hr => by
    have : (0 : ℚ) ≤ 1 + 1 / (r : ℚ) := by positivity
    linarith [hβ_base r hr]
  set M : ℚ := b3 * (if 7 ∣ c then (1 : ℚ) else 64 / 51) *
    (if 31 ∣ c then (1 : ℚ) else 256 / 243) *
    (if 127 ∣ c then (1 : ℚ) else 127 / 126) * (2048 / 2047)
  have hb3_ge1 : (1 : ℚ) ≤ b3 := by rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hM_pos : 0 ≤ M := by
    dsimp [M]
    have hb3_pos : (0 : ℚ) ≤ b3 := by linarith
    by_cases h7 : 7 ∣ c <;> by_cases h31 : 31 ∣ c <;> by_cases h127 : 127 ∣ c <;>
      simp [h7, h31, h127] <;> positivity
  have hLM_bound : ∏ r ∈ LM, β r ≤ M := by
    have hsplitM : ∏ r ∈ LM, β r =
        (∏ r ∈ LM.filter (fun r => r < 8191), β r) *
        (∏ r ∈ LM.filter (fun r => ¬ r < 8191), β r) :=
      (Finset.prod_filter_mul_prod_filter_not LM (fun r => r < 8191) β).symm
    have htail : ∏ r ∈ LM.filter (fun r => ¬ r < 8191), β r ≤ 2048 / 2047 := by
      have hcongr : ∏ r ∈ LM.filter (fun r => ¬ r < 8191), β r =
          ∏ r ∈ LM.filter (fun r => ¬ r < 8191), (((r : ℚ) + 1) / ((r : ℚ) - 1)) := by
        refine Finset.prod_congr rfl fun r hr => ?_
        have hrge : 8191 ≤ r := by have := (Finset.mem_filter.mp hr).2; omega
        obtain ⟨k, hk⟩ := (hg r).2.1 (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.2
        have h3nr : ¬ 3 ∣ r + 1 := fun h3 => by
          rw [hk] at h3
          exact absurd (Nat.prime_three.dvd_of_dvd_pow h3) (by norm_num)
        dsimp [β]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg h3nr]
      rw [hcongr]
      exact mersenne_tail_le fun r hr => by
        have hrge : 8191 ≤ r := by have := (Finset.mem_filter.mp hr).2; omega
        exact ⟨hrge, (hg r).2.1 (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.2⟩
    have htail_pos : (0 : ℚ) ≤ ∏ r ∈ LM.filter (fun r => ¬ r < 8191), β r :=
      Finset.prod_nonneg fun r hr => hβ_pos r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
    have hβ_ge1_all : ∀ r ∈ ({3, 7, 31, 127} : Finset ℕ), (1 : ℚ) ≤ β r := by
      intro r hr; simp at hr
      rcases hr with rfl | rfl | rfl | rfl
      · simpa [β] using hb3_ge1
      · dsimp [β]; norm_num
      · dsimp [β]; norm_num
      · dsimp [β]; norm_num
    let Bset : Finset ℕ := (if 7 ∣ c then ∅ else {7}) ∪ (if 31 ∣ c then ∅ else {31}) ∪
      (if 127 ∣ c then ∅ else {127}) ∪ {3}
    have hsub_small : LM.filter (fun r => r < 8191) ⊆ Bset := by
      intro r hr
      have hlt := (Finset.mem_filter.mp hr).2
      have hrLM := (Finset.mem_filter.mp hr).1
      have hrS := (Finset.mem_filter.mp hrLM).1
      obtain ⟨k, hk⟩ := (hg r).2.1 (Finset.mem_filter.mp hrLM).2.2
      rcases mersenne_small (hS r hrS).1 hk hlt with rfl | rfl | rfl | rfl
      · simp [Bset]
      · simp [Bset, (hS 7 hrS).2.2]
      · simp [Bset, (hS 31 hrS).2.2]
      · simp [Bset, (hS 127 hrS).2.2]
    have hBsub : Bset ⊆ {3, 7, 31, 127} := by
      intro r hr; dsimp [Bset] at hr; split_ifs at hr <;> simp at hr ⊢ <;> omega
    have hsmall_le : ∏ r ∈ LM.filter (fun r => r < 8191), β r ≤ ∏ r ∈ Bset, β r :=
      Finset.prod_le_prod_of_subset_of_one_le hsub_small
        (fun r hr => le_trans (by norm_num) (hβ_ge1_all r (hBsub (hsub_small hr))))
        (fun r hr _ => hβ_ge1_all r (hBsub hr))
    have hBset_eq : ∏ r ∈ Bset, β r = b3 * (if 7 ∣ c then (1 : ℚ) else 64 / 51) *
        (if 31 ∣ c then (1 : ℚ) else 256 / 243) * (if 127 ∣ c then (1 : ℚ) else 127 / 126) := by
      dsimp [Bset]
      by_cases h7 : 7 ∣ c <;> by_cases h31 : 31 ∣ c <;> by_cases h127 : 127 ∣ c <;>
        simp [h7, h31, h127, β] <;> ring
    have hBset_pos : (0 : ℚ) ≤ ∏ r ∈ Bset, β r :=
      Finset.prod_nonneg fun r hr => le_trans (by norm_num) (hβ_ge1_all r (hBsub hr))
    rw [hsplitM]
    calc (∏ r ∈ LM.filter (fun r => r < 8191), β r) * (∏ r ∈ LM.filter (fun r => ¬ r < 8191), β r)
        ≤ (∏ r ∈ Bset, β r) * (2048 / 2047) := mul_le_mul hsmall_le htail htail_pos hBset_pos
      _ = M := by rw [hBset_eq]
  have hLc_le_B : ∏ r ∈ Lc, β r ≤ ∏ r ∈ Lc, (((r : ℚ) + 1) / ((r : ℚ) - 1)) :=
    Finset.prod_le_prod (fun r hr => hβ_pos r (hLc_sub hr)) fun r hr => by
      have hrS := hLc_sub hr
      have hgn1 : g r ≠ 1 := (Finset.mem_filter.mp hr).2.2
      have hr3 : r ≠ 3 := fun h => hgn1 (h ▸ g_eq_one_of_pow_two ⟨(hg 3).1, (hg 3).2.2.1⟩ (by norm_num : 3 + 1 = 2 ^ 2))
      have hr7 : r ≠ 7 := fun h => hgn1 (h ▸ g_eq_one_of_pow_two ⟨(hg 7).1, (hg 7).2.2.1⟩ (by norm_num : 7 + 1 = 2 ^ 3))
      have hr31 : r ≠ 31 := fun h => hgn1 (h ▸ g_eq_one_of_pow_two ⟨(hg 31).1, (hg 31).2.2.1⟩ (by norm_num : 31 + 1 = 2 ^ 5))
      have hr127 : r ≠ 127 := fun h => hgn1 (h ▸ g_eq_one_of_pow_two ⟨(hg 127).1, (hg 127).2.2.1⟩ (by norm_num : 127 + 1 = 2 ^ 7))
      exact hβ_le_B r hrS hr3 hr7 hr31 hr127
  have hLc_pos : (0 : ℚ) ≤ ∏ r ∈ Lc, β r := Finset.prod_nonneg fun r hr => hβ_pos r (hLc_sub hr)
  have hS_le : ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤ M * ∏ r ∈ Lc, (((r : ℚ) + 1) / ((r : ℚ) - 1)) := by
    calc ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤ ∏ r ∈ L, β r := hpb
      _ = (∏ r ∈ LM, β r) * (∏ r ∈ Lc, β r) := hL_split
      _ ≤ M * ∏ r ∈ Lc, (((r : ℚ) + 1) / ((r : ℚ) - 1)) := mul_le_mul hLM_bound hLc_le_B hLc_pos hM_pos
  have hEq := multi_balance_rat hc0 hpos hbal
  have hpref_pos : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ a) *
      ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)
  have h2_le_raw : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ a) * M *
      ((∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) *
       (∏ r ∈ Lc, (((r : ℚ) + 1) / ((r : ℚ) - 1)))) := by
    calc (2 : ℚ)
        = ((1 + 1 / (2 : ℚ) ^ a) *
            ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) *
            ∏ p ∈ S, (1 + 1 / (p : ℚ)) := hEq.symm
      _ ≤ ((1 + 1 / (2 : ℚ) ^ a) *
            ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) *
            (M * ∏ r ∈ Lc, (((r : ℚ) + 1) / ((r : ℚ) - 1))) :=
          mul_le_mul_of_nonneg_left hS_le hpref_pos
      _ = (1 + 1 / (2 : ℚ) ^ a) * M *
            ((∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) *
              ∏ r ∈ Lc, (((r : ℚ) + 1) / ((r : ℚ) - 1))) := by ring
  have hLc_info : ∀ r ∈ Lc, r.Prime ∧ r ≠ 2 ∧ g r ∣ r + 1 ∧
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ∣ r + 1 → g r ≤ d) := fun r hr =>
    ⟨(hS r (hLc_sub hr)).1, (hS r (hLc_sub hr)).2.1, (hg r).1, (hg r).2.2.2⟩
  constructor
  · have hmap : ∀ r ∈ Lc, g r ∈ c.primeFactors := fun r hr =>
      Nat.mem_primeFactors.mpr ⟨(hLc_core r hr).1, (hLc_core r hr).2.2.1, hc0⟩
    have hLc_fiber : ∏ r ∈ Lc, (((r : ℚ) + 1) / ((r : ℚ) - 1)) =
        ∏ q ∈ c.primeFactors, ∏ r ∈ Lc.filter (fun r => g r = q), (((r : ℚ) + 1) / ((r : ℚ) - 1)) :=
      (Finset.prod_fiberwise_of_maps_to hmap (fun r => ((r : ℚ) + 1) / ((r : ℚ) - 1))).symm
    have hLc_bound : ∏ r ∈ Lc, (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤
        ∏ q ∈ c.primeFactors,
          ((if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4)
            else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
           (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) := by
      rw [hLc_fiber]
      refine Finset.prod_le_prod (fun q _ => Finset.prod_nonneg fun r hr => ?_) fun q hq => ?_
      · have hrp := (hS r (hLc_sub (Finset.mem_filter.mp hr).1)).1
        have hr2 : (2 : ℚ) ≤ r := by exact_mod_cast hrp.two_le
        exact div_nonneg (by linarith) (by linarith)
      · have hqp := Nat.prime_of_mem_primeFactors hq
        have hqd := Nat.dvd_of_mem_primeFactors hq
        have hq2 : q ≠ 2 := by rintro rfl; obtain ⟨m, hm⟩ := hc_odd; obtain ⟨t, ht⟩ := hqd; omega
        have hq3 : q ≠ 3 := fun h => h3c (h ▸ hqd)
        have hq5 : 5 ≤ q := by
          have := hqp.two_le
          by_contra hlt5
          have h4 : q = 4 := by omega
          rw [h4] at hqp
          norm_num at hqp
        exact fiber_quad_bound_q hc0 hqp hq5 hLc_info hdvd_c
    have hcomb : (∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) *
        (∏ q ∈ c.primeFactors,
          ((if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4)
            else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
           (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q))) =
        ∏ q ∈ c.primeFactors, ((1 + 1 / ((q : ℚ) ^ c.factorization q)) *
          (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4)
           else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
          (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun _ _ => by ring
    have h1 := mul_le_mul_of_nonneg_left hLc_bound
      (Finset.prod_nonneg fun _ _ => by positivity :
        (0 : ℚ) ≤ ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)))
    rw [hcomb] at h1
    exact h2_le_raw.trans (mul_le_mul_of_nonneg_left h1 (mul_nonneg (by positivity) hM_pos))
  · intro c' C1 C2 hC1_17 hC2 hC2_le hc_eq h17c' hc'_pow hc'_card hbig
    have hc'0 : c' ≠ 0 := fun h => hc0 (by rw [hc_eq, h, mul_zero])
    have hc'_odd : Odd c' := by
      obtain ⟨m, hm⟩ := hc_odd
      refine Nat.odd_iff.mpr ?_
      by_contra h
      have h2c : 2 ∣ c := (Nat.dvd_of_mod_eq_zero (by omega : c' % 2 = 0)).trans (Dvd.intro_left _ hc_eq.symm)
      obtain ⟨t, ht⟩ := h2c
      omega
    have h3c' : ¬ 3 ∣ c' := fun h => h3c (h.trans (Dvd.intro_left _ hc_eq.symm))
    have hp17 : Nat.Prime 17 := by norm_num
    have h17_not_c' : 17 ∉ c'.primeFactors := fun h => h17c' (Nat.dvd_of_mem_primeFactors h)
    have hpf_eq : c.primeFactors = insert 17 c'.primeFactors := by
      ext q
      simp only [Nat.mem_primeFactors, Finset.mem_insert]
      constructor
      · rintro ⟨hqp, hqd, _⟩
        rw [hc_eq] at hqd
        rcases hqp.dvd_mul.mp hqd with h1 | h2
        · left; exact (Nat.prime_dvd_prime_iff_eq hqp hp17).mp (hqp.dvd_of_dvd_pow h1)
        · right; exact ⟨hqp, h2, hc'0⟩
      · rintro (rfl | ⟨hqp, hqd, _⟩)
        · exact ⟨hp17, h17c, hc0⟩
        · exact ⟨hqp, hqd.trans (Dvd.intro_left _ hc_eq.symm), hc0⟩
    have hc_fac_of_c' : ∀ q ∈ c'.primeFactors, c.factorization q = c'.factorization q := by
      intro q hq
      have hq17 : q ≠ 17 := fun h => h17c' (h ▸ Nat.dvd_of_mem_primeFactors hq)
      rw [hc_eq, Nat.factorization_mul (by positivity) hc'0, Finsupp.add_apply,
        hp17.factorization_pow, Finsupp.single_eq_of_ne hq17, zero_add]
    have hshift_split : ∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q)) =
        (1 + 1 / ((17 : ℚ) ^ c.factorization 17)) *
        ∏ q ∈ c'.primeFactors, (1 + 1 / ((q : ℚ) ^ c'.factorization q)) := by
      rw [hpf_eq, Finset.prod_insert h17_not_c']
      congr 1
      exact Finset.prod_congr rfl fun q hq => by rw [hc_fac_of_c' q hq]
    set L17 := Lc.filter (fun r => g r = 17)
    set Lc' := Lc.filter (fun r => g r ≠ 17)
    have hLc_split : ∏ r ∈ Lc, (((r : ℚ) + 1) / ((r : ℚ) - 1)) =
        (∏ r ∈ L17, (((r : ℚ) + 1) / ((r : ℚ) - 1))) *
        (∏ r ∈ Lc', (((r : ℚ) + 1) / ((r : ℚ) - 1))) :=
      (Finset.prod_filter_mul_prod_filter_not Lc (fun r => g r = 17)
        (fun r => ((r : ℚ) + 1) / ((r : ℚ) - 1))).symm
    have hL17_le : ∏ r ∈ L17, (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤
        (51 / 49 : ℚ) * ((289 / 288 : ℚ) ^ c.factorization 17) := by
      have hf := fiber_quad_bound_q hc0 hp17 (by norm_num : 5 ≤ 17) hLc_info hdvd_c
      have hcast17 : ((17 : ℕ) : ℚ) = 17 := by norm_num
      rw [hcast17] at hf
      have hsimp : (if 17 % 3 = 1 then 3 * (17 : ℚ) / (3 * (17 : ℚ) - 4)
          else 3 * (17 : ℚ) / (3 * (17 : ℚ) - 2)) *
          (((17 : ℚ) ^ 2 / ((17 : ℚ) ^ 2 - 1)) ^ c.factorization 17) =
          (51 / 49 : ℚ) * ((289 / 288 : ℚ) ^ c.factorization 17) := by
        rw [if_neg (by norm_num)]
        congr 1
        · norm_num
        · congr 1; norm_num
      exact hf.trans (le_of_eq hsimp)
    have hLc'_sub : Lc' ⊆ S := (Finset.filter_subset _ Lc).trans hLc_sub
    have hLc'_core : ∀ r ∈ Lc', (g r).Prime ∧ g r ≠ 2 ∧ g r ∣ c' ∧ g r ∣ r + 1 := by
      intro r hr
      obtain ⟨hrLc, hg17⟩ := Finset.mem_filter.mp hr
      obtain ⟨hgp, hg2, hgc, hgd⟩ := hLc_core r hrLc
      refine ⟨hgp, hg2, ?_, hgd⟩
      rw [hc_eq] at hgc
      have hcop17 : Nat.Coprime (g r) (17 ^ c.factorization 17) :=
        ((Nat.coprime_primes hgp hp17).mpr hg17).pow_right _
      exact (hcop17.dvd_mul_left).mp hgc
    have hdvd_c' : ∏ r ∈ Lc', g r ∣ c' := by
      have h1 : ∏ r ∈ Lc', g r ∣ c := core_leaf_prod_dvd_c hLc'_sub hS hbal fun r hr => by
        obtain ⟨hgp, hg2, hgc', hgd⟩ := hLc'_core r hr
        exact ⟨hgp, hg2, hgc'.trans (Dvd.intro_left _ hc_eq.symm), hgd⟩
      rw [hc_eq] at h1
      have hcop17 : Nat.Coprime (∏ r ∈ Lc', g r) (17 ^ c.factorization 17) :=
        Nat.coprime_prod_left_iff.mpr fun r hr =>
          ((Nat.coprime_primes (hLc'_core r hr).1 hp17).mpr (Finset.mem_filter.mp hr).2).pow_right _
      exact (hcop17.dvd_mul_left).mp h1
    have hexp := exp_core_leaf_bound_ge1_p0 hp17 (by norm_num) hC1_17 (by omega) hC2 hC2_le
      hc_eq hc'_odd h3c' hc'_pow hc'_card hbig hS hbal hg hLc'_sub hLc'_core hdvd_c'
    have hLc'_pos : 0 ≤ ∏ r ∈ Lc', (((r : ℚ) + 1) / ((r : ℚ) - 1)) :=
      Finset.prod_nonneg fun r hr => by
        have hr2 : (2 : ℚ) ≤ r := by exact_mod_cast (hS r (hLc'_sub hr)).1.two_le
        exact div_nonneg (by linarith) (by linarith)
    have hshift'_pos : 0 ≤ ∏ q ∈ c'.primeFactors, (1 + 1 / ((q : ℚ) ^ c'.factorization q)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have h17_fac_le : (1 + 1 / ((17 : ℚ) ^ c.factorization 17)) *
        (∏ r ∈ L17, (((r : ℚ) + 1) / ((r : ℚ) - 1))) ≤
        (1 + 1 / ((17 : ℚ) ^ c.factorization 17)) * (51 / 49) * ((289 / 288 : ℚ) ^ c.factorization 17) := by
      have h1 := mul_le_mul_of_nonneg_left hL17_le (by positivity : (0 : ℚ) ≤ 1 + 1 / ((17 : ℚ) ^ c.factorization 17))
      rwa [← mul_assoc] at h1
    have hcomb : (∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) *
        (∏ r ∈ Lc, (((r : ℚ) + 1) / ((r : ℚ) - 1))) =
        ((1 + 1 / ((17 : ℚ) ^ c.factorization 17)) * (∏ r ∈ L17, (((r : ℚ) + 1) / ((r : ℚ) - 1)))) *
        ((∏ q ∈ c'.primeFactors, (1 + 1 / ((q : ℚ) ^ c'.factorization q))) *
          (∏ r ∈ Lc', (((r : ℚ) + 1) / ((r : ℚ) - 1)))) := by
      rw [hshift_split, hLc_split]; ring
    have hprod_le : (∏ q ∈ c.primeFactors, (1 + 1 / ((q : ℚ) ^ c.factorization q))) *
        (∏ r ∈ Lc, (((r : ℚ) + 1) / ((r : ℚ) - 1))) ≤
        ((1 + 1 / ((17 : ℚ) ^ c.factorization 17)) * (51 / 49) * ((289 / 288 : ℚ) ^ c.factorization 17)) *
        ((((C1 : ℚ) ^ 2) / ((C1 : ℚ) ^ 2 - 1)) *
         ((3 * ((C1 : ℚ) - 1)) / (3 * (C1 : ℚ) - 7)) *
         ((2 * (C2 : ℚ)) / (2 * (C2 : ℚ) - 1))) := by
      rw [hcomb]
      exact mul_le_mul h17_fac_le hexp (mul_nonneg hshift'_pos hLc'_pos) (by positivity)
    have hfin := h2_le_raw.trans (mul_le_mul_of_nonneg_left hprod_le (mul_nonneg (by positivity) hM_pos))
    rwa [← mul_assoc] at hfin

end UnifiedExponentialCollapse

section BridgeHelpers

private theorem unpack_b_balance {c a : ℕ} {S : Finset ℕ}
    (hc_odd : Odd c) (ha5 : 5 ≤ a)
    (hS_raw : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hE : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
        (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p) :
    (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c) ∧
    (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
      (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p := by
  have hc0 : c ≠ 0 := by rintro rfl; obtain ⟨m, hm⟩ := hc_odd; omega
  have h2nc : ¬ 2 ∣ c := fun h2c => by obtain ⟨m, hm⟩ := hc_odd; obtain ⟨t, ht⟩ := h2c; omega
  have hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c := by
    intro p hp
    obtain ⟨hpp, hpnb⟩ := hS_raw p hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact hpnb (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
    have hpnc : ¬ p ∣ c := fun hpc => hpnb (dvd_mul_of_dvd_right hpc (2 ^ a))
    exact ⟨hpp, hp2, hpnc⟩
  have hpf : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    ext q
    simp only [Nat.mem_primeFactors, Finset.mem_insert]
    constructor
    · rintro ⟨hqp, hqd, _⟩
      rcases hqp.dvd_mul.mp hqd with h1 | h2
      · left; exact (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow h1)
      · right; exact ⟨hqp, h2, hc0⟩
    · rintro (rfl | ⟨hqp, hqd, _⟩)
      · exact ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c, by positivity⟩
      · exact ⟨hqp, dvd_mul_of_dvd_right hqd (2 ^ a), by positivity⟩
  have h2not : 2 ∉ c.primeFactors := fun h => h2nc (Nat.dvd_of_mem_primeFactors h)
  have hfac2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2nc, add_zero]
  have hfacq : ∀ q ∈ c.primeFactors, (2 ^ a * c).factorization q = c.factorization q := by
    intro q hq
    have hq2 : q ≠ 2 := fun h => h2nc (h ▸ Nat.dvd_of_mem_primeFactors hq)
    rw [Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hq2, zero_add]
  have hu : ∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q) =
      (2 ^ a + 1) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
    rw [hpf, Finset.prod_insert h2not, hfac2]
    congr 1
    · ring
    · exact Finset.prod_congr rfl fun q hq => by rw [hfacq q hq]
  rw [hu] at hE
  refine ⟨hS, ?_⟩
  rw [hE, pow_succ]
  ring

private theorem nine_dvd_one_add_17_pow_of_odd {e : ℕ} (he : Odd e) : 9 ∣ 1 + 17 ^ e := by
  obtain ⟨k, rfl⟩ := he
  have h2k : (17 ^ (2 * k)) % 9 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
  have hmod : (1 + 17 ^ (2 * k + 1)) % 9 = 0 := by rw [pow_succ, Nat.add_mod, Nat.mul_mod, h2k]
  exact Nat.dvd_of_mod_eq_zero hmod

private theorem prime_p1_cases_lt23 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h3 : 3 ∣ p + 1) (h9 : ¬ 3 ^ 2 ∣ p + 1) (hlt : ¬ 23 ≤ p) : p = 5 ∨ p = 11 := by
  have := hp.two_le
  interval_cases p <;> first | left; rfl | right; rfl | omega | norm_num at hp

private theorem sum_fac3_le_fac3 {a c : ℕ} {S : Finset ℕ}
    (hc0 : c ≠ 0) (h3c : 3 ∣ c)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) :
    ∑ r ∈ S, (1 + r).factorization 3 ≤ c.factorization 3 := by
  have hdvdS : 3 ^ (∑ r ∈ S, (1 + r).factorization 3) ∣ ∏ r ∈ S, (1 + r) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun r _ =>
      (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
  have hdvd_lhs : 3 ^ (∑ r ∈ S, (1 + r).factorization 3) ∣
      (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) * ∏ r ∈ S, (1 + r) :=
    dvd_mul_of_dvd_right hdvdS _
  rw [hbal] at hdvd_lhs
  have hcop2 : Nat.Coprime (3 ^ (∑ r ∈ S, (1 + r).factorization 3)) (2 ^ (a + 1)) :=
    ((Nat.coprime_primes Nat.prime_three Nat.prime_two).mpr (by norm_num)).pow _ _
  have hcopS : Nat.Coprime (3 ^ (∑ r ∈ S, (1 + r).factorization 3)) (∏ p ∈ S, p) :=
    Nat.Coprime.pow_left _ (Nat.coprime_prod_right_iff.mpr fun p hp =>
      (Nat.coprime_primes Nat.prime_three (hS p hp).1).mpr fun h3p => (hS p hp).2.2 (h3p ▸ h3c))
  have hrearr : 2 ^ (a + 1) * c * ∏ p ∈ S, p = c * (2 ^ (a + 1) * ∏ p ∈ S, p) := by ring
  rw [hrearr] at hdvd_lhs
  exact (Nat.prime_three.pow_dvd_iff_le_factorization hc0).mp
    ((Nat.Coprime.dvd_mul_right (hcop2.mul_right hcopS)).mp hdvd_lhs)

private theorem seventeen_pow_dvd_one_add_two_pow :
    ∀ k a : ℕ, a % 8 = 4 → 17 ^ k ∣ a → 17 ^ (k + 1) ∣ 1 + 2 ^ a
  | 0, a, ha, _ => by
    have hq : a = 4 * (2 * (a / 8) + 1) := by omega
    rw [hq, pow_mul]
    have h16 : (2 ^ 4 : ℕ) = 16 := by norm_num
    rw [h16]
    have hmod : ∀ m : ℕ, (1 + 16 ^ (2 * m + 1)) % 17 = 0 := fun m => by
      have h2m : (16 ^ (2 * m)) % 17 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
      rw [pow_succ, Nat.add_mod, Nat.mul_mod, h2m]
    simpa using Nat.dvd_of_mod_eq_zero (hmod (a / 8))
  | k + 1, a, ha, hdvd => by
    have h17_dvd_a : 17 ∣ a := (dvd_pow_self 17 (Nat.succ_ne_zero k)).trans hdvd
    obtain ⟨b, rfl⟩ := h17_dvd_a
    have hb8 : b % 8 = 4 := by omega
    have hbk : 17 ^ k ∣ b := by
      rw [pow_succ'] at hdvd
      exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 17)).mp hdvd
    have ih := seventeen_pow_dvd_one_add_two_pow k b hb8 hbk
    set x : ℕ := 2 ^ b
    have h17_x : (17 : ℤ) ∣ 1 + (x : ℤ) := by
      have h1 : 17 ∣ 1 + x := (dvd_pow_self 17 (Nat.succ_ne_zero k)).trans ih
      exact_mod_cast h1
    have h17_sum : (17 : ℤ) ∣ ∑ i ∈ Finset.range 17, (-1 : ℤ) ^ i * (x : ℤ) ^ i := by
      have hcongr : ∀ i ∈ Finset.range 17, (17 : ℤ) ∣ ((-1 : ℤ) ^ i * (x : ℤ) ^ i - 1) := by
        intro i _
        have hxi : (17 : ℤ) ∣ (x : ℤ) ^ i - (-1 : ℤ) ^ i := by
          have hsub : (x : ℤ) - (-1 : ℤ) = 1 + (x : ℤ) := by ring
          exact (hsub ▸ h17_x).trans (sub_dvd_pow_sub_pow (x : ℤ) (-1 : ℤ) i)
        have h1 : (-1 : ℤ) ^ i * (-1 : ℤ) ^ i = 1 := by rw [← mul_pow]; norm_num
        have hmul : (-1 : ℤ) ^ i * (x : ℤ) ^ i - 1 = (-1 : ℤ) ^ i * ((x : ℤ) ^ i - (-1 : ℤ) ^ i) := by
          linear_combination h1
        rw [hmul]
        exact dvd_mul_of_dvd_right hxi _
      have hdiff : (17 : ℤ) ∣ ∑ i ∈ Finset.range 17, ((-1 : ℤ) ^ i * (x : ℤ) ^ i - 1) :=
        Finset.dvd_sum hcongr
      have hsum_eq : ∑ i ∈ Finset.range 17, ((-1 : ℤ) ^ i * (x : ℤ) ^ i - 1) =
          (∑ i ∈ Finset.range 17, (-1 : ℤ) ^ i * (x : ℤ) ^ i) - 17 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_one]
        norm_num
      rw [hsum_eq] at hdiff
      obtain ⟨t, ht⟩ := hdiff
      exact ⟨t + 1, by linarith⟩
    have hfac : (1 : ℤ) + (x : ℤ) ^ 17 =
        (1 + (x : ℤ)) * ∑ i ∈ Finset.range 17, (-1 : ℤ) ^ i * (x : ℤ) ^ i := by
      have htel : ∀ n : ℕ, (1 + (x : ℤ)) * ∑ i ∈ Finset.range n, (-1 : ℤ) ^ i * (x : ℤ) ^ i =
          1 - (-1 : ℤ) ^ n * (x : ℤ) ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ, pow_succ]; ring
      have h17 := htel 17
      norm_num at h17
      linarith
    have ihz : (17 : ℤ) ^ (k + 1) ∣ 1 + (x : ℤ) := by exact_mod_cast ih
    have hprodz : (17 : ℤ) ^ (k + 2) ∣ (1 : ℤ) + (x : ℤ) ^ 17 := by
      rw [hfac, pow_succ]
      exact mul_dvd_mul ihz h17_sum
    have hnat : 17 ^ (k + 2) ∣ 1 + x ^ 17 := by exact_mod_cast hprodz
    have hpow : 2 ^ (17 * b) = x ^ 17 := by dsimp [x]; rw [mul_comm, pow_mul]
    rw [hpow]
    exact hnat

private theorem ge41_of_mod8_1_dvd3_ne17 {p : ℕ} (h8 : p % 8 = 1) (h3 : 3 ∣ p + 1)
    (hne : p ≠ 17) : 41 ≤ p := by omega

private theorem not_17_pow_dvd_a {a c : ℕ} {S : Finset ℕ}
    (hc0 : c ≠ 0) (ha8 : a % 8 = 4) (h17c : 17 ∣ c)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c)
    (hbal : (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) :
    ¬ 17 ^ c.factorization 17 ∣ a := by
  intro hdvd
  have h17p : Nat.Prime 17 := by norm_num
  have h17_lhs : 17 ^ (c.factorization 17 + 1) ∣
      (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) * ∏ p ∈ S, (1 + p) := by
    have h1 := seventeen_pow_dvd_one_add_two_pow (c.factorization 17) a ha8 hdvd
    rw [add_comm 1 (2 ^ a)] at h1
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _
  rw [hbal] at h17_lhs
  have hcop2 : Nat.Coprime (17 ^ (c.factorization 17 + 1)) (2 ^ (a + 1)) :=
    ((Nat.coprime_primes h17p Nat.prime_two).mpr (by norm_num)).pow _ _
  have hcopS : Nat.Coprime (17 ^ (c.factorization 17 + 1)) (∏ p ∈ S, p) :=
    Nat.Coprime.pow_left _ (Nat.coprime_prod_right_iff.mpr fun p hp =>
      (Nat.coprime_primes h17p (hS p hp).1).mpr fun h17eq => (hS p hp).2.2 (h17eq ▸ h17c))
  have hrearr : 2 ^ (a + 1) * c * ∏ p ∈ S, p = c * (2 ^ (a + 1) * ∏ p ∈ S, p) := by ring
  rw [hrearr] at h17_lhs
  have hle := (h17p.pow_dvd_iff_le_factorization hc0).mp
    ((Nat.Coprime.dvd_mul_right (hcop2.mul_right hcopS)).mp h17_lhs)
  omega

end BridgeHelpers

/-- Core-consuming `a % 8 = 4` non-locked `¬ 3 ∣ c` regime (`β 3 = 56 / 41`): forces `17 ∣ c`,
`Even (c.factorization 17)`, `¬ 17 ^ (c.factorization 17) ∣ a`, closes all low-weight cores
(including `c = 17 ^ 2, ..., 17 ^ 14`), and closes all `c.factorization 17 ≤ 10`, `1 ≤ ω(c')`
cores passing `(C1, C2) = (200, 75)`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ¬ 3 ∣ c → 17 ∣ c → Even (c.factorization 17) →
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    let c' := c / 17 ^ c.factorization 17
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → ¬ r ^ 2 ∣ σ) →
    (c.factorization 17 ≤ 10 → 1 ≤ c'.primeFactors.card →
      ∃ q ∈ c'.primeFactors,
        q < 200 * c'.primeFactors.card ∨
        (2 ^ (q / 75) - 1) * q < 2 * (∑ p ∈ c'.primeFactors, c'.factorization p) + 1) →
    (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) *
      ((56 / 41) * (if 7 ∣ c then (1 : ℚ) else 64 / 51) *
        (if 31 ∣ c then (1 : ℚ) else 256 / 243) *
        (if 127 ∣ c then (1 : ℚ) else 127 / 126) * (2048 / 2047)) *
      ∏ q ∈ c.primeFactors, ((1 + 1 / ((q : ℚ) ^ c.factorization q)) *
        (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4)
         else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
        (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) →
    {a : ℕ | let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      a % 8 = 4 ∧ 20 ≤ a ∧ ¬ 17 ^ c.factorization 17 ∣ a ∧ ¬ 3 ∣ 1 + 2 ^ a ∧ ¬ 5 ∣ 1 + 2 ^ a ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
        (∀ p ∈ S, 3 ∣ p + 1 → p ∣ 1 + 2 ^ a ∧ 41 ≤ p) ∧
        u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p ∧
        σ.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 ∧
        ∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = S ∧ 1 < d ∧ d * e = c ∧
          (1 + 2 ^ a) * ∏ q ∈ T, ordCompl[2] (1 + q) = d * ∏ q ∈ T, q ∧
          ordCompl[2] σ * ∏ q ∈ U, ordCompl[2] (1 + q) = e * ∏ q ∈ U, q ∧
          (17 ∣ d ∨ 17 ∈ T) ∧
          (∀ p : ℕ, p.Prime → p ∣ 1 + 2 ^ a → p % 8 = 1 ∧ 17 ≤ p ∧ (p ∣ d ∨ p ∈ T))}.Finite

/-- Core-consuming `a % 8 = 4` locked-large `¬ 3 ∣ c` regime (`β 3 = 64 / 45`, `23 ≤ p₁`): forces
`17 ∣ c`, `Even (c.factorization 17)`, `¬ 17 ^ (c.factorization 17) ∣ a`, and closes all low-weight
cores (including `c = 17 ^ 2`). -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ¬ 3 ∣ c → 17 ∣ c → Even (c.factorization 17) →
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → ¬ r ^ 2 ∣ σ) →
    (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) *
      ((64 / 45) * (if 7 ∣ c then (1 : ℚ) else 64 / 51) *
        (if 31 ∣ c then (1 : ℚ) else 256 / 243) *
        (if 127 ∣ c then (1 : ℚ) else 127 / 126) * (2048 / 2047)) *
      ∏ q ∈ c.primeFactors, ((1 + 1 / ((q : ℚ) ^ c.factorization q)) *
        (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4)
         else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
        (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q)) →
    {a : ℕ | let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      a % 8 = 4 ∧ 20 ≤ a ∧ ¬ 17 ^ c.factorization 17 ∣ a ∧ ¬ 3 ∣ 1 + 2 ^ a ∧ ¬ 5 ∣ 1 + 2 ^ a ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
        (∃ p₁ ∈ S, 3 ∣ p₁ + 1 ∧ ¬ p₁ ∣ 1 + 2 ^ a ∧ 23 ≤ p₁) ∧
        u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p ∧
        σ.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 ∧
        ∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = S ∧ 1 < d ∧ d * e = c ∧
          (1 + 2 ^ a) * ∏ q ∈ T, ordCompl[2] (1 + q) = d * ∏ q ∈ T, q ∧
          ordCompl[2] σ * ∏ q ∈ U, ordCompl[2] (1 + q) = e * ∏ q ∈ U, q ∧
          (17 ∣ d ∨ 17 ∈ T) ∧
          (∀ p : ℕ, p.Prime → p ∣ 1 + 2 ^ a → p % 8 = 1 ∧ 17 ≤ p ∧ (p ∣ d ∨ p ∈ T))}.Finite

/-- Core-consuming `a % 8 = 4` locked-small `¬ 3 ∣ c` regime: forces `17 ∣ c`,
`Even (c.factorization 17)`, `¬ 17 ^ (c.factorization 17) ∣ a`, `3 ∈ S`, and `5 ∈ S ∨ 11 ∈ S`. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ¬ 3 ∣ c → 17 ∣ c → Even (c.factorization 17) →
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → ¬ r ^ 2 ∣ σ) →
    {a : ℕ | let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      a % 8 = 4 ∧ 20 ≤ a ∧ ¬ 17 ^ c.factorization 17 ∣ a ∧ ¬ 3 ∣ 1 + 2 ^ a ∧ ¬ 5 ∣ 1 + 2 ^ a ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
        3 ∈ S ∧ (∃ p₁ ∈ S, p₁ = 5 ∨ p₁ = 11) ∧
        u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p ∧
        σ.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 ∧
        ∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = S ∧ 1 < d ∧ d * e = c ∧
          (1 + 2 ^ a) * ∏ q ∈ T, ordCompl[2] (1 + q) = d * ∏ q ∈ T, q ∧
          ordCompl[2] σ * ∏ q ∈ U, ordCompl[2] (1 + q) = e * ∏ q ∈ U, q ∧
          (17 ∣ d ∨ 17 ∈ T) ∧
          (∀ p : ℕ, p.Prime → p ∣ 1 + 2 ^ a → p % 8 = 1 ∧ 17 ≤ p ∧ (p ∣ d ∨ p ∈ T))}.Finite

/-- Core-consuming `a % 8 = 4` regime with `3 ∣ c` and `hnosq`: enforces `20 ≤ a`, `3 ∉ S`,
`∑ r ∈ S, (1 + r).factorization 3 ≤ c.factorization 3`, and `17 ∣ c → ¬ 17 ^ c.factorization 17 ∣ a`. -/
def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → 3 ∣ c →
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → ¬ r ^ 2 ∣ σ) →
    {a : ℕ | let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      a % 8 = 4 ∧ 20 ≤ a ∧ (17 ∣ c → ¬ 17 ^ c.factorization 17 ∣ a) ∧ ¬ 3 ∣ 1 + 2 ^ a ∧ ¬ 5 ∣ 1 + 2 ^ a ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
        3 ∉ S ∧ (∑ r ∈ S, (1 + r).factorization 3) ≤ c.factorization 3 ∧
        u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p ∧
        σ.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 ∧
        ∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = S ∧ 1 < d ∧ d * e = c ∧
          (1 + 2 ^ a) * ∏ q ∈ T, ordCompl[2] (1 + q) = d * ∏ q ∈ T, q ∧
          ordCompl[2] σ * ∏ q ∈ U, ordCompl[2] (1 + q) = e * ∏ q ∈ U, q ∧
          (17 ∣ d ∨ 17 ∈ T) ∧
          (∀ p : ℕ, p.Prime → p ∣ 1 + 2 ^ a → p % 8 = 1 ∧ 17 ≤ p ∧ (p ∣ d ∨ p ∈ T))}.Finite

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R1.H3 := by
  classical
  intro h1 h2 h3 h4 c hc_odd hc_pow
  have hc0 : c ≠ 0 := by rintro rfl; obtain ⟨m, hm⟩ := hc_odd; omega
  set σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  by_cases hnosq : ∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → ¬ r ^ 2 ∣ σ
  · by_cases h3c : 3 ∣ c
    · refine ((Set.finite_Iio 20).union (h4 c hc_odd hc_pow h3c hnosq)).subset ?_
      rintro a ⟨ha8, _, hn3, hn5, S, hScard, hSIcc, hS_raw, hE, h2ad,
        T, U, d, e, hdisj, hTU, hd1, hde, heqT, heqU, h17or, hforp⟩
      by_cases ha20 : 20 ≤ a
      · right
        obtain ⟨hS, hbal⟩ := unpack_b_balance hc_odd (by omega) hS_raw hE
        have h3nS : 3 ∉ S := fun h3S => (hS 3 h3S).2.2 h3c
        have hsum3 := sum_fac3_le_fac3 hc0 h3c hS hbal
        have h17lte : 17 ∣ c → ¬ 17 ^ c.factorization 17 ∣ a := fun h17c =>
          not_17_pow_dvd_a hc0 ha8 h17c hS hbal
        exact ⟨ha8, ha20, h17lte, hn3, hn5, S, hScard, hSIcc, hS_raw, h3nS, hsum3, hE, h2ad,
          T, U, d, e, hdisj, hTU, hd1, hde, heqT, heqU, h17or, hforp⟩
      · left; simp only [Set.mem_Iio]; omega
    · by_cases h17c : 17 ∣ c
      · by_cases h17even : Even (c.factorization 17)
        · have hp17 : Nat.Prime 17 := by norm_num
          have h17_mem : 17 ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨hp17, h17c, hc0⟩
          have h17_ge2 : 2 ≤ c.factorization 17 := hc_pow 17 h17_mem
          have hpow20 : ∀ a : ℕ, 20 ≤ a → (1 + 1 / (2 : ℚ) ^ a) ≤ 1 + 1 / (2 : ℚ) ^ 20 := fun a ha => by
            have : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha
            linarith [one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (2 : ℚ) ^ 20) this]
          set c' := c / 17 ^ c.factorization 17
          have hc_eq : c = 17 ^ c.factorization 17 * c' := by
            dsimp [c']
            exact (Nat.mul_div_cancel' (Nat.ordProj_dvd c 17)).symm
          have h17c' : ¬ 17 ∣ c' := Nat.not_dvd_ordCompl hp17 hc0
          have hc'0 : c' ≠ 0 := fun h => hc0 (by rw [hc_eq, h, mul_zero])
          have hc'_pow : ∀ p ∈ c'.primeFactors, 2 ≤ c'.factorization p := by
            intro p hp
            have hpp := Nat.prime_of_mem_primeFactors hp
            have hpd := Nat.dvd_of_mem_primeFactors hp
            have hp17ne : p ≠ 17 := fun h => h17c' (h ▸ hpd)
            have hpmem : p ∈ c.primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hpp, hpd.trans (Dvd.intro_left _ hc_eq.symm), hc0⟩
            have hfeq : c.factorization p = c'.factorization p := by
              rw [hc_eq, Nat.factorization_mul (by positivity) hc'0, Finsupp.add_apply,
                hp17.factorization_pow, Finsupp.single_eq_of_ne hp17ne, zero_add]
            rw [← hfeq]
            exact hc_pow p hpmem
          set Wcore : ℚ := ∏ q ∈ c.primeFactors, ((1 + 1 / ((q : ℚ) ^ c.factorization q)) *
            (if q % 3 = 1 then 3 * (q : ℚ) / (3 * (q : ℚ) - 4)
             else 3 * (q : ℚ) / (3 * (q : ℚ) - 2)) *
            (((q : ℚ) ^ 2 / ((q : ℚ) ^ 2 - 1)) ^ c.factorization q))
          have hWcore_pos : 0 ≤ Wcore := Finset.prod_nonneg fun q hq => by
            have hqp := Nat.prime_of_mem_primeFactors hq
            have hqd := Nat.dvd_of_mem_primeFactors hq
            have hq2 : q ≠ 2 := by rintro rfl; obtain ⟨m, hm⟩ := hc_odd; obtain ⟨t, ht⟩ := hqd; omega
            have hq3 : q ≠ 3 := fun h => h3c (h ▸ hqd)
            have hq5 : 5 ≤ q := by
              have := hqp.two_le
              by_contra hlt5
              have h4 : q = 4 := by omega
              rw [h4] at hqp
              norm_num at hqp
            have hq' : (5 : ℚ) ≤ q := by exact_mod_cast hq5
            refine mul_nonneg (mul_nonneg (by positivity) ?_)
              (pow_nonneg (div_nonneg (by positivity) (by nlinarith only [hq'])) _)
            split_ifs <;> exact div_nonneg (by linarith) (by linarith)
          set M1 : ℚ := (56 / 41) * (if 7 ∣ c then (1 : ℚ) else 64 / 51) *
            (if 31 ∣ c then (1 : ℚ) else 256 / 243) *
            (if 127 ∣ c then (1 : ℚ) else 127 / 126) * (2048 / 2047)
          have hM1_pos : 0 ≤ M1 := by
            dsimp [M1]
            by_cases h7 : 7 ∣ c <;> by_cases h31 : 31 ∣ c <;> by_cases h127 : 127 ∣ c <;>
              simp [h7, h31, h127] <;> norm_num
          have hM1_le : M1 ≤ (56 / 41) * (64 / 51) * (256 / 243) * (127 / 126) * (2048 / 2047) := by
            dsimp [M1]
            by_cases h7 : 7 ∣ c <;> by_cases h31 : 31 ∣ c <;> by_cases h127 : 127 ∣ c <;>
              simp [h7, h31, h127] <;> norm_num
          set M2 : ℚ := (64 / 45) * (if 7 ∣ c then (1 : ℚ) else 64 / 51) *
            (if 31 ∣ c then (1 : ℚ) else 256 / 243) *
            (if 127 ∣ c then (1 : ℚ) else 127 / 126) * (2048 / 2047)
          have hM2_pos : 0 ≤ M2 := by
            dsimp [M2]
            by_cases h7 : 7 ∣ c <;> by_cases h31 : 31 ∣ c <;> by_cases h127 : 127 ∣ c <;>
              simp [h7, h31, h127] <;> norm_num
          set S_nl : Set ℕ := {a : ℕ | let b := 2 ^ a * c
            let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
            a % 8 = 4 ∧ 20 ≤ a ∧ ¬ 17 ^ c.factorization 17 ∣ a ∧ ¬ 3 ∣ 1 + 2 ^ a ∧ ¬ 5 ∣ 1 + 2 ^ a ∧
            ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
              (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
              (∀ p ∈ S, 3 ∣ p + 1 → p ∣ 1 + 2 ^ a ∧ 41 ≤ p) ∧
              u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p ∧
              σ.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 ∧
              ∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = S ∧ 1 < d ∧ d * e = c ∧
                (1 + 2 ^ a) * ∏ q ∈ T, ordCompl[2] (1 + q) = d * ∏ q ∈ T, q ∧
                ordCompl[2] σ * ∏ q ∈ U, ordCompl[2] (1 + q) = e * ∏ q ∈ U, q ∧
                (17 ∣ d ∨ 17 ∈ T) ∧
                (∀ p : ℕ, p.Prime → p ∣ 1 + 2 ^ a → p % 8 = 1 ∧ 17 ≤ p ∧ (p ∣ d ∨ p ∈ T))}
          set S_lk23 : Set ℕ := {a : ℕ | let b := 2 ^ a * c
            let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
            a % 8 = 4 ∧ 20 ≤ a ∧ ¬ 17 ^ c.factorization 17 ∣ a ∧ ¬ 3 ∣ 1 + 2 ^ a ∧ ¬ 5 ∣ 1 + 2 ^ a ∧
            ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
              (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
              (∃ p₁ ∈ S, 3 ∣ p₁ + 1 ∧ ¬ p₁ ∣ 1 + 2 ^ a ∧ 23 ≤ p₁) ∧
              u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p ∧
              σ.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 ∧
              ∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = S ∧ 1 < d ∧ d * e = c ∧
                (1 + 2 ^ a) * ∏ q ∈ T, ordCompl[2] (1 + q) = d * ∏ q ∈ T, q ∧
                ordCompl[2] σ * ∏ q ∈ U, ordCompl[2] (1 + q) = e * ∏ q ∈ U, q ∧
                (17 ∣ d ∨ 17 ∈ T) ∧
                (∀ p : ℕ, p.Prime → p ∣ 1 + 2 ^ a → p % 8 = 1 ∧ 17 ≤ p ∧ (p ∣ d ∨ p ∈ T))}
          set S_lksm : Set ℕ := {a : ℕ | let b := 2 ^ a * c
            let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
            a % 8 = 4 ∧ 20 ≤ a ∧ ¬ 17 ^ c.factorization 17 ∣ a ∧ ¬ 3 ∣ 1 + 2 ^ a ∧ ¬ 5 ∣ 1 + 2 ^ a ∧
            ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
              (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
              3 ∈ S ∧ (∃ p₁ ∈ S, p₁ = 5 ∨ p₁ = 11) ∧
              u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p ∧
              σ.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 ∧
              ∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = S ∧ 1 < d ∧ d * e = c ∧
                (1 + 2 ^ a) * ∏ q ∈ T, ordCompl[2] (1 + q) = d * ∏ q ∈ T, q ∧
                ordCompl[2] σ * ∏ q ∈ U, ordCompl[2] (1 + q) = e * ∏ q ∈ U, q ∧
                (17 ∣ d ∨ 17 ∈ T) ∧
                (∀ p : ℕ, p.Prime → p ∣ 1 + 2 ^ a → p % 8 = 1 ∧ 17 ≤ p ∧ (p ∣ d ∨ p ∈ T))}
          have hfin_nl : S_nl.Finite := by
            by_cases hW1 : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) * M1 * Wcore
            · by_cases hexp1 : c.factorization 17 ≤ 10 → 1 ≤ c'.primeFactors.card →
                  ∃ q ∈ c'.primeFactors,
                    q < 200 * c'.primeFactors.card ∨
                    (2 ^ (q / 75) - 1) * q < 2 * (∑ p ∈ c'.primeFactors, c'.factorization p) + 1
              · exact h1 c hc_odd hc_pow h3c h17c h17even hnosq hexp1 hW1
              · push Not at hexp1
                obtain ⟨hk17_le10, hc'_card1, hbig⟩ := hexp1
                refine Set.finite_empty.subset ?_
                rintro a ⟨_, ha20, _, _, _, S, _, _, hS_raw, hnl, hE, _⟩
                obtain ⟨hS, hbal⟩ := unpack_b_balance hc_odd (le_trans (by norm_num) ha20) hS_raw hE
                have hnl' : ∀ p ∈ S, 3 ∣ p + 1 → p ∣ 2 ^ a + 1 ∧ 41 ≤ p := fun p hp h3p => by
                  have h := hnl p hp h3p
                  exact ⟨by rw [add_comm]; exact h.1, h.2⟩
                have hgb := (graham_mod8_4_not3 hc_odd h3c h17c hS hbal (Or.inl ⟨rfl, hnl'⟩)).2
                  c' 200 75 (by norm_num) (by norm_num) (by norm_num) hc_eq h17c' hc'_pow hc'_card1 hbig
                have h17_shift : (1 + 1 / ((17 : ℚ) ^ c.factorization 17)) ≤ 290 / 289 := by
                  have hle : (17 : ℚ) ^ 2 ≤ (17 : ℚ) ^ c.factorization 17 :=
                    pow_le_pow_right₀ (by norm_num) h17_ge2
                  have hinv : 1 / ((17 : ℚ) ^ c.factorization 17) ≤ 1 / ((17 : ℚ) ^ 2) :=
                    one_div_le_one_div_of_le (by positivity) hle
                  norm_num at hinv ⊢
                  linarith
                have h17_pow : ((289 / 288 : ℚ) ^ c.factorization 17) ≤ 289 / 279 := by
                  have h1 : ((289 : ℚ) / ((289 : ℚ) - 1)) ^ c.factorization 17 ≤
                      (289 : ℚ) / ((289 : ℚ) - (c.factorization 17 : ℚ)) := by
                    simpa using bernoulli_inv_pow (by norm_num : 2 ≤ 289)
                      (by linarith only [hk17_le10] : c.factorization 17 + 1 ≤ 289)
                  have h2 : (289 : ℚ) / ((289 : ℚ) - (c.factorization 17 : ℚ)) ≤ 289 / 279 := by
                    have hk' : (c.factorization 17 : ℚ) ≤ 10 := by exact_mod_cast hk17_le10
                    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
                    linarith
                  have heq : (289 : ℚ) / ((289 : ℚ) - 1) = 289 / 288 := by norm_num
                  rw [heq] at h1
                  exact h1.trans h2
                have h17_tot : (1 + 1 / ((17 : ℚ) ^ c.factorization 17)) * (51 / 49) *
                    ((289 / 288 : ℚ) ^ c.factorization 17) ≤
                    (290 / 289) * (51 / 49) * (289 / 279) := by
                  have h1 : (1 + 1 / ((17 : ℚ) ^ c.factorization 17)) * (51 / 49) ≤ (290 / 289) * (51 / 49) :=
                    mul_le_mul_of_nonneg_right h17_shift (by norm_num)
                  exact mul_le_mul h1 h17_pow (by positivity) (by norm_num)
                have hprod : (1 + 1 / (2 : ℚ) ^ a) * M1 *
                    ((1 + 1 / ((17 : ℚ) ^ c.factorization 17)) * (51 / 49) *
                      ((289 / 288 : ℚ) ^ c.factorization 17)) *
                    ((((200 : ℚ) ^ 2) / ((200 : ℚ) ^ 2 - 1)) *
                     ((3 * ((200 : ℚ) - 1)) / (3 * (200 : ℚ) - 7)) *
                     ((2 * (75 : ℚ)) / (2 * (75 : ℚ) - 1))) ≤
                    (1 + 1 / (2 : ℚ) ^ 20) *
                      ((56 / 41) * (64 / 51) * (256 / 243) * (127 / 126) * (2048 / 2047)) *
                      ((290 / 289) * (51 / 49) * (289 / 279)) *
                      ((((200 : ℚ) ^ 2) / ((200 : ℚ) ^ 2 - 1)) *
                       ((3 * ((200 : ℚ) - 1)) / (3 * (200 : ℚ) - 7)) *
                       ((2 * (75 : ℚ)) / (2 * (75 : ℚ) - 1))) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul (mul_le_mul (hpow20 a ha20) hM1_le hM1_pos (by positivity))
                      h17_tot (by positivity) (by positivity))
                    (by norm_num)
                have hnum : (1 + 1 / (2 : ℚ) ^ 20) *
                    ((56 / 41) * (64 / 51) * (256 / 243) * (127 / 126) * (2048 / 2047)) *
                    ((290 / 289) * (51 / 49) * (289 / 279)) *
                    ((((200 : ℚ) ^ 2) / ((200 : ℚ) ^ 2 - 1)) *
                     ((3 * ((200 : ℚ) - 1)) / (3 * (200 : ℚ) - 7)) *
                     ((2 * (75 : ℚ)) / (2 * (75 : ℚ) - 1))) < 2 := by norm_num
                have hlt2 := lt_of_le_of_lt hprod hnum
                dsimp [M1] at hlt2
                have hcast : ((200 : ℕ) : ℚ) = 200 ∧ ((75 : ℕ) : ℚ) = 75 := by norm_num
                rw [hcast.1, hcast.2] at hgb
                exact absurd (hgb.trans_lt hlt2) (lt_irrefl 2)
            · refine Set.finite_empty.subset ?_
              rintro a ⟨_, ha20, _, _, _, S, _, _, hS_raw, hnl, hE, _⟩
              obtain ⟨hS, hbal⟩ := unpack_b_balance hc_odd (le_trans (by norm_num) ha20) hS_raw hE
              have hnl' : ∀ p ∈ S, 3 ∣ p + 1 → p ∣ 2 ^ a + 1 ∧ 41 ≤ p := fun p hp h3p => by
                have h := hnl p hp h3p
                exact ⟨by rw [add_comm]; exact h.1, h.2⟩
              have hgb := (graham_mod8_4_not3 hc_odd h3c h17c hS hbal (Or.inl ⟨rfl, hnl'⟩)).1
              have hle := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hpow20 a ha20) hM1_pos) hWcore_pos
              dsimp [M1, Wcore] at hle hW1
              linarith
          have hfin_lk23 : S_lk23.Finite := by
            by_cases hW2 : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) * M2 * Wcore
            · exact h2 c hc_odd hc_pow h3c h17c h17even hnosq hW2
            · refine Set.finite_empty.subset ?_
              rintro a ⟨_, ha20, _, _, _, S, _, _, hS_raw, ⟨p₁, hp₁S, h3p₁, _, hp₁23⟩, hE, _⟩
              obtain ⟨hS, hbal⟩ := unpack_b_balance hc_odd (le_trans (by norm_num) ha20) hS_raw hE
              have hlk : ∀ p ∈ S, 3 ∣ p + 1 → 23 ≤ p := fun p hp h3p => by
                have heq := child_inj_multi hS hbal hp hp₁S (by norm_num) (by norm_num) h3c h3p h3p₁
                rwa [heq]
              have hgb := (graham_mod8_4_not3 hc_odd h3c h17c hS hbal (Or.inr ⟨rfl, hlk⟩)).1
              have hle := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hpow20 a ha20) hM2_pos) hWcore_pos
              dsimp [M2, Wcore] at hle hW2
              linarith
          have hfin_lksm : S_lksm.Finite := h3 c hc_odd hc_pow h3c h17c h17even hnosq
          refine ((Set.finite_Iio 20).union (hfin_nl.union (hfin_lk23.union hfin_lksm))).subset ?_
          rintro a ⟨ha8, _, hn3, hn5, S, hScard, hSIcc, hS_raw, hE, h2ad,
            T, U, d, e, hdisj, hTU, hd1, hde, heqT, heqU, h17or, hforp⟩
          by_cases ha20 : 20 ≤ a
          · right
            obtain ⟨hS, hbal⟩ := unpack_b_balance hc_odd (le_trans (by norm_num) ha20) hS_raw hE
            have h17lte : ¬ 17 ^ c.factorization 17 ∣ a := not_17_pow_dvd_a hc0 ha8 h17c hS hbal
            by_cases hnl : ∀ p ∈ S, 3 ∣ p + 1 → p ∣ 1 + 2 ^ a ∧ 41 ≤ p
            · left
              exact ⟨ha8, ha20, h17lte, hn3, hn5, S, hScard, hSIcc, hS_raw, hnl, hE, h2ad,
                T, U, d, e, hdisj, hTU, hd1, hde, heqT, heqU, h17or, hforp⟩
            · right
              push Not at hnl
              obtain ⟨p₁, hp₁S, h3p₁, hbad⟩ := hnl
              have hp₁_nseed : ¬ p₁ ∣ 1 + 2 ^ a := fun hdvd => by
                have h8 := (hforp p₁ (hS p₁ hp₁S).1 hdvd).1
                have hp₁_ne17 : p₁ ≠ 17 := fun h => (hS p₁ hp₁S).2.2 (h ▸ h17c)
                have h41 : 41 ≤ p₁ := ge41_of_mod8_1_dvd3_ne17 h8 h3p₁ hp₁_ne17
                exact absurd h41 (Nat.not_le.mpr (hbad hdvd))
              by_cases hp₁23 : 23 ≤ p₁
              · left
                exact ⟨ha8, ha20, h17lte, hn3, hn5, S, hScard, hSIcc, hS_raw,
                  ⟨p₁, hp₁S, h3p₁, hp₁_nseed, hp₁23⟩, hE, h2ad,
                  T, U, d, e, hdisj, hTU, hd1, hde, heqT, heqU, h17or, hforp⟩
              · right
                have h3S : 3 ∈ S := child_mem_S_multi hS hbal hp₁S (by norm_num) (by norm_num) h3c h3p₁
                have h9n : ¬ 3 ^ 2 ∣ p₁ + 1 :=
                  no_sq_dvd_shift_multi hS hbal (by norm_num) (by norm_num) h3c hp₁S
                have hp₁or := prime_p1_cases_lt23 (hS p₁ hp₁S).1 (hS p₁ hp₁S).2.1 h3p₁ h9n hp₁23
                exact ⟨ha8, ha20, h17lte, hn3, hn5, S, hScard, hSIcc, hS_raw, h3S,
                  ⟨p₁, hp₁S, hp₁or⟩, hE, h2ad,
                  T, U, d, e, hdisj, hTU, hd1, hde, heqT, heqU, h17or, hforp⟩
          · left; simp only [Set.mem_Iio]; omega
        · have h17odd : Odd (c.factorization 17) := Nat.not_even_iff_odd.mp h17even
          have h17_mem : 17 ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h17c, hc0⟩
          have h9σ : 3 ^ 2 ∣ σ :=
            (show 3 ^ 2 ∣ 1 + 17 ^ c.factorization 17 by simpa using nine_dvd_one_add_17_pow_of_odd h17odd).trans
              (Finset.dvd_prod_of_mem (fun q => 1 + q ^ c.factorization q) h17_mem)
          exact absurd h9σ (hnosq 3 (by norm_num) (by norm_num) h3c)
      · refine Set.finite_empty.subset ?_
        rintro a ⟨_, ha12, _, _, S, _, _, hS_raw, hE, _, T, U, d, e, _, hTU, _, hde, _, _, h17or, _⟩
        obtain ⟨hS, hbal⟩ := unpack_b_balance hc_odd (by omega) hS_raw hE
        have h17T : 17 ∈ T := h17or.resolve_left (fun h17d => h17c (h17d.trans ⟨e, hde.symm⟩))
        have h17S : 17 ∈ S := hTU ▸ Finset.mem_union_left U h17T
        exact no_sq_dvd_shift_multi hS hbal (by norm_num) (by norm_num) h3c h17S (by norm_num)
  · push Not at hnosq
    obtain ⟨r, hrp, hr2, hrnc, hr2σ⟩ := hnosq
    refine Set.finite_empty.subset ?_
    rintro a ⟨_, ha12, _, _, S, _, _, hS_raw, hE, _⟩
    obtain ⟨hS, hbal⟩ := unpack_b_balance hc_odd (by omega) hS_raw hE
    exact no_sq_dvd_lhs_multi hS hbal hrp hr2 hrnc
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr2σ (2 ^ a + 1)) _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R1_H3_R1
