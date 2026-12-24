import OMAReductions.R_wp_lander_s_conjecture_R1_H1_R1
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic

/-!
# Unconditional Proof of Lander's Conjecture for Finite Abelian 2-Groups (Turyn 1965)

Proves `OMA.R_wp_lander_s_conjecture_R1_H1_R1.H1`: if `G` is a finite abelian `2`-group
(`Fintype.card G = 2 ^ a`) admitting a nontrivial `(v, k, λ)`-difference set `D` with `2 * k ≤ v`,
`p.Prime`, `p ∣ v`, `p ∣ k`, `p ∣ λ`, `0 < λ < k`, `4 * p ≤ v`, and `IsSquare (k - λ)`, then no
Sylow `p`-subgroup of `G` is cyclic.

The proof is completely elementary and self-contained:

1. **Sylow and Hadamard `2`-Group Parameter Determination**:
   From `p ∣ 2 ^ a` and `p.Prime` we deduce `p = 2` and `3 ≤ a`, so any `P : Sylow 2 G` equals `⊤`
   and `IsCyclic (P : Subgroup G)` transports to `IsCyclic G`. Writing `a = b + 2` (`1 ≤ b`),
   `k - λ = r ^ 2` (`2 ∣ r`), and `S = 2 * 2 ^ b - k`, the fundamental difference-set counting
   identity `λ * (v - 1) = k * (k - 1)` rearranges in `ℤ` to
   `(S - r) * (S + r) = 4 * 2 ^ b * (2 ^ b - r ^ 2)`.
   Both `r ^ 2 > 2 ^ b` (sign contradiction) and `r ^ 2 < 2 ^ b` (`2`-power divisibility bound on
   `S - r` and `S + r` whose difference is `2 * r`) are impossible, forcing `r ^ 2 = 2 ^ b`,
   `b = 2 * c` (`1 ≤ c`), `v = 2 ^ (2 * c + 2)`, and `k - λ = 2 ^ (2 * c)`.

2. **Negacyclic Antipodal Difference Vector `δ : ℤ → ℤ`**:
   Let `M = 2 ^ (2 * c) ≥ 4`, `N = 2 * M`, and `L = 2 * N = v`. A cyclic generator `g` of `G`
   induces a bijection `Fin L ≃ G` (`j ↦ g ^ (j : ℕ)`) and an `L`-periodic indicator `indD : ℤ → ℤ`.
   Its antipodal difference `δ x = indD x - indD (x + N)` takes values in `{-1, 0, 1}`, is
   `N`-antiperiodic (`δ (x + N) = - δ x`), and has negacyclic autocorrelation `corr N δ 0 = M` and
   `corr N δ s = 0` for all `1 ≤ s < N`.

3. **Mod-`2` Period-`M` Parity Lemma and Two-Step Halving Descent**:
   For any `N`-antiperiodic `A : ℤ → ℤ` (`N = 2 * M`, `M = 2 ^ e`, `1 ≤ e`) with `2 ∣ corr N A 0`
   and `corr N A s = 0` (`1 ≤ s < N`), mapping `A` to `P, Q ∈ (ZMod 2)[X]` yields
   `(X + 1) ^ N ∣ P * Q` and `(X + 1) ^ m ∣ P ↔ (X + 1) ^ m ∣ Q` for all `m ≤ N`, hence
   `(X ^ M + 1) ∣ P` and `2 ∣ (A x + A (x + M))` for all `x : ℤ`. Applying this once to `δ` yields
   the halved `N`-antiperiodic sequence `A₁ x = (δ x + δ (x + M)) / 2` with
   `corr N A₁ 0 = M / 2 = 2 ^ (2 * c - 1)` (still even since `1 ≤ c`) and `corr N A₁ s = 0`
   (`1 ≤ s < N`). Applying the parity lemma a second time to `A₁` gives
   `2 ∣ (A₁ x + A₁ (x + M)) = δ (x + M)` for all `x : ℤ`, forcing `δ = 0` everywhere and
   contradicting `corr N δ 0 = M > 0`.
-/

section TurynFiniteAbelianTwoGroup

open OMA.S_wp_lander_s_conjecture
open Polynomial

/-! ### Part 1: Difference-Set Counting and Hadamard `2`-Group Parameter Determination -/

private lemma diffSet_counting {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {D : Finset G} {m : ℕ} (hD : IsDifferenceSet D m) :
    m * (Fintype.card G - 1) = D.card * (D.card - 1) := by
  let offDiag := (D.product D).filter (fun x => x.1 ≠ x.2)
  have hoff_card : offDiag.card = D.card * (D.card - 1) := by
    let diag := (D.product D).filter (fun x => x.1 = x.2)
    have hsum : diag.card + offDiag.card = (D.product D).card :=
      Finset.card_filter_add_card_filter_not (s := D.product D) (p := fun x : G × G => x.1 = x.2)
    have hdiag : diag.card = D.card := by
      have hbi : diag = D.image (fun x => (x, x)) := by
        ext ⟨a, b⟩
        simp only [diag, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
        · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
      rw [hbi, Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
    have hprod : (D.product D).card = D.card * D.card := Finset.card_product D D
    rw [hdiag, hprod] at hsum
    cases hDcard : D.card with
    | zero =>
      rw [hDcard] at hsum
      simp only [zero_mul, zero_add] at hsum
      simp [hsum]
    | succ k =>
      rw [hDcard] at hsum
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub]
      have hmul : (k + 1) * (k + 1) = (k + 1) + (k + 1) * k := by ring
      omega
  have hpart : offDiag.card = m * (Fintype.card G - 1) := by
    have hbi : offDiag = ((Finset.univ : Finset G).erase 1).biUnion
        (fun g => (D.product D).filter (fun x => x.1 * x.2⁻¹ = g)) := by
      ext ⟨a, b⟩
      simp only [offDiag, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
        Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨⟨ha, hb⟩, hne⟩
        exact ⟨a * b⁻¹, fun h1 => hne (mul_inv_eq_one.mp h1), ⟨ha, hb⟩, rfl⟩
      · rintro ⟨g, hg, ⟨ha, hb⟩, hEq⟩
        refine ⟨⟨ha, hb⟩, fun hab => ?_⟩
        subst hab
        exact hg (by simpa using hEq.symm)
    rw [hbi, Finset.card_biUnion]
    · calc ∑ g ∈ (Finset.univ : Finset G).erase 1,
              ((D.product D).filter (fun x => x.1 * x.2⁻¹ = g)).card
          = ∑ _g ∈ (Finset.univ : Finset G).erase 1, m :=
            Finset.sum_congr rfl (fun g hg => hD g (Finset.mem_erase.mp hg).1)
        _ = ((Finset.univ : Finset G).erase 1).card * m := by simp
        _ = m * (Fintype.card G - 1) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ, mul_comm]
    · intro g₁ _ g₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  omega

private lemma exists_pow_two_mul_odd :
    ∀ r : ℕ, 0 < r → ∃ c u : ℕ, r = 2 ^ c * u ∧ u % 2 = 1 := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr
    by_cases he : r % 2 = 0
    · obtain ⟨c, u, hcu, hu⟩ := ih (r / 2) (by omega) (by omega)
      refine ⟨c + 1, u, ?_, hu⟩
      rw [pow_succ', mul_assoc, ← hcu]
      omega
    · exact ⟨0, r, by simp, by omega⟩

private lemma pow_two_dvd_mul_split :
    ∀ (t x y : ℕ), 2 ^ t ∣ x * y → ∃ i j : ℕ, i + j = t ∧ 2 ^ i ∣ x ∧ 2 ^ j ∣ y := by
  intro t
  induction t with
  | zero =>
    intro x y _
    exact ⟨0, 0, rfl, one_dvd x, one_dvd y⟩
  | succ t ih =>
    intro x y hdvd
    rw [pow_succ'] at hdvd
    have h2xy : 2 ∣ x * y := dvd_trans ⟨2 ^ t, rfl⟩ hdvd
    rcases Nat.prime_two.dvd_mul.mp h2xy with ⟨x', rfl⟩ | ⟨y', rfl⟩
    · rw [mul_assoc] at hdvd
      have hdvd' : 2 ^ t ∣ x' * y := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2) hdvd
      obtain ⟨i, j, hij, hix, hjy⟩ := ih x' y hdvd'
      refine ⟨i + 1, j, by omega, ?_, hjy⟩
      rw [pow_succ']
      exact Nat.mul_dvd_mul_left 2 hix
    · have hrw : x * (2 * y') = 2 * (x * y') := by ring
      rw [hrw] at hdvd
      have hdvd' : 2 ^ t ∣ x * y' := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2) hdvd
      obtain ⟨i, j, hij, hix, hjy⟩ := ih x y' hdvd'
      refine ⟨i, j + 1, by omega, hix, ?_⟩
      rw [pow_succ']
      exact Nat.mul_dvd_mul_left 2 hjy

private lemma pow_two_lt_imp_lt {x y : ℕ} (h : 2 ^ x < 2 ^ y) : x < y := by
  by_contra hge
  have hle : 2 ^ y ≤ 2 ^ x := Nat.pow_le_pow_right (by omega) (by omega)
  omega

private lemma hadamard_two_group_params {a k m : ℕ}
    (ha3 : 3 ≤ a) (hm_pos : 0 < m) (hm_lt : m < k) (h2k : 2 * k ≤ 2 ^ a)
    (h2_dvd_k : 2 ∣ k) (h2_dvd_m : 2 ∣ m)
    (hcount : m * (2 ^ a - 1) = k * (k - 1)) (hsq : IsSquare (k - m)) :
    ∃ c : ℕ, 1 ≤ c ∧ a = 2 * c + 2 ∧ k - m = 2 ^ (2 * c) := by
  set b := a - 2
  have hb1 : 1 ≤ b := by omega
  have ha_eq : a = b + 2 := by omega
  have hv_eq : 2 ^ a = 4 * 2 ^ b := by
    rw [ha_eq, pow_add]
    ring
  rcases hsq with ⟨r, hr_mul⟩
  have hr_sq : k - m = r ^ 2 := by simpa [sq] using hr_mul
  have hr_pos : 0 < r := by
    by_contra hr0
    have : r = 0 := by omega
    rw [this] at hr_sq
    omega
  have h2_dvd_r : 2 ∣ r := by
    have h2_sub : 2 ∣ k - m := Nat.dvd_sub h2_dvd_k h2_dvd_m
    rw [hr_sq, sq] at h2_sub
    exact (Nat.prime_two.dvd_mul.mp h2_sub).elim id id
  obtain ⟨c, u, hrcu, hu_odd⟩ := exists_pow_two_mul_odd r hr_pos
  have hc1 : 1 ≤ c := by
    by_contra hc0
    have hc_eq : c = 0 := by omega
    rw [hc_eq, pow_zero, one_mul] at hrcu
    rw [hrcu] at h2_dvd_r
    omega
  have hu1 : 1 ≤ u := by omega
  have hu2_ge1 : 1 ≤ u ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul hu1 hu1
  have h2c_pow : 2 ^ (2 * c) = (2 ^ c) ^ 2 := by
    rw [mul_comm 2 c, pow_mul]
  have hr2_fac_base : r ^ 2 = 2 ^ (2 * c) * u ^ 2 := by
    rw [hrcu, mul_pow, ← h2c_pow]
  -- Integer algebraic identity (S - r) * (S + r) = 4 * 2^b * (2^b - r^2)
  have h2b_ge2 : 2 ≤ 2 ^ b := by
    have hpow : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb1
    simpa using hpow
  have hB_ge2 : (2 : ℤ) ≤ ((2 ^ b : ℕ) : ℤ) := by exact_mod_cast h2b_ge2
  set S : ℤ := 2 * ((2 ^ b : ℕ) : ℤ) - (k : ℤ)
  have hcountZ : ((k : ℤ) - (r : ℤ) ^ 2) * (4 * ((2 ^ b : ℕ) : ℤ) - 1) =
      (k : ℤ) * ((k : ℤ) - 1) := by
    have hv1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by omega)
    have hk1 : 1 ≤ k := by omega
    have hm_eq : (m : ℤ) = (k : ℤ) - (r : ℤ) ^ 2 := by
      have hkm : m + r ^ 2 = k := by omega
      have hkmZ : (m : ℤ) + (r : ℤ) ^ 2 = (k : ℤ) := by exact_mod_cast hkm
      linarith
    have hcZ : (m : ℤ) * (((2 ^ a : ℕ) : ℤ) - 1) = (k : ℤ) * ((k : ℤ) - 1) := by
      zify [hv1, hk1] at hcount
      exact hcount
    have hvZ : ((2 ^ a : ℕ) : ℤ) = 4 * ((2 ^ b : ℕ) : ℤ) := by
      have : ((2 ^ a : ℕ) : ℤ) = ((4 * 2 ^ b : ℕ) : ℤ) := congrArg Nat.cast hv_eq
      push_cast at this
      exact this
    rw [hm_eq, hvZ] at hcZ
    exact hcZ
  have hSR : (S - (r : ℤ)) * (S + (r : ℤ)) =
      4 * ((2 ^ b : ℕ) : ℤ) * (((2 ^ b : ℕ) : ℤ) - (r : ℤ) ^ 2) := by
    dsimp only [S]
    calc (2 * ((2 ^ b : ℕ) : ℤ) - (k : ℤ) - (r : ℤ)) *
           (2 * ((2 ^ b : ℕ) : ℤ) - (k : ℤ) + (r : ℤ))
        = 4 * ((2 ^ b : ℕ) : ℤ) ^ 2 - 4 * ((2 ^ b : ℕ) : ℤ) * (r : ℤ) ^ 2 +
            (k : ℤ) * ((k : ℤ) - 1) -
            ((k : ℤ) - (r : ℤ) ^ 2) * (4 * ((2 ^ b : ℕ) : ℤ) - 1) := by ring
      _ = 4 * ((2 ^ b : ℕ) : ℤ) ^ 2 - 4 * ((2 ^ b : ℕ) : ℤ) * (r : ℤ) ^ 2 +
            (k : ℤ) * ((k : ℤ) - 1) - (k : ℤ) * ((k : ℤ) - 1) := by rw [hcountZ]
      _ = 4 * ((2 ^ b : ℕ) : ℤ) * (((2 ^ b : ℕ) : ℤ) - (r : ℤ) ^ 2) := by ring
  have hk_le : k ≤ 2 * 2 ^ b := by omega
  have hS_nonneg : 0 ≤ S := by
    have hkZ : (k : ℤ) ≤ 2 * ((2 ^ b : ℕ) : ℤ) := by
      have : (k : ℤ) ≤ ((2 * 2 ^ b : ℕ) : ℤ) := by exact_mod_cast hk_le
      push_cast at this
      exact this
    dsimp only [S]
    linarith
  -- Compare r ^ 2 with 2 ^ b
  have hnot_gt : ¬ (2 ^ b < r ^ 2) := by
    intro hgt
    have hgt1 : 2 ^ b + 1 ≤ r ^ 2 := by omega
    have hgtZ : ((2 ^ b : ℕ) : ℤ) + 1 ≤ (r : ℤ) ^ 2 := by
      have : ((2 ^ b + 1 : ℕ) : ℤ) ≤ ((r ^ 2 : ℕ) : ℤ) := by exact_mod_cast hgt1
      push_cast at this
      exact this
    have hmul_nonneg : (0 : ℤ) ≤
        (4 * ((2 ^ b : ℕ) : ℤ) - 1) * ((r : ℤ) ^ 2 - ((2 ^ b : ℕ) : ℤ) - 1) :=
      mul_nonneg (by linarith) (by linarith)
    have hid : S ^ 2 + (3 * ((2 ^ b : ℕ) : ℤ) - 1) +
        (4 * ((2 ^ b : ℕ) : ℤ) - 1) * ((r : ℤ) ^ 2 - ((2 ^ b : ℕ) : ℤ) - 1) = 0 := by
      calc S ^ 2 + (3 * ((2 ^ b : ℕ) : ℤ) - 1) +
             (4 * ((2 ^ b : ℕ) : ℤ) - 1) * ((r : ℤ) ^ 2 - ((2 ^ b : ℕ) : ℤ) - 1)
          = (S - (r : ℤ)) * (S + (r : ℤ)) -
              4 * ((2 ^ b : ℕ) : ℤ) * (((2 ^ b : ℕ) : ℤ) - (r : ℤ) ^ 2) := by ring
        _ = 0 := by rw [hSR, sub_self]
    have hS2_nonneg : 0 ≤ S ^ 2 := sq_nonneg S
    linarith
  have hnot_lt : ¬ (r ^ 2 < 2 ^ b) := by
    intro hlt
    have hltZ : (r : ℤ) ^ 2 < ((2 ^ b : ℕ) : ℤ) := by
      have : ((r ^ 2 : ℕ) : ℤ) < ((2 ^ b : ℕ) : ℤ) := by exact_mod_cast hlt
      push_cast at this
      exact this
    have hprod_pos : 0 < (S - (r : ℤ)) * (S + (r : ℤ)) := by
      rw [hSR]
      have h1 : (0 : ℤ) < 4 * ((2 ^ b : ℕ) : ℤ) := by linarith
      have h2 : (0 : ℤ) < ((2 ^ b : ℕ) : ℤ) - (r : ℤ) ^ 2 := by linarith
      exact mul_pos h1 h2
    have hR_pos : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr_pos
    have hSR_sum_pos : 0 < S + (r : ℤ) := by linarith
    have hSR_diff_pos : 0 < S - (r : ℤ) :=
      (mul_pos_iff_of_pos_right hSR_sum_pos).mp hprod_pos
    set s : ℕ := 2 * 2 ^ b - k
    have hsZ : (s : ℤ) = S := by
      have hsubZ : ((2 * 2 ^ b - k : ℕ) : ℤ) = ((2 * 2 ^ b : ℕ) : ℤ) - (k : ℤ) :=
        Nat.cast_sub hk_le
      have h2mul : ((2 * 2 ^ b : ℕ) : ℤ) = 2 * ((2 ^ b : ℕ) : ℤ) := Nat.cast_mul 2 (2 ^ b)
      change ((2 * 2 ^ b - k : ℕ) : ℤ) = 2 * ((2 ^ b : ℕ) : ℤ) - (k : ℤ)
      rw [hsubZ, h2mul]
    have hrs : r < s := by
      have : (r : ℤ) < (s : ℤ) := by rw [hsZ]; linarith
      exact_mod_cast this
    have hs_lt : s < 2 * 2 ^ b := by omega
    have hnat_eq : (s - r) * (s + r) = 4 * 2 ^ b * (2 ^ b - r ^ 2) := by
      have hZ : (((s - r) * (s + r) : ℕ) : ℤ) = ((4 * 2 ^ b * (2 ^ b - r ^ 2) : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_sub hrs.le, Nat.cast_add, hsZ, hSR,
          Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hlt.le, Nat.cast_pow]
        norm_num
      exact Int.ofNat.inj hZ
    have h2c_lt_b : 2 * c < b := by
      apply pow_two_lt_imp_lt
      have hle_u : 2 ^ (2 * c) ≤ r ^ 2 := by
        rw [hr2_fac_base]
        exact Nat.le_mul_of_pos_right (2 ^ (2 * c)) (by omega)
      exact lt_of_le_of_lt hle_u hlt
    set e := b - 2 * c
    have hb_split : b = 2 * c + e := by omega
    have hdvd_tot : 2 ^ (b + 2 + 2 * c) ∣ (s - r) * (s + r) := by
      have h2b_split : 2 ^ b = 2 ^ (2 * c) * 2 ^ e := by
        rw [hb_split, pow_add]
      have hsub_fac : 2 ^ b - r ^ 2 = 2 ^ (2 * c) * (2 ^ e - u ^ 2) := by
        rw [h2b_split, hr2_fac_base, ← Nat.mul_sub_left_distrib]
      refine ⟨2 ^ e - u ^ 2, ?_⟩
      rw [hnat_eq, hsub_fac]
      have h4 : 4 * 2 ^ b * (2 ^ (2 * c) * (2 ^ e - u ^ 2)) =
          (2 ^ b * 2 ^ 2 * 2 ^ (2 * c)) * (2 ^ e - u ^ 2) := by ring
      rw [h4, ← pow_add, ← pow_add]
    obtain ⟨i, j, hij, hi_dvd, hj_dvd⟩ :=
      pow_two_dvd_mul_split (b + 2 + 2 * c) (s - r) (s + r) hdvd_tot
    have hnot_both : ¬ (c + 2 ≤ i ∧ c + 2 ≤ j) := by
      rintro ⟨hi, hj⟩
      have hd1 : 2 ^ (c + 2) ∣ s - r := dvd_trans (Nat.pow_dvd_pow 2 hi) hi_dvd
      have hd2 : 2 ^ (c + 2) ∣ s + r := dvd_trans (Nat.pow_dvd_pow 2 hj) hj_dvd
      have hdiff_eq : (s + r) - (s - r) = 2 * r := by omega
      have hd_2r : 2 ^ (c + 2) ∣ 2 * r := hdiff_eq ▸ Nat.dvd_sub hd2 hd1
      have h2r_eq : 2 * r = 2 ^ (c + 1) * u := by
        rw [hrcu, pow_succ']
        ring
      have hpow_eq : 2 ^ (c + 2) = 2 ^ (c + 1) * 2 := pow_succ 2 (c + 1)
      rw [h2r_eq, hpow_eq] at hd_2r
      have h2_u : 2 ∣ u :=
        Nat.dvd_of_mul_dvd_mul_left (Nat.one_le_pow (c + 1) 2 (by omega)) hd_2r
      omega
    by_cases hi_le : i ≤ c + 1
    · have hj_ge : b + 2 ≤ j := by omega
      have hpow_dvd : 2 ^ (b + 2) ∣ s + r := dvd_trans (Nat.pow_dvd_pow 2 hj_ge) hj_dvd
      have hle_sr : 2 ^ (b + 2) ≤ s + r := Nat.le_of_dvd (by omega) hpow_dvd
      have h2b2 : 2 ^ (b + 2) = 4 * 2 ^ b := by rw [pow_add]; ring
      omega
    · have hj_le : j ≤ c + 1 := by omega
      have hi_ge : b + 2 ≤ i := by omega
      have hpow_dvd : 2 ^ (b + 2) ∣ s - r := dvd_trans (Nat.pow_dvd_pow 2 hi_ge) hi_dvd
      have hle_sr : 2 ^ (b + 2) ≤ s - r := Nat.le_of_dvd (by omega) hpow_dvd
      have h2b2 : 2 ^ (b + 2) = 4 * 2 ^ b := by rw [pow_add]; ring
      omega
  have hr2_eq : r ^ 2 = 2 ^ b := by omega
  have hr2_fac : 2 ^ (2 * c) * u ^ 2 = 2 ^ b := hr2_fac_base.symm.trans hr2_eq
  have h2c_le_b : 2 * c ≤ b := by
    by_contra hgt
    have hlt_pow : 2 ^ b < 2 ^ (2 * c) := Nat.pow_lt_pow_right (by omega) (by omega)
    have hle_pow : 2 ^ (2 * c) ≤ 2 ^ (2 * c) * u ^ 2 := Nat.le_mul_of_pos_right _ (by omega)
    omega
  set t := b - 2 * c
  have hb_t : b = 2 * c + t := by omega
  rw [hb_t, pow_add] at hr2_fac
  have hu2_eq : u ^ 2 = 2 ^ t :=
    Nat.eq_of_mul_eq_mul_left (Nat.one_le_pow (2 * c) 2 (by omega)) hr2_fac
  have ht0 : t = 0 := by
    by_contra ht_ne
    have h2_pow : 2 ∣ 2 ^ t := dvd_pow_self 2 ht_ne
    rw [← hu2_eq, sq] at h2_pow
    have h2_u : 2 ∣ u := (Nat.prime_two.dvd_mul.mp h2_pow).elim id id
    omega
  have hb_eq : b = 2 * c := by omega
  exact ⟨c, hc1, by omega, by rw [hr_sq, hr2_eq, hb_eq]⟩

/-! ### Part 2: Mod-`2` Polynomial Divisibility and the Negacyclic Period-`M` Parity Lemma -/

private lemma zmod2_neg (u : ZMod 2) : -u = u := by
  revert u
  decide

private lemma zmod2_mul_eq_zero : ∀ u v : ZMod 2, u * v = 0 → u = 0 ∨ v = 0 := by
  decide

private lemma poly_zmod2_two : (2 : Polynomial (ZMod 2)) = 0 := by
  ext n
  have h2 : (2 : Polynomial (ZMod 2)) = C (2 : ZMod 2) := rfl
  have hz : (2 : ZMod 2) = 0 := by decide
  rw [h2, hz, map_zero]

private lemma poly_zmod2_add_self (f : Polynomial (ZMod 2)) : f + f = 0 := by
  rw [← two_mul, poly_zmod2_two, zero_mul]

private lemma poly_zmod2_add_cancel_left (f g : Polynomial (ZMod 2)) : f + (f + g) = g := by
  rw [← add_assoc, poly_zmod2_add_self, zero_add]

private lemma coeff_X_pow_mul_of_lt :
    ∀ (m j : ℕ) (p : Polynomial (ZMod 2)), j < m → (X ^ m * p).coeff j = 0
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | m + 1, 0, p, _ => by
    have hrw : X ^ (m + 1) * p = X * (X ^ m * p) := by rw [pow_succ']; ring
    rw [hrw, Polynomial.coeff_X_mul_zero]
  | m + 1, j + 1, p, hj => by
    have hrw : X ^ (m + 1) * p = X * (X ^ m * p) := by rw [pow_succ']; ring
    rw [hrw, Polynomial.coeff_X_mul]
    exact coeff_X_pow_mul_of_lt m j p (by omega)

private lemma X_add_one_pow_two_pow (r : ℕ) :
    (X + 1 : Polynomial (ZMod 2)) ^ (2 ^ r) = X ^ (2 ^ r) + 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_mul, ih]
    have hsq : (X ^ (2 ^ r) + 1 : Polynomial (ZMod 2)) ^ 2 =
        (X ^ (2 ^ r)) ^ 2 + 2 * X ^ (2 ^ r) + 1 := by ring
    rw [hsq, poly_zmod2_two, zero_mul, add_zero, ← pow_mul, ← pow_succ]

private lemma add_one_dvd_pow_add_one (u : Polynomial (ZMod 2)) (k : ℕ) :
    (u + 1) ∣ u ^ k + 1 := by
  induction k with
  | zero =>
    rw [pow_zero, poly_zmod2_add_self]
    exact dvd_zero (u + 1)
  | succ k ih =>
    have hsplit : u ^ (k + 1) + 1 = u * (u ^ k + 1) + (u + 1) := by
      calc u ^ (k + 1) + 1 = u * u ^ k + 1 + 0 := by rw [pow_succ', add_zero]
        _ = u * u ^ k + 1 + (u + u) := by rw [poly_zmod2_add_self]
        _ = u * (u ^ k + 1) + (u + 1) := by ring
    rw [hsplit]
    exact dvd_add (dvd_mul_of_dvd_right ih u) dvd_rfl

private lemma X_add_one_dvd_iff_eval_one (p : Polynomial (ZMod 2)) :
    (X + 1 : Polynomial (ZMod 2)) ∣ p ↔ eval 1 p = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [eval_mul, eval_add, h11]
  · intro hev
    have hsum := Polynomial.as_sum_support_C_mul_X_pow p
    have hev_sum : eval 1 p = ∑ i ∈ p.support, p.coeff i := by
      conv_lhs => rw [hsum]
      simp [Polynomial.eval_finsetSum]
    have hC0 : ∑ i ∈ p.support, (C (p.coeff i) : Polynomial (ZMod 2)) = 0 := by
      rw [← map_sum, ← hev_sum, hev, map_zero]
    have hdiff : p = ∑ i ∈ p.support, C (p.coeff i) * (X ^ i + 1) := by
      calc p = p + 0 := (add_zero p).symm
        _ = (∑ i ∈ p.support, C (p.coeff i) * X ^ i) +
              (∑ i ∈ p.support, C (p.coeff i)) := by
            conv_lhs => rw [← hC0]; congr; rw [hsum]
        _ = ∑ i ∈ p.support, (C (p.coeff i) * X ^ i + C (p.coeff i)) :=
            Finset.sum_add_distrib.symm
        _ = ∑ i ∈ p.support, C (p.coeff i) * (X ^ i + 1) := by
            refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hdiff]
    exact Finset.dvd_sum (fun i _ => dvd_mul_of_dvd_right (add_one_dvd_pow_add_one X i) _)

private lemma monic_mul_left_cancel {f A B : Polynomial (ZMod 2)} (hf : f.Monic)
    (h : f * A = f * B) : A = B := by
  by_contra hne
  let D := A - B
  have hD_ne : D ≠ 0 := sub_ne_zero.mpr hne
  have hfD : f * D = 0 := by
    dsimp only [D]
    rw [mul_sub, h, sub_self]
  have hlead := Polynomial.coeff_mul_degree_add_degree f D
  rw [hfD, Polynomial.coeff_zero, hf.leadingCoeff, one_mul] at hlead
  exact hD_ne (Polynomial.leadingCoeff_eq_zero.mp hlead.symm)

private lemma zmod2_periodic_int {N : ℕ} {a : ℤ → ZMod 2}
    (hper : ∀ x : ℤ, a (x + (N : ℤ)) = a x) :
    ∀ (x q : ℤ), a (x + q * (N : ℤ)) = a x := by
  intro x q
  induction q using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hrw : x + ((k : ℤ) + 1) * (N : ℤ) = (x + (k : ℤ) * (N : ℤ)) + (N : ℤ) := by ring
    rw [hrw, hper, ih]
  | pred k ih =>
    have hrw : (x + (- (k : ℤ) - 1) * (N : ℤ)) + (N : ℤ) = x + (- (k : ℤ)) * (N : ℤ) := by ring
    rw [← hper (x + (- (k : ℤ) - 1) * (N : ℤ)), hrw, ih]

private lemma poly_sum_rev_dvd {N : ℕ} (hN : 1 ≤ N) (b : ℕ → ZMod 2) {m : ℕ} (hm : m ≤ N)
    (hpowN : (X + 1 : Polynomial (ZMod 2)) ^ N = X ^ N + 1)
    (hdvd : (X + 1 : Polynomial (ZMod 2)) ^ m ∣ ∑ k ∈ Finset.range N, C (b k) * X ^ k) :
    (X + 1 : Polynomial (ZMod 2)) ^ m ∣ ∑ k ∈ Finset.range N, C (b (N - 1 - k)) * X ^ k := by
  let Pb : Polynomial (ZMod 2) := ∑ k ∈ Finset.range N, C (b k) * X ^ k
  let Qb : Polynomial (ZMod 2) := ∑ k ∈ Finset.range N, C (b (N - 1 - k)) * X ^ k
  have hQb_reindex : Qb = ∑ k ∈ Finset.range N, C (b k) * X ^ (N - 1 - k) := by
    dsimp only [Qb]
    refine Finset.sum_bij (fun j _ => N - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj
      have hjN : j < N := Finset.mem_range.mp hj
      exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ hEq
      have h1 : j₁ < N := Finset.mem_range.mp hj₁
      have h2 : j₂ < N := Finset.mem_range.mp hj₂
      omega
    · intro k hk
      have hkN : k < N := Finset.mem_range.mp hk
      exact ⟨N - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      have hjN : j < N := Finset.mem_range.mp hj
      have hsub : N - 1 - (N - 1 - j) = j := by omega
      rw [hsub]
  have hcomp_expand : X ^ (N - 1) * Pb.comp (X ^ (N - 1)) =
      ∑ k ∈ Finset.range N, C (b k) * X ^ ((k + 1) * (N - 1)) := by
    dsimp only [Pb]
    rw [Polynomial.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul]
    calc X ^ (N - 1) * (C (b k) * X ^ ((N - 1) * k))
        = C (b k) * (X ^ (N - 1) * X ^ ((N - 1) * k)) := by ring
      _ = C (b k) * X ^ ((k + 1) * (N - 1)) := by
          rw [← pow_add]
          have hexp : N - 1 + (N - 1) * k = (k + 1) * (N - 1) := by ring
          rw [hexp]
  have hcong : (X ^ N + 1 : Polynomial (ZMod 2)) ∣
      X ^ (N - 1) * Pb.comp (X ^ (N - 1)) + Qb := by
    rw [hcomp_expand, hQb_reindex, ← Finset.sum_add_distrib]
    refine Finset.dvd_sum (fun k hk => ?_)
    have hkN : k < N := Finset.mem_range.mp hk
    have hexp : (k + 1) * (N - 1) = k * N + (N - 1 - k) := by
      zify [hN, (by omega : k ≤ N - 1)]
      ring
    have hterm : C (b k) * X ^ ((k + 1) * (N - 1)) + C (b k) * X ^ (N - 1 - k) =
        C (b k) * X ^ (N - 1 - k) * ((X ^ N) ^ k + 1) := by
      rw [hexp, pow_add, pow_mul]
      ring
    rw [hterm]
    exact dvd_mul_of_dvd_right (add_one_dvd_pow_add_one (X ^ N) k) _
  have hm_comp : (X + 1 : Polynomial (ZMod 2)) ^ m ∣ X ^ (N - 1) * Pb.comp (X ^ (N - 1)) := by
    have hdvdP : (X + 1 : Polynomial (ZMod 2)) ^ m ∣ Pb := hdvd
    rcases hdvdP with ⟨S, hS⟩
    have hcompS : Pb.comp (X ^ (N - 1)) = (X ^ (N - 1) + 1) ^ m * S.comp (X ^ (N - 1)) := by
      have hc : Pb.comp (X ^ (N - 1)) = ((X + 1) ^ m * S).comp (X ^ (N - 1)) :=
        congrArg (fun p => p.comp (X ^ (N - 1))) hS
      rw [hc, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp,
        Polynomial.X_comp, Polynomial.one_comp]
    rw [hcompS]
    have hd1 : (X + 1 : Polynomial (ZMod 2)) ^ m ∣ (X ^ (N - 1) + 1) ^ m :=
      pow_dvd_pow_of_dvd (add_one_dvd_pow_add_one X (N - 1)) m
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd1 _) _
  have hm_cong : (X + 1 : Polynomial (ZMod 2)) ^ m ∣
      X ^ (N - 1) * Pb.comp (X ^ (N - 1)) + Qb := by
    rw [← hpowN] at hcong
    exact dvd_trans (pow_dvd_pow (X + 1 : Polynomial (ZMod 2)) hm) hcong
  have hQb_eq : Qb = X ^ (N - 1) * Pb.comp (X ^ (N - 1)) +
      (X ^ (N - 1) * Pb.comp (X ^ (N - 1)) + Qb) :=
    (poly_zmod2_add_cancel_left _ _).symm
  change (X + 1 : Polynomial (ZMod 2)) ^ m ∣ Qb
  rw [hQb_eq]
  exact dvd_add hm_comp hm_cong

/-- Negacyclic autocorrelation of `A : ℤ → ℤ` of half-period `N`. -/
private lemma corr_antiperiodic {N : ℕ} {A : ℤ → ℤ}
    (hanti : ∀ x : ℤ, A (x + (N : ℤ)) = - A x) (s : ℤ) :
    (∑ k ∈ Finset.range N, A ((k : ℤ) + (s + (N : ℤ))) * A (k : ℤ)) =
      - (∑ k ∈ Finset.range N, A ((k : ℤ) + s) * A (k : ℤ)) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hrw : (k : ℤ) + (s + (N : ℤ)) = ((k : ℤ) + s) + (N : ℤ) := by ring
  rw [hrw, hanti]
  ring

private lemma corr_eq_zero_of_not_dvd {N : ℕ} (hN : 0 < N) {A : ℤ → ℤ}
    (hanti : ∀ x : ℤ, A (x + (N : ℤ)) = - A x)
    (hzero : ∀ s : ℕ, 1 ≤ s → s < N →
      (∑ k ∈ Finset.range N, A ((k : ℤ) + (s : ℤ)) * A (k : ℤ)) = 0)
    {t : ℤ} (hndvd : ¬ ((N : ℤ) ∣ t)) :
    (∑ k ∈ Finset.range N, A ((k : ℤ) + t) * A (k : ℤ)) = 0 := by
  have hN_pos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  have hmod_nonneg : 0 ≤ t % (N : ℤ) := Int.emod_nonneg t (by omega)
  have hmod_lt : t % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos t hN_pos
  have hmod_ne : t % (N : ℤ) ≠ 0 := fun h0 => hndvd (Int.dvd_of_emod_eq_zero h0)
  set r : ℕ := (t % (N : ℤ)).toNat
  have hrZ : (r : ℤ) = t % (N : ℤ) := Int.toNat_of_nonneg hmod_nonneg
  have hr1 : 1 ≤ r := by
    have : (1 : ℤ) ≤ (r : ℤ) := by rw [hrZ]; omega
    exact_mod_cast this
  have hr_lt : r < N := by
    have : (r : ℤ) < (N : ℤ) := by rw [hrZ]; exact hmod_lt
    exact_mod_cast this
  have hshift_zero : ∀ q : ℤ,
      (∑ k ∈ Finset.range N, A ((k : ℤ) + ((r : ℤ) + q * (N : ℤ))) * A (k : ℤ)) = 0 := by
    intro q
    induction q using Int.induction_on with
    | zero =>
      simpa using hzero r hr1 hr_lt
    | succ m ih =>
      have hrw : (r : ℤ) + ((m : ℤ) + 1) * (N : ℤ) = ((r : ℤ) + (m : ℤ) * (N : ℤ)) + (N : ℤ) := by
        ring
      rw [hrw, corr_antiperiodic hanti, ih, neg_zero]
    | pred m ih =>
      have hrw : ((r : ℤ) + (- (m : ℤ) - 1) * (N : ℤ)) + (N : ℤ) = (r : ℤ) + (- (m : ℤ)) * (N : ℤ) := by
        ring
      have hstep := corr_antiperiodic hanti ((r : ℤ) + (- (m : ℤ) - 1) * (N : ℤ))
      rw [hrw, ih] at hstep
      linarith
  have ht_decomp : t = (r : ℤ) + (t / (N : ℤ)) * (N : ℤ) := by
    rw [hrZ]
    have hdiv := Int.mul_ediv_add_emod t (N : ℤ)
    linarith
  rw [ht_decomp]
  exact hshift_zero (t / (N : ℤ))

/-- Key Mod-`2` Period-`M` Parity Lemma: if `A : ℤ → ℤ` is `(2 * M)`-antiperiodic (`M = 2 ^ e`,
`1 ≤ e`) with `2 ∣ corr (2 * M) A 0` and `corr (2 * M) A s = 0` for all `1 ≤ s < 2 * M`, then
`2 ∣ (A x + A (x + M))` for every `x : ℤ`. -/
private lemma parity_period_M {e : ℕ} {A : ℤ → ℤ}
    (hanti : ∀ x : ℤ, A (x + ((2 * 2 ^ e : ℕ) : ℤ)) = - A x)
    (hcorr0 : (2 : ℤ) ∣ ∑ k ∈ Finset.range (2 * 2 ^ e), A (k : ℤ) * A (k : ℤ))
    (hcorrs : ∀ s : ℕ, 1 ≤ s → s < 2 * 2 ^ e →
      (∑ k ∈ Finset.range (2 * 2 ^ e), A ((k : ℤ) + (s : ℤ)) * A (k : ℤ)) = 0) :
    ∀ x : ℤ, (2 : ℤ) ∣ (A x + A (x + ((2 ^ e : ℕ) : ℤ))) := by
  set M : ℕ := 2 ^ e
  set N : ℕ := 2 * M
  have hNZ : (N : ℤ) = 2 * (M : ℤ) := Nat.cast_mul 2 M
  have hM_pos : 1 ≤ M := Nat.one_le_pow e 2 (by omega)
  have hN_pos : 1 ≤ N := by omega
  have hN_pow : N = 2 ^ (e + 1) := by
    change 2 * 2 ^ e = 2 ^ (e + 1)
    rw [pow_succ']
  have hpowM : (X + 1 : Polynomial (ZMod 2)) ^ M = X ^ M + 1 := X_add_one_pow_two_pow e
  have hpowN : (X + 1 : Polynomial (ZMod 2)) ^ N = X ^ N + 1 := by
    rw [hN_pow]
    exact X_add_one_pow_two_pow (e + 1)
  let a : ℤ → ZMod 2 := fun x => (A x : ZMod 2)
  have ha_per : ∀ x : ℤ, a (x + (N : ℤ)) = a x := by
    intro x
    dsimp only [a]
    rw [hanti x, Int.cast_neg, zmod2_neg]
  have ha_per_mul : ∀ x q : ℤ, a (x + q * (N : ℤ)) = a x := zmod2_periodic_int ha_per
  have ha_corr : ∀ s : ℤ, ∑ k ∈ Finset.range N, a ((k : ℤ) + s) * a (k : ℤ) = 0 := by
    intro s
    have hcast : ∑ k ∈ Finset.range N, a ((k : ℤ) + s) * a (k : ℤ) =
        ((∑ k ∈ Finset.range N, A ((k : ℤ) + s) * A (k : ℤ) : ℤ) : ZMod 2) := by
      dsimp only [a]
      push_cast
      rfl
    rw [hcast]
    by_cases hdvd : (N : ℤ) ∣ s
    · rcases hdvd with ⟨q, rfl⟩
      have hmul : ∑ k ∈ Finset.range N, a ((k : ℤ) + (N : ℤ) * q) * a (k : ℤ) =
          ∑ k ∈ Finset.range N, a (k : ℤ) * a (k : ℤ) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        have hrw : (k : ℤ) + (N : ℤ) * q = (k : ℤ) + q * (N : ℤ) := by ring
        rw [hrw, ha_per_mul]
      rw [← hcast, hmul]
      have h0cast : ∑ k ∈ Finset.range N, a (k : ℤ) * a (k : ℤ) =
          ((∑ k ∈ Finset.range N, A (k : ℤ) * A (k : ℤ) : ℤ) : ZMod 2) := by
        dsimp only [a]
        push_cast
        rfl
      rw [h0cast]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hcorr0
    · rw [corr_eq_zero_of_not_dvd (by omega) hanti hcorrs hdvd, Int.cast_zero]
  -- Define P and Q in Polynomial (ZMod 2)
  let b : ℕ → ZMod 2 := fun k => a (k : ℤ)
  let b_rev : ℕ → ZMod 2 := fun k => b (N - 1 - k)
  let P : Polynomial (ZMod 2) := ∑ k ∈ Finset.range N, C (b k) * X ^ k
  let Q : Polynomial (ZMod 2) := ∑ k ∈ Finset.range N, C (b_rev k) * X ^ k
  -- Step A: (X ^ N + 1) ∣ P * Q
  have hdvd_PQ : (X + 1 : Polynomial (ZMod 2)) ^ N ∣ P * Q := by
    rw [hpowN]
    have hQ_re : Q = ∑ l ∈ Finset.range N, C (b l) * X ^ (N - 1 - l) := by
      dsimp only [Q, b_rev]
      refine Finset.sum_bij (fun j _ => N - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj
        have : j < N := Finset.mem_range.mp hj
        exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ hEq
        have : j₁ < N := Finset.mem_range.mp hj₁
        have : j₂ < N := Finset.mem_range.mp hj₂
        omega
      · intro l hl
        have : l < N := Finset.mem_range.mp hl
        exact ⟨N - 1 - l, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        have : j < N := Finset.mem_range.mp hj
        have hsub : N - 1 - (N - 1 - j) = j := by omega
        rw [hsub]
    have hPQ_exp : P * Q = ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
        C (b k * b l) * X ^ (k + (N - 1 - l)) := by
      dsimp only [P]
      rw [hQ_re, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      calc C (b k) * X ^ k * (C (b l) * X ^ (N - 1 - l))
          = (C (b k) * C (b l)) * (X ^ k * X ^ (N - 1 - l)) := by ring
        _ = C (b k * b l) * X ^ (k + (N - 1 - l)) := by rw [← map_mul, ← pow_add]
    let R_mod : Polynomial (ZMod 2) := ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
        C (b k * b l) * X ^ ((k + (N - 1 - l)) % N)
    have hdvd_sum : (X ^ N + 1 : Polynomial (ZMod 2)) ∣ P * Q + R_mod := by
      rw [hPQ_exp]
      dsimp only [R_mod]
      rw [← Finset.sum_add_distrib]
      refine Finset.dvd_sum (fun k _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.dvd_sum (fun l _ => ?_)
      set E := k + (N - 1 - l)
      have hE_div : E = N * (E / N) + E % N := (Nat.div_add_mod E N).symm
      have hterm : C (b k * b l) * X ^ E + C (b k * b l) * X ^ (E % N) =
          C (b k * b l) * X ^ (E % N) * ((X ^ N) ^ (E / N) + 1) := by
        conv_lhs => congr; rw [hE_div, pow_add, pow_mul]
        ring
      rw [hterm]
      exact dvd_mul_of_dvd_right (add_one_dvd_pow_add_one (X ^ N) (E / N)) _
    have hR_zero : R_mod = 0 := by
      dsimp only [R_mod]
      rw [Finset.sum_comm]
      have hinner : ∀ l ∈ Finset.range N,
          (∑ k ∈ Finset.range N, C (b k * b l) * X ^ ((k + (N - 1 - l)) % N)) =
          (∑ r ∈ Finset.range N, C (a ((l : ℤ) + ((r : ℤ) + 1)) * a (l : ℤ)) * X ^ r) := by
        intro l hl
        have hlN : l < N := Finset.mem_range.mp hl
        refine Finset.sum_bij (fun k _ => (k + (N - 1 - l)) % N) ?_ ?_ ?_ ?_
        · intro k _
          exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
        · intro k₁ hk₁ k₂ hk₂ hEq
          have hk₁N : k₁ < N := Finset.mem_range.mp hk₁
          have hk₂N : k₂ < N := Finset.mem_range.mp hk₂
          have h1 : (l + 1 + (k₁ + (N - 1 - l)) % N) % N = k₁ := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hsum1 : l + 1 + (k₁ + (N - 1 - l)) = k₁ + N := by omega
            rw [hsum1, Nat.add_mod_right, Nat.mod_eq_of_lt hk₁N]
          have h2 : (l + 1 + (k₂ + (N - 1 - l)) % N) % N = k₂ := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hsum2 : l + 1 + (k₂ + (N - 1 - l)) = k₂ + N := by omega
            rw [hsum2, Nat.add_mod_right, Nat.mod_eq_of_lt hk₂N]
          rw [← h1, ← h2, hEq]
        · intro r hr
          have hrN : r < N := Finset.mem_range.mp hr
          refine ⟨(l + 1 + r) % N, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
          rw [Nat.add_comm ((l + 1 + r) % N), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hsumr : N - 1 - l + (l + 1 + r) = r + N := by omega
          rw [hsumr, Nat.add_mod_right, Nat.mod_eq_of_lt hrN]
        · intro k hk
          have hkN : k < N := Finset.mem_range.mp hk
          set r := (k + (N - 1 - l)) % N
          have hkr : (l + 1 + r) % N = k := by
            dsimp only [r]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hsum1 : l + 1 + (k + (N - 1 - l)) = k + N := by omega
            rw [hsum1, Nat.add_mod_right, Nat.mod_eq_of_lt hkN]
          have ha_eq : b k = a ((l : ℤ) + ((r : ℤ) + 1)) := by
            dsimp only [b]
            rw [← hkr]
            set m := l + 1 + r
            have hm_div : (m : ℤ) = ((m % N : ℕ) : ℤ) + ((m / N : ℕ) : ℤ) * (N : ℤ) := by
              have hnat : m = N * (m / N) + m % N := (Nat.div_add_mod m N).symm
              have hZ : (m : ℤ) = (N : ℤ) * ((m / N : ℕ) : ℤ) + ((m % N : ℕ) : ℤ) := by
                exact_mod_cast hnat
              linarith
            have hper_m := ha_per_mul ((m % N : ℕ) : ℤ) ((m / N : ℕ) : ℤ)
            rw [← hm_div] at hper_m
            rw [← hper_m]
            have hmZ : (m : ℤ) = (l : ℤ) + ((r : ℤ) + 1) := by
              dsimp only [m]
              push_cast
              ring
            rw [hmZ]
          dsimp only [b] at ha_eq ⊢
          rw [ha_eq]
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      have hzero_r : ∀ r ∈ Finset.range N,
          (∑ l ∈ Finset.range N, C (a ((l : ℤ) + ((r : ℤ) + 1)) * a (l : ℤ)) * X ^ r) = 0 := by
        intro r _
        rw [← Finset.sum_mul, ← map_sum, ha_corr ((r : ℤ) + 1), map_zero, zero_mul]
      rw [Finset.sum_congr rfl hzero_r, Finset.sum_const_zero]
    rw [hR_zero, add_zero] at hdvd_sum
    exact hdvd_sum
  -- Step B: Equal (X + 1)^m divisibility of P and Q for m ≤ N
  have hdvd_iff : ∀ m ≤ N,
      ((X + 1 : Polynomial (ZMod 2)) ^ m ∣ P) ↔ ((X + 1 : Polynomial (ZMod 2)) ^ m ∣ Q) := by
    intro m hm
    constructor
    · exact poly_sum_rev_dvd hN_pos b hm hpowN
    · intro hQ
      have hrev_rev : (∑ k ∈ Finset.range N, C (b_rev (N - 1 - k)) * X ^ k) = P := by
        dsimp only [P, b_rev]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hkN : k < N := Finset.mem_range.mp hk
        have hsub : N - 1 - (N - 1 - k) = k := by omega
        rw [hsub]
      rw [← hrev_rev]
      exact poly_sum_rev_dvd hN_pos b_rev hm hpowN hQ
  -- Step C: Induction up to M shows (X + 1) ^ M ∣ P
  have hdvd_M : ∀ m ≤ M, (X + 1 : Polynomial (ZMod 2)) ^ m ∣ P := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [pow_zero]
      exact one_dvd P
    | succ m ih =>
      intro hmM
      have hm_le : m ≤ M := by omega
      have hPm : (X + 1 : Polynomial (ZMod 2)) ^ m ∣ P := ih hm_le
      have hQm : (X + 1 : Polynomial (ZMod 2)) ^ m ∣ Q :=
        (hdvd_iff m (by omega)).mp hPm
      rcases hPm with ⟨P₁, hP₁⟩
      rcases hQm with ⟨Q₁, hQ₁⟩
      have h2m1_le : 2 * m + 1 ≤ N := by omega
      have hdvd_2m1 : (X + 1 : Polynomial (ZMod 2)) ^ (2 * m + 1) ∣ P * Q :=
        dvd_trans (pow_dvd_pow (X + 1 : Polynomial (ZMod 2)) h2m1_le) hdvd_PQ
      rcases hdvd_2m1 with ⟨T, hT⟩
      have hmul_eq : (X + 1 : Polynomial (ZMod 2)) ^ (2 * m) * (P₁ * Q₁) =
          (X + 1 : Polynomial (ZMod 2)) ^ (2 * m) * ((X + 1) * T) := by
        calc (X + 1 : Polynomial (ZMod 2)) ^ (2 * m) * (P₁ * Q₁)
            = ((X + 1) ^ m * P₁) * ((X + 1) ^ m * Q₁) := by
              rw [two_mul, pow_add]
              ring
          _ = P * Q := by rw [← hP₁, ← hQ₁]
          _ = (X + 1) ^ (2 * m + 1) * T := hT
          _ = (X + 1) ^ (2 * m) * ((X + 1) * T) := by rw [pow_succ]; ring
      have hmon : ((X + 1 : Polynomial (ZMod 2)) ^ (2 * m)).Monic :=
        (Polynomial.monic_X_add_C (1 : ZMod 2)).pow (2 * m)
      have hP1Q1 : P₁ * Q₁ = (X + 1) * T := monic_mul_left_cancel hmon hmul_eq
      have hev0 : eval 1 (P₁ * Q₁) = 0 :=
        (X_add_one_dvd_iff_eval_one (P₁ * Q₁)).mp ⟨T, hP1Q1⟩
      rw [eval_mul] at hev0
      rcases zmod2_mul_eq_zero _ _ hev0 with hP1_ev | hQ1_ev
      · rcases (X_add_one_dvd_iff_eval_one P₁).mpr hP1_ev with ⟨U, hU⟩
        refine ⟨U, ?_⟩
        rw [hP₁, hU, pow_succ]
        ring
      · rcases (X_add_one_dvd_iff_eval_one Q₁).mpr hQ1_ev with ⟨V, hV⟩
        have hQ_succ : (X + 1 : Polynomial (ZMod 2)) ^ (m + 1) ∣ Q :=
          ⟨V, by rw [hQ₁, hV, pow_succ]; ring⟩
        exact (hdvd_iff (m + 1) (by omega)).mpr hQ_succ
  -- Step D: Extract coefficients of P = (X ^ M + 1) * R
  have hXM_dvd : (X ^ M + 1 : Polynomial (ZMod 2)) ∣ P := by
    rw [← hpowM]
    exact hdvd_M M le_rfl
  rcases hXM_dvd with ⟨R, hPR⟩
  have hP_coeff : ∀ n : ℕ, P.coeff n = if n < N then b n else 0 := by
    intro n
    dsimp only [P]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    by_cases hn : n < N
    · rw [Finset.sum_ite_eq (Finset.range N) n b]
      simp [Finset.mem_range, hn]
    · simp only [hn, ↓reduceIte]
      refine Finset.sum_eq_zero (fun k hk => ?_)
      have hkN : k < N := Finset.mem_range.mp hk
      have hkn : n ≠ k := by omega
      simp [hkn]
  have hR_high : ∀ t : ℕ, M ≤ t → R.coeff t = 0 := by
    intro t ht
    by_cases hR0 : R = 0
    · simp [hR0]
    · by_cases hlt_deg : R.natDegree < t
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt_deg
      · exfalso
        have hdeg_ge : M ≤ R.natDegree := by omega
        set d := R.natDegree
        have hP_Md : P.coeff (M + d) = 0 := by
          rw [hP_coeff]
          have : ¬ (M + d < N) := by omega
          simp [this]
        have hPR_Md : ((X ^ M + 1 : Polynomial (ZMod 2)) * R).coeff (M + d) = R.leadingCoeff := by
          rw [add_mul, one_mul, Polynomial.coeff_add, add_comm M d, Polynomial.coeff_X_pow_mul]
          have hgt : R.natDegree < d + M := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, add_zero]
          rfl
        rw [← hPR, hP_Md] at hPR_Md
        exact hR0 (Polynomial.leadingCoeff_eq_zero.mp hPR_Md.symm)
  have hbase_eq : ∀ j : ℕ, j < M → a (j : ℤ) = a ((j : ℤ) + (M : ℤ)) := by
    intro j hj
    have hjN : j < N := by omega
    have hjMN : j + M < N := by omega
    have hc1 : P.coeff j = R.coeff j := by
      rw [hPR, add_mul, one_mul, Polynomial.coeff_add, coeff_X_pow_mul_of_lt M j R hj, zero_add]
    have hc2 : P.coeff (j + M) = R.coeff j := by
      rw [hPR, add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul,
        hR_high (j + M) (by omega), add_zero]
    have hb1 : P.coeff j = b j := by rw [hP_coeff, if_pos hjN]
    have hb2 : P.coeff (j + M) = b (j + M) := by rw [hP_coeff, if_pos hjMN]
    have hbj : b j = b (j + M) := by rw [← hb1, ← hb2, hc1, hc2]
    simpa [b, Nat.cast_add] using hbj
  -- Extend from 0 ≤ j < M to all x : ℤ via mod-N periodicity of a
  intro x
  have hM_posZ : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM_pos
  set j : ℕ := (x % (M : ℤ)).toNat
  have hjZ : (j : ℤ) = x % (M : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))
  have hjM : j < M := by
    have : (j : ℤ) < (M : ℤ) := by rw [hjZ]; exact Int.emod_lt_of_pos x hM_posZ
    exact_mod_cast this
  set q : ℤ := x / (M : ℤ)
  have hx_eq : x = (j : ℤ) + q * (M : ℤ) := by
    rw [hjZ]
    have hdiv := Int.mul_ediv_add_emod x (M : ℤ)
    linarith
  have ha_x : a x = a ((x : ℤ) + (M : ℤ)) := by
    rcases Int.even_or_odd q with ⟨t, hqt⟩ | ⟨t, hqt⟩
    · have hx1 : x = (j : ℤ) + t * (N : ℤ) := by
        rw [hx_eq, hqt, hNZ]
        ring
      have hx2 : x + (M : ℤ) = ((j : ℤ) + (M : ℤ)) + t * (N : ℤ) := by
        rw [hx1]
        ring
      rw [hx2, ha_per_mul, hx1, ha_per_mul]
      exact hbase_eq j hjM
    · have hx1 : x = ((j : ℤ) + (M : ℤ)) + t * (N : ℤ) := by
        rw [hx_eq, hqt, hNZ]
        ring
      have hx2 : x + (M : ℤ) = (j : ℤ) + (t + 1) * (N : ℤ) := by
        rw [hx1, hNZ]
        ring
      rw [hx2, ha_per_mul, hx1, ha_per_mul]
      exact (hbase_eq j hjM).symm
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (A x + A (x + (M : ℤ))) 2).mp
  rw [Int.cast_add]
  change a x + a (x + (M : ℤ)) = 0
  rw [← ha_x]
  have h2z : a x + a x = (2 : ZMod 2) * a x := (two_mul (a x)).symm
  have hz2 : (2 : ZMod 2) = 0 := by decide
  rw [h2z, hz2, zero_mul]

/-! ### Part 3: Negacyclic Halving Step (`A ↦ A₁`) -/

private lemma halving_step {M : ℕ} (hM : 1 ≤ M) {A : ℤ → ℤ}
    (hanti : ∀ x : ℤ, A (x + ((2 * M : ℕ) : ℤ)) = - A x)
    (hcorrs : ∀ s : ℕ, 1 ≤ s → s < 2 * M →
      (∑ k ∈ Finset.range (2 * M), A ((k : ℤ) + (s : ℤ)) * A (k : ℤ)) = 0)
    (hpar : ∀ x : ℤ, (2 : ℤ) ∣ (A x + A (x + (M : ℤ)))) :
    let A₁ : ℤ → ℤ := fun x => (A x + A (x + (M : ℤ))) / 2
    (∀ x : ℤ, A₁ (x + ((2 * M : ℕ) : ℤ)) = - A₁ x) ∧
    (2 * (∑ k ∈ Finset.range (2 * M), A₁ (k : ℤ) * A₁ (k : ℤ)) =
      ∑ k ∈ Finset.range (2 * M), A (k : ℤ) * A (k : ℤ)) ∧
    (∀ s : ℕ, 1 ≤ s → s < 2 * M →
      (∑ k ∈ Finset.range (2 * M), A₁ ((k : ℤ) + (s : ℤ)) * A₁ (k : ℤ)) = 0) := by
  intro A₁
  set N := 2 * M
  have hNZ : (N : ℤ) = 2 * (M : ℤ) := Nat.cast_mul 2 M
  have h2A₁ : ∀ x : ℤ, 2 * A₁ x = A x + A (x + (M : ℤ)) := fun x =>
    Int.mul_ediv_cancel' (hpar x)
  have hA₁_anti : ∀ x : ℤ, A₁ (x + (N : ℤ)) = - A₁ x := by
    intro x
    have h1 := h2A₁ (x + (N : ℤ))
    have h2 := h2A₁ x
    have hrw : (x + (N : ℤ)) + (M : ℤ) = (x + (M : ℤ)) + (N : ℤ) := by ring
    rw [hrw, hanti x, hanti (x + (M : ℤ))] at h1
    linarith
  have hshift_same : ∀ t : ℤ,
      (∑ k ∈ Finset.range N, A ((k : ℤ) + t + (M : ℤ)) * A ((k : ℤ) + (M : ℤ))) =
      (∑ k ∈ Finset.range N, A ((k : ℤ) + t) * A (k : ℤ)) := by
    intro t
    have hN_add : N = M + M := two_mul M
    rw [hN_add, Finset.sum_range_add, Finset.sum_range_add, add_comm]
    congr 1
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      have h1 : ((M + j : ℕ) : ℤ) + t + (M : ℤ) = ((j : ℤ) + t) + (N : ℤ) := by
        rw [hNZ]; push_cast; ring
      have h2 : ((M + j : ℕ) : ℤ) + (M : ℤ) = (j : ℤ) + (N : ℤ) := by
        rw [hNZ]; push_cast; ring
      rw [h1, h2, hanti ((j : ℤ) + t), hanti (j : ℤ)]
      ring
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      have h1 : (j : ℤ) + t + (M : ℤ) = ((M + j : ℕ) : ℤ) + t := by push_cast; ring
      have h2 : (j : ℤ) + (M : ℤ) = ((M + j : ℕ) : ℤ) := by push_cast; ring
      rw [h1, h2]
  have hshift_minus : ∀ t : ℤ,
      (∑ k ∈ Finset.range N, A ((k : ℤ) + t) * A ((k : ℤ) + (M : ℤ))) =
      (∑ k ∈ Finset.range N, A ((k : ℤ) + (t - (M : ℤ))) * A (k : ℤ)) := by
    intro t
    have hN_add : N = M + M := two_mul M
    rw [hN_add, Finset.sum_range_add, Finset.sum_range_add, add_comm]
    congr 1
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      have h1 : ((M + j : ℕ) : ℤ) + t = ((j : ℤ) + (t - (M : ℤ))) + (N : ℤ) := by
        rw [hNZ]; push_cast; ring
      have h2 : ((M + j : ℕ) : ℤ) + (M : ℤ) = (j : ℤ) + (N : ℤ) := by
        rw [hNZ]; push_cast; ring
      rw [h1, h2, hanti ((j : ℤ) + (t - (M : ℤ))), hanti (j : ℤ)]
      ring
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      have h1 : (j : ℤ) + t = ((M + j : ℕ) : ℤ) + (t - (M : ℤ)) := by push_cast; ring
      have h2 : (j : ℤ) + (M : ℤ) = ((M + j : ℕ) : ℤ) := by push_cast; ring
      rw [h1, h2]
  have h4corr : ∀ t : ℤ,
      4 * (∑ k ∈ Finset.range N, A₁ ((k : ℤ) + t) * A₁ (k : ℤ)) =
      2 * (∑ k ∈ Finset.range N, A ((k : ℤ) + t) * A (k : ℤ)) +
      (∑ k ∈ Finset.range N, A ((k : ℤ) + (t + (M : ℤ))) * A (k : ℤ)) +
      (∑ k ∈ Finset.range N, A ((k : ℤ) + (t - (M : ℤ))) * A (k : ℤ)) := by
    intro t
    calc 4 * (∑ k ∈ Finset.range N, A₁ ((k : ℤ) + t) * A₁ (k : ℤ))
        = ∑ k ∈ Finset.range N, (2 * A₁ ((k : ℤ) + t)) * (2 * A₁ (k : ℤ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => by ring)
      _ = ∑ k ∈ Finset.range N,
            (A ((k : ℤ) + t) * A (k : ℤ) +
             A ((k : ℤ) + t + (M : ℤ)) * A ((k : ℤ) + (M : ℤ)) +
             A ((k : ℤ) + t + (M : ℤ)) * A (k : ℤ) +
             A ((k : ℤ) + t) * A ((k : ℤ) + (M : ℤ))) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [h2A₁ ((k : ℤ) + t), h2A₁ (k : ℤ)]
          ring
      _ = (∑ k ∈ Finset.range N, A ((k : ℤ) + t) * A (k : ℤ)) +
          (∑ k ∈ Finset.range N, A ((k : ℤ) + t + (M : ℤ)) * A ((k : ℤ) + (M : ℤ))) +
          (∑ k ∈ Finset.range N, A ((k : ℤ) + (t + (M : ℤ))) * A (k : ℤ)) +
          (∑ k ∈ Finset.range N, A ((k : ℤ) + t) * A ((k : ℤ) + (M : ℤ))) := by
          simp only [Finset.sum_add_distrib]
          have hassoc : (∑ k ∈ Finset.range N, A ((k : ℤ) + t + (M : ℤ)) * A (k : ℤ)) =
              (∑ k ∈ Finset.range N, A ((k : ℤ) + (t + (M : ℤ))) * A (k : ℤ)) :=
            Finset.sum_congr rfl (fun k _ => by rw [add_assoc])
          rw [hassoc]
      _ = 2 * (∑ k ∈ Finset.range N, A ((k : ℤ) + t) * A (k : ℤ)) +
          (∑ k ∈ Finset.range N, A ((k : ℤ) + (t + (M : ℤ))) * A (k : ℤ)) +
          (∑ k ∈ Finset.range N, A ((k : ℤ) + (t - (M : ℤ))) * A (k : ℤ)) := by
          rw [hshift_same t, hshift_minus t]
          ring
  refine ⟨hA₁_anti, ?_, ?_⟩
  · have h0 := h4corr 0
    simp only [add_zero, zero_add, zero_sub] at h0
    have hM_ndvd : ¬ ((N : ℤ) ∣ (M : ℤ)) := by
      rintro ⟨q, hq⟩
      rw [hNZ] at hq
      have hM_posZ : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
      have h2q : 2 * q = 1 := by nlinarith
      omega
    have hmM_ndvd : ¬ ((N : ℤ) ∣ -(M : ℤ)) := fun h => hM_ndvd (dvd_neg.mp h)
    rw [corr_eq_zero_of_not_dvd (by omega) hanti hcorrs hM_ndvd,
        corr_eq_zero_of_not_dvd (by omega) hanti hcorrs hmM_ndvd] at h0
    linarith
  · intro s hs1 hsN
    have hs_eq := h4corr (s : ℤ)
    rw [hcorrs s hs1 hsN, mul_zero, zero_add] at hs_eq
    by_cases hsM : s = M
    · rw [hsM] at hs_eq ⊢
      have hMM : (M : ℤ) + (M : ℤ) = 0 + (N : ℤ) := by rw [hNZ]; ring
      have hsub : (M : ℤ) - (M : ℤ) = 0 := sub_self _
      rw [hMM, hsub, corr_antiperiodic hanti 0] at hs_eq
      simp only [add_zero] at hs_eq
      linarith
    · have hs_posZ : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs1
      have hs_ltZ : (s : ℤ) < 2 * (M : ℤ) := by
        have : (s : ℤ) < ((2 * M : ℕ) : ℤ) := by exact_mod_cast hsN
        push_cast at this
        exact this
      have hsM_neZ : (s : ℤ) ≠ (M : ℤ) := by exact_mod_cast hsM
      have hM_posZ : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
      have hndvd_plus : ¬ ((N : ℤ) ∣ ((s : ℤ) + (M : ℤ))) := by
        rintro ⟨q, hq⟩
        rw [hNZ] at hq
        by_cases hq_le : q ≤ 0
        · nlinarith
        · by_cases hq_ge : 2 ≤ q
          · nlinarith
          · have hq1 : q = 1 := by omega
            rw [hq1] at hq
            exact hsM_neZ (by linarith)
      have hndvd_minus : ¬ ((N : ℤ) ∣ ((s : ℤ) - (M : ℤ))) := by
        rintro ⟨q, hq⟩
        rw [hNZ] at hq
        by_cases hq_le : q ≤ -1
        · nlinarith
        · by_cases hq_ge : 1 ≤ q
          · nlinarith
          · have hq0 : q = 0 := by omega
            rw [hq0] at hq
            exact hsM_neZ (by linarith)
      rw [corr_eq_zero_of_not_dvd (by omega) hanti hcorrs hndvd_plus,
          corr_eq_zero_of_not_dvd (by omega) hanti hcorrs hndvd_minus] at hs_eq
      linarith

/-! ### Part 4: Cyclic Difference-Set Obstruction via `δ` and Two-Step Descent -/

private lemma cyclic_two_group_contradiction {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    {D : Finset G} {m c : ℕ} (hc1 : 1 ≤ c)
    (hv : Fintype.card G = 2 ^ (2 * c + 2))
    (hD : IsDifferenceSet D m) (hm_lt : m < D.card)
    (hn : D.card - m = 2 ^ (2 * c))
    (hcyc : IsCyclic G) : False := by
  set e := 2 * c
  have he2 : 2 ≤ e := by omega
  set M := 2 ^ e
  set N := 2 * M
  set L := 2 * N
  have hNZ : (N : ℤ) = 2 * (M : ℤ) := Nat.cast_mul 2 M
  have hLZ : (L : ℤ) = 2 * (N : ℤ) := Nat.cast_mul 2 N
  have hM_pos : 1 ≤ M := Nat.one_le_pow e 2 (by omega)
  have hL_eq : L = Fintype.card G := by
    rw [hv]
    change 2 * (2 * 2 ^ (2 * c)) = 2 ^ (2 * c + 2)
    rw [pow_add]
    ring
  have hL_pos : 1 ≤ L := by omega
  -- Extract cyclic generator g : G and bijection Fin L ≃ G
  obtain ⟨g, hg_gen⟩ := IsCyclic.exists_generator (α := G)
  have hgL : g ^ L = 1 := by
    rw [hL_eq]
    exact pow_card_eq_one
  have hgLZ : g ^ (L : ℤ) = 1 := by exact_mod_cast hgL
  let φ : Fin L → G := fun j => g ^ (j.val : ℤ)
  have hφ_surj : Function.Surjective φ := by
    intro y
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg_gen y)
    have hL_posZ : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL_pos
    set r : ℕ := (z % (L : ℤ)).toNat
    have hrZ : (r : ℤ) = z % (L : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))
    have hr_lt : r < L := by
      have : (r : ℤ) < (L : ℤ) := by rw [hrZ]; exact Int.emod_lt_of_pos z hL_posZ
      exact_mod_cast this
    refine ⟨⟨r, hr_lt⟩, ?_⟩
    dsimp only [φ]
    have hz_eq : z = (L : ℤ) * (z / (L : ℤ)) + (r : ℤ) := by
      rw [hrZ]
      exact (Int.mul_ediv_add_emod z (L : ℤ)).symm
    conv_rhs => rw [hz_eq, zpow_add, zpow_mul, hgLZ, one_zpow, one_mul]
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_surjective_and_card φ).mpr
      ⟨hφ_surj, (Fintype.card_fin L).trans hL_eq⟩
  let eG : Fin L ≃ G := Equiv.ofBijective φ hφ_bij
  have hg_ne_one : ∀ u : ℕ, 1 ≤ u → u < L → g ^ (u : ℤ) ≠ 1 := by
    intro u hu1 huL h1
    have hφ_eq : φ ⟨u, huL⟩ = φ ⟨0, hL_pos⟩ := by
      dsimp only [φ]
      simpa using h1
    have hinj := hφ_bij.1 hφ_eq
    have hu0 : u = 0 := congrArg Fin.val hinj
    omega
  -- Indicator indD and antipodal difference δ on ℤ
  let indD : ℤ → ℤ := fun x => if g ^ x ∈ D then 1 else 0
  have hindD_per : ∀ x : ℤ, indD (x + (L : ℤ)) = indD x := by
    intro x
    dsimp only [indD]
    rw [zpow_add, hgLZ, mul_one]
  have hsum_indD : ∀ t : ℤ,
      (∑ u ∈ Finset.range L, indD ((u : ℤ) + t) * indD (u : ℤ)) =
      if g ^ t = 1 then (D.card : ℤ) else (m : ℤ) := by
    intro t
    have hfin : (∑ u ∈ Finset.range L, indD ((u : ℤ) + t) * indD (u : ℤ)) =
        ∑ j : Fin L, indD ((j.val : ℤ) + t) * indD (j.val : ℤ) :=
      (Fin.sum_univ_eq_sum_range (fun u => indD ((u : ℤ) + t) * indD (u : ℤ)) L).symm
    rw [hfin]
    have htr : (∑ j : Fin L, indD ((j.val : ℤ) + t) * indD (j.val : ℤ)) =
        ∑ y : G, (if g ^ t * y ∈ D then (1 : ℤ) else 0) * (if y ∈ D then 1 else 0) := by
      rw [← Equiv.sum_comp eG (fun y : G =>
        (if g ^ t * y ∈ D then (1 : ℤ) else 0) * (if y ∈ D then 1 else 0))]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hej : eG j = g ^ (j.val : ℤ) := rfl
      have hgt : g ^ ((j.val : ℤ) + t) = g ^ t * eG j := by
        rw [hej, add_comm, zpow_add]
      dsimp only [indD]
      rw [hgt, hej]
    rw [htr]
    have hboole : (∑ y : G, (if g ^ t * y ∈ D then (1 : ℤ) else 0) * (if y ∈ D then 1 else 0)) =
        ((Finset.univ.filter (fun y : G => g ^ t * y ∈ D ∧ y ∈ D)).card : ℤ) := by
      have hterm : ∀ y : G,
          (if g ^ t * y ∈ D then (1 : ℤ) else 0) * (if y ∈ D then 1 else 0) =
          if g ^ t * y ∈ D ∧ y ∈ D then 1 else 0 := by
        intro y
        by_cases h1 : g ^ t * y ∈ D <;> by_cases h2 : y ∈ D <;> simp [h1, h2]
      simp_rw [hterm, Finset.sum_boole]
    rw [hboole]
    by_cases hgt1 : g ^ t = 1
    · simp only [hgt1, one_mul, and_self, ↓reduceIte]
      have hfilter : Finset.univ.filter (fun y : G => y ∈ D) = D := by
        ext y; simp
      rw [hfilter]
    · simp only [hgt1, ↓reduceIte]
      congr 1
      rw [← hD (g ^ t) hgt1]
      refine Finset.card_bij (fun y _ => (g ^ t * y, y)) ?_ ?_ ?_
      · intro y hy
        rcases (Finset.mem_filter.mp hy).2 with ⟨h1, h2⟩
        simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]
        exact ⟨⟨h1, h2⟩, mul_inv_cancel_right (g ^ t) y⟩
      · intro y₁ _ y₂ _ hEq
        exact congrArg Prod.snd hEq
      · intro p hp
        simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hp
        have hp1 : g ^ t * p.2 = p.1 := by rw [← hp.2, inv_mul_cancel_right]
        exact ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1.symm ▸ hp.1.1, hp.1.2⟩,
          Prod.ext hp1 rfl⟩
  let δ : ℤ → ℤ := fun x => indD x - indD (x + (N : ℤ))
  have hδ_anti : ∀ x : ℤ, δ (x + (N : ℤ)) = - δ x := by
    intro x
    dsimp only [δ]
    have hrw : (x + (N : ℤ)) + (N : ℤ) = x + (L : ℤ) := by
      rw [hLZ]; ring
    rw [hrw, hindD_per x]
    ring
  have hδ_even_zero : ∀ x : ℤ, (2 : ℤ) ∣ δ x → δ x = 0 := by
    intro x hdvd
    dsimp only [δ, indD] at hdvd ⊢
    by_cases h1 : g ^ x ∈ D <;> by_cases h2 : g ^ (x + (N : ℤ)) ∈ D <;>
      simp only [h1, h2, ↓reduceIte] at hdvd ⊢ <;> omega
  have hδ_corr_formula : ∀ t : ℤ,
      (∑ k ∈ Finset.range N, δ ((k : ℤ) + t) * δ (k : ℤ)) =
      (∑ u ∈ Finset.range L, indD ((u : ℤ) + t) * indD (u : ℤ)) -
      (∑ u ∈ Finset.range L, indD ((u : ℤ) + (t + (N : ℤ))) * indD (u : ℤ)) := by
    intro t
    have hL_add : L = N + N := two_mul N
    rw [hL_add, Finset.sum_range_add, Finset.sum_range_add]
    have h1 : (∑ x ∈ Finset.range N, indD (((N + x : ℕ) : ℤ) + t) * indD ((N + x : ℕ) : ℤ)) =
        ∑ k ∈ Finset.range N, indD ((k : ℤ) + t + (N : ℤ)) * indD ((k : ℤ) + (N : ℤ)) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have ha : ((N + k : ℕ) : ℤ) + t = (k : ℤ) + t + (N : ℤ) := by push_cast; ring
      have hb : ((N + k : ℕ) : ℤ) = (k : ℤ) + (N : ℤ) := by push_cast; ring
      rw [ha, hb]
    have h2 : (∑ x ∈ Finset.range N,
          indD (((N + x : ℕ) : ℤ) + (t + (N : ℤ))) * indD ((N + x : ℕ) : ℤ)) =
        ∑ k ∈ Finset.range N, indD ((k : ℤ) + t) * indD ((k : ℤ) + (N : ℤ)) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have ha : ((N + k : ℕ) : ℤ) + (t + (N : ℤ)) = ((k : ℤ) + t) + (L : ℤ) := by
        rw [hLZ]; push_cast; ring
      have hb : ((N + k : ℕ) : ℤ) = (k : ℤ) + (N : ℤ) := by push_cast; ring
      rw [ha, hindD_per ((k : ℤ) + t), hb]
    rw [h1, h2]
    have hsub :
        ((∑ x ∈ Finset.range N, indD ((x : ℤ) + t) * indD (x : ℤ)) +
         (∑ k ∈ Finset.range N, indD ((k : ℤ) + t + (N : ℤ)) * indD ((k : ℤ) + (N : ℤ)))) -
        ((∑ x ∈ Finset.range N, indD ((x : ℤ) + (t + (N : ℤ))) * indD (x : ℤ)) +
         (∑ k ∈ Finset.range N, indD ((k : ℤ) + t) * indD ((k : ℤ) + (N : ℤ)))) =
        ∑ k ∈ Finset.range N,
          (indD ((k : ℤ) + t) * indD (k : ℤ) +
           indD ((k : ℤ) + t + (N : ℤ)) * indD ((k : ℤ) + (N : ℤ)) -
           (indD ((k : ℤ) + (t + (N : ℤ))) * indD (k : ℤ) +
            indD ((k : ℤ) + t) * indD ((k : ℤ) + (N : ℤ)))) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hsub]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    dsimp only [δ]
    rw [← add_assoc (k : ℤ) t (N : ℤ)]
    ring
  have hδ_corr0 : (∑ k ∈ Finset.range N, δ (k : ℤ) * δ (k : ℤ)) = (M : ℤ) := by
    have h0 := hδ_corr_formula 0
    rw [hsum_indD 0, zero_add, hsum_indD (N : ℤ)] at h0
    simp only [add_zero] at h0
    rw [h0]
    have hg0 : g ^ (0 : ℤ) = 1 := zpow_zero g
    have hgN : g ^ (N : ℤ) ≠ 1 := hg_ne_one N (by omega) (by omega)
    simp only [hg0, ↓reduceIte, hgN]
    have hkm : (D.card : ℤ) - (m : ℤ) = ((D.card - m : ℕ) : ℤ) :=
      (Int.ofNat_sub hm_lt.le).symm
    rw [hkm, hn]
  have hδ_corrs : ∀ s : ℕ, 1 ≤ s → s < N →
      (∑ k ∈ Finset.range N, δ ((k : ℤ) + (s : ℤ)) * δ (k : ℤ)) = 0 := by
    intro s hs1 hsN
    rw [hδ_corr_formula (s : ℤ), hsum_indD (s : ℤ), hsum_indD ((s : ℤ) + (N : ℤ))]
    have hgs : g ^ (s : ℤ) ≠ 1 := hg_ne_one s hs1 (by omega)
    have hgsN : g ^ ((s : ℤ) + (N : ℤ)) ≠ 1 := by
      have hcast : (s : ℤ) + (N : ℤ) = ((s + N : ℕ) : ℤ) := by push_cast; rfl
      rw [hcast]
      exact hg_ne_one (s + N) (by omega) (by omega)
    simp only [hgs, hgsN, ↓reduceIte, sub_self]
  -- Step 1 of Halving Descent: δ → A₁
  have hM_even : (2 : ℤ) ∣ (M : ℤ) := by
    have h2M : 2 ∣ M := dvd_pow_self 2 (by omega : e ≠ 0)
    exact_mod_cast h2M
  have hδ_par : ∀ x : ℤ, (2 : ℤ) ∣ (δ x + δ (x + (M : ℤ))) :=
    parity_period_M hδ_anti (hδ_corr0 ▸ hM_even) hδ_corrs
  let A₁ : ℤ → ℤ := fun x => (δ x + δ (x + (M : ℤ))) / 2
  obtain ⟨hA₁_anti, hA₁_corr0_mul, hA₁_corrs⟩ := halving_step hM_pos hδ_anti hδ_corrs hδ_par
  have hA₁_fold : 2 * (∑ k ∈ Finset.range N, A₁ (k : ℤ) * A₁ (k : ℤ)) =
      ∑ k ∈ Finset.range N, δ (k : ℤ) * δ (k : ℤ) := hA₁_corr0_mul
  have hA₁_corr0 : (∑ k ∈ Finset.range N, A₁ (k : ℤ) * A₁ (k : ℤ)) = ((2 ^ (e - 1) : ℕ) : ℤ) := by
    have hMe : (M : ℤ) = 2 * ((2 ^ (e - 1) : ℕ) : ℤ) := by
      have hnat : M = 2 * 2 ^ (e - 1) := by
        change 2 ^ e = 2 * 2 ^ (e - 1)
        conv_lhs => rw [(by omega : e = (e - 1) + 1), pow_succ']
      exact_mod_cast hnat
    have h2eq : 2 * (∑ k ∈ Finset.range N, A₁ (k : ℤ) * A₁ (k : ℤ)) =
        2 * ((2 ^ (e - 1) : ℕ) : ℤ) :=
      hA₁_fold.trans (hδ_corr0.trans hMe)
    linarith
  have hA₁_even : (2 : ℤ) ∣ (∑ k ∈ Finset.range N, A₁ (k : ℤ) * A₁ (k : ℤ)) := by
    rw [hA₁_corr0]
    have h2pow : 2 ∣ 2 ^ (e - 1) := dvd_pow_self 2 (by omega : e - 1 ≠ 0)
    exact_mod_cast h2pow
  -- Step 2 of Halving Descent: A₁ satisfies 2 ∣ (A₁ x + A₁ (x + M)), forcing 2 ∣ δ y for all y!
  have hA₁_par : ∀ x : ℤ, (2 : ℤ) ∣ (A₁ x + A₁ (x + (M : ℤ))) :=
    parity_period_M hA₁_anti hA₁_even hA₁_corrs
  have hA₁_collapse : ∀ x : ℤ, A₁ x + A₁ (x + (M : ℤ)) = δ (x + (M : ℤ)) := by
    intro x
    have h1 : 2 * A₁ x = δ x + δ (x + (M : ℤ)) := Int.mul_ediv_cancel' (hδ_par x)
    have h2 : 2 * A₁ (x + (M : ℤ)) = δ (x + (M : ℤ)) + δ ((x + (M : ℤ)) + (M : ℤ)) :=
      Int.mul_ediv_cancel' (hδ_par (x + (M : ℤ)))
    have hrw : (x + (M : ℤ)) + (M : ℤ) = x + (N : ℤ) := by
      rw [hNZ]; ring
    rw [hrw, hδ_anti x] at h2
    linarith
  have hδ_zero : ∀ y : ℤ, δ y = 0 := by
    intro y
    apply hδ_even_zero y
    have hpar := hA₁_par (y - (M : ℤ))
    rw [hA₁_collapse (y - (M : ℤ)), sub_add_cancel] at hpar
    exact hpar
  have hcorr0_zero : (∑ k ∈ Finset.range N, δ (k : ℤ) * δ (k : ℤ)) = 0 :=
    Finset.sum_eq_zero (fun k _ => by rw [hδ_zero (k : ℤ), zero_mul])
  have hM_posZ : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM_pos
  linarith

end TurynFiniteAbelianTwoGroup

theorem OMA.solution : OMA.R_wp_lander_s_conjecture_R1_H1_R1.H1 := by
  intro G _ _ _ D multiplicity p _ ⟨a, ha⟩ hD hm_pos hm_lt h2k hp hpv hpk hpm h4p hsq P hcycP
  have hp_dvd2 : p ∣ 2 := hp.dvd_of_dvd_pow (ha ▸ hpv)
  have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_dvd2
  subst hp2
  have h8 : 8 ≤ 2 ^ a := ha ▸ h4p
  have ha3 : 3 ≤ a := by
    rcases a with _ | _ | _ | a
    · change 8 ≤ 1 at h8; omega
    · change 8 ≤ 2 at h8; omega
    · change 8 ≤ 4 at h8; omega
    · omega
  have htop_p : IsPGroup 2 (⊤ : Subgroup G) := by
    intro x
    refine ⟨a, Subtype.ext ?_⟩
    change (x : G) ^ (2 ^ a) = 1
    rw [← ha]
    exact pow_card_eq_one
  have hP_top : (P : Subgroup G) = ⊤ := (P.is_maximal' htop_p le_top).symm
  have hsurj : Function.Surjective (P : Subgroup G).subtype := by
    intro x
    exact ⟨⟨x, hP_top.symm ▸ Subgroup.mem_top x⟩, rfl⟩
  have hcycG : IsCyclic G := isCyclic_of_surjective (P : Subgroup G).subtype hsurj
  have hcount : multiplicity * (2 ^ a - 1) = D.card * (D.card - 1) := by
    simpa [ha] using diffSet_counting hD
  have h2k_le : 2 * D.card ≤ 2 ^ a := ha ▸ h2k
  obtain ⟨c, hc1, ha_eq, hn_eq⟩ :=
    hadamard_two_group_params ha3 hm_pos hm_lt h2k_le hpk hpm hcount hsq
  exact cyclic_two_group_contradiction hc1 (ha.trans (ha_eq ▸ rfl)) hD hm_lt hn_eq hcycG
