import OMAReductions.R_opg_odd_incongruent_covering_systems_R1_H2_R1_H2_R1
import Mathlib

/-!
# Odd Incongruent Covering Systems: Quantitative Cardinality Bounds and Modulus-3 Split

Refines the non-squarefree branch `opg-odd-incongruent-covering-systems.R1.H2.R1.H2.R1.H1`.
Using the reciprocal-sum inequality `∑ 1 / n_i ≥ 1` and an order-embedding comparison against
consecutive odd integers, we unconditionally prove:
1. Every odd distinct-moduli covering system has at least `7` congruences (`7 ≤ k`), since
   `1/3 + 1/5 + 1/7 + 1/9 + 1/11 + 1/13 < 1`.
2. Every odd distinct-moduli covering system omitting modulus `3` (so `5 ≤ n i` for all `i`)
   has at least `13` congruences (`13 ≤ k`), since `∑_{j=0}^{11} 1/(5 + 2j) < 1`.

We then split the remaining non-squarefree branch according to whether `3` occurs among the moduli.
-/

namespace OMA.R_opg_odd_incongruent_covering_systems_R1_H2_R1_H2_R1_H1_R1

private lemma covers_sum_inv_ge_one {k : ℕ} (a : Fin k → ℤ) (n : Fin k → ℕ)
    (hn : ∀ i, 0 < n i) (hcov : OMA.S_opg_odd_incongruent_covering_systems.Covers a n) :
    (1 : ℚ) ≤ ∑ i : Fin k, (1 : ℚ) / (n i) := by
  let M : ℕ := ∏ i : Fin k, n i
  have hM_pos : 0 < M := Finset.prod_pos fun i _ => hn i
  have hcov_range : Finset.range M ⊆
      Finset.univ.biUnion fun i =>
        (Finset.range M).filter fun x : ℕ => (x : ℤ) ≡ a i [ZMOD (n i : ℤ)] := by
    intro x hx
    obtain ⟨i, hi⟩ := hcov (x : ℤ)
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hx, hi⟩⟩
  have hcard_le : M ≤ ∑ i : Fin k,
      ((Finset.range M).filter fun x : ℕ => (x : ℤ) ≡ a i [ZMOD (n i : ℤ)]).card := by
    calc M = (Finset.range M).card := (Finset.card_range M).symm
      _ ≤ (Finset.univ.biUnion fun i =>
            (Finset.range M).filter fun x : ℕ => (x : ℤ) ≡ a i [ZMOD (n i : ℤ)]).card :=
          Finset.card_le_card hcov_range
      _ ≤ ∑ i : Fin k,
            ((Finset.range M).filter fun x : ℕ => (x : ℤ) ≡ a i [ZMOD (n i : ℤ)]).card :=
          Finset.card_biUnion_le
  have hfilter_card : ∀ i : Fin k,
      ((Finset.range M).filter fun x : ℕ => (x : ℤ) ≡ a i [ZMOD (n i : ℤ)]).card = M / n i := by
    intro i
    have hni : 0 < n i := hn i
    have hdvd : n i ∣ M := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hM_eq : M = M / n i * n i := (Nat.div_mul_cancel hdvd).symm
    let s : ℕ := (a i % (n i : ℤ)).toNat
    have hs_coe : (s : ℤ) = a i % (n i : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr hni.ne'))
    have hs_lt : s < n i := by
      have h := Int.emod_lt_of_pos (a i) (by omega : (0 : ℤ) < (n i : ℤ))
      omega
    have hset : (Finset.range M).filter (fun x : ℕ => (x : ℤ) ≡ a i [ZMOD (n i : ℤ)]) =
        (Finset.range (M / n i)).image (fun r => r * n i + s) := by
      ext x
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      simp only [Int.ModEq, Finset.mem_range]
      constructor
      · rintro ⟨hx, hmod⟩
        have hx_coe : (x : ℤ) % (n i : ℤ) = ((x % n i : ℕ) : ℤ) := (Int.natCast_emod x (n i)).symm
        have hxmod : x % n i = s := by omega
        refine ⟨x / n i, ?_, ?_⟩
        · rw [hM_eq] at hx
          exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx)
        · have hdiv := Nat.div_add_mod x (n i)
          rw [Nat.mul_comm] at hdiv
          omega
      · rintro ⟨r, hr, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [hM_eq]
          nlinarith
        · have hmod : (r * n i + s) % n i = s := by
            rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hs_lt]
          rw [← Int.natCast_emod, hmod, hs_coe]
    rw [hset, Finset.card_image_of_injective _ (fun r₁ r₂ h => by
      have : r₁ * n i = r₂ * n i := by omega
      exact Nat.eq_of_mul_eq_mul_right hni this), Finset.card_range]
  have hsum_nat : M ≤ ∑ i : Fin k, M / n i := by
    simpa [hfilter_card] using hcard_le
  have hM_q : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM_pos
  have hsum_q : (M : ℚ) ≤ ∑ i : Fin k, (M : ℚ) / (n i : ℚ) := by
    have h1 : (M : ℚ) ≤ ∑ i : Fin k, ((M / n i : ℕ) : ℚ) := by
      exact_mod_cast hsum_nat
    refine h1.trans_eq ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdvd : n i ∣ M := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (hn i).ne')]
  have hmul : (M : ℚ) * 1 ≤ (M : ℚ) * ∑ i : Fin k, (1 : ℚ) / (n i : ℚ) := by
    rw [mul_one, Finset.mul_sum]
    refine hsum_q.trans_eq ?_
    refine Finset.sum_congr rfl fun i _ => by ring
  exact le_of_mul_le_mul_left hmul hM_q

private lemma odd_orderEmb_ge (S : Finset ℕ) (a : ℕ) (hS : ∀ m ∈ S, Odd m ∧ a ≤ m) :
    ∀ (j : ℕ) (hj : j < S.card), a + 2 * j ≤ S.orderEmbOfFin rfl ⟨j, hj⟩ := by
  intro j
  induction j with
  | zero =>
    intro hj
    simpa using (hS _ (S.orderEmbOfFin_mem rfl ⟨0, hj⟩)).2
  | succ j ih =>
    intro hj
    have hj' : j < S.card := Nat.lt_of_succ_lt hj
    have hprev := ih hj'
    have hlt : S.orderEmbOfFin rfl ⟨j, hj'⟩ < S.orderEmbOfFin rfl ⟨j + 1, hj⟩ :=
      (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
    obtain ⟨r₁, hr₁⟩ := (hS _ (S.orderEmbOfFin_mem rfl ⟨j, hj'⟩)).1
    obtain ⟨r₂, hr₂⟩ := (hS _ (S.orderEmbOfFin_mem rfl ⟨j + 1, hj⟩)).1
    omega

private lemma odd_finset_sum_inv_le (S : Finset ℕ) (a : ℕ) (ha_pos : 0 < a)
    (hS : ∀ m ∈ S, Odd m ∧ a ≤ m) :
    ∑ m ∈ S, (1 : ℚ) / (m : ℚ) ≤
      ∑ j ∈ Finset.range S.card, (1 : ℚ) / ((a + 2 * j : ℕ) : ℚ) := by
  let f : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
  have himg : Finset.univ.image (fun i : Fin S.card => f i) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact S.orderEmbOfFin_mem rfl i
    · rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]
  have hsum_eq : ∑ m ∈ S, (1 : ℚ) / (m : ℚ) = ∑ i : Fin S.card, (1 : ℚ) / (f i : ℚ) := by
    conv_lhs => rw [← himg]
    exact Finset.sum_image (fun i _ j _ h => f.injective h)
  rw [hsum_eq, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_le_sum fun i _ => ?_
  have hge : a + 2 * i.val ≤ f i := odd_orderEmb_ge S a hS i.val i.isLt
  have hpos : (0 : ℚ) < ((a + 2 * i.val : ℕ) : ℚ) := by
    exact_mod_cast (by omega : 0 < a + 2 * i.val)
  have hge_q : ((a + 2 * i.val : ℕ) : ℚ) ≤ (f i : ℚ) := by exact_mod_cast hge
  exact one_div_le_one_div_of_le hpos hge_q

private lemma sum_range_inv_mono (a m n : ℕ) (hmn : m ≤ n) :
    ∑ j ∈ Finset.range m, (1 : ℚ) / ((a + 2 * j : ℕ) : ℚ) ≤
      ∑ j ∈ Finset.range n, (1 : ℚ) / ((a + 2 * j : ℕ) : ℚ) := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) ?_
  intro j _ _
  positivity

private lemma covering_card_ge_seven {k : ℕ} (a : Fin k → ℤ) (n : Fin k → ℕ)
    (hodd : ∀ i, Odd (n i) ∧ 1 < n i) (hinj : Function.Injective n)
    (hcov : OMA.S_opg_odd_incongruent_covering_systems.Covers a n) :
    7 ≤ k := by
  by_contra hk
  have hk6 : k ≤ 6 := by omega
  have hn_pos : ∀ i, 0 < n i := fun i => by linarith [(hodd i).2]
  have hsum1 : (1 : ℚ) ≤ ∑ i : Fin k, (1 : ℚ) / (n i) :=
    covers_sum_inv_ge_one a n hn_pos hcov
  let S : Finset ℕ := Finset.univ.image n
  have hScard : S.card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hS_sum : ∑ i : Fin k, (1 : ℚ) / (n i) = ∑ m ∈ S, (1 : ℚ) / (m : ℚ) := by
    symm
    exact Finset.sum_image (fun i _ j _ h => hinj h)
  have hS_odd : ∀ m ∈ S, Odd m ∧ 3 ≤ m := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨i, _, rfl⟩
    obtain ⟨⟨r, hr⟩, hgt⟩ := hodd i
    exact ⟨⟨r, hr⟩, by omega⟩
  have hle : ∑ m ∈ S, (1 : ℚ) / (m : ℚ) ≤
      ∑ j ∈ Finset.range 6, (1 : ℚ) / ((3 + 2 * j : ℕ) : ℚ) := by
    calc ∑ m ∈ S, (1 : ℚ) / (m : ℚ)
        ≤ ∑ j ∈ Finset.range S.card, (1 : ℚ) / ((3 + 2 * j : ℕ) : ℚ) :=
          odd_finset_sum_inv_le S 3 (by decide) hS_odd
      _ ≤ ∑ j ∈ Finset.range 6, (1 : ℚ) / ((3 + 2 * j : ℕ) : ℚ) :=
          sum_range_inv_mono 3 S.card 6 (hScard.symm ▸ hk6)
  have hlt : ∑ j ∈ Finset.range 6, (1 : ℚ) / ((3 + 2 * j : ℕ) : ℚ) < 1 := by
    norm_num [Finset.sum_range_succ]
  linarith

private lemma covering_card_ge_thirteen_of_no_three {k : ℕ} (a : Fin k → ℤ) (n : Fin k → ℕ)
    (hodd : ∀ i, Odd (n i) ∧ 1 < n i) (hno3 : ∀ i, n i ≠ 3) (hinj : Function.Injective n)
    (hcov : OMA.S_opg_odd_incongruent_covering_systems.Covers a n) :
    13 ≤ k := by
  by_contra hk
  have hk12 : k ≤ 12 := by omega
  have hn_pos : ∀ i, 0 < n i := fun i => by linarith [(hodd i).2]
  have hsum1 : (1 : ℚ) ≤ ∑ i : Fin k, (1 : ℚ) / (n i) :=
    covers_sum_inv_ge_one a n hn_pos hcov
  let S : Finset ℕ := Finset.univ.image n
  have hScard : S.card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hS_sum : ∑ i : Fin k, (1 : ℚ) / (n i) = ∑ m ∈ S, (1 : ℚ) / (m : ℚ) := by
    symm
    exact Finset.sum_image (fun i _ j _ h => hinj h)
  have hS_odd : ∀ m ∈ S, Odd m ∧ 5 ≤ m := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨i, _, rfl⟩
    obtain ⟨⟨r, hr⟩, hgt⟩ := hodd i
    have h3 := hno3 i
    exact ⟨⟨r, hr⟩, by omega⟩
  have hle : ∑ m ∈ S, (1 : ℚ) / (m : ℚ) ≤
      ∑ j ∈ Finset.range 12, (1 : ℚ) / ((5 + 2 * j : ℕ) : ℚ) := by
    calc ∑ m ∈ S, (1 : ℚ) / (m : ℚ)
        ≤ ∑ j ∈ Finset.range S.card, (1 : ℚ) / ((5 + 2 * j : ℕ) : ℚ) :=
          odd_finset_sum_inv_le S 5 (by decide) hS_odd
      _ ≤ ∑ j ∈ Finset.range 12, (1 : ℚ) / ((5 + 2 * j : ℕ) : ℚ) :=
          sum_range_inv_mono 5 S.card 12 (hScard.symm ▸ hk12)
  have hlt : ∑ j ∈ Finset.range 12, (1 : ℚ) / ((5 + 2 * j : ℕ) : ℚ) < 1 := by
    norm_num [Finset.sum_range_succ]
  linarith

/-- Non-squarefree odd covering systems containing modulus `3`, with at least `7` congruences
and at least `5` distinct prime factors. -/
def H1 : Prop :=
  ¬ ∃ (k : ℕ) (a : Fin k → ℤ) (n : Fin k → ℕ),
    7 ≤ k ∧
    (∃ i, n i = 3) ∧
    (∀ i, Odd (n i) ∧ 1 < n i) ∧ Function.Injective n ∧
    OMA.S_opg_odd_incongruent_covering_systems.Covers a n ∧
    (∃ i, ¬ Squarefree (n i)) ∧
    5 ≤ (Finset.univ.biUnion fun i => (n i).primeFactors).card

/-- Non-squarefree odd covering systems omitting modulus `3` (so every modulus is at least `5`),
with at least `13` congruences and at least `5` distinct prime factors. -/
def H2 : Prop :=
  ¬ ∃ (k : ℕ) (a : Fin k → ℤ) (n : Fin k → ℕ),
    13 ≤ k ∧
    (∀ i, Odd (n i) ∧ 5 ≤ n i) ∧ Function.Injective n ∧
    OMA.S_opg_odd_incongruent_covering_systems.Covers a n ∧
    (∃ i, ¬ Squarefree (n i)) ∧
    5 ≤ (Finset.univ.biUnion fun i => (n i).primeFactors).card

theorem main :
    H1 → H2 → OMA.R_opg_odd_incongruent_covering_systems_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 ⟨k, a, n, _hk4, hodd, hinj, hcov, hnsq, h5⟩
  by_cases h3 : ∃ i, n i = 3
  · have hk7 : 7 ≤ k := covering_card_ge_seven a n hodd hinj hcov
    exact h1 ⟨k, a, n, hk7, h3, hodd, hinj, hcov, hnsq, h5⟩
  · push Not at h3
    have hk13 : 13 ≤ k := covering_card_ge_thirteen_of_no_three a n hodd h3 hinj hcov
    have hodd5 : ∀ i, Odd (n i) ∧ 5 ≤ n i := by
      intro i
      obtain ⟨⟨r, hr⟩, hgt⟩ := hodd i
      have hne := h3 i
      exact ⟨⟨r, hr⟩, by omega⟩
    exact h2 ⟨k, a, n, hk13, hodd5, hinj, hcov, hnsq, h5⟩

end OMA.R_opg_odd_incongruent_covering_systems_R1_H2_R1_H2_R1_H1_R1
