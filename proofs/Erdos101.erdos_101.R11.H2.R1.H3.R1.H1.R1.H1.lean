import OMAReductions.R_Erdos101_erdos_101_R11_H2_R1_H3_R1_H1_R1
import Mathlib

/-!
Proof of `Erdos101.erdos_101.R11.H2.R1.H3.R1.H1.R1.H1`:
lower-tail concentration for a linear-sized matching of 3-sets among subsets `S ⊆ Z`
with `|S|^4 ≤ |Z|^3`. Subsets of size `≤ M - 12` are bounded via binomial ratios;
each fixed size `m ∈ [M - 11, M]` is bounded via exact Bernoulli(m/n) moment-generating
factorization at `c = 1 - 1/(r + 1)` combined with the binomial mode bound `W_m ≥ 1/(n+1)`
and an 80th-power Bernoulli inequality.
-/

-- Credit: @longvvy

namespace Erdos101LowerTailProof

open scoped Classical

/-- Elementary Bernoulli inequality for `a ≤ 1`: `1 - n * a ≤ (1 - a) ^ n`. -/
private lemma one_sub_mul_le_pow {a : ℝ} (ha1 : a ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * a ≤ (1 - a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1a : 0 ≤ 1 - a := by linarith
    have hmul : (1 - (n : ℝ) * a) * (1 - a) ≤ (1 - a) ^ n * (1 - a) :=
      mul_le_mul_of_nonneg_right ih h1a
    have hsq : 0 ≤ (n : ℝ) * a ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg a)
    nlinarith

/-- Elementary Bernoulli inequality for `0 ≤ a`: `1 + n * a ≤ (1 + a) ^ n`. -/
private lemma one_add_mul_le_pow {a : ℝ} (ha0 : 0 ≤ a) (n : ℕ) :
    1 + (n : ℝ) * a ≤ (1 + a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1a : 0 ≤ 1 + a := by linarith
    have hmul : (1 + (n : ℝ) * a) * (1 + a) ≤ (1 + a) ^ n * (1 + a) :=
      mul_le_mul_of_nonneg_right ih h1a
    have hsq : 0 ≤ (n : ℝ) * a ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg a)
    nlinarith

/-- One-step binomial ratio below `M`: for `j < M` and `2 * M ≤ n`,
`n * n.choose j ≤ 2 * M * n.choose (j + 1)`. -/
private lemma mul_choose_le_two_mul_choose_succ {n M j : ℕ} (hj : j < M) (h2M : 2 * M ≤ n) :
    n * n.choose j ≤ 2 * M * n.choose (j + 1) := by
  have hrec : n.choose (j + 1) * (j + 1) = n.choose j * (n - j) :=
    Nat.choose_succ_right_eq n j
  have h1 : n ≤ 2 * (n - j) := by omega
  have h2 : j + 1 ≤ M := by omega
  calc n * n.choose j
      ≤ 2 * (n - j) * n.choose j := Nat.mul_le_mul_right _ h1
    _ = 2 * (n.choose j * (n - j)) := by ring
    _ = 2 * (n.choose (j + 1) * (j + 1)) := by rw [hrec]
    _ = 2 * (j + 1) * n.choose (j + 1) := by ring
    _ ≤ 2 * M * n.choose (j + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h2)

/-- Iterated binomial ratio: for `j + d ≤ M` and `2 * M ≤ n`,
`n ^ d * n.choose j ≤ (2 * M) ^ d * n.choose (j + d)`. -/
private lemma pow_mul_choose_le {n M j d : ℕ} (hjd : j + d ≤ M) (h2M : 2 * M ≤ n) :
    n ^ d * n.choose j ≤ (2 * M) ^ d * n.choose (j + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, pow_succ]
    have hstep := mul_choose_le_two_mul_choose_succ (n := n) (M := M) (j := j + d)
      (by omega) h2M
    have hih := ih (by omega)
    calc n ^ d * n * n.choose j
        = n * (n ^ d * n.choose j) := by ring
      _ ≤ n * ((2 * M) ^ d * n.choose (j + d)) := Nat.mul_le_mul_left n hih
      _ = (2 * M) ^ d * (n * n.choose (j + d)) := by ring
      _ ≤ (2 * M) ^ d * (2 * M * n.choose (j + d + 1)) := Nat.mul_le_mul_left _ hstep
      _ = (2 * M) ^ d * (2 * M) * n.choose (j + (d + 1)) := by
          rw [show j + d + 1 = j + (d + 1) by omega]; ring

/-- Monotonicity of `n.choose j` for `j ≤ M` when `2 * M ≤ n`. -/
private lemma choose_mono_le_half {n M a b : ℕ} (hab : a ≤ b) (hbM : b ≤ M) (h2M : 2 * M ≤ n) :
    n.choose a ≤ n.choose b := by
  induction hab with
  | refl => exact le_rfl
  | @step k _ ih =>
    have hkM : k < M := by omega
    have hrec : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) :=
      Nat.choose_succ_right_eq n k
    have hle : k + 1 ≤ n - k := by omega
    have hmul : n.choose k * (k + 1) ≤ n.choose (k + 1) * (k + 1) := by
      rw [hrec]
      exact Nat.mul_le_mul_left _ hle
    exact (ih (by omega)).trans (Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k))

/-- Total Bernoulli weight over all subsets of `Z` equals 1. -/
private lemma sum_powerset_bernoulli {α : Type*} [DecidableEq α] (Z : Finset α) (p : ℝ) :
    ∑ S ∈ Z.powerset, p ^ S.card * (1 - p) ^ (Z.card - S.card) = 1 := by
  have hpart : Z.powerset = (Finset.range (Z.card + 1)).biUnion (fun j => Z.powersetCard j) := by
    ext S
    simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · intro hS
      exact ⟨S.card, Nat.lt_succ_of_le (Finset.card_le_card hS), hS, rfl⟩
    · rintro ⟨_, _, hS, _⟩; exact hS
  have hdisj : Set.PairwiseDisjoint ((Finset.range (Z.card + 1)) : Set ℕ)
      (fun j => Z.powersetCard j) := by
    intro a _ b _ hne
    change Disjoint (Z.powersetCard a) (Z.powersetCard b)
    rw [Finset.disjoint_left]
    intro S h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  rw [hpart, Finset.sum_biUnion hdisj]
  have hterm : ∀ j ∈ Finset.range (Z.card + 1),
      ∑ S ∈ Z.powersetCard j, p ^ S.card * (1 - p) ^ (Z.card - S.card) =
        p ^ j * (1 - p) ^ (Z.card - j) * (Z.card.choose j : ℝ) := by
    intro j _
    calc ∑ S ∈ Z.powersetCard j, p ^ S.card * (1 - p) ^ (Z.card - S.card)
        = ∑ _S ∈ Z.powersetCard j, p ^ j * (1 - p) ^ (Z.card - j) :=
            Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]
      _ = ((Z.powersetCard j).card : ℝ) * (p ^ j * (1 - p) ^ (Z.card - j)) := by simp
      _ = p ^ j * (1 - p) ^ (Z.card - j) * (Z.card.choose j : ℝ) := by
            rw [Finset.card_powersetCard]; ring
  rw [Finset.sum_congr rfl hterm]
  have hbin := add_pow p (1 - p) Z.card
  rw [add_sub_cancel, one_pow] at hbin
  exact hbin.symm

/-- Binomial mode bound: for `1 ≤ m < n` and `p = m / n`, the size-`m` binomial weight
satisfies `1 ≤ (n + 1) * (n.choose m * p ^ m * (1 - p) ^ (n - m))`. -/
private lemma binomial_mode_lower {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) :
    let p : ℝ := (m : ℝ) / (n : ℝ)
    1 ≤ ((n + 1 : ℕ) : ℝ) * ((n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m)) := by
  intro p
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp_pos : 0 < p := div_pos (by exact_mod_cast (show 0 < m by omega)) hn_pos
  have h1p_eq : 1 - p = ((n - m : ℕ) : ℝ) / (n : ℝ) := by
    dsimp only [p]
    rw [Nat.cast_sub hmn.le, sub_div, div_self hn_pos.ne']
  have h1p_pos : 0 < 1 - p := by
    rw [h1p_eq]
    exact div_pos (by exact_mod_cast (show 0 < n - m by omega)) hn_pos
  let W (j : ℕ) : ℝ := (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)
  have hW_step_up : ∀ j < m, W j ≤ W (j + 1) := by
    intro j hjm
    have hjn : j < n := by omega
    have hrec : (n.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n j
    have hpow : (1 - p) ^ (n - j) = (1 - p) ^ (n - (j + 1)) * (1 - p) := by
      rw [← pow_succ, show n - (j + 1) + 1 = n - j by omega]
    have hnonneg : 0 ≤ p ^ j * (1 - p) ^ (n - (j + 1)) :=
      mul_nonneg (pow_nonneg hp_pos.le _) (pow_nonneg h1p_pos.le _)
    have hch_nn : 0 ≤ (n.choose j : ℝ) := Nat.cast_nonneg _
    have hcoef : (n.choose j : ℝ) * (1 - p) ≤ (n.choose (j + 1) : ℝ) * p := by
      have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      suffices h : (n.choose j : ℝ) * (1 - p) * ((j + 1 : ℕ) : ℝ) ≤
          (n.choose (j + 1) : ℝ) * p * ((j + 1 : ℕ) : ℝ) by
        exact le_of_mul_le_mul_right h hj1_pos
      have hLHS : (n.choose j : ℝ) * (1 - p) * ((j + 1 : ℕ) : ℝ) =
          (n.choose j : ℝ) * (((j + 1 : ℕ) : ℝ) * ((n - m : ℕ) : ℝ) / (n : ℝ)) := by
        rw [h1p_eq]; ring
      have hRHS : (n.choose (j + 1) : ℝ) * p * ((j + 1 : ℕ) : ℝ) =
          (n.choose j : ℝ) * (((n - j : ℕ) : ℝ) * (m : ℝ) / (n : ℝ)) := by
        calc (n.choose (j + 1) : ℝ) * p * ((j + 1 : ℕ) : ℝ)
            = ((n.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) * p := by ring
          _ = ((n.choose j : ℝ) * ((n - j : ℕ) : ℝ)) * ((m : ℝ) / (n : ℝ)) := by rw [hrec]
          _ = (n.choose j : ℝ) * (((n - j : ℕ) : ℝ) * (m : ℝ) / (n : ℝ)) := by ring
      rw [hLHS, hRHS]
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hn_pos.le) hch_nn
      have hnat : (j + 1) * (n - m) ≤ (n - j) * m := by
        have h1 : j + 1 ≤ m := by omega
        have h2 : n - m ≤ n - j := by omega
        calc (j + 1) * (n - m) ≤ m * (n - j) := Nat.mul_le_mul h1 h2
          _ = (n - j) * m := by ring
      exact_mod_cast hnat
    dsimp only [W]
    rw [pow_succ, hpow]
    calc (n.choose j : ℝ) * p ^ j * ((1 - p) ^ (n - (j + 1)) * (1 - p))
        = ((n.choose j : ℝ) * (1 - p)) * (p ^ j * (1 - p) ^ (n - (j + 1))) := by ring
      _ ≤ ((n.choose (j + 1) : ℝ) * p) * (p ^ j * (1 - p) ^ (n - (j + 1))) :=
          mul_le_mul_of_nonneg_right hcoef hnonneg
      _ = (n.choose (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (n - (j + 1)) := by ring
  have hW_step_down : ∀ j, m ≤ j → j < n → W (j + 1) ≤ W j := by
    intro j hmj hjn
    have hrec : (n.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n j
    have hpow : (1 - p) ^ (n - j) = (1 - p) ^ (n - (j + 1)) * (1 - p) := by
      rw [← pow_succ, show n - (j + 1) + 1 = n - j by omega]
    have hnonneg : 0 ≤ p ^ j * (1 - p) ^ (n - (j + 1)) :=
      mul_nonneg (pow_nonneg hp_pos.le _) (pow_nonneg h1p_pos.le _)
    have hch_nn : 0 ≤ (n.choose j : ℝ) := Nat.cast_nonneg _
    have hcoef : (n.choose (j + 1) : ℝ) * p ≤ (n.choose j : ℝ) * (1 - p) := by
      have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      suffices h : (n.choose (j + 1) : ℝ) * p * ((j + 1 : ℕ) : ℝ) ≤
          (n.choose j : ℝ) * (1 - p) * ((j + 1 : ℕ) : ℝ) by
        exact le_of_mul_le_mul_right h hj1_pos
      have hLHS : (n.choose (j + 1) : ℝ) * p * ((j + 1 : ℕ) : ℝ) =
          (n.choose j : ℝ) * (((n - j : ℕ) : ℝ) * (m : ℝ) / (n : ℝ)) := by
        calc (n.choose (j + 1) : ℝ) * p * ((j + 1 : ℕ) : ℝ)
            = ((n.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) * p := by ring
          _ = ((n.choose j : ℝ) * ((n - j : ℕ) : ℝ)) * ((m : ℝ) / (n : ℝ)) := by rw [hrec]
          _ = (n.choose j : ℝ) * (((n - j : ℕ) : ℝ) * (m : ℝ) / (n : ℝ)) := by ring
      have hRHS : (n.choose j : ℝ) * (1 - p) * ((j + 1 : ℕ) : ℝ) =
          (n.choose j : ℝ) * (((j + 1 : ℕ) : ℝ) * ((n - m : ℕ) : ℝ) / (n : ℝ)) := by
        rw [h1p_eq]; ring
      rw [hLHS, hRHS]
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hn_pos.le) hch_nn
      have hnat : (n - j) * m ≤ (j + 1) * (n - m) := by
        have h1 : n - j ≤ n - m := by omega
        have h2 : m ≤ j + 1 := by omega
        calc (n - j) * m = m * (n - j) := by ring
          _ ≤ (j + 1) * (n - m) := Nat.mul_le_mul h2 h1
      exact_mod_cast hnat
    dsimp only [W]
    rw [pow_succ, hpow]
    calc (n.choose (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (n - (j + 1))
        = ((n.choose (j + 1) : ℝ) * p) * (p ^ j * (1 - p) ^ (n - (j + 1))) := by ring
      _ ≤ ((n.choose j : ℝ) * (1 - p)) * (p ^ j * (1 - p) ^ (n - (j + 1))) :=
          mul_le_mul_of_nonneg_right hcoef hnonneg
      _ = (n.choose j : ℝ) * p ^ j * ((1 - p) ^ (n - (j + 1)) * (1 - p)) := by ring
  have hup : ∀ d j, j + d ≤ m → W j ≤ W (j + d) := by
    intro d
    induction d with
    | zero => intro j _; simp
    | succ d ih =>
      intro j hjd
      rw [← add_assoc]
      exact (ih j (by omega)).trans (hW_step_up (j + d) (by omega))
  have hdn : ∀ d, m + d ≤ n → W (m + d) ≤ W m := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hmd
      rw [← add_assoc]
      exact (hW_step_down (m + d) (by omega) (by omega)).trans (ih (by omega))
  have hW_le : ∀ j ≤ n, W j ≤ W m := by
    intro j hjn
    rcases le_total j m with hjm | hmj
    · have := hup (m - j) j (by omega)
      rwa [show j + (m - j) = m by omega] at this
    · have := hdn (j - m) (by omega)
      rwa [show m + (j - m) = j by omega] at this
  have hbin : ∑ j ∈ Finset.range (n + 1), W j = 1 := by
    have h := add_pow p (1 - p) n
    rw [add_sub_cancel, one_pow] at h
    exact (Finset.sum_congr rfl fun j _ => by dsimp only [W]; ring).trans h.symm
  calc (1 : ℝ) = ∑ j ∈ Finset.range (n + 1), W j := hbin.symm
    _ ≤ ∑ _j ∈ Finset.range (n + 1), W m :=
        Finset.sum_le_sum fun j hj => hW_le j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ = ((n + 1 : ℕ) : ℝ) * W m := by simp

/-- Exact Bernoulli moment-generating factorization for a pairwise disjoint family of 3-sets. -/
private lemma bernoulli_matching_mgf {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (I : Finset ι) (T : ι → Finset α) (p c : ℝ) :
    ∀ Z : Finset α,
      (∀ i ∈ I, T i ⊆ Z ∧ (T i).card = 3) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (T i) (T j)) →
      ∑ S ∈ Z.powerset,
          p ^ S.card * (1 - p) ^ (Z.card - S.card) *
            c ^ (I.filter (fun i => T i ⊆ S)).card =
        (1 - (1 - c) * p ^ 3) ^ I.card := by
  induction I using Finset.induction_on with
  | empty =>
    intro Z _ _
    simp only [Finset.filter_empty, Finset.card_empty, pow_zero, mul_one]
    exact sum_powerset_bernoulli Z p
  | @insert i₀ I' hi₀ ih =>
    intro Z hT hdisj
    have hTi₀_sub : T i₀ ⊆ Z := (hT i₀ (Finset.mem_insert_self i₀ I')).1
    have hTi₀_card : (T i₀).card = 3 := (hT i₀ (Finset.mem_insert_self i₀ I')).2
    let Z' := Z \ T i₀
    have hZ'_card : Z.card = 3 + Z'.card := by
      have h := Finset.card_sdiff_add_card_eq_card hTi₀_sub
      dsimp only [Z']
      omega
    have hT' : ∀ i ∈ I', T i ⊆ Z' ∧ (T i).card = 3 := by
      intro i hi
      have hi_mem : i ∈ insert i₀ I' := Finset.mem_insert_of_mem hi
      have hsub := (hT i hi_mem).1
      have hd : Disjoint (T i) (T i₀) :=
        hdisj i hi_mem i₀ (Finset.mem_insert_self i₀ I') (fun h => hi₀ (h ▸ hi))
      refine ⟨?_, (hT i hi_mem).2⟩
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨hsub hx, Finset.disjoint_left.mp hd hx⟩
    have hdisj' : ∀ i ∈ I', ∀ j ∈ I', i ≠ j → Disjoint (T i) (T j) :=
      fun i hi j hj hne => hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne
    have hsplit_union : ∀ S : Finset α, (S ∩ T i₀) ∪ (S \ T i₀) = S := by
      intro S; ext x; by_cases h : x ∈ T i₀ <;> simp [h]
    -- Reindex Z.powerset via (T i₀).powerset ×ˢ Z'.powerset
    have hbij :
        ∑ S ∈ Z.powerset,
            p ^ S.card * (1 - p) ^ (Z.card - S.card) *
              c ^ ((insert i₀ I').filter (fun i => T i ⊆ S)).card =
          ∑ ab ∈ (T i₀).powerset ×ˢ Z'.powerset,
            (p ^ ab.1.card * (1 - p) ^ (3 - ab.1.card) * (if T i₀ ⊆ ab.1 then c else 1)) *
            (p ^ ab.2.card * (1 - p) ^ (Z'.card - ab.2.card) *
              c ^ (I'.filter (fun i => T i ⊆ ab.2)).card) := by
      refine Finset.sum_bij (fun S _ => (S ∩ T i₀, S \ T i₀)) ?_ ?_ ?_ ?_
      · intro S hS
        have hSZ := Finset.mem_powerset.mp hS
        rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
        exact ⟨Finset.inter_subset_right, Finset.sdiff_subset_sdiff hSZ Finset.Subset.rfl⟩
      · intro S₁ _ S₂ _ heq
        have h1 : S₁ ∩ T i₀ = S₂ ∩ T i₀ := congrArg Prod.fst heq
        have h2 : S₁ \ T i₀ = S₂ \ T i₀ := congrArg Prod.snd heq
        rw [← hsplit_union S₁, ← hsplit_union S₂, h1, h2]
      · intro ⟨S₁, S₂⟩ hab
        rcases Finset.mem_product.mp hab with ⟨h1, h2⟩
        have h1' := Finset.mem_powerset.mp h1
        have h2' := Finset.mem_powerset.mp h2
        have hdj2 : Disjoint S₂ (T i₀) :=
          Finset.disjoint_left.mpr fun x hx2 hxt => (Finset.mem_sdiff.mp (h2' hx2)).2 hxt
        refine ⟨S₁ ∪ S₂, Finset.mem_powerset.mpr
          (Finset.union_subset (h1'.trans hTi₀_sub) (h2'.trans Finset.sdiff_subset)), ?_⟩
        apply Prod.ext
        · ext x
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hx1 | hx2, hxt⟩
            · exact hx1
            · exact absurd hxt (Finset.disjoint_left.mp hdj2 hx2)
          · intro hx1; exact ⟨Or.inl hx1, h1' hx1⟩
        · ext x
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hx1 | hx2, hxt⟩
            · exact absurd (h1' hx1) hxt
            · exact hx2
          · intro hx2; exact ⟨Or.inr hx2, Finset.disjoint_left.mp hdj2 hx2⟩
      · intro S hS
        have hSZ := Finset.mem_powerset.mp hS
        set S₁ := S ∩ T i₀
        set S₂ := S \ T i₀
        have hS_disj : Disjoint S₁ S₂ :=
          Finset.disjoint_left.mpr fun x hx1 hx2 =>
            (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
        have hcard_S : S.card = S₁.card + S₂.card := by
          conv_lhs => rw [← hsplit_union S]
          exact Finset.card_union_of_disjoint hS_disj
        have hS1_le : S₁.card ≤ 3 :=
          (Finset.card_le_card Finset.inter_subset_right).trans hTi₀_card.le
        have hS2_le : S₂.card ≤ Z'.card :=
          Finset.card_le_card (Finset.sdiff_subset_sdiff hSZ Finset.Subset.rfl)
        have hsub_card : Z.card - S.card = (3 - S₁.card) + (Z'.card - S₂.card) := by omega
        have hfilt_I' : I'.filter (fun i => T i ⊆ S) = I'.filter (fun i => T i ⊆ S₂) := by
          ext i
          simp only [Finset.mem_filter]
          refine and_congr_right fun hi => ?_
          have hTiZ' := (hT' i hi).1
          constructor
          · intro hsub x hx
            exact Finset.mem_sdiff.mpr ⟨hsub hx, (Finset.mem_sdiff.mp (hTiZ' hx)).2⟩
          · intro hsub; exact hsub.trans Finset.sdiff_subset
        have hi₀_iff : T i₀ ⊆ S ↔ T i₀ ⊆ S₁ := by
          constructor
          · intro hsub x hx; exact Finset.mem_inter.mpr ⟨hsub hx, hx⟩
          · intro hsub; exact hsub.trans Finset.inter_subset_left
        have hpow_c : c ^ ((insert i₀ I').filter (fun i => T i ⊆ S)).card =
            (if T i₀ ⊆ S₁ then c else 1) * c ^ (I'.filter (fun i => T i ⊆ S₂)).card := by
          rw [Finset.filter_insert]
          by_cases hS1 : T i₀ ⊆ S₁
          · have hS0 : T i₀ ⊆ S := hi₀_iff.mpr hS1
            rw [if_pos hS0, if_pos hS1,
              Finset.card_insert_of_notMem (fun h => hi₀ (Finset.mem_filter.mp h).1),
              pow_succ', hfilt_I']
          · have hS0 : ¬ T i₀ ⊆ S := fun h => hS1 (hi₀_iff.mp h)
            rw [if_neg hS0, if_neg hS1, one_mul, hfilt_I']
        rw [hsub_card, hcard_S, pow_add, pow_add, hpow_c]
        dsimp only
        ring
    rw [hbij, Finset.sum_product]
    dsimp only
    have hpull : ∀ x ∈ (T i₀).powerset,
        ∑ y ∈ Z'.powerset,
          (p ^ x.card * (1 - p) ^ (3 - x.card) * (if T i₀ ⊆ x then c else 1)) *
            (p ^ y.card * (1 - p) ^ (Z'.card - y.card) * c ^ (I'.filter (fun i => T i ⊆ y)).card) =
        (p ^ x.card * (1 - p) ^ (3 - x.card) * (if T i₀ ⊆ x then c else 1)) *
          ∑ y ∈ Z'.powerset,
            (p ^ y.card * (1 - p) ^ (Z'.card - y.card) * c ^ (I'.filter (fun i => T i ⊆ y)).card) :=
      fun x _ => (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_congr rfl hpull, ← Finset.sum_mul, ih Z' hT' hdisj',
      Finset.card_insert_of_notMem hi₀]
    -- Compute the single 3-set factor = 1 - (1 - c) * p ^ 3
    have hfactor :
        ∑ S₁ ∈ (T i₀).powerset,
            p ^ S₁.card * (1 - p) ^ (3 - S₁.card) * (if T i₀ ⊆ S₁ then c else 1) =
          1 - (1 - c) * p ^ 3 := by
      have hdiff :
          ∀ S₁ ∈ (T i₀).powerset,
            p ^ S₁.card * (1 - p) ^ (3 - S₁.card) * (if T i₀ ⊆ S₁ then c else 1) =
              p ^ S₁.card * (1 - p) ^ ((T i₀).card - S₁.card) +
                if S₁ = T i₀ then (c - 1) * p ^ 3 else 0 := by
        intro S₁ hS₁
        have hsub := Finset.mem_powerset.mp hS₁
        rw [hTi₀_card]
        by_cases heq : S₁ = T i₀
        · subst heq
          simp [hTi₀_card]
          ring
        · have hnot : ¬ T i₀ ⊆ S₁ := fun h => heq (Finset.Subset.antisymm hsub h)
          simp [heq, hnot]
      rw [Finset.sum_congr rfl hdiff, Finset.sum_add_distrib, sum_powerset_bernoulli (T i₀) p,
        Finset.sum_ite_eq' (T i₀).powerset (T i₀)]
      simp only [Finset.mem_powerset, Finset.Subset.rfl, ↓reduceIte]
      ring
    rw [hfactor]
    exact (pow_succ' (1 - (1 - c) * p ^ 3) I'.card).symm

private noncomputable def cEta (η : ℝ) : ℝ :=
  (η / 160) ^ 80 / ((3 : ℝ) ^ 240 * (32 : ℝ) ^ 16)

private lemma cEta_pos {η : ℝ} (hη : 0 < η) : 0 < cEta η :=
  div_pos (pow_pos (div_pos hη (by norm_num)) 80)
    (mul_pos (pow_pos (by norm_num) 240) (pow_pos (by norm_num) 16))

/-- Pure algebraic 80th-power lower bound: separated into its own lemma so large concrete
exponents (`3 ^ 240`, `32 ^ 16`) are never expanded by `whnf`. -/
private lemma qu80_gt_bound {η : ℝ} {n m r q : ℕ}
    (hη : 0 < η)
    (hn_pos : 0 < n) (hm_pos : 0 < m) (hq_pos : 0 < q)
    (hr_le_n : r ≤ n)
    (h3m4 : n ^ 3 < (3 * m) ^ 4)
    (hr1_pow5 : (r + 1) ^ 5 ≤ 32 * n)
    (hq_ge : (η / 160) * (n : ℝ) ≤ (q : ℝ))
    (hn_gt_N₀ : 8 / cEta η < (n : ℝ)) :
    let p : ℝ := (m : ℝ) / (n : ℝ)
    let u : ℝ := p ^ 3 / ((r + 1 : ℕ) : ℝ)
    2 * (n : ℝ) * ((n + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) < ((q : ℝ) * u) ^ 80 := by
  intro p u
  have hcη_pos : 0 < cEta η := cEta_pos hη
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hp_pos : 0 < p := div_pos (by exact_mod_cast hm_pos) hn_pos_r
  have hq_pos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
  have h3p4 : (1 : ℝ) / (n : ℝ) < (3 * p) ^ 4 := by
    have h3m4_r : (n : ℝ) ^ 3 < (3 * (m : ℝ)) ^ 4 := by exact_mod_cast h3m4
    have h3p_eq : (3 * p) ^ 4 = (3 * (m : ℝ)) ^ 4 / (n : ℝ) ^ 4 := by
      dsimp only [p]; rw [← mul_div_assoc, div_pow]
    rw [h3p_eq, div_lt_div_iff₀ hn_pos_r (pow_pos hn_pos_r 4)]
    have : (1 : ℝ) * (n : ℝ) ^ 4 = (n : ℝ) ^ 3 * (n : ℝ) := by ring
    rw [this]
    exact mul_lt_mul_of_pos_right h3m4_r hn_pos_r
  have h3_240_pos : (0 : ℝ) < (3 : ℝ) ^ 240 := pow_pos (by norm_num) 240
  have h32_16_pos : (0 : ℝ) < (32 : ℝ) ^ 16 := pow_pos (by norm_num) 16
  have hp240 : (1 : ℝ) / ((3 : ℝ) ^ 240 * (n : ℝ) ^ 60) < p ^ 240 := by
    have hpow60 : ((1 : ℝ) / (n : ℝ)) ^ 60 < ((3 * p) ^ 4) ^ 60 :=
      pow_lt_pow_left₀ h3p4 (div_nonneg zero_le_one hn_pos_r.le) (by decide)
    rw [div_pow, one_pow, ← pow_mul, mul_pow, show 4 * 60 = 240 by decide] at hpow60
    rw [div_lt_iff₀ (mul_pos h3_240_pos (pow_pos hn_pos_r 60))]
    have hmul : (1 : ℝ) < (3 : ℝ) ^ 240 * p ^ 240 * (n : ℝ) ^ 60 :=
      (div_lt_iff₀ (pow_pos hn_pos_r 60)).mp hpow60
    linarith
  have hr80 : ((r + 1 : ℕ) : ℝ) ^ 80 ≤ (32 : ℝ) ^ 16 * (n : ℝ) ^ 16 := by
    have h5 : ((r + 1 : ℕ) : ℝ) ^ 5 ≤ 32 * (n : ℝ) := by exact_mod_cast hr1_pow5
    have h16 := pow_le_pow_left₀ (pow_nonneg hr1_pos.le 5) h5 16
    rw [← pow_mul, mul_pow, show 5 * 16 = 80 by decide] at h16
    exact h16
  have hq80 : (η / 160) ^ 80 * (n : ℝ) ^ 80 ≤ (q : ℝ) ^ 80 := by
    have h := pow_le_pow_left₀ (mul_nonneg (div_nonneg hη.le (by norm_num)) hn_pos_r.le) hq_ge 80
    rwa [mul_pow] at h
  have hqu_eq : ((q : ℝ) * u) ^ 80 = (q : ℝ) ^ 80 * p ^ 240 / ((r + 1 : ℕ) : ℝ) ^ 80 := by
    dsimp only [u]
    rw [mul_pow, div_pow, ← pow_mul, show 3 * 80 = 240 by decide, mul_div_assoc]
  have hnum_gt :
      (η / 160) ^ 80 * (n : ℝ) ^ 80 * (1 / ((3 : ℝ) ^ 240 * (n : ℝ) ^ 60)) <
        (q : ℝ) ^ 80 * p ^ 240 := by
    calc (η / 160) ^ 80 * (n : ℝ) ^ 80 * (1 / ((3 : ℝ) ^ 240 * (n : ℝ) ^ 60))
        ≤ (q : ℝ) ^ 80 * (1 / ((3 : ℝ) ^ 240 * (n : ℝ) ^ 60)) :=
          mul_le_mul_of_nonneg_right hq80
            (div_nonneg zero_le_one (mul_nonneg h3_240_pos.le (pow_nonneg hn_pos_r.le 60)))
      _ < (q : ℝ) ^ 80 * p ^ 240 := mul_lt_mul_of_pos_left hp240 (pow_pos hq_pos_r 80)
  have hLHS_eq : cEta η * (n : ℝ) ^ 4 * ((32 : ℝ) ^ 16 * (n : ℝ) ^ 16) =
      (η / 160) ^ 80 * (n : ℝ) ^ 80 * (1 / ((3 : ℝ) ^ 240 * (n : ℝ) ^ 60)) := by
    unfold cEta
    have hB_ne : (3 : ℝ) ^ 240 ≠ 0 := h3_240_pos.ne'
    have hD_ne : (32 : ℝ) ^ 16 ≠ 0 := h32_16_pos.ne'
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos_r.ne'
    generalize (η / 160) ^ 80 = A
    generalize (3 : ℝ) ^ 240 = B at hB_ne ⊢
    generalize (32 : ℝ) ^ 16 = D at hD_ne ⊢
    have hpow_split : (n : ℝ) ^ 80 = (n : ℝ) ^ 20 * (n : ℝ) ^ 60 := by
      rw [← pow_add]
    have hpow_4_16 : (n : ℝ) ^ 4 * (n : ℝ) ^ 16 = (n : ℝ) ^ 20 := by
      rw [← pow_add]
    have hn60_ne : (n : ℝ) ^ 60 ≠ 0 := pow_ne_zero 60 hn_ne
    calc A / (B * D) * (n : ℝ) ^ 4 * (D * (n : ℝ) ^ 16)
        = (A / B) * (D / D) * ((n : ℝ) ^ 4 * (n : ℝ) ^ 16) := by ring
      _ = (A / B) * 1 * (n : ℝ) ^ 20 := by rw [div_self hD_ne, hpow_4_16]
      _ = (A / B) * (n : ℝ) ^ 20 * ((n : ℝ) ^ 60 / (n : ℝ) ^ 60) := by
          rw [div_self hn60_ne]; ring
      _ = A * ((n : ℝ) ^ 20 * (n : ℝ) ^ 60) * (1 / (B * (n : ℝ) ^ 60)) := by ring
      _ = A * (n : ℝ) ^ 80 * (1 / (B * (n : ℝ) ^ 60)) := by rw [← hpow_split]
  have hcη_n4 : cEta η * (n : ℝ) ^ 4 < ((q : ℝ) * u) ^ 80 := by
    rw [hqu_eq, lt_div_iff₀ (pow_pos hr1_pos 80)]
    have hLHS_le : cEta η * (n : ℝ) ^ 4 * ((r + 1 : ℕ) : ℝ) ^ 80 ≤
        cEta η * (n : ℝ) ^ 4 * ((32 : ℝ) ^ 16 * (n : ℝ) ^ 16) :=
      mul_le_mul_of_nonneg_left hr80 (mul_nonneg hcη_pos.le (pow_nonneg hn_pos_r.le 4))
    linarith
  have h8_lt : 8 * (n : ℝ) ^ 3 < cEta η * (n : ℝ) ^ 4 := by
    have h8 : 8 < cEta η * (n : ℝ) := by linarith [(div_lt_iff₀ hcη_pos).mp hn_gt_N₀]
    have hmul := mul_lt_mul_of_pos_right h8 (pow_pos hn_pos_r 3)
    have hpow4 : (n : ℝ) * (n : ℝ) ^ 3 = (n : ℝ) ^ 4 := by rw [← pow_succ']
    linarith [show cEta η * (n : ℝ) * (n : ℝ) ^ 3 = cEta η * (n : ℝ) ^ 4 by rw [mul_assoc, hpow4]]
  have hrhs_le : 2 * (n : ℝ) * ((n + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) ≤ 8 * (n : ℝ) ^ 3 := by
    have hn1 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast (show n + 1 ≤ 2 * n by omega)
    have hr1 : ((r + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast (show r + 1 ≤ 2 * n by omega)
    have h1 : 2 * (n : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  linarith

end Erdos101LowerTailProof

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R1_H1_R1.H1 := by
  classical
  open Erdos101LowerTailProof in
  intro η hη
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (8 / cEta η)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (160 / η)
  refine ⟨max (max N₀ N₁) 100000, ?_⟩
  intro α ι _ _ Z I T hZn hIcard hT hdisj
  set n := Z.card
  have hn_ge : 100000 ≤ n := (le_max_right _ _).trans hZn
  have hn_gt_N₀ : 8 / cEta η < (n : ℝ) :=
    hN₀.trans_le (by exact_mod_cast (le_max_left N₀ N₁).trans ((le_max_left _ _).trans hZn))
  have hn_gt_N₁ : 160 / η < (n : ℝ) :=
    hN₁.trans_le (by exact_mod_cast (le_max_right N₀ N₁).trans ((le_max_left _ _).trans hZn))
  set A := Z.powerset.filter (fun S => S.card ^ 4 ≤ n ^ 3)
  set bad := A.filter (fun S => (I.filter (fun i => T i ⊆ S)).card ^ 5 < n)
  change n * bad.card < A.card
  -- Maximum valid size M = max { m ≤ n | m ^ 4 ≤ n ^ 3 }
  let validSizes := (Finset.range (n + 1)).filter (fun m => m ^ 4 ≤ n ^ 3)
  have hvalid_ne : validSizes.Nonempty := ⟨0, by simp [validSizes]⟩
  set M := validSizes.max' hvalid_ne
  have hM_mem : M ∈ validSizes := Finset.max'_mem validSizes hvalid_ne
  have hM_le_n : M ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hM_mem).1)
  have hM_pow : M ^ 4 ≤ n ^ 3 := (Finset.mem_filter.mp hM_mem).2
  have hM_ge100 : 100 ≤ M := by
    have h100_mem : 100 ∈ validSizes := by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      calc 100 ^ 4 = 100000000 := by norm_num
        _ ≤ 100000 ^ 3 := by norm_num
        _ ≤ n ^ 3 := Nat.pow_le_pow_left hn_ge 3
    exact Finset.le_max' validSizes 100 h100_mem
  have h2M_le_n : 2 * M ≤ n := by
    by_contra hgt
    push Not at hgt
    have h1 : n ^ 4 < (2 * M) ^ 4 := Nat.pow_lt_pow_left hgt (by decide)
    have h2 : (2 * M) ^ 4 = 16 * M ^ 4 := by ring
    have h3 : 16 * M ^ 4 ≤ 16 * n ^ 3 := Nat.mul_le_mul_left 16 hM_pow
    have h4 : 16 * n ^ 3 < n ^ 4 := by
      have : 16 * n ^ 3 < n * n ^ 3 :=
        Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) 3)
      simpa [pow_succ'] using this
    omega
  have hM_succ : n ^ 3 < (M + 1) ^ 4 := by
    by_contra hle
    push Not at hle
    have hmem : M + 1 ∈ validSizes := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hle⟩
    have := Finset.le_max' validSizes (M + 1) hmem
    omega
  -- Characterize A as the disjoint union of Z.powersetCard m for m ≤ M
  have hA_eq : A = (Finset.range (M + 1)).biUnion (fun m => Z.powersetCard m) := by
    ext S
    simp only [A, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hSZ, hS4⟩
      have hSm : S.card ∈ validSizes := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.lt_succ_of_le (Finset.card_le_card hSZ), hS4⟩
      exact ⟨S.card, Nat.lt_succ_of_le (Finset.le_max' validSizes S.card hSm), hSZ, rfl⟩
    · rintro ⟨m, hm, hSZ, hcard⟩
      refine ⟨hSZ, ?_⟩
      rw [hcard]
      exact (Nat.pow_le_pow_left (Nat.lt_succ_iff.mp hm) 4).trans hM_pow
  have hdisj_pc : Set.PairwiseDisjoint ((Finset.range (M + 1)) : Set ℕ)
      (fun m => Z.powersetCard m) := by
    intro a _ b _ hne
    change Disjoint (Z.powersetCard a) (Z.powersetCard b)
    rw [Finset.disjoint_left]
    intro S h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  have hA_card : A.card = ∑ m ∈ Finset.range (M + 1), n.choose m := by
    rw [hA_eq, Finset.card_biUnion hdisj_pc]
    exact Finset.sum_congr rfl fun m _ => Finset.card_powersetCard m Z
  -- Partition bad by size m ≤ M
  let badAt (m : ℕ) := (Z.powersetCard m).filter
    (fun S => (I.filter (fun i => T i ⊆ S)).card ^ 5 < n)
  have hbad_eq : bad = (Finset.range (M + 1)).biUnion badAt := by
    ext S
    simp only [bad, hA_eq, badAt, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨m, hm, hS⟩, hlt⟩; exact ⟨m, hm, hS, hlt⟩
    · rintro ⟨m, hm, hS, hlt⟩; exact ⟨⟨m, hm, hS⟩, hlt⟩
  have hdisj_bad : Set.PairwiseDisjoint ((Finset.range (M + 1)) : Set ℕ) badAt :=
    fun a ha b hb hne => Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (hdisj_pc ha hb hne)
  have hbad_card : bad.card = ∑ m ∈ Finset.range (M + 1), (badAt m).card := by
    rw [hbad_eq, Finset.card_biUnion hdisj_bad]
  -- Split range (M + 1) at M - 11
  have hrange_split : Finset.range (M + 1) =
      Finset.range (M - 11) ∪ Finset.Ico (M - 11) (M + 1) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hrange_disj : Disjoint (Finset.range (M - 11)) (Finset.Ico (M - 11) (M + 1)) := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    rw [Finset.mem_range] at h1
    rw [Finset.mem_Ico] at h2
    omega
  -- Part 1: Small sizes (m ≤ M - 12) contribute < A.card / (2 * n)
  have hsmall : 2 * n * (∑ m ∈ Finset.range (M - 11), (badAt m).card) < A.card := by
    have hstep12 : n ^ 12 * n.choose (M - 12) ≤ (2 * M) ^ 12 * n.choose M := by
      have h := pow_mul_choose_le (n := n) (M := M) (j := M - 12) (d := 12) (by omega) h2M_le_n
      rwa [show M - 12 + 12 = M by omega] at h
    have h2M12 : (2 * M) ^ 12 ≤ 4096 * n ^ 9 := by
      have h1 : (2 * M) ^ 12 = 4096 * (M ^ 4) ^ 3 := by ring
      have h2 : (M ^ 4) ^ 3 ≤ (n ^ 3) ^ 3 := Nat.pow_le_pow_left hM_pow 3
      have h3 : (n ^ 3) ^ 3 = n ^ 9 := by ring
      rw [h1, ← h3]
      exact Nat.mul_le_mul_left 4096 h2
    have hchoose_small : n ^ 3 * n.choose (M - 12) ≤ 4096 * n.choose M := by
      have hmul : n ^ 9 * (n ^ 3 * n.choose (M - 12)) ≤ n ^ 9 * (4096 * n.choose M) := by
        calc n ^ 9 * (n ^ 3 * n.choose (M - 12))
            = n ^ 12 * n.choose (M - 12) := by ring
          _ ≤ (2 * M) ^ 12 * n.choose M := hstep12
          _ ≤ (4096 * n ^ 9) * n.choose M := Nat.mul_le_mul_right _ h2M12
          _ = n ^ 9 * (4096 * n.choose M) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by omega) 9)
    have hsum_le : ∑ m ∈ Finset.range (M - 11), (badAt m).card ≤ n * n.choose (M - 12) := by
      calc ∑ m ∈ Finset.range (M - 11), (badAt m).card
          ≤ ∑ m ∈ Finset.range (M - 11), (Z.powersetCard m).card :=
              Finset.sum_le_sum fun m _ => Finset.card_filter_le _ _
        _ = ∑ m ∈ Finset.range (M - 11), n.choose m :=
              Finset.sum_congr rfl fun m _ => Finset.card_powersetCard m Z
        _ ≤ ∑ _m ∈ Finset.range (M - 11), n.choose (M - 12) :=
              Finset.sum_le_sum fun m hm =>
                choose_mono_le_half (M := M) (by have := Finset.mem_range.mp hm; omega)
                  (by omega) h2M_le_n
        _ = (M - 11) * n.choose (M - 12) := by simp
        _ ≤ n * n.choose (M - 12) := Nat.mul_le_mul_right _ (by omega)
    have hM_in_A : n.choose M ≤ A.card := by
      rw [hA_card]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    have hchooseM_pos : 0 < n.choose M := Nat.choose_pos hM_le_n
    have hlt_mul : n * (2 * n * ∑ m ∈ Finset.range (M - 11), (badAt m).card) < n * n.choose M := by
      calc n * (2 * n * ∑ m ∈ Finset.range (M - 11), (badAt m).card)
          ≤ n * (2 * n * (n * n.choose (M - 12))) :=
            Nat.mul_le_mul_left n (Nat.mul_le_mul_left (2 * n) hsum_le)
        _ = 2 * (n ^ 3 * n.choose (M - 12)) := by ring
        _ ≤ 2 * (4096 * n.choose M) := Nat.mul_le_mul_left 2 hchoose_small
        _ = 8192 * n.choose M := by ring
        _ < n * n.choose M := Nat.mul_lt_mul_of_pos_right (by omega) hchooseM_pos
    exact (Nat.lt_of_mul_lt_mul_left hlt_mul).trans_le hM_in_A
  -- Part 2: Large sizes (M - 11 ≤ m ≤ M): 2 * n * (badAt m).card < n.choose m
  let rSet := (Finset.range (n + 1)).filter (fun x => x ^ 5 < n)
  have hrSet_ne : rSet.Nonempty := ⟨0, by simp [rSet]; omega⟩
  set r := rSet.max' hrSet_ne
  have hr_mem : r ∈ rSet := Finset.max'_mem rSet hrSet_ne
  have hr_le_n : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1)
  have hr_pow : r ^ 5 < n := (Finset.mem_filter.mp hr_mem).2
  have hr_ge1 : 1 ≤ r := Finset.le_max' rSet 1 (by simp [rSet]; omega)
  have hr_le_of_pow : ∀ x : ℕ, x ^ 5 < n → x ≤ r := by
    intro x hx
    have hx_le : x ≤ n := by
      by_contra hgt
      push Not at hgt
      have h1 : n ^ 5 < x ^ 5 := Nat.pow_lt_pow_left hgt (by decide)
      have h2 : n ≤ n ^ 5 := Nat.le_self_pow (by decide) n
      omega
    exact Finset.le_max' rSet x (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hx⟩)
  have hr1_pow5 : (r + 1) ^ 5 ≤ 32 * n := by
    have h2r : r + 1 ≤ 2 * r := by omega
    calc (r + 1) ^ 5 ≤ (2 * r) ^ 5 := Nat.pow_le_pow_left h2r 5
      _ = 32 * r ^ 5 := by ring
      _ ≤ 32 * n := Nat.mul_le_mul_left 32 hr_pow.le
  have hlarge_each : ∀ m ∈ Finset.Ico (M - 11) (M + 1),
      2 * n * (badAt m).card < n.choose m := by
    intro m hm
    rcases Finset.mem_Ico.mp hm with ⟨hm_lo, hm_hi⟩
    have hm1 : 1 ≤ m := by omega
    have hmn : m < n := by omega
    have h3m : M + 1 ≤ 3 * m := by omega
    have h3m4 : n ^ 3 < (3 * m) ^ 4 := hM_succ.trans_le (Nat.pow_le_pow_left h3m 4)
    set p : ℝ := (m : ℝ) / (n : ℝ)
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hp_pos : 0 < p := div_pos (by exact_mod_cast (show 0 < m by omega)) hn_pos_r
    have hp_lt1 : p < 1 := (div_lt_one hn_pos_r).mpr (by exact_mod_cast hmn)
    have h1p_pos : 0 < 1 - p := by linarith
    have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
    let c : ℝ := 1 - 1 / ((r + 1 : ℕ) : ℝ)
    let u : ℝ := p ^ 3 / ((r + 1 : ℕ) : ℝ)
    have hc_pos : 0 < c := by
      dsimp only [c]
      have : (1 : ℝ) / ((r + 1 : ℕ) : ℝ) < 1 :=
        (div_lt_one hr1_pos).mpr (by exact_mod_cast (show 1 < r + 1 by omega))
      linarith
    have hc_le1 : c ≤ 1 := by
      dsimp only [c]
      have : (0 : ℝ) ≤ 1 / ((r + 1 : ℕ) : ℝ) := div_nonneg zero_le_one hr1_pos.le
      linarith
    have hu_pos : 0 < u := div_pos (pow_pos hp_pos 3) hr1_pos
    have hu_lt1 : u < 1 := by
      dsimp only [u]
      have hp3_lt1 : p ^ 3 < 1 := pow_lt_one₀ hp_pos.le hp_lt1 (by decide)
      have hr1_ge1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ r + 1 by omega)
      exact (div_lt_one hr1_pos).mpr (hp3_lt1.trans_le hr1_ge1)
    have h1u_eq : 1 - (1 - c) * p ^ 3 = 1 - u := by
      dsimp only [c, u]; ring
    -- Lower bound on MGF restricted to badAt m
    have hmgf_lower :
        ((badAt m).card : ℝ) * (p ^ m * (1 - p) ^ (n - m)) / ((r + 1 : ℕ) : ℝ) ≤
          (1 - u) ^ I.card := by
      have hsum_eq := bernoulli_matching_mgf I T p c Z hT hdisj
      rw [h1u_eq] at hsum_eq
      rw [← hsum_eq]
      have hbad_sub : badAt m ⊆ Z.powerset :=
        fun S hS => Finset.mem_powerset.mpr
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1
      have hterm_nn : ∀ S ∈ Z.powerset,
          0 ≤ p ^ S.card * (1 - p) ^ (n - S.card) *
            c ^ (I.filter (fun i => T i ⊆ S)).card := fun S _ =>
        mul_nonneg (mul_nonneg (pow_nonneg hp_pos.le _) (pow_nonneg h1p_pos.le _))
          (pow_nonneg hc_pos.le _)
      have hterm_bad : ∀ S ∈ badAt m,
          p ^ m * (1 - p) ^ (n - m) / ((r + 1 : ℕ) : ℝ) ≤
            p ^ S.card * (1 - p) ^ (n - S.card) *
              c ^ (I.filter (fun i => T i ⊆ S)).card := by
        intro S hS
        rcases Finset.mem_filter.mp hS with ⟨hSpc, hXlt⟩
        have hScard : S.card = m := (Finset.mem_powersetCard.mp hSpc).2
        have hXle : (I.filter (fun i => T i ⊆ S)).card ≤ r := hr_le_of_pow _ hXlt
        have hc_ge : (1 : ℝ) / ((r + 1 : ℕ) : ℝ) ≤
            c ^ (I.filter (fun i => T i ⊆ S)).card := by
          have h1 : c ^ r ≤ c ^ (I.filter (fun i => T i ⊆ S)).card :=
            pow_le_pow_of_le_one hc_pos.le hc_le1 hXle
          have h2 : 1 - (r : ℝ) * (1 / ((r + 1 : ℕ) : ℝ)) ≤ c ^ r :=
            one_sub_mul_le_pow
              ((div_le_one hr1_pos).mpr (by exact_mod_cast (show 1 ≤ r + 1 by omega))) r
          have h3 : 1 - (r : ℝ) * (1 / ((r + 1 : ℕ) : ℝ)) = 1 / ((r + 1 : ℕ) : ℝ) := by
            rw [Nat.cast_add, Nat.cast_one]
            have hne : (r : ℝ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
            field_simp [hne]
            ring
          linarith
        rw [hScard, div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hc_ge
          (mul_nonneg (pow_nonneg hp_pos.le _) (pow_nonneg h1p_pos.le _))
      calc ((badAt m).card : ℝ) * (p ^ m * (1 - p) ^ (n - m)) / ((r + 1 : ℕ) : ℝ)
          = ∑ _S ∈ badAt m, (p ^ m * (1 - p) ^ (n - m) / ((r + 1 : ℕ) : ℝ)) := by
              simp [mul_div_assoc]
        _ ≤ ∑ S ∈ badAt m, p ^ S.card * (1 - p) ^ (n - S.card) *
              c ^ (I.filter (fun i => T i ⊆ S)).card := Finset.sum_le_sum hterm_bad
        _ ≤ ∑ S ∈ Z.powerset, p ^ S.card * (1 - p) ^ (n - S.card) *
              c ^ (I.filter (fun i => T i ⊆ S)).card :=
            Finset.sum_le_sum_of_subset_of_nonneg hbad_sub (fun S hS _ => hterm_nn S hS)
    -- Combine with binomial mode bound
    have hmode := binomial_mode_lower hm1 hmn
    have hbad_le_mgf :
        ((badAt m).card : ℝ) ≤
          (n.choose m : ℝ) * ((n + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * (1 - u) ^ I.card := by
      have h1 : ((badAt m).card : ℝ) ≤
          ((badAt m).card : ℝ) *
            (((n + 1 : ℕ) : ℝ) * ((n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m))) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hmode
      have h2 : ((badAt m).card : ℝ) * (p ^ m * (1 - p) ^ (n - m)) ≤
          ((r + 1 : ℕ) : ℝ) * (1 - u) ^ I.card := by
        have := (div_le_iff₀ hr1_pos).mp hmgf_lower
        linarith
      calc ((badAt m).card : ℝ)
          ≤ ((badAt m).card : ℝ) *
              (((n + 1 : ℕ) : ℝ) * ((n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m))) := h1
        _ = (n.choose m : ℝ) * ((n + 1 : ℕ) : ℝ) *
              (((badAt m).card : ℝ) * (p ^ m * (1 - p) ^ (n - m))) := by ring
        _ ≤ (n.choose m : ℝ) * ((n + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (1 - u) ^ I.card) :=
            mul_le_mul_of_nonneg_left h2
              (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        _ = (n.choose m : ℝ) * ((n + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * (1 - u) ^ I.card := by ring
    -- Bound (1 - u) ^ I.card using q = I.card / 80
    set q := I.card / 80
    have hI_ge160 : 160 ≤ I.card := by
      have h1 : (160 : ℝ) < η * (n : ℝ) := by linarith [(div_lt_iff₀ hη).mp hn_gt_N₁]
      have h2 : (160 : ℝ) < (I.card : ℝ) := h1.trans_le hIcard
      exact_mod_cast h2.le
    have hq_ge : (η / 160) * (n : ℝ) ≤ (q : ℝ) := by
      have hq_nat : I.card ≤ 160 * q := by
        have hdiv : 80 * q + I.card % 80 = I.card := Nat.div_add_mod I.card 80
        have hmod : I.card % 80 < 80 := Nat.mod_lt I.card (by decide)
        omega
      have hq_r : (I.card : ℝ) ≤ 160 * (q : ℝ) := by exact_mod_cast hq_nat
      have : η * (n : ℝ) ≤ 160 * (q : ℝ) := hIcard.trans hq_r
      linarith
    have hq_pos : 0 < q := by omega
    have hq_pos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
    have hqu_pos : 0 < (q : ℝ) * u := mul_pos hq_pos_r hu_pos
    have h1u_bound : (1 - u) ^ I.card * ((q : ℝ) * u) ^ 80 ≤ 1 := by
      have h80q : 80 * q ≤ I.card := Nat.mul_div_le I.card 80
      have hpow1 : (1 - u) ^ I.card ≤ (1 - u) ^ (80 * q) :=
        pow_le_pow_of_le_one (by linarith) (by linarith) h80q
      have hpow2 : (1 - u) ^ (80 * q) = ((1 - u) ^ q) ^ 80 := by
        rw [mul_comm, pow_mul]
      have hbase : (1 - u) ^ q * ((q : ℝ) * u) ≤ 1 := by
        have h1 : (q : ℝ) * u ≤ (1 + u) ^ q := by
          have := one_add_mul_le_pow hu_pos.le q
          linarith
        have h2 : (1 - u) ^ q * ((q : ℝ) * u) ≤ (1 - u) ^ q * (1 + u) ^ q :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith) q)
        have h3 : (1 - u) ^ q * (1 + u) ^ q = (1 - u ^ 2) ^ q := by
          rw [← mul_pow]; congr 1; ring
        have h4 : (1 - u ^ 2) ^ q ≤ 1 :=
          pow_le_one₀ (by nlinarith) (by nlinarith)
        linarith
      calc (1 - u) ^ I.card * ((q : ℝ) * u) ^ 80
          ≤ ((1 - u) ^ q) ^ 80 * ((q : ℝ) * u) ^ 80 := by
              rw [← hpow2]
              exact mul_le_mul_of_nonneg_right hpow1 (pow_nonneg hqu_pos.le 80)
        _ = ((1 - u) ^ q * ((q : ℝ) * u)) ^ 80 := (mul_pow _ _ 80).symm
        _ ≤ 1 ^ 80 := pow_le_pow_left₀
            (mul_nonneg (pow_nonneg (sub_nonneg.mpr hu_lt1.le) q) hqu_pos.le) hbase 80
        _ = 1 := one_pow 80
    have hqu80_gt :
        2 * (n : ℝ) * ((n + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) < ((q : ℝ) * u) ^ 80 :=
      qu80_gt_bound hη (by omega) (by omega) hq_pos hr_le_n h3m4 hr1_pow5
        hq_ge hn_gt_N₀
    -- Finish 2 * n * (badAt m).card < n.choose m
    have hfinal_r : (2 * n * (badAt m).card : ℝ) < (n.choose m : ℝ) := by
      have hch_pos : (0 : ℝ) < (n.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hmn.le
      have hqu80_pos : 0 < ((q : ℝ) * u) ^ 80 := pow_pos hqu_pos 80
      have h2n_nn : (0 : ℝ) ≤ 2 * (n : ℝ) := mul_nonneg (by norm_num) hn_pos_r.le
      have hmul1 : (2 * n * (badAt m).card : ℝ) * ((q : ℝ) * u) ^ 80 ≤
          (n.choose m : ℝ) * (2 * (n : ℝ) * ((n + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) *
            ((1 - u) ^ I.card * ((q : ℝ) * u) ^ 80) := by
        have h := mul_le_mul_of_nonneg_left hbad_le_mgf h2n_nn
        have h' := mul_le_mul_of_nonneg_right h hqu80_pos.le
        calc (2 * n * (badAt m).card : ℝ) * ((q : ℝ) * u) ^ 80
            = 2 * (n : ℝ) * ((badAt m).card : ℝ) * ((q : ℝ) * u) ^ 80 := by ring
          _ ≤ 2 * (n : ℝ) *
                ((n.choose m : ℝ) * ((n + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * (1 - u) ^ I.card) *
                ((q : ℝ) * u) ^ 80 := h'
          _ = (n.choose m : ℝ) * (2 * (n : ℝ) * ((n + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) *
                ((1 - u) ^ I.card * ((q : ℝ) * u) ^ 80) := by ring
      have hmul2 : (n.choose m : ℝ) * (2 * (n : ℝ) * ((n + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) *
            ((1 - u) ^ I.card * ((q : ℝ) * u) ^ 80) ≤
          (n.choose m : ℝ) * (2 * (n : ℝ) * ((n + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) :=
        mul_le_of_le_one_right
          (mul_nonneg hch_pos.le
            (mul_nonneg (mul_nonneg h2n_nn (Nat.cast_nonneg _)) hr1_pos.le)) h1u_bound
      have hmul3 : (n.choose m : ℝ) * (2 * (n : ℝ) * ((n + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) <
          (n.choose m : ℝ) * ((q : ℝ) * u) ^ 80 :=
        mul_lt_mul_of_pos_left hqu80_gt hch_pos
      exact lt_of_mul_lt_mul_right (hmul1.trans_lt (hmul2.trans_lt hmul3)) hqu80_pos.le
    exact_mod_cast hfinal_r
  -- Combine Part 1 and Part 2
  have hlarge : 2 * n * (∑ m ∈ Finset.Ico (M - 11) (M + 1), (badAt m).card) < A.card := by
    have hne : (Finset.Ico (M - 11) (M + 1)).Nonempty :=
      ⟨M, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
    calc 2 * n * ∑ m ∈ Finset.Ico (M - 11) (M + 1), (badAt m).card
        = ∑ m ∈ Finset.Ico (M - 11) (M + 1), (2 * n * (badAt m).card) := Finset.mul_sum _ _ _
      _ < ∑ m ∈ Finset.Ico (M - 11) (M + 1), n.choose m :=
          Finset.sum_lt_sum_of_nonempty hne hlarge_each
      _ ≤ ∑ m ∈ Finset.range (M + 1), n.choose m :=
          Finset.sum_le_sum_of_subset (by rw [hrange_split]; exact Finset.subset_union_right)
      _ = A.card := hA_card.symm
  have hbad_split : bad.card =
      (∑ m ∈ Finset.range (M - 11), (badAt m).card) +
        (∑ m ∈ Finset.Ico (M - 11) (M + 1), (badAt m).card) := by
    rw [hbad_card, hrange_split, Finset.sum_union hrange_disj]
  have htot : 2 * (n * bad.card) < 2 * A.card := by
    calc 2 * (n * bad.card)
        = 2 * n * (∑ m ∈ Finset.range (M - 11), (badAt m).card) +
          2 * n * (∑ m ∈ Finset.Ico (M - 11) (M + 1), (badAt m).card) := by
            rw [hbad_split]; ring
      _ < A.card + A.card := Nat.add_lt_add hsmall hlarge
      _ = 2 * A.card := by ring
  omega
