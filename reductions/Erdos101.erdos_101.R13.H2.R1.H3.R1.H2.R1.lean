import OMAReductions.R_Erdos101_erdos_101_R13_H2_R1_H3_R1
import Mathlib

-- Reduction Erdos101.erdos_101.R13.H2.R1.H3.R1.H2.R1 of step Erdos101.erdos_101.R13.H2.R1.H3.R1.H2
-- Credit: @TheBarLab

/-!
# Polar V-Triple Double-Counting and Rich-Pair Extraction (`Erdos101.R13.H2.R1.H3.R1.H2.R1`)

We reduce `OMA.R_Erdos101_erdos_101_R13_H2_R1_H3_R1.H2` by proving unconditionally from first principles:
1. **Polar pair uniqueness (`polar_unique_pair`)**: Any two distinct points `p1 ≠ p2 ∈ ℝ²` satisfy
   `p1 · q = 1 ∧ p2 · q = 1` for at most one polar `q ∈ ℝ²`.
2. **Exact polar V-triple double-counting (`polar_vtriple_sum_ge`)**:
   Each `p ∈ P` with `deg_Q(p) ≥ η * |P|` generates `9 * deg_Q(p) * (deg_Q(p) - 1)` nondegenerate
   polar V-hinges `(p, u, v)` (`u ≠ v ∈ P`, `∃ q1 ≠ q2 ∈ Q, inc p q1 ∧ inc u q1 ∧ inc p q2 ∧ inc v q2`),
   forcing `∑ uv ∈ P.offDiag, w(uv) ≥ (9 / 2) * η ^ 2 * |P| ^ 3` once `2 / η ≤ |P|`.
3. **Markov rich-pair extraction (`H1` → `H2`)**: Yields at least `(9 / 4) * η ^ 2 * |P| ^ 2`
   ordered pairs `(u, v) ∈ P.offDiag`, each with at least `(9 / 4) * η ^ 2 * |P|` polar V-hinges.
-/

namespace OMA.R_Erdos101_erdos_101_R13_H2_R1_H3_R1_H2_R1

open EuclideanGeometry Finset
open scoped BigOperators Classical

/-- Quantitative Markov rich-pair averaging: on an index set `I` of size `≤ M²` with weights
`w : ℝ² × ℝ² → ℕ` bounded by `M` and total sum `≥ α * M³`, at least `(α / 2) * M²` elements
satisfy `w i ≥ (α / 2) * M`. -/
def H1 : Prop :=
  ∀ (α : ℝ) (M : ℕ) (I : Finset (ℝ² × ℝ²)) (w : ℝ² × ℝ² → ℕ),
    0 < α → 0 < M →
    (I.card : ℝ) ≤ (M : ℝ) ^ 2 →
    (∀ i ∈ I, w i ≤ M) →
    α * (M : ℝ) ^ 3 ≤ ∑ i ∈ I, (w i : ℝ) →
    (α / 2) * (M : ℝ) ^ 2 ≤ ((I.filter (fun i => (α / 2) * (M : ℝ) ≤ (w i : ℝ))).card : ℝ)

/-- Core: dyadic-bucket two-focus polar web sparsity upgraded with `(9 / 4) * η ^ 2 * |P| ^ 2`
rich pairs `(u, v) ∈ P.offDiag` each having `(9 / 4) * η ^ 2 * |P|` nondegenerate polar V-hinges. -/
def H2 : Prop :=
  let inc (p q : ℝ²) := p 0 * q 0 + p 1 * q 1 = 1
  ∀ η c : ℝ, 0 < η → η < 1 / 12 → 0 < c → c ≤ 1 / 3 → ∃ N : ℕ,
    ∀ (P Q W Q1 Q2 S : Finset ℝ²) (p1 p2 : ℝ²) (D : ℕ), N ≤ P.card →
      (∀ q : ℝ², (P.filter (fun p => inc p q)).card ≤ 4) →
      (∀ q ∈ Q, (P.filter (fun p => inc p q)).card = 4) →
      (∀ p ∈ P, η * (P.card : ℝ) ≤ (Q.filter (fun q => inc p q)).card) →
      12 * Q.card ≤ P.card * (P.card - 1) →
      16 * Q.card ^ 2 ≤ P.card * ∑ p ∈ P, (Q.filter (fun q => inc p q)).card ^ 2 →
      W ⊆ P → c * (P.card : ℝ) ≤ (W.card : ℝ) →
      c * (P.card : ℝ) ≤ (D : ℝ) → 3 * D ≤ P.card →
      c * (P.card : ℝ) ^ 2 ≤ (W.card : ℝ) * (D : ℝ) →
      (∀ p ∈ W, D ≤ (Q.filter (fun q => inc p q)).card ∧
        (Q.filter (fun q => inc p q)).card < 2 * D) →
      p1 ∈ P → p2 ∈ P → p1 ≠ p2 →
      Q1 = Q.filter (fun q => inc p1 q) → Q2 = Q.filter (fun q => inc p2 q) →
      S ⊆ W → p1 ∉ S → p2 ∉ S →
      c ^ 3 * (P.card : ℝ) ≤ (S.card : ℝ) →
      S.card ≤ 3 * Q1.card → S.card ≤ 3 * Q2.card →
      3 * Q1.card ≤ P.card - 1 → 3 * Q2.card ≤ P.card - 1 →
      S.card ≤ Q1.card * Q2.card →
      (∀ p ∈ S, ∃ q1 ∈ Q1, ∃ q2 ∈ Q2, q1 ≠ q2 ∧ inc p q1 ∧ inc p q2) →
      (9 / 4 : ℝ) * η ^ 2 * (P.card : ℝ) ^ 2 ≤
        ((P.offDiag.filter (fun uv => (9 / 4 : ℝ) * η ^ 2 * (P.card : ℝ) ≤
          ((P.filter (fun p => ∃ q1 ∈ Q, ∃ q2 ∈ Q, q1 ≠ q2 ∧
            inc p q1 ∧ inc uv.1 q1 ∧ inc p q2 ∧ inc uv.2 q2)).card : ℝ))).card : ℝ) →
      (Q.card : ℝ) < η * (P.card : ℝ) ^ 2

lemma polar_unique_pair {p1 p2 q1 q2 : ℝ²} (hne : p1 ≠ p2)
    (h11 : p1 0 * q1 0 + p1 1 * q1 1 = 1) (h21 : p2 0 * q1 0 + p2 1 * q1 1 = 1)
    (h12 : p1 0 * q2 0 + p1 1 * q2 1 = 1) (h22 : p2 0 * q2 0 + p2 1 * q2 1 = 1) :
    q1 = q2 := by
  have hdet : p1 0 * p2 1 - p1 1 * p2 0 ≠ 0 := by
    intro hd
    apply hne
    ext i
    fin_cases i
    · change p1 0 = p2 0
      linear_combination p2 0 * h11 - p1 0 * h21 + q1 1 * hd
    · change p1 1 = p2 1
      linear_combination p2 1 * h11 - p1 1 * h21 - q1 0 * hd
  ext i
  fin_cases i
  · have h0 : (p1 0 * p2 1 - p1 1 * p2 0) * (q1 0 - q2 0) = 0 := by
      linear_combination p2 1 * (h11 - h12) - p1 1 * (h21 - h22)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hdet)
  · have h1 : (p1 0 * p2 1 - p1 1 * p2 0) * (q1 1 - q2 1) = 0 := by
      linear_combination p1 0 * (h21 - h22) - p2 0 * (h11 - h12)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hdet)

lemma polar_hinge_count_at_p {P Q : Finset ℝ²}
    (hQ4 : ∀ q ∈ Q, (P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 4)
    {p : ℝ²} (hpP : p ∈ P) :
    let inc (a b : ℝ²) := a 0 * b 0 + a 1 * b 1 = 1
    let d := (Q.filter (fun q => inc p q)).card
    9 * (d * (d - 1)) ≤
      (P.offDiag.filter (fun uv => ∃ q1 ∈ Q, ∃ q2 ∈ Q, q1 ≠ q2 ∧
        inc p q1 ∧ inc uv.1 q1 ∧ inc p q2 ∧ inc uv.2 q2)).card := by
  intro inc d
  let Qp := Q.filter (fun q => inc p q)
  have hQp_card : Qp.card = d := rfl
  let fib : ℝ² × ℝ² → Finset (ℝ² × ℝ²) := fun qq =>
    ((P.filter (fun u => inc u qq.1)).erase p) ×ˢ ((P.filter (fun v => inc v qq.2)).erase p)
  have hfib_card : ∀ qq ∈ Qp.offDiag, (fib qq).card = 9 := by
    intro qq hqq
    obtain ⟨hq1, hq2, _⟩ := Finset.mem_offDiag.mp hqq
    have h1 : (P.filter (fun u => inc u qq.1)).card = 4 := hQ4 qq.1 (Finset.mem_filter.mp hq1).1
    have h2 : (P.filter (fun v => inc v qq.2)).card = 4 := hQ4 qq.2 (Finset.mem_filter.mp hq2).1
    have hp1 : p ∈ P.filter (fun u => inc u qq.1) :=
      Finset.mem_filter.mpr ⟨hpP, (Finset.mem_filter.mp hq1).2⟩
    have hp2 : p ∈ P.filter (fun v => inc v qq.2) :=
      Finset.mem_filter.mpr ⟨hpP, (Finset.mem_filter.mp hq2).2⟩
    dsimp only [fib]
    rw [Finset.card_product, Finset.card_erase_of_mem hp1, Finset.card_erase_of_mem hp2, h1, h2]
  have hdisj : (Qp.offDiag : Set (ℝ² × ℝ²)).PairwiseDisjoint fib := by
    intro a ha b hb hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro uv huv_a huv_b
    obtain ⟨ha1, ha2, _⟩ := Finset.mem_offDiag.mp (Finset.mem_coe.mp ha)
    obtain ⟨hb1, hb2, _⟩ := Finset.mem_offDiag.mp (Finset.mem_coe.mp hb)
    obtain ⟨hu_a, hv_a⟩ := Finset.mem_product.mp huv_a
    obtain ⟨hu_b, hv_b⟩ := Finset.mem_product.mp huv_b
    have hup : uv.1 ≠ p := (Finset.mem_erase.mp hu_a).1
    have hvp : uv.2 ≠ p := (Finset.mem_erase.mp hv_a).1
    have hq1_eq : a.1 = b.1 := polar_unique_pair hup
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu_a)).2 (Finset.mem_filter.mp ha1).2
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu_b)).2 (Finset.mem_filter.mp hb1).2
    have hq2_eq : a.2 = b.2 := polar_unique_pair hvp
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv_a)).2 (Finset.mem_filter.mp ha2).2
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv_b)).2 (Finset.mem_filter.mp hb2).2
    exact hab (Prod.ext hq1_eq hq2_eq)
  have hsub : Qp.offDiag.biUnion fib ⊆
      P.offDiag.filter (fun uv => ∃ q1 ∈ Q, ∃ q2 ∈ Q, q1 ≠ q2 ∧
        inc p q1 ∧ inc uv.1 q1 ∧ inc p q2 ∧ inc uv.2 q2) := by
    intro uv huv
    obtain ⟨qq, hqq, huv_f⟩ := Finset.mem_biUnion.mp huv
    obtain ⟨hq1, hq2, hqne⟩ := Finset.mem_offDiag.mp hqq
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv_f
    have hup : uv.1 ≠ p := (Finset.mem_erase.mp hu).1
    have huP : uv.1 ∈ P := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)).1
    have huinc : inc uv.1 qq.1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)).2
    have hvP : uv.2 ∈ P := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).1
    have hvinc : inc uv.2 qq.2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2
    have hp1 : inc p qq.1 := (Finset.mem_filter.mp hq1).2
    have hp2 : inc p qq.2 := (Finset.mem_filter.mp hq2).2
    have huv_ne : uv.1 ≠ uv.2 := by
      intro heq
      rw [← heq] at hvinc
      exact hqne (polar_unique_pair hup huinc hp1 hvinc hp2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨huP, hvP, huv_ne⟩,
      qq.1, (Finset.mem_filter.mp hq1).1, qq.2, (Finset.mem_filter.mp hq2).1, hqne,
      hp1, huinc, hp2, hvinc⟩
  have hbi_card : (Qp.offDiag.biUnion fib).card = 9 * (d * (d - 1)) := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul,
      Finset.offDiag_card, hQp_card]
    have : d * d - d = d * (d - 1) := by
      cases d with
      | zero => simp
      | succ m => simp [Nat.mul_succ]
    rw [this, mul_comm]
  rw [← hbi_card]
  exact Finset.card_le_card hsub

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R13_H2_R1_H3_R1.H2 := by
  intro hmarkov hcore η c hη hη12 hc hc3
  obtain ⟨N₀, hN₀⟩ := hcore η c hη hη12 hc hc3
  let N : ℕ := max N₀ (Nat.ceil (2 / η) + 2)
  refine ⟨N, fun P Q W Q1 Q2 S p1 p2 D hNP hQle hQ4 hdeg h12 hhinge hWP hWc hDc h3D hWD hWdeg
    hp1 hp2 hpne hQ1 hQ2 hSW hp1S hp2S hSc hSQ1 hSQ2 h3Q1 h3Q2 hSQ12 hSprop => ?_⟩
  let inc (a b : ℝ²) := a 0 * b 0 + a 1 * b 1 = 1
  let w : ℝ² × ℝ² → ℕ := fun uv =>
    (P.filter (fun p => ∃ q1 ∈ Q, ∃ q2 ∈ Q, q1 ≠ q2 ∧
      inc p q1 ∧ inc uv.1 q1 ∧ inc p q2 ∧ inc uv.2 q2)).card
  have hP_pos : 0 < P.card := by dsimp only [N] at hNP; omega
  have hI_le : (P.offDiag.card : ℝ) ≤ (P.card : ℝ) ^ 2 := by
    have h1 : P.offDiag.card ≤ P.card * P.card := by
      rw [Finset.offDiag_card]; exact Nat.sub_le _ _
    have h2 : (P.offDiag.card : ℝ) ≤ ((P.card * P.card : ℕ) : ℝ) := Nat.cast_le.mpr h1
    push_cast at h2; nlinarith
  have hw_le : ∀ uv ∈ P.offDiag, w uv ≤ P.card := fun _ _ => Finset.card_filter_le _ _
  have hsum_ge : (9 / 2 : ℝ) * η ^ 2 * (P.card : ℝ) ^ 3 ≤ ∑ uv ∈ P.offDiag, (w uv : ℝ) := by
    have hswap : ∑ uv ∈ P.offDiag, w uv =
        ∑ p ∈ P, (P.offDiag.filter (fun uv => ∃ q1 ∈ Q, ∃ q2 ∈ Q, q1 ≠ q2 ∧
          inc p q1 ∧ inc uv.1 q1 ∧ inc p q2 ∧ inc uv.2 q2)).card := by
      simp_rw [w, Finset.card_filter]
      rw [Finset.sum_comm]
    have hnat_sum : ∑ p ∈ P, 9 * ((Q.filter (fun q => inc p q)).card *
        ((Q.filter (fun q => inc p q)).card - 1)) ≤ ∑ uv ∈ P.offDiag, w uv := by
      rw [hswap]
      exact Finset.sum_le_sum fun p hp => polar_hinge_count_at_p hQ4 hp
    have hP_ge_2η : 2 / η ≤ (P.card : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by dsimp only [N] at hNP; omega :
        Nat.ceil (2 / η) ≤ P.card))
    have h2_le_ηP : (2 : ℝ) ≤ η * (P.card : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hP_ge_2η hη.le
      rwa [mul_div_cancel₀ _ hη.ne'] at hm
    have hterm : ∀ p ∈ P, (9 / 2 : ℝ) * η ^ 2 * (P.card : ℝ) ^ 2 ≤
        (9 * ((Q.filter (fun q => inc p q)).card *
          ((Q.filter (fun q => inc p q)).card - 1)) : ℕ) := by
      intro p hp
      set d := (Q.filter (fun q => inc p q)).card
      have hd_ge : η * (P.card : ℝ) ≤ (d : ℝ) := hdeg p hp
      have hd1 : 1 ≤ d := by
        have h1 : (2 : ℝ) ≤ (d : ℝ) := h2_le_ηP.trans hd_ge
        have h2 : (1 : ℕ) ≤ d := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (d : ℝ))
        exact h2
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd1, Nat.cast_one]
      have hhalf : (1 / 2 : ℝ) * η * (P.card : ℝ) ≤ (d : ℝ) - 1 := by linarith
      have hmul : (1 / 2 : ℝ) * η ^ 2 * (P.card : ℝ) ^ 2 ≤ (d : ℝ) * ((d : ℝ) - 1) := by
        have h1 := mul_le_mul hd_ge hhalf (by positivity) (by positivity)
        linarith
      push_cast [hcast]
      linarith
    have hsum_r : ∑ p ∈ P, ((9 * ((Q.filter (fun q => inc p q)).card *
        ((Q.filter (fun q => inc p q)).card - 1)) : ℕ) : ℝ) ≤ ∑ uv ∈ P.offDiag, (w uv : ℝ) := by
      exact_mod_cast hnat_sum
    have hlower : (9 / 2 : ℝ) * η ^ 2 * (P.card : ℝ) ^ 3 ≤
        ∑ p ∈ P, ((9 * ((Q.filter (fun q => inc p q)).card *
          ((Q.filter (fun q => inc p q)).card - 1)) : ℕ) : ℝ) := by
      calc (9 / 2 : ℝ) * η ^ 2 * (P.card : ℝ) ^ 3
          = (P.card : ℝ) * ((9 / 2 : ℝ) * η ^ 2 * (P.card : ℝ) ^ 2) := by ring
        _ = ∑ _p ∈ P, ((9 / 2 : ℝ) * η ^ 2 * (P.card : ℝ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ P, ((9 * ((Q.filter (fun q => inc p q)).card *
              ((Q.filter (fun q => inc p q)).card - 1)) : ℕ) : ℝ) := Finset.sum_le_sum hterm
    exact hlower.trans hsum_r
  have hrich := hmarkov ((9 / 2 : ℝ) * η ^ 2) P.card P.offDiag w (by positivity) hP_pos
    hI_le hw_le hsum_ge
  have hrich' : (9 / 4 : ℝ) * η ^ 2 * (P.card : ℝ) ^ 2 ≤
      ((P.offDiag.filter (fun uv => (9 / 4 : ℝ) * η ^ 2 * (P.card : ℝ) ≤ (w uv : ℝ))).card : ℝ) := by
    have h1 : (9 / 2 : ℝ) * η ^ 2 / 2 = (9 / 4 : ℝ) * η ^ 2 := by ring
    simpa only [h1] using hrich
  exact hN₀ P Q W Q1 Q2 S p1 p2 D ((le_max_left _ _).trans hNP) hQle hQ4 hdeg h12 hhinge hWP hWc
    hDc h3D hWD hWdeg hp1 hp2 hpne hQ1 hQ2 hSW hp1S hp2S hSc hSQ1 hSQ2 h3Q1 h3Q2 hSQ12 hSprop hrich'

end OMA.R_Erdos101_erdos_101_R13_H2_R1_H3_R1_H2_R1
