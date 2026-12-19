import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1

-- Reduction Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R3 of step Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2
-- Credit: @kokspudding

/-!
Reduction of the discrete bound to the weighted inequality on PRIME configurations
(S. Hiseman, "Erdős #504, second band", Cor. 4.2 and Prop. 4.3).

A configuration of `D(K)` on a finite set `P` is a direction map `d` with values in `[0, 2K)`,
`d y x = d x y ± K`, and every triangle has its three turns `(d₂ - d₁) mod 2K` all in `[2, K]`
or all in `[K, 2K-2]`. Line class: `δ mod K`, cyclic distance `cd i j = min ((i+K-j) % K) ((j+K-i) % K)`.
The weight of a center `v` is `2^r(v)`, where `r(v)` is the largest number of line classes pairwise at
cyclic distance `≥ 2` and at distance `≥ 2` from the class of every ray at `v`
(this equals `Σ_gaps max(0, ⌊g/2⌋ - 1)`). A module is a subset `T`, `2 ≤ |T| < |P|`, whose
direction to each outside point is constant; `P` is prime if it has no module.

* `H1` (weighted inequality, prime case): a prime configuration of `D(2n-1)` with at least two
  centers has total weight at most `2^(n-1) + 2^(n-3)`.
* `H2` (module contraction, true for every `K ≥ 3`): contracting a module to one of its points does not
  decrease the total weight. (Proof: every substitution of `P` is a substitution of the contraction;
  combine with the exact capacity theorem, Hiseman Thm. 4.1.)
* `main`: the labelling of the parent step gives a configuration on all `N` points (forward edge
  `a i j`, backward edge `a i j + K`), each center has weight `≥ 1`, and the induction on the number of
  centers removes modules with `H2` until `H1` applies.
-/

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3

def H1 : Prop :=
  ∀ {n N : ℕ}, 4 ≤ n → ∀ (d : Fin N → Fin N → ℕ) (P : Finset (Fin N)), 2 ≤ P.card →
    (∀ x ∈ P, ∀ y ∈ P, d x y < 2 * (2 * n - 1)) →
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x) →
    (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
      (2 ≤ (d y z + 2 * (2 * n - 1) - d x y) % (2 * (2 * n - 1)) ∧
        (d y z + 2 * (2 * n - 1) - d x y) % (2 * (2 * n - 1)) ≤ 2 * n - 1 ∧
       2 ≤ (d z x + 2 * (2 * n - 1) - d y z) % (2 * (2 * n - 1)) ∧
        (d z x + 2 * (2 * n - 1) - d y z) % (2 * (2 * n - 1)) ≤ 2 * n - 1 ∧
       2 ≤ (d x y + 2 * (2 * n - 1) - d z x) % (2 * (2 * n - 1)) ∧
        (d x y + 2 * (2 * n - 1) - d z x) % (2 * (2 * n - 1)) ≤ 2 * n - 1) ∨
      (2 * n - 1 ≤ (d y z + 2 * (2 * n - 1) - d x y) % (2 * (2 * n - 1)) ∧
        (d y z + 2 * (2 * n - 1) - d x y) % (2 * (2 * n - 1)) + 2 ≤ 2 * (2 * n - 1) ∧
       2 * n - 1 ≤ (d z x + 2 * (2 * n - 1) - d y z) % (2 * (2 * n - 1)) ∧
        (d z x + 2 * (2 * n - 1) - d y z) % (2 * (2 * n - 1)) + 2 ≤ 2 * (2 * n - 1) ∧
       2 * n - 1 ≤ (d x y + 2 * (2 * n - 1) - d z x) % (2 * (2 * n - 1)) ∧
        (d x y + 2 * (2 * n - 1) - d z x) % (2 * (2 * n - 1)) + 2 ≤ 2 * (2 * n - 1))) →
    (∀ T ⊆ P, 2 ≤ T.card → T.card < P.card →
      ∃ z ∈ P, z ∉ T ∧ ∃ t ∈ T, ∃ t' ∈ T, d t z ≠ d t' z) →
    ∑ v ∈ P, 2 ^ ((((Finset.range (2 * n - 1)).filter (fun i => ∀ w ∈ P, w ≠ v →
        2 ≤ min ((i + (2 * n - 1) - d v w % (2 * n - 1)) % (2 * n - 1))
              ((d v w % (2 * n - 1) + (2 * n - 1) - i) % (2 * n - 1)))).powerset.filter
        (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j →
          2 ≤ min ((i + (2 * n - 1) - j) % (2 * n - 1)) ((j + (2 * n - 1) - i) % (2 * n - 1)))).sup
        Finset.card) ≤ 2 ^ (n - 1) + 2 ^ (n - 3)

def H2 : Prop :=
  ∀ {K N : ℕ}, 3 ≤ K → ∀ (d : Fin N → Fin N → ℕ) (P T : Finset (Fin N)) (t₀ : Fin N),
    (∀ x ∈ P, ∀ y ∈ P, d x y < 2 * K) →
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x) →
    (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
      (2 ≤ (d y z + 2 * K - d x y) % (2 * K) ∧ (d y z + 2 * K - d x y) % (2 * K) ≤ K ∧
       2 ≤ (d z x + 2 * K - d y z) % (2 * K) ∧ (d z x + 2 * K - d y z) % (2 * K) ≤ K ∧
       2 ≤ (d x y + 2 * K - d z x) % (2 * K) ∧ (d x y + 2 * K - d z x) % (2 * K) ≤ K) ∨
      (K ≤ (d y z + 2 * K - d x y) % (2 * K) ∧ (d y z + 2 * K - d x y) % (2 * K) + 2 ≤ 2 * K ∧
       K ≤ (d z x + 2 * K - d y z) % (2 * K) ∧ (d z x + 2 * K - d y z) % (2 * K) + 2 ≤ 2 * K ∧
       K ≤ (d x y + 2 * K - d z x) % (2 * K) ∧ (d x y + 2 * K - d z x) % (2 * K) + 2 ≤ 2 * K)) →
    T ⊆ P → t₀ ∈ T → T.card < P.card →
    (∀ z ∈ P, z ∉ T → ∀ t ∈ T, d t z = d t₀ z) →
    ∑ v ∈ P, 2 ^ ((((Finset.range K).filter (fun i => ∀ w ∈ P, w ≠ v →
        2 ≤ min ((i + K - d v w % K) % K) ((d v w % K + K - i) % K))).powerset.filter
        (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K))).sup
        Finset.card) ≤
    ∑ v ∈ insert t₀ (P \ T), 2 ^ ((((Finset.range K).filter (fun i => ∀ w ∈ insert t₀ (P \ T), w ≠ v →
        2 ≤ min ((i + K - d v w % K) % K) ((d v w % K + K - i) % K))).powerset.filter
        (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K))).sup
        Finset.card)

lemma tw_mod {M x y : ℕ} (hx : x < M) (hy : y < M) :
    (y + M - x) % M = if x ≤ y then y - x else y + M - x := by
  split_ifs with h
  · rw [show y + M - x = (y - x) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

lemma pred_rot {K u v w : ℕ} (h : ((2 ≤ (v + 2 * K - u) % (2 * K) ∧ (v + 2 * K - u) % (2 * K) ≤ K ∧
       2 ≤ (w + 2 * K - v) % (2 * K) ∧ (w + 2 * K - v) % (2 * K) ≤ K ∧
       2 ≤ (u + 2 * K - w) % (2 * K) ∧ (u + 2 * K - w) % (2 * K) ≤ K) ∨
      (K ≤ (v + 2 * K - u) % (2 * K) ∧ (v + 2 * K - u) % (2 * K) + 2 ≤ 2 * K ∧
       K ≤ (w + 2 * K - v) % (2 * K) ∧ (w + 2 * K - v) % (2 * K) + 2 ≤ 2 * K ∧
       K ≤ (u + 2 * K - w) % (2 * K) ∧ (u + 2 * K - w) % (2 * K) + 2 ≤ 2 * K))) : ((2 ≤ (w + 2 * K - v) % (2 * K) ∧ (w + 2 * K - v) % (2 * K) ≤ K ∧
       2 ≤ (u + 2 * K - w) % (2 * K) ∧ (u + 2 * K - w) % (2 * K) ≤ K ∧
       2 ≤ (v + 2 * K - u) % (2 * K) ∧ (v + 2 * K - u) % (2 * K) ≤ K) ∨
      (K ≤ (w + 2 * K - v) % (2 * K) ∧ (w + 2 * K - v) % (2 * K) + 2 ≤ 2 * K ∧
       K ≤ (u + 2 * K - w) % (2 * K) ∧ (u + 2 * K - w) % (2 * K) + 2 ≤ 2 * K ∧
       K ≤ (v + 2 * K - u) % (2 * K) ∧ (v + 2 * K - u) % (2 * K) + 2 ≤ 2 * K)) := by
  omega

lemma sorted_pred {K A B C : ℕ} (hK : 3 ≤ K) (hA : A < K) (hB : B < K) (hC : C < K)
    (tb : (A ≤ B ∧ B ≤ C) ∨ (C ≤ B ∧ B ≤ A)) (nz : A + 2 ≤ C ∨ C + 2 ≤ A)
    (w1 : ¬(A = 0 ∧ B = K - 1)) (w2 : ¬(B = 0 ∧ A = K - 1))
    (w3 : ¬(B = 0 ∧ C = K - 1)) (w4 : ¬(C = 0 ∧ B = K - 1)) :
    ((2 ≤ (C + 2 * K - A) % (2 * K) ∧ (C + 2 * K - A) % (2 * K) ≤ K ∧
       2 ≤ ((B + K) + 2 * K - C) % (2 * K) ∧ ((B + K) + 2 * K - C) % (2 * K) ≤ K ∧
       2 ≤ (A + 2 * K - (B + K)) % (2 * K) ∧ (A + 2 * K - (B + K)) % (2 * K) ≤ K) ∨
      (K ≤ (C + 2 * K - A) % (2 * K) ∧ (C + 2 * K - A) % (2 * K) + 2 ≤ 2 * K ∧
       K ≤ ((B + K) + 2 * K - C) % (2 * K) ∧ ((B + K) + 2 * K - C) % (2 * K) + 2 ≤ 2 * K ∧
       K ≤ (A + 2 * K - (B + K)) % (2 * K) ∧ (A + 2 * K - (B + K)) % (2 * K) + 2 ≤ 2 * K)) ∧ ((2 ≤ ((C + K) + 2 * K - B) % (2 * K) ∧ ((C + K) + 2 * K - B) % (2 * K) ≤ K ∧
       2 ≤ ((A + K) + 2 * K - (C + K)) % (2 * K) ∧ ((A + K) + 2 * K - (C + K)) % (2 * K) ≤ K ∧
       2 ≤ (B + 2 * K - (A + K)) % (2 * K) ∧ (B + 2 * K - (A + K)) % (2 * K) ≤ K) ∨
      (K ≤ ((C + K) + 2 * K - B) % (2 * K) ∧ ((C + K) + 2 * K - B) % (2 * K) + 2 ≤ 2 * K ∧
       K ≤ ((A + K) + 2 * K - (C + K)) % (2 * K) ∧ ((A + K) + 2 * K - (C + K)) % (2 * K) + 2 ≤ 2 * K ∧
       K ≤ (B + 2 * K - (A + K)) % (2 * K) ∧ (B + 2 * K - (A + K)) % (2 * K) + 2 ≤ 2 * K)) := by
  have m : ∀ x y, x < 2 * K → y < 2 * K → (y + 2 * K - x) % (2 * K) =
      if x ≤ y then y - x else y + 2 * K - x := fun x y hx hy => tw_mod hx hy
  rw [m A C (by omega) (by omega), m C (B + K) (by omega) (by omega),
    m (B + K) A (by omega) (by omega), m B (C + K) (by omega) (by omega),
    m (C + K) (A + K) (by omega) (by omega), m (A + K) B (by omega) (by omega)]
  constructor <;> split_ifs <;> omega

lemma tri_of_lab {n N : ℕ} (hn : 3 ≤ n) (a : Fin N → Fin N → Fin (2 * n - 1))
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
    (d : Fin N → Fin N → ℕ) (hf : ∀ p q, p < q → d p q = a p q)
    (hb : ∀ p q, q < p → d p q = a q p + (2 * n - 1)) :
    ∀ x y z : Fin N, x ≠ y → y ≠ z → x ≠ z →
      ((2 ≤ (d y z + 2 * (2 * n - 1) - d x y) % (2 * (2 * n - 1)) ∧ (d y z + 2 * (2 * n - 1) - d x y) % (2 * (2 * n - 1)) ≤ (2 * n - 1) ∧
       2 ≤ (d z x + 2 * (2 * n - 1) - d y z) % (2 * (2 * n - 1)) ∧ (d z x + 2 * (2 * n - 1) - d y z) % (2 * (2 * n - 1)) ≤ (2 * n - 1) ∧
       2 ≤ (d x y + 2 * (2 * n - 1) - d z x) % (2 * (2 * n - 1)) ∧ (d x y + 2 * (2 * n - 1) - d z x) % (2 * (2 * n - 1)) ≤ (2 * n - 1)) ∨
      ((2 * n - 1) ≤ (d y z + 2 * (2 * n - 1) - d x y) % (2 * (2 * n - 1)) ∧ (d y z + 2 * (2 * n - 1) - d x y) % (2 * (2 * n - 1)) + 2 ≤ 2 * (2 * n - 1) ∧
       (2 * n - 1) ≤ (d z x + 2 * (2 * n - 1) - d y z) % (2 * (2 * n - 1)) ∧ (d z x + 2 * (2 * n - 1) - d y z) % (2 * (2 * n - 1)) + 2 ≤ 2 * (2 * n - 1) ∧
       (2 * n - 1) ≤ (d x y + 2 * (2 * n - 1) - d z x) % (2 * (2 * n - 1)) ∧ (d x y + 2 * (2 * n - 1) - d z x) % (2 * (2 * n - 1)) + 2 ≤ 2 * (2 * n - 1))) := by
  have S : ∀ i j k : Fin N, i < j → j < k →
      ((2 ≤ (d j k + 2 * (2 * n - 1) - d i j) % (2 * (2 * n - 1)) ∧ (d j k + 2 * (2 * n - 1) - d i j) % (2 * (2 * n - 1)) ≤ (2 * n - 1) ∧
       2 ≤ (d k i + 2 * (2 * n - 1) - d j k) % (2 * (2 * n - 1)) ∧ (d k i + 2 * (2 * n - 1) - d j k) % (2 * (2 * n - 1)) ≤ (2 * n - 1) ∧
       2 ≤ (d i j + 2 * (2 * n - 1) - d k i) % (2 * (2 * n - 1)) ∧ (d i j + 2 * (2 * n - 1) - d k i) % (2 * (2 * n - 1)) ≤ (2 * n - 1)) ∨
      ((2 * n - 1) ≤ (d j k + 2 * (2 * n - 1) - d i j) % (2 * (2 * n - 1)) ∧ (d j k + 2 * (2 * n - 1) - d i j) % (2 * (2 * n - 1)) + 2 ≤ 2 * (2 * n - 1) ∧
       (2 * n - 1) ≤ (d k i + 2 * (2 * n - 1) - d j k) % (2 * (2 * n - 1)) ∧ (d k i + 2 * (2 * n - 1) - d j k) % (2 * (2 * n - 1)) + 2 ≤ 2 * (2 * n - 1) ∧
       (2 * n - 1) ≤ (d i j + 2 * (2 * n - 1) - d k i) % (2 * (2 * n - 1)) ∧ (d i j + 2 * (2 * n - 1) - d k i) % (2 * (2 * n - 1)) + 2 ≤ 2 * (2 * n - 1))) ∧
      ((2 ≤ (d k j + 2 * (2 * n - 1) - d i k) % (2 * (2 * n - 1)) ∧ (d k j + 2 * (2 * n - 1) - d i k) % (2 * (2 * n - 1)) ≤ (2 * n - 1) ∧
       2 ≤ (d j i + 2 * (2 * n - 1) - d k j) % (2 * (2 * n - 1)) ∧ (d j i + 2 * (2 * n - 1) - d k j) % (2 * (2 * n - 1)) ≤ (2 * n - 1) ∧
       2 ≤ (d i k + 2 * (2 * n - 1) - d j i) % (2 * (2 * n - 1)) ∧ (d i k + 2 * (2 * n - 1) - d j i) % (2 * (2 * n - 1)) ≤ (2 * n - 1)) ∨
      ((2 * n - 1) ≤ (d k j + 2 * (2 * n - 1) - d i k) % (2 * (2 * n - 1)) ∧ (d k j + 2 * (2 * n - 1) - d i k) % (2 * (2 * n - 1)) + 2 ≤ 2 * (2 * n - 1) ∧
       (2 * n - 1) ≤ (d j i + 2 * (2 * n - 1) - d k j) % (2 * (2 * n - 1)) ∧ (d j i + 2 * (2 * n - 1) - d k j) % (2 * (2 * n - 1)) + 2 ≤ 2 * (2 * n - 1) ∧
       (2 * n - 1) ≤ (d i k + 2 * (2 * n - 1) - d j i) % (2 * (2 * n - 1)) ∧ (d i k + 2 * (2 * n - 1) - d j i) % (2 * (2 * n - 1)) + 2 ≤ 2 * (2 * n - 1))) := by
    intro i j k hij hjk
    have hik := hij.trans hjk
    rw [hf i j hij, hf j k hjk, hf i k hik, hb k i hik, hb k j hjk, hb j i hij]
    have tb := hTB i j k hij hjk
    simp only [Fin.le_def] at tb
    exact sorted_pred (K := 2 * n - 1) (by omega) (a i j).2 (a i k).2 (a j k).2 tb
      (hNZ i j k hij hjk)
      (fun h => hWAR i j k hij hik ⟨h.1, by omega⟩) (fun h => hWAR i k j hik hij ⟨h.1, by omega⟩)
      (fun h => hWAL i j k hik hjk ⟨h.1, by omega⟩) (fun h => hWAL j i k hjk hik ⟨h.1, by omega⟩)
  intro x y z hxy hyz hxz
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hyz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hxz with h3 | h3
  · exact (S _ _ _ h1 h2).1
  · exact absurd (h1.trans h2) (not_lt.mpr h3.le)
  · exact (S _ _ _ h3 h2).2
  · exact pred_rot (S _ _ _ h3 h1).1
  · exact pred_rot (pred_rot (S _ _ _ h1 h3).2)
  · exact pred_rot (pred_rot (S _ _ _ h2 h3).1)
  · exact absurd (h2.trans h1) (not_lt.mpr h3.le)
  · exact pred_rot (S _ _ _ h2 h1).2

theorem main : H1 → H2 → OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1.H2 := by
  intro h1 h2 n N hn a hTB hNZ hWAR hWAL
  set d : Fin N → Fin N → ℕ := fun p q => if p < q then (a p q : ℕ) else (a q p : ℕ) + (2 * n - 1)
    with hd
  have hf : ∀ p q, p < q → d p q = a p q := fun p q h => by simp [hd, h]
  have hb : ∀ p q, q < p → d p q = a q p + (2 * n - 1) := fun p q h => by
    simp [hd, not_lt.mpr h.le]
  have hlt : ∀ x y, d x y < 2 * (2 * n - 1) := fun x y => by
    simp only [hd]; split_ifs <;> have := (a x y).2 <;> have := (a y x).2 <;> omega
  have hsw : ∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x := by
    intro x y h
    rcases lt_or_gt_of_ne h with h' | h'
    · rw [hf x y h', hb y x h']; right; rfl
    · rw [hb x y h', hf y x h']; left; rfl
  have htri := tri_of_lab (by omega) a hTB hNZ hWAR hWAL d hf hb
  have claim : ∀ m (P : Finset (Fin N)), P.card ≤ m → 2 ≤ P.card →
      ∑ v ∈ P, 2 ^ ((((Finset.range (2 * n - 1)).filter (fun i => ∀ w ∈ P, w ≠ v →
        2 ≤ min ((i + (2 * n - 1) - d v w % (2 * n - 1)) % (2 * n - 1))
              ((d v w % (2 * n - 1) + (2 * n - 1) - i) % (2 * n - 1)))).powerset.filter
        (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j →
          2 ≤ min ((i + (2 * n - 1) - j) % (2 * n - 1)) ((j + (2 * n - 1) - i) % (2 * n - 1)))).sup
        Finset.card) ≤ 2 ^ (n - 1) + 2 ^ (n - 3) := by
    intro m
    induction m with
    | zero => intro P h1 h2; omega
    | succ m ih =>
      intro P hm hP
      by_cases hpr : ∀ T ⊆ P, 2 ≤ T.card → T.card < P.card →
          ∃ z ∈ P, z ∉ T ∧ ∃ t ∈ T, ∃ t' ∈ T, d t z ≠ d t' z
      · exact h1 hn d P hP (fun x _ y _ => hlt x y) (fun x _ y _ h => hsw x y h)
          (fun x _ y _ z _ h1 h2 h3 => htri x y z h1 h2 h3) hpr
      push Not at hpr
      obtain ⟨T, hTP, hT2, hTlt, hmod⟩ := hpr
      obtain ⟨t₀, ht₀⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
      have step := h2 (K := 2 * n - 1) (by omega) d P T t₀ (fun x _ y _ => hlt x y)
        (fun x _ y _ h => hsw x y h) (fun x _ y _ z _ h1 h2 h3 => htri x y z h1 h2 h3)
        hTP ht₀ hTlt (fun z hz hzT t ht => hmod z hz hzT t ht t₀ ht₀)
      have hsd : (P \ T).card = P.card - T.card := Finset.card_sdiff_of_subset hTP
      have hnot : t₀ ∉ P \ T := fun h => (Finset.mem_sdiff.mp h).2 ht₀
      have hc : (insert t₀ (P \ T)).card = P.card - T.card + 1 := by
        rw [Finset.card_insert_of_notMem hnot, hsd]
      exact step.trans (ih _ (by omega) (by omega))
  have hN : N ≤ ∑ v ∈ Finset.univ, 2 ^ ((((Finset.range (2 * n - 1)).filter (fun i => ∀ w ∈ Finset.univ, w ≠ v →
        2 ≤ min ((i + (2 * n - 1) - d v w % (2 * n - 1)) % (2 * n - 1))
              ((d v w % (2 * n - 1) + (2 * n - 1) - i) % (2 * n - 1)))).powerset.filter
        (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j →
          2 ≤ min ((i + (2 * n - 1) - j) % (2 * n - 1)) ((j + (2 * n - 1) - i) % (2 * n - 1)))).sup
        Finset.card) := by
    calc N = ∑ _v ∈ (Finset.univ : Finset (Fin N)), 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun v _ => Nat.one_le_two_pow)
  by_cases h2N : 2 ≤ N
  · exact hN.trans (claim N Finset.univ (by simp) (by simpa using h2N))
  · have : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
    calc N ≤ 2 ^ (n - 1) := by omega
      _ ≤ _ := Nat.le_add_right _ _

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3
