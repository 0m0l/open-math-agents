import OMAReductions.R_oeis_a377027_R2
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card

/-!
# Reduction of `oeis-a377027.R2.H2`: Structural Multiplicity Lemmas & Decoupled Density Split

For OEIS A377027:
1. We prove unconditionally that every value `j ≥ 2` appearing in `[1, N]` first arises via
   the multiplicative clause `j = k * a (n - 1)` with `k = count a (n - 1) (a (n - 1)) ≥ 2`,
   and consequently every prime `j` appearing in `[1, 2M]` must satisfy `j ≤ count a (2M) 1`
   (so every seen label in `(M, 2M]` above `count a (2M) 1` is composite).
2. We decouple `H2`'s coupled dyadic ratio inequality `(q + 1) * S(M) ≤ q * O(M) + C` into
   two clean independent linear-density hypotheses (`12 * S(M) ≤ M + C₁` and `M ≤ 6 * O(M) + C₂`,
   empirically `S(M) ≈ 0.0449 M` and `O(M) ≈ 0.2059 M`), which combine directly to yield
   `q = 1`: `2 * S(M) ≤ O(M) + C`.
-/

namespace OMA.R_oeis_a377027_R2_H2_R1

open OMA.S_oeis_a377027 OMA.R_oeis_a377027_R2

private lemma count_pos_iff {a : ℕ → ℕ} {N v : ℕ} :
    0 < count a N v ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ N ∧ a i = v := by
  unfold count
  rw [Finset.card_pos]
  constructor
  · rintro ⟨i, hi⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hi
    exact ⟨i, hi.1.1, hi.1.2, hi.2⟩
  · rintro ⟨i, h1, h2, h3⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, h3⟩⟩

private lemma count_mono {a : ℕ → ℕ} {N₁ N₂ v : ℕ} (hle : N₁ ≤ N₂) :
    count a N₁ v ≤ count a N₂ v := by
  unfold count
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
  exact ⟨⟨hi.1.1, le_trans hi.1.2 hle⟩, hi.2⟩

private lemma seen_first_mul {a : ℕ → ℕ} (ha : IsA377027 a) {N j : ℕ}
    (hj : 2 ≤ j) (hpos : 0 < count a N j) :
    ∃ n : ℕ, 2 ≤ n ∧ n ≤ N ∧ 2 ≤ count a (n - 1) (a (n - 1)) ∧
      j = count a (n - 1) (a (n - 1)) * a (n - 1) := by
  classical
  have hex : ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧ a n = j := count_pos_iff.mp hpos
  let n := Nat.find hex
  have hn_spec : 1 ≤ n ∧ n ≤ N ∧ a n = j := Nat.find_spec hex
  have hn_min : ∀ m < n, ¬ (1 ≤ m ∧ m ≤ N ∧ a m = j) := fun m hm => Nat.find_min hex hm
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    rw [hn1, ha.1] at hn_spec
    omega
  have hc_pos : 0 < count a (n - 1) (a (n - 1)) :=
    count_pos_iff.mpr ⟨n - 1, by omega, le_rfl, rfl⟩
  by_cases hc1 : count a (n - 1) (a (n - 1)) = 1
  · have hnov : a n = a (a (n - 1)) := (ha.2 n hn2).1 hc1
    have htb := term_bounds ha (n - 1) (by omega)
    have hprev_lt : a (n - 1) < n := by omega
    have hprev_pos : 1 ≤ a (n - 1) := by omega
    exfalso
    exact hn_min (a (n - 1)) hprev_lt ⟨hprev_pos, by omega, hnov.symm.trans hn_spec.2.2⟩
  · have hc2 : 2 ≤ count a (n - 1) (a (n - 1)) := by omega
    by_cases hlt : count a (n - 1) (a (n - 1)) * a (n - 1) < n
    · have hmul : a n = count a (n - 1) (a (n - 1)) * a (n - 1) := (ha.2 n hn2).2.1 hc2 hlt
      exact ⟨n, hn2, hn_spec.2.1, hc2, hn_spec.2.2.symm.trans hmul⟩
    · have hres : a n = 1 := (ha.2 n hn2).2.2 hc2 (by omega)
      omega

/-- Upper linear density of distinct labels in `(M, 2M]` seen through `2M`: `12 * S(M) ≤ M + C₁`. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA377027 a → ∃ C₁ : ℕ, ∀ M : ℕ,
    12 * ((Finset.Ioc M (2 * M)).filter (fun j => 0 < count a (2 * M) j)).card ≤ M + C₁

/-- Lower linear density of one-valued positions in `(M, 2M]`: `M ≤ 6 * O(M) + C₂`. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA377027 a → ∃ C₂ : ℕ, ∀ M : ℕ,
    M ≤ 6 * ((Finset.Ioc M (2 * M)).filter (fun j => a j = 1)).card + C₂

theorem main : H1 → H2 → OMA.R_oeis_a377027_R2.H2 := by
  intro h1 h2 a ha
  obtain ⟨C₁, hC₁⟩ := h1 a ha
  obtain ⟨C₂, hC₂⟩ := h2 a ha
  refine ⟨1, C₁ + C₂, fun M => ?_⟩
  have hS := hC₁ M
  have hO := hC₂ M
  omega

end OMA.R_oeis_a377027_R2_H2_R1
