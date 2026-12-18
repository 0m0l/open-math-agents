import OMAReductions.R_Erdos59_erdos_59_variants_big_o_R1
import Mathlib

/-!
# Proof of `Erdos59.erdos_59.variants.big_o.R1.H1` (Ferber–McKinley–Samotij Theorem 2)

Directly proves `OMA.R_Erdos59_erdos_59_variants_big_o_R1.H1` by combining:
1. A corrected container reduction (`Erdos59R2`, adapting `reductions/Erdos59.erdos_59.variants.big_o.R1.H1.R1.lean`
   by `@chunter18`, fixing the false `k * τ * X.card` fingerprint bound in `R1.H1.R1.H1` to the true
   Balogh–Morris–Samotij 2015 Prop. 3.1 bound `C * τ * X.card`).
2. A self-contained proof of the corrected hypergraph container lemma (`Erdos59Container.container`).
3. The density threshold proof (`Erdos59Density.density_conclusion`) adapted verbatim from merged
   `proofs/Erdos59.erdos_59.variants.big_o.R1.H1.R1.H2.lean` by Michael Siebert (`cd60cf5c7f`).
4. The balanced supersaturation proof (`Erdos59Balanced.balanced`) adapted verbatim from merged
   `proofs/Erdos59.erdos_59.variants.big_o.R1.H1.R1.H3.lean` by Michael Siebert (`4b1b714762`).
-/


-- Reduction Erdos59.erdos_59.variants.big_o.R1.H1.R2 of step Erdos59.erdos_59.variants.big_o.R1.H1
-- Adapts R1 by @chunter18, fixing the false fingerprint bound `k * τ * X.card` in R1.H1 to the
-- true Balogh–Morris–Samotij (2015, Prop. 3.1) bound `C * τ * X.card` (with `C = C(k, c)`).

/-!
# Ferber–McKinley–Samotij, Theorem 2, from containers and balanced supersaturation

Fixes the reduction `Erdos59.erdos_59.variants.big_o.R1.H1.R1` (whose `H1` is false for `k = 2`,
`c = 16`, `X = Finset.univ : Finset (Fin 2)`, `Hy = {X}`, `τ = 1/8` because `k * τ * |X| = 1/2 < 1`
forces `T = ∅`).

* `H1`: the hypergraph container lemma of J. Balogh, R. Morris and W. Samotij,
  *Independent sets in hypergraphs*, JAMS 28 (2015), Proposition 3.1, in fingerprint form:
  for every `k ≥ 2` and `c > 0`, there exist `δ > 0` and `C > 0` such that fingerprints `T ⊆ I`
  of size at most `C * τ * |X|` determine containers of size at most `(1 - δ) * |X|`.
* `H2`: `α > 2 - 1 / m₂(H)` (identical to `R1.H2`, already proved in the repository).
* `H3`: balanced supersaturation, Ferber–McKinley–Samotij Theorem 13 with `r = 2` (identical to
  `R1.H3`, already proved in the repository).
-/

namespace Erdos59R2

open Finset SimpleGraph

/-- The hypergraph container lemma (Balogh–Morris–Samotij 2015, Proposition 3.1), in fingerprint
form: fingerprints `T ⊆ I` of size at most `C * τ * |X|` determine containers of size at most
`(1 - δ) * |X|`. -/
def H1 : Prop :=
  ∀ (k : ℕ) (c : ℝ), 2 ≤ k → 0 < c → ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ (β : Type) [DecidableEq β] (X : Finset β) (Hy : Finset (Finset β)) (τ : ℝ),
      Hy.Nonempty → (∀ e ∈ Hy, e ⊆ X ∧ e.card = k) → 0 < τ → τ < 1 →
      (∀ S : Finset β, 1 ≤ S.card → S.card ≤ k →
        ((Hy.filter (fun e => S ⊆ e)).card : ℝ) ≤ c * τ ^ (S.card - 1) * Hy.card / X.card) →
      ∃ f : Finset β → Finset β, (∀ T, f T ⊆ X ∧ ((f T).card : ℝ) ≤ (1 - δ) * X.card) ∧
        ∀ I ⊆ X, (∀ e ∈ Hy, ¬ e ⊆ I) → ∃ T ⊆ I, (T.card : ℝ) ≤ C * τ * X.card ∧ I ⊆ f T

/-- `α > 2 - 1 / m₂(H)` whenever `ex(n; H) ≤ A n ^ α` for all `n` (Bohman–Keevash 2010). -/
def H2 : Prop :=
  ∀ (k : ℕ) (H : SimpleGraph (Fin k)), ¬ H.IsAcyclic → ∀ α A : ℝ, 0 < A →
    (∀ n : ℕ, (extremalNumber n H : ℝ) ≤ A * (n : ℝ) ^ α) →
    ∀ E : Finset (Sym2 (Fin k)), (↑E : Set (Sym2 (Fin k))) ⊆ H.edgeSet → 2 ≤ E.card →
      (2 - α) * ((E.card : ℝ) - 1) < ({v : Fin k | ∃ e ∈ E, v ∈ e}.ncard : ℝ) - 2

/-- Balanced supersaturation (Ferber–McKinley–Samotij, Theorem 13, `r = 2`, `M = A n ^ α`). -/
def H3 : Prop :=
  ∀ (k : ℕ) (H : SimpleGraph (Fin k)), ¬ H.IsAcyclic → ∀ α A γ : ℝ, 0 < α → 0 < A → 1 < γ →
    (∀ s : ℕ, (extremalNumber s H : ℝ) ≤ A * (s : ℝ) ^ α) →
    (∀ E : Finset (Sym2 (Fin k)), (↑E : Set (Sym2 (Fin k))) ⊆ H.edgeSet → 2 ≤ E.card →
      (2 - α) * ((E.card : ℝ) - 1) < ({v : Fin k | ∃ e ∈ E, v ∈ e}.ncard : ℝ) - 2) →
    ∃ t₀ n₀ : ℕ, ∀ n t : ℕ, n₀ ≤ n → t₀ ≤ t → ∀ G : Finset (Sym2 (Fin n)), (∀ e ∈ G, ¬ e.IsDiag) →
      γ ^ t * (A * (n : ℝ) ^ α) < G.card → (G.card : ℝ) ≤ γ ^ (t + 1) * (A * (n : ℝ) ^ α) →
      ∃ C : Finset (Finset (Sym2 (Fin n))), C.Nonempty ∧
        (∀ E ∈ C, E ⊆ G ∧ ∃ φ : Fin k → Fin n, Function.Injective φ ∧
          ∀ e, e ∈ E ↔ ∃ a b, H.Adj a b ∧ e = s(φ a, φ b)) ∧
        ∀ S : Finset (Sym2 (Fin n)), 1 ≤ S.card → S.card ≤ H.edgeSet.ncard →
          ((C.filter (fun E => S ⊆ E)).card : ℝ) ≤
            2 ^ (2 * H.edgeSet.ncard + 3) *
              (A * (n : ℝ) ^ α / ((t : ℝ) + 1) ^ 3 / G.card) ^ (S.card - 1) * C.card / G.card

/-- A graph with a cycle has at least two edges (in fact three). -/
lemma two_le_ncard_edgeSet {k : ℕ} {H : SimpleGraph (Fin k)} (h : ¬ H.IsAcyclic) :
    2 ≤ H.edgeSet.ncard := by
  classical
  simp only [SimpleGraph.IsAcyclic, not_forall, not_not] at h
  obtain ⟨v, c, hc⟩ := h
  have h3 := hc.isCircuit.three_le_length
  have hnd := hc.isCircuit.isTrail.edges_nodup
  have hcard : c.edges.toFinset.card = c.length := by
    rw [List.toFinset_card_of_nodup hnd, Walk.length_edges]
  have hsub : (c.edges.toFinset : Set (Sym2 (Fin k))) ⊆ H.edgeSet := fun e he =>
    c.edges_subset_edgeSet (List.mem_toFinset.mp he)
  calc 2 ≤ c.length := by omega
    _ = (c.edges.toFinset : Set (Sym2 (Fin k))).ncard := by rw [Set.ncard_coe_finset, hcard]
    _ ≤ H.edgeSet.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

/-- A copy of `H` has `e(H)` edges. -/
lemma copy_card {k n : ℕ} (H : SimpleGraph (Fin k)) (E : Finset (Sym2 (Fin n)))
    (φ : Fin k → Fin n) (hφ : Function.Injective φ)
    (hE : ∀ e, e ∈ E ↔ ∃ a b, H.Adj a b ∧ e = s(φ a, φ b)) :
    E.card = H.edgeSet.ncard := by
  have hset : (E : Set (Sym2 (Fin n))) = Sym2.map φ '' H.edgeSet := by
    ext e
    simp only [Finset.mem_coe, hE, Set.mem_image]
    constructor
    · rintro ⟨a, b, hab, rfl⟩
      exact ⟨s(a, b), hab, rfl⟩
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | h a b => exact ⟨a, b, he', rfl⟩
  rw [← Set.ncard_coe_finset, hset, Set.ncard_image_of_injective _ (Sym2.map.injective hφ)]

/-- `H`-free graphs on `Fin n` inject into the edge sets containing no copy of `H`. -/
lemma numFree_le_count {k n : ℕ} (H : SimpleGraph (Fin k)) (P : Finset (Sym2 (Fin n)) → Prop)
    [DecidablePred P]
    (hP : ∀ I, P I ↔ ¬ ∃ φ : Fin k → Fin n, Function.Injective φ ∧
      ∀ a b, H.Adj a b → s(φ a, φ b) ∈ I) :
    (Erdos59.numFree H n : ℝ) ≤
      (((⊤ : SimpleGraph (Fin n)).edgeFinset.powerset.filter P).card : ℝ) := by
  classical
  let S : Set (SimpleGraph (Fin n)) := {G | H.Free G}
  change ((S.ncard : ℕ) : ℝ) ≤ _
  rw [Set.ncard_eq_toFinset_card']
  norm_cast
  apply Finset.card_le_card_of_injOn (fun G : SimpleGraph (Fin n) => G.edgeFinset)
  · intro G hG
    rw [Finset.mem_coe, Set.mem_toFinset] at hG
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨edgeFinset_mono le_top, (hP _).mpr ?_⟩
    rintro ⟨φ, hφ, hadj⟩
    apply hG
    refine ⟨⟨⟨φ, fun {a b} hab => ?_⟩, hφ⟩⟩
    have := hadj a b hab
    rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at this
  · intro G _ G' _ h
    exact edgeFinset_inj.mp h

/-- The number of subsets of size at most `x` of an `N`-set is at most `(e N / x) ^ x`. -/
lemma card_small_subsets_le {β : Type*} [DecidableEq β] (G : Finset β) (x : ℝ) (hx : 0 < x)
    (hxG : x ≤ G.card) :
    ((G.powerset.filter (fun T => (T.card : ℝ) ≤ x)).card : ℝ) ≤ (Real.exp 1 * G.card / x) ^ x := by
  set N : ℝ := (G.card : ℝ) with hN_def
  have hN : 0 < N := lt_of_lt_of_le hx hxG
  set q := x / N with hq_def
  have hq0 : 0 < q := div_pos hx hN
  have hq1 : q ≤ 1 := (div_le_one hN).mpr hxG
  have key : ((G.powerset.filter (fun T => (T.card : ℝ) ≤ x)).card : ℝ) * q ^ x ≤
      (1 + q) ^ G.card := by
    calc ((G.powerset.filter (fun T => (T.card : ℝ) ≤ x)).card : ℝ) * q ^ x
        = ∑ T ∈ G.powerset.filter (fun T => (T.card : ℝ) ≤ x), q ^ x := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ T ∈ G.powerset.filter (fun T => (T.card : ℝ) ≤ x), q ^ T.card := by
          apply Finset.sum_le_sum
          intro T hT
          rw [Finset.mem_filter] at hT
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1 hT.2
      _ ≤ ∑ T ∈ G.powerset, q ^ T.card := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro _ _ _
          positivity
      _ = (q + 1) ^ G.card := by
          rw [← Finset.sum_pow_mul_eq_add_pow q 1 G]
          simp
      _ = (1 + q) ^ G.card := by rw [add_comm]
  have hexp : (1 + q) ^ G.card ≤ Real.exp x := by
    calc (1 + q) ^ G.card ≤ (Real.exp q) ^ G.card := by
          apply pow_le_pow_left₀ (by positivity)
          linarith [Real.add_one_le_exp q]
      _ = Real.exp (G.card * q) := by rw [← Real.exp_nat_mul]
      _ = Real.exp x := by
          congr 1
          rw [hq_def, ← hN_def]
          field_simp
  have hqx : 0 < q ^ x := Real.rpow_pos_of_pos hq0 x
  have hform : (Real.exp 1 * N / x) ^ x = Real.exp x / q ^ x := by
    rw [show Real.exp 1 * N / x = Real.exp 1 / q by rw [hq_def]; field_simp]
    rw [Real.div_rpow (Real.exp_pos 1).le hq0.le, ← Real.exp_mul, one_mul]
  rw [hform, le_div_iff₀ hqx]
  linarith

/-- Iterated containers (Ferber–McKinley–Samotij, Lemma 12): a level-by-level bound on the number
of free sets. -/
lemma tree_count {β : Type*} [DecidableEq β] (U : Finset β) (Free : Finset β → Prop)
    [DecidablePred Free] (γ M : ℝ) (hγ : 1 < γ) (hM : 0 < M) (t₀ : ℕ) (B : ℕ → ℝ)
    (hB : ∀ s, t₀ ≤ s → 1 ≤ B s)
    (split : ∀ (G : Finset β) (s : ℕ), G ⊆ U → t₀ ≤ s → γ ^ s * M < G.card →
      (G.card : ℝ) ≤ γ ^ (s + 1) * M →
      ∃ F : Finset (Finset β), (F.card : ℝ) ≤ B s ∧ (∀ C ∈ F, C ⊆ G ∧ (C.card : ℝ) ≤ γ ^ s * M) ∧
        ∀ I ⊆ G, Free I → ∃ C ∈ F, I ⊆ C) :
    ∀ (t : ℕ) (G : Finset β), G ⊆ U → (G.card : ℝ) ≤ γ ^ t * M →
      ((G.powerset.filter Free).card : ℝ) ≤ (2 : ℝ) ^ (γ ^ t₀ * M) * ∏ s ∈ Ico t₀ t, B s := by
  have hprod : ∀ t, 1 ≤ ∏ s ∈ Ico t₀ t, B s := fun t =>
    Finset.one_le_prod (fun s hs => hB s (Finset.mem_Ico.mp hs).1)
  have triv : ∀ (G : Finset β) (t : ℕ), (G.card : ℝ) ≤ γ ^ t₀ * M →
      ((G.powerset.filter Free).card : ℝ) ≤ (2 : ℝ) ^ (γ ^ t₀ * M) * ∏ s ∈ Ico t₀ t, B s := by
    intro G t hG
    have h1 : ((G.powerset.filter Free).card : ℝ) ≤ (2 : ℝ) ^ (G.card : ℝ) := by
      rw [Real.rpow_natCast]
      have := (Finset.card_filter_le G.powerset Free).trans (Finset.card_powerset G).le
      exact_mod_cast this
    have h2 : (2 : ℝ) ^ (G.card : ℝ) ≤ (2 : ℝ) ^ (γ ^ t₀ * M) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hG
    calc _ ≤ (2 : ℝ) ^ (γ ^ t₀ * M) := h1.trans h2
      _ = (2 : ℝ) ^ (γ ^ t₀ * M) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hprod t) (by positivity)
  intro t
  induction t with
  | zero =>
    intro G _ hG
    apply triv G 0
    calc (G.card : ℝ) ≤ γ ^ 0 * M := hG
      _ ≤ γ ^ t₀ * M := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hγ.le (Nat.zero_le _)) hM.le
  | succ t ih =>
    intro G hGU hG
    by_cases hle : (G.card : ℝ) ≤ γ ^ t * M
    · calc _ ≤ (2 : ℝ) ^ (γ ^ t₀ * M) * ∏ s ∈ Ico t₀ t, B s := ih G hGU hle
        _ ≤ (2 : ℝ) ^ (γ ^ t₀ * M) * ∏ s ∈ Ico t₀ (t + 1), B s := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rcases le_or_gt t₀ t with h | h
          · rw [Finset.prod_Ico_succ_top h]
            exact le_mul_of_one_le_right (zero_le_one.trans (hprod t)) (hB t h)
          · rw [Finset.Ico_eq_empty_of_le h.le, Finset.Ico_eq_empty_of_le (by omega)]
    push Not at hle
    rcases lt_or_ge t t₀ with h | h
    · apply triv G (t + 1)
      exact hG.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hγ.le (by omega)) hM.le)
    obtain ⟨F, hFcard, hFC, hcover⟩ := split G t hGU h hle hG
    have hsub : G.powerset.filter Free ⊆ F.biUnion (fun C => C.powerset.filter Free) := by
      intro I hI
      rw [Finset.mem_filter, Finset.mem_powerset] at hI
      obtain ⟨C, hC, hIC⟩ := hcover I hI.1 hI.2
      exact Finset.mem_biUnion.mpr
        ⟨C, hC, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hIC, hI.2⟩⟩
    set P := (2 : ℝ) ^ (γ ^ t₀ * M) * ∏ s ∈ Ico t₀ t, B s with hP_def
    have hP : 0 ≤ P := mul_nonneg (by positivity) (zero_le_one.trans (hprod t))
    calc ((G.powerset.filter Free).card : ℝ)
        ≤ ∑ C ∈ F, ((C.powerset.filter Free).card : ℝ) := by
          have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
          exact_mod_cast this
      _ ≤ ∑ C ∈ F, P := Finset.sum_le_sum (fun C hC =>
          ih C ((hFC C hC).1.trans hGU) (hFC C hC).2)
      _ = F.card * P := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ B t * P := mul_le_mul_of_nonneg_right hFcard hP
      _ = _ := by rw [Finset.prod_Ico_succ_top h, hP_def]; ring

/-- `∑_{s < T} 1 / (s + 1) ^ 2 ≤ 2 - 2 / (T + 1)`. -/
lemma sum_inv_sq_le (T : ℕ) :
    ∑ s ∈ range T, (((s : ℝ) + 1) ^ 2)⁻¹ ≤ 2 - 2 / ((T : ℝ) + 1) := by
  induction T with
  | zero => norm_num
  | succ T ih =>
    rw [Finset.sum_range_succ]
    have hT : (0 : ℝ) < (T : ℝ) + 1 := by positivity
    have key : (((T : ℝ) + 1) ^ 2)⁻¹ ≤ 2 / ((T : ℝ) + 1) - 2 / (((T + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      rw [div_sub_div _ _ hT.ne' (by positivity), inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast at key ⊢
    linarith

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos59_erdos_59_variants_big_o_R1.H1 := by
  classical
  intro h1 h2 h3 k H hcyc α A hα hA hex
  set eH := H.edgeSet.ncard with heH_def
  have heH : 2 ≤ eH := two_le_ncard_edgeSet hcyc
  obtain ⟨δ₀, C₀, hδ₀, hC₀, hcont⟩ := h1 eH (2 ^ (2 * eH + 3)) heH (by positivity)
  set C₁ : ℝ := max C₀ 1 with hC₁_def
  have hC₁one : (1 : ℝ) ≤ C₁ := le_max_right _ _
  have hC₁pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one hC₁one
  have hC₀le : C₀ ≤ C₁ := le_max_left _ _
  set cNat : ℕ := ⌈C₁⌉₊ with hcNat_def
  set δ := min δ₀ (1 / 2) with hδ_def
  have hδpos : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδhalf : δ ≤ 1 / 2 := min_le_right _ _
  have hδle : δ ≤ δ₀ := min_le_left _ _
  have h1δ : 0 < 1 - δ := by linarith
  set γ := 1 / (1 - δ) with hγ_def
  have hγ : 1 < γ := by rw [hγ_def, lt_div_iff₀ h1δ]; linarith
  have hγδ : (1 - δ) * γ = 1 := by rw [hγ_def]; field_simp
  have hlogγ : 0 < Real.log γ := Real.log_pos hγ
  have hcond := h2 k H hcyc α A hA hex
  obtain ⟨t₀, n₀, hss⟩ := h3 k H hcyc α A γ hα hA hγ hex hcond
  set t₁ := max t₀ cNat with ht₁_def
  set n₁ := max n₀ 1 with hn₁_def
  set L : ℝ := 2 * C₁ * (4 + Real.log γ) with hL_def
  have hL : 0 ≤ L := by positivity
  set D : ℝ := γ ^ t₁ + L / Real.log 2 with hD_def
  have hD : 0 < D := by
    have : 0 ≤ L / Real.log 2 := div_nonneg hL (Real.log_pos (by norm_num)).le
    have : 0 < γ ^ t₁ := pow_pos (by linarith) _
    linarith
  set Cst : ℝ := D * A + (n₁ : ℝ) ^ 2 + 1 with hCst_def
  have hCst : 0 < Cst := by positivity
  refine ⟨Cst, hCst, fun n => ?_⟩
  have hnpow : 0 ≤ (n : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg n) α
  by_cases hn : n₁ ≤ n
  swap
  · -- small `n`: at most `2 ^ (n choose 2)` graphs
    push Not at hn
    have hchoose : ((n.choose 2 : ℕ) : ℝ) ≤ Cst * (n : ℝ) ^ α := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · have h0 : Nat.choose 0 2 = 0 := rfl
        rw [h0, Nat.cast_zero]
        exact mul_nonneg hCst.le (Real.rpow_nonneg le_rfl α)
      · have hone : (1 : ℝ) ≤ (n : ℝ) ^ α :=
          Real.one_le_rpow (by exact_mod_cast hpos) hα.le
        have h1' : ((n.choose 2 : ℕ) : ℝ) ≤ (n₁ : ℝ) ^ 2 := by
          have := OMA.R_Erdos59_erdos_59_variants_big_o_R1.choose_two_le_sq n
          have h2' : n ^ 2 ≤ n₁ ^ 2 := Nat.pow_le_pow_left hn.le 2
          exact_mod_cast this.trans h2'
        have h3' : (n₁ : ℝ) ^ 2 ≤ Cst := by
          have : 0 ≤ D * A := (mul_pos hD hA).le
          linarith
        calc ((n.choose 2 : ℕ) : ℝ) ≤ Cst := h1'.trans h3'
          _ = Cst * 1 := (mul_one _).symm
          _ ≤ Cst * (n : ℝ) ^ α := mul_le_mul_of_nonneg_left hone hCst.le
    calc (Erdos59.numFree H n : ℝ) ≤ (2 : ℝ) ^ (n.choose 2 : ℕ) := by
          exact_mod_cast OMA.R_Erdos59_erdos_59_variants_big_o_R1.numFree_le H n
      _ = (2 : ℝ) ^ ((n.choose 2 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hchoose
  -- large `n`
  have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  set M : ℝ := A * (n : ℝ) ^ α with hM_def
  have hM : 0 < M := mul_pos hA (Real.rpow_pos_of_pos hnpos α)
  set U := (⊤ : SimpleGraph (Fin n)).edgeFinset with hU_def
  set P : Finset (Sym2 (Fin n)) → Prop := fun I => ¬ ∃ φ : Fin k → Fin n,
    Function.Injective φ ∧ ∀ a b, H.Adj a b → s(φ a, φ b) ∈ I with hP_def
  set base : ℕ → ℝ := fun s => Real.exp 1 * γ ^ (s + 1) * ((s : ℝ) + 1) ^ 3 / C₁ with hbase_def
  have hbase_pos : ∀ s, 0 < base s := fun s => by
    simp only [hbase_def]
    have : 0 < γ := by linarith
    positivity
  set B : ℕ → ℝ := fun s => base s ^ (C₁ * M / ((s : ℝ) + 1) ^ 3) with hB_def
  have hs3 : ∀ s : ℕ, cNat ≤ s → C₁ ≤ ((s : ℝ) + 1) ^ 3 := by
    intro s hs
    have hs1 : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
    calc C₁ ≤ (cNat : ℝ) := Nat.le_ceil C₁
      _ ≤ (s : ℝ) + 1 := by
          have : (cNat : ℝ) ≤ s := by exact_mod_cast hs
          linarith
      _ ≤ ((s : ℝ) + 1) ^ 3 := le_self_pow₀ hs1 (by norm_num)
  have hB : ∀ s, t₁ ≤ s → 1 ≤ B s := by
    intro s hs
    have hsC : cNat ≤ s := le_trans (le_max_right _ _) hs
    apply Real.one_le_rpow _ (by positivity)
    have hdiv : 1 ≤ ((s : ℝ) + 1) ^ 3 / C₁ := (one_le_div hC₁pos).mpr (hs3 s hsC)
    have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hg : 1 ≤ γ ^ (s + 1) := one_le_pow₀ hγ.le
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ Real.exp 1 * γ ^ (s + 1) * (((s : ℝ) + 1) ^ 3 / C₁) := by gcongr
      _ = base s := by simp only [hbase_def]; ring
  have hsplit : ∀ (G : Finset (Sym2 (Fin n))) (s : ℕ), G ⊆ U → t₁ ≤ s → γ ^ s * M < G.card →
      (G.card : ℝ) ≤ γ ^ (s + 1) * M →
      ∃ F : Finset (Finset (Sym2 (Fin n))), (F.card : ℝ) ≤ B s ∧
        (∀ C ∈ F, C ⊆ G ∧ (C.card : ℝ) ≤ γ ^ s * M) ∧ ∀ I ⊆ G, P I → ∃ C ∈ F, I ⊆ C := by
    intro G s hGU hs hlo hhi
    have hs0 : t₀ ≤ s := le_trans (le_max_left _ _) hs
    have hsC : cNat ≤ s := le_trans (le_max_right _ _) hs
    have hdiag : ∀ e ∈ G, ¬ e.IsDiag := fun e he => by
      have := hGU he
      rw [SimpleGraph.mem_edgeFinset] at this
      exact SimpleGraph.not_isDiag_of_mem_edgeSet _ this
    obtain ⟨Cs, hne, hcopies, hdeg⟩ := hss n s hn0 hs0 G hdiag hlo hhi
    set τ : ℝ := M / ((s : ℝ) + 1) ^ 3 / G.card with hτ_def
    have hγs : 1 ≤ γ ^ s := one_le_pow₀ hγ.le
    have hGpos : (0 : ℝ) < G.card := lt_of_le_of_lt (by positivity) hlo
    have hs1 : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
    have hMle : M / ((s : ℝ) + 1) ^ 3 ≤ M := div_le_self hM.le (one_le_pow₀ hs1)
    have hτpos : 0 < τ := by positivity
    have hτlt : τ < 1 := by
      rw [hτ_def, div_lt_one hGpos]
      calc M / ((s : ℝ) + 1) ^ 3 ≤ M := hMle
        _ ≤ γ ^ s * M := le_mul_of_one_le_left hM.le hγs
        _ < G.card := hlo
    obtain ⟨f, hf, hfcov⟩ := hcont (Sym2 (Fin n)) G Cs τ hne
      (fun E hE => ⟨(hcopies E hE).1, by
        obtain ⟨φ, hφ, hEφ⟩ := (hcopies E hE).2
        exact copy_card H E φ hφ hEφ⟩)
      hτpos hτlt (fun S hS1 hS2 => hdeg S hS1 hS2)
    set x : ℝ := C₁ * τ * G.card with hx_def
    have hx : x = C₁ * M / ((s : ℝ) + 1) ^ 3 := by
      rw [hx_def, hτ_def]
      field_simp
    have hxpos : 0 < x := by rw [hx]; positivity
    have hxG : x ≤ G.card := by
      rw [hx]
      calc C₁ * M / ((s : ℝ) + 1) ^ 3 ≤ M := by
            rw [div_le_iff₀ (by positivity)]
            have := mul_le_mul_of_nonneg_right (hs3 s hsC) hM.le
            linarith
        _ ≤ γ ^ s * M := le_mul_of_one_le_left hM.le hγs
        _ ≤ G.card := hlo.le
    refine ⟨(G.powerset.filter (fun T => (T.card : ℝ) ≤ x)).image f, ?_, ?_, ?_⟩
    · calc (((G.powerset.filter (fun T => (T.card : ℝ) ≤ x)).image f).card : ℝ)
          ≤ ((G.powerset.filter (fun T => (T.card : ℝ) ≤ x)).card : ℝ) := by
            exact_mod_cast Finset.card_image_le
        _ ≤ (Real.exp 1 * G.card / x) ^ x := card_small_subsets_le G x hxpos hxG
        _ ≤ B s := by
            simp only [hB_def]
            rw [← hx]
            apply Real.rpow_le_rpow (by positivity) _ hxpos.le
            have e1 : Real.exp 1 * G.card / x =
                (Real.exp 1 * ((s : ℝ) + 1) ^ 3 / (C₁ * M)) * G.card := by
              rw [hx]; field_simp
            have e2 : base s = (Real.exp 1 * ((s : ℝ) + 1) ^ 3 / (C₁ * M)) * (γ ^ (s + 1) * M) := by
              simp only [hbase_def]; field_simp
            rw [e1, e2]
            exact mul_le_mul_of_nonneg_left hhi (by positivity)
    · intro C hC
      obtain ⟨T, -, rfl⟩ := Finset.mem_image.mp hC
      refine ⟨(hf T).1, ?_⟩
      calc ((f T).card : ℝ) ≤ (1 - δ₀) * G.card := (hf T).2
        _ ≤ (1 - δ) * G.card := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
        _ ≤ (1 - δ) * (γ ^ (s + 1) * M) := mul_le_mul_of_nonneg_left hhi h1δ.le
        _ = γ ^ s * M := by rw [pow_succ]; linear_combination (γ ^ s * M) * hγδ
    · intro I hIG hPI
      have hind : ∀ e ∈ Cs, ¬ e ⊆ I := by
        intro E hE hEI
        obtain ⟨φ, hφ, hEφ⟩ := (hcopies E hE).2
        exact hPI ⟨φ, hφ, fun a b hab => hEI ((hEφ _).mpr ⟨a, b, hab, rfl⟩)⟩
      obtain ⟨T, hTI, hTcard, hIf⟩ := hfcov I hIG hind
      have hTle : (T.card : ℝ) ≤ x :=
        hTcard.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC₀le hτpos.le) (Nat.cast_nonneg _))
      exact ⟨f T, Finset.mem_image.mpr ⟨T, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (hTI.trans hIG), hTle⟩, rfl⟩, hIf⟩
  obtain ⟨T, hT⟩ := pow_unbounded_of_one_lt ((U.card : ℝ) / M) hγ
  have hUT : (U.card : ℝ) ≤ γ ^ T * M := ((div_lt_iff₀ hM).mp hT).le
  have hcount := tree_count U P γ M hγ hM t₁ B hB hsplit T U subset_rfl hUT
  have hprodB : ∏ s ∈ Ico t₁ T, B s ≤ Real.exp (L * M) := by
    have hBexp : ∀ s ∈ Ico t₁ T, B s =
        Real.exp (C₁ * M / ((s : ℝ) + 1) ^ 3 * Real.log (base s)) := by
      intro s _
      simp only [hB_def]
      rw [Real.rpow_def_of_pos (hbase_pos s), mul_comm]
    rw [Finset.prod_congr rfl hBexp, ← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have hterm : ∀ s ∈ Ico t₁ T, C₁ * M / ((s : ℝ) + 1) ^ 3 * Real.log (base s) ≤
        C₁ * M * (4 + Real.log γ) * (((s : ℝ) + 1) ^ 2)⁻¹ := by
      intro s _
      have hs1 : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
      have hs0 : (0 : ℝ) < (s : ℝ) + 1 := by linarith
      have hlog : Real.log (base s) ≤ ((s : ℝ) + 1) * (4 + Real.log γ) := by
        have hb : base s ≤ Real.exp 1 * γ ^ (s + 1) * ((s : ℝ) + 1) ^ 3 := by
          simp only [hbase_def]
          have : 0 < γ := by linarith
          exact div_le_self (by positivity) hC₁one
        have hγ0 : 0 < γ := by linarith
        calc Real.log (base s) ≤ Real.log (Real.exp 1 * γ ^ (s + 1) * ((s : ℝ) + 1) ^ 3) :=
              Real.log_le_log (hbase_pos s) hb
          _ = 1 + ((s + 1 : ℕ) : ℝ) * Real.log γ + 3 * Real.log ((s : ℝ) + 1) := by
              rw [Real.log_mul (by positivity) (by positivity),
                Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow,
                Real.log_pow]
              push_cast
              ring
          _ ≤ ((s : ℝ) + 1) * (4 + Real.log γ) := by
              have := Real.log_le_sub_one_of_pos hs0
              push_cast
              nlinarith
      calc C₁ * M / ((s : ℝ) + 1) ^ 3 * Real.log (base s)
          ≤ C₁ * M / ((s : ℝ) + 1) ^ 3 * (((s : ℝ) + 1) * (4 + Real.log γ)) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = C₁ * M * (4 + Real.log γ) * (((s : ℝ) + 1) ^ 2)⁻¹ := by
            field_simp
    calc ∑ s ∈ Ico t₁ T, C₁ * M / ((s : ℝ) + 1) ^ 3 * Real.log (base s)
        ≤ ∑ s ∈ Ico t₁ T, C₁ * M * (4 + Real.log γ) * (((s : ℝ) + 1) ^ 2)⁻¹ :=
          Finset.sum_le_sum hterm
      _ = C₁ * M * (4 + Real.log γ) * ∑ s ∈ Ico t₁ T, (((s : ℝ) + 1) ^ 2)⁻¹ := by
          rw [Finset.mul_sum]
      _ ≤ C₁ * M * (4 + Real.log γ) * 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc ∑ s ∈ Ico t₁ T, (((s : ℝ) + 1) ^ 2)⁻¹
              ≤ ∑ s ∈ range T, (((s : ℝ) + 1) ^ 2)⁻¹ := by
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · intro s hs
                  exact Finset.mem_range.mpr (Finset.mem_Ico.mp hs).2
                · intro _ _ _; positivity
            _ ≤ 2 - 2 / ((T : ℝ) + 1) := sum_inv_sq_le T
            _ ≤ 2 := by
                have : 0 ≤ 2 / ((T : ℝ) + 1) := by positivity
                linarith
      _ = L * M := by rw [hL_def]; ring
  have hfinal : (2 : ℝ) ^ (γ ^ t₁ * M) * Real.exp (L * M) = (2 : ℝ) ^ (D * M) := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos two_pos, ← Real.exp_add, hD_def]
    congr 1
    field_simp
  calc (Erdos59.numFree H n : ℝ)
      ≤ ((U.powerset.filter P).card : ℝ) := numFree_le_count H P (fun I => Iff.rfl)
    _ ≤ (2 : ℝ) ^ (γ ^ t₁ * M) * ∏ s ∈ Ico t₁ T, B s := hcount
    _ ≤ (2 : ℝ) ^ (γ ^ t₁ * M) * Real.exp (L * M) :=
        mul_le_mul_of_nonneg_left hprodB (by positivity)
    _ = (2 : ℝ) ^ (D * M) := hfinal
    _ ≤ (2 : ℝ) ^ (Cst * (n : ℝ) ^ α) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [hM_def, hCst_def]
        have : 0 ≤ ((n₁ : ℝ) ^ 2 + 1) * (n : ℝ) ^ α := by positivity
        have e : (D * A + (n₁ : ℝ) ^ 2 + 1) * (n : ℝ) ^ α =
            D * (A * (n : ℝ) ^ α) + ((n₁ : ℝ) ^ 2 + 1) * (n : ℝ) ^ α := by ring
        linarith

end Erdos59R2


/-!
# Hypergraph container lemma (Balogh–Morris–Samotij 2015, Proposition 3.1)

Proves the fingerprint container lemma `Erdos59R2.H1` by
induction on the uniformity `k ≥ 1` for positively weighted `k`-uniform hypergraphs via the
deterministic maximum-degree scythe algorithm.

- Base case `k = 1`: every vertex covered by an edge is excluded from any independent set, and
  the degree bound forces at least `|X| / c` covered vertices; take empty fingerprints `T = ∅`.
- Inductive step `k → k + 1` (`k ≥ 1`): for `τ ≥ τ₀(k, c)`, every independent set already has size
  at most `(1 - 1 / c) * |X|` and serves as its own fingerprint. For `τ < τ₀`, run the deterministic
  maximum-degree scythe algorithm until the remaining hypergraph weight drops to at most `W / 2`,
  accumulating link weights into a `k`-uniform weighted hypergraph `g` while deleting edges
  containing saturated subsets `S` (`1 ≤ |S| ≤ k`) at cap `B * τ ^ |S| * W / |X|` (`B = 2 ^ (k + 1) * c`).
  Either at least `|X| / (4 * c)` vertices were discarded (`I ⊆ X \ D`), or `g` captures weight
  greater than `(1 / 8) * τ * W` and satisfies the `k`-uniform codegree bound with constant
  `c' = 8 * (B + c)`, allowing recursion on `I \ T₁` with combined fingerprint `T = T₁ ∪ T₂`.
-/

namespace Erdos59Container

open Finset
open scoped Classical

private def wt {β : Type} [DecidableEq β] (w : Finset β → ℝ) (A : Finset (Finset β)) : ℝ :=
  ∑ e ∈ A, w e

private def deg {β : Type} [DecidableEq β] (w : Finset β → ℝ) (A : Finset (Finset β))
    (S : Finset β) : ℝ :=
  ∑ e ∈ A.filter (fun e => S ⊆ e), w e

private lemma wt_nonneg {β : Type} [DecidableEq β] {w : Finset β → ℝ} {A : Finset (Finset β)}
    (hw : ∀ e ∈ A, 0 ≤ w e) : 0 ≤ wt w A :=
  Finset.sum_nonneg hw

private lemma wt_mono {β : Type} [DecidableEq β] {w : Finset β → ℝ} {A B : Finset (Finset β)}
    (hAB : A ⊆ B) (hw : ∀ e ∈ B, 0 ≤ w e) : wt w A ≤ wt w B :=
  Finset.sum_le_sum_of_subset_of_nonneg hAB (fun e he _ => hw e he)

private lemma wt_sdiff_add {β : Type} [DecidableEq β] {w : Finset β → ℝ} {A B : Finset (Finset β)}
    (hAB : A ⊆ B) : wt w (B \ A) + wt w A = wt w B :=
  Finset.sum_sdiff hAB

private lemma wt_union_le {β : Type} [DecidableEq β] {w : Finset β → ℝ} {A B : Finset (Finset β)}
    (hw : ∀ e ∈ A ∪ B, 0 ≤ w e) : wt w (A ∪ B) ≤ wt w A + wt w B := by
  have heq : A ∪ B = (A \ B) ∪ B := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [wt, heq, Finset.sum_union Finset.sdiff_disjoint]
  have hle : ∑ e ∈ A \ B, w e ≤ ∑ e ∈ A, w e :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun e he _ => hw e (Finset.mem_union_left B he))
  linarith [show wt w A = ∑ e ∈ A, w e from rfl, show wt w B = ∑ e ∈ B, w e from rfl]

private lemma wt_biUnion_le {β : Type} [DecidableEq β] {ι : Type*} [DecidableEq ι]
    {w : Finset β → ℝ} (s : Finset ι) (F : ι → Finset (Finset β))
    (hw : ∀ i ∈ s, ∀ e ∈ F i, 0 ≤ w e) :
    wt w (s.biUnion F) ≤ ∑ i ∈ s, wt w (F i) := by
  induction s using Finset.induction_on with
  | empty => simp [wt]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 : ∀ e ∈ F a ∪ s.biUnion F, 0 ≤ w e := by
      intro e he
      rcases Finset.mem_union.mp he with hea | hes
      · exact hw a (Finset.mem_insert_self a s) e hea
      · obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp hes
        exact hw i (Finset.mem_insert_of_mem hi) e hei
    have h2 : wt w (s.biUnion F) ≤ ∑ i ∈ s, wt w (F i) :=
      ih (fun i hi e he => hw i (Finset.mem_insert_of_mem hi) e he)
    exact (wt_union_le h1).trans (add_le_add le_rfl h2)

/-- Double-counting edge weights over all `ℓ`-element subsets of `X`. -/
private lemma sum_deg_powersetCard {β : Type} [DecidableEq β] {k ℓ : ℕ} {X : Finset β}
    {A : Finset (Finset β)} {w : Finset β → ℝ}
    (hA : ∀ e ∈ A, e ⊆ X ∧ e.card = k) :
    ∑ S ∈ X.powersetCard ℓ, deg w A S = (k.choose ℓ : ℝ) * wt w A := by
  unfold deg wt
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  calc
    ∑ e ∈ A, ∑ S ∈ X.powersetCard ℓ, (if S ⊆ e then w e else 0)
        = ∑ e ∈ A, ((k.choose ℓ : ℝ) * w e) := by
          apply Finset.sum_congr rfl
          intro e he
          rw [← Finset.sum_filter]
          have hfil : (X.powersetCard ℓ).filter (fun S => S ⊆ e) = e.powersetCard ℓ := by
            ext S
            simp only [Finset.mem_filter, Finset.mem_powersetCard]
            exact ⟨fun ⟨⟨_, hc⟩, hSe⟩ => ⟨hSe, hc⟩,
              fun ⟨hSe, hc⟩ => ⟨⟨hSe.trans (hA e he).1, hc⟩, hSe⟩⟩
          rw [hfil, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, (hA e he).2]
    _ = (k.choose ℓ : ℝ) * ∑ e ∈ A, w e := by rw [Finset.mul_sum]

/-- Double-counting edge weights over single vertices of `X`. -/
private lemma sum_deg_singleton {β : Type} [DecidableEq β] {k : ℕ} {X : Finset β}
    {A : Finset (Finset β)} {w : Finset β → ℝ}
    (hA : ∀ e ∈ A, e ⊆ X ∧ e.card = k) :
    ∑ v ∈ X, deg w A {v} = (k : ℝ) * wt w A := by
  unfold deg wt
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  calc
    ∑ e ∈ A, ∑ v ∈ X, (if ({v} : Finset β) ⊆ e then w e else 0)
        = ∑ e ∈ A, ((k : ℝ) * w e) := by
          apply Finset.sum_congr rfl
          intro e he
          rw [← Finset.sum_filter]
          have hfil : X.filter (fun v => ({v} : Finset β) ⊆ e) = e := by
            ext v
            simp only [Finset.mem_filter, Finset.singleton_subset_iff]
            exact ⟨And.right, fun hv => ⟨(hA e he).1 hv, hv⟩⟩
          rw [hfil, Finset.sum_const, nsmul_eq_mul, (hA e he).2]
    _ = (k : ℝ) * ∑ e ∈ A, w e := by rw [Finset.mul_sum]

/-- Every independent set of a positively weighted `k`-uniform hypergraph with max degree at most
`c * W / |X|` has size at most `(1 - 1 / c) * |X|`. -/
private lemma indep_card_le {β : Type} [DecidableEq β] {k : ℕ} {c : ℝ} {X : Finset β}
    {E : Finset (Finset β)} {w : Finset β → ℝ}
    (hk : 1 ≤ k) (hc : 0 < c) (hE_ne : E.Nonempty)
    (hE_unif : ∀ e ∈ E, e ⊆ X ∧ e.card = k)
    (hw_pos : ∀ e ∈ E, 0 < w e)
    (hdeg1 : ∀ v ∈ X, deg w E {v} ≤ c * wt w E / (X.card : ℝ))
    {I : Finset β} (hIX : I ⊆ X) (hind : ∀ e ∈ E, ¬ e ⊆ I) :
    (I.card : ℝ) ≤ (1 - 1 / c) * (X.card : ℝ) := by
  have hWpos : 0 < wt w E := Finset.sum_pos hw_pos hE_ne
  have hXne : X.Nonempty := by
    obtain ⟨e₀, he₀⟩ := hE_ne
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by rw [(hE_unif e₀ he₀).2]; omega)
    exact ⟨v₀, (hE_unif e₀ he₀).1 hv₀⟩
  have hXpos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hXne
  have hcover : E ⊆ (X \ I).biUnion (fun v => E.filter (fun e => ({v} : Finset β) ⊆ e)) := by
    intro e he
    obtain ⟨v, hve, hvI⟩ := Finset.not_subset.mp (hind e he)
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_sdiff.mpr ⟨(hE_unif e he).1 hve, hvI⟩,
      Finset.mem_filter.mpr ⟨he, Finset.singleton_subset_iff.mpr hve⟩⟩
  have hle : wt w E ≤ ((X \ I).card : ℝ) * (c * wt w E / (X.card : ℝ)) := by
    calc
      wt w E ≤ wt w ((X \ I).biUnion (fun v => E.filter (fun e => ({v} : Finset β) ⊆ e))) :=
        wt_mono hcover (fun e he => by
          obtain ⟨v, _, hev⟩ := Finset.mem_biUnion.mp he
          exact (hw_pos e (Finset.mem_filter.mp hev).1).le)
      _ ≤ ∑ v ∈ X \ I, deg w E {v} :=
        wt_biUnion_le (X \ I) (fun v => E.filter (fun e => ({v} : Finset β) ⊆ e))
          (fun _ _ e he => (hw_pos e (Finset.mem_filter.mp he).1).le)
      _ ≤ ∑ _v ∈ X \ I, (c * wt w E / (X.card : ℝ)) :=
        Finset.sum_le_sum (fun v hv => hdeg1 v (Finset.mem_sdiff.mp hv).1)
      _ = ((X \ I).card : ℝ) * (c * wt w E / (X.card : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hsdiff : (X.card : ℝ) / c ≤ ((X \ I).card : ℝ) := by
    rw [div_le_iff₀ hc]
    apply le_of_mul_le_mul_right _ hWpos
    have hmul := mul_le_mul_of_nonneg_right hle hXpos.le
    have hr : ((X \ I).card : ℝ) * (c * wt w E / (X.card : ℝ)) * (X.card : ℝ) =
        ((X \ I).card : ℝ) * c * wt w E := by field_simp
    have hl : wt w E * (X.card : ℝ) = (X.card : ℝ) * wt w E := by ring
    linarith
  have hsum : ((X \ I).card : ℝ) + (I.card : ℝ) = (X.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hIX
  have hrew : (1 - 1 / c) * (X.card : ℝ) = (X.card : ℝ) - (X.card : ℝ) / c := by ring
  linarith

/-- Base case `k = 1` of the weighted container lemma. -/
private lemma weighted_container_one (c : ℝ) (hc : 0 < c) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (β : Type) [DecidableEq β] (X : Finset β) (E : Finset (Finset β))
        (w : Finset β → ℝ) (τ : ℝ),
        E.Nonempty → (∀ e ∈ E, e ⊆ X ∧ e.card = 1) → (∀ e ∈ E, 0 < w e) →
        0 < τ → τ < 1 →
        (∀ S : Finset β, 1 ≤ S.card → S.card ≤ 1 →
          deg w E S ≤ c * τ ^ (S.card - 1) * wt w E / (X.card : ℝ)) →
        ∃ f : Finset β → Finset β,
          (∀ T, f T ⊆ X ∧ ((f T).card : ℝ) ≤ (1 - δ) * (X.card : ℝ)) ∧
          ∀ I ⊆ X, (∀ e ∈ E, ¬ e ⊆ I) →
            ∃ T ⊆ I, (T.card : ℝ) ≤ C * τ * (X.card : ℝ) ∧ I ⊆ f T := by
  refine ⟨min (1 / c) (1 / 2), 1, lt_min (by positivity) (by norm_num), by norm_num, ?_⟩
  intro β _ X E w τ hE_ne hE_unif hw_pos hτ0 _ hdeg
  let U := X.filter (fun v => ({v} : Finset β) ∈ E)
  have hindU : ∀ e ∈ E, ¬ e ⊆ X \ U := by
    intro e he hsub
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (hE_unif e he).2
    have hv : v ∈ X \ U := hsub (Finset.mem_singleton_self v)
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, he⟩)
  have hdeg1 : ∀ v ∈ X, deg w E {v} ≤ c * wt w E / (X.card : ℝ) := by
    intro v _
    have hc1 : ({v} : Finset β).card = 1 := Finset.card_singleton v
    simpa only [hc1, Nat.sub_self, pow_zero, mul_one] using
      hdeg {v} (by omega) (by omega)
  have hcard : ((X \ U).card : ℝ) ≤ (1 - min (1 / c) (1 / 2)) * (X.card : ℝ) := by
    have h1 := indep_card_le le_rfl hc hE_ne hE_unif hw_pos hdeg1 Finset.sdiff_subset hindU
    have h2 : min (1 / c) (1 / 2) ≤ 1 / c := min_le_left _ _
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  refine ⟨fun _ => X \ U, fun _ => ⟨Finset.sdiff_subset, hcard⟩, ?_⟩
  intro I hIX hindI
  refine ⟨∅, Finset.empty_subset I, by simp only [Finset.card_empty, Nat.cast_zero]; positivity, ?_⟩
  intro v hvI
  refine Finset.mem_sdiff.mpr ⟨hIX hvI, fun hvU => ?_⟩
  exact hindI {v} (Finset.mem_filter.mp hvU).2 (Finset.singleton_subset_iff.mpr hvI)

/-- Link weight addition when vertex `u` is placed into the fingerprint. -/
private noncomputable def linkAdd {β : Type} [DecidableEq β] (w : Finset β → ℝ)
    (A : Finset (Finset β)) (u : β) (g : Finset β → ℝ) (f : Finset β) : ℝ :=
  g f + if u ∉ f ∧ insert u f ∈ A then w (insert u f) else 0

private def wtG {β : Type} [DecidableEq β] (k : ℕ) (X : Finset β) (g : Finset β → ℝ) : ℝ :=
  ∑ f ∈ X.powersetCard k, g f

private def degG {β : Type} [DecidableEq β] (k : ℕ) (X : Finset β) (g : Finset β → ℝ)
    (S : Finset β) : ℝ :=
  ∑ f ∈ (X.powersetCard k).filter (fun f => S ⊆ f), g f

private lemma sum_linkAdd_total {β : Type} [DecidableEq β] {k : ℕ} {X : Finset β}
    {w : Finset β → ℝ} {A : Finset (Finset β)} {u : β} {g : Finset β → ℝ}
    (hA : ∀ e ∈ A, e ⊆ X ∧ e.card = k + 1) :
    wtG k X (linkAdd w A u g) = wtG k X g + deg w A {u} := by
  unfold wtG linkAdd deg
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  congr 1
  refine Finset.sum_bij' (fun f _ => insert u f) (fun e _ => e.erase u) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    obtain ⟨_, _, hmem⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_filter.mpr ⟨hmem, Finset.singleton_subset_iff.mpr (Finset.mem_insert_self u f)⟩
  · intro e he
    obtain ⟨heA, hue⟩ := Finset.mem_filter.mp he
    have hu : u ∈ e := Finset.singleton_subset_iff.mp hue
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · exact (Finset.erase_subset u e).trans (hA e heA).1
    · rw [Finset.card_erase_of_mem hu, (hA e heA).2]; omega
    · exact Finset.notMem_erase u e
    · rwa [Finset.insert_erase hu]
  · intro f hf
    exact Finset.erase_insert (Finset.mem_filter.mp hf).2.1
  · intro e he
    exact Finset.insert_erase (Finset.singleton_subset_iff.mp (Finset.mem_filter.mp he).2)
  · intro _ _; rfl

private lemma sum_linkAdd_filter_mem {β : Type} [DecidableEq β] {k : ℕ} {X : Finset β}
    {w : Finset β → ℝ} {A : Finset (Finset β)} {u : β} {g : Finset β → ℝ}
    {S : Finset β} (huS : u ∈ S) :
    degG k X (linkAdd w A u g) S = degG k X g S := by
  unfold degG linkAdd
  apply Finset.sum_congr rfl
  intro f hf
  have huf : u ∈ f := (Finset.mem_filter.mp hf).2 huS
  simp [huf]

private lemma sum_linkAdd_filter_notMem {β : Type} [DecidableEq β] {k : ℕ} {X : Finset β}
    {w : Finset β → ℝ} {A : Finset (Finset β)} {u : β} {g : Finset β → ℝ}
    (hA : ∀ e ∈ A, e ⊆ X ∧ e.card = k + 1) {S : Finset β} (huS : u ∉ S) :
    degG k X (linkAdd w A u g) S = degG k X g S + deg w A (insert u S) := by
  unfold degG linkAdd deg
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  congr 1
  refine Finset.sum_bij' (fun f _ => insert u f) (fun e _ => e.erase u) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    obtain ⟨hf1, _, hmem⟩ := Finset.mem_filter.mp hf
    have hSf : S ⊆ f := (Finset.mem_filter.mp hf1).2
    exact Finset.mem_filter.mpr ⟨hmem, Finset.insert_subset_iff.mpr
      ⟨Finset.mem_insert_self u f, hSf.trans (Finset.subset_insert u f)⟩⟩
  · intro e he
    obtain ⟨heA, huSe⟩ := Finset.mem_filter.mp he
    obtain ⟨hue, hSe⟩ := Finset.insert_subset_iff.mp huSe
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset u e).trans (hA e heA).1, ?_⟩, ?_⟩, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem hue, (hA e heA).2]; omega
    · exact Finset.subset_erase.mpr ⟨hSe, huS⟩
    · exact Finset.notMem_erase u e
    · rwa [Finset.insert_erase hue]
  · intro f hf
    exact Finset.erase_insert (Finset.mem_filter.mp hf).2.1
  · intro e he
    exact Finset.insert_erase (Finset.insert_subset_iff.mp (Finset.mem_filter.mp he).2).1
  · intro _ _; rfl

/-- Deterministic choice of a maximum-degree vertex of `A` in `X`. -/
private noncomputable def pickMax {β : Type} [DecidableEq β] (X : Finset β) (hX : X.Nonempty)
    (w : Finset β → ℝ) (A : Finset (Finset β)) : β :=
  (Finset.exists_max_image X (fun v => deg w A {v}) hX).choose

private lemma pickMax_mem {β : Type} [DecidableEq β] (X : Finset β) (hX : X.Nonempty)
    (w : Finset β → ℝ) (A : Finset (Finset β)) :
    pickMax X hX w A ∈ X :=
  (Finset.exists_max_image X (fun v => deg w A {v}) hX).choose_spec.1

private lemma pickMax_max {β : Type} [DecidableEq β] (X : Finset β) (hX : X.Nonempty)
    (w : Finset β → ℝ) (A : Finset (Finset β)) {v : β} (hv : v ∈ X) :
    deg w A {v} ≤ deg w A {pickMax X hX w A} :=
  (Finset.exists_max_image X (fun v => deg w A {v}) hX).choose_spec.2 v hv

private lemma deg_pickMax_ge {β : Type} [DecidableEq β] {k : ℕ} {X : Finset β} (hX : X.Nonempty)
    {w : Finset β → ℝ} {A : Finset (Finset β)} (hA : ∀ e ∈ A, e ⊆ X ∧ e.card = k) :
    (k : ℝ) * wt w A / (X.card : ℝ) ≤ deg w A {pickMax X hX w A} := by
  have hXpos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hX
  rw [div_le_iff₀ hXpos]
  calc
    (k : ℝ) * wt w A = ∑ v ∈ X, deg w A {v} := (sum_deg_singleton hA).symm
    _ ≤ ∑ _v ∈ X, deg w A {pickMax X hX w A} :=
      Finset.sum_le_sum fun v hv => pickMax_max X hX w A hv
    _ = deg w A {pickMax X hX w A} * (X.card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private structure ScytheState (β : Type) where
  A : Finset (Finset β)
  T : Finset β
  D : Finset β
  g : Finset β → ℝ

private noncomputable def cap (n : ℕ) (W B τ : ℝ) (ℓ : ℕ) : ℝ :=
  B * τ ^ ℓ * W / (n : ℝ)

private noncomputable def badD {β : Type} [DecidableEq β] (E : Finset (Finset β))
    (D : Finset β) : Finset (Finset β) :=
  E.filter (fun e => ∃ v ∈ D, v ∈ e)

private noncomputable def badS {β : Type} [DecidableEq β] (k : ℕ) (X : Finset β)
    (E : Finset (Finset β)) (W B τ : ℝ) (g : Finset β → ℝ) : Finset (Finset β) :=
  E.filter (fun e => ∃ S ∈ e.powerset, 1 ≤ S.card ∧ S.card ≤ k ∧
    cap X.card W B τ S.card ≤ degG k X g S)

private noncomputable def step {β : Type} [DecidableEq β] (k : ℕ) (X : Finset β) (hX : X.Nonempty)
    (w : Finset β → ℝ) (W B τ : ℝ) (Q : Finset β) (st : ScytheState β) : ScytheState β :=
  let u := pickMax X hX w st.A
  if u ∈ Q then
    let g' := linkAdd w st.A u st.g
    { A := st.A.filter (fun e => u ∉ e ∧ ∀ S ∈ e.powerset, 1 ≤ S.card → S.card ≤ k →
        degG k X g' S < cap X.card W B τ S.card)
      T := insert u st.T
      D := st.D
      g := g' }
  else
    { A := st.A.filter (fun e => u ∉ e)
      T := st.T
      D := insert u st.D
      g := st.g }

private noncomputable def scythe {β : Type} [DecidableEq β] (k : ℕ) (X : Finset β)
    (hX : X.Nonempty) (w : Finset β → ℝ) (W B τ : ℝ) (Q : Finset β) :
    ℕ → ScytheState β → ScytheState β
  | 0, st => st
  | m + 1, st =>
    if W / 2 < wt w st.A then
      scythe k X hX w W B τ Q m (step k X hX w W B τ Q st)
    else
      st

private lemma step_T_subset {β : Type} [DecidableEq β] (k : ℕ) (X : Finset β) (hX : X.Nonempty)
    (w : Finset β → ℝ) (W B τ : ℝ) (Q : Finset β) (st : ScytheState β) :
    st.T ⊆ (step k X hX w W B τ Q st).T := by
  dsimp only [step]
  split_ifs
  · exact Finset.subset_insert _ _
  · exact subset_rfl

private lemma step_D_subset {β : Type} [DecidableEq β] (k : ℕ) (X : Finset β) (hX : X.Nonempty)
    (w : Finset β → ℝ) (W B τ : ℝ) (Q : Finset β) (st : ScytheState β) :
    st.D ⊆ (step k X hX w W B τ Q st).D := by
  dsimp only [step]
  split_ifs
  · exact subset_rfl
  · exact Finset.subset_insert _ _

private lemma scythe_T_subset {β : Type} [DecidableEq β] (k : ℕ) (X : Finset β) (hX : X.Nonempty)
    (w : Finset β → ℝ) (W B τ : ℝ) (Q : Finset β) :
    ∀ (m : ℕ) (st : ScytheState β), st.T ⊆ (scythe k X hX w W B τ Q m st).T
  | 0, _ => subset_rfl
  | m + 1, st => by
    dsimp only [scythe]
    split_ifs
    · exact (step_T_subset k X hX w W B τ Q st).trans (scythe_T_subset k X hX w W B τ Q m _)
    · exact subset_rfl

private lemma scythe_D_subset {β : Type} [DecidableEq β] (k : ℕ) (X : Finset β) (hX : X.Nonempty)
    (w : Finset β → ℝ) (W B τ : ℝ) (Q : Finset β) :
    ∀ (m : ℕ) (st : ScytheState β), st.D ⊆ (scythe k X hX w W B τ Q m st).D
  | 0, _ => subset_rfl
  | m + 1, st => by
    dsimp only [scythe]
    split_ifs
    · exact (step_D_subset k X hX w W B τ Q st).trans (scythe_D_subset k X hX w W B τ Q m _)
    · exact subset_rfl

/-- Replaying the scythe algorithm on any query set `Q` containing the final fingerprint `T` and
disjoint from the final discarded set `D` yields the exact same final state. -/
private lemma scythe_replay {β : Type} [DecidableEq β] (k : ℕ) (X : Finset β) (hX : X.Nonempty)
    (w : Finset β → ℝ) (W B τ : ℝ) (I Q : Finset β) :
    ∀ (m : ℕ) (st : ScytheState β),
      (scythe k X hX w W B τ I m st).T ⊆ Q →
      Disjoint (scythe k X hX w W B τ I m st).D Q →
      scythe k X hX w W B τ Q m st = scythe k X hX w W B τ I m st
  | 0, _, _, _ => rfl
  | m + 1, st, hTQ, hDQ => by
    dsimp only [scythe] at hTQ hDQ ⊢
    split_ifs with hwt
    · rw [if_pos hwt] at hTQ hDQ
      have hstep : step k X hX w W B τ Q st = step k X hX w W B τ I st := by
        set u := pickMax X hX w st.A with hu_def
        by_cases huI : u ∈ I
        · have huT : u ∈ (step k X hX w W B τ I st).T := by
            dsimp only [step]
            rw [← hu_def, if_pos huI]
            exact Finset.mem_insert_self u st.T
          have huQ : u ∈ Q := hTQ (scythe_T_subset k X hX w W B τ I m _ huT)
          dsimp only [step]
          rw [← hu_def, if_pos huQ, if_pos huI]
        · have huD : u ∈ (step k X hX w W B τ I st).D := by
            dsimp only [step]
            rw [← hu_def, if_neg huI]
            exact Finset.mem_insert_self u st.D
          have huQ : u ∉ Q :=
            Finset.disjoint_left.mp hDQ (scythe_D_subset k X hX w W B τ I m _ huD)
          dsimp only [step]
          rw [← hu_def, if_neg huQ, if_neg huI]
      rw [hstep]
      exact scythe_replay k X hX w W B τ I Q m (step k X hX w W B τ I st) hTQ hDQ
    · rfl

private structure GoodState {β : Type} [DecidableEq β] (k : ℕ) (X : Finset β)
    (E : Finset (Finset β)) (w : Finset β → ℝ) (W B c τ : ℝ) (Q : Finset β)
    (st : ScytheState β) : Prop where
  hA_sub : st.A ⊆ E
  hT_Q : st.T ⊆ Q
  hT_X : st.T ⊆ X
  hD_X : st.D ⊆ X
  hD_disj : Disjoint st.D Q
  hA_avoid_T : ∀ e ∈ st.A, ∀ v ∈ st.T, v ∉ e
  hA_avoid_D : ∀ e ∈ st.A, ∀ v ∈ st.D, v ∉ e
  hA_unsat : ∀ e ∈ st.A, ∀ S ∈ e.powerset, 1 ≤ S.card → S.card ≤ k →
    degG k X st.g S < cap X.card W B τ S.card
  hg_nonneg : ∀ f, 0 ≤ st.g f
  hg_supp : ∀ f ∈ X.powersetCard k, 0 < st.g f → ∃ u ∈ st.T, u ∉ f ∧ insert u f ∈ E
  hg_deg : ∀ S : Finset β, 1 ≤ S.card → S.card ≤ k →
    degG k X st.g S ≤ (B + c) * τ ^ S.card * W / (X.card : ℝ)
  hT_wt : (st.T.card : ℝ) * (W / (X.card : ℝ)) ≤ wtG k X st.g
  hloss : wt w (E \ st.A) ≤ wt w (badD E st.D) + wtG k X st.g + wt w (badS k X E W B τ st.g)

private lemma init_goodState {β : Type} [DecidableEq β] {k : ℕ} {X : Finset β} (hX : X.Nonempty)
    {E : Finset (Finset β)} {w : Finset β → ℝ} {W B c τ : ℝ} (Q : Finset β)
    (hWpos : 0 < W) (hB : 0 < B) (hc : 0 < c) (hτ0 : 0 < τ)
    (hw_nonneg : ∀ e ∈ E, 0 ≤ w e) :
    GoodState k X E w W B c τ Q ⟨E, ∅, ∅, fun _ => 0⟩ := by
  have hXpos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hX
  refine ⟨subset_rfl, Finset.empty_subset Q, Finset.empty_subset X, Finset.empty_subset X,
    Finset.disjoint_empty_left Q, by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ S _ _ _
    simp only [degG, Finset.sum_const_zero, cap]
    positivity
  · intro _; exact le_rfl
  · intro _ _ h; exact absurd h (lt_irrefl 0)
  · intro S _ _
    simp only [degG, Finset.sum_const_zero]
    positivity
  · simp [wtG]
  · rw [Finset.sdiff_self]
    have h1 : 0 ≤ wt w (badD E ∅) := wt_nonneg (fun e he => hw_nonneg e (Finset.mem_filter.mp he).1)
    have h2 : 0 ≤ wt w (badS k X E W B τ (fun _ => 0)) :=
      wt_nonneg (fun e he => hw_nonneg e (Finset.mem_filter.mp he).1)
    rw [show wt w ∅ = 0 from Finset.sum_empty, show wtG k X (fun _ => 0) = 0 from Finset.sum_const_zero]
    linarith

private lemma step_preserves {β : Type} [DecidableEq β] {k : ℕ} {X : Finset β} (hX : X.Nonempty)
    {E : Finset (Finset β)} {w : Finset β → ℝ} {W B c τ : ℝ} {Q : Finset β} {st : ScytheState β}
    (hk : 1 ≤ k) (hWpos : 0 < W)
    (hE_unif : ∀ e ∈ E, e ⊆ X ∧ e.card = k + 1)
    (hw_pos : ∀ e ∈ E, 0 < w e)
    (hdeg : ∀ S : Finset β, 1 ≤ S.card → S.card ≤ k + 1 →
      deg w E S ≤ c * τ ^ (S.card - 1) * W / (X.card : ℝ))
    (hst : GoodState k X E w W B c τ Q st)
    (hwt : W / 2 < wt w st.A) :
    GoodState k X E w W B c τ Q (step k X hX w W B τ Q st) ∧
      (step k X hX w W B τ Q st).A.card < st.A.card := by
  have hXpos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hX
  have hA_unif : ∀ e ∈ st.A, e ⊆ X ∧ e.card = k + 1 := fun e he => hE_unif e (hst.hA_sub he)
  have hw_nonneg : ∀ e ∈ E, 0 ≤ w e := fun e he => (hw_pos e he).le
  set u := pickMax X hX w st.A with hu_def
  have huX : u ∈ X := pickMax_mem X hX w st.A
  have hdeg_u : W / (X.card : ℝ) < deg w st.A {u} := by
    have hge := deg_pickMax_ge hX (w := w) hA_unif
    have hk2 : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k + 1 by omega)
    have hnum : W < ((k + 1 : ℕ) : ℝ) * wt w st.A := by
      have hwt_pos : 0 < wt w st.A := by linarith
      calc
        W < 2 * wt w st.A := by linarith
        _ ≤ ((k + 1 : ℕ) : ℝ) * wt w st.A := mul_le_mul_of_nonneg_right hk2 hwt_pos.le
    have hdiv : W / (X.card : ℝ) < ((k + 1 : ℕ) : ℝ) * wt w st.A / (X.card : ℝ) :=
      div_lt_div_of_pos_right hnum hXpos
    exact hdiv.trans_le hge
  have hdeg_u_pos : 0 < deg w st.A {u} := lt_trans (div_pos hWpos hXpos) hdeg_u
  have hex_e : ∃ e ∈ st.A, u ∈ e := by
    by_contra hnone
    push Not at hnone
    have hemp : st.A.filter (fun e => ({u} : Finset β) ⊆ e) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨heA, hue⟩ := Finset.mem_filter.mp he
      exact hnone e heA (Finset.singleton_subset_iff.mp hue)
    have h0 : deg w st.A {u} = 0 := by rw [deg, hemp, Finset.sum_empty]
    linarith
  obtain ⟨e₀, he₀A, hue₀⟩ := hex_e
  have huT : u ∉ st.T := fun h => hst.hA_avoid_T e₀ he₀A u h hue₀
  have hssub : st.A.filter (fun e => u ∉ e) ⊂ st.A := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
    have hmem : e₀ ∈ st.A.filter (fun e => u ∉ e) := heq.symm ▸ he₀A
    exact (Finset.mem_filter.mp hmem).2 hue₀
  have hcard_lt : (st.A.filter (fun e => u ∉ e)).card < st.A.card := Finset.card_lt_card hssub
  dsimp only [step]
  rw [← hu_def]
  split_ifs with huQ
  · set g' := linkAdd w st.A u st.g with hg'_def
    set A' := st.A.filter (fun e => u ∉ e ∧ ∀ S ∈ e.powerset, 1 ≤ S.card → S.card ≤ k →
      degG k X g' S < cap X.card W B τ S.card) with hA'_def
    have hA'sub_fil : A' ⊆ st.A.filter (fun e => u ∉ e) := fun e he => by
      obtain ⟨heA, hue, _⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨heA, hue⟩
    have hA'sub_A : A' ⊆ st.A := hA'sub_fil.trans (Finset.filter_subset _ _)
    have hA'sub_E : A' ⊆ E := hA'sub_A.trans hst.hA_sub
    have hA'card : A'.card < st.A.card :=
      (Finset.card_le_card hA'sub_fil).trans_lt hcard_lt
    have hg_le : ∀ f, st.g f ≤ g' f := by
      intro f
      simp only [hg'_def, linkAdd]
      split_ifs with h
      · linarith [hw_nonneg (insert u f) (hst.hA_sub h.2)]
      · linarith
    have hdegG_le : ∀ S, degG k X st.g S ≤ degG k X g' S := fun S =>
      Finset.sum_le_sum (fun f _ => hg_le f)
    have hbadS_sub : badS k X E W B τ st.g ⊆ badS k X E W B τ g' := by
      intro e he
      obtain ⟨heE, S, hSe, hS1, hSk, hcap⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨heE, S, hSe, hS1, hSk, hcap.trans (hdegG_le S)⟩
    have hwtG' : wtG k X g' = wtG k X st.g + deg w st.A {u} :=
      sum_linkAdd_total hA_unif
    refine ⟨?_, hA'card⟩
    refine ⟨hA'sub_E, Finset.insert_subset huQ hst.hT_Q, Finset.insert_subset huX hst.hT_X,
      hst.hD_X, hst.hD_disj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he v hv
      rcases Finset.mem_insert.mp hv with rfl | hvT
      · exact (Finset.mem_filter.mp he).2.1
      · exact hst.hA_avoid_T e (hA'sub_A he) v hvT
    · intro e he v hv
      exact hst.hA_avoid_D e (hA'sub_A he) v hv
    · intro e he S hSe hS1 hSk
      exact (Finset.mem_filter.mp he).2.2 S hSe hS1 hSk
    · intro f
      exact (hst.hg_nonneg f).trans (hg_le f)
    · intro f hf hpos
      by_cases h0 : 0 < st.g f
      · obtain ⟨v, hvT, hvf, hvE⟩ := hst.hg_supp f hf h0
        exact ⟨v, Finset.mem_insert_of_mem hvT, hvf, hvE⟩
      · have hgeq : st.g f = 0 := le_antisymm (not_lt.mp h0) (hst.hg_nonneg f)
        simp only [hg'_def, linkAdd, hgeq, zero_add] at hpos
        split_ifs at hpos with h
        · exact ⟨u, Finset.mem_insert_self u st.T, h.1, hst.hA_sub h.2⟩
        · exact absurd hpos (lt_irrefl 0)
    · intro S hS1 hSk
      by_cases huS : u ∈ S
      · rw [sum_linkAdd_filter_mem huS]
        exact hst.hg_deg S hS1 hSk
      · rw [sum_linkAdd_filter_notMem hA_unif huS]
        by_cases hsat : cap X.card W B τ S.card ≤ degG k X st.g S
        · have hzero : deg w st.A (insert u S) = 0 := by
            have hemp : st.A.filter (fun e => insert u S ⊆ e) = ∅ := by
              apply Finset.eq_empty_iff_forall_notMem.mpr
              intro e he
              obtain ⟨heA, huSe⟩ := Finset.mem_filter.mp he
              have hSe : S ⊆ e := (Finset.insert_subset_iff.mp huSe).2
              have hlt := hst.hA_unsat e heA S (Finset.mem_powerset.mpr hSe) hS1 hSk
              linarith
            simp [deg, hemp]
          rw [hzero, add_zero]
          exact hst.hg_deg S hS1 hSk
        · have hlt : degG k X st.g S < cap X.card W B τ S.card := not_le.mp hsat
          have hcard_ins : (insert u S).card = S.card + 1 := Finset.card_insert_of_notMem huS
          have hdeg_ins : deg w st.A (insert u S) ≤ c * τ ^ S.card * W / (X.card : ℝ) := by
            have hmono : deg w st.A (insert u S) ≤ deg w E (insert u S) :=
              wt_mono (fun e he => Finset.mem_filter.mpr
                ⟨hst.hA_sub (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩)
                (fun e he => hw_nonneg e (Finset.mem_filter.mp he).1)
            have hE_ins := hdeg (insert u S) (by omega) (by omega)
            rw [hcard_ins, Nat.add_sub_cancel] at hE_ins
            exact hmono.trans hE_ins
          have hrew : B * τ ^ S.card * W / (X.card : ℝ) + c * τ ^ S.card * W / (X.card : ℝ) =
              (B + c) * τ ^ S.card * W / (X.card : ℝ) := by ring
          unfold cap at hlt
          linarith
    · rw [Finset.card_insert_of_notMem huT, Nat.cast_add, Nat.cast_one, add_mul, one_mul, hwtG']
      linarith [hst.hT_wt, hdeg_u]
    · have hpart : E \ A' = (E \ st.A) ∪ (st.A \ A') := by
        ext e
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · intro ⟨heE, heA'⟩
          by_cases heA : e ∈ st.A
          · exact Or.inr ⟨heA, heA'⟩
          · exact Or.inl ⟨heE, heA⟩
        · rintro (⟨heE, heA⟩ | ⟨heA, heA'⟩)
          · exact ⟨heE, fun h => heA (hA'sub_A h)⟩
          · exact ⟨hst.hA_sub heA, heA'⟩
      have hdisj_part : Disjoint (E \ st.A) (st.A \ A') :=
        Finset.disjoint_left.mpr fun e he1 he2 =>
          (Finset.mem_sdiff.mp he1).2 (Finset.mem_sdiff.mp he2).1
      have hwt_part : wt w (E \ A') = wt w (E \ st.A) + wt w (st.A \ A') := by
        rw [wt, hpart, Finset.sum_union hdisj_part]; rfl
      have hsub_rem : st.A \ A' ⊆
          (st.A.filter (fun e => ({u} : Finset β) ⊆ e)) ∪
            (badS k X E W B τ g' \ badS k X E W B τ st.g) := by
        intro e he
        obtain ⟨heA, heA'⟩ := Finset.mem_sdiff.mp he
        by_cases hue : u ∈ e
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨heA, Finset.singleton_subset_iff.mpr hue⟩)
        · apply Finset.mem_union_right
          refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
          · have hnot : ¬ ∀ S ∈ e.powerset, 1 ≤ S.card → S.card ≤ k →
                degG k X g' S < cap X.card W B τ S.card := by
              intro hall
              exact heA' (Finset.mem_filter.mpr ⟨heA, hue, hall⟩)
            push_neg at hnot
            obtain ⟨S, hSe, hS1, hSk, hcap⟩ := hnot
            exact Finset.mem_filter.mpr ⟨hst.hA_sub heA, S, hSe, hS1, hSk, hcap⟩
          · intro hmem
            obtain ⟨_, S, hSe, hS1, hSk, hcap⟩ := Finset.mem_filter.mp hmem
            have hlt := hst.hA_unsat e heA S hSe hS1 hSk
            linarith
      have hwt_rem : wt w (st.A \ A') ≤
          deg w st.A {u} + wt w (badS k X E W B τ g' \ badS k X E W B τ st.g) := by
        have h1 := wt_mono hsub_rem (fun e he => by
          rcases Finset.mem_union.mp he with h1 | h2
          · exact hw_nonneg e (hst.hA_sub (Finset.mem_filter.mp h1).1)
          · exact hw_nonneg e (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).1)
        have h2 := wt_union_le (w := w)
          (A := st.A.filter (fun e => ({u} : Finset β) ⊆ e))
          (B := badS k X E W B τ g' \ badS k X E W B τ st.g) (fun e he => by
            rcases Finset.mem_union.mp he with h1 | h2
            · exact hw_nonneg e (hst.hA_sub (Finset.mem_filter.mp h1).1)
            · exact hw_nonneg e (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).1)
        exact h1.trans h2
      have hbadS_add : wt w (badS k X E W B τ g' \ badS k X E W B τ st.g) +
          wt w (badS k X E W B τ st.g) = wt w (badS k X E W B τ g') :=
        wt_sdiff_add hbadS_sub
      linarith [hst.hloss]
  · set A' := st.A.filter (fun e => u ∉ e) with hA'_def
    have hA'sub_A : A' ⊆ st.A := Finset.filter_subset _ _
    have hA'sub_E : A' ⊆ E := hA'sub_A.trans hst.hA_sub
    refine ⟨?_, hcard_lt⟩
    refine ⟨hA'sub_E, hst.hT_Q, hst.hT_X, Finset.insert_subset huX hst.hD_X,
      Finset.disjoint_insert_left.mpr ⟨huQ, hst.hD_disj⟩, ?_, ?_, ?_,
      hst.hg_nonneg, hst.hg_supp, hst.hg_deg, hst.hT_wt, ?_⟩
    · intro e he v hv
      exact hst.hA_avoid_T e (hA'sub_A he) v hv
    · intro e he v hv
      rcases Finset.mem_insert.mp hv with rfl | hvD
      · exact (Finset.mem_filter.mp he).2
      · exact hst.hA_avoid_D e (hA'sub_A he) v hvD
    · intro e he S hSe hS1 hSk
      exact hst.hA_unsat e (hA'sub_A he) S hSe hS1 hSk
    · have hpart : E \ A' = (E \ st.A) ∪ (st.A \ A') := by
        ext e
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · intro ⟨heE, heA'⟩
          by_cases heA : e ∈ st.A
          · exact Or.inr ⟨heA, heA'⟩
          · exact Or.inl ⟨heE, heA⟩
        · rintro (⟨heE, heA⟩ | ⟨heA, heA'⟩)
          · exact ⟨heE, fun h => heA (hA'sub_A h)⟩
          · exact ⟨hst.hA_sub heA, heA'⟩
      have hdisj_part : Disjoint (E \ st.A) (st.A \ A') :=
        Finset.disjoint_left.mpr fun e he1 he2 =>
          (Finset.mem_sdiff.mp he1).2 (Finset.mem_sdiff.mp he2).1
      have hwt_part : wt w (E \ A') = wt w (E \ st.A) + wt w (st.A \ A') := by
        rw [wt, hpart, Finset.sum_union hdisj_part]; rfl
      have hbadD_sub : badD E st.D ⊆ badD E (insert u st.D) := by
        intro e he
        obtain ⟨heE, v, hvD, hve⟩ := Finset.mem_filter.mp he
        exact Finset.mem_filter.mpr ⟨heE, v, Finset.mem_insert_of_mem hvD, hve⟩
      have hrem_sub : st.A \ A' ⊆ badD E (insert u st.D) \ badD E st.D := by
        intro e he
        obtain ⟨heA, heA'⟩ := Finset.mem_sdiff.mp he
        have hue : u ∈ e := by
          by_contra hnu
          exact heA' (Finset.mem_filter.mpr ⟨heA, hnu⟩)
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
          ⟨hst.hA_sub heA, u, Finset.mem_insert_self u st.D, hue⟩, ?_⟩
        intro hmem
        obtain ⟨_, v, hvD, hve⟩ := Finset.mem_filter.mp hmem
        exact hst.hA_avoid_D e heA v hvD hve
      have hwt_rem : wt w (st.A \ A') ≤ wt w (badD E (insert u st.D) \ badD E st.D) :=
        wt_mono hrem_sub (fun e he => hw_nonneg e (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1)
      have hbadD_add : wt w (badD E (insert u st.D) \ badD E st.D) + wt w (badD E st.D) =
          wt w (badD E (insert u st.D)) :=
        wt_sdiff_add hbadD_sub
      linarith [hst.hloss]

private lemma scythe_preserves {β : Type} [DecidableEq β] {k : ℕ} {X : Finset β} (hX : X.Nonempty)
    {E : Finset (Finset β)} {w : Finset β → ℝ} {W B c τ : ℝ} {Q : Finset β}
    (hk : 1 ≤ k) (hWpos : 0 < W)
    (hE_unif : ∀ e ∈ E, e ⊆ X ∧ e.card = k + 1)
    (hw_pos : ∀ e ∈ E, 0 < w e)
    (hdeg : ∀ S : Finset β, 1 ≤ S.card → S.card ≤ k + 1 →
      deg w E S ≤ c * τ ^ (S.card - 1) * W / (X.card : ℝ)) :
    ∀ (m : ℕ) (st : ScytheState β),
      GoodState k X E w W B c τ Q st → st.A.card ≤ m →
      GoodState k X E w W B c τ Q (scythe k X hX w W B τ Q m st) ∧
        wt w (scythe k X hX w W B τ Q m st).A ≤ W / 2
  | 0, st, hst, hcard => by
    have hA0 : st.A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    refine ⟨hst, ?_⟩
    simp only [scythe, wt, hA0, Finset.sum_empty]
    linarith
  | m + 1, st, hst, hcard => by
    dsimp only [scythe]
    split_ifs with hwt
    · obtain ⟨hst', hlt⟩ := step_preserves hX hk hWpos hE_unif hw_pos hdeg hst hwt
      exact scythe_preserves hX hk hWpos hE_unif hw_pos hdeg m _ hst' (by omega)
    · exact ⟨hst, not_lt.mp hwt⟩

private lemma wt_badD_le {β : Type} [DecidableEq β] {X : Finset β} {E : Finset (Finset β)}
    {w : Finset β → ℝ} {W c : ℝ} {D : Finset β}
    (hw_nonneg : ∀ e ∈ E, 0 ≤ w e)
    (hdeg1 : ∀ v ∈ D, deg w E {v} ≤ c * W / (X.card : ℝ)) :
    wt w (badD E D) ≤ (D.card : ℝ) * (c * W / (X.card : ℝ)) := by
  have hsub : badD E D ⊆ D.biUnion (fun v => E.filter (fun e => ({v} : Finset β) ⊆ e)) := by
    intro e he
    obtain ⟨heE, v, hvD, hve⟩ := Finset.mem_filter.mp he
    exact Finset.mem_biUnion.mpr ⟨v, hvD,
      Finset.mem_filter.mpr ⟨heE, Finset.singleton_subset_iff.mpr hve⟩⟩
  calc
    wt w (badD E D) ≤ wt w (D.biUnion (fun v => E.filter (fun e => ({v} : Finset β) ⊆ e))) :=
      wt_mono hsub (fun e he => by
        obtain ⟨_, _, hev⟩ := Finset.mem_biUnion.mp he
        exact hw_nonneg e (Finset.mem_filter.mp hev).1)
    _ ≤ ∑ v ∈ D, deg w E {v} :=
      wt_biUnion_le D (fun v => E.filter (fun e => ({v} : Finset β) ⊆ e))
        (fun _ _ e he => hw_nonneg e (Finset.mem_filter.mp he).1)
    _ ≤ ∑ _v ∈ D, (c * W / (X.card : ℝ)) := Finset.sum_le_sum hdeg1
    _ = (D.card : ℝ) * (c * W / (X.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma wt_badS_le {β : Type} [DecidableEq β] {k : ℕ} {X : Finset β} (hX : X.Nonempty)
    {E : Finset (Finset β)} {w : Finset β → ℝ} {W c τ : ℝ} {g : Finset β → ℝ}
    (hWpos : 0 < W) (hc : 0 < c) (hτ0 : 0 < τ)
    (hE_unif : ∀ e ∈ E, e ⊆ X ∧ e.card = k + 1)
    (hw_nonneg : ∀ e ∈ E, 0 ≤ w e)
    (hg_nonneg : ∀ f, 0 ≤ g f)
    (hdeg : ∀ S : Finset β, 1 ≤ S.card → S.card ≤ k + 1 →
      deg w E S ≤ c * τ ^ (S.card - 1) * W / (X.card : ℝ)) :
    wt w (badS k X E W ((2 : ℝ) ^ (k + 1) * c) τ g) ≤ wtG k X g / τ := by
  set B : ℝ := (2 : ℝ) ^ (k + 1) * c with hB_def
  have hBpos : 0 < B := by positivity
  have hXpos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hX
  let Sat (ℓ : ℕ) : Finset (Finset β) :=
    (X.powersetCard ℓ).filter (fun S => cap X.card W B τ ℓ ≤ degG k X g S)
  have hsub : badS k X E W B τ g ⊆
      (Finset.Icc 1 k).biUnion (fun ℓ => (Sat ℓ).biUnion (fun S => E.filter (fun e => S ⊆ e))) := by
    intro e he
    obtain ⟨heE, S, hSe, hS1, hSk, hcap⟩ := Finset.mem_filter.mp he
    refine Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_Icc.mpr ⟨hS1, hSk⟩, ?_⟩
    have hSX : S ∈ X.powersetCard S.card :=
      Finset.mem_powersetCard.mpr ⟨(Finset.mem_powerset.mp hSe).trans (hE_unif e heE).1, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨hSX, hcap⟩,
      Finset.mem_filter.mpr ⟨heE, Finset.mem_powerset.mp hSe⟩⟩
  have hlevel : ∀ ℓ ∈ Finset.Icc 1 k,
      wt w ((Sat ℓ).biUnion (fun S => E.filter (fun e => S ⊆ e))) ≤
        ((k.choose ℓ : ℕ) : ℝ) * wtG k X g * (c / (B * τ)) := by
    intro ℓ hℓ
    obtain ⟨hℓ1, hℓk⟩ := Finset.mem_Icc.mp hℓ
    have hcap_le : ((Sat ℓ).card : ℝ) * cap X.card W B τ ℓ ≤
        ((k.choose ℓ : ℕ) : ℝ) * wtG k X g := by
      calc
        ((Sat ℓ).card : ℝ) * cap X.card W B τ ℓ
            = ∑ _S ∈ Sat ℓ, cap X.card W B τ ℓ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ S ∈ Sat ℓ, degG k X g S :=
          Finset.sum_le_sum (fun S hS => (Finset.mem_filter.mp hS).2)
        _ ≤ ∑ S ∈ X.powersetCard ℓ, degG k X g S :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Finset.sum_nonneg (fun f _ => hg_nonneg f))
        _ = ((k.choose ℓ : ℕ) : ℝ) * wtG k X g :=
          sum_deg_powersetCard (A := X.powersetCard k) (w := g)
            (fun f hf => Finset.mem_powersetCard.mp hf)
    have hpow : τ ^ ℓ = τ ^ (ℓ - 1) * τ :=
      (by rw [← pow_succ, Nat.sub_add_cancel hℓ1] : τ ^ (ℓ - 1) * τ = τ ^ ℓ).symm
    have hfactor : c * τ ^ (ℓ - 1) * W / (X.card : ℝ) =
        cap X.card W B τ ℓ * (c / (B * τ)) := by
      unfold cap
      rw [hpow]
      field_simp
    calc
      wt w ((Sat ℓ).biUnion (fun S => E.filter (fun e => S ⊆ e)))
          ≤ ∑ S ∈ Sat ℓ, deg w E S :=
            wt_biUnion_le (Sat ℓ) (fun S => E.filter (fun e => S ⊆ e))
              (fun _ _ e he => hw_nonneg e (Finset.mem_filter.mp he).1)
      _ ≤ ∑ _S ∈ Sat ℓ, (c * τ ^ (ℓ - 1) * W / (X.card : ℝ)) := by
            apply Finset.sum_le_sum
            intro S hS
            have hScard : S.card = ℓ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
            simpa only [hScard] using hdeg S (by omega) (by omega)
      _ = ((Sat ℓ).card : ℝ) * (c * τ ^ (ℓ - 1) * W / (X.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = (((Sat ℓ).card : ℝ) * cap X.card W B τ ℓ) * (c / (B * τ)) := by
            rw [hfactor]; ring
      _ ≤ (((k.choose ℓ : ℕ) : ℝ) * wtG k X g) * (c / (B * τ)) :=
            mul_le_mul_of_nonneg_right hcap_le (by positivity)
  have hsum_choose : ∑ ℓ ∈ Finset.Icc 1 k, ((k.choose ℓ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    have hsub_rng : Finset.Icc 1 k ⊆ Finset.range (k + 1) := fun ℓ hℓ =>
      Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hℓ).2; omega)
    calc
      ∑ ℓ ∈ Finset.Icc 1 k, ((k.choose ℓ : ℕ) : ℝ)
          ≤ ∑ ℓ ∈ Finset.range (k + 1), ((k.choose ℓ : ℕ) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_rng (fun _ _ _ => Nat.cast_nonneg _)
      _ = (2 : ℝ) ^ k := by
            rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hwtG_nonneg : 0 ≤ wtG k X g := Finset.sum_nonneg (fun f _ => hg_nonneg f)
  calc
    wt w (badS k X E W B τ g)
        ≤ wt w ((Finset.Icc 1 k).biUnion
            (fun ℓ => (Sat ℓ).biUnion (fun S => E.filter (fun e => S ⊆ e)))) :=
          wt_mono hsub (fun e he => by
            obtain ⟨_, _, he1⟩ := Finset.mem_biUnion.mp he
            obtain ⟨_, _, he2⟩ := Finset.mem_biUnion.mp he1
            exact hw_nonneg e (Finset.mem_filter.mp he2).1)
    _ ≤ ∑ ℓ ∈ Finset.Icc 1 k, wt w ((Sat ℓ).biUnion (fun S => E.filter (fun e => S ⊆ e))) :=
          wt_biUnion_le (Finset.Icc 1 k) _ (fun _ _ e he => by
            obtain ⟨_, _, he2⟩ := Finset.mem_biUnion.mp he
            exact hw_nonneg e (Finset.mem_filter.mp he2).1)
    _ ≤ ∑ ℓ ∈ Finset.Icc 1 k, ((k.choose ℓ : ℕ) : ℝ) * wtG k X g * (c / (B * τ)) :=
          Finset.sum_le_sum hlevel
    _ = (∑ ℓ ∈ Finset.Icc 1 k, ((k.choose ℓ : ℕ) : ℝ)) * (wtG k X g * (c / (B * τ))) := by
          simp_rw [mul_assoc]
          rw [← Finset.sum_mul]
    _ ≤ (2 : ℝ) ^ (k + 1) * (wtG k X g * (c / (B * τ))) :=
          mul_le_mul_of_nonneg_right hsum_choose (by positivity)
    _ = wtG k X g / τ := by
          rw [hB_def]
          field_simp

private lemma card_T_le {β : Type} [DecidableEq β] {k : ℕ} {X : Finset β} (hX : X.Nonempty)
    {W B c τ : ℝ} {T : Finset β} {g : Finset β → ℝ}
    (hk : 1 ≤ k) (hWpos : 0 < W)
    (hg_deg1 : ∀ v ∈ X, degG k X g {v} ≤ (B + c) * τ * W / (X.card : ℝ))
    (hT_wt : (T.card : ℝ) * (W / (X.card : ℝ)) ≤ wtG k X g) :
    (T.card : ℝ) ≤ ((B + c) / (k : ℝ)) * τ * (X.card : ℝ) := by
  have hXpos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hX
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hwt_le : (k : ℝ) * wtG k X g ≤ (B + c) * τ * W := by
    calc
      (k : ℝ) * wtG k X g = ∑ v ∈ X, degG k X g {v} :=
        (sum_deg_singleton (A := X.powersetCard k) (w := g)
          (fun f hf => Finset.mem_powersetCard.mp hf)).symm
      _ ≤ ∑ _v ∈ X, ((B + c) * τ * W / (X.card : ℝ)) := Finset.sum_le_sum hg_deg1
      _ = (X.card : ℝ) * ((B + c) * τ * W / (X.card : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ = (B + c) * τ * W := by field_simp
  have h1 : (T.card : ℝ) * (W / (X.card : ℝ)) ≤ ((B + c) / (k : ℝ)) * τ * W := by
    have hwt' : wtG k X g ≤ ((B + c) / (k : ℝ)) * τ * W := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hkpos, mul_comm]
      exact hwt_le
    exact hT_wt.trans hwt'
  have h2 : (T.card : ℝ) * W ≤ ((B + c) / (k : ℝ)) * τ * (X.card : ℝ) * W := by
    have hmul := mul_le_mul_of_nonneg_right h1 hXpos.le
    have hl : (T.card : ℝ) * (W / (X.card : ℝ)) * (X.card : ℝ) = (T.card : ℝ) * W := by
      field_simp
    have hr : ((B + c) / (k : ℝ)) * τ * W * (X.card : ℝ) =
        ((B + c) / (k : ℝ)) * τ * (X.card : ℝ) * W := by ring
    linarith
  exact le_of_mul_le_mul_right h2 hWpos

/-- Weighted hypergraph container lemma for all uniformities `k ≥ 1`. -/
private theorem weighted_container :
    ∀ (k : ℕ), 1 ≤ k → ∀ (c : ℝ), 0 < c → ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (β : Type) [DecidableEq β] (X : Finset β) (E : Finset (Finset β))
        (w : Finset β → ℝ) (τ : ℝ),
        E.Nonempty → (∀ e ∈ E, e ⊆ X ∧ e.card = k) → (∀ e ∈ E, 0 < w e) →
        0 < τ → τ < 1 →
        (∀ S : Finset β, 1 ≤ S.card → S.card ≤ k →
          deg w E S ≤ c * τ ^ (S.card - 1) * wt w E / (X.card : ℝ)) →
        ∃ f : Finset β → Finset β,
          (∀ T, f T ⊆ X ∧ ((f T).card : ℝ) ≤ (1 - δ) * (X.card : ℝ)) ∧
          ∀ I ⊆ X, (∀ e ∈ E, ¬ e ⊆ I) →
            ∃ T ⊆ I, (T.card : ℝ) ≤ C * τ * (X.card : ℝ) ∧ I ⊆ f T := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro hk1 c hc
    by_cases hk0 : k = 0
    · subst hk0
      exact weighted_container_one c hc
    have hk : 1 ≤ k := by omega
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    set B : ℝ := (2 : ℝ) ^ (k + 1) * c with hB_def
    have hBpos : 0 < B := by positivity
    set c' : ℝ := 8 * (B + c) with hc'_def
    have hc'pos : 0 < c' := by positivity
    obtain ⟨δ', C', hδ'pos, hC'pos, hIH⟩ := ih hk c' hc'pos
    set C₁ : ℝ := (B + c) / (k : ℝ) with hC₁_def
    have hC₁pos : 0 < C₁ := by positivity
    set τ₀ : ℝ := δ' / (2 * C₁) with hτ₀_def
    have hτ₀pos : 0 < τ₀ := by positivity
    set δ : ℝ := min (1 / (4 * c)) (min (δ' / 2) (1 / 2)) with hδ_def
    have hδpos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
    have hδ_4c : δ ≤ 1 / (4 * c) := min_le_left _ _
    have hδ_c : δ ≤ 1 / c := hδ_4c.trans (by
      rw [div_le_div_iff₀ (by positivity) hc]
      linarith)
    have hδ_half : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hδ_δ' : δ ≤ δ' / 2 := (min_le_right _ _).trans (min_le_left _ _)
    set C : ℝ := max (C₁ + C') (1 / τ₀) with hC_def
    have hCpos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    refine ⟨δ, C, hδpos, hCpos, ?_⟩
    intro β _ X E w τ hE_ne hE_unif hw_pos hτ0 hτ1 hdeg
    set W : ℝ := wt w E with hW_def
    have hWpos : 0 < W := Finset.sum_pos hw_pos hE_ne
    have hX : X.Nonempty := by
      obtain ⟨e₀, he₀⟩ := hE_ne
      obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by rw [(hE_unif e₀ he₀).2]; omega)
      exact ⟨v₀, (hE_unif e₀ he₀).1 hv₀⟩
    have hXpos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hX
    have hw_nonneg : ∀ e ∈ E, 0 ≤ w e := fun e he => (hw_pos e he).le
    have hdeg1 : ∀ v ∈ X, deg w E {v} ≤ c * W / (X.card : ℝ) := by
      intro v _
      have hc1 : ({v} : Finset β).card = 1 := Finset.card_singleton v
      simpa only [hc1, Nat.sub_self, pow_zero, mul_one] using
        hdeg {v} (by omega) (by omega)
    -- Case 1: `τ ≥ τ₀`, use `T = I` directly.
    by_cases hτ_big : τ₀ ≤ τ
    · let f : Finset β → Finset β := fun T =>
        if T ⊆ X ∧ (T.card : ℝ) ≤ (1 - δ) * (X.card : ℝ) then T else ∅
      refine ⟨f, ?_, ?_⟩
      · intro T
        dsimp only [f]
        split_ifs with h
        · exact h
        · refine ⟨Finset.empty_subset X, ?_⟩
          simp only [Finset.card_empty, Nat.cast_zero]
          exact mul_nonneg (by linarith [hδ_half]) hXpos.le
      · intro I hIX hind
        have hIcard : (I.card : ℝ) ≤ (1 - δ) * (X.card : ℝ) := by
          have h1 := indep_card_le (by omega) hc hE_ne hE_unif hw_pos
            (fun v hv => by rw [← hW_def]; exact hdeg1 v hv) hIX hind
          exact h1.trans (mul_le_mul_of_nonneg_right (by linarith [hδ_c]) hXpos.le)
        refine ⟨I, subset_rfl, ?_, ?_⟩
        · have hI_X : (I.card : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast Finset.card_le_card hIX
          have h1 : (1 : ℝ) ≤ (1 / τ₀) * τ := by
            rw [one_div, inv_mul_eq_div, one_le_div hτ₀pos]
            exact hτ_big
          have h2 : (1 / τ₀) * τ ≤ C * τ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hτ0.le
          exact hI_X.trans (le_mul_of_one_le_left hXpos.le (h1.trans h2))
        · dsimp only [f]
          rw [if_pos ⟨hIX, hIcard⟩]
    -- Case 2: `τ < τ₀`, run the deterministic scythe algorithm and recurse on `g`.
    have hτ_small : τ < τ₀ := not_le.mp hτ_big
    have hC₁τ : C₁ * τ ≤ δ' / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hτ_small.le hC₁pos.le
      have hrew : C₁ * τ₀ = δ' / 2 := by rw [hτ₀_def]; field_simp
      linarith
    have hIH_of_g : ∀ (g : Finset β → ℝ),
        (∀ f, 0 ≤ g f) →
        (∀ S : Finset β, 1 ≤ S.card → S.card ≤ k →
          degG k X g S ≤ (B + c) * τ ^ S.card * W / (X.card : ℝ)) →
        (1 / 8) * τ * W < wtG k X g →
        ∃ fg : Finset β → Finset β,
          (∀ T, fg T ⊆ X ∧ ((fg T).card : ℝ) ≤ (1 - δ') * (X.card : ℝ)) ∧
          ∀ I ⊆ X, (∀ f ∈ (X.powersetCard k).filter (fun f => 0 < g f), ¬ f ⊆ I) →
            ∃ T ⊆ I, (T.card : ℝ) ≤ C' * τ * (X.card : ℝ) ∧ I ⊆ fg T := by
      intro g hg_nn hg_deg hgt
      let Eg := (X.powersetCard k).filter (fun f => 0 < g f)
      have hwt_pos : 0 < wtG k X g := lt_trans (by positivity) hgt
      have hEg_ne : Eg.Nonempty := by
        obtain ⟨f, hf, hgf⟩ :=
          (Finset.sum_pos_iff_of_nonneg (fun f _ => hg_nn f)).mp hwt_pos
        exact ⟨f, Finset.mem_filter.mpr ⟨hf, hgf⟩⟩
      have hEg_unif : ∀ f ∈ Eg, f ⊆ X ∧ f.card = k := fun f hf =>
        Finset.mem_powersetCard.mp (Finset.mem_filter.mp hf).1
      have hEg_pos : ∀ f ∈ Eg, 0 < g f := fun f hf => (Finset.mem_filter.mp hf).2
      have hwt_eq : wt g Eg = wtG k X g := by
        apply Finset.sum_subset_zero_on_sdiff (Finset.filter_subset _ _) _ (fun _ _ => rfl)
        intro f hf
        obtain ⟨hfX, hfEg⟩ := Finset.mem_sdiff.mp hf
        have hnot : ¬ 0 < g f := fun h => hfEg (Finset.mem_filter.mpr ⟨hfX, h⟩)
        exact le_antisymm (not_lt.mp hnot) (hg_nn f)
      have hdeg_eq : ∀ S : Finset β, deg g Eg S = degG k X g S := by
        intro S
        have hsub : Eg.filter (fun f => S ⊆ f) ⊆ (X.powersetCard k).filter (fun f => S ⊆ f) :=
          fun f hf => Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1, (Finset.mem_filter.mp hf).2⟩
        apply Finset.sum_subset_zero_on_sdiff hsub _ (fun _ _ => rfl)
        intro f hf
        obtain ⟨hf1, hf2⟩ := Finset.mem_sdiff.mp hf
        obtain ⟨hfX, hSf⟩ := Finset.mem_filter.mp hf1
        have hnot : ¬ 0 < g f := fun h =>
          hf2 (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hfX, h⟩, hSf⟩)
        exact le_antisymm (not_lt.mp hnot) (hg_nn f)
      have hEg_deg : ∀ S : Finset β, 1 ≤ S.card → S.card ≤ k →
          deg g Eg S ≤ c' * τ ^ (S.card - 1) * wt g Eg / (X.card : ℝ) := by
        intro S hS1 hSk
        rw [hdeg_eq S, hwt_eq]
        have h1 := hg_deg S hS1 hSk
        have hpow : τ ^ S.card = τ ^ (S.card - 1) * τ :=
          (by rw [← pow_succ, Nat.sub_add_cancel hS1] : τ ^ (S.card - 1) * τ = τ ^ S.card).symm
        have h2 : (B + c) * τ ^ S.card * W / (X.card : ℝ) =
            8 * (B + c) * τ ^ (S.card - 1) * ((1 / 8) * τ * W) / (X.card : ℝ) := by
          rw [hpow]; ring
        have h3 : 8 * (B + c) * τ ^ (S.card - 1) * ((1 / 8) * τ * W) / (X.card : ℝ) ≤
            8 * (B + c) * τ ^ (S.card - 1) * wtG k X g / (X.card : ℝ) := by
          apply div_le_div_of_nonneg_right _ hXpos.le
          exact mul_le_mul_of_nonneg_left hgt.le (by positivity)
        rw [hc'_def]
        rw [h2] at h1
        exact h1.trans h3
      exact hIH β X Eg g τ hEg_ne hEg_unif hEg_pos hτ0 hτ1 hEg_deg
    let chooseF (g : Finset β → ℝ) : Finset β → Finset β :=
      if h : (∀ f, 0 ≤ g f) ∧
          (∀ S : Finset β, 1 ≤ S.card → S.card ≤ k →
            degG k X g S ≤ (B + c) * τ ^ S.card * W / (X.card : ℝ)) ∧
          (1 / 8) * τ * W < wtG k X g then
        (hIH_of_g g h.1 h.2.1 h.2.2).choose
      else
        fun _ => ∅
    let st₀ : ScytheState β := ⟨E, ∅, ∅, fun _ => 0⟩
    let f : Finset β → Finset β := fun T =>
      let st := scythe k X hX w W B τ T E.card st₀
      if W / 4 ≤ (st.D.card : ℝ) * (c * W / (X.card : ℝ)) then
        X \ st.D
      else if (1 / 8) * τ * W < wtG k X st.g ∧ (st.T.card : ℝ) ≤ (δ' / 2) * (X.card : ℝ) then
        chooseF st.g (T \ st.T) ∪ st.T
      else
        ∅
    refine ⟨f, ?_, ?_⟩
    · intro T
      dsimp only [f]
      set st := scythe k X hX w W B τ T E.card st₀ with hst_def
      have hst : GoodState k X E w W B c τ T st :=
        (scythe_preserves hX hk hWpos hE_unif hw_pos hdeg E.card st₀
          (init_goodState hX T hWpos hBpos hc hτ0 hw_nonneg) le_rfl).1
      split_ifs with hD hG
      · refine ⟨Finset.sdiff_subset, ?_⟩
        have hDge : (X.card : ℝ) / (4 * c) ≤ (st.D.card : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          apply le_of_mul_le_mul_right _ hWpos
          have hmul := mul_le_mul_of_nonneg_right hD hXpos.le
          have hl : W / 4 * (X.card : ℝ) = (X.card : ℝ) * W / 4 := by ring
          have hr : (st.D.card : ℝ) * (c * W / (X.card : ℝ)) * (X.card : ℝ) =
              (st.D.card : ℝ) * c * W := by
            rw [mul_assoc, div_mul_cancel₀ _ hXpos.ne', ← mul_assoc]
          have hr2 : (st.D.card : ℝ) * (4 * c) * W = 4 * ((st.D.card : ℝ) * c * W) := by ring
          linarith
        have hsum : ((X \ st.D).card : ℝ) + (st.D.card : ℝ) = (X.card : ℝ) := by
          exact_mod_cast Finset.card_sdiff_add_card_eq_card hst.hD_X
        have hrew : (1 - 1 / (4 * c)) * (X.card : ℝ) = (X.card : ℝ) - (X.card : ℝ) / (4 * c) := by
          ring
        have h1 : ((X \ st.D).card : ℝ) ≤ (1 - 1 / (4 * c)) * (X.card : ℝ) := by linarith
        exact h1.trans (mul_le_mul_of_nonneg_right (by linarith [hδ_4c]) hXpos.le)
      · have hcond : (∀ f, 0 ≤ st.g f) ∧
            (∀ S : Finset β, 1 ≤ S.card → S.card ≤ k →
              degG k X st.g S ≤ (B + c) * τ ^ S.card * W / (X.card : ℝ)) ∧
            (1 / 8) * τ * W < wtG k X st.g := ⟨hst.hg_nonneg, hst.hg_deg, hG.1⟩
        have hspec := (hIH_of_g st.g hcond.1 hcond.2.1 hcond.2.2).choose_spec.1 (T \ st.T)
        have hch : chooseF st.g (T \ st.T) =
            (hIH_of_g st.g hcond.1 hcond.2.1 hcond.2.2).choose (T \ st.T) := by
          simp only [chooseF, dif_pos hcond]
        rw [hch]
        refine ⟨Finset.union_subset hspec.1 hst.hT_X, ?_⟩
        have hu : (((hIH_of_g st.g hcond.1 hcond.2.1 hcond.2.2).choose (T \ st.T) ∪ st.T).card : ℝ) ≤
            (((hIH_of_g st.g hcond.1 hcond.2.1 hcond.2.2).choose (T \ st.T)).card : ℝ) +
              (st.T.card : ℝ) := by
          exact_mod_cast Finset.card_union_le _ _
        have hcomb : (1 - δ') * (X.card : ℝ) + (δ' / 2) * (X.card : ℝ) =
            (1 - δ' / 2) * (X.card : ℝ) := by ring
        have h1 : (((hIH_of_g st.g hcond.1 hcond.2.1 hcond.2.2).choose (T \ st.T) ∪ st.T).card : ℝ) ≤
            (1 - δ' / 2) * (X.card : ℝ) := by linarith [hu, hspec.2, hG.2, hcomb]
        exact h1.trans (mul_le_mul_of_nonneg_right (by linarith [hδ_δ']) hXpos.le)
      · refine ⟨Finset.empty_subset X, ?_⟩
        simp only [Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg (by linarith [hδ_half]) hXpos.le
    · intro I hIX hind
      set st := scythe k X hX w W B τ I E.card st₀ with hst_def
      obtain ⟨hst, hwt_end⟩ := scythe_preserves hX hk hWpos hE_unif hw_pos hdeg E.card st₀
        (init_goodState hX I hWpos hBpos hc hτ0 hw_nonneg) le_rfl
      have hT_le : (st.T.card : ℝ) ≤ C₁ * τ * (X.card : ℝ) := by
        apply card_T_le hX hk hWpos _ hst.hT_wt
        intro v _
        have hc1 : ({v} : Finset β).card = 1 := Finset.card_singleton v
        simpa only [hc1, pow_one] using hst.hg_deg {v} (by omega) (by omega)
      have hbadD := wt_badD_le hw_nonneg (fun v hv => hdeg1 v (hst.hD_X hv))
      have hbadS := wt_badS_le hX hWpos hc hτ0 hE_unif hw_nonneg hst.hg_nonneg hdeg
      rw [← hB_def] at hbadS
      have hwtG_nn : 0 ≤ wtG k X st.g := Finset.sum_nonneg (fun f _ => hst.hg_nonneg f)
      have hwtG_div : wtG k X st.g ≤ wtG k X st.g / τ := by
        rw [le_div_iff₀ hτ0]
        exact mul_le_of_le_one_right hwtG_nn hτ1.le
      have hhalf : W / 2 ≤ wt w (E \ st.A) := by
        have hadd := wt_sdiff_add hst.hA_sub (w := w)
        rw [← hW_def] at hadd
        linarith
      have hcomb : W / 2 ≤ (st.D.card : ℝ) * (c * W / (X.card : ℝ)) + 2 * (wtG k X st.g / τ) := by
        linarith [hst.hloss, hbadD, hbadS, hwtG_div]
      by_cases hD : W / 4 ≤ (st.D.card : ℝ) * (c * W / (X.card : ℝ))
      · refine ⟨st.T, hst.hT_Q, ?_, ?_⟩
        · have hC₁_C : C₁ ≤ C := (by linarith : C₁ ≤ C₁ + C').trans (le_max_left _ _)
          exact hT_le.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC₁_C hτ0.le) hXpos.le)
        · have hrep : scythe k X hX w W B τ st.T E.card st₀ = st :=
            scythe_replay k X hX w W B τ I st.T E.card st₀ subset_rfl
              (hst.hD_disj.mono_right hst.hT_Q)
          dsimp only [f]
          rw [hrep, if_pos hD]
          intro v hvI
          exact Finset.mem_sdiff.mpr ⟨hIX hvI, fun hvD =>
            Finset.disjoint_left.mp hst.hD_disj hvD hvI⟩
      · have hgt : (1 / 8) * τ * W < wtG k X st.g := by
          have h1 : W / 4 < 2 * (wtG k X st.g / τ) := by linarith
          have h2 : W / 8 < wtG k X st.g / τ := by linarith
          have h3 := (lt_div_iff₀ hτ0).mp h2
          have heq : (1 / 8) * τ * W = W / 8 * τ := by ring
          linarith
        have hcond : (∀ f, 0 ≤ st.g f) ∧
            (∀ S : Finset β, 1 ≤ S.card → S.card ≤ k →
              degG k X st.g S ≤ (B + c) * τ ^ S.card * W / (X.card : ℝ)) ∧
            (1 / 8) * τ * W < wtG k X st.g := ⟨hst.hg_nonneg, hst.hg_deg, hgt⟩
        have hind_g : ∀ f ∈ (X.powersetCard k).filter (fun f => 0 < st.g f), ¬ f ⊆ I \ st.T := by
          intro f hf hfI
          obtain ⟨hfX, hgf⟩ := Finset.mem_filter.mp hf
          obtain ⟨u, huT, _, huE⟩ := hst.hg_supp f hfX hgf
          exact hind (insert u f) huE (Finset.insert_subset_iff.mpr
            ⟨hst.hT_Q huT, hfI.trans Finset.sdiff_subset⟩)
        have hspec2 := (hIH_of_g st.g hcond.1 hcond.2.1 hcond.2.2).choose_spec.2
          (I \ st.T) (Finset.sdiff_subset.trans hIX) hind_g
        obtain ⟨T₂, hT₂_sub, hT₂_card, hI₂_cov⟩ := hspec2
        let T := st.T ∪ T₂
        have hT_I : T ⊆ I := Finset.union_subset hst.hT_Q (hT₂_sub.trans Finset.sdiff_subset)
        have hdisj_T : Disjoint st.T T₂ :=
          Finset.disjoint_left.mpr fun v hvT hvT₂ => (Finset.mem_sdiff.mp (hT₂_sub hvT₂)).2 hvT
        have hrep : scythe k X hX w W B τ T E.card st₀ = st :=
          scythe_replay k X hX w W B τ I T E.card st₀ (Finset.subset_union_left)
            (hst.hD_disj.mono_right hT_I)
        have hT_small : (st.T.card : ℝ) ≤ (δ' / 2) * (X.card : ℝ) :=
          hT_le.trans (mul_le_mul_of_nonneg_right hC₁τ hXpos.le)
        refine ⟨T, hT_I, ?_, ?_⟩
        · have hTu : (T.card : ℝ) ≤ (st.T.card : ℝ) + (T₂.card : ℝ) := by
            exact_mod_cast Finset.card_union_le st.T T₂
          have hCsum : C₁ + C' ≤ C := le_max_left _ _
          have heq : (C₁ + C') * τ * (X.card : ℝ) =
              C₁ * τ * (X.card : ℝ) + C' * τ * (X.card : ℝ) := by ring
          have h1 : (st.T.card : ℝ) + (T₂.card : ℝ) ≤ (C₁ + C') * τ * (X.card : ℝ) := by
            linarith
          exact (hTu.trans h1).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCsum hτ0.le) hXpos.le)
        · dsimp only [f]
          rw [hrep, if_neg hD, if_pos ⟨hgt, hT_small⟩]
          have hsdiff_eq : T \ st.T = T₂ := Finset.union_sdiff_cancel_left hdisj_T
          have hch : chooseF st.g (T \ st.T) =
              (hIH_of_g st.g hcond.1 hcond.2.1 hcond.2.2).choose T₂ := by
            rw [hsdiff_eq]
            simp only [chooseF, dif_pos hcond]
          rw [hch]
          intro v hvI
          by_cases hvT : v ∈ st.T
          · exact Finset.mem_union_right _ hvT
          · exact Finset.mem_union_left _ (hI₂_cov (Finset.mem_sdiff.mpr ⟨hvI, hvT⟩))

private theorem container : Erdos59R2.H1 := by
  intro k c hk hc
  obtain ⟨δ, C, hδ, hC, hcont⟩ := weighted_container k (by omega) c hc
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro β _ X Hy τ hne hunif hτ0 hτ1 hdeg
  apply hcont β X Hy (fun _ => (1 : ℝ)) τ hne hunif (fun _ _ => zero_lt_one) hτ0 hτ1
  intro S hS1 hSk
  simpa only [deg, wt, Finset.sum_const, nsmul_eq_mul, mul_one] using hdeg S hS1 hSk

end Erdos59Container



/- The strict lower threshold for polynomial bounds on graph extremal numbers.

An edge-minimal subgraph of maximum 2-density is strictly 2-balanced. After
sampling a host graph at its deletion scale and removing dense overlaps, the
hypergraph of its copies is linear and Berge-triangle-free. Weighted independent
sets in this hypergraph give an unbounded factor over the deletion bound.
-/

namespace Erdos59Density

open Finset SimpleGraph
open scoped Topology

open scoped Classical

private def vertices {V : Type*} [DecidableEq V] (F : Finset (Sym2 V)) : Finset V :=
  F.biUnion Sym2.toFinset

private lemma mem_vertices {V : Type*} [DecidableEq V] {F : Finset (Sym2 V)} {v : V} :
    v ∈ vertices F ↔ ∃ e ∈ F, v ∈ e := by
  simp [vertices, Sym2.mem_toFinset]

private lemma vertices_mono {V : Type*} [DecidableEq V] {F F' : Finset (Sym2 V)}
    (h : F ⊆ F') : vertices F ⊆ vertices F' := by
  intro v hv
  obtain ⟨e, he, hv⟩ := mem_vertices.mp hv
  exact mem_vertices.mpr ⟨e, h he, hv⟩

private lemma vertices_map {V W : Type*} [DecidableEq V] [DecidableEq W]
    (F : Finset (Sym2 V)) (f : V ↪ W) :
    vertices (F.map f.sym2Map) = (vertices F).map f := by
  ext w
  constructor
  · intro hw
    obtain ⟨_, he', hw'⟩ := mem_vertices.mp hw
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp he'
    obtain ⟨v, hv, rfl⟩ := Sym2.mem_map.mp (show w ∈ Sym2.map f e from hw')
    exact Finset.mem_map.mpr ⟨v, mem_vertices.mpr ⟨e, he, hv⟩, rfl⟩
  · intro hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨e, he, hv⟩ := mem_vertices.mp hv
    exact mem_vertices.mpr ⟨_, Finset.mem_map.mpr ⟨e, he, rfl⟩,
      Sym2.mem_map.mpr ⟨v, hv, rfl⟩⟩

private lemma three_le_vertices {V : Type*} [DecidableEq V] {F : Finset (Sym2 V)}
    (hF : ∀ e ∈ F, ¬ e.IsDiag) (h : 2 ≤ F.card) : 3 ≤ (vertices F).card := by
  obtain ⟨e, he, f, hf, hef⟩ := Finset.one_lt_card.mp h
  have he' : e.toFinset ⊆ vertices F :=
    fun _ hv => mem_vertices.mpr ⟨e, he, Sym2.mem_toFinset.mp hv⟩
  have hf' : f.toFinset ⊆ vertices F :=
    fun _ hv => mem_vertices.mpr ⟨f, hf, Sym2.mem_toFinset.mp hv⟩
  have ec := Sym2.card_toFinset_of_not_isDiag e (hF e he)
  have fc := Sym2.card_toFinset_of_not_isDiag f (hF f hf)
  by_contra! hsmall
  have h₁ := Finset.eq_of_subset_of_card_le he' (by omega)
  have h₂ := Finset.eq_of_subset_of_card_le hf' (by omega)
  apply hef
  induction e using Sym2.ind with
  | h a b =>
    have hab : a ≠ b := by simpa using hF _ he
    have ha : a ∈ f.toFinset := by rw [h₂, ← h₁]; simp [Sym2.toFinset_mk_eq]
    have hb : b ∈ f.toFinset := by rw [h₂, ← h₁]; simp [Sym2.toFinset_mk_eq]
    exact ((Sym2.mem_and_mem_iff hab).mp
      ⟨Sym2.mem_toFinset.mp ha, Sym2.mem_toFinset.mp hb⟩).symm

private lemma cycle_edges {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    (h : ¬ H.IsAcyclic) : ∃ F : Finset (Sym2 V), (F : Set (Sym2 V)) ⊆ H.edgeSet ∧
      3 ≤ F.card ∧ (vertices F).card = F.card := by
  simp only [SimpleGraph.IsAcyclic, not_forall, not_not] at h
  obtain ⟨v, p, hp⟩ := h
  have hp0 := hp.three_le_length
  have hn : ¬ p.Nil := hp.not_nil
  have hc : p.edges.toFinset.card = p.length := by
    rw [List.toFinset_card_of_nodup hp.isCircuit.isTrail.edges_nodup, Walk.length_edges]
  refine ⟨p.edges.toFinset, fun e he => p.edges_subset_edgeSet (List.mem_toFinset.mp he),
    by omega, ?_⟩
  have hset : vertices p.edges.toFinset = p.support.tail.toFinset := by
    ext x
    rw [mem_vertices, List.mem_toFinset]
    have htail : x ∈ p.support.tail ↔ x ∈ p.support := by
      constructor
      · exact List.mem_of_mem_tail
      · intro hx
        rw [← p.cons_tail_support] at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact p.end_mem_tail_support hn
        · exact hx
    rw [htail, Walk.mem_support_iff_exists_mem_edges_of_not_nil hn]
    simp
  rw [hset, List.toFinset_card_of_nodup hp.support_nodup, List.length_tail, p.length_support, hc]
  omega

private noncomputable def ratio {V : Type*} [DecidableEq V] (F : Finset (Sym2 V)) : ℝ :=
  ((vertices F).card - 2 : ℝ) / ((F.card : ℝ) - 1)

private lemma ratio_pos {V : Type*} [DecidableEq V] {F : Finset (Sym2 V)}
    (hF : ∀ e ∈ F, ¬ e.IsDiag) (h : 2 ≤ F.card) : 0 < ratio F := by
  have hv : (3 : ℝ) ≤ (vertices F).card := by exact_mod_cast three_le_vertices hF h
  have he : (2 : ℝ) ≤ F.card := by exact_mod_cast h
  exact div_pos (by linarith) (by linarith)

private lemma card_eq_vertices_of_two {V : Type*} [DecidableEq V] {F : Finset (Sym2 V)}
    (hF : ∀ e ∈ F, ¬ e.IsDiag) (h : F.card = 2) : 1 ≤ ratio F := by
  have hv : (3 : ℝ) ≤ (vertices F).card := by exact_mod_cast three_le_vertices hF h.ge
  simp only [ratio, h, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, div_one]
  linarith

private lemma choose_balanced {k : ℕ} (H : SimpleGraph (Fin k)) (hH : ¬ H.IsAcyclic) :
    ∃ F : Finset (Sym2 (Fin k)), (F : Set (Sym2 (Fin k))) ⊆ H.edgeSet ∧
      3 ≤ F.card ∧ 0 < ratio F ∧ ratio F < 1 ∧
      (∀ J : Finset (Sym2 (Fin k)), (J : Set (Sym2 (Fin k))) ⊆ H.edgeSet →
        2 ≤ J.card → ratio F ≤ ratio J) ∧
      (∀ J ⊂ F, 2 ≤ J.card → ratio F < ratio J) := by
  classical
  let S := H.edgeFinset.powerset.filter fun J => 2 ≤ J.card
  have hs (J : Finset (Sym2 (Fin k))) :
      J ∈ S ↔ (J : Set (Sym2 (Fin k))) ⊆ H.edgeSet ∧ 2 ≤ J.card := by
    simp [S, Finset.subset_iff, Set.subset_def]
  obtain ⟨C, hCH, hC, hCv⟩ := cycle_edges hH
  have hCS : C ∈ S := (hs C).mpr ⟨hCH, by omega⟩
  obtain ⟨G, hG, hmin⟩ := Finset.exists_min_image S ratio ⟨C, hCS⟩
  let T := S.filter fun J => ratio J = ratio G
  obtain ⟨F, hF, hfmin⟩ := Finset.exists_min_image T Finset.card ⟨G, by simp [T, hG]⟩
  obtain ⟨hFS, hFG⟩ := Finset.mem_filter.mp hF
  obtain ⟨hFH, h₂⟩ := (hs F).mp hFS
  have hnoloop (e : Sym2 (Fin k)) (he : e ∈ F) : ¬ e.IsDiag :=
    SimpleGraph.not_isDiag_of_mem_edgeSet _ (hFH he)
  have hmin' (J : Finset (Sym2 (Fin k))) (hJ : J ∈ S) : ratio F ≤ ratio J :=
    hFG.le.trans (hmin J hJ)
  have hc1 : ratio C < 1 := by
    have he : (3 : ℝ) ≤ C.card := by exact_mod_cast hC
    rw [ratio, hCv, div_lt_one (by linarith)]
    linarith
  have hf1 := (hmin' _ hCS).trans_lt hc1
  have hf3 : 3 ≤ F.card := by
    by_contra! hn
    exact (not_lt_of_ge (card_eq_vertices_of_two hnoloop (by omega))) hf1
  refine ⟨F, hFH, hf3, ratio_pos hnoloop h₂, hf1, fun J hJ hJ₂ =>
    hmin' J ((hs J).mpr ⟨hJ, hJ₂⟩), ?_⟩
  intro J hJF hJ
  have hJS := (hs J).mpr ⟨fun _ he => hFH (hJF.le he), hJ⟩
  refine (hmin' J hJS).lt_of_ne ?_
  intro hEq
  have hJT : J ∈ T := Finset.mem_filter.mpr ⟨hJS, hEq.symm.trans hFG⟩
  exact (not_le_of_gt (Finset.card_lt_card hJF)) (hfmin J hJT)

private lemma subgraph_on_vertices {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (F : Finset (Sym2 V)) (hF : (F : Set (Sym2 V)) ⊆ H.edgeSet) :
    ∃ (J : SimpleGraph (vertices F)), J ⊑ H ∧
      J.edgeFinset.map (Function.Embedding.subtype _).sym2Map = F := by
  classical
  let J := (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).comap (Subtype.val : vertices F → V)
  have hAdj {a b : vertices F} (h : J.Adj a b) : H.Adj (a : V) (b : V) :=
    hF ((SimpleGraph.fromEdgeSet_adj (s := (F : Set (Sym2 V)))).mp h).1
  refine ⟨J, ⟨⟨⟨Subtype.val, hAdj⟩, Subtype.val_injective⟩⟩, ?_⟩
  ext e
  constructor
  · intro he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp he
    induction d using Sym2.ind with
    | h x y =>
      have hxy : J.Adj x y := by simpa using hd
      exact ((SimpleGraph.fromEdgeSet_adj (s := (F : Set (Sym2 V)))).mp hxy).1
  · intro he
    induction e using Sym2.ind with
    | h a b =>
      let x : vertices F := ⟨a, mem_vertices.mpr ⟨s(a,b), he, by simp⟩⟩
      let y : vertices F := ⟨b, mem_vertices.mpr ⟨s(a,b), he, by simp⟩⟩
      have hxy : J.Adj x y := (SimpleGraph.fromEdgeSet_adj (s := (F : Set (Sym2 V)))).mpr
        ⟨he, (hF he).ne⟩
      refine Finset.mem_map.mpr ⟨s(x,y), ?_, rfl⟩
      simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using hxy

section Sampling

variable {X Y : Type*} [DecidableEq X]

private def incidence (C : Finset (Finset X)) (x : X) := C.filter (x ∈ ·)

private def linear (C : Finset (Finset X)) : Prop :=
  ∀ e ∈ C, ∀ f ∈ C, e ≠ f → (e ∩ f).card ≤ 1

private def triangleFree (C : Finset (Finset X)) : Prop :=
  ∀ e ∈ C, ∀ f ∈ C, ∀ g ∈ C, e ≠ f → f ≠ g → g ≠ e →
    ∀ x ∈ e ∩ f, ∀ y ∈ f ∩ g, ∀ z ∈ g ∩ e, x ≠ y → y ≠ z → z ≠ x → False

/-- Under independent Bernoulli sampling, a specified set survives with probability
the sampling probability raised to its cardinality. The powerset calculation follows
the sampling argument in Erdős 507, `variants.lower_kps82.R1.H2`. -/
private lemma weight_supersets {Q T : Finset X} (hT : T ⊆ Q) (p : ℝ) :
    (∑ S ∈ Q.powerset, if T ⊆ S then p ^ S.card * (1 - p) ^ (Q \ S).card else 0)
      = p ^ T.card := by
  let g := fun v => if v ∈ T then (0 : ℝ) else 1 - p
  have hprod := Finset.prod_add (fun _ : X => p) g Q
  have hleft : (∏ v ∈ Q, (p + g v)) = p ^ T.card := by
    rw [← prod_sdiff hT]
    have hs : (∏ v ∈ Q \ T, (p + g v)) = 1 := by
      apply prod_eq_one
      intro v hv
      simp [g, (mem_sdiff.1 hv).2]
    have ht : (∏ v ∈ T, (p + g v)) = p ^ T.card := by
      rw [← prod_const]
      exact prod_congr rfl fun v hv => by simp [g, hv]
    rw [hs, ht, one_mul]
  rw [hleft] at hprod
  rw [hprod]
  apply sum_congr rfl
  intro S hS
  by_cases hsub : T ⊆ S
  · rw [if_pos hsub, prod_const]
    congr 1
    rw [← prod_const]
    apply prod_congr rfl
    intro v hv
    have hnv : v ∉ T := fun hm => (mem_sdiff.1 hv).2 (hsub hm)
    simp [g, hnv]
  · rw [if_neg hsub]
    obtain ⟨v, hvT, hvS⟩ := not_subset.1 hsub
    have hv : v ∈ Q \ S := mem_sdiff.2 ⟨hT hvT, hvS⟩
    rw [Finset.prod_eq_zero hv (show g v = 0 from if_pos hvT), mul_zero]

private lemma expectation (Q : Finset X) (A : Finset Y) (t : Y → Finset X)
    (h : ∀ i ∈ A, t i ⊆ Q) (p : ℝ) :
    (∑ S ∈ Q.powerset, (p ^ S.card * (1 - p) ^ (Q \ S).card) *
      ((A.filter fun i => t i ⊆ S).card : ℝ)) = ∑ i ∈ A, p ^ (t i).card := by
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  simp_rw [mul_ite, mul_one, mul_zero]
  exact weight_supersets (h i hi) p

private lemma sum_incidence {Q : Finset X} {C : Finset (Finset X)} {l : ℕ}
    (hC : ∀ e ∈ C, e ⊆ Q ∧ e.card = l) :
    ∑ v ∈ Q, ((incidence C v).card : ℝ) = l * (C.card : ℝ) := by
  simp only [incidence, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm]
  calc
    _ = ∑ _e ∈ C, (l : ℝ) := by
      apply sum_congr rfl
      intro e he
      have heq : Q.filter (· ∈ e) = e := by
        ext v
        simp only [mem_filter]
        exact ⟨And.right, fun h => ⟨(hC e he).1 h,h⟩⟩
      simp only [← Nat.cast_one (R := ℝ), ← Nat.cast_zero (R := ℝ), ← Nat.cast_ite,
        ← Nat.cast_sum, ← card_filter, heq, (hC e he).2]
    _ = _ := by simp [mul_comm]

/-- Delete one sampled element per bad configuration and every element above the
degree cutoff. Their expected costs can be subtracted from the expected sample size. -/
private lemma sample_delete {Q : Finset X} {C B : Finset (Finset X)} {l : ℕ}
    (hC : ∀ e ∈ C, e ⊆ Q ∧ e.card = l)
    (hB : ∀ e ∈ B, e ⊆ Q ∧ e.Nonempty)
    {p D : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hD : 0 < D)
    (hcost : (l : ℝ) / D * ((C.card : ℝ) * p ^ l) +
      (∑ e ∈ B, p ^ e.card) ≤ (Q.card : ℝ) * p / 2) :
    ∃ S ⊆ Q, (Q.card : ℝ) * p / 2 ≤ S.card ∧
      (∀ e ∈ B, ¬ e ⊆ S) ∧
      ∀ v ∈ S, ((incidence (C.filter (· ⊆ S)) v).card : ℝ) ≤ D := by
  let w (S : Finset X) : ℝ := p ^ S.card * (1-p) ^ (Q \ S).card
  let t (S : Finset X) : ℝ := S.card - ((l : ℝ) / D) *
    ((C.filter (· ⊆ S)).card : ℝ) - ((B.filter (· ⊆ S)).card : ℝ)
  have hw (S : Finset X) : 0 ≤ w S :=
    mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp1) _)
  have hMass : ∑ S ∈ Q.powerset, w S = 1 := by
    simpa only [empty_subset, if_true, card_empty, pow_zero] using
      weight_supersets (Q := Q) (T := ∅) (empty_subset Q) p
  have hEdge : (∑ S ∈ Q.powerset, w S * ((C.filter (· ⊆ S)).card : ℝ)) =
      (C.card : ℝ) * p ^ l := by
    calc
      _ = ∑ e ∈ C, p ^ e.card := expectation Q C id (fun e he => (hC e he).1) p
      _ = _ := (sum_congr rfl (fun e he => by rw [(hC e he).2])).trans
        (by rw [sum_const, nsmul_eq_mul])
  have hBad : (∑ S ∈ Q.powerset, w S * ((B.filter (· ⊆ S)).card : ℝ)) =
      ∑ e ∈ B, p ^ e.card := expectation Q B id (fun e he => (hB e he).1) p
  have hSize : (∑ S ∈ Q.powerset, w S * (S.card : ℝ)) = (Q.card : ℝ) * p := by
    have h := expectation Q Q (fun a : X => {a}) (fun a ha => by simpa using ha) p
    simp only [card_singleton, pow_one, sum_const, nsmul_eq_mul] at h
    rw [← h]
    apply sum_congr rfl
    intro S hS
    have hf : (Q.filter fun a => ({a} : Finset X) ⊆ S) = S := by
      ext a
      simp only [mem_filter, singleton_subset_iff]
      exact ⟨And.right, fun ha => ⟨mem_powerset.mp hS ha, ha⟩⟩
    rw [hf]
  obtain ⟨T, hT, hmax⟩ := exists_max_image Q.powerset t ⟨∅, by simp⟩
  have ht : (Q.card : ℝ) * p / 2 ≤ t T := by
    calc
      _ ≤ ∑ S ∈ Q.powerset, w S * t S := by
        have hScore : (∑ S ∈ Q.powerset, w S * t S) = (Q.card : ℝ) * p -
            (l : ℝ) / D * ((C.card : ℝ) * p ^ l) - (∑ e ∈ B, p ^ e.card) := by
          rw [← hSize, ← hEdge, ← hBad, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
          apply sum_congr rfl
          intro S hS
          dsimp only [t]
          ring
        rw [hScore]
        linarith
      _ ≤ ∑ S ∈ Q.powerset, w S * t T :=
        sum_le_sum (fun S hS => mul_le_mul_of_nonneg_left (hmax S hS) (hw S))
      _ = t T := by rw [← sum_mul, hMass, one_mul]
  let B' := B.filter (· ⊆ T)
  let C' := C.filter (· ⊆ T)
  let R := T.filter fun v => D < ((incidence C' v).card : ℝ)
  have hchoose (e : B') : ∃ v, v ∈ e.val := (hB _ (mem_filter.mp e.property).1).2
  choose pick hpick using hchoose
  let Z := (univ : Finset B').image pick
  have hZ : (Z.card : ℝ) ≤ B'.card := by
    exact_mod_cast (show Z.card ≤ B'.card from card_image_le.trans_eq (by simp))
  have hR : (R.card : ℝ) ≤ (l : ℝ) / D * (C'.card : ℝ) := by
    have hs : ∑ v ∈ T, ((incidence C' v).card : ℝ) = l * (C'.card : ℝ) := by
      exact sum_incidence (fun e he => ⟨(mem_filter.mp he).2, (hC e (mem_filter.mp he).1).2⟩)
    have hle : (R.card : ℝ) * D ≤ (l : ℝ) * C'.card := by
      calc
        _ = ∑ _v ∈ R, D := by rw [sum_const,nsmul_eq_mul]
        _ ≤ ∑ v ∈ R, ((incidence C' v).card : ℝ) :=
          sum_le_sum (fun v hv => (mem_filter.mp hv).2.le)
        _ ≤ _ := hs ▸ sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ hD]
    exact hle
  let S := T \ (R ∪ Z)
  have hST : S ⊆ T := sdiff_subset
  have hs : (T.card : ℝ) ≤ S.card + ((R.card : ℝ) + Z.card) := by
    have h : T.card ≤ S.card + (R ∪ Z).card := card_le_card_sdiff_add_card
    exact_mod_cast h.trans (Nat.add_le_add_left (card_union_le (s := R) (t := Z)) _)
  refine ⟨S, hST.trans (mem_powerset.mp hT), ?_, ?_, ?_⟩
  · change (Q.card : ℝ) * p / 2 ≤ T.card - (l : ℝ) / D * C'.card - B'.card at ht
    linarith
  · intro e he hsub
    let a : B' := ⟨e, mem_filter.mpr ⟨he,hsub.trans hST⟩⟩
    have hpz : pick a ∈ Z := mem_image.mpr ⟨a, mem_univ _, rfl⟩
    exact (mem_sdiff.mp (hsub (hpick a))).2 (mem_union_right _ hpz)
  · intro v hv
    have hdeg : ((incidence C' v).card : ℝ) ≤ D := by
      by_contra! h
      exact (mem_sdiff.mp hv).2 (mem_union_left _
        (mem_filter.mpr ⟨hST hv,h⟩))
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hdeg
    intro e he
    obtain ⟨⟨heC,heS⟩,hev⟩ := (mem_filter.mp he).imp_left mem_filter.mp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨heC,heS.trans hST⟩,hev⟩

end Sampling

private lemma vertices_union {V : Type*} [DecidableEq V] (F G : Finset (Sym2 V)) :
    vertices (F ∪ G) = vertices F ∪ vertices G := by
  ext x
  simp only [mem_vertices, mem_union]
  aesop

private noncomputable def defect {V : Type*} [DecidableEq V] (b : ℝ) (F : Finset (Sym2 V)) :
    ℝ := ((vertices F).card : ℝ) - b * F.card

private lemma defect_union {V : Type*} [DecidableEq V] (b : ℝ) (F G : Finset (Sym2 V)) :
    defect b (F ∪ G) ≤ defect b F + defect b G - defect b (F ∩ G) := by
  have hsub : vertices (F ∩ G) ⊆ vertices F ∩ vertices G :=
    subset_inter (vertices_mono inter_subset_left) (vertices_mono inter_subset_right)
  have hc : ((vertices (F ∩ G)).card : ℝ) ≤ (vertices F ∩ vertices G).card := by
    exact_mod_cast card_le_card hsub
  have h₁ : ((F ∪ G).card : ℝ) + (F ∩ G).card = F.card + G.card := by
    exact_mod_cast card_union_add_card_inter F G
  have h₂ : ((vertices (F ∪ G)).card : ℝ) + (vertices F ∩ vertices G).card =
      (vertices F).card + (vertices G).card := by
    rw [vertices_union]
    exact_mod_cast card_union_add_card_inter (vertices F) (vertices G)
  unfold defect
  nlinarith only [hc, h₁, h₂, congrArg (b * ·) h₁]

private lemma defect_singleton {V : Type*} [DecidableEq V] (b : ℝ)
    (e : Sym2 V) (he : ¬ e.IsDiag) : defect b {e} = 2 - b := by
  simp [defect, vertices, Sym2.card_toFinset_of_not_isDiag _ he]

private lemma defect_map {V W : Type*} [DecidableEq V] [DecidableEq W] (b : ℝ)
    (F : Finset (Sym2 V)) (f : V ↪ W) : defect b (F.map f.sym2Map) = defect b F := by
  simp [defect, vertices_map]

private lemma exists_preimage_edges {V W : Type*} [DecidableEq V] [DecidableEq W]
    {F : Finset (Sym2 V)} {G : Finset (Sym2 W)} (f : V ↪ W)
    (h : G ⊆ F.map f.sym2Map) :
    ∃ T ⊆ F, T.map f.sym2Map = G := by
  refine ⟨F.filter (fun e => f.sym2Map e ∈ G), filter_subset _ _, ?_⟩
  ext e
  constructor
  · intro he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp he
    exact (mem_filter.mp ha).2
  · intro he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (h he)
    exact Finset.mem_map.mpr ⟨a, mem_filter.mpr ⟨ha, he⟩, rfl⟩

private lemma card_edge_sets {n j : ℕ} (B : Finset (Finset (Sym2 (Fin n))))
    (h : ∀ F ∈ B, (vertices F).card = j) :
    (B.card : ℝ) ≤ (n : ℝ)^j * (2 : ℝ)^Fintype.card (Sym2 (Fin j)) := by
  classical
  let g (F : B) : Fin j → Fin n :=
    fun i => ((Finset.equivFinOfCardEq (h F.val F.property)).symm i).val
  let pre (F : B) : Finset (Sym2 (Fin j)) := univ.filter (fun e => Sym2.map (g F) e ∈ F.val)
  let code (F : B) := (g F, pre F)
  have hrec (F : B) : (pre F).image (Sym2.map (g F)) = F.val := by
    ext e
    constructor
    · intro he
      obtain ⟨a, ha, rfl⟩ := mem_image.mp he
      exact (mem_filter.mp ha).2
    · intro he
      induction e using Sym2.ind with
      | h a b =>
        let ab : vertices F.val := ⟨a, mem_vertices.mpr ⟨s(a,b),he,by simp⟩⟩
        let bb : vertices F.val := ⟨b, mem_vertices.mpr ⟨s(a,b),he,by simp⟩⟩
        let u := Finset.equivFinOfCardEq (h F.val F.property)
        have ha : g F (u ab) = a := by simp [g, u, ab]
        have hb : g F (u bb) = b := by simp [g, u, bb]
        exact mem_image.mpr ⟨s(u ab, u bb), mem_filter.mpr
          ⟨mem_univ _, by simpa [ha,hb] using he⟩, by simp [ha,hb]⟩
  have hinj : Function.Injective code := by
    intro F G heq
    apply Subtype.ext
    have hr := congrArg (fun (t : (Fin j → Fin n) × Finset (Sym2 (Fin j))) =>
      t.2.image (Sym2.map t.1)) heq
    exact (hrec F).symm.trans (hr.trans (hrec G))
  have hc := Fintype.card_le_of_injective code hinj
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_finset] at hc
  exact_mod_cast hc

open Filter in
private lemma eventually_bad_cost (x b ε : ℝ) (hx : 0 < x) (hε : 0 < ε)
    (v l : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let p := x * (n : ℝ)^(-b)
      ∀ B : Finset (Finset (Sym2 (Fin n))),
        (∀ W ∈ B, (vertices W).card ≤ v ∧ W.card ≤ l ∧ defect b W ≤ (2 - b) - ε) →
        (∑ W ∈ B, p ^ W.card) ≤ x * (n : ℝ)^(2-b) / 16 := by
  let L := (range (v + 1)) ×ˢ (range (l + 1))
  let K := ∑ a ∈ L, (2 : ℝ)^Fintype.card (Sym2 (Fin a.1)) * x ^ a.2 / x
  have ht := ((tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop).const_mul K
  have ht' : ∀ᶠ n : ℕ in atTop, K * (n : ℝ)^(-ε) ≤ 1 / 16 :=
    (tendsto_order.1 (show Tendsto (fun n : ℕ => K * (n : ℝ)^(-ε)) atTop (𝓝 0) by
      simpa using ht)).2 _ (by norm_num) |>.mono (fun _ hn => hn.le)
  filter_upwards [eventually_ge_atTop (1 : ℕ), ht'] with n hn hsmall
  dsimp only
  intro B hB
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let tag (W : Finset (Sym2 (Fin n))) := ((vertices W).card, W.card)
  let p := x * (n : ℝ)^(-b)
  let M := x * (n : ℝ)^(2-b)
  have hM : 0 < M := by positivity
  have htag (W) (hW : W ∈ B) : tag W ∈ L := by
    obtain ⟨h₁,h₂,_⟩ := hB W hW
    simp [tag,L,Finset.mem_product,Finset.mem_range,h₁,h₂]
  change ∑ W ∈ B, p ^ W.card ≤ M / 16
  rw [← sum_fiberwise_of_maps_to htag (fun W => p ^ W.card)]
  have heach (a : ℕ × ℕ) :
      ∑ W ∈ B.filter (fun W => tag W = a), p ^ W.card ≤
        (2 : ℝ)^Fintype.card (Sym2 (Fin a.1)) * x ^ a.2 / x * (n : ℝ)^(-ε) * M := by
    let Ba := B.filter (fun W => tag W = a)
    change ∑ W ∈ Ba, p ^ W.card ≤ _
    by_cases hBa : Ba.Nonempty
    · obtain ⟨W,hW⟩ := hBa
      have htag' (U) (hU : U ∈ Ba) : tag U = a := (mem_filter.mp hU).2
      have hF : (a.1 : ℝ) - b * a.2 ≤ 2 - b - ε := by
        obtain ⟨hWB,hWtag⟩ := mem_filter.mp hW
        simpa [← hWtag,tag,defect] using (hB W hWB).2.2
      have hCard := card_edge_sets Ba (fun U hU => congrArg Prod.fst (htag' U hU))
      calc
        _ = (Ba.card : ℝ) * p ^ a.2 := by
          rw [← nsmul_eq_mul, ← sum_const]
          exact sum_congr rfl (fun U hU => by rw [show U.card = a.2 from
            congrArg Prod.snd (htag' U hU)])
        _ ≤ ((n : ℝ)^a.1 * (2 : ℝ)^Fintype.card (Sym2 (Fin a.1))) * p ^ a.2 :=
          mul_le_mul_of_nonneg_right hCard (by positivity)
        _ = (2 : ℝ)^Fintype.card (Sym2 (Fin a.1)) * x ^ a.2 *
            (n : ℝ)^((a.1 : ℝ) - b * a.2) := by
          dsimp [p]
          rw [mul_pow, ← Real.rpow_mul_natCast hn0.le, ← Real.rpow_natCast,
            sub_eq_add_neg, neg_mul, Real.rpow_add hn0]
          ring
        _ ≤ (2 : ℝ)^Fintype.card (Sym2 (Fin a.1)) * x ^ a.2 * (n : ℝ)^(2-b-ε) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hF) (by positivity)
        _ = _ := by
          rw [sub_eq_add_neg, Real.rpow_add hn0]
          dsimp [M]
          field_simp
    · rw [not_nonempty_iff_eq_empty.mp hBa, sum_empty]
      positivity
  calc
    _ ≤ ∑ a ∈ L, (2 : ℝ)^Fintype.card (Sym2 (Fin a.1)) * x ^ a.2 / x * (n : ℝ)^(-ε) * M :=
      sum_le_sum (fun a _ => heach a)
    _ = K * (n : ℝ)^(-ε) * M := by rw [← sum_mul, ← sum_mul]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hsmall hM.le]

section Weighted

variable {X : Type*} [DecidableEq X]

private def independent (C : Finset (Finset X)) (I : Finset X) :=
  ∀ e ∈ C, ¬ e ⊆ I

private noncomputable def edgeEnergy (r : ℕ) (δ : ℝ) (s : ℕ) : ℝ :=
  if 2 ≤ s then δ^(r+1-s) else 0

private noncomputable def linkScore (r : ℕ) (δ : ℝ) (s : ℕ) : ℝ :=
  if 0 < s then δ^(r-s) else 0

private noncomputable def energy (C : Finset (Finset X)) (r : ℕ) (δ : ℝ) (I : Finset X) :=
  ∑ e ∈ C, edgeEnergy r δ (e ∩ I).card

private noncomputable def weight (C : Finset (Finset X)) (r : ℕ) (δ : ℝ) (I : Finset X) :=
  if independent C I then Real.exp (-energy C r δ I) else 0

private noncomputable def score (C : Finset (Finset X)) (r : ℕ) (δ d : ℝ)
    (v : X) (I : Finset X) : ℝ :=
  if v ∈ I then d else ∑ e ∈ incidence C v, linkScore r δ (e ∩ I).card

private lemma linkScore_nonneg {r s : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ linkScore r δ s := by
  unfold linkScore
  split <;> positivity

private lemma sum_inter_degree {Q : Finset X} {C : Finset (Finset X)} {I : Finset X}
    (hIQ : I ⊆ Q) {D : ℝ} (hD : ∀ v ∈ Q, ((incidence C v).card : ℝ) ≤ D) :
    (∑ e ∈ C, ((e∩I).card : ℝ)) ≤ D * I.card := by
  have hc (e : Finset X) : e∩I = I.filter (· ∈ e) := by ext v; simp [and_comm]
  simp_rw [hc, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm]
  calc
    _ = ∑ v ∈ I, ((incidence C v).card : ℝ) := by
      simp only [incidence, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    _ ≤ ∑ _v ∈ I, D := sum_le_sum (fun v hv => hD v (hIQ hv))
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

private lemma score_upper {Q : Finset X} {C : Finset (Finset X)} {I : Finset X} (hIQ : I ⊆ Q)
    {r : ℕ} {δ d : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hC : ∀ e ∈ C, e ⊆ Q ∧ e.card = r+1)
    (hD : ∀ v ∈ Q, ((incidence C v).card : ℝ) ≤ d^r) :
    (∑ v ∈ Q, score C r δ d v I) ≤
      (d + (r+1 : ℝ)*δ^(r-1)*d^r) * I.card + ((r+1 : ℝ)/δ) * energy C r δ I := by
  have hScore (e : Finset X) :
      linkScore r δ (e∩I).card ≤ δ^(r-1)*(e∩I).card + edgeEnergy r δ (e∩I).card/δ := by
    let s := (e ∩ I).card
    change linkScore r δ s ≤ δ^(r-1)*s + edgeEnergy r δ s/δ
    rcases (by omega : s = 0 ∨ s = 1 ∨ 2 ≤ s) with h | h | h
    · simp [h,linkScore,edgeEnergy]
    · simp [h,linkScore,edgeEnergy]
    · simp only [linkScore,edgeEnergy,if_pos (show 0 < s by omega),if_pos h]
      by_cases hs : s ≤ r
      · have hh : r+1-s = (r-s)+1 := by omega
        rw [hh,pow_succ,mul_div_assoc,div_self hδ.ne',mul_one]
        exact le_add_of_nonneg_left (by positivity)
      · have h₁ : r-s = 0 := by omega
        have h₂ : r+1-s = 0 := by omega
        simp only [h₁,h₂,pow_zero]
        have hh : 1 ≤ 1/δ := (le_div_iff₀ hδ).mpr (by simpa using hδ1)
        exact hh.trans (le_add_of_nonneg_left (by positivity))
  have hsum : (∑ v ∈ Q, score C r δ d v I) ≤ d*I.card +
      (r+1 : ℝ) * ∑ e ∈ C, linkScore r δ (e∩I).card := by
    unfold score
    have hpt (v : X) : (if v ∈ I then d else ∑ e ∈ incidence C v, linkScore r δ (e∩I).card) ≤
        (if v ∈ I then d else 0) +
          ∑ e ∈ C, if v ∈ e then linkScore r δ (e∩I).card else 0 := by
      rw [← sum_filter]
      by_cases hv : v ∈ I
      · simp only [hv, if_true]
        exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => linkScore_nonneg hδ.le))
      · simp [hv, incidence]
    refine (sum_le_sum (fun v _ => hpt v)).trans ?_
    rw [sum_add_distrib, sum_comm (s := Q) (t := C), ← sum_filter]
    have hfil : Q.filter (· ∈ I) = I := by ext v; simp only [mem_filter]; exact
      ⟨And.right, fun hv => ⟨hIQ hv,hv⟩⟩
    rw [hfil,sum_const,nsmul_eq_mul,mul_comm (I.card : ℝ),mul_sum]
    refine add_le_add le_rfl ?_
    apply sum_le_sum
    intro e he
    rw [← sum_filter]
    have hf : Q.filter (· ∈ e) = e := by
      ext v
      exact mem_filter.trans ⟨And.right, fun hv => ⟨(hC e he).1 hv,hv⟩⟩
    rw [hf,sum_const,nsmul_eq_mul,(hC e he).2,Nat.cast_add,Nat.cast_one]
  refine hsum.trans ?_
  have hsum' := sum_le_sum (s := C) (fun e _ => hScore e)
  rw [sum_add_distrib, ← mul_sum, ← sum_div] at hsum'
  have hdeg := sum_inter_degree hIQ hD
  have hp : 0 ≤ δ^(r-1) := by positivity
  have he := hsum'.trans (add_le_add (mul_le_mul_of_nonneg_left hdeg hp) le_rfl)
  have he' := mul_le_mul_of_nonneg_left he (show 0 ≤ (r+1 : ℝ) by positivity)
  calc
    _ ≤ d * I.card + (r+1 : ℝ) *
        (δ^(r-1) * (d^r * I.card) + (∑ e ∈ C, edgeEnergy r δ (e∩I).card) / δ) :=
      add_le_add le_rfl he'
    _ = _ := by unfold energy; ring

/-- A finite weighted independent set argument in the form of Verstraete and Wilson,
`Independent sets in hypergraphs`. The finite entropy calculation follows the proof
of Erdős 507, `variants.lower_kps82.R1.H2`. -/
private theorem energy_bound {I : Type*} (F : Finset I) (z : I → ℝ)
    (hz : ∃ i ∈ F, z i = 0) :
    (∑ i ∈ F, Real.exp (-z i) * z i) ≤
      (∑ i ∈ F, Real.exp (-z i)) * Real.log F.card := by
  let w i := Real.exp (-z i)
  let Z := ∑ i ∈ F, w i
  obtain ⟨j,hj,hj0⟩ := hz
  have hcount : (0 : ℝ) < F.card := by
    exact_mod_cast card_pos.mpr (show F.Nonempty from ⟨j,hj⟩)
  have hw (i : I) : 0 < w i := Real.exp_pos _
  have hZ : 1 ≤ Z := by
    have h1 : w j ≤ Z := single_le_sum (fun i _ => (hw i).le) hj
    simpa [w,hj0] using h1
  have hZ0 : 0 < Z := by linarith
  have hlogZ : 0 ≤ Real.log Z := Real.log_nonneg hZ
  have hpoint (i : I) :
      w i * (Real.log Z + z i - Real.log F.card) ≤ Z / F.card - w i := by
    have hpos : 0 < Z / (w i * (F.card : ℝ)) :=
      div_pos hZ0 (mul_pos (hw i) hcount)
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpos) (hw i).le
    have he : Real.log (Z / (w i * (F.card : ℝ))) =
        Real.log Z + z i - Real.log F.card := by
      rw [Real.log_div hZ0.ne' (mul_ne_zero (hw i).ne' hcount.ne'),
        Real.log_mul (hw i).ne' hcount.ne']
      dsimp only [w]
      rw [Real.log_exp]
      ring
    have hmul : w i * (Z / (w i * (F.card : ℝ)) - 1) = Z / F.card - w i := by
      field_simp [(hw i).ne',hcount.ne']
    rwa [he,hmul] at h
  have hsum := sum_le_sum (fun i (_ : i ∈ F) => hpoint i)
  have hright : (∑ i ∈ F, (Z / (F.card : ℝ) - w i)) = 0 := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    change (F.card : ℝ)*(Z/F.card)-Z=0
    field_simp [hcount.ne']; ring
  have hleft : (∑ i ∈ F, w i * (Real.log Z + z i - Real.log F.card)) =
      Z * Real.log Z + (∑ i ∈ F,w i*z i) - Z*Real.log F.card := by
    rw [show Z * Real.log Z + (∑ i ∈ F,w i*z i) - Z*Real.log F.card =
      (∑ i ∈ F,w i)*Real.log Z + (∑ i ∈ F,w i*z i) - (∑ i ∈ F,w i)*Real.log F.card by rfl]
    rw [sum_mul,sum_mul,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    ring
  rw [hleft,hright] at hsum
  change (∑ i ∈ F,w i*z i) ≤ Z*Real.log F.card
  linarith only [hsum, mul_nonneg hZ0.le hlogZ]

private lemma edgeEnergy_mono {r : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Monotone (edgeEnergy r δ) := by
  intro i j hij
  by_cases hi : 2 ≤ i
  · simp only [edgeEnergy, if_pos hi, if_pos (hi.trans hij)]
    exact pow_le_pow_of_le_one hδ hδ1 (by omega)
  · simp only [edgeEnergy, if_neg hi]
    split <;> positivity

private lemma energy_step {r s : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    edgeEnergy r δ (s+1) - edgeEnergy r δ s ≤ linkScore r δ s := by
  cases s with
  | zero => simp [edgeEnergy,linkScore]
  | succ s =>
    unfold edgeEnergy linkScore
    rw [if_pos (by omega : 2 ≤ s+1+1), if_pos (by omega : 0 < s+1)]
    rw [show r+1-(s+1+1) = r-(s+1) by omega]
    split <;> linarith [pow_nonneg hδ (r+1-(s+1))]

private noncomputable def edgeWeight (r : ℕ) (δ : ℝ) (e I : Finset X) : ℝ :=
  if e ⊆ I then 0 else Real.exp (-edgeEnergy r δ (e∩I).card)

private lemma edgeWeight_nonneg (r : ℕ) (δ : ℝ) (e I : Finset X) :
    0 ≤ edgeWeight r δ e I := by
  unfold edgeWeight
  split <;> positivity

private lemma edgeWeight_antitone {r : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (e : Finset X) :
    Antitone (edgeWeight r δ e) := by
  intro I J hIJ
  by_cases h : e ⊆ J
  · rw [edgeWeight, if_pos h]
    exact edgeWeight_nonneg _ _ _ _
  · rw [edgeWeight,edgeWeight,if_neg h,if_neg (fun hi => h (hi.trans hIJ))]
    exact Real.exp_le_exp.mpr (neg_le_neg (edgeEnergy_mono hδ hδ1
      (card_le_card (show e∩I ⊆ e∩J from fun x hx =>
        mem_inter.mpr ⟨(mem_inter.mp hx).1,hIJ (mem_inter.mp hx).2⟩))))

private lemma weight_prod (C : Finset (Finset X)) (r : ℕ) (δ : ℝ) (I : Finset X) :
    weight C r δ I = ∏ e ∈ C, edgeWeight r δ e I := by
  unfold weight
  by_cases h : independent C I
  · rw [if_pos h,energy,← sum_neg_distrib,Real.exp_sum]
    exact prod_congr rfl fun e he => (if_neg (h e he)).symm
  · rw [if_neg h]
    classical
    unfold independent at h
    push Not at h
    obtain ⟨e,he,hs⟩ := h
    exact (prod_eq_zero (f := fun e => edgeWeight r δ e I) he (if_pos hs)).symm

/-- Within a petal, deleting one of its vertices provides a second state of at
least the mass of the full petal. -/
private lemma petal_estimate {P : Finset X} {r : ℕ} (hP : P.card = r) (hr : 0 < r)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (m : P.powerset → ℝ) (hm : ∀ S, 0 ≤ m S) (hm0 : 0 < m ⟨∅,by simp⟩)
    (hmono : ∀ S T, S.val ⊆ T.val → m T ≤ m S) :
    let a (S : P.powerset) := m S * Real.exp (-edgeEnergy r δ S.val.card)
    let b (S : P.powerset) := if S.val.card = r then 0 else
      m S * Real.exp (-edgeEnergy r δ (S.val.card+1))
    let A := ∑ S, a S
    let B := ∑ S, b S
    0 < B ∧ B ≤ A ∧ A ≤ (2*Real.exp 1)*B ∧
      A-B ≤ ∑ S, a S * linkScore r δ S.val.card := by
  classical
  dsimp only
  let a (S : P.powerset) := m S * Real.exp (-edgeEnergy r δ S.val.card)
  let b (S : P.powerset) := if S.val.card = r then 0 else
    m S * Real.exp (-edgeEnergy r δ (S.val.card+1))
  let A := ∑ S, a S
  let B := ∑ S, b S
  change 0 < B ∧ B ≤ A ∧ A ≤ (2*Real.exp 1)*B ∧
      A-B ≤ ∑ S, a S * linkScore r δ S.val.card
  have ha (S) : 0 ≤ a S := by dsimp [a]; positivity [hm S]
  have hb (S) : 0 ≤ b S := by dsimp [b]; split <;> positivity [hm S]
  have hB : 0 < B := by
    have hh := single_le_sum (s := (univ : Finset P.powerset))
      (f := b) (fun S _ => hb S) (mem_univ ⟨∅,by simp⟩)
    have hne : (0 : ℕ) ≠ r := by omega
    exact (by simpa [b,hne,edgeEnergy] using hm0 : 0 < b ⟨∅,mem_powerset.mpr (empty_subset _)⟩).trans_le hh
  have hl (S) : b S ≤ a S := by
    by_cases h : S.val.card = r
    · simpa [b,h] using ha S
    · rw [show b S = _ from if_neg h]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (neg_le_neg (edgeEnergy_mono hδ hδ1 (by omega)))) (hm S)
  let topP : P.powerset := ⟨P,mem_powerset.mpr subset_rfl⟩
  let U := (univ : Finset P.powerset).erase topP
  have hne (S) (hS : S ∈ U) : S.val.card ≠ r := by
    intro he
    have hsub := mem_powerset.mp S.property
    apply (mem_erase.mp hS).1
    exact Subtype.ext (eq_of_subset_of_card_le hsub (hP.trans he.symm).le)
  have hc (S : P.powerset) : linkScore r δ S.val.card ≤ 1 := by
    unfold linkScore
    split
    · exact pow_le_one₀ hδ hδ1
    · norm_num
  have haB (S) (hS : S ∈ U) : a S ≤ Real.exp 1 * b S := by
    have he := (energy_step (r := r) (s := S.val.card) hδ).trans (hc S)
    rw [show b S = _ from if_neg (hne S hS)]
    dsimp [a]
    rw [mul_left_comm,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (hm S)
  obtain ⟨p,hp⟩ := card_pos.mp (hP ▸ hr)
  let drop : P.powerset := ⟨P.erase p,mem_powerset.mpr (erase_subset _ _)⟩
  have hdrop : drop ∈ U := by
    apply mem_erase.mpr
    refine ⟨?_,mem_univ _⟩
    intro h
    have hh : p ∈ drop.val := by rw [h]; exact hp
    simp [drop] at hh
  have htop : a topP ≤ a drop := by
    refine mul_le_mul (hmono _ _ (erase_subset _ _)) (Real.exp_le_exp.mpr
      (neg_le_neg (edgeEnergy_mono hδ hδ1 (card_le_card (erase_subset _ _)))))
      (Real.exp_pos _).le (hm drop)
  have hbound : A ≤ 2*Real.exp 1*B := by
    have hsa : A = (∑ S ∈ U, a S) + a topP := by
      exact (sum_erase_add _ _ (mem_univ topP)).symm
    have hsb : B = ∑ S ∈ U, b S := by
      have hh := sum_erase_add (univ : Finset P.powerset) b (mem_univ topP)
      rw [show b topP = 0 from if_pos hP,add_zero] at hh
      exact hh.symm
    have hi := htop.trans (single_le_sum (s := U) (fun S _ => ha S) hdrop)
    have hh := sum_le_sum (s := U) haB
    rw [← mul_sum, ← hsb] at hh
    linarith only [hsa,hi,hh]
  refine ⟨hB, sum_le_sum (fun S _ => hl S), hbound, ?_⟩
  rw [show A-B = ∑ S, (a S - b S) by rw [sum_sub_distrib]]
  apply sum_le_sum
  intro S _
  by_cases hh : S.val.card = r
  · simp [b,hh,linkScore,hr]
  have hs := energy_step (r := r) (s := S.val.card) hδ
  let y := edgeEnergy r δ (S.val.card+1) - edgeEnergy r δ S.val.card
  have hb' : b S = a S * Real.exp (-y) := by
    dsimp [a,b,y]
    rw [if_neg hh,mul_assoc,← Real.exp_add]
    congr 2
    ring
  have hh' := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-y)) (ha S)
  rw [hb']
  dsimp [y] at hh'
  nlinarith only [hh', mul_le_mul_of_nonneg_left hs (ha S)]

private lemma product_score {L : Type*} [Fintype L] (a b u : L → ℝ) (d : ℝ) (hd : 1 ≤ d)
    (hb : ∀ i, 0 < b i) (hba : ∀ i, b i ≤ a i)
    (hu : ∀ i, 0 ≤ u i)
    (h₁ : ∀ i, a i ≤ (2*Real.exp 1)*b i)
    (h₂ : ∀ i, a i-b i ≤ a i*u i) :
    Real.log d / (8*Real.exp 1) * ((∏ i,a i)+(∏ i,b i)) ≤
      d*(∏ i,b i)+(∏ i,a i)*∑ i,u i := by
  let A := ∏ i, a i
  let B := ∏ i, b i
  let U := ∑ i, u i
  let K := 2*Real.exp 1
  have hK : 1 ≤ K := by
    dsimp [K]
    linarith [Real.one_le_exp zero_le_one]
  have hK' : 0 < K := by linarith
  have ha (i) : 0 < a i := (hb i).trans_le (hba i)
  have hA : 0 < A := prod_pos (fun i _ => ha i)
  have hB : 0 < B := prod_pos (fun i _ => hb i)
  have hAB : B ≤ A := prod_le_prod (fun i _ => (hb i).le) (fun i _ => hba i)
  have hU : 0 ≤ U := sum_nonneg (fun i _ => hu i)
  have hlog : Real.log (A/B) ≤ K*U := by
    dsimp only [A,B,U]
    rw [Real.log_div hA.ne' hB.ne',Real.log_prod (fun i _ => (ha i).ne'),
      Real.log_prod (fun i _ => (hb i).ne'),← sum_sub_distrib,mul_sum]
    apply sum_le_sum
    intro i _
    rw [← Real.log_div (ha i).ne' (hb i).ne']
    refine (Real.log_le_sub_one_of_pos (div_pos (ha i) (hb i))).trans ?_
    have h := mul_le_mul_of_nonneg_right (h₁ i) (hu i)
    have h' : (a i-b i) / b i ≤ K*u i := by
      rw [div_le_iff₀ (hb i)]
      nlinarith only [h₂ i,h]
    rwa [sub_div,div_self (hb i).ne'] at h'
  have hd0 : 0 < d := by linarith
  have hdlog := Real.log_nonneg hd
  rw [show (8 : ℝ) * Real.exp 1 = 4*K by dsimp [K]; ring]
  change Real.log d / (4*K) * (A+B) ≤ d*B+A*U
  by_cases h : Real.log d / (2*K) ≤ U
  · have hAB' : A+B ≤ 2*A := by linarith
    have hh := mul_le_mul_of_nonneg_left hAB'
      (show 0 ≤ Real.log d / (4*K) by positivity)
    have hh' := mul_le_mul_of_nonneg_left h hA.le
    have hE : Real.log d / (4*K) * (2*A) = A*(Real.log d/(2*K)) := by ring
    rw [hE] at hh
    linarith only [hh,hh',mul_nonneg hd0.le hB.le]
  · have hh : K * U ≤ Real.log d / 2 := by
      have hh := (lt_div_iff₀ (show 0 < 2*K by positivity)).mp (lt_of_not_ge h)
      linarith
    have hratio : A ≤ Real.exp (Real.log d/2)*B := by
      apply (div_le_iff₀ hB).mp
      have hh' := Real.exp_le_exp.mpr (hlog.trans hh)
      rwa [Real.exp_log (div_pos hA hB)] at hh'
    let R := Real.exp (Real.log d/2)
    have hR : 0 < R := Real.exp_pos _
    have hRd : R^2 = d := by
      dsimp [R]
      rw [sq,← Real.exp_add,show Real.log d / 2 + Real.log d / 2 = Real.log d by ring,
        Real.exp_log hd0]
    have hLogR : Real.log d / 2 ≤ R := by linarith [Real.add_one_le_exp (Real.log d / 2)]
    have hLogK : Real.log d / (4*K) ≤ R/2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [hLogR,mul_le_mul_of_nonneg_left hK hR.le]
    have hAplus : A+B ≤ 2*R*B := by
      change A ≤ R*B at hratio
      linarith
    calc
      _ ≤ (R/2)*(2*R*B) := mul_le_mul hLogK hAplus (by positivity) (by positivity)
      _ = d*B := by rw [← hRd]; ring
      _ ≤ _ := le_add_of_nonneg_right (by positivity)

private lemma additive_product_sum {L : Type*} [Fintype L] [DecidableEq L]
    {A : L → Type*} [∀ i, Fintype (A i)] (w s : (i : L) → A i → ℝ) (hw : ∀ i, (∑ a,w i a) ≠ 0) :
    (∑ x : (i : L) → A i, (∏ i, w i (x i)) * ∑ i, s i (x i)) =
      (∏ i, ∑ a,w i a) * ∑ i, (∑ a,w i a*s i a)/(∑ a,w i a) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i hi
  let r (j : L) (a : A j) := (if j = i then w j a*s j a else w j a)
  have hprod (x : (j : L) → A j) :
      (∏ j,w j (x j)) * s i (x i) = ∏ j,r j (x j) := by
    have hs : (∏ j : L, if j = i then s j (x j) else (1:ℝ)) = s i (x i) := by
      simp
    rw [← hs, ← prod_mul_distrib]
    apply prod_congr rfl
    intro j hj
    by_cases hji : j = i <;> simp [r,hji]
  simp_rw [hprod]
  rw [← Fintype.prod_sum]
  rw [← prod_mul_prod_compl ({i} : Finset L), ← prod_mul_prod_compl ({i} : Finset L)]
  simp only [prod_singleton,r,if_pos]
  have hrest : (∏ j ∈ ({i} : Finset L)ᶜ, ∑ a,r j a) =
      ∏ j ∈ ({i} : Finset L)ᶜ, ∑ a,w j a := by
    apply prod_congr rfl
    intro j hj
    have hj' : j ≠ i := by simpa using hj
    simp [r,hj']
  rw [hrest]
  field_simp [hw i]


set_option maxHeartbeats 3000000 in
private lemma local_average [Fintype X] {Q : Finset X} {C : Finset (Finset X)} {v : X}
    (hv : v ∈ Q) {r : ℕ} (hr : 2 ≤ r) {δ d : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hd : 1 ≤ d)
    (hC : ∀ e ∈ C, e ⊆ Q ∧ e.card = r+1) (hl : linear C) (ht : triangleFree C) :
    Real.log d / (8 * Real.exp 1) * (∑ I ∈ Q.powerset, weight C r δ I) ≤
      ∑ I ∈ Q.powerset, weight C r δ I * score C r δ d v I := by
  classical
  let L := incidence C v
  let P (i : L) := i.val.erase v
  let N := (univ : Finset L).biUnion P
  let O := Q \ insert v N
  let W := C.filter (fun e => v ∉ e)
  let A (i : L) := (P i).powerset
  have hL (i : L) : i.val ∈ C ∧ v ∈ i.val := mem_filter.mp i.property
  have hP (i : L) : (P i).card = r := by
    change (i.val.erase v).card = r
    rw [card_erase_of_mem (hL i).2,(hC _ (hL i).1).2]
    omega
  have hPQ (i : L) : P i ⊆ Q := (erase_subset _ _).trans (hC _ (hL i).1).1
  have hPv (i : L) : v ∉ P i := notMem_erase _ _
  have hPO (i : L) {x : X} (hx : x ∈ P i) : x ∉ O := by
    intro ho
    exact (mem_sdiff.mp ho).2 (mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ _,hx⟩))
  have hOv : v ∉ O := by simp [O]
  have hPair (i j : L) (hx : ∃ x ∈ P i, x ∈ P j) : i = j := by
    obtain ⟨x,hi,hj⟩ := hx
    by_contra hn
    have hne : i.val ≠ j.val := fun h => hn (Subtype.ext h)
    have h₁ := hl i.val (hL i).1 j.val (hL j).1 hne
    obtain ⟨hxv,hxi⟩ := mem_erase.mp hi
    have h₂ : 1 < (i.val∩j.val).card := one_lt_card.mpr
      ⟨x,mem_inter.mpr ⟨hxi,(mem_erase.mp hj).2⟩,
        v,mem_inter.mpr ⟨(hL i).2,(hL j).2⟩,hxv⟩
    omega
  let meet (e : Finset X) (i : L) := (e ∩ P i).Nonempty
  have hMeet (e) (he : e ∈ W) (i j : L) (hi : meet e i) (hj : meet e j) : i = j := by
    obtain ⟨x,hx⟩ := hi
    obtain ⟨y,hy⟩ := hj
    obtain ⟨hxe,hxi⟩ := mem_inter.mp hx
    obtain ⟨hye,hyj⟩ := mem_inter.mp hy
    by_contra hij
    have hxy : x ≠ y := by
      intro heq
      exact hij (hPair i j ⟨x,hxi,heq ▸ hyj⟩)
    have hve := (mem_filter.mp he).2
    exact ht e (mem_filter.mp he).1 i.val (hL i).1 j.val (hL j).1
      (fun hh => hve (hh ▸ (hL i).2)) (fun hh => hij (Subtype.ext hh))
      (fun hh => hve (hh ▸ (hL j).2))
      x (mem_inter.mpr ⟨hxe,(mem_erase.mp hxi).2⟩)
      v (mem_inter.mpr ⟨(hL i).2,(hL j).2⟩)
      y (mem_inter.mpr ⟨(mem_erase.mp hyj).2,hye⟩)
      (mem_erase.mp hxi).1 (mem_erase.mp hyj).1.symm hxy.symm
  let own (e : Finset X) : Option L := if h : ∃ i, meet e i then some h.choose else none
  have hOwn (e) (he : e ∈ W) (i : L) (hi : meet e i) : own e = some i := by
    have h : ∃ j, meet e j := ⟨i,hi⟩
    dsimp only [own]
    rw [dif_pos h,hMeet e he h.choose i h.choose_spec hi]
  let mk (T : Finset X) (b : Bool) (σ : (i : L) → A i) :=
    (if b then {v} else ∅) ∪ T ∪ (univ : Finset L).biUnion (fun i => (σ i).val)
  have memMk (T) (b : Bool) (σ : (i : L) → A i) (x : X) :
      x ∈ mk T b σ ↔ (x = v ∧ b = true) ∨ x ∈ T ∨ ∃ i, x ∈ (σ i).val := by
    cases b <;> simp [mk]
  have hσ {σ : (i : L) → A i} (i : L) : (σ i).val ⊆ P i :=
    mem_powerset.mp (σ i).property
  have mkV {T} (hT : T ⊆ O) (b) (σ) : v ∈ mk T b σ ↔ b = true := by
    rw [memMk]
    simp only [true_and]
    exact ⟨fun h => h.elim id (fun h => h.elim (fun h => (hOv (hT h)).elim)
      (fun ⟨i,hi⟩ => (hPv i (hσ i hi)).elim)), Or.inl⟩
  have mkP {T} (hT : T ⊆ O) (b) (σ) (i : L) {x : X} (hx : x ∈ P i) :
      x ∈ mk T b σ ↔ x ∈ (σ i).val := by
    rw [memMk]
    constructor
    · rintro (⟨he,_⟩ | he | ⟨j,hj⟩)
      · exact ((mem_erase.mp hx).1 he).elim
      · exact (hPO i hx (hT he)).elim
      · have : j = i := hPair j i ⟨x,hσ j hj,hx⟩
        subst j
        exact hj
    · exact fun h => Or.inr (Or.inr ⟨i,h⟩)
  have mkO {T} (hT : T ⊆ O) (b) (σ) : mk T b σ ∩ O = T := by
    ext x
    rw [mem_inter,memMk]
    exact ⟨fun ⟨h,hO⟩ => h.elim (fun ⟨h,_⟩ => (hOv (h ▸ hO)).elim)
      (fun h => h.elim id (fun ⟨i,hi⟩ => (hPO i (hσ i hi) hO).elim)),
      fun h => ⟨Or.inr (Or.inl h),hT h⟩⟩
  have mkQ {T} (hT : T ⊆ O) (b) (σ) : mk T b σ ⊆ Q := by
    intro x hx
    rcases (memMk T b σ x).mp hx with ⟨rfl,_⟩ | hh | ⟨i,hi⟩
    · exact hv
    · exact (mem_sdiff.mp (hT hh)).1
    · exact hPQ i (hσ i hi)
  have hstarInter {T} (hT : T ⊆ O) (b : Bool) (σ) (i : L) :
      i.val ∩ mk T b σ = if b then insert v (σ i).val else (σ i).val := by
    ext x
    by_cases hx : x = v
    · subst x
      have hh := mkV hT b σ
      have hi : v ∉ (σ i).val := fun h => hPv i (hσ i h)
      cases b <;> simp [mem_inter,(hL i).2,hh,hi]
    · have hp : x ∈ i.val ↔ x ∈ P i := by simp [P,hx]
      rw [mem_inter,hp]
      have he : x ∈ P i ∧ x ∈ mk T b σ ↔ x ∈ (σ i).val :=
        ⟨fun ⟨hp',hm⟩ => (mkP hT b σ i hp').mp hm,
          fun hm => ⟨hσ i hm,(mkP hT b σ i (hσ i hm)).mpr hm⟩⟩
      cases b <;> simpa [hx] using he
  let m (T : Finset X) (i : L) (S : A i) :=
    ∏ e ∈ W.filter (fun e => own e = some i), edgeWeight r δ e (T ∪ S.val)
  let a (T : Finset X) (i : L) (S : A i) :=
    m T i S * Real.exp (-edgeEnergy r δ S.val.card)
  let f (T : Finset X) (i : L) (S : A i) :=
    if S.val.card = r then 0 else m T i S * Real.exp (-edgeEnergy r δ (S.val.card+1))
  let k (T : Finset X) := ∏ e ∈ W.filter (fun e => own e = none), edgeWeight r δ e T
  have hWeight {T} (hT : T ⊆ O) (b : Bool) (σ : (i : L) → A i) :
      weight C r δ (mk T b σ) = k T * ∏ i, (if b then f T i (σ i) else a T i (σ i)) := by
    have hcong (e I J : Finset X) (h : ∀ x ∈ e, x ∈ I ↔ x ∈ J) :
        edgeWeight r δ e I = edgeWeight r δ e J := by
      have h₁ : e ⊆ I ↔ e ⊆ J := ⟨fun hi x hx => (h x hx).mp (hi hx),
        fun hj x hx => (h x hx).mpr (hj hx)⟩
      have h₂ : e ∩ I = e ∩ J := by
        ext x
        rw [mem_inter,mem_inter]
        exact and_congr_right (h x)
      simp [edgeWeight,h₁,h₂]
    have hAway (e) (he : e ∈ W) (x) (hx : x ∈ e) :
        x ∈ mk T b σ ↔ x ∈ T ∨ ∃ i, own e = some i ∧ x ∈ (σ i).val := by
      rw [memMk]
      constructor
      · rintro (⟨rfl,_⟩ | ht | ⟨i,hi⟩)
        · exact ((mem_filter.mp he).2 hx).elim
        · exact Or.inl ht
        · exact Or.inr ⟨i,hOwn e he i ⟨x,mem_inter.mpr ⟨hx,hσ i hi⟩⟩,hi⟩
      · rintro (ht | ⟨i,_,hi⟩)
        · exact Or.inr (Or.inl ht)
        · exact Or.inr (Or.inr ⟨i,hi⟩)
    have ha' : (∏ e ∈ W, edgeWeight r δ e (mk T b σ)) = k T * ∏ i, m T i (σ i) := by
      rw [← Finset.prod_fiberwise W own,Fintype.prod_option]
      congr 1
      · apply prod_congr rfl
        intro e he
        obtain ⟨he,hh⟩ := mem_filter.mp he
        apply hcong
        intro x hx
        rw [hAway e he x hx]
        simp [hh]
      · apply prod_congr rfl
        intro i _
        apply prod_congr rfl
        intro e he
        obtain ⟨he,hh⟩ := mem_filter.mp he
        apply hcong
        intro x hx
        rw [hAway e he x hx]
        simp [hh]
    have hs (i : L) : edgeWeight r δ i.val (mk T b σ) =
        if b then (if (σ i).val.card = r then 0 else
          Real.exp (-edgeEnergy r δ ((σ i).val.card+1))) else
          Real.exp (-edgeEnergy r δ (σ i).val.card) := by
      cases b with
      | false =>
        have hno : ¬ i.val ⊆ mk T false σ :=
          fun hs => by simpa [mkV hT false σ] using hs (hL i).2
        simp [edgeWeight,hno,hstarInter hT]
      | true =>
        have hcard : (i.val∩mk T true σ).card = (σ i).val.card+1 := by
          rw [hstarInter hT]
          simp [card_insert_of_notMem (fun h => hPv i (hσ i h))]
        have hiff : i.val ⊆ mk T true σ ↔ (σ i).val.card = r := by
          constructor
          · intro h
            have hh := inter_eq_left.mpr h
            rw [hh,(hC _ (hL i).1).2] at hcard
            omega
          · intro h
            have hsub : i.val ∩ mk T true σ ⊆ i.val := inter_subset_left
            have heq := eq_of_subset_of_card_le hsub
              (by rw [hcard,h,(hC _ (hL i).1).2])
            exact heq ▸ inter_subset_right
        simp [edgeWeight,hiff,hcard]
    rw [weight_prod, ← prod_filter_not_mul_prod_filter C (fun e => v ∈ e)]
    change (∏ e ∈ W, _) * (∏ e ∈ L, _) = _
    rw [ha', ← prod_coe_sort L (fun e => edgeWeight r δ e (mk T b σ)),
      mul_assoc, ← prod_mul_distrib]
    apply congrArg (k T * ·)
    apply prod_congr rfl
    intro i _
    rw [hs i]
    cases b <;> simp [a,f,mul_ite]
  have hScore {T} (hT : T ⊆ O) (b : Bool) (σ : (i : L) → A i) :
      score C r δ d v (mk T b σ) =
        if b then d else ∑ i, linkScore r δ (σ i).val.card := by
    unfold score
    cases b
    · have hnot : v ∉ mk T false σ := by simp [mkV hT]
      simp only [hnot,Bool.false_eq_true,if_false]
      rw [show incidence C v = L from rfl, ← sum_coe_sort]
      exact sum_congr rfl (fun i _ => by rw [hstarInter hT]; rfl)
    · have hmem : v ∈ mk T true σ := (mkV hT true σ).mpr rfl
      simp [hmem]
  have htag (I) (_ : I ∈ Q.powerset) : I ∩ O ∈ O.powerset :=
    mem_powerset.mpr inter_subset_right
  rw [← sum_fiberwise_of_maps_to htag (fun I => weight C r δ I),
    ← sum_fiberwise_of_maps_to htag (fun I => weight C r δ I * score C r δ d v I),mul_sum]
  apply sum_le_sum
  intro T hT
  let S := Q.powerset.filter (fun I => I ∩ O = T)
  have hTsub := mem_powerset.mp hT
  by_cases hTind : independent C T
  swap
  · have hz (I) (hi : I ∈ S) : weight C r δ I = 0 := by
      have hTI : T ⊆ I := (mem_filter.mp hi).2 ▸ inter_subset_left
      rw [weight,if_neg (fun h => hTind (fun e he hs => h e he (hs.trans hTI)))]
    change _ * (∑ I ∈ S, _) ≤ ∑ I ∈ S, _
    rw [sum_eq_zero hz, sum_eq_zero (fun I hi => by rw [hz I hi,zero_mul]),
      mul_zero]
  let join (w : Bool × ((i : L) → A i)) : S :=
    ⟨mk T w.1 w.2,mem_filter.mpr ⟨mem_powerset.mpr (mkQ hTsub _ _),mkO hTsub _ _⟩⟩
  let read (I : S) : Bool × ((i : L) → A i) :=
    (decide (v ∈ I.val), fun i => ⟨I.val∩P i,mem_powerset.mpr inter_subset_right⟩)
  have hRead : Function.LeftInverse read join := by
    rintro ⟨b,σ⟩
    apply Prod.ext
    · change decide (v ∈ mk T b σ) = b
      cases b <;> simp [mkV hTsub]
    · funext i
      apply Subtype.ext
      ext x
      change x ∈ mk T b σ ∩ P i ↔ x ∈ (σ i).val
      exact ⟨fun hi => (mkP hTsub b σ i (mem_inter.mp hi).2).mp (mem_inter.mp hi).1,
        fun hi => mem_inter.mpr ⟨(mkP hTsub b σ i (hσ i hi)).mpr hi,hσ i hi⟩⟩
  have hJoin : Function.RightInverse read join := by
    intro I
    apply Subtype.ext
    ext x
    change x ∈ mk T (decide (v ∈ I.val))
      (fun i => ⟨I.val∩P i,mem_powerset.mpr inter_subset_right⟩) ↔ x ∈ I.val
    rw [memMk,decide_eq_true_eq]
    have hI := mem_filter.mp I.property
    constructor
    · rintro (⟨rfl,h⟩ | hx | ⟨i,hi⟩)
      · exact h
      · rw [← hI.2] at hx
        exact (mem_inter.mp hx).1
      · exact (mem_inter.mp hi).1
    · intro hx
      by_cases hxv : x = v
      · exact Or.inl ⟨hxv,hxv ▸ hx⟩
      by_cases hxN : x ∈ N
      · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hxN
        exact Or.inr (Or.inr ⟨i,mem_inter.mpr ⟨hx,hi⟩⟩)
      · apply Or.inr ∘ Or.inl
        rw [← hI.2]
        exact mem_inter.mpr ⟨hx,mem_sdiff.mpr ⟨mem_powerset.mp hI.1 hx,
          by simp [hxv,hxN]⟩⟩
  let E : (Bool × ((i : L) → A i)) ≃ S := ⟨join,read,hRead,hJoin⟩
  have reindex (g : Finset X → ℝ) :
      (∑ I ∈ S,g I) = ∑ z : Bool × ((i : L) → A i), g (mk T z.1 z.2) := by
    rw [← sum_coe_sort]
    exact (Fintype.sum_equiv E (fun z => g (mk T z.1 z.2)) (fun I => g I.val)
      (fun _ => rfl)).symm
  change _ * (∑ I ∈ S, _) ≤ ∑ I ∈ S, _
  rw [reindex,reindex]
  simp only [Fintype.sum_prod_type,hWeight hTsub,hScore hTsub]
  rw [Fintype.univ_bool]
  simp only [sum_insert (by decide : true ∉ ({false} : Finset Bool)), sum_singleton,
    Bool.false_eq_true,if_false]
  -- Each product of petal masses is a finite sum over the choices in those petals.
  let aa (i : L) := ∑ S, a T i S
  let bb (i : L) := ∑ S, f T i S
  let g (i : L) (S : A i) := linkScore r δ S.val.card
  let uu (i : L) := (∑ S, a T i S * g i S) / aa i
  have hm (i : L) (S : A i) : 0 ≤ m T i S :=
    prod_nonneg (fun _ _ => edgeWeight_nonneg _ _ _ _)
  have hm₀ (i : L) : 0 < m T i ⟨∅,by simp [A]⟩ := by
    apply prod_pos
    intro e he
    have he' : e ∈ C := (mem_filter.mp (mem_filter.mp he).1).1
    simp [edgeWeight,hTind e he']; positivity
  have hmmono (i : L) (S R : A i) (h : S.val ⊆ R.val) : m T i R ≤ m T i S :=
    prod_le_prod (fun _ _ => edgeWeight_nonneg _ _ _ _)
      (fun e _ => edgeWeight_antitone hδ.le hδ1 e
        (union_subset subset_union_left (h.trans subset_union_right)))
  have hp (i : L) := petal_estimate (hP i) (by omega : 0 < r) hδ.le hδ1 (m T i)
    (hm i) (hm₀ i) (hmmono i)
  have hpa (i : L) : 0 < aa i := (hp i).1.trans_le (hp i).2.1
  have huu (i : L) : 0 ≤ uu i := by
    apply div_nonneg _ (hpa i).le
    exact sum_nonneg (fun j _ => mul_nonneg (by dsimp [a]; positivity [hm i j])
      (linkScore_nonneg hδ.le))
  have hineq (i : L) : aa i-bb i ≤ aa i*uu i := by
    have h := (hp i).2.2.2
    have h' : aa i * uu i = ∑ S, a T i S * g i S := by
      dsimp [uu]
      field_simp [(hpa i).ne']
    exact h'.symm ▸ h
  have hprod := product_score aa bb uu d hd (fun i => (hp i).1)
    (fun i => (hp i).2.1) huu (fun i => (hp i).2.2.1) hineq
  have hadd := additive_product_sum (a T) g (fun i => (hpa i).ne')
  have hk : 0 ≤ k T := prod_nonneg (fun _ _ => edgeWeight_nonneg _ _ _ _)
  have hcalc := mul_le_mul_of_nonneg_left hprod hk
  have haTot : (∑ σ : (i : L) → A i, k T * ∏ i, a T i (σ i)) = k T * ∏ i, aa i := by
    rw [← mul_sum, ← Fintype.prod_sum]
  have hbTot : (∑ σ : (i : L) → A i, k T * ∏ i, f T i (σ i)) = k T * ∏ i, bb i := by
    rw [← mul_sum, ← Fintype.prod_sum]
  have haScore : (∑ σ : (i : L) → A i, (k T * ∏ i, a T i (σ i)) * ∑ i,g i (σ i)) =
      k T * ((∏ i,aa i) * ∑ i, uu i) := by
    simp_rw [mul_assoc]
    rw [← mul_sum,hadd]
  have hbScore : (∑ σ : (i : L) → A i, (k T * ∏ i, f T i (σ i)) * d) =
      k T * (d * ∏ i,bb i) := by
    rw [← sum_mul, hbTot]
    ring
  change _ * ((∑ σ : (i : L) → A i, k T * ∏ i, f T i (σ i)) +
      (∑ σ : (i : L) → A i, k T * ∏ i, a T i (σ i))) ≤
      (∑ σ : (i : L) → A i, (k T * ∏ i, f T i (σ i)) * d) +
      (∑ σ : (i : L) → A i, (k T * ∏ i, a T i (σ i)) * ∑ i,g i (σ i))
  rw [haTot,hbTot,haScore,hbScore]
  calc
    _ = k T * (Real.log d / (8*Real.exp 1) * ((∏ i,aa i)+(∏ i,bb i))) := by ring
    _ ≤ k T * (d*(∏ i,bb i)+(∏ i,aa i)*∑ i,uu i) := hcalc
    _ = _ := by ring

set_option maxHeartbeats 1500000 in
private lemma independent_growth (r : ℕ) (hr : 2 ≤ r) (B : ℝ) (hB : 1 ≤ B) :
    ∃ d₀ : ℝ, ∀ {d : ℝ}, d₀ ≤ d → ∀ {X : Type} [Fintype X] [DecidableEq X]
      {Q : Finset X} {C : Finset (Finset X)},
      Q.Nonempty → (∀ e ∈ C, e ⊆ Q ∧ e.card = r + 1) →
      (∀ v ∈ Q, ((incidence C v).card : ℝ) ≤ d^r) →
      linear C → triangleFree C →
      ∃ I ⊆ Q, independent C I ∧ B * (Q.card : ℝ) / d < I.card := by
  let c := 8 * Real.exp 1
  let a := 2*c*(r+1 : ℝ)*B
  let K := B + (r+1 : ℝ)*a^(r-1)*B + (r+1 : ℝ)*B/a
  have hc : 0 < c := by positivity
  have hB0 : 0 < B := by linarith
  have ha : 0 < a := by positivity
  have hK : 0 ≤ K := by positivity
  refine ⟨max (max a B) (Real.exp (2*c*(K+1))), ?_⟩
  intro d hd₀ X _ _ Q C hQ hC hdeg hl ht
  classical
  have hdB : B ≤ d := (le_max_right a B).trans ((le_max_left _ _).trans hd₀)
  have hda : a ≤ d := (le_max_left a B).trans ((le_max_left _ _).trans hd₀)
  have hd : 0 < d := hB0.trans_le hdB
  have hd1 : 1 ≤ d := hB.trans hdB
  have hdlog : 2*c*(K+1) ≤ Real.log d := by
    simpa using Real.log_le_log (Real.exp_pos (2*c*(K+1)))
      ((le_max_right (max a B) _).trans hd₀)
  let δ := a/d
  have hδ : 0 < δ := div_pos ha hd
  have hδ1 : δ ≤ 1 := (div_le_one hd).mpr hda
  let N := (Q.card : ℝ)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast card_pos.mpr hQ
  let m := B*N/d
  have hm : 0 < m := by positivity
  have hmN : m ≤ N := by
    dsimp [m]
    rw [div_le_iff₀ hd]
    linarith only [mul_le_mul_of_nonneg_right hdB hN.le]
  by_contra! hsmall
  let S := Q.powerset.filter (independent C)
  let z := energy C r δ
  let w := weight C r δ
  let Z := ∑ I ∈ Q.powerset, w I
  have hS (I : Finset X) (hI : I ∈ S) : (I.card : ℝ) ≤ m :=
    hsmall I (mem_powerset.mp (mem_filter.mp hI).1) (mem_filter.mp hI).2
  have hS0 : (∅ : Finset X) ∈ S := by
    apply mem_filter.mpr
    refine ⟨by simp, ?_⟩
    intro e he h
    have he' := (hC e he).2
    have hh := card_le_card h
    rw [card_empty] at hh
    omega
  have hz0 : z ∅ = 0 := by simp [z,energy,edgeEnergy]
  have hw (I : Finset X) : 0 ≤ w I := by
    unfold w weight
    split <;> positivity
  have hSum (g : Finset X → ℝ) :
      (∑ I ∈ Q.powerset, w I * g I) = ∑ I ∈ S, Real.exp (-z I) * g I := by
    rw [sum_filter]
    apply sum_congr rfl
    intro I hI
    by_cases hIc : independent C I <;> simp [w,weight,z,hIc]
  have hZ1 : 1 ≤ Z := by
    have hh := hSum (fun _ => 1)
    simp only [mul_one] at hh
    rw [show Z = _ from hh]
    have h := single_le_sum (s := S) (f := fun I => Real.exp (-z I))
      (fun I _ => (Real.exp_pos _).le) hS0
    simpa [hz0] using h
  have hE : (∑ I ∈ Q.powerset, w I * z I) ≤ Z * Real.log (S.card : ℝ) := by
    rw [hSum]
    have hh := hSum (fun _ => 1)
    simp only [mul_one] at hh
    rw [show Z = _ from hh]
    exact energy_bound S z ⟨∅,hS0,hz0⟩
  have hCount : Real.log (S.card : ℝ) ≤ m * (1 + Real.log d) := by
    have hsc : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨∅,hS0⟩)
    have hcard : (S.card : ℝ) ≤ ((Q.powerset.filter fun T => (T.card : ℝ) ≤ m).card : ℝ) := by
      exact_mod_cast card_le_card (show S ⊆ _ from fun I hI =>
        mem_filter.mpr ⟨(mem_filter.mp hI).1,hS I hI⟩)
    have hu := Real.log_le_log hsc (hcard.trans
      (Erdos59R2.card_small_subsets_le Q m hm hmN))
    change Real.log (S.card : ℝ) ≤ Real.log ((Real.exp 1 * N / m)^m) at hu
    rw [Real.log_rpow (by positivity), Real.log_div (by positivity : Real.exp 1 * N ≠ 0) hm.ne',
      Real.log_mul (Real.exp_pos _).ne' hN.ne', Real.log_exp] at hu
    have hf : N / m ≤ d := by
      rw [div_le_iff₀ hm]
      have h := mul_le_mul_of_nonneg_right hB hN.le
      have hh : d*m = B*N := by dsimp [m]; field_simp
      rw [hh]
      simpa using h
    have hh := Real.log_le_log (div_pos hN hm) hf
    rw [Real.log_div hN.ne' hm.ne'] at hh
    exact hu.trans (mul_le_mul_of_nonneg_left (by linarith) hm.le)
  have hSumLower : (N * (Real.log d/c)) * Z ≤
      ∑ v ∈ Q, ∑ I ∈ Q.powerset, w I * score C r δ d v I := by
    rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro v hv
    exact local_average hv hr hδ hδ1 hd1 hC hl ht
  have hU (I : Finset X) (hI : I ∈ Q.powerset) :
      w I * ∑ v ∈ Q, score C r δ d v I ≤
        w I * ((d + (r+1 : ℝ)*δ^(r-1)*d^r)*m + ((r+1 : ℝ)/δ)*z I) := by
    by_cases h : independent C I
    · apply mul_le_mul_of_nonneg_left _ (hw I)
      refine (score_upper (mem_powerset.mp hI) hδ hδ1 hC hdeg).trans ?_
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hS I (mem_filter.mpr ⟨hI,h⟩)) (by positivity)) le_rfl
    · simp [w,weight,h]
  rw [sum_comm] at hSumLower
  simp_rw [← mul_sum] at hSumLower
  have hSumUpper := sum_le_sum (fun I hI => hU I hI)
  simp_rw [mul_add, ← mul_assoc, mul_comm (w _) ((r+1 : ℝ)/δ),
    mul_assoc ((r+1 : ℝ)/δ)] at hSumUpper
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum] at hSumUpper
  change _ ≤ Z * (d + (r+1 : ℝ)*δ^(r-1)*d^r)*m +
    ((r+1 : ℝ)/δ) * ∑ I ∈ Q.powerset, w I * z I at hSumUpper
  have hCoef : 0 ≤ (r+1 : ℝ)/δ := by positivity
  have hUpper := hSumUpper.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hE.trans (mul_le_mul_of_nonneg_left hCount (by linarith : 0 ≤ Z))) hCoef))
  have hMain : N * (Real.log d/c) ≤
      (d + (r+1 : ℝ)*δ^(r-1)*d^r)*m + ((r+1 : ℝ)/δ)*(m*(1+Real.log d)) := by
    apply (mul_le_mul_iff_right₀ (by linarith : 0 < Z)).mp
    convert hSumLower.trans hUpper using 1 <;> ring
  have hpow : δ^(r-1)*d^r = a^(r-1)*d := by
    have hh : r = (r-1)+1 := by omega
    rw [show d^r = d^(r-1)*d from by conv_lhs => rw [hh]; rw [pow_succ]]
    dsimp [δ]
    rw [div_pow]
    field_simp
  have hconst : (r+1 : ℝ)*B/a = 1/(2*c) := by
    dsimp [a]
    field_simp
  rw [mul_assoc (r+1 : ℝ), hpow] at hMain
  have hRHS : (d + (r+1 : ℝ)*(a^(r-1)*d))*m + ((r+1 : ℝ)/δ)*(m*(1+Real.log d)) =
      N*(K + Real.log d/(2*c)) := by
    dsimp only [m,δ,K]
    rw [show Real.log d / (2*c) = ((r+1 : ℝ)*B/a)*Real.log d by rw [hconst]; ring]
    field_simp
    ring
  rw [hRHS] at hMain
  have hh : Real.log d / c ≤ K + Real.log d / (2*c) :=
    (mul_le_mul_iff_left₀ hN).mp (by simpa only [mul_comm N] using hMain)
  have heq : Real.log d / c = 2 * (Real.log d / (2*c)) := by ring
  have hlast : Real.log d ≤ K*(2*c) := (div_le_iff₀ (by positivity)).mp (by linarith)
  nlinarith only [hlast,hdlog,hc]

end Weighted

/-- At fixed uniformity, locally sparse hypergraphs of maximum degree at most `d^r`
have independent sets of size greater than any prescribed constant times `|Q|/d`
once `d` is large enough. -/
private lemma large_independent (r : ℕ)
    (hr : 2 ≤ r) (B : ℝ) :
    ∃ d₀ : ℝ, ∀ {d : ℝ}, d₀ ≤ d → ∀ {X : Type} [Fintype X] [DecidableEq X]
      {Q : Finset X} {C : Finset (Finset X)},
      Q.Nonempty → (∀ e ∈ C, e ⊆ Q ∧ e.card = r + 1) →
      (∀ v ∈ Q, ((incidence C v).card : ℝ) ≤ d^r) →
      linear C → triangleFree C →
      ∃ I ⊆ Q, (∀ e ∈ C, ¬ e ⊆ I) ∧ B * (Q.card : ℝ) / d < I.card := by
  have hm : 1 ≤ max B 1 := le_max_right _ _
  obtain ⟨d₀, h⟩ := independent_growth r hr (max B 1) hm
  refine ⟨max d₀ 1, ?_⟩
  intro d hd X _ _ Q C hQ hC hD hl ht
  obtain ⟨I,hIQ,hI,hlarge⟩ := h ((le_max_left d₀ 1).trans hd) hQ hC hD hl ht
  have hd' : 0 < d := zero_lt_one.trans_le ((le_max_right d₀ 1).trans hd)
  refine ⟨I,hIQ,hI,?_⟩
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left B 1) (Nat.cast_nonneg _)) hd'.le).trans_lt hlarge

private lemma ncard_le_extremal {V W : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {J : SimpleGraph W} (h : J.Free G) :
    G.edgeSet.ncard ≤ extremalNumber (Fintype.card V) J := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  exact card_edgeFinset_le_extremalNumber h

set_option maxHeartbeats 2500000 in
/-- At the deletion exponent a strictly balanced graph with at least three edges has an
unbounded ratio of its extremal number to the corresponding power of the vertex count. -/
private lemma strict_extremal_lower {V : Type*} [Fintype V] [DecidableEq V]
    (J : SimpleGraph V) (b : ℝ) (hb : 0 < b) (he : 3 ≤ J.edgeFinset.card)
    (hv : vertices J.edgeFinset = univ)
    (hscale : b * ((J.edgeFinset.card : ℝ) - 1) = (Fintype.card V : ℝ) - 2)
    (hstrict : ∀ G ⊂ J.edgeFinset, 2 ≤ G.card →
      b * ((G.card : ℝ) - 1) < ((vertices G).card : ℝ) - 2)
    (A : ℝ) (hA : 0 < A) :
    ∃ n : ℕ, 0 < n ∧ A * (n : ℝ) ^ (2 - b) < (extremalNumber n J : ℝ) := by
  classical
  let e := J.edgeFinset.card
  let r := e - 1
  let v := Fintype.card V
  have hre : r + 1 = e := by dsimp [r,e]; omega
  have hr : 2 ≤ r := by omega
  have heR : (1 : ℝ) ≤ e := by exact_mod_cast (show 1 ≤ e by omega)
  have heR0 : (0 : ℝ) < e := by linarith
  let gap (T : Finset (Sym2 V)) := defect b T - (2 - b)
  let L := J.edgeFinset.powerset.filter (fun T => T ⊂ J.edgeFinset ∧ 2 ≤ T.card)
  let L' := insert (1 : ℝ) (L.image gap)
  obtain ⟨ε, hεL, hmin⟩ := Finset.exists_min_image L' id ⟨1, by simp [L']⟩
  have hε : 0 < ε := by
    rcases mem_insert.mp hεL with rfl | h
    · norm_num
    obtain ⟨T, hT, rfl⟩ := mem_image.mp h
    have hh := (mem_filter.mp hT).2
    have hs := hstrict T hh.1 hh.2
    change 0 < defect b T - (2 - b)
    unfold defect
    linarith
  have hgap (T : Finset (Sym2 V)) (hT : T ⊂ J.edgeFinset) (hc : 2 ≤ T.card) :
      2 - b + ε ≤ defect b T := by
    have ht : T ∈ L := mem_filter.mpr ⟨mem_powerset.mpr hT.le,hT,hc⟩
    have h := hmin (gap T) (mem_insert_of_mem (mem_image_of_mem gap ht))
    change ε ≤ defect b T - (2 - b) at h
    linarith
  have hJdef : defect b J.edgeFinset = 2 - b := by
    rw [defect, hv, card_univ]
    linarith
  let B := 128 * (e : ℝ) * A
  obtain ⟨d₀, hInd⟩ := large_independent r hr B
  -- The degree cutoff grows with the constant multiplier in the host density.
  let x := max 1 d₀
  have hx1 : 1 ≤ x := le_max_left _ _
  have hx : 0 < x := by linarith
  let d := 16 * (e : ℝ) * x
  have hd : 0 < d := by positivity
  have hd₀ : d₀ ≤ d := by
    have h : 1 ≤ 16 * (e : ℝ) := by linarith
    exact (le_max_right 1 d₀).trans (le_mul_of_one_le_left hx.le h)
  let D := d^r
  have hD : 0 < D := by positivity
  have hDX : 16 * (e : ℝ) * x^r ≤ D := by
    dsimp [D,d]
    rw [mul_pow]
    have h : 1 ≤ 16 * (e : ℝ) := by linarith
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ h (by omega)) (by positivity)
  have hpBound : ∀ᶠ n : ℕ in Filter.atTop, x * (n : ℝ)^(-b) ≤ 1 := by
    have h := ((tendsto_rpow_neg_atTop hb).comp tendsto_natCast_atTop_atTop).const_mul x
    have h' : Filter.Tendsto (fun n : ℕ => x * (n : ℝ)^(-b)) Filter.atTop (𝓝 0) := by
      simpa using h
    exact ((tendsto_order.1 h').2 1 zero_lt_one).mono (fun _ hn => hn.le)
  obtain ⟨n, hn, hp1, hBad⟩ := (show ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ n ∧
      x * (n : ℝ)^(-b) ≤ 1 ∧ _ from
    (Filter.eventually_ge_atTop (2 : ℕ)).and (hpBound.and
      (eventually_bad_cost x b ε hx hε (3*v) (3*e)))).exists
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let p := x * (n : ℝ)^(-b)
  let M := x * (n : ℝ)^(2-b)
  have hM : 0 < M := by positivity
  let Q := (⊤ : SimpleGraph (Fin n)).edgeFinset
  let C := (univ : Finset (V ↪ Fin n)).image (fun f => J.edgeFinset.map f.sym2Map)
  let Bad := Q.powerset.filter (fun T => 1 ≤ T.card ∧ (vertices T).card ≤ 3*v ∧
    T.card ≤ 3*e ∧ defect b T ≤ 2-b-ε)
  have hBad' (T) (hT : T ∈ Bad) :
      T ⊆ Q ∧ T.Nonempty := by
    exact ⟨mem_powerset.mp (mem_filter.mp hT).1,
      card_pos.mp (mem_filter.mp hT).2.1⟩
  have hBcost : ∑ T ∈ Bad, p^T.card ≤ M/16 :=
    hBad Bad (fun _ hT => (mem_filter.mp hT).2.2)
  have hC (T) (hT : T ∈ C) :
      T ⊆ Q ∧ T.card = e ∧ (vertices T).card = v ∧ defect b T = 2-b := by
    obtain ⟨f, _, rfl⟩ := mem_image.mp hT
    refine ⟨?_, card_map _, ?_, (defect_map _ _ _).trans hJdef⟩
    · intro a ha
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
      have hnd := SimpleGraph.not_isDiag_of_mem_edgeSet _ (mem_edgeFinset.mp hu)
      have hd' : ¬ (f.sym2Map u).IsDiag := by
        simpa [Function.Embedding.sym2Map_apply, Sym2.isDiag_map f.injective] using hnd
      rw [mem_edgeFinset, edgeSet_top]
      exact hd'
    · rw [vertices_map, card_map, hv, card_univ]
  have hCsub (T U) (hT : T ∈ C) (hU : U ⊆ T) (hu : U.Nonempty) :
      2-b ≤ defect b U ∧ (U ⊂ T → 2 ≤ U.card → 2-b+ε ≤ defect b U) := by
    obtain ⟨f, _, rfl⟩ := mem_image.mp hT
    obtain ⟨S, hSJ, hS⟩ := exists_preimage_edges f hU
    subst U
    rw [defect_map]
    have h1 : 1 ≤ S.card := by simpa using card_pos.mpr hu
    by_cases hfull : S = J.edgeFinset
    · subst S
      simp [hJdef]
    have hproper : S ⊂ J.edgeFinset := ssubset_of_subset_of_ne hSJ hfull
    by_cases h2 : 2 ≤ S.card
    · have h := hgap _ hproper h2
      exact ⟨(by linarith), fun _ _ => h⟩
    have hOne : S.card = 1 := by omega
    obtain ⟨a,rfl⟩ := card_eq_one.mp hOne
    rw [defect_singleton _ _ (not_isDiag_of_mem_edgeSet J
      (mem_edgeFinset.mp (hSJ (mem_singleton_self _))))]
    exact ⟨le_rfl, fun _ hc => by simp at hc⟩
  have hQ : (n : ℝ)^2 ≤ 4 * (Q.card : ℝ) := by
    dsimp [Q]
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.cast_choose_two]
    have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith only [mul_nonneg hn0.le (show 0 ≤ (n : ℝ)-2 by linarith)]
  have hMscale : (n : ℝ)^2 * p = M := by
    dsimp [p,M]
    rw [sub_eq_add_neg, Real.rpow_add hn0, Real.rpow_two]
    ring
  have hMp : M/4 ≤ (Q.card : ℝ)*p := by
    have h := mul_le_mul_of_nonneg_right hQ (show 0 ≤ p by positivity)
    rw [hMscale, mul_assoc] at h
    linarith
  have hCard : (C.card : ℝ) ≤ (n : ℝ)^v := by
    have h := card_image_le (f := fun f : V ↪ Fin n => J.edgeFinset.map f.sym2Map)
      (s := (univ : Finset (V ↪ Fin n)))
    have hh := Fintype.card_le_of_injective (fun f : V ↪ Fin n => (f : V → Fin n))
      (fun a c hac => Function.Embedding.ext (congrFun hac))
    rw [Fintype.card_fun, Fintype.card_fin] at hh
    exact_mod_cast h.trans (by simpa [v] using hh)
  have hscale' : (v : ℝ) - b * e = 2 - b := by
    change b * ((e : ℝ) - 1) = (v : ℝ) - 2 at hscale
    linarith
  have hcopies : (n : ℝ)^v * p^e = x^r * M := by
    dsimp [p,M]
    rw [mul_pow, ← Real.rpow_mul_natCast hn0.le, ← Real.rpow_natCast]
    calc
      _ = x^e * (n : ℝ)^((v : ℝ) + (-b) * e) := by rw [Real.rpow_add hn0]; ring
      _ = _ := by
        rw [show (v : ℝ) + (-b) * (e : ℝ) = 2-b by linarith]
        rw [← hre, pow_succ]
        ring
  have hCcost : (e : ℝ)/D * ((C.card : ℝ)*p^e) ≤ M/16 := by
    have hE := mul_le_mul_of_nonneg_right hCard (show 0 ≤ p^e by positivity)
    rw [hcopies] at hE
    calc
      _ ≤ (e : ℝ)/D * (x^r*M) := mul_le_mul_of_nonneg_left hE (by positivity)
      _ = ((e : ℝ)*x^r/D)*M := by ring
      _ ≤ (1/16)*M := by
        apply mul_le_mul_of_nonneg_right _ hM.le
        rw [div_le_iff₀ hD]
        linarith only [hDX]
      _ = _ := by ring
  obtain ⟨S, hSQ, hSc, hNoBad, hdeg⟩ := sample_delete
    (fun T hT => ⟨(hC T hT).1,(hC T hT).2.1⟩) hBad'
    (show 0 ≤ p by positivity) hp1 hD (by linarith only [hCcost,hBcost,hMp])
  let C' := C.filter (· ⊆ S)
  have hCs (T) (hT : T ∈ C') : T ⊆ S ∧ T.card = r+1 :=
    ⟨(mem_filter.mp hT).2, ((hC T (mem_filter.mp hT).1).2.1).trans hre.symm⟩
  have hNo (T : Finset (Sym2 (Fin n))) (hTS : T ⊆ S) (hTcard : 1 ≤ T.card)
      (hTcard' : T.card ≤ 3*e) (hTv : (vertices T).card ≤ 3*v) :
      2-b-ε < defect b T := by
    by_contra! h
    exact hNoBad T (mem_filter.mpr ⟨mem_powerset.mpr (hTS.trans hSQ),
      hTcard,hTv,hTcard',h⟩) hTS
  have hlin : linear C' := by
    intro F hF G hG hneq
    obtain ⟨hFC,hFS⟩ := mem_filter.mp hF
    obtain ⟨hGC,hGS⟩ := mem_filter.mp hG
    obtain ⟨_,hFe,hFv,hFd⟩ := hC F hFC
    obtain ⟨_,hGe,hGv,hGd⟩ := hC G hGC
    by_contra! h
    have hss : F∩G ⊂ F := by
      refine ssubset_of_subset_of_ne inter_subset_left ?_
      intro heq
      have hf : F ⊆ G := heq ▸ inter_subset_right
      exact hneq (eq_of_subset_of_card_le hf (by omega))
    have hh := (hCsub F (F∩G) hFC inter_subset_left (card_pos.mp (by omega))).2 hss (by omega)
    have hu := defect_union b F G
    have he' : (F ∪ G).card ≤ F.card + G.card := card_union_le _ _
    have hv' : (vertices (F ∪ G)).card ≤ (vertices F).card + (vertices G).card := by
      rw [vertices_union]; exact card_union_le _ _
    have hn' := hNo (F∪G) (union_subset hFS hGS)
      ((show 1 ≤ F.card by omega).trans (card_le_card subset_union_left))
      (by omega) (by omega)
    linarith only [hh,hu,hn',hFd,hGd]
  have htri : triangleFree C' := by
    intro F hF G hG T hT hFG hGT hTF a ha c hc z hz hac hcz hza
    obtain ⟨hFC,hFS⟩ := mem_filter.mp hF
    obtain ⟨hGC,hGS⟩ := mem_filter.mp hG
    obtain ⟨hTC,hTS⟩ := mem_filter.mp hT
    obtain ⟨_,hFe,hFv,hFd⟩ := hC F hFC
    obtain ⟨_,hGe,hGv,hGd⟩ := hC G hGC
    obtain ⟨_,hTe,hTv,hTd⟩ := hC T hTC
    have hI : ((F ∪ G) ∩ T).card = 2 := by
      have hlo : 1 < ((F∪G)∩T).card := one_lt_card.mpr
        ⟨c,mem_inter.mpr ⟨mem_union_right _ (mem_inter.mp hc).1,(mem_inter.mp hc).2⟩,
          z,mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hz).2,(mem_inter.mp hz).1⟩,hcz⟩
      have hhi : ((F∪G)∩T).card ≤ (F∩T).card + (G∩T).card := by
        rw [union_inter_distrib_right]; exact card_union_le _ _
      have h₁ := hlin F hF T hT hTF.symm
      have h₂ := hlin G hG T hT hGT
      omega
    have hss : (F∪G)∩T ⊂ T :=
      ssubset_of_subset_of_ne inter_subset_right (fun h => by rw [h] at hI; omega)
    have hup := (hCsub F (F∩G) hFC inter_subset_left ⟨a,ha⟩).1
    have hl := (hCsub T ((F∪G)∩T) hTC inter_subset_right
      (card_pos.mp (by omega))).2 hss hI.ge
    have hu := defect_union b F G
    have hu' := defect_union b (F∪G) T
    have he' : (F∪G∪T).card ≤ (F∪G).card + T.card := card_union_le _ _
    have he'' : (F∪G).card ≤ F.card + G.card := card_union_le _ _
    have hv' : (vertices (F∪G∪T)).card ≤ (vertices (F∪G)).card + (vertices T).card := by
      rw [vertices_union]; exact card_union_le _ _
    have hv'' : (vertices (F∪G)).card ≤ (vertices F).card + (vertices G).card := by
      rw [vertices_union]; exact card_union_le _ _
    have hn' := hNo (F∪G∪T) (union_subset (union_subset hFS hGS) hTS)
      ((show 1 ≤ T.card by omega).trans (card_le_card subset_union_right))
      (by omega) (by omega)
    linarith only [hup,hl,hu,hu',hn',hFd,hGd,hTd]
  have hSlarge : M/8 ≤ (S.card : ℝ) := by linarith only [hSc,hMp]
  have hSn : S.Nonempty := card_pos.mp (by
    have : (0 : ℝ) < S.card := by linarith only [hSlarge,hM]
    exact_mod_cast this)
  obtain ⟨I,hIS,hfree,hI⟩ := hInd hd₀ hSn hCs hdeg hlin htri
  let G := SimpleGraph.fromEdgeSet (I : Set (Sym2 (Fin n)))
  have heq : G.edgeFinset = I := by
    ext a
    rw [mem_edgeFinset, edgeSet_fromEdgeSet]
    refine ⟨fun h => h.1, fun h => ⟨h,?_⟩⟩
    have hQ' := hSQ (hIS h)
    rw [mem_edgeFinset, edgeSet_top] at hQ'
    exact hQ'
  have hfree' : J.Free G := by
    rintro ⟨f⟩
    let u : V ↪ Fin n := ⟨f,f.injective⟩
    have hm : J.edgeFinset.map u.sym2Map ∈ C := mem_image.mpr ⟨u,mem_univ _,rfl⟩
    have hs : J.edgeFinset.map u.sym2Map ⊆ I := by
      intro a ha
      obtain ⟨e,he,rfl⟩ := mem_map.mp ha
      induction e using Sym2.ind with
      | h a c =>
        change s(f a, f c) ∈ I
        rw [← heq, mem_edgeFinset, mem_edgeSet]
        exact f.toHom.map_adj (mem_edgeFinset.mp he)
    exact hfree _ (mem_filter.mpr ⟨hm,hs.trans hIS⟩) hs
  have hEx := ncard_le_extremal hfree'
  rw [Fintype.card_fin] at hEx
  refine ⟨n, by omega, ?_⟩
  have hAlow : A*(n : ℝ)^(2-b) ≤ B*(S.card : ℝ)/d := by
    rw [le_div_iff₀ hd]
    have h := mul_le_mul_of_nonneg_left hSlarge (show 0 ≤ B by positivity)
    dsimp [B,d,M] at h ⊢
    linarith only [h]
  have hIEx : I.card ≤ extremalNumber n J := by
    have hc : G.edgeSet.ncard = I.card := by
      rw [← Set.ncard_coe_finset,← heq,coe_edgeFinset]
    exact hc.ge.trans hEx
  exact hAlow.trans_lt (hI.trans_le (by exact_mod_cast hIEx))

set_option maxHeartbeats 1500000 in
private lemma density_conclusion :
    Erdos59R2.H2 := by
  classical
  intro k H hH α A hA hex E hE he
  obtain ⟨F, hFH, hf, hb, -, hmin, hstrict⟩ := choose_balanced H hH
  set b := ratio F with hb_def
  have hb_mul : b * ((F.card : ℝ) - 1) = ((vertices F).card : ℝ) - 2 := by
    have : (3 : ℝ) ≤ F.card := by exact_mod_cast hf
    exact (div_mul_cancel₀ _ (by linarith))
  suffices hh : 2 - α < b by
    have hw : (2 : ℝ) ≤ E.card := by exact_mod_cast he
    rw [show ({v : Fin k | ∃ e ∈ E, v ∈ e}.ncard : ℝ) = ((vertices E).card : ℝ) by
      congr 1
      have hset : {v : Fin k | ∃ e ∈ E, v ∈ e} = (vertices E : Set (Fin k)) := by
        ext v
        exact mem_vertices.symm
      rw [hset, Set.ncard_coe_finset]]
    exact (lt_div_iff₀ (by linarith : 0 < (E.card : ℝ) - 1)).mp (hh.trans_le (hmin _ hE he))
  by_contra! hc
  obtain ⟨J, hJH, hJF⟩ := subgraph_on_vertices H F hFH
  let f : vertices F ↪ Fin k := Function.Embedding.subtype _
  change J.edgeFinset.map f.sym2Map = F at hJF
  have hjcard : J.edgeFinset.card = F.card :=
    (Finset.card_map f.sym2Map).symm.trans (congrArg Finset.card hJF)
  have hjvert : vertices J.edgeFinset = univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    have h := vertices_map J.edgeFinset f
    rw [hJF] at h
    rw [Finset.card_univ, Fintype.card_coe]
    exact ((congrArg Finset.card h).trans (Finset.card_map f)).le
  have hjscale : b * ((J.edgeFinset.card : ℝ) - 1) = (Fintype.card (vertices F) : ℝ) - 2 := by
    simpa [hjcard] using hb_mul
  have hjstrict (G : Finset (Sym2 (vertices F))) (hG : G ⊂ J.edgeFinset) (hg : 2 ≤ G.card) :
      b * ((G.card : ℝ) - 1) < ((vertices G).card : ℝ) - 2 := by
    have hsub : G.map f.sym2Map ⊂ F := by
      exact (show (G.map f.sym2Map ⊂ J.edgeFinset.map f.sym2Map) from
        Finset.map_ssubset_map.mpr hG).trans_le hJF.le
    have h := hstrict _ hsub (by simpa using hg)
    simp only [ratio, Finset.card_map, vertices_map] at h
    have : (2 : ℝ) ≤ G.card := by exact_mod_cast hg
    exact (lt_div_iff₀ (by linarith)).mp h
  obtain ⟨n, hn, hnJ⟩ := strict_extremal_lower J b hb (hjcard ▸ hf) hjvert hjscale
    hjstrict A hA
  have hJle : (extremalNumber n J : ℝ) ≤ extremalNumber n H := by
    exact_mod_cast hJH.extremalNumber_le (n := n)
  have hpow : (n : ℝ) ^ α ≤ (n : ℝ) ^ (2 - b) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  exact (not_lt_of_ge ((hJle.trans (hex n)).trans
    (mul_le_mul_of_nonneg_left hpow hA.le))) hnJ

end Erdos59Density



/-
Balanced supersaturation, following Theorem 13 of Ferber, McKinley and Samotij.
Sample a fixed number of vertices, delete one edge from each surviving saturated set,
and apply the extremal bound to lower-bound the size of a maximal family with codegree caps.
-/

namespace Erdos59Balanced

open Finset SimpleGraph
open scoped BigOperators Topology
open Filter

private def vertices {V : Type*} [DecidableEq V] (S : Finset (Sym2 V)) : Finset V :=
  S.biUnion Sym2.toFinset

private lemma mem_vertices {V : Type*} [DecidableEq V] {S : Finset (Sym2 V)} {a : V} :
    a ∈ vertices S ↔ ∃ e ∈ S, a ∈ e := by
  simp [vertices]

private lemma vertices_mono {V : Type*} [DecidableEq V] {S T : Finset (Sym2 V)}
    (h : S ⊆ T) : vertices S ⊆ vertices T := by
  intro a ha
  obtain ⟨e, he, hae⟩ := mem_vertices.mp ha
  exact mem_vertices.mpr ⟨e, h he, hae⟩

private lemma vertices_singleton_card {V : Type*} [DecidableEq V] {e : Sym2 V}
    (h : ¬ e.IsDiag) : (vertices {e}).card = 2 := by
  simpa [vertices] using Sym2.card_toFinset_of_not_isDiag e h

private lemma vertices_image {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V → W) (S : Finset (Sym2 V)) :
    vertices (S.image (Sym2.map f)) = (vertices S).image f := by
  ext b
  simp only [mem_vertices, mem_image]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hb⟩
    obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.mp hb
    exact ⟨a, ⟨e, he, ha⟩, rfl⟩
  · rintro ⟨a, ⟨e, he, ha⟩, rfl⟩
    exact ⟨Sym2.map f e, ⟨e, he, rfl⟩, Sym2.mem_map.mpr ⟨a, ha, rfl⟩⟩

private def IsCopy {k n : ℕ} (H : SimpleGraph (Fin k)) (E : Finset (Sym2 (Fin n))) : Prop :=
  ∃ φ : Fin k → Fin n, Function.Injective φ ∧
    ∀ e, e ∈ E ↔ ∃ a b, H.Adj a b ∧ e = s(φ a, φ b)

private lemma copy_subset_preimage {k n : ℕ} {H : SimpleGraph (Fin k)}
    {E S : Finset (Sym2 (Fin n))} (hE : IsCopy H E) (hS : S ⊆ E) :
    ∃ F : Finset (Sym2 (Fin k)), (↑F : Set (Sym2 (Fin k))) ⊆ H.edgeSet ∧
      F.card = S.card ∧ (vertices F).card = (vertices S).card := by
  classical
  obtain ⟨f, hf, he⟩ := hE
  let F := H.edgeFinset.filter (fun e => Sym2.map f e ∈ S)
  have himg : F.image (Sym2.map f) = S := by
    ext e
    constructor
    · rintro he'
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he'
      exact (mem_filter.mp hd).2
    · intro hs
      obtain ⟨a, b, hab, rfl⟩ := (he e).mp (hS hs)
      exact mem_image.mpr ⟨s(a, b), mem_filter.mpr ⟨by simpa using hab, hs⟩, rfl⟩
  refine ⟨F, fun e he' => mem_edgeFinset.mp (mem_filter.mp he').1, ?_, ?_⟩
  · rw [← himg, card_image_of_injective _ (Sym2.map.injective hf)]
  · rw [← himg, vertices_image, card_image_of_injective _ hf]

private lemma edge_count_le {n : ℕ} (G : Finset (Sym2 (Fin n)))
    (hG : ∀ e ∈ G, ¬ e.IsDiag) : G.card ≤ n ^ 2 := by
  have hsub : G ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset := by
    intro e he
    rw [mem_edgeFinset, edgeSet_top]
    exact hG e he
  apply (card_le_card hsub).trans
  rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  exact OMA.R_Erdos59_erdos_59_variants_big_o_R1.choose_two_le_sq n

private lemma find_copy {k n : ℕ} {H : SimpleGraph (Fin k)} {α A : ℝ}
    (hex : ∀ s : ℕ, (extremalNumber s H : ℝ) ≤ A * (s : ℝ) ^ α)
    (U : Finset (Fin n)) (D : Finset (Sym2 (Fin n)))
    (hD : ∀ e ∈ D, ¬ e.IsDiag ∧ e.toFinset ⊆ U)
    (hdense : A * (U.card : ℝ) ^ α < D.card) :
    ∃ E ⊆ D, IsCopy H E := by
  classical
  let J := (fromEdgeSet (D : Set (Sym2 (Fin n)))).induce (U : Set (Fin n))
  let ι : (U : Set (Fin n)) ↪ Fin n := Function.Embedding.subtype _
  have hedge : (J.map ι).edgeFinset = D := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      rw [mem_edgeFinset, mem_edgeSet, map_adj]
      constructor
      · rintro ⟨x, y, hxy, rfl, rfl⟩
        exact ((fromEdgeSet_adj _).mp hxy).1
      · intro he
        have ha : a ∈ U := (hD _ he).2 (Sym2.mem_toFinset.mpr (by simp))
        have hb : b ∈ U := (hD _ he).2 (Sym2.mem_toFinset.mpr (by simp))
        refine ⟨⟨a, ha⟩, ⟨b, hb⟩, ?_, rfl, rfl⟩
        exact (fromEdgeSet_adj _).mpr ⟨he, by simpa using (hD _ he).1⟩
  have hcard : J.edgeFinset.card = D.card := by
    rw [← card_edgeFinset_map ι J, hedge]
  have hcont : H ⊑ J := by
    by_contra hn
    have h := card_edgeFinset_le_extremalNumber (G := J) hn
    rw [Fintype.card_of_finset' U (fun _ => Iff.rfl), hcard] at h
    exact (not_le_of_gt hdense) ((show (D.card : ℝ) ≤ extremalNumber U.card H by exact_mod_cast h).trans (hex _))
  obtain ⟨f⟩ := hcont
  let E := H.edgeFinset.image (Sym2.map (fun x => ι (f x)))
  have he : ∀ e, e ∈ E ↔ ∃ a b, H.Adj a b ∧ e = s(ι (f a), ι (f b)) := by
    intro e
    constructor
    · intro h
      obtain ⟨d, hd, rfl⟩ := mem_image.mp h
      induction d using Sym2.ind with
      | h a b => exact ⟨a, b, mem_edgeFinset.mp hd, rfl⟩
    · rintro ⟨a, b, hab, rfl⟩
      exact mem_image.mpr ⟨s(a, b), mem_edgeFinset.mpr hab, rfl⟩
  refine ⟨E, ?_, ι ∘ f, ι.injective.comp f.injective, he⟩
  intro e h
  obtain ⟨a, b, hab, rfl⟩ := (he e).mp h
  rw [← hedge, mem_edgeFinset, mem_edgeSet, map_adj]
  exact ⟨f a, f b, f.toHom.map_adj hab, rfl, rfl⟩

/-- Double-count a relation between two finite sets. -/
private lemma sum_card_filter_swap {X Y : Type*} (F : Finset X) (G : Finset Y)
    (R : X → Y → Prop) [DecidableRel R] :
    (∑ x ∈ F, ((G.filter (R x)).card : ℝ)) =
      ∑ y ∈ G, ((F.filter (fun x => R x y)).card : ℝ) := by
  simp only [natCast_card_filter]
  exact sum_comm

private lemma choose_step {n u : ℕ} (hn : 1 ≤ n) (hu : 1 ≤ u) :
    ((n - 1).choose (u - 1) : ℝ) * n = (n.choose u : ℝ) * u := by
  have h := Nat.add_one_mul_choose_eq (n - 1) (u - 1)
  exact_mod_cast (show (n - 1).choose (u - 1) * n = n.choose u * u by
    rwa [Nat.sub_add_cancel hn, Nat.sub_add_cancel hu, mul_comm n] at h)

private lemma choose_sub_le {p : ℝ} (hp : p ≤ 1) (d n u : ℕ)
    (hdu : d ≤ u) (hun : u ≤ n) (hu : (u : ℝ) ≤ p * n) :
    ((n - d).choose (u - d) : ℝ) ≤ (n.choose u : ℝ) * p ^ d := by
  induction d generalizing n u with
  | zero => simp
  | succ d ih =>
    have hn1 : 1 ≤ n := by omega
    have hu1 : 1 ≤ u := by omega
    have hp0 : 0 ≤ p := by
      by_contra! h
      exact (not_lt_of_ge ((Nat.cast_nonneg u).trans hu)) (mul_neg_of_neg_of_pos h (by exact_mod_cast hn1))
    have hu' : ((u - 1 : ℕ) : ℝ) ≤ p * ((n - 1 : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hu1, Nat.cast_sub hn1]
      nlinarith
    have hstep : ((n - 1).choose (u - 1) : ℝ) ≤ (n.choose u : ℝ) * p := by
      apply le_of_mul_le_mul_right _ (show (0 : ℝ) < n by exact_mod_cast hn1)
      calc
        _ = (n.choose u : ℝ) * u := choose_step hn1 hu1
        _ ≤ _ := by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)
    calc
      ((n - (d + 1)).choose (u - (d + 1)) : ℝ) =
          (((n - 1) - d).choose ((u - 1) - d) : ℝ) := by
            rw [show n - (d + 1) = n - 1 - d by omega,
              show u - (d + 1) = u - 1 - d by omega]
      _ ≤ ((n - 1).choose (u - 1) : ℝ) * p ^ d :=
        ih _ _ (by omega) (by omega) hu'
      _ ≤ (n.choose u : ℝ) * p ^ (d + 1) := by
        simpa [pow_succ, mul_assoc, mul_comm p] using
          mul_le_mul_of_nonneg_right hstep (pow_nonneg hp0 d)

/-- The fraction of vertex samples retaining an edge is at least `p ^ 2 / 8`
when the sample has at least (pn/2) vertices. -/
private lemma choose_edge_lower {n u : ℕ} {p : ℝ} (hu : 2 ≤ u) (hun : u ≤ n)
    (hp : 0 ≤ p) (hpu : p * n / 2 ≤ u) :
    p ^ 2 / 8 * (n.choose u : ℝ) ≤ (n - 2).choose (u - 2) := by
  have hn : 2 ≤ n := hu.trans hun
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hu2 : (2 : ℝ) ≤ u := by exact_mod_cast hu
  have hprod : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  apply le_of_mul_le_mul_right _ hprod
  have hstep := choose_step (n := n) (u := u) (by omega) (by omega)
  have hstep' := choose_step (n := n - 1) (u := u - 1) (by omega) (by omega)
  rw [show n - 1 - 1 = n - 2 by omega, show u - 1 - 1 = u - 2 by omega,
    Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 1 ≤ u by omega),
    Nat.cast_one] at hstep'
  have heq : ((n - 2).choose (u - 2) : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)) =
      (n.choose u : ℝ) * ((u : ℝ) * ((u : ℝ) - 1)) := by
    linear_combination (n : ℝ) * hstep' + ((u : ℝ) - 1) * hstep
  rw [heq]
  have hsq : (p * n / 2) ^ 2 ≤ (u : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hpu _
  have hb : p ^ 2 / 8 * ((n : ℝ) * ((n : ℝ) - 1)) ≤ (u : ℝ) * ((u : ℝ) - 1) := by
    nlinarith [mul_nonneg (sq_nonneg p) (Nat.cast_nonneg (α := ℝ) n),
      mul_nonneg (show (0 : ℝ) ≤ u by positivity) (show (0 : ℝ) ≤ u - 2 by linarith)]
  simpa only [mul_assoc, mul_left_comm] using
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) (n.choose u))

private def samples (n u : ℕ) : Finset (Finset (Fin n)) :=
  (univ : Finset (Fin n)).powersetCard u

private lemma count_samples {n u : ℕ} (V : Finset (Fin n)) (h : V.card ≤ u) :
    ((samples n u).filter (fun U => V ⊆ U)).card =
      (n - V.card).choose (u - V.card) := by
  simpa [samples] using card_filter_powersetCard_subset V univ u (subset_univ V) h

private lemma count_samples_le {n u : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hu : 2 ≤ u) (hun : u ≤ n) (hup : (u : ℝ) ≤ p * n)
    (V : Finset (Fin n)) (hV : 2 ≤ V.card) :
    (((samples n u).filter (fun U => V ⊆ U)).card : ℝ) ≤
      ((n - 2).choose (u - 2) : ℝ) * p ^ (V.card - 2) := by
  by_cases hv : V.card ≤ u
  · rw [count_samples V hv]
    have hsub : ((u - 2 : ℕ) : ℝ) ≤ p * ((n - 2 : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hu, Nat.cast_sub (hu.trans hun)]
      nlinarith
    have h := choose_sub_le hp1 (V.card - 2) (n - 2) (u - 2) (by omega) (by omega) hsub
    rwa [show n - 2 - (V.card - 2) = n - V.card by omega,
      show u - 2 - (V.card - 2) = u - V.card by omega] at h
  · have he : (samples n u).filter (fun U => V ⊆ U) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro U hU
      obtain ⟨hU, hVU⟩ := mem_filter.mp hU
      exact hv ((card_le_card hVU).trans (mem_powersetCard.mp hU).2.le)
    rw [he, card_empty, Nat.cast_zero]
    positivity

/-- If every copy contains a blocked set, each vertex sample can be made free
by deleting at most one edge per blocked set in the sample. -/
private lemma edges_le_of_blocking {k n u : ℕ} {H : SimpleGraph (Fin k)} {α A : ℝ}
    (hex : ∀ s : ℕ, (extremalNumber s H : ℝ) ≤ A * (s : ℝ) ^ α)
    (G : Finset (Sym2 (Fin n))) (hG : ∀ e ∈ G, ¬ e.IsDiag)
    (B : Finset (Finset (Sym2 (Fin n)))) (hBn : ∀ S ∈ B, S.Nonempty)
    (hblock : ∀ E ⊆ G, IsCopy H E → ∃ S ∈ B, S ⊆ E)
    (U : Finset (Fin n)) (hU : U ∈ samples n u) :
    ((G.filter (fun e => e.toFinset ⊆ U)).card : ℝ) ≤
      A * (u : ℝ) ^ α + ((B.filter (fun S => vertices S ⊆ U)).card : ℝ) := by
  classical
  let G' := G.filter (fun e => e.toFinset ⊆ U)
  let B' := B.filter (fun S => vertices S ⊆ U)
  let hit (S : B') : Sym2 (Fin n) := (hBn S (mem_filter.mp S.property).1).choose
  have hhit (S : B') : hit S ∈ S.val := (hBn S (mem_filter.mp S.property).1).choose_spec
  let R := B'.attach.image hit
  let D := G' \ R
  have hD (e) (he : e ∈ D) : ¬ e.IsDiag ∧ e.toFinset ⊆ U := by
    have hg : e ∈ G' := (mem_sdiff.mp he).1
    obtain ⟨heG, heU⟩ := mem_filter.mp hg
    exact ⟨hG e heG, heU⟩
  have hext : (D.card : ℝ) ≤ A * (u : ℝ) ^ α := by
    refine le_of_not_gt fun h => ?_
    have hcard := (mem_powersetCard.mp hU).2
    obtain ⟨E, hED, hE⟩ := find_copy hex U D hD (by rwa [hcard])
    have hEG' : E ⊆ G' := hED.trans sdiff_subset
    obtain ⟨S, hSB, hSE⟩ := hblock E (hEG'.trans (filter_subset _ _)) hE
    have hSU : vertices S ⊆ U := by
      intro a ha
      obtain ⟨e, he, hae⟩ := mem_vertices.mp ha
      have heG' : e ∈ G' := hEG' (hSE he)
      have heU : e.toFinset ⊆ U := (mem_filter.mp heG').2
      exact heU (Sym2.mem_toFinset.mpr hae)
    let T : B' := ⟨S, mem_filter.mpr ⟨hSB, hSU⟩⟩
    have hiR : hit T ∈ R := mem_image.mpr ⟨T, mem_attach _ _, rfl⟩
    exact (mem_sdiff.mp (hED (hSE (hhit T)))).2 hiR
  have hR : R.card ≤ B'.card := card_image_le.trans card_attach.le
  have hsplit : G'.card ≤ D.card + B'.card :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_left hR _)
  exact (show (G'.card : ℝ) ≤ (D.card : ℝ) + B'.card by exact_mod_cast hsplit).trans
    (add_le_add hext le_rfl)

/-- Count the surviving edges and blocked sets over all fixed-size samples. -/
private lemma blocked_weight_lower {n u : ℕ} {L p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hu : 2 ≤ u) (hun : u ≤ n)
    (hup : (u : ℝ) ≤ p * n) (hpu : p * n / 2 ≤ u)
    (G : Finset (Sym2 (Fin n))) (hG : ∀ e ∈ G, ¬ e.IsDiag)
    (B : Finset (Finset (Sym2 (Fin n)))) (hBv : ∀ S ∈ B, 2 ≤ (vertices S).card)
    (hL : L ≤ p ^ 2 / 8 * ((G.card : ℝ) / 2))
    (hcover : ∀ U ∈ samples n u, ((G.filter (fun e => e.toFinset ⊆ U)).card : ℝ) ≤
        L + ((B.filter (fun S => vertices S ⊆ U)).card : ℝ)) :
    (G.card : ℝ) / 2 ≤ ∑ S ∈ B, p ^ ((vertices S).card - 2) := by
  classical
  set W : ℝ := ((n - 2).choose (u - 2) : ℝ) with hW
  have hWpos : 0 < W := by
    rw [hW]
    exact_mod_cast (Nat.choose_pos (show u - 2 ≤ n - 2 by omega))
  have hg (e : Sym2 (Fin n)) (he : e ∈ G) :
      (((samples n u).filter (fun U => e.toFinset ⊆ U)).card : ℝ) = W := by
    have hc := Sym2.card_toFinset_of_not_isDiag e (hG e he)
    rw [count_samples _ (hc ▸ hu), hc]
  have hge : (∑ U ∈ samples n u, ((G.filter (fun e => e.toFinset ⊆ U)).card : ℝ)) =
      (G.card : ℝ) * W := by
    rw [sum_card_filter_swap (samples n u) G (fun U e => e.toFinset ⊆ U),
      sum_congr rfl hg, sum_const, nsmul_eq_mul]
  have hbe : (∑ U ∈ samples n u, ((B.filter (fun S => vertices S ⊆ U)).card : ℝ)) ≤
      W * ∑ S ∈ B, p ^ ((vertices S).card - 2) := by
    rw [sum_card_filter_swap (samples n u) B (fun U S => vertices S ⊆ U), mul_sum]
    exact sum_le_sum (fun S hS => count_samples_le hp0 hp1 hu hun hup _ (hBv S hS))
  have hle : ((samples n u).card : ℝ) * L ≤ W * ((G.card : ℝ) / 2) := by
    have hcards : (samples n u).card = n.choose u := by simp [samples, card_powersetCard]
    calc
      _ ≤ ((samples n u).card : ℝ) * (p ^ 2 / 8 * ((G.card : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg _)
      _ = (p ^ 2 / 8 * (n.choose u : ℝ)) * ((G.card : ℝ) / 2) := by rw [hcards]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (choose_edge_lower hu hun hp0 hpu) (by positivity)
  have hc := sum_le_sum hcover
  rw [hge, sum_add_distrib, sum_const, nsmul_eq_mul] at hc
  apply le_of_mul_le_mul_left _ hWpos
  linarith

private def codegree {X : Type*} [DecidableEq X] (C : Finset (Finset X)) (S : Finset X) : ℕ :=
  (C.filter (fun E => S ⊆ E)).card

private lemma codegree_insert {X : Type*} [DecidableEq X] {C : Finset (Finset X)}
    {E S : Finset X} (hE : E ∉ C) :
    codegree (insert E C) S = codegree C S + (if S ⊆ E then 1 else 0) := by
  unfold codegree
  rw [filter_insert]
  split_ifs
  · rw [card_insert_of_notMem (fun h => hE (mem_filter.mp h).1)]
  · rw [add_zero]

/-- Maximize the number of copies subject to caps `q ^ (r - S.card)`.
If every retained edge set of a copy has sufficiently small sampling weight,
the saturated sets can block all copies only when the family is large. -/
private lemma capped_family {k n u : ℕ} (H : SimpleGraph (Fin k)) {α A p q : ℝ}
    (hex : ∀ s : ℕ, (extremalNumber s H : ℝ) ≤ A * (s : ℝ) ^ α)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hu : 2 ≤ u) (hun : u ≤ n)
    (hup : (u : ℝ) ≤ p * n) (hpu : p * n / 2 ≤ u) (hq : 1 ≤ q)
    (G : Finset (Sym2 (Fin n))) (hG : ∀ e ∈ G, ¬ e.IsDiag)
    (hL : A * (u : ℝ) ^ α ≤ p ^ 2 / 8 * ((G.card : ℝ) / 2))
    (hr : 1 ≤ H.edgeSet.ncard)
    (hw : ∀ E, IsCopy H E → E ⊆ G → ∀ S ⊆ E, 1 ≤ S.card → S.card ≤ H.edgeSet.ncard →
      q ^ (S.card - 1) * p ^ ((vertices S).card - 2) ≤ 1) :
    ∃ C : Finset (Finset (Sym2 (Fin n))), (∀ E ∈ C, E ⊆ G ∧ IsCopy H E) ∧
      (∀ S : Finset (Sym2 (Fin n)), 1 ≤ S.card → S.card ≤ H.edgeSet.ncard →
        (codegree C S : ℝ) ≤ q ^ (H.edgeSet.ncard - S.card)) ∧
      (G.card : ℝ) * q ^ (H.edgeSet.ncard - 1) ≤ (2 : ℝ) ^ (H.edgeSet.ncard + 2) * C.card := by
  classical
  let r := H.edgeSet.ncard
  let Copies := G.powerset.filter (IsCopy H)
  let valid (C : Finset (Finset (Sym2 (Fin n)))) :=
    ∀ S : Finset (Sym2 (Fin n)), 1 ≤ S.card → S.card ≤ r →
      (codegree C S : ℝ) ≤ q ^ (r - S.card)
  let admissible := Copies.powerset.filter valid
  have hn : admissible.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩⟩
    intro S _ _
    simp only [codegree, filter_empty, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image admissible Finset.card hn
  have hsub : C ⊆ Copies := mem_powerset.mp (mem_filter.mp hC).1
  have hvalid : valid C := (mem_filter.mp hC).2
  have hcopies E (hE : E ∈ C) : E ⊆ G ∧ IsCopy H E := by
    have hc := mem_filter.mp (hsub hE)
    exact ⟨mem_powerset.mp hc.1, hc.2⟩
  let B := G.powerset.filter (fun S =>
    1 ≤ S.card ∧ S.card ≤ r ∧ q ^ (r - S.card) < (codegree C S : ℝ) + 1)
  have hB (S : Finset (Sym2 (Fin n))) :
      S ∈ B ↔ S ⊆ G ∧ 1 ≤ S.card ∧ S.card ≤ r ∧
        q ^ (r - S.card) < (codegree C S : ℝ) + 1 := by
    simp only [B, mem_filter, mem_powerset]
  have hblock (E : Finset (Sym2 (Fin n))) (hEG : E ⊆ G) (hE : IsCopy H E) :
      ∃ S ∈ B, S ⊆ E := by
    by_cases hEC : E ∈ C
    · obtain ⟨f, hf, he⟩ := hE
      have hEr : E.card = r :=
        Erdos59R2.copy_card H E f hf he
      refine ⟨E, (hB E).mpr ⟨hEG, hEr.symm ▸ hr, hEr.le, ?_⟩, subset_rfl⟩
      have hd : 0 < (codegree C E : ℝ) := by
        exact_mod_cast card_pos.mpr ⟨E, mem_filter.mpr ⟨hEC, subset_rfl⟩⟩
      simpa only [hEr, Nat.sub_self, pow_zero, lt_add_iff_pos_left] using hd
    · by_contra! hnone
      have hEin : E ∈ Copies := mem_filter.mpr ⟨mem_powerset.mpr hEG, hE⟩
      have hIns : insert E C ∈ admissible := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hEin hsub), ?_⟩
        intro S hS0 hSr
        rw [codegree_insert hEC, Nat.cast_add]
        by_cases hSE : S ⊆ E
        · have hb : S ∉ B := fun hSB => hnone S hSB hSE
          simp only [hB, hSE.trans hEG, hS0, hSr, true_and, not_lt] at hb
          simpa [hSE] using hb
        · simpa [hSE] using hvalid S hS0 hSr
      have hcard := hmax _ hIns
      rw [card_insert_of_notMem hEC] at hcard
      omega
  have hBn (S) (hS : S ∈ B) : S.Nonempty := card_pos.mp ((hB S).mp hS).2.1
  have hBv (S) (hS : S ∈ B) : 2 ≤ (vertices S).card := by
    obtain ⟨e, he⟩ := hBn S hS
    rw [← vertices_singleton_card (hG e (((hB S).mp hS).1 he))]
    exact card_le_card (vertices_mono (singleton_subset_iff.mpr he))
  have hlower : (G.card : ℝ) / 2 ≤ ∑ S ∈ B, p ^ ((vertices S).card - 2) :=
    blocked_weight_lower hp0 hp1 hu hun hup hpu G hG B hBv hL
      (edges_le_of_blocking hex G hG B hBn hblock)
  have hpoint (S) (hS : S ∈ B) :
      p ^ ((vertices S).card - 2) ≤ (codegree C S : ℝ) * (2 / q ^ (r - 1)) := by
    obtain ⟨_, hS0, hSr, hsat⟩ := (hB S).mp hS
    have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
    have hcap : 1 ≤ q ^ (r - S.card) := one_le_pow₀ hq
    have hd : 0 < codegree C S := by
      by_contra! hd
      rw [Nat.eq_zero_of_le_zero hd, Nat.cast_zero, zero_add] at hsat
      exact (not_lt_of_ge hcap) hsat
    have hd1 : (1 : ℝ) ≤ codegree C S := by exact_mod_cast hd
    obtain ⟨E, hEC⟩ := card_pos.mp hd
    obtain ⟨hEC, hSE⟩ := mem_filter.mp hEC
    have hweight := hw E (hcopies E hEC).2 (hcopies E hEC).1 S hSE hS0 hSr
    have hpow : q ^ (r - 1) = q ^ (S.card - 1) * q ^ (r - S.card) := by
      rw [← pow_add, show S.card - 1 + (r - S.card) = r - 1 by omega]
    have hbound : p ^ ((vertices S).card - 2) * q ^ (r - 1) ≤ (codegree C S : ℝ) * 2 := by
      calc
        _ = (q ^ (S.card - 1) * p ^ ((vertices S).card - 2)) * q ^ (r - S.card) := by
          rw [hpow]
          ring
        _ ≤ 1 * q ^ (r - S.card) := mul_le_mul_of_nonneg_right hweight (by positivity)
        _ ≤ _ := by linarith
    rw [← mul_div_assoc, le_div_iff₀ (pow_pos hq0 _)]
    exact hbound
  have hupper : (∑ S ∈ B, p ^ ((vertices S).card - 2)) ≤
      (C.card : ℝ) * ((2 : ℝ) ^ r * (2 / q ^ (r - 1))) := by
    calc
      _ ≤ ∑ S ∈ B, (codegree C S : ℝ) * (2 / q ^ (r - 1)) := sum_le_sum hpoint
      _ = ∑ E ∈ C, ((B.filter (fun S => S ⊆ E)).card : ℝ) * (2 / q ^ (r - 1)) := by
        simp only [← sum_mul, codegree]
        rw [sum_card_filter_swap B C (fun S E => S ⊆ E)]
      _ ≤ ∑ _E ∈ C, (2 : ℝ) ^ r * (2 / q ^ (r - 1)) := by
        apply sum_le_sum
        intro E hEC
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hle : (B.filter (fun S => S ⊆ E)).card ≤ E.powerset.card :=
          card_le_card (fun S hS => mem_powerset.mpr (mem_filter.mp hS).2)
        obtain ⟨f, hf, he⟩ := (hcopies E hEC).2
        rw [card_powerset, Erdos59R2.copy_card H E f hf he]
          at hle
        exact_mod_cast hle
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  refine ⟨C, hcopies, hvalid, ?_⟩
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hqpow := pow_pos hq0 (r - 1)
  have h := mul_le_mul_of_nonneg_right (hlower.trans hupper) hqpow.le
  change (G.card : ℝ) * q ^ (r - 1) ≤ (2 : ℝ) ^ (r + 2) * C.card
  rw [pow_add]
  field_simp [hqpow.ne'] at h
  linarith

private noncomputable def sampleRate (K γ d : ℝ) (t : ℕ) : ℝ :=
  (K / γ ^ t) ^ (1 / d)

private noncomputable def densityScale (γ : ℝ) (t : ℕ) : ℝ :=
  ((t : ℝ) + 1) ^ 3 * γ ^ (t + 1)

/-- The strict sparsity inequalities give exponential decay even after the
polynomial factor from the codegree caps. -/
private lemma weight_tendsto_zero {K γ d : ℝ} (hK : 0 < K) (hγ : 1 < γ) (hd : 0 < d)
    (a b : ℕ) (hab : d * (a : ℝ) < b) :
    Tendsto (fun t => densityScale γ t ^ a * sampleRate K γ d t ^ b) atTop (𝓝 0) := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  let z : ℝ := γ ^ ((a : ℝ) - (b : ℝ) / d)
  have hz0 : 0 < z := Real.rpow_pos_of_pos hγ0 _
  have hz1 : z < 1 := Real.rpow_lt_one_of_one_lt_of_neg hγ
    (sub_neg.mpr ((lt_div_iff₀ hd).mpr (by simpa [mul_comm] using hab)))
  have hp (t : ℕ) :
      sampleRate K γ d t ^ b = K ^ ((b : ℝ) / d) / (γ ^ ((b : ℝ) / d)) ^ t := by
    unfold sampleRate
    rw [← Real.rpow_mul_natCast (by positivity),
      show (1 / d) * (b : ℝ) = (b : ℝ) / d by ring,
      Real.div_rpow hK.le (by positivity),
      ← Real.rpow_natCast_mul hγ0.le, mul_comm (t : ℝ), Real.rpow_mul_natCast hγ0.le]
  have hz : z = γ ^ a / γ ^ ((b : ℝ) / d) := by
    dsimp [z]
    rw [Real.rpow_sub hγ0, Real.rpow_natCast]
  have hform (t : ℕ) :
      densityScale γ t ^ a * sampleRate K γ d t ^ b =
        (γ ^ a * K ^ ((b : ℝ) / d)) * (((t : ℝ) + 1) ^ (3 * a) * z ^ t) := by
    have hpow : (γ ^ t) ^ a = (γ ^ a) ^ t := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm t a]
    rw [densityScale, mul_pow, ← pow_mul, pow_succ γ t, mul_pow, hpow, hp, hz, div_pow]
    ring
  have hlim := (tendsto_pow_const_mul_const_pow_of_lt_one (3 * a) hz0.le hz1).comp
    (tendsto_add_atTop_nat 1)
  have hlim' := (tendsto_const_nhds (x := γ ^ a * K ^ ((b : ℝ) / d) / z)).mul hlim
  rw [mul_zero] at hlim'
  refine hlim'.congr fun t => ?_
  change (γ ^ a * K ^ ((b : ℝ) / d) / z) * (((t + 1 : ℕ) : ℝ) ^ (3 * a) * z ^ (t + 1)) =
    densityScale γ t ^ a * sampleRate K γ d t ^ b
  rw [hform, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp [hz0.ne']

private lemma weights_eventually_le {K γ d : ℝ} (hK : 0 < K) (hγ : 1 < γ) (hd : 0 < d)
    (r k : ℕ) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ a ∈ range r, ∀ b ∈ range (k + 1), d * (a : ℝ) < b →
      densityScale γ t ^ a * sampleRate K γ d t ^ b ≤ 1 := by
  apply eventually_atTop.mp
  rw [eventually_all_finset]
  intro a _
  rw [eventually_all_finset]
  intro b _
  by_cases hab : d * (a : ℝ) < b
  · exact ((weight_tendsto_zero hK hγ hd a b hab).eventually_le_const zero_lt_one).mono
      (fun _ h _ => h)
  · exact Eventually.of_forall (fun _ h => (hab h).elim)

private lemma sample_size {n : ℕ} {p : ℝ} (hp : p ≤ 1) (hpn : 4 ≤ p * n) :
    ∃ u : ℕ, 2 ≤ u ∧ u ≤ n ∧ (u : ℝ) ≤ p * n ∧ p * n / 2 ≤ u := by
  let u := ⌊p * (n : ℝ)⌋₊
  have hle : (u : ℝ) ≤ p * n := Nat.floor_le (by linarith)
  have hlt : p * n < (u : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨u, ?_, ?_, hle, by linarith⟩
  · exact_mod_cast (show (2 : ℝ) ≤ u by linarith)
  · exact_mod_cast hle.trans (mul_le_of_le_one_left (Nat.cast_nonneg n) hp)

private lemma sample_parameters {n t : ℕ} {A α γ K : ℝ} (hA : 0 < A) (hα : 0 ≤ α)
    (hα2 : α < 2) (hγ : 1 < γ) (hn : 1 ≤ n) {m : ℝ}
    (hm : m ≤ (n : ℝ) ^ 2) (hdense : γ ^ t * (A * (n : ℝ) ^ α) < m)
    (hK16 : 16 ≤ K) (hKA : (4 : ℝ) ^ (2 - α) / A ≤ K) (hKt : K ≤ γ ^ t) :
    let p := sampleRate K γ (2 - α) t
    0 < p ∧ p ≤ 1 ∧ ∃ u : ℕ, 2 ≤ u ∧ u ≤ n ∧ (u : ℝ) ≤ p * n ∧ p * n / 2 ≤ u ∧
      A * (u : ℝ) ^ α ≤ p ^ 2 / 8 * (m / 2) := by
  dsimp only
  set p := sampleRate K γ (2 - α) t with hp
  have hK : 0 < K := by linarith
  have hg : 0 < γ ^ t := pow_pos (zero_lt_one.trans hγ) _
  have hd : 0 < 2 - α := sub_pos.mpr hα2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnα : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn0 _
  have hp0 : 0 < p := Real.rpow_pos_of_pos (div_pos hK hg) _
  have hp1 : p ≤ 1 :=
    Real.rpow_le_one (div_nonneg hK.le hg.le) ((div_le_one hg).mpr hKt) (by positivity)
  have hpd : p ^ (2 - α) = K / γ ^ t := by
    rw [hp, sampleRate, one_div, Real.rpow_inv_rpow (by positivity) hd.ne']
  have hn2 : (n : ℝ) ^ (2 - α) * (n : ℝ) ^ α = (n : ℝ) ^ 2 := by
    rw [← Real.rpow_add hn0, sub_add_cancel, Real.rpow_two]
  have hdense' : γ ^ t * A ≤ (n : ℝ) ^ (2 - α) := by
    apply le_of_mul_le_mul_right _ hnα
    rw [hn2, mul_assoc]
    exact hdense.le.trans hm
  have hpn4 : (4 : ℝ) ≤ p * n := by
    apply (Real.rpow_le_rpow_iff (by norm_num) (by positivity) hd).mp
    rw [Real.mul_rpow hp0.le hn0.le, hpd]
    calc
      (4 : ℝ) ^ (2 - α) ≤ K * A := (div_le_iff₀ hA).mp hKA
      _ = (K / γ ^ t) * (γ ^ t * A) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hdense' (by positivity)
  obtain ⟨u, hu, hun, hup, hpu⟩ := sample_size hp1 hpn4
  refine ⟨hp0, hp1, u, hu, hun, hup, hpu, ?_⟩
  have hp2 : p ^ α * (K / γ ^ t) = p ^ 2 := by
    rw [← hpd, ← Real.rpow_add hp0, show α + (2 - α) = 2 by ring, Real.rpow_two]
  have hm0 : 0 ≤ m := (by positivity : 0 ≤ γ ^ t * (A * (n : ℝ) ^ α)).trans hdense.le
  calc
    A * (u : ℝ) ^ α ≤ A * (p * n) ^ α :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hup hα) hA.le
    _ = p ^ 2 * (γ ^ t * (A * (n : ℝ) ^ α)) / K := by
      rw [Real.mul_rpow hp0.le hn0.le, ← hp2]
      field_simp
    _ ≤ p ^ 2 * m / K := by gcongr
    _ ≤ p ^ 2 * m / 16 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hK16
    _ = _ := by ring

private theorem balanced : Erdos59R2.H3 := by
  classical
  intro k H hcyc α A γ hα hA hγ hex hgap
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  by_cases hα2 : α < 2
  swap
  · have h2 : (2 : ℝ) ≤ α := le_of_not_gt hα2
    obtain ⟨t₀, ht₀⟩ := pow_unbounded_of_one_lt (1 / A) hγ
    refine ⟨t₀, 1, ?_⟩
    intro n t hn ht G hG hlo _
    have htA : (1 : ℝ) ≤ γ ^ t * A :=
      (div_le_iff₀ hA).mp (ht₀.le.trans (pow_le_pow_right₀ hγ.le ht))
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hg : (G.card : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast edge_count_le G hG
    have hbound : (G.card : ℝ) ≤ γ ^ t * (A * (n : ℝ) ^ α) := by
      calc
        _ ≤ (n : ℝ) ^ 2 := hg
        _ ≤ (n : ℝ) ^ α := by
          rw [← Real.rpow_two]
          exact Real.rpow_le_rpow_of_exponent_le hn' h2
        _ ≤ _ := by
          rw [← mul_assoc]
          exact le_mul_of_one_le_left (by positivity) htA
    exact (not_le_of_gt hlo hbound).elim
  let r := H.edgeSet.ncard
  have hr : 2 ≤ r := Erdos59R2.two_le_ncard_edgeSet hcyc
  let d := 2 - α
  have hd : 0 < d := sub_pos.mpr hα2
  let K : ℝ := max 16 ((4 : ℝ) ^ d / A)
  have hK16 : 16 ≤ K := le_max_left _ _
  have hKA : (4 : ℝ) ^ (2 - α) / A ≤ K := le_max_right _ _
  have hK : 0 < K := by linarith
  obtain ⟨t₁, ht₁⟩ := pow_unbounded_of_one_lt K hγ
  obtain ⟨t₂, ht₂⟩ := weights_eventually_le hK hγ hd r k
  refine ⟨max t₁ t₂, 1, ?_⟩
  intro n t hn ht G hG hlo hhi
  have hKt : K ≤ γ ^ t := ht₁.le.trans
    (pow_le_pow_right₀ hγ.le ((le_max_left t₁ t₂).trans ht))
  have hg : (G.card : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast edge_count_le G hG
  set p := sampleRate K γ d t with hp
  obtain ⟨hp0, hp1, u, hu, hun, hup, hpu, hL⟩ :=
    sample_parameters hA hα.le hα2 hγ hn hg hlo hK16 hKA hKt
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set M := A * (n : ℝ) ^ α with hM
  have hM0 : 0 < M := mul_pos hA (Real.rpow_pos_of_pos hn0 _)
  have hm : (0 : ℝ) < G.card := lt_trans (mul_pos (pow_pos hγ0 _) hM0) hlo
  set b := M / ((t : ℝ) + 1) ^ 3 with hb
  have hb0 : 0 < b := by positivity
  set q := (G.card : ℝ) / b with hq
  have hq1 : 1 ≤ q := by
    apply (one_le_div hb0).mpr
    calc
      b ≤ M := div_le_self hM0.le
        (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) t]))
      _ ≤ γ ^ t * M := le_mul_of_one_le_left hM0.le (one_le_pow₀ hγ.le)
      _ ≤ G.card := hlo.le
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hqhi : q ≤ densityScale γ t := by
    rw [hq, hb, div_div_eq_mul_div]
    calc
      _ ≤ (γ ^ (t + 1) * M) * ((t : ℝ) + 1) ^ 3 / M := by gcongr
      _ = densityScale γ t := by
        unfold densityScale
        field_simp
  have hw (E : Finset (Sym2 (Fin n))) (hE : IsCopy H E) (hEG : E ⊆ G)
      (S : Finset (Sym2 (Fin n))) (hSE : S ⊆ E) (hS0 : 1 ≤ S.card) (hSr : S.card ≤ r) :
      q ^ (S.card - 1) * p ^ ((vertices S).card - 2) ≤ 1 := by
    by_cases hS1 : S.card = 1
    · simp only [hS1, Nat.sub_self, pow_zero, one_mul]
      exact pow_le_one₀ hp0.le hp1
    obtain ⟨F, hFH, hFS, hVS⟩ := copy_subset_preimage hE hSE
    have hF2 : 2 ≤ F.card := by omega
    have hV : (vertices S).card ≤ k := by
      rw [← hVS]
      simpa using card_le_univ (vertices F)
    have hV2 : 2 ≤ (vertices S).card := by
      obtain ⟨e, he⟩ := card_pos.mp hS0
      rw [← vertices_singleton_card (hG e (hEG (hSE he)))]
      exact card_le_card (vertices_mono (singleton_subset_iff.mpr he))
    have hverts : (vertices F : Set (Fin k)) = {v | ∃ e ∈ F, v ∈ e} := by
      ext v
      exact mem_vertices
    have hg := hgap F hFH hF2
    rw [← hverts, Set.ncard_coe_finset, hFS, hVS] at hg
    have hgap' : d * ((S.card - 1 : ℕ) : ℝ) < ((vertices S).card - 2 : ℕ) := by
      simpa only [d, Nat.cast_sub hS0, Nat.cast_sub hV2, Nat.cast_one, Nat.cast_ofNat] using hg
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq0.le hqhi _) (by positivity)).trans
      (ht₂ t ((le_max_right t₁ t₂).trans ht) (S.card - 1) (mem_range.mpr (by omega))
        ((vertices S).card - 2) (mem_range.mpr (by omega)) hgap')
  obtain ⟨C, hC, hcodeg, hsize⟩ :=
    capped_family H hex hp0.le hp1 hu hun hup hpu hq1 G hG hL (by omega) hw
  have hne : C.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero, mul_zero] at hsize
    exact (not_le_of_gt (mul_pos hm (pow_pos hq0 _))) hsize
  refine ⟨C, hne, hC, ?_⟩
  intro S hS0 hSr
  have hconst : (2 : ℝ) ^ (r + 2) ≤ 2 ^ (2 * r + 3) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hbound : q ^ (r - 1) ≤ (2 : ℝ) ^ (2 * r + 3) * C.card / G.card := by
    apply (le_div_iff₀ hm).mpr
    rw [mul_comm _ (G.card : ℝ)]
    exact hsize.trans (mul_le_mul_of_nonneg_right hconst (Nat.cast_nonneg _))
  change (codegree C S : ℝ) ≤
    (2 : ℝ) ^ (2 * r + 3) * (b / G.card) ^ (S.card - 1) * C.card / G.card
  have htau : b / (G.card : ℝ) = q⁻¹ := by rw [hq, inv_div]
  have hcap : q ^ (r - S.card) = q⁻¹ ^ (S.card - 1) * q ^ (r - 1) := by
    have hsum : r - 1 = S.card - 1 + (r - S.card) := by omega
    rw [hsum, pow_add, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hq0.ne'), one_mul]
  rw [htau]
  calc
    _ ≤ q ^ (r - S.card) := hcodeg S hS0 hSr
    _ = _ := hcap
    _ ≤ q⁻¹ ^ (S.card - 1) * ((2 : ℝ) ^ (2 * r + 3) * C.card / G.card) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by ring

end Erdos59Balanced


theorem OMA.solution : OMA.R_Erdos59_erdos_59_variants_big_o_R1.H1 :=
  Erdos59R2.main Erdos59Container.container Erdos59Density.density_conclusion Erdos59Balanced.balanced
