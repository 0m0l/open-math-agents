import OMAReductions.R_aist_alon_random_permutation_universality_R1
import Mathlib

/-!
# Alon Random Permutation Universality: Rational-Threshold Reduction and Alternating-Sign Split

Refines the sharp Alon threshold regime `aist-alon-random-permutation-universality.R1.H2`
(`0 < ε ≤ 3`) by proving unconditionally:
1. Length monotonicity of `probUniversal k n` (`m ≤ n → probUniversal k m ≤ probUniversal k n`),
   yielding monotonicity in the real parameter `ε` and reducing the uncountable continuum
   `0 < ε ≤ 3` to the countable reciprocal sequence `ε = 1 / (m + 1)` (`m : ℕ`).
2. Parity decomposition of `k`-patterns into even permutations (`Equiv.Perm.sign τ = 1`) and
   odd permutations (`Equiv.Perm.sign τ = -1`), with the exact union bound
   `probEvenUniversal k n + probOddUniversal k n - 1 ≤ probUniversal k n ≤ 1`.

This decomposes `R1.H2` into `H1` (high-probability universality for even `k`-patterns at
reciprocal thresholds `1 / (m + 1)`) and `H2` (high-probability universality for odd
`k`-patterns at reciprocal thresholds `1 / (m + 1)`).
-/

namespace OMA.R_aist_alon_random_permutation_universality_R1_H2_R1

open OMA.S_aist_alon_random_permutation_universality Filter Topology

/-- `σ` contains every even permutation of length `k` as a pattern. -/
private def IsEvenUniversal {n : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ τ : Equiv.Perm (Fin k), Equiv.Perm.sign τ = 1 → ContainsPattern σ τ

/-- `σ` contains every odd permutation of length `k` as a pattern. -/
private def IsOddUniversal {n : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ τ : Equiv.Perm (Fin k), Equiv.Perm.sign τ = -1 → ContainsPattern σ τ

/-- Probability that a uniformly random permutation of length `n` contains all even `k`-patterns. -/
private noncomputable def probEvenUniversal (k n : ℕ) : ℝ :=
  ((Set.ncard {σ : Equiv.Perm (Fin n) | IsEvenUniversal k σ} : ℕ) : ℝ) / (n.factorial : ℝ)

/-- Probability that a uniformly random permutation of length `n` contains all odd `k`-patterns. -/
private noncomputable def probOddUniversal (k n : ℕ) : ℝ :=
  ((Set.ncard {σ : Equiv.Perm (Fin n) | IsOddUniversal k σ} : ℕ) : ℝ) / (n.factorial : ℝ)

private lemma ncard_filter_eq {n : ℕ} (P : Equiv.Perm (Fin n) → Prop) [DecidablePred P] :
    Set.ncard {σ : Equiv.Perm (Fin n) | P σ} =
      (Finset.univ.filter P).card := by
  rw [← Set.ncard_coe_finset (Finset.univ.filter P)]
  congr 1
  ext σ
  simp

private lemma probUniversal_le_one (k n : ℕ) : probUniversal k n ≤ 1 := by
  classical
  unfold probUniversal
  rw [ncard_filter_eq]
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [div_le_one hpos]
  have hle : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => IsUniversal k σ)).card ≤
      Fintype.card (Equiv.Perm (Fin n)) := Finset.card_filter_le _ _
  rw [Fintype.card_perm, Fintype.card_fin] at hle
  exact_mod_cast hle

private lemma probEven_add_probOdd_sub_one_le (k n : ℕ) :
    probEvenUniversal k n + probOddUniversal k n - 1 ≤ probUniversal k n := by
  classical
  unfold probEvenUniversal probOddUniversal probUniversal
  rw [ncard_filter_eq, ncard_filter_eq, ncard_filter_eq]
  let Ue := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => IsEvenUniversal k σ)
  let Uo := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => IsOddUniversal k σ)
  let U := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => IsUniversal k σ)
  have hinter : Ue ∩ Uo = U := by
    ext σ
    simp only [Ue, Uo, U, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨he, ho⟩ τ
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | hm1
      · exact he τ h1
      · exact ho τ hm1
    · intro hu
      exact ⟨fun τ _ => hu τ, fun τ _ => hu τ⟩
  have hinc : (Ue ∪ Uo).card + U.card = Ue.card + Uo.card := by
    rw [← hinter]
    exact Finset.card_union_add_card_inter Ue Uo
  have hunion_le : (Ue ∪ Uo).card ≤ n.factorial := by
    calc (Ue ∪ Uo).card ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card :=
          Finset.card_le_univ _
      _ = n.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hcardR : (Ue.card : ℝ) + (Uo.card : ℝ) - (n.factorial : ℝ) ≤ (U.card : ℝ) := by
    have h1 : ((Ue ∪ Uo).card : ℝ) + (U.card : ℝ) = (Ue.card : ℝ) + (Uo.card : ℝ) := by
      exact_mod_cast hinc
    have h2 : ((Ue ∪ Uo).card : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast hunion_le
    linarith
  have hdiv : ((Ue.card : ℝ) + (Uo.card : ℝ) - (n.factorial : ℝ)) / (n.factorial : ℝ) ≤
      (U.card : ℝ) / (n.factorial : ℝ) := div_le_div_of_nonneg_right hcardR hpos.le
  have hsimp : ((Ue.card : ℝ) + (Uo.card : ℝ) - (n.factorial : ℝ)) / (n.factorial : ℝ) =
      (Ue.card : ℝ) / (n.factorial : ℝ) + (Uo.card : ℝ) / (n.factorial : ℝ) - 1 := by
    rw [sub_div, add_div, div_self hpos.ne']
  linarith

private noncomputable def extendPerm {n : ℕ} (p : Fin (n + 1)) (e : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  let toFun : Fin (n + 1) → Fin (n + 1) :=
    Fin.cons p (fun i => p.succAbove (e i))
  have hinj : Function.Injective toFun := by
    intro a b
    refine Fin.cases ?_ (fun a' => ?_) a
    · refine Fin.cases (fun _ => rfl) (fun b' hab => ?_) b
      simp only [toFun, Fin.cons_zero, Fin.cons_succ] at hab
      exact (Fin.succAbove_ne p (e b') hab.symm).elim
    · refine Fin.cases (fun hab => ?_) (fun b' hab => ?_) b
      · simp only [toFun, Fin.cons_zero, Fin.cons_succ] at hab
        exact (Fin.succAbove_ne p (e a') hab).elim
      · simp only [toFun, Fin.cons_succ] at hab
        have h1 : e a' = e b' := Fin.succAbove_right_injective hab
        exact congrArg Fin.succ (e.injective h1)
  Equiv.ofBijective toFun ((Finite.injective_iff_bijective).mp hinj)

private lemma extendPerm_injective (n : ℕ) :
    Function.Injective (fun x : Fin (n + 1) × Equiv.Perm (Fin n) => extendPerm x.1 x.2) := by
  rintro ⟨p₁, e₁⟩ ⟨p₂, e₂⟩ h
  have hp : p₁ = p₂ := by
    have h0 := congrArg (fun σ => σ 0) h
    simpa [extendPerm] using h0
  subst hp
  have he : e₁ = e₂ := by
    ext i
    have hi := congrArg (fun σ => σ i.succ) h
    simp only [extendPerm, Equiv.ofBijective_apply, Fin.cons_succ] at hi
    exact congrArg Fin.val (Fin.succAbove_right_injective hi)
  exact Prod.ext rfl he

private lemma isUniversal_extendPerm {n k : ℕ} (p : Fin (n + 1)) (e : Equiv.Perm (Fin n))
    (he : IsUniversal k e) : IsUniversal k (extendPerm p e) := by
  intro τ
  rcases he τ with ⟨f, hf_mono, hf_ord⟩
  refine ⟨fun i => (f i).succ, fun _ _ hij => Fin.succ_lt_succ_iff.mpr (hf_mono hij), ?_⟩
  intro i j
  simp only [extendPerm, Equiv.ofBijective_apply, Fin.cons_succ]
  rw [(Fin.strictMono_succAbove p).lt_iff_lt, hf_ord i j]

private lemma probUniversal_le_succ (k n : ℕ) :
    probUniversal k n ≤ probUniversal k (n + 1) := by
  classical
  unfold probUniversal
  rw [ncard_filter_eq, ncard_filter_eq]
  have hcard :
      (n + 1) * (Finset.univ.filter (fun e : Equiv.Perm (Fin n) => IsUniversal k e)).card ≤
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => IsUniversal k σ)).card := by
    let S := (Finset.univ : Finset (Fin (n + 1))) ×ˢ
      (Finset.univ.filter (fun e : Equiv.Perm (Fin n) => IsUniversal k e))
    have hS : S.card = (n + 1) *
        (Finset.univ.filter (fun e : Equiv.Perm (Fin n) => IsUniversal k e)).card := by
      simp [S]
    rw [← hS]
    calc
      S.card = (S.image (fun x => extendPerm x.1 x.2)).card := by
        rw [Finset.card_image_of_injective _ (extendPerm_injective n)]
      _ ≤ (Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => IsUniversal k σ)).card := by
        refine Finset.card_le_card ?_
        intro σ hσ
        rcases Finset.mem_image.mp hσ with ⟨⟨p, e⟩, hpe, rfl⟩
        simp only [S, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hpe
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact isUniversal_extendPerm p e hpe
  have hpos1 : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hpos2 : (0 : ℝ) < ((n + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))
  rw [div_le_div_iff₀ hpos1 hpos2]
  have hfact : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ n
  rw [hfact]
  have hcardR : (((n + 1 : ℕ) : ℝ) *
      ((Finset.univ.filter (fun e : Equiv.Perm (Fin n) => IsUniversal k e)).card : ℝ)) ≤
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => IsUniversal k σ)).card : ℝ) := by
    exact_mod_cast hcard
  nlinarith

private lemma probUniversal_mono (k : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    probUniversal k m ≤ probUniversal k n := by
  induction hmn with
  | refl => exact le_rfl
  | @step n' _ ih => exact ih.trans (probUniversal_le_succ k n')

private lemma length_mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (k : ℕ) :
    length ε₁ k ≤ length ε₂ k := by
  unfold length
  apply Nat.ceil_mono
  have hk : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sq_nonneg _
  nlinarith

/-- Even-pattern universality at all reciprocal thresholds `ε = 1 / (m + 1)`. -/
def H1 : Prop :=
  ∀ m : ℕ,
    Tendsto (fun k : ℕ =>
      ((Set.ncard {σ : Equiv.Perm (Fin (length (1 / ((m + 1 : ℕ) : ℝ)) k)) |
        ∀ τ : Equiv.Perm (Fin k), Equiv.Perm.sign τ = 1 → ContainsPattern σ τ} : ℕ) : ℝ) /
      ((length (1 / ((m + 1 : ℕ) : ℝ)) k).factorial : ℝ)) atTop (𝓝 1)

/-- Odd-pattern universality at all reciprocal thresholds `ε = 1 / (m + 1)`. -/
def H2 : Prop :=
  ∀ m : ℕ,
    Tendsto (fun k : ℕ =>
      ((Set.ncard {σ : Equiv.Perm (Fin (length (1 / ((m + 1 : ℕ) : ℝ)) k)) |
        ∀ τ : Equiv.Perm (Fin k), Equiv.Perm.sign τ = -1 → ContainsPattern σ τ} : ℕ) : ℝ) /
      ((length (1 / ((m + 1 : ℕ) : ℝ)) k).factorial : ℝ)) atTop (𝓝 1)

theorem main :
    H1 → H2 → OMA.R_aist_alon_random_permutation_universality_R1.H2 := by
  intro h1 h2 ε hε _hε3
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  let ε₀ : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
  have hε₀_le : ε₀ ≤ ε := by
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hlt : ε₀ < ε := by simpa [ε₀, hcast] using hm
    exact hlt.le
  have hlow :
      Tendsto (fun k : ℕ => probEvenUniversal k (length ε₀ k) +
        probOddUniversal k (length ε₀ k) - 1) atTop (𝓝 1) := by
    have hsum := ((h1 m).add (h2 m)).sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa [ε₀, probEvenUniversal, probOddUniversal, IsEvenUniversal, IsOddUniversal] using hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ ?_
  · intro k
    exact (probEven_add_probOdd_sub_one_le k (length ε₀ k)).trans
      (probUniversal_mono k (length_mono hε₀_le k))
  · intro k
    exact probUniversal_le_one k (length ε k)

end OMA.R_aist_alon_random_permutation_universality_R1_H2_R1
