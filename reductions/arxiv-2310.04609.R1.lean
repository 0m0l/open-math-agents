import OMAStatements.S_arxiv_2310_04609
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Reduction of fast Kawasaki mixing below the tree reconstruction threshold

Reduces Theorem 1.1 of Bauerschmidt–Bodineau–Dagallier (arXiv:2310.04609),
formalized as `OMA.S_arxiv_2310_04609.main`, to two hypotheses:

* `H1`: Single-particle (`k = 1`) spectral-gap mixing: on any `d`-regular graph (`d ≥ 3`)
  with vertex-Dirichlet spectral gap `γ > 0`, the Kawasaki chain in sector `k = 1` mixes to
  total variation `≤ exp (-1)` in `⌈C n log n⌉₊` steps for all `β : ℝ`.
* `H2`: Asymptotic expansion and multi-particle (`2 ≤ k ≤ n - 2`) fast mixing for uniform
  random `d`-regular graphs below `reconstructionThreshold d`.

This file proves the Markov-chain and Gibbs-measure foundations (positivity, normalization,
row-stochasticity, detailed balance / reversibility, stationarity, total-variation
monotonicity in the step count `r`, spin-flip symmetry `s ↦ sᶜ` relating sectors `k` and
`n - k`, and exact zero-TV mixing in the trivial sectors `k = 0` and `k = n`), and combines
them with `H1` and `H2` to prove `main`.

-- Credit: @dynamicwebpaige
-/

namespace OMA.R_arxiv_2310_04609_R1

open OMA.S_arxiv_2310_04609 Filter
open scoped BigOperators Topology Classical

/-- Single-particle (`k = 1`) mixing from a spectral gap on a `d`-regular graph. -/
def H1 : Prop :=
  ∀ (d : ℕ) (γ : ℝ), 3 ≤ d → 0 < γ →
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (β : ℝ) (r : ℕ),
        2 ≤ n →
        G ∈ regularGraphs n d →
        (∀ f : Fin n → ℝ, ∑ v : Fin n, f v = 0 →
          2 * γ * (d : ℝ) * ∑ v : Fin n, f v ^ 2 ≤
            ∑ e ∈ directedEdges G, (f e.1 - f e.2) ^ 2) →
        ⌈C * (n : ℝ) * Real.log (n : ℝ)⌉₊ ≤ r →
        ∀ s : State n 1,
          (∑ t : State n 1,
            |((transition G β : Matrix (State n 1) (State n 1) ℝ) ^ r) s t - gibbs G β t|) / 2
              ≤ Real.exp (-1)

/-- Asymptotic spectral gap and multi-particle (`2 ≤ k ≤ n - 2`) fast mixing for random
`d`-regular graphs below the tree reconstruction threshold. -/
def H2 : Prop :=
  ∀ (d : ℕ) (β : ℝ), 3 ≤ d → 0 ≤ β → β < reconstructionThreshold d →
    ∃ (γ : ℝ) (C : ℝ) (q : ℕ), 0 < γ ∧ 0 < C ∧
      Tendsto (fun n : ℕ =>
        let gs := regularGraphs n d
        let r := ⌈C * (n : ℝ) * Real.log (n : ℝ) ^ q⌉₊
        if gs.Nonempty then
          ((gs.filter fun G =>
            (∀ f : Fin n → ℝ, ∑ v : Fin n, f v = 0 →
              2 * γ * (d : ℝ) * ∑ v : Fin n, f v ^ 2 ≤
                ∑ e ∈ directedEdges G, (f e.1 - f e.2) ^ 2) ∧
            (∀ k : ℕ, 2 ≤ k → k + 2 ≤ n → ∀ s : State n k,
              (∑ t : State n k,
                |((transition G β : Matrix (State n k) (State n k) ℝ) ^ r) s t - gibbs G β t|) / 2
                  ≤ Real.exp (-1))).card : ℝ) / (gs.card : ℝ)
        else 1) atTop (𝓝 1)

section Foundations

lemma mem_regularGraphs_iff {n d : ℕ} {G : SimpleGraph (Fin n)} :
    G ∈ regularGraphs n d ↔
      ∀ i : Fin n, ((Finset.univ : Finset (Fin n)).filter (G.Adj i)).card = d := by
  simp [regularGraphs]

lemma card_directedEdges_of_mem_regularGraphs {n d : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G ∈ regularGraphs n d) :
    (directedEdges G).card = n * d := by
  have hdeg := mem_regularGraphs_iff.mp hG
  have hcard :
      (directedEdges G).card =
        ∑ i : Fin n, ((Finset.univ : Finset (Fin n)).filter (G.Adj i)).card := by
    rw [Finset.card_eq_sum_ones, directedEdges, Finset.sum_filter,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hcard]
  simp [hdeg]

lemma directedEdges_nonempty_of_mem_regularGraphs {n d : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hG : G ∈ regularGraphs n d) :
    (directedEdges G).Nonempty := by
  rw [← Finset.card_pos, card_directedEdges_of_mem_regularGraphs hG]
  exact Nat.mul_pos hn hd

lemma exchange_involutive {n k : ℕ} (s : State n k) (i j : Fin n) :
    exchange (exchange s i j) i j = s := by
  apply Subtype.ext
  ext x
  simp [exchange]

lemma exchange_eq_iff {n k : ℕ} (s t : State n k) (i j : Fin n) :
    exchange s i j = t ↔ exchange t i j = s := by
  constructor <;> intro h <;> rw [← h, exchange_involutive]

lemma gibbsWeight_pos {n k : ℕ} (G : SimpleGraph (Fin n)) (β : ℝ) (s : State n k) :
    0 < gibbsWeight G β s :=
  Real.exp_pos _

lemma state_nonempty_of_le {n k : ℕ} (hk : k ≤ n) : Nonempty (State n k) := by
  have hcard : k ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hk
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq hcard
  exact ⟨⟨s, hs⟩⟩

lemma sum_gibbsWeight_pos {n k : ℕ} [Nonempty (State n k)]
    (G : SimpleGraph (Fin n)) (β : ℝ) :
    0 < ∑ z : State n k, gibbsWeight G β z :=
  Finset.sum_pos (fun z _ => gibbsWeight_pos G β z) Finset.univ_nonempty

lemma gibbs_pos {n k : ℕ} (G : SimpleGraph (Fin n)) (β : ℝ) (s : State n k) :
    0 < gibbs G β s := by
  have : Nonempty (State n k) := ⟨s⟩
  exact div_pos (gibbsWeight_pos G β s) (sum_gibbsWeight_pos G β)

lemma sum_gibbs {n k : ℕ} [Nonempty (State n k)]
    (G : SimpleGraph (Fin n)) (β : ℝ) :
    ∑ s : State n k, gibbs G β s = 1 := by
  unfold gibbs
  rw [← Finset.sum_div]
  exact div_self (sum_gibbsWeight_pos G β).ne'

lemma transition_nonneg {n k : ℕ} (G : SimpleGraph (Fin n)) (β : ℝ) (s t : State n k) :
    0 ≤ transition G β s t := by
  unfold transition
  refine add_nonneg ?_ (div_nonneg ?_ ?_)
  · split_ifs <;> norm_num
  · refine Finset.sum_nonneg fun e _ => ?_
    have hratio : 0 ≤ gibbsWeight G β (exchange s e.1 e.2) / gibbsWeight G β s :=
      div_nonneg (gibbsWeight_pos G β _).le (gibbsWeight_pos G β s).le
    have ha0 : 0 ≤ min (1 : ℝ) (gibbsWeight G β (exchange s e.1 e.2) / gibbsWeight G β s) :=
      le_min zero_le_one hratio
    have ha1 : min (1 : ℝ) (gibbsWeight G β (exchange s e.1 e.2) / gibbsWeight G β s) ≤ 1 :=
      min_le_left _ _
    refine add_nonneg ?_ ?_
    · split_ifs <;> linarith
    · split_ifs <;> linarith
  · positivity

lemma sum_transition_eq_one {n k : ℕ} (G : SimpleGraph (Fin n)) (β : ℝ)
    (hE : (directedEdges G).Nonempty) (s : State n k) :
    ∑ t : State n k, transition G β s t = 1 := by
  unfold transition
  rw [Finset.sum_add_distrib, ← Finset.sum_div]
  have h1 : (∑ t : State n k, if s = t then (1 : ℝ) / 2 else 0) = 1 / 2 := by
    simp
  have h2 :
      (∑ t : State n k, ∑ e ∈ directedEdges G,
        ((if exchange s e.1 e.2 = t then
            min (1 : ℝ) (gibbsWeight G β (exchange s e.1 e.2) / gibbsWeight G β s)
          else 0) +
         (if s = t then
            1 - min (1 : ℝ) (gibbsWeight G β (exchange s e.1 e.2) / gibbsWeight G β s)
          else 0))) = ((directedEdges G).card : ℝ) := by
    rw [Finset.sum_comm]
    trans ∑ _e ∈ directedEdges G, (1 : ℝ)
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_add_distrib]
      simp
    · simp
  rw [h1, h2]
  have hpos : ((directedEdges G).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hE).ne'
  field_simp [hpos]
  ring

lemma gibbsWeight_mul_transition_symm {n k : ℕ} (G : SimpleGraph (Fin n)) (β : ℝ)
    (s t : State n k) :
    gibbsWeight G β s * transition G β s t = gibbsWeight G β t * transition G β t s := by
  by_cases hst : s = t
  · subst hst; rfl
  have hts : t ≠ s := Ne.symm hst
  unfold transition
  simp only [hst, hts, ↓reduceIte, zero_add, add_zero]
  rw [mul_div_assoc', mul_div_assoc', Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : exchange s e.1 e.2 = t
  · have he' : exchange t e.1 e.2 = s := (exchange_eq_iff s t e.1 e.2).mp he
    simp only [he, he', ↓reduceIte]
    have hws : 0 < gibbsWeight G β s := gibbsWeight_pos G β s
    have hwt : 0 < gibbsWeight G β t := gibbsWeight_pos G β t
    rw [mul_min_of_nonneg _ _ hws.le, mul_min_of_nonneg _ _ hwt.le,
      mul_one, mul_one, mul_div_cancel₀ _ hws.ne', mul_div_cancel₀ _ hwt.ne', min_comm]
  · have he' : exchange t e.1 e.2 ≠ s := fun h => he ((exchange_eq_iff s t e.1 e.2).mpr h)
    simp only [he, he', ↓reduceIte, mul_zero]

lemma gibbs_mul_transition_symm {n k : ℕ} (G : SimpleGraph (Fin n)) (β : ℝ)
    (s t : State n k) :
    gibbs G β s * transition G β s t = gibbs G β t * transition G β t s := by
  unfold gibbs
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, gibbsWeight_mul_transition_symm]

lemma sum_gibbs_mul_transition {n k : ℕ} (G : SimpleGraph (Fin n)) (β : ℝ)
    (hE : (directedEdges G).Nonempty) (t : State n k) :
    ∑ s : State n k, gibbs G β s * transition G β s t = gibbs G β t := by
  calc
    ∑ s : State n k, gibbs G β s * transition G β s t
        = ∑ s : State n k, gibbs G β t * transition G β t s := by
            refine Finset.sum_congr rfl fun s _ => gibbs_mul_transition_symm G β s t
    _ = gibbs G β t * ∑ s : State n k, transition G β t s := by
          rw [← Finset.mul_sum]
    _ = gibbs G β t := by
          rw [sum_transition_eq_one G β hE t, mul_one]

lemma tv_step_le {n k : ℕ} (G : SimpleGraph (Fin n)) (β : ℝ)
    (hE : (directedEdges G).Nonempty) (r : ℕ) (s : State n k) :
    ∑ t : State n k,
      |((transition G β : Matrix (State n k) (State n k) ℝ) ^ (r + 1)) s t - gibbs G β t| ≤
    ∑ t : State n k,
      |((transition G β : Matrix (State n k) (State n k) ℝ) ^ r) s t - gibbs G β t| := by
  let P : Matrix (State n k) (State n k) ℝ := transition G β
  calc
    ∑ t : State n k, |(P ^ (r + 1)) s t - gibbs G β t|
        = ∑ t : State n k, |∑ u : State n k, ((P ^ r) s u - gibbs G β u) * P u t| := by
            refine Finset.sum_congr rfl fun t _ => ?_
            congr 1
            rw [pow_succ, Matrix.mul_apply, ← sum_gibbs_mul_transition G β hE t]
            simp only [sub_mul, Finset.sum_sub_distrib, P]
    _ ≤ ∑ t : State n k, ∑ u : State n k, |((P ^ r) s u - gibbs G β u) * P u t| :=
          Finset.sum_le_sum fun t _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ t : State n k, ∑ u : State n k, |(P ^ r) s u - gibbs G β u| * P u t := by
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_
          rw [abs_mul, abs_of_nonneg (transition_nonneg G β u t)]
    _ = ∑ u : State n k, |(P ^ r) s u - gibbs G β u| * ∑ t : State n k, P u t := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => by rw [← Finset.mul_sum]
    _ = ∑ u : State n k, |(P ^ r) s u - gibbs G β u| := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [sum_transition_eq_one G β hE u, mul_one]

lemma tv_antitone {n k : ℕ} (G : SimpleGraph (Fin n)) (β : ℝ)
    (hE : (directedEdges G).Nonempty) {r r' : ℕ} (hrr' : r ≤ r') (s : State n k) :
    (∑ t : State n k,
      |((transition G β : Matrix (State n k) (State n k) ℝ) ^ r') s t - gibbs G β t|) / 2 ≤
    (∑ t : State n k,
      |((transition G β : Matrix (State n k) (State n k) ℝ) ^ r) s t - gibbs G β t|) / 2 := by
  refine div_le_div_of_nonneg_right ?_ (by norm_num : (0 : ℝ) ≤ 2)
  induction hrr' with
  | refl => exact le_rfl
  | @step m _ ih => exact le_trans (tv_step_le G β hE m s) ih

lemma mixed_mono {n : ℕ} (G : SimpleGraph (Fin n)) (β : ℝ)
    (hE : (directedEdges G).Nonempty) {r r' : ℕ} (hM : Mixed G β r) (hrr' : r ≤ r') :
    Mixed G β r' :=
  fun k hk s => le_trans (tv_antitone G β hE hrr' s) (hM k hk s)

lemma spin_compl {n k : ℕ} (s : State n k) (t : State n (n - k)) (h : t.1 = s.1ᶜ) (i : Fin n) :
    spin t i = -spin s i := by
  unfold spin
  rw [h]
  by_cases hi : i ∈ s.1 <;> simp [hi]

lemma gibbsWeight_compl {n k : ℕ} (G : SimpleGraph (Fin n)) (β : ℝ)
    (s : State n k) (t : State n (n - k)) (h : t.1 = s.1ᶜ) :
    gibbsWeight G β t = gibbsWeight G β s := by
  unfold gibbsWeight
  congr 2
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [spin_compl s t h e.1, spin_compl s t h e.2, neg_mul_neg]

lemma exchange_compl_val {n k : ℕ} (s : State n k) (t : State n (n - k))
    (h : t.1 = s.1ᶜ) (i j : Fin n) :
    (exchange t i j).1 = (exchange s i j).1ᶜ := by
  ext x
  simp [exchange, h]

lemma sum_gibbsWeight_compl {n k : ℕ} (hk : k ≤ n) (G : SimpleGraph (Fin n)) (β : ℝ) :
    ∑ z : State n (n - k), gibbsWeight G β z = ∑ z : State n k, gibbsWeight G β z := by
  let e : State n k ≃ State n (n - k) :=
    { toFun := fun s => ⟨s.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, s.2]⟩
      invFun := fun t => ⟨t.1ᶜ, by
        rw [Finset.card_compl, Fintype.card_fin, t.2]
        omega⟩
      left_inv := fun s => Subtype.ext (compl_compl s.1)
      right_inv := fun t => Subtype.ext (compl_compl t.1) }
  symm
  refine Fintype.sum_equiv e _ _ fun s => ?_
  exact (gibbsWeight_compl G β s (e s) rfl).symm

lemma gibbs_compl {n k : ℕ} (hk : k ≤ n) (G : SimpleGraph (Fin n)) (β : ℝ)
    (s : State n k) (t : State n (n - k)) (h : t.1 = s.1ᶜ) :
    gibbs G β t = gibbs G β s := by
  unfold gibbs
  rw [gibbsWeight_compl G β s t h, sum_gibbsWeight_compl hk G β]

lemma transition_compl {n k : ℕ} (G : SimpleGraph (Fin n)) (β : ℝ)
    (s₁ s₂ : State n k) (t₁ t₂ : State n (n - k))
    (h₁ : t₁.1 = s₁.1ᶜ) (h₂ : t₂.1 = s₂.1ᶜ) :
    transition G β t₁ t₂ = transition G β s₁ s₂ := by
  have heq : t₁ = t₂ ↔ s₁ = s₂ := by
    constructor <;> intro h
    · apply Subtype.ext
      have h' : s₁.1ᶜ = s₂.1ᶜ := by rw [← h₁, ← h₂, h]
      exact compl_injective h'
    · apply Subtype.ext
      rw [h₁, h₂, h]
  unfold transition
  rw [if_congr heq rfl rfl]
  congr 2
  refine Finset.sum_congr rfl fun e _ => ?_
  have hex : (exchange t₁ e.1 e.2).1 = (exchange s₁ e.1 e.2).1ᶜ :=
    exchange_compl_val s₁ t₁ h₁ e.1 e.2
  have hwz : gibbsWeight G β (exchange t₁ e.1 e.2) = gibbsWeight G β (exchange s₁ e.1 e.2) :=
    gibbsWeight_compl G β (exchange s₁ e.1 e.2) (exchange t₁ e.1 e.2) hex
  have hws : gibbsWeight G β t₁ = gibbsWeight G β s₁ :=
    gibbsWeight_compl G β s₁ t₁ h₁
  have hex_eq : exchange t₁ e.1 e.2 = t₂ ↔ exchange s₁ e.1 e.2 = s₂ := by
    constructor <;> intro h
    · apply Subtype.ext
      have h' : (exchange s₁ e.1 e.2).1ᶜ = s₂.1ᶜ := by rw [← hex, ← h₂, h]
      exact compl_injective h'
    · apply Subtype.ext
      rw [hex, h₂, h]
  dsimp only
  rw [hwz, hws, if_congr hex_eq rfl rfl, if_congr heq rfl rfl]

lemma transition_pow_compl {n k : ℕ} (hk : k ≤ n) (G : SimpleGraph (Fin n)) (β : ℝ) (r : ℕ)
    (s₁ s₂ : State n k) (t₁ t₂ : State n (n - k))
    (h₁ : t₁.1 = s₁.1ᶜ) (h₂ : t₂.1 = s₂.1ᶜ) :
    ((transition G β : Matrix (State n (n - k)) (State n (n - k)) ℝ) ^ r) t₁ t₂ =
    ((transition G β : Matrix (State n k) (State n k) ℝ) ^ r) s₁ s₂ := by
  let e : State n k ≃ State n (n - k) :=
    { toFun := fun s => ⟨s.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, s.2]⟩
      invFun := fun t => ⟨t.1ᶜ, by
        rw [Finset.card_compl, Fintype.card_fin, t.2]
        omega⟩
      left_inv := fun s => Subtype.ext (compl_compl s.1)
      right_inv := fun t => Subtype.ext (compl_compl t.1) }
  have hmain : ∀ (m : ℕ) (a b : State n k),
      ((transition G β : Matrix (State n (n - k)) (State n (n - k)) ℝ) ^ m) (e a) (e b) =
      ((transition G β : Matrix (State n k) (State n k) ℝ) ^ m) a b := by
    intro m
    induction m with
    | zero =>
      intro a b
      simp only [pow_zero, Matrix.one_apply]
      exact if_congr e.injective.eq_iff rfl rfl
    | succ m ih =>
      intro a b
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      symm
      refine Fintype.sum_equiv e _ _ fun u => ?_
      rw [ih a u, transition_compl G β u b (e u) (e b) rfl rfl]
  have ht₁ : t₁ = e s₁ := Subtype.ext h₁
  have ht₂ : t₂ = e s₂ := Subtype.ext h₂
  rw [ht₁, ht₂]
  exact hmain r s₁ s₂

lemma sector_mixed_compl {n k : ℕ} (hk : k ≤ n) (G : SimpleGraph (Fin n)) (β : ℝ) (r : ℕ) :
    (∀ s : State n k,
      (∑ t : State n k,
        |((transition G β : Matrix (State n k) (State n k) ℝ) ^ r) s t - gibbs G β t|) / 2
          ≤ Real.exp (-1)) ↔
    (∀ s : State n (n - k),
      (∑ t : State n (n - k),
        |((transition G β : Matrix (State n (n - k)) (State n (n - k)) ℝ) ^ r) s t -
          gibbs G β t|) / 2 ≤ Real.exp (-1)) := by
  let e : State n k ≃ State n (n - k) :=
    { toFun := fun s => ⟨s.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, s.2]⟩
      invFun := fun t => ⟨t.1ᶜ, by
        rw [Finset.card_compl, Fintype.card_fin, t.2]
        omega⟩
      left_inv := fun s => Subtype.ext (compl_compl s.1)
      right_inv := fun t => Subtype.ext (compl_compl t.1) }
  have htv : ∀ s : State n k,
      (∑ t : State n (n - k),
        |((transition G β : Matrix (State n (n - k)) (State n (n - k)) ℝ) ^ r) (e s) t -
          gibbs G β t|) / 2 =
      (∑ t : State n k,
        |((transition G β : Matrix (State n k) (State n k) ℝ) ^ r) s t - gibbs G β t|) / 2 := by
    intro s
    congr 1
    symm
    refine Fintype.sum_equiv e _ _ fun t => ?_
    rw [transition_pow_compl hk G β r s t (e s) (e t) rfl rfl,
      gibbs_compl hk G β t (e t) rfl]
  constructor
  · intro h s
    have hs : s = e (e.symm s) := (e.apply_symm_apply s).symm
    rw [hs, htv (e.symm s)]
    exact h (e.symm s)
  · intro h s
    rw [← htv s]
    exact h (e s)

lemma tv_eq_zero_of_subsingleton {n k : ℕ} [Subsingleton (State n k)]
    (G : SimpleGraph (Fin n)) (β : ℝ) (hE : (directedEdges G).Nonempty)
    (r : ℕ) (s : State n k) :
    (∑ t : State n k,
      |((transition G β : Matrix (State n k) (State n k) ℝ) ^ r) s t - gibbs G β t|) / 2 = 0 := by
  have : Nonempty (State n k) := ⟨s⟩
  have hsum : ∀ f : State n k → ℝ, ∑ t : State n k, f t = f s := fun f =>
    Finset.sum_eq_single s (fun t _ hts => False.elim (hts (Subsingleton.elim t s)))
      (fun hs => False.elim (hs (Finset.mem_univ s)))
  have hgibbs : gibbs G β s = 1 := by
    have h := sum_gibbs G β (n := n) (k := k)
    rwa [hsum] at h
  have htrans : transition G β s s = 1 := by
    have h := sum_transition_eq_one G β hE s
    rwa [hsum] at h
  have hpow : ∀ m : ℕ, ((transition G β : Matrix (State n k) (State n k) ℝ) ^ m) s s = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Matrix.mul_apply, hsum, ih, htrans, mul_one]
  rw [hsum, hpow r, hgibbs]
  norm_num

lemma sector_zero_mixed {n : ℕ} (G : SimpleGraph (Fin n)) (β : ℝ)
    (hE : (directedEdges G).Nonempty) (r : ℕ) (s : State n 0) :
    (∑ t : State n 0,
      |((transition G β : Matrix (State n 0) (State n 0) ℝ) ^ r) s t - gibbs G β t|) / 2
        ≤ Real.exp (-1) := by
  have : Subsingleton (State n 0) :=
    ⟨fun a b => Subtype.ext (by
      rw [Finset.card_eq_zero.mp a.2, Finset.card_eq_zero.mp b.2])⟩
  rw [tv_eq_zero_of_subsingleton G β hE r s]
  exact (Real.exp_pos (-1)).le

lemma sector_full_mixed {n : ℕ} (G : SimpleGraph (Fin n)) (β : ℝ)
    (hE : (directedEdges G).Nonempty) (r : ℕ) (s : State n n) :
    (∑ t : State n n,
      |((transition G β : Matrix (State n n) (State n n) ℝ) ^ r) s t - gibbs G β t|) / 2
        ≤ Real.exp (-1) := by
  have h0 : ∀ u : State n 0,
      (∑ t : State n 0,
        |((transition G β : Matrix (State n 0) (State n 0) ℝ) ^ r) u t - gibbs G β t|) / 2
          ≤ Real.exp (-1) :=
    sector_zero_mixed G β hE r
  have hfull := (sector_mixed_compl (n := n) (k := 0) (Nat.zero_le n) G β r).mp h0
  simpa using hfull s

end Foundations

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2310_04609.main := by
  intro h1 h2 d β hd hβ0 hβlt
  obtain ⟨γ, C₂, q₂, hγ, hC₂, hT⟩ := h2 d β hd hβ0 hβlt
  obtain ⟨C₁, hC₁, hmix1⟩ := h1 d γ hd hγ
  refine ⟨max C₁ C₂, max 1 q₂, lt_of_lt_of_le hC₁ (le_max_left _ _), ?_⟩
  let C : ℝ := max C₁ C₂
  let q : ℕ := max 1 q₂
  have hC1_le : C₁ ≤ C := le_max_left C₁ C₂
  have hC2_le : C₂ ≤ C := le_max_right C₁ C₂
  have hq1_le : 1 ≤ q := le_max_left 1 q₂
  have hq2_le : q₂ ≤ q := le_max_right 1 q₂
  have hlog_ge_one : ∀ n : ℕ, 3 ≤ n → 1 ≤ Real.log (n : ℝ) := by
    intro n hn
    have hexp : Real.exp 1 ≤ (n : ℝ) := by
      have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [Real.exp_one_lt_d9]
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp
  have hle_left :
      ∀ᶠ n : ℕ in atTop,
        (let gs := regularGraphs n d
         let r₂ := ⌈C₂ * (n : ℝ) * Real.log (n : ℝ) ^ q₂⌉₊
         if gs.Nonempty then
           ((gs.filter fun G =>
             (∀ f : Fin n → ℝ, ∑ v : Fin n, f v = 0 →
               2 * γ * (d : ℝ) * ∑ v : Fin n, f v ^ 2 ≤
                 ∑ e ∈ directedEdges G, (f e.1 - f e.2) ^ 2) ∧
             (∀ k : ℕ, 2 ≤ k → k + 2 ≤ n → ∀ s : State n k,
               (∑ t : State n k,
                 |((transition G β : Matrix (State n k) (State n k) ℝ) ^ r₂) s t -
                   gibbs G β t|) / 2 ≤ Real.exp (-1))).card : ℝ) / (gs.card : ℝ)
         else 1) ≤
        mixedFraction n d β ⌈C * (n : ℝ) * Real.log (n : ℝ) ^ q⌉₊ := by
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    dsimp only [mixedFraction]
    split_ifs with hne
    · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have hsub :
          ((regularGraphs n d).filter fun G =>
            (∀ f : Fin n → ℝ, ∑ v : Fin n, f v = 0 →
              2 * γ * (d : ℝ) * ∑ v : Fin n, f v ^ 2 ≤
                ∑ e ∈ directedEdges G, (f e.1 - f e.2) ^ 2) ∧
            (∀ k : ℕ, 2 ≤ k → k + 2 ≤ n → ∀ s : State n k,
              (∑ t : State n k,
                |((transition G β : Matrix (State n k) (State n k) ℝ) ^
                  ⌈C₂ * (n : ℝ) * Real.log (n : ℝ) ^ q₂⌉₊) s t -
                  gibbs G β t|) / 2 ≤ Real.exp (-1))) ⊆
          ((regularGraphs n d).filter fun G =>
            Mixed G β ⌈C * (n : ℝ) * Real.log (n : ℝ) ^ q⌉₊) := by
        intro G hGmem
        rw [Finset.mem_filter] at hGmem ⊢
        refine ⟨hGmem.1, ?_⟩
        obtain ⟨hgap, hmulti⟩ := hGmem.2
        have hG : G ∈ regularGraphs n d := hGmem.1
        have hE : (directedEdges G).Nonempty :=
          directedEdges_nonempty_of_mem_regularGraphs (by omega) (by omega) hG
        have hlog1 : 1 ≤ Real.log (n : ℝ) := hlog_ge_one n hn
        have hlog0 : 0 ≤ Real.log (n : ℝ) := by linarith
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hr1 : ⌈C₁ * (n : ℝ) * Real.log (n : ℝ)⌉₊ ≤
            ⌈C * (n : ℝ) * Real.log (n : ℝ) ^ q⌉₊ := by
          refine Nat.ceil_mono ?_
          have hpow : Real.log (n : ℝ) ≤ Real.log (n : ℝ) ^ q := by
            simpa using pow_le_pow_right₀ hlog1 hq1_le
          have h1' : C₁ * (n : ℝ) ≤ C * (n : ℝ) := mul_le_mul_of_nonneg_right hC1_le hn0
          exact mul_le_mul h1' hpow hlog0 (mul_nonneg (lt_of_lt_of_le hC₁ hC1_le).le hn0)
        have hr2 : ⌈C₂ * (n : ℝ) * Real.log (n : ℝ) ^ q₂⌉₊ ≤
            ⌈C * (n : ℝ) * Real.log (n : ℝ) ^ q⌉₊ := by
          refine Nat.ceil_mono ?_
          have hpow : Real.log (n : ℝ) ^ q₂ ≤ Real.log (n : ℝ) ^ q :=
            pow_le_pow_right₀ hlog1 hq2_le
          have h2' : C₂ * (n : ℝ) ≤ C * (n : ℝ) := mul_le_mul_of_nonneg_right hC2_le hn0
          exact mul_le_mul h2' hpow (pow_nonneg hlog0 q₂)
            (mul_nonneg (lt_of_lt_of_le hC₂ hC2_le).le hn0)
        have hk1 : ∀ s : State n 1,
            (∑ t : State n 1,
              |((transition G β : Matrix (State n 1) (State n 1) ℝ) ^
                ⌈C * (n : ℝ) * Real.log (n : ℝ) ^ q⌉₊) s t - gibbs G β t|) / 2
                  ≤ Real.exp (-1) :=
          hmix1 n G β ⌈C * (n : ℝ) * Real.log (n : ℝ) ^ q⌉₊ (by omega) hG hgap hr1
        intro k hk s
        by_cases hk0 : k = 0
        · subst hk0
          exact sector_zero_mixed G β hE _ s
        by_cases hkn : k = n
        · subst hkn
          exact sector_full_mixed G β hE _ s
        by_cases hk1_eq : k = 1
        · subst hk1_eq
          exact hk1 s
        by_cases hkn1 : k = n - 1
        · subst hkn1
          exact (sector_mixed_compl (n := n) (k := 1) (by omega) G β _).mp hk1 s
        · have hk2 : 2 ≤ k := by omega
          have hkn2 : k + 2 ≤ n := by omega
          exact le_trans (tv_antitone G β hE hr2 s) (hmulti k hk2 hkn2 s)
      exact_mod_cast Finset.card_le_card hsub
    · exact le_rfl
  have hle_right :
      ∀ᶠ n : ℕ in atTop,
        mixedFraction n d β ⌈C * (n : ℝ) * Real.log (n : ℝ) ^ q⌉₊ ≤ 1 := by
    refine Filter.Eventually.of_forall fun n => ?_
    dsimp only [mixedFraction]
    split_ifs with hne
    · rw [div_le_one (by exact_mod_cast Finset.card_pos.mpr hne)]
      exact_mod_cast Finset.card_filter_le _ _
    · exact le_rfl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hT tendsto_const_nhds hle_left hle_right

end OMA.R_arxiv_2310_04609_R1
