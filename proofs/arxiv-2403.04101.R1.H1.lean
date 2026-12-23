import OMAReductions.R_arxiv_2403_04101_R1
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic
open Bool renaming noConfusion → 𝓃,false_eq_true → 𝓎,true_eq_false → 𝓢,eq_true_of_not_eq_false → 𝓧,false_le → 𝔴,eq_false_iff → 𝔵
open Finset renaming univ → 𝒜,mem_filter → 𝒞,mem_univ → 𝒢,card_image_of_injective → 𝒥,mem_image → 𝒦,mem_powersetCard → 𝒩,image_orderEmbOfFin_univ → 𝒪,orderEmbOfFin_mem → 𝒬,subset_univ → 𝒰,mem_sdiff → 𝒱,card_univ → 𝒲,mem_union → 𝒴,mem_product → 𝒵,card_union_of_disjoint → 𝒶,card_sdiff_of_subset → 𝒷,orderEmbOfFin_unique → 𝒸,disjoint_left → 𝒹,mem_image_of_mem → 𝒻,card_filter_add_card_filter_not → 𝒾,card_bij → 𝒿,sum_nbij' → 𝓀,card_filter_le → 𝓂,card_union_add_card_inter → 𝓅,card_le_card → 𝓇,sum_filter → 𝓈,mem_inter → 𝓉,prod_image → 𝓊,mem_sigma → 𝓋,disjoint_filter → 𝓏,sum_congr → 𝓒,mem_singleton → 𝓓,range → 𝓔,mem_range → 𝓗,mem_union_right → 𝓘,mem_union_left → 𝓙,powersetCard_zero → 𝓨,card_powersetCard → 𝓩,prod_union_inter → 𝓬,sum_singleton → 𝓲,filter_subset → 𝓳,sum_product' → 𝓶,filter_union → 𝓷,sum_product → 𝓻,sum_mul_sum → 𝓼,sdiff_empty → 𝓽,sum_sigma → 𝓿,sum_const → 𝔀,mem_coe → 𝔄,univ_product_univ → 𝔙,union_sdiff_of_subset → 𝔚,union_sdiff_cancel_left → 𝔛,sum_eq_zero → 𝔜,sum_comm → 𝔞,subset_union_left → 𝔟,prod_union → 𝔡,prod_nbij' → 𝔢,powersetCard_eq_empty → 𝔣,orderEmbOfFin → 𝔤,mul_sum → 𝔥,mem_insert → 𝔦,image_subset_image → 𝔧,disjUnion_val → 𝔨,disjUnion_eq_union → 𝔩,card_insert_of_notMem → 𝔪,card_bij' → 𝔫
open Fintype renaming card_fin → 𝒳,card_congr → 𝓜,prod_sum_type → 𝓯,sum_equiv → 𝓺,card_coe → 𝓾,card_le_of_injective → 𝔘
open Function renaming Injective → 𝓛,comp_def → 𝓵,comp → 𝔃,injective_id → 𝔗
open List renaming ofFn → 𝒽,map_ofFn → 𝓖,dedup_eq_self → 𝓠,toFinset_val → 𝓥,nodup_ofFn → 𝓦,pairwise_iff_getElem → 𝓫,mem_toFinset → 𝔁,getElem_ofFn → 𝔂,mem_ofFn → 𝔅,finRange → 𝔇,toFinset_card_of_nodup → 𝔬,ofFn_eq_map → 𝔭,nodup_finRange → 𝔮,mergeSort_eq_self → 𝔯,length_ofFn → 𝔰,ext_getElem → 𝔱,countP_map → 𝔲,countP_eq_length_filter → 𝔳
open Multiset renaming ofList → 𝓆,map_coe → 𝓐,card → 𝓚,filter_false → 𝓪,filter_true → 𝓮,filter_map → 𝓰,filter_add → 𝓱,map_zero → 𝓴,map_map → 𝓸,map_id' → 𝓹,sort_eq → 𝔍,pairwise_sort → 𝔎,map_add → 𝔏,countP_eq_zero → 𝔐,countP_eq_card → 𝔑,countP_add → 𝔒,coe_sort → 𝔓,coe_countP → 𝔔,card_map → 𝔖
open MvPolynomial renaming X → 𝒯,C → 𝓁
open Nat renaming zero_le → 𝓌,lt_succ_iff → 𝓍,lt_succ_of_le → 𝓑,pos_of_ne_zero → 𝓣,add_one_mul_choose_eq → 𝓭,cast_sub → 𝔈,cast_mul → 𝔉,sub_le → 𝔊


/-!
# arXiv 2403.04101 (R1.H1): Single-column and single-row derived Schur log-concavity

We completely prove `OMA.R_arxiv_2403_04101_R1.H1`: for all `n ≥ 2`, `1 ≤ i < shape.cells.card`,
and every single-column (`shape.rowLen 0 ≤ 1`) or single-row (`shape.colLen 0 ≤ 1`) Young diagram,
`derivedSchur n shape i ^ 2 - derivedSchur n shape (i - 1) * derivedSchur n shape (i + 1)`
is Schur-positive.

The proof consists of three clean combinatorial ingredients:
1. A unified ballot-word bijection `ballotFwd` / `ballotBwd` on `Fin d → Bool` preserving
   block order within equal-value runs.
2. Single-column shapes `(1^m)`: exact binomial reduction
   `derivedSchur n (colShape m) j = C ((n - m + j).choose j) * e_{m - j}`, binomial log-concavity
   along diagonal `(r + j).choose j`, and the 2-column Pieri rule
   `e_a * e_b = ∑_{r = 0}^{b} s_{(2^r, 1^{a+b-2r})}` proved directly via the ballot bijection.
3. Single-row shapes `(m)`: exact stars-and-bars bijection giving
   `derivedSchur n (rowShape m) j = C ((n - 1 + m).choose j) * h_{m - j}`, ordinary binomial
   log-concavity, and the 2-row Pieri rule
   `h_a * h_b = ∑_{r = 0}^{b} s_{(a+b-r, r)}` proved directly via the same ballot bijection
   on block-ordered words.
-/

-- Credit: @dynamicwebpaige

namespace OMA.H1_arxiv_2403_04101_R1

open OMA.S_arxiv_2403_04101
open OMA.R_arxiv_2403_04101_R1

/-! ### Section 1: Ballot-word bijection on `Fin d → Bool` -/

def stepVal (b : Bool) : ℤ := if b then 1 else -1

def prefSum {d : ℕ} (w : Fin d → Bool) : ℕ → ℤ
  | 0 => 0
  | t + 1 => prefSum w t + if h : t < d then stepVal (w ⟨t, h⟩) else 0

def runMin {d : ℕ} (w : Fin d → Bool) : ℕ → ℤ
  | 0 => 0
  | t + 1 => min (runMin w t) (prefSum w (t + 1))

def sufMinAux {d : ℕ} (w : Fin d → Bool) : ℕ → ℤ
  | 0 => prefSum w d
  | r + 1 => min (prefSum w (d - (r + 1))) (sufMinAux w r)

def sufMin {d : ℕ} (w : Fin d → Bool) (t : ℕ) : ℤ := sufMinAux w (d - t)

def isDrop {d : ℕ} (w : Fin d → Bool) (j : Fin d) : Bool :=
  decide (prefSum w (j.val + 1) < runMin w j.val)

def isRise {d : ℕ} (w : Fin d → Bool) (k : ℕ) (j : Fin d) : Bool :=
  decide (prefSum w j.val < (k : ℤ) ∧ prefSum w j.val < sufMin w (j.val + 1))

def ballotFwd {d : ℕ} (w : Fin d → Bool) : Fin d → Bool :=
  fun j => if isDrop w j then true else w j

def ballotBwd {d : ℕ} (k : ℕ) (w : Fin d → Bool) : Fin d → Bool :=
  fun j => if isRise w k j then false else w j

def falseCount {d : ℕ} (w : Fin d → Bool) : ℕ :=
  (𝒜.filter           fun j : Fin d => w j = false).card

def BlockOrdered {d n : ℕ} (z : Fin d → Fin n) (w : Fin d → Bool) : Prop :=
  ∀ j1 j2 : Fin d, j1 < j2 → z j1 = z j2 → w j1 = true → w j2 = true

lemma prefSum_succ {d : ℕ} (w : Fin d → Bool) (j : Fin d) :
    prefSum w (j.val + 1) = prefSum w j.val + stepVal (w j) := by
  simp [prefSum, j.2]

lemma runMin_le_prefSum {d : ℕ} (w : Fin d → Bool) (t : ℕ) :
    runMin w t ≤ prefSum w t := by
  cases t with
  | zero => simp [runMin, prefSum]
  | succ t => exact min_le_right _ _

lemma runMin_le_zero {d : ℕ} (w : Fin d → Bool) (t : ℕ) :
    runMin w t ≤ 0 := by
  induction t with
  | zero => simp [runMin]
  | succ t ih => exact (min_le_left _ _).trans ih

lemma runMin_anti {d : ℕ} (w : Fin d → Bool) {t1 t2 : ℕ} (h : t1 ≤ t2) :
    runMin w t2 ≤ runMin w t1 := by
  induction t2 with
  | zero =>
      have : t1 = 0 := by omega
      subst this
      exact le_rfl
  | succ t2 ih =>
      rcases eq_or_lt_of_le h with rfl | hlt
      · exact le_rfl
      · exact (min_le_left _ _).trans (ih (by omega))

lemma isDrop_true_iff {d : ℕ} (w : Fin d → Bool) (j : Fin d) :
    isDrop w j = true ↔ w j = false ∧ prefSum w j.val = runMin w j.val := by
  unfold isDrop
  rw [decide_eq_true_eq, prefSum_succ]
  have hle : runMin w j.val ≤ prefSum w j.val := runMin_le_prefSum w j.val
  cases h : w j <;> simp [stepVal] <;> omega

lemma runMin_succ_of_isDrop {d : ℕ} (w : Fin d → Bool) (j : Fin d)
    (hd : isDrop w j = true) :
    runMin w (j.val + 1) = runMin w j.val - 1 := by
  obtain ⟨hw, heq⟩ := (isDrop_true_iff w j).mp hd
  simp only [runMin, prefSum_succ, hw, stepVal, 𝓎                 , ↓reduceIte, heq]
  omega

lemma runMin_succ_of_not_isDrop {d : ℕ} (w : Fin d → Bool) (j : Fin d)
    (hd : isDrop w j = false) :
    runMin w (j.val + 1) = runMin w j.val := by
  have hnot : ¬ prefSum w (j.val + 1) < runMin w j.val := by
    simpa [isDrop] using hd
  simp only [runMin]
  omega

lemma prefSum_ballotFwd {d : ℕ} (w : Fin d → Bool) :
    ∀ t ≤ d, prefSum (ballotFwd w) t = prefSum w t - 2 * runMin w t := by
  intro t
  induction t with
  | zero => intro _; simp [prefSum, runMin]
  | succ t ih =>
      intro ht
      let j : Fin d := ⟨t, by omega⟩
      have hj : j.val = t := rfl
      have iht := ih (by omega)
      change prefSum (ballotFwd w) (j.val + 1) = prefSum w (j.val + 1) - 2 * runMin w (j.val + 1)
      rw [prefSum_succ (ballotFwd w) j, prefSum_succ w j, hj, iht]
      cases hd : isDrop w j
      · have hr := runMin_succ_of_not_isDrop w j hd
        rw [hj] at hr
        simp [ballotFwd, hd, hr]
        omega
      · have hr := runMin_succ_of_isDrop w j hd
        rw [hj] at hr
        obtain ⟨hw, _⟩ := (isDrop_true_iff w j).mp hd
        simp [ballotFwd, hd, hr, hw, stepVal]
        omega

lemma ballotFwd_nonneg {d : ℕ} (w : Fin d → Bool) :
    ∀ t ≤ d, 0 ≤ prefSum (ballotFwd w) t := by
  intro t ht
  rw [prefSum_ballotFwd w t ht]
  have h1 := runMin_le_prefSum w t
  have h2 := runMin_le_zero w t
  omega

lemma sufMin_self {d : ℕ} (w : Fin d → Bool) : sufMin w d = prefSum w d := by
  simp [sufMin, sufMinAux]

lemma sufMin_step {d : ℕ} (w : Fin d → Bool) {t : ℕ} (ht : t < d) :
    sufMin w t = min (prefSum w t) (sufMin w (t + 1)) := by
  unfold sufMin
  have hsub : d - t = (d - (t + 1)) + 1 := by omega
  rw [hsub, sufMinAux]
  have hsub2 : d - (d - (t + 1) + 1) = t := by omega
  rw [hsub2]

lemma sufMin_le_prefSum {d : ℕ} (w : Fin d → Bool) :
    ∀ {t u : ℕ}, t ≤ u → u ≤ d → sufMin w t ≤ prefSum w u := by
  intro t u htu hud
  have haux : ∀ r, r ≤ d → ∀ u, d - r ≤ u → u ≤ d → sufMinAux w r ≤ prefSum w u := by
    intro r
    induction r with
    | zero =>
        intro _ u h1 h2
        have : u = d := by omega
        subst this
        simp [sufMinAux]
    | succ r ih =>
        intro hr u h1 h2
        rw [sufMinAux]
        rcases eq_or_lt_of_le h1 with rfl | hlt
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih (by omega) u (by omega) h2)
  exact haux (d - t) (𝔊          d t) u (by omega) hud

lemma le_sufMin_iff {d : ℕ} (w : Fin d → Bool) {t : ℕ} (ht : t ≤ d) (c : ℤ) :
    c ≤ sufMin w t ↔ ∀ u, t ≤ u → u ≤ d → c ≤ prefSum w u := by
  constructor
  · intro hc u htu hud
    exact hc.trans (sufMin_le_prefSum w htu hud)
  · intro h
    have haux : ∀ r, r ≤ d → (∀ u, d - r ≤ u → u ≤ d → c ≤ prefSum w u) → c ≤ sufMinAux w r := by
      intro r
      induction r with
      | zero =>
          intro _ hu
          simpa [sufMinAux] using hu d (by omega) le_rfl
      | succ r ih =>
          intro hr hu
          rw [sufMinAux]
          exact le_min (hu (d - (r + 1)) le_rfl (by omega))
            (ih (by omega) fun u h1 h2 => hu u (by omega) h2)
    exact haux (d - t) (𝔊          d t) (fun u h1 h2 => h u (by omega) h2)

lemma sufMin_zero_of_ballot {d : ℕ} (w : Fin d → Bool) (hb : ∀ t ≤ d, 0 ≤ prefSum w t) :
    sufMin w 0 = 0 := by
  apply le_antisymm
  · simpa [prefSum] using sufMin_le_prefSum w (𝓌           0) (𝓌           d)
  · exact (le_sufMin_iff w (𝓌           d) 0).mpr fun u _ hud => hb u hud

lemma isRise_props {d : ℕ} (w : Fin d → Bool) (k : ℕ) (j : Fin d)
    (hr : isRise w k j = true) :
    w j = true ∧
      sufMin w j.val = prefSum w j.val ∧
      sufMin w (j.val + 1) = prefSum w j.val + 1 ∧
      min (sufMin w (j.val + 1)) (k : ℤ) = min (sufMin w j.val) (k : ℤ) + 1 := by
  unfold isRise at hr
  rw [decide_eq_true_eq] at hr
  obtain ⟨h1, h2⟩ := hr
  have hle : sufMin w (j.val + 1) ≤ prefSum w (j.val + 1) :=
    sufMin_le_prefSum w le_rfl j.2
  have hstep := prefSum_succ w j
  have hw : w j = true := by
    cases h : w j
    · simp [h, stepVal] at hstep; omega
    · rfl
  have hs1 : sufMin w (j.val + 1) = prefSum w j.val + 1 := by
    simp [hw, stepVal] at hstep
    omega
  have hs0 : sufMin w j.val = prefSum w j.val := by
    rw [sufMin_step w j.2, hs1]
    omega
  refine ⟨hw, hs0, hs1, ?_⟩
  rw [hs0, hs1]
  omega

lemma min_sufMin_succ_of_not_isRise {d : ℕ} (w : Fin d → Bool) (k : ℕ) (j : Fin d)
    (hr : isRise w k j = false) :
    min (sufMin w (j.val + 1)) (k : ℤ) = min (sufMin w j.val) (k : ℤ) := by
  unfold isRise at hr
  rw [decide_eq_false_iff_not] at hr
  rw [sufMin_step w j.2]
  by_cases hlt : prefSum w j.val < sufMin w (j.val + 1)
  · have hge : (k : ℤ) ≤ prefSum w j.val := by
      by_contra hlt2
      exact hr ⟨by omega, hlt⟩
    omega
  · omega

lemma prefSum_ballotBwd {d : ℕ} (k : ℕ) (w : Fin d → Bool)
    (hb : ∀ t ≤ d, 0 ≤ prefSum w t) :
    ∀ t ≤ d, prefSum (ballotBwd k w) t = prefSum w t - 2 * min (sufMin w t) (k : ℤ) := by
  intro t
  induction t with
  | zero =>
      intro _
      simp [prefSum, sufMin_zero_of_ballot w hb]
  | succ t ih =>
      intro ht
      let j : Fin d := ⟨t, by omega⟩
      have hj : j.val = t := rfl
      have iht := ih (by omega)
      change prefSum (ballotBwd k w) (j.val + 1) =
        prefSum w (j.val + 1) - 2 * min (sufMin w (j.val + 1)) (k : ℤ)
      rw [prefSum_succ (ballotBwd k w) j, prefSum_succ w j, hj, iht]
      cases hr : isRise w k j
      · have hm := min_sufMin_succ_of_not_isRise w k j hr
        rw [hj] at hm
        simp [ballotBwd, hr, hm]
        omega
      · obtain ⟨hw, _, _, hm⟩ := isRise_props w k j hr
        rw [hj] at hm
        simp [ballotBwd, hr, hw, stepVal, hm]
        omega

lemma runMin_ballotBwd {d : ℕ} (k : ℕ) (w : Fin d → Bool)
    (hb : ∀ t ≤ d, 0 ≤ prefSum w t) :
    ∀ t ≤ d, runMin (ballotBwd k w) t = -min (sufMin w t) (k : ℤ) := by
  intro t
  induction t with
  | zero =>
      intro _
      simp [runMin, sufMin_zero_of_ballot w hb]
  | succ t ih =>
      intro ht
      let j : Fin d := ⟨t, by omega⟩
      have hj : j.val = t := rfl
      have iht := ih (by omega)
      have hps := prefSum_ballotBwd k w hb (j.val + 1) ht
      rw [hj] at hps
      change runMin (ballotBwd k w) (j.val + 1) = -min (sufMin w (j.val + 1)) (k : ℤ)
      rw [runMin, hj, iht, hps]
      cases hr : isRise w k j
      · have hm := min_sufMin_succ_of_not_isRise w k j hr
        have hle : sufMin w (j.val + 1) ≤ prefSum w (j.val + 1) :=
          sufMin_le_prefSum w le_rfl ht
        rw [hj] at hm hle
        rw [hm]
        omega
      · obtain ⟨hw, hs0, hs1, hm⟩ := isRise_props w k j hr
        have hpsj := prefSum_succ w j
        simp only [hw, stepVal, ↓reduceIte] at hpsj
        have hk : prefSum w j.val < (k : ℤ) := by
          unfold isRise at hr
          rw [decide_eq_true_eq] at hr
          exact hr.1
        rw [hj] at hs0 hs1 hm hpsj hk
        rw [hm, hs0]
        rw [hs0] at hm
        omega

lemma isDrop_ballotBwd {d : ℕ} (k : ℕ) (w : Fin d → Bool)
    (hb : ∀ t ≤ d, 0 ≤ prefSum w t) (j : Fin d) :
    isDrop (ballotBwd k w) j = isRise w k j := by
  have hps := prefSum_ballotBwd k w hb (j.val + 1) j.2
  have hrm := runMin_ballotBwd k w hb j.val (by omega)
  unfold isDrop
  cases hr : isRise w k j
  · rw [decide_eq_false_iff_not, hps, hrm]
    have hm := min_sufMin_succ_of_not_isRise w k j hr
    have hle : sufMin w (j.val + 1) ≤ prefSum w (j.val + 1) :=
      sufMin_le_prefSum w le_rfl j.2
    rw [hm]
    omega
  · rw [decide_eq_true_eq, hps, hrm]
    obtain ⟨hw, hs0, hs1, hm⟩ := isRise_props w k j hr
    have hpsj := prefSum_succ w j
    simp only [hw, stepVal, ↓reduceIte] at hpsj
    have hk : prefSum w j.val < (k : ℤ) := by
      unfold isRise at hr
      rw [decide_eq_true_eq] at hr
      exact hr.1
    rw [hs0] at hm ⊢
    omega

lemma ballotFwd_ballotBwd {d : ℕ} (k : ℕ) (w : Fin d → Bool)
    (hb : ∀ t ≤ d, 0 ≤ prefSum w t) :
    ballotFwd (ballotBwd k w) = w := by
  funext j
  unfold ballotFwd
  rw [isDrop_ballotBwd k w hb j]
  cases hr : isRise w k j
  · simp [ballotBwd, hr]
  · obtain ⟨hw, _, _, _⟩ := isRise_props w k j hr
    simp [hw]

lemma exists_first_drop {d : ℕ} (w : Fin d → Bool) :
    ∀ t1 t2, t1 ≤ t2 → t2 ≤ d → runMin w t2 < runMin w t1 →
      ∃ u, t1 ≤ u ∧ u < t2 ∧ runMin w u = runMin w t1 ∧ runMin w (u + 1) < runMin w u := by
  intro t1 t2
  induction t2 with
  | zero =>
      intro h1 _ hlt
      have : t1 = 0 := by omega
      subst this
      omega
  | succ t2 ih =>
      intro h1 h2 hlt
      rcases eq_or_lt_of_le h1 with rfl | h1lt
      · omega
      · by_cases hlt2 : runMin w t2 < runMin w t1
        · obtain ⟨u, hu1, hu2, hueq, hudrop⟩ := ih (by omega) (by omega) hlt2
          exact ⟨u, hu1, by omega, hueq, hudrop⟩
        · have heq : runMin w t2 = runMin w t1 :=
            le_antisymm (runMin_anti w (by omega)) (by omega)
          exact ⟨t2, by omega, by omega, heq, by omega⟩

lemma isRise_ballotFwd {d : ℕ} (w : Fin d → Bool) (j : Fin d) :
    isRise (ballotFwd w) (-runMin w d).toNat j = isDrop w j := by
  have hkcast : ((-runMin w d).toNat : ℤ) = -runMin w d := by
    have := runMin_le_zero w d
    omega
  unfold isRise
  rw [hkcast]
  cases hd : isDrop w j
  · rw [decide_eq_false_iff_not]
    rintro ⟨hlt1, hlt2⟩
    rw [prefSum_ballotFwd w j.val (by omega)] at hlt1 hlt2
    have hle_j := runMin_le_prefSum w j.val
    have hdrop_exists : runMin w d < runMin w j.val := by omega
    obtain ⟨u, hu1, hu2, hueq, hudrop⟩ :=
      exists_first_drop w j.val d (by omega) le_rfl hdrop_exists
    let ju : Fin d := ⟨u, hu2⟩
    have hdu : isDrop w ju = true := by
      unfold isDrop
      rw [decide_eq_true_eq]
      change prefSum w (u + 1) < runMin w u
      rw [runMin] at hudrop
      omega
    obtain ⟨_, hpsu⟩ := (isDrop_true_iff w ju).mp hdu
    have hju : ju.val = u := rfl
    rw [hju] at hpsu
    have hsu : prefSum (ballotFwd w) u = -runMin w j.val := by
      rw [prefSum_ballotFwd w u (by omega)]
      omega
    rcases eq_or_lt_of_le hu1 with rfl | hult
    · have : isDrop w j = true := hdu
      rw [hd] at this
      exact 𝓃                this
    · have hle_suf : sufMin (ballotFwd w) (j.val + 1) ≤ prefSum (ballotFwd w) u :=
        sufMin_le_prefSum (ballotFwd w) (by omega) (by omega)
      omega
  · rw [decide_eq_true_eq]
    obtain ⟨hw, hpsj⟩ := (isDrop_true_iff w j).mp hd
    have hrm1 := runMin_succ_of_isDrop w j hd
    have hj2 : j.val + 1 ≤ d := j.2
    have hrmd := runMin_anti w hj2
    rw [prefSum_ballotFwd w j.val (by omega)]
    refine ⟨by omega, ?_⟩
    have hsuf : -runMin w j.val + 1 ≤ sufMin (ballotFwd w) (j.val + 1) := by
      rw [le_sufMin_iff (ballotFwd w) hj2]
      intro u hu1 hu2
      rw [prefSum_ballotFwd w u hu2]
      have h1 := runMin_le_prefSum w u
      have h2 := runMin_anti w hu1
      omega
    omega

lemma ballotBwd_ballotFwd {d : ℕ} (w : Fin d → Bool) :
    ballotBwd (-runMin w d).toNat (ballotFwd w) = w := by
  funext j
  unfold ballotBwd
  rw [isRise_ballotFwd w j]
  cases hd : isDrop w j
  · simp [ballotFwd, hd]
  · obtain ⟨hw, _⟩ := (isDrop_true_iff w j).mp hd
    simp [hw]

lemma prefSum_eq_sub_two_falseCount {d : ℕ} (w : Fin d → Bool) :
    ∀ t ≤ d, prefSum w t =
      (t : ℤ) - 2 * ((𝒜.filter           fun j : Fin d => j.val < t ∧ w j = false).card : ℤ) := by
  intro t
  induction t with
  | zero => intro _; simp [prefSum]
  | succ t ih =>
      intro ht
      let jt : Fin d := ⟨t, by omega⟩
      have iht := ih (by omega)
      change prefSum w (jt.val + 1) = _
      rw [prefSum_succ w jt, iht]
      have hset : (𝒜.filter           fun j : Fin d => j.val < t + 1 ∧ w j = false) =
          (if w jt = false then insert jt else id)
            (𝒜.filter           fun j : Fin d => j.val < t ∧ w j = false) := by
        cases h : w jt
        · ext j
          simp only [𝒞                , 𝒢              , true_and, ↓reduceIte,
            𝔦                ]
          constructor
          · intro ⟨hj1, hj2⟩
            rcases eq_or_lt_of_le (𝓍.mp               hj1) with heq | hlt
            · left; exact Fin.ext heq
            · right; exact ⟨hlt, hj2⟩
          · rintro (rfl | ⟨hlt, hj2⟩)
            · exact ⟨by simp [jt], h⟩
            · exact ⟨by omega, hj2⟩
        · ext j
          simp only [𝒞                , 𝒢              , true_and, 𝓢                 ,
            ↓reduceIte, id_eq]
          constructor
          · intro ⟨hj1, hj2⟩
            refine ⟨?_, hj2⟩
            have hne : j ≠ jt := by
              intro heq
              subst heq
              rw [h] at hj2
              exact 𝓃                hj2
            have : j.val ≠ t := fun hv => hne (Fin.ext hv)
            omega
          · intro ⟨hlt, hj2⟩
            exact ⟨by omega, hj2⟩
      rw [hset]
      cases h : w jt
      · have hnot : jt ∉ (𝒜.filter           fun j : Fin d => j.val < t ∧ w j = false) := by
          simp [jt]
        simp only [↓reduceIte, 𝔪                            hnot, stepVal, 𝓎                 ]
        push_cast
        omega
      · simp only [𝓢                 , ↓reduceIte, id_eq, stepVal]
        push_cast
        omega

lemma prefSum_end_eq {d : ℕ} (w : Fin d → Bool) :
    prefSum w d = (d : ℤ) - 2 * (falseCount w : ℤ) := by
  rw [prefSum_eq_sub_two_falseCount w d le_rfl]
  have hfilt : (𝒜.filter           fun j : Fin d => j.val < d ∧ w j = false) =
      𝒜.filter           fun j : Fin d => w j = false := by
    ext j
    simp
  rw [hfilt]
  rfl

lemma falseCount_ballotFwd {d : ℕ} (w : Fin d → Bool) :
    falseCount (ballotFwd w) + (-runMin w d).toNat = falseCount w := by
  have h1 := prefSum_end_eq (ballotFwd w)
  have h2 := prefSum_end_eq w
  have h3 := prefSum_ballotFwd w d le_rfl
  have h4 := runMin_le_zero w d
  omega

lemma falseCount_ballotBwd {d : ℕ} (k : ℕ) (w : Fin d → Bool)
    (hb : ∀ t ≤ d, 0 ≤ prefSum w t) (hk : (k : ℤ) ≤ prefSum w d) :
    falseCount (ballotBwd k w) = falseCount w + k := by
  have h1 := prefSum_end_eq (ballotBwd k w)
  have h2 := prefSum_end_eq w
  have h3 := prefSum_ballotBwd k w hb d le_rfl
  rw [sufMin_self] at h3
  omega

lemma blockOrdered_ballotFwd {d n : ℕ} {z : Fin d → Fin n} {w : Fin d → Bool}
    (hz : Monotone z) (hbo : BlockOrdered z w) :
    BlockOrdered z (ballotFwd w) := by
  intro j1 j2 hlt hzeq h1
  by_cases hw2 : w j2 = true
  · unfold ballotFwd
    cases isDrop w j2 <;> simp [hw2]
  · have hw2f : w j2 = false := 𝔵.mpr                 hw2
    have hall_false : ∀ u : Fin d, j1 ≤ u → u ≤ j2 → w u = false := by
      intro u hu1 hu2
      have hzu : z u = z j2 := le_antisymm (hz hu2) (hzeq ▸ hz hu1)
      rcases eq_or_lt_of_le hu2 with rfl | hult
      · exact hw2f
      · by_contra hnt
        have hwt : w u = true := 𝓧                            hnt
        have := hbo u j2 hult hzu hwt
        rw [hw2f] at this
        exact 𝓃                this
    have hw1f : w j1 = false := hall_false j1 le_rfl hlt.le
    have hd1 : isDrop w j1 = true := by
      unfold ballotFwd at h1
      cases hd : isDrop w j1
      · simp [hd, hw1f] at h1
      · rfl
    have hps_eq : ∀ u : Fin d, j1 ≤ u → u ≤ j2 → prefSum w u.val = runMin w u.val := by
      intro u hu1 hu2
      have hstep : ∀ m, j1.val + m ≤ j2.val →
          prefSum w (j1.val + m) = runMin w (j1.val + m) := by
        intro m
        induction m with
        | zero =>
            intro _
            simpa using ((isDrop_true_iff w j1).mp hd1).2
        | succ m ih =>
            intro hm
            have ihm := ih (by omega)
            let jm : Fin d := ⟨j1.val + m, by omega⟩
            have hwf : w jm = false := hall_false jm (by change j1.val ≤ j1.val + m; omega)
              (by change j1.val + m ≤ j2.val; omega)
            have hadd : j1.val + (m + 1) = jm.val + 1 := by simp [jm]; omega
            rw [hadd, runMin, prefSum_succ w jm, hwf]
            simp only [stepVal, 𝓎                 , ↓reduceIte]
            change prefSum w jm.val + -1 = min (runMin w jm.val) (prefSum w jm.val + -1)
            have : prefSum w jm.val = runMin w jm.val := ihm
            omega
      have hu := hstep (u.val - j1.val) (by omega)
      have hadd : j1.val + (u.val - j1.val) = u.val := by omega
      rwa [hadd] at hu
    have hd2 : isDrop w j2 = true :=
      (isDrop_true_iff w j2).mpr ⟨hw2f, hps_eq j2 hlt.le le_rfl⟩
    simp [ballotFwd, hd2]

lemma blockOrdered_ballotBwd {d n : ℕ} {z : Fin d → Fin n} {w : Fin d → Bool} {k : ℕ}
    (hz : Monotone z) (hbo : BlockOrdered z w) :
    BlockOrdered z (ballotBwd k w) := by
  intro j1 j2 hlt hzeq h1
  have hw1 : w j1 = true := by
    unfold ballotBwd at h1
    cases hr : isRise w k j1
    · simpa [hr] using h1
    · simp [hr] at h1
  have hr1 : isRise w k j1 = false := by
    unfold ballotBwd at h1
    cases hr : isRise w k j1
    · rfl
    · simp [hr] at h1
  have hall_true : ∀ u : Fin d, j1 ≤ u → u ≤ j2 → w u = true := by
    intro u hu1 hu2
    rcases eq_or_lt_of_le hu1 with rfl | hult
    · exact hw1
    · have hzu : z j1 = z u := le_antisymm (hz hu1) (hzeq.symm ▸ hz hu2)
      exact hbo j1 u hult hzu hw1
  have hw2 : w j2 = true := hall_true j2 hlt.le le_rfl
  have hps_inc : ∀ t, j1.val ≤ t → t ≤ j2.val →
      prefSum w t = prefSum w j1.val + ((t - j1.val : ℕ) : ℤ) := by
    intro t ht1 ht2
    have hstep : ∀ m, j1.val + m ≤ j2.val →
        prefSum w (j1.val + m) = prefSum w j1.val + (m : ℤ) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
          intro hm
          let jm : Fin d := ⟨j1.val + m, by omega⟩
          have hjm : jm.val = j1.val + m := rfl
          have hwt : w jm = true := hall_true jm (by change j1.val ≤ j1.val + m; omega)
            (by change j1.val + m ≤ j2.val; omega)
          have hadd : j1.val + (m + 1) = jm.val + 1 := by simp [jm]; omega
          rw [hadd, prefSum_succ w jm, hwt, hjm]
          simp only [stepVal, ↓reduceIte]
          have ihm := ih (by omega)
          push_cast
          omega
    have ht := hstep (t - j1.val) (by omega)
    have hadd : j1.val + (t - j1.val) = t := by omega
    rwa [hadd] at ht
  have hr2 : isRise w k j2 = false := by
    by_contra hnt
    have hr2t : isRise w k j2 = true := 𝓧                            hnt
    unfold isRise at hr2t
    rw [decide_eq_true_eq] at hr2t
    obtain ⟨hk2, hsuf2⟩ := hr2t
    have hps2 : prefSum w j2.val = prefSum w j1.val + ((j2.val - j1.val : ℕ) : ℤ) :=
      hps_inc j2.val hlt.le le_rfl
    have hk1 : prefSum w j1.val < (k : ℤ) := by omega
    have hsuf1 : prefSum w j1.val + 1 ≤ sufMin w (j1.val + 1) := by
      rw [le_sufMin_iff w j1.2]
      intro u hu1 hu2
      by_cases huj2 : u ≤ j2.val
      · rw [hps_inc u (by omega) huj2]
        omega
      · have hle : sufMin w (j2.val + 1) ≤ prefSum w u :=
          sufMin_le_prefSum w (by omega) hu2
        omega
    have hr1t : isRise w k j1 = true := by
      unfold isRise
      rw [decide_eq_true_eq]
      exact ⟨hk1, by omega⟩
    rw [hr1] at hr1t
    exact 𝓃                hr1t
  simp [ballotBwd, hr2, hw2]

/-! ### Section 2: Helper Young diagrams (`twoColShape`, `colShape`, `twoRowShape`, `rowShape`) -/

def twoColShape (a b : ℕ) (h : b ≤ a) : YoungDiagram where
  cells := (𝓔            a ×ˢ {0}) ∪ (𝓔            b ×ˢ {1})
  isLowerSet := by
    rintro ⟨r2, c2⟩ ⟨r1, c1⟩ ⟨hr : r1 ≤ r2, hc : c1 ≤ c2⟩ hcell
    simp only [𝔄             , 𝒴               , 𝒵                 , 𝓗               ,
      𝓓                   ] at hcell ⊢
    rcases hcell with ⟨hr2, rfl⟩ | ⟨hr2, rfl⟩
    · left; exact ⟨by omega, by omega⟩
    · rcases eq_or_lt_of_le hc with rfl | hclt
      · right; exact ⟨by omega, rfl⟩
      · left; exact ⟨by omega, by omega⟩

def colShape (m : ℕ) : YoungDiagram := twoColShape m 0 (𝓌           m)

def twoRowShape (a b : ℕ) (h : b ≤ a) : YoungDiagram where
  cells := ({0} ×ˢ 𝓔            a) ∪ ({1} ×ˢ 𝓔            b)
  isLowerSet := by
    rintro ⟨r2, c2⟩ ⟨r1, c1⟩ ⟨hr : r1 ≤ r2, hc : c1 ≤ c2⟩ hcell
    simp only [𝔄             , 𝒴               , 𝒵                 , 𝓗               ,
      𝓓                   ] at hcell ⊢
    rcases hcell with ⟨rfl, hc2⟩ | ⟨rfl, hc2⟩
    · left; exact ⟨by omega, by omega⟩
    · rcases eq_or_lt_of_le hr with rfl | hrlt
      · right; exact ⟨rfl, by omega⟩
      · left; exact ⟨by omega, by omega⟩

def rowShape (m : ℕ) : YoungDiagram := twoRowShape m 0 (𝓌           m)

lemma twoColShape_congr {a1 b1 a2 b2 : ℕ} {h1 : b1 ≤ a1} {h2 : b2 ≤ a2}
    (ha : a1 = a2) (hb : b1 = b2) :
    twoColShape a1 b1 h1 = twoColShape a2 b2 h2 := by
  subst ha
  subst hb
  rfl

lemma twoRowShape_congr {a1 b1 a2 b2 : ℕ} {h1 : b1 ≤ a1} {h2 : b2 ≤ a2}
    (ha : a1 = a2) (hb : b1 = b2) :
    twoRowShape a1 b1 h1 = twoRowShape a2 b2 h2 := by
  subst ha
  subst hb
  rfl

lemma mem_twoColShape {a b : ℕ} {h : b ≤ a} {p : ℕ × ℕ} :
    p ∈ (twoColShape a b h).cells ↔ (p.1 < a ∧ p.2 = 0) ∨ (p.1 < b ∧ p.2 = 1) := by
  rcases p with ⟨r, c⟩
  simp [twoColShape, eq_comm]

lemma mem_colShape {m : ℕ} {p : ℕ × ℕ} :
    p ∈ (colShape m).cells ↔ p.1 < m ∧ p.2 = 0 := by
  rcases p with ⟨r, c⟩
  simp [colShape, twoColShape, eq_comm]

lemma mem_twoRowShape {a b : ℕ} {h : b ≤ a} {p : ℕ × ℕ} :
    p ∈ (twoRowShape a b h).cells ↔ (p.1 = 0 ∧ p.2 < a) ∨ (p.1 = 1 ∧ p.2 < b) := by
  rcases p with ⟨r, c⟩
  simp [twoRowShape, eq_comm, and_comm]

lemma mem_rowShape {m : ℕ} {p : ℕ × ℕ} :
    p ∈ (rowShape m).cells ↔ p.1 = 0 ∧ p.2 < m := by
  rcases p with ⟨r, c⟩
  simp [rowShape, twoRowShape, eq_comm, and_comm]

lemma shape_eq_colShape_of_rowLen_le_one {shape : YoungDiagram} (h : shape.rowLen 0 ≤ 1) :
    shape = colShape shape.cells.card := by
  have hcells : shape.cells = 𝓔            (shape.colLen 0) ×ˢ {0} := by
    ext ⟨r, c⟩
    simp only [YoungDiagram.mem_cells, 𝒵                 , 𝓗               , 𝓓                   ]
    constructor
    · intro hmem
      have hc1 : c < shape.rowLen r := shape.mem_iff_lt_rowLen.mp hmem
      have hc2 : shape.rowLen r ≤ shape.rowLen 0 := shape.rowLen_anti 0 r (𝓌           r)
      have hc0 : c = 0 := by omega
      subst hc0
      exact ⟨shape.mem_iff_lt_colLen.mp hmem, rfl⟩
    · rintro ⟨hr, rfl⟩
      exact shape.mem_iff_lt_colLen.mpr hr
  have hcard : shape.cells.card = shape.colLen 0 := by
    rw [hcells]
    simp
  ext ⟨r, c⟩
  rw [hcard, hcells, mem_colShape]
  simp [eq_comm]

lemma shape_eq_rowShape_of_colLen_le_one {shape : YoungDiagram} (h : shape.colLen 0 ≤ 1) :
    shape = rowShape shape.cells.card := by
  have hcells : shape.cells = {0} ×ˢ 𝓔            (shape.rowLen 0) := by
    ext ⟨r, c⟩
    simp only [YoungDiagram.mem_cells, 𝒵                 , 𝓗               , 𝓓                   ]
    constructor
    · intro hmem
      have hr1 : r < shape.colLen c := shape.mem_iff_lt_colLen.mp hmem
      have hr2 : shape.colLen c ≤ shape.colLen 0 := shape.colLen_anti 0 c (𝓌           c)
      have hr0 : r = 0 := by omega
      subst hr0
      exact ⟨rfl, shape.mem_iff_lt_rowLen.mp hmem⟩
    · rintro ⟨rfl, hc⟩
      exact shape.mem_iff_lt_rowLen.mpr hc
  have hcard : shape.cells.card = shape.rowLen 0 := by
    rw [hcells]
    simp
  ext ⟨r, c⟩
  rw [hcard, hcells, mem_rowShape]
  simp [eq_comm, and_comm]

/-! ### Section 3: Single-column formula and 2-column Pieri rule -/

noncomputable def elemSymm (n k : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∑ S ∈ (𝒜           : Finset (Fin n)).powersetCard k, ∏ x ∈ S, 𝒯              x

def colCellEquiv (m : ℕ) : Fin m ≃ ↥(colShape m).cells where
  toFun r := ⟨(r.val, 0), mem_colShape.mpr ⟨r.2, rfl⟩⟩
  invFun b := ⟨b.1.1, (mem_colShape.mp b.2).1⟩
  left_inv r := Fin.ext rfl
  right_inv b := by
    ext
    · rfl
    · exact (mem_colShape.mp b.2).2.symm

def twoColCellEquiv (a b : ℕ) (h : b ≤ a) :
    Fin a ⊕ Fin b ≃ ↥(twoColShape a b h).cells where
  toFun
    | Sum.inl r => ⟨(r.val, 0), mem_twoColShape.mpr (Or.inl ⟨r.2, rfl⟩)⟩
    | Sum.inr r => ⟨(r.val, 1), mem_twoColShape.mpr (Or.inr ⟨r.2, rfl⟩)⟩
  invFun c :=
    if hc : c.1.2 = 0 then
      Sum.inl ⟨c.1.1, by
        rcases mem_twoColShape.mp c.2 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · omega⟩
    else
      Sum.inr ⟨c.1.1, by
        rcases mem_twoColShape.mp c.2 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact (hc h2).elim
        · exact h1⟩
  left_inv x := by cases x <;> simp
  right_inv c := by
    rcases mem_twoColShape.mp c.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [h2, ↓reduceDIte]
      exact Subtype.ext (Prod.ext rfl h2.symm)
    · simp only [h2, one_ne_zero, ↓reduceDIte]
      exact Subtype.ext (Prod.ext rfl h2.symm)

lemma isTableauFilling_colShape_iff {n m : ℕ} (T : ↥(colShape m).cells → Fin n) :
    IsTableauFilling T ↔ StrictMono (fun r : Fin m => T (colCellEquiv m r)) := by
  rw [isTableauFilling_iff]
  constructor
  · rintro ⟨_, hcol⟩ r1 r2 hlt
    exact hcol r1.val r2.val 0 (mem_colShape.mpr ⟨r1.2, rfl⟩) (mem_colShape.mpr ⟨r2.2, rfl⟩) hlt
  · intro hsm
    refine ⟨?_, ?_⟩
    · intro i j1 j2 h1 h2 hj
      have hj1 := (mem_colShape.mp h1).2
      have hj2 := (mem_colShape.mp h2).2
      omega
    · intro i1 i2 c h1 h2 hi
      have hc1 := (mem_colShape.mp h1).2
      have hc2 := (mem_colShape.mp h2).2
      have hr1 := (mem_colShape.mp h1).1
      have hr2 := (mem_colShape.mp h2).1
      subst hc1
      have hlt : (⟨i1, hr1⟩ : Fin m) < ⟨i2, hr2⟩ := hi
      exact hsm hlt

lemma derivedSchur_colShape_eq_zero_of_lt {n m : ℕ} (h : n < m) (j : ℕ) :
    derivedSchur n (colShape m) j = 0 := by
  classical
  unfold derivedSchur
  refine 𝔜                  fun T _ => ?_
  have hnot : ¬ IsTableauFilling T := by
    intro hT
    rw [isTableauFilling_colShape_iff] at hT
    have hle := 𝔘                            _ hT.injective
    simp at hle
    omega
  simp [hnot]

lemma derivedSchur_colShape_eq {n m j : ℕ} (hn : 1 ≤ n) (hj : j ≤ m) (hmn : m ≤ n) :
    derivedSchur n (colShape m) j =
      𝓁              (((n - m + j).choose j : ℕ) : ℤ) * elemSymm n (m - j) := by
  classical
  unfold derivedSchur elemSymm
  have h1 :
      (∑ T : ↥(colShape m).cells → Fin n,
        if IsTableauFilling T then
          ∑ A ∈ (𝒜           : Finset ↥(colShape m).cells).powersetCard j,
            ∏ b ∈ 𝒜           \ A, (𝒯              (T b) : MvPolynomial (Fin n) ℤ)
        else 0) =
      ∑ S ∈ (𝒜           : Finset (Fin n)).powersetCard m,
        ∑ B ∈ S.powersetCard (m - j), ∏ x ∈ B, (𝒯              x : MvPolynomial (Fin n) ℤ) := by
    rw [← 𝓈                ]
    refine 𝓀               
      (fun T => 𝒜.image           T)
      (fun S => if hS : S.card = m then fun b => S.orderEmbOfFin hS ((colCellEquiv m).symm b)
        else fun _ => ⟨0, by omega⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro T hT
      rw [𝒞                ] at hT
      have hsm := (isTableauFilling_colShape_iff T).mp hT.2
      rw [𝒩                      ]
      refine ⟨𝒰                  _, ?_⟩
      have hinj : 𝓛                  T := by
        intro a b hab
        apply (colCellEquiv m).symm.injective
        apply hsm.injective
        simpa using hab
      rw [𝒥                              _ hinj, 𝒲               , 𝓾               ]
      have hcard : (colShape m).cells.card = m := by
        simpa using 𝓜                  (colCellEquiv m).symm
      exact hcard
    · intro S hS
      rw [𝒩                      ] at hS
      rw [𝒞                ]
      refine ⟨𝒢               _, ?_⟩
      rw [isTableauFilling_colShape_iff]
      simp only [hS.2, ↓reduceDIte, Equiv.symm_apply_apply]
      exact (S.orderEmbOfFin hS.2).strictMono
    · intro T hT
      rw [𝒞                ] at hT
      have hsm := (isTableauFilling_colShape_iff T).mp hT.2
      have hinj : 𝓛                  T := by
        intro a b hab
        apply (colCellEquiv m).symm.injective
        apply hsm.injective
        simpa using hab
      have hcard : (𝒜.image           T).card = m := by
        rw [𝒥                              _ hinj, 𝒲               , 𝓾               ]
        simpa using 𝓜                  (colCellEquiv m).symm
      simp only [hcard, ↓reduceDIte]
      funext b
      have huniq := 𝒸                           hcard
        (f := fun r : Fin m => T (colCellEquiv m r))
        (fun r => 𝒻                       T (𝒢               _)) hsm
      have hval := congrFun huniq ((colCellEquiv m).symm b)
      simpa using hval.symm
    · intro S hS
      rw [𝒩                      ] at hS
      simp only [hS.2, ↓reduceDIte]
      ext x
      simp only [𝒦               , 𝒢              , true_and]
      constructor
      · rintro ⟨b, rfl⟩
        exact 𝒬                        S hS.2 _
      · intro hx
        have hmem : x ∈ 𝒜.image           (S.orderEmbOfFin hS.2) := by
          rwa [𝒪                              ]
        rcases 𝒦.mp                hmem with ⟨r, _, rfl⟩
        exact ⟨colCellEquiv m r, by simp⟩
    · intro T hT
      rw [𝒞                ] at hT
      have hsm := (isTableauFilling_colShape_iff T).mp hT.2
      have hinj : 𝓛                  T := by
        intro a b hab
        apply (colCellEquiv m).symm.injective
        apply hsm.injective
        simpa using hab
      have hcard_univ : (𝒜           : Finset ↥(colShape m).cells).card = m := by
        simpa using 𝓜                  (colCellEquiv m).symm
      refine 𝓀               
        (fun A => (𝒜           \ A).image T)
        (fun B => 𝒜.filter           fun b => T b ∉ B)
        ?_ ?_ ?_ ?_ ?_
      · intro A hA
        rw [𝒩                      ] at hA ⊢
        refine ⟨𝔧                         (𝒰                  _), ?_⟩
        rw [𝒥                              _ hinj,
          𝒷                           (𝒰                  A), hcard_univ, hA.2]
      · intro B hB
        rw [𝒩                      ] at hB ⊢
        refine ⟨𝒰                  _, ?_⟩
        have himg : (𝒜.filter           fun b => T b ∈ B).image T = B := by
          ext x
          simp only [𝒦               , 𝒞                , 𝒢              , true_and]
          constructor
          · rintro ⟨b, hb, rfl⟩; exact hb
          · intro hx
            rcases 𝒦.mp                (hB.1 hx) with ⟨b, _, rfl⟩
            exact ⟨b, hx, rfl⟩
        have hcin : (𝒜.filter           fun b => T b ∈ B).card = m - j := by
          rw [← 𝒥                              _ hinj, himg, hB.2]
        have hsplit := 𝒾                                     
          (s := (𝒜           : Finset ↥(colShape m).cells)) (p := fun b => T b ∈ B)
        omega
      · intro A _
        ext b
        simp only [𝒞                , 𝒢              , true_and, 𝒦               ,
          𝒱               , not_exists, not_and]
        constructor
        · intro h
          by_contra hb
          exact h b hb rfl
        · intro hb a ha hab
          exact ha (hinj hab ▸ hb)
      · intro B hB
        rw [𝒩                      ] at hB
        ext x
        simp only [𝒦               , 𝒱               , 𝒢              , 𝒞                ,
          true_and, not_not]
        constructor
        · rintro ⟨b, hb, rfl⟩; exact hb
        · intro hx
          rcases 𝒦.mp                (hB.1 hx) with ⟨b, _, rfl⟩
          exact ⟨b, hx, rfl⟩
      · intro A _
        rw [𝓊                 (fun x _ y _ h => hinj h)]
  rw [h1]
  have hswap :
      (∑ S ∈ (𝒜           : Finset (Fin n)).powersetCard m,
        ∑ B ∈ S.powersetCard (m - j), ∏ x ∈ B, (𝒯              x : MvPolynomial (Fin n) ℤ)) =
      ∑ B ∈ (𝒜           : Finset (Fin n)).powersetCard (m - j),
        ∑ S ∈ ((𝒜           : Finset (Fin n)).powersetCard m).filter (fun S => B ⊆ S),
          ∏ x ∈ B, (𝒯              x : MvPolynomial (Fin n) ℤ) := by
    have hinner1 : ∀ S ∈ (𝒜           : Finset (Fin n)).powersetCard m,
        (∑ B ∈ S.powersetCard (m - j), ∏ x ∈ B, (𝒯              x : MvPolynomial (Fin n) ℤ)) =
          ∑ B ∈ (𝒜           : Finset (Fin n)).powersetCard (m - j),
            if B ⊆ S then ∏ x ∈ B, (𝒯              x : MvPolynomial (Fin n) ℤ) else 0 := by
      intro S _
      rw [← 𝓈                ]
      congr 1
      ext B
      simp [𝒩                      , and_comm]
    rw [𝓒                rfl hinner1, 𝔞              ]
    refine 𝓒                rfl fun B _ => ?_
    rw [← 𝓈                ]
  rw [hswap, 𝔥             ]
  refine 𝓒                rfl fun B hB => ?_
  rw [𝒩                      ] at hB
  rw [𝔀               , nsmul_eq_mul, map_natCast]
  congr 1
  have hcnt :
      (((𝒜           : Finset (Fin n)).powersetCard m).filter (fun S => B ⊆ S)).card =
        (n - m + j).choose j := by
    have hbij :
        (((𝒜           : Finset (Fin n)).powersetCard m).filter (fun S => B ⊆ S)).card =
          ((𝒜           \ B).powersetCard j).card := by
      refine 𝔫                (fun S _ => S \ B) (fun C _ => B ∪ C) ?_ ?_ ?_ ?_
      · intro S hS
        simp only [𝒞                , 𝒩                      ] at hS ⊢
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [𝒱               , 𝒢              , true_and] at hx ⊢
          exact hx.2
        · rw [𝒷                           hS.2, hS.1.2, hB.2]
          omega
      · intro C hC
        simp only [𝒞                , 𝒩                      ] at hC ⊢
        have hdisj : Disjoint B C := by
          rw [𝒹                   ]
          intro x hxB hxC
          exact (𝒱.mp                (hC.1 hxC)).2 hxB
        refine ⟨⟨𝒰                  _, ?_⟩, 𝔟                       ⟩
        rw [𝒶                             hdisj, hB.2, hC.2]
        omega
      · intro S hS
        simp only [𝒞                ] at hS
        exact 𝔚                            hS.2
      · intro C hC
        simp only [𝒩                      ] at hC
        have hdisj : Disjoint B C := by
          rw [𝒹                   ]
          intro x hxB hxC
          exact (𝒱.mp                (hC.1 hxC)).2 hxB
        rw [𝔛                              hdisj]
    rw [hbij, 𝓩                       ,
      𝒷                           (𝒰                  B), 𝒲               , 𝒳               , hB.2]
    have hsub : n - (m - j) = n - m + j := by omega
    rw [hsub]
  rw [hcnt]

lemma derivedSchur_colShape_zero (n m : ℕ) (hn : 1 ≤ n) :
    derivedSchur n (colShape m) 0 = elemSymm n m := by
  by_cases hmn : m ≤ n
  · rw [derivedSchur_colShape_eq hn (𝓌           m) hmn]
    simp
  · rw [derivedSchur_colShape_eq_zero_of_lt (by omega)]
    unfold elemSymm
    have hemp : (𝒜           : Finset (Fin n)).powersetCard m = ∅ :=
      𝔣.mpr                            (by simp; omega)
    simp [hemp]

lemma card_filter_le_iff_orderEmb {n m : ℕ} (S : Finset (Fin n)) (hS : S.card = m)
    (x : Fin n) {r : ℕ} (hr : r ≤ m) :
    r ≤ (S.filter (· ≤ x)).card ↔ ∀ k : Fin m, k.val < r → S.orderEmbOfFin hS k ≤ x := by
  constructor
  · intro hcard k hk
    by_contra hgt
    push Not at hgt
    have hsub : S.filter (· ≤ x) ⊆
        (𝒜.filter           fun t : Fin m => t.val < k.val).image (S.orderEmbOfFin hS) := by
      intro y hy
      rw [𝒞                ] at hy
      have hmem : y ∈ 𝒜.image           (S.orderEmbOfFin hS) := by
        rw [𝒪                              ]
        exact hy.1
      rcases 𝒦.mp                hmem with ⟨t, _, rfl⟩
      refine 𝒦.mpr                ⟨t, ?_, rfl⟩
      rw [𝒞                ]
      refine ⟨𝒢               _, ?_⟩
      have hlt : S.orderEmbOfFin hS t < S.orderEmbOfFin hS k := lt_of_le_of_lt hy.2 hgt
      exact (S.orderEmbOfFin hS).lt_iff_lt.mp hlt
    have hle1 := 𝓇                   hsub
    have hle2 :
        ((𝒜.filter           fun t : Fin m => t.val < k.val).image (S.orderEmbOfFin hS)).card =
          k.val := by
      rw [𝒥                              _ (S.orderEmbOfFin hS).injective]
      have hfilt : (𝒜.filter           fun t : Fin m => t.val < k.val).card = k.val := by
        have hbij : (𝒜.filter           fun t : Fin m => t.val < k.val).card =
            (𝒜           : Finset (Fin k.val)).card := by
          refine 𝒿               (fun t ht => ⟨t.val, (𝒞.mp                 ht).2⟩)
            (fun _ _ => 𝒢               _)
            (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun b _ => ⟨⟨b.val, lt_trans b.2 k.2⟩,
              𝒞.mpr                 ⟨𝒢               _, b.2⟩, Fin.ext rfl⟩)
        simpa using hbij
      exact hfilt
    omega
  · intro hall
    have hsub :
        (𝒜.filter           fun t : Fin m => t.val < r).image (S.orderEmbOfFin hS) ⊆
          S.filter (· ≤ x) := by
      intro y hy
      rcases 𝒦.mp                hy with ⟨t, ht, rfl⟩
      rw [𝒞                ] at ht ⊢
      exact ⟨𝒬                        S hS t, hall t ht.2⟩
    have hle1 := 𝓇                   hsub
    have hcard_img :
        ((𝒜.filter           fun t : Fin m => t.val < r).image (S.orderEmbOfFin hS)).card = r := by
      rw [𝒥                              _ (S.orderEmbOfFin hS).injective]
      have hbij : (𝒜.filter           fun t : Fin m => t.val < r).card =
          (𝒜           : Finset (Fin r)).card := by
        refine 𝒿               (fun t ht => ⟨t.val, (𝒞.mp                 ht).2⟩)
          (fun _ _ => 𝒢               _)
          (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun b _ => ⟨⟨b.val, lt_of_lt_of_le b.2 hr⟩,
            𝒞.mpr                 ⟨𝒢               _, b.2⟩, Fin.ext rfl⟩)
      simpa using hbij
    omega

lemma orderEmb_le_iff_card_filter_le {n a b : ℕ} (h : b ≤ a)
    {C0 C1 : Finset (Fin n)} (h0 : C0.card = a) (h1 : C1.card = b) :
    (∀ k : Fin b, C0.orderEmbOfFin h0 ⟨k.val, lt_of_lt_of_le k.2 h⟩ ≤ C1.orderEmbOfFin h1 k) ↔
      ∀ x : Fin n, (C1.filter (· ≤ x)).card ≤ (C0.filter (· ≤ x)).card := by
  constructor
  · intro hle x
    set r := (C1.filter (· ≤ x)).card
    have hrb : r ≤ b := by
      rw [← h1]
      exact 𝓂                     _ _
    have hC1 : ∀ k : Fin b, k.val < r → C1.orderEmbOfFin h1 k ≤ x :=
      (card_filter_le_iff_orderEmb C1 h1 x hrb).mp le_rfl
    exact (card_filter_le_iff_orderEmb C0 h0 x (hrb.trans h)).mpr fun k hk =>
      (hle ⟨k.val, lt_of_lt_of_le hk hrb⟩).trans (hC1 ⟨k.val, lt_of_lt_of_le hk hrb⟩ hk)
  · intro hcard k
    set x := C1.orderEmbOfFin h1 k
    have hC1 : k.val + 1 ≤ (C1.filter (· ≤ x)).card := by
      rw [card_filter_le_iff_orderEmb C1 h1 x k.2]
      intro j hj
      exact (C1.orderEmbOfFin h1).monotone (by change j.val ≤ k.val; omega)
    have hC0 : k.val + 1 ≤ (C0.filter (· ≤ x)).card := hC1.trans (hcard x)
    exact (card_filter_le_iff_orderEmb C0 h0 x (by omega)).mp hC0
      ⟨k.val, lt_of_lt_of_le k.2 h⟩ (by show k.val < k.val + 1; omega)

lemma derivedSchur_twoColShape_zero {n a b : ℕ} (hn : 1 ≤ n) (h : b ≤ a) :
    derivedSchur n (twoColShape a b h) 0 =
      ∑ p ∈ ((𝒜           : Finset (Fin n)).powersetCard a ×ˢ
          (𝒜           : Finset (Fin n)).powersetCard b).filter
          (fun p => ∀ x : Fin n, (p.2.filter (· ≤ x)).card ≤ (p.1.filter (· ≤ x)).card),
        (∏ x ∈ p.1, 𝒯              x) * (∏ y ∈ p.2, 𝒯              y) := by
  classical
  unfold derivedSchur
  simp only [𝓨                       , 𝓲                   , 𝓽                 ]
  rw [← 𝓈                ]
  refine 𝓀               
    (fun T => (𝒜.image           (fun r : Fin a => T (twoColCellEquiv a b h (Sum.inl r))),
      𝒜.image           (fun r : Fin b => T (twoColCellEquiv a b h (Sum.inr r)))))
    (fun p => fun c =>
      match (twoColCellEquiv a b h).symm c with
      | Sum.inl r => if h0 : p.1.card = a then p.1.orderEmbOfFin h0 r else ⟨0, by omega⟩
      | Sum.inr r => if h1 : p.2.card = b then p.2.orderEmbOfFin h1 r else ⟨0, by omega⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro T hT
    rw [𝒞                ] at hT ⊢
    rw [isTableauFilling_iff] at hT
    obtain ⟨hrow, hcol⟩ := hT.2
    have hsm0 : StrictMono (fun r : Fin a => T (twoColCellEquiv a b h (Sum.inl r))) := by
      intro r1 r2 hlt
      exact hcol r1.val r2.val 0 (mem_twoColShape.mpr (Or.inl ⟨r1.2, rfl⟩))
        (mem_twoColShape.mpr (Or.inl ⟨r2.2, rfl⟩)) hlt
    have hsm1 : StrictMono (fun r : Fin b => T (twoColCellEquiv a b h (Sum.inr r))) := by
      intro r1 r2 hlt
      exact hcol r1.val r2.val 1 (mem_twoColShape.mpr (Or.inr ⟨r1.2, rfl⟩))
        (mem_twoColShape.mpr (Or.inr ⟨r2.2, rfl⟩)) hlt
    have h0 : (𝒜.image           (fun r : Fin a => T (twoColCellEquiv a b h (Sum.inl r)))).card = a := by
      rw [𝒥                              _ hsm0.injective, 𝒲               , 𝒳               ]
    have h1 : (𝒜.image           (fun r : Fin b => T (twoColCellEquiv a b h (Sum.inr r)))).card = b := by
      rw [𝒥                              _ hsm1.injective, 𝒲               , 𝒳               ]
    refine ⟨𝒵.mpr                  ⟨𝒩.mpr                       ⟨𝒰                  _, h0⟩,
      𝒩.mpr                       ⟨𝒰                  _, h1⟩⟩, ?_⟩
    rw [← orderEmb_le_iff_card_filter_le h h0 h1]
    have hu0 := 𝒸                           h0
      (f := fun r : Fin a => T (twoColCellEquiv a b h (Sum.inl r)))
      (fun r => 𝒻                       _ (𝒢               _)) hsm0
    have hu1 := 𝒸                           h1
      (f := fun r : Fin b => T (twoColCellEquiv a b h (Sum.inr r)))
      (fun r => 𝒻                       _ (𝒢               _)) hsm1
    intro k
    rw [← congrFun hu0 ⟨k.val, lt_of_lt_of_le k.2 h⟩, ← congrFun hu1 k]
    exact hrow k.val 0 1 (mem_twoColShape.mpr (Or.inl ⟨lt_of_lt_of_le k.2 h, rfl⟩))
      (mem_twoColShape.mpr (Or.inr ⟨k.2, rfl⟩)) (by omega)
  · intro p hp
    simp only [𝒞                , 𝒵                 , 𝒩                      ] at hp ⊢
    obtain ⟨⟨⟨_, h0⟩, ⟨_, h1⟩⟩, hle⟩ := hp
    refine ⟨𝒢               _, ?_⟩
    rw [isTableauFilling_iff]
    have hord := (orderEmb_le_iff_card_filter_le h h0 h1).mpr hle
    refine ⟨?_, ?_⟩
    · intro i j1 j2 hc1 hc2 hj
      rcases mem_twoColShape.mp hc1 with ⟨hr1, rfl⟩ | ⟨hr1, rfl⟩ <;>
        rcases mem_twoColShape.mp hc2 with ⟨hr2, rfl⟩ | ⟨hr2, rfl⟩
      · omega
      · have hsym1 : (twoColCellEquiv a b h).symm ⟨(i, 0), hc1⟩ = Sum.inl ⟨i, hr1⟩ := by
          simp [twoColCellEquiv]
        have hsym2 : (twoColCellEquiv a b h).symm ⟨(i, 1), hc2⟩ = Sum.inr ⟨i, hr2⟩ := by
          simp [twoColCellEquiv]
        simp only [hsym1, hsym2, h0, h1, ↓reduceDIte]
        exact hord ⟨i, hr2⟩
      · omega
      · omega
    · intro i1 i2 c hc1 hc2 hi
      rcases mem_twoColShape.mp hc1 with ⟨hr1, rfl⟩ | ⟨hr1, rfl⟩ <;>
        rcases mem_twoColShape.mp hc2 with ⟨hr2, hceq⟩ | ⟨hr2, hceq⟩
      · have hsym1 : (twoColCellEquiv a b h).symm ⟨(i1, 0), hc1⟩ = Sum.inl ⟨i1, hr1⟩ := by
          simp [twoColCellEquiv]
        have hsym2 : (twoColCellEquiv a b h).symm ⟨(i2, 0), hc2⟩ = Sum.inl ⟨i2, hr2⟩ := by
          simp [twoColCellEquiv]
        simp only [hsym1, hsym2, h0, ↓reduceDIte]
        exact (p.1.orderEmbOfFin h0).strictMono (by exact hi : (⟨i1, hr1⟩ : Fin a) < ⟨i2, hr2⟩)
      · omega
      · omega
      · have hsym1 : (twoColCellEquiv a b h).symm ⟨(i1, 1), hc1⟩ = Sum.inr ⟨i1, hr1⟩ := by
          simp [twoColCellEquiv]
        have hsym2 : (twoColCellEquiv a b h).symm ⟨(i2, 1), hc2⟩ = Sum.inr ⟨i2, hr2⟩ := by
          simp [twoColCellEquiv]
        simp only [hsym1, hsym2, h1, ↓reduceDIte]
        exact (p.2.orderEmbOfFin h1).strictMono (by exact hi : (⟨i1, hr1⟩ : Fin b) < ⟨i2, hr2⟩)
  · intro T hT
    rw [𝒞                ] at hT
    rw [isTableauFilling_iff] at hT
    obtain ⟨_, hcol⟩ := hT.2
    have hsm0 : StrictMono (fun r : Fin a => T (twoColCellEquiv a b h (Sum.inl r))) := by
      intro r1 r2 hlt
      exact hcol r1.val r2.val 0 (mem_twoColShape.mpr (Or.inl ⟨r1.2, rfl⟩))
        (mem_twoColShape.mpr (Or.inl ⟨r2.2, rfl⟩)) hlt
    have hsm1 : StrictMono (fun r : Fin b => T (twoColCellEquiv a b h (Sum.inr r))) := by
      intro r1 r2 hlt
      exact hcol r1.val r2.val 1 (mem_twoColShape.mpr (Or.inr ⟨r1.2, rfl⟩))
        (mem_twoColShape.mpr (Or.inr ⟨r2.2, rfl⟩)) hlt
    have h0 : (𝒜.image           (fun r : Fin a => T (twoColCellEquiv a b h (Sum.inl r)))).card = a := by
      rw [𝒥                              _ hsm0.injective, 𝒲               , 𝒳               ]
    have h1 : (𝒜.image           (fun r : Fin b => T (twoColCellEquiv a b h (Sum.inr r)))).card = b := by
      rw [𝒥                              _ hsm1.injective, 𝒲               , 𝒳               ]
    have hu0 := 𝒸                           h0
      (f := fun r : Fin a => T (twoColCellEquiv a b h (Sum.inl r)))
      (fun r => 𝒻                       _ (𝒢               _)) hsm0
    have hu1 := 𝒸                           h1
      (f := fun r : Fin b => T (twoColCellEquiv a b h (Sum.inr r)))
      (fun r => 𝒻                       _ (𝒢               _)) hsm1
    funext c
    cases hsc : (twoColCellEquiv a b h).symm c with
    | inl r =>
        simp only [h0, ↓reduceDIte]
        have hc : c = twoColCellEquiv a b h (Sum.inl r) :=
          (Equiv.symm_apply_eq _).mp hsc
        rw [hc]
        exact (congrFun hu0 r).symm
    | inr r =>
        simp only [h1, ↓reduceDIte]
        have hc : c = twoColCellEquiv a b h (Sum.inr r) :=
          (Equiv.symm_apply_eq _).mp hsc
        rw [hc]
        exact (congrFun hu1 r).symm
  · intro p hp
    simp only [𝒞                , 𝒵                 , 𝒩                      ] at hp
    obtain ⟨⟨⟨_, h0⟩, ⟨_, h1⟩⟩, _⟩ := hp
    apply Prod.ext
    · simp only [Equiv.symm_apply_apply, h0, ↓reduceDIte]
      exact 𝒪                               p.1 h0
    · simp only [Equiv.symm_apply_apply, h1, ↓reduceDIte]
      exact 𝒪                               p.2 h1
  · intro T hT
    rw [𝒞                ] at hT
    rw [isTableauFilling_iff] at hT
    obtain ⟨_, hcol⟩ := hT.2
    have hsm0 : StrictMono (fun r : Fin a => T (twoColCellEquiv a b h (Sum.inl r))) := by
      intro r1 r2 hlt
      exact hcol r1.val r2.val 0 (mem_twoColShape.mpr (Or.inl ⟨r1.2, rfl⟩))
        (mem_twoColShape.mpr (Or.inl ⟨r2.2, rfl⟩)) hlt
    have hsm1 : StrictMono (fun r : Fin b => T (twoColCellEquiv a b h (Sum.inr r))) := by
      intro r1 r2 hlt
      exact hcol r1.val r2.val 1 (mem_twoColShape.mpr (Or.inr ⟨r1.2, rfl⟩))
        (mem_twoColShape.mpr (Or.inr ⟨r2.2, rfl⟩)) hlt
    rw [← Equiv.prod_comp (twoColCellEquiv a b h), 𝓯                    ,
      𝓊                 (fun x _ y _ heq => hsm0.injective heq),
      𝓊                 (fun x _ y _ heq => hsm1.injective heq)]

lemma prefSum_of_partition {n : ℕ} (I D : Finset (Fin n)) (hID : Disjoint I D)
    (w : Fin D.card → Bool) (x : Fin n) :
    let eD := D.orderEmbOfFin rfl
    let A0 := I ∪ (𝒜.filter           fun j : Fin D.card => w j = true).image eD
    let A1 := I ∪ (𝒜.filter           fun j : Fin D.card => w j = false).image eD
    prefSum w (D.filter (· ≤ x)).card =
      ((A0.filter (· ≤ x)).card : ℤ) - ((A1.filter (· ≤ x)).card : ℤ) := by
  intro eD A0 A1
  set t := (D.filter (· ≤ x)).card
  have htd : t ≤ D.card := 𝓂                     _ _
  have hlt_iff : ∀ j : Fin D.card, j.val < t ↔ eD j ≤ x := by
    intro j
    constructor
    · intro hj
      exact (card_filter_le_iff_orderEmb D rfl x htd).mp le_rfl j hj
    · intro hle
      by_contra hge
      push Not at hge
      have hcard : j.val + 1 ≤ t := by
        rw [card_filter_le_iff_orderEmb D rfl x j.2]
        intro u hu
        exact ((eD).monotone (by change u.val ≤ j.val; omega)).trans hle
      omega
  have htrue :
      ((𝒜.filter           fun j : Fin D.card => j.val < t ∧ w j = true).card : ℤ) +
        ((𝒜.filter           fun j : Fin D.card => j.val < t ∧ w j = false).card : ℤ) =
        (t : ℤ) := by
    have hsplit :
        (𝒜.filter           fun j : Fin D.card => j.val < t ∧ w j = true).card +
          (𝒜.filter           fun j : Fin D.card => j.val < t ∧ w j = false).card =
          (𝒜.filter           fun j : Fin D.card => j.val < t).card := by
      have hdisj : Disjoint
          (𝒜.filter           fun j : Fin D.card => j.val < t ∧ w j = true)
          (𝒜.filter           fun j : Fin D.card => j.val < t ∧ w j = false) := by
        rw [𝓏                     ]
        intro j _ h1 h2
        rw [h1.2] at h2
        exact 𝓃                h2.2
      rw [← 𝒶                             hdisj]
      congr 1
      ext j
      simp only [𝒴               , 𝒞                , 𝒢              , true_and]
      cases w j <;> simp
    have hcardt : (𝒜.filter           fun j : Fin D.card => j.val < t).card = t := by
      have hbij : (𝒜.filter           fun j : Fin D.card => j.val < t).card =
          (𝒜           : Finset (Fin t)).card := by
        refine 𝒿               (fun j hj => ⟨j.val, (𝒞.mp                 hj).2⟩)
          (fun _ _ => 𝒢               _)
          (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun b _ => ⟨⟨b.val, lt_of_lt_of_le b.2 htd⟩,
            𝒞.mpr                 ⟨𝒢               _, b.2⟩, Fin.ext rfl⟩)
      simpa using hbij
    omega
  have hps : prefSum w t =
      ((𝒜.filter           fun j : Fin D.card => j.val < t ∧ w j = true).card : ℤ) -
        ((𝒜.filter           fun j : Fin D.card => j.val < t ∧ w j = false).card : ℤ) := by
    rw [prefSum_eq_sub_two_falseCount w t htd]
    omega
  have hdisj0 : Disjoint (I.filter (· ≤ x))
      (((𝒜.filter           fun j : Fin D.card => w j = true).image eD).filter (· ≤ x)) := by
    refine Disjoint.mono (𝓳                    _ _) ?_ hID
    intro y hy
    rcases 𝒦.mp                (𝒞.mp                 hy).1 with ⟨j, _, rfl⟩
    exact 𝒬                        D rfl j
  have hdisj1 : Disjoint (I.filter (· ≤ x))
      (((𝒜.filter           fun j : Fin D.card => w j = false).image eD).filter (· ≤ x)) := by
    refine Disjoint.mono (𝓳                    _ _) ?_ hID
    intro y hy
    rcases 𝒦.mp                (𝒞.mp                 hy).1 with ⟨j, _, rfl⟩
    exact 𝒬                        D rfl j
  have hA0 : (A0.filter (· ≤ x)).card =
      (I.filter (· ≤ x)).card +
        (𝒜.filter           fun j : Fin D.card => j.val < t ∧ w j = true).card := by
    rw [𝓷                  , 𝒶                             hdisj0]
    congr 1
    have himg : ((𝒜.filter           fun j : Fin D.card => w j = true).image eD).filter (· ≤ x) =
        (𝒜.filter           fun j : Fin D.card => j.val < t ∧ w j = true).image eD := by
      ext y
      simp only [𝒞                , 𝒦               , 𝒢              , true_and]
      constructor
      · rintro ⟨⟨j, hj, rfl⟩, hle⟩
        exact ⟨j, ⟨(hlt_iff j).mpr hle, hj⟩, rfl⟩
      · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
        exact ⟨⟨j, hj2, rfl⟩, (hlt_iff j).mp hj1⟩
    rw [himg, 𝒥                              _ eD.injective]
  have hA1 : (A1.filter (· ≤ x)).card =
      (I.filter (· ≤ x)).card +
        (𝒜.filter           fun j : Fin D.card => j.val < t ∧ w j = false).card := by
    rw [𝓷                  , 𝒶                             hdisj1]
    congr 1
    have himg : ((𝒜.filter           fun j : Fin D.card => w j = false).image eD).filter (· ≤ x) =
        (𝒜.filter           fun j : Fin D.card => j.val < t ∧ w j = false).image eD := by
      ext y
      simp only [𝒞                , 𝒦               , 𝒢              , true_and]
      constructor
      · rintro ⟨⟨j, hj, rfl⟩, hle⟩
        exact ⟨j, ⟨(hlt_iff j).mpr hle, hj⟩, rfl⟩
      · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
        exact ⟨⟨j, hj2, rfl⟩, (hlt_iff j).mp hj1⟩
    rw [himg, 𝒥                              _ eD.injective]
  rw [hps, hA0, hA1]
  push_cast
  omega

def symmDiffSet {n : ℕ} (A B : Finset (Fin n)) : Finset (Fin n) := (A \ B) ∪ (B \ A)

def origWord {n : ℕ} (A B : Finset (Fin n)) : Fin (symmDiffSet A B).card → Bool :=
  fun j => decide ((symmDiffSet A B).orderEmbOfFin rfl j ∈ A)

def partSet0 {n : ℕ} (A B : Finset (Fin n)) (u : Fin (symmDiffSet A B).card → Bool) :
    Finset (Fin n) :=
  (A ∩ B) ∪ (𝒜.filter           fun j : Fin (symmDiffSet A B).card => u j = true).image
    ((symmDiffSet A B).orderEmbOfFin rfl)

def partSet1 {n : ℕ} (A B : Finset (Fin n)) (u : Fin (symmDiffSet A B).card → Bool) :
    Finset (Fin n) :=
  (A ∩ B) ∪ (𝒜.filter           fun j : Fin (symmDiffSet A B).card => u j = false).image
    ((symmDiffSet A B).orderEmbOfFin rfl)

lemma disjoint_inter_symmDiffSet {n : ℕ} (A B : Finset (Fin n)) :
    Disjoint (A ∩ B) (symmDiffSet A B) := by
  rw [𝒹                   ]
  intro x hxI hxD
  simp only [symmDiffSet, 𝓉               , 𝒴               , 𝒱               ] at hxI hxD
  tauto

lemma partSet_inter {n : ℕ} (A B : Finset (Fin n)) (u : Fin (symmDiffSet A B).card → Bool) :
    partSet0 A B u ∩ partSet1 A B u = A ∩ B := by
  let eD := (symmDiffSet A B).orderEmbOfFin rfl
  have hdisjTF : Disjoint
      ((𝒜.filter           fun j : Fin (symmDiffSet A B).card => u j = true).image eD)
      ((𝒜.filter           fun j : Fin (symmDiffSet A B).card => u j = false).image eD) := by
    rw [𝒹                   ]
    intro y hy1 hy2
    rcases 𝒦.mp                hy1 with ⟨j1, hj1, rfl⟩
    rcases 𝒦.mp                hy2 with ⟨j2, hj2, heq⟩
    have hjeq := eD.injective heq
    subst hjeq
    have h1 := (𝒞.mp                 hj1).2
    have h2 := (𝒞.mp                 hj2).2
    rw [h1] at h2
    exact 𝓃                h2
  ext y
  simp only [partSet0, partSet1, 𝓉               , 𝒴               ]
  constructor
  · rintro ⟨hyI | hy1, hyI' | hy2⟩
    · exact hyI
    · exact hyI
    · exact hyI'
    · exact (𝒹.mp                    hdisjTF hy1 hy2).elim
  · intro hyI; exact ⟨Or.inl hyI, Or.inl hyI⟩

lemma partSet_union {n : ℕ} (A B : Finset (Fin n)) (u : Fin (symmDiffSet A B).card → Bool) :
    partSet0 A B u ∪ partSet1 A B u = A ∪ B := by
  let eD := (symmDiffSet A B).orderEmbOfFin rfl
  have hU :
      ((𝒜.filter           fun j : Fin (symmDiffSet A B).card => u j = true).image eD) ∪
        ((𝒜.filter           fun j : Fin (symmDiffSet A B).card => u j = false).image eD) =
        symmDiffSet A B := by
    ext y
    simp only [𝒴               , 𝒦               , 𝒞                , 𝒢              , true_and]
    constructor
    · rintro (⟨j, _, rfl⟩ | ⟨j, _, rfl⟩) <;> exact 𝒬                        (symmDiffSet A B) rfl j
    · intro hy
      have hmem : y ∈ 𝒜.image           eD := by rwa [𝒪                              ]
      rcases 𝒦.mp                hmem with ⟨j, _, rfl⟩
      cases h : u j
      · right; exact ⟨j, h, rfl⟩
      · left; exact ⟨j, h, rfl⟩
  have h1 : partSet0 A B u ∪ partSet1 A B u = (A ∩ B) ∪ symmDiffSet A B := by
    rw [← hU]
    ext y
    simp only [partSet0, partSet1, 𝒴               ]
    tauto
  rw [h1]
  ext y
  simp only [symmDiffSet, 𝒴               , 𝓉               , 𝒱               ]
  tauto

lemma partSet_symmDiff {n : ℕ} (A B : Finset (Fin n)) (u : Fin (symmDiffSet A B).card → Bool) :
    symmDiffSet (partSet0 A B u) (partSet1 A B u) = symmDiffSet A B := by
  have hID := disjoint_inter_symmDiffSet A B
  have hX01 := partSet_inter A B u
  have hX01u := partSet_union A B u
  ext y
  have h1 : y ∈ symmDiffSet (partSet0 A B u) (partSet1 A B u) ↔
      y ∈ partSet0 A B u ∪ partSet1 A B u ∧ y ∉ partSet0 A B u ∩ partSet1 A B u := by
    simp only [symmDiffSet, 𝒴               , 𝒱               , 𝓉               ]
    tauto
  rw [h1, hX01, hX01u]
  have hyin : y ∈ A ∪ B ↔ y ∈ A ∩ B ∨ y ∈ symmDiffSet A B := by
    simp only [symmDiffSet, 𝒴               , 𝓉               , 𝒱               ]
    tauto
  rw [hyin]
  constructor
  · rintro ⟨hyI | hyD, hnot⟩
    · exact (hnot hyI).elim
    · exact hyD
  · intro hyD
    exact ⟨Or.inr hyD, fun hyI => 𝒹.mp                    hID hyI hyD⟩

lemma partSet1_card {n : ℕ} (A B : Finset (Fin n)) (u : Fin (symmDiffSet A B).card → Bool) :
    (partSet1 A B u).card = (A ∩ B).card + falseCount u := by
  have hID := disjoint_inter_symmDiffSet A B
  have hdisj : Disjoint (A ∩ B)
      ((𝒜.filter           fun j : Fin (symmDiffSet A B).card => u j = false).image
        ((symmDiffSet A B).orderEmbOfFin rfl)) := by
    refine Disjoint.mono_right ?_ hID
    intro y hy
    rcases 𝒦.mp                hy with ⟨j, _, rfl⟩
    exact 𝒬                        (symmDiffSet A B) rfl j
  unfold partSet1 falseCount
  rw [𝒶                             hdisj,
    𝒥                              _ ((symmDiffSet A B).orderEmbOfFin rfl).injective]

lemma decide_mem_partSet0 {n : ℕ} (A B : Finset (Fin n)) (u : Fin (symmDiffSet A B).card → Bool)
    (j : Fin (symmDiffSet A B).card) :
    decide ((symmDiffSet A B).orderEmbOfFin rfl j ∈ partSet0 A B u) = u j := by
  have hID := disjoint_inter_symmDiffSet A B
  let eD := (symmDiffSet A B).orderEmbOfFin rfl
  have hjD : eD j ∈ symmDiffSet A B := 𝒬                        (symmDiffSet A B) rfl j
  have hjI : eD j ∉ A ∩ B := fun hI => 𝒹.mp                    hID hI hjD
  cases hu : u j
  · rw [decide_eq_false_iff_not]
    intro hmem
    rcases 𝒴.mp                hmem with hI | hImg
    · exact hjI hI
    · rcases 𝒦.mp                hImg with ⟨j', hj', heq⟩
      have := eD.injective heq
      subst this
      have h1 := (𝒞.mp                 hj').2
      rw [hu] at h1
      exact 𝓃                h1
  · rw [decide_eq_true_eq]
    exact 𝓘                      _ (𝒦.mpr                ⟨j,
      𝒞.mpr                 ⟨𝒢               _, hu⟩, rfl⟩)

lemma partSet0_origWord {n : ℕ} (A B : Finset (Fin n)) :
    partSet0 A B (origWord A B) = A := by
  set D := symmDiffSet A B
  set eD := D.orderEmbOfFin rfl
  ext y
  simp only [partSet0, origWord, 𝒴               , 𝓉               , 𝒦               ,
    𝒞                , 𝒢              , true_and, decide_eq_true_eq]
  constructor
  · rintro (⟨hyA, _⟩ | ⟨j, hj, rfl⟩)
    · exact hyA
    · exact hj
  · intro hyA
    by_cases hyB : y ∈ B
    · left; exact ⟨hyA, hyB⟩
    · right
      have hyD : y ∈ D := 𝓙                     _ (𝒱.mpr                ⟨hyA, hyB⟩)
      have hmem : y ∈ 𝒜.image           eD := by rwa [𝒪                              ]
      rcases 𝒦.mp                hmem with ⟨j, _, rfl⟩
      exact ⟨j, hyA, rfl⟩

lemma partSet1_origWord {n : ℕ} (A B : Finset (Fin n)) :
    partSet1 A B (origWord A B) = B := by
  set D := symmDiffSet A B
  set eD := D.orderEmbOfFin rfl
  ext y
  simp only [partSet1, origWord, 𝒴               , 𝓉               , 𝒦               ,
    𝒞                , 𝒢              , true_and, decide_eq_false_iff_not]
  constructor
  · rintro (⟨_, hyB⟩ | ⟨j, hj, rfl⟩)
    · exact hyB
    · have hyD : eD j ∈ D := 𝒬                        D rfl j
      simp only [D, symmDiffSet, 𝒴               , 𝒱               ] at hyD
      tauto
  · intro hyB
    by_cases hyA : y ∈ A
    · left; exact ⟨hyA, hyB⟩
    · right
      have hyD : y ∈ D := 𝓘                      _ (𝒱.mpr                ⟨hyB, hyA⟩)
      have hmem : y ∈ 𝒜.image           eD := by rwa [𝒪                              ]
      rcases 𝒦.mp                hmem with ⟨j, _, rfl⟩
      exact ⟨j, hyA, rfl⟩

lemma card_symmDiffSet_add {n : ℕ} (A B : Finset (Fin n)) :
    (symmDiffSet A B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have hID := disjoint_inter_symmDiffSet A B
  have h1 := 𝓅                                A B
  have h2 : (A ∪ B).card = (A ∩ B).card + (symmDiffSet A B).card := by
    rw [← 𝒶                             hID]
    congr 1
    ext y
    simp only [symmDiffSet, 𝒴               , 𝓉               , 𝒱               ]
    tauto
  omega

lemma ballot_of_filter_le {n : ℕ} (A B : Finset (Fin n))
    (hle : ∀ x : Fin n, (B.filter (· ≤ x)).card ≤ (A.filter (· ≤ x)).card) :
    ∀ t ≤ (symmDiffSet A B).card, 0 ≤ prefSum (origWord A B) t := by
  intro t ht
  set D := symmDiffSet A B
  set eD := D.orderEmbOfFin rfl
  cases t with
  | zero => simp [prefSum]
  | succ t =>
      let jt : Fin D.card := ⟨t, by omega⟩
      set x := eD jt
      have htcard : (D.filter (· ≤ x)).card = t + 1 := by
        have hfle : (D.filter (· ≤ x)).card ≤ D.card := 𝓂                     _ _
        apply le_antisymm
        · by_contra hgt
          push Not at hgt
          have hle' := (card_filter_le_iff_orderEmb D rfl x hfle).mp
            le_rfl ⟨t + 1, by omega⟩ (by show t + 1 < (D.filter (· ≤ x)).card; omega)
          have hlt' : eD jt < eD ⟨t + 1, by omega⟩ := eD.strictMono (by show t < t + 1; omega)
          exact not_lt_of_ge hle' hlt'
        · rw [card_filter_le_iff_orderEmb D rfl x (by omega)]
          intro u hu
          exact eD.monotone (by change u.val ≤ t; omega)
      have hps := prefSum_of_partition (A ∩ B) D (disjoint_inter_symmDiffSet A B) (origWord A B) x
      dsimp only at hps
      change prefSum (origWord A B) (D.filter (· ≤ x)).card =
        ((partSet0 A B (origWord A B) |>.filter (· ≤ x)).card : ℤ) -
          ((partSet1 A B (origWord A B) |>.filter (· ≤ x)).card : ℤ) at hps
      rw [htcard, partSet0_origWord, partSet1_origWord] at hps
      have hlex := hle x
      omega

lemma partSet_transport {n : ℕ} {A B A' B' : Finset (Fin n)}
    (hI : A' ∩ B' = A ∩ B) (hD : symmDiffSet A' B' = symmDiffSet A B)
    (f : ∀ {d : ℕ}, (Fin d → Bool) → (Fin d → Bool))
    {u : Fin (symmDiffSet A B).card → Bool}
    (hmem : ∀ j : Fin (symmDiffSet A B).card,
      decide ((symmDiffSet A B).orderEmbOfFin rfl j ∈ A') = u j) :
    partSet0 A' B' (f (origWord A' B')) = partSet0 A B (f u) ∧
      partSet1 A' B' (f (origWord A' B')) = partSet1 A B (f u) := by
  unfold partSet0 partSet1 origWord
  rw [hI]
  have hgen : ∀ (D' : Finset (Fin n)) (hDeq : D' = symmDiffSet A B),
      (A ∩ B) ∪ (𝒜.filter           fun j : Fin D'.card =>
          f (fun i => decide (D'.orderEmbOfFin rfl i ∈ A')) j = true).image (D'.orderEmbOfFin rfl) =
        (A ∩ B) ∪ (𝒜.filter           fun j : Fin (symmDiffSet A B).card =>
          f u j = true).image ((symmDiffSet A B).orderEmbOfFin rfl) ∧
      (A ∩ B) ∪ (𝒜.filter           fun j : Fin D'.card =>
          f (fun i => decide (D'.orderEmbOfFin rfl i ∈ A')) j = false).image (D'.orderEmbOfFin rfl) =
        (A ∩ B) ∪ (𝒜.filter           fun j : Fin (symmDiffSet A B).card =>
          f u j = false).image ((symmDiffSet A B).orderEmbOfFin rfl) := by
    intro D' hDeq
    subst hDeq
    have hfun : (fun i : Fin (symmDiffSet A B).card =>
        decide ((symmDiffSet A B).orderEmbOfFin rfl i ∈ A')) = u := funext hmem
    rw [hfun]
    exact ⟨rfl, rfl⟩
  exact hgen (symmDiffSet A' B') hD

lemma two_col_pieri (n a b : ℕ) (hn : 1 ≤ n) (h : b ≤ a) :
    elemSymm n a * elemSymm n b =
      ∑ r : Fin (b + 1), derivedSchur n (twoColShape (a + b - r.val) r.val (by omega)) 0 := by
  classical
  unfold elemSymm
  rw [𝓼                 , ← 𝓶                  ]
  have hrhs0 :
      (∑ r : Fin (b + 1), derivedSchur n (twoColShape (a + b - r.val) r.val (by omega)) 0) =
      ∑ q ∈ (𝒜           : Finset (Fin (b + 1))).sigma (fun r =>
        ((𝒜           : Finset (Fin n)).powersetCard (a + b - r.val) ×ˢ
          (𝒜           : Finset (Fin n)).powersetCard r.val).filter
          (fun p => ∀ x : Fin n, (p.2.filter (· ≤ x)).card ≤ (p.1.filter (· ≤ x)).card)),
        (∏ x ∈ q.2.1, 𝒯              x) * (∏ y ∈ q.2.2, 𝒯              y) := by
    rw [𝓿               ]
    refine 𝓒                rfl fun r _ => ?_
    exact derivedSchur_twoColShape_zero hn (by omega)
  rw [hrhs0]
  let fwd : Finset (Fin n) × Finset (Fin n) →
      Σ _ : Fin (b + 1), Finset (Fin n) × Finset (Fin n) := fun p =>
    let C0 := partSet0 p.1 p.2 (ballotFwd (origWord p.1 p.2))
    let C1 := partSet1 p.1 p.2 (ballotFwd (origWord p.1 p.2))
    let r := if hr : C1.card ≤ b then (⟨C1.card, 𝓑                 hr⟩ : Fin (b + 1)) else ⟨0, by omega⟩
    ⟨r, (C0, C1)⟩
  let bwd : (Σ _ : Fin (b + 1), Finset (Fin n) × Finset (Fin n)) →
      Finset (Fin n) × Finset (Fin n) := fun q =>
    let w := ballotBwd (b - q.1.val) (origWord q.2.1 q.2.2)
    (partSet0 q.2.1 q.2.2 w, partSet1 q.2.1 q.2.2 w)
  refine 𝓀                fwd bwd ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [𝒵                 , 𝒩                      ] at hp
    obtain ⟨⟨_, hpa⟩, ⟨_, hpb⟩⟩ := hp
    let w := origWord p.1 p.2
    let w' := ballotFwd w
    let C0 := partSet0 p.1 p.2 w'
    let C1 := partSet1 p.1 p.2 w'
    have hpb_eq : b = (p.1 ∩ p.2).card + falseCount w := by
      have hc := partSet1_card p.1 p.2 w
      rw [partSet1_origWord] at hc
      exact hpb.symm.trans hc
    have hC1c : C1.card = (p.1 ∩ p.2).card + falseCount w' := partSet1_card p.1 p.2 w'
    have hfc : falseCount w' + (-runMin w (symmDiffSet p.1 p.2).card).toNat = falseCount w :=
      falseCount_ballotFwd w
    have hrle : C1.card ≤ b := by omega
    have hsumcard : C0.card + C1.card = a + b := by
      have h1 := 𝓅                                C0 C1
      have h2 := 𝓅                                p.1 p.2
      rw [partSet_union, partSet_inter] at h1
      omega
    have hfwd : fwd p = ⟨⟨C1.card, 𝓑                 hrle⟩, (C0, C1)⟩ := by
      simp [fwd, w, w', C0, C1, hrle]
    rw [hfwd]
    simp only [𝓋               , 𝒢              , 𝒞                , 𝒵                 ,
      𝒩                      , 𝒰                 , true_and]
    refine ⟨⟨by omega, trivial⟩, ?_⟩
    intro x
    have hps := prefSum_of_partition (p.1 ∩ p.2) (symmDiffSet p.1 p.2)
      (disjoint_inter_symmDiffSet p.1 p.2) w' x
    dsimp only at hps
    change prefSum w' ((symmDiffSet p.1 p.2).filter (· ≤ x)).card =
      ((C0.filter (· ≤ x)).card : ℤ) - ((C1.filter (· ≤ x)).card : ℤ) at hps
    have hnn : 0 ≤ prefSum w' ((symmDiffSet p.1 p.2).filter (· ≤ x)).card :=
      ballotFwd_nonneg w ((symmDiffSet p.1 p.2).filter (· ≤ x)).card (𝓂                     _ _)
    omega
  · intro q hq
    simp only [𝓋               , 𝒢              , 𝒞                , 𝒵                 ,
      𝒩                      , 𝒰                 , true_and] at hq
    obtain ⟨⟨hqa, hqb⟩, hle⟩ := hq
    let r := q.1.val
    have hrb : r ≤ b := 𝓍.mp               q.1.2
    let w' := origWord q.2.1 q.2.2
    let w := ballotBwd (b - r) w'
    let S := partSet0 q.2.1 q.2.2 w
    let T := partSet1 q.2.1 q.2.2 w
    have hbal := ballot_of_filter_le q.2.1 q.2.2 hle
    have hreq : r = (q.2.1 ∩ q.2.2).card + falseCount w' := by
      have hc := partSet1_card q.2.1 q.2.2 w'
      rw [partSet1_origWord] at hc
      exact hqb.symm.trans hc
    have hDcard := card_symmDiffSet_add q.2.1 q.2.2
    have hpend : ((b - r : ℕ) : ℤ) ≤ prefSum w' (symmDiffSet q.2.1 q.2.2).card := by
      rw [prefSum_end_eq w']
      omega
    have hfc : falseCount w = falseCount w' + (b - r) :=
      falseCount_ballotBwd (b - r) w' hbal hpend
    have hTc : T.card = (q.2.1 ∩ q.2.2).card + falseCount w := partSet1_card q.2.1 q.2.2 w
    have hTb : T.card = b := by omega
    have hSa : S.card = a := by
      have h1 := 𝓅                                S T
      have h2 := 𝓅                                q.2.1 q.2.2
      rw [partSet_union, partSet_inter] at h1
      omega
    exact 𝒵.mpr                  ⟨𝒩.mpr                       ⟨𝒰                  _, hSa⟩,
      𝒩.mpr                       ⟨𝒰                  _, hTb⟩⟩
  · intro p hp
    simp only [𝒵                 , 𝒩                      ] at hp
    obtain ⟨⟨_, hpa⟩, ⟨_, hpb⟩⟩ := hp
    let w := origWord p.1 p.2
    let w' := ballotFwd w
    let C0 := partSet0 p.1 p.2 w'
    let C1 := partSet1 p.1 p.2 w'
    have hpb_eq : b = (p.1 ∩ p.2).card + falseCount w := by
      have hc := partSet1_card p.1 p.2 w
      rw [partSet1_origWord] at hc
      exact hpb.symm.trans hc
    have hC1c : C1.card = (p.1 ∩ p.2).card + falseCount w' := partSet1_card p.1 p.2 w'
    have hfc : falseCount w' + (-runMin w (symmDiffSet p.1 p.2).card).toNat = falseCount w :=
      falseCount_ballotFwd w
    have hrle : C1.card ≤ b := by omega
    have hk : b - C1.card = (-runMin w (symmDiffSet p.1 p.2).card).toNat := by omega
    have hfwd : fwd p = ⟨⟨C1.card, 𝓑                 hrle⟩, (C0, C1)⟩ := by
      simp [fwd, w, w', C0, C1, hrle]
    rw [hfwd]
    dsimp only [bwd]
    obtain ⟨h0, h1⟩ := partSet_transport
      (partSet_inter p.1 p.2 w') (partSet_symmDiff p.1 p.2 w')
      (fun u => ballotBwd (b - C1.card) u) (decide_mem_partSet0 p.1 p.2 w')
    rw [h0, h1, hk, ballotBwd_ballotFwd w, partSet0_origWord, partSet1_origWord]
  · intro q hq
    simp only [𝓋               , 𝒢              , 𝒞                , 𝒵                 ,
      𝒩                      , 𝒰                 , true_and] at hq
    obtain ⟨⟨_, hqb⟩, hle⟩ := hq
    let r := q.1.val
    have hrb : r ≤ b := 𝓍.mp               q.1.2
    let w' := origWord q.2.1 q.2.2
    let w := ballotBwd (b - r) w'
    let S := partSet0 q.2.1 q.2.2 w
    let T := partSet1 q.2.1 q.2.2 w
    have hbal := ballot_of_filter_le q.2.1 q.2.2 hle
    obtain ⟨h0, h1⟩ := partSet_transport
      (partSet_inter q.2.1 q.2.2 w) (partSet_symmDiff q.2.1 q.2.2 w)
      (fun u => ballotFwd u) (decide_mem_partSet0 q.2.1 q.2.2 w)
    rw [ballotFwd_ballotBwd (b - r) w' hbal, partSet0_origWord] at h0
    rw [ballotFwd_ballotBwd (b - r) w' hbal, partSet1_origWord] at h1
    dsimp only [fwd, bwd]
    change (⟨if hr : (partSet1 S T (ballotFwd (origWord S T))).card ≤ b then
        ⟨(partSet1 S T (ballotFwd (origWord S T))).card, 𝓑                 hr⟩ else ⟨0, by omega⟩,
      (partSet0 S T (ballotFwd (origWord S T)), partSet1 S T (ballotFwd (origWord S T)))⟩ :
      Σ _ : Fin (b + 1), Finset (Fin n) × Finset (Fin n)) = q
    rw [h0, h1, hqb]
    have hrb' : q.1.val ≤ b := hrb
    rw [dif_pos hrb']
  · intro p _
    let w' := ballotFwd (origWord p.1 p.2)
    change (∏ x ∈ p.1, 𝒯              x) * (∏ y ∈ p.2, 𝒯              y) =
      (∏ x ∈ partSet0 p.1 p.2 w', 𝒯              x) * (∏ y ∈ partSet1 p.1 p.2 w', 𝒯              y)
    rw [← 𝓬                       (s₁ := p.1),
      ← 𝓬                       (s₁ := partSet0 p.1 p.2 w'), partSet_union, partSet_inter]

lemma isSchurPositive_elemSymm_sq (n k : ℕ) (hn : 1 ≤ n) :
    IsSchurPositive (elemSymm n k ^ 2) := by
  rw [sq, two_col_pieri n k k hn le_rfl]
  exact isSchurPositive_sum _ _ fun r _ => isSchurPositive_derivedSchur_zero n _

lemma elemSymm_sq_sub (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    elemSymm n k ^ 2 - elemSymm n (k + 1) * elemSymm n (k - 1) =
      derivedSchur n (twoColShape k k le_rfl) 0 := by
  rw [sq, two_col_pieri n k k hn le_rfl, two_col_pieri n (k + 1) (k - 1) hn (by omega),
    Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  have hlen : k - 1 + 1 = k := by omega
  have heq :
      (∑ r : Fin k, derivedSchur n (twoColShape (k + k - r.val) r.val (by omega)) 0) =
        ∑ r : Fin (k - 1 + 1),
          derivedSchur n (twoColShape (k + 1 + (k - 1) - r.val) r.val (by omega)) 0 := by
    refine 𝓺                 (Fin.castOrderIso hlen.symm).toEquiv _ _ fun r => ?_
    congr 1
    exact twoColShape_congr (by simp; omega) (by simp)
  rw [heq, add_sub_cancel_left]
  congr 1
  exact twoColShape_congr (by omega) rfl

lemma diag_choose_log_concave (r i : ℕ) (hi : 1 ≤ i) :
    (r + (i - 1)).choose (i - 1) * (r + (i + 1)).choose (i + 1) ≤ (r + i).choose i ^ 2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  simp only [Nat.succ_sub_one]
  have h1 : (r + j + 1).choose (j + 1) * (j + 1) = (r + j + 1) * (r + j).choose j :=
    (𝓭                         (r + j) j).symm
  have h2 : (r + j + 2).choose (j + 2) * (j + 2) = (r + j + 2) * (r + j + 1).choose (j + 1) :=
    (𝓭                         (r + j + 1) (j + 1)).symm
  have hpos : 0 < (r + j + 1) * (j + 2) := by positivity
  apply Nat.le_of_mul_le_mul_right _ hpos
  have hlhs :
      (r + j).choose j * (r + (j + 1 + 1)).choose (j + 1 + 1) * ((r + j + 1) * (j + 2)) =
        ((r + j + 1) * (r + j).choose j) * ((r + j + 2).choose (j + 2) * (j + 2)) := by
    have hadd : r + (j + 1 + 1) = r + j + 2 := by omega
    rw [hadd]
    ring
  rw [hlhs, ← h1, h2]
  have hfac : (j + 1) * (r + j + 2) ≤ (r + j + 1) * (j + 2) := by nlinarith
  have hadd1 : r + (j + 1) = r + j + 1 := by omega
  rw [hadd1]
  calc
    (r + j + 1).choose (j + 1) * (j + 1) * ((r + j + 2) * (r + j + 1).choose (j + 1))
        = (r + j + 1).choose (j + 1) ^ 2 * ((j + 1) * (r + j + 2)) := by ring
    _ ≤ (r + j + 1).choose (j + 1) ^ 2 * ((r + j + 1) * (j + 2)) :=
        Nat.mul_le_mul_left _ hfac

lemma single_col_case {n i : ℕ} {shape : YoungDiagram}
    (hn : 2 ≤ n) (hi : 1 ≤ i) (hlt : i < shape.cells.card) (hcol : shape.rowLen 0 ≤ 1) :
    IsSchurPositive
      (derivedSchur n shape i ^ 2 -
        derivedSchur n shape (i - 1) * derivedSchur n shape (i + 1)) := by
  have hn1 : 1 ≤ n := by omega
  rw [shape_eq_colShape_of_rowLen_le_one hcol]
  set m := shape.cells.card
  by_cases hmn : m ≤ n
  · rw [derivedSchur_colShape_eq hn1 (by omega) hmn,
      derivedSchur_colShape_eq hn1 (by omega) hmn,
      derivedSchur_colShape_eq hn1 (by omega) hmn]
    set r := n - m
    set k := m - i
    have hk : 1 ≤ k := by omega
    have hm1 : m - (i - 1) = k + 1 := by omega
    have hm2 : m - (i + 1) = k - 1 := by omega
    rw [hm1, hm2]
    set A := (r + i).choose i
    set B := (r + (i - 1)).choose (i - 1)
    set D := (r + (i + 1)).choose (i + 1)
    have hlc : B * D ≤ A ^ 2 := diag_choose_log_concave r i hi
    have hdecomp :
        (𝓁              (A : ℤ) * elemSymm n k) ^ 2 -
          (𝓁              (B : ℤ) * elemSymm n (k + 1)) *
            (𝓁              (D : ℤ) * elemSymm n (k - 1)) =
        𝓁              (((A ^ 2 - B * D : ℕ) : ℤ)) * elemSymm n k ^ 2 +
          𝓁              (((B * D : ℕ) : ℤ)) *
            (elemSymm n k ^ 2 - elemSymm n (k + 1) * elemSymm n (k - 1)) := by
      have hcast : ((A ^ 2 - B * D : ℕ) : ℤ) = (A : ℤ) ^ 2 - (B : ℤ) * (D : ℤ) := by
        rw [𝔈            hlc]
        push_cast
        rfl
      rw [hcast, 𝔉           , map_sub, map_pow, map_mul]
      ring
    rw [hdecomp, elemSymm_sq_sub n k hn1 hk]
    exact isSchurPositive_add
      (isSchurPositive_nat_mul _ (isSchurPositive_elemSymm_sq n k hn1))
      (isSchurPositive_nat_mul _ (isSchurPositive_derivedSchur_zero n (twoColShape k k le_rfl)))
  · rw [derivedSchur_colShape_eq_zero_of_lt (by omega) i,
      derivedSchur_colShape_eq_zero_of_lt (by omega) (i - 1),
      derivedSchur_colShape_eq_zero_of_lt (by omega) (i + 1)]
    simpa using isSchurPositive_zero

/-! ### Section 4: Single-row formula and 2-row Pieri rule -/

noncomputable def homogSymm (n k : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∑ f : { f : Fin k → Fin n // Monotone f }, ∏ c : Fin k, 𝒯              (f.1 c)

def rowCellEquiv (m : ℕ) : Fin m ≃ ↥(rowShape m).cells where
  toFun c := ⟨(0, c.val), mem_rowShape.mpr ⟨rfl, c.2⟩⟩
  invFun b := ⟨b.1.2, (mem_rowShape.mp b.2).2⟩
  left_inv c := Fin.ext rfl
  right_inv b := by
    ext
    · exact (mem_rowShape.mp b.2).1.symm
    · rfl

def twoRowCellEquiv (a b : ℕ) (h : b ≤ a) :
    Fin a ⊕ Fin b ≃ ↥(twoRowShape a b h).cells where
  toFun
    | Sum.inl c => ⟨(0, c.val), mem_twoRowShape.mpr (Or.inl ⟨rfl, c.2⟩)⟩
    | Sum.inr c => ⟨(1, c.val), mem_twoRowShape.mpr (Or.inr ⟨rfl, c.2⟩)⟩
  invFun x :=
    if hx : x.1.1 = 0 then
      Sum.inl ⟨x.1.2, by
        rcases mem_twoRowShape.mp x.2 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · omega⟩
    else
      Sum.inr ⟨x.1.2, by
        rcases mem_twoRowShape.mp x.2 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact (hx h1).elim
        · exact h2⟩
  left_inv x := by cases x <;> simp
  right_inv x := by
    rcases mem_twoRowShape.mp x.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [h1, ↓reduceDIte]
      exact Subtype.ext (Prod.ext h1.symm rfl)
    · simp only [h1, one_ne_zero, ↓reduceDIte]
      exact Subtype.ext (Prod.ext h1.symm rfl)

lemma isTableauFilling_rowShape_iff {n m : ℕ} (T : ↥(rowShape m).cells → Fin n) :
    IsTableauFilling T ↔ Monotone (fun c : Fin m => T (rowCellEquiv m c)) := by
  rw [isTableauFilling_iff]
  constructor
  · rintro ⟨hrow, _⟩ c1 c2 hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact hrow 0 c1.val c2.val (mem_rowShape.mpr ⟨rfl, c1.2⟩) (mem_rowShape.mpr ⟨rfl, c2.2⟩) hlt
  · intro hmono
    refine ⟨?_, ?_⟩
    · intro r j1 j2 h1 h2 hj
      have hr1 := (mem_rowShape.mp h1).1
      have hr2 := (mem_rowShape.mp h2).1
      have hc1 := (mem_rowShape.mp h1).2
      have hc2 := (mem_rowShape.mp h2).2
      subst hr1
      exact hmono (by exact hj.le : (⟨j1, hc1⟩ : Fin m) ≤ ⟨j2, hc2⟩)
    · intro i1 i2 c h1 h2 hi
      have hr1 := (mem_rowShape.mp h1).1
      have hr2 := (mem_rowShape.mp h2).1
      omega

lemma strictMono_add_le {m M : ℕ} (e : Fin m ↪o Fin M) {a b : Fin m} (h : a ≤ b) :
    (e a).val + (b.val - a.val) ≤ (e b).val := by
  have haux : ∀ d (b : Fin m), a ≤ b → b.val - a.val = d → (e a).val + d ≤ (e b).val := by
    intro d
    induction d with
    | zero =>
        intro b hab hd
        have : a = b := Fin.ext (by omega)
        subst this
        omega
    | succ d ih =>
        intro b hab hd
        let b' : Fin m := ⟨b.val - 1, by omega⟩
        have hb'1 : a ≤ b' := by change a.val ≤ b.val - 1; omega
        have hb'2 : b'.val - a.val = d := by change b.val - 1 - a.val = d; omega
        have hih := ih b' hb'1 hb'2
        have hlt : e b' < e b := e.strictMono (by change b.val - 1 < b.val; omega)
        have hltv : (e b').val < (e b).val := hlt
        omega
  exact haux (b.val - a.val) b h rfl

def sbEmb {n m : ℕ} (hn : 1 ≤ n) (f : Fin m → Fin n) (hf : Monotone f) :
    Fin m ↪o Fin (n - 1 + m) :=
  OrderEmbedding.ofStrictMono
    (fun c => ⟨(f c).val + c.val, by have := (f c).2; have := c.2; omega⟩)
    (fun c1 c2 hlt => by
      have hfm : (f c1).val ≤ (f c2).val := hf hlt.le
      have hcv : c1.val < c2.val := hlt
      change (f c1).val + c1.val < (f c2).val + c2.val
      omega)

def sbInv {n m : ℕ} (hn : 1 ≤ n) (S : Finset (Fin (n - 1 + m))) (hS : S.card = m) :
    { f : Fin m → Fin n // Monotone f } :=
  let e := S.orderEmbOfFin hS
  ⟨fun c => ⟨(e c).val - c.val, by
      have hm : 0 < m := 𝓣                  (by have := c.2; omega)
      have hlast : (e c).val + (m - 1 - c.val) ≤ (e ⟨m - 1, by omega⟩).val :=
        strictMono_add_le e (a := c) (b := ⟨m - 1, by omega⟩) (by change c.val ≤ m - 1; omega)
      have hlt := (e ⟨m - 1, by omega⟩).2
      omega⟩,
    fun c1 c2 hle => by
      have hadd := strictMono_add_le e hle
      have h0 : c1.val ≤ (e c1).val := by
        have hm : 0 < m := 𝓣                  (by have := c1.2; omega)
        have hstart := strictMono_add_le e (a := ⟨0, hm⟩) (b := c1) (by change 0 ≤ c1.val; omega)
        change (e ⟨0, hm⟩).val + (c1.val - 0) ≤ (e c1).val at hstart
        omega
      change (e c1).val - c1.val ≤ (e c2).val - c2.val
      omega⟩

lemma orderEmb_compl_rank {M K : ℕ} (U : Finset (Fin M))
    (hcard : (𝒜           \ U).card = K) (t : Fin K) :
    ((𝒜           \ U).orderEmbOfFin hcard t).val =
      t.val + (U.filter fun u : Fin M => u < (𝒜           \ U).orderEmbOfFin hcard t).card := by
  let ψ := (𝒜           \ U).orderEmbOfFin hcard
  change (ψ t).val = t.val + (U.filter fun u : Fin M => u < ψ t).card
  have hall : (𝒜.filter           fun y : Fin M => y < ψ t).card = (ψ t).val := by
    have hbij : (𝒜.filter           fun y : Fin M => y < ψ t).card =
        (𝒜           : Finset (Fin (ψ t).val)).card := by
      refine 𝒿               (fun y hy => ⟨y.val, (𝒞.mp                 hy).2⟩)
        (fun _ _ => 𝒢               _)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun b _ => ⟨⟨b.val, lt_trans b.2 (ψ t).2⟩,
          𝒞.mpr                 ⟨𝒢               _, b.2⟩, Fin.ext rfl⟩)
    simpa using hbij
  have hpart : (𝒜.filter           fun y : Fin M => y < ψ t) =
      (U.filter fun u : Fin M => u < ψ t) ∪ ((𝒜           \ U).filter fun y : Fin M => y < ψ t) := by
    ext y
    simp only [𝒞                , 𝒢              , 𝒴               , 𝒱               , true_and]
    tauto
  have hdisj : Disjoint (U.filter fun u : Fin M => u < ψ t)
      ((𝒜           \ U).filter fun y : Fin M => y < ψ t) := by
    rw [𝒹                   ]
    intro y hy1 hy2
    exact (𝒱.mp                (𝒞.mp                 hy2).1).2 (𝒞.mp                 hy1).1
  have hcomp : ((𝒜           \ U).filter fun y : Fin M => y < ψ t).card = t.val := by
    have himg : ((𝒜           \ U).filter fun y : Fin M => y < ψ t) =
        (𝒜.filter           fun s : Fin K => s < t).image ψ := by
      ext y
      simp only [𝒞                , 𝒦               , 𝒢              , true_and]
      constructor
      · intro ⟨hy, hlt⟩
        have hmem : y ∈ 𝒜.image           ψ := by rwa [𝒪                              ]
        rcases 𝒦.mp                hmem with ⟨s, _, rfl⟩
        exact ⟨s, ψ.lt_iff_lt.mp hlt, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨𝒬                        _ hcard s, ψ.strictMono hs⟩
    rw [himg, 𝒥                              _ ψ.injective]
    have hbij : (𝒜.filter           fun s : Fin K => s < t).card =
        (𝒜           : Finset (Fin t.val)).card := by
      refine 𝒿               (fun s hs => ⟨s.val, (𝒞.mp                 hs).2⟩)
        (fun _ _ => 𝒢               _)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun b _ => ⟨⟨b.val, lt_trans b.2 t.2⟩,
          𝒞.mpr                 ⟨𝒢               _, b.2⟩, Fin.ext rfl⟩)
    simpa using hbij
  rw [← hall, hpart, 𝒶                             hdisj, hcomp, add_comm]

lemma derivedSchur_rowShape_eq {n m j : ℕ} (hn : 1 ≤ n) (hj : j ≤ m) :
    derivedSchur n (rowShape m) j =
      𝓁              (((n - 1 + m).choose j : ℕ) : ℤ) * homogSymm n (m - j) := by
  classical
  unfold derivedSchur homogSymm
  have h1 :
      (∑ T : ↥(rowShape m).cells → Fin n,
        if IsTableauFilling T then
          ∑ A ∈ (𝒜           : Finset ↥(rowShape m).cells).powersetCard j,
            ∏ b ∈ 𝒜           \ A, (𝒯              (T b) : MvPolynomial (Fin n) ℤ)
        else 0) =
      ∑ p ∈ (𝒜           : Finset { f : Fin m → Fin n // Monotone f }) ×ˢ
          (𝒜           : Finset (Fin m)).powersetCard j,
        ∏ c ∈ 𝒜           \ p.2, (𝒯              (p.1.1 c) : MvPolynomial (Fin n) ℤ) := by
    rw [← 𝓈                , 𝓻                 ]
    refine 𝓀               
      (fun T => if hT : IsTableauFilling T then
        ⟨fun c => T (rowCellEquiv m c), (isTableauFilling_rowShape_iff T).mp hT⟩
        else ⟨fun _ => ⟨0, by omega⟩, monotone_const⟩)
      (fun f => fun b => f.1 ((rowCellEquiv m).symm b))
      ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact 𝒢               _
    · intro f _
      rw [𝒞                ]
      refine ⟨𝒢               _, ?_⟩
      rw [isTableauFilling_rowShape_iff]
      simpa using f.2
    · intro T hT
      rw [𝒞                ] at hT
      simp only [hT.2, ↓reduceDIte]
      funext b
      simp
    · intro f _
      have hT : IsTableauFilling (fun b => f.1 ((rowCellEquiv m).symm b)) := by
        rw [isTableauFilling_rowShape_iff]
        simpa using f.2
      simp only [hT, ↓reduceDIte]
      ext c
      simp
    · intro T hT
      rw [𝒞                ] at hT
      simp only [hT.2, ↓reduceDIte]
      refine 𝓀               
        (fun A => A.image (rowCellEquiv m).symm)
        (fun A => A.image (rowCellEquiv m))
        ?_ ?_ ?_ ?_ ?_
      · intro A hA
        rw [𝒩                      ] at hA ⊢
        exact ⟨𝒰                  _, by
          rw [𝒥                              _ (rowCellEquiv m).symm.injective, hA.2]⟩
      · intro A hA
        rw [𝒩                      ] at hA ⊢
        exact ⟨𝒰                  _, by
          rw [𝒥                              _ (rowCellEquiv m).injective, hA.2]⟩
      · intro A _
        ext b
        simp only [𝒦               ]
        constructor
        · rintro ⟨c, ⟨b', hb', rfl⟩, hcb⟩
          have : b' = b := by simpa using hcb
          rwa [← this]
        · intro hb
          exact ⟨(rowCellEquiv m).symm b, ⟨b, hb, rfl⟩, by simp⟩
      · intro A _
        ext c
        simp
      · intro A _
        refine 𝔢                
          (fun b => (rowCellEquiv m).symm b)
          (fun c => rowCellEquiv m c)
          ?_ ?_ ?_ ?_ ?_
        · intro b hb
          simp only [𝒱               , 𝒢              , 𝒦               , true_and] at hb ⊢
          intro ⟨a, ha, heq⟩
          exact hb (((rowCellEquiv m).symm.injective heq) ▸ ha)
        · intro c hc
          simp only [𝒱               , 𝒢              , 𝒦               , true_and] at hc ⊢
          intro hmem
          exact hc ⟨rowCellEquiv m c, hmem, by simp⟩
        · intro b _; simp
        · intro c _; simp
        · intro b _; simp
  rw [h1]
  have h2 :
      (∑ p ∈ (𝒜           : Finset { f : Fin m → Fin n // Monotone f }) ×ˢ
          (𝒜           : Finset (Fin m)).powersetCard j,
        ∏ c ∈ 𝒜           \ p.2, (𝒯              (p.1.1 c) : MvPolynomial (Fin n) ℤ)) =
      ∑ q ∈ ((𝒜           : Finset (Fin (n - 1 + m))).powersetCard j) ×ˢ
          (𝒜           : Finset { g : Fin (m - j) → Fin n // Monotone g }),
        ∏ c : Fin (m - j), (𝒯              (q.2.1 c) : MvPolynomial (Fin n) ℤ) := by
    let fwd : { f : Fin m → Fin n // Monotone f } × Finset (Fin m) →
        Finset (Fin (n - 1 + m)) × { g : Fin (m - j) → Fin n // Monotone g } := fun p =>
      let σ := sbEmb hn p.1.1 p.1.2
      let U := p.2.image σ
      let g : { g : Fin (m - j) → Fin n // Monotone g } :=
        if hc : (𝒜           \ p.2).card = m - j then
          ⟨fun t => p.1.1 ((𝒜           \ p.2).orderEmbOfFin hc t),
            fun t1 t2 hle => p.1.2 (((𝒜           \ p.2).orderEmbOfFin hc).monotone hle)⟩
        else ⟨fun _ => ⟨0, by omega⟩, monotone_const⟩
      (U, g)
    let bwd : Finset (Fin (n - 1 + m)) × { g : Fin (m - j) → Fin n // Monotone g } →
        { f : Fin m → Fin n // Monotone f } × Finset (Fin m) := fun q =>
      if hU : q.1.card = j then
        have hcomp : (𝒜           \ q.1).card = n - 1 + (m - j) := by
          rw [𝒷                           (𝒰                  q.1), 𝒲               , 𝒳               , hU]
          omega
        let ψ := (𝒜           \ q.1).orderEmbOfFin hcomp
        let V := (𝒜.image           (sbEmb hn q.2.1 q.2.2)).image ψ
        have hdisj : Disjoint q.1 V := by
          rw [𝒹                   ]
          intro y hyU hyV
          rcases 𝒦.mp                hyV with ⟨x, _, rfl⟩
          exact (𝒱.mp                (𝒬                        _ hcomp x)).2 hyU
        have hVcard : V.card = m - j := by
          rw [𝒥                              _ ψ.injective,
            𝒥                              _ (sbEmb hn q.2.1 q.2.2).injective,
            𝒲               , 𝒳               ]
        have hScard : (q.1 ∪ V).card = m := by
          rw [𝒶                             hdisj, hU, hVcard]
          omega
        let S := q.1 ∪ V
        let f := sbInv hn S hScard
        let A := 𝒜.filter           fun c : Fin m => S.orderEmbOfFin hScard c ∈ q.1
        (f, A)
      else (⟨fun _ => ⟨0, by omega⟩, monotone_const⟩, ∅)
    have hsbEmb_sbInv : ∀ (S : Finset (Fin (n - 1 + m))) (hS : S.card = m),
        sbEmb hn (sbInv hn S hS).1 (sbInv hn S hS).2 = S.orderEmbOfFin hS := by
      intro S hS
      apply RelEmbedding.ext
      intro c
      apply Fin.ext
      have h0 : c.val ≤ (S.orderEmbOfFin hS c).val := by
        have hm : 0 < m := 𝓣                  (by have := c.2; omega)
        have hstart := strictMono_add_le (S.orderEmbOfFin hS)
          (a := ⟨0, hm⟩) (b := c) (by change 0 ≤ c.val; omega)
        change (S.orderEmbOfFin hS ⟨0, hm⟩).val + (c.val - 0) ≤ (S.orderEmbOfFin hS c).val at hstart
        omega
      change ((S.orderEmbOfFin hS c).val - c.val) + c.val = (S.orderEmbOfFin hS c).val
      omega
    have hsbInv_sbEmb : ∀ (f : { f : Fin m → Fin n // Monotone f }),
        have hS : (𝒜.image           (sbEmb hn f.1 f.2)).card = m := by
          rw [𝒥                              _ (sbEmb hn f.1 f.2).injective,
            𝒲               , 𝒳               ]
        sbInv hn (𝒜.image           (sbEmb hn f.1 f.2)) hS = f := by
      intro f hS
      apply Subtype.ext
      funext c
      apply Fin.ext
      have huniq := 𝒸                           hS
        (f := sbEmb hn f.1 f.2)
        (fun x => 𝒻                       _ (𝒢               _))
        (sbEmb hn f.1 f.2).strictMono
      have hv := congrArg Fin.val (congrFun huniq c)
      change (𝔤                    _ hS c).val - c.val = (f.1 c).val
      rw [← hv]
      change (f.1 c).val + c.val - c.val = (f.1 c).val
      omega
    refine 𝓀                fwd bwd ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [𝒵                 , 𝒩                      , 𝒢              , true_and, and_true] at hp ⊢
      refine ⟨𝒰                  _, ?_⟩
      rw [𝒥                              _ (sbEmb hn p.1.1 p.1.2).injective, hp.2]
    · intro q hq
      simp only [𝒵                 , 𝒩                      , 𝒢              , true_and, and_true] at hq ⊢
      obtain ⟨_, hU⟩ := hq
      dsimp only [bwd]
      rw [dif_pos hU]
      refine ⟨𝒰                  _, ?_⟩
      have hcomp : (𝒜           \ q.1).card = n - 1 + (m - j) := by
        rw [𝒷                           (𝒰                  q.1), 𝒲               , 𝒳               , hU]
        omega
      let ψ := (𝒜           \ q.1).orderEmbOfFin hcomp
      let V := (𝒜.image           (sbEmb hn q.2.1 q.2.2)).image ψ
      have hdisj : Disjoint q.1 V := by
        rw [𝒹                   ]
        intro y hyU hyV
        rcases 𝒦.mp                hyV with ⟨x, _, rfl⟩
        exact (𝒱.mp                (𝒬                        _ hcomp x)).2 hyU
      have hVcard : V.card = m - j := by
        rw [𝒥                              _ ψ.injective,
          𝒥                              _ (sbEmb hn q.2.1 q.2.2).injective,
          𝒲               , 𝒳               ]
      have hScard : (q.1 ∪ V).card = m := by
        rw [𝒶                             hdisj, hU, hVcard]
        omega
      have himg :
          (𝒜.filter           fun c : Fin m => (q.1 ∪ V).orderEmbOfFin hScard c ∈ q.1).image
            ((q.1 ∪ V).orderEmbOfFin hScard) = q.1 := by
        ext y
        simp only [𝒦               , 𝒞                , 𝒢              , true_and]
        constructor
        · rintro ⟨c, hc, rfl⟩; exact hc
        · intro hy
          have hmem : y ∈ 𝒜.image           ((q.1 ∪ V).orderEmbOfFin hScard) := by
            rw [𝒪                              ]
            exact 𝓙                     V hy
          rcases 𝒦.mp                hmem with ⟨c, _, rfl⟩
          exact ⟨c, hy, rfl⟩
      rw [← 𝒥                              _ ((q.1 ∪ V).orderEmbOfFin hScard).injective, himg, hU]
    · intro p hp
      simp only [𝒵                 , 𝒩                      , 𝒢              , true_and] at hp
      obtain ⟨_, hA⟩ := hp
      set σ := sbEmb hn p.1.1 p.1.2
      set U := p.2.image σ
      have hU : U.card = j := by rw [𝒥                              _ σ.injective, hA]
      have hAc : (𝒜           \ p.2).card = m - j := by
        rw [𝒷                           (𝒰                  p.2), 𝒲               , 𝒳               , hA]
      let ι := (𝒜           \ p.2).orderEmbOfFin hAc
      let g : { g : Fin (m - j) → Fin n // Monotone g } :=
        ⟨fun t => p.1.1 (ι t), fun t1 t2 hle => p.1.2 (ι.monotone hle)⟩
      have hcomp : (𝒜           \ U).card = n - 1 + (m - j) := by
        rw [𝒷                           (𝒰                  U), 𝒲               , 𝒳               , hU]
        omega
      let ψ := (𝒜           \ U).orderEmbOfFin hcomp
      have hψ_eq : ∀ t : Fin (m - j), ψ (sbEmb hn g.1 g.2 t) = σ (ι t) := by
        intro t
        have hmem_comp : σ (ι t) ∈ 𝒜           \ U := by
          rw [𝒱               ]
          refine ⟨𝒢               _, ?_⟩
          intro hmemU
          rcases 𝒦.mp                hmemU with ⟨a, ha, heq⟩
          have haeq := σ.injective heq
          exact (𝒱.mp                (𝒬                        _ hAc t)).2 (haeq ▸ ha)
        have hmem_img : σ (ι t) ∈ 𝒜.image           ψ := by
          rwa [𝒪                              ]
        rcases 𝒦.mp                hmem_img with ⟨x, _, hx⟩
        have hrank_ψ : (ψ x).val = x.val + (U.filter fun u => u < ψ x).card :=
          orderEmb_compl_rank U hcomp x
        have hrank_ι : (ι t).val = t.val + (p.2.filter fun a => a < ι t).card :=
          orderEmb_compl_rank p.2 hAc t
        have hfilt_eq : (U.filter fun u => u < σ (ι t)).card =
            (p.2.filter fun a => a < ι t).card := by
          have himg : U.filter (fun u => u < σ (ι t)) = (p.2.filter fun a => a < ι t).image σ := by
            ext u
            simp only [U, 𝒞                , 𝒦               ]
            constructor
            · rintro ⟨⟨a, ha, rfl⟩, hlt⟩
              exact ⟨a, ⟨ha, σ.lt_iff_lt.mp hlt⟩, rfl⟩
            · rintro ⟨a, ⟨ha, hlt⟩, rfl⟩
              exact ⟨⟨a, ha, rfl⟩, σ.strictMono hlt⟩
          rw [himg, 𝒥                              _ σ.injective]
        have hx_eq : x = sbEmb hn g.1 g.2 t := by
          apply Fin.ext
          rw [hx] at hrank_ψ
          have hσval : (σ (ι t)).val = (g.1 t).val + (ι t).val := rfl
          have hsbval : (sbEmb hn g.1 g.2 t).val = (g.1 t).val + t.val := rfl
          omega
        rw [← hx_eq, hx]
      have hV_eq : (𝒜.image           (sbEmb hn g.1 g.2)).image ψ = (𝒜           \ p.2).image σ := by
        ext y
        simp only [𝒦               , 𝒢              , true_and]
        constructor
        · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
          rw [hψ_eq t]
          exact ⟨ι t, 𝒬                        _ hAc t, rfl⟩
        · rintro ⟨c, hc, rfl⟩
          have hmem : c ∈ 𝒜.image           ι := by rwa [𝒪                              ]
          rcases 𝒦.mp                hmem with ⟨t, _, rfl⟩
          exact ⟨sbEmb hn g.1 g.2 t, ⟨t, rfl⟩, hψ_eq t⟩
      have hS_eq : U ∪ (𝒜.image           (sbEmb hn g.1 g.2)).image ψ = 𝒜.image           σ := by
        rw [hV_eq]
        ext y
        simp only [U, 𝒴               , 𝒦               , 𝒱               , 𝒢              , true_and]
        constructor
        · rintro (⟨c, _, rfl⟩ | ⟨c, _, rfl⟩) <;> exact ⟨c, rfl⟩
        · rintro ⟨c, rfl⟩
          by_cases hc : c ∈ p.2
          · left; exact ⟨c, hc, rfl⟩
          · right; exact ⟨c, hc, rfl⟩
      have hfwd_eq : fwd p = (U, g) := by simp [fwd, σ, U, g, hAc, ι]
      rw [hfwd_eq]
      dsimp only [bwd]
      simp only [hU, ↓reduceDIte]
      have hrec : ∀ (S : Finset (Fin (n - 1 + m))) (hSc : S.card = m)
          (hSeq : S = 𝒜.image           σ),
          (sbInv hn S hSc, 𝒜.filter           fun c : Fin m => S.orderEmbOfFin hSc c ∈ U) = p := by
        intro S hSc hSeq
        subst hSeq
        apply Prod.ext
        · exact hsbInv_sbEmb p.1
        · have huniq := 𝒸                           hSc
            (f := σ) (fun c => 𝒻                       _ (𝒢               _)) σ.strictMono
          ext c
          simp only [𝒞                , 𝒢              , true_and, ← congrFun huniq c,
            U, 𝒦               ]
          constructor
          · rintro ⟨a, ha, heq⟩
            exact σ.injective heq ▸ ha
          · intro hc; exact ⟨c, hc, rfl⟩
      exact hrec _ _ hS_eq
    · intro q hq
      simp only [𝒵                 , 𝒩                      , 𝒢              , and_true] at hq
      obtain ⟨_, hU⟩ := hq
      have hcomp : (𝒜           \ q.1).card = n - 1 + (m - j) := by
        rw [𝒷                           (𝒰                  q.1), 𝒲               , 𝒳               , hU]
        omega
      let ψ := (𝒜           \ q.1).orderEmbOfFin hcomp
      let V := (𝒜.image           (sbEmb hn q.2.1 q.2.2)).image ψ
      have hdisj : Disjoint q.1 V := by
        rw [𝒹                   ]
        intro y hyU hyV
        rcases 𝒦.mp                hyV with ⟨x, _, rfl⟩
        exact (𝒱.mp                (𝒬                        _ hcomp x)).2 hyU
      have hVcard : V.card = m - j := by
        rw [𝒥                              _ ψ.injective,
          𝒥                              _ (sbEmb hn q.2.1 q.2.2).injective,
          𝒲               , 𝒳               ]
      have hScard : (q.1 ∪ V).card = m := by
        rw [𝒶                             hdisj, hU, hVcard]
        omega
      set S := q.1 ∪ V
      set f := sbInv hn S hScard
      set A := 𝒜.filter           fun c : Fin m => S.orderEmbOfFin hScard c ∈ q.1
      have hσ : sbEmb hn f.1 f.2 = S.orderEmbOfFin hScard := hsbEmb_sbInv S hScard
      have hAimg : A.image (sbEmb hn f.1 f.2) = q.1 := by
        rw [hσ]
        ext y
        simp only [A, 𝒦               , 𝒞                , 𝒢              , true_and]
        constructor
        · rintro ⟨c, hc, rfl⟩; exact hc
        · intro hy
          have hmem : y ∈ 𝒜.image           (S.orderEmbOfFin hScard) := by
            rw [𝒪                              ]
            exact 𝓙                     V hy
          rcases 𝒦.mp                hmem with ⟨c, _, rfl⟩
          exact ⟨c, hy, rfl⟩
      have hAcard : A.card = j := by
        rw [← 𝒥                              _ (sbEmb hn f.1 f.2).injective, hAimg, hU]
      have hAc : (𝒜           \ A).card = m - j := by
        rw [𝒷                           (𝒰                  A), 𝒲               , 𝒳               , hAcard]
      let ι := (𝒜           \ A).orderEmbOfFin hAc
      have hcomp_img : (𝒜           \ A).image (S.orderEmbOfFin hScard) = V := by
        ext y
        simp only [A, 𝒦               , 𝒱               , 𝒢              , 𝒞                ,
          true_and]
        constructor
        · rintro ⟨c, hc, rfl⟩
          have hmemS : S.orderEmbOfFin hScard c ∈ q.1 ∪ V := 𝒬                        S hScard c
          rcases 𝒴.mp                hmemS with h1 | h2
          · exact (hc h1).elim
          · exact h2
        · intro hyV
          have hmem : y ∈ 𝒜.image           (S.orderEmbOfFin hScard) := by
            rw [𝒪                              ]
            exact 𝓘                      q.1 hyV
          rcases 𝒦.mp                hmem with ⟨c, _, rfl⟩
          exact ⟨c, fun h1 => 𝒹.mp                    hdisj h1 hyV, rfl⟩
      have hcomp_eq : ∀ t : Fin (m - j),
          S.orderEmbOfFin hScard (ι t) = ψ (sbEmb hn q.2.1 q.2.2 t) := by
        have h1 := 𝒸                           hVcard
          (f := fun t => S.orderEmbOfFin hScard (ι t))
          (fun t => by
            rw [← hcomp_img]
            exact 𝒻                       _ (𝒬                        _ hAc t))
          ((S.orderEmbOfFin hScard).strictMono.comp ι.strictMono)
        have h2 := 𝒸                           hVcard
          (f := fun t => ψ (sbEmb hn q.2.1 q.2.2 t))
          (fun t => 𝒻                       _ (𝒻                       _ (𝒢               _)))
          (ψ.strictMono.comp (sbEmb hn q.2.1 q.2.2).strictMono)
        intro t
        exact (congrFun h1 t).trans (congrFun h2 t).symm
      have hbwd_eq : bwd q = (f, A) := by simp [bwd, hU, ψ, V, S, f, A]
      rw [hbwd_eq]
      dsimp only [fwd]
      simp only [hAc, ↓reduceDIte]
      apply Prod.ext
      · exact hAimg
      · apply Subtype.ext
        funext t
        apply Fin.ext
        change (f.1 (ι t)).val = (q.2.1 t).val
        have hrank_ψ : (ψ (sbEmb hn q.2.1 q.2.2 t)).val =
            (sbEmb hn q.2.1 q.2.2 t).val +
              (q.1.filter fun u => u < ψ (sbEmb hn q.2.1 q.2.2 t)).card :=
          orderEmb_compl_rank q.1 hcomp (sbEmb hn q.2.1 q.2.2 t)
        have hrank_ι : (ι t).val = t.val + (A.filter fun a => a < ι t).card :=
          orderEmb_compl_rank A hAc t
        have hfilt_eq :
            (q.1.filter fun u => u < S.orderEmbOfFin hScard (ι t)).card =
              (A.filter fun a => a < ι t).card := by
          have himg : q.1.filter (fun u => u < S.orderEmbOfFin hScard (ι t)) =
              (A.filter fun a => a < ι t).image (S.orderEmbOfFin hScard) := by
            ext u
            rw [← hAimg, hσ]
            simp only [𝒞                , 𝒦               ]
            constructor
            · rintro ⟨⟨a, ha, rfl⟩, hlt⟩
              exact ⟨a, ⟨ha, (S.orderEmbOfFin hScard).lt_iff_lt.mp hlt⟩, rfl⟩
            · rintro ⟨a, ⟨ha, hlt⟩, rfl⟩
              exact ⟨⟨a, ha, rfl⟩, (S.orderEmbOfFin hScard).strictMono hlt⟩
          rw [himg, 𝒥                              _ (S.orderEmbOfFin hScard).injective]
        have hceq := hcomp_eq t
        have hfval : (f.1 (ι t)).val = (S.orderEmbOfFin hScard (ι t)).val - (ι t).val := rfl
        have hsbval : (sbEmb hn q.2.1 q.2.2 t).val = (q.2.1 t).val + t.val := rfl
        rw [hceq] at hfval hfilt_eq
        rw [hfval]
        omega
    · intro p hp
      simp only [𝒵                 , 𝒩                      , 𝒢              , true_and] at hp
      have hAc : (𝒜           \ p.2).card = m - j := by
        rw [𝒷                           (𝒰                  p.2), 𝒲               , 𝒳               , hp.2]
      dsimp only [fwd]
      simp only [hAc, ↓reduceDIte]
      rw [← 𝓊                 (f := fun x => 𝒯              (p.1.1 x))
        (fun a _ b _ heq => ((𝒜           \ p.2).orderEmbOfFin hAc).injective heq),
        𝒪                              ]
  rw [h2, 𝓻                 ]
  dsimp only
  rw [𝔀               , 𝓩                       ,
    𝒲               , 𝒳               , nsmul_eq_mul, map_natCast]

lemma derivedSchur_rowShape_zero {n m : ℕ} (hn : 1 ≤ n) :
    derivedSchur n (rowShape m) 0 = homogSymm n m := by
  rw [derivedSchur_rowShape_eq hn (𝓌           m)]
  simp

lemma derivedSchur_twoRowShape_zero {n a b : ℕ} (hn : 1 ≤ n) (h : b ≤ a) :
    derivedSchur n (twoRowShape a b h) 0 =
      ∑ p : { u : Fin a → Fin n // Monotone u } × { v : Fin b → Fin n // Monotone v },
        if (∀ k : Fin b, p.1.1 ⟨k.val, lt_of_lt_of_le k.2 h⟩ < p.2.1 k) then
          (∏ i : Fin a, 𝒯              (p.1.1 i)) * (∏ j : Fin b, 𝒯              (p.2.1 j))
        else 0 := by
  classical
  unfold derivedSchur
  simp only [𝓨                       , 𝓲                   , 𝓽                 ]
  rw [← 𝓈                , ← 𝓈                ]
  refine 𝓀               
    (fun T => if hT : IsTableauFilling T then
      (⟨fun c => T (twoRowCellEquiv a b h (Sum.inl c)), by
          intro c1 c2 hle
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact le_rfl
          · exact ((isTableauFilling_iff T).mp hT).1 0 c1.val c2.val
              (mem_twoRowShape.mpr (Or.inl ⟨rfl, c1.2⟩))
              (mem_twoRowShape.mpr (Or.inl ⟨rfl, c2.2⟩)) hlt⟩,
       ⟨fun c => T (twoRowCellEquiv a b h (Sum.inr c)), by
          intro c1 c2 hle
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact le_rfl
          · exact ((isTableauFilling_iff T).mp hT).1 1 c1.val c2.val
              (mem_twoRowShape.mpr (Or.inr ⟨rfl, c1.2⟩))
              (mem_twoRowShape.mpr (Or.inr ⟨rfl, c2.2⟩)) hlt⟩)
      else (⟨fun _ => ⟨0, by omega⟩, monotone_const⟩,
        ⟨fun _ => ⟨0, by omega⟩, monotone_const⟩))
    (fun p => fun x =>
      match (twoRowCellEquiv a b h).symm x with
      | Sum.inl c => p.1.1 c
      | Sum.inr c => p.2.1 c)
    ?_ ?_ ?_ ?_ ?_
  · intro T hT
    rw [𝒞                ] at hT ⊢
    simp only [hT.2, ↓reduceDIte, 𝒢              , true_and]
    intro k
    exact ((isTableauFilling_iff T).mp hT.2).2 0 1 k.val
      (mem_twoRowShape.mpr (Or.inl ⟨rfl, lt_of_lt_of_le k.2 h⟩))
      (mem_twoRowShape.mpr (Or.inr ⟨rfl, k.2⟩)) (by omega)
  · intro p hp
    rw [𝒞                ] at hp ⊢
    refine ⟨𝒢               _, ?_⟩
    rw [isTableauFilling_iff]
    refine ⟨?_, ?_⟩
    · intro r j1 j2 hc1 hc2 hj
      rcases mem_twoRowShape.mp hc1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
        rcases mem_twoRowShape.mp hc2 with ⟨hreq, h2⟩ | ⟨hreq, h2⟩
      · have hs1 : (twoRowCellEquiv a b h).symm ⟨(0, j1), hc1⟩ = Sum.inl ⟨j1, h1⟩ := by
          simp [twoRowCellEquiv]
        have hs2 : (twoRowCellEquiv a b h).symm ⟨(0, j2), hc2⟩ = Sum.inl ⟨j2, h2⟩ := by
          simp [twoRowCellEquiv]
        simp only [hs1, hs2]
        exact p.1.2 (by exact hj.le : (⟨j1, h1⟩ : Fin a) ≤ ⟨j2, h2⟩)
      · omega
      · omega
      · have hs1 : (twoRowCellEquiv a b h).symm ⟨(1, j1), hc1⟩ = Sum.inr ⟨j1, h1⟩ := by
          simp [twoRowCellEquiv]
        have hs2 : (twoRowCellEquiv a b h).symm ⟨(1, j2), hc2⟩ = Sum.inr ⟨j2, h2⟩ := by
          simp [twoRowCellEquiv]
        simp only [hs1, hs2]
        exact p.2.2 (by exact hj.le : (⟨j1, h1⟩ : Fin b) ≤ ⟨j2, h2⟩)
    · intro i1 i2 c hc1 hc2 hi
      rcases mem_twoRowShape.mp hc1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
        rcases mem_twoRowShape.mp hc2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
      · omega
      · have hs1 : (twoRowCellEquiv a b h).symm ⟨(0, c), hc1⟩ = Sum.inl ⟨c, h1⟩ := by
          simp [twoRowCellEquiv]
        have hs2 : (twoRowCellEquiv a b h).symm ⟨(1, c), hc2⟩ = Sum.inr ⟨c, h2⟩ := by
          simp [twoRowCellEquiv]
        simp only [hs1, hs2]
        exact hp.2 ⟨c, h2⟩
      · omega
      · omega
  · intro T hT
    rw [𝒞                ] at hT
    simp only [hT.2, ↓reduceDIte]
    funext x
    cases hs : (twoRowCellEquiv a b h).symm x with
    | inl c =>
        have hx : x = twoRowCellEquiv a b h (Sum.inl c) := (Equiv.symm_apply_eq _).mp hs
        rw [hx]
    | inr c =>
        have hx : x = twoRowCellEquiv a b h (Sum.inr c) := (Equiv.symm_apply_eq _).mp hs
        rw [hx]
  · intro p hp
    rw [𝒞                ] at hp
    have hT : IsTableauFilling (fun x =>
        match (twoRowCellEquiv a b h).symm x with
        | Sum.inl c => p.1.1 c
        | Sum.inr c => p.2.1 c) := by
      rw [isTableauFilling_iff]
      refine ⟨?_, ?_⟩
      · intro r j1 j2 hc1 hc2 hj
        rcases mem_twoRowShape.mp hc1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
          rcases mem_twoRowShape.mp hc2 with ⟨hreq, h2⟩ | ⟨hreq, h2⟩
        · have hs1 : (twoRowCellEquiv a b h).symm ⟨(0, j1), hc1⟩ = Sum.inl ⟨j1, h1⟩ := by
            simp [twoRowCellEquiv]
          have hs2 : (twoRowCellEquiv a b h).symm ⟨(0, j2), hc2⟩ = Sum.inl ⟨j2, h2⟩ := by
            simp [twoRowCellEquiv]
          simp only [hs1, hs2]
          exact p.1.2 (by exact hj.le : (⟨j1, h1⟩ : Fin a) ≤ ⟨j2, h2⟩)
        · omega
        · omega
        · have hs1 : (twoRowCellEquiv a b h).symm ⟨(1, j1), hc1⟩ = Sum.inr ⟨j1, h1⟩ := by
            simp [twoRowCellEquiv]
          have hs2 : (twoRowCellEquiv a b h).symm ⟨(1, j2), hc2⟩ = Sum.inr ⟨j2, h2⟩ := by
            simp [twoRowCellEquiv]
          simp only [hs1, hs2]
          exact p.2.2 (by exact hj.le : (⟨j1, h1⟩ : Fin b) ≤ ⟨j2, h2⟩)
      · intro i1 i2 c hc1 hc2 hi
        rcases mem_twoRowShape.mp hc1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
          rcases mem_twoRowShape.mp hc2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
        · omega
        · have hs1 : (twoRowCellEquiv a b h).symm ⟨(0, c), hc1⟩ = Sum.inl ⟨c, h1⟩ := by
            simp [twoRowCellEquiv]
          have hs2 : (twoRowCellEquiv a b h).symm ⟨(1, c), hc2⟩ = Sum.inr ⟨c, h2⟩ := by
            simp [twoRowCellEquiv]
          simp only [hs1, hs2]
          exact hp.2 ⟨c, h2⟩
        · omega
        · omega
    simp only [hT, ↓reduceDIte]
    apply Prod.ext <;> (apply Subtype.ext; funext c; simp)
  · intro T hT
    rw [𝒞                ] at hT
    simp only [hT.2, ↓reduceDIte]
    rw [← Equiv.prod_comp (twoRowCellEquiv a b h), 𝓯                    ]

def monToMultiset {α : Type*} [LinearOrder α] {k : ℕ}
    (f : { f : Fin k → α // Monotone f }) : { m : Multiset α // 𝓚             m = k } :=
  ⟨𝓆               (𝒽         f.1), by simp⟩

def multisetToMon {α : Type*} [LinearOrder α] {k : ℕ}
    (m : { m : Multiset α // 𝓚             m = k }) : { f : Fin k → α // Monotone f } :=
  ⟨fun i => (m.1.sort (· ≤ ·))[i.val]'(by simp [m.2]), by
    intro i j hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact 𝓫.mp                         (𝔎                      m.1 (· ≤ ·))
        i.val j.val (by simp [m.2]) (by simp [m.2]) hlt⟩

def monEquivMultiset (α : Type*) [LinearOrder α] (k : ℕ) :
    { f : Fin k → α // Monotone f } ≃ { m : Multiset α // 𝓚             m = k } where
  toFun := monToMultiset
  invFun := multisetToMon
  left_inv f := by
    apply Subtype.ext
    funext i
    have hpw : (𝒽         f.1).Pairwise (· ≤ ·) := by
      rw [𝓫                        ]
      intro a b ha hb hlt
      simp only [𝔰               ] at ha hb
      simp only [𝔂                ]
      exact f.2 (by exact hlt.le : (⟨a, ha⟩ : Fin k) ≤ ⟨b, hb⟩)
    have hsort : (𝓆               (𝒽         f.1)).sort (· ≤ ·) = 𝒽         f.1 := by
      rw [𝔓                ]
      exact 𝔯                      _ hpw
    simp only [multisetToMon, monToMultiset, hsort, 𝔂                ]
  right_inv m := by
    apply Subtype.ext
    have hlist : 𝒽         (multisetToMon m).1 = m.1.sort (· ≤ ·) := by
      refine 𝔱                (by simp [m.2]) ?_
      intro i hi1 hi2
      simp [multisetToMon]
    simp only [monToMultiset, hlist, 𝔍               ]

lemma mon_count_lt_le_iff {n a b : ℕ} (h : b ≤ a)
    {u : Fin a → Fin n} (hu : Monotone u)
    {v : Fin b → Fin n} (hv : Monotone v) :
    (∀ k : Fin b, u ⟨k.val, lt_of_lt_of_le k.2 h⟩ < v k) ↔
      ∀ x : Fin n,
        (𝒜.filter           fun j : Fin b => v j ≤ x).card ≤
          (𝒜.filter           fun i : Fin a => u i < x).card := by
  constructor
  · intro hlt x
    set m := (𝒜.filter           fun j : Fin b => v j ≤ x).card
    by_cases hm : m = 0
    · omega
    · have hmb : m ≤ b := by
        simpa using 𝓂                     (𝒜           : Finset (Fin b)) (fun j => v j ≤ x)
      have hvm : v ⟨m - 1, by omega⟩ ≤ x := by
        by_contra hgt
        push Not at hgt
        have hsub : (𝒜.filter           fun j : Fin b => v j ≤ x) ⊆
            𝒜.filter           fun j : Fin b => j.val < m - 1 := by
          intro j hj
          rw [𝒞                ] at hj ⊢
          refine ⟨𝒢               _, ?_⟩
          by_contra hge
          push Not at hge
          have hle : v ⟨m - 1, by omega⟩ ≤ v j := hv (by change m - 1 ≤ j.val; omega)
          exact not_lt_of_ge (hle.trans hj.2) hgt
        have hle1 := 𝓇                   hsub
        have hcard : (𝒜.filter           fun j : Fin b => j.val < m - 1).card = m - 1 := by
          have hbij : (𝒜.filter           fun j : Fin b => j.val < m - 1).card =
              (𝒜           : Finset (Fin (m - 1))).card := by
            refine 𝒿               (fun j hj => ⟨j.val, (𝒞.mp                 hj).2⟩)
              (fun _ _ => 𝒢               _)
              (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun c _ => ⟨⟨c.val, by omega⟩,
                𝒞.mpr                 ⟨𝒢               _, c.2⟩, Fin.ext rfl⟩)
          simpa using hbij
        omega
      have hum : u ⟨m - 1, by omega⟩ < x :=
        lt_of_lt_of_le (hlt ⟨m - 1, by omega⟩) hvm
      have hsub : (𝒜.filter           fun i : Fin a => i.val < m) ⊆
          𝒜.filter           fun i : Fin a => u i < x := by
        intro i hi
        rw [𝒞                ] at hi ⊢
        refine ⟨𝒢               _, lt_of_le_of_lt (hu (by change i.val ≤ m - 1; omega)) hum⟩
      have hle1 := 𝓇                   hsub
      have hcard : (𝒜.filter           fun i : Fin a => i.val < m).card = m := by
        have hbij : (𝒜.filter           fun i : Fin a => i.val < m).card =
            (𝒜           : Finset (Fin m)).card := by
          refine 𝒿               (fun i hi => ⟨i.val, (𝒞.mp                 hi).2⟩)
            (fun _ _ => 𝒢               _)
            (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun c _ => ⟨⟨c.val, by omega⟩,
              𝒞.mpr                 ⟨𝒢               _, c.2⟩, Fin.ext rfl⟩)
        simpa using hbij
      omega
  · intro hcard k
    set x := v k
    have hsub : (𝒜.filter           fun j : Fin b => j.val < k.val + 1) ⊆
        𝒜.filter           fun j : Fin b => v j ≤ x := by
      intro j hj
      rw [𝒞                ] at hj ⊢
      exact ⟨𝒢               _, hv (by change j.val ≤ k.val; omega)⟩
    have hle1 := 𝓇                   hsub
    have hcardk : (𝒜.filter           fun j : Fin b => j.val < k.val + 1).card = k.val + 1 := by
      have hbij : (𝒜.filter           fun j : Fin b => j.val < k.val + 1).card =
          (𝒜           : Finset (Fin (k.val + 1))).card := by
        refine 𝒿               (fun j hj => ⟨j.val, (𝒞.mp                 hj).2⟩)
          (fun _ _ => 𝒢               _)
          (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun c _ => ⟨⟨c.val, by omega⟩,
            𝒞.mpr                 ⟨𝒢               _, c.2⟩, Fin.ext rfl⟩)
      simpa using hbij
    have hu_card : k.val + 1 ≤ (𝒜.filter           fun i : Fin a => u i < x).card := by
      have := hcard x
      omega
    by_contra hge
    push Not at hge
    have hsubu : (𝒜.filter           fun i : Fin a => u i < x) ⊆
        𝒜.filter           fun i : Fin a => i.val < k.val := by
      intro i hi
      rw [𝒞                ] at hi ⊢
      refine ⟨𝒢               _, ?_⟩
      by_contra hgei
      push Not at hgei
      have := hge.trans (hu (by change k.val ≤ i.val; omega))
      exact not_lt_of_ge this hi.2
    have hle2 := 𝓇                   hsubu
    have hcardu : (𝒜.filter           fun i : Fin a => i.val < k.val).card = k.val := by
      have hbij : (𝒜.filter           fun i : Fin a => i.val < k.val).card =
          (𝒜           : Finset (Fin k.val)).card := by
        refine 𝒿               (fun i hi => ⟨i.val, (𝒞.mp                 hi).2⟩)
          (fun _ _ => 𝒢               _)
          (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun c _ => ⟨⟨c.val, by omega⟩,
            𝒞.mpr                 ⟨𝒢               _, c.2⟩, Fin.ext rfl⟩)
      simpa using hbij
    omega

lemma monotone_lex_iff {d n : ℕ} (z : Fin d → Fin n) (w : Fin d → Bool) :
    Monotone (fun j : Fin d => toLex (z j, w j)) ↔ Monotone z ∧ BlockOrdered z w := by
  constructor
  · intro hm
    refine ⟨fun j1 j2 hle => ?_, fun j1 j2 hlt hzeq hw1 => ?_⟩
    · have h := hm hle
      rw [Prod.Lex.toLex_le_toLex] at h
      rcases h with hlt | ⟨heq, _⟩
      · exact hlt.le
      · exact heq.le
    · have h := hm hlt.le
      rw [Prod.Lex.toLex_le_toLex] at h
      rcases h with hlt' | ⟨_, hble⟩
      · exact (ne_of_lt hlt' hzeq).elim
      · rw [hw1] at hble
        cases hw2 : w j2
        · rw [hw2] at hble
          dsimp only at hble
          exact absurd hble (by decide)
        · rfl
  · rintro ⟨hz, hbo⟩ j1 j2 hle
    rw [Prod.Lex.toLex_le_toLex]
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact Or.inr ⟨rfl, le_rfl⟩
    · rcases eq_or_lt_of_le (hz hle) with hzeq | hzlt
      · right
        refine ⟨hzeq, ?_⟩
        cases hw1 : w j1
        · exact 𝔴             _
        · rw [hbo j1 j2 hlt hzeq hw1]
      · exact Or.inl hzlt

def pairToBlockWord {n a b : ℕ}
    (p : { u : Fin a → Fin n // Monotone u } × { v : Fin b → Fin n // Monotone v }) :
    { zw : (Fin (a + b) → Fin n) × (Fin (a + b) → Bool) //
      Monotone zw.1 ∧ BlockOrdered zw.1 zw.2 ∧ falseCount zw.2 = b } :=
  let mu := (monEquivMultiset (Fin n) a p.1).1
  let mv := (monEquivMultiset (Fin n) b p.2).1
  let M : Multiset (Fin n ×ₗ Bool) :=
    mu.map (fun x => toLex (x, true)) + mv.map (fun x => toLex (x, false))
  have hM : 𝓚             M = a + b := by
    simp [M, mu, mv, monEquivMultiset, monToMultiset]
  let f := (monEquivMultiset (Fin n ×ₗ Bool) (a + b)).symm ⟨M, hM⟩
  let z : Fin (a + b) → Fin n := fun j => (ofLex (f.1 j)).1
  let w : Fin (a + b) → Bool := fun j => (ofLex (f.1 j)).2
  have hm : Monotone z ∧ BlockOrdered z w := (monotone_lex_iff z w).mp f.2
  have hfc : falseCount w = b := by
    have hmul : 𝓆               (𝒽         f.1) = M := by
      have := (monEquivMultiset (Fin n ×ₗ Bool) (a + b)).apply_symm_apply ⟨M, hM⟩
      exact congrArg Subtype.val this
    have hcnt :
        (𝓆               (𝒽         f.1)).countP (fun x => (ofLex x).2 = false) =
          M.countP (fun x => (ofLex x).2 = false) := by rw [hmul]
    have hMcnt : M.countP (fun x => (ofLex x).2 = false) = b := by
      have h1 : (mu.map (fun x => toLex (x, true))).countP (fun x => (ofLex x).2 = false) = 0 :=
        𝔐.mpr                       (by simp)
      have h2 : (mv.map (fun x => toLex (x, false))).countP (fun x => (ofLex x).2 = false) = b := by
        rw [𝔑.mpr                       (by simp), 𝔖                ]
        simp [mv, monEquivMultiset, monToMultiset]
      rw [𝔒                  , h1, h2, zero_add]
    have hlhs :
        (𝓆               (𝒽         f.1)).countP (fun x => (ofLex x).2 = false) =
          falseCount w := by
      rw [𝔔                  , 𝔭               , 𝔲              ]
      unfold falseCount
      have hcard :
          (𝔇             (a + b)).countP (fun j => decide (w j = false)) =
            (𝒜.filter           fun j : Fin (a + b) => w j = false).card := by
        rw [𝔳                           ]
        have hnodup : ((𝔇             (a + b)).filter fun j => decide (w j = false)).Nodup :=
          (𝔮                   (a + b)).filter _
        rw [← 𝔬                           hnodup]
        congr 1
        ext j
        simp
      exact hcard
    omega
  ⟨(z, w), hm.1, hm.2, hfc⟩

def blockWordToPair {n a b : ℕ}
    (zw : { zw : (Fin (a + b) → Fin n) × (Fin (a + b) → Bool) //
      Monotone zw.1 ∧ BlockOrdered zw.1 zw.2 ∧ falseCount zw.2 = b }) :
    { u : Fin a → Fin n // Monotone u } × { v : Fin b → Fin n // Monotone v } :=
  have hfc : (𝒜.filter           fun j : Fin (a + b) => zw.1.2 j = false).card = b := zw.2.2.2
  have htc : (𝒜.filter           fun j : Fin (a + b) => zw.1.2 j = true).card = a := by
    have hsplit := 𝒾                                     
      (s := (𝒜           : Finset (Fin (a + b)))) (p := fun j => zw.1.2 j = true)
    have hneg : (𝒜.filter           fun j : Fin (a + b) => ¬ zw.1.2 j = true) =
        𝒜.filter           fun j : Fin (a + b) => zw.1.2 j = false := by
      ext j; cases zw.1.2 j <;> simp
    rw [hneg, hfc, 𝒲               , 𝒳               ] at hsplit
    omega
  let eu := (𝒜.filter           fun j : Fin (a + b) => zw.1.2 j = true).orderEmbOfFin htc
  let ev := (𝒜.filter           fun j : Fin (a + b) => zw.1.2 j = false).orderEmbOfFin hfc
  (⟨fun i => zw.1.1 (eu i), fun i1 i2 hle => zw.2.1 (eu.monotone hle)⟩,
   ⟨fun j => zw.1.1 (ev j), fun j1 j2 hle => zw.2.1 (ev.monotone hle)⟩)

lemma blockWord_multiset_eq {n a b : ℕ}
    (zw : { zw : (Fin (a + b) → Fin n) × (Fin (a + b) → Bool) //
      Monotone zw.1 ∧ BlockOrdered zw.1 zw.2 ∧ falseCount zw.2 = b }) :
    let p := blockWordToPair zw
    (monEquivMultiset (Fin n) a p.1).1.map (fun x => toLex (x, true)) +
      (monEquivMultiset (Fin n) b p.2).1.map (fun x => toLex (x, false)) =
      𝓆               (𝒽         fun j : Fin (a + b) => toLex (zw.1.1 j, zw.1.2 j)) := by
  intro p
  have hfc : (𝒜.filter           fun j : Fin (a + b) => zw.1.2 j = false).card = b := zw.2.2.2
  have htc : (𝒜.filter           fun j : Fin (a + b) => zw.1.2 j = true).card = a := by
    have hsplit := 𝒾                                     
      (s := (𝒜           : Finset (Fin (a + b)))) (p := fun j => zw.1.2 j = true)
    have hneg : (𝒜.filter           fun j : Fin (a + b) => ¬ zw.1.2 j = true) =
        𝒜.filter           fun j : Fin (a + b) => zw.1.2 j = false := by
      ext j; cases zw.1.2 j <;> simp
    rw [hneg, hfc, 𝒲               , 𝒳               ] at hsplit
    omega
  let S_t := 𝒜.filter           fun j : Fin (a + b) => zw.1.2 j = true
  let S_f := 𝒜.filter           fun j : Fin (a + b) => zw.1.2 j = false
  have ht_val :
      (monEquivMultiset (Fin n) a p.1).1.map (fun x => toLex (x, true)) =
        S_t.val.map (fun j => toLex (zw.1.1 j, zw.1.2 j)) := by
    have h1 : 𝓆               (𝒽         (S_t.orderEmbOfFin htc)) = S_t.val := by
      have hnd : (𝒽         (S_t.orderEmbOfFin htc)).Nodup :=
        𝓦.mpr               (S_t.orderEmbOfFin htc).injective
      have hset : (𝒽         (S_t.orderEmbOfFin htc)).toFinset = S_t := by
        ext j
        simp only [𝔁                , 𝔅            ]
        constructor
        · rintro ⟨i, rfl⟩; exact 𝒬                        S_t htc i
        · intro hj
          have hmem : j ∈ 𝒜.image           (S_t.orderEmbOfFin htc) := by
            rwa [𝒪                              ]
          rcases 𝒦.mp                hmem with ⟨i, _, rfl⟩
          exact ⟨i, rfl⟩
      have hval := 𝓥                 (l := 𝒽         (S_t.orderEmbOfFin htc))
      rw [hset] at hval
      rw [hval, 𝓠.mpr                  hnd]
    rw [← h1]
    simp only [monEquivMultiset, monToMultiset, p, blockWordToPair, Equiv.coe_fn_mk]
    rw [𝓐               , 𝓐               , 𝓖            , 𝓖            ]
    congr 1
    apply congrArg 𝒽        
    funext i
    have hi : zw.1.2 (S_t.orderEmbOfFin htc i) = true :=
      (𝒞.mp                 (𝒬                        S_t htc i)).2
    simp [S_t, 𝔃            , hi]
  have hf_val :
      (monEquivMultiset (Fin n) b p.2).1.map (fun x => toLex (x, false)) =
        S_f.val.map (fun j => toLex (zw.1.1 j, zw.1.2 j)) := by
    have h1 : 𝓆               (𝒽         (S_f.orderEmbOfFin hfc)) = S_f.val := by
      have hnd : (𝒽         (S_f.orderEmbOfFin hfc)).Nodup :=
        𝓦.mpr               (S_f.orderEmbOfFin hfc).injective
      have hset : (𝒽         (S_f.orderEmbOfFin hfc)).toFinset = S_f := by
        ext j
        simp only [𝔁                , 𝔅            ]
        constructor
        · rintro ⟨i, rfl⟩; exact 𝒬                        S_f hfc i
        · intro hj
          have hmem : j ∈ 𝒜.image           (S_f.orderEmbOfFin hfc) := by
            rwa [𝒪                              ]
          rcases 𝒦.mp                hmem with ⟨i, _, rfl⟩
          exact ⟨i, rfl⟩
      have hval := 𝓥                 (l := 𝒽         (S_f.orderEmbOfFin hfc))
      rw [hset] at hval
      rw [hval, 𝓠.mpr                  hnd]
    rw [← h1]
    simp only [monEquivMultiset, monToMultiset, p, blockWordToPair, Equiv.coe_fn_mk]
    rw [𝓐               , 𝓐               , 𝓖            , 𝓖            ]
    congr 1
    apply congrArg 𝒽        
    funext i
    have hi : zw.1.2 (S_f.orderEmbOfFin hfc i) = false :=
      (𝒞.mp                 (𝒬                        S_f hfc i)).2
    simp [S_f, 𝔃            , hi]
  rw [ht_val, hf_val, ← 𝔏               ]
  have huniv : S_t.val + S_f.val = (𝒜           : Finset (Fin (a + b))).val := by
    have hdisj : Disjoint S_t S_f := by
      rw [𝓏                     ]
      intro j _ h1 h2
      rw [h1] at h2
      exact 𝓃                h2
    have hu : S_t ∪ S_f = 𝒜           := by
      ext j; simp only [S_t, S_f, 𝒴               , 𝒞                , 𝒢              , true_and]
      cases zw.1.2 j <;> simp
    rw [← hu, ← 𝔩                         S_t S_f hdisj, 𝔨                   ]
  have hofFn : (𝒜           : Finset (Fin (a + b))).val =
      𝓆               (𝒽         (id : Fin (a + b) → Fin (a + b))) := by
    have hnd : (𝒽         (id : Fin (a + b) → Fin (a + b))).Nodup :=
      𝓦.mpr               𝔗                    
    have hset : (𝒽         (id : Fin (a + b) → Fin (a + b))).toFinset = 𝒜           := by
      ext j; simp
    have hval := 𝓥                 (l := 𝒽         (id : Fin (a + b) → Fin (a + b)))
    rw [hset] at hval
    rw [hval, 𝓠.mpr                  hnd]
  rw [huniv, hofFn, 𝓐               , 𝓖            ]
  rfl

def pairEquivBlockWord (n a b : ℕ) :
    ({ u : Fin a → Fin n // Monotone u } × { v : Fin b → Fin n // Monotone v }) ≃
      { zw : (Fin (a + b) → Fin n) × (Fin (a + b) → Bool) //
        Monotone zw.1 ∧ BlockOrdered zw.1 zw.2 ∧ falseCount zw.2 = b } where
  toFun := pairToBlockWord
  invFun := blockWordToPair
  left_inv p := by
    have hM := blockWord_multiset_eq (pairToBlockWord p)
    have hM2 :
        𝓆               (𝒽         fun j : Fin (a + b) =>
          toLex ((pairToBlockWord p).1.1 j, (pairToBlockWord p).1.2 j)) =
        (monEquivMultiset (Fin n) a p.1).1.map (fun x => toLex (x, true)) +
          (monEquivMultiset (Fin n) b p.2).1.map (fun x => toLex (x, false)) := by
      have := (monEquivMultiset (Fin n ×ₗ Bool) (a + b)).apply_symm_apply
        ⟨(monEquivMultiset (Fin n) a p.1).1.map (fun x => toLex (x, true)) +
          (monEquivMultiset (Fin n) b p.2).1.map (fun x => toLex (x, false)),
          by simp [monEquivMultiset, monToMultiset]⟩
      exact congrArg Subtype.val this
    rw [hM2] at hM
    set q := blockWordToPair (pairToBlockWord p)
    have htrue : (monEquivMultiset (Fin n) a q.1).1 = (monEquivMultiset (Fin n) a p.1).1 := by
      have hf := congrArg (fun M : Multiset (Fin n ×ₗ Bool) =>
        (M.filter (fun x => (ofLex x).2 = true)).map (fun x => (ofLex x).1)) hM
      simp only [𝓱                  , 𝓰                  , 𝓸               ,
        𝓵                , ofLex_toLex, 𝓎                 , 𝓮                   ,
        𝓪                    , 𝓴                , add_zero, 𝓹               ] at hf
      exact hf
    have hfalse : (monEquivMultiset (Fin n) b q.2).1 = (monEquivMultiset (Fin n) b p.2).1 := by
      have hf := congrArg (fun M : Multiset (Fin n ×ₗ Bool) =>
        (M.filter (fun x => (ofLex x).2 = false)).map (fun x => (ofLex x).1)) hM
      simp only [𝓱                  , 𝓰                  , 𝓸               ,
        𝓵                , ofLex_toLex, 𝓢                 , 𝓮                   ,
        𝓪                    , 𝓴                , zero_add, 𝓹               ] at hf
      exact hf
    exact Prod.ext
      ((monEquivMultiset (Fin n) a).injective (Subtype.ext htrue))
      ((monEquivMultiset (Fin n) b).injective (Subtype.ext hfalse))
  right_inv zw := by
    have hM := blockWord_multiset_eq zw
    apply Subtype.ext
    have hlex_eq :
        (fun j : Fin (a + b) =>
          toLex ((pairToBlockWord (blockWordToPair zw)).1.1 j,
            (pairToBlockWord (blockWordToPair zw)).1.2 j)) =
        (fun j : Fin (a + b) => toLex (zw.1.1 j, zw.1.2 j)) := by
      have h1 :
          (⟨fun j => toLex ((pairToBlockWord (blockWordToPair zw)).1.1 j,
            (pairToBlockWord (blockWordToPair zw)).1.2 j),
            (monotone_lex_iff _ _).mpr ⟨(pairToBlockWord (blockWordToPair zw)).2.1,
              (pairToBlockWord (blockWordToPair zw)).2.2.1⟩⟩ :
            { f : Fin (a + b) → Fin n ×ₗ Bool // Monotone f }) =
          ⟨fun j => toLex (zw.1.1 j, zw.1.2 j),
            (monotone_lex_iff _ _).mpr ⟨zw.2.1, zw.2.2.1⟩⟩ := by
        apply (monEquivMultiset (Fin n ×ₗ Bool) (a + b)).injective
        apply Subtype.ext
        have hleft := (monEquivMultiset (Fin n ×ₗ Bool) (a + b)).apply_symm_apply
          ⟨(monEquivMultiset (Fin n) a (blockWordToPair zw).1).1.map (fun x => toLex (x, true)) +
            (monEquivMultiset (Fin n) b (blockWordToPair zw).2).1.map (fun x => toLex (x, false)),
            by simp [monEquivMultiset, monToMultiset]⟩
        exact (congrArg Subtype.val hleft).trans hM
      exact congrArg Subtype.val h1
    apply Prod.ext <;> funext j
    · exact congrArg (fun x => (ofLex x).1) (congrFun hlex_eq j)
    · exact congrArg (fun x => (ofLex x).2) (congrFun hlex_eq j)

lemma blockWordToPair_prod {n a b : ℕ}
    (zw : { zw : (Fin (a + b) → Fin n) × (Fin (a + b) → Bool) //
      Monotone zw.1 ∧ BlockOrdered zw.1 zw.2 ∧ falseCount zw.2 = b }) :
    let p := blockWordToPair zw
    (∏ i : Fin a, (𝒯              (p.1.1 i) : MvPolynomial (Fin n) ℤ)) *
        (∏ j : Fin b, (𝒯              (p.2.1 j) : MvPolynomial (Fin n) ℤ)) =
      ∏ j : Fin (a + b), (𝒯              (zw.1.1 j) : MvPolynomial (Fin n) ℤ) := by
  intro p
  have hfc : (𝒜.filter           fun j : Fin (a + b) => zw.1.2 j = false).card = b := zw.2.2.2
  have htc : (𝒜.filter           fun j : Fin (a + b) => zw.1.2 j = true).card = a := by
    have hsplit := 𝒾                                     
      (s := (𝒜           : Finset (Fin (a + b)))) (p := fun j => zw.1.2 j = true)
    have hneg : (𝒜.filter           fun j : Fin (a + b) => ¬ zw.1.2 j = true) =
        𝒜.filter           fun j : Fin (a + b) => zw.1.2 j = false := by
      ext j; cases zw.1.2 j <;> simp
    rw [hneg, hfc, 𝒲               , 𝒳               ] at hsplit
    omega
  let S_t := 𝒜.filter           fun j : Fin (a + b) => zw.1.2 j = true
  let S_f := 𝒜.filter           fun j : Fin (a + b) => zw.1.2 j = false
  have h1 : (∏ i : Fin a, (𝒯              (p.1.1 i) : MvPolynomial (Fin n) ℤ)) =
      ∏ j ∈ S_t, (𝒯              (zw.1.1 j) : MvPolynomial (Fin n) ℤ) := by
    dsimp only [p, blockWordToPair]
    rw [← 𝓊                 (f := fun j => (𝒯              (zw.1.1 j) : MvPolynomial (Fin n) ℤ))
      (fun x _ y _ heq => (S_t.orderEmbOfFin htc).injective heq),
      𝒪                              ]
  have h2 : (∏ j : Fin b, (𝒯              (p.2.1 j) : MvPolynomial (Fin n) ℤ)) =
      ∏ j ∈ S_f, (𝒯              (zw.1.1 j) : MvPolynomial (Fin n) ℤ) := by
    dsimp only [p, blockWordToPair]
    rw [← 𝓊                 (f := fun j => (𝒯              (zw.1.1 j) : MvPolynomial (Fin n) ℤ))
      (fun x _ y _ heq => (S_f.orderEmbOfFin hfc).injective heq),
      𝒪                              ]
  rw [h1, h2]
  have hdisj : Disjoint S_t S_f := by
    rw [𝓏                     ]
    intro j _ h1 h2
    rw [h1] at h2
    exact 𝓃                h2
  have hu : S_t ∪ S_f = 𝒜           := by
    ext j; simp only [S_t, S_f, 𝒴               , 𝒞                , 𝒢              , true_and]
    cases zw.1.2 j <;> simp
  rw [← 𝔡                 hdisj, hu]

lemma blockWord_ballot_iff_ssyt {n a b : ℕ} (h : b ≤ a)
    (zw : { zw : (Fin (a + b) → Fin n) × (Fin (a + b) → Bool) //
      Monotone zw.1 ∧ BlockOrdered zw.1 zw.2 ∧ falseCount zw.2 = b }) :
    let p := blockWordToPair zw
    (∀ k : Fin b, p.1.1 ⟨k.val, lt_of_lt_of_le k.2 h⟩ < p.2.1 k) ↔
      ∀ t ≤ a + b, 0 ≤ prefSum zw.1.2 t := by
  intro p
  rw [mon_count_lt_le_iff h p.1.2 p.2.2]
  have hfc : (𝒜.filter           fun j : Fin (a + b) => zw.1.2 j = false).card = b := zw.2.2.2
  have htc : (𝒜.filter           fun j : Fin (a + b) => zw.1.2 j = true).card = a := by
    have hsplit := 𝒾                                     
      (s := (𝒜           : Finset (Fin (a + b)))) (p := fun j => zw.1.2 j = true)
    have hneg : (𝒜.filter           fun j : Fin (a + b) => ¬ zw.1.2 j = true) =
        𝒜.filter           fun j : Fin (a + b) => zw.1.2 j = false := by
      ext j; cases zw.1.2 j <;> simp
    rw [hneg, hfc, 𝒲               , 𝒳               ] at hsplit
    omega
  let S_t := 𝒜.filter           fun j : Fin (a + b) => zw.1.2 j = true
  let S_f := 𝒜.filter           fun j : Fin (a + b) => zw.1.2 j = false
  have hlex : Monotone (fun j : Fin (a + b) => toLex (zw.1.1 j, zw.1.2 j)) :=
    (monotone_lex_iff zw.1.1 zw.1.2).mpr ⟨zw.2.1, zw.2.2.1⟩
  have hcount_u : ∀ x : Fin n,
      (𝒜.filter           fun i : Fin a => p.1.1 i < x).card =
        (𝒜.filter           fun j : Fin (a + b) => zw.1.2 j = true ∧ zw.1.1 j < x).card := by
    intro x
    have himg : (𝒜.filter           fun i : Fin a => p.1.1 i < x).image (S_t.orderEmbOfFin htc) =
        𝒜.filter           fun j : Fin (a + b) => zw.1.2 j = true ∧ zw.1.1 j < x := by
      ext j
      simp only [𝒦               , 𝒞                , 𝒢              , true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨(𝒞.mp                 (𝒬                        S_t htc i)).2, hi⟩
      · intro ⟨hj1, hj2⟩
        have hmem : j ∈ 𝒜.image           (S_t.orderEmbOfFin htc) := by
          rw [𝒪                              ]
          exact 𝒞.mpr                 ⟨𝒢               _, hj1⟩
        rcases 𝒦.mp                hmem with ⟨i, _, rfl⟩
        exact ⟨i, hj2, rfl⟩
    rw [← himg, 𝒥                              _ (S_t.orderEmbOfFin htc).injective]
  have hcount_v : ∀ x : Fin n,
      (𝒜.filter           fun i : Fin b => p.2.1 i ≤ x).card =
        (𝒜.filter           fun j : Fin (a + b) => zw.1.2 j = false ∧ zw.1.1 j ≤ x).card := by
    intro x
    have himg : (𝒜.filter           fun i : Fin b => p.2.1 i ≤ x).image (S_f.orderEmbOfFin hfc) =
        𝒜.filter           fun j : Fin (a + b) => zw.1.2 j = false ∧ zw.1.1 j ≤ x := by
      ext j
      simp only [𝒦               , 𝒞                , 𝒢              , true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨(𝒞.mp                 (𝒬                        S_f hfc i)).2, hi⟩
      · intro ⟨hj1, hj2⟩
        have hmem : j ∈ 𝒜.image           (S_f.orderEmbOfFin hfc) := by
          rw [𝒪                              ]
          exact 𝒞.mpr                 ⟨𝒢               _, hj1⟩
        rcases 𝒦.mp                hmem with ⟨i, _, rfl⟩
        exact ⟨i, hj2, rfl⟩
    rw [← himg, 𝒥                              _ (S_f.orderEmbOfFin hfc).injective]
  have hcut : ∀ x : Fin n,
      let cut := 𝒜.filter           fun j : Fin (a + b) =>
        toLex (zw.1.1 j, zw.1.2 j) ≤ toLex (x, false)
      (∀ j : Fin (a + b), j.val < cut.card ↔ j ∈ cut) ∧
        prefSum zw.1.2 cut.card =
          ((𝒜.filter           fun i : Fin a => p.1.1 i < x).card : ℤ) -
            ((𝒜.filter           fun i : Fin b => p.2.1 i ≤ x).card : ℤ) := by
    intro x cut
    have hdown : ∀ j1 j2 : Fin (a + b), j1 ≤ j2 → j2 ∈ cut → j1 ∈ cut := by
      intro j1 j2 hle hj2
      simp only [cut, 𝒞                , 𝒢              , true_and] at hj2 ⊢
      exact (hlex hle).trans hj2
    have hiff : ∀ j : Fin (a + b), j.val < cut.card ↔ j ∈ cut := by
      intro j
      constructor
      · intro hj
        by_contra hnot
        have hsub : cut ⊆ 𝒜.filter           fun u : Fin (a + b) => u.val < j.val := by
          intro u hu
          rw [𝒞                ]
          refine ⟨𝒢               _, ?_⟩
          by_contra hge
          push Not at hge
          exact hnot (hdown j u (by exact hge) hu)
        have hle1 := 𝓇                   hsub
        have hcardj : (𝒜.filter           fun u : Fin (a + b) => u.val < j.val).card = j.val := by
          have hbij : (𝒜.filter           fun u : Fin (a + b) => u.val < j.val).card =
              (𝒜           : Finset (Fin j.val)).card := by
            refine 𝒿               (fun u hu => ⟨u.val, (𝒞.mp                 hu).2⟩)
              (fun _ _ => 𝒢               _)
              (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun c _ => ⟨⟨c.val, lt_trans c.2 j.2⟩,
                𝒞.mpr                 ⟨𝒢               _, c.2⟩, Fin.ext rfl⟩)
          simpa using hbij
        omega
      · intro hj
        have hsub : (𝒜.filter           fun u : Fin (a + b) => u.val < j.val + 1) ⊆ cut := by
          intro u hu
          exact hdown u j (by have := (𝒞.mp                 hu).2; change u.val ≤ j.val; omega) hj
        have hle1 := 𝓇                   hsub
        have hcardj : (𝒜.filter           fun u : Fin (a + b) => u.val < j.val + 1).card = j.val + 1 := by
          have hbij : (𝒜.filter           fun u : Fin (a + b) => u.val < j.val + 1).card =
              (𝒜           : Finset (Fin (j.val + 1))).card := by
            refine 𝒿               (fun u hu => ⟨u.val, (𝒞.mp                 hu).2⟩)
              (fun _ _ => 𝒢               _)
              (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun c _ => ⟨⟨c.val, by omega⟩,
                𝒞.mpr                 ⟨𝒢               _, c.2⟩, Fin.ext rfl⟩)
          simpa using hbij
        omega
    refine ⟨hiff, ?_⟩
    have hcle : cut.card ≤ a + b := by
      simpa using 𝓂                     (𝒜           : Finset (Fin (a + b)))
        (fun j => toLex (zw.1.1 j, zw.1.2 j) ≤ toLex (x, false))
    rw [prefSum_eq_sub_two_falseCount zw.1.2 cut.card hcle, hcount_u x, hcount_v x]
    have hmem_true : ∀ j : Fin (a + b),
        (j ∈ cut ∧ zw.1.2 j = true) ↔ (zw.1.2 j = true ∧ zw.1.1 j < x) := by
      intro j
      simp only [cut, 𝒞                , 𝒢              , true_and, Prod.Lex.toLex_le_toLex]
      constructor
      · rintro ⟨hlt | ⟨_, hble⟩, hwt⟩
        · exact ⟨hwt, hlt⟩
        · rw [hwt] at hble
          exact absurd hble (by decide)
      · rintro ⟨hwt, hlt⟩
        exact ⟨Or.inl hlt, hwt⟩
    have hmem_false : ∀ j : Fin (a + b),
        (j ∈ cut ∧ zw.1.2 j = false) ↔ (zw.1.2 j = false ∧ zw.1.1 j ≤ x) := by
      intro j
      simp only [cut, 𝒞                , 𝒢              , true_and, Prod.Lex.toLex_le_toLex]
      constructor
      · rintro ⟨hlt | ⟨heq, _⟩, hwf⟩
        · exact ⟨hwf, hlt.le⟩
        · exact ⟨hwf, heq.le⟩
      · rintro ⟨hwf, hle⟩
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact ⟨Or.inr ⟨heq, by rw [hwf]⟩, hwf⟩
        · exact ⟨Or.inl hlt, hwf⟩
    have hcf :
        (𝒜.filter           fun j : Fin (a + b) => j.val < cut.card ∧ zw.1.2 j = false) =
          𝒜.filter           fun j : Fin (a + b) => zw.1.2 j = false ∧ zw.1.1 j ≤ x := by
      ext j
      simp only [𝒞                , 𝒢              , true_and, hiff j, hmem_false j]
    have hct :
        (𝒜.filter           fun j : Fin (a + b) => j ∈ cut ∧ zw.1.2 j = true) =
          𝒜.filter           fun j : Fin (a + b) => zw.1.2 j = true ∧ zw.1.1 j < x := by
      ext j
      simp only [𝒞                , 𝒢              , true_and, hmem_true j]
    have hsplit_cut :
        (𝒜.filter           fun j : Fin (a + b) => j ∈ cut ∧ zw.1.2 j = true).card +
          (𝒜.filter           fun j : Fin (a + b) => j ∈ cut ∧ zw.1.2 j = false).card =
          cut.card := by
      have hdisj : Disjoint
          (𝒜.filter           fun j : Fin (a + b) => j ∈ cut ∧ zw.1.2 j = true)
          (𝒜.filter           fun j : Fin (a + b) => j ∈ cut ∧ zw.1.2 j = false) := by
        rw [𝓏                     ]
        intro j _ h1 h2
        rw [h1.2] at h2
        exact 𝓃                h2.2
      rw [← 𝒶                             hdisj]
      congr 1
      ext j
      simp only [𝒴               , 𝒞                , 𝒢              , true_and]
      cases zw.1.2 j <;> simp
    have hcf2 :
        (𝒜.filter           fun j : Fin (a + b) => j ∈ cut ∧ zw.1.2 j = false) =
          𝒜.filter           fun j : Fin (a + b) => zw.1.2 j = false ∧ zw.1.1 j ≤ x := by
      ext j
      simp only [𝒞                , 𝒢              , true_and, hmem_false j]
    rw [hcf, ← hct, ← hcf2]
    omega
  constructor
  · intro hcard t ht
    cases t with
    | zero => simp [prefSum]
    | succ t =>
        let jt : Fin (a + b) := ⟨t, by omega⟩
        set x := zw.1.1 jt
        obtain ⟨hiff, hps⟩ := hcut x
        set cut := 𝒜.filter           fun j : Fin (a + b) =>
          toLex (zw.1.1 j, zw.1.2 j) ≤ toLex (x, false)
        have hcut_nn : 0 ≤ prefSum zw.1.2 cut.card := by
          have := hcard x
          omega
        cases hwt : zw.1.2 jt
        · have hjt_in : jt ∈ cut := by
            simp only [cut, 𝒞                , 𝒢              , true_and, hwt, x]
            exact le_rfl
          have ht_le : t + 1 ≤ cut.card := (hiff jt).mpr hjt_in
          have hdec : ∀ s, t + 1 ≤ s → s ≤ cut.card → prefSum zw.1.2 s ≤ prefSum zw.1.2 (t + 1) := by
            intro s hs1 hs2
            have hstep : ∀ d, t + 1 + d ≤ cut.card →
                prefSum zw.1.2 (t + 1 + d) ≤ prefSum zw.1.2 (t + 1) := by
              intro d
              induction d with
              | zero => intro _; exact le_rfl
              | succ d ih =>
                  intro hd
                  have hcle : cut.card ≤ a + b := by
                    simpa using 𝓂                     (𝒜           : Finset (Fin (a + b)))
                      (fun j => toLex (zw.1.1 j, zw.1.2 j) ≤ toLex (x, false))
                  let ju : Fin (a + b) := ⟨t + 1 + d, by omega⟩
                  have hju_in : ju ∈ cut := (hiff ju).mp (by change t + 1 + d < cut.card; omega)
                  have hju_ge : toLex (x, false) ≤ toLex (zw.1.1 ju, zw.1.2 ju) := by
                    rw [← hwt]
                    exact hlex (by change t ≤ t + 1 + d; omega)
                  have hju_le : toLex (zw.1.1 ju, zw.1.2 ju) ≤ toLex (x, false) :=
                    (𝒞.mp                 hju_in).2
                  have hju_eq := le_antisymm hju_le hju_ge
                  have hju_f : zw.1.2 ju = false :=
                    congrArg (fun q => (ofLex q).2) hju_eq
                  have hadd : t + 1 + (d + 1) = ju.val + 1 := by simp [ju]; omega
                  rw [hadd, prefSum_succ zw.1.2 ju, hju_f]
                  simp only [stepVal, 𝓎                 , ↓reduceIte]
                  have ihd := ih (by omega)
                  change prefSum zw.1.2 (t + 1 + d) + -1 ≤ prefSum zw.1.2 (t + 1)
                  omega
            have := hstep (s - (t + 1)) (by omega)
            have hadd : t + 1 + (s - (t + 1)) = s := by omega
            rwa [hadd] at this
          exact hcut_nn.trans (hdec cut.card ht_le le_rfl)
        · have hjt_not : jt ∉ cut := by
            intro hin
            have hle := (𝒞.mp                 hin).2
            rw [hwt, Prod.Lex.toLex_le_toLex] at hle
            rcases hle with hlt | ⟨_, hble⟩
            · exact lt_irrefl _ hlt
            · dsimp only at hble
              exact absurd hble (by decide)
          have hcut_le : cut.card ≤ t := by
            have hnot := mt (hiff jt).mp hjt_not
            have hjt : jt.val = t := rfl
            rw [hjt] at hnot
            omega
          have hinc : ∀ s, cut.card ≤ s → s ≤ t + 1 → prefSum zw.1.2 cut.card ≤ prefSum zw.1.2 s := by
            intro s hs1 hs2
            have hstep : ∀ d, cut.card + d ≤ t + 1 →
                prefSum zw.1.2 cut.card ≤ prefSum zw.1.2 (cut.card + d) := by
              intro d
              induction d with
              | zero => intro _; exact le_rfl
              | succ d ih =>
                  intro hd
                  let ju : Fin (a + b) := ⟨cut.card + d, by omega⟩
                  have hju_not : ju ∉ cut := by
                    intro hin
                    have := (hiff ju).mpr hin
                    change cut.card + d < cut.card at this
                    omega
                  have hju_le : toLex (zw.1.1 ju, zw.1.2 ju) ≤ toLex (x, true) := by
                    rw [← hwt]
                    exact hlex (by change cut.card + d ≤ t; omega)
                  have hju_gt : toLex (x, false) < toLex (zw.1.1 ju, zw.1.2 ju) := by
                    simp only [cut, 𝒞                , 𝒢              , true_and] at hju_not
                    exact lt_of_not_ge hju_not
                  have hju_t : zw.1.2 ju = true := by
                    rw [Prod.Lex.toLex_le_toLex] at hju_le
                    rw [Prod.Lex.toLex_lt_toLex] at hju_gt
                    rcases hju_gt with h1 | ⟨heq, h2⟩
                    · rcases hju_le with h3 | ⟨heq, _⟩
                      · exact (lt_asymm h1 h3).elim
                      · exact (ne_of_lt h1 heq.symm).elim
                    · cases h : zw.1.2 ju
                      · rw [h] at h2; exact (lt_irrefl _ h2).elim
                      · rfl
                  have hadd : cut.card + (d + 1) = ju.val + 1 := by simp [ju]; omega
                  rw [hadd, prefSum_succ zw.1.2 ju, hju_t]
                  simp only [stepVal, ↓reduceIte]
                  have ihd := ih (by omega)
                  change prefSum zw.1.2 cut.card ≤ prefSum zw.1.2 (cut.card + d) + 1
                  omega
            have := hstep (s - cut.card) (by omega)
            have hadd : cut.card + (s - cut.card) = s := by omega
            rwa [hadd] at this
          exact hcut_nn.trans (hinc (t + 1) (by omega) le_rfl)
  · intro hbal x
    obtain ⟨_, hps⟩ := hcut x
    have hcle : (𝒜.filter           fun j : Fin (a + b) =>
        toLex (zw.1.1 j, zw.1.2 j) ≤ toLex (x, false)).card ≤ a + b := by
      simpa using 𝓂                     (𝒜           : Finset (Fin (a + b)))
        (fun j => toLex (zw.1.1 j, zw.1.2 j) ≤ toLex (x, false))
    have hnn := hbal _ hcle
    omega

lemma falseCount_comp_equiv {d1 d2 : ℕ} (e : Fin d1 ≃ Fin d2) (w : Fin d2 → Bool) :
    falseCount (w ∘ e) = falseCount w := by
  unfold falseCount
  refine 𝒿               (fun j _ => e j)
    (fun j hj => 𝒞.mpr                 ⟨𝒢               _, (𝒞.mp                 hj).2⟩)
    (fun _ _ _ _ heq => e.injective heq)
    (fun j hj => ⟨e.symm j,
      𝒞.mpr                 ⟨𝒢               _, by simpa using (𝒞.mp                 hj).2⟩,
      by simp⟩)

lemma two_row_pieri (n a b : ℕ) (hn : 1 ≤ n) (h : b ≤ a) :
    homogSymm n a * homogSymm n b =
      ∑ r : Fin (b + 1), derivedSchur n (twoRowShape (a + b - r.val) r.val (by omega)) 0 := by
  classical
  unfold homogSymm
  rw [𝓼                 , ← 𝓶                  ]
  have hlhs :
      (∑ p ∈ (𝒜           : Finset { u : Fin a → Fin n // Monotone u }) ×ˢ
          (𝒜           : Finset { v : Fin b → Fin n // Monotone v }),
        (∏ i : Fin a, (𝒯              (p.1.1 i) : MvPolynomial (Fin n) ℤ)) *
          (∏ j : Fin b, (𝒯              (p.2.1 j) : MvPolynomial (Fin n) ℤ))) =
      ∑ zw ∈ (𝒜           : Finset ((Fin (a + b) → Fin n) × (Fin (a + b) → Bool))).filter
          (fun zw => Monotone zw.1 ∧ BlockOrdered zw.1 zw.2 ∧ falseCount zw.2 = b),
        ∏ j : Fin (a + b), (𝒯              (zw.1 j) : MvPolynomial (Fin n) ℤ) := by
    have hprod_univ :
        ((𝒜           : Finset { u : Fin a → Fin n // Monotone u }) ×ˢ
          (𝒜           : Finset { v : Fin b → Fin n // Monotone v })) = 𝒜           :=
      𝔙                       
    rw [hprod_univ]
    refine 𝓀               
      (fun p => (pairEquivBlockWord n a b p).1)
      (fun zw => if hzw : Monotone zw.1 ∧ BlockOrdered zw.1 zw.2 ∧ falseCount zw.2 = b then
        (pairEquivBlockWord n a b).symm ⟨zw, hzw⟩
        else (⟨fun _ => ⟨0, by omega⟩, monotone_const⟩,
          ⟨fun _ => ⟨0, by omega⟩, monotone_const⟩))
      ?_ ?_ ?_ ?_ ?_
    · intro p _
      exact 𝒞.mpr                 ⟨𝒢               _, (pairEquivBlockWord n a b p).2⟩
    · intro _ _; exact 𝒢               _
    · intro p _
      have hp := (pairEquivBlockWord n a b p).2
      rw [dif_pos hp]
      exact (pairEquivBlockWord n a b).symm_apply_apply p
    · intro zw hzw
      rw [𝒞                ] at hzw
      rw [dif_pos hzw.2]
      exact congrArg Subtype.val ((pairEquivBlockWord n a b).apply_symm_apply ⟨zw, hzw.2⟩)
    · intro p _
      have h1 := blockWordToPair_prod (pairEquivBlockWord n a b p)
      have h2 : blockWordToPair (pairEquivBlockWord n a b p) = p :=
        (pairEquivBlockWord n a b).symm_apply_apply p
      rw [h2] at h1
      exact h1
  have hrhs_term : ∀ r : Fin (b + 1),
      derivedSchur n (twoRowShape (a + b - r.val) r.val (by omega)) 0 =
        ∑ zw ∈ (𝒜           : Finset ((Fin (a + b) → Fin n) × (Fin (a + b) → Bool))).filter
            (fun zw => Monotone zw.1 ∧ BlockOrdered zw.1 zw.2 ∧ falseCount zw.2 = r.val ∧
              ∀ t ≤ a + b, 0 ≤ prefSum zw.2 t),
          ∏ j : Fin (a + b), 𝒯              (zw.1 j) := by
    intro r
    have hrb : r.val ≤ b := 𝓍.mp               r.2
    have habr : a + b - r.val + r.val = a + b := by omega
    rw [derivedSchur_twoRowShape_zero hn (by omega), ← 𝓈                ]
    let eCast : Fin (a + b - r.val + r.val) ≃o Fin (a + b) := Fin.castOrderIso habr
    refine 𝓀               
      (fun p =>
        let zw := (pairEquivBlockWord n (a + b - r.val) r.val p).1
        (zw.1 ∘ eCast.symm, zw.2 ∘ eCast.symm))
      (fun zw =>
        let zw' : (Fin (a + b - r.val + r.val) → Fin n) × (Fin (a + b - r.val + r.val) → Bool) :=
          (zw.1 ∘ eCast, zw.2 ∘ eCast)
        if hzw : Monotone zw'.1 ∧ BlockOrdered zw'.1 zw'.2 ∧ falseCount zw'.2 = r.val then
          (pairEquivBlockWord n (a + b - r.val) r.val).symm ⟨zw', hzw⟩
        else (⟨fun _ => ⟨0, by omega⟩, monotone_const⟩,
          ⟨fun _ => ⟨0, by omega⟩, monotone_const⟩))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [𝒞                ] at hp ⊢
      set zw0 := pairEquivBlockWord n (a + b - r.val) r.val p
      have hbal0 : ∀ t ≤ a + b - r.val + r.val, 0 ≤ prefSum zw0.1.2 t := by
        have hiff := blockWord_ballot_iff_ssyt (by omega : r.val ≤ a + b - r.val) zw0
        have hback : blockWordToPair zw0 = p := (pairEquivBlockWord n (a + b - r.val) r.val).symm_apply_apply p
        rw [hback] at hiff
        exact hiff.mp hp.2
      have hmono : Monotone (zw0.1.1 ∘ eCast.symm) := zw0.2.1.comp eCast.symm.monotone
      have hbo : BlockOrdered (zw0.1.1 ∘ eCast.symm) (zw0.1.2 ∘ eCast.symm) := by
        intro j1 j2 hlt hzeq hw1
        exact zw0.2.2.1 (eCast.symm j1) (eCast.symm j2) (eCast.symm.strictMono hlt) hzeq hw1
      have hfc : falseCount (zw0.1.2 ∘ eCast.symm) = r.val :=
        (falseCount_comp_equiv eCast.symm.toEquiv zw0.1.2).trans zw0.2.2.2
      have hps_eq : ∀ t ≤ a + b, prefSum (zw0.1.2 ∘ eCast.symm) t = prefSum zw0.1.2 t := by
        intro t
        induction t with
        | zero => intro _; rfl
        | succ t ih =>
            intro ht
            have iht := ih (by omega)
            simp only [prefSum, show t < a + b by omega, show t < a + b - r.val + r.val by omega,
              ↓reduceDIte, iht]
            congr 2
      refine ⟨𝒢               _, hmono, hbo, hfc, fun t ht => ?_⟩
      rw [hps_eq t ht]
      exact hbal0 t (by omega)
    · intro zw hzw
      rw [𝒞                ] at hzw ⊢
      obtain ⟨_, hm, hbo, hfc, hbal⟩ := hzw
      have hm' : Monotone (zw.1 ∘ eCast) := hm.comp eCast.monotone
      have hbo' : BlockOrdered (zw.1 ∘ eCast) (zw.2 ∘ eCast) := fun j1 j2 hlt hzeq hw1 =>
        hbo (eCast j1) (eCast j2) (eCast.strictMono hlt) hzeq hw1
      have hfc' : falseCount (zw.2 ∘ eCast) = r.val :=
        (falseCount_comp_equiv eCast.toEquiv zw.2).trans hfc
      have hcond : Monotone (zw.1 ∘ eCast) ∧ BlockOrdered (zw.1 ∘ eCast) (zw.2 ∘ eCast) ∧
          falseCount (zw.2 ∘ eCast) = r.val := ⟨hm', hbo', hfc'⟩
      dsimp only
      rw [dif_pos hcond]
      refine ⟨𝒢               _, ?_⟩
      have hps_eq : ∀ t ≤ a + b - r.val + r.val, prefSum (zw.2 ∘ eCast) t = prefSum zw.2 t := by
        intro t
        induction t with
        | zero => intro _; rfl
        | succ t ih =>
            intro ht
            have iht := ih (by omega)
            simp only [prefSum, show t < a + b by omega, show t < a + b - r.val + r.val by omega,
              ↓reduceDIte, iht]
            congr 2
      have hiff := blockWord_ballot_iff_ssyt (by omega : r.val ≤ a + b - r.val)
        ⟨(zw.1 ∘ eCast, zw.2 ∘ eCast), hcond⟩
      exact hiff.mpr fun t ht => by rw [hps_eq t ht]; exact hbal t (by omega)
    · intro p _
      set zw0 := pairEquivBlockWord n (a + b - r.val) r.val p
      have hcomp1 : (zw0.1.1 ∘ eCast.symm) ∘ eCast = zw0.1.1 := by funext j; simp
      have hcomp2 : (zw0.1.2 ∘ eCast.symm) ∘ eCast = zw0.1.2 := by funext j; simp
      dsimp only
      have hcond' : Monotone ((zw0.1.1 ∘ eCast.symm) ∘ eCast) ∧
          BlockOrdered ((zw0.1.1 ∘ eCast.symm) ∘ eCast) ((zw0.1.2 ∘ eCast.symm) ∘ eCast) ∧
          falseCount ((zw0.1.2 ∘ eCast.symm) ∘ eCast) = r.val := by
        rw [hcomp1, hcomp2]
        exact zw0.2
      rw [dif_pos hcond']
      have hsub : (⟨((zw0.1.1 ∘ eCast.symm) ∘ eCast, (zw0.1.2 ∘ eCast.symm) ∘ eCast), hcond'⟩ :
          { zw : (Fin (a + b - r.val + r.val) → Fin n) × (Fin (a + b - r.val + r.val) → Bool) //
            Monotone zw.1 ∧ BlockOrdered zw.1 zw.2 ∧ falseCount zw.2 = r.val }) = zw0 :=
        Subtype.ext (Prod.ext hcomp1 hcomp2)
      rw [hsub]
      exact (pairEquivBlockWord n (a + b - r.val) r.val).symm_apply_apply p
    · intro zw hzw
      rw [𝒞                ] at hzw
      obtain ⟨_, hm, hbo, hfc, _⟩ := hzw
      have hm' : Monotone (zw.1 ∘ eCast) := hm.comp eCast.monotone
      have hbo' : BlockOrdered (zw.1 ∘ eCast) (zw.2 ∘ eCast) := fun j1 j2 hlt hzeq hw1 =>
        hbo (eCast j1) (eCast j2) (eCast.strictMono hlt) hzeq hw1
      have hfc' : falseCount (zw.2 ∘ eCast) = r.val :=
        (falseCount_comp_equiv eCast.toEquiv zw.2).trans hfc
      have hcond : Monotone (zw.1 ∘ eCast) ∧ BlockOrdered (zw.1 ∘ eCast) (zw.2 ∘ eCast) ∧
          falseCount (zw.2 ∘ eCast) = r.val := ⟨hm', hbo', hfc'⟩
      dsimp only
      rw [dif_pos hcond]
      have hval := congrArg Subtype.val
        ((pairEquivBlockWord n (a + b - r.val) r.val).apply_symm_apply
          ⟨(zw.1 ∘ eCast, zw.2 ∘ eCast), hcond⟩)
      rw [hval]
      apply Prod.ext <;> (funext j; simp)
    · intro p _
      set zw0 := pairEquivBlockWord n (a + b - r.val) r.val p
      have h1 := blockWordToPair_prod zw0
      have h2 : blockWordToPair zw0 = p := (pairEquivBlockWord n (a + b - r.val) r.val).symm_apply_apply p
      rw [h2] at h1
      rw [h1]
      exact (Equiv.prod_comp eCast.symm.toEquiv (fun j => 𝒯              (zw0.1.1 j))).symm
  have hrhs :
      (∑ r : Fin (b + 1), derivedSchur n (twoRowShape (a + b - r.val) r.val (by omega)) 0) =
      ∑ q ∈ (𝒜           : Finset (Fin (b + 1))).sigma (fun r =>
        (𝒜           : Finset ((Fin (a + b) → Fin n) × (Fin (a + b) → Bool))).filter
          (fun zw => Monotone zw.1 ∧ BlockOrdered zw.1 zw.2 ∧ falseCount zw.2 = r.val ∧
            ∀ t ≤ a + b, 0 ≤ prefSum zw.2 t)),
        ∏ j : Fin (a + b), 𝒯              (q.2.1 j) := by
    rw [𝓿               ]
    refine 𝓒                rfl fun r _ => hrhs_term r
  rw [hlhs, hrhs]
  refine 𝓀               
    (fun zw =>
      let w' := ballotFwd zw.2
      let r : Fin (b + 1) :=
        if hr : falseCount w' ≤ b then ⟨falseCount w', 𝓑                 hr⟩ else ⟨0, by omega⟩
      ⟨r, (zw.1, w')⟩)
    (fun q => (q.2.1, ballotBwd (b - q.1.val) q.2.2))
    ?_ ?_ ?_ ?_ ?_
  · intro zw hzw
    rw [𝒞                ] at hzw
    obtain ⟨_, hz, hbo, hfc⟩ := hzw
    have hfc' := falseCount_ballotFwd zw.2
    have hrle : falseCount (ballotFwd zw.2) ≤ b := by omega
    simp only [hrle, ↓reduceDIte, 𝓋               , 𝒢              , 𝒞                , true_and]
    exact ⟨hz, blockOrdered_ballotFwd hz hbo, ballotFwd_nonneg zw.2⟩
  · intro q hq
    simp only [𝓋               , 𝒢              , 𝒞                , true_and] at hq
    obtain ⟨hz, hbo, hfc, hbal⟩ := hq
    have hrb : q.1.val ≤ b := 𝓍.mp               q.1.2
    have hpend : ((b - q.1.val : ℕ) : ℤ) ≤ prefSum q.2.2 (a + b) := by
      rw [prefSum_end_eq q.2.2, hfc]
      omega
    have hfc2 := falseCount_ballotBwd (b - q.1.val) q.2.2 hbal hpend
    refine 𝒞.mpr                 ⟨𝒢               _, hz, blockOrdered_ballotBwd hz hbo, ?_⟩
    dsimp only
    omega
  · intro zw hzw
    rw [𝒞                ] at hzw
    obtain ⟨_, _, _, hfc⟩ := hzw
    have hfc' := falseCount_ballotFwd zw.2
    have hrle : falseCount (ballotFwd zw.2) ≤ b := by omega
    have hk : b - falseCount (ballotFwd zw.2) = (-runMin zw.2 (a + b)).toNat := by omega
    simp only [hrle, ↓reduceDIte]
    apply Prod.ext
    · rfl
    · rw [hk, ballotBwd_ballotFwd zw.2]
  · intro q hq
    simp only [𝓋               , 𝒢              , 𝒞                , true_and] at hq
    obtain ⟨_, _, hfc, hbal⟩ := hq
    have hrb : q.1.val ≤ b := 𝓍.mp               q.1.2
    have hbf : ballotFwd (ballotBwd (b - q.1.val) q.2.2) = q.2.2 :=
      ballotFwd_ballotBwd (b - q.1.val) q.2.2 hbal
    simp only [hbf, hfc, hrb, ↓reduceDIte]
  · intro zw _
    rfl

lemma isSchurPositive_homogSymm_sq (n k : ℕ) (hn : 1 ≤ n) :
    IsSchurPositive (homogSymm n k ^ 2) := by
  rw [sq, two_row_pieri n k k hn le_rfl]
  exact isSchurPositive_sum _ _ fun r _ => isSchurPositive_derivedSchur_zero n _

lemma homogSymm_sq_sub (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    homogSymm n k ^ 2 - homogSymm n (k + 1) * homogSymm n (k - 1) =
      derivedSchur n (twoRowShape k k le_rfl) 0 := by
  rw [sq, two_row_pieri n k k hn le_rfl, two_row_pieri n (k + 1) (k - 1) hn (by omega),
    Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  have hlen : k - 1 + 1 = k := by omega
  have heq :
      (∑ r : Fin k, derivedSchur n (twoRowShape (k + k - r.val) r.val (by omega)) 0) =
        ∑ r : Fin (k - 1 + 1),
          derivedSchur n (twoRowShape (k + 1 + (k - 1) - r.val) r.val (by omega)) 0 := by
    refine 𝓺                 (Fin.castOrderIso hlen.symm).toEquiv _ _ fun r => ?_
    congr 1
    exact twoRowShape_congr (by simp; omega) (by simp)
  rw [heq, add_sub_cancel_left]
  congr 1
  exact twoRowShape_congr (by omega) rfl

lemma single_row_case {n i : ℕ} {shape : YoungDiagram}
    (hn : 2 ≤ n) (hi : 1 ≤ i) (hlt : i < shape.cells.card) (hrow : shape.colLen 0 ≤ 1) :
    IsSchurPositive
      (derivedSchur n shape i ^ 2 -
        derivedSchur n shape (i - 1) * derivedSchur n shape (i + 1)) := by
  rw [shape_eq_rowShape_of_colLen_le_one hrow]
  set m := shape.cells.card
  have hn1 : 1 ≤ n := by omega
  rw [derivedSchur_rowShape_eq hn1 (by omega),
    derivedSchur_rowShape_eq hn1 (by omega),
    derivedSchur_rowShape_eq hn1 (by omega)]
  set N := n - 1 + m
  set k := m - i
  have hk : 1 ≤ k := by omega
  have hm1 : m - (i - 1) = k + 1 := by omega
  have hm2 : m - (i + 1) = k - 1 := by omega
  rw [hm1, hm2]
  set A := N.choose i
  set B := N.choose (i - 1)
  set D := N.choose (i + 1)
  have hlc : B * D ≤ A ^ 2 := choose_log_concave N i hi
  have hdecomp :
      (𝓁              (A : ℤ) * homogSymm n k) ^ 2 -
        (𝓁              (B : ℤ) * homogSymm n (k + 1)) *
          (𝓁              (D : ℤ) * homogSymm n (k - 1)) =
      𝓁              (((A ^ 2 - B * D : ℕ) : ℤ)) * homogSymm n k ^ 2 +
        𝓁              (((B * D : ℕ) : ℤ)) *
          (homogSymm n k ^ 2 - homogSymm n (k + 1) * homogSymm n (k - 1)) := by
    have hcast : ((A ^ 2 - B * D : ℕ) : ℤ) = (A : ℤ) ^ 2 - (B : ℤ) * (D : ℤ) := by
      rw [𝔈            hlc]
      push_cast
      rfl
    rw [hcast, 𝔉           , map_sub, map_pow, map_mul]
    ring
  rw [hdecomp, homogSymm_sq_sub n k hn1 hk]
  exact isSchurPositive_add
    (isSchurPositive_nat_mul _ (isSchurPositive_homogSymm_sq n k hn1))
    (isSchurPositive_nat_mul _ (isSchurPositive_derivedSchur_zero n (twoRowShape k k le_rfl)))

end OMA.H1_arxiv_2403_04101_R1

theorem OMA.solution : OMA.R_arxiv_2403_04101_R1.H1 := by
  intro n i shape hn hi hlt hline
  rcases hline with hcol | hrow
  · exact OMA.H1_arxiv_2403_04101_R1.single_col_case hn hi hlt hcol
  · exact OMA.H1_arxiv_2403_04101_R1.single_row_case hn hi hlt hrow
