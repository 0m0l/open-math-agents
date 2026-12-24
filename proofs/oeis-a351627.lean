import OMAStatements.S_oeis_a351627
import Mathlib

/-!
# A composite quotient in the chain of highly composite multiples (OEIS A351627)

Flammenkamp's highly composite tables suggested the obstruction between HCN records
170873 and 181308. The kernel verifies the numerical comparisons independently.
The proof rules out a chain consisting entirely of prime extensions. It uses
ordered exponent profiles, smaller divisor-count witnesses, and rational loss
bounds to certify the branch anchors. The support-compression argument is
adapted from @drdedge's proof for A133411 (lefttosolve2/open-math-agents#121157).
The canonical prime-prefix check uses the approach of the A114785.R1.H1 proof.
The kernel checks use lookup trees and direct recursion, so each one needs little memory.
The heavy checks are declared with `def`. Lean runs the body of a `def` in order on one thread, so
their memory is reused, while every `theorem` body gets a task of its own.
-/

section
noncomputable section
namespace HCNStructure
def primeAt (i : ℕ) : ℕ := Nat.nth Nat.Prime i
def primes (k : ℕ) : List ℕ := (List.range k).map primeAt
/-- Profile evaluation and divisor count from A133411, PR 121157, by @drdedge. -/
def weight (ps es : List ℕ) : ℕ := ((ps.zip es).map fun pe => pe.1 ^ pe.2).prod
def count (es : List ℕ) : ℕ := (es.map (· + 1)).prod
def value (es : List ℕ) : ℕ := weight (primes es.length) es
def Valid (es : List ℕ) : Prop := (∀ e ∈ es, 0 < e) ∧ es.Pairwise (· ≥ ·)
end HCNStructure
end
end

section
noncomputable section
namespace HCNStructure
open Finset
/-- Height of column j in the exponent diagram (the first column is j=1). -/
def col (es : List ℕ) (j : ℕ) : ℕ := (es.filter (fun e => decide (j ≤ e))).length
/-- Product of the first k primes, including the empty product at k=0. -/
def primorialByIndex (k : ℕ) : ℕ := (primes k).prod
theorem col_le_length (es : List ℕ) (j : ℕ) : col es j ≤ es.length :=
  List.length_filter_le _ _
private theorem col_cons (e : ℕ) (es : List ℕ) (j : ℕ) :
    col (e::es) j = col es j + if j ≤ e then 1 else 0 := by
  by_cases h : j ≤ e <;> simp [col, h]
theorem col_antitone (es : List ℕ) : Antitone (col es) := by
  intro a b hab
  induction es with
  | nil => simp [col]
  | cons e es ih =>
    simp only [col_cons]
    split_ifs <;> omega
private theorem col_zero (es : List ℕ) (j : ℕ) (h : ∀ e ∈ es, e < j) : col es j = 0 := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    have ha := h a (by simp)
    have hh := ih (fun e he => h e (by simp [he]))
    rw [col_cons, hh, if_neg (by omega)]
private theorem rows_le_head (es : List ℕ) (hs : es.Pairwise (· ≥ ·)) :
    ∀ e ∈ es, e ≤ es.headD 0 := by
  cases es with
  | nil => simp
  | cons a es =>
    intro e he
    rcases List.mem_cons.mp he with rfl | ht
    · exact le_rfl
    · exact (List.pairwise_cons.mp hs).1 e ht
theorem col_zero_of_head_lt (es : List ℕ) {j : ℕ} (hv : Valid es) (hj : es.headD 0 < j) :
    col es j = 0 := col_zero es j fun e he => (rows_le_head es hv.2 e he).trans_lt hj
private def primesFrom (s k : ℕ) : List ℕ := (List.range' s k).map primeAt
private theorem primesFrom_succ (s k : ℕ) :
    primesFrom s (k+1) = primeAt s :: primesFrom (s+1) k := by
  simp [primesFrom,List.range'_succ]
private theorem prefix_prod {M : Type*} [CommMonoid M] (f : ℕ → M) (e J : ℕ) (he : e ≤ J) :
    (∏ i ∈ range J, if i < e then f i else 1) = ∏ i ∈ range e, f i := by
  calc
    _ = ∏ i ∈ range e, (if i < e then f i else 1) := by
      symm
      apply Finset.prod_subset (Finset.range_mono he)
      intro i _ hi
      exact if_neg (by simpa using hi)
    _ = _ := Finset.prod_congr rfl fun i hi => if_pos (mem_range.mp hi)
private theorem value_from_columns (es : List ℕ) (s J : ℕ) (hs : es.Pairwise (· ≥ ·))
    (hJ : ∀ e ∈ es, e ≤ J) :
    weight (primesFrom s es.length) es = ∏ i ∈ range J, (primesFrom s (col es (i+1))).prod := by
  induction es generalizing s with
  | nil => simp [weight, col, primesFrom]
  | cons e es ih =>
    have lower := (List.pairwise_cons.mp hs).1
    have tail := ih (s+1) (List.pairwise_cons.mp hs).2 (fun x hx => hJ x (by simp [hx]))
    have he := hJ e (by simp)
    have each (i : ℕ) : (primesFrom s (col (e::es) (i+1))).prod =
        (if i < e then primeAt s else 1) * (primesFrom (s+1) (col es (i+1))).prod := by
      rw [col_cons]
      by_cases h : i < e
      · simp [h, show i+1 ≤ e by omega, primesFrom_succ]
      · have hz := col_zero es (i+1) (fun x hx => by have := lower x hx; omega)
        simp [h, show ¬ i+1 ≤ e by omega, hz, primesFrom]
    simp only [List.length_cons, primesFrom_succ, weight, List.zip_cons_cons, List.map_cons,
      List.prod_cons] at ⊢
    change primeAt s ^ e * weight (primesFrom (s+1) es.length) es = _
    simp_rw [each]
    rw [Finset.prod_mul_distrib, prefix_prod (fun _ => primeAt s) e J he, ← tail]
    simp
theorem value_columns (es : List ℕ) (J : ℕ) (hv : Valid es) (hJ : es.headD 0 ≤ J) :
    value es = ∏ i ∈ range J, primorialByIndex (col es (i+1)) := by
  simpa [value, primorialByIndex, primes, primesFrom, List.range_eq_range'] using
    value_from_columns es 0 J hv.2 (fun e he => (rows_le_head es hv.2 e he).trans hJ)
private def freq (es : List ℕ) (j : ℕ) : ℕ := es.count j
private theorem col_diff (es : List ℕ) (j : ℕ) : col es j - col es (j+1) = freq es j := by
  suffices h : col es j = col es (j+1) + freq es j by omega
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e=j
    · subst e; simp [col_cons, freq, List.count_cons, ih, Nat.add_assoc]
    · simp only [col_cons, freq, List.count_cons, beq_iff_eq, h, if_false, Nat.add_zero]
      change _ = _ + freq es j
      split_ifs <;> omega
private theorem count_as_freq (es : List ℕ) (J : ℕ) (hb : ∀ e ∈ es, 0 < e ∧ e ≤ J) :
    count es = ∏ i ∈ range J, (i+2) ^ freq es (i+1) := by
  induction es with
  | nil => simp [count, freq]
  | cons e es ih =>
    obtain ⟨he,heJ⟩ := hb e (by simp)
    have ht := ih (fun n hn => hb n (by simp [hn]))
    have each (i : ℕ) : (i+2) ^ freq (e::es) (i+1) =
        (if i = e-1 then e+1 else 1) * (i+2)^freq es (i+1) := by
      by_cases h : e=i+1
      · subst e; simp [freq, List.count_cons, pow_succ, Nat.mul_comm]
      · have hh : i ≠ e-1 := by omega
        simp [freq, List.count_cons, h, Ne.symm h, hh]
    change (e+1)*count es = _
    simp_rw [each]
    rw [Finset.prod_mul_distrib, ← ht]
    simp [show e-1 < J by omega]
theorem count_runs (es : List ℕ) (J : ℕ) (hv : Valid es) (hJ : es.headD 0 ≤ J) :
    count es = ∏ i ∈ range J, (i+2) ^ (col es (i+1) - col es (i+2)) := by
  simp_rw [show ∀ i : ℕ, col es (i+1) - col es (i+2) = freq es (i+1) from fun i => col_diff es (i+1)]
  exact count_as_freq es J (fun e he => ⟨hv.1 e he,(rows_le_head es hv.2 e he).trans hJ⟩)
private def stepRatio (i : ℕ) : ℚ := ((i:ℚ)+2)/((i:ℚ)+1)
private theorem telescope (n : ℕ) : (∏ i ∈ range n, stepRatio i) = (n:ℚ)+1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    simp only [stepRatio, Nat.cast_succ]
    have h : (n:ℚ)+1 ≠ 0 := by positivity
    field_simp
    <;> ring
private theorem count_as_ratios (es : List ℕ) (J : ℕ) (hb : ∀ e ∈ es, e ≤ J) :
    (count es : ℚ) = ∏ i ∈ range J, (stepRatio i) ^ col es (i+1) := by
  induction es with
  | nil => simp [count,col]
  | cons e es ih =>
    have he := hb e (by simp)
    have ht := ih (fun n hn => hb n (by simp [hn]))
    have each (i : ℕ) : stepRatio i ^ col (e::es) (i+1) =
        (if i<e then stepRatio i else 1) * stepRatio i ^ col es (i+1) := by
      by_cases h : i < e
      · simp [col_cons, h, show i+1 ≤ e by omega, pow_succ, mul_comm]
      · simp [col_cons, h, show ¬ i+1 ≤ e by omega]
    change (↑((e+1)*count es) : ℚ) = _
    simp_rw [each]
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Finset.prod_mul_distrib,
      prefix_prod stepRatio e J he, telescope, ← ht]
theorem count_ratios (es : List ℕ) (J : ℕ) (hv : Valid es) (hJ : es.headD 0 ≤ J) :
    (count es : ℚ) = ∏ i ∈ range J, (((i:ℚ)+2)/((i:ℚ)+1)) ^ col es (i+1) :=
  count_as_ratios es J fun e he => (rows_le_head es hv.2 e he).trans hJ
end HCNStructure
end
end

section
namespace HCNStructure
/-- Given column widths from height one upwards, reconstruct the rows of the partition. -/
def fromColumns : List ℕ → List ℕ
  | [] => []
  | w :: ws =>
    let tail := fromColumns ws
    tail.map Nat.succ ++ List.replicate (w-tail.length) 1
private lemma fromColumns_positive : ∀ ws, ∀ e ∈ fromColumns ws, 0 < e := by
  intro ws
  cases ws with
  | nil => simp [fromColumns]
  | cons w ws =>
    intro e he
    simp only [fromColumns, List.mem_append, List.mem_map] at he
    rcases he with ⟨a,_,rfl⟩ | h
    · omega
    · have := List.eq_of_mem_replicate h
      omega
theorem fromColumns_valid (ws : List ℕ) : Valid (fromColumns ws) := by
  refine ⟨fromColumns_positive ws, ?_⟩
  induction ws with
  | nil => simp [fromColumns]
  | cons w ws ih =>
    rw [fromColumns, List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · exact ih.map Nat.succ (fun _ _ h => by omega)
    · exact List.pairwise_replicate.mpr (Or.inr (by rfl))
    · intro a ha b hb
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      have := List.eq_of_mem_replicate hb
      omega
theorem fromColumns_height (ws : List ℕ) :
    ∀ e ∈ fromColumns ws, e ≤ ws.length := by
  induction ws with
  | nil => simp [fromColumns]
  | cons w ws ih =>
    intro e he
    rcases List.mem_append.mp he with hm | hr
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      simpa using Nat.succ_le_succ (ih a ha)
    · have := List.eq_of_mem_replicate hr
      simp only [List.length_cons]; omega
theorem fromColumns_length (ws : List ℕ) (h : ws.Pairwise (· ≥ ·)) :
    (fromColumns ws).length = ws.headD 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hw : ws.headD 0 ≤ w := by
      cases ws with
      | nil => exact Nat.zero_le _
      | cons a as => exact (List.pairwise_cons.mp h).1 a (by simp)
    have le := (ih (List.pairwise_cons.mp h).2).le.trans hw
    simp [fromColumns, Nat.add_sub_of_le le]
private lemma col_succ_map (es : List ℕ) (j : ℕ) :
    col (es.map Nat.succ) (j+2) = col es (j+1) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, col, List.filter_cons] at *
    split_ifs <;> simp_all <;> omega
theorem fromColumns_col (ws : List ℕ) (h : ws.Pairwise (· ≥ ·)) (j : ℕ) :
    col (fromColumns ws) (j+1) = ws[j]?.getD 0 := by
  induction ws generalizing j with
  | nil => simp [fromColumns,col]
  | cons w ws ih =>
    cases j with
    | zero =>
      have ht := fromColumns_length (w::ws) h
      have hf : (fromColumns (w::ws)).filter (fun e => decide (1 ≤ e)) = fromColumns (w::ws) := by
        apply List.filter_eq_self.mpr
        intro e he
        have hp := fromColumns_positive _ e he
        simpa using (show 1 ≤ e by omega)
      simpa [col,hf] using ht
    | succ j =>
      have hh : (List.replicate (w-(fromColumns ws).length) 1).filter
          (fun e => decide (j+2 ≤ e)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro e he
        have := List.eq_of_mem_replicate he
        simp; omega
      change col (((fromColumns ws).map Nat.succ) ++ _) (j+2) = _
      simp only [col, List.filter_append, hh, List.append_nil]
      exact (col_succ_map _ _).trans (ih (List.pairwise_cons.mp h).2 j)
end HCNStructure
end

section
/-! Exact rational loss comparisons for the prime-column profile search. -/
namespace HCNEnvelope
open Finset
/-- Relative loss with weight exponent a and divisor-count exponent b. -/
def loss (a b : ℕ) (w t w₀ t₀ : ℚ) : ℚ := (w/w₀)^a * (t₀/t)^b
theorem loss_product {ι : Type*} (s : Finset ι) (a b : ℕ)
    (w t w₀ t₀ : ι → ℚ) :
    ∏ i ∈ s, loss a b (w i) (t i) (w₀ i) (t₀ i) =
      loss a b (∏ i ∈ s, w i) (∏ i ∈ s, t i) (∏ i ∈ s, w₀ i) (∏ i ∈ s, t₀ i) := by
  simp only [loss, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_div_distrib]
theorem loss_lt_of_competes (a b : ℕ) (ha : a ≠ 0) {wc tc wt tt w₀ t₀ : ℚ}
    (hwc : 0 ≤ wc) (htt : 0 < tt) (hw₀ : 0 < w₀) (ht₀ : 0 < t₀)
    (hw : wc < wt) (ht : tt ≤ tc) :
    loss a b wc tc w₀ t₀ < loss a b wt tt w₀ t₀ := by
  have hx : wc / w₀ < wt / w₀ := div_lt_div_of_pos_right hw hw₀
  have hy : t₀ / tc ≤ t₀ / tt := div_le_div_of_nonneg_left ht₀.le htt ht
  have hpow := pow_lt_pow_left₀ hx (div_nonneg hwc hw₀.le) ha
  calc
    loss a b wc tc w₀ t₀ ≤ (wc / w₀)^a * (t₀ / tt)^b :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg ht₀.le (htt.le.trans ht)) hy b)
        (pow_nonneg (div_nonneg hwc hw₀.le) _)
    _ < loss a b wt tt w₀ t₀ :=
      mul_lt_mul_of_pos_right hpow (pow_pos (div_pos ht₀ htt) _)
theorem budget_of_smaller_loss {ι : Type*} (s : Finset ι) {R : ℚ} (hR : 1 < R)
    (lower upper : ι → ℕ) (candidate target : ι → ℚ)
    (hl : ∀ i ∈ s, R^(lower i) ≤ candidate i)
    (hu0 : ∀ i ∈ s, 0 ≤ target i)
    (hu : ∀ i ∈ s, target i ≤ R^(upper i))
    (hcomp : ∏ i ∈ s, candidate i < ∏ i ∈ s, target i) :
    ∑ i ∈ s, lower i < ∑ i ∈ s, upper i := by
  apply (pow_right_strictMono₀ hR).lt_iff_lt.mp
  calc
    R ^ (∑ i ∈ s, lower i) = ∏ i ∈ s, R^(lower i) := (Finset.prod_pow_eq_pow_sum ..).symm
    _ ≤ ∏ i ∈ s, candidate i := Finset.prod_le_prod (fun _ _ => pow_nonneg (le_trans zero_le_one hR.le) _) hl
    _ < ∏ i ∈ s, target i := hcomp
    _ ≤ ∏ i ∈ s, R^(upper i) := Finset.prod_le_prod hu0 hu
    _ = R ^ (∑ i ∈ s, upper i) := Finset.prod_pow_eq_pow_sum ..
/-- An enumerated width in a Ferrers column, its lower loss cost, and the product of the first
`width` primes. The local certificate connects `factor` to that product. -/
structure Choice where
  width : ℕ
  cost : ℕ
  factor : ℕ
  deriving DecidableEq, Repr
structure Layer where
  index : ℕ
  choices : List Choice
/-- Layers are visited from high exponent to low exponent, so widths increase down a path. -/
def passes (targetWeight targetCount : ℕ) : List Layer → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, w, t => decide (targetWeight ≤ w ∨ t < targetCount)
  | l :: ls, prev, budget, w, t =>
    l.choices.all fun c =>
      if prev ≤ c.width ∧ c.cost ≤ budget then
        passes targetWeight targetCount ls c.width (budget - c.cost)
          (w*c.factor) (t*(l.index+1)^(c.width-prev))
      else true
/-- The propositions carried by an arbitrary admissible path are independent of the checker. -/
inductive Path : List Layer → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | nil (prev budget w t : ℕ) : Path [] prev budget w t w t
  | cons {l ls prev budget w t finalWeight finalCount} (c : Choice) (hc : c ∈ l.choices)
      (hw : prev ≤ c.width) (hk : c.cost ≤ budget)
      (rest : Path ls c.width (budget-c.cost) (w*c.factor) (t*(l.index+1)^(c.width-prev)) finalWeight finalCount) :
      Path (l :: ls) prev budget w t finalWeight finalCount
theorem passes_sound {layers : List Layer} {prev budget w t w' t' W T : ℕ}
    (path : Path layers prev budget w t w' t') :
    passes W T layers prev budget w t = true → W ≤ w' ∨ t' < T := by
  induction path with
  | nil => simpa [passes]
  | cons c hc hw hk _ ih =>
    intro h
    have h' := List.all_eq_true.mp h c hc
    exact ih (by simpa [hw,hk] using h')
end HCNEnvelope
end

section
namespace HCNEnvelope
def increment (j : ℕ) : ℚ := ((j : ℚ)+1)/(j:ℚ)
def columnLoss (P : ℕ → ℕ) (a b j opt n : ℕ) : ℚ :=
  loss a b (P n) ((increment j)^n) (P opt) ((increment j)^opt)
lemma increment_pos (j : ℕ) (hj : 0 < j) : 0 < increment j := by unfold increment; positivity
lemma columnLoss_pos (P : ℕ → ℕ) (a b j o n : ℕ) (hj : 0 < j) (hP : ∀ k, 0 < P k) :
    0 < columnLoss P a b j o n := by
  have ho := hP o
  have hn := hP n
  have hz := increment_pos j hj
  unfold columnLoss loss
  positivity
@[simp] lemma columnLoss_self (P : ℕ → ℕ) (a b j o : ℕ) (hj : 0 < j) (hP : 0 < P o) :
    columnLoss P a b j o o = 1 := by
  simp [columnLoss,loss,(increment_pos j hj).ne',hP.ne']
lemma columnLoss_succ (P p : ℕ → ℕ) (a b j o n : ℕ) (hj : 0 < j)
    (hP : ∀ k, 0 < P k) (rec : ∀ k, P (k+1) = P k * p k) :
    columnLoss P a b j o (n+1) = columnLoss P a b j o n * ((p n:ℚ)^a/(increment j)^b) := by
  have hz := (increment_pos j hj).ne'
  have ho : (P o:ℚ) ≠ 0 := by exact_mod_cast (hP o).ne'
  simp only [columnLoss,loss,rec, Nat.cast_mul, pow_succ (increment j) n, div_pow, mul_pow]
  field_simp
  <;> ring
/-- The support exponent requires only one neighbor comparison on either side of the optimum. -/
theorem columnLoss_sides (P p : ℕ → ℕ) (a b j o : ℕ) (hj : 0 < j)
    (hP : ∀ k, 0 < P k) (rec : ∀ k, P (k+1) = P k * p k) (hp : Monotone p)
    (hl : 0 < o → (p (o-1):ℚ)^a ≤ (increment j)^b)
    (hr : (increment j)^b ≤ (p o:ℚ)^a) :
    (∀ k l, k ≤ l → l ≤ o → columnLoss P a b j o l ≤ columnLoss P a b j o k) ∧
    (∀ k l, o ≤ k → k ≤ l → columnLoss P a b j o k ≤ columnLoss P a b j o l) := by
  have hz := pow_pos (increment_pos j hj) b
  have mono : Monotone (fun k => (p k:ℚ)^a) := by
    intro x y hxy
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hp hxy) a
  have left (k : ℕ) (hk : k < o) : columnLoss P a b j o (k+1) ≤ columnLoss P a b j o k := by
    rw [columnLoss_succ P p _ _ _ _ _ hj hP rec]
    apply mul_le_of_le_one_right (columnLoss_pos P a b j o k hj hP).le
    apply (div_le_one hz).mpr
    exact (mono (show k ≤ o-1 by omega)).trans (hl (by omega))
  have right (k : ℕ) (hk : o ≤ k) : columnLoss P a b j o k ≤ columnLoss P a b j o (k+1) := by
    rw [columnLoss_succ P p _ _ _ _ _ hj hP rec]
    apply le_mul_of_one_le_right (columnLoss_pos P a b j o k hj hP).le
    apply (one_le_div hz).mpr
    exact hr.trans (mono hk)
  constructor
  · intro k l hkl
    induction l, hkl using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ l hkl ih => exact fun hlo => (left l (by omega)).trans (ih (by omega))
  · intro k l hok hkl
    induction l, hkl using Nat.le_induction with
    | base => exact le_rfl
    | succ l hkl ih => exact ih.trans (right l (hok.trans hkl))
/-- Outside the stored interval, a single exclusion bound applies to every width. -/
theorem outside_interval {f : ℕ → ℚ} {o lo hi k K : ℕ} {excluded : ℚ}
    (hl : ∀ i j, i ≤ j → j ≤ o → f j ≤ f i)
    (hr : ∀ i j, o ≤ i → i ≤ j → f i ≤ f j)
    (hlo : lo ≤ o) (hhi : o ≤ hi) (hK : k ≤ K)
    (low : 0 < lo → excluded ≤ f (lo-1)) (high : hi < K → excluded ≤ f (hi+1))
    (outside : k < lo ∨ hi < k) : excluded ≤ f k := by
  rcases outside with hk | hk
  · exact (low (by omega)).trans (hl k (lo-1) (by omega) (by omega))
  · exact (high (by omega)).trans (hr (hi+1) k (by omega) (by omega))
end HCNEnvelope
end

section
namespace HCNStructure
theorem primorialByIndex_succ (k : ℕ) :
    primorialByIndex (k+1) = primorialByIndex k * primeAt k := by
  simp [primorialByIndex, primes, List.range_succ]
theorem primorialByIndex_pos (k : ℕ) : 0 < primorialByIndex k := by
  induction k with
  | zero => decide
  | succ k ih => rw [primorialByIndex_succ]; exact Nat.mul_pos ih (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k).pos
theorem primorialByIndex_dvd {m n : ℕ} (h : m ≤ n) : primorialByIndex m ∣ primorialByIndex n := by
  induction n, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ n hn ih => rw [primorialByIndex_succ]; exact dvd_mul_of_dvd_left ih _
end HCNStructure
namespace HCNEnvelope
/-- Numerator and denominator of the loss after canceling the common prime prefix.
    Both inputs are natural primorial values: first the candidate, then the optimum. -/
def lossPairAt (pn po a b j o n : ℕ) : ℕ × ℕ :=
  if o ≤ n then
    let e := b * (n-o)
    ((pn / po)^a * j^e, (j+1)^e)
  else
    let e := b * (o-n)
    ((j+1)^e, (po / pn)^a * j^e)
def lossBase (D : ℕ) : ℚ := ((D:ℚ)+1)/D
def lowerOK (D w : ℕ) (s : ℕ × ℕ) : Bool := decide (s.2*(D+1)^w ≤ s.1*D^w)
def upperOK (D w : ℕ) (s : ℕ × ℕ) : Bool := decide (s.1*D^w ≤ s.2*(D+1)^w)
theorem lossPairAt_den_pos {P : ℕ → ℕ} (hP : ∀ k, 0 < P k)
    (hdvd : ∀ {x y}, x ≤ y → P x ∣ P y)
    (a b j o n : ℕ) (hj : 0 < j) : 0 < (lossPairAt (P n) (P o) a b j o n).2 := by
  unfold lossPairAt
  split_ifs with h
  · exact pow_pos (by omega) _
  · have hle := Nat.le_of_dvd (hP o) (hdvd (by omega : n ≤ o))
    have hd := Nat.div_pos hle (hP n)
    exact Nat.mul_pos (pow_pos hd _) (pow_pos hj _)
private theorem natQuotientCast {d x : ℕ} (hd : 0 < d) (h : d ∣ x) :
    ((x/d:ℕ):ℚ) = (x:ℚ)/d := by
  rw [eq_div_iff (by exact_mod_cast hd.ne')]
  exact_mod_cast Nat.div_mul_cancel h
theorem columnLoss_eq_pair {P : ℕ → ℕ} (hP : ∀ k, 0 < P k)
    (hdvd : ∀ {x y}, x ≤ y → P x ∣ P y)
    (a b j o n : ℕ) (hj : 0 < j) :
    columnLoss P a b j o n =
    ((lossPairAt (P n) (P o) a b j o n).1 : ℚ) / (lossPairAt (P n) (P o) a b j o n).2 := by
  have hj0 : (j:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  have hj1 : (j:ℚ)+1 ≠ 0 := by positivity
  have hx : increment j ≠ 0 := (increment_pos j hj).ne'
  have hn0 : (P n:ℚ) ≠ 0 := by exact_mod_cast (hP n).ne'
  have ho0 : (P o:ℚ) ≠ 0 := by exact_mod_cast (hP o).ne'
  unfold columnLoss loss
  by_cases h : o ≤ n
  · have hrat : increment j ^ o / increment j ^ n = 1 / increment j ^ (n-o) := by
      conv_lhs => rhs; rw [show n=o+(n-o) by omega, pow_add]
      field_simp
    simp only [lossPairAt,if_pos h, Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    rw [hrat,natQuotientCast (hP o) (hdvd h)]
    simp only [increment, div_pow, one_pow, ← pow_mul]
    rw [Nat.mul_comm (n-o) b]
    field_simp
  · have h' : n ≤ o := by omega
    have hrat : increment j ^ o / increment j ^ n = increment j ^ (o-n) := by
      conv_lhs => lhs; rw [show o=n+(o-n) by omega, pow_add]
      field_simp
    simp only [lossPairAt,if_neg h, Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    rw [hrat,natQuotientCast (hP n) (hdvd h')]
    simp only [increment, div_pow, ← pow_mul]
    rw [Nat.mul_comm (o-n) b]
    field_simp
theorem lowerOK_sound {D w : ℕ} {s : ℕ × ℕ} (hD : 0 < D) (hs : 0 < s.2)
    (h : lowerOK D w s = true) : lossBase D ^ w ≤ (s.1:ℚ) / s.2 := by
  have hc := of_decide_eq_true (p:=s.2*(D+1)^w ≤ s.1*D^w) h
  rw [lossBase, div_pow, div_le_div_iff₀ (pow_pos (by exact_mod_cast hD) _) (by exact_mod_cast hs)]
  exact_mod_cast (show (D+1)^w*s.2 ≤ s.1*D^w by simpa [mul_comm] using hc)
theorem upperOK_sound {D w : ℕ} {s : ℕ × ℕ} (hD : 0 < D) (hs : 0 < s.2)
    (h : upperOK D w s = true) : (s.1:ℚ)/s.2 ≤ lossBase D ^ w := by
  have hc := of_decide_eq_true (p:=s.1*D^w ≤ s.2*(D+1)^w) h
  rw [lossBase, div_pow, div_le_div_iff₀ (by exact_mod_cast hs) (pow_pos (by exact_mod_cast hD) _)]
  exact_mod_cast (show s.1*D^w ≤ (D+1)^w*s.2 by simpa [mul_comm] using hc)
def supportLeftOK (q a b j : ℕ) : Bool := decide (q^a*j^b ≤ (j+1)^b)
def supportRightOK (q a b j : ℕ) : Bool := decide ((j+1)^b ≤ q^a*j^b)
theorem supportLeftOK_sound (q a b j : ℕ) (hj : 0 < j) (h : supportLeftOK q a b j = true) :
    (q:ℚ)^a ≤ increment j ^ b := by
  rw [increment,div_pow,le_div_iff₀ (pow_pos (by exact_mod_cast hj) _)]
  exact_mod_cast (of_decide_eq_true (p:=q^a*j^b ≤ (j+1)^b) h)
theorem supportRightOK_sound (q a b j : ℕ) (hj : 0 < j) (h : supportRightOK q a b j = true) :
    increment j ^ b ≤ (q:ℚ)^a := by
  rw [increment,div_pow,div_le_iff₀ (pow_pos (by exact_mod_cast hj) _)]
  exact_mod_cast (of_decide_eq_true (p:=(j+1)^b ≤ q^a*j^b) h)
end HCNEnvelope
end

section
namespace HCNStructure
abbrev tau (n : ℕ) := n.divisors.card
def Record (n : ℕ) : Prop := 0 < n ∧ ∀ k, k < n → 0 < k → tau k < tau n
theorem tau_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) : tau (p^e) = e+1 := by
  simp [tau, Nat.divisors_prime_pow hp]
/-- Adding a prime changes precisely its factor in the divisor-count product. -/
theorem tau_mul {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    tau (n*p) * (n.factorization p+1) = tau n * (n.factorization p+2) := by
  let e := n.factorization p
  let t := n / p^e
  have hdecomp : p^e*t=n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hcop : p.Coprime t := Nat.coprime_ordCompl hp hn.ne'
  have hD : tau n = (e+1)*tau t := by
    calc
      tau n = tau (p^e*t) := congrArg tau hdecomp.symm
      _ = _ := by rw [show tau (p^e*t) = tau (p^e)*tau t from (hcop.pow_left e).card_divisors_mul,
        tau_prime_pow hp]
  have hdc : p^(e+1)*t=n*p := by rw [← hdecomp,pow_succ]; ring
  change tau (n*p) * (e+1) = tau n * (e+2)
  rw [← hdc, show tau (p^(e+1)*t) = tau (p^(e+1))*tau t from (hcop.pow_left _).card_divisors_mul,
    tau_prime_pow hp, hD]
  ring
theorem exponents_antitone {n p q : ℕ} (hn : Record n) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) : n.factorization q ≤ n.factorization p := by
  by_contra! bad
  have hqdiv : q ∣ n := (hq.dvd_iff_one_le_factorization hn.1.ne').mpr (by omega)
  obtain ⟨r,hr⟩ := hqdiv
  have hrpos : 0 < r := by
    by_contra! hz
    have : r=0 := by omega
    have hpos:=hn.1
    simp [hr,this] at hpos
  have hnr : n = r*q := by simpa [mul_comm] using hr
  have efq : n.factorization q = r.factorization q+1 := by
    rw [hnr,Nat.factorization_mul hrpos.ne' hq.ne_zero,Finsupp.add_apply,hq.factorization]; simp
  have efp : n.factorization p = r.factorization p := by
    rw [hnr,Nat.factorization_mul hrpos.ne' hq.ne_zero,Finsupp.add_apply,hq.factorization]; simp [hpq.ne,hpq.ne']
  rw [efq,efp] at bad
  have comp : (r.factorization q+2)*(r.factorization p+1) ≤
      (r.factorization p+2)*(r.factorization q+1) := by nlinarith
  have hsmall := hn.2 (r*p) (by rw [hnr]; exact Nat.mul_lt_mul_of_pos_left hpq hrpos)
    (Nat.mul_pos hrpos hp.pos)
  rw [hnr] at hsmall
  have hlt := Nat.mul_lt_mul_of_pos_right hsmall (show 0<(r.factorization p+1)*(r.factorization q+1) by positivity)
  have e1:=tau_mul hrpos hp
  have e2:=tau_mul hrpos hq
  have hle : tau (r*q)*((r.factorization p+1)*(r.factorization q+1)) ≤
      tau (r*p)*((r.factorization p+1)*(r.factorization q+1)) := by
    calc
      _ = (tau (r*q)*(r.factorization q+1))*(r.factorization p+1) := by ring
      _ = tau r*((r.factorization q+2)*(r.factorization p+1)) := by rw [e2]; ring
      _ ≤ tau r*((r.factorization p+2)*(r.factorization q+1)) := Nat.mul_le_mul_left _ comp
      _ = _ := by rw [← Nat.mul_assoc, ← e1]; ring
  exact (not_le_of_gt hlt) hle
end HCNStructure
end

section
namespace HCNStructure
/-- An out-of-range column is empty. -/
def widthAt (ws : List ℕ) (j : ℕ) : ℕ := ws[j]?.getD 0
def columnMass (P : ℕ → ℕ) (ws : List ℕ) : ℕ :=
  ∏ j ∈ Finset.range ws.length, P (widthAt ws j)
def columnTau (ws : List ℕ) : ℕ :=
  ∏ j ∈ Finset.range ws.length, (j+2) ^ (widthAt ws j-widthAt ws (j+1))
def allowedWidth (limit : ℕ) (ws : List ℕ) : Bool :=
  decide (ws.Pairwise (· ≥ ·)) && ws.all fun v => decide (v ≤ limit)
def negativeOK (P : ℕ → ℕ) (limit : ℕ) (child witness : List ℕ) : Bool :=
  allowedWidth limit child && allowedWidth limit witness &&
    decide (columnMass P witness < columnMass P child) &&
    decide (columnTau child ≤ columnTau witness)
/-- Signed changes describe a possible dominator, which the check above verifies
without assuming anything about how the changes were found. -/
def changeWidths (ws : List ℕ) (ds : List (ℕ × ℤ)) : List ℕ :=
  ds.foldl (fun acc d => acc.modify d.1 fun w => (↑w + d.2).toNat) ws
/-- A base-1024 packed list of column changes; all generated templates have
at most 13 changes. Resource bounds on this decoder affect completeness only. -/
def changePacked (ws : List ℕ) (code : ℕ) : List ℕ :=
  (List.range 13).foldl (fun s _ =>
    if s.2 = 0 then s else
      let d := s.2 % 1024 - 1
      (s.1.modify (d/32) (fun w => ((w:ℤ) + (d%32:ℕ) - 16).toNat), s.2/1024))
    (ws,code) |>.1
end HCNStructure
end

section
namespace HCNStructure
noncomputable section
theorem weight_pos (ps es : List ℕ) (h : ∀ p ∈ ps, 0 < p) : 0 < weight ps es := by
  induction ps generalizing es with
  | nil => simp [weight]
  | cons p ps ih =>
    cases es with
    | nil => simp [weight]
    | cons e es =>
      exact Nat.mul_pos (pow_pos (h p List.mem_cons_self) e)
        (ih es fun q hq => h q (List.mem_cons_of_mem p hq))
private theorem coprime_weight {p : ℕ} (hp : p.Prime) (ps es : List ℕ)
    (h : ∀ q ∈ ps, q.Prime ∧ p ≠ q) : p.Coprime (weight ps es) := by
  induction ps generalizing es with
  | nil => simp [weight]
  | cons q qs ih =>
    cases es with
    | nil => simp [weight]
    | cons e es =>
      obtain ⟨hq,hn⟩ := h q List.mem_cons_self
      exact Nat.coprime_mul_iff_right.2 ⟨((Nat.coprime_primes hp hq).2 hn).pow_right _,
        ih es fun r hr => h r (List.mem_cons_of_mem q hr)⟩
theorem tau_weight (ps es : List ℕ) (hd : ps.Nodup) (hp : ∀ p ∈ ps, p.Prime)
    (hl : ps.length=es.length) : tau (weight ps es) = count es := by
  induction ps generalizing es with
  | nil => cases es <;> simp_all [weight,count,tau]
  | cons p ps ih =>
    cases es with
    | nil => simp at hl
    | cons e es =>
      have hpt := hp p List.mem_cons_self
      obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp hd
      have hrest : ∀ q ∈ ps, q.Prime := fun q hq => hp _ (List.mem_cons_of_mem _ hq)
      have hc := coprime_weight hpt ps es (fun q hq => ⟨hrest _ hq,fun he => hnot (he ▸ hq)⟩)
      change tau (p^e * weight ps es) = (e+1)*count es
      rw [show tau (p^e * weight ps es) = tau (p^e)*tau (weight ps es) from
        (hc.pow_left e).card_divisors_mul,tau_prime_pow hpt,ih es hnd hrest (by simpa using hl)]
private theorem all_prime (s : List ℕ) : ∀ p ∈ s.map primeAt, p.Prime := by
  intro p hp; obtain ⟨i,_,rfl⟩:=List.mem_map.mp hp;exact Nat.prime_nth_prime _
theorem value_pos (es : List ℕ) : 0 < value es :=
  weight_pos _ _ (fun p hp => (all_prime _ _ hp).pos)
theorem tau_value (es : List ℕ) : tau (value es) = count es := by
  exact tau_weight _ _ (List.nodup_range.map (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective)
    (all_prime _ ) (by simp [primes])
/-- Natural-indexed exponent with zero outside the support. -/
def exponent (es : List ℕ) (i : ℕ) : ℕ := (es[i]?).getD 0
def valueFrom (a : ℕ) (es : List ℕ) : ℕ :=
  weight ((List.range' a es.length).map primeAt) es
theorem valueFrom_zero (es : List ℕ) : valueFrom 0 es = value es := by
  simp [valueFrom,value,primes,List.range_eq_range']
theorem valueFrom_cons (a e : ℕ) (es : List ℕ) :
    valueFrom a (e::es) = primeAt a ^ e * valueFrom (a+1) es := by
  simp [valueFrom,weight,List.range'_succ]
private theorem vpos (a : ℕ) (es : List ℕ) : 0 < valueFrom a es :=
  weight_pos _ _ (fun p hp => (all_prime _ _ hp).pos)
private theorem factor_below {a i : ℕ} (h : i<a) (es : List ℕ) :
    (valueFrom a es).factorization (primeAt i) = 0 := by
  have pi : (primeAt i).Prime := Nat.prime_nth_prime _
  have cop : (primeAt i).Coprime (valueFrom a es) := by
    apply coprime_weight pi
    intro q hq
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hq
    obtain ⟨off,_,hoff⟩:=List.mem_range'.mp hj
    have hle : a ≤ j := by omega
    exact ⟨Nat.prime_nth_prime _, ((Nat.nth_strictMono Nat.infinite_setOfPred_prime) (h.trans_le hle)).ne⟩
  exact Nat.factorization_eq_zero_of_not_dvd (pi.coprime_iff_not_dvd.mp cop)
theorem factor_valueFrom (a i : ℕ) (es : List ℕ) :
    (valueFrom a es).factorization (primeAt (a+i))=exponent es i := by
  induction es generalizing a i with
  | nil => simp [valueFrom,weight,exponent]
  | cons e es ih =>
    have hp : (primeAt a).Prime := Nat.prime_nth_prime _
    rw [valueFrom_cons,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (vpos _ _).ne',
      Finsupp.add_apply,hp.factorization_pow]
    cases i with
    | zero => simp [exponent,factor_below (Nat.lt_succ_self a) es]
    | succ i =>
      have hn : primeAt a ≠ primeAt (a+(i+1)) :=
        ((Nat.nth_strictMono Nat.infinite_setOfPred_prime) (show a<a+(i+1) by omega)).ne
      rw [show a+(i+1)=(a+1)+i by omega] at hn ⊢
      simp [exponent,Finsupp.single_apply,hn,Ne.symm hn,ih]
theorem factor_value (es : List ℕ) (i : ℕ) :
    (value es).factorization (primeAt i)=exponent es i := by
  simpa [valueFrom_zero] using factor_valueFrom 0 i es
def raise : ℕ → List ℕ → List ℕ
  | 0, [] => [1]
  | 0, e::es => (e+1)::es
  | _+1, [] => []
  | i+1, e::es => e::raise i es
theorem valueFrom_raise (a i : ℕ) (es : List ℕ) (h : i ≤ es.length) :
    valueFrom a (raise i es) = valueFrom a es * primeAt (a+i) := by
  induction es generalizing i a with
  | nil =>
    have : i=0 := by simpa using h
    subst i; simp [raise,valueFrom_cons,valueFrom,weight]
  | cons e es ih =>
    cases i with
    | zero => simp [raise,valueFrom_cons,pow_succ]; ring
    | succ i =>
      simp only [raise,valueFrom_cons]
      rw [ih (a+1) i (by simpa using h),show a+(i+1)=(a+1)+i by omega]
      ring
theorem value_raise (es : List ℕ) {i : ℕ} (hi : i ≤ es.length) :
    value (raise i es) = value es * primeAt i := by
  simpa [valueFrom_zero] using valueFrom_raise 0 i es hi
theorem child_not_record {es child witness : List ℕ}
    (heq : value child = value es) (hlt : value witness < value es)
    (hcount : count child ≤ count witness) : ¬ Record (value es) := by
  intro h
  have hh:=h.2 _ hlt (value_pos witness)
  rw [tau_value,←heq,tau_value] at hh
  omega
end
end HCNStructure
end

section
namespace HCNEnvelope
open HCNStructure
/-- All primes strictly below the bound, in increasing order. -/
def primesBelow (N : ℕ) : List ℕ := (List.range N).filter (fun p => decide p.Prime)
/-- Connect the executable prime prefix to the registered `nth`-prime definition.
    This is the count/index argument also used in the A114785 R1.H1 prime checker. -/
theorem primesBelow_eq (N : ℕ) : primesBelow N = primes (Nat.count Nat.Prime N) := by
  induction N with
  | zero => simp [primesBelow,primes]
  | succ N ih =>
    by_cases h : N.Prime
    · have hh : primeAt (Nat.count Nat.Prime N) = N := Nat.nth_count h
      simpa [primesBelow, primes, List.range_succ, Nat.count_succ, h, hh,primeAt, Nat.nth_count] using
        congrArg (fun xs : List ℕ => xs ++ [N]) ih
    · simpa [primesBelow, primes, List.range_succ, Nat.count_succ, h] using ih
/-- The tables used by all records, given as functions so that each can use a lookup that is fast in the kernel.
Entry 0 of the primorial table is 1. -/
structure PrimeTable where
  size : ℕ
  prime : ℕ → ℕ
  primorial : ℕ → ℕ
/-- On its whole range the table agrees with the mathematical definitions. -/
structure PrimeTable.Valid (t : PrimeTable) : Prop where
  primes : ∀ i < t.size, t.prime i = primeAt i
  primorials : ∀ i ≤ t.size, t.primorial i = primorialByIndex i
theorem PrimeTable.prime_eq {t : PrimeTable} {i : ℕ} (h : t.Valid)
    (hi : i < t.size) : t.prime i = primeAt i := h.primes i hi
theorem PrimeTable.primorial_eq {t : PrimeTable} {i : ℕ} (h : t.Valid)
    (hi : i ≤ t.size) : t.primorial i = primorialByIndex i := h.primorials i hi
/-- Pointwise kernel checks that use only the supplied finite arrays and natural powers. -/
def PrimeTable.pair (t : PrimeTable) (a b j o n : ℕ) : ℕ × ℕ :=
  lossPairAt (t.primorial n) (t.primorial o) a b j o n
theorem PrimeTable.loss_eq {t : PrimeTable} (h : t.Valid) (a b j o n : ℕ)
    (hj : 0 < j) (ho : o ≤ t.size) (hn : n ≤ t.size) :
    columnLoss primorialByIndex a b j o n =
      ((t.pair a b j o n).1:ℚ) / (t.pair a b j o n).2 := by
  simpa only [PrimeTable.pair,t.primorial_eq h ho,t.primorial_eq h hn] using
    columnLoss_eq_pair primorialByIndex_pos (fun h => primorialByIndex_dvd h) a b j o n hj
theorem PrimeTable.den_pos {t : PrimeTable} (h : t.Valid) (a b j o n : ℕ)
    (hj : 0 < j) (ho : o ≤ t.size) (hn : n ≤ t.size) : 0 < (t.pair a b j o n).2 := by
  simpa only [PrimeTable.pair,t.primorial_eq h ho,t.primorial_eq h hn] using
    lossPairAt_den_pos primorialByIndex_pos (fun h => primorialByIndex_dvd h) a b j o n hj
theorem PrimeTable.lower {t : PrimeTable} {D w a b j o n : ℕ} (h : t.Valid)
    (hD : 0 < D) (hj : 0 < j) (ho : o ≤ t.size) (hn : n ≤ t.size)
    (hc : lowerOK D w (t.pair a b j o n) = true) :
    lossBase D ^ w ≤ columnLoss primorialByIndex a b j o n := by
  rw [t.loss_eq h a b j o n hj ho hn]
  exact lowerOK_sound hD (t.den_pos h a b j o n hj ho hn) hc
theorem PrimeTable.upper {t : PrimeTable} {D w a b j o n : ℕ} (h : t.Valid)
    (hD : 0 < D) (hj : 0 < j) (ho : o ≤ t.size) (hn : n ≤ t.size)
    (hc : upperOK D w (t.pair a b j o n) = true) :
    columnLoss primorialByIndex a b j o n ≤ lossBase D ^ w := by
  rw [t.loss_eq h a b j o n hj ho hn]
  exact upperOK_sound hD (t.den_pos h a b j o n hj ho hn) hc
end HCNEnvelope
end

section
namespace HCNStructure
open HCNEnvelope
private lemma firstHeight (ws : List ℕ) : (fromColumns ws).headD 0 ≤ ws.length := by
  generalize h : fromColumns ws = es
  cases es with
  | nil => simp
  | cons e es =>
    apply fromColumns_height ws e
    rw [h]; simp
theorem value_fromColumns (ws : List ℕ) (hm : ws.Pairwise (· ≥ ·)) :
    value (fromColumns ws) = columnMass primorialByIndex ws := by
  rw [value_columns _ ws.length (fromColumns_valid _) (firstHeight _)]
  simp only [columnMass,widthAt,fromColumns_col ws hm]
theorem count_fromColumns (ws : List ℕ) (hm : ws.Pairwise (· ≥ ·)) :
    count (fromColumns ws) = columnTau ws := by
  rw [count_runs _ ws.length (fromColumns_valid _) (firstHeight _)]
  apply Finset.prod_congr rfl
  intro j _
  rw [fromColumns_col ws hm j, fromColumns_col ws hm (j+1)]
  rfl
theorem columnMass_table {t : PrimeTable} (ht : t.Valid)
    {ws : List ℕ} (hb : ∀ w ∈ ws, w ≤ t.size) :
    columnMass t.primorial ws = columnMass primorialByIndex ws := by
  apply Finset.prod_congr rfl
  intro j hj
  have h := Finset.mem_range.mp hj
  apply t.primorial_eq ht
  rw [widthAt,List.getElem?_eq_getElem h]; exact hb _ (List.getElem_mem ..)
private lemma allowed_iff (ws : List ℕ) (B : ℕ) :
    allowedWidth B ws = true ↔ ws.Pairwise (· ≥ ·) ∧ ∀ w ∈ ws, w ≤ B := by
  simp [allowedWidth]
/-- The competitor need not be a record. A single smaller integer with enough
divisors excludes the candidate. Every numerical comparison is rechecked. -/
theorem negative_sound {t : PrimeTable} (ht : t.Valid)
    {child witness : List ℕ} (h : negativeOK t.primorial t.size child witness = true) :
    ¬ Record (value (fromColumns child)) := by
  simp only [negativeOK, Bool.and_eq_true_iff,decide_eq_true_eq,allowed_iff] at h
  obtain ⟨⟨⟨⟨hc,bc⟩,⟨hw,bw⟩⟩,hl⟩,hd⟩:=h
  rw [columnMass_table ht bw, columnMass_table ht bc,
      ←value_fromColumns witness hw, ←value_fromColumns child hc] at hl
  rw [←count_fromColumns child hc, ←count_fromColumns witness hw] at hd
  exact child_not_record rfl hl hd
theorem mass_add_cell (ws : List ℕ) {l : ℕ} (hl : l < ws.length) :
    columnMass primorialByIndex (ws.modify l Nat.succ) =
      columnMass primorialByIndex ws * primeAt (widthAt ws l) := by
  unfold columnMass
  simp only [List.length_modify]
  calc
    _ = ∏ j ∈ Finset.range ws.length, (primorialByIndex (widthAt ws j) *
        (if l = j then primeAt (widthAt ws l) else 1)) := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases eq : l = j
      · subst j
        simp [widthAt,List.getElem?_modify,hl, primorialByIndex_succ]
      · simp [widthAt, List.getElem?_modify, ne_comm, eq]
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      simp [hl]
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope Finset
def primeRun (p : ℕ → ℕ) (a b : ℕ) : ℕ :=
  ∏ i ∈ range (b-a), p (a+i)
private theorem extend_product (p P : ℕ → ℕ) (hP : ∀ n, P (n+1) = P n * p n)
    (a b : ℕ) : P a * primeRun p a b = P (max a b) := by
  by_cases h : a ≤ b
  · rw [max_eq_right h,primeRun]
    induction b,h using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Nat.succ_sub hk, Finset.prod_range_succ, ←Nat.mul_assoc, ih,
          Nat.add_sub_of_le hk, hP]
  · simp [primeRun, Nat.sub_eq_zero_of_le (by omega : b ≤ a), max_eq_left (by omega : b ≤ a)]
def columnIncrease (p : ℕ → ℕ) (xs ys : List ℕ) : ℕ :=
  ∏ j ∈ range xs.length, primeRun p (widthAt xs j) (widthAt ys j)
private theorem cross_mass (xs ys : List ℕ) (he : xs.length=ys.length) :
    columnMass primorialByIndex xs * columnIncrease primeAt xs ys =
      columnMass primorialByIndex ys * columnIncrease primeAt ys xs := by
  unfold columnMass columnIncrease
  simp only [←he, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [extend_product primeAt primorialByIndex primorialByIndex_succ,
      extend_product primeAt primorialByIndex primorialByIndex_succ, max_comm]
private theorem run_from_table {t : PrimeTable} (ht : t.Valid)
    (a b : ℕ) (hb : b ≤ t.size) : primeRun t.prime a b = primeRun primeAt a b := by
  apply Finset.prod_congr rfl
  intro k hk
  have h := mem_range.mp hk
  exact t.prime_eq ht (by omega)
private theorem increase_from_table {t : PrimeTable} (ht : t.Valid)
    (xs ys : List ℕ) (hb : ∀ y ∈ ys, y ≤ t.size) :
    columnIncrease t.prime xs ys = columnIncrease primeAt xs ys := by
  apply Finset.prod_congr rfl
  intro j _
  apply run_from_table ht
  by_cases h : j < ys.length
  · simpa [widthAt,h] using hb _ (List.getElem_mem h)
  · simp [widthAt,List.getElem?_eq_none (by omega : ys.length ≤ j)]
/-- Cancel common prime factors before the kernel compares the two candidate sizes. -/
def smallNegative (t : PrimeTable) (child witness : List ℕ) : Bool :=
  allowedWidth t.size child && allowedWidth t.size witness &&
  decide (child.length = witness.length) &&
  decide (columnIncrease t.prime child witness < columnIncrease t.prime witness child) &&
  decide (columnTau child ≤ columnTau witness)
theorem smallNegative_sound {t : PrimeTable} (ht : t.Valid)
    {child witness : List ℕ} (h : smallNegative t child witness = true) :
    negativeOK t.primorial t.size child witness = true := by
  simp only [smallNegative,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ac,aw⟩,len⟩,cmp⟩,tc⟩:=h
  have bc : ∀ w ∈ child, w ≤ t.size := by simpa [allowedWidth] using (Bool.and_eq_true_iff.mp ac).2
  have bw : ∀ w ∈ witness, w ≤ t.size := by simpa [allowedWidth] using (Bool.and_eq_true_iff.mp aw).2
  rw [increase_from_table ht _ _ bw, increase_from_table ht _ _ bc] at cmp
  have full := cross_mass child witness len
  have pos : 0 < columnMass primorialByIndex child :=
    Finset.prod_pos (fun i _ => primorialByIndex_pos _)
  have mass : columnMass primorialByIndex witness < columnMass primorialByIndex child := by
    by_contra! hle
    have contra := calc
      columnMass primorialByIndex child * columnIncrease primeAt child witness <
        columnMass primorialByIndex child * columnIncrease primeAt witness child :=
          Nat.mul_lt_mul_of_pos_left cmp pos
      _ ≤ columnMass primorialByIndex witness * columnIncrease primeAt witness child :=
          Nat.mul_le_mul_right _ hle
    omega
  simpa [negativeOK,ac,aw,tc,columnMass_table ht bc,columnMass_table ht bw] using mass
end HCNStructure
end

section
namespace HCNEnvelope
/-- 102!, written out. One gcd with it tests a number against every prime below 103. -/
def sieveModulus : ℕ := 961446671503512660926865558697259548455355905059659464369444714048531715130254590603314961882364451384985595980362059157503710042865532928000000000000000000000000
theorem sieveModulus_eq : sieveModulus = Nat.factorial 102 := by decide +kernel
/-- From 103 up to 103^2, being prime is the same as having no common factor with 102!. -/
theorem gcd_sieve_iff {n : ℕ} (hl : 103 ≤ n) (hu : n < 103^2) :
    Nat.gcd n sieveModulus = 1 ↔ n.Prime := by
  rw [sieveModulus_eq]
  constructor
  · intro h
    by_contra hn
    have hq := Nat.minFac_prime (by omega : n ≠ 1)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hn
    have hlt : n.minFac ≤ 102 := by
      by_contra! hh
      have := Nat.pow_le_pow_left (show 103 ≤ n.minFac by omega) 2
      omega
    have hd : n.minFac ∣ Nat.gcd n (Nat.factorial 102) :=
      Nat.dvd_gcd (Nat.minFac_dvd n) (hq.dvd_factorial.mpr hlt)
    rw [h] at hd
    exact hq.one_lt.ne' (Nat.dvd_one.mp hd)
  · intro h
    exact h.coprime_iff_not_dvd.mpr (fun hd => by have := h.dvd_factorial.mp hd; omega)
/-- Walk up from `n`. The next listed prime must appear exactly at the numbers that pass the gcd test. -/
def coprimeScan : ℕ → ℕ → List ℕ → Bool
  | 0, _, ps => ps.isEmpty
  | k+1, n, ps =>
    match Nat.beq (Nat.gcd n sieveModulus) 1, ps with
    | false, ps => coprimeScan k (n+1) ps
    | true, [] => false
    | true, p :: t => Nat.beq p n && coprimeScan k (n+1) t
theorem coprimeScan_sound (k n : ℕ) (ps : List ℕ) (h : coprimeScan k n ps = true) :
    (List.range' n k).filter (fun m => decide (Nat.gcd m sieveModulus = 1)) = ps := by
  induction k generalizing n ps with
  | zero =>
    have hp : ps = [] := List.isEmpty_iff.mp h
    subst hp; rfl
  | succ k ih =>
    rw [List.range'_succ]
    rcases hb : Nat.beq (Nat.gcd n sieveModulus) 1 with _ | _
    · have hne : ¬ Nat.gcd n sieveModulus = 1 := Nat.ne_of_beq_eq_false hb
      rw [List.filter_cons_of_neg (by simpa using hne)]
      exact ih _ _ (by simpa [coprimeScan,hb] using h)
    · have he : Nat.gcd n sieveModulus = 1 := Nat.eq_of_beq_eq_true hb
      rw [List.filter_cons_of_pos (by simpa using he)]
      cases ps with
      | nil => simp [coprimeScan,hb] at h
      | cons p t =>
        simp only [coprimeScan,hb,Bool.and_eq_true] at h
        rw [ih _ _ h.2,Nat.eq_of_beq_eq_true h.1]
/-- The primes below 103 are read off directly and the rest come from the gcd walk. -/
theorem primesBelow_split (k : ℕ) (hk : 103+k ≤ 103^2) (small large : List ℕ)
    (hs : primesBelow 103 = small) (hl : coprimeScan k 103 large = true) :
    primesBelow (103+k) = small ++ large := by
  rw [← hs,← coprimeScan_sound k 103 large hl]
  unfold primesBelow
  rw [List.range_eq_range',← List.range'_append_1 (s:=0) (m:=103) (n:=k),List.filter_append,← List.range_eq_range']
  congr 1
  simp only [Nat.zero_add]
  apply List.filter_congr
  intro m hm
  obtain ⟨h1,h2⟩ := List.mem_range'_1.mp hm
  exact Bool.eq_iff_iff.mpr (by simpa using (gcd_sieve_iff h1 (by omega)).symm)
end HCNEnvelope
end

section
namespace HCNEnvelope
/- The first 1275 primes. Their agreement with the full list below 10428 is kernel checked. -/
open HCNStructure
/-- The leaves of a lookup tree from left to right. -/
def treeLeaves : Lean.RArray ℕ → List ℕ
  | .leaf x => [x]
  | .branch _ l r => treeLeaves l ++ treeLeaves r
/-- Every split sits where the right half starts. -/
def treeOK : Lean.RArray ℕ → ℕ → Bool
  | .leaf _, _ => true
  | .branch p l r, lo => Nat.beq p (lo + l.size) && (treeOK l lo && treeOK r p)
theorem treeLeaves_length (t : Lean.RArray ℕ) : (treeLeaves t).length = t.size := by
  induction t with
  | leaf x => rfl
  | branch p l r hl hr => simp [treeLeaves, Lean.RArray.size, hl, hr]
theorem tree_get (t : Lean.RArray ℕ) (lo : ℕ) (h : treeOK t lo = true) (i : ℕ) (hi : i < t.size) :
    t.get (lo+i) = (treeLeaves t)[i]?.getD 0 := by
  induction t generalizing lo i with
  | leaf x =>
    have h0 : i = 0 := by simpa [Lean.RArray.size] using hi
    subst h0; rfl
  | branch p l r hl hr =>
    simp only [treeOK, Bool.and_eq_true] at h
    obtain ⟨hp, h1, h2⟩ := h
    have hp : p = lo + l.size := Nat.eq_of_beq_eq_true hp
    have hs : i < l.size + r.size := hi
    by_cases hc : i < l.size
    · have hb : Nat.ble p (lo+i) = false := by
        rw [← Bool.not_eq_true, Nat.ble_eq]; omega
      have e : (Lean.RArray.branch p l r).get (lo+i) = l.get (lo+i) := by
        change Bool.rec (motive := fun _ => ℕ) (l.get (lo+i)) (r.get (lo+i)) (Nat.ble p (lo+i)) = _
        rw [hb]
      rw [e, hl lo h1 i hc, treeLeaves, List.getElem?_append_left (by rw [treeLeaves_length]; exact hc)]
    · have hb : Nat.ble p (lo+i) = true := by rw [Nat.ble_eq]; omega
      have e : (Lean.RArray.branch p l r).get (lo+i) = r.get (lo+i) := by
        change Bool.rec (motive := fun _ => ℕ) (l.get (lo+i)) (r.get (lo+i)) (Nat.ble p (lo+i)) = _
        rw [hb]
      have ei : lo + i = p + (i - l.size) := by omega
      rw [e, ei, hr p h2 (i - l.size) (by omega), treeLeaves,
        List.getElem?_append_right (by rw [treeLeaves_length]; omega), treeLeaves_length]
noncomputable def treeProd (t : Lean.RArray ℕ) : ℕ :=
  Lean.RArray.rec (motive := fun _ => ℕ) (fun x => x) (fun _ _ _ l r => Nat.mul l r) t
theorem treeProd_eq (t : Lean.RArray ℕ) : treeProd t = (treeLeaves t).prod := by
  induction t with
  | leaf x => simp [treeLeaves, treeProd]
  | branch p l r hl hr =>
    change treeProd l * treeProd r = _
    rw [hl, hr, treeLeaves, List.prod_append]
/-- The product of the leaves before position `n`, when `n` lies past the first leaf. -/
noncomputable def treePrefix (t : Lean.RArray ℕ) (n : ℕ) : ℕ :=
  Lean.RArray.rec (motive := fun _ => ℕ) (fun x => x) (fun p l _ a b =>
    Bool.rec (motive := fun _ => ℕ) (Nat.mul (treeProd l) b) a (Nat.ble n p)) t
theorem tree_prefix (t : Lean.RArray ℕ) (lo : ℕ) (h : treeOK t lo = true) (i : ℕ) (h0 : 0 < i)
    (hi : i ≤ t.size) : treePrefix t (lo+i) = ((treeLeaves t).take i).prod := by
  induction t generalizing lo i with
  | leaf x =>
    have h1 : i = 1 := by have : i ≤ 1 := hi; omega
    subst h1; simp [treeLeaves, treePrefix]
  | branch p l r hl hr =>
    simp only [treeOK, Bool.and_eq_true] at h
    obtain ⟨hp, h1, h2⟩ := h
    have hp : p = lo + l.size := Nat.eq_of_beq_eq_true hp
    have hs : i ≤ l.size + r.size := hi
    by_cases hc : i ≤ l.size
    · have hb : Nat.ble (lo+i) p = true := by rw [Nat.ble_eq]; omega
      have e : treePrefix (.branch p l r) (lo+i) = treePrefix l (lo+i) := by
        change Bool.rec (motive := fun _ => ℕ) (treeProd l * treePrefix r (lo+i)) (treePrefix l (lo+i)) (Nat.ble (lo+i) p) = _
        rw [hb]
      rw [e, hl lo h1 i h0 hc, treeLeaves, List.take_append_of_le_length (by rw [treeLeaves_length]; exact hc)]
    · have hb : Nat.ble (lo+i) p = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; omega
      have e : treePrefix (.branch p l r) (lo+i) = treeProd l * treePrefix r (lo+i) := by
        change Bool.rec (motive := fun _ => ℕ) (treeProd l * treePrefix r (lo+i)) (treePrefix l (lo+i)) (Nat.ble (lo+i) p) = _
        rw [hb]
      have ei : lo + i = p + (i - l.size) := by omega
      rw [e, ei, hr p h2 (i - l.size) (by omega) (by omega), treeProd_eq, treeLeaves, List.take_append,
        (List.take_of_length_le (by rw [treeLeaves_length]; omega) : (treeLeaves l).take i = treeLeaves l),
        List.prod_append, treeLeaves_length]
set_option maxRecDepth 65536 in
open Lean.RArray in
/-- The 1275 primes below 10428, stored for lookup by bisection. -/
def primeTree : Lean.RArray ℕ :=
  branch 638 (branch 319 (branch 160 (branch 80 (branch 40 (branch 20 (branch 10 (branch 5 (branch 3 (branch 2 (branch
  1 (leaf 2) (leaf 3)) (leaf 5)) (branch 4 (leaf 7) (leaf 11))) (branch 8 (branch 7 (branch 6 (leaf 13) (leaf 17))
  (leaf 19)) (branch 9 (leaf 23) (leaf 29)))) (branch 15 (branch 13 (branch 12 (branch 11 (leaf 31) (leaf 37)) (leaf
  41)) (branch 14 (leaf 43) (leaf 47))) (branch 18 (branch 17 (branch 16 (leaf 53) (leaf 59)) (leaf 61)) (branch 19
  (leaf 67) (leaf 71))))) (branch 30 (branch 25 (branch 23 (branch 22 (branch 21 (leaf 73) (leaf 79)) (leaf 83))
  (branch 24 (leaf 89) (leaf 97))) (branch 28 (branch 27 (branch 26 (leaf 101) (leaf 103)) (leaf 107)) (branch 29
  (leaf 109) (leaf 113)))) (branch 35 (branch 33 (branch 32 (branch 31 (leaf 127) (leaf 131)) (leaf 137)) (branch 34
  (leaf 139) (leaf 149))) (branch 38 (branch 37 (branch 36 (leaf 151) (leaf 157)) (leaf 163)) (branch 39 (leaf 167)
  (leaf 173)))))) (branch 60 (branch 50 (branch 45 (branch 43 (branch 42 (branch 41 (leaf 179) (leaf 181)) (leaf 191))
  (branch 44 (leaf 193) (leaf 197))) (branch 48 (branch 47 (branch 46 (leaf 199) (leaf 211)) (leaf 223)) (branch 49
  (leaf 227) (leaf 229)))) (branch 55 (branch 53 (branch 52 (branch 51 (leaf 233) (leaf 239)) (leaf 241)) (branch 54
  (leaf 251) (leaf 257))) (branch 58 (branch 57 (branch 56 (leaf 263) (leaf 269)) (leaf 271)) (branch 59 (leaf 277)
  (leaf 281))))) (branch 70 (branch 65 (branch 63 (branch 62 (branch 61 (leaf 283) (leaf 293)) (leaf 307)) (branch 64
  (leaf 311) (leaf 313))) (branch 68 (branch 67 (branch 66 (leaf 317) (leaf 331)) (leaf 337)) (branch 69 (leaf 347)
  (leaf 349)))) (branch 75 (branch 73 (branch 72 (branch 71 (leaf 353) (leaf 359)) (leaf 367)) (branch 74 (leaf 373)
  (leaf 379))) (branch 78 (branch 77 (branch 76 (leaf 383) (leaf 389)) (leaf 397)) (branch 79 (leaf 401) (leaf
  409))))))) (branch 120 (branch 100 (branch 90 (branch 85 (branch 83 (branch 82 (branch 81 (leaf 419) (leaf 421))
  (leaf 431)) (branch 84 (leaf 433) (leaf 439))) (branch 88 (branch 87 (branch 86 (leaf 443) (leaf 449)) (leaf 457))
  (branch 89 (leaf 461) (leaf 463)))) (branch 95 (branch 93 (branch 92 (branch 91 (leaf 467) (leaf 479)) (leaf 487))
  (branch 94 (leaf 491) (leaf 499))) (branch 98 (branch 97 (branch 96 (leaf 503) (leaf 509)) (leaf 521)) (branch 99
  (leaf 523) (leaf 541))))) (branch 110 (branch 105 (branch 103 (branch 102 (branch 101 (leaf 547) (leaf 557)) (leaf
  563)) (branch 104 (leaf 569) (leaf 571))) (branch 108 (branch 107 (branch 106 (leaf 577) (leaf 587)) (leaf 593))
  (branch 109 (leaf 599) (leaf 601)))) (branch 115 (branch 113 (branch 112 (branch 111 (leaf 607) (leaf 613)) (leaf
  617)) (branch 114 (leaf 619) (leaf 631))) (branch 118 (branch 117 (branch 116 (leaf 641) (leaf 643)) (leaf 647))
  (branch 119 (leaf 653) (leaf 659)))))) (branch 140 (branch 130 (branch 125 (branch 123 (branch 122 (branch 121 (leaf
  661) (leaf 673)) (leaf 677)) (branch 124 (leaf 683) (leaf 691))) (branch 128 (branch 127 (branch 126 (leaf 701)
  (leaf 709)) (leaf 719)) (branch 129 (leaf 727) (leaf 733)))) (branch 135 (branch 133 (branch 132 (branch 131 (leaf
  739) (leaf 743)) (leaf 751)) (branch 134 (leaf 757) (leaf 761))) (branch 138 (branch 137 (branch 136 (leaf 769)
  (leaf 773)) (leaf 787)) (branch 139 (leaf 797) (leaf 809))))) (branch 150 (branch 145 (branch 143 (branch 142
  (branch 141 (leaf 811) (leaf 821)) (leaf 823)) (branch 144 (leaf 827) (leaf 829))) (branch 148 (branch 147 (branch
  146 (leaf 839) (leaf 853)) (leaf 857)) (branch 149 (leaf 859) (leaf 863)))) (branch 155 (branch 153 (branch 152
  (branch 151 (leaf 877) (leaf 881)) (leaf 883)) (branch 154 (leaf 887) (leaf 907))) (branch 158 (branch 157 (branch
  156 (leaf 911) (leaf 919)) (leaf 929)) (branch 159 (leaf 937) (leaf 941)))))))) (branch 240 (branch 200 (branch 180
  (branch 170 (branch 165 (branch 163 (branch 162 (branch 161 (leaf 947) (leaf 953)) (leaf 967)) (branch 164 (leaf
  971) (leaf 977))) (branch 168 (branch 167 (branch 166 (leaf 983) (leaf 991)) (leaf 997)) (branch 169 (leaf 1009)
  (leaf 1013)))) (branch 175 (branch 173 (branch 172 (branch 171 (leaf 1019) (leaf 1021)) (leaf 1031)) (branch 174
  (leaf 1033) (leaf 1039))) (branch 178 (branch 177 (branch 176 (leaf 1049) (leaf 1051)) (leaf 1061)) (branch 179
  (leaf 1063) (leaf 1069))))) (branch 190 (branch 185 (branch 183 (branch 182 (branch 181 (leaf 1087) (leaf 1091))
  (leaf 1093)) (branch 184 (leaf 1097) (leaf 1103))) (branch 188 (branch 187 (branch 186 (leaf 1109) (leaf 1117))
  (leaf 1123)) (branch 189 (leaf 1129) (leaf 1151)))) (branch 195 (branch 193 (branch 192 (branch 191 (leaf 1153)
  (leaf 1163)) (leaf 1171)) (branch 194 (leaf 1181) (leaf 1187))) (branch 198 (branch 197 (branch 196 (leaf 1193)
  (leaf 1201)) (leaf 1213)) (branch 199 (leaf 1217) (leaf 1223)))))) (branch 220 (branch 210 (branch 205 (branch 203
  (branch 202 (branch 201 (leaf 1229) (leaf 1231)) (leaf 1237)) (branch 204 (leaf 1249) (leaf 1259))) (branch 208
  (branch 207 (branch 206 (leaf 1277) (leaf 1279)) (leaf 1283)) (branch 209 (leaf 1289) (leaf 1291)))) (branch 215
  (branch 213 (branch 212 (branch 211 (leaf 1297) (leaf 1301)) (leaf 1303)) (branch 214 (leaf 1307) (leaf 1319)))
  (branch 218 (branch 217 (branch 216 (leaf 1321) (leaf 1327)) (leaf 1361)) (branch 219 (leaf 1367) (leaf 1373)))))
  (branch 230 (branch 225 (branch 223 (branch 222 (branch 221 (leaf 1381) (leaf 1399)) (leaf 1409)) (branch 224 (leaf
  1423) (leaf 1427))) (branch 228 (branch 227 (branch 226 (leaf 1429) (leaf 1433)) (leaf 1439)) (branch 229 (leaf
  1447) (leaf 1451)))) (branch 235 (branch 233 (branch 232 (branch 231 (leaf 1453) (leaf 1459)) (leaf 1471)) (branch
  234 (leaf 1481) (leaf 1483))) (branch 238 (branch 237 (branch 236 (leaf 1487) (leaf 1489)) (leaf 1493)) (branch 239
  (leaf 1499) (leaf 1511))))))) (branch 280 (branch 260 (branch 250 (branch 245 (branch 243 (branch 242 (branch 241
  (leaf 1523) (leaf 1531)) (leaf 1543)) (branch 244 (leaf 1549) (leaf 1553))) (branch 248 (branch 247 (branch 246
  (leaf 1559) (leaf 1567)) (leaf 1571)) (branch 249 (leaf 1579) (leaf 1583)))) (branch 255 (branch 253 (branch 252
  (branch 251 (leaf 1597) (leaf 1601)) (leaf 1607)) (branch 254 (leaf 1609) (leaf 1613))) (branch 258 (branch 257
  (branch 256 (leaf 1619) (leaf 1621)) (leaf 1627)) (branch 259 (leaf 1637) (leaf 1657))))) (branch 270 (branch 265
  (branch 263 (branch 262 (branch 261 (leaf 1663) (leaf 1667)) (leaf 1669)) (branch 264 (leaf 1693) (leaf 1697)))
  (branch 268 (branch 267 (branch 266 (leaf 1699) (leaf 1709)) (leaf 1721)) (branch 269 (leaf 1723) (leaf 1733))))
  (branch 275 (branch 273 (branch 272 (branch 271 (leaf 1741) (leaf 1747)) (leaf 1753)) (branch 274 (leaf 1759) (leaf
  1777))) (branch 278 (branch 277 (branch 276 (leaf 1783) (leaf 1787)) (leaf 1789)) (branch 279 (leaf 1801) (leaf
  1811)))))) (branch 300 (branch 290 (branch 285 (branch 283 (branch 282 (branch 281 (leaf 1823) (leaf 1831)) (leaf
  1847)) (branch 284 (leaf 1861) (leaf 1867))) (branch 288 (branch 287 (branch 286 (leaf 1871) (leaf 1873)) (leaf
  1877)) (branch 289 (leaf 1879) (leaf 1889)))) (branch 295 (branch 293 (branch 292 (branch 291 (leaf 1901) (leaf
  1907)) (leaf 1913)) (branch 294 (leaf 1931) (leaf 1933))) (branch 298 (branch 297 (branch 296 (leaf 1949) (leaf
  1951)) (leaf 1973)) (branch 299 (leaf 1979) (leaf 1987))))) (branch 310 (branch 305 (branch 303 (branch 302 (branch
  301 (leaf 1993) (leaf 1997)) (leaf 1999)) (branch 304 (leaf 2003) (leaf 2011))) (branch 308 (branch 307 (branch 306
  (leaf 2017) (leaf 2027)) (leaf 2029)) (branch 309 (leaf 2039) (leaf 2053)))) (branch 315 (branch 313 (branch 312
  (branch 311 (leaf 2063) (leaf 2069)) (leaf 2081)) (branch 314 (leaf 2083) (leaf 2087))) (branch 317 (branch 316
  (leaf 2089) (leaf 2099)) (branch 318 (leaf 2111) (leaf 2113))))))))) (branch 479 (branch 399 (branch 359 (branch 339
  (branch 329 (branch 324 (branch 322 (branch 321 (branch 320 (leaf 2129) (leaf 2131)) (leaf 2137)) (branch 323 (leaf
  2141) (leaf 2143))) (branch 327 (branch 326 (branch 325 (leaf 2153) (leaf 2161)) (leaf 2179)) (branch 328 (leaf
  2203) (leaf 2207)))) (branch 334 (branch 332 (branch 331 (branch 330 (leaf 2213) (leaf 2221)) (leaf 2237)) (branch
  333 (leaf 2239) (leaf 2243))) (branch 337 (branch 336 (branch 335 (leaf 2251) (leaf 2267)) (leaf 2269)) (branch 338
  (leaf 2273) (leaf 2281))))) (branch 349 (branch 344 (branch 342 (branch 341 (branch 340 (leaf 2287) (leaf 2293))
  (leaf 2297)) (branch 343 (leaf 2309) (leaf 2311))) (branch 347 (branch 346 (branch 345 (leaf 2333) (leaf 2339))
  (leaf 2341)) (branch 348 (leaf 2347) (leaf 2351)))) (branch 354 (branch 352 (branch 351 (branch 350 (leaf 2357)
  (leaf 2371)) (leaf 2377)) (branch 353 (leaf 2381) (leaf 2383))) (branch 357 (branch 356 (branch 355 (leaf 2389)
  (leaf 2393)) (leaf 2399)) (branch 358 (leaf 2411) (leaf 2417)))))) (branch 379 (branch 369 (branch 364 (branch 362
  (branch 361 (branch 360 (leaf 2423) (leaf 2437)) (leaf 2441)) (branch 363 (leaf 2447) (leaf 2459))) (branch 367
  (branch 366 (branch 365 (leaf 2467) (leaf 2473)) (leaf 2477)) (branch 368 (leaf 2503) (leaf 2521)))) (branch 374
  (branch 372 (branch 371 (branch 370 (leaf 2531) (leaf 2539)) (leaf 2543)) (branch 373 (leaf 2549) (leaf 2551)))
  (branch 377 (branch 376 (branch 375 (leaf 2557) (leaf 2579)) (leaf 2591)) (branch 378 (leaf 2593) (leaf 2609)))))
  (branch 389 (branch 384 (branch 382 (branch 381 (branch 380 (leaf 2617) (leaf 2621)) (leaf 2633)) (branch 383 (leaf
  2647) (leaf 2657))) (branch 387 (branch 386 (branch 385 (leaf 2659) (leaf 2663)) (leaf 2671)) (branch 388 (leaf
  2677) (leaf 2683)))) (branch 394 (branch 392 (branch 391 (branch 390 (leaf 2687) (leaf 2689)) (leaf 2693)) (branch
  393 (leaf 2699) (leaf 2707))) (branch 397 (branch 396 (branch 395 (leaf 2711) (leaf 2713)) (leaf 2719)) (branch 398
  (leaf 2729) (leaf 2731))))))) (branch 439 (branch 419 (branch 409 (branch 404 (branch 402 (branch 401 (branch 400
  (leaf 2741) (leaf 2749)) (leaf 2753)) (branch 403 (leaf 2767) (leaf 2777))) (branch 407 (branch 406 (branch 405
  (leaf 2789) (leaf 2791)) (leaf 2797)) (branch 408 (leaf 2801) (leaf 2803)))) (branch 414 (branch 412 (branch 411
  (branch 410 (leaf 2819) (leaf 2833)) (leaf 2837)) (branch 413 (leaf 2843) (leaf 2851))) (branch 417 (branch 416
  (branch 415 (leaf 2857) (leaf 2861)) (leaf 2879)) (branch 418 (leaf 2887) (leaf 2897))))) (branch 429 (branch 424
  (branch 422 (branch 421 (branch 420 (leaf 2903) (leaf 2909)) (leaf 2917)) (branch 423 (leaf 2927) (leaf 2939)))
  (branch 427 (branch 426 (branch 425 (leaf 2953) (leaf 2957)) (leaf 2963)) (branch 428 (leaf 2969) (leaf 2971))))
  (branch 434 (branch 432 (branch 431 (branch 430 (leaf 2999) (leaf 3001)) (leaf 3011)) (branch 433 (leaf 3019) (leaf
  3023))) (branch 437 (branch 436 (branch 435 (leaf 3037) (leaf 3041)) (leaf 3049)) (branch 438 (leaf 3061) (leaf
  3067)))))) (branch 459 (branch 449 (branch 444 (branch 442 (branch 441 (branch 440 (leaf 3079) (leaf 3083)) (leaf
  3089)) (branch 443 (leaf 3109) (leaf 3119))) (branch 447 (branch 446 (branch 445 (leaf 3121) (leaf 3137)) (leaf
  3163)) (branch 448 (leaf 3167) (leaf 3169)))) (branch 454 (branch 452 (branch 451 (branch 450 (leaf 3181) (leaf
  3187)) (leaf 3191)) (branch 453 (leaf 3203) (leaf 3209))) (branch 457 (branch 456 (branch 455 (leaf 3217) (leaf
  3221)) (leaf 3229)) (branch 458 (leaf 3251) (leaf 3253))))) (branch 469 (branch 464 (branch 462 (branch 461 (branch
  460 (leaf 3257) (leaf 3259)) (leaf 3271)) (branch 463 (leaf 3299) (leaf 3301))) (branch 467 (branch 466 (branch 465
  (leaf 3307) (leaf 3313)) (leaf 3319)) (branch 468 (leaf 3323) (leaf 3329)))) (branch 474 (branch 472 (branch 471
  (branch 470 (leaf 3331) (leaf 3343)) (leaf 3347)) (branch 473 (leaf 3359) (leaf 3361))) (branch 477 (branch 476
  (branch 475 (leaf 3371) (leaf 3373)) (leaf 3389)) (branch 478 (leaf 3391) (leaf 3407)))))))) (branch 559 (branch 519
  (branch 499 (branch 489 (branch 484 (branch 482 (branch 481 (branch 480 (leaf 3413) (leaf 3433)) (leaf 3449))
  (branch 483 (leaf 3457) (leaf 3461))) (branch 487 (branch 486 (branch 485 (leaf 3463) (leaf 3467)) (leaf 3469))
  (branch 488 (leaf 3491) (leaf 3499)))) (branch 494 (branch 492 (branch 491 (branch 490 (leaf 3511) (leaf 3517))
  (leaf 3527)) (branch 493 (leaf 3529) (leaf 3533))) (branch 497 (branch 496 (branch 495 (leaf 3539) (leaf 3541))
  (leaf 3547)) (branch 498 (leaf 3557) (leaf 3559))))) (branch 509 (branch 504 (branch 502 (branch 501 (branch 500
  (leaf 3571) (leaf 3581)) (leaf 3583)) (branch 503 (leaf 3593) (leaf 3607))) (branch 507 (branch 506 (branch 505
  (leaf 3613) (leaf 3617)) (leaf 3623)) (branch 508 (leaf 3631) (leaf 3637)))) (branch 514 (branch 512 (branch 511
  (branch 510 (leaf 3643) (leaf 3659)) (leaf 3671)) (branch 513 (leaf 3673) (leaf 3677))) (branch 517 (branch 516
  (branch 515 (leaf 3691) (leaf 3697)) (leaf 3701)) (branch 518 (leaf 3709) (leaf 3719)))))) (branch 539 (branch 529
  (branch 524 (branch 522 (branch 521 (branch 520 (leaf 3727) (leaf 3733)) (leaf 3739)) (branch 523 (leaf 3761) (leaf
  3767))) (branch 527 (branch 526 (branch 525 (leaf 3769) (leaf 3779)) (leaf 3793)) (branch 528 (leaf 3797) (leaf
  3803)))) (branch 534 (branch 532 (branch 531 (branch 530 (leaf 3821) (leaf 3823)) (leaf 3833)) (branch 533 (leaf
  3847) (leaf 3851))) (branch 537 (branch 536 (branch 535 (leaf 3853) (leaf 3863)) (leaf 3877)) (branch 538 (leaf
  3881) (leaf 3889))))) (branch 549 (branch 544 (branch 542 (branch 541 (branch 540 (leaf 3907) (leaf 3911)) (leaf
  3917)) (branch 543 (leaf 3919) (leaf 3923))) (branch 547 (branch 546 (branch 545 (leaf 3929) (leaf 3931)) (leaf
  3943)) (branch 548 (leaf 3947) (leaf 3967)))) (branch 554 (branch 552 (branch 551 (branch 550 (leaf 3989) (leaf
  4001)) (leaf 4003)) (branch 553 (leaf 4007) (leaf 4013))) (branch 557 (branch 556 (branch 555 (leaf 4019) (leaf
  4021)) (leaf 4027)) (branch 558 (leaf 4049) (leaf 4051))))))) (branch 599 (branch 579 (branch 569 (branch 564
  (branch 562 (branch 561 (branch 560 (leaf 4057) (leaf 4073)) (leaf 4079)) (branch 563 (leaf 4091) (leaf 4093)))
  (branch 567 (branch 566 (branch 565 (leaf 4099) (leaf 4111)) (leaf 4127)) (branch 568 (leaf 4129) (leaf 4133))))
  (branch 574 (branch 572 (branch 571 (branch 570 (leaf 4139) (leaf 4153)) (leaf 4157)) (branch 573 (leaf 4159) (leaf
  4177))) (branch 577 (branch 576 (branch 575 (leaf 4201) (leaf 4211)) (leaf 4217)) (branch 578 (leaf 4219) (leaf
  4229))))) (branch 589 (branch 584 (branch 582 (branch 581 (branch 580 (leaf 4231) (leaf 4241)) (leaf 4243)) (branch
  583 (leaf 4253) (leaf 4259))) (branch 587 (branch 586 (branch 585 (leaf 4261) (leaf 4271)) (leaf 4273)) (branch 588
  (leaf 4283) (leaf 4289)))) (branch 594 (branch 592 (branch 591 (branch 590 (leaf 4297) (leaf 4327)) (leaf 4337))
  (branch 593 (leaf 4339) (leaf 4349))) (branch 597 (branch 596 (branch 595 (leaf 4357) (leaf 4363)) (leaf 4373))
  (branch 598 (leaf 4391) (leaf 4397)))))) (branch 619 (branch 609 (branch 604 (branch 602 (branch 601 (branch 600
  (leaf 4409) (leaf 4421)) (leaf 4423)) (branch 603 (leaf 4441) (leaf 4447))) (branch 607 (branch 606 (branch 605
  (leaf 4451) (leaf 4457)) (leaf 4463)) (branch 608 (leaf 4481) (leaf 4483)))) (branch 614 (branch 612 (branch 611
  (branch 610 (leaf 4493) (leaf 4507)) (leaf 4513)) (branch 613 (leaf 4517) (leaf 4519))) (branch 617 (branch 616
  (branch 615 (leaf 4523) (leaf 4547)) (leaf 4549)) (branch 618 (leaf 4561) (leaf 4567))))) (branch 629 (branch 624
  (branch 622 (branch 621 (branch 620 (leaf 4583) (leaf 4591)) (leaf 4597)) (branch 623 (leaf 4603) (leaf 4621)))
  (branch 627 (branch 626 (branch 625 (leaf 4637) (leaf 4639)) (leaf 4643)) (branch 628 (leaf 4649) (leaf 4651))))
  (branch 634 (branch 632 (branch 631 (branch 630 (leaf 4657) (leaf 4663)) (leaf 4673)) (branch 633 (leaf 4679) (leaf
  4691))) (branch 636 (branch 635 (leaf 4703) (leaf 4721)) (branch 637 (leaf 4723) (leaf 4729)))))))))) (branch 957
  (branch 798 (branch 718 (branch 678 (branch 658 (branch 648 (branch 643 (branch 641 (branch 640 (branch 639 (leaf
  4733) (leaf 4751)) (leaf 4759)) (branch 642 (leaf 4783) (leaf 4787))) (branch 646 (branch 645 (branch 644 (leaf
  4789) (leaf 4793)) (leaf 4799)) (branch 647 (leaf 4801) (leaf 4813)))) (branch 653 (branch 651 (branch 650 (branch
  649 (leaf 4817) (leaf 4831)) (leaf 4861)) (branch 652 (leaf 4871) (leaf 4877))) (branch 656 (branch 655 (branch 654
  (leaf 4889) (leaf 4903)) (leaf 4909)) (branch 657 (leaf 4919) (leaf 4931))))) (branch 668 (branch 663 (branch 661
  (branch 660 (branch 659 (leaf 4933) (leaf 4937)) (leaf 4943)) (branch 662 (leaf 4951) (leaf 4957))) (branch 666
  (branch 665 (branch 664 (leaf 4967) (leaf 4969)) (leaf 4973)) (branch 667 (leaf 4987) (leaf 4993)))) (branch 673
  (branch 671 (branch 670 (branch 669 (leaf 4999) (leaf 5003)) (leaf 5009)) (branch 672 (leaf 5011) (leaf 5021)))
  (branch 676 (branch 675 (branch 674 (leaf 5023) (leaf 5039)) (leaf 5051)) (branch 677 (leaf 5059) (leaf 5077))))))
  (branch 698 (branch 688 (branch 683 (branch 681 (branch 680 (branch 679 (leaf 5081) (leaf 5087)) (leaf 5099))
  (branch 682 (leaf 5101) (leaf 5107))) (branch 686 (branch 685 (branch 684 (leaf 5113) (leaf 5119)) (leaf 5147))
  (branch 687 (leaf 5153) (leaf 5167)))) (branch 693 (branch 691 (branch 690 (branch 689 (leaf 5171) (leaf 5179))
  (leaf 5189)) (branch 692 (leaf 5197) (leaf 5209))) (branch 696 (branch 695 (branch 694 (leaf 5227) (leaf 5231))
  (leaf 5233)) (branch 697 (leaf 5237) (leaf 5261))))) (branch 708 (branch 703 (branch 701 (branch 700 (branch 699
  (leaf 5273) (leaf 5279)) (leaf 5281)) (branch 702 (leaf 5297) (leaf 5303))) (branch 706 (branch 705 (branch 704
  (leaf 5309) (leaf 5323)) (leaf 5333)) (branch 707 (leaf 5347) (leaf 5351)))) (branch 713 (branch 711 (branch 710
  (branch 709 (leaf 5381) (leaf 5387)) (leaf 5393)) (branch 712 (leaf 5399) (leaf 5407))) (branch 716 (branch 715
  (branch 714 (leaf 5413) (leaf 5417)) (leaf 5419)) (branch 717 (leaf 5431) (leaf 5437))))))) (branch 758 (branch 738
  (branch 728 (branch 723 (branch 721 (branch 720 (branch 719 (leaf 5441) (leaf 5443)) (leaf 5449)) (branch 722 (leaf
  5471) (leaf 5477))) (branch 726 (branch 725 (branch 724 (leaf 5479) (leaf 5483)) (leaf 5501)) (branch 727 (leaf
  5503) (leaf 5507)))) (branch 733 (branch 731 (branch 730 (branch 729 (leaf 5519) (leaf 5521)) (leaf 5527)) (branch
  732 (leaf 5531) (leaf 5557))) (branch 736 (branch 735 (branch 734 (leaf 5563) (leaf 5569)) (leaf 5573)) (branch 737
  (leaf 5581) (leaf 5591))))) (branch 748 (branch 743 (branch 741 (branch 740 (branch 739 (leaf 5623) (leaf 5639))
  (leaf 5641)) (branch 742 (leaf 5647) (leaf 5651))) (branch 746 (branch 745 (branch 744 (leaf 5653) (leaf 5657))
  (leaf 5659)) (branch 747 (leaf 5669) (leaf 5683)))) (branch 753 (branch 751 (branch 750 (branch 749 (leaf 5689)
  (leaf 5693)) (leaf 5701)) (branch 752 (leaf 5711) (leaf 5717))) (branch 756 (branch 755 (branch 754 (leaf 5737)
  (leaf 5741)) (leaf 5743)) (branch 757 (leaf 5749) (leaf 5779)))))) (branch 778 (branch 768 (branch 763 (branch 761
  (branch 760 (branch 759 (leaf 5783) (leaf 5791)) (leaf 5801)) (branch 762 (leaf 5807) (leaf 5813))) (branch 766
  (branch 765 (branch 764 (leaf 5821) (leaf 5827)) (leaf 5839)) (branch 767 (leaf 5843) (leaf 5849)))) (branch 773
  (branch 771 (branch 770 (branch 769 (leaf 5851) (leaf 5857)) (leaf 5861)) (branch 772 (leaf 5867) (leaf 5869)))
  (branch 776 (branch 775 (branch 774 (leaf 5879) (leaf 5881)) (leaf 5897)) (branch 777 (leaf 5903) (leaf 5923)))))
  (branch 788 (branch 783 (branch 781 (branch 780 (branch 779 (leaf 5927) (leaf 5939)) (leaf 5953)) (branch 782 (leaf
  5981) (leaf 5987))) (branch 786 (branch 785 (branch 784 (leaf 6007) (leaf 6011)) (leaf 6029)) (branch 787 (leaf
  6037) (leaf 6043)))) (branch 793 (branch 791 (branch 790 (branch 789 (leaf 6047) (leaf 6053)) (leaf 6067)) (branch
  792 (leaf 6073) (leaf 6079))) (branch 796 (branch 795 (branch 794 (leaf 6089) (leaf 6091)) (leaf 6101)) (branch 797
  (leaf 6113) (leaf 6121)))))))) (branch 878 (branch 838 (branch 818 (branch 808 (branch 803 (branch 801 (branch 800
  (branch 799 (leaf 6131) (leaf 6133)) (leaf 6143)) (branch 802 (leaf 6151) (leaf 6163))) (branch 806 (branch 805
  (branch 804 (leaf 6173) (leaf 6197)) (leaf 6199)) (branch 807 (leaf 6203) (leaf 6211)))) (branch 813 (branch 811
  (branch 810 (branch 809 (leaf 6217) (leaf 6221)) (leaf 6229)) (branch 812 (leaf 6247) (leaf 6257))) (branch 816
  (branch 815 (branch 814 (leaf 6263) (leaf 6269)) (leaf 6271)) (branch 817 (leaf 6277) (leaf 6287))))) (branch 828
  (branch 823 (branch 821 (branch 820 (branch 819 (leaf 6299) (leaf 6301)) (leaf 6311)) (branch 822 (leaf 6317) (leaf
  6323))) (branch 826 (branch 825 (branch 824 (leaf 6329) (leaf 6337)) (leaf 6343)) (branch 827 (leaf 6353) (leaf
  6359)))) (branch 833 (branch 831 (branch 830 (branch 829 (leaf 6361) (leaf 6367)) (leaf 6373)) (branch 832 (leaf
  6379) (leaf 6389))) (branch 836 (branch 835 (branch 834 (leaf 6397) (leaf 6421)) (leaf 6427)) (branch 837 (leaf
  6449) (leaf 6451)))))) (branch 858 (branch 848 (branch 843 (branch 841 (branch 840 (branch 839 (leaf 6469) (leaf
  6473)) (leaf 6481)) (branch 842 (leaf 6491) (leaf 6521))) (branch 846 (branch 845 (branch 844 (leaf 6529) (leaf
  6547)) (leaf 6551)) (branch 847 (leaf 6553) (leaf 6563)))) (branch 853 (branch 851 (branch 850 (branch 849 (leaf
  6569) (leaf 6571)) (leaf 6577)) (branch 852 (leaf 6581) (leaf 6599))) (branch 856 (branch 855 (branch 854 (leaf
  6607) (leaf 6619)) (leaf 6637)) (branch 857 (leaf 6653) (leaf 6659))))) (branch 868 (branch 863 (branch 861 (branch
  860 (branch 859 (leaf 6661) (leaf 6673)) (leaf 6679)) (branch 862 (leaf 6689) (leaf 6691))) (branch 866 (branch 865
  (branch 864 (leaf 6701) (leaf 6703)) (leaf 6709)) (branch 867 (leaf 6719) (leaf 6733)))) (branch 873 (branch 871
  (branch 870 (branch 869 (leaf 6737) (leaf 6761)) (leaf 6763)) (branch 872 (leaf 6779) (leaf 6781))) (branch 876
  (branch 875 (branch 874 (leaf 6791) (leaf 6793)) (leaf 6803)) (branch 877 (leaf 6823) (leaf 6827))))))) (branch 918
  (branch 898 (branch 888 (branch 883 (branch 881 (branch 880 (branch 879 (leaf 6829) (leaf 6833)) (leaf 6841))
  (branch 882 (leaf 6857) (leaf 6863))) (branch 886 (branch 885 (branch 884 (leaf 6869) (leaf 6871)) (leaf 6883))
  (branch 887 (leaf 6899) (leaf 6907)))) (branch 893 (branch 891 (branch 890 (branch 889 (leaf 6911) (leaf 6917))
  (leaf 6947)) (branch 892 (leaf 6949) (leaf 6959))) (branch 896 (branch 895 (branch 894 (leaf 6961) (leaf 6967))
  (leaf 6971)) (branch 897 (leaf 6977) (leaf 6983))))) (branch 908 (branch 903 (branch 901 (branch 900 (branch 899
  (leaf 6991) (leaf 6997)) (leaf 7001)) (branch 902 (leaf 7013) (leaf 7019))) (branch 906 (branch 905 (branch 904
  (leaf 7027) (leaf 7039)) (leaf 7043)) (branch 907 (leaf 7057) (leaf 7069)))) (branch 913 (branch 911 (branch 910
  (branch 909 (leaf 7079) (leaf 7103)) (leaf 7109)) (branch 912 (leaf 7121) (leaf 7127))) (branch 916 (branch 915
  (branch 914 (leaf 7129) (leaf 7151)) (leaf 7159)) (branch 917 (leaf 7177) (leaf 7187)))))) (branch 938 (branch 928
  (branch 923 (branch 921 (branch 920 (branch 919 (leaf 7193) (leaf 7207)) (leaf 7211)) (branch 922 (leaf 7213) (leaf
  7219))) (branch 926 (branch 925 (branch 924 (leaf 7229) (leaf 7237)) (leaf 7243)) (branch 927 (leaf 7247) (leaf
  7253)))) (branch 933 (branch 931 (branch 930 (branch 929 (leaf 7283) (leaf 7297)) (leaf 7307)) (branch 932 (leaf
  7309) (leaf 7321))) (branch 936 (branch 935 (branch 934 (leaf 7331) (leaf 7333)) (leaf 7349)) (branch 937 (leaf
  7351) (leaf 7369))))) (branch 948 (branch 943 (branch 941 (branch 940 (branch 939 (leaf 7393) (leaf 7411)) (leaf
  7417)) (branch 942 (leaf 7433) (leaf 7451))) (branch 946 (branch 945 (branch 944 (leaf 7457) (leaf 7459)) (leaf
  7477)) (branch 947 (leaf 7481) (leaf 7487)))) (branch 953 (branch 951 (branch 950 (branch 949 (leaf 7489) (leaf
  7499)) (leaf 7507)) (branch 952 (leaf 7517) (leaf 7523))) (branch 955 (branch 954 (leaf 7529) (leaf 7537)) (branch
  956 (leaf 7541) (leaf 7547))))))))) (branch 1116 (branch 1037 (branch 997 (branch 977 (branch 967 (branch 962
  (branch 960 (branch 959 (branch 958 (leaf 7549) (leaf 7559)) (leaf 7561)) (branch 961 (leaf 7573) (leaf 7577)))
  (branch 965 (branch 964 (branch 963 (leaf 7583) (leaf 7589)) (leaf 7591)) (branch 966 (leaf 7603) (leaf 7607))))
  (branch 972 (branch 970 (branch 969 (branch 968 (leaf 7621) (leaf 7639)) (leaf 7643)) (branch 971 (leaf 7649) (leaf
  7669))) (branch 975 (branch 974 (branch 973 (leaf 7673) (leaf 7681)) (leaf 7687)) (branch 976 (leaf 7691) (leaf
  7699))))) (branch 987 (branch 982 (branch 980 (branch 979 (branch 978 (leaf 7703) (leaf 7717)) (leaf 7723)) (branch
  981 (leaf 7727) (leaf 7741))) (branch 985 (branch 984 (branch 983 (leaf 7753) (leaf 7757)) (leaf 7759)) (branch 986
  (leaf 7789) (leaf 7793)))) (branch 992 (branch 990 (branch 989 (branch 988 (leaf 7817) (leaf 7823)) (leaf 7829))
  (branch 991 (leaf 7841) (leaf 7853))) (branch 995 (branch 994 (branch 993 (leaf 7867) (leaf 7873)) (leaf 7877))
  (branch 996 (leaf 7879) (leaf 7883)))))) (branch 1017 (branch 1007 (branch 1002 (branch 1000 (branch 999 (branch 998
  (leaf 7901) (leaf 7907)) (leaf 7919)) (branch 1001 (leaf 7927) (leaf 7933))) (branch 1005 (branch 1004 (branch 1003
  (leaf 7937) (leaf 7949)) (leaf 7951)) (branch 1006 (leaf 7963) (leaf 7993)))) (branch 1012 (branch 1010 (branch 1009
  (branch 1008 (leaf 8009) (leaf 8011)) (leaf 8017)) (branch 1011 (leaf 8039) (leaf 8053))) (branch 1015 (branch 1014
  (branch 1013 (leaf 8059) (leaf 8069)) (leaf 8081)) (branch 1016 (leaf 8087) (leaf 8089))))) (branch 1027 (branch
  1022 (branch 1020 (branch 1019 (branch 1018 (leaf 8093) (leaf 8101)) (leaf 8111)) (branch 1021 (leaf 8117) (leaf
  8123))) (branch 1025 (branch 1024 (branch 1023 (leaf 8147) (leaf 8161)) (leaf 8167)) (branch 1026 (leaf 8171) (leaf
  8179)))) (branch 1032 (branch 1030 (branch 1029 (branch 1028 (leaf 8191) (leaf 8209)) (leaf 8219)) (branch 1031
  (leaf 8221) (leaf 8231))) (branch 1035 (branch 1034 (branch 1033 (leaf 8233) (leaf 8237)) (leaf 8243)) (branch 1036
  (leaf 8263) (leaf 8269))))))) (branch 1077 (branch 1057 (branch 1047 (branch 1042 (branch 1040 (branch 1039 (branch
  1038 (leaf 8273) (leaf 8287)) (leaf 8291)) (branch 1041 (leaf 8293) (leaf 8297))) (branch 1045 (branch 1044 (branch
  1043 (leaf 8311) (leaf 8317)) (leaf 8329)) (branch 1046 (leaf 8353) (leaf 8363)))) (branch 1052 (branch 1050 (branch
  1049 (branch 1048 (leaf 8369) (leaf 8377)) (leaf 8387)) (branch 1051 (leaf 8389) (leaf 8419))) (branch 1055 (branch
  1054 (branch 1053 (leaf 8423) (leaf 8429)) (leaf 8431)) (branch 1056 (leaf 8443) (leaf 8447))))) (branch 1067
  (branch 1062 (branch 1060 (branch 1059 (branch 1058 (leaf 8461) (leaf 8467)) (leaf 8501)) (branch 1061 (leaf 8513)
  (leaf 8521))) (branch 1065 (branch 1064 (branch 1063 (leaf 8527) (leaf 8537)) (leaf 8539)) (branch 1066 (leaf 8543)
  (leaf 8563)))) (branch 1072 (branch 1070 (branch 1069 (branch 1068 (leaf 8573) (leaf 8581)) (leaf 8597)) (branch
  1071 (leaf 8599) (leaf 8609))) (branch 1075 (branch 1074 (branch 1073 (leaf 8623) (leaf 8627)) (leaf 8629)) (branch
  1076 (leaf 8641) (leaf 8647)))))) (branch 1097 (branch 1087 (branch 1082 (branch 1080 (branch 1079 (branch 1078
  (leaf 8663) (leaf 8669)) (leaf 8677)) (branch 1081 (leaf 8681) (leaf 8689))) (branch 1085 (branch 1084 (branch 1083
  (leaf 8693) (leaf 8699)) (leaf 8707)) (branch 1086 (leaf 8713) (leaf 8719)))) (branch 1092 (branch 1090 (branch 1089
  (branch 1088 (leaf 8731) (leaf 8737)) (leaf 8741)) (branch 1091 (leaf 8747) (leaf 8753))) (branch 1095 (branch 1094
  (branch 1093 (leaf 8761) (leaf 8779)) (leaf 8783)) (branch 1096 (leaf 8803) (leaf 8807))))) (branch 1107 (branch
  1102 (branch 1100 (branch 1099 (branch 1098 (leaf 8819) (leaf 8821)) (leaf 8831)) (branch 1101 (leaf 8837) (leaf
  8839))) (branch 1105 (branch 1104 (branch 1103 (leaf 8849) (leaf 8861)) (leaf 8863)) (branch 1106 (leaf 8867) (leaf
  8887)))) (branch 1112 (branch 1110 (branch 1109 (branch 1108 (leaf 8893) (leaf 8923)) (leaf 8929)) (branch 1111
  (leaf 8933) (leaf 8941))) (branch 1114 (branch 1113 (leaf 8951) (leaf 8963)) (branch 1115 (leaf 8969) (leaf
  8971)))))))) (branch 1196 (branch 1156 (branch 1136 (branch 1126 (branch 1121 (branch 1119 (branch 1118 (branch 1117
  (leaf 8999) (leaf 9001)) (leaf 9007)) (branch 1120 (leaf 9011) (leaf 9013))) (branch 1124 (branch 1123 (branch 1122
  (leaf 9029) (leaf 9041)) (leaf 9043)) (branch 1125 (leaf 9049) (leaf 9059)))) (branch 1131 (branch 1129 (branch 1128
  (branch 1127 (leaf 9067) (leaf 9091)) (leaf 9103)) (branch 1130 (leaf 9109) (leaf 9127))) (branch 1134 (branch 1133
  (branch 1132 (leaf 9133) (leaf 9137)) (leaf 9151)) (branch 1135 (leaf 9157) (leaf 9161))))) (branch 1146 (branch
  1141 (branch 1139 (branch 1138 (branch 1137 (leaf 9173) (leaf 9181)) (leaf 9187)) (branch 1140 (leaf 9199) (leaf
  9203))) (branch 1144 (branch 1143 (branch 1142 (leaf 9209) (leaf 9221)) (leaf 9227)) (branch 1145 (leaf 9239) (leaf
  9241)))) (branch 1151 (branch 1149 (branch 1148 (branch 1147 (leaf 9257) (leaf 9277)) (leaf 9281)) (branch 1150
  (leaf 9283) (leaf 9293))) (branch 1154 (branch 1153 (branch 1152 (leaf 9311) (leaf 9319)) (leaf 9323)) (branch 1155
  (leaf 9337) (leaf 9341)))))) (branch 1176 (branch 1166 (branch 1161 (branch 1159 (branch 1158 (branch 1157 (leaf
  9343) (leaf 9349)) (leaf 9371)) (branch 1160 (leaf 9377) (leaf 9391))) (branch 1164 (branch 1163 (branch 1162 (leaf
  9397) (leaf 9403)) (leaf 9413)) (branch 1165 (leaf 9419) (leaf 9421)))) (branch 1171 (branch 1169 (branch 1168
  (branch 1167 (leaf 9431) (leaf 9433)) (leaf 9437)) (branch 1170 (leaf 9439) (leaf 9461))) (branch 1174 (branch 1173
  (branch 1172 (leaf 9463) (leaf 9467)) (leaf 9473)) (branch 1175 (leaf 9479) (leaf 9491))))) (branch 1186 (branch
  1181 (branch 1179 (branch 1178 (branch 1177 (leaf 9497) (leaf 9511)) (leaf 9521)) (branch 1180 (leaf 9533) (leaf
  9539))) (branch 1184 (branch 1183 (branch 1182 (leaf 9547) (leaf 9551)) (leaf 9587)) (branch 1185 (leaf 9601) (leaf
  9613)))) (branch 1191 (branch 1189 (branch 1188 (branch 1187 (leaf 9619) (leaf 9623)) (leaf 9629)) (branch 1190
  (leaf 9631) (leaf 9643))) (branch 1194 (branch 1193 (branch 1192 (leaf 9649) (leaf 9661)) (leaf 9677)) (branch 1195
  (leaf 9679) (leaf 9689))))))) (branch 1236 (branch 1216 (branch 1206 (branch 1201 (branch 1199 (branch 1198 (branch
  1197 (leaf 9697) (leaf 9719)) (leaf 9721)) (branch 1200 (leaf 9733) (leaf 9739))) (branch 1204 (branch 1203 (branch
  1202 (leaf 9743) (leaf 9749)) (leaf 9767)) (branch 1205 (leaf 9769) (leaf 9781)))) (branch 1211 (branch 1209 (branch
  1208 (branch 1207 (leaf 9787) (leaf 9791)) (leaf 9803)) (branch 1210 (leaf 9811) (leaf 9817))) (branch 1214 (branch
  1213 (branch 1212 (leaf 9829) (leaf 9833)) (leaf 9839)) (branch 1215 (leaf 9851) (leaf 9857))))) (branch 1226
  (branch 1221 (branch 1219 (branch 1218 (branch 1217 (leaf 9859) (leaf 9871)) (leaf 9883)) (branch 1220 (leaf 9887)
  (leaf 9901))) (branch 1224 (branch 1223 (branch 1222 (leaf 9907) (leaf 9923)) (leaf 9929)) (branch 1225 (leaf 9931)
  (leaf 9941)))) (branch 1231 (branch 1229 (branch 1228 (branch 1227 (leaf 9949) (leaf 9967)) (leaf 9973)) (branch
  1230 (leaf 10007) (leaf 10009))) (branch 1234 (branch 1233 (branch 1232 (leaf 10037) (leaf 10039)) (leaf 10061))
  (branch 1235 (leaf 10067) (leaf 10069)))))) (branch 1256 (branch 1246 (branch 1241 (branch 1239 (branch 1238 (branch
  1237 (leaf 10079) (leaf 10091)) (leaf 10093)) (branch 1240 (leaf 10099) (leaf 10103))) (branch 1244 (branch 1243
  (branch 1242 (leaf 10111) (leaf 10133)) (leaf 10139)) (branch 1245 (leaf 10141) (leaf 10151)))) (branch 1251 (branch
  1249 (branch 1248 (branch 1247 (leaf 10159) (leaf 10163)) (leaf 10169)) (branch 1250 (leaf 10177) (leaf 10181)))
  (branch 1254 (branch 1253 (branch 1252 (leaf 10193) (leaf 10211)) (leaf 10223)) (branch 1255 (leaf 10243) (leaf
  10247))))) (branch 1266 (branch 1261 (branch 1259 (branch 1258 (branch 1257 (leaf 10253) (leaf 10259)) (leaf 10267))
  (branch 1260 (leaf 10271) (leaf 10273))) (branch 1264 (branch 1263 (branch 1262 (leaf 10289) (leaf 10301)) (leaf
  10303)) (branch 1265 (leaf 10313) (leaf 10321)))) (branch 1271 (branch 1269 (branch 1268 (branch 1267 (leaf 10331)
  (leaf 10333)) (leaf 10337)) (branch 1270 (leaf 10343) (leaf 10357))) (branch 1273 (branch 1272 (leaf 10369) (leaf
  10391)) (branch 1274 (leaf 10399) (leaf 10427))))))))))
set_option maxRecDepth 65536 in
def primeTree_ok : treeOK primeTree 0 = true := by decide +kernel
set_option maxRecDepth 65536 in
def primeTree_size : primeTree.size = 1275 := by decide +kernel
set_option maxRecDepth 65536 in
def primeTree_small : primesBelow 103 = (treeLeaves primeTree).take 26 := by decide +kernel
set_option maxRecDepth 65536 in
def primeTree_large : coprimeScan 10325 103 ((treeLeaves primeTree).drop 26) = true := by decide +kernel
theorem primeTree_primes : treeLeaves primeTree = primes 1275 := by
  have h : primesBelow (103+10325) = treeLeaves primeTree :=
    (primesBelow_split 10325 (by norm_num) _ _ primeTree_small primeTree_large).trans (List.take_append_drop 26 _)
  have e := h.symm.trans (primesBelow_eq _)
  have hl : Nat.count Nat.Prime (103+10325) = 1275 := by
    have hh := congrArg List.length e
    rw [treeLeaves_length, primeTree_size, primes, List.length_map, List.length_range] at hh
    exact hh.symm
  rw [e, hl]
noncomputable def treePrimorial (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun _ _ => treePrefix primeTree n) n
noncomputable def certifiedTable : PrimeTable := ⟨1275, primeTree.get, treePrimorial⟩
theorem certifiedTable_size : certifiedTable.size = 1275 := rfl
theorem certifiedTable_valid : certifiedTable.Valid := by
  refine ⟨?_, ?_⟩
  · intro i hi
    have hi : i < 1275 := hi
    have h := tree_get primeTree 0 primeTree_ok i (by rw [primeTree_size]; exact hi)
    rw [Nat.zero_add, primeTree_primes] at h
    change primeTree.get i = _
    rw [h]
    simp [primes, hi]
  · intro i hi
    have hi : i ≤ 1275 := hi
    cases i with
    | zero => simp [certifiedTable, treePrimorial, primorialByIndex, primes]
    | succ i =>
      have h := tree_prefix primeTree 0 primeTree_ok (i+1) (by omega) (by rw [primeTree_size]; exact hi)
      rw [Nat.zero_add, primeTree_primes] at h
      change treePrefix primeTree (i+1) = _
      rw [h]
      simp [primorialByIndex, primes, ← List.map_take, Nat.min_eq_left hi]
end HCNEnvelope
end

section
namespace HCNStructure
open HCNEnvelope
def boundary (ws : List ℕ) (l : ℕ) : Bool :=
  decide (l = 0 ∨ widthAt ws l < widthAt ws (l-1))
/-- A larger prime child can be ignored only at a row with a certified
upper bound from a smaller divisible record. -/
def permitted (next : Option ℕ) (anchor : Bool) (i : ℕ) : Bool :=
  match next with
  | none => false
  | some k => decide (i = k ∨ anchor = true ∧ k < i)
/-- The widths decrease and start at most at `b`. -/
noncomputable def descends (ws : List ℕ) : ℕ → Bool :=
  List.rec (fun _ => true) (fun a _ ih b => Bool.rec false (ih a) (Nat.ble a b)) ws
theorem descends_cons (a : ℕ) (t : List ℕ) (b : ℕ) :
    descends (a::t) b = (Nat.ble a b && descends t a) := by
  change Bool.rec (motive := fun _ => Bool) false (descends t a) (Nat.ble a b) = _
  cases Nat.ble a b <;> rfl
theorem descends_sound {ws : List ℕ} {b : ℕ} (h : descends ws b = true) :
    ws.Pairwise (· ≥ ·) ∧ ∀ w ∈ ws, w ≤ b := by
  induction ws generalizing b with
  | nil => simp
  | cons a t ih =>
    rw [descends_cons, Bool.and_eq_true] at h
    have ha : a ≤ b := Nat.le_of_ble_eq_true h.1
    obtain ⟨h1, h2⟩ := ih h.2
    refine ⟨List.pairwise_cons.mpr ⟨fun w hw => h2 w hw, h1⟩, ?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ha
    · exact (h2 w hw).trans ha
/-- The product of the `k` primes with index `a`, ..., `a+k-1`. -/
noncomputable def treeRun (a k : ℕ) : ℕ :=
  Nat.rec 1 (fun i ih => Nat.mul ih (primeTree.get (Nat.add a i))) k
theorem treeRun_eq (a b : ℕ) : treeRun a (b-a) = primeRun certifiedTable.prime a b := by
  rw [primeRun]
  generalize b-a = k
  induction k with
  | zero => rfl
  | succ k ih => rw [Finset.prod_range_succ, ← ih]; rfl
noncomputable def treeGain (xs : List ℕ) : List ℕ → ℕ :=
  List.rec (fun _ => 1) (fun x _ ih ys =>
    List.rec 1 (fun y t _ => Nat.mul (treeRun x (Nat.sub y x)) (ih t)) ys) xs
theorem treeGain_eq (xs ys : List ℕ) (h : xs.length = ys.length) :
    treeGain xs ys = columnIncrease certifiedTable.prime xs ys := by
  induction xs generalizing ys with
  | nil => simp [columnIncrease, treeGain]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have e : treeGain (x::xs) (y::ys) = treeRun x (y-x) * treeGain xs ys := rfl
      rw [e, treeRun_eq, ih ys (by simpa using h)]
      simp only [columnIncrease, List.length_cons]
      rw [Finset.prod_range_succ', Nat.mul_comm]
      rfl
/-- The number of divisors read off the widths. -/
noncomputable def treeTau (ws : List ℕ) : ℕ → ℕ :=
  List.rec (fun _ => 1) (fun a t ih j =>
    Nat.mul (Nat.pow j (Nat.sub a (List.rec 0 (fun b _ _ => b) t))) (ih (Nat.succ j))) ws
theorem treeTau_shift (ws : List ℕ) (m : ℕ) :
    treeTau ws (m+2) = ∏ j ∈ Finset.range ws.length, (j+m+2)^(widthAt ws j - widthAt ws (j+1)) := by
  induction ws generalizing m with
  | nil => simp [treeTau]
  | cons a t ih =>
    have e : treeTau (a::t) (m+2) = (m+2)^(a - widthAt t 0) * treeTau t (m+1+2) := by
      cases t <;> rfl
    rw [e, ih (m+1), List.length_cons, Finset.prod_range_succ', Nat.mul_comm]
    congr 1
    · apply Finset.prod_congr rfl
      intro j _
      rw [show j+1+m+2 = j+(m+1)+2 by omega]; rfl
    · rw [Nat.zero_add]; rfl
theorem treeTau_eq (ws : List ℕ) : treeTau ws 2 = columnTau ws := by
  simpa [columnTau] using treeTau_shift ws 0
/-- Change one entry of a list. -/
noncomputable def alter (f : ℕ → ℕ) (ws : List ℕ) : ℕ → List ℕ :=
  List.rec (fun _ => []) (fun a t ih i => Nat.rec (f a :: t) (fun i _ => a :: ih i) i) ws
theorem alter_eq (f : ℕ → ℕ) (ws : List ℕ) (i : ℕ) : alter f ws i = ws.modify i f := by
  induction ws generalizing i with
  | nil => cases i <;> rfl
  | cons a t ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change a :: alter f t i = _
      rw [ih]; rfl
/-- Apply at most `k` packed changes. Each base-1024 digit `d+1` moves column `d/32` by `d%32-16`. -/
noncomputable def treeChange (k : ℕ) : List ℕ → ℕ → List ℕ :=
  Nat.rec (fun ws _ => ws) (fun _ ih ws code =>
    Bool.rec (ih (alter (fun w => Nat.sub (Nat.add w (Nat.mod (Nat.sub (Nat.mod code 1024) 1) 32)) 16) ws
      (Nat.div (Nat.sub (Nat.mod code 1024) 1) 32)) (Nat.div code 1024)) ws (Nat.beq code 0)) k
theorem treeChange_length (k : ℕ) (ws : List ℕ) (code : ℕ) :
    (treeChange k ws code).length = ws.length := by
  induction k generalizing ws code with
  | zero => rfl
  | succ k ih =>
    change (Bool.rec (treeChange k (alter _ ws _) (Nat.div code 1024)) ws (Nat.beq code 0) : List ℕ).length = _
    cases Nat.beq code 0 with
    | true => rfl
    | false =>
      change (treeChange k (alter _ ws _) (Nat.div code 1024)).length = _
      rw [ih, alter_eq, List.length_modify]
noncomputable def treeNegative (child witness : List ℕ) : Bool :=
  descends child 1275 && (descends witness 1275 &&
    (Nat.blt (treeGain child witness) (treeGain witness child) &&
      Nat.ble (treeTau child 2) (treeTau witness 2)))
theorem treeNegative_sound {child witness : List ℕ} (hl : child.length = witness.length)
    (h : treeNegative child witness = true) : smallNegative certifiedTable child witness = true := by
  simp only [treeNegative, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [treeGain_eq _ _ hl, treeGain_eq _ _ hl.symm] at h3
  rw [treeTau_eq, treeTau_eq] at h4
  obtain ⟨p1, b1⟩ := descends_sound h1
  obtain ⟨p2, b2⟩ := descends_sound h2
  simp only [smallNegative, allowedWidth, certifiedTable_size, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨⟨⟨⟨p1, fun w hw => decide_eq_true (b1 w hw)⟩, p2, fun w hw => decide_eq_true (b2 w hw)⟩, hl⟩,
    Nat.le_of_ble_eq_true h3⟩, Nat.le_of_ble_eq_true h4⟩
set_option maxRecDepth 65536 in
open Lean.RArray in
/-- The change templates. They need no proof: every candidate built from them is checked. -/
def patternTree : Lean.RArray ℕ :=
  branch 149 (branch 75 (branch 38 (branch 19 (branch 10 (branch 5 (branch 3 (branch 2 (branch 1 (leaf 83935250) (leaf
  223522897938)) (leaf 601412911122)) (branch 4 (leaf 154736345106) (leaf 369762441969682))) (branch 8 (branch 7
  (branch 6 (leaf 667149038684060690) (leaf 667148832458457106)) (leaf 292208820242)) (branch 9 (leaf 151109682) (leaf
  414524800109688851)))) (branch 15 (branch 13 (branch 12 (branch 11 (leaf 677622383731784735319441426) (leaf
  651512330108946)) (leaf 683160615750287278098)) (branch 14 (leaf 251740210) (leaf 661740608972195935337491)))
  (branch 17 (branch 16 (leaf 646230781733782992915) (leaf 683160404300088261651)) (branch 18 (leaf 651306205233170)
  (leaf 666937554259525650))))) (branch 29 (branch 24 (branch 22 (branch 21 (branch 20 (leaf 228887548248082) (leaf
  669154238487642130)) (leaf 395489359891)) (branch 23 (leaf 616053147222034) (leaf 653470902302739))) (branch 27
  (branch 26 (branch 25 (leaf 682944231552334216211) (leaf 682944231586794684434)) (leaf 755069267729631061196455954))
  (branch 28 (leaf 703212848007954450) (leaf 651512430870578)))) (branch 34 (branch 32 (branch 31 (branch 30 (leaf
  651306272473138) (leaf 699334893109590274129938)) (leaf 686731296882738)) (branch 33 (leaf 635741189139) (leaf
  651512598609970))) (branch 36 (branch 35 (leaf 292309581874) (leaf 532693434386)) (branch 37 (leaf
  646230852274424496146) (leaf 705253541723390002)))))) (branch 57 (branch 48 (branch 43 (branch 41 (branch 40 (branch
  39 (leaf 631084610316447764) (leaf 631084885460697106)) (leaf 646014573801656858643)) (branch 42 (leaf
  661740609112935571177490) (leaf 682799905154915155986))) (branch 46 (branch 45 (branch 44 (leaf 486828959695192082)
  (leaf 669154203995782162)) (leaf 424545523307353522194)) (branch 47 (leaf 558956853757820946) (leaf
  667148900976640018)))) (branch 53 (branch 51 (branch 50 (branch 49 (leaf 535442406996340424722) (leaf
  646014538581851288596)) (leaf 414700859474165778)) (branch 52 (leaf 545856302497842) (leaf 651168667712530)))
  (branch 55 (branch 54 (leaf 699556470528157002317842) (leaf 661740609113105423745042)) (branch 56 (leaf
  667148729211502610) (leaf 651512397282322))))) (branch 66 (branch 62 (branch 60 (branch 59 (branch 58 (leaf
  705253541622628370) (leaf 404981307981842)) (leaf 699556254003290416660498)) (branch 61 (leaf 360961915922) (leaf
  666937623012524050))) (branch 64 (branch 63 (leaf 378636843756929042) (leaf 703213054267015186)) (branch 65 (leaf
  545856168181778) (leaf 616293665455122)))) (branch 71 (branch 69 (branch 68 (branch 67 (leaf 666902337640546322)
  (leaf 646231063449410027538)) (leaf 369659396309010)) (branch 70 (leaf 522892975680831506) (leaf 257916321842)))
  (branch 73 (branch 72 (leaf 616087506960402) (leaf 646014609022569724946)) (branch 74 (leaf 498512713990390462483)
  (leaf 545546897014802))))))) (branch 112 (branch 94 (branch 85 (branch 80 (branch 78 (branch 77 (branch 76 (leaf
  651512531697746) (leaf 616293833457746)) (leaf 651512329125906)) (branch 79 (leaf 586108886071586496495634) (leaf
  475418905952306))) (branch 83 (branch 82 (branch 81 (leaf 498512854830989491219) (leaf 646230852136920463379)) (leaf
  630910956229147667)) (branch 84 (leaf 635906865171) (leaf 686318711554066)))) (branch 90 (branch 88 (branch 87
  (branch 86 (leaf 414595237604801555) (leaf 631085022866096146)) (leaf 666796782377810963)) (branch 89 (leaf
  677622383587528637822320658) (leaf 440200006254610))) (branch 92 (branch 91 (leaf 464041164850) (leaf 395321621555))
  (branch 93 (leaf 475178152837138) (leaf 631084713494265874))))) (branch 103 (branch 99 (branch 97 (branch 96 (branch
  95 (leaf 601849150482) (leaf 646052819178683940882)) (leaf 361096134706)) (branch 98 (leaf 369762609709074) (leaf
  558956716318900242))) (branch 101 (branch 100 (leaf 567455858738) (leaf 661740608796205323960338)) (branch 102 (leaf
  683160404368874913810) (leaf 703213054401297426)))) (branch 108 (branch 106 (branch 105 (branch 104 (leaf
  532760641586) (leaf 661740609113174109667346)) (leaf 683160404229189843987)) (branch 107 (leaf 257882636306) (leaf
  414560055380197394))) (branch 110 (branch 109 (leaf 581075000770610) (leaf 595021007115304978)) (branch 111 (leaf
  677622383587530801412096018) (leaf 510477163346933275738130)))))) (branch 131 (branch 122 (branch 117 (branch 115
  (branch 114 (branch 113 (leaf 537570111390016912402) (leaf 685213871972972281874)) (leaf 532727053330)) (branch 116
  (leaf 631085022664802322) (leaf 693885320941347568930636480530))) (branch 120 (branch 119 (branch 118 (leaf
  693885320941347498596252041234) (leaf 218284114)) (leaf 561210680762482706)) (branch 121 (leaf 595021007081750546)
  (leaf 601647956050)))) (branch 127 (branch 125 (branch 124 (branch 123 (leaf 630873710376665170) (leaf
  558956991232491634)) (leaf 595021006914011154)) (branch 126 (leaf 572371818316828917778) (leaf
  661740609113036570083346))) (branch 129 (branch 128 (leaf 631085023033932818) (leaf 440199874133010)) (branch 130
  (leaf 510637436354578) (leaf 586108886144190802640946))))) (branch 140 (branch 136 (branch 134 (branch 133 (branch
  132 (leaf 510362524925970) (leaf 581075202064434)) (leaf 326601097234)) (branch 135 (leaf
  677622383731890288500817938) (leaf 631085022866260018))) (branch 138 (branch 137 (leaf 616293967446066) (leaf
  653470936023122)) (branch 139 (leaf 299325011869714) (leaf 461583302770966020114)))) (branch 145 (branch 143 (branch
  142 (branch 141 (leaf 450764840865218578) (leaf 498333696018)) (leaf 661740609112899032496147)) (branch 144 (leaf
  661740464680982854811666) (leaf 631084747786859540))) (branch 147 (branch 146 (leaf 653299036504082) (leaf
  683160615440680566835)) (branch 148 (leaf 464276275314) (leaf 450591049308487698)))))))) (branch 223 (branch 186
  (branch 168 (branch 159 (branch 154 (branch 152 (branch 151 (branch 150 (leaf 601547194418) (leaf
  450764943977955346)) (leaf 450764806505480210)) (branch 153 (leaf 450764737754512402) (leaf 440062567398418)))
  (branch 157 (branch 156 (branch 155 (leaf 342572896759169042) (leaf 440200140536850)) (leaf 440200039809042))
  (branch 158 (leaf 533062795378) (leaf 631084816538844179)))) (branch 164 (branch 162 (branch 161 (branch 160 (leaf
  661740609112935539719186) (leaf 326568558610)) (leaf 464275945491)) (branch 163 (leaf 661740608972198116376594)
  (leaf 677622383587634261870592018))) (branch 166 (branch 165 (leaf 630873641655025682) (leaf
  737372331943242772856883)) (branch 167 (leaf 737372331767080362752019) (leaf 699556326272231236746259))))) (branch
  177 (branch 173 (branch 171 (branch 170 (branch 169 (leaf 285360210) (leaf 461583091458476392466)) (leaf
  429647773714)) (branch 172 (leaf 461439046673538007058) (leaf 450764840932294674))) (branch 175 (branch 174 (leaf
  535442162765107608594) (leaf 609301370548818886674)) (branch 176 (leaf 580868775133202) (leaf
  609301511423645532178)))) (branch 182 (branch 180 (branch 179 (branch 178 (leaf 595020835148873746) (leaf
  567455857682)) (leaf 646231063414983144468)) (branch 181 (leaf 719837510689433369618) (leaf
  716345678102764786464899090))) (branch 184 (branch 183 (leaf 189096083474) (leaf 440030321590354)) (branch 185 (leaf
  461583232333535920146) (leaf 486690180646878226)))))) (branch 205 (branch 196 (branch 191 (branch 189 (branch 188
  (branch 187 (leaf 609301511251813318674) (leaf 292207837202)) (leaf 661740609112899063954451)) (branch 190 (leaf
  651512298650642) (leaf 722179626724751392786))) (branch 194 (branch 193 (branch 192 (leaf 350794575808458442770)
  (leaf 404981173796882)) (leaf 450764737754513458)) (branch 195 (leaf 630768054145499154) (leaf
  198316833623818258)))) (branch 201 (branch 199 (branch 198 (branch 197 (leaf 334440664514578) (leaf
  414700928193642514)) (leaf 404981375090706)) (branch 200 (leaf 440200140603442) (leaf 429882818642))) (branch 203
  (branch 202 (leaf 461439011454772625426) (leaf 510637671563346)) (branch 204 (leaf 595021007249653810) (leaf
  572371959125217787954))))) (branch 214 (branch 210 (branch 208 (branch 207 (branch 206 (leaf
  586108708143117331644434) (leaf 677622162084701146313701395)) (leaf 677622383731784666597866515)) (branch 209 (leaf
  326602113042) (leaf 407182343454738))) (branch 212 (branch 211 (leaf 510477163452692684652562) (leaf
  472661302037505711882258)) (branch 213 (leaf 464007512082) (leaf 512561548148754)))) (branch 219 (branch 217 (branch
  216 (branch 215 (leaf 360995504178) (leaf 264106313596946)) (leaf 313865094086007013394)) (branch 218 (leaf
  285293586) (leaf 334543743696914))) (branch 221 (branch 220 (leaf 350794646281424781330) (leaf 404981375254578))
  (branch 222 (leaf 395489427506) (leaf 461583302770898811923))))))) (branch 260 (branch 242 (branch 233 (branch 228
  (branch 226 (branch 225 (branch 224 (leaf 472661157781509249253394) (leaf 498406916782543648786)) (leaf
  661740392660840963159060)) (branch 227 (leaf 661740608936942778759187) (leaf 306508880974856210))) (branch 231
  (branch 230 (branch 229 (leaf 257916190738) (leaf 369762609905714)) (leaf 414700825147981842)) (branch 232 (leaf
  395321654290) (leaf 498512854798810791954)))) (branch 238 (branch 236 (branch 235 (branch 234 (leaf
  498512854831056699410) (leaf 631084851067633714)) (leaf 601849151538)) (branch 237 (leaf 646014679425705099282)
  (leaf 620802068))) (branch 240 (branch 239 (leaf 117489682) (leaf 184664114)) (branch 241 (leaf 264106280075282)
  (leaf 292309483538))))) (branch 251 (branch 247 (branch 245 (branch 244 (branch 243 (leaf 318849074) (leaf
  342572896725647378)) (leaf 378636912476405778)) (branch 246 (leaf 260030218354) (leaf 264071920336914))) (branch 249
  (branch 248 (leaf 535442407097372852242) (leaf 512630234071058)) (branch 250 (leaf 498400903218) (leaf
  646231063415050289170)))) (branch 256 (branch 254 (branch 253 (branch 252 (leaf 651512733220978) (leaf
  646231063449412223058)) (leaf 404981142305810)) (branch 255 (leaf 414700756361329683) (leaf 189129637906))) (branch
  258 (branch 257 (leaf 218218546) (leaf 259963043890)) (branch 259 (leaf 299325078978578) (leaf
  378636912543481874)))))) (branch 279 (branch 270 (branch 265 (branch 263 (branch 262 (branch 261 (leaf 318848018)
  (leaf 326702874674)) (leaf 352632978)) (branch 264 (leaf 387724198444659818514) (leaf 342572862365909010))) (branch
  268 (branch 267 (branch 266 (leaf 334543777251346) (leaf 326635798578)) (leaf 361096298578)) (branch 269 (leaf
  378636912442851346) (leaf 395288035346)))) (branch 275 (branch 273 (branch 272 (branch 271 (leaf 414700827228291090)
  (leaf 486828959764463698)) (leaf 285458546)) (branch 274 (leaf 522892975681028146) (leaf 486652831642729491)))
  (branch 277 (branch 276 (leaf 498512854762303568915) (leaf 486828719143435283)) (branch 278 (leaf 498669371474)
  (leaf 486654034))))) (branch 288 (branch 284 (branch 282 (branch 281 (branch 280 (leaf 522892734927847442) (leaf
  623924747697916204957714)) (leaf 558956991229345810)) (branch 283 (leaf 567456055410) (leaf 520274034))) (branch 286
  (branch 285 (leaf 533062664274) (leaf 520208466)) (branch 287 (leaf 318946354) (leaf 616293766152242)))) (branch 293
  (branch 291 (branch 290 (branch 289 (leaf 646231063449510824050) (leaf 683160615750153322546)) (leaf
  646231063587017015346)) (branch 292 (leaf 616293665521714) (leaf 646014609054781978643))) (branch 295 (branch 294
  (leaf 651100015409170) (leaf 670636032146)) (branch 296 (leaf 636242772114) (leaf 251710480))))))))
noncomputable def treeTest (ws codes : List ℕ) (next : Option ℕ) (anchor : Bool) (l : ℕ) : Bool :=
  if boundary ws l then
    permitted next anchor (widthAt ws l) ||
      treeNegative (alter Nat.succ ws l) (treeChange 13 (alter Nat.succ ws l) (patternTree.get (widthAt codes l - 1)))
  else true
theorem permitted_of_record {ws codes : List ℕ} {next : Option ℕ} {anchor : Bool}
    (hs : ws.Pairwise (· ≥ ·)) {l : ℕ} (hrow : treeTest ws codes next anchor l = true)
    (hl : l < ws.length) (hb : boundary ws l = true)
    (hc : Record (value (fromColumns ws) * primeAt (widthAt ws l))) :
    permitted next anchor (widthAt ws l) = true := by
  simp only [treeTest,hb,if_true,Bool.or_eq_true] at hrow
  rcases hrow with he | hn
  · exact he
  · rw [alter_eq] at hn
    have hn := smallNegative_sound certifiedTable_valid (treeNegative_sound (treeChange_length ..).symm hn)
    have hneg := negative_sound certifiedTable_valid hn
    have hsort : (ws.modify l Nat.succ).Pairwise (· ≥ ·) := by
      simp only [negativeOK,allowedWidth,Bool.and_eq_true, decide_eq_true_eq] at hn
      exact hn.1.1.1.1
    rw [value_fromColumns _ hsort, mass_add_cell _ hl, ←value_fromColumns _ hs] at hneg
    exact (hneg hc).elim
/-- Fixed-length little-endian natural digits. Only the values computed by the
checker are used mathematically. No assumption on how the encoding was made. -/
def unpack (base : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, n => (n%base) :: unpack base k (n/base)
end HCNStructure
end

section
namespace HCNStructure
theorem primeAt_prime (i : ℕ) : (primeAt i).Prime := Nat.prime_nth_prime i
theorem primeAt_strict : StrictMono primeAt := Nat.nth_strictMono Nat.infinite_setOfPred_prime
private theorem gap_exists (n : ℕ) : ∃ i, n.factorization (primeAt i) = 0 := by
  refine ⟨n,?_⟩
  by_cases hn : n=0
  · simp [hn]
  · apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
    have hh : n+2 ≤ primeAt n := Nat.add_two_le_nth_prime n
    omega
noncomputable def cut (n : ℕ) := Nat.find (gap_exists n)
theorem exponent_pos_iff {n : ℕ} (hn : Record n) (i : ℕ) :
    0 < n.factorization (primeAt i) ↔ i < cut n := by
  constructor
  · intro hi
    by_contra! hle
    have hz : n.factorization (primeAt (cut n))=0 := Nat.find_spec (gap_exists n)
    rcases eq_or_lt_of_le hle with e|e
    · simpa [← e,hz] using hi
    · have := exponents_antitone hn (primeAt_prime _) (primeAt_prime _) (primeAt_strict e)
      omega
  · intro hi
    exact Nat.pos_of_ne_zero (Nat.find_min (gap_exists n) hi)
theorem primes_pairwise (k : ℕ) : (primes k).Pairwise (· < ·) := by
  rw [primes,List.pairwise_map]
  exact (List.pairwise_lt_range (n:=k)).imp (fun h => primeAt_strict h)
/-- The ordered support of a divisor record is the consecutive prime prefix. -/
theorem support_iff {n : ℕ} (hn : Record n) (p : ℕ) :
    p ∈ primes (cut n) ↔ p ∈ n.primeFactors := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have hpos := (exponent_pos_iff hn i).2 (List.mem_range.mp hi)
    exact Nat.mem_primeFactors.mpr ⟨primeAt_prime i,
      ((primeAt_prime i).dvd_iff_one_le_factorization hn.1.ne').mpr hpos,hn.1.ne'⟩
  · intro hp
    obtain ⟨hp',hd,_⟩:=Nat.mem_primeFactors.mp hp
    let i := Nat.count Nat.Prime p
    have ei : primeAt i = p := Nat.nth_count hp'
    have hpos : 0 < n.factorization (primeAt i) := by rw [ei]; exact hp'.factorization_pos_of_dvd hn.1.ne' hd
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr ((exponent_pos_iff hn _).mp hpos),ei⟩
private theorem weight_mapped (cs : List ℕ) (f : ℕ → ℕ) :
    weight cs (cs.map f) = (cs.map fun x => x ^ f x).prod := by
  induction cs with
  | nil => rfl
  | cons p cs ih => simp [weight] at ih ⊢; exact Or.inl ih
/-- The prime list and divisor-product calculation follow the compression proof in
A133411 PR 121157. Here the support length comes from the first missing prime. -/
theorem hcn_profile {n : ℕ} (hn : Record n) :
    ∃ es : List ℕ, Valid es ∧ value es = n ∧ count es = tau n := by
  let cs := primes (cut n)
  let f := n.factorization
  let es := cs.map f
  have hlen : es.length = cut n := by simp [es,cs,primes]
  have hperm : cs.Perm n.primeFactors.toList := by
    apply (List.perm_ext_iff_of_nodup ((primes_pairwise _).imp (fun h => Nat.ne_of_lt h))
      n.primeFactors.nodup_toList).2
    intro x
    simpa [cs] using support_iff hn x
  have hprod (g : ℕ → ℕ) : (cs.map g).prod = n.primeFactors.prod g :=
    (hperm.map g).prod_eq.trans (Finset.prod_map_toList _ _)
  refine ⟨es,⟨?_,?_⟩,?_,?_⟩
  · intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    have := Nat.mem_primeFactors.mp ((support_iff hn p).mp hp)
    exact this.1.factorization_pos_of_dvd hn.1.ne' this.2.1
  · change (cs.map f).Pairwise (· ≥ ·)
    rw [List.pairwise_map]
    exact (primes_pairwise _).imp_of_mem (fun {p q} hp hq hlt =>
      exponents_antitone hn (Nat.prime_of_mem_primeFactors ((support_iff hn _).mp hp))
        (Nat.prime_of_mem_primeFactors ((support_iff hn _).mp hq)) hlt)
  · rw [value,hlen]
    exact (weight_mapped cs f).trans ((hprod _).trans (Nat.prod_primeFactors_pow_factorization hn.1.ne').symm)
  · simpa only [count,es,List.map_map,Function.comp_def,tau,Nat.card_divisors hn.1.ne'] using
      hprod (fun p => f p + 1)
/-- Every positive integer is dominated by a divisor record no larger than itself. -/
theorem dominated_by_record {t : ℕ} (ht : 0 < t) :
    ∃ n, Record n ∧ n ≤ t ∧ tau t ≤ tau n := by
  have hex : ∃ n, 0 < n ∧ tau t ≤ tau n := ⟨t,ht,le_rfl⟩
  let n := Nat.find hex
  obtain ⟨hn,hd⟩:=Nat.find_spec hex
  refine ⟨n,⟨hn,?_⟩,Nat.find_min' hex ⟨ht,le_rfl⟩,hd⟩
  intro x hx hpos
  by_contra! hnle
  exact Nat.find_min hex hx ⟨hpos,hd.trans hnle⟩
theorem isHCN_of_profiles {n : ℕ} (hn : 0 < n)
    (test : ∀ es, Valid es → value es < n → count es < tau n) : Record n := by
  refine ⟨hn,fun k hkn hk => ?_⟩
  obtain ⟨t,ht,htk,hτ⟩ := dominated_by_record hk
  obtain ⟨es,he,hw,hc⟩ := hcn_profile ht
  exact hτ.trans_lt (hc ▸ test es he (hw ▸ htk.trans_lt hkn))
theorem raise_head {n i j : ℕ} (hchild : Record (n * primeAt i)) (hji : j < i) :
    n.factorization (primeAt i) < n.factorization (primeAt j) := by
  have hn : n ≠ 0 := by intro hz; have h:=hchild.1; simp [hz] at h
  have h := exponents_antitone hchild (primeAt_prime j) (primeAt_prime i) (primeAt_strict hji)
  simp only [Nat.factorization_mul hn (primeAt_prime i).ne_zero, Finsupp.add_apply,
    (primeAt_prime i).factorization,Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (primeAt_strict hji).ne', Nat.add_zero] at h
  have hne := (primeAt_strict hji).ne
  simpa [Finsupp.single_apply,hne,Ne.symm hne] using h
theorem prime_child_index {n i : ℕ} (hn : Record n) (hchild : Record (n * primeAt i)) :
    i ≤ cut n := by
  by_contra! h
  have lt := raise_head hchild h
  have hz : n.factorization (primeAt (cut n))=0 := Nat.find_spec (gap_exists n)
  omega
end HCNStructure
end

section
namespace HCNStructure
open OMA.S_oeis_a351627
/-- The set defining the successor may be empty in Lean. Primality of the quotient rules that out. -/
theorem prime_step {i : ℕ} (hp : Nat.Prime (a (i+1))) :
    IsHCN (hcnSeq (i+1)) ∧ hcnSeq i < hcnSeq (i+1) ∧
      hcnSeq (i+1) = hcnSeq i * a (i+1) ∧
      ∀ m : ℕ, IsHCN m → hcnSeq i ∣ m → hcnSeq i < m → hcnSeq (i+1) ≤ m := by
  let C := {m : ℕ | IsHCN m ∧ hcnSeq i ∣ m ∧ hcnSeq i < m}
  have hd : hcnSeq (i+1) = sInf C := rfl
  have ha : a (i+1) = hcnSeq (i+1) / hcnSeq i := by simp [a]
  have hC : C.Nonempty := by
    by_contra! h
    have hzero : hcnSeq (i+1)=0 := by rw [hd,h,Nat.sInf_empty]
    rw [ha,hzero,Nat.zero_div] at hp
    exact Nat.not_prime_zero hp
  have hm : hcnSeq (i+1) ∈ C := hd ▸ Nat.sInf_mem hC
  obtain ⟨hhn,hdiv,hlt⟩ := hm
  refine ⟨hhn,hlt,?_,fun m h h' h'' => hd ▸ Nat.sInf_le (show m ∈ C from ⟨h,h',h''⟩)⟩
  rw [ha,mul_comm,Nat.div_mul_cancel hdiv]
theorem record_chain (allP : ∀ n : ℕ, 1 ≤ n → Nat.Prime (a n)) :
    (∀ i, IsHCN (hcnSeq i)) ∧ StrictMono hcnSeq := by
  constructor
  · intro i
    cases i with
    | zero =>
      change IsHCN 1
      exact ⟨by decide, fun k h h' => by omega⟩
    | succ i => exact (prime_step (allP _ (by omega))).1
  · exact strictMono_nat_of_lt_succ fun i => (prime_step (allP _ (by omega))).2.1
/-- A bounded family closed under every prime minimum successor refutes the full assertion.
The family need only contain the path that would exist under the prime-ratio assumption. -/
theorem disproved_by_bounded_family (S : ℕ → Prop) (B : ℕ) (base : S 1)
    (bound : ∀ n, S n → n ≤ B)
    (closed : ∀ n p, S n → IsHCN n → p.Prime → IsHCN (n*p) →
      (∀ m, IsHCN m → n ∣ m → n < m → n*p ≤ m) → S (n*p)) :
    ¬ (∀ n : ℕ, 1 ≤ n → Nat.Prime (a n)) := by
  intro h
  obtain ⟨hc,hs⟩ := record_chain h
  have mem : ∀ i, S (hcnSeq i) := by
    intro i
    induction i with
    | zero => exact base
    | succ i ih =>
      have hp:=h (i+1) (by omega)
      obtain ⟨ht,_,e,hmin⟩ := prime_step hp
      rw [e] at ht hmin ⊢
      exact closed _ _ ih (hc i) hp ht hmin
  have hlarge : B+1 ≤ hcnSeq (B+1) := hs.id_le (B+1)
  have hsmall := bound _ (mem (B+1))
  omega
end HCNStructure
end

section
namespace HCNStructure
noncomputable section
open OMA.S_oeis_a351627
/-- Raising the first exponent or a strict drop is the only possible
prime multiplication which preserves the highly composite property. -/
def slots (es : List ℕ) : List ℕ :=
  (List.range (es.length+1)).filter (fun i =>
    decide (i=0 ∨ exponent es i < exponent es (i-1)))
theorem child_in_slots (es : List ℕ) {p : ℕ} (hp : p.Prime) (child : Record (value es*p)) :
    ∃ i ∈ slots es, primeAt i = p ∧ value (raise i es) = value es*p := by
  let i := Nat.count Nat.Prime p
  have hpi : primeAt i=p := Nat.nth_count hp
  rw [← hpi] at child
  have ht (j : ℕ) (hji : j < i) : exponent es i < exponent es j := by
    simpa only [factor_value] using raise_head child hji
  have bound : i ≤ es.length := by
    by_contra! h
    have hbad := ht _ h
    simp [exponent] at hbad
  have ok : i=0 ∨ exponent es i < exponent es (i-1) := by
    by_cases h : i=0
    · exact Or.inl h
    · exact Or.inr (ht _ (by omega))
  refine ⟨i,?_,hpi,?_⟩
  · simpa [slots,ok] using Nat.lt_succ_of_le bound
  · rw [value_raise es bound,hpi]
theorem not_record_of_profile_witness (candidate w : List ℕ)
    (hval : value w < value candidate) (hτ : count candidate ≤ count w) :
    ¬ Record (value candidate) := by
  intro h
  have hh := h.2 _ hval (value_pos w)
  rw [tau_value,tau_value] at hh
  omega
/-- Each row supplies a verified larger HCN multiple as an upper bound on
the actual minimum. Only HCN prime children at or below that bound have to be
routed. The terminal row has no HCN prime child. -/
theorem refute_by_profile_path (rows : ℕ → List ℕ) (stop : ℕ)
    (base : value (rows 0)=1)
    (hint : ∀ j < stop, Record (value (rows (j+1))) ∧
      value (rows j) ∣ value (rows (j+1)) ∧ value (rows j)<value (rows (j+1)))
    (route : ∀ j < stop, ∀ i ∈ slots (rows j),
      Record (value (raise i (rows j))) →
      value (raise i (rows j)) ≤ value (rows (j+1)) →
      value (raise i (rows j)) = value (rows (j+1)))
    (terminal : ∀ i ∈ slots (rows stop), ¬ Record (value (raise i (rows stop)))) :
    ¬ (∀ n : ℕ, 1 ≤ n → Nat.Prime (a n)) := by
  intro allP
  have path : ∀ j ≤ stop, hcnSeq j = value (rows j) := by
    intro j
    induction j with
    | zero => exact fun _ => base.symm
    | succ j ih =>
      intro hj
      have prev:=ih (by omega)
      obtain ⟨hc,_,hm,hmin⟩ := prime_step (allP (j+1) (by omega))
      obtain ⟨hn,hd,hl⟩ := hint j (by omega)
      rw [prev] at hmin hm
      have ub:=hmin _ hn hd hl
      have hc' : Record (value (rows j)*a (j+1)) := hm ▸ hc
      obtain ⟨i,hi,_,e⟩ := child_in_slots (rows j) (allP _ (by omega)) hc'
      have eq : value (raise i (rows j)) = hcnSeq (j+1) := e.trans hm.symm
      exact eq.symm.trans (route j (by omega) i hi (eq.symm ▸ hc) (eq.symm ▸ ub))
  obtain ⟨hc,_,hm,_⟩ := prime_step (allP (stop+1) (by omega))
  rw [path stop le_rfl] at hm
  have hc' : Record (value (rows stop)*a (stop+1)) := hm ▸ hc
  obtain ⟨i,hi,_,e⟩ := child_in_slots (rows stop) (allP _ (by omega)) hc'
  exact terminal i hi (e.symm ▸ hc')
end
end HCNStructure
end

section
namespace HCNStructure
open OMA.S_oeis_a351627
/-- On unanchored rows, all possible prime children except the designated next
row must fail the record test. Hence no positive HCN certificate is needed for
that row. On anchored rows the certified upper bound comes from the sInf minimum. -/
theorem refute_by_sparse_profile_path
    (rows : ℕ → List ℕ) (stop : ℕ) (anchor : ℕ → Bool)
    (base : value (rows 0)=1)
    (hint : ∀ j < stop, anchor j = true → Record (value (rows (j+1))) ∧
      value (rows j) ∣ value (rows (j+1)) ∧ value (rows j) < value (rows (j+1)))
    (route : ∀ j < stop, ∀ i ∈ slots (rows j),
      Record (value (raise i (rows j))) →
      (anchor j = true → value (raise i (rows j)) ≤ value (rows (j+1))) →
      value (raise i (rows j)) = value (rows (j+1)))
    (terminal : ∀ i ∈ slots (rows stop), ¬ Record (value (raise i (rows stop)))) :
    ¬ (∀ n : ℕ, 1 ≤ n → Nat.Prime (a n)) := by
  intro allP
  have path : ∀ j ≤ stop, hcnSeq j = value (rows j) := by
    intro j
    induction j with
    | zero => exact fun _ => base.symm
    | succ j ih =>
      intro hj
      have prev:=ih (by omega)
      obtain ⟨hc,_,hm,hmin⟩ := prime_step (allP (j+1) (by omega))
      rw [prev] at hmin hm
      have hc' : Record (value (rows j)*a (j+1)) := hm ▸ hc
      obtain ⟨i,hi,_,e⟩ := child_in_slots (rows j) (allP _ (by omega)) hc'
      have eq : value (raise i (rows j)) = hcnSeq (j+1) := e.trans hm.symm
      refine eq.symm.trans (route j (by omega) i hi (eq.symm ▸ hc) ?_)
      intro chosen
      obtain ⟨hn,hd,hl⟩ := hint j (by omega) chosen
      exact eq.symm ▸ hmin _ hn hd hl
  obtain ⟨hc,_,hm,_⟩ := prime_step (allP (stop+1) (by omega))
  rw [path stop le_rfl] at hm
  have hc' : Record (value (rows stop)*a (stop+1)) := hm ▸ hc
  obtain ⟨i,hi,_,e⟩ := child_in_slots (rows stop) (allP _ (by omega)) hc'
  exact terminal i hi (e.symm ▸ hc')
end HCNStructure
end

section
namespace HCNStructure
private theorem col_step (e : ℕ) (es : List ℕ) (j : ℕ) :
    col (e::es) j = (if j ≤ e then 1 else 0) + col es j := by
  by_cases h : j ≤ e <;> simp [col,h,Nat.add_comm]
/-- For a positive column number, an entry is in the Ferrers column exactly when
its row lies before the column width. Zero padding after the rows is built in. -/
theorem below_col_iff {es : List ℕ} (hv : Valid es) (i j : ℕ) (hj : 0 < j) :
    i < col es j ↔ j ≤ exponent es i := by
  induction es generalizing i with
  | nil => simp [col,exponent,hj.not_ge]
  | cons e es ih =>
    have ht : Valid es :=
      ⟨fun x hx => hv.1 x (List.mem_cons_of_mem e hx),hv.2.tail⟩
    by_cases h : j ≤ e
    · rw [col_step,if_pos h]
      cases i with
      | zero => simp [exponent,h]
      | succ i => simpa [exponent, Nat.add_comm] using ih ht i
    · have hz := col_zero_of_head_lt (e::es) hv (show (e::es).headD 0 < j by simpa using lt_of_not_ge h)
      have hzt : col es j = 0 := by simpa [col_step,h] using hz
      rw [hz]
      cases i with
      | zero => simp [exponent,h]
      | succ i =>
        have hno : ¬ j ≤ exponent es i := by rw [← ih ht i,hzt]; omega
        simpa [exponent] using hno
theorem slot_width {es : List ℕ} (hv : Valid es) {i : ℕ} (hi : i ∈ slots es) :
    col es (exponent es i+1) = i ∧
      (exponent es i = 0 ∨ i < col es (exponent es i)) := by
  have ok : i=0 ∨ exponent es i < exponent es (i-1) := by
    simpa using (List.mem_filter.mp hi).2
  have hnot : ¬ i < col es (exponent es i+1) := by
    rw [below_col_iff hv _ _ (by omega)]
    omega
  constructor
  · rcases ok with rfl|hlt
    · omega
    · have hprev := (below_col_iff hv (i-1) (exponent es i+1) (by omega)).2 hlt
      omega
  · by_cases h : exponent es i=0
    · exact Or.inl h
    · exact Or.inr ((below_col_iff hv _ _ (by omega)).2 le_rfl)
theorem col_raise (es : List ℕ) {i : ℕ} (hi : i ≤ es.length) (j : ℕ) (hj : 0<j) :
    col (raise i es) j = col es j + (if j = exponent es i+1 then 1 else 0) := by
  induction es generalizing i with
  | nil =>
    have : i=0 := by simpa using hi
    subst i
    by_cases he : j=1
    · subst j; simp [raise,col,exponent]
    · have hn : ¬j≤1 := by omega
      simp [raise,col,exponent,he,hn]
  | cons e es ih =>
    cases i with
    | zero =>
      change col ((e+1)::es) j = col (e::es) j + (if j=e+1 then 1 else 0)
      rw [col_step,col_step]
      by_cases hl : j ≤ e
      · have hl' : j ≤ e+1 := by omega
        have he : j ≠ e+1 := by omega
        simp [hl,hl',he]
      · by_cases he : j=e+1
        · subst j; simp [Nat.add_comm]
        · have hl' : ¬ j ≤ e+1 := by omega
          simp [hl,hl',he]
    | succ i =>
      change col (e :: raise i es) j = col (e::es) j + (if j=exponent es i+1 then 1 else 0)
      rw [col_step,col_step, ih (by simpa using hi), Nat.add_assoc]
theorem exponent_le_height {es : List ℕ} (hv : Valid es) (i : ℕ) :
    exponent es i ≤ es.headD 0 := by
  by_contra! h
  have hpos : 0 < exponent es i := by omega
  have hlt := (below_col_iff hv i _ hpos).2 le_rfl
  rw [col_zero_of_head_lt _ hv h] at hlt
  omega
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
/-- The low six bits give the outgoing column and the positive-anchor flag.
The next 180 bits select twenty signed templates; the rest are column widths. -/
def outgoing (r : ℕ) : ℕ := r % 32
def hasAnchor (r : ℕ) : Bool := decide (32 ≤ r % 64)
def packetWidths (r : ℕ) := unpack 2048 20 (r / 64 / 512^20)
def packetCodes (r : ℕ) := unpack 512 20 (r / 64)
def nextIndex (r : ℕ) : Option ℕ :=
  if outgoing r < 20 then some (widthAt (packetWidths r) (outgoing r)) else none
private theorem unpack_length (b k n : ℕ) : (unpack b k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [unpack,ih]
/-- The complete kernel check for one packet. -/
noncomputable def checkedRow (r : ℕ) : Bool :=
  descends (packetWidths r) 1275 && (Nat.beq (widthAt (packetWidths r) 19) 0 &&
    (List.range 20).all (treeTest (packetWidths r) (packetCodes r) (nextIndex r) (hasAnchor r)))
/-- If the exponent at a prime slot equals the padded height, the last
column would have to be nonempty. -/
private theorem slot_level {ws : List ℕ} (hs : ws.Pairwise (· ≥ ·)) (hL : ws.length=20)
    (hz : widthAt ws 19 = 0) {i : ℕ} (hi : i ∈ slots (fromColumns ws)) :
    ∃ l < ws.length, widthAt ws l = i ∧ boundary ws l = true := by
  let es := fromColumns ws
  let l := exponent es i
  obtain ⟨he,hprev⟩ := slot_width (fromColumns_valid ws) hi
  have heq : widthAt ws l = i := by simpa only [l,es,widthAt,fromColumns_col ws hs] using he
  have hbound : l ≤ 20 := by
    have e := exponent_le_height (fromColumns_valid ws) i
    have height : (fromColumns ws).headD 0 ≤ ws.length := by
      generalize hz' : fromColumns ws = ex
      cases ex with
      | nil => simp
      | cons a as =>
        apply fromColumns_height ws a
        rw [hz']; simp
    change exponent (fromColumns ws) i ≤ 20
    omega
  have small : l < 20 := by
    by_contra! hn
    have e : exponent (fromColumns ws) i = 20 := by change l=20; omega
    rcases hprev with h|h
    · omega
    · rw [e, show (20:ℕ)=19+1 by decide,fromColumns_col ws hs 19] at h
      change i < widthAt ws 19 at h
      omega
  refine ⟨l,by omega,heq,?_⟩
  apply decide_eq_true
  rcases hprev with h|h
  · exact Or.inl h
  · by_cases z : l=0
    · exact Or.inl z
    · right
      have eq : exponent (fromColumns ws) i = (l-1)+1 := by change l = (l-1)+1; omega
      rw [eq,fromColumns_col ws hs (l-1)] at h
      rw [heq]
      exact h
theorem packet_permitted {r : ℕ} (h : checkedRow r = true)
    {i : ℕ} (hi : i ∈ slots (fromColumns (packetWidths r)))
    (hr : Record (value (fromColumns (packetWidths r))*primeAt i)) :
    permitted (nextIndex r) (hasAnchor r) i = true := by
  simp only [checkedRow,Bool.and_eq_true] at h
  obtain ⟨hb,hz,hc⟩ := h
  have sorted := (descends_sound hb).1
  have hlen : (packetWidths r).length = 20 := unpack_length ..
  obtain ⟨l,hl,he,hB⟩ := slot_level sorted hlen (Nat.eq_of_beq_eq_true hz) hi
  rw [←he] at hr ⊢
  exact permitted_of_record sorted (List.all_eq_true.mp hc l (List.mem_range.mpr (hlen ▸ hl))) hl hB hr
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
/-- Restore each packet's widths from the first packet and the succession of
single-cell moves. Independent adjacency tests below validate every such move. -/
def expandChunk : ℕ → List ℕ → List ℕ
  | _, [] => []
  | w, data :: tail =>
    (w * (512^20 * 64) + data) :: expandChunk (w+2048^(outgoing data)) tail
def link (a b : ℕ) : Bool :=
  decide (outgoing a < (packetWidths a).length) &&
    (packetWidths b == (packetWidths a).modify (outgoing a) Nat.succ)
def linked : List ℕ → Bool
  | [] | [_] => true
  | a :: b :: tail => link a b && linked (b :: tail)
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope OMA.S_oeis_a351627
private lemma packet_sorted {r : ℕ} (h : checkedRow r = true) :
    (packetWidths r).Pairwise (· ≥ ·) := by
  simp only [checkedRow,Bool.and_eq_true] at h
  exact (descends_sound h.1).1
private lemma link_mass {r s : ℕ} (hr : checkedRow r = true) (hs : checkedRow s = true)
    (hl : link r s = true) :
    value (fromColumns (packetWidths s)) = value (fromColumns (packetWidths r)) *
      primeAt (widthAt (packetWidths r) (outgoing r)) := by
  obtain ⟨ho,he⟩ := Bool.and_eq_true_iff.mp hl
  have hpos := of_decide_eq_true ho
  have eq := eq_of_beq he
  rw [value_fromColumns _ (packet_sorted hs),eq,mass_add_cell _ hpos,
      value_fromColumns _ (packet_sorted hr)]
theorem refute_by_packets (pack : ℕ → ℕ) (stop : ℕ)
    (base : value (fromColumns (packetWidths (pack 0))) = 1)
    (checks : ∀ j ≤ stop, checkedRow (pack j) = true)
    (links : ∀ j < stop, link (pack j) (pack (j+1)) = true)
    (terminalCode : 20 ≤ outgoing (pack stop))
    (anchors : ∀ j < stop, hasAnchor (pack j) = true →
        Record (value (fromColumns (packetWidths (pack (j+1)))))) :
    ¬ (∀ k : ℕ, 1 ≤ k → Nat.Prime (a k)) := by
  apply refute_by_sparse_profile_path (fun j => fromColumns (packetWidths (pack j)))
    stop (fun j => hasAnchor (pack j)) base
  · intro j hj hpos
    refine ⟨anchors j hj hpos, ?_, ?_⟩
    · rw [link_mass (checks j hj.le) (checks _ (by omega)) (links j hj)]
      exact dvd_mul_right _ _
    · rw [link_mass (checks j hj.le) (checks _ (by omega)) (links j hj)]
      exact lt_mul_of_one_lt_right (value_pos _) (primeAt_prime _).one_lt
  · intro j hj i hi hrec upper
    have hbound : i ≤ (fromColumns (packetWidths (pack j))).length := by
      exact Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_filter.mp hi).1)
    have hchild := value_raise (fromColumns (packetWidths (pack j))) hbound
    rw [hchild] at hrec upper ⊢
    have h_allow := packet_permitted (checks j hj.le) hi hrec
    have link' := links j hj
    have ho := of_decide_eq_true (Bool.and_eq_true_iff.mp link').1
    have ho20 : outgoing (pack j) < 20 := by
      have hh : (packetWidths (pack j)).length = 20 := by
        generalize eq : pack j / 64 / 512^20 = n
        change (unpack 2048 20 (pack j/64/512^20)).length = 20
        rw [eq]
        generalize hk : 20 = k
        clear hk eq
        induction k generalizing n with
        | zero => rfl
        | succ k ih => simp [unpack,ih]
      simpa only [hh] using ho
    have after := link_mass (checks j hj.le) (checks _ (by omega)) link'
    rw [nextIndex,if_pos ho20,permitted] at h_allow
    rcases of_decide_eq_true h_allow with h | ⟨ha,hlt⟩
    · rw [after,h]
    · have hle := upper ha
      rw [after] at hle
      exact ((not_lt_of_ge hle) (Nat.mul_lt_mul_of_pos_left (primeAt_strict hlt) (value_pos _))).elim
  · intro i hi hrec
    have hbound : i ≤ (fromColumns (packetWidths (pack stop))).length :=
      Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_filter.mp hi).1)
    rw [value_raise _ hbound] at hrec
    have k := packet_permitted (checks stop le_rfl) hi hrec
    simp [nextIndex,not_lt.mpr terminalCode,permitted] at k
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope OMA.S_oeis_a351627
def covered (anchors : List (List ℕ)) : List ℕ → Bool
  | [] | [_] => true
  | r :: s :: tail =>
    (!hasAnchor r || anchors.contains (packetWidths s)) && covered anchors (s::tail)
private theorem linked_get {xs : List ℕ} (hx : linked xs = true) {i : ℕ}
    (hi : i+1 < xs.length) : link (xs[i]?.getD 0) (xs[i+1]?.getD 0) = true := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons r rest ih =>
    cases rest with
    | nil => simp at hi
    | cons s tail =>
      have hh := Bool.and_eq_true_iff.mp hx
      cases i with
      | zero => simpa using hh.1
      | succ j =>
        have small : j+1 < (s::tail).length := by simpa using hi
        exact ih hh.2 small
private theorem covered_get {anchors : List (List ℕ)} {xs : List ℕ}
    (hx : covered anchors xs = true) {i : ℕ} (hi : i+1 < xs.length)
    (ha : hasAnchor (xs[i]?.getD 0) = true) :
    packetWidths (xs[i+1]?.getD 0) ∈ anchors := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons r rest ih =>
    cases rest with
    | nil => simp at hi
    | cons s tail =>
      have hh := Bool.and_eq_true_iff.mp hx
      cases i with
      | zero =>
        have hA : hasAnchor r = true := ha
        simpa [hA] using hh.1
      | succ j =>
        have small : j+1 < (s::tail).length := by simpa using hi
        exact ih hh.2 small ha
theorem refute_by_packet_list (xs : List ℕ) (stop : ℕ) (anchors : List (List ℕ))
    (hLen : xs.length = stop+1)
    (hbase : value (fromColumns (packetWidths (xs[0]?.getD 0))) = 1)
    (hchecked : xs.all checkedRow = true) (hlinked : linked xs = true)
    (hterminal : 20 ≤ outgoing (xs[stop]?.getD 0))
    (hcover : covered anchors xs = true)
    (hrecords : ∀ w ∈ anchors, Record (value (fromColumns w))) :
    ¬ (∀ k : ℕ, 1 ≤ k → Nat.Prime (a k)) := by
  refine refute_by_packets (fun i => xs[i]?.getD 0) stop hbase ?_ ?_ hterminal ?_
  · intro j hj
    have hj' : j < xs.length := by omega
    rw [List.getElem?_eq_getElem hj']
    exact List.all_eq_true.mp hchecked _ (List.getElem_mem hj')
  · intro j hj
    exact linked_get (i:=j) hlinked (by omega)
  · intro j hj ha
    exact hrecords _ (covered_get (i:=j) hcover (by omega) ha)
end HCNStructure
end

section
namespace HCNEnvelope
open Finset
structure Window where
  opt : ℕ
  lo : ℕ
  costs : List ℕ
  deriving Repr, DecidableEq
def Window.cost (r : Window) (B n : ℕ) : ℕ :=
  if n < r.lo then B+1 else r.costs[n-r.lo]?.getD (B+1)
def Window.layer (r : Window) (P : ℕ → ℕ) (B j : ℕ) : Layer :=
  ⟨j,(List.range r.costs.length).map fun i =>
    ⟨r.lo+i, r.cost B (r.lo+i), P (r.lo+i)⟩⟩
theorem Window.mem_layer (r : Window) (P : ℕ → ℕ) {B n j : ℕ}
    (h : r.cost B n ≤ B) :
    (⟨n,r.cost B n,P n⟩ : Choice) ∈ (r.layer P B j).choices := by
  by_cases hl : n < r.lo
  · simp [Window.cost,hl] at h
  · have hi : n-r.lo < r.costs.length := by
      by_contra! hn
      simp [Window.cost,hl,List.getElem?_eq_none (by omega : r.costs.length ≤ n-r.lo)] at h
    have he : r.lo + (n-r.lo) = n := by omega
    exact List.mem_map.mpr ⟨n-r.lo,List.mem_range.mpr hi,by simp [he]⟩
def windows (table : ℕ → Window) (P : ℕ → ℕ) (B : ℕ) : ℕ → List Layer
  | 0 => []
  | j+1 => (table (j+1)).layer P B (j+1) :: windows table P B j
def widthMass (P L : ℕ → ℕ) (J : ℕ) : ℕ := ∏ i ∈ Finset.range J, P (L (i+1))
def widthCount (L : ℕ → ℕ) (J : ℕ) : ℕ := ∏ i ∈ Finset.range J, (i+2)^(L (i+1)-L (i+2))
def totalCost (table : ℕ → Window) (B : ℕ) (L : ℕ → ℕ) (J : ℕ) : ℕ :=
  ∑ i ∈ Finset.range J, (table (i+1)).cost B (L (i+1))
theorem path_of_budget (table : ℕ → Window) (P L : ℕ → ℕ) (B J : ℕ)
    (hmono : Antitone L) {available : ℕ} (hAvail : available ≤ B)
    (hs : totalCost table B L J ≤ available) (w t : ℕ) :
    Path (windows table P B J) (L (J+1)) available w t
      (w*widthMass P L J) (t*widthCount L J) := by
  induction J generalizing available w t with
  | zero => simpa [windows,widthMass,widthCount] using (Path.nil (L 1) available w t)
  | succ J ih =>
    let c : Choice := ⟨L (J+1),(table (J+1)).cost B (L (J+1)),P (L (J+1))⟩
    have hsum : totalCost table B L J + c.cost ≤ available := by
      simpa [totalCost,c,Finset.sum_range_succ] using hs
    have hc : c ∈ ((table (J+1)).layer P B (J+1)).choices :=
      Window.mem_layer _ _ (show c.cost ≤ B by omega)
    have hnext := ih (available := available-c.cost) (by omega) (by omega)
      (w*c.factor) (t*(J+2)^(c.width-L (J+2)))
    have hstep := Path.cons c hc (hmono (by omega : J+1 ≤ J+2)) (show c.cost ≤ available by omega) hnext
    simpa only [windows,Window.layer,c,widthMass,widthCount,Finset.prod_range_succ,
      Nat.add_assoc,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hstep
theorem check_widths (table : ℕ → Window) (P L : ℕ → ℕ) (B J W T : ℕ)
    (hmono : Antitone L) (hlast : L (J+1) = 0)
    (hb : totalCost table B L J ≤ B)
    (hc : passes W T (windows table P B J) 0 B 1 1 = true) :
    W ≤ widthMass P L J ∨ widthCount L J < T := by
  have h := path_of_budget table P L B J hmono (le_refl B) hb 1 1
  rw [hlast] at h
  simpa using passes_sound h hc
end HCNEnvelope
end

section
namespace HCNEnvelope
def divisionPoint (T t prev lo hi : ℕ) : ℕ :=
  min (hi+1) (max lo (if T ≤ t then prev else prev + ((T-1)/t).log2 + 1))
def terminal (T t prev lo hi w : ℕ) (threshold : ℕ → ℕ) : Bool :=
  let pivot := divisionPoint T t prev lo hi
  decide ((pivot ≤ prev ∨ pivot ≤ lo ∨ t * 2^(pivot-1-prev) < T) ∧
    (hi < pivot ∨ threshold pivot ≤ w))
/-- The single pivot splits the unit-exponent layer into small counts and large values.
Its formula is a search heuristic; the two checked inequalities suffice for soundness. -/
theorem terminal_sound {T t prev lo hi w W n : ℕ} (F P : ℕ → ℕ)
    (hp : Monotone P) (hne : lo ≤ hi)
    (hF : ∀ i, lo ≤ i → i ≤ hi → W ≤ F i * P i)
    (hprev : prev ≤ n) (hnlo : lo ≤ n) (hnhi : n ≤ hi)
    (h : terminal T t prev lo hi w F = true) : W ≤ w * P n ∨ t * 2^(n-prev) < T := by
  let p := divisionPoint T t prev lo hi
  change decide ((p ≤ prev ∨ p ≤ lo ∨ t*2^(p-1-prev) < T) ∧ (hi<p ∨ F p≤w)) = true at h
  obtain ⟨hl,hr⟩ := of_decide_eq_true h
  have hpLo : lo ≤ p := by dsimp [p,divisionPoint];omega
  rcases le_or_gt p n with hpn | hpn
  · apply Or.inl
    have hpf : F p ≤ w := hr.resolve_left (by omega)
    exact (hF p hpLo (by omega)).trans (Nat.mul_le_mul hpf (hp hpn))
  · apply Or.inr
    have hlast := (hl.resolve_left (by omega)).resolve_left (by omega)
    exact (Nat.mul_le_mul_left t (Nat.pow_le_pow_right (by decide : 0<2) (show n-prev≤p-1-prev by omega))).trans_lt hlast
def accelerated (W T B : ℕ) (P F : ℕ → ℕ) (table : ℕ → Window) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, w,t => decide (W ≤ w ∨ t<T)
  | 1, prev, _, w,t =>
    terminal T t prev (table 1).lo ((table 1).lo+(table 1).costs.length-1) w F
  | j+2, prev, rem, w,t =>
    ((table (j+2)).layer P B (j+2)).choices.all fun c =>
      if prev ≤ c.width ∧ c.cost ≤ rem then
        accelerated W T B P F table (j+1) c.width (rem-c.cost)
          (w*c.factor) (t*(j+3)^(c.width-prev))
      else true
theorem accelerated_sound (W T B : ℕ) (P F : ℕ → ℕ) (table : ℕ → Window) (j : ℕ)
    (hp : Monotone P) (hne : 0<(table 1).costs.length)
    (hF : ∀ i, (table 1).lo ≤ i → i < (table 1).lo+(table 1).costs.length → W ≤ F i * P i)
    (prev rem w t : ℕ) :
    accelerated W T B P F table j prev rem w t = true →
    passes W T (windows table P B j) prev rem w t = true := by
  induction j generalizing prev rem w t with
  | zero => exact id
  | succ j ih =>
    cases j with
    | zero =>
      intro h
      let r := table 1
      apply List.all_eq_true.mpr
      intro c hc
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
      have hi' : i < r.costs.length := List.mem_range.mp hi
      dsimp only
      split
      next hg =>
        have hres := terminal_sound F P hp
          (show r.lo ≤ r.lo+r.costs.length-1 by omega) (fun i hl hu => hF i hl (by change i < r.lo + r.costs.length; omega))
          hg.1 (show r.lo ≤ r.lo + i by omega) (show r.lo+i ≤ r.lo+r.costs.length-1 by omega) h
        simpa [windows,passes,r,Window.layer] using hres
      next => rfl
    | succ j =>
      intro h
      apply List.all_eq_true.mpr
      intro c hc
      have hstep := List.all_eq_true.mp h c hc
      split
      next hg =>
        simp only [hg,if_true] at hstep
        exact ih _ _ _ _ hstep
      next => rfl
/-- Run through the widths `n`, `n+1`, ... of one layer and test those that fit. -/
noncomputable def scanLayer (next : ℕ → ℕ → Bool) (prev rem : ℕ) (costs : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun c _ ih n =>
    Bool.and (Bool.rec (motive := fun _ => Bool) true
      (Bool.rec (motive := fun _ => Bool) true (next n c) (Nat.ble c rem)) (Nat.ble prev n)) (ih (Nat.succ n))) costs
theorem scanLayer_sound (next : ℕ → ℕ → Bool) (prev rem : ℕ) (costs : List ℕ) (n : ℕ)
    (h : scanLayer next prev rem costs n = true) (i : ℕ) (hi : i < costs.length)
    (hp : prev ≤ n+i) (hr : costs[i] ≤ rem) : next (n+i) costs[i] = true := by
  induction costs generalizing n i with
  | nil => simp at hi
  | cons c cs ih =>
    have h' : (Bool.rec (motive := fun _ => Bool) true
        (Bool.rec (motive := fun _ => Bool) true (next n c) (Nat.ble c rem)) (Nat.ble prev n) : Bool) = true ∧
        scanLayer next prev rem cs (n+1) = true := Bool.and_eq_true_iff.mp h
    cases i with
    | zero =>
      have e1 : Nat.ble prev n = true := Nat.ble_eq.mpr (by simpa using hp)
      have e2 : Nat.ble c rem = true := Nat.ble_eq.mpr (by simpa using hr)
      have hh := h'.1
      rw [e1, e2] at hh
      simpa using hh
    | succ i =>
      have hh := ih (n+1) h'.2 i (by simpa using hi) (by omega) (by simpa using hr)
      rw [show n+1+i = n+(i+1) by omega] at hh
      simpa using hh
def pivotTest (T t prev lo hi w : ℕ) (threshold : ℕ → ℕ) (p : ℕ) : Bool :=
  (Nat.ble p prev || (Nat.ble p lo || Nat.blt (Nat.mul t (Nat.pow 2 (Nat.sub (Nat.sub p 1) prev))) T)) &&
    (Nat.blt hi p || Nat.ble (threshold p) w)
/-- The terminal test. The recursor reduces the pivot to a numeral before it is used. -/
noncomputable def leafTest (T t prev lo hi w : ℕ) (threshold : ℕ → ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) (pivotTest T t prev lo hi w threshold 0)
    (fun k _ => pivotTest T t prev lo hi w threshold (Nat.succ k)) (divisionPoint T t prev lo hi)
theorem leafTest_eq (T t prev lo hi w : ℕ) (threshold : ℕ → ℕ) :
    leafTest T t prev lo hi w threshold = terminal T t prev lo hi w threshold := by
  have e : leafTest T t prev lo hi w threshold =
      pivotTest T t prev lo hi w threshold (divisionPoint T t prev lo hi) := by
    unfold leafTest
    cases divisionPoint T t prev lo hi <;> rfl
  rw [e, Bool.eq_iff_iff]
  simp only [pivotTest, terminal, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, decide_eq_true_eq]
  rfl
/-- `accelerated` for `j+1` layers, written with direct recursion. -/
noncomputable def walk (T : ℕ) (P F : ℕ → ℕ) (table : ℕ → Window) (j : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
    (fun prev _ w t => leafTest T t prev (table 1).lo ((table 1).lo+(table 1).costs.length-1) w F)
    (fun j ih prev rem w t => scanLayer (fun n c =>
      ih n (Nat.sub rem c) (Nat.mul w (P n)) (Nat.mul t (Nat.pow (j+3) (Nat.sub n prev))))
      prev rem (table (j+2)).costs (table (j+2)).lo) j
theorem walk_sound (W T B : ℕ) (P F : ℕ → ℕ) (table : ℕ → Window) (j prev rem w t : ℕ)
    (h : walk T P F table j prev rem w t = true) :
    accelerated W T B P F table (j+1) prev rem w t = true := by
  induction j generalizing prev rem w t with
  | zero => exact (leafTest_eq ..).symm.trans h
  | succ j ih =>
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    have hi : i < (table (j+2)).costs.length := List.mem_range.mp hi
    have hcost : (table (j+2)).cost B ((table (j+2)).lo+i) = (table (j+2)).costs[i] := by
      simp [Window.cost, hi]
    dsimp only
    split
    next hg =>
      obtain ⟨hg1, hg2⟩ := hg
      have hh := ih _ _ _ _ (scanLayer_sound _ _ _ _ _ h i hi hg1 (by rw [← hcost]; exact hg2))
      rw [hcost]
      exact hh
    next => rfl
end HCNEnvelope
end

section
namespace HCNEnvelope
open Finset HCNStructure
def extendedOpt (tab : ℕ → Window) (J j : ℕ) : ℕ := if j ≤ J then (tab j).opt else 0
def extendedCost (tab : ℕ → Window) (J B j n : ℕ) : ℕ :=
  if j ≤ J then (tab j).cost B n else if j = J+1 ∧ 0<n then B+1 else 0
def extendedUpper (upper : ℕ → ℕ) (J j : ℕ) : ℕ := if j ≤ J then upper j else 0
lemma sum_upper_extend (upper : ℕ → ℕ) (J N : ℕ) (hJN : J≤N) :
    ∑ i ∈ range N, extendedUpper upper J (i+1) = ∑ i ∈ range J, upper (i+1) := by
  calc
    _ = ∑ i ∈ range J, extendedUpper upper J (i+1) :=
      (Finset.sum_subset (Finset.range_mono hJN) (fun i hi hnot => by
        simp only [Finset.mem_range, not_lt] at hnot
        simp [extendedUpper,show ¬ i+1 ≤ J by omega])).symm
    _ = _ := Finset.sum_congr rfl (fun i hi => by
      have := Finset.mem_range.mp hi
      simp [extendedUpper,show i+1≤J by omega])
lemma profile_loss (es : List ℕ) (hv : Valid es) (N : ℕ) (hN : es.headD 0 ≤ N)
    (a b : ℕ) (opt : ℕ → ℕ) :
    (∏ i ∈ range N, columnLoss primorialByIndex a b (i+1) (opt (i+1)) (col es (i+1))) =
    loss a b (value es) (count es)
      (∏ i ∈ range N, (primorialByIndex (opt (i+1)) : ℚ))
      (∏ i ∈ range N, increment (i+1) ^ opt (i+1)) := by
  unfold columnLoss
  rw [loss_product]
  congr 1
  · rw [← Nat.cast_prod]; exact_mod_cast (value_columns es N hv hN).symm
  · rw [count_ratios es N hv hN]
    apply Finset.prod_congr rfl
    intro i hi
    congr 1
    unfold increment
    push_cast
    ring
theorem anchor_sound (es target : List ℕ) (he : Valid es) (ht : Valid target)
    (a b B J K : ℕ) (ha : a ≠ 0) (tab : ℕ → Window) (upper : ℕ → ℕ)
    (R : ℚ) (hR : 1<R)
    (hwidth : ∀ j, col es j ≤ K)
    (hmax : target.headD 0 ≤ J)
    (hbudget : ∑ i ∈ range J, upper (i+1) ≤ B)
    (hP : ∀ n, 0 < primorialByIndex n) (hT : 0 < count target)
    (hlower : ∀ j, 0<j → ∀ w, w≤K →
      R ^ extendedCost tab J B j w ≤ columnLoss primorialByIndex a b j (extendedOpt tab J j) w)
    (hupper : ∀ j, 0<j →
      columnLoss primorialByIndex a b j (extendedOpt tab J j) (col target j) ≤ R ^ extendedUpper upper J j)
    (check : passes (value target) (count target) (windows tab primorialByIndex B J) 0 B 1 1 = true) :
    value target ≤ value es ∨ count es < count target := by
  by_contra! h
  obtain ⟨hw, hc⟩ := h
  let N := max (J+1) (es.headD 0)
  have hJN : J < N := by dsimp [N]; omega
  have hen : es.headD 0 ≤ N := by dsimp [N]; omega
  have htn : target.headD 0 ≤ N := by omega
  have htotal :
      (∑ i ∈ range N, extendedCost tab J B (i+1) (col es (i+1))) <
        ∑ i ∈ range N, extendedUpper upper J (i+1) := by
    apply budget_of_smaller_loss (range N) hR _ _
      (fun i => columnLoss primorialByIndex a b (i+1) (extendedOpt tab J (i+1)) (col es (i+1)))
      (fun i => columnLoss primorialByIndex a b (i+1) (extendedOpt tab J (i+1)) (col target (i+1)))
    · exact fun i _ => hlower _ (by omega) _ (hwidth _)
    · exact fun i _ => (columnLoss_pos _ _ _ _ _ _ (by omega) hP).le
    · exact fun i _ => hupper _ (by omega)
    · rw [profile_loss es he N hen,profile_loss target ht N htn]
      apply loss_lt_of_competes a b ha (by positivity) (by exact_mod_cast hT) _ _ (by exact_mod_cast hw) (by exact_mod_cast hc)
      · exact Finset.prod_pos (fun i _ => by exact_mod_cast hP _)
      · exact Finset.prod_pos (fun i _ => pow_pos (increment_pos _ (by omega)) _)
  rw [sum_upper_extend upper J N hJN.le] at htotal
  have hsum : ∑ i ∈ range N, extendedCost tab J B (i+1) (col es (i+1)) ≤ B :=
    htotal.le.trans hbudget
  have last := Finset.single_le_sum
    (f := fun i => extendedCost tab J B (i+1) (col es (i+1))) (fun i _ => Nat.zero_le _)
    (Finset.mem_range.mpr hJN)
  have hz : col es (J+1) = 0 := by
    by_contra! hn
    have hex : extendedCost tab J B (J+1) (col es (J+1)) = B+1 := by
      simp [extendedCost,show ¬J+1≤J by omega,show 0<col es (J+1) by omega]
    rw [hex] at last
    exact (Nat.not_succ_le_self B) (last.trans hsum)
  have hh : es.headD 0 ≤ J := by
    cases es with
    | nil => simp
    | cons e tail =>
      by_contra! hn
      simp only [List.headD_cons] at hn
      have hv : e ∈ ((e::tail).filter (fun t => decide (J+1≤t))) :=
        List.mem_filter.mpr ⟨by simp, by simp [show J+1≤e by omega]⟩
      have hz' := List.eq_nil_of_length_eq_zero hz
      rw [hz'] at hv
      exact List.not_mem_nil hv
  have total : totalCost tab B (col es) J ≤ B := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (s := range J) (t := range N)
      (f := fun i => extendedCost tab J B (i+1) (col es (i+1))) (range_mono hJN.le) (fun _ _ _ => Nat.zero_le _)
    calc
      _ = ∑ i ∈ range J, extendedCost tab J B (i+1) (col es (i+1)) := Finset.sum_congr rfl (fun i hi => by
        have := Finset.mem_range.mp hi
        simp [extendedCost,show i+1≤J by omega])
      _ ≤ _ := hsub.trans hsum
  have outcome := check_widths tab primorialByIndex (col es) B J (value target) (count target) (col_antitone es) hz total check
  rw [show widthMass primorialByIndex (col es) J = value es from (value_columns es J he hh).symm,
    show widthCount (col es) J = count es from (count_runs es J he hh).symm] at outcome
  omega
end HCNEnvelope
end

section
namespace HCNEnvelope
open HCNStructure
def Window.hi (r : Window) : ℕ := r.lo + r.costs.length - 1
/-- Exactly the numeric facts that one stored exponent layer must validate. -/
structure CheckedWindow (P p : ℕ → ℕ) (a b B K j : ℕ) (R : ℚ)
    (r : Window) (tw upper : ℕ) : Prop where
  nonempty : 0 < r.costs.length
  le_opt : r.lo ≤ r.opt
  opt_le : r.opt ≤ r.hi
  left_support : 0 < r.opt → (p (r.opt-1):ℚ)^a ≤ (increment j)^b
  right_support : (increment j)^b ≤ (p r.opt:ℚ)^a
  inside : ∀ n, r.lo ≤ n → n ≤ r.hi → R^(r.cost B n) ≤ columnLoss P a b j r.opt n
  left_edge : 0<r.lo → R^(B+1) ≤ columnLoss P a b j r.opt (r.lo-1)
  right_edge : r.hi<K → R^(B+1) ≤ columnLoss P a b j r.opt (r.hi+1)
  target_upper : columnLoss P a b j r.opt tw ≤ R^upper
theorem CheckedWindow.lower {P p : ℕ → ℕ} {a b B K j : ℕ} {R : ℚ}
    {r : Window} {tw upper : ℕ} (H : CheckedWindow P p a b B K j R r tw upper)
    (hj : 0<j) (hP : ∀ k, 0<P k) (rec : ∀ k, P (k+1) = P k * p k) (hp : Monotone p)
    {n : ℕ} (hn : n ≤ K) : R^(r.cost B n) ≤ columnLoss P a b j r.opt n := by
  rcases lt_or_ge n r.lo with hlow | hlow
  · have hs := columnLoss_sides P p a b j r.opt hj hP rec hp H.left_support H.right_support
    simpa only [Window.cost,if_pos hlow] using
      outside_interval hs.1 hs.2 H.le_opt H.opt_le hn H.left_edge H.right_edge (Or.inl hlow)
  · rcases le_or_gt n r.hi with hhigh | hhigh
    · exact H.inside n hlow hhigh
    · have hs := columnLoss_sides P p a b j r.opt hj hP rec hp H.left_support H.right_support
      have hnone : r.costs[n-r.lo]? = none := List.getElem?_eq_none (by
        have hh:=hhigh;unfold Window.hi at hh;omega)
      simpa only [Window.cost,if_neg (Nat.not_lt.mpr hlow),hnone,Option.getD_none] using
        outside_interval hs.1 hs.2 H.le_opt H.opt_le hn H.left_edge H.right_edge (Or.inr hhigh)
theorem increment_antitone {j k : ℕ} (hj : 0<j) (hjk : j≤k) : increment k ≤ increment j := by
  unfold increment
  apply (div_le_div_iff₀ (by exact_mod_cast Nat.lt_of_lt_of_le hj hjk) (by exact_mod_cast hj)).mpr
  have h : (j:ℚ) ≤ (k:ℚ) := by exact_mod_cast hjk
  linarith
theorem extend_lower_upper (P p : ℕ → ℕ) (a b B J K : ℕ) (tab : ℕ → Window)
    (upper targetWidth : ℕ → ℕ) (R : ℚ) (hP : ∀ k, 0<P k)
    (rec : ∀ k, P (k+1) = P k * p k) (hp : Monotone p)
    (hw : ∀ j, 0<j → j≤J → CheckedWindow P p a b B K j R (tab j) (targetWidth j) (upper j))
    (hz : ∀ j, J<j → targetWidth j = 0)
    (htail : (increment (J+1))^b ≤ (p 0:ℚ)^a)
    (hcut : R^(B+1) ≤ columnLoss P a b (J+1) 0 1) :
    (∀ j, 0<j → ∀ n, n≤K → R^extendedCost tab J B j n ≤ columnLoss P a b j (extendedOpt tab J j) n) ∧
    (∀ j, 0<j → columnLoss P a b j (extendedOpt tab J j) (targetWidth j) ≤ R^extendedUpper upper J j) := by
  constructor
  · intro j hj n hn
    by_cases h : j≤J
    · simpa [extendedCost,extendedOpt,h] using (hw j hj h).lower hj hP rec hp hn
    · have hmon := (columnLoss_sides P p a b j 0 hj hP rec hp (by simp)
          ((pow_le_pow_left₀ (increment_pos j hj).le (increment_antitone (by omega) (by omega : J+1≤j)) b).trans htail)).2
      simp only [extendedCost,extendedOpt,if_neg h]
      split
      next h =>
        obtain ⟨rfl,hn'⟩ := h
        exact hcut.trans (hmon 1 n (by omega) (by omega))
      next =>
        simpa [columnLoss_self P a b j 0 hj (hP 0)] using (hmon 0 n (by omega) (by omega))
  · intro j hj
    by_cases h : j≤J
    · simpa [extendedOpt,extendedUpper,h] using (hw j hj h).target_upper
    · simp [extendedOpt,extendedUpper,h,hz j (by omega),columnLoss_self P a b j 0 hj (hP 0)]
end HCNEnvelope
end

section
namespace HCNEnvelope
open HCNStructure
/-- Verify all natural-number comparisons required by one positive-anchor window.
    The upper bound for the target uses the same normalized primorial ratio. -/
def rowOK (t : PrimeTable) (a b D B K j tw upper : ℕ) (r : Window) : Bool :=
  decide (0 < r.costs.length ∧ r.lo ≤ r.opt ∧ r.opt ≤ r.hi ∧ r.hi ≤ K ∧ tw ≤ K) &&
  (if r.opt=0 then true else supportLeftOK (t.prime (r.opt-1)) a b j) &&
  supportRightOK (t.prime r.opt) a b j &&
  (List.range r.costs.length).all (fun i =>
    lowerOK D (r.cost B (r.lo+i)) (t.pair a b j r.opt (r.lo+i))) &&
  (if r.lo=0 then true else lowerOK D (B+1) (t.pair a b j r.opt (r.lo-1))) &&
  (if r.hi<K then lowerOK D (B+1) (t.pair a b j r.opt (r.hi+1)) else true) &&
  upperOK D upper (t.pair a b j r.opt tw)
theorem rowOK_sound {t : PrimeTable} {a b D B K j tw upper : ℕ} {r : Window}
    (ht : t.Valid) (hk : K < t.size) (hD : 0 < D) (hj : 0 < j)
    (h : rowOK t a b D B K j tw upper r = true) :
    CheckedWindow primorialByIndex primeAt a b B K j (lossBase D) r tw upper := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨shape, hl⟩, hr⟩, hin⟩, hleft⟩, hright⟩, hup⟩ := h
  obtain ⟨hne,hlo,ho,hi,htw⟩ := shape
  have hos : r.opt ≤ t.size := by omega
  refine ⟨hne,hlo,ho,?_,?_,?_,?_,?_,?_⟩
  · intro hop
    have hh := supportLeftOK_sound _ a b j hj (by simpa [show r.opt ≠ 0 by omega] using hl)
    simpa only [t.prime_eq ht (by omega : r.opt-1 < t.size)] using hh
  · have hh := supportRightOK_sound _ a b j hj hr
    simpa only [t.prime_eq ht (by omega : r.opt < t.size)] using hh
  · intro n hnlo hnhi
    have hidx : n-r.lo < r.costs.length := by unfold Window.hi at hnhi; omega
    have hh := (List.all_eq_true.mp hin) (n-r.lo) (List.mem_range.mpr hidx)
    have he : r.lo+(n-r.lo) = n := by omega
    rw [he] at hh
    exact t.lower ht hD hj hos (by omega) hh
  · intro hpos
    exact t.lower ht hD hj hos (by omega) (by simpa [show r.lo ≠ 0 by omega] using hleft)
  · intro hless
    exact t.lower ht hD hj hos (by omega) (by simpa [hless] using hright)
  · exact t.upper ht hD hj hos (by omega) hup
/-- The final support point has optimum 0. An excluded width 1 cuts off all later columns. -/
def tailOK (t : PrimeTable) (a b D B j : ℕ) : Bool :=
  supportRightOK (t.prime 0) a b j && lowerOK D (B+1) (t.pair a b j 0 1)
theorem tailOK_sound {t : PrimeTable} {a b D B j : ℕ} (ht : t.Valid)
    (hsize : 0 < t.size) (hD : 0 < D) (hj : 0 < j) (h : tailOK t a b D B j = true) :
    increment j ^ b ≤ (primeAt 0 : ℚ)^a ∧
      lossBase D ^ (B+1) ≤ columnLoss primorialByIndex a b j 0 1 := by
  obtain ⟨hr,hc⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨by simpa only [t.prime_eq ht hsize] using supportRightOK_sound _ a b j hj hr,
    t.lower ht hD hj (by omega) (by omega) hc⟩
end HCNEnvelope
end

section
namespace HCNEnvelope
open HCNStructure
structure RowCertificate where
  window : Window
  targetWidth : ℕ
  upper : ℕ
/-- Check the positive-anchor rows in increasing exponent order and then check the terminal bound. -/
def allRowsOK (t : PrimeTable) (a b D B K : ℕ) (rs : List RowCertificate) : Bool :=
  rs.zipIdx.all (fun ⟨r,i⟩ => rowOK t a b D B K (i+1) r.targetWidth r.upper r.window) &&
  tailOK t a b D B (rs.length+1)
theorem allRowsOK_sound {t : PrimeTable} {a b D B K : ℕ} {rs : List RowCertificate}
    (ht : t.Valid) (hk : K < t.size) (hD : 0 < D) (h : allRowsOK t a b D B K rs = true) :
    (∀ i (hi : i < rs.length), CheckedWindow primorialByIndex primeAt a b B K (i+1)
      (lossBase D) rs[i].window rs[i].targetWidth rs[i].upper) ∧
    increment (rs.length+1)^b ≤ (primeAt 0 : ℚ)^a ∧
    lossBase D ^ (B+1) ≤ columnLoss primorialByIndex a b (rs.length+1) 0 1 := by
  obtain ⟨hrows,htail⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨?_,tailOK_sound ht (by omega) hD (by omega) htail⟩
  intro i hi
  have hm : (rs[i],i) ∈ rs.zipIdx := by simp [List.mem_zipIdx_iff_getElem?,hi]
  exact rowOK_sound ht hk hD (by omega) ((List.all_eq_true.mp hrows) _ hm)
end HCNEnvelope
end

section
/-! Consecutive-prime support compression adapted from @drdedge's A133411 PR 121157.
The original file hardwires 12 primes and an input bound. We generate the
prime prefix to the length of the actual support instead. -/
namespace HCNStructure
noncomputable section
private def noGap (lo : ℕ) : List ℕ → Prop
  | [] => True
  | p :: t => (∀ q : Fin p, lo ≤ q.val → ¬ q.val.Prime) ∧ noGap (p+1) t
private lemma canon_bounds (cs xs : List ℕ) (lo : ℕ) (f : ℕ → ℕ)
    (hg : noGap lo cs) (ho : xs.Pairwise (· < ·))
    (hx : ∀ x ∈ xs, lo ≤ x ∧ x.Prime ∧ 0 < f x) :
    weight cs (xs.map f) ≤ (xs.map fun x => x ^ f x).prod ∧
    (cs.length ≤ xs.length → cs.prod ≤ (xs.map fun x => x ^ f x).prod) := by
  induction cs generalizing xs lo with
  | nil =>
    have hpos : 0 < (xs.map fun x => x ^ f x).prod := by
      apply List.prod_pos
      intro z hz
      obtain ⟨x, hmem, rfl⟩ := List.mem_map.mp hz
      exact pow_pos (hx x hmem).2.1.pos _
    simp only [weight, List.zip_nil_left, List.map_nil, List.prod_nil, List.length_nil, Nat.zero_le, true_implies, and_self]
    exact hpos
  | cons p cs ih =>
    cases xs with
    | nil => simp [weight]
    | cons x xs =>
      obtain ⟨hgap, htail⟩ := hg
      obtain ⟨hl, hp, hf⟩ := hx x List.mem_cons_self
      have hpx : p ≤ x := by
        by_contra! hl'
        exact hgap ⟨x, hl'⟩ hl hp
      obtain ⟨hlt, hsorted⟩ := List.pairwise_cons.mp ho
      obtain ⟨hweight,hprod⟩ := ih xs (p+1) htail hsorted (by
        intro y hy
        obtain ⟨_,hpy,hfy⟩ := hx y (List.mem_cons_of_mem _ hy)
        exact ⟨by have := hlt y hy; omega, hpy,hfy⟩)
      constructor
      · exact Nat.mul_le_mul (Nat.pow_le_pow_left hpx _) hweight
      · intro hlen
        have he : p ≤ x ^ f x := hpx.trans (Nat.le_self_pow hf.ne' x)
        exact Nat.mul_le_mul he (hprod (Nat.le_of_succ_le_succ hlen))
private theorem primeAt_next_le {i q : ℕ} (hq : q.Prime) (hlt : primeAt i < q) :
    primeAt (i+1) ≤ q := by
  have eq : primeAt (Nat.count Nat.Prime q)=q := Nat.nth_count hq
  rw [← eq] at hlt ⊢
  have hmono : StrictMono primeAt := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  exact hmono.monotone (hmono.lt_iff_lt.mp hlt)
private theorem noGap_range (i k lo : ℕ)
    (hl : ∀ p, p.Prime → lo ≤ p → primeAt i ≤ p) :
    noGap lo ((List.range' i k).map primeAt) := by
  induction k generalizing i lo with
  | zero => trivial
  | succ k ih =>
    simp only [List.range'_succ, List.map_cons, noGap]
    refine ⟨?_,?_⟩
    · intro q hq hprime
      exact (Nat.not_lt_of_ge (hl q hprime hq)) q.isLt
    · apply ih
      intro q hq hlow
      apply primeAt_next_le hq
      omega
private theorem weight_mapped' (cs : List ℕ) (f : ℕ → ℕ) :
    weight cs (cs.map f) = (cs.map fun x => x ^ f x).prod := by
  induction cs with
  | nil => rfl
  | cons p cs ih => simp [weight] at ih ⊢; exact Or.inl ih
theorem compress {n : ℕ} (hn : 0<n) :
    ∃ es : List ℕ, (∀ e ∈ es, 0<e) ∧ value es ≤ n ∧ count es=tau n := by
  let xs := n.primeFactors.sort (· ≤ ·)
  let f : ℕ → ℕ := n.factorization
  have hmem {p : ℕ} (hp : p ∈ xs) : p ∈ n.primeFactors := (Finset.mem_sort _).mp hp
  have hfac (p : ℕ) (hp : p ∈ xs) : 0 < f p :=
    (Nat.prime_of_mem_primeFactors (hmem hp)).factorization_pos_of_dvd hn.ne'
      (Nat.dvd_of_mem_primeFactors (hmem hp))
  have hprod (g : ℕ → ℕ) : (xs.map g).prod = n.primeFactors.prod g :=
    ((n.primeFactors.sort_perm_toList (· ≤ ·)).map g).prod_eq.trans (Finset.prod_map_toList _ _)
  have heq := (hprod (fun p => p ^ f p)).trans (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have gap : noGap 0 (primes xs.length) := by
    have h := noGap_range 0 xs.length 0 (fun p hp _ => by
      change Nat.nth Nat.Prime 0 ≤ p
      rw [Nat.nth_prime_zero_eq_two]
      exact hp.two_le)
    simpa [primes,List.range_eq_range'] using h
  have hw := (canon_bounds (primes xs.length) xs 0 f gap n.primeFactors.sortedLT_sort.pairwise
    (fun p hp => ⟨by omega,Nat.prime_of_mem_primeFactors (hmem hp),hfac p hp⟩)).1
  refine ⟨xs.map f,?_,?_,?_⟩
  · intro e he; obtain ⟨p,hp,rfl⟩:=List.mem_map.mp he; exact hfac _ hp
  · simpa only [value,List.length_map,heq] using hw
  · simpa only [count,List.map_map,tau,Nat.card_divisors hn.ne',Function.comp_def] using
      hprod (fun p => f p+1)
def place (e : ℕ) : List ℕ → List ℕ
  | [] => [e]
  | x::xs => if x ≤ e then e::x::xs else x::place e xs
def order : List ℕ → List ℕ
  | [] => []
  | x::xs => place x (order xs)
private theorem place_perm (e : ℕ) (xs : List ℕ) : (place e xs).Perm (e::xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x ≤ e
    · simp [place,h]
    · simpa [place,h] using (ih.cons x).trans (List.Perm.swap e x xs)
private theorem order_perm (xs : List ℕ) : (order xs).Perm xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (place_perm x _).trans (ih.cons _)
private theorem sorted_place (x : ℕ) {xs : List ℕ} (hs : xs.Pairwise (· ≥ ·)) :
    (place x xs).Pairwise (· ≥ ·) := by
  induction xs with
  | nil => simp [place]
  | cons y ys ih =>
    obtain ⟨hy,ht⟩:=List.pairwise_cons.mp hs
    by_cases h : y ≤ x
    · simp only [place,if_pos h,List.pairwise_cons]
      exact ⟨fun z hz => by rcases List.mem_cons.mp hz with rfl|hz; exact h; exact (hy _ hz).trans h,hy,ht⟩
    · simp only [place,if_neg h,List.pairwise_cons]
      refine ⟨?_,ih ht⟩
      intro z hz
      rcases List.mem_cons.mp ((place_perm x ys).mem_iff.mp hz) with rfl|hz
      · omega
      · exact hy _ hz
private theorem sorted_order (xs : List ℕ) : (order xs).Pairwise (· ≥ ·) := by
  induction xs with
  | nil => simp [order]
  | cons x xs ih => exact sorted_place x ih
private theorem swap_weight {p q a e : ℕ} (hpq : p ≤ q) (he : e ≤ a) :
    p^a*q^e ≤ p^e*q^a := by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le he
  simp only [pow_add]
  calc
    _ = (p^e*q^e)*p^d := by ring
    _ ≤ (p^e*q^e)*q^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpq _)
    _ = _ := by ring
private theorem place_weight (e : ℕ) (xs ps : List ℕ)
    (hs : ps.Pairwise (· ≤ ·)) (hl : (e::xs).length ≤ ps.length) :
    weight ps (place e xs) ≤ weight ps (e::xs) := by
  induction xs generalizing ps with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x ≤ e
    · simp [place,h]
    · cases ps with
      | nil => simp at hl
      | cons p ps =>
        cases ps with
        | nil => simp at hl
        | cons q qs =>
          obtain ⟨hhead,ht⟩:=List.pairwise_cons.mp hs
          have hih := ih (q::qs) ht (by simpa using hl)
          have hpq : p ≤ q := hhead q List.mem_cons_self
          calc
            weight (p::q::qs) (place e (x::xs)) =
                p^x * weight (q::qs) (place e xs) := by simp [weight,place,h]
            _ ≤ p^x * weight (q::qs) (e::xs) := Nat.mul_le_mul_left _ hih
            _ = (p^x*q^e)*weight qs xs := by simp [weight,mul_assoc]
            _ ≤ (p^e*q^x)*weight qs xs := Nat.mul_le_mul_right _ (swap_weight hpq (by omega))
            _ = weight (p::q::qs) (e::x::xs) := by simp [weight,mul_assoc]
private theorem order_weight (es ps : List ℕ) (hs : ps.Pairwise (· ≤ ·))
    (hl : es.length ≤ ps.length) : weight ps (order es) ≤ weight ps es := by
  induction es generalizing ps with
  | nil => rfl
  | cons e es ih =>
    cases ps with
    | nil => simp at hl
    | cons p ps =>
      have hil: es.length ≤ ps.length := by simpa using hl
      calc
        _ ≤ weight (p::ps) (e::order es) :=
          place_weight e (order es) (p::ps) hs (by simp [(order_perm es).length_eq,hil])
        _ = p^e * weight ps (order es) := rfl
        _ ≤ p^e * weight ps es := Nat.mul_le_mul_left _ (ih ps hs.tail hil)
        _ = _ := rfl
theorem compress_ordered {n : ℕ} (hn : 0<n) :
    ∃ es, Valid es ∧ value es ≤ n ∧ count es = tau n := by
  obtain ⟨es,he,hw,hc⟩ := compress hn
  have perm := order_perm es
  have ps : (primes es.length).Pairwise (· ≤ ·) := by
    rw [primes,List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun h =>
      ((Nat.nth_strictMono Nat.infinite_setOfPred_prime) h).le)
  refine ⟨order es,⟨fun e hm => he e (perm.mem_iff.mp hm), sorted_order _⟩,?_,?_⟩
  · unfold value; rw [perm.length_eq]
    exact (order_weight es _ ps (by simp [primes])).trans hw
  · exact ((perm.map (·+1)).prod_eq).trans hc
theorem record_by_compression {n : ℕ} (hn : 0<n)
    (test : ∀ es, Valid es → value es < n → count es < tau n) : Record n := by
  refine ⟨hn,fun k hkn hk => ?_⟩
  obtain ⟨es,he,hw,hc⟩ := compress_ordered hk
  exact hc ▸ test es he (hw.trans_lt hkn)
end
end HCNStructure
end

section
namespace HCNEnvelope
open Finset HCNStructure
theorem pf_mono : Monotone primorialByIndex := fun _ _ h =>
  Nat.le_of_dvd (primorialByIndex_pos _) (primorialByIndex_dvd h)
theorem pf_length_le_value (es : List ℕ) (hv : Valid es) : primorialByIndex es.length ≤ value es := by
  let J := max 1 (es.headD 0)
  have h := Finset.single_le_prod' (s := range J)
    (f := fun i => primorialByIndex (col es (i+1))) (fun i _ => primorialByIndex_pos _) (a := 0)
    (mem_range.mpr (show 0<J by dsimp [J];omega))
  have hc : col es 1 = es.length := by
    unfold col
    rw [List.filter_eq_self.mpr (fun e he => by simp [show 1≤e from hv.1 e he])]
  rw [value_columns es J hv (by dsimp [J]; omega)]
  simpa [hc] using h
structure Anchor where
  a : ℕ
  b : ℕ
  D : ℕ
  B : ℕ
  K : ℕ
  W : ℕ
  T : ℕ
  target : List ℕ
  rows : List RowCertificate
  floors : Array ℕ
def Anchor.J (z : Anchor) := z.rows.length
def Anchor.row (z : Anchor) (j : ℕ) : RowCertificate :=
  z.rows[j-1]?.getD ⟨⟨0,0,[]⟩,0,0⟩
def Anchor.tab (z : Anchor) (j : ℕ) := (z.row j).window
def Anchor.upper (z : Anchor) (j : ℕ) := (z.row j).upper
def Anchor.F (z : Anchor) (n : ℕ) : ℕ := z.floors[n-(z.tab 1).lo]?.getD 0
def Anchor.scalarOK (z : Anchor) (t : PrimeTable) : Bool :=
  decide (z.a≠0 ∧ 0<z.D ∧ 0<z.J ∧ z.K<t.size ∧ z.target.length ≤ z.K ∧
    z.target.headD 0 ≤ z.J ∧ z.W ≤ t.primorial z.K ∧ count z.target = z.T ∧
    widthMass t.primorial (col z.target) z.J = z.W ∧
    (∑ i ∈ range z.J, z.upper (i+1)) ≤ z.B) &&
  (List.range z.J).all (fun i => decide ((z.row (i+1)).targetWidth = col z.target (i+1))) &&
  (List.range (z.tab 1).costs.length).all (fun i =>
    let n := (z.tab 1).lo+i
    decide (n≤z.K ∧ z.W ≤ z.F n * t.primorial n))
/-- Only low-index primorials occur during terminal-compressed tree replay. This lets all
the anchor checkers share one short numeric prefix. -/
noncomputable def prefixOracle (small : Array ℕ) (n : ℕ) : ℕ :=
  if n<small.size then small[n]?.getD 0 else primorialByIndex n
theorem certified_record (t : PrimeTable) (small : Array ℕ) (z : Anchor)
    (ht : t.Valid)
    (hsmall : ∀ n, n<small.size → small[n]?.getD 0 = primorialByIndex n)
    (hv : Valid z.target)
    (hf : z.scalarOK t = true)
    (hr : allRowsOK t z.a z.b z.D z.B z.K z.rows = true)
    (hwalk : walk z.T (prefixOracle small) z.F z.tab (z.J-1) 0 z.B 1 1 = true) :
    Record (value z.target) := by
  obtain ⟨hh,fl⟩ := Bool.and_eq_true_iff.mp hf
  obtain ⟨sc,ce⟩ := Bool.and_eq_true_iff.mp hh
  obtain ⟨ha,hD,hJ,hK,hKlen,hmax,hcap,hcount,hweight,hbudget⟩ := of_decide_eq_true sc
  have hW : value z.target = z.W := by
    rw [value_columns z.target z.J hv hmax,← hweight]
    apply Finset.prod_congr rfl
    intro i hi
    exact (t.primorial_eq ht (by have := col_le_length z.target (i+1); omega)).symm
  have hfast := walk_sound z.W z.T z.B _ _ _ _ _ _ _ _ hwalk
  rw [Nat.sub_add_cancel hJ] at hfast
  have hopt := allRowsOK_sound ht hK hD hr
  have rows : ∀ j, 0<j → j≤z.J → CheckedWindow primorialByIndex primeAt z.a z.b z.B z.K j
      (lossBase z.D) (z.tab j) (col z.target j) (z.upper j) := by
    intro j hj hjJ
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    have hi : i<z.rows.length := by change i+1≤z.rows.length at hjJ;omega
    have roweq : z.row (i+1) = z.rows[i] := by simp [Anchor.row,hi]
    have tw := of_decide_eq_true (List.all_eq_true.mp ce i (List.mem_range.mpr hi))
    have arow := hopt.1 i hi
    simpa only [Anchor.tab,Anchor.upper,← roweq,tw] using arow
  have bounds := extend_lower_upper primorialByIndex primeAt z.a z.b z.B z.J z.K z.tab z.upper
    (col z.target) (lossBase z.D) primorialByIndex_pos primorialByIndex_succ primeAt_strict.monotone
    rows (fun j hj => col_zero_of_head_lt z.target hv (by omega)) hopt.2.1 hopt.2.2
  have monoP : prefixOracle small = primorialByIndex := by
    funext n
    by_cases hn : n<small.size
    · simpa [prefixOracle,hn] using hsmall n hn
    · simp [prefixOracle,hn]
  rw [monoP] at hfast
  have hcheck := accelerated_sound z.W z.T z.B primorialByIndex z.F z.tab z.J pf_mono
    (rows 1 (by decide) hJ).nonempty (fun n hlo hhi => by
      let i := n-(z.tab 1).lo
      have hi : i<(z.tab 1).costs.length := by dsimp [i];omega
      have hh' := of_decide_eq_true (List.all_eq_true.mp fl i (List.mem_range.mpr hi))
      have hn : (z.tab 1).lo+i=n := by dsimp [i];omega
      rw [hn] at hh'
      rw [← t.primorial_eq ht (by omega : n≤t.size)]
      exact hh'.2) 0 z.B 1 1 hfast
  rw [← hW,← hcount] at hcheck
  apply record_by_compression (value_pos _)
  intro es he hlt
  have hbound : es.length≤z.K := by
    by_contra! hn
    have h1 := pf_mono (Nat.le_of_lt hn)
    have h2 := pf_length_le_value es he
    rw [t.primorial_eq ht hK.le,←hW] at hcap
    omega
  have hbase : 1<lossBase z.D := by
    unfold lossBase
    apply (one_lt_div (by exact_mod_cast hD)).mpr
    linarith
  have countpos (xs : List ℕ) : 0<count xs := by
    induction xs with
    | nil => decide
    | cons x xs ih => exact Nat.mul_pos (Nat.succ_pos x) ih
  have positiveCount := countpos z.target
  have h := anchor_sound es z.target he hv z.a z.b z.B z.J z.K ha z.tab z.upper
    (lossBase z.D) hbase (fun j => (col_le_length es j).trans hbound) hmax hbudget
    primorialByIndex_pos positiveCount bounds.1 bounds.2 hcheck
  rw [tau_value]
  exact h.resolve_left (Nat.not_le.mpr hlt)
end HCNEnvelope
end

section
namespace HCNEnvelope
open HCNStructure
/-- All terminal thresholds are successive ceilings after dividing by the next prime.
The scalar checker independently verifies that every reconstructed threshold suffices. -/
def expandFloors (primes : PrimeTable) (lo len first : ℕ) : Array ℕ :=
  (((List.range (len-1)).scanl (fun last i =>
    let p := primes.prime (lo+i)
    (last + p - 1) / p) first).take len).toArray
def compactAnchor (primes : PrimeTable) (a b D B K T first : ℕ)
    (cols : List ℕ) (rows : List RowCertificate) : Anchor :=
  let last := (rows.head?.getD ⟨⟨0,0,[]⟩,0,0⟩).window
  ⟨a,b,D,B,K,(cols.map primes.primorial).prod,T,fromColumns cols,rows,
    expandFloors primes last.lo last.costs.length first⟩
end HCNEnvelope
end

section
namespace HCNAnchors
open HCNEnvelope HCNStructure
def smallPrefix : Array ℕ := #[1,2,6,30,210,2310,30030,510510,9699690,223092870,6469693230,200560490130,7420738134810,304250263527210,13082761331670030,614889782588491410,32589158477190044730,1922760350154212639070,117288381359406970983270,7858321551080267055879090,557940830126698960967415390,40729680599249024150621323470,3217644767340672907899084554130,267064515689275851355624017992790,23768741896345550770650537601358310,2305567963945518424753102147331756070,232862364358497360900063316880507363070,23984823528925228172706521638692258396210,2566376117594999414479597815340071648394470,279734996817854936178276161872067809674997230,31610054640417607788145206291543662493274686990,4014476939333036189094441199026045136645885247730,525896479052627740771371797072411912900610967452630,72047817630210000485677936198920432067383702541010310,10014646650599190067509233131649940057366334653200433090,1492182350939279320058875736615841068547583863326864530410,225319534991831177328890236228992001350685163362356544091910,35375166993717494840635767087951744212057570647889977422429870,5766152219975951659023630035336134306565384015606066319856068810,962947420735983927056946215901134429196419130606213075415963491270,166589903787325219380851695350896256250980509594874862046961683989710,29819592777931214269172453467810429868925511217482600306406141434158090,5397346292805549782720214077673687806275517530364350655459511599582614290,1030893141925860008499560888835674370998623848299590975192766715520279329390,198962376391690981640415251545285153602734402721821058212203976095413910572270,39195588149163123383161804554421175259738677336198748467804183290796540382737190,7799922041683461553249199106329813876687996789903550945093032474868511536164700810,1645783550795210387735581011435590727981167322669649249414629852197255934130751870910,367009731827331916465034565550136732339800312955331782619462457039988073311157667212930,83311209124804345037562846379881038241134671040860314654617977748077292641632790457335110,19078266889580195013601891820992757757219839668357012055907516904309700014933909014729740190]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def smallPrefix_checked : (List.range smallPrefix.size).all
    (fun n => decide (smallPrefix[n]?.getD 0 = certifiedTable.primorial n)) = true := by decide +kernel
theorem smallPrefix_eq (n : ℕ) (hn : n<smallPrefix.size) : smallPrefix[n]?.getD 0 = primorialByIndex n := by
  have hc := of_decide_eq_true (List.all_eq_true.mp smallPrefix_checked n (List.mem_range.mpr hn))
  rw [hc,certifiedTable.primorial_eq certifiedTable_valid]
  have hs : smallPrefix.size ≤ 1275 := by decide
  rw [certifiedTable_size]
  omega
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_3 : List RowCertificate := [
  ⟨⟨1, 1, [0, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 3207]⟩, 1, 3208⟩]
set_option maxRecDepth 65536 in
def rowOK_3 : allRowsOK certifiedTable 665 1054 95 3208 2 rows_3 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_3 : List ℕ := [1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
noncomputable def pack_3 := compactAnchor certifiedTable 665 1054 95 3208 2 3 2 columns_3 rows_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_3 : Record (value (fromColumns columns_3)) :=
  certified_record _ _ (pack_3) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_3 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_6 : List RowCertificate := [
  ⟨⟨3, 2, [0, 0]⟩, 2, 1⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 1092]⟩, 1, 1093⟩]
set_option maxRecDepth 65536 in
def rowOK_6 : allRowsOK certifiedTable 643 1493 67 1094 3 rows_6 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_6 : List ℕ := [2,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
noncomputable def pack_6 := compactAnchor certifiedTable 643 1493 67 1094 3 8 4 columns_6 rows_6
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_6 : Record (value (fromColumns columns_6)) :=
  certified_record _ _ (pack_6) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_6 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_8 : List RowCertificate := [
  ⟨⟨3, 2, [0, 0]⟩, 2, 1⟩,
  ⟨⟨1, 1, [0, 6820]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 1092]⟩, 1, 1093⟩,
  ⟨⟨0, 0, [0, 7596]⟩, 1, 7597⟩]
set_option maxRecDepth 65536 in
def rowOK_8 : allRowsOK certifiedTable 643 1493 67 8691 4 rows_8 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_8 : List ℕ := [2,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
noncomputable def pack_8 := compactAnchor certifiedTable 643 1493 67 8691 4 10 8 columns_8 rows_8
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_8 : Record (value (fromColumns columns_8)) :=
  certified_record _ _ (pack_8) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_8 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_14 : List RowCertificate := [
  ⟨⟨4, 3, [0, 0]⟩, 3, 1⟩,
  ⟨⟨2, 1, [1438, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 2418]⟩, 1, 2419⟩]
set_option maxRecDepth 65536 in
def rowOK_14 : allRowsOK certifiedTable 571 1603 63 2420 5 rows_14 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_14 : List ℕ := [3,2,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
noncomputable def pack_14 := compactAnchor certifiedTable 571 1603 63 2420 5 30 24 columns_14 rows_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_14 : Record (value (fromColumns columns_14)) :=
  certified_record _ _ (pack_14) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_14 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_21 : List RowCertificate := [
  ⟨⟨4, 4, [0, 0]⟩, 4, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 1856]⟩, 1, 1857⟩]
set_option maxRecDepth 65536 in
def rowOK_21 : allRowsOK certifiedTable 838 2899 35 1857 6 rows_21 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_21 : List ℕ := [4,2,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
noncomputable def pack_21 := compactAnchor certifiedTable 838 2899 35 1857 6 72 48 columns_21 rows_21
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_21 : Record (value (fromColumns columns_21)) :=
  certified_record _ _ (pack_21) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_21 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_23 : List RowCertificate := [
  ⟨⟨4, 4, [0, 0, 4969]⟩, 4, 0⟩,
  ⟨⟨2, 2, [0, 6150]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 3075]⟩, 1, 0⟩,
  ⟨⟨1, 0, [2344, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 1856]⟩, 1, 1857⟩,
  ⟨⟨0, 0, [0, 4755]⟩, 1, 4756⟩]
set_option maxRecDepth 65536 in
def rowOK_23 : allRowsOK certifiedTable 838 2899 35 6613 6 rows_23 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_23 : List ℕ := [4,2,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
noncomputable def pack_23 := compactAnchor certifiedTable 838 2899 35 6613 6 84 96 columns_23 rows_23
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_23 : Record (value (fromColumns columns_23)) :=
  certified_record _ _ (pack_23) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_23 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_37 : List RowCertificate := [
  ⟨⟨6, 4, [4569, 0, 0]⟩, 5, 1⟩,
  ⟨⟨2, 2, [0, 2982]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 931]⟩, 2, 932⟩,
  ⟨⟨1, 0, [3626, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 505]⟩, 1, 506⟩,
  ⟨⟨0, 0, [0, 3356]⟩, 1, 3357⟩]
set_option maxRecDepth 65536 in
def rowOK_37 : allRowsOK certifiedTable 227 840 120 4796 8 rows_37 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_37 : List ℕ := [5,2,2,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
noncomputable def pack_37 := compactAnchor certifiedTable 227 840 120 4796 8 224 3168 columns_37 rows_37
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_37 : Record (value (fromColumns columns_37)) :=
  certified_record _ _ (pack_37) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_37 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_50 : List RowCertificate := [
  ⟨⟨6, 5, [4784, 0, 2101]⟩, 6, 0⟩,
  ⟨⟨2, 2, [0, 0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1111, 0]⟩, 2, 0⟩,
  ⟨⟨1, 0, [4943, 0, 5464]⟩, 1, 0⟩,
  ⟨⟨1, 0, [784, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 2085]⟩, 1, 2086⟩,
  ⟨⟨0, 0, [0, 4186]⟩, 1, 4187⟩,
  ⟨⟨0, 0, [0, 5791]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_50 : allRowsOK certifiedTable 359 1425 71 6273 9 rows_50 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_50 : List ℕ := [6,2,2,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0]
noncomputable def pack_50 := compactAnchor certifiedTable 359 1425 71 6273 9 512 7488 columns_50 rows_50
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_50 : Record (value (fromColumns columns_50)) :=
  certified_record _ _ (pack_50) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_50 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_80 : List RowCertificate := [
  ⟨⟨8, 8, [0, 0]⟩, 8, 0⟩,
  ⟨⟨3, 3, [0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [92, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 1982]⟩, 1, 1983⟩]
set_option maxRecDepth 65536 in
def rowOK_80 : allRowsOK certifiedTable 191 864 116 1983 11 rows_80 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_80 : List ℕ := [8,3,2,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0]
noncomputable def pack_80 := compactAnchor certifiedTable 191 864 116 1983 11 3072 2880 columns_80 rows_80
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_80 : Record (value (fromColumns columns_80)) :=
  certified_record _ _ (pack_80) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_80 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_99 : List RowCertificate := [
  ⟨⟨9, 9, [0, 870]⟩, 9, 0⟩,
  ⟨⟨3, 3, [0, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 592]⟩, 2, 593⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [997, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 1118]⟩, 1, 1119⟩]
set_option maxRecDepth 65536 in
def rowOK_99 : allRowsOK certifiedTable 503 2414 42 1712 12 rows_99 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_99 : List ℕ := [9,3,2,2,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0]
noncomputable def pack_99 := compactAnchor certifiedTable 503 2414 42 1712 12 7680 8640 columns_99 rows_99
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_99 : Record (value (fromColumns columns_99)) :=
  certified_record _ _ (pack_99) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_99 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_107 : List RowCertificate := [
  ⟨⟨9, 9, [0, 0]⟩, 9, 0⟩,
  ⟨⟨4, 3, [508, 0]⟩, 4, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 311]⟩, 2, 312⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1188, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 948]⟩, 1, 949⟩]
set_option maxRecDepth 65536 in
def rowOK_107 : allRowsOK certifiedTable 514 2497 41 1261 13 rows_107 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_107 : List ℕ := [9,4,2,2,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0]
noncomputable def pack_107 := compactAnchor certifiedTable 514 2497 41 1261 13 11520 60480 columns_107 rows_107
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_107 : Record (value (fromColumns columns_107)) :=
  certified_record _ _ (pack_107) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_107 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_109 : List RowCertificate := [
  ⟨⟨9, 9, [0, 0, 1422]⟩, 9, 0⟩,
  ⟨⟨4, 3, [508, 0]⟩, 4, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 311]⟩, 2, 312⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1188, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 948]⟩, 1, 949⟩,
  ⟨⟨0, 0, [0, 2580]⟩, 1, 2581⟩]
set_option maxRecDepth 65536 in
def rowOK_109 : allRowsOK certifiedTable 514 2497 41 3842 13 rows_109 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_109 : List ℕ := [9,4,2,2,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0]
noncomputable def pack_109 := compactAnchor certifiedTable 514 2497 41 3842 13 12960 120960 columns_109 rows_109
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_109 : Record (value (fromColumns columns_109)) :=
  certified_record _ _ (pack_109) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_109 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_143 : List RowCertificate := [
  ⟨⟨12, 10, [3417, 0, 0, 1982]⟩, 11, 1⟩,
  ⟨⟨4, 3, [3212, 0]⟩, 4, 0⟩,
  ⟨⟨2, 2, [0, 2139]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1233, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 2874]⟩, 1, 0⟩,
  ⟨⟨1, 0, [2122, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [47, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 1536]⟩, 1, 1537⟩,
  ⟨⟨0, 0, [0, 2786]⟩, 1, 2787⟩,
  ⟨⟨0, 0, [0, 3797]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_143 : allRowsOK certifiedTable 148 771 130 4325 15 rows_143 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_143 : List ℕ := [11,4,2,2,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0]
noncomputable def pack_143 := compactAnchor certifiedTable 148 771 130 4325 15 57600 7499520 columns_143 rows_143
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_143 : Record (value (fromColumns columns_143)) :=
  certified_record _ _ (pack_143) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_143 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_166 : List RowCertificate := [
  ⟨⟨13, 11, [1959, 0, 0, 909, 3516]⟩, 12, 1⟩,
  ⟨⟨4, 3, [4321, 0, 4306]⟩, 4, 0⟩,
  ⟨⟨2, 2, [0, 1301]⟩, 3, 1302⟩,
  ⟨⟨2, 1, [1849, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 2325]⟩, 1, 0⟩,
  ⟨⟨1, 0, [2533, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [424, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 1185]⟩, 1, 1186⟩,
  ⟨⟨0, 0, [0, 2456]⟩, 1, 2457⟩,
  ⟨⟨0, 0, [0, 3483]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 4332]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_166 : allRowsOK certifiedTable 523 2802 36 4946 16 rows_166 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_166 : List ℕ := [12,4,3,2,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0]
noncomputable def pack_166 := compactAnchor certifiedTable 523 2802 36 4946 16 153600 44755200 columns_166 rows_166
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_166 : Record (value (fromColumns columns_166)) :=
  certified_record _ _ (pack_166) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_166 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_221 : List RowCertificate := [
  ⟨⟨16, 14, [2139, 0, 0, 1909, 4412]⟩, 15, 1⟩,
  ⟨⟨4, 4, [0, 1343]⟩, 4, 0⟩,
  ⟨⟨3, 2, [683, 0]⟩, 3, 0⟩,
  ⟨⟨2, 1, [3196, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 966]⟩, 1, 0⟩,
  ⟨⟨1, 0, [3379, 0, 3839]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1276, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 329]⟩, 1, 330⟩,
  ⟨⟨0, 0, [0, 1596]⟩, 1, 1597⟩,
  ⟨⟨0, 0, [0, 2621]⟩, 1, 2622⟩,
  ⟨⟨0, 0, [0, 3467]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 4178]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_221 : allRowsOK certifiedTable 419 2400 42 4550 19 rows_221 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_221 : List ℕ := [15,4,3,2,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0]
noncomputable def pack_221 := compactAnchor certifiedTable 419 2400 42 4550 19 1351680 113702400 columns_221 rows_221
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_221 : Record (value (fromColumns columns_221)) :=
  certified_record _ _ (pack_221) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_221 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_253 : List RowCertificate := [
  ⟨⟨17, 15, [1890, 27, 0, 543, 2692]⟩, 16, 28⟩,
  ⟨⟨4, 4, [0, 201, 3262]⟩, 5, 202⟩,
  ⟨⟨3, 2, [1430, 0]⟩, 3, 0⟩,
  ⟨⟨2, 1, [3673, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 439]⟩, 1, 0⟩,
  ⟨⟨1, 0, [3663, 0, 3277]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1586, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [0, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 1251]⟩, 1, 1252⟩,
  ⟨⟨0, 0, [0, 2264]⟩, 1, 2265⟩,
  ⟨⟨0, 0, [0, 3100]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_253 : allRowsOK certifiedTable 113 665 151 3747 21 rows_253 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_253 : List ℕ := [16,5,3,2,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0]
noncomputable def pack_253 := compactAnchor certifiedTable 113 665 151 3747 21 4055040 1410393600 columns_253 rows_253
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_253 : Record (value (fromColumns columns_253)) :=
  certified_record _ _ (pack_253) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_253 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_304 : List RowCertificate := [
  ⟨⟨19, 17, [1583, 0, 0, 978, 2426]⟩, 18, 1⟩,
  ⟨⟨5, 4, [1041, 0, 1778]⟩, 5, 0⟩,
  ⟨⟨3, 2, [2289, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [124, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 2759]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1972, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [360, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 911]⟩, 1, 912⟩,
  ⟨⟨0, 0, [0, 1940]⟩, 1, 1941⟩,
  ⟨⟨0, 0, [0, 2790]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_304 : allRowsOK certifiedTable 348 2111 48 2854 23 rows_304 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_304 : List ℕ := [18,5,3,2,2,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0]
noncomputable def pack_304 := compactAnchor certifiedTable 348 2111 48 2854 23 19464192 4869849600 columns_304 rows_304
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_304 : Record (value (fromColumns columns_304)) :=
  certified_record _ _ (pack_304) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_304 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_357 : List RowCertificate := [
  ⟨⟨21, 18, [1859, 454, 0, 0, 1293, 3394]⟩, 20, 1⟩,
  ⟨⟨5, 4, [1831, 0, 903]⟩, 5, 0⟩,
  ⟨⟨3, 2, [2803, 0, 2704]⟩, 3, 0⟩,
  ⟨⟨2, 1, [4626, 0, 3736]⟩, 2, 0⟩,
  ⟨⟨2, 1, [489, 0]⟩, 2, 0⟩,
  ⟨⟨1, 0, [4273, 0, 2364]⟩, 2, 2365⟩,
  ⟨⟨1, 0, [2183, 0, 4454]⟩, 1, 0⟩,
  ⟨⟨1, 0, [587, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 670]⟩, 1, 671⟩,
  ⟨⟨0, 0, [0, 1689]⟩, 1, 1690⟩,
  ⟨⟨0, 0, [0, 2530]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3236]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3838]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 4356]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_357 : allRowsOK certifiedTable 295 1826 55 4727 25 rows_357 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_357 : List ℕ := [20,5,3,2,2,2,1,1,1,1,0,0,0,0,0,0,0,0,0,0]
noncomputable def pack_357 := compactAnchor certifiedTable 295 1826 55 4727 25 90832896 1139305305600 columns_357 rows_357
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_357 : Record (value (fromColumns columns_357)) :=
  certified_record _ _ (pack_357) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_357 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_398 : List RowCertificate := [
  ⟨⟨22, 19, [3816, 1805, 252, 0, 560, 2269]⟩, 21, 253⟩,
  ⟨⟨5, 4, [2749, 0, 0]⟩, 6, 1⟩,
  ⟨⟨3, 2, [3463, 0, 2074]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 3256]⟩, 2, 0⟩,
  ⟨⟨2, 1, [901, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 2032]⟩, 2, 2033⟩,
  ⟨⟨1, 0, [2494, 0, 4179]⟩, 1, 0⟩,
  ⟨⟨1, 0, [854, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 438]⟩, 1, 439⟩,
  ⟨⟨0, 0, [0, 1485]⟩, 1, 1486⟩,
  ⟨⟨0, 0, [0, 2349]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3074]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3692]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_398 : allRowsOK certifiedTable 451 2853 36 4212 26 rows_398 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_398 : List ℕ := [21,6,3,2,2,2,1,1,1,1,0,0,0,0,0,0,0,0,0,0]
noncomputable def pack_398 := compactAnchor certifiedTable 451 2853 36 4212 26 272498688 16137324403200 columns_398 rows_398
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_398 : Record (value (fromColumns columns_398)) :=
  certified_record _ _ (pack_398) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_398 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_485 : List RowCertificate := [
  ⟨⟨25, 22, [3670, 1306, 0, 0, 611, 1520, 3006]⟩, 24, 1⟩,
  ⟨⟨6, 5, [1684, 0, 2381]⟩, 6, 0⟩,
  ⟨⟨3, 3, [0, 715]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 2071]⟩, 3, 2072⟩,
  ⟨⟨2, 1, [1587, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 1231]⟩, 2, 1232⟩,
  ⟨⟨1, 0, [2852, 0, 3293]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1276, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [33, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 971]⟩, 1, 972⟩,
  ⟨⟨0, 0, [0, 1801]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2498]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3092]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3604]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 4049]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_485 : allRowsOK certifiedTable 5 33 3031 4277 30 rows_485 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_485 : List ℕ := [24,6,3,3,2,2,1,1,1,1,0,0,0,0,0,0,0,0,0,0]
noncomputable def pack_485 := compactAnchor certifiedTable 5 33 3031 4277 30 2724986880 114997506624000 columns_485 rows_485
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_485 : Record (value (fromColumns columns_485)) :=
  certified_record _ _ (pack_485) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_485 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_584 : List RowCertificate := [
  ⟨⟨28, 25, [2131, 1036, 234, 0, 42, 622, 2944]⟩, 27, 235⟩,
  ⟨⟨6, 5, [2650, 0, 1351]⟩, 6, 0⟩,
  ⟨⟨4, 3, [0, 0]⟩, 4, 0⟩,
  ⟨⟨2, 2, [0, 1492]⟩, 3, 1493⟩,
  ⟨⟨2, 1, [2008, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 834]⟩, 2, 835⟩,
  ⟨⟨1, 0, [3133, 0, 2914]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1544, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [291, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 722]⟩, 1, 723⟩,
  ⟨⟨0, 0, [0, 1560]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2263]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2862]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_584 : allRowsOK certifiedTable 195 1319 76 3286 33 rows_584 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_584 : List ℕ := [27,6,4,3,2,2,1,1,1,1,0,0,0,0,0,0,0,0,0,0]
noncomputable def pack_584 := compactAnchor certifiedTable 195 1319 76 3286 33 29066526720 1133644704192000 columns_584 rows_584
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_584 : Record (value (fromColumns columns_584)) :=
  certified_record _ _ (pack_584) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_584 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_704 : List RowCertificate := [
  ⟨⟨30, 30, [0, 0, 447]⟩, 30, 0⟩,
  ⟨⟨7, 6, [6, 0]⟩, 7, 0⟩,
  ⟨⟨4, 3, [933, 0]⟩, 4, 0⟩,
  ⟨⟨2, 2, [0, 721]⟩, 3, 722⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 307]⟩, 2, 308⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [623, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 390]⟩, 1, 391⟩,
  ⟨⟨0, 0, [0, 1228]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_704 : allRowsOK certifiedTable 265 1852 54 1421 36 rows_704 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_704 : List ℕ := [30,7,4,3,2,2,1,1,1,1,0,0,0,0,0,0,0,0,0,0]
noncomputable def pack_704 := compactAnchor certifiedTable 265 1852 54 1421 36 348798320640 1852538688000 columns_704 rows_704
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_704 : Record (value (fromColumns columns_704)) :=
  certified_record _ _ (pack_704) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_704 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_793 : List RowCertificate := [
  ⟨⟨34, 31, [1046, 205, 0, 0, 985]⟩, 32, 206⟩,
  ⟨⟨7, 6, [755, 0, 822]⟩, 8, 823⟩,
  ⟨⟨4, 3, [1448, 0]⟩, 4, 0⟩,
  ⟨⟨2, 2, [0, 296]⟩, 3, 297⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 17]⟩, 2, 18⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [807, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 207]⟩, 1, 208⟩,
  ⟨⟨0, 0, [0, 1045]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_793 : allRowsOK certifiedTable 227 1616 62 1552 39 rows_793 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_793 : List ℕ := [32,8,4,3,2,2,1,1,1,1,0,0,0,0,0,0,0,0,0,0]
noncomputable def pack_793 := compactAnchor certifiedTable 227 1616 62 1552 39 2092789923840 4610968794432000 columns_793 rows_793
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_793 : Record (value (fromColumns columns_793)) :=
  certified_record _ _ (pack_793) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_793 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_943 : List RowCertificate := [
  ⟨⟨36, 35, [543, 0, 0, 522]⟩, 36, 0⟩,
  ⟨⟨8, 7, [185, 0]⟩, 8, 0⟩,
  ⟨⟨4, 4, [0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [255, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [360, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [29, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 814]⟩, 1, 815⟩]
set_option maxRecDepth 65536 in
def rowOK_943 : allRowsOK certifiedTable 353 2575 39 815 43 rows_943 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_943 : List ℕ := [36,8,4,3,2,2,1,1,1,1,1,0,0,0,0,0,0,0,0,0]
noncomputable def pack_943 := compactAnchor certifiedTable 353 2575 39 815 43 36528696852480 10629866991744000 columns_943 rows_943
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_943 : Record (value (fromColumns columns_943)) :=
  certified_record _ _ (pack_943) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_943 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_949 : List RowCertificate := [
  ⟨⟨36, 34, [1272, 543, 0, 0, 522, 1383]⟩, 36, 0⟩,
  ⟨⟨8, 6, [1920, 185, 0]⟩, 8, 0⟩,
  ⟨⟨4, 3, [2127, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [255, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [360, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 1736]⟩, 1, 0⟩,
  ⟨⟨1, 0, [2314, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1051, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [29, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 814]⟩, 1, 815⟩,
  ⟨⟨0, 0, [0, 1523]⟩, 1, 1524⟩,
  ⟨⟨0, 0, [0, 2127]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_949 : allRowsOK certifiedTable 353 2575 39 2339 43 rows_949 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_949 : List ℕ := [36,8,4,3,2,2,1,1,1,1,1,1,0,0,0,0,0,0,0,0]
noncomputable def pack_949 := compactAnchor certifiedTable 353 2575 39 2339 43 39572754923520 3167700363539712000 columns_949 rows_949
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_949 : Record (value (fromColumns columns_949)) :=
  certified_record _ _ (pack_949) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_949 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_1192 : List RowCertificate := [
  ⟨⟨42, 40, [1604, 727, 0, 0, 140, 559, 1114, 2461]⟩, 42, 0⟩,
  ⟨⟨8, 7, [1730, 0, 853]⟩, 9, 854⟩,
  ⟨⟨4, 4, [0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [1101, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [939, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 1173]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1422, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [393, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 457]⟩, 1, 458⟩,
  ⟨⟨0, 0, [0, 1171]⟩, 1, 1172⟩,
  ⟨⟨0, 0, [0, 1779]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2304]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_1192 : allRowsOK certifiedTable 381 2887 35 2484 49 rows_1192 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_1192 : List ℕ := [42,9,4,3,2,2,1,1,1,1,1,1,0,0,0,0,0,0,0,0]
noncomputable def pack_1192 := compactAnchor certifiedTable 381 2887 35 2484 49 3798984472657920 104915660864990976000 columns_1192 rows_1192
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_1192 : Record (value (fromColumns columns_1192)) :=
  certified_record _ _ (pack_1192) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_1192 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_1197 : List RowCertificate := [
  ⟨⟨42, 39, [2943, 1604, 727, 0, 0, 140, 559, 1114, 2461]⟩, 42, 0⟩,
  ⟨⟨8, 7, [1730, 0, 853]⟩, 9, 854⟩,
  ⟨⟨4, 3, [3164, 0, 2948]⟩, 4, 0⟩,
  ⟨⟨3, 2, [1101, 0, 3449]⟩, 3, 0⟩,
  ⟨⟨2, 1, [3826, 0, 3082]⟩, 2, 0⟩,
  ⟨⟨2, 1, [939, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 1173]⟩, 1, 0⟩,
  ⟨⟨1, 0, [2696, 0, 2787]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1422, 0, 4060]⟩, 1, 0⟩,
  ⟨⟨1, 0, [393, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 457]⟩, 1, 458⟩,
  ⟨⟨0, 0, [0, 1171]⟩, 1, 1172⟩,
  ⟨⟨0, 0, [0, 1779]⟩, 1, 1780⟩,
  ⟨⟨0, 0, [0, 2304]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2760]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3161]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3516]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3833]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 4117]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_1197 : allRowsOK certifiedTable 381 2887 35 4264 49 rows_1197 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_1197 : List ℕ := [42,9,4,3,2,2,1,1,1,1,1,1,1,0,0,0,0,0,0,0]
noncomputable def pack_1197 := compactAnchor certifiedTable 381 2887 35 4264 49 4091214047477760 36300818659286877696000 columns_1197 rows_1197
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_1197 : Record (value (fromColumns columns_1197)) :=
  certified_record _ _ (pack_1197) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_1197 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_1609 : List RowCertificate := [
  ⟨⟨53, 47, [3011, 1998, 1216, 549, 108, 0, 0, 530, 1370, 2510, 3946]⟩, 52, 1⟩,
  ⟨⟨9, 7, [4398, 952, 0, 2074]⟩, 9, 0⟩,
  ⟨⟨4, 3, [4315, 0, 1586]⟩, 4, 0⟩,
  ⟨⟨3, 2, [2040, 0, 2353]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 2177]⟩, 3, 2178⟩,
  ⟨⟨2, 1, [1582, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 548]⟩, 1, 0⟩,
  ⟨⟨1, 0, [3118, 0, 2175]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1835, 0, 3459]⟩, 1, 0⟩,
  ⟨⟨1, 0, [796, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 60]⟩, 1, 61⟩,
  ⟨⟨0, 0, [0, 780]⟩, 1, 781⟩,
  ⟨⟨0, 0, [0, 1393]⟩, 1, 1394⟩,
  ⟨⟨0, 0, [0, 1922]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2382]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2786]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3145]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3464]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3751]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 4009]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 4244]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_1609 : allRowsOK certifiedTable 287 2271 45 4415 59 rows_1609 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_1609 : List ℕ := [52,9,4,3,3,2,1,1,1,1,1,1,1,0,0,0,0,0,0,0]
noncomputable def pack_1609 := compactAnchor certifiedTable 287 2271 45 4415 59 5027283821540671488 20903968356678846817297920000 columns_1609 rows_1609
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_1609 : Record (value (fromColumns columns_1609)) :=
  certified_record _ _ (pack_1609) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_1609 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_2082 : List RowCertificate := [
  ⟨⟨62, 58, [2794, 1808, 1001, 283, 0, 301, 764, 1307, 2009, 3252]⟩, 61, 284⟩,
  ⟨⟨9, 8, [2509, 0, 392, 1620]⟩, 10, 393⟩,
  ⟨⟨4, 4, [0, 388, 2867]⟩, 4, 0⟩,
  ⟨⟨3, 2, [2834, 0, 1377]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 1369]⟩, 3, 1370⟩,
  ⟨⟨2, 1, [2123, 0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [0, 0]⟩, 1, 1⟩,
  ⟨⟨1, 0, [3453, 0, 1621]⟩, 1, 0⟩,
  ⟨⟨1, 0, [2174, 0, 2901]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1139, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [284, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 433]⟩, 1, 434⟩,
  ⟨⟨0, 0, [0, 1044]⟩, 1, 1045⟩,
  ⟨⟨0, 0, [0, 1571]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2030]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2433]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2790]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3108]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3394]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_2082 : allRowsOK certifiedTable 343 2822 36 3527 69 rows_2082 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_2082 : List ℕ := [61,10,4,3,3,2,1,1,1,1,1,1,1,0,0,0,0,0,0,0]
noncomputable def pack_2082 := compactAnchor certifiedTable 343 2822 36 3527 69 3860953974943235702784 20686129404919694876160000 columns_2082 rows_2082
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_2082 : Record (value (fromColumns columns_2082)) :=
  certified_record _ _ (pack_2082) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_2082 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_2444 : List RowCertificate := [
  ⟨⟨67, 62, [2842, 1938, 1190, 518, 0, 0, 215, 782, 1418, 2190]⟩, 66, 1⟩,
  ⟨⟨10, 9, [320, 0, 479]⟩, 11, 480⟩,
  ⟨⟨5, 4, [122, 0, 1883]⟩, 4, 123⟩,
  ⟨⟨3, 3, [0, 936]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 999]⟩, 3, 1000⟩,
  ⟨⟨2, 1, [2301, 0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [229, 0]⟩, 1, 230⟩,
  ⟨⟨1, 1, [0, 1352]⟩, 1, 0⟩,
  ⟨⟨1, 0, [2266, 0, 2601]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1256, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [422, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 277]⟩, 1, 278⟩,
  ⟨⟨0, 0, [0, 874]⟩, 1, 875⟩,
  ⟨⟨0, 0, [0, 1388]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1835]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2229]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2577]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2888]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_2444 : allRowsOK certifiedTable 116 971 103 2987 74 rows_2444 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_2444 : List ℕ := [66,11,4,3,3,2,1,1,1,1,1,1,1,0,0,0,0,0,0,0]
noncomputable def pack_2444 := compactAnchor certifiedTable 116 971 103 2987 74 185325790797275313733632 275785082319587700269329920000 columns_2444 rows_2444
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_2444 : Record (value (fromColumns columns_2444)) :=
  certified_record _ _ (pack_2444) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_2444 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_2624 : List RowCertificate := [
  ⟨⟨69, 65, [2040, 935, 357, 0, 0, 70, 279, 695, 1380, 2263]⟩, 68, 1⟩,
  ⟨⟨10, 9, [664, 0, 150]⟩, 11, 151⟩,
  ⟨⟨5, 4, [364, 0, 1678]⟩, 5, 0⟩,
  ⟨⟨3, 3, [0, 768]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 866]⟩, 3, 867⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [345, 0]⟩, 1, 346⟩,
  ⟨⟨1, 1, [0, 1279]⟩, 1, 0⟩,
  ⟨⟨1, 0, [2396, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1359, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [502, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 216]⟩, 1, 217⟩,
  ⟨⟨0, 0, [0, 828]⟩, 1, 829⟩,
  ⟨⟨0, 0, [0, 1356]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1815]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2219]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_2624 : allRowsOK certifiedTable 335 2827 36 2411 77 rows_2624 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_2624 : List ℕ := [68,11,5,3,3,2,1,1,1,1,1,1,1,0,0,0,0,0,0,0]
noncomputable def pack_2624 := compactAnchor certifiedTable 335 2827 36 2411 77 988404217585468339912704 11323436487690762491696640000 columns_2624 rows_2624
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_2624 : Record (value (fromColumns columns_2624)) :=
  certified_record _ _ (pack_2624) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_2624 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_2982 : List RowCertificate := [
  ⟨⟨73, 70, [1310, 651, 193, 0, 0, 190, 507, 1010]⟩, 73, 0⟩,
  ⟨⟨11, 10, [357, 0]⟩, 11, 0⟩,
  ⟨⟨5, 4, [715, 0, 1283]⟩, 5, 0⟩,
  ⟨⟨3, 3, [0, 473]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 620]⟩, 3, 621⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [504, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 1105]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1448, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [600, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 111]⟩, 1, 112⟩,
  ⟨⟨0, 0, [0, 718]⟩, 1, 719⟩,
  ⟨⟨0, 0, [0, 1241]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_2982 : allRowsOK certifiedTable 337 2879 35 1452 82 rows_2982 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_2982 : List ℕ := [73,11,5,3,3,2,2,1,1,1,1,1,1,0,0,0,0,0,0,0]
noncomputable def pack_2982 := compactAnchor certifiedTable 337 2879 35 1452 82 36147354243125699288236032 44680452686320693705182720000 columns_2982 rows_2982
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_2982 : Record (value (fromColumns columns_2982)) :=
  certified_record _ _ (pack_2982) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_2982 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_3338 : List RowCertificate := [
  ⟨⟨78, 74, [1705, 1031, 482, 119, 0, 0, 236, 760, 1342]⟩, 78, 0⟩,
  ⟨⟨11, 10, [863, 0, 1250]⟩, 11, 0⟩,
  ⟨⟨5, 4, [1073, 0, 922]⟩, 5, 0⟩,
  ⟨⟨3, 3, [0, 194]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 392]⟩, 3, 393⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [670, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 956]⟩, 2, 957⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1565, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [708, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 11]⟩, 1, 12⟩,
  ⟨⟨0, 0, [0, 624]⟩, 1, 625⟩,
  ⟨⟨0, 0, [0, 1153]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1613]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_3338 : allRowsOK certifiedTable 295 2551 40 1987 87 rows_3338 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_3338 : List ℕ := [78,11,5,3,3,2,2,2,1,1,1,1,1,0,0,0,0,0,0,0]
noncomputable def pack_3338 := compactAnchor certifiedTable 295 2551 40 1987 87 1301304752752525174376497152 64607315064616404111132541440000 columns_3338 rows_3338
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_3338 : Record (value (fromColumns columns_3338)) :=
  certified_record _ _ (pack_3338) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_3338 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_3571 : List RowCertificate := [
  ⟨⟨82, 78, [980, 401, 56, 0, 0, 279, 613, 1112]⟩, 81, 1⟩,
  ⟨⟨11, 10, [1199, 0, 907]⟩, 11, 0⟩,
  ⟨⟨5, 4, [1310, 0, 678]⟩, 5, 0⟩,
  ⟨⟨3, 3, [0, 7]⟩, 4, 8⟩,
  ⟨⟨2, 2, [0, 238]⟩, 3, 239⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [779, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 855]⟩, 2, 856⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1639, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [778, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [55, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 560]⟩, 1, 561⟩,
  ⟨⟨0, 0, [0, 1091]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1554]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_3571 : allRowsOK certifiedTable 294 2563 40 1665 90 rows_3571 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_3571 : List ℕ := [81,11,5,4,3,2,2,2,1,1,1,1,1,0,0,0,0,0,0,0]
noncomputable def pack_3571 := compactAnchor certifiedTable 294 2563 40 1665 90 13013047527525251743764971520 1386383384110871361672737280000 columns_3571 rows_3571
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_3571 : Record (value (fromColumns columns_3571)) :=
  certified_record _ _ (pack_3571) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_3571 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_3970 : List RowCertificate := [
  ⟨⟨87, 83, [1369, 817, 424, 134, 0, 68, 237, 455, 772, 1382]⟩, 86, 135⟩,
  ⟨⟨11, 11, [0, 364]⟩, 12, 365⟩,
  ⟨⟨5, 4, [1628, 0, 292]⟩, 5, 0⟩,
  ⟨⟨4, 3, [274, 0]⟩, 4, 0⟩,
  ⟨⟨2, 2, [0, 0]⟩, 3, 1⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [921, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 677]⟩, 2, 678⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [861, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [154, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 448]⟩, 1, 449⟩,
  ⟨⟨0, 0, [0, 967]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1419]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_3970 : allRowsOK certifiedTable 284 2507 40 1628 95 rows_3970 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_3970 : List ℕ := [86,12,5,4,3,2,2,2,1,1,1,1,1,0,0,0,0,0,0,0]
noncomputable def pack_3970 := compactAnchor certifiedTable 284 2507 40 1628 95 624626281321212083700718632960 62857847933994209692438402560000 columns_3970 rows_3970
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_3970 : Record (value (fromColumns columns_3970)) :=
  certified_record _ _ (pack_3970) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_3970 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_4337 : List RowCertificate := [
  ⟨⟨92, 87, [1662, 1122, 682, 291, 0, 0, 190, 474, 943, 1505]⟩, 91, 1⟩,
  ⟨⟨11, 11, [0, 7, 1195]⟩, 12, 8⟩,
  ⟨⟨5, 5, [0, 39]⟩, 5, 0⟩,
  ⟨⟨4, 3, [470, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [160, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1037, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 573]⟩, 2, 574⟩,
  ⟨⟨1, 1, [0, 1843]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1786, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [937, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [224, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 382]⟩, 1, 383⟩,
  ⟨⟨0, 0, [0, 905]⟩, 1, 906⟩,
  ⟨⟨0, 0, [0, 1361]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1761]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_4337 : allRowsOK certifiedTable 333 2965 34 1872 100 rows_4337 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_4337 : List ℕ := [91,12,5,4,3,2,2,2,1,1,1,1,1,1,0,0,0,0,0,0]
noncomputable def pack_4337 := compactAnchor certifiedTable 333 2965 34 1872 100 21415758216727271441167495987200 68006176438333308841065141181440000 columns_4337 rows_4337
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_4337 : Record (value (fromColumns columns_4337)) :=
  certified_record _ _ (pack_4337) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_4337 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_4814 : List RowCertificate := [
  ⟨⟨97, 94, [1142, 657, 261, 0, 0, 43, 466, 1014]⟩, 97, 0⟩,
  ⟨⟨12, 11, [544, 0, 609]⟩, 12, 0⟩,
  ⟨⟨6, 5, [353, 0]⟩, 6, 0⟩,
  ⟨⟨4, 3, [764, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [405, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1197, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 400]⟩, 2, 401⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1035, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [328, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 273]⟩, 1, 274⟩,
  ⟨⟨0, 0, [0, 792]⟩, 1, 793⟩,
  ⟨⟨0, 0, [0, 1244]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_4814 : allRowsOK certifiedTable 199 1796 56 1468 107 rows_4814 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_4814 : List ℕ := [97,12,6,4,3,2,2,2,1,1,1,1,1,1,0,0,0,0,0,0]
noncomputable def pack_4814 := compactAnchor certifiedTable 199 1796 56 1468 107 1827478034494060496312959657574400 2479493797035382036845751495680000 columns_4814 rows_4814
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_4814 : Record (value (fromColumns columns_4814)) :=
  certified_record _ _ (pack_4814) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_4814 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_4992 : List RowCertificate := [
  ⟨⟨100, 96, [1504, 812, 384, 0, 0, 125, 455, 908, 1480]⟩, 99, 1⟩,
  ⟨⟨12, 11, [800, 0, 364, 1270]⟩, 13, 365⟩,
  ⟨⟨6, 5, [534, 0]⟩, 6, 0⟩,
  ⟨⟨4, 3, [909, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [521, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1291, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 331]⟩, 2, 332⟩,
  ⟨⟨1, 1, [0, 1611]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1099, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [381, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 230]⟩, 1, 231⟩,
  ⟨⟨0, 0, [0, 757]⟩, 1, 758⟩,
  ⟨⟨0, 0, [0, 1216]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1620]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_4992 : allRowsOK certifiedTable 239 2170 47 1687 109 rows_4992 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_4992 : List ℕ := [99,13,6,4,3,2,2,2,1,1,1,1,1,1,0,0,0,0,0,0]
noncomputable def pack_4992 := compactAnchor certifiedTable 239 2170 47 1687 109 10964868206964362977877757945446400 110361543126815348969826241336320000 columns_4992 rows_4992
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_4992 : Record (value (fromColumns columns_4992)) :=
  certified_record _ _ (pack_4992) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_4992 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_5236 : List RowCertificate := [
  ⟨⟨103, 99, [1355, 794, 355, 117, 0, 0, 39, 194, 541, 1000, 1572]⟩, 102, 118⟩,
  ⟨⟨12, 11, [1113, 0, 29, 588]⟩, 14, 589⟩,
  ⟨⟨6, 5, [756, 0]⟩, 6, 0⟩,
  ⟨⟨4, 3, [1072, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [659, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1374, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 229]⟩, 2, 230⟩,
  ⟨⟨1, 1, [0, 1495]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1148, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [438, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 165]⟩, 1, 166⟩,
  ⟨⟨0, 0, [0, 686]⟩, 1, 687⟩,
  ⟨⟨0, 0, [0, 1140]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1539]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_5236 : allRowsOK certifiedTable 197 1803 56 1790 113 rows_5236 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_5236 : List ℕ := [102,14,6,4,3,2,2,2,1,1,1,1,1,1,0,0,0,0,0,0]
noncomputable def pack_5236 := compactAnchor certifiedTable 197 1803 56 1790 113 131578418483572355734533095345356800 5639866344547112413626362156805120000 columns_5236 rows_5236
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_5236 : Record (value (fromColumns columns_5236)) :=
  certified_record _ _ (pack_5236) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_5236 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_5878 : List RowCertificate := [
  ⟨⟨112, 106, [1847, 1299, 864, 539, 250, 71, 0, 0, 35, 282, 701, 1155, 1677]⟩, 111, 72⟩,
  ⟨⟨13, 12, [491, 0, 31, 1040]⟩, 15, 1041⟩,
  ⟨⟨6, 5, [1116, 0, 1830]⟩, 6, 0⟩,
  ⟨⟨4, 3, [1344, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [884, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1528, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 75]⟩, 2, 76⟩,
  ⟨⟨1, 1, [0, 1340]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1245, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [535, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 68]⟩, 1, 69⟩,
  ⟨⟨0, 0, [0, 589]⟩, 1, 590⟩,
  ⟨⟨0, 0, [0, 1042]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1441]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1794]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_5878 : allRowsOK certifiedTable 301 2790 36 1848 122 rows_5878 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_5878 : List ℕ := [111,15,6,4,3,2,2,2,1,1,1,1,1,1,0,0,0,0,0,0]
noncomputable def pack_5878 := compactAnchor certifiedTable 301 2790 36 1848 122 101052225395383569204121417225234022400 122323433683010567710519289626182400250880000 columns_5878 rows_5878
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_5878 : Record (value (fromColumns columns_5878)) :=
  certified_record _ _ (pack_5878) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_5878 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_6661 : List RowCertificate := [
  ⟨⟨126, 120, [1888, 1253, 812, 436, 155, 0, 0, 122, 396, 790, 1272, 1843]⟩, 124, 156⟩,
  ⟨⟨14, 12, [2065, 775, 0, 185, 1669]⟩, 16, 1670⟩,
  ⟨⟨6, 5, [1670, 0, 1228]⟩, 6, 0⟩,
  ⟨⟨4, 3, [1767, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [1233, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 1644]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1769, 0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [160, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 1108]⟩, 1, 0⟩,
  ⟨⟨1, 0, [2246, 0, 2135]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1398, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [686, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [80, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 442]⟩, 1, 443⟩,
  ⟨⟨0, 0, [0, 897]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1297]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1651]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1967]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2250]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_6661 : allRowsOK certifiedTable 214 2023 50 2269 136 rows_6661 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_6661 : List ℕ := [124,16,6,4,3,2,2,2,1,1,1,1,1,1,0,0,0,0,0,0]
noncomputable def pack_6661 := compactAnchor certifiedTable 214 2023 50 2269 136 1241729745658473298380243974863675667251200 17531886445234035833544970585868416189440000 columns_6661 rows_6661
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_6661 : Record (value (fromColumns columns_6661)) :=
  certified_record _ _ (pack_6661) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_6661 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_7060 : List RowCertificate := [
  ⟨⟨131, 123, [3574, 2676, 1903, 1283, 784, 434, 201, 57, 0, 0, 114, 313, 568, 935, 1356, 1970, 2718, 3625]⟩, 131, 0⟩,
  ⟨⟨15, 12, [2943, 1307, 179, 0, 1100, 3345]⟩, 16, 1101⟩,
  ⟨⟨6, 5, [1905, 0, 954, 3094]⟩, 6, 0⟩,
  ⟨⟨4, 3, [1942, 0, 2875]⟩, 4, 0⟩,
  ⟨⟨3, 2, [1379, 0, 2207]⟩, 4, 2208⟩,
  ⟨⟨2, 2, [0, 1484]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1864, 0, 3580]⟩, 2, 0⟩,
  ⟨⟨2, 1, [263, 0]⟩, 2, 0⟩,
  ⟨⟨1, 0, [3322, 0, 999]⟩, 1, 0⟩,
  ⟨⟨1, 0, [2300, 0, 2021]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1457, 0, 2864]⟩, 1, 0⟩,
  ⟨⟨1, 0, [748, 0, 3573]⟩, 1, 0⟩,
  ⟨⟨1, 0, [145, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 374]⟩, 1, 375⟩,
  ⟨⟨0, 0, [0, 827]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1225]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1577]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1892]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2174]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2428]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2659]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2869]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3061]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3238]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3401]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3551]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_7060 : allRowsOK certifiedTable 309 2947 34 3684 143 rows_7060 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_7060 : List ℕ := [131,16,6,4,4,2,2,2,1,1,1,1,1,1,0,0,0,0,0,0]
noncomputable def pack_7060 := compactAnchor certifiedTable 309 2947 34 3684 143 190729688933141498631205474539060582489784320 39625568998476803382740195050213541738451541268843520000 columns_7060 rows_7060
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_7060 : Record (value (fromColumns columns_7060)) :=
  certified_record _ _ (pack_7060) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_7060 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_8055 : List RowCertificate := [
  ⟨⟨149, 140, [3070, 2420, 1899, 1403, 957, 537, 242, 121, 48, 0, 0, 168, 384, 624, 911, 1431, 1997, 2655, 3426]⟩, 148, 49⟩,
  ⟨⟨15, 13, [3114, 1092, 0, 164, 1450, 3084]⟩, 17, 1451⟩,
  ⟨⟨6, 5, [2518, 0, 286, 1736]⟩, 6, 0⟩,
  ⟨⟨4, 3, [2409, 0, 2316]⟩, 4, 0⟩,
  ⟨⟨3, 2, [1764, 0, 1753]⟩, 4, 1754⟩,
  ⟨⟨2, 2, [0, 1108]⟩, 2, 0⟩,
  ⟨⟨2, 1, [2130, 0, 3211]⟩, 2, 0⟩,
  ⟨⟨2, 1, [524, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 742]⟩, 1, 0⟩,
  ⟨⟨1, 0, [2472, 0, 1767]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1625, 0, 2613]⟩, 1, 0⟩,
  ⟨⟨1, 0, [915, 0, 3324]⟩, 1, 0⟩,
  ⟨⟨1, 0, [309, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 211]⟩, 1, 212⟩,
  ⟨⟨0, 0, [0, 666]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1065]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1418]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1733]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2016]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2272]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2503]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2714]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2907]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3084]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3248]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 3399]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_8055 : allRowsOK certifiedTable 235 2292 44 3466 160 rows_8055 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_8055 : List ℕ := [148,17,6,4,4,2,2,2,1,1,1,1,1,1,0,0,0,0,0,0]
noncomputable def pack_8055 := compactAnchor certifiedTable 235 2292 44 3466 160 37498982681767083762884045938175623002151515586560 8110889881583232539081911214953580023987489453961456640000 columns_8055 rows_8055
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_8055 : Record (value (fromColumns columns_8055)) :=
  certified_record _ _ (pack_8055) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_8055 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_9179 : List RowCertificate := [
  ⟨⟨167, 159, [2616, 2015, 1480, 1011, 694, 419, 209, 62, 0, 0, 125, 291, 518, 766, 1115, 1484, 1914, 2443]⟩, 166, 63⟩,
  ⟨⟨16, 14, [2679, 714, 0, 400, 1148, 2871]⟩, 18, 1149⟩,
  ⟨⟨7, 6, [338, 0, 818]⟩, 6, 339⟩,
  ⟨⟨4, 3, [2880, 0, 1821]⟩, 4, 0⟩,
  ⟨⟨3, 2, [2150, 0, 1349]⟩, 4, 1350⟩,
  ⟨⟨2, 2, [0, 768]⟩, 2, 0⟩,
  ⟨⟨2, 1, [2408, 0, 2905]⟩, 2, 0⟩,
  ⟨⟨2, 1, [776, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 510]⟩, 1, 0⟩,
  ⟨⟨1, 0, [2665, 0, 1551]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1805, 0, 2411]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1083, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [468, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 61]⟩, 1, 62⟩,
  ⟨⟨0, 0, [0, 522]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 928]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1287]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1607]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1895]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2154]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2389]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2604]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2800]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_9179 : allRowsOK certifiedTable 285 2839 36 2963 179 rows_9179 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_9179 : List ℕ := [166,18,6,4,4,2,2,2,1,1,1,1,1,1,0,0,0,0,0,0]
noncomputable def pack_9179 := compactAnchor certifiedTable 285 2839 36 2963 179 14745199974193725608906213007625665774414010352884776960 1644405528643732969623241228161934432565109892153850880000 columns_9179 rows_9179
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_9179 : Record (value (fromColumns columns_9179)) :=
  certified_record _ _ (pack_9179) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_9179 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_9749 : List RowCertificate := [
  ⟨⟨175, 168, [1731, 1340, 988, 696, 424, 250, 96, 0, 0, 19, 133, 267, 457, 815, 1210, 1624]⟩, 174, 97⟩,
  ⟨⟨16, 15, [990, 0, 88, 512]⟩, 18, 513⟩,
  ⟨⟨7, 6, [539, 0, 579]⟩, 7, 0⟩,
  ⟨⟨4, 4, [0, 1596]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 1170]⟩, 4, 1171⟩,
  ⟨⟨2, 2, [0, 629]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [838, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 416]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0, 1430]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1107, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [508, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 8]⟩, 1, 9⟩,
  ⟨⟨0, 0, [0, 458]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 853]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1203]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1515]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_9749 : allRowsOK certifiedTable 115 1154 87 1790 187 rows_9749 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_9749 : List ℕ := [174,18,7,4,4,2,2,2,1,1,1,1,1,1,0,0,0,0,0,0]
noncomputable def pack_9749 := compactAnchor certifiedTable 115 1154 87 1790 187 5033028257858125007839987373269560584333315533784670535680 41341962195538308077161662718358085330364256704773120000 columns_9749 rows_9749
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_9749 : Record (value (fromColumns columns_9749)) :=
  certified_record _ _ (pack_9749) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_9749 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_10935 : List RowCertificate := [
  ⟨⟨190, 185, [1101, 733, 435, 191, 0, 0, 17, 120, 290, 546, 851, 1206]⟩, 189, 1⟩,
  ⟨⟨18, 16, [572, 120, 0, 809]⟩, 18, 0⟩,
  ⟨⟨7, 6, [913, 0, 189]⟩, 7, 0⟩,
  ⟨⟨4, 4, [0, 1277]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 911]⟩, 4, 912⟩,
  ⟨⟨2, 2, [0, 415]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [982, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 270]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1197, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [599, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [83, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 365]⟩, 1, 366⟩,
  ⟨⟨0, 0, [0, 760]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1110]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_10935 : allRowsOK certifiedTable 83 844 119 1279 202 rows_10935 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_10935 : List ℕ := [189,18,7,4,4,2,2,2,1,1,1,1,1,1,1,0,0,0,0,0]
noncomputable def pack_10935 := compactAnchor certifiedTable 83 844 119 1279 202 175917087950394709607360753330450091975929688971793156387373056 114662121822385871048157281976979878052272015360000 columns_10935 rows_10935
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_10935 : Record (value (fromColumns columns_10935)) :=
  certified_record _ _ (pack_10935) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_10935 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_11146 : List RowCertificate := [
  ⟨⟨192, 186, [1226, 827, 481, 188, 85, 0, 0, 67, 218, 420, 671, 988]⟩, 191, 1⟩,
  ⟨⟨18, 16, [689, 180, 0, 746]⟩, 18, 0⟩,
  ⟨⟨7, 6, [952, 0, 145]⟩, 8, 146⟩,
  ⟨⟨4, 4, [0, 1238]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 880]⟩, 4, 881⟩,
  ⟨⟨2, 2, [0, 391]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [995, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 253]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0, 1263]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1204, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [607, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [93, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 354]⟩, 1, 355⟩,
  ⟨⟨0, 0, [0, 748]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1096]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_11146 : allRowsOK certifiedTable 49 499 201 1383 204 rows_11146 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_11146 : List ℕ := [191,18,8,4,4,2,2,2,1,1,1,1,1,1,1,0,0,0,0,0]
noncomputable def pack_11146 := compactAnchor certifiedTable 49 499 201 1383 204 938224469068771784572590684429067157204958341182896834065989632 2607033788350064360583255901069812998154447808481280000 columns_11146 rows_11146
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_11146 : Record (value (fromColumns columns_11146)) :=
  certified_record _ _ (pack_11146) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_11146 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_12415 : List RowCertificate := [
  ⟨⟨206, 201, [1053, 685, 365, 142, 0, 0, 15, 62, 156, 266, 422, 609, 811, 1044]⟩, 205, 1⟩,
  ⟨⟨18, 17, [732, 0, 209, 1001]⟩, 19, 210⟩,
  ⟨⟨8, 7, [241, 0]⟩, 8, 0⟩,
  ⟨⟨4, 4, [0, 957]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 648]⟩, 4, 649⟩,
  ⟨⟨2, 2, [0, 189]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 114]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [718, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [188, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 273]⟩, 1, 274⟩,
  ⟨⟨0, 0, [0, 678]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1038]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_12415 : allRowsOK certifiedTable 248 2559 40 1134 219 rows_12415 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_12415 : List ℕ := [205,19,8,4,4,2,2,2,1,1,1,1,1,1,1,0,0,0,0,0]
noncomputable def pack_12415 := compactAnchor certifiedTable 248 2559 40 1134 219 23057804551834135377655988660528754455469056192910872594005761196032 222538871488013615498866430303862309505035035842560000 columns_12415 rows_12415
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_12415 : Record (value (fromColumns columns_12415)) :=
  certified_record _ _ (pack_12415) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_12415 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_13550 : List RowCertificate := [
  ⟨⟨217, 215, [535, 245, 0, 0, 42, 128, 269, 537]⟩, 217, 0⟩,
  ⟨⟨19, 18, [159, 0, 404]⟩, 19, 0⟩,
  ⟨⟨8, 7, [490, 0]⟩, 8, 0⟩,
  ⟨⟨4, 4, [0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 464]⟩, 4, 465⟩,
  ⟨⟨2, 2, [0, 45]⟩, 3, 46⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 17]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [243, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 206]⟩, 1, 207⟩,
  ⟨⟨0, 0, [0, 602]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_13550 : allRowsOK certifiedTable 134 1395 72 718 231 rows_13550 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_13550 : List ℕ := [217,19,8,4,4,3,2,2,1,1,1,1,1,1,1,0,0,0,0,0]
noncomputable def pack_13550 := compactAnchor certifiedTable 134 1395 72 718 231 110185562018364721591358751145780074624534796527190089835888864168771584 814579929282094853004908817143562002977228800000 columns_13550 rows_13550
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_13550 : Record (value (fromColumns columns_13550)) :=
  certified_record _ _ (pack_13550) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_13550 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_13559 : List RowCertificate := [
  ⟨⟨217, 213, [1233, 840, 535, 245, 0, 0, 42, 128, 269, 537, 874, 1306]⟩, 217, 0⟩,
  ⟨⟨19, 17, [1229, 159, 0, 404, 1078]⟩, 19, 0⟩,
  ⟨⟨8, 7, [490, 0]⟩, 8, 0⟩,
  ⟨⟨4, 4, [0, 727]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 464]⟩, 4, 465⟩,
  ⟨⟨2, 2, [0, 45]⟩, 3, 46⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1239, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 17]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0, 1033]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [761, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [243, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 206]⟩, 1, 207⟩,
  ⟨⟨0, 0, [0, 602]⟩, 1, 603⟩,
  ⟨⟨0, 0, [0, 953]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1265]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_13559 : allRowsOK certifiedTable 134 1395 72 1321 231 rows_13559 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_13559 : List ℕ := [217,19,8,4,4,3,2,2,1,1,1,1,1,1,1,1,0,0,0,0]
noncomputable def pack_13559 := compactAnchor certifiedTable 134 1395 72 1321 231 117072159644512516690818673092391329288568221310139470450631918179319808 2808562442454139252450622943729504548957085953740800000 columns_13559 rows_13559
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_13559 : Record (value (fromColumns columns_13559)) :=
  certified_record _ _ (pack_13559) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_13559 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_14056 : List RowCertificate := [
  ⟨⟨223, 218, [815, 519, 266, 69, 0, 0, 96, 220, 358, 523, 729, 990]⟩, 222, 1⟩,
  ⟨⟨19, 18, [358, 0, 208, 688]⟩, 19, 0⟩,
  ⟨⟨8, 7, [634, 0]⟩, 8, 0⟩,
  ⟨⟨4, 4, [0, 623]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 378]⟩, 4, 379⟩,
  ⟨⟨3, 2, [29, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [34, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 994]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [802, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [279, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 176]⟩, 1, 177⟩,
  ⟨⟨0, 0, [0, 577]⟩, 1, 578⟩,
  ⟨⟨0, 0, [0, 931]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_14056 : allRowsOK certifiedTable 215 2249 45 1135 236 rows_14056 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_14056 : List ℕ := [222,19,8,4,4,3,2,2,2,1,1,1,1,1,1,1,0,0,0,0]
noncomputable def pack_14056 := compactAnchor certifiedTable 215 2249 45 1135 236 4162565676249333926784663932173913930260203424360514504911357090820259840 10110244534860074087659081432305312358339298937753600000 columns_14056 rows_14056
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_14056 : Record (value (fromColumns columns_14056)) :=
  certified_record _ _ (pack_14056) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_14056 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_15681 : List RowCertificate := [
  ⟨⟨238, 230, [827, 567, 347, 205, 128, 64, 25, 0, 0, 38, 152, 343, 583]⟩, 237, 1⟩,
  ⟨⟨20, 18, [794, 119, 0, 145]⟩, 20, 0⟩,
  ⟨⟨8, 7, [849, 0]⟩, 8, 0⟩,
  ⟨⟨4, 4, [0, 430]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 224]⟩, 4, 225⟩,
  ⟨⟨3, 2, [152, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [117, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [843, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [328, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 120]⟩, 1, 121⟩,
  ⟨⟨0, 0, [0, 515]⟩, 1, 516⟩]
set_option maxRecDepth 65536 in
def rowOK_15681 : allRowsOK certifiedTable 125 1318 76 863 251 rows_15681 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_15681 : List ℕ := [237,20,8,4,4,3,2,2,2,1,1,1,1,1,1,1,0,0,0,0]
noncomputable def pack_15681 := compactAnchor certifiedTable 125 1318 76 863 251 204598428119007261169319801594212217500149518714168008945403023727997411655680 3001960811377514920522975114093891377245002588884008362101043200000 columns_15681 rows_15681
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_15681 : Record (value (fromColumns columns_15681)) :=
  certified_record _ _ (pack_15681) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_15681 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_16282 : List RowCertificate := [
  ⟨⟨243, 238, [671, 397, 198, 74, 0, 0, 36, 97, 195, 341, 511]⟩, 242, 1⟩,
  ⟨⟨21, 19, [339, 38, 0, 710]⟩, 21, 0⟩,
  ⟨⟨8, 8, [0]⟩, 8, 0⟩,
  ⟨⟨4, 4, [0, 326]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 140]⟩, 4, 141⟩,
  ⟨⟨3, 2, [220, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [164, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [356, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 90]⟩, 1, 91⟩,
  ⟨⟨0, 0, [0, 483]⟩, 1, 484⟩]
set_option maxRecDepth 65536 in
def rowOK_16282 : allRowsOK certifiedTable 71 752 133 717 257 rows_16282 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_16282 : List ℕ := [242,21,8,4,4,3,2,2,2,1,1,1,1,1,1,1,0,0,0,0]
noncomputable def pack_16282 := compactAnchor certifiedTable 71 752 133 717 257 9820724549712348536127350476522186440007176898280064429379345138943875759472640 76319165872234043335733604497817523631500682119052390400000 columns_16282 rows_16282
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_16282 : Record (value (fromColumns columns_16282)) :=
  certified_record _ _ (pack_16282) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_16282 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_17443 : List RowCertificate := [
  ⟨⟨253, 247, [627, 410, 241, 96, 36, 0, 0, 11, 47, 118, 201, 319, 497]⟩, 252, 1⟩,
  ⟨⟨21, 20, [267, 0, 491]⟩, 21, 0⟩,
  ⟨⟨8, 8, [0, 687]⟩, 8, 0⟩,
  ⟨⟨4, 4, [0, 205]⟩, 5, 206⟩,
  ⟨⟨3, 3, [0, 39]⟩, 4, 40⟩,
  ⟨⟨3, 2, [310, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [225, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [399, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 55]⟩, 1, 56⟩,
  ⟨⟨0, 0, [0, 455]⟩, 1, 456⟩]
set_option maxRecDepth 65536 in
def rowOK_17443 : allRowsOK certifiedTable 263 2801 36 759 267 rows_17443 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_17443 : List ℕ := [252,21,8,5,4,3,2,2,2,1,1,1,1,1,1,1,0,0,0,0]
noncomputable def pack_17443 := compactAnchor certifiedTable 263 2801 36 759 267 12570527423631806126243008609948398643209186429798482469605561777848160972124979200 1595954799072132170010392287255459065417582821493304212172800000 columns_17443 rows_17443
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_17443 : Record (value (fromColumns columns_17443)) :=
  certified_record _ _ (pack_17443) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_17443 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_19508 : List RowCertificate := [
  ⟨⟨270, 267, [250, 141, 43, 0, 0, 32, 97, 194, 387]⟩, 270, 0⟩,
  ⟨⟨21, 21, [0, 40]⟩, 22, 41⟩,
  ⟨⟨8, 8, [0, 362]⟩, 8, 0⟩,
  ⟨⟨5, 4, [41, 0]⟩, 5, 0⟩,
  ⟨⟨4, 3, [159, 0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [336, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [15, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 382]⟩, 1, 383⟩]
set_option maxRecDepth 65536 in
def rowOK_19508 : allRowsOK certifiedTable 239 2573 39 424 286 rows_19508 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_19508 : List ℕ := [270,22,8,5,4,3,2,2,2,1,1,1,1,1,1,1,0,0,0,0]
noncomputable def pack_19508 := compactAnchor certifiedTable 239 2573 39 424 286 4942932511410804277736770873569469520888143451179640082768420580038342464815095821107200 64532265338167269362426182780868057728466434613726515200000 columns_19508 rows_19508
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_19508 : Record (value (fromColumns columns_19508)) :=
  certified_record _ _ (pack_19508) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_19508 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_20710 : List RowCertificate := [
  ⟨⟨280, 277, [357, 178, 62, 0, 0, 41, 166, 362]⟩, 280, 0⟩,
  ⟨⟨22, 21, [214, 0, 255]⟩, 22, 0⟩,
  ⟨⟨8, 8, [0, 183]⟩, 9, 184⟩,
  ⟨⟨5, 4, [182, 0]⟩, 5, 0⟩,
  ⟨⟨4, 3, [276, 0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [405, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [515, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [56, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 346]⟩, 1, 347⟩]
set_option maxRecDepth 65536 in
def rowOK_20710 : allRowsOK certifiedTable 268 2903 35 531 296 rows_20710 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_20710 : List ℕ := [280,22,9,5,4,3,2,2,2,1,1,1,1,1,1,1,0,0,0,0]
noncomputable def pack_20710 := compactAnchor certifiedTable 268 2903 35 531 296 6748750522246218107203271166046849052519278525343935259673150231945683578627544161085030400 1685320641825309404867407290269381774519849409401294745600000 columns_20710 rows_20710
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_20710 : Record (value (fromColumns columns_20710)) :=
  certified_record _ _ (pack_20710) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_20710 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_22135 : List RowCertificate := [
  ⟨⟨293, 289, [204, 87, 29, 0, 0, 86, 182]⟩, 292, 1⟩,
  ⟨⟨23, 22, [12, 0]⟩, 23, 0⟩,
  ⟨⟨9, 8, [6, 0]⟩, 9, 0⟩,
  ⟨⟨5, 5, [0]⟩, 5, 0⟩,
  ⟨⟨4, 4, [0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [96, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 297]⟩, 1, 298⟩]
set_option maxRecDepth 65536 in
def rowOK_22135 : allRowsOK certifiedTable 61 665 151 299 308 rows_22135 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_22135 : List ℕ := [292,23,9,5,4,3,2,2,2,1,1,1,1,1,1,1,0,0,0,0]
noncomputable def pack_22135 := compactAnchor certifiedTable 61 665 151 299 308 41464323208680764050656898044191840578678447259713138235431835025074279907087631325706426777600 164165879072473362278011312231271899081349895373986933657600000 columns_22135 rows_22135
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_22135 : Record (value (fromColumns columns_22135)) :=
  certified_record _ _ (pack_22135) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_22135 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_22372 : List RowCertificate := [
  ⟨⟨295, 289, [595, 383, 230, 105, 10, 0, 0, 75, 160, 347, 563, 815]⟩, 294, 1⟩,
  ⟨⟨23, 21, [590, 68, 0, 571]⟩, 23, 0⟩,
  ⟨⟨9, 8, [46, 0]⟩, 9, 0⟩,
  ⟨⟨5, 4, [349, 0]⟩, 5, 0⟩,
  ⟨⟨4, 3, [407, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [673, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [473, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 533]⟩, 2, 534⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [550, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [104, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 287]⟩, 1, 288⟩,
  ⟨⟨0, 0, [0, 634]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_22372 : allRowsOK certifiedTable 12 131 764 823 311 rows_22372 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_22372 : List ℕ := [294,23,9,5,4,3,2,2,2,2,1,1,1,1,1,1,0,0,0,0]
noncomputable def pack_22372 := compactAnchor certifiedTable 12 131 764 823 311 182443022118195361822890351394444098546185167942737808235900074110326831591185577833108277821440 1819287749374061453025181864248765267066611272683581564675926118400000 columns_22372 rows_22372
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_22372 : Record (value (fromColumns columns_22372)) :=
  certified_record _ _ (pack_22372) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_22372 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_24049 : List RowCertificate := [
  ⟨⟨310, 303, [892, 660, 465, 298, 177, 66, 1, 0, 44, 116, 242, 377, 530, 692, 899]⟩, 309, 2⟩,
  ⟨⟨23, 22, [401, 0, 253]⟩, 24, 254⟩,
  ⟨⟨9, 8, [282, 0]⟩, 9, 0⟩,
  ⟨⟨5, 4, [539, 0]⟩, 5, 0⟩,
  ⟨⟨4, 3, [565, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [814, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [569, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 467]⟩, 2, 468⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [619, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [159, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 244]⟩, 1, 245⟩,
  ⟨⟨0, 0, [0, 602]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 921]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_24049 : allRowsOK certifiedTable 272 2993 34 969 326 rows_24049 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_24049 : List ℕ := [309,24,9,5,4,3,2,2,2,2,1,1,1,1,1,1,0,0,0,0]
noncomputable def pack_24049 := compactAnchor certifiedTable 272 2993 34 969 326 8967439423153538424318706551739716331742093374721448750410960442670784426369953521652938071479418880 436095223284189181449410213238321946280072842789784560623045903574732800000 columns_24049 rows_24049
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_24049 : Record (value (fromColumns columns_24049)) :=
  certified_record _ _ (pack_24049) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_24049 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_25241 : List RowCertificate := [
  ⟨⟨321, 313, [1104, 868, 650, 441, 276, 164, 60, 25, 0, 0, 17, 43, 112, 215, 394, 674, 971]⟩, 321, 0⟩,
  ⟨⟨23, 22, [609, 0, 33, 859]⟩, 24, 34⟩,
  ⟨⟨9, 8, [429, 0]⟩, 9, 0⟩,
  ⟨⟨5, 4, [648, 0, 890]⟩, 5, 0⟩,
  ⟨⟨4, 3, [652, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [881, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [615, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 408]⟩, 2, 409⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1165, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [644, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [190, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 207]⟩, 1, 208⟩,
  ⟨⟨0, 0, [0, 560]⟩, 1, 561⟩,
  ⟨⟨0, 0, [0, 875]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1158]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_25241 : allRowsOK certifiedTable 163 1803 56 1212 338 rows_25241 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_25241 : List ℕ := [321,24,9,5,4,3,2,2,2,2,1,1,1,1,1,1,1,0,0,0]
noncomputable def pack_25241 := compactAnchor certifiedTable 163 1803 56 1212 338 38891257281780240055774682155686223865098885901850763145311723030425387893376701955554577537296152657920 4938201702399068004399465666990704566390113150878822519098068029080356107673600000 columns_25241 rows_25241
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_25241 : Record (value (fromColumns columns_25241)) :=
  certified_record _ _ (pack_25241) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_25241 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_26043 : List RowCertificate := [
  ⟨⟨330, 321, [1584, 1266, 966, 673, 423, 207, 66, 24, 0, 0, 32, 130, 236, 359, 514, 733, 960, 1203, 1479, 1778]⟩, 329, 1⟩,
  ⟨⟨24, 22, [940, 152, 0, 630, 1627]⟩, 24, 0⟩,
  ⟨⟨9, 8, [556, 0, 1552]⟩, 9, 0⟩,
  ⟨⟨5, 4, [742, 0, 777]⟩, 5, 0⟩,
  ⟨⟨4, 3, [727, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [941, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 1143]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [656, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 359]⟩, 2, 360⟩,
  ⟨⟨1, 1, [0, 1198]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1785, 0, 1902]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1185, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [668, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [218, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 177]⟩, 1, 178⟩,
  ⟨⟨0, 0, [0, 527]⟩, 1, 528⟩,
  ⟨⟨0, 0, [0, 840]⟩, 1, 841⟩,
  ⟨⟨0, 0, [0, 1120]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1373]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1602]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1812]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_26043 : allRowsOK certifiedTable 161 1789 56 1908 346 rows_26043 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_26043 : List ℕ := [329,24,9,5,4,3,2,2,2,2,1,1,1,1,1,1,1,1,0,0]
noncomputable def pack_26043 := compactAnchor certifiedTable 161 1789 56 1908 346 10509281967698838201738225222514321826657832279255672885488678934443838150743571017323192507856027029340160 12373871429955192266282722915198848921187660325530479024897712068487147436851200000 columns_26043 rows_26043
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_26043 : Record (value (fromColumns columns_26043)) :=
  certified_record _ _ (pack_26043) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_26043 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_27539 : List RowCertificate := [
  ⟨⟨344, 334, [1944, 1618, 1357, 1103, 866, 661, 479, 322, 180, 86, 0, 0, 23, 54, 109, 179, 272, 419, 589, 775, 968, 1184, 1415, 1670, 1969]⟩, 344, 0⟩,
  ⟨⟨24, 22, [1504, 434, 0, 349, 1067, 1963]⟩, 25, 350⟩,
  ⟨⟨9, 8, [756, 0, 1354]⟩, 9, 0⟩,
  ⟨⟨5, 4, [898, 0, 623]⟩, 5, 0⟩,
  ⟨⟨4, 3, [855, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [1049, 0, 2015]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 1052]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1996, 0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [730, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 294]⟩, 2, 295⟩,
  ⟨⟨1, 1, [0, 1139]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1843, 0, 1850]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1238, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [717, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [263, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 135]⟩, 1, 136⟩,
  ⟨⟨0, 0, [0, 488]⟩, 1, 489⟩,
  ⟨⟨0, 0, [0, 803]⟩, 1, 804⟩,
  ⟨⟨0, 0, [0, 1086]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1341]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1573]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1784]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1976]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_27539 : allRowsOK certifiedTable 133 1488 68 2074 361 rows_27539 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_27539 : List ℕ := [344,25,9,5,4,3,2,2,2,2,1,1,1,1,1,1,1,1,0,0]
noncomputable def pack_27539 := compactAnchor certifiedTable 133 1488 68 2074 361 516552227276333295291837246137023946423885772189974833667539546985783532785348002643469558146139440546127544320 9583021017308273916639171681249724769282442546826908045334910221965694218329674362470400000 columns_27539 rows_27539
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_27539 : Record (value (fromColumns columns_27539)) :=
  certified_record _ _ (pack_27539) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_27539 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_29142 : List RowCertificate := [
  ⟨⟨361, 349, [2068, 1752, 1490, 1251, 1027, 810, 616, 437, 281, 170, 81, 14, 0, 0, 22, 88, 183, 301, 433, 659, 949, 1276, 1630, 1999]⟩, 360, 15⟩,
  ⟨⟨24, 22, [1965, 668, 0, 107, 578, 1226]⟩, 26, 579⟩,
  ⟨⟨9, 8, [917, 0, 1170]⟩, 9, 0⟩,
  ⟨⟨5, 4, [1019, 0, 485]⟩, 5, 0⟩,
  ⟨⟨4, 3, [953, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [1128, 0, 1902]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 961]⟩, 2, 0⟩,
  ⟨⟨2, 1, [2043, 0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [784, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 234]⟩, 2, 235⟩,
  ⟨⟨1, 1, [0, 1076]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1870, 0, 1782]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1268, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [749, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [298, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 98]⟩, 1, 99⟩,
  ⟨⟨0, 0, [0, 449]⟩, 1, 450⟩,
  ⟨⟨0, 0, [0, 763]⟩, 1, 764⟩,
  ⟨⟨0, 0, [0, 1044]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1298]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1528]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1737]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1929]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 2105]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_29142 : allRowsOK certifiedTable 154 1733 58 2142 378 rows_29142 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_29142 : List ℕ := [360,26,9,5,4,3,2,2,2,2,1,1,1,1,1,1,1,1,0,0]
noncomputable def pack_29142 := compactAnchor certifiedTable 154 1733 58 2142 378 50779150150172668260368768644254002029253666949363286048853807626890464406930850051863631443998091563446522116833280 3661024343818130773731342367192392838175136537611907305360977477371483579494285757423979315200000 columns_29142 rows_29142
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_29142 : Record (value (fromColumns columns_29142)) :=
  certified_record _ _ (pack_29142) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_29142 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_30656 : List RowCertificate := [
  ⟨⟨376, 367, [1544, 1238, 995, 787, 607, 441, 296, 158, 41, 0, 0, 6, 68, 157, 259, 402, 591, 815, 1045, 1288, 1558]⟩, 375, 42⟩,
  ⟨⟨25, 23, [1171, 203, 0, 154, 483, 1150]⟩, 27, 484⟩,
  ⟨⟨9, 8, [1123, 0, 933]⟩, 9, 0⟩,
  ⟨⟨5, 4, [1175, 0, 307]⟩, 5, 0⟩,
  ⟨⟨4, 3, [1078, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [1229, 0, 1757]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 845]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [852, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 158]⟩, 2, 159⟩,
  ⟨⟨1, 1, [0, 993]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0, 1695]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1306, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [791, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [343, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 50]⟩, 1, 51⟩,
  ⟨⟨0, 0, [0, 399]⟩, 1, 400⟩,
  ⟨⟨0, 0, [0, 710]⟩, 1, 711⟩,
  ⟨⟨0, 0, [0, 989]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1241]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1470]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1678]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_30656 : allRowsOK certifiedTable 56 635 158 1847 393 rows_30656 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_30656 : List ℕ := [375,27,9,5,4,3,2,2,2,2,1,1,1,1,1,1,1,1,0,0]
noncomputable def pack_30656 := compactAnchor certifiedTable 56 635 158 1847 393 2495896788181286990333645716402372707741876237895104235873262352476920106529465141749201212735394196526523455086589378560 44296114977032170789625208925840062621678105713260408350040711758814892296926008524800000 columns_30656 rows_30656
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_30656 : Record (value (fromColumns columns_30656)) :=
  certified_record _ _ (pack_30656) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_30656 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_32096 : List RowCertificate := [
  ⟨⟨389, 378, [1399, 1138, 904, 683, 503, 370, 271, 178, 98, 45, 13, 0, 0, 6, 26, 66, 132, 211, 297, 402, 540, 684, 861, 1064, 1279, 1540]⟩, 388, 14⟩,
  ⟨⟨26, 24, [426, 34, 0, 139, 618, 1260]⟩, 27, 140⟩,
  ⟨⟨9, 8, [1257, 0, 799]⟩, 9, 0⟩,
  ⟨⟨5, 4, [1278, 0, 203]⟩, 6, 204⟩,
  ⟨⟨4, 3, [1163, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [1301, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 783]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [901, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 114]⟩, 2, 115⟩,
  ⟨⟨1, 1, [0, 953]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1340, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [823, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [373, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 22]⟩, 1, 23⟩,
  ⟨⟨0, 0, [0, 372]⟩, 1, 373⟩,
  ⟨⟨0, 0, [0, 685]⟩, 1, 686⟩,
  ⟨⟨0, 0, [0, 965]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1218]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1448]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_32096 : allRowsOK certifiedTable 97 1105 91 1555 407 rows_32096 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_32096 : List ℕ := [388,27,9,6,4,3,2,2,2,2,1,1,1,1,1,1,1,1,0,0]
noncomputable def pack_32096 := compactAnchor certifiedTable 97 1105 91 1555 407 25557983110976378781016532135960296527276812676045867375342206489363661890861723051511820418410436572431600180086675236454400 5635286582275254242573442554064896400102074085528587966726760776530546775028576713122736947200000 columns_32096 rows_32096
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_32096 : Record (value (fromColumns columns_32096)) :=
  certified_record _ _ (pack_32096) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_32096 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_33966 : List RowCertificate := [
  ⟨⟨405, 395, [1446, 1189, 953, 750, 554, 390, 253, 129, 51, 6, 0, 0, 19, 51, 90, 180, 315, 463, 630, 822, 1033, 1257]⟩, 404, 7⟩,
  ⟨⟨27, 24, [894, 293, 58, 0, 286, 739]⟩, 28, 287⟩,
  ⟨⟨9, 8, [1423, 0, 671]⟩, 9, 0⟩,
  ⟨⟨5, 4, [1412, 0, 96]⟩, 6, 97⟩,
  ⟨⟨4, 3, [1274, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [1401, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 731]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [970, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 69]⟩, 2, 70⟩,
  ⟨⟨1, 1, [0, 927]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1402, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [872, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [412, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [7, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 351]⟩, 1, 352⟩,
  ⟨⟨0, 0, [0, 671]⟩, 1, 672⟩,
  ⟨⟨0, 0, [0, 958]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1217]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1452]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_33966 : allRowsOK certifiedTable 262 2999 34 1485 423 rows_33966 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_33966 : List ℕ := [404,28,9,6,4,3,2,2,2,2,1,1,1,1,1,1,1,1,0,0]
noncomputable def pack_33966 := compactAnchor certifiedTable 262 2999 34 1485 423 2512451971741421939689049175093440989817419793306012946465640266730405418519270822855817994411419556816316024103240522444413337600 314924252358823317867222596813346078463113942230836906684610540107687511813068424976006758400000 columns_33966 rows_33966
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_33966 : Record (value (fromColumns columns_33966)) :=
  certified_record _ _ (pack_33966) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_33966 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_34868 : List RowCertificate := [
  ⟨⟨413, 401, [1582, 1299, 1061, 854, 686, 523, 380, 249, 124, 49, 18, 0, 0, 24, 67, 123, 233, 368, 533, 717, 919, 1144, 1400]⟩, 411, 19⟩,
  ⟨⟨27, 24, [1155, 475, 151, 0, 183, 529, 1192]⟩, 29, 530⟩,
  ⟨⟨9, 8, [1451, 0, 586]⟩, 9, 0⟩,
  ⟨⟨5, 4, [1426, 0, 41]⟩, 6, 42⟩,
  ⟨⟨4, 3, [1282, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [1399, 0, 1558]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 680]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [968, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 44]⟩, 2, 45⟩,
  ⟨⟨1, 1, [0, 881]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0, 1584]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1381, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [865, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [416, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [21, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 328]⟩, 1, 329⟩,
  ⟨⟨0, 0, [0, 640]⟩, 1, 641⟩,
  ⟨⟨0, 0, [0, 920]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1172]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1401]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_34868 : allRowsOK certifiedTable 112 1285 78 1606 431 rows_34868 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_34868 : List ℕ := [411,29,9,6,4,3,2,2,2,2,1,1,1,1,1,1,1,1,0,0]
noncomputable def pack_34868 := compactAnchor certifiedTable 112 1285 78 1606 431 482390778574353012420297441617940670044944600314754485721402931212237840355699997988317054926992554908732676627822180309327360819200 113121008030009821358394056680731742948201880943295431028390984017559939962070679272240351743590400000 columns_34868 rows_34868
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_34868 : Record (value (fromColumns columns_34868)) :=
  certified_record _ _ (pack_34868) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_34868 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_36403 : List RowCertificate := [
  ⟨⟨424, 415, [1374, 1096, 874, 675, 508, 358, 226, 119, 41, 0, 0, 12, 41, 89, 142, 278, 420, 590, 784, 990, 1236, 1494]⟩, 423, 42⟩,
  ⟨⟨28, 25, [876, 358, 11, 0, 150, 617]⟩, 30, 618⟩,
  ⟨⟨9, 9, [0, 446, 1478]⟩, 9, 0⟩,
  ⟨⟨6, 5, [65, 0]⟩, 6, 0⟩,
  ⟨⟨4, 3, [1367, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [1470, 0, 1481]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 615]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1017, 0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 838]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0, 1543]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1414, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [896, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [446, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [50, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 300]⟩, 1, 301⟩,
  ⟨⟨0, 0, [0, 612]⟩, 1, 613⟩,
  ⟨⟨0, 0, [0, 893]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1146]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1376]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_36403 : allRowsOK certifiedTable 161 1856 54 1574 443 rows_36403 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_36403 : List ℕ := [423,30,9,6,4,3,2,2,2,2,1,1,1,1,1,1,1,1,0,0]
noncomputable def pack_36403 := compactAnchor certifiedTable 161 1856 54 1574 443 2963808943560824908310307481300627476756139624333851560272299609367989291145420787640219985471442257359253565201339475820507304873164800 2198652004099002933014721549473478020568000787655113055601411410099198702120322713529639321600000 columns_36403 rows_36403
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_36403 : Record (value (fromColumns columns_36403)) :=
  certified_record _ _ (pack_36403) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_36403 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_40772 : List RowCertificate := [
  ⟨⟨459, 448, [1424, 1180, 970, 776, 594, 445, 313, 203, 104, 27, 10, 0, 0, 5, 43, 157, 277, 413, 565, 733, 912, 1106, 1307]⟩, 459, 0⟩,
  ⟨⟨30, 27, [917, 394, 36, 0, 1004]⟩, 30, 0⟩,
  ⟨⟨9, 9, [0, 91, 776]⟩, 9, 0⟩,
  ⟨⟨6, 5, [347, 0]⟩, 6, 0⟩,
  ⟨⟨4, 4, [0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 1310]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 456]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1166, 0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [121, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 741]⟩, 2, 742⟩,
  ⟨⟨1, 1, [0, 1466]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1529, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [997, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [534, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [127, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 232]⟩, 1, 233⟩,
  ⟨⟨0, 0, [0, 554]⟩, 1, 555⟩,
  ⟨⟨0, 0, [0, 842]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1103]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1339]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_40772 : allRowsOK certifiedTable 251 2929 35 1530 479 rows_40772 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_40772 : List ℕ := [459,30,9,6,4,3,2,2,2,2,2,1,1,1,1,1,1,1,0,0]
noncomputable def pack_40772 := compactAnchor certifiedTable 251 2929 35 1530 479 222186981542156557404654008760267518084886455628630427410992285270384103006507135937279520323120400942145327456194735197839039544308554077411737600 495114146844190576284313886896137583780831662105696393241275945555887656856086723935764347842715057766400000 columns_40772 rows_40772
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_40772 : Record (value (fromColumns columns_40772)) :=
  certified_record _ _ (pack_40772) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_40772 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_43038 : List RowCertificate := [
  ⟨⟨479, 468, [1240, 1036, 837, 671, 514, 389, 270, 176, 88, 41, 0, 0, 15, 82, 189, 317, 456, 599, 753, 911, 1125, 1360]⟩, 478, 1⟩,
  ⟨⟨30, 28, [852, 267, 0, 759]⟩, 30, 0⟩,
  ⟨⟨10, 9, [74, 0, 512]⟩, 10, 0⟩,
  ⟨⟨6, 5, [470, 0]⟩, 6, 0⟩,
  ⟨⟨4, 4, [0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 1205]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 374]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1211, 0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [174, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 682]⟩, 2, 683⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1024, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [564, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [160, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 197]⟩, 1, 198⟩,
  ⟨⟨0, 0, [0, 516]⟩, 1, 517⟩,
  ⟨⟨0, 0, [0, 802]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1061]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1295]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_43038 : allRowsOK certifiedTable 207 2429 42 1399 498 rows_43038 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_43038 : List ℕ := [478,30,10,6,4,3,2,2,2,2,2,1,1,1,1,1,1,1,0,0]
noncomputable def pack_43038 := compactAnchor certifiedTable 207 2429 42 1399 498 155319957571698902891428321259870848695585266731497852701939097679785520796100817715045873534890865025540652588471233769872845819475257600184060110438400 7048626911027654642879611068169894120767329005585077444787370516920172075025396840408304486497977548800000 columns_43038 rows_43038
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_43038 : Record (value (fromColumns columns_43038)) :=
  certified_record _ _ (pack_43038) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_43038 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_44115 : List RowCertificate := [
  ⟨⟨488, 476, [1511, 1255, 1003, 792, 597, 451, 346, 261, 186, 116, 55, 0, 0, 19, 67, 130, 218, 311, 413, 530, 652, 789, 950, 1115, 1310, 1529]⟩, 487, 1⟩,
  ⟨⟨30, 28, [1082, 386, 0, 621, 1510]⟩, 30, 0⟩,
  ⟨⟨10, 9, [160, 0, 414]⟩, 10, 0⟩,
  ⟨⟨6, 5, [529, 0]⟩, 6, 0⟩,
  ⟨⟨4, 4, [0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 1135]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 326]⟩, 3, 327⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1219, 0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [199, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 642]⟩, 2, 643⟩,
  ⟨⟨1, 1, [0, 1350]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1544, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1025, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [573, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [175, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 176]⟩, 1, 177⟩,
  ⟨⟨0, 0, [0, 489]⟩, 1, 490⟩,
  ⟨⟨0, 0, [0, 771]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1025]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1256]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1466]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_44115 : allRowsOK certifiedTable 243 2860 35 1638 508 rows_44115 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_44115 : List ℕ := [487,30,10,6,4,3,3,2,2,2,2,1,1,1,1,1,1,1,0,0]
noncomputable def pack_44115 := compactAnchor certifiedTable 243 2860 35 1638 508 90884363744811243749041486268632999465302464647459314952448934870914499025832707051546842571273283306373501857482596217342739496652950732907701458907955200 151819456617207104442702443176652154268980742123690125446727703558812440928869338401849212412452805531648000000 columns_44115 rows_44115
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_44115 : Record (value (fromColumns columns_44115)) :=
  certified_record _ _ (pack_44115) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_44115 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_47900 : List RowCertificate := [
  ⟨⟨520, 507, [1432, 1208, 998, 803, 645, 515, 389, 273, 190, 120, 60, 18, 0, 0, 13, 41, 118, 210, 306, 424, 575, 734, 907, 1120, 1338]⟩, 519, 1⟩,
  ⟨⟨30, 29, [711, 0, 290, 846]⟩, 30, 0⟩,
  ⟨⟨10, 9, [392, 0, 179]⟩, 11, 180⟩,
  ⟨⟨6, 5, [706, 0]⟩, 6, 0⟩,
  ⟨⟨4, 4, [0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 1004]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 216]⟩, 3, 217⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1298, 0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [275, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 568]⟩, 2, 569⟩,
  ⟨⟨1, 1, [0, 1277]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1075, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [622, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [223, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 128]⟩, 1, 129⟩,
  ⟨⟨0, 0, [0, 443]⟩, 1, 444⟩,
  ⟨⟨0, 0, [0, 725]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 980]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1211]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1421]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_47900 : allRowsOK certifiedTable 235 2788 36 1540 540 rows_47900 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_47900 : List ℕ := [519,30,11,6,4,3,3,2,2,2,2,1,1,1,1,1,1,1,0,0]
noncomputable def pack_47900 := compactAnchor certifiedTable 235 2788 36 1540 540 520460493335643175460290153161349071106479429878711902948442627174149006570900447938056366740905734505889251785177338190213832214895899812983745003388207277644185600 36290119839145517658212550649851485722921025772138698750592140003658891760499292626887938887246073029083785216000000 columns_47900 rows_47900
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_47900 : Record (value (fromColumns columns_47900)) :=
  certified_record _ _ (pack_47900) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_47900 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_51287 : List RowCertificate := [
  ⟨⟨547, 535, [1027, 844, 692, 549, 423, 336, 258, 194, 133, 81, 42, 8, 0, 0, 43, 133, 249, 369, 497, 638, 792, 950, 1121]⟩, 546, 9⟩,
  ⟨⟨30, 29, [991, 0, 2, 268, 916]⟩, 31, 3⟩,
  ⟨⟨11, 9, [615, 23, 0]⟩, 11, 0⟩,
  ⟨⟨6, 5, [857, 0]⟩, 6, 0⟩,
  ⟨⟨4, 4, [0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 887]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 120]⟩, 3, 121⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [340, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 503]⟩, 2, 504⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1115, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [662, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [264, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 87]⟩, 1, 88⟩,
  ⟨⟨0, 0, [0, 401]⟩, 1, 402⟩,
  ⟨⟨0, 0, [0, 683]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 938]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_51287 : allRowsOK certifiedTable 187 2234 45 1127 567 rows_51287 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_51287 : List ℕ := [546,31,11,6,4,3,3,2,2,2,2,1,1,1,1,1,1,1,0,0]
noncomputable def pack_51287 := compactAnchor certifiedTable 187 2234 45 1127 567 104782537393903752643478247867132434608233172735584040770444705836498009993104993554642315419848698521327486991339669613467198591084803144121454732929176224197701675463475200 2435409497504741391123724099595833907638869193606287890711397827387579096363181766119954553690647629601626112000000 columns_51287 rows_51287
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_51287 : Record (value (fromColumns columns_51287)) :=
  certified_record _ _ (pack_51287) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_51287 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_53142 : List RowCertificate := [
  ⟨⟨562, 551, [979, 820, 670, 532, 407, 286, 178, 116, 58, 12, 0, 0, 24, 53, 94, 160, 259, 361, 472, 595, 747, 906, 1070]⟩, 560, 13⟩,
  ⟨⟨31, 30, [159, 0, 101, 580]⟩, 32, 102⟩,
  ⟨⟨11, 9, [840, 138, 0]⟩, 11, 0⟩,
  ⟨⟨6, 5, [939, 0]⟩, 6, 0⟩,
  ⟨⟨4, 4, [0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 818]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 66]⟩, 3, 67⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [375, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 463]⟩, 2, 464⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [682, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [286, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 63]⟩, 1, 64⟩,
  ⟨⟨0, 0, [0, 376]⟩, 1, 377⟩,
  ⟨⟨0, 0, [0, 657]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 910]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_53142 : allRowsOK certifiedTable 167 2003 50 1087 582 rows_53142 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_53142 : List ℕ := [560,32,11,6,4,3,3,2,2,2,2,1,1,1,1,1,1,1,0,0]
noncomputable def pack_53142 := compactAnchor certifiedTable 167 2003 50 1087 582 2575135638992578624966121419582646712931938453149713385974449090637775093590548321598889543758201614860144320299163720420569872574500122069928871516467434885882716376190366515200 27682198711885538650505909161936500336707965648575413822156532646749412324478146195812369934552264316928000000 columns_53142 rows_53142
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_53142 : Record (value (fromColumns columns_53142)) :=
  certified_record _ _ (pack_53142) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_53142 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_56054 : List RowCertificate := [
  ⟨⟨582, 571, [996, 803, 615, 462, 358, 274, 203, 135, 87, 43, 19, 0, 0, 11, 27, 63, 103, 162, 233, 320, 466, 631, 800, 989]⟩, 582, 0⟩,
  ⟨⟨32, 30, [471, 104, 0, 273, 669]⟩, 33, 274⟩,
  ⟨⟨11, 10, [285, 0]⟩, 11, 0⟩,
  ⟨⟨6, 5, [1055, 0]⟩, 6, 0⟩,
  ⟨⟨4, 4, [0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 741]⟩, 3, 0⟩,
  ⟨⟨3, 2, [1, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [424, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 420]⟩, 2, 421⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [716, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [318, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 35]⟩, 1, 36⟩,
  ⟨⟨0, 0, [0, 349]⟩, 1, 350⟩,
  ⟨⟨0, 0, [0, 632]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 887]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_56054 : allRowsOK certifiedTable 129 1555 65 1081 604 rows_56054 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_56054 : List ℕ := [582,33,11,6,4,3,3,2,2,2,2,1,1,1,1,1,1,1,0,0]
noncomputable def pack_56054 := compactAnchor certifiedTable 129 1555 65 1081 604 16201352566753692745514854401961760157955921772699483180469263577987573939220816781213263213414800099021544144812095383822316848228074239997586418275508142017396131241281138554254131200 99564565850580972315010448112564733915482862492121832765941895845102267345193616473236870027109727733495745312768000000 columns_56054 rows_56054
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_56054 : Record (value (fromColumns columns_56054)) :=
  certified_record _ _ (pack_56054) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_56054 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_57067 : List RowCertificate := [
  ⟨⟨591, 581, [1197, 1013, 849, 697, 548, 420, 295, 190, 97, 19, 0, 0, 3, 27, 65, 116, 185, 289, 404, 542, 703, 868, 1067]⟩, 590, 20⟩,
  ⟨⟨32, 30, [659, 199, 0, 175, 473]⟩, 34, 474⟩,
  ⟨⟨11, 10, [351, 0, 1132]⟩, 11, 0⟩,
  ⟨⟨6, 5, [1100, 0, 1150]⟩, 6, 0⟩,
  ⟨⟨4, 4, [0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 699]⟩, 3, 0⟩,
  ⟨⟨3, 2, [33, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [444, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 396]⟩, 2, 397⟩,
  ⟨⟨1, 1, [0, 1103]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1178, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [726, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [330, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 21]⟩, 1, 22⟩,
  ⟨⟨0, 0, [0, 334]⟩, 1, 335⟩,
  ⟨⟨0, 0, [0, 615]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 869]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1099]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_57067 : allRowsOK certifiedTable 97 1172 86 1248 613 rows_57067 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_57067 : List ℕ := [590,34,11,6,4,3,3,2,2,2,2,1,1,1,1,1,1,1,0,0]
noncomputable def pack_57067 := compactAnchor certifiedTable 97 1172 86 1248 613 6221319385633418014277704090353315900655073960716601541300197213947228392660793643985893073951283238024272951607844627387769669719580508159073184617795126534680114396651957204833586380800 892139252033819593966482659291792903932285573140140350151509931806915350856053484106776904107285084696664064000000 columns_57067 rows_57067
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_57067 : Record (value (fromColumns columns_57067)) :=
  certified_record _ _ (pack_57067) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_57067 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_61084 : List RowCertificate := [
  ⟨⟨623, 613, [1020, 837, 660, 528, 398, 291, 195, 127, 74, 31, 0, 0, 29, 61, 101, 151, 205, 269, 344, 437, 540, 665, 810, 987, 1168]⟩, 623, 0⟩,
  ⟨⟨34, 31, [648, 146, 13, 0, 559]⟩, 35, 560⟩,
  ⟨⟨11, 10, [562, 0, 896]⟩, 11, 0⟩,
  ⟨⟨6, 6, [0, 962]⟩, 6, 0⟩,
  ⟨⟨4, 4, [0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 571]⟩, 3, 0⟩,
  ⟨⟨3, 2, [133, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [508, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 324]⟩, 2, 325⟩,
  ⟨⟨1, 1, [0, 1023]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [763, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [370, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [22, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 288]⟩, 1, 289⟩,
  ⟨⟨0, 0, [0, 566]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 817]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1045]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_61084 : allRowsOK certifiedTable 23 280 358 1174 646 rows_61084 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_61084 : List ℕ := [623,35,11,6,4,3,3,2,2,2,2,1,1,1,1,1,1,1,0,0]
noncomputable def pack_61084 := compactAnchor certifiedTable 23 280 358 1174 646 80161089897799027848060000390098762635410982913216977032442621056760983048962265366972233513921013013641707943999249875039329925478959320146841480812000984283898703465476784267455479883781006950400 1104772668379603328355921811587655661970173758186462791414036520682480645381668175224360926989179501467508116277248000000 columns_61084 rows_61084
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_61084 : Record (value (fromColumns columns_61084)) :=
  certified_record _ _ (pack_61084) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_61084 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_64319 : List RowCertificate := [
  ⟨⟨651, 639, [1286, 1096, 921, 786, 659, 535, 418, 312, 209, 127, 51, 0, 0, 16, 44, 91, 162, 243, 342, 460, 582, 710, 849, 1001, 1163]⟩, 649, 52⟩,
  ⟨⟨34, 32, [638, 259, 0, 316, 743]⟩, 36, 744⟩,
  ⟨⟨11, 10, [739, 0, 726]⟩, 11, 0⟩,
  ⟨⟨6, 6, [0, 831]⟩, 6, 0⟩,
  ⟨⟨4, 4, [0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 480]⟩, 3, 0⟩,
  ⟨⟨3, 2, [214, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [568, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 273]⟩, 2, 274⟩,
  ⟨⟨1, 1, [0, 980]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1258, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [806, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [408, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [56, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 256]⟩, 1, 257⟩,
  ⟨⟨0, 0, [0, 538]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 792]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1022]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1232]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_64319 : allRowsOK certifiedTable 85 1041 97 1327 673 rows_64319 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_64319 : List ℕ := [649,36,11,6,4,3,3,2,2,2,2,1,1,1,1,1,1,1,0,0]
noncomputable def pack_64319 := compactAnchor certifiedTable 85 1041 97 1327 673 8069279520064753288781506845028627212402115854644102871241973166452563637908671011466074565992951053612067284712347913949047079930146423815900267448056775433261443220961515315843014138363093101826172518400 270064879152244357586833320995746437027088254788306643193248495293664974098838596426923602452309275950759612887382016000000 columns_64319 rows_64319
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_64319 : Record (value (fromColumns columns_64319)) :=
  certified_record _ _ (pack_64319) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_64319 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_68869 : List RowCertificate := [
  ⟨⟨687, 674, [1219, 1034, 870, 718, 595, 479, 373, 286, 202, 128, 64, 9, 0, 0, 22, 50, 92, 149, 219, 308, 426, 549, 676, 809, 980, 1170]⟩, 685, 10⟩,
  ⟨⟨34, 32, [1197, 539, 0, 33, 177, 641]⟩, 36, 178⟩,
  ⟨⟨11, 10, [935, 0, 522]⟩, 11, 0⟩,
  ⟨⟨6, 6, [0, 672]⟩, 7, 673⟩,
  ⟨⟨4, 4, [0, 1233]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 371]⟩, 3, 0⟩,
  ⟨⟨3, 2, [306, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [631, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 211]⟩, 2, 212⟩,
  ⟨⟨1, 1, [0, 919]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [846, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [448, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [96, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 217]⟩, 1, 218⟩,
  ⟨⟨0, 0, [0, 499]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 754]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 984]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1195]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_68869 : allRowsOK certifiedTable 157 1936 52 1291 709 rows_68869 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_68869 : List ℕ := [685,36,11,7,4,3,3,2,2,2,2,1,1,1,1,1,1,1,0,0]
noncomputable def pack_68869 := compactAnchor certifiedTable 157 1936 52 1291 709 693145832819213823552500311779961881220854663937990231024879473048466503203530556581400625488742370835851433175821101155699588373285537095612943469741144584741482585035812199122977127886702076914932176867639164928000 42490992493711234190633906916581427647066904309009895233916423006045928431226830466688278235059728026294574177039582009344000000 columns_68869 rows_68869
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_68869 : Record (value (fromColumns columns_68869)) :=
  certified_record _ _ (pack_68869) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_68869 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_71903 : List RowCertificate := [
  ⟨⟨708, 695, [1161, 974, 793, 651, 528, 415, 304, 219, 144, 78, 34, 6, 0, 0, 46, 103, 168, 243, 330, 427, 529, 635, 759, 893, 1033, 1175]⟩, 706, 7⟩,
  ⟨⟨36, 33, [922, 189, 38, 0, 287, 889]⟩, 37, 288⟩,
  ⟨⟨11, 10, [1081, 0, 400]⟩, 11, 0⟩,
  ⟨⟨6, 6, [0, 581]⟩, 7, 582⟩,
  ⟨⟨4, 4, [0, 1170]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 307]⟩, 3, 0⟩,
  ⟨⟨3, 2, [372, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [685, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 175]⟩, 2, 176⟩,
  ⟨⟨1, 1, [0, 898]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [889, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [483, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [123, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 196]⟩, 1, 197⟩,
  ⟨⟨0, 0, [0, 484]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 744]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 979]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1194]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_71903 : allRowsOK certifiedTable 236 2923 35 1250 730 rows_71903 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_71903 : List ℕ := [706,37,11,7,4,3,3,2,2,2,2,1,1,1,1,1,1,1,0,0]
noncomputable def pack_71903 := compactAnchor certifiedTable 236 2923 35 1250 730 2180448254382719862736159700774955928689116700280326133461432054993806436189435770693696226817450560724721257181309360896316554734318766036708313435181871272269654529259535437522724594552779551009455766873484815010627584000 10189303453639078994250240698116965911537454998934880445987531365948110834253984685818441591379198861950020774726147729168384000000 columns_71903 rows_71903
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_71903 : Record (value (fromColumns columns_71903)) :=
  certified_record _ _ (pack_71903) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_71903 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_74668 : List RowCertificate := [
  ⟨⟨727, 712, [1184, 1037, 899, 767, 638, 528, 427, 332, 241, 158, 109, 70, 33, 3, 0, 0, 6, 30, 57, 93, 136, 217, 308, 408, 513, 631, 764, 944, 1148]⟩, 725, 4⟩,
  ⟨⟨36, 34, [463, 175, 0, 149, 613]⟩, 37, 150⟩,
  ⟨⟨11, 10, [1176, 0, 302]⟩, 11, 0⟩,
  ⟨⟨6, 6, [0, 505]⟩, 7, 506⟩,
  ⟨⟨4, 4, [0, 1106]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 254]⟩, 4, 255⟩,
  ⟨⟨3, 2, [416, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 1219]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [716, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 145]⟩, 2, 146⟩,
  ⟨⟨1, 1, [0, 869]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [909, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [503, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [143, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 178]⟩, 1, 179⟩,
  ⟨⟨0, 0, [0, 466]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 726]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 962]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1177]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_74668 : allRowsOK certifiedTable 223 2771 37 1240 749 rows_74668 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_74668 : List ℕ := [725,37,11,7,4,4,3,2,2,2,2,1,1,1,1,1,1,1,0,0]
noncomputable def pack_74668 := compactAnchor certifiedTable 223 2771 37 1240 749 1333713330126108669959918313399883442930652885982666899170265170790024920286368051569699375259945439511449768232586709239876016156637603409162682940022071746528331406142493868045899937600368966112919802619659874474340567220224000 2929525880854636904313605200396617408546578974434187083411843471255627884726453425339208634116458726864885674749933454242745548163072000000 columns_74668 rows_74668
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_74668 : Record (value (fromColumns columns_74668)) :=
  certified_record _ _ (pack_74668) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_74668 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_78653 : List RowCertificate := [
  ⟨⟨752, 738, [1026, 891, 780, 672, 573, 479, 388, 302, 220, 152, 104, 64, 30, 8, 0, 0, 28, 62, 99, 144, 232, 325, 429, 548, 674, 809, 955]⟩, 751, 9⟩,
  ⟨⟨37, 34, [845, 386, 35, 0, 268, 732]⟩, 38, 269⟩,
  ⟨⟨11, 11, [0, 164]⟩, 11, 0⟩,
  ⟨⟨6, 6, [0, 389]⟩, 7, 390⟩,
  ⟨⟨4, 4, [0, 990]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 177]⟩, 4, 178⟩,
  ⟨⟨3, 2, [462, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [736, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 102]⟩, 2, 103⟩,
  ⟨⟨1, 1, [0, 806]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [909, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [514, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [163, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 148]⟩, 1, 149⟩,
  ⟨⟨0, 0, [0, 428]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 681]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 911]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_78653 : allRowsOK certifiedTable 79 986 102 1098 776 rows_78653 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_78653 : List ℕ := [751,38,11,7,4,4,3,2,2,2,2,1,1,1,1,1,1,1,0,0]
noncomputable def pack_78653 := compactAnchor certifiedTable 79 986 102 1098 776 134255979729630194372341565317593233381227418934927448940578557285726832398163071940103912842806964721391163408728272757879574417676393436707152264945592054754018396722618078417289367005047470945038815515364397363533388922897305698304000 796153955133788643526448093974950213407510209273271943358386518667263586218849039198082580420464543587335309927731606043190999887300608000000 columns_78653 rows_78653
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_78653 : Record (value (fromColumns columns_78653)) :=
  certified_record _ _ (pack_78653) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_78653 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_81172 : List RowCertificate := [
  ⟨⟨768, 753, [1189, 1027, 871, 718, 574, 472, 376, 292, 221, 159, 106, 64, 30, 13, 2, 0, 0, 8, 22, 45, 70, 109, 152, 216, 289, 389, 496, 618, 760, 941, 1130]⟩, 767, 3⟩,
  ⟨⟨37, 34, [1191, 614, 147, 0, 160, 520, 1171]⟩, 39, 521⟩,
  ⟨⟨11, 11, [0, 88, 1019]⟩, 11, 0⟩,
  ⟨⟨6, 6, [0, 334]⟩, 7, 335⟩,
  ⟨⟨4, 4, [0, 955]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 138]⟩, 4, 139⟩,
  ⟨⟨3, 2, [506, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 1113]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [773, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 79]⟩, 2, 80⟩,
  ⟨⟨1, 1, [0, 796]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [941, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [538, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [182, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 135]⟩, 1, 136⟩,
  ⟨⟨0, 0, [0, 421]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 678]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 911]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1124]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_81172 : allRowsOK certifiedTable 173 2165 47 1214 792 rows_81172 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_81172 : List ℕ := [767,39,11,7,4,4,3,2,2,2,2,1,1,1,1,1,1,1,0,0]
noncomputable def pack_81172 := compactAnchor certifiedTable 173 2165 47 1214 792 13197899831341566627578665236980685214308180190979107940654634495416090532069022623999975048099295859971636927731624125190593683555260180402059896253211481350539024471420247580733213934064186583781095720422381718424786264676496739366076416000 1031957928920734106927814428545753105862948948175920162368865897022157179822483212311655896435839451284954564539020814990903115267690615994368000000 columns_81172 rows_81172
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_81172 : Record (value (fromColumns columns_81172)) :=
  certified_record _ _ (pack_81172) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_81172 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_84935 : List RowCertificate := [
  ⟨⟨791, 779, [955, 777, 617, 496, 382, 295, 213, 155, 107, 68, 34, 7, 0, 0, 8, 29, 52, 89, 142, 205, 280, 359, 451, 553, 670, 801, 962, 1126]⟩, 790, 8⟩,
  ⟨⟨38, 35, [963, 334, 17, 0, 175, 633]⟩, 40, 634⟩,
  ⟨⟨12, 11, [37, 0, 782]⟩, 11, 38⟩,
  ⟨⟨6, 6, [0, 229]⟩, 7, 230⟩,
  ⟨⟨4, 4, [0, 850]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 68]⟩, 4, 69⟩,
  ⟨⟨3, 2, [549, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 1031]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [792, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 40]⟩, 2, 41⟩,
  ⟨⟨1, 1, [0, 739]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [942, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [549, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [201, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 108]⟩, 1, 109⟩,
  ⟨⟨0, 0, [0, 387]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 638]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 866]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1073]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_84935 : allRowsOK certifiedTable 44 553 181 1129 816 rows_84935 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_84935 : List ℕ := [790,40,11,7,4,4,3,2,2,2,2,1,1,1,1,1,1,1,0,0]
noncomputable def pack_84935 := compactAnchor certifiedTable 44 553 181 1129 816 166068012162585774816959117754387107751340972223233309055758488247985070549057689603800774032429207067987429957597385984350223547931685987103244293283289787223473697489727490326578926409503462135298154713651431993347864187233066939730275327803392000 1377651766388226906854919495900492336605882730428776983143203456269301230087748698840665869472778286332409110489237708919656356296704000000 columns_84935 rows_84935
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_84935 : Record (value (fromColumns columns_84935)) :=
  certified_record _ _ (pack_84935) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_84935 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_89369 : List RowCertificate := [
  ⟨⟨819, 804, [1105, 973, 842, 717, 602, 495, 393, 302, 233, 177, 129, 88, 50, 20, 2, 0, 0, 12, 32, 60, 96, 141, 194, 260, 333, 409, 492, 583, 681, 792, 913, 1063, 1221]⟩, 817, 21⟩,
  ⟨⟨38, 36, [678, 189, 0, 3, 289, 847]⟩, 41, 848⟩,
  ⟨⟨12, 11, [159, 0, 659]⟩, 11, 160⟩,
  ⟨⟨6, 6, [0, 134, 1156]⟩, 7, 135⟩,
  ⟨⟨4, 4, [0, 772]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0, 2]⟩, 4, 3⟩,
  ⟨⟨3, 2, [605, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 980]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [832, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 3]⟩, 2, 4⟩,
  ⟨⟨1, 1, [0, 705]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [969, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [574, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [225, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 85]⟩, 1, 86⟩,
  ⟨⟨0, 0, [0, 365]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 617]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 846]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1054]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1245]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_89369 : allRowsOK certifiedTable 103 1300 77 1257 843 rows_89369 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_89369 : List ℕ := [817,41,11,7,4,4,3,2,2,2,2,1,1,1,1,1,1,1,0,0]
noncomputable def pack_89369 := compactAnchor certifiedTable 103 1300 77 1257 843 33433906928907943951577802980817449452314261367670225333078594414038885120521353459327040082911069740260221572201786228337795841343234988597652125710173223410107101917245790636163102273044128443900620392388178679140492167294483276683765730968339757400064000 14433088478422185206250346878276149940068754917541478657840660725175070314720097783352549238014684999809247724927672624296182868534114243741696000000 columns_89369 rows_89369
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_89369 : Record (value (fromColumns columns_89369)) :=
  certified_record _ _ (pack_89369) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_89369 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_94500 : List RowCertificate := [
  ⟨⟨849, 835, [1109, 934, 787, 641, 518, 399, 291, 194, 134, 84, 56, 32, 11, 1, 0, 0, 8, 20, 54, 98, 156, 235, 334, 439, 547, 670, 799, 940, 1084, 1239]⟩, 848, 2⟩,
  ⟨⟨39, 36, [1250, 572, 190, 0, 89, 447, 894]⟩, 42, 895⟩,
  ⟨⟨12, 11, [295, 0, 515]⟩, 11, 296⟩,
  ⟨⟨6, 6, [0, 26, 932]⟩, 7, 27⟩,
  ⟨⟨4, 4, [0, 678]⟩, 4, 0⟩,
  ⟨⟨4, 3, [71, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [664, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 915]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [870, 0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [38, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 660]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0, 1255]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [991, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [598, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [250, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 59]⟩, 1, 60⟩,
  ⟨⟨0, 0, [0, 337]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 588]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 816]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1023]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1213]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_94500 : allRowsOK certifiedTable 22 279 359 1280 875 rows_94500 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_94500 : List ℕ := [848,42,11,7,4,4,3,2,2,2,2,1,1,1,1,1,1,1,0,0]
noncomputable def pack_94500 := compactAnchor certifiedTable 22 279 359 1280 875 107698152627875562199970753551606695557867148066404887138892452504458971148705173683099577493438129758094649636740280922620516184470499240152386586732556076780983698943932176881987669388470845523532401444563436072934668435905474855931769861475915252087386651230208000 4486237107885205919070734923558554118288128393683898657627090249555843439434093585381035885816299068725816998392621200285960651356031245037438976000000 columns_94500 rows_94500
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_94500 : Record (value (fromColumns columns_94500)) :=
  certified_record _ _ (pack_94500) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_94500 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_97149 : List RowCertificate := [
  ⟨⟨865, 853, [566, 449, 347, 266, 205, 152, 100, 64, 34, 17, 2, 0, 0, 6, 26, 61, 102, 172, 244, 335, 428, 534, 642]⟩, 863, 3⟩,
  ⟨⟨40, 38, [293, 3, 0, 272, 635]⟩, 42, 636⟩,
  ⟨⟨12, 11, [370, 0, 461]⟩, 12, 0⟩,
  ⟨⟨7, 6, [24, 0]⟩, 7, 0⟩,
  ⟨⟨4, 4, [0, 652]⟩, 4, 0⟩,
  ⟨⟨4, 3, [108, 0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [59, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 658]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [627, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [270, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 47]⟩, 1, 48⟩,
  ⟨⟨0, 0, [0, 333]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 591]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_97149 : allRowsOK certifiedTable 235 2987 34 687 890 rows_97149 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_97149 : List ℕ := [863,42,12,7,4,4,3,2,2,2,2,1,1,1,1,1,1,1,0,0]
noncomputable def pack_97149 := compactAnchor certifiedTable 235 2987 34 687 890 4705404087080301896224855536505397600053587610453273789022970511554815422134361508330409273739974181217660639062274033696572099110305758801751204898736530031945698462659692762758629267361883554820146307380606230983897620410334133438896313094457054640532647716681940992000 766700471251243888342794794732037634878677513205332534529478532463726883145786831406269896005314936784551788523884310186718203240503296000000 columns_97149 rows_97149
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_97149 : Record (value (fromColumns columns_97149)) :=
  certified_record _ _ (pack_97149) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_97149 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_99503 : List RowCertificate := [
  ⟨⟨878, 866, [725, 598, 486, 380, 302, 227, 170, 116, 73, 33, 5, 0, 0, 2, 9, 25, 60, 102, 150, 202, 267, 351, 444, 541, 646, 785]⟩, 876, 6⟩,
  ⟨⟨40, 38, [460, 89, 0, 183, 456]⟩, 42, 457⟩,
  ⟨⟨12, 11, [426, 0, 394]⟩, 12, 0⟩,
  ⟨⟨7, 6, [71, 0, 818]⟩, 7, 0⟩,
  ⟨⟨4, 4, [0, 605]⟩, 4, 0⟩,
  ⟨⟨4, 3, [140, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [731, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [77, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 633]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [632, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [279, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 35]⟩, 1, 36⟩,
  ⟨⟨0, 0, [0, 318]⟩, 1, 319⟩,
  ⟨⟨0, 0, [0, 573]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 805]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_99503 : allRowsOK certifiedTable 232 2955 34 818 903 rows_99503 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_99503 : List ℕ := [876,42,12,7,4,4,3,2,2,2,2,1,1,1,1,1,1,1,1,0]
noncomputable def pack_99503 := compactAnchor certifiedTable 232 2955 34 818 903 40575442401433508561972649005318123304883147057719177768080183611217945198025988922360750284713545781615869426524367246360335406222762922214679863716262793707051749269587582223703885219187947453775409000065185520231672954106797074875198523020833885910782579047429958533120000 1804354116504730741608255594233006879577930461885950774068695440525616344426696022737833139862896727072810106654369468764700754412335104000000 columns_99503 rows_99503
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_99503 : Record (value (fromColumns columns_99503)) :=
  certified_record _ _ (pack_99503) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_99503 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_107246 : List RowCertificate := [
  ⟨⟨919, 907, [971, 818, 676, 561, 453, 358, 270, 184, 122, 70, 37, 15, 0, 0, 4, 11, 24, 48, 81, 121, 165, 215, 298, 396, 506, 617, 741, 876]⟩, 918, 16⟩,
  ⟨⟨41, 39, [407, 68, 0, 18, 463, 990]⟩, 42, 19⟩,
  ⟨⟨12, 11, [599, 0, 212, 802]⟩, 12, 0⟩,
  ⟨⟨7, 6, [208, 0, 671]⟩, 8, 672⟩,
  ⟨⟨4, 4, [0, 485]⟩, 4, 0⟩,
  ⟨⟨4, 3, [233, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [805, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 791]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [971, 0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [130, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 576]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [662, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [311, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 2]⟩, 1, 3⟩,
  ⟨⟨0, 0, [0, 283]⟩, 1, 284⟩,
  ⟨⟨0, 0, [0, 537]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 767]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 977]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_107246 : allRowsOK certifiedTable 211 2704 37 994 945 rows_107246 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_107246 : List ℕ := [918,42,12,8,4,4,3,2,2,2,2,1,1,1,1,1,1,1,1,0]
noncomputable def pack_107246 := compactAnchor certifiedTable 211 2704 37 994 945 223065853612657437174026901407140185178327748754511990868370766484296004292917588709885063151190230861105814043556393305870355969686581301342005639386989724561128790646362307914904503045824033268904772331909163107286760552008194979708724400488940373293320128992315526080494762039705600000 411676777039228956871004734656664804828914786234613751088778449239819703439140599207038681689305892716648816618097065847139428381108124889088000000 columns_107246 rows_107246
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_107246 : Record (value (fromColumns columns_107246)) :=
  certified_record _ _ (pack_107246) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_107246 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_111307 : List RowCertificate := [
  ⟨⟨941, 930, [952, 814, 678, 556, 444, 335, 244, 154, 84, 41, 17, 0, 0, 19, 45, 73, 121, 173, 231, 292, 363, 443, 534, 631, 734, 846, 963]⟩, 941, 0⟩,
  ⟨⟨42, 39, [833, 342, 126, 0, 307, 698]⟩, 42, 0⟩,
  ⟨⟨12, 11, [714, 0, 113, 610]⟩, 13, 114⟩,
  ⟨⟨7, 6, [293, 0, 603]⟩, 8, 604⟩,
  ⟨⟨4, 4, [0, 429]⟩, 4, 0⟩,
  ⟨⟨4, 3, [293, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [869, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 764]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [163, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 558]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [697, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [337, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [17, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 270]⟩, 1, 271⟩,
  ⟨⟨0, 0, [0, 530]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 765]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 980]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_111307 : allRowsOK certifiedTable 221 2842 36 989 969 rows_111307 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_111307 : List ℕ := [941,42,13,8,4,4,3,2,2,2,2,1,1,1,1,1,1,1,1,0]
noncomputable def pack_111307 := compactAnchor certifiedTable 221 2842 36 989 969 2494949338855956104983385943145529886011202106432119096925789278261729781306137103989935359774106106831092160709719345782360686733547484529450612323475756132495041949661866702764574977981631802762400965895509147886787437147547147296459257567648972169241775440834626614137396006405827618406400000 23773620051700221010841614546802093903143667008554747359535088768217323292056071435035512402610878488006193492503183858969542132674608398364672000000 columns_111307 rows_111307
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_111307 : Record (value (fromColumns columns_111307)) :=
  certified_record _ _ (pack_111307) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_111307 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_118987 : List RowCertificate := [
  ⟨⟨982, 966, [1210, 1060, 924, 806, 693, 586, 500, 418, 344, 276, 212, 157, 106, 69, 38, 12, 0, 0, 4, 10, 47, 87, 153, 224, 301, 391, 493, 608, 730, 856, 984, 1116]⟩, 982, 0⟩,
  ⟨⟨42, 40, [727, 319, 0, 106, 295, 647, 1079]⟩, 42, 0⟩,
  ⟨⟨13, 11, [868, 27, 0, 350]⟩, 13, 0⟩,
  ⟨⟨7, 6, [395, 0, 485]⟩, 8, 486⟩,
  ⟨⟨4, 4, [0, 334]⟩, 4, 0⟩,
  ⟨⟨4, 3, [363, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [918, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 694]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1053, 0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [203, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 510]⟩, 2, 511⟩,
  ⟨⟨1, 1, [0, 1118]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [1115, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [714, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [359, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [43, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 241]⟩, 1, 242⟩,
  ⟨⟨0, 0, [0, 497]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 729]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 941]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 1135]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_118987 : allRowsOK certifiedTable 151 1951 52 1239 1010 rows_118987 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_118987 : List ℕ := [982,42,13,8,4,4,3,2,2,2,2,2,1,1,1,1,1,1,1,0]
noncomputable def pack_118987 := compactAnchor certifiedTable 151 1951 52 1239 1010 5943655919032362488930022751531953535023503879596348413804934321432765901153629155604309558783536460550591971871269103494775930946429340054260577028033633847176082121697934707494725552256997242048616528660492836896150792093048184120876171180518696958882083595080070625159989430420585370594036193375027200000 3067776390244506999375973686927239744976637905965323244128387037255665776229028191451419924318001082593045033876428018816776579827327059460532681670087610467037184000000 columns_118987 rows_118987
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_118987 : Record (value (fromColumns columns_118987)) :=
  certified_record _ _ (pack_118987) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_118987 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_124513 : List RowCertificate := [
  ⟨⟨1010, 997, [1072, 936, 806, 687, 577, 473, 372, 284, 197, 123, 78, 48, 21, 0, 0, 13, 33, 62, 103, 150, 199, 252, 312, 382, 458, 540, 645, 764, 888, 1016]⟩, 1010, 0⟩,
  ⟨⟨43, 41, [544, 60, 0, 21, 203, 465]⟩, 43, 0⟩,
  ⟨⟨13, 12, [145, 0, 229]⟩, 13, 0⟩,
  ⟨⟨7, 6, [484, 0, 390]⟩, 8, 391⟩,
  ⟨⟨4, 4, [0, 256]⟩, 4, 0⟩,
  ⟨⟨4, 3, [423, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [966, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 640]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [1083, 0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [237, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 473]⟩, 2, 474⟩,
  ⟨⟨1, 1, [0, 1079]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [733, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [380, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [64, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 218]⟩, 1, 219⟩,
  ⟨⟨0, 0, [0, 473]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 705]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 916]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_124513 : allRowsOK certifiedTable 147 1907 53 1084 1038 rows_124513 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_124513 : List ℕ := [1010,43,13,8,4,4,3,2,2,2,2,2,1,1,1,1,1,1,1,0]
noncomputable def pack_124513 := compactAnchor certifiedTable 147 1907 53 1084 1038 2393231980398826955209838414096781968617269351955822323591906359435782632026138052659306687965826122620786250558804942642997055962143907203866754106014999927655618874947148896196859906822438325790094128060174695785427793780387875601689031195564892102024988040113157172165540253565195158613508644673694408166604800000 2046883184907608349721661185433543588287217073055447216813063874864643621491906226949308157584238039327275456106864847912441906758783504284624844487503872000000 columns_124513 rows_124513
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_124513 : Record (value (fromColumns columns_124513)) :=
  certified_record _ _ (pack_124513) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_124513 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_126398 : List RowCertificate := [
  ⟨⟨1019, 1004, [1019, 863, 719, 604, 505, 408, 316, 247, 191, 140, 100, 71, 48, 26, 9, 0, 0, 5, 17, 52, 100, 154, 212, 278, 355, 449, 553, 658, 774, 891, 1012]⟩, 1019, 0⟩,
  ⟨⟨44, 41, [644, 121, 19, 0, 140, 360, 1039]⟩, 44, 0⟩,
  ⟨⟨13, 12, [173, 0, 199]⟩, 13, 0⟩,
  ⟨⟨7, 6, [505, 0, 366]⟩, 8, 367⟩,
  ⟨⟨4, 4, [0, 237]⟩, 4, 0⟩,
  ⟨⟨4, 3, [437, 0]⟩, 4, 0⟩,
  ⟨⟨3, 2, [976, 0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 626]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [245, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 463]⟩, 2, 464⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [737, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [384, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [70, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 212]⟩, 1, 213⟩,
  ⟨⟨0, 0, [0, 466]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 697]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 908]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_126398 : allRowsOK certifiedTable 209 2714 37 1044 1048 rows_126398 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_126398 : List ℕ := [1019,44,13,8,4,4,3,2,2,2,2,2,1,1,1,1,1,1,1,0]
noncomputable def pack_126398 := compactAnchor certifiedTable 209 2714 37 1044 1048 1838002160946299101601155902026328551898062862302071544518584084046681061396074024442347536357754462172763840429162195949821738978926520732569667153419519944439515295959410352279188408439632634206792290350214166363208545623337888462097175958193837134355190814806904708223134914738069881815174639109397305471952486400000 29364809707008900949401371212630858807118582115802243981376880194152500288383414619949408054366608170436665006889733698185817135940246619933549213105315297360474112000000 columns_126398 rows_126398
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_126398 : Record (value (fromColumns columns_126398)) :=
  certified_record _ _ (pack_126398) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_126398 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_130289 : List RowCertificate := [
  ⟨⟨1040, 1024, [928, 809, 695, 587, 492, 414, 345, 278, 221, 165, 114, 68, 42, 21, 3, 0, 0, 1, 7, 26, 50, 86, 145, 213, 287, 368, 458, 551, 671, 796, 925]⟩, 1038, 4⟩,
  ⟨⟨44, 41, [950, 324, 121, 0, 40, 160, 740]⟩, 45, 41⟩,
  ⟨⟨13, 12, [246, 0, 128, 957]⟩, 13, 0⟩,
  ⟨⟨7, 6, [562, 0, 312]⟩, 8, 313⟩,
  ⟨⟨4, 4, [0, 193]⟩, 4, 0⟩,
  ⟨⟨4, 3, [477, 0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 599]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [267, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 446]⟩, 2, 447⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [755, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [400, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [83, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 200]⟩, 1, 201⟩,
  ⟨⟨0, 0, [0, 456]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 689]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 901]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_130289 : allRowsOK certifiedTable 173 2252 45 1006 1067 rows_130289 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_130289 : List ℕ := [1038,45,13,8,4,4,3,2,2,2,2,2,1,1,1,1,1,1,1,0]
noncomputable def pack_130289 := compactAnchor certifiedTable 173 2252 45 1006 1067 1445463715437319895070400238342369615726297372925942728898839118384999480475837287190244257712901557195451012556386884085210209828675141552756228478798019908945456893231951002163626698425997171784516074484699627281350822951652862299024006283154295725245221422870223683497336437267289773295671421784081541736918537784524800000 982380437133398035546337345568677247206621399774278644998373728729274463586515893046468076904594412310485179384314642805109046375359962174650911763498782038306816000000 columns_130289 rows_130289
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_130289 : Record (value (fromColumns columns_130289)) :=
  certified_record _ _ (pack_130289) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_130289 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_132318 : List RowCertificate := [
  ⟨⟨1049, 1035, [951, 835, 726, 620, 527, 438, 351, 267, 197, 132, 78, 47, 25, 9, 0, 0, 2, 32, 65, 104, 145, 197, 252, 321, 394, 499, 615, 738, 867]⟩, 1048, 10⟩,
  ⟨⟨45, 42, [436, 183, 12, 0, 66, 586]⟩, 46, 67⟩,
  ⟨⟨13, 12, [279, 0, 89, 869]⟩, 13, 0⟩,
  ⟨⟨7, 6, [583, 0, 279]⟩, 8, 280⟩,
  ⟨⟨4, 4, [0, 167]⟩, 4, 0⟩,
  ⟨⟨4, 3, [490, 0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 576]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [275, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 429]⟩, 2, 430⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [752, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [402, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [89, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 190]⟩, 1, 191⟩,
  ⟨⟨0, 0, [0, 443]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 673]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 882]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_132318 : allRowsOK certifiedTable 59 769 131 978 1078 rows_132318 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_132318 : List ℕ := [1048,46,13,8,4,4,3,2,2,2,2,2,1,1,1,1,1,1,1,0]
noncomputable def pack_132318 := compactAnchor certifiedTable 59 769 131 978 1078 2220232266911723358828134766093879729755592764814248031588616885839359202010886073124215179847016791852212755286610253954882882296845017425033566943433758580140221788004276739323330608782331655861016690408498627504154864053738796491300873650924998233976660105528663577851908767642557091782151303860349248107906874037030092800000 27263833182206204426265180702133626282460165634695292607095198660867828332608037203788395564524525044622752099595872933806808050422846303351643028198936133513216000000 columns_132318 rows_132318
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_132318 : Record (value (fromColumns columns_132318)) :=
  certified_record _ _ (pack_132318) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_132318 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_135903 : List RowCertificate := [
  ⟨⟨1067, 1054, [755, 634, 525, 418, 325, 237, 181, 135, 97, 64, 40, 18, 0, 0, 8, 25, 55, 88, 129, 183, 241, 301, 371, 447, 537, 632, 735, 841]⟩, 1066, 1⟩,
  ⟨⟨46, 42, [749, 401, 135, 28, 0, 426]⟩, 46, 0⟩,
  ⟨⟨13, 12, [347, 0, 22, 737]⟩, 14, 23⟩,
  ⟨⟨7, 6, [636, 0, 227]⟩, 8, 228⟩,
  ⟨⟨4, 4, [0, 124]⟩, 4, 0⟩,
  ⟨⟨4, 3, [527, 0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 549]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [296, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 411]⟩, 2, 412⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [768, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [416, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [102, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 179]⟩, 1, 180⟩,
  ⟨⟨0, 0, [0, 433]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 664]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_135903 : allRowsOK certifiedTable 219 2861 35 844 1096 rows_135903 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_135903 : List ℕ := [1066,46,14,8,4,4,3,2,2,2,2,2,1,1,1,1,1,1,1,0]
noncomputable def pack_135903 := compactAnchor certifiedTable 219 2861 35 844 1096 776027423169742410902190080163885343836066812985954981323688513228630638202588958337432352141088493177741947362470877883665091062432186997157332497092665612309704400526124162070900238811514066125373812387260618944598896910004404089887434963130776982730103448938274646603214362646520648357520361865556524394665519450084288862617600000 183850750799332498895503805986922679538557367521466424729004883084911632647425931866536853639332610425011348084822196014948189648800589621245824861491756437504000000 columns_135903 rows_135903
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_135903 : Record (value (fromColumns columns_135903)) :=
  certified_record _ _ (pack_135903) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_135903 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_145044 : List RowCertificate := [
  ⟨⟨1116, 1106, [547, 449, 357, 291, 230, 173, 122, 81, 50, 24, 0, 0, 2, 9, 19, 32, 58, 94, 133, 176, 228, 287, 367, 457, 552]⟩, 1116, 0⟩,
  ⟨⟨46, 44, [589, 255, 0, 202]⟩, 46, 0⟩,
  ⟨⟨14, 12, [647, 137, 0, 556]⟩, 14, 0⟩,
  ⟨⟨7, 7, [0, 104]⟩, 8, 105⟩,
  ⟨⟨4, 4, [0, 23]⟩, 5, 24⟩,
  ⟨⟨4, 3, [616, 0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 486]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [346, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 368]⟩, 2, 369⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [450, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [133, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 151]⟩, 1, 152⟩,
  ⟨⟨0, 0, [0, 408]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 641]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_145044 : allRowsOK certifiedTable 214 2811 36 650 1146 rows_145044 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_145044 : List ℕ := [1116,46,14,8,5,4,3,2,2,2,2,2,1,1,1,1,1,1,1,0]
noncomputable def pack_145044 := compactAnchor certifiedTable 214 2811 36 650 1146 1048475044144961440679964258833637584793382833738153906021659979360344042198131896040285583984557237796440620363677447989572799162223103795437666474376093149062966675616402286490656228184909777915859265643806419707474570819501619921142995480888838322723073904991019895565088407225145289988143653542947975420291979274186053420326991887023871098880000 46545396870625720242137359435600285244914171595248480028501973784388972424220580084826300120173929235258841325752021571837932909247842181979487641726976000000 columns_145044 rows_145044
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_145044 : Record (value (fromColumns columns_145044)) :=
  certified_record _ _ (pack_145044) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_145044 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_150959 : List RowCertificate := [
  ⟨⟨1151, 1141, [487, 401, 326, 255, 195, 136, 91, 63, 38, 15, 0, 0, 6, 16, 38, 63, 90, 121, 171, 226, 293, 364, 441, 525]⟩, 1150, 16⟩,
  ⟨⟨46, 45, [409, 0, 45, 521]⟩, 47, 46⟩,
  ⟨⟨14, 13, [247, 0, 444]⟩, 14, 0⟩,
  ⟨⟨7, 7, [0, 18]⟩, 8, 19⟩,
  ⟨⟨5, 4, [46, 0]⟩, 5, 0⟩,
  ⟨⟨4, 4, [0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 439]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [377, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 336]⟩, 2, 337⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [469, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [153, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 131]⟩, 1, 132⟩,
  ⟨⟨0, 0, [0, 387]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_150959 : allRowsOK certifiedTable 157 2070 49 550 1181 rows_150959 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_150959 : List ℕ := [1150,47,14,8,5,4,3,2,2,2,2,2,1,1,1,1,1,1,1,0]
noncomputable def pack_150959 := compactAnchor certifiedTable 157 2070 49 550 1181 27018996151648594025408942964836115188424037128679058722666122473908275963296522674724990890283608232254845418007677592447736728477546576742109509084005652476850569499061730769941946657797405621155431514072349745590719010528372259481987587179360121645162576519164649750824340890284374776085079318301496515157395434522433498757680230684949118846055093370880000 1497285565592506489388731211072826419156822310924610748857971252571751394002860497164229113369402282198935082536287654820571328359618544461905764175872000000 columns_150959 rows_150959
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_150959 : Record (value (fromColumns columns_150959)) :=
  certified_record _ _ (pack_150959) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_150959 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_155085 : List RowCertificate := [
  ⟨⟨1177, 1160, [761, 675, 593, 516, 448, 384, 322, 268, 216, 167, 120, 91, 63, 39, 19, 5, 0, 0, 11, 30, 59, 93, 133, 177, 250, 333, 427, 525, 626, 733, 841]⟩, 1176, 1⟩,
  ⟨⟨47, 45, [538, 43, 0, 382]⟩, 47, 0⟩,
  ⟨⟨14, 13, [308, 0, 376]⟩, 14, 0⟩,
  ⟨⟨8, 7, [30, 0]⟩, 8, 0⟩,
  ⟨⟨5, 4, [86, 0]⟩, 5, 0⟩,
  ⟨⟨4, 3, [700, 0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 409]⟩, 3, 410⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [393, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 315]⟩, 2, 316⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [830, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [478, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [163, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 118]⟩, 1, 119⟩,
  ⟨⟨0, 0, [0, 373]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 604]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 814]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_155085 : allRowsOK certifiedTable 211 2788 36 846 1207 rows_155085 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_155085 : List ℕ := [1176,47,14,8,5,4,3,3,2,2,2,2,1,1,1,1,1,1,1,0]
noncomputable def pack_155085 := compactAnchor certifiedTable 211 2788 36 846 1207 2039865905427197481272678960037311591026818467249407632900841346822460795107252248332415107439441784573629688810362934820850415121605175306283263883003462395712756518939467045075230559422553212555824798381594830891942431957233489865818092367421299761822255556203490607952667653282699656694989545451246320711193037410785256444319998001090486921504716722225398415360000 60010040898516168070399414483297186422482134613374597600794080148774208056553538983189328569617879425370586302691264994254956715180920017363981298271197081882126936546135427338240000000 columns_155085 rows_155085
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_155085 : Record (value (fromColumns columns_155085)) :=
  certified_record _ _ (pack_155085) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_155085 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNEnvelope
def rows_163854 : List RowCertificate := [
  ⟨⟨1231, 1220, [740, 636, 536, 449, 367, 286, 213, 146, 92, 43, 21, 0, 0, 1, 20, 42, 67, 99, 140, 182, 229, 280, 336, 408, 486, 564, 651, 743]⟩, 1231, 0⟩,
  ⟨⟨47, 46, [290, 0, 132, 399, 734]⟩, 48, 133⟩,
  ⟨⟨14, 13, [480, 0, 198]⟩, 14, 0⟩,
  ⟨⟨8, 7, [166, 0]⟩, 8, 0⟩,
  ⟨⟨5, 4, [196, 0]⟩, 5, 0⟩,
  ⟨⟨4, 3, [787, 0]⟩, 4, 0⟩,
  ⟨⟨3, 3, [0]⟩, 3, 0⟩,
  ⟨⟨2, 2, [0, 333]⟩, 3, 334⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 2, [0]⟩, 2, 0⟩,
  ⟨⟨2, 1, [442, 0]⟩, 2, 0⟩,
  ⟨⟨1, 1, [0, 264]⟩, 2, 265⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 1, [0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [508, 0]⟩, 1, 0⟩,
  ⟨⟨1, 0, [195, 0]⟩, 1, 0⟩,
  ⟨⟨0, 0, [0, 86]⟩, 1, 87⟩,
  ⟨⟨0, 0, [0, 340]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 570]⟩, 0, 0⟩,
  ⟨⟨0, 0, [0, 780]⟩, 0, 0⟩]
set_option maxRecDepth 65536 in
def rowOK_163854 : allRowsOK certifiedTable 215 2858 35 819 1262 rows_163854 = true := by decide +kernel
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure HCNEnvelope
def columns_163854 : List ℕ := [1231,48,14,8,5,4,3,3,2,2,2,2,1,1,1,1,1,1,1,0]
noncomputable def pack_163854 := compactAnchor certifiedTable 215 2858 35 819 1262 110240871978812472129745576892836642216909679895962592796142622574740506252393749023945990946459216964878757327758417106151497607166104270618493788121364268247652969539195147908247167800239255257574590644493402582855208468010528738184405838765155030107496250077273794791497668799155556651782520740039991879258675538157084427459422203655359733668188498617097341280711699384206622720000 318772381693573181072619603782038766926363071143511041958293776663642276456291731217489209560895468103339885503383354176562577354427895195354220052075140382863360000000 columns_163854 rows_163854
set_option maxHeartbeats 0 in
set_option maxRecDepth 150000 in
def record_163854 : Record (value (fromColumns columns_163854)) :=
  certified_record _ _ (pack_163854) certifiedTable_valid smallPrefix_eq (fromColumns_valid _)
    (by decide +kernel) rowOK_163854 (by decide +kernel)
end HCNAnchors
end

section
namespace HCNAnchors
open HCNStructure
/-- The positive certificates used to establish chain minimality wherever two prime extensions
survive the local comparisons. Widths are in increasing exponent order, padded to 20. -/
def witnessedAnchors : List {ws : List ℕ // Record (value (fromColumns ws))} := [
  ⟨columns_3,record_3⟩,
  ⟨columns_6,record_6⟩,
  ⟨columns_8,record_8⟩,
  ⟨columns_14,record_14⟩,
  ⟨columns_21,record_21⟩,
  ⟨columns_23,record_23⟩,
  ⟨columns_37,record_37⟩,
  ⟨columns_50,record_50⟩,
  ⟨columns_80,record_80⟩,
  ⟨columns_99,record_99⟩,
  ⟨columns_107,record_107⟩,
  ⟨columns_109,record_109⟩,
  ⟨columns_143,record_143⟩,
  ⟨columns_166,record_166⟩,
  ⟨columns_221,record_221⟩,
  ⟨columns_253,record_253⟩,
  ⟨columns_304,record_304⟩,
  ⟨columns_357,record_357⟩,
  ⟨columns_398,record_398⟩,
  ⟨columns_485,record_485⟩,
  ⟨columns_584,record_584⟩,
  ⟨columns_704,record_704⟩,
  ⟨columns_793,record_793⟩,
  ⟨columns_943,record_943⟩,
  ⟨columns_949,record_949⟩,
  ⟨columns_1192,record_1192⟩,
  ⟨columns_1197,record_1197⟩,
  ⟨columns_1609,record_1609⟩,
  ⟨columns_2082,record_2082⟩,
  ⟨columns_2444,record_2444⟩,
  ⟨columns_2624,record_2624⟩,
  ⟨columns_2982,record_2982⟩,
  ⟨columns_3338,record_3338⟩,
  ⟨columns_3571,record_3571⟩,
  ⟨columns_3970,record_3970⟩,
  ⟨columns_4337,record_4337⟩,
  ⟨columns_4814,record_4814⟩,
  ⟨columns_4992,record_4992⟩,
  ⟨columns_5236,record_5236⟩,
  ⟨columns_5878,record_5878⟩,
  ⟨columns_6661,record_6661⟩,
  ⟨columns_7060,record_7060⟩,
  ⟨columns_8055,record_8055⟩,
  ⟨columns_9179,record_9179⟩,
  ⟨columns_9749,record_9749⟩,
  ⟨columns_10935,record_10935⟩,
  ⟨columns_11146,record_11146⟩,
  ⟨columns_12415,record_12415⟩,
  ⟨columns_13550,record_13550⟩,
  ⟨columns_13559,record_13559⟩,
  ⟨columns_14056,record_14056⟩,
  ⟨columns_15681,record_15681⟩,
  ⟨columns_16282,record_16282⟩,
  ⟨columns_17443,record_17443⟩,
  ⟨columns_19508,record_19508⟩,
  ⟨columns_20710,record_20710⟩,
  ⟨columns_22135,record_22135⟩,
  ⟨columns_22372,record_22372⟩,
  ⟨columns_24049,record_24049⟩,
  ⟨columns_25241,record_25241⟩,
  ⟨columns_26043,record_26043⟩,
  ⟨columns_27539,record_27539⟩,
  ⟨columns_29142,record_29142⟩,
  ⟨columns_30656,record_30656⟩,
  ⟨columns_32096,record_32096⟩,
  ⟨columns_33966,record_33966⟩,
  ⟨columns_34868,record_34868⟩,
  ⟨columns_36403,record_36403⟩,
  ⟨columns_40772,record_40772⟩,
  ⟨columns_43038,record_43038⟩,
  ⟨columns_44115,record_44115⟩,
  ⟨columns_47900,record_47900⟩,
  ⟨columns_51287,record_51287⟩,
  ⟨columns_53142,record_53142⟩,
  ⟨columns_56054,record_56054⟩,
  ⟨columns_57067,record_57067⟩,
  ⟨columns_61084,record_61084⟩,
  ⟨columns_64319,record_64319⟩,
  ⟨columns_68869,record_68869⟩,
  ⟨columns_71903,record_71903⟩,
  ⟨columns_74668,record_74668⟩,
  ⟨columns_78653,record_78653⟩,
  ⟨columns_81172,record_81172⟩,
  ⟨columns_84935,record_84935⟩,
  ⟨columns_89369,record_89369⟩,
  ⟨columns_94500,record_94500⟩,
  ⟨columns_97149,record_97149⟩,
  ⟨columns_99503,record_99503⟩,
  ⟨columns_107246,record_107246⟩,
  ⟨columns_111307,record_111307⟩,
  ⟨columns_118987,record_118987⟩,
  ⟨columns_124513,record_124513⟩,
  ⟨columns_126398,record_126398⟩,
  ⟨columns_130289,record_130289⟩,
  ⟨columns_132318,record_132318⟩,
  ⟨columns_135903,record_135903⟩,
  ⟨columns_145044,record_145044⟩,
  ⟨columns_150959,record_150959⟩,
  ⟨columns_155085,record_155085⟩,
  ⟨columns_163854,record_163854⟩]
def anchorWidths : List (List ℕ) := witnessedAnchors.map Subtype.val
theorem anchorWidths_sound (ws : List ℕ) (hw : ws ∈ anchorWidths) : Record (value (fromColumns ws)) := by
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hw
  exact w.property
end HCNAnchors
end

section
namespace HCNStructure
open HCNEnvelope
def block0 := expandChunk 0 [0,33,16777216,34,35,17592193875968,39582418599969,17592210653184,36,37,23058430096438329344,137197659048214790178,23058431664095002624,38,41911002535639900028928,41911002535639900028928,41911002537675714461729,41911002535639916806144,41911002535468101271587,41911002575054848393249,39,68908771719093795798810624,68908771719093795798810624,40]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check0 : block0.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links0 : linked block0 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block1 := expandChunk 309636199371819598603100171 [23985088261155245585128292352,23985088261154986096030908450,23985088261154856022308847616,23985088261154856022308847616,23985088261154856022308847616,41,20599322253708728738829438943232,18222477378280798800138811211809,7764359926397905793584259268608,7764359926397905793584259268608,20837006741251520787102058938404,7764359926398454524656965681152,7764359926398454523402835230720,18222477378280797646515108577317,20916234904071309325113104039936,18222477378588627690310797885473,7764359926400210928868761567232,7764359926400210928868761567232,7764359926400210928868761567232,21233147553960040134117993480227,19410899816017822006928644112384,19410899816017822006928644112384,7685131763906699216251395375104,7685131764020838445204396572706]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check1 : block1.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links1 : linked block1 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block2 := expandChunk 634134936313522566744758038555 [396140812594380137304380440576,396140812594380137304380440576,396140812594380137304380440576,7685131763906699217900656394273,396140812573627550218403741696,396140812573627550218403741696,7685131763885946630814679695393,7764359926400211637065912188928,7764359926400211637065912188928,7764359926400211637065912188928,7764359926400211637065912188928,42,43,3136147302555036153958160156349136896,4153837486827862369150137436876275712,4153837486827862369150137436876275712,4153837486827862357620922304908460032,4153837486827862357620922304908460032,4153837486827862357620922304908460032,4153837486827862357620091074111340577,44,2243736856884937993565389870236919889920,2243736856884937993565389870236919889920,2243736856884937993565389870236919889920]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check2 : block2.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links2 : linked block2 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block3 := expandChunk 5447177625434934817180231032397692422189 [2243736856884937993565389870236919889920,2243736856884937993565389870236916809728,1573805947009340393621871111855623143424,1573805947009340393621871111855623143424,1573805947009340393621871111855623143424,1573805947009340393621871111855623143424,1573805947009340393621871111855623143424,1573805947009340393621870494786544205860,850705917302346158833995840717428457472,850705917302346158833995839334448988160,850705917302346158833995839334448988160,850705917302346158833995839334448988160,850705917302346158834094918526251139072,850705917302346158834094918525949149184,850705917302346158890588072251684651008,850705917302346158890588072251684651008,850705917302346158890588072251684651008,850705917302346158890588072251679047713,2477680984143083187196794815409727504384,850705917302346158762534973626585743360,850705917302346158762534973626585743360,850705917302346158762534973626585743360,850705917302346158762534973629823746048,850705917302346158890588072251679047713]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check3 : block3.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links3 : linked block3 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block4 := expandChunk 5447177625434934817180231049989878470722 [2477680984143083187196794815409727504384,2477680984143083187196794815409727504384,2892400118827976939670835718222013005858,467888254516290387366238538842463305728,467888254516290387366238538842463305728,467888254516290387366238538842463305728,467888254516290387366238538842463305728,467888254516290387366238538842463305728,467888254516290387262140085218681290790,467888254516290488793523871382558801920,467888254516290488793523871382558801920,467888254516290488793523871382558801920,1573805947009340495049491345535805489152,1573805947009340495049540885131706564608,1573805947009340393518107559371927978023,1573805947009396306337751125945103024128,1573805947009396306337424614972118663168,1573805947009396306337424614972118663168,1573805947009422902705456135599873327139,850705917302402071478150568245982035968,850705917302402071478150568245982035968,850705917302402071477754251478773432320,850705917302402071477754251478773432320,850705917302402071477754251478773432320]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check4 : block4.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links4 : linked block4 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block5 := expandChunk 5447177625434934968369745478121957644374 [850705917302356736759518701748177862689,1190988284223287039973905897342267981824,1190988284223287039973905897342267981824,1190988284223287039973905897342267981824,1190988284223287039973905897342267981824,1190988284223287039973905897342267981824,45,381116250951451081496831726826801684021248,1105237127759208180406157130930428719923200,1105237127759208180406157130930428719923200,1105237127759208180406156808923055362932736,1105237127759208180406156808923055362932736,1105237127759208180406156808923055362932736,1105237127759208180406156808923054621065250,1350240431942283865032842883508551901282304,1350240431942283865032842883508551901282304,1491797896581394234401535405874581931556897,381116250951451081496831409164431266971648,381116250951451081496831409164431266971648,381116250951451081496831409163769842008064,381116250951451081496831404818542838677537,381116250951451081496831818991997357686784,381116250951451081496831409164431266971648,381116250951451081496831409164431266971648]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check5 : block5.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links5 : linked block5 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block6 := expandChunk 11155819776890746505736228881802302714835049 [381116250951451081496831409164431266971648,381116250951451081496831409164431266971648,381116250951451081496831409164431266971648,381116250951451081496831409164431266971648,381116250951451081496831409164431266971648,381116250951451081496831409164431266971648,381116250951451081496831404819161313968161,381116250951451081496831440689628663840768,381116250951451081496831440689628663840768,381116250951451081496831440689628658565120,381116250951451081496831440689628658565120,381116250951451081496831440689628658565120,381116250951451081496831440689628658565120,381116250951451081496831440689628658565120,381116250951451081496831440689628658565120,381116250951451081496831440689628658565120,381116250951451081496831440689628658565120,381116250951451081496831440689628658565120,381116250951451081496831440689628658565120,381116250951451081496831440691071767576576,381116250951451081496831440849401441943585,381116250951451081496831440821570059173888,381116250951451081496831440821570059173888,381116250951451081496831441432898524217344]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check6 : block6.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links6 : linked block6 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block7 := expandChunk 11155819776890746505736228881802302714839167 [381116250951451081496831441432898524217344,381116250951451081496831441432898524217344,381116250951451081496831441432898524217344,381116250951451081496831441432898524217344,381116250951451081496831440495418810564644,266781375666015757773137952954893356826624,266781375666015757773137813341956288610304,266781375666015757773137813341956288610304,266781375666015757773137813341956288610304,266781375666015757773137813341956288610304,266781375666015757773137813341956288610304,266781375666015757773137536369625722585088,266781375666015757773137536369625722585088,266781375666015757773137536369625722585088,266781375666015757773137536369625722585088,266781375666015757773137536369625722585088,266781375666015757773137536369625722585088,266781375666015757773137536369625722585088,266781375666015757773137536369625722585088,266781375666015757773137536369625726255104,266781375666015757773137536369625726255104,266781375666015757773137536369625726255104,266781375666015757773137536369625720160289,266781375666015757773137585910174384979968]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check7 : block7.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links7 : linked block7 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block8 := expandChunk 11155819776890746505736228881819894900885653 [266781375666015757773137585910174384979968,266781375666015757773137585910174384979968,266781375666015757773137585910174384979968,266781375666015757773137585910174384979968,266781375666015757773137585910174384979968,266781375666015757773137585909220902240256,266781375666015757773137585909220902240256,266781375666015757773137585909220902240256,266781375666015757773137585909220902240256,266781375666015757773137536369625001164800,266781375666015757773137536369625001164800,266781375666015757773137536369625001164800,266781375666015757773137536369625004834816,266781375666015757773137536369625004834816,266781375666015757773137536369625004834816,266781375666015757773137536369625004834816,266781375666015757773137536369625004834816,266781375666015757773137536369624998740001,947346109507892684699886800773710807891968,947346109507892684699886800773710807891968,947346109507892684699886800773710807891968,947346109507892684699886800773710807891968,947346109507892684699886800773710807891968,947346109507892684699886800773710812839936]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check8 : block8.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links8 : linked block8 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block9 := expandChunk 11155819776890746505736228881819894900887724 [947346109507892684699886800772757330100224,947346109507892684699886800772757330100224,947346109507892733359151040261581587873826,266781375666015757773137540873181676470272,266781375666015757773137540873181676470272,266781375666015757773137540873181676470272,266781375666015757773137540873181676470272,266781375666015757773137540873181676470272,266781375666015757773137540873181676470272,266781375666015757773137540873181676470272,266781375666015757773137540873181676470272,266781375666015757773137540873181676470272,266781375666015757773137540873181676470272,266781375666015757773137540873181676470272,266781375666015757773137540873181676470272,266781375666015757773137540873181676470272,266781375666015757773137540873181676470272,266781375666015757773137540873181676470272,46,345661550577224658696221485158014057260285952,345661550577224658696221485158014057260285952,345661550577224658744880749730770430770282530,365174702625938953945065238651083787792842752,365174702625938953945065238651083787792842752]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check9 : block9.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links9 : linked block9 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block10 := expandChunk 22847118903072248843438311740073742077033222337 [365174702625938953945065238651083787792842752,365174702625938953945065238651083787792842752,365174702625938953945065238651083787792842752,365174702625938953945065238651083787792842752,365174702625938953945065238651083787792842752,365174702625938953945065238651083787792842752,365174702625938953945065238651083787792842752,365174702625938953945065238651083787792842752,365174702625938953945065238651083787792842752,365174702625938953945065238651083787792842752,365174702625938953945065238651083787792842752,365174702625938953945065238651083787792842752,365174702625938953945065238916796208757342241,345661550577224658696221485158014057258713088,345661550577224658696221485158014057258713088,345661550577224658696221485158014057258713088,345661550577224658696221485158014057258713088,345661550577224658696221485158014057258713088,345661550577224658696221485158014057258713088,345661550577224658696221485158014057258713088,345661550577224658696221485158014057258713088,345661550577224658696221485158014057258713088,345661550577224658696221485158014057258713088,345661550577224658696221485158014057258713088]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check10 : block10.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links10 : linked block10 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block11 := expandChunk 22847118903072248843438311740073742077033224408 [345661550577224658696221485158014057258713088,345661550577224658696221484865278861692108837,47,291158529312015815735892755856149017138116460544,291158529312015815735892755856149017138116460544,291158529312015815735892755856149017138116460544,291158529312015815735892755856149017138116460544,291158529312015815735892755856149017138116460544,291158529312015815735890337767697007822080311336,401056601650374726585424967762378912373458337792,155569998504949627043399781016664927775695831040,155569998504949627043399781016664927775695831040,155569998504949627043399781016664927775695831040,155569998504949627043399781016664927775695831040,155569998504949627043399781016664927775695831040,155569998504949627043399781016664927775695831040,155569998504949627043399781016664927775695831040,155569998504949627043399781016664927775695831040,155569998504949627043399781016664927775695831040,155569998504949627043399781016664927775695831040,155569998504949627043399781016664927775695831040,155569998504949627043399781016664927775695831040,155569998504949627043399781016664927775695831040,155569998504949627043399781016664927775695831040]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check11 : block11.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links11 : linked block11 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block12 := expandChunk 46790899513491965631361662443670987744932618344685 [155569998504949627043399781016664927775695568929,155569998504949627043399781016664927774454317056,155569998504949627043399781016664927774454317056,155569998504949627043399781016664927774454317056,155569998504949627043399781016664927774454317056,155569998504949627043399781016664927774454317056,155569998504949627043399781016664927774454054945,172696970817421145632501918170502338092655181824,172696970817421145632501918170502338092655181824,172696970817421145632501918170502338092655181824,172696970817421145632501918170502338092655181824,172696970817421145632501918170502338092655181824,172696970817421145632501918170502338092655181824,172696970817421145632501918170502338092655181824,172696970817421145632501918170502338092655181824,172696970817421145632501918170502338092655181824,172696970817421145632501918170502338092655181824,403911097035786646363944245221813694036602519587,266895318536014497765946086565692748384764559360,266895318536014497765946086565692748384764559360,266895318536014497765946086565692748384764559360,266895318536014497765946086565692748384764559360,266895318536014497765946086565692748384764559360,266895318536014497765946086565692748384764559360]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check12 : block12.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links12 : linked block12 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block13 := expandChunk 46790899513491965631361662443670987744941208283394 [266895318536014497765946086565692748384764559360,266895318536014497765946086565692748384764559360,189823943129892664188798644215419223769770754048,189823943129892664188798644215419223769770754048,189823943129892664188798644215419223769770754048,189823943129892664188798644215419223769770754048,189823943129892664188798644215419223769770754048,189823943129892664188798644215419223769770754048,189823943129892664188798644215419223769770754048,189823943129892664188798644215419223769770754048,189823943129892664188798644215419223769770754048,189823943129892664188798644215419223769770754048,189823943129892664188798644215430481858304933921,172696970817421145616099212561196128779887575040,172696970817421145616099212561196128779887575040,172696970817421145616099212561196128779887575040,172696970817421145616099212561196128779887575040,172696970817421145616099212561196128779887575040,172696970817421145616099212561196128779887575040,172696970817421145616099212561196128779887575040,189823943129892664188798644194590074814527045632,189823943129892664188798644194590074814527045632,189823943129892664188798644194590074814527045632,189823943129892664188798644329977288960004587554]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check13 : block13.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links13 : linked block13 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block14 := expandChunk 46790899513491965631361662443670987744941212479768 [178405961588244985139558643914463246784678363136,142724769270595988113101494678225868375109697536,142724769270595988113101494678225868375109697536,142724769270595988113101494678225868375109697536,142724769270595988113101494678225868375109697536,142724769270595988113101494678225868375109697536,142724769270595988113101494678225868375109697536,142724769270595988113101494678225868375109697536,142724769270595988113101494678225868375109697536,142724769270595988113101494678225868375109697536,142724769270595988113101494678225868375109697536,142724769270595988113101494678225868375109697536,142724769270595988113875207202844555274700718113,178405961588244985139558643914440729061419417600,178405961588244985139558643914440729061419417600,178405961588244985132285746181186892047843328041,178405961588244985528426558898078637789271851008,178405961588244985528426558898078637789271851008,178405961588244985528426558898078637789271851008,142724769270595988501969409661841259379703185408,142724769270595988501969409661841259379703185408,142724769270595988501969409661841259379703185408,142724769270595988501969409661841259379703185408,142724769270595988501969409661841259379703185408]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check14 : block14.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links14 : linked block14 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block15 := expandChunk 46790899513491965631995487743785102445689564084526 [142724769270595988501969409661841259379703185408,142724769270595988501969409661841259379703185408,142724769270595988501969409661841259379703185408,142724769270595988501969409661841259379703185408,142724769270595988501969409661841259379703185408,142724769270595988501969409661841259379703185408,142724769270595988501969409661841259379703185408,142724769270595995790960360974504865347472982049,156997246197655594680771383039801966183952973824,156997246197655594680771383039801966183952973824,156997246197655594680771383039801966183952973824,156997246197655594680771383039801966183952973824,156997246197655594680771383039801966183952973824,156997246197655594680771383039801966183952973824,156997246197655594680771383039801966183952973824,156997246197655594680771383039801966183952973824,156997246197655594680771383039801966183952973824,156997246197655594680771383039801966183952973824,156997246197655594680771383039801966183952973824,156997246197655594680771383039801966183952973824,48,76728835959872403219558382157804431148113504698368,76728835959872403219558382157804431148113504698368,76728835959872403219558382157804431148113504698368]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check15 : block15.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links15 : linked block15 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block16 := expandChunk 95827762203631545613028684684638109078616884700561732 [76728835959872403219558382157804431148113504698368,76728835959872403219558382157804431148113504698368,76728835959872403219558382157804431148113504698368,76728835959872403219558382157804431148113504698368,76728835959872403219558382157804431148113504698368,49,4863877449037244911782734633067736264337456387293184,4863877449037244911782734633067736264337456387293184,4863877449037244911782734633067603678364606988517376,4863877449037244911782734633067603678364606988517376,4863877449037244911782734633067603678364606988517376,4863877449037244911782734633067603678364606988517376,4863877449037244911782734633067603678364606988517376,4863877449037244911782734633067603678364606988517376,4863877449037244911782734633067603678364606988517376,4863877449037244911782734633067603678364606988517376,4863877449037244911782734633067603678364606988517376,4863877449037244911782734633067603678364606988517376,4863877449037244911782734633067603678364606988517376,4863877449037244911800481741470798889985560833392640,4863877449037244911800481741470798889985560833392640,94284393627491209059174734546383859165287040853999649,4863877449037244911782734633067473541939603369066496,4863877449037244911782734633067473541939603369066496]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check16 : block16.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links16 : linked block16 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block17 := expandChunk 196255256993037405415481448159924213612277224524201642330 [4863877449037244911782734633067473541939603369066496,4863877449037244911782734633067473541939603369066496,4863877449037244911782734633067473541939603369066496,4863877449037244911782734633067473541939603369066496,4863877449037244911782734633067473541939603369066496,4863877449037244911782734633067473541939603369066496,4863877449037244911782734633067473541939603369066496,4863877449037244911782734633067473541939603369066496,4863877449037244911782734633067473541939603369066496,4863877449037244911782734633067473541939603369066496,4863877449037244911782734633067473541939603369066496,4863877449037244911782734633067473541939603369066496,4863877449037244911782734633067473541939603369066496,4863877449037244911782734633067473541939603369066496,4863877449037244911782734633067473541939603366215713,4863877449037244911782734633067473740612558415003648,4863877449037244911782734633067473740612558415003648,4863877449037244911782734633067473740612558415003648,4863877449037244911782734633067473740612558415003648,4863877449037244911782734633067473740612558415003648,4863877449037244911782734633067473740612558415003648,4863877449037244911782734633067473740612558415003648,4863877449037244911782734633067473740612558415003648,4863877449037244911782734633067473542454174810701824]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check17 : block17.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links17 : linked block17 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block18 := expandChunk 196255256993037405415481448159924213612277224524201644401 [4863877449037244911782734633067473542454174810701824,4863877449037244911782734633067473542454174810701824,4863877449037244911782734633067473541939603371458560,4863877449037244911782734633067473541939603371458560,4863877449037244911782734633067473541939603371458560,4863877449037244911782734633067473541939603371458560,4863877449037244911782734633067473541939603366215713,4863877449037244911782734633067473636691117404127232,4863877449037244911782734633067473636691117404127232,4863877449037244911782734633067473636691117404127232,4863877449037244911782734633067473636691117404127232,4863877449037244911782734633067473636691117404127232,4863877449037244911782734633067473636691117404127232,4863877449037244911782734633067473636691117404127232,4863877449037244911782734633067473636691117406683136,4863877449037244911782734633067473636691117406683136,4863877449037244911782734633067473636691117406683136,4863877449037244911782734633067473636691117406683136,4863877449037244911782734633067473636691117406683136,4863877449037244911782734633067473636691117406683136,94284393627491209059179012867159499397170673542496291,4863877449037244911782734633067593301661970073747456,4863877449037244911782734633067593301661970073747456,4863877449037244911782734633067593301661970073747456]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check18 : block18.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links18 : linked block18 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block19 := expandChunk 196255256993037405415481448159924213612277224532791581063 [4863877449037244911782734633067593301661970073747456,4863877449037244911782734633067593301661970073747456,4863877449037244911782734633067593301661970073747456,4863877449037244911782734633067593301661970073747456,4863877449037244911789548255043820034549879318609920,4863877449037244911789548255043820034549879318609920,4863877449037244911789548255043820034549879318609920,4863877449037244911789548255043820034549879318609920,4863877449037244911789548255043820034549879318609920,4863877449037244911789548255043820034549879318609920,4863877449037244911789548255043820034549879318609920,4863877449037244911789548255043820034549879318609920,4863877449037244911789548255043820034549879318609920,4863877449037244911789548255043830410843500102811681,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290359841,4863877449037244911782734633067473398431345710170112,4863877449037244911782734633067473398431345710170112]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check19 : block19.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links19 : linked block19 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block20 := expandChunk 196255256993037405415481448159924213612277224532791585181 [4863877449037244911782734633067473398431345710170112,4863877449037244911782734633067473398431345710170112,4863877449037244911782734633067473398431345710170112,4863877449037244911782734633067473397824415291637760,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290359841,4863877449037244911782734633067473824021510496681984,4863877449037244911782734633067473824021510496681984,4863877449037244911782734633067473824021510496681984,4863877449037244911782734633067473824021510496681984,4863877449037244911782734633067473781444022222684160,4863877449037244911782734633067473781444022222684160,4863877449037244911782734633067473781444022222684160,4863877449037244911782734633067473781444022222684160,4863877449037244911782734633067473780630383618129920,4863877449037244911782734633067473780630383618129920,4863877449037244911782734633067473397824415291637760,4863877449037244911782734633067473397824415291637760,4863877449037244911782734633067473397824415291637760]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check20 : block20.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links20 : linked block20 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block21 := expandChunk 196255256993037405415481448159924213612277224532791587252 [4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911782734633067473397824415290458112,4863877449037244911781863123279789889414943503024170]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check21 : block21.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links21 : linked block21 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block22 := expandChunk 196255256993037405415482746234138847319184357156873892299 [2619010934096978031043595988519796079991411704168448,2619010934096978031043595988519796079991411704168448,2619010934096978031043595988519796079991411704168448,28434975855910047179694383184290500596139753778544640,28434975855910047179694383184290500596139753778544640,28434975855910047179694383184290500596139753778544640,28434975855910047179694383184290500596139753778544640,28434975855910047179694383184290500596139753778544640,28434975855910047179694383184290500596139753778544640,28434975855910047179694383184290500596139753778544640,28434975855910047179694383184290500596139753778544640,28434975855910047179694383184290500596139753778544640,28434975855910047179694383184290500596139753778544640,28434975855910047179694383184290500596139753778544640,28434975855910047179694383184290500596139753778544640,28434975855910047179694383184290500596139753778544640,28434975855910047179694383184290500596139753778544640,28434975855910047179694383184290500596139753778544640,28434975855910047179694383184290500902384528439738368,28434975855910047179694383184290500902384528355491874,20203798634462401943478804183871658976784814673264640,20203798634462401943478804183871658976784814673264640,20203798634462401943478804183871658976784814673264640,20203798634462401943478804183871658976784814673264640]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check22 : block22.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links22 : linked block22 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block23 := expandChunk 196255256993037405415482746234138847319184357156878086626 [20203798634462401943478804183871658976784814673264640,20203798634462401943478804183871658976784814673264640,20203798634462401943478804183871658976784814673264640,20203798634462401943478804183871658976784814673264640,20203798634462401943478804183871658976784814673264640,20203798634462401943478804183871580210357809115562022,20203798634462401943478804183941235258234994877005824,20203798634462401943478804183941235258234994877005824,20203798634462401943478804183941235258234994877005824,20203798634462401943478804183941235258234994877005824,20203798634462401943478804183941235258234994877005824,20203798634462401943478804183941235258234994877005824,20203798634462401943478804183941235258234994877005824,20203798634462401943478804183941235258234994877005824,20203798634462401943478804183941235258234994877005824,20203798634462401943478804183941235258234994877005824,20203798634462401943478804183941235258234994877005824,20203798634462401943478804183941235258234994877005824,20203798634462401943478804183941235258234994877005824,20203798634462401943478804183941235258234994877005824,20203798634462401943478804183941235258234994877005824,20203798634462401943478804183941235258234994877005824,28434975855910047179694383184360014723590886015631360,28434975855910047179694383184360014723590886015631360]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check23 : block23.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links23 : linked block23 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block24 := expandChunk 196255256993037405415482746234138847392971333451716293113 [28434975855910047179694383184371820639798060128665600,28434975855910047179694383184371820639798060128665600,28434975855910047179694383184371820765898849695039488,28434975855910047179694383184371820765898849695039488,28434975855910047179694383184371820765898849695039488,28434975855910047179694383184371820765898849695039488,28434975855910047179694383184371820765898849695039488,28434975855910047179694383184371820765898849695039488,28434975855910047179694383184371820765898849695039488,28434975855910047179694383184371820765899639969021952,28434975855910047179694383184371820765899639969021952,28434975855910047179694383184371820765899639969021952,28434975855910047179694383184371820766453793829421056,28434975855910047179694383184371820766453793829421056,28434975855910047179694383184371820766453792686211106,20203798634462401943478804183968979231039687787315200,20203798634462401943478804183968979231039687787315200,20203798634462401943478804183968979231039687787315200,20203798634462401943478804183968979231039687787315200,20203798634462401943478804183968979231039687787315200,20203798634462401943478804183968979231039687787315200,20203798634462401943478804183968979231039687787315200,20203798634462401943478804183968979231039687787315200,20203798634462401943478804183968979231039687787315200]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check24 : block24.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links24 : linked block24 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block25 := expandChunk 196255256993037405415482746234138847392971333451720487440 [20203798634462401943478804183968979231039687787315200,20203798634462401943478804183879844563675523233906688,20203798634462401943478804183879844563675523233906688,20203798634462401943478804183879844563675523233906688,20203798634462401943478804183879844563675523233906688,20203798634462401943478804183879844563675523233906688,20203798634462401943478804183879844563675523233906688,20203798634462401943478804183879844563675523233906688,20203798634462401943478804183879844563675523233906688,20203798634462401943478804183879844563675523233906688,20203798634462401943478804183879844563675523233906688,20203798634462401943478804183879844563675523233906688,20203798634462401943478804183879844563675523233906688,20203798634462401943478804183879844563675523233906688,20203798634462401943478804183879844563675523233906688,20203798634462401943478804183879844563675523233906688,20203798634462401943478804183879844563675523233906688,20203798634462401943478804183879844563675523233906688,108501881555446232659245924370190388365810716897181729,2619010934096978031043595988532109021963851841699840,2619010934096978031043595988532109021963851841699840,2619010934096978031043595988532109021963851841699840,2619010934096978031043595988532109021963851841699840,2619010934096978031043595988532109021963851841699840]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check25 : block25.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links25 : linked block25 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block26 := expandChunk 196255256993037405415482746234138847392971333451720489511 [2619010934096978031043595988532109021963851841699840,2619010934096978031043595988532109021963851841699840,2619010934096978031043595988532109021963851841699840,2619010934096978031043595988532109021963851841699840,2619010934096978031043595988532109021963851841699840,2619010934096978031043595988527976951291340902137856,2619010934096978031043595988527976951291340902137856,2619010934096978031043595988527976951291340902137856,2619010934096978031043595988527976951291340902137856,2619010934096978031043595988527976951934245966708769,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check26 : block26.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links26 : linked block26 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block27 := expandChunk 196255256993037405415482746234138847392971333451720491582 [2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021727147604049953,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021727147604049953,2619010934096978030313429242911034203001334241427456,2619010934096978030313429242911034203001334241427456,2619010934096978030313429242911034203001334241427456,2619010934096978030313429242911034203001334241427456,2619010934096978030313429242911034203001334241427456,2619010934096978030313429242911034203001334241427456]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check27 : block27.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links27 : linked block27 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block28 := expandChunk 196255256993037405415482746234138847392971333451720495700 [2619010934096978030313429242800648886464256284557312,2619010934096978030313429242800648886464256284557312,2619010934096978030313429242800648886464256284557312,2619010934096978030313429242800648886464256284557312,2619010934096978030313429242800648886464256284557312,2619010934096978030313429242800648886464256284557312,2619010934096978030313429242800648886464256284557312,2619010934096978030313429242800648886464256284557312,2619010934096978030313429242800648886464256284557312,2619010934096978030313429242800648886464256284557312,2619010934096978030313429242800648886464256284557312,2619010934096978030313429242800648886464256284557312,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check28 : block28.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links28 : linked block28 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block29 := expandChunk 196255256993037405415482746234138847392971333451720495724 [2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330853888,2619010934096978031043595988532109021726357330100224,2619010934096978031043595988532109021727147604049953,2619010934096978030313429242800648886464239104688128,2619010934096978030313429242800648886464239104688128,2619010934096978030313429242800648886464239104688128,2619010934096978030313429242800648886464239104688128,2619010934096978030313429242800648886464239104688128,2619010934096978030313429242800648886464239104688128,2619010934096978030313429242800648886464239104688128,2619010934096978030313429242800648886464239104688128,2619010934096978030313429242800648886464239104688128,2619010934096978030313429242800648886464239104688128,2619010934096978030313429242800648886464239104688128,2619010934096978030313429242800648886464239104688128,2619010934096978030313429242800648886464239104688128,2619010934096978030313429242800648886464239104688128,2619010934096978030313429242800648886464239104688128,2619010934096978030313429242800648886464239104688128,2619010934096978030313429242800648886464239104688128,2619010934096978031043595988532109021726340150984704,2619010934096978031043595988532109021726340150984704,2619010934096978031043595988532109021726340150984704]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check29 : block29.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links29 : linked block29 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block30 := expandChunk 196255256993037405415482746234138847392971333451720497795 [2619010934096978031043595988532109021726340150984704,2619010934096978031043595988532109021726340150984704,2619010934096978031043595988532109021726340150984704,2619010934096978031043595988532109021726340150984704,2619010934096978031043595988532109021726340150984704,2619010934096978031043595988532109021726340150984704,2619010934096978031043595988532109021726340150198305,2619010934096978030313429242961209346881807041953792,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check30 : block30.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links30 : linked block30 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block31 := expandChunk 196255256993037405415482746234138847392971333451720499866 [2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978030313429242831344268602891798577152,2619010934096978039724467298925719345314416395288576,2619010934096978039724467298925719345314390607921187,2619010934096978033802003694628736336717107913916416,2619010934096978033802003694628736336717107913916416,2619010934096978033802003694628736336717107913916416,2619010934096978033802003694628736336717107913916416]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check31 : block31.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links31 : linked block31 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block32 := expandChunk 196255256993037405415482746234138847392971333460310434481 [2619010934096978033802003694628736336717107913916416,2619010934096978033802003694628736336717107913916416,2619010934096978033802003694628736336717107913916416,2619010934096978033802003694628736336717107913916416,2619010934096978033802003694628736336717107913916416,2619010934096978033802003694704884496253380942987264,2619010934096978033802003694704884496253380942987264,2619010934096978033802003694704884496253380942987264,2619010934096978033802003694704884496253380942987264,2619010934096978033802003694704884496253380942987264,2619010934096978033802003694704884496253380942987264,2619010934096978033802003694704884496253380942987264,2619010934096978033802003694704884496253380942987264,2619010934096978033802003694704884496253380942987264,2619010934096978033802003694704884496253380942987264,2619010934096978033802003694704884496253380942987264,2619010934096978033802003694704884496253380942987264,2619010934096978033802003694704884496253380942888993,2619010934096978030313429242797697407848393346220032,2619010934096978030313429242797697407848393346220032,2619010934096978030313429242797697407848393346220032,2619010934096978030313429242797697407848393346220032,2619010934096978030313429242797697407848393346220032,2619010934096978030313429242797697407848393346220032]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check32 : block32.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links32 : linked block32 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block33 := expandChunk 196255256993037405415482746234138847392971333460310436552 [2619010934096978030313429242797697407848393346220032,2619010934096978030313429242797697407848393346220032,2619010934096978030313429242797697407848393346220032,2619010934096978030313429242797697407848393346220032,2619010934096978030313429242797697407848393346220032,2619010934096978030313429242797697407848393346220032,2619010934096978030313429242797697407848393346220032,2619010934096978030313429242797697407848393346220032,2619010934096978030313429242797697407848393346220032,2619010934096978030313429242797697407848393346220032,2619010934096978030313429242797697407848393346220032,2619010934096978030313429242797697407848393346220032,2619010934096978030313429242797697407848393346220032,2619010934096978030313429242797697402842849464025125,6360455125664089500428084584169407098973005201604608,6360455125664089500428084584169407098973005201604608,6360455125664089500428084584169407098973005201604608,6360455125664089500428084584169407098973005201604608,6360455125664089500428084584169407098973005201604608,6360455125664089500428084584169407098973005201604608,6360455125664089500428084584169407098973005201604608,6360455125664089500428084584096210418488525700792320,6360455125664089500428084584096210418488525700792320,6360455125664089500428084584096210418488525700792320]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check33 : block33.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links33 : linked block33 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block34 := expandChunk 196255256993037405415482746234138847393007362257329400543 [6360455125664089500428084584096210418488525700792320,22448665149402668824014247222637053898861031133872128,22448665149402668824014247222637053898861031133872128,22448665149402668829449932996415701572478894478524416,22448665149402668829449932996415701572478894478524416,22448665149402668829449932996415701572478894478524416,22448665149402668829449932996415701572478894478524416,22448665149402668829449932996415701572478894478524416,22448665149402668829449932996415701572478894478524416,22448665149402668829449932996415701572478894478524416,22448665149402668829449932996415701572478894478524416,22448665149402668829449932996415701572478894478524416,22448665149402668829449932996415701572478894478524416,22448665149402668829449932996415701572478894478524416,22448665149402668829449932996415701572478894478524416,22448665149402668829449932996415701572478894478524416,22448665149402668829449932996415701572430515966836769,6360455125664089500428084584063744148918796889948160,6360455125664089500428084584063744148918796889948160,6360455125664089500428084584063744148918796889948160,6360455125664089500428084584063744148918796889948160,6360455125664089500428084584063744148918796889948160,6360455125664089500428084584063744148918796889948160,6360455125664089500428084584063744148918796889948160]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check34 : block34.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links34 : linked block34 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block35 := expandChunk 196255256993037405415482746234138847393007362257329402614 [6360455125664089500428084584063744148918796889948160,6360455125664089500428084584063744148918796889948160,6360455125664089500428084584063744148918796889948160,22448665149402668824014247222607539108343095851286528,22448665149402668824014247222607539108343095851286528,22448665149402668824014247222607539108343095851286528,22448665149402668824014247222607539108343095851286528,22448665149402668824014247222637053898861031133872128,22448665149402668824014247222637053898861031133872128,22448665149402668824014247222637053898812652622184481,6360455125664089500428084584063744148918985868509184,6360455125664089500428084584063744148918985868509184,6360455125664089500428084584063744148918985868509184,6360455125664089500428084584063744148918985868509184,6360455125664089500428084584063744148918985868509184,6360455125664089500428084584063744148918985868509184,6360455125664089500428084584063744148918985868509184,6360455125664089500428084584063744148918985868509184,6360455125664089500428084584063744148918985868509184,6360455125664089500428084584063744148918985868509184,6360455125664089500428084584063744148918985868509184,6360455125664089500428084584063744148918985868509184,6360455125664089500428084584063744148918985868509184,6360455125664089500428084584063744148918985868509184]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check35 : block35.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links35 : linked block35 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block36 := expandChunk 196255256993037405415482746234138847393007362257329404685 [6360455125664089500428084584063744148918985868509184,6360455125664089500428084584063744148918985868509184,6360455125664089500428084584063744148918985868509184,6360455125664089500428084584063744148918985868509184,22448665149402668824014247222604587629291602970738688,22448665149402668824014247222604587629291602970738688,22448665149402668824014247222604587629291602970738688,22448665149402668824014247222604587629291602970738688,22448665149402668824014247222604587629291602970738688,22448665149402668824014247222604587629243224459051041,6360455125664089500428084584063744149011061378613248,6360455125664089500428084584063744149011061378613248,6360455125664089500428084584063744149011061378613248,6360455125664089500428084584063744149011061378613248,6360455125664089500428084584063744149011061378613248,6360455125664089500428084584063744149011061378613248,6360455125664089500428084584063744149011061378613248,6360455125664089500428084584063744149011061378613248,6360455125664089500428084584063744149011061378613248,6360455125664089500428084584063744149011061378613248,6360455125664089500428084584063744149011061378613248,6360455125664089500428084584063744149011061378613248,6360455125664089500428084584063744149011061378613248,22448665149402668824014247222604587629383566811693056]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check36 : block36.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links36 : linked block36 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block37 := expandChunk 196255256993037405415482746234138847393007362257329406756 [22448665149402668824014247222604587629383566811693056,22448665149402668824014247222604587629383961948684288,22448665149402668824014247222604587629383961948684288,22448665149402668824014247222604587629383961948684288,22448665149402668824014247222604587629383961948880896,22448665149402668824014247222604587629383961948880896,22448665149402668824014247222604587629383961948880896,22448665149402668824014247222604587629383961948880896,22448665149402668824014247222604587629383961948880896,22448665149402668824014247222604587629383961948880896,22448665149402668824014247222604587629383961948880896,22448665149402668824014247222604587629383961948880896,22448665149402668824014247222604587629383961948880896,22448665149402668824014247222604587629383961947406369,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check37 : block37.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links37 : linked block37 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block38 := expandChunk 196255256993037405415482746234138847393007362257329408827 [12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146854306054144,12346765832171467853390377658869688973146854306250752,12346765832171467853390377658869688973146854306250752,12346765832171467853390377658869688973146854306250752,12346765832171467853390377658869688973146854306250752,12346765832171467853390377658869688973146854306250752,12346765832171467853390377658869688973146854306250752,12346765832171467853390377658869688973146854304776225,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check38 : block38.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links38 : linked block38 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block39 := expandChunk 196255256993037405415482746234138847393007362257329410898 [12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459169062912,12346765832171467853390377658869688973146459151007778,6360455125664089500914862414627532399184146788810752,6360455125664089500914862414627532399184146788810752,6360455125664089500914862414627532399184146788810752,6360455125664089500914862414627532399184146788810752,6360455125664089500914862414627532399184146788810752,6360455125664089500914862414627532399184146788810752,6360455125664089500914862414627532399184146788810752,6360455125664089500914862414627532399184146788810752,6360455125664089500914862414627532399184146788810752,71087439639775117942319656285966274773706087252131840]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check39 : block39.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links39 : linked block39 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block40 := expandChunk 196255256993037405415482746234138847393007362257333605225 [71087439639775117942319656285966274773706087252131840,71087439639775117942319656285966274773706087252131840,71087439639775117942319656285966274773706087252131840,50,12259964326927110866867506383948254516239141141615149056,12259964326927110866867506383948254516239141141615149056,12259964326927110866867506383948254516239141141615149056,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check40 : block40.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links40 : linked block40 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block41 := expandChunk 401930766321740606290906005831524789477943755807955542430592 [12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948254516239141141608431616,12259964326927110866867506383948236217069020021733228544,12259964326927110866867506383948236217069020021733228544,12259964326927110866867506383948236217069020021733228544,12259964326927110866867506383948236217069020021733228544,12259964326927110866867506383948236217069020021733228544,12259964326927110866867506383948236217069020021733228544,12259964326927110866867506383948236217069020021733228544,12259964326927110866867506383948236217069020021738373120,12259964326927110866867506383948236217069020021738373120,12259964326927110866867506383948236217069020021738373120,12259964326927110866867506383948236217069019875686481955,19730880088648319051363961363475534835025589602804596736]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check41 : block41.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links41 : linked block41 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block42 := expandChunk 401930766321740606290906005831524789477943755807964132365207 [19730880088648319051363961363475534835025589602804596736,19730880088648319051363961363475534835025589602804596736,19730880088648319051363961363475534835025589602804596736,19730880088648319051363961363475534835025589602804596736,19730880088648319051363961363475534835025589602804596736,19730880088648319051363961363475534835025589602804596736,19730880088648319051363961363475534835025589602804596736,19730880088648319051363961363475534835025589602804596736,19730880088648319051363961363475534835025589602804596736,19730880088648319051363961363475534835025576408665063424,19730880088648319051363961363475534835025576408665063424,19730880088648319051363961363475534835025576408665063424,19730880088648319051363961363475534835025576408665063424,19730880088648319051363961363475534835025576408665063424,19730880088648319051363961363475534835025576408665063424,19730880088648319051363961363475534835025576408665063424,19730880088648319051363961363475534835025576408665063424,19730880088648319051363961363475534835025576408665063424,19730880088648319051363961363475534835025576408665063424,19730880088648319051363961363475534835025576408665063424,19730880088648319051363961363475534835025576408665063424,19730880088648319051363961363475534835025576408666472448,19730880088648319051363961363475534835025578023555432482,16282765121700069120057680552387339171883391058511429632]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check42 : block42.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links42 : linked block42 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block43 := expandChunk 401930766321740606290906005831524789477943755807964136559534 [16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check43 : block43.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links43 : linked block43 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block44 := expandChunk 401930766321740606290906005831524789477943755807964136559558 [16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287225852079492414078976,16282765121700069120057680552387287329615014907030306816,16282765121700069120057680552387287329615014907030306816,16282765121700069120057680552387287329615014907030306816,16282765121700069120057680552387287329615014907030306816,31799282472967193810935944202284167813754748519139278848,31799282472967193810935944202284167813754748519139278848,31799282472967193810935944202284167813754748519139278848,31799282472967193810935944202284167813754748519139278848,31799282472967193810935944202284167813754748519139278848,31799282472967193810935944202284167813754748519139278848,31799282472967193810935944202284167813754748519139278848,31799282472967193810935944202284167813754748519139278848,31799282472967193810935944202284167813754748519139278848,31799282472967193810935700813368915560088836785309745195,5363734393030611005251135591864805681424334721382940672,5363734393030611005251135591864805681424334721382940672,5363734393030611005251135591864805681424334721382940672,5363734393030611005251135591864805681424334721382940672,5363734393030611005251135591864805681424334721382940672,5363734393030611005251135591864805681424334721382940672,5363734393030611005251135591864805681424334721382940672]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check44 : block44.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links44 : linked block44 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block45 := expandChunk 401930766321740606290908664287516359309689563422084697248733 [5363734393030611005251135591864805681424334721382940672,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570065009457561600,6129982163463555434139540481361991036570021028991860769,6129982163463555434139540481362000481303030747221262336,6129982163463555434139540481362000481303030747221262336]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check45 : block45.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links45 : linked block45 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block46 := expandChunk 401930766321740606290908664287516359309689563422084697250804 [6129982163463555434139540481362000481303030747221262336,6129982163463555434139540481362000481303030747221262336,6129982163463555434139540481362000481303030747221262336,6129982163463555434139540481362000481303030747221262336,6129982163463555434139540481362000481303030747221262336,6129982163463555434139540481362000481303030747221262336,6129982163463555434139540481362000481303030747221262336,6129982163463555434139540481362000481302986766755561505,6129982163463555434139540481362024086217916067805986816,6129982163463555434139540481362024086217916067805986816,6129982163463555434139540481362024086217916067806248960,6129982163463555434139540481362024086217916067806248960,6129982163463555434139540481362024086217916067806248960,6129982163463555434139540481362024086217916067806248960,6129982163463555434139540481362024086217916067806248960,6129982163463555434139540481362024086217916067806248960,6129982163463555434139540481362024086217916067806248960,6129982163463555434139540481362000481303030747221262336,6129982163463555434139540481362000481303030747221262336,6129982163463555434139540481362000481303030747221262336,6129982163463555434139540481362000481303030747221262336,6129982163463555434139540481362000481303030747221262336,6129982163463555434139540481362000481303030747221262336,6129982163463555434139540481362000481303030747221262336]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check46 : block46.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links46 : linked block46 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block47 := expandChunk 401930766321740606290908664287516359309689563422084697252875 [6129982163463555434139540481362000481303030747221262336,6129982163463555434139540481362000481303030747221262336,6129982163463555434139540481362000481303030747221262336,6129982163463555434139540481362000481302986766755561505,6129982163463555434139540481362024086217916067805986816,6129982163463555434139540481362024086217916067805986816,6129982163463555434139540481362024086217916067805986816,6129982163463555434139540481362000481303030747221000192,6129982163463555434139540481362000481303030747221000192,6129982163463555434139540481362000481303030747221000192,6129982163463555434139540481362000481303030747221000192,6129982163463555434139540481362000481303030747221000192,6129982163463555434139540481362000481302986766755889152,6129982163463555434139540481362000481302986766755889152,6129982163463555434139540481362000481302986766755561505,31990844415575429921719717680698159168677522726092865536,31990844415575429921719717680698159168677522726092865536,31990844415575429921719717680698159168676484787116244992,31990844415575429921719717680698159168676484787116244992,31990844415575429921719717680698159168676484787116244992,31990844415575429921719717680698159168676484787116244992,31990844415575429921719717680698159168676484787116244992,31990844415575429921719717680698159168676484787116244992,31990844415575429921719717680698159168676484787116244992]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check47 : block47.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links47 : linked block47 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block48 := expandChunk 401930766321740606290908664287516359309689563422084697256993 [31990844415575429921719717680698159168676484787116244992,34672711612090735424137593602289126982292100724788887552,34672711612090735424137593602289126982292100724788887552,34672711612090735424137593602289126982292100724788887552,34672711612090735424137593602289126982292100724788887552,34672711612090735424137593602289126982292100724788887552,34672711612090735424137593602289126982292100724788887552,34672711612090735424137593602289126982292100724788887552,34672711612090735424137593602289126982292100724788887552,34672711612090735424137593602289126982292100724771782690,5363734393030611005251135591864819841606188330452549632,5363734393030611005251135591864819841606188330452549632,5363734393030611005251135591864819841606188330452549632,5363734393030611005251135591864819841606188330452549632,5363734393030611005251135591864819841606188330452549632,5363734393030611005251135591864819841606188330452549632,5363734393030611005251135591864819841606188330452549632,5363734393030611005251135591864819841606188330452549632,5363734393030611005251135591864819841606188330452549632,5363734393030611005251135591864819841606188330452549632,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check48 : block48.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links48 : linked block48 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block49 := expandChunk 401930766321740606290908664287516359309689563422084701451320 [5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544,5363734393030611005251135591864805674506739721516908544]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check49 : block49.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links49 : linked block49 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block50 := expandChunk 401930766321740606290908664287516359309689563422084701451344 [5363734393030611005251135591864777340307842503645626368,5363734393030611005251135591864777340307842503645626368,5363734393030611005251135591864777340307842503645626368,5363734393030611005251135591864777340307842503645626368,5363734393030611005251135591864777340307842503645626368,5363734393030611005251135591864777340307842503645626368,5363734393030611005251135591864777340307842503645626368,5363734393030611005251135591864777340307842503645626368,5363734393030611005251135591864777340307842503645626368,5363734393030611005251135591864777340307842503645626368,5363734393030611005251135591864777340307842503645626368,5363734393030611005251135591864777340307842503645626368,56510773069429651658111726106672895351085495421367222308,5363734393030611005458827466206195237916207057224466432,5363734393030611005458827466206195237916207057224466432,5363734393030611005458827466206195237916207057224466432,5363734393030611005458827466206195237916207057224466432,5363734393030611005458827466206195237916207057224466432,5363734393030611005458827466206195237916207057224466432,5363734393030611005458827466206195237916207057224466432,5363734393030611005458827466206195237916207057224466432,5363734393030611005458827466206195237916207057224466432,5363734393030611005458827466206195237916207057224466432,5363734393030611005458827466206195237916207057224466432]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check50 : block50.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links50 : linked block50 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block51 := expandChunk 401930766321740606290908664287516359309689563439676887495783 [6129982163463555434638000979781333891738696976213344256,6129982163463555434638000979781333891738696976213344256,6129982163463555434638000979781333891738696976213344256,6129982163463555434139540481361990439399769328608215040,6129982163463555434139540481361990439399769328608215040,6129982163463555434139540481361990439399769328608215040,6129982163463555434139540481361990439399769328608215040,6129982163463555434139540481361990439399769328608215040,6129982163463555434139540481361990433635161805573980160,6129982163463555434139540481361990433635161805573980160,6129982163463555434139540481361990433635161805573980160,6129982163463555434139540481361990433635161805573980160,6129982163463555434139540481361990433635161805573980160,6129982163463555434139540481361990433635161805573980160,6129982163463555434139540481361990433635161805573980160,6129982163463555434139540481361990433635161805573980160,6129982163463555434139540481361990433635161805573980160,6129982163463555434139540481361990433635161805573980160,6129982163463555434139540481361990433635161805573980160,6129982163463555434139540481361990433635161805573980160,6129982163463555434139540481361990433635161805573980160,6129982163463555434139540481361990433635161805573980160,6129982163463555434139540481361990433635161805573980160,6129982163463555434139540481361990433634858340364320801]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check51 : block51.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links51 : linked block51 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block52 := expandChunk 401930766321740606290908664287516359309689563439676887497854 [5363734393030611005458827466206197008801096062407671808,5363734393030611005458827466206197008801096062407671808,5363734393030611005458827466206197008801096062407671808,5363734393030611005458827466206197008801096062407671808,5363734393030611005458827466206197008801096062407671808,5363734393030611005458827466206197008801096062407671808,5363734393030611005458827466206197008801096062407671808,5363734393030611005458827466206197015718625090048753664,5363734393030611005458827466206197015718625090048753664,5363734393030611005458827466206197015718625090048753664,5363734393030611005458827466206197015718625090048753664,5363734393030611005458827466206197015718625090048753664,5363734393030611005458827466206197015718625090048753664,5363734393030611005458827466206197015718625090048753664,5363734393030611005458827466206197015718625090048753664,5363734393030611005458827466206197015718625090048753664,5363734393030611005458827466206197015718625090048753664,5363734393030611005458827466206197015718625090048753664,5363734393030611005458827466206197015718625090048753664,5363734393030611005458827466206197015718625090048753664,5363734393030611005458827466206197015718625090048753664,5363734393030611005458827466206197015718625090048753664,5363734393030611005458827466206197015718625090048753664,5363734393030611005458827466206197015718625090048753664]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check52 : block52.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links52 : linked block52 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block53 := expandChunk 401930766321740606290908664287516359309689563439676887497878 [5363734393030611005458827466206197015718625090048753664,5363734393030611005458827466206197015718625090048753664,5363734393030611005458827466206162152484662076021669927,5172172450422374900926336016594912005257969534575050752,5172172450422374900926336016594912005257969534575050752,5172172450422374900926336016594912005257969534575050752,5172172450422374900926336016594912005257969534575050752,5172172450422374900926336016594912005257969534575050752,5172172450422374900926336016594912005257969534575050752,5172172450422374900926336016594912005257969534575050752,5172172450422374900926336016594912005257969534575050752,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check53 : block53.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links53 : linked block53 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block54 := expandChunk 401930766321740606290908664287516359460805290891505534336173 [5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081256263680,5172172450422374897748650339140165425215149081255313408,5172172450422374897748650339140165425215149081255313408,5172172450422374897748650339140165425215149081255313408,5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check54 : block54.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links54 : linked block54 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block55 := expandChunk 401930766321740606290908664287516359460805290891505534336197 [5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336,5172172450422374897748650339140165425215149080550670336,6129982163463555434222617231109108664976860671136235553,5172172450422374898164034087814791386251280340691353600,5172172450422374898164034087814791386251280340691353600,5172172450422374898164034087814791386251280340691353600,5172172450422374898164034087814791386251280340691353600,5172172450422374898164034087814791386251280340691353600,5172172450422374898164034087814791386251280340691353600,5172172450422374898164034087814791386251280340691353600,5172172450422374898164034087814791386251280340691353600,5172172450422374898164034087814791386251280340691353600,5172172450422374898164034087814791386251280340691353600,5172172450422374898164034087814791386251280340691353600,5172172450422374897748650339140165425251239381501116416,5172172450422374897748650339140165425251239381501116416]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check55 : block55.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links55 : linked block55 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block56 := expandChunk 401930766321740606290908664287516359460805290891505534338268 [5172172450422374897748650339140165425251239381501116416,5172172450422374897748650339140165425251239381501116416,5172172450422374897748650339140165425251239381501116416,5172172450422374897748650339140165425251239381501116416,5172172450422374897748650339140165425251239381501116416,5172172450422374897748650339140165425251239381501116416,5172172450422374897748650339140165425251239381501116416,5172172450422374897748650339140165425251239381501116416,5172172450422374897748650339140165425251239381501116416,5172172450422374897748650339140165425251239381501116416,5172172450422374897748650339140165425215149011830996992,5172172450422374897748650339140165425215149011830996992,5172172450422374897748650339140165425215149011830996992,5172172450422374897748650339140165425215149011830996992,5172172450422374897748650339140165425215149011830996992,5172172450422374897748650339140165425215149011830996992,5172172450422374897748650339140165425215149011830996992,5172172450422374897748650339140165425215149011830996992,5172172450422374897748650339140165425215149011830996992,5172172450422374897748650339140165425215149011830996992,5172172450422374897748650339140165425215149011830996992,5172172450422374897748650339140165425215149011830996992,5172172450422374897748650339140165425215149011830996992,5172172450422374897748650339140165425215149011830996992]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check56 : block56.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links56 : linked block56 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
def block57 := expandChunk 401930766321740606290908664287516359460805290891505534338292 [5172172450422374897748650339140165425215149011830996992,5172172450422374897748650339140165425215149011830996992,5172172450422374897748650339140165425215149011830996992,5172172450422374897748650339140165425215149011830996992,5172172450422374897748650339140165425215149011830996992,5172172450422374897748650339140165425215149011831016020]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def check57 : block57.all checkedRow = true := by decide +kernel
set_option maxRecDepth 8192 in
def links57 : linked block57 = true := by decide +kernel
end HCNStructure
end

section
namespace HCNStructure
open HCNEnvelope
open OMA.S_oeis_a351627
def pathPackets : List ℕ := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,block17,block18,block19,block20,block21,block22,block23,block24,block25,block26,block27,block28,block29,block30,block31,block32,block33,block34,block35,block36,block37,block38,block39,block40,block41,block42,block43,block44,block45,block46,block47,block48,block49,block50,block51,block52,block53,block54,block55,block56,block57].flatten
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private def all_checked : pathPackets.all checkedRow = true := by
  simp only [pathPackets, List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, check0, check1, check2, check3, check4, check5, check6, check7, check8, check9, check10, check11, check12, check13, check14, check15, check16, check17, check18, check19, check20, check21, check22, check23, check24, check25, check26, check27, check28, check29, check30, check31, check32, check33, check34, check35, check36, check37, check38, check39, check40, check41, check42, check43, check44, check45, check46, check47, check48, check49, check50, check51, check52, check53, check54, check55, check56, check57, Bool.and_self]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def all_linked : linked pathPackets = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private def all_covered : covered HCNAnchors.anchorWidths pathPackets = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem disproof : ¬ (∀ k : ℕ, 1 ≤ k → Nat.Prime (a k)) :=
  refute_by_packet_list pathPackets 1373 HCNAnchors.anchorWidths (by decide +kernel) (by rfl)
    all_checked all_linked (by decide +kernel) all_covered HCNAnchors.anchorWidths_sound
end HCNStructure
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a351627.main) := HCNStructure.disproof
end
