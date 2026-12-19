import OMAStatements.S_arxiv_1905_01736
import Mathlib

/-!
# A twelve-phase counterexample to Conjecture 4.2

A directed cycle advances with probability 47/55. Modulate the arrival
intensity by a rounded cosine profile. The phase distribution at a stationary
arrival is proportional to that profile, whereas the time-stationary
distribution is uniform. At time 11 their survival probabilities differ
by more than 23 exp(-11), in the direction opposite to the conjecture.

The summability and tail bounds adapt the earlier fifteen-phase argument.
Integer iteration computes the two series directly from the transition rule.
-/

open OMA.S_arxiv_1905_01736
namespace CyclicArrival
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/arxiv-1905.01736.lean#L6-L6 (via LTS Wiki)
abbrev I := Fin 12

def intensity : I → ℕ := ![8, 7, 5, 3, 1, 0, 0, 1, 3, 5, 7, 8]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/arxiv-1905.01736.lean#L8-L9 (via LTS Wiki)
def qi (i j : I) : ℕ :=
  (if j = i+1 then 47 else 0) + (if j = i then 8 - intensity i else 0)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/arxiv-1905.01736.lean#L10-L10 (via LTS Wiki)
def kQ (i j : I) : ℚ := (qi i j : ℚ) / 55
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/arxiv-1905.01736.lean#L11-L11 (via LTS Wiki)
def lQ (i : I) : ℚ := (intensity i : ℚ) / 55
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/arxiv-1905.01736.lean#L12-L12 (via LTS Wiki)
def piQ (_ : I) : ℚ := 1/12
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/arxiv-1905.01736.lean#L13-L13 (via LTS Wiki)
def aQ (i : I) : ℚ := (intensity i : ℚ) / 48
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/arxiv-1905.01736.lean#L14-L14 (via LTS Wiki)
noncomputable def K (i j : I) : ℝ := kQ i j
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/arxiv-1905.01736.lean#L15-L15 (via LTS Wiki)
noncomputable def l (i : I) : ℝ := lQ i
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/arxiv-1905.01736.lean#L16-L16 (via LTS Wiki)
noncomputable def piDist (i : I) : ℝ := piQ i
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/arxiv-1905.01736.lean#L17-L17 (via LTS Wiki)
noncomputable def palm (i : I) : ℝ := aQ i

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/arxiv-1905.01736.lean#L19-L20 (via LTS Wiki)
private theorem posK (i j : I) : 0 ≤ K i j := by
  unfold K kQ; positivity

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/arxiv-1905.01736.lean#L22-L24 (via LTS Wiki)
private def walk (i : I) : ℕ → I
  | 0 => i
  | k+1 => walk i k + 1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/arxiv-1905.01736.lean#L26-L36 (via LTS Wiki)
private theorem irr : irreducible K := by
  intro i j
  obtain ⟨d, hd⟩ := (show ∀ i j : I, ∃ d : Fin 12, walk i d.val = j by decide +kernel) i j
  refine ⟨d.val, walk i, rfl, hd, ?_⟩
  intro k _
  unfold K kQ
  apply Rat.cast_pos.mpr
  change 0 < (qi (walk i k) (walk i k + 1) : ℚ) / 55
  unfold qi
  rw [if_pos rfl]
  positivity

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/arxiv-1905.01736.lean#L38-L57 (via LTS Wiki)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem pBounds (m : ℕ) (i : I) :
    0 ≤ power K 11 m i ∧ power K 11 m i ≤ 11^m := by
  induction m generalizing i with
  | zero => simp [power]
  | succ m ih =>
    have hn (a b : I) : 0 ≤ K a b := posK a b
    have hr (a : I) : (∑ b, K a b) ≤ 1 := by
      unfold K
      exact_mod_cast (show ∀ a : I, (∑ b, kQ a b) ≤ 1 by decide +kernel) a
    constructor
    · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => mul_nonneg (hn i j) (ih j).1)
    · calc
        power K 11 (m+1) i ≤ 11 * ∑ j, K i j * 11^m := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j).2 (hn i j)
        _ = 11*((∑ j, K i j)*11^m) := by rw [Finset.sum_mul]
        _ ≤ 11*(1*11^m) := by gcongr; exact hr i
        _ = _ := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/arxiv-1905.01736.lean#L59-L67 (via LTS Wiki)
private theorem termBounds (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (m : ℕ) : 0 ≤ term K w 11 m ∧ term K w 11 m ≤ 11^m / m.factorial := by
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (pBounds m i).1) (by positivity)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      _ ≤ ∑ i, w i * 11^m :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pBounds m i).2 (hw i)
      _ = _ := by rw [←Finset.sum_mul, hs, one_mul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/arxiv-1905.01736.lean#L69-L69 (via LTS Wiki)
private theorem piNonneg (i : I) : 0 ≤ piDist i := by norm_num [piDist, piQ]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/arxiv-1905.01736.lean#L70-L72 (via LTS Wiki)
private theorem palmNonneg (i : I) : 0 ≤ palm i := by
  unfold palm
  exact_mod_cast (show ∀ i : I, 0 ≤ aQ i by decide +kernel) i
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/arxiv-1905.01736.lean#L73-L75 (via LTS Wiki)
private theorem piSum : ∑ i, piDist i = 1 := by
  unfold piDist
  exact_mod_cast (show ∑ i : I, piQ i = 1 by decide +kernel)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/arxiv-1905.01736.lean#L76-L78 (via LTS Wiki)
private theorem palmSum : ∑ i, palm i = 1 := by
  unfold palm
  exact_mod_cast (show ∑ i : I, aQ i = 1 by decide +kernel)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/arxiv-1905.01736.lean#L79-L82 (via LTS Wiki)
private theorem sumTerm (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    Summable (term K w 11) :=
  Summable.of_nonneg_of_le (fun m => (termBounds w hw hs m).1)
    (fun m => (termBounds w hw hs m).2) (Real.summable_pow_div_factorial 11)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/arxiv-1905.01736.lean#L84-L84 (via LTS Wiki)
private noncomputable def maj (j : ℕ) : ℝ := (11:ℝ)^j / j.factorial

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/arxiv-1905.01736.lean#L86-L89 (via LTS Wiki)
private theorem maj_succ (m : ℕ) : maj (m+1) = maj m * (11/(m+1:ℝ)) := by
  simp only [maj, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [div_mul_eq_div_div]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/arxiv-1905.01736.lean#L91-L101 (via LTS Wiki)
private theorem tailMaj (r : ℕ) : maj (r+33) ≤ maj 33 * (1/2)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := maj_succ (r+33)
    change maj ((r+33)+1) ≤ _
    rw [h, pow_succ, ←mul_assoc]
    apply mul_le_mul ih _ (by positivity) (by unfold maj; positivity)
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) r]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/arxiv-1905.01736.lean#L103-L110 (via LTS Wiki)
private theorem tailPi : (∑' r, term K piDist 11 (r+33)) ≤ 2*maj 33 := by
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left (maj 33)
  calc
    _ ≤ ∑' r : ℕ, maj 33 * (1/2)^r := by
      apply Summable.tsum_le_tsum _ _ hg.summable
      · intro r; exact (termBounds piDist piNonneg piSum _).2.trans (tailMaj r)
      · exact (summable_nat_add_iff 33).mpr (sumTerm _ piNonneg piSum)
    _ = _ := by rw [hg.tsum_eq]; ring_nf

/-- At time 11 the update matrix is qi/5. Compute its integer numerator
at every order without storing a separate transition certificate. -/
private def v : ℕ → I → ℕ
  | 0, _ => 1
  | m+1, i => ∑ j, qi i j * v m j

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/arxiv-1905.01736.lean#L159-L171 (via LTS Wiki)
private theorem power_eq (m : ℕ) (i : I) :
    power K 11 m i = (v m i : ℝ) / 5^m := by
  induction m generalizing i with
  | zero => simp [power, v]
  | succ m ih =>
    rw [power, v]
    push_cast
    simp_rw [ih]
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    unfold K kQ
    push_cast
    ring

private def summand (w : I → ℚ) (m : ℕ) : ℚ :=
  (∑ i, w i * ((v m i : ℚ) / 5^m)) / m.factorial

private theorem term_eq (w : I → ℚ) (m : ℕ) :
    term K (fun i => w i) 11 m = (summand w m : ℝ) := by
  unfold term summand
  simp_rw [power_eq]
  push_cast
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/arxiv-1905.01736.lean#L193-L206 (via LTS Wiki)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem gap :
    (∑ j ∈ Finset.range 33, term K piDist 11 j) + 2*maj 33 + 23 <
      ∑ j ∈ Finset.range 33, term K palm 11 j := by
  have h : (∑ j ∈ Finset.range 33, summand piQ j) +
      2*((11:ℚ)^33/(Nat.factorial 33)) + 23 <
      ∑ j ∈ Finset.range 33, summand aQ j := by decide +kernel
  have hc := (Rat.cast_lt (K := ℝ)).mpr h
  push_cast at hc
  unfold piDist palm
  simp_rw [term_eq piQ, term_eq aQ]
  exact hc

theorem survival_gap :
    survival K piDist 11 + 23 * Real.exp (-11) < survival K palm 11 := by
  rw [survival, survival, mul_comm (23:ℝ), ← mul_add]
  apply mul_lt_mul_of_pos_left _ (Real.exp_pos _)
  have h1 := (sumTerm _ piNonneg piSum).sum_add_tsum_nat_add 33
  have h2 := (sumTerm _ palmNonneg palmSum).sum_add_tsum_nat_add 33
  have hz : 0 ≤ ∑' r, term K palm 11 (r+33) :=
    tsum_nonneg fun r => (termBounds palm palmNonneg palmSum _).1
  linarith [gap, tailPi]

end CyclicArrival

open CyclicArrival

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1905_01736.main) := by
  intro h
  have order := (h 12 K l piDist palm
    posK
    (fun i => by unfold l; exact_mod_cast (show ∀ i : I, 0 ≤ lQ i by decide +kernel) i)
    (fun i => by unfold K l; exact_mod_cast
      (show ∀ i : I, (∑ j, kQ i j) + lQ i = 1 by decide +kernel) i)
    irr piNonneg piSum
    (fun j => by unfold piDist K l; exact_mod_cast
      (show ∀ j : I, (∑ i, piQ i*kQ i j) + piQ j*lQ j = piQ j by decide +kernel) j)
    (by unfold piDist l; exact_mod_cast (show 0 < ∑ i, piQ i*lQ i by decide +kernel))
    (fun j => by unfold palm piDist l; exact_mod_cast
      (show ∀ j, aQ j*(∑ i, piQ i*lQ i) = piQ j*lQ j by decide +kernel) j)).1 11 (by norm_num)
  have hp := Real.exp_pos (-11)
  linarith [survival_gap]
