import OMAReductions.R_mo_198423_R1
-- Credit: @Qwert-ly

/-!
# A slot contraction criterion for the strict minority problem

The finite set I consists of labelled positions. The map q groups them into
edges. A pair of sets chooses M positions at each row and at each column.
The two choices agree on T. The real field z tilts the two choices in opposite
directions. Matching one more position u leaves the field contribution on
the diagonal unchanged and deletes the two off-diagonal sums.

The first pass visits one position of each nonempty edge and needs
no hypothesis. Pairing the differing positions in two copies proves
the comparison for that whole pass and for every pass with M = 1.
The two tests below involve only later passes with M at least two.
One checks ordinary correlation when this edge is fixed. The other
compares neighbouring restrictions as the prescribed bits are forgotten.

The normalization and binary capacity argument build on the desk notes of
@yxchen-leo. The matching switch is the bipartite monomer-dimer argument
of Heilmann and Lieb, as used for the permanent by Suvrit Sra. The passage
from multisets to finite edge types adapts @edjez's balanced proof.
-/

namespace OMA.R_mo_198423_R1_H2_R2

open Finset
open scoped BigOperators
open scoped Classical

/-- Fix the old bits of the current edge. The two choices of the next
position should be positively correlated under this conditioning. -/
def H1 : Prop :=
  ∀ (M N : ℕ), 2 ≤ M → 2*M < N →
  ∀ (I E R S : Type) [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    (q : I → E) (r : E → R) (s : E → S),
    (∀ v, #{i | r (q i) = v} = N) → (∀ v, #{i | s (q i) = v} = N) →
    (∀ v, #{e | r e = v} ≤ 3) → (∀ v, #{e | s e = v} ≤ 3) →
    Function.Injective (fun e => (r e, s e)) →
    ∀ (T : Finset I) (u : I) (z : I → ℝ), u ∉ T →
    let t := #{i ∈ T | q i = q u}
    0 < t → (∀ e, #{i ∈ T | q i = e} ≤ t + 1) →
    (∀ j, j ∉ T → t ≤ #{i ∈ T | q i = q j}) →
    let G := (univ : Finset (Finset I × Finset I)).filter fun p =>
      (∀ v, #{i ∈ p.1 | r (q i) = v} = M) ∧
      (∀ v, #{i ∈ p.2 | s (q i) = v} = M) ∧
      ∀ i ∈ T, (i ∈ p.1 ↔ i ∈ p.2)
    let W (p : Finset I × Finset I) := Real.exp ((∑ i ∈ p.1, z i) - ∑ i ∈ p.2, z i) *
      ∏ e, (N.choose M : ℝ) / ((N - #{i ∈ T | q i = e}).choose
        (M - #{i ∈ T | q i = e ∧ i ∈ p.1}) : ℝ)
    let part (a b : Prop) := G.filter fun p => (u ∈ p.1 ↔ a) ∧ (u ∈ p.2 ↔ b)
    let D := T.filter fun i => q i = q u
    ∀ Z : Finset I,
    let B (a b : Prop) := ∑ p ∈ part a b with (p.1 ∩ D = Z ∩ D), W p
    B True False * B False True ≤ B False False * B True True

/-- With any other bits on this edge fixed, compare one more old bit
being absent with it being present. Both orders of the off-diagonal
entries are tested. -/
def H2 : Prop :=
  ∀ (M N : ℕ), 2 ≤ M → 2*M < N →
  ∀ (I E R S : Type) [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    (q : I → E) (r : E → R) (s : E → S),
    (∀ v, #{i | r (q i) = v} = N) → (∀ v, #{i | s (q i) = v} = N) →
    (∀ v, #{e | r e = v} ≤ 3) → (∀ v, #{e | s e = v} ≤ 3) →
    Function.Injective (fun e => (r e, s e)) →
    ∀ (T : Finset I) (u : I) (z : I → ℝ), u ∉ T →
    let t := #{i ∈ T | q i = q u}
    0 < t → (∀ e, #{i ∈ T | q i = e} ≤ t + 1) →
    (∀ j, j ∉ T → t ≤ #{i ∈ T | q i = q j}) →
    let G := (univ : Finset (Finset I × Finset I)).filter fun p =>
      (∀ v, #{i ∈ p.1 | r (q i) = v} = M) ∧
      (∀ v, #{i ∈ p.2 | s (q i) = v} = M) ∧
      ∀ i ∈ T, (i ∈ p.1 ↔ i ∈ p.2)
    let W (p : Finset I × Finset I) := Real.exp ((∑ i ∈ p.1, z i) - ∑ i ∈ p.2, z i) *
      ∏ e, (N.choose M : ℝ) / ((N - #{i ∈ T | q i = e}).choose
        (M - #{i ∈ T | q i = e ∧ i ∈ p.1}) : ℝ)
    let d (p : Finset I × Finset I) := M - #{i ∈ T | q i = q u ∧ i ∈ p.1}
    let c (p : Finset I × Finset I) := N - t - d p
    let part (a b : Prop) := G.filter fun p => (u ∈ p.1 ↔ a) ∧ (u ∈ p.2 ↔ b)
    let D := T.filter fun i => q i = q u
    ∀ F ⊆ D, ∀ (Z : Finset I) (v : I), v ∈ D → v ∉ F →
    let B (a b : Prop) (J : Finset I) := (part a b).filter fun p =>
      p.1 ∩ insert v F = J ∩ insert v F
    ∀ i j : Prop, ¬(i ↔ j) →
    (∑ p ∈ B i j (Z.erase v), W p) * (∑ p ∈ B j i (insert v Z), W p) ≤
      (∑ p ∈ B True True (Z.erase v), W p * ((c p : ℝ) / (d p : ℝ))) *
      (∑ p ∈ B False False (insert v Z), W p * ((d p : ℝ) / (c p : ℝ)))

section SlotContraction

/-! The initial bound with an arbitrary field. -/

set_option maxHeartbeats 1000000 in
private theorem split_choices {I V : Type} [Fintype I] [DecidableEq I]
    [Fintype V] [DecidableEq V] (r : I → V) (m : V → ℕ)
    (f : V → Finset I → ℝ) :
    (∑ A ∈ (univ : Finset (Finset I)) with (∀ v, #{i ∈ A | r i = v} = m v),
      ∏ v, f v (A.filter fun i => r i = v)) =
    ∏ v, ∑ B ∈ (univ.filter fun i => r i = v).powersetCard (m v), f v B := by
  let φ (A : Finset I) (v : V) := A.filter fun i => r i = v
  let F (v : V) := (univ.filter fun i => r i = v).powersetCard (m v)
  rw [Finset.prod_univ_sum (κ := fun _ => Finset I) F f]
  refine Finset.sum_bij (fun A _ => φ A) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro A ha
    apply Fintype.mem_piFinset.mpr
    intro v
    exact mem_powersetCard.mpr ⟨filter_subset_filter _ (subset_univ A),
      (mem_filter.mp ha).2 v⟩
  · intro A _ B _ h
    ext i
    have he := congrArg (fun t : Finset I => i ∈ t) (congrFun h (r i))
    simpa [φ] using Iff.of_eq he
  · intro g hg
    have mem (v : V) : g v ∈ F v := Fintype.mem_piFinset.mp hg v
    let A := univ.biUnion g
    have part (v : V) : φ A v = g v := by
      ext i
      constructor
      · intro h
        obtain ⟨hi, hri⟩ := mem_filter.mp h
        obtain ⟨w, _, hw⟩ := mem_biUnion.mp hi
        have he := (mem_filter.mp ((mem_powersetCard.mp (mem w)).1 hw)).2
        have hwv : w = v := he.symm.trans hri
        simpa only [hwv] using hw
      · intro hi
        exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨v, mem_univ v, hi⟩,
          (mem_filter.mp ((mem_powersetCard.mp (mem v)).1 hi)).2⟩
    refine ⟨A, mem_filter.mpr ⟨mem_univ _, ?_⟩, funext part⟩
    intro v
    exact (congrArg Finset.card (part v)).trans (mem_powersetCard.mp (mem v)).2

set_option maxHeartbeats 1000000 in
private theorem one_block {I : Type} [DecidableEq I] (M N : ℕ)
    (hm : 0 < M) (hmn : M ≤ N) (U : Finset I) (hu : U.card = N) (z : I → ℝ) :
    (N.choose M : ℝ) * Real.exp ((((N-1).choose (M-1) : ℝ) / (N.choose M : ℝ)) *
        ∑ i ∈ U, z i) ≤
      ∑ A ∈ U.powersetCard M, Real.exp (∑ i ∈ A, z i) := by
  let L := (((N-1).choose (M-1) : ℝ) / (N.choose M : ℝ)) * ∑ i ∈ U, z i
  have count (i : I) (hi : i ∈ U) :
      #((U.powersetCard M).filter fun A => i ∈ A) = (N-1).choose (M-1) := by
    simpa [hu] using card_filter_powersetCard_subset ({i} : Finset I) U M
      (singleton_subset_iff.mpr hi) (by rw [card_singleton]; omega)
  have tot : (∑ A ∈ U.powersetCard M, ∑ i ∈ A, z i) = (N.choose M : ℝ) * L := by
    calc
      _ = ∑ A ∈ U.powersetCard M, ∑ i ∈ U, if i ∈ A then z i else 0 := by
        apply sum_congr rfl
        intro A hA
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp hA).1]
      _ = ((N-1).choose (M-1) : ℝ) * ∑ i ∈ U, z i := by
        rw [sum_comm, mul_sum]
        apply sum_congr rfl
        intro i hi
        rw [← sum_filter, sum_const, nsmul_eq_mul, count i hi]
      _ = _ := by
        have hc : (N.choose M : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hmn).ne'
        dsimp only [L]
        field_simp
  have lower (A : Finset I) :
      ((∑ i ∈ A, z i) - L + 1) * Real.exp L ≤ Real.exp (∑ i ∈ A, z i) := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((∑ i ∈ A, z i) - L))
      (Real.exp_pos L).le
    rwa [← Real.exp_add, sub_add_cancel] at h
  have t := sum_le_sum (s := U.powersetCard M) (fun A _ => lower A)
  rw [← sum_mul, sum_add_distrib, sum_sub_distrib, tot, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul, card_powersetCard, hu, sub_self, zero_add, mul_one] at t
  exact t

set_option maxHeartbeats 1000000 in
private theorem initial_side {I V : Type} [Fintype I] [DecidableEq I]
    [Fintype V] [DecidableEq V] (M N : ℕ) (hm : 0 < M) (hmn : M ≤ N)
    (r : I → V) (hr : ∀ v, #{i | r i = v} = N) (z : I → ℝ) :
    (N.choose M : ℝ) ^ Fintype.card V *
      Real.exp ((((N-1).choose (M-1) : ℝ) / (N.choose M : ℝ)) * ∑ i, z i) ≤
      ∑ A ∈ (univ : Finset (Finset I)) with (∀ v, #{i ∈ A | r i = v} = M),
        Real.exp (∑ i ∈ A, z i) := by
  let c : ℝ := ((N-1).choose (M-1) : ℝ) / (N.choose M : ℝ)
  let U (v : V) := univ.filter fun i => r i = v
  let f (_ : V) (A : Finset I) := Real.exp (∑ i ∈ A, z i)
  calc
    _ = ∏ v, (N.choose M : ℝ) * Real.exp (c * ∑ i ∈ U v, z i) := by
      rw [prod_mul_distrib, prod_const, card_univ, ← Real.exp_sum, ← mul_sum]
      unfold U
      rw [Finset.sum_fiberwise]
    _ ≤ ∏ v, ∑ A ∈ (U v).powersetCard M, f v A :=
      prod_le_prod (fun _ _ => mul_nonneg (by positivity) (Real.exp_pos _).le)
        (fun v _ => one_block M N hm hmn _ (hr v) z)
    _ = _ := by
      rw [← split_choices r (fun _ => M) f]
      apply sum_congr rfl
      intro A _
      unfold f
      rw [← Real.exp_sum, Finset.sum_fiberwise]

set_option maxHeartbeats 1000000 in
private theorem initial_pair {I R S : Type} [Fintype I] [DecidableEq I]
    [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    (M N : ℕ) (hm : 0 < M) (hmn : M ≤ N)
    (r : I → R) (s : I → S) (hr : ∀ v, #{i | r i = v} = N)
    (hs : ∀ v, #{i | s i = v} = N) (z : I → ℝ) :
    (N.choose M : ℝ) ^ (Fintype.card R + Fintype.card S) ≤
      ∑ p ∈ (univ : Finset (Finset I × Finset I)) with
        ((∀ v, #{i ∈ p.1 | r i = v} = M) ∧ (∀ v, #{i ∈ p.2 | s i = v} = M)),
          Real.exp ((∑ i ∈ p.1, z i) - ∑ i ∈ p.2, z i) := by
  let A := (univ : Finset (Finset I)).filter fun a => ∀ v, #{i ∈ a | r i = v} = M
  let B := (univ : Finset (Finset I)).filter fun a => ∀ v, #{i ∈ a | s i = v} = M
  have eq : ((univ : Finset (Finset I × Finset I)).filter fun p =>
      (∀ v, #{i ∈ p.1 | r i = v} = M) ∧ (∀ v, #{i ∈ p.2 | s i = v} = M)) =
      A ×ˢ B := by ext p; simp [A, B]
  have h := mul_le_mul (initial_side M N hm hmn r hr z)
    (initial_side M N hm hmn s hs (fun i => -z i))
    (by positivity) (sum_nonneg fun _ _ => (Real.exp_pos _).le)
  rw [eq, sum_product, pow_add]
  simp only [sum_neg_distrib, mul_neg] at h
  rw [mul_mul_mul_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one,
    Finset.sum_mul_sum] at h
  refine h.trans_eq ?_
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [← Real.exp_add, sub_eq_add_neg]

/-! Removing a single field. An infimum need not be attained. -/

private theorem eliminate_field (K L B C X Y : ℝ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hdet : B*C ≤ X*Y)
    (h : ∀ t : ℝ, K ≤ L + B * Real.exp t + C * Real.exp (-t)) :
    K ≤ L + X + Y := by
  have h' (t : ℝ) (ht : 0 < t) : K ≤ L + B*t + C/t := by
    simpa only [Real.exp_neg, Real.exp_log ht, div_eq_mul_inv] using h (Real.log t)
  by_contra! hbad
  let ε := (K - (L + X + Y)) / 2
  have hp : 0 < ε := by dsimp [ε]; linarith
  rcases hB.eq_or_lt with hb | hb
  · have ht : 0 < (C+1) / ε := by positivity
    have hc : C / ((C+1) / ε) ≤ ε := by
      apply (div_le_iff₀ ht).mpr
      rw [mul_div_cancel₀ _ hp.ne']
      linarith
    have hi := h' _ ht
    rw [← hb, zero_mul] at hi
    dsimp [ε] at *
    linarith
  · have ht : 0 < (X+ε) / B := by positivity
    have hc : C / ((X+ε) / B) ≤ Y := by
      apply (div_le_iff₀ ht).mpr
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hb).mpr
      nlinarith only [hdet, mul_nonneg hp.le hY]
    have hi := h' _ ht
    rw [mul_div_cancel₀ _ hb.ne'] at hi
    dsimp [ε] at *
    linarith

set_option maxHeartbeats 1000000 in
private theorem join_one {P : Type} (G : Finset P) (a b : P → Prop)
    [DecidablePred a] [DecidablePred b]
    (W X Y : P → ℝ) (K : ℝ) (hW : ∀ p, 0 ≤ W p)
    (hX : ∀ p, 0 ≤ X p) (hY : ∀ p, 0 ≤ Y p) :
    let part (i j : Prop) := G.filter fun p => (a p ↔ i) ∧ (b p ↔ j)
    (∑ p ∈ part True False, W p) * (∑ p ∈ part False True, W p) ≤
      (∑ p ∈ part False False, W p * X p) * (∑ p ∈ part True True, W p * Y p) →
    (∀ t : ℝ, K ≤ ∑ p ∈ G, W p *
      Real.exp ((if a p then t else 0) - (if b p then t else 0))) →
    K ≤ ∑ p ∈ G with (a p ↔ b p), W p * (1 + if a p then Y p else X p) := by
  intro part hdet h
  let L := (∑ p ∈ part False False, W p) + (∑ p ∈ part True True, W p)
  let B := ∑ p ∈ part True False, W p
  let C := ∑ p ∈ part False True, W p
  let D := ∑ p ∈ part False False, W p * X p
  let F := ∑ p ∈ part True True, W p * Y p
  have htilt (t : ℝ) : K ≤ L + B * Real.exp t + C * Real.exp (-t) := by
    refine (h t).trans_eq ?_
    dsimp only [L, B, C, part]
    rw [sum_mul, sum_mul]
    simp only [sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    by_cases ha : a p <;> by_cases hb : b p <;> simp [ha, hb]
  have hl := eliminate_field K L B C D F
    (sum_nonneg fun p _ => hW p) (sum_nonneg fun p _ => hW p)
    (sum_nonneg fun p _ => mul_nonneg (hW p) (hX p))
    (sum_nonneg fun p _ => mul_nonneg (hW p) (hY p)) hdet htilt
  refine hl.trans_eq ?_
  dsimp only [L, D, F, part]
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  by_cases ha : a p <;> by_cases hb : b p <;> simp [ha, hb, mul_add]

/-! The exact update of the reciprocal binomial weight. -/

private theorem odds_ratio (C x y p q : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (hp : p ≠ 0)
    (h : x * (p + q) = y * p) :
    C / x = C / y * (1 + q / p) := by
  have e : 1 + q / p = (p + q) / p := by rw [add_div, div_self hp]
  rw [e, div_mul_div_comm]
  apply (div_eq_div_iff hx (mul_ne_zero hy hp)).mpr
  rw [← h]
  ring

private theorem picked_ratio (C : ℝ) (n m : ℕ) (hm : 0 < m) (hn : m ≤ n) :
    C / ((n-1).choose (m-1) : ℝ) =
      C / (n.choose m : ℝ) * (1 + (((n-m : ℕ) : ℝ) / (m : ℝ))) := by
  have a : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have b : (n.choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  have c : ((n-1).choose (m-1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.sub_le_sub_right hn 1)).ne'
  have h : (n : ℝ) * ((n-1).choose (m-1) : ℝ) = (n.choose m : ℝ) * m := by
    exact_mod_cast (show n * (n-1).choose (m-1) = n.choose m * m by
      simpa only [Nat.sub_add_cancel hm, Nat.sub_add_cancel (Nat.lt_of_lt_of_le hm hn)] using
        Nat.add_one_mul_choose_eq (n-1) (m-1))
  apply odds_ratio _ _ _ _ _ c b a
  have he : (m : ℝ) + ((n-m : ℕ) : ℝ) = n := by rw [Nat.cast_sub hn]; ring
  rw [he, mul_comm]
  exact h

private theorem free_ratio (C : ℝ) (n m : ℕ) (hn : m < n) :
    C / ((n-1).choose m : ℝ) =
      C / (n.choose m : ℝ) * (1 + ((m : ℝ) / ((n-m : ℕ) : ℝ))) := by
  have a : ((n-m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hn).ne'
  have b : (n.choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn.le).ne'
  have c : ((n-1).choose m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show m ≤ n-1 by omega)).ne'
  have h : ((n-1).choose m : ℝ) * n = (n.choose m : ℝ) * ((n-m : ℕ) : ℝ) := by
    exact_mod_cast (show (n-1).choose m * n = n.choose m * (n-m) by
      simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using
        Nat.choose_mul_succ_eq (n-1) m)
  have k : ((n-m : ℕ) : ℝ) + m = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn.le
  apply odds_ratio _ _ _ _ _ c b a
  rw [k]
  exact h

private theorem availability {I E R : Type} [Fintype I] [DecidableEq I]
    [DecidableEq E] [DecidableEq R] (q : I → E) (r : E → R) (M N : ℕ)
    (hr : ∀ v, #{i | r (q i) = v} = N)
    (A : Finset I) (ha : ∀ v, #{i ∈ A | r (q i) = v} = M)
    (T : Finset I) (e : E) :
    let t := #{i ∈ T | q i = e}
    let k := #{i ∈ T | q i = e ∧ i ∈ A}
    t ≤ N ∧ k ≤ M ∧ M - k ≤ N - t := by
  intro t k
  let U := T.filter fun i => q i = e
  let V := A.filter fun i => r (q i) = r e
  let F := univ.filter fun i => r (q i) = r e
  have hu : U ⊆ F := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, congrArg r (mem_filter.mp hi).2⟩
  have hv : V ⊆ F := filter_subset_filter _ (subset_univ A)
  have inter : U ∩ V = T.filter (fun i => q i = e ∧ i ∈ A) := by
    ext i
    simp only [U, V, mem_inter, mem_filter]
    constructor
    · rintro ⟨⟨ht, he⟩, hA, _⟩
      exact ⟨ht, he, hA⟩
    · rintro ⟨ht, he, hA⟩
      exact ⟨⟨ht, he⟩, hA, congrArg r he⟩
  have hN : F.card = N := hr _
  have hM : V.card = M := ha _
  have hcard : (U ∩ V).card = k := congrArg Finset.card inter
  have hsum := card_union_add_card_inter U V
  have hle := card_le_card (union_subset hu hv)
  have ht : U.card = t := rfl
  have hk : (U ∩ V).card ≤ V.card := card_le_card inter_subset_right
  omega

set_option maxHeartbeats 1000000 in
private theorem update_weight {I E R : Type} [Fintype I] [DecidableEq I]
    [Fintype E] [DecidableEq E] [DecidableEq R]
    (q : I → E) (r : E → R) (M N : ℕ) (hr : ∀ v, #{i | r (q i) = v} = N)
    (A : Finset I) (ha : ∀ v, #{i ∈ A | r (q i) = v} = M)
    (T : Finset I) (u : I) (hu : u ∉ T) :
    let t (U : Finset I) (e : E) := #{i ∈ U | q i = e}
    let k (U : Finset I) (e : E) := #{i ∈ U | q i = e ∧ i ∈ A}
    let F (U : Finset I) (e : E) := (N.choose M : ℝ) /
      ((N - t U e).choose (M - k U e) : ℝ)
    let d := M - k T (q u)
    let c := N - t T (q u) - d
    (∏ e, F (insert u T) e) =
      (∏ e, F T e) * (1 + if u ∈ A then (c : ℝ) / d else (d : ℝ) / c) := by
  intro t k F d c
  have rest : (∏ e ∈ univ.erase (q u), F (insert u T) e) =
      ∏ e ∈ univ.erase (q u), F T e := by
    apply prod_congr rfl
    intro e he
    have hne : q u ≠ e := (mem_erase.mp he).1.symm
    simp [F, t, k, filter_insert, hne]
  have ht : t (insert u T) (q u) = t T (q u) + 1 := by
    simp [t, filter_insert, hu]
  have hk : k (insert u T) (q u) = k T (q u) + if u ∈ A then 1 else 0 := by
    by_cases h : u ∈ A <;> simp [k, filter_insert, h, hu]
  have h₀ : t T (q u) ≤ N ∧ k T (q u) ≤ M ∧ d ≤ N - t T (q u) :=
    availability q r M N hr A ha T (q u)
  have h₁ : t (insert u T) (q u) ≤ N ∧ k (insert u T) (q u) ≤ M ∧
      M - k (insert u T) (q u) ≤ N - t (insert u T) (q u) :=
    availability q r M N hr A ha (insert u T) (q u)
  rw [ht, hk] at h₁
  have step : F (insert u T) (q u) =
      F T (q u) * (1 + if u ∈ A then (c : ℝ) / d else (d : ℝ) / c) := by
    dsimp only [F]
    rw [ht, hk, ← Nat.sub_sub]
    by_cases ha' : u ∈ A
    · rw [if_pos ha', if_pos ha', ← Nat.sub_sub]
      have hd : 0 < M - k T (q u) := by
        simp only [if_pos ha'] at h₁
        omega
      exact picked_ratio _ _ _ hd h₀.2.2
    · rw [if_neg ha', if_neg ha', add_zero]
      exact free_ratio _ _ _ (by simp only [ha', if_false, add_zero] at h₁; omega)
  rw [← mul_prod_erase univ (F (insert u T)) (mem_univ (q u)),
    ← mul_prod_erase univ (F T) (mem_univ (q u)), rest, step]
  ring

/-! Pairing the two choices at each vertex. -/

set_option maxHeartbeats 1000000 in
/-- Match positions in the two differences by an involution on one fibre. -/
private theorem pair_fibre {I V : Type} [DecidableEq I] [DecidableEq V]
    (a : I → V) (X Y : Finset I) (v : V)
    (h : #{i ∈ X | a i = v} = #{i ∈ Y | a i = v}) :
    ∃ P : I → I, Function.Involutive P ∧ (∀ i, a (P i) = a i) ∧
      ∀ i, a i = v → (P i ∈ Y ↔ i ∈ X) := by
  let U := X.filter fun i => a i = v
  let W := Y.filter fun i => a i = v
  let A := U \ W
  let B := W \ U
  have ma (i : I) : i ∈ A ↔ i ∈ X ∧ i ∉ Y ∧ a i = v := by
    simp only [A, U, W, mem_sdiff, mem_filter]
    tauto
  have mb (i : I) : i ∈ B ↔ i ∈ Y ∧ i ∉ X ∧ a i = v := by
    simp only [B, U, W, mem_sdiff, mem_filter]
    tauto
  have size : A.card = B.card := by
    have h₁ : A.card + W.card = (U ∪ W).card := card_sdiff_add_card U W
    have h₂ : B.card + U.card = (U ∪ W).card := by
      rw [union_comm U W]
      exact card_sdiff_add_card W U
    have hw : U.card = W.card := h
    omega
  let e : A ≃ B := Finset.equivOfCardEq size
  let P (i : I) := if h : i ∈ A then (e ⟨i,h⟩).val else
    if h : i ∈ B then (e.symm ⟨i,h⟩).val else i
  have left (i : A) : P i.val = (e i).val := by simp [P, i.property]
  have right (i : B) : P i.val = (e.symm i).val := by
    have hn : i.val ∉ A := fun hi => ((mb _).mp i.property).2.1 ((ma _).mp hi).1
    simp [P, hn, i.property]
  have inA (i : I) (hi : i ∈ A) : P i = (e ⟨i,hi⟩).val := left ⟨i,hi⟩
  have inB (i : I) (hj : i ∈ B) : P i = (e.symm ⟨i,hj⟩).val := right ⟨i,hj⟩
  have fixedPt (i : I) (hi : i ∉ A) (hj : i ∉ B) : P i = i := by simp [P, hi, hj]
  refine ⟨P, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ A
    · rw [inA i hi, right (e ⟨i,hi⟩), e.symm_apply_apply]
    by_cases hj : i ∈ B
    · rw [inB i hj, left (e.symm ⟨i,hj⟩), e.apply_symm_apply]
    rw [fixedPt i hi hj, fixedPt i hi hj]
  · intro i
    by_cases hi : i ∈ A
    · rw [inA i hi]
      exact ((mb _).mp (e ⟨i,hi⟩).property).2.2.trans ((ma i).mp hi).2.2.symm
    by_cases hj : i ∈ B
    · rw [inB i hj]
      exact ((ma _).mp (e.symm ⟨i,hj⟩).property).2.2.trans ((mb i).mp hj).2.2.symm
    rw [fixedPt i hi hj]
  · intro i hv
    by_cases hi : i ∈ A
    · rw [inA i hi]
      exact iff_of_true ((mb _).mp (e ⟨i,hi⟩).property).1 ((ma i).mp hi).1
    by_cases hj : i ∈ B
    · rw [inB i hj]
      exact iff_of_false ((ma _).mp (e.symm ⟨i,hj⟩).property).2.1 ((mb i).mp hj).2.1
    rw [fixedPt i hi hj]
    rw [ma i] at hi
    rw [mb i] at hj
    tauto

private theorem pair_choices {I V : Type} [Fintype I] [DecidableEq I] [DecidableEq V]
    (a : I → V) (X Y : Finset I) (M : ℕ)
    (hx : ∀ v, #{i ∈ X | a i = v} = M) (hy : ∀ v, #{i ∈ Y | a i = v} = M) :
    (univ.filter fun P : I → I => Function.Involutive P ∧ (∀ i, a (P i) = a i) ∧
      (∀ i, P i ∈ Y ↔ i ∈ X)).Nonempty := by
  choose P hp using fun v => pair_fibre a X Y v ((hx v).trans (hy v).symm)
  refine ⟨fun i => P (a i) i, mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩⟩
  · intro i
    change P (a (P (a i) i)) (P (a i) i) = i
    rw [(hp (a i)).2.1 i]
    exact (hp (a i)).1 i
  · exact fun i => (hp (a i)).2.1 i
  · exact fun i => (hp (a i)).2.2 i rfl

private theorem exclusive_unique {I : Type} [DecidableEq I]
    (P : I → I) (X Y : Finset I)
    (he : ∀ i, P i ∈ Y ↔ i ∈ X) (i j : I)
    (hi : i ∈ X \ Y) (hj : j ∈ X \ Y) (eq : ({i, P i} : Finset I) = {j, P j}) :
    i = j := by
  have h : i ∈ ({j, P j} : Finset I) := by rw [← eq]; exact mem_insert_self _ _
  rcases mem_insert.mp h with h | h
  · exact h
  · have hij := mem_singleton.mp h
    exact False.elim ((mem_sdiff.mp hi).2 (hij.symm ▸ (he j).mpr (mem_sdiff.mp hj).1))

set_option maxHeartbeats 1200000 in
/-- The switch acts by an involution on positions. Conjugating the
auxiliary pairing transports every possible witness for the new pair
back to a witness for the old pair. -/
private theorem transport_pairs {I V : Type} [Fintype I] [DecidableEq I] [DecidableEq V]
    (a : I → V) (X Y U W : Finset I) (P : I → I) (L : I → Prop)
    (hp : Function.Involutive P) (ha : ∀ i, a (P i) = a i)
    (he : ∀ i, P i ∈ Y ↔ i ∈ X) (hl : ∀ i, L (P i) ↔ L i)
    (hu : ∀ i, i ∈ U ↔ if L i then i ∈ Y else i ∈ X)
    (hw : ∀ i, i ∈ W ↔ if L i then i ∈ X else i ∈ Y) :
    let labs (A B : Finset I) := univ.filter fun Q : I → I =>
      Function.Involutive Q ∧ (∀ i, a (Q i) = a i) ∧ ∀ i, Q i ∈ B ↔ i ∈ A
    (∀ v, #{i ∈ U | a i = v} = #{i ∈ X | a i = v}) ∧
    (∀ v, #{i ∈ W | a i = v} = #{i ∈ Y | a i = v}) ∧
    P ∈ labs U W ∧ (labs U W).card ≤ (labs X Y).card := by
  intro labs
  let g (i) := if L i then P i else i
  have back (i : I) : P i ∈ X ↔ i ∈ Y := by
    simpa only [hp i] using (he (P i)).symm
  have inv : Function.Involutive g := by
    intro i
    by_cases hi : L i <;> simp [g, hi, hl, hp i]
  have square (i) : g (g i) = i := inv i
  have ag (i) : a (g i) = a i := by
    by_cases hi : L i <;> simp [g, hi, ha]
  have ux (i) : i ∈ U ↔ g i ∈ X := by
    by_cases hi : L i <;> simp [hu i, g, hi, back]
  have wy (i) : i ∈ W ↔ g i ∈ Y := by
    by_cases hi : L i <;> simp [hw i, g, hi, he]
  have size (A B : Finset I) (hab : ∀ i, i ∈ A ↔ g i ∈ B) (v) :
      #{i ∈ A | a i = v} = #{i ∈ B | a i = v} := by
    refine card_bij (fun i _ => g i) ?_ (fun _ _ _ _ h => inv.injective h) ?_
    · intro i hi
      obtain ⟨hA, hv⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨(hab i).mp hA, (ag i).trans hv⟩
    · intro i hi
      obtain ⟨hB, hv⟩ := mem_filter.mp hi
      refine ⟨g i, mem_filter.mpr ⟨(hab _).mpr ?_, (ag _).trans hv⟩, inv i⟩
      simpa only [inv i] using hB
  refine ⟨size _ _ ux, size _ _ wy, mem_filter.mpr ⟨mem_univ _, hp, ha, ?_⟩, ?_⟩
  · intro i
    by_cases hi : L i <;> simp [hw (P i), hu i, hl, hi, he i, back i]
  · let conjugate (Q : I → I) (i : I) := g (Q (g i))
    have cc : Function.Involutive conjugate := by
      intro Q
      funext i
      simp only [conjugate, square]
    refine card_le_card_of_injOn conjugate ?_ cc.injective.injOn
    intro Q hQ
    obtain ⟨hq, aq, eq⟩ := (mem_filter.mp hQ).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩
    · intro i
      dsimp only [conjugate]
      rw [square, hq (g i), square]
    · intro i
      exact (ag _).trans ((aq _).trans (ag i))
    · intro i
      exact (wy _).symm.trans ((eq (g i)).trans ((ux _).trans (by rw [square])))


set_option maxHeartbeats 1000000 in
/-- Divide each state's weight equally among its auxiliary labels.
An injection for every fixed label suffices if the number of possible
labels cannot increase. -/
private theorem labelled_injection {P J : Type} [Fintype J] [DecidableEq J]
    (A B : Finset P) (lab : P → Finset J)
    (W V : P → ℝ) (hv : ∀ p, 0 ≤ V p)
    (ha : ∀ x ∈ A, (lab x).Nonempty) (hb : ∀ x ∈ B, (lab x).Nonempty)
    (step : ∀ j : J, ∃ f : P → P, Function.Injective f ∧
      ∀ x ∈ A, j ∈ lab x → f x ∈ B ∧ j ∈ lab (f x) ∧
        (lab (f x)).card ≤ (lab x).card ∧ W x = V (f x)) :
    ∑ x ∈ A, W x ≤ ∑ x ∈ B, V x := by
  classical
  have split_weight (U : Finset P) (R : P → ℝ) (h : ∀ x ∈ U, (lab x).Nonempty) :
      (∑ x ∈ U, R x) = ∑ j, ∑ x ∈ U with j ∈ lab x, R x / (lab x).card := by
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    have hn : ((lab x).card : ℝ) ≠ 0 := by
      exact_mod_cast (card_pos.mpr (h x hx)).ne'
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
      nsmul_eq_mul, mul_div_cancel₀ _ hn]
  rw [split_weight A W ha, split_weight B V hb]
  apply sum_le_sum
  intro j _
  obtain ⟨f, hf, good⟩ := step j
  let S := A.filter fun x => j ∈ lab x
  let D := B.filter fun x => j ∈ lab x
  let g (x) := V x / (lab x).card
  have sub : S.image f ⊆ D := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hx',h⟩ := mem_filter.mp hx
    obtain ⟨hB,hj,_⟩ := good x hx' h
    exact mem_filter.mpr ⟨hB,hj⟩
  refine le_trans (b := ∑ y ∈ S.image f, g y) ?_ ?_
  · rw [sum_image hf.injOn]
    apply sum_le_sum
    intro x hx
    obtain ⟨hx',h⟩ := mem_filter.mp hx
    obtain ⟨_,hj,hsize,hw⟩ := good x hx' h
    rw [hw]
    have hn : (0 : ℝ) < (lab (f x)).card := by
      exact_mod_cast card_pos.mpr (show (lab (f x)).Nonempty from ⟨j,hj⟩)
    exact div_le_div_of_nonneg_left (hv _) hn (by exact_mod_cast hsize)
  · exact sum_le_sum_of_subset_of_nonneg sub fun p _ _ =>
      div_nonneg (hv p) (Nat.cast_nonneg _)

set_option maxHeartbeats 1000000 in
private theorem separate_sinks {I R S : Type} [DecidableEq R] [DecidableEq S]
    (a : I → R) (b : I → S) (T X Y : Finset I) (u : I) (hu : u ∉ T)
    (ux : ∀ i j, i ∈ X → j ∈ X → a i = a j → i = j)
    (uy : ∀ i j, i ∈ Y → j ∈ Y → b i = b j → i = j)
    (hxu : u ∈ X) (hyu : u ∈ Y) :
    ∃ P : R ⊕ S → Prop, P (.inl (a u)) ∧ ¬P (.inr (b u)) ∧
      ∀ i ∈ T, i ∈ X ∨ i ∈ Y → (P (.inl (a i)) ↔ P (.inr (b i))) := by
  let step : R ⊕ S → R ⊕ S → Prop := fun v w =>
    (∃ i ∈ T, i ∈ X ∧ v = .inl (a i) ∧ w = .inr (b i)) ∨
    (∃ i ∈ T, i ∈ Y ∧ v = .inr (b i) ∧ w = .inl (a i))
  have single {v w w'} (h : step v w) (h' : step v w') : w = w' := by
    rcases h with ⟨i, _, hi, rfl, rfl⟩ | ⟨i, _, hi, rfl, rfl⟩
    · rcases h' with ⟨j, _, hj, h, rfl⟩ | ⟨j, _, hj, h, rfl⟩
      · rw [ux _ _ hi hj (Sum.inl.inj h)]
      · cases h
    · rcases h' with ⟨j, _, hj, h, rfl⟩ | ⟨j, _, hj, h, rfl⟩
      · cases h
      · rw [uy _ _ hi hj (Sum.inr.inj h)]
  have noX (v) : ¬step (.inl (a u)) v := by
    rintro (⟨i, hi, hx', h, _⟩ | ⟨i, hi, hy', h, _⟩)
    · exact hu ((ux i u hx' hxu (Sum.inl.inj h.symm)) ▸ hi)
    · cases h
  have noY (v) : ¬step (.inr (b u)) v := by
    rintro (⟨i, hi, hx', h, _⟩ | ⟨i, hi, hy', h, _⟩)
    · cases h
    · exact hu ((uy i u hy' hyu (Sum.inr.inj h.symm)) ▸ hi)
  let P (v) := Relation.ReflTransGen step v (.inl (a u))
  have along {v w} (h : step v w) : P v ↔ P w := by
    refine ⟨fun hv => ?_, fun hw => Relation.ReflTransGen.head h hw⟩
    rcases Relation.ReflTransGen.cases_head hv with rfl | ⟨y, hy', hpath⟩
    · exact (noX _ h).elim
    · exact (single hy' h) ▸ hpath
  refine ⟨P, Relation.ReflTransGen.refl, ?_, ?_⟩
  · intro h
    rcases Relation.ReflTransGen.cases_head h with bad | ⟨v, hv, _⟩
    · cases bad
    · exact noY v hv
  · intro i hi hit
    rcases hit with h | h
    · exact along (show step (.inl (a i)) (.inr (b i)) from Or.inl ⟨i, hi, h, rfl, rfl⟩)
    · exact (along (show step (.inr (b i)) (.inl (a i)) from Or.inr ⟨i, hi, h, rfl, rfl⟩)).symm

set_option maxHeartbeats 1600000 in
/-- Reverse the colours on the component of the row endpoint. The
component is defined by its undirected edges, so the map squares to the
identity even though we located its two endpoints using directed paths. -/
private theorem switch_pairs {I R S : Type} [Fintype I] [DecidableEq I]
    [DecidableEq R] [DecidableEq S] (a : I → R) (b : I → S)
    (T : Finset I) (u : I) (hu : u ∉ T) :
    let P := Finset I × Finset I
    ∃ f : P × P → P × P, Function.Injective f ∧
      ∀ x : P × P,
        (∀ i ∈ T, i ∈ x.1.1 ↔ i ∈ x.1.2) →
        (∀ i ∈ T, i ∈ x.2.1 ↔ i ∈ x.2.2) →
        u ∈ x.1.1 → u ∉ x.1.2 → u ∉ x.2.1 → u ∈ x.2.2 →
        (∀ i j, i ∈ x.1.1 \ x.2.1 → j ∈ x.1.1 \ x.2.1 → a i = a j → i = j) →
        (∀ i j, i ∈ x.2.2 \ x.1.2 → j ∈ x.2.2 \ x.1.2 → b i = b j → i = j) →
        (∀ i ∈ T, i ∈ (f x).1.1 ↔ i ∈ (f x).1.2) ∧
        (∀ i ∈ T, i ∈ (f x).2.1 ↔ i ∈ (f x).2.2) ∧
        u ∉ (f x).1.1 ∧ u ∉ (f x).1.2 ∧ u ∈ (f x).2.1 ∧ u ∈ (f x).2.2 ∧
        ∃ (L : R → Prop) (D : S → Prop),
          (∀ i, i ∈ (f x).1.1 ↔ if L (a i) then i ∈ x.2.1 else i ∈ x.1.1) ∧
          (∀ i, i ∈ (f x).2.1 ↔ if L (a i) then i ∈ x.1.1 else i ∈ x.2.1) ∧
          (∀ i, i ∈ (f x).1.2 ↔ if D (b i) then i ∈ x.2.2 else i ∈ x.1.2) ∧
          (∀ i, i ∈ (f x).2.2 ↔ if D (b i) then i ∈ x.1.2 else i ∈ x.2.2) := by
  intro P
  let L (i : I) : R ⊕ S := .inl (a i)
  let D (i : I) : R ⊕ S := .inr (b i)
  let link (x : P × P) (i : I) := ¬(i ∈ x.1.1 ↔ i ∈ x.2.1)
  let K (x : P × P) (v : R ⊕ S) :=
    ∀ U : R ⊕ S → Prop, U (L u) →
      (∀ i ∈ T, link x i → (U (L i) ↔ U (D i))) → U v
  let sw (x : P × P) (g : I → R ⊕ S) (A B : Finset I) :=
    univ.filter fun i => @ite Prop (K x (g i)) (Classical.propDecidable _) (i ∈ B) (i ∈ A)
  let f (x : P × P) : P × P :=
    ((sw x L x.1.1 x.2.1, sw x D x.1.2 x.2.2),
     (sw x L x.2.1 x.1.1, sw x D x.2.2 x.1.2))
  have h1 (x : P × P) (i) :
      i ∈ (f x).1.1 ↔ @ite Prop (K x (L i)) (Classical.propDecidable _)
        (i ∈ x.2.1) (i ∈ x.1.1) := by
    simp only [f, sw, mem_filter, mem_univ, true_and]
  have h2 (x : P × P) (i) :
      i ∈ (f x).2.1 ↔ @ite Prop (K x (L i)) (Classical.propDecidable _)
        (i ∈ x.1.1) (i ∈ x.2.1) := by
    simp only [f, sw, mem_filter, mem_univ, true_and]
  have h3 (x : P × P) (i) :
      i ∈ (f x).1.2 ↔ @ite Prop (K x (D i)) (Classical.propDecidable _)
        (i ∈ x.2.2) (i ∈ x.1.2) := by
    simp only [f, sw, mem_filter, mem_univ, true_and]
  have h4 (x : P × P) (i) :
      i ∈ (f x).2.2 ↔ @ite Prop (K x (D i)) (Classical.propDecidable _)
        (i ∈ x.1.2) (i ∈ x.2.2) := by
    simp only [f, sw, mem_filter, mem_univ, true_and]
  have stable (x : P × P) : K (f x) = K x := by
    have he : link (f x) = link x := by
      funext i
      apply propext
      unfold link
      by_cases h : K x (L i) <;> simp [h1 x i, h2 x i, h, iff_comm]
    unfold K
    rw [he]
  have inv : Function.Involutive f := by
    intro x
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · ext i
      rw [h1, stable, h2, h1]
      split_ifs <;> rfl
    · ext i
      rw [h3, stable, h4, h3]
      split_ifs <;> rfl
    · ext i
      rw [h2, stable, h1, h2]
      split_ifs <;> rfl
    · ext i
      rw [h4, stable, h3, h4]
      split_ifs <;> rfl
  refine ⟨f, inv.injective, ?_⟩
  intro x mp mq up vp uq vq ux uy
  have kl : K x (L u) := fun _ h _ => h
  have kd : ¬K x (D u) := by
    obtain ⟨U, hU, hn, he⟩ := separate_sinks a b T (x.1.1 \ x.2.1) (x.2.2 \ x.1.2)
      u hu ux uy (mem_sdiff.mpr ⟨up,uq⟩) (mem_sdiff.mpr ⟨vq,vp⟩)
    intro h
    apply hn
    apply h U hU
    intro i hi hit
    apply he i hi
    by_cases hc : i ∈ x.1.1
    · exact Or.inl (mem_sdiff.mpr ⟨hc, fun h' => hit (iff_of_true hc h')⟩)
    · have hh : i ∈ x.2.1 := by
        by_contra hh
        exact hit (iff_of_false hc hh)
      exact Or.inr (mem_sdiff.mpr ⟨(mq i hi).mp hh, fun h' => hc ((mp i hi).mpr h')⟩)
  have matched (i : I) (hi : i ∈ T) :
      (i ∈ (f x).1.1 ↔ i ∈ (f x).1.2) ∧ (i ∈ (f x).2.1 ↔ i ∈ (f x).2.2) := by
    rw [h1, h3, h2, h4]
    by_cases h : link x i
    · have hh : K x (L i) ↔ K x (D i) :=
        ⟨fun hl U hU he => (he i hi h).mp (hl U hU he),
         fun hd U hU he => (he i hi h).mpr (hd U hU he)⟩
      by_cases hc : K x (D i) <;> simp [hh, hc, mp i hi, mq i hi]
    · have same : i ∈ x.1.1 ↔ i ∈ x.2.1 := by
        by_contra he
        exact h he
      simp [← mp i hi, ← mq i hi, same]
  refine ⟨fun i hi => (matched i hi).1, fun i hi => (matched i hi).2,
    ?_, ?_, ?_, ?_, (fun v => K x (.inl v)), (fun v => K x (.inr v)), h1 x, h2 x, h3 x, h4 x⟩
  · rw [h1, if_pos kl]
    exact uq
  · rw [h3, if_neg kd]
    exact vp
  · rw [h2, if_pos kl]
    exact up
  · rw [h4, if_neg kd]
    exact vq

private theorem swap_sum {I : Type} [Fintype I] [DecidableEq I]
    (z : I → ℝ) (P : I → Prop) (X Y X' Y' : Finset I)
    (hx : ∀ i, i ∈ X' ↔ if P i then i ∈ Y else i ∈ X)
    (hy : ∀ i, i ∈ Y' ↔ if P i then i ∈ X else i ∈ Y) :
    (∑ i ∈ X', z i) + (∑ i ∈ Y', z i) = (∑ i ∈ X, z i) + (∑ i ∈ Y, z i) := by
  have put (A : Finset I) : (∑ i ∈ A, z i) = ∑ i, if i ∈ A then z i else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [put X', put Y', put X, put Y, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hp : P i <;> simp [hx i, hy i, hp, add_comm]

private theorem small_count {I E R : Type} [Fintype I] [DecidableEq I] [DecidableEq E]
    [DecidableEq R] (M N : ℕ) (q : I → E) (r : E → R) (T A : Finset I)
    (hr : ∀ v, #{i | r (q i) = v} = N) (ha : ∀ v, #{i ∈ A | r (q i) = v} = M)
    (hsmall : M = 1 ∨ Set.InjOn q (↑T : Set I)) (e : E) :
    #{i ∈ T | q i = e ∧ i ∈ A} ≤ 1 := by
  rcases hsmall with h | h
  · have hle : #{i ∈ T | q i = e ∧ i ∈ A} ≤ M :=
      (availability q r M N hr A ha T e).2.1
    exact hle.trans_eq h
  · apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi, he, _⟩ := mem_filter.mp hi
    obtain ⟨hj, he', _⟩ := mem_filter.mp hj
    exact h hi hj (he.trans he'.symm)

private theorem two_bits (f : ℕ → ℝ) (a b c d : ℕ)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1)
    (h : a+b = c+d) : f a * f b = f c * f d := by
  rcases (show a = c ∧ b = d ∨ a = d ∧ b = c by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact mul_comm _ _

set_option maxHeartbeats 1200000 in
private theorem swap_weight {I E R : Type} [Fintype I] [DecidableEq I]
    [Fintype E] [DecidableEq E] [DecidableEq R]
    (M N : ℕ) (q : I → E) (r : E → R)
    (hr : ∀ v, #{i | r (q i) = v} = N)
    (T : Finset I) (z : I → ℝ) (x y : (Finset I × Finset I) × (Finset I × Finset I))
    (hsmall : M = 1 ∨ Set.InjOn q (↑T : Set I))
    (x1 : ∀ v, #{i ∈ x.1.1 | r (q i) = v} = M)
    (x2 : ∀ v, #{i ∈ x.2.1 | r (q i) = v} = M)
    (y1 : ∀ v, #{i ∈ y.1.1 | r (q i) = v} = M)
    (y2 : ∀ v, #{i ∈ y.2.1 | r (q i) = v} = M)
    (L D : I → Prop)
    (h1 : ∀ i, i ∈ y.1.1 ↔ if L i then i ∈ x.2.1 else i ∈ x.1.1)
    (h2 : ∀ i, i ∈ y.2.1 ↔ if L i then i ∈ x.1.1 else i ∈ x.2.1)
    (h3 : ∀ i, i ∈ y.1.2 ↔ if D i then i ∈ x.2.2 else i ∈ x.1.2)
    (h4 : ∀ i, i ∈ y.2.2 ↔ if D i then i ∈ x.1.2 else i ∈ x.2.2) :
    let W (p : Finset I × Finset I) := Real.exp ((∑ i ∈ p.1, z i) - ∑ i ∈ p.2, z i) *
      ∏ e, (N.choose M : ℝ) / ((N - #{i ∈ T | q i = e}).choose
        (M - #{i ∈ T | q i = e ∧ i ∈ p.1}) : ℝ)
    W y.1 * W y.2 = W x.1 * W x.2 := by
  intro W
  have hL := swap_sum z L _ _ _ _ h1 h2
  have hD := swap_sum z D _ _ _ _ h3 h4
  unfold W
  rw [mul_mul_mul_comm, mul_mul_mul_comm (Real.exp ((∑ i ∈ x.1.1, z i) - ∑ i ∈ x.1.2, z i)) _
      (Real.exp ((∑ i ∈ x.2.1, z i) - ∑ i ∈ x.2.2, z i)),
    ← Real.exp_add, ← Real.exp_add, ← prod_mul_distrib, ← prod_mul_distrib]
  congr 1
  · exact congrArg Real.exp (by linarith only [hL, hD])
  · apply prod_congr rfl
    intro e _
    let F (j : ℕ) := (N.choose M : ℝ) / ((N - #{i ∈ T | q i = e}).choose (M-j) : ℝ)
    refine two_bits F _ _ _ _
      (small_count M N q r T _ hr y1 hsmall e) (small_count M N q r T _ hr y2 hsmall e)
      (small_count M N q r T _ hr x1 hsmall e) (small_count M N q r T _ hr x2 hsmall e) ?_
    simp only [card_eq_sum_ones, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hp : L i <;> simp [h1 i, h2 i, hp, add_comm]

private theorem prior_empty {I E R : Type} [DecidableEq I] [DecidableEq E] [DecidableEq R]
    (M : ℕ) (q : I → E) (r : E → R) (T A : Finset I) (u : I) (hu : u ∉ T)
    (hsmall : M = 1 ∨ Set.InjOn q (↑(insert u T) : Set I))
    (hA : ∀ v, #{i ∈ A | r (q i) = v} = M) (h : u ∈ A) :
    ∀ i ∈ T, q i = q u → i ∉ A := by
  intro i hi he ha
  have eq : i = u := by
    rcases hsmall with hm | hinj
    · exact (card_eq_one_iff_existsUnique.mp ((hA (r (q u))).trans hm)).unique
        (mem_filter.mpr ⟨ha, congrArg r he⟩) (mem_filter.mpr ⟨h, rfl⟩)
    · exact hinj (mem_insert_of_mem hi) (mem_insert_self _ _) he
  exact hu (eq ▸ hi)


set_option maxHeartbeats 1000000 in
/-- With all old positions of this edge fixed, the two odds cancel in
each pair of terms in the product of the diagonal sums. -/
private theorem cancel_fixed {I E R : Type} [Fintype I] [DecidableEq I]
    [DecidableEq E] [DecidableEq R] (M N : ℕ) (q : I → E) (r : E → R)
    (hr : ∀ v, #{i | r (q i) = v} = N) (T : Finset I) (u : I) (hu : u ∉ T)
    (A B : Finset I) (ha : ∀ v, #{i ∈ A | r (q i) = v} = M)
    (hb : ∀ v, #{i ∈ B | r (q i) = v} = M)
    (hA : u ∉ A) (hB : u ∈ B)
    (he : A ∩ (T.filter fun i => q i = q u) = B ∩ (T.filter fun i => q i = q u))
    (x y : ℝ) :
    let d (S : Finset I) := M - #{i ∈ T | q i = q u ∧ i ∈ S}
    let c (S : Finset I) := N - #{i ∈ T | q i = q u} - d S
    x * y = (x * ((d A : ℝ) / (c A : ℝ))) * (y * ((c B : ℝ) / (d B : ℝ))) := by
  intro d c
  have eq (U : Finset I) : (T.filter fun i => q i = q u ∧ i ∈ U) =
      U ∩ (T.filter fun i => q i = q u) := by
    ext i
    simp only [mem_filter, mem_inter]
    tauto
  have hd : d B = d A := by dsimp only [d]; rw [eq B, eq A, he]
  have hc : c B = c A := by dsimp only [c]; rw [hd]
  have ht : #{i ∈ insert u T | q i = q u} = #{i ∈ T | q i = q u} + 1 := by
    simp [filter_insert, hu]
  have ca : 0 < c A := by
    have h : M - #{i ∈ insert u T | q i = q u ∧ i ∈ A} ≤
        N - #{i ∈ insert u T | q i = q u} :=
      (availability q r M N hr A ha (insert u T) (q u)).2.2
    have hcount : #{i ∈ insert u T | q i = q u ∧ i ∈ A} =
        #{i ∈ T | q i = q u ∧ i ∈ A} := by simp [filter_insert, hA]
    have hn : #{i ∈ insert u T | q i = q u} ≤ N :=
      (availability q r M N hr A ha (insert u T) (q u)).1
    dsimp only [c, d]
    omega
  have db : 0 < d B := by
    have h : #{i ∈ insert u T | q i = q u ∧ i ∈ B} ≤ M :=
      (availability q r M N hr B hb (insert u T) (q u)).2.1
    have hcount : #{i ∈ insert u T | q i = q u ∧ i ∈ B} =
        #{i ∈ T | q i = q u ∧ i ∈ B} + 1 := by simp [filter_insert, hB, hu]
    dsimp only [d]
    omega
  have cn : (c A : ℝ) ≠ 0 := by exact_mod_cast ca.ne'
  have dn : (d B : ℝ) ≠ 0 := by exact_mod_cast db.ne'
  rw [hc, ← hd]
  field_simp

set_option maxHeartbeats 2600000 in
private theorem sparse_minor {I E R S : Type} [Fintype I] [DecidableEq I]
    [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    (M N : ℕ) (q : I → E) (r : E → R) (s : E → S)
    (hr : ∀ v, #{i | r (q i) = v} = N)
    (T : Finset I) (u : I) (z : I → ℝ) (hu : u ∉ T)
    (hsmall : M = 1 ∨ Set.InjOn q (↑(insert u T) : Set I)) :
    let G := (univ : Finset (Finset I × Finset I)).filter fun p =>
      (∀ v, #{i ∈ p.1 | r (q i) = v} = M) ∧
      (∀ v, #{i ∈ p.2 | s (q i) = v} = M) ∧
      ∀ i ∈ T, (i ∈ p.1 ↔ i ∈ p.2)
    let W (p : Finset I × Finset I) := Real.exp ((∑ i ∈ p.1, z i) - ∑ i ∈ p.2, z i) *
      ∏ e, (N.choose M : ℝ) / ((N - #{i ∈ T | q i = e}).choose
        (M - #{i ∈ T | q i = e ∧ i ∈ p.1}) : ℝ)
    let d (p : Finset I × Finset I) := M - #{i ∈ T | q i = q u ∧ i ∈ p.1}
    let c (p : Finset I × Finset I) := N - #{i ∈ T | q i = q u} - d p
    let part (a b : Prop) := G.filter fun p => (u ∈ p.1 ↔ a) ∧ (u ∈ p.2 ↔ b)
    (∑ p ∈ part True False, W p) * (∑ p ∈ part False True, W p) ≤
      (∑ p ∈ part False False, W p * ((d p : ℝ) / (c p : ℝ))) *
      (∑ p ∈ part True True, W p * ((c p : ℝ) / (d p : ℝ))) := by
  intro G W d c part
  have mem_part (a b : Prop) (p) : p ∈ part a b ↔ p ∈ G ∧ (u ∈ p.1 ↔ a) ∧ (u ∈ p.2 ↔ b) :=
    mem_filter
  let A := part True False ×ˢ part False True
  let B := part False False ×ˢ part True True
  let a (i : I) := r (q i)
  let b (i : I) := s (q i)
  let row (X Y : Finset I) := univ.filter fun P : I → I =>
    Function.Involutive P ∧ (∀ i, a (P i) = a i) ∧ ∀ i, P i ∈ Y ↔ i ∈ X
  let col (X Y : Finset I) := univ.filter fun P : I → I =>
    Function.Involutive P ∧ (∀ i, b (P i) = b i) ∧ ∀ i, P i ∈ Y ↔ i ∈ X
  let lab (x : (Finset I × Finset I) × (Finset I × Finset I)) :=
    row x.1.1 x.2.1 ×ˢ col x.1.2 x.2.2
  let X (p) := W p * ((d p : ℝ) / (c p : ℝ))
  let Y (p) := W p * ((c p : ℝ) / (d p : ℝ))
  have wpos (p) : 0 ≤ W p := by
    unfold W
    exact mul_nonneg (Real.exp_pos _).le (prod_nonneg fun _ _ => by positivity)
  have labels (i j k l : Prop) (x) (hx : x ∈ part i j ×ˢ part k l) :
      (lab x).Nonempty := by
    obtain ⟨hp,hq⟩ := mem_product.mp hx
    obtain ⟨rp,cp,_⟩ := (mem_filter.mp (mem_filter.mp hp).1).2
    obtain ⟨rq,cq,_⟩ := (mem_filter.mp (mem_filter.mp hq).1).2
    exact (pair_choices a _ _ M rp rq).product (pair_choices b _ _ M cp cq)
  suffices h : (∑ x ∈ A, W x.1 * W x.2) ≤ ∑ x ∈ B, X x.1 * Y x.2 by
    dsimp only [A, B, X, Y] at h
    rw [sum_product, sum_product] at h
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
    exact h
  have xpos (p) : 0 ≤ X p := mul_nonneg (wpos p) (by positivity)
  have ypos (p) : 0 ≤ Y p := mul_nonneg (wpos p) (by positivity)
  refine labelled_injection A B lab (fun x => W x.1 * W x.2) (fun x => X x.1 * Y x.2)
    (fun x => mul_nonneg (xpos x.1) (ypos x.2)) (labels True False False True)
    (labels False False True True) ?_
  rintro ⟨P,Q⟩
  let l (i : I) : Finset I := {i, P i}
  let k (i : I) : Finset I := {i, Q i}
  obtain ⟨f, hf, flip⟩ := switch_pairs l k T u hu
  refine ⟨f, hf, ?_⟩
  intro x hx hj
  obtain ⟨hp,hq⟩ := mem_product.mp hx
  obtain ⟨gp, up, vp⟩ := (mem_part True False _).mp hp
  obtain ⟨gq, uq, vq⟩ := (mem_part False True _).mp hq
  obtain ⟨rp,cp,mp⟩ := (mem_filter.mp gp).2
  obtain ⟨rq,cq,mq⟩ := (mem_filter.mp gq).2
  obtain ⟨hp',hq'⟩ := mem_product.mp hj
  obtain ⟨pi,pa,pe⟩ := (mem_filter.mp hp').2
  obtain ⟨qi,qb,qe⟩ := (mem_filter.mp hq').2
  have qe' (i) : Q i ∈ x.1.2 ↔ i ∈ x.2.2 := by
    have hQ : Q (Q i) = i := qi i
    simpa only [hQ] using (qe (Q i)).symm
  obtain ⟨m1,m2,p1,p2,q1,q2,L,D,h1,h2,h3,h4⟩ := flip x mp mq
    (up.mpr trivial) vp.mp uq.mp (vq.mpr trivial)
    (exclusive_unique P _ _ pe) (exclusive_unique Q _ _ qe')
  have hl (i) : l (P i) = l i := by
    have hP : P (P i) = i := pi i
    dsimp only [l]
    rw [hP]
    ext j
    simp [or_comm]
  have hk (i) : k (Q i) = k i := by
    have hQ : Q (Q i) = i := qi i
    dsimp only [k]
    rw [hQ]
    ext j
    simp [or_comm]
  obtain ⟨r1,r2,pr,cr⟩ := transport_pairs a _ _ _ _ P (fun i => L (l i)) pi pa pe
    (fun i => by rw [hl]) h1 h2
  obtain ⟨s1,s2,pc,cc⟩ := transport_pairs b _ _ _ _ Q (fun i => D (k i)) qi qb qe
    (fun i => by rw [hk]) h3 h4
  have ry (v) : #{i ∈ (f x).1.1 | a i = v} = M := (r1 v).trans (rp v)
  have rz (v) : #{i ∈ (f x).2.1 | a i = v} = M := (r2 v).trans (rq v)
  refine ⟨mem_product.mpr ⟨?_,?_⟩, mem_product.mpr ⟨pr,pc⟩, ?_, ?_⟩
  · exact (mem_part False False _).mpr ⟨mem_filter.mpr ⟨mem_univ _, ry, fun v => (s1 v).trans (cp v), m1⟩,
      iff_false_intro p1, iff_false_intro p2⟩
  · exact (mem_part True True _).mpr ⟨mem_filter.mpr ⟨mem_univ _, rz, fun v => (s2 v).trans (cq v), m2⟩,
      iff_true_intro q1, iff_true_intro q2⟩
  · dsimp only [lab]
    rw [card_product, card_product]
    exact Nat.mul_le_mul cr cc
  · have small : M = 1 ∨ Set.InjOn q (↑T : Set I) := by
      rcases hsmall with h | h
      · exact Or.inl h
      · exact Or.inr fun _ hi _ hj => h (mem_insert_of_mem hi) (mem_insert_of_mem hj)
    have same := swap_weight M N q r hr T z x (f x) small rp rq ry rz
      (fun i => L (l i)) (fun i => D (k i)) h1 h2 h3 h4
    have hA := prior_empty M q r T _ u hu hsmall rp (up.mpr trivial)
    have hB := prior_empty M q s T _ u hu hsmall cq (vq.mpr trivial)
    have he : (f x).1.1 ∩ (T.filter fun i => q i = q u) =
        (f x).2.1 ∩ (T.filter fun i => q i = q u) := by
      ext i
      by_cases hi : i ∈ T
      · by_cases hq : q i = q u
        · have hn := hA i hi hq
          have hn' : i ∉ x.2.1 := fun h => hB i hi hq ((mq i hi).mp h)
          simp [h1 i, h2 i, hn, hn']
        · simp [hq]
      · simp [hi]
    exact same.symm.trans (cancel_fixed M N q r hr T u hu (f x).1.1 (f x).2.1
      ry rz p1 q1 he (W (f x).1) (W (f x).2))

/-! Fill in rounds. While a fibre is unfinished, every other fibre
has at most one position more than it. -/

set_option maxHeartbeats 1000000 in
private theorem fill_in_rounds {I E : Type} [Fintype I] [DecidableEq I] [DecidableEq E]
    (q : I → E) (P : Finset I → Prop) (base : P ∅)
    (step : ∀ T : Finset I, ∀ u : I, u ∉ T →
      (Set.InjOn q (↑(insert u T) : Set I) ∨
        (0 < #{i ∈ T | q i = q u} ∧
         (∀ e, #{i ∈ T | q i = e} ≤ #{i ∈ T | q i = q u} + 1) ∧
         (∀ j, j ∉ T → #{i ∈ T | q i = q u} ≤ #{i ∈ T | q i = q j}))) →
      P T → P (insert u T)) :
    P univ := by
  let n (U : Finset I) (e : E) := #{i ∈ U | q i = e}
  let level (U : Finset I) := ∀ j, j ∉ U → ∀ e, n U e ≤ n U (q j) + 1
  suffices h : ∀ m : ℕ, ∀ U : Finset I, U.card ≤ m → level U → P U by
    exact h _ univ le_rfl (fun j hj => (hj (mem_univ j)).elim)
  intro m
  induction m with
  | zero =>
    intro U h _
    have he : U = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    exact he.symm ▸ base
  | succ m ih =>
    intro U hsize hlevel
    rcases U.eq_empty_or_nonempty with he | hU
    · exact he.symm ▸ base
    obtain ⟨u, hu, hmax⟩ := U.exists_max_image (fun i => n U (q i)) hU
    let T := U.erase u
    have ht : u ∉ T := notMem_erase _ _
    have eq : insert u T = U := insert_erase hu
    have hcount : n U (q u) = n T (q u) + 1 := by
      have ins : n (insert u T) (q u) = n T (q u) + 1 := by
        simp [n, filter_insert, ht]
      rw [eq] at ins
      exact ins
    have high (e : E) : n U e ≤ n T (q u) + 1 := by
      rw [← hcount]
      by_cases hv : ∃ i ∈ U, q i = e
      · obtain ⟨i,hi,rfl⟩ := hv
        exact hmax i hi
      · have emp : (U.filter fun i => q i = e) = ∅ :=
          filter_eq_empty_iff.mpr fun ⦃i⦄ hi he => hv ⟨i,hi,he⟩
        simp [n, emp]
    have upper (e : E) : n T e ≤ n T (q u) + 1 :=
      (show n T e ≤ n U e from card_le_card
        (filter_subset_filter _ (erase_subset u U))).trans (high e)
    have lower (j : I) (hj : j ∉ T) : n T (q u) ≤ n T (q j) := by
      by_cases he : q u = q j
      · rw [he]
      have ho : j ∉ U := fun h => hj (mem_erase.mpr ⟨fun eq => he (congrArg q eq.symm), h⟩)
      have same : n T (q j) = n U (q j) := by
        have hu' : u ∉ U.filter (fun i => q i = q j) := fun h => he (mem_filter.mp h).2
        dsimp only [n, T]
        rw [filter_erase, erase_eq_of_notMem hu']
      rw [same]
      have hs := hlevel j ho (q u)
      omega
    have prior : level T := fun j hj e =>
      (upper e).trans (Nat.add_le_add_right (lower j hj) 1)
    have prev : P T := ih T (by
      have hc : T.card + 1 = U.card := card_erase_add_one hu
      omega) prior
    rw [← eq]
    refine step T u ht ?_ prev
    by_cases ht₀ : 0 < n T (q u)
    · exact Or.inr ⟨ht₀, upper, lower⟩
    · left
      rw [eq]
      intro i hi j hj he
      have hs : #{v ∈ U | q v = q j} ≤ 1 := (high (q j)).trans (by omega)
      exact card_le_one.mp hs i (mem_filter.mpr ⟨hi,he⟩) j (mem_filter.mpr ⟨hj,rfl⟩)

/-! The determinant after forgetting a bit. -/

/-- Two diagonal comparisons and two cross comparisons control the
determinant of the sum. All arguments are allowed to vanish. -/
private theorem merge_minors (a b c d e f g k : ℝ)
    (ha : 0 ≤ a) (_hb : 0 ≤ b) (_hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g) (hk : 0 ≤ k)
    (h0 : b*c ≤ a*d) (h1 : f*g ≤ e*k)
    (h2 : b*g ≤ d*e) (h3 : c*f ≤ d*e) :
    (b+f)*(c+g) ≤ (a+e)*(d+k) := by
  have cross : b*g+c*f ≤ a*k+d*e := by
    rcases (mul_nonneg hd he).eq_or_lt with h | h
    · exact (add_le_add (h2.trans_eq h.symm) h3).trans
        (add_le_add (mul_nonneg ha hk) le_rfl)
    have hm : b*c*(f*g) ≤ a*d*(e*k) := mul_le_mul h0 h1 (mul_nonneg hf hg) (mul_nonneg ha hd)
    have hq := mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h3)
    apply (mul_le_mul_iff_right₀ h).mp
    apply sub_nonneg.mp
    calc
      0 ≤ (d*e-b*g)*(d*e-c*f) + (a*d*(e*k)-b*c*(f*g)) :=
        add_nonneg hq (sub_nonneg.mpr hm)
      _ = d*e*(a*k+d*e) - d*e*(b*g+c*f) := by ring
  calc
    (b+f)*(c+g) = b*c + f*g + (b*g+c*f) := by ring
    _ ≤ a*d + e*k + (a*k+d*e) := add_le_add (add_le_add h0 h1) cross
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
private theorem split_pin {I P : Type} [DecidableEq I]
    (sel : P → Finset I) (A : Finset P) (W : P → ℝ)
    (F Z : Finset I) (v : I) (hv : v ∉ F) :
    (∑ p ∈ A with sel p ∩ F = Z ∩ F, W p) =
      (∑ p ∈ A with sel p ∩ insert v F = (Z.erase v) ∩ insert v F, W p) +
      (∑ p ∈ A with sel p ∩ insert v F = (insert v Z) ∩ insert v F, W p) := by
  have restriction (U V : Finset I) :
      U ∩ insert v F = V ∩ insert v F ↔
        U ∩ F = V ∩ F ∧ (v ∈ U ↔ v ∈ V) := by
    constructor
    · intro he
      constructor
      · ext i
        have hi : i ∈ U ∩ insert v F ↔ i ∈ V ∩ insert v F := by rw [he]
        by_cases h : i ∈ F
        · simpa [h] using hi
        · simp [h]
      · have hi : v ∈ U ∩ insert v F ↔ v ∈ V ∩ insert v F := by rw [he]
        simpa using hi
    · rintro ⟨he,hv'⟩
      ext i
      by_cases hi : i = v
      · subst i
        simpa using hv'
      · have h : i ∈ U ∩ F ↔ i ∈ V ∩ F := by rw [he]
        simpa [hi] using h
  have absent : Z.erase v ∩ F = Z ∩ F := by
    ext i
    by_cases hi : i = v <;> simp [hi, hv]
  have present : insert v Z ∩ F = Z ∩ F := by
    ext i
    by_cases hi : i = v <;> simp [hi, hv]
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  simp only [restriction, absent, present]
  by_cases hi : v ∈ sel p <;> simp [hi]

set_option maxHeartbeats 1200000 in
private theorem forget_pins {I P : Type} [DecidableEq I]
    (sel : P → Finset I) (D : Finset I) (A B C E : Finset P)
    (X U V Y : P → ℝ) (hx : ∀ p, 0 ≤ X p) (hu : ∀ p, 0 ≤ U p)
    (hv : ∀ p, 0 ≤ V p) (hy : ∀ p, 0 ≤ Y p) :
    let mass (G : Finset P) (W : P → ℝ) (F Z : Finset I) :=
      ∑ p ∈ G with sel p ∩ F = Z ∩ F, W p
    let minor (F Z : Finset I) :=
      mass B U F Z * mass C V F Z ≤ mass A X F Z * mass E Y F Z
    (∀ Z, minor D Z) →
    (∀ F ⊆ D, ∀ (Z : Finset I) (v : I), v ∈ D → v ∉ F →
      let L := insert v F
      let Z₀ := Z.erase v
      let Z₁ := insert v Z
      (mass B U L Z₀ * mass C V L Z₁ ≤ mass E Y L Z₀ * mass A X L Z₁) ∧
      (mass C V L Z₀ * mass B U L Z₁ ≤ mass E Y L Z₀ * mass A X L Z₁)) →
    (∑ p ∈ B, U p) * (∑ p ∈ C, V p) ≤ (∑ p ∈ A, X p) * ∑ p ∈ E, Y p := by
  intro mass minor last cross
  have induction_step (n : ℕ) : ∀ F ⊆ D, D.card ≤ n + F.card → ∀ Z, minor F Z := by
    induction n with
    | zero =>
      intro F hF h Z
      have e := eq_of_subset_of_card_le hF (by simpa using h)
      rw [e]
      exact last Z
    | succ n ih =>
      intro F hF h Z
      by_cases hsub : D ⊆ F
      · rw [Subset.antisymm hF hsub]
        exact last Z
      obtain ⟨v,hv'⟩ := sdiff_nonempty.mpr hsub
      obtain ⟨hd,ho⟩ := mem_sdiff.mp hv'
      have hs : D.card ≤ n + (insert v F).card := by
        rw [card_insert_of_notMem ho]
        omega
      have h₀ := ih _ (insert_subset hd hF) hs (Z.erase v)
      have h₁ := ih _ (insert_subset hd hF) hs (insert v Z)
      obtain ⟨h₂,h₃⟩ := cross F hF Z v hd ho
      dsimp only [minor, mass]
      rw [split_pin sel B U F Z v ho, split_pin sel C V F Z v ho,
          split_pin sel A X F Z v ho, split_pin sel E Y F Z v ho]
      exact merge_minors _ _ _ _ _ _ _ _
        (sum_nonneg fun p _ => hx p) (sum_nonneg fun p _ => hu p)
        (sum_nonneg fun p _ => hv p) (sum_nonneg fun p _ => hy p)
        (sum_nonneg fun p _ => hx p) (sum_nonneg fun p _ => hu p)
        (sum_nonneg fun p _ => hv p) (sum_nonneg fun p _ => hy p)
        h₀ h₁ h₂ h₃
  simpa [minor, mass] using induction_step D.card ∅ (empty_subset _) (by simp) ∅

set_option maxHeartbeats 1900000 in
private theorem local_minor {I E R S : Type} [Fintype I] [DecidableEq I]
    [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    (M N : ℕ) (hm : 0 < M) (hMN : 2*M < N) (pinTest : 2 ≤ M → H1)
    (adjTest : 2 ≤ M → H2) (q : I → E) (r : E → R) (s : E → S)
    (hr : ∀ v, #{i | r (q i) = v} = N) (hs : ∀ v, #{i | s (q i) = v} = N)
    (sr : ∀ v, #{e | r e = v} ≤ 3) (ss : ∀ v, #{e | s e = v} ≤ 3)
    (simple : Function.Injective (fun e => (r e, s e)))
    (T : Finset I) (u : I) (z : I → ℝ) (hu : u ∉ T)
    (order : Set.InjOn q (↑(insert u T) : Set I) ∨
        (0 < #{i ∈ T | q i = q u} ∧
         (∀ e, #{i ∈ T | q i = e} ≤ #{i ∈ T | q i = q u} + 1) ∧
         (∀ j, j ∉ T → #{i ∈ T | q i = q u} ≤ #{i ∈ T | q i = q j}))) :
    let G := (univ : Finset (Finset I × Finset I)).filter fun p =>
      (∀ v, #{i ∈ p.1 | r (q i) = v} = M) ∧
      (∀ v, #{i ∈ p.2 | s (q i) = v} = M) ∧
      ∀ i ∈ T, (i ∈ p.1 ↔ i ∈ p.2)
    let W (p : Finset I × Finset I) := Real.exp ((∑ i ∈ p.1, z i) - ∑ i ∈ p.2, z i) *
      ∏ e, (N.choose M : ℝ) / ((N - #{i ∈ T | q i = e}).choose
        (M - #{i ∈ T | q i = e ∧ i ∈ p.1}) : ℝ)
    let d (p : Finset I × Finset I) := M - #{i ∈ T | q i = q u ∧ i ∈ p.1}
    let c (p : Finset I × Finset I) := N - #{i ∈ T | q i = q u} - d p
    let part (a b : Prop) := G.filter fun p => (u ∈ p.1 ↔ a) ∧ (u ∈ p.2 ↔ b)
    (∑ p ∈ part True False, W p) * (∑ p ∈ part False True, W p) ≤
      (∑ p ∈ part False False, W p * ((d p : ℝ) / (c p : ℝ))) *
      (∑ p ∈ part True True, W p * ((c p : ℝ) / (d p : ℝ))) := by
  by_cases h : 2 ≤ M
  · rcases order with hq | ⟨ht,hi,lo⟩
    · exact sparse_minor M N q r s hr T u z hu (Or.inr hq)
    have fixed := pinTest h M N h hMN I E R S q r s hr hs sr ss simple T u z hu ht hi lo
    have adjacent := adjTest h M N h hMN I E R S q r s hr hs sr ss simple T u z hu ht hi lo
    intro G W d c part
    have mem_part (a b : Prop) (p) : p ∈ part a b ↔ p ∈ G ∧ (u ∈ p.1 ↔ a) ∧ (u ∈ p.2 ↔ b) :=
      mem_filter
    let D := T.filter fun i => q i = q u
    let X (p) := W p * ((d p : ℝ) / (c p : ℝ))
    let Y (p) := W p * ((c p : ℝ) / (d p : ℝ))
    have hw (p) : 0 ≤ W p := by
      dsimp only [W]
      exact mul_nonneg (Real.exp_pos _).le (prod_nonneg fun _ _ => by positivity)
    have hx (p) : 0 ≤ X p := mul_nonneg (hw p) (by positivity)
    have hy (p) : 0 ≤ Y p := mul_nonneg (hw p) (by positivity)
    refine forget_pins Prod.fst D (part False False) (part True False) (part False True)
      (part True True) X W W Y hx hw hw hy ?_ ?_
    · intro Z
      refine (fixed Z).trans_eq ?_
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
      apply sum_congr rfl
      intro p hp
      apply sum_congr rfl
      intro x hxx
      obtain ⟨hp',ep⟩ := mem_filter.mp hp
      obtain ⟨hx',ex⟩ := mem_filter.mp hxx
      obtain ⟨pg,pu,_⟩ := (mem_part False False _).mp hp'
      obtain ⟨xg,xu,_⟩ := (mem_part True True _).mp hx'
      exact cancel_fixed M N q r hr T u hu p.1 x.1 (mem_filter.mp pg).2.1
        (mem_filter.mp xg).2.1 pu.mp (xu.mpr trivial) (ep.trans ex.symm) (W p) (W x)
    · intro F hf Z v hv hF
      exact ⟨adjacent F hf Z v hv hF True False (fun he => he.mp trivial),
        adjacent F hf Z v hv hF False True (fun he => he.mpr trivial)⟩
  · exact sparse_minor M N q r s hr T u z hu (Or.inl (by omega))

private theorem tilt_one {I : Type} [DecidableEq I] (A : Finset I) (z : I → ℝ)
    (u : I) (t : ℝ) :
    (∑ i ∈ A, (z i + if i = u then t else 0)) =
      (∑ i ∈ A, z i) + if u ∈ A then t else 0 := by
  rw [sum_add_distrib]
  simp

set_option maxHeartbeats 1600000 in
private theorem contraction_rule {I E R S : Type} [Fintype I] [DecidableEq I]
    [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    (M N : ℕ) (hm : 0 < M) (hmn : M ≤ N) (q : I → E) (r : E → R) (s : E → S)
    (hr : ∀ v, #{i | r (q i) = v} = N) (hs : ∀ v, #{i | s (q i) = v} = N) :
    let G (T : Finset I) := (univ : Finset (Finset I × Finset I)).filter fun p =>
      (∀ v, #{i ∈ p.1 | r (q i) = v} = M) ∧
      (∀ v, #{i ∈ p.2 | s (q i) = v} = M) ∧
      ∀ i ∈ T, (i ∈ p.1 ↔ i ∈ p.2)
    let W (T : Finset I) (z : I → ℝ) (p : Finset I × Finset I) :=
      Real.exp ((∑ i ∈ p.1, z i) - ∑ i ∈ p.2, z i) *
      ∏ e, (N.choose M : ℝ) / ((N - #{i ∈ T | q i = e}).choose
        (M - #{i ∈ T | q i = e ∧ i ∈ p.1}) : ℝ)
    let Bound (T : Finset I) := ∀ z, (N.choose M : ℝ) ^ (Fintype.card R + Fintype.card S) ≤
      ∑ p ∈ G T, W T z p
    Bound ∅ ∧ ∀ (T : Finset I) (u : I), u ∉ T → Bound T →
      (∀ z : I → ℝ,
        let d (p : Finset I × Finset I) := M - #{i ∈ T | q i = q u ∧ i ∈ p.1}
        let c (p : Finset I × Finset I) := N - #{i ∈ T | q i = q u} - d p
        let part (a b : Prop) := (G T).filter fun p => (u ∈ p.1 ↔ a) ∧ (u ∈ p.2 ↔ b)
        (∑ p ∈ part True False, W T z p) * (∑ p ∈ part False True, W T z p) ≤
          (∑ p ∈ part False False, W T z p * ((d p : ℝ) / (c p : ℝ))) *
          (∑ p ∈ part True True, W T z p * ((c p : ℝ) / (d p : ℝ)))) →
      Bound (insert u T) := by
  intro G W Bound
  constructor
  · intro z
    have hc : (N.choose M : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hmn).ne'
    simpa [G, W, hc] using initial_pair M N hm hmn
      (fun i => r (q i)) (fun i => s (q i)) hr hs z
  · intro T u hu ih minor z
    let d (p : Finset I × Finset I) := M - #{i ∈ T | q i = q u ∧ i ∈ p.1}
    let c (p : Finset I × Finset I) := N - #{i ∈ T | q i = q u} - d p
    let X (p : Finset I × Finset I) := (d p : ℝ) / c p
    let Y (p : Finset I × Finset I) := (c p : ℝ) / d p
    let a (p : Finset I × Finset I) := u ∈ p.1
    let b (p : Finset I × Finset I) := u ∈ p.2
    let _ : DecidablePred a := fun p => inferInstanceAs (Decidable (u ∈ p.1))
    let _ : DecidablePred b := fun p => inferInstanceAs (Decidable (u ∈ p.2))
    let K := (N.choose M : ℝ) ^ (Fintype.card R + Fintype.card S)
    have hW (p) : 0 ≤ W T z p := by
      dsimp only [W]
      exact mul_nonneg (Real.exp_pos _).le (prod_nonneg fun _ _ => by positivity)
    have htilt (t : ℝ) : K ≤ ∑ p ∈ G T, W T z p *
        Real.exp ((if a p then t else 0) - if b p then t else 0) := by
      refine (ih (fun i => z i + if i = u then t else 0)).trans_eq ?_
      apply sum_congr rfl
      intro p _
      dsimp only [W, a, b]
      rw [tilt_one, tilt_one, mul_right_comm, ← Real.exp_add]
      congr 2
      ring
    have sub := join_one (G T) a b (W T z) X Y K hW
      (fun p => by dsimp only [X]; positivity) (fun p => by dsimp only [Y]; positivity)
      (minor z) htilt
    have he : (G T).filter (fun p => a p ↔ b p) = G (insert u T) := by
      ext p
      simp only [G, a, b, mem_filter, mem_univ, true_and, forall_mem_insert]
      tauto
    refine sub.trans_eq (sum_congr he ?_)
    intro p hp
    have ha := (mem_filter.mp hp).2.1
    dsimp only [W, X, Y, a, d, c]
    rw [mul_assoc]
    exact congrArg (fun w : ℝ => Real.exp ((∑ i ∈ p.1, z i) - ∑ i ∈ p.2, z i) * w)
      (update_weight q r M N hr p.1 ha T u hu).symm

set_option maxHeartbeats 1200000 in
/-- Contract any set containing at most one position on each edge.
This bound allows arbitrary degrees, multiple edges and all positive
sample sizes up to N. It uses neither of the proposed local tests. -/
theorem first_pass {I E R S : Type} [Fintype I] [DecidableEq I]
    [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    (M N : ℕ) (hm : 0 < M) (hmn : M ≤ N) (q : I → E) (r : E → R) (s : E → S)
    (hr : ∀ v, #{i | r (q i) = v} = N) (hs : ∀ v, #{i | s (q i) = v} = N)
    (U : Finset I) (hinj : Set.InjOn q (↑U : Set I)) :
    let G (T : Finset I) := (univ : Finset (Finset I × Finset I)).filter fun p =>
      (∀ v, #{i ∈ p.1 | r (q i) = v} = M) ∧
      (∀ v, #{i ∈ p.2 | s (q i) = v} = M) ∧
      ∀ i ∈ T, (i ∈ p.1 ↔ i ∈ p.2)
    let W (T : Finset I) (z : I → ℝ) (p : Finset I × Finset I) :=
      Real.exp ((∑ i ∈ p.1, z i) - ∑ i ∈ p.2, z i) *
      ∏ e, (N.choose M : ℝ) / ((N - #{i ∈ T | q i = e}).choose
        (M - #{i ∈ T | q i = e ∧ i ∈ p.1}) : ℝ)
    ∀ z, (N.choose M : ℝ) ^ (Fintype.card R + Fintype.card S) ≤
      ∑ p ∈ G U, W U z p := by
  intro G W
  obtain ⟨base, step⟩ := contraction_rule M N hm hmn q r s hr hs
  revert hinj
  induction U using Finset.induction_on with
  | empty => exact fun _ => base
  | insert u T hu ih =>
    intro hinj
    have hsub : Set.InjOn q (↑T : Set I) :=
      fun _ hi _ hj => hinj (mem_insert_of_mem hi) (mem_insert_of_mem hj)
    exact step T u hu (ih hsub) (fun z => sparse_minor M N q r s hr T u z hu (Or.inr hinj))

set_option maxHeartbeats 1600000 in
private theorem match_all {I E R S : Type} [Fintype I] [DecidableEq I]
    [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    (M N : ℕ) (hm : 0 < M) (hMN : 2*M < N) (pinTest : 2 ≤ M → H1)
    (adjTest : 2 ≤ M → H2) (q : I → E) (r : E → R) (s : E → S)
    (hr : ∀ v, #{i | r (q i) = v} = N) (hs : ∀ v, #{i | s (q i) = v} = N)
    (sr : ∀ v, #{e | r e = v} ≤ 3) (ss : ∀ v, #{e | s e = v} ≤ 3)
    (simple : Function.Injective (fun e => (r e, s e))) :
    let G (T : Finset I) := (univ : Finset (Finset I × Finset I)).filter fun p =>
      (∀ v, #{i ∈ p.1 | r (q i) = v} = M) ∧
      (∀ v, #{i ∈ p.2 | s (q i) = v} = M) ∧
      ∀ i ∈ T, (i ∈ p.1 ↔ i ∈ p.2)
    let W (T : Finset I) (z : I → ℝ) (p : Finset I × Finset I) :=
      Real.exp ((∑ i ∈ p.1, z i) - ∑ i ∈ p.2, z i) *
      ∏ e, (N.choose M : ℝ) / ((N - #{i ∈ T | q i = e}).choose
        (M - #{i ∈ T | q i = e ∧ i ∈ p.1}) : ℝ)
    ∀ z, (N.choose M : ℝ) ^ (Fintype.card R + Fintype.card S) ≤
      ∑ p ∈ G univ, W univ z p := by
  intro G W
  obtain ⟨base, step⟩ := contraction_rule M N hm (by omega) q r s hr hs
  refine fill_in_rounds q (fun T => ∀ z, (N.choose M : ℝ) ^ (Fintype.card R + Fintype.card S) ≤
    ∑ p ∈ G T, W T z p) base ?_
  intro T u hu order ih
  exact step T u hu ih
    (fun z => local_minor M N hm hMN pinTest adjTest q r s hr hs sr ss simple T u z hu order)

/-! Sum over the labelled realizations of each count vector. -/

set_option maxHeartbeats 1000000 in
private theorem close_slots {I E R S : Type} [Fintype I] [DecidableEq I]
    [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    (M N : ℕ) (hm : 0 < M) (hMN : 2*M < N) (pinTest : 2 ≤ M → H1)
    (adjTest : 2 ≤ M → H2) (q : I → E) (r : E → R) (s : E → S)
    (hr : ∀ v, #{i | r (q i) = v} = N) (hs : ∀ v, #{i | s (q i) = v} = N)
    (sr : ∀ v, #{e | r e = v} ≤ 3) (ss : ∀ v, #{e | s e = v} ≤ 3)
    (simple : Function.Injective (fun e => (r e, s e))) :
    (N.choose M : ℝ) ^ (Fintype.card R + Fintype.card S) ≤
      ∑ A ∈ (univ : Finset (Finset I)) with
        ((∀ v, #{i ∈ A | r (q i) = v} = M) ∧ (∀ v, #{i ∈ A | s (q i) = v} = M)),
        ∏ e, (N.choose M : ℝ) / ((N - #{i | q i = e}).choose
          (M - #{i ∈ A | q i = e}) : ℝ) := by
  have hclosed := match_all M N hm hMN pinTest adjTest q r s hr hs sr ss simple
    (fun _ => 0)
  let G := (univ : Finset (Finset I × Finset I)).filter fun p =>
    (∀ v, #{i ∈ p.1 | r (q i) = v} = M) ∧
    (∀ v, #{i ∈ p.2 | s (q i) = v} = M) ∧
    ∀ i ∈ (univ : Finset I), (i ∈ p.1 ↔ i ∈ p.2)
  have same (p) (hp : p ∈ G) : p.1 = p.2 :=
    Finset.ext fun i => (mem_filter.mp hp).2.2.2 i (mem_univ _)
  refine hclosed.trans_eq (sum_bij (fun (p : Finset I × Finset I) _ => p.1) ?_ ?_ ?_ ?_)
  · intro p hp
    refine mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.1, ?_⟩
    rw [same p hp]
    exact (mem_filter.mp hp).2.2.1
  · intro p hp p' hp' h
    exact Prod.ext h ((same p hp).symm.trans (h.trans (same p' hp')))
  · intro A ha
    exact ⟨(A,A), mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.1,
      (mem_filter.mp ha).2.2, fun _ _ => Iff.rfl⟩, rfl⟩
  · intro p _
    have he (e : E) :
        (univ.filter fun i => q i = e ∧ i ∈ p.1) = p.1.filter fun i => q i = e := by
      ext i; simp [and_comm]
    simp [he]

set_option maxHeartbeats 1000000 in
private theorem count_covers {I E Ω : Type} [Fintype I] [DecidableEq I]
    [Fintype E] [DecidableEq E] [Fintype Ω] (q : I → E) (b : E → ℕ)
    (hb : ∀ e, #{i | q i = e} = b e) (g : Ω → E → ℕ) (L : Finset (Finset I))
    (hc : ∀ A ∈ L, ∃ j, ∀ e, g j e = #{i ∈ A | q i = e}) (M N : ℕ) :
    (∑ A ∈ L, ∏ e, (N.choose M : ℝ) /
      ((N - #{i | q i = e}).choose (M - #{i ∈ A | q i = e}) : ℝ)) ≤
    ∑ j, ∏ e, (N.choose M : ℝ) * ((b e).choose (g j e) : ℝ) /
      ((N - b e).choose (M - g j e) : ℝ) := by
  let W (A : Finset I) := ∏ e, (N.choose M : ℝ) /
    ((N - #{i | q i = e}).choose (M - #{i ∈ A | q i = e}) : ℝ)
  let ok (j : Ω) (A : Finset I) := ∀ e, #{i ∈ A | q i = e} = g j e
  have wpos (A) : 0 ≤ W A := prod_nonneg fun _ _ => by positivity
  have pos (j) (A) : 0 ≤ if ok j A then W A else 0 := by
    split_ifs
    · exact wpos _
    · exact le_rfl
  calc
    _ ≤ ∑ A ∈ L, ∑ j, if ok j A then W A else 0 := by
      apply sum_le_sum
      intro A ha
      obtain ⟨j,hj⟩ := hc A ha
      have ho : ok j A := fun e => (hj e).symm
      simpa only [if_pos ho] using single_le_sum (f := fun i => if ok i A then W A else 0)
        (fun i _ => pos i A) (mem_univ j)
    _ ≤ ∑ A : Finset I, ∑ j, if ok j A then W A else 0 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sum_nonneg fun i _ => pos i _
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      let f (e : E) (_ : Finset I) := (N.choose M : ℝ) /
        ((N - b e).choose (M - g j e) : ℝ)
      rw [← sum_filter]
      refine Eq.trans ?_ ((split_choices q (g j) f).trans ?_)
      · apply sum_congr rfl
        intro A hA
        have ho : ∀ e, #{i ∈ A | q i = e} = g j e := (mem_filter.mp hA).2
        dsimp only [f, W]
        simp_rw [hb, ho]
      · apply prod_congr rfl
        intro e _
        dsimp only [f]
        rw [sum_const, card_powersetCard, hb, nsmul_eq_mul]
        ring

private theorem slot_count {E : Type} [Fintype E] [DecidableEq E] (b : E → ℕ) (e : E) :
    #{i : (Σ a : E, Fin (b a)) | i.1 = e} = b e := by
  rw [card_eq_sum_ones, sum_filter, Fintype.sum_sigma, sum_eq_single e]
  · simp
  · intro j _ h
    simp [h]
  · simp

private theorem count_vertex {I E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    (q : I → E) (r : E → V) (A : Finset I) (v : V) :
    (∑ e : {e // r e = v}, #{i ∈ A | q i = e.val}) = #{i ∈ A | r (q i) = v} := by
  let B := univ.filter fun e => r e = v
  have hB (e : E) : e ∈ B ↔ r e = v := by simp [B]
  calc
    _ = ∑ e ∈ B, #{i ∈ A | q i = e} := by
      symm
      exact Finset.sum_subtype B hB (fun e => #{i ∈ A | q i = e})
    _ = _ := by
      rw [sum_card_fiberwise_eq_card_filter]
      exact congrArg Finset.card (Finset.filter_congr fun i _ => hB (q i))

set_option maxHeartbeats 1000000 in
private theorem count_bound {E R S Ω : Type} [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S] [Fintype Ω]
    (M N : ℕ) (hm : 0 < M) (hMN : 2*M < N) (pinTest : 2 ≤ M → H1)
    (adjTest : 2 ≤ M → H2) (b : E → ℕ) (r : E → R) (s : E → S)
    (hr : ∀ v, (∑ e : {e // r e = v}, b e.val) = N)
    (hs : ∀ v, (∑ e : {e // s e = v}, b e.val) = N)
    (sr : ∀ v, #{e | r e = v} ≤ 3) (ss : ∀ v, #{e | s e = v} ≤ 3)
    (simple : Function.Injective (fun e => (r e, s e))) (g : Ω → E → ℕ)
    (hc : ∀ z : E → ℕ, (∀ v, (∑ e : {e // r e = v}, z e.val) = M) →
      (∀ v, (∑ e : {e // s e = v}, z e.val) = M) →
      (∀ e, z e ≤ b e) → ∃ j, ∀ e, g j e = z e) :
    (N.choose M : ℚ) ^ (Fintype.card R + Fintype.card S) ≤
      ∑ j, ∏ e, (N.choose M : ℚ) * ((b e).choose (g j e) : ℚ) /
        ((N - b e).choose (M - g j e) : ℚ) := by
  let I := Σ e : E, Fin (b e)
  let q : I → E := fun i => i.1
  have hb (e) : #{i | q i = e} = b e := slot_count b e
  have hrow (v) : #{i | r (q i) = v} = N := by
    rw [← count_vertex q r univ]
    simpa only [hb] using hr v
  have hcol (v) : #{i | s (q i) = v} = N := by
    rw [← count_vertex q s univ]
    simpa only [hb] using hs v
  let L := (univ : Finset (Finset I)).filter fun A =>
    (∀ v, #{i ∈ A | r (q i) = v} = M) ∧ (∀ v, #{i ∈ A | s (q i) = v} = M)
  have cover (A) (hA : A ∈ L) : ∃ j, ∀ e, g j e = #{i ∈ A | q i = e} := by
    refine hc (fun e => #{i ∈ A | q i = e}) ?_ ?_ ?_
    · intro v
      exact (count_vertex q r A v).trans ((mem_filter.mp hA).2.1 v)
    · intro v
      exact (count_vertex q s A v).trans ((mem_filter.mp hA).2.2 v)
    · intro e
      rw [← hb]
      exact card_le_card (filter_subset_filter _ (subset_univ A))
  have closed := close_slots M N hm hMN pinTest adjTest q r s hrow hcol sr ss simple
  have h := closed.trans (count_covers q b hb g L cover M N)
  apply (Rat.cast_le (K := ℝ)).mp
  simpa only [Rat.cast_pow, Rat.cast_sum, Rat.cast_prod, Rat.cast_div, Rat.cast_mul,
    Rat.cast_natCast] using h

end SlotContraction

/-! Incidence conversion. The multiset lemmas in this section are taken
from @edjez's proof of the balanced case, with the member subtypes inlined. -/

section Incidence
variable {E : Type*} {T : Multiset (Multiset E)} {U : Multiset E}

private theorem mem_total {v : Multiset E} (hTU : T.sum = U) (hv : v ∈ T) {e : E}
    (he : e ∈ v) : e ∈ U := by
  obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hv
  rw [← hTU, Multiset.sum_cons]
  exact Multiset.mem_add.mpr (Or.inl he)

private theorem exists_block {e : E} (he : e ∈ T.sum) : ∃ v ∈ T, e ∈ v := by
  induction T using Multiset.induction_on with
  | empty => simp at he
  | cons v T ih =>
    rcases Multiset.mem_add.mp (Multiset.sum_cons v T ▸ he) with hv | ht
    · exact ⟨v, Multiset.mem_cons_self _ _, hv⟩
    · obtain ⟨w, hw, hew⟩ := ih ht
      exact ⟨w, Multiset.mem_cons_of_mem hw, hew⟩

private theorem eq_block_of_mem {v w : Multiset E} {e : E} (hTU : T.sum = U)
    (hU : U.Nodup) (hv : v ∈ T) (hw : w ∈ T) (hev : e ∈ v) (hew : e ∈ w) : v = w := by
  obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hv
  rw [← hTU, Multiset.sum_cons] at hU
  rcases Multiset.mem_cons.mp hw with rfl | hw
  · rfl
  · exact (Multiset.disjoint_left.mp (Multiset.disjoint_of_nodup_add hU) hev
      (mem_total rfl hw hew)).elim

private theorem block_nodup {v : Multiset E} (hTU : T.sum = U) (hU : U.Nodup) (hv : v ∈ T) :
    v.Nodup := by
  obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hv
  rw [← hTU, Multiset.sum_cons] at hU
  exact (Multiset.nodup_add.mp hU).1

private theorem blocks_nodup (hTU : T.sum = U) (hU : U.Nodup)
    (hNonempty : ∀ v ∈ T, v ≠ 0) : T.Nodup := by
  subst U
  induction T using Multiset.induction_on with
  | empty => exact Multiset.nodup_zero
  | cons v T ih =>
    rw [Multiset.sum_cons] at hU
    obtain ⟨_, hT, hDisjoint⟩ := Multiset.nodup_add.mp hU
    refine Multiset.nodup_cons.mpr ⟨?_, ih (fun w hw =>
      hNonempty w (Multiset.mem_cons_of_mem hw)) hT⟩
    intro hv
    obtain ⟨e, he⟩ := Multiset.exists_mem_of_ne_zero
      (hNonempty v (Multiset.mem_cons_self _ _))
    exact Multiset.disjoint_left.mp hDisjoint he (mem_total rfl hv he)

variable [DecidableEq E]

private theorem members_card (m : Multiset E) (hm : m.Nodup) : Fintype.card ({e // e ∈ m}) = m.card :=
  Fintype.card_of_subtype (p := fun e => e ∈ m) ⟨m, hm⟩ fun _ => Iff.rfl

private theorem members_prod {A : Type*} [CommMonoid A] (m : Multiset E) (hm : m.Nodup)
    (f : E → A) : (∏ i : {e // e ∈ m}, f i.val) = (m.map f).prod := by
  rw [Finset.prod_mem_multiset m (fun i => f i.val) f (fun _ => rfl),
    ← Multiset.toFinset_eq hm]
  rfl

private theorem members_sum {A : Type*} [AddCommMonoid A] (m : Multiset E) (hm : m.Nodup)
    (f : E → A) : (∑ i : {e // e ∈ m}, f i.val) = (m.map f).sum := by
  rw [Finset.sum_mem_multiset m (fun i => f i.val) f (fun _ => rfl),
    ← Multiset.toFinset_eq hm]
  rfl

set_option maxHeartbeats 1000000 in
private theorem partition_map (hTU : T.sum = U) (hU : U.Nodup) :
    ∃ q : {e // e ∈ U} → {v // v ∈ T},
      (∀ e, e.val ∈ (q e).val) ∧
      (∀ v, #{e | q e = v} = v.val.card) ∧
      ∀ (v : {v // v ∈ T}) (z : E → ℕ),
        (∑ i : {e // q e = v}, z i.val.val) = (v.val.map z).sum := by
  have has (e : {e // e ∈ U}) : ∃ v ∈ T, e.val ∈ v :=
    exists_block (show e.val ∈ T.sum from hTU.symm ▸ e.property)
  let q (e : {e // e ∈ U}) : {v // v ∈ T} := ⟨(has e).choose, (has e).choose_spec.1⟩
  have mem (e : {e // e ∈ U}) : e.val ∈ (q e).val := (has e).choose_spec.2
  have loc (e : {e // e ∈ U}) (v : {v // v ∈ T}) : e.val ∈ v.val ↔ q e = v := by
    constructor
    · intro he
      exact Subtype.ext (eq_block_of_mem hTU hU (q e).property v.property (mem e) he)
    · rintro rfl
      exact mem e
  let iso (v : {v // v ∈ T}) : {e // q e = v} ≃ {e // e ∈ v.val} :=
    { toFun := fun i => ⟨i.val.val, (loc i.val v).mpr i.property⟩
      invFun := fun i =>
        let edge : {e // e ∈ U} := ⟨i.val, mem_total hTU v.property i.property⟩
        ⟨edge, (loc edge v).mp i.property⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  refine ⟨q, mem, ?_, ?_⟩
  · intro v
    rw [← Fintype.card_subtype (fun e => q e = v)]
    exact (Fintype.card_congr (iso v)).trans (members_card _ (block_nodup hTU hU v.property))
  · intro v z
    rw [← members_sum v.val (block_nodup hTU hU v.property) z]
    exact Fintype.sum_equiv (iso v) _ _ (fun _ => rfl)

end Incidence

set_option maxHeartbeats 1800000 in
/-- Only tests for M at least two are used. The finite enumeration may
include repetitions. Each labelled realization is charged exactly once
to each enumerator entry with the same counts. -/
private theorem reduce_network (M N : ℕ) (hm : 0 < M) (hMN : 2*M < N)
    (pinTest : 2 ≤ M → H1) (adjTest : 2 ≤ M → H2)
    (E Ω : Type) [Fintype Ω] (R S : Multiset (Multiset E))
    (b : E → ℕ) (f : Ω → E → ℕ) :
    let margin (z : E → ℕ) (m : ℕ) := ∀ t ∈ R + S, (t.map z).sum = m
    let legal (z : E → ℕ) := margin z M ∧ ∀ e ∈ R.sum, z e ≤ b e
    R.sum = S.sum → R.sum.Nodup →
    (∀ r ∈ R, ∀ s ∈ S, Set.Subsingleton {e | e ∈ r ∧ e ∈ s}) → margin b N →
    (∀ t ∈ R + S, t.card ≤ 3) →
    (∀ z, legal z → ∃ i, ∀ e ∈ R.sum, f i e = z e) →
    (N.choose M : ℚ) ^ (R.card + S.card) ≤
      ∑ i, (R.sum.map fun e => (N.choose M : ℚ) *
        ((b e).choose (f i e) : ℚ) / ((N - b e).choose (M - f i e) : ℚ)).prod := by
  classical
  intro margin legal hRS hnd simple hcap hdeg cover
  let Edge := {e // e ∈ R.sum}
  let cap (e : Edge) := b e.val
  let g (i : Ω) (e : Edge) := f i e.val
  obtain ⟨r, rm, rd, rs⟩ := partition_map (T := R) rfl hnd
  obtain ⟨s, sm, sd, ss⟩ := partition_map (T := S) hRS.symm hnd
  have hr (v) : (∑ e : {e // r e = v}, cap e.val) = N :=
    (rs v b).trans (hcap _ (Multiset.mem_add.mpr (Or.inl v.property)))
  have hs (v) : (∑ e : {e // s e = v}, cap e.val) = N :=
    (ss v b).trans (hcap _ (Multiset.mem_add.mpr (Or.inr v.property)))
  have sr (v) : #{e | r e = v} ≤ 3 :=
    (rd v).trans_le (hdeg _ (Multiset.mem_add.mpr (Or.inl v.property)))
  have sc (v) : #{e | s e = v} ≤ 3 :=
    (sd v).trans_le (hdeg _ (Multiset.mem_add.mpr (Or.inr v.property)))
  have inj : Function.Injective (fun e => (r e, s e)) := by
    intro e d he
    have er : r e = r d := congrArg Prod.fst he
    have es : s e = s d := congrArg Prod.snd he
    have dm : d.val ∈ (r e).val := er.symm ▸ rm d
    have dn : d.val ∈ (s e).val := es.symm ▸ sm d
    exact Subtype.ext (simple _ (r e).property _ (s e).property
      (show e.val ∈ (r e).val ∧ e.val ∈ (s e).val from ⟨rm e, sm e⟩)
      (show d.val ∈ (r e).val ∧ d.val ∈ (s e).val from ⟨dm,dn⟩))
  have full (x : Edge → ℕ) (hx : ∀ v, (∑ e : {e // r e = v}, x e.val) = M)
      (hy : ∀ v, (∑ e : {e // s e = v}, x e.val) = M)
      (hz : ∀ e, x e ≤ cap e) : ∃ j, ∀ e, g j e = x e := by
    let z (e : E) := if h : e ∈ R.sum then x ⟨e,h⟩ else 0
    have val (e : Edge) : z e.val = x e := by simp [z, e.property]
    have ok : legal z := by
      refine ⟨?_, ?_⟩
      · intro t ht
        rcases Multiset.mem_add.mp ht with hr' | hs'
        · refine (rs ⟨t,hr'⟩ z).symm.trans (Eq.trans ?_ (hx ⟨t,hr'⟩))
          exact Finset.sum_congr rfl fun i _ => val i.val
        · refine (ss ⟨t,hs'⟩ z).symm.trans (Eq.trans ?_ (hy ⟨t,hs'⟩))
          exact Finset.sum_congr rfl fun i _ => val i.val
      · intro e he
        exact (val ⟨e,he⟩).trans_le (hz ⟨e,he⟩)
    obtain ⟨j,hj⟩ := cover z ok
    exact ⟨j, fun e => (hj e.val e.property).trans (val e)⟩
  have nonempty (t : Multiset E) (ht : t ∈ R + S) : t ≠ 0 := by
    intro h
    have hh := hcap t ht
    change (t.map b).sum = N at hh
    simp only [h, Multiset.map_zero, Multiset.sum_zero] at hh
    omega
  have cardR : Fintype.card {v // v ∈ R} = R.card :=
    members_card R (blocks_nodup rfl hnd fun v hv =>
      nonempty v (Multiset.mem_add.mpr (Or.inl hv)))
  have cardS : Fintype.card {v // v ∈ S} = S.card :=
    members_card S (blocks_nodup hRS.symm hnd fun v hv =>
      nonempty v (Multiset.mem_add.mpr (Or.inr hv)))
  have h := count_bound M N hm hMN pinTest adjTest cap r s hr hs sr sc inj g full
  rw [cardR, cardS] at h
  refine h.trans_eq (sum_congr rfl ?_)
  intro i _
  exact members_prod R.sum hnd (fun e => (N.choose M : ℚ) *
    ((b e).choose (f i e) : ℚ) / ((N - b e).choose (M - f i e) : ℚ))

/-- The permanent case, independently of both new hypotheses. -/
theorem one_selection (N : ℕ) (hN : 2 < N)
    (E Ω : Type) [Fintype Ω] (R S : Multiset (Multiset E))
    (b : E → ℕ) (f : Ω → E → ℕ) :
    let margin (z : E → ℕ) (m : ℕ) := ∀ t ∈ R + S, (t.map z).sum = m
    let legal (z : E → ℕ) := margin z 1 ∧ ∀ e ∈ R.sum, z e ≤ b e
    R.sum = S.sum → R.sum.Nodup →
    (∀ r ∈ R, ∀ s ∈ S, Set.Subsingleton {e | e ∈ r ∧ e ∈ s}) → margin b N →
    (∀ t ∈ R + S, t.card ≤ 3) →
    (∀ z, legal z → ∃ i, ∀ e ∈ R.sum, f i e = z e) →
    (N.choose 1 : ℚ) ^ (R.card + S.card) ≤
      ∑ i, (R.sum.map fun e => (N.choose 1 : ℚ) *
        ((b e).choose (f i e) : ℚ) / ((N - b e).choose (1 - f i e) : ℚ)).prod :=
  reduce_network 1 N (by omega) (by omega) (fun h => (by omega : False).elim)
    (fun h => (by omega : False).elim) E Ω R S b f

theorem main : H1 → H2 → OMA.R_mo_198423_R1.H2 := by
  intro pinTest adjTest M N hm _ hMN E Ω _ R S b f margin legal
    hRS hnd simple hcap hdeg _ cover
  exact reduce_network M N hm hMN (fun _ => pinTest) (fun _ => adjTest)
    E Ω R S b f hRS hnd simple hcap hdeg cover

end OMA.R_mo_198423_R1_H2_R2
