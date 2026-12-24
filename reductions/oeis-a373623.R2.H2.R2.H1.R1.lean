import OMAReductions.R_oeis_a373623_R2_H2_R2

/-!
# Counting the position of an even block start in A373623

The interval argument is motivated by @Qianfanshuihe's root notes
2590301 and 2590359. Use the even targets of starts above x, including
the current start. They are distinct, at most one can be at most x,
and every missing integer through x is coprime to all of them.
This leaves a sieve problem independent of the sequence.
-/

namespace OMA.R_oeis_a373623_R2_H2_R2_H1_R1

open Finset OMA.S_oeis_a373623 OMA.R_oeis_a373623_R2

/-- Few values in a prefix exceed a missing even number. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k e : ℕ, 4 ≤ e → Even e → e ∉ terms k →
    (((terms k).toFinset.filter (fun y => e < y)).card : ℝ) * Real.log e ≤ C * e

/-- For any fixed A, sufficiently large block starts e have at least
A e / log e block starts in a final interval of width O(e loglog e / log e).
The parameter K controls both the width and the threshold. -/
def H2 : Prop :=
  ∀ A : ℝ, 0 < A → ∃ K : ℝ, 0 < K ∧ ∀ k : ℕ,
    let e := (terms (k+1)).headD 0
    Odd ((terms k).headD 0) → Even e → K < Real.log e →
    ∃ x : ℕ, x ≤ e ∧
      ((e : ℝ) - x) * Real.log e ≤ K * e * (1 + Real.log (Real.log e)) ∧
      A * e ≤ (((range (k+1)).filter (fun i =>
        Odd ((terms i).headD 0) ∧ Even ((terms (i+1)).headD 0) ∧
        x < (terms (i+1)).headD 0)).card : ℝ) * Real.log e

/-- A sieve for two sets in adjacent intervals, with no common prime
factor across the two sets. -/
def H3 : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ n x : ℕ, 4 ≤ n → x ≤ n → ∀ U V : Finset ℕ,
    U ⊆ Icc 1 x → V ⊆ Ioc x n →
    (∀ u ∈ U, ∀ v ∈ V, Nat.Coprime u v) →
    (n : ℝ) ≤ (V.card : ℝ) * Real.log n →
    (U.card : ℝ) ≤ D * ((n : ℝ) - x)

variable {i j k x e : ℕ}

lemma prefix_mono (h : i ≤ j) : terms i ⊆ terms j := by
  intro y hy
  rcases mem_terms.mp hy with rfl | rfl | ⟨m, hm, rfl⟩
  · exact mem_terms.mpr (.inl rfl)
  · exact mem_terms.mpr (.inr (.inl rfl))
  · exact past (hm.trans h)

lemma target_mem (i : ℕ) : target (terms i) ∈ terms i := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [tstep]
    split
    · exact prefix_mono (Nat.le_succ i) ih
    · exact past (Nat.le_succ i)

lemma count_terms (k : ℕ) : (terms k).toFinset.card = k+3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    change ((terms (k+1)).headD 0 :: terms k).toFinset.card = _
    rw [List.toFinset_cons, card_insert_of_notMem (by
      rw [List.mem_toFinset]
      exact (selected k).1.2.1), ih]

lemma upper_count (he : 4 ≤ e) (miss : e ∉ terms k) :
    k+4 ≤ e + ((terms k).toFinset.filter (fun y => e < y)).card := by
  let P := (terms k).toFinset
  have cover : P ⊆ Ico 1 e ∪ P.filter (fun y => e < y) := by
    intro y hy
    have mem := List.mem_toFinset.mp hy
    have ne : y ≠ e := fun eq => miss (eq ▸ mem)
    by_cases lt : e < y
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hy,lt⟩))
    obtain ⟨n, hn, en⟩ := historical mem
    have p := a_positive hn
    exact mem_union.mpr (.inl (mem_Ico.mpr ⟨by omega,by omega⟩))
  have b := (card_le_card cover).trans (card_union_le _ _)
  unfold P at b
  rw [count_terms, Nat.card_Ico] at b
  omega

lemma lower_count (hxe : x ≤ e) (k : ℕ) :
    e ≤ (k+4) + (e-x) + (Icc 1 x \ (terms k).toFinset).card := by
  have a := card_sdiff_add_card_inter (Icc 1 x) (terms k).toFinset
  have b : (Icc 1 x ∩ (terms k).toFinset).card ≤ (terms k).toFinset.card :=
    card_le_card inter_subset_right
  rw [count_terms] at b
  rw [Nat.card_Icc] at a
  omega

lemma even_target (h : Odd ((terms i).headD 0)) : Even (target (terms i)) := by
  have := (invariant i).2.2
  have := Nat.odd_iff.mp h
  exact Nat.even_iff.mpr (by omega)

/-- After an even choice, any later even target is new relative to the
prefix just before the choice. -/
lemma fresh_even (hi : Even ((terms (i+1)).headD 0)) (h : i < j)
    (hj : Even (target (terms j))) : target (terms j) ∉ terms i := by
  induction j, h using Nat.le_induction with
  | base =>
    exact False.elim ((invariant (i+1)).2.2
      ((Nat.even_iff.mp hi).trans (Nat.even_iff.mp hj).symm))
  | succ j h ih =>
    rw [tstep] at hj ⊢
    split at hj
    · rename_i same
      rw [if_pos same]
      exact ih hj
    · rename_i diff
      rw [if_neg diff]
      cases j with
      | zero => omega
      | succ n => exact fun mem => (selected n).1.2.1 (prefix_mono (show i ≤ n by omega) mem)

lemma later_target (oi : Odd ((terms i).headD 0)) (hi : Even ((terms (i+1)).headD 0))
    (h : i < j) (oj : Odd ((terms j).headD 0)) :
    (terms (i+1)).headD 0 ≤ target (terms j) := by
  have pos := (invariant j).2.1
  have hd := Nat.dvd_gcd (even_iff_two_dvd.mp (even_target oj))
    (even_iff_two_dvd.mp (even_target oi))
  exact (selected i).2 ⟨by omega, fresh_even hi h (even_target oj),
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega : 0 < target (terms j))) hd⟩

lemma coprime_of_missing {u : ℕ} (hi : i ≤ k) (hu : 0 < u)
    (missing : u ∉ terms k) (lt : u < (terms (i+1)).headD 0) :
    Nat.Coprime u (target (terms i)) := by
  have pos := Nat.gcd_pos_of_pos_left (target (terms i)) hu
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra ne
  exact lt.not_ge ((selected i).2 ⟨hu, fun m => missing (prefix_mono hi m), by omega⟩)

/-- Each large start contributes a distinct even target. Only the first
one can contribute below the window, and targets above it are charged to
the upper tail. Missing small numbers are coprime to every target. -/
lemma extract_targets (k e x : ℕ) (S : Finset ℕ)
    (hs : ∀ i ∈ S, i ≤ k ∧ Odd ((terms i).headD 0) ∧
      Even ((terms (i+1)).headD 0) ∧ x < (terms (i+1)).headD 0) :
    ∃ V : Finset ℕ, V ⊆ Ioc x e ∧
      S.card ≤ 1 + ((terms k).toFinset.filter (fun y => e < y)).card + V.card ∧
      ∀ u ∈ Icc 1 x \ (terms k).toFinset, ∀ y ∈ V, Nat.Coprime u y := by
  let f := fun i => target (terms i)
  let T := S.image f
  let L := T.filter (· ≤ x)
  let H := (terms k).toFinset.filter (fun y => e < y)
  let V := T ∩ Ioc x e
  have rel (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) (lt : i < j) :
      f i ≠ f j ∧ x < f j := by
    obtain ⟨_,oi,ei,xi⟩ := hs i hi
    have oj := (hs j hj).2.1
    refine ⟨fun eq => fresh_even ei lt (even_target oj) ?_,
      xi.trans_le (later_target oi ei lt oj)⟩
    change f j ∈ terms i
    rw [← eq]
    exact target_mem i
  have inj : Set.InjOn f S := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim ((rel i hi j hj h).1 eq)
    · exact h
    · exact False.elim ((rel j hj i hi h).1 eq.symm)
  have small : L.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha,la⟩ := mem_filter.mp ha
    obtain ⟨hb,lb⟩ := mem_filter.mp hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    rcases lt_trichotomy i j with h | rfl | h
    · exact False.elim ((rel i hi j hj h).2.not_ge lb)
    · rfl
    · exact False.elim ((rel j hj i hi h).2.not_ge la)
  have sub : T ⊆ (L ∪ H) ∪ V := by
    intro y hy
    by_cases lo : y ≤ x
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_filter.mpr ⟨hy,lo⟩))))
    by_cases up : y ≤ e
    · exact mem_union.mpr (.inr (mem_inter.mpr ⟨hy,mem_Ioc.mpr ⟨by omega,up⟩⟩))
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have mem := prefix_mono (hs i hi).1 (target_mem i)
    exact mem_union.mpr (.inl (mem_union.mpr (.inr
      (mem_filter.mpr ⟨List.mem_toFinset.mpr mem,lt_of_not_ge up⟩))))
  refine ⟨V, inter_subset_right, ?_, ?_⟩
  · change S.card ≤ 1 + H.card + V.card
    have ct : T.card = S.card := card_image_iff.mpr inj
    have := (card_le_card sub).trans (card_union_le _ _)
    have := card_union_le L H
    omega
  · intro u hu y hy
    obtain ⟨mem,miss⟩ := mem_sdiff.mp hu
    obtain ⟨pu,ux⟩ := mem_Icc.mp mem
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_inter.mp hy).1
    exact coprime_of_missing (hs i hi).1 pu (fun m => miss (List.mem_toFinset.mpr m))
      (ux.trans_lt (hs i hi).2.2.2)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a373623_R2_H2_R2.H1 := by
  rintro ⟨C,hC,tail⟩ starts ⟨D,hD,sieve⟩
  obtain ⟨K,hK,window⟩ := starts (C+2) (by positivity)
  let W := C + (D+1)*K
  have cw : C ≤ W := by unfold W; exact le_add_of_nonneg_right (by positivity)
  have dk : (D+1)*K ≤ W := le_add_of_nonneg_left hC.le
  have kw : K ≤ W := le_trans (by nlinarith) dk
  refine ⟨W, hC.trans_le cw, ?_⟩
  intro k e n L odd even
  have he : 4 ≤ e := by
    have ht : 2 < e := head_gt_two (k+1)
    have := Nat.even_iff.mp even
    omega
  have re : (4 : ℝ) ≤ e := by exact_mod_cast he
  have lp : 1 ≤ L := by
    apply (Real.le_log_iff_exp_le (show 0 < (e : ℝ) by linarith)).mpr
    linarith [Real.exp_one_lt_d9]
  have ll : 0 ≤ Real.log L := Real.log_nonneg lp
  have l0 : 0 ≤ L := by linarith
  have le : L ≤ (e : ℝ) := Real.log_le_self (Nat.cast_nonneg e)
  have miss : e ∉ terms k := (selected k).1.2.1
  let H := ((terms k).toFinset.filter (fun y => e < y)).card
  have th : (H : ℝ) * L ≤ C * e := tail k e he even miss
  have wr : W * (e : ℝ) ≤ W * e * (1 + Real.log L) := by
    have hw := hC.trans_le cw
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  constructor
  · have count : (n : ℝ) ≤ (e : ℝ) + H := by
      exact_mod_cast (show n ≤ e + H from upper_count he miss)
    linarith only [mul_le_mul_of_nonneg_right count l0, th,
      mul_le_mul_of_nonneg_right cw (Nat.cast_nonneg e)]
  rcases le_or_gt L K with small | big
  · have b := mul_le_mul_of_nonneg_right (small.trans kw) (Nat.cast_nonneg e : (0 : ℝ) ≤ e)
    have np := mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) l0
    linarith only [b,wr,np]
  obtain ⟨x,xe,width,many⟩ := window k odd even big
  let S := (range (k+1)).filter (fun i =>
    Odd ((terms i).headD 0) ∧ Even ((terms (i+1)).headD 0) ∧
    x < (terms (i+1)).headD 0)
  change (C+2) * (e : ℝ) ≤ (S.card : ℝ) * L at many
  change ((e : ℝ) - x) * L ≤ K * e * (1 + Real.log L) at width
  have hs (i : ℕ) (hi : i ∈ S) : i ≤ k ∧ Odd ((terms i).headD 0) ∧
      Even ((terms (i+1)).headD 0) ∧ x < (terms (i+1)).headD 0 :=
    ⟨Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1), (mem_filter.mp hi).2⟩
  obtain ⟨V,sub,bound,cop⟩ := extract_targets k e x S hs
  have vbig : (e : ℝ) ≤ (V.card : ℝ) * L := by
    have b : (S.card : ℝ) ≤ 1 + (H : ℝ) + V.card := by
      exact_mod_cast (show S.card ≤ 1 + H + V.card from bound)
    linarith only [mul_le_mul_of_nonneg_right b l0, many, th, le]
  let U := Icc 1 x \ (terms k).toFinset
  have holes : (U.card : ℝ) ≤ D * ((e : ℝ) - x) :=
    sieve e x he xe U V sdiff_subset sub cop vbig
  have count : (e : ℝ) ≤ (n : ℝ) + ((e : ℝ) - x) + U.card := by
    rw [← Nat.cast_sub xe]
    exact_mod_cast (show e ≤ n + (e-x) + U.card from lower_count xe k)
  have gap : (e : ℝ) ≤ n + (D+1) * ((e : ℝ) - x) := by linarith only [count,holes]
  have extra := mul_le_mul_of_nonneg_right dk
    (show 0 ≤ (e : ℝ) * (1 + Real.log L) by positivity)
  linarith only [mul_le_mul_of_nonneg_right gap l0,
    mul_le_mul_of_nonneg_left width (show 0 ≤ D+1 by positivity),extra]

end OMA.R_oeis_a373623_R2_H2_R2_H1_R1

