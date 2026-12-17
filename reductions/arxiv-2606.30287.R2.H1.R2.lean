import OMAReductions.R_arxiv_2606_30287_R2

/-!
A strict winning pair already guarantees that the selected weight exceeds the bias.
Ordering coordinates by weight gives the exact Bernoulli mass of all supports containing
such a pair. A second bound applies to any set of coordinates for which every
r-element subset wins. The residual tail contains no winning pair, and every
such binomial bound is below the bias.
-/

namespace OMA.R_arxiv_2606_30287_R2_H1_R2

open Finset

/-- If every r-subset of V exceeds the threshold, the corresponding binomial tail
is a lower bound for the strict weighted tail. -/
def H1 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ) (p : ℝ), 0 ≤ p → p ≤ 1 → (∀ i, 0 ≤ w i) →
    ∀ (V : Finset (Fin m)) (r : ℕ), (∀ T ∈ V.powersetCard r, p < ∑ j ∈ T, w j) →
    (∑ k ∈ Finset.Icc r V.card, (V.card.choose k : ℝ) * p^k * (1-p)^(V.card-k)) ≤
      ∑ x : Fin m → Bool, (∏ j, if x j then p else 1-p) *
        (if p < (∑ j, if x j then w j else 0) then 1 else 0)

/-- Only the part of the tail containing no winning pair is still required.
The finite sum C is the exact mass of supports containing a winning pair. -/
def H2 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ), 1 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
    ∀ S : Finset (Fin m), let s := ∑ i ∈ S, w i
      1/4 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
      (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
      (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
      (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) → S.card = 2 →
      (∀ (V : Finset (Fin m)) (r : ℕ), (∀ T ∈ V.powersetCard r, s < ∑ j ∈ T, w j) →
        (∑ k ∈ Finset.Icc r V.card, (V.card.choose k : ℝ) * s^k * (1-s)^(V.card-k)) < s) →
      let key (i : Fin m) : ℝ ×ₗ Fin m := toLex (w i, i)
      let C := ∑ i, s * (1-s)^(univ.filter (fun j => key i < key j)).card *
        (1 - (1-s)^(univ.filter (fun j => key j < key i ∧ s < w i + w j)).card)
      C < s → s-C ≤ ∑ x : Fin m → Bool, (∏ j, if x j then s else 1-s) *
        (if s < (∑ j, if x j then w j else 0) ∧
          ¬ (∃ i j, i ≠ j ∧ x i = true ∧ x j = true ∧ s < w i+w j) then 1 else 0)

/-- Exactly T is selected among the indices of V. The remaining coordinates are free. -/
theorem configuration_mass {m : ℕ} (V T : Finset (Fin m)) (hTV : T ⊆ V) (p : ℝ) :
    (∑ x : Fin m → Bool, (∏ j, if x j then p else 1-p) *
      (if V.filter (fun j => x j = true) = T then 1 else 0)) =
      p^T.card * (1-p)^(V.card-T.card) := by
  classical
  let ok (j : Fin m) (b : Bool) : Prop := j ∉ V ∨ b = decide (j ∈ T)
  have correct (x : Fin m → Bool) : V.filter (fun j => x j = true) = T ↔ ∀ j, ok j (x j) := by
    constructor
    · intro e j
      by_cases vj : j ∈ V
      · right
        have hj : j ∈ T ↔ x j = true := by rw [← e]; simp [vj]
        by_cases tj : j ∈ T
        · simpa [tj] using hj.mp tj
        · simpa [tj] using (Bool.eq_false_iff.mpr (fun h => tj (hj.mpr h)))
      · exact Or.inl vj
    · intro h
      ext j
      by_cases vj : j ∈ V
      · have hb := (h j).resolve_left (not_not.mpr vj)
        simp [vj, hb]
      · have tj : j ∉ T := fun e => vj (hTV e)
        simp [vj, tj]
  let factor (j : Fin m) (b : Bool) : ℝ := if ok j b then (if b then p else 1-p) else 0
  calc
    _ = ∑ x : Fin m → Bool, ∏ j, factor j (x j) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : ∀ j, ok j (x j)
      · rw [if_pos ((correct x).mpr h), mul_one]
        exact Finset.prod_congr rfl fun j _ => by simp [factor, h j]
      · rw [if_neg (fun e => h ((correct x).mp e)), mul_zero]
        obtain ⟨j, hj⟩ := not_forall.mp h
        exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [factor, hj])).symm
    _ = ∏ j, ∑ b : Bool, factor j b := (Fintype.prod_sum factor).symm
    _ = (∏ j : Fin m, if j ∈ T then p else 1) * ∏ j : Fin m, if j ∈ V \ T then 1-p else 1 := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      by_cases tj : j ∈ T
      · simp [factor, ok, tj, hTV tj]
      · by_cases vj : j ∈ V <;> simp [factor, ok, tj, vj]
    _ = _ := by
      have onSet (U : Finset (Fin m)) (c : ℝ) : (∏ j, if j ∈ U then c else 1) = c^U.card := by simp
      rw [onSet, onSet, Finset.card_sdiff_of_subset hTV]

/-- Specializing the support to the empty set gives the probability of no successes. -/
theorem avoid_mass {m : ℕ} (p : ℝ) (S : Finset (Fin m)) :
    (∑ x : Fin m → Bool, (∏ j, if x j then p else 1-p) *
      (if ∀ j ∈ S, x j = false then 1 else 0)) = (1-p)^S.card := by
  have empty (x : Fin m → Bool) :
      S.filter (fun j => x j = true) = ∅ ↔ ∀ j ∈ S, x j = false := by
    simp [Finset.filter_eq_empty_iff]
  simpa only [empty, Finset.card_empty, pow_zero, one_mul, Nat.sub_zero] using
    configuration_mass S ∅ (Finset.empty_subset S) p

/-- The pivot is present, all earlier indices are absent, and at least one partner is present. -/
theorem pivot_mass {m : ℕ} (p : ℝ) (i : Fin m) (A B : Finset (Fin m))
    (hiA : i ∉ A) (hiB : i ∉ B) (hdis : Disjoint A B) :
    (∑ x : Fin m → Bool, (∏ j, if x j then p else 1 - p) *
      (if (∀ j ∈ A, x j = false) ∧ x i = true ∧ (∃ j ∈ B, x j = true) then 1 else 0)) =
      p * (1 - p)^A.card * (1 - (1 - p)^B.card) := by
  classical
  have point (x : Fin m → Bool) :
      (if (∀ j ∈ A, x j = false) ∧ x i = true ∧ (∃ j ∈ B, x j = true)
        then (1 : ℝ) else 0) =
      (if ∀ j ∈ A, x j = false then 1 else 0) -
      (if ∀ j ∈ insert i A, x j = false then 1 else 0) -
      (if ∀ j ∈ A ∪ B, x j = false then 1 else 0) +
      (if ∀ j ∈ insert i (A ∪ B), x j = false then 1 else 0) := by
    have h : (∃ j ∈ B, x j = true) ↔ ¬ ∀ j ∈ B, x j = false := by simp
    have identity (a b : Prop) [Decidable a] [Decidable b] (v : Bool) :
        (if a ∧ v = true ∧ ¬ b then (1 : ℝ) else 0) = (if a then 1 else 0) -
        (if v = false ∧ a then 1 else 0) - (if a ∧ b then 1 else 0) +
        (if v = false ∧ a ∧ b then 1 else 0) := by
      cases v <;> by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]
    simp only [h, Finset.forall_mem_insert, Finset.forall_mem_union]
    exact identity _ _ (x i)
  have hi : i ∉ A ∪ B := by simp [hiA, hiB]
  simp_rw [point, mul_add, mul_sub]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    avoid_mass, avoid_mass, avoid_mass, avoid_mass, Finset.card_insert_of_notMem hiA,
    Finset.card_insert_of_notMem hi, Finset.card_union_of_disjoint hdis]
  simp only [pow_add, pow_one]
  ring

/-- Sort by decreasing weight, breaking ties by any injective key. The largest selected
coordinate belongs to a winning pair whenever the selected coordinates contain one. -/
theorem pair_mass {m : ℕ} {L : Type*} [LinearOrder L] (w : Fin m → ℝ) (p : ℝ)
    (key : Fin m → L) (inj : Function.Injective key)
    (ordered : ∀ i j, key i ≤ key j → w i ≤ w j) :
    (∑ x : Fin m → Bool, (∏ j, if x j then p else 1 - p) *
      (if ∃ i j, i ≠ j ∧ x i = true ∧ x j = true ∧ p < w i + w j then 1 else 0)) =
      ∑ i, p * (1-p)^(univ.filter (fun j => key i < key j)).card *
        (1 - (1-p)^(univ.filter (fun j => key j < key i ∧ p < w i + w j)).card) := by
  classical
  let A (i : Fin m) := univ.filter (fun j => key i < key j)
  let B (i : Fin m) := univ.filter (fun j => key j < key i ∧ p < w i + w j)
  let Q (i : Fin m) (x : Fin m → Bool) : Prop :=
    (∀ j ∈ A i, x j = false) ∧ x i = true ∧ ∃ j ∈ B i, x j = true
  let E (x : Fin m → Bool) : Prop := ∃ i j, i ≠ j ∧ x i = true ∧ x j = true ∧ p < w i + w j
  have unique {x i j} (hi : Q i x) (hj : Q j x) : i = j := by
    by_contra h
    rcases lt_or_gt_of_ne (fun he => h (inj he)) with e | e
    · have hz := hi.1 j (by simp [A, e])
      simp [hj.2.1] at hz
    · have hz := hj.1 i (by simp [A, e])
      simp [hi.2.1] at hz
  have wins {x i} (h : Q i x) : E x := by
    obtain ⟨j, hj, hbit⟩ := h.2.2
    have hj' : key j < key i ∧ p < w i + w j := by simpa [B] using hj
    exact ⟨i, j, fun eq => (ne_of_lt hj'.1) (congrArg key eq.symm), h.2.1, hbit, hj'.2⟩
  have covers {x} (he : E x) : ∃ k, Q k x := by
    obtain ⟨a, b, hab, ha, hb, hwin⟩ := he
    let T := univ.filter (fun j => x j = true)
    have hat : a ∈ T := by simp [T, ha]
    have hbt : b ∈ T := by simp [T, hb]
    obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image T key ⟨a, hat⟩
    refine ⟨k, ?_, ?_, ?_⟩
    · intro j hj
      have above : key k < key j := by simpa [A] using hj
      cases hbit : x j with
      | false => rfl
      | true => exact ((not_lt_of_ge (hmax j (by simp [T, hbit]))) above).elim
    · simpa [T] using hk
    · by_cases eq : b = k
      · have ak : key a < key k := lt_of_le_of_ne (hmax a hat) (fun e => hab ((inj e).trans eq.symm))
        refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ak, ?_⟩, ha⟩
        simpa [← eq, add_comm] using hwin
      · have bk : key b < key k := lt_of_le_of_ne (hmax b hbt) (fun e => eq (inj e))
        have hscore : p < w k + w b := lt_of_lt_of_le hwin (add_le_add (ordered a k (hmax a hat)) le_rfl)
        exact ⟨b, by simp [B, bk, hscore], hb⟩
  have partition (x : Fin m → Bool) :
      (∑ i, if Q i x then (1 : ℝ) else 0) = (if E x then 1 else 0) := by
    by_cases he : E x
    · obtain ⟨k, hk⟩ := covers he
      rw [if_pos he, Finset.sum_eq_single k]
      · simp [hk]
      · intro j _ hj
        exact if_neg (fun h => hj (unique h hk))
      · simp
    · rw [if_neg he]
      exact Finset.sum_eq_zero (fun i _ => if_neg (fun h => he (wins h)))
  change (∑ x, (∏ j, if x j then p else 1-p) * (if E x then 1 else 0)) = _
  simp_rw [← partition, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply pivot_mass p i (A i) (B i) (by simp [A]) (by simp [B])
  refine Finset.disjoint_left.mpr fun j ha hb => ?_
  have ha' : key i < key j := by simpa [A] using ha
  exact (not_lt_of_ge ha'.le) (show key j < key i from (Finset.mem_filter.mp hb).2.1)

theorem main : H1 → H2 → OMA.R_arxiv_2606_30287_R2.H1 := by
  classical
  intro threshold residual m w hm hw total S
  dsimp only
  intro lo hi far light spread partners packed two
  let s := ∑ i ∈ S, w i
  change 1/4 < s at lo
  change s < 1/3 at hi
  let key (i : Fin m) : ℝ ×ₗ Fin m := toLex (w i, i)
  let C := ∑ i, s * (1-s)^(univ.filter (fun j => key i < key j)).card *
    (1 - (1-s)^(univ.filter (fun j => key j < key i ∧ s < w i + w j)).card)
  let pair (x : Fin m → Bool) : Prop :=
    ∃ i j, i ≠ j ∧ x i = true ∧ x j = true ∧ s < w i + w j
  let win (x : Fin m → Bool) : Prop := s < ∑ j, if x j then w j else 0
  let prob (e : (Fin m → Bool) → Prop) :=
    ∑ x, (∏ j, if x j then s else 1-s) * (if e x then (1 : ℝ) else 0)
  have agree (e : (Fin m → Bool) → Prop) (d : DecidablePred e) :
      (∑ x, (∏ j, if x j then s else 1-s) * (@ite ℝ (e x) (d x) 1 0)) = prob e := by
    unfold prob
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : e x <;> simp [h]
  have mono (e f : (Fin m → Bool) → Prop) (h : ∀ x, e x → f x) : prob e ≤ prob f := by
    apply Finset.sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left
    · by_cases he : e x
      · simp [he, h x he]
      · by_cases hf : f x <;> simp [he, hf]
    · exact Finset.prod_nonneg fun i _ => by split <;> linarith
  have bigger (x : Fin m → Bool) (h : pair x) : win x := by
    obtain ⟨i, j, hij, xi, xj, hwin⟩ := h
    have part : (∑ k ∈ ({i,j} : Finset (Fin m)), if x k then w k else 0) ≤
        ∑ k, if x k then w k else 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => by
        split <;> first | exact (hw k).le | exact le_rfl
    exact hwin.trans_le (by simpa [Finset.sum_pair hij, xi, xj] using part)
  have exchange (x : Fin m → Bool) :
      ((∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0) ↔ win x := by
    have inside : (∑ i ∈ S, if x i then w i else 0) + (∑ i ∈ S, if x i then 0 else w i) = s := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by cases x i <;> simp
    have split := Finset.sum_add_sum_compl S (fun i => if x i then w i else (0 : ℝ))
    unfold win
    constructor <;> intro h <;> linarith only [inside, split, h]
  simp_rw [exchange]
  change s ≤ prob win
  by_cases small : ∀ (V : Finset (Fin m)) (r : ℕ),
      (∀ T ∈ V.powersetCard r, s < ∑ j ∈ T, w j) →
      (∑ k ∈ Finset.Icc r V.card, (V.card.choose k : ℝ) * s^k * (1-s)^(V.card-k)) < s
  swap
  · push Not at small
    obtain ⟨V, r, heavy, enough⟩ := small
    exact (enough.trans (threshold m w s (by linarith) (by linarith)
      (fun i => (hw i).le) V r heavy)).trans_eq (agree win _)
  have mass : prob pair = C := by
    refine (agree pair _).symm.trans (pair_mass w s key ?_ ?_)
    · intro i j h
      exact congrArg (fun v : ℝ ×ₗ Fin m => (ofLex v).2) h
    · intro i j h
      rcases Prod.Lex.toLex_le_toLex.mp h with h | h
      · exact h.le
      · exact h.1.le
  by_cases enough : s ≤ C
  · exact enough.trans (mass ▸ mono pair win bigger)
  have remainder : s-C ≤ prob (fun x => win x ∧ ¬pair x) :=
    (residual m w hm hw total S lo hi far light spread partners packed two small (lt_of_not_ge enough)).trans_eq
      (agree (fun x => win x ∧ ¬pair x) _)
  have decompose : prob win = C + prob (fun x => win x ∧ ¬pair x) := by
    rw [← mass]
    unfold prob
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hp : pair x
    · simp [hp, bigger x hp]
    · simp [hp]
  linarith only [decompose, remainder]

end OMA.R_arxiv_2606_30287_R2_H1_R2
