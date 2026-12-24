import OMAReductions.R_arxiv_2611_20267_R2

-- Problem: arxiv-2611.20267.R2.H1 (Borel reduction of 1D shift equivalence to E_1)

namespace OMA.P_arxiv_2611_20267_R2_H1

open OMA.S_arxiv_2611_20267

private abbrev Seq := ℕ → Bool

private def SeqShiftEq (x y : Seq) : Prop :=
  ∃ a b : ℕ, ∀ k : ℕ, x (k + a) = y (k + b)

private def toSeq (x : Configuration 1) : Seq :=
  fun n => x (fun _ => n)

private lemma measurable_toSeq : Measurable toSeq :=
  measurable_pi_iff.mpr fun n => measurable_pi_apply (fun _ : Fin 1 => n)

private lemma shiftEquivalent_iff_seqShiftEq (x y : Configuration 1) :
    ShiftEquivalent x y ↔ SeqShiftEq (toSeq x) (toSeq y) := by
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨a 0, b 0, fun k => ?_⟩
    have hk := h (fun _ => k)
    have hka : (fun _ : Fin 1 => k) + a = fun _ => k + a 0 := by
      funext i; fin_cases i; rfl
    have hkb : (fun _ : Fin 1 => k) + b = fun _ => k + b 0 := by
      funext i; fin_cases i; rfl
    simpa [toSeq, hka, hkb] using hk
  · rintro ⟨a, b, h⟩
    refine ⟨fun _ => a, fun _ => b, fun k => ?_⟩
    have hka : k + (fun _ : Fin 1 => a) = fun _ => k 0 + a := by
      funext i; fin_cases i; rfl
    have hkb : k + (fun _ : Fin 1 => b) = fun _ => k 0 + b := by
      funext i; fin_cases i; rfl
    simpa [toSeq, hka, hkb] using h (k 0)

private lemma seqShiftEq_symm {x y : Seq} (h : SeqShiftEq x y) : SeqShiftEq y x := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨b, a, fun k => (hab k).symm⟩

private lemma seqShiftEq_trans {x y z : Seq} (hxy : SeqShiftEq x y) (hyz : SeqShiftEq y z) :
    SeqShiftEq x z := by
  obtain ⟨a1, b1, h1⟩ := hxy
  obtain ⟨a2, b2, h2⟩ := hyz
  refine ⟨a1 + a2, b1 + b2, fun k => ?_⟩
  have e1 : k + (a1 + a2) = (k + a2) + a1 := by omega
  have e2 : (k + a2) + b1 = (k + b1) + a2 := by omega
  have e3 : (k + b1) + b2 = k + (b1 + b2) := by omega
  rw [e1, h1 (k + a2), e2, h2 (k + b1), e3]

private noncomputable def liminfTail (x : Seq) (m : ℕ) : Bool := by
  classical
  exact decide
    ¬(∀ K : ℕ, ∃ k ≥ K, (∀ i : Fin m, x (k + i.1) = liminfTail x i.1) ∧ x (k + m) = false)

private lemma liminfTail_eq_false_iff (x : Seq) (m : ℕ) :
    liminfTail x m = false ↔
      ∀ K : ℕ, ∃ k ≥ K, (∀ i < m, x (k + i) = liminfTail x i) ∧ x (k + m) = false := by
  classical
  rw [liminfTail]
  simp only [decide_eq_false_iff_not, not_not]
  constructor
  · intro h K
    obtain ⟨k, hk, hpre, hm⟩ := h K
    exact ⟨k, hk, fun i hi => hpre ⟨i, hi⟩, hm⟩
  · intro h K
    obtain ⟨k, hk, hpre, hm⟩ := h K
    exact ⟨k, hk, fun i => hpre i.1 i.2, hm⟩

private lemma liminfTail_infinitely_often (x : Seq) (m : ℕ) :
    ∀ K : ℕ, ∃ k ≥ K, ∀ i < m, x (k + i) = liminfTail x i := by
  induction m with
  | zero =>
    intro K
    exact ⟨K, le_rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro K
    cases hm : liminfTail x m with
    | false =>
      have hfalse := (liminfTail_eq_false_iff x m).mp hm K
      obtain ⟨k, hk, hpre, hxm⟩ := hfalse
      refine ⟨k, hk, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact hpre i hlt
      · rw [hm]; exact hxm
    | true =>
      have hnot : ¬(∀ K' : ℕ, ∃ k ≥ K',
          (∀ i < m, x (k + i) = liminfTail x i) ∧ x (k + m) = false) := by
        intro h
        have := (liminfTail_eq_false_iff x m).mpr h
        rw [hm] at this
        exact Bool.noConfusion this
      push Not at hnot
      obtain ⟨K0, hK0⟩ := hnot
      obtain ⟨k, hk, hpre⟩ := ih (max K K0)
      refine ⟨k, le_trans (le_max_left K K0) hk, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact hpre i hlt
      · have hne : x (k + i) ≠ false := hK0 k (le_trans (le_max_right K K0) hk) hpre
        cases hxm : x (k + i) with
        | false => exact absurd hxm hne
        | true => rw [hm]

private lemma liminfTail_shift_invariant {x y : Seq} (h : SeqShiftEq x y) :
    liminfTail x = liminfTail y := by
  obtain ⟨a, b, hab⟩ := h
  funext m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    suffices hiff : liminfTail x m = false ↔ liminfTail y m = false by
      cases hx : liminfTail x m <;> cases hy : liminfTail y m
      · rfl
      · have := hiff.mp hx; rw [hy] at this; exact Bool.noConfusion this
      · have := hiff.mpr hy; rw [hx] at this; exact Bool.noConfusion this
      · rfl
    rw [liminfTail_eq_false_iff, liminfTail_eq_false_iff]
    constructor
    · intro hx K
      obtain ⟨k, hk, hpre, hm⟩ := hx (K + a)
      refine ⟨k - a + b, by omega, fun i hi => ?_, ?_⟩
      · have e1 : k - a + b + i = (k - a + i) + b := by omega
        have e2 : (k - a + i) + a = k + i := by omega
        rw [e1, ← hab (k - a + i), e2, hpre i hi, ih i hi]
      · have e1 : k - a + b + m = (k - a + m) + b := by omega
        have e2 : (k - a + m) + a = k + m := by omega
        rw [e1, ← hab (k - a + m), e2, hm]
    · intro hy K
      obtain ⟨k, hk, hpre, hm⟩ := hy (K + b)
      refine ⟨k - b + a, by omega, fun i hi => ?_, ?_⟩
      · have e1 : k - b + a + i = (k - b + i) + a := by omega
        have e2 : (k - b + i) + b = k + i := by omega
        rw [e1, hab (k - b + i), e2, hpre i hi, ih i hi]
      · have e1 : k - b + a + m = (k - b + m) + a := by omega
        have e2 : (k - b + m) + b = k + m := by omega
        rw [e1, hab (k - b + m), e2, hm]

private lemma measurable_to_bool {α : Type*} [MeasurableSpace α] (g : α → Bool)
    (h : MeasurableSet {x | g x = false}) : Measurable g := by
  refine measurable_to_countable' fun b => ?_
  cases b with
  | false => exact h
  | true =>
    have heq : g ⁻¹' {true} = {x | g x = false}ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
      cases g x <;> simp
    rw [heq]
    exact h.compl

private lemma measurable_liminfTail_apply (m : ℕ) :
    Measurable (fun x : Seq => liminfTail x m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    refine measurable_to_bool _ ?_
    have hset : {x : Seq | liminfTail x m = false} =
        ⋂ K : ℕ, ⋃ k : ℕ, ⋃ (_ : k ≥ K),
          (⋂ i : Fin m, {x : Seq | x (k + i.1) = liminfTail x i.1}) ∩
            {x : Seq | x (k + m) = false} := by
      ext x
      simp only [Set.mem_ofPred_eq, liminfTail_eq_false_iff, Set.mem_iInter, Set.mem_iUnion,
        Set.mem_inter_iff]
      constructor
      · intro h K
        obtain ⟨k, hk, hpre, hm⟩ := h K
        exact ⟨k, hk, fun i => hpre i.1 i.2, hm⟩
      · intro h K
        obtain ⟨k, hk, hpre, hm⟩ := h K
        exact ⟨k, hk, fun i hi => hpre ⟨i, hi⟩, hm⟩
    rw [hset]
    refine MeasurableSet.iInter fun K => MeasurableSet.iUnion fun k =>
      MeasurableSet.iUnion fun _ => MeasurableSet.inter ?_ ?_
    · refine MeasurableSet.iInter fun i => ?_
      exact measurableSet_eq_fun (measurable_pi_apply (k + i.1)) (ih i.1 i.2)
    · exact measurableSet_eq_fun (measurable_pi_apply (k + m)) measurable_const

private def inTailClass (x : Seq) : Prop :=
  SeqShiftEq x (liminfTail x)

private lemma measurableSet_inTailClass : MeasurableSet {x : Seq | inTailClass x} := by
  have hset : {x : Seq | inTailClass x} =
      ⋃ a : ℕ, ⋃ b : ℕ, ⋂ k : ℕ, {x : Seq | x (k + a) = liminfTail x (k + b)} := by
    ext x
    simp [inTailClass, SeqShiftEq]
  rw [hset]
  refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
    MeasurableSet.iInter fun k => ?_
  exact measurableSet_eq_fun (measurable_pi_apply (k + a)) (measurable_liminfTail_apply (k + b))

private lemma exists_match (x : Seq) (n : ℕ) :
    ∃ k : ℕ, ∀ i < n, x (k + i) = liminfTail x i := by
  obtain ⟨k, _, hk⟩ := liminfTail_infinitely_often x n 0
  exact ⟨k, hk⟩

private noncomputable def firstMatch (x : Seq) (n : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_match x n)

private lemma firstMatch_spec (x : Seq) (n : ℕ) :
    ∀ i < n, x (firstMatch x n + i) = liminfTail x i := by
  classical
  exact Nat.find_spec (exists_match x n)

private lemma firstMatch_min (x : Seq) (n : ℕ) {k : ℕ}
    (hk : ∀ i < n, x (k + i) = liminfTail x i) : firstMatch x n ≤ k := by
  classical
  exact Nat.find_min' (exists_match x n) hk

private lemma measurable_firstMatch (n : ℕ) : Measurable (fun x : Seq => firstMatch x n) := by
  refine measurable_to_countable' fun k => ?_
  have hset : (fun x : Seq => firstMatch x n) ⁻¹' {k} =
      (⋂ i : Fin n, {x : Seq | x (k + i.1) = liminfTail x i.1}) ∩
      (⋂ j : Fin k, ⋃ i : Fin n, {x : Seq | x (j.1 + i.1) ≠ liminfTail x i.1}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨fun i => h ▸ firstMatch_spec x n i.1 i.2, fun j => ?_⟩
      by_contra hcon
      push Not at hcon
      have hle : firstMatch x n ≤ j.1 := firstMatch_min x n fun i hi => hcon ⟨i, hi⟩
      omega
    · rintro ⟨hk, hlt⟩
      have hle : firstMatch x n ≤ k := firstMatch_min x n fun i hi => hk ⟨i, hi⟩
      by_contra hne
      have hlt' : firstMatch x n < k := lt_of_le_of_ne hle hne
      obtain ⟨i, hi⟩ := hlt ⟨firstMatch x n, hlt'⟩
      exact hi (firstMatch_spec x n i.1 i.2)
  rw [hset]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun i => ?_
    exact measurableSet_eq_fun (measurable_pi_apply (k + i.1)) (measurable_liminfTail_apply i.1)
  · refine MeasurableSet.iInter fun j => MeasurableSet.iUnion fun i => ?_
    exact (measurableSet_eq_fun (measurable_pi_apply (j.1 + i.1))
      (measurable_liminfTail_apply i.1)).compl

private noncomputable def reduceSeq (x : Seq) (n : ℕ) : Seq := by
  classical
  exact if inTailClass x then liminfTail x else fun i => x (i + firstMatch x n)

private lemma measurable_reduceSeq : Measurable reduceSeq := by
  refine measurable_pi_iff.mpr fun n => measurable_pi_iff.mpr fun m => ?_
  classical
  have hfun : (fun x : Seq => reduceSeq x n m) =
      fun x => if inTailClass x then liminfTail x m else x (m + firstMatch x n) := by
    funext x
    simp only [reduceSeq]
    split_ifs <;> rfl
  rw [hfun]
  refine Measurable.ite measurableSet_inTailClass (measurable_liminfTail_apply m) ?_
  refine measurable_to_bool _ ?_
  have hset : {x : Seq | x (m + firstMatch x n) = false} =
      ⋃ k : ℕ, ((fun x : Seq => firstMatch x n) ⁻¹' {k}) ∩ {x : Seq | x (m + k) = false} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · intro h
      exact ⟨firstMatch x n, rfl, h⟩
    · rintro ⟨k, rfl, h⟩
      exact h
  rw [hset]
  refine MeasurableSet.iUnion fun k => MeasurableSet.inter ?_ ?_
  · exact measurable_firstMatch n (MeasurableSet.singleton k)
  · exact measurableSet_eq_fun (measurable_pi_apply (m + k)) measurable_const

private lemma reduceSeq_shiftEq (x : Seq) (n : ℕ) : SeqShiftEq x (reduceSeq x n) := by
  classical
  simp only [reduceSeq]
  split_ifs with h
  · exact h
  · refine ⟨firstMatch x n, 0, fun k => ?_⟩
    simp

private lemma tailEquivalent_reduceSeq_iff (x y : Seq) :
    SeqShiftEq x y ↔ TailEquivalent (reduceSeq x) (reduceSeq y) := by
  constructor
  · intro hxy
    have hL : liminfTail x = liminfTail y := liminfTail_shift_invariant hxy
    have hQ : inTailClass x ↔ inTailClass y := by
      simp only [inTailClass, hL]
      exact ⟨fun h => seqShiftEq_trans (seqShiftEq_symm hxy) h,
        fun h => seqShiftEq_trans hxy h⟩
    classical
    by_cases hx : inTailClass x
    · have hy : inTailClass y := hQ.mp hx
      refine ⟨0, fun k => ?_⟩
      simp [reduceSeq, hx, hy, hL]
    · have hy : ¬ inTailClass y := mt hQ.mpr hx
      obtain ⟨a, b, hab⟩ := hxy
      have hx_diff : ∀ i : Fin a, ∃ m : ℕ, x (i.1 + m) ≠ liminfTail x m := by
        intro i
        by_contra hcon
        push Not at hcon
        apply hx
        exact ⟨i.1, 0, fun k => by simpa [Nat.add_comm] using hcon k⟩
      have hy_diff : ∀ j : Fin b, ∃ r : ℕ, y (j.1 + r) ≠ liminfTail y r := by
        intro j
        by_contra hcon
        push Not at hcon
        apply hy
        exact ⟨j.1, 0, fun k => by simpa [Nat.add_comm] using hcon k⟩
      let mx : Fin a → ℕ := fun i => Classical.choose (hx_diff i)
      let my : Fin b → ℕ := fun j => Classical.choose (hy_diff j)
      let N : ℕ := (Finset.univ.sup mx + 1) + (Finset.univ.sup my + 1)
      refine ⟨N, fun k => ?_⟩
      let n := N + k
      have hkx_ge : a ≤ firstMatch x n := by
        by_contra hlt
        push Not at hlt
        let i : Fin a := ⟨firstMatch x n, hlt⟩
        have hmi : mx i < n := by
          have hle : mx i ≤ Finset.univ.sup mx := Finset.le_sup (Finset.mem_univ i)
          omega
        exact Classical.choose_spec (hx_diff i) (firstMatch_spec x n (mx i) hmi)
      have hky_ge : b ≤ firstMatch y n := by
        by_contra hlt
        push Not at hlt
        let j : Fin b := ⟨firstMatch y n, hlt⟩
        have hmj : my j < n := by
          have hle : my j ≤ Finset.univ.sup my := Finset.le_sup (Finset.mem_univ j)
          omega
        exact Classical.choose_spec (hy_diff j) (firstMatch_spec y n (my j) hmj)
      have htx_le_ty : firstMatch x n - a ≤ firstMatch y n - b := by
        have hmatch_x : ∀ i < n, x ((firstMatch y n - b + a) + i) = liminfTail x i := by
          intro i hi
          have e1 : (firstMatch y n - b + a) + i = (firstMatch y n - b + i) + a := by omega
          have e2 : (firstMatch y n - b + i) + b = firstMatch y n + i := by omega
          rw [e1, hab (firstMatch y n - b + i), e2, firstMatch_spec y n i hi, ← hL]
        have hmin := firstMatch_min x n hmatch_x
        omega
      have hty_le_tx : firstMatch y n - b ≤ firstMatch x n - a := by
        have hmatch_y : ∀ i < n, y ((firstMatch x n - a + b) + i) = liminfTail y i := by
          intro i hi
          have e1 : (firstMatch x n - a + b) + i = (firstMatch x n - a + i) + b := by omega
          have e2 : (firstMatch x n - a + i) + a = firstMatch x n + i := by omega
          rw [e1, ← hab (firstMatch x n - a + i), e2, firstMatch_spec x n i hi, hL]
        have hmin := firstMatch_min y n hmatch_y
        omega
      have hteq : firstMatch x n - a = firstMatch y n - b := le_antisymm htx_le_ty hty_le_tx
      simp only [reduceSeq, hx, hy, ↓reduceIte]
      funext i
      have e1 : i + firstMatch x n = (i + (firstMatch x n - a)) + a := by omega
      have e2 : (i + (firstMatch x n - a)) + b = i + firstMatch y n := by omega
      rw [e1, hab (i + (firstMatch x n - a)), e2]
  · rintro ⟨N, hN⟩
    have hEq : reduceSeq x N = reduceSeq y N := by simpa using hN 0
    have hx := reduceSeq_shiftEq x N
    have hy := reduceSeq_shiftEq y N
    rw [hEq] at hx
    exact seqShiftEq_trans hx (seqShiftEq_symm hy)

end OMA.P_arxiv_2611_20267_R2_H1

theorem OMA.solution : OMA.R_arxiv_2611_20267_R2.H1 := by
  refine ⟨fun x => OMA.P_arxiv_2611_20267_R2_H1.reduceSeq (OMA.P_arxiv_2611_20267_R2_H1.toSeq x),
    OMA.P_arxiv_2611_20267_R2_H1.measurable_reduceSeq.comp
      OMA.P_arxiv_2611_20267_R2_H1.measurable_toSeq, fun x y => ?_⟩
  rw [OMA.P_arxiv_2611_20267_R2_H1.shiftEquivalent_iff_seqShiftEq]
  exact OMA.P_arxiv_2611_20267_R2_H1.tailEquivalent_reduceSeq_iff _ _
