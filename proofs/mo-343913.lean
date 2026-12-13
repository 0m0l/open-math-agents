import OMAStatements.S_mo_343913

-- Adapted from the Apache-2.0 open batch PR #192093 by xor2k.

open Set

namespace OMA.ParametrisedInverse

private abbrev Code := List ℕ → ℕ
private abbrev Label := List ℕ → Bool

/-- A node tests a coordinate, takes a complement or a countable union, or is false. -/
private def rule (x : Code) (v : ℕ → Bool) : ℕ → Prop
  | 0 => v 0 = false
  | 1 => ∃ n, v n = true
  | 2 => False
  | k + 3 => x (Denumerable.ofNat (List ℕ) k.unpair.1) = k.unpair.2

private def evaluates (c x : Code) (v : Label) : Prop :=
  ∀ p, v p = true ↔ rule x (fun n => v (p ++ [n])) (c p)

private def Represents (c : Code) (s : Set Code) : Prop :=
  ∀ x, ∃ v, (∀ w, evaluates c x w ↔ w = v) ∧ (v [] = true ↔ x ∈ s)

private noncomputable def truth (P : Prop) : Bool :=
  @decide P (Classical.propDecidable P)

@[simp] private lemma truth_true (P : Prop) : truth P = true ↔ P := by
  classical
  simp [truth]

@[simp] private lemma truth_false (P : Prop) : truth P = false ↔ ¬ P := by
  classical
  simp [truth]

private lemma bool_ext (a b : Bool) (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

private lemma represents_const (k : ℕ) (s : Set Code)
    (hk : ∀ x v, rule x v k ↔ x ∈ s) : Represents (fun _ => k) s := by
  intro x
  refine ⟨fun _ => truth (x ∈ s), ?_, truth_true _⟩
  intro w
  constructor
  · intro hw
    funext p
    exact bool_ext _ _ ((hw p).trans ((hk _ _).trans (truth_true _).symm))
  · rintro rfl p
    exact (truth_true _).trans (hk _ _).symm

private def graft {A : Type} (a : A) (f : ℕ → List ℕ → A) : List ℕ → A
  | [] => a
  | n :: p => f n p

private lemma evaluates_graft (x : Code) (k : ℕ) (c : ℕ → Code) (v : Label) :
    evaluates (graft k c) x v ↔
      (v [] = true ↔ rule x (fun n => v [n]) k) ∧
      ∀ n, evaluates (c n) x (fun p => v (n :: p)) := by
  constructor
  · intro h
    exact ⟨h [], fun n p => h (n :: p)⟩
  · rintro ⟨h₀, h⟩ (_ | ⟨n, p⟩)
    · exact h₀
    · exact h n p

private lemma represents_graft (k : ℕ) (c : ℕ → Code) (s : ℕ → Set Code) (t : Set Code)
    (hc : ∀ n, Represents (c n) (s n))
    (hk : ∀ x, rule x (fun n => truth (x ∈ s n)) k ↔ x ∈ t) :
    Represents (graft k c) t := by
  intro x
  choose v hv hr using fun n => hc n x
  have hroot (w : Label) (hw : ∀ n p, w (n :: p) = v n p) :
      rule x (fun n => w [n]) k ↔ x ∈ t := by
    have he : (fun n => w [n]) = fun n => truth (x ∈ s n) := by
      funext n
      rw [hw n []]
      exact bool_ext _ _ ((hr n).trans (truth_true _).symm)
    rw [he]
    exact hk x
  refine ⟨graft (truth (x ∈ t)) v, ?_, truth_true _⟩
  intro w
  rw [evaluates_graft]
  constructor
  · rintro ⟨hw₀, hw⟩
    have hs (n : ℕ) : (fun p => w (n :: p)) = v n := (hv n _).mp (hw n)
    have he (n : ℕ) (p : List ℕ) := congrFun (hs n) p
    funext p
    cases p with
    | nil => exact bool_ext _ _ (hw₀.trans ((hroot w he).trans (truth_true _).symm))
    | cons n p => exact he n p
  · rintro rfl
    exact ⟨(truth_true _).trans (hroot _ (fun _ _ => rfl)).symm,
      fun n => (hv n _).mpr rfl⟩

-- adapted from `represented_compl` in proofs/mo-136792.lean
private lemma represents_compl {c : Code} {s : Set Code} (hc : Represents c s) :
    Represents (graft 0 (fun _ => c)) sᶜ := by
  refine represents_graft 0 (fun _ => c) (fun _ => s) sᶜ (fun _ => hc) ?_
  intro x
  simp [rule]

-- adapted from `represented_iUnion` in proofs/mo-136792.lean
private lemma represents_iUnion {c : ℕ → Code} {s : ℕ → Set Code}
    (hc : ∀ n, Represents (c n) (s n)) : Represents (graft 1 c) (⋃ n, s n) := by
  refine represents_graft 1 c s (⋃ n, s n) hc ?_
  intro x
  simp [rule]

private lemma exists_code {s : Set Code} (hs : MeasurableSet s) : ∃ c, Represents c s := by
  classical
  let C : Set (Set Code) := {s | ∃ (p : List ℕ) (k : ℕ), s = {x : Code | x p = k}}
  have hgen : (inferInstance : MeasurableSpace Code) = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · rw [MeasurableSpace.pi_eq_generateFrom_projections]
      apply MeasurableSpace.generateFrom_le
      rintro _ ⟨p, A, _, rfl⟩
      have he : Function.eval p ⁻¹' A = ⋃ k : A, {x : Code | x p = k.1} := by
        ext x
        simp only [mem_preimage, Function.eval, mem_iUnion, mem_ofPred_eq, Subtype.exists]
        exact ⟨fun h => ⟨x p, h, rfl⟩, fun ⟨k, hk, he⟩ => he ▸ hk⟩
      rw [he]
      exact MeasurableSet.iUnion fun k =>
        MeasurableSpace.measurableSet_generateFrom ⟨p, k.1, rfl⟩
    · apply MeasurableSpace.generateFrom_le
      rintro _ ⟨p, k, rfl⟩
      exact ((measurable_pi_apply p : Measurable (fun x : Code => x p)).eq_const k).setOf
  have hs' : @MeasurableSet Code (MeasurableSpace.generateFrom C) s := hgen ▸ hs
  refine MeasurableSpace.generateFrom_induction C (fun s _ => ∃ c, Represents c s)
    ?_ ?_ ?_ ?_ s hs'
  · rintro _ ⟨p, k, rfl⟩ _
    refine ⟨_, represents_const (Nat.pair (Encodable.encode p) k + 3) _ ?_⟩
    intro x v
    simp [rule, Nat.unpair_pair, Denumerable.ofNat_encode]
  · exact ⟨_, represents_const 2 ∅ (fun _ _ => Iff.rfl)⟩
  · rintro s _ ⟨c, hc⟩
    exact ⟨_, represents_compl hc⟩
  · intro s _ h
    choose c hc using h
    exact ⟨_, represents_iUnion hc⟩

private lemma measurable_self_evaluation :
    Measurable (fun q : Code × Label => evaluates q.1 q.1 q.2) := by
  unfold evaluates
  refine Measurable.forall fun p => ?_
  have h : (fun q : Code × Label =>
      q.2 p = true ↔ rule q.1 (fun n => q.2 (p ++ [n])) (q.1 p)) =
      (fun q => ∃ k, q.1 p = k ∧
        (q.2 p = true ↔ rule q.1 (fun n => q.2 (p ++ [n])) k)) := by
    funext q
    exact propext ⟨fun h => ⟨q.1 p, rfl, h⟩, fun ⟨k, hk, h⟩ => hk ▸ h⟩
  rw [h]
  have hCode (p : List ℕ) : Measurable (fun q : Code × Label => q.1 p) :=
    measurable_fst.eval
  have hLabel (p : List ℕ) : Measurable (fun q : Code × Label => q.2 p) :=
    measurable_snd.eval
  refine Measurable.exists fun k =>
    ((hCode p).eq_const k).and (((hLabel p).eq_const true).iff ?_)
  match k with
  | 0 => exact (hLabel (p ++ [0])).eq_const false
  | 1 => exact Measurable.exists fun n => (hLabel (p ++ [n])).eq_const true
  | 2 => exact measurable_const
  | k + 3 => exact (hCode (Denumerable.ofNat (List ℕ) k.unpair.1)).eq_const _

private abbrev Parameter := {c : Code // ∃! v : Label, evaluates c c v}

private noncomputable def label (c : Parameter) : Label := c.2.exists.choose

private lemma evaluates_iff_label (c : Parameter) (v : Label) :
    evaluates c.1 c.1 v ↔ v = label c :=
  ⟨fun h => c.2.unique h c.2.exists.choose_spec,
    fun h => h.symm ▸ c.2.exists.choose_spec⟩

private lemma measurable_label_graph :
    Measurable (fun q : Parameter × Label => q.2 = label q.1) := by
  simp_rw [← evaluates_iff_label]
  exact measurable_self_evaluation.comp
    ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)

/-- A measurable root value would give a code that accepts its own code precisely when it rejects it. -/
private lemma not_measurable_label : ¬ Measurable label := by
  intro hm
  have h : MeasurableSet {c : Parameter | label c [] ≠ true} :=
    ((hm.eval (a := [])).eq_const true).not.setOf
  obtain ⟨s, hs, he⟩ := MeasurableSpace.measurableSet_comap.mp h
  obtain ⟨c, hc⟩ := exists_code hs
  obtain ⟨v, hv, hr⟩ := hc c
  let q : Parameter := ⟨c, ⟨v, (hv v).mpr rfl, fun w hw => (hv w).mp hw⟩⟩
  have hq : v = label q := (evaluates_iff_label q v).mp ((hv v).mpr rfl)
  have hd : c ∈ s ↔ label q [] ≠ true := by
    change q ∈ (Subtype.val ⁻¹' s) ↔ q ∈ {c : Parameter | label c [] ≠ true}
    rw [he]
  rw [hq] at hr
  by_cases h : label q [] = true
  · exact hd.mp (hr.mp h) h
  · exact h (hr.mpr (hd.mpr h))

private abbrev Carrier := Label × ℤ

private def zeroLabel : Label := fun _ => false

private def lane (v : Label) (n : ℤ) : Label := if n < 0 then zeroLabel else v

/-- Shift down by one along the sequence whose negative part is fixed and whose nonnegative
part has label `v`, fixing every other point. -/
private noncomputable def shift (v : Label) : Carrier ≃ Carrier := by
  classical
  exact
    { toFun := fun q => if q.1 = lane v q.2 then (lane v (q.2 - 1), q.2 - 1) else q
      invFun := fun q => if q.1 = lane v q.2 then (lane v (q.2 + 1), q.2 + 1) else q
      left_inv := by
        rintro ⟨w, n⟩
        dsimp
        by_cases h : w = lane v n <;> simp [h]
      right_inv := by
        rintro ⟨w, n⟩
        dsimp
        by_cases h : w = lane v n <;> simp [h] }

private lemma measurable_shift :
    Measurable (fun q : Parameter × Carrier => shift (label q.1) q.2) := by
  classical
  have hV : Measurable (fun q : Parameter × Carrier => q.2.1) :=
    measurable_fst.comp measurable_snd
  have hN : Measurable (fun q : Parameter × Carrier => q.2.2) :=
    measurable_snd.comp measurable_snd
  have hGraph : Measurable (fun q : Parameter × Carrier => q.2.1 = label q.1) :=
    measurable_label_graph.comp (measurable_fst.prodMk hV)
  have hNeg : Measurable (fun q : Parameter × Carrier => q.2.2 < 0) :=
    hN.lt measurable_const
  have hLane : MeasurableSet {q : Parameter × Carrier | q.2.1 = lane (label q.1) q.2.2} := by
    convert ((hNeg.and (hV.eq_const zeroLabel)).or (hNeg.not.and hGraph)).setOf using 1
    ext q
    by_cases hn : q.2.2 < 0
    · simp [lane, hn, not_le.mpr hn]
    · simp [lane, hn, not_lt.mp hn]
  have hShift : Measurable (fun q : Parameter × Carrier =>
      if q.2.1 = lane (label q.1) q.2.2 then
        (if q.2.2 = 0 then zeroLabel else q.2.1, q.2.2 - 1)
      else q.2) :=
    Measurable.ite hLane
      ((Measurable.ite (hN.eq_const 0).setOf measurable_const hV).prodMk
        (hN.sub measurable_const)) measurable_snd
  convert hShift using 1
  funext q
  change (if q.2.1 = lane (label q.1) q.2.2 then _ else _) = _
  split_ifs with h hzero
  · simp [hzero, lane]
  · rw [h]
    have hsign : q.2.2 - 1 < 0 ↔ q.2.2 < 0 := by omega
    simp [lane, hsign]
  · rfl

private lemma not_countable_label : ¬ Countable Label := by
  intro h
  obtain ⟨f, hf⟩ := exists_surjective_nat Label
  let v : Label := fun
    | [n] => !(f n [n])
    | _ => false
  obtain ⟨n, hn⟩ := hf v
  have he := congrFun hn [n]
  change f n [n] = !(f n [n]) at he
  cases h : f n [n] <;> simp [h] at he

private abbrev Interval := Set.Icc (0 : ℝ) 1

private noncomputable def intervalEquiv : Interval ≃ᵐ Carrier := by
  letI : StandardBorelSpace Interval := measurableSet_Icc.standardBorel
  refine PolishSpace.measurableEquivOfNotCountable ?_ ?_
  · intro h
    have hz := (countable_coe_iff.mp h).measure_zero MeasureTheory.volume
    rw [Real.volume_Icc] at hz
    norm_num at hz
  · intro h
    have hfst : Function.Surjective (Prod.fst : Carrier → Label) :=
      fun v => ⟨(v, 0), rfl⟩
    exact not_countable_label hfst.countable

private lemma shift_inverse_marker (v : Label) :
    (shift v).symm (zeroLabel, -1) = (v, 0) := by
  classical
  change (if zeroLabel = lane v (-1) then (lane v ((-1 : ℤ) + 1), (-1 : ℤ) + 1)
    else (zeroLabel, -1)) = (v, 0)
  norm_num [lane]

private noncomputable def family (e : Interval ≃ᵐ Carrier) (c : Parameter) :
    Interval ≃ Interval :=
  e.toEquiv.trans ((shift (label c)).trans e.symm.toEquiv)

private lemma measurable_family (e : Interval ≃ᵐ Carrier) :
    Measurable (fun q : Parameter × Interval => family e q.1 q.2) := by
  have he : Measurable (fun q : Parameter × Interval => (q.1, e q.2)) :=
    measurable_fst.prodMk (e.measurable.comp measurable_snd)
  exact e.symm.measurable.comp (measurable_shift.comp he)

private lemma family_inverse_marker (e : Interval ≃ᵐ Carrier) (c : Parameter) :
    e ((family e c).symm (e.symm (zeroLabel, -1))) = (label c, 0) := by
  rw [← shift_inverse_marker]
  apply (shift (label c)).injective
  rw [Equiv.apply_symm_apply]
  have h := (family e c).apply_symm_apply (e.symm (zeroLabel, -1))
  change e.symm (shift (label c) (e ((family e c).symm (e.symm (zeroLabel, -1))))) =
    e.symm (zeroLabel, -1) at h
  exact e.symm.injective h

private lemma counterexample : type_of% @OMA.S_mo_343913.main := by
  intro h
  let e := intervalEquiv
  let y : Interval := e.symm (zeroLabel, -1)
  have hi : Measurable (fun q : Parameter × Interval => (family e q.1).symm q.2) :=
    h Parameter (family e) (measurable_family e)
  have hy : Measurable (fun c : Parameter => (c, y)) :=
    measurable_id.prodMk measurable_const
  apply not_measurable_label
  intro s hs
  have hfst : MeasurableSet ((Prod.fst : Carrier → Label) ⁻¹' s) :=
    measurable_fst hs
  have hMeas := hy (hi (e.measurable hfst))
  have he : (fun c : Parameter => (c, y)) ⁻¹'
      ((fun q : Parameter × Interval => (family e q.1).symm q.2) ⁻¹'
        (e ⁻¹' ((Prod.fst : Carrier → Label) ⁻¹' s))) = label ⁻¹' s := by
    ext c
    change (e ((family e c).symm y)).1 ∈ s ↔ label c ∈ s
    exact Iff.of_eq (congrArg (fun q : Carrier => q.1 ∈ s) (family_inverse_marker e c))
  exact he ▸ hMeas

end OMA.ParametrisedInverse

theorem OMA.solution : type_of% @OMA.S_mo_343913.main := by
  exact OMA.ParametrisedInverse.counterexample
