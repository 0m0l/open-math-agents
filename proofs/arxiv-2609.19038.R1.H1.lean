import OMAReductions.R_arxiv_2609_19038_R1

-- Credit: @dynamicwebpaige

/-!
# Proof of `arxiv-2609.19038.R1.H1`: KST Borel 3-coloring compression for `n = 1`

Given a Polish space `X`, a Borel function `f : X → X`, and a finite Borel `k`-coloring `c` of
the functional graph `G_f = generatedGraph (fun _ : Fin 1 => f)`, we construct a Borel 3-coloring
of `G_f`:
1. On `preFixSet f = {x | ∃ j, f^[j] x ∈ fixSet f}` (which is Borel and both forward- and
   backward-`f`-invariant), we color each point by the parity of its hitting time to `fixSet f`,
   using only colors `0` and `1`.
2. On the complementary invariant Borel set `A = (preFixSet f)ᶜ`, no orbit ever reaches a fixed
   point, so `c x ≠ c (f x)` everywhere on `A`. By pigeonhole on `Fin k`, every `x ∈ A` visits
   some color infinitely often along its forward orbit; taking `indepTarget f c` to be the Borel
   set of points `x ∈ A` whose current color `c x` equals the least color occurring infinitely
   often on the orbit of `x` yields a Borel independent cofinal set `S ⊆ A`. Coloring `S` by `2`
   and `A \ S` by alternating colors `0, 1` according to the parity of the hitting time to `S`
   gives a proper Borel 3-coloring on `A`.
3. Gluing across the invariant Borel partition `(preFixSet f, A)` yields a total proper Borel
   3-coloring of `G_f`.
-/

namespace OMAProof.BorelColor

open OMA.S_arxiv_2609_19038 OMA.R_arxiv_2609_19038_R1

private lemma adj_single_iff {X : Type*} (f : X → X) {x y : X} :
    (generatedGraph (fun _ : Fin 1 => f)).Adj x y ↔ x ≠ y ∧ (f x = y ∨ f y = x) := by
  simp [generatedGraph, SimpleGraph.fromRel_adj]

private lemma adj_self_apply {X : Type*} (f : X → X) {x : X} (hne : f x ≠ x) :
    (generatedGraph (fun _ : Fin 1 => f)).Adj x (f x) :=
  (adj_single_iff f).mpr ⟨hne.symm, Or.inl rfl⟩

/-! ### Hitting times and Borel level sets -/

private def hitSet {X : Type*} (f : X → X) (T : Set X) : Set X :=
  {x | ∃ j : ℕ, f^[j] x ∈ T}

private noncomputable def hitTime {X : Type*} (f : X → X) (T : Set X) (x : X) : ℕ := by
  classical
  exact if h : ∃ j : ℕ, f^[j] x ∈ T then Nat.find h else 0

private lemma hitTime_eq_iff {X : Type*} (f : X → X) (T : Set X) {x : X}
    (hx : x ∈ hitSet f T) (j : ℕ) :
    hitTime f T x = j ↔ f^[j] x ∈ T ∧ ∀ i < j, f^[i] x ∉ T := by
  classical
  have hdef : hitTime f T x = Nat.find hx := dif_pos hx
  rw [hdef]
  constructor
  · rintro rfl
    exact ⟨Nat.find_spec hx, fun i hi => Nat.find_min hx hi⟩
  · rintro ⟨hj, hmin⟩
    exact le_antisymm (Nat.find_min' hx hj)
      (not_lt.mp fun hlt => hmin (Nat.find hx) hlt (Nat.find_spec hx))

private lemma hitTime_eq_zero_iff {X : Type*} (f : X → X) (T : Set X) {x : X}
    (hx : x ∈ hitSet f T) :
    hitTime f T x = 0 ↔ x ∈ T := by
  rw [hitTime_eq_iff f T hx 0]
  simp

private lemma hitTime_step {X : Type*} (f : X → X) (T : Set X) {x : X}
    (hx : x ∈ hitSet f T) (hxT : x ∉ T) :
    f x ∈ hitSet f T ∧ hitTime f T x = hitTime f T (f x) + 1 := by
  have hpos : hitTime f T x ≠ 0 := by
    rw [ne_eq, hitTime_eq_zero_iff f T hx]
    exact hxT
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hspec := (hitTime_eq_iff f T hx (m + 1)).mp hm
  have hfx_hit : f x ∈ hitSet f T :=
    ⟨m, by simpa only [Function.iterate_succ_apply] using hspec.1⟩
  have hfx_time : hitTime f T (f x) = m := by
    rw [hitTime_eq_iff f T hfx_hit m]
    refine ⟨by simpa only [Function.iterate_succ_apply] using hspec.1, fun i hi => ?_⟩
    simpa only [Function.iterate_succ_apply] using hspec.2 (i + 1) (Nat.succ_lt_succ hi)
  exact ⟨hfx_hit, hm.trans (congrArg (· + 1) hfx_time.symm)⟩

private lemma measurableSet_hitTime_eq {X : Type*} [MeasurableSpace X]
    {f : X → X} (hf : Measurable f) {D T : Set X}
    (hD : MeasurableSet D) (hT : MeasurableSet T) (hsub : D ⊆ hitSet f T) (j : ℕ) :
    MeasurableSet (D ∩ {x | hitTime f T x = j}) := by
  have heq : D ∩ {x | hitTime f T x = j} =
      D ∩ ((f^[j]) ⁻¹' T \ ⋃ i : Fin j, (f^[i.val]) ⁻¹' T) := by
    ext x
    constructor
    · rintro ⟨hxD, htj⟩
      obtain ⟨hj, hmin⟩ := (hitTime_eq_iff f T (hsub hxD) j).mp htj
      refine ⟨hxD, hj, ?_⟩
      simp only [Set.mem_iUnion, Set.mem_preimage, not_exists]
      intro i
      exact hmin i.val i.isLt
    · rintro ⟨hxD, hj, hmin⟩
      simp only [Set.mem_iUnion, Set.mem_preimage, not_exists] at hmin
      refine ⟨hxD, (hitTime_eq_iff f T (hsub hxD) j).mpr ⟨hj, fun i hi => hmin ⟨i, hi⟩⟩⟩
  rw [heq]
  exact hD.inter ((hT.preimage (hf.iterate j)).diff
    (MeasurableSet.iUnion fun i => hT.preimage (hf.iterate i.val)))

private lemma measurableSet_comp_hitTime_eq {X : Type*} [MeasurableSpace X] {k : ℕ}
    {f : X → X} (hf : Measurable f) {D T : Set X}
    (hD : MeasurableSet D) (hT : MeasurableSet T) (hsub : D ⊆ hitSet f T)
    (g : ℕ → Fin k) (a : Fin k) :
    MeasurableSet (D ∩ {x | g (hitTime f T x) = a}) := by
  have heq : D ∩ {x | g (hitTime f T x) = a} =
      ⋃ j : ℕ, if g j = a then D ∩ {x | hitTime f T x = j} else ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hxD, hga⟩
      refine ⟨hitTime f T x, ?_⟩
      simp [hga, hxD]
    · rintro ⟨j, hj⟩
      by_cases hga : g j = a
      · simp only [hga, ↓reduceIte, Set.mem_inter_iff, Set.mem_ofPred_eq] at hj
        exact ⟨hj.1, hj.2.symm ▸ hga⟩
      · simp [hga] at hj
  rw [heq]
  refine MeasurableSet.iUnion fun j => ?_
  by_cases hga : g j = a
  · simp only [hga, ↓reduceIte]
    exact measurableSet_hitTime_eq hf hD hT hsub j
  · simp [hga]

/-! ### Step 1: Points eventually hitting a fixed point -/

private def fixSet {X : Type*} (f : X → X) : Set X :=
  {x | f x = x}

private def preFixSet {X : Type*} (f : X → X) : Set X :=
  hitSet f (fixSet f)

private lemma mem_preFixSet_apply_iff {X : Type*} (f : X → X) (x : X) :
    f x ∈ preFixSet f ↔ x ∈ preFixSet f := by
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j + 1, by simpa only [Function.iterate_succ_apply] using hj⟩
  · rintro ⟨j, hj⟩
    cases j with
    | zero =>
      have hx : f x = x := hj
      exact ⟨0, by simp [fixSet, hx]⟩
    | succ m =>
      exact ⟨m, by simpa only [Function.iterate_succ_apply] using hj⟩

private lemma measurableSet_preFixSet {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    {f : X → X} (hf : Measurable f) :
    MeasurableSet (preFixSet f) := by
  have hfix : MeasurableSet (fixSet f) := measurableSet_eq_fun hf measurable_id
  have heq : preFixSet f = ⋃ j : ℕ, (f^[j]) ⁻¹' (fixSet f) := by
    ext x
    simp [preFixSet, hitSet]
  rw [heq]
  exact MeasurableSet.iUnion fun j => hfix.preimage (hf.iterate j)

private def codeFix (t : ℕ) : Fin 3 :=
  ⟨t % 2, by omega⟩

private lemma codeFix_ne_succ (m : ℕ) : codeFix (m + 1) ≠ codeFix m := by
  intro h
  have hv := congrArg Fin.val h
  simp only [codeFix] at hv
  omega

/-! ### Step 2: Independent cofinal Borel set on `(preFixSet f)ᶜ` -/

private def infOften {X : Type*} {k : ℕ} (f : X → X) (c : X → Fin k) (a : Fin k) : Set X :=
  (preFixSet f)ᶜ ∩ ⋂ N : ℕ, ⋃ m : ℕ, (f^[N + m]) ⁻¹' {x | c x = a}

private lemma measurableSet_infOften {X : Type*} [MeasurableSpace X] [MeasurableEq X] {k : ℕ}
    {f : X → X} (hf : Measurable f) {c : X → Fin k}
    (hc : ∀ a, MeasurableSet {x | c x = a}) (a : Fin k) :
    MeasurableSet (infOften f c a) :=
  (measurableSet_preFixSet hf).compl.inter
    (MeasurableSet.iInter fun N =>
      MeasurableSet.iUnion fun m => (hc a).preimage (hf.iterate (N + m)))

private lemma mem_infOften_apply_iff {X : Type*} {k : ℕ} (f : X → X) (c : X → Fin k)
    (a : Fin k) (x : X) :
    f x ∈ infOften f c a ↔ x ∈ infOften f c a := by
  simp only [infOften, Set.mem_inter_iff, Set.mem_compl_iff, mem_preFixSet_apply_iff,
    Set.mem_iInter, Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq]
  refine and_congr_right fun _ => ⟨fun h N => ?_, fun h N => ?_⟩
  · obtain ⟨m, hm⟩ := h N
    refine ⟨m + 1, ?_⟩
    have hiter : f^[N + (m + 1)] x = f^[N + m] (f x) := by
      rw [← Nat.add_assoc, Function.iterate_succ_apply]
    rwa [hiter]
  · obtain ⟨m, hm⟩ := h (N + 1)
    refine ⟨m, ?_⟩
    have hiter : f^[N + 1 + m] x = f^[N + m] (f x) := by
      have hidx : N + 1 + m = (N + m) + 1 := by omega
      rw [hidx, Function.iterate_succ_apply]
    rwa [← hiter]

private lemma mem_infOften_iterate_iff {X : Type*} {k : ℕ} (f : X → X) (c : X → Fin k)
    (a : Fin k) (j : ℕ) (x : X) :
    f^[j] x ∈ infOften f c a ↔ x ∈ infOften f c a := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, mem_infOften_apply_iff]

private lemma exists_mem_infOften {X : Type*} {k : ℕ} (f : X → X) (c : X → Fin k)
    {x : X} (hx : x ∉ preFixSet f) :
    ∃ a : Fin k, x ∈ infOften f c a := by
  by_contra hnone
  push Not at hnone
  have hfin : ∀ a : Fin k, ∃ N : ℕ, ∀ m : ℕ, c (f^[N + m] x) ≠ a := by
    intro a
    have hna := hnone a
    simp only [infOften, Set.mem_inter_iff, Set.mem_compl_iff, hx, not_false_eq_true,
      true_and, Set.mem_iInter, Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq,
      not_forall, not_exists] at hna
    exact hna
  choose N hN using hfin
  let M : ℕ := Finset.univ.sup N
  let a₀ : Fin k := c (f^[M] x)
  have hle : N a₀ ≤ M := Finset.le_sup (Finset.mem_univ a₀)
  have hne := hN a₀ (M - N a₀)
  rw [Nat.add_sub_cancel' hle] at hne
  exact hne rfl

private def indepTarget {X : Type*} {k : ℕ} (f : X → X) (c : X → Fin k) : Set X :=
  ⋃ a : Fin k,
    (infOften f c a \ ⋃ b : Fin k, if b < a then infOften f c b else ∅) ∩ {x | c x = a}

private lemma measurableSet_indepTarget {X : Type*} [MeasurableSpace X] [MeasurableEq X] {k : ℕ}
    {f : X → X} (hf : Measurable f) {c : X → Fin k}
    (hc : ∀ a, MeasurableSet {x | c x = a}) :
    MeasurableSet (indepTarget f c) := by
  unfold indepTarget
  refine MeasurableSet.iUnion fun a => ?_
  refine ((measurableSet_infOften hf hc a).diff ?_).inter (hc a)
  refine MeasurableSet.iUnion fun b => ?_
  by_cases hba : b < a
  · simp only [hba, ↓reduceIte]
    exact measurableSet_infOften hf hc b
  · simp only [hba, ↓reduceIte, MeasurableSet.empty]

private lemma mem_indepTarget_iff {X : Type*} {k : ℕ} (f : X → X) (c : X → Fin k) (x : X) :
    x ∈ indepTarget f c ↔
      ∃ a : Fin k, x ∈ infOften f c a ∧ (∀ b : Fin k, b < a → x ∉ infOften f c b) ∧ c x = a := by
  simp only [indepTarget, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_sdiff, not_exists,
    Set.mem_ofPred_eq, and_assoc]
  refine exists_congr fun a => and_congr_right fun _ => and_congr_left fun _ => ?_
  constructor
  · intro h b hba
    have hb := h b
    simpa only [hba, ↓reduceIte] using hb
  · intro h b
    by_cases hba : b < a
    · simp only [hba, ↓reduceIte]
      exact h b hba
    · simp [hba]

private lemma indepTarget_independent {X : Type*} {k : ℕ} (f : X → X)
    (c : (generatedGraph (fun _ : Fin 1 => f)).Coloring (Fin k))
    {x : X} (hx : x ∈ indepTarget f c) :
    f x ∉ indepTarget f c := by
  intro hfx
  obtain ⟨a₁, hx₁, hmin₁, hcx⟩ := (mem_indepTarget_iff f c x).mp hx
  obtain ⟨a₂, hfx₂, hmin₂, hcfx⟩ := (mem_indepTarget_iff f c (f x)).mp hfx
  have hx₂ : x ∈ infOften f c a₂ := (mem_infOften_apply_iff f c a₂ x).mp hfx₂
  have hfx₁ : f x ∈ infOften f c a₁ := (mem_infOften_apply_iff f c a₁ x).mpr hx₁
  have haeq : a₁ = a₂ := by
    rcases lt_trichotomy a₁ a₂ with hlt | heq | hgt
    · exact False.elim (hmin₂ a₁ hlt hfx₁)
    · exact heq
    · exact False.elim (hmin₁ a₂ hgt hx₂)
  have hne : f x ≠ x := fun hfix => hx₁.1 ⟨0, hfix⟩
  have hcolne : c x ≠ c (f x) := c.valid (adj_self_apply f hne)
  exact hcolne (hcx.trans (haeq.trans hcfx.symm))

private lemma indepTarget_cofinal {X : Type*} {k : ℕ} (f : X → X) (c : X → Fin k)
    {x : X} (hx : x ∉ preFixSet f) :
    x ∈ hitSet f (indepTarget f c) := by
  classical
  have hex : ∃ i : ℕ, ∃ hi : i < k, x ∈ infOften f c ⟨i, hi⟩ := by
    obtain ⟨a, ha⟩ := exists_mem_infOften f c hx
    exact ⟨a.val, a.isLt, ha⟩
  let i₀ : ℕ := Nat.find hex
  obtain ⟨hi₀, hx_inf⟩ := Nat.find_spec hex
  let a₀ : Fin k := ⟨i₀, hi₀⟩
  have hmin : ∀ b : Fin k, b < a₀ → x ∉ infOften f c b := by
    intro b hlt hmem
    have hlt_nat : b.val < i₀ := hlt
    exact Nat.find_min hex hlt_nat ⟨b.isLt, hmem⟩
  have h0 := hx_inf.2
  simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq] at h0
  obtain ⟨m, hm⟩ := h0 0
  simp only [zero_add] at hm
  refine ⟨m, (mem_indepTarget_iff f c (f^[m] x)).mpr ⟨a₀, ?_, ?_, hm⟩⟩
  · exact (mem_infOften_iterate_iff f c a₀ m x).mpr hx_inf
  · intro b hlt hmem
    exact hmin b hlt ((mem_infOften_iterate_iff f c b m x).mp hmem)

private def codeA (t : ℕ) : Fin 3 :=
  if t = 0 then ⟨2, by omega⟩
  else if t % 2 = 1 then ⟨0, by omega⟩
  else ⟨1, by omega⟩

private lemma codeA_zero_ne {t : ℕ} (ht : t ≠ 0) : codeA 0 ≠ codeA t := by
  simp only [codeA, ↓reduceIte, ht]
  split_ifs <;> intro h <;> have hv := congrArg Fin.val h <;> simp at hv

private lemma codeA_succ_ne (m : ℕ) : codeA (m + 1) ≠ codeA m := by
  simp only [codeA]
  split_ifs <;> intro h <;> have hv := congrArg Fin.val h <;> simp at hv <;> omega

end OMAProof.BorelColor

open OMA.S_arxiv_2609_19038 OMA.R_arxiv_2609_19038_R1 OMAProof.BorelColor in
theorem OMA.solution : OMA.R_arxiv_2609_19038_R1.H1 := by
  intro X _ _ _ _ f hf hcol
  rcases hcol with ⟨k, c, hc⟩
  have hFixMeas : MeasurableSet (fixSet f) := measurableSet_eq_fun hf measurable_id
  have hPreMeas : MeasurableSet (preFixSet f) := measurableSet_preFixSet hf
  have hTargetMeas : MeasurableSet (indepTarget f c) := measurableSet_indepTarget hf hc
  have hsubA : (preFixSet f)ᶜ ⊆ hitSet f (indepTarget f c) := fun x hx =>
    indepTarget_cofinal f c hx
  refine admitsBorelColoring_of_invariant_partition (S := preFixSet f) ?_
    (c₁ := fun x => codeFix (hitTime f (fixSet f) x))
    (c₂ := fun x => codeA (hitTime f (indepTarget f c) x))
    ?_ ?_ ?_ ?_
  · intro x hx y hy hxy
    rw [adj_single_iff] at hxy
    rcases hxy.2 with rfl | rfl
    · exact hy ((mem_preFixSet_apply_iff f x).mpr hx)
    · exact hy ((mem_preFixSet_apply_iff f y).mp hx)
  · intro x hx y hy hxy
    rw [adj_single_iff] at hxy
    rcases hxy with ⟨hne, rfl | rfl⟩
    · have hxnot : x ∉ fixSet f := hne.symm
      rw [(hitTime_step f (fixSet f) hx hxnot).2]
      exact codeFix_ne_succ _
    · have hynot : y ∉ fixSet f := hne
      rw [(hitTime_step f (fixSet f) hy hynot).2]
      exact (codeFix_ne_succ _).symm
  · intro x hx y hy hxy
    have hstep : ∀ z, z ∉ preFixSet f →
        codeA (hitTime f (indepTarget f c) z) ≠ codeA (hitTime f (indepTarget f c) (f z)) := by
      intro z hz
      have hzhit : z ∈ hitSet f (indepTarget f c) := hsubA hz
      have hfz : f z ∉ preFixSet f := by
        rwa [mem_preFixSet_apply_iff]
      have hfzhit : f z ∈ hitSet f (indepTarget f c) := hsubA hfz
      by_cases hzS : z ∈ indepTarget f c
      · have ht0 : hitTime f (indepTarget f c) z = 0 :=
          (hitTime_eq_zero_iff f (indepTarget f c) hzhit).mpr hzS
        have hfznot : f z ∉ indepTarget f c := indepTarget_independent f c hzS
        have htne : hitTime f (indepTarget f c) (f z) ≠ 0 := by
          rw [ne_eq, hitTime_eq_zero_iff f (indepTarget f c) hfzhit]
          exact hfznot
        rw [ht0]
        exact codeA_zero_ne htne
      · rw [(hitTime_step f (indepTarget f c) hzhit hzS).2]
        exact codeA_succ_ne _
    rw [adj_single_iff] at hxy
    rcases hxy with ⟨_, rfl | rfl⟩
    · exact hstep x hx
    · exact (hstep y hy).symm
  · intro a
    exact measurableSet_comp_hitTime_eq hf hPreMeas hFixMeas Set.Subset.rfl codeFix a
  · intro a
    exact measurableSet_comp_hitTime_eq hf hPreMeas.compl hTargetMeas hsubA codeA a
