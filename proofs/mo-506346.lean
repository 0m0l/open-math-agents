import OMAStatements.S_mo_506346

open OMA.S_mo_506346
open Topology Set
open scoped BigOperators ENNReal

namespace OMA.P_mo_506346

lemma chart_eq {n : ℕ} (i j : Fin (n + 1)) (b c : Base n)
    (x y : ℝ) (u v : Circle) :
    chart i (b, x, u) = chart j (c, y, v) ↔
      b = c ∧ cuts b i = cuts b j ∧ y = x + (gapSum b j - gapSum b i) ∧ u = v := by
  constructor
  · intro h
    have hk : chartKey ⟨i, (b, x, u)⟩ = chartKey ⟨j, (c, y, v)⟩ :=
      Quotient.exact h
    have hb : b = c := congrArg Prod.fst hk
    subst c
    refine ⟨rfl, congrArg (fun p => p.2.1) hk, ?_, congrArg (fun p => p.2.2.2) hk⟩
    have hx : x - gapSum b i = y - gapSum b j := congrArg (fun p => p.2.2.1) hk
    linarith
  · rintro ⟨rfl, hc, hx, rfl⟩
    apply Quotient.sound
    change (b, cuts b i, x - gapSum b i, u) = (b, cuts b j, y - gapSum b j, u)
    have he : x - gapSum b i = y - gapSum b j := by linarith
    rw [hc, he]

lemma cuts_eq_iff {n : ℕ} (b : Base n) (i j : Fin (n + 1)) :
    cuts b i = cuts b j ↔ ∀ k : Fin n, b k = ⊤ → (k.castSucc < i ↔ k.castSucc < j) := by
  constructor
  · intro h k hk
    have hm := Set.ext_iff.mp h k
    simpa [cuts, hk] using hm
  · intro h
    ext k
    by_cases hk : b k = ⊤
    · simpa [cuts, hk] using h k hk
    · simp [cuts, hk]

def Overlap {n : ℕ} (i j : Fin (n + 1)) : Set (Chart n) :=
  {p | cuts p.1 i = cuts p.1 j}

noncomputable def move {n : ℕ} (i j : Fin (n + 1)) (p : Chart n) : Chart n :=
  (p.1, p.2.1 + (gapSum p.1 j - gapSum p.1 i), p.2.2)

lemma open_overlap {n : ℕ} (i j : Fin (n + 1)) : IsOpen (Overlap i j) := by
  classical
  let D := {k : Fin n // ¬ (k.castSucc < i ↔ k.castSucc < j)}
  have h : Overlap i j = ⋂ k : D, {p : Chart n | p.1 k.val ≠ ⊤} := by
    ext p
    simp only [Overlap, mem_ofPred_eq, mem_iInter, cuts_eq_iff]
    constructor
    · exact fun hp k hk => k.property (hp k.val hk)
    · intro hp k hk
      by_contra hdiff
      exact hp ⟨k, hdiff⟩ hk
  rw [h]
  apply isOpen_iInter_of_finite
  intro k
  have hcont : Continuous (fun p : Chart n => p.1 k.val) :=
    (continuous_apply k.val).comp continuous_fst
  exact ENNReal.isOpen_ne_top.preimage hcont

lemma continuousOn_move {n : ℕ} (i j : Fin (n + 1)) :
    ContinuousOn (move i j) (Overlap i j) := by
  have hsum : ContinuousOn (fun p : Chart n => gapSum p.1 j - gapSum p.1 i)
      (Overlap i j) := by
    simp only [gapSum, ← Finset.sum_sub_distrib]
    apply continuousOn_finsetSum
    intro k _
    have hcont : Continuous (fun p : Chart n => p.1 k) :=
      (continuous_apply k).comp continuous_fst
    by_cases hj : k.castSucc < j <;> by_cases hi : k.castSucc < i
    · simpa [hi, hj] using (continuousOn_const (c := (0 : ℝ))
        (s := Overlap i j))
    · simp only [hi, hj, if_true, if_false, sub_zero]
      exact ENNReal.continuousOn_toReal.comp hcont.continuousOn
        (fun p hp hk => hi (((cuts_eq_iff _ _ _).mp hp k hk).mpr hj))
    · simp only [hi, hj, if_true, if_false, zero_sub]
      exact (ENNReal.continuousOn_toReal.comp hcont.continuousOn
        (fun p hp hk => hj (((cuts_eq_iff _ _ _).mp hp k hk).mp hi))).neg
    · simpa [hi, hj] using (continuousOn_const (c := (0 : ℝ))
        (s := Overlap i j))
  exact continuous_fst.continuousOn.prodMk
    ((continuous_snd.fst.continuousOn.add hsum).prodMk continuous_snd.snd.continuousOn)

lemma openEmbedding_chart {n : ℕ} (i : Fin (n + 1)) : IsOpenEmbedding (@chart n i) := by
  refine .of_continuous_injective_isOpenMap
    (continuous_quotient_mk'.comp continuous_sigmaMk) ?_ ?_
  · rintro ⟨b, x, u⟩ ⟨c, y, v⟩ h
    obtain ⟨rfl, _, hx, rfl⟩ := (chart_eq i i b c x y u v).mp h
    simp at hx
    rw [hx]
  · intro s hs
    rw [← (isQuotientMap_quotient_mk' (s := chartSetoid n)).isCoinducing.isOpen_preimage,
      isOpen_sigma_iff]
    intro j
    change IsOpen (chart j ⁻¹' (chart i '' s))
    have he : chart j ⁻¹' (chart i '' s) = Overlap j i ∩ move j i ⁻¹' s := by
      ext p
      obtain ⟨b, x, u⟩ := p
      constructor
      · rintro ⟨⟨c, y, v⟩, hmem, hchart⟩
        obtain ⟨rfl, hc, hy, rfl⟩ := (chart_eq j i b c x y u v).mp hchart.symm
        refine ⟨hc, ?_⟩
        change (b, x + (gapSum b i - gapSum b j), u) ∈ s
        rwa [← hy]
      · rintro ⟨hc, hm⟩
        exact ⟨move j i (b, x, u), hm,
          ((chart_eq j i b b x _ u u).mpr ⟨rfl, hc, rfl, rfl⟩).symm⟩
    rw [he]
    exact (continuousOn_move j i).isOpen_inter_preimage (open_overlap j i) hs

lemma adjacent_order {n : ℕ} (k l : Fin n) :
    l.castSucc < k.succ ↔ l.castSucc < k.castSucc ∨ l = k := by
  change l.val < k.val + 1 ↔ l.val < k.val ∨ l = k
  rw [← Fin.val_inj]
  omega

lemma adjacent_cuts {n : ℕ} (b : Base n) (k : Fin n) :
    cuts b k.castSucc = cuts b k.succ ↔ b k ≠ ⊤ := by
  rw [cuts_eq_iff]
  constructor
  · intro h hk
    simpa [adjacent_order] using h k hk
  · intro h l hl
    have hne : l ≠ k := fun he => h (he ▸ hl)
    simp only [adjacent_order, hne, or_false]

lemma adjacent_gapSum {n : ℕ} (b : Base n) (k : Fin n) :
    gapSum b k.succ - gapSum b k.castSucc = (b k).toReal := by
  classical
  simp only [gapSum, ← Finset.sum_sub_distrib, adjacent_order]
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    simp [hl]
  · simp

lemma project_continuous (n : ℕ) : Continuous (@project n) := by
  exact (continuous_sigma fun _ => continuous_fst).quotient_lift _

lemma chart_cover {n : ℕ} (z : Total n) :
    ∃ (i : Fin (n + 1)) (p : Cylinder), z = chart i (project z, p) := by
  induction z using Quotient.inductionOn with
  | _ p => exact ⟨p.1, p.2.2, rfl⟩

noncomputable def zeroAngle : ZeroTotal → Circle :=
  Quotient.lift Prod.snd fun _ _ ⟨_, _, h⟩ => h

def zeroSection (u : Circle) : ZeroTotal := Quotient.mk _ (0, u)

noncomputable def zeroHomeo : ZeroTotal ≃ₜ Circle where
  toFun := zeroAngle
  invFun := zeroSection
  left_inv z := by
    induction z using Quotient.inductionOn with
    | _ p =>
      exact Quotient.sound ⟨p.1, zero_add _, rfl⟩
  right_inv _ := rfl
  continuous_toFun := continuous_snd.quotient_lift _
  continuous_invFun := continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)

lemma oneHomeo :
    ∃ e : Cylinder ≃ₜ Total 0, ∀ p : Cylinder, e p = chart 0 ((fun k => Fin.elim0 k), p) := by
  let g : Cylinder ≃ₜ Chart 0 := (Homeomorph.uniqueProd (Base 0) Cylinder).symm
  let f : Cylinder → Total 0 := chart 0 ∘ g
  have hf : IsOpenEmbedding f := (openEmbedding_chart 0).comp g.isOpenEmbedding
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨i, p, he⟩ := chart_cover z
    refine ⟨p, ?_⟩
    have hi : i = 0 := by
      apply Fin.ext
      have hi := i.isLt
      change i.val < 1 at hi
      change i.val = 0
      omega
    have hg : g p = (project z, p) := Prod.ext (Subsingleton.elim _ _) rfl
    simpa only [f, Function.comp_apply, hg, hi] using he.symm
  let e := (Equiv.ofBijective f ⟨hf.injective, hs⟩).toHomeomorphOfContinuousOpen
    hf.continuous hf.isOpenMap
  refine ⟨e, fun p => ?_⟩
  change chart 0 (g p) = _
  rfl

end OMA.P_mo_506346

open OMA.P_mo_506346 in
theorem OMA.solution : type_of% @OMA.S_mo_506346.main := by
  refine ⟨⟨zeroHomeo, fun _ => rfl⟩, oneHomeo, fun n =>
    ⟨project_continuous n, openEmbedding_chart, chart_cover, chart_eq, ?_⟩⟩
  intro b k
  refine ⟨adjacent_cuts b k, ?_, ?_⟩
  · intro hk x u
    exact (chart_eq _ _ _ _ _ _ _ _).mpr
      ⟨rfl, (adjacent_cuts b k).mpr hk, by rw [adjacent_gapSum], rfl⟩
  · rw [chart_eq, adjacent_cuts, adjacent_gapSum]
    simp only [true_and, zero_add, eq_comm (a := (0 : ℝ)), ENNReal.toReal_eq_zero_iff]
    constructor
    · rintro ⟨hk, h | h⟩
      · exact h
      · exact (hk h).elim
    · intro h
      simp [h]
