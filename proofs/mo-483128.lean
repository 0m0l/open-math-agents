import OMAStatements.S_mo_483128

open OMA.S_mo_483128
open Set
open scoped BigOperators

namespace OMA.P_mo_483128

noncomputable abbrev X : CompactANR where
  carrier := unitInterval
  compact := inferInstance
  neighborhoodRetract := by
    intro Y inst e he
    let v : C(unitInterval, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
    obtain ⟨g, hg⟩ := v.exists_extension' he
    refine ⟨univ, fun _ => mem_univ _, isOpen_univ, ?_⟩
    refine ⟨⟨fun y => projIcc 0 1 zero_le_one (g y), continuous_projIcc.comp
      (g.continuous.comp continuous_subtype_val)⟩, fun x => ?_⟩
    change projIcc 0 1 zero_le_one (g (e x)) = x
    rw [show g (e x) = (x : ℝ) from congrFun hg x]
    exact projIcc_of_mem _ x.property

noncomputable def q (x : ℝ) := x * Real.cos (Real.pi / x)

lemma cq : Continuous q := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun y hy => ?_⟩
    simp only [q, zero_mul, Real.dist_eq, sub_zero] at *
    exact lt_of_le_of_lt (by rw [abs_mul]; simpa using
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (Real.pi / y)) (abs_nonneg y)) hy
  · exact continuousAt_id.mul (Real.continuous_cos.continuousAt.comp
      (continuousAt_const.div continuousAt_id hx))

noncomputable def f : C(X.carrier, X.carrier) :=
  ⟨fun x => projIcc 0 1 zero_le_one ((x : ℝ) + q x),
    continuous_projIcc.comp (continuous_subtype_val.add (cq.comp continuous_subtype_val))⟩

noncomputable def a (i : ℕ) : ℝ := 1 / (2 * (i : ℝ) + 4)
noncomputable def b (i : ℕ) : ℝ := 1 / (2 * (i : ℝ) + 3)
lemma bounds (i : ℕ) : 0 < a i ∧ a i < b i ∧ b i < 1 := by
  have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg _
  refine ⟨by unfold a; positivity, ?_, ?_⟩
  · unfold a b
    exact (div_lt_div_iff₀ (by positivity) (by positivity)).2 (by linarith)
  · unfold b
    exact (div_lt_iff₀ (by positivity)).2 (by linarith)

def V (i : ℕ) : Set X.carrier := Subtype.val ⁻¹' Ioo (a i) (b i)

lemma pos_at (i : ℕ) (x : X.carrier) (hx : (x : ℝ) = a i) : (x : ℝ) < (f x : unitInterval).val := by
  have hc : Real.cos (Real.pi / a i) = 1 := by
    rw [show Real.pi / a i = ((i+2 : ℕ) : ℝ) * (2 * Real.pi) by
      unfold a; push_cast; field_simp; ring]
    exact Real.cos_nat_mul_two_pi _
  change (x : ℝ) < max 0 (min 1 ((x : ℝ) + q x))
  rw [hx, q, hc, mul_one]
  have h := bounds i
  exact lt_of_lt_of_le (lt_min (by linarith [h.2.1, h.2.2]) (by linarith [h.1])) (le_max_right _ _)

lemma neg_at (i : ℕ) (x : X.carrier) (hx : (x : ℝ) = b i) : (f x : unitInterval).val < (x : ℝ) := by
  have hc : Real.cos (Real.pi / b i) = -1 := by
    rw [show Real.pi / b i = ((i+1 : ℕ) : ℝ) * (2 * Real.pi) + Real.pi by
      unfold b; push_cast; field_simp; ring]
    exact Real.cos_nat_mul_two_pi_add_pi _
  change max 0 (min 1 ((x : ℝ) + q x)) < (x : ℝ)
  rw [hx, q, hc]
  have h := bounds i
  simp only [mul_neg_one, add_neg_cancel, min_eq_right zero_le_one, max_self]
  linarith [h.1, h.2.1]

lemma bdry (i : ℕ) (x : X.carrier) (hx : x ∈ frontier (V i)) :
    (x : ℝ) = a i ∨ (x : ℝ) = b i := by
  have h := continuous_subtype_val.frontier_preimage_subset (Ioo (a i) (b i)) hx
  change (x : ℝ) ∈ frontier (Ioo (a i) (b i)) at h
  rw [frontier_Ioo (bounds i).2.1] at h
  simpa using h

lemma adm (i : ℕ) : Admissible f (V i) := by
  refine ⟨isOpen_Ioo.preimage continuous_subtype_val, fun x hx he => ?_⟩
  rcases bdry i x hx with h | h
  · exact (ne_of_lt (pos_at i x h)) (congrArg Subtype.val he.symm)
  · exact (ne_of_lt (neg_at i x h)) (congrArg Subtype.val he)

noncomputable def K := AddSubgroup.closure {r | IndexRelation r}

lemma rel {r : IndexExpression} (h : IndexRelation r) : r ∈ K :=
  AddSubgroup.subset_closure h

lemma localIndex (i : ℕ) : HasIndex ⟨X, f, V i, adm i⟩ 1 := by
  have hi := bounds i
  let p : unitInterval := ⟨(a i + b i) / 2, by constructor <;> linarith [hi.1, hi.2.1, hi.2.2]⟩
  let H : C(unitInterval × X.carrier, X.carrier) :=
    ⟨fun z => ⟨(1 - (z.1 : ℝ)) * (f z.2 : unitInterval).val + (z.1 : ℝ) * p.val, by
      have ht := z.1.property
      have hf := (f z.2 : unitInterval).property
      have hp := p.property
      exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hf.1) (mul_nonneg ht.1 hp.1),
        by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hf.2),
          mul_nonneg ht.1 (sub_nonneg.mpr hp.2)]⟩⟩, by
      apply Continuous.subtype_mk
      have ct : Continuous (fun z : unitInterval × X.carrier => (z.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have cf : Continuous (fun z : unitInterval × X.carrier => (f z.2 : unitInterval).val) :=
        (continuous_subtype_val.comp f.continuous).comp continuous_snd
      exact ((continuous_const.sub ct).mul cf).add (ct.mul continuous_const)⟩
  have hH (t : unitInterval) : Admissible (homotopySlice H t) (V i) := by
    refine ⟨(adm i).1, fun x hx he => ?_⟩
    have ht := t.property
    have he' := congrArg Subtype.val he
    change (1 - (t : ℝ)) * (f x : unitInterval).val + (t : ℝ) * p.val = (x : ℝ) at he'
    rcases bdry i x hx with h | h
    · have h₁ := pos_at i x h
      have h₂ : (x : ℝ) < p.val := by change (x : ℝ) < (a i + b i)/2; linarith [hi.2.1]
      by_cases hz : (t : ℝ) = 0
      · rw [hz] at he'; linarith
      · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h₁.le),
          mul_pos (lt_of_le_of_ne ht.1 (Ne.symm hz)) (sub_pos.mpr h₂)]
    · have h₁ := neg_at i x h
      have h₂ : p.val < (x : ℝ) := by change (a i + b i)/2 < (x : ℝ); linarith [hi.2.1]
      by_cases hz : (t : ℝ) = 0
      · rw [hz] at he'; linarith
      · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h₁.le),
          mul_pos (lt_of_le_of_ne ht.1 (Ne.symm hz)) (sub_pos.mpr h₂)]
  have h0 : homotopySlice H 0 = f := by ext x; simp [homotopySlice, H]
  have h1 : homotopySlice H 1 = ContinuousMap.const X.carrier p := by
    ext x; simp [homotopySlice, H]
  have hA : indexSymbol ⟨X, homotopySlice H 0, V i, hH 0⟩ = indexSymbol ⟨X, f, V i, adm i⟩ := by congr 2
  have hp : p ∈ V i := by change a i < (a i+b i)/2 ∧ (a i+b i)/2 < b i; constructor <;> linarith [hi.2.1]
  have hn : Admissible (ContinuousMap.const X.carrier p) (V i) := h1 ▸ hH 1
  have hB : indexSymbol ⟨X, homotopySlice H 1, V i, hH 1⟩ =
      indexSymbol ⟨X, ContinuousMap.const X.carrier p, V i, hn⟩ := by congr 2
  have hR := rel (.homotopy H (V i) hH)
  rw [hA, hB] at hR
  have hN := rel (.normalization p (V i) hn hp)
  have hS := K.add_mem hR hN
  unfold HasIndex
  change _ ∈ K
  convert hS using 1 <;> abel

lemma sep {i j : ℕ} (h : i < j) : b j < a i := by
  have hi : (i : ℝ) < j := by exact_mod_cast h
  have hgap : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i + 1 ≤ j from h)
  unfold a b
  exact (div_lt_div_iff₀ (by positivity) (by positivity)).2 (by linarith)

end OMA.P_mo_483128

open OMA.P_mo_483128

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483128.main) := by
  classical
  intro h
  obtain ⟨M, hM⟩ := h X f
  let k := M.natAbs
  let W : Fin k → Set X.carrier := fun i => V i
  let U := ⋃ i, W i
  have ho : IsOpen U := isOpen_iUnion (fun i => (adm i).1)
  have hU : Admissible f U := by
    refine ⟨ho, fun x hx he => ?_⟩
    rw [frontier, ho.interior_eq, mem_sdiff, closure_iUnion_of_finite] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx.1
    apply (adm i).2 x _ he
    rw [frontier, (adm i).1.interior_eq]
    exact ⟨hi, fun hm => hx.2 (mem_iUnion.mpr ⟨i, hm⟩)⟩
  have hd : Pairwise fun i j => Disjoint (W i) (W j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hx hy
    change a i < (x : ℝ) ∧ (x : ℝ) < b i at hx
    change a j < (x : ℝ) ∧ (x : ℝ) < b j at hy
    rcases lt_or_gt_of_ne hij with h | h
    · linarith [sep (show i.val < j.val from h), hx.1, hy.2]
    · linarith [sep (show j.val < i.val from h), hy.1, hx.2]
  have hr := rel (.additivity hU k W (fun i => adm i)
    (fun i => subset_iUnion W i) hd (fun x hx _ => mem_iUnion.mp hx))
  have hs : ∑ i : Fin k, (indexSymbol ⟨X, f, W i, adm i⟩ - integerSymbol 1) ∈ K :=
    K.sum_mem (fun i _ => localIndex i)
  rw [Finset.sum_sub_distrib] at hs
  have hh := K.add_mem hr hs
  have hi : ∑ _i : Fin k, integerSymbol 1 = integerSymbol (k : ℤ) := by
    simp [integerSymbol]
  rw [hi] at hh
  have hI : HasIndex ⟨X, f, U, hU⟩ (k : ℤ) := by
    unfold HasIndex
    change _ ∈ K
    simpa only [sub_add_sub_cancel] using hh
  have hbound := hM U hU k hI
  have hh' : M ≤ (k : ℤ) := by simpa [k, Int.natCast_natAbs] using le_abs_self M
  have hk : 0 ≤ (k : ℤ) := Int.natCast_nonneg _
  rw [abs_of_nonneg hk] at hbound
  omega
