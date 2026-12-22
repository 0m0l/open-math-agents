import OMAReductions.R_oeis_a345257_R1_H3_R1
open OMA.S_oeis_a345257 MeasureTheory
open scoped ENNReal
namespace HatApprox

def pref (n : ℕ) (x : Hats) : Fin n → Bool := fun i => x i.val

private lemma finiteData {K : Set (Hats × ℕ)} (hc : IsCompact K)
    (hu : ∀ x ∈ K, ∀ y ∈ K, x.1 = y.1 → x.2 = y.2) :
    ∃ m : ℕ, ∀ n ≥ m, ∃ f : (Fin n → Bool) → Fin n,
      ∀ x ∈ K, (f (pref n x.1)).val = x.2 := by
  classical
  let B (n : ℕ) : Set ((Hats × ℕ) × (Hats × ℕ)) :=
    (K ×ˢ K) ∩ {p | pref n p.1.1 = pref n p.2.1 ∧ (p.1.2 ≠ p.2.2 ∨ n ≤ p.1.2)}
  have closed (n : ℕ) : IsClosed (B n) := by
    apply (hc.prod hc).isClosed.inter
    apply IsClosed.inter
    · apply isClosed_eq <;> unfold pref <;> fun_prop
    · exact (isClosed_discrete {p : ℕ × ℕ | p.1 ≠ p.2 ∨ n ≤ p.1}).preimage
        (show Continuous (fun p : (Hats × ℕ) × (Hats × ℕ) => (p.1.2,p.2.2)) by fun_prop)
  have decr : Antitone B := by
    intro i j hij p hp
    refine ⟨hp.1, funext fun k => congrFun hp.2.1 (Fin.castLE hij k), ?_⟩
    exact hp.2.2.imp_right (hij.trans ·)
  have empty : ∃ m, ¬(B m).Nonempty := by
    by_contra! h
    obtain ⟨⟨x,y⟩,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed B
      (fun i => decr (Nat.le_succ i)) h
      ((hc.prod hc).of_isClosed_subset (closed 0) Set.inter_subset_left) closed
    have hh := Set.mem_iInter.mp hp
    have eq : x.1 = y.1 := funext fun i => congrFun (hh (i+1)).2.1 ⟨i,by omega⟩
    exact ((hh (x.2+1)).2.2.resolve_left
      (not_not.mpr (hu x (hh 0).1.1 y (hh 0).1.2 eq))).not_gt (Nat.lt_succ_self _)
  obtain ⟨m,hm⟩ := empty
  refine ⟨m+1, fun n hn => ?_⟩
  have aux (b : Fin n → Bool) : ∃ i : Fin n, ∀ x ∈ K, pref n x.1 = b → i.val = x.2 := by
    by_cases hx : ∃ x ∈ K, pref n x.1 = b
    · obtain ⟨x,hx,rfl⟩ := hx
      have lt : x.2 < n := lt_of_not_ge fun h =>
        hm ⟨(x,x), decr (show m ≤ n by omega) ⟨⟨hx,hx⟩,rfl,Or.inr h⟩⟩
      exact ⟨⟨_,lt⟩, fun y hy he => by
        by_contra h
        exact hm ⟨(x,y), decr (show m ≤ n by omega) ⟨⟨hx,hy⟩,he.symm,Or.inl h⟩⟩⟩
    exact ⟨⟨0, by omega⟩, fun x h e => (hx ⟨x,h,e⟩).elim⟩
  choose f hf using aux
  exact ⟨f, fun x hx => hf _ x hx rfl⟩

private lemma cylinder {n : ℕ} (b : Fin n → Bool) :
    hatLaw {x | pref n x = b} = (2 : ℝ≥0∞)⁻¹ ^ n := by
  let t : ℕ → Set Bool := fun i => if h : i < n then {b ⟨i,h⟩} else Set.univ
  have e : {x | pref n x = b} = Set.pi (Finset.range n) t := by
    ext x
    constructor
    · intro hx i hi
      have h := Finset.mem_range.mp hi
      simpa [t,h,pref] using congrFun (show pref n x = b from hx) ⟨i,h⟩
    · intro hx
      exact funext fun i => by simpa [t,i.isLt,pref] using hx i.val (Finset.mem_range.mpr i.isLt)
  rw [e, hatLaw, Measure.infinitePi_pi _ (fun _ _ => (Set.to_countable _).measurableSet)]
  trans ∏ _i ∈ Finset.range n, (2 : ℝ≥0∞)⁻¹
  · refine Finset.prod_congr rfl fun i hi => ?_
    simp [t, Finset.mem_range.mp hi, PMF.uniformOfFintype_apply]
  simp

local instance : IsProbabilityMeasure hatLaw := by unfold hatLaw; infer_instance

private lemma countBound {n : ℕ} (S : Finset ((Fin n → Bool) × (Fin n → Bool))) :
    (hatLaw.prod hatLaw) {p | (pref n p.1, pref n p.2) ∈ S} ≤ (S.card : ℝ≥0∞) / 4 ^ n := by
  let C := fun b : (Fin n → Bool) × (Fin n → Bool) =>
    {x | pref n x = b.1} ×ˢ {x | pref n x = b.2}
  refine (measure_mono ?_).trans ((measure_biUnion_finset_le S C).trans ?_)
  · intro p hp
    exact Set.mem_iUnion₂.mpr ⟨_,hp,rfl,rfl⟩
  · simp only [C, Measure.prod_prod, cylinder, ← mul_pow]
    simp [← ENNReal.mul_inv (a := 2) (b := 2) (by norm_num) (by norm_num), div_eq_mul_inv, ENNReal.inv_pow, show (2:ℝ≥0∞)*2=4 by norm_num]


end HatApprox

open HatApprox

theorem OMA.solution : OMA.R_oeis_a345257_R1_H3_R1.H1 := by
  classical
  intro a b ha hb ε hε
  let _ : IsProbabilityMeasure hatLaw := by unfold hatLaw; infer_instance
  let μ := hatLaw.prod hatLaw
  let F : Hats × Hats → (Hats × ℕ) × (Hats × ℕ) :=
    fun p => ((p.2,a p.2),(p.1,b p.1))
  have hf : Measurable F :=
    (measurable_snd.prodMk (ha.comp measurable_snd)).prodMk
      (measurable_fst.prodMk (hb.comp measurable_fst))
  let A : Set ((Hats × ℕ) × (Hats × ℕ)) :=
    {p | a p.1.1 = p.1.2 ∧ b p.2.1 = p.2.2 ∧
         p.2.1 p.1.2 = true ∧ p.1.1 p.2.2 = true}
  have ev : Measurable (fun p : Hats × ℕ => p.1 p.2) :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply i
  have hm : MeasurableSet A := by
    refine (measurableSet_eq_fun (ha.comp measurable_fst.fst) measurable_fst.snd).inter ?_
    refine (measurableSet_eq_fun (hb.comp measurable_snd.fst) measurable_snd.snd).inter ?_
    exact (measurableSet_eq_fun (ev.comp (measurable_snd.fst.prodMk measurable_fst.snd))
      measurable_const).inter (measurableSet_eq_fun
        (ev.comp (measurable_fst.fst.prodMk measurable_snd.snd)) measurable_const)
  have _ : Measure.Regular (μ.map F) :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  obtain ⟨K,hsub,hc,hlt⟩ := hm.exists_isCompact_lt_add (measure_ne_top (μ.map F) A) hε.ne'
  rw [Measure.map_apply hf hm, Measure.map_apply hf hc.isClosed.measurableSet] at hlt
  have he : winProbability a b = μ (F ⁻¹' A) := by simp [winProbability, μ, F, A, Set.preimage]
  obtain ⟨m,hm⟩ := finiteData (hc.image continuous_fst) (by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ e
    exact (hsub hx).1.symm.trans ((congrArg a e).trans (hsub hy).1))
  obtain ⟨l,hl⟩ := finiteData (hc.image continuous_snd) (by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ e
    exact (hsub hx).2.1.symm.trans ((congrArg b e).trans (hsub hy).2.1))
  let n := max m l
  obtain ⟨f,hf'⟩ := hm n (le_max_left _ _)
  obtain ⟨g,hg'⟩ := hl n (le_max_right _ _)
  refine ⟨n,f,g, he.le.trans (hlt.le.trans (add_le_add ((measure_mono ?_).trans
    (countBound _)) le_rfl))⟩
  intro p hp
  have e1 : (f (pref n p.2)).val = a p.2 := hf' _ ⟨F p,hp,rfl⟩
  have e2 : (g (pref n p.1)).val = b p.1 := hg' _ ⟨F p,hp,rfl⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  change p.1 (f (pref n p.2)).val = true ∧ p.2 (g (pref n p.1)).val = true
  rw [e1,e2]
  exact (hsub hp).2.2
