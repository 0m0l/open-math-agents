import OMAStatements.S_mo_334904

open OMA.S_mo_334904
open scoped Manifold ContDiff Topology
open Filter Set Complex

namespace OMA.P_mo_334904

abbrev V := EuclideanSpace ℝ (Fin 1)
abbrev T := Circle × Circle
noncomputable abbrev J := 𝓘(ℝ, V × V)

noncomputable instance : ChartedSpace (V × V) T := prodChartedSpace V Circle V Circle

noncomputable instance : LieGroup J ∞ T := by
  rw [J, modelWithCornersSelf_prod]
  exact Prod.instLieGroup (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V))
    (G := Circle) (G' := Circle) (n := ∞)

noncomputable abbrev A := SmoothAut (G := T) J

noncomputable def shear (k : ℤ) : A := by
  let e : MulAut T :=
    { toFun := fun p => (p.1 * p.2 ^ k, p.2)
      invFun := fun p => (p.1 * p.2 ^ (-k), p.2)
      left_inv := by intro p; ext <;> simp [mul_assoc, zpow_neg]
      right_inv := by intro p; ext <;> simp [mul_assoc, zpow_neg]
      map_mul' := by intro p q; ext <;> simp [mul_zpow, mul_assoc, mul_left_comm, mul_comm] }
  refine ⟨e, ?_⟩
  have hs (l : ℤ) : ContMDiff J (𝓘(ℝ, V)) ∞ (fun p : T => p.2 ^ l) := by
    rw [J, modelWithCornersSelf_prod]
    have hs' : ContMDiff (𝓘(ℝ, V).prod 𝓘(ℝ, V)) (𝓘(ℝ, V)) ∞ (fun p : T => p.2) := contMDiff_snd
    cases l with
    | ofNat n => simpa using hs'.pow n
    | negSucc n => simpa only [zpow_negSucc] using (hs'.pow (n+1)).inv
  have h (l : ℤ) : ContMDiff J J ∞ (fun p : T => (p.1 * p.2 ^ l, p.2)) := by
    rw [J, modelWithCornersSelf_prod] at *
    exact (contMDiff_fst.mul (hs l)).prodMk contMDiff_snd
  exact ⟨h k, h (-k)⟩

noncomputable def swap : A := by
  refine ⟨(MulEquiv.prodComm : MulAut T), ?_, ?_⟩ <;>
    rw [J, modelWithCornersSelf_prod] <;> exact contMDiff_snd.prodMk contMDiff_fst

noncomputable def U : Ultrafilter ℝ := Ultrafilter.of (𝓝[≠] (0 : ℝ))

noncomputable def X (f : A) (t : ℝ) : ℝ := arg ((f.val (Circle.exp t, 1)).1 : ℂ)
noncomputable def Y (f : A) (t : ℝ) : ℝ := arg ((f.val (Circle.exp t, 1)).2 : ℂ)

lemma limits (f : A) : Tendsto (X f) (↑U) (𝓝 0) ∧ Tendsto (Y f) (↑U) (𝓝 0) := by
  have hh : Continuous (fun t : ℝ => f.val (Circle.exp t, 1)) :=
    (show ContMDiff J J ∞ f.val from
      (show ContMDiff J J ∞ f.val ∧ ContMDiff J J ∞ f.val.symm from f.property).1).continuous.comp
      (Circle.exp.continuous.prodMk continuous_const)
  have ht : Tendsto (fun t : ℝ => f.val (Circle.exp t, 1)) (↑U) (𝓝 (1 : T)) := by
    have h := hh.continuousAt (x := 0)
    change Tendsto _ (𝓝 0) (𝓝 (f.val (Circle.exp 0, 1))) at h
    rw [show f.val (Circle.exp 0, 1) = 1 by rw [Circle.exp_zero]; exact f.val.map_one] at h
    exact h.mono_left ((Ultrafilter.of_le _).trans nhdsWithin_le_nhds)
  have hc : ContinuousAt arg (1 : ℂ) := continuousAt_arg one_mem_slitPlane
  have cv : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
  constructor
  · have h := hc.tendsto.comp (cv.continuousAt (x := (1 : Circle))).tendsto
    have h' := h.comp ((continuous_fst.continuousAt (x := (1 : T))).tendsto.comp ht)
    unfold X
    simpa only [Function.comp_def, Prod.fst_one, Circle.coe_one, arg_one] using h'
  · have h := hc.tendsto.comp (cv.continuousAt (x := (1 : Circle))).tendsto
    have h' := h.comp ((continuous_snd.continuousAt (x := (1 : T))).tendsto.comp ht)
    unfold Y
    simpa only [Function.comp_def, Prod.snd_one, Circle.coe_one, arg_one] using h'

lemma nonzero (f : A) : ∀ᶠ t in U, X f t ≠ 0 ∨ Y f t ≠ 0 := by
  have ht : ∀ᶠ (t : ℝ) in U, t ≠ 0 := (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)).filter_mono (Ultrafilter.of_le _)
  have hs : ∀ᶠ t in U, |t| < Real.pi :=
    ((tendsto_id.mono_left ((Ultrafilter.of_le _).trans nhdsWithin_le_nhds)).abs).eventually_lt_const (by simpa using Real.pi_pos)
  filter_upwards [ht, hs] with t ht hs
  by_contra! h
  have he : f.val (Circle.exp t, 1) = 1 := by
    apply Prod.ext
    · exact Circle.arg_eq_zero.mp h.1
    · exact Circle.arg_eq_zero.mp h.2
  have he' : (Circle.exp t, (1 : Circle)) = 1 := f.val.injective (he.trans f.val.map_one.symm)
  have hz : Circle.exp t = 1 := congrArg Prod.fst he'
  have ha := Circle.arg_exp (abs_lt.mp hs).1 (abs_lt.mp hs).2.le
  rw [hz] at ha
  exact ht (by simpa using ha.symm)

lemma shear_coords (k : ℤ) (f : A) :
    ∀ᶠ t in U, X (shear k * f) t = X f t + (k : ℝ) * Y f t ∧
      Y (shear k * f) t = Y f t := by
  have h := (limits f).1.add (tendsto_const_nhds.mul (limits f).2 : Tendsto (fun t => (k : ℝ) * Y f t) (↑U) (𝓝 ((k : ℝ) * 0)))
  have hh : Tendsto (fun t => X f t + (k : ℝ) * Y f t) (↑U) (𝓝 0) := by simpa using h
  have hs := hh.abs.eventually_lt_const (by simpa using Real.pi_pos)
  filter_upwards [hs] with t ht
  constructor
  · change arg (((f.val (Circle.exp t, 1)).1 * (f.val (Circle.exp t, 1)).2 ^ k : Circle) : ℂ) = _
    convert Circle.arg_exp (abs_lt.mp ht).1 (abs_lt.mp ht).2.le using 2
    rw [Circle.exp_add, Circle.exp_intCast_mul]
    simp [X, Y]
  · rfl

lemma transport {K L : Type*} [Group K] [Group L] (e : K ≃* L)
    (h : DiscreteAmenable K) : DiscreteAmenable L := by
  obtain ⟨μ, h1, hp, ha, hi⟩ := h
  refine ⟨fun s => μ (e ⁻¹' s), by simpa using h1, fun s => hp _, ?_, ?_⟩
  · intro s t hst
    exact ha _ _ (hst.preimage e)
  · intro g s
    have he : e ⁻¹' ((fun x => g * x) ⁻¹' s) =
        (fun x => e.symm g * x) ⁻¹' (e ⁻¹' s) := by
      ext x
      simp [e.map_mul]
    change μ (e ⁻¹' ((fun x => g * x) ⁻¹' s)) = μ (e ⁻¹' s)
    rw [he]
    exact hi (e.symm g) (e ⁻¹' s)

lemma impossible : ¬ DiscreteAmenable A := by
  rintro ⟨μ, hu, hp, hadd, hi⟩
  have mono {s t : Set A} (h : s ⊆ t) : μ s ≤ μ t := by
    have he : s ∪ (t \ s) = t := union_diff_cancel h
    have hd : Disjoint s (t \ s) := disjoint_sdiff_right
    have h' := hadd s (t \ s) hd
    rw [he] at h'
    linarith [hp (t \ s)]
  have translate (g : A) (s : Set A) : μ ((fun x => g * x) '' s) = μ s := by
    have he : (fun x => g * x) ⁻¹' ((fun x => g * x) '' s) = s :=
      Set.preimage_image_eq _ (fun _ _ h => mul_left_cancel h)
    rw [← hi g ((fun x => g * x) '' s), he]
  let P : Set A := {f | ∀ᶠ t in U, |X f t| ≤ |Y f t|}
  let Q : Set A := {f | ∀ᶠ t in U, |Y f t| < |X f t|}
  have hc : Q = Pᶜ := by
    ext f
    change (∀ᶠ t in U, |Y f t| < |X f t|) ↔ ¬ (∀ᶠ t in U, |X f t| ≤ |Y f t|)
    simpa only [not_le] using (U.eventually_not (p := fun t => |X f t| ≤ |Y f t|))
  have hswap : (fun f => swap * f) '' Q ⊆ P := by
    rintro _ ⟨f, hf, rfl⟩
    show ∀ᶠ t in U, |X (swap * f) t| ≤ |Y (swap * f) t|
    change ∀ᶠ t in U, |Y f t| ≤ |X f t|
    exact hf.mono fun _ h => h.le
  let R : ℤ → Set A := fun k => (fun f => shear k * f) '' P
  have region (k : ℤ) (hk : k = 3 ∨ k = -3) (g : A) (hg : g ∈ R k) :
      g ∈ Q ∧ (∀ᶠ t in U, if k = 3 then 0 < X g t * Y g t else X g t * Y g t < 0) := by
    obtain ⟨f, hf, rfl⟩ := hg
    change ∀ᶠ t in U, |X f t| ≤ |Y f t| at hf
    have hh : ∀ᶠ t in U, |Y (shear k * f) t| < |X (shear k * f) t| ∧
        (if k = 3 then 0 < X (shear k * f) t * Y (shear k * f) t else
           X (shear k * f) t * Y (shear k * f) t < 0) := by
      filter_upwards [hf, nonzero f, shear_coords k f] with t h hn he
      rw [he.1, he.2]
      have hy : Y f t ≠ 0 := by
        intro hz
        rw [hz, abs_zero, abs_nonpos_iff] at h
        exact hn.elim (fun hx => hx h) (fun hx => hx hz)
      rcases hk with rfl | rfl <;> norm_num at * <;>
        rcases lt_or_gt_of_ne hy with hn | hp <;>
        have h' := h <;>
        first | rw [abs_of_neg hn] at h' | rw [abs_of_pos hp] at h'
      all_goals
        obtain ⟨hlo, hhi⟩ := abs_le.mp h' <;>
        constructor
      all_goals first
        | rw [abs_of_neg hn, abs_of_neg (by linarith)] <;> linarith
        | rw [abs_of_neg hn, abs_of_pos (by linarith)] <;> linarith
        | rw [abs_of_pos hp, abs_of_neg (by linarith)] <;> linarith
        | rw [abs_of_pos hp, abs_of_pos (by linarith)] <;> linarith
        | apply mul_pos <;> linarith
        | apply mul_pos_of_neg_of_neg <;> linarith
        | apply mul_neg_of_neg_of_pos <;> linarith
        | apply mul_neg_of_pos_of_neg <;> linarith
    exact ⟨hh.mono fun _ h => h.1, hh.mono fun _ h => h.2⟩
  have hd : Disjoint (R 3) (R (-3)) := by
    rw [Set.disjoint_left]
    intro g h1 h2
    have h := (region 3 (Or.inl rfl) g h1).2.and (region (-3) (Or.inr rfl) g h2).2
    have he := h.exists
    obtain ⟨t, ht⟩ := he
    norm_num at ht
    exact (not_lt_of_ge ht.1.le) ht.2
  have hR : R 3 ∪ R (-3) ⊆ Q :=
    union_subset (fun g hg => (region 3 (Or.inl rfl) g hg).1)
      (fun g hg => (region (-3) (Or.inr rfl) g hg).1)
  have h1 := mono hR
  rw [hadd _ _ hd, translate, translate] at h1
  have h2 := mono hswap
  rw [translate] at h2
  have h3 := hadd P Q (by rw [hc]; exact disjoint_compl_right)
  have hPQ : P ∪ Q = univ := by rw [hc, union_compl_self]
  rw [hPQ, hu] at h3
  linarith [hp P, hp Q]

end OMA.P_mo_334904

open OMA.P_mo_334904

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334904.main) := by
  intro h
  have hh := h (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (Circle × Circle)
  have ha := hh.2.2 hh.2.1
  have he : innerSubgroup (G := Circle × Circle)
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) = ⊥ := by
    ext f
    constructor
    · rintro ⟨g, rfl⟩
      rw [Subgroup.mem_bot]
      apply Subtype.ext
      apply MulEquiv.ext
      intro p
      change g * p * g⁻¹ = p
      simp [mul_comm, mul_left_comm]
    · intro hf
      rw [Subgroup.mem_bot] at hf
      subst f
      exact (innerSubgroup J).one_mem
  exact impossible (transport ((QuotientGroup.quotientMulEquivOfEq he).trans QuotientGroup.quotientBot) ha)
