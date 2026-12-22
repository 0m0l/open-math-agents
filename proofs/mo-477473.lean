import OMAStatements.S_mo_477473

namespace OMA.P_mo_477473

open OMA.S_mo_477473
open Filter
open scoped QuadraticAlgebra

noncomputable section

private abbrev T (i : ℤ) : L := LaurentPolynomial.T i

private lemma supported_interval {l u : ℤ} {f : L} :
    f ∈ AddMonoidAlgebra.supported ℂ ℂ (Set.Icc l u) ↔ lower l f ∧ upper u f := by
  rw [AddMonoidAlgebra.mem_supported']
  change (∀ i, i ∉ Set.Icc l u → f.coeff i = 0) ↔ _
  constructor
  · intro h
    exact ⟨fun i hi => h i (fun hm => (not_le_of_gt hi) hm.1),
      fun i hi => h i (fun hm => (not_le_of_gt hi) hm.2)⟩
  · rintro ⟨hl, hu⟩ i hi
    by_cases h : i < l
    · exact hl i h
    · exact hu i (lt_of_not_ge fun hh => hi ⟨le_of_not_gt h, hh⟩)

private lemma mem_box {l u b v : ℤ} {r : R} :
    r ∈ box l u b v ↔ lower l r.re ∧ upper u r.re ∧ lower b r.im ∧ upper v r.im := by
  change (_ ∈ AddMonoidAlgebra.supported ℂ ℂ (Set.Icc l u) ∧
    _ ∈ AddMonoidAlgebra.supported ℂ ℂ (Set.Icc b v)) ↔ _
  rw [supported_interval, supported_interval, and_assoc]
  rfl

private lemma lower_zero (a : ℤ) : lower a 0 := by simp [lower]
private lemma upper_zero (a : ℤ) : upper a 0 := by simp [upper]

private lemma lower_T {a i : ℤ} (h : a ≤ i) : lower a (T i) := by
  intro j hj
  rw [LaurentPolynomial.T_apply, if_neg (by omega)]

private lemma upper_T {a i : ℤ} (h : i ≤ a) : upper a (T i) := by
  intro j hj
  rw [LaurentPolynomial.T_apply, if_neg (by omega)]

private lemma mul_T_coeff (f : L) (k i : ℤ) :
    (f * T k).coeff i = f.coeff (i - k) := by
  change (f * AddMonoidAlgebra.single k 1).coeff i = f.coeff (i - k)
  rw [AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul (i - k)
    (fun j _ => by omega), mul_one]

private lemma mul_xpow_re (s : R) (i : ℤ) : (s * xpow i).re = s.re * T i := by
  simp [xpow]

private lemma mul_xpow_im (s : R) (i : ℤ) : (s * xpow i).im = s.im * T i := by
  simp [xpow]

private lemma im_eq_zero_of_bounds {f : L} {l u : ℤ}
    (hl : lower l f) (hu : upper u f) (h : u < l) : f = 0 := by
  ext i
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases hi : i < l
  · exact hl i hi
  · exact hu i (by omega)

private lemma mul_box_bounds {f g : L} {l u : ℤ}
    (hf : lower 0 f ∧ upper l f) (hg : lower 0 g ∧ upper u g) :
    lower 0 (f * g) ∧ upper (l + u) (f * g) := by
  have hinc (i : ℤ) (hi : (f * g).coeff i ≠ 0) : 0 ≤ i ∧ i ≤ l + u := by
    classical
    have hs := AddMonoidAlgebra.support_coeff_mul_subset f g
      (Finsupp.mem_support_iff.mpr hi)
    obtain ⟨j, hj, k, hk, rfl⟩ := Finset.mem_add.mp hs
    have hj' := Finsupp.mem_support_iff.mp hj
    have hk' := Finsupp.mem_support_iff.mp hk
    have hlo := le_of_not_gt (fun h => hj' (hf.1 j h))
    have hhi := le_of_not_gt (fun h => hj' (hf.2 j h))
    have hklo := le_of_not_gt (fun h => hk' (hg.1 k h))
    have hkhi := le_of_not_gt (fun h => hk' (hg.2 k h))
    omega
  exact ⟨fun i hi => by by_contra h; exact (not_le_of_gt hi) (hinc i h).1,
    fun i hi => by by_contra h; exact (not_le_of_gt hi) (hinc i h).2⟩

private def degreeL (f : L) : WithBot ℤ := f.supDegree WithBot.some

private lemma degree_mul {f g : L} (hf : f ≠ 0) (hg : g ≠ 0) :
    degreeL (f * g) = degreeL f + degreeL g := by
  classical
  obtain ⟨d, hd, hde⟩ := AddMonoidAlgebra.exists_supDegree_mem_support WithBot.some hf
  obtain ⟨e, he, hee⟩ := AddMonoidAlgebra.exists_supDegree_mem_support WithBot.some hg
  change degreeL f = (d : WithBot ℤ) at hde
  change degreeL g = (e : WithBot ℤ) at hee
  have hfd (i : ℤ) (hi : i ∈ f.coeff.support) : i ≤ d :=
    WithBot.coe_le_coe.mp ((Finset.le_sup (f := WithBot.some) hi).trans_eq hde)
  have hge (i : ℤ) (hi : i ∈ g.coeff.support) : i ≤ e :=
    WithBot.coe_le_coe.mp ((Finset.le_sup (f := WithBot.some) hi).trans_eq hee)
  have hcoeff : (f * g).coeff (d + e) = f.coeff d * g.coeff e := by
    simp_rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    rw [Finset.sum_eq_single d, Finset.sum_eq_single e, if_pos rfl]
    · intro j hj hne
      exact if_neg (by have := hge j hj; omega)
    · intro hn
      exact (hn he).elim
    · intro i hi hne
      apply Finset.sum_eq_zero
      intro j hj
      exact if_neg (by have := hfd i hi; have := hge j hj; omega)
    · intro hn
      exact (hn hd).elim
  apply le_antisymm
  · exact AddMonoidAlgebra.supDegree_mul_le (fun _ _ => rfl)
  · rw [hde, hee]
    change (WithBot.some (d + e)) ≤ (f * g).coeff.support.sup WithBot.some
    exact Finset.le_sup (Finsupp.mem_support_iff.mpr
      (hcoeff ▸ mul_ne_zero (Finsupp.mem_support_iff.mp hd) (Finsupp.mem_support_iff.mp he)))

private lemma degree_T (i : ℤ) : degreeL (T i) = i := by
  exact AddMonoidAlgebra.supDegree_single_ne_zero i (one_ne_zero : (1 : ℂ) ≠ 0)

private lemma degree_branch : degreeL branch = (7 : ℤ) := by
  rw [branch, sub_eq_add_neg, degreeL, AddMonoidAlgebra.supDegree_add_eq_left]
  · exact degree_T 7
  · change degreeL (-(T 1)) < degreeL (T 7)
    rw [degreeL, AddMonoidAlgebra.supDegree_neg]
    change degreeL (T 1) < degreeL (T 7)
    rw [degree_T, degree_T, WithBot.coe_lt_coe]
    decide

private lemma branch_ne_zero : branch ≠ 0 := by
  intro h
  have h7 := degree_branch
  rw [h, degreeL, AddMonoidAlgebra.supDegree_zero] at h7
  exact WithBot.bot_ne_coe h7

private lemma norm_nonzero {b : R} (hb : b ≠ 0) : b.norm ≠ 0 := by
  intro hn
  have he : b.re * b.re = branch * b.im * b.im := by
    simpa [QuadraticAlgebra.norm_def, sub_eq_zero] using hn
  by_cases hi : b.im = 0
  · have hre : b.re = 0 := by
      simpa [hi, mul_eq_zero] using he
    exact hb (QuadraticAlgebra.ext hre hi)
  have hr : b.re ≠ 0 := by
    intro hr
    exact (mul_ne_zero (mul_ne_zero branch_ne_zero hi) hi) (by simpa [hr] using he.symm)
  obtain ⟨d, -, hd⟩ := AddMonoidAlgebra.exists_supDegree_mem_support WithBot.some hr
  obtain ⟨e, -, he'⟩ := AddMonoidAlgebra.exists_supDegree_mem_support WithBot.some hi
  have hdeg := congrArg degreeL he
  rw [degree_mul hr hr, degree_mul (mul_ne_zero branch_ne_zero hi) hi,
    degree_mul branch_ne_zero hi, degree_branch] at hdeg
  change degreeL b.re = (d : WithBot ℤ) at hd
  change degreeL b.im = (e : WithBot ℤ) at he'
  rw [hd, he'] at hdeg
  have hint : d + d = 7 + e + e := WithBot.coe_injective hdeg
  omega

private lemma mul_inj {b : R} (hb : b ≠ 0) :
    Function.Injective (fun s : R => b * s) := by
  have hn := mem_nonZeroDivisors_iff_ne_zero.mpr (norm_nonzero hb)
  have hreg := QuadraticAlgebra.norm_mem_nonZeroDivisors_iff.mp hn
  rw [mem_nonZeroDivisors_iff_right] at hreg
  intro v w h
  change b * v = b * w at h
  apply sub_eq_zero.mp
  exact hreg _ (by rw [sub_mul, mul_comm v b, mul_comm w b, h, sub_self])

private def prodSubEquiv {U V : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] (A : Submodule ℂ U) (B : Submodule ℂ V) :
    ↥(A.prod B) ≃ₗ[ℂ] A × B where
  toFun v := (⟨v.1.1, v.2.1⟩, ⟨v.1.2, v.2.2⟩)
  invFun v := ⟨(v.1, v.2), v.1.2, v.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def boxEquiv (l u b v : ℤ) :
    ↥(box l u b v) ≃ₗ[ℂ] (Set.Icc l u →₀ ℂ) × (Set.Icc b v →₀ ℂ) :=
  (Submodule.comap_equiv_self_of_inj_of_le components.injective
    (fun x _ => ⟨components.symm x, components.apply_symm_apply x⟩)).trans
    ((prodSubEquiv _ _).trans
      ((AddMonoidAlgebra.supportedEquivFinsupp (Set.Icc l u)).prodCongr
        (AddMonoidAlgebra.supportedEquivFinsupp (Set.Icc b v))))

private instance boxFinite (l u b v : ℤ) : FiniteDimensional ℂ ↥(box l u b v) :=
  (boxEquiv l u b v).symm.finiteDimensional

private instance firstFinite (n : ℕ) : FiniteDimensional ℂ ↥(firstSpace n) :=
  boxFinite _ _ _ _

private instance secondFinite (n : ℕ) : FiniteDimensional ℂ ↥(secondSpace n) :=
  boxFinite _ _ _ _

private lemma rank_box (l u b v : ℤ) :
    Module.finrank ℂ (box l u b v) = (u + 1 - l).toNat + (v + 1 - b).toNat := by
  rw [(boxEquiv l u b v).finrank_eq, Module.finrank_prod, Module.finrank_finsupp_self,
    Module.finrank_finsupp_self, Fintype.card_Icc, Fintype.card_Icc, Int.card_Icc, Int.card_Icc]

private lemma rank_first (n : ℕ) (hn : 3 ≤ n) :
    Module.finrank ℂ (firstSpace n) = 2 * n - 1 := by
  rw [firstSpace, rank_box]
  omega

private lemma rank_second (n : ℕ) (hn : 3 ≤ n) :
    Module.finrank ℂ (secondSpace n) = 2 * n - 1 := by
  rw [secondSpace, rank_box]
  omega

private lemma mem_global {n : ℕ} {v : R × R} :
    v ∈ globalV n ↔ v.1 ∈ firstSpace n ∧ v.2 ∈ secondSpace n ∧
      v.1.im.coeff (-1) = v.2.re.coeff 0 := by
  rw [globalV, Submodule.mem_inf, Submodule.mem_prod, LinearMap.mem_ker]
  change ((_ ∧ _) ∧ v.1.im.coeff (-1) - v.2.re.coeff 0 = 0) ↔ _
  rw [sub_eq_zero, and_assoc]

private lemma mem_horizontal {v : R × R} : v ∈ horizontal ↔ v.2 = 0 := Iff.rfl

private lemma mem_line {a b : R} {v : R × R} :
    v ∈ lineEq a b ↔ b * v.1 = a * v.2 := sub_eq_zero

private lemma xpow_mem_second (n : ℕ) (i : ℤ) (hi₀ : 0 ≤ i) (hi₁ : i ≤ n) :
    xpow i ∈ secondSpace n :=
  mem_box.mpr ⟨lower_T hi₀, upper_T hi₁, lower_zero _, upper_zero _⟩

private def oddPole : R := ⟨0, T (-1)⟩

private lemma oddPole_mem_first (n : ℕ) (hn : 3 ≤ n) : oddPole ∈ firstSpace n :=
  mem_box.mpr ⟨lower_zero _, upper_zero _, lower_T le_rfl, upper_T (by omega)⟩

private lemma xpow_zero : xpow 0 = 1 := by
  apply QuadraticAlgebra.ext <;> simp [xpow]

private lemma one_mem_second (n : ℕ) : (1 : R) ∈ secondSpace n := by
  rw [← xpow_zero]
  exact xpow_mem_second n 0 le_rfl (by omega)

private lemma rank_global (n : ℕ) (hn : 3 ≤ n) : Module.finrank ℂ (globalV n) = 4 * n - 3 := by
  let W := (firstSpace n).prod (secondSpace n)
  let e := prodSubEquiv (firstSpace n) (secondSpace n)
  let : FiniteDimensional ℂ W := e.symm.finiteDimensional
  let f : Module.Dual ℂ W := fiberDifference.comp W.subtype
  have hf : f ≠ 0 := by
    intro h
    let v : W := ⟨(0, 1), (firstSpace n).zero_mem, one_mem_second n⟩
    have hv := DFunLike.congr_fun h v
    change (0 : R).im.coeff (-1) - (1 : R).re.coeff 0 = 0 at hv
    norm_num [← LaurentPolynomial.T_zero (R := ℂ)] at hv
  have hr := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  have hsub : globalV n ≤ W := inf_le_left
  have hk : LinearMap.ker f = (globalV n).comap W.subtype := by
    ext v
    exact ⟨fun h => ⟨v.2, h⟩, fun h => h.2⟩
  rw [hk, (Submodule.comapSubtypeEquivOfLe hsub).finrank_eq, e.finrank_eq,
    Module.finrank_prod, rank_first n hn, rank_second n hn] at hr
  omega

private lemma rank_lt_of_inj_not_surj {D E : Type} [AddCommGroup D] [Module ℂ D]
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] (f : D →ₗ[ℂ] E)
    (hi : Function.Injective f) (hs : ¬ Function.Surjective f) :
    Module.finrank ℂ D < Module.finrank ℂ E := by
  rw [← LinearMap.finrank_range_of_inj hi, ← finrank_top ℂ E]
  exact Submodule.finrank_lt_finrank_of_lt
    (lt_top_iff_ne_top.mpr (fun h => hs (LinearMap.range_eq_top.mp h)))

private lemma stable_horizontal (n : ℕ) (hn : 3 ≤ n) :
    Module.finrank ℂ ↥(globalV n ⊓ horizontal) ≤ 2 * n - 2 := by
  let S := globalV n ⊓ horizontal
  let f : S →ₗ[ℂ] firstSpace n :=
    ((LinearMap.fst ℂ R R).comp S.subtype).codRestrict _ fun v =>
      (mem_global.mp v.2.1).1
  have hi : Function.Injective f := by
    intro v w h
    apply Subtype.ext
    exact Prod.ext (congrArg Subtype.val h)
      ((mem_horizontal.mp v.2.2).trans (mem_horizontal.mp w.2.2).symm)
  have hs : ¬ Function.Surjective f := by
    intro hs
    obtain ⟨v, hv⟩ := hs ⟨oddPole, oddPole_mem_first n hn⟩
    have hfirst : (v : R × R).1 = oddPole := congrArg Subtype.val hv
    have hsecond := mem_horizontal.mp v.2.2
    have hf := (mem_global.mp v.2.1).2.2
    rw [hfirst, hsecond] at hf
    norm_num [oddPole] at hf
  have hr := rank_lt_of_inj_not_surj f hi hs
  rw [rank_first n hn] at hr
  change Module.finrank ℂ S ≤ 2 * n - 2
  omega

private lemma stable_line (a b : R) (hb : b ≠ 0) (n : ℕ) (hn : 3 ≤ n) :
    Module.finrank ℂ ↥(globalV n ⊓ lineEq a b) ≤ 2 * n - 2 := by
  let S := globalV n ⊓ lineEq a b
  let f : S →ₗ[ℂ] secondSpace n :=
    ((LinearMap.snd ℂ R R).comp S.subtype).codRestrict _ fun v =>
      (mem_global.mp v.2.1).2.1
  have hi : Function.Injective f := by
    intro v w h
    have h₂ : (v : R × R).2 = (w : R × R).2 := congrArg Subtype.val h
    apply Subtype.ext
    refine Prod.ext (mul_inj hb ?_) h₂
    change b * (v : R × R).1 = b * (w : R × R).1
    rw [mem_line.mp v.2.2, mem_line.mp w.2.2, h₂]
  have hs : ¬ Function.Surjective f := by
    intro hs
    obtain ⟨v, hv⟩ := hs ⟨1, one_mem_second n⟩
    obtain ⟨w, hw⟩ := hs ⟨xpow n, xpow_mem_second n n (by omega) le_rfl⟩
    have hv₂ : (v : R × R).2 = 1 := congrArg Subtype.val hv
    have hw₂ : (w : R × R).2 = xpow n := congrArg Subtype.val hw
    have hmul : (v : R × R).1 * xpow n = (w : R × R).1 := by
      apply mul_inj hb
      change b * ((v : R × R).1 * xpow n) = b * (w : R × R).1
      rw [← mul_assoc, mem_line.mp v.2.2, mem_line.mp w.2.2, hv₂, hw₂, mul_one]
    have hbound := (mem_box.mp (mem_global.mp w.2.1).1).2.2.2
    have hvan := hbound ((n : ℤ) - 1) (by omega)
    rw [← hmul, mul_xpow_im, mul_T_coeff] at hvan
    have h0 : (v : R × R).1.im.coeff (-1) = 0 := by simpa using hvan
    have hf := (mem_global.mp v.2.1).2.2
    rw [hv₂, h0] at hf
    norm_num [← LaurentPolynomial.T_zero (R := ℂ)] at hf
  have hr := rank_lt_of_inj_not_surj f hi hs
  rw [rank_second n hn] at hr
  change Module.finrank ℂ S ≤ 2 * n - 2
  omega

private lemma stable : slopeStable := by
  refine ⟨Filter.eventually_atTop.mpr ⟨3, stable_horizontal⟩, ?_⟩
  intro a b hb
  exact Filter.eventually_atTop.mpr ⟨3, stable_line a b hb⟩

private lemma left_first : leftV (1, 0) := by
  refine ⟨?_, lower_zero _, lower_zero _, lower_zero _, ?_⟩
  · simpa using lower_T (a := 0) (i := 0) le_rfl
  · simp

private lemma left_diag : leftV (oddPole, 1) := by
  refine ⟨lower_zero _, lower_T le_rfl, ?_, lower_zero _, ?_⟩
  · simpa using lower_T (a := 0) (i := 0) le_rfl
  · change (T (-1)).coeff (-1) = (1 : L).coeff 0
    rw [← LaurentPolynomial.T_zero (R := ℂ)]
    simp only [LaurentPolynomial.T_apply, if_pos rfl]

private lemma right_first : rightV 0 (1, 0) := by
  refine ⟨?_, upper_zero _, upper_zero _, upper_zero _⟩
  simpa using upper_T (a := 0) (i := 0) le_rfl

private lemma right_second : rightV 0 (0, 1) := by
  refine ⟨upper_zero _, upper_zero _, ?_, upper_zero _⟩
  simpa using upper_T (a := 0) (i := 0) le_rfl

private lemma entries_even (M : Higgs) :
    (lower 0 M.1.a.re ∧ upper 2 M.1.a.re ∧ M.1.a.im = 0) ∧
    (lower 0 M.1.b.re ∧ upper 2 M.1.b.re ∧ M.1.b.im = 0) ∧
    (lower 0 M.1.c.re ∧ upper 2 M.1.c.re ∧ M.1.c.im = 0) := by
  have hL : leftV (M.1.a, M.1.c) := by
    simpa [TraceFree.act] using M.2.1 _ left_first
  have hR : rightV 2 (M.1.a, M.1.c) := by
    simpa [TraceFree.act] using M.2.2 _ right_first
  have hR' : rightV 2 (M.1.b, -M.1.a) := by
    simpa [TraceFree.act] using M.2.2 _ right_second
  have ha : M.1.a.im = 0 := im_eq_zero_of_bounds hL.2.1 hR.2.1 (by norm_num)
  have hc : M.1.c.im = 0 := im_eq_zero_of_bounds hL.2.2.2.1 hR.2.2.2 (by norm_num)
  have hD₀ := (M.2.1 _ left_diag).1
  have hD₁ := (M.2.1 _ left_diag).2.1
  change lower 0 (M.1.a * oddPole + M.1.b * 1).re at hD₀
  change lower (-1) (M.1.a * oddPole + M.1.b * 1).im at hD₁
  have hb₀ : lower 0 M.1.b.re := by
    simpa [oddPole, ha] using hD₀
  have hb₁ : lower (-1) M.1.b.im := by
    intro i hi
    have hd := hD₁ i hi
    simp [oddPole, ha, mul_T_coeff, hL.1 (i + 1) (by omega : i + 1 < 0)] at hd
    exact hd
  have hb : M.1.b.im = 0 := im_eq_zero_of_bounds hb₁ hR'.2.1 (by norm_num)
  exact ⟨⟨hL.1, hR.1, ha⟩, ⟨hb₀, hR'.1, hb⟩, ⟨hL.2.2.1, hR.2.2.1, hc⟩⟩

private lemma hitchin_even (M : Higgs) : (hitchin M).im = 0 := by
  obtain ⟨⟨_, _, ha⟩, ⟨_, _, hb⟩, ⟨_, _, hc⟩⟩ := entries_even M
  simp [hitchin, ha, hb, hc]

private lemma hitchin_mem (M : Higgs) : hitchin M ∈ quadratics := by
  obtain ⟨⟨ha₀, ha₂, ha⟩, ⟨hb₀, hb₂, hb⟩, ⟨hc₀, hc₂, hc⟩⟩ := entries_even M
  have hh : (hitchin M).re = -(M.1.a.re * M.1.a.re) - M.1.b.re * M.1.c.re := by
    simp [hitchin, ha, hb, hc, neg_mul]
  have haa := mul_box_bounds ⟨ha₀, ha₂⟩ ⟨ha₀, ha₂⟩
  have hbc := mul_box_bounds ⟨hb₀, hb₂⟩ ⟨hc₀, hc₂⟩
  apply mem_box.mpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    simp [hh, haa.1 i hi, hbc.1 i hi]
  · intro i hi
    simp [hh, haa.2 i (by omega), hbc.2 i (by omega)]
  · rw [hitchin_even]
    exact lower_zero _
  · rw [hitchin_even]
    exact upper_zero _

private lemma non_dominant : ¬ isDominant := by
  intro hd
  have hy : y ∈ quadratics :=
    mem_box.mpr ⟨lower_zero _, upper_zero _, by simpa [y] using lower_T (i := 0) le_rfl,
      by simpa [y] using upper_T (i := 0) le_rfl⟩
  have h := hd (MvPolynomial.X (5 : Fin 6)) (fun M => by
    simp [coefficients, hitchin_even]) y hy
  norm_num [coefficients, y, ← LaurentPolynomial.T_zero (R := ℂ)] at h

end

end OMA.P_mo_477473

theorem OMA.solution : type_of% @OMA.S_mo_477473.main :=
  ⟨OMA.P_mo_477473.rank_global, OMA.P_mo_477473.stable,
    OMA.P_mo_477473.hitchin_mem, OMA.P_mo_477473.non_dominant⟩
