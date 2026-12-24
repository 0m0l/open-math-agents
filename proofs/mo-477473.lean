import OMAStatements.S_mo_477473

namespace OMA.S_mo_477473.Proof

open Filter LaurentPolynomial

private lemma shift (f : L) (n k : ℤ) :
    (f * T n).coeff k = f.coeff (k - n) := by
  change (f * AddMonoidAlgebra.single n (1 : ℂ)).coeff k = _
  rw [AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul (k - n) (by
    intro i _
    omega), mul_one]

private lemma lo {l i : ℤ} {f : L} (h : lower l f) (hi : i ∈ f.coeff.support) : l ≤ i :=
  le_of_not_gt fun e => Finsupp.mem_support_iff.mp hi (h i e)

private lemma hi {u i : ℤ} {f : L} (h : upper u f) (hi : i ∈ f.coeff.support) : i ≤ u :=
  le_of_not_gt fun e => Finsupp.mem_support_iff.mp hi (h i e)

private lemma interval (l u : ℤ) (f : L) :
    f ∈ AddMonoidAlgebra.supported ℂ ℂ (Set.Icc l u) ↔ lower l f ∧ upper u f := by
  rw [AddMonoidAlgebra.mem_supported]
  constructor
  · intro h
    exact ⟨fun i e => by
      by_contra hn
      exact e.not_ge (h (Finsupp.mem_support_iff.mpr hn)).1,
      fun i e => by
        by_contra hn
        exact e.not_ge (h (Finsupp.mem_support_iff.mpr hn)).2⟩
  · rintro ⟨a, b⟩ i h
    exact ⟨lo a h, hi b h⟩

private lemma memBox (l u b v : ℤ) (r : R) :
    r ∈ box l u b v ↔ (lower l r.re ∧ upper u r.re) ∧ (lower b r.im ∧ upper v r.im) :=
  and_congr (interval l u r.re) (interval b v r.im)

private lemma loT {l n : ℤ} (h : l ≤ n) : lower l (T n) := by
  intro i e
  simp [show n ≠ i by omega]

private lemma hiT {u n : ℤ} (h : n ≤ u) : upper u (T n) := by
  intro i e
  simp [show n ≠ i by omega]

private lemma lo0 (l : ℤ) : lower l 0 := fun _ _ => by simp
private lemma hi0 (u : ℤ) : upper u 0 := fun _ _ => by simp

private lemma loMul {a b : ℤ} {f g : L} (p : lower a f) (q : lower b g) :
    lower (a + b) (f * g) := by
  intro k hk
  rw [AddMonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum]
  refine Finset.sum_eq_zero fun i h => Finset.sum_eq_zero fun j h' => ?_
  have := lo p h
  have := lo q h'
  simp [show i + j ≠ k by omega]

private lemma hiMul {a b : ℤ} {f g : L} (p : upper a f) (q : upper b g) :
    upper (a + b) (f * g) := by
  intro k hk
  rw [AddMonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum]
  refine Finset.sum_eq_zero fun i h => Finset.sum_eq_zero fun j h' => ?_
  have := hi p h
  have := hi q h'
  simp [show i + j ≠ k by omega]

private def Leading (f : L) (n : ℤ) := upper n f ∧ f.coeff n ≠ 0

private lemma leading_exists {f : L} (h : f ≠ 0) : ∃ n, Leading f n := by
  have hn : f.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr (by
    intro he
    apply h
    ext i
    simp [he])
  refine ⟨_, ?_, Finsupp.mem_support_iff.mp (Finset.max'_mem _ hn)⟩
  intro i e
  by_contra hne
  exact e.not_ge (Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hne))

private lemma leading_mul {a b : ℤ} {f g : L} (p : Leading f a) (q : Leading g b) :
    Leading (f * g) (a + b) := by
  refine ⟨hiMul p.1 q.1, ?_⟩
  rw [AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd]
  · exact mul_ne_zero p.2 q.2
  · intro i j h h' e
    have := hi p.1 h
    have := hi q.1 h'
    omega

private lemma norm_ne {z : R} (hz : z ≠ 0) : z.norm ≠ 0 := by
  intro e
  rw [QuadraticAlgebra.norm_def, zero_mul, zero_mul, add_zero, sub_eq_zero] at e
  by_cases h : z.im = 0
  · rw [h, mul_zero] at e
    have hr : z.re = 0 := by simpa using e
    exact hz (QuadraticAlgebra.ext hr h)
  obtain ⟨b, hb⟩ := leading_exists h
  have hd : Leading branch 7 := by
    constructor
    · intro i ei
      simp [branch, show (7 : ℤ) ≠ i by omega, show (1 : ℤ) ≠ i by omega]
    · norm_num [branch]
  have hR := leading_mul (leading_mul hd hb) hb
  rw [← e] at hR
  have hr : z.re ≠ 0 := by
    intro er
    exact hR.2 (by simp [er])
  obtain ⟨a, ha⟩ := leading_exists hr
  have hL := leading_mul ha ha
  have h₁ := le_of_not_gt fun hlt => hL.2 (hR.1 _ hlt)
  have h₂ := le_of_not_gt fun hlt => hR.2 (hL.1 _ hlt)
  omega

private lemma cancel {b u v : R} (hb : b ≠ 0) (e : b * u = b * v) : u = v := by
  by_contra hn
  have hm := mul_ne_zero (norm_ne hb) (norm_ne (sub_ne_zero.mpr hn))
  rw [← map_mul, mul_sub, e, sub_self, QuadraticAlgebra.norm_zero] at hm
  exact hm rfl

private noncomputable def intervalEquiv (a b : ℤ) :
    AddMonoidAlgebra.supported ℂ ℂ (Set.Icc a b) ≃ₗ[ℂ] (Set.Icc a b → ℂ) :=
  (AddMonoidAlgebra.supportedEquivFinsupp (Set.Icc a b)).trans
    (Finsupp.linearEquivFunOnFinite ℂ ℂ (Set.Icc a b))

private noncomputable def boxEquiv (l u b v : ℤ) :
    box l u b v ≃ₗ[ℂ] (Set.Icc l u → ℂ) × (Set.Icc b v → ℂ) := by
  let e : box l u b v ≃ₗ[ℂ] (AddMonoidAlgebra.supported ℂ ℂ (Set.Icc l u)) ×
      (AddMonoidAlgebra.supported ℂ ℂ (Set.Icc b v)) :=
    { toFun := fun r => (⟨r.1.re, r.2.1⟩, ⟨r.1.im, r.2.2⟩)
      invFun := fun p => ⟨⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.trans (LinearEquiv.prodCongr (intervalEquiv l u) (intervalEquiv b v))

private lemma finiteBox (l u b v : ℤ) : FiniteDimensional ℂ (box l u b v) :=
  (boxEquiv l u b v).symm.finiteDimensional

private lemma dimBox (l u b v : ℤ) :
    Module.finrank ℂ (box l u b v) = (u + 1 - l).toNat + (v + 1 - b).toNat := by
  rw [(boxEquiv l u b v).finrank_eq, Module.finrank_prod, Module.finrank_pi,
    Module.finrank_pi, Fintype.card_Icc, Fintype.card_Icc, Int.card_Icc, Int.card_Icc]

private lemma dimSecond {n : ℕ} (hn : 3 ≤ n) :
    Module.finrank ℂ (secondSpace n) = 2 * n - 1 := by
  rw [secondSpace, dimBox]
  omega

private lemma xmem {n : ℕ} {k : ℤ} (h : 0 ≤ k) (h' : k ≤ n) :
    xpow k ∈ secondSpace n :=
  (memBox _ _ _ _ _).mpr ⟨⟨loT h, hiT h'⟩, lo0 _, hi0 _⟩

private lemma dimGlobal (n : ℕ) (hn : 3 ≤ n) :
    Module.finrank ℂ (globalV n) = 4 * n - 3 := by
  let W := (firstSpace n).prod (secondSpace n)
  have : FiniteDimensional ℂ (firstSpace n) := finiteBox _ _ _ _
  have : FiniteDimensional ℂ (secondSpace n) := finiteBox _ _ _ _
  let prodEq : W ≃ₗ[ℂ] (firstSpace n) × (secondSpace n) :=
    { toFun := fun v => (⟨v.1.1, v.2.1⟩, ⟨v.1.2, v.2.2⟩)
      invFun := fun p => ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : FiniteDimensional ℂ W := prodEq.symm.finiteDimensional
  have hW : Module.finrank ℂ W = 4 * n - 2 := by
    rw [prodEq.finrank_eq, Module.finrank_prod, dimSecond hn, firstSpace, dimBox]
    omega
  let φ : W →ₗ[ℂ] ℂ := fiberDifference.domRestrict W
  let kerEq : globalV n ≃ₗ[ℂ] LinearMap.ker φ :=
    { toFun := fun v => ⟨⟨v.1, v.2.1⟩, v.2.2⟩
      invFun := fun v => ⟨v.1.1, ⟨v.1.2, v.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective φ := by
    intro c
    let w : W := ⟨(0, xpow 0), (firstSpace n).zero_mem, xmem le_rfl (by omega)⟩
    have hw : φ w = -1 := by
      change (0 : L).coeff (-1) - (T 0 : L).coeff 0 = -1
      simp
    exact ⟨(-c) • w, by rw [map_smul, hw, smul_eq_mul, mul_neg_one, neg_neg]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    hW, ← kerEq.finrank_eq] at hrn
  omega

private lemma raiseLo {f : L} {a : ℤ} (h : lower a f) (e : f.coeff a = 0) :
    lower (a + 1) f := by
  intro i hi
  by_cases he : i = a
  · exact he.symm ▸ e
  · exact h i (by omega)

private lemma horizontalBound : hasNonpositiveDegree horizontal := by
  rw [hasNonpositiveDegree, eventually_atTop]
  refine ⟨4, fun n hn => ?_⟩
  have : FiniteDimensional ℂ (box 0 n 0 ((n : ℤ) - 4)) := finiteBox _ _ _ _
  let S := globalV n ⊓ horizontal
  let f : S →ₗ[ℂ] box 0 n 0 ((n : ℤ) - 4) :=
    { toFun := fun v => ⟨v.1.1, by
        have h1 : v.1.1 ∈ firstSpace n := v.2.1.1.1
        have h2 : v.1.2 = 0 := v.2.2
        have he : v.1.1.im.coeff (-1) - v.1.2.re.coeff 0 = 0 := v.2.1.2
        rw [firstSpace, memBox] at h1
        rw [memBox]
        exact ⟨h1.1, raiseLo h1.2.1 (by simpa [h2] using he), h1.2.2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective f := by
    intro u v huv
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val huv
    · rw [show u.1.2 = 0 from u.2.2, show v.1.2 = 0 from v.2.2]
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [dimBox] at hle
  change Module.finrank ℂ S ≤ _
  omega

private lemma lineBound (a b : R) (hb : b ≠ 0) :
    hasNonpositiveDegree (lineEq a b) := by
  rw [hasNonpositiveDegree, eventually_atTop]
  refine ⟨3, fun n hn => ?_⟩
  have : FiniteDimensional ℂ (secondSpace n) := finiteBox _ _ _ _
  let S := globalV n ⊓ lineEq a b
  let π : S →ₗ[ℂ] secondSpace n :=
    { toFun := fun v => ⟨v.1.2, v.2.1.1.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have eqn (v : S) : b * v.1.1 = a * v.1.2 := sub_eq_zero.mp v.2.2
  have hinj : Function.Injective π := by
    intro u v huv
    have h2 : u.1.2 = v.1.2 := congrArg Subtype.val huv
    exact Subtype.ext (Prod.ext (cancel hb (by rw [eqn u, eqn v, h2])) h2)
  have hne : LinearMap.range π ≠ ⊤ := by
    intro htop
    have hsurj := LinearMap.range_eq_top.mp htop
    obtain ⟨u, hu⟩ := hsurj ⟨xpow 0, xmem le_rfl (by omega)⟩
    obtain ⟨v, hv⟩ := hsurj ⟨xpow n, xmem (by omega) le_rfl⟩
    have hu₂ : u.1.2 = xpow 0 := congrArg Subtype.val hu
    have hv₂ : v.1.2 = xpow n := congrArg Subtype.val hv
    have hu₁ : b * u.1.1 = a := by
      rw [eqn u, hu₂, show xpow 0 = 1 from rfl, mul_one]
    have hv₁ : v.1.1 = u.1.1 * xpow n := by
      apply cancel hb
      rw [eqn v, hv₂, ← mul_assoc, hu₁]
    have he : u.1.1.im.coeff (-1) - u.1.2.re.coeff 0 = 0 := u.2.1.2
    have he' : u.1.1.im.coeff (-1) = 1 := by simpa [hu₂, xpow, sub_eq_zero] using he
    have hm : v.1.1 ∈ firstSpace n := v.2.1.1.1
    rw [firstSpace, memBox] at hm
    have hz := hm.2.2 ((n : ℤ) - 1) (by omega)
    rw [hv₁] at hz
    simp only [xpow, QuadraticAlgebra.im_mul, mul_zero, zero_add, add_zero, shift,
      show (n : ℤ) - 1 - n = -1 by omega, he'] at hz
    exact one_ne_zero hz
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
  rw [finrank_top, LinearMap.finrank_range_of_inj hinj, dimSecond hn] at hlt
  change Module.finrank ℂ S ≤ _
  omega

private lemma gap {l u : ℤ} {f : L} (p : lower l f) (q : upper u f)
    (e : u < l) : f = 0 := by
  ext i
  by_cases h : i < l
  · simpa using p i h
  · simpa using q i (by omega)

private lemma higgsBounds (M : Higgs) :
    M.1.a.im = 0 ∧ M.1.b.im = 0 ∧ M.1.c.im = 0 ∧
    lower 0 M.1.a.re ∧ upper 2 M.1.a.re ∧
    lower 0 M.1.b.re ∧ upper 2 M.1.b.re ∧
    lower 0 M.1.c.re ∧ upper 2 M.1.c.re := by
  have hL : leftV (1, 0) := by
    refine ⟨loT (le_refl 0), lo0 _, lo0 _, lo0 _, ?_⟩
    rfl
  have hR : rightV 0 (1, 0) :=
    ⟨hiT (le_refl 0), hi0 _, hi0 _, hi0 _⟩
  have h₁ := M.2.1 _ hL
  have h₂ := M.2.2 _ hR
  have e : M.1.act (1, 0) = (M.1.a, M.1.c) := by simp [TraceFree.act]
  rw [e] at h₁ h₂
  have ha : M.1.a.im = 0 := gap h₁.2.1 h₂.2.1 (by decide)
  have hc : M.1.c.im = 0 := gap h₁.2.2.2.1 h₂.2.2.2 (by decide)
  have hR' : rightV 0 (0, 1) :=
    ⟨hi0 _, hi0 _, hiT (le_refl 0), hi0 _⟩
  have h₃ := M.2.2 _ hR'
  rw [show M.1.act (0, 1) = (M.1.b, -M.1.a) by simp [TraceFree.act]] at h₃
  let w : R := ⟨0, T (-1)⟩
  have hw : leftV (w, 1) := by
    refine ⟨lo0 _, loT le_rfl, loT (le_refl 0), lo0 _, ?_⟩
    change (T (-1) : L).coeff (-1) = (T 0 : L).coeff 0
    simp
  have h₄ := M.2.1 _ hw
  have hbr : lower 0 M.1.b.re := by
    simpa [TraceFree.act, w, ha] using h₄.1
  have hs : lower (-1) (M.1.a.re * T (-1) + M.1.b.im) := by
    simpa [TraceFree.act, w, ha] using h₄.2.1
  have hbi : lower (-1) M.1.b.im := by
    intro i hi
    have hz : M.1.a.re.coeff (i + 1) = 0 := h₁.1 _ (by omega)
    simpa [shift, hz] using hs i hi
  exact ⟨ha, gap hbi h₃.2.1 (by decide), hc, h₁.1, h₂.1, hbr, h₃.1, h₁.2.2.1, h₂.2.2.1⟩

private lemma imZero (M : Higgs) : (hitchin M).im = 0 := by
  obtain ⟨ha, hb, hc, _⟩ := higgsBounds M
  simp [hitchin, ha, hb, hc]

private lemma quad (M : Higgs) : hitchin M ∈ quadratics := by
  obtain ⟨ha, hb, hc, al, au, bl, bu, cl, cu⟩ := higgsBounds M
  have hre : (hitchin M).re = -(M.1.a.re * M.1.a.re) - M.1.b.re * M.1.c.re := by
    simp [hitchin, ha, hb, hc]
  rw [quadratics, memBox, hre, imZero]
  refine ⟨⟨?_, ?_⟩, lo0 _, hi0 _⟩
  · intro i h
    simp [loMul al al i h, loMul bl cl i h]
  · intro i h
    simp [hiMul au au i h, hiMul bu cu i h]

private lemma nonDominant : ¬ isDominant := by
  intro h
  have hz : ∀ M : Higgs, MvPolynomial.eval (coefficients (hitchin M)) (MvPolynomial.X 5) = 0 := by
    intro M
    rw [MvPolynomial.eval_X]
    simp [coefficients, imZero]
  have hy : y ∈ quadratics := by
    rw [quadratics, memBox]
    exact ⟨⟨lo0 _, hi0 _⟩, loT (le_refl 0), hiT (le_refl 0)⟩
  have he := h (MvPolynomial.X 5) hz y hy
  rw [MvPolynomial.eval_X] at he
  have h1 : coefficients y 5 = 1 := by
    change (T 0 : L).coeff 0 = 1
    simp
  exact one_ne_zero (h1.symm.trans he)

end OMA.S_mo_477473.Proof

open OMA.S_mo_477473.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_477473.main :=
  ⟨dimGlobal, ⟨horizontalBound, lineBound⟩, quad, nonDominant⟩
