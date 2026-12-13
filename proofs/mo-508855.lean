import OMAStatements.S_mo_508855

-- Adapted from the Apache-2.0 open batch PR #188219 by xor2k.

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace OMA.P_mo_508855

open OMA.S_mo_508855

noncomputable section

private abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)
private abbrev γ (m : ℕ) := stdGaussian (E m)

private theorem simplex_norm {m : ℕ} (x : Simplex m) : ‖x.val‖ ≤ 1 := by
  have hc : ∀ i, x.val i ≤ 1 := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ x.prop.1 j) (Finset.mem_univ i)).trans_eq x.prop.2
  have h : ‖x.val‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine le_trans (Finset.sum_le_sum (g := fun i ↦ x.val i) fun i _ ↦ ?_) x.prop.2.le
    have := mul_le_mul_of_nonneg_left (hc i) (x.prop.1 i)
    nlinarith
  nlinarith [norm_nonneg x.val]

private theorem inner_upper {m : ℕ} (x : Simplex m) (g : E m) :
    inner ℝ x.val g ≤ ‖g‖ := by
  refine (real_inner_le_norm _ _).trans ?_
  simpa using mul_le_mul_of_nonneg_right (simplex_norm x) (norm_nonneg g)

private def support {m : ℕ} (A : Set (Simplex m)) (g : E m) : ℝ :=
  ⨆ a : A, inner ℝ a.val.val g

private theorem le_support {m : ℕ} {A : Set (Simplex m)} {x : Simplex m}
    (hx : x ∈ A) (g : E m) : inner ℝ x.val g ≤ support A g := by
  exact le_ciSup (f := fun a : A ↦ inner ℝ a.val.val g)
    ⟨‖g‖, by rintro _ ⟨a, rfl⟩; exact inner_upper a.val g⟩ ⟨x, hx⟩

private theorem support_integrable {m : ℕ} {A : Set (Simplex m)} (hA : A.Nonempty) :
    Integrable (support A) (γ m) := by
  have : Nonempty A := hA.to_subtype
  have hdiff (g v : E m) : support A g ≤ support A v + ‖g - v‖ := by
    apply ciSup_le
    intro a
    have h := inner_upper a.val (g - v)
    rw [inner_sub_right] at h
    linarith [le_support a.prop v]
  have hcont : Continuous (support A) := by
    apply (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
    intro g v
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_le]
    constructor
    · simpa [norm_sub_rev] using (show -‖v - g‖ ≤ support A g - support A v by
        linarith [hdiff v g])
    · linarith [hdiff g v]
  refine (IsGaussian.integrable_fun_id (μ := γ m)).norm.mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have h := hdiff 0 g
    have hz : support A 0 = 0 := by simp [support]
    rw [hz, zero_sub, norm_neg] at h
    linarith
  · exact ciSup_le fun a ↦ inner_upper a.val g

/-- Bounding the number of integer vectors of total mass at most the grid denominator. -/
private def Counts (m q : ℕ) := {v : Fin m → ℕ // ∑ i, v i ≤ q}

private def countsSym {m q : ℕ} (x : Counts m q) : Sym (Option (Fin m)) q :=
  ⟨Multiset.replicate (q - ∑ i, x.val i) none +
      ∑ i, Multiset.replicate (x.val i) (some i), by
    rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_sum]
    simp only [Multiset.card_replicate]
    exact Nat.sub_add_cancel x.prop⟩

private theorem countsSym_injective (m q : ℕ) :
    Function.Injective (countsSym (m := m) (q := q)) := by
  classical
  intro x y h
  apply Subtype.ext
  funext i
  have count (z : Counts m q) :
      Multiset.count (some i) (countsSym z).val = z.val i := by
    change Multiset.count (some i)
      (Multiset.replicate (q - ∑ j, z.val j) none +
        ∑ j, Multiset.replicate (z.val j) (some j)) = _
    simp [Multiset.count_sum', Multiset.count_replicate, eq_comm]
  rw [← count x, ← count y, h]

private def wordSym {α : Type*} {q : ℕ} (f : Fin q → α) : Sym α q :=
  ⟨(List.ofFn f : Multiset α), by simp⟩

private theorem wordSym_surjective (α : Type*) (q : ℕ) :
    Function.Surjective (wordSym (α := α) (q := q)) := by
  intro s
  obtain ⟨l, hl⟩ := Quotient.exists_rep s.val
  have hlen : l.length = q := by
    have := s.prop
    rw [← hl] at this
    exact this
  refine ⟨fun i ↦ l.get (Fin.cast hlen.symm i), Subtype.ext ?_⟩
  change (List.ofFn (fun i ↦ l.get (Fin.cast hlen.symm i)) : Multiset α) = s.val
  rw [← hl]
  congr 1
  subst q
  exact List.ofFn_get l

private instance (m q : ℕ) : Fintype (Counts m q) :=
  haveI : Finite (Counts m q) := Finite.of_injective _ (countsSym_injective m q)
  Fintype.ofFinite _

private theorem card_counts_le (m q : ℕ) : Fintype.card (Counts m q) ≤ (m + 1) ^ q := by
  calc
    _ ≤ Fintype.card (Sym (Option (Fin m)) q) :=
      Fintype.card_le_of_injective _ (countsSym_injective m q)
    _ ≤ Fintype.card (Fin q → Option (Fin m)) :=
      Fintype.card_le_of_surjective _ (wordSym_surjective _ _)
    _ = _ := by simp

private def rounded {m : ℕ} (q : ℕ) (x : Simplex m) : Counts m q :=
  ⟨fun i ↦ ⌊(q : ℝ) * x.val i⌋₊, by
    have h : (∑ i, (⌊(q : ℝ) * x.val i⌋₊ : ℕ) : ℝ) ≤ q := by
      push_cast
      calc
        _ ≤ ∑ i, (q : ℝ) * x.val i := Finset.sum_le_sum fun i _ ↦
          Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (x.prop.1 i))
        _ = q := by rw [← Finset.mul_sum, x.prop.2, mul_one]
    exact_mod_cast h⟩

private theorem rounded_zero {m : ℕ} (x y : Simplex m) : rounded 0 x = rounded 0 y := by
  apply Subtype.ext
  funext i
  simp [rounded]

private theorem rounded_half {m q : ℕ} {x y : Simplex m}
    (h : rounded (2 * q) x = rounded (2 * q) y) : rounded q x = rounded q y := by
  apply Subtype.ext
  funext i
  have h' := congrArg (fun z : Counts m (2 * q) ↦ z.val i / 2) h
  change ⌊(q : ℝ) * x.val i⌋₊ = ⌊(q : ℝ) * y.val i⌋₊
  change ⌊((2 * q : ℕ) : ℝ) * x.val i⌋₊ / 2 =
    ⌊((2 * q : ℕ) : ℝ) * y.val i⌋₊ / 2 at h'
  rw [← Nat.floor_div_ofNat, ← Nat.floor_div_ofNat] at h'
  push_cast at h'
  have cancel (t : ℝ) : 2 * (q : ℝ) * t / 2 = q * t := by ring
  simpa only [cancel] using h'

private theorem rounded_close {m q : ℕ} (hq : 0 < q) {x y : Simplex m}
    (h : rounded q x = rounded q y) (i : Fin m) : |x.val i - y.val i| ≤ 1 / (q : ℝ) := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have he : ⌊(q : ℝ) * x.val i⌋₊ = ⌊(q : ℝ) * y.val i⌋₊ :=
    congrArg (fun z : Counts m q ↦ z.val i) h
  have hx := Nat.floor_le (mul_nonneg hq'.le (x.prop.1 i))
  have hy := Nat.floor_le (mul_nonneg hq'.le (y.prop.1 i))
  have hx' := Nat.lt_floor_add_one ((q : ℝ) * x.val i)
  have hy' := Nat.lt_floor_add_one ((q : ℝ) * y.val i)
  rw [he] at hx hx'
  refine abs_le.2 ⟨?_, ?_⟩
  · rw [← neg_div, div_le_iff₀ hq']
    nlinarith
  · rw [le_div_iff₀ hq']
    nlinarith

private theorem dist_sq_rounded {m q : ℕ} (hq : 0 < q) {x y : Simplex m}
    (h : rounded q x = rounded q y) :
    dist x y ^ 2 ≤ 2 / (q : ℝ) ∧ dist x y ^ 2 ≤ (m : ℝ) * (1 / (q : ℝ)) ^ 2 := by
  have hnon : 0 ≤ 1 / (q : ℝ) := by positivity
  change ‖x.val - y.val‖ ^ 2 ≤ _ ∧ ‖x.val - y.val‖ ^ 2 ≤ _
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ i, (x.val i - y.val i) ^ 2) ≤ _ ∧ (∑ i, (x.val i - y.val i) ^ 2) ≤ _
  constructor
  · rw [show (2 : ℝ) = ∑ i, (x.val i + y.val i) by
      rw [Finset.sum_add_distrib, x.prop.2, y.prop.2]; norm_num,
      Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hxy : |x.val i - y.val i| ≤ x.val i + y.val i :=
      abs_le.2 ⟨by linarith [x.prop.1 i], by linarith [y.prop.1 i]⟩
    rw [← sq_abs, sq, div_eq_mul_inv]
    simpa [one_div] using mul_le_mul hxy (rounded_close hq h i) (abs_nonneg _)
      (add_nonneg (x.prop.1 i) (y.prop.1 i))
  · calc
      _ ≤ ∑ _i : Fin m, (1 / (q : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs]
        gcongr
        exact rounded_close hq h i
      _ = _ := by simp

/-- Dyadic rounding is nested, since halving the denominator is integer division by two. -/
private def grid (l n : ℕ) : ℕ := if l ≤ n then 2 ^ (n - l) else 0

private theorem grid_capacity {m l : ℕ} (hl : 0 < l) (hm : m + 1 ≤ 2 ^ (2 ^ l))
    (n : ℕ) : Fintype.card (Counts m (grid l n)) ≤ maxCells n := by
  refine (card_counts_le _ _).trans ?_
  by_cases hn : l ≤ n
  · have hn' : 0 < n := hl.trans_le hn
    have hn'' : maxCells n = 2 ^ (2 ^ n) := by cases n <;> simp_all [maxCells]
    rw [hn'', grid, if_pos hn]
    calc
      _ ≤ (2 ^ (2 ^ l)) ^ (2 ^ (n - l)) := Nat.pow_le_pow_left hm _
      _ = _ := by rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hn]
  · have hp : 1 ≤ maxCells n := by cases n <;> simp [maxCells, Nat.one_le_pow]
    simpa [grid, if_neg hn] using hp

private def gridLabels {m l : ℕ} (hl : 0 < l) (hm : m + 1 ≤ 2 ^ (2 ^ l)) :
    Labels (Simplex m) := fun n x ↦
  Fin.castLE (grid_capacity hl hm n) (Fintype.equivFin _ (rounded (grid l n) x))

private theorem gridLabels_eq {m l : ℕ} (hl : 0 < l) (hm : m + 1 ≤ 2 ^ (2 ^ l))
    {n : ℕ} {x y : Simplex m} :
    gridLabels hl hm n x = gridLabels hl hm n y ↔ rounded (grid l n) x = rounded (grid l n) y := by
  constructor
  · intro h
    apply (Fintype.equivFin _).injective
    apply Fin.ext
    exact congrArg (fun z : Fin (maxCells n) ↦ z.val) h
  · intro h
    simp [gridLabels, h]

private theorem gridLabels_refines {m l : ℕ} (hl : 0 < l) (hm : m + 1 ≤ 2 ^ (2 ^ l)) :
    Refines (gridLabels hl hm : Labels (Simplex m)) := by
  intro n x y h
  rw [gridLabels_eq] at h ⊢
  by_cases hn : l ≤ n
  · have hg : grid l (n + 1) = 2 * grid l n := by
      simp only [grid, if_pos hn, if_pos (hn.trans (Nat.le_succ n))]
      rw [show n + 1 - l = n - l + 1 by omega, pow_succ, mul_comm]
    rw [hg] at h
    exact rounded_half h
  · rw [grid, if_neg hn]
    exact rounded_zero x y

/-- A large family on eight times as many coordinates shatters at least one eighth of them. -/
private theorem shatters_large {D d : ℕ} (hD : 0 < D) (hd : d = 8 * D)
    (F : Finset (Finset (Fin d))) (hF : 2 ^ (6 * D) ≤ F.card) :
    ∃ S : Finset (Fin d), D ≤ S.card ∧ F.Shatters S := by
  classical
  by_contra! h
  have hsum : ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset, 2 ^ (d - S.card) = 3 ^ d := by
    have hp := Finset.prod_add (fun _ : Fin d ↦ (1 : ℕ)) (fun _ ↦ (2 : ℕ)) Finset.univ
    simpa [Finset.card_sdiff_of_subset (Finset.subset_univ _)] using hp.symm
  have hlarge : 2 ^ (13 * D) ≤ 3 ^ d := calc
    _ = 2 ^ (6 * D) * 2 ^ (7 * D) := by rw [← pow_add]; congr 1; omega
    _ ≤ F.shatterer.card * 2 ^ (7 * D) :=
      Nat.mul_le_mul_right _ (hF.trans (Finset.card_le_card_shatterer F))
    _ = ∑ _S ∈ F.shatterer, 2 ^ (7 * D) := by simp
    _ ≤ ∑ S ∈ F.shatterer, 2 ^ (d - S.card) :=
      Finset.sum_le_sum fun S hS ↦ Nat.pow_le_pow_right (by decide)
        (by
          have hsmall : S.card < D := Nat.lt_of_not_ge
            (fun hbig ↦ h S hbig (Finset.mem_shatterer.1 hS))
          omega)
    _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset, 2 ^ (d - S.card) :=
      Finset.sum_le_sum_of_subset_of_nonneg (by simp) (fun _ _ _ ↦ Nat.zero_le _)
    _ = _ := hsum
  rw [hd, pow_mul, pow_mul] at hlarge
  exact (not_le_of_gt (Nat.pow_lt_pow_left (by decide : 3 ^ 8 < 2 ^ 13) hD.ne')) hlarge

private def cube {d : ℕ} (hd : 0 < d) (u : Finset (Fin d)) : Simplex (d + d) :=
  ⟨WithLp.toLp 2 (Fin.addCases
      (fun i ↦ if i ∈ u then (d : ℝ)⁻¹ else 0)
      (fun i ↦ if i ∈ u then 0 else (d : ℝ)⁻¹)), by
    constructor
    · intro i
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      all_goals simp only [Fin.addCases_left, Fin.addCases_right]
      all_goals split <;> positivity
    · rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
      simp_rw [Fin.addCases_left, Fin.addCases_right]
      have h (i : Fin d) : (if i ∈ u then (d : ℝ)⁻¹ else 0) +
          (if i ∈ u then 0 else (d : ℝ)⁻¹) = (d : ℝ)⁻¹ := by split <;> simp_all
      have hd' : (d : ℝ) ≠ 0 := by positivity
      simp [h, hd']⟩

private abbrev leftCoord {d : ℕ} (g : E (d + d)) (i : Fin d) : ℝ :=
  g (Fin.castAdd d i)

private abbrev rightCoord {d : ℕ} (g : E (d + d)) (i : Fin d) : ℝ :=
  g (Fin.natAdd d i)

private theorem cube_inner {d : ℕ} (hd : 0 < d) (u : Finset (Fin d)) (g : E (d + d)) :
    inner ℝ (cube hd u).val g =
      (d : ℝ)⁻¹ * ∑ i : Fin d, (if i ∈ u then leftCoord g i else rightCoord g i) := by
  rw [PiLp.inner_apply, Fin.sum_univ_add, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [cube, Real.inner_apply, WithLp.ofLp_toLp, Fin.addCases_left, Fin.addCases_right]
  split <;> simp_all [leftCoord, rightCoord]

private def flip {d : ℕ} (S : Finset (Fin d)) : E (d + d) ≃ₗᵢ[ℝ] E (d + d) :=
  LinearIsometryEquiv.piLpCongrRight 2 (Fin.addCases
    (fun i ↦ if i ∈ S then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ)
    (fun i ↦ if i ∈ S then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ))

private theorem flip_left {d : ℕ} (S : Finset (Fin d)) (g : E (d + d)) (i : Fin d) :
    leftCoord (flip S g) i = if i ∈ S then leftCoord g i else -leftCoord g i := by
  simp only [leftCoord, flip, LinearIsometryEquiv.piLpCongrRight_apply, WithLp.ofLp_toLp,
    Fin.addCases_left]
  split <;> rfl

private theorem flip_right {d : ℕ} (S : Finset (Fin d)) (g : E (d + d)) (i : Fin d) :
    rightCoord (flip S g) i = if i ∈ S then rightCoord g i else -rightCoord g i := by
  simp only [rightCoord, flip, LinearIsometryEquiv.piLpCongrRight_apply, WithLp.ofLp_toLp,
    Fin.addCases_right]
  split <;> rfl

private theorem coord_inner {m : ℕ} (i : Fin m) (g : E m) :
    inner ℝ ((EuclideanSpace.basisFun (Fin m) ℝ) i) g = g i := by
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

private theorem inner_integrable {m : ℕ} (x : E m) :
    Integrable (fun g : E m ↦ inner ℝ x g) (γ m) :=
  (IsGaussian.integrable_fun_id (μ := γ m)).const_inner x

private theorem coord_integrable {m : ℕ} (i : Fin m) :
    Integrable (fun g : E m ↦ g i) (γ m) := by
  simpa only [coord_inner] using inner_integrable (EuclideanSpace.basisFun (Fin m) ℝ i)

private theorem integral_coord {m : ℕ} (i : Fin m) : (∫ g, g i ∂γ m) = 0 := by
  simp only [← coord_inner i]
  exact integral_strongDual_stdGaussian (innerSL ℝ (EuclideanSpace.basisFun (Fin m) ℝ i))

private def pairMean : ℝ := (∫ t : ℝ, |t| ∂gaussianReal 0 2) / 2

private theorem pairMean_pos : 0 < pairMean := by
  unfold pairMean
  apply div_pos _ (by norm_num)
  have hig : Integrable (fun t : ℝ ↦ |t|) (gaussianReal 0 2) :=
    (IsGaussian.integrable_fun_id (μ := gaussianReal 0 2)).abs
  by_contra! h
  have hz : (∫ t : ℝ, |t| ∂gaussianReal 0 2) = 0 :=
    le_antisymm h (integral_nonneg fun t ↦ abs_nonneg t)
  have hae := (integral_eq_zero_iff_of_nonneg (fun t ↦ abs_nonneg t) hig).1 hz
  have he : (id : ℝ → ℝ) =ᵐ[gaussianReal 0 2] (fun _ ↦ 0) :=
    hae.mono fun t ht ↦ abs_eq_zero.1 ht
  have hv := variance_congr he
  rw [variance_id_gaussianReal] at hv
  have hv' : Var[fun _ : ℝ ↦ (0 : ℝ); gaussianReal 0 2] = 0 := variance_zero _
  rw [hv'] at hv
  norm_num at hv

private theorem integral_abs_coord_sub {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    (∫ g : E m, |g i - g j| ∂γ m) = ∫ t : ℝ, |t| ∂gaussianReal 0 2 := by
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  let L : StrongDual ℝ (E m) := innerSL ℝ (b i - b j)
  have hL (g : E m) : L g = g i - g j := by
    change inner ℝ (b i - b j) g = _
    rw [inner_sub_left, coord_inner, coord_inner]
  have hm : (γ m).map L = gaussianReal 0 2 := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian]
    have hn : ‖b i - b j‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, (orthonormal_iff_ite.1 b.orthonormal i j), if_neg hij,
        b.norm_eq_one, b.norm_eq_one]
      norm_num
    have hLn : ‖L‖ ^ 2 = 2 := by
      rw [show ‖L‖ = ‖b i - b j‖ from innerSL_apply_norm ℝ _]
      exact hn
    norm_num [hLn]
  rw [← hm, integral_map L.continuous.aemeasurable (by fun_prop)]
  simp only [hL]

private theorem integral_pair_max {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    (∫ g : E m, max (g i) (g j) ∂γ m) = pairMean := by
  have hi := coord_integrable i
  have hj := coord_integrable j
  have hijInt : Integrable (fun g : E m ↦ g i + g j) (γ m) := hi.add hj
  have habs : Integrable (fun g : E m ↦ |g i - g j|) (γ m) := (hi.sub hj).abs
  have h (g : E m) : max (g i) (g j) = (g i + g j + |g i - g j|) / 2 := by
    rcases le_total (g i) (g j) with hh | hh
    · rw [max_eq_right hh, abs_of_nonpos (sub_nonpos.mpr hh)]
      ring
    · rw [max_eq_left hh, abs_of_nonneg (sub_nonneg.mpr hh)]
      ring
  simp_rw [h]
  rw [integral_div, integral_add hijInt habs, integral_add hi hj,
    integral_coord, integral_coord, zero_add, zero_add, integral_abs_coord_sub hij, pairMean]

/-- Reflection in the shattered coordinates averages away all other coordinates. -/
private theorem width_of_shatters {d : ℕ} (hd : 0 < d) {A : Set (Simplex (d + d))}
    {F : Finset (Finset (Fin d))} {S : Finset (Fin d)} (hS : F.Shatters S)
    (hF : ∀ u ∈ F, cube hd u ∈ A) :
    (d : ℝ)⁻¹ * (S.card : ℝ) * pairMean ≤ width A := by
  obtain ⟨v, hv⟩ := hS.nonempty
  have hA : A.Nonempty := ⟨cube hd v, hF v hv⟩
  let f : E (d + d) → ℝ := fun g ↦ (d : ℝ)⁻¹ * ∑ i ∈ S, max (leftCoord g i) (rightCoord g i)
  have hf : Integrable f (γ (d + d)) := by
    apply Integrable.const_mul _ _
    apply integrable_finsetSum
    intro i _
    exact (coord_integrable (Fin.castAdd d i)).sup (coord_integrable (Fin.natAdd d i))
  have hpoint (g : E (d + d)) : f g ≤ (support A g + support A (flip S g)) / 2 := by
    let T := S.filter fun i ↦ rightCoord g i ≤ leftCoord g i
    obtain ⟨u, hu, he⟩ := hS (Finset.filter_subset _ _ : T ⊆ S)
    have hchoose (i : Fin d) (hi : i ∈ S) :
        i ∈ u ↔ rightCoord g i ≤ leftCoord g i := by
      have hh := Finset.ext_iff.1 he i
      simpa [T, hi] using hh
    have hsum : inner ℝ (cube hd u).val g + inner ℝ (cube hd u).val (flip S g) = 2 * f g := by
      rw [cube_inner, cube_inner, ← mul_add, ← Finset.sum_add_distrib]
      unfold f
      have hfilter : (∑ i ∈ S, 2 * max (leftCoord g i) (rightCoord g i)) =
          ∑ i : Fin d, if i ∈ S then 2 * max (leftCoord g i) (rightCoord g i) else 0 := by
        rw [← Finset.sum_filter]
        simp
      have hsum' : 2 * (∑ i ∈ S, max (leftCoord g i) (rightCoord g i)) =
          ∑ i : Fin d, if i ∈ S then 2 * max (leftCoord g i) (rightCoord g i) else 0 := by
        rw [Finset.mul_sum, hfilter]
      rw [mul_left_comm, hsum']
      congr 1
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [flip_left, flip_right]
      by_cases hi : i ∈ S
      · simp only [hi, if_true, hchoose i hi]
        split
        · rw [max_eq_left (by assumption)]
          ring
        · rw [max_eq_right (le_of_not_ge (by assumption))]
          ring
      · simp only [hi, if_false]
        split <;> ring
    linarith [le_support (hF u hu) g, le_support (hF u hu) (flip S g)]
  have hs := support_integrable hA
  have hm := stdGaussian_map (flip S)
  have hmapInt : Integrable (support A) ((γ (d + d)).map (flip S)) := by rwa [hm]
  have hs' : Integrable (fun g ↦ support A (flip S g)) (γ (d + d)) :=
    hmapInt.comp_measurable (flip S).continuous.measurable
  have hi' : (∫ g, support A (flip S g) ∂γ (d + d)) = ∫ g, support A g ∂γ (d + d) := by
    rw [← integral_map (flip S).continuous.aemeasurable hmapInt.aestronglyMeasurable, hm]
  have hint := integral_mono hf ((hs.add hs').div_const 2) hpoint
  change (∫ g, f g ∂γ (d + d)) ≤
    ∫ g, (support A g + support A (flip S g)) / 2 ∂γ (d + d) at hint
  rw [integral_div, integral_add hs hs', hi'] at hint
  have hwidth : (∫ g, support A g ∂γ (d + d)) = width A := rfl
  rw [hwidth] at hint
  unfold f at hint
  rw [integral_const_mul, integral_finsetSum] at hint
  · have key (i : Fin d) : (∫ g, max (leftCoord g i) (rightCoord g i) ∂γ (d + d)) = pairMean := by
      apply integral_pair_max
      intro he
      have he' := congrArg Fin.val he
      simp at he'
      omega
    simpa [key, mul_assoc, ← two_mul] using hint
  · intro i _
    exact (coord_integrable (Fin.castAdd d i)).sup (coord_integrable (Fin.natAdd d i))

private theorem large_label_cell {D d n : ℕ} (hD : 0 < D) (hd : d = 8 * D)
    (hn : maxCells n = 2 ^ (2 * D)) (labels : Labels (Simplex (d + d))) :
    ∃ x : Simplex (d + d), pairMean / 8 ≤ width (cell labels n x) := by
  classical
  have hd' : 0 < d := by omega
  let label := fun u : Finset (Fin d) ↦ labels n (cube hd' u)
  have hcard : Fintype.card (Fin (maxCells n)) * 2 ^ (6 * D) ≤ Fintype.card (Finset (Fin d)) := by
    simp only [Fintype.card_fin, Fintype.card_finset, hn, ← pow_add]
    rw [hd, show 2 * D + 6 * D = 8 * D by omega]
  have : Nonempty (Fin (maxCells n)) := ⟨⟨0, by rw [hn]; positivity⟩⟩
  obtain ⟨a, ha⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (f := label) hcard
  let F : Finset (Finset (Fin d)) := Finset.univ.filter fun u ↦ label u = a
  change 2 ^ (6 * D) ≤ F.card at ha
  obtain ⟨S, hScard, hS⟩ := shatters_large hD hd F ha
  obtain ⟨v, hv⟩ := hS.nonempty
  have hmem {u : Finset (Fin d)} (hu : u ∈ F) : label u = a :=
    (Finset.mem_filter.1 hu).2
  refine ⟨cube hd' v, le_trans ?_
    (width_of_shatters hd' hS fun u hu ↦ (hmem hu).trans (hmem hv).symm)⟩
  have hdR : 0 < (d : ℝ) := by positivity
  have hsR : (D : ℝ) ≤ S.card := by exact_mod_cast hScard
  have heR : (d : ℝ) = 8 * (D : ℝ) := by exact_mod_cast hd
  calc
    pairMean / 8 = (d : ℝ)⁻¹ * (D : ℝ) * pairMean := by
      rw [heR]
      have hDn : (D : ℝ) ≠ 0 := by positivity
      field_simp
    _ ≤ _ := by gcongr; exact pairMean_pos.le

private theorem sqrt_two_pow_sq (n : ℕ) : ((Real.sqrt 2) ^ n) ^ 2 = (2 : ℝ) ^ n := by
  rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (by norm_num)]

private theorem sqrt_two_pow_even (n : ℕ) : (Real.sqrt 2) ^ (2 * n) = (2 : ℝ) ^ n := by
  rw [pow_mul, Real.sq_sqrt (by norm_num)]

private theorem inv_sqrt_two_le : (Real.sqrt 2)⁻¹ ≤ 3 / 4 := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hlo : (4 : ℝ) / 3 ≤ Real.sqrt 2 := by
    refine le_of_sq_le_sq ?_ hs.le
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  rw [inv_eq_one_div, div_le_iff₀ hs]
  linarith

private theorem weighted_ediam_le {m : ℕ} {A : Set (Simplex m)} {w b : ℝ}
    (hw : 0 < w) (h : ∀ x ∈ A, ∀ y ∈ A, w * dist x y ≤ b) :
    ENNReal.ofReal w * Metric.ediam A ≤ ENNReal.ofReal b := by
  have hdiam : Metric.ediam A ≤ ENNReal.ofReal (b / w) := Metric.ediam_le_iff.2
    (fun x hx y hy ↦ by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hw).2 (by simpa [mul_comm] using h x hx y hy)))
  calc
    _ ≤ ENNReal.ofReal w * ENNReal.ofReal (b / w) := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul hw.le]
      congr 1
      field_simp

private theorem grid_capacity_for_pow {k m : ℕ} (hk : 2 ≤ k) (hm : m = 2 ^ (4 * k + 4)) :
    m + 1 ≤ 2 ^ (2 ^ (2 * k)) := by
  have hexp : 4 * k + 5 ≤ 2 ^ (2 * k) := by
    clear hm
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      norm_num
      omega
  calc
    m + 1 ≤ 2 ^ (4 * k + 5) := by
      rw [hm]
      exact Nat.succ_le_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hexp

set_option maxHeartbeats 1000000 in
private theorem diameter_upper {m k : ℕ} (hk : 2 ≤ k) (hm : m = 2 ^ (4 * k + 4)) :
    partitionInfimum (Metric.ediam : Set (Simplex m) → ℝ≥0∞) ≤
      ENNReal.ofReal ((12 * (k : ℝ) + 12) * (2 : ℝ) ^ k) := by
  classical
  let l := 2 * k
  let M := 4 * k + 4
  let K := l + M
  have hl : 0 < l := by dsimp [l]; omega
  let labels : Labels (Simplex m) := gridLabels hl (grid_capacity_for_pow hk hm)
  refine (iInf_le _ ⟨labels, gridLabels_refines hl (grid_capacity_for_pow hk hm)⟩).trans ?_
  unfold partitionCost
  refine iSup_le fun x ↦ ?_
  let f : ℕ → ℝ≥0∞ := fun n ↦
    ENNReal.ofReal ((Real.sqrt 2) ^ n) * Metric.ediam (cell labels n x)
  change ∑' n, f n ≤ _
  have hsq (n : ℕ) : 0 < (Real.sqrt 2) ^ n := by positivity
  have hsame {n : ℕ} {y z : Simplex m} (hy : y ∈ cell labels n x) (hz : z ∈ cell labels n x) :
      rounded (grid l n) y = rounded (grid l n) z :=
    (gridLabels_eq hl (grid_capacity_for_pow hk hm)).1 (hy.trans hz.symm)
  have hdiam (n : ℕ) : f n ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ k) := by
    apply weighted_ediam_le (hsq n)
    intro y hy z hz
    by_cases hn : l ≤ n
    · have hq : grid l n = 2 ^ (n - l) := if_pos hn
      have hqp : 0 < grid l n := by rw [hq]; positivity
      have hd := (dist_sq_rounded hqp (hsame hy hz)).1
      rw [hq, Nat.cast_pow, Nat.cast_ofNat] at hd
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, sqrt_two_pow_sq]
      calc
        _ ≤ (2 : ℝ) ^ n * (2 / (2 : ℝ) ^ (n - l)) :=
          mul_le_mul_of_nonneg_left hd (by positivity)
        _ = 2 * (2 : ℝ) ^ l := by
          conv_lhs => congr; rw [← Nat.add_sub_of_le hn, pow_add]
          field_simp
        _ ≤ (2 * (2 : ℝ) ^ k) ^ 2 := by
          dsimp [l]
          rw [mul_comm 2 k, pow_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    · have hdist : dist y z ≤ 2 := calc
        _ = ‖y.val - z.val‖ := rfl
        _ ≤ ‖y.val‖ + ‖z.val‖ := norm_sub_le _ _
        _ ≤ _ := by linarith [simplex_norm y, simplex_norm z]
      have hs : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
      have hw : (Real.sqrt 2) ^ n ≤ (2 : ℝ) ^ k := by
        rw [← sqrt_two_pow_even]
        exact pow_le_pow_right₀ hs (by dsimp [l] at hn; omega)
      simpa [mul_comm] using mul_le_mul hw hdist dist_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ k)
  have htail (j : ℕ) : f (j + K) ≤ ENNReal.ofReal ((2 : ℝ) ^ k * (3 / 4 : ℝ) ^ j) := by
    apply weighted_ediam_le (hsq _)
    intro y hy z hz
    have hq : grid l (j + K) = 2 ^ (j + M) := by
      have hle : l ≤ j + K := by dsimp [K]; omega
      rw [grid, if_pos hle, show j + K - l = j + M by dsimp [K]; omega]
    have hqp : 0 < grid l (j + K) := by rw [hq]; positivity
    have hd := (dist_sq_rounded hqp (hsame hy hz)).2
    have hmR : (m : ℝ) = (2 : ℝ) ^ M := by exact_mod_cast hm
    rw [hq, Nat.cast_pow, Nat.cast_ofNat, hmR] at hd
    refine le_trans (b := (2 : ℝ) ^ k * ((Real.sqrt 2)⁻¹) ^ j) ?_ ?_
    · apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, sqrt_two_pow_sq]
      calc
        _ ≤ (2 : ℝ) ^ (j + K) * ((2 : ℝ) ^ M * (1 / (2 : ℝ) ^ (j + M)) ^ 2) :=
          mul_le_mul_of_nonneg_left hd (by positivity)
        _ = ((2 : ℝ) ^ k * ((Real.sqrt 2)⁻¹) ^ j) ^ 2 := by
          have he : (((Real.sqrt 2)⁻¹) ^ j) ^ 2 = ((2 : ℝ) ^ j)⁻¹ := by
            rw [inv_pow, inv_pow, sqrt_two_pow_sq]
          rw [mul_pow, he]
          dsimp only [K]
          rw [pow_add _ j, pow_add _ l, pow_add _ j, ← pow_mul, mul_comm k 2]
          change (2 : ℝ) ^ j * (2 ^ l * 2 ^ M) * (2 ^ M * (1 / (2 ^ j * 2 ^ M)) ^ 2) =
            (2 : ℝ) ^ l * (2 ^ j)⁻¹
          field_simp
    · gcongr
      exact inv_sqrt_two_le
  have hfinite : ∑ n ∈ Finset.range K, f n ≤ ENNReal.ofReal ((K : ℝ) * (2 * (2 : ℝ) ^ k)) := calc
    _ ≤ ∑ _n ∈ Finset.range K, ENNReal.ofReal (2 * (2 : ℝ) ^ k) :=
      Finset.sum_le_sum fun n _ ↦ hdiam n
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg K)]
  have hgeom : ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ k * (3 / 4 : ℝ) ^ j) =
      ENNReal.ofReal (4 * (2 : ℝ) ^ k) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (3 / 4 : ℝ)) (by norm_num)).mul_left _),
      tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : 0 ≤ (3 / 4 : ℝ)) (by norm_num)]
    norm_num [mul_comm]
  calc
    ∑' n, f n = (∑ n ∈ Finset.range K, f n) + ∑' j, f (j + K) :=
      (Summable.sum_add_tsum_nat_add' (f := f) (k := K) ENNReal.summable).symm
    _ ≤ ENNReal.ofReal ((K : ℝ) * (2 * (2 : ℝ) ^ k)) + ENNReal.ofReal (4 * (2 : ℝ) ^ k) :=
      add_le_add hfinite ((ENNReal.tsum_le_tsum htail).trans_eq hgeom)
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      dsimp [K, l, M]
      push_cast
      ring

private def halfDimension (k : ℕ) : ℕ := 8 * 2 ^ (4 * k)

private theorem fullDimension (k : ℕ) :
    halfDimension k + halfDimension k = 2 ^ (4 * k + 4) := by
  rw [halfDimension, pow_add]
  norm_num
  omega

private theorem width_lower (k : ℕ) :
    ENNReal.ofReal ((pairMean / 8) * (2 : ℝ) ^ (2 * k)) ≤
      partitionInfimum (fun A : Set (Simplex (halfDimension k + halfDimension k)) ↦
        ENNReal.ofReal (width A)) := by
  refine le_iInf fun labels ↦ ?_
  let n := 4 * k + 1
  let D := 2 ^ (4 * k)
  have hn : maxCells n = 2 ^ (2 * D) := by
    change 2 ^ (2 ^ (4 * k + 1)) = 2 ^ (2 * D)
    rw [pow_succ 2 (4 * k), mul_comm, show 2 ^ (4 * k) = D from rfl]
  obtain ⟨x, hx⟩ := large_label_cell (D := D) (d := halfDimension k)
    (by dsimp [D]; positivity) rfl hn labels.val
  have hw : (2 : ℝ) ^ (2 * k) ≤ (Real.sqrt 2) ^ n := by
    rw [← sqrt_two_pow_even]
    exact pow_le_pow_right₀ (Real.one_le_sqrt.2 (by norm_num)) (by dsimp [n]; omega)
  calc
    _ ≤ ENNReal.ofReal (((Real.sqrt 2) ^ n) * width (cell labels.val n x)) := by
      apply ENNReal.ofReal_le_ofReal
      rw [mul_comm (pairMean / 8)]
      exact mul_le_mul hw hx (div_nonneg pairMean_pos.le (by norm_num)) (by positivity)
    _ = ENNReal.ofReal ((Real.sqrt 2) ^ n) * ENNReal.ofReal (width (cell labels.val n x)) :=
      ENNReal.ofReal_mul (by positivity)
    _ ≤ ∑' j, ENNReal.ofReal ((Real.sqrt 2) ^ j) * ENNReal.ofReal (width (cell labels.val j x)) :=
      ENNReal.le_tsum n
    _ ≤ _ := le_iSup (fun x ↦
      ∑' j, ENNReal.ofReal ((Real.sqrt 2) ^ j) * ENNReal.ofReal (width (cell labels.val j x))) x

open Filter
open scoped Topology

private theorem false_bound : ¬ (type_of% @OMA.S_mo_508855.main) := by
  rintro ⟨C, p, hC, hp, h⟩
  let a := ⌈p⌉₊
  have ha : p ≤ (a : ℝ) := Nat.le_ceil p
  let c := pairMean / 8
  have hc : 0 < c := div_pos pairMean_pos (by norm_num)
  have hlimit : Tendsto (fun k : ℕ ↦
      (C * 24 * (8 : ℝ) ^ a) * ((k : ℝ) ^ (a + 1) * (1 / 2 : ℝ) ^ k)) atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_const_mul_const_pow_of_lt_one (a + 1)
        (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)).const_mul (C * 24 * (8 : ℝ) ^ a)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hlimit.eventually (gt_mem_nhds hc))
  let k := max 2 k₀
  have hk : 2 ≤ k := le_max_left _ _
  have hsmall := hk₀ k (le_max_right _ _)
  let m := halfDimension k + halfDimension k
  have hm : m = 2 ^ (4 * k + 4) := fullDimension k
  have hmpos : 0 < m := by rw [hm]; positivity
  have hbound : c * (2 : ℝ) ^ (2 * k) ≤
      (C * Real.log (m : ℝ) ^ p) * ((12 * (k : ℝ) + 12) * (2 : ℝ) ^ k) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
    rw [ENNReal.ofReal_mul (p := C * Real.log (m : ℝ) ^ p) (by positivity)]
    have hdu := diameter_upper hk hm
    exact (width_lower k).trans ((h m hmpos).trans (by gcongr))
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hmR : (m : ℝ) = (2 : ℝ) ^ (4 * k + 4) := by exact_mod_cast hm
  have hlog0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hmpos)
  have hlog : Real.log (m : ℝ) ≤ 8 * (k : ℝ) := by
    rw [hmR, Real.log_pow]
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h
      exact h
    calc
      _ ≤ ((4 * k + 4 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 (by positivity)
      _ ≤ _ := by push_cast; linarith
  have hpowers : Real.log (m : ℝ) ^ p ≤ (8 * (k : ℝ)) ^ a := by
    calc
      _ ≤ (8 * (k : ℝ)) ^ p := Real.rpow_le_rpow hlog0 hlog hp.le
      _ ≤ (8 * (k : ℝ)) ^ (a : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) ha
      _ = _ := Real.rpow_natCast _ _
  have hgrown : c * (2 : ℝ) ^ (2 * k) ≤
      (C * 24 * (8 : ℝ) ^ a) * ((k : ℝ) ^ (a + 1) * (2 : ℝ) ^ k) := by
    refine hbound.trans ?_
    calc
      _ ≤ (C * (8 * (k : ℝ)) ^ a) * ((24 * (k : ℝ)) * (2 : ℝ) ^ k) := by
        gcongr
        linarith
      _ = _ := by rw [mul_pow, pow_succ]; ring
  have hpow : 0 < (2 : ℝ) ^ k := by positivity
  have hle : c ≤ (C * 24 * (8 : ℝ) ^ a) * ((k : ℝ) ^ (a + 1) * (1 / 2 : ℝ) ^ k) := by
    rw [mul_comm 2 k, pow_mul] at hgrown
    have hc' : c * (2 : ℝ) ^ k ≤ (C * 24 * (8 : ℝ) ^ a) * (k : ℝ) ^ (a + 1) := by
      apply le_of_mul_le_mul_right _ hpow
      simpa only [pow_two, mul_assoc] using hgrown
    rw [div_pow, one_pow, ← mul_assoc, mul_one_div, le_div_iff₀ hpow]
    exact hc'
  exact (not_lt_of_ge hle) hsmall

end
end OMA.P_mo_508855

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_508855.main) :=
  OMA.P_mo_508855.false_bound
