import OMAStatements.S_mo_488481

open OMA.S_mo_488481
open Filter Set Topology
open scoped Manifold ContDiff Classical

namespace OMA.P_mo_488481

/-! ### Discrete Heisenberg group and its flat Lorentz affine action -/

structure Heis where
  k : ℤ
  l : ℤ
  m : ℤ

lemma Heis.ext {g₁ g₂ : Heis} (hk : g₁.k = g₂.k) (hl : g₁.l = g₂.l) (hm : g₁.m = g₂.m) :
    g₁ = g₂ := by
  cases g₁; cases g₂; congr

instance : Group Heis where
  one := ⟨0, 0, 0⟩
  mul g₁ g₂ := ⟨g₁.k + g₂.k - g₁.m * g₂.l, g₁.l + g₂.l, g₁.m + g₂.m⟩
  inv g := ⟨-g.k - g.m * g.l, -g.l, -g.m⟩
  mul_assoc a b c := by
    apply Heis.ext
    · change (a.k + b.k - a.m * b.l) + c.k - (a.m + b.m) * c.l =
        a.k + (b.k + c.k - b.m * c.l) - a.m * (b.l + c.l); ring
    · change (a.l + b.l) + c.l = a.l + (b.l + c.l); ring
    · change (a.m + b.m) + c.m = a.m + (b.m + c.m); ring
  one_mul a := by
    apply Heis.ext
    · change 0 + a.k - 0 * a.l = a.k; ring
    · change 0 + a.l = a.l; ring
    · change 0 + a.m = a.m; ring
  mul_one a := by
    apply Heis.ext
    · change a.k + 0 - a.m * 0 = a.k; ring
    · change a.l + 0 = a.l; ring
    · change a.m + 0 = a.m; ring
  inv_mul_cancel a := by
    apply Heis.ext
    · change (-a.k - a.m * a.l) + a.k - (-a.m) * a.l = 0; ring
    · change (-a.l) + a.l = 0; ring
    · change (-a.m) + a.m = 0; ring

instance : Infinite Heis :=
  Infinite.of_injective (fun n : ℤ => (⟨n, 0, 0⟩ : Heis)) fun _ _ h => congrArg Heis.k h

noncomputable def heisLinMap (m : ℝ) : Space →ₗ[ℝ] Space where
  toFun u := (u.1 - m * u.2.1 - (m ^ 2 / 2) * u.2.2, u.2.1 + m * u.2.2, u.2.2)
  map_add' u v := by ext <;> dsimp <;> ring
  map_smul' c u := by ext <;> dsimp <;> ring

noncomputable def heisLin (m : ℝ) : Space →L[ℝ] Space :=
  (heisLinMap m).toContinuousLinearMap

lemma heisLin_apply (m : ℝ) (u : Space) :
    heisLin m u = (u.1 - m * u.2.1 - (m ^ 2 / 2) * u.2.2, u.2.1 + m * u.2.2, u.2.2) :=
  rfl

lemma lorentzForm_heisLin (m : ℝ) (u v : Space) :
    lorentzForm (heisLin m u) (heisLin m v) = lorentzForm u v := by
  simp only [lorentzForm, heisLin_apply]
  ring

noncomputable def heisTrans (g : Heis) : Space :=
  (-((g.m : ℝ) ^ 3) / 6 + (g.k : ℝ), (g.m : ℝ) ^ 2 / 2 + (g.l : ℝ), (g.m : ℝ))

noncomputable instance : MulAction Heis Space where
  smul g u := heisLin g.m u + heisTrans g
  one_smul u := by
    change heisLin (0 : ℤ) u + heisTrans ⟨0, 0, 0⟩ = u
    ext <;> simp [heisLin_apply, heisTrans]
  mul_smul g₁ g₂ u := by
    change heisLin (g₁.m + g₂.m : ℤ) u +
        heisTrans ⟨g₁.k + g₂.k - g₁.m * g₂.l, g₁.l + g₂.l, g₁.m + g₂.m⟩ =
      heisLin g₁.m (heisLin g₂.m u + heisTrans g₂) + heisTrans g₁
    ext <;> simp [heisLin_apply, heisTrans] <;> ring

lemma smul_eq (g : Heis) (u : Space) : g • u = heisLin g.m u + heisTrans g := rfl

instance : ContinuousConstSMul Heis Space where
  continuous_const_smul g := (heisLin g.m).continuous.add continuous_const

/-! ### Quotient manifold and covering map -/

def M : Type := MulAction.orbitRel.Quotient Heis Space

instance : TopologicalSpace M :=
  inferInstanceAs (TopologicalSpace (Quotient (MulAction.orbitRel Heis Space)))

noncomputable def q : Space → M := Quotient.mk (MulAction.orbitRel Heis Space)

lemma q_smul (g : Heis) (u : Space) : q (g • u) = q u :=
  Quotient.sound ⟨g, rfl⟩

def boxR (δ : ℝ) (p : Space) : Set Space :=
  {u | |u.1 - p.1| < δ ∧ |u.2.1 - p.2.1| < δ ∧ |u.2.2 - p.2.2| < δ}

def box (p : Space) : Set Space := boxR (1 / 4) p

lemma mem_boxR_self {δ : ℝ} (hδ : 0 < δ) (p : Space) : p ∈ boxR δ p := by
  simp [boxR, hδ]

lemma mem_box_self (p : Space) : p ∈ box p :=
  mem_boxR_self (by norm_num) p

lemma isOpen_boxR (δ : ℝ) (p : Space) : IsOpen (boxR δ p) := by
  have h1 : IsOpen {u : Space | |u.1 - p.1| < δ} :=
    isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const
  have h2 : IsOpen {u : Space | |u.2.1 - p.2.1| < δ} :=
    isOpen_lt (continuous_abs.comp ((continuous_fst.comp continuous_snd).sub continuous_const))
      continuous_const
  have h3 : IsOpen {u : Space | |u.2.2 - p.2.2| < δ} :=
    isOpen_lt (continuous_abs.comp ((continuous_snd.comp continuous_snd).sub continuous_const))
      continuous_const
  exact h1.inter (h2.inter h3)

lemma isOpen_box (p : Space) : IsOpen (box p) := isOpen_boxR (1 / 4) p

lemma int_eq_zero_of_abs_lt_half {n : ℤ} (h : |(n : ℝ)| < 1 / 2) : n = 0 := by
  rcases abs_lt.mp h with ⟨hl, hr⟩
  have h1 : (-1 : ℤ) < n := by exact_mod_cast (by linarith : (-1 : ℝ) < (n : ℝ))
  have h2 : n < (1 : ℤ) := by exact_mod_cast (by linarith : (n : ℝ) < (1 : ℝ))
  omega

lemma box_disjoint (p : Space) (g : Heis) (h : ((g • ·) '' box p ∩ box p).Nonempty) : g = 1 := by
  rcases h with ⟨v, ⟨u, hu, rfl⟩, hv⟩
  rcases hu with ⟨hu1, hu2, hu3⟩
  rcases hv with ⟨hv1, hv2, hv3⟩
  have hmz : (g • u).2.2 = u.2.2 + g.m := by
    simp [smul_eq, heisLin_apply, heisTrans]
  have hm_abs : |(g.m : ℝ)| < 1 / 2 := by
    have hEq : (g.m : ℝ) = ((g • u).2.2 - p.2.2) - (u.2.2 - p.2.2) := by linarith
    rw [hEq]
    calc |((g • u).2.2 - p.2.2) - (u.2.2 - p.2.2)|
        ≤ |(g • u).2.2 - p.2.2| + |u.2.2 - p.2.2| := abs_sub _ _
      _ < 1 / 4 + 1 / 4 := add_lt_add hv3 hu3
      _ = 1 / 2 := by norm_num
  have hm : g.m = 0 := int_eq_zero_of_abs_lt_half hm_abs
  have hly : (g • u).2.1 = u.2.1 + g.l := by
    simp [smul_eq, heisLin_apply, heisTrans, hm]
  have hl_abs : |(g.l : ℝ)| < 1 / 2 := by
    have hEq : (g.l : ℝ) = ((g • u).2.1 - p.2.1) - (u.2.1 - p.2.1) := by linarith
    rw [hEq]
    calc |((g • u).2.1 - p.2.1) - (u.2.1 - p.2.1)|
        ≤ |(g • u).2.1 - p.2.1| + |u.2.1 - p.2.1| := abs_sub _ _
      _ < 1 / 4 + 1 / 4 := add_lt_add hv2 hu2
      _ = 1 / 2 := by norm_num
  have hl : g.l = 0 := int_eq_zero_of_abs_lt_half hl_abs
  have hkx : (g • u).1 = u.1 + g.k := by
    simp [smul_eq, heisLin_apply, heisTrans, hm]
  have hk_abs : |(g.k : ℝ)| < 1 / 2 := by
    have hEq : (g.k : ℝ) = ((g • u).1 - p.1) - (u.1 - p.1) := by linarith
    rw [hEq]
    calc |((g • u).1 - p.1) - (u.1 - p.1)|
        ≤ |(g • u).1 - p.1| + |u.1 - p.1| := abs_sub _ _
      _ < 1 / 4 + 1 / 4 := add_lt_add hv1 hu1
      _ = 1 / 2 := by norm_num
  have hk : g.k = 0 := int_eq_zero_of_abs_lt_half hk_abs
  exact Heis.ext hk hl hm

lemma isQuotientCoveringMap_q : IsQuotientCoveringMap q Heis where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  toContinuousConstSMul := inferInstance
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint p := ⟨box p, (isOpen_box p).mem_nhds (mem_box_self p), box_disjoint p⟩

lemma isOpenMap_q : IsOpenMap q :=
  isQuotientCoveringMap_q.isOpenQuotientMap.isOpenMap

lemma continuous_q : Continuous q :=
  isQuotientCoveringMap_q.isCoveringMap.continuous

lemma surjective_q : Function.Surjective q :=
  isQuotientCoveringMap_q.surjective

lemma injOn_q_box (p : Space) : Set.InjOn q (box p) := by
  intro u hu v hv hq
  obtain ⟨g, hg⟩ := isQuotientCoveringMap_q.apply_eq_iff_mem_orbit.mp hq
  have hg1 : g = 1 := box_disjoint p g ⟨u, ⟨v, hv, hg⟩, hu⟩
  dsimp at hg
  rw [hg1, one_smul] at hg
  exact hg.symm

/-! ### Topological properties of M -/

instance : SecondCountableTopology M :=
  isQuotientCoveringMap_q.toIsQuotientMap.secondCountableTopology isOpenMap_q

instance : ConnectedSpace M :=
  { toPreconnectedSpace := ⟨by
      rw [← surjective_q.range_eq]
      exact (isConnected_range continuous_q).isPreconnected⟩
    toNonempty := ⟨q 0⟩ }

instance : CompactSpace M := by
  refine ⟨?_⟩
  let K : Set Space := Set.Icc 0 1 ×ˢ (Set.Icc 0 1 ×ˢ Set.Icc 0 1)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hsurj : q '' K = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨u, rfl⟩ := surjective_q y
    let m : ℤ := -⌊u.2.2⌋
    let u₁ : Space := (⟨0, 0, m⟩ : Heis) • u
    let l : ℤ := -⌊u₁.2.1⌋
    let k : ℤ := -⌊u₁.1⌋
    let u₂ : Space := (⟨k, l, 0⟩ : Heis) • u₁
    refine ⟨u₂, ⟨?_, ?_, ?_⟩, ?_⟩
    · have h1 : u₂.1 = u₁.1 - ⌊u₁.1⌋ := by
        simp [u₂, k, smul_eq, heisLin_apply, heisTrans, sub_eq_add_neg]
      rw [h1]
      exact ⟨sub_nonneg.mpr (Int.floor_le u₁.1), by linarith [Int.lt_floor_add_one u₁.1]⟩
    · have h2 : u₂.2.1 = u₁.2.1 - ⌊u₁.2.1⌋ := by
        simp [u₂, l, smul_eq, heisLin_apply, heisTrans, sub_eq_add_neg]
      rw [h2]
      exact ⟨sub_nonneg.mpr (Int.floor_le u₁.2.1), by linarith [Int.lt_floor_add_one u₁.2.1]⟩
    · have h3 : u₂.2.2 = u.2.2 - ⌊u.2.2⌋ := by
        simp [u₂, u₁, m, smul_eq, heisLin_apply, heisTrans, sub_eq_add_neg]
      rw [h3]
      exact ⟨sub_nonneg.mpr (Int.floor_le u.2.2), by linarith [Int.lt_floor_add_one u.2.2]⟩
    · rw [q_smul, q_smul]
  rw [← hsurj]
  exact hK.image continuous_q

lemma abs_le_abs_sub_int {d : ℝ} (hd1 : -(1 / 2 : ℝ) ≤ d) (hd2 : d < 1 / 2) (n : ℤ) :
    |d| ≤ |d - n| := by
  by_cases hn : n = 0
  · simp [hn]
  · have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
      exact_mod_cast this
    have hd_le : |d| ≤ 1 / 2 := abs_le.mpr ⟨hd1, le_of_lt hd2⟩
    have htri : |(n : ℝ)| - |d| ≤ |d - n| := by
      have hsub := abs_sub_abs_le_abs_sub (n : ℝ) d
      rw [abs_sub_comm] at hsub
      exact hsub
    linarith

instance : T2Space M := by
  refine ⟨fun y₁ y₂ hne => ?_⟩
  obtain ⟨p₁, rfl⟩ := surjective_q y₁
  obtain ⟨p₂, rfl⟩ := surjective_q y₂
  let m₀ : ℤ := ⌊p₁.2.2 - p₂.2.2 + 1 / 2⌋
  let p₂' : Space := (⟨0, 0, m₀⟩ : Heis) • p₂
  have hp₂' : q p₂' = q p₂ := q_smul _ _
  have hdz_eq : p₁.2.2 - p₂'.2.2 = (p₁.2.2 - p₂.2.2) - m₀ := by
    simp [p₂', smul_eq, heisLin_apply, heisTrans]
    ring
  have hdz1 : -(1 / 2 : ℝ) ≤ p₁.2.2 - p₂'.2.2 := by
    rw [hdz_eq]
    have := Int.floor_le (p₁.2.2 - p₂.2.2 + 1 / 2)
    linarith
  have hdz2 : p₁.2.2 - p₂'.2.2 < 1 / 2 := by
    rw [hdz_eq]
    have := Int.lt_floor_add_one (p₁.2.2 - p₂.2.2 + 1 / 2)
    linarith
  by_cases hdz : p₁.2.2 - p₂'.2.2 ≠ 0
  · let δ : ℝ := |p₁.2.2 - p₂'.2.2| / 2
    have hδ : 0 < δ := half_pos (abs_pos.mpr hdz)
    refine ⟨q '' boxR δ p₁, q '' boxR δ p₂',
      isOpenMap_q _ (isOpen_boxR δ p₁), isOpenMap_q _ (isOpen_boxR δ p₂'),
      ⟨p₁, mem_boxR_self hδ p₁, rfl⟩,
      ⟨p₂', mem_boxR_self hδ p₂', hp₂'⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hqv⟩
    obtain ⟨g, hg⟩ := isQuotientCoveringMap_q.apply_eq_iff_mem_orbit.mp hqv
    have hzv : v.2.2 = u.2.2 + g.m := by
      have := congrArg (fun w : Space => w.2.2) hg.symm
      simpa [smul_eq, heisLin_apply, heisTrans] using this
    have hlt : |(p₁.2.2 - p₂'.2.2) - (-g.m : ℤ)| < |p₁.2.2 - p₂'.2.2| := by
      have hEq : (p₁.2.2 - p₂'.2.2) - (-g.m : ℤ) = (p₁.2.2 - u.2.2) + (v.2.2 - p₂'.2.2) := by
        push_cast; linarith
      rw [hEq]
      calc |(p₁.2.2 - u.2.2) + (v.2.2 - p₂'.2.2)|
          ≤ |p₁.2.2 - u.2.2| + |v.2.2 - p₂'.2.2| := abs_add_le _ _
        _ = |u.2.2 - p₁.2.2| + |v.2.2 - p₂'.2.2| := by rw [abs_sub_comm]
        _ < δ + δ := add_lt_add hu.2.2 hv.2.2
        _ = |p₁.2.2 - p₂'.2.2| := by simp [δ]
    exact not_le_of_gt hlt (abs_le_abs_sub_int hdz1 hdz2 (-g.m))
  · push_neg at hdz
    have hz_eq : p₁.2.2 = p₂'.2.2 := sub_eq_zero.mp hdz
    let k₀ : ℤ := ⌊p₁.1 - p₂'.1 + 1 / 2⌋
    let l₀ : ℤ := ⌊p₁.2.1 - p₂'.2.1 + 1 / 2⌋
    let p₂'' : Space := (⟨k₀, l₀, 0⟩ : Heis) • p₂'
    have hp₂'' : q p₂'' = q p₂ := by rw [q_smul, hp₂']
    have hz_eq'' : p₁.2.2 = p₂''.2.2 := by
      simp [p₂'', smul_eq, heisLin_apply, heisTrans, hz_eq]
    have hdx_eq : p₁.1 - p₂''.1 = (p₁.1 - p₂'.1) - k₀ := by
      simp [p₂'', smul_eq, heisLin_apply, heisTrans]; ring
    have hdy_eq : p₁.2.1 - p₂''.2.1 = (p₁.2.1 - p₂'.2.1) - l₀ := by
      simp [p₂'', smul_eq, heisLin_apply, heisTrans]; ring
    have hdx1 : -(1 / 2 : ℝ) ≤ p₁.1 - p₂''.1 := by
      rw [hdx_eq]; linarith [Int.floor_le (p₁.1 - p₂'.1 + 1 / 2)]
    have hdx2 : p₁.1 - p₂''.1 < 1 / 2 := by
      rw [hdx_eq]; linarith [Int.lt_floor_add_one (p₁.1 - p₂'.1 + 1 / 2)]
    have hdy1 : -(1 / 2 : ℝ) ≤ p₁.2.1 - p₂''.2.1 := by
      rw [hdy_eq]; linarith [Int.floor_le (p₁.2.1 - p₂'.2.1 + 1 / 2)]
    have hdy2 : p₁.2.1 - p₂''.2.1 < 1 / 2 := by
      rw [hdy_eq]; linarith [Int.lt_floor_add_one (p₁.2.1 - p₂'.2.1 + 1 / 2)]
    have hne_pt : p₁ ≠ p₂'' := fun h => hne (by rw [h, hp₂''])
    have hmax_pos : 0 < max |p₁.1 - p₂''.1| |p₁.2.1 - p₂''.2.1| := by
      by_contra hle
      push_neg at hle
      have hx0 : p₁.1 = p₂''.1 :=
        sub_eq_zero.mp (abs_nonpos_iff.mp (le_trans (le_max_left _ _) hle))
      have hy0 : p₁.2.1 = p₂''.2.1 :=
        sub_eq_zero.mp (abs_nonpos_iff.mp (le_trans (le_max_right _ _) hle))
      exact hne_pt (Prod.ext hx0 (Prod.ext hy0 hz_eq''))
    let δ : ℝ := min (1 / 4) (max |p₁.1 - p₂''.1| |p₁.2.1 - p₂''.2.1| / 2)
    have hδ : 0 < δ := lt_min (by norm_num) (half_pos hmax_pos)
    refine ⟨q '' boxR δ p₁, q '' boxR δ p₂'',
      isOpenMap_q _ (isOpen_boxR δ p₁), isOpenMap_q _ (isOpen_boxR δ p₂''),
      ⟨p₁, mem_boxR_self hδ p₁, rfl⟩,
      ⟨p₂'', mem_boxR_self hδ p₂'', hp₂''⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hqv⟩
    obtain ⟨g, hg⟩ := isQuotientCoveringMap_q.apply_eq_iff_mem_orbit.mp hqv
    have hzv : v.2.2 = u.2.2 + g.m := by
      have := congrArg (fun w : Space => w.2.2) hg.symm
      simpa [smul_eq, heisLin_apply, heisTrans] using this
    have hm_abs : |(g.m : ℝ)| < 1 / 2 := by
      have hEq : (g.m : ℝ) = (v.2.2 - p₂''.2.2) - (u.2.2 - p₁.2.2) := by linarith
      rw [hEq]
      calc |(v.2.2 - p₂''.2.2) - (u.2.2 - p₁.2.2)|
          ≤ |v.2.2 - p₂''.2.2| + |u.2.2 - p₁.2.2| := abs_sub _ _
        _ < δ + δ := add_lt_add hv.2.2 hu.2.2
        _ ≤ 1 / 4 + 1 / 4 := add_le_add (min_le_left _ _) (min_le_left _ _)
        _ = 1 / 2 := by norm_num
    have hm : g.m = 0 := int_eq_zero_of_abs_lt_half hm_abs
    have hxv : v.1 = u.1 + g.k := by
      have := congrArg (fun w : Space => w.1) hg.symm
      simpa [smul_eq, heisLin_apply, heisTrans, hm] using this
    have hyv : v.2.1 = u.2.1 + g.l := by
      have := congrArg (fun w : Space => w.2.1) hg.symm
      simpa [smul_eq, heisLin_apply, heisTrans, hm] using this
    have h2δ : 2 * δ ≤ max |p₁.1 - p₂''.1| |p₁.2.1 - p₂''.2.1| := by
      have := min_le_right (1 / 4 : ℝ) (max |p₁.1 - p₂''.1| |p₁.2.1 - p₂''.2.1| / 2)
      linarith
    rcases le_total |p₁.1 - p₂''.1| |p₁.2.1 - p₂''.2.1| with hle | hle
    · have hmax : max |p₁.1 - p₂''.1| |p₁.2.1 - p₂''.2.1| = |p₁.2.1 - p₂''.2.1| := max_eq_right hle
      have hlt : |(p₁.2.1 - p₂''.2.1) - (-g.l : ℤ)| < |p₁.2.1 - p₂''.2.1| := by
        have hEq : (p₁.2.1 - p₂''.2.1) - (-g.l : ℤ) = (p₁.2.1 - u.2.1) + (v.2.1 - p₂''.2.1) := by
          push_cast; linarith
        rw [hEq]
        calc |(p₁.2.1 - u.2.1) + (v.2.1 - p₂''.2.1)|
            ≤ |p₁.2.1 - u.2.1| + |v.2.1 - p₂''.2.1| := abs_add_le _ _
          _ = |u.2.1 - p₁.2.1| + |v.2.1 - p₂''.2.1| := by rw [abs_sub_comm]
          _ < δ + δ := add_lt_add hu.2.1 hv.2.1
          _ ≤ |p₁.2.1 - p₂''.2.1| := by linarith
      exact not_le_of_gt hlt (abs_le_abs_sub_int hdy1 hdy2 (-g.l))
    · have hmax : max |p₁.1 - p₂''.1| |p₁.2.1 - p₂''.2.1| = |p₁.1 - p₂''.1| := max_eq_left hle
      have hlt : |(p₁.1 - p₂''.1) - (-g.k : ℤ)| < |p₁.1 - p₂''.1| := by
        have hEq : (p₁.1 - p₂''.1) - (-g.k : ℤ) = (p₁.1 - u.1) + (v.1 - p₂''.1) := by
          push_cast; linarith
        rw [hEq]
        calc |(p₁.1 - u.1) + (v.1 - p₂''.1)|
            ≤ |p₁.1 - u.1| + |v.1 - p₂''.1| := abs_add_le _ _
          _ = |u.1 - p₁.1| + |v.1 - p₂''.1| := by rw [abs_sub_comm]
          _ < δ + δ := add_lt_add hu.1 hv.1
          _ ≤ |p₁.1 - p₂''.1| := by linarith
      exact not_le_of_gt hlt (abs_le_abs_sub_int hdx1 hdx2 (-g.k))

lemma infinite_fundamentalGroup : Infinite (FundamentalGroup M (q 0)) := by
  haveI : Infinite Heisᵐᵒᵖ :=
    Infinite.of_injective MulOpposite.op MulOpposite.op_injective
  exact Infinite.of_surjective
    (isQuotientCoveringMap_q.fundamentalGroupToMulOpposite ⟨0, rfl⟩)
    (isQuotientCoveringMap_q.fundamentalGroupToMulOpposite_surjective ⟨0, rfl⟩)

/-! ### Flat Lorentz affine atlas and smooth manifold structure -/

noncomputable def fwdChart (p : Space) : OpenPartialHomeomorph Space M where
  toFun := q
  invFun y := if h : y ∈ q '' box p then Classical.choose h else p
  source := box p
  target := q '' box p
  map_source' u hu := ⟨u, hu, rfl⟩
  map_target' y hy := by
    simp only [dif_pos hy]
    exact (Classical.choose_spec hy).1
  left_inv' u hu := by
    have hmem : q u ∈ q '' box p := ⟨u, hu, rfl⟩
    simp only [dif_pos hmem]
    exact injOn_q_box p (Classical.choose_spec hmem).1 hu (Classical.choose_spec hmem).2
  right_inv' y hy := by
    simp only [dif_pos hy]
    exact (Classical.choose_spec hy).2
  open_source := isOpen_box p
  open_target := isOpenMap_q _ (isOpen_box p)
  continuousOn_toFun := continuous_q.continuousOn
  continuousOn_invFun := by
    rw [continuousOn_open_iff (isOpenMap_q _ (isOpen_box p))]
    intro W hW
    have hEq : (q '' box p) ∩ (fun y => if h : y ∈ q '' box p then Classical.choose h else p) ⁻¹' W =
        q '' (box p ∩ W) := by
      ext y
      constructor
      · rintro ⟨hy, hWy⟩
        simp only [Set.mem_preimage, dif_pos hy] at hWy
        exact ⟨Classical.choose hy, ⟨(Classical.choose_spec hy).1, hWy⟩, (Classical.choose_spec hy).2⟩
      · rintro ⟨u, ⟨hu, hWu⟩, rfl⟩
        have hmem : q u ∈ q '' box p := ⟨u, hu, rfl⟩
        refine ⟨hmem, ?_⟩
        simp only [Set.mem_preimage, dif_pos hmem]
        have hEqU : Classical.choose hmem = u :=
          injOn_q_box p (Classical.choose_spec hmem).1 hu (Classical.choose_spec hmem).2
        rw [hEqU]
        exact hWu
    rw [hEq]
    exact isOpenMap_q _ ((isOpen_box p).inter hW)

noncomputable def chart (p : Space) : OpenPartialHomeomorph M Space :=
  (fwdChart p).symm

lemma chart_source (p : Space) : (chart p).source = q '' box p := rfl
lemma chart_target (p : Space) : (chart p).target = box p := rfl
lemma chart_symm_apply (p u : Space) : (chart p).symm u = q u := rfl

lemma chart_apply_q {p u : Space} (hu : u ∈ box p) : chart p (q u) = u :=
  (fwdChart p).left_inv hu

noncomputable def rep (y : M) : Space :=
  if y = q 0 then 0 else Quotient.out y

lemma q_rep (y : M) : q (rep y) = y := by
  unfold rep
  split_ifs with h
  · exact h.symm
  · exact Quotient.out_eq y

lemma rep_q_zero : rep (q 0) = 0 := by
  simp [rep]

noncomputable instance : ChartedSpace Space M where
  atlas := Set.range chart
  chartAt y := chart (rep y)
  mem_chart_source y := ⟨rep y, mem_box_self (rep y), q_rep y⟩
  chart_mem_atlas y := ⟨rep y, rfl⟩

lemma chartAt_q_zero : chartAt Space (q 0) = chart 0 := by
  change chart (rep (q 0)) = chart 0
  rw [rep_q_zero]

lemma chart_trans_eventuallyEq (p₁ p₂ : Space) {u : Space}
    (hu : u ∈ ((chart p₁).symm.trans (chart p₂)).source) :
    ∃ g : Heis, ((chart p₁).symm.trans (chart p₂)) =ᶠ[nhds u] (fun v => g • v) := by
  have hu1 : u ∈ box p₁ := hu.1
  have hu2 : q u ∈ q '' box p₂ := hu.2
  rcases hu2 with ⟨w, hw, hqw⟩
  obtain ⟨g, hg⟩ := isQuotientCoveringMap_q.apply_eq_iff_mem_orbit.mp hqw
  refine ⟨g, ?_⟩
  have hopen : IsOpen ((g • ·) ⁻¹' box p₂) :=
    (isOpen_box p₂).preimage (continuous_const_smul g)
  have hmem : u ∈ (g • ·) ⁻¹' box p₂ := by
    change g • u ∈ box p₂
    dsimp at hg
    rw [hg]
    exact hw
  filter_upwards [hopen.mem_nhds hmem] with v hv
  change chart p₂ (q v) = g • v
  rw [← q_smul g v]
  exact chart_apply_q hv

lemma hasFlatLorentzAtlas_M : HasFlatLorentzAtlas M := by
  intro e he f hf u hu
  rcases he with ⟨p₁, rfl⟩
  rcases hf with ⟨p₂, rfl⟩
  obtain ⟨g, hg⟩ := chart_trans_eventuallyEq p₁ p₂ hu
  exact ⟨heisLin g.m, heisTrans g, hg, lorentzForm_heisLin g.m⟩

lemma contDiff_heisSmul (g : Heis) : ContDiff ℝ ∞ (fun v : Space => g • v) :=
  (heisLin g.m).contDiff.add contDiff_const

lemma contDiffOn_chart_trans (p₁ p₂ : Space) :
    ContDiffOn ℝ ∞ ((chart p₁).symm.trans (chart p₂))
      ((chart p₁).symm.trans (chart p₂)).source := by
  intro u hu
  obtain ⟨g, hg⟩ := chart_trans_eventuallyEq p₁ p₂ hu
  exact ((contDiff_heisSmul g).contDiffAt.congr_of_eventuallyEq hg).contDiffWithinAt

instance : IsManifold 𝓘(ℝ, Space) ∞ M where
  compatible := by
    intro e₁ e₂ he₁ he₂
    rcases he₁ with ⟨p₁, rfl⟩
    rcases he₂ with ⟨p₂, rfl⟩
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    constructor
    · simpa [contDiffPregroupoid] using contDiffOn_chart_trans p₁ p₂
    · simpa [contDiffPregroupoid] using contDiffOn_chart_trans p₂ p₁

/-! ### Affine flow without invariant metric forms -/

def tildePhi (t : ℝ) (u : Space) : Space :=
  (u.1 + t * u.2.2, u.2.1 - t, u.2.2)

lemma tildePhi_smul (t : ℝ) (g : Heis) (u : Space) :
    tildePhi t (g • u) = g • tildePhi t u := by
  ext <;> simp [tildePhi, smul_eq, heisLin_apply, heisTrans] <;> ring

lemma tildePhi_zero (u : Space) : tildePhi 0 u = u := by
  ext <;> simp [tildePhi]

lemma tildePhi_add (s t : ℝ) (u : Space) : tildePhi (s + t) u = tildePhi s (tildePhi t u) := by
  ext <;> simp [tildePhi] <;> ring

noncomputable def Phi (p : ℝ × M) : M :=
  Quotient.liftOn p.2 (fun u => q (tildePhi p.1 u)) (by
    intro u₁ u₂ h
    rcases h with ⟨g, rfl⟩
    simp only [tildePhi_smul, q_smul])

lemma Phi_q (t : ℝ) (u : Space) : Phi (t, q u) = q (tildePhi t u) := rfl

lemma Phi_zero (y : M) : Phi (0, y) = y := by
  obtain ⟨u, rfl⟩ := surjective_q y
  simp [Phi_q, tildePhi_zero]

lemma Phi_add (s t : ℝ) (y : M) : Phi (s + t, y) = Phi (s, Phi (t, y)) := by
  obtain ⟨u, rfl⟩ := surjective_q y
  simp [Phi_q, tildePhi_add]

lemma contDiff_tildePhi : ContDiff ℝ ∞ (fun p : ℝ × Space => tildePhi p.1 p.2) := by
  unfold tildePhi
  refine (contDiff_fst.comp contDiff_snd |>.add
    (contDiff_fst.mul (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))).prodMk ?_
  refine ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).sub contDiff_fst).prodMk ?_
  exact contDiff_snd.comp (contDiff_snd.comp contDiff_snd)

lemma continuous_Phi : Continuous Phi := by
  have hq : IsQuotientMap (Prod.map (id : ℝ → ℝ) q) :=
    (IsOpenQuotientMap.id.prodMap isQuotientCoveringMap_q.isOpenQuotientMap).isQuotientMap
  rw [hq.continuous_iff]
  exact continuous_q.comp contDiff_tildePhi.continuous

lemma contMDiff_Phi : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Space)) 𝓘(ℝ, Space) ∞ Phi := by
  intro ⟨t₀, y₀⟩
  rw [contMDiffAt_iff]
  refine ⟨continuous_Phi.continuousAt, ?_⟩
  let p₀ : Space := rep y₀
  let p₁ : Space := rep (Phi (t₀, y₀))
  have hq0 : q p₀ = y₀ := q_rep y₀
  have hq1 : q p₁ = Phi (t₀, y₀) := q_rep (Phi (t₀, y₀))
  have horb : q (tildePhi t₀ p₀) = q p₁ := by
    rw [hq1, ← hq0, Phi_q]
  obtain ⟨g, hg⟩ := isQuotientCoveringMap_q.apply_eq_iff_mem_orbit.mp horb.symm
  have hcd : ContDiff ℝ ∞ (fun p : ℝ × Space => g • tildePhi p.1 p.2) :=
    (contDiff_heisSmul g).comp contDiff_tildePhi
  have hopen : IsOpen ((fun p : ℝ × Space => g • tildePhi p.1 p.2) ⁻¹' box p₁) :=
    (isOpen_box p₁).preimage hcd.continuous
  have hmem : (t₀, p₀) ∈ (fun p : ℝ × Space => g • tildePhi p.1 p.2) ⁻¹' box p₁ := by
    change g • tildePhi t₀ p₀ ∈ box p₁
    dsimp at hg
    rw [hg]
    exact mem_box_self p₁
  have hev : (extChartAt 𝓘(ℝ, Space) (Phi (t₀, y₀)) ∘ Phi ∘
      (extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Space)) (t₀, y₀)).symm) =ᶠ[nhds (t₀, p₀)]
      (fun p : ℝ × Space => g • tildePhi p.1 p.2) := by
    filter_upwards [hopen.mem_nhds hmem] with p hp
    change chart p₁ (Phi (p.1, q p.2)) = g • tildePhi p.1 p.2
    rw [Phi_q, ← q_smul g (tildePhi p.1 p.2)]
    exact chart_apply_q hp
  have hext0 : (extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Space)) (t₀, y₀)) (t₀, y₀) = (t₀, p₀) := by
    change (t₀, chart p₀ y₀) = (t₀, p₀)
    rw [← hq0, chart_apply_q (mem_box_self p₀)]
  rw [hext0]
  exact (hcd.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt

lemma Phi_preserves_geodesic (γ : ℝ → M) (s t : ℝ) (hγ : GeodesicNear γ t) :
    GeodesicNear (fun r => Phi (s, γ r)) t := by
  rcases hγ with ⟨e, ⟨p₀, rfl⟩, a, v, hnear⟩
  let a' : Space := tildePhi s a
  let v' : Space := (v.1 + s * v.2.2, v.2.1, v.2.2)
  let p₁ : Space := a' + t • v'
  refine ⟨chart p₁, ⟨p₁, rfl⟩, a', v', ?_⟩
  have hcont : Continuous (fun r : ℝ => a' + r • v') :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hmem : t ∈ (fun r : ℝ => a' + r • v') ⁻¹' box p₁ := mem_box_self p₁
  have hbox : ∀ᶠ r in nhds t, a' + r • v' ∈ box p₁ :=
    ((isOpen_box p₁).preimage hcont).mem_nhds hmem
  filter_upwards [hnear, hbox] with r hr hbr
  have hγr : γ r = q (a + r • v) := by
    have h1 := (chart p₀).left_inv hr.1
    rw [hr.2] at h1
    exact h1.symm
  have hlin : tildePhi s (a + r • v) = a' + r • v' := by
    ext <;> simp [tildePhi, a', v'] <;> ring
  have hPhi : Phi (s, γ r) = q (a' + r • v') := by
    rw [hγr, Phi_q, hlin]
  refine ⟨?_, ?_⟩
  · rw [hPhi]
    exact ⟨a' + r • v', hbr, rfl⟩
  · rw [hPhi]
    exact chart_apply_q hbr

/-! ### Non-existence of an invariant metric form -/

def shearMap (n : ℤ) : Space →ₗ[ℝ] Space where
  toFun u := (u.1 + (n : ℝ) * u.2.2, u.2.1, u.2.2)
  map_add' u v := by ext <;> dsimp <;> ring
  map_smul' c u := by ext <;> dsimp <;> ring

noncomputable def shearCLM (n : ℤ) : Space →L[ℝ] Space :=
  (shearMap n).toContinuousLinearMap

lemma shearCLM_apply (n : ℤ) (u : Space) :
    shearCLM n u = (u.1 + (n : ℝ) * u.2.2, u.2.1, u.2.2) :=
  rfl

lemma Phi_int_fix (n : ℤ) : Phi ((n : ℝ), q 0) = q 0 := by
  rw [Phi_q, ← q_smul (⟨0, n, 0⟩ : Heis)]
  congr 1
  ext <;> simp [tildePhi, smul_eq, heisLin_apply, heisTrans]

lemma mfderiv_Phi_int (n : ℤ) :
    mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, Space) (fun y => Phi ((n : ℝ), y)) (q 0) = shearCLM n := by
  have hcont : ContinuousAt (fun y => Phi ((n : ℝ), y)) (q 0) :=
    (continuous_Phi.comp (continuous_const.prodMk continuous_id)).continuousAt
  have hopen : IsOpen ((shearCLM n) ⁻¹' box 0) :=
    (isOpen_box 0).preimage (shearCLM n).continuous
  have hmem : (0 : Space) ∈ (shearCLM n) ⁻¹' box 0 := by
    change shearCLM n 0 ∈ box 0
    rw [map_zero]
    exact mem_box_self 0
  have hev : writtenInExtChartAt 𝓘(ℝ, Space) 𝓘(ℝ, Space) (q 0) (fun y => Phi ((n : ℝ), y))
      =ᶠ[nhds (0 : Space)] (shearCLM n) := by
    filter_upwards [hopen.mem_nhds hmem] with u hu
    change chart (rep (Phi ((n : ℝ), q 0))) (Phi ((n : ℝ), (chart (rep (q 0))).symm u)) =
      shearCLM n u
    rw [Phi_int_fix n, rep_q_zero, chart_symm_apply, Phi_q, ← q_smul (⟨0, n, 0⟩ : Heis)]
    have hEq : (⟨0, n, 0⟩ : Heis) • tildePhi (n : ℝ) u = shearCLM n u := by
      ext <;> simp [tildePhi, smul_eq, heisLin_apply, heisTrans, shearCLM_apply]
    rw [hEq]
    exact chart_apply_q hu
  have hext0 : extChartAt 𝓘(ℝ, Space) (q 0) (q 0) = (0 : Space) := by
    change chart (rep (q 0)) (q 0) = 0
    rw [rep_q_zero]
    exact chart_apply_q (mem_box_self 0)
  have hfderiv : HasFDerivAt
      (writtenInExtChartAt 𝓘(ℝ, Space) 𝓘(ℝ, Space) (q 0) (fun y => Phi ((n : ℝ), y)))
      (shearCLM n) (extChartAt 𝓘(ℝ, Space) (q 0) (q 0)) := by
    rw [hext0]
    exact (shearCLM n).hasFDerivAt.congr_of_eventuallyEq hev
  have hmf : HasMFDerivAt 𝓘(ℝ, Space) 𝓘(ℝ, Space) (fun y => Phi ((n : ℝ), y)) (q 0)
      (shearCLM n) :=
    ⟨hcont, hfderiv.hasFDerivWithinAt⟩
  exact hmf.mfderiv

lemma not_hasInvariantMetricForms_Phi : ¬ HasInvariantMetricForms Phi := by
  rintro ⟨B, hsymm, hnondeg, hinv⟩
  let B0 : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Space) (q 0)) := B (q 0)
  have hB0_inv : ∀ (n : ℤ) (u v : TangentSpace 𝓘(ℝ, Space) (q 0)),
      B0 (shearCLM n u) (shearCLM n v) = B0 u v := by
    intro n u v
    have h := hinv (n : ℝ) (q 0) u v
    rw [mfderiv_Phi_int n] at h
    have hfix : Phi ((n : ℝ), q 0) = q 0 := Phi_int_fix n
    rw [hfix] at h
    exact h
  let e1 : TangentSpace 𝓘(ℝ, Space) (q 0) := ((1, 0, 0) : Space)
  let e2 : TangentSpace 𝓘(ℝ, Space) (q 0) := ((0, 1, 0) : Space)
  let e3 : TangentSpace 𝓘(ℝ, Space) (q 0) := ((0, 0, 1) : Space)
  have hs1 : ∀ n : ℤ, (shearCLM n e1 : TangentSpace 𝓘(ℝ, Space) (q 0)) = e1 := fun n => by
    ext <;> simp [shearCLM_apply, e1]
  have hs2 : ∀ n : ℤ, (shearCLM n e2 : TangentSpace 𝓘(ℝ, Space) (q 0)) = e2 := fun n => by
    ext <;> simp [shearCLM_apply, e2]
  have hs3 : ∀ n : ℤ, (shearCLM n e3 : TangentSpace 𝓘(ℝ, Space) (q 0)) = e3 + (n : ℝ) • e1 :=
    fun n => by
      change (0 + (n : ℝ) * 1, (0 : ℝ), (1 : ℝ)) =
        ((0 : ℝ) + (n : ℝ) * 1, (0 : ℝ) + (n : ℝ) * 0, (1 : ℝ) + (n : ℝ) * 0)
      ext <;> ring
  have h13_pos : B0 (e3 + e1) (e3 + e1) = B0 e3 e3 := by
    have h := hB0_inv 1 e3 e3
    simpa [hs3 1] using h
  have h13_neg : B0 (e3 + (-1 : ℝ) • e1) (e3 + (-1 : ℝ) • e1) = B0 e3 e3 := by
    have h := hB0_inv (-1) e3 e3
    simpa [hs3 (-1)] using h
  have hsymm0 : ∀ u v : TangentSpace 𝓘(ℝ, Space) (q 0), B0 u v = B0 v u :=
    fun u v => hsymm (q 0) u v
  have hpos_exp : 2 * B0 e1 e3 + B0 e1 e1 = 0 := by
    have h := h13_pos
    simp only [map_add, LinearMap.add_apply, hsymm0 e3 e1] at h
    linarith
  have hneg_exp : -2 * B0 e1 e3 + B0 e1 e1 = 0 := by
    have h := h13_neg
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hsymm0 e3 e1] at h
    linarith
  have hB11 : B0 e1 e1 = 0 := by linarith
  have hB13 : B0 e1 e3 = 0 := by linarith
  have hB12 : B0 e1 e2 = 0 := by
    have h := hB0_inv 1 e3 e2
    rw [hs3 1, hs2 1] at h
    simp only [Int.cast_one, one_smul, map_add, LinearMap.add_apply] at h
    linarith
  have hzero : ∀ v : TangentSpace 𝓘(ℝ, Space) (q 0), B0 e1 v = 0 := by
    intro v
    have hv : v = (v : Space).1 • e1 + (v : Space).2.1 • e2 + (v : Space).2.2 • e3 := by
      change (v : Space) =
        ((v : Space).1 * 1 + (v : Space).2.1 * 0 + (v : Space).2.2 * 0,
         (v : Space).1 * 0 + (v : Space).2.1 * 1 + (v : Space).2.2 * 0,
         (v : Space).1 * 0 + (v : Space).2.1 * 0 + (v : Space).2.2 * 1)
      refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
    rw [hv]
    simp only [map_add, map_smul, smul_eq_mul, hB11, hB12, hB13, mul_zero, add_zero]
  have he1 : e1 = 0 := hnondeg (q 0) e1 hzero
  have : (1 : ℝ) = 0 := congrArg Prod.fst he1
  norm_num at this

end OMA.P_mo_488481

theorem OMA.solution : type_of% @OMA.S_mo_488481.main := by
  refine ⟨OMA.P_mo_488481.M, inferInstance, inferInstance, OMA.P_mo_488481.q 0,
    OMA.P_mo_488481.Phi, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, OMA.P_mo_488481.infinite_fundamentalGroup,
    OMA.P_mo_488481.hasFlatLorentzAtlas_M, OMA.P_mo_488481.contMDiff_Phi,
    OMA.P_mo_488481.Phi_zero, OMA.P_mo_488481.Phi_add,
    OMA.P_mo_488481.Phi_preserves_geodesic, OMA.P_mo_488481.not_hasInvariantMetricForms_Phi⟩
