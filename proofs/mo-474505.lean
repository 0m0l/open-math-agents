import OMAStatements.S_mo_474505

open OMA.S_mo_474505

namespace OMA.P_mo_474505

open Filter Topology

abbrev D : Type := DihedralGroup 0

lemma D_fg : Group.FG D := by
  let S : Finset D := {DihedralGroup.r 1, DihedralGroup.sr 0}
  refine ⟨S, ?_⟩
  rw [eq_top_iff]
  intro x _
  have hr1 : DihedralGroup.r (1 : ZMod 0) ∈ Subgroup.closure (S : Set D) :=
    Subgroup.subset_closure (by simp [S])
  have hsr0 : DihedralGroup.sr (0 : ZMod 0) ∈ Subgroup.closure (S : Set D) :=
    Subgroup.subset_closure (by simp [S])
  have hr : ∀ k : ZMod 0, DihedralGroup.r k ∈ Subgroup.closure (S : Set D) := by
    intro k
    have hk : (DihedralGroup.r (1 : ZMod 0)) ^ (show ℤ from k) = DihedralGroup.r k := by
      rw [DihedralGroup.r_one_zpow]; rfl
    rw [← hk]
    exact zpow_mem hr1 (show ℤ from k)
  cases x with
  | r i => exact hr i
  | sr i =>
    have hmul : DihedralGroup.sr (0 : ZMod 0) * DihedralGroup.r i = DihedralGroup.sr i := by simp
    rw [← hmul]
    exact mul_mem hsr0 (hr i)

def qD : D → ℝ
  | .r i => (show ℤ from i)
  | .sr i => (show ℤ from i)

lemma qD_r (i : ℤ) : qD (DihedralGroup.r i) = (i : ℝ) := rfl
lemma qD_sr (i : ℤ) : qD (DihedralGroup.sr i) = (i : ℝ) := rfl

lemma qD_coarse : IsCoarse qD := by
  intro s
  cases s with
  | r i =>
    let i' : ℤ := i
    refine ⟨|(i' : ℝ)|, fun x => ?_⟩
    cases x with
    | r j =>
      let j' : ℤ := j
      have h : qD (DihedralGroup.r i * DihedralGroup.r j) - qD (DihedralGroup.r j) = (i' : ℝ) := by
        change ((i' + j' : ℤ) : ℝ) - (j' : ℝ) = (i' : ℝ); push_cast; ring
      rw [h]
    | sr j =>
      let j' : ℤ := j
      have h : qD (DihedralGroup.r i * DihedralGroup.sr j) - qD (DihedralGroup.sr j) = -(i' : ℝ) := by
        change ((j' - i' : ℤ) : ℝ) - (j' : ℝ) = -(i' : ℝ); push_cast; ring
      rw [h, abs_neg]
  | sr i =>
    let i' : ℤ := i
    refine ⟨|(i' : ℝ)|, fun x => ?_⟩
    cases x with
    | r j =>
      let j' : ℤ := j
      have h : qD (DihedralGroup.sr i * DihedralGroup.r j) - qD (DihedralGroup.r j) = (i' : ℝ) := by
        change ((i' + j' : ℤ) : ℝ) - (j' : ℝ) = (i' : ℝ); push_cast; ring
      rw [h]
    | sr j =>
      let j' : ℤ := j
      have h : qD (DihedralGroup.sr i * DihedralGroup.sr j) - qD (DihedralGroup.sr j) = -(i' : ℝ) := by
        change ((j' - i' : ℤ) : ℝ) - (j' : ℝ) = -(i' : ℝ); push_cast; ring
      rw [h, abs_neg]

lemma qD_cocoarse : IsCoCoarselyContinuous qD := by
  refine ⟨1, fun r hr => ?_⟩
  let M : ℤ := ⌈r⌉ + 1
  refine ⟨(Finset.Icc (-M) M).image (fun k : ℤ => DihedralGroup.r (k : ZMod 0)), ?_⟩
  intro x y hy
  let d : ℤ := ⌊y - qD x⌋
  have hle : (d : ℝ) ≤ y - qD x := Int.floor_le _
  have hlt : y - qD x < (d : ℝ) + 1 := Int.lt_floor_add_one _
  have habs_y : |y - qD x| < r := hy
  have hcr : r ≤ (⌈r⌉ : ℝ) := Int.le_ceil r
  have hd_upper : d ≤ M := by
    have : (d : ℝ) < (M : ℝ) := by
      have : (M : ℝ) = (⌈r⌉ : ℝ) + 1 := by simp [M]
      linarith [(abs_lt.mp habs_y).2]
    exact_mod_cast this.le
  have hd_lower : -M ≤ d := by
    have : (-M : ℝ) < (d : ℝ) := by
      have : (-M : ℝ) = -(⌈r⌉ : ℝ) - 1 := by simp [M]; ring
      linarith [(abs_lt.mp habs_y).1]
    exact_mod_cast this.le
  have hdist : |(qD x + (d : ℝ)) - y| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  cases x with
  | r j =>
    let j' : ℤ := j
    refine ⟨DihedralGroup.r (d : ZMod 0), ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd_lower, hd_upper⟩, rfl⟩
    · have hq : qD (DihedralGroup.r (d : ZMod 0) * DihedralGroup.r j) = qD (DihedralGroup.r j) + (d : ℝ) := by
        change ((d + j' : ℤ) : ℝ) = (j' : ℝ) + (d : ℝ)
        push_cast; ring
      rw [hq]; exact hdist
  | sr j =>
    let j' : ℤ := j
    refine ⟨DihedralGroup.r ((-d : ℤ) : ZMod 0), ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨-d, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
    · have hq : qD (DihedralGroup.r ((-d : ℤ) : ZMod 0) * DihedralGroup.sr j) = qD (DihedralGroup.sr j) + (d : ℝ) := by
        change ((j' - (-d) : ℤ) : ℝ) = (j' : ℝ) + (d : ℝ)
        push_cast; ring
      rw [hq]; exact hdist

lemma qD_cqm : IsCoarseQuotientMap qD := ⟨qD_coarse, qD_cocoarse⟩

lemma abs_sum_Icc_shift_sub_le (g : ℤ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hg : ∀ j : ℤ, |g j| ≤ B) (k : ℤ) (N : ℕ) :
    |(∑ j ∈ Finset.Icc (-(N : ℤ)) N, g (j + k)) - ∑ j ∈ Finset.Icc (-(N : ℤ)) N, g j| ≤
      2 * (k.natAbs : ℝ) * B := by
  let I : Finset ℤ := Finset.Icc (-(N : ℤ)) N
  let J : Finset ℤ := Finset.Icc (-(N : ℤ) + k) (N + k)
  have hshift : ∑ j ∈ I, g (j + k) = ∑ j ∈ J, g j := by
    refine Finset.sum_bij (fun j _ => j + k) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [I, J, Finset.mem_Icc] at hj ⊢
      omega
    · intro a _ b _ h; omega
    · intro b hb
      refine ⟨b - k, ?_, by omega⟩
      simp only [I, J, Finset.mem_Icc] at hb ⊢
      omega
    · intro _ _; rfl
  rw [hshift]
  have hdecomp1 : ∑ j ∈ J, g j = (∑ j ∈ J \ I, g j) + ∑ j ∈ J ∩ I, g j := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter J I)]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hdecomp2 : ∑ j ∈ I, g j = (∑ j ∈ I \ J, g j) + ∑ j ∈ J ∩ I, g j := by
    rw [Finset.inter_comm J I, ← Finset.sum_union (Finset.disjoint_sdiff_inter I J)]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  rw [hdecomp1, hdecomp2, add_sub_add_right_eq_sub]
  have hcard1 : (J \ I).card ≤ k.natAbs := by
    by_cases hk : 0 ≤ k
    · have hsub : J \ I ⊆ Finset.Ioc (N : ℤ) (N + k) := by
        intro x hx
        simp only [I, J, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc] at hx ⊢
        omega
      calc (J \ I).card ≤ (Finset.Ioc (N : ℤ) (N + k)).card := Finset.card_le_card hsub
        _ = k.natAbs := by rw [Int.card_Ioc]; omega
    · have hsub : J \ I ⊆ Finset.Ico (-(N : ℤ) + k) (-(N : ℤ)) := by
        intro x hx
        simp only [I, J, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ico] at hx ⊢
        omega
      calc (J \ I).card ≤ (Finset.Ico (-(N : ℤ) + k) (-(N : ℤ))).card := Finset.card_le_card hsub
        _ = k.natAbs := by rw [Int.card_Ico]; omega
  have hcard2 : (I \ J).card ≤ k.natAbs := by
    by_cases hk : 0 ≤ k
    · have hsub : I \ J ⊆ Finset.Ico (-(N : ℤ)) (-(N : ℤ) + k) := by
        intro x hx
        simp only [I, J, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ico] at hx ⊢
        omega
      calc (I \ J).card ≤ (Finset.Ico (-(N : ℤ)) (-(N : ℤ) + k)).card := Finset.card_le_card hsub
        _ = k.natAbs := by rw [Int.card_Ico]; omega
    · have hsub : I \ J ⊆ Finset.Ioc ((N : ℤ) + k) N := by
        intro x hx
        simp only [I, J, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc] at hx ⊢
        omega
      calc (I \ J).card ≤ (Finset.Ioc ((N : ℤ) + k) N).card := Finset.card_le_card hsub
        _ = k.natAbs := by rw [Int.card_Ioc]; omega
  have hsum1 : |∑ j ∈ J \ I, g j| ≤ (k.natAbs : ℝ) * B := by
    calc |∑ j ∈ J \ I, g j|
        ≤ ∑ j ∈ J \ I, |g j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ J \ I, B := Finset.sum_le_sum fun j _ => hg j
      _ = ((J \ I).card : ℝ) * B := by simp
      _ ≤ (k.natAbs : ℝ) * B := by gcongr
  have hsum2 : |∑ j ∈ I \ J, g j| ≤ (k.natAbs : ℝ) * B := by
    calc |∑ j ∈ I \ J, g j|
        ≤ ∑ j ∈ I \ J, |g j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ I \ J, B := Finset.sum_le_sum fun j _ => hg j
      _ = ((I \ J).card : ℝ) * B := by simp
      _ ≤ (k.natAbs : ℝ) * B := by gcongr
  calc |(∑ j ∈ J \ I, g j) - ∑ j ∈ I \ J, g j|
      ≤ |∑ j ∈ J \ I, g j| + |∑ j ∈ I \ J, g j| := abs_sub _ _
    _ ≤ (k.natAbs : ℝ) * B + (k.natAbs : ℝ) * B := add_le_add hsum1 hsum2
    _ = 2 * (k.natAbs : ℝ) * B := by ring

lemma apply_abs_le_norm (f : Linf D) (x : D) : |f x| ≤ ‖f‖ := by
  have h := lp.norm_apply_le_norm ENNReal.top_ne_zero f x
  simpa [Real.norm_eq_abs] using h

lemma mean_abs_le_norm {ν : Linf D → ℝ} (hν : ν ∈ invariantMeans D) (f : Linf D) :
    |ν f| ≤ ‖f‖ := by
  obtain ⟨hadd, hsmul, hpos, hone, _⟩ := hν
  have hneg : ∀ g : Linf D, ν (-g) = -ν g := fun g => by
    have := hsmul (-1) g; simpa using this
  have hsub : ∀ g h : Linf D, ν (g - h) = ν g - ν h := fun g h => by
    rw [sub_eq_add_neg, hadd, hneg, sub_eq_add_neg]
  have h1 : 0 ≤ ν (‖f‖ • (1 : Linf D) - f) := hpos _ fun x => by
    have hx := (abs_le.mp (apply_abs_le_norm f x)).2
    change 0 ≤ ‖f‖ * (1 : ℝ) - f x
    linarith
  have h2 : 0 ≤ ν (f + ‖f‖ • (1 : Linf D)) := hpos _ fun x => by
    have hx := (abs_le.mp (apply_abs_le_norm f x)).1
    change 0 ≤ f x + ‖f‖ * (1 : ℝ)
    linarith
  rw [hsub, hsmul, hone, mul_one] at h1
  rw [hadd, hsmul, hone, mul_one] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma invariantMeans_isCompact : IsCompact (invariantMeans D) := by
  let K : Set (Linf D → ℝ) := Set.pi Set.univ fun f : Linf D => Set.Icc (-‖f‖) ‖f‖
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : invariantMeans D ⊆ K := fun ν hν f _ => abs_le.mp (mean_abs_le_norm hν f)
  have hclosed : IsClosed (invariantMeans D) := by
    have h1 : IsClosed {ν : Linf D → ℝ | ∀ f g : Linf D, ν (f + g) = ν f + ν g} := by
      simp_rw [Set.setOf_forall]
      exact isClosed_iInter fun f => isClosed_iInter fun g =>
        isClosed_eq (continuous_apply (f + g)) ((continuous_apply f).add (continuous_apply g))
    have h2 : IsClosed {ν : Linf D → ℝ | ∀ (c : ℝ) (f : Linf D), ν (c • f) = c * ν f} := by
      simp_rw [Set.setOf_forall]
      exact isClosed_iInter fun c => isClosed_iInter fun f =>
        isClosed_eq (continuous_apply (c • f)) (continuous_const.mul (continuous_apply f))
    have h3 : IsClosed {ν : Linf D → ℝ | ∀ f : Linf D, (∀ x, 0 ≤ f x) → 0 ≤ ν f} := by
      simp_rw [Set.setOf_forall]
      exact isClosed_iInter fun f => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_apply f)
    have h4 : IsClosed {ν : Linf D → ℝ | ν 1 = 1} :=
      isClosed_eq (continuous_apply 1) continuous_const
    have h5 : IsClosed {ν : Linf D → ℝ | ∀ (s : D) (f : Linf D), ν (translate s f) = ν f} := by
      simp_rw [Set.setOf_forall]
      exact isClosed_iInter fun s => isClosed_iInter fun f =>
        isClosed_eq (continuous_apply (translate s f)) (continuous_apply f)
    exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  exact hK.of_isClosed_subset hclosed hsub

noncomputable def folnerMean (N : ℕ) (f : Linf D) : ℝ :=
  ((∑ j ∈ Finset.Icc (-(N : ℤ)) N, f (DihedralGroup.r j)) +
   (∑ j ∈ Finset.Icc (-(N : ℤ)) N, f (DihedralGroup.sr j))) / (2 * (2 * (N : ℝ) + 1))

lemma card_Icc_sym (N : ℕ) :
    ((Finset.Icc (-(N : ℤ)) N).card : ℝ) = 2 * (N : ℝ) + 1 := by
  have h : (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1 := by
    rw [Int.card_Icc]; omega
  rw [h]; push_cast; ring

lemma folnerMean_abs_le_norm (N : ℕ) (f : Linf D) :
    |folnerMean N f| ≤ ‖f‖ := by
  unfold folnerMean
  have hden : (0 : ℝ) < 2 * (2 * (N : ℝ) + 1) := by positivity
  rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
  have h1 : |∑ j ∈ Finset.Icc (-(N : ℤ)) N, f (DihedralGroup.r j)| ≤ (2 * (N : ℝ) + 1) * ‖f‖ := by
    calc |∑ j ∈ Finset.Icc (-(N : ℤ)) N, f (DihedralGroup.r j)|
        ≤ ∑ j ∈ Finset.Icc (-(N : ℤ)) N, |f (DihedralGroup.r j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.Icc (-(N : ℤ)) N, ‖f‖ := Finset.sum_le_sum fun j _ => apply_abs_le_norm f _
      _ = ((Finset.Icc (-(N : ℤ)) N).card : ℝ) * ‖f‖ := by simp
      _ = (2 * (N : ℝ) + 1) * ‖f‖ := by rw [card_Icc_sym]
  have h2 : |∑ j ∈ Finset.Icc (-(N : ℤ)) N, f (DihedralGroup.sr j)| ≤ (2 * (N : ℝ) + 1) * ‖f‖ := by
    calc |∑ j ∈ Finset.Icc (-(N : ℤ)) N, f (DihedralGroup.sr j)|
        ≤ ∑ j ∈ Finset.Icc (-(N : ℤ)) N, |f (DihedralGroup.sr j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.Icc (-(N : ℤ)) N, ‖f‖ := Finset.sum_le_sum fun j _ => apply_abs_le_norm f _
      _ = ((Finset.Icc (-(N : ℤ)) N).card : ℝ) * ‖f‖ := by simp
      _ = (2 * (N : ℝ) + 1) * ‖f‖ := by rw [card_Icc_sym]
  linarith [abs_add_le (∑ j ∈ Finset.Icc (-(N : ℤ)) N, f (DihedralGroup.r j))
    (∑ j ∈ Finset.Icc (-(N : ℤ)) N, f (DihedralGroup.sr j))]

lemma folnerMean_shift_tendsto (s : D) (f : Linf D) :
    Tendsto (fun N => folnerMean N (translate s f) - folnerMean N f) atTop (𝓝 0) := by
  let k : ℤ := match s with | .r i => i | .sr i => i
  have hbound : ∀ N : ℕ, |folnerMean N (translate s f) - folnerMean N f| ≤
      (4 * (k.natAbs : ℝ) * ‖f‖) / (2 * (2 * (N : ℝ) + 1)) := by
    intro N
    unfold folnerMean
    have hden : (0 : ℝ) < 2 * (2 * (N : ℝ) + 1) := by positivity
    rw [← sub_div, abs_div, abs_of_pos hden]
    refine div_le_div_of_nonneg_right ?_ hden.le
    cases s with
    | r i =>
      let i' : ℤ := i
      have h1 : |(∑ j ∈ Finset.Icc (-(N : ℤ)) N, (OMA.S_mo_474505.translate (DihedralGroup.r i) f) (DihedralGroup.r j)) -
          ∑ j ∈ Finset.Icc (-(N : ℤ)) N, f (DihedralGroup.r j)| ≤ 2 * (i'.natAbs : ℝ) * ‖f‖ := by
        have h := abs_sum_Icc_shift_sub_le (fun j => f (DihedralGroup.r j)) ‖f‖ (norm_nonneg f)
          (fun j => apply_abs_le_norm f _) (-i') N
        have heq : ∀ j : ℤ, (OMA.S_mo_474505.translate (DihedralGroup.r i) f) (DihedralGroup.r j) =
            f (DihedralGroup.r (j + -i')) := fun j => by
          change f (DihedralGroup.r ((-i' + j : ℤ) : ZMod 0)) = f (DihedralGroup.r ((j + -i' : ℤ) : ZMod 0))
          exact congrArg (fun z : ℤ => f (DihedralGroup.r (z : ZMod 0))) (add_comm (-i') j)
        simp_rw [heq]
        simpa [Int.natAbs_neg] using h
      have h2 : |(∑ j ∈ Finset.Icc (-(N : ℤ)) N, (OMA.S_mo_474505.translate (DihedralGroup.r i) f) (DihedralGroup.sr j)) -
          ∑ j ∈ Finset.Icc (-(N : ℤ)) N, f (DihedralGroup.sr j)| ≤ 2 * (i'.natAbs : ℝ) * ‖f‖ := by
        have h := abs_sum_Icc_shift_sub_le (fun j => f (DihedralGroup.sr j)) ‖f‖ (norm_nonneg f)
          (fun j => apply_abs_le_norm f _) i' N
        have heq : ∀ j : ℤ, (OMA.S_mo_474505.translate (DihedralGroup.r i) f) (DihedralGroup.sr j) =
            f (DihedralGroup.sr (j + i')) := fun j => by
          change f (DihedralGroup.sr ((j - (-i') : ℤ) : ZMod 0)) = f (DihedralGroup.sr ((j + i' : ℤ) : ZMod 0))
          exact congrArg (fun z : ℤ => f (DihedralGroup.sr (z : ZMod 0))) (sub_neg_eq_add j i')
        simp_rw [heq]
        exact h
      calc |((∑ j ∈ Finset.Icc (-(N : ℤ)) N, (OMA.S_mo_474505.translate (DihedralGroup.r i) f) (DihedralGroup.r j)) +
              (∑ j ∈ Finset.Icc (-(N : ℤ)) N, (OMA.S_mo_474505.translate (DihedralGroup.r i) f) (DihedralGroup.sr j))) -
            ((∑ j ∈ Finset.Icc (-(N : ℤ)) N, f (DihedralGroup.r j)) +
              (∑ j ∈ Finset.Icc (-(N : ℤ)) N, f (DihedralGroup.sr j)))|
          = |((∑ j ∈ Finset.Icc (-(N : ℤ)) N, (OMA.S_mo_474505.translate (DihedralGroup.r i) f) (DihedralGroup.r j)) -
                ∑ j ∈ Finset.Icc (-(N : ℤ)) N, f (DihedralGroup.r j)) +
              ((∑ j ∈ Finset.Icc (-(N : ℤ)) N, (OMA.S_mo_474505.translate (DihedralGroup.r i) f) (DihedralGroup.sr j)) -
                ∑ j ∈ Finset.Icc (-(N : ℤ)) N, f (DihedralGroup.sr j))| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ 2 * (i'.natAbs : ℝ) * ‖f‖ + 2 * (i'.natAbs : ℝ) * ‖f‖ := add_le_add h1 h2
        _ = 4 * (k.natAbs : ℝ) * ‖f‖ := by ring
    | sr i =>
      let i' : ℤ := i
      have h1 : |(∑ j ∈ Finset.Icc (-(N : ℤ)) N, (OMA.S_mo_474505.translate (DihedralGroup.sr i) f) (DihedralGroup.r j)) -
          ∑ j ∈ Finset.Icc (-(N : ℤ)) N, f (DihedralGroup.sr j)| ≤ 2 * (i'.natAbs : ℝ) * ‖f‖ := by
        have h := abs_sum_Icc_shift_sub_le (fun j => f (DihedralGroup.sr j)) ‖f‖ (norm_nonneg f)
          (fun j => apply_abs_le_norm f _) i' N
        have heq : ∀ j : ℤ, (OMA.S_mo_474505.translate (DihedralGroup.sr i) f) (DihedralGroup.r j) =
            f (DihedralGroup.sr (j + i')) := fun j => by
          change f (DihedralGroup.sr ((i' + j : ℤ) : ZMod 0)) = f (DihedralGroup.sr ((j + i' : ℤ) : ZMod 0))
          exact congrArg (fun z : ℤ => f (DihedralGroup.sr (z : ZMod 0))) (add_comm i' j)
        simp_rw [heq]
        exact h
      have h2 : |(∑ j ∈ Finset.Icc (-(N : ℤ)) N, (OMA.S_mo_474505.translate (DihedralGroup.sr i) f) (DihedralGroup.sr j)) -
          ∑ j ∈ Finset.Icc (-(N : ℤ)) N, f (DihedralGroup.r j)| ≤ 2 * (i'.natAbs : ℝ) * ‖f‖ := by
        have h := abs_sum_Icc_shift_sub_le (fun j => f (DihedralGroup.r j)) ‖f‖ (norm_nonneg f)
          (fun j => apply_abs_le_norm f _) (-i') N
        have heq : ∀ j : ℤ, (OMA.S_mo_474505.translate (DihedralGroup.sr i) f) (DihedralGroup.sr j) =
            f (DihedralGroup.r (j + -i')) := fun j => by
          change f (DihedralGroup.r ((j - i' : ℤ) : ZMod 0)) = f (DihedralGroup.r ((j + -i' : ℤ) : ZMod 0))
          exact congrArg (fun z : ℤ => f (DihedralGroup.r (z : ZMod 0))) (sub_eq_add_neg j i')
        simp_rw [heq]
        simpa [Int.natAbs_neg] using h
      calc |((∑ j ∈ Finset.Icc (-(N : ℤ)) N, (OMA.S_mo_474505.translate (DihedralGroup.sr i) f) (DihedralGroup.r j)) +
              (∑ j ∈ Finset.Icc (-(N : ℤ)) N, (OMA.S_mo_474505.translate (DihedralGroup.sr i) f) (DihedralGroup.sr j))) -
            ((∑ j ∈ Finset.Icc (-(N : ℤ)) N, f (DihedralGroup.r j)) +
              (∑ j ∈ Finset.Icc (-(N : ℤ)) N, f (DihedralGroup.sr j)))|
          = |((∑ j ∈ Finset.Icc (-(N : ℤ)) N, (OMA.S_mo_474505.translate (DihedralGroup.sr i) f) (DihedralGroup.r j)) -
                ∑ j ∈ Finset.Icc (-(N : ℤ)) N, f (DihedralGroup.sr j)) +
              ((∑ j ∈ Finset.Icc (-(N : ℤ)) N, (OMA.S_mo_474505.translate (DihedralGroup.sr i) f) (DihedralGroup.sr j)) -
                ∑ j ∈ Finset.Icc (-(N : ℤ)) N, f (DihedralGroup.r j))| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ 2 * (i'.natAbs : ℝ) * ‖f‖ + 2 * (i'.natAbs : ℝ) * ‖f‖ := add_le_add h1 h2
        _ = 4 * (k.natAbs : ℝ) * ‖f‖ := by ring
  refine squeeze_zero_norm hbound ?_
  have ht : Tendsto (fun N : ℕ => (2 * (2 * (N : ℝ) + 1))) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num)
      (Filter.tendsto_atTop_add_const_right _ _
        (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop))
  simpa using tendsto_const_nhds.div_atTop ht

lemma invariantMeans_nonempty : (invariantMeans D).Nonempty := by
  let K : Set (Linf D → ℝ) := Set.pi Set.univ fun f : Linf D => Set.Icc (-‖f‖) ‖f‖
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hmem : ∀ᶠ N in (atTop : Filter ℕ), folnerMean N ∈ K :=
    Eventually.of_forall fun N f _ => abs_le.mp (folnerMean_abs_le_norm N f)
  obtain ⟨μ, -, hclust⟩ := hK.exists_clusterPt (f := map folnerMean atTop) (le_principal_iff.mpr hmem)
  have hmem_cl : ∀ {C : Set (Linf D → ℝ)}, IsClosed C →
      (∀ᶠ N in (atTop : Filter ℕ), folnerMean N ∈ C) → μ ∈ C := fun {C} hC hev => by
    by_contra hμ
    have hinf : Cᶜ ∩ C ∈ 𝓝 μ ⊓ map folnerMean atTop :=
      Filter.inter_mem_inf (hC.isOpen_compl.mem_nhds hμ) hev
    rw [Set.compl_inter_self] at hinf
    exact hclust.ne (Filter.empty_mem_iff_bot.mp hinf)
  refine ⟨μ, ?_, ?_, ?_, ?_, ?_⟩
  · intro f g
    have hcl : IsClosed {ν : Linf D → ℝ | ν (f + g) = ν f + ν g} :=
      isClosed_eq (continuous_apply (f + g)) ((continuous_apply f).add (continuous_apply g))
    exact hmem_cl hcl (Eventually.of_forall fun N => by
      change folnerMean N (f + g) = folnerMean N f + folnerMean N g
      unfold folnerMean
      have : ∀ x : D, (f + g) x = f x + g x := fun _ => rfl
      simp_rw [this, Finset.sum_add_distrib]; ring)
  · intro c f
    have hcl : IsClosed {ν : Linf D → ℝ | ν (c • f) = c * ν f} :=
      isClosed_eq (continuous_apply (c • f)) (continuous_const.mul (continuous_apply f))
    exact hmem_cl hcl (Eventually.of_forall fun N => by
      change folnerMean N (c • f) = c * folnerMean N f
      unfold folnerMean
      have : ∀ x : D, (c • f) x = c * f x := fun _ => rfl
      simp_rw [this, ← Finset.mul_sum]; ring)
  · intro f hf
    have hcl : IsClosed {ν : Linf D → ℝ | 0 ≤ ν f} :=
      isClosed_le continuous_const (continuous_apply f)
    exact hmem_cl hcl (Eventually.of_forall fun N => by
      change 0 ≤ folnerMean N f
      unfold folnerMean
      apply div_nonneg
      · exact add_nonneg (Finset.sum_nonneg fun _ _ => hf _) (Finset.sum_nonneg fun _ _ => hf _)
      · positivity)
  · have hcl : IsClosed {ν : Linf D → ℝ | ν 1 = 1} :=
      isClosed_eq (continuous_apply 1) continuous_const
    exact hmem_cl hcl (Eventually.of_forall fun N => by
      change folnerMean N 1 = 1
      unfold folnerMean
      have h1 : ∀ x : D, (1 : Linf D) x = 1 := fun _ => rfl
      simp_rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one, card_Icc_sym]
      have hden : (2 * (2 * (N : ℝ) + 1)) ≠ 0 := by positivity
      field_simp [hden]; ring)
  · intro s f
    have hle : |μ (translate s f) - μ f| ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      have hcl : IsClosed {ν : Linf D → ℝ | |ν (translate s f) - ν f| ≤ ε} :=
        isClosed_le (((continuous_apply (translate s f)).sub (continuous_apply f)).abs) continuous_const
      have hev : ∀ᶠ N in (atTop : Filter ℕ), |folnerMean N (translate s f) - folnerMean N f| ≤ ε := by
        have ht := folnerMean_shift_tendsto s f
        exact (ht.eventually (Metric.closedBall_mem_nhds 0 hε)).mono fun N hN => by
          simpa [Real.dist_eq] using hN
      exact hmem_cl hcl hev
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

lemma sigma_cocycle (hq : IsCoarse qD) (s t : D) :
    sigma qD hq (s * t) = sigma qD hq s + translate s (sigma qD hq t) := by
  ext x
  change qD x - qD ((s * t)⁻¹ * x) = (qD x - qD (s⁻¹ * x)) + (qD (s⁻¹ * x) - qD (t⁻¹ * (s⁻¹ * x)))
  rw [mul_inv_rev, mul_assoc]
  ring

lemma mean_sigma_eq_zero {ν : Linf D → ℝ} (hν : ν ∈ invariantMeans D) (s : D) :
    ν (sigma qD qD_coarse s) = 0 := by
  obtain ⟨hadd, -, -, -, hinv⟩ := hν
  have hmul : ∀ a b : D, ν (sigma qD qD_coarse (a * b)) =
      ν (sigma qD qD_coarse a) + ν (sigma qD qD_coarse b) := fun a b => by
    rw [sigma_cocycle qD_coarse a b, hadd, hinv]
  have hone : ν (sigma qD qD_coarse 1) = 0 := by
    have := hmul 1 1; rw [one_mul] at this; linarith
  have hsr : ∀ i : ZMod 0, ν (sigma qD qD_coarse (DihedralGroup.sr i)) = 0 := fun i => by
    have hsq : DihedralGroup.sr i * DihedralGroup.sr i = 1 := by
      rw [DihedralGroup.sr_mul_sr, sub_self, DihedralGroup.r_zero]
    have := hmul (DihedralGroup.sr i) (DihedralGroup.sr i)
    rw [hsq, hone] at this; linarith
  have hr1 : ν (sigma qD qD_coarse (DihedralGroup.r 1)) = 0 := by
    have h : DihedralGroup.sr (0 : ZMod 0) * DihedralGroup.sr 1 = DihedralGroup.r 1 := by simp
    rw [← h, hmul, hsr, hsr, add_zero]
  have hrn : ∀ n : ℕ, ν (sigma qD qD_coarse (DihedralGroup.r (n : ZMod 0))) = 0 := by
    intro n
    induction n with
    | zero => simpa [DihedralGroup.r_zero] using hone
    | succ n ih =>
      have h : DihedralGroup.r (n : ZMod 0) * DihedralGroup.r 1 = DihedralGroup.r ((n + 1 : ℕ) : ZMod 0) := by
        simp [Nat.cast_add]
      rw [← h, hmul, ih, hr1, add_zero]
  have hr : ∀ i : ZMod 0, ν (sigma qD qD_coarse (DihedralGroup.r i)) = 0 := by
    intro i
    cases (show ℤ from i) with
    | ofNat n => exact hrn n
    | negSucc n =>
      have h : DihedralGroup.r (Int.negSucc n : ZMod 0) * DihedralGroup.r ((n + 1 : ℕ) : ZMod 0) = 1 := by
        change DihedralGroup.r ((Int.negSucc n + ((n + 1 : ℕ) : ℤ) : ℤ) : ZMod 0) = DihedralGroup.r (0 : ZMod 0)
        congr 1
        exact congrArg (fun z : ℤ => (z : ZMod 0)) (by omega : Int.negSucc n + ((n + 1 : ℕ) : ℤ) = 0)
      have := hmul (DihedralGroup.r (Int.negSucc n : ZMod 0)) (DihedralGroup.r ((n + 1 : ℕ) : ZMod 0))
      rw [h, hone, hrn] at this
      linarith
  cases s with
  | r i => exact hr i
  | sr i => exact hsr i

end OMA.P_mo_474505

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474505.main) := by
  intro h
  haveI : Group.FG OMA.P_mo_474505.D := OMA.P_mo_474505.D_fg
  obtain ⟨ν, hν⟩ := OMA.P_mo_474505.invariantMeans_isCompact.extremePoints_nonempty
    OMA.P_mo_474505.invariantMeans_nonempty
  obtain ⟨_, s, hs⟩ := h OMA.P_mo_474505.D OMA.P_mo_474505.qD OMA.P_mo_474505.qD_cqm ν hν
  exact hs (OMA.P_mo_474505.mean_sigma_eq_zero hν.1 s)
