import OMAStatements.S_mo_324080

namespace Mo324080

/-- The 3-pronged star in ℝ³: union of the three unit segments along the coordinate axes. -/
structure Star where
  val : Fin 3 → ℝ
  prop : ∃ i : Fin 3, 0 ≤ val i ∧ val i ≤ 1 ∧ ∀ j, j ≠ i → val j = 0

lemma star_ext {x y : Star} (h : ∀ j : Fin 3, x.val j = y.val j) : x = y := by
  cases x; cases y
  have hv : _ = _ := funext h
  subst hv
  rfl

/-- The ℓ¹ distance on Star. -/
noncomputable def starDist (x y : Star) : ℝ :=
  ∑ i : Fin 3, |x.val i - y.val i|

lemma starDist_self (x : Star) : starDist x x = 0 := by
  simp [starDist]

lemma starDist_comm (x y : Star) : starDist x y = starDist y x := by
  simp only [starDist]
  congr 1; ext i; exact abs_sub_comm _ _

lemma starDist_triangle (x y z : Star) : starDist x z ≤ starDist x y + starDist y z := by
  simp only [starDist, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_sub_le _ _ _

lemma eq_of_starDist_eq_zero {x y : Star} (h : starDist x y = 0) : x = y := by
  apply star_ext
  intro i
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ |x.val j - y.val j| :=
    fun j _ => abs_nonneg _
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h i (Finset.mem_univ i)
  exact sub_eq_zero.mp (abs_eq_zero.mp hzero)

noncomputable instance starMetricSpace : MetricSpace Star where
  dist := starDist
  dist_self := starDist_self
  dist_comm := starDist_comm
  dist_triangle := starDist_triangle
  eq_of_dist_eq_zero := eq_of_starDist_eq_zero

/-- The origin in Star. -/
def origin : Star :=
  ⟨0, ⟨0, le_refl 0, zero_le_one, fun _ _ => rfl⟩⟩

/-- The point t • e_i in Star for t ∈ [0, 1]. -/
def rayPt (i : Fin 3) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Star :=
  ⟨fun j => if j = i then t else 0, ⟨i, by simp [ht0], by simp [ht1], fun j hj => by simp [hj]⟩⟩

/-- The tip e_i of branch i. -/
def tip (i : Fin 3) : Star :=
  rayPt i 1 zero_le_one (le_refl 1)

lemma star_eq_rayPt (x : Star) :
    ∃ (i : Fin 3) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1), x = rayPt i t ht0 ht1 := by
  rcases x with ⟨f, i, h0, h1, hother⟩
  refine ⟨i, f i, h0, h1, ?_⟩
  apply star_ext
  intro j
  by_cases hj : j = i
  · subst hj; simp [rayPt]
  · simp [rayPt, hj, hother j hj]

lemma dist_rayPt_same (i : Fin 3) (t s : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    dist (rayPt i t ht0 ht1) (rayPt i s hs0 hs1) = |t - s| := by
  change ∑ j : Fin 3, |(if j = i then t else 0) - (if j = i then s else 0)| = |t - s|
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma dist_rayPt_ne {i k : Fin 3} (hik : i ≠ k) (t s : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    dist (rayPt i t ht0 ht1) (rayPt k s hs0 hs1) = t + s := by
  change ∑ j : Fin 3, |(if j = i then t else 0) - (if j = k then s else 0)| = t + s
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩)]
  have hrest : ∑ j ∈ (Finset.univ.erase i).erase k,
      |(if j = i then t else 0) - (if j = k then s else 0)| = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    simp [hji, hjk]
  rw [hrest, add_zero]
  simp [hik, hik.symm, abs_of_nonneg ht0, abs_of_nonneg hs0]

lemma dist_rayPt_origin (i : Fin 3) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dist (rayPt i t ht0 ht1) origin = t := by
  have h : origin = rayPt i 0 (le_refl 0) zero_le_one := by
    apply star_ext; intro j; simp [origin, rayPt]
  rw [h, dist_rayPt_same]
  simp [abs_of_nonneg ht0]

lemma dist_tip_tip {i k : Fin 3} (hik : i ≠ k) : dist (tip i) (tip k) = 2 := by
  unfold tip
  rw [dist_rayPt_ne hik]
  norm_num

lemma eq_tip_of_dist_eq_two {x y : Star} (h : dist x y = 2) : ∃ i : Fin 3, x = tip i := by
  rcases star_eq_rayPt x with ⟨i, t, ht0, ht1, rfl⟩
  rcases star_eq_rayPt y with ⟨k, s, hs0, hs1, rfl⟩
  by_cases hik : i = k
  · subst hik
    rw [dist_rayPt_same] at h
    have : |t - s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · rw [dist_rayPt_ne hik] at h
    have ht : t = 1 := by linarith
    refine ⟨i, ?_⟩
    subst ht
    rfl

lemma tip_injective : Function.Injective tip := by
  intro i k h
  by_contra hik
  have h0 : dist (tip i) (tip k) = 0 := by rw [h, dist_self]
  rw [dist_tip_tip hik] at h0
  norm_num at h0

lemma star_compact : CompactSpace Star := by
  rw [← isCompact_univ_iff]
  have huniv : (Set.univ : Set Star) =
      ⋃ i : Fin 3, (fun t : Set.Icc (0 : ℝ) 1 => rayPt i t.1 t.2.1 t.2.2) '' Set.univ := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_image, true_and, true_iff]
    rcases star_eq_rayPt x with ⟨i, t, ht0, ht1, rfl⟩
    exact ⟨i, ⟨t, ht0, ht1⟩, rfl⟩
  rw [huniv]
  refine isCompact_iUnion fun i => ?_
  refine isCompact_univ.image ?_
  rw [Metric.continuous_iff]
  intro a ε hε
  refine ⟨ε, hε, fun b hab => ?_⟩
  rw [dist_rayPt_same]
  exact hab

lemma star_pathConnected : PathConnectedSpace Star := by
  refine ⟨⟨origin⟩, fun x y => ?_⟩
  have hto : ∀ z : Star, Joined origin z := by
    intro z
    rcases star_eq_rayPt z with ⟨i, t, ht0, ht1, rfl⟩
    refine ⟨⟨⟨fun u => rayPt i (u.1 * t) (mul_nonneg u.2.1 ht0)
      (by nlinarith [u.2.2]), ?_⟩, ?_, ?_⟩⟩
    · rw [Metric.continuous_iff]
      intro a ε hε
      refine ⟨ε, hε, fun b hab => ?_⟩
      rw [dist_rayPt_same]
      have hmul : |b.1 * t - a.1 * t| = |b.1 - a.1| * t := by
        rw [← sub_mul, abs_mul, abs_of_nonneg ht0]
      rw [hmul]
      have hba : |b.1 - a.1| < ε := hab
      nlinarith [abs_nonneg (b.1 - a.1)]
    · apply star_ext; intro j; simp [origin, rayPt]
    · apply star_ext; intro j; simp [rayPt]
  exact (hto x).symm.trans (hto y)

/-- Action of a permutation σ ∈ S₃ on Star. -/
def permAct (σ : Equiv.Perm (Fin 3)) (x : Star) : Star :=
  ⟨fun j => x.val (σ.symm j), by
    rcases x.prop with ⟨i, h0, h1, hother⟩
    refine ⟨σ i, ?_, ?_, fun j hj => ?_⟩
    · simpa using h0
    · simpa using h1
    · apply hother
      intro heq
      apply hj
      have := congrArg σ heq
      simpa using this⟩

lemma permAct_isometry (σ : Equiv.Perm (Fin 3)) : Isometry (permAct σ) := by
  rw [isometry_iff_dist_eq]
  intro x y
  change ∑ j : Fin 3, |x.val (σ.symm j) - y.val (σ.symm j)| = ∑ j : Fin 3, |x.val j - y.val j|
  exact Equiv.sum_comp σ.symm (fun j => |x.val j - y.val j|)

def permIso (σ : Equiv.Perm (Fin 3)) : Star ≃ᵢ Star where
  toFun := permAct σ
  invFun := permAct σ.symm
  left_inv x := by apply star_ext; intro j; simp [permAct]
  right_inv x := by apply star_ext; intro j; simp [permAct]
  isometry_toFun := permAct_isometry σ

lemma permIso_tip (σ : Equiv.Perm (Fin 3)) (i : Fin 3) : permIso σ (tip i) = tip (σ i) := by
  apply star_ext
  intro j
  change (if σ.symm j = i then (1 : ℝ) else 0) = if j = σ i then 1 else 0
  by_cases h : j = σ i
  · subst h; simp
  · have h' : σ.symm j ≠ i := fun heq => h (by rw [← heq]; simp)
    simp [h, h']

lemma iso_preserves_tips (f : Star ≃ᵢ Star) (i : Fin 3) : ∃ k : Fin 3, f (tip i) = tip k := by
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, i ≠ j := by
    fin_cases i
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  have h2 : dist (f (tip i)) (f (tip j)) = 2 := by
    rw [f.dist_eq, dist_tip_tip hj]
  exact eq_tip_of_dist_eq_two h2

lemma iso_fix_origin (f : Star ≃ᵢ Star) : f origin = origin := by
  rcases star_eq_rayPt (f origin) with ⟨i, t, ht0, ht1, hfo⟩
  obtain ⟨k, hki⟩ : ∃ k : Fin 3, k ≠ i := by
    fin_cases i
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  obtain ⟨j, hj⟩ := iso_preserves_tips f.symm k
  have hfk : f (tip j) = tip k := by
    rw [← hj, f.apply_symm_apply]
  have hd : dist (f origin) (tip k) = 1 := by
    rw [← hfk, f.dist_eq, dist_comm, tip, dist_rayPt_origin]
  rw [hfo, tip, dist_rayPt_ne hki.symm] at hd
  have ht : t = 0 := by linarith
  rw [hfo]
  subst ht
  apply star_ext; intro m; simp [origin, rayPt]

lemma iso_eq_permIso (f : Star ≃ᵢ Star) (σ : Equiv.Perm (Fin 3))
    (htips : ∀ i : Fin 3, f (tip i) = tip (σ i)) : f = permIso σ := by
  ext x
  rcases star_eq_rayPt x with ⟨i, t, ht0, ht1, rfl⟩
  have hfx_orig : dist (f (rayPt i t ht0 ht1)) origin = t := by
    rw [← iso_fix_origin f, f.dist_eq, dist_rayPt_origin]
  have hfx_tip : dist (f (rayPt i t ht0 ht1)) (tip (σ i)) = 1 - t := by
    rw [← htips i, f.dist_eq, tip, dist_rayPt_same]
    rw [abs_of_nonpos (by linarith)]
    linarith
  rcases star_eq_rayPt (f (rayPt i t ht0 ht1)) with ⟨k, s, hs0, hs1, hfx⟩
  rw [hfx, dist_rayPt_origin] at hfx_orig
  subst hfx_orig
  have htarget : permIso σ (rayPt i s hs0 hs1) = rayPt (σ i) s hs0 hs1 := by
    apply star_ext
    intro j
    change (if σ.symm j = i then s else 0) = if j = σ i then s else 0
    by_cases h : j = σ i
    · subst h; simp
    · have h' : σ.symm j ≠ i := fun heq => h (by rw [← heq]; simp)
      simp [h, h']
  rw [htarget]
  by_cases hk : k = σ i
  · subst hk; exact hfx
  · rw [hfx, tip, dist_rayPt_ne hk] at hfx_tip
    have hs0' : s = 0 := by linarith
    rw [hfx]
    subst hs0'
    apply star_ext; intro m; simp [rayPt]

noncomputable def permIsoEquiv : Equiv.Perm (Fin 3) ≃* (Star ≃ᵢ Star) where
  toFun := permIso
  invFun f :=
    Equiv.ofBijective (fun i => Classical.choose (iso_preserves_tips f i)) (by
      refine (Finite.injective_iff_bijective).mp ?_
      intro i j hij
      dsimp at hij
      have hi := Classical.choose_spec (iso_preserves_tips f i)
      have hj := Classical.choose_spec (iso_preserves_tips f j)
      rw [hij] at hi
      have heq : f (tip i) = f (tip j) := hi.trans hj.symm
      exact tip_injective (f.injective heq))
  left_inv σ := by
    ext i
    dsimp
    have hspec := Classical.choose_spec (iso_preserves_tips (permIso σ) i)
    have h1 := permIso_tip σ i
    exact congrArg Fin.val (tip_injective (hspec.symm.trans h1))
  right_inv f := by
    symm
    apply iso_eq_permIso
    intro i
    exact Classical.choose_spec (iso_preserves_tips f i)
  map_mul' σ τ := by
    ext x
    apply star_ext
    intro j
    rfl

end Mo324080

theorem OMA.solution : type_of% @OMA.S_mo_324080.main := by
  exact ⟨Mo324080.Star, Mo324080.starMetricSpace, Mo324080.star_compact,
    Mo324080.star_pathConnected, ⟨Mo324080.permIsoEquiv.symm⟩⟩
