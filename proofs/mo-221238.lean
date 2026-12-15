import OMAStatements.S_mo_221238

open OMA.S_mo_221238 Set
open scoped BigOperators

private lemma cbcompact (m : ℕ) : IsCompact (closedBox m) := by
  have h : closedBox m = Set.pi Set.univ (fun _ : Fin m => Icc (-2 : ℝ) 2) := by
    ext x; simp [closedBox, Set.mem_univ_pi, Set.mem_Icc, Pi.le_def, forall_and]
  rw [h]
  exact isCompact_univ_pi fun _ => isCompact_Icc

private lemma cbclosure (m : ℕ) : closure (openBox m) = closedBox m := by
  have h : openBox m = Set.pi Set.univ (fun _ : Fin m => Ioo (-2 : ℝ) 2) := by
    ext x; simp [openBox]
  have h' : closedBox m = Set.pi Set.univ (fun _ : Fin m => Icc (-2 : ℝ) 2) := by
    ext x; simp [closedBox, Set.mem_univ_pi, Set.mem_Icc, Pi.le_def, forall_and]
  rw [h,h']
  rw [closure_pi_set]
  simp [closure_Ioo (by norm_num : (-2 : ℝ) ≠ 2)]

private lemma sdcont {m : ℕ} (p : Fin m → ℝ) : Continuous (fun x => sqDist x p) := by
  unfold sqDist
  fun_prop

private lemma sddiff {m : ℕ} (x p q : Fin m → ℝ) :
    sqDist x p - sqDist x q =
      2 * ∑ j, (q j - p j) * x j + (∑ j, p j ^ 2) - ∑ j, q j ^ 2 := by
  unfold sqDist
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma cellEq {m : ℕ} (p : Fin (m+1) → Fin m → ℝ) (q : Fin (m+1) → ℝ) (t : ℝ)
    (i : Fin (m+1)) :
    powerCell p q t i = {x ∈ closedBox m | ∀ k : Fin (m+1),
        2 * ∑ j : Fin m, (p k j - p i j) * x j ≤
        (∑ j : Fin m, p k j ^ 2) - (∑ j : Fin m, p i j ^ 2) +
        (t - q k)^2 - (t - q i)^2} := by
  ext x
  change (_ ∧ ∀ k, sqDist x (p i) + (t-q i)^2 ≤ sqDist x (p k) + (t-q k)^2) ↔ _
  simp only [mem_setOf_eq]
  apply and_congr_right
  intro _
  constructor <;> intro h k <;> specialize h k <;> linarith [sddiff x (p i) (p k)]

private lemma cellCompact {m : ℕ} (p : Fin (m+1) → Fin m → ℝ) (q : Fin (m+1) → ℝ)
    (t : ℝ) (i : Fin (m+1)) : IsCompact (powerCell p q t i) := by
  have h : powerCell p q t i = closedBox m ∩ ⋂ k : Fin (m+1), {x | sqDist x (p i) + (t-q i)^2 ≤ sqDist x (p k) + (t-q k)^2} := by
    ext x; simp [powerCell]
  rw [h]
  exact (cbcompact m).inter_right (isClosed_iInter fun k =>
    isClosed_le ((sdcont (p i)).add continuous_const) ((sdcont (p k)).add continuous_const))

private lemma cellConvex {m : ℕ} (p : Fin (m+1) → Fin m → ℝ) (q : Fin (m+1) → ℝ)
    (t : ℝ) (i : Fin (m+1)) : Convex ℝ (powerCell p q t i) := by
  rw [cellEq]
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · intro j
    have hxj := hx.1 j
    have hyj := hy.1 j
    change -2 ≤ a*x j+b*y j ∧ a*x j+b*y j ≤ 2
    constructor <;> nlinarith [mul_nonneg ha (sub_nonneg.mpr hxj.1),
      mul_nonneg hb (sub_nonneg.mpr hyj.1), mul_nonneg ha (sub_nonneg.mpr hxj.2),
      mul_nonneg hb (sub_nonneg.mpr hyj.2)]
  · intro k
    have hxk := hx.2 k
    have hyk := hy.2 k
    have he : (∑ j : Fin m, (p k j-p i j)*(a*x j+b*y j)) =
        a*(∑ j : Fin m, (p k j-p i j)*x j) + b*(∑ j : Fin m, (p k j-p i j)*y j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [he]
    calc
      _ = a * (2 * ∑ j, (p k j-p i j)*x j) + b * (2 * ∑ j, (p k j-p i j)*y j) := by ring
      _ ≤ _ := by
        have h := add_le_add (mul_le_mul_of_nonneg_left hxk ha) (mul_le_mul_of_nonneg_left hyk hb)
        rw [← add_mul, hab, one_mul] at h
        exact h

private lemma cellCover {m : ℕ} (p : Fin (m+1) → Fin m → ℝ) (q : Fin (m+1) → ℝ)
    (t : ℝ) (x : Fin m → ℝ) (hx : x ∈ closedBox m) : ∃ i, x ∈ powerCell p q t i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
    (fun i => sqDist x (p i) + (t-q i)^2) Finset.univ_nonempty
  exact ⟨i, hx, fun k => hi k (Finset.mem_univ k)⟩

private lemma maxExtreme {m : ℕ} {s : Set (Fin m → ℝ)} {x : Fin m → ℝ}
    (p : Fin m → ℝ) (hx : x ∈ s) (hm : ∀ y ∈ s, sqDist y p ≤ sqDist x p) :
    x ∈ s.extremePoints ℝ := by
  refine ⟨hx, ?_⟩
  intro y hy z hz hseg
  obtain ⟨a,b,ha,hb,hab,he⟩ := hseg
  by_contra hn
  have hyz : y ≠ z := by
    intro e
    subst z
    apply hn
    rw [← he, ← add_smul, hab, one_smul]
  obtain ⟨j,hj⟩ : ∃ j, y j ≠ z j := by
    by_contra! h
    exact hyz (funext h)
  have hev (k : Fin m) :
      (x k - p k)^2 = a*(y k-p k)^2+b*(z k-p k)^2-a*b*(y k-z k)^2 := by
    have hk := congrFun he k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
    rw [← hk]
    linear_combination (a*y k^2 + b*z k^2 - p k^2) * hab
  have hlt : sqDist x p < a*sqDist y p+b*sqDist z p := by
    unfold sqDist
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_lt_sum
    · intro k _
      rw [hev]
      have := mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg (y k-z k))
      linarith
    · refine ⟨j, Finset.mem_univ _, ?_⟩
      rw [hev]
      have := mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hj))
      linarith
  have h := add_le_add (mul_le_mul_of_nonneg_left (hm y hy) ha.le)
      (mul_le_mul_of_nonneg_left (hm z hz) hb.le)
  rw [← add_mul, hab, one_mul] at h
  exact (not_lt_of_ge h) hlt

private lemma minCell {m : ℕ} {p : Fin (m+1) → Fin m → ℝ} {x : Fin m → ℝ}
    {i : Fin (m+1)} (hx : x ∈ powerCell p 0 0 i) : minSqDist p x = sqDist x (p i) := by
  apply le_antisymm
  · exact Finset.inf'_le _ (Finset.mem_univ i)
  · apply Finset.le_inf'
    intro k _
    simpa using hx.2 k

private lemma lowerCase (m : ℕ) (hm : 1 ≤ m) (p : Fin (m+1) → Fin m → ℝ) :
      let M := sSup (minSqDist p '' closedBox m)
      (∃ i : Fin (m + 1), ∃ x ∈ (powerCell p 0 0 i).extremePoints ℝ, minSqDist p x = M) ∧
      0 < M ∧
      {t : ℝ | ∃ x, Feasible p 0 x t}.Nonempty ∧
      sInf {t : ℝ | ∃ x, Feasible p 0 x t} = Real.sqrt (max 0 (4 - M)) := by
  dsimp only
  have hc : Continuous (minSqDist p) := Continuous.finset_inf'_apply _ fun i _ => sdcont (p i)
  obtain ⟨x,hx,hmax⟩ := (cbcompact m).exists_isMaxOn
    ⟨fun _ => 0, fun j => by norm_num⟩ hc.continuousOn
  have hM : sSup (minSqDist p '' closedBox m) = minSqDist p x :=
    IsGreatest.csSup_eq ⟨⟨x,hx,rfl⟩, by rintro _ ⟨y,hy,rfl⟩; exact hmax hy⟩
  rw [hM]
  obtain ⟨i,hi⟩ := cellCover p 0 0 x hx
  have hE := maxExtreme (p i) hi (fun y hy => by
    rw [← minCell hy, ← minCell hi]; exact hmax hy.1)
  have hp : 0 < minSqDist p x := by
    let j : Fin m := ⟨0, by omega⟩
    obtain ⟨r,hr,hr'⟩ := (Ioo_infinite (by norm_num : (-2 : ℝ) < 2)).exists_notMem_finite
      (Set.finite_range fun k => p k j)
    apply lt_of_lt_of_le _ (hmax (show (fun _ => r) ∈ closedBox m from fun _ => ⟨hr.1.le,hr.2.le⟩))
    rw [minSqDist, Finset.lt_inf'_iff]
    intro k _
    unfold sqDist
    exact Finset.sum_pos' (fun l _ => sq_nonneg _) ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr (fun e => hr' ⟨k,e.symm⟩))⟩
  refine ⟨⟨i,x,hE,rfl⟩, hp, ?_⟩
  · let L := Real.sqrt (max 0 (4-minSqDist p x))
    have hL0 : 0 ≤ L := Real.sqrt_nonneg _
    have hLsq : L^2 = max 0 (4-minSqDist p x) := Real.sq_sqrt (le_max_left _ _)
    have hL2 : L < 2 := by
      have : max 0 (4-minSqDist p x) < 4 := max_lt (by norm_num) (by linarith)
      nlinarith
    have hfeas (t : ℝ) (ht : L < t) (ht2 : t < 2) : ∃ y, Feasible p 0 y t := by
      have ht0 := hL0.trans_lt ht
      have hstrict : 4-t^2 < minSqDist p x := by
        have := le_max_right (0 : ℝ) (4-minSqDist p x)
        nlinarith
      have hex : ∃ y ∈ openBox m, 4-t^2 < minSqDist p y := by
        by_contra! h
        have hclosed : IsClosed {y | minSqDist p y ≤ 4-t^2} := isClosed_le hc continuous_const
        have hh := closure_minimal h hclosed
        rw [cbclosure] at hh
        exact (not_le.mpr hstrict) (hh hx)
      obtain ⟨y,hy,hy'⟩ := hex
      refine ⟨y,hy,ht0,ht2,fun k => ?_⟩
      have hk : minSqDist p y ≤ sqDist y (p k) := Finset.inf'_le _ (Finset.mem_univ k)
      simp only [Pi.zero_apply, sub_zero]
      linarith
    have hn : {t : ℝ | ∃ x, Feasible p 0 x t}.Nonempty := by
      obtain ⟨t,ht,ht2⟩ := exists_between hL2
      exact ⟨t,hfeas t ht ht2⟩
    refine ⟨hn, csInf_eq_of_forall_ge_of_forall_gt_exists_lt hn ?_ ?_⟩
    · rintro t ⟨y,hy,ht,ht2,hf⟩
      have hmin : 4-t^2 ≤ minSqDist p y := by
        apply Finset.le_inf'
        intro k _
        have hk := hf k
        simp only [Pi.zero_apply, sub_zero] at hk
        linarith
      have hmy : minSqDist p y ≤ minSqDist p x := hmax (show y ∈ closedBox m from fun k => ⟨(hy k).1.le,(hy k).2.le⟩)
      apply (Real.sqrt_le_left ht.le).mpr
      exact max_le (sq_nonneg _) (by linarith)
    · intro w hw
      obtain ⟨t,ht,htw⟩ := exists_between (lt_min hw hL2)
      exact ⟨t,hfeas t ht (htw.trans_le (min_le_right _ _)),htw.trans_le (min_le_left _ _)⟩

theorem OMA.solution : type_of% @OMA.S_mo_221238.main := by
  refine ⟨?_, lowerCase, ?_, ?_⟩
  · intro m p q t
    refine ⟨cellEq p q t, fun i => ⟨cellConvex p q t i, cellCompact p q t i⟩, ?_, ?_⟩
    · ext x
      simp only [mem_iUnion]
      exact ⟨cellCover p q t x, fun ⟨i,hi⟩ => hi.1⟩
    · constructor
      · rintro ⟨x,hx,hf⟩
        obtain ⟨i,hi⟩ := cellCover p q t x hx
        obtain ⟨y,hy,hm⟩ := (cellCompact p q t i).exists_isMaxOn ⟨x,hi⟩ (sdcont (p i)).continuousOn
        exact ⟨i,y,maxExtreme (p i) hy (fun z hz => hm hz), by have h : sqDist x (p i) ≤ sqDist y (p i) := hm hi; linarith [hf i]⟩
      · rintro ⟨i,x,hx,hf⟩
        exact ⟨x,hx.1.1,fun k => hf.trans (hx.1.2 k)⟩
  · have h := (lowerCase 1 (by omega) baseSites2).2.2.2
    have hb : (4 : ℝ) ≤ sSup (minSqDist baseSites2 '' closedBox 1) := by
      obtain ⟨i,x,hx,he⟩ := (lowerCase 1 (by omega) baseSites2).1
      have hc : Continuous (minSqDist baseSites2) :=
        Continuous.finset_inf'_apply _ fun i _ => sdcont (baseSites2 i)
      apply le_trans _ (le_csSup ((cbcompact 1).image hc).bddAbove (Set.mem_image_of_mem _ (show (fun _ => -2) ∈ closedBox 1 from fun j => by norm_num [closedBox])))
      apply Finset.le_inf'
      intro k _
      fin_cases k <;> norm_num [sqDist,baseSites2,Fin.sum_univ_one]
    rw [h, max_eq_left (by linarith : 4-sSup (minSqDist baseSites2 '' closedBox 1) ≤ 0), Real.sqrt_zero]
  · constructor
    · intro x t hx hf
      have hx2 := (hf.1 0).2
      have h0 := hf.2.2.2 0
      have h1 := hf.2.2.2 1
      norm_num [sqDist, baseSites2, Fin.sum_univ_one] at h0 h1
      have ht := hf.2.1
      apply (Real.sqrt_le_left ht.le).mpr
      by_cases hh : x 0 ≤ 1
      · nlinarith
      · nlinarith
    · refine ⟨fun j => by norm_num, Real.sqrt_pos.2 (by norm_num), ?_, ?_⟩
      · rw [Real.sqrt_lt (by norm_num) (by norm_num)]
        norm_num
      · intro i
        fin_cases i <;> norm_num [sqDist,baseSites2,Fin.sum_univ_one, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
