import OMAStatements.S_mo_221238

/-!
# Proof for MO #221238

Source: https://mathoverflow.net/questions/221238
-/

open OMA.S_mo_221238 Set Finset

private lemma pos {m : ℕ} {x y : Fin m → ℝ} (h : x ≠ y) : 0 < sqDist x y := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨j,mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr hj)⟩

private lemma vertex {m : ℕ} {x p : Fin m → ℝ} {s : Set (Fin m → ℝ)}
    (hx : x ∈ s) (H : ∀ y ∈ s, sqDist y p ≤ sqDist x p) : x ∈ s.extremePoints ℝ := by
  refine ⟨hx, ?_⟩
  rintro y hy z hz ⟨a,b,ha,hb,e,rfl⟩
  by_cases h : y = z
  · rw [h, ← add_smul, e, one_smul]
  have E : a * sqDist y p + b * sqDist z p - sqDist (a • y + b • z) p =
      a*b*sqDist y z := by
    unfold sqDist
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show b = 1-a by linarith]
    ring
  have L := add_le_add (mul_le_mul_of_nonneg_left (H y hy) ha.le)
    (mul_le_mul_of_nonneg_left (H z hz) hb.le)
  rw [← add_mul,e,one_mul] at L
  exact False.elim ((mul_pos (mul_pos ha hb) (pos h)).not_ge (E ▸ sub_nonpos.mpr L))

private lemma interval {s : Set ℝ} {r : ℝ} (h : r < 2)
    (l : ∀ t ∈ s, r ≤ t) (u : Ioo r 2 ⊆ s) : s.Nonempty ∧ sInf s = r := by
  have n := Set.nonempty_Ioo.mpr h
  exact ⟨n.mono u, le_antisymm ((csInf_le_csInf ⟨r,fun t ht => l t ht⟩ n u).trans_eq
    (csInf_Ioo h)) (le_csInf (n.mono u) l)⟩

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_221238.main := by
  have B (m : ℕ) : closedBox m = Set.univ.pi (fun _ : Fin m => Icc (-2:ℝ) 2) := by
    ext; simp [closedBox,Set.pi]
  have C (m : ℕ) : IsCompact (closedBox m) := by
    rw [B]; exact isCompact_univ_pi fun _ => isCompact_Icc
  have D {m : ℕ} (p : Fin m → ℝ) : Continuous (fun x => sqDist x p) := by
    unfold sqDist; fun_prop
  have site {m : ℕ} (p : Fin (m+1) → Fin m → ℝ) (q : Fin (m+1) → ℝ) (t : ℝ)
      {x} (hx : x ∈ closedBox m) : ∃ i, x ∈ powerCell p q t i := by
    obtain ⟨i,_,h⟩ := exists_min_image Finset.univ
      (fun i => sqDist x (p i) + (t-q i)^2) univ_nonempty
    exact ⟨i,hx,fun k => h k (mem_univ _)⟩
  refine ⟨fun m p q t => ?_,fun m hm p => ?_,?_,?_,?_⟩
  · have E (i : Fin (m+1)) : powerCell p q t i =
        {x ∈ closedBox m | ∀ k, 2 * ∑ j, (p k j - p i j) * x j ≤
        (∑ j, p k j ^ 2) - (∑ j, p i j ^ 2) + (t - q k)^2 - (t - q i)^2} := by
      ext x
      refine and_congr_right fun _ => forall_congr' fun k => ?_
      have e : sqDist x (p k) - sqDist x (p i) =
          (∑ j, p k j ^ 2) - (∑ j, p i j ^ 2) - 2 * ∑ j, (p k j - p i j) * x j := by
        unfold sqDist
        rw [← sum_sub_distrib,← sum_sub_distrib,mul_sum,← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by ring
      constructor <;> intro h <;> linarith
    have K (i) : IsCompact (powerCell p q t i) := by
      apply (C m).inter_right (t := {x | ∀ k, sqDist x (p i)+(t-q i)^2 ≤ sqDist x (p k)+(t-q k)^2})
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun k => isClosed_le ((D _).add continuous_const) ((D _).add continuous_const)
    refine ⟨E,fun i => ⟨?_,K i⟩,Subset.antisymm (fun x hx => mem_iUnion.mpr (site p q t hx))
      (iUnion_subset fun i x hx => hx.1),?_,?_⟩
    · rw [E]
      rintro x ⟨hx,X⟩ y ⟨hy,Y⟩ a b ha hb e
      refine ⟨fun j => convex_Icc (-2:ℝ) 2 (hx j) (hy j) ha hb e, fun k => ?_⟩
      have L := add_le_add (mul_le_mul_of_nonneg_left (X k) ha) (mul_le_mul_of_nonneg_left (Y k) hb)
      rw [← add_mul,e,one_mul] at L
      apply le_trans (le_of_eq _) L
      simp only [mul_sum,← sum_add_distrib,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      exact sum_congr rfl fun j _ => by ring
    · rintro ⟨x,hx,h⟩
      obtain ⟨i,hi⟩ := site p q t hx
      obtain ⟨y,hy,H⟩ := (K i).exists_isMaxOn ⟨x,hi⟩ (D (p i)).continuousOn
      exact ⟨i,y,vertex hy (isMaxOn_iff.mp H),(h i).trans (add_le_add_left (H hi) _)⟩
    · rintro ⟨i,x,hx,h⟩
      exact ⟨x,hx.1.1,fun k => h.trans (hx.1.2 k)⟩
  · intro M
    have F : Continuous (minSqDist p) :=
      Continuous.finset_inf'_apply (f := fun i x => sqDist x (p i)) univ_nonempty fun i _ => D _
    obtain ⟨x,hx,H⟩ := (C m).exists_isMaxOn ⟨0,fun i => by norm_num⟩ F.continuousOn
    have e : M = minSqDist p x := IsGreatest.csSup_eq
      ⟨⟨x,hx,rfl⟩,by rintro _ ⟨y,hy,rfl⟩; exact H hy⟩
    obtain ⟨i,hi⟩ := site p 0 0 hx
    have P : 0 < M := by
      obtain ⟨r,hr,n⟩ := (Ioo_infinite (show (-2:ℝ)<2 by norm_num)).exists_notMem_finite
        (finite_range fun i => p i ⟨0,hm⟩)
      rw [e]
      apply lt_of_lt_of_le _ (H (show (fun _ => r) ∈ closedBox m from fun _ => ⟨hr.1.le,hr.2.le⟩))
      exact (lt_inf'_iff _).mpr fun k _ => pos fun a => n ⟨k,congrFun a.symm _⟩
    refine ⟨⟨i,x,vertex (p := p i) hi ?_,e.symm⟩,P,interval ?_ ?_ ?_⟩
    · intro y hy
      have A : sqDist y (p i) ≤ minSqDist p y :=
        le_inf' _ _ fun k _ => by simpa using hy.2 k
      exact A.trans ((H hy.1).trans (inf'_le (fun k => sqDist x (p k)) (mem_univ i)))
    · rw [Real.sqrt_lt' (by norm_num),max_lt_iff]; constructor <;> linarith
    · rintro t ⟨y,hy,ht,_,h⟩
      have A : 4 - t^2 ≤ minSqDist p y := le_inf' _ _ fun k _ => by
        simpa [sub_le_iff_le_add] using h k
      have L := A.trans (H (show y ∈ closedBox m from fun j => ⟨(hy j).1.le,(hy j).2.le⟩))
      exact Real.sqrt_le_iff.mpr ⟨ht.le,max_le (sq_nonneg _) (by linarith)⟩
    · intro t ht
      have u := (Real.sqrt_nonneg _).trans_lt ht.1
      have v := (le_max_right _ _).trans_lt ((Real.sqrt_lt' u).mp ht.1)
      have g : x ∈ closure (openBox m) := by
        rw [show openBox m = Set.univ.pi (fun _ : Fin m => Ioo (-2:ℝ) 2) by
          ext; simp [openBox,Set.pi],closure_pi_set]
        simpa [closure_Ioo (show (-2:ℝ) ≠ 2 by norm_num),← B] using hx
      obtain ⟨y,L,hy⟩ := mem_closure_iff.mp g _ (isOpen_lt (continuous_const (y := 4-t^2)) F)
        (show 4-t^2 < minSqDist p x by linarith)
      refine ⟨y,hy,u,ht.2,fun k => ?_⟩
      simpa [sub_le_iff_le_add] using (lt_inf'_iff (f := fun k => sqDist y (p k)) univ_nonempty |>.mp L k (mem_univ _)).le
  · apply (interval (s := {t | ∃ x, Feasible baseSites2 0 x t}) (show (0:ℝ)<2 by norm_num)
      (by rintro t ⟨_,_,h,_⟩; exact h.le) ?_).2
    rintro t ⟨u,v⟩
    refine ⟨fun _ => t^2/4-2,fun _ => ⟨by nlinarith,by nlinarith⟩,u,v,fun i => ?_⟩
    fin_cases i <;> simp [sqDist,baseSites2] <;> nlinarith [sq_nonneg (t^2)]
  · rintro x t h ⟨o,u,_,f⟩
    have a := f 0
    have b := f 1
    simp [sqDist,baseSites2] at a b
    refine Real.sqrt_le_iff.mpr ⟨u.le,?_⟩
    by_cases k : x 0 ≤ 1 <;> nlinarith [(o 0).2]
  · refine ⟨fun _ => by norm_num,Real.sqrt_pos.mpr (by norm_num),
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num),fun i => ?_⟩
    fin_cases i <;> norm_num [sqDist,baseSites2]
