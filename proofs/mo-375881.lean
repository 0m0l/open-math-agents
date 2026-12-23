import OMAStatements.S_mo_375881

open OMA.S_mo_375881 Finset Set
open scoped BigOperators

namespace SparseBall

variable {I : Type} [Fintype I]

private theorem hard_support [DecidableEq I] (S : Finset I) (y : I → ℝ) (r₂ : ℝ) :
    (∃ x : I → ℝ, (∀ i ∉ S, x i=0) ∧ sqDist x y ≤ r₂) ↔ discardedSq S y ≤ r₂ := by
  constructor
  · rintro ⟨x, hx, hd⟩
    refine le_trans ?_ hd
    apply sum_le_sum
    intro i _
    by_cases hi : i ∈ S
    · simp [hi,sq_nonneg]
    · simp [hi,hx i hi]
  · intro h
    let x : I → ℝ := fun i => if i ∈ S then y i else 0
    refine ⟨x,fun i hi => if_neg hi,?_⟩
    have heq : sqDist x y = discardedSq S y := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ S <;> simp [x,hi]
    exact heq.trans_le h

private theorem scalar_data (t y : ℝ) (ht : 0 ≤ t) :
    let z := soft t y
    |y-z| ≤ t ∧ (y-z)*z=t*|z| ∧ (z-y)^2=(min |y| t)^2 ∧ (z=0 ↔ |y|≤t) := by
  intro z
  change |y-soft t y| ≤ t ∧ (y-soft t y)*soft t y=t*|soft t y| ∧
    (soft t y-y)^2=(min |y| t)^2 ∧ (soft t y=0 ↔ |y|≤t)
  unfold soft
  by_cases hpos : t < y
  · have hy : 0 ≤ y := ht.trans hpos.le
    rw [if_pos hpos,abs_of_nonneg hy,abs_of_nonneg (sub_nonneg.2 hpos.le),min_eq_right hpos.le]
    have hsub : y-(y-t)=t := by ring
    rw [hsub,abs_of_nonneg ht]
    refine ⟨le_rfl,rfl,by ring,?_⟩
    exact ⟨fun h => by linarith,fun h => by linarith⟩
  rw [if_neg hpos]
  by_cases hneg : y < -t
  · have hy : y ≤ 0 := by linarith
    have ht' : t ≤ -y := by linarith
    have hsub : y-(y+t) = -t := by ring
    rw [if_pos hneg,abs_of_nonpos hy,abs_of_nonpos (show y+t≤0 by linarith),
      min_eq_right ht',hsub,abs_neg,abs_of_nonneg ht]
    refine ⟨le_rfl,by ring,by ring,?_⟩
    exact ⟨fun h => by linarith,fun h => by linarith⟩
  have ha : |y|≤t := abs_le.2 ⟨le_of_not_gt hneg,le_of_not_gt hpos⟩
  rw [if_neg hneg,min_eq_left ha]
  simp [ha,sq_abs]

private theorem scalar_prox (t y x : ℝ) (ht : 0 ≤ t) :
    let z := soft t y
    (z-y)^2+2*t*|z|+(x-z)^2 ≤ (x-y)^2+2*t*|x| := by
  intro z
  obtain ⟨hd, hz, _, _⟩ := scalar_data t y ht
  change |y-z| ≤ t at hd
  change (y-z)*z=t*|z| at hz
  have hx : (y-z)*x ≤ t*|x| := calc
    _ ≤ |(y-z)*x| := le_abs_self _
    _ = |y-z| * |x| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hd (abs_nonneg x)
  nlinarith only [hx,hz]

private theorem threshold_data (y : I → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    let z : I → ℝ := fun i => soft t (y i)
    sqDist z y = thresholdSq y t ∧ (∀ i, z i=0 ↔ |y i|≤t) ∧
    (∀ x : I → ℝ, sqDist z y+2*t*l1 z+sqDist x z ≤ sqDist x y+2*t*l1 x) := by
  intro z
  refine ⟨sum_congr rfl (fun i _ => (scalar_data t (y i) ht).2.2.1),fun i =>
    (scalar_data t (y i) ht).2.2.2,?_⟩
  intro x
  simp only [sqDist,l1,mul_sum,← sum_add_distrib]
  exact sum_le_sum (fun i _ => scalar_prox t (y i) (x i) ht)

private theorem threshold_mono (y : I → ℝ) {v w : ℝ} (hv : 0 ≤ v) (hvw : v ≤ w) :
    thresholdSq y v ≤ thresholdSq y w := by
  apply sum_le_sum
  intro i _
  exact (sq_le_sq₀ (le_min (abs_nonneg _) hv) (le_min (abs_nonneg _) (hv.trans hvw))).2
    (min_le_min_left _ hvw)

private theorem threshold_strict (y : I → ℝ) {v w : ℝ} (hv : 0 ≤ v) (hvw : v < w)
    (i : I) (hi : v < |y i|) : thresholdSq y v < thresholdSq y w := by
  have hv' (j : I) : 0 ≤ min |y j| v := le_min (abs_nonneg _) hv
  have hw' (j : I) : 0 ≤ min |y j| w := le_min (abs_nonneg _) (hv.trans hvw.le)
  apply sum_lt_sum
  · intro j _
    exact (sq_le_sq₀ (hv' j) (hw' j)).2 (min_le_min_left _ hvw.le)
  · refine ⟨i,mem_univ i,(sq_lt_sq₀ (hv' i) (hw' i)).2 ?_⟩
    rw [min_eq_right hi.le]
    exact lt_min hi hvw

private theorem threshold_exists (y : I → ℝ) (r₂ : ℝ) (hr₂ : 0 < r₂) (hR : r₂ < sqDist 0 y) :
    ∃! t : ℝ, 0 ≤ t ∧ thresholdSq y t = r₂ := by
  let M := l1 y
  have hM : 0 ≤ M := sum_nonneg (fun i _ => abs_nonneg (y i))
  have hyM (i : I) : |y i| ≤ M :=
    single_le_sum (f := fun i => |y i|) (fun j _ => abs_nonneg (y j)) (mem_univ i)
  have h0 : thresholdSq y 0 = 0 := by simp [thresholdSq]
  have hsat (u : ℝ) (hu : ∀ i, |y i|≤u) : thresholdSq y u = sqDist 0 y := by
    apply sum_congr rfl
    intro i _
    simp [min_eq_left (hu i),sq_abs]
  have hC : Continuous (thresholdSq y) := by
    unfold thresholdSq
    exact continuous_finsetSum _ (fun i _ => (continuous_const.min continuous_id).pow 2)
  have hI : r₂ ∈ Icc (thresholdSq y 0) (thresholdSq y M) := by
    rw [h0,hsat M hyM]
    exact ⟨hr₂.le,hR.le⟩
  obtain ⟨t,ht,hte⟩ := intermediate_value_Icc hM hC.continuousOn hI
  have hstrict (v w : ℝ) (hv : 0 ≤ v) (hvw : v < w) (hvR : thresholdSq y v < sqDist 0 y) :
      thresholdSq y v < thresholdSq y w := by
    have hex : ∃ i, v < |y i| := by
      by_contra! h
      exact hvR.ne (hsat _ h)
    obtain ⟨i,hi⟩ := hex
    exact threshold_strict y hv hvw i hi
  refine ⟨t,⟨ht.1,hte⟩,fun u hu => ?_⟩
  rcases lt_trichotomy u t with hul | hue | hut
  · have hlt := hstrict u t hu.1 hul (hu.2 ▸ hR)
    rw [hu.2,hte] at hlt
    exact (lt_irrefl _ hlt).elim
  · exact hue
  · have hlt := hstrict t u ht.1 hut (hte ▸ hR)
    rw [hu.2,hte] at hlt
    exact (lt_irrefl _ hlt).elim

private theorem ball_optimum (y : I → ℝ) (t r₂ : ℝ) (ht : 0 ≤ t) (hr₂ : thresholdSq y t = r₂) :
    let z : I → ℝ := fun i => soft t (y i)
    sqDist z y ≤ r₂ ∧ ∀ x : I → ℝ, sqDist x y ≤ r₂ → x ≠ z → l1 z < l1 x := by
  intro z
  obtain ⟨hball, _, hstrong⟩ := threshold_data y t ht
  change sqDist z y = thresholdSq y t at hball
  have hrad : sqDist z y = r₂ := hball.trans hr₂
  refine ⟨hrad.le,fun x hx hn => ?_⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.1 hn
  have hd : 0 < sqDist x z := (sq_pos_of_ne_zero (sub_ne_zero.2 hi)).trans_le
    (single_le_sum (f := fun i => (x i-z i)^2) (fun j _ => sq_nonneg _) (mem_univ i))
  have hh : sqDist z y+2*t*l1 z+sqDist x z ≤ sqDist x y+2*t*l1 x := hstrong x
  by_contra! hl
  nlinarith only [hh,hrad,hx,hd,mul_nonneg ht (sub_nonneg.2 hl)]

private theorem ordered_support [DecidableEq I] (S : Finset I) (y : I → ℝ) (t k : ℝ)
    (ht : 0 ≤ t) (hS : ∀ i ∈ S, k ≤ |y i|) (hOut : ∀ i ∉ S, |y i| ≤ k)
    (hex : ∃ j ∉ S, |y j|=k) :
    ((∀ i ∉ S, soft t (y i)=0) ↔ (S.card:ℝ)*k^2+discardedSq S y ≤ thresholdSq y t) := by
  obtain ⟨j,hj,hkj⟩ := hex
  have hterm (i : I) : (min |y i| k)^2 = (if i∈S then k^2 else 0)+(if i∈S then 0 else (y i)^2) := by
    by_cases hi : i∈S
    · simp [hi,min_eq_right (hS i hi)]
    · simp [hi,min_eq_left (hOut i hi),sq_abs]
  have hcut : thresholdSq y k = (S.card:ℝ)*k^2+discardedSq S y := by
    unfold thresholdSq discardedSq
    rw [show (∑ i, (min |y i| k)^2) =
      ∑ i, ((if i∈S then k^2 else 0)+(if i∈S then 0 else (y i)^2)) from
        sum_congr rfl (fun i _ => hterm i),sum_add_distrib]
    congr 1
    rw [← sum_filter]
    simp [nsmul_eq_mul]
  rw [← hcut]
  constructor
  · intro h
    have hkt : k ≤ t := hkj ▸ (scalar_data t (y j) ht).2.2.2.1 (h j hj)
    exact threshold_mono y (hkj ▸ abs_nonneg (y j)) hkt
  · intro h i hi
    apply (scalar_data t (y i) ht).2.2.2.2
    refine (hOut i hi).trans ?_
    by_contra! hh
    have hlt := threshold_strict y ht hh j (hkj.symm ▸ hh)
    exact (not_lt_of_ge h) hlt

private theorem one_support_distance [DecidableEq I] (x y : I → ℝ) (j : I)
    (hx : ∀ i, i ≠ j → x i=0) :
    sqDist x y = sqDist 0 y-(y j)^2+(x j-y j)^2 := by
  have h (i : I) : (x i-y i)^2 = (0-y i)^2+
      (if i=j then (x j-y j)^2-(y j)^2 else 0) := by
    by_cases hi : i=j
    · subst i
      simp
    · simp [hi, hx i hi]
  have hs : (∑ i, (x i-y i)^2) = ∑ i, ((0-y i)^2+
      (if i=j then (x j-y j)^2-(y j)^2 else 0)) := sum_congr rfl (fun i _ => h i)
  simp only [sqDist,Pi.zero_apply]
  rw [hs,sum_add_distrib]
  simp
  ring

private theorem dense_example (n : ℕ) :
    let y := exampleCenter n
    let r₂ := (n:ℝ)+1
    let t := Real.sqrt (((n:ℝ)+1)/((n:ℝ)+2))
    let z : Fin (n+2) → ℝ := fun i => soft t (y i)
    sqDist (exampleSpike n) y ≤ r₂ ∧
    (∀ x : Fin (n+2) → ℝ, sqDist x y ≤ r₂ →
      (∃ i : Fin (n+2), ∀ j, j ≠ i → x j=0) → x=exampleSpike n) ∧
    sqDist z y ≤ r₂ ∧ (∀ i, 0 < z i) ∧
    (∀ x : Fin (n+2) → ℝ, sqDist x y ≤ r₂ → x ≠ z → l1 z < l1 x) := by
  intro y r₂ t z
  have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
  have htsq : t^2 = ((n:ℝ)+1)/((n:ℝ)+2) := Real.sq_sqrt (by positivity)
  have ht' : t < 1 := (sq_lt_sq₀ ht.le zero_le_one).1 (by
    rw [htsq,one_pow]
    exact (div_lt_one (by positivity)).2 (by linarith))
  have hy (i : Fin (n+2)) : 1 ≤ y i := by
    unfold y exampleCenter
    split <;> norm_num
  have hfull : thresholdSq y t = r₂ := by
    have htlim (i : Fin (n+2)) : t ≤ |y i| := ht'.le.trans ((hy i).trans (le_abs_self _))
    simp only [thresholdSq,min_eq_right (htlim _),sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat,htsq]
    rw [mul_div_cancel₀ _ (by positivity)]
  have hmass : sqDist 0 y = (n:ℝ)+5 := by
    have hterm (i : Fin (n+2)) : ((0 : ℝ)-y i)^2 =
        1+(if i=0 then (3:ℝ) else 0) := by
      unfold y exampleCenter
      split <;> norm_num
    change (∑ i, ((0:ℝ)-y i)^2) = (n:ℝ)+5
    simp only [hterm,sum_add_distrib]
    simp [nsmul_eq_mul]
    ring
  obtain ⟨hz,hopt⟩ := ball_optimum y t r₂ ht.le hfull
  refine ⟨?_,?_,hz,?_,hopt⟩
  · rw [one_support_distance _ _ (0 : Fin (n+2)) (by
      intro i hi
      simp [exampleSpike,hi]),hmass]
    simp [y,exampleCenter,exampleSpike,r₂]
    linarith
  · intro x hx hs
    obtain ⟨j,hj⟩ := hs
    rw [one_support_distance x y j hj,hmass] at hx
    by_cases h0 : j=0
    · subst j
      simp [y,exampleCenter,r₂] at hx
      have hh : x 0=(2:ℝ) := by nlinarith [sq_nonneg (x 0-2)]
      funext i
      by_cases hi : i=0
      · subst i
        simpa [exampleSpike] using hh
      · simp [exampleSpike,hi,hj i hi]
    · simp [y,exampleCenter,h0,r₂] at hx
      nlinarith [sq_nonneg (x j-1)]
  · intro i
    have hti : t < y i := ht'.trans_le (hy i)
    change 0 < soft t (y i)
    rw [soft,if_pos hti]
    exact sub_pos.2 hti

end SparseBall

theorem OMA.solution : type_of% @OMA.S_mo_375881.main :=
  ⟨fun _ _ _ => SparseBall.hard_support,fun _ _ => SparseBall.threshold_data,
    fun _ _ => SparseBall.threshold_exists,fun _ _ => SparseBall.ball_optimum,
    fun _ _ _ => SparseBall.ordered_support,SparseBall.dense_example⟩
