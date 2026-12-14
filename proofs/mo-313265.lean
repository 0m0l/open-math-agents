import OMAStatements.S_mo_313265

open OMA.S_mo_313265 Filter
open scoped Topology

private theorem regularize {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : largeScale f r) {a : ℝ} (ha : 0 < a)
    (x y : ℝ) (hxy : r ≤ |x-y|) :
    a*r^2/4 ≤ gap (fun t => f t + a*t^2) x y := by
  have h := hf x y hxy
  have hx : r^2 ≤ (x-y)^2 := by
    calc
      _ ≤ |x-y|^2 := by nlinarith [sq_nonneg (|x-y|-r), mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg (abs_nonneg (x-y)) hr.le)]
      _ = _ := sq_abs _
  unfold gap
  nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hx)]

theorem OMA.solution : type_of% @OMA.S_mo_313265.main := by
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · intro f r hr hc
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,fun hf a ha x y hxy => regularize hr hf ha x y hxy⟩
    · intro hf
      apply le_iInf
      intro p
      have hx := sub_nonneg.mpr (hf p.1.1 p.1.2 p.2)
      exact_mod_cast hx
    · intro hm x y hxy
      have z := hm.trans (iInf_le _ (⟨(x,y),hxy⟩ : {p : ℝ × ℝ // r ≤ |p.1-p.2|}))
      change 0 ≤ ((gap f x y : ℝ) : EReal) at z
      exact sub_nonneg.mp (by exact_mod_cast z : 0 ≤ gap f x y)
    · intro hf
      let a : ℕ → ℝ := fun n => 1/((n : ℝ)+1)
      refine ⟨fun n t => f t + a n*t^2, fun n => ⟨by fun_prop, ?_⟩,?_⟩
      · have ha : 0 < a n := by dsimp [a]; positivity
        exact ⟨a n*r^2/4,by positivity,regularize hr hf ha⟩
      · intro x
        have h := tendsto_const_nhds (x:=f x) |>.add (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (x^2))
        simpa [a] using h
    · rintro ⟨g,hg,ht⟩ x y hxy
      apply le_of_tendsto_of_tendsto' (ht ((x+y)/2)) (((ht x).add (ht y)).div_const 2)
      intro n
      obtain ⟨δ,hd,h⟩ := (hg n).2
      exact sub_nonneg.mp (hd.le.trans (h x y hxy))
  · intro x y h
    norm_num
  · rintro ⟨δ,hp,h⟩
    have hh := h 0 1 (by norm_num)
    simp [gap] at hh
    linarith
  · let f : ℝ → ℝ := fun x => x^2 + Real.cos (4*Real.pi*x)/12
    refine ⟨f,by dsimp [f]; fun_prop,⟨1/12,by norm_num,?_⟩,?_⟩
    · intro x y hxy
      have hs : 1 ≤ (x-y)^2 := by
        rw [← sq_abs]
        nlinarith [sq_nonneg (|x-y|-1)]
      dsimp [f,gap]
      nlinarith [Real.neg_one_le_cos (4*Real.pi*x), Real.neg_one_le_cos (4*Real.pi*y),
        Real.cos_le_one (4*Real.pi*((x+y)/2))]
    · intro h
      have hmid := h.2 (Set.mem_univ (-(1/4):ℝ)) (Set.mem_univ (1/4:ℝ))
        (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
      norm_num [f,smul_eq_mul,show 4*Real.pi*(-(1/4:ℝ)) = -Real.pi by ring,
        show 4*Real.pi*(1/4:ℝ) = Real.pi by ring] at hmid
