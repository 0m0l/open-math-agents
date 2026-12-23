import OMAStatements.S_mo_375222

open OMA.S_mo_375222 Set

private noncomputable def point (n i : ℕ) (s t : ℝ) : ℂ :=
  ((if i ≤ n then (i:ℝ)*s else (n:ℝ)*s+t) - ((n:ℝ)+1)*s/2 : ℝ)

private theorem point_dist (a b : ℝ) : dist (a : ℂ) (b : ℂ) = |a-b| := by
  rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

private theorem gaps {n i j : ℕ} (hij : i < j) (hj : j ≤ n+1)
    {s t : ℝ} (ht : 0 < t) (hts : t ≤ s) :
    t ≤ dist (point n i s t) (point n j s t) ∧
    (i < n → s ≤ dist (point n i s t) (point n j s t)) := by
  have hi : i ≤ n := by omega
  have hs := ht.trans_le hts
  simp only [point, if_pos hi, point_dist]
  by_cases hj' : j ≤ n
  · rw [if_pos hj', abs_of_nonpos (by nlinarith [mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ j by exact_mod_cast hij.le) hs.le])]
    have hdiff : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    have h := mul_le_mul_of_nonneg_right hdiff hs.le
    constructor <;> intros <;> linarith
  · rw [if_neg hj', abs_of_nonpos (by nlinarith [mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ n by exact_mod_cast hi) hs.le])]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ n by exact_mod_cast hi) hs.le]
    · intro hi'
      have hdiff : (i:ℝ)+1 ≤ n := by exact_mod_cast hi'
      nlinarith [mul_le_mul_of_nonneg_right hdiff hs.le]

private theorem forces_step {C : ℝ} {d : ℕ → ℝ} (hC : 3 ≤ C)
    (hd : StrictAnti d) (hdpos : ∀ n, 0 < d n) (hg : HasGrouping C d)
    {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) (hslo : 2*d 0 < n*s)
    (hshi : ((n:ℝ)+1)*s < 2) (havoid : ∀ i, d i ≠ s) : C*d (n+1) ≤ d n := by
  classical
  by_contra! hbad
  let t := min s ((d n+C*d (n+1))/2)
  have ht : 0 < t := lt_min hs (by linarith [hdpos n])
  have hts : t ≤ s := min_le_left _ _
  let f (i : ℕ) := point n i s t
  let S := (Finset.range (n+2)).image f
  have hmem (i : ℕ) (hi : i ≤ n+1) : f i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
  have hdisk : ∀ z ∈ S, ‖z‖ < 1 := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hni : (0:ℝ) ≤ n := by positivity
    simp only [f,point,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    split_ifs with hij
    · have h₁ : (0:ℝ) ≤ i*s := by positivity
      have h₂ := mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ n by exact_mod_cast hij) hs.le
      constructor <;> linarith
    · constructor <;> nlinarith [mul_nonneg hni hs.le]
  obtain ⟨T,hTS,hTne,hsep,hcover⟩ := hg S ⟨_,hmem 0 (by omega)⟩ hdisk
  let r := d (T.card-1)
  have hrpos : 0 < r := hdpos _
  have hr0 : r ≤ d 0 := hd.antitone (Nat.zero_le _)
  have hchoose (i : ℕ) : ∃ z ∈ T, i ≤ n+1 → dist (f i) z ≤ r := by
    by_cases hi : i ≤ n+1
    · obtain ⟨z,hz,_⟩ := hcover _ (hmem i hi)
      exact ⟨z,hz.1, fun _ => hz.2⟩
    · exact ⟨_,hTne.choose_spec,fun h => (hi h).elim⟩
  choose center hcen hnear using hchoose
  have different : ∃ i < n, center i ≠ center (i+1) := by
    by_contra! hall
    have hind (i : ℕ) (hi : i ≤ n) : center i = center 0 := by
      induction i with
      | zero => rfl
      | succ i ih => exact (hall i (by omega)).symm.trans (ih (by omega))
    have H := dist_triangle (f 0) (center 0) (f n)
    have H0 := hnear 0 (by omega)
    have Hn := hnear n (by omega)
    rw [hind n le_rfl, dist_comm (f n)] at Hn
    have he : dist (f 0) (f n) = n*s := by
      simp only [f,point,if_pos (Nat.zero_le n),if_pos le_rfl,point_dist,Nat.cast_zero,zero_mul]
      rw [show 0-((n:ℝ)+1)*s/2-(n*s-((n:ℝ)+1)*s/2) = -(n*s) by ring,abs_neg,abs_of_nonneg (by positivity)]
    linarith [he]
  obtain ⟨i,hi,hdiff⟩ := different
  have hadj : dist (f i) (f (i+1)) = s := by
    simp only [f,point,if_pos hi.le,if_pos (show i+1 ≤ n by omega),point_dist,Nat.cast_add,Nat.cast_one]
    rw [show (i:ℝ)*s-((n:ℝ)+1)*s/2-((i+1)*s-((n:ℝ)+1)*s/2) = -s by ring,abs_neg,abs_of_pos hs]
  have hrs : r < s := by
    have H := hsep _ (hcen i) _ (hcen (i+1)) hdiff
    change C*r ≤ _ at H
    have H1 := dist_triangle (center i) (f i) (center (i+1))
    have H2 := dist_triangle (f i) (f (i+1)) (center (i+1))
    rw [dist_comm (center i) (f i)] at H1
    rw [hadj] at H2
    apply lt_of_le_of_ne _ (havoid _)
    nlinarith [hnear i (by omega), hnear (i+1) (by omega), mul_le_mul_of_nonneg_right hC hrpos.le]
  have isolated (i : ℕ) (hi : i < n) (j : ℕ) (hj : j ≤ n+1) (hne : i ≠ j) :
      s ≤ dist (f i) (f j) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact (gaps h hj ht hts).2 hi
    · rw [dist_comm]
      exact (gaps h (by omega) ht hts).2 (by omega)
  have hfix (i : ℕ) (hi : i < n) : center i = f i := by
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp (hTS (hcen i))
    have hj' := Finset.mem_range.mp hj
    by_cases h : i = j
    · simpa [h] using he.symm
    · exact False.elim ((not_le_of_gt hrs) ((isolated i hi j (by omega) h).trans (he ▸ hnear i (by omega))))
  have lower : n+1 ≤ T.card := by
    have hh : Set.InjOn center (Finset.range (n+1) : Set ℕ) := by
      intro i hi j hj he
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      by_contra hne
      wlog hij : i < j generalizing i j
      · exact this hj hi he.symm hj' hi' (Ne.symm hne) (by omega)
      rw [hfix i (by omega)] at he
      have H := hnear j (by omega)
      rw [← he,dist_comm] at H
      exact (not_le_of_gt hrs) ((isolated i (by omega) j (by omega) hne).trans H)
    simpa using Finset.card_le_card_of_injOn center (fun i _ => hcen i) hh
  have hrt : r < t := lt_min hrs (by
    have hle : r ≤ d n := hd.antitone (show n ≤ T.card-1 by omega)
    linarith)
  have heq : S = T := by
    apply Finset.Subset.antisymm _ hTS
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp (hTS (hcen i))
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have H := hnear i (by omega)
    by_cases h : i = j
    · simpa [← he,← h] using hcen i
    · have hdij : t ≤ dist (f i) (f j) := by
        rcases lt_or_gt_of_ne h with h | h
        · exact (gaps h (by omega) ht hts).1
        · rw [dist_comm]; exact (gaps h (by omega) ht hts).1
      exact False.elim (hrt.not_ge (hdij.trans (he ▸ H)))
  have hcard : T.card = n+2 := by
    rw [← heq,Finset.card_image_of_injOn]
    · exact Finset.card_range _
    · intro i hi j hj hij
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      by_contra h
      wlog hlt : i < j generalizing i j
      · exact this hj hi hij.symm hj' hi' (Ne.symm h) (by omega)
      have H := (gaps hlt (show j ≤ n+1 by omega) ht hts).1
      change t ≤ dist (f i) (f j) at H
      rw [hij,dist_self] at H
      linarith
  have lastgap : dist (f n) (f (n+1)) = t := by
    simp only [f,point,if_pos le_rfl,if_neg (show ¬ n+1≤n by omega),point_dist]
    rw [show (n:ℝ)*s-((n:ℝ)+1)*s/2-(n*s+t-((n:ℝ)+1)*s/2) = -t by ring,abs_neg,abs_of_pos ht]
  have hne : f n ≠ f (n+1) := by intro h; rw [h, dist_self] at lastgap; linarith
  have H := hsep _ (heq ▸ hmem n (by omega)) _ (heq ▸ hmem (n+1) le_rfl) hne
  rw [hcard,show n+2-1=n+1 by omega,lastgap] at H
  linarith [min_le_right s ((d n+C*d (n+1))/2)]


theorem OMA.solution : type_of% @OMA.S_mo_375222.main := by
  intro C hC
  rintro ⟨d,hd,hv,hg,hslow⟩
  apply hslow
  have hC1 : 1 < C := by linarith
  have hC0 : 0 < C := by linarith
  have hd0 := hv 0
  obtain ⟨N,hN⟩ := exists_nat_gt (d 0/(1-d 0))
  have hstep (n : ℕ) (hn : N ≤ n) : C*d (n+1) ≤ d n := by
    have hn' : d 0 / (1-d 0) < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
    have hpos : (0 : ℝ) < n := (div_pos hd0.1 (sub_pos.mpr hd0.2)).trans hn'
    have hbound := (div_lt_iff₀ (sub_pos.mpr hd0.2)).mp hn'
    have hlen : 2*d 0/(n:ℝ) < 2/((n:ℝ)+1) := by
      rw [div_lt_div_iff₀ hpos (by positivity)]
      linarith
    obtain ⟨s,hs,hs1,hs2⟩ := ((Set.countable_range d).dense_compl ℝ).exists_between hlen
    apply forces_step hC hd (fun i => (hv i).1) hg (by exact_mod_cast hpos) (s := s)
    · exact (div_pos (mul_pos (by norm_num) hd0.1) hpos).trans hs1
    · linarith [(div_lt_iff₀ hpos).mp hs1]
    · linarith [(lt_div_iff₀ (show 0 < (n : ℝ)+1 by positivity)).mp hs2]
    · exact fun i hi => hs ⟨i,hi⟩
  have hdec (n : ℕ) (hn : N ≤ n) : d n*C^n ≤ d N*C^N := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      rw [pow_succ]
      have hh := mul_le_mul_of_nonneg_right (hstep n hn) (pow_nonneg hC0.le n)
      linarith
  refine ⟨C^N,C⁻¹,pow_pos hC0 _,inv_pos.mpr hC0,inv_lt_one_of_one_lt₀ hC1,fun n => ?_⟩
  rw [inv_pow,← div_eq_mul_inv, le_div_iff₀ (pow_pos hC0 _)]
  by_cases hn : N ≤ n
  · exact (hdec n hn).trans (mul_le_of_le_one_left (pow_nonneg hC0.le N) (hv N).2.le)
  · exact (mul_le_of_le_one_left (pow_nonneg hC0.le n) (hv n).2.le).trans
      (pow_le_pow_right₀ hC1.le (by omega))

