import OMAStatements.S_mo_311964

-- Credit: @IbnouT
/-! The signed objective is unbounded below for all odd sizes at least 17. Three smaller sizes suffice for the original. -/
open OMA.S_mo_311964
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem five_minimizers (A : Matrix (Fin 2) (Fin 5) ℝ) (ha : minimizesFarMaximum 2 A) :
    ∃ δ : ℝ, ∀ p ∈ chordPairs 5 2, pluckerCoordinate A p=δ := by
  let regular (t : ℝ) : Matrix (Fin 2) (Fin 5) ℝ := ![![1,0,-1,t,t], ![0,1,-t,-t,1]]
  have near_list : chordPairs 5 1 = {(0,1), (1,2), (2,3), (3,4), (0,4)} := by decide
  have reg_near (t : ℝ) (rt : t^2+t=1) (p : Fin 5 × Fin 5) (h : p ∈ chordPairs 5 1) : pluckerCoordinate (regular t) p = 1 := by
    rw [near_list] at h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · change (1)*(1)-(0)*(0) = 1
      nlinarith only [rt]
    · change (0)*(-t)-(-1)*(1) = 1
      nlinarith only [rt]
    · change (-1)*(-t)-(t)*(-t) = 1
      nlinarith only [rt]
    · change (t)*(1)-(t)*(-t) = 1
      nlinarith only [rt]
    · change (1)*(1)-(t)*(0) = 1
      nlinarith only [rt]
  have far_list : chordPairs 5 2 = {(0,2), (1,3), (2,4), (0,3), (1,4)} := by decide
  have reg_far (t : ℝ) (rt : t^2+t=1) (p : Fin 5 × Fin 5) (h : p ∈ chordPairs 5 2) : pluckerCoordinate (regular t) p = -t := by
    rw [far_list] at h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · change (1)*(-t)-(-1)*(0) = -t
      nlinarith only [rt]
    · change (0)*(-t)-(t)*(1) = -t
      nlinarith only [rt]
    · change (-1)*(1)-(t)*(-t) = -t
      nlinarith only [rt]
    · change (1)*(-t)-(t)*(0) = -t
      nlinarith only [rt]
    · change (0)*(1)-(t)*(1) = -t
      nlinarith only [rt]
  have pl (A : Matrix (Fin 2) (Fin 5) ℝ) (a b c d : Fin 5) :
      pluckerCoordinate A (a,c) * pluckerCoordinate A (b,d) =
      pluckerCoordinate A (a,b) * pluckerCoordinate A (c,d) +
      pluckerCoordinate A (a,d) * pluckerCoordinate A (b,c) := by
    unfold pluckerCoordinate
    ring
  let t := (Real.sqrt 5-1)/2
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have pos : 0 ≤ t := by dsimp [t]; nlinarith [Real.sqrt_nonneg 5]
  have rt : t^2+t=1 := by dsimp [t]; nlinarith only [sq]
  obtain ⟨hn,e,he,least⟩ := ha
  have reg : IsGreatest (farValues 2 (regular t)) (-t) := by
    constructor
    · exact ⟨(0,2),by decide,reg_far t rt _ (by decide)⟩
    · rintro _ ⟨p,hp,rfl⟩
      exact (reg_far t rt p hp).le
  have best := least (regular t) (reg_near t rt) _ reg
  have cap (p : Fin 5 × Fin 5) (h : p ∈ chordPairs 5 2) : pluckerCoordinate A p ≤ -t :=
    (he.2 ⟨p,h,rfl⟩).trans best
  have mulcap {x y : ℝ} (hx : x ≤ -t) (hy : y ≤ -t) : t*t ≤ x*y := by
    have a : t ≤ -x := by linarith only [hx]
    have b : t ≤ -y := by linarith only [hy]
    simpa only [neg_mul, mul_neg, neg_neg] using mul_le_mul a b pos (pos.trans a)

  have n01 := hn (0,1) (by decide)
  have n12 := hn (1,2) (by decide)
  have n23 := hn (2,3) (by decide)
  have n34 := hn (3,4) (by decide)
  have n04 := hn (0,4) (by decide)
  have f02 := cap (0,2) (by decide)
  have f13 := cap (1,3) (by decide)
  have f24 := cap (2,4) (by decide)
  have f03 := cap (0,3) (by decide)
  have f14 := cap (1,4) (by decide)
  have e03 := pl A 0 1 2 3
  rw [n01, n23, n12] at e03
  have eq03 : pluckerCoordinate A (0,3) = -t := by
    nlinarith only [e03, f03, rt, mulcap f02 f13]
  have e24 := pl A 0 1 2 4
  rw [n01, n04, n12] at e24
  have eq24 : pluckerCoordinate A (2,4) = -t := by
    nlinarith only [e24, f24, rt, mulcap f02 f14]
  have e13 := pl A 0 1 3 4
  rw [n01, n34, n04] at e13
  have eq13 : pluckerCoordinate A (1,3) = -t := by
    nlinarith only [e13, f13, rt, mulcap f03 f14]
  have e02 := pl A 0 2 3 4
  rw [n34, n04, n23] at e02
  have eq02 : pluckerCoordinate A (0,2) = -t := by
    nlinarith only [e02, f02, rt, mulcap f03 f24]
  have e14 := pl A 1 2 3 4
  rw [n12, n34, n23] at e14
  have eq14 : pluckerCoordinate A (1,4) = -t := by
    nlinarith only [e14, f14, rt, mulcap f13 f24]
  refine ⟨-t,?_⟩
  intro p h
  rw [far_list] at h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact eq02
  · exact eq13
  · exact eq24
  · exact eq03
  · exact eq14
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem seven_minimizers (A : Matrix (Fin 2) (Fin 7) ℝ) (ha : minimizesFarMaximum 3 A) :
    ∃ δ : ℝ, ∀ ij ∈ chordPairs 7 3, pluckerCoordinate A ij = δ := by
  let det (a b : (ℝ × ℝ)) := a.1*b.2 - a.2*b.1
  have det_quad (a b c d : (ℝ × ℝ)) :
      det a c * det b d = det a b * det c d + det a d * det b c := by unfold det; ring
  have det_flip (a b : (ℝ × ℝ)) : det a b = -det b a := by unfold det; ring

  have ratio_bound (T : ℝ) (pos : 0<T)
      (root : T^3+2*T^2-T-1=0)
      (a b c d h j : ℝ) (B : T≤b) (C : T≤c)
      (jupper : j ≤ (1-T^2)/T)
      (first : 1 = a*c+h*b) (second : h = d-c*j) :
      a/b + d/c ≤ 2 := by
    have bp : 0<b := lt_of_lt_of_le pos B
    have cp : 0<c := lt_of_lt_of_le pos C
    let U := (1-T^2)/T
    have eq : (2-U)*(T*T)=1 := by
      dsimp [U]; field_simp; nlinarith [root]
    have p : 0 < 2-U := by
      by_contra! hn
      have := mul_nonpos_of_nonpos_of_nonneg hn (mul_self_nonneg T)
      linarith
    have hbc := mul_le_mul B C pos.le bp.le
    have one := (mul_le_mul_of_nonneg_left hbc p.le)
    have bound := mul_le_mul_of_nonneg_left (show j≤U from jupper) (mul_nonneg bp.le cp.le)
    field_simp [bp.ne',cp.ne']
    nlinarith [congrArg (fun y : ℝ => y*b) second]

  have upper (T a b c h : ℝ) (pos : 0<T) (small : T≤1)
      (A : T≤a) (B : T≤b) (C : T≤c) (identity : 1=a*c+h*b) :
      h ≤ (1-T^2)/T := by
    have ac := mul_le_mul A C pos.le (pos.trans_le A).le
    have one : 0 ≤ 1-T^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr small) (show 0≤1+T by linarith)]
    apply (le_div_iff₀ pos).mpr
    by_cases hn : 0≤h
    · nlinarith [mul_le_mul_of_nonneg_left B hn]
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hn) pos.le]

  have rigidity (T : ℝ) (pos : 0<T) (small : T≤1) (root : T^3+2*T^2-T-1=0)
      (w : Fin 7 → (ℝ × ℝ)) (near : ∀ i, det (w i) (w (i+2)) = 1)
      (lower : ∀ i, T ≤ det (w i) (w (i+1))) :
      ∀ i, det (w i) (w (i+1)) = det (w 0) (w 1) := by
    let t (i : Fin 7) := det (w i) (w (i+1))
    let h (i : Fin 7) := det (w i) (w (i+3))
    have cyc (i : Fin 7) : i+4+3=i := by omega
    have P (i : Fin 7) : 1 = t i * t (i+2) + h i * t (i+1) := by
      have e := det_quad (w i) (w (i+1)) (w (i+2)) (w (i+3))
      dsimp [t,h]
      simp only [add_assoc,Fin.reduceAdd] at *
      rw [near i, show det (w (i+1)) (w (i+3)) = 1 by simpa only [add_assoc,Fin.reduceAdd] using near (i+1)] at e
      simpa using e
    have H (i : Fin 7) : h i = t (i+3) - t (i+2)*h (i+4) := by
      have e := det_quad (w i) (w (i+2)) (w (i+3)) (w (i+4))
      have neg : det (w i) (w (i+4)) = -h (i+4) := by
        dsimp [h]; rw [cyc]; exact det_flip _ _
      rw [near i, show det (w (i+2)) (w (i+4)) = 1 by simpa only [add_assoc,Fin.reduceAdd] using near (i+2), neg] at e
      dsimp [t,h] at *
      simp only [add_assoc,Fin.reduceAdd, one_mul,mul_one] at *
      linarith
    have hu (i : Fin 7) := upper T _ _ _ _ pos small (lower i) (lower (i+1)) (lower (i+2)) (P i)
    have tp (i : Fin 7) : 0<t i := pos.trans_le (lower i)
    let r (i : Fin 7) := t i / t (i+1)
    have rp (i : Fin 7) : 0<r i := div_pos (tp _) (tp _)
    have eq (i : Fin 7) : r i + (r (i+2))⁻¹ ≤ 2 := by
      have e := ratio_bound T pos root _ _ _ _ _ _ (lower (i+1)) (lower (i+2)) (hu (i+4)) (P i) (H i)
      simpa [r,t,add_assoc] using e
    obtain ⟨m,_,hm⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
    have maxr (i : Fin 7) := hm i (Finset.mem_univ _)
    have a := inv_anti₀ (rp (m+2)) (maxr (m+2))
    have b : r m + (r m)⁻¹ ≤ 2 := by linarith [eq m]
    have c := mul_le_mul_of_nonneg_right b (rp m).le
    rw [add_mul,inv_mul_cancel₀ (rp m).ne'] at c
    have rm : r m = 1 := by nlinarith [sq_nonneg (r m-1)]
    have inc (i : Fin 7) : t i ≤ t (i+1) := by
      have e := maxr i; rw [rm] at e
      exact (div_le_one (tp (i+1))).mp e
    have l0 : t 0 ≤ t 1 := inc 0
    have l1 : t 1 ≤ t 2 := inc 1
    have l2 : t 2 ≤ t 3 := inc 2
    have l3 : t 3 ≤ t 4 := inc 3
    have l4 : t 4 ≤ t 5 := inc 4
    have l5 : t 5 ≤ t 6 := inc 5
    have l6 : t 6 ≤ t 0 := inc 6
    intro i
    change t i = t 0
    fin_cases i
    · change t 0 = t 0
      rfl
    · change t 1 = t 0
      linarith only [l0,l1,l2,l3,l4,l5,l6]
    · change t 2 = t 0
      linarith only [l0,l1,l2,l3,l4,l5,l6]
    · change t 3 = t 0
      linarith only [l0,l1,l2,l3,l4,l5,l6]
    · change t 4 = t 0
      linarith only [l0,l1,l2,l3,l4,l5,l6]
    · change t 5 = t 0
      linarith only [l0,l1,l2,l3,l4,l5,l6]
    · change t 6 = t 0
      linarith only [l0,l1,l2,l3,l4,l5,l6]


  let col (A : Matrix (Fin 2) (Fin 7) ℝ) (j : Fin 7) : (ℝ × ℝ) := (A 0 j,A 1 j)
  let star (A : Matrix (Fin 2) (Fin 7) ℝ) : Fin 7 → (ℝ × ℝ) :=
    ![col A 0, -col A 3, col A 6, col A 2, -col A 5, -col A 1, col A 4]

  have near_list : chordPairs 7 1 = {(0,1), (1,2), (2,3), (3,4), (4,5), (5,6), (0,6)} := by decide

  have far_list : chordPairs 7 3 = {(0,3), (3,6), (2,6), (2,5), (1,5), (1,4), (0,4)} := by decide

  let opposite : Fin 7 → Fin 7 × Fin 7 := ![(0,3), (3,6), (2,6), (2,5), (1,5), (1,4), (0,4)]
  have star_near (A : Matrix (Fin 2) (Fin 7) ℝ) (ha : nearNormalized A) :
      ∀ i, det (star A i) (star A (i+2)) = 1 := by
    intro i
    fin_cases i
    · have e := ha (0,6) (by decide)
      change (A 0 0) * (A 1 6) - (A 1 0) * (A 0 6) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (2,3) (by decide)
      change -(A 0 3) * (A 1 2) - -(A 1 3) * (A 0 2) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (5,6) (by decide)
      change (A 0 6) * -(A 1 5) - (A 1 6) * -(A 0 5) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (1,2) (by decide)
      change (A 0 2) * -(A 1 1) - (A 1 2) * -(A 0 1) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (4,5) (by decide)
      change -(A 0 5) * (A 1 4) - -(A 1 5) * (A 0 4) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (0,1) (by decide)
      change -(A 0 1) * (A 1 0) - -(A 1 1) * (A 0 0) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (3,4) (by decide)
      change (A 0 4) * -(A 1 3) - (A 1 4) * -(A 0 3) = 1
      dsimp [pluckerCoordinate] at e
      linarith
  have star_far (A : Matrix (Fin 2) (Fin 7) ℝ) (i : Fin 7) :
      det (star A i) (star A (i+1)) = -pluckerCoordinate A (opposite i) := by
    fin_cases i
    · change (A 0 0) * -(A 1 3) - (A 1 0) * -(A 0 3) = -(A 0 0 * A 1 3 - A 0 3 * A 1 0)
      ring
    · change -(A 0 3) * (A 1 6) - -(A 1 3) * (A 0 6) = -(A 0 3 * A 1 6 - A 0 6 * A 1 3)
      ring
    · change (A 0 6) * (A 1 2) - (A 1 6) * (A 0 2) = -(A 0 2 * A 1 6 - A 0 6 * A 1 2)
      ring
    · change (A 0 2) * -(A 1 5) - (A 1 2) * -(A 0 5) = -(A 0 2 * A 1 5 - A 0 5 * A 1 2)
      ring
    · change -(A 0 5) * -(A 1 1) - -(A 1 5) * -(A 0 1) = -(A 0 1 * A 1 5 - A 0 5 * A 1 1)
      ring
    · change -(A 0 1) * (A 1 4) - -(A 1 1) * (A 0 4) = -(A 0 1 * A 1 4 - A 0 4 * A 1 1)
      ring
    · change (A 0 4) * (A 1 0) - (A 1 4) * (A 0 0) = -(A 0 0 * A 1 4 - A 0 4 * A 1 0)
      ring
  have far_member (i : Fin 7) : opposite i ∈ chordPairs 7 3 := by fin_cases i <;> dsimp only [opposite] <;> decide
  have far_covers (p : Fin 7 × Fin 7) (hp : p ∈ chordPairs 7 3) :
      ∃ i : Fin 7, opposite i = p := by
    rw [far_list] at hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨5,rfl⟩
    · exact ⟨6,rfl⟩
  let regular (t : ℝ) : Matrix (Fin 2) (Fin 7) ℝ :=
    ![![1, t^2 + t - 2, -t^2 - 2*t + 1, 0, t^2 + 2*t - 1, -t^2 - t + 2, -1], ![0, 1, t^2 + t - 1, -t, -t, t^2 + t - 1, 1]]
  have regular_near (t : ℝ) (root : t^3+2*t^2-t-1=0) (ij : Fin 7 × Fin 7)
      (h : ij ∈ chordPairs 7 1) : pluckerCoordinate (regular t) ij = 1 := by
    rw [near_list] at h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (1) * (1) - (t^2 + t - 2) * (0) = 1
      ring
    · change (t^2 + t - 2) * (t^2 + t - 1) - (-t^2 - 2*t + 1) * (1) = 1
      linear_combination (t) * root
    · change (-t^2 - 2*t + 1) * (-t) - (0) * (t^2 + t - 1) = 1
      linear_combination (1) * root
    · change (0) * (-t) - (t^2 + 2*t - 1) * (-t) = 1
      linear_combination (1) * root
    · change (t^2 + 2*t - 1) * (t^2 + t - 1) - (-t^2 - t + 2) * (-t) = 1
      linear_combination (t) * root
    · change (-t^2 - t + 2) * (1) - (-1) * (t^2 + t - 1) = 1
      ring
    · change (1) * (1) - (-1) * (0) = 1
      ring
  have regular_far (t : ℝ) (root : t^3+2*t^2-t-1=0) (ij : Fin 7 × Fin 7)
      (h : ij ∈ chordPairs 7 3) : pluckerCoordinate (regular t) ij = -t := by
    rw [far_list] at h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (1) * (-t) - (0) * (0) = -t
      ring
    · change (0) * (1) - (-1) * (-t) = -t
      ring
    · change (-t^2 - 2*t + 1) * (1) - (-1) * (t^2 + t - 1) = -t
      ring
    · change (-t^2 - 2*t + 1) * (t^2 + t - 1) - (-t^2 - t + 2) * (t^2 + t - 1) = -t
      linear_combination (-1) * root
    · change (t^2 + t - 2) * (t^2 + t - 1) - (-t^2 - t + 2) * (1) = -t
      linear_combination (t) * root
    · change (t^2 + t - 2) * (-t) - (t^2 + 2*t - 1) * (1) = -t
      linear_combination (-1) * root
    · change (1) * (-t) - (t^2 + 2*t - 1) * (0) = -t
      ring
  let f : ℝ → ℝ := fun t => t^3+2*t^2-t-1
  obtain ⟨T,hT,root⟩ := intermediate_value_Icc (show (4/5:ℝ)≤1 by norm_num)
    (f := f) (by dsimp [f]; fun_prop) (show (0:ℝ) ∈ Set.Icc (f (4/5)) (f 1) by norm_num [f])
  change T^3+2*T^2-T-1=0 at root
  obtain ⟨hn,e,he,hmin⟩ := ha
  have reg : IsGreatest (farValues 3 (regular T)) (-T) := by
    constructor
    · exact ⟨opposite 0,far_member 0,regular_far T root _ (far_member 0)⟩
    · rintro _ ⟨p,hp,rfl⟩
      exact (regular_far T root p hp).le
  have best := hmin (regular T) (regular_near T root) (-T) reg
  have lower (i : Fin 7) : T ≤ det (star A i) (star A (i+1)) := by
    rw [star_far]
    have le := he.2 (show pluckerCoordinate A (opposite i) ∈ farValues 3 A from
      ⟨opposite i,far_member i,rfl⟩)
    linarith
  have same := rigidity T (by linarith [hT.1]) hT.2 root (star A) (star_near A hn) lower
  refine ⟨-det (star A 0) (star A 1),?_⟩
  intro ij mem
  obtain ⟨i,rfl⟩ := far_covers ij mem
  linarith [same i,star_far A i]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem nine_minimizers (A : Matrix (Fin 2) (Fin 9) ℝ) (ha : minimizesFarMaximum 4 A) :
    ∀ ij ∈ chordPairs 9 4, pluckerCoordinate A ij = -1 := by
  let det (a b : (ℝ × ℝ)) := a.1*b.2 - a.2*b.1
  have quad (a b c d : (ℝ × ℝ)) :
      det a c * det b d = det a b * det c d + det a d * det b c := by unfold det; ring
  have flip (a b : (ℝ × ℝ)) : det a b = det b (-a) := by unfold det; simp; ring

  have rigidity (w : ℕ → (ℝ × ℝ)) (anti : ∀ i, w (i+9) = -w i)
      (near : ∀ i, det (w i) (w (i+2)) = 1) (lower : ∀ i, 1 ≤ det (w i) (w (i+1))) :
      ∀ i, det (w i) (w (i+1)) = 1 := by
    let t (i : ℕ) := det (w i) (w (i+1))
    let h (i : ℕ) := det (w i) (w (i+3))
    let k (i : ℕ) := det (w i) (w (i+4))
    have lb (i : ℕ) : 1 ≤ t i := lower i
    have P (i : ℕ) : 1=t i*t (i+2)+h i*t (i+1) := by
      have e := quad (w i) (w (i+1)) (w (i+2)) (w (i+3))
      rw [near i, show det (w (i+1)) (w (i+3)) = 1 from near (i+1)] at e
      simpa [t,h] using e
    have hn (i : ℕ) : h i ≤ 0 := by
      by_contra! hp
      have H := mul_le_mul (lb i) (lb (i+2)) (by norm_num) (by linarith [lb i])
      have := mul_pos hp (show 0<t (i+1) by linarith [lb (i+1)])
      linarith [P i]
    have kn (i : ℕ) : k i < 0 := by
      have e := quad (w i) (w (i+2)) (w (i+3)) (w (i+4))
      rw [near i,show det (w (i+2)) (w (i+4)) = 1 from near (i+2)] at e
      have p : h i = t (i+3) + k i*t (i+2) := by simpa [h,t,k] using e
      by_contra! H
      have := mul_nonneg H (show 0 ≤ t (i+2) by linarith [lb (i+2)])
      linarith [lb (i+3),hn i]
    have five (i : ℕ) : det (w i) (w (i+5)) < 0 := by
      rw [flip,←anti i]
      exact kn (i+5)
    have six (i : ℕ) : det (w i) (w (i+6)) ≤ 0 := by
      rw [flip,←anti i]
      exact hn (i+6)
    have vanish (i : ℕ) : h i = 0 := by
      have e := quad (w i) (w (i+1)) (w (i+3)) (w (i+6))
      rw [show det (w (i+1)) (w (i+3))=1 from near (i+1),mul_one] at e
      have neg : det (w (i+1)) (w (i+6)) < 0 := five (i+1)
      have product := mul_nonpos_of_nonneg_of_nonpos (show 0≤t i by linarith [lb i]) (hn (i+3))
      by_contra H
      have v := mul_pos_of_neg_of_neg (lt_of_le_of_ne (hn i) H) neg
      change h i * _ = t i * h (i+3) + _ at e
      linarith [six i]
    intro i
    have p := P i
    rw [vanish i,zero_mul,add_zero] at p
    have bound := mul_le_mul_of_nonneg_left (lb (i+2)) (show 0≤t i by linarith [lb i])
    change t i = 1
    linarith [lb i]
  let col (A : Matrix (Fin 2) (Fin 9) ℝ) (j : Fin 9) : (ℝ × ℝ) := (A 0 j, A 1 j)
  let starFin (A : Matrix (Fin 2) (Fin 9) ℝ) : Fin 18 → (ℝ × ℝ) :=
    ![col A 0, -col A 4, col A 8, col A 3, -col A 7, -col A 2, col A 6, col A 1, -col A 5, -col A 0, col A 4, -col A 8, -col A 3, col A 7, col A 2, -col A 6, -col A 1, col A 5]
  let opposite : Fin 18 → Fin 9 × Fin 9 :=
    ![(0,4), (4,8), (3,8), (3,7), (2,7), (2,6), (1,6), (1,5), (0,5), (0,4), (4,8), (3,8), (3,7), (2,7), (2,6), (1,6), (1,5), (0,5)]
  have anti (A : Matrix (Fin 2) (Fin 9) ℝ) (i : Fin 18) : starFin A (i+9) = -starFin A i := by
    fin_cases i
    · change -(col A 0) = -(col A 0)
      rfl
    · change col A 4 = -(-(col A 4))
      simp
    · change -(col A 8) = -(col A 8)
      rfl
    · change -(col A 3) = -(col A 3)
      rfl
    · change col A 7 = -(-(col A 7))
      simp
    · change col A 2 = -(-(col A 2))
      simp
    · change -(col A 6) = -(col A 6)
      rfl
    · change -(col A 1) = -(col A 1)
      rfl
    · change col A 5 = -(-(col A 5))
      simp
    · change col A 0 = -(-(col A 0))
      simp
    · change -(col A 4) = -(col A 4)
      rfl
    · change col A 8 = -(-(col A 8))
      simp
    · change col A 3 = -(-(col A 3))
      simp
    · change -(col A 7) = -(col A 7)
      rfl
    · change -(col A 2) = -(col A 2)
      rfl
    · change col A 6 = -(-(col A 6))
      simp
    · change col A 1 = -(-(col A 1))
      simp
    · change -(col A 5) = -(col A 5)
      rfl
  have near (A : Matrix (Fin 2) (Fin 9) ℝ) (ha : nearNormalized A) (i : Fin 18) :
      det (starFin A i) (starFin A (i+2)) = 1 := by
    fin_cases i
    · have e := ha (0,8) (by decide)
      change (A 0 0) * (A 1 8) - (A 1 0) * (A 0 8) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (3,4) (by decide)
      change -(A 0 4) * (A 1 3) - -(A 1 4) * (A 0 3) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (7,8) (by decide)
      change (A 0 8) * -(A 1 7) - (A 1 8) * -(A 0 7) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (2,3) (by decide)
      change (A 0 3) * -(A 1 2) - (A 1 3) * -(A 0 2) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (6,7) (by decide)
      change -(A 0 7) * (A 1 6) - -(A 1 7) * (A 0 6) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (1,2) (by decide)
      change -(A 0 2) * (A 1 1) - -(A 1 2) * (A 0 1) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (5,6) (by decide)
      change (A 0 6) * -(A 1 5) - (A 1 6) * -(A 0 5) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (0,1) (by decide)
      change (A 0 1) * -(A 1 0) - (A 1 1) * -(A 0 0) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (4,5) (by decide)
      change -(A 0 5) * (A 1 4) - -(A 1 5) * (A 0 4) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (0,8) (by decide)
      change -(A 0 0) * -(A 1 8) - -(A 1 0) * -(A 0 8) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (3,4) (by decide)
      change (A 0 4) * -(A 1 3) - (A 1 4) * -(A 0 3) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (7,8) (by decide)
      change -(A 0 8) * (A 1 7) - -(A 1 8) * (A 0 7) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (2,3) (by decide)
      change -(A 0 3) * (A 1 2) - -(A 1 3) * (A 0 2) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (6,7) (by decide)
      change (A 0 7) * -(A 1 6) - (A 1 7) * -(A 0 6) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (1,2) (by decide)
      change (A 0 2) * -(A 1 1) - (A 1 2) * -(A 0 1) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (5,6) (by decide)
      change -(A 0 6) * (A 1 5) - -(A 1 6) * (A 0 5) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (0,1) (by decide)
      change -(A 0 1) * (A 1 0) - -(A 1 1) * (A 0 0) = 1
      dsimp [pluckerCoordinate] at e
      linarith
    · have e := ha (4,5) (by decide)
      change (A 0 5) * -(A 1 4) - (A 1 5) * -(A 0 4) = 1
      dsimp [pluckerCoordinate] at e
      linarith
  have far (A : Matrix (Fin 2) (Fin 9) ℝ) (i : Fin 18) :
      det (starFin A i) (starFin A (i+1)) = -pluckerCoordinate A (opposite i) := by
    fin_cases i
    · change (A 0 0) * -(A 1 4) - (A 1 0) * -(A 0 4) = -(A 0 0 * A 1 4 - A 0 4 * A 1 0)
      ring
    · change -(A 0 4) * (A 1 8) - -(A 1 4) * (A 0 8) = -(A 0 4 * A 1 8 - A 0 8 * A 1 4)
      ring
    · change (A 0 8) * (A 1 3) - (A 1 8) * (A 0 3) = -(A 0 3 * A 1 8 - A 0 8 * A 1 3)
      ring
    · change (A 0 3) * -(A 1 7) - (A 1 3) * -(A 0 7) = -(A 0 3 * A 1 7 - A 0 7 * A 1 3)
      ring
    · change -(A 0 7) * -(A 1 2) - -(A 1 7) * -(A 0 2) = -(A 0 2 * A 1 7 - A 0 7 * A 1 2)
      ring
    · change -(A 0 2) * (A 1 6) - -(A 1 2) * (A 0 6) = -(A 0 2 * A 1 6 - A 0 6 * A 1 2)
      ring
    · change (A 0 6) * (A 1 1) - (A 1 6) * (A 0 1) = -(A 0 1 * A 1 6 - A 0 6 * A 1 1)
      ring
    · change (A 0 1) * -(A 1 5) - (A 1 1) * -(A 0 5) = -(A 0 1 * A 1 5 - A 0 5 * A 1 1)
      ring
    · change -(A 0 5) * -(A 1 0) - -(A 1 5) * -(A 0 0) = -(A 0 0 * A 1 5 - A 0 5 * A 1 0)
      ring
    · change -(A 0 0) * (A 1 4) - -(A 1 0) * (A 0 4) = -(A 0 0 * A 1 4 - A 0 4 * A 1 0)
      ring
    · change (A 0 4) * -(A 1 8) - (A 1 4) * -(A 0 8) = -(A 0 4 * A 1 8 - A 0 8 * A 1 4)
      ring
    · change -(A 0 8) * -(A 1 3) - -(A 1 8) * -(A 0 3) = -(A 0 3 * A 1 8 - A 0 8 * A 1 3)
      ring
    · change -(A 0 3) * (A 1 7) - -(A 1 3) * (A 0 7) = -(A 0 3 * A 1 7 - A 0 7 * A 1 3)
      ring
    · change (A 0 7) * (A 1 2) - (A 1 7) * (A 0 2) = -(A 0 2 * A 1 7 - A 0 7 * A 1 2)
      ring
    · change (A 0 2) * -(A 1 6) - (A 1 2) * -(A 0 6) = -(A 0 2 * A 1 6 - A 0 6 * A 1 2)
      ring
    · change -(A 0 6) * -(A 1 1) - -(A 1 6) * -(A 0 1) = -(A 0 1 * A 1 6 - A 0 6 * A 1 1)
      ring
    · change -(A 0 1) * (A 1 5) - -(A 1 1) * (A 0 5) = -(A 0 1 * A 1 5 - A 0 5 * A 1 1)
      ring
    · change (A 0 5) * (A 1 0) - (A 1 5) * (A 0 0) = -(A 0 0 * A 1 5 - A 0 5 * A 1 0)
      ring
  let regular : Matrix (Fin 2) (Fin 9) ℝ := ![![1, 0, -1, -1, 0, 1, 1, 0, -1], ![0, 1, 1, 0, -1, -1, 0, 1, 1]]
  have near_list : chordPairs 9 1 = {(0,1), (1,2), (2,3), (3,4), (4,5), (5,6), (6,7), (7,8), (0,8)} := by decide
  have regular_near (ij : Fin 9 × Fin 9) (hp : ij ∈ chordPairs 9 1) :
      pluckerCoordinate regular ij = 1 := by
    rw [near_list] at hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (1:ℝ) * (1) - (0) * (0) = 1
      norm_num
    · change (0:ℝ) * (1) - (-1) * (1) = 1
      norm_num
    · change (-1:ℝ) * (0) - (-1) * (1) = 1
      norm_num
    · change (-1:ℝ) * (-1) - (0) * (0) = 1
      norm_num
    · change (0:ℝ) * (-1) - (1) * (-1) = 1
      norm_num
    · change (1:ℝ) * (0) - (1) * (-1) = 1
      norm_num
    · change (1:ℝ) * (1) - (0) * (0) = 1
      norm_num
    · change (0:ℝ) * (1) - (-1) * (1) = 1
      norm_num
    · change (1:ℝ) * (1) - (-1) * (0) = 1
      norm_num
  have far_list : chordPairs 9 4 = {(0,4), (4,8), (3,8), (3,7), (2,7), (2,6), (1,6), (1,5), (0,5)} := by decide
  have regular_far (ij : Fin 9 × Fin 9) (hp : ij ∈ chordPairs 9 4) :
      pluckerCoordinate regular ij = -1 := by
    rw [far_list] at hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (1:ℝ) * (-1) - (0) * (0) = -1
      norm_num
    · change (0:ℝ) * (1) - (-1) * (-1) = -1
      norm_num
    · change (-1:ℝ) * (1) - (-1) * (0) = -1
      norm_num
    · change (-1:ℝ) * (1) - (0) * (0) = -1
      norm_num
    · change (-1:ℝ) * (1) - (0) * (1) = -1
      norm_num
    · change (-1:ℝ) * (0) - (1) * (1) = -1
      norm_num
    · change (0:ℝ) * (0) - (1) * (1) = -1
      norm_num
    · change (0:ℝ) * (-1) - (1) * (1) = -1
      norm_num
    · change (1:ℝ) * (-1) - (1) * (0) = -1
      norm_num
  have far_mem (i : Fin 18) : opposite i ∈ chordPairs 9 4 := by fin_cases i <;> dsimp only [opposite] <;> decide
  have far_covers (p : Fin 9 × Fin 9) (hp : p ∈ chordPairs 9 4) :
      ∃ i : Fin 18, opposite i = p := by
    rw [far_list] at hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨5,rfl⟩
    · exact ⟨6,rfl⟩
    · exact ⟨7,rfl⟩
    · exact ⟨8,rfl⟩
  obtain ⟨hn,e,he,hmin⟩ := ha
  have reg : IsGreatest (farValues 4 regular) (-1) := by
    constructor
    · exact ⟨opposite 0,far_mem 0,regular_far _ (far_mem 0)⟩
    · rintro _ ⟨p,hp,rfl⟩
      exact (regular_far p hp).le
  have best := hmin regular regular_near (-1) reg
  have lower (i : Fin 18) : 1 ≤ det (starFin A i) (starFin A (i+1)) := by
    rw [far]
    have le := he.2 (show pluckerCoordinate A (opposite i) ∈ farValues 4 A from
      ⟨opposite i,far_mem i,rfl⟩)
    linarith
  let wrap (k : ℕ) : Fin 18 := ⟨k%18,Nat.mod_lt _ (by decide)⟩
  have adv (i k : ℕ) : wrap (i+k) = wrap i + wrap k := by
    apply Fin.ext; exact Nat.add_mod _ _ _
  have anti' (i : ℕ) : starFin A (wrap (i+9)) = -starFin A (wrap i) := by
    rw [adv]; exact anti A (wrap i)
  have near' (i : ℕ) : det (starFin A (wrap i)) (starFin A (wrap (i+2)))=1 := by
    rw [adv]; exact near A hn (wrap i)
  have low' (i : ℕ) : 1≤det (starFin A (wrap i)) (starFin A (wrap (i+1))) := by
    rw [adv]; exact lower (wrap i)
  have all := rigidity (fun i => starFin A (wrap i)) anti' near' low'
  intro ij mem
  obtain ⟨i,rfl⟩ := far_covers ij mem
  have hi : wrap i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have v := all i.val
  change det (starFin A (wrap i.val)) (starFin A (wrap (i.val+1))) = 1 at v
  rw [adv,hi] at v
  change det (starFin A i) (starFin A (i+1)) = 1 at v
  rw [far] at v
  linarith
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem large_no_minimizer (d : ℕ) (hd : 8 ≤ d) (A : Matrix (Fin 2) (Fin (2*d+1)) ℝ) :
    ¬ minimizesFarMaximum d A := by
  let walk (a : ℕ → ℝ) : ℕ → ℝ := Nat.rec 0 (fun i v => a i-v)

  have log_bound {x : ℝ} (hx : 1/2≤x) (hX : x≤100) : |Real.log x| ≤ 100 := by
    have p : 0<x := by linarith
    have hi : x⁻¹ ≤ 2 := (inv_le_comm₀ p (by norm_num : (0:ℝ)<2)).2 (by norm_num; linarith)
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
    rw [Real.log_inv] at h
    exact abs_le.mpr ⟨by linarith,by linarith [Real.log_le_sub_one_of_pos p]⟩

  have walk_abs (a : ℕ → ℝ) (n : ℕ) (h : ∀ j<n, |a j|≤100) (j : ℕ) (hj : j≤n) :
      |walk a j| ≤ (j:ℝ)*100 := by
    induction j with
    | zero => simp [walk]
    | succ i ih =>
      calc
        |walk a (i+1)| ≤ |a i| + |walk a i| := abs_sub _ _
        _ ≤ 100 + (i:ℝ)*100 := add_le_add (h i (by omega)) (ih (by omega))
        _ = _ := by push_cast; ring


  have odd_gauge (d : ℕ) (D : ℕ → ℝ)
      (bound : ∀ i<2*d+1, 1/2≤D i ∧ D i≤100) :
      ∃ c : ℕ → ℝ, (∀ i≤2*d+1, Real.exp (-200*(2*d+1:ℕ):ℝ) ≤ c i) ∧
        (∀ i<2*d+1, c i*c (i+1)*D i=1) ∧ c (2*d+1)=c 0 := by
    let n := 2*d+1
    let a (i : ℕ) := -Real.log (D i)
    have ab (i : ℕ) (hi : i<n) : |a i|≤100 := by
      simpa [a] using log_bound (bound i hi).1 (bound i hi).2
    let z (i : ℕ) := walk a i + (-1:ℝ)^i * (walk a n/2)
    refine ⟨fun i => Real.exp (z i),?_,?_,?_⟩
    · intro i hi
      apply Real.exp_le_exp.mpr
      have e := walk_abs a n ab i hi
      have f := walk_abs a n ab n le_rfl
      have term : |(-1:ℝ)^i*(walk a n/2)| ≤ (n:ℝ)*100/2 := by
        rw [abs_mul,abs_pow]; norm_num; rw [abs_div]; norm_num
        linarith
      have zlb := (abs_le.mp term).1
      have wlb := (abs_le.mp e).1
      have num : (i:ℝ)≤(n:ℝ) := by exact_mod_cast hi
      change -200*(n:ℝ) ≤ walk a i + (-1:ℝ)^i*(walk a n/2)
      linarith
    · intro i hi
      have h : z i+z (i+1)=a i := by dsimp [z,walk]; rw [pow_succ]; ring
      rw [←Real.exp_add,h,show a i = -Real.log (D i) from rfl,Real.exp_neg,
        Real.exp_log (show 0<D i by linarith [(bound i hi).1])]
      exact inv_mul_cancel₀ (by linarith [(bound i hi).1])
    · change Real.exp (z n) = Real.exp (z 0)
      apply congrArg Real.exp
      have odd : (-1:ℝ)^n = -1 := by simp [n,pow_succ,pow_mul]
      simp [z,walk,odd]; ring


  let Pattern (d : ℕ) (g : ℕ → Fin 5) (s : ℕ → ℤ) : Prop :=
    g 0 = 0 ∧ g (2*d) = 4 ∧ s 0 + s (2*d) = 0 ∧
    (∀ i : Fin (2*d),
      (g (i.val+1)=g i.val ∧ (1:ℤ) ≤ s i.val+s (i.val+1)) ∨
      ((g (i.val+1)).val=(g i.val).val+1 ∧ s i.val+s (i.val+1)=0)) ∧
    (∀ i j : Fin (2*d+1), j.val=i.val+d ∨ j.val=i.val+d+1 →
      ((g j.val).val=(g i.val).val+2 ∨ (g j.val).val=(g i.val).val+3) ∧ (1:ℤ) ≤ s i.val+s j.val)
  let sector (n i : ℕ) : Fin 5 :=
    if 5*i < n then 0 else if 5*i < 2*n then 1 else if 5*i < 3*n then 2
    else if 5*i < 4*n then 3 else 4

  have sector_spec {n i : ℕ} (hi : i<n) :
      (sector n i).val*n  ≤  5*i ∧ 5*i < ((sector n i).val+1)*n := by
    unfold sector; split_ifs <;> simp <;> omega

  let offset (n i : ℕ) := 5*i-(sector n i).val*n
  let weight (n i : ℕ) : ℤ := if offset n i<5 ∨ n ≤ offset n i+5 then 0 else 1

  have offset_spec {n i : ℕ} (hi : i<n) :
      5*i=(sector n i).val*n+offset n i ∧ offset n i<n := by
    have ⟨a,b⟩ := sector_spec hi
    rw [Nat.add_mul] at b
    unfold offset; omega

  have next_sector {n i : ℕ} (hn : 26 ≤ n) (hi : i+1<n) :
      (sector n (i+1)).val=(sector n i).val ∨ (sector n (i+1)).val=(sector n i).val+1 := by
    have ⟨a,b⟩ := sector_spec (show i<n by omega)
    have ⟨c,e⟩ := sector_spec hi
    by_cases lo : (sector n (i+1)).val < (sector n i).val
    · have z := Nat.mul_le_mul_right n (show (sector n (i+1)).val+1  ≤  (sector n i).val by omega)
      omega
    by_cases up : (sector n i).val+2  ≤  (sector n (i+1)).val
    · have z := Nat.mul_le_mul_right n up
      rw [Nat.add_mul] at b z
      omega
    omega

  have far_sector {d i j : ℕ} (hd : 13 ≤ d) (hi : i<2*d+1) (hj : j<2*d+1)
      (sep : j=i+d ∨ j=i+d+1) :
      (sector (2*d+1) j).val=(sector (2*d+1) i).val+2 ∨
      (sector (2*d+1) j).val=(sector (2*d+1) i).val+3 := by
    let n := 2*d+1
    change (sector n j).val=(sector n i).val+2 ∨ (sector n j).val=(sector n i).val+3
    have ⟨a,b⟩ := sector_spec (show i<n from hi)
    have ⟨c,e⟩ := sector_spec (show j<n from hj)
    by_cases low : (sector n j).val  ≤  (sector n i).val+1
    · have z := Nat.mul_le_mul_right n (show (sector n j).val+1  ≤  (sector n i).val+2 by omega)
      rw [Nat.add_mul (sector n i).val] at z
      dsimp [n] at *; omega
    by_cases high : (sector n i).val+4  ≤  (sector n j).val
    · have z := Nat.mul_le_mul_right n high
      rw [Nat.add_mul] at z b
      dsimp [n] at *; omega
    omega

  have large_pattern (d : ℕ) (hd : 13 ≤ d) : Pattern d (sector (2*d+1)) (weight (2*d+1)) := by
    let n := 2*d+1
    have h0 : sector n 0=0 := by simp [sector,n]
    have hlast : sector n (2*d)=4 := by unfold sector; dsimp [n]; split_ifs <;> first | rfl | omega
    refine ⟨h0,hlast,?_,?_,?_⟩
    · change weight n 0 + weight n (2*d) = 0
      simp [weight,offset,h0,hlast,n,show 2*d+1  ≤  5*(2*d)-4*(2*d+1)+5 by omega]
    · intro i
      change (sector n (i.val+1)=sector n i.val ∧ _) ∨ ((sector n (i.val+1)).val=_ ∧ _)
      have hi : i.val+1<n := by dsimp [n]; omega
      have ⟨a,b⟩ := offset_spec hi
      have ⟨c,e⟩ := offset_spec (show i.val<n by omega)
      rcases next_sector (show 26 ≤ n by dsimp [n]; omega) hi with same|next
      · left; refine ⟨Fin.ext same,?_⟩
        rw [same] at a
        change (1:ℤ) ≤ weight n i.val+weight n (i.val+1)
        unfold weight; split_ifs <;> dsimp [n] at * <;> omega
      · right; refine ⟨next,?_⟩
        rw [next,Nat.add_mul] at a
        change weight n i.val+weight n (i.val+1)=0
        unfold weight; split_ifs <;> dsimp [n] at * <;> omega
    · intro i j h; have sep := far_sector hd i.isLt j.isLt h
      refine ⟨sep,?_⟩
      have ⟨a,b⟩ := offset_spec (show i.val<n from i.isLt)
      have ⟨c,e⟩ := offset_spec (show j.val<n from j.isLt)
      change (sector n j.val).val=_ ∨ (sector n j.val).val=_ at sep
      change (1:ℤ) ≤ weight n i.val+weight n j.val
      rcases sep with h2|h3
      · rw [h2,Nat.add_mul] at c
        unfold weight; split_ifs <;> dsimp [n] at * <;> omega
      · rw [h3,Nat.add_mul] at c
        unfold weight; split_ifs <;> dsimp [n] at * <;> omega
  let g17 (i : ℕ) : Fin 5 := (![ 0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4 ] : Fin 17 → Fin 5) ⟨i%17, Nat.mod_lt _ (by decide)⟩
  let s17 (i : ℕ) : ℤ := (![ 2, 2, 0, 0, 2, 2, -2, 3, 3, -1, 1, 1, 1, -1, 3, 3, -2 ] : Fin 17 → ℤ) ⟨i%17, Nat.mod_lt _ (by decide)⟩
  have cert17 : Pattern 8 g17 s17 := by dsimp only [Pattern,g17,s17]; decide
  let g19 (i : ℕ) : Fin 5 := (![ 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4 ] : Fin 19 → Fin 5) ⟨i%19, Nat.mod_lt _ (by decide)⟩
  let s19 (i : ℕ) : ℤ := (![ 1, 1, 1, -1, 2, 2, 0, 0, 2, 2, 0, 0, 2, 2, -1, 1, 1, 2, -1 ] : Fin 19 → ℤ) ⟨i%19, Nat.mod_lt _ (by decide)⟩
  have cert19 : Pattern 9 g19 s19 := by dsimp only [Pattern,g19,s19]; decide
  let g21 (i : ℕ) : Fin 5 := (![ 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4 ] : Fin 21 → Fin 5) ⟨i%21, Nat.mod_lt _ (by decide)⟩
  let s21 (i : ℕ) : ℤ := (![ 0, 2, 2, -1, 1, 1, 1, 0, 0, 1, 1, 1, -1, 2, 2, 0, 0, 1, 1, 1, 0 ] : Fin 21 → ℤ) ⟨i%21, Nat.mod_lt _ (by decide)⟩
  have cert21 : Pattern 10 g21 s21 := by dsimp only [Pattern,g21,s21]; decide
  let g23 (i : ℕ) : Fin 5 := (![ 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4 ] : Fin 23 → Fin 5) ⟨i%23, Nat.mod_lt _ (by decide)⟩
  let s23 (i : ℕ) : ℤ := (![ 0, 2, 2, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, -1, 2, 1, 1, 0, 0, 1, 1, 1, 0 ] : Fin 23 → ℤ) ⟨i%23, Nat.mod_lt _ (by decide)⟩
  have cert23 : Pattern 11 g23 s23 := by dsimp only [Pattern,g23,s23]; decide
  let g25 (i : ℕ) : Fin 5 := (![ 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4 ] : Fin 25 → Fin 5) ⟨i%25, Nat.mod_lt _ (by decide)⟩
  let s25 (i : ℕ) : ℤ := (![ 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0 ] : Fin 25 → ℤ) ⟨i%25, Nat.mod_lt _ (by decide)⟩
  have cert25 : Pattern 12 g25 s25 := by dsimp only [Pattern,g25,s25]; decide
  have patterns (d : ℕ) (hd : 8 ≤ d) : ∃ g s, Pattern d g s := by
    by_cases big : 13≤d
    · exact ⟨_,_,large_pattern d big⟩
    push Not at big
    interval_cases d
    · exact ⟨_,_,cert17⟩
    · exact ⟨_,_,cert19⟩
    · exact ⟨_,_,cert21⟩
    · exact ⟨_,_,cert23⟩
    · exact ⟨_,_,cert25⟩
  let xdir : Fin 5 → ℝ := ![1,-1,-2,2,1]
  let ydir : Fin 5 → ℝ := ![0,3,-1,-1,3]
  let area (a b : Fin 5) (u v : ℝ) : ℝ :=
    xdir a * (ydir b+xdir b*v) - xdir b * (ydir a+xdir a*u)
  have diagonal_area (a : Fin 5) (u v : ℝ) : area a a u v = (xdir a)^2*(v-u) := by unfold area; ring
  have xbound (a : Fin 5) : 1 ≤ (xdir a)^2 ∧ (xdir a)^2 ≤ 100 := by
    fin_cases a <;> norm_num [xdir,Matrix.cons_val]
  have neighbor_area {a b : Fin 5} (h : b.val=a.val+1 ∨ a=0 ∧ b=4) {u v : ℝ}
      (hu : 0 ≤ u ∧ u ≤ 1/32) (hv : 0 ≤ v ∧ v ≤ 1/32) : 1/2 ≤ area a b u v ∧ area a b u v ≤ 100 := by
    fin_cases a <;> fin_cases b <;> first | exact absurd h (by decide) | norm_num [area,xdir,ydir,Matrix.cons_val] <;> constructor <;> linarith [hu.1,hu.2,hv.1,hv.2]
  have distant_area {a b : Fin 5} (h : b.val=a.val+2 ∨ b.val=a.val+3) {u v : ℝ}
      (hu : 0 ≤ u ∧ u ≤ 1/32) (hv : 0 ≤ v ∧ v ≤ 1/32) : area a b u v ≤  -(1/2) := by
    fin_cases a <;> fin_cases b <;> first | exact absurd h (by decide) | norm_num [area,xdir,ydir,Matrix.cons_val] <;> linarith [hu.1,hu.2,hv.1,hv.2]

  let increment (R : ℝ) (g : ℕ → Fin 5) (s : ℕ → ℤ) (i : ℕ) :=
    if g (i+1)=g i then (R^(s i+s (i+1)))⁻¹ else 0
  let height (R : ℝ) (g : ℕ → Fin 5) (s : ℕ → ℤ) (i : ℕ) :=
    ∑ j∈Finset.range i, increment R g s j
  have height_succ (R : ℝ) (g : ℕ → Fin 5) (s : ℕ → ℤ) (i : ℕ) :
      height R g s (i+1)-height R g s i=increment R g s i := by simp [height,Finset.sum_range_succ]
  have exponent_lb {R : ℝ} (hR : 1 ≤ R) (a : ℤ) (ha : 1 ≤ a) : R ≤ R^a := by
    lift a to ℕ using (by omega : 0  ≤  a)
    rw [zpow_natCast]
    simpa using pow_le_pow_right₀ hR (show 1 ≤ a by omega)

  have height_bound {R : ℝ} (hR : 1 ≤ R) {g : ℕ → Fin 5} {s : ℕ → ℤ} (i n : ℕ)
      (size : 32*(n:ℝ) ≤ R) (hi : i ≤ n)
      (h : ∀ k < i, g (k+1)=g k → (1:ℤ) ≤ s k+s (k+1)) :
      0 ≤ height R g s i ∧ height R g s i  ≤  1/32 := by
    have rp : 0<R := by linarith
    have bd (j : ℕ) (hj : j < i) : 0 ≤ increment R g s j ∧ increment R g s j ≤ R⁻¹ := by
      unfold increment; split_ifs with eq
      · exact ⟨(inv_pos.mpr (zpow_pos rp _)).le, inv_anti₀ rp (exponent_lb hR _ (h j hj eq))⟩
      · exact ⟨le_rfl,(inv_pos.mpr rp).le⟩
    constructor
    · exact Finset.sum_nonneg fun j hj => (bd j (Finset.mem_range.mp hj)).1
    · have t := Finset.sum_le_sum (s := Finset.range i) (g := fun _ => R⁻¹)
          fun j hj => (bd j (Finset.mem_range.mp hj)).2
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at t
      have e : (i:ℝ) ≤ (n:ℝ) := by exact_mod_cast hi
      have c : (i:ℝ)/R  ≤  1/32 := (div_le_iff₀ rp).2 (by linarith)
      exact t.trans (by simpa only [div_eq_mul_inv] using c)

  have chord_cases {n k : ℕ} (hk : 0<k) (hkn : k<n) {p : Fin n × Fin n} (hp : p∈chordPairs n k) :
      p.1.val<p.2.val ∧ (p.2.val=p.1.val+k ∨ p.2.val+k=p.1.val+n) := by
    obtain ⟨lt,pm⟩ := (Finset.mem_filter.mp hp).2
    have lt' : p.1.val<p.2.val := lt
    have dx := Int.emod_eq_of_lt (show 0 ≤ (p.2.val:ℤ)-p.1.val by omega)
      (show (p.2.val:ℤ)-p.1.val<(n:ℤ) by omega)
    have pos := Int.emod_eq_of_lt (show (0:ℤ) ≤ k by omega) (show (k:ℤ)<n by omega)
    have neg : (-(k:ℤ)) % n = (n:ℤ)-k := by
      have z := Int.add_emod_right (-(k:ℤ)) (n:ℤ)
      rw [←z,Int.emod_eq_of_lt (by omega) (by omega)]; omega
    refine ⟨lt',?_⟩
    rcases pm with h|h <;> unfold Int.ModEq at h
    · rw [dx,pos] at h; omega
    · rw [dx,neg] at h; omega


  have escape {d : ℕ} (hd : 1 ≤ d) {g : ℕ → Fin 5} {s : ℕ → ℤ} (P : Pattern d g s)
      (K : ℝ) : ∃ A : Matrix (Fin 2) (Fin (2*d+1)) ℝ, nearNormalized A ∧
          ∀ p ∈ chordPairs (2*d+1) d, pluckerCoordinate A p < K := by
    let n := 2*d+1
    let q : ℝ := Real.exp (-200*(n:ℝ))
    have qp : 0<q := Real.exp_pos _
    let R : ℝ := max (32*(n:ℝ)+1) (2*(|K|+1)/(q*q))
    have size := le_max_left (32*(n:ℝ)+1) (2*(|K|+1)/(q*q))
    change _ ≤ R at size
    have rn : 32*(n:ℝ) ≤ R := by linarith
    have hr : 1 ≤ R := by
      have : (0:ℝ) ≤ n := by positivity
      linarith
    have rp : 0<R := by linarith
    have big : 2*(|K|+1) ≤ R*(q*q) := (div_le_iff₀ (mul_pos qp qp)).1 (le_max_right _ _)
    let y := height R g s
    have bound (i : ℕ) (hi : i<n) : 0≤y i ∧ y i≤1/32 := by
      apply height_bound hr i n rn hi.le
      intro k hk same
      rcases P.2.2.2.1 ⟨k,by dsimp [n] at hi; omega⟩ with H | H
      · exact H.2
      · have h := H.1
        simp only at h
        rw [same] at h; omega
    let raw (i j : ℕ) := R^(s i+s j)*area (g i) (g j) (y i) (y j)
    let D (i : ℕ) := if i=2*d then raw 0 (2*d) else raw i (i+1)
    have bounds (i : ℕ) (hi : i<2*d+1) : 1/2 ≤ D i ∧ D i ≤ 100 := by
      by_cases last : i=2*d
      · subst i
        simp only [D,if_pos rfl,raw,P.2.2.1,zpow_zero,one_mul]
        exact neighbor_area (Or.inr ⟨P.1,P.2.1⟩) (bound 0 (by dsimp [n]; omega)) (bound (2*d) hi)
      · have hj : i<2*d := by omega
        simp only [D,if_neg last,raw]
        rcases P.2.2.2.1 ⟨i,hj⟩ with H | H
        · obtain ⟨same,large⟩ := H
          change g (i+1)=g i at same
          have dy : y (i+1)-y i=(R^(s i+s (i+1)))⁻¹ := by
            simpa [increment,same,y] using height_succ R g s i
          rw [same,diagonal_area,dy,mul_left_comm, mul_inv_cancel₀ (zpow_pos rp _).ne',mul_one]
          have h := xbound (g i)
          exact ⟨by linarith [h.1],h.2⟩
        · obtain ⟨next,zero⟩ := H
          change s i+s (i+1)=0 at zero
          rw [zero,zpow_zero,one_mul]
          exact neighbor_area (Or.inl next) (bound i hi) (bound (i+1) (by dsimp [n]; omega))
    obtain ⟨c,cb,edge,close⟩ := odd_gauge d D bounds
    let scale (i : ℕ) := c i * R^(s i)
    let A : Matrix (Fin 2) (Fin n) ℝ := fun k i =>
      if k=0 then scale i.val*xdir (g i.val)
      else scale i.val*(ydir (g i.val)+xdir (g i.val)*y i.val)
    have formula (i j : Fin n) :
        pluckerCoordinate A (i,j) = c i.val*c j.val*raw i.val j.val := by
      simp only [pluckerCoordinate,A,if_pos rfl, show (1:Fin 2)≠0 by decide,if_false,scale,raw,
        zpow_add₀ rp.ne',area]
      ring
    refine ⟨A,?_,?_⟩
    · intro ⟨i,j⟩ hp
      have ⟨lt,alt⟩ := chord_cases (by decide : 0<1) (show 1<n by dsimp [n]; omega) hp
      change j.val=i.val+1 ∨ j.val+1=i.val+n at alt
      rw [formula]
      rcases alt with adjacent|wrap
      · have less : i.val<2*d := by have := j.isLt; dsimp [n] at *; omega
        have eq := edge i.val (by omega)
        simpa only [adjacent,D,if_neg (show i.val≠2*d by omega)] using eq
      · have il : i.val=0 := by have := j.isLt; omega
        have jl : j.val=2*d := by dsimp [n] at wrap; omega
        have eq := edge (2*d) (by omega)
        rw [close,show D (2*d)=raw 0 (2*d) by simp [D]] at eq
        rw [il,jl,mul_comm (c 0)]; exact eq
    · intro ⟨i,j⟩ hp
      have ⟨lt,alt⟩ := chord_cases (show 0<d by omega) (show d<n by dsimp [n]; omega) hp
      have se : j.val=i.val+d ∨ j.val=i.val+d+1 := by
        change j.val=i.val+d ∨ j.val+d=i.val+n at alt; dsimp [n] at alt; omega
      have ⟨gap,high⟩ := P.2.2.2.2 i j se
      have neg := distant_area gap (bound i.val i.isLt) (bound j.val j.isLt)
      have powlb := exponent_lb hr _ high
      have ci := cb i.val i.isLt.le
      have cj := cb j.val j.isLt.le
      change q≤c i.val at ci
      change q≤c j.val at cj
      have mult := mul_le_mul ci cj qp.le (qp.trans_le ci).le
      have all := mul_le_mul mult powlb rp.le (mul_nonneg (qp.trans_le ci).le (qp.trans_le cj).le)
      have last := mul_le_mul_of_nonneg_left neg
        (mul_nonneg (mul_nonneg (qp.trans_le ci).le (qp.trans_le cj).le) (zpow_pos rp (s i.val+s j.val)).le)
      rw [formula]; dsimp only [raw]; rw [←mul_assoc]
      nlinarith [neg_abs_le K]
      
  have no_minimizer_of_pattern {d : ℕ} (hd : 1 ≤ d) {g : ℕ → Fin 5} {s : ℕ → ℤ}
      (P : Pattern d g s) (A : Matrix (Fin 2) (Fin (2*d+1)) ℝ) : ¬ minimizesFarMaximum d A := by
    rintro ⟨_,e,he,least⟩
    obtain ⟨B,norm,below⟩ := escape hd P e
    obtain ⟨u,hu,_⟩ := he.1
    obtain ⟨v,hv,mx⟩ := Finset.exists_max_image (chordPairs (2*d+1) d) (pluckerCoordinate B) ⟨u,hu⟩
    have maxB : IsGreatest (farValues d B) (pluckerCoordinate B v) := by
      refine ⟨⟨v,hv,rfl⟩,?_⟩
      rintro _ ⟨w,hw,rfl⟩
      exact mx w hw
    exact (below v hv).not_ge (least B norm _ maxB)


  have large_unbounded (d : ℕ) (hd : 8 ≤ d) (B : ℝ) :
      ∃ A : Matrix (Fin 2) (Fin (2*d+1)) ℝ, nearNormalized A ∧
         ∀ p ∈ chordPairs (2*d+1) d, pluckerCoordinate A p < B := by
    obtain ⟨_,_,h⟩ := patterns d hd
    exact escape (by omega) h B
  obtain ⟨_,_,h⟩ := patterns d hd
  exact no_minimizer_of_pattern (by omega) h A

namespace OMA.R_mo_311964_R1
open OMA.S_mo_311964

def H1 : Prop :=
  ∀ A : Matrix (Fin 2) (Fin 11) ℝ, minimizesFarMaximum 5 A →
    ∃ δ : ℝ, ∀ p ∈ chordPairs 11 5, pluckerCoordinate A p = δ

def H2 : Prop :=
  ∀ A : Matrix (Fin 2) (Fin 13) ℝ, minimizesFarMaximum 6 A →
    ∃ δ : ℝ, ∀ p ∈ chordPairs 13 6, pluckerCoordinate A p = δ

def H3 : Prop :=
  ∀ A : Matrix (Fin 2) (Fin 15) ℝ, minimizesFarMaximum 7 A →
    ∃ δ : ℝ, ∀ p ∈ chordPairs 15 7, pluckerCoordinate A p = δ

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_311964.main := by
  intro eleven thirteen fifteen d hd A hA
  by_cases large : 8 ≤ d
  · exact False.elim (large_no_minimizer d large A hA)
  have small : d ≤ 7 := by omega
  interval_cases d
  · exact ⟨1,hA.1⟩
  · exact five_minimizers A hA
  · exact seven_minimizers A hA
  · exact ⟨-1,nine_minimizers A hA⟩
  · exact eleven A hA
  · exact thirteen A hA
  · exact fifteen A hA
end OMA.R_mo_311964_R1
