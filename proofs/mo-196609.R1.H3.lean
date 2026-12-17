import OMAReductions.R_mo_196609_R1

namespace OMA.R_mo_196609_R1.H3Aux

-- One inverse Pell step for the pair (ac - 1, bc - 1).
theorem pellBracket {a b c r s t : ℤ} (ha : 13 ≤ a) (hab : a < b)
    (hc : 64*b^3 < c) (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hr : r^2 = a*b-1) (hs : s^2 = a*c-1) (ht : t^2 = b*c-1) :
    ∃ e : ℤ, 1 ≤ e ∧ 16*a*b*e*(a-1)*(b-1) < c ∧ c < 16*a^2*b^2*e := by
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hab0 : 0 < a*b := mul_pos ha0 hb0
  have hc0 : 0 < c := lt_trans (by positivity) hc
  let P := 2*a*b-1
  have hP : 0 < P := by
    dsimp [P]
    nlinarith only [show 1 ≤ a*b by omega]
  have hunit : P^2 - 4*a*b*r^2 = 1 := by
    dsimp [P]
    linear_combination (-4*a*b)*hr
  let x := P*s - 2*a*r*t
  let y := P*t - 2*b*r*s
  let e := (8*a*b*r^2+1)*c - 4*(a+b)*r^2 - 4*P*r*s*t
  have hx : x^2 = a*e-1 := by
    dsimp only [x,e]
    linear_combination P^2*hs + 4*a^2*r^2*ht + (a*c-1)*hunit
  have hy : y^2 = b*e-1 := by
    dsimp only [y,e]
    linear_combination P^2*ht + 4*b^2*r^2*hs + (b*c-1)*hunit
  have hrb : r^2 ≤ b^2 := by nlinarith only [hr, mul_le_mul_of_nonneg_right hab.le hb0.le]
  have hbr : (b-a)*r^2 ≤ b^3 := calc
    (b-a)*r^2 ≤ b*b^2 := mul_le_mul (by omega) hrb (sq_nonneg r) hb0.le
    _ = _ := by ring
  have hb3 : 0 < b^3 := by positivity
  have hlarge : 2 ≤ c - 4*((b-a)*r^2) := by
    have h1 : 1 ≤ b^3 := by omega
    nlinarith only [hc, hbr, h1]
  have hxpos : 0 < x := by
    have hprod : x*(P*s+2*a*r*t) = a*c-1-4*a*(b-a)*r^2 := by
      dsimp only [x]
      linear_combination P^2*hs - 4*a^2*r^2*ht + (a*c-1)*hunit
    have hpos : 0 < x*(P*s+2*a*r*t) := by
      nlinarith only [hprod, mul_le_mul_of_nonneg_left hlarge ha0.le, ha]
    exact pos_of_mul_pos_left hpos (by positivity)
  have hypos : 0 < y := by
    have hprod : y*(P*t+2*b*r*s) = b*c-1+4*b*(b-a)*r^2 := by
      dsimp only [y]
      linear_combination P^2*ht - 4*b^2*r^2*hs + (b*c-1)*hunit
    have hpos : 0 < y*(P*t+2*b*r*s) := by
      have hc1 : 1 ≤ c := by omega
      have hb1 : 1 < b := by omega
      have hn : 0 ≤ 4*b*(b-a)*r^2 := by
        have : 0 ≤ b-a := by omega
        positivity
      nlinarith only [hprod, mul_le_mul_of_nonneg_left hc1 hb0.le, hb1, hn]
    exact pos_of_mul_pos_left hpos (by positivity)
  have he : 1 ≤ e := by
    by_contra! hn
    nlinarith only [hx, sq_nonneg x, mul_nonpos_of_nonneg_of_nonpos ha0.le (show e ≤ 0 by omega)]
  have he0 : 0 < e := by omega
  have hforward : s = P*x+2*a*r*y := by
    dsimp only [x,y]
    linear_combination -s*hunit
  let R := r*x*y
  let M := a*b*e
  have hform : c = (8*a*b*r^2+1)*e-4*(a+b)*r^2+4*P*R := by
    apply mul_left_cancel₀ ha0.ne'
    dsimp only [R]
    have hfs := congrArg (fun z : ℤ => z^2) hforward
    linear_combination -hs + hfs + P^2*hx + 4*a^2*r^2*hy + (a*e-1)*hunit
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hM0 : 0 < M := by dsimp [M]; positivity
  have hRsq : R^2 = (a*b-1)*(a*e-1)*(b*e-1) := by simp only [R,mul_pow,hr,hx,hy]
  have hRM : R ≤ M := by
    apply (sq_le_sq₀ hR0 hM0.le).mp
    calc
      R^2 = (a*b-1)*(a*e-1)*(b*e-1) := hRsq
      _ ≤ (a*b)*(a*e)*(b*e) := by
        have hxe : 0 ≤ a*e-1 := hx ▸ sq_nonneg x
        have hye : 0 ≤ b*e-1 := hy ▸ sq_nonneg y
        exact mul_le_mul (mul_le_mul (by omega) (by omega) hxe hab0.le)
          (by omega) hye (by positivity)
      _ = M^2 := by dsimp [M]; ring
  have hRlo : M-(e+a+b) ≤ R := by
    have hsum : 0 ≤ (a+b)*e := by positivity
    have hd : (M-R)*(M+R) ≤ M*(e+a+b) := by
      dsimp only [M]
      nlinarith only [hRsq, hr, sq_nonneg r, hsum]
    have hm : M*(M-R) ≤ M*(e+a+b) := calc
      _ ≤ (M-R)*(M+R) := by nlinarith only [mul_nonneg (sub_nonneg.mpr hRM) hR0]
      _ ≤ _ := hd
    have := (mul_le_mul_iff_right₀ hM0).mp hm
    omega
  have hp4 : 0 ≤ 4*P := by positivity
  have hUpper := mul_le_mul_of_nonneg_left hRM hp4
  have hLower := mul_le_mul_of_nonneg_left hRlo hp4
  dsimp only [M,P] at hUpper hLower hform
  have hUpper' : c ≤ (16*a^2*b^2-12*a*b+1)*e-4*(a+b)*r^2 := by
    nlinarith only [hUpper, hform, congrArg (fun z : ℤ => 8*a*b*e*z) hr]
  have hLower' : (16*a^2*b^2-20*a*b+5)*e-(12*a*b-8)*(a+b) ≤ c := by
    nlinarith only [hLower, hform, congrArg (fun z : ℤ => (8*a*b*e-4*(a+b))*z) hr]
  refine ⟨e, he, ?_, ?_⟩
  · have herr : 20*e+12*(a+b) < 16*e*(a+b-1) := by
      nlinarith only [mul_nonneg (show 0 ≤ e-1 by omega) (show 0 ≤ a+b by omega),
        mul_pos he0 (show 0 < a+b-9 by omega)]
    nlinarith only [hLower', mul_lt_mul_of_pos_left herr hab0,
      (show 0 ≤ 5*e+8*(a+b) by positivity)]
  · have hp12 : 0 < 12*a*b-1 := by nlinarith only [show 1 ≤ a*b by omega]
    have hn : 0 ≤ 4*(a+b)*r^2 := by positivity
    nlinarith only [hUpper', mul_pos hp12 he0, hn]

-- The descended size bounds force a square to be 2 or 3 modulo 4.
theorem squareGap {a b c e q k u v K : ℤ} (ha : 13 ≤ a) (hab : a < b) (he : 1 ≤ e)
    (hq0 : a-1 ≤ q) (hq1 : q ≤ a)
    (hcL : 16*a*b*e*(a-1)*(b-1) < c) (hcU : c < 16*a^2*b^2*e)
    (hk0 : 0 ≤ k) (hk : k^2 = q) (hu0 : 0 ≤ u) (hv0 : 0 ≤ v)
    (hu : u^2 = c+a*b-a-b) (hv : q*c-1 ≤ v^2)
    (hK : (k*u)^2-v^2 = K) (hKlo : a*b*(q-2) ≤ K) (hKhi : K ≤ a*(q-1)*(b-1)) : False := by
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hab0 : 0 < a*b := by positivity
  have he0 : 0 < e := by omega
  have hb1 : 0 < b-1 := by omega
  have hq : 0 < q := by omega
  have hq1' : 0 < q-1 := by omega
  have hq2' : 0 < q-2 := by omega
  have hq4' : 0 < q-4 := by omega
  have hK0 : 0 < K := (mul_pos hab0 hq2').trans_le hKlo
  let n := k*u-v
  let W := k*u+v
  have hKn : n*W = K := by dsimp only [n,W]; nlinarith only [hK]
  have hW0 : 0 ≤ W := by dsimp only [W]; positivity
  have hprod : 0 < n*W := by rw [hKn]; exact hK0
  have hn : 0 < n := pos_of_mul_pos_left hprod hW0
  have hWpos : 0 < W := pos_of_mul_pos_right hprod hn.le
  have hWU : W^2 ≤ 4*q*(c+a*b) := by
    have hsum : W ≤ 2*(k*u) := by dsimp only [W]; dsimp only [n] at hn; omega
    have h := (sq_le_sq₀ hW0 (by positivity : 0 ≤ 2*(k*u))).mpr hsum
    rw [mul_pow, mul_pow, hk, hu] at h
    nlinarith only [h, mul_nonneg hq.le (show 0 ≤ a+b by omega)]
  have hWL : 4*(q*c-1) ≤ W^2 := by
    have hsum : 2*v ≤ W := by dsimp only [W]; dsimp only [n] at hn; omega
    have h := (sq_le_sq₀ (by positivity : 0 ≤ 2*v) hW0).mpr hsum
    nlinarith only [h,hv]
  have hK2lo := (sq_le_sq₀ (mul_pos hab0 hq2').le hK0.le).mpr hKlo
  have hK2hi := (sq_le_sq₀ hK0.le (by positivity : 0 ≤ a*(q-1)*(b-1))).mpr hKhi
  have hK2 : n^2*W^2 = K^2 := by rw [← mul_pow, hKn]
  have hlo : (q-4)*W^2 < 64*e*K^2 := by
    have b₁ := mul_le_mul_of_nonneg_left hWU hq4'.le
    have b₂ := mul_lt_mul_of_pos_left hcU (show 0 < (q-4)*4*q by positivity)
    have hg : 0 < 64*a*b*e - q*(q-4) := by
      have hqa : q*(q-4) ≤ a*b := mul_le_mul hq1 (by omega) hq4'.le ha0.le
      have hbe := mul_le_mul_of_nonneg_left he hab0.le
      nlinarith only [hqa,hbe,hab0]
    have b₃ := mul_pos (show 0 < 4*a*b by positivity) hg
    have b₄ := mul_le_mul_of_nonneg_left hK2lo (show 0 ≤ 64*e by positivity)
    nlinarith only [b₁,b₂,b₃,b₄]
  have hhi : 64*e*K^2 < (q-1)*W^2 := by
    have b₁ := mul_le_mul_of_nonneg_left hWL hq1'.le
    have b₂ := mul_lt_mul_of_pos_left hcL (show 0 < 4*(q-1)*q by positivity)
    have b₃ := mul_le_mul_of_nonneg_left hK2hi (show 0 ≤ 64*e by positivity)
    have hInner : 1 ≤ b*q*(a-1)-a*(q-1)*(b-1) := by
      nlinarith only [mul_nonneg hb0.le (show 0 ≤ a-q by omega),
        mul_le_mul_of_nonneg_left (show 1 ≤ q-1 by omega) ha0.le, ha]
    have hpos : 0 < a*e*(b-1) := by positivity
    have hOne : 1 ≤ a*e*(b-1) := by omega
    have hbig : 1 < 16*a*e*(b-1)*(b*q*(a-1)-a*(q-1)*(b-1)) := by
      nlinarith only [mul_le_mul_of_nonneg_left hInner (show 0 ≤ 16*a*e*(b-1) by positivity), hOne]
    have b₄ := mul_pos (show 0 < 4*(q-1) by positivity) (sub_pos.mpr hbig)
    nlinarith only [b₁,b₂,b₃,b₄]
  have hWN : 64*e*n^2*W^2 = 64*e*K^2 := by rw [mul_assoc, hK2]
  rw [← hWN] at hlo hhi
  have hnl := (mul_lt_mul_iff_left₀ (sq_pos_of_pos hWpos)).mp hlo
  have hnh := (mul_lt_mul_iff_left₀ (sq_pos_of_pos hWpos)).mp hhi
  have hmod : q % 4 = 0 ∨ q % 4 = 1 := by
    rw [← hk, pow_two, Int.mul_emod]
    have h0 := Int.emod_nonneg k (by decide : (4:ℤ) ≠ 0)
    have h4 := Int.emod_lt_of_pos k (by decide : (0:ℤ) < 4)
    interval_cases h : k % 4 <;> norm_num [h]
  have hm : 64*e*n^2 = 4*(16*e*n^2) := by ring
  omega

end OMA.R_mo_196609_R1.H3Aux

theorem OMA.solution : OMA.R_mo_196609_R1.H3 := by
  intro a b c ha hab _ hc hclass _ _ _ _ _ _ h
  obtain ⟨habSq,hbcSq,hcaSq,huSq,_,hwSq⟩ := h
  obtain ⟨r,hr0,hr⟩ := OMA.R_mo_196609_R1.root habSq
  obtain ⟨t,ht0,ht⟩ := OMA.R_mo_196609_R1.root hbcSq
  obtain ⟨s,hs0,hs⟩ := OMA.R_mo_196609_R1.root hcaSq
  obtain ⟨u,hu0,hu⟩ := OMA.R_mo_196609_R1.root huSq
  rw [mul_comm c a] at hs
  have hu' : u^2 = c+a*b-a-b := by linarith only [hu]
  have ha0 : 0 ≤ a := by omega
  obtain ⟨e,he,hcl,hcu⟩ := OMA.R_mo_196609_R1.H3Aux.pellBracket ha hab hc hr0 hs0 ht0 hr hs ht
  rcases hclass with hsq | hsq
  · obtain ⟨k,hk0,hk⟩ := OMA.R_mo_196609_R1.root hsq
    apply OMA.R_mo_196609_R1.H3Aux.squareGap ha hab he (by omega : a-1 ≤ a) le_rfl
      hcl hcu hk0 hk hu0 hs0 hu' hs.symm.le (K := a*(a*b-a-b)+1)
    · rw [mul_pow,hk,hu',hs]
      ring
    · nlinarith only [mul_nonneg ha0 (show 0 ≤ b-a by omega)]
    · nlinarith only [ha]
  · obtain ⟨k,hk0,hk⟩ := OMA.R_mo_196609_R1.root hsq
    obtain ⟨w,hw0,hw⟩ := OMA.R_mo_196609_R1.root hwSq
    have hw' : (a-1)*c-1 ≤ w^2 := by nlinarith only [hw,hab]
    apply OMA.R_mo_196609_R1.H3Aux.squareGap ha hab he le_rfl (by omega : a-1 ≤ a)
      hcl hcu hk0 hk hu0 hw0 hu' hw' (K := a*(a-2)*(b-1))
    · rw [mul_pow,hk,hu',hw]
      ring
    · nlinarith only [mul_nonneg ha0 (show 0 ≤ b-a+2 by omega)]
    · have h : a-1-1 = a-2 := by ring
      rw [h]
