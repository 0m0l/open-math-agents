import OMAStatements.S_mo_324675

open OMA.S_mo_324675

namespace OMA.P_mo_324675

theorem turn_twice (P : Pt) : turn (turn P) = P := by
  rcases P with ⟨x,y,z⟩
  simp [turn]

theorem turn_dist (P Q : Pt) : sqDist (turn P) (turn Q) = sqDist P Q := by
  simp [sqDist, dot, turn, Prod.fst_sub, Prod.snd_sub]
  ring

set_option maxHeartbeats 1000000 in
theorem parallelogram (A W B R : Pt) (t u : ℝ)
    (hm : mix A B t = mix W R u)
    (h1 : sqDist W A = sqDist R B) (h2 : sqDist W B = sqDist A R) :
    A + B = W + R := by
  let m := A + B - (W + R)
  have hu : dot m (B - A) = 0 := by
    simp only [m, dot, sqDist, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at *
    linear_combination (h2 - h1) / 2
  have hv : dot m (R - W) = 0 := by
    simp only [m, dot, sqDist, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at *
    linear_combination (h1 + h2) / 2
  have hm' : m = (1 - 2*t) • (B - A) - (1 - 2*u) • (R - W) := by
    have hX := congrArg (fun P : Pt => P.1) hm
    have hY := congrArg (fun P : Pt => P.2.1) hm
    have hZ := congrArg (fun P : Pt => P.2.2) hm
    simp only [mix, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hX hY hZ
    apply Prod.ext
    · simp only [m, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
      linear_combination 2*hX
    · apply Prod.ext
      · simp only [m, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        linear_combination 2*hY
      · simp only [m, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        linear_combination 2*hZ
  have hz : dot m m = 0 := by
    calc
      dot m m = dot m ((1 - 2*t) • (B - A) - (1 - 2*u) • (R - W)) := congrArg (dot m) hm'
      _ = (1-2*t)*dot m (B-A) - (1-2*u)*dot m (R-W) := by
        simp only [dot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      _ = 0 := by rw [hu,hv]; ring
  have hx : m.1 = 0 := by unfold dot at hz; nlinarith [sq_nonneg m.1, sq_nonneg m.2.1, sq_nonneg m.2.2]
  have hy : m.2.1 = 0 := by unfold dot at hz; nlinarith [sq_nonneg m.1, sq_nonneg m.2.1, sq_nonneg m.2.2]
  have hzz : m.2.2 = 0 := by unfold dot at hz; nlinarith [sq_nonneg m.1, sq_nonneg m.2.1, sq_nonneg m.2.2]
  have hm0 : m = 0 := Prod.ext hx (Prod.ext hy hzz)
  exact sub_eq_zero.mp hm0

end OMA.P_mo_324675

open OMA.P_mo_324675

set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_324675.main) := by
  intro H
  obtain ⟨h,p,q,hh,W,V,R,S,H⟩ := H
  dsimp only at H
  rcases H with ⟨hf,hm,a,b,c,hn,hWA,hWV,hVE,hRB,hRS,hSD,hAD,hBE,hAR,hWB,hDV,hES⟩
  rcases hm with ⟨hV,hS⟩ | ⟨hS,hR⟩
  · apply hn
    constructor
    · rw [hV,turn_dist,hWB] at hVE
      exact hVE.symm
    · rw [hS,turn_dist] at hSD
      have H : sqDist R (-h,p,q) = sqDist (-h,p,q) R := by
        simp only [sqDist,dot,Prod.fst_sub,Prod.snd_sub]
        ring
      rw [H,hAR] at hSD
      exact hSD.symm
  · have hac : a = c := by rw [hS,turn_dist,hWA] at hSD; exact hSD
    rcases hf with ⟨htop,hbot,hleft,hfront,hback,hright⟩
    obtain ⟨t,ht,u,hu,heq⟩ := htop.1
    have hpgr := parallelogram (-h,p,q) W (h,p,-q) R t u heq
      (hWA.trans (hac.trans hRB.symm)) (hWB.trans hAR.symm)
    rcases W with ⟨x,y,z⟩
    have hRx := congrArg (fun P : Pt => P.1) hpgr
    have hRy := congrArg (fun P : Pt => P.2.1) hpgr
    have hRz := congrArg (fun P : Pt => P.2.2) hpgr
    simp only [Prod.fst_add, Prod.snd_add] at hRx hRy hRz
    have hR' : R = (-x,2*p-y,-z) := by
      apply Prod.ext
      · change R.1 = -x; linarith
      · apply Prod.ext
        · change R.2.1 = 2*p-y; linarith
        · change R.2.2 = -z; linarith
    have hV' : V = (-x,y-2*p,z) := by
      have H := congrArg turn hR
      rw [turn_twice,hR'] at H
      rw [← H]
      simp [turn] <;> ring
    have hS' : S = (x,-y,-z) := hS
    have hl := hleft.2.1
    have hf := hfront.2.1
    obtain ⟨sg,hsg⟩ := htop.2.2
    have hD := hsg (turn (-h,p,q)) (by simp)
    have hE := hsg (turn (h,p,-q)) (by simp)
    rw [hV'] at hl hf hWV
    simp [side, turn, Prod.fst_sub, Prod.snd_sub] at hl hf hD hE
    have heal : p*(h*q+x*z) = 0 := by linear_combination -(hl+hf)/8
    have heaf : q*x*(y-p) = 0 := by linear_combination (hl-hf)/8
    simp [sqDist,dot,turn,Prod.fst_sub,Prod.snd_sub] at hWA hWB hWV hAD
    by_cases hp : p = 0
    · rw [hp] at hD hE
      ring_nf at hD hE
      linarith
    have he1 := (mul_eq_zero.mp heal).resolve_left hp
    by_cases hq : q = 0
    · have hz : z ≠ 0 := by
        intro hz
        simp [hq,hz] at hD
      have hx : x = 0 := by
        rw [hq, mul_zero, zero_add] at he1
        exact (mul_eq_zero.mp he1).resolve_right hz
      apply hn
      constructor
      · rw [hq,hx] at hWA hWB
        nlinarith
      · exact hac.symm.trans (by rw [hq,hx] at hWA hWB; nlinarith)
    have hx : x ≠ 0 := by
      intro hx
      rw [hx,zero_mul,add_zero] at he1
      exact hq ((mul_eq_zero.mp he1).resolve_left hh.ne')
    have hy : y = p := sub_eq_zero.mp ((mul_eq_zero.mp heaf).resolve_left (mul_ne_zero hq hx))
    rw [hy] at hWA hWB
    have hsum : h^2+z^2 = x^2+q^2+4*p^2 := by
      linear_combination (hWA + hWB - hWV - hAD)/2
    have hdiff : h*x-q*z = x^2-q^2 := by
      linear_combination (hWA-hWB-hWV+hAD)/4
    have hid : (h*x-q*z)^2+(h*q+x*z)^2 = (h^2+z^2)*(x^2+q^2) := by ring
    rw [hdiff,he1,hsum] at hid
    have hpos : 0 < p^2*(x^2+q^2) := mul_pos (sq_pos_of_ne_zero hp) (by positivity)
    have hnon : 0 ≤ x^2*q^2 := by positivity
    nlinarith only [hid,hpos,hnon]
