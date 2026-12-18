import OMAStatements.S_mo_434999

open OMA.S_mo_434999
open Set Filter Topology

namespace OMA.P_mo_434999

lemma quad_der (A b a : ℝ) :
    HasDerivAt (fun r : ℝ => A * (r-b)^2) (2*A*(a-b)) a := by
  have h : HasDerivAt (fun r : ℝ => A*(r-b)^2) (A*(2*(a-b)^1*1)) a :=
    (((hasDerivAt_id' a).sub_const b).pow 2).const_mul A
  rw [show 2*A*(a-b) = A*(2*(a-b)^1*1) by ring]
  exact h

lemma sq_bound (A M d z : ℝ) (hA : 0 < A) (hd : 0 ≤ d)
    (h : A*z^2 < M) (h' : M ≤ A*d^2) : |z| < d :=
  abs_lt_of_sq_lt_sq (lt_of_mul_lt_mul_left (h.trans_le h') hA.le) hd

end OMA.P_mo_434999

open OMA.P_mo_434999

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_434999.main := by
  intro H hH u v hu hv hsub hsup hinit t ht x
  by_contra! hbad
  let T := t+1
  have hT : 0 < T := by dsimp [T]; linarith
  let m := (u (t,x)-v (t,x))/8
  have hm : 0 < m := by dsimp [m]; linarith
  obtain ⟨huc, Bu, hBu⟩ := hu T hT
  obtain ⟨hvc, Bv, hBv⟩ := hv T hT
  let M := |Bu|+|Bv|+1
  have hM : 0 < M := by dsimp [M]; positivity
  have bound (p q : Point) (hp : p ∈ slab T) (hq : q ∈ slab T) : u p-v q < M := by
    have h1 := (abs_le.mp (hBu p hp)).2
    have h2 := (abs_le.mp (hBv q hq)).1
    dsimp [M]
    linarith only [h1,h2,le_abs_self Bu, le_abs_self Bv]
  obtain ⟨du, hdu, hU⟩ := Metric.uniformContinuousOn_iff.mp huc m hm
  obtain ⟨dv, hdv, hV⟩ := Metric.uniformContinuousOn_iff.mp hvc m hm
  let d := min (min du dv) 1
  have hd : 0 < d := by dsimp [d]; positivity
  have hdU : d ≤ du := (min_le_left _ _).trans (min_le_left _ _)
  have hdV : d ≤ dv := (min_le_left _ _).trans (min_le_right _ _)
  have hd1 : d ≤ 1 := min_le_right _ _
  let A := M/d^2+1
  have hA : 0 < A := by dsimp [A]; positivity
  have hAd : M ≤ A*d^2 := by
    dsimp [A]
    rw [add_mul, div_mul_cancel₀ _ (by positivity : d^2 ≠ 0)]
    exact le_add_of_nonneg_right (mul_nonneg zero_le_one (sq_nonneg d))
  let e := m/T
  have he : 0 < e := div_pos hm hT
  let k := M/e+1
  have hk : 0 < k := by dsimp [k]; positivity
  let g := fun r : ℝ => e*(r + Real.exp (k*(r-t)))
  have hg (r : ℝ) (hr : 0 ≤ r) : 0 ≤ g r := by dsimp [g]; positivity
  have hgt : g t = m := by
    simp [g, e, T]
    field_simp
  have hgT : M < g T := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (k*(T-t))) he.le
    have hkt : k*(T-t) = M/e+1 := by dsimp [T, k]; ring
    rw [hkt, add_assoc, show (1:ℝ)+1=2 by norm_num, mul_add,
      mul_div_cancel₀ _ he.ne'] at h
    dsimp [g]
    rw [hkt]
    nlinarith only [h, he, mul_nonneg he.le hT.le]
  have hgcd : ContDiff ℝ 1 g := by dsimp [g]; fun_prop
  have hgder (r : ℝ) : HasDerivAt g (e*(1+k*Real.exp (k*(r-t)))) r := by
    have h := ((((hasDerivAt_id' r).sub_const t).const_mul k).exp)
    rw [show e*(1+k*Real.exp (k*(r-t))) = e*(1+Real.exp (k*(r-t))*(k*1)) by ring]
    exact ((hasDerivAt_id' r).add h).const_mul e
  let L := 2*A+1
  have hL : 0 < L := by dsimp [L]; positivity
  have hHuc := (isCompact_Icc (a := -L) (b := L)).uniformContinuousOn_of_continuous hH.continuousOn
  obtain ⟨dh, hdh, hHh⟩ := Metric.uniformContinuousOn_iff.mp hHuc e he
  let θ := min (dh/2) (1/2)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ1 : θ ≤ 1/2 := min_le_right _ _
  have hθh : θ ≤ dh/2 := min_le_left _ _
  let δ := min (m/(x^2+1)) (θ^2/(4*M+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hxδ : δ*(x^2+1) ≤ m := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hMδ : δ*(4*M+1) ≤ θ^2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let R := |x| + Real.sqrt (M/δ) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hxR : |x| < R := by dsimp [R]; linarith only [Real.sqrt_nonneg (M/δ)]
  let K : Set Point := Icc 0 T ×ˢ Icc (-R) R
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have subK : K ⊆ slab T := fun _ hp => ⟨hp.1, mem_univ _⟩
  have htK : (t,x) ∈ K := ⟨⟨ht, by dsimp [T]; linarith⟩, abs_le.mp hxR.le⟩
  let P := fun p q : Point => A*(p.1-q.1)^2 + A*(p.2-q.2)^2 +
      g p.1 + g q.1 + δ*p.2^2 + δ*q.2^2
  have hPcd (q : Point) : ContDiff ℝ 1 (fun p => P p q) := by dsimp [P]; fun_prop
  have hPsym (p q : Point) : P p q = P q p := by dsimp [P]; ring
  have hPderT (p q : Point) : HasDerivAt (fun r => P (r,p.2) q)
      (2*A*(p.1-q.1) + e*(1+k*Real.exp (k*(p.1-t)))) p.1 := by
    have heq : (fun r : ℝ => P (r,p.2) q) =
        (fun r : ℝ => (A*(r-q.1)^2 + A*(p.2-q.2)^2) + g r +
          (g q.1 + δ*p.2^2 + δ*q.2^2)) := by
      funext r
      dsimp [P]
      ring
    rw [heq]
    exact (((quad_der A q.1 p.1).add_const (A*(p.2-q.2)^2)).add (hgder p.1)).add_const
      (g q.1 + δ*p.2^2 + δ*q.2^2)
  have hPderX (p q : Point) : HasDerivAt (fun r => P (p.1,r) q)
      (2*A*(p.2-q.2)+2*δ*p.2) p.2 := by
    have heq : (fun r : ℝ => P (p.1,r) q) =
        (fun r : ℝ => A*(r-q.2)^2 + δ*r^2 +
          (A*(p.1-q.1)^2 + g p.1 + g q.1 + δ*q.2^2)) := by
      funext r
      dsimp [P]
      ring
    rw [heq]
    have h : HasDerivAt (fun r : ℝ => δ*r^2) (2*δ*p.2) p.2 := by
      simpa only [sub_zero] using quad_der δ 0 p.2
    exact ((quad_der A q.2 p.2).add h).add_const
      (A*(p.1-q.1)^2 + g p.1 + g q.1 + δ*q.2^2)
  let F := fun w : Point × Point => u w.1 - v w.2 - P w.1 w.2
  have hF : ContinuousOn F (K ×ˢ K) := by
    have h1 : ContinuousOn (fun w : Point × Point => u w.1) (K ×ˢ K) :=
      huc.continuousOn.comp continuous_fst.continuousOn (fun _ hw => subK hw.1)
    have h2 : ContinuousOn (fun w : Point × Point => v w.2) (K ×ˢ K) :=
      hvc.continuousOn.comp continuous_snd.continuousOn (fun _ hw => subK hw.2)
    have h3 : Continuous (fun w : Point × Point => P w.1 w.2) := by
      dsimp [P]; fun_prop
    exact (h1.sub h2).sub h3.continuousOn
  obtain ⟨⟨p,q⟩, hpq, hmax⟩ := (hK.prod hK).exists_isMaxOn ⟨((t,x),(t,x)), htK, htK⟩ hF
  have hp : p ∈ K := hpq.1
  have hq : q ∈ K := hpq.2
  have hpT : p.1 ∈ Icc 0 T := hp.1
  have hqT : q.1 ∈ Icc 0 T := hq.1
  have hpS := subK hp
  have hqS := subK hq
  have hmax0 := hmax (show ((t,x),(t,x)) ∈ K ×ˢ K from ⟨htK,htK⟩)
  change F ((t,x),(t,x)) ≤ F (p,q) at hmax0
  have hmrel : u (t,x)-v (t,x) = 8*m := by dsimp [m]; ring
  have hcost : δ*x^2 ≤ m := by nlinarith only [hxδ, hδ]
  have hdiag : F ((t,x),(t,x)) = u (t,x)-v (t,x)-(2*m+2*δ*x^2) := by
    simp [F,P,hgt] <;> ring
  rw [hdiag] at hmax0
  have hF0 : 2*m < F (p,q) := by linarith only [hmax0, hmrel, hcost, hm]
  have huvb := bound p q hpS hqS
  have hg1 := hg p.1 hpT.1
  have hg2 := hg q.1 hqT.1
  have n1 := mul_nonneg hA.le (sq_nonneg (p.1-q.1))
  have n2 := mul_nonneg hA.le (sq_nonneg (p.2-q.2))
  have n3 := mul_nonneg hδ.le (sq_nonneg p.2)
  have n4 := mul_nonneg hδ.le (sq_nonneg q.2)
  have hf : 2*m < u p-v q-(A*(p.1-q.1)^2 + A*(p.2-q.2)^2 + g p.1 + g q.1 +
      δ*p.2^2 + δ*q.2^2) := hF0
  have htpen : A*(p.1-q.1)^2 < M := by linarith only [hf, huvb, hm, hg1, hg2, n2,n3,n4]
  have hxpen : A*(p.2-q.2)^2 < M := by linarith only [hf, huvb, hm, hg1, hg2, n1,n3,n4]
  have hpδ : δ*p.2^2 < M := by linarith only [hf, huvb, hm, hg1, hg2, n1,n2,n4]
  have hqδ : δ*q.2^2 < M := by linarith only [hf, huvb, hm, hg1, hg2, n1,n2,n3]
  have hg1M : g p.1 < M := by linarith only [hf, huvb, hm, hg2, n1,n2,n3,n4]
  have hg2M : g q.1 < M := by linarith only [hf, huvb, hm, hg1, n1,n2,n3,n4]
  have hgap : 2*m < u p-v q := by linarith only [hf, hg1,hg2,n1,n2,n3,n4]
  have hdt := sq_bound A M d (p.1-q.1) hA hd.le htpen hAd
  have hdx := sq_bound A M d (p.2-q.2) hA hd.le hxpen hAd
  have hdist : dist p q < d := by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt hdt hdx
  have hp0 : 0 < p.1 := by
    by_contra! hn
    have hz : p.1 = 0 := le_antisymm hn hpT.1
    have hh := hV p hpS q hqS (hdist.trans_le hdV)
    have hi : u p ≤ v p := by
      obtain ⟨a,b⟩ := p
      change a = 0 at hz
      subst a
      exact hinit b
    rw [Real.dist_eq] at hh
    linarith only [hi, hgap, hm, (abs_lt.mp hh).2]
  have hq0 : 0 < q.1 := by
    by_contra! hn
    have hz : q.1 = 0 := le_antisymm hn hqT.1
    have hh := hU p hpS q hqS (hdist.trans_le hdU)
    have hi : u q ≤ v q := by
      obtain ⟨a,b⟩ := q
      change a = 0 at hz
      subst a
      exact hinit b
    rw [Real.dist_eq] at hh
    linarith only [hi, hgap, hm, (abs_lt.mp hh).2]
  have hp1 : p.1 < T := by
    by_contra! hn
    have hh : p.1 = T := le_antisymm hpT.2 hn
    rw [hh] at hg1M
    exact (not_lt_of_ge hg1M.le) hgT
  have hq1 : q.1 < T := by
    by_contra! hn
    have hh : q.1 = T := le_antisymm hqT.2 hn
    rw [hh] at hg2M
    exact (not_lt_of_ge hg2M.le) hgT
  have space (z : ℝ) (hz : δ*z^2 < M) : |z| < R := by
    have h := sq_bound δ M (Real.sqrt (M/δ)) z hδ (Real.sqrt_nonneg _) hz (by
      rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hδ.ne'])
    dsimp [R]
    linarith only [h,abs_nonneg x]
  have hpN : K ∈ 𝓝 p := prod_mem_nhds (Icc_mem_nhds hp0 hp1)
    (Icc_mem_nhds (abs_lt.mp (space p.2 hpδ)).1 (abs_lt.mp (space p.2 hpδ)).2)
  have hqN : K ∈ 𝓝 q := prod_mem_nhds (Icc_mem_nhds hq0 hq1)
    (Icc_mem_nhds (abs_lt.mp (space q.2 hqδ)).1 (abs_lt.mp (space q.2 hqδ)).2)
  have hup : IsLocalMax (fun z => u z - P z q) p := by
    apply IsMaxOn.isLocalMax _ hpN
    intro z hz
    have hh := hmax (show (z,q) ∈ K ×ˢ K from ⟨hz,hq⟩)
    change F (z,q) ≤ F (p,q) at hh
    dsimp [F] at hh
    change u z - P z q ≤ u p - P p q
    linarith only [hh]
  have hvq : IsLocalMin (fun z => v z - (-P z p)) q := by
    apply IsMinOn.isLocalMin _ hqN
    intro z hz
    have hh := hmax (show (p,z) ∈ K ×ˢ K from ⟨hp,hz⟩)
    change F (p,z) ≤ F (p,q) at hh
    dsimp [F] at hh
    rw [hPsym p z, hPsym p q] at hh
    change v q - (-P q p) ≤ v z - (-P z p)
    linarith only [hh]
  have hsu := hsub p hp0 _ (hPcd q) hup
  have hsv := hsup q hq0 _ (hPcd p).neg hvq
  rw [(hPderT p q).deriv, (hPderX p q).deriv] at hsu
  have hdvT : deriv (fun r => -P (r,q.2) p) q.1 =
      -(2*A*(q.1-p.1)+e*(1+k*Real.exp (k*(q.1-t)))) :=
    ((hPderT q p).neg).deriv
  have hdvX : deriv (fun r => -P (q.1,r) p) q.2 =
      -(2*A*(q.2-p.2)+2*δ*q.2) :=
    ((hPderX q p).neg).deriv
  rw [hdvT, hdvX] at hsv
  let a := 2*A*(p.2-q.2)+2*δ*p.2
  let b := 2*A*(p.2-q.2)-2*δ*q.2
  have small (z : ℝ) (hz : δ*z^2 < M) : |2*δ*z| < θ := by
    apply abs_lt_of_sq_lt_sq _ hθ.le
    have hh := mul_lt_mul_of_pos_left hz (show 0 < 4*δ by positivity)
    nlinarith only [hh, hMδ, hδ]
  have hpa := abs_lt.mp (small p.2 hpδ)
  have hqb := abs_lt.mp (small q.2 hqδ)
  have hbase := abs_lt.mp (hdx.trans_le hd1)
  have hbase1 := mul_lt_mul_of_pos_left hbase.1 (show 0 < 2*A by positivity)
  have hbase2 := mul_lt_mul_of_pos_left hbase.2 (show 0 < 2*A by positivity)
  have ha : a ∈ Icc (-L) L := by dsimp [a,L]; constructor <;> linarith only [hpa.1,hpa.2,hbase1,hbase2,hθ1]
  have hb : b ∈ Icc (-L) L := by dsimp [b,L]; constructor <;> linarith only [hqb.1,hqb.2,hbase1,hbase2,hθ1]
  have hab : dist a b < dh := by
    rw [Real.dist_eq]
    apply abs_lt.mpr
    dsimp [a,b]
    constructor <;> linarith only [hpa.1,hpa.2,hqb.1,hqb.2,hθh]
  have hHab := hHh a ha b hb hab
  rw [Real.dist_eq] at hHab
  have he1 : 0 ≤ e*(k*Real.exp (k*(p.1-t))) := by positivity
  have he2 : 0 ≤ e*(k*Real.exp (k*(q.1-t))) := by positivity
  change 2*A*(p.1-q.1)+e*(1+k*Real.exp (k*(p.1-t)))+H a ≤ 0 at hsu
  have hsv' : 0 ≤ -(2*A*(q.1-p.1)+e*(1+k*Real.exp (k*(q.1-t))))+H b := by
    have h : -(2*A*(q.2-p.2)+2*δ*q.2) = b := by dsimp [b]; ring
    rwa [h] at hsv
  linarith only [hsu, hsv', he, he1, he2, (abs_lt.mp hHab).1]
