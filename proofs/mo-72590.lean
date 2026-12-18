import OMAStatements.S_mo_72590

namespace DiskCharges
open OMA.S_mo_72590 Set Metric MeasureTheory Filter
open scoped Topology ENNReal ComplexConjugate

private abbrev P := {z : ℂ // rationalPoint z ∧ z ≠ 0 ∧ ‖z‖ < 1}

private lemma rat_inv {z : ℂ} (h : rationalPoint z) : rationalPoint z⁻¹ := by
  obtain ⟨a,b,rfl⟩ := h
  refine ⟨a/(a^2+b^2),-b/(a^2+b^2),?_⟩
  apply Complex.ext <;> simp only [Complex.inv_re,Complex.inv_im,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_I_re,Complex.mul_I_im,Complex.ratCast_re,Complex.ratCast_im,neg_zero,add_zero,zero_add] <;> push_cast <;> ring

private noncomputable def invEquiv : P ≃ poles where
  toFun z := ⟨(z:ℂ)⁻¹,rat_inv z.2.1,by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr z.2.2.1)).mpr z.2.2.2⟩
  invFun z := ⟨(z:ℂ)⁻¹,rat_inv z.2.1,inv_ne_zero (norm_pos_iff.mp (zero_lt_one.trans z.2.2)),by
    rw [norm_inv]; exact (inv_lt_one₀ (zero_lt_one.trans z.2.2)).mpr z.2.2⟩
  left_inv _ := Subtype.ext (inv_inv _)
  right_inv _ := Subtype.ext (inv_inv _)

private instance : Countable P := by
  have he : {z : ℂ | rationalPoint z} = range (fun p : ℚ×ℚ => (p.1:ℂ)+(p.2:ℂ)*Complex.I) := by
    ext z; constructor
    · rintro ⟨a,b,h⟩; exact ⟨(a,b),h.symm⟩
    · rintro ⟨⟨a,b⟩,rfl⟩; exact ⟨a,b,rfl⟩
  exact ((countable_range _ : (range (fun p : ℚ×ℚ => (p.1:ℂ)+(p.2:ℂ)*Complex.I)).Countable).mono
    (fun z hz => he ▸ (show rationalPoint z from hz.1))).to_subtype

private instance : Infinite P := by
  let f (n : ℕ) : P := ⟨((1/((n:ℚ)+2):ℚ):ℂ),⟨1/((n:ℚ)+2),0,by simp⟩,by exact_mod_cast (show (1/((n:ℚ)+2)) ≠ 0 by positivity),
    by rw [← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs]; push_cast
       rw [abs_of_pos (by positivity),div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  apply Infinite.of_injective f
  intro n m e
  have h := congrArg (fun w : P => (w:ℂ)) e
  change ((1/((n:ℚ)+2):ℚ):ℂ) = ((1/((m:ℚ)+2):ℚ):ℂ) at h
  have h' : 1/((n:ℚ)+2) = 1/((m:ℚ)+2) := by exact_mod_cast h
  simpa only [one_div,inv_inj,add_left_inj,Nat.cast_inj] using h'

private lemma rat_near (x : ℂ) {δ : ℝ} (h : 0<δ) :
    ∃ z : ℂ, rationalPoint z ∧ z ≠ 0 ∧ dist z x < δ := by
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (show x.re < x.re+δ/3 by linarith)
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (show x.im < x.im+δ/3 by linarith)
  obtain ⟨b',hb₁,hb₂⟩ := exists_rat_btwn hb'
  let q := if b=0 then b' else b
  have hq : q ≠ 0 ∧ x.im < (q:ℝ) ∧ (q:ℝ)<x.im+δ/3 := by
    by_cases e : b=0
    · simp only [q,if_pos e]; exact ⟨by intro he; simp [he,e] at hb₁,hb.trans hb₁,hb₂⟩
    · simpa [q,e] using And.intro e (And.intro hb hb')
  refine ⟨(a:ℂ)+(q:ℂ)*Complex.I,⟨a,q,rfl⟩,?_,?_⟩
  · intro he
    have hv := congrArg Complex.im he
    simp at hv
    exact hq.1 hv
  · rw [dist_eq_norm]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
    simp only [Complex.sub_re,Complex.add_re,Complex.ratCast_re,Complex.mul_I_re,Complex.ratCast_im,neg_zero,add_zero,
      Complex.sub_im,Complex.add_im,Complex.mul_I_im,zero_add]
    rw [abs_of_pos (sub_pos.mpr ha),abs_of_pos (sub_pos.mpr hq.2.1)]
    linarith [hq.2.2]

private lemma rot_moment (R : ℝ) (k : ℕ) (hk : k ≠ 0) :
    (∫ z in closedBall (0:ℂ) R, z^k) = 0 := by
  let u := Circle.exp (Real.pi/k)
  let e := rotation u
  have hζ : (u:ℂ)^k = -1 := by
    rw [show (u:ℂ) = Complex.exp (((Real.pi/k:ℝ):ℂ)*Complex.I) from rfl,← Complex.exp_nat_mul]
    convert Complex.exp_pi_mul_I using 2
    push_cast; field_simp
  have he : e ⁻¹' closedBall 0 R = closedBall 0 R := by
    ext z; change dist (e z) 0 ≤ R ↔ dist z 0 ≤ R
    simp only [dist_zero_right,e.norm_map]
  have hh := e.measurePreserving.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding (fun z : ℂ => z^k) (closedBall 0 R)
  rw [he] at hh
  simp only [e,rotation_apply,mul_pow,hζ,neg_one_mul,integral_neg] at hh
  exact neg_eq_self.mp hh

private lemma disk_moment (c : ℂ) (r : ℝ) (k : ℕ) :
    (∫ z in closedBall c r, z^k) = (volume.real (closedBall c r):ℂ)*c^k := by
  let e := Homeomorph.addRight c
  have he : e ⁻¹' closedBall c r = closedBall 0 r := by ext z; simp [e,Metric.mem_closedBall,dist_eq_norm]
  have hh := (measurePreserving_add_right (volume : Measure ℂ) c).setIntegral_preimage_emb
    e.measurableEmbedding (fun z : ℂ => z^k) (closedBall c r)
  change (∫ z in e ⁻¹' closedBall c r, (z+c)^k) = _ at hh
  rw [he] at hh
  rw [← hh]
  simp_rw [add_pow,integral_finsetSum _ (fun i _ => (show Continuous (fun z : ℂ => z^i*c^(k-i)*(k.choose i:ℂ)) by fun_prop).continuousOn.integrableOn_compact (isCompact_closedBall ..))]
  simp_rw [integral_mul_const]
  rw [Finset.sum_eq_single 0]
  · simp [setIntegral_const,Measure.real,Complex.volume_closedBall,Complex.real_smul]
  · intro b _ hb; rw [rot_moment _ _ hb]; simp
  · simp

private structure Disk where
  center : ℂ
  rad : ℝ

private def body (d : Disk) := closedBall d.center d.rad

private lemma paving (U : Set ℂ) (hU : IsOpen U) :
    ∃ C : Set Disk, C.Countable ∧ C.PairwiseDisjoint body ∧
      (∀ d ∈ C, rationalPoint d.center ∧ d.center ≠ 0 ∧ 0 < d.rad ∧ body d ⊆ U) ∧
      volume (U \ ⋃ d ∈ C, body d) = 0 := by
  let I := ℂ × Disk
  let t : Set I := {p | rationalPoint p.2.center ∧ p.2.center ≠ 0 ∧ 0<p.2.rad ∧
    dist p.1 p.2.center ≤ p.2.rad ∧ body p.2 ⊆ U}
  obtain ⟨S,hst,hcount,hdis,hcover⟩ := Vitali.exists_disjoint_covering_ae volume U t 36
    (fun p : I => 2*p.2.rad) Prod.fst (fun p : I => body p.2) (by
      rintro ⟨x,c⟩ ⟨_,_,hr,hd,_⟩ y hy
      exact mem_closedBall.mpr (by linarith [dist_triangle y c.center x,dist_comm x c.center,mem_closedBall.mp hy]))
    (by
      rintro ⟨x,c⟩ ⟨_,_,hr,_,_⟩
      simp only [body,Complex.volume_closedBall]
      rw [show 3*(2*c.rad)=6*c.rad by ring,ENNReal.ofReal_mul (by norm_num)]
      norm_num; ring_nf; rfl)
    (fun p hp => ⟨p.2.center, ball_subset_interior_closedBall (mem_ball_self hp.2.2.1)⟩)
    (fun _ _ => isClosed_closedBall) (by
      intro x hx ε hε
      obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp hU x hx
      let r := min δ ε/4
      have hr : 0<r := div_pos (lt_min hδ hε) (by norm_num)
      obtain ⟨c,hc,hc',hc''⟩ := rat_near x hr
      refine ⟨(x,⟨c,r⟩),⟨hc,hc',hr,(dist_comm x c ▸ hc''.le),?_⟩,?_,rfl⟩
      · intro y hy
        apply hd
        have hy' : dist y c ≤ r := mem_closedBall.mp hy
        have hδ' : 4*r ≤ δ := by dsimp [r]; linarith [min_le_left δ ε]
        exact mem_ball.mpr (by linarith [dist_triangle y c x])
      · dsimp [r]; linarith [min_le_right δ ε])
  refine ⟨Prod.snd '' S,hcount.image _,?_,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ h
    exact hdis hp hq (fun he => h (congrArg Prod.snd he))
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨(hst hp).1,(hst hp).2.1,(hst hp).2.2.1,(hst hp).2.2.2.2⟩
  · simpa only [biUnion_image] using hcover

private lemma area (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall c r) = r^2*Real.pi := by
  simp [Measure.real,Complex.volume_closedBall,ENNReal.toReal_ofReal hr,NNReal.coe_real_pi]

private structure Quad (a b : P) (r R : ℝ) where
  m : P → ℝ
  nonneg : ∀ p, 0 ≤ m p
  at_a : m a = r^2*Real.pi
  at_b : m b = r^2*Real.pi
  total : HasSum m (R^2*Real.pi)
  moment : ∀ k : ℕ, HasSum (fun p => (m p:ℂ)*(p:ℂ)^(k+1)) 0
  support : ∀ p, m p ≠ 0 → ‖(p:ℂ)‖ ≤ R
  apart : ∀ p, m p ≠ 0 → p ≠ b → r ≤ dist (p:ℂ) b

private lemma quadrature (a b : P) {r R : ℝ} (hr : 0 < r) (hR : R < 1)
    (ha : ‖(a:ℂ)‖+r < R) (hb : ‖(b:ℂ)‖+r < R) (hab : 2*r < dist (a:ℂ) b) :
    Nonempty (Quad a b r R) := by
  classical
  let A : Disk := ⟨a,r⟩
  let B : Disk := ⟨b,r⟩
  let U := ball (0:ℂ) R \ (body A ∪ body B)
  have hAB : Disjoint (body A) (body B) := by
    apply Set.disjoint_left.mpr
    intro x h h'
    have h₁ : dist x (a:ℂ) ≤ r := h
    have h₂ : dist x (b:ℂ) ≤ r := h'
    linarith [dist_triangle (a:ℂ) x (b:ℂ),dist_comm (a:ℂ) x]
  have within (p : ℂ) (h : ‖p‖+r<R) : closedBall p r ⊆ ball 0 R := by
    intro y hy
    rw [mem_ball,dist_zero_right]
    linarith [(show ‖y‖ ≤ dist y p + ‖p‖ by simpa using dist_triangle y p 0),mem_closedBall.mp hy]
  obtain ⟨S,hcnt,hdis,hok,hcover⟩ := paving U (isOpen_ball.sdiff (isClosed_closedBall.union isClosed_closedBall))
  let C := insert A (insert B S)
  have hinfo (i : C) : rationalPoint i.val.center ∧ i.val.center ≠ 0 ∧
      0 < i.val.rad ∧ body i.val ⊆ ball 0 R := by
    rcases i.property with h|h|h
    · rw [h]; exact ⟨a.2.1,a.2.2.1,hr,within _ ha⟩
    · rw [h]; exact ⟨b.2.1,b.2.2.1,hr,within _ hb⟩
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := hok _ h
      exact ⟨h₁,h₂,h₃,h₄.trans sdiff_subset⟩
  have interA (i : Disk) (h : i ∈ S) : Disjoint (body A) (body i) := Set.disjoint_left.mpr
    fun _ hx hy => ((hok _ h).2.2.2 hy).2 (Or.inl hx)
  have interB (i : Disk) (h : i ∈ S) : Disjoint (body B) (body i) := Set.disjoint_left.mpr
    fun _ hx hy => ((hok _ h).2.2.2 hy).2 (Or.inr hx)
  have hd : C.PairwiseDisjoint body := by
    rintro i (rfl|rfl|hi) j (rfl|rfl|hj) hij
    all_goals first | exact (hij rfl).elim | exact hAB | exact hAB.symm |
      exact interA _ hj | exact interB _ hj | exact (interA _ hi).symm |
      exact (interB _ hi).symm | exact hdis hi hj hij
  letI : Countable C := (hcnt.insert B |>.insert A).to_subtype
  have hcent (i : C) : i.val.center ∈ body i.val := mem_closedBall_self (hinfo i).2.2.1.le
  let center (i : C) : P := ⟨i.val.center,(hinfo i).1,(hinfo i).2.1,
    (show ‖i.val.center‖<R by simpa using (hinfo i).2.2.2 (hcent i)).trans hR⟩
  have inj : Function.Injective center := by
    intro i j h
    by_contra hn
    have he : i.val.center = j.val.center := congrArg Subtype.val h
    exact Set.disjoint_left.mp (hd i.2 j.2 (Subtype.val_injective.ne hn)) (hcent i) (he ▸ hcent j)
  let w (i : C) := volume.real (body i.val)
  let m := Function.extend center w (fun _ => 0)
  have hzw (p : P) (hp : p ∉ range center) : m p = 0 := Function.extend_apply' _ _ _ hp
  have hmw (i : C) : m (center i) = w i := inj.extend_apply .. 
  have hdis' : Pairwise (Function.onFun Disjoint (fun i : C => body i.val)) :=
    fun i j hij => hd i.2 j.2 (Subtype.val_injective.ne hij)
  have hset : (⋃ i : C, body i.val) =ᵐ[volume] closedBall 0 R := by
    apply EventuallyLE.antisymm
    · exact (iUnion_subset fun i => ((hinfo i).2.2.2).trans ball_subset_closedBall).eventuallyLE
    · have hc : (closedBall (0:ℂ) R) ≤ᵐ[volume] ball 0 R := ae_le_set.mpr (by
        rw [closedBall_sdiff_ball]; exact Measure.addHaar_sphere volume _ _)
      have hu := ae_le_set.mpr hcover
      filter_upwards [hc,hu] with x hx hy
      intro hx'
      have hxb := hx hx'
      by_cases hA : x∈body A
      · exact mem_iUnion.mpr ⟨⟨A,Or.inl rfl⟩,hA⟩
      by_cases hB : x∈body B
      · exact mem_iUnion.mpr ⟨⟨B,Or.inr (Or.inl rfl)⟩,hB⟩
      obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hy ⟨hxb,not_or.mpr ⟨hA,hB⟩⟩)
      exact mem_iUnion.mpr ⟨⟨i,Or.inr (Or.inr hi)⟩,hxi⟩
  have hmom (k : ℕ) : HasSum (fun p : P => (m p:ℂ)*(p:ℂ)^k)
      ((volume.real (closedBall (0:ℂ) R):ℂ)*(0:ℂ)^k) := by
    apply (inj.hasSum_iff (fun p hp => by simp [hzw p hp])).mp
    have hi := hasSum_integral_iUnion (μ := (volume : Measure ℂ)) (f := fun z : ℂ => z^k)
      (fun i : C => (show MeasurableSet (body i.val) from measurableSet_closedBall)) hdis'
      (((continuous_id.pow k).continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) R)).mono_set
        (iUnion_subset fun i => ((hinfo i).2.2.2).trans ball_subset_closedBall))
    rw [setIntegral_congr_set hset,disk_moment] at hi
    change HasSum (fun i : C => (m (center i):ℂ)*i.val.center^k) _
    simp_rw [hmw]
    simpa only [w,body,disk_moment] using hi
  have get (p : P) (hp : m p ≠ 0) : ∃ i, center i = p := by
    by_contra h; exact hp (hzw _ h)
  let a' : C := ⟨A,Or.inl rfl⟩
  let b' : C := ⟨B,Or.inr (Or.inl rfl)⟩
  refine ⟨⟨m,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro p
    by_cases hp : m p = 0
    · rw [hp]
    · obtain ⟨i,rfl⟩ := get p hp; rw [hmw]; exact ENNReal.toReal_nonneg
  · exact (hmw a').trans (area _ hr.le)
  · exact (hmw b').trans (area _ hr.le)
  · have hr' : 0≤R := by linarith [norm_nonneg (a:ℂ)]
    simpa only [pow_zero,mul_one,area _ hr',Complex.hasSum_ofReal] using hmom 0
  · intro k; simpa using hmom (k+1)
  · intro p hp
    obtain ⟨i,rfl⟩ := get p hp
    exact (show ‖i.val.center‖<R by simpa using (hinfo i).2.2.2 (hcent i)).le
  · intro p hp hpb
    obtain ⟨i,rfl⟩ := get p hp
    have hne : i ≠ b' := fun h => hpb (congrArg center h)
    have hn := Set.disjoint_left.mp (hdis' hne) (hcent i)
    change r ≤ dist i.val.center (b:ℂ)
    exact le_of_lt (lt_of_not_ge hn)

private noncomputable def extVal (v : ℝ) (p : P) : ℂ := (v:ℂ)*(p:ℂ)/((p:ℂ)-v)
private noncomputable def distPole (p : P) : ℝ := ‖(p:ℂ)⁻¹‖-1
private lemma distPole_pos (p : P) : 0 < distPole p := sub_pos.mpr (invEquiv p).2.2

private structure Block (v : ℝ) (a : P) where
  m : P → ℝ
  nonneg : ∀ p, 0 ≤ m p
  at_a : 0 < m a
  mass : Summable m
  rapid : ∀ k : ℕ, Summable (fun p => m p/(distPole p)^(k+1))
  moment : ∀ k : ℕ, HasSum (fun p => (m p:ℂ)*(p:ℂ)^(k+1)) 0
  extNorm : Summable (fun p => m p*‖extVal v p‖)
  extPos : 0 < (∑' p, (m p:ℂ)*extVal v p).re

private lemma not_rat_real {v : ℝ} (hv : Irrational v) : ¬ rationalPoint (v:ℂ) := by
  rintro ⟨q,t,h⟩
  have e := congrArg Complex.re h
  exact hv ⟨q,by simpa using e.symm⟩

set_option maxHeartbeats 1000000 in
private lemma block (v : ℝ) (hv₀ : 0<v) (hv₁ : v<1) (hv : Irrational v) (a : P) :
    Nonempty (Block v a) := by
  classical
  let R := (1+max ‖(a:ℂ)‖ v)/2
  have hR : R<1 := by dsimp [R]; linarith [max_lt a.2.2.2 hv₁]
  have hR₀ : 0<R := by dsimp [R]; linarith [le_max_right ‖(a:ℂ)‖ v]
  have hD : 0 < dist (a:ℂ) (v:ℂ) := dist_pos.mpr fun h => not_rat_real hv (h ▸ a.2.1)
  obtain ⟨r,hr,hr'⟩ := exists_between (show 0 < min 1 (min ((R-‖(a:ℂ)‖)/4) (min ((R-v)/4) (dist (a:ℂ) (v:ℂ)/8))) by
    apply lt_min zero_lt_one; apply lt_min
    · dsimp [R]; linarith [le_max_left ‖(a:ℂ)‖ v,a.2.2.2]
    · apply lt_min
      · dsimp [R]; linarith [le_max_right ‖(a:ℂ)‖ v]
      · positivity)
  simp only [lt_min_iff] at hr'
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show v < v + min (r/2) (r^3*v^2/8) by
    have : 0 < min (r/2) (r^3*v^2/8) := lt_min (by positivity) (by positivity)
    linarith)
  have hsmall : (q:ℝ)-v < r/2 := by linarith [min_le_left (r/2) (r^3*v^2/8)]
  have htiny : (q:ℝ)-v < r^3*v^2/8 := by linarith [min_le_right (r/2) (r^3*v^2/8)]
  have hq₀ : 0<(q:ℝ) := hv₀.trans hq
  let b : P := ⟨(q:ℂ),⟨q,0,by simp⟩,by exact_mod_cast hq₀.ne',by
    rw [← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq₀]; linarith [hr'.2.2.1]⟩
  have hnorm : ‖(b:ℂ)‖ = (q:ℝ) := by change ‖((q:ℝ):ℂ)‖ = _; simp [abs_of_pos hq₀]
  have hdv : dist (b:ℂ) (v:ℂ) = (q:ℝ)-v := by
    change dist ((q:ℝ):ℂ) (v:ℂ) = _; rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hq)]
  obtain ⟨Q⟩ := quadrature a b hr hR (by linarith [hr'.2.1]) (by rw [hnorm]; linarith [hr'.2.2.1])
    (by linarith [dist_triangle (a:ℂ) (b:ℂ) (v:ℂ),hr'.2.2.2])
  have val_b : extVal v b = ((v*q/((q:ℝ)-v):ℝ):ℂ) := by unfold extVal; push_cast; rfl
  have val_le (p : P) (hm : Q.m p ≠ 0) (hp : p ≠ b) : ‖extVal v p‖ ≤ 2/r := by
    have hd := Q.apart p hm hp
    have hdist : r/2 ≤ dist (p:ℂ) (v:ℂ) := by linarith [dist_triangle (p:ℂ) (v:ℂ) (b:ℂ),dist_comm (v:ℂ) (b:ℂ)]
    have hP : 0 < dist (p:ℂ) (v:ℂ) := by linarith
    rw [extVal,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv₀,← dist_eq_norm,div_le_div_iff₀ hP hr]
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_one₀ hv₁.le (norm_nonneg _) p.2.2.2.le) hr.le]
  have extN : Summable (fun p => Q.m p*‖extVal v p‖) := by
    apply Summable.of_nonneg_of_le (fun p => mul_nonneg (Q.nonneg p) (norm_nonneg _)) _ (Q.total.summable.mul_right (max (2/r) ‖extVal v b‖))
    intro p
    by_cases hm : Q.m p = 0
    · simp [hm]
    apply mul_le_mul_of_nonneg_left _ (Q.nonneg p)
    by_cases hp : p=b
    · subst p; exact le_max_right ..
    · exact (val_le p hm hp).trans (le_max_left ..)
  have hext : Summable (fun p => (Q.m p:ℂ)*extVal v p) := by
    apply Summable.of_norm
    simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Q.nonneg _)] using extN
  refine ⟨⟨Q.m,Q.nonneg,by rw [Q.at_a]; positivity,Q.total.summable,?_,Q.moment,extN,?_⟩⟩
  · intro k
    let d := R⁻¹-1
    have hd : 0<d := sub_pos.mpr ((one_lt_inv₀ hR₀).mpr hR)
    apply Summable.of_nonneg_of_le (fun p => div_nonneg (Q.nonneg _) (pow_pos (distPole_pos _) _).le) _
      (Q.total.summable.div_const (d^(k+1)))
    intro p
    by_cases h : Q.m p=0
    · simp [h]
    apply div_le_div_of_nonneg_left (Q.nonneg _) (pow_pos hd _)
    apply pow_le_pow_left₀ hd.le
    unfold distPole; rw [norm_inv]
    exact sub_le_sub_right ((inv_le_inv₀ hR₀ (norm_pos_iff.mpr p.2.2.1)).mpr (Q.support p h)) _
  · have hreal := Complex.hasSum_re hext.hasSum
    let T : ℝ := Q.m b*(v*q/((q:ℝ)-v))
    have hlo (p : P) : (if p=b then T else 0) - (2/r)*Q.m p ≤ ((Q.m p:ℂ)*extVal v p).re := by
      rw [Complex.re_ofReal_mul]
      by_cases hp : p=b
      · subst p; rw [if_pos rfl,val_b,Complex.ofReal_re]; exact sub_le_self _ (mul_nonneg (by positivity) (Q.nonneg _))
      rw [if_neg hp,zero_sub]
      by_cases hn : Q.m p=0
      · simp [hn]
      have h := (Complex.abs_re_le_norm (extVal v p)).trans (val_le p hn hp)
      nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp h).1 (Q.nonneg p)]
    have hbase : HasSum (fun p : P => (if p=b then T else 0) - (2/r)*Q.m p) (T-(2/r)*(R^2*Real.pi)) :=
      (hasSum_ite_eq b T).sub (Q.total.mul_left _)
    have hle := hasSum_le hlo hbase hreal
    have hc : 2*(q-v) < r^3*(v*(q:ℝ)) := by
      nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq.le hv₀.le) (pow_pos hr 3).le]
    have hRR : R^2 ≤ 1 := by nlinarith [sq_nonneg (1-R),mul_self_le_mul_self hR₀.le hR.le]
    have hpos : 2/r < r^2*(v*q/((q:ℝ)-v)) := by
      rw [← mul_div_assoc,div_lt_div_iff₀ hr (sub_pos.mpr hq)]
      linarith only [show 2*((q:ℝ)-v)<r^2*(v*q)*r by nlinarith only [hc]]
    have hmass : (2/r)*(R^2*Real.pi) < T := by
      dsimp [T]; rw [Q.at_b]
      nlinarith [mul_lt_mul_of_pos_right hpos Real.pi_pos,
        mul_le_mul_of_nonneg_right hRR (show 0 ≤ (2/r)*Real.pi by positivity)]
    linarith

private lemma scales (g : ℕ → ℕ → ℝ) (hg : ∀ k n, 0≤g k n) :
    ∃ t : ℕ → ℝ, (∀ n, 0<t n) ∧ ∀ k, Summable (fun n => t n*g k n) := by
  let d (n : ℕ) := 1+∑ i ∈ Finset.range (n+1),g i n
  have hd (n) : 0<d n := by dsimp [d]; exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun i _ => hg i n))
  let t := fun n => (1/2:ℝ)^n/d n
  refine ⟨t,fun n => div_pos (by positivity) (hd n),?_⟩
  intro k
  apply (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [Real.norm_of_nonneg (mul_nonneg (div_pos (by positivity) (hd n)).le (hg k n))]
  change (1/2:ℝ)^n/d n*g k n ≤ _
  rw [div_mul_eq_mul_div,div_le_iff₀ (hd n)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := Finset.single_le_sum (f := fun i => g i n) (fun i _ => hg i n) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  dsimp [d]; linarith

private lemma sort_weights (m : P → ℝ) (hm : ∀ p, 0 < m p) (hs : Summable m) :
    ∃ e : ℕ ≃ P, Antitone (m ∘ e) := by
  classical
  let u : P ≃ ℕ := nonempty_equiv_of_countable.some
  let key (p : P) : ℝ ×ₗ ℕ := toLex (-m p,u p)
  have hkey : Function.Injective key := by
    intro x y h
    exact u.injective (congrArg (fun z : ℝ ×ₗ ℕ => (ofLex z).2) h)
  let below (p : P) := {q | key q < key p}
  have hf (p) : (below p).Finite := by
    have h := Filter.eventually_cofinite.mp (hs.tendsto_cofinite_zero.eventually_lt_const (hm p))
    apply h.subset
    intro q hq
    change ¬m q < m p
    change toLex (-m q,u q) < toLex (-m p,u p) at hq
    rcases Prod.Lex.toLex_lt_toLex.mp hq with h|⟨h,_⟩ <;> dsimp at h <;> linarith
  let rank (p : P) := (below p).ncard
  have mono {p q : P} (h : key p<key q) : rank p<rank q := by
    apply Set.ncard_lt_ncard _ (hf q)
    refine (Set.ssubset_iff_subset_ne).mpr ⟨fun x hx => lt_trans hx h,?_⟩
    intro he
    have h' : p ∈ below p := he ▸ (show p∈below q from h)
    exact lt_irrefl (key p) h'
  have hinj : Function.Injective rank := by
    intro p q he
    rcases lt_trichotomy (key p) (key q) with h|h|h
    · exact ((mono h).ne he).elim
    · exact hkey h
    · exact ((mono h).ne he.symm).elim
  let v := Equiv.ofInjective rank hinj
  letI : Infinite (range rank) := Infinite.of_injective v v.injective
  let i := Nat.Subtype.orderIsoOfNat (range rank)
  let e := i.toEquiv.trans v.symm
  refine ⟨e,?_⟩
  intro x y hxy
  change m (e y) ≤ m (e x)
  by_contra h
  have hk : key (e y)<key (e x) := Prod.Lex.toLex_lt_toLex.mpr (Or.inl (neg_lt_neg (lt_of_not_ge h)))
  have he (n : ℕ) : rank (e n) = (i n : ℕ) := congrArg Subtype.val (v.apply_symm_apply (i n))
  have h' := mono hk
  rw [he,he] at h'
  exact (not_lt_of_ge (i.monotone hxy)) h'

private noncomputable def feature (v : ℝ) : ℕ → P → ℝ
  | 0,_ => 1
  | 1,p => ‖extVal v p‖
  | k+2,p => 1/(distPole p)^(k+1)

private lemma mix (v : ℝ) (hv₀ : 0<v) (hv₁ : v<1) (hv : Irrational v) :
    ∃ m : P → ℝ, (∀ p,0 < m p) ∧ Summable m ∧
      (∀ k : ℕ, Summable (fun p => m p/(distPole p)^(k+1))) ∧
      (∀ k : ℕ, HasSum (fun p => (m p:ℂ)*(p:ℂ)^(k+1)) 0) ∧
      ∃ w : ℂ, w.re>0 ∧ HasSum (fun p => (m p:ℂ)*extVal v p) w := by
  classical
  let e : ℕ ≃ P := nonempty_equiv_of_countable.some
  let B (n : ℕ) := Classical.choice (block v hv₀ hv₁ hv (e n))
  have hφ (k p) : 0 ≤ feature v k p := by
    cases k with
    | zero => exact zero_le_one
    | succ k => cases k with
      | zero => exact norm_nonneg _
      | succ k => exact div_nonneg zero_le_one (pow_pos (distPole_pos _) _).le
  have hB (k n : ℕ) : Summable (fun p => (B n).m p*feature v k p) := by
    cases k with
    | zero => simpa [feature] using (B n).mass
    | succ k => cases k with
      | zero => exact (B n).extNorm
      | succ k => simpa only [feature,one_div,div_eq_mul_inv,one_mul] using (B n).rapid k
  obtain ⟨t,ht,hs⟩ := scales (fun k n => ∑' p, (B n).m p*feature v k p)
    (fun k n => tsum_nonneg fun p => mul_nonneg ((B n).nonneg p) (hφ k p))
  let A (n : ℕ) (p : P) := t n*(B n).m p
  have hA (n p) : 0 ≤ A n p := mul_nonneg (ht n).le ((B n).nonneg p)
  have H (k : ℕ) : Summable (fun x : ℕ × P => A x.1 x.2 * feature v k x.2) := by
    rw [summable_prod_of_nonneg (fun x => mul_nonneg (hA ..) (hφ ..))]
    simp only [A,mul_assoc,tsum_mul_left]
    exact ⟨fun n => (hB k n).mul_left _,hs k⟩
  have H₀ : Summable (fun x : ℕ × P => A x.1 x.2) := by simpa [feature] using H 0
  let m (p : P) := ∑' n, A n p
  have hm (p) : 0 < m p := by
    obtain ⟨n,rfl⟩ := e.surjective p
    exact (H₀.prod_symm.prod_factor (e n)).tsum_pos (fun i => hA i _) n (mul_pos (ht _) (B n).at_a)
  have hsum : Summable m := H₀.prod_symm.prod
  have merge (g : P → ℂ) (hh : Summable (fun x : ℕ × P => (A x.1 x.2:ℂ)*g x.2)) :
      HasSum (fun p => (m p:ℂ)*g p) (∑' n, (t n:ℂ)*(∑' p, ((B n).m p:ℂ)*g p)) := by
    have hc := ((Equiv.prodComm P ℕ).hasSum_iff.mpr hh.hasSum).prod_fiberwise
      (fun p => (Complex.hasSum_ofReal.mpr (H₀.prod_symm.prod_factor p).hasSum).mul_right (g p))
    rw [hh.tsum_prod] at hc
    simpa only [m,A,Prod.swap,Complex.ofReal_mul,mul_assoc,tsum_mul_left] using hc
  refine ⟨m,hm,hsum,?_,?_,?_⟩
  · intro k
    have hh := (H (k+2)).prod_symm.prod
    simpa only [m,feature,Prod.swap,one_div,div_eq_mul_inv,one_mul,← tsum_mul_right] using hh
  · intro k
    have hh := merge (fun p => (p:ℂ)^(k+1)) (H₀.of_norm_bounded (fun x => by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hA ..),norm_pow]
      exact mul_le_of_le_one_right (hA ..) (pow_le_one₀ (norm_nonneg _) x.2.2.2.2.le)))
    simpa only [(B _).moment k |>.tsum_eq,mul_zero,tsum_zero] using hh
  · have H₁ := H 1
    have hh : Summable (fun x : ℕ × P => (A x.1 x.2:ℂ)*extVal v x.2) := by
      apply Summable.of_norm
      simpa only [feature,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hA ..)] using H₁
    let g (n : ℕ) := (t n:ℂ)*(∑' p,((B n).m p:ℂ)*extVal v p)
    have hg : Summable g := by simpa only [g,A,Complex.ofReal_mul,mul_assoc,tsum_mul_left] using hh.prod
    refine ⟨∑' n,g n,?_,merge _ hh⟩
    have hpos (n) : 0 < (g n).re := by dsimp only [g]; rw [Complex.re_ofReal_mul]; exact mul_pos (ht n) (B n).extPos
    have hreal := Complex.hasSum_re hg.hasSum
    rw [← hreal.tsum_eq]
    exact hreal.summable.tsum_pos (fun n => (hpos n).le) 0 (hpos 0)

private lemma interior_sum {m : P → ℝ} (hm : ∀ p, 0 ≤ m p) (hs : Summable m)
    (hM : ∀ k : ℕ, HasSum (fun p => (m p:ℂ)*(p:ℂ)^(k+1)) 0) {z : ℂ} (hz : ‖z‖<1) :
    HasSum (fun p => (m p:ℂ)/(z-(p:ℂ)⁻¹)) 0 := by
  let f (p : P) (k : ℕ) := -((m p:ℂ)*(p:ℂ)^(k+1)*z^k)
  have hgeo := summable_geometric_of_lt_one (norm_nonneg z) hz
  have hsum : Summable (fun i : P×ℕ => f i.1 i.2) := by
    apply (hs.mul_of_nonneg hgeo hm (fun k => pow_nonneg (norm_nonneg _) k)).of_norm_bounded
    rintro ⟨p,k⟩
    simp only [f,norm_neg,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hm _)]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg _) k)
    exact mul_le_of_le_one_right (hm _) (pow_le_one₀ (norm_nonneg _) p.2.2.2.le)
  have hcol (k : ℕ) : HasSum (fun p => f p k) 0 := by
    simpa [f] using ((hM k).mul_right (z^k)).neg
  have hrow (p : P) : HasSum (f p) ((m p:ℂ)/(z-(p:ℂ)⁻¹)) := by
    have h : ‖(p:ℂ)*z‖<1 := by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg z) p.2.2.2.le).trans_lt hz
    have hh := (hasSum_geometric_of_norm_lt_one h).mul_left (-((m p:ℂ)*(p:ℂ)))
    rw [show f p = (fun k : ℕ => -((m p:ℂ)*(p:ℂ))*((p:ℂ)*z)^k) by
      funext k; dsimp [f]; rw [mul_pow,pow_succ]; ring]
    suffices he : (m p:ℂ)/(z-(p:ℂ)⁻¹) = -((m p:ℂ)*(p:ℂ))*(1-(p:ℂ)*z)⁻¹ by rwa [he]
    have hp := p.2.2.1
    have h₁ : 1-(p:ℂ)*z ≠ 0 := sub_ne_zero.mpr (by intro e; rw [← e,norm_one] at h; exact lt_irrefl _ h)
    have h₂ : z-(p:ℂ)⁻¹ ≠ 0 := by
        intro e
        have he := sub_eq_zero.mp e
        rw [he,mul_inv_cancel₀ hp,norm_one] at h; exact lt_irrefl _ h
    field_simp <;> ring_nf
    rw [show -1+z*(p:ℂ) = -(1-z*(p:ℂ)) by ring,inv_neg]; ring
  have hc := ((Equiv.prodComm ℕ P).hasSum_iff.mpr hsum.hasSum).prod_fiberwise hcol
  have he := hc.unique (hasSum_zero : HasSum (fun _ : ℕ => (0:ℂ)) 0)
  have hh := hsum.hasSum.prod_fiberwise hrow
  rwa [he] at hh

end DiskCharges

open DiskCharges OMA.S_mo_72590 in
set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_72590.main := by
  obtain ⟨v,hv,hv₀,hv₁⟩ := exists_irrational_btwn (zero_lt_one : (0:ℝ)<1)
  obtain ⟨m,hm,hs,hr,hM,w,hw,hE⟩ := mix v hv₀ hv₁ hv
  obtain ⟨e,he⟩ := sort_weights m hm hs
  refine ⟨e.trans invEquiv,m ∘ e,fun n => hm _,he,e.summable_iff.mpr hs,fun k => e.summable_iff.mpr (hr k),
    fun z hz => e.hasSum_iff.mpr (interior_sum (fun p => (hm p).le) hs hM hz), (v:ℂ)⁻¹,w,?_,?_,?_,?_⟩
  · rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv₀]; exact (one_lt_inv₀ hv₀).mpr hv₁
  · intro h; apply not_rat_real hv; simpa using rat_inv h
  · intro h; simpa [h] using hw
  · have hEq (p : P) : (m p:ℂ)/((v:ℂ)⁻¹-(p:ℂ)⁻¹) = (m p:ℂ)*extVal v p := by
      have h : (p:ℂ) ≠ (v:ℂ) := fun he => not_rat_real hv (he ▸ p.2.1)
      have hv' : (v:ℂ) ≠ 0 := by exact_mod_cast hv₀.ne'
      have hp := p.2.2.1
      have hn : (v:ℂ)⁻¹-(p:ℂ)⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_injective.ne h.symm)
      unfold extVal
      field_simp [sub_ne_zero.mpr h]
    have hfull : HasSum (fun p : P => (m p:ℂ)/((v:ℂ)⁻¹-(p:ℂ)⁻¹)) w := by simpa only [hEq] using hE
    exact e.hasSum_iff.mpr hfull

