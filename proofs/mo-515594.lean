import OMAStatements.S_mo_515594

namespace OMA.S_mo_515594

private lemma witness_expansion (r : ℝ) :
    minor ![3,4,5] ![0,1,2] r =
      (40:ℝ)^r - 2*30^r+18^r+15^r-12^r := by
  have hrow : (![3,4,5] : Fin 3 → ℕ) 2 = 5 := rfl
  have hcol : (![0,1,2] : Fin 3 → ℕ) 2 = 2 := rfl
  norm_num [minor,Matrix.det_fin_three,hrow,hcol,Nat.choose]
  have h (a b : ℕ) : (a:ℝ)^r*(b:ℝ)^r=((a*b:ℕ):ℝ)^r := by
    rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
  have hh₁ := h 4 10
  have hh₂ := h 6 5
  have hh₃ := h 3 10
  have hh₄ := h 3 6
  have hh₅ := h 3 5
  have hh₆ := h 3 4
  norm_num only [Nat.reduceMul,Nat.cast_ofNat] at hh₁ hh₂ hh₃ hh₄ hh₅ hh₆
  linarith

lemma witness : ∃ r : ℝ, 0<r ∧ r<1 ∧ minor ![3,4,5] ![0,1,2] r < 0 ∧
    ∃ s ∈ Set.Ioo r 1, minor ![3,4,5] ![0,1,2] s=0 := by
  let f := fun t : ℝ => minor ![3,4,5] ![0,1,2] t
  have upper {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (hp : a<b^(10:ℕ)) :
      a^(10:ℝ)⁻¹<b := by
    apply (Real.rpow_inv_lt_iff_of_pos ha hb (by norm_num)).mpr
    exact_mod_cast hp
  have lower {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (hp : a^(10:ℕ)<b) :
      a<b^(10:ℝ)⁻¹ := by
    apply (Real.lt_rpow_inv_iff_of_pos ha hb (by norm_num)).mpr
    exact_mod_cast hp
  have hn : f ((10:ℝ)⁻¹)<0 := by
    rw [show f ((10:ℝ)⁻¹)=_ from witness_expansion _]
    have h40 : (40:ℝ)^(10:ℝ)⁻¹<1.446126 := upper (by norm_num) (by norm_num) (by norm_num)
    have h30 : 1.405115<(30:ℝ)^(10:ℝ)⁻¹ := lower (by norm_num) (by norm_num) (by norm_num)
    have h18 : (18:ℝ)^(10:ℝ)⁻¹<1.335142 := upper (by norm_num) (by norm_num) (by norm_num)
    have h15 : (15:ℝ)^(10:ℝ)⁻¹<1.311020 := upper (by norm_num) (by norm_num) (by norm_num)
    have h12 : 1.282088<(12:ℝ)^(10:ℝ)⁻¹ := lower (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hp : f 1=1 := by rw [show f 1=_ from witness_expansion _]; norm_num
  have hc : Continuous f := by
    simp only [f, witness_expansion]
    fun_prop (disch := norm_num)
  refine ⟨(10:ℝ)⁻¹,by norm_num,by norm_num,hn,?_⟩
  exact intermediate_value_Ioo (by norm_num : (10:ℝ)⁻¹≤1) hc.continuousOn
    ⟨hn,by rw [hp]; norm_num⟩

end OMA.S_mo_515594

namespace OMA.S_mo_515594

noncomputable def ratio (b c x : ℕ) : ℝ := (x.choose c : ℝ)/x.choose b

lemma ratio_pos {b c x : ℕ} (hb : b ≤ c) (hc : c ≤ x) : 0 < ratio b c x :=
  div_pos (Nat.cast_pos.mpr (Nat.choose_pos hc)) (Nat.cast_pos.mpr (Nat.choose_pos (hb.trans hc)))

private lemma choose_prev {x k : ℕ} (h : k ≤ x) :
    (x.choose k : ℝ) = ((x+1).choose k : ℝ)*((x:ℝ)+1-k)/((x:ℝ)+1) := by
  apply (eq_div_iff (by positivity : (x:ℝ)+1 ≠ 0)).mpr
  have he := congrArg (fun n : ℕ => (n:ℝ)) (Nat.choose_mul_succ_eq x k)
  simpa only [Nat.cast_mul,Nat.cast_sub (by omega : k ≤ x+1),Nat.cast_add,Nat.cast_one] using he

private lemma ratio_delta {b c x : ℕ} (hb : b ≤ c) (hc : c ≤ x) :
    ratio b c (x+1)-ratio b c x =
      ratio b c (x+1)*((c:ℝ)-b)/((x:ℝ)+1-b) := by
  unfold ratio
  rw [choose_prev hc,choose_prev (hb.trans hc)]
  have hx : (x:ℝ)+1 ≠ 0 := by positivity
  have hb' : (x:ℝ)+1-b ≠ 0 := by
    have h : (b:ℝ) ≤ x := by exact_mod_cast hb.trans hc
    linarith
  have hz : ((x+1).choose b : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
  field_simp
  ring

lemma ratio_lt {b c x y : ℕ} (hb : b < c) (hc : c ≤ x) (hxy : x < y) :
    ratio b c x < ratio b c y := by
  have step (k : ℕ) (hk : c ≤ k) : ratio b c k < ratio b c (k+1) := by
    apply sub_pos.mp
    rw [ratio_delta hb.le hk]
    apply div_pos (mul_pos (ratio_pos hb.le (by omega)) (sub_pos.mpr (by exact_mod_cast hb)))
    have hbk : (b:ℝ) ≤ k := by exact_mod_cast hb.le.trans hk
    linarith
  induction y, hxy using Nat.le_induction with
  | base => exact step x hc
  | succ j hj ih => exact ih.trans (step _ (by omega))

lemma ratio_div_ratio {b c d x : ℕ} (hb : b ≤ c) (hc : c ≤ d) (hd : d ≤ x) :
    ratio b d x / ratio b c x = ratio c d x := by
  unfold ratio
  have hnb : (x.choose b : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos (hb.trans (hc.trans hd)))).ne'
  have hnc : (x.choose c : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos (hc.trans hd))).ne'
  field_simp

private noncomputable def stepSlope (b c d x : ℕ) := ratio c d x * (((d:ℝ)-b)/((c:ℝ)-b))

private lemma stepSlope_lt {b c d x y : ℕ} (hb : b < c) (hc : c < d) (hd : d ≤ x) (he : x < y) :
    stepSlope b c d x < stepSlope b c d y := by
  apply mul_lt_mul_of_pos_right (ratio_lt hc hd he)
  exact div_pos (sub_pos.mpr (by exact_mod_cast hb.trans hc)) (sub_pos.mpr (by exact_mod_cast hb))

private lemma delta_slope {b c d k : ℕ} (hb : b < c) (hc : c < d) (hd : d ≤ k) :
    ratio b d (k+1)-ratio b d k =
      stepSlope b c d (k+1)*(ratio b c (k+1)-ratio b c k) := by
  rw [ratio_delta (hb.trans hc).le hd,ratio_delta hb.le (hc.le.trans hd),stepSlope,
    ← ratio_div_ratio (x := k+1) hb.le hc.le (by omega)]
  have hz := (ratio_pos (b := b) (c := c) (x := k+1) hb.le (by omega)).ne'
  have hcb : (c:ℝ)-b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hb.ne')
  field_simp [hz,hcb]

lemma secant_lt {b c d u v w : ℕ} (hb : b < c) (hc : c < d) (hd : d ≤ u)
    (hu : u < v) (hv : v < w) :
    (ratio b d v-ratio b d u)/(ratio b c v-ratio b c u) <
      (ratio b d w-ratio b d v)/(ratio b c w-ratio b c v) := by
  let y := ratio b c
  let z := ratio b d
  let s := stepSlope b c d
  have bound (a b' : ℕ) (hab : a ≤ b') (ha : d ≤ a) (m : ℝ) (H : ∀ k, a ≤ k → k < b' → s (k+1) ≤ m) :
      z b'-z a ≤ m*(y b'-y a) := by
    induction b', hab using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have h1 := ih (fun j hj hj' => H j hj (by omega))
      have h2 := mul_le_mul_of_nonneg_right (H k hk (by omega))
        (sub_nonneg.mpr (ratio_lt hb (by omega : c ≤ k) (Nat.lt_succ_self k)).le)
      have he := delta_slope hb hc (by omega : d ≤ k)
      change z (k+1)-z k = s (k+1)*(y (k+1)-y k) at he
      change s (k+1)*(y (k+1)-y k) ≤ m*(y (k+1)-y k) at h2
      nlinarith
  have lower (a b' : ℕ) (hab : a ≤ b') (ha : d ≤ a) (m : ℝ) (H : ∀ k, a ≤ k → k < b' → m ≤ s (k+1)) :
      m*(y b'-y a) ≤ z b'-z a := by
    induction b', hab using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have h1 := ih (fun j hj hj' => H j hj (by omega))
      have h2 := mul_le_mul_of_nonneg_right (H k hk (by omega))
        (sub_nonneg.mpr (ratio_lt hb (by omega : c ≤ k) (Nat.lt_succ_self k)).le)
      have he := delta_slope hb hc (by omega : d ≤ k)
      change z (k+1)-z k = s (k+1)*(y (k+1)-y k) at he
      change m*(y (k+1)-y k) ≤ s (k+1)*(y (k+1)-y k) at h2
      nlinarith
  have mono (a b' : ℕ) (ha : d ≤ a) (hab : a ≤ b') : s a ≤ s b' := by
    rcases hab.eq_or_lt with rfl | hh
    · rfl
    · exact (stepSlope_lt hb hc ha hh).le
  have hleft := bound u v hu.le hd (s v) (fun k hk hk' => mono _ _ (by omega) (by omega))
  have hright := lower v w hv.le (by omega) (s (v+1)) (fun k hk _ => mono _ _ (by omega) (by omega))
  exact ((div_le_iff₀ (sub_pos.mpr (ratio_lt hb (by omega) hu))).mpr hleft).trans_lt
    ((stepSlope_lt hb hc (by omega : d ≤ v) (Nat.lt_succ_self v)).trans_le
      ((le_div_iff₀ (sub_pos.mpr (ratio_lt hb (by omega) hv))).mpr hright))

end OMA.S_mo_515594

namespace OMA.S_mo_515594

private lemma power_secant (a b c d r : ℝ) (ha : 0<a) (hb : a<b) (hc : 0<c)
    (hd : c<d) (hf : c/a ≤ d/b) (hr : 1≤r) :
    ∃ u : ℝ, c/a ≤ u ∧ u ≤ d/b ∧ (d^r-c^r)/(b^r-a^r)=(d-c)/(b-a)*u^(r-1) := by
  let Y (t : ℝ) := a+(b-a)*t
  let Z (t : ℝ) := c+(d-c)*t
  have hdy (t : ℝ) : HasDerivAt (fun t => Y t^r) (r*(Y t)^(r-1)*(b-a)) t := by
    rw [show r*(Y t)^(r-1)*(b-a)=(b-a)*r*(Y t)^(r-1) by ring]
    apply HasDerivAt.rpow_const _ (Or.inr hr)
    simpa [Y] using (((hasDerivAt_id t).const_mul (b-a)).const_add a)
  have hdz (t : ℝ) : HasDerivAt (fun t => Z t^r) (r*(Z t)^(r-1)*(d-c)) t := by
    rw [show r*(Z t)^(r-1)*(d-c)=(d-c)*r*(Z t)^(r-1) by ring]
    apply HasDerivAt.rpow_const _ (Or.inr hr)
    simpa [Z] using (((hasDerivAt_id t).const_mul (d-c)).const_add c)
  obtain ⟨t,ht,h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope _ _ (show (0:ℝ)<1 by norm_num)
    (continuous_iff_continuousAt.mpr (fun t => (hdz t).continuousAt)).continuousOn (fun t _ => hdz t)
    _ _ (continuous_iff_continuousAt.mpr (fun t => (hdy t).continuousAt)).continuousOn (fun t _ => hdy t)
  have hY : 0<Y t := by dsimp [Y];positivity [ht.1]
  have hZ : 0<Z t := by dsimp [Z];positivity [ht.1]
  have hb' := ha.trans hb
  have hf' := (div_le_div_iff₀ ha hb').mp hf
  refine ⟨Z t/Y t, (div_le_div_iff₀ ha hY).mpr ?_, (div_le_div_iff₀ hY hb').mpr ?_, ?_⟩
  · dsimp [Y,Z];nlinarith [mul_nonneg (sub_nonneg.mpr hf') ht.1.le]
  · dsimp [Y,Z];nlinarith [mul_nonneg (sub_nonneg.mpr hf') (sub_nonneg.mpr ht.2.le)]
  · have hR : 0<r := by linarith
    have hs : 0<b^r-a^r := sub_pos.mpr (Real.rpow_lt_rpow ha.le hb hR)
    have htY : 0<(Y t)^(r-1) := Real.rpow_pos_of_pos hY _
    change (Y 1^r-Y 0^r)*(r*(Z t)^(r-1)*(d-c))=(Z 1^r-Z 0^r)*(r*(Y t)^(r-1)*(b-a)) at h
    simp only [Y,Z,mul_one,mul_zero,add_zero,add_sub_cancel] at h
    rw [Real.div_rpow hZ.le hY.le]
    field_simp [hs.ne', (sub_pos.mpr hb).ne', htY.ne']
    apply mul_left_cancel₀ hR.ne'
    dsimp only [Y,Z]
    linear_combination -h

lemma powered_slopes (y₀ y₁ y₂ z₀ z₁ z₂ r : ℝ)
    (hy : 0<y₀) (hy₁ : y₀<y₁) (hy₂ : y₁<y₂) (hz : 0<z₀) (hz₁ : z₀<z₁) (hz₂ : z₁<z₂)
    (h₁ : z₀/y₀ ≤ z₁/y₁) (h₂ : z₁/y₁ ≤ z₂/y₂)
    (hs : (z₁-z₀)/(y₁-y₀) < (z₂-z₁)/(y₂-y₁)) (hr : 1≤r) :
    (z₁^r-z₀^r)/(y₁^r-y₀^r) < (z₂^r-z₁^r)/(y₂^r-y₁^r) := by
  obtain ⟨u,hu,hU,eU⟩ := power_secant y₀ y₁ z₀ z₁ r hy hy₁ hz hz₁ h₁ hr
  obtain ⟨v,hv,_,eV⟩ := power_secant y₁ y₂ z₁ z₂ r (hy.trans hy₁) hy₂ (hz.trans hz₁) hz₂ h₂ hr
  rw [eU,eV]
  have hpos : 0 < u := lt_of_lt_of_le (div_pos hz hy) hu
  calc _ < _ := mul_lt_mul_of_pos_right hs (Real.rpow_pos_of_pos hpos _)
       _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpos.le (hU.trans hv) (sub_nonneg.mpr hr))
          (div_nonneg (sub_nonneg.mpr hz₂.le) (sub_nonneg.mpr hy₂.le))

end OMA.S_mo_515594

namespace OMA.S_mo_515594
open Filter Finset Matrix
open scoped Topology

private lemma maximum_fixed {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (hp : ∀ i j, 0<B i j)
    (h2 : ∀ i i₂ j j₂, i < i₂ → j < j₂ → B i j * B i₂ j₂ > B i j₂ * B i₂ j)
    (σ : Equiv.Perm (Fin k))
    (hm : ∀ τ : Equiv.Perm (Fin k), (∏ x, B (τ x) x) ≤ ∏ x, B (σ x) x) : σ=1 := by
  apply Equiv.ext
  suffices h : StrictMono σ from fun x => h.apply_eq
  intro i j hij
  by_contra! hn
  have hji : σ j<σ i := hn.lt_of_ne (fun e => hij.ne (σ.injective e.symm))
  let τ := σ * Equiv.swap i j
  let S := (univ.erase i).erase j
  let z := ∏ x ∈ S, B (σ x) x
  have hz : 0<z := Finset.prod_pos fun x _ => hp _ _
  have split (f : Fin k → ℝ) : (∏ x, f x)=f i*f j*∏ x ∈ S, f x := by
    rw [← univ.mul_prod_erase f (mem_univ i),← (univ.erase i).mul_prod_erase f (mem_erase.mpr ⟨hij.ne',mem_univ _⟩)]
    simp [S,mul_assoc]
  have he : (∏ x ∈ S, B (τ x) x)=z := by
    apply prod_congr rfl;intro x hx
    obtain ⟨hxj,hxi⟩ := mem_erase.mp hx
    simp [τ,Equiv.swap_apply_of_ne_of_ne (mem_erase.mp hxi).1 hxj]
  have h := hm τ
  rw [split (fun x => B (τ x) x),split (fun x => B (σ x) x),he] at h
  change B (τ i) i*B (τ j) j*z ≤ B (σ i) i*B (σ j) j*z at h
  simp only [τ,Equiv.Perm.mul_apply,Equiv.swap_apply_left,Equiv.swap_apply_right] at h
  have hs := h2 (σ j) (σ i) i j hji hij
  nlinarith [mul_pos (sub_pos.mpr hs) hz]

lemma eventual_det_pos {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (hp : ∀ i j, 0<B i j)
    (h2 : ∀ i i₂ j j₂, i < i₂ → j < j₂ → B i j * B i₂ j₂ > B i j₂ * B i₂ j) :
    ∀ᶠ r : ℝ in atTop, 0 < (Matrix.of (fun i j => B i j ^ r)).det := by
  classical
  let w (σ : Equiv.Perm (Fin k)) := ∏ i, B (σ i) i
  let s (σ : Equiv.Perm (Fin k)) : ℝ := ((Equiv.Perm.sign σ : ℤ) : ℝ)
  have hpos σ : 0<w σ := Finset.prod_pos fun i _ => hp _ _
  obtain ⟨σ,_,hmax⟩ := univ.exists_max_image w univ_nonempty
  have eq := maximum_fixed B hp h2 σ (fun τ => hmax τ (mem_univ _))
  subst σ
  have hstrict (τ : Equiv.Perm (Fin k)) (hτ : τ ≠ 1) : w τ < w 1 := by
    refine (hmax τ (mem_univ _)).lt_of_ne ?_
    intro he
    exact hτ (maximum_fixed B hp h2 τ (fun z => (hmax z (mem_univ _)).trans_eq he.symm))
  have lim (τ : Equiv.Perm (Fin k)) : Tendsto (fun r : ℝ => s τ*(w τ/w 1)^r)
      atTop (𝓝 (if τ=1 then 1 else 0)) := by
    by_cases he : τ=1
    · subst τ
      simp [s,(hpos 1).ne']
    · rw [if_neg he]
      have h := tendsto_rpow_atTop_of_base_lt_one (w τ/w 1)
        (by linarith [div_pos (hpos τ) (hpos 1)]) ((div_lt_one (hpos 1)).mpr (hstrict τ he))
      simpa using h.const_mul (s τ)
  have hlim := tendsto_finsetSum univ (fun τ _ => lim τ)
  have hlim' : Tendsto (fun r : ℝ => ∑ τ, s τ*(w τ/w 1)^r) atTop (𝓝 1) := by simpa using hlim
  filter_upwards [hlim'.eventually (lt_mem_nhds zero_lt_one)] with r hr
  have eqr : (Matrix.of (fun i j => B i j ^ r)).det / (w 1)^r = ∑ τ, s τ*(w τ/w 1)^r := by
    rw [det_apply',Finset.sum_div]
    apply Finset.sum_congr rfl
    intro τ _
    simp only [of_apply,Real.finsetProd_rpow univ (fun i => B (τ i) i) (fun i _ => (hp _ _).le) r]
    rw [Real.div_rpow (hpos τ).le (hpos 1).le]
    change s τ * (w τ)^r / (w 1)^r=s τ*((w τ)^r/(w 1)^r)
    ring
  exact (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos (hpos 1) r)).mp (eqr.symm ▸ hr)

end OMA.S_mo_515594

namespace OMA.S_mo_515594

lemma three_positive (a b : Fin 3 → ℕ) (ha : StrictMono a) (hb : StrictMono b)
    (hsep : ∀ i j, b j < a i) (r : ℝ) (hr : 1 ≤ r) : 0 < minor a b r := by
  let y (i : Fin 3) := ratio (b 0) (b 1) (a i)
  let z (i : Fin 3) := ratio (b 0) (b 2) (a i)
  have a01 : a 0 < a 1 := ha (by decide)
  have a12 : a 1 < a 2 := ha (by decide)
  have b01 : b 0 < b 1 := hb (by decide)
  have b12 : b 1 < b 2 := hb (by decide)
  have hy i : 0 < y i := ratio_pos b01.le (hsep i 1).le
  have hz i : 0 < z i := ratio_pos (b01.trans b12).le (hsep i 2).le
  have hy01 : y 0 < y 1 := ratio_lt b01 (hsep _ _).le a01
  have hy12 : y 1 < y 2 := ratio_lt b01 (hsep _ _).le a12
  have hz01 : z 0 < z 1 := ratio_lt (b01.trans b12) (hsep _ _).le a01
  have hz12 : z 1 < z 2 := ratio_lt (b01.trans b12) (hsep _ _).le a12
  have hquot i : z i / y i = ratio (b 1) (b 2) (a i) :=
    ratio_div_ratio b01.le b12.le (hsep _ _).le
  have hq01 : z 0 / y 0 ≤ z 1 / y 1 := by
    rw [hquot,hquot]
    exact (ratio_lt b12 (hsep _ _).le a01).le
  have hq12 : z 1 / y 1 ≤ z 2 / y 2 := by
    rw [hquot,hquot]
    exact (ratio_lt b12 (hsep _ _).le a12).le
  have hs := powered_slopes (y 0) (y 1) (y 2) (z 0) (z 1) (z 2) r (hy 0) hy01 hy12
    (hz 0) hz01 hz12 hq01 hq12 (secant_lt b01 b12 (hsep 0 2).le a01 a12) hr
  have hpow {i j : Fin 3} (h : y i < y j) : 0 < y j ^ r - y i ^ r :=
    sub_pos.mpr (Real.rpow_lt_rpow (hy i).le h (by linarith))
  have hd := (div_lt_div_iff₀ (hpow hy01) (hpow hy12)).mp hs
  let B : Matrix (Fin 3) (Fin 3) ℝ := fun i => ![1, y i ^ r, z i ^ r]
  have hdet : 0 < B.det := by
    rw [Matrix.det_fin_three]
    simp [B,Matrix.cons_val_zero,Matrix.cons_val_one]
    nlinarith only [hd]
  let c (i : Fin 3) := ((a i).choose (b 0) : ℝ)
  have hc i : 0 < c i := Nat.cast_pos.mpr (Nat.choose_pos (hsep i 0).le)
  have hm : Matrix.of (fun i j => ((a i).choose (b j):ℝ)^r) =
      Matrix.of (fun i j => c i ^ r * B i j) := by
    ext i j
    fin_cases j
    · simp [B,c]
    · change _ = c i ^ r * (ratio (b 0) (b 1) (a i))^r
      rw [ratio,Real.div_rpow (by positivity) (hc i).le]
      exact (mul_div_cancel₀ _ (Real.rpow_pos_of_pos (hc i) r).ne').symm
    · change _ = c i ^ r * (ratio (b 0) (b 2) (a i))^r
      rw [ratio,Real.div_rpow (by positivity) (hc i).le]
      exact (mul_div_cancel₀ _ (Real.rpow_pos_of_pos (hc i) r).ne').symm
  rw [minor,hm,Matrix.det_mul_column]
  exact mul_pos (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hc i) r) hdet

end OMA.S_mo_515594

open OMA.S_mo_515594

theorem OMA.solution : type_of% @OMA.S_mo_515594.main := by
  refine ⟨?_,witness,three_positive,?_⟩
  · intro hall
    obtain ⟨r,hr,_,hneg,_⟩ := witness
    have ha : StrictMono (![3,4,5] : Fin 3 → ℕ) := by decide
    have hb : StrictMono (![0,1,2] : Fin 3 → ℕ) := by decide
    have hsep : ∀ i j : Fin 3, (![0,1,2] : Fin 3 → ℕ) j < (![3,4,5] : Fin 3 → ℕ) i := by decide
    exact (hall 3 _ _ ha hb hsep r hr).not_gt hneg
  · intro k a b ha hb hsep
    let B : Matrix (Fin k) (Fin k) ℝ := fun i j => (a i).choose (b j)
    apply eventual_det_pos B
    · intro i j
      exact Nat.cast_pos.mpr (Nat.choose_pos (hsep i j).le)
    · intro i i' j j' hi hj
      have h := ratio_lt (hb hj) (hsep i j').le (ha hi)
      have hp (u v : Fin k) : 0 < B u v := Nat.cast_pos.mpr (Nat.choose_pos (hsep u v).le)
      have hq : B i j' / B i j < B i' j' / B i' j := h
      simpa [mul_comm] using (div_lt_div_iff₀ (hp _ _) (hp _ _)).mp hq
