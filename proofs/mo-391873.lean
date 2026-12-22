import OMAStatements.S_mo_391873
namespace OMA.X_mo_391873
open OMA.S_mo_391873 Set MeasureTheory Filter Real
open scoped Topology ENNReal

private theorem bpos (a : ℕ) (t : ℝ) : 0 < branch a t := one_div_pos.mpr (by positivity)
private theorem bunit (a : ℕ) (t : ℝ) : branch a t ∈ Icc 0 1 := by
  refine ⟨(bpos a t).le,(div_le_one₀ (by positivity)).mpr ?_⟩
  linarith [le_max_right t 0,Nat.cast_nonneg (α:=ℝ) a]

private theorem eunit (k : ℕ) : endpoints k ⊆ Icc (0:ℝ) 1 := by
  cases k with
  | zero => simp [endpoints,insert_subset_iff]
  | succ n =>
    intro x hx
    obtain ⟨a,t,_,rfl⟩ := mem_iUnion.mp hx
    exact bunit a t

private theorem enon (k : ℕ) : (endpoints k).Nonempty := by
  induction k with
  | zero => exact ⟨0,by simp [endpoints]⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    exact ⟨branch 0 t,mem_iUnion.mpr ⟨0,t,ht,rfl⟩⟩

private theorem bz (k : ℕ) : 0 ∈ closure (endpoints (k+1)) := by
  obtain ⟨t,ht⟩ := enon k
  apply mem_closure_of_tendsto (f:=fun a : ℕ => branch a t) (b:=atTop)
  · apply squeeze_zero (fun a => (bpos a t).le) _ tendsto_one_div_add_atTop_nhds_zero_nat
    intro a
    exact one_div_le_one_div_of_le (by positivity) (by linarith [le_max_right t 0])
  · exact Eventually.of_forall fun a => mem_iUnion.mpr ⟨a,t,ht,rfl⟩

private theorem bc (a k : ℕ) {t : ℝ} (h : t ∈ closure (endpoints k)) :
    branch a t ∈ closure (endpoints (k+1)) := by
  have H : MapsTo (branch a) (endpoints k) (endpoints (k+1)) :=
    fun x hx => mem_iUnion.mpr ⟨a,x,hx,rfl⟩
  exact H.closure (by unfold branch; apply Continuous.div continuous_const (by fun_prop); intro t; positivity) h

private theorem inverse_digit {t : ℝ} (ht : 0<t) (ht1 : t≤1) :
    ∃ a : ℕ, ∃ u ∈ Icc (0:ℝ) 1, t = branch a u := by
  have h1 : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr ht1
  have hn : 1 ≤ ⌊t⁻¹⌋₊ := Nat.le_floor (by simpa)
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ⌊t⁻¹⌋₊ ≠ 0)
  let u := t⁻¹ - (⌊t⁻¹⌋₊ : ℝ)
  have hu : u ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr (Nat.floor_le (inv_pos.mpr ht).le),by
    dsimp [u]; linarith [Nat.lt_floor_add_one t⁻¹]⟩
  refine ⟨a,u,hu,?_⟩
  rw [branch,max_eq_left hu.1,show (a:ℝ)+1+u=t⁻¹ by dsimp [u]; rw [ha]; push_cast; ring]
  simp

private theorem pair_diff (a b : ℕ) {u v : ℝ} (hu : 0≤u) (huv : u≤v) :
    0 ≤ branch a (branch b v) - branch a (branch b u) ∧
    branch a (branch b v) - branch a (branch b u) ≤ (v-u)/4 := by
  let A : ℝ := (a:ℝ)+1
  let B : ℝ := (b:ℝ)+1
  let D (x : ℝ) := A*(B+x)+1
  have hD (x : ℝ) (hx : 0≤x) : 2 ≤ D x := by
    dsimp [D,A,B]
    nlinarith [Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) b,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) (Nat.cast_nonneg (α:=ℝ) b),mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) hx]
  have hpair (x : ℝ) (hx : 0≤x) : branch a (branch b x) = (B+x)/(D x) := by
    rw [branch,max_eq_left (bpos b x).le,branch,max_eq_left hx]
    dsimp [A,B,D]
    field_simp <;> ring
  rw [hpair u hu,hpair v (hu.trans huv)]
  have h1 := hD u hu
  have h2 := hD v (hu.trans huv)
  have hp : 0 < D u*D v := mul_pos (by linarith) (by linarith)
  have eqn : (B+v)/D v-(B+u)/D u=(v-u)/(D u*D v) := by
    field_simp [show D u≠0 by linarith,show D v≠0 by linarith]
    dsimp [D]; ring
  rw [eqn]
  exact ⟨div_nonneg (sub_nonneg.mpr huv) hp.le,
    div_le_div_of_nonneg_left (sub_nonneg.mpr huv) (by norm_num) (by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)])⟩

private theorem bracket (k : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ a ∈ closure (endpoints (2*k)), ∃ b ∈ closure (endpoints (2*k)),
       a ≤ x ∧ x ≤ b ∧ b-a ≤ (1/4:ℝ)^k := by
  induction k generalizing x with
  | zero =>
    exact ⟨0,subset_closure (by simp [endpoints]),1,subset_closure (by simp [endpoints]),hx.1,hx.2,by norm_num⟩
  | succ k ih =>
    rw [Nat.mul_succ]
    by_cases h0 : x=0
    · subst x
      exact ⟨0,bz _,0,bz _,le_rfl,le_rfl,by simp⟩
    obtain ⟨a,t,ht,rfl⟩ := inverse_digit (lt_of_le_of_ne hx.1 (Ne.symm h0)) hx.2
    by_cases ht0 : t=0
    · subst t
      have hh := bc a _ (bz (2*k))
      exact ⟨_,hh,_,hh,le_rfl,le_rfl,by simp⟩
    obtain ⟨b,u,hu,rfl⟩ := inverse_digit (lt_of_le_of_ne ht.1 (Ne.symm ht0)) ht.2
    obtain ⟨l,hl,r,hr,hlu,hur,hw⟩ := ih u hu
    have hl0 := (isClosed_Icc.closure_subset_iff.mpr (eunit _)) hl
    have h := pair_diff a b hl0.1 (hlu.trans hur)
    refine ⟨_,bc a _ (bc b _ hl),_,bc a _ (bc b _ hr),
      sub_nonneg.mp (pair_diff a b hl0.1 hlu).1,sub_nonneg.mp (pair_diff a b hu.1 hur).1,?_⟩
    rw [pow_succ]
    linarith [h.2]
private noncomputable abbrev H := (log 2)⁻¹
private theorem hpos : 0 < H := inv_pos.mpr (log_pos (by norm_num))
private theorem gauss_le : gauss ≤ ENNReal.ofReal H • volume.restrict (Icc 0 1) := by
  rw [gauss,← withDensity_const]
  apply withDensity_mono
  apply Eventually.of_forall
  intro t
  apply ENNReal.ofReal_le_ofReal
  change H/(1+max t 0) ≤ H
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hpos.le (le_max_right t 0)]

private instance : IsFiniteMeasure gauss := by
  constructor
  apply lt_of_le_of_lt (gauss_le univ)
  simp [Measure.smul_apply,Real.volume_Icc]

private theorem strip (a b : ℝ) : gauss.real (uIcc a b) ≤ H*|a-b| := by
  have h := gauss_le (uIcc a b)
  rw [Measure.smul_apply,smul_eq_mul] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left (Measure.restrict_le_self (s:=Icc (0:ℝ) 1) (μ:=volume) (uIcc a b)) (by positivity))
  rw [Real.volume_interval] at h'
  simpa [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal hpos.le,abs_sub_comm b a] using
    ENNReal.toReal_mono (by finiteness) h'

private theorem perturb (A : Set ℝ) (a b c d : ℝ) :
    gauss.real (Ioo a b ∩ A) ≤ gauss.real (Ioo c d ∩ A) + H*(|a-c|+|b-d|) := by
  have inc : Ioo a b ∩ A ⊆ (Ioo c d ∩ A ∪ uIcc a c) ∪ uIcc b d := by
    intro x hx
    simp only [mem_inter_iff,mem_Ioo,mem_union,mem_uIcc] at *
    grind
  have h1 := measureReal_union_le (μ:=gauss) (Ioo c d ∩ A ∪ uIcc a c) (uIcc b d)
  have h2 := measureReal_union_le (μ:=gauss) (Ioo c d ∩ A) (uIcc a c)
  linarith [measureReal_mono (μ:=gauss) inc,strip a c,strip b d]

private theorem contin (A : Set ℝ) : Continuous (fun z : ℝ × ℝ => gauss.real (Ioo z.1 z.2 ∩ A)) := by
  apply LipschitzWith.continuous (K:=Real.toNNReal (2*H))
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [Real.coe_toNNReal _ (by linarith [hpos]),Real.dist_eq]
  apply abs_le.mpr
  have h1 := perturb A s.1 s.2 t.1 t.2
  have h2 := perturb A t.1 t.2 s.1 s.2
  rw [abs_sub_comm t.1 s.1,abs_sub_comm t.2 s.2] at h2
  have hd : H*(|s.1-t.1|+|s.2-t.2|) ≤ 2*H*dist s t := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left |s.1-t.1| |s.2-t.2|) hpos.le,
      mul_le_mul_of_nonneg_left (le_max_right |s.1-t.1| |s.2-t.2|) hpos.le]
  constructor <;> linarith

private theorem closure_bound (S : Set ℝ) (g f : ℝ × ℝ → ℝ) (hg : Continuous g) (hf : Continuous f)
    (h : ∀ a ∈ S, ∀ b ∈ S, g (a,b) ≤ f (a,b)) {a b : ℝ} (ha : a∈closure S) (hb : b∈closure S) :
    g (a,b) ≤ f (a,b) := by
  let K := {z : ℝ × ℝ | g z ≤ f z}
  have hK : IsClosed K := isClosed_le hg hf
  have hin : S ×ˢ S ⊆ K := fun z hz => h _ hz.1 _ hz.2
  have hz : (a,b) ∈ closure (S ×ˢ S) := by rw [closure_prod_eq]; exact ⟨ha,hb⟩
  exact (hK.closure_subset_iff.mpr hin) hz

private theorem closed_est (n : ℕ) (F : Set ℝ) (S : Set ℝ) (E : ℝ)
    (h : ∀ a ∈ S, ∀ b ∈ S, error n a b F ≤ E*gauss.real (Ioo a b)*gauss.real F) :
    ∀ a ∈ closure S, ∀ b ∈ closure S, error n a b F ≤ E*gauss.real (Ioo a b)*gauss.real F := by
  have hc : Continuous (fun z : ℝ × ℝ => gauss.real (Ioo z.1 z.2)) := by simpa using contin univ
  intro a ha b hb
  apply closure_bound S (fun z => error n z.1 z.2 F) (fun z => E*gauss.real (Ioo z.1 z.2)*gauss.real F) _ _ h ha hb
  · exact ((contin ((gaussMap^[n]) ⁻¹' F)).sub (hc.mul (continuous_const (y:=gauss.real F)))).abs
  · exact ((continuous_const (y:=E)).mul hc).mul (continuous_const (y:=gauss.real F))

private theorem transfer (n k : ℕ) (F : Set ℝ) (E : ℝ) (hE : 0≤E)
    (est : ∀ a ∈ endpoints (2*k), ∀ b ∈ endpoints (2*k),
      error n a b F ≤ E*gauss.real (Ioo a b)*gauss.real F)
    (x y : ℝ) (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) :
    error n x y F ≤ gauss.real F * (E*gauss.real univ + 2*H*(1/4:ℝ)^k) := by
  obtain ⟨a,ha,b,hb,hax,hxb,hab⟩ := bracket k x hx
  obtain ⟨c,hc,d,hd,hcy,hyd,hcd⟩ := bracket k y hy
  let A := (gaussMap^[n]) ⁻¹' F
  let M (s t : ℝ) := gauss.real (Ioo s t)
  let J (s t : ℝ) := gauss.real (Ioo s t ∩ A)
  let f := gauss.real F
  have hf : 0≤f := measureReal_nonneg
  have hi : J b c ≤ J x y := measureReal_mono (inter_subset_inter_left _ (Ioo_subset_Ioo hxb hcy))
  have ho : J x y ≤ J a d := measureReal_mono (inter_subset_inter_left _ (Ioo_subset_Ioo hax hyd))
  have Hout := (abs_le.mp (closed_est n F _ E est a ha d hd)).2
  have Hin := (abs_le.mp (closed_est n F _ E est b hb c hc)).1
  change J a d-M a d*f ≤ E*M a d*f at Hout
  change -(E*M b c*f) ≤ J b c-M b c*f at Hin
  have per (a b c d : ℝ) : M a b ≤ M c d + H*(|a-c|+|b-d|) := by simpa [M] using perturb univ a b c d
  have mo := per a d x y
  have mi := per x y b c
  rw [abs_of_nonpos (sub_nonpos.mpr hax),abs_of_nonneg (sub_nonneg.mpr hyd)] at mo
  rw [abs_of_nonpos (sub_nonpos.mpr hxb),abs_of_nonneg (sub_nonneg.mpr hcy)] at mi
  have hm (s t : ℝ) : M s t ≤ gauss.real univ := measureReal_mono (subset_univ _)
  have ho' : M a d ≤ M x y+2*H*(1/4:ℝ)^k := by
    nlinarith [mul_le_mul_of_nonneg_left hab hpos.le,mul_le_mul_of_nonneg_left hcd hpos.le,
      mul_le_mul_of_nonneg_left hxb hpos.le,mul_le_mul_of_nonneg_left hcy hpos.le]
  have hi' : M x y ≤ M b c+2*H*(1/4:ℝ)^k := by
    nlinarith [mul_le_mul_of_nonneg_left hab hpos.le,mul_le_mul_of_nonneg_left hcd hpos.le,
      mul_le_mul_of_nonneg_left hax hpos.le,mul_le_mul_of_nonneg_left hyd hpos.le]
  change |J x y-M x y*f| ≤ f*_
  apply abs_le.mpr
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hi' hf, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hm b c) hE) hf]
  · nlinarith [mul_le_mul_of_nonneg_right ho' hf, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hm a d) hE) hf]
private theorem boundary_example :
    gauss.real (Ioo (49/100) (51/100)) * gauss.real (Ioo 0 (1/20)) <
      error 2 (49/100) (51/100) (Ioo 0 (1/20)) := by
  let E := Ioo (49/100:ℝ) (51/100)
  let F := Ioo (0:ℝ) (1/20)
  let J := Ioo (1/2:ℝ) (51/100)
  have hin : J ⊆ E ∩ (gaussMap^[2]) ⁻¹' F := by
    intro x hx
    obtain ⟨hl,hr⟩ := hx
    change 1/2 < x at hl
    change x < 51/100 at hr
    have hx0 : 0<x := by linarith
    have hx1 : x<1 := by linarith
    have eq1 {t : ℝ} (h1 : 1≤t⁻¹) (h2 : t⁻¹<2) : gaussMap t = t⁻¹-1 := by
      simp [gaussMap,Int.fract,show ⌊t⁻¹⌋ = (1:ℤ) from Int.floor_eq_iff.mpr (by norm_num; exact ⟨h1,h2⟩)]
    have ht : gaussMap x=x⁻¹-1 := eq1 ((one_le_inv₀ hx0).mpr hx1.le)
      ((inv_lt_comm₀ hx0 (by norm_num)).mpr (by norm_num at hl ⊢; exact hl))
    have hden : 0<1-x := by linarith
    have he : x⁻¹-1=(1-x)/x := by field_simp
    have hf : ((1-x)/x)⁻¹ = x/(1-x) := by rw [inv_div]
    have hr' : gaussMap (gaussMap x) = x/(1-x)-1 := by
      rw [ht,he,eq1, hf]
      · rw [hf,le_div_iff₀ hden]; linarith
      · rw [hf,div_lt_iff₀ hden]; linarith
    refine ⟨⟨by linarith,hr⟩,?_⟩
    change gaussMap (gaussMap x) ∈ Ioo 0 (1/20)
    rw [hr']
    constructor <;> field_simp <;> linarith
  have hlower : ENNReal.ofReal (H/2) • volume.restrict (Icc 0 1) ≤ gauss := by
    rw [gauss,← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=1))] with x hx
    apply ENNReal.ofReal_le_ofReal
    rw [max_eq_left hx.1,div_le_div_iff₀ (by norm_num) (by linarith [hx.1])]
    nlinarith [mul_le_mul_of_nonneg_left hx.2 hpos.le]
  have hlJ := hlower J
  have hJ : J ⊆ Icc (0:ℝ) 1 := fun x ⟨h1,h2⟩ => ⟨by linarith,by linarith⟩
  rw [Measure.smul_apply,Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr hJ,smul_eq_mul] at hlJ
  have low : H/200 ≤ gauss.real (E ∩ (gaussMap^[2]) ⁻¹' F) := by
    apply le_trans _ (measureReal_mono (μ:=gauss) hin)
    have hh := ENNReal.toReal_mono (measure_ne_top gauss J) hlJ
    rw [show volume J = ENNReal.ofReal (1/100) by dsimp [J]; rw [Real.volume_Ioo]; norm_num,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (by linarith [hpos]),ENNReal.toReal_ofReal (by norm_num)] at hh
    simpa only [measureReal_def] using (show H/200 ≤ (gauss J).toReal by linarith)
  have upper (a b : ℝ) (hab : a≤b) : gauss.real (Ioo a b) ≤ H*(b-a) := by
    apply (measureReal_mono (μ:=gauss) (show Ioo a b ⊆ uIcc a b by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self)).trans
    simpa [abs_of_nonpos (sub_nonpos.mpr hab)] using strip a b
  have he := upper (49/100) (51/100) (by norm_num)
  have hf := upper 0 (1/20) (by norm_num)
  have hsmall : H≤2 := by
    have h := one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at h
    change (log 2)⁻¹ ≤ 2
    rw [inv_le_comm₀ (log_pos (by norm_num)) (by norm_num)]
    linarith
  have he' : gauss.real E ≤ H/50 := by dsimp [E]; linarith
  have hf' : gauss.real F ≤ H/20 := by dsimp [F]; linarith
  have hprod := mul_le_mul he' hf' measureReal_nonneg (by linarith [hpos])
  change gauss.real E * gauss.real F < |gauss.real (E ∩ (gaussMap^[2]) ⁻¹' F)-gauss.real E*gauss.real F|
  apply lt_of_lt_of_le _ (le_abs_self _)
  nlinarith [mul_le_mul_of_nonneg_left hsmall hpos.le,hpos]

private theorem rate (q : ℝ) (hq : 0<q) (hq1 : q<1) (m₀ : ℕ) :
    ∃ D : ℝ, 0<D ∧ ∃ N : ℕ, ∀ n≥N, ∃ k m : ℕ, 0<k ∧ m₀ ≤ m ∧ n=m+2*k ∧
      q^sqrt m + (1/4:ℝ)^k ≤ D*q^sqrt n := by
  obtain ⟨A,hA,hA'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/4) (by norm_num)).eventually_lt_const
      (sq_pos_of_pos hq))).exists
  let L : ℝ := 2*(A:ℝ)+1
  refine ⟨1/(q^L)+1,by positivity,(2*A+m₀+1)^2,?_⟩
  intro n hn
  let u := n.sqrt
  have hu : 2*A+m₀+1 ≤ u := Nat.le_sqrt'.mpr hn
  have hu1 : 1≤u := by omega
  let k := A*u
  have hsq : u^2≤n := Nat.sqrt_le' n
  have hkn : 2*k+m₀ ≤ n := by
    dsimp [k]
    nlinarith [Nat.mul_le_mul_right u hu,Nat.mul_le_mul_right m₀ hu1]
  let m := n-2*k
  have hm : n = m + 2*k := by dsimp [m]; omega
  have hmr : (n:ℝ) = (m:ℝ) + 2*(A:ℝ)*(u:ℝ) := by
    calc (n:ℝ) = ((m+2*k:ℕ):ℝ) := by exact_mod_cast hm
         _ = _ := by dsimp [k]; push_cast; ring
  have hlow : (u:ℝ)^2 ≤ (n:ℝ) := by exact_mod_cast hsq
  have hhigh : sqrt n ≤ (u:ℝ)+1 := by
    apply (sqrt_le_iff).mpr ⟨by positivity,?_⟩
    exact_mod_cast (Nat.lt_succ_sqrt' n).le
  have huA : (2:ℝ)*A ≤ u := by exact_mod_cast (show 2*A≤u by omega)
  have hl : sqrt n-L ≤ sqrt m := by
    have hs : (u:ℝ)-2*A ≤ sqrt m := by
      apply (le_sqrt (by linarith) (by positivity)).mpr
      nlinarith [mul_nonneg (by positivity : 0 ≤ 2*(A:ℝ)) (sub_nonneg.mpr huA)]
    dsimp [L]; linarith
  have hqpow := rpow_le_rpow_of_exponent_ge hq hq1.le hl
  rw [rpow_sub hq] at hqpow
  have hbase : (1/4:ℝ)^k ≤ q ^ sqrt n := by
    dsimp [k]
    rw [pow_mul]
    apply (pow_le_pow_left₀ (by positivity) hA'.le u).trans
    rw [← pow_mul,← rpow_natCast]
    apply rpow_le_rpow_of_exponent_ge hq hq1.le
    push_cast
    have : (1:ℝ)≤u := by exact_mod_cast hu1
    linarith
  refine ⟨k,m,Nat.mul_pos hA (by omega),by dsimp [m]; omega,hm,?_⟩
  linarith [show (1/q^L+1)*q^sqrt n=q^sqrt n/q^L+q^sqrt n by ring]
end OMA.X_mo_391873

open MeasureTheory Set Real OMA.S_mo_391873 OMA.X_mo_391873

theorem OMA.solution : type_of% @OMA.S_mo_391873.main := by
  refine ⟨boundary_example,?_⟩
  intro q C m₀ hq hq1 hC hmix
  let B := 1+C*gauss.real univ+2*H
  have hB : 0<B := by dsimp [B]; nlinarith [hpos,mul_nonneg hC (measureReal_nonneg (μ:=gauss) (s:=univ))]
  have bound (k m : ℕ) (hk : 0<k) (hm : m₀ ≤ m) (a : ℝ) (ha : a∈Icc (0:ℝ) 1)
      (b : ℝ) (hb : b∈Icc (0:ℝ) 1) (F : Set ℝ) (hF : F⊆Icc 0 1) (hf : MeasurableSet F) :
      error (m+2*k) a b F ≤ B*gauss.real F*(q ^ sqrt m + (1/4:ℝ)^k) := by
    let E := C*q^sqrt m
    have he : 0≤E := mul_nonneg hC (rpow_nonneg hq.le _)
    have hh (s : ℝ) (hs : s∈endpoints (2*k)) (t : ℝ) (ht : t∈endpoints (2*k)) :
        error (m+2*k) s t F ≤ E*gauss.real (Ioo s t)*gauss.real F := by
      have hv := hmix (2*k) m (by omega) hm s hs t ht F hF hf
      dsimp [E]; linarith
    apply (transfer _ k F E he hh a b ha hb).trans
    rw [mul_comm B (gauss.real F), mul_assoc (gauss.real F) B]
    apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
    have h1 : C*gauss.real univ ≤ B := by dsimp [B]; linarith [hpos]
    have h2 : 2*H ≤ B := by dsimp [B]; nlinarith [mul_nonneg hC (measureReal_nonneg (μ:=gauss) (s:=univ))]
    dsimp [E]
    rw [mul_add]
    nlinarith [mul_le_mul_of_nonneg_right h1 (rpow_nonneg hq.le (sqrt m)),
      mul_le_mul_of_nonneg_right h2 (show 0 ≤ (1/4:ℝ)^k by positivity)]
  refine ⟨B,hB,bound,?_⟩
  obtain ⟨D,hD,N,hN⟩ := rate q hq hq1 m₀
  refine ⟨B*D,mul_pos hB hD,N,?_⟩
  intro n hn a ha b hb F hF hf
  obtain ⟨k,m,hk,hm,hn',he⟩ := hN n hn
  have h := bound k m hk hm a ha b hb F hF hf
  rw [← hn'] at h
  apply h.trans
  have hm' := mul_le_mul_of_nonneg_left he (mul_nonneg hB.le (measureReal_nonneg (μ:=gauss) (s:=F)))
  linarith
