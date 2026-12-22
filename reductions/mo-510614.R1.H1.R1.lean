import OMAReductions.R_mo_510614_R1

/-!
# From finite pivot probabilities to the first-row growth mean

We cut at the least terminal value of a longest prefix subsequence. The
two remaining strips grow from the same diagram. The finite pivot
identity uses their no-first-row-growth probabilities and the chance
that a permutation misses a rectangle. The second input is Okounkov's
one-step first-row mean, expressed entirely through the expected LIS of
ordinary uniform permutations (see Marciniak, Maślanka and Śniady,
arXiv:2005.13824, Proposition 2.8).

The proof uses finite Cauchy–Schwarz bounds, a telescoping estimate,
uniform control over a square-root window, and dominated convergence.
-/

namespace OMA.LISBoundaryAnalysis

open Real Filter Set MeasureTheory
open scoped Topology BigOperators

/-- The empty rectangle weight supplies exponential integrability, even
when the remaining diagram becomes small near the end of the sum. -/
private theorem gridSumLimit {a : ℕ→ℕ→ℕ→ℝ}
    (ha : ∀ m k h, 0 ≤ a m k h ∧ a m k h ≤ 1/(Real.sqrt ((m+1:ℕ):ℝ))) {t : ℝ} (ht : 0<t)
    (hlocal : ∀ s : ℝ, 0 ≤ s → Tendsto
      (fun n : ℕ => (Real.sqrt ((n:ℕ):ℝ))*a (n-(⌊t*(Real.sqrt ((n:ℕ):ℝ))⌋₊)-(⌊s*(Real.sqrt ((n:ℕ):ℝ))⌋₊)-1) (⌊t*(Real.sqrt ((n:ℕ):ℝ))⌋₊) (⌊s*(Real.sqrt ((n:ℕ):ℝ))⌋₊)) atTop (𝓝 (exp (-(t+s))))) :
    Tendsto (fun n : ℕ => ∑ h∈Finset.range n, (if (⌊t*(Real.sqrt ((n:ℕ):ℝ))⌋₊)+h+1 ≤ n then (∏ i∈Finset.range (h+1), (1-((⌊t*(Real.sqrt ((n:ℕ):ℝ))⌋₊):ℝ)/((n:ℝ)-i)))*a (n-(⌊t*(Real.sqrt ((n:ℕ):ℝ))⌋₊)-h-1) (⌊t*(Real.sqrt ((n:ℕ):ℝ))⌋₊) h else 0))
      atTop (𝓝 (exp (-t)/(1+t))) := by
  let scale (n : ℕ) := Real.sqrt n
  let cut (n : ℕ) (x : ℝ) := ⌊x*scale n⌋₊
  let gap (n k j : ℕ) : ℝ := ∏ i∈Finset.range j, (1-(k:ℝ)/((n:ℝ)-i))

  have scale_sq (n : ℕ) : (scale n)^2=n := Real.sq_sqrt (by positivity)
  have scale_pos {n : ℕ} (h : 0<n) : 0<scale n := Real.sqrt_pos.mpr (by exact_mod_cast h)
  have scale_nonneg (n : ℕ) : 0 ≤ scale n := Real.sqrt_nonneg _
  have scale_top : Tendsto scale atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have scale_inv : Tendsto (fun n => (scale n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp scale_top

  have cut_limit {x : ℝ} (hx : 0 ≤ x) : Tendsto (fun n => (cut n x:ℝ)/scale n) atTop (𝓝 x) := by
    have lo : Tendsto (fun n => x-(scale n)⁻¹) atTop (𝓝 x) := by
      simpa using (tendsto_const_nhds (x:=x)).sub scale_inv
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hs:=scale_pos (show 0<n by omega)
      have ht:=Nat.lt_floor_add_one (x*scale n)
      change x-(scale n)⁻¹ ≤ (⌊x*scale n⌋₊:ℝ)/scale n
      apply (le_div_iff₀ hs).mpr
      rw [sub_mul,inv_mul_cancel₀ hs.ne']
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hs:=scale_pos (show 0<n by omega)
      exact (div_le_iff₀ hs).mpr (Nat.floor_le (mul_nonneg hx hs.le))

  have next_limit {x : ℝ} (hx : 0 ≤ x) :
      Tendsto (fun n => ((cut n x+1:ℕ):ℝ)/scale n) atTop (𝓝 x) := by
    simpa only [Nat.cast_add,Nat.cast_one,add_div,one_div,add_zero] using (cut_limit hx).add scale_inv

  have cast_fraction {a : ℕ→ℕ} {z : ℝ}
      (ha : Tendsto (fun n => (a n:ℝ)/scale n) atTop (𝓝 z)) :
      Tendsto (fun n => (a n:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
    have he := ha.mul scale_inv
    rw [mul_zero] at he
    apply he.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [←scale_sq n]
    ring

  have gap_nonneg {n k j : ℕ} (ha : k+j ≤ n) : 0 ≤ gap n k j := by
    apply Finset.prod_nonneg
    intro i hi
    have h := Finset.mem_range.mp hi
    have hh : (k:ℝ) ≤ (n:ℝ)-i := by exact_mod_cast (show (k:ℤ) ≤ (n:ℤ)-i by omega)
    have hp : (0:ℝ)<(n:ℝ)-i := by exact_mod_cast (show (0:ℤ)<(n:ℤ)-i by omega)
    exact sub_nonneg.mpr ((div_le_one hp).mpr hh)

  have gap_upper {n k j : ℕ} (hn : 0<n) (ha : k+j ≤ n) :
      gap n k j ≤ exp (-(j:ℝ)*k/n) := by
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    calc
      _ ≤ ∏ _i∈Finset.range j, exp (-(k:ℝ)/n) := by
        apply Finset.prod_le_prod
        · intro i hi
          have h:=Finset.mem_range.mp hi
          have hp : (0:ℝ)<(n:ℝ)-i := by exact_mod_cast (show (0:ℤ)<(n:ℤ)-i by omega)
          have hk : (k:ℝ) ≤ (n:ℝ)-i := by exact_mod_cast (show (k:ℤ) ≤ (n:ℤ)-i by omega)
          exact sub_nonneg.mpr ((div_le_one hp).mpr hk)
        · intro i hi
          have h:=Finset.mem_range.mp hi
          have hp : (0:ℝ)<(n:ℝ)-i := by exact_mod_cast (show (0:ℤ)<(n:ℤ)-i by omega)
          have hh:=div_le_div_of_nonneg_left (show (0:ℝ) ≤ k by positivity) hp
            (sub_le_self (n:ℝ) (Nat.cast_nonneg i))
          calc
            _ ≤ -((k:ℝ)/n)+1 := by linarith
            _ ≤ exp (-((k:ℝ)/n)) := Real.add_one_le_exp _
            _ = _ := by rw [neg_div]
      _ = _ := by
        rw [Finset.prod_const,Finset.card_range,← Real.exp_nat_mul]
        congr 1
        ring

  have gap_lower {n k j : ℕ} (ha : k+j<n) :
      exp (-(j:ℝ)*k/((n:ℝ)-j-k)) ≤ gap n k j := by
    have hm : (0:ℝ)<(n:ℝ)-j-k := by exact_mod_cast (show (0:ℤ)<(n:ℤ)-j-k by omega)
    calc
      _ = ∏ _i∈Finset.range j, exp (-(k:ℝ)/((n:ℝ)-j-k)) := by
        rw [Finset.prod_const,Finset.card_range,←Real.exp_nat_mul]
        congr 1
        ring
      _ ≤ _ := by
        apply Finset.prod_le_prod (fun _ _ => (exp_pos _).le)
        intro i hi
        have h:=Finset.mem_range.mp hi
        have hle : (i:ℝ) ≤ j := by exact_mod_cast h.le
        have hp : (0:ℝ)<(n:ℝ)-i-k := by linarith
        have hk : (0:ℝ) ≤ k := by positivity
        have hd : (0:ℝ)<(n:ℝ)-i := by linarith
        have hz : 0<1-(k:ℝ)/((n:ℝ)-i) := sub_pos.mpr ((div_lt_one hd).mpr (by linarith))
        apply (Real.exp_le_exp.mpr _).trans_eq (Real.exp_log hz)
        have hl:=Real.one_sub_inv_le_log_of_pos hz
        have hr : 1-(1-(k:ℝ)/((n:ℝ)-i))⁻¹ = -(k:ℝ)/((n:ℝ)-i-k) := by
          field_simp [hd.ne',hp.ne',hz.ne']
          ring
        rw [hr] at hl
        have hfrac:=div_le_div_of_nonneg_left hk hm (show (n:ℝ)-j-k ≤ (n:ℝ)-i-k by linarith)
        rw [neg_div] at hl ⊢
        exact (neg_le_neg hfrac).trans hl

  have gap_limit {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
      Tendsto (fun n => gap n (cut n t) (cut n s+1)) atTop (𝓝 (exp (-s*t))) := by
    let k := fun n => cut n t
    let j := fun n => cut n s+1
    have kt : Tendsto (fun n => (k n:ℝ)/scale n) atTop (𝓝 t) := cut_limit ht
    have jt : Tendsto (fun n => (j n:ℝ)/scale n) atTop (𝓝 s) := next_limit hs
    have k0:=cast_fraction kt
    have j0:=cast_fraction jt
    have den : Tendsto (fun n => 1-((j n:ℝ)/(n:ℝ)+(k n:ℝ)/(n:ℝ))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (j0.add k0)
    have live : ∀ᶠ n in atTop, k n+j n<n := by
      filter_upwards [eventually_ge_atTop 1,den.eventually_const_lt zero_lt_one] with n hn hden
      have hpos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
      change 0<1-((j n:ℝ)/n+(k n:ℝ)/n) at hden
      rw [←add_div] at hden
      have hsum := (div_lt_one hpos).mp (show ((j n:ℝ)+k n)/n<1 by linarith)
      exact_mod_cast (show (k n:ℝ)+j n<n by linarith)
    have up : Tendsto (fun n => -(j n:ℝ)*k n/n) atTop (𝓝 (-s*t)) := by
      apply (jt.neg.mul kt).congr'
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [←scale_sq n]
      ring
    have lo : Tendsto (fun n => -(j n:ℝ)*k n/((n:ℝ)-j n-k n)) atTop (𝓝 (-s*t)) := by
      have a := up.div den one_ne_zero
      rw [div_one] at a
      apply a.congr'
      filter_upwards [eventually_ge_atTop 1,live] with n hn ha
      have nz : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
      have dm : (n:ℝ)-j n-k n ≠0 := by exact_mod_cast (show (n:ℤ)-j n-k n≠0 by omega)
      change (-(j n:ℝ)*k n/n)/(1-((j n:ℝ)/n+(k n:ℝ)/n)) = _
      have hr : 1-((j n:ℝ)/n+(k n:ℝ)/n)=((n:ℝ)-j n-k n)/n := by
        field_simp [nz]
        ring
      rw [hr]
      field_simp [nz,dm]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (Real.continuous_exp.continuousAt.tendsto.comp lo) (Real.continuous_exp.continuousAt.tendsto.comp up)
      (live.mono (fun _ h => gap_lower h)) (live.mono (fun _ h => gap_upper (by omega) h.le))

  let mass (a : ℕ→ℕ→ℕ→ℝ) (n k h : ℕ) :=
    if k+h+1 ≤ n then gap n k (h+1) * a (n-k-h-1) k h else 0

  have mass_rule (a) (n k h : ℕ) : mass a n k h =
      (if k+h+1 ≤ n then gap n k (h+1)*a (n-k-h-1) k h else 0) := rfl
  let cell (n h : ℕ) : Set ℝ := Ico ((h:ℝ)/scale n) (((h:ℝ)+1)/scale n)
  let strip (a : ℕ→ℕ→ℕ→ℝ) (n k : ℕ) (s : ℝ) :=
    ∑ h∈Finset.range n, (cell n h).indicator (fun _ => scale n*mass a n k h) s

  have step_meas (a) (n k) : Measurable (strip a n k) :=
    Finset.measurable_sum _ (fun _ _ => measurable_const.indicator measurableSet_Ico)

  have strip_neg (a) {n k} {s : ℝ} (hs : s<0) : strip a n k s=0 := by
    apply Finset.sum_eq_zero
    intro h _
    apply indicator_of_notMem
    intro hm
    exact (not_lt_of_ge hm.1 (hs.trans_le (div_nonneg (Nat.cast_nonneg h) (scale_nonneg n))))

  have cell_iff {n : ℕ} (hn : 0<n) {s : ℝ} (hs : 0 ≤ s) (h : ℕ) :
      s∈cell n h ↔ cut n s=h := by
    have hn':=scale_pos hn
    change (h:ℝ)/scale n ≤ s ∧ s<((h:ℝ)+1)/scale n ↔ ⌊s*scale n⌋₊=h
    rw [Nat.floor_eq_iff (mul_nonneg hs hn'.le),div_le_iff₀ hn',lt_div_iff₀ hn']

  have strip_nonneg_arg (a) {n k} (hn : 0<n) {s : ℝ} (hs : 0 ≤ s) :
      strip a n k s=scale n*mass a n k (cut n s) := by
    classical
    by_cases ha : cut n s<n
    · unfold strip
      rw [Finset.sum_eq_single (cut n s)]
      · exact indicator_of_mem ((cell_iff hn hs _).mpr rfl) _
      · intro h hh hne
        exact indicator_of_notMem (fun hc => hne ((cell_iff hn hs _).mp hc).symm) _
      · simp [ha]
    · have hdead : ¬k+cut n s+1 ≤ n := by omega
      rw [mass_rule,if_neg hdead,mul_zero]
      apply Finset.sum_eq_zero
      intro h hh
      have hlt := Finset.mem_range.mp hh
      exact indicator_of_notMem (fun hc => ha ((cell_iff hn hs _).mp hc ▸ hlt)) _

  have integral_strip (a) {n : ℕ} (hn : 0<n) (k : ℕ) :
      (∫ s : ℝ, strip a n k s) = ∑ h∈Finset.range n, mass a n k h := by
    have hs:=scale_pos hn
    unfold strip
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro h _
      unfold cell
      rw [integral_indicator_const _ measurableSet_Ico,Real.volume_real_Ico,smul_eq_mul]
      have hdiff : ((h:ℝ)+1)/scale n-(h:ℝ)/scale n=1/scale n := by ring
      rw [hdiff,max_eq_left (by positivity)]
      field_simp
    · intro h _
      exact (integrableOn_const (measure_Ico_lt_top.ne)).integrable_indicator measurableSet_Ico

  have eventually_live {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
      ∀ᶠ n : ℕ in atTop, cut n t+cut n s+1 ≤ n := by
    have a := (cast_fraction (cut_limit ht)).add (cast_fraction (next_limit hs))
    simp only [add_zero] at a
    filter_upwards [eventually_ge_atTop 1,a.eventually_lt_const zero_lt_one] with n hn hh
    change ((cut n t:ℝ)/n+((cut n s+1:ℕ):ℝ)/n)<1 at hh
    rw [←add_div] at hh
    have hpos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have he := (div_lt_one hpos).mp hh
    exact_mod_cast (show (cut n t:ℝ)+(cut n s:ℝ)+1 ≤ n by push_cast at he;linarith)

  have pointwise {a : ℕ→ℕ→ℕ→ℝ} {t s : ℝ} (ht : 0<t) (hs : 0 ≤ s)
      (ha : Tendsto (fun n => scale n*a (n-cut n t-cut n s-1) (cut n t) (cut n s))
        atTop (𝓝 (exp (-(t+s))))) :
      Tendsto (fun n => strip a n (cut n t) s) atTop (𝓝 (exp (-t)*exp (-(1+t)*s))) := by
    have z := (gap_limit ht.le hs).mul ha
    have e : exp (-s*t)*exp (-(t+s))=exp (-t)*exp (-(1+t)*s) := by rw [←Real.exp_add,←Real.exp_add];congr 1;ring
    rw [e] at z
    apply z.congr'
    filter_upwards [eventually_ge_atTop 1,eventually_live ht.le hs] with n hn hlive
    rw [strip_nonneg_arg a (by omega) hs,mass_rule,if_pos hlive]
    ring

  have eventual_domination {a : ℕ→ℕ→ℕ→ℝ}
      (ha : ∀ m k h, 0 ≤ a m k h ∧ a m k h ≤ 1/scale (m+1)) {t : ℝ} (ht : 0<t) :
      ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0 ≤ s →
        |strip a n (cut n t) s| ≤ 2*(1+s)*exp (-(t/2)*s) := by
    have kt:=cut_limit ht.le
    filter_upwards [eventually_ge_atTop 1,kt.eventually_const_lt (show t/2<t by linarith),
      (cast_fraction kt).eventually_lt_const (show (0:ℝ)<1/4 by norm_num)] with n hn hlo hhi
    intro s hs
    let k := cut n t
    let h := cut n s
    let m := n-k-h-1
    have nn : 0<n := by omega
    have np : (0:ℝ)<n := by exact_mod_cast nn
    have sn := scale_pos nn
    have sn1 : 1 ≤ scale n := by
      have e:=scale_sq n
      have v : (1:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have sm := scale_pos (Nat.zero_lt_succ m)
    have sm1 : 1 ≤ scale (m+1) := by
      have e:=scale_sq (m+1)
      push_cast at e
      have z : (0:ℝ) ≤ m := by positivity
      nlinarith
    have kl : (t/2)*scale n ≤ (k:ℝ) := (lt_div_iff₀ sn).mp hlo |>.le
    have kh : (k:ℝ)<(1/4)*(n:ℝ) := (div_lt_iff₀ np).mp hhi
    have below : (h:ℝ) ≤ s*scale n := Nat.floor_le (mul_nonneg hs sn.le)
    have above : s*scale n < (h:ℝ)+1 := Nat.lt_floor_add_one _
    rw [strip_nonneg_arg a nn hs]
    change |scale n * mass a n k h| ≤ _
    by_cases live : k+h+1 ≤ n
    · rw [mass_rule,if_pos live]
      have live' : k+(h+1) ≤ n := by omega
      have wa:=gap_nonneg live'
      have av:=ha m k h
      change |scale n*(gap n k (h+1)*a m k h)| ≤ _
      rw [abs_of_nonneg (mul_nonneg sn.le (mul_nonneg wa av.1))]
      have size : (m:ℝ)+(k:ℝ)+(h:ℝ)+1=(n:ℝ) := by
        exact_mod_cast (show m+k+h+1=n by dsimp [m];omega)
      have cp : scale n*a m k h ≤ 2*(1+s) := by
        by_cases jlow : (h:ℝ)+1 ≤ (n:ℝ)/2
        · have sml : scale n ≤ 2*scale (m+1) := by
            apply (sq_le_sq₀ sn.le (by positivity)).mp
            have hsq:=scale_sq (m+1)
            push_cast at hsq
            rw [scale_sq]
            nlinarith
          calc
            _ ≤ scale n*(1/scale (m+1)) := mul_le_mul_of_nonneg_left av.2 sn.le
            _ ≤ 2 := by rw [mul_one_div];exact (div_le_iff₀ sm).mpr sml
            _ ≤ _ := by linarith
        · have sml : scale n ≤ 2*(1+s) := by
            apply (le_of_mul_le_mul_right _ sn)
            calc
              scale n*scale n = (n:ℝ) := by simpa [pow_two] using scale_sq n
              _ ≤ 2*(1+s)*scale n := by nlinarith
          have al : a m k h ≤ 1 := av.2.trans ((div_le_one sm).mpr sm1)
          exact (mul_le_of_le_one_right sn.le al).trans sml
      have wp : gap n k (h+1) ≤ exp (-(t/2)*s) := by
        apply (gap_upper nn live').trans
        apply Real.exp_le_exp.mpr
        have hz := mul_le_mul above.le kl (mul_nonneg (by linarith) sn.le) (by positivity)
        have bound : (t/2)*s ≤ ((h:ℝ)+1)*k/n := by
          apply (le_div_iff₀ np).mpr
          calc
            _ = (s*scale n)*((t/2)*scale n) := by rw [←scale_sq n];ring
            _ ≤ _ := hz
        push_cast
        simp only [neg_mul,neg_div]
        exact neg_le_neg bound
      calc
        _ = (scale n*a m k h)*gap n k (h+1) := by ring
        _ ≤ _ := mul_le_mul cp wp wa (by positivity)
    · rw [mass_rule,if_neg live,mul_zero,abs_zero]
      positivity

  let f (s : ℝ) := (Ici (0:ℝ)).indicator (fun x => exp (-t)*exp (-(1+t)*x)) s
  let bound (s : ℝ) := (Ici (0:ℝ)).indicator (fun x => 2*(1+x)*exp (-(t/2)*x)) s
  have ai : IntegrableOn (fun x : ℝ => exp (-(t/2)*x)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) _
  have bi : IntegrableOn (fun x : ℝ => x*exp (-(t/2)*x)) (Ioi 0) := by
    simpa using (integrableOn_rpow_mul_exp_neg_mul_rpow (s:=1) (p:=1) (b:=t/2)
      (by norm_num) (by norm_num) (by linarith))
  have Ib : Integrable bound := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Ici
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    apply ((ai.add bi).const_mul (2:ℝ)).congr
    apply ae_of_all
    intro x
    simp only [Pi.add_apply]
    ring
  have dct : Tendsto (fun n => ∫ x : ℝ, strip a n (cut n t) x) atTop (𝓝 (∫ x : ℝ, f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ Ib ?_
    · exact Eventually.of_forall (fun n => (step_meas a n _).aestronglyMeasurable)
    · filter_upwards [eventual_domination ha ht] with n hb
      apply ae_of_all
      intro s
      by_cases hs : 0 ≤ s
      · simpa only [Real.norm_eq_abs,bound,indicator_of_mem (show s∈Ici 0 from hs)] using hb s hs
      · simp [bound,hs,strip_neg a (lt_of_not_ge hs)]
    · apply ae_of_all
      intro s
      by_cases hs : 0 ≤ s
      · simpa only [f,indicator_of_mem (show s∈Ici 0 from hs)] using pointwise ht hs (hlocal s hs)
      · simp [f,hs,strip_neg a (lt_of_not_ge hs)]
  have fi : (∫ x : ℝ, f x)=exp (-t)/(1+t) := by
    unfold f
    rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,integral_const_mul,
      integral_exp_mul_Ioi (by linarith) 0]
    rw [mul_zero,Real.exp_zero,neg_div_neg_eq,mul_one_div]
  rw [fi] at dct
  exact dct.congr' ((eventually_ge_atTop 1).mono (fun n hn => integral_strip a (by omega) _))

/-- A stochastic branching kernel with an injective distinguished edge.
Stationarity controls the ordinary steps. The exact square identity on
the distinguished edge controls the step forced at the pivot. -/
private theorem kernelLimit {C : ℕ → Type} [∀ n, Fintype (C n)] [∀ n, DecidableEq (C n)]
    (mu : {n : ℕ} → C n → ℝ) (kernel : {n : ℕ} → C n → C (n+1) → ℝ)
    (top : {n : ℕ} → C n → C (n+1)) (avoid : ℕ → {n : ℕ} → C n → ℝ)
    (mu_nonneg : ∀ {n} (z : C n), 0 ≤ mu z)
    (mu_sum : ∀ n, (∑ z : C n, mu z)=1)
    (kernel_nonneg : ∀ {n} (z : C n) v, 0 ≤ kernel z v)
    (kernel_sum : ∀ {n} (z : C n), (∑ v, kernel z v)=1)
    (transport : ∀ {n} (v : C (n+1)), (∑ z, mu z*kernel z v)=mu v)
    (top_inj : ∀ {n}, Function.Injective (@top n))
    (forced : ∀ {n} (z : C n), mu z*(Real.sqrt ((n+1:ℕ):ℝ)*kernel z (top z))^2=mu (top z))
    (q0 : ∀ {n} (z : C n), avoid 0 z=1)
    (qs : ∀ (h : ℕ) {n} (z : C n),
      avoid (h+1) z=∑ v, if v=top z then 0 else kernel z v*avoid h v)
    (growth : Tendsto (fun m : ℕ => Real.sqrt ((m+1:ℕ):ℝ)*
      ∑ z : C m, mu z*kernel z (top z)) atTop (𝓝 1)) :
    let a (m k h : ℕ) := ∑ z : C m, mu z * avoid k z * kernel z (top z) * avoid h (top z)
    (∀ m k h, 0 ≤ a m k h ∧ a m k h ≤ 1/(Real.sqrt ((m+1:ℕ):ℝ))) ∧
    ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → Tendsto
      (fun n : ℕ => (Real.sqrt ((n:ℕ):ℝ))*a (n-(⌊t*(Real.sqrt ((n:ℕ):ℝ))⌋₊)-(⌊s*(Real.sqrt ((n:ℕ):ℝ))⌋₊)-1) (⌊t*(Real.sqrt ((n:ℕ):ℝ))⌋₊) (⌊s*(Real.sqrt ((n:ℕ):ℝ))⌋₊)) atTop (𝓝 (exp (-(t+s)))) := by
  let scale (n : ℕ) := Real.sqrt n
  let cut (n : ℕ) (x : ℝ) := ⌊x*scale n⌋₊

  have scale_sq (n : ℕ) : (scale n)^2=n := Real.sq_sqrt (by positivity)
  have scale_pos {n : ℕ} (h : 0<n) : 0<scale n := Real.sqrt_pos.mpr (by exact_mod_cast h)
  have scale_nonneg (n : ℕ) : 0 ≤ scale n := Real.sqrt_nonneg _
  have scale_top : Tendsto scale atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have scale_inv : Tendsto (fun n => (scale n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp scale_top

  have cut_limit {x : ℝ} (hx : 0 ≤ x) : Tendsto (fun n => (cut n x:ℝ)/scale n) atTop (𝓝 x) := by
    have lo : Tendsto (fun n => x-(scale n)⁻¹) atTop (𝓝 x) := by
      simpa using (tendsto_const_nhds (x:=x)).sub scale_inv
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hs:=scale_pos (show 0<n by omega)
      have ht:=Nat.lt_floor_add_one (x*scale n)
      change x-(scale n)⁻¹ ≤ (⌊x*scale n⌋₊:ℝ)/scale n
      apply (le_div_iff₀ hs).mpr
      rw [sub_mul,inv_mul_cancel₀ hs.ne']
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hs:=scale_pos (show 0<n by omega)
      exact (div_le_iff₀ hs).mpr (Nat.floor_le (mul_nonneg hx hs.le))

  have next_limit {x : ℝ} (hx : 0 ≤ x) :
      Tendsto (fun n => ((cut n x+1:ℕ):ℝ)/scale n) atTop (𝓝 x) := by
    simpa only [Nat.cast_add,Nat.cast_one,add_div,one_div,add_zero] using (cut_limit hx).add scale_inv

  have cast_fraction {a : ℕ→ℕ} {z : ℝ}
      (ha : Tendsto (fun n => (a n:ℝ)/scale n) atTop (𝓝 z)) :
      Tendsto (fun n => (a n:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
    have he := ha.mul scale_inv
    rw [mul_zero] at he
    apply he.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [←scale_sq n]
    ring

  have eventually_live {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
      ∀ᶠ n : ℕ in atTop, cut n t+cut n s+1 ≤ n := by
    have a := (cast_fraction (cut_limit ht)).add (cast_fraction (next_limit hs))
    simp only [add_zero] at a
    filter_upwards [eventually_ge_atTop 1,a.eventually_lt_const zero_lt_one] with n hn hh
    change ((cut n t:ℝ)/n+((cut n s+1:ℕ):ℝ)/n)<1 at hh
    rw [←add_div] at hh
    have hpos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have he := (div_lt_one hpos).mp hh
    exact_mod_cast (show (cut n t:ℝ)+(cut n s:ℝ)+1 ≤ n by push_cast at he;linarith)

  let spike {n} (z : C n) := kernel z (top z)
  let fork (m k h : ℕ) := ∑ z : C m, mu z * avoid k z * spike z * avoid h (top z)

  let avg {n} (f : C n→ℝ) := ∑ s, mu s*f s

  have stationarity {n} (f : C (n+1)→ℝ) :
      avg (fun s : C n => ∑ t, kernel s t*f t)=avg f := by
    unfold avg
    simp only [Finset.mul_sum,←mul_assoc]
    rw [Finset.sum_comm]
    simp only [←Finset.sum_mul,transport]

  have spike_nonneg {n} (s : C n) : 0 ≤ spike s := kernel_nonneg _ _

  have avoid_bounds (h : ℕ) {n} (s : C n) : 0 ≤ avoid h s ∧ avoid h s ≤ 1 := by
    induction h generalizing n with
    | zero => simp [q0]
    | succ h ih =>
      rw [qs]
      constructor
      · apply Finset.sum_nonneg
        intro t _
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (kernel_nonneg _ _) (ih t).1
      · rw [←kernel_sum s]
        apply Finset.sum_le_sum
        intro t _
        split_ifs
        · exact kernel_nonneg _ _
        · exact mul_le_of_le_one_right (kernel_nonneg _ _) (ih t).2

  have top_square_sum {n} (f : C (n+1)→ℝ) (hf : ∀ t, 0 ≤ f t) :
      (∑ s : C n, f (top s)) ≤ ∑ t : C (n+1), f t := by
    let e : C n ↪ C (n+1) := ⟨top,top_inj⟩
    have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.map e))
      (f:=f) (fun t _ _ => hf t)
    rw [Finset.sum_map] at h
    exact h

  have spike_sq_point {n} (s : C n) : mu s*(scale (n+1)*spike s)^2=mu (top s) := forced s
  have normalized_second (n : ℕ) :
      avg (fun s : C n => (scale (n+1)*spike s)^2) ≤ 1 := by
    unfold avg
    simp only [spike_sq_point]
    have h:=top_square_sum (fun t : C (n+1) => mu t) (fun _ => mu_nonneg _)
    rw [mu_sum] at h
    exact h

  have avg_nonneg {n} {f : C n→ℝ} (h : ∀ s, 0 ≤ f s) : 0 ≤ avg f :=
    Finset.sum_nonneg (fun s _ => mul_nonneg (mu_nonneg s) (h s))

  have avg_mono {n} {f g : C n→ℝ} (h : ∀ s, f s ≤ g s) : avg f ≤ avg g :=
    Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (h s) (mu_nonneg s))

  have avg_const {n} (a : ℝ) : avg (fun _ : C n => a)=a := by
    simp [avg,←Finset.sum_mul,mu_sum]

  have avg_const_mul {n} (a : ℝ) (f : C n→ℝ) : avg (fun s => a*f s)=a*avg f := by
    unfold avg
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro _ _
    ring

  have avg_cs {n} (f g : C n→ℝ) :
      avg (fun s => f s*g s)^2 ≤ avg (fun s => f s^2)*avg (fun s => g s^2) := by
    let F s := sqrt (mu s)*f s
    let G s := sqrt (mu s)*g s
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ F G
    have p (s) : F s*G s=mu s*(f s*g s) := by
      dsimp [F,G]
      nlinarith only [show (sqrt (mu s))^2 * (f s*g s)=mu s*(f s*g s) by rw [Real.sq_sqrt (mu_nonneg s)]]
    have pf (s) : F s^2=mu s*f s^2 := by rw [show F s=sqrt (mu s)*f s from rfl,mul_pow,Real.sq_sqrt (mu_nonneg s)]
    have pg (s) : G s^2=mu s*g s^2 := by rw [show G s=sqrt (mu s)*g s from rfl,mul_pow,Real.sq_sqrt (mu_nonneg s)]
    simpa only [p,pf,pg,avg] using cs

  have avg_sq {n} (f : C n→ℝ) : avg f^2 ≤ avg (fun s => f s^2) := by
    simpa only [mul_one,one_pow,avg_const] using avg_cs f (fun _ => 1)

  have spike_cap (n : ℕ) : avg (@spike n) ≤ 1/scale (n+1) := by
    have hn:=scale_pos (Nat.zero_lt_succ n)
    have a:=(avg_sq (fun s : C n => scale (n+1)*spike s)).trans (normalized_second n)
    rw [avg_const_mul] at a
    apply (le_div_iff₀ hn).mpr
    nlinarith

  have fork_cap (m k h : ℕ) : 0 ≤ fork m k h ∧ fork m k h ≤ 1/scale (m+1) := by
    constructor
    · apply Finset.sum_nonneg
      intro s _
      exact mul_nonneg (mul_nonneg (mul_nonneg (mu_nonneg _) (avoid_bounds k s).1) (spike_nonneg _))
        (avoid_bounds h (top s)).1
    · apply le_trans _ (spike_cap m)
      apply Finset.sum_le_sum
      intro s _
      have a0:=mu_nonneg s
      have a1:=avoid_bounds k s
      have a2:=spike_nonneg s
      have a3:=avoid_bounds h (top s)
      exact (mul_le_of_le_one_right (mul_nonneg (mul_nonneg a0 a1.1) a2) a3.2).trans
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right a0 a1.2) a2)

  let avoidKernel {n} (s : C n) (t : C (n+1)) :=
    if t=top s then 0 else kernel s t

  have omit_bounds {n} (s : C n) (t : C (n+1)) :
      0 ≤ avoidKernel s t ∧ avoidKernel s t ≤ kernel s t := by
    by_cases h : t=top s <;> simp [avoidKernel,h,kernel_nonneg]

  have omit_sum {n} (s : C n) : (∑ t, avoidKernel s t)=1-spike s := by
    have he (t : C (n+1)) : avoidKernel s t=kernel s t-(if t=top s then spike s else 0) := by
      by_cases ht : t=top s
      · subst t
        simp [avoidKernel,spike]
      · simp [avoidKernel,ht]
    simp only [he,Finset.sum_sub_distrib,kernel_sum]
    simp

  have avoid_next (h : ℕ) {n} (s : C n) :
      avoid (h+1) s=∑ t,avoidKernel s t*avoid h t := by
    rw [qs]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t=top s <;> simp [avoidKernel,ht]

  have avg_add {n} (f g : C n→ℝ) : avg (fun s => f s+g s)=avg f+avg g := by
    simp [avg,mul_add,Finset.sum_add_distrib]

  have avg_sub {n} (f g : C n→ℝ) : avg (fun s => f s-g s)=avg f-avg g := by
    simp [avg,mul_sub,Finset.sum_sub_distrib]

  have abs_avg {n} (f : C n→ℝ) : |avg f| ≤ avg (fun s => |f s|) := by
    simpa only [avg,abs_mul,abs_of_nonneg (mu_nonneg _)] using
      (Finset.abs_sum_le_sum_abs (fun s : C n => mu s*f s) Finset.univ)

  let dev (m h : ℕ) (d : ℝ) :=
    avg (fun s : C m => |avoid h s-(1-d)^h|)

  let err (m : ℕ) (d : ℝ) := avg (fun s : C m => |spike s-d|)

  have dev_nonneg (m h d) : 0 ≤ dev m h d := avg_nonneg (fun _ => abs_nonneg _)

  have dev_next {m h : ℕ} {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) :
      dev m (h+1) d ≤ dev (m+1) h d + err m d := by
    let c:=1-d
    have cp : 0 ≤ c := sub_nonneg.mpr hd'
    have c1 : c ≤ 1 := sub_le_self _ hd
    have ph : 0 ≤ c^h := pow_nonneg cp h
    have p1 : c^h ≤ 1 := pow_le_one₀ cp c1
    have one (s : C m) : |avoid (h+1) s-c^(h+1)| ≤
        (∑ t, kernel s t*|avoid h t-c^h|)+|spike s-d| := by
      have e : avoid (h+1) s-c^(h+1) =
          (∑ t,avoidKernel s t*(avoid h t-c^h))+(d-spike s)*c^h := by
        rw [avoid_next,pow_succ]
        simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,omit_sum]
        dsimp [c]
        ring
      rw [e]
      apply (abs_add_le _ _).trans
      apply add_le_add
      · apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro t _
        rw [abs_mul,abs_of_nonneg (omit_bounds s t).1]
        exact mul_le_mul_of_nonneg_right (omit_bounds s t).2 (abs_nonneg _)
      · rw [abs_mul,abs_sub_comm,abs_of_nonneg ph]
        exact mul_le_of_le_one_right (abs_nonneg _) p1
    have a:=avg_mono one
    rw [avg_add,stationarity] at a
    exact a

  have dev_bound {m h : ℕ} {d E : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
      (he : ∀ i : ℕ, i<h → err (m+i) d ≤ E) : dev m h d ≤ (h:ℝ)*E := by
    induction h generalizing m with
    | zero => simp [dev,q0,avg_const]
    | succ h ih =>
      have hy : dev (m+1) h d ≤ (h:ℝ)*E := ih (fun i hi => by
        simpa only [Nat.add_assoc,Nat.add_comm 1 i] using he (i+1) (by omega))
      have hz : err m d ≤ E := by simpa using he 0 (by omega)
      have he' := (dev_next (m:=m) (h:=h) hd hd').trans (add_le_add hy hz)
      push_cast
      linarith

  let spikeError (m : ℕ) := avg (fun s : C m => |scale (m+1)*spike s-1|)

  let FirstMean : Prop := Tendsto (fun m => scale (m+1)*avg (@spike m)) atTop (𝓝 1)

  have spikeError_sq (m : ℕ) :
      (spikeError m)^2 ≤ 2-2*(scale (m+1)*avg (@spike m)) := by
    have h:=avg_sq (fun s : C m => |scale (m+1)*spike s-1|)
    simp only [sq_abs] at h
    have id' (s : C m) : (scale (m+1)*spike s-1)^2 =
        (scale (m+1)*spike s)^2-2*(scale (m+1)*spike s)+1 := by ring
    simp only [id',avg_add,avg_sub,avg_const_mul,avg_const] at h
    have h2:=normalized_second m
    change spikeError m^2 ≤ _ at h
    linarith

  have spikeError_limit (hm : FirstMean) : Tendsto spikeError atTop (𝓝 0) := by
    have hh : Tendsto (fun m => 2-2*(scale (m+1)*avg (@spike m))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x:=(2:ℝ))).sub (hm.const_mul 2)
    have hs : Tendsto (fun m => (spikeError m)^2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => sq_nonneg _) spikeError_sq
    have hroot:=Real.continuous_sqrt.continuousAt.tendsto.comp hs
    have e (m : ℕ) : sqrt (spikeError m^2)=spikeError m := Real.sqrt_sq (avg_nonneg (fun _ => abs_nonneg _))
    simpa only [Function.comp_def,Real.sqrt_zero,e] using hroot

  have initial_cs {m : ℕ} (b : C m→ℝ) :
      (scale (m+1)*avg (fun s => spike s*b s))^2 ≤ avg (fun s => b s^2) := by
    have e (s : C m) : (scale (m+1)*spike s)*b s=scale (m+1)*(spike s*b s) := mul_assoc ..
    have h:=avg_cs (fun s : C m => scale (m+1)*spike s) b
    simp only [e,avg_const_mul] at h
    exact h.trans (mul_le_of_le_one_left (avg_nonneg (fun _ => sq_nonneg _)) (normalized_second m))

  have forced_cs {m : ℕ} (b : C (m+1)→ℝ) :
      (scale (m+1)*avg (fun s : C m => spike s*b (top s)))^2 ≤ avg (fun t => b t^2) := by
    let F (s : C m) := sqrt (mu s)
    let G (s : C m) := sqrt (mu (top s))*b (top s)
    have fac (s : C m) :
        sqrt (mu s)*sqrt (mu (top s))=mu s*(scale (m+1)*spike s) := by
      apply (sq_eq_sq₀ (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
        (mul_nonneg (mu_nonneg _) (mul_nonneg (scale_nonneg _) (spike_nonneg _)))).mp
      rw [mul_pow,Real.sq_sqrt (mu_nonneg _),Real.sq_sqrt (mu_nonneg _)]
      have e : mu s*(scale (m+1)*spike s)^2=mu (top s) := spike_sq_point s
      rw [←e,mul_pow]
      ring
    have hf (s : C m) : F s^2=mu s := Real.sq_sqrt (mu_nonneg _)
    have hg (s : C m) : G s^2=mu (top s)*b (top s)^2 := by
      dsimp [G]
      rw [mul_pow,Real.sq_sqrt (mu_nonneg _)]
    have hfg (s : C m) : F s*G s=scale (m+1)*(mu s*(spike s*b (top s))) := by
      dsimp [F,G]
      rw [←mul_assoc,fac]
      ring
    have h:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ F G
    simp only [hf,hg,hfg,←Finset.mul_sum,mu_sum,one_mul] at h
    exact h.trans (top_square_sum (fun t : C (m+1) => mu t*b t^2)
      (fun t => mul_nonneg (mu_nonneg _) (sq_nonneg _)))

  let baseSize (n : ℕ) (t s : ℝ) := n-cut n t-cut n s-1

  have baseSize_le (n : ℕ) (t s : ℝ) : baseSize n t s ≤ n := by unfold baseSize;omega

  have base_fraction {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
      Tendsto (fun n => (baseSize n t s:ℝ)/(n:ℝ)) atTop (𝓝 1) := by
    have a:= (cast_fraction (cut_limit ht)).add (cast_fraction (next_limit hs))
    have b:=(tendsto_const_nhds (x:=(1:ℝ))).sub a
    simp only [add_zero,sub_zero] at b
    apply b.congr'
    filter_upwards [eventually_live ht hs,eventually_ge_atTop 1] with n hl hn
    have nz : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
    have eqn : (baseSize n t s:ℝ)+(cut n t:ℝ)+((cut n s+1:ℕ):ℝ)=n := by
      exact_mod_cast (show baseSize n t s+cut n t+(cut n s+1)=n by unfold baseSize;omega)
    change 1-((cut n t:ℝ)/n+((cut n s+1:ℕ):ℝ)/n)=_
    field_simp [nz]
    linarith

  have window_size {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) {g : ℕ→ℕ}
      (hlo : ∀ n, baseSize n t s ≤ g n) (hhi : ∀ n, g n ≤ n) :
      Tendsto g atTop atTop ∧ Tendsto (fun n => scale n/scale (g n+1)) atTop (𝓝 1) := by
    have frac : Tendsto (fun n => (g n:ℝ)/(n:ℝ)) atTop (𝓝 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' (base_fraction ht hs) tendsto_const_nhds
        (Eventually.of_forall (fun n => div_le_div_of_nonneg_right (by exact_mod_cast hlo n) (Nat.cast_nonneg n)))
        (by filter_upwards [eventually_ge_atTop 1] with n hn
            exact (div_le_one (by exact_mod_cast (show 0<n by omega))).mpr (by exact_mod_cast hhi n))
    have gt : Tendsto g atTop atTop := by
      apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
      apply (Tendsto.pos_mul_atTop zero_lt_one frac tendsto_natCast_atTop_atTop).congr'
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact div_mul_cancel₀ _ (by exact_mod_cast (show n≠0 by omega))
    have o : Tendsto (fun n : ℕ => (1:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have next : Tendsto (fun n => ((g n+1:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 1) := by
      simpa only [Nat.cast_add,Nat.cast_one,add_div,add_zero] using frac.add o
    have inv := (tendsto_const_nhds (x:=(1:ℝ))).div next one_ne_zero
    simp only [div_one] at inv
    have root:=Real.continuous_sqrt.continuousAt.tendsto.comp inv
    rw [Real.sqrt_one] at root
    refine ⟨gt,root.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    change sqrt (1/(((g n+1:ℕ):ℝ)/n))=sqrt n/sqrt ((g n+1:ℕ):ℝ)
    rw [one_div,inv_div,Real.sqrt_div (Nat.cast_nonneg _)]

  let scaledErr (n m : ℕ) :=
    (scale n/scale (m+1))*spikeError m+|scale n/scale (m+1)-1|

  have scaledErr_nonneg (n m : ℕ) : 0 ≤ scaledErr n m :=
    add_nonneg (mul_nonneg (div_nonneg (scale_nonneg _) (scale_nonneg _))
      (avg_nonneg (fun _ => abs_nonneg _))) (abs_nonneg _)

  have scaledErr_le {n : ℕ} (hn : 0<n) (m : ℕ) :
      scale n*err m (1/scale n) ≤ scaledErr n m := by
    let r:=scale n/scale (m+1)
    have hp:=scale_pos hn
    have hm:=scale_pos (Nat.zero_lt_succ m)
    have hr : 0 ≤ r := div_nonneg hp.le hm.le
    have eqr : r*scale (m+1)=scale n := div_mul_cancel₀ _ hm.ne'
    have one (s : C m) : scale n*|spike s-1/scale n| ≤
        r*|scale (m+1)*spike s-1|+|r-1| := by
      have e : scale n*(spike s-1/scale n)=r*(scale (m+1)*spike s-1)+(r-1) := by
        rw [mul_sub,mul_sub,←mul_assoc,eqr,mul_one_div,div_self hp.ne']
        ring
      rw [←show |scale n*(spike s-1/scale n)|=scale n*|spike s-1/scale n| by rw [abs_mul,abs_of_nonneg hp.le],e]
      simpa only [abs_mul,abs_of_nonneg hr] using (abs_add_le (r*(scale (m+1)*spike s-1)) (r-1))
    have a:=avg_mono one
    rw [avg_const_mul,avg_add,avg_const_mul,avg_const] at a
    exact a

  let worstIndex (n : ℕ) (t s : ℝ) : ℕ :=
    (Finset.exists_max_image (Finset.Icc (baseSize n t s) n) (scaledErr n)
      (Finset.nonempty_Icc.mpr (baseSize_le n t s))).choose

  have worst_spec (n : ℕ) (t s : ℝ) :
      (baseSize n t s ≤ worstIndex n t s ∧ worstIndex n t s ≤ n) ∧
      ∀ m, baseSize n t s ≤ m → m ≤ n → scaledErr n m ≤ scaledErr n (worstIndex n t s) := by
    have h:=(Finset.exists_max_image (Finset.Icc (baseSize n t s) n) (scaledErr n)
      (Finset.nonempty_Icc.mpr (baseSize_le n t s))).choose_spec
    exact ⟨Finset.mem_Icc.mp h.1,fun m lo hi => h.2 _ (Finset.mem_Icc.mpr ⟨lo,hi⟩)⟩

  have worst_limit (hm : FirstMean) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
      Tendsto (fun n => scaledErr n (worstIndex n t s)) atTop (𝓝 0) := by
    let g n:=worstIndex n t s
    have h:=window_size (g:=g) ht hs (fun n => (worst_spec n t s).1.1) (fun n => (worst_spec n t s).1.2)
    have er:=(spikeError_limit hm).comp h.1
    have b:=h.2.mul er
    have c:=(h.2.sub (tendsto_const_nhds (x:=(1:ℝ)))).abs
    simpa only [scaledErr,Function.comp_def,mul_zero,sub_self,abs_zero,add_zero] using b.add c

  have window_dev (hm : FirstMean) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
      {g k : ℕ→ℕ} {x : ℝ} (hk : Tendsto (fun n => (k n:ℝ)/scale n) atTop (𝓝 x))
      (hwindow : ∀ᶠ n in atTop, baseSize n t s ≤ g n ∧ g n+k n ≤ n) :
      Tendsto (fun n => dev (g n) (k n) (1/scale n)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun _ => dev_nonneg ..)) _
      (by simpa only [mul_zero] using hk.mul (worst_limit hm ht hs))
    filter_upwards [hwindow,scale_top.eventually (eventually_ge_atTop (1:ℝ))] with n hwin hn
    have hp : 0<scale n := by linarith
    have nn : 0<n := by
      by_contra hh
      obtain rfl : n=0 := by omega
      norm_num [scale] at hn
    have a:=dev_bound (m:=g n) (h:=k n) (d:=1/scale n)
      (E:=scaledErr n (worstIndex n t s)/scale n) (by positivity) ((div_le_one hp).mpr hn) (by
        intro i hi
        apply (le_div_iff₀ hp).mpr
        rw [mul_comm]
        exact (scaledErr_le nn _).trans ((worst_spec n t s).2 _ (by omega) (by omega)))
    calc
      _ ≤ _ := a
      _ = _ := by ring

  have power_limit {x : ℝ} (hx : 0 ≤ x) :
      Tendsto (fun n => (1-1/scale n)^(cut n x)) atTop (𝓝 (exp (-x))) := by
    have base:=(Real.tendsto_one_add_div_rpow_exp (-1)).comp scale_top
    have h:=base.rpow (cut_limit hx) (Or.inl (exp_pos _).ne')
    rw [←Real.exp_mul] at h
    have goalEq : (-1:ℝ)*x= -x := by ring
    rw [goalEq] at h
    apply h.congr'
    filter_upwards [scale_top.eventually (eventually_gt_atTop (1:ℝ))] with n hn
    have hp : 0<scale n := by linarith
    have hc : 0 ≤ 1+(-1:ℝ)/scale n := by
      rw [neg_div]
      linarith [(div_le_one hp).mpr hn.le]
    change ((1+(-1:ℝ)/scale n)^scale n)^((cut n x:ℝ)/scale n)=_
    have e : scale n*((cut n x:ℝ)/scale n)=(cut n x:ℝ) := by field_simp
    rw [←Real.rpow_mul hc,e,Real.rpow_natCast,neg_div,←sub_eq_add_neg]

  have unit_diff {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
      |a-b|^2 ≤ |a-b| := by
    have z : |a-b| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
    simpa only [sq] using mul_le_of_le_one_right (abs_nonneg (a-b)) z

  have product_error {a b c d : ℝ} (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1) :
      |a*b-c*d| ≤ |a-c|+|b-d| := by
    rw [show a*b-c*d=(a-c)*b+c*(b-d) by ring]
    apply (abs_add_le _ _).trans
    simp only [abs_mul,abs_of_nonneg hb.1,abs_of_nonneg hc.1]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb.2)
      (mul_le_of_le_one_left (abs_nonneg _) hc.2)

  have fork_error (m k h : ℕ) {d : ℝ} (hd : 0 ≤ d ∧ d ≤ 1) :
      |scale (m+1)*fork m k h-(scale (m+1)*avg (@spike m))*((1-d)^k*(1-d)^h)| ≤
        sqrt (dev m k d)+sqrt (dev (m+1) h d) := by
    let a (s : C m) := avoid k s
    let b (u : C (m+1)) := avoid h u
    let c := (1-d)^k
    let e := (1-d)^h
    have ci : 0 ≤ c ∧ c ≤ 1 := ⟨pow_nonneg (sub_nonneg.mpr hd.2) _,pow_le_one₀ (sub_nonneg.mpr hd.2) (sub_le_self _ hd.1)⟩
    have ei : 0 ≤ e ∧ e ≤ 1 := ⟨pow_nonneg (sub_nonneg.mpr hd.2) _,pow_le_one₀ (sub_nonneg.mpr hd.2) (sub_le_self _ hd.1)⟩
    have eqavg : fork m k h-avg (@spike m)*(c*e) =
        avg (fun s => spike s*(a s*b (top s)-c*e)) := by
      unfold fork avg
      rw [Finset.sum_mul,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro s _
      dsimp [a,b]
      ring
    have major (s : C m) : |spike s*(a s*b (top s)-c*e)| ≤
        spike s*|a s-c|+spike s*|b (top s)-e| := by
      rw [abs_mul,abs_of_nonneg (spike_nonneg s),←mul_add]
      exact mul_le_mul_of_nonneg_left (product_error (avoid_bounds h (top s)) ci) (spike_nonneg s)
    have diff:= (abs_avg (fun s : C m => spike s*(a s*b (top s)-c*e))).trans (avg_mono major)
    rw [←eqavg,avg_add] at diff
    have lhs:=initial_cs (fun s : C m => |a s-c|)
    have rhs:=forced_cs (fun u : C (m+1) => |b u-e|)
    have left : scale (m+1)*avg (fun s : C m => spike s*|a s-c|) ≤ sqrt (dev m k d) :=
      Real.le_sqrt_of_sq_le (lhs.trans (avg_mono (fun s => unit_diff (avoid_bounds k s) ci)))
    have right : scale (m+1)*avg (fun s : C m => spike s*|b (top s)-e|) ≤ sqrt (dev (m+1) h d) :=
      Real.le_sqrt_of_sq_le (rhs.trans (avg_mono (fun u => unit_diff (avoid_bounds h u) ei)))
    change |scale (m+1)*fork m k h-_*(c*e)| ≤ _
    rw [mul_assoc,←mul_sub,abs_mul,abs_of_nonneg (scale_nonneg _)]
    exact (mul_le_mul_of_nonneg_left diff (scale_nonneg _)).trans
      (by rw [mul_add];exact add_le_add left right)

  have fork_limit (hm : FirstMean) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
      Tendsto (fun n => scale n*fork (n-cut n t-cut n s-1) (cut n t) (cut n s))
        atTop (𝓝 (exp (-(t+s)))) := by
    let m n := baseSize n t s
    let k n := cut n t
    let h n := cut n s
    let S n := scale (m n+1)
    let d n := 1/scale n
    let ref n := (S n*avg (@spike (m n)))*((1-d n)^(k n)*(1-d n)^(h n))
    let bound n := sqrt (dev (m n) (k n) (d n))+sqrt (dev (m n+1) (h n) (d n))
    have wr:=window_size (g:=m) ht hs (fun _ => le_rfl) (fun n => baseSize_le n t s)
    have mr := hm.comp wr.1
    have refLim : Tendsto ref atTop (𝓝 (exp (-(t+s)))) := by
      have z:=mr.mul ((power_limit ht).mul (power_limit hs))
      simpa only [ref,S,d,k,h,Function.comp_def,one_mul,←Real.exp_add,neg_add] using z
    have e1 :=window_dev (g:=m) (k:=k) hm ht hs (cut_limit ht) (by
      filter_upwards [eventually_live ht hs] with n hn
      dsimp [m,k,baseSize]
      omega)
    have e2 :=window_dev (g:=fun n => m n+1) (k:=h) hm ht hs (cut_limit hs) (by
      filter_upwards [eventually_live ht hs] with n hn
      dsimp [m,h,baseSize]
      omega)
    have bl : Tendsto bound atTop (𝓝 0) := by
      have z:=(Real.continuous_sqrt.continuousAt.tendsto.comp e1).add
        (Real.continuous_sqrt.continuousAt.tendsto.comp e2)
      simpa only [bound,d,Function.comp_def,Real.sqrt_zero,add_zero] using z
    have diff : ∀ᶠ n in atTop, |S n*fork (m n) (k n) (h n)-ref n| ≤ bound n := by
      filter_upwards [scale_top.eventually (eventually_ge_atTop (1:ℝ))] with n hn
      exact fork_error _ _ _ ⟨div_nonneg zero_le_one (scale_nonneg _),
        (div_le_one (show 0<scale n by linarith)).mpr hn⟩
    have z : Tendsto (fun n => S n*fork (m n) (k n) (h n)) atTop (𝓝 (exp (-(t+s)))) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa only [sub_zero] using refLim.sub bl) (by simpa only [add_zero] using refLim.add bl)
      · filter_upwards [diff] with n hn
        have hlow:=(abs_sub_le_iff.mp hn).2
        linarith
      · filter_upwards [diff] with n hn
        have hhigh:=(abs_sub_le_iff.mp hn).1
        linarith
    have ret:=wr.2.mul z
    rw [one_mul] at ret
    apply ret.congr'
    apply Eventually.of_forall
    intro n
    change (scale n/S n)*(S n*fork (m n) (k n) (h n))=scale n*fork (m n) (k n) (h n)
    rw [←mul_assoc,div_mul_cancel₀ _ (scale_pos (Nat.zero_lt_succ _)).ne']
  exact ⟨fork_cap,fun t s ht hs => fork_limit growth ht hs⟩

end OMA.LISBoundaryAnalysis

namespace OMA.R_mo_510614_R1_H1_R1
open Filter Set
open scoped Topology BigOperators

/-- Finite pivot decomposition through a coherent finite growth process.
The recording and insertion tableaux have a common shape. Its probability
is w, its transition is p, u adds to row one, and q counts runs avoiding
that row. The square identity is the dimension formula on the forced
edge. The final equality is the empty-rectangle pivot decomposition. -/
def H1 : Prop :=
  ∃ (c : ℕ→ℕ) (w : {m : ℕ}→Fin (c m)→ℝ) (p : {m : ℕ}→Fin (c m)→Fin (c (m+1))→ℝ)
    (u : {m : ℕ}→Fin (c m)→Fin (c (m+1))) (q : ℕ→{m : ℕ}→Fin (c m)→ℝ),
    let E (m : ℕ) := (∑ π : Equiv.Perm (Fin m), (S_mo_510614.lis π:ℝ))/(m.factorial:ℝ)
    let a (m k h : ℕ) := ∑ z : Fin (c m), w z*q k z*p z (u z)*q h (u z)
    (∀ {m} (z : Fin (c m)), 0 ≤ w z) ∧ (∀ m, (∑ z : Fin (c m), w z)=1) ∧
    (∀ {m} (z : Fin (c m)) v, 0 ≤ p z v) ∧ (∀ {m} (z : Fin (c m)), (∑ v, p z v)=1) ∧
    (∀ {m} (v : Fin (c (m+1))), (∑ z, w z*p z v)=w v) ∧
    (∀ {m}, Function.Injective (@u m)) ∧
    (∀ {m} (z : Fin (c m)), w z*(Real.sqrt ((m+1:ℕ):ℝ)*p z (u z))^2=w (u z)) ∧
    (∀ {m} (z : Fin (c m)), q 0 z=1) ∧
    (∀ h {m} (z : Fin (c m)), q (h+1) z=∑ v, if v=u z then 0 else p z v*q h v) ∧
    (∀ m, (∑ z : Fin (c m), w z*p z (u z))=E (m+1)-E m) ∧
    ∀ n k : ℕ, 0<n → k ≤ n →
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => k<S_mo_510614.firstMin π)).card:ℝ) /
        (n.factorial:ℝ) = ∑ h∈Finset.range n,
        if k+h+1 ≤ n then (∏ i∈Finset.range (h+1), (1-(k:ℝ)/((n:ℝ)-i)))*a (n-k-h-1) k h else 0

/-- Okounkov's one-step first-row mean, equivalently the increment in
expected LIS length of a uniform permutation. -/
def H2 : Prop :=
  let E (m : ℕ) := (∑ π : Equiv.Perm (Fin m), (S_mo_510614.lis π:ℝ))/(m.factorial:ℝ)
  Tendsto (fun m : ℕ => Real.sqrt ((m+1:ℕ):ℝ)*(E (m+1)-E m)) atTop (𝓝 1)

theorem main : H1 → H2 → OMA.R_mo_510614_R1.H1 := by
  classical
  intro decomposition growth t ht
  obtain ⟨c,w,p,u,q,hw,hw1,hp,hp1,stationary,injective,square,q0,qs,mean,finite⟩:=decomposition
  let a (m k h : ℕ) := ∑ z : Fin (c m), w z*q k z*p z (u z)*q h (u z)
  have g : Tendsto (fun m : ℕ => Real.sqrt ((m+1:ℕ):ℝ)*∑ z : Fin (c m), w z*p z (u z))
      atTop (𝓝 1) := by
    simp only [mean]
    exact growth
  obtain ⟨cap,localLaw⟩ := LISBoundaryAnalysis.kernelLimit (C:=fun m => Fin (c m))
    @w @p @u (fun h => @q h) @hw hw1 @hp @hp1 @stationary @injective @square @q0 @qs g
  have law:=LISBoundaryAnalysis.gridSumLimit (a:=a) cap ht (fun s hs => localLaw t s ht.le hs)
  apply law.congr'
  let cut n := ⌊t*Real.sqrt (n:ℝ)⌋₊
  have small : ∀ᶠ n : ℕ in atTop, cut n ≤ n := by
    have high:=Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [high.eventually (eventually_ge_atTop t)] with n hn
    change t ≤ Real.sqrt (n:ℝ) at hn
    have e:=mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg (n:ℝ))
    rw [←sq,Real.sq_sqrt (Nat.cast_nonneg n)] at e
    exact_mod_cast (Nat.floor_le (mul_nonneg ht.le (Real.sqrt_nonneg (n:ℝ)))).trans e
  filter_upwards [small,eventually_ge_atTop 1] with n hl hn
  have nn : 0<n := by omega
  rw [←finite n (cut n) nn hl]
  congr 1
  have eqn (π : Equiv.Perm (Fin n)) :
      (Ioo 0 ((S_mo_510614.firstMin π:ℝ)/Real.sqrt n)).indicator (fun _ => (1:ℝ)) t =
        (if cut n<S_mo_510614.firstMin π then (1:ℝ) else 0) := by
    have hpos : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast nn)
    have iff' : t∈Ioo 0 ((S_mo_510614.firstMin π:ℝ)/Real.sqrt n) ↔ cut n<S_mo_510614.firstMin π := by
      rw [mem_Ioo,and_iff_right ht,lt_div_iff₀ hpos]
      exact (Nat.floor_lt (mul_nonneg ht.le hpos.le)).symm
    by_cases event : cut n<S_mo_510614.firstMin π
    · rw [indicator_of_mem (iff'.mpr event),if_pos event]
    · rw [indicator_of_notMem (mt iff'.mp event),if_neg event]
  simp only [eqn,←Finset.sum_filter,Finset.sum_const]
  simp

end OMA.R_mo_510614_R1_H1_R1
