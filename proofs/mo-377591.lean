import OMAStatements.S_mo_377591

open Set Filter
open scoped Topology
open OMA.S_mo_377591

private theorem dcomm (x y : Vec) : dot x y = dot y x := by unfold dot; ring
private theorem dadd (x y z : Vec) : dot (x+y) z = dot x z + dot y z := by
  simp [dot, Prod.fst_add, Prod.snd_add]
  ring
private theorem dsub (x y z : Vec) : dot (x-y) z = dot x z - dot y z := by
  simp [dot, Prod.fst_sub, Prod.snd_sub]
  ring
private theorem dsmul (r : ℝ) (x y : Vec) : dot (r • x) y = r * dot x y := by
  simp [dot]
  ring
private theorem dneg (x y : Vec) : dot (-x) y = -dot x y := by
  simp [dot]
  ring
private theorem daddr (x y z : Vec) : dot x (y+z) = dot x y + dot x z := by
  rw [dcomm x, dadd, dcomm y, dcomm z]
private theorem dsubr (x y z : Vec) : dot x (y-z) = dot x y - dot x z := by
  rw [dcomm x, dsub, dcomm y, dcomm z]
private theorem dsmulr (r : ℝ) (x y : Vec) : dot x (r • y) = r * dot x y := by
  rw [dcomm x, dsmul, dcomm y]
private theorem dnegr (x y : Vec) : dot x (-y) = -dot x y := by
  rw [dcomm x, dneg, dcomm y]
private theorem dzero (x : Vec) : dot 0 x = 0 := by simp [dot]
private theorem dzeror (x : Vec) : dot x 0 = 0 := by rw [dcomm, dzero]

private theorem nonneg_dot (x : Vec) : 0 ≤ dot x x := by
  unfold dot
  nlinarith [sq_nonneg x.1, sq_nonneg x.2.1, sq_nonneg x.2.2]

private theorem dot_eq_zero (x : Vec) : dot x x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold dot at h
    have h0 : x.1 = 0 := by nlinarith [sq_nonneg x.2.1, sq_nonneg x.2.2]
    have h1 : x.2.1 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2.2]
    have h2 : x.2.2 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2.1]
    exact Prod.ext h0 (Prod.ext h1 h2)
  · intro h
    rw [h, dzero]

private theorem cp_orth_left (x y : Vec) : dot x (cross x y) = 0 := by unfold dot cross; ring
private theorem cp_orth_right (x y : Vec) : dot y (cross x y) = 0 := by unfold dot cross; ring

private theorem cp_norm (x y : Vec) :
    dot (cross x y) (cross x y) = dot x x * dot y y - (dot x y)^2 := by
  unfold dot cross
  ring

private theorem frame_identity (u v n : Vec) :
    dot (cross u v) (cross u v) • n =
      (dot v v * dot u n - dot u v * dot v n) • u +
      (dot u u * dot v n - dot u v * dot u n) • v +
      dot (cross u v) n • cross u v := by
  apply Prod.ext
  · simp [dot, cross]
    ring
  · apply Prod.ext <;> simp [dot, cross] <;> ring

private theorem parallel_if_cross_zero (u v : Vec) (hu : dot u u = 1)
    (hv : cross u v = 0) : v = dot u v • u := by
  have h : dot (v - dot u v • u) (v - dot u v • u) = 0 := by
    simp only [dsub, dsubr, dsmul, dsmulr, dcomm v u, hu]
    have hc := cp_norm u v
    rw [hv, dzero, hu, one_mul] at hc
    nlinarith
  exact sub_eq_zero.mp ((dot_eq_zero _).mp h)

private theorem unit_cross_grazing (u v : Vec) (hc : cross u v ≠ 0) :
    sideNormal u v ∈ grazing u v := by
  let w := cross u v
  have hp : 0 < dot w w := lt_of_le_of_ne (nonneg_dot w)
    (Ne.symm fun h => hc ((dot_eq_zero w).mp h))
  have hu := cp_orth_left u v
  have hv := cp_orth_right u v
  have hs : (Real.sqrt (dot w w))^2 = dot w w := Real.sq_sqrt hp.le
  have hsn : Real.sqrt (dot w w) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  change (dot ((Real.sqrt (dot w w))⁻¹ • w) ((Real.sqrt (dot w w))⁻¹ • w) = 1 ∧
    dot u ((Real.sqrt (dot w w))⁻¹ • w) = 0) ∧ dot v ((Real.sqrt (dot w w))⁻¹ • w) = 0
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · let d := Real.sqrt (dot w w)
    have hd : d ≠ 0 := hsn
    have hdd : d^2 = dot w w := hs
    rw [dsmul, dsmulr]
    change d⁻¹ * (d⁻¹ * dot w w) = 1
    rw [← hdd]
    field_simp
  · rw [dsmulr, hu, mul_zero]
  · rw [dsmulr, hv, mul_zero]

private theorem grazing_pair (u v : Vec) (hc : cross u v ≠ 0) :
    grazing u v = {sideNormal u v, -sideNormal u v} := by
  let w := cross u v
  let d := Real.sqrt (dot w w)
  have hp : 0 < dot w w := lt_of_le_of_ne (nonneg_dot w)
    (Ne.symm fun h => hc ((dot_eq_zero w).mp h))
  have hd : 0 < d := Real.sqrt_pos.2 hp
  have hdd : d^2 = dot w w := Real.sq_sqrt hp.le
  ext n
  change (dot n n = 1 ∧ dot u n = 0) ∧ dot v n = 0 ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hn, hu⟩, hv⟩
    let l := dot w n / d
    have hproj : dot w w • n = dot w n • w := by
      simpa [w, hu, hv] using frame_identity u v n
    have hre : n = l • sideNormal u v := by
      calc
        n = (dot w w)⁻¹ • (dot w w • n) := by
          rw [smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
        _ = (dot w w)⁻¹ • (dot w n • w) := by rw [hproj]
        _ = l • sideNormal u v := by
          change (dot w w)⁻¹ • (dot w n • w) = l • (d⁻¹ • w)
          rw [smul_smul, smul_smul]
          congr 1
          rw [← hdd]
          dsimp [l]
          field_simp [hd.ne']
    have hunit := (unit_cross_grazing u v hc).1.1
    have hl : l*l = 1 := by
      rwa [hre, dsmul, dsmulr, hunit, mul_one] at hn
    have he : (l-1)*(l+1) = 0 := by nlinarith
    rcases mul_eq_zero.mp he with h | h
    · left
      rw [hre, sub_eq_zero.mp h, one_smul]
    · right
      rw [hre, (show l = -1 by linarith), neg_one_smul]
  · have ht := unit_cross_grazing u v hc
    rintro (rfl | rfl)
    · exact ht
    · rcases ht with ⟨⟨hq, h1⟩, h2⟩
      simp [dneg, dnegr, hq, h1, h2]

private theorem full_iff (u v w n : Vec) :
    n ∈ fullGenerators u v w ↔ n ∈ radial u ∧ dot v n = 0 ∧ dot w n = 0 := by
  constructor
  · intro h
    have h0 : (n ∈ radial u ∧ dot v n = 0) := by
      simpa [grazing] using h 0 (by norm_num)
    have h1 : dot (v+w) n = 0 := by
      have hh := h 1 (by norm_num)
      change n ∈ radial u ∧ dot (v + (1 : ℝ) • w) n = 0 at hh
      simpa only [one_smul] using hh.2
    exact ⟨h0.1, h0.2, by rwa [dadd, h0.2, zero_add] at h1⟩
  · rintro ⟨hr,hv,hw⟩ s _
    exact ⟨hr, by rw [dadd, dsmul, hv, hw, mul_zero, add_zero]⟩

private theorem classify : Classification := by
  refine ⟨fun u v _ h => grazing_pair u v h, ?_⟩
  intro u v w hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hv,hw⟩
    have hv' := parallel_if_cross_zero u v hu hv
    have hw' := parallel_if_cross_zero u w hu hw
    ext n
    rw [full_iff]
    constructor
    · exact And.left
    · intro hn
      have hun := hn.2
      exact ⟨hn, by rw [hv', dsmul, hun, mul_zero], by rw [hw', dsmul, hun, mul_zero]⟩
  · intro hv hdet
    have hp : dot w (sideNormal u v) = 0 := by
      rw [sideNormal, dsmulr, dcomm w, hdet, mul_zero]
    ext n
    rw [full_iff]
    have he : n ∈ grazing u v ↔ n ∈ ({sideNormal u v, -sideNormal u v} : Set Vec) := by
      rw [grazing_pair u v hv]
    constructor
    · rintro ⟨hr,hv',_⟩
      exact he.mp ⟨hr,hv'⟩
    · intro hn
      have hg := he.mpr hn
      refine ⟨hg.1,hg.2,?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with rfl | rfl
      · exact hp
      · rw [dnegr, hp, neg_zero]
  · intro hv hw
    have hv' := parallel_if_cross_zero u v hu hv
    ext n
    rw [full_iff, ← grazing_pair u w hw]
    constructor
    · rintro ⟨hr,_,hw'⟩
      exact ⟨hr,hw'⟩
    · intro hn
      exact ⟨hn.1, by rw [hv', dsmul, hn.1.2, mul_zero], hn.2⟩
  · intro hdet
    have hv : cross u v ≠ 0 := by intro hz; rw [hz, dzero] at hdet; exact hdet rfl
    have hp : dot w (sideNormal u v) ≠ 0 := by
      rw [sideNormal, dsmulr, dcomm w]
      apply mul_ne_zero _ hdet
      exact inv_ne_zero ((Real.sqrt_pos.2
        (lt_of_le_of_ne (nonneg_dot _) (Ne.symm fun h => hv ((dot_eq_zero _).mp h)))).ne')
    ext n
    rw [full_iff]
    constructor
    · rintro ⟨hr,hv',hw'⟩
      have hm : n ∈ grazing u v := ⟨hr,hv'⟩
      rw [grazing_pair u v hv] at hm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with rfl | rfl
      · exact (hp hw').elim
      · rw [dnegr, neg_eq_zero] at hw'
        exact (hp hw').elim
    · exact False.elim

private theorem dot_hasDerivAt {f g : ℝ → Vec} {f' g' : Vec} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => dot (f s) (g s)) (dot f' (g t) + dot (f t) g') t := by
  let f₀ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let s₀ := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let f₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp s₀
  let f₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp s₀
  have h0 := (f₀.hasFDerivAt.comp_hasDerivAt t hf).mul (f₀.hasFDerivAt.comp_hasDerivAt t hg)
  have h1 := (f₁.hasFDerivAt.comp_hasDerivAt t hf).mul (f₁.hasFDerivAt.comp_hasDerivAt t hg)
  have h2 := (f₂.hasFDerivAt.comp_hasDerivAt t hf).mul (f₂.hasFDerivAt.comp_hasDerivAt t hg)
  convert (h0.add h1).add h2 using 1 <;>
    first | rfl | (dsimp [dot, f₀, f₁, f₂, s₀]; ring)

private theorem contact_law : ContactLaw := by
  intro m u t s n hm hu hunit hn
  have hu' := hu.hasDerivAt
  have hunit' : dot (u t) (u t) = 1 := hunit.self_of_nhds
  have huv : dot (deriv u t) (u t) = 0 := by
    have h := (dot_hasDerivAt hu' hu').deriv
    have he : (fun r => dot (u r) (u r)) =ᶠ[𝓝 t] fun _ => (1 : ℝ) := hunit
    rw [he.deriv_eq, deriv_const, dcomm (u t)] at h
    linarith
  let P := m t + s • u t + n
  let q : ℝ → Vec := fun r => P - m r
  have hq : HasDerivAt q (-deriv m t) t := by
    change HasDerivAt ((fun _ : ℝ => P) - m) (-deriv m t) t
    simpa only [zero_sub] using (hasDerivAt_const t P).sub hm.hasDerivAt
  have hp : q t = s • u t + n := by dsimp [q, P]; abel
  have h := ((dot_hasDerivAt hq hq).sub ((dot_hasDerivAt hu' hq).pow 2)).deriv
  change deriv (fun r => dot (q r) (q r) - dot (u r) (q r)^2) t = _ at h ⊢
  rw [h, hp]
  have hun : dot (u t) n = 0 := hn.2
  simp only [daddr, dadd, dsmulr, dsmul, dneg, dnegr, hunit', huv, hun, mul_zero,
    mul_one, zero_add, add_zero, Nat.cast_ofNat]
  rw [dcomm (u t) (deriv m t), dcomm n (deriv m t)]
  ring

private theorem cap_component (n r : Vec) (hn : dot n n = 1) (hr : dot r r ≤ 1) :
    dot n r ≤ 1 ∧ (dot n r = 1 → r = n) := by
  have h := nonneg_dot (r-n)
  simp only [dsub, dsubr, dcomm r n, hn] at h
  refine ⟨by linarith, ?_⟩
  intro he
  have hzero : dot (r - n) (r - n) = 0 := by
    simp only [dsub, dsubr, dcomm r n, hn, he]
    linarith
  exact sub_eq_zero.mp ((dot_eq_zero _).mp hzero)

private theorem upper_sweep (m u : ℝ → Vec) (a b h : ℝ) (n : Vec) (hn : dot n n = 1)
    (hplane : ∀ t ∈ Icc a b, dot n (m t) = h ∧ dot n (u t) = 0 ∧ dot (u t) (u t) = 1) :
    sweep m u a b ⊆ {x | dot n x ≤ h + 1} ∧
    sweep m u a b ∩ {x | dot n x = h + 1} = sheet m u a b n ∧
    sheet m u a b n ⊆ frontier (sweep m u a b) := by
  have hu : sweep m u a b ⊆ {x | dot n x ≤ h + 1} := by
    rintro _ ⟨t,ht,s,_,r,_,hr,rfl⟩
    have hp := hplane t ht
    change dot n (m t + s • u t + r) ≤ h + 1
    rw [daddr, daddr, dsmulr, hp.1, hp.2.1, mul_zero, add_zero]
    linarith [(cap_component n r hn hr).1]
  have he : sweep m u a b ∩ {x | dot n x = h + 1} = sheet m u a b n := by
    ext x
    constructor
    · rintro ⟨⟨t,ht,s,hs,r,_,hr,rfl⟩, hx⟩
      have hp := hplane t ht
      change dot n (m t + s • u t + r) = h+1 at hx
      rw [daddr, daddr, dsmulr, hp.1, hp.2.1, mul_zero, add_zero] at hx
      have hrn := (cap_component n r hn hr).2 (by linarith)
      exact ⟨t,ht,s,hs,by rw [hrn]⟩
    · rintro ⟨t,ht,s,hs,rfl⟩
      have hp := hplane t ht
      refine ⟨⟨t,ht,s,hs,n,(dcomm _ _).trans hp.2.1,hn.le,rfl⟩,?_⟩
      change dot n (m t + s • u t + n) = h+1
      rw [daddr, daddr, dsmulr, hp.1, hp.2.1, mul_zero, add_zero, hn]
  refine ⟨hu,he,?_⟩
  intro x hx
  have hx' : x ∈ sweep m u a b ∩ {x | dot n x = h+1} := he.symm ▸ hx
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure hx'.1, Metric.mem_closure_iff.mpr ?_⟩
  intro δ hδ
  let e := δ / (2*(‖n‖+1))
  have he' : 0 < e := by dsimp [e]; positivity
  refine ⟨x+e • n, ?_, ?_⟩
  · show x + e • n ∉ sweep m u a b
    intro hh
    have hle := hu hh
    change dot n (x + e • n) ≤ h + 1 at hle
    have hxe : dot n x = h+1 := hx'.2
    rw [daddr, dsmulr, hn, mul_one, hxe] at hle
    linarith
  · rw [dist_comm, dist_eq_norm]
    have heq : x + e • n - x = e • n := by abel
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos he']
    change δ / (2*(‖n‖+1)) * ‖n‖ < δ
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith [mul_nonneg hδ.le (norm_nonneg n)]

private theorem planar_sweep : PlanarSweep := by
  intro m u a b h n hn hp
  have hnn : dot (-n) (-n) = 1 := by rw [dneg, dnegr, neg_neg, hn]
  have hp' (t : ℝ) (ht : t ∈ Icc a b) :
      dot (-n) (m t) = -h ∧ dot (-n) (u t) = 0 ∧ dot (u t) (u t) = 1 := by
    rcases hp t ht with ⟨hm,hu,hunit⟩
    rw [dneg, dneg, hm, hu, neg_zero]
    exact ⟨rfl,rfl,hunit⟩
  obtain ⟨hup, hupEq, hupBd⟩ := upper_sweep m u a b h n hn hp
  obtain ⟨hlo, hloEq, hloBd⟩ := upper_sweep m u a b (-h) (-n) hnn hp'
  refine ⟨?_,hupEq,?_,union_subset hupBd hloBd⟩
  · intro x hx
    have hh : dot (-n) x ≤ -h + 1 := hlo hx
    rw [dneg] at hh
    exact ⟨by linarith, hup hx⟩
  · rw [← hloEq]
    ext x
    change (x ∈ sweep m u a b ∧ dot n x = h-1) ↔
      x ∈ sweep m u a b ∧ dot (-n) x = -h+1
    rw [dneg]
    constructor <;> rintro ⟨hm,hh⟩ <;> exact ⟨hm, by linarith⟩

private theorem distance_projection (m u p : Vec) (hu : dot u u = 1) :
    dot (p-m-(dot u (p-m)) • u) (p-m-(dot u (p-m)) • u) =
      axisDistanceSq m u p := by
  simp only [axisDistanceSq, dsub, dsubr, dsmul, dsmulr, dcomm (p-m) u, hu, mul_one]
  ring

private theorem inside_sweep (m u : ℝ → Vec) (a b r : ℝ) (p : Vec) (ht : r ∈ Icc a b)
    (hu : dot (u r) (u r) = 1) (hs : |dot (u r) (p - m r)| < 1)
    (hr : axisDistanceSq (m r) (u r) p < 1) : p ∈ interior (sweep m u a b) := by
  have hax : Continuous (fun x : Vec => |dot (u r) (x - m r)|) := by
    unfold dot
    fun_prop
  have hrad : Continuous (fun x : Vec => axisDistanceSq (m r) (u r) x) := by
    unfold axisDistanceSq dot
    fun_prop
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hax.continuousAt.eventually_lt continuousAt_const hs,
    hrad.continuousAt.eventually_lt continuousAt_const hr] with q hq hrr
  let s := dot (u r) (q-m r)
  let rad := q-m r-s • u r
  change |s| < 1 at hq
  refine ⟨r,ht,s,⟨(abs_lt.mp hq).1.le,(abs_lt.mp hq).2.le⟩,rad,?_,?_,?_⟩
  · change dot (u r) ((q - m r) - s • u r) = 0
    rw [dsubr, dsmulr, hu, mul_one]
    exact sub_self s
  · exact (distance_projection (m r) (u r) q hu).trans_le hrr.le
  · dsimp [rad]
    abel

private theorem exposed_contact : ExposedContact := by
  intro m u a b t s n htab hs hm hu hunit hn hp
  let p := m t + s • u t + n
  have hunit' := hunit.self_of_nhds
  have hq : p - m t = s • u t + n := by dsimp [p]; abel
  have hax : dot (u t) (p-m t) = s := by
    rw [hq, daddr, dsmulr, hunit', hn.2, mul_one, add_zero]
  have hd : axisDistanceSq (m t) (u t) p = 1 := by
    unfold axisDistanceSq
    rw [hax, hq]
    simp only [dadd, daddr, dsmul, dsmulr, hunit', hn.1, hn.2, dcomm n (u t),
      mul_one, mul_zero, zero_add, add_zero]
    ring
  have hcU := hu.continuousAt
  have hcM := hm.continuousAt
  have hcont : ContinuousAt (fun r => |dot (u r) (p-m r)|) t := by
    unfold dot
    fun_prop
  have hax' : |dot (u t) (p-m t)| < 1 := by rw [hax]; exact abs_lt.mpr hs
  have hmin : IsLocalMin (fun r => axisDistanceSq (m r) (u r) p) t := by
    filter_upwards [Ioo_mem_nhds htab.1 htab.2, hunit, hcont.eventually_lt continuousAt_const hax']
      with r hr hru hra
    change axisDistanceSq (m t) (u t) p ≤ axisDistanceSq (m r) (u r) p
    rw [hd]
    by_contra! hf
    have hi := inside_sweep m u a b r p ⟨hr.1.le, hr.2.le⟩ hru hra hf
    exact (show p ∉ interior (sweep m u a b) from fun hi' => hp.2 hi') hi
  have law := contact_law m u t s n hm hu hunit hn
  change deriv (fun r => axisDistanceSq (m r) (u r) p) t = _ at law
  rw [hmin.deriv_eq_zero] at law
  exact ⟨hn, by linarith⟩

private theorem planar_exposed_sides : PlanarExposedSides := by
  intro m u a b h t s N n hN hP ht hs hm hu hn hw hx
  have hloc : ∀ᶠ r in 𝓝 t, r ∈ Icc a b :=
    Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self
  have hg : n ∈ grazing (u t) (deriv m t + s • deriv u t) :=
    exposed_contact m u a b t s n ht hs hm hu (hloc.mono (fun r hr => (hP r hr).2.2)) hn hx
  have hpM : dot (deriv m t) N = 0 := by
    have hd := (dot_hasDerivAt hm.hasDerivAt (hasDerivAt_const t N)).deriv
    have hf : (fun r => dot (m r) N) =ᶠ[𝓝 t] fun _ => h :=
      hloc.mono (fun r hr => (dcomm _ _).trans (hP r hr).1)
    rw [hf.deriv_eq, deriv_const, dzeror, add_zero] at hd
    exact hd.symm
  have hpU : dot (deriv u t) N = 0 := by
    have hd := (dot_hasDerivAt hu.hasDerivAt (hasDerivAt_const t N)).deriv
    have hf : (fun r => dot (u r) N) =ᶠ[𝓝 t] fun _ => 0 :=
      hloc.mono (fun r hr => (dcomm _ _).trans (hP r hr).2.1)
    rw [hf.deriv_eq, deriv_const, dzeror, add_zero] at hd
    exact hd.symm
  have hNg : N ∈ grazing (u t) (deriv m t + s • deriv u t) :=
    ⟨⟨hN,(dcomm _ _).trans (hP t hloc.self_of_nhds).2.1⟩,
      by rw [dadd, dsmul, hpM, hpU, mul_zero, add_zero]⟩
  rw [grazing_pair _ _ hw] at hg hNg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg hNg
  have hnN : n = N ∨ n = -N := by
    rcases hg with hf | hf <;> rcases hNg with hnf | hnf <;> rw [hf, hnf] <;> simp
  rcases hnN with rfl | rfl
  · exact Or.inl ⟨t, ⟨ht.1.le,ht.2.le⟩, s, ⟨hs.1.le,hs.2.le⟩, rfl⟩
  · exact Or.inr ⟨t, ⟨ht.1.le,ht.2.le⟩, s, ⟨hs.1.le,hs.2.le⟩, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_377591.main :=
  ⟨contact_law, exposed_contact, classify, planar_sweep, planar_exposed_sides⟩
