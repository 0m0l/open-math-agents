import OMAStatements.S_mo_443752

open Set Filter
open scoped Topology ContDiff
namespace OMA.S_mo_443752

noncomputable def wavePiece (n x : ℝ) : ℝ :=
  n + 1 - Real.smoothTransition (4 * (x - n) - 1 / 2) +
    2 * Real.smoothTransition (4 * (x - n) - 5 / 2)
noncomputable def wave (x : ℝ) : ℝ := wavePiece (⌊x⌋ : ℤ) x
lemma wavePiece_smooth (n : ℝ) : ContDiff ℝ ∞ (wavePiece n) := by unfold wavePiece; fun_prop
lemma wave_eq (n : ℤ) {x : ℝ} (h : x ∈ Ico (n : ℝ) (n + 1 : ℝ)) : wave x = wavePiece n x := by
  unfold wave; rw [Int.floor_eq_iff.mpr h]
lemma wavePiece_low (n x : ℝ) (h : x ≤ n + 1/8) : wavePiece n x = n + 1 := by
  unfold wavePiece
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring
lemma wavePiece_high (n x : ℝ) (h : n + 7/8 ≤ x) : wavePiece n x = n + 2 := by
  unfold wavePiece
  rw [Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.one_of_one_le (by linarith)]
  ring
lemma wave_int (n : ℤ) : wave n = (n : ℝ) + 1 := by
  rw [wave_eq n ⟨le_rfl, by linarith⟩, wavePiece_low _ _ (by linarith)]
lemma wave_eq_closed (n : ℤ) {x : ℝ} (h : x ∈ Icc (n : ℝ) (n + 1 : ℝ)) : wave x = wavePiece n x := by
  rcases h.2.lt_or_eq with hh | hh
  · exact wave_eq n ⟨h.1, hh⟩
  · rw [hh, wavePiece_high _ _ (by linarith)]
    have h' := wave_int (n+1)
    push_cast at h'
    convert h' using 1 <;> ring
lemma wave_smooth : ContDiff ℝ ∞ wave := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let n : ℤ := ⌊x⌋
  have hn : (n : ℝ) ≤ x := Int.floor_le x
  have hn' : x < (n : ℝ) + 1 := Int.lt_floor_add_one x
  by_cases hx : (n : ℝ) < x
  · apply (wavePiece_smooth (n : ℝ)).contDiffAt.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hx hn'] with y hy
    exact wave_eq n ⟨hy.1.le, hy.2⟩
  · have he : x = (n : ℝ) := le_antisymm (not_lt.mp hx) hn
    apply (contDiffAt_const (c := (n : ℝ) + 1)).congr_of_eventuallyEq
    have hv : Ioo ((n : ℝ) - 1 / 8) ((n : ℝ) + 1 / 8) ∈ 𝓝 x :=
      Ioo_mem_nhds (by rw [he]; linarith) (by rw [he]; linarith)
    filter_upwards [hv] with y hy
    rcases lt_or_ge y (n : ℝ) with h | h
    · have hcast : ((n - 1 : ℤ) : ℝ) = (n : ℝ) - 1 := by push_cast; ring
      rw [wave_eq (n - 1) (by constructor <;> rw [hcast] <;> linarith [hy.1]),
        wavePiece_high _ _ (by rw [hcast]; linarith [hy.1]), hcast]
      ring
    · rw [wave_eq n ⟨h, by linarith [hy.2]⟩, wavePiece_low _ _ (by linarith [hy.2])]
lemma wavePiece_left (n x : ℝ) (h : x ≤ n + 1/2) :
    wavePiece n x = n + 1 - Real.smoothTransition (4 * (x-n) - 1/2) := by
  simp [wavePiece, Real.smoothTransition.zero_of_nonpos (show 4 * (x-n) - 5/2 ≤ 0 by linarith)]
lemma wavePiece_right (n x : ℝ) (h : n + 1/2 ≤ x) :
    wavePiece n x = n + 2 * Real.smoothTransition (4 * (x-n) - 5/2) := by
  rw [wavePiece, Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * (x-n) - 1/2 by linarith)]
  ring
lemma wave_mid (n : ℤ) : wave ((n : ℝ) + 1/2) = n := by
  rw [wave_eq n ⟨by linarith, by linarith⟩, wavePiece_right _ _ le_rfl,
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring
lemma piece_bounds (n x : ℝ) : n ≤ wavePiece n x ∧ wavePiece n x ≤ n+2 := by
  rcases le_total x (n+1/2) with h | h
  · rw [wavePiece_left _ _ h]
    constructor <;> linarith [Real.smoothTransition.nonneg (4*(x-n)-1/2), Real.smoothTransition.le_one (4*(x-n)-1/2)]
  · rw [wavePiece_right _ _ h]
    constructor <;> linarith [Real.smoothTransition.nonneg (4*(x-n)-5/2), Real.smoothTransition.le_one (4*(x-n)-5/2)]
lemma wave_anti (n : ℤ) : AntitoneOn wave (Icc (n : ℝ) (n+1/2 : ℝ)) := by
  intro a ha b hb hab
  rw [wave_eq_closed n ⟨ha.1, by linarith [ha.2]⟩, wave_eq_closed n ⟨hb.1, by linarith [hb.2]⟩,
      wavePiece_left _ _ ha.2, wavePiece_left _ _ hb.2]
  have h := Real.smoothTransition.monotone (show 4*(a-n)-1/2 ≤ 4*(b-n)-1/2 by linarith)
  linarith
lemma wave_mono (n : ℤ) : MonotoneOn wave (Icc (n+1/2 : ℝ) (n+1 : ℝ)) := by
  intro a ha b hb hab
  rw [wave_eq_closed n ⟨by linarith [ha.1], ha.2⟩, wave_eq_closed n ⟨by linarith [hb.1], hb.2⟩,
      wavePiece_right _ _ ha.1, wavePiece_right _ _ hb.1]
  have h := Real.smoothTransition.monotone (show 4*(a-n)-5/2 ≤ 4*(b-n)-5/2 by linarith)
  linarith
lemma sublevel_up {f : ℝ → ℝ} (hf : Continuous f) {l r t : ℝ}
    (hlr : l ≤ r) (hl : f l ≤ t) (hm : MonotoneOn f (Icc l r)) :
    ∃ a ∈ Icc l r, ∀ x ∈ Icc l r, f x ≤ t ↔ x ≤ a := by
  have hc : IsCompact (Icc l r ∩ {x | f x ≤ t}) := isCompact_Icc.inter_right (isClosed_le hf continuous_const)
  obtain ⟨a, ha, ha'⟩ := hc.exists_isGreatest ⟨l, ⟨le_rfl,hlr⟩,hl⟩
  exact ⟨a, ha.1, fun x hx => ⟨fun h => ha' ⟨hx,h⟩, fun h => (hm hx ha.1 h).trans ha.2⟩⟩
lemma sublevel_down {f : ℝ → ℝ} (hf : Continuous f) {l r t : ℝ}
    (hlr : l ≤ r) (hr : f r ≤ t) (hm : AntitoneOn f (Icc l r)) :
    ∃ a ∈ Icc l r, ∀ x ∈ Icc l r, f x ≤ t ↔ a ≤ x := by
  have hc : IsCompact (Icc l r ∩ {x | f x ≤ t}) := isCompact_Icc.inter_right (isClosed_le hf continuous_const)
  obtain ⟨a, ha, ha'⟩ := hc.exists_isLeast ⟨r, ⟨hlr,le_rfl⟩,hr⟩
  exact ⟨a, ha.1, fun x hx => ⟨fun h => ha' ⟨hx,h⟩, fun h => (hm ha.1 hx h).trans ha.2⟩⟩
lemma wave_sublevel (t : ℝ) : ∃ a b c : ℝ, a < b ∧ b ≤ c ∧ {x | wave x ≤ t} = Iic a ∪ Icc b c := by
  let k : ℤ := ⌊t⌋
  let K : ℝ := k
  have hk : K ≤ t := Int.floor_le t
  have hk' : t < K+1 := Int.lt_floor_add_one t
  have hcast : ((k-1 : ℤ) : ℝ) = K-1 := by simp [K]
  have htop : wave K = K+1 := wave_int k
  have hmid : wave (K+1/2) = K := wave_mid k
  have hprev : wave (K-1/2) = K-1 := by convert wave_mid (k-1) using 2 <;> rw [hcast] <;> ring
  have hprevM : MonotoneOn wave (Icc (K-1/2) K) := by convert wave_mono (k-1) using 2 <;> rw [hcast] <;> ring
  obtain ⟨a,ha,ha'⟩ := sublevel_up wave_smooth.continuous (l := K-1/2) (r := K) (t := t)
    (by linarith) (by rw [hprev]; linarith) hprevM
  obtain ⟨b,hb,hb'⟩ := sublevel_down wave_smooth.continuous (l := K) (r := K+1/2)
    (by linarith) (hmid.le.trans hk) (wave_anti k)
  obtain ⟨c,hc,hc'⟩ := sublevel_up wave_smooth.continuous (l := K+1/2) (r := K+1)
    (by linarith) (hmid.le.trans hk) (wave_mono k)
  have haK : a < K := lt_of_le_of_ne ha.2 (fun he => (not_le.mpr hk') (htop ▸ (ha' K ⟨by linarith,le_rfl⟩).2 he.ge))
  refine ⟨a,b,c,haK.trans_le hb.1,hb.2.trans hc.1,?_⟩
  ext x
  change (wave x ≤ t) ↔ (x ≤ a ∨ b ≤ x ∧ x ≤ c)
  by_cases h1 : x < K-1/2
  · suffices wave x ≤ t by exact iff_of_true this (Or.inl (h1.le.trans ha.1))
    by_cases h : x < K-1
    · have hf : ((⌊x⌋ : ℤ) : ℝ) < K-1 := (Int.floor_le x).trans_lt h
      rw [← hcast] at hf
      have hi : ⌊x⌋ < k-1 := by exact_mod_cast hf
      have hi' : ((⌊x⌋ : ℤ) : ℝ) ≤ K-2 := by
        have hh : ⌊x⌋ ≤ k-2 := by omega
        simpa [K] using (show ((⌊x⌋ : ℤ) : ℝ) ≤ ((k-2 : ℤ) : ℝ) by exact_mod_cast hh)
      exact (piece_bounds _ _).2.trans (by linarith)
    · have hx : x ∈ Ico (((k-1 : ℤ) : ℝ)) (((k-1 : ℤ) : ℝ)+1) := by
        rw [hcast]; exact ⟨not_lt.mp h, by linarith⟩
      rw [wave_eq _ hx, wavePiece_left _ _ (by rw [hcast]; linarith), hcast]
      linarith [Real.smoothTransition.nonneg (4*(x-(K-1))-1/2)]
  by_cases h2 : x ≤ K
  · rw [ha' x ⟨not_lt.mp h1,h2⟩]
    by_cases h3 : b ≤ x
    · have he : x = K := le_antisymm h2 (hb.1.trans h3)
      have hbK : wave K ≤ t := (hb' K ⟨le_rfl,by linarith⟩).2 (by simpa only [he] using h3)
      linarith
    · simp [h3]
  by_cases h3 : x ≤ K+1/2
  · rw [hb' x ⟨(not_le.mp h2).le,h3⟩]
    have hh : ¬x ≤ a := by linarith
    simp [hh, h3.trans hc.1]
  by_cases h4 : x ≤ K+1
  · rw [hc' x ⟨(not_le.mp h3).le,h4⟩]
    have hh : ¬x ≤ a := by linarith
    simp [hh, hb.2.trans (not_le.mp h3).le]
  · have hf : k+1 ≤ ⌊x⌋ := Int.le_floor.mpr (by push_cast; linarith)
    have hf' : K+1 ≤ ((⌊x⌋ : ℤ) : ℝ) := by
      simpa [K] using (show ((k+1 : ℤ) : ℝ) ≤ ((⌊x⌋ : ℤ) : ℝ) by exact_mod_cast hf)
    have hval : ((⌊x⌋ : ℤ) : ℝ) ≤ wave x := (piece_bounds _ _).1
    have hh : ¬wave x ≤ t := by linarith
    have hh' : ¬x ≤ a := by linarith
    have hh'' : ¬x ≤ c := by linarith [hc.2]
    simp [hh,hh',hh'']
lemma wave_surj (t : ℝ) : ∃ a, wave a = t+1 := by
  let k : ℤ := ⌊t⌋
  have h₁ := wave_int k
  have h₂ : wave ((k : ℝ)+1) = (k : ℝ)+2 := by
    have h := wave_int (k+1)
    push_cast at h
    convert h using 1 <;> ring
  have hm : t+1 ∈ Icc (wave (k : ℝ)) (wave ((k : ℝ)+1)) := by
    rw [h₁,h₂]
    exact ⟨by linarith [Int.floor_le t],by linarith [Int.lt_floor_add_one t]⟩
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (show (k:ℝ) ≤ (k:ℝ)+1 by linarith) wave_smooth.continuous.continuousOn hm
  exact ⟨x,hx⟩

abbrev Plane := ℝ × ℝ
abbrev Model := Euclid 2 × ℝ
abbrev Excl (s : Set ℝ) : Set Plane := {z | z.2 ≠ 0 ∨ z.1 ∉ s}
abbrev puncture : Set Plane := {0}ᶜ
noncomputable def ofMaps {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {t : Set Y} {f : X → Y} {g : Y → X}
    (hf : MapsTo f s t) (hg : MapsTo g t s) (hgf : LeftInvOn g f s) (hfg : LeftInvOn f g t)
    (cf : ContinuousOn f s) (cg : ContinuousOn g t) : s ≃ₜ t where
  toFun x := ⟨f x,hf x.2⟩
  invFun y := ⟨g y,hg y.2⟩
  left_inv x := Subtype.ext (hgf x.2)
  right_inv y := Subtype.ext (hfg y.2)
  continuous_toFun := (cf.comp_continuous continuous_subtype_val Subtype.prop).subtype_mk _
  continuous_invFun := (cg.comp_continuous continuous_subtype_val Subtype.prop).subtype_mk _
noncomputable def nested {X : Type*} [TopologicalSpace X] {s t : Set X} (h : t ⊆ s) :
    ↥t ≃ₜ {x : s // x.val ∈ t} where
  toFun x := ⟨⟨x.val,h x.2⟩,x.2⟩
  invFun x := ⟨x.val.val,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
noncomputable def slitFun (a : ℝ) (z : Plane) : Plane :=
  (Real.log (z.1-a + Real.sqrt ((z.1-a)^2+z.2^2)),z.2)
noncomputable def slitInv (a : ℝ) (z : Plane) : Plane :=
  (a + (Real.exp z.1 ^ 2 - z.2^2) / (2 * Real.exp z.1), z.2)
lemma slit_pos (a : ℝ) {z : Plane} (hz : z ∈ Excl (Iic a)) : 0 < z.1-a + Real.sqrt ((z.1-a)^2+z.2^2) := by
  rcases hz with h | h
  · have hsq := Real.sq_sqrt (show 0 ≤ (z.1-a)^2+z.2^2 by positivity)
    have hy : 0 < z.2^2 := sq_pos_of_ne_zero h
    have hn := Real.sqrt_nonneg ((z.1-a)^2+z.2^2)
    by_contra! hh
    have := mul_nonneg (show 0 ≤ -(z.1-a) - Real.sqrt ((z.1-a)^2+z.2^2) by linarith)
      (show 0 ≤ -(z.1-a) + Real.sqrt ((z.1-a)^2+z.2^2) by linarith)
    nlinarith
  · have h' : a < z.1 := lt_of_not_ge h
    linarith [Real.sqrt_nonneg ((z.1-a)^2+z.2^2)]
noncomputable def slit (a : ℝ) : Excl (Iic a) ≃ₜ Plane := by
  refine (ofMaps (s := Excl (Iic a)) (f := slitFun a) (g := slitInv a) (t := univ)
    (by intro z hz; exact mem_univ _) ?_ ?_ ?_ ?_ ?_).trans (Homeomorph.Set.univ _)
  · intro z _
    by_cases h : z.2 = 0
    · right
      change ¬ a + (Real.exp z.1^2-z.2^2)/(2*Real.exp z.1) ≤ a
      rw [h]
      have hp : 0 < (Real.exp z.1^2 - 0^2)/(2*Real.exp z.1) := by simp; positivity
      linarith
    · exact Or.inl h
  · intro z hz
    refine Prod.ext ?_ ?_
    swap; rfl
    change a + (Real.exp (Real.log _) ^ 2 - z.2^2) / (2 * Real.exp (Real.log _)) = z.1
    rw [Real.exp_log (slit_pos a hz)]
    have hp := (slit_pos a hz).ne'
    have hs := Real.sq_sqrt (show 0 ≤ (z.1-a)^2+z.2^2 by positivity)
    field_simp
    nlinarith
  · intro z _
    refine Prod.ext ?_ ?_
    swap; rfl
    let u := Real.exp z.1
    let d := (u^2-z.2^2)/(2*u)
    have hu : 0 < u := Real.exp_pos _
    have hd : d*(2*u) = u^2-z.2^2 := div_mul_cancel₀ _ (by positivity)
    have hh : 0 < u-d := by
      rw [sub_pos]
      change (u^2-z.2^2)/(2*u) < u
      rw [div_lt_iff₀ (show 0 < 2*u by positivity)]
      nlinarith [sq_pos_of_pos hu, sq_nonneg z.2]
    have he : Real.sqrt (d^2+z.2^2) = u-d := by
      rw [show d^2+z.2^2 = (u-d)^2 by nlinarith, Real.sqrt_sq hh.le]
    change Real.log (a+d-a+Real.sqrt ((a+d-a)^2+z.2^2)) = z.1
    rw [show a+d-a = d by ring, he, show d + (u-d) = u by ring]
    exact Real.log_exp _
  · intro z hz
    have hc : Continuous (fun w : Plane => w.1-a + Real.sqrt ((w.1-a)^2+w.2^2)) := by fun_prop
    exact ((hc.continuousAt.log (slit_pos a hz).ne').prodMk continuousAt_snd).continuousWithinAt
  · apply Continuous.continuousOn
    unfold slitInv
    exact (continuous_const.add ((((Real.continuous_exp.comp continuous_fst).pow 2).sub
      (continuous_snd.pow 2)).div (continuous_const.mul (Real.continuous_exp.comp continuous_fst))
      (fun z : Plane => mul_ne_zero (by norm_num) (Real.exp_ne_zero z.1)))).prodMk continuous_snd
lemma slit_axis (a b : ℝ) (hab : a < b) (z : Excl (Iic a)) (hy : z.val.2 = 0) :
    ((slit a z).1 ≤ Real.log (2*(b-a)) ↔ z.val.1 ≤ b) ∧
    (Real.log (2*(b-a)) ≤ (slit a z).1 ↔ b ≤ z.val.1) := by
  have h : a < z.val.1 := by rcases z.2 with hn | hn; contradiction; exact lt_of_not_ge hn
  have he : (slit a z).1 = Real.log (2*(z.val.1-a)) := by
    change Real.log (z.val.1-a + Real.sqrt ((z.val.1-a)^2+z.val.2^2)) = _
    rw [hy, zero_pow (by norm_num), add_zero, Real.sqrt_sq (sub_nonneg.mpr h.le)]
    congr 1
    ring
  rw [he, Real.log_le_log_iff (by positivity) (by positivity), Real.log_le_log_iff (by positivity) (by positivity)]
  constructor <;> constructor <;> intro hh <;> linarith
noncomputable def slitRestrict (a : ℝ) (S T : Set ℝ) (h : ∀ z : Excl (Iic a), z.val ∈ Excl S ↔ slit a z ∈ Excl T) :
    Excl (Iic a ∪ S) ≃ₜ Excl T := by
  have hsplit : Excl (Iic a ∪ S) = Excl (Iic a) ∩ Excl S := by ext z; simp [Excl, or_and_left]
  refine (Homeomorph.setCongr hsplit).trans ((nested inter_subset_left).trans ((slit a).subtype ?_))
  intro z
  exact (and_iff_right z.2).trans (h z)
noncomputable def affineHoriz (m b : ℝ) (hm : m ≠ 0) : Plane ≃ₜ Plane where
  toFun z := (m*z.1+b,z.2)
  invFun z := ((z.1-b)/m,z.2)
  left_inv z := Prod.ext (by dsimp; field_simp; ring) rfl
  right_inv z := Prod.ext (by dsimp; field_simp; ring) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
noncomputable def twoSlits : Excl (Iic (-1) ∪ Ici 1) ≃ₜ Plane := by
  let b := Real.log (2*(1-(-1 : ℝ)))
  have e := slitRestrict (-1) (Ici 1) (Ici b) (by
    intro z
    change (z.val.2 ≠ 0 ∨ ¬ 1 ≤ z.val.1) ↔ (z.val.2 ≠ 0 ∨ ¬ b ≤ (slit (-1) z).1)
    by_cases h : z.val.2 = 0
    · rw [(slit_axis (-1) 1 (by norm_num) z h).2]
    · simp [h])
  have e' : Excl (Ici b) ≃ₜ Excl (Iic (-b)) := (affineHoriz (-1) 0 (by norm_num)).subtype (by
    intro z
    change (z.2 ≠ 0 ∨ ¬ b ≤ z.1) ↔ (z.2 ≠ 0 ∨ ¬ (-1)*z.1+0 ≤ -b)
    have hh : b ≤ z.1 ↔ (-1)*z.1+0 ≤ -b := by constructor <;> intro h <;> linarith
    rw [hh])
  exact e.trans (e'.trans (slit (-b)))
noncomputable def invPlane (z : Plane) : Plane := (z.1/(z.1^2+z.2^2),z.2/(z.1^2+z.2^2))
lemma normsq_pos {z : Plane} (hz : z ∈ puncture) : 0 < z.1^2+z.2^2 := by
  by_contra! h
  have hx : z.1 = 0 := by nlinarith [sq_nonneg z.1,sq_nonneg z.2]
  have hy : z.2 = 0 := by nlinarith [sq_nonneg z.1,sq_nonneg z.2]
  exact hz (Prod.ext hx hy)
noncomputable def invert : ↥puncture ≃ₜ ↥puncture := by
  have hm : MapsTo invPlane puncture puncture := by
    intro z hz he
    have h := (normsq_pos hz).ne'
    have h1 : z.1 / (z.1^2+z.2^2) = 0 := congrArg Prod.fst he
    have h2 : z.2 / (z.1^2+z.2^2) = 0 := congrArg Prod.snd he
    exact hz (Prod.ext ((div_eq_zero_iff.mp h1).resolve_right h) ((div_eq_zero_iff.mp h2).resolve_right h))
  have hi : LeftInvOn invPlane invPlane puncture := by
    intro z hz
    have h := (normsq_pos hz).ne'
    have hh : (z.1/(z.1^2+z.2^2))^2+(z.2/(z.1^2+z.2^2))^2 = 1/(z.1^2+z.2^2) := by field_simp
    apply Prod.ext <;> simp only [invPlane, hh, div_div_eq_mul_div, div_mul_cancel₀ _ h, div_one]
  have hc : ContinuousOn invPlane puncture := by
    have h : Continuous (fun z : Plane => z.1^2+z.2^2) := by fun_prop
    intro z hz
    exact ((continuousAt_fst.div h.continuousAt (normsq_pos hz).ne').prodMk
      (continuousAt_snd.div h.continuousAt (normsq_pos hz).ne')).continuousWithinAt
  exact ofMaps hm hm hi hi hc hc
lemma invert_flips (z : ↥puncture) :
    z.val ∈ Excl (Icc (-1) 1) ↔ (invert z).val ∈ Excl (Iic (-1) ∪ Ici 1) := by
  obtain ⟨⟨x,y⟩,hz⟩ := z
  have hp := (normsq_pos hz).ne'
  change (y ≠ 0 ∨ x ∉ Icc (-1) 1) ↔ (y/(x^2+y^2) ≠ 0 ∨ x/(x^2+y^2) ∉ Iic (-1) ∪ Ici 1)
  by_cases hy : y = 0
  · subst y
    have hx : x ≠ 0 := fun he => hz (Prod.ext he rfl)
    have hp' : 0 < x^2 := sq_pos_of_ne_zero hx
    simp only [zero_pow (by norm_num : (2:ℕ) ≠ 0), add_zero, zero_div, ne_eq, not_true_eq_false,
      false_or, mem_union, mem_Iic, mem_Ici, mem_Icc, not_and_or, not_le, not_or]
    rw [lt_div_iff₀ hp', div_lt_iff₀ hp', neg_one_mul, one_mul]
    rcases lt_or_gt_of_ne hx with h | h
    · have hh : -(x^2) < x ↔ x < -1 := by
        constructor
        · intro hh
          by_contra! h'
          nlinarith [mul_nonneg (neg_nonneg.mpr h.le) (show 0 ≤ x+1 by linarith)]
        · intro h'
          nlinarith [mul_pos (neg_pos.mpr h) (show 0 < -(x+1) by linarith)]
      constructor
      · rintro (h' | h')
        · exact ⟨hh.mpr h',h.trans hp'⟩
        · linarith
      · exact fun h' => Or.inl (hh.mp h'.1)
    · have hh : x < x^2 ↔ 1 < x := by
        constructor
        · intro hh
          by_contra! h'
          nlinarith [mul_nonneg h.le (show 0 ≤ 1-x by linarith)]
        · intro h'
          nlinarith [mul_pos h (show 0 < x-1 by linarith)]
      constructor
      · rintro (h' | h')
        · linarith
        · exact ⟨by linarith,hh.mpr h'⟩
      · exact fun h' => Or.inr (hh.mp h'.2)
  · simp [hy,hp]
noncomputable def segmentPuncture (b c : ℝ) (hbc : b ≤ c) : Excl (Icc b c) ≃ₜ ↥puncture := by
  by_cases h : b < c
  · let m := 2/(c-b)
    let d := -1-m*b
    have hm : 0 < m := div_pos (by norm_num) (sub_pos.mpr h)
    have hmb : m*b+d = -1 := by dsimp [d]; ring
    have hmc : m*c+d = 1 := by
      have he : m * (c - b) = 2 := div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')
      dsimp [d]; nlinarith
    have e : Excl (Icc b c) ≃ₜ Excl (Icc (-1) 1) := (affineHoriz m d hm.ne').subtype (by
      intro z
      change (z.2 ≠ 0 ∨ ¬ (b ≤ z.1 ∧ z.1 ≤ c)) ↔
        (z.2 ≠ 0 ∨ ¬ (-1 ≤ m*z.1+d ∧ m*z.1+d ≤ 1))
      rw [← hmb, ← hmc, add_le_add_iff_right, add_le_add_iff_right, mul_le_mul_iff_right₀ hm, mul_le_mul_iff_right₀ hm])
    let S := Excl (Icc (-1) 1)
    let T := Excl (Iic (-1) ∪ Ici 1)
    have hs : S ⊆ puncture := by
      rintro z hz hz0
      have he : z = 0 := hz0
      subst z
      rcases hz with hz | hz
      · exact hz rfl
      · apply hz; change (-1:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 1; norm_num
    have ht : (0 : Plane) ∈ T := Or.inr (by change ¬ ((0:ℝ) ≤ -1 ∨ (1:ℝ) ≤ 0); norm_num)
    let u := twoSlits ⟨0,ht⟩
    have hE₁ : {z : T // z.val ∈ puncture} ≃ₜ {z : Plane // z ≠ u} := twoSlits.subtype (by
      intro z
      change z.val ≠ 0 ↔ twoSlits z ≠ u
      exact not_congr (show z.val = 0 ↔ twoSlits z = u from
        ⟨fun h => congrArg twoSlits (Subtype.ext h),fun h => congrArg Subtype.val (twoSlits.injective h)⟩))
    have hE₂ : {z : Plane // z ≠ u} ≃ₜ ↥puncture := (Homeomorph.addRight (-u)).subtype (by
      intro z; change z ≠ u ↔ z + -u ≠ 0; rw [← sub_eq_add_neg, sub_ne_zero])
    let hE := hE₁.trans hE₂
    have hi : {z : puncture // z.val ∈ S} ≃ₜ {z : puncture // z.val ∈ T} := invert.subtype invert_flips
    refine e.trans ((nested hs).trans (hi.trans ?_))
    exact { toFun := fun z => hE ⟨⟨z.val.val,z.2⟩,z.val.2⟩
            invFun := fun z => ⟨⟨(hE.symm z).val.val,(hE.symm z).2⟩,(hE.symm z).val.2⟩
            left_inv := fun z => by simp
            right_inv := fun z => by simp
            continuous_toFun := hE.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ |>.subtype_mk _)
            continuous_invFun := by
              apply Continuous.subtype_mk
              apply Continuous.subtype_mk
              exact continuous_subtype_val.comp (continuous_subtype_val.comp hE.symm.continuous) }
  · have he : c = b := le_antisymm (le_of_not_gt h) hbc
    subst c
    refine (affineHoriz 1 (-b) one_ne_zero).subtype fun z => ?_
    change (z.2 ≠ 0 ∨ ¬ (b ≤ z.1 ∧ z.1 ≤ b)) ↔ (1*z.1 + -b,z.2) ≠ 0
    have he : (1*z.1 + -b,z.2) = (0:Plane) ↔ z.1=b ∧ z.2=0 := by
      rw [Prod.ext_iff]; change (1*z.1 + -b = 0 ∧ z.2 = 0) ↔ _
      rw [one_mul, ← sub_eq_add_neg, sub_eq_zero]
    refine Iff.trans ?_ (not_congr he).symm
    constructor
    · rintro (h | h) ⟨he,hy⟩
      · exact h hy
      · exact h ⟨he.ge,he.le⟩
    · intro h
      by_cases hy : z.2 = 0
      · exact Or.inr (fun hh => h ⟨le_antisymm hh.2 hh.1,hy⟩)
      · exact Or.inl hy

noncomputable def sigInterval : ℝ ≃ₜ ↥(Ioo (0:ℝ) 1) :=
  (Real.sigmoid_strictMono.codRestrict (fun x => Real.range_sigmoid ▸ mem_range_self x)).orderIsoOfSurjective
    _ (fun ⟨x,hx⟩ => by
      rw [← Real.range_sigmoid] at hx
      obtain ⟨y,hy⟩ := hx
      exact ⟨y,Subtype.ext hy⟩) |>.toHomeomorph
noncomputable def punctureAnnulus : ↥puncture ≃ₜ Annulus := by
  let ep : Plane ≃ₜ Euclid 2 := (Homeomorph.finTwoArrow (X := ℝ)).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm.toHomeomorph
  have ep0 : ep 0 = 0 := by apply PiLp.ext; intro i; fin_cases i <;> rfl
  have eh : ↥puncture ≃ₜ ↥({0}ᶜ : Set (Euclid 2)) := ep.subtype (by
    intro x; change x ≠ 0 ↔ ep x ≠ 0; rw [← ep0,ep.injective.ne_iff])
  let r := Real.sqrt 3
  have hr : 0 < r := by dsimp [r]; positivity
  have er : ↥(Ioo (0:ℝ) 1) ≃ₜ ↥(Ioo 0 r) := by
    refine (Homeomorph.mulLeft₀ r hr.ne').subtype fun u => ?_
    change (0 < u ∧ u < 1) ↔ (0 < r*u ∧ r*u < r)
    have h : r*u < r ↔ u < 1 := by
      constructor
      · intro h; by_contra! hn; nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hn)]
      · intro h; nlinarith [mul_pos hr (sub_pos.mpr h)]
    rw [h,mul_pos_iff_of_pos_left hr]
  exact eh.trans ((homeomorphUnitSphereProd _).trans ((Homeomorph.prodComm _ _).trans
    ((Real.expOrderIso.toHomeomorph.symm.trans (sigInterval.trans er)).prodCongr (Homeomorph.refl _))))
lemma annulus_conn : ConnectedSpace Annulus := by
  have h : 1 < Module.rank ℝ (Euclid 2) := by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  letI := Subtype.connectedSpace (isPathConnected_sphere h (0 : Euclid 2) (r := 1) (by norm_num)).isConnected
  letI := Subtype.connectedSpace (isConnected_Ioo (show (0:ℝ) < Real.sqrt 3 by positivity))
  infer_instance

def slice (g : ℝ → ℝ) (t : ℝ) : Set Plane := {z | t < g z.1 + z.2^2}
noncomputable def width (g : ℝ → ℝ) (t x : ℝ) := Real.sqrt (max (t - g x) 0)
noncomputable def adjust (w : ℝ → ℝ) (z : Plane) : Plane := (z.1, if z.2 < 0 then z.2 + w z.1 else z.2 - w z.1)
lemma adjust_cont {w g : ℝ → ℝ} (hw : Continuous w) (hg : Continuous g) {t : ℝ}
    (hz : ∀ x, t < g x → w x = 0) {s : Set Plane} (hs : ∀ z ∈ s, z.2 = 0 → t < g z.1) : ContinuousOn (adjust w) s := by
  intro z hzs
  apply ContinuousAt.continuousWithinAt
  rcases lt_trichotomy z.2 0 with h | h | h
  · have hc : Continuous (fun z : Plane => (z.1, z.2 + w z.1)) := by fun_prop
    apply hc.continuousAt.congr
    filter_upwards [continuousAt_snd.eventually_lt continuousAt_const h] with v hv
    simp [adjust,hv]
  · apply continuousAt_id.congr
    have hh : ContinuousAt (fun z : Plane => g z.1) z := hg.continuousAt.comp continuousAt_fst
    filter_upwards [continuousAt_const.eventually_lt hh (hs z hzs h)] with v hv
    simp [adjust, hz v.1 hv]
  · have hc : Continuous (fun z : Plane => (z.1, z.2 - w z.1)) := by fun_prop
    apply hc.continuousAt.congr
    filter_upwards [continuousAt_const.eventually_lt continuousAt_snd h] with v hv
    simp [adjust,not_lt.mpr hv.le]
noncomputable def sliceFlat {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) : slice g t ≃ₜ Excl {x | g x ≤ t} := by
  let w := width g t
  have wn (x : ℝ) : 0 ≤ w x := Real.sqrt_nonneg _
  have ws (x : ℝ) : (w x)^2 = max (t-g x) 0 := Real.sq_sqrt (le_max_right _ _)
  have wz (x : ℝ) (h : t < g x) : w x = 0 := by simp [w,width,max_eq_right (by linarith : t-g x ≤ 0)]
  have wc : Continuous w := by unfold w width; fun_prop
  have ha : ∀ z ∈ slice g t, (z.2 < 0 ↔ (adjust w z).2 < 0) ∧ (0 < z.2 ↔ 0 < (adjust w z).2) := by
    intro z hz
    change t < g z.1 + z.2^2 at hz
    by_cases h : t < g z.1
    · simp [adjust,wz _ h]
    · have hh : (w z.1)^2 < z.2^2 := by rw [ws,max_eq_left (sub_nonneg.mpr (not_lt.mp h))]; linarith
      have hlt : w z.1 < |z.2| := by
        have hn := wn z.1
        by_contra! ht
        have hh' := mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ w z.1 + |z.2| by positivity)
        nlinarith [sq_abs z.2]
      rcases lt_or_ge z.2 0 with hy | hy
      · rw [abs_of_neg hy] at hlt
        simp only [adjust, if_pos hy]
        exact ⟨iff_of_true hy (by linarith),iff_of_false (by linarith) (by linarith)⟩
      · rw [abs_of_nonneg hy] at hlt
        simp only [adjust, if_neg (not_lt.mpr hy)]
        exact ⟨iff_of_false (by linarith) (by linarith),iff_of_true (by linarith [wn z.1]) (by linarith)⟩
  have hb : ∀ z : Plane, (z.2 < 0 ↔ (adjust (fun x => -w x) z).2 < 0) ∧
      |(adjust (fun x => -w x) z).2| = |z.2| + w z.1 := by
    intro z
    rcases lt_or_ge z.2 0 with h | h
    · have hn : z.2 + -w z.1 < 0 := by linarith [wn z.1]
      simp [adjust, h, hn, abs_of_neg h, abs_of_neg hn]
      ring
    · have hn : 0 ≤ z.2 + w z.1 := by linarith [wn z.1]
      simp [adjust, not_lt.mpr h, not_lt.mpr hn, abs_of_nonneg h, abs_of_nonneg hn]
  refine ofMaps (f := adjust w) (g := adjust (fun x => -w x)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro z hz
    by_cases h : t < g z.1
    · exact Or.inr (not_le.mpr h)
    · left
      have hz' : z.2 ≠ 0 := by
        intro he
        have ht : t < g z.1 + z.2^2 := hz
        simp [he] at ht
        exact h ht
      rcases lt_or_gt_of_ne hz' with hn | hp
      · exact ((ha z hz).1.mp hn).ne
      · exact ((ha z hz).2.mp hp).ne'
  · intro z hz
    change t < g z.1 + (adjust (fun x => -w x) z).2^2
    by_cases h : t < g z.1
    · linarith [sq_nonneg (adjust (fun x => -w x) z).2]
    · have hy : z.2 ≠ 0 := hz.resolve_right (not_not.mpr (not_lt.mp h))
      have hpos := abs_pos.mpr hy
      have hws : (w z.1)^2 = t-g z.1 := (ws _).trans (max_eq_left (sub_nonneg.mpr (not_lt.mp h)))
      have hsq : (adjust (fun x => -w x) z).2^2 = (|z.2|+w z.1)^2 := by rw [← (hb z).2, sq_abs]
      rw [hsq]
      nlinarith [sq_pos_of_pos hpos,mul_nonneg hpos.le (wn z.1)]
  · intro z hz
    apply Prod.ext
    · rfl
    · by_cases h : z.2 < 0
      · have h' := (ha z hz).1.mp h
        change (if z.2 < 0 then z.2+w z.1 else z.2-w z.1) < 0 at h'
        simp only [if_pos h] at h'
        simp only [adjust, if_pos h, if_pos h']
        ring
      · have h' := mt (ha z hz).1.mpr h
        change ¬ (if z.2 < 0 then z.2+w z.1 else z.2-w z.1) < 0 at h'
        simp only [if_neg h] at h'
        simp only [adjust, if_neg h, if_neg h']
        ring
  · intro z _
    apply Prod.ext
    · rfl
    · by_cases h : z.2 < 0
      · have h' := (hb z).1.mp h
        change (if z.2 < 0 then z.2 + -w z.1 else z.2 - -w z.1) < 0 at h'
        simp only [if_pos h] at h'
        simp only [adjust, if_pos h, if_pos h']
        ring
      · have h' := mt (hb z).1.mpr h
        change ¬ (if z.2 < 0 then z.2 + -w z.1 else z.2 - -w z.1) < 0 at h'
        simp only [if_neg h] at h'
        simp only [adjust, if_neg h, if_neg h']
        ring
  · apply adjust_cont wc hg wz
    intro z hz hy; change t < g z.1 + z.2^2 at hz; simpa [hy] using hz
  · apply adjust_cont wc.neg hg (by intro x hx; simp [wz x hx])
    intro z hz hy; exact lt_of_not_ge (hz.resolve_left (not_not.mpr hy))
lemma slice_annulus (t : ℝ) : Nonempty (slice wave t ≃ₜ Annulus) := by
  obtain ⟨a,b,c,hab,hbc,he⟩ := wave_sublevel t
  let b' := Real.log (2*(b-a))
  let c' := Real.log (2*(c-a))
  have hbc' : b' ≤ c' := Real.strictMonoOn_log.monotoneOn (by show 0 < 2*(b-a); positivity)
    (by show 0 < 2*(c-a); exact mul_pos (by norm_num) (sub_pos.mpr (hab.trans_le hbc))) (by linarith)
  have e : Excl (Iic a ∪ Icc b c) ≃ₜ Excl (Icc b' c') := slitRestrict a (Icc b c) (Icc b' c') (by
    intro z
    change (z.val.2 ≠ 0 ∨ ¬ (b ≤ z.val.1 ∧ z.val.1 ≤ c)) ↔
      (z.val.2 ≠ 0 ∨ ¬ (b' ≤ (slit a z).1 ∧ (slit a z).1 ≤ c'))
    by_cases hz : z.val.2 = 0
    · rw [(slit_axis a b hab z hz).2, (slit_axis a c (hab.trans_le hbc) z hz).1]
    · simp [hz])
  exact ⟨(sliceFlat wave_smooth.continuous t).trans ((Homeomorph.setCongr (congrArg Excl he)).trans
    (e.trans ((segmentPuncture b' c' hbc').trans punctureAnnulus)))⟩

lemma coord_cd {n : ℕ} (i : Fin n) : ContDiff ℝ ∞ (fun x : Euclid n => x i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
lemma cd_euclid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {s : Set E} {f : E → Euclid n} (h : ∀ i, ContDiffOn ℝ ∞ (fun x => f x i) s) : ContDiffOn ℝ ∞ f s := by
  have he : ContDiffOn ℝ ∞ (fun x i => f x i : E → Fin n → ℝ) s := contDiffOn_pi.mpr h
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp_contDiffOn he
lemma unit_open (n : ℕ) : IsOpen (unitBox n) := by
  have h : unitBox n = ⋂ i : Fin n, (fun x : Euclid n => x i) ⁻¹' Ioo (0 : ℝ) 1 := by ext x; simp [unitBox]
  rw [h]
  exact isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage (coord_cd i).continuous)
lemma corner {p q : Euclid 3} (hp : p ∈ closure (unitBox 3)) (hq : q ∈ closure (unitBox 3))
    (h : dist p q = Real.sqrt 3) : ∀ i, (p i = 0 ∧ q i = 1) ∨ (p i = 1 ∧ q i = 0) := by
  have hb (i : Fin 3) : p i ∈ Icc (0:ℝ) 1 ∧ q i ∈ Icc (0:ℝ) 1 := by
    have hc : IsClosed ((fun x : Euclid 3 => x i) ⁻¹' Icc (0:ℝ) 1) := isClosed_Icc.preimage (coord_cd i).continuous
    have hs : unitBox 3 ⊆ (fun x : Euclid 3 => x i) ⁻¹' Icc (0:ℝ) 1 := fun x hx => ⟨(hx i).1.le,(hx i).2.le⟩
    exact ⟨(closure_minimal hs hc) hp,(closure_minimal hs hc) hq⟩
  have hsum : ∑ i, (p i - q i)^2 = 3 := by
    have hh : dist p q ^ 2 = (Real.sqrt 3)^2 := congrArg (fun x : ℝ => x^2) h
    simpa only [EuclideanSpace.dist_sq_eq, Real.dist_eq, sq_abs, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] using hh
  have hb' (i : Fin 3) : (p i - q i)^2 ≤ 1 := by
    obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := hb i
    have he : 0 ≤ (1 - (p i-q i)) * (1+(p i-q i)) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hsq (i : Fin 3) : (p i-q i)^2 = 1 := by
    rw [Fin.sum_univ_three] at hsum
    have h0 : (p 0-q 0)^2=1 := by linarith [hb' 0,hb' 1,hb' 2]
    have h1 : (p 1-q 1)^2=1 := by linarith [hb' 0,hb' 1,hb' 2]
    have h2 : (p 2-q 2)^2=1 := by linarith [hb' 0,hb' 1,hb' 2]
    fin_cases i <;> assumption
  intro i
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := hb i
  have he : (p i-q i-1)*(p i-q i+1) = 0 := by nlinarith [hsq i]
  rcases mul_eq_zero.mp he with he | he
  · right; constructor <;> linarith
  · left; constructor <;> linarith
noncomputable def flipCoord (p : Euclid 3) (i : Fin 3) (x : ℝ) := if p i = 0 then x else 1-x
lemma flip_mem (p : Euclid 3) (i : Fin 3) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : flipCoord p i x ∈ Ioo (0:ℝ) 1 := by
  unfold flipCoord; split
  · exact hx
  · exact ⟨by linarith [hx.2],by linarith [hx.1]⟩
lemma flip_inv (p : Euclid 3) (i : Fin 3) (x : ℝ) : flipCoord p i (flipCoord p i x) = x := by unfold flipCoord; split <;> simp_all
lemma flip_cd (p : Euclid 3) (i : Fin 3) : ContDiff ℝ ∞ (flipCoord p i) := by
  unfold flipCoord; by_cases h : p i = 0 <;> simp only [h, if_true, if_false] <;> fun_prop
noncomputable def logit (x : ℝ) := -Real.log (x⁻¹-1)
lemma logit_pos {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 0 < x⁻¹-1 := by rw [sub_pos,one_lt_inv₀ hx.1]; exact hx.2
lemma logit_cd : ContDiffOn ℝ ∞ logit (Ioo 0 1) := by
  unfold logit
  have h : ContDiffOn ℝ ∞ (fun x : ℝ => x⁻¹-1) (Ioo 0 1) :=
    (contDiffOn_id.inv (fun x hx => (mem_Ioo.mp hx).1.ne')).sub contDiffOn_const
  exact (h.log (fun x hx => (logit_pos hx).ne')).neg
lemma logit_sig (x : ℝ) : logit (Real.sigmoid x) = x := by
  rw [logit, Real.sigmoid_def, inv_inv, add_sub_cancel_left, Real.log_exp, neg_neg]
lemma sig_logit {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : Real.sigmoid (logit x) = x := by
  rw [logit, Real.sigmoid_def, neg_neg, Real.exp_log (logit_pos hx)]
  ring_nf
  exact inv_inv x
lemma sig_mem (x : ℝ) : Real.sigmoid x ∈ Ioo (0:ℝ) 1 := Real.range_sigmoid ▸ mem_range_self x
noncomputable def bracket (g : ℝ → ℝ) (z : Model) : ℝ := (g (z.1 0) + (z.1 1)^2-z.2)/(1+(z.1 1)^2)
def region (g : ℝ → ℝ) : Set Model := {z | z.2 < g (z.1 0) + (z.1 1)^2}
noncomputable def into (g : ℝ → ℝ) (p : Euclid 3) (x : Euclid 3) : Model :=
  let u := fun i => logit (flipCoord p i (x i))
  let a := u 0 - u 1
  let b := u 1
  ((!₂[a,b]), g a + b^2 - (1+b^2)*Real.exp (u 2-b))
noncomputable def out (g : ℝ → ℝ) (p : Euclid 3) (z : Model) : Euclid 3 :=
  let a := z.1 0
  let b := z.1 1
  let v := ![a+b,b,b+Real.log (bracket g z)]
  WithLp.toLp 2 (fun i => flipCoord p i (Real.sigmoid (v i)))
lemma into_mem (g : ℝ → ℝ) (p : Euclid 3) (x : Euclid 3) : into g p x ∈ region g := by
  change g _ + _^2 - _ < g _ + _^2; apply sub_lt_self; positivity
lemma out_mem (g : ℝ → ℝ) (p : Euclid 3) (z : Model) : out g p z ∈ unitBox 3 := fun i => flip_mem _ _ (sig_mem _)
lemma bracket_pos (g : ℝ → ℝ) {z : Model} (hz : z ∈ region g) : 0 < bracket g z := div_pos (sub_pos.mpr hz) (by positivity)
lemma bracket_into (g : ℝ → ℝ) (p x : Euclid 3) :
    bracket g (into g p x) = Real.exp (logit (flipCoord p 2 (x 2)) - logit (flipCoord p 1 (x 1))) := by
  unfold bracket into; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [sub_sub_cancel, mul_div_cancel_left₀ _ (by positivity)]
lemma out_into (g : ℝ → ℝ) (p : Euclid 3) {x : Euclid 3} (hx : x ∈ unitBox 3) : out g p (into g p x) = x := by
  apply PiLp.ext; intro i
  have h (j : Fin 3) := sig_logit (flip_mem p j (hx j))
  unfold out; rw [bracket_into, Real.log_exp]
  fin_cases i <;> simp [into, h, flip_inv, sub_add_cancel, add_sub_cancel]
lemma into_out (g : ℝ → ℝ) (p : Euclid 3) {z : Model} (hz : z ∈ region g) : into g p (out g p z) = z := by
  have h (j : Fin 3) : logit (flipCoord p j ((out g p z) j)) = ![z.1 0 + z.1 1,z.1 1,z.1 1 + Real.log (bracket g z)] j := by
    change logit (flipCoord p j (flipCoord p j (Real.sigmoid _))) = _; rw [flip_inv,logit_sig]
  unfold into
  simp only [h,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,add_sub_cancel_right]
  apply Prod.ext
  · apply PiLp.ext; intro i; fin_cases i <;> rfl
  · change g (z.1 0) + z.1 1 ^ 2 - (1 + z.1 1 ^ 2) *
      Real.exp (z.1 1 + Real.log (bracket g z) - z.1 1) = z.2
    rw [add_sub_cancel_left, Real.exp_log (bracket_pos g hz)]
    unfold bracket
    have hh : 1 + z.1 1 ^ 2 ≠ 0 := by positivity
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hh]
    ring
lemma into_cd (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (p : Euclid 3) : ContDiffOn ℝ ∞ (into g p) (unitBox 3) := by
  have hu (i : Fin 3) : ContDiffOn ℝ ∞ (fun x : Euclid 3 => logit (flipCoord p i (x i))) (unitBox 3) :=
    logit_cd.comp (((flip_cd p i).comp (coord_cd i)).contDiffOn) (fun x hx => flip_mem p i (hx i))
  let a := fun x : Euclid 3 => logit (flipCoord p 0 (x 0)) - logit (flipCoord p 1 (x 1))
  let b := fun x : Euclid 3 => logit (flipCoord p 1 (x 1))
  have ha : ContDiffOn ℝ ∞ a (unitBox 3) := (hu 0).sub (hu 1)
  have hb : ContDiffOn ℝ ∞ b (unitBox 3) := hu 1
  have h1 : ContDiffOn ℝ ∞ (fun x => (!₂[a x,b x] : Euclid 2)) (unitBox 3) := by
    apply cd_euclid; intro i; fin_cases i <;> first | exact ha | exact hb
  exact h1.prodMk (((hg.comp_contDiffOn ha).add (hb.pow 2)).sub ((contDiffOn_const.add (hb.pow 2)).mul (((hu 2).sub hb).exp)))
lemma region_open (g : ℝ → ℝ) (hg : Continuous g) : IsOpen (region g) := by
  apply isOpen_lt continuous_snd
  exact (hg.comp ((coord_cd 0).continuous.comp continuous_fst)).add (((coord_cd 1).continuous.comp continuous_fst).pow 2)
lemma out_cd (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (p : Euclid 3) : ContDiffOn ℝ ∞ (out g p) (region g) := by
  have ha : ContDiff ℝ ∞ (fun z : Model => z.1 0) := (coord_cd 0).comp contDiff_fst
  have hb : ContDiff ℝ ∞ (fun z : Model => z.1 1) := (coord_cd 1).comp contDiff_fst
  have hv : ContDiff ℝ ∞ (bracket g) := (((hg.comp ha).add (hb.pow 2)).sub contDiff_snd).div
      (contDiff_const.add (hb.pow 2)) (fun z => by change 1+(z.1 1)^2 ≠ 0; positivity)
  have hl : ContDiffOn ℝ ∞ (fun z => Real.log (bracket g z)) (region g) := hv.contDiffOn.log (fun _ hz => (bracket_pos g hz).ne')
  apply cd_euclid
  intro i
  apply ((flip_cd p i).comp (contDiff_sigmoid.of_le le_top)).comp_contDiffOn
  fin_cases i
  · exact (ha.add hb).contDiffOn
  · exact hb.contDiffOn
  · exact hb.contDiffOn.add hl

abbrev chartBox : Set Model := (unitBox 2).prod (Ioo (0:ℝ) 1)
noncomputable def boxCenter : Model := (!₂[1/2,1/2],1/2)
lemma box_bounded {z : Model} (hz : z ∈ chartBox) : ‖z-boxCenter‖ < 3 := by
  rw [Prod.norm_def, max_lt_iff]
  have h0 := hz.1 (0 : Fin 2)
  have h1 := hz.1 (1 : Fin 2)
  have h2 := hz.2
  have hb (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : (x-1/2)^2 < 1 := by
    have h : 0 < (1-(x-1/2))*(1+(x-1/2)) := mul_pos (by linarith [hx.2]) (by linarith [hx.1])
    nlinarith
  constructor
  · have h : ‖(z-boxCenter).1‖^2 = (z.1 0-1/2)^2+(z.1 1-1/2)^2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
    by_contra! hn
    nlinarith [hb _ h0,hb _ h1]
  · change ‖z.2-1/2‖ < 3
    rw [Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [h2.1],by linarith [h2.2]⟩
lemma center_mem : boxCenter ∈ chartBox := by
  constructor
  · intro i; fin_cases i <;> change (1/2:ℝ) ∈ Ioo 0 1 <;> norm_num
  · change (1/2:ℝ) ∈ Ioo 0 1; norm_num
def levels (f : Euclid 3 → ℝ) (t : ℝ) : Set (Euclid 3) := {x | x ∈ unitBox 3 ∧ f x = t}
def normalized (f : Euclid 3 → ℝ) : Set BoxChart :=
  {e | e.source ⊆ unitBox 3 ∧ (e.target = chartBox ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target) ∧
    ∀ z ∈ e.source, ∀ w ∈ e.source, ((e z).2 = (e w).2 ↔ f z = f w)}
noncomputable def smoothPartial {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {s : Set X} {t : Set Y}
    {f : X → Y} {g : Y → X} (hf : MapsTo f s t) (hg : MapsTo g t s)
    (hgf : LeftInvOn g f s) (hfg : LeftInvOn f g t) (hs : IsOpen s) (ht : IsOpen t)
    (cf : ContDiffOn ℝ ∞ f s) (cg : ContDiffOn ℝ ∞ g t) : OpenPartialHomeomorph X Y where
  toFun := f
  invFun := g
  source := s
  target := t
  map_source' := hf
  map_target' := hg
  left_inv' := hgf
  right_inv' := hfg
  open_source := hs
  open_target := ht
  continuousOn_toFun := cf.continuousOn
  continuousOn_invFun := cg.continuousOn
lemma covering_of_partial (F : BoxChart) (hs : F.source = unitBox 3)
    (cf : ContDiffOn ℝ ∞ F F.source) (cg : ContDiffOn ℝ ∞ F.symm F.target) :
    ∀ x ∈ unitBox 3, ∃ e ∈ normalized (fun x => (F x).2), x ∈ e.source := by
  intro x hx
  have hxs : x ∈ F.source := hs ▸ hx
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp F.open_target (F x) (F.map_source hxs)
  let r := ε/3
  have hr : 0 < r := by dsimp [r]; positivity
  let N : Model → Model := fun w => r⁻¹ • (w - F x) + boxCenter
  let R : Model → Model := fun w => F x + r • (w-boxCenter)
  have cn : ContDiff ℝ ∞ N := by unfold N; fun_prop
  have cr : ContDiff ℝ ∞ R := by unfold R; fun_prop
  have rN (w : Model) : R (N w) = w := by
    dsimp [R,N]; rw [add_sub_cancel_right,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]; abel
  have nR (w : Model) : N (R w) = w := by
    dsimp [R,N]; rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hr.ne',one_smul,sub_add_cancel]
  have hR : MapsTo R chartBox F.target := by
    intro z hz
    apply hball
    rw [Metric.mem_ball,dist_eq_norm]
    dsimp [R]
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    have h := mul_lt_mul_of_pos_left (box_bounded hz) hr
    change (ε/3) * ‖z-boxCenter‖ < ε
    dsimp [r] at h
    linarith
  let S := F.source ∩ (fun y => N (F y)) ⁻¹' chartBox
  have hS : IsOpen S := (cn.continuous.comp_continuousOn F.continuousOn).isOpen_inter_preimage F.open_source ((unit_open 2).prod isOpen_Ioo)
  have hxf : x ∈ S := ⟨hxs,by change N (F x) ∈ chartBox; simpa [N] using center_mem⟩
  have hM : MapsTo (fun y => F.symm (R y)) chartBox S := by
    intro y hy
    exact ⟨F.map_target (hR hy),by change N (F (F.symm (R y))) ∈ chartBox; rwa [F.right_inv (hR hy),nR]⟩
  let e : BoxChart := smoothPartial (f := fun y => N (F y)) (g := fun y => F.symm (R y))
    (fun _ hy => hy.2) hM (by intro y hy; dsimp; rw [rN,F.left_inv hy.1])
    (by intro y hy; dsimp; rw [F.right_inv (hR hy),nR]) hS ((unit_open 2).prod isOpen_Ioo)
    ((cn.comp_contDiffOn cf).mono inter_subset_left) (cg.comp cr.contDiffOn hR)
  refine ⟨e,⟨fun y hy => hs ▸ hy.1,⟨rfl, (cn.comp_contDiffOn cf).mono inter_subset_left, cg.comp cr.contDiffOn hR⟩,?_⟩,hxf⟩
  intro z _ w _
  change r⁻¹ * ((F z).2 - (F x).2) + 1/2 = r⁻¹ * ((F w).2 - (F x).2) + 1/2 ↔ _
  rw [add_left_inj, mul_left_cancel_iff_of_pos (inv_pos.mpr hr), sub_left_inj]
lemma normalized_atlas {f : Euclid 3 → ℝ}
    (hc : ∀ x ∈ unitBox 3, ∃ e ∈ normalized f, x ∈ e.source) : IsFoliationAtlas (normalized f) := by
  refine ⟨fun x => ⟨hc x, ?_⟩, fun e he => he.2.1, ?_⟩
  · rintro ⟨e,he,hx⟩; exact he.1 hx
  · intro e he g hg z hz
    refine ⟨e.source ∩ g.source, e.open_source.inter g.open_source, hz, Subset.rfl, ?_⟩
    intro x hx y hy
    exact (he.2.2 x hx.1 y hy.1).trans (hg.2.2 x hx.2 y hy.2).symm
lemma leaf_mem_level {f : Euclid 3 → ℝ} {x : Euclid 3} (hx : x ∈ unitBox 3) : leaf (normalized f) x ⊆ levels f (f x) := by
  have h (a b : Euclid 3) (h : Relation.EqvGen (SamePlaque (normalized f)) a b) :
      (a ∈ unitBox 3 ↔ b ∈ unitBox 3) ∧ f a = f b := by
    induction h with
    | rel a b h =>
      obtain ⟨e,he,ha,hb,hh⟩ := h
      exact ⟨iff_of_true (he.1 ha) (he.1 hb),(he.2.2 a ha b hb).mp hh⟩
    | refl a => exact ⟨Iff.rfl,rfl⟩
    | symm a b _ ih => exact ⟨ih.1.symm,ih.2.symm⟩
    | trans a b c _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1,ih₁.2.trans ih₂.2⟩
  intro y hy
  exact ⟨(h x y hy).1.mp hx,(h x y hy).2.symm⟩
lemma leaf_level {f : Euclid 3 → ℝ} {x : Euclid 3} (hx : x ∈ unitBox 3)
    (hc : ∀ x ∈ unitBox 3, ∃ e ∈ normalized f, x ∈ e.source)
    (hcon : PreconnectedSpace ↥(levels f (f x))) : leaf (normalized f) x = levels f (f x) := by
  apply Subset.antisymm (leaf_mem_level hx)
  let S := levels f (f x)
  let T : Set S := Subtype.val ⁻¹' leaf (normalized f) x
  have ht : IsClopen T := by
    have hb : ∀ z : S, ∃ V : Set S, IsOpen V ∧ z ∈ V ∧ ∀ w ∈ V, (w ∈ T ↔ z ∈ T) := by
      intro z
      obtain ⟨e,he,hze⟩ := hc z z.2.1
      refine ⟨Subtype.val ⁻¹' e.source,e.open_source.preimage continuous_subtype_val,hze,?_⟩
      intro w hw
      have heq : SamePlaque (normalized f) z w := ⟨e,he,hze,hw,(he.2.2 z hze w hw).mpr (z.2.2.trans w.2.2.symm)⟩
      constructor
      · intro h; exact Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ heq))
      · intro h; exact Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.rel _ _ heq)
    constructor
    · apply isOpen_compl_iff.mp
      rw [isOpen_iff_forall_mem_open]
      intro z hz
      obtain ⟨V,ho,hv,hm⟩ := hb z
      exact ⟨V,fun w hw h => hz ((hm w hw).mp h),ho,hv⟩
    · rw [isOpen_iff_forall_mem_open]
      intro z hz
      obtain ⟨V,ho,hv,hm⟩ := hb z
      exact ⟨V,fun w hw => (hm w hw).mpr hz,ho,hv⟩
  have hT : T = univ := ht.eq_univ ⟨⟨x,hx,rfl⟩,Relation.EqvGen.refl _⟩
  intro y hy
  change (⟨y,hy⟩ : S) ∈ T
  rw [hT]; trivial
lemma leaf_top_eq {f : Euclid 3 → ℝ} {x : Euclid 3} (hx : x ∈ unitBox 3)
    (hc : ∀ x ∈ unitBox 3, ∃ e ∈ normalized f, x ∈ e.source) :
    leafTopology (normalized f) x = (inferInstance : TopologicalSpace ↥(leaf (normalized f) x)) := by
  let L := leaf (normalized f) x
  apply Eq.symm
  apply le_antisymm
  · unfold leafTopology
    apply le_generateFrom
    rintro s ⟨e,he,t,U,hU,rfl⟩
    let V : Set (Euclid 3) := e.source ∩ (fun y => (e y).1) ⁻¹' U
    have hoV : IsOpen V := (continuous_fst.comp_continuousOn e.continuousOn).isOpen_inter_preimage e.open_source hU
    by_cases hex : ∃ y : L, y.val ∈ e.source ∧ (e y.val).2 = t
    · obtain ⟨y,hye,hy⟩ := hex
      have heq : {z : L | z.val ∈ e.source ∧ (e z.val).2 = t ∧ (e z.val).1 ∈ U} = Subtype.val ⁻¹' V := by
        ext z
        constructor
        · rintro ⟨hz,_,hzU⟩; exact ⟨hz,hzU⟩
        · rintro ⟨hz,hzU⟩
          have hh := (leaf_mem_level hx z.2).2.trans (leaf_mem_level hx y.2).2.symm
          exact ⟨hz,((he.2.2 z hz y hye).mpr hh).trans hy,hzU⟩
      rw [heq]; exact hoV.preimage continuous_subtype_val
    · have heq : {z : L | z.val ∈ e.source ∧ (e z.val).2 = t ∧ (e z.val).1 ∈ U} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr (fun z hz => hex ⟨z,hz.1,hz.2.1⟩)
      rw [heq]; exact isOpen_empty
  · intro s hs
    obtain ⟨O,hO,rfl⟩ := isOpen_induced_iff.mp hs
    letI : TopologicalSpace ↥L := leafTopology (normalized f) x
    change IsOpen (Subtype.val ⁻¹' O : Set L)
    apply isOpen_iff_forall_mem_open.mpr
    intro z hz
    obtain ⟨e,he,hze⟩ := hc z (leaf_mem_level hx z.2).1
    let t := (e z.val).2
    have htar := e.map_source hze
    rw [he.2.1.1] at htar
    have ht : t ∈ Ioo (0:ℝ) 1 := htar.2
    let F : Euclid 2 → Euclid 3 := fun w => e.symm (w,t)
    have CF : ContinuousOn F (unitBox 2) := e.continuousOn_symm.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun w hw => by rw [he.2.1.1]; exact ⟨hw,ht⟩)
    let U := unitBox 2 ∩ F ⁻¹' O
    have hU : IsOpen U := CF.isOpen_inter_preimage (unit_open 2) hO
    refine ⟨{y : L | y.val ∈ e.source ∧ (e y.val).2 = t ∧ (e y.val).1 ∈ U}, ?_, ?_, ?_⟩
    · intro y hy
      rcases hy with ⟨hy,hy',_,hyo⟩
      change e.symm ((e y.val).1,t) ∈ O at hyo
      rwa [← hy', Prod.eta, e.left_inv hy] at hyo
    · exact TopologicalSpace.GenerateOpen.basic _ ⟨e,he,t,U,hU,rfl⟩
    · refine ⟨hze,rfl,htar.1,?_⟩
      change z.val ∈ O at hz
      change e.symm ((e z.val).1,t) ∈ O
      simpa only [t,Prod.eta,e.left_inv hze] using hz

lemma shift_tendsto (a : ℝ) : Tendsto (fun b : ℝ => a+b) atBot atBot ∧ Tendsto (fun b : ℝ => a+b) atTop atTop := by
  constructor
  · apply tendsto_atBot.mpr; intro b; filter_upwards [eventually_le_atBot (b-a)] with x hx; linarith
  · apply tendsto_atTop.mpr; intro b; filter_upwards [eventually_ge_atTop (b-a)] with x hx; linarith
lemma euclid_limit {α : Type*} {l : Filter α} {f : α → Euclid 3} {p : Euclid 3}
    (h : ∀ i, Tendsto (fun y => f y i) l (𝓝 (p i))) : Tendsto f l (𝓝 p) := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  exact e.symm.continuous.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr h)
lemma close_levels {g : ℝ → ℝ} {p q : Euclid 3}
    (hpq : ∀ i, (p i = 0 ∧ q i = 1) ∨ (p i = 1 ∧ q i = 0))
    (F : BoxChart) (hs : F.source = unitBox 3) (ht : F.target = region g)
    (hInv : ∀ z ∈ F.target, F.symm z = out g p z)
    {t a : ℝ} (ha : g a = t+1) : p ∈ closure (levels (fun x => (F x).2) t) ∧ q ∈ closure (levels (fun x => (F x).2) t) := by
  let z : ℝ → Model := fun b => (!₂[a,b],t)
  let u : ℝ → Euclid 3 := fun b => out g p (z b)
  have hzt (b : ℝ) : z b ∈ F.target := by rw [ht]; change t < g a + b^2; rw [ha]; linarith [sq_nonneg b]
  have hu (b : ℝ) : u b ∈ levels (fun x => (F x).2) t := by
    rw [show u b = F.symm (z b) from (hInv (z b) (hzt b)).symm]
    exact ⟨hs ▸ F.map_target (hzt b),congrArg Prod.snd (F.right_inv (hzt b))⟩
  let v := fun (b : ℝ) (i : Fin 3) => ![a+b,b,b] i
  have hv (b : ℝ) (i : Fin 3) : u b i = flipCoord p i (Real.sigmoid (v b i)) := by
    have hbr : bracket g (z b) = 1 := by
      change (g a + b^2 - t)/(1+b^2) = 1
      rw [ha,show t+1+b^2-t = 1+b^2 by ring,div_self (by positivity)]
    change flipCoord p i (Real.sigmoid (![a+b,b,b+Real.log (bracket g (z b))] i)) = _
    simp [hbr,v]
  have hb (i : Fin 3) : Tendsto (v · i) atBot atBot ∧ Tendsto (v · i) atTop atTop := by
    fin_cases i
    · exact shift_tendsto a
    · exact ⟨tendsto_id,tendsto_id⟩
    · exact ⟨tendsto_id,tendsto_id⟩
  have hp : Tendsto u atBot (𝓝 p) := by
    apply euclid_limit; intro i
    have ht : Tendsto (fun y => Real.sigmoid (v y i)) atBot (𝓝 0) := Real.tendsto_sigmoid_atBot.comp (hb i).1
    simp only [hv]
    rcases hpq i with ⟨hp,hq⟩ | ⟨hp,hq⟩
    · simpa [flipCoord,hp] using ht
    · simpa [flipCoord,hp] using (tendsto_const_nhds (x := (1 : ℝ))).sub ht
  have hq : Tendsto u atTop (𝓝 q) := by
    apply euclid_limit; intro i
    have ht : Tendsto (fun y => Real.sigmoid (v y i)) atTop (𝓝 1) := Real.tendsto_sigmoid_atTop.comp (hb i).2
    simp only [hv]
    rcases hpq i with ⟨hp,hq⟩ | ⟨hp,hq⟩
    · simpa [flipCoord,hp,hq] using ht
    · simpa [flipCoord,hp,hq] using (tendsto_const_nhds (x := (1 : ℝ))).sub ht
  exact ⟨mem_closure_of_tendsto hp (Eventually.of_forall hu),mem_closure_of_tendsto hq (Eventually.of_forall hu)⟩
noncomputable def levelSlice {g : ℝ → ℝ} (F : BoxChart) (hs : F.source = unitBox 3)
    (ht : F.target = region g) (t : ℝ) : ↥(levels (fun x => (F x).2) t) ≃ₜ ↥(slice g t) := by
  let S : Set Model := {z | z ∈ region g ∧ z.2 = t}
  have hm : F '' levels (fun x => (F x).2) t = S := by
    ext y; constructor
    · rintro ⟨x,hx,rfl⟩; exact ⟨ht ▸ F.map_source (hs ▸ hx.1),hx.2⟩
    · intro hy
      have h : y ∈ F.target := ht ▸ hy.1
      exact ⟨F.symm y,⟨hs ▸ F.map_target h,(congrArg Prod.snd (F.right_inv h)).trans hy.2⟩,F.right_inv h⟩
  refine (F.homeomorphOfImageSubsetSource (fun _ hx => hs ▸ hx.1) hm).trans ?_
  exact { toFun := fun z => ⟨(z.val.1 0,z.val.1 1), by have hz := z.2.1; rw [← z.2.2]; exact hz⟩
          invFun := fun w => ⟨(!₂[w.val.1,w.val.2],t),⟨w.2,rfl⟩⟩
          left_inv := fun z => Subtype.ext (Prod.ext (by apply PiLp.ext; intro i; fin_cases i <;> rfl) z.2.2.symm)
          right_inv := fun w => rfl
          continuous_toFun := by
            apply Continuous.subtype_mk
            exact (((coord_cd 0).continuous.comp continuous_fst).prodMk ((coord_cd 1).continuous.comp continuous_fst)).comp continuous_subtype_val
          continuous_invFun := by
            apply Continuous.subtype_mk
            apply (Continuous.prodMk ?_ continuous_const)
            apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
            apply continuous_pi
            intro i
            fin_cases i
            · exact continuous_fst.comp continuous_subtype_val
            · exact continuous_snd.comp continuous_subtype_val }
end OMA.S_mo_443752

open OMA.S_mo_443752 in
theorem OMA.solution : type_of% @OMA.S_mo_443752.main := by
  intro p q hp hq hd
  let F : BoxChart := smoothPartial (f := into wave p) (g := out wave p)
    (fun x _ => into_mem wave p x) (fun z _ => out_mem wave p z)
    (fun _ => out_into wave p) (fun _ => into_out wave p)
    (unit_open 3) (region_open wave wave_smooth.continuous) (into_cd wave wave_smooth p) (out_cd wave wave_smooth p)
  let f : Euclid 3 → ℝ := fun x => (F x).2
  have hc : ∀ x ∈ unitBox 3, ∃ e ∈ normalized f, x ∈ e.source := covering_of_partial F rfl
    (into_cd wave wave_smooth p) (out_cd wave wave_smooth p)
  refine ⟨normalized f,normalized_atlas hc,?_⟩
  intro x hx
  obtain ⟨h⟩ := slice_annulus (f x)
  let H := (levelSlice (g := wave) F rfl rfl (f x)).trans h
  have hC : PreconnectedSpace ↥(levels f (f x)) := (H.connectedSpace_iff.mpr annulus_conn).toPreconnectedSpace
  have hL := leaf_level hx hc hC
  obtain ⟨a,ha⟩ := wave_surj (f x)
  have hEnds := close_levels (corner hp hq hd) F rfl rfl (fun _ _ => rfl) ha
  refine ⟨?_, ?_⟩
  · rw [leaf_top_eq hx hc]
    exact ⟨(Homeomorph.setCongr hL).trans H⟩
  · rw [hL]
    exact hEnds