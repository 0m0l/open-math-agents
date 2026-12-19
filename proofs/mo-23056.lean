import OMAStatements.S_mo_23056

open Set MeasureTheory OMA.S_mo_23056
open scoped Pointwise ENNReal

namespace LinkageArea

def verticalSegment (d : ℝ) : Set Plane := ({0} : Set ℝ) ×ˢ Icc (-d) d

def verticalExpand (K : Set Plane) (d : ℝ) : Set Plane := K + verticalSegment d

def horizontalSegment (d : ℝ) : Set Plane := Icc (-d) d ×ˢ ({0} : Set ℝ)

def horizontalExpand (K : Set Plane) (d : ℝ) : Set Plane := K + horizontalSegment d

def rectangleExpand (K : Set Plane) (d : ℝ) : Set Plane := verticalExpand (horizontalExpand K d) d

def fibre (K : Set Plane) (x : ℝ) : Set ℝ := Prod.mk x ⁻¹' K

theorem isCompact_verticalExpand {K : Set Plane} (hK : IsCompact K) (d : ℝ) :
    IsCompact (verticalExpand K d) :=
  hK.add (isCompact_singleton.prod isCompact_Icc)

theorem convex_verticalExpand {K : Set Plane} (hK : Convex ℝ K) (d : ℝ) :
    Convex ℝ (verticalExpand K d) :=
  hK.add ((convex_singleton 0).prod (convex_Icc _ _))

private theorem compact_fibre {K : Set Plane} (hK : IsCompact K) (x : ℝ) :
    IsCompact (fibre K x) := by
  have heq : fibre K x = Prod.snd '' (K ∩ (Prod.fst ⁻¹' {x})) := by
    ext y
    constructor
    · intro hy
      exact ⟨(x,y), ⟨hy,rfl⟩, rfl⟩
    · rintro ⟨⟨u,v⟩, ⟨hm, hx⟩, rfl⟩
      have hu : u = x := hx
      subst u
      exact hm
  rw [heq]
  exact (hK.inter_right (isClosed_singleton.preimage continuous_fst)).image continuous_snd

private theorem convex_fibre {K : Set Plane} (hK : Convex ℝ K) (x : ℝ) :
    Convex ℝ (fibre K x) := by
  intro y hy z hz a b ha hb hab
  have hp := hK (show (x,y) ∈ K from hy) (show (x,z) ∈ K from hz) ha hb hab
  have hax : a*x+b*x=x := by rw [← add_mul, hab, one_mul]
  have he : a • (x,y) + b • (x,z) = (x, a • y + b • z) := by
    ext <;> simp [hax, smul_eq_mul]
  rw [he] at hp
  exact hp

private theorem fibre_verticalExpand (K : Set Plane) (d x : ℝ) :
    fibre (verticalExpand K d) x = fibre K x + Icc (-d) d := by
  ext y
  constructor
  · intro hy
    change (x,y) ∈ K + verticalSegment d at hy
    obtain ⟨⟨u,v⟩, hu, ⟨r,s⟩, hs, hxy⟩ := Set.mem_add.mp hy
    have hr : r = 0 := hs.1
    subst r
    have hux : u=x := by simpa using congrArg Prod.fst hxy
    have hvy : v+s=y := congrArg Prod.snd hxy
    subst u
    exact Set.mem_add.mpr ⟨v,hu,s,hs.2,hvy⟩
  · intro hy
    obtain ⟨v,hv,s,hs,rfl⟩ := Set.mem_add.mp hy
    change (x,v+s) ∈ K + verticalSegment d
    exact Set.mem_add.mpr ⟨(x,v),hv,(0,s),⟨rfl,hs⟩,by simp⟩

private theorem interval_add_symmetric {a b d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d) :
    Icc a b + Icc (-d) d = Icc (a-d) (b+d) := by
  ext y
  constructor
  · rintro hy
    obtain ⟨u,hu,v,hv,rfl⟩ := Set.mem_add.mp hy
    exact ⟨by linarith [hu.1, hv.1], by linarith [hu.2, hv.2]⟩
  · intro hy
    have hc : Convex ℝ (Icc a b + Icc (-d) d) := (convex_Icc _ _).add (convex_Icc _ _)
    have hl : a-d ∈ Icc a b + Icc (-d) d :=
      Set.mem_add.mpr ⟨a,⟨le_rfl,hab⟩,-d,⟨le_rfl,by linarith⟩,by ring⟩
    have hh : b+d ∈ Icc a b + Icc (-d) d :=
      Set.mem_add.mpr ⟨b,⟨hab,le_rfl⟩,d,⟨by linarith,le_rfl⟩,rfl⟩
    exact hc.ordConnected.out hl hh hy

private theorem volume_fibre_expand {K : Set Plane} (hK : IsCompact K) (hV : Convex ℝ K)
    {d : ℝ} (hd : 0 ≤ d) (x : ℝ) :
    volume (fibre (verticalExpand K d) x) = volume (fibre K x) +
      (Prod.fst '' K).indicator (fun _ => ENNReal.ofReal (2*d)) x := by
  classical
  rw [fibre_verticalExpand]
  by_cases hx : x ∈ Prod.fst '' K
  · obtain ⟨⟨u,v⟩,hu,rfl⟩ := hx
    have hf : (fibre K u).Nonempty := ⟨v,hu⟩
    obtain ⟨a,ha⟩ := (compact_fibre hK u).exists_isLeast hf
    obtain ⟨b,hb⟩ := (compact_fibre hK u).exists_isGreatest hf
    have hab : a ≤ b := ha.2 hb.1
    have hI : fibre K u = Icc a b := by
      ext y
      exact ⟨fun hy => ⟨ha.2 hy,hb.2 hy⟩, fun hy => (convex_fibre hV u).ordConnected.out ha.1 hb.1 hy⟩
    have hs : u ∈ Prod.fst '' K := ⟨(u,v),hu,rfl⟩
    rw [hI, indicator_of_mem hs, interval_add_symmetric hab hd, Real.volume_Icc,
      Real.volume_Icc, ← ENNReal.ofReal_add (sub_nonneg.mpr hab) (by positivity)]
    congr 1
    ring
  · have he : fibre K x = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro y hy
      exact hx ⟨(x,y),hy,rfl⟩
    simp [he, hx]

theorem volume_verticalExpand {K : Set Plane} (hK : IsCompact K) (hV : Convex ℝ K)
    {d : ℝ} (hd : 0 ≤ d) :
    volume (verticalExpand K d) = volume K + ENNReal.ofReal (2*d) * volume (Prod.fst '' K) := by
  have hp : MeasurableSet (Prod.fst '' K) := (hK.image continuous_fst).measurableSet
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply (isCompact_verticalExpand hK d).measurableSet,
    Measure.prod_apply hK.measurableSet]
  change (∫⁻ x, volume (fibre (verticalExpand K d) x)) =
    (∫⁻ x, volume (fibre K x)) + ENNReal.ofReal (2*d) * volume (Prod.fst '' K)
  simp_rw [volume_fibre_expand hK hV hd]
  rw [lintegral_add_right _ (measurable_const.indicator hp), lintegral_indicator_const hp]

theorem isCompact_horizontalExpand {K : Set Plane} (hK : IsCompact K) (d : ℝ) :
    IsCompact (horizontalExpand K d) :=
  hK.add (isCompact_Icc.prod isCompact_singleton)

theorem convex_horizontalExpand {K : Set Plane} (hK : Convex ℝ K) (d : ℝ) :
    Convex ℝ (horizontalExpand K d) :=
  hK.add ((convex_Icc _ _).prod (convex_singleton 0))

private theorem horizontalExpand_eq_swap (K : Set Plane) (d : ℝ) :
    horizontalExpand K d = Prod.swap '' verticalExpand (Prod.swap '' K) d := by
  ext p
  constructor
  · intro hp
    obtain ⟨u,hu,v,hv,rfl⟩ := Set.mem_add.mp hp
    exact ⟨u.swap+v.swap, Set.mem_add.mpr ⟨u.swap,⟨u,hu,rfl⟩,v.swap,⟨hv.2,hv.1⟩,rfl⟩,
      by cases u; cases v; rfl⟩
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨_,⟨u,hu,rfl⟩,v,hv,rfl⟩ := Set.mem_add.mp hq
    exact Set.mem_add.mpr ⟨u,hu,v.swap,⟨hv.2,hv.1⟩,by cases u; cases v; rfl⟩

private theorem volume_swap {K : Set Plane} (hK : MeasurableSet K) :
    volume (Prod.swap '' K) = volume K := by
  have he : Prod.swap '' K = Prod.swap ⁻¹' K := by
    ext p
    constructor
    · rintro ⟨u,hu,rfl⟩
      simpa using hu
    · intro hp
      exact ⟨p.swap,hp,by simp⟩
  rw [he, ← Measure.map_apply measurable_swap hK, Measure.volume_eq_prod ℝ ℝ, Measure.prod_swap]

theorem volume_horizontalExpand {K : Set Plane} (hK : IsCompact K) (hV : Convex ℝ K)
    {d : ℝ} (hd : 0 ≤ d) :
    volume (horizontalExpand K d) = volume K + ENNReal.ofReal (2*d) * volume (Prod.snd '' K) := by
  have hc : IsCompact (Prod.swap '' K) := hK.image continuous_swap
  have hv : Convex ℝ (Prod.swap '' K) := hV.linear_image (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap
  rw [horizontalExpand_eq_swap, volume_swap (isCompact_verticalExpand hc d).measurableSet,
    volume_verticalExpand hc hv hd, volume_swap hK.measurableSet, Set.image_image]
  rfl

theorem mem_rectangleExpand {K : Set Plane} {d : ℝ} {u p : Plane} (hu : u ∈ K) (h : dist p u ≤ d) :
    p ∈ rectangleExpand K d := by
  have hxy : dist p.1 u.1 ≤ d ∧ dist p.2 u.2 ≤ d := by
    simpa only [Prod.dist_eq, max_le_iff] using h
  have h₁ : p.1 - u.1 ∈ Icc (-d) d := abs_le.mp (by simpa only [Real.dist_eq] using hxy.1)
  have h₂ : p.2 - u.2 ∈ Icc (-d) d := abs_le.mp (by simpa only [Real.dist_eq] using hxy.2)
  have hmid : (p.1,u.2) ∈ horizontalExpand K d :=
    Set.mem_add.mpr ⟨u,hu,(p.1-u.1,0),⟨h₁,rfl⟩,by ext <;> simp⟩
  exact Set.mem_add.mpr ⟨(p.1,u.2),hmid,(0,p.2-u.2),⟨rfl,h₂⟩,by ext <;> simp⟩

theorem volume_rectangleExpand_le {K : Set Plane} (hK : IsCompact K) (hV : Convex ℝ K)
    {R d : ℝ} (hR : 0 ≤ R) (hd : 0 ≤ d) (hb : K ⊆ Icc (-R) R ×ˢ Icc (-R) R) :
    volume (rectangleExpand K d) ≤ volume K + ENNReal.ofReal (8*R*d + 4*d^2) := by
  have hp : Prod.snd '' K ⊆ Icc (-R) R := by
    rintro y ⟨p,hp,rfl⟩
    exact (hb hp).2
  have hq : Prod.fst '' horizontalExpand K d ⊆ Icc (-(R+d)) (R+d) := by
    rintro x ⟨p,hp,rfl⟩
    obtain ⟨u,hu,v,hv,rfl⟩ := Set.mem_add.mp hp
    have h₁ : u.1 ∈ Icc (-R) R := (hb hu).1
    have h₂ : v.1 ∈ Icc (-d) d := hv.1
    exact ⟨by change -(R+d) ≤ u.1+v.1; linarith [h₁.1,h₂.1],
      by change u.1+v.1 ≤ R+d; linarith [h₁.2,h₂.2]⟩
  have ha : volume (Prod.snd '' K) ≤ ENNReal.ofReal (2*R) := by
    calc
      _ ≤ volume (Icc (-R) R) := measure_mono hp
      _ = _ := by rw [Real.volume_Icc]; congr 1; ring
  have hc : volume (Prod.fst '' horizontalExpand K d) ≤ ENNReal.ofReal (2*(R+d)) := by
    calc
      _ ≤ volume (Icc (-(R+d)) (R+d)) := measure_mono hq
      _ = _ := by rw [Real.volume_Icc]; congr 1; ring
  rw [rectangleExpand, volume_verticalExpand (isCompact_horizontalExpand hK d)
    (convex_horizontalExpand hV d) hd, volume_horizontalExpand hK hV hd]
  calc
    _ ≤ volume K + ENNReal.ofReal (2*d) * ENNReal.ofReal (2*R) +
        ENNReal.ofReal (2*d) * ENNReal.ofReal (2*(R+d)) := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), add_assoc,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 2
      ring

def square (R : ℝ) : Set Plane := Icc (-R) R ×ˢ Icc (-R) R

theorem isCompact_vertexHull {ι : Type*} [Finite ι] (p : ι → Plane) :
    IsCompact (vertexHull p) := (Set.finite_range p).isCompact_convexHull ℝ

theorem hullArea_le {ι : Type*} [Finite ι] {p q : ι → Plane} {R d : ℝ}
    (hR : 0 ≤ R) (hd : 0 ≤ d) (hp : ∀ i, p i ∈ square R) (hpq : ∀ i, dist (q i) (p i) ≤ d) :
    hullArea q ≤ hullArea p + (8*R*d + 4*d^2) := by
  have hbox : vertexHull p ⊆ square R := by
    apply convexHull_min
    · rintro _ ⟨i,rfl⟩
      exact hp i
    · exact (convex_Icc _ _).prod (convex_Icc _ _)
  have hconv : Convex ℝ (vertexHull p) := convex_convexHull ℝ _
  have hi : vertexHull q ⊆ rectangleExpand (vertexHull p) d := by
    apply convexHull_min
    · rintro _ ⟨i,rfl⟩
      exact mem_rectangleExpand (subset_convexHull ℝ _ (mem_range_self i)) (hpq i)
    · exact convex_verticalExpand (convex_horizontalExpand hconv d) d
  have hv := (measure_mono hi).trans (volume_rectangleExpand_le (isCompact_vertexHull p) hconv hR hd hbox)
  have hfin : volume (vertexHull p) ≠ ∞ := (isCompact_vertexHull p).measure_ne_top
  have hv' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩) hv
  rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 8*R*d + 4*d^2)] at hv'
  exact hv'

theorem hullArea_dist_le {ι : Type*} [Finite ι] {p q : ι → Plane} {R d : ℝ}
    (hR : 0 ≤ R) (hd : 0 ≤ d) (hp : ∀ i, p i ∈ square R) (hq : ∀ i, q i ∈ square R)
    (hpq : ∀ i, dist (q i) (p i) ≤ d) :
    dist (hullArea q) (hullArea p) ≤ 8*R*d + 4*d^2 := by
  have h₁ := hullArea_le hR hd hp hpq
  have h₂ := hullArea_le hR hd hq (fun i => by rw [dist_comm]; exact hpq i)
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

theorem continuousOn_hullArea_inSquare {ι : Type*} [Fintype ι] {R : ℝ} (hR : 0 ≤ R) :
    ContinuousOn (hullArea : (ι → Plane) → ℝ) {p | ∀ i, p i ∈ square R} := by
  intro p hp
  refine Metric.continuousWithinAt_iff.2 fun ε hε => ?_
  let C := 8*R+5
  have hC : 0 < C := by dsimp [C]; positivity
  let δ := min 1 (ε/C)
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε hC)
  refine ⟨δ, hδ, fun q hq hdist => ?_⟩
  let d := dist q p
  have hd : 0 ≤ d := dist_nonneg
  have hd1 : d ≤ 1 := hdist.le.trans (min_le_left _ _)
  have hsmall : d < ε/C := hdist.trans_le (min_le_right _ _)
  have hdε := (lt_div_iff₀ hC).mp hsmall
  have hgeom := hullArea_dist_le hR hd hp hq (fun i => dist_le_pi_dist q p i)
  have hsq : d^2 ≤ d := by nlinarith [mul_nonneg hd (sub_nonneg.mpr hd1)]
  apply hgeom.trans_lt
  dsimp [C] at hdε
  nlinarith

theorem squaredLength_direction (l θ : ℝ) : squaredLength (direction l θ) = l^2 := by
  change (l * Real.cos θ)^2 + (l * Real.sin θ)^2 = l^2
  calc
    _ = l^2 * (Real.sin θ^2 + Real.cos θ^2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

theorem dist_direction_le {l : ℝ} (hl : 0 ≤ l) (θ φ : ℝ) :
    dist (direction l θ) (direction l φ) ≤ l * |θ-φ| := by
  rw [Prod.dist_eq, max_le_iff]
  constructor
  · simp only [direction, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le _ _) hl
  · simp only [direction, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) hl

theorem direction_exists {l : ℝ} (hl : 0 ≤ l) {u : Plane} (hu : squaredLength u = l^2) :
    ∃ θ ∈ Icc (-Real.pi) Real.pi, direction l θ = u := by
  by_cases h : l = 0
  · subst l
    have h₁ : u.1=0 := by
      have h' : u.1^2 = 0 := by dsimp [squaredLength] at hu; nlinarith [sq_nonneg u.2,sq_nonneg u.1]
      exact (mul_eq_zero.mp (by simpa [pow_two] using h')).elim id id
    have h₂ : u.2=0 := by
      have h' : u.2^2 = 0 := by dsimp [squaredLength] at hu; nlinarith [sq_nonneg u.2,sq_nonneg u.1]
      exact (mul_eq_zero.mp (by simpa [pow_two] using h')).elim id id
    exact ⟨0,⟨by linarith [Real.pi_pos],Real.pi_pos.le⟩,by ext <;> simp [direction,h₁,h₂]⟩
  · let z : ℂ := ⟨u.1,u.2⟩
    have hs : ‖z‖^2=l^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simpa only [squaredLength, z, pow_two] using hu
    have hn : ‖z‖=l := by
      have hm : (‖z‖-l)*(‖z‖+l)=0 := by nlinarith
      have hl' : 0 < l := lt_of_le_of_ne hl (Ne.symm h)
      have he := (mul_eq_zero.mp hm).resolve_right (by positivity)
      linarith
    have hz : z ≠ 0 := by intro hz; rw [hz,norm_zero] at hn; exact h hn.symm
    refine ⟨z.arg,⟨(Complex.neg_pi_lt_arg z).le,Complex.arg_le_pi z⟩,?_⟩
    apply Prod.ext
    · change l*Real.cos z.arg = u.1
      rw [Complex.cos_arg hz,hn]
      change l*(u.1/l)=u.1
      field_simp
    · change l*Real.sin z.arg = u.2
      rw [Complex.sin_arg,hn]
      change l*(u.2/l)=u.2
      field_simp

private theorem angleStep_pos {m : ℕ} (hm : 0 < m) : 0 < angleStep m := by
  unfold angleStep
  positivity

theorem gridAngle_approx {m : ℕ} (hm : 0 < m) {θ : ℝ} (hθ : θ ∈ Icc (-Real.pi) Real.pi) :
    ∃ k : Fin (m+1), |θ-gridAngle m k| ≤ angleStep m := by
  have hp := angleStep_pos hm
  let t := (θ+Real.pi)/angleStep m
  have hnum : 0 ≤ θ+Real.pi := by linarith [hθ.1]
  have ht : 0 ≤ t := div_nonneg hnum hp.le
  have hstep : (m : ℝ) * angleStep m = 2*Real.pi := by
    unfold angleStep
    field_simp
  have htm : t ≤ m := (div_le_iff₀ hp).2 (by rw [hstep]; linarith [hθ.2])
  let k : Fin (m+1) := ⟨⌊t⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le htm)⟩
  have hlo : (k.val : ℝ) ≤ t := Nat.floor_le ht
  have hhi : t < (k.val : ℝ)+1 := Nat.lt_floor_add_one t
  have h₁ := (le_div_iff₀ hp).1 hlo
  have h₂ := (div_lt_iff₀ hp).1 hhi
  refine ⟨k,abs_le.mpr ⟨?_,?_⟩⟩ <;> unfold gridAngle
  · linarith
  · linarith

theorem gridDirection_approx {m : ℕ} (hm : 0 < m) {l : ℝ} (hl : 0 ≤ l) {u : Plane}
    (hu : squaredLength u = l^2) :
    ∃ k : Fin (m+1), dist (direction l (gridAngle m k)) u ≤ l * angleStep m := by
  obtain ⟨θ,hθ,rfl⟩ := direction_exists hl hu
  obtain ⟨k,hk⟩ := gridAngle_approx hm hθ
  have he : |gridAngle m k-θ| = |θ-gridAngle m k| := abs_sub_comm _ _
  exact ⟨k, (dist_direction_le hl _ _).trans (mul_le_mul_of_nonneg_left (he ▸ hk) hl)⟩

theorem place_isLayout {n : ℕ} (tree : RootedTree n) {length : Fin (n+1) → ℝ}
    {edge : Fin (n+1) → Plane} (he : ∀ i, squaredLength (edge i) = (length i)^2) :
    IsLayout tree length (place tree edge) := by
  refine ⟨by rw [place]; simp, ?_⟩
  intro i hi
  have hplace : place tree edge i = place tree edge (tree.parent i) + edge i := by
    rw [place]; simp [hi]
  rw [hplace, add_sub_cancel_left]
  exact he i

theorem layout_vertex_dist_le {n : ℕ} (tree : RootedTree n) {p q : Fin (n+1) → Plane}
    {e : ℝ} (he : 0 ≤ e) (h0 : p 0 = q 0)
    (heach : ∀ i, i ≠ 0 → dist (p i - p (tree.parent i)) (q i - q (tree.parent i)) ≤ e)
    (i : Fin (n+1)) : dist (p i) (q i) ≤ (i.val : ℝ) * e := by
  have hall (j : ℕ) : ∀ i : Fin (n+1), i.val = j → dist (p i) (q i) ≤ (j : ℝ) * e := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro i hij
      by_cases hi : i = 0
      · subst i
        simp only [h0, dist_self]
        positivity
      · let k := tree.parent i
        have hk : k.val < j := by rw [← hij]; exact tree.parent_lt hi
        have he' : (k.val : ℝ) + 1 ≤ j := by
          exact_mod_cast Nat.succ_le_of_lt hk
        have hpar := ih k.val hk k rfl
        rw [dist_eq_norm] at hpar ⊢
        have hx := heach i hi
        rw [dist_eq_norm] at hx
        have hsplit : p i - q i = (p i - p k) - (q i - q k) + (p k - q k) := by abel
        calc
          _ = ‖(p i - p k) - (q i - q k) + (p k - q k)‖ := by rw [hsplit]
          _ ≤ ‖(p i - p k) - (q i - q k)‖ + ‖p k - q k‖ := norm_add_le _ _
          _ ≤ e + (k.val : ℝ) * e := add_le_add hx hpar
          _ = ((k.val : ℝ)+1) * e := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right he' he
  exact hall i.val i rfl

private theorem norm_le_of_squaredLength {u : Plane} {l : ℝ} (hl : 0 ≤ l)
    (h : squaredLength u = l^2) : ‖u‖ ≤ l := by
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  unfold squaredLength at h
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg u.2]) hl,
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg u.1]) hl⟩

theorem layout_inSquare {n : ℕ} {tree : RootedTree n} {length : Fin (n+1) → ℝ}
    {L : ℝ} (hL : 0 ≤ L) (hl : ∀ i, 0 ≤ length i ∧ length i ≤ L)
    {p : Fin (n+1) → Plane} (hp : IsLayout tree length p) (i : Fin (n+1)) :
    p i ∈ square ((n : ℝ)*L) := by
  have hdist : ‖p i‖ ≤ (i.val : ℝ)*L := by
    have h := layout_vertex_dist_le tree (p := p) (q := fun _ => 0) hL hp.1
      (fun j hj => by
        simpa [dist_eq_norm] using (norm_le_of_squaredLength (hl j).1 (hp.2 j hj)).trans (hl j).2) i
    simpa [dist_eq_norm] using h
  have hi : (i.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hv := hdist.trans (mul_le_mul_of_nonneg_right hi hL)
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hv
  exact ⟨abs_le.mp hv.1,abs_le.mp hv.2⟩

theorem gridLayout_isLayout {n : ℕ} (tree : RootedTree n) (length : Fin (n+1) → ℝ)
    (m : ℕ) (k : Fin (n+1) → Fin (m+1)) : IsLayout tree length (gridLayout tree length m k) :=
  place_isLayout tree (fun _ => squaredLength_direction _ _)

theorem gridLayout_approx {n m : ℕ} (tree : RootedTree n) {length : Fin (n+1) → ℝ}
    {L : ℝ} (hL : 0 ≤ L) (hl : ∀ i, 0 ≤ length i ∧ length i ≤ L) (hm : 0 < m)
    {p : Fin (n+1) → Plane} (hp : IsLayout tree length p) :
    ∃ k : Fin (n+1) → Fin (m+1), ∀ i,
      dist (gridLayout tree length m k i) (p i) ≤ (n : ℝ)*L*angleStep m := by
  classical
  let e (i : Fin (n+1)) := if i=0 then direction (length i) 0 else p i - p (tree.parent i)
  have he (i : Fin (n+1)) : squaredLength (e i) = (length i)^2 := by
    by_cases h : i=0
    · simp [e,h,squaredLength_direction]
    · simpa [e,h] using hp.2 i h
  choose k hk using fun i => gridDirection_approx hm (hl i).1 (he i)
  refine ⟨k,fun i => ?_⟩
  let q := gridLayout tree length m k
  have hq0 : q 0 = 0 := (gridLayout_isLayout tree length m k).1
  have hs : 0 ≤ angleStep m := (angleStep_pos hm).le
  have hE (j : Fin (n+1)) (hj : j≠0) :
      dist (q j - q (tree.parent j)) (p j - p (tree.parent j)) ≤ L*angleStep m := by
    have hqj : q j = q (tree.parent j) + direction (length j) (gridAngle m (k j)) := by
      change place tree _ j = _
      rw [place]
      simp [hj,q,gridLayout]
    rw [hqj,add_sub_cancel_left]
    exact (by simpa [e,hj] using hk j : dist (direction (length j) (gridAngle m (k j)))
          (p j - p (tree.parent j)) ≤ length j * angleStep m).trans
      (mul_le_mul_of_nonneg_right (hl j).2 hs)
  have hv := layout_vertex_dist_le tree (mul_nonneg hL hs) (hq0.trans hp.1.symm) hE i
  have hi : (i.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hbound := mul_le_mul_of_nonneg_right hi (mul_nonneg hL hs)
  simpa only [mul_assoc] using hv.trans hbound

theorem bestGrid_guarantee {n m : ℕ} (tree : RootedTree n) {length : Fin (n+1) → ℝ}
    {L : ℝ} (hL : 0 ≤ L) (hl : ∀ i, 0 ≤ length i ∧ length i ≤ L) (hm : 0 < m) :
    let R := (n : ℝ)*L
    let d := R*angleStep m
    ∃ k : Fin (n+1) → Fin (m+1),
      IsLayout tree length (gridLayout tree length m k) ∧
      ∀ p : Fin (n+1) → Plane, IsLayout tree length p →
        hullArea p ≤ hullArea (gridLayout tree length m k) + (8*R*d + 4*d^2) := by
  classical
  dsimp only
  obtain ⟨k,_,hbest⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (n+1) → Fin (m+1)))
    (fun g => hullArea (gridLayout tree length m g)) Finset.univ_nonempty
  refine ⟨k,gridLayout_isLayout tree length m k,?_⟩
  intro p hp
  obtain ⟨g,hg⟩ := gridLayout_approx tree hL hl hm hp
  have hQ := gridLayout_isLayout tree length m g
  have hG := hullArea_le (mul_nonneg (Nat.cast_nonneg _) hL)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hL) (angleStep_pos hm).le)
    (layout_inSquare hL hl hQ) (fun i => by rw [dist_comm]; exact hg i)
  exact hG.trans (add_le_add_left (hbest g (Finset.mem_univ _)) _)

private theorem isClosed_layoutSet {n : ℕ} (tree : RootedTree n) (length : Fin (n+1) → ℝ) :
    IsClosed {p | IsLayout tree length p} := by
  let Q (i : Fin (n+1)) : Set (Fin (n+1) → Plane) :=
    {p | squaredLength (p i - p (tree.parent i)) = (length i)^2}
  have he : {p | IsLayout tree length p} = ({p : Fin (n+1) → Plane | p 0 = 0} ∩
      ⋂ i : Fin (n+1), ⋂ _ : i ≠ 0, Q i) := by
    ext p
    simp [Q,IsLayout]
  rw [he]
  refine (isClosed_eq (continuous_apply 0) continuous_const).inter (isClosed_iInter fun i =>
    isClosed_iInter fun _ => ?_)
  apply isClosed_eq _ continuous_const
  unfold squaredLength
  fun_prop

theorem exists_areaMaximum {n : ℕ} (tree : RootedTree n) {length : Fin (n+1) → ℝ}
    {L : ℝ} (hL : 0 ≤ L) (hl : ∀ i, 0 ≤ length i ∧ length i ≤ L) :
    ∃ p : Fin (n+1) → Plane, IsLayout tree length p ∧
      ∀ q : Fin (n+1) → Plane, IsLayout tree length q → hullArea q ≤ hullArea p := by
  let B : Set (Fin (n+1) → Plane) := {p | ∀ i, p i ∈ square ((n : ℝ)*L)}
  have hc : IsCompact B := by
    have he : B = univ.pi (fun _ : Fin (n+1) => square ((n : ℝ)*L)) := by ext; simp [B]
    rw [he]
    exact isCompact_univ_pi fun _ => isCompact_Icc.prod isCompact_Icc
  have hsub : {p | IsLayout tree length p} ⊆ B := fun p hp => layout_inSquare hL hl hp
  have hcompact := hc.of_isClosed_subset (isClosed_layoutSet tree length) hsub
  have hp0 : {p | IsLayout tree length p}.Nonempty :=
    ⟨gridLayout tree length 1 (fun _ => 0), gridLayout_isLayout tree length 1 (fun _ => 0)⟩
  have hcont := (continuousOn_hullArea_inSquare (ι := Fin (n+1)) (mul_nonneg (Nat.cast_nonneg _) hL)).mono hsub
  obtain ⟨p,hp,hmax⟩ := hcompact.exists_isMaxOn hp0 hcont
  exact ⟨p,hp,fun _ hq => hmax hq⟩

private theorem gridError_eventually_small {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ 8*R*(R*angleStep m) + 4*(R*angleStep m)^2 < ε := by
  let C := 8*R+5
  have hC : 0 < C := by dsimp [C]; positivity
  let δ := min 1 (ε/C)
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε hC)
  obtain ⟨m,hm⟩ := exists_nat_gt (max 1 (2*Real.pi*R/δ))
  have hm' : (0 : ℝ) < m := zero_lt_one.trans (lt_of_le_of_lt (le_max_left _ _) hm)
  have hmNat : 0 < m := by exact_mod_cast hm'
  let d := R*angleStep m
  have hd : 0 ≤ d := mul_nonneg hR (angleStep_pos hmNat).le
  have hsmall : d < δ := by
    have h := (div_lt_iff₀ hδ).1 ((le_max_right 1 _).trans_lt hm)
    dsimp [d,angleStep]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hm').2
    linarith
  have hd1 : d ≤ 1 := hsmall.le.trans (min_le_left _ _)
  have hdε := (lt_div_iff₀ hC).1 (hsmall.trans_le (min_le_right _ _))
  have hsq : d^2 ≤ d := by nlinarith [mul_nonneg hd (sub_nonneg.mpr hd1)]
  refine ⟨m,hmNat,?_⟩
  change 8*R*d + 4*d^2 < ε
  dsimp [C] at hdε
  nlinarith

/-- Exact characterization by all the finite grids of the given tree. -/
theorem areaMaximum_iff_grid {n : ℕ} (tree : RootedTree n) {length : Fin (n+1) → ℝ}
    {L : ℝ} (hL : 0 ≤ L) (hl : ∀ i, 0 ≤ length i ∧ length i ≤ L)
    {p : Fin (n+1) → Plane} :
    (∀ q : Fin (n+1) → Plane, IsLayout tree length q → hullArea q ≤ hullArea p) ↔
    (∀ m : ℕ, 0 < m → ∀ k : Fin (n+1) → Fin (m+1), hullArea (gridLayout tree length m k) ≤ hullArea p) := by
  constructor
  · intro hm m _ k
    exact hm _ (gridLayout_isLayout tree length m k)
  · intro hg q hq
    by_contra! h
    obtain ⟨m,hm,hε⟩ := gridError_eventually_small (R := (n : ℝ)*L)
      (ε := hullArea q-hullArea p) (mul_nonneg (Nat.cast_nonneg _) hL) (sub_pos.mpr h)
    obtain ⟨k,_,hbest⟩ := bestGrid_guarantee tree hL hl hm
    linarith [hbest q hq, hg m hm k]

end LinkageArea

theorem OMA.solution : type_of% @OMA.S_mo_23056.main := by
  intro n tree length L hL hl
  exact ⟨LinkageArea.exists_areaMaximum tree hL hl,
    fun _ hm => LinkageArea.bestGrid_guarantee tree hL hl hm,
    fun _ _ => LinkageArea.areaMaximum_iff_grid tree hL hl⟩
