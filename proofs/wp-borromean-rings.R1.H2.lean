import OMAReductions.R_wp_borromean_rings_R1

namespace OMA.R_wp_borromean_rings_R1

open OMA.S_wp_borromean_rings Set

/-!
We work in the Euclidean coordinates of the parent. The ambient moves
in the small open set U preserve containment in a finite union of lines.
Near each new mark we compress in a direction close to the outward
normal, using a different direction at each mark. This flattens the
curve enough for radial expansion while keeping its germ straight.
-/

namespace Thread
noncomputable section

open Filter Topology Metric
open scoped RealInnerProductSpace

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev I := unitInterval
abbrev H := E ≃ₜ E

def PathTo (D : Set E) (F : H) : Prop :=
  ∃ J : I → H, Continuous (fun z : I × E => J z.1 z.2) ∧
    Continuous (fun z : I × E => (J z.1).symm z.2) ∧
    (∀ x, J 0 x = x) ∧ (∀ t x, x ∉ D → J t x = x) ∧ J 1 = F

lemma PathTo.id (D : Set E) : PathTo D (Homeomorph.refl E) :=
  ⟨fun _ => Homeomorph.refl E, continuous_snd, continuous_snd, fun _ => rfl,
    fun _ _ _ => rfl, rfl⟩

lemma PathTo.trans {D : Set E} {F G : H} (p : PathTo D F) (q : PathTo D G) :
    PathTo D (F.trans G) := by
  obtain ⟨J, a, b, c, d, rfl⟩ := p
  obtain ⟨K, f, g, i, j, rfl⟩ := q
  refine ⟨fun t => (J t).trans (K t), f.comp (continuous_fst.prodMk a),
    b.comp (continuous_fst.prodMk g), ?_, ?_, rfl⟩
  · intro x
    simp only [Homeomorph.trans_apply, c, i]
  · intro t x hx
    simp only [Homeomorph.trans_apply, d t x hx, j t x hx]

lemma PathTo.off {D : Set E} {F : H} (p : PathTo D F) (x : E) (hx : x ∉ D) :
    F x = x := by
  obtain ⟨J, _, _, _, d, rfl⟩ := p
  exact d 1 x hx

lemma stays {S : Set E} {F : H} (h : ∀ x, x ∉ S → F x = x) {x : E} (hx : x ∈ S) :
    F x ∈ S := by
  by_contra hbad
  have he : F x = x := F.injective (h _ hbad)
  exact hbad (he.symm ▸ hx)

-- Obtain joint inverse continuity from compact support.
lemma makePath (D : Set E) (p : E) (r : ℝ) (f : I → E → E)
    (cf : Continuous (fun z : I × E => f z.1 z.2))
    (h0 : ∀ x, f 0 x = x) (hf : ∀ t x, x ∉ D → f t x = x)
    (hb : D ⊆ ball p r) (bij : ∀ t, Function.Bijective (f t)) :
    ∃ J : I → H, Continuous (fun z : I × E => J z.1 z.2) ∧
      Continuous (fun z : I × E => (J z.1).symm z.2) ∧
      (∀ t x, J t x = f t x) := by
  let g := fun t => Equiv.ofBijective (f t) (bij t)
  let m : I × E → I × E := fun z => (z.1, f z.1 z.2)
  have cm : Continuous m := continuous_fst.prodMk cf
  have cl : IsClosedMap m := by
    intro s hs
    let T : Set (I × E) := univ ×ˢ closedBall p r
    have hT : IsCompact T := isCompact_univ.prod (isCompact_closedBall _ _)
    have ho (z : I × E) (hz : z ∉ interior T) : m z = z := by
      by_cases he : z.2 ∈ D
      · exfalso
        apply hz
        have hsub : (univ : Set I) ×ˢ ball p r ⊆ T :=
          fun _ hz => ⟨hz.1,ball_subset_closedBall hz.2⟩
        exact interior_maximal hsub (isOpen_univ.prod isOpen_ball) ⟨mem_univ _,hb he⟩
      exact Prod.ext rfl (hf _ _ he)
    have eq : m '' s = m '' (s ∩ T) ∪ (s \ interior T) := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        by_cases h : y ∈ T
        · exact Or.inl ⟨y, ⟨hy, h⟩, rfl⟩
        have hn : y ∉ interior T := fun hh => h (interior_subset hh)
        rw [ho y hn]
        exact Or.inr ⟨hy, hn⟩
      · rintro (⟨y, hy, rfl⟩ | ⟨hz, hn⟩)
        · exact ⟨y, hy.1, rfl⟩
        · exact ⟨z, hz, ho z hn⟩
    rw [eq]
    exact ((hT.inter_left hs).image cm).isClosed.union (hs.sdiff isOpen_interior)
  let u : I × E → I × E := fun z => (z.1, (g z.1).symm z.2)
  have cu : Continuous u := by
    apply continuous_iff_isClosed.mpr
    intro s hs
    have eq : u ⁻¹' s = m '' s := by
      ext z
      constructor
      · intro hz
        exact ⟨u z, hz, Prod.ext rfl ((g z.1).apply_symm_apply z.2)⟩
      · rintro ⟨y, hy, rfl⟩
        have hu : u (m y) = y := Prod.ext rfl ((g y.1).symm_apply_apply y.2)
        rwa [mem_preimage, hu]
    rw [eq]
    exact cl _ hs
  exact ⟨fun t => ⟨g t, cf.comp (continuous_const.prodMk continuous_id),
    (continuous_snd.comp cu).comp (continuous_const.prodMk continuous_id)⟩,
    cf, continuous_snd.comp cu, fun _ _ => rfl⟩

-- In each parallel line the displacement has one-sided slope below one.
-- The intermediate value theorem on that line gives surjectivity.
lemma drift (D : Set E) (p : E) (r : ℝ) (hb : D ⊆ ball p r)
    (v : E) (φ : E → ℝ) (cf : Continuous φ) (hz : ∀ x, x ∉ D → φ x = 0)
    (M : ℝ) (hm : ∀ x, |φ x| ≤ M)
    (inc : ∀ x y : E, ∀ k : ℝ, 0 < k → x = y + k • v → φ x - φ y < k) :
    ∃ J : I → H, Continuous (fun z : I × E => J z.1 z.2) ∧
      Continuous (fun z : I × E => (J z.1).symm z.2) ∧
      (∀ t x, J t x = x - (t.val * φ x) • v) := by
  let f : I → E → E := fun t x => x - (t.val * φ x) • v
  apply makePath D p r f (by unfold f; fun_prop) (by simp [f])
    (by intro t x h; simp [f, hz x h]) hb
  intro t
  have ht := t.property
  have aux (x y : E) (h : f t x = f t y) :
      t.val * φ x ≤ t.val * φ y := by
    by_contra! hn
    have he : x = y + (t.val * φ x - t.val * φ y) • v := by
      unfold f at h
      rw [sub_smul]
      calc x = x - (t.val * φ x) • v + (t.val * φ x) • v := by abel
           _ = _ := by rw [h]; abel
    have hh := inc x y _ (sub_pos.mpr hn) he
    rcases le_total (φ x) (φ y) with hle|hle
    · exact (not_le.mpr hn) (mul_le_mul_of_nonneg_left hle ht.1)
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hle)]
  constructor
  · intro x y h
    have he := le_antisymm (aux _ _ h) (aux _ _ h.symm)
    unfold f at h
    rw [he] at h
    exact sub_left_injective h
  · intro y
    let u : ℝ → ℝ := fun k => k - t.val * φ (y + k • v)
    have cu : Continuous u := by unfold u; fun_prop
    have b (k : ℝ) : |t.val * φ (y + k • v)| ≤ M := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hm _)
    have hM : 0 ≤ M := (abs_nonneg _).trans (hm y)
    obtain ⟨k, _, hk⟩ := intermediate_value_Icc (neg_le_self hM) cu.continuousOn
      (show (0 : ℝ) ∈ Icc (u (-M)) (u M) from
        ⟨sub_nonpos.mpr (abs_le.mp (b _)).1, sub_nonneg.mpr (abs_le.mp (b _)).2⟩)
    refine ⟨y + k • v, ?_⟩
    unfold u at hk
    unfold f
    rw [← sub_eq_zero.mp hk, add_sub_cancel_right]


def e : ℝ := ((10 : ℝ)^30)⁻¹
def ρ : ℝ := 1 - 10*e
def β : ℝ := ρ + e/2
def u : ℝ := ρ + e/100
def R : ℝ := 21*e/20
def W : ℝ := 12*e/5

lemma ep : 0 < e := by norm_num [e]
lemma rp : e < R := by norm_num [e, R]
lemma wp : R < W := by norm_num [e, R, W]
lemma bp : 0 < β := by norm_num [e, β, ρ]
lemma up : u < β := by norm_num [e, β, u, ρ]
lemma b1 : β < 1 := by norm_num [e, β, ρ]

-- Specify the inverse isotopy. Its scale is nondecreasing in radius
-- and is constant on the entire closed child ball.
lemma radial (c : E) (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ J : I → H, Continuous (fun z : I × E => J z.1 z.2) ∧
      Continuous (fun z : I × E => (J z.1).symm z.2) ∧
      (∀ x, J 0 x = x) ∧ (∀ t x, R ≤ ‖x-c‖ → J t x = x) ∧
      (∀ t x, ∃ k : ℝ, 0 < k ∧ x - c = k • (J t x - c)) ∧
      (∀ y : E, ‖y-c‖ ≤ e → (J 1).symm y = c + a • (y-c)) := by
  let L : I → ℝ → ℝ := fun t r =>
    1 - t.val * (1-a) * max 0 (min 1 ((R-r)/(R-e)))
  have pos (t : I) (s : ℝ) : 0 < L t s := by
    have h : t.val * (1-a) ≤ 1-a :=
      mul_le_of_le_one_left (sub_nonneg.mpr ha') t.property.2
    have hk : 0 ≤ t.val * (1-a) := mul_nonneg t.property.1 (sub_nonneg.mpr ha')
    have h' : max 0 (min 1 ((R-s)/(R-e))) ≤ 1 :=
      max_le zero_le_one (min_le_left _ _)
    exact sub_pos.mpr ((mul_le_of_le_one_right hk h').trans_lt (by linarith))
  have mono (t : I) : Monotone (L t) := by
    intro x y h
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (min_le_min le_rfl
        (div_le_div_of_nonneg_right (sub_le_sub_left h _) (sub_nonneg.mpr rp.le))))
      (mul_nonneg t.property.1 (sub_nonneg.mpr ha'))) _
  have off (t : I) (s : ℝ) (hs : R ≤ s) : L t s = 1 := by
    have h : min 1 ((R-s)/(R-e)) ≤ 0 := min_le_of_right_le
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (sub_nonneg.mpr rp.le))
    simp [L, max_eq_left h]
  let f : I → E → E := fun t x => c + L t ‖x-c‖ • (x-c)
  have fix (t : I) (x : E) (hx : x ∉ ball c R) : f t x = x := by
    rw [mem_ball, dist_eq_norm, not_lt] at hx
    simp [f, off t _ hx]
  have bij (t : I) : Function.Bijective (f t) := by
    have strict {x y : E} (h : ‖x-c‖ < ‖y-c‖) : ‖f t x - c‖ < ‖f t y - c‖ := by
      simp only [f, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (pos t _)]
      exact (mul_lt_mul_of_pos_left h (pos t _)).trans_le
        (mul_le_mul_of_nonneg_right (mono t h.le) (norm_nonneg _))
    constructor
    · intro x y h
      have he : ‖x-c‖ = ‖y-c‖ := by
        rcases lt_trichotomy ‖x-c‖ ‖y-c‖ with hl | he | hl
        · simpa [h] using strict hl
        · exact he
        · simpa [h] using strict hl
      unfold f at h
      rw [he] at h
      exact sub_left_injective (smul_right_injective E (pos t _).ne' (add_left_cancel h))
    · intro x
      let g : ℝ → ℝ := fun k => L t ‖k • (x-c)‖ * k
      have cg : Continuous g := by unfold g L; fun_prop
      have hv : 0 ≤ (L t 0)⁻¹ := (inv_pos.mpr (pos t 0)).le
      have hh : 1 ≤ g (L t 0)⁻¹ := by
        unfold g
        rw [← div_eq_mul_inv, le_div_iff₀ (pos t 0), one_mul]
        exact mono t (norm_nonneg _)
      obtain ⟨k, _, hk⟩ := intermediate_value_Icc hv cg.continuousOn
        (show (1 : ℝ) ∈ Icc (g 0) (g (L t 0)⁻¹) from ⟨by simp [g], hh⟩)
      refine ⟨c + k • (x-c), ?_⟩
      unfold f
      unfold g at hk
      rw [add_sub_cancel_left, smul_smul, hk, one_smul, add_sub_cancel]
  obtain ⟨K, ck, dk, he⟩ := makePath (ball c R) c R f (by unfold f L; fun_prop)
    (by simp [f, L]) fix Subset.rfl bij
  refine ⟨fun t => (K t).symm, dk, ck, ?_, ?_, ?_, ?_⟩
  · intro x
    apply (K 0).injective
    rw [Homeomorph.apply_symm_apply, he]
    simp [f, L]
  · intro t x hx
    apply (K t).injective
    rw [Homeomorph.apply_symm_apply, he, fix t x (by rwa [mem_ball, dist_eq_norm, not_lt])]
  · intro t x
    have hh := he t ((K t).symm x)
    rw [Homeomorph.apply_symm_apply] at hh
    refine ⟨_, pos t ‖(K t).symm x - c‖, ?_⟩
    exact sub_eq_iff_eq_add'.mpr hh
  · intro y hy
    have h : 1 ≤ (R-‖y-c‖)/(R-e) :=
      (one_le_div (sub_pos.mpr rp)).mpr (sub_le_sub_left hy _)
    change K 1 y = _
    rw [he]
    simp [f, L, min_eq_left h]


def line (p v : E) : Set E := {x | ∃ t : ℝ, x = p + t • v}

inductive Thin : Set E → Prop
  | line (p v : E) : Thin (Thread.line p v)
  | union {s t : Set E} : Thin s → Thin t → Thin (s ∪ t)
  | sub {s t : Set E} : Thin s → t ⊆ s → Thin t

-- A closed linear subspace of dimension at most two misses part of each open set.
set_option maxHeartbeats 1100000 in
lemma avoid (a b : E) {U : Set E} (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ V : Set E, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ V, ∀ r s : ℝ, δ ≤ ‖x - (r • a + s • b)‖ := by
  let L : (Fin 2 → ℝ) →ₗ[ℝ] E :=
    { toFun := fun t => t 0 • a + t 1 • b
      map_add' := by intro t u; simp only [Pi.add_apply,add_smul]; abel
      map_smul' := by
        intro r t
        change (r * t 0) • a + (r * t 1) • b = r • (t 0 • a + t 1 • b)
        rw [smul_add,smul_smul,smul_smul] }
  let P := LinearMap.range L
  have hp : P ≠ ⊤ := by
    intro he
    have hs (x : E) : ∃ t, L t = x := by
      change x ∈ P
      rw [he]
      trivial
    obtain ⟨i,hi⟩ := hs (WithLp.toLp 2 ![1,0,0])
    obtain ⟨j,hj⟩ := hs (WithLp.toLp 2 ![0,1,0])
    obtain ⟨k,hk⟩ := hs (WithLp.toLp 2 ![0,0,1])
    let det := fun x y z : E =>
      x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0) +
      x 2 * (y 0 * z 1 - y 1 * z 0)
    have t : det (L i) (L j) (L k) = 0 := by
      have ll (w : Fin 2 → ℝ) (r : Fin 3) : L w r = w 0 * a r + w 1 * b r := rfl
      unfold det
      simp only [ll]
      ring
    rw [hi,hj,hk] at t
    change 1*(1*1-0*0) - 0*(0*1-0*0) + 0*(0*0-1*0) = (0:ℝ) at t
    norm_num at t
  have hc := P.closed_of_finiteDimensional
  have ne : ∃ x ∈ U, x ∉ P := by
    by_contra! h
    apply hp
    apply top_unique
    intro y _
    obtain ⟨x,hx⟩ := hn
    have k : Continuous (fun t : ℝ => x + t • y) := by fun_prop
    have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • y ∈ U := by
      apply Eventually.filter_mono nhdsWithin_le_nhds
      exact k.continuousAt.preimage_mem_nhds (ho.mem_nhds (by simpa))
    obtain ⟨t,ht,ht'⟩ := (ev.and self_mem_nhdsWithin).exists
    have hy := P.sub_mem (h _ ht) (h _ hx)
    rw [add_sub_cancel_left] at hy
    exact (P.smul_mem_iff (show t ≠ 0 from (show 0 < t from ht').ne')).mp hy
  obtain ⟨x,hx,hp'⟩ := ne
  obtain ⟨d,hd,hd'⟩ := Metric.isOpen_iff.mp hc.isOpen_compl x hp'
  refine ⟨U ∩ ball x (d/2), ho.inter isOpen_ball,
    ⟨x,hx,mem_ball_self (half_pos hd)⟩, inter_subset_left,
    d/2, half_pos hd, ?_⟩
  intro y hy r s
  have hm : r • a + s • b ∈ P := ⟨![r,s],rfl⟩
  have hbd : d ≤ dist (r • a + s • b) x := le_of_not_gt (fun h => hd' h hm)
  have hy' := mem_ball.mp hy.2
  rw [← dist_eq_norm, dist_comm]
  linarith [dist_triangle (r • a + s • b) y x]

-- Uniform clearance for candidate directions from c. A single line
-- costs at most one plane through the origin in direction space.
lemma Thin.gap {S : Set E} (hs : Thin S) (c : E)
    {U : Set E} (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ V : Set E, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ V, ∀ x ∈ S, ∀ t : ℝ, δ ≤ ‖v - t • (x-c)‖ := by
  induction hs generalizing U with
  | line p v =>
    obtain ⟨V,o,n,i,d,h,g⟩ := avoid (p-c) v ho hn
    refine ⟨V,o,n,i,d,h,?_⟩
    rintro a ha _ ⟨b,rfl⟩ t
    rw [show p + b • v - c = (p-c) + b • v by abel, smul_add, smul_smul]
    exact g a ha _ _
  | @union s t hs ht i j =>
    obtain ⟨V,o,n,k,d,h,g⟩ := i ho hn
    obtain ⟨W,o',n',k',d',h',g'⟩ := j o n
    refine ⟨W,o',n',k'.trans k,min d d',lt_min h h',?_⟩
    rintro v hv x (hx|hx) r
    · exact min_le_of_left_le (g _ (k' hv) _ hx _)
    · exact min_le_of_right_le (g' _ hv _ hx _)
  | sub hs h i =>
    obtain ⟨V,o,n,k,d,h',g⟩ := i ho hn
    exact ⟨V,o,n,k,d,h',fun v hv x hx => g v hv x (h hx)⟩

def z (h x : E) := inner ℝ h x

lemma direction {S : Set E} (hs : Thin S) (hne : S.Nonempty) (c : E) (hc : ‖c‖ ≤ ρ) :
    ∃ (h : E) (q a : ℝ), ‖h‖ = 1 ∧ 0 < q ∧ q ≤ 2 ∧
      ‖c - q • h‖ ≤ 1/1000 ∧ 0 < a ∧ a ≤ 1 ∧
      ∀ x ∈ S, 16 * a * |z h (x-c)| ≤ ‖(x-c) - z h (x-c) • h‖ := by
  obtain ⟨V,_,⟨v,hv⟩,hv',d,hd,g⟩ := hs.gap c (U := ball c (1/1000))
    isOpen_ball ⟨c,mem_ball_self (by norm_num)⟩
  have hvn : v ≠ 0 := by
    intro h
    obtain ⟨x,hx⟩ := hne
    have hh := g v hv x hx 0
    simp [h] at hh
    linarith
  have vp := norm_pos_iff.mpr hvn
  let h := ‖v‖⁻¹ • v
  have hvh : ‖v‖ • h = v := smul_inv_smul₀ vp.ne' _
  have hvb := mem_ball.mp (hv' hv)
  rw [dist_comm, dist_eq_norm] at hvb
  have vb : ‖v‖ ≤ 2 := by
    have hx : ρ ≤ 1 := by norm_num [ρ,e]
    linarith [norm_sub_norm_le c v, abs_norm_sub_norm_le c v,
      (abs_le.mp (abs_norm_sub_norm_le c v)).1]
  refine ⟨h, ‖v‖, min 1 (d/32), ?_, vp, vb, by rw [hvh]; exact hvb.le,
    lt_min zero_lt_one (by positivity), min_le_left _ _, ?_⟩
  · unfold h
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      inv_mul_cancel₀ vp.ne']
  intro x hx
  let s := z h (x-c)
  by_cases he : s = 0
  · change 16 * _ * |s| ≤ _
    rw [he, abs_zero, mul_zero]
    exact norm_nonneg _
  have he' : s / ‖v‖ ≠ 0 := div_ne_zero he vp.ne'
  have l := mul_le_mul_of_nonneg_left (g v hv x hx (s / ‖v‖)⁻¹)
    (abs_nonneg (s / ‖v‖))
  have eqn : (s / ‖v‖) • v = s • h := by unfold h; rw [div_eq_mul_inv,mul_smul]
  rw [← Real.norm_eq_abs, ← norm_smul, smul_sub, smul_inv_smul₀ he', eqn, norm_sub_rev] at l
  change 16 * _ * |s| ≤ ‖(x-c) - s • h‖
  apply le_trans _ l
  rw [Real.norm_eq_abs, abs_div, abs_of_pos vp, div_mul_eq_mul_div,
    le_div_iff₀ vp]
  have h₁ : 16 * min 1 (d/32) * ‖v‖ ≤ d := by
    have h₂ := mul_le_mul_of_nonneg_left vb
      (show 0 ≤ min 1 (d/32) from le_min zero_le_one (by positivity))
    linarith [min_le_right (1 : ℝ) (d/32)]
  linarith only [mul_le_mul_of_nonneg_left h₁ (abs_nonneg s)]


-- A slab cutoff is built by min and max of affine functions.
-- We record just the two properties needed for the endpoint maps.
def Cuts (v : E) (φ : E → ℝ) : Prop :=
  Continuous φ ∧
  (∀ x y : E, ∀ k : ℝ, 0 < k → x = y + k • v → φ x - φ y < k) ∧
  ∀ S : Set E, Thin S → Thin ((fun x => x - φ x • v) '' S)

lemma cuts_aff {v : E} {φ : E → ℝ} (h : Continuous φ)
    (ha : ∀ p u : E, ∃ a b : ℝ, ∀ t : ℝ, φ (p + t • u) = a + t*b)
    (hb : ∀ x y : E, ∀ k : ℝ, 0 < k → x = y + k • v → φ x - φ y < k) : Cuts v φ := by
  refine ⟨h,hb,?_⟩
  intro S hs
  induction hs with
  | line p w =>
    obtain ⟨a,b,h⟩ := ha p w
    apply (Thin.line (p - a • v) (w - b • v)).sub
    rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
    refine ⟨t, ?_⟩
    dsimp only
    rw [h, add_smul, smul_sub, smul_smul]
    abel
  | union _ _ i j =>
    rw [image_union]
    exact i.union j
  | sub _ h i => exact i.sub (image_mono h)

lemma cuts_const (v : E) (r : ℝ) : Cuts v (fun _ => r) :=
  cuts_aff continuous_const (fun _ _ => ⟨r,0,by simp⟩) (by intro x y k hk _; simpa using hk)

lemma cuts_mm {v : E} {f g : E → ℝ} (a : Cuts v f) (b : Cuts v g) :
    Cuts v (fun x => min (f x) (g x)) ∧ Cuts v (fun x => max (f x) (g x)) := by
  have m (φ : E → ℝ) (h : ∀ x, φ x = f x ∨ φ x = g x) (S : Set E) (hs : Thin S) :
      Thin ((fun x => x - φ x • v) '' S) := by
    apply ((a.2.2 S hs).union (b.2.2 S hs)).sub
    rintro _ ⟨x,hx,rfl⟩
    rcases h x with hi|hi
    · exact Or.inl ⟨x,hx,by simp only [hi]⟩
    · exact Or.inr ⟨x,hx,by simp only [hi]⟩
  constructor
  · refine ⟨a.1.min b.1, ?_, m _ (fun x => min_choice _ _)⟩
    intro x y k hk he
    rcases min_choice (f y) (g y) with e|e
    · linarith [min_le_left (f x) (g x), a.2.1 _ _ k hk he]
    · linarith [min_le_right (f x) (g x), b.2.1 _ _ k hk he]
  · refine ⟨a.1.max b.1, ?_, m _ (fun x => max_choice _ _)⟩
    intro x y k hk he
    rcases max_choice (f x) (g x) with e|e
    · linarith [le_max_left (f y) (g y), a.2.1 _ _ k hk he]
    · linarith [le_max_right (f y) (g y), b.2.1 _ _ k hk he]

lemma slab (p v : E) {r : ℝ} (hr : 0 < r) (hv : ‖v‖ < r) (i : Fin 3) :
    Cuts v (fun x => 2 - |x i - p i| / r) := by
  have l := lt_of_le_of_lt (PiLp.norm_apply_le v i) hv
  rw [Real.norm_eq_abs] at l
  have h : (fun x : E => 2 - |x i - p i| / r) =
      fun x => min (2 - (x i - p i) / r) (2 + (x i - p i) / r) := by
    funext x
    rcases le_total 0 (x i - p i) with hl|hl
    · rw [abs_of_nonneg hl, min_eq_left]
      linarith [div_nonneg hl hr.le]
    · rw [abs_of_nonpos hl, neg_div, sub_neg_eq_add, min_eq_right]
      linarith [div_nonpos_of_nonpos_of_nonneg hl hr.le]
  rw [h]
  refine (cuts_mm ?_ ?_).1
  · apply cuts_aff (by fun_prop)
    · intro a b
      refine ⟨2 - (a i-p i)/r,-b i/r,?_⟩
      intro t
      simp [PiLp.add_apply, PiLp.smul_apply]
      ring
    · rintro _ y k hk rfl
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
      nlinarith [(abs_lt.mp l).1]
  · apply cuts_aff (by fun_prop)
    · intro a b
      refine ⟨2 + (a i-p i)/r,b i/r,?_⟩
      intro t
      simp [PiLp.add_apply, PiLp.smul_apply]
      ring
    · rintro _ y k hk rfl
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
      nlinarith [(abs_lt.mp l).2]

def Slide (D : Set E) (x y : E) : Prop :=
  ∃ F : H, PathTo D F ∧
    (∀ a ∉ D, ∀ᶠ w in 𝓝 a, F w = w) ∧
    (∀ᶠ a in 𝓝 x, F a = a + (y-x)) ∧
    ∀ S, Thin S → Thin (F '' S)

lemma Slide.trans {D : Set E} {x y w : E} (h : Slide D x y) (k : Slide D y w) :
    Slide D x w := by
  obtain ⟨F,p,b,f,s⟩ := h
  obtain ⟨G,q,c,g,t⟩ := k
  refine ⟨F.trans G,p.trans q,?_,?_,?_⟩
  · intro a ha
    filter_upwards [b a ha,c a ha] with y hy h'
    rw [Homeomorph.trans_apply, hy, h']
  · have ht : Tendsto F (𝓝 x) (𝓝 y) := by
      have he : F x = y := by rw [f.self_of_nhds, add_sub_cancel]
      exact he ▸ F.continuous.continuousAt (x := x)
    filter_upwards [f, ht.eventually g] with a ha hb
    rw [Homeomorph.trans_apply, hb, ha]
    abel
  · intro A a
    change Thin ((fun x => G (F x)) '' A)
    rw [← image_image]
    exact t _ (s _ a)

lemma shortSlide {D : Set E} {c : E} {r : ℝ} (hr : 0 < r) (hb : ball c (5*r) ⊆ D)
    {x y : E} (hx : ‖x-c‖ < r) (hy : ‖x-y‖ < r) : Slide D x y := by
  let v := x-y
  let f (i : Fin 3) (a : E) := 2 - |a i - c i| / r
  let φ := fun a : E => max 0 (min 1 (min (f 0 a) (min (f 1 a) (f 2 a))))
  have b : Cuts v φ := (cuts_mm (cuts_const v 0)
    (cuts_mm (cuts_const v 1) (cuts_mm (slab c v hr hy 0)
      (cuts_mm (slab c v hr hy 1) (slab c v hr hy 2)).1).1).1).2
  have one (a : E) (h : ‖a-c‖ < r) : φ a = 1 := by
    have he (i : Fin 3) : 1 ≤ f i a := by
      have hh := lt_of_le_of_lt (PiLp.norm_apply_le (a-c) i) h
      rw [Real.norm_eq_abs, PiLp.sub_apply] at hh
      unfold f
      linarith [(div_lt_one hr).mpr hh]
    unfold φ
    rw [min_eq_left (le_min (he 0) (le_min (he 1) (he 2))), max_eq_right zero_le_one]
  have off (a : E) (h : a ∉ ball c (4*r)) : φ a = 0 := by
    apply max_eq_left
    by_contra! hh
    have hs (i : Fin 3) : (a i - c i)^2 < (2*r)^2 := by
      have hk : 0 < f i a := by
        simp only [lt_min_iff] at hh
        fin_cases i
        · exact hh.2.1
        · exact hh.2.2.1
        · exact hh.2.2.2
      unfold f at hk
      have l := (div_lt_iff₀ hr).mp (show |a i - c i| / r < 2 by linarith)
      exact sq_lt_sq.mpr (by rwa [abs_of_pos (show 0 < 2*r by positivity)])
    apply h
    rw [mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) (by positivity),
      EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    nlinarith [hs 0,hs 1,hs 2]
  have lim (a : E) : |φ a| ≤ 1 := by
    rw [abs_of_nonneg (le_max_left _ _ : 0 ≤ φ a)]
    exact max_le zero_le_one (min_le_left _ _)
  obtain ⟨J,o,n,h⟩ := drift _ c _ Subset.rfl v φ b.1 off 1 lim b.2.1
  refine ⟨J 1, ⟨J,o,n,by simp [h], ?_,rfl⟩, ?_, ?_, ?_⟩
  · intro t a ha
    simp [h, off a (fun H => ha (hb (ball_subset_ball (show 4*r ≤ 5*r by linarith) H)))]
  · intro a ha
    have hh : 4*r < dist a c := lt_of_lt_of_le (by linarith : 4*r < 5*r)
      (not_lt.mp (fun hx => ha (hb (mem_ball.mpr hx))))
    filter_upwards [(isOpen_lt (continuous_const (y := 4*r))
      (continuous_id.dist (continuous_const (y := c)))).mem_nhds hh] with w hw
    simp [h,off w (fun he => (mem_ball.mp he).not_ge (le_of_lt hw))]
  · filter_upwards [isOpen_ball.mem_nhds (show x ∈ ball c r by rwa [mem_ball, dist_eq_norm])]
      with a ha
    rw [h, one _ (by simpa [mem_ball, dist_eq_norm] using ha)]
    simp [v, sub_eq_add_neg]
  · intro S hs
    have he : ⇑(J 1) = fun x => x - φ x • v := by funext a; simp [h]
    rw [he]
    exact b.2.2 S hs


lemma along {D : Set E} (ho : IsOpen D) (p : I → E) (cp : Continuous p)
    (hp : ∀ t, p t ∈ D) : Slide D (p 0) (p 1) := by
  let L := fun t => Slide D (p 0) (p t)
  have hl : IsLocallyConstant L := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp ho (p t) (hp t)
    have hr' : 0 < r/5 := by positivity
    have hb' : ball (p t) (5*(r/5)) ⊆ D := by rwa [mul_div_cancel₀ _ (by norm_num : (5:ℝ) ≠ 0)]
    filter_upwards [cp.continuousAt.preimage_mem_nhds
      (ball_mem_nhds (p t) hr')] with s hs
    have hh : ‖p s - p t‖ < r/5 := by simpa [mem_ball,dist_eq_norm] using hs
    exact propext ⟨fun h => Slide.trans h (shortSlide hr' hb' hh hh),
      fun h => Slide.trans h (shortSlide hr' hb' (by simpa using hr') (by rwa [norm_sub_rev]))⟩
  have l : L 0 := by
    refine ⟨_,PathTo.id D,by simp,?_,?_⟩
    · simp
    · intro s hs
      simpa using hs
  exact Eq.mp (hl.apply_eq_of_preconnectedSpace 0 1) l

lemma thinFinite {S : Set E} (h : S.Finite) : Thin S := by
  induction S, h using Set.Finite.induction_on with
  | empty => exact (Thin.line 0 0).sub (empty_subset _)
  | @insert x S _ _ i =>
    rw [insert_eq]
    exact ((Thin.line x 0).sub (singleton_subset_iff.mpr ⟨0, by simp⟩)).union i

-- Find an open set of waypoints. The line to any such point misses C.
lemma bend {C U : Set E} (hc : C.Finite) (ho : IsOpen U) (hn : U.Nonempty)
    (x : E) (hx : x ∉ C) :
    ∃ V : Set E, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      ∀ w ∈ V, ∀ t : ℝ, x + t • (w-x) ∉ C := by
  let T : Set E := (fun w => w + x) ⁻¹' U
  obtain ⟨a,ha⟩ := hn
  have hT : T.Nonempty := ⟨a-x, by simpa [T]⟩
  obtain ⟨V,hv,⟨v,vm⟩,vs,d,hd,g⟩ := (thinFinite hc).gap x
    (U := T) (ho.preimage (continuous_id.add continuous_const)) hT
  refine ⟨(fun w => w - x) ⁻¹' V, hv.preimage (continuous_id.sub continuous_const),
    ⟨v+x,by simpa⟩, ?_, ?_⟩
  · intro y hy
    have hh : y - x + x ∈ U := vs hy
    simpa using hh
  · intro w hw t ht
    by_cases h : t = 0
    · simp [h,hx] at ht
    have hh := g (w-x) hw _ ht t⁻¹
    rw [add_sub_cancel_left, inv_smul_smul₀ h, sub_self, norm_zero] at hh
    exact hd.not_ge hh

def U := ball (0:E) u

lemma slide {C : Set E} (hc : C.Finite) {x y : E} (hx : x ∈ U \ C) (hy : y ∈ U \ C) :
    Slide (U \ C) x y := by
  obtain ⟨V,o,n,i,g⟩ := bend hc (U := U) isOpen_ball ⟨x,hx.1⟩ x hx.2
  obtain ⟨T,_,⟨w,hw⟩,j,h⟩ := bend hc o n y hy.2
  have hw' := i (j hw)
  have op : IsOpen (U \ C) := isOpen_ball.sdiff hc.isClosed
  let p := fun t : I => x + t.val • (w-x)
  let q := fun t : I => y + (1-t.val) • (w-y)
  have aux (a : E) (ha : a ∈ U) (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
      a + s • (w-a) ∈ U := by
    rw [show a + s • (w-a) = (1-s) • a + s • w by rw [sub_smul,one_smul,smul_sub]; abel]
    exact convex_ball (0:E) u ha hw' (sub_nonneg.mpr h1) h0 (by ring)
  have l := along op p (by unfold p; fun_prop) (fun t =>
    ⟨aux _ hx.1 _ t.property.1 t.property.2, g w (j hw) _⟩)
  have r := along op q (by unfold q; fun_prop) (fun t =>
    ⟨aux _ hy.1 _ (sub_nonneg.mpr t.property.2) (sub_le_self _ t.property.1), h w hw _⟩)
  simp [p,q] at l r
  exact l.trans r


def Germ (S : Set E) (p : E) : Prop :=
  ∃ v : E, v ≠ 0 ∧ ∀ᶠ x in 𝓝 p, x ∈ S ↔ x ∈ line p v

lemma Germ.move {S : Set E} {p q : E} (h : Germ S p) (F : H)
    (ht : ∀ᶠ x in 𝓝 p, F x = x + (q-p)) : Germ (F '' S) q := by
  obtain ⟨v,hv,g⟩ := h
  have e : F p = q := by rw [ht.self_of_nhds, add_sub_cancel]
  have tend : Tendsto F.symm (𝓝 q) (𝓝 p) := by
    simpa only [ContinuousAt,← e, Homeomorph.symm_apply_apply] using
      (F.symm.continuous.continuousAt (x := q))
  refine ⟨v,hv,?_⟩
  filter_upwards [tend.eventually g,tend.eventually ht] with x hx hh
  rw [Homeomorph.apply_symm_apply] at hh
  rw [Homeomorph.image_eq_preimage_symm,mem_preimage,hx]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k, by rw [hh,hk]; abel⟩
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    calc F.symm x = F.symm x + (q-p) - (q-p) := by abel
         _ = _ := by rw [← hh,hk]; abel

lemma Germ.more {S : Set E} {p : E} (h : Germ S p) (hp : p ∈ U)
    {C : Set E} (hc : C.Finite) :
    ∃ q ∈ U \ C, Germ S q := by
  obtain ⟨v,hv,g⟩ := h
  let f := fun t : ℝ => p + t • v
  have cf : Continuous f := by unfold f; fun_prop
  have hf : Tendsto f (𝓝 0) (𝓝 p) := by simpa [f,ContinuousAt] using (cf.continuousAt (x := 0))
  let V := {x | x ∈ S ↔ x ∈ line p v}
  have ho : IsOpen ((U ∩ interior V) \ (C \ {p})) :=
    (isOpen_ball.inter isOpen_interior).sdiff ((hc.subset (show C \ {p} ⊆ C from fun _ hh => hh.1)).isClosed)
  have hm : p ∈ (U ∩ interior V) \ (C \ {p}) :=
    ⟨⟨hp,mem_interior_iff_mem_nhds.mpr g⟩,by simp⟩
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, f t ∈ (U ∩ interior V) \ (C \ {p}) :=
    by
      apply Eventually.filter_mono nhdsWithin_le_nhds
      exact hf (ho.mem_nhds hm)
  obtain ⟨t,ht,he⟩ := (ev.and self_mem_nhdsWithin).exists
  have hne : f t ≠ p := by
    intro h
    have h' : t • v = 0 := add_left_cancel (show p + t • v = p + 0 by simpa [f] using h)
    exact (smul_eq_zero.mp h').elim (show t ≠ 0 from (show 0 < t from he).ne') hv
  refine ⟨f t,⟨ht.1.1,fun a => ht.2 ⟨a,hne⟩⟩,v,hv,?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp ht.1.2] with x hx
  change x ∈ S ↔ x ∈ line p v at hx
  rw [hx]
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨k-t, by unfold f; rw [sub_smul]; abel⟩
  · rintro ⟨k,rfl⟩
    exact ⟨t+k, by unfold f; rw [add_smul]; abel⟩

def Parent := ball (0:E) 1

-- Add one germ at a time. An existing open straight subarc always
-- provides a spare point distinct from the finitely many fixed marks.
lemma place (S C : Set E) (hc : C.Finite) (hcu : C ⊆ U)
    (thin : Thin (S ∩ Parent)) (start : ∃ p ∈ U, Germ S p) :
    ∃ F : H, PathTo U F ∧ Thin ((F '' S) ∩ Parent) ∧
      (∀ c ∈ C, Germ (F '' S) c) ∧ (∃ p ∈ U, Germ (F '' S) p) := by
  induction C, hc using Set.Finite.induction_on with
  | empty =>
    refine ⟨_,PathTo.id U,?_,by simp,by simpa using start⟩
    simpa using thin
  | @insert c C h f i =>
    have hsub : C ⊆ U := (subset_insert c C).trans hcu
    obtain ⟨F,hf,g,k,x,xu,xg⟩ := i hsub
    obtain ⟨p,hp,pg⟩ := xg.more xu f
    obtain ⟨G,j,off,loc,pl⟩ := slide f hp ⟨hcu (mem_insert _ _),h⟩
    have hj : PathTo U G := by
      obtain ⟨J,a,b,d,e,rfl⟩ := j
      exact ⟨J,a,b,d,fun t y hy => e t y (fun z => hy z.1),rfl⟩
    have hP : U ⊆ Parent := ball_subset_ball (up.trans b1).le
    refine ⟨_,hf.trans hj,?_,?_⟩
    · change Thin (((fun x => G (F x)) '' S) ∩ Parent)
      rw [← image_image]
      apply (pl _ g).sub
      rintro _ ⟨⟨y,hy,rfl⟩,hz⟩
      refine ⟨y,⟨hy,?_⟩,rfl⟩
      by_contra hn
      rw [hj.off y (fun a => hn (hP a))] at hz
      contradiction
    · suffices a : ∀ y ∈ insert c C, Germ ((F.trans G) '' S) y from
        ⟨a,c,hcu (mem_insert _ _),a c (mem_insert _ _)⟩
      intro y hy
      change Germ ((fun x => G (F x)) '' S) y
      rw [← image_image]
      rcases mem_insert_iff.mp hy with rfl|hy
      · exact pg.move G loc
      apply (k y hy).move G
      simpa using off y (fun a => a.2 hy)


-- Trim the axial displacement by the distance to the support boundary.
-- Away from that boundary the final map scales the axial coordinate by a.
def cap (x : E) : ℝ := max 0 (W - ‖x‖)
def clamp (h x : E) : ℝ := max (-(cap x)) (min (cap x) (z h x))

lemma zp {h : E} (hh : ‖h‖ = 1) (x : E) (s : ℝ) :
    z h (x + s • h) = z h x + s := by
  simp [z, inner_add_right, real_inner_smul_right, hh]

lemma cap_le (x y : E) : cap x ≤ cap y + ‖x-y‖ := by
  unfold cap
  apply max_le
  · exact add_nonneg (le_max_left _ _) (norm_nonneg _)
  · linarith [norm_sub_norm_le y x, norm_sub_rev x y, le_max_right 0 (W-‖y‖)]

lemma clamp_bounds (h x : E) :
    min 0 (z h x) ≤ clamp h x ∧ clamp h x ≤ max 0 (z h x) := by
  have hc : 0 ≤ cap x := le_max_left _ _
  exact ⟨le_max_of_le_right (le_min ((min_le_left _ _).trans hc) (min_le_right _ _)),
    max_le (le_max_of_le_left (neg_nonpos.mpr hc))
      ((min_le_right _ _).trans (le_max_right _ _))⟩

lemma squeeze (c h : E) (hh : ‖h‖ = 1) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ J : I → H, Continuous (fun p : I × E => J p.1 p.2) ∧
      Continuous (fun p : I × E => (J p.1).symm p.2) ∧
      (∀ x, J 0 x = x) ∧ (∀ t x, x ∉ ball c W → J t x = x) ∧
      ∀ t x, J t x = x - (t.val * ((1-a) * clamp h (x-c))) • h := by
  let φ := fun x : E => (1-a) * clamp h (x-c)
  have off (x : E) (hx : x ∉ ball c W) : φ x = 0 := by
    rw [mem_ball,dist_eq_norm,not_lt] at hx
    have he : cap (x-c) = 0 := max_eq_left (sub_nonpos.mpr hx)
    simp [φ,clamp,he]
  have bound (x : E) : |φ x| ≤ W := by
    have hc : 0 ≤ cap (x-c) := le_max_left _ _
    have h' : |clamp h (x-c)| ≤ cap (x-c) :=
      abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hc) (min_le_left _ _)⟩
    unfold φ
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ha')]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ ha.le)).trans
      (h'.trans (max_le (by norm_num [W,e]) (sub_le_self _ (norm_nonneg _))))
  have inc (x y : E) (k : ℝ) (hk : 0 < k) (he : x = y + k • h) :
      φ x - φ y < k := by
    have e1 : x-c = (y-c) + k • h := by rw [he]; abel
    have e2 : ‖(x-c)-(y-c)‖ = k := by
      rw [e1, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hk, hh, mul_one]
    have h1 := cap_le (x-c) (y-c)
    have h2 := cap_le (y-c) (x-c)
    rw [e2] at h1
    rw [norm_sub_rev,e2] at h2
    have e3 : z h (x-c) = z h (y-c) + k := by rw [e1,zp hh]
    have h3 : clamp h (x-c) ≤ clamp h (y-c) + k := by
      unfold clamp
      rw [← max_add_add_right, ← min_add_add_right]
      exact max_le_max (by linarith) (min_le_min h1 e3.le)
    unfold φ
    rw [← mul_sub]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (show clamp h (x-c) - clamp h (y-c) ≤ k by linarith) (sub_nonneg.mpr ha'))
      (by nlinarith)
  obtain ⟨J,u,v,l⟩ := drift (ball c W) c W Subset.rfl h φ
    (by unfold φ clamp cap z; fun_prop) off W bound inc
  exact ⟨J,u,v,by simp [l],by intro t x hx; simp [l,off x hx],l⟩

lemma z_bound {h : E} (hh : ‖h‖ = 1) (x : E) : |z h x| ≤ ‖x‖ := by
  simpa [z,hh] using abs_real_inner_le_norm h x

lemma clamp_eq {h : E} (hh : ‖h‖ = 1) {x : E} (hx : ‖x‖ ≤ W/2) :
    clamp h x = z h x := by
  have hc : |z h x| ≤ cap x :=
    (z_bound hh x).trans (le_max_of_le_right (by linarith))
  rw [clamp, min_eq_right (abs_le.mp hc).2, max_eq_right (abs_le.mp hc).1]

lemma on_germ {S : Set E} {c h : E} (hh : ‖h‖ = 1) (g : Germ S c)
    {a : ℝ} (ha : 0 < a) {F : H} (he : ∀ x, F x = x - ((1-a) * clamp h (x-c)) • h) :
    Germ (F '' S) c := by
  obtain ⟨v,hv,hg⟩ := g
  let L := fun x : E => x - ((1-a)*z h x) • h
  have zl (x : E) : z h (L x) = a * z h x := by
    unfold L z
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hh]
    ring
  have inj : Function.Injective L := by
    intro x y heq
    have hz : z h x = z h y :=
      mul_left_cancel₀ ha.ne' (by rw [← zl, ← zl, heq])
    unfold L at heq
    rw [hz] at heq
    exact sub_left_injective heq
  have sm (t : ℝ) : L (t • v) = t • L v := by
    unfold L z
    rw [real_inner_smul_right,mul_left_comm,smul_sub,smul_smul]
  have eg : ∀ᶠ x in 𝓝 c, F x - c = L (x-c) := by
    filter_upwards [ball_mem_nhds c (show 0 < W/2 by norm_num [W,e])] with x hx
    have hs := (mem_ball.mp hx).le
    rw [dist_eq_norm] at hs
    rw [he,clamp_eq hh hs]
    unfold L
    abel
  have l0 : L 0 = 0 := by simp [L,z]
  have fc := eg.self_of_nhds
  rw [sub_self, l0, sub_eq_zero] at fc
  have tn : Tendsto F.symm (𝓝 c) (𝓝 c) := by
    have h : F.symm c = c := F.symm_apply_eq.mpr fc.symm
    simpa [ContinuousAt,h] using F.symm.continuous.continuousAt (x := c)
  refine ⟨L v,fun h => hv (inj (h.trans l0.symm)),?_⟩
  filter_upwards [tn.eventually hg,tn.eventually eg] with x hx xe
  rw [Homeomorph.apply_symm_apply] at xe
  rw [Homeomorph.image_eq_preimage_symm,mem_preimage,hx]
  constructor
  · rintro ⟨r,hr⟩
    exact ⟨r,sub_eq_iff_eq_add'.mp (by rw [xe,hr,add_sub_cancel_left,sm])⟩
  · rintro ⟨r,hr⟩
    exact ⟨r,sub_eq_iff_eq_add'.mp (inj (by rw [← xe,hr,add_sub_cancel_left,sm]))⟩


lemma plane_error {h c : E} {q : ℝ} (err : ‖c - q • h‖ ≤ 1/1000) {x : E}
    (hx : ‖x‖ ≤ W) :
    |‖c+x‖^2 - ‖c‖^2 - ‖x‖^2 - 2*q*z h x| ≤ W/500 := by
  have he := (abs_real_inner_le_norm (c-q • h) x).trans
    (mul_le_mul err hx (norm_nonneg _) (by norm_num))
  rw [inner_sub_left,real_inner_smul_left] at he
  rw [norm_add_sq_real]
  unfold z
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2]

lemma u_bound {h c : E} {q : ℝ} (err : ‖c - q • h‖ ≤ 1/1000)
    {x : E} (hx : ‖x‖ ≤ W) (hu : ‖c+x‖ ≤ u) :
    2*q*z h x ≤ u^2 - ‖c‖^2 + W/500 := by
  have hs := (abs_le.mp (plane_error err hx)).1
  linarith [sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hu) |>.mpr hu, sq_nonneg ‖x‖]

lemma safe {h c : E} {q : ℝ} (err : ‖c - q • h‖ ≤ 1/1000)
    {x : E} (hx : ‖x‖ ≤ W)
    (hz : 2*q*z h x ≤ u^2 - ‖c‖^2 + 3*e/5) :
    ‖c+x‖ ≤ β := by
  have he := (abs_le.mp (plane_error err hx)).2
  have hw := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hx)).mpr hx
  have he' : u^2 + W^2 + W/500 + 3*e/5 ≤ β^2 := by norm_num [u,W,e,ρ,β]
  apply (sq_le_sq₀ (norm_nonneg _) bp.le).mp
  linarith

lemma drift_safe {h c x : E} {q a : ℝ} (hh : ‖h‖ = 1) (hq : 0 < q)
    (hc : ‖c‖ ≤ ρ) (err : ‖c - q • h‖ ≤ 1/1000)
    (ha : 0 < a) (ha' : a ≤ 1)
    (hx : ‖x‖ ≤ W) (hu : ‖c+x‖ ≤ u) (t : I)
    (hy : ‖x - (t.val * ((1-a)*clamp h x)) • h‖ ≤ W) :
    ‖c + (x - (t.val * ((1-a)*clamp h x)) • h)‖ ≤ β := by
  apply safe err hy
  have ht := t.property
  have z' : z h (x - (t.val * ((1-a)*clamp h x)) • h) =
      z h x - t.val * ((1-a)*clamp h x) := by
    simp [z,inner_sub_right,real_inner_smul_right,hh]
  rw [z']
  have l : z h x - t.val * ((1-a)*clamp h x) ≤ max 0 (z h x) := by
    have k : 0 ≤ t.val*(1-a) := mul_nonneg ht.1 (sub_nonneg.mpr ha')
    have k' : t.val*(1-a) ≤ 1 := mul_le_one₀ ht.2 (sub_nonneg.mpr ha') (by linarith)
    have b := mul_le_mul_of_nonneg_left (clamp_bounds h x).1 k
    rw [← mul_assoc]
    rcases le_total 0 (z h x) with m|m
    · rw [min_eq_left m] at b
      rw [max_eq_right m]
      linarith
    · rw [min_eq_right m] at b
      rw [max_eq_left m]
      nlinarith
  apply (mul_le_mul_of_nonneg_left l (show 0 ≤ 2*q by positivity)).trans
  rcases max_choice 0 (z h x) with he|he
  · rw [he,mul_zero]
    have hu' : ‖c‖ ≤ u := hc.trans (by norm_num [u,ρ,e])
    linarith [(sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hu')).mpr hu', ep]
  rw [he]
  linarith [u_bound err hx hu,show W/500 ≤ 3*e/5 by norm_num [W,e]]

-- The original point c+x lies in the smaller open set. After axial
-- compression it lies at c+k y and has local radius at most R.
-- If the enlarged point c+y might protrude, the original positive
-- axial component was small enough that the cutoff did not intervene.
set_option maxHeartbeats 700000 in
lemma cap_safe {h c x : E} {q a : ℝ} (hh : ‖h‖ = 1) (hq : 0 < q) (hq' : q ≤ 2)
    (hc : ‖c‖ ≤ ρ) (err : ‖c - q • h‖ ≤ 1/1000)
    (ha : 0 < a) (ha' : a ≤ 1)
    (hx : ‖x‖ ≤ W) (hu : ‖c+x‖ ≤ u)
    (gap : 16*a*|z h x| ≤ ‖x - z h x • h‖)
    {y : E} (hy : ‖y‖ ≤ R) {k : ℝ} (hk : 0 < k)
    (hd0 : ‖x - ((1-a)*clamp h x) • h‖ ≤ R)
    (he : x - ((1-a)*clamp h x) • h = k • y) :
    ‖c+y‖ ≤ β := by
  by_cases inner : ‖c‖ ≤ ρ - 11*e/20
  · exact (norm_add_le _ _).trans (by unfold R at hy; unfold β; linarith)
  apply safe err (hy.trans wp.le)
  have hz0 := u_bound err hx hu
  have low : 99/100 ≤ q := by
    have hv : ‖q • h‖ = q := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hq,hh,mul_one]
    have hl : ρ - 11*e/20 > 999/1000 := by norm_num [ρ,e]
    linarith [norm_sub_norm_le c (q • h)]
  have zle : z h x ≤ 3*e/5 := by
    have l : (ρ - 11*e/20)^2 ≤ ‖c‖^2 :=
      (sq_le_sq₀ (by norm_num [ρ,e]) (norm_nonneg _)).mpr (le_of_not_ge inner)
    have hd : u^2 - (ρ - 11*e/20)^2 + W/500 < 2*(99/100)*(3*e/5) :=
      by norm_num [u,ρ,W,e]
    by_contra! hn
    have hl := mul_le_mul_of_nonneg_left low (show 0 ≤ 3*e/5 from by have := ep; positivity)
    nlinarith [mul_lt_mul_of_pos_left hn hq]
  have zrel : z h x - (1-a)*clamp h x = k*z h y := by
    have e0 := congrArg (z h) he
    simpa [z,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hh] using e0
  have hc' : ‖c‖^2 ≤ u^2 := by
    have h : ‖c‖ ≤ u := hc.trans (by norm_num [u,ρ,e])
    exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h)).mpr h
  by_cases hz : z h y ≤ 0
  · linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*q by positivity) hz, ep]
  have pos : 0 < z h x := by
    by_contra! hn
    have hl := (clamp_bounds h x).1
    rw [min_eq_right hn] at hl
    have hb := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ha')
    nlinarith [mul_pos hk (lt_of_not_ge hz)]
  have hd : z h x ≤ cap x := by
    by_contra! hn
    have he' : clamp h x = cap x :=
      by unfold clamp; rw [min_eq_left hn.le, max_eq_right (neg_le_self (show 0 ≤ cap x from le_max_left _ _))]
    have hca : 0 ≤ cap x := le_max_left _ _
    have hd' := norm_sub_norm_le x (((1-a)*clamp h x) • h)
    rw [norm_smul, Real.norm_eq_abs, he', hh, mul_one,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ha') hca)] at hd'
    rw [he'] at hd0
    have hkb := mul_le_of_le_one_left hca (sub_le_self 1 ha.le)
    linarith [show W - ‖x‖ ≤ cap x from le_max_right _ _,
      show R + 2*(3*e/5) < W by norm_num [R,W,e]]
  have he' : clamp h x = z h x := by
    unfold clamp
    rw [min_eq_right hd, max_eq_right ((neg_nonpos.mpr (show 0 ≤ cap x from le_max_left _ _)).trans pos.le)]
  rw [he'] at he zrel
  have heq : x - z h x • h = k • (y - z h y • h) := by
    rw [smul_sub,smul_smul,← he,← zrel,sub_smul]
    abel
  rw [heq,norm_smul,Real.norm_eq_abs,abs_of_pos hk,abs_of_pos pos] at gap
  have hs : ‖y - z h y • h‖ ≤ 2*R := by
    have h' := norm_sub_le y (z h y • h)
    rw [norm_smul,Real.norm_eq_abs,hh,mul_one] at h'
    linarith [z_bound hh y]
  have hh' : 16*z h y ≤ 2*R := by
    apply le_of_mul_le_mul_left _ hk
    linarith [mul_le_mul_of_nonneg_left hs hk.le]
  have hw := mul_le_mul_of_nonneg_right hq' (lt_of_not_ge hz).le
  linarith [show R = 21*e/20 from rfl,ep]

lemma reschedule (a b : ℝ) (hab : a < b) :
    ∃ u : unitInterval → unitInterval, Continuous u ∧
      (∀ t : unitInterval, t.val ≤ a → u t = 0) ∧
      (∀ t : unitInterval, b ≤ t.val → u t = 1) := by
  let f := fun t : unitInterval => max 0 (min 1 ((t.val - a) / (b - a)))
  have hf (t : unitInterval) : f t ∈ unitInterval :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  refine ⟨fun t => ⟨f t, hf t⟩, ?_, ?_, ?_⟩
  · have h : Continuous f := by unfold f; fun_prop
    exact h.subtype_mk _
  · intro t ht
    apply Subtype.ext
    change max 0 (min 1 ((t.val - a) / (b - a))) = 0
    exact max_eq_left (min_le_of_right_le
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr hab.le)))
  · intro t ht
    apply Subtype.ext
    change max 0 (min 1 ((t.val - a) / (b - a))) = 1
    rw [min_eq_left ((one_le_div (sub_pos.mpr hab)).mpr (sub_le_sub ht le_rfl)),
      max_eq_right zero_le_one]


def Core := closedBall (0:E) β

-- The trace bound is needed for curve points only. Concatenate in
-- time so that all the squeezing is complete before any expansion.
def Step (S D : Set E) (F : H) : Prop :=
  ∃ J : I → H, Continuous (fun z : I × E => J z.1 z.2) ∧
    Continuous (fun z : I × E => (J z.1).symm z.2) ∧
    (∀ x, J 0 x = x) ∧ (∀ t x, x ∉ D → J t x = x) ∧
    (∀ t, ∀ x ∈ S, J t x ∈ Core ∨ J t x = x) ∧ J 1 = F

lemma Step.off {S D : Set E} {F : H} (s : Step S D F) (x : E) (hx : x ∉ D) :
    F x = x := by
  obtain ⟨J,_,_,_,d,_,rfl⟩ := s
  exact d 1 x hx

lemma Step.trans {S D : Set E} {F G : H} (p : Step S D F) (q : Step (F '' S) D G) :
    Step S D (F.trans G) := by
  obtain ⟨J, a, b, c, d, e, rfl⟩ := p
  obtain ⟨K, f, g, i, j, k, rfl⟩ := q
  obtain ⟨u,cu,u0,u1⟩ := reschedule 0 (1/2) (by norm_num)
  obtain ⟨v,cv,v0,v1⟩ := reschedule (1/2) 1 (by norm_num)
  have h (t : I) (r : t.val ≤ 1/2) (x : E) : K (v t) x = x := by rw [v0 t r, i]
  have cu' : Continuous (fun z : I × E => (u z.1,z.2)) :=
    (cu.comp continuous_fst).prodMk continuous_snd
  have cv' : Continuous (fun z : I × E => (v z.1,z.2)) :=
    (cv.comp continuous_fst).prodMk continuous_snd
  refine ⟨fun t => (J (u t)).trans (K (v t)),
    f.comp ((cv.comp continuous_fst).prodMk (a.comp cu')),
    b.comp ((cu.comp continuous_fst).prodMk (g.comp cv')),?_,?_,?_,?_⟩
  · intro x
    rw [Homeomorph.trans_apply, h _ (by norm_num),u0 0 le_rfl,c]
  · intro t x hx
    rw [Homeomorph.trans_apply, d _ _ hx, j _ _ hx]
  · intro t x hx
    simp only [Homeomorph.trans_apply]
    rcases le_total t.val (1/2) with hl|hl
    · rw [h _ hl]
      exact e _ _ hx
    rw [u1 t hl]
    rcases k (v t) _ (mem_image_of_mem _ hx) with hm|he
    · exact Or.inl hm
    rw [he]
    exact e 1 x hx
  · dsimp only
    rw [u1 1 (by norm_num),v1 1 le_rfl]

lemma Step.mono {S D T : Set E} {F : H} (p : Step S D F) (h : D ⊆ T) : Step S T F := by
  obtain ⟨J, a, b, c, d, e, rfl⟩ := p
  exact ⟨J,a,b,c,fun t x hx => d t x (fun i => hx (h i)),e,rfl⟩

def Done (S : Set E) (P : E → Space) (l : ℝ) (c : E) (F : H) : Prop :=
  ∃ v : E, v ≠ 0 ∧
    (∀ x ∈ closedBall c e, x ∈ F '' S ↔ x ∈ line c v) ∧
    ∀ x ∈ closedBall c e, ∀ y ∈ closedBall c e, dist (P (F.symm x)) (P (F.symm y)) ≤ l

lemma enlarge {S : Set E} {c : E} {l : ℝ} (hl : 0 < l)
    {P : E → Space} (cp : Continuous P) (g : Germ S c)
    (hs : ∀ x ∈ S, ‖x-c‖ ≤ R →
      ∀ y : E, ‖y-c‖ ≤ R → ∀ k : ℝ, 0 < k → x-c = k • (y-c) → ‖y‖ ≤ β) :
    ∃ F, Step S (ball c W) F ∧ Done S P l c F := by
  obtain ⟨v,hv,hv'⟩ := g
  have ht := cp.continuousAt (x := c) |>.preimage_mem_nhds
    (ball_mem_nhds (P c) (half_pos hl))
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hv' ht)
  let a := min 1 r
  have ha : 0 < a := lt_min zero_lt_one hr
  obtain ⟨J,cf,ci,h0,off,ray,at1⟩ := radial c a ha (min_le_left _ _)
  have small (x : E) (hx : x ∈ closedBall c e) :
      (J 1).symm x = c + a • (x-c) ∧
      ((J 1).symm x ∈ S ↔ (J 1).symm x ∈ line c v) ∧
      dist (P ((J 1).symm x)) (P c) < l/2 := by
    rw [mem_closedBall,dist_eq_norm] at hx
    refine ⟨at1 _ hx,hb ?_⟩
    rw [mem_ball,dist_eq_norm,at1 _ hx,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact (mul_lt_of_lt_one_right ha (hx.trans_lt (by norm_num [e]))).trans_le (min_le_right _ _)
  refine ⟨J 1, ⟨J,cf,ci,h0,?_,?_,rfl⟩, v,hv,?_,?_⟩
  · intro t x hx
    rw [mem_ball,dist_eq_norm,not_lt] at hx
    exact off t x (wp.le.trans hx)
  · intro t x hx
    rcases le_or_gt R ‖x-c‖ with h|h
    · exact Or.inr (off _ _ h)
    left
    have hm : J t x ∈ ball c R := stays (F := J t)
      (by intro y hy; rw [mem_ball,dist_eq_norm,not_lt] at hy; exact off _ _ hy)
      (by rwa [mem_ball,dist_eq_norm])
    rw [mem_ball,dist_eq_norm] at hm
    obtain ⟨k,hk,he⟩ := ray t x
    rw [Core,mem_closedBall,dist_zero_right]
    exact hs _ hx h.le _ hm.le k hk he
  · intro x hx
    obtain ⟨m,n,_⟩ := small x hx
    rw [Homeomorph.image_eq_preimage_symm,mem_preimage,n,m]
    constructor
    · rintro ⟨k,hk⟩
      have h := add_left_cancel hk
      exact ⟨a⁻¹*k,sub_eq_iff_eq_add'.mp
        (by rw [mul_smul,← h, inv_smul_smul₀ ha.ne'])⟩
    · rintro ⟨k,hk⟩
      exact ⟨a*k,by rw [hk,add_sub_cancel_left,smul_smul]⟩
  · intro x hx y hy
    have h := dist_triangle_right (P ((J 1).symm x)) (P ((J 1).symm y)) (P c)
    linarith [(small x hx).2.2,(small y hy).2.2]


lemma localStep {S : Set E} {P : E → Space} (cp : Continuous P) {l : ℝ} (hl : 0 < l)
    {c : E} (hc : ‖c‖ ≤ ρ) (g : Germ S c)
    (thin : Thin (S ∩ Parent)) (hu : ∀ x ∈ S, x ∈ ball c W → ‖x‖ ≤ u) :
    ∃ F, Step S (ball c W) F ∧ Done S P l c F := by
  have sub (x : E) (h : x ∈ ball c W) : x ∈ Parent := by
    rw [mem_ball,dist_eq_norm] at h
    rw [Parent,mem_ball,dist_zero_right]
    linarith [norm_sub_norm_le x c,show W+ρ < 1 by norm_num [W,ρ,e]]
  have ne : (S ∩ Parent).Nonempty := by
    obtain ⟨v,_,h⟩ := g
    exact ⟨c,h.self_of_nhds.mpr ⟨0,by simp⟩,sub c (mem_ball_self (by norm_num [W,e]))⟩
  obtain ⟨h,q,a,hh,hq,hq',err,ha,ha',gap⟩ := direction thin ne c hc
  obtain ⟨J,cf,ci,h0,fix,he⟩ := squeeze c h hh ha ha'
  have move (t : I) (x : E) : J t x - c =
      (x-c) - (t.val * ((1-a) * clamp h (x-c))) • h := by rw [he]; abel
  have m (x : E) : J 1 x - c = (x-c) - ((1-a)*clamp h (x-c)) • h := by
    simpa using move 1 x
  have ht : Step S (ball c W) (J 1) := by
    refine ⟨J,cf,ci,h0,fix,?_,rfl⟩
    intro t x hx
    by_cases hb : x ∈ ball c W
    · left
      have hm := stays (F := J t) (fix t) hb
      have hu' := hu x hx hb
      rw [mem_ball,dist_eq_norm] at hb hm
      rw [move] at hm
      have h' := drift_safe hh hq hc err ha ha' hb.le
        (by simpa using hu') t hm.le
      rw [← move,add_sub_cancel] at h'
      simpa [Core] using h'
    exact Or.inr (fix t x hb)
  have gf : Germ (J 1 '' S) c :=
    on_germ hh g ha (by intro x; simpa using he 1 x)
  have safe' (x : E) (hx : x ∈ J 1 '' S) (hr : ‖x-c‖ ≤ R) (y : E) (hy : ‖y-c‖ ≤ R)
      (k : ℝ) (hk : 0 < k) (eq : x-c = k • (y-c)) : ‖y‖ ≤ β := by
    obtain ⟨b,hb,rfl⟩ := hx
    have hb' : b ∈ ball c W := by
      by_contra h
      rw [fix 1 _ h] at hr
      exact h (by rw [mem_ball,dist_eq_norm]; exact hr.trans_lt wp)
    have hh' := hu _ hb hb'
    have t := gap b ⟨hb,sub b hb'⟩
    rw [mem_ball,dist_eq_norm] at hb'
    rw [m] at hr eq
    simpa using cap_safe hh hq hq' hc err ha ha' hb'.le (by simpa using hh') t hy hk hr eq
  obtain ⟨F,hF,v,hv,he',hd⟩ := enlarge hl
    (cp.comp (J 1).symm.continuous) gf safe'
  refine ⟨_, ht.trans hF, v,hv,?_, hd⟩
  intro x hx
  change x ∈ (fun y => F (J 1 y)) '' S ↔ _
  rw [← image_image,he' _ hx]

lemma symm_of_agree {S : Set E} {F K : E ≃ₜ E}
    (hf : ∀ x, x ∉ S → F x = x) (hk : ∀ x ∈ S, K x = F x)
    {x : E} (hx : x ∈ S) : K.symm x = F.symm x := by
  have hy : F.symm x ∈ S := by
    by_contra h
    have hh := hf _ h
    rw [F.apply_symm_apply] at hh
    exact h (hh ▸ hx)
  apply K.injective
  rw [K.apply_symm_apply, hk _ hy, F.apply_symm_apply]

-- On disjoint supports, a finite composition agrees with each local
-- isotopy on its own parent, including for points outside the curve.
lemma glue_paths {ι : Type} (B : ι → Set E)
    (hd : Pairwise (fun i j => Disjoint (B i) (B j)))
    (J : ι → unitInterval → E ≃ₜ E)
    (cf : ∀ i, Continuous (fun z : unitInterval × E => J i z.1 z.2))
    (ci : ∀ i, Continuous (fun z : unitInterval × E => (J i z.1).symm z.2))
    (cz : ∀ i x, J i 0 x = x)
    (fix : ∀ i t x, x ∉ B i → J i t x = x) (s : Set ι) (hs : s.Finite) :
    ∃ T : unitInterval → E ≃ₜ E,
      Continuous (fun z : unitInterval × E => T z.1 z.2) ∧
      Continuous (fun z : unitInterval × E => (T z.1).symm z.2) ∧
      (∀ x, T 0 x = x) ∧
      (∀ t, ∀ i ∈ s, ∀ x ∈ B i, T t x = J i t x) ∧
      (∀ t x, (∀ i ∈ s, x ∉ B i) → T t x = x) := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    exact ⟨fun _ => Homeomorph.refl E, continuous_snd, continuous_snd, fun _ => rfl,
      fun _ _ h => (notMem_empty _ h).elim, fun _ _ _ => rfl⟩
  | @insert i s hi _ ih =>
    obtain ⟨T, ht, hu, h0, hin, hout⟩ := ih
    refine ⟨fun t => (T t).trans (J i t),
      (cf i).comp (continuous_fst.prodMk ht),
      hu.comp (continuous_fst.prodMk (ci i)), ?_, ?_, ?_⟩
    · intro x
      change J i 0 (T 0 x) = x
      rw [h0, cz]
    · intro t j hj x hx
      change J i t (T t x) = J j t x
      rcases mem_insert_iff.mp hj with rfl | hj
      · rw [hout t x (by
          intro l hl
          exact disjoint_left.mp (hd (by rintro rfl; contradiction)) hx)]
      rw [hin t j hj x hx]
      have hne : j ≠ i := by rintro rfl; contradiction
      exact fix i t _ (disjoint_left.mp (hd hne) (stays (fix j t) hx))
    · intro t x h
      change J i t (T t x) = x
      rw [hout t x (fun j hj => h j (mem_insert_of_mem _ hj))]
      exact fix i t x (h i (mem_insert _ _))



lemma incl {c : E} (hc : ‖c‖ ≤ ρ) : ball c W ⊆ Parent := by
  intro x hx
  rw [mem_ball,dist_eq_norm] at hx
  rw [Parent,mem_ball,dist_zero_right]
  linarith [norm_sub_norm_le x c,show W+ρ < 1 by norm_num [W,ρ,e]]

lemma cover (c : E) : closedBall c e ⊆ ball c W :=
  closedBall_subset_ball (rp.trans wp)

lemma many {C : Set E} (fin : C.Finite) (hc : ∀ c ∈ C, ‖c‖ ≤ ρ)
    (sep : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → 5*e < dist c d)
    {S : Set E} {P : E → Space} (cp : Continuous P) {l : ℝ} (hl : 0 < l)
    (thin : Thin (S ∩ Parent)) (start : ∃ p ∈ U, Germ S p)
    (hu : ∀ c ∈ C, ∀ x ∈ S, x ∈ ball c W → ‖x‖ ≤ u) :
    ∃ F, Step S Parent F ∧ ∀ c ∈ C, Done S P l c F := by
  have cu : C ⊆ U := by
    intro c h
    rw [U,mem_ball,dist_zero_right]
    exact (hc _ h).trans_lt (by norm_num [u,ρ,e])
  obtain ⟨L,pL,tl,g,_⟩ := place _ _ fin cu thin start
  have step : Step S Parent L := by
    obtain ⟨T,cf,ci,h0,off,rfl⟩ := pL
    refine ⟨T,cf,ci,h0,?_,?_,rfl⟩
    · exact fun t x h => off t x (fun a => h (ball_subset_ball (up.trans b1).le a))
    · intro t x _
      by_cases h : x ∈ U
      · exact Or.inl (ball_subset_closedBall (ball_subset_ball up.le
          (stays (F := T t) (off t) h)))
      exact Or.inr (off t x h)
  let B := fun i : C => ball i.val W
  have dis : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    rw [disjoint_left]
    intro x h k
    have s := sep _ i.property _ j.property (fun a => hij (Subtype.ext a))
    linarith [dist_triangle_left i.val j.val x, mem_ball.mp h, mem_ball.mp k,
      show 2*W ≤ 5*e by norm_num [W,e]]
  have loc (i : C) : ∃ J : I → H,
      Continuous (fun z : I × E => J z.1 z.2) ∧
      Continuous (fun z : I × E => (J z.1).symm z.2) ∧
      (∀ x, J 0 x = x) ∧ (∀ t x, x ∉ B i → J t x = x) ∧
      (∀ t, ∀ x ∈ L '' S, J t x ∈ Core ∨ J t x = x) ∧
      Done (L '' S) (P ∘ L.symm) l i.val (J 1) := by
    have hh (x : E) (hx : x ∈ L '' S) (h : x ∈ B i) : ‖x‖ ≤ u := by
      obtain ⟨y,hy,rfl⟩ := hx
      by_cases h' : y ∈ U
      · have hs := stays (F := L) pL.off h'
        rw [U,mem_ball,dist_zero_right] at hs
        exact hs.le
      rw [pL.off _ h'] at h ⊢
      exact hu _ i.property _ hy h
    obtain ⟨_,⟨J,a,b,d,f,t,rfl⟩,l'⟩ :=
      localStep (cp.comp L.symm.continuous) hl (hc _ i.property) (g _ i.property) tl hh
    exact ⟨J,a,b,d,f,t,l'⟩
  choose J hj using loc
  have : Finite C := fin.to_subtype
  have fix := fun i => (hj i).2.2.2.1
  obtain ⟨T,cf,ci,h0,agree,off⟩ := glue_paths B dis J (fun i => (hj i).1)
    (fun i => (hj i).2.1) (fun i => (hj i).2.2.1) fix univ finite_univ
  have s : Step (L '' S) Parent (T 1) := by
    refine ⟨T,cf,ci,h0,?_,?_,rfl⟩
    · intro t x hx
      exact off t x (fun i _ h => hx (incl (hc _ i.property) h))
    · intro t x hx
      by_cases b : ∃ i : C, x ∈ B i
      · obtain ⟨i,h⟩ := b
        rw [agree t i (mem_univ _) _ h]
        exact (hj i).2.2.2.2.1 t x hx
      exact Or.inr (off t x (fun i _ a => b ⟨i,a⟩))
  refine ⟨_,step.trans s,?_⟩
  intro c h
  let i : C := ⟨c,h⟩
  have inv (x : E) (hx : x ∈ closedBall c e) : (T 1).symm x = (J i 1).symm x :=
    symm_of_agree (fix i 1) (agree 1 i (mem_univ _)) (cover c hx)
  obtain ⟨v,hv,he,hd⟩ := (hj i).2.2.2.2.2
  refine ⟨v,hv,?_,?_⟩
  · intro x hx
    have e1 := he _ hx
    change x ∈ (fun y => T 1 (L y)) '' S ↔ _
    rw [← image_image, Homeomorph.image_eq_preimage_symm,mem_preimage,inv x hx]
    rwa [Homeomorph.image_eq_preimage_symm,mem_preimage] at e1
  · intro x hx y hy
    change dist (P (L.symm ((T 1).symm x))) (P (L.symm ((T 1).symm y))) ≤ _
    rw [inv x hx, inv y hy]
    exact hd _ hx _ hy


def emb : Space ≃ₜ E :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph

def k0 : Space := ![0,0,1]
def k : E := emb k0

lemma em0 : emb 0 = 0 := rfl
lemma ems (t : ℝ) (x : Space) : emb (t • x) = t • emb x := rfl
lemma ema (x y : Space) : emb (x+y) = emb x + emb y := rfl
lemma emn (x y : Space) : emb (x-y) = emb x - emb y := rfl
lemma esq (x : E) : ‖x‖^2 = (x 0)^2 + (x 1)^2 + (x 2)^2 := by
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,Real.norm_eq_abs]
lemma dsq (x y : Space) : (∑ i, (x i - y i)^2) = dist (emb x) (emb y) ^ 2 := by
  rw [dist_eq_norm, esq,Fin.sum_univ_three]
  rfl
lemma d0 (x : Space) : (∑ i, (x i - (0:Space) i)^2) = ‖emb x‖^2 := by
  rw [dsq,em0,dist_zero_right]
lemma ball_sq (x y : Space) {r : ℝ} (hr : 0 ≤ r) :
    (∑ i, (x i - y i)^2) ≤ r^2 ↔ dist (emb x) (emb y) ≤ r := by
  rw [dsq, sq_le_sq₀ dist_nonneg hr]
lemma kn : ‖k‖ = 1 := by
  have h := esq k
  change ‖k‖^2 = (0:ℝ)^2 + 0^2 + 1^2 at h
  nlinarith [norm_nonneg k]
lemma eq3 {x y : E} (a : x 0 = y 0) (b : x 1 = y 1) (c : x 2 = y 2) : x = y := by
  ext i
  fin_cases i
  · exact a
  · exact b
  · exact c
lemma on_axis (x : E) : x ∈ line 0 k ↔ x 0 = 0 ∧ x 1 = 0 := by
  constructor
  · rintro ⟨t,rfl⟩
    change (0:ℝ) + t * 0 = 0 ∧ 0 + t * 0 = 0
    simp
  · rintro ⟨h,i⟩
    refine ⟨x 2,?_⟩
    apply eq3
    · change x 0 = 0 + x 2 * 0
      simp [h]
    · change x 1 = 0 + x 2 * 0
      simp [i]
    · change x 2 = 0 + x 2 * 1
      simp

def Square (x : E) := x 2 = 0 ∧ max |x 0| |x 1| = 1/10
def Clear (c : E) : Prop :=
  ‖c‖ ≤ ρ ∧ 10*e < dist c (ρ • k) ∧ 10*e < dist c (-ρ • k)

lemma sq_small {x : E} (h : Square x) : ‖x‖ < u := by
  have h0 := (le_max_left _ _).trans h.2.le
  have h1 := (le_max_right _ _).trans h.2.le
  have hu : 1/2 < u := by norm_num [u,ρ,e]
  apply lt_trans _ hu
  rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num),esq,h.1]
  nlinarith [(abs_le.mp h0).1,(abs_le.mp h0).2,(abs_le.mp h1).1,(abs_le.mp h1).2]

lemma line_small {x c : E} (hc : Clear c) (h : x ∈ line 0 k)
    (hb : x ∈ ball c W) : ‖x‖ ≤ u := by
  obtain ⟨t,rfl⟩ := h
  rw [zero_add] at hb ⊢
  have h' := mem_ball.mp hb
  have hm : ‖t • k‖ = |t| := by rw [norm_smul,kn,mul_one,Real.norm_eq_abs]
  have hl : |t| < W+ρ := by
    rw [← hm]
    rw [dist_eq_norm] at h'
    linarith [norm_sub_norm_le (t • k) c, hc.1]
  rw [hm]
  by_contra! hn
  have pos : ρ < |t| := lt_trans (by norm_num [u,ρ,e]) hn
  have aux (s : ℝ) (hs : 10*e < dist c (s • k)) (he : |t-s| = |t|-ρ) : False := by
    have d : dist (t • k) (s • k) = |t|-ρ := by
      rw [dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs,kn,mul_one,he]
    linarith [dist_triangle_left c (s • k) (t • k),dist_comm (s • k) (t • k),
      show 2*W ≤ 10*e by norm_num [W,e]]
  rcases le_total 0 t with p|p
  · apply aux ρ hc.2.1
    rw [abs_of_nonneg p] at pos ⊢
    rw [abs_of_pos (by linarith : 0 < t-ρ)]
  · apply aux (-ρ) hc.2.2
    rw [abs_of_nonpos p] at pos ⊢
    rw [abs_of_neg (by linarith : t- -ρ < 0)]
    ring

def X (a : ℝ) : E := emb ![a,0,0]
def Y (a : ℝ) : E := emb ![0,a,0]

lemma xSide (x : E) (a : ℝ) : x ∈ line (X a) (Y 1) ↔ x 0 = a ∧ x 2 = 0 := by
  constructor
  · rintro ⟨s,rfl⟩
    change a + s*0 = a ∧ 0 + s*0 = 0
    simp
  · rintro ⟨e,f⟩
    refine ⟨x 1,eq3 ?_ ?_ ?_⟩
    · change x 0 = a+x 1*0
      simp [e]
    · change x 1 = 0+x 1*1
      simp
    · change x 2 = 0+x 1*0
      simp [f]

lemma ySide (x : E) (a : ℝ) : x ∈ line (Y a) (X 1) ↔ x 1 = a ∧ x 2 = 0 := by
  constructor
  · rintro ⟨s,rfl⟩
    change a + s*0 = a ∧ 0 + s*0 = 0
    simp
  · rintro ⟨e,f⟩
    refine ⟨x 0,eq3 ?_ ?_ ?_⟩
    · change x 0 = 0+x 0*1
      simp
    · change x 1 = a+x 0*0
      simp [e]
    · change x 2 = 0+x 0*0
      simp [f]

lemma setup (S : Set E)
    (h : (∀ x ∈ Parent, x ∈ S ↔ Square x) ∨
      (∀ x ∈ Parent, x ∈ S ↔ x ∈ line 0 k)) :
    Thin (S ∩ Parent) ∧ (∃ p ∈ U, Germ S p) ∧
    ∀ c, Clear c → ∀ x ∈ S, x ∈ ball c W → ‖x‖ ≤ u := by
  rcases h with h|h
  · refine ⟨?_,?_,fun c hc x hx h' => (sq_small ((h x (incl hc.1 h')).mp hx)).le⟩
    · let a : ℝ := 1/10
      apply (((Thin.line (X a) (Y 1)).union (.line (X (-a)) (Y 1))).union
        ((Thin.line (Y a) (X 1)).union (.line (Y (-a)) (X 1)))).sub
      rintro x ⟨hx,hp⟩
      obtain ⟨hz,he⟩ := (h _ hp).mp hx
      simp only [mem_union,xSide,ySide,hz,and_true]
      rcases max_choice |x 0| |x 1| with q|q
      · left
        exact (abs_eq (by norm_num [a] : 0 ≤ a)).mp (q.symm.trans he)
      · right
        exact (abs_eq (by norm_num [a] : 0 ≤ a)).mp (q.symm.trans he)
    · let p := X (1/10)
      have hs : Square p := by
        change (0:ℝ) = 0 ∧ max |(1:ℝ)/10| |0| = 1/10
        norm_num
      have hp : p ∈ U := by rw [U,mem_ball,dist_zero_right]; exact sq_small hs
      have hv : Y 1 ≠ 0 := by
        intro h
        have hh := congrArg (fun x : E => x 1) h
        exact one_ne_zero (α := ℝ) hh
      refine ⟨p,hp,Y 1,hv,?_⟩
      have h0 : ∀ᶠ x : E in 𝓝 p, 0 < x 0 :=
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).mem_nhds
          (show (0:ℝ) < 1/10 by norm_num)
      have h1 : ∀ᶠ x : E in 𝓝 p, |x 1| < 1/10 :=
        (isOpen_lt (PiLp.continuous_apply 2 _ 1).abs continuous_const).mem_nhds
          (show |(0:ℝ)| < 1/10 by norm_num)
      filter_upwards [isOpen_ball.mem_nhds (show p ∈ Parent from
        ball_subset_ball (up.trans b1).le hp),h0,h1] with x hx x0 x1
      rw [h _ hx,Square,abs_of_pos x0,xSide]
      constructor
      · rintro ⟨e,hx⟩
        have hl : |x 1| < x 0 := by
          by_contra! hh
          rw [max_eq_right hh] at hx
          linarith
        rw [max_eq_left hl.le] at hx
        exact ⟨hx,e⟩
      · rintro ⟨h0,e⟩
        rw [h0,max_eq_left x1.le]
        exact ⟨e,rfl⟩
  · refine ⟨(Thin.line 0 k).sub (fun x hx => (h x hx.2).mp hx.1),
      ⟨0,mem_ball_self (by norm_num [u,ρ,e]),k,norm_pos_iff.mp (by rw [kn]; norm_num),?_⟩,
      fun c hc x hx h' => line_small hc ((h x (incl hc.1 h')).mp hx) h'⟩
    filter_upwards [isOpen_ball.mem_nhds (show (0:E) ∈ Parent from mem_ball_self zero_lt_one)]
      with x hx
    exact h x hx

lemma rigid_comp {f g : Space → Space} (hf : IsRigidMotion f) (hg : IsRigidMotion g) :
    IsRigidMotion (fun x => f (g x)) := by
  obtain ⟨A, b, hA, hdA, hF⟩ := hf
  obtain ⟨B, c, hB, hdB, hG⟩ := hg
  refine ⟨A * B, A.mulVec c + b, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A.transpose, hA,
      one_mul, hB]
  · rw [Matrix.det_mul, hdA, hdB, one_mul]
  · intro x
    change f (g x) = _
    rw [hF, hG, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

lemma rigid_homeo {f : Space → Space} (hf : IsRigidMotion f) :
    ∃ e : Space ≃ₜ Space, (⇑e = f) ∧ IsRigidMotion e.symm := by
  obtain ⟨A, b, hA, hd, hF⟩ := hf
  have hA' : A * A.transpose = 1 := mul_eq_one_comm.mp hA
  let g : Space → Space := fun y => A.transpose.mulVec (y - b)
  have hl : Function.LeftInverse g f := by
    intro x
    dsimp [g]
    rw [hF, add_sub_cancel_right, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
  have hr : Function.RightInverse g f := by
    intro y
    dsimp [g]
    rw [hF, Matrix.mulVec_mulVec, hA', Matrix.one_mulVec, sub_add_cancel]
  have cf : Continuous f := by
    rw [show f = fun x => A.mulVec x + b from funext hF]
    exact (continuous_const.matrix_mulVec continuous_id).add continuous_const
  have cg : Continuous g :=
    continuous_const.matrix_mulVec (continuous_id.sub continuous_const)
  refine ⟨⟨⟨f, g, hl, hr⟩, cf, cg⟩, rfl, A.transpose, -(A.transpose.mulVec b), ?_, ?_, ?_⟩
  · rwa [Matrix.transpose_transpose]
  · rwa [Matrix.det_transpose]
  · intro x
    change A.transpose.mulVec (x - b) = _
    rw [Matrix.mulVec_sub, sub_eq_add_neg]

abbrev M := Matrix (Fin 3) (Fin 3) ℝ

-- Half-turn about a unit vector. A bisector with the vertical axis
-- supplies the required child frame with determinant one.
def turn (a b d : ℝ) : M :=
  !![2*a*a-1, 2*a*b, 2*a*d; 2*b*a, 2*b*b-1, 2*b*d; 2*d*a, 2*d*b, 2*d*d-1]

set_option maxHeartbeats 900000 in
lemma turn_ok (a b d : ℝ) (h : a^2+b^2+d^2 = 1) :
    (turn a b d).transpose * (turn a b d) = 1 ∧ (turn a b d).det = 1 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [turn,Matrix.mul_apply,Fin.sum_univ_three]
    · linear_combination 4*a^2*h
    · linear_combination 4*a*b*h
    · linear_combination 4*a*d*h
    · linear_combination 4*b*a*h
    · linear_combination 4*b^2*h
    · linear_combination 4*b*d*h
    · linear_combination 4*d*a*h
    · linear_combination 4*d*b*h
    · linear_combination 4*d^2*h
  · simp [turn,Matrix.det_fin_three]
    linear_combination 2*h

lemma oriented (v : E) (hv : v ≠ 0) :
    ∃ (A : M) (b : ℝ), A.transpose*A = 1 ∧ A.det = 1 ∧ b ≠ 0 ∧
      emb (A.mulVec k0) = b • v := by
  let w := ‖v‖⁻¹ • v
  have vp := norm_pos_iff.mpr hv
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr vp),inv_mul_cancel₀ vp.ne']
  by_cases h : w + k = 0
  · refine ⟨1,-‖v‖⁻¹,by simp,by simp,neg_ne_zero.mpr (inv_ne_zero vp.ne'),?_⟩
    rw [Matrix.one_mulVec,neg_smul]
    exact eq_neg_of_add_eq_zero_left ((add_comm k w).trans h)
  let d := ‖w+k‖
  have dp : 0 < d := norm_pos_iff.mpr h
  have ds : d^2 = 2*(w 2 + 1) := by
    have h1 := esq (w+k)
    have h2 := esq w
    rw [hw] at h2
    change d^2 = (w 0 + 0)^2 + (w 1 + 0)^2 + (w 2 + 1)^2 at h1
    linarith
  let a := w 0 / d
  let b := w 1 / d
  let z := (w 2 + 1)/d
  have eq : a^2 + b^2 + z^2 = 1 := by
    unfold a b z
    have hh := esq w
    rw [hw] at hh
    field_simp
    linarith
  obtain ⟨ho,hd⟩ := turn_ok a b z eq
  refine ⟨_,‖v‖⁻¹,ho,hd,by positivity,?_⟩
  change emb ((turn a b z).mulVec k0) = w
  have he : (turn a b z).mulVec k0 = ![2*a*z,2*b*z,2*z*z-1] := by
    funext i
    fin_cases i <;> simp [turn,k0,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  rw [he]
  apply eq3
  · change 2 * (w 0 / d) * ((w 2 + 1) / d) = w 0
    field_simp
    linear_combination -(w 0)*ds
  · change 2 * (w 1 / d) * ((w 2 + 1) / d) = w 1
    field_simp
    linear_combination -(w 1)*ds
  · change 2 * ((w 2 + 1)/d) * ((w 2 + 1)/d) - 1 = w 2
    field_simp
    linear_combination -(w 2 + 1)*ds

lemma rot_norm {A : M} (h : A.transpose*A = 1) (x : Space) :
    ‖emb (A.mulVec x)‖ = ‖emb x‖ := by
  have hd : dotProduct (A.mulVec x) (A.mulVec x) = dotProduct x x := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      h, Matrix.one_mulVec]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← d0, ← d0]
  simp only [Pi.zero_apply,sub_zero,pow_two]
  exact hd

lemma rot_onto {A : M} (h : A.transpose*A = 1) (x : Space) :
    A.mulVec (A.transpose.mulVec x) = x := by
  rw [Matrix.mulVec_mulVec,mul_eq_one_comm.mp h,Matrix.one_mulVec]

lemma line_iff {A : M} (h : A.transpose*A = 1) {v : E} {b : ℝ}
    (hb : b ≠ 0) (ha : emb (A.mulVec k0) = b • v) (c : E) (x : Space) :
    c + e • emb (A.mulVec x) ∈ line c v ↔ x 0 = 0 ∧ x 1 = 0 := by
  change _ ↔ (emb x) 0 = 0 ∧ (emb x) 1 = 0
  rw [← on_axis]
  constructor
  · rintro ⟨t,ht⟩
    let s := e⁻¹ * (t*b⁻¹)
    have eq : A.mulVec x = A.mulVec (s • k0) := by
      apply emb.injective
      rw [Matrix.mulVec_smul,ems,ha]
      unfold s
      rw [mul_smul,mul_smul,inv_smul_smul₀ hb,← add_left_cancel ht,inv_smul_smul₀ ep.ne']
    have he := congrArg (fun y => A.transpose.mulVec y) eq
    simp only [Matrix.mulVec_mulVec,h,Matrix.one_mulVec] at he
    exact ⟨s,by rw [he,ems,zero_add]; rfl⟩
  · rintro ⟨s,hs⟩
    rw [zero_add] at hs
    have he : x = s • k0 := emb.injective hs
    exact ⟨e*(s*b),by rw [he,Matrix.mulVec_smul,ems,ha,smul_smul,smul_smul,mul_assoc]⟩


def box (n : ℕ) (f : Space → Space) (r : ℝ) :=
  (fun x => f (e^n • x)) '' {x : Space | (∑ i, (x i - (0:Space) i)^2) ≤ r^2}

lemma coord (n : ℕ) (f : Space → Space) (hf : IsRigidMotion f) :
    ∃ Φ : E ≃ₜ Space, (∀ x : Space, Φ (emb x) = f (e^n • x)) ∧
      ∀ r, 0 ≤ r → ∀ x : E, Φ x ∈ box n f r ↔ ‖x‖ ≤ r := by
  obtain ⟨F, hF, _⟩ := rigid_homeo hf
  have hn : e^n ≠ 0 := pow_ne_zero n ep.ne'
  have cf : Continuous (fun x : Space => e^n • x) := by fun_prop
  have ci : Continuous (fun x : Space => (e^n)⁻¹ • x) := by fun_prop
  let D : Space ≃ₜ Space :=
    ⟨⟨fun x => e^n • x, fun x => (e^n)⁻¹ • x,
      fun x => inv_smul_smul₀ hn x, fun x => smul_inv_smul₀ hn x⟩,
      cf, ci⟩
  let Φ := emb.symm.trans (D.trans F)
  have eq (x : Space) : Φ (emb x) = f (e^n • x) := by
    change F (e^n • emb.symm (emb x)) = f (e^n • x)
    rw [Homeomorph.symm_apply_apply]
    exact congrFun hF _
  refine ⟨Φ, eq, ?_⟩
  intro r hr y
  constructor
  · rintro ⟨x, hx, he⟩
    have hy : emb x = y := Φ.injective ((eq x).trans he)
    rw [← hy]
    exact (sq_le_sq₀ (norm_nonneg _) hr).mp (by rw [← d0]; exact hx)
  · intro hy
    obtain ⟨x, rfl⟩ := emb.surjective y
    refine ⟨x, ?_, (eq x).symm⟩
    change (∑ i, (x i - (0:Space) i)^2) ≤ r^2
    rw [d0]
    exact (sq_le_sq₀ (norm_nonneg _) hr).mpr hy

-- Express each child in the original space. This identity holds
-- for both radii in H2 and uses the whole rotated ball.
lemma child {n : ℕ} {f : Space → Space} (hf : IsRigidMotion f) (Φ : E ≃ₜ Space)
    (eq : ∀ x : Space, Φ (emb x) = f (e^n • x))
    {v : E} (hv : v ≠ 0) (c : E) :
    ∃ g : Space → Space, IsRigidMotion g ∧
      (∀ r : ℝ, 0 ≤ r → ∀ x : E, Φ x ∈ box (n+1) g r ↔ dist x c ≤ r*e) ∧
      ∀ x : Space, ∃ y : E, g (e^(n+1) • x) = Φ y ∧ dist y c = ‖emb x‖*e ∧
        (y ∈ line c v ↔ x 0 = 0 ∧ x 1 = 0) := by
  obtain ⟨A,b,hA,hd,hb,ha⟩ := oriented v hv
  let g := fun x => f (A.mulVec x + e^n • emb.symm c)
  let Y := fun x => c + e • emb (A.mulVec x)
  have hg : IsRigidMotion g := rigid_comp hf ⟨A,_,hA,hd,fun _ => rfl⟩
  have gY (x : Space) : g (e^(n+1) • x) = Φ (Y x) := by
    have m : Y x = emb (emb.symm c + e • A.mulVec x) := by
      rw [ema,ems,Homeomorph.apply_symm_apply]
    unfold g
    rw [m,eq,smul_add,smul_smul, Matrix.mulVec_smul,pow_succ,add_comm]
  have dY (x : Space) : dist (Y x) c = ‖emb x‖*e := by
    rw [dist_eq_norm,show Y x = c + e • emb (A.mulVec x) from rfl,add_sub_cancel_left,
      norm_smul,Real.norm_eq_abs,abs_of_pos ep,rot_norm hA,mul_comm]
  refine ⟨g,hg,?_,fun x => ⟨_,gY x,dY x,line_iff hA hb ha c x⟩⟩
  intro r hr y
  constructor
  · rintro ⟨x,hx,he⟩
    have h : Y x = y := Φ.injective ((gY x).symm.trans he)
    rw [← h,dY]
    exact mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ (norm_nonneg _) hr).mp (by rw [← d0]; exact hx)) ep.le
  · intro hy
    let x := A.transpose.mulVec (emb.symm (e⁻¹ • (y-c)))
    have he : Y x = y := by
      unfold Y x
      rw [rot_onto hA,Homeomorph.apply_symm_apply,smul_inv_smul₀ ep.ne',add_sub_cancel]
    have hm : ‖emb x‖ ≤ r :=
      le_of_mul_le_mul_right (by rw [← dY,he]; exact hy) ep
    exact ⟨x,(show (∑ i, (x i - (0:Space) i)^2) ≤ r^2 by
      rw [d0]; exact (sq_le_sq₀ (norm_nonneg _) hr).mpr hm),(gY x).trans (congrArg Φ he)⟩

def incoming (n : ℕ) (G : Space ≃ₜ Space) (f : Space → Space) :=
  if n = 0 then f = id ∧ G '' xyCircle 1 = {x | x 2 = 0 ∧ max |x 0| |x 1| = 1/10}
  else ∀ x : Space, (∑ i, (x i - (0:Space) i)^2) ≤ 1 →
    (f (e^n • x) ∈ G '' xyCircle 1 ↔ x 0 = 0 ∧ x 1 = 0)

lemma route {n : ℕ} {G : Space ≃ₜ Space} {f : Space → Space} (Φ : E ≃ₜ Space)
    (eq : ∀ x : Space, Φ (emb x) = f (e^n • x)) (given : incoming n G f)
    (C : Set E) (fin : C.Finite) (hc : ∀ c ∈ C, Clear c)
    (sep : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → 5*e < dist c d) {l : ℝ} (hl : 0 < l) :
    ∃ F, Step (Φ ⁻¹' (G '' xyCircle 1)) Parent F ∧
      ∀ c ∈ C, Done (Φ ⁻¹' (G '' xyCircle 1)) (G.symm ∘ Φ) l c F := by
  let S := Φ ⁻¹' (G '' xyCircle 1)
  have hm : (∀ x ∈ Parent, x ∈ S ↔ Square x) ∨
      (∀ x ∈ Parent, x ∈ S ↔ x ∈ line 0 k) := by
    unfold incoming at given
    split at given
    · rename_i hn
      left
      intro y _
      obtain ⟨x,rfl⟩ := emb.surjective y
      unfold S
      rw [mem_preimage,eq,hn,pow_zero,one_smul,given.1,given.2]
      rfl
    · right
      intro y hy
      obtain ⟨x,rfl⟩ := emb.surjective y
      have hs : (∑ i, (x i - (0:Space) i)^2) ≤ 1 := by
        rw [d0]
        rw [Parent,mem_ball,dist_zero_right] at hy
        nlinarith [norm_nonneg (emb x)]
      unfold S
      rw [mem_preimage,eq,given x hs,on_axis]
      rfl
  obtain ⟨ht,hg,hu⟩ := setup S hm
  exact many fin (fun c h => (hc _ h).1) sep (G.symm.continuous.comp Φ.continuous)
    hl ht hg (fun c h => hu c (hc _ h))


set_option maxHeartbeats 1400000 in
lemma finish : H2 := by
  classical
  delta H2
  intro ε ρ' β' k' d B straight C hC hsep n G f hf hin
  obtain ⟨Φ,hΦ,hbox⟩ := coord n f hf
  change incoming n G f at hin

  -- Pass from the squared coordinate tests to the metric used by route.
  let D : Set E := emb '' (C : Set Space)
  have fin : D.Finite := C.finite_toSet.image emb
  have far (x y : Space) {r : ℝ} (hr : 0 ≤ r)
      (h : r^2 < d x y) : r < dist (emb x) (emb y) :=
    lt_of_not_ge fun he => (not_le.mpr h) ((ball_sq x y hr).mpr he)
  have hclear : ∀ c ∈ D, Clear c := by
    rintro _ ⟨c,hc,rfl⟩
    obtain ⟨hn,hp,hm⟩ := hC c hc
    have hr : 0 ≤ ρ := by norm_num [ρ,e]
    have ht : 0 ≤ 10*e := mul_nonneg (by norm_num) ep.le
    refine ⟨?_,far c (ρ • k0) ht hp,far c (-ρ • k0) ht hm⟩
    apply (sq_le_sq₀ (norm_nonneg _) hr).mp
    rw [← d0]
    exact hn
  have sep : ∀ c ∈ D, ∀ a ∈ D, c ≠ a → 5*e < dist c a := by
    rintro _ ⟨c,hc,rfl⟩ _ ⟨a,ha,rfl⟩ h
    have ht : 0 ≤ 5*e := mul_nonneg (by norm_num) ep.le
    exact far c a ht (hsep c hc a ha (fun he => h (congrArg emb he)))
  let l : ℝ := 32*(1/2 : ℝ)^(n+1)
  have hl : 0 < l := by unfold l; positivity
  obtain ⟨_,⟨T,cf,ci,h0,off,trc,rfl⟩,hdone⟩ := route Φ hΦ hin D fin hclear sep hl

  -- Conjugate the path. The same inverse formula transfers both curve
  -- membership and the diameter estimate in the original product metric.
  let J : I → Space ≃ₜ Space := fun t => (Φ.symm.trans (T t)).trans Φ
  let K := G.trans (J 1)
  have act (t : I) (x : E) : J t (Φ x) = Φ (T t x) := by
    change Φ (T t (Φ.symm (Φ x))) = _
    rw [Homeomorph.symm_apply_apply]
  have inv (x : E) : K.symm (Φ x) = G.symm (Φ ((T 1).symm x)) := by
    change G.symm (Φ ((T 1).symm (Φ.symm (Φ x)))) = _
    rw [Homeomorph.symm_apply_apply]
  have im (x : E) : Φ x ∈ K '' xyCircle 1 ↔
      x ∈ T 1 '' (Φ ⁻¹' (G '' xyCircle 1)) := by
    simp only [Homeomorph.image_eq_preimage_symm,mem_preimage,inv]

  -- Keep the ball equation for arbitrary radii alongside the H2 data.
  have hpick (i : D) : ∃ g : Space → Space,
      (∀ r : ℝ, 0 ≤ r → ∀ x : E, Φ x ∈ box (n+1) g r ↔ dist x i.val ≤ r*e) ∧
      IsRigidMotion g ∧ box (n+1) g 1 ⊆ box n f 1 ∧ straight (n+1) K g ∧
      ∀ x ∈ box (n+1) g 1, ∀ y ∈ box (n+1) g 1, dist (K.symm x) (K.symm y) ≤ l := by
    obtain ⟨v,hv,hline,hdist⟩ := hdone _ i.property
    obtain ⟨g,hg,gb,ga⟩ := child hf Φ hΦ hv i.val
    have inside (x : E) (hx : Φ x ∈ box (n+1) g 1) : x ∈ closedBall i.val e := by
      have h := (gb 1 zero_le_one x).mp hx
      rw [one_mul] at h
      exact mem_closedBall.mpr h
    refine ⟨g,gb,hg,?_,?_,?_⟩
    · intro x hx
      obtain ⟨a,rfl⟩ := Φ.surjective x
      have ha := incl (hclear _ i.property).1 (cover i.val (inside a hx))
      rw [Parent,mem_ball,dist_zero_right] at ha
      exact (hbox 1 zero_le_one a).mpr ha.le
    · intro x hx
      obtain ⟨y,hy,_,he⟩ := ga x
      have hy' : y ∈ closedBall i.val e := by
        apply inside
        rw [← hy]
        exact ⟨x,by change d x 0 ≤ (1:ℝ)^2; rw [one_pow]; exact hx,rfl⟩
      change g (e^(n+1) • x) ∈ K '' xyCircle 1 ↔ _
      rw [hy,im,hline y hy']
      exact he
    · intro x hx y hy
      obtain ⟨a,rfl⟩ := Φ.surjective x
      obtain ⟨b,rfl⟩ := Φ.surjective y
      rw [inv,inv]
      exact hdist a (inside a hx) b (inside b hy)

  choose g hg using hpick
  have : Finite D := fin.to_subtype
  have ct : Continuous (fun z : I × Space => (z.1,Φ.symm z.2)) :=
    continuous_fst.prodMk (Φ.symm.continuous.comp continuous_snd)
  refine ⟨J,range g,Φ.continuous.comp (cf.comp ct),Φ.continuous.comp (ci.comp ct),
    ?_,?_,?_,finite_range g,?_,?_,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := Φ.surjective x
    rw [act,h0]
  · intro t x hx
    obtain ⟨y,rfl⟩ := Φ.surjective x
    have hn : y ∉ Parent := by
      intro hy
      rw [Parent,mem_ball,dist_zero_right] at hy
      exact hx ((hbox 1 zero_le_one y).mpr hy.le)
    rw [act,off t y hn]
  · intro t x hx
    obtain ⟨y,rfl⟩ := Φ.surjective x
    rw [act]
    rcases trc t y hx with h|h
    · rw [Core,mem_closedBall,dist_zero_right] at h
      exact Or.inl ((hbox β bp.le _).mpr h)
    · exact Or.inr (congrArg Φ h)
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hne
    change Disjoint (box (n+1) (g i) 1) (box (n+1) (g j) 1)
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨y,rfl⟩ := Φ.surjective x
    have hi := ((hg i).1 1 zero_le_one y).mp hx
    have hj := ((hg j).1 1 zero_le_one y).mp hy
    rw [one_mul] at hi hj
    have hs := sep _ i.property _ j.property (fun h => hne (congrArg g (Subtype.ext h)))
    linarith only [dist_triangle_left i.val j.val y,hi,hj,hs,ep]
  · rintro _ ⟨i,rfl⟩
    exact (hg i).2
  · intro c hc y hy
    let i : D := ⟨emb c,c,hc,rfl⟩
    refine mem_iUnion₂.mpr ⟨g i,mem_range_self i,?_⟩
    have h := ((hg i).1 β bp.le (emb y)).mpr ((ball_sq y c (mul_nonneg bp.le ep.le)).mp hy)
    rw [hΦ] at h
    exact h

end
end Thread

theorem H2_holds : H2 := Thread.finish

end OMA.R_wp_borromean_rings_R1

theorem OMA.solution : OMA.R_wp_borromean_rings_R1.H2 := OMA.R_wp_borromean_rings_R1.H2_holds
