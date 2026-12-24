import OMAStatements.S_mo_97522

open OMA.S_mo_97522 Set
noncomputable section
namespace Obstruction

/- Counterexample in real dimension four

Source of the question and definitions: MathOverflow 97522, "Constructible
fans", and OMAStatements.S_mo_97522. The proof uses Mathlib's linear algebra
of cones and independent families, elementary topology of convex sets,
finite set arithmetic and simplicial complex operations.

In an affine three-space take short segments in two parallel planes.
Prescribe every tetrahedron spanned by a segment in each plane. We use
their homogeneous coordinates in V. The proof has four parts.

* 'complete' extends a finite family of independent, pairwise separated
  simplices to a complete fan while preserving the given simplices.
  'allBuilt' translates the proposed universal assertion to this setting.
* At any node of a construction, the link around an edge is connected.
  In the plane transverse to this edge, each absent tetrahedron blocks
  a direction. Thus two present tetrahedra cannot alternate with two
  absent ones in the circular order ('ordered').
* 'makeTet' realizes the required tetrahedra. The segment centers in
  each layer are on a parabola. Viewed from a segment of parameter k
  in the other layer, their order is given by t² - kt.
* Use 32 groups per layer with many choices of k in each group. Every
  pair of groups can exchange positions without changing comparisons
  with other groups. The two layers impose this restriction on rows and
  columns simultaneously. 'gap' bounds the possible counts at a node
  among 32 × 32 representative tetrahedra, and 'tiny' rules out a root
  containing all of them.
-/

private abbrev V := Fin 4 → ℝ
private abbrev L := V →ₗ[ℝ] ℝ
private abbrev cone (s : Set V) := PointedCone.hull ℝ s

private lemma cm {s t : Set V} (h : s ⊆ t) : cone s ≤ cone t :=
  Submodule.span_mono h

private lemma nn {s : Set V} {f : L} (h : ∀ v ∈ s, 0 ≤ f v)
    {x : V} (hx : x ∈ cone s) : 0 ≤ f x := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact add_nonneg hx hy
  | smul c x _ hx =>
    change 0 ≤ f ((c : ℝ) • x)
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg c.property hx

private lemma van {s : Set V} {f : L} (h : ∀ v ∈ s, f v = 0)
    {x : V} (hx : x ∈ cone s) : f x = 0 :=
  ((Submodule.span_le (p := LinearMap.ker f)).mpr (fun v hv => h v hv))
    (PointedCone.hull_le_span ℝ _ hx)

private lemma coord {s : Set V} (h : LinearIndepOn ℝ id s) {v : V} (hv : v ∈ s) :
    ∃ f : L, f v = 1 ∧ ∀ w ∈ s, w ≠ v → f w = 0 := by
  obtain ⟨g, hg, hk⟩ := Submodule.exists_le_ker_of_notMem (h.notMem_span hv)
  change g v ≠ 0 at hg
  refine ⟨(g v)⁻¹ • g, by simp [hg], fun w hw hne => ?_⟩
  have he : g w = 0 := hk (Submodule.subset_span ⟨w, ⟨hw, hne⟩, rfl⟩)
  simp [he]

/-- The minimal positive support assigned by a triangulation at a point. -/
private structure Good (p : V → Set V) (x : V) : Prop where
  cov : x ∈ cone (p x)
  ind : LinearIndepOn ℝ id (p x)
  sub : ∀ s ⊆ p x, ∀ z ∈ cone s, p z ⊆ s

private lemma Good.pos {p : V → Set V} {x : V} (h : Good p x) {f : L}
    (hf : ∀ v ∈ p x, 0 ≤ f v) {v : V} (hv : v ∈ p x) (hp : 0 < f v) : 0 < f x := by
  by_contra! he
  let s := {w ∈ p x | f w = 0}
  have hh (y : V) (hy : y ∈ cone (p x)) : f y ≤ 0 → y ∈ cone s := by
    induction hy using Submodule.span_induction with
    | mem y hy => exact fun hle => PointedCone.subset_hull ⟨hy, le_antisymm hle (hf y hy)⟩
    | zero => exact fun _ => Submodule.zero_mem _
    | add a b ha hb ia ib =>
      rw [map_add]
      intro hle
      exact Submodule.add_mem _ (ia (by linarith [nn hf hb])) (ib (by linarith [nn hf ha]))
    | smul c y _ ih =>
      change f ((c : ℝ) • y) ≤ 0 → (c : ℝ) • y ∈ cone s
      rw [map_smul, smul_eq_mul]
      rcases c.property.eq_or_lt with hc | hc
      · simp [← hc]
      intro hle
      exact PointedCone.smul_mem _ hc.le (ih (nonpos_of_mul_nonpos_right hle hc))
  exact hp.ne' (h.sub s (fun _ a => a.1) x (hh x h.cov he) hv).2

private lemma Good.more {p : V → Set V} {x : V} (h : Good p x)
    {z : V} (hz : z ∈ cone (p x)) (hc : x + z ∈ cone (p (x+z))) : p x ⊆ p (x+z) := by
  intro v hv
  by_contra he
  obtain ⟨f, hf, hf'⟩ := coord h.ind hv
  have hn (w) (hw : w ∈ p x) : 0 ≤ f w := by
    by_cases e : w = v
    · rw [e, hf]; exact zero_le_one
    exact (hf' w hw e).ge
  have hp := h.pos hn hv (by rw [hf]; exact zero_lt_one)
  have hs := h.sub _ (Subset.refl _) _ (Submodule.add_mem _ h.cov hz)
  have hh : f (x+z) = 0 := van (fun w hw => hf' w (hs hw) (by rintro rfl; contradiction)) hc
  rw [map_add] at hh
  linarith [nn hn hz]

private def remv (t : V → ℝ) (u x : V) := x - max (t x) 0 • u

private def liftP (p : V → Set V) (t : V → ℝ) (u x : V) : Set V :=
  if 0 < t x then insert u (p (remv t u x)) else p x

private lemma splitCone {s : Set V} {u z : V} (hz : z ∈ cone (insert u s)) :
    ∃ a : ℝ, 0 ≤ a ∧ ∃ w ∈ cone s, z = a • u + w := by
  obtain ⟨a,w,hw,e⟩ := Submodule.mem_span_insert.mp hz
  exact ⟨a.val, a.property, w, hw, e⟩

private lemma goodLift {p : V → Set V} {t : V → ℝ} {u x : V}
    (shift : ∀ z a, t (a • u + z) = a + t z)
    (hy : Good p (remv t u x))
    (hout : ∀ z ∈ cone (p (remv t u x)), t z ≤ 0)
    (hin : 0 < t x → ∃ f : L, f u = 1 ∧
      (∀ v ∈ p (remv t u x), f v = 0) ∧ (∀ z ∈ cone (p (remv t u x)), t z = 0)) :
    Good (liftP p t u) x := by
  by_cases ht : 0 < t x
  case neg =>
    have he : remv t u x = x := by simp [remv, max_eq_right (not_lt.mp ht)]
    rw [he] at hy hout
    constructor
    · simpa [liftP, ht] using hy.cov
    · simpa [liftP, ht] using hy.ind
    intro s hs z hz
    simp only [liftP, if_neg ht] at hs
    simpa [liftP, not_lt.mpr (hout z (cm hs hz))] using hy.sub s hs z hz
  obtain ⟨f,hf,hvan,hz⟩ := hin ht
  let y := remv t u x
  have ee : liftP p t u x = insert u (p y) := if_pos ht
  constructor
  · rw [ee]
    have eq : x = t x • u + y := by
      unfold y remv
      rw [max_eq_left ht.le, add_sub_cancel]
    exact eq.symm ▸ (show t x • u + y ∈ cone (insert u (p y)) from
      Submodule.add_mem _ (PointedCone.smul_mem _ ht.le (PointedCone.subset_hull (mem_insert _ _)))
        (cm (subset_insert _ _) hy.cov))
  · rw [ee]
    apply hy.ind.insert
    rw [image_id]
    intro hu
    have hh : f u = 0 := ((Submodule.span_le (p := LinearMap.ker f)).mpr (fun v hv => hvan v hv)) hu
    linarith
  intro s hs z hm
  rw [ee] at hs
  have hss : s \ {u} ⊆ p y := by
    intro w hw
    exact (mem_insert_iff.mp (hs hw.1)).resolve_left hw.2
  by_cases hu : u ∈ s
  · obtain ⟨a,ha,w,hw,rfl⟩ := splitCone (s := s \ {u}) (u := u)
      (cm (by intro i hi; by_cases e : i = u; exact Or.inl e; exact Or.inr ⟨hi,e⟩) hm)
    have he : t (a • u + w) = a := by rw [shift, hz w (cm hss hw), add_zero]
    have hp := (hy.sub _ hss w hw).trans (sdiff_subset : s \ {u} ⊆ s)
    rcases ha.eq_or_lt with rfl | ha
    · rw [liftP, if_neg (by rw [he]; exact lt_irrefl _), zero_smul, zero_add]; exact hp
    rw [liftP, if_pos (he.symm ▸ ha : 0 < t (a • u + w)), remv, he, max_eq_left ha.le,
      add_sub_cancel_left]
    exact insert_subset hu hp
  · have hsp : s ⊆ p y := fun i hi => hss ⟨hi, by rintro (rfl : i = u); contradiction⟩
    rw [liftP, if_neg (not_lt.mpr (hout z (cm hsp hm)))]
    exact hy.sub _ hsp z hm


private def region (Q : Set L) := {x : V | ∀ f ∈ Q, 0 ≤ f x}

private lemma roof {A : Set (Set L)} {u : V} (hA : A.Finite) (hne : A.Nonempty)
    (hq : ∀ Q ∈ A, Q.Finite ∧ Q.Nonempty ∧ ∀ f ∈ Q, f u = 1) :
    ∃ t : V → ℝ, (∀ z (a : ℝ), t (a • u + z) = a + t z) ∧
      (∀ z, ∃ Q ∈ A, (∃ f ∈ Q, f z = t z) ∧ ∀ f ∈ Q, t z ≤ f z) ∧
      ∀ z, ∀ Q ∈ A, ∃ f ∈ Q, f z ≤ t z := by
  have aux (z : V) (q : ↥A) := Set.exists_min_image _ (fun f : L => f z)
    (hq _ q.property).1 (hq _ q.property).2.1
  choose g hg hg' using aux
  let := hA.fintype
  let : Nonempty ↥A := hne.to_subtype
  choose b hb using fun z => Finite.exists_max fun q => g z q z
  let t := fun z => g z (b z) z
  have lo z : ∀ f ∈ (b z).val, t z ≤ f z := hg' z (b z)
  have hi z Q (hQ : Q ∈ A) : ∃ f ∈ Q, f z ≤ t z :=
    ⟨_, hg z ⟨Q,hQ⟩, hb z ⟨Q,hQ⟩⟩
  refine ⟨t, ?_, fun z => ⟨_, (b z).property, ⟨_, hg z (b z), rfl⟩, lo z⟩, hi⟩
  intro z a
  obtain ⟨f,hf,hf'⟩ := hi z _ (b (a • u + z)).property
  obtain ⟨g,hg,hg'⟩ := hi (a • u + z) _ (b z).property
  have hl := lo (a • u + z) f hf
  rw [map_add, map_smul, (hq _ (b _).property).2.2 _ hf, smul_eq_mul, mul_one] at hl
  rw [map_add, map_smul, (hq _ (b _).property).2.2 _ hg, smul_eq_mul, mul_one] at hg'
  linarith [lo z g hg]

private lemma remshift {t : V → ℝ} {u : V} (hs : ∀ z (a : ℝ), t (a • u + z) = a + t z)
    (x : V) : t (remv t u x) = t x - max (t x) 0 := by
  rw [remv, sub_eq_add_neg, add_comm, ← neg_smul, hs, add_comm, sub_eq_add_neg]

private def act (F : Set L) (x : V) := {f ∈ F | 0 < f x}

private def Bdd (p : V → Set V) := ∃ s : Set V, s.Finite ∧ ∀ x, p x ⊆ s

private lemma bLift {p : V → Set V} (h : Bdd p) (t : V → ℝ) (u : V) :
    Bdd (liftP p t u) := by
  obtain ⟨s,hs,hp⟩ := h
  refine ⟨insert u s, hs.insert _, fun x => ?_⟩
  unfold liftP
  split
  · exact insert_subset_insert (hp _)
  · exact (hp _).trans (subset_insert _ _)

/- Triangulate an arrangement by peeling off one direction in a maximal
sign cell. Subtraction of that direction ends on a lower sign cell. -/
private lemma arr (F : Set L) (hf : F.Finite) (hn : ∀ f ∈ F, -f ∈ F)
    (hz : ∀ x, act F x = ∅ → x = 0) (D : Set (Set L)) (hd : D.Finite)
    (hdown : ∀ a, act F a ∈ D → ∀ b, act F b ⊆ act F a → act F b ∈ D) :
    ∃ p, Bdd p ∧ ∀ x, act F x ∈ D → Good p x ∧ ∀ y ∈ p x, act F y ⊆ act F x := by
  by_cases he : ∃ x, act F x ∈ D ∧ (act F x).Nonempty
  case neg =>
    refine ⟨fun _ => ∅, ⟨∅, finite_empty, fun _ => Subset.rfl⟩, fun x hx => ?_⟩
    have h0 := hz x (not_nonempty_iff_eq_empty.mp fun h => he ⟨x,hx,h⟩)
    subst x
    exact ⟨⟨Submodule.zero_mem _, linearIndepOn_empty _ _, fun _ _ _ _ => empty_subset _⟩,
      by simp⟩
  obtain ⟨x₀,hx₀,hn₀⟩ := he
  obtain ⟨a, hxa, ⟨ha,u,rfl⟩, hmax⟩ :=
    (hd.inter_of_left (range (act F))).exists_le_maximal
      (a := act F x₀) ⟨hx₀, x₀, rfl⟩
  let D' := D \ {act F u}
  have hd' : D'.Finite := hd.sdiff
  have lt : D'.ncard < D.ncard :=
    ncard_lt_ncard ⟨sdiff_subset, fun e => (e ha).2 rfl⟩ hd
  obtain ⟨p,hp,hgood⟩ := arr F hf hn hz D' hd' (by
    intro a h b hba
    have hb := hdown _ h.1 _ hba
    refine ⟨hb, ?_⟩
    intro heq
    rw [show act F b = act F u from heq] at hba
    exact h.2 (Subset.antisymm (hmax ⟨h.1,a,rfl⟩ hba) hba))
  let norm := fun f : L => (f u)⁻¹ • f
  let Q := norm '' act F u
  have hq : Q.Finite ∧ Q.Nonempty ∧ ∀ f ∈ Q, f u = 1 := by
    refine ⟨(hf.sep _).image _, (hn₀.mono hxa).image _, ?_⟩
    rintro _ ⟨f,h,rfl⟩
    simp [norm,h.2.ne']
  obtain ⟨t,hs,hlo,hhi⟩ := roof (finite_singleton Q) (singleton_nonempty Q)
    (u := u) (by rintro _ (rfl : _ = Q); exact hq)
  have le (z : V) (f : L) (h : f ∈ act F u) : t z * f u ≤ f z := by
    obtain ⟨_,(rfl : _ = Q),_,hlo'⟩ := hlo z
    have := hlo' _ (mem_image_of_mem norm h)
    simpa [norm, ← div_eq_inv_mul, le_div_iff₀ h.2] using this
  have sub (z : V) (h : 0 < t z) : act F u ⊆ act F z :=
    fun f hf' => ⟨hf'.1, (mul_pos h hf'.2).trans_le (le z f hf')⟩
  have low (z : V) (h : t z ≤ 0) : ¬ act F u ⊆ act F z := by
    obtain ⟨_,⟨f,hf',rfl⟩,he'⟩ := hhi z Q rfl
    intro hsub
    exact (mul_pos (inv_pos.mpr hf'.2) (hsub hf').2).not_ge (he'.trans h)
  refine ⟨_, bLift hp t u, fun x hx => ?_⟩
  let y := remv t u x
  have hty : t y = t x - max (t x) 0 := remshift hs x
  have hno := low y (by rw [hty]; exact sub_nonpos.mpr (le_max_left _ _))
  have hem : 0 < t x → act F x ⊆ act F u :=
    fun h => hmax ⟨hx,x,rfl⟩ (sub x h)
  have hyx : act F y ⊆ act F x := by
    by_cases ht : 0 < t x
    case neg => simp [y,remv,max_eq_right (not_lt.mp ht)]
    have aux (f : L) (h : f ∈ F) : f y ≤ 0 ∨ 0 < f x := by
      by_cases ha' : 0 < f u
      · exact Or.inr ((sub x ht ⟨h,ha'⟩).2)
      by_cases hb : 0 < (-f) u
      · have hle := le x (-f) ⟨hn f h,hb⟩
        simp only [LinearMap.neg_apply] at hle
        left
        rw [show y = x - t x • u by simp [y,remv,max_eq_left ht.le],
          map_sub, map_smul, smul_eq_mul]
        linarith
      simp only [LinearMap.neg_apply] at hb
      have h0 : f u = 0 := by linarith
      simp only [y, remv, map_sub, map_smul, h0, smul_zero, sub_zero]
      exact le_or_gt _ _
    exact fun f h => ⟨h.1,(aux f h.1).resolve_left h.2.not_ge⟩
  obtain ⟨hg,hsg⟩ := hgood y ⟨hdown _ hx _ hyx, fun eq => hno (subset_of_eq eq.symm)⟩
  have keep (z : V) (hz' : z ∈ cone (p y)) : act F z ⊆ act F y := by
    intro f h
    by_contra he
    have hh := nn (f := -f) (fun w hw => show 0 ≤ (-f) w from
      neg_nonneg.mpr (not_lt.mp (fun h' => he (hsg w hw ⟨h.1,h'⟩)))) hz'
    exact h.2.not_ge (neg_nonneg.mp hh)
  have hout z h := not_lt.mp (fun ht => hno ((sub z ht).trans (keep z h)))
  refine ⟨goodLift hs hg hout ?_, ?_⟩
  · intro ht
    have hy0 : t y = 0 := by rw [hty, max_eq_left ht.le, sub_self]
    have ha' (z) (h : z ∈ cone (p y)) (g) (hg' : g ∈ Q) : 0 ≤ g z := by
      obtain ⟨f,hf',rfl⟩ := hg'
      change 0 ≤ (f u)⁻¹ * f z
      apply mul_nonneg (inv_nonneg.mpr hf'.2.le)
      by_contra! hn'
      have hn'' := hem ht (hyx (keep z h ⟨hn _ hf'.1, neg_pos.mpr hn'⟩))
      exact hf'.2.not_ge (neg_nonneg.mp hn''.2.le)
    obtain ⟨_,⟨f,hf',rfl⟩,hmin⟩ := hhi y Q rfl
    refine ⟨norm f,hq.2.2 _ (mem_image_of_mem norm hf'), ?_, ?_⟩
    · intro w hw
      have nn' w hw := ha' w (PointedCone.subset_hull hw) _ (mem_image_of_mem norm hf')
      exact le_antisymm (not_lt.mp (fun h => (hg.pos nn' hw h).not_ge
        (hmin.trans hy0.le))) (nn' w hw)
    · intro z h
      obtain ⟨g,hg',hle⟩ := hhi z Q rfl
      exact le_antisymm (hout z h) ((ha' z h g hg').trans hle)
  · intro w hw
    unfold liftP at hw
    split at hw
    next ht =>
      rcases mem_insert_iff.mp hw with rfl | hh
      · exact sub x ht
      · exact (hsg _ hh).trans hyx
    next ht =>
      exact (hgood x ⟨hx, fun eq => low x (not_lt.mp ht) (subset_of_eq eq.symm)⟩).2 w hw
termination_by D.ncard



private def sep (s b : Set V) :=
  ∃ f : L, (∀ v ∈ s, 0 ≤ f v ∧ (v ∉ b → 0 < f v)) ∧
    (∀ v ∈ b, f v ≤ 0 ∧ (v ∉ s → f v < 0))

private def safe (s : Set V) (Q : Set L) :=
  ∃ f : L, (∀ v ∈ s, 0 ≤ f v ∧ (v ∉ region Q → 0 < f v)) ∧
    ∀ x ∈ region Q, f x ≤ 0

private lemma adjust {s : Set V} (hs : s.Finite) (f g : L)
    (hf : ∀ v ∈ s, 0 ≤ f v ∧ (f v = 0 → 0 ≤ g v)) :
    ∃ c : ℝ, 0 < c ∧ ∀ v ∈ s, 0 ≤ (g + c • f) v := by
  obtain ⟨a,ha⟩ := (hs.image (fun v => -g v / f v)).bddAbove
  refine ⟨max a 1, zero_lt_one.trans_le (le_max_right _ _), fun v hv => ?_⟩
  have hb : -g v / f v ≤ max a 1 := (ha (mem_image_of_mem _ hv)).trans (le_max_left _ _)
  rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rcases (hf v hv).1.eq_or_lt with e | e
  · rw [← e, mul_zero, add_zero]; exact (hf v hv).2 e.symm
  linarith [(div_le_iff₀ e).mp hb]

private def allowed (u : V) (s : Set V) := {f : L | f u = 1 ∧ ∀ v ∈ s, 0 ≤ f v}

private lemma forFace {u : V} {s b : Set V} (hu : u ∈ s) (hs : s.Finite)
    (hi : LinearIndepOn ℝ id b) (h : sep s b) :
    ∃ f ∈ allowed u s, ∀ v ∈ b, v ≠ u → f v ≤ 0 ∧ (v ∉ s → f v < 0) := by
  obtain ⟨g,hg,hg'⟩ := h
  by_cases hb : u ∈ b
  · have h0 := le_antisymm (hg' u hb).1 (hg u hu).1
    obtain ⟨l,hl,hl'⟩ := coord hi hb
    obtain ⟨c,hc,hpos⟩ := adjust hs g l (by
      intro v hv
      refine ⟨(hg _ hv).1, fun he => ?_⟩
      by_cases e : v = u
      · rw [e, hl]; exact zero_le_one
      exact (hl' _ (by by_contra hn; exact (hg _ hv).2 hn |>.ne' <| he) e).ge)
    refine ⟨l+c • g, ⟨by simp [hl,h0], hpos⟩, fun v hv he => ?_⟩
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hl' v hv he, zero_add]
    exact ⟨mul_nonpos_of_nonneg_of_nonpos hc.le (hg' _ hv).1, fun hn =>
      mul_neg_of_pos_of_neg hc ((hg' _ hv).2 hn)⟩
  · have hp := inv_pos.mpr ((hg u hu).2 hb)
    refine ⟨(g u)⁻¹ • g, ⟨by simp [((hg _ hu).2 hb).ne'], fun v hv =>
      mul_nonneg hp.le (hg v hv).1⟩, fun v hv _ =>
      ⟨mul_nonpos_of_nonneg_of_nonpos hp.le (hg' _ hv).1, fun hn =>
        mul_neg_of_pos_of_neg hp ((hg' _ hv).2 hn)⟩⟩

private lemma forWall {u : V} {s : Set V} {Q : Set L} (hu : u ∈ s) (hs : s.Finite)
    (h : safe s Q) (l : L) (hl : l ∈ Q) (hp : 0 < l u) :
    ∃ f ∈ allowed u s, ∀ x ∈ region Q, f x * l u ≤ l x := by
  obtain ⟨g,hg,hg'⟩ := h
  obtain ⟨c,hc,hpos⟩ := adjust hs g l (by
    intro v hv
    refine ⟨(hg v hv).1, fun he => ?_⟩
    have hm : v ∈ region Q := by by_contra hn; exact ((hg v hv).2 hn).ne' he
    exact hm _ hl)
  let k := l + c • g
  have hku : 0 < k u := add_pos_of_pos_of_nonneg hp (mul_nonneg hc.le (hg _ hu).1)
  refine ⟨(k u)⁻¹ • k, ⟨by simp [hku.ne'], fun v hv =>
    mul_nonneg (inv_pos.mpr hku).le (hpos _ hv)⟩, fun x hx => ?_⟩
  change (k u)⁻¹ * k x * l u ≤ l x
  rw [← div_eq_inv_mul, div_mul_eq_mul_div, div_le_iff₀ hku]
  exact (mul_le_mul_of_nonneg_right
    (show k x ≤ l x from add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos hc.le (hg' _ hx))) hp.le).trans
    (mul_le_mul_of_nonneg_left (show l u ≤ k u from le_add_of_nonneg_right
      (mul_nonneg hc.le (hg _ hu).1)) (hx _ hl))

private lemma collect {α : Type} {A : Set α} {S : Set L} {P : α → L → Prop}
    (hA : A.Finite) (h : ∀ a ∈ A, ∃ f ∈ S, P a f) :
    ∃ T ⊆ S, T.Finite ∧ ∀ a ∈ A, ∃ f ∈ T, P a f := by
  choose g hg hg' using fun a : ↥A => h _ a.property
  have : Finite ↥A := hA
  exact ⟨range g, range_subset_iff.mpr hg, finite_range _,
    fun a ha => ⟨_,mem_range_self (⟨a,ha⟩ : ↥A), hg' ⟨a,ha⟩⟩⟩

private structure Guards (u : V) (s : Set V) (A : Set (Set V)) (B : Set (Set L)) (Q : Set L) :
    Prop where
  fin : Q.Finite
  ok : Q ⊆ allowed u s
  faces : ∀ b ∈ A, ∃ f ∈ Q, ∀ v ∈ b, v ≠ u → f v ≤ 0 ∧ (v ∉ s → f v < 0)
  avoid : ∀ R ∈ B, u ∉ region R → ∃ f ∈ Q, ∀ x ∈ region R, f x ≤ 0
  walls : ∀ R ∈ B, ∀ l ∈ R, 0 < l u → ∃ f ∈ Q, ∀ x ∈ region R, f x * l u ≤ l x

private lemma guards {u : V} {s : Set V} {A : Set (Set V)} {B : Set (Set L)}
    (hu : u ∈ s) (hs : s.Finite) (ha : A.Finite) (hb : B.Finite)
    (hi : ∀ b ∈ A, LinearIndepOn ℝ id b) (hsep : ∀ b ∈ A, sep s b)
    (hc : ∀ R ∈ B, R.Finite ∧ safe s R) : ∃ Q, Guards u s A B Q := by
  obtain ⟨X,hx,fx,gx⟩ := collect ha (P := fun b f =>
    ∀ v ∈ b, v ≠ u → f v ≤ 0 ∧ (v ∉ s → f v < 0))
    (fun b h => forFace hu hs (hi b h) (hsep b h))
  obtain ⟨Y,hy,fy,gy⟩ := collect (hb.sep (fun R => u ∉ region R))
    (S := allowed u s) (P := fun R f => ∀ x ∈ region R, f x ≤ 0) (by
      rintro R ⟨h,h'⟩
      obtain ⟨g,hg,hg'⟩ := (hc _ h).2
      have hp := (hg _ hu).2 h'
      exact ⟨(g u)⁻¹ • g, ⟨by simp [hp.ne'], fun v hv =>
        mul_nonneg (inv_pos.mpr hp).le (hg v hv).1⟩, fun x hx' =>
        mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hp).le (hg' _ hx')⟩)
  let W := {p : Set L × L | p.1 ∈ B ∧ p.2 ∈ p.1 ∧ 0 < p.2 u}
  have hw : W.Finite := (hb.prod (hb.sUnion fun R h => (hc R h).1)).subset
    (fun p h => ⟨h.1, mem_sUnion.mpr ⟨_,h.1,h.2.1⟩⟩)
  obtain ⟨Z,hz,fz,gz⟩ := collect hw
    (P := fun p f => ∀ x ∈ region p.1, f x * p.2 u ≤ p.2 x)
    (fun p h => forWall hu hs (hc _ h.1).2 _ h.2.1 h.2.2)
  refine ⟨X ∪ Y ∪ Z, (fx.union fy).union fz, union_subset (union_subset hx hy) hz, ?_, ?_, ?_⟩
  · intro b h
    obtain ⟨f,hf,hh⟩ := gx b h
    exact ⟨f,Or.inl (Or.inl hf),hh⟩
  · intro R h h'
    obtain ⟨f,hf,hh⟩ := gy R ⟨h,h'⟩
    exact ⟨f,Or.inl (Or.inr hf),hh⟩
  · intro R h l h' hp
    obtain ⟨f,hf,hh⟩ := gz (R,l) ⟨h,h',hp⟩
    exact ⟨f,Or.inr hf,hh⟩


private def Fits (p : V → Set V) (B : Set (Set L)) :=
  ∀ Q ∈ B, ∀ x ∈ region Q, p x ⊆ region Q

private lemma outAux {p : V → Set V} (hg : ∀ x, Good p x) {y z : V}
    (hz : z ∈ cone (p y)) {Q : Set L} (hf : Q.Finite)
    (hp : ∀ x ∈ region Q, p x ⊆ region Q) (hpos : ∀ f ∈ Q, 0 < f z) :
    ∀ f ∈ Q, 0 < f y := by
  obtain ⟨a,ha⟩ := (hf.image fun f => -f y / f z).bddAbove
  let c := max a 1
  have hc : 0 < c := zero_lt_one.trans_le (le_max_right _ _)
  have hyz : y + c • z ∈ region Q := by
    intro f h
    have hh : -f y / f z ≤ c := (ha (mem_image_of_mem _ h)).trans (le_max_left _ _)
    rw [map_add,map_smul,smul_eq_mul]
    linarith [(div_le_iff₀ (hpos f h)).mp hh]
  have hs := ((hg y).more (PointedCone.smul_mem _ hc.le hz) (hg _).cov).trans (hp _ hyz)
  intro f h
  have hnn : ∀ v ∈ p y, 0 ≤ f v := fun v hv => hs hv f h
  by_contra! he
  have hh : f z = 0 := van (fun v hv => le_antisymm
    (not_lt.mp (fun ht => ((hg y).pos hnn hv ht).not_ge he)) (hnn _ hv)) hz
  exact (hpos f h).ne' hh

private lemma arrFull {B : Set (Set L)} (hb : B.Finite) (hf : ∀ R ∈ B, R.Finite) :
    ∃ p, Bdd p ∧ (∀ x, Good p x) ∧ Fits p B := by
  let H := (⋃₀ B) ∪ range (fun i : Fin 4 => (LinearMap.proj i : L))
  let F := H ∪ Neg.neg '' H
  have hH : H.Finite := (hb.sUnion hf).union (finite_range _)
  have hF := hH.union (hH.image Neg.neg)
  have hn : ∀ f ∈ F, -f ∈ F := by
    rintro f (h|⟨g,h,rfl⟩)
    · exact Or.inr (mem_image_of_mem _ h)
    · exact Or.inl (by simpa)
  have hz : ∀ x, act F x = ∅ → x = 0 := by
    intro x h
    have nn' (f : L) (hf' : f ∈ F) : f x ≤ 0 :=
      not_lt.mp (fun hp => notMem_empty _ (h ▸ (show f ∈ act F x from ⟨hf',hp⟩)))
    funext i
    have hi : (LinearMap.proj i : L) ∈ F := Or.inl (Or.inr (mem_range_self i))
    exact le_antisymm (nn' _ hi) (neg_nonpos.mp (nn' _ (hn _ hi)))
  obtain ⟨p,hp,hg⟩ := arr F hF hn hz _ hF.powerset (fun _ h _ e => e.trans h)
  have g x := hg x (show act F x ⊆ F from fun _ h => h.1)
  refine ⟨p,hp,fun x => (g x).1, fun Q hQ x hx v hv f hf' => ?_⟩
  by_contra! he
  have h : f ∈ F := Or.inl (Or.inl (mem_sUnion.mpr ⟨_,hQ,hf'⟩))
  exact (neg_pos.mp ((g x).2 _ hv ⟨hn _ h,neg_pos.mpr he⟩).2).not_ge (hx _ hf')

private lemma erased {u : V} {s b : Set V} (h : sep s b) :
    sep (s \ {u}) (b \ {u}) := by
  obtain ⟨f,hs,hb⟩ := h
  exact ⟨f, fun v hv => ⟨(hs _ hv.1).1,fun hn => (hs _ hv.1).2 (fun h => hn ⟨h,hv.2⟩)⟩,
    fun v hv => ⟨(hb _ hv.1).1,fun hn => (hb _ hv.1).2 (fun h => hn ⟨h,hv.2⟩)⟩⟩

private lemma preserve {u : V} {A : Set (Set V)} {B E : Set (Set L)}
    (hE : ∀ Q ∈ E, ∃ s ∈ A, u ∈ s ∧ Guards u s A B Q)
    (he : ∀ s ∈ A, u ∈ s → ∃ Q ∈ E, Guards u s A B Q)
    {t : V → ℝ} (hl : ∀ z, ∃ Q ∈ E, (∃ f ∈ Q, f z = t z) ∧ ∀ f ∈ Q, t z ≤ f z)
    (hh : ∀ z, ∀ Q ∈ E, ∃ f ∈ Q, f z ≤ t z) {p : V → Set V}
    (hf : Fits p (B ∪ E)) (hp : ∀ s ∈ A, ∀ x ∈ cone (s \ {u}), p x ⊆ s \ {u}) :
    Fits (liftP p t u) B ∧ ∀ s ∈ A, ∀ x ∈ cone s, liftP p t u x ⊆ s := by
  constructor
  · intro R hR x hx
    have hh' := hf R (Or.inl hR)
    rw [liftP]
    split
    case isFalse => exact hh' x hx
    next ht =>
      obtain ⟨Q,hQ,_,hmin⟩ := hl x
      obtain ⟨s,_,_,g⟩ := hE _ hQ
      refine insert_subset ?_ (hh' _ ?_)
      · by_contra hu
        obtain ⟨f,hf',hle⟩ := g.avoid R hR hu
        exact ht.not_ge ((hmin _ hf').trans (hle _ hx))
      · intro l hl'
        rw [remv,max_eq_left ht.le,map_sub,map_smul,smul_eq_mul]
        apply sub_nonneg.mpr
        rcases le_or_gt (l u) 0 with hn | hn
        · exact (mul_nonpos_of_nonneg_of_nonpos ht.le hn).trans (hx _ hl')
        obtain ⟨f,hf',hle⟩ := g.walls R hR l hl' hn
        exact (mul_le_mul_of_nonneg_right (hmin _ hf') hn.le).trans (hle x hx)
  · intro b hb x hx
    obtain ⟨Q,hQ,_,hmin⟩ := hl x
    obtain ⟨s,_,_,g⟩ := hE _ hQ
    obtain ⟨f,hf',hle⟩ := g.faces _ hb
    have hn (w : V) (hw : w ∈ cone (b \ {u})) : f w ≤ 0 :=
      neg_nonneg.mp (nn (f := -f) (fun v hv => neg_nonneg.mpr (hle _ hv.1 hv.2).1) hw)
    have hsm (w) hw := (hp b hb w hw).trans (sdiff_subset : b \ {u} ⊆ b)
    by_cases hu : u ∈ b
    · obtain ⟨a,ha,w,hw,ex⟩ := splitCone (s := b \ {u}) (u := u)
        (cm (by intro v hv; by_cases e : v = u; exact Or.inl e; exact Or.inr ⟨hv,e⟩) hx)
      have eq : t x = a := by
        apply le_antisymm ((hmin _ hf').trans ?_)
        · obtain ⟨R,hR,g'⟩ := he _ hb hu
          obtain ⟨l,hl',hh'⟩ := hh x R hR
          have hlb := g'.ok hl'
          apply le_trans _ hh'
          rw [ex,map_add,map_smul,hlb.1,smul_eq_mul,mul_one]
          exact le_add_of_nonneg_right (nn (fun v hv => hlb.2 v hv.1) hw)
        · rw [ex,map_add,map_smul,(g.ok hf').1,smul_eq_mul,mul_one]
          exact add_le_of_nonpos_right (hn _ hw)
      have r : remv t u x = w := by rw [remv,eq,max_eq_left ha,ex,add_sub_cancel_left]
      rw [liftP, r, eq]
      split
      · exact insert_subset hu (hsm w hw)
      next hh' =>
        have h0 : x = w := by rw [ex,le_antisymm (not_lt.mp hh') ha,zero_smul,zero_add]
        exact h0.symm ▸ hsm w hw
    have hx' : x ∈ cone (b \ {u}) := cm (by
      intro v hv; exact ⟨hv, by rintro (rfl : v = u); contradiction⟩) hx
    rw [liftP,if_neg (not_lt.mpr ((hmin _ hf').trans (hn _ hx')))]
    exact hsm x hx'


/- Complete a prescribed partial fan. Remove one vertex u, retaining
inequalities describing the sets above the graph of a piecewise linear
function along u. The boundary can then be coned back to u. -/
private lemma complete (A : Set (Set V)) (ha : A.Finite)
    (hs : ∀ s ∈ A, s.Finite) (hi : ∀ s ∈ A, LinearIndepOn ℝ id s)
    (hsep : ∀ s ∈ A, ∀ b ∈ A, sep s b)
    (B : Set (Set L)) (hb : B.Finite) (hfin : ∀ R ∈ B, R.Finite)
    (hc : ∀ s ∈ A, ∀ R ∈ B, safe s R) :
    ∃ p, Bdd p ∧ (∀ x, Good p x) ∧ Fits p B ∧
      ∀ s ∈ A, ∀ x ∈ cone s, p x ⊆ s := by
  by_cases hne : (⋃₀ A).Nonempty
  case neg =>
    obtain ⟨p,hp,hg,hf⟩ := arrFull hb hfin
    refine ⟨p,hp,hg,hf, fun s h x hx => ?_⟩
    have h0 : s ⊆ p x := fun _ hv => (hne ⟨_,mem_sUnion.mpr ⟨s,h,hv⟩⟩).elim
    exact (hg x).sub _ h0 x hx
  obtain ⟨u,hu⟩ := hne
  let C := {s ∈ A | u ∈ s}
  choose q g using fun s : ↥C => guards s.property.2 (hs _ s.property.1) ha hb hi
    (hsep _ s.property.1) (fun R h => ⟨hfin _ h,hc _ s.property.1 _ h⟩)
  let E := range q
  have hE : ∀ Q ∈ E, ∃ s ∈ A, u ∈ s ∧ Guards u s A B Q := by
    rintro _ ⟨s,rfl⟩
    exact ⟨_,s.property.1,s.property.2,g s⟩
  have he : ∀ s ∈ A, u ∈ s → ∃ Q ∈ E, Guards u s A B Q :=
    fun s h h' => ⟨_,mem_range_self (⟨s,h,h'⟩ : ↥C),g ⟨s,h,h'⟩⟩
  have ef : E.Finite := by
    have : Finite ↥C := ha.sep _
    exact finite_range _
  have en : E.Nonempty := by
    obtain ⟨s,h,h'⟩ := mem_sUnion.mp hu
    exact ⟨_,mem_range_self (⟨s,h,h'⟩ : ↥C)⟩
  have eq (Q) (hQ : Q ∈ E) : Q.Finite ∧ Q.Nonempty ∧ ∀ f ∈ Q, f u = 1 := by
    obtain ⟨s,h,_,g'⟩ := hE _ hQ
    obtain ⟨f,hf,_⟩ := g'.faces _ h
    exact ⟨g'.fin, ⟨f,hf⟩, fun _ h' => (g'.ok h').1⟩
  obtain ⟨t,shift,lo,up⟩ := roof ef en eq
  let A' := (fun s => s \ {u}) '' A
  have dec : (⋃₀ A').ncard < (⋃₀ A).ncard := by
    apply ncard_lt_ncard _ (ha.sUnion hs)
    have h : ⋃₀ A' ⊆ (⋃₀ A) \ {u} := by
      intro v hv
      obtain ⟨_,⟨s,h,rfl⟩,hv'⟩ := mem_sUnion.mp hv
      exact ⟨mem_sUnion.mpr ⟨_,h,hv'.1⟩,hv'.2⟩
    exact ⟨h.trans sdiff_subset, fun hh => (h (hh hu)).2 rfl⟩
  have c' : ∀ s ∈ A', ∀ R ∈ B ∪ E, safe s R := by
    rintro _ ⟨b,hb',rfl⟩ R (hR|hR)
    · obtain ⟨f,hf,hf'⟩ := hc _ hb' _ hR
      exact ⟨f, fun v h => hf _ h.1,hf'⟩
    obtain ⟨s,_,_,g'⟩ := hE _ hR
    obtain ⟨f,hf,hl⟩ := g'.faces _ hb'
    refine ⟨-f, fun v hv => ⟨neg_nonneg.mpr (hl v hv.1 hv.2).1, fun hn =>
      neg_pos.mpr ((hl v hv.1 hv.2).2 (fun h => hn (fun _ h' => (g'.ok h').2 _ h)))⟩,
      fun x hx => neg_nonpos.mpr (hx _ hf)⟩
  obtain ⟨p,hp,hg,hf,hface⟩ := complete A' (ha.image _)
    (by rintro _ ⟨s,h,rfl⟩; exact (hs _ h).sdiff)
    (by rintro _ ⟨s,h,rfl⟩; exact (hi _ h).mono sdiff_subset)
    (by rintro _ ⟨s,h,rfl⟩ _ ⟨b,h',rfl⟩; exact erased (hsep _ h _ h')) _
    (hb.union ef) (by rintro R (h|h); exact hfin _ h; exact (eq _ h).1) c'
  refine ⟨_,bLift hp t u,fun x => ?_,preserve hE he lo up hf
    (fun _ h => hface _ (mem_image_of_mem _ h))⟩
  let y := remv t u x
  have ht : t y = t x - max (t x) 0 := remshift shift x
  have hty : t y ≤ 0 := ht.trans_le (sub_nonpos.mpr (le_max_left _ _))
  have hout (z) (hz : z ∈ cone (p y)) : t z ≤ 0 := by
    by_contra! h
    obtain ⟨Q,hQ,_,hl⟩ := lo z
    obtain ⟨f,hf',hfy⟩ := up y _ hQ
    exact (outAux hg hz (eq _ hQ).1 (hf _ (Or.inr hQ))
      (fun l hh => h.trans_le (hl _ hh)) f hf').not_ge (hfy.trans hty)
  refine goodLift shift (hg y) hout (fun hx => ?_)
  have ty : t y = 0 := by rw [ht,max_eq_left hx.le,sub_self]
  obtain ⟨Q,hQ,⟨f,hf',hfy⟩,hl⟩ := lo y
  have hpy := hf Q (Or.inr hQ) y (fun l hh => ty.ge.trans (hl l hh))
  refine ⟨f,(eq Q hQ).2.2 _ hf',fun v hv => le_antisymm (not_lt.mp (fun ht' =>
    ((hg y).pos (fun _ h => hpy h _ hf') hv ht').ne' (hfy.trans ty))) (hpy hv _ hf'), ?_⟩
  intro z hz
  obtain ⟨l,hl',hle⟩ := up z _ hQ
  exact le_antisymm (hout z hz) ((nn (fun v h => hpy h _ hl') hz).trans hle)
termination_by (⋃₀ A).ncard

decreasing_by exact dec

/- Use sets of actual generator vectors, including the empty face, in
the argument about construction trees. -/
private inductive Built : ℕ → Set (Set V) → Prop
  | atom {s : Set V} (h : s.Finite) : Built s.ncard (𝒫 s)
  | glue {n : ℕ} {C D : Set (Set V)}
    (l : Built (n+1) C) (r : Built (n+1) D) (i : Built n (C ∩ D)) : Built (n+1) (C ∪ D)

private def push {r : ℕ} (v : Fin r → V) (K : PreAbstractSimplicialComplex (Fin r)) :=
  (fun s : Finset (Fin r) => v '' (s : Set _)) '' (insert ∅ K.faces)

private lemma pushed {r n : ℕ} {v : Fin r → V} (hv : Function.Injective v)
    {K : PreAbstractSimplicialComplex (Fin r)} (h : Constructible n K) :
    Built n (push v K) := by
  classical
  induction h with
  | simplex a K ha =>
    have eq : push v K = 𝒫 (v '' (a : Set _)) := by
      ext s
      constructor
      · rintro ⟨b,hb,rfl⟩
        refine image_mono (Finset.coe_subset.mpr ?_)
        rw [ha] at hb
        rcases mem_insert_iff.mp hb with rfl | h'
        · exact Finset.empty_subset _
        exact h'.2
      · intro hs
        let b := Finset.univ.filter (fun i => v i ∈ s)
        have he : (b : Set (Fin r)) = v ⁻¹' s := by ext; simp [b]
        refine ⟨b,?_,by dsimp only; rw [he,image_preimage_eq_of_subset (hs.trans (image_subset_range _ _))]⟩
        rw [ha]
        rcases b.eq_empty_or_nonempty with h0 | hn
        · exact Or.inl h0
        refine Or.inr ⟨hn,Finset.coe_subset.mp ?_⟩
        rw [he]
        exact (preimage_mono hs).trans (preimage_image_eq _ hv).le
    rw [eq, ← Set.ncard_coe_finset a, ← Set.ncard_image_of_injective _ hv]
    exact .atom (a.finite_toSet.image _)
  | @union n K M l r i hl hr hi =>
    have inj : Function.Injective (fun s : Finset (Fin _ ) => v '' (s : Set _)) :=
      fun a b he => Finset.coe_injective (hv.image_injective he)
    have e1 : push v (K ⊓ M) = push v K ∩ push v M := by
      unfold push
      rw [← image_inter inj]
      congr 1
      ext a
      change (a = ∅ ∨ a ∈ K.faces ∧ a ∈ M.faces) ↔
        (a = ∅ ∨ a ∈ K.faces) ∧ (a = ∅ ∨ a ∈ M.faces)
      tauto
    have e2 : push v (K ⊔ M) = push v K ∪ push v M := by
      unfold push
      rw [← image_union]
      congr 1
      ext a
      change (a = ∅ ∨ a ∈ K.faces ∨ a ∈ M.faces) ↔
        (a = ∅ ∨ a ∈ K.faces) ∨ (a = ∅ ∨ a ∈ M.faces)
      tauto
    rw [e1] at hi
    rw [e2]
    exact .glue hl hr hi

private def allFaces (p : V → Set V) := {s : Set V | ∃ x, s ⊆ p x}

private lemma allBuilt (h : type_of% @OMA.S_mo_97522.main) {p : V → Set V}
    (hp : Bdd p) (hg : ∀ x, Good p x) : Built 4 (allFaces p) := by
  classical
  obtain ⟨s,hs,hsub⟩ := hp
  let W := ⋃ x, p x
  have hw : W.Finite := hs.subset (iUnion_subset hsub)
  let _ := hw.fintype
  let r := Fintype.card ↥W
  let e : Fin r ≃ ↥W := (Fintype.equivFin ↥W).symm
  let v := fun i => (e i).val
  have hv : Function.Injective v := Subtype.val_injective.comp e.injective
  have vw : W ⊆ range v := fun w hw' => ⟨e.symm ⟨w,hw'⟩, by simp [v]⟩
  let K : AbstractSimplicialComplex (Fin r) := {
    faces := {a | a.Nonempty ∧ v '' (a : Set _) ∈ allFaces p}
    isRelLowerSet_faces := by
      rintro a ⟨ha,x,hx⟩
      exact ⟨ha,fun _ h hb => ⟨hb,x,(image_mono (Finset.coe_subset.mpr h)).trans hx⟩⟩
    singleton_mem := by
      intro i
      obtain ⟨x,hx⟩ := mem_iUnion.mp (show v i ∈ W from (e i).property)
      exact ⟨Finset.singleton_nonempty _,x,by simpa using hx⟩ }
  have iff' (a : Finset (Fin r)) : a ∈ insert ∅ K.faces ↔ v '' (a : Set _) ∈ allFaces p := by
    constructor
    · rintro (rfl|h')
      · exact ⟨0,by simp⟩
      exact h'.2
    intro h'
    rcases a.eq_empty_or_nonempty with h0 | hn
    · exact Or.inl h0
    exact Or.inr ⟨hn,h'⟩
  have eq : push v K.toPreAbstractSimplicialComplex = allFaces p := by
    ext s'
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact (iff' _).mp ha
    intro h'
    have hr : s' ⊆ range v := by
      obtain ⟨x,hx⟩ := h'
      exact hx.trans ((subset_iUnion p x).trans vw)
    let a := (v ⁻¹' s').toFinite.toFinset
    have he : v '' (a : Set _) = s' := by unfold a; rw [Set.Finite.coe_toFinset, image_preimage_eq_of_subset hr]
    exact ⟨a,(iff' _).mpr (he.symm ▸ h'),he⟩
  rw [← eq]
  apply pushed hv
  apply h 4 r v K
  refine ⟨fun a ha => ?_,fun a ha b hb => ?_,fun x => ?_⟩
  · obtain ⟨x,hx⟩ := (iff' a).mp ha
    exact (linearIndepOn_iff_image hv.injOn).mpr ((hg x).ind.mono hx)
  · obtain ⟨x,hx⟩ := (iff' a).mp ha
    obtain ⟨y,hy⟩ := (iff' b).mp hb
    unfold faceCone
    rw [Finset.coe_inter,image_inter hv]
    refine le_antisymm (fun z hz => ?_) (le_inf (cm inter_subset_left) (cm inter_subset_right))
    exact cm (subset_inter ((hg x).sub _ hx z hz.1) ((hg y).sub _ hy z hz.2)) (hg z).cov
  · have hh : p x ∈ allFaces p := ⟨x,Subset.rfl⟩
    obtain ⟨a,ha,he⟩ := (show p x ∈ push v K.toPreAbstractSimplicialComplex from eq.symm ▸ hh)
    exact ⟨a,ha,by unfold faceCone; dsimp only at he; rw [he]; exact (hg x).cov⟩

private lemma present {A : Set (Set V)} {p : V → Set V}
    (hs : ∀ s ∈ A, s.Finite) (hi : ∀ s ∈ A, LinearIndepOn ℝ id s)
    (hg : ∀ x, Good p x) (hf : ∀ s ∈ A, ∀ x ∈ cone s, p x ⊆ s) :
    A ⊆ allFaces p := by
  intro s h
  let a := (hs s h).toFinset
  let x := ∑ v ∈ a, v
  have hx : x ∈ cone s := Submodule.sum_mem _ (fun v hv =>
    PointedCone.subset_hull ((hs s h).mem_toFinset.mp hv))
  refine ⟨x,fun v hv => ?_⟩
  by_contra hn
  obtain ⟨f,he,he'⟩ := coord (hi s h) hv
  have h0 : f x = 0 := van (fun w hw => he' w (hf _ h x hx hw)
    (by rintro rfl;contradiction)) (hg x).cov
  rw [show x = ∑ v ∈ a, v from rfl,map_sum,Finset.sum_eq_single_of_mem v
    ((hs _ h).mem_toFinset.mpr hv) (fun w hw => he' _ ((hs _ h).mem_toFinset.mp hw)),he] at h0
  exact one_ne_zero h0


private lemma Built.down {C : Set (Set V)} {n : ℕ} (h : Built n C)
    {s b : Set V} (hs : s ∈ C) (hb : b ⊆ s) : b ∈ C := by
  induction h with
  | atom _ => exact hb.trans hs
  | glue _ _ _ hl hr _ => exact Or.imp hl hr hs

private lemma Built.extend {C : Set (Set V)} {n : ℕ} (h : Built n C)
    {s : Set V} (hs : s ∈ C) : ∃ b ∈ C, s ⊆ b ∧ b.Finite ∧ b.ncard = n := by
  induction h with
  | @atom b hb => exact ⟨b,Subset.rfl,hs,hb,rfl⟩
  | glue _ _ _ hl hr _ =>
    rcases hs with hs|hs
    · obtain ⟨b,hb,h⟩ := hl hs
      exact ⟨b,Or.inl hb,h⟩
    obtain ⟨b,hb,h⟩ := hr hs
    exact ⟨b,Or.inr hb,h⟩

private def around (E : Set V) (C : Set (Set V)) :=
  {x : V | ∃ s ∈ C, E ⊆ s ∧ x ∈ cone s ∧ x ∉ Submodule.span ℝ E}

private lemma outsider {p : V → Set V} (hg : ∀ x, Good p x) {s E : Set V}
    (hs : s ∈ allFaces p) (he : E ⊆ s) {x : V} (hx : x ∈ cone s)
    (hn : x ∉ Submodule.span ℝ E) :
    ∃ f : L, (∀ v ∈ s, 0 ≤ f v) ∧ 0 < f x ∧ Submodule.span ℝ E ≤ LinearMap.ker f := by
  obtain ⟨y,hy⟩ := hs
  have hp := (hg y).sub _ hy x hx
  obtain ⟨v,hv,hv'⟩ := Set.not_subset.mp (show ¬ p x ⊆ E from fun h =>
    hn (PointedCone.hull_le_span ℝ _ (cm h (hg x).cov)))
  obtain ⟨f,hf,hf'⟩ := coord ((hg y).ind.mono hy) (hp hv)
  have hnn (w) (hw : w ∈ s) : 0 ≤ f w := by
    by_cases e : w = v
    · rw [e,hf]; exact zero_le_one
    exact (hf' _ hw e).ge
  exact ⟨f,hnn,(hg x).pos (fun _ h => hnn _ (hp h)) hv (by rw [hf]; exact zero_lt_one),
    Submodule.span_le.mpr (fun w hw => hf' _ (he hw) (by rintro rfl;contradiction))⟩

private lemma sector {p : V → Set V} (hg : ∀ x, Good p x) {s E : Set V}
    (hs : s ∈ allFaces p) (he : E ⊆ s) :
    Convex ℝ {x : V | x ∈ cone s ∧ x ∉ Submodule.span ℝ E} := by
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ a b ha hb hab
  refine ⟨Submodule.add_mem _ (PointedCone.smul_mem _ ha hx)
    (PointedCone.smul_mem _ hb hy), fun h => ?_⟩
  rcases ha.eq_or_lt with e | e
  · have eb : b = 1 := by linarith
    exact hy' (by simpa [← e, eb] using h)
  obtain ⟨f,hf,hfx,hk⟩ := outsider hg hs he hx hx'
  have hh : f (a • x + b • y) = 0 := hk h
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hh
  exact (add_pos_of_pos_of_nonneg (mul_pos e hfx) (mul_nonneg hb (nn hf hy))).ne' hh

private lemma Built.connected {C : Set (Set V)} {n : ℕ} (h : Built n C)
    {p : V → Set V} (hg : ∀ x, Good p x) (hc : C ⊆ allFaces p)
    {E : Set V} (he : E.ncard + 1 < n) : IsPreconnected (around E C) := by
  induction h with
  | @atom s hs =>
    by_cases e : E ⊆ s
    · have eq : around E (𝒫 s) = {x : V | x ∈ cone s ∧ x ∉ Submodule.span ℝ E} := by
        ext x
        exact ⟨by rintro ⟨b,hb,_,hx,hn⟩; exact ⟨cm hb hx,hn⟩,
          fun h => ⟨_,Subset.rfl,e,h⟩⟩
      rw [eq]
      exact (sector hg (hc (show s ∈ 𝒫 s from Subset.rfl)) e).isPreconnected
    have eq : around E (𝒫 s) = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro x ⟨b,hb,h' ,_⟩
      exact e (h'.trans hb)
    rw [eq]
    exact isPreconnected_empty
  | @glue n C D l r i hl hr _ =>
    have eq : around E (C ∪ D) = around E C ∪ around E D := by
      ext x
      constructor
      · rintro ⟨s,(h|h),hs⟩
        · exact Or.inl ⟨_,h,hs⟩
        exact Or.inr ⟨_,h,hs⟩
      rintro (⟨s,h,hs⟩|⟨s,h,hs⟩)
      · exact ⟨s,Or.inl h,hs⟩
      exact ⟨s,Or.inr h,hs⟩
    rw [eq]
    specialize hl (subset_union_left.trans hc) he
    specialize hr (subset_union_right.trans hc) he
    rcases (around E C).eq_empty_or_nonempty with h0|⟨_,s,hs,hes,_⟩
    · rwa [h0,empty_union]
    rcases (around E D).eq_empty_or_nonempty with h0|⟨_,t,ht,het,_⟩
    · rwa [h0,union_empty]
    obtain ⟨b,hb,heb,hbf,hbn⟩ := i.extend (show E ∈ C ∩ D from ⟨l.down hs hes,r.down ht het⟩)
    obtain ⟨v,hv,hv'⟩ := Set.not_subset.mp (show ¬ b ⊆ E from fun h' =>
      (by rw [Subset.antisymm heb h'] at he; omega))
    obtain ⟨x,hx⟩ := hc (Or.inl hb.1)
    have hnn : v ∉ Submodule.span ℝ E := by
      intro hn
      apply ((hg x).ind.mono hx).notMem_span hv
      rw [image_id]
      exact Submodule.span_mono (show E ⊆ b \ {v} from fun w hw => ⟨heb hw, by rintro (rfl : w = v);contradiction⟩) hn
    exact hl.union v ⟨b,hb.1,heb,PointedCone.subset_hull hv,hnn⟩
      ⟨b,hb.2,heb,PointedCone.subset_hull hv,hnn⟩ hr


private lemma diffSpan {s : Set V} {x : V} (h : x ∈ Submodule.span ℝ s) :
    ∃ y ∈ cone s, ∃ z ∈ cone s, x = y - z := by
  induction h using Submodule.span_induction with
  | mem x hx => exact ⟨x,PointedCone.subset_hull hx,0,Submodule.zero_mem _,(sub_zero _).symm⟩
  | zero => exact ⟨0,Submodule.zero_mem _,0,Submodule.zero_mem _,(sub_zero _).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    obtain ⟨c,hc,d,hd,rfl⟩ := hy
    exact ⟨_,Submodule.add_mem _ ha hc,_,Submodule.add_mem _ hb hd,by abel⟩
  | smul c x _ hx =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    rcases le_total 0 c with h|h
    · exact ⟨_,PointedCone.smul_mem _ h ha,_,PointedCone.smul_mem _ h hb,smul_sub _ _ _⟩
    exact ⟨_,PointedCone.smul_mem _ (neg_nonneg.mpr h) hb,_,
      PointedCone.smul_mem _ (neg_nonneg.mpr h) ha,by rw [smul_sub,neg_smul,neg_smul]; abel⟩

private structure Edge where
  a : V
  b : V

private def Edge.pts (e : Edge) : Set V := {e.a,e.b}
private def Edge.mid (e : Edge) := (2:ℝ)⁻¹ • (e.a + e.b)

private lemma Edge.inside (e : Edge) : e.mid ∈ cone e.pts :=
  PointedCone.smul_mem _ (by norm_num : (0:ℝ) ≤ 2⁻¹) (Submodule.add_mem _
    (PointedCone.subset_hull (mem_insert _ _)) (PointedCone.subset_hull (Or.inr rfl)))

private structure View (e : Edge) (f : Edge) (w z : L) (g : ℝ) : Prop where
  kw : ∀ v ∈ e.pts, w v = 0
  kz : ∀ v ∈ e.pts, z v = 0
  ker : ∀ v, w v = 0 → z v = 0 → v ∈ Submodule.span ℝ e.pts
  unit : ∀ v ∈ f.pts, w v = 1
  mid : z f.mid = g

private lemma unitMid {f : Edge} {w : L} (h : ∀ v ∈ f.pts, w v = 1) : w f.mid = 1 := by
  rw [Edge.mid,map_smul,map_add,h f.a (Or.inl rfl),h f.b (Or.inr rfl),smul_eq_mul]
  norm_num

/- A missing tetrahedron blocks the projected direction of the midpoint
of its opposite edge. -/
private lemma blockDir {C : Set (Set V)} {p : V → Set V} {e f : Edge}
    {w z : L} {g : ℝ} {x : V}
    (hc : Built 4 C) (hg : ∀ y, Good p y) (hsub : C ⊆ allFaces p)
    (hfull : e.pts ∪ f.pts ∈ allFaces p) (hm : e.pts ∪ f.pts ∉ C)
    (hv : View e f w z g) (hx : x ∈ around e.pts C)
    (hw : 0 < w x) (hz : z x = g * w x) : False := by
  obtain ⟨s,hs,hes,hxs,_⟩ := hx
  have hh : x - w x • f.mid ∈ Submodule.span ℝ e.pts := by
    apply hv.ker
    · rw [map_sub,map_smul,unitMid hv.unit,smul_eq_mul,mul_one,sub_self]
    rw [map_sub,map_smul,hv.mid,smul_eq_mul,hz,mul_comm,sub_self]
  obtain ⟨a,ha,b,hb,he⟩ := diffSpan hh
  have eq : w x • f.mid + a = x + b := by
    rw [sub_eq_sub_iff_add_eq_add] at he
    exact (add_comm _ _).trans he.symm
  let y := x + b
  have hy : p y ⊆ s := by
    obtain ⟨t,ht⟩ := hsub hs
    exact (hg t).sub _ ht _ (Submodule.add_mem _ hxs (cm hes hb))
  apply hm
  apply hc.down hs
  refine union_subset hes ?_
  obtain ⟨t,ht⟩ := hfull
  have ha' : a ∈ cone (e.pts ∪ f.pts) := cm subset_union_left ha
  have hy' : y ∈ cone (e.pts ∪ f.pts) := (show w x • f.mid + a = y from eq) ▸ Submodule.add_mem _
    (PointedCone.smul_mem _ hw.le (cm subset_union_right f.inside)) ha'
  have hp := (hg t).sub _ ht y hy'
  intro v h
  apply hy
  by_contra he'
  obtain ⟨l,hl,hl'⟩ := coord ((hg t).ind.mono ht) (show v ∈ e.pts ∪ f.pts from Or.inr h)
  have h0 : l y = 0 := van (fun u hu => hl' u (hp hu) (by rintro rfl; contradiction)) (hg y).cov
  have hn (u) (hu : u ∈ e.pts ∪ f.pts) : 0 ≤ l u := by
    by_cases h' : u = v
    · rw [h',hl];exact zero_le_one
    exact (hl' u hu h').ge
  have hpos : 0 < l f.mid := by
    rw [Edge.mid,map_smul,map_add,smul_eq_mul]
    apply mul_pos (by norm_num)
    rcases h with (rfl|h)
    · exact add_pos_of_pos_of_nonneg (hl.symm ▸ zero_lt_one)
        (hn _ (Or.inr (Or.inr rfl)))
    have h1 : l f.b = 1 := (show v = f.b from h) ▸ hl
    exact add_pos_of_nonneg_of_pos (hn _ (Or.inr (Or.inl rfl))) (by rw [h1];exact zero_lt_one)
  unfold y at h0
  rw [← eq,map_add,map_smul,smul_eq_mul] at h0
  exact (add_pos_of_pos_of_nonneg (mul_pos hw hpos) (nn hn ha')).ne' h0

private def between (x a b : ℝ) : Prop := (a < x ∧ x < b) ∨ (b < x ∧ x < a)

private def respects {J : Type} (g : J → ℝ) (P : J → Prop) :=
  ∀ a b c d, P a → P b → ¬P c → ¬P d → between (g a) (g c) (g d) →
    between (g b) (g c) (g d)

private lemma ordered {C : Set (Set V)} {p : V → Set V}
    {J : Type} (e : Edge) (f : J → Edge) (w z : L) (g : J → ℝ)
    (hc : Built 4 C) (hg : ∀ y, Good p y) (hsub : C ⊆ allFaces p)
    (hfull : ∀ j, e.pts ∪ (f j).pts ∈ allFaces p)
    (hv : ∀ j, View e (f j) w z (g j)) :
    respects g (fun j => e.pts ∪ (f j).pts ∈ C) := by
  have he : e.pts.ncard + 1 < 4 := by
    have h := Set.ncard_insert_le e.a {e.b}
    rw [ncard_singleton] at h
    unfold Edge.pts
    omega
  have conn := hc.connected hg hsub he
  have mm (j) (h : e.pts ∪ (f j).pts ∈ C) : (f j).mid ∈ around e.pts C := by
    refine ⟨_,h,subset_union_left,cm subset_union_right (f j).inside,fun hs => ?_⟩
    have h0 : w (f j).mid = 0 :=
      ((Submodule.span_le (p := LinearMap.ker w)).mpr (fun v h' => (hv j).kw _ h')) hs
    exact one_ne_zero ((unitMid (hv j).unit).symm.trans h0)
  have aux (a b c d : J) (ha : e.pts ∪ (f a).pts ∈ C) (hb : e.pts ∪ (f b).pts ∈ C)
      (hc' : e.pts ∪ (f c).pts ∉ C) (hd : e.pts ∪ (f d).pts ∉ C)
      (h₁ : g c < g a) (h₂ : g a < g d) : g c < g b ∧ g b < g d := by
    let U := {x | g c * w x < z x ∧ z x < g d * w x}
    let R := {x | z x < g c * w x ∨ g d * w x < z x}
    have cw := w.continuous_of_finiteDimensional
    have cz := z.continuous_of_finiteDimensional
    have op (j) : Continuous (fun x => g j * w x) := continuous_const.mul cw
    have cover : around e.pts C ⊆ U ∪ R := by
      intro x hx
      by_contra h
      change ¬((_ ∧ _) ∨ (_ ∨ _)) at h
      push Not at h
      obtain ⟨hbad,hr,hℓ⟩ := h
      have hnn : 0 ≤ w x := by
        by_contra! hn
        linarith [mul_lt_mul_of_neg_right (h₁.trans h₂) hn]
      have hw : 0 < w x := by
        rcases hnn.eq_or_lt with he | he
        · obtain ⟨_,_,_,_,hno⟩ := hx
          rw [← he,mul_zero] at hr hℓ
          exact (hno ((hv c).ker x he.symm (le_antisymm hℓ hr))).elim
        exact he
      rcases hr.eq_or_lt with eq | hs
      · exact blockDir hc hg hsub (hfull c) hc' (hv c) hx hw eq.symm
      exact blockDir hc hg hsub (hfull d) hd (hv d) hx hw (le_antisymm hℓ (hbad hs))
    have hm : (f a).mid ∈ U := by
      simp only [U,mem_ofPred_eq,unitMid (hv a).unit,(hv a).mid,mul_one]
      exact ⟨h₁,h₂⟩
    have hn : (f b).mid ∉ R := by
      intro hr
      obtain ⟨x,_,⟨hl,hh⟩,hl'|hh'⟩ := conn U R
        ((isOpen_lt (op c) cz).inter (isOpen_lt cz (op d)))
        ((isOpen_lt cz (op c)).union (isOpen_lt (op d) cz)) cover
        ⟨_,mm a ha,hm⟩ ⟨_,mm b hb,hr⟩
      · exact hl.not_gt hl'
      exact hh.not_gt hh'
    obtain h|h := cover (mm b hb)
    · simpa only [U,mem_ofPred_eq,unitMid (hv b).unit,(hv b).mid,mul_one] using h
    exact (hn h).elim
  intro a b c d ha hb hc' hd h
  rcases h with h|h
  · exact Or.inl (aux a b c d ha hb hc' hd h.1 h.2)
  exact Or.inr (aux a b d c ha hb hd hc' h.1 h.2)


/- Opposite edges in two parallel layers. The projected order as seen
from an edge of slope parameter k is the order of t² - kt. -/
private def H (b : Bool) : L := LinearMap.proj (if b then 0 else 1)
private def X : L := LinearMap.proj 2
private def Y : L := LinearMap.proj 3
private def sig (b : Bool) : ℝ := if b then 1 else -1
private def cen (b : Bool) (t : ℝ) : V :=
  ![if b then 1 else 0, if b then 0 else 1, sig b * t, t^2]
private def dir (b : Bool) (k : ℝ) : V := ![0,0,sig b,-k]
private def Z (b : Bool) (t k : ℝ) : L :=
  Y + (sig b * k) • X - (t^2 + k*t) • H b
private def seg (b : Bool) (t k ε : ℝ) : Edge :=
  ⟨cen b t + ε • dir b k, cen b t - ε • dir b k⟩

private lemma Hc (b : Bool) (t : ℝ) : H b (cen b t) = 1 := by cases b <;> rfl
private lemma Hoc (b : Bool) (t : ℝ) : H (!b) (cen b t) = 0 := by cases b <;> rfl
private lemma Hd (a b : Bool) (k : ℝ) : H a (dir b k) = 0 := by cases a <;> rfl
private lemma Xc (b : Bool) (t : ℝ) : X (cen b t) = sig b * t := rfl
private lemma Yc (b : Bool) (t : ℝ) : Y (cen b t) = t^2 := rfl
private lemma Xd (b : Bool) (k : ℝ) : X (dir b k) = sig b := rfl
private lemma Yd (b : Bool) (k : ℝ) : Y (dir b k) = -k := rfl

private lemma Zc (b : Bool) (t k : ℝ) : Z b t k (cen b t) = 0 := by
  simp [Z,Hc,Xc,Yc]
  cases b <;> simp [sig]

private lemma Zoc (b : Bool) (t k u : ℝ) :
    Z b t k (cen (!b) u) = u^2 - k*u := by
  simp [Z,show H b (cen (!b) u) = 0 by cases b <;> rfl,Xc,Yc]
  cases b <;> simp [sig] <;> ring

private lemma Zd (b : Bool) (t k : ℝ) : Z b t k (dir b k) = 0 := by
  simp [Z,Hd,Xd,Yd]
  cases b <;> simp [sig]

private lemma Zod (b : Bool) (t k l : ℝ) : Z b t k (dir (!b) l) = -(k+l) := by
  simp [Z,Hd,Xd,Yd]
  cases b <;> simp [sig]

private lemma constantSeg {l : L} {b : Bool} {t k ε a : ℝ}
    (h : l (cen b t) = a) (h' : l (dir b k) = 0) :
    ∀ v ∈ (seg b t k ε).pts, l v = a := by
  simp [seg,Edge.pts,h,h']

private lemma midSeg (b : Bool) (t k ε : ℝ) : (seg b t k ε).mid = cen b t := by
  unfold Edge.mid seg
  dsimp
  rw [show cen b t + ε • dir b k + (cen b t - ε • dir b k) =
    (2:ℝ) • cen b t by rw [two_smul]; abel, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

private lemma kerSeg (b : Bool) (t k : ℝ) {ε : ℝ} (hε : 0 < ε)
    {v : V} (hw : H (!b) v = 0) (hz : Z b t k v = 0) :
    v ∈ Submodule.span ℝ (seg b t k ε).pts := by
  let S := Submodule.span ℝ (seg b t k ε).pts
  have hc : cen b t ∈ S := midSeg b t k ε ▸
    (PointedCone.hull_le_span ℝ _ (seg b t k ε).inside)
  have hd : dir b k ∈ S := by
    apply (S.smul_mem_iff hε.ne').mp
    have hh : cen b t + ε • dir b k ∈ S := Submodule.subset_span (Or.inl rfl)
    exact (S.add_mem_iff_right hc).mp hh
  let a := H b v
  let d := sig b * X v - a*t
  have eq : a • cen b t + d • dir b k = v := by
    simp only [Z,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at hz
    cases b <;>
      simp [H,X,Y,sig] at hw hz <;>
      funext j <;> fin_cases j <;>
      simp [a,d,cen,dir,H,X,sig] <;> linarith
  exact eq ▸ S.add_mem (S.smul_mem a hc) (S.smul_mem d hd)

private lemma viewSeg (b : Bool) (t k u l : ℝ) {ε : ℝ} (he : 0 < ε) :
    View (seg b t k ε) (seg (!b) u l ε) (H (!b)) (Z b t k) (u^2-k*u) :=
  ⟨constantSeg (Hoc _ _) (Hd _ _ _),constantSeg (Zc _ _ _) (Zd _ _ _),
    fun _ => kerSeg _ _ _ he,constantSeg (Hc _ _) (Hd _ _ _),
    by rw [midSeg,Zoc]⟩

private lemma addPair {s : Set V} (hs : LinearIndepOn ℝ id s) (f : Edge)
    (w z : L) (hw : ∀ v ∈ s, w v = 0) (hz : ∀ v ∈ s, z v = 0)
    (h : ∀ v ∈ f.pts, w v = 1) (hd : z f.a ≠ z f.b) :
    LinearIndepOn ℝ id (s ∪ f.pts) ∧ (s ∪ f.pts).ncard = s.ncard + 2 := by
  have sf : s.Finite := hs.finite
  have ha := h _ (show f.a ∈ f.pts from Or.inl rfl)
  have hb := h _ (show f.b ∈ f.pts from Or.inr rfl)
  have h1 : f.b ∉ Submodule.span ℝ s := by
    intro hm
    have hh : w f.b = 0 := ((Submodule.span_le (p := LinearMap.ker w)).mpr
      (fun v hv => hw _ hv)) hm
    exact one_ne_zero (hb.symm.trans hh)
  let l := z - z f.b • w
  have h2 : f.a ∉ Submodule.span ℝ (insert f.b s) := by
    intro hm
    have h0 : ∀ v ∈ insert f.b s, l v = 0 := by
      rintro v (rfl|hv)
      · simp [l,hb]
      simp [l,hw v hv,hz v hv]
    have hh : l f.a = 0 := ((Submodule.span_le (p := LinearMap.ker l)).mpr
      (fun v hv => h0 _ hv)) hm
    simp [l,ha,sub_eq_zero,hd] at hh
  rw [show s ∪ f.pts = insert f.a (insert f.b s) by ext; simp [Edge.pts]]
  have hi := hs.insert (x := f.b) (by rw [image_id];exact h1)
  refine ⟨hi.insert (by rw [image_id];exact h2),?_⟩
  rw [ncard_insert_of_notMem (fun h => h2 (Submodule.subset_span h)) (sf.insert _),
    ncard_insert_of_notMem (fun h => h1 (Submodule.subset_span h)) sf]

private lemma frame (b : Bool) (t k u l : ℝ) {ε : ℝ} (he : 0 < ε)
    (hk : 0 < k) (hl : 0 < l) :
    let s := (seg b t k ε).pts ∪ (seg (!b) u l ε).pts
    LinearIndepOn ℝ id s ∧ s.ncard = 4 := by
  have hi := addPair (linearIndepOn_empty ℝ id) (seg b t k ε) (H b) X (by simp) (by simp)
    (constantSeg (Hc _ _) (Hd _ _ _)) (by
      simp [seg,Xd]
      cases b <;> simp [sig] <;> linarith)
  rw [empty_union,ncard_empty] at hi
  have hv := viewSeg b t k u l he
  have hj := addPair hi.1 _ _ _ hv.kw hv.kz hv.unit (by
    simp only [seg,map_add,map_sub,map_smul,Zod,smul_eq_mul]
    linarith [mul_pos he (add_pos hk hl)])
  rw [hi.2] at hj
  exact hj


section Blocks
variable {J : Type} (t k : J → ℝ)

private def orderAt (i j : J) := (t j)^2 - k i*t j

private def separates (b : Bool) (i j : J) (l : L) : Prop :=
  (i = j → l (cen b (t i)) = 0 ∧ l (dir b (k i)) = 0) ∧
  (i ≠ j → 0 < l (cen b (t i)) ∧ l (cen b (t j)) < 0)

private lemma shareAxis (b : Bool) (i j j' : J)
    (hg : orderAt t k i j ≠ orderAt t k i j') :
    ∃ l, separates t k b i i l ∧ separates t k (!b) j j' l := by
  let a := (orderAt t k i j + orderAt t k i j')/2
  let l := Z b (t i) (k i) - a • H (!b)
  have eq (m : J) : l (cen (!b) (t m)) = orderAt t k i m - a := by
    simp [l,Zoc,Hc,orderAt]
  have h0 : l (cen b (t i)) = 0 ∧ l (dir b (k i)) = 0 := by simp [l,Zc,Zd,Hoc,Hd]
  have h1 : j ≠ j' := by rintro rfl; contradiction
  rcases lt_or_gt_of_ne hg with h|h
  · exact ⟨-l,⟨fun _ => by simp [h0],by simp⟩,fun e => (h1 e).elim,fun _ => by
      rw [LinearMap.neg_apply,LinearMap.neg_apply,eq,eq]
      unfold a
      constructor <;> linarith⟩
  exact ⟨l,⟨fun _ => h0,by simp⟩,fun e => (h1 e).elim,fun _ => by
    rw [eq,eq]
    unfold a
    constructor <;> linarith⟩

private lemma unshared (hp : ∀ i, 0 < t i) (ht : Function.Injective t)
    {i i' j j' : J} (hi : i ≠ i') (hj : j ≠ j') :
    ∃ l, separates t k true i i' l ∧ separates t k false j j' l := by
  have aux : ∃ f : L, f (cen true (t i')) < f (cen true (t i)) ∧
      f (cen false (t j')) < f (cen false (t j)) := by
    rcases (ht.ne hi).lt_or_gt with a | a <;> rcases (ht.ne hj).lt_or_gt with b | b
    · refine ⟨-Y,?_⟩
      simp only [LinearMap.neg_apply,Yc,neg_lt_neg_iff]
      constructor <;> nlinarith [hp i,hp j]
    · exact ⟨-X,by simp [Xc,sig,a,b]⟩
    · exact ⟨X,by simp [Xc,sig,a,b]⟩
    · refine ⟨Y,?_⟩
      simp only [Yc]
      constructor <;> nlinarith [hp i',hp j']
  obtain ⟨f,ha,hb⟩ := aux
  let g a b c := (f (cen a (t b)) + f (cen a (t c)))/2
  let l := f - g true i i' • H true - g false j j' • H false
  have h1 (m : J) : l (cen true (t m)) = f (cen true (t m)) - g true i i' := by
    simp [l,Hc,show H false (cen true (t m)) = 0 from rfl]
  have h2 (m : J) : l (cen false (t m)) = f (cen false (t m)) - g false j j' := by
    simp [l,Hc,show H true (cen false (t m)) = 0 from rfl]
  exact ⟨l,⟨fun h => (hi h).elim,fun _ => by
    rw [h1,h1];unfold g;constructor <;> linarith⟩,fun h => (hj h).elim,fun _ => by
    rw [h2,h2];unfold g;constructor <;> linarith⟩

private lemma cutters (hp : ∀ i, 0 < t i) (ht : Function.Injective t)
    (hg : ∀ i, Function.Injective (orderAt t k i)) (i i' j j' : J) :
    ∃ l, separates t k true i i' l ∧ separates t k false j j' l := by
  by_cases hi : i = i'
  · subst i'
    by_cases hj : j = j'
    · subst j'
      exact ⟨0,by simp [separates]⟩
    exact shareAxis t k true i j j' ((hg i).ne hj)
  by_cases hj : j = j'
  · subst j'
    obtain ⟨l,h1,h2⟩ := shareAxis t k false j i i' ((hg j).ne hi)
    exact ⟨l,h2,h1⟩
  exact unshared t k hp ht hi hj

private def rays (ε : ℝ) (b : Bool) (i : J) := seg b (t i) (k i) ε
private def tet (ε : ℝ) (i j : J) :=
  (rays t k ε true i).pts ∪ (rays t k ε false j).pts

open Filter Topology in
private lemma smallMove {b : Bool} {i j : J} {l : L} (h : separates t k b i j l) :
    ∀ᶠ ε in 𝓝 (0:ℝ),
    (∀ x ∈ (rays t k ε b i).pts, 0 ≤ l x ∧ (i ≠ j → 0 < l x)) ∧
    (∀ x ∈ (rays t k ε b j).pts, l x ≤ 0 ∧ (i ≠ j → l x < 0)) := by
  by_cases e : i = j
  · subst j
    exact Eventually.of_forall fun ε =>
      ⟨fun _ hx => ⟨(constantSeg (h.1 rfl).1 (h.1 rfl).2 _ hx).ge, fun hn => (hn rfl).elim⟩,
       fun _ hx => ⟨(constantSeg (h.1 rfl).1 (h.1 rfl).2 _ hx).le, fun hn => (hn rfl).elim⟩⟩
  obtain ⟨hi,hj⟩ := h.2 e
  have hh : ∀ᶠ ε in 𝓝 (0:ℝ),
      0 < l (cen b (t i)) + ε * l (dir b (k i)) ∧
      0 < l (cen b (t i)) - ε * l (dir b (k i)) ∧
      l (cen b (t j)) + ε * l (dir b (k j)) < 0 ∧
      l (cen b (t j)) - ε * l (dir b (k j)) < 0 := by
    apply Filter.Eventually.and
    · exact (isOpen_lt (continuous_const (y := (0:ℝ)))
        (show Continuous (fun ε : ℝ => l (cen b (t i)) + ε * l (dir b (k i))) by fun_prop)).eventually_mem
          (by simpa using hi)
    apply Filter.Eventually.and
    · exact (isOpen_lt (continuous_const (y := (0:ℝ)))
        (show Continuous (fun ε : ℝ => l (cen b (t i)) - ε * l (dir b (k i))) by fun_prop)).eventually_mem
          (by simpa using hi)
    apply Filter.Eventually.and
    · exact (isOpen_lt
        (show Continuous (fun ε : ℝ => l (cen b (t j)) + ε * l (dir b (k j))) by fun_prop)
        (continuous_const (y := (0:ℝ)))).eventually_mem (by simpa using hj)
    exact (isOpen_lt
        (show Continuous (fun ε : ℝ => l (cen b (t j)) - ε * l (dir b (k j))) by fun_prop)
        (continuous_const (y := (0:ℝ)))).eventually_mem (by simpa using hj)
  filter_upwards [hh] with ε h'
  obtain ⟨h1,h2,h3,h4⟩ := h'
  simp only [rays,seg,Edge.pts,Set.forall_mem_insert,mem_singleton_iff,forall_eq,map_add,
    map_sub,map_smul,smul_eq_mul]
  exact ⟨⟨⟨h1.le,fun _ => h1⟩,⟨h2.le,fun _ => h2⟩⟩,⟨h3.le,fun _ => h3⟩,h4.le,fun _ => h4⟩

open Filter Topology in
private lemma makeTet [Finite J] (hp : ∀ i, 0 < t i) (ht : Function.Injective t)
    (hg : ∀ i, Function.Injective (orderAt t k i)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i j a b, sep (tet t k ε i j) (tet t k ε a b) ∧
      (tet t k ε i j ⊆ tet t k ε a b → i = a ∧ j = b) := by
  choose l hl using cutters t k hp ht hg
  have h := (eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr fun a => eventually_all.mpr fun b =>
      (smallMove t k (hl i a j b).1).and (smallMove t k (hl i a j b).2))
  obtain ⟨ε,he,hε⟩ := ((h.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    self_mem_nhdsWithin).exists
  refine ⟨ε,hε,fun i j a b => ?_⟩
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := he i j a b
  have neg (v) (hv : v ∈ tet t k ε a b) : l i a j b v ≤ 0 :=
    Or.elim hv (fun h => (h2 _ h).1) (fun h => (h4 _ h).1)
  constructor
  · refine ⟨l i a j b,?_,?_⟩
    · rintro v (h|h)
      · exact ⟨(h1 _ h).1,fun hn => (h1 _ h).2 (by rintro rfl; exact hn (Or.inl h))⟩
      exact ⟨(h3 _ h).1,fun hn => (h3 _ h).2 (by rintro rfl; exact hn (Or.inr h))⟩
    · rintro v (h|h)
      · exact ⟨(h2 _ h).1,fun hn => (h2 _ h).2 (by rintro rfl; exact hn (Or.inl h))⟩
      exact ⟨(h4 _ h).1,fun hn => (h4 _ h).2 (by rintro rfl; exact hn (Or.inr h))⟩
  intro hs
  have u : (rays t k ε true i).a ∈ (rays t k ε true i).pts := Or.inl rfl
  have v : (rays t k ε false j).a ∈ (rays t k ε false j).pts := Or.inl rfl
  exact ⟨by_contra fun hn => ((h1 _ u).2 hn).not_ge (neg _ (hs (Or.inl u))),
    by_contra fun hn => ((h3 _ v).2 hn).not_ge (neg _ (hs (Or.inr v)))⟩
end Blocks



private abbrev M := Fin 32
private abbrev Ax := M × M × Bool
private abbrev I := M × Ax

private def rep (i : M) : I := (i,0,0,false)

/- The large linear part recovers the sum of two indices. The remaining
quadratic part then recovers the unordered pair. -/
private def base (a : M) : ℕ := 4096 * a.val + a.val^2 + 1

private lemma baseSidon {a b c d : M} (h : base a + base b = base c + base d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hsq (i : M) : i.val^2 ≤ 961 := by
    have := i.isLt
    nlinarith
  unfold base at h
  have A := hsq a
  have B := hsq b
  have C := hsq c
  have D := hsq d
  have e : a.val + b.val = c.val + d.val := by omega
  have f : a.val^2 + b.val^2 = c.val^2 + d.val^2 := by omega
  have e' : (a.val:ℤ) + b.val = c.val + d.val := by exact_mod_cast e
  have f' : (a.val:ℤ)^2 + (b.val:ℤ)^2 = (c.val:ℤ)^2 + (d.val:ℤ)^2 := by exact_mod_cast f
  have hh : ((a.val:ℤ) - c.val) * (a.val - (d.val:ℤ)) = 0 := by
    have hb : (b.val:ℤ) = c.val + (d.val:ℤ) - a.val := by linarith
    rw [hb] at f'
    linarith
  rcases mul_eq_zero.mp hh with h' | h'
  · left; constructor <;> apply Fin.ext <;> omega
  right; constructor <;> apply Fin.ext <;> omega

private lemma binj : Function.Injective base := by
  intro a b h
  rcases baseSidon (congrArg (fun x => x + base a) h :
    base a + base a = base b + base a) with h'|h'
  · exact h'.1
  exact h'.2

private lemma wiggles (α : Type) [Fintype α] :
    ∃ f : α → ℝ, Function.Injective f ∧ ∀ a, 0 < f a ∧ f a < 1/8 := by
  let e := Fintype.equivFin α
  let n : ℝ := Fintype.card α
  have h : 0 < (n+1)*8 := by unfold n; positivity
  refine ⟨fun a => (((e a).val:ℝ) + 1) / ((n+1)*8), ?_,fun a => ?_⟩
  · intro a b he
    apply e.injective
    apply Fin.ext
    have hh := add_right_cancel ((div_left_inj' h.ne').mp he)
    exact_mod_cast hh
  have he : ((e a).val:ℝ) < n := by unfold n; exact_mod_cast (e a).isLt
  exact ⟨div_pos (by positivity) h, (div_lt_iff₀ h).mpr (by linarith)⟩

private def slope (x : I) : ℝ :=
  (↑(base x.2.1 + base x.2.2.1) : ℝ) + (if x.2.2.2 then 1/2 else -(1/2))

private lemma slopePos (x : I) : 0 < slope x := by
  have h : 1 ≤ base x.2.1 + base x.2.2.1 := by unfold base;omega
  have h' : (1:ℝ) ≤ ↑(base x.2.1 + base x.2.2.1) := by exact_mod_cast h
  unfold slope
  split <;> linarith

private structure Grid (t : I → ℝ) : Prop where
  low : ∀ x, (base x.1:ℝ) < t x
  high : ∀ x, t x < (base x.1:ℝ) + 1/8
  inj : Function.Injective t

private lemma gridExists : ∃ t, Grid t := by
  obtain ⟨f,hf,h⟩ := wiggles I
  let t := fun x : I => (base x.1:ℝ) + f x
  refine ⟨t,fun x => lt_add_of_pos_right _ (h x).1,fun x => add_lt_add_right (h x).2 _,?_⟩
  intro x y he
  unfold t at he
  have hh : base x.1 = base y.1 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h' | h'
    · have e : (base x.1:ℝ) + 1 ≤ base y.1 := by exact_mod_cast h'
      linarith [(h x).2,(h y).1]
    have e : (base y.1:ℝ) + 1 ≤ base x.1 := by exact_mod_cast h'
    linarith [(h y).2,(h x).1]
  rw [hh] at he
  exact hf (add_left_cancel he)

open scoped Classical
section GridFacts
variable {t : I → ℝ}

private lemma Grid.ord (h : Grid t) {x y : I} (hl : base x.1 < base y.1) :
    t x < t y := by
  have h' : (base x.1:ℝ) + 1 ≤ base y.1 := by exact_mod_cast hl
  linarith [h.high x,h.low y]

private def smallSum (i : I) (a b : M) : Prop :=
  (base a + base b < base i.2.1 + base i.2.2.1) ∨
  (base a + base b = base i.2.1 + base i.2.2.1 ∧ i.2.2.2 = true)

private lemma Grid.side (h : Grid t) (i x y : I) :
    if smallSum i x.1 y.1 then t x + t y < slope i else slope i < t x + t y := by
  classical
  have aux (a b : ℕ) (h : a < b) : (a:ℝ) + 1 ≤ b := by exact_mod_cast h
  unfold slope
  have hx := h.high x
  have hy := h.high y
  have hx' := h.low x
  have hy' := h.low y
  rcases lt_trichotomy (base x.1 + base y.1) (base i.2.1 + base i.2.2.1) with e|e|e
  · rw [if_pos (show smallSum i x.1 y.1 from Or.inl e)]
    have := aux _ _ e
    rw [Nat.cast_add] at this
    split <;> linarith
  · rw [← e,Nat.cast_add]
    by_cases he : i.2.2.2 = true
    · rw [if_pos he,if_pos (show smallSum i x.1 y.1 from Or.inr ⟨e,he⟩)]
      linarith
    rw [if_neg he,if_neg (show ¬ smallSum i x.1 y.1 by simp [smallSum,e,he])]
    linarith
  rw [if_neg (show ¬ smallSum i x.1 y.1 by unfold smallSum;omega)]
  have := aux _ _ e
  rw [Nat.cast_add (base x.1)] at this
  split <;> linarith

private lemma Grid.compare (h : Grid t) (i x y : I) :
    orderAt t slope i x < orderAt t slope i y ↔
      (t y < t x ∧ smallSum i x.1 y.1) ∨ (t x < t y ∧ ¬ smallSum i x.1 y.1) := by
  classical
  have eq : orderAt t slope i y - orderAt t slope i x =
      (t y - t x) * (t x + t y - slope i) := by unfold orderAt; ring
  rw [← sub_pos,eq,mul_pos_iff]
  have hh := h.side i x y
  split at hh
  · rename_i hs
    simp [hs,sub_pos,sub_neg,hh,hh.not_gt]
  · rename_i hs
    simp [hs,sub_pos,sub_neg,hh,hh.not_gt]

private lemma Grid.unique (h : Grid t) (i : I) : Function.Injective (orderAt t slope i) := by
  classical
  intro x y he
  have hh := h.side i x y
  have eq : (t y - t x) * (t x + t y - slope i) = 0 := by
    unfold orderAt at he
    linarith
  rcases mul_eq_zero.mp eq with e|e
  · exact (h.inj (sub_eq_zero.mp e)).symm
  split at hh <;> linarith

private lemma Grid.cluster (h : Grid t) (i : I) (x y : I)
    (he : orderAt t slope i (rep x.1) < orderAt t slope i (rep y.1)) :
    orderAt t slope i x < orderAt t slope i y := by
  rw [h.compare] at he ⊢
  rcases lt_trichotomy (base x.1) (base y.1) with e|e|e
  · have hh := h.ord (x := rep x.1) (y := rep y.1) e
    exact Or.inr ⟨h.ord e,(he.resolve_left (fun q => hh.not_gt q.1)).2⟩
  · rw [binj e] at he
    exact (Or.elim he (fun q => (lt_irrefl _ q.1).elim) (fun q => (lt_irrefl _ q.1).elim))
  have hh := h.ord (x := rep y.1) (y := rep x.1) e
  exact Or.inl ⟨h.ord e,(he.resolve_right (fun q => hh.not_gt q.1)).2⟩
end GridFacts



private lemma repinj : Function.Injective rep := fun _ _ h => congrArg Prod.fst h

private lemma between_ne {x y z : ℝ} (h : x ≠ y) (h' : x ≠ z) :
    between x y z ↔ ¬ (x < y ↔ x < z) := by
  unfold between
  grind

/- On switching the slope across the sum belonging to one pair, the
comparison for precisely that pair of representatives reverses. -/
private lemma swapOne {t : I → ℝ} (ht : Grid t) (i a c : M) (h : a ≠ c) :
    let g := fun e u => orderAt t slope (i,a,c,e) (rep u)
    (g false a < g false c ↔ ¬ g true a < g true c) ∧
    (∀ u v, base u + base v ≠ base a + base c →
      (g false u < g false v ↔ g true u < g true v)) := by
  dsimp only
  constructor
  · rw [ht.compare,ht.compare]
    have hn := ht.inj.ne (repinj.ne h)
    simp only [smallSum,rep,lt_self_iff_false,false_or,Bool.false_eq_true,
      and_false,and_true,not_false_eq_true,or_false,not_true_eq_false,
      false_or,not_lt]
    exact ⟨fun he => he.le,fun he => he.lt_of_ne hn⟩
  intro u v h'
  rw [ht.compare,ht.compare]
  simp [smallSum,rep,h']

private lemma toggle {A B C D A' B' C' D' : Prop}
    (ha : A ↔ ¬ A') (hb : B ↔ B') (hc : C ↔ C') (hd : D ↔ D')
    (h : (¬(A ↔ B)) ↔ ¬(C ↔ D)) (h' : (¬(A' ↔ B')) ↔ ¬(C' ↔ D')) : False := by
  rw [ha,hb,hc,hd] at h
  have hh := h.trans h'.symm
  by_cases hp : A' <;> by_cases hq : B' <;> simp [hp,hq] at hh

private lemma noFour {t : I → ℝ} (ht : Grid t) (P : I → I → Prop)
    (hr : ∀ i, respects (orderAt t slope i) (P i))
    (i a b c d : M) (hab : a ≠ b) (hcd : c ≠ d)
    (ha : ∀ m, P (i,m) (rep a)) (hb : ∀ m, P (i,m) (rep b))
    (hc : ∀ m, ¬ P (i,m) (rep c)) (hd : ∀ m, ¬ P (i,m) (rep d)) : False := by
  have hac : a ≠ c := by rintro rfl;exact hc (0,0,true) (ha _)
  have had : a ≠ d := by rintro rfl;exact hd (0,0,true) (ha _)
  have hbc : b ≠ c := by rintro rfl;exact hc (0,0,true) (hb _)
  have hbd : b ≠ d := by rintro rfl;exact hd (0,0,true) (hb _)
  let g := fun e u => orderAt t slope (i,a,c,e) (rep u)
  have same (e : Bool) : (¬ (g e a < g e c ↔ g e a < g e d)) ↔
      (¬ (g e b < g e c ↔ g e b < g e d)) := by
    have hinj : Function.Injective (g e) := (ht.unique _).comp repinj
    rw [← between_ne (hinj.ne hac) (hinj.ne had), ← between_ne (hinj.ne hbc) (hinj.ne hbd)]
    exact ⟨hr _ _ _ _ _ (ha _) (hb _) (hc _) (hd _), hr _ _ _ _ _ (hb _) (ha _) (hc _) (hd _)⟩
  obtain ⟨h1,h2⟩ := swapOne ht i a c hac
  have h3 := h2 a d (fun h => hcd (binj (Nat.add_left_cancel h)).symm)
  have h4 := h2 b c (fun h => hab (binj (Nat.add_right_cancel h)).symm)
  have h5 := h2 b d (fun h => Or.elim (baseSidon h) (fun e => hab e.1.symm) (fun e => hbc e.1))
  have h6 := same false
  have h7 := same true
  exact toggle h1 h3 h4 h5 h6 h7

private def mixed (P : I → Prop) (i : M) :=
  (∃ m, P (i,m)) ∧ ∃ m, ¬ P (i,m)

private lemma noTriple {t : I → ℝ} (ht : Grid t) (i : I) (P : I → Prop)
    (hr : respects (orderAt t slope i) P)
    (a b c : M) (ha : mixed P a) (hb : mixed P b) (hc : mixed P c)
    (hab : orderAt t slope i (rep a) < orderAt t slope i (rep b))
    (hbc : orderAt t slope i (rep b) < orderAt t slope i (rep c)) : False := by
  obtain ⟨⟨a₁,pa⟩,a₂,na⟩ := ha
  obtain ⟨⟨b₁,pb⟩,b₂,nb⟩ := hb
  obtain ⟨⟨c₁,pc⟩,c₂,nc⟩ := hc
  have ne : (b,b₁) ≠ (b,b₂) := by intro e; exact nb (e ▸ pb)
  rcases ((ht.unique i).ne ne).lt_or_gt with h|h
  · have h' := hr _ _ _ _ pb pc na nb (Or.inl ⟨ht.cluster i _ _ hab,h⟩)
    have hl := ht.cluster i (b,b₂) (c,c₁) hbc
    have hl' := ht.cluster i (a,a₂) (c,c₁) (hab.trans hbc)
    exact h'.elim (fun e => hl.not_gt e.2) (fun e => hl'.not_gt e.2)
  have h' := hr _ _ _ _ pb pa nb nc (Or.inl ⟨h,ht.cluster i _ _ hbc⟩)
  have hl := ht.cluster i (a,a₁) (b,b₂) hab
  have hl' := ht.cluster i (a,a₁) (c,c₂) (hab.trans hbc)
  exact h'.elim (fun e => hl.not_gt e.1) (fun e => hl'.not_gt e.1)



private def bit (p : Prop) : ℕ := if p then 1 else 0
private def cnt (P : M → Prop) := ∑ i : M, bit (P i)
private def area (P : M → M → Prop) := ∑ i, cnt (P i)

private lemma cnt_eq (P : M → Prop) : cnt P = (Finset.univ.filter P).card := by
  simp [cnt,bit]

private lemma cnt2 {P : M → Prop} (h : 1 < cnt P) :
    ∃ a b, P a ∧ P b ∧ a ≠ b := by
  simpa [cnt_eq,Finset.one_lt_card_iff] using h

private lemma gt_one {P : M → Prop} {a b : M} (ha : P a) (hb : P b) (hab : a ≠ b) :
    1 < cnt P := by
  rw [cnt_eq,Finset.one_lt_card_iff]
  exact ⟨a,b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩,hab⟩

private lemma sort3 {P : M → Prop} {f : M → ℝ} (hf : Function.Injective f)
    (h : ∀ a b c, P a → P b → P c → f a < f b → f b < f c → False) :
    cnt P ≤ 2 := by
  by_contra! ht
  rw [cnt_eq,Finset.two_lt_card_iff] at ht
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at ht
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := ht
  rcases (hf.ne hab).lt_or_gt with e|e
  · rcases (hf.ne hbc).lt_or_gt with e'|e'
    · exact h _ _ _ ha hb hc e e'
    rcases (hf.ne hac).lt_or_gt with e''|e''
    · exact h _ _ _ ha hc hb e'' e'
    exact h _ _ _ hc ha hb e'' e
  rcases (hf.ne hac).lt_or_gt with e'|e'
  · exact h _ _ _ hb ha hc e e'
  rcases (hf.ne hbc).lt_or_gt with e''|e''
  · exact h _ _ _ hb hc ha e'' e'
  exact h _ _ _ hc hb ha e'' e

private lemma area_const (p : Prop) : area (fun _ _ => p) = 1024 * bit p := by
  simp [area,cnt,M,← mul_assoc]

private lemma area_flip (P : M → M → Prop) : area (fun i j => P j i) = area P := by
  unfold area cnt
  rw [Finset.sum_comm]

private lemma area_le {P Q R : M → M → Prop} (h : ∀ i j, P i j → Q i j ∨ R i j) :
    area P ≤ area Q + area R := by
  unfold area cnt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun j _ => ?_)
  specialize h i j
  unfold bit
  split_ifs <;> first | omega | tauto

private lemma area_compl (P : M → M → Prop) :
    area P + area (fun i j => ¬ P i j) = 1024 := by
  have he (p : Prop) : bit p + bit (¬p) = 1 := by by_cases h : p <;> simp [bit,h]
  unfold area cnt
  simp_rw [← Finset.sum_add_distrib,he]
  simp [M]

private lemma area_bound {P : M → M → Prop} {k : ℕ} (h : ∀ i, cnt (P i) ≤ k) :
    area P ≤ 32*k := by
  calc
    area P ≤ ∑ _i : M, k := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp [M]

private def disagree (P Q : Prop) := ¬ (P ↔ Q)

/- If rows and columns respect their projected orders, each row of the
representative matrix is constant with at most one exception after
discarding groups split in the other direction. There are at most two
such splits per column. -/
private lemma rowApprox {t : I → ℝ} (ht : Grid t) (P : I → I → Prop)
    (hr : ∀ i, respects (orderAt t slope i) (P i))
    (hc : ∀ j, respects (orderAt t slope j) (fun i => P i j)) :
    ∃ D : M → Prop, area (fun i j => disagree (P (rep i) (rep j)) (D i)) ≤ 96 := by
  let R (i j : M) := ∀ m, P (i,m) (rep j)
  let B (i j : M) := ∀ m, ¬ P (i,m) (rep j)
  let D (i : M) := 1 < cnt (R i)
  let A (i j : M) := (¬D i ∧ R i j) ∨ (D i ∧ B i j)
  have ha : area A ≤ 32*1 := by
    apply area_bound
    intro i
    by_contra! he
    obtain ⟨a,b,ha,hb,hab⟩ := cnt2 he
    by_cases h : D i
    · obtain ⟨c,d,hc,hd,hcd⟩ := cnt2 h
      exact noFour ht P hr i c d a b hcd hab hc hd
        ((ha.resolve_left (fun e => e.1 h)).2) ((hb.resolve_left (fun e => e.1 h)).2)
    apply h
    exact gt_one (P := R i) (ha.resolve_right (fun e => h e.1)).2
        (hb.resolve_right (fun e => h e.1)).2 hab
  let S (i j : M) := mixed (fun u => P u (rep j)) i
  have hs : area S ≤ 32*2 := by
    rw [← area_flip]
    refine area_bound (fun j => sort3 ((ht.unique (rep j)).comp repinj) ?_)
    exact noTriple ht _ _ (hc (rep j))
  refine ⟨D,le_trans (area_le (Q := A) (R := S) ?_) (Nat.add_le_add ha hs)⟩
  intro i j h
  by_cases hm : S i j
  · exact Or.inr hm
  left
  by_cases hh : P (rep i) (rep j)
  · have hd : ¬D i := fun e => h (iff_of_true hh e)
    exact Or.inl ⟨hd,fun m => by by_contra hn;exact hm ⟨⟨_,hh⟩,m,hn⟩⟩
  have hd : D i := by by_contra e;exact h (iff_of_false hh e)
  exact Or.inr ⟨hd,fun m hn => hm ⟨⟨m,hn⟩,_,hh⟩⟩

private lemma nearConst (P : M → M → Prop)
    (hr : ∃ D : M → Prop, area (fun i j => disagree (P i j) (D i)) ≤ 96)
    (hc : ∃ E : M → Prop, area (fun i j => disagree (P j i) (E i)) ≤ 96) :
    area P ≤ 288 ∨ 736 ≤ area P := by
  obtain ⟨D,hD⟩ := hr
  obtain ⟨E,hE⟩ := hc
  rw [← area_flip] at hD
  have he : area (fun j i => disagree (D i) (E j)) ≤ 192 :=
    le_trans (area_le (Q := fun j i => disagree (P i j) (D i))
      (R := fun j i => disagree (P i j) (E j)) (fun _ _ h =>
        or_iff_not_imp_left.mpr (fun h' h'' => h ((not_not.mp h').symm.trans h''))))
      (Nat.add_le_add hD hE)
  have ex : ∃ j, cnt (fun i => disagree (D i) (E j)) ≤ 6 := by
    by_contra! hn
    have hlo : (∑ _j : M, 7) ≤ area (fun j i => disagree (D i) (E j)) :=
      Finset.sum_le_sum (fun j _ => hn j)
    have h := hlo.trans he
    norm_num [M] at h
  obtain ⟨j,hj⟩ := ex
  have hb : area (fun _ i => disagree (D i) (E j)) ≤ 32*6 := area_bound (fun _ => hj)
  have h : area (fun i k => disagree (P i k) (E j)) ≤ 288 := by
    rw [← area_flip]
    refine le_trans (area_le ?_) (Nat.add_le_add hD hb)
    intro k i h'
    exact or_iff_not_imp_left.mpr (fun a b => h' ((not_not.mp a).trans b))
  by_cases e : E j
  · right
    simp only [disagree,e,iff_true] at h
    have := area_compl P
    omega
  left
  simpa only [disagree,e,iff_false,not_not] using h




/- Measure a node of the construction tree by its representative
tetrahedra. A node cannot be the first one to cross the gap between
288 and 736, since it has only two children of the same rank. -/
private def sample (t : I → ℝ) (ε : ℝ) (C : Set (Set V)) (i j : M) :=
  tet t slope ε (rep i) (rep j) ∈ C

private lemma gap {t : I → ℝ} (ht : Grid t) {ε : ℝ} (he : 0 < ε)
    {p : V → Set V} (hg : ∀ x, Good p x) (hf : ∀ i j, tet t slope ε i j ∈ allFaces p)
    {C : Set (Set V)} (hc : Built 4 C) (hsub : C ⊆ allFaces p) :
    area (sample t ε C) ≤ 288 ∨ 736 ≤ area (sample t ε C) := by
  let P (i j : I) := tet t slope ε i j ∈ C
  have hr (i : I) : respects (orderAt t slope i) (P i) :=
    ordered (rays t slope ε true i) (rays t slope ε false) (H false)
      (Z true (t i) (slope i)) _ hc hg hsub (hf i)
      (fun j => viewSeg true (t i) (slope i) (t j) (slope j) he)
  have hl (j : I) : respects (orderAt t slope j) (fun i => P i j) := by
    have h := ordered (rays t slope ε false j) (rays t slope ε true) (H true)
      (Z false (t j) (slope j)) (orderAt t slope j) hc hg hsub
      (fun i => by rw [union_comm];exact hf i j)
      (fun i => viewSeg false (t j) (slope j) (t i) (slope i) he)
    simp_rw [union_comm (rays t slope ε false j).pts] at h
    exact h
  exact nearConst _ (rowApprox ht P hr hl) (rowApprox ht (fun i j => P j i) hl hr)

private lemma tiny {t : I → ℝ} (ht : Grid t) {ε : ℝ} (he : 0 < ε)
    (hd : ∀ i j a b, tet t slope ε i j ⊆ tet t slope ε a b → i = a ∧ j = b)
    {p : V → Set V} (hg : ∀ x, Good p x) (hf : ∀ i j, tet t slope ε i j ∈ allFaces p)
    {C : Set (Set V)} {n : ℕ} (hc : Built n C) (hsub : C ⊆ allFaces p) (hn : n = 4) :
    area (sample t ε C) ≤ 288 := by
  induction hc with
  | @atom s hs =>
    suffices area (sample t ε (𝒫 s)) ≤ 32*1 by omega
    refine area_bound (fun i => ?_)
    by_contra! h
    obtain ⟨a,b,ha,hb,hab⟩ := cnt2 h
    have hcard : (tet t slope ε (rep i) (rep a)).ncard = 4 :=
      (frame true _ _ _ _ he (slopePos (rep i)) (slopePos (rep a))).2
    have eq : tet t slope ε (rep i) (rep a) = s :=
      Set.eq_of_subset_of_ncard_le ha (hn.trans hcard.symm).le hs
    apply hab
    exact repinj (hd _ (rep b) _ (rep a) (by rw [eq];exact hb)).2.symm
  | @glue m C D l r i hl hr _ =>
    have h1 := hl (subset_union_left.trans hsub) hn
    have h2 := hr (subset_union_right.trans hsub) hn
    have hu : area (sample t ε (C ∪ D)) ≤ area (sample t ε C) + area (sample t ε D) :=
      area_le (fun _ _ h => h)
    have hc : Built 4 (C ∪ D) := hn ▸ Built.glue l r i
    rcases gap ht he hg hf hc hsub with h | h
    · exact h
    omega

end Obstruction
open Obstruction

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_97522.main) := by
  intro h
  obtain ⟨t,ht⟩ := gridExists
  have hp (i) : 0 < t i := lt_of_le_of_lt (Nat.cast_nonneg _) (ht.low i)
  obtain ⟨ε,he,hd⟩ := makeTet t slope hp ht.inj ht.unique
  let A := Set.range (fun u : I × I => tet t slope ε u.1 u.2)
  have hi : ∀ s ∈ A, LinearIndepOn ℝ id s := by
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact (frame true (t i) _ (t j) _ he (slopePos i) (slopePos j)).1
  have hs : ∀ s ∈ A, s.Finite := fun s h' => (hi s h').finite
  have hsep : ∀ s ∈ A, ∀ b ∈ A, sep s b := by
    rintro _ ⟨⟨i,j⟩,rfl⟩ _ ⟨⟨a,b⟩,rfl⟩
    exact (hd i j a b).1
  obtain ⟨p,hb,hg,_,hf⟩ := complete A (Set.finite_range _) hs hi hsep ∅
    Set.finite_empty (by simp) (by simp)
  have full (i j : I) : tet t slope ε i j ∈ allFaces p :=
    present hs hi hg hf ⟨(i,j),rfl⟩
  have hbound := tiny ht he (fun i j a b => (hd i j a b).2) hg full
    (allBuilt h hb hg) (Set.Subset.refl _) rfl
  have eq : sample t ε (allFaces p) = fun _ _ => True := by
    funext i j
    exact propext (iff_true_intro (full _ _))
  rw [eq,area_const] at hbound
  norm_num [bit] at hbound
