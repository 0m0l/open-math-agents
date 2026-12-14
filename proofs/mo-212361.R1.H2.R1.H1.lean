import OMAReductions.R_mo_212361_R1_H2_R1

/-!
# Counting and encoding diagonal crossings in a convex polygon

The endpoints of two different diagonals through the same point alternate in
cyclic order. Thus the union of endpoints gives a bijection from crossing
pairs to four-subsets. Within a pencil, sort diagonals by the first endpoint.
The two lists of endpoints advance together, exchanging roles on the final
step. A label stores the starting diagonal, a wrap bit, the sum of the two
forward gaps and the first gap. Its inverse recovers both diagonals, and the
sum of the lengths is exactly the number of vertices.

The gap idea is from @Deldor14's reduction of MathOverflow 212361. The
adaptations of the radial order and sign lemmas are credited below.
-/

namespace ChordPencil

open Finset
noncomputable section

open OMA.S_mo_212361 (crossingPoints fewestCrossings)

abbrev Plane := ℝ × ℝ

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a8403e5848170a4350f7f586fed9d3298455316/proofs/mo-448407.lean#L6-L6 (via LTS Wiki)
def det (a b c : ℝ × ℝ) : ℝ := (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

/- Radial order from an endpoint of a diameter. Adapted to product coordinates
   from the Altman cyclic order proof in the Erdős 132 formalization. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a8403e5848170a4350f7f586fed9d3298455316/proofs/erdos-132.R1.H1.R1.H3.R1.H1.lean#L218-L373 (via LTS Wiki)
def dot (a d x : Plane) : ℝ := (d.1-a.1)*(x.1-a.1)+(d.2-a.2)*(x.2-a.2)
def len (a b : Plane) : ℝ := (b.1-a.1)^2+(b.2-a.2)^2
def slope (a d x : Plane) := det a d x / dot a d x

theorem norm_pos {a b : Plane} (hne : a≠b) : 0<len a b := by
  by_contra! h
  apply hne
  dsimp [len] at h
  have e0 : b.1-a.1=0 := by nlinarith [sq_nonneg (b.2-a.2)]
  have e1 : b.2-a.2=0 := by nlinarith [sq_nonneg (b.1-a.1)]
  ext <;> linarith

theorem no_triangle {P : Finset Plane} (hc : ConvexIndependent ℝ ((↑) : ↥(P:Set Plane) → Plane))
    {a b c x : Plane} (ha : a∈P) (hb : b∈P) (hd : c∈P) (hx : x∈P)
    (na : a≠x) (nb : b≠x) (nc : c≠x) {l r : ℝ} (hl : 0≤l) (hr : 0≤r) (hlr : l+r≤1)
    (eq : (1-l-r) • a + l • b + r • c = x) : False := by
  apply convexIndependent_set_iff_notMem_convexHull_sdiff.mp hc x hx
  apply mem_convexHull_of_exists_fintype (ι:=Fin 3) ![1-l-r,l,r] ![a,b,c]
  · intro i; fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_three]; ring
  · intro i; fin_cases i <;> simp [ha,hb,hd,na,nb,nc]
  · simpa [Fin.sum_univ_three,add_assoc] using eq

theorem slope_strict {a d b c : Plane} (ad : a≠d) (pb : 0<dot a d b) (pc : 0<dot a d c)
    (h : slope a d b < slope a d c) : 0 < det a b c := by
  have num := (div_lt_div_iff₀ pb pc).mp h
  have identity : len a d*det a b c = dot a d b*det a d c-det a d b*dot a d c := by
    dsimp [dot,det,len]; ring
  exact pos_of_mul_pos_right (by rw [identity]; linarith) (norm_pos ad).le

theorem no_equal_ray {P : Finset Plane} (hc : ConvexIndependent ℝ ((↑) : ↥(P:Set Plane) → Plane))
    {a d x y : Plane} (ha : a∈P) (hx : x∈P) (hy : y∈P) (ax : a≠x) (yx : y≠x)
    (px : 0<dot a d x) (py : 0<dot a d y) (short : dot a d x ≤ dot a d y)
    (ray : det a x y=0) : False := by
  let l := dot a d x / dot a d y
  apply no_triangle hc ha hy ha hx ax yx ax (l:=l) (r:=0) (by dsimp [l]; positivity) le_rfl
    (by dsimp [l]; simpa using (div_le_one py).mpr short)
  dsimp [det] at ray
  ext <;> simp only [sub_zero,zero_smul,add_zero,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,l] <;> field_simp [py.ne'] <;> dsimp [dot]
  · linear_combination -(d.2-a.2)*ray
  · linear_combination (d.1-a.1)*ray

theorem sorted_det {P : Finset Plane} (hc : ConvexIndependent ℝ ((↑) : ↥(P:Set Plane) → Plane))
    {a b c d : Plane} (ha : a∈P) (hb : b∈P) (hc' : c∈P) (hd : d∈P)
    (ac : a≠c) (bc : b≠c) (dc : d≠c) (abc : 0<det a b c)
    (abd : 0<det a b d) (acd : 0<det a c d) : 0<det b c d := by
  by_contra! bad
  let l := det a c d / det a b d
  let r := det a b c / det a b d
  have lr : l+r≤1 := by
    dsimp [l,r]
    rw [←add_div,div_le_one abd]
    dsimp [det] at bad ⊢
    linarith
  apply no_triangle hc ha hb hd hc' ac bc dc (by dsimp [l]; positivity) (by dsimp [r]; positivity) lr
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,l,r] <;>
    field_simp [abd.ne'] <;> dsimp [det] <;> ring

theorem slopes_injective {P : Finset Plane}
    (hc : ConvexIndependent ℝ ((↑) : ↥(P:Set Plane) → Plane)) {a d x y : Plane}
    (ha : a∈P) (ad : a≠d) (hx : x∈P) (hy : y∈P) (ax : a≠x) (ay : a≠y)
    (px : 0 < dot a d x) (py : 0 < dot a d y)
    (eq : slope a d x = slope a d y) : x=y := by
  by_contra neq
  have cross := (div_eq_div_iff px.ne' py.ne').mp eq
  have idn : len a d * det a x y = dot a d x*det a d y-det a d x*dot a d y := by
    dsimp [len,det,dot]; ring
  have ray : det a x y = 0 := (mul_eq_zero.mp (show len a d * det a x y = 0 by
    rw [idn]; linarith)).resolve_left (norm_pos ad).ne'
  rcases le_total (dot a d x) (dot a d y) with h|h
  · exact no_equal_ray hc ha hx hy ax (Ne.symm neq) px py h ray
  · exact no_equal_ray hc ha hy hx ay neq py px h (by dsimp [det] at ray ⊢; linarith)

/-- Enumerate the vertices in positive circular order without assuming a polygon structure. -/
theorem ordering (P : Finset Plane) (hn : 2 ≤ P.card)
    (hc : ConvexIndependent ℝ ((↑) : ↥(P:Set Plane) → Plane)) :
    ∃ e : Fin P.card ≃ ↥P, ∀ i j k, i<j → j<k → 0 < det (e i) (e j) (e k) := by
  classical
  obtain ⟨u,hu,v,hv,uv⟩ := Finset.one_lt_card.mp hn
  have non : P.Nonempty := ⟨u,hu⟩
  obtain ⟨⟨a,d⟩,mem,diam⟩ := (P ×ˢ P).exists_max_image (fun w => len w.1 w.2) (non.product non)
  obtain ⟨ha,hd⟩ := Finset.mem_product.mp mem
  have ad : a ≠ d := by
    intro e
    have H := diam (u,v) (Finset.mem_product.mpr ⟨hu,hv⟩)
    simp [e,len] at H
    exact (not_le.mpr (norm_pos uv)) H
  have dp (x : Plane) (hx : x∈P) (ax : x≠a) : 0<dot a d x := by
    have H := diam (d,x) (Finset.mem_product.mpr ⟨hd,hx⟩)
    have hp := norm_pos ax.symm
    dsimp [len] at H hp
    dsimp [dot]
    nlinarith
  obtain ⟨x₀,_,hmin⟩ := P.exists_min_image (slope a d) non
  let key (x : Plane) : ℝ := if x=a then slope a d x₀-1 else slope a d x
  have other (x : Plane) (hx : x∈P) (nx : x≠a) : key a < key x := by
    simp only [key,if_pos rfl,if_neg nx]
    linarith [hmin x hx]
  have amin (x : Plane) (hx : x∈P) : key a ≤ key x := by
    by_cases h:x=a
    · simp [h]
    · exact (other x hx h).le
  have inj : Set.InjOn key P := by
    intro x hx y hy eq
    by_cases nx:x=a
    · subst x
      by_contra ny
      exact (other y hy (Ne.symm ny)).ne eq
    by_cases ny:y=a
    · subst y
      exact False.elim ((other x hx nx).ne' eq)
    exact slopes_injective hc ha ad hx hy (Ne.symm nx) (Ne.symm ny) (dp x hx nx) (dp y hy ny)
      (by simpa [key,nx,ny] using eq)
  let keys := P.image key
  let g (x : ↥P) : ↥keys := ⟨key x, Finset.mem_image_of_mem _ x.property⟩
  have bij : Function.Bijective g := by
    constructor
    · intro x y eq
      exact Subtype.ext (inj x.property y.property (congrArg Subtype.val eq))
    · intro y
      obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp y.property
      exact ⟨⟨x,hx⟩,Subtype.ext eq⟩
  let equiv := Equiv.ofBijective g bij
  let o := keys.orderIsoOfFin (Finset.card_image_of_injOn inj)
  let e : Fin P.card ≃ ↥P := o.toEquiv.trans equiv.symm
  have kval (i : Fin P.card) : key (e i) = (o i).val :=
    congrArg Subtype.val (equiv.apply_symm_apply (o i))
  have inc {i j : Fin P.card} (lt : i<j) : key (e i)<key (e j) := by
    rw [kval,kval]; exact o.strictMono lt
  refine ⟨e,fun i j k ij jk => ?_⟩
  have xy := inc ij
  have yz := inc jk
  have ny : (e j).val ≠ a := fun eq => by
    rw [eq] at xy; exact xy.not_ge (amin _ (e i).property)
  have nz : (e k).val ≠ a := fun eq => by
    rw [eq] at yz; exact yz.not_ge (amin _ (e j).property)
  have syz : slope a d (e j)<slope a d (e k) := by simpa [key,ny,nz] using yz
  have tri := slope_strict ad (dp _ (e j).property ny) (dp _ (e k).property nz) syz
  by_cases nx : (e i).val = a
  · simpa [nx] using tri
  have sxy : slope a d (e i)<slope a d (e j) := by simpa [key,nx,ny] using xy
  apply sorted_det hc ha (e i).property (e j).property (e k).property ny.symm
    (fun eq => xy.ne (congrArg key eq)) (fun eq => yz.ne' (congrArg key eq))
  · exact slope_strict ad (dp _ (e i).property nx) (dp _ (e j).property ny) sxy
  · exact slope_strict ad (dp _ (e i).property nx) (dp _ (e k).property nz) (sxy.trans syz)
  · exact tri

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a8403e5848170a4350f7f586fed9d3298455316/proofs/mo-448407.lean#L45-L57 (via LTS Wiki)
lemma mem_os {a b v : ℝ × ℝ} (h : v ∈ openSegment ℝ a b) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ v = a + t • (b - a) := by
  rw [openSegment_eq_image'] at h
  obtain ⟨t, ⟨h0, h1⟩, rfl⟩ := h
  exact ⟨t, h0, h1, rfl⟩

lemma det_os {a b v : ℝ × ℝ} (h : v ∈ openSegment ℝ a b) (c d : ℝ × ℝ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ det c d v = (1 - t) * det c d a + t * det c d b ∧ det a b v = 0 := by
  obtain ⟨t, h0, h1, rfl⟩ := mem_os h
  refine ⟨t, h0, h1, ?_, ?_⟩ <;>
  · simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a8403e5848170a4350f7f586fed9d3298455316/proofs/mo-448407.lean#L79-L114 (via LTS Wiki)
lemma signs_cross {a b c d : ℝ × ℝ}
    (h1 : det a b c * det a b d < 0) (h2 : det c d a * det c d b < 0) :
    ∃ v, v ∈ openSegment ℝ a b ∧ v ∈ openSegment ℝ c d := by
  set A := det a b c; set B := det a b d; set C := det c d a; set D := det c d b
  have hAB : A - B ≠ 0 := by
    intro h
    have : A = B := by linarith
    rw [this] at h1; nlinarith
  have hCD : C - D ≠ 0 := by
    intro h
    have : C = D := by linarith
    rw [this] at h2; nlinarith
  refine ⟨a + (C / (C - D)) • (b - a), ?_, ?_⟩
  · rw [openSegment_eq_image']
    refine ⟨C / (C - D), ⟨?_, ?_⟩, rfl⟩
    · rcases lt_or_gt_of_ne hCD with h | h
      · apply div_pos_of_neg_of_neg _ h; nlinarith
      · apply div_pos _ h; nlinarith
    · rcases lt_or_gt_of_ne hCD with h | h
      · rw [div_lt_one_of_neg h]; nlinarith
      · rw [div_lt_one h]; nlinarith
  · rw [openSegment_eq_image']
    refine ⟨A / (A - B), ⟨?_, ?_⟩, ?_⟩
    · rcases lt_or_gt_of_ne hAB with h | h
      · apply div_pos_of_neg_of_neg _ h; nlinarith
      · apply div_pos _ h; nlinarith
    · rcases lt_or_gt_of_ne hAB with h | h
      · rw [div_lt_one_of_neg h]; nlinarith
      · rw [div_lt_one h]; nlinarith
    · simp only [A, B, C, D] at hAB hCD ⊢
      ext <;> simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at hAB hCD ⊢ <;> field_simp <;> ring

lemma det_cyc (a b c : ℝ × ℝ) : det b c a = det a b c := by unfold det; ring
lemma det_swap (a b c : ℝ × ℝ) : det a c b = - det a b c := by unfold det; ring

variable {n : ℕ} {p : Fin n → Plane}

def Cyclic (q : Fin n → Plane) : Prop :=
  ∀ i j k, i < j → j < k → 0 < det (q i) (q j) (q k)

theorem outside (hp : Cyclic p) {i j k : Fin n} (ij : i < j)
    (h : ¬ (i < k ∧ k < j)) : 0 ≤ det (p i) (p j) (p k) := by
  rcases lt_trichotomy k i with l|e|g
  · rw [det_cyc (p k)]
    exact (hp _ _ _ l ij).le
  · subst k
    simp [det]
  · rcases lt_trichotomy k j with l|e|g'
    · exact False.elim (h ⟨g, l⟩)
    · subst k
      simp [det, mul_comm]
    · exact (hp _ _ _ ij g').le

theorem inside_neg (hp : Cyclic p) {i j k : Fin n} (ij : i < j) (jk : j < k) :
    det (p i) (p k) (p j) < 0 := by
  rw [det_swap]
  exact neg_neg_of_pos (hp _ _ _ ij jk)

theorem meet {a b c d : Fin n} (hp : Cyclic p) (ab : a < b) (bc : b < c) (cd : c < d) :
    ∃ x, x ∈ openSegment ℝ (p a) (p c) ∧ x ∈ openSegment ℝ (p b) (p d) := by
  apply signs_cross
  · exact mul_neg_of_neg_of_pos (inside_neg hp ab bc) (hp _ _ _ (ab.trans bc) cd)
  · rw [det_cyc (p a)]
    exact mul_neg_of_pos_of_neg (hp _ _ _ ab (bc.trans cd)) (inside_neg hp bc cd)

theorem chord_lock {a b c d : Plane} {x y : Plane}
    (h : det c d a ≠ det c d b)
    (xa : x ∈ openSegment ℝ a b) (xc : x ∈ openSegment ℝ c d)
    (ya : y ∈ openSegment ℝ a b) (yc : y ∈ openSegment ℝ c d) : x = y := by
  obtain ⟨t, _, _, rfl⟩ := mem_os xa
  obtain ⟨u, _, _, rfl⟩ := mem_os ya
  have hx := (det_os xc a b).choose_spec.2.2.2
  have hy := (det_os yc a b).choose_spec.2.2.2
  have eq : (t-u) * (det c d a - det c d b) = 0 := by
    simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at hx hy ⊢
    linear_combination hy - hx
  rw [sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr h))]

theorem alternating (hp : Cyclic p) {a b c d : Fin n} {x : Plane}
    (cd : c < d)
    (xa : x ∈ openSegment ℝ (p a) (p b)) (xc : x ∈ openSegment ℝ (p c) (p d))
    (ac : a < c) : c < b ∧ b < d := by
  by_contra bad
  have h : 0 < det (p c) (p d) (p a) := by
    rw [det_cyc (p a)]
    exact hp _ _ _ ac cd
  obtain ⟨t, ht, ht', e, _⟩ := det_os xa (p c) (p d)
  have z := (det_os xc (p a) (p b)).choose_spec.2.2.2
  exact (ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht') h)
    (mul_nonneg ht.le (outside hp cd bad)))) (e.symm.trans z)

theorem same_start (hp : Cyclic p) {a b d : Fin n} {x : Plane}
    (ab : a < b) (ad : a < d)
    (xa : x ∈ openSegment ℝ (p a) (p b)) (xd : x ∈ openSegment ℝ (p a) (p d)) :
    b = d := by
  obtain ⟨t, ht, _, e, _⟩ := det_os xa (p a) (p d)
  have z := (det_os xd (p a) (p b)).choose_spec.2.2.2
  have za : det (p a) (p d) (p a) = 0 := by simp [det]
  rw [z, za, mul_zero, zero_add] at e
  have zb := (mul_eq_zero.mp e.symm).resolve_left ht.ne'
  rcases lt_trichotomy b d with l|eq|g
  · exact False.elim ((inside_neg hp ab l).ne zb)
  · exact eq
  · exact False.elim ((hp _ _ _ ad g).ne' zb)

end

section

variable {n : ℕ} {p : Fin n → Plane}

theorem independent_parabola (n : ℕ) :
    ConvexIndependent ℝ (fun i : Fin n => ((i.val : ℝ), (i.val : ℝ)^2)) := by
  apply convexIndependent_iff_notMem_convexHull_sdiff.mpr
  intro i s h
  let t : ℝ := i.val
  let f : Plane → ℝ := fun a => a.2 - 2*t*a.1
  have lin : IsLinearMap ℝ f := by
    constructor
    · intro a b
      simp only [f,Prod.fst_add,Prod.snd_add]
      ring
    · intro k a
      simp only [f,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
  have hh := convex_halfSpace_gt lin (-(t^2))
  have h' : -(t^2) < f (t,t^2) := by
    refine convexHull_min ?_ hh h
    rintro _ ⟨j,hj,rfl⟩
    have ne : (j.val : ℝ) ≠ t := by
      dsimp [t]
      exact_mod_cast (mt Fin.ext (show j ≠ i from hj.2))
    change -(t^2) < (j.val : ℝ)^2 - 2*t*j.val
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
  dsimp [f] at h'
  linarith

theorem arrange (hp : ConvexIndependent ℝ p) (hn : 4 ≤ n) :
    ∃ e : Equiv.Perm (Fin n), Cyclic (p ∘ e) := by
  classical
  let P := univ.image p
  have hc : P.card = n := by
    rw [show P = univ.image p from rfl, card_image_of_injective _ hp.injective]
    simp
  have hP : (P : Set Plane) = Set.range p := by simp [P]
  have ci : ConvexIndependent ℝ ((↑) : ↥(P : Set Plane) → Plane) := by
    rw [hP]
    exact hp.range
  obtain ⟨o,ho⟩ := ordering P (by omega) ci
  let g : Fin n → ↥P := fun i => ⟨p i,mem_image_of_mem p (mem_univ _)⟩
  have hg : Function.Bijective g := by
    constructor
    · intro i j e
      exact hp.injective (congrArg Subtype.val e)
    · intro z
      obtain ⟨i,_,h⟩ := mem_image.mp z.property
      exact ⟨i,Subtype.ext h⟩
  let e := Equiv.ofBijective g hg
  let r := finCongr hc.symm
  let σ := r.trans (o.trans e.symm)
  have E (i : Fin n) : p (σ i) = (o (r i)).val :=
    congrArg Subtype.val (e.apply_symm_apply (o (r i)))
  refine ⟨σ, fun i j k ij jk => ?_⟩
  simp only [Function.comp_apply,E]
  apply ho
  · exact ij
  · exact jk

theorem same_points (p : Fin n → Plane) (e : Equiv.Perm (Fin n)) :
    crossingPoints (p ∘ e) = crossingPoints p := by
  ext x
  constructor
  · rintro ⟨a,h,h'⟩
    exact ⟨a.trans e.toEmbedding,h,h'⟩
  · rintro ⟨a,h,h'⟩
    refine ⟨a.trans e.symm.toEmbedding, ?_⟩
    simpa using And.intro h h'

theorem choose_polygon (hn : 4 ≤ n) :
    ∃ p : Fin n → Plane, ConvexIndependent ℝ p ∧ Cyclic p ∧
      (crossingPoints p).ncard = fewestCrossings n := by
  let B := {m : ℕ | ∃ p : Fin n → Plane,
    ConvexIndependent ℝ p ∧ (crossingPoints p).ncard = m}
  have hb : B.Nonempty := ⟨_,_,independent_parabola n,rfl⟩
  obtain ⟨p,hp,he⟩ := Nat.sInf_mem hb
  obtain ⟨e,ho⟩ := arrange hp hn
  exact ⟨p ∘ e, hp.comp_embedding e.toEmbedding, ho, (congrArg Set.ncard (same_points p e)).trans he⟩

end

section

open scoped Classical

variable {n : ℕ} {p : Fin n → Plane} {x y : Plane}

abbrev Chord (k : ℕ) := Fin k × Fin k

def ends (u : Chord n) : Finset (Fin n) := {u.1, u.2}

def pencils (p : Fin n → Plane) (x : Plane) : Finset (Chord n) := by
  classical
  exact univ.filter (fun u => u.1 < u.2 ∧ x ∈ openSegment ℝ (p u.1) (p u.2))

variable {u v : Chord n}

theorem mem_pc : u ∈ pencils p x ↔
    u.1 < u.2 ∧ x ∈ openSegment ℝ (p u.1) (p u.2) := by simp [pencils]

theorem follows (hp : Cyclic p) (hu : u ∈ pencils p x) (hv : v ∈ pencils p x)
    (lt : u.1 < v.1) : v.1 < u.2 ∧ u.2 < v.2 :=
  alternating hp (mem_pc.mp hv).1 (mem_pc.mp hu).2 (mem_pc.mp hv).2 lt

theorem start_inj (hp : Cyclic p) (x : Plane) : Set.InjOn Prod.fst (pencils p x : Set (Chord n)) := by
  rintro ⟨a,b⟩ hu ⟨c,d⟩ hv (e : a = c)
  subst c
  exact Prod.ext rfl (same_start hp (mem_pc.mp hu).1 (mem_pc.mp hv).1
    (mem_pc.mp hu).2 (mem_pc.mp hv).2)

theorem directions (hp : Cyclic p) (hu : u ∈ pencils p x)
    (hv : v ∈ pencils p x) (ne : u ≠ v) :
    (u.1 < v.1 ∧ v.1 < u.2 ∧ u.2 < v.2) ∨
    (v.1 < u.1 ∧ u.1 < v.2 ∧ v.2 < u.2) := by
  rcases lt_or_gt_of_ne (mt (start_inj hp x hu hv) ne) with l|g
  · exact Or.inl ⟨l, follows hp hu hv l⟩
  · exact Or.inr ⟨g, follows hp hv hu g⟩

theorem ends_disjoint (hp : Cyclic p) (hu : u ∈ pencils p x) (hv : v ∈ pencils p x)
    (ne : u ≠ v) : Disjoint (ends u) (ends v) := by
  have h := directions hp hu hv ne
  simp only [disjoint_left, ends, mem_insert, mem_singleton]
  intro i hi hj
  omega

theorem ends_inj (hp : Cyclic p) (x : Plane) : Set.InjOn ends (pencils p x : Set (Chord n)) := by
  intro u hu v hv he
  by_contra ne
  have hm : u.1 ∈ ends u := by simp [ends]
  exact disjoint_left.mp (ends_disjoint hp hu hv ne) hm (he ▸ hm)

theorem determines_lt (hp : Cyclic p) (ux : u ∈ pencils p x) (vx : v ∈ pencils p x)
    (uy : u ∈ pencils p y) (vy : v ∈ pencils p y) (lt : u.1 < v.1) : x = y := by
  obtain ⟨l,r⟩ := follows hp ux vx lt
  apply chord_lock _ (mem_pc.mp ux).2 (mem_pc.mp vx).2 (mem_pc.mp uy).2 (mem_pc.mp vy).2
  rw [det_cyc (p u.1)]
  exact ((inside_neg hp l r).trans (hp _ _ _ lt (l.trans r))).ne'

theorem determines (hp : Cyclic p) (ux : u ∈ pencils p x) (vx : v ∈ pencils p x)
    (uy : u ∈ pencils p y) (vy : v ∈ pencils p y) (ne : u ≠ v) : x = y := by
  rcases lt_or_gt_of_ne (mt (start_inj hp x ux vx) ne) with l|g
  · exact determines_lt hp ux vx uy vy l
  · exact determines_lt hp vx ux vy uy g

theorem images (p : Fin n → Plane) (x : Plane) :
    (pencils p x).image ends =
    ((univ : Finset (Fin n)).powersetCard 2).filter
      (fun e => ∃ a∈e, ∃ b∈e, a≠b ∧ x∈openSegment ℝ (p a) (p b)) := by
  classical
  ext s
  rw [mem_image, mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨l,h⟩ := mem_pc.mp hu
    exact ⟨⟨subset_univ _, card_pair l.ne⟩,u.1,by simp [ends],u.2,by simp [ends],l.ne,h⟩
  · rintro ⟨⟨_,hc⟩,a,ha,b,hb,ne,h⟩
    have e : ({a,b} : Finset (Fin n)) = s :=
      eq_of_subset_of_card_le (by
        intro t ht
        rcases mem_insert.mp ht with rfl|h
        · exact ha
        · exact (mem_singleton.mp h).symm ▸ hb) (by rw [hc,card_pair ne])
    rcases lt_or_gt_of_ne ne with l|g
    · exact ⟨(a,b),mem_pc.mpr ⟨l,h⟩,e⟩
    · rw [openSegment_symm] at h
      exact ⟨(b,a),mem_pc.mpr ⟨g,h⟩,(pair_comm b a).trans e⟩

end

section

variable {n : ℕ} {p : Fin n → Plane} {x : Plane}

/-- A crossing is precisely a pencil with at least two diagonals. -/
theorem reaches (hp : Cyclic p) {u v : Chord n} (hu : u ∈ pencils p x)
    (hv : v ∈ pencils p x) (lt : u.1 < v.1) : x ∈ crossingPoints p := by
  have ⟨h1,h2⟩ := follows hp hu hv lt
  let a : Fin 4 → Fin n := ![u.1,u.2,v.1,v.2]
  have inj : Function.Injective a := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [a] <;> omega
  exact ⟨⟨a,inj⟩,(mem_pc.mp hu).2,(mem_pc.mp hv).2⟩

theorem as_pair {a b : Fin n} (ne : a ≠ b) (h : x ∈ openSegment ℝ (p a) (p b)) :
    ∃ u ∈ pencils p x, u.1 = a ∨ u.1 = b := by
  rcases lt_or_gt_of_ne ne with l|g
  · exact ⟨(a,b), mem_pc.mpr ⟨l,h⟩,Or.inl rfl⟩
  · rw [openSegment_symm] at h
    exact ⟨(b,a), mem_pc.mpr ⟨g,h⟩,Or.inr rfl⟩

theorem two (h : x ∈ crossingPoints p) : 2 ≤ (pencils p x).card := by
  obtain ⟨a,h1,h2⟩ := h
  obtain ⟨u,hu,s⟩ := as_pair (a.injective.ne (by decide : (0 : Fin 4) ≠ 1)) h1
  obtain ⟨v,hv,t⟩ := as_pair (a.injective.ne (by decide : (2 : Fin 4) ≠ 3)) h2
  refine one_lt_card.mpr ⟨u,hu,v,hv,?_⟩
  intro e
  subst v
  rcases s with s|s <;> rcases t with t|t <;> have bad := a.injective (s.symm.trans t) <;> revert bad <;> decide

theorem finite_points (hp : Cyclic p) : (crossingPoints p).Finite := by
  classical
  have H (z : crossingPoints p) : ∃ w : Chord n × Chord n,
      w.1 ∈ pencils p z.val ∧ w.2 ∈ pencils p z.val ∧ w.1 ≠ w.2 := by
    obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (two z.property)
    exact ⟨(u,v),hu,hv,ne⟩
  let f (z : crossingPoints p) := (H z).choose
  have hf (z : crossingPoints p) : (f z).1 ∈ pencils p z.val ∧
      (f z).2 ∈ pencils p z.val ∧ (f z).1 ≠ (f z).2 := (H z).choose_spec
  have inj : Function.Injective f := by
    intro z t e
    have h := hf t
    rw [← e] at h
    exact Subtype.ext (determines hp (hf z).1 (hf z).2.1 h.1 h.2.1 h.2.2)
  exact Finite.of_injective f inj

end

section

variable {n : ℕ} {p : Fin n → Plane} {x : Plane}

def footprint (s : Finset (Chord n)) : Finset (Fin n) := s.biUnion ends

theorem footprint_pair (a b c d : Fin n) :
    footprint {(a,c),(b,d)} = {a,b,c,d} := by
  ext i
  simp [footprint, ends]
  tauto

theorem expose {s : Finset (Chord n)} (hp : Cyclic p)
    (h : s ∈ (pencils p x).powersetCard 2) :
    ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ (a,c) ∈ pencils p x ∧
      (b,d) ∈ pencils p x ∧ s = {(a,c),(b,d)} := by
  obtain ⟨sub,card⟩ := mem_powersetCard.mp h
  obtain ⟨u,v,ne,rfl⟩ := card_eq_two.mp card
  have hu := sub (mem_insert_self u _)
  have hv := sub (mem_insert_of_mem (mem_singleton_self v))
  rcases lt_or_gt_of_ne (mt (start_inj hp x hu hv) ne) with l|g
  · obtain ⟨l₁,l₂⟩ := follows hp hu hv l
    exact ⟨u.1,v.1,u.2,v.2,l,l₁,l₂,hu,hv,rfl⟩
  · obtain ⟨l₁,l₂⟩ := follows hp hv hu g
    exact ⟨v.1,u.1,v.2,u.2,g,l₁,l₂,hv,hu,pair_comm ..⟩

theorem peel {a b : Fin n} {S T : Finset (Fin n)}
    (e : insert a S = insert b T)
    (ha : ∀ x ∈ S, a < x) (hb : ∀ x ∈ T, b < x) : a = b ∧ S = T := by
  have hab : a = b := by
    by_contra ne
    have am : a ∈ insert b T := e ▸ mem_insert_self _ _
    have bm : b ∈ insert a S := e.symm ▸ mem_insert_self _ _
    exact (ha b ((mem_insert.mp bm).resolve_left (Ne.symm ne))).not_gt
      (hb a ((mem_insert.mp am).resolve_left ne))
  subst b
  have na : a ∉ S := fun h => lt_irrefl _ (ha a h)
  have nb : a ∉ T := fun h => lt_irrefl _ (hb a h)
  exact ⟨rfl,by simpa [na,nb] using congrArg (fun s : Finset (Fin n) => s.erase a) e⟩

theorem four_sorted {a b c d e f g h : Fin n} (ab : a < b) (bc : b < c) (cd : c < d)
    (ef : e < f) (fg : f < g) (gh : g < h)
    (eq : ({a,b,c,d} : Finset (Fin n)) = {e,f,g,h}) : a = e ∧ b = f ∧ c = g ∧ d = h := by
  obtain ⟨ae,t⟩ := peel eq (by simp [ab,ab.trans bc,(ab.trans bc).trans cd])
    (by simp [ef,ef.trans fg,(ef.trans fg).trans gh])
  obtain ⟨bf,t'⟩ := peel t (by simp [bc,bc.trans cd]) (by simp [fg,fg.trans gh])
  obtain ⟨cg,t''⟩ := peel t' (by simp [cd]) (by simp [gh])
  exact ⟨ae,bf,cg,by simpa using t''⟩

theorem four_card {a b c d : Fin n} (ab : a < b) (bc : b < c) (cd : c < d) :
    ({a,b,c,d} : Finset (Fin n)).card = 4 := by
  simp [ab.ne, bc.ne, cd.ne, (ab.trans bc).ne, (bc.trans cd).ne, ((ab.trans bc).trans cd).ne]

theorem four_decomp {s : Finset (Fin n)} (h : s.card = 4) :
    ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ ({a,b,c,d} : Finset (Fin n)) = s := by
  let f := s.orderEmbOfFin h
  have hf (i : Fin 4) : f i ∈ s := s.orderEmbOfFin_mem h i
  have ab := f.strictMono (by decide : (0 : Fin 4) < 1)
  have bc := f.strictMono (by decide : (1 : Fin 4) < 2)
  have cd := f.strictMono (by decide : (2 : Fin 4) < 3)
  refine ⟨_,_,_,_,ab,bc,cd,eq_of_subset_of_card_le ?_ (by rw [h,four_card ab bc cd])⟩
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl <;> apply hf

end

section

variable {n : ℕ} {p : Fin n → Plane}

/-- The four sorted endpoints are a complete invariant of a crossing pair,
    even if the intersection also lies on other diagonals. -/
theorem count (hp : Cyclic p) (X : Finset Plane) (hX : (X : Set Plane) = crossingPoints p) :
    (∑ x ∈ X, (pencils p x).card.choose 2) = n.choose 4 := by
  classical
  let B (x : Plane) := (pencils p x).powersetCard 2
  calc
    _ = (X.sigma B).card := by simp only [card_sigma,B,card_powersetCard]
    _ = ((univ : Finset (Fin n)).powersetCard 4).card := by
      refine card_bij (fun z _ => footprint z.2) ?_ ?_ ?_
      · rintro ⟨x,s⟩ h
        obtain ⟨a,b,c,d,ab,bc,cd,_,_,eq⟩ := expose (x:=x) (s:=s) hp (mem_sigma.mp h).2
        change footprint s ∈ _
        subst s
        exact mem_powersetCard.mpr ⟨subset_univ _,by rw [footprint_pair,four_card ab bc cd]⟩
      · rintro ⟨x,s⟩ hs ⟨y,t⟩ ht eq
        obtain ⟨a,b,c,d,ab,bc,cd,u,v,es⟩ := expose (x:=x) (s:=s) hp (mem_sigma.mp hs).2
        obtain ⟨e,f,g,h,ef,fg,gh,w,z,et⟩ := expose (x:=y) (s:=t) hp (mem_sigma.mp ht).2
        change footprint s = footprint t at eq
        subst s t
        simp only [footprint_pair] at eq
        obtain ⟨rfl,rfl,rfl,rfl⟩ := four_sorted ab bc cd ef fg gh eq
        have xy := determines_lt hp u v w z ab
        subst y
        rfl
      · intro s hs
        obtain ⟨a,b,c,d,ab,bc,cd,eq⟩ := four_decomp (mem_powersetCard.mp hs).2
        obtain ⟨x,h1,h2⟩ := meet hp ab bc cd
        have u : (a,c) ∈ pencils p x := mem_pc.mpr ⟨ab.trans bc,h1⟩
        have v : (b,d) ∈ pencils p x := mem_pc.mpr ⟨bc.trans cd,h2⟩
        have hx : x ∈ X := show x ∈ (X : Set Plane) from hX.symm ▸ reaches hp u v ab
        have pair : ({(a,c),(b,d)} : Finset (Chord n)) ∈ B x := by
          apply mem_powersetCard.mpr
          refine ⟨?_,card_pair (fun e => ab.ne (congrArg Prod.fst e))⟩
          intro k hk
          rcases mem_insert.mp hk with rfl|e
          · exact u
          · exact (mem_singleton.mp e).symm ▸ v
        exact ⟨⟨x,_⟩,mem_sigma.mpr ⟨hx,pair⟩,(footprint_pair a b c d).trans eq⟩
    _ = _ := by simp

end

section

variable {n : ℕ} {p : Fin n → Plane} {x y : Plane}

abbrev Label (n : ℕ) := (Fin n × Fin n × Bool) × (ℕ × ℕ)

def weight (u : Chord n) : ℕ := u.1.val + u.2.val

/-- The Boolean records the unique wrap in the pencil. Across the wrap, the
    two endpoints of the next chord exchange roles. Store the sum of the
    two forward gaps and the first gap. -/
def code (u v : Chord n) : Label n :=
  if u.1 < v.1 then
    ((u.1,u.2,false), (v.1.val-u.1.val + (v.2.val-u.2.val), v.1.val-u.1.val))
  else
    ((u.1,u.2,true), (v.2.val-u.1.val + (n+v.1.val-u.2.val), v.2.val-u.1.val))

theorem recover_start (u v : Chord n) :
    ((code u v).1.1,(code u v).1.2.1) = u := by
  unfold code
  split <;> rfl

variable {u v w : Chord n}

theorem balance (hp : Cyclic p) (hu : u ∈ pencils p x) (hv : v ∈ pencils p x) (ne : u ≠ v) :
    (code u v).2.1 + weight u = weight v + (if u.1 < v.1 then 0 else n) ∧
    1 ≤ (code u v).2.1 ∧ (code u v).2.1 ≤ n ∧ (code u v).2.2 < (code u v).2.1 := by
  have d := directions hp hu hv ne
  unfold code weight
  split_ifs <;> dsimp only <;> omega

theorem recover_next (hp : Cyclic p) (ux : u ∈ pencils p x) (vx : v ∈ pencils p x)
    (uy : u ∈ pencils p y) (wy : w ∈ pencils p y) (ne : u ≠ v) (ne' : u ≠ w)
    (eq : code u v = code u w) : v = w := by
  have d := directions hp ux vx ne
  have d' := directions hp uy wy ne'
  unfold code at eq
  split_ifs at eq <;> simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false] at eq <;>
    apply Prod.ext <;> apply Fin.ext <;> omega

/-- The same label in two pencils determines the same two distinct chords. -/
theorem recover_point (hp : Cyclic p) {u' : Chord n}
    (ux : u ∈ pencils p x) (vx : v ∈ pencils p x)
    (uy : u' ∈ pencils p y) (wy : w ∈ pencils p y) (ne : u ≠ v) (ne' : u' ≠ w)
    (eq : code u v = code u' w) : x = y := by
  have start : u = u' := by rw [← recover_start u v,eq,recover_start]
  subst u'
  have nextEq := recover_next hp ux vx uy wy ne ne' eq
  subst w
  exact determines hp ux vx uy wy ne

theorem ordered_pencil (hp : Cyclic p) (x : Plane) {m : ℕ} (hm : (pencils p x).card = m) :
    ∃ f : Fin m → Chord n, (∀ i, f i ∈ pencils p x) ∧ StrictMono (fun i => (f i).1) := by
  let T := (pencils p x).image Prod.fst
  have ht : T.card = m := (card_image_of_injOn (start_inj hp x)).trans hm
  let a := T.orderEmbOfFin ht
  have lift (i : Fin m) : ∃ u ∈ pencils p x, u.1 = a i :=
    mem_image.mp (T.orderEmbOfFin_mem ht i)
  refine ⟨fun i => (lift i).choose, fun i => (lift i).choose_spec.1, ?_⟩
  intro i j ij
  dsimp only
  rw [(lift i).choose_spec.2, (lift j).choose_spec.2]
  exact a.strictMono ij

end

section

variable {n : ℕ} {p : Fin n → Plane} {x : Plane}

def Valid (p : Fin n → Plane) (x : Plane) (L : Finset (Label n)) : Prop :=
  L.card = (pencils p x).card ∧ (∑ e ∈ L, e.2.1) = n ∧
    ∀ e ∈ L, ∃ u ∈ pencils p x, ∃ v ∈ pencils p x, u ≠ v ∧ code u v = e

/-- In order of increasing first endpoint, the second endpoints are also
    increasing. The last chord returns to the first. Summing the local
    balance identity cancels both lists of endpoints, leaving exactly n. -/
theorem make_labels (hp : Cyclic p) (x : Plane) {m : ℕ} (hm : (pencils p x).card = m+1)
    (pos : 0 < m) : ∃ L, Valid p x L := by
  classical
  obtain ⟨f,hf,mono⟩ := ordered_pencil hp x hm
  let R := finRotate (m+1)
  have ne (i : Fin (m+1)) : f i ≠ f (R i) := by
    intro e
    have fix : i = R i := mono.injective (congrArg Prod.fst e)
    by_cases l : i = Fin.last m
    · subst i
      rw [show R (Fin.last m) = 0 from finRotate_last] at fix
      have eq := congrArg Fin.val fix
      simp at eq
      omega
    · exact ((lt_finRotate_iff_ne_last i).mpr l).ne fix
  let T (i : Fin (m+1)) := code (f i) (f (R i))
  have inj : Function.Injective T := by
    intro i j e
    have h : f i = f j := by
      rw [← recover_start (f i) (f (R i))]
      change ((T i).1.1,(T i).1.2.1) = _
      rw [e]
      exact recover_start _ _
    exact mono.injective (congrArg Prod.fst h)
  have localSum (i : Fin (m+1)) :
      (T i).2.1 + weight (f i) = weight (f (R i)) + (if i = Fin.last m then n else 0) := by
    have h := (balance hp (hf i) (hf (R i)) (ne i)).1
    have iff' : (f i).1 < (f (R i)).1 ↔ i ≠ Fin.last m :=
      mono.lt_iff_lt.trans (lt_finRotate_iff_ne_last i)
    rw [if_congr iff' rfl rfl] at h
    by_cases l : i = Fin.last m <;> simpa [l,T] using h
  refine ⟨univ.image T,?_,?_,?_⟩
  · rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin, hm]
  · rw [sum_image inj.injOn]
    have h := sum_congr (s₁:=(univ : Finset (Fin (m+1)))) rfl (fun i _ => localSum i)
    rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp R (fun i => weight (f i))] at h
    simp only [sum_ite_eq',mem_univ,if_true] at h
    omega
  · intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact ⟨f i,hf i,f (R i),hf (R i),ne i,rfl⟩

theorem all_labels (hp : Cyclic p) (X : Finset Plane) (hX : (X : Set Plane) = crossingPoints p) :
    ∃ L : Plane → Finset (Label n), (∀ x ∈ X, (L x).card = (pencils p x).card ∧
      (∑ e ∈ L x, e.2.1) = n ∧ ∀ e ∈ L x, 1 ≤ e.2.1 ∧ e.2.1 ≤ n ∧ e.2.2 < e.2.1) ∧
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (L x) (L y) := by
  classical
  have get (x : Plane) (hx : x ∈ X) : ∃ L, Valid p x L := by
    have h := two (p:=p) (x:=x) (hX ▸ (show x ∈ (X : Set Plane) from hx))
    exact make_labels hp x (m:=(pencils p x).card - 1) (by omega) (by omega)
  let L (x : Plane) := if hx : x ∈ X then (get x hx).choose else ∅
  have good (x : Plane) (hx : x ∈ X) : Valid p x (L x) := by
    simp only [L,dif_pos hx]
    exact (get x hx).choose_spec
  refine ⟨L,?_,?_⟩
  · intro x hx
    refine ⟨(good x hx).1,(good x hx).2.1,?_⟩
    intro e he
    obtain ⟨u,hu,v,hv,ne,rfl⟩ := (good x hx).2.2 e he
    exact (balance hp hu hv ne).2
  · intro x hx y hy ne
    apply disjoint_left.mpr
    intro e ex ey
    obtain ⟨u,hu,v,hv,d,rfl⟩ := (good x hx).2.2 e ex
    obtain ⟨w,hw,z,hz,d',eq⟩ := (good y hy).2.2 _ ey
    exact ne (recover_point hp hu hv hw hz d d' eq.symm)

end

/-- Simultaneous incidence and coding theorem for a cyclically ordered configuration. -/
theorem incidences {n : ℕ} {p : Fin n → Plane} (hp : Cyclic p) :
    ∃ (X : Finset Plane) (L : Plane → Finset (Label n)),
      (X : Set Plane) = crossingPoints p ∧
      (∑ x ∈ X, (pencils p x).card.choose 2) = n.choose 4 ∧
      (∀ x ∈ X, 2 ≤ (pencils p x).card ∧
        ∀ u ∈ pencils p x, ∀ v ∈ pencils p x, u ≠ v → Disjoint (ends u) (ends v)) ∧
      (∀ x ∈ X, (L x).card = (pencils p x).card ∧ (∑ e ∈ L x, e.2.1) = n ∧
        ∀ e ∈ L x, 1 ≤ e.2.1 ∧ e.2.1 ≤ n ∧ e.2.2 < e.2.1) ∧
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (L x) (L y) := by
  classical
  let X := (finite_points hp).toFinset
  have hX : (X : Set Plane) = crossingPoints p := Set.Finite.coe_toFinset _
  obtain ⟨L,hL,hD⟩ := all_labels hp X hX
  refine ⟨X,L,hX,count hp X hX,?_,hL,hD⟩
  intro x hx
  have cx : x ∈ crossingPoints p := hX ▸ (show x ∈ (X : Set Plane) from hx)
  exact ⟨two cx, fun _ hu _ hv ne => ends_disjoint hp hu hv ne⟩

end
end ChordPencil

open ChordPencil

theorem OMA.solution : OMA.R_mo_212361_R1_H2_R1.H1 := by
  classical
  intro n hn
  obtain ⟨p,ci,hp,hm⟩ := choose_polygon hn
  obtain ⟨X,L,hX,number,pairs,labels,apart⟩ := incidences hp
  have sizes (x : Plane) : ((pencils p x).image ends).card = (pencils p x).card :=
    Finset.card_image_of_injOn (ends_inj hp x)
  refine ⟨p, ci, ?_⟩
  dsimp only
  simp_rw [← images]
  refine ⟨X,L,hX,?_,?_,?_,?_,apart⟩
  · rw [← Set.ncard_coe_finset,hX,hm]
  · simpa only [sizes] using number
  · intro x hx
    rw [sizes]
    refine ⟨(pairs x hx).1,?_⟩
    intro a ha b hb ne
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
    exact (pairs x hx).2 u hu v hv (fun e => ne (congrArg ends e))
  · intro x hx
    rw [sizes]
    obtain ⟨card,total,valid⟩ := labels x hx
    exact ⟨card,total.le,valid⟩
