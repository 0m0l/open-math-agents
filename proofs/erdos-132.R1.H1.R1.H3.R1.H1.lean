import OMAReductions.R_erdos_132_R1_H1_R1_H3_R1
import Mathlib

namespace OMA.Erdos132Odd

open AffineMap Finset
open scoped EuclideanGeometry

noncomputable section

private abbrev Pt := EuclideanSpace ℝ (Fin 2)

/- The cap-shortening and cyclic-order lemmas are adapted from
   proofs/Erdos660.erdos_660.variants.altman_planar.lean, formalizing Altman's
   "Some theorems on convex polygons" (1972), §III. -/

private def turn (a b c : Pt) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private theorem turn_cycle (a b c : Pt) : turn b c a = turn a b c := by unfold turn; ring
private theorem turn_swap (a b c : Pt) : turn c b a = - turn a b c := by unfold turn; ring

@[simp]
private theorem turn_right_eq (a b : Pt) : turn a b b = 0 := by unfold turn; ring

private theorem line_turn (p q z : Pt) (a : ℝ) :
    turn p (lineMap p q a) z = a * turn p q z := by
  simp only [turn, lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul]
  ring

private theorem intercept (σ : ℝ) (p q z A : Pt)
    (h : σ * turn p q A + σ * turn p z q ≠ 0) :
    lineMap z A (σ * turn p z q / (σ * turn p q A + σ * turn p z q)) =
      lineMap p q (σ * turn A p z / (σ * turn p q A + σ * turn p z q)) := by
  have hz (h : 0 < 2) : (⟨0,h⟩ : Fin 2) = 0 := rfl
  have ho (h : 1 < 2) : (⟨1,h⟩ : Fin 2) = 1 := rfl
  ext i
  fin_cases i <;>
    simp only [lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul] <;>
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_add' _ _ _ h, div_add' _ _ _ h,
      div_left_inj' h] <;> simp only [turn, hz, ho] <;> ring

private theorem dilate_dist (z A B : Pt) (t : ℝ) :
    dist (lineMap z A t) (lineMap z B t) = |t| * dist A B := by
  rw [dist_eq_norm, lineMap_apply_module', lineMap_apply_module', add_sub_add_right_eq_sub,
    ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]

private theorem intercept_dist (A B z : Pt) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t)
    (hst : s ≤ t) (hd : dist A z ≤ dist A B) :
    dist (lineMap z A s) z ≤ dist (lineMap z A s) (lineMap z B t) := by
  let P := lineMap z A (s / t)
  have hP : lineMap z P t = lineMap z A s := by
    rw [show P = _ from rfl, lineMap_lineMap_right]
    congr 1
    field_simp
  have hseg : 0 ≤ 1 - s/t := sub_nonneg.mpr ((div_le_one ht).2 hst)
  have he : dist A P + dist P z = dist A z := by
    rw [show P = _ from rfl, dist_right_lineMap, dist_lineMap_left,
      Real.norm_eq_abs, abs_of_nonneg hseg, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hs ht.le), dist_comm A z]
    ring
  have hcut : dist P z ≤ dist P B := by linarith [dist_triangle A P B]
  rw [← hP, dist_lineMap_left, dilate_dist, Real.norm_eq_abs, dist_comm z P]
  exact mul_le_mul_of_nonneg_left hcut (abs_nonneg t)

/-- When the diameter end A lies farther than B from the chord line,
the distance from p to each intervening vertex is strictly shorter than pq. -/
private theorem shorten_left (σ : ℝ) (A p z q B : Pt)
    (hv : 0 ≤ σ * turn p q B) (hvu : σ * turn p q B ≤ σ * turn p q A)
    (hw : 0 < σ * turn p z q) (hap : 0 < σ * turn A p z)
    (hqb : 0 ≤ σ * turn z q B) (hab : 0 ≤ σ * turn A z B)
    (hd : dist A z ≤ dist A B) : dist p z < dist p q := by
  let u := σ * turn p q A
  let v := σ * turn p q B
  let w := σ * turn p z q
  have hu : 0 ≤ u := hv.trans hvu
  have hv' : 0 ≤ v := hv
  have hw' : 0 < w := hw
  have hu' : 0 < u + w := by positivity
  have hvw : 0 < v + w := by positivity
  let a := σ * turn A p z / (u+w)
  let b := σ * turn B p z / (v+w)
  let s := w / (u+w)
  let t := w / (v+w)
  have ha : 0 < a := div_pos hap hu'
  have hgap : σ * turn B p z * (u+w) - σ * turn A p z * (v+w) =
      w * (σ * turn A z B) := by dsimp [u,v,w,turn]; ring
  have hab' : a ≤ b := (div_le_div_iff₀ hu' hvw).2 (by nlinarith [mul_nonneg hw'.le hab])
  have hb : b ≤ 1 := by
    apply (div_le_one hvw).2
    have : v + w - σ * turn B p z = σ * turn z q B := by dsimp [v,w,turn]; ring
    linarith
  have hQ : lineMap z A s = lineMap p q a := intercept σ p q z A hu'.ne'
  have hR : lineMap z B t = lineMap p q b := intercept σ p q z B hvw.ne'
  have hst : s ≤ t := div_le_div_of_nonneg_left hw'.le hvw (by dsimp [u,v]; linarith)
  have hQR := intercept_dist A B z (div_nonneg hw'.le hu'.le) (div_pos hw' hvw) hst hd
  rw [hQ, hR] at hQR
  have htri : dist p z < dist p (lineMap p q a) + dist (lineMap p q a) z := by
    apply dist_lt_dist_add_dist_iff.2
    rintro ⟨r, _, hr⟩
    have he := congrArg (fun X => σ * turn p X z) hr
    simp only [line_turn] at he
    have h0 : turn p z z = 0 := by unfold turn; ring
    have hneg : turn p q z = -turn p z q := by unfold turn; ring
    rw [h0, hneg] at he
    nlinarith [mul_pos ha hw]
  rw [dist_left_lineMap, Real.norm_eq_abs, abs_of_pos ha] at htri
  rw [dist_lineMap_lineMap, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab')] at hQR
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (dist_nonneg (x:=p) (y:=q))]

/-- In the oriented portion of a convex polygon running from one end of a
diameter to the other, one of the two ways of trimming a proper subchain
strictly shortens its chord. -/
private theorem trim (v : ℕ → Pt) (k : ℕ)
    (orient : ∀ a b c : ℕ, a < b → b < c → c ≤ k → 0 < turn (v a) (v b) (v c))
    (diam : ∀ a b : ℕ, dist (v a) (v b) ≤ dist (v 0) (v k))
    (p q : ℕ) (hpq : p + 1 < q) (hqk : q ≤ k) (hproper : 0 < p ∨ q < k) :
    dist (v p) (v (q-1)) < dist (v p) (v q) ∨
      dist (v (p+1)) (v q) < dist (v p) (v q) := by
  have pq : p < q := by omega
  have zp : 0 ≤ turn (v 0) (v p) (v q) := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp [turn]
    · exact (orient 0 p q hp pq hqk).le
  have pk : 0 ≤ turn (v p) (v q) (v k) := by
    rcases lt_or_eq_of_le hqk with h | rfl
    · exact (orient p q k pq h le_rfl).le
    · simp
  by_cases far : turn (v p) (v q) (v k) ≤ turn (v 0) (v p) (v q)
  · left
    have hp : 0 < p := by
      by_contra! h
      have hzero : p = 0 := by omega
      have hpos := orient p q k pq (by omega) le_rfl
      simp [hzero, turn] at far hpos
      linarith
    apply shorten_left 1 (v 0) (v p) (v (q-1)) (v q) (v k)
    · simpa using pk
    · simpa only [one_mul, turn_cycle (v 0) (v p) (v q)] using far
    · simpa using orient p (q-1) q (by omega) (by omega) hqk
    · simpa using orient 0 p (q-1) hp (by omega) (by omega)
    · rcases lt_or_eq_of_le hqk with h | rfl
      · simpa using (orient (q-1) q k (by omega) h le_rfl).le
      · simp
    · simpa using (orient 0 (q-1) k (by omega) (by omega) le_rfl).le
    · exact diam 0 (q-1)
  · right
    have hlt : q < k := by
      rcases lt_or_eq_of_le hqk with h | he
      · exact h
      · exact False.elim (far (by simpa [he] using zp))
    have reversed (i j l : ℕ) :
        (-1:ℝ) * turn (v l) (v j) (v i) = turn (v i) (v j) (v l) := by
      rw [turn_swap]; ring
    rw [dist_comm (v (p+1)) (v q), dist_comm (v p) (v q)]
    apply shorten_left (-1) (v k) (v q) (v (p+1)) (v p) (v 0)
    · rwa [reversed]
    · rw [reversed, reversed, ← turn_cycle (v k) (v p) (v q)]
      exact (lt_of_not_ge far).le
    · rw [reversed]
      exact orient p (p+1) q (by omega) hpq hqk
    · rw [reversed]
      exact orient (p+1) q k hpq hlt le_rfl
    · rw [reversed]
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · simp [turn]
      · exact (orient 0 p (p+1) hp (by omega) (by omega)).le
    · rw [reversed]
      exact (orient 0 (p+1) k (by omega) (by omega) le_rfl).le
    · rw [dist_comm (v k) (v 0)]
      exact diam k (p+1)

private theorem split_dist (a b : Pt) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    dist a (lineMap a b t) + dist (lineMap a b t) b = dist a b := by
  rw [dist_left_lineMap, dist_lineMap_right, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ht, abs_of_nonneg (sub_nonneg.mpr ht')]
  ring

/-- In a strictly convex quadrilateral the diagonals are longer in sum than
the opposite sides. -/
private theorem crossing_lt (a b c d : Pt)
    (habc : 0 < turn a b c) (habd : 0 < turn a b d)
    (hacd : 0 < turn a c d) (hbcd : 0 < turn b c d) :
    dist a d + dist b c < dist a c + dist b d := by
  let denom := turn a c d + turn a b c
  have hdenom : 0 < denom := add_pos hacd habc
  let s := turn a b c / denom
  let t := turn a b d / denom
  have hs : 0 < s := div_pos habc hdenom
  have ht : 0 < t := div_pos habd hdenom
  have hs' : s ≤ 1 := (div_le_one hdenom).mpr (by dsimp [denom]; linarith)
  have ht' : t ≤ 1 := (div_le_one hdenom).mpr (by
    dsimp [denom]
    have htelescope : turn a c d + turn a b c - turn a b d = turn b c d := by
      unfold turn
      ring
    linarith)
  have hmeet : lineMap b d s = lineMap a c t := by
    simpa only [one_mul, ← turn_cycle d a b] using
      intercept 1 a c b d (by simpa only [one_mul] using hdenom.ne')
  let y := lineMap a c t
  have hsplit₁ : dist a y + dist y c = dist a c := split_dist a c ht.le ht'
  have hsplit₂ : dist b y + dist y d = dist b d := by
    dsimp [y]
    rw [← hmeet]
    exact split_dist b d hs.le hs'
  have hstrict : dist a d < dist a y + dist y d := by
    apply dist_lt_dist_add_dist_iff.mpr
    rintro ⟨r, _, hy⟩
    have he := congrArg (fun z => turn a z d) hy
    change turn a (lineMap a d r) d = turn a (lineMap a c t) d at he
    rw [line_turn, line_turn, turn_right_eq, mul_zero] at he
    exact (mul_pos ht hacd).ne' he.symm
  linarith [dist_triangle b y c]

private def dot (a d x : Pt) : ℝ := (d 0-a 0)*(x 0-a 0)+(d 1-a 1)*(x 1-a 1)
private def len (a b : Pt) : ℝ := (b 0-a 0)^2+(b 1-a 1)^2
private noncomputable def slope (a d x : Pt) := turn a d x / dot a d x

private theorem norm_pos {a b : Pt} (hne : a≠b) : 0<len a b := by
  by_contra! h
  apply hne
  dsimp [len] at h
  have e0 : b 0-a 0=0 := by nlinarith [sq_nonneg (b 1-a 1)]
  have e1 : b 1-a 1=0 := by nlinarith [sq_nonneg (b 0-a 0)]
  ext i
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> linarith

private theorem no_triangle {P : Finset Pt} (hc : ConvexIndependent ℝ ((↑) : ↥(P:Set Pt) → Pt))
    {a b c x : Pt} (ha : a∈P) (hb : b∈P) (hd : c∈P) (hx : x∈P)
    (na : a≠x) (nb : b≠x) (nc : c≠x) {l r : ℝ} (hl : 0≤l) (hr : 0≤r) (hlr : l+r≤1)
    (eq : (1-l-r) • a + l • b + r • c = x) : False := by
  apply convexIndependent_set_iff_notMem_convexHull_sdiff.mp hc x hx
  apply mem_convexHull_of_exists_fintype (ι:=Fin 3) ![1-l-r,l,r] ![a,b,c]
  · intro i; fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_three]; ring
  · intro i; fin_cases i <;> simp [ha,hb,hd,na,nb,nc]
  · simpa [Fin.sum_univ_three,add_assoc] using eq

private theorem slope_strict {a d b c : Pt} (ad : a≠d) (pb : 0<dot a d b) (pc : 0<dot a d c)
    (h : slope a d b < slope a d c) : 0 < turn a b c := by
  have num := (div_lt_div_iff₀ pb pc).mp h
  have identity : len a d*turn a b c = dot a d b*turn a d c-turn a d b*dot a d c := by
    dsimp [dot,turn,len]; ring
  exact pos_of_mul_pos_right (by rw [identity]; linarith) (norm_pos ad).le

private theorem no_equal_ray {P : Finset Pt} (hc : ConvexIndependent ℝ ((↑) : ↥(P:Set Pt) → Pt))
    {a d x y : Pt} (ha : a∈P) (hx : x∈P) (hy : y∈P) (ax : a≠x) (yx : y≠x)
    (px : 0<dot a d x) (py : 0<dot a d y) (short : dot a d x ≤ dot a d y)
    (ray : turn a x y=0) : False := by
  let l := dot a d x / dot a d y
  apply no_triangle hc ha hy ha hx ax yx ax (l:=l) (r:=0) (by dsimp [l]; positivity) le_rfl
    (by dsimp [l]; simpa using (div_le_one py).mpr short)
  ext i
  simp only [sub_zero,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,zero_smul,add_zero]
  dsimp only [l]
  field_simp [py.ne']
  dsimp [turn] at ray
  dsimp [dot]
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · linear_combination -(d 1-a 1)*ray
  · linear_combination (d 0-a 0)*ray

private theorem sorted_turn {P : Finset Pt} (hc : ConvexIndependent ℝ ((↑) : ↥(P:Set Pt) → Pt))
    {a b c d : Pt} (ha : a∈P) (hb : b∈P) (hc' : c∈P) (hd : d∈P)
    (ac : a≠c) (bc : b≠c) (dc : d≠c) (abc : 0<turn a b c)
    (abd : 0<turn a b d) (acd : 0<turn a c d) : 0<turn b c d := by
  by_contra! bad
  let l := turn a c d / turn a b d
  let r := turn a b c / turn a b d
  have lr : l+r≤1 := by
    dsimp [l,r]
    rw [←add_div,div_le_one abd]
    dsimp [turn] at bad ⊢
    linarith
  apply no_triangle hc ha hb hd hc' ac bc dc (by dsimp [l]; positivity) (by dsimp [r]; positivity) lr
  ext i
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  dsimp only [l,r]
  field_simp [abd.ne']
  dsimp [turn]
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> ring

private theorem slopes_injective {P : Finset Pt}
    (hc : ConvexIndependent ℝ ((↑) : ↥(P:Set Pt) → Pt)) {a d x y : Pt}
    (ha : a∈P) (ad : a≠d) (hx : x∈P) (hy : y∈P) (ax : a≠x) (ay : a≠y)
    (px : 0 < dot a d x) (py : 0 < dot a d y)
    (eq : slope a d x = slope a d y) : x=y := by
  by_contra neq
  have cross := (div_eq_div_iff px.ne' py.ne').mp eq
  have idn : len a d * turn a x y = dot a d x*turn a d y-turn a d x*dot a d y := by
    dsimp [len,turn,dot]; ring
  have ray : turn a x y = 0 := (mul_eq_zero.mp (show len a d * turn a x y = 0 by
    rw [idn]; linarith)).resolve_left (norm_pos ad).ne'
  rcases le_total (dot a d x) (dot a d y) with h|h
  · exact no_equal_ray hc ha hx hy ax (Ne.symm neq) px py h ray
  · exact no_equal_ray hc ha hy hx ay neq py px h (by dsimp [turn] at ray ⊢; linarith)

/-- Enumerate the vertices in positive circular order without assuming a polygon structure. -/
private theorem ordering (P : Finset Pt) (hn : 2 ≤ P.card)
    (hc : ConvexIndependent ℝ ((↑) : ↥(P:Set Pt) → Pt)) :
    ∃ e : Fin P.card ≃ ↥P, ∀ i j k, i<j → j<k → 0 < turn (e i) (e j) (e k) := by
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
  have dp (x : Pt) (hx : x∈P) (ax : x≠a) : 0<dot a d x := by
    have H := diam (d,x) (Finset.mem_product.mpr ⟨hd,hx⟩)
    have hp := norm_pos ax.symm
    dsimp [len] at H hp
    dsimp [dot]
    nlinarith
  obtain ⟨x₀,_,hmin⟩ := P.exists_min_image (slope a d) non
  let key (x : Pt) : ℝ := if x=a then slope a d x₀-1 else slope a d x
  have other (x : Pt) (hx : x∈P) (nx : x≠a) : key a < key x := by
    simp only [key,if_pos rfl,if_neg nx]
    linarith [hmin x hx]
  have amin (x : Pt) (hx : x∈P) : key a ≤ key x := by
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
  apply sorted_turn hc ha (e i).property (e j).property (e k).property ny.symm
    (fun eq => xy.ne (congrArg key eq)) (fun eq => yz.ne' (congrArg key eq))
  · exact slope_strict ad (dp _ (e i).property nx) (dp _ (e j).property ny) sxy
  · exact slope_strict ad (dp _ (e i).property nx) (dp _ (e k).property nz) (sxy.trans syz)
  · exact tri

private lemma mod_offset {n : ℕ} (hn : 0<n) (i p : ℕ) (hp : p<n) :
    (i+p)%n = if i%n+p<n then i%n+p else i%n+p-n := by
  have hi := Nat.mod_lt i hn
  rw [Nat.add_mod, Nat.mod_eq_of_lt hp]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem separate {n : ℕ} (hn : 0<n) {i p q : ℕ} (hpq : p<q) (hq : q<n) :
    (i+p)%n ≠ (i+q)%n := by
  have hi := Nat.mod_lt i hn
  rw [mod_offset hn i p (by omega),mod_offset hn i q hq]
  split_ifs <;> omega

private theorem ordered {X : Type*} (T : X → X → X → Prop)
    (rotate : ∀ a b c, T a b c → T b c a) {n : ℕ} (hn : 0<n) (e : Fin n → X)
    (pos : ∀ a b c, a<b → b<c → T (e a) (e b) (e c))
    (i p q r : ℕ) (pq : p<q) (qr : q<r) (rn : r<n) :
    T (e ⟨(i+p)%n,Nat.mod_lt _ hn⟩) (e ⟨(i+q)%n,Nat.mod_lt _ hn⟩)
      (e ⟨(i+r)%n,Nat.mod_lt _ hn⟩) := by
  let a : Fin n := ⟨(i+p)%n,Nat.mod_lt _ hn⟩
  let b : Fin n := ⟨(i+q)%n,Nat.mod_lt _ hn⟩
  let c : Fin n := ⟨(i+r)%n,Nat.mod_lt _ hn⟩
  change T (e a) (e b) (e c)
  have order : (a<b ∧ b<c) ∨ (b<c ∧ c<a) ∨ (c<a ∧ a<b) := by
    change (((i+p)%n < (i+q)%n) ∧ ((i+q)%n < (i+r)%n)) ∨
      (((i+q)%n < (i+r)%n) ∧ ((i+r)%n < (i+p)%n)) ∨
      (((i+r)%n < (i+p)%n) ∧ ((i+p)%n < (i+q)%n))
    have hi := Nat.mod_lt i hn
    rw [mod_offset hn i p (by omega),mod_offset hn i q (by omega),mod_offset hn i r rn]
    split_ifs <;> omega
  rcases order with ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩
  · exact pos _ _ _ h k
  · exact rotate _ _ _ (rotate _ _ _ (pos _ _ _ h k))
  · exact rotate _ _ _ (pos _ _ _ h k)

private def distances (C : Finset Pt) : Finset ℝ :=
  C.offDiag.image (fun p => dist p.1 p.2)

private theorem distance_mem {C : Finset Pt} {a b : Pt}
    (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b) : dist a b ∈ distances C :=
  OMA.R_erdos_132_R1_H1_R1.mem_dists ha hb hab

private theorem distance_pos {C : Finset Pt} {d : ℝ} (hd : d ∈ distances C) : 0 < d := by
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hd
  exact dist_pos.mpr (Finset.mem_offDiag.mp hab).2.2

private def rank (D : Finset ℝ) (d : ℝ) : ℕ := (D.filter (· ≤ d)).card

private theorem rank_le (D : Finset ℝ) (d : ℝ) : rank D d ≤ D.card :=
  Finset.card_filter_le _ _

private theorem rank_pos {D : Finset ℝ} {d : ℝ} (hd : d ∈ D) : 0 < rank D d :=
  Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, le_rfl⟩⟩

private theorem rank_lt {D : Finset ℝ} {a b : ℝ} (hab : a < b) (hb : b ∈ D) :
    rank D a < rank D b := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro d hd
    obtain ⟨hdD, hda⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨hdD, hda.trans hab.le⟩
  · intro h
    have hmem : b ∈ D.filter (· ≤ b) := Finset.mem_filter.mpr ⟨hb, le_rfl⟩
    rw [← h] at hmem
    exact hab.not_ge (Finset.mem_filter.mp hmem).2

private theorem eq_of_rank_eq {D : Finset ℝ} {a b : ℝ}
    (ha : a ∈ D) (hb : b ∈ D) (h : rank D a = rank D b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact False.elim ((rank_lt hab hb).ne h)
  · exact hab
  · exact False.elim ((rank_lt hab ha).ne h.symm)

/-- Every proper chord in a diameter cap has at least as many distance
values below it as there are edges in its arc, counting its own length. -/
private theorem chain_rank {D : Finset ℝ} (v : ℕ → ℕ → ℝ) (k : ℕ)
    (hmem : ∀ p q, p < q → q ≤ k → v p q ∈ D)
    (hshort : ∀ p q, p + 1 < q → q ≤ k → (0 < p ∨ q < k) →
      v p (q - 1) < v p q ∨ v (p + 1) q < v p q)
    (p q : ℕ) (hpq : p < q) (hqk : q ≤ k) (hproper : 0 < p ∨ q < k) :
    q - p ≤ rank D (v p q) := by
  have hd := hmem p q hpq hqk
  by_cases h : p + 1 = q
  · have := rank_pos hd
    omega
  · rcases hshort p q (by omega) hqk hproper with hl | hr
    · have hrest := chain_rank v k hmem hshort p (q - 1) (by omega) (by omega) (by omega)
      have hinc := rank_lt hl hd
      omega
    · have hrest := chain_rank v k hmem hshort (p + 1) q (by omega) hqk (by omega)
      have hinc := rank_lt hr hd
      omega
termination_by q - p

/-- The distance rank of a chord of an extremal odd polygon equals the
number of sides on its shorter arc. -/
private theorem odd_distance_ranks (C : Finset Pt) {m : ℕ}
    (hm : 2 ≤ m) (hC : C.card = 2 * m + 1)
    (hconv : ∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt))
    (hD : (distances C).card ≤ m) :
    ∃ u : ℕ → Pt,
      (∀ i, u (i + C.card) = u i) ∧ (∀ i, u i ∈ C) ∧
      (∀ i k, 0 < k → k < C.card → u i ≠ u (i + k)) ∧
      (∀ i q, q ∈ C → ∃ k < C.card, u (i + k) = q) ∧
      (∀ i k, 0 < k → k < C.card →
        rank (distances C) (dist (u i) (u (i + k))) = min k (C.card - k)) := by
  classical
  let n := C.card
  have hn : n = 2 * m + 1 := hC
  have hpos : 0 < n := by omega
  let D := distances C
  have hcard : D.card ≤ m := hD
  have hind : ConvexIndependent ℝ ((↑) : ↥(C : Set Pt) → Pt) := by
    apply convexIndependent_set_iff_notMem_convexHull_sdiff.mpr
    intro p hp
    rw [← Finset.coe_erase]
    exact hconv p hp
  obtain ⟨e, he⟩ := ordering C (by omega) hind
  let u (i : ℕ) : Pt := e ⟨i % n, Nat.mod_lt _ hpos⟩
  have period (i : ℕ) : u (i + n) = u i := by simp [u]
  have member (i : ℕ) : u i ∈ C := (e _).property
  have apart (i k : ℕ) (hk : 0 < k) (hkn : k < n) : u i ≠ u (i + k) := by
    intro h
    have hidx := congrArg Fin.val (e.injective (Subtype.ext h))
    exact separate hpos (i := i) (p := 0) hk hkn (by simpa [u] using hidx)
  have repr (q : Pt) (hq : q ∈ C) : ∃ b < n, u b = q := by
    let b := e.symm ⟨q, hq⟩
    refine ⟨b.val, b.isLt, ?_⟩
    simp only [u, Nat.mod_eq_of_lt (show b.val < n from b.isLt)]
    change (e b : Pt) = q
    exact congrArg Subtype.val (e.apply_symm_apply ⟨q, hq⟩)
  have offset_repr (i : ℕ) (q : Pt) (hq : q ∈ C) : ∃ k < n, u (i + k) = q := by
    obtain ⟨b, hb, hq'⟩ := repr q hq
    let k := if i % n ≤ b then b - i % n else b + n - i % n
    have hi := Nat.mod_lt i hpos
    have hk : k < n := by dsimp [k]; split_ifs <;> omega
    have hmod : (i + k) % n = b := by
      rw [mod_offset hpos i k hk]
      dsimp [k]
      split_ifs <;> omega
    exact ⟨k, hk, by simpa only [u, hmod, Nat.mod_eq_of_lt hb] using hq'⟩
  have orient (i p q r : ℕ) (hpq : p < q) (hqr : q < r) (hr : r < n) :
      0 < turn (u (i + p)) (u (i + q)) (u (i + r)) :=
    ordered (fun a b c => 0 < turn a b c) (fun a b c h => (turn_cycle a b c).symm ▸ h)
      hpos (fun j => (e j : Pt)) he i p q r hpq hqr hr
  let chord (i k : ℕ) := dist (u i) (u (i + k))
  have chord_period (i k : ℕ) : chord (i + n) k = chord i k := by
    simp only [chord, show i + n + k = i + k + n by omega, period]
  have chord_reverse (i k : ℕ) (hk : k ≤ n) : chord (i + k) (n - k) = chord i k := by
    simp only [chord, show i + k + (n - k) = i + n by omega, period, dist_comm (u (i + k))]
  have chord_mem (i k : ℕ) (hk : 0 < k) (hkn : k < n) : chord i k ∈ D :=
    distance_mem (member _) (member _) (apart i k hk hkn)
  let Δ := D.max' ⟨_, chord_mem 0 1 (by omega) (by omega)⟩
  have hΔ : Δ ∈ D := Finset.max'_mem ..
  have hbound (a b : ℕ) : dist (u a) (u b) ≤ Δ := by
    by_cases hab : u a = u b
    · rw [hab, dist_self]
      exact (distance_pos hΔ).le
    · exact Finset.le_max' D _ (distance_mem (member _) (member _) hab)
  have cap_rank (i k : ℕ) (hk : k < n) (hdiam : chord i k = Δ)
      (p q : ℕ) (hpq : p < q) (hq : q ≤ k) (hproper : 0 < p ∨ q < k) :
      q - p ≤ rank D (dist (u (i + p)) (u (i + q))) := by
    apply chain_rank (fun a b => dist (u (i + a)) (u (i + b))) k
      ?_ ?_ p q hpq hq hproper
    · intro a b hab hb
      simpa only [chord, show i + a + (b - a) = i + b by omega]
        using chord_mem (i + a) (b - a) (by omega) (by omega)
    · apply trim (fun a => u (i + a)) k
      · exact fun a b c hab hbc hc => orient i a b c hab hbc (by omega)
      · intro a b
        simpa only [Nat.add_zero, ← hdiam] using hbound (i + a) (i + b)
  have cap_bound (i k : ℕ) (hk : k < n) (hdiam : chord i k = Δ) : k ≤ m + 1 := by
    by_contra! h
    have hlen := cap_rank i k hk hdiam 0 (k - 1) (by omega) (by omega) (by omega)
    have hle := rank_le D (dist (u (i + 0)) (u (i + (k - 1))))
    omega
  have top_of_rank {d : ℝ} (hd : d ≤ Δ) (hr : m ≤ rank D d) : d = Δ := by
    refine le_antisymm hd (le_of_not_gt fun hlt => ?_)
    have h := rank_lt hlt hΔ
    have := rank_le D Δ
    omega
  have start : ∃ i < n + n, chord i (m + 1) = Δ := by
    obtain ⟨⟨a, b⟩, hab, hdist⟩ := Finset.mem_image.mp hΔ
    obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hab
    obtain ⟨i, hi, hia⟩ := repr a ha
    obtain ⟨k, hk, hkb⟩ := offset_repr i b hb
    have hkpos : 0 < k := by
      by_contra! h
      have hk0 : k = 0 := by omega
      exact hne (hia.symm.trans (by simpa [hk0] using hkb))
    have hdia : chord i k = Δ := by simpa only [chord, hia, hkb] using hdist
    have hl := cap_bound i k hk hdia
    have hr := cap_bound (i + k) (n - k) (by omega) ((chord_reverse i k hk.le).trans hdia)
    by_cases heq : k = m + 1
    · exact ⟨i, by omega, heq ▸ hdia⟩
    · have hrev : n - k = m + 1 := by omega
      exact ⟨i + k, by omega, hrev ▸ (chord_reverse i k hk.le).trans hdia⟩
  have cap_step (i : ℕ) (hdia : chord i (m + 1) = Δ) : chord (i + (m + 1)) (m + 1) = Δ := by
    have h := cap_rank i (m + 1) (by omega) hdia 1 (m + 1) (by omega) le_rfl (by omega)
    have htop : chord (i + 1) m = Δ := by
      apply top_of_rank (hbound _ _)
      simpa only [Nat.add_sub_cancel, chord, show i + 1 + m = i + (m + 1) by omega] using h
    simpa only [show i + 1 + m = i + (m + 1) by omega, show n - m = m + 1 by omega]
      using (chord_reverse (i + 1) m (by omega)).trans htop
  have cap_next (i : ℕ) (h : chord i (m + 1) = Δ) : chord (i + 1) (m + 1) = Δ := by
    simpa only [show i + (m + 1) + (m + 1) = i + 1 + n by omega, chord_period]
      using cap_step _ (cap_step i h)
  have cap_all (i : ℕ) : chord i (m + 1) = Δ := by
    obtain ⟨i₀, hi₀, hstart⟩ := start
    have hgrow (j : ℕ) : chord (i₀ + j) (m + 1) = Δ := by
      induction j with
      | zero => simpa only [Nat.add_zero] using hstart
      | succ j ih => exact cap_next _ ih
    simpa only [show i₀ + (i + n + n - i₀) = i + n + n by omega, chord_period]
      using hgrow (i + n + n - i₀)
  have rank_low (i k : ℕ) (hk : 0 < k) (hkm : k ≤ m) : k ≤ rank D (chord i k) := by
    simpa only [chord, Nat.add_zero, Nat.sub_zero] using
      cap_rank i (m + 1) (by omega) (cap_all i) 0 k hk (by omega) (by omega)
  have rank_top (i : ℕ) : rank D (chord i m) = m :=
    le_antisymm ((rank_le _ _).trans hcard) (rank_low i m (by omega) le_rfl)
  have rank_diam : rank D Δ = m := by
    calc
      rank D Δ = rank D (chord (m + 1) m) := by
        rw [← cap_all 0, ← chord_reverse 0 (m + 1) (by omega)]
        congr 2 <;> omega
      _ = m := rank_top _
  have rank_short (s : ℕ) (hs : s < m) (i : ℕ) : rank D (chord i (m - s)) = m - s := by
    induction s using Nat.strong_induction_on generalizing i with
    | h s ih =>
      by_cases hz : s = 0
      · simpa only [hz, Nat.sub_zero] using rank_top i
      let j := m - s
      have hj : 0 < j := by dsimp [j]; omega
      have hjm : j < m := by dsimp [j]; omega
      have hnext (v : ℕ) : rank D (chord v (j + 1)) = j + 1 := by
        simpa only [show m - (s - 1) = j + 1 by dsimp [j]; omega]
          using ih (s - 1) (by omega) (by omega) v
      let a := i + n - 1
      have ha : a + 1 = i + n := by dsimp [a]; omega
      have hout : j + 1 ≤ rank D (chord a (j + 2)) := by
        by_cases ht : j + 2 ≤ m
        · exact (show j + 1 ≤ j + 2 by omega).trans (rank_low a _ (by omega) ht)
        · rw [show j + 2 = m + 1 by omega, cap_all, rank_diam]
          omega
      have hle : chord a (j + 1) ≤ chord a (j + 2) := by
        by_contra! h
        have hlt := rank_lt h (chord_mem a (j + 1) (by omega) (by omega))
        rw [hnext] at hlt
        omega
      have heq : chord (a + 1) (j + 1) = chord a (j + 1) :=
        eq_of_rank_eq (chord_mem _ _ (by omega) (by omega))
          (chord_mem _ _ (by omega) (by omega)) (by rw [hnext, hnext])
      have hcross : chord a (j + 2) + chord (a + 1) j <
          chord a (j + 1) + chord (a + 1) (j + 1) := by
        simpa only [chord, Nat.add_zero, show a + 1 + j = a + (j + 1) by omega,
          show a + 1 + (j + 1) = a + (j + 2) by omega] using
          crossing_lt (u (a + 0)) (u (a + 1)) (u (a + (j + 1))) (u (a + (j + 2)))
            (orient a 0 1 (j + 1) (by omega) (by omega) (by omega))
            (orient a 0 1 (j + 2) (by omega) (by omega) (by omega))
            (orient a 0 (j + 1) (j + 2) (by omega) (by omega) (by omega))
            (orient a 1 (j + 1) (j + 2) (by omega) (by omega) (by omega))
      have hlt : chord (a + 1) j < chord a (j + 1) := by rw [heq] at hcross; linarith
      have hr := rank_lt hlt (chord_mem a (j + 1) (by omega) (by omega))
      rw [hnext, ha, chord_period] at hr
      change rank D (chord i j) = j
      exact le_antisymm (by omega) (rank_low i j hj hjm.le)
  refine ⟨u, period, member, apart, offset_repr, ?_⟩
  intro i k hk hkn
  change rank D (chord i k) = min k (n - k)
  by_cases hkm : k ≤ m
  · rw [min_eq_left (by omega), ← show m - (m - k) = k by omega]
    exact rank_short (m - k) (by omega) i
  · rw [min_eq_right (by omega), ← chord_reverse i k hkn.le]
    have heq : m - (m - (n - k)) = n - k := by omega
    simpa only [heq] using rank_short (m - (n - k)) (by omega) (i + k)

/-- From every vertex, each distance of the polygon is attained twice. -/
private theorem distances_twice (C : Finset Pt) {m : ℕ}
    (hm : 2 ≤ m) (hC : C.card = 2 * m + 1)
    (hconv : ∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt))
    (hD : (distances C).card ≤ m) :
    ∀ a ∈ C, ∀ d ∈ distances C, (C.filter (fun b => dist a b = d)).card = 2 := by
  classical
  obtain ⟨u, _, hu, hsep, hrepr, hrank⟩ := odd_distance_ranks C hm hC hconv hD
  intro a ha d hd
  obtain ⟨i, hi, hia⟩ := hrepr 0 a ha
  rw [Nat.zero_add] at hia
  let k := rank (distances C) d
  have hk₀ : 0 < k := rank_pos hd
  have hk₁ : k ≤ m := (rank_le _ _).trans hD
  have offset (j : ℕ) (hj : 0 < j) (hj' : j < C.card) :
      dist a (u (i + j)) = d ↔ min j (C.card - j) = k := by
    have hmem := distance_mem ha (hu (i + j)) (hia ▸ hsep i j hj hj')
    have hr : rank (distances C) (dist a (u (i + j))) = min j (C.card - j) := by
      simpa only [hia] using hrank i j hj hj'
    constructor
    · intro he
      rw [← hr, he]
    · intro he
      exact eq_of_rank_eq hmem hd (hr.trans he)
  have hk : dist a (u (i + k)) = d :=
    (offset k hk₀ (by omega)).2 (min_eq_left (by omega))
  have hk' : dist a (u (i + (C.card - k))) = d :=
    (offset (C.card - k) (by omega) (by omega)).2 (by
      rw [show C.card - (C.card - k) = k by omega, min_eq_right (by omega)])
  have hne : u (i + k) ≠ u (i + (C.card - k)) := by
    have h := hsep (i + k) (C.card - k - k) (by omega) (by omega)
    simpa only [show i + k + (C.card - k - k) = i + (C.card - k) by omega] using h
  have hfiber : C.filter (fun b => dist a b = d) =
      {u (i + k), u (i + (C.card - k))} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hb, hdist⟩
      obtain ⟨j, hj, hjb⟩ := hrepr i b hb
      have hj₀ : 0 < j := by
        by_contra! h
        have he : a = b := hia.symm.trans (by simpa [show j = 0 by omega] using hjb)
        rw [← he, dist_self] at hdist
        exact (distance_pos hd).ne' hdist.symm
      have he := (offset j hj₀ hj).1 (hjb.symm ▸ hdist)
      rcases le_total j (C.card - j) with h | h
      · rw [min_eq_left h] at he
        exact Or.inl (he ▸ hjb.symm)
      · rw [min_eq_right h] at he
        have he' : j = C.card - k := by omega
        exact Or.inr (he' ▸ hjb.symm)
    · rintro (rfl | rfl)
      · exact ⟨hu _, hk⟩
      · exact ⟨hu _, hk'⟩
  rw [hfiber, Finset.card_insert_of_notMem (by simpa using hne), Finset.card_singleton]

private def sqDist (p q : ℂ) : ℝ := Complex.normSq (p - q)

@[simp]
private theorem sqDist_self (p : ℂ) : sqDist p p = 0 := by simp [sqDist]

private theorem erase_self_fiber (S : Finset ℂ) {p : ℂ} {d : ℝ} (hd : 0 < d) :
    (S.erase p).filter (fun q => sqDist p q = d) =
      S.filter (fun q => sqDist p q = d) := by
  ext q
  by_cases h : q = p
  · simp [h, hd.ne]
  · simp [Finset.mem_erase, h]

private theorem sqDist_comm (p q : ℂ) : sqDist p q = sqDist q p := by
  simp only [sqDist, Complex.normSq_eq_norm_sq, ← dist_eq_norm, dist_comm]

private theorem sum_of_twice {α : Type*} (B : Finset α) (D : Finset ℝ) (f : α → ℝ)
    (hmap : ∀ z ∈ B, f z ∈ D)
    (htwice : ∀ d ∈ D, (B.filter (fun z => f z = d)).card = 2)
    (w : ℝ → ℝ) : ∑ z ∈ B, w (f z) = ∑ d ∈ D, 2 * w d := by
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun z => w (f z))]
  apply Finset.sum_congr rfl
  intro d hd
  calc
    ∑ z ∈ B.filter (fun z => f z = d), w (f z) =
        ∑ _z ∈ B.filter (fun z => f z = d), w d := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [(Finset.mem_filter.mp hz).2]
    _ = 2 * w d := by simp [htwice d hd, two_mul]

/-- The sum of squared distances to a set with centroid zero. -/
private theorem sum_sqDist (S : Finset ℂ) (hzero : ∑ z ∈ S, z = 0) (p : ℂ) :
    ∑ z ∈ S, sqDist p z = (S.card : ℝ) * Complex.normSq p + ∑ z ∈ S, Complex.normSq z := by
  have hcross : ∑ z ∈ S, (p * starRingEnd ℂ z).re = 0 := by
    change (∑ z ∈ S, Complex.reAddGroupHom (p * starRingEnd ℂ z)) = 0
    rw [← map_sum, ← Finset.mul_sum, ← map_sum, hzero]
    simp
  simp only [sqDist, Complex.normSq_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, hcross]
  simp [nsmul_eq_mul]

private theorem centered_circle (S : Finset ℂ) (D : Finset ℝ)
    (hS : 2 ≤ S.card) (hzero : ∑ z ∈ S, z = 0)
    (hpos : ∀ d ∈ D, 0 < d)
    (hmem : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → sqDist p q ∈ D)
    (htwice : ∀ p ∈ S, ∀ d ∈ D, (S.filter (fun q => sqDist p q = d)).card = 2) :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ S, Complex.normSq z = R := by
  classical
  obtain ⟨p₀, hp₀, hp₀ne⟩ := S.exists_mem_ne (by omega) (0 : ℂ)
  have hsum (p : ℂ) (hp : p ∈ S) : ∑ z ∈ S, sqDist p z = ∑ d ∈ D, 2 * d := by
    rw [← S.sum_erase_add (sqDist p) hp, sqDist_self, add_zero]
    refine sum_of_twice (S.erase p) D (sqDist p) ?_ ?_ id
    · intro z hz
      obtain ⟨hzp, hzS⟩ := Finset.mem_erase.mp hz
      exact hmem p hp z hzS hzp.symm
    · intro d hd
      rw [erase_self_fiber S (hpos d hd)]
      exact htwice p hp d hd
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
  refine ⟨Complex.normSq p₀, Complex.normSq_pos.mpr hp₀ne, fun p hp => ?_⟩
  have h := (hsum p hp).trans (hsum p₀ hp₀).symm
  rw [sum_sqDist S hzero, sum_sqDist S hzero] at h
  exact mul_left_cancel₀ hcard.ne' (add_right_cancel h)

private theorem eq_or_conj {p q : ℂ} (hre : q.re = p.re)
    (hnorm : Complex.normSq q = Complex.normSq p) :
    q = p ∨ q = starRingEnd ℂ p := by
  have hs : q.im ^ 2 = p.im ^ 2 := by
    rw [Complex.normSq_apply, Complex.normSq_apply, hre] at hnorm
    linarith [show q.im ^ 2 = q.im * q.im by ring, show p.im ^ 2 = p.im * p.im by ring]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with him | him
  · exact Or.inl (Complex.ext hre him)
  · exact Or.inr (Complex.ext (by simpa using hre) (by simpa using him))

private theorem same_chord_sum {p q r : ℂ} {R : ℝ} (hR : 0 < R)
    (hp : Complex.normSq p = R) (hq : Complex.normSq q = R) (hr : Complex.normSq r = R)
    (hpq : sqDist p q = R) (hpr : sqDist p r = R) (hne : q ≠ r) : q + r = p := by
  have hp₀ : p ≠ 0 := Complex.normSq_pos.mp (hp ▸ hR)
  have hconj₀ : starRingEnd ℂ p ≠ 0 := by simpa using hp₀
  have hre_q : 2 * (q * starRingEnd ℂ p).re = R := by
    rw [sqDist_comm p q, sqDist, Complex.normSq_sub, hq, hp] at hpq
    linarith
  have hre_r : 2 * (r * starRingEnd ℂ p).re = R := by
    rw [sqDist_comm p r, sqDist, Complex.normSq_sub, hr, hp] at hpr
    linarith
  have hc : r * starRingEnd ℂ p = starRingEnd ℂ (q * starRingEnd ℂ p) := by
    rcases eq_or_conj (p := q * starRingEnd ℂ p) (q := r * starRingEnd ℂ p)
        (by linarith) (by simp only [Complex.normSq_mul, hq, hr]) with he | he
    · exact False.elim (hne (mul_right_cancel₀ hconj₀ he).symm)
    · exact he
  apply mul_right_cancel₀ hconj₀
  rw [add_mul, hc, Complex.add_conj, Complex.mul_conj, hre_q, hp]

/-- If the radius were a chord length, successive equal chords would produce
an antipode. Its distance is attained only once from the opposite point. -/
private theorem radius_not_distance (S : Finset ℂ) (D : Finset ℝ) (hS : S.Nonempty)
    {R : ℝ} (hR : 0 < R) (hcircle : ∀ z ∈ S, Complex.normSq z = R)
    (hmem : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → sqDist p q ∈ D)
    (htwice : ∀ p ∈ S, ∀ d ∈ D, (S.filter (fun q => sqDist p q = d)).card = 2) :
    R ∉ D := by
  intro hRD
  have another (p : ℂ) (hp : p ∈ S) (d : ℝ) (hd : d ∈ D) (q : ℂ) :
      ∃ r ∈ S, r ≠ q ∧ sqDist p r = d := by
    obtain ⟨r, hr, hne⟩ := Finset.exists_mem_ne
      (show 1 < (S.filter (fun r => sqDist p r = d)).card by simp [htwice p hp d hd]) q
    obtain ⟨hrS, hdist⟩ := Finset.mem_filter.mp hr
    exact ⟨r, hrS, hne, hdist⟩
  obtain ⟨p, hp⟩ := hS
  obtain ⟨q, hq, _, hpq⟩ := another p hp R hRD p
  obtain ⟨r, hr, hrp, hqr⟩ := another q hq R hRD p
  obtain ⟨s, hs, hsq, hrs⟩ := another r hr R hRD q
  have heq₁ : p + r = q := same_chord_sum hR (hcircle q hq) (hcircle p hp) (hcircle r hr)
    (by rwa [sqDist_comm q p]) hqr hrp.symm
  have heq₂ : q + s = r := same_chord_sum hR (hcircle r hr) (hcircle q hq) (hcircle s hs)
    (by rwa [sqDist_comm r q]) hrs hsq.symm
  have hneg : s = -p := by
    calc
      s = r - q := eq_sub_of_add_eq' heq₂
      _ = -p := by rw [← heq₁]; abel
  have hdiam : sqDist p s = 4 * R := by
    rw [hneg, sqDist, sub_neg_eq_add, ← two_mul, Complex.normSq_mul, hcircle p hp]
    norm_num [Complex.normSq_apply]
  have hps : p ≠ s := by intro h; rw [h, sqDist_self] at hdiam; linarith
  obtain ⟨t, ht, hts, hpt⟩ := another p hp (sqDist p s) (hmem p hp s hs hps) s
  have hzero : Complex.normSq (p + t) = 0 := by
    rw [hdiam, sqDist, Complex.normSq_sub, hcircle p hp, hcircle t ht] at hpt
    rw [Complex.normSq_add, hcircle p hp, hcircle t ht]
    linarith
  exact hts (by rw [hneg]; exact eq_neg_of_add_eq_zero_right (Complex.normSq_eq_zero.mp hzero))

private theorem sqDist_real (x : ℝ) (z : ℂ) :
    sqDist (x : ℂ) z = x ^ 2 + Complex.normSq z + x * (-2 * z.re) := by
  rw [sqDist, Complex.normSq_sub, Complex.normSq_ofReal, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, zero_mul, sub_zero]
  ring

private theorem same_axis_fiber {x : ℝ} (hx : x ≠ 0) {p q : ℂ}
    (hnorm : Complex.normSq p = Complex.normSq q)
    (hd : sqDist (x : ℂ) p = sqDist (x : ℂ) q) :
    q = p ∨ q = starRingEnd ℂ p := by
  simp only [sqDist_real, hnorm] at hd
  have he : x * (p.re - q.re) = 0 := by linarith
  have he' := (mul_eq_zero.mp he).resolve_left hx
  exact eq_or_conj (by linarith) hnorm.symm

private theorem axis_fiber_card_le_two (S : Finset ℂ) {x R d : ℝ} (hx : x ≠ 0)
    (hcircle : ∀ z ∈ S, Complex.normSq z = R) :
    (S.filter (fun z => sqDist (x : ℂ) z = d)).card ≤ 2 := by
  by_contra! h
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card.mp h
  obtain ⟨hpS, hpd⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqS, hqd⟩ := Finset.mem_filter.mp hq
  obtain ⟨hrS, hrd⟩ := Finset.mem_filter.mp hr
  have hq' := (same_axis_fiber hx ((hcircle p hpS).trans (hcircle q hqS).symm)
    (hpd.trans hqd.symm)).resolve_left hpq.symm
  have hr' := (same_axis_fiber hx ((hcircle p hpS).trans (hcircle r hrS).symm)
    (hpd.trans hrd.symm)).resolve_left hpr.symm
  exact hqr (hq'.trans hr'.symm)

/-- If at most one element maps outside the old values, all the old fibers
must have size two, and there is exactly one element outside them. -/
private theorem almost_all_twice {α : Type*} [DecidableEq α] (S : Finset α)
    (D : Finset ℝ) (f : α → ℝ) {m : ℕ} (hS : S.card = 2 * m + 1)
    (hD : D.card ≤ m) (hnew : (S.filter (fun z => f z ∉ D)).card ≤ 1)
    (hle : ∀ d ∈ D, (S.filter (fun z => f z = d)).card ≤ 2) :
    ∃ p ∈ S, D.card = m ∧
      (∀ z ∈ S.erase p, f z ∈ D) ∧
      (∀ d ∈ D, ((S.erase p).filter (fun z => f z = d)).card = 2) := by
  let B := S.filter (fun z => f z ∈ D)
  let N := S.filter (fun z => f z ∉ D)
  have hpartition : B.card + N.card = S.card := Finset.card_filter_add_card_filter_not _
  have hfiber (d : ℝ) (hd : d ∈ D) :
      B.filter (fun z => f z = d) = S.filter (fun z => f z = d) := by
    ext z
    simp only [B, Finset.mem_filter]
    exact ⟨fun ⟨⟨hz, _⟩, h⟩ => ⟨hz, h⟩, fun ⟨hz, h⟩ => ⟨⟨hz, h.symm ▸ hd⟩, h⟩⟩
  have hsum : B.card = ∑ d ∈ D, (B.filter (fun z => f z = d)).card :=
    Finset.card_eq_sum_card_fiberwise (fun z hz => (Finset.mem_filter.mp hz).2)
  have hle' (d : ℝ) (hd : d ∈ D) : (B.filter (fun z => f z = d)).card ≤ 2 := by
    rw [hfiber d hd]
    exact hle d hd
  have hsum₂ : (∑ _d ∈ D, (2 : ℕ)) = 2 * D.card := by simp [Nat.mul_comm]
  have hB : B.card ≤ 2 * D.card := by
    rw [hsum, ← hsum₂]
    exact Finset.sum_le_sum hle'
  change N.card ≤ 1 at hnew
  have hBfull : B.card = 2 * D.card := by omega
  have hDfull : D.card = m := by omega
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (show N.card = 1 by omega)
  have hpN : p ∈ N := by simp [hp]
  have hpS : p ∈ S := (Finset.mem_filter.mp hpN).1
  have hB' : B = S.erase p := by
    ext z
    by_cases hz : z ∈ S
    · have hnot : f z ∉ D ↔ z = p := by
        rw [← Finset.mem_singleton, ← hp]
        simp [N, hz]
      simpa [B, hz] using not_congr hnot
    · simp [B, hz]
  refine ⟨p, hpS, hDfull, ?_, ?_⟩
  · intro z hz
    rw [← hB'] at hz
    exact (Finset.mem_filter.mp hz).2
  · intro d hd
    rw [← hB']
    apply le_antisymm (hle' d hd)
    by_contra! h
    have hlt := Finset.sum_lt_sum hle' ⟨d, hd, h⟩
    rw [← hsum, hsum₂] at hlt
    omega

private theorem conjugate_sum (B : Finset ℂ)
    (hconj : ∀ z ∈ B, starRingEnd ℂ z ∈ B) :
    (∑ z ∈ B, z).im = 0 := by
  have hB : B.image (starRingEnd ℂ) = B := by
    apply Finset.Subset.antisymm
    · exact Finset.image_subset_iff.mpr hconj
    · intro z hz
      exact Finset.mem_image.mpr ⟨starRingEnd ℂ z, hconj z hz, by simp⟩
  have hinj : Function.Injective (starRingEnd ℂ) := by
    intro p q hpq
    simpa using congrArg (starRingEnd ℂ) hpq
  apply Complex.conj_eq_iff_im.mp
  rw [map_sum]
  calc
    ∑ z ∈ B, starRingEnd ℂ z = ∑ z ∈ B.image (starRingEnd ℂ), z :=
      (Finset.sum_image (f := id) hinj.injOn).symm
    _ = ∑ z ∈ B, z := by rw [hB]

/-- Inclusion of the finite images of two affine functions on the same
nonconstant projections bounds the absolute values of their slopes. -/
private theorem abs_slope_le {α : Type*} (B : Finset α) (v : α → ℝ)
    {a b : α} (ha : a ∈ B) (hb : b ∈ B) (hab : v a ≠ v b)
    {c₁ c₂ s t : ℝ}
    (himage : ∀ z ∈ B, ∃ w ∈ B, c₁ + s * v z = c₂ + t * v w) : |s| ≤ |t| := by
  obtain ⟨l, hl, hmin⟩ := B.exists_min_image v ⟨a, ha⟩
  obtain ⟨r, hr, hmax⟩ := B.exists_max_image v ⟨a, ha⟩
  have hspan : 0 < v r - v l := by
    rcases lt_or_gt_of_ne hab with h | h
    · linarith [hmin a ha, hmax b hb]
    · linarith [hmin b hb, hmax a ha]
  obtain ⟨l', hl', he₁⟩ := himage l hl
  obtain ⟨r', hr', he₂⟩ := himage r hr
  have he : s * (v r - v l) = t * (v r' - v l') := by linarith
  have hwidth : |v r' - v l'| ≤ v r - v l := abs_le.mpr
    ⟨by linarith [hmin r' hr', hmax l' hl'], by linarith [hmin l' hl', hmax r' hr']⟩
  apply le_of_mul_le_mul_right _ hspan
  calc
    |s| * (v r - v l) = |t| * |v r' - v l'| := by
      simpa only [abs_mul, abs_of_pos hspan] using congrArg abs he
    _ ≤ |t| * (v r - v l) := mul_le_mul_of_nonneg_left hwidth (abs_nonneg t)

private theorem fiber_two_nonempty {α : Type*} (B : Finset α) (f : α → ℝ) (d : ℝ)
    (h : (B.filter (fun z => f z = d)).card = 2) : ∃ z ∈ B, f z = d := by
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < (B.filter (fun z => f z = d)).card by omega)
  exact ⟨z, (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2⟩

/-- The off-center argument compares the ranges and sums of squared distances
as in the regular-polygon extension lemma in the independent investigation
of Erdős Problem 132 (erdosproblems.ai, §4.3). -/
private theorem complex_new_distances (S : Finset ℂ) (D : Finset ℝ) {m : ℕ}
    (hm : 2 ≤ m) (hS : S.card = 2 * m + 1) (hD : D.card ≤ m)
    (hzero : ∑ z ∈ S, z = 0) (hpos : ∀ d ∈ D, 0 < d)
    (hmem : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → sqDist p q ∈ D)
    (htwice : ∀ p ∈ S, ∀ d ∈ D, (S.filter (fun q => sqDist p q = d)).card = 2)
    (x : ℝ) (hx : (x : ℂ) ∉ S) :
    2 ≤ (S.filter (fun z => sqDist (x : ℂ) z ∉ D)).card := by
  classical
  obtain ⟨R, hR, hcircle⟩ := centered_circle S D (by omega) hzero hpos hmem htwice
  by_cases hx₀ : x = 0
  · subst x
    have hRnew := radius_not_distance S D (Finset.card_pos.mp (by omega))
      hR hcircle hmem htwice
    have hAll : (S.filter (fun z => sqDist ((0 : ℝ) : ℂ) z ∉ D)) = S := by
      apply Finset.filter_eq_self.mpr
      intro z hz
      simpa [sqDist, Complex.normSq_neg, hcircle z hz] using hRnew
    rw [hAll]
    omega
  by_contra! hnew
  obtain ⟨p, hp, hDcard, hmapX, hcntX⟩ :=
    almost_all_twice S D (sqDist (x : ℂ)) hS hD (by omega)
      (fun _ _ => axis_fiber_card_le_two S hx₀ hcircle)
  let B := S.erase p
  have hB (z : ℂ) (hz : z ∈ B) : z ∈ S := Finset.mem_of_mem_erase hz
  have hconj (z : ℂ) (hz : z ∈ B) : starRingEnd ℂ z ∈ B := by
    let d := sqDist (x : ℂ) z
    obtain ⟨w, hw, hwne⟩ :=
      Finset.exists_mem_ne (s := B.filter (fun q => sqDist (x : ℂ) q = d))
        (by rw [hcntX d (hmapX z hz)]; decide) z
    obtain ⟨hwB, hwd⟩ := Finset.mem_filter.mp hw
    have he := (same_axis_fiber hx₀ ((hcircle z (hB z hz)).trans (hcircle w (hB w hwB)).symm)
      hwd.symm).resolve_left hwne
    exact he ▸ hwB
  have hbalance : (∑ z ∈ B, z) + p = 0 := (S.sum_erase_add id hp).trans hzero
  have hsumI := conjugate_sum B hconj
  have hreal : p.im = 0 := by
    simpa only [Complex.add_im, Complex.zero_im, hsumI, zero_add] using congrArg Complex.im hbalance
  let r := p.re
  have hr : (r : ℂ) = p := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hreal)
  have hr₀ : r ≠ 0 := by
    intro h
    have he := hcircle p hp
    rw [← hr, h, Complex.ofReal_zero, map_zero] at he
    exact hR.ne he
  have hmapP (z : ℂ) (hz : z ∈ B) : sqDist p z ∈ D :=
    hmem p hp z (hB z hz) (Finset.ne_of_mem_erase hz).symm
  have hcntP (d : ℝ) (hd : d ∈ D) : (B.filter (fun z => sqDist p z = d)).card = 2 := by
    rw [show B = S.erase p from rfl, erase_self_fiber S (hpos d hd)]
    exact htwice p hp d hd
  let v (z : ℂ) : ℝ := -2 * z.re
  have hformX (z : ℂ) (hz : z ∈ B) :
      sqDist (x : ℂ) z = (x ^ 2 + R) + x * v z := by
    rw [sqDist_real, hcircle z (hB z hz)]
  have hformP (z : ℂ) (hz : z ∈ B) :
      sqDist p z = (r ^ 2 + R) + r * v z := by
    rw [← hr, sqDist_real, hcircle z (hB z hz)]
  have hmatchXP (z : ℂ) (hz : z ∈ B) :
      ∃ w ∈ B, (x ^ 2 + R) + x * v z = (r ^ 2 + R) + r * v w := by
    obtain ⟨w, hw, he⟩ := fiber_two_nonempty B (sqDist p) _ (hcntP _ (hmapX z hz))
    exact ⟨w, hw, by rwa [← hformX z hz, ← hformP w hw, eq_comm]⟩
  have hmatchPX (z : ℂ) (hz : z ∈ B) :
      ∃ w ∈ B, (r ^ 2 + R) + r * v z = (x ^ 2 + R) + x * v w := by
    obtain ⟨w, hw, he⟩ := fiber_two_nonempty B (sqDist (x : ℂ)) _ (hcntX _ (hmapP z hz))
    exact ⟨w, hw, by rwa [← hformP z hz, ← hformX w hw, eq_comm]⟩
  obtain ⟨d₁, hd₁, d₂, hd₂, hdne⟩ := Finset.one_lt_card.mp (show 1 < D.card by omega)
  obtain ⟨z₁, hz₁, he₁⟩ := fiber_two_nonempty B (sqDist p) d₁ (hcntP d₁ hd₁)
  obtain ⟨z₂, hz₂, he₂⟩ := fiber_two_nonempty B (sqDist p) d₂ (hcntP d₂ hd₂)
  have hvary : v z₁ ≠ v z₂ := by
    intro h
    apply hdne
    rw [← he₁, ← he₂, hformP z₁ hz₁, hformP z₂ hz₂, h]
  have habs : |x| = |r| :=
    le_antisymm (abs_slope_le B v hz₁ hz₂ hvary hmatchXP)
      (abs_slope_le B v hz₁ hz₂ hvary hmatchPX)
  have hsq : x ^ 2 = r ^ 2 := by rw [← sq_abs x, ← sq_abs r, habs]
  have hsumRe : ∑ z ∈ B, z.re = -r := by
    apply eq_neg_of_add_eq_zero_left
    change (∑ z ∈ B, Complex.reAddGroupHom z) + Complex.reAddGroupHom p = 0
    rw [← map_sum, ← map_add, hbalance, map_zero]
  have hsumV : ∑ z ∈ B, v z = 2 * r := by
    dsimp only [v]
    rw [← Finset.mul_sum, hsumRe]
    ring
  have hsumForm (t : ℝ) : ∑ z ∈ B, ((t ^ 2 + R) + t * v z) =
      (B.card : ℝ) * (t ^ 2 + R) + 2 * t * r := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsumV, Finset.sum_const, nsmul_eq_mul]
    ring
  have hsum : ∑ z ∈ B, sqDist (x : ℂ) z = ∑ z ∈ B, sqDist p z :=
    (sum_of_twice B D _ hmapX hcntX id).trans (sum_of_twice B D _ hmapP hcntP id).symm
  rw [Finset.sum_congr rfl hformX, Finset.sum_congr rfl hformP, hsumForm, hsumForm, hsq] at hsum
  have hxeq : x = r := mul_right_cancel₀ hr₀ (by linarith)
  exact hx (by rwa [hxeq, hr])

private theorem complex_coordinates (C : Finset Pt) (hC : 0 < C.card) (x : Pt) :
    ∃ f : Pt → ℂ, Function.Injective f ∧ (∑ z ∈ C, f z) = 0 ∧
      (∀ a b, sqDist (f a) (f b) = dist a b ^ 2) ∧ ∃ t : ℝ, f x = (t : ℂ) := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let s := ∑ z ∈ C, e z
  let o := s / (C.card : ℂ)
  let w := e x - o
  let ρ : ℂ := if w = 0 then 1 else (‖w‖ : ℂ) / w
  have hρ : ‖ρ‖ = 1 := by
    by_cases hw : w = 0
    · simp [ρ, hw]
    · rw [show ρ = (‖w‖ : ℂ) / w by simp [ρ, hw], norm_div, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg w), div_self (norm_ne_zero_iff.mpr hw)]
  have hρ₀ : ρ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hρ
    norm_num at hρ
  let f (z : Pt) := ρ * (e z - o)
  refine ⟨f, ?_, ?_, ?_, ‖w‖, ?_⟩
  · intro a b h
    have he : e a - o = e b - o := mul_left_cancel₀ hρ₀ h
    exact e.injective (sub_left_inj.mp he)
  · have hcard : (C.card : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
    have hcentroid : (C.card : ℂ) * o = s := by
      dsimp only [o]
      rw [mul_comm, div_mul_cancel₀ _ hcard]
    dsimp only [f]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcentroid]
    change ρ * (s - s) = 0
    simp
  · intro a b
    have h : f a - f b = ρ * (e a - e b) := by dsimp only [f]; ring
    rw [sqDist, Complex.normSq_eq_norm_sq, h, norm_mul, hρ, one_mul, ← dist_eq_norm, e.dist_map]
  · change ρ * w = (‖w‖ : ℂ)
    by_cases hw : w = 0
    · simp [hw]
    · simp [ρ, hw, div_mul_cancel₀ _ hw]

private theorem sq_mem_iff {D : Finset ℝ} (hD : ∀ d ∈ D, 0 ≤ d) {r : ℝ} (hr : 0 ≤ r) :
    r ^ 2 ∈ D.image (· ^ 2) ↔ r ∈ D := by
  constructor
  · intro h
    obtain ⟨d, hd, he⟩ := Finset.mem_image.mp h
    exact (sq_eq_sq₀ (hD d hd) hr).mp he ▸ hd
  · exact Finset.mem_image_of_mem _

private theorem new_distances (C : Finset Pt) {m : ℕ} (hm : 2 ≤ m)
    (hC : C.card = 2 * m + 1)
    (hconv : ∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Pt))
    (hD : (distances C).card ≤ m) (x : Pt) (hx : x ∉ C) :
    2 ≤ (C.filter (fun z => dist x z ∉ distances C)).card := by
  classical
  have htwice := distances_twice C hm hC hconv hD
  obtain ⟨f, hinj, hsum, hsq, t, ht⟩ := complex_coordinates C (by omega) x
  let S := C.image f
  let D := (distances C).image (· ^ 2)
  have hScard : S.card = 2 * m + 1 := (Finset.card_image_of_injective C hinj).trans hC
  have hDcard : D.card ≤ m := Finset.card_image_le.trans hD
  have hsumS : ∑ z ∈ S, z = 0 := by
    change (∑ z ∈ C.image f, id z) = 0
    rw [Finset.sum_image (f := id) hinj.injOn]
    exact hsum
  have hpos (d : ℝ) (hd : d ∈ D) : 0 < d := by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hd
    exact pow_pos (distance_pos hr) _
  have hmem (p : ℂ) (hp : p ∈ S) (q : ℂ) (hq : q ∈ S) (hpq : p ≠ q) :
      sqDist p q ∈ D := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
    rw [hsq]
    exact Finset.mem_image_of_mem _ (distance_mem ha hb (fun h => hpq (congrArg f h)))
  have htwiceS (p : ℂ) (hp : p ∈ S) (d : ℝ) (hd : d ∈ D) :
      (S.filter (fun q => sqDist p q = d)).card = 2 := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hd
    rw [show S = C.image f from rfl, Finset.filter_image, Finset.card_image_of_injective _ hinj]
    have he : C.filter (fun z => sqDist (f a) (f z) = r ^ 2) =
        C.filter (fun z => dist a z = r) := Finset.filter_congr (by
      intro z _
      rw [hsq]
      exact sq_eq_sq₀ dist_nonneg (distance_pos hr).le)
    rw [he]
    exact htwice a ha r hr
  have hxt : (t : ℂ) ∉ S := by
    rw [← ht]
    intro h
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp h
    exact hx (hinj he ▸ hz)
  have hnew := complex_new_distances S D hm hScard hDcard hsumS hpos hmem htwiceS t hxt
  rw [← ht, show S = C.image f from rfl, Finset.filter_image,
    Finset.card_image_of_injective _ hinj] at hnew
  have he : C.filter (fun z => sqDist (f x) (f z) ∉ D) =
      C.filter (fun z => dist x z ∉ distances C) := Finset.filter_congr (by
    intro z _
    rw [hsq]
    exact not_congr (sq_mem_iff (fun _ hd => (distance_pos hd).le) dist_nonneg))
  rwa [he] at hnew

end

end OMA.Erdos132Odd

theorem OMA.solution : OMA.R_erdos_132_R1_H1_R1_H3_R1.H1 := by
  classical
  intro C hconv hodd hcard hdist x hx
  obtain ⟨m, hm⟩ := hodd
  have hC : C.card = 2 * m + 1 := by omega
  apply OMA.Erdos132Odd.new_distances C (m := m) (by omega) hC hconv ?_ x hx
  simpa only [OMA.Erdos132Odd.distances, show C.card / 2 = m by omega] using hdist
