import OMAReductions.R_erdos_132_R1_H1_R1_H3_R2

-- Ordering, trimming and rank lemmas from main, proofs/Erdos660.erdos_660.variants.altman_planar.lean (Apache-2.0).
open AffineMap
open scoped EuclideanGeometry

namespace OMA.Alt660

noncomputable section

def turn (a b c : (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

theorem turn_cycle (a b c : (EuclideanSpace ℝ (Fin 2))) : turn b c a = turn a b c := by unfold turn; ring
theorem turn_swap (a b c : (EuclideanSpace ℝ (Fin 2))) : turn c b a = - turn a b c := by unfold turn; ring

private theorem line_turn (p q z : (EuclideanSpace ℝ (Fin 2))) (a : ℝ) :
    turn p (lineMap p q a) z = a * turn p q z := by
  simp only [turn, lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul]
  ring

private theorem intercept (σ : ℝ) (p q z A : (EuclideanSpace ℝ (Fin 2)))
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

private theorem dilate_dist (z A B : (EuclideanSpace ℝ (Fin 2))) (t : ℝ) :
    dist (lineMap z A t) (lineMap z B t) = |t| * dist A B := by
  rw [dist_eq_norm, lineMap_apply_module', lineMap_apply_module', add_sub_add_right_eq_sub,
    ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]

private theorem intercept_dist (A B z : (EuclideanSpace ℝ (Fin 2))) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t)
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
theorem shorten_left (σ : ℝ) (A p z q B : (EuclideanSpace ℝ (Fin 2)))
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
theorem trim (v : ℕ → (EuclideanSpace ℝ (Fin 2))) (k : ℕ)
    (orient : ∀ a b c : ℕ, a < b → b < c → c ≤ k → 0 < turn (v a) (v b) (v c))
    (diam : ∀ a b : ℕ, dist (v a) (v b) ≤ dist (v 0) (v k))
    (p q : ℕ) (hpq : p + 1 < q) (hqk : q < k) :
    dist (v p) (v (q-1)) < dist (v p) (v q) ∨
      dist (v (p+1)) (v q) < dist (v p) (v q) := by
  have pq : p < q := by omega
  have zp : 0 ≤ turn (v 0) (v p) (v q) := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp [turn]
    · exact (orient 0 p q hp pq hqk.le).le
  have pk : 0 < turn (v p) (v q) (v k) := orient p q k pq hqk le_rfl
  by_cases far : turn (v p) (v q) (v k) ≤ turn (v 0) (v p) (v q)
  · left
    have hp : 0 < p := by
      by_contra! h
      have : p = 0 := by omega
      simp [this, turn] at far pk
      linarith
    apply shorten_left 1 (v 0) (v p) (v (q-1)) (v q) (v k)
    · simpa using pk.le
    · simpa only [one_mul, turn_cycle (v 0) (v p) (v q)] using far
    · simpa using orient p (q-1) q (by omega) (by omega) hqk.le
    · simpa using orient 0 p (q-1) hp (by omega) (by omega)
    · simpa using (orient (q-1) q k (by omega) hqk le_rfl).le
    · simpa using (orient 0 (q-1) k (by omega) (by omega) le_rfl).le
    · exact diam 0 (q-1)
  · right
    have reversed (i j l : ℕ) :
        (-1:ℝ) * turn (v l) (v j) (v i) = turn (v i) (v j) (v l) := by
      rw [turn_swap]; ring
    rw [dist_comm (v (p+1)) (v q), dist_comm (v p) (v q)]
    apply shorten_left (-1) (v k) (v q) (v (p+1)) (v p) (v 0)
    · rwa [reversed]
    · rw [reversed, reversed, ← turn_cycle (v k) (v p) (v q)]
      exact (lt_of_not_ge far).le
    · rw [reversed]
      exact orient p (p+1) q (by omega) hpq hqk.le
    · rw [reversed]
      exact orient (p+1) q k hpq hqk le_rfl
    · rw [reversed]
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · simp [turn]
      · exact (orient 0 p (p+1) hp (by omega) (by omega)).le
    · rw [reversed]
      exact (orient 0 (p+1) k (by omega) (by omega) le_rfl).le
    · rw [dist_comm (v k) (v 0)]
      exact diam k (p+1)

end

end OMA.Alt660

/- Altman's order argument: successively shorten a chord inside a cap cut off by a diameter.
When a maximal cap has half the polygon's sides, its penultimate chord cannot be a diameter:
reversing that chord would give a larger cap. -/

open scoped EuclideanGeometry
namespace OMA.AltCount660
open Finset

lemma smaller {D : Finset ℝ} {x y : ℝ} (hx : x<y) (hy : y∈D) :
    (D.filter (·≤x)).card < (D.filter (·≤y)).card := by
  classical
  apply card_lt_card
  apply ssubset_iff_subset_ne.mpr
  refine ⟨fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2.trans hx.le⟩, ?_⟩
  intro h
  have mem : y∈D.filter (·≤y) := mem_filter.mpr ⟨hy, le_rfl⟩
  rw [← h] at mem
  exact hx.not_ge (mem_filter.mp mem).2

lemma chain {D : Finset ℝ} (v : ℕ → ℕ → ℝ) (k : ℕ)
    (mem : ∀ p q, p<q → q<k → v p q ∈ D)
    (short : ∀ p q, p+1<q → q<k → v p (q-1) < v p q ∨ v (p+1) q < v p q)
    (p q : ℕ) (hp : p<q) (hq : q<k) :
    q-p ≤ (D.filter (·≤v p q)).card := by
  classical
  have hmem := mem p q hp hq
  by_cases h1 : p+1=q
  · have pos : 0<(D.filter (·≤v p q)).card := card_pos.mpr ⟨v p q, by simp [hmem]⟩
    omega
  · rcases short p q (by omega) hq with left | right
    · have h := chain v k mem short p (q-1) (by omega) (by omega)
      have := smaller left hmem
      omega
    · have h := chain v k mem short (p+1) q (by omega) hq
      have := smaller right hmem
      omega
termination_by q-p


end OMA.AltCount660
/- Unroll a cyclic enumeration of the polygon and choose a diameter for the chain argument. -/

open Finset
namespace OMA.AltCycle660

private lemma mod_offset {n : ℕ} (hn : 0<n) (i p : ℕ) (hp : p<n) :
    (i+p)%n = if i%n+p<n then i%n+p else i%n+p-n := by
  have hi := Nat.mod_lt i hn
  rw [Nat.add_mod, Nat.mod_eq_of_lt hp]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem separate {n : ℕ} (hn : 0<n) {i p q : ℕ} (hpq : p<q) (hq : q<n) :
    (i+p)%n ≠ (i+q)%n := by
  have hi := Nat.mod_lt i hn
  rw [mod_offset hn i p (by omega),mod_offset hn i q hq]
  split_ifs <;> omega

theorem ordered {X : Type*} (T : X → X → X → Prop)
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


end OMA.AltCycle660
/- Order convex-independent planar vertices by slope from a diameter endpoint.
A vertex between two rays cannot lie in the triangle they cut out with the
endpoint, forcing every triple in the resulting circular order to turn left. -/
namespace OMA.AltCap660
open Finset Set
open scoped Classical
private abbrev V := EuclideanSpace ℝ (Fin 2)

def turn (a b c : V) : ℝ :=
  (b 0-a 0)*(c 1-a 1)-(b 1-a 1)*(c 0-a 0)

private def dot (a d x : V) : ℝ := (d 0-a 0)*(x 0-a 0)+(d 1-a 1)*(x 1-a 1)
private def len (a b : V) : ℝ := (b 0-a 0)^2+(b 1-a 1)^2
private noncomputable def slope (a d x : V) := turn a d x / dot a d x

private theorem norm_pos {a b : V} (hne : a≠b) : 0<len a b := by
  by_contra! h
  apply hne
  dsimp [len] at h
  have e0 : b 0-a 0=0 := by nlinarith [sq_nonneg (b 1-a 1)]
  have e1 : b 1-a 1=0 := by nlinarith [sq_nonneg (b 0-a 0)]
  ext i
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> linarith

private theorem no_triangle {P : Finset V} (hc : ConvexIndependent ℝ ((↑) : ↥(P:Set V) → V))
    {a b c x : V} (ha : a∈P) (hb : b∈P) (hd : c∈P) (hx : x∈P)
    (na : a≠x) (nb : b≠x) (nc : c≠x) {l r : ℝ} (hl : 0≤l) (hr : 0≤r) (hlr : l+r≤1)
    (eq : (1-l-r) • a + l • b + r • c = x) : False := by
  apply convexIndependent_set_iff_notMem_convexHull_sdiff.mp hc x hx
  apply mem_convexHull_of_exists_fintype (ι:=Fin 3) ![1-l-r,l,r] ![a,b,c]
  · intro i; fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_three]; ring
  · intro i; fin_cases i <;> simp [ha,hb,hd,na,nb,nc]
  · simpa [Fin.sum_univ_three,add_assoc] using eq

private theorem slope_strict {a d b c : V} (ad : a≠d) (pb : 0<dot a d b) (pc : 0<dot a d c)
    (h : slope a d b < slope a d c) : 0 < turn a b c := by
  have num := (div_lt_div_iff₀ pb pc).mp h
  have identity : len a d*turn a b c = dot a d b*turn a d c-turn a d b*dot a d c := by
    dsimp [dot,turn,len]; ring
  exact pos_of_mul_pos_right (by rw [identity]; linarith) (norm_pos ad).le

private theorem no_equal_ray {P : Finset V} (hc : ConvexIndependent ℝ ((↑) : ↥(P:Set V) → V))
    {a d x y : V} (ha : a∈P) (hx : x∈P) (hy : y∈P) (ax : a≠x) (yx : y≠x)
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

private theorem sorted_turn {P : Finset V} (hc : ConvexIndependent ℝ ((↑) : ↥(P:Set V) → V))
    {a b c d : V} (ha : a∈P) (hb : b∈P) (hc' : c∈P) (hd : d∈P)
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

private theorem slopes_injective {P : Finset V}
    (hc : ConvexIndependent ℝ ((↑) : ↥(P:Set V) → V)) {a d x y : V}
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
theorem ordering (P : Finset V) (hn : 2 ≤ P.card)
    (hc : ConvexIndependent ℝ ((↑) : ↥(P:Set V) → V)) :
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
  have dp (x : V) (hx : x∈P) (ax : x≠a) : 0<dot a d x := by
    have H := diam (d,x) (Finset.mem_product.mpr ⟨hd,hx⟩)
    have hp := norm_pos ax.symm
    dsimp [len] at H hp
    dsimp [dot]
    nlinarith
  obtain ⟨x₀,_,hmin⟩ := P.exists_min_image (slope a d) non
  let key (x : V) : ℝ := if x=a then slope a d x₀-1 else slope a d x
  have other (x : V) (hx : x∈P) (nx : x≠a) : key a < key x := by
    simp only [key,if_pos rfl,if_neg nx]
    linarith [hmin x hx]
  have amin (x : V) (hx : x∈P) : key a ≤ key x := by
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

end OMA.AltCap660


namespace OddExt
open Finset OMA.Alt660 OMA.AltCycle660
open scoped Classical
abbrev V := EuclideanSpace ℝ (Fin 2)

lemma ranks {n m : ℕ} (hm : 2 ≤ m) (hn : n=2*m+1)
    (u : ℕ → V) (period : ∀ i, u (i+n)=u i)
    (orient : ∀ i p q r : ℕ, p<q → q<r → r<n →
      0<turn (u (i+p)) (u (i+q)) (u (i+r)))
    (D : Finset ℝ) (small : D.card ≤ m)
    (mem : ∀ i k : ℕ, 0<k → k<n → dist (u i) (u (i+k)) ∈ D)
    (d : ℝ) (dm : d∈D) (bound : ∀ i j, dist (u i) (u j) ≤ d)
    (att : ∃ i k : ℕ, 0<k ∧ k<n ∧ dist (u i) (u (i+k))=d) :
    ∀ i, dist (u i) (u (i+m+1)) = d := by
  classical
  have rank (i k : ℕ) (kp : 1<k) (kn : k<n) (top : dist (u i) (u (i+k))=d) :
      k-1 ≤ (D.filter (· ≤ dist (u i) (u (i+(k-1))))).card := by
    let v (p q : ℕ) := dist (u (i+p)) (u (i+q))
    have inside (p q : ℕ) (pq : p<q) (qk : q<k) : v p q ∈ D := by
      have h := mem (i+p) (q-p) (by omega) (by omega)
      simpa only [v,show i+p+(q-p)=i+q by omega] using h
    have short := trim (fun t => u (i+t)) k
      (fun p q r pq qr rk => orient i p q r pq qr (by omega))
      (fun p q => by simpa only [Nat.add_zero,top] using bound (i+p) (i+q))
    simpa only [Nat.sub_zero,v,Nat.add_zero] using
      OMA.AltCount660.chain v k inside short 0 (k-1) (by omega) (by omega)
  have cap (i k : ℕ) (kp : 0<k) (kn : k<n) (h : dist (u i) (u (i+k))=d) : k ≤ m+1 := by
    by_contra! hk
    have := rank i k (by omega) kn h
    have := card_filter_le (s := D) (· ≤ dist (u i) (u (i+(k-1))))
    omega
  let L (i : ℕ) := dist (u i) (u (i+m+1))=d
  have rev (i k : ℕ) (hk : k<n) (h : dist (u i) (u (i+k))=d) :
      dist (u (i+k)) (u (i+k+(n-k)))=d := by
    rw [show i+k+(n-k) = i+n by omega,period,dist_comm,h]
  obtain ⟨a,k,kp,kn,hk⟩ := att
  have hfirst : ∃ i, L i := by
    have up := cap a k kp kn hk
    have back := rev a k kn hk
    have lo := cap (a+k) (n-k) (by omega) (by omega) back
    rcases (show k=m+1 ∨ n-k=m+1 by omega) with eq|eq
    · exact ⟨a,by simpa [L,eq,Nat.add_assoc] using hk⟩
    · exact ⟨a+k,by simpa only [eq,← Nat.add_assoc] using back⟩
  have shift (i : ℕ) (h : L i) : L (i+m) := by
    have step := rank i (m+1) (by omega) (by omega) (by simpa [L,Nat.add_assoc] using h)
    simp only [Nat.add_sub_cancel] at step
    have short : dist (u i) (u (i+m)) = d := by
      apply le_antisymm (bound _ _)
      by_contra! lt
      have := OMA.AltCount660.smaller (D:=D) lt dm
      have := card_filter_le (s:=D) (· ≤ d)
      omega
    change dist (u (i+m)) (u (i+m+m+1))=d
    rw [show i+m+m+1 = i+n by omega,period,dist_comm,short]
  have prior (i : ℕ) (h : L (i+1)) : L i := by
    have h' := shift _ (shift _ h)
    change dist (u (i+1+m+m)) (u (i+1+m+m+m+1)) = d at h'
    simpa only [show i+1+m+m=i+n by omega,show i+n+m+1=i+m+1+n by omega,period,L] using h'
  obtain ⟨a,ha⟩ := hfirst
  have addPeriods (j t : ℕ) : u (j+n*t)=u j := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ,← Nat.add_assoc,period,ih]
  intro j
  let b := a+n*(j+1)
  have hb : L b := by
    change dist (u (a+n*(j+1))) (u (a+n*(j+1)+m+1)) = d
    rw [show a+n*(j+1)+m+1=a+m+1+n*(j+1) by omega,addPeriods,addPeriods]
    exact ha
  have down (t : ℕ) (ht : t ≤ b) : L (b-t) := by
    induction t with
    | zero => simpa using hb
    | succ t ih =>
      apply prior
      simpa only [show b-(t+1)+1=b-t by omega] using ih (by omega)
  have le : j ≤ b := by
    have := Nat.le_mul_of_pos_left (j+1) (show 0<n by omega)
    dsimp [b]; omega
  simpa only [Nat.sub_sub_self le,L] using down (b-j) (Nat.sub_le ..)

end OddExt


namespace OddExt
open OMA.Alt660 Finset
open scoped Classical

lemma norm2 (p q : V) : dist p q ^ 2 = (p 0-q 0)^2 + (p 1-q 1)^2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp only [Real.dist_eq,sq_abs]

private lemma side_aux (b c f g x y : ℝ)
    (iso : b^2+c^2=f^2+g^2) (ori : 0<b*g-c*f)
    (left : 0<x*c-y*b) (right : 0<x*g-y*f) :
    (x-b)^2+(y-c)^2 < (x-f)^2+(y-g)^2 := by
  have sep : 0<(b-f)^2+(c-g)^2 := by
    by_contra! h
    have h1 : b=f := by nlinarith [sq_nonneg (c-g),sq_nonneg (b-f)]
    have h2 : c=g := by nlinarith [sq_nonneg (c-g),sq_nonneg (b-f)]
    rw [h1,h2] at ori
    linarith
  have ident : (((x-f)^2+(y-g)^2)-((x-b)^2+(y-c)^2))*(b*g-c*f) =
      ((x*c-y*b)+(x*g-y*f))*((b-f)^2+(c-g)^2) := by
    linear_combination (x*g-y*f-(x*c-y*b)-(b*g-c*f))*iso
  have pos := mul_pos (add_pos left right) sep
  rw [←ident] at pos
  exact sub_pos.mp ((mul_pos_iff_of_pos_right ori).mp pos)

lemma side (A P B C : V) (eq : dist A B = dist A C)
    (abc : 0<turn A B C) (apb : 0<turn A P B) (apc : 0<turn A P C) :
    dist P B < dist P C := by
  have he := congrArg (fun r : ℝ => r^2) eq
  simp only [norm2] at he
  have h := side_aux (B 0-A 0) (B 1-A 1) (C 0-A 0) (C 1-A 1) (P 0-A 0) (P 1-A 1)
    (by linarith only [he]) abc apb apc
  have out : dist P B ^2 < dist P C ^2 := by rw [norm2,norm2]; linarith
  nlinarith [dist_nonneg (x:=P) (y:=C),dist_nonneg (x:=P) (y:=B)]

private lemma monoFin {m : ℕ} (f : Fin m → ℝ)
    (step : ∀ j k : Fin m, k.val = j.val+1 → f j < f k) : StrictMono f := by
  cases m with
  | zero => intro a; exact Fin.elim0 a
  | succ m => exact Fin.strictMono_iff_lt_succ.mpr (fun j => step _ _ rfl)

lemma lengths {n m : ℕ} (_hm : 2 ≤ m) (hn : n=2*m+1)
    (u : ℕ → V) (period : ∀ i, u (i+n)=u i)
    (orient : ∀ i p q r : ℕ, p<q → q<r → r<n →
      0<turn (u (i+p)) (u (i+q)) (u (i+r)))
    (D : Finset ℝ) (small : D.card ≤ m)
    (mem : ∀ i k : ℕ, 0<k → k<n → dist (u i) (u (i+k)) ∈ D)
    (d : ℝ) (long : ∀ i, dist (u i) (u (i+m+1))=d) :
    ∀ i k : ℕ, 0<k → k ≤ m → dist (u i) (u (i+k))=dist (u 0) (u k) := by
  have shorter (i : ℕ) : dist (u i) (u (i+m)) = d := by
    have h := long (i+m)
    rwa [show i+m+m+1=i+n by omega,period,dist_comm] at h
  let f (i : ℕ) (j : Fin m) := dist (u i) (u (i+(j.val+1)))
  have inc (i : ℕ) : StrictMono (f i) := by
    apply monoFin
    intro j l hl
    let k := j.val+1
    have kj := l.isLt
    have kn : k < m := by dsimp [k]; omega
    have kp : 0<k := by omega
    change dist (u i) (u (i+k)) < dist (u i) (u (i+(l.val+1)))
    rw [hl]
    have rotated (a b c : ℕ) (ab : a<b) (bc : b<c) (cn : c<n) :
        0 < turn (u (i+c)) (u (i+a)) (u (i+b)) := by
      exact (orient i a b c ab bc cn).trans_eq (turn_cycle _ _ _)
    apply side (u (i+(k+m+1)))
    · rw [dist_comm,show i+(k+m+1)=i+k+m+1 by omega,long,dist_comm,
          show i+k+m+1=i+(k+1)+m by omega,shorter]
    · exact rotated _ _ _ (by omega) (by omega) (by omega)
    · simpa only [Nat.add_zero] using rotated 0 k (k+m+1) kp (by omega) (by omega)
    · simpa only [Nat.add_zero] using rotated 0 (k+1) (k+m+1) (by omega) (by omega) (by omega)
  have inside (i : ℕ) (j : Fin m) : f i j ∈ D :=
    mem i _ (by omega) (by have := j.isLt; omega)
  have le := Finset.card_le_card_of_injOn (s := Finset.univ) (t := D) (f 0)
    (fun j _ => inside 0 j) ((inc 0).injective.injOn)
  rw [Finset.card_fin] at le
  have card : D.card=m := by omega
  have same (i : ℕ) : f i = f 0 :=
    (Finset.orderEmbOfFin_unique card (inside i) (inc i)).trans
      (Finset.orderEmbOfFin_unique card (inside 0) (inc 0)).symm
  intro i k kp kle
  have eq := congrFun (same i) ⟨k-1,by omega⟩
  simpa only [f, Nat.sub_add_cancel kp, Nat.zero_add] using eq

end OddExt


namespace OddExt
open OMA.Alt660 Finset
open scoped Classical

def coord (p : V) : ℂ := ⟨p 0,p 1⟩

lemma coord_inj : Function.Injective coord := by
  intro p q h
  ext i
  fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

lemma plane_sq (p q : V) : Complex.normSq (coord p - coord q) = dist p q ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Complex.normSq_apply,coord,Real.dist_eq,pow_two]

lemma plane_dist (p q : V) : dist (coord p) (coord q) = dist p q := by
  have h := plane_sq p q
  rw [Complex.normSq_eq_norm_sq,← dist_eq_norm] at h
  nlinarith [dist_nonneg (x:=p) (y:=q),dist_nonneg (x:=coord p) (y:=coord q)]

private lemma product_fixed {a b c d : ℂ} (aN : Complex.normSq a=Complex.normSq c)
    (bN : Complex.normSq b=Complex.normSq d)
    (sN : Complex.normSq (a+b)=Complex.normSq (c+d))
    (p : 0<(a*starRingEnd ℂ b).im) (p' : 0<(c*starRingEnd ℂ d).im) :
    a*starRingEnd ℂ b = c*starRingEnd ℂ d := by
  rw [Complex.normSq_add,Complex.normSq_add,aN,bN] at sN
  have re : (a*starRingEnd ℂ b).re = (c*starRingEnd ℂ d).re := by linarith
  have norm : Complex.normSq (a*starRingEnd ℂ b)=Complex.normSq (c*starRingEnd ℂ d) := by
    simp only [Complex.normSq_mul,Complex.normSq_conj,aN,bN]
  rw [Complex.normSq_apply,Complex.normSq_apply,re] at norm
  exact Complex.ext re (by nlinarith)

lemma normal (C : Finset V) (hn : 2 < C.card)
    (u : ℕ → V) (period : ∀ i, u (i+C.card)=u i)
    (cover : ∀ z ∈ C, ∃ i, u i=z)
    (apart : ∀ i, u i ≠ u (i+1))
    (ori : ∀ i, 0 < turn (u i) (u (i+1)) (u (i+2)))
    (one : ∀ i, dist (u i) (u (i+1))=dist (u 0) (u 1))
    (two : ∀ i, dist (u i) (u (i+2))=dist (u 0) (u 2)) :
    ∃ (f : V → ℂ) (r : ℝ), Function.Injective f ∧
      (∀ x y, dist (f x) (f y)=r*dist x y) ∧
      ∀ z : ℂ, z∈C.image f ↔ z^C.card=1 := by
  classical
  let Z (i : ℕ) := coord (u i)
  let E (i : ℕ) := Z (i+1)-Z i
  have en (i : ℕ) : E i ≠ 0 := sub_ne_zero.mpr (fun h => apart i (coord_inj h.symm))
  have ns (i : ℕ) : Complex.normSq (E i)=Complex.normSq (E 0) := by
    dsimp only [E,Z]
    rw [plane_sq,plane_sq,dist_comm (u (i+1)),one,dist_comm (u 1)]
  have ps (i : ℕ) : 0 < (E (i+1)*starRingEnd ℂ (E i)).im := by
    have h := ori i
    simp only [E,Z,coord,turn,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im] at h ⊢
    linarith
  have prod (i : ℕ) : E (i+1)*starRingEnd ℂ (E i) = E 1*starRingEnd ℂ (E 0) := by
    apply product_fixed ((ns _).trans (ns 1).symm) (ns _) _ (ps i) (ps 0)
    simp only [E, sub_add_sub_cancel, Z, plane_sq]
    rw [dist_comm (u (i+1+1)),two,dist_comm (u 2)]
  let q := E 1 / E 0
  have step (i : ℕ) : E (i+1)=q*E i := by
    have same : E i * starRingEnd ℂ (E i) = E 0 * starRingEnd ℂ (E 0) := by
      rw [Complex.mul_conj,Complex.mul_conj,ns]
    have ei := prod i
    apply mul_right_cancel₀ (show starRingEnd ℂ (E i) ≠ 0 by simpa using en i)
    rw [mul_assoc,same,← mul_assoc]
    simpa [q,en] using ei
  have nq : q ≠ 1 := by
    intro h
    have eq := step 0
    rw [h,one_mul] at eq
    have hp := ps 0
    rw [eq,Complex.mul_conj] at hp
    exact lt_irrefl _ hp
  let s := (q-1)/E 0
  have sn : s ≠ 0 := div_ne_zero (sub_ne_zero.mpr nq) (en _)
  have factor : s*E 0=q-1 := by simp [s,en]
  have expE (i : ℕ) : E i = q^i * E 0 := by
    induction i with
    | zero => simp
    | succ i ih => rw [step,ih,pow_succ]; ring
  let f (p : V) := 1+s*(coord p-Z 0)
  have diff (a b : V) : f a-f b=s*(coord a-coord b) := by dsimp [f]; ring
  have finj : Function.Injective f := by
    intro a b h
    have eq := diff a b
    rw [h,sub_self] at eq
    exact coord_inj (sub_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_left sn))
  have fp (i : ℕ) : f (u i)=q^i := by
    induction i with
    | zero => simp [f,Z]
    | succ i ih =>
      have add := diff (u (i+1)) (u i)
      change f (u (i+1)) - f (u i) = s*E i at add
      rw [expE,ih,show s*(q^i*E 0)=q^i*(s*E 0) by ring,factor] at add
      rw [pow_succ]
      linear_combination add
  have root : q^C.card=1 := by
    have eq := fp (0+C.card)
    rw [period,fp,pow_zero,Nat.zero_add] at eq
    exact eq.symm
  refine ⟨f,‖s‖,finj,fun a b => ?_,?_⟩
  · rw [dist_eq_norm,diff,norm_mul,← dist_eq_norm,plane_dist]
  let R := Polynomial.nthRootsFinset C.card (1:ℂ)
  have nr : R.card ≤ C.card := by
    dsimp only [R]
    rw [Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots ..)
  have incl : C.image f ⊆ R := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨i,rfl⟩ := cover p hp
    apply (Polynomial.mem_nthRootsFinset (by omega : 0<C.card) 1).mpr
    rw [fp,←pow_mul,Nat.mul_comm,pow_mul,root,one_pow]
  have eq := Finset.eq_of_subset_of_card_le incl
    (by rwa [Finset.card_image_of_injective _ finj])
  intro z
  rw [eq]
  exact Polynomial.mem_nthRootsFinset (by omega) 1

end OddExt


namespace OddExt
open Finset OMA.AltCycle660 OMA.Alt660
open scoped Classical

theorem regular_odd (P : Finset V)
    (hc : ∀ c ∈ P, c ∉ convexHull ℝ (↑(P.erase c) : Set V))
    (ho : Odd P.card) (hs : 9 ≤ P.card)
    (small : (P.offDiag.image (fun p => dist p.1 p.2)).card ≤ P.card / 2) :
    ∃ (f : V → ℂ) (r : ℝ), Function.Injective f ∧
      (∀ x y, dist (f x) (f y)=r*dist x y) ∧
      ∀ z : ℂ, z ∈ P.image f ↔ z^P.card=1 := by
  classical
  let n := P.card
  obtain ⟨m,hm⟩ := ho
  have hn : n=2*m+1 := hm
  have mp : 2 ≤ m := by omega
  obtain ⟨e,order⟩ := OMA.AltCap660.ordering P (by omega)
    (convexIndependent_set_iff_notMem_convexHull_sdiff.mpr (by intro c hcP; simpa only [Finset.coe_erase] using hc c hcP))
  have nz : 0<n := by omega
  let u (i : ℕ) : V := e ⟨i%n,Nat.mod_lt _ nz⟩
  have periodic (i : ℕ) : u (i+n) = u i := by simp [u]
  have inside (i : ℕ) : u i ∈ P := (e _).property
  have apart (i k : ℕ) (hk : 0<k) (kn : k<n) : u i ≠ u (i+k) := by
    intro eq
    have h := congrArg Fin.val (e.injective (Subtype.ext eq))
    exact separate nz (i:=i) (p:=0) hk kn (by simpa [u] using h)
  let D := P.offDiag.image (fun p => dist p.1 p.2)
  have mem (x y : V) (hx : x∈P) (hy : y∈P) (ne : x≠y) : dist x y ∈ D :=
    mem_image.mpr ⟨(x,y), mem_offDiag.mpr ⟨hx,hy,ne⟩,rfl⟩
  have first := mem _ _ (inside 0) (inside (0+1)) (apart 0 1 (by decide) (by omega))
  let d := D.max' ⟨_, first⟩
  have dm : d∈D := max'_mem ..
  obtain ⟨⟨x,y⟩,hxy,xy⟩ := mem_image.mp dm
  obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hxy
  change dist x y = d at xy
  have maxd (i j : ℕ) : dist (u i) (u j) ≤ d := by
    by_cases eq : u i = u j
    · rw [eq,dist_self,←xy]; exact dist_nonneg
    · exact le_max' _ _ (mem _ _ (inside _) (inside _) eq)
  let a := e.symm ⟨x,hx⟩
  let b := e.symm ⟨y,hy⟩
  have pick (z : ↥P) : u (e.symm z).val = z := by simp [u, n, Nat.mod_eq_of_lt (e.symm z).isLt]
  have ax : u a.val = x := pick _
  have by' : u b.val = y := pick _
  have ne : a.val ≠ b.val := by intro h; exact hne (ax.symm.trans ((congrArg u h).trans by'))
  have reaches : ∃ i k : ℕ, 0<k ∧ k<n ∧ dist (u i) (u (i+k)) = d := by
    rcases lt_or_gt_of_ne ne with ab|ba
    · refine ⟨a.val,b.val-a.val,by omega,by have := b.isLt; omega,?_⟩
      rwa [show a.val+(b.val-a.val) = b.val by omega, ax, by']
    · refine ⟨b.val,a.val-b.val,by omega,by have := a.isLt; omega,?_⟩
      rwa [show b.val+(a.val-b.val)=a.val by omega, by', ax, dist_comm]

  have orient (i p q r : ℕ) (pq : p<q) (qr : q<r) (rn : r<n) :
      0<turn (u (i+p)) (u (i+q)) (u (i+r)) :=
    ordered (fun a b c => 0 < turn a b c) (fun a b c h => (turn_cycle a b c).symm ▸ h)
      nz (fun j => (e j : V)) order i p q r pq qr rn
  have good (i k : ℕ) (kp : 0<k) (kn : k<n) : dist (u i) (u (i+k)) ∈ D :=
    mem _ _ (inside _) (inside _) (apart _ _ kp kn)
  have sm : D.card ≤ m := by change D.card ≤ n / 2 at small; omega
  have tops := ranks mp hn u periodic orient D sm good d dm maxd reaches
  have same := lengths mp hn u periodic orient D sm good d tops
  apply normal P (by omega) u periodic
  · exact fun z hz => ⟨(e.symm ⟨z,hz⟩).val, pick ⟨z,hz⟩⟩
  · exact fun i => apart i 1 (by decide) (by omega)
  · intro i
    simpa only [Nat.add_zero] using orient i 0 1 2 (by decide) (by decide) (by omega)
  · exact fun i => same i 1 (by decide) (by omega)
  · exact fun i => same i 2 (by decide) mp

end OddExt

theorem OMA.solution : OMA.R_erdos_132_R1_H1_R1_H3_R2.H1 := by
  intro C hc ho hs hd hn
  exact (hn (OddExt.regular_odd C hc ho hs hd)).elim
