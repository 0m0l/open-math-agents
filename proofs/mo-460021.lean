import OMAStatements.S_mo_460021
import Mathlib

namespace OMA.Mo460021

open OMA.S_mo_460021 Real Set

noncomputable section

def sq (u : Point) : ℝ := u.1 ^ 2 + u.2 ^ 2

def dot (u v : Point) : ℝ := u.1 * v.1 + u.2 * v.2

def perp (u : Point) : Point := (-u.2, u.1)

def rot (e : Point) (b : ℝ) : Point := cos b • e + sin b • perp e

def atAngle (c e : Point) (r b : ℝ) : Point := c + r • rot e b

lemma sq_rot {e : Point} (he : sq e = 1) (b : ℝ) : sq (rot e b) = 1 := by
  calc
    _ = sq e * (sin b ^ 2 + cos b ^ 2) := by
      simp only [sq, rot, perp, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    _ = _ := by rw [he, sin_sq_add_cos_sq, mul_one]

lemma dot_rot {e : Point} (he : sq e = 1) (b : ℝ) : dot e (rot e b) = cos b := by
  calc
    _ = cos b * sq e := by
      simp only [dot, sq, rot, perp, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    _ = _ := by rw [he, mul_one]

lemma dot_coord {e : Point} (he : sq e = 1) (u : Point) :
    dot e u • e + dot (perp e) u • perp e = u := by
  have hh : ∀ t : ℝ, (sq e - 1) * t = 0 := by simp [he]
  apply Prod.ext
  · have := hh u.1
    simp only [dot, sq, perp, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this ⊢
    linarith
  · have := hh u.2
    simp only [dot, sq, perp, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this ⊢
    linarith

lemma sq_coord {e : Point} (he : sq e = 1) (u : Point) :
    dot e u ^ 2 + dot (perp e) u ^ 2 = sq u := by
  calc
    _ = sq e * sq u := by unfold dot perp sq; ring
    _ = _ := by rw [he, one_mul]

lemma dot_ge_neg_one {e u : Point} (he : sq e = 1) (hu : sq u = 1) :
    -1 ≤ dot e u := by
  have h := sq_coord he u
  rw [hu] at h
  nlinarith [sq_nonneg (dot (perp e) u)]

lemma angle_cap {P : Point → Prop} {c e : Point} {r a : ℝ}
    (he : sq e = 1) (ha : 0 ≤ a) (hap : a ≤ π) :
    capFits P c e r (cos a) ↔ ∀ b : ℝ, |b| ≤ a → P (atAngle c e r b) := by
  constructor
  · intro h b hb
    apply h (rot e b) (sq_rot he b)
    change cos a ≤ dot e (rot e b)
    rw [dot_rot he, ← cos_abs b]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hap hb
  · intro h u hu hd
    change cos a ≤ dot e u at hd
    let x := dot e u
    let y := dot (perp e) u
    have hxy : x ^ 2 + y ^ 2 = 1 := (sq_coord he u).trans hu
    have hx : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith [sq_nonneg y]
    let b := arccos x
    have hb0 : 0 ≤ b := arccos_nonneg _
    have hbπ : b ≤ π := arccos_le_pi _
    have hbc : cos b = x := cos_arccos hx.1 hx.2
    have hba : b ≤ a := by
      by_contra! hlt
      have hh := strictAntiOn_cos ⟨ha,hap⟩ ⟨hb0,hbπ⟩ hlt
      rw [hbc] at hh
      exact (not_lt_of_ge hd) hh
    have hbs : sin b = |y| := by
      rw [sin_arccos, show 1 - x ^ 2 = y ^ 2 by linarith, sqrt_sq_eq_abs]
    have hcoord : x • e + y • perp e = u := dot_coord he u
    change P (c + r • u)
    by_cases hy : 0 ≤ y
    · have hrot : rot e b = u := by simpa [rot, hbc, hbs, abs_of_nonneg hy] using hcoord
      simpa only [atAngle, hrot] using h b (by simpa [abs_of_nonneg hb0] using hba)
    · have hrot : rot e (-b) = u := by
        simpa [rot, cos_neg, sin_neg, hbc, hbs, abs_of_neg (lt_of_not_ge hy)] using hcoord
      simpa only [atAngle, hrot] using h (-b) (by simpa [abs_of_nonneg hb0] using hba)

lemma at_fits {P : Point → Prop} {A : CircularArc} (h : Fits P A) {b : ℝ}
    (hb : |b| ≤ A.a) : P (atAngle A.center A.middle A.r b) :=
  (angle_cap A.unit A.angle.1.le A.angle.2).mp h b hb

lemma sq_sub_atAngle (c e : Point) (r b : ℝ) :
    sq (atAngle c e r b - atAngle c e r (-b)) = (2*r*sin b)^2 * sq e := by
  simp only [sq, atAngle, rot, perp, cos_neg, sin_neg, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

lemma region_closed {n : ℕ} (p : Fin n → Halfplane) :
    IsClosed {z | region p z} := by
  have h : {z | region p z} = ⋂ i : Fin n,
      {z : Point | (p i).1 * z.1 + (p i).2.1 * z.2 ≤ (p i).2.2} := by
    ext z
    simp [region]
  rw [h]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

lemma region_convex {n : ℕ} (p : Fin n → Halfplane) :
    Convex ℝ {z | region p z} := by
  intro u hu v hv s t hs ht hst i
  have h₁ := mul_le_mul_of_nonneg_left (hu i) hs
  have h₂ := mul_le_mul_of_nonneg_left (hv i) ht
  change (p i).1 * (s*u.1+t*v.1) + (p i).2.1 * (s*u.2+t*v.2) ≤ (p i).2.2
  nlinarith [congrArg (fun x : ℝ => x * (p i).2.2) hst]

lemma coord_bound {u : Point} {R : ℝ} (h : sq u ≤ R ^ 2) :
    |u.1| ≤ |R| ∧ |u.2| ≤ |R| := by
  unfold sq at h
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    rw [sq_abs, sq_abs]
    linarith [sq_nonneg u.2]
  · apply (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    rw [sq_abs, sq_abs]
    linarith [sq_nonneg u.1]

lemma compact_region {P : Point → Prop} (hc : IsClosed {z | P z})
    (R : ℝ) (hR : ∀ z, P z → sq z ≤ R ^ 2) : IsCompact {z | P z} := by
  let box : Set Point := Icc (-|R|) |R| ×ˢ Icc (-|R|) |R|
  have hbox : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hi : box ∩ {z | P z} = {z | P z} := by
    apply inter_eq_right.mpr
    intro z hz
    obtain ⟨h₁,h₂⟩ := coord_bound (hR z hz)
    exact ⟨abs_le.mp h₁, abs_le.mp h₂⟩
  rw [← hi]
  exact hbox.inter_right hc

lemma diameter_pair {P : Point → Prop} (hc : IsCompact {z | P z})
    {o : Point} {ρ : ℝ} (hρ : 0 < ρ) (ho : ∀ z, sq (z-o) < ρ^2 → P z) :
    ∃ p q : Point, P p ∧ P q ∧ 0 < sq (q-p) ∧
      ∀ u v : Point, P u → P v → sq (v-u) ≤ sq (q-p) := by
  have hp : P o := ho _ (by simpa [sq] using sq_pos_of_pos hρ)
  have ht : P (o+(ρ/2,0)) := ho _ (by
    simp only [sq, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    nlinarith [sq_pos_of_pos hρ])
  obtain ⟨z,hz,hm⟩ := (hc.prod hc).exists_isMaxOn ⟨(o,o),hp,hp⟩
    (f := fun z : Point × Point => sq (z.2-z.1)) (by
      apply Continuous.continuousOn
      unfold sq
      fun_prop)
  refine ⟨z.1,z.2,hz.1,hz.2,?_,fun u v hu hv => hm (a := (u,v)) ⟨hu,hv⟩⟩
  have hh := hm (a := (o,o+(ρ/2,0))) ⟨hp,ht⟩
  change sq (o+(ρ/2,0)-o) ≤ sq (z.2-z.1) at hh
  simp only [sq, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at hh
  unfold sq
  simp only [Prod.fst_sub,Prod.snd_sub]
  nlinarith [sq_pos_of_pos hρ]

lemma sagitta (a x y : ℝ) (ha : 0 < a) (hap : a < π / 2)
    (hu : x ^ 2 + y ^ 2 = 1) (hy : cos a ≤ y) :
    |x| ≤ sin a ∧ 0 ≤ y - cos a ∧
      (y - cos a) * cos a ≤ (sin a - |x|) * sin a := by
  have hc : 0 < cos a := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hap⟩
  have hs : 0 ≤ sin a := (sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos])).le
  have hxs : |x| ^ 2 ≤ sin a ^ 2 := by
    rw [sq_abs]
    nlinarith [sin_sq_add_cos_sq a, mul_nonneg (sub_nonneg.mpr hy) (add_nonneg hc.le (hc.le.trans hy))]
  have hx : |x| ≤ sin a := (sq_le_sq₀ (abs_nonneg x) hs).mp hxs
  refine ⟨hx, sub_nonneg.mpr hy, ?_⟩
  have he : (y - cos a) * (y + cos a) = (sin a - |x|) * (sin a + |x|) := by
    nlinarith [sin_sq_add_cos_sq a, sq_abs x]
  nlinarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hy),
    mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx)]

lemma triangle_combo {P : Point → Prop} (hP : Convex ℝ {z | P z}) {p q w : Point}
    (hp : P p) (hq : P q) (hw : P w) {s t v : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hv : 0 ≤ v) (hst : s+t+v = 1) :
    P (s • p + t • q + v • w) := by
  by_cases hh : s+t = 0
  · have h₁ : s = 0 := by linarith
    have h₂ : t = 0 := by linarith
    have h₃ : v = 1 := by linarith
    simpa [h₁,h₂,h₃] using hw
  · have hpq : 0 < s+t := lt_of_le_of_ne (by linarith) (Ne.symm hh)
    have hmem := hP (x := p) hp (y := q) hq
      (div_nonneg hs hpq.le) (div_nonneg ht hpq.le)
      (show s/(s+t)+t/(s+t) = 1 by rw [← add_div, div_self hh])
    have hmem' := hP hmem hw hpq.le hv hst
    have he (x : ℝ) : (s+t)*(x/(s+t)) = x := by field_simp
    change P _ at hmem'
    simpa only [smul_add, smul_smul, smul_eq_mul, he] using hmem'

-- A sufficiently shallow arc through the base endpoints stays inside the triangle.
lemma bend_core {P : Point → Prop} (hP : Convex ℝ {z | P z}) {m e : Point}
    (he : sq e = 1) {d X Y : ℝ} (hd : 0 < d) (hY : 0 < Y)
    (hp : P (m - d • perp e)) (hq : P (m + d • perp e))
    (hw : P (m + X • perp e + Y • e)) :
    ∃ A : CircularArc, Fits P A ∧ A.a < π/2 ∧ 2*A.r*sin A.a = 2*d := by
  let k := Y / (d + |X|)
  have hk : 0 < k := div_pos hY (by positivity)
  let a := arctan k
  have ha : 0 < a := arctan_pos.mpr hk
  have hap : a < π/2 := arctan_lt_pi_div_two _
  have hs : 0 < sin a := sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos])
  have hc : 0 < cos a := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hap⟩
  have hsc : sin a = k * cos a := by simp [a, sin_arctan, cos_arctan, div_eq_mul_inv]
  let r := d / sin a
  have hr : 0 < r := div_pos hd hs
  have hrs : r * sin a = d := div_mul_cancel₀ _ hs.ne'
  let A : CircularArc := ⟨m - (r*cos a) • e,e,he,r,hr,a,ha,by linarith [pi_pos]⟩
  refine ⟨A,?_,hap,?_⟩
  · intro u hu hb
    change cos a ≤ dot e u at hb
    let x := dot (perp e) u
    let y := dot e u
    have hxy : x^2+y^2 = 1 := by rw [add_comm]; exact (sq_coord he u).trans hu
    obtain ⟨hx, hy, hxy'⟩ := sagitta a x y ha hap hxy hb
    have hsmall : r*(y-cos a) ≤ r*(sin a-|x|)*k := by
      apply le_of_mul_le_mul_right _ hc
      calc
        _ = r*((y-cos a)*cos a) := by ring
        _ ≤ r*((sin a-|x|)*sin a) := mul_le_mul_of_nonneg_left hxy' hr.le
        _ = _ := by rw [hsc]; ring
    let v := r*(y-cos a)/Y
    have hv : 0 ≤ v := div_nonneg (mul_nonneg hr.le hy) hY.le
    have hvY : v*Y = r*(y-cos a) := div_mul_cancel₀ _ hY.ne'
    have hvD : v*(d+|X|) ≤ d-r*|x| := by
      apply le_of_mul_le_mul_right _ hY
      have hh : k*(d+|X|) = Y := div_mul_cancel₀ _ (by positivity)
      calc
        _ = r*(y-cos a)*(d+|X|) := by rw [mul_right_comm, hvY]
        _ ≤ (r*(sin a-|x|)*k)*(d+|X|) :=
          mul_le_mul_of_nonneg_right hsmall (by positivity)
        _ = (d-r*|x|)*Y := by rw [mul_assoc, hh, mul_sub, hrs]
    let j := (r*x-v*X)/d
    have hj : j*d = r*x-v*X := div_mul_cancel₀ _ hd.ne'
    have hjabs : |j| ≤ 1-v := by
      rw [abs_le]
      constructor <;> apply le_of_mul_le_mul_right _ hd <;>
        nlinarith [le_abs_self x, neg_abs_le x, le_abs_self X, neg_abs_le X,
          mul_le_mul_of_nonneg_left (le_abs_self x) hr.le,
          mul_le_mul_of_nonneg_left (neg_abs_le x) hr.le,
          mul_le_mul_of_nonneg_left (le_abs_self X) hv,
          mul_le_mul_of_nonneg_left (neg_abs_le X) hv]
    let s := (1-v-j)/2
    let t := (1-v+j)/2
    have hs' : 0 ≤ s := by have := (abs_le.mp hjabs).2; dsimp [s]; linarith
    have ht' : 0 ≤ t := by have := (abs_le.mp hjabs).1; dsimp [t]; linarith
    have hcomb := triangle_combo hP hp hq hw hs' ht' hv (by dsimp [s,t]; ring)
    change P (m - (r*cos a) • e + r • u)
    have hu' : y • e + x • perp e = u := dot_coord he u
    rw [← hu']
    refine Eq.mpr (congrArg P ?_) hcomb
    apply Prod.ext
    · have hh₁ := congrArg (fun z : ℝ => z*e.1) hvY
      have hh₂ := congrArg (fun z : ℝ => z*(perp e).1) hj
      simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
      dsimp [s,t]
      linarith
    · have hh₁ := congrArg (fun z : ℝ => z*e.2) hvY
      have hh₂ := congrArg (fun z : ℝ => z*(perp e).2) hj
      simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
      dsimp [s,t]
      linarith
  · change 2*r*sin a = 2*d
    linarith

lemma diameter_bend {P : Point → Prop} (hP : Convex ℝ {z | P z})
    {o : Point} {ρ : ℝ} (hρ : 0 < ρ) (ho : ∀ z, sq (z-o) < ρ^2 → P z)
    {p q : Point} (hp : P p) (hq : P q) (hpq : 0 < sq (q-p)) :
    ∃ A : CircularArc, Fits P A ∧ A.a < π/2 ∧ 2*A.r*sin A.a = sqrt (sq (q-p)) := by
  let D := sqrt (sq (q-p))
  have hD : 0 < D := sqrt_pos.2 hpq
  have hD2 : D^2 = sq (q-p) := sq_sqrt hpq.le
  let d := D/2
  have hd : 0 < d := by positivity
  let e : Point := ((q.2-p.2)/D, -(q.1-p.1)/D)
  have he : sq e = 1 := by
    dsimp [sq,e]
    field_simp
    simpa [sq, Prod.fst_sub, Prod.snd_sub, add_comm] using hD2.symm
  let m : Point := (1/2 : ℝ) • (p+q)
  have hem : m-d • perp e = p := by
    apply Prod.ext <;> dsimp [m,d,e,perp] <;> field_simp <;> ring
  have hep : m+d • perp e = q := by
    apply Prod.ext <;> dsimp [m,d,e,perp] <;> field_simp <;> ring
  have hnormal (t : ℝ) : dot e (t • e) = t := by
    calc
      _ = t * sq e := by simp only [dot, sq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      _ = _ := by rw [he,mul_one]
  obtain ⟨w, hw, hwm⟩ : ∃ w, P w ∧ dot e (w-m) ≠ 0 := by
    by_cases h : dot e (o-m) = 0
    · let w := o + (ρ/2) • e
      have hw₁ : sq (w-o) = (ρ/2)^2 * sq e := by
        simp only [w,sq,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
          Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
        ring
      have hw₂ : dot e (w-m) = dot e (o-m) + dot e ((ρ/2) • e) := by
        simp only [w,dot,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add]
        ring
      rw [he,mul_one] at hw₁
      rw [h,hnormal,zero_add] at hw₂
      refine ⟨w, ho _ ?_, by rw [hw₂]; positivity⟩
      rw [hw₁]
      nlinarith [sq_pos_of_pos hρ]
    · exact ⟨o, ho _ (by simpa [sq] using sq_pos_of_pos hρ), h⟩
  have hmake (v : Point) (hv : sq v = 1) (hm₁ : P (m - d • perp v))
      (hm₂ : P (m + d • perp v)) (hpos : 0 < dot v (w-m)) :
      ∃ A : CircularArc, Fits P A ∧ A.a < π/2 ∧ 2*A.r*sin A.a = D := by
    have hh := dot_coord hv (w-m)
    have hww : m + dot (perp v) (w-m) • perp v + dot v (w-m) • v = w := by
      rw [add_assoc, add_comm (_ • perp v), hh, add_sub_cancel]
    obtain ⟨A,hA,hAa,hAr⟩ := bend_core hP hv hd hpos hm₁ hm₂ (hww ▸ hw)
    exact ⟨A,hA,hAa,hAr.trans (by dsimp [d]; ring)⟩
  rcases hwm.lt_or_gt with h | h
  · have hh : perp (-e) = -perp e := by apply Prod.ext <;> simp [perp]
    apply hmake (-e)
    · simpa [sq] using he
    · rw [hh, smul_neg, sub_neg_eq_add, hep]; exact hq
    · rw [hh, smul_neg, ← sub_eq_add_neg, hem]; exact hp
    · have hh : dot (-e) (w-m) = -dot e (w-m) := by
        simp only [dot,Prod.fst_neg,Prod.snd_neg]
        ring
      rw [hh]
      exact neg_pos.mpr h
  · exact hmake e he (hem ▸ hp) (hep ▸ hq) h

lemma sin_scale {a t : ℝ} (ha : 0 < a) (hap : a ≤ π) (ht : 0 < t) (ht₁ : t < 1) :
    t * sin a < sin (t*a) := by
  have h := strictConcaveOn_sin_Icc.2
    (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
    (show a ∈ Icc 0 π from ⟨ha.le,hap⟩) ha.ne'.symm
    (show 0 < 1-t from sub_pos.mpr ht₁) ht (by ring)
  simpa [smul_eq_mul] using h

lemma chord_bound {P : Point → Prop} {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ u v, P u → P v → sq (v-u) ≤ D ^ 2)
    {A : CircularArc} (hA : Fits P A) {b : ℝ} (hb : 0 ≤ b) (hba : b ≤ A.a) :
    2*A.r*sin b ≤ D := by
  have h₁ := at_fits hA (b := b) (by simpa [abs_of_nonneg hb] using hba)
  have h₂ := at_fits hA (b := -b) (by simpa [abs_of_nonneg hb] using hba)
  have hh := hdiam _ _ h₂ h₁
  rw [sq_sub_atAngle, (show sq A.middle = 1 from A.unit), mul_one] at hh
  exact (sq_le_sq₀ (by
    exact mul_nonneg (mul_nonneg (by norm_num) A.pos.le)
      (sin_nonneg_of_nonneg_of_le_pi hb (hba.trans A.angle.2))) hD).1 hh

-- A fixed positive angle supplies a test chord. If the radius is large, the test
-- forces the arc angle to be small, and the length approaches the chord bound.
lemma upper_radius {P : Point → Prop} {D L : ℝ} (hD : 0 < D) (hL : D < L)
    (hdiam : ∀ u v, P u → P v → sq (v-u) ≤ D ^ 2) :
    ∃ T : ℝ, 0 < T ∧ ∀ A : CircularArc, Fits P A → L ≤ length A → A.r ≤ T := by
  have hL₀ : 0 < L := hD.trans hL
  let δ := (L-D)/(2*L)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ < 1/2 := by dsimp [δ]; apply (div_lt_iff₀ (by positivity)).2; linarith
  have hδπ : δ < π := by linarith [pi_gt_three]
  have hsin : 0 < sin δ := sin_pos_of_pos_of_lt_pi hδ hδπ
  let T := D / (2*sin δ)
  refine ⟨T,by positivity,?_⟩
  intro A hA hlen
  by_contra! hT
  have haδ : A.a < δ := by
    by_contra! hh
    have hch := chord_bound hD.le hdiam hA hδ.le hh
    have hh' : D < A.r * (2*sin δ) := (div_lt_iff₀ (by positivity)).1 hT
    linarith
  have ha := A.angle.1
  have hr := A.pos
  have hsinA := sin_gt_sub_cube ha
  have hch := chord_bound hD.le hdiam hA ha.le le_rfl
  have haa : A.a ^ 2 / 6 ≤ δ := by
    nlinarith [mul_nonneg ha.le (show 0 ≤ 1 - A.a by linarith)]
  have h₁ : (1-δ)*length A ≤ 2*A.r*(A.a-A.a^3/6) := by
    have h := mul_nonneg (sub_nonneg.mpr haa) (show 0 ≤ 2*A.r*A.a from by positivity)
    unfold length
    nlinarith
  have h₂ := mul_lt_mul_of_pos_left hsinA (show 0 < 2*A.r by positivity)
  have h₃ : (1-δ)*L ≤ (1-δ)*length A := mul_le_mul_of_nonneg_left hlen (by linarith)
  have hδL : δ*(2*L) = L-D := div_mul_cancel₀ _ (by positivity)
  linarith

abbrev ArcParam := Point × Point × ℝ × ℝ

-- A relative angle parameter makes feasibility closed even when the angle is zero.
def paramFits (P : Point → Prop) (z : ArcParam) : Prop :=
  sq z.2.1 = 1 ∧ ∀ t : ℝ, |t| ≤ 1 →
    P (atAngle z.1 z.2.1 z.2.2.1 (t*z.2.2.2))

lemma param_closed {P : Point → Prop} (hP : IsClosed {z | P z}) :
    IsClosed {z : ArcParam | paramFits P z} := by
  have hh : {z : ArcParam | paramFits P z} =
    {z : ArcParam | sq z.2.1 = 1} ∩
      ⋂ (t : {t : ℝ // |t| ≤ 1}),
        {z : ArcParam | P (atAngle z.1 z.2.1 z.2.2.1 (t.1*z.2.2.2))} := by
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Subtype.forall, paramFits]
  rw [hh]
  apply IsClosed.inter
  · apply isClosed_eq _ continuous_const
    unfold sq
    fun_prop
  · apply isClosed_iInter
    intro t
    change IsClosed ((fun z : ArcParam => atAngle z.1 z.2.1 z.2.2.1 (t.1*z.2.2.2)) ⁻¹' {z | P z})
    apply hP.preimage
    unfold atAngle rot perp
    fun_prop

lemma param_cap {P : Point → Prop} {A : CircularArc} :
    paramFits P (A.center,A.middle,A.r,A.a) ↔ Fits P A := by
  change _ ↔ capFits P _ _ _ _
  rw [angle_cap A.unit A.angle.1.le A.angle.2]
  constructor
  · rintro ⟨_,h⟩ b hb
    have h' : |b/A.a| ≤ 1 := by rw [abs_div, abs_of_pos A.angle.1, div_le_iff₀ A.angle.1, one_mul]; exact hb
    simpa only [div_mul_cancel₀ _ A.angle.1.ne'] using h (b/A.a) h'
  · intro h
    refine ⟨A.unit, fun t ht => h _ ?_⟩
    rw [abs_mul, abs_of_pos A.angle.1]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht A.angle.1.le

lemma optimize {P : Point → Prop} (hc : IsClosed {z | P z})
    {R D : ℝ} (hR : ∀ z, P z → sq z ≤ R^2) (hD : 0 < D)
    (hdiam : ∀ u v, P u → P v → sq (v-u) ≤ D^2)
    {F : ℝ → ℝ → ℝ} (hF : Continuous (fun z : ℝ × ℝ => F z.1 z.2))
    (hFr : ∀ a, F 0 a = 0) (hFa : ∀ r, F r 0 = 0)
    (hFle : ∀ A : CircularArc, F A.r A.a ≤ length A)
    {B : CircularArc} (hB : Fits P B) (hBD : D < F B.r B.a) :
    ∃ A : CircularArc, Fits P A ∧ ∀ C : CircularArc, Fits P C → F C.r C.a ≤ F A.r A.a := by
  let L := F B.r B.a
  have hL : 0 < L := hD.trans hBD
  obtain ⟨T,hT,hTr⟩ := upper_radius hD hBD hdiam
  let K := |R|+T
  let sqBox : ℝ → Set Point := fun k => Icc (-k) k ×ˢ Icc (-k) k
  let box : Set ArcParam := sqBox K ×ˢ sqBox 1 ×ˢ Icc 0 T ×ˢ Icc 0 π
  have hbcompact : IsCompact box :=
    (isCompact_Icc.prod isCompact_Icc).prod
      ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))
  let S := box ∩ {z | paramFits P z}
  have hS : IsCompact S := hbcompact.inter_right (param_closed hc)
  have hmem (C : CircularArc) (hC : Fits P C) (hCL : L ≤ F C.r C.a) :
      (C.center,C.middle,C.r,C.a) ∈ S := by
    have hCr := hTr C hC (hCL.trans (hFle C))
    have hmid : P (C.center + C.r • C.middle) := by
      simpa [atAngle,rot] using at_fits hC (b := 0) (by simpa using C.angle.1.le)
    obtain ⟨h₁,h₂⟩ := coord_bound (hR _ hmid)
    obtain ⟨h₃,h₄⟩ := coord_bound (R := 1) (show sq C.middle ≤ (1:ℝ)^2 by rw [show sq C.middle = 1 from C.unit]; norm_num)
    simp only [abs_one] at h₃ h₄
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₁ h₂
    have hcoord (x y : ℝ) (hx : |x+C.r*y| ≤ |R|) (hy : |y| ≤ 1) : |x| ≤ K := by
      calc
        |x| = |(x+C.r*y) - C.r*y| := by ring_nf
        _ ≤ |x+C.r*y| + |C.r*y| := abs_sub _ _
        _ ≤ K := by
          rw [abs_mul, abs_of_pos C.pos]
          have := mul_le_mul_of_nonneg_left hy C.pos.le
          dsimp [K]
          linarith
    exact ⟨⟨⟨abs_le.mp (hcoord _ _ h₁ h₃),abs_le.mp (hcoord _ _ h₂ h₄)⟩,
      ⟨abs_le.mp h₃,abs_le.mp h₄⟩,⟨C.pos.le,hCr⟩,⟨C.angle.1.le,C.angle.2⟩⟩,
      param_cap.mpr hC⟩
  obtain ⟨z,hz,hm⟩ := hS.exists_isMaxOn ⟨_,hmem B hB le_rfl⟩
    (f := fun z : ArcParam => F z.2.2.1 z.2.2.2)
    (hF.comp (by fun_prop)).continuousOn
  have hzL : L ≤ F z.2.2.1 z.2.2.2 := hm (hmem B hB le_rfl)
  obtain ⟨⟨_,_,⟨hr,_⟩,⟨ha,hap⟩⟩,hfit⟩ := hz
  have hr' : 0 < z.2.2.1 := by
    refine lt_of_le_of_ne hr (fun h => ?_)
    rw [← h,hFr] at hzL
    exact hL.not_ge hzL
  have ha' : 0 < z.2.2.2 := by
    refine lt_of_le_of_ne ha (fun h => ?_)
    rw [← h,hFa] at hzL
    exact hL.not_ge hzL
  let A : CircularArc := ⟨z.1,z.2.1,hfit.1,z.2.2.1,hr',z.2.2.2,ha',hap⟩
  refine ⟨A,param_cap.mp hfit,fun C hC => ?_⟩
  by_cases hh : L ≤ F C.r C.a
  · exact hm (hmem C hC hh)
  · exact (le_of_not_ge hh).trans hzL

lemma cheb_cos_mul (b : ℝ) (m : ℕ) : cheb (cos b) m = cos ((m:ℝ)*b) := by
  suffices hh : cheb (cos b) m = cos ((m:ℝ)*b) ∧
      cheb (cos b) (m+1) = cos (((m+1:ℕ):ℝ)*b) from hh.1
  induction m with
  | zero => simp [cheb]
  | succ k ih =>
    refine ⟨ih.2,?_⟩
    rw [show k.succ+1=k+2 by omega, cheb, ih.1, ih.2]
    have h₁ : (((k+2:ℕ):ℝ)*b) = ((k+1:ℕ):ℝ)*b+b := by push_cast; ring
    have h₂ : (k:ℝ)*b = ((k+1:ℕ):ℝ)*b-b := by push_cast; ring
    rw [h₁,h₂,cos_add,cos_sub]
    ring

def chordOf (m : ℕ) (A : CircularArc) : ChordData :=
  ⟨A.center,A.middle,A.r,cos (A.a/m),sin (A.a/m)⟩

lemma chord_admissible {P : Point → Prop} {m : ℕ} (hm : 2 ≤ m)
    {A : CircularArc} (hA : Fits P A) : admissible P m (chordOf m A) := by
  have hm₀ : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm₁ : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  have ha := A.angle.1
  have hap := A.angle.2
  have hb : 0 < A.a/m := div_pos ha hm₀
  have hbp : π/(m:ℝ) < π := by apply (div_lt_iff₀ hm₀).2; nlinarith [pi_pos]
  have hle : A.a/m ≤ π/m := div_le_div_of_nonneg_right hap hm₀.le
  refine ⟨A.unit,A.pos,sin_pos_of_pos_of_lt_pi hb (hle.trans_lt hbp),?_,?_,?_⟩
  · exact cos_sq_add_sin_sq _
  · exact cos_le_cos_of_nonneg_of_le_pi hb.le hbp.le hle
  · change capFits P A.center A.middle A.r (cheb (cos (A.a/m)) m)
    rw [cheb_cos_mul, mul_div_cancel₀ _ hm₀.ne']
    exact hA

lemma lift_chord {P : Point → Prop} {m : ℕ} (hm : 2 ≤ m)
    {B : ChordData} (hB : admissible P m B) :
    ∃ A : CircularArc, Fits P A ∧ chordOf m A = B := by
  obtain ⟨he,hr,hs,hunit,ht,hcap⟩ := hB
  have hm₀ : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm₁ : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hbp : π/(m:ℝ) ≤ π := by apply (div_le_iff₀ hm₀).2; nlinarith [pi_pos]
  let b := arccos B.t
  have hb₀ : 0 ≤ b := arccos_nonneg _
  have hbπ : b ≤ π := arccos_le_pi _
  have hbc : cos b = B.t := cos_arccos (by nlinarith [sq_nonneg B.s]) (by nlinarith [sq_nonneg B.s])
  have hbs : sin b = B.s := by
    rw [sin_arccos, show 1 - B.t ^ 2 = B.s ^ 2 by linarith, sqrt_sq hs.le]
  have hb : 0 < b := by
    refine lt_of_le_of_ne hb₀ (fun h => ?_)
    rw [← h,sin_zero] at hbs
    linarith
  have hba : b ≤ π/(m:ℝ) := by
    by_contra! h
    have hh := strictAntiOn_cos ⟨by positivity,hbp⟩ ⟨hb₀,hbπ⟩ h
    rw [hbc] at hh
    exact ht.not_gt hh
  have hbap : (m:ℝ)*b ≤ π := by
    rw [mul_comm]
    exact (le_div_iff₀ hm₀).1 hba
  let A : CircularArc := ⟨B.center,B.middle,he,B.r,hr,m*b,by positivity,hbap⟩
  refine ⟨A,?_,?_⟩
  · change capFits P B.center B.middle B.r (cos ((m:ℝ)*b))
    rw [← cheb_cos_mul, hbc]
    exact hcap
  · rcases B with ⟨c,e,r,t,s⟩
    change ChordData.mk c e r (cos ((m:ℝ)*b/m)) (sin ((m:ℝ)*b/m)) = _
    rw [mul_comm (m:ℝ) b, mul_div_cancel_right₀ _ hm₀.ne', hbc, hbs]

lemma score_bounds (m : ℕ) (hm : 2 ≤ m) (A : CircularArc) :
    (1-(π/m)^2/6)*length A ≤ score m (chordOf m A) ∧
      score m (chordOf m A) ≤ length A := by
  let a := A.a
  let r := A.r
  let M : ℝ := m
  have hM : 0 < M := by
    change 0 < (m:ℝ)
    exact_mod_cast (show 0 < m by omega)
  have ha : 0 < a := A.angle.1
  have hr : 0 < r := A.pos
  have hθ : 0 < a/M := div_pos ha hM
  have hθM : M*(a/M) = a := mul_div_cancel₀ _ hM.ne'
  have hπ : a/M ≤ π/M := div_le_div_of_nonneg_right A.angle.2 hM.le
  change (1-(π/M)^2/6)*(2*r*a) ≤ 2*M*r*sin (a/M) ∧ 2*M*r*sin (a/M) ≤ 2*r*a
  constructor
  · have hh : (1-(π/M)^2/6)*(a/M) ≤ sin (a/M) := by
      have hh := (sq_le_sq₀ hθ.le (by positivity)).2 hπ
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) hθ.le, sin_gt_sub_cube hθ]
    calc
      (1-(π/M)^2/6)*(2*r*a) = 2*M*r*((1-(π/M)^2/6)*(a/M)) := by
        linear_combination -(2*r*(1-(π/M)^2/6)) * hθM
      _ ≤ _ := by gcongr
  · have hh := mul_le_mul_of_nonneg_left (sin_le hθ.le) (show 0 ≤ 2*M*r by positivity)
    nlinarith [congrArg (fun z : ℝ => 2*r*z) hθM]

-- Interpolate between the two cap points with the same projection onto the middle direction.
lemma cap_disk {P : Point → Prop} (hP : Convex ℝ {z | P z})
    {e c w : Point} {r k : ℝ} (he : sq e = 1) (hfit : capFits P c e r k)
    (hw : sq w ≤ 1) (hk : k ≤ dot e w) : P (c+r • w) := by
  let y := dot e w
  let x := dot (perp e) w
  have hxy : y^2+x^2 ≤ 1 := (sq_coord he w).trans_le hw
  let s := sqrt (1-y^2)
  have hs : 0 ≤ s := sqrt_nonneg _
  have hss : s^2 = 1-y^2 := sq_sqrt (by linarith [sq_nonneg x])
  have hxs : |x| ≤ s := by
    apply (sq_le_sq₀ (abs_nonneg _) hs).mp
    rw [sq_abs,hss]
    linarith
  let u (b : ℝ) := y • e+b • perp e
  have hu (b : ℝ) (hb : b^2=s^2) : P (c+r • u b) := by
    apply hfit (u b)
    · change sq (u b) = 1
      calc
        _ = (y^2+b^2)*sq e := by
          simp only [u,sq,perp,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
          ring
        _ = _ := by rw [he,mul_one,hb,hss]; ring
    · change k ≤ dot e (u b)
      have hh : dot e (u b) = y*sq e := by
        simp only [u,dot,sq,perp,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
        ring
      rw [hh,he,mul_one]
      exact hk
  by_cases h : s = 0
  · have hx : x = 0 := abs_eq_zero.mp (le_antisymm (h ▸ hxs) (abs_nonneg _))
    have hh := dot_coord he w
    change u x = w at hh
    rw [← hh]
    exact hu x (by rw [hx,h])
  · let t := (x+s)/(2*s)
    have hs' : 0 < s := lt_of_le_of_ne hs (Ne.symm h)
    have ht : 0 ≤ t := div_nonneg (by linarith [(abs_le.mp hxs).1]) (by positivity)
    have ht₁ : t ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith [(abs_le.mp hxs).2])
    have htx : t*(2*s)=x+s := div_mul_cancel₀ _ (by positivity)
    have hp := hP (x := c+r • u s) (y := c+r • u (-s))
      (hu s rfl) (hu (-s) (by ring)) ht (sub_nonneg.mpr ht₁) (by ring)
    change P _ at hp
    have hh := dot_coord he w
    change u x = w at hh
    rw [← hh]
    refine Eq.mpr (congrArg P ?_) hp
    apply Prod.ext
    · have hhh := congrArg (fun z : ℝ => z*r*(perp e).1) htx
      simp only [u, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      linarith
    · have hhh := congrArg (fun z : ℝ => z*r*(perp e).2) htx
      simp only [u, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      linarith

-- The disk tangent to the cap chord and the original circle gives a longer full circle.
lemma major_exclusion {P : Point → Prop} (hP : Convex ℝ {z | P z})
    {A : CircularArc} (hA : Longest P A) : A.a ≤ π/2 ∨ A.a = π := by
  by_contra! h
  let k := cos A.a
  let α := (1+k)/2
  let β := (1-k)/2
  have hα : 0 ≤ α := by dsimp [α,k]; linarith [neg_one_le_cos A.a]
  have hk : k < 1 := strictAntiOn_cos ⟨le_rfl,pi_pos.le⟩
    ⟨A.angle.1.le,A.angle.2⟩ A.angle.1 |>.trans_eq cos_zero
  have hβ : 0 < β := by dsimp [β]; linarith
  have hlt : A.a < π := lt_of_le_of_ne A.angle.2 h.2
  have he : sq A.middle = 1 := A.unit
  let B : CircularArc := ⟨A.center+(A.r*α) • A.middle,A.middle,he,
    A.r*β,mul_pos A.pos hβ,π,pi_pos,le_rfl⟩
  have hB : Fits P B := by
    intro u hu _
    let w := α • A.middle+β • u
    have hw : sq w ≤ 1 := by
      have hh : sq w = 1-α*β*sq (A.middle-u) := by
        have hsum : α+β=1 := by dsimp [α,β]; ring
        have hh₁ := congrArg (fun z : ℝ => z*α) hsum
        have hh₂ := congrArg (fun z : ℝ => z*β) hsum
        have hE : sq w = (α^2+α*β)*sq A.middle+(β^2+α*β)*sq u-α*β*sq (A.middle-u) := by
          simp only [w,sq,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
            Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
          ring
        rw [hE,he,show sq u=1 from hu]
        nlinarith
      rw [hh]
      have hsq : 0 ≤ sq (A.middle-u) := by unfold sq; positivity
      exact sub_le_self _ (mul_nonneg (mul_nonneg hα hβ.le) hsq)
    have hd : k ≤ dot A.middle w := by
      have hh : dot A.middle w = α * sq A.middle+β*dot A.middle u := by
        simp only [w,dot,sq,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
        ring
      rw [hh,he,mul_one]
      have hh := mul_le_mul_of_nonneg_left (dot_ge_neg_one he hu) hβ.le
      dsimp [α,β] at *
      linarith
    have hh := cap_disk hP he hA.1 hw hd
    change P ((A.center+(A.r*α) • A.middle)+(A.r*β) • u)
    simpa only [w,smul_add,smul_smul,smul_eq_mul,add_assoc] using hh
  have hscale : 0 < (A.a-π/2)/(π/2) := div_pos (sub_pos.mpr h.1) (by positivity)
  have hscale' : (A.a-π/2)/(π/2) < 1 := by
    apply (div_lt_iff₀ (by positivity)).2
    linarith
  have hsin := sin_scale (show 0 < π/2 from by positivity) (show π/2 ≤ π from by linarith [pi_pos])
    hscale hscale'
  rw [sin_pi_div_two,mul_one,div_mul_cancel₀ _ (by positivity)] at hsin
  rw [sin_sub,sin_pi_div_two,cos_pi_div_two,mul_zero,mul_one,zero_sub] at hsin
  have hineq : 2*A.a < π*(1-k) := by
    have hh := (div_lt_iff₀ (show 0 < π/2 from by positivity)).1 hsin
    dsimp [k]
    linarith
  have hmax := hA.2 B hB
  change 2*(A.r*β)*π ≤ 2*A.r*A.a at hmax
  have hh := mul_lt_mul_of_pos_left hineq A.pos
  dsimp [β] at hmax
  nlinarith

lemma optimize_arcs {P : Point → Prop} (hc : IsClosed {z | P z})
    (hv : Convex ℝ {z | P z}) (hs : SolidBounded P) :
    (∃ A, Longest P A) ∧
    ∀ (m : ℕ), 2 ≤ m → ∃ B : ChordData,
      admissible P m B ∧
      (∀ C : ChordData, admissible P m C → score m C ≤ score m B) ∧
      ∃ A : CircularArc, Fits P A ∧ A.center = B.center ∧
        A.middle = B.middle ∧ A.r = B.r ∧ cos (A.a/m) = B.t ∧
        sin (A.a/m) = B.s ∧ score m B ≤ length A ∧
        ∀ C : CircularArc, Fits P C →
          (1 - (π / m)^2/6) * length C ≤ score m B := by
  obtain ⟨⟨o,ρ,hρ,ho⟩,R,hR⟩ := hs
  change ∀ z, sq (z-o) < ρ^2 → P z at ho
  change ∀ z, P z → sq z ≤ R^2 at hR
  obtain ⟨p,q,hp,hq,hpos,hmax⟩ := diameter_pair (compact_region hc R hR) hρ ho
  let D := sqrt (sq (q-p))
  have hD : 0 < D := sqrt_pos.2 hpos
  have hdiam : ∀ u v, P u → P v → sq (v-u) ≤ D^2 := by
    simpa only [D,sq_sqrt hpos.le] using hmax
  obtain ⟨B,hB,_,hBD⟩ := diameter_bend hv hρ ho hp hq hpos
  change 2*B.r*sin B.a = D at hBD
  constructor
  · have hb : D < length B := by
      rw [← hBD,length]
      exact mul_lt_mul_of_pos_left (sin_lt B.angle.1) (mul_pos (by norm_num) B.pos)
    obtain ⟨A,hA,hmax⟩ := optimize hc hR hD hdiam
      (F := fun r a => 2*r*a) (by fun_prop) (by simp) (by simp)
      (fun _ => le_rfl) hB hb
    exact ⟨A,hA,hmax⟩
  · intro m hm
    let F (r a : ℝ) := 2*(m:ℝ)*r*sin (a/m)
    have hm₀ : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hm₁ : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
    have hb : D < F B.r B.a := by
      have hh := sin_scale B.angle.1 B.angle.2 (one_div_pos.mpr hm₀) ((div_lt_one hm₀).2 hm₁)
      have hθ : (1/(m:ℝ))*B.a = B.a/m := one_div_mul_eq_div _ _
      rw [hθ] at hh
      have hh' := mul_lt_mul_of_pos_left hh (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) hm₀) B.pos)
      have hh₁ : (m:ℝ)*(1/(m:ℝ)) = 1 := mul_div_cancel₀ _ hm₀.ne'
      have hEq : 2*(m:ℝ)*B.r*((1/(m:ℝ))*sin B.a) = D := by
        calc
          _ = 2*B.r*((m:ℝ)*(1/(m:ℝ)))*sin B.a := by ring
          _ = _ := by rw [hh₁,mul_one,hBD]
      rw [hEq] at hh'
      exact hh'
    have hF : Continuous (fun z : ℝ × ℝ => F z.1 z.2) := by unfold F; fun_prop
    obtain ⟨A,hA,hAmax⟩ := optimize hc hR hD hdiam hF (by simp [F]) (by simp [F])
      (fun A => (score_bounds m hm A).2) hB hb
    refine ⟨chordOf m A,chord_admissible hm hA,?_,A,hA,rfl,rfl,rfl,rfl,rfl,
      (score_bounds m hm A).2,?_⟩
    · intro C hC
      obtain ⟨C',hC',rfl⟩ := lift_chord hm hC
      exact hAmax C' hC'
    · intro C hC
      exact (score_bounds m hm C).1.trans (hAmax C hC)

lemma triangle_closed : IsClosed {z | thinTriangle z} := by
  change IsClosed ({z : Point | 0 ≤ z.2} ∩
    ({z : Point | z.1+4*z.2 ≤ 4} ∩ {z : Point | -z.1+4*z.2 ≤ 4}))
  exact (isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le (by fun_prop) continuous_const))

lemma triangle_convex : Convex ℝ {z | thinTriangle z} := by
  intro u hu v hv s t hs ht hst
  change thinTriangle u at hu
  change thinTriangle v at hv
  obtain ⟨hu₁,hu₂,hu₃⟩ := hu
  obtain ⟨hv₁,hv₂,hv₃⟩ := hv
  change 0 ≤ s*u.2+t*v.2 ∧ s*u.1+t*v.1+4*(s*u.2+t*v.2) ≤ 4 ∧
    -(s*u.1+t*v.1)+4*(s*u.2+t*v.2) ≤ 4
  exact ⟨add_nonneg (mul_nonneg hs hu₁) (mul_nonneg ht hv₁),
    by nlinarith [mul_le_mul_of_nonneg_left hu₂ hs,mul_le_mul_of_nonneg_left hv₂ ht],
    by nlinarith [mul_le_mul_of_nonneg_left hu₃ hs,mul_le_mul_of_nonneg_left hv₃ ht]⟩

lemma triangle_coords {z : Point} (h : thinTriangle z) :
    0 ≤ z.2 ∧ z.2 ≤ 1 ∧ |z.1| ≤ 4*(1-z.2) := by
  refine ⟨h.1,by linarith [h.2.1,h.2.2],abs_le.mpr ⟨?_,?_⟩⟩
  · linarith [h.2.2]
  · linarith [h.2.1]

lemma triangle_solid : SolidBounded thinTriangle := by
  refine ⟨⟨(0,1/2),1/4,by norm_num,?_⟩,5,?_⟩
  · intro z hz
    change sq (z-((0,1/2):Point)) < (1/4:ℝ)^2 at hz
    obtain ⟨h₁,h₂⟩ := coord_bound hz.le
    change |z.1-0| ≤ |(1/4:ℝ)| at h₁
    change |z.2-1/2| ≤ |(1/4:ℝ)| at h₂
    norm_num at h₁ h₂
    obtain ⟨h₁,h₁'⟩ := abs_le.mp h₁
    obtain ⟨h₂,h₂'⟩ := abs_le.mp h₂
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro z hz
    obtain ⟨hy,hy',hx⟩ := triangle_coords hz
    have hh : |z.1| ≤ 4 := by linarith
    have hxx := (sq_le_sq₀ (abs_nonneg z.1) (show (0:ℝ) ≤ 4 from by norm_num)).2 hh
    rw [sq_abs] at hxx
    nlinarith [mul_nonneg hy (sub_nonneg.mpr hy')]

lemma triangle_diameter {u v : Point} (hu : thinTriangle u) (hv : thinTriangle v) :
    sq (v-u) ≤ 8^2 := by
  obtain ⟨hy,hy',hx⟩ := triangle_coords hu
  obtain ⟨hz,hz',hw⟩ := triangle_coords hv
  let t := |v.2-u.2|
  have ht : 0 ≤ t := abs_nonneg _
  have ht₁ : t ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have htSum : t ≤ v.2+u.2 := by
    simpa [abs_of_nonneg hy,abs_of_nonneg hz] using abs_sub v.2 u.2
  have hxx : |v.1-u.1| ≤ 8-4*t := by linarith [abs_sub v.1 u.1]
  have hsq := (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ 8-4*t from by linarith)).2 hxx
  rw [sq_abs] at hsq
  change (v.1-u.1)^2+(v.2-u.2)^2 ≤ 8^2
  have hts : t^2=(v.2-u.2)^2 := sq_abs _
  nlinarith [mul_nonneg ht (sub_nonneg.mpr ht₁)]

lemma apex_distance {u : Point} (hu : thinTriangle u) : sq (u-(0,1)) ≤ 17 := by
  obtain ⟨hy,hy',hx⟩ := triangle_coords hu
  have hh := (sq_le_sq₀ (abs_nonneg u.1)
    (show 0 ≤ 4*(1-u.2) from by linarith)).2 hx
  rw [sq_abs] at hh
  change (u.1-0)^2+(u.2-1)^2 ≤ 17
  nlinarith [mul_nonneg hy (sub_nonneg.mpr hy')]

lemma full_triangle {A : CircularArc} (hA : Fits thinTriangle A) (ha : A.a = π) :
    length A ≤ π := by
  have h₁ := hA (0,1) (by norm_num) (by
    rw [ha,cos_pi]
    simpa [dot] using dot_ge_neg_one (e := A.middle) (u := (0,1)) A.unit (by norm_num [sq]))
  have h₂ := hA (0,-1) (by norm_num) (by
    rw [ha,cos_pi]
    simpa [dot] using dot_ge_neg_one (e := A.middle) (u := (0,-1)) A.unit (by norm_num [sq]))
  obtain ⟨_,h₃,_⟩ := triangle_coords h₁
  have h₄ := h₂.1
  change A.center.2+A.r*1 ≤ 1 at h₃
  change 0 ≤ A.center.2+A.r*(-1) at h₄
  have hr : 2*A.r ≤ 1 := by linarith
  rw [length,ha]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hr pi_pos.le

open Filter Topology

lemma right_derivative_nonpos {f : ℝ → ℝ} {a d b : ℝ} (hab : a < b)
    (hd : HasDerivAt f d a) (hf : ∀ t ∈ Ioo a b, f t ≤ f a) : d ≤ 0 := by
  have hh : Tendsto (slope f a) (𝓝[>] a) (𝓝 d) := by
    have hh := hasDerivWithinAt_iff_tendsto_slope.mp (hd.hasDerivWithinAt (s := Ioi a))
    simpa only [sdiff_singleton_eq_self (show a ∉ Ioi a by simp)] using hh
  apply le_of_tendsto hh
  filter_upwards [Ioo_mem_nhdsGT hab] with t ht
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hf t ht)) (sub_nonneg.mpr ht.1.le)

def triangleAngle : ℝ := arctan (1/4)

lemma triangleAngle_pos : 0 < triangleAngle := arctan_pos.mpr (by norm_num)

lemma triangleAngle_lt : triangleAngle < π/2 := arctan_lt_pi_div_two _

lemma sin_triangleAngle : sin triangleAngle = 1/sqrt 17 := by
  rw [triangleAngle,sin_arctan]
  have hh : sqrt (1+(1/4:ℝ)^2) = sqrt 17 / 4 := by
    rw [show (1:ℝ)+(1/4)^2 = 17/16 by norm_num, sqrt_div (by norm_num : (0:ℝ) ≤ 17)]
    norm_num
  rw [hh]
  field_simp

lemma cos_triangleAngle : cos triangleAngle = 4/sqrt 17 := by
  rw [triangleAngle,cos_arctan]
  have hh : sqrt (1+(1/4:ℝ)^2) = sqrt 17 / 4 := by
    rw [show (1:ℝ)+(1/4)^2 = 17/16 by norm_num, sqrt_div (by norm_num : (0:ℝ) ≤ 17)]
    norm_num
  rw [hh]
  field_simp

-- At the angle of the base corner, the feasible symmetric arc can still gain length
-- by increasing its angle while reducing its radius.
lemma triangle_competitor : ∃ A : CircularArc, Fits thinTriangle A ∧
    8*triangleAngle/sin triangleAngle < length A := by
  let g (t : ℝ) := sqrt 17-4*cos t
  have hg (t : ℝ) : 0 < g t := by
    have hh : 4 < sqrt (17:ℝ) := (sq_lt_sq₀ (by norm_num) (sqrt_nonneg _)).mp (by norm_num)
    dsimp [g]
    linarith [cos_le_one t]
  have hsg : g triangleAngle = sin triangleAngle := by
    simp only [g,cos_triangleAngle,sin_triangleAngle]
    have hh := sq_sqrt (by norm_num : (0:ℝ) ≤ 17)
    field_simp
    nlinarith
  have hquarter : triangleAngle < 1/4 := by
    let f (t : ℝ) := t - arctan t
    have hmono : StrictMonoOn f (Icc 0 (1/4)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold f; fun_prop)
      intro t ht
      rw [interior_Icc] at ht
      have hh := ((hasDerivAt_id t).sub (hasDerivAt_arctan t)).deriv
      change 0 < deriv f t
      rw [show deriv f t = 1 - 1/(1+t^2) from hh]
      apply sub_pos.mpr
      exact (div_lt_one (by positivity)).2 (by nlinarith [sq_pos_of_pos ht.1])
    have hh := hmono (a := 0) (b := 1/4) ⟨le_rfl,by norm_num⟩ ⟨by norm_num,le_rfl⟩ (by norm_num)
    simpa [f,triangleAngle] using hh
  let f (t : ℝ) := 8*t/g t
  have hd : HasDerivAt f
      ((8*g triangleAngle-(8*triangleAngle)*(4*sin triangleAngle))/(g triangleAngle)^2) triangleAngle := by
    have hg' : HasDerivAt g (4*sin triangleAngle) triangleAngle := by
      convert (hasDerivAt_const triangleAngle (sqrt (17:ℝ))).sub
        ((hasDerivAt_cos triangleAngle).const_mul 4) using 1 <;> first | rfl | ring
    have hnum : HasDerivAt (fun t : ℝ => 8*t) 8 triangleAngle := by
      convert (hasDerivAt_id triangleAngle).const_mul 8 using 1 <;> first | rfl | ring
    have hdiv := hnum.div hg' (hg _).ne'
    change HasDerivAt f
      ((8*g triangleAngle-(8*triangleAngle)*(4*sin triangleAngle))/(g triangleAngle)^2) triangleAngle at hdiv
    exact hdiv
  have hdpos : 0 < (8*g triangleAngle-8*triangleAngle*(4*sin triangleAngle))/(g triangleAngle)^2 := by
    apply div_pos _ (sq_pos_of_pos (hg _))
    rw [hsg]
    have hs : 0 < sin triangleAngle :=
      sin_pos_of_pos_of_lt_pi triangleAngle_pos (by linarith [triangleAngle_lt,pi_pos])
    nlinarith [mul_pos hs (show 0 < 1-4*triangleAngle from by linarith)]
  obtain ⟨a,ha,hf⟩ : ∃ a ∈ Ioo triangleAngle (π/2), f triangleAngle < f a := by
    by_contra! h
    exact hdpos.not_ge (right_derivative_nonpos triangleAngle_lt hd h)
  let r := 4/g a
  have hr : 0 < r := div_pos (by norm_num) (hg _)
  let A : CircularArc := ⟨(0,-r*cos a),(0,1),by norm_num,r,hr,a,
    triangleAngle_pos.trans ha.1,by linarith [ha.2,pi_pos]⟩
  refine ⟨A,?_,?_⟩
  · intro u hu h
    change cos a ≤ 0*u.1+1*u.2 at h
    simp only [zero_mul,one_mul,zero_add] at h
    change 0 ≤ -r*cos a+r*u.2 ∧
      (0+r*u.1)+4*(-r*cos a+r*u.2) ≤ 4 ∧
      -(0+r*u.1)+4*(-r*cos a+r*u.2) ≤ 4
    have hsq := sq_sqrt (by norm_num : (0:ℝ) ≤ 17)
    have hlin (x : ℝ) (hx : x^2+u.2^2=1) : x+4*u.2 ≤ sqrt 17 := by
      by_contra! h
      have ht := (sq_lt_sq₀ (sqrt_nonneg _) ((sqrt_nonneg _).trans h.le)).2 h
      nlinarith [sq_nonneg (4*x-u.2)]
    have h₁ := hlin u.1 hu
    have h₂ := hlin (-u.1) (by simpa using hu)
    have hrg : r * g a = 4 := div_mul_cancel₀ _ (hg _).ne'
    dsimp [g] at hrg
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left h hr.le],
      by nlinarith [mul_le_mul_of_nonneg_left h₁ hr.le],
      by nlinarith [mul_le_mul_of_nonneg_left h₂ hr.le]⟩
  · change 8*triangleAngle/sin triangleAngle < 2*r*a
    have hfa : f a = 2*r*a := by dsimp [f,r]; ring
    rw [← hfa, ← hsg]
    exact hf

lemma sin_ratio {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ π) :
    a*sin b ≤ b*sin a := by
  rcases hab.lt_or_eq with h | rfl
  · have hb' := ha.trans h
    have hh := sin_scale hb' hb (div_pos ha hb') ((div_lt_one hb').2 h)
    rw [div_mul_cancel₀ _ hb'.ne'] at hh
    have hh' := mul_lt_mul_of_pos_right hh hb'
    rw [mul_right_comm, div_mul_cancel₀ _ hb'.ne'] at hh'
    simpa only [mul_comm (sin a) b] using hh'.le
  · rfl

def endPath (A : CircularArc) (σ t : ℝ) : Point :=
  A.center + A.r • (cos (A.a-t) • A.middle + (σ*sin (A.a-t)) • perp A.middle)

def endTangent (A : CircularArc) (σ : ℝ) : Point :=
  sin A.a • A.middle - (σ*cos A.a) • perp A.middle

def endChord (A : CircularArc) (σ : ℝ) : Point := (-σ) • perp A.middle

lemma endPath_zero (A : CircularArc) (σ : ℝ) : endPath A σ 0 = endpoints A σ := by
  apply Prod.ext <;>
    simp only [endPath, endpoints, perp, sub_zero, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

lemma endPath_atAngle (A : CircularArc) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (t : ℝ) :
    endPath A σ t = atAngle A.center A.middle A.r (σ*(A.a-t)) := by
  rcases hσ with rfl | rfl
  · simp only [endPath,atAngle,rot,one_mul]
  · simp only [endPath,atAngle,rot,neg_one_mul,cos_neg,sin_neg]

lemma endPath_fits {A : CircularArc} (hA : Fits thinTriangle A) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 2*A.a) :
    thinTriangle (endPath A σ t) := by
  have hh : |σ|=1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [endPath_atAngle A hσ]
  apply at_fits hA
  rw [abs_mul,hh,one_mul,abs_le]
  constructor <;> linarith

lemma endPath_deriv (A : CircularArc) (σ k l : ℝ) :
    HasDerivAt (fun t => k*(endPath A σ t).1 + l*(endPath A σ t).2)
      (k*(A.r*(endTangent A σ).1)+l*(A.r*(endTangent A σ).2)) 0 := by
  have hb : HasDerivAt (fun t : ℝ => A.a-t) (-1) 0 := by
    convert (hasDerivAt_const (0:ℝ) A.a).sub (hasDerivAt_id 0) using 1 <;> try rfl
    norm_num
  have hc := (hasDerivAt_cos (A.a-0)).comp 0 hb
  have hs := (hasDerivAt_sin (A.a-0)).comp 0 hb
  have hh (z x y : ℝ) :
      HasDerivAt (fun t => z+A.r*(cos (A.a-t)*x+σ*sin (A.a-t)*y))
      (A.r*(sin A.a*x-σ*cos A.a*y)) 0 := by
    convert (((hc.mul_const x).add ((hs.const_mul σ).mul_const y)).const_mul A.r).const_add z using 1
    all_goals first | rfl | (simp only [sub_zero, mul_neg, mul_one, neg_neg]; ring)
  have hadd := ((hh A.center.1 A.middle.1 (perp A.middle).1).const_mul k).add
      ((hh A.center.2 A.middle.2 (perp A.middle).2).const_mul l)
  convert hadd using 1 <;> rfl

lemma endChord_diff (A : CircularArc) (σ : ℝ) :
    endPath A (-σ) 0 - endPath A σ 0 = (2*A.r*sin A.a) • endChord A σ := by
  apply Prod.ext <;>
    simp only [endPath,endChord,sub_zero,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

lemma sign_square {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : σ^2=1 := by
  rcases hσ with rfl | rfl <;> norm_num

lemma endChord_unit (A : CircularArc) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    sq (endChord A σ) = 1 := by
  calc
    _ = σ^2*sq A.middle := by
      simp only [endChord,perp,sq,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    _ = _ := by rw [sign_square hσ,show sq A.middle = 1 from A.unit,one_mul]

lemma sq_smul_point (r : ℝ) (u : Point) : sq (r • u) = r^2*sq u := by
  simp only [sq,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma endChord_sqDist (A : CircularArc) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    sq (endPath A (-σ) 0 - endPath A σ 0) = (2*A.r*sin A.a)^2 := by
  rw [endChord_diff,sq_smul_point,endChord_unit A hσ,mul_one]

lemma base_wedge_bound {x y u v : ℝ} (hy : 0 ≤ y) (hv : 0 ≤ v)
    (hx : 4*y ≤ x) (hu : 4*v ≤ u) : 4*|x*v-y*u| ≤ x*u+y*v := by
  have hx₀ : 0 ≤ x := by linarith
  have hu₀ : 0 ≤ u := by linarith
  rw [← abs_of_nonneg (show (0:ℝ) ≤ 4 from by norm_num),← abs_mul,abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hx hu₀,
    mul_le_mul_of_nonneg_left hu hx₀,mul_nonneg hy hu₀,mul_nonneg hx₀ hv,mul_nonneg hy hv]

-- The inward endpoint tangent and the chord toward the other endpoint both lie in
-- the wedge at the base vertex.
lemma base_corner_angle {A : CircularArc} (hA : Fits thinTriangle A)
    (ha : A.a ≤ π/2) {σ ε : ℝ} (hσ : σ = 1 ∨ σ = -1) (hε : ε = 1 ∨ ε = -1)
    (hcorner : endpoints A σ = (4*ε,0)) : A.a ≤ triangleAngle := by
  have hs : 0 < sin A.a := sin_pos_of_pos_of_lt_pi A.angle.1 (by linarith [pi_pos])
  have hr : 0 < A.r := A.pos
  have hs' : 0 < 2*A.r*sin A.a := by positivity
  have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> norm_num
  have hstart : endPath A σ 0 = (4*ε,0) := (endPath_zero A σ).trans hcorner
  let W := endChord A σ
  let V := endTangent A σ
  have hside (z : Point) (hz : thinTriangle z) : ε*z.1+4*z.2 ≤ 4 := by
    rcases hε with rfl | rfl
    · simpa only [one_mul] using hz.2.1
    · simpa only [neg_one_mul] using hz.2.2
  have hpos : 0 < 2*A.a := by have := A.angle.1; positivity
  have h₁ : 0 ≤ V.2 := by
    have hh := right_derivative_nonpos hpos (endPath_deriv A σ 0 (-1)) (by
      intro t ht
      have ht' := (endPath_fits hA hσ ht.1.le ht.2.le).1
      rw [hstart]
      simp only [zero_mul,zero_add,neg_one_mul,neg_zero]
      linarith)
    change 0*(A.r*V.1)+(-1)*(A.r*V.2) ≤ 0 at hh
    exact nonneg_of_mul_nonneg_right (show 0 ≤ A.r*V.2 from by linarith) hr
  have h₂ : ε*V.1+4*V.2 ≤ 0 := by
    have hh := right_derivative_nonpos hpos (endPath_deriv A σ ε 4) (by
      intro t ht
      have ht' := hside _ (endPath_fits hA hσ ht.1.le ht.2.le)
      rw [hstart]
      change _ ≤ ε*(4*ε)+4*0
      have hh := sign_square hε
      nlinarith)
    change ε*(A.r*V.1)+4*(A.r*V.2) ≤ 0 at hh
    apply le_of_mul_le_mul_left _ hr
    nlinarith
  have hW : endPath A (-σ) 0 = (4*ε,0)+(2*A.r*sin A.a) • W := by
    rw [← hstart,← endChord_diff]
    abel
  have hother : thinTriangle (endPath A (-σ) 0) := endPath_fits hA hσ' le_rfl hpos.le
  rw [hW] at hother
  have h₃ : 0 ≤ W.2 := by
    have hh := hother.1
    change 0 ≤ 0+(2*A.r*sin A.a)*W.2 at hh
    exact nonneg_of_mul_nonneg_right (by simpa only [zero_add] using hh) hs'
  have h₄ : ε*W.1+4*W.2 ≤ 0 := by
    have hh := hside _ hother
    change ε*(4*ε+(2*A.r*sin A.a)*W.1)+4*(0+(2*A.r*sin A.a)*W.2) ≤ 4 at hh
    apply le_of_mul_le_mul_left _ hs'
    nlinarith [sign_square hε]
  have hwedge := base_wedge_bound h₃ h₁ (show 4*W.2 ≤ -ε*W.1 from by linarith)
    (show 4*V.2 ≤ -ε*V.1 from by linarith)
  have hdot : (-ε*W.1)*(-ε*V.1)+W.2*V.2 = cos A.a := by
    have hε₂ := sign_square hε
    calc
      _ = W.1*V.1+W.2*V.2 := by linear_combination (W.1*V.1)*hε₂
      _ = σ^2*cos A.a*sq A.middle := by
        simp only [W,V,endChord,endTangent,perp,sq,Prod.smul_fst,Prod.smul_snd,
          Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
        ring
      _ = _ := by rw [sign_square hσ,show sq A.middle = 1 from A.unit,one_mul,mul_one]
  have hdet : (-ε*W.1)*V.2-W.2*(-ε*V.1) = (-ε*σ)*sin A.a := by
    calc
      _ = (-ε*σ)*sin A.a*sq A.middle := by
        simp only [W,V,endChord,endTangent,perp,sq,Prod.smul_fst,Prod.smul_snd,
          Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
        ring
      _ = _ := by rw [show sq A.middle = 1 from A.unit,mul_one]
  have hεabs : |ε|=1 := by rcases hε with rfl | rfl <;> norm_num
  have hσabs : |σ|=1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [hdot,hdet,abs_mul,abs_mul,abs_neg,hεabs,hσabs,one_mul,one_mul,abs_of_pos hs] at hwedge
  by_contra! h
  have hh := sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) (by linarith [triangleAngle_pos,pi_pos])
  rw [sin_sub,cos_triangleAngle,sin_triangleAngle] at hh
  have hh' := mul_lt_mul_of_pos_right hh (sqrt_pos.2 (by norm_num : (0:ℝ) < 17))
  field_simp at hh'
  nlinarith

lemma triangle_longer_than_eight :
    ∃ B : CircularArc, Fits thinTriangle B ∧ 8 < length B := by
  obtain ⟨B,hB,hBl⟩ := triangle_competitor
  have hs : 0 < sin triangleAngle := sin_pos_of_pos_of_lt_pi triangleAngle_pos
    (by linarith [triangleAngle_lt,pi_pos])
  have hh : 8 ≤ 8*triangleAngle/sin triangleAngle := (le_div_iff₀ hs).2 (by
    linarith [sin_le triangleAngle_pos.le])
  exact ⟨B,hB,hh.trans_lt hBl⟩

lemma triangle_max_properties {A : CircularArc} (hA : Longest thinTriangle A) :
    A.a < π ∧ ¬corner (endpoints A 1) ∧ ¬corner (endpoints A (-1)) := by
  obtain ⟨B,hB,hBl⟩ := triangle_longer_than_eight
  have hlen : 8 < length A := hBl.trans_le (hA.2 B hB)
  have hap : A.a < π := by
    refine lt_of_le_of_ne A.angle.2 (fun h => ?_)
    have hh := full_triangle hA.1 h
    linarith [pi_lt_four]
  have ha := (major_exclusion triangle_convex hA).resolve_right hap.ne
  have hr := A.pos
  have ha₀ := A.angle.1
  have hs := sin_pos_of_pos_of_lt_pi ha₀ hap
  have no_corner (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : ¬corner (endpoints A σ) := by
    intro hcorner
    have hnσ : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> norm_num
    have h₁ := endPath_fits hA.1 hσ (t := 0) le_rfl (by positivity)
    have h₂ := endPath_fits hA.1 hnσ (t := 0) le_rfl (by positivity)
    have he (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (hbase : endpoints A σ = (4*ε,0)) : False := by
      have hangle := base_corner_angle hA.1 ha hσ hε hbase
      have hch := triangle_diameter h₁ h₂
      rw [endChord_sqDist A hσ] at hch
      have hchr := (sq_le_sq₀ (show 0 ≤ 2*A.r*sin A.a from by positivity) (by norm_num)).mp hch
      have han := sin_ratio ha₀ hangle (by linarith [triangleAngle_lt,pi_pos])
      have hsin := sin_pos_of_pos_of_lt_pi triangleAngle_pos (by linarith [triangleAngle_lt,pi_pos])
      obtain ⟨C,hC,hCl⟩ := triangle_competitor
      have hh : length A ≤ 8*triangleAngle/sin triangleAngle := by
        apply (le_div_iff₀ hsin).2
        unfold length
        nlinarith [mul_le_mul_of_nonneg_left han (show 0 ≤ 2*A.r from by positivity),
          mul_le_mul_of_nonneg_right hchr triangleAngle_pos.le]
      exact (hh.trans_lt hCl).not_ge (hA.2 C hC)
    rcases hcorner with h | h | h
    · exact he (-1) (Or.inr rfl) (by simpa using h)
    · exact he 1 (Or.inl rfl) (by simpa using h)
    · have hch := apex_distance h₂
      rw [← h, ← endPath_zero A σ, endChord_sqDist A hσ] at hch
      have hchr := (sq_le_sq₀ (show 0 ≤ 2*A.r*sin A.a from by positivity) (sqrt_nonneg 17)).mp
        (by rwa [sq_sqrt (by norm_num)])
      have hsin := sin_ratio ha₀ ha (by linarith [pi_pos])
      rw [sin_pi_div_two,mul_one] at hsin
      have hsqrt : sqrt (17:ℝ) ≤ 9/2 := (sq_le_sq₀ (sqrt_nonneg _) (by norm_num)).mp (by norm_num)
      have hh : length A ≤ (π/2)*sqrt 17 := by
        unfold length
        nlinarith [mul_le_mul_of_nonneg_left hsin (show 0 ≤ 2*A.r from by positivity),
          mul_le_mul_of_nonneg_left hchr (show 0 ≤ π/2 from by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ π/2 from by positivity),pi_lt_d2]
  exact ⟨hap,no_corner 1 (Or.inl rfl),no_corner (-1) (Or.inr rfl)⟩

end
end OMA.Mo460021

open OMA.S_mo_460021 OMA.Mo460021 in
theorem OMA.solution : type_of% @OMA.S_mo_460021.main := by
  constructor
  · intro n p hs
    obtain ⟨he,hc⟩ := optimize_arcs (region_closed p) (region_convex p) hs
    exact ⟨he, fun _ h => major_exclusion (region_convex p) h, hc⟩
  · exact ⟨(optimize_arcs triangle_closed triangle_convex triangle_solid).1,
      fun _ h => triangle_max_properties h⟩
