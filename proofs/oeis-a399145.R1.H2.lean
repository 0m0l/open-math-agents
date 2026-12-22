import OMAReductions.R_oeis_a399145_R1

-- Credit: @mattdax (AI-assisted).
/-!
# Pairwise proper crossings for OEIS A399145

For an aligned pair of regular polygons of orders `3 ≤ m < k`, each vertex of
the m-gon that is not also a k-gon vertex lies inside one fine circular arc.
Its two incident m-sides each cross the corresponding k-side exactly once.
Conversely every proper crossing is obtained this way, and distinct labels
give distinct points. There are `m - gcd m k` unshared vertices.

This proves step H2 of the catalog reduction. It makes no claim about triple
intersections of sides from three different polygons (step H1). Counts are of
complex points on open segments, not merely labeled pairs of crossing sides.
-/

namespace A399145ChordGeometry
open Real

noncomputable def circ (t : ℝ) : ℂ := ⟨cos t, sin t⟩

-- A signed affine coordinate for the chord joining angles a and b.
noncomputable def ell (a b : ℝ) (z : ℂ) : ℝ :=
  cos ((a+b)/2)*z.re + sin ((a+b)/2)*z.im - cos ((b-a)/2)

theorem ell_circle (a b t : ℝ) :
    ell a b (circ t) =
      -2* sin ((t-a)/2) * sin ((t-b)/2) := by
  change cos _ * cos t + sin _ * sin t - cos _ = _
  rw [mul_comm (cos _) (cos t),mul_comm (sin _) (sin t), ← Real.cos_sub, Real.cos_sub_cos]
  congr 2 <;> ring_nf

@[simp] theorem ell_left (a b : ℝ) : ell a b (circ a) = 0 := by
  rw [ell_circle]; simp
@[simp] theorem ell_right (a b : ℝ) : ell a b (circ b) = 0 := by
  rw [ell_circle]; simp

theorem ell_positive {a b t : ℝ} (hat : a < t) (htb : t < b) (hlen : b < a + 2*π) :
    0 < ell a b (circ t) := by
  rw [ell_circle]
  have hp := Real.sin_pos_of_pos_of_lt_pi (x := (t-a)/2) (by linarith) (by linarith)
  have hn := Real.sin_pos_of_pos_of_lt_pi (x := (b-t)/2) (by linarith) (by linarith)
  rw [show (t-b)/2 = -((b-t)/2) by ring, Real.sin_neg]
  nlinarith only [mul_pos hp hn]

theorem ell_negative {a b t : ℝ} (hab : a < b) (hbt : b < t) (hlen : t < a + 2*π) :
    ell a b (circ t) < 0 := by
  rw [ell_circle]
  have hp := Real.sin_pos_of_pos_of_lt_pi (x := (t-a)/2) (by linarith) (by linarith)
  have hq := Real.sin_pos_of_pos_of_lt_pi (x := (t-b)/2) (by linarith) (by linarith)
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hp) hq

theorem ell_interp (a b : ℝ) (x y : ℂ) (t : ℝ) :
    ell a b ((1-t) • x + t • y) = (1-t)*ell a b x + t*ell a b y := by
  simp only [ell, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem line_cut {a b : ℝ} {x y : ℂ} (hx : 0 < ell a b x) (hy : ell a b y < 0) :
    ∃! z : ℂ, z ∈ openSegment ℝ x y ∧ ell a b z = 0 := by
  let X := ell a b x
  let Y := ell a b y
  have hden : 0 < X-Y := by dsimp [X,Y]; linarith
  let t := X/(X-Y)
  have ht : 0 < t := div_pos hx hden
  have ht1 : t < 1 := (div_lt_one hden).2 (by dsimp [X,Y]; linarith)
  have htXY : t*(X-Y) = X := div_mul_cancel₀ _ hden.ne'
  have htline : (1-t)*X + t*Y = 0 := by nlinarith only [htXY]
  refine ⟨(1-t) • x + t • y, ?_, ?_⟩
  · refine ⟨?_, (ell_interp a b x y t).trans htline⟩
    rw [openSegment_eq_image]; exact ⟨t,⟨ht,ht1⟩,rfl⟩
  · rintro z ⟨hz,hzero⟩
    rw [openSegment_eq_image] at hz
    obtain ⟨r,_,rfl⟩ := hz
    rw [ell_interp] at hzero
    change (1-r)*X + r*Y = 0 at hzero
    have hr : r*(X-Y) = X := by nlinarith only [hzero]
    have eq : r = t := (mul_right_cancel₀ hden.ne') (hr.trans htXY.symm)
    rw [eq]

@[simp] theorem circ_period (a : ℝ) : circ (a+2*π) = circ a := by
  apply Complex.ext <;> simp [circ]

theorem segment_line {a b : ℝ} {p : ℂ}
    (h : p ∈ openSegment ℝ (circ a) (circ b)) : ell a b p = 0 := by
  rw [openSegment_eq_image] at h
  obtain ⟨r,_,rfl⟩ := h
  rw [ell_interp,ell_left,ell_right]; ring

-- Intersecting chord lines are independent: determinant = sin(mid2-mid1)>0.
theorem simultaneous_unique {a b c d : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hda : d < a+2*π)
    {p q : ℂ} (hp : ell a b p = 0) (hq : ell a b q = 0)
    (hp' : ell c d p = 0) (hq' : ell c d q = 0) : p=q := by
  let u := (a+b)/2; let v := (c+d)/2
  have hd : 0 < sin v * cos u - cos v * sin u := by
    rw [← Real.sin_sub]
    exact Real.sin_pos_of_pos_of_lt_pi (by dsimp [u,v]; linarith)
      (by dsimp [u,v]; linarith)
  have hf : cos u * (p.re-q.re) + sin u * (p.im-q.im) = 0 := by
    dsimp [ell] at hp hq; dsimp [u]; nlinarith only [hp,hq]
  have hg : cos v * (p.re-q.re) + sin v * (p.im-q.im) = 0 := by
    dsimp [ell] at hp' hq'; dsimp [v]; nlinarith only [hp',hq']
  have hx : (sin v*cos u-cos v*sin u)*(p.re-q.re) = 0 := by
    linear_combination (sin v)*hf - (sin u)*hg
  have hy : (sin v*cos u-cos v*sin u)*(p.im-q.im) = 0 := by
    linear_combination (cos u)*hg - (cos v)*hf
  exact Complex.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hd.ne'))
    (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hd.ne'))

theorem alternating_unique {a b c d : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hda : d < a+2*π) :
    ∃! p : ℂ, p ∈ openSegment ℝ (circ a) (circ b) ∧ p ∈ openSegment ℝ (circ c) (circ d) := by
  have hf1 := ell_positive hac hcb (lt_trans hbd hda)
  have hf2 := ell_negative (lt_trans hac hcb) hbd hda
  have hg1 := ell_positive hcb hbd (by linarith)
  have hg2' := ell_negative (lt_trans hcb hbd) hda (show a+2*π < c+2*π by linarith)
  rw [circ_period] at hg2'
  obtain ⟨p,⟨hpcd,hpf⟩,_⟩ := line_cut hf1 hf2
  obtain ⟨q,⟨hqba,hqg⟩,_⟩ := line_cut hg1 hg2'
  rw [openSegment_symm] at hqba
  have hpq := simultaneous_unique hac hcb hbd hda hpf (segment_line hqba) (segment_line hpcd) hqg
  subst q
  refine ⟨p, ⟨hqba,hpcd⟩, ?_⟩
  rintro r ⟨hrab,hrcd⟩
  exact simultaneous_unique hac hcb hbd hda (segment_line hrab) hpf
    (segment_line hrcd) (segment_line hpcd)
-- If both endpoints are outside/on the coarse chord and at least one is
-- strictly outside, none of their open side can lie on the coarse chord.
theorem no_cut {a b : ℝ} {x y : ℂ} (hx : ell a b x ≤ 0) (hy : ell a b y ≤ 0)
    (h : ell a b x < 0 ∨ ell a b y < 0) :
    Disjoint (openSegment ℝ (circ a) (circ b)) (openSegment ℝ x y) := by
  rw [Set.disjoint_left]
  intro p hp hq
  have he := segment_line hp
  rw [openSegment_eq_image] at hq
  obtain ⟨t,⟨ht,ht'⟩,rfl⟩ := hq
  rw [ell_interp] at he
  have ht₀ : 0 < 1-t := sub_pos.mpr ht'
  rcases h with h | h
  · linarith only [he,mul_neg_of_pos_of_neg ht₀ h,mul_nonpos_of_nonneg_of_nonpos ht.le hy]
  · linarith only [he,mul_nonpos_of_nonneg_of_nonpos ht₀.le hx,mul_neg_of_pos_of_neg ht h]

end A399145ChordGeometry
namespace A399145ChordGeometry
open Finset

-- We index the m coarse cyclic vertices by 1,...,m (the last represents angle 0).
-- The vertex at i/m is shared with the k-grid exactly when m divides i*k.
theorem shared_iff (m k t : ℕ) (hm : 0 < m) :
    m ∣ t*k ↔ m / m.gcd k ∣ t := by
  rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left m k) (Nat.gcd_pos_of_pos_left k hm)]
  rw [Nat.mul_comm (m.gcd k) t]
  exact (dvd_mul_gcd_iff_dvd_mul (k := m) (m := t) (n := k)).symm

theorem card_nonshared (m k : ℕ) (hm : 0 < m) :
    ((range m).filter fun i => ¬ m ∣ (i+1)*k).card = m - m.gcd k := by
  have hg := Nat.gcd_pos_of_pos_left k hm
  have hd := Nat.gcd_dvd_left m k
  have hg' : 0 < m / m.gcd k := Nat.div_pos (Nat.le_of_dvd hm hd) hg
  have hs := Nat.card_multiples m (m / m.gcd k)
  have e : m / (m / m.gcd k) = m.gcd k := by
    conv_lhs => lhs; rw [← Nat.div_mul_cancel hd]
    rw [Nat.mul_comm, Nat.mul_div_cancel _ hg']
  have hs' : ((range m).filter fun i => m ∣ (i+1)*k).card = m.gcd k := by
    simpa only [shared_iff m k _ hm, e] using hs
  have ht := (range m).card_filter_add_card_filter_not (fun i => m ∣ (i+1)*k)
  rw [card_range,hs'] at ht
  omega

-- The exact strict fine arc containing a nonshared coarse vertex.
theorem unique_fine_arc (m k i : ℕ) (hm : 0 < m) (hi : i ≤ m)
    (hn : ¬ m ∣ i*k) : ∃! j : ℕ, j < k ∧ j*m < i*k ∧ i*k < (j+1)*m := by
  have rem : 0 < i*k % m := Nat.pos_of_ne_zero (fun h => hn (Nat.dvd_of_mod_eq_zero h))
  have rlt := Nat.mod_lt (i*k) hm
  have decomp := Nat.mod_add_div (i*k) m
  have hdiv : i*k/m < k := by
    apply (Nat.div_lt_iff_lt_mul hm).2
    have hne : i ≠ m := fun h => hn (h ▸ dvd_mul_right m k)
    have hik : i < m := by omega
    have hk : 0 < k := by
      by_contra h
      have h0 : k = 0 := by omega
      exact hn (by simp [h0])
    simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right hik hk
  refine ⟨i*k/m, ⟨hdiv, ?_, ?_⟩, ?_⟩
  · rw [Nat.mul_comm (i*k/m) m]
    omega
  · rw [Nat.add_mul,one_mul,Nat.mul_comm (i*k/m) m]
    omega
  · rintro j ⟨_,lo,hi'⟩
    exact (Nat.div_eq_of_lt_le lo.le hi').symm

-- No fine open arc can contain two distinct coarse vertices.
theorem at_most_one (m k i i' j : ℕ) (hmk : m < k)
    (h1 : j*m < i*k) (h2 : i*k < (j+1)*m)
    (h3 : j*m < i'*k) (h4 : i'*k < (j+1)*m) : i = i' := by
  by_contra h
  rcases lt_or_gt_of_ne h with hl | hl
  · have hle : (i+1)*k ≤ i'*k := Nat.mul_le_mul_right _ hl
    simp only [Nat.add_mul,one_mul] at h2 h4 hle
    omega
  · have hle : (i'+1)*k ≤ i*k := Nat.mul_le_mul_right _ hl
    simp only [Nat.add_mul,one_mul] at h2 h4 hle
    omega
-- Both and only the two incident coarse edges have interleaving endpoints
-- with this fine edge. The full lifted ordering also works for i=1 and i=m-1.
theorem two_neighbors (m k i j : ℕ) (hmk : m < k) (hi : 0 < i)
    (h1 : j*m < i*k) (h2 : i*k < (j+1)*m) :
    (i-1)*k < j*m ∧ (j+1)*m < (i+1)*k := by
  have add : (i-1)*k + k = i*k := by
    rw [← Nat.succ_mul]; congr 1; omega
  simp only [Nat.add_mul,one_mul] at h2 ⊢
  omega

end A399145ChordGeometry

namespace A399145Pairwise
open OMA.S_oeis_a399145
open A399145ChordGeometry Real

noncomputable def angle (r i : ℕ) : ℝ := 2*π*((i:ℝ)/(r:ℝ))

theorem vertex_circ (r i : ℕ) : vertex 1 r i = circ (angle r i) := by
  simp only [vertex, root, one_mul, marker, show ¬(1:ℕ)=2 by decide, if_false]
  rw [← Complex.exp_nat_mul]
  have e : (i:ℂ) * (2 * (π:ℂ) * Complex.I / r) = ((angle r i : ℝ):ℂ) * Complex.I := by
    simp [angle,div_eq_mul_inv]; ring
  rw [e]
  exact Complex.ext (Complex.exp_ofReal_mul_I_re _) (Complex.exp_ofReal_mul_I_im _)

-- Linear endpoint convention: at the last edge use angle 2π rather than angle 0.
theorem side_lift (r i : ℕ) (hr : 0 < r) (hi : i < r) (p : ℂ) :
    side 1 r i p ↔ p ∈ openSegment ℝ (circ (angle r i)) (circ (angle r (i+1))) := by
  simp only [side,vertex_circ,nextV]
  split_ifs with h
  · rfl
  · have e : i+1=r := by omega
    rw [e]
    have nr : (r:ℝ)≠0 := by exact_mod_cast hr.ne'
    simp [angle,nr,circ,Real.cos_two_pi,Real.sin_two_pi]

theorem angle_lt_iff {m k i j : ℕ} (hm : 0 < m) (hk : 0 < k) :
    angle m i < angle k j ↔ i*k < j*m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  unfold angle
  rw [mul_lt_mul_iff_right₀ (show 0 < 2*π by positivity), div_lt_div_iff₀ hm' hk']
  exact_mod_cast Iff.rfl

end A399145Pairwise

namespace A399145Pairwise
open OMA.S_oeis_a399145
open A399145ChordGeometry Real

theorem angle_two_lt_turn (m n : ℕ) (hm : 3 ≤ m) :
    angle m (n+2)< angle m n + 2*π := by
  have hpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hs : (2:ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  unfold angle
  push_cast
  field_simp [hpos.ne']
  linarith

-- Each unshared inner grid index has *two distinct labeled coarse sides*.
-- For each side the following is an exact actual-catalog unique-point statement.
theorem both_incident_crossings {m k i j : ℕ} (hm : 3 ≤ m) (hmk : m < k)
    (hi : i < m) (hi0 : 0 < i) (hj : j < k) (lo : j*m < i*k) (hi' : i*k < (j+1)*m) :
    (∃! p : ℂ, side 1 m (i-1) p ∧ side 1 k j p) ∧
    (∃! p : ℂ, side 1 m i p ∧ side 1 k j p) := by
  have hm0 : 0 < m := by omega
  have hk0 : 0 < k := by omega
  have ed : i-1+1=i := by omega
  have ee : i-1+2=i+1 := by omega
  obtain ⟨hb,ht⟩ := two_neighbors m k i j hmk hi0 lo hi'
  have A := (angle_lt_iff hm0 hk0).mpr hb
  have B := (angle_lt_iff hk0 hm0).mpr lo
  have C := (angle_lt_iff hm0 hk0).mpr hi'
  have D := (angle_lt_iff hk0 hm0).mpr ht
  have E := angle_two_lt_turn m (i-1) hm
  rw [ee] at E
  constructor
  · simp only [side_lift m (i-1) hm0 (show i-1 < m by omega), side_lift k j hk0 hj, ed]
    exact alternating_unique A B C (lt_trans D E)
  · simp only [side_lift m i hm0 hi, side_lift k j hk0 hj]
    have qr := alternating_unique B C D (lt_trans E (show angle m (i-1) + 2*π < angle k j + 2*π by linarith))
    simpa only [and_comm] using qr

end A399145Pairwise

namespace A399145Pairwise
open OMA.S_oeis_a399145
open A399145ChordGeometry Real

theorem angle_mono {r i j : ℕ} (hr : 0 < r) (h : i < j) : angle r i < angle r j :=
  (angle_lt_iff hr hr).mpr (Nat.mul_lt_mul_of_pos_right h hr)

@[simp] theorem angle_zero (r : ℕ) : angle r 0=0 := by simp [angle]
theorem angle_last {r : ℕ} (hr : 0 < r) : angle r r=2*π := by
  have e : (r:ℝ)≠0 := by exact_mod_cast hr.ne'
  simp [angle,e]
theorem angle_nn (r i : ℕ) : 0 ≤ angle r i := by unfold angle; positivity

-- No point of a polygon lies on two of its distinct open sides.
theorem side_disjoint_of_lt {r i j : ℕ} (hr : 3 ≤ r) (hij : i < j) (hj : j < r) :
    Disjoint {p : ℂ | side 1 r i p} {p : ℂ | side 1 r j p} := by
  have rpos : 0 < r := by omega
  have hi : i < r := by omega
  simp only [side_lift r i rpos hi, side_lift r j rpos hj, Set.ofPred_mem_eq]
  have hab := angle_mono rpos (Nat.lt_succ_self i)
  have ht' := angle_mono rpos hj
  rw [angle_last rpos] at ht'
  have hbase := angle_nn r i
  have ht : angle r j < angle r i + 2*π := by linarith
  have casej : j=i+1 ∨ ell (angle r i) (angle r (i+1)) (circ (angle r j)) < 0 := by
    by_cases e : j=i+1
    · exact Or.inl e
    · exact Or.inr (ell_negative hab (angle_mono rpos (show i+1 < j by omega)) ht)
  have casej' : (i=0 ∧ j+1=r) ∨ ell (angle r i) (angle r (i+1)) (circ (angle r (j+1))) < 0 := by
    by_cases e : i=0 ∧ j+1=r
    · exact Or.inl e
    · apply Or.inr
      refine ell_negative hab (angle_mono rpos (show i+1 < j+1 by omega)) ?_
      by_cases hlast : j+1=r
      · have ii := angle_mono rpos (i := 0) (j := i) (by omega)
        rw [angle_zero] at ii
        rw [hlast,angle_last rpos]; linarith
      · have t := angle_mono rpos (show j+1 < r by omega)
        rw [angle_last rpos] at t; linarith
  rcases casej with t | t <;> rcases casej' with ⟨e,f⟩ | f
  · omega
  · subst j
    exact no_cut (by simp) f.le (Or.inr f)
  · subst i
    rw [f,angle_last rpos,angle_zero]
    have ez : circ (2*π) = circ 0 := by simpa using circ_period 0
    rw [ez]
    rw [angle_zero] at t
    exact no_cut t.le (by simp) (Or.inl t)
  · exact no_cut t.le f.le (Or.inl t)

end A399145Pairwise

namespace A399145Pairwise
open OMA.S_oeis_a399145
open A399145ChordGeometry Finset

abbrev Ix (m k : ℕ) := {i : ℕ // i ∈ (range m).filter fun x => ¬m ∣ (x+1)*k}

theorem ix_order {m k : ℕ} (i : Ix m k) :
    i.val+1 < m ∧ ¬m ∣ (i.val+1)*k := by
  obtain ⟨h,hn⟩ := mem_filter.mp i.property
  have hval := mem_range.mp h
  refine ⟨?_,hn⟩
  have hne : i.val+1≠m := by
    intro he
    apply hn
    rw [he]; exact dvd_mul_right m k
  omega

noncomputable def fineIx {m k : ℕ} (i : Ix m k) : ℕ := ((i.val+1)*k)/m

theorem fine_spec {m k : ℕ} (hm : 0 < m) (i : Ix m k) :
    fineIx i < k ∧ fineIx i * m < (i.val+1)*k ∧ (i.val+1)*k < (fineIx i+1)*m := by
  obtain ⟨a,b⟩ := ix_order i
  obtain ⟨j,hj,_⟩ := unique_fine_arc m k (i.val+1) hm a.le b
  have ej : fineIx i=j := Nat.div_eq_of_lt_le hj.2.1.le hj.2.2
  rwa [ej]

theorem fine_injective {m k : ℕ} (hm : 0 < m) (hmk : m < k) : Function.Injective (@fineIx m k) := by
  intro i i' e
  obtain ⟨_,lo,hi⟩ := fine_spec hm i
  obtain ⟨_,lo',hi'⟩ := fine_spec hm i'
  rw [←e] at lo' hi'
  have z := at_most_one m k (i.val+1) (i'.val+1) (fineIx i) hmk lo hi lo' hi'
  exact Subtype.ext (by omega)

def coarseIx {m k : ℕ} (i : Ix m k) (b : Bool) : ℕ := if b then i.val+1 else i.val

theorem sample {m k : ℕ} (hm : 3 ≤ m) (hmk : m < k) (i : Ix m k) (b : Bool) :
    ∃! p : ℂ, side 1 m (coarseIx i b) p ∧ side 1 k (fineIx i) p := by
  obtain ⟨j,lo,hi⟩ := fine_spec (show 0 < m by omega) i
  have c := both_incident_crossings hm hmk (ix_order i).1 (Nat.zero_lt_succ _) j lo hi
  cases b
  · simpa [coarseIx] using c.1
  · simpa [coarseIx] using c.2

theorem side_index_unique {r i j : ℕ} {p : ℂ} (hr : 3 ≤ r) (hi : i < r) (hj : j < r)
    (hpi : side 1 r i p) (hpj : side 1 r j p) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact ((Set.disjoint_left.mp (side_disjoint_of_lt hr h hj)) hpi hpj).elim
  · exact h
  · exact ((Set.disjoint_left.mp (side_disjoint_of_lt hr h hi)) hpj hpi).elim

noncomputable def crossingSample {m k : ℕ} (hm : 3 ≤ m) (hmk : m < k) (v : Ix m k × Bool) : ℂ :=
  (sample hm hmk v.1 v.2).exists.choose

theorem crossingSample_inj {m k : ℕ} (hm : 3 ≤ m) (hmk : m < k) :
    Function.Injective (crossingSample hm hmk) := by
  rintro ⟨i,b⟩ ⟨i',b'⟩ e
  have u := (sample hm hmk i b).exists.choose_spec
  have v := (sample hm hmk i' b').exists.choose_spec
  change (sample hm hmk i b).exists.choose = (sample hm hmk i' b').exists.choose at e
  rw [←e] at v
  have hm0 : 0 < m := by omega
  have f := side_index_unique (r := k) (by omega) (fine_spec hm0 i).1 (fine_spec hm0 i').1 u.2 v.2
  have ie := fine_injective hm0 hmk f
  subst i'
  have ci : ∀ bb, coarseIx i bb < m := by
    intro bb; have h := (ix_order i).1; cases bb <;> simp [coarseIx] <;> omega
  have c := side_index_unique hm (ci b) (ci b') u.1 v.1
  cases b <;> cases b' <;> simp_all [coarseIx]

end A399145Pairwise

namespace A399145Pairwise
open OMA.S_oeis_a399145
open A399145ChordGeometry Finset
abbrev crosses (m k : ℕ) : Set ℂ := {p | ∃ i j, i < m ∧ j < k ∧ side 1 m i p ∧ side 1 k j p}

theorem sample_mem {m k : ℕ} (hm : 3 ≤ m) (hmk : m < k) (v : Ix m k × Bool) :
    crossingSample hm hmk v ∈ crosses m k := by
  obtain ⟨i,b⟩ := v
  obtain ⟨u,v⟩ := (sample hm hmk i b).exists.choose_spec
  refine ⟨coarseIx i b, fineIx i, ?_,(fine_spec (show 0 < m by omega) i).1,u,v⟩
  have h := (ix_order i).1
  cases b <;> simp [coarseIx] <;> omega

end A399145Pairwise
namespace A399145ChordGeometry
open Real
theorem ell_cosine (a b t : ℝ) : ell a b (circ t) =
    cos (t-(a+b)/2)-cos ((b-a)/2) := by
  unfold ell circ
  rw [Real.cos_sub]; ring

-- A longer coarse chord cannot lie on the fine chord line, regardless of rotation.
theorem sum_strict_neg {a b c d : ℝ} (hab : a < b) (hdiff : b-a < d-c)
    (hwidth : d-c ≤ π) : ell a b (circ c) + ell a b (circ d) < 0 := by
  have hw := Real.cos_lt_cos_of_nonneg_of_le_pi (x := (b-a)/2) (y := (d-c)/2)
    (by linarith) (by linarith [Real.pi_pos]) (by linarith)
  have hh : 0 ≤ cos ((c-d)/2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith,by linarith [Real.pi_pos]⟩
  have e : cos ((c-d)/2)=cos ((d-c)/2) := by rw [show (c-d)/2 = -((d-c)/2) by ring,Real.cos_neg]
  rw [ell_cosine,ell_cosine]
  let X := c-(a+b)/2
  let Y := d-(a+b)/2
  have hsum := Real.cos_add_cos X Y
  have harg : (X-Y)/2=(c-d)/2 := by dsimp [X,Y]; ring
  rw [harg] at hsum
  have upper := mul_le_mul_of_nonneg_right (Real.cos_le_one ((X+Y)/2)) hh
  change cos X-cos ((b-a)/2)+(cos Y-cos ((b-a)/2)) < 0
  rw [←e] at hw
  nlinarith only [hsum,upper,hw]
end A399145ChordGeometry
namespace A399145ChordGeometry
open Real
theorem interior_of_positive {a b t : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2*π)
    (ht : 0 ≤ t) (ht' : t ≤ 2*π) (h : 0 < ell a b (circ t)) : a < t ∧ t < b := by
  constructor
  · by_contra! q
    rcases eq_or_lt_of_le q with e|e
    · subst t; simp at h
    · have p : b ≤ t+2*π := by linarith
      rcases eq_or_lt_of_le p with v|v
      · rw [←circ_period t,←v,ell_right] at h; linarith
      · have w := ell_negative hab v (show t+2*π < a+2*π by linarith)
        rw [circ_period] at w; linarith
  · by_contra! q
    rcases eq_or_lt_of_le q with e|e
    · subst t; simp at h
    · have p : t ≤ a+2*π := by linarith
      rcases eq_or_lt_of_le p with v|v
      · rw [v,circ_period,ell_left] at h; linarith
      · linarith only [h,ell_negative hab e v]

theorem positive_endpoint_of_cross {a b c d : ℝ}
    (hab : a < b) (hdiff : b-a < d-c) (hwidth : d-c ≤ π) {p : ℂ}
    (hf : p ∈ openSegment ℝ (circ a) (circ b)) (hc : p ∈ openSegment ℝ (circ c) (circ d)) :
    0 < ell a b (circ c) ∨ 0 < ell a b (circ d) := by
  by_contra! hh
  have hs := sum_strict_neg hab hdiff hwidth
  have hx : ell a b (circ c) < 0 ∨ ell a b (circ d) < 0 := by by_contra! e; linarith
  exact Set.disjoint_left.mp (no_cut hh.1 hh.2 hx) hf hc
end A399145ChordGeometry

namespace A399145Pairwise
open OMA.S_oeis_a399145
open A399145ChordGeometry Finset Real

theorem step_width (r i : ℕ) :
    angle r (i+1) - angle r i = 2*π/(r:ℝ) := by
  unfold angle
  push_cast
  ring

theorem angle_le_turn {r i : ℕ} (hr : 0 < r) (hi : i ≤ r) : angle r i ≤ 2*π := by
  rcases hi.eq_or_lt with e|h
  · subst i; exact (angle_last hr).le
  · simpa only [angle_last hr] using (angle_mono hr h).le

-- A fine side that meets a coarse side has one of that coarse side's endpoints
-- strictly inside its arc. Endpoints shared by the two polygons do not count.
theorem coarse_endpoint_inside {m k l j : ℕ} (hm : 3 ≤ m) (hmk : m < k) (hl : l < m) (hj : j < k)
    {p : ℂ} (hc : side 1 m l p) (hf : side 1 k j p) :
    ∃ n, (n=l ∨ n=l+1) ∧ j*m < n*k ∧ n*k < (j+1)*m := by
  have m0 : 0 < m := by omega
  have k0 : 0 < k := by omega
  have mr : (0:ℝ) < m := by exact_mod_cast m0
  have kr : (0:ℝ) < k := by exact_mod_cast k0
  have mrk : (m:ℝ) < k := by exact_mod_cast hmk
  have m2 : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have narrow : angle k (j+1)-angle k j < angle m (l+1)-angle m l := by
    rw [step_width,step_width]
    apply (div_lt_div_iff₀ kr mr).mpr
    exact mul_lt_mul_of_pos_left mrk (by positivity)
  have small : angle m (l+1)-angle m l ≤ π := by
    rw [step_width,div_le_iff₀ mr]
    nlinarith only [mul_le_mul_of_nonneg_left m2 Real.pi_pos.le]
  have inc := angle_mono k0 (Nat.lt_succ_self j)
  have K := (side_lift k j k0 hj p).mp hf
  have M := (side_lift m l m0 hl p).mp hc
  have inside : ∀ n, n ≤ m →
      0 < ell (angle k j) (angle k (j+1)) (circ (angle m n)) →
      j*m < n*k ∧ n*k < (j+1)*m := by
    intro n hn h
    have e := interior_of_positive (angle_nn k j) inc (angle_le_turn k0 (by omega))
      (angle_nn m n) (angle_le_turn m0 hn) h
    exact ⟨(angle_lt_iff k0 m0).mp e.1,(angle_lt_iff m0 k0).mp e.2⟩
  rcases positive_endpoint_of_cross inc narrow small K M with h|h
  · exact ⟨l,Or.inl rfl, inside _ hl.le h⟩
  · exact ⟨l+1,Or.inr rfl, inside _ (by omega) h⟩

theorem range_sample {m k : ℕ} (hm : 3 ≤ m) (hmk : m < k) :
    Set.range (crossingSample hm hmk) = crosses m k := by
  ext p
  constructor
  · rintro ⟨v,rfl⟩; exact sample_mem hm hmk v
  · rintro ⟨l,j,hl,hj,hpc,hpf⟩
    obtain ⟨n,e,lo,hi⟩ := coarse_endpoint_inside hm hmk hl hj hpc hpf
    have npos : 0 < n := by
      by_contra! h
      have z : n=0 := by omega
      simp [z] at lo
    have nle : n ≤ m := by omega
    have hn : ¬m ∣ n*k := by
      rintro ⟨u,hu⟩
      have hju : j < u := by
        by_contra! h
        have v := Nat.mul_le_mul_right m h
        rw [hu, Nat.mul_comm m u] at lo
        omega
      have huj : u < j+1 := by
        by_contra! h
        have v := Nat.mul_le_mul_right m h
        rw [hu, Nat.mul_comm m u] at hi
        omega
      omega
    have succ : n-1+1=n := by omega
    let i : Ix m k := ⟨n-1, mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [succ]⟩⟩
    have ix : i.val=n-1 := rfl
    have plus : i.val+1=n := by omega
    have fj : fineIx i=j := by
      change (i.val+1)*k/m=j
      rw [plus]
      exact Nat.div_eq_of_lt_le lo.le hi
    obtain ⟨b,bi⟩ : ∃ b : Bool, coarseIx i b=l := by
      rcases e with e|e
      · exact ⟨true,by simp [coarseIx,plus,e]⟩
      · exact ⟨false,by simp [coarseIx,ix,e]⟩
    refine ⟨(i,b),?_⟩
    exact (sample hm hmk i b).unique (sample hm hmk i b).exists.choose_spec
      (by rw [bi,fj]; exact ⟨hpc,hpf⟩)

theorem count_all {m k : ℕ} (hm : 3 ≤ m) (hmk : m < k) :
    (crosses m k).Finite ∧ (crosses m k).ncard = 2*(m-m.gcd k) := by
  classical
  rw [←range_sample hm hmk]
  refine ⟨Set.finite_range _, ?_⟩
  have eqv := Equiv.ofInjective (crossingSample hm hmk) (crossingSample_inj hm hmk)
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr eqv]
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_bool]
  simp only [Ix,Fintype.card_coe]
  rw [card_nonshared m k (by omega),Nat.mul_comm]

end A399145Pairwise

theorem OMA.solution : OMA.R_oeis_a399145_R1.H2 := by
  intro m k hm hmk
  exact A399145Pairwise.count_all hm hmk

