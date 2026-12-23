import FormalConjectures.ErdosProblems.«827»
import Mathlib

/-!
Credit: @oskarfreye

A shortest chord ab separates the other 35 points into two open half-planes.
On the side with at least 18, all circumradii through ab are different. The
direction of (z-a)(z-b) detects when triangles axy and bxy have equal radii.

One direction class contains five points, or every class on the chosen side
has size at most four. In the latter case the graph of four-point sets with
distinct circumradii has at least 90 edges on 18 vertices. Mantel's theorem
then gives three such four-point sets on the same five vertices.

The signed circumcentre identities are adapted from @ordinarybob, PR 188912.
The fixed-chord radius lemmas are due to @Genbox and @ivillar, PRs 1550 and 4882.
The geometric statement is Theorem 1.2 of Martínez and Roldán-Pensado,
https://arxiv.org/abs/1402.6276.
-/

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R4
open Erdos827 EuclideanGeometry Finset
open scoped Classical

private theorem two_distances {a b c d e : ℝ²} {r s : ℝ}
    (hab : a ≠ b) (hcd : c ≠ d)
    (ha : dist c a = r) (hb : dist d a = r) (he : dist e a = r)
    (ha' : dist c b = s) (hb' : dist d b = s) (he' : dist e b = s) :
    e = c ∨ e = d :=
  eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hab hcd ha hb he ha' hb' he'

private theorem radius_unique_at_insert {E : Finset ℝ²} (hE : E.card = 2)
    {x : ℝ²} (hx : x ∉ E) {r s : ℝ}
    (h₁ : OnCircleOfRadius (insert x E) r) (h₂ : OnCircleOfRadius (insert x E) s) :
    r = s := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hE
  obtain ⟨c, hc⟩ := h₁
  obtain ⟨d, hd⟩ := h₂
  have hax : a ∈ (insert x {a, b} : Finset ℝ²) := by simp
  have hbx : b ∈ (insert x {a, b} : Finset ℝ²) := by simp
  have hxx : x ∈ (insert x {a, b} : Finset ℝ²) := by simp
  by_cases he : c = d
  · exact (hc x hxx).symm.trans (he ▸ hd x hxx)
  · exact False.elim (hx (by
      rcases two_distances he hab (hc a hax) (hc b hbx) (hc x hxx)
        (hd a hax) (hd b hbx) (hd x hxx) with h | h <;> simp [h]))

private theorem three_insert_impossible {X E : Finset ℝ²}
    (hX : NoFourConcyclic (X : Set ℝ²)) (hEX : E ⊆ X) (hE : E.card = 2)
    {x y z : ℝ²} (hxX : x ∈ X) (hyX : y ∈ X) (hzX : z ∈ X)
    (hx : x ∉ E) (hy : y ∉ E) (hz : z ∉ E)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {r : ℝ}
    (h₁ : OnCircleOfRadius (insert x E) r) (h₂ : OnCircleOfRadius (insert y E) r)
    (h₃ : OnCircleOfRadius (insert z E) r) : False := by
  classical
  have centers_ne {u v c : ℝ²} (huX : u ∈ X) (hvX : v ∈ X)
      (hu : u ∉ E) (hv : v ∉ E) (huv : u ≠ v)
      (huc : ∀ w ∈ insert u E, dist w c = r)
      (hvc : ∀ w ∈ insert v E, dist w c = r) : False := by
    apply hX (↑(insert u (insert v E)) : Set ℝ²)
    · intro w hw
      obtain rfl | hw := Finset.mem_insert.mp (Finset.mem_coe.mp hw)
      · exact huX
      · obtain rfl | hw := Finset.mem_insert.mp hw
        · exact hvX
        · exact hEX hw
    · rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp [huv, hu]),
        Finset.card_insert_of_notMem hv, hE]
    · refine ⟨c, r, ?_⟩
      intro w hw
      obtain rfl | hw := Finset.mem_insert.mp (Finset.mem_coe.mp hw)
      · exact huc _ (Finset.mem_insert_self ..)
      · exact hvc w hw
  obtain ⟨c, hc⟩ := h₁
  obtain ⟨d, hd⟩ := h₂
  obtain ⟨e, he⟩ := h₃
  have hcd : c ≠ d := fun hh => centers_ne hxX hyX hx hy hxy hc (hh ▸ hd)
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hE
  have ha (w : ℝ²) : a ∈ (insert w {a, b} : Finset ℝ²) := by simp
  have hb (w : ℝ²) : b ∈ (insert w {a, b} : Finset ℝ²) := by simp
  obtain h | h := two_distances hab hcd
    ((dist_comm _ _).trans (hc a (ha x))) ((dist_comm _ _).trans (hd a (ha y)))
    ((dist_comm _ _).trans (he a (ha z))) ((dist_comm _ _).trans (hc b (hb x)))
    ((dist_comm _ _).trans (hd b (hb y))) ((dist_comm _ _).trans (he b (hb z)))
  · exact centers_ne hxX hzX hx hz hxz hc (h ▸ he)
  · exact centers_ne hyX hzX hy hz hyz hd (h ▸ he)

private theorem radius_unique {T : Finset ℝ²} (hT : T.card = 3) {r s : ℝ}
    (hr : OnCircleOfRadius T r) (hs : OnCircleOfRadius T s) : r = s := by
  classical
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have hE : (T.erase p).card = 2 := by
    have := Finset.card_erase_add_one hp
    omega
  exact radius_unique_at_insert hE (notMem_erase p T)
    (by simpa [insert_erase hp] using hr) (by simpa [insert_erase hp] using hs)

private theorem exists_radius {X : Finset ℝ²} (hX : NonTrilinear (X : Set ℝ²)) {T : Finset ℝ²}
    (hT : T ⊆ X) (h3 : T.card = 3) : ∃ r, OnCircleOfRadius T r := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h3
  have hcol : ¬ Collinear ℝ ({a, b, c} : Set ℝ²) :=
    hX (hT (by simp)) (hT (by simp)) (hT (by simp)) hab hbc hac
  have hind : AffineIndependent ℝ ![a, b, c] := affineIndependent_iff_not_collinear_set.mpr hcol
  obtain ⟨cs, ⟨_, hcs⟩, _⟩ := hind.existsUnique_dist_eq
  refine ⟨cs.radius, cs.center, fun p hp => ?_⟩
  have hp' : p ∈ Set.range ![a, b, c] := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  exact EuclideanGeometry.mem_sphere.mp (hcs hp')


/-- Distinct equal-radius centers through one chord are antipodal about the
midpoint of that chord. This includes the diameter case. -/
theorem centers_sum {a b u v : ℝ²} {r : ℝ} (hab : a ≠ b) (huv : u ≠ v)
    (hua : dist u a = r) (hva : dist v a = r) (hub : dist u b = r) (hvb : dist v b = r) :
    u + v = a + b := by
  let w := a+b-u
  have hwa : dist w a = r := by
    rw [← hub,dist_eq_norm,dist_eq_norm,← norm_neg (u-b)]
    congr 1
    dsimp [w]
    abel
  have hwb : dist w b = r := by
    rw [← hua,dist_eq_norm,dist_eq_norm,← norm_neg (u-a)]
    congr 1
    dsimp [w]
    abel
  rcases eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hab huv hua hva hwa hub hvb hwb with e | e
  · have he : a+b = u+u := sub_eq_iff_eq_add.mp e
    have hm : midpoint ℝ a b = u := by
      rw [midpoint_eq_smul_add,he,←two_smul ℝ u,smul_smul,invOf_mul_self,one_smul]
    have h1 := dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq u a b
    have h2 := dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq v a b
    rw [hm,dist_self,hua,hub] at h1
    rw [hm,hva,hvb] at h2
    have hvu : dist v u = 0 := by nlinarith [sq_nonneg (dist v u)]
    exact (huv (dist_eq_zero.mp hvu).symm).elim
  · exact (add_comm u v).trans (sub_eq_iff_eq_add.mp e).symm

/-- Twice the oriented triangle area in coordinates. -/
private def area (a b x : ℝ²) : ℝ :=
  (b 0-a 0)*(x 1-a 1) - (b 1-a 1)*(x 0-a 0)

/-- The power of x with respect to the circle whose diameter is ab. -/
private def chordPower (a b x : ℝ²) : ℝ :=
  (x 0-a 0)*(x 0-b 0) + (x 1-a 1)*(x 1-b 1)

private theorem square_dist (x y : ℝ²) :
    dist x y ^ 2 = (x 0-y 0)^2 + (x 1-y 1)^2 := by
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  rfl

/-- Signed bisector offset of a circumcenter, without division or square roots. -/
theorem center_offset {a b x z : ℝ²} {r : ℝ} (ha : dist a z=r)
    (hb : dist b z=r) (hx : dist x z=r) :
    (2*z 0-a 0-b 0)*area a b x = -(b 1-a 1)*chordPower a b x ∧
    (2*z 1-a 1-b 1)*area a b x = (b 0-a 0)*chordPower a b x := by
  have h1 := congrArg (fun q : ℝ => q^2) (ha.trans hb.symm)
  have h2 := congrArg (fun q : ℝ => q^2) (ha.trans hx.symm)
  change dist a z ^ 2 = dist b z ^ 2 at h1
  change dist a z ^ 2 = dist x z ^ 2 at h2
  rw [square_dist,square_dist] at h1 h2
  have base : (b 0-a 0)*(2*z 0-a 0-b 0)+(b 1-a 1)*(2*z 1-a 1-b 1)=0 := by
    nlinarith only [h1]
  have point : (x 0-a 0)*(2*z 0-a 0-b 0)+(x 1-a 1)*(2*z 1-a 1-b 1)=chordPower a b x := by
    unfold chordPower
    nlinarith only [h2]
  unfold area
  constructor
  · linear_combination (x 1-a 1)*base - (b 1-a 1)*point
  · linear_combination (b 0-a 0)*point - (x 0-a 0)*base

/-- For two noncollinear triangles on a common chord with different
centers, equal radii are exactly the vanishing of this signed polynomial. -/
theorem equal_radius_chord_iff {a b x y u v : ℝ²} {r s : ℝ} (hab : a ≠ b)
    (huv : u ≠ v) (hX : area a b x ≠ 0) (hY : area a b y ≠ 0)
    (ha : dist a u=r) (hb : dist b u=r) (hx : dist x u=r)
    (ha' : dist a v=s) (hb' : dist b v=s) (hy : dist y v=s) :
    r=s ↔ chordPower a b x*area a b y + chordPower a b y*area a b x=0 := by
  obtain ⟨x0,x1⟩ := center_offset ha hb hx
  obtain ⟨y0,y1⟩ := center_offset ha' hb' hy
  let P := chordPower a b x*area a b y + chordPower a b y*area a b x
  let D := area a b x*area a b y
  have d0 : (2*(u 0+v 0-a 0-b 0))*D=-(b 1-a 1)*P := by
    dsimp [D,P]
    linear_combination (area a b y)*x0 + (area a b x)*y0
  have d1 : (2*(u 1+v 1-a 1-b 1))*D=(b 0-a 0)*P := by
    dsimp [D,P]
    linear_combination (area a b y)*x1 + (area a b x)*y1
  change r=s ↔ P=0
  constructor
  · rintro rfl
    have eq := centers_sum hab huv ((dist_comm ..).trans ha) ((dist_comm ..).trans ha')
      ((dist_comm ..).trans hb) ((dist_comm ..).trans hb')
    have e0 := congrArg (fun w : ℝ² => w 0) eq
    have e1 := congrArg (fun w : ℝ² => w 1) eq
    change u 0+v 0=a 0+b 0 at e0
    change u 1+v 1=a 1+b 1 at e1
    have u0 : u 0+v 0-a 0-b 0=0 := by linarith
    have u1 : u 1+v 1-a 1-b 1=0 := by linarith
    rw [u0,mul_zero,zero_mul] at d0
    rw [u1,mul_zero,zero_mul] at d1
    by_contra hp
    have b0 := (mul_eq_zero.mp d1.symm).resolve_right hp
    have b1 := (mul_eq_zero.mp d0.symm).resolve_right hp
    apply hab
    ext i
    fin_cases i <;> dsimp <;> linarith
  · intro hp
    have hn : D ≠ 0 := mul_ne_zero hX hY
    rw [hp,mul_zero] at d0 d1
    have e0 := (mul_eq_zero.mp d0).resolve_right hn
    have e1 := (mul_eq_zero.mp d1).resolve_right hn
    have eq : a-u = -(b-v) := by
      ext i
      fin_cases i
      · change a 0-u 0 = -(b 0-v 0)
        linarith only [e0]
      · change a 1-u 1 = -(b 1-v 1)
        linarith only [e1]
    rw [←ha,←hb',dist_eq_norm,dist_eq_norm,eq,norm_neg]

/-- Noncollinearity makes the signed area denominator nonzero. -/
theorem area_ne_zero {a b x : ℝ²} (hab : a ≠ b) (hn : ¬Collinear ℝ ({a,b,x}:Set ℝ²)) :
    area a b x ≠ 0 := by
  intro hz
  apply hn
  have hax : a ∈ ({a,b,x}:Set ℝ²) := by simp
  apply (collinear_iff_of_mem (k := ℝ) hax).mpr
  refine ⟨b-a,?_⟩
  intro p hp
  rcases (show p=a ∨ p=b ∨ p=x by simpa using hp) with hpa|hpb|hpx
  · subst p; exact ⟨0,by simp⟩
  · subst p; exact ⟨1,by simp⟩
  · subst p
    unfold area at hz
    by_cases h : b 0-a 0 = 0
    · have h' : b 1-a 1 ≠ 0 := by
        intro h1
        apply hab
        ext i
        fin_cases i <;> dsimp <;> linarith
      refine ⟨(x 1-a 1)/(b 1-a 1),?_⟩
      ext i
      fin_cases i
      · change x 0 = (x 1-a 1)/(b 1-a 1)*(b 0-a 0) + a 0
        field_simp [h']
        nlinarith only [hz,h]
      · change x 1 = (x 1-a 1)/(b 1-a 1)*(b 1-a 1) + a 1
        field_simp [h']
        nlinarith only [hz,h]
    · refine ⟨(x 0-a 0)/(b 0-a 0),?_⟩
      ext i
      fin_cases i
      · change x 0 = (x 0-a 0)/(b 0-a 0)*(b 0-a 0) + a 0
        field_simp [h]
        nlinarith only [hz]
      · change x 1 = (x 0-a 0)/(b 0-a 0)*(b 1-a 1) + a 1
        field_simp [h]
        nlinarith only [hz]

/-- A point whose distances to the endpoints are both at least the chord length
has positive power with respect to the circle on that chord as diameter. -/
private theorem power_pos {a b x : ℝ²} (hab : a ≠ b)
    (hx : dist a b ≤ dist x a) (hy : dist a b ≤ dist x b) : 0 < chordPower a b x := by
  have hp := dist_pos.mpr hab
  have h₁ := sq_le_sq' (show -(dist x a) ≤ dist a b by linarith [show 0 ≤ dist x a from dist_nonneg]) hx
  have h₂ := sq_le_sq' (show -(dist x b) ≤ dist a b by linarith [show 0 ≤ dist x b from dist_nonneg]) hy
  have identity : 2 * chordPower a b x = dist x a ^ 2 + dist x b ^ 2 - dist a b ^ 2 := by
    rw [square_dist, square_dist, square_dist]; unfold chordPower; ring
  nlinarith only [identity, h₁, h₂, sq_pos_of_pos hp]

private theorem centers_differ {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {a b x y u v : ℝ²} {r : ℝ} (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ X) (hy : y ∈ X)
    (hab : a ≠ b) (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y) (hxy : x ≠ y)
    (h₁ : ∀ t ∈ ({a,b,x} : Finset ℝ²), dist t u = r)
    (h₂ : ∀ t ∈ ({a,b,y} : Finset ℝ²), dist t v = r) : u ≠ v := by
  rintro rfl
  apply gp.2 (({a,b,x,y} : Finset ℝ²) : Set ℝ²)
  · exact Finset.coe_subset.mpr (by simp [Finset.insert_subset_iff, ha, hb, hx, hy])
  · rw [Set.ncard_coe_finset]; simp [hab,hax,hay,hbx,hby,hxy]
  · refine ⟨u, r, ?_⟩
    intro z hz
    rcases (show z=a ∨ z=b ∨ z=x ∨ z=y by simpa using hz) with rfl | rfl | rfl | rfl
    · exact h₁ _ (by simp)
    · exact h₁ _ (by simp)
    · exact h₁ _ (by simp)
    · exact h₂ _ (by simp)

private theorem separate_base {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {a b x y : ℝ²} (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ X) (hy : y ∈ X)
    (hab : a ≠ b) (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y) (hxy : x ≠ y)
    (px : 0 < chordPower a b x) (py : 0 < chordPower a b y)
    (ss : (0 < area a b x ∧ 0 < area a b y) ∨ (area a b x < 0 ∧ area a b y < 0))
    {r : ℝ} (h₁ : OnCircleOfRadius {a,b,x} r) (h₂ : OnCircleOfRadius {a,b,y} r) : False := by
  obtain ⟨u, hu⟩ := h₁
  obtain ⟨v, hv⟩ := h₂
  have uv := centers_differ gp ha hb hx hy hab hax hay hbx hby hxy hu hv
  have law := equal_radius_chord_iff hab uv
    (show area a b x ≠ 0 by rcases ss with h|h <;> linarith [h.1])
    (show area a b y ≠ 0 by rcases ss with h|h <;> linarith [h.2])
    (hu a (by simp)) (hu b (by simp)) (hu x (by simp))
    (hv a (by simp)) (hv b (by simp)) (hv y (by simp))
  have eq := law.mp rfl
  rcases ss with ⟨sx,sy⟩ | ⟨sx,sy⟩
  · linarith only [eq, mul_pos px sy, mul_pos py sx]
  · linarith only [eq, mul_neg_of_pos_of_neg px sy, mul_neg_of_pos_of_neg py sx]

private def Closest (X : Finset ℝ²) (a b : ℝ²) : Prop :=
  a ∈ X ∧ b ∈ X ∧ a ≠ b ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist a b ≤ dist x y

private theorem exists_closest {X : Finset ℝ²} (size : 1 < X.card) :
    ∃ a b, Closest X a b := by
  classical
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp size
  let pairs := (X ×ˢ X).filter (fun p => p.1 ≠ p.2)
  have seed : (a,b) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,hab⟩
  obtain ⟨⟨u,v⟩, hm, hmin⟩ := pairs.exists_min_image (fun p => dist p.1 p.2) ⟨_,seed⟩
  obtain ⟨huv, hne⟩ := Finset.mem_filter.mp hm
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
  exact ⟨u,v,hu,hv,hne, fun x hx y hy hxy => hmin (x,y) (Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hxy⟩)⟩

/-- Conditions guaranteed for the eighteen vertices selected on one side of a closest pair. -/
private structure Anchor (X : Finset ℝ²) (a b : ℝ²) (S : Finset ℝ²) : Prop where
  closest : Closest X a b
  sub : S ⊆ X
  avoids : ∀ x ∈ S, a ≠ x ∧ b ≠ x
  card : S.card = 18
  side : (∀ x ∈ S, 0 < area a b x) ∨ (∀ x ∈ S, area a b x < 0)
  baseRadii : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ r,
    OnCircleOfRadius {a,b,x} r → ¬ OnCircleOfRadius {a,b,y} r

theorem exists_anchor (X : Finset ℝ²) (size : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²)) :
    ∃ a b S, Anchor X a b S := by
  classical
  obtain ⟨a,b,closest⟩ := exists_closest (X := X) (by omega)
  obtain ⟨ha,hb,hab,hmin⟩ := closest
  let rest := (X.erase a).erase b
  have memR (x : ℝ²) : x ∈ rest ↔ x ≠ b ∧ x ≠ a ∧ x ∈ X := by simp [rest]
  have count : rest.card = 35 := by
    simp [rest, Finset.card_erase_of_mem, ha, hb, hab.symm, size]
  have nz (x : ℝ²) (hx : x ∈ rest) : area a b x ≠ 0 := by
    obtain ⟨hxb,hxa,hX⟩ := (memR x).mp hx
    exact area_ne_zero hab (gp.1 ha hb hX hab hxb.symm hxa.symm)
  obtain ⟨S, hsub, hc, side⟩ : ∃ S ⊆ rest, S.card = 18 ∧
      ((∀ x ∈ S, 0 < area a b x) ∨ (∀ x ∈ S, area a b x < 0)) := by
    let pos := fun x => 0 < area a b x
    have parts := Finset.card_filter_add_card_filter_not (s := rest) pos
    by_cases large : 18 ≤ (rest.filter pos).card
    · obtain ⟨S,hs,hc⟩ := Finset.exists_subset_card_eq large
      exact ⟨S, (fun _ hx => (Finset.mem_filter.mp (hs hx)).1), hc,
        Or.inl (fun _ hx => (Finset.mem_filter.mp (hs hx)).2)⟩
    · have hmany : 18 ≤ (rest.filter (fun x => ¬ pos x)).card := by omega
      obtain ⟨S,hs,hc⟩ := Finset.exists_subset_card_eq hmany
      refine ⟨S, (fun _ hx => (Finset.mem_filter.mp (hs hx)).1), hc, Or.inr ?_⟩
      intro x hx
      obtain ⟨mem,hn⟩ := Finset.mem_filter.mp (hs hx)
      exact lt_of_le_of_ne (le_of_not_gt hn) (nz x mem)
  have inRest {x} (hx : x ∈ S) := (memR x).mp (hsub hx)
  refine ⟨a,b,S,⟨⟨ha,hb,hab,hmin⟩,fun _ hx => (inRest hx).2.2,
    fun _ hx => ⟨(inRest hx).2.1.symm,(inRest hx).1.symm⟩,hc,side,?_⟩⟩
  intro x hx y hy hxy r hr hs
  obtain ⟨hxb,hxa,hxX⟩ := inRest hx
  obtain ⟨hyb,hya,hyX⟩ := inRest hy
  apply separate_base gp ha hb hxX hyX hab hxa.symm hya.symm hxb.symm hyb.symm hxy
    (power_pos hab (hmin x hxX a ha hxa) (hmin x hxX b hb hxb))
    (power_pos hab (hmin y hyX a ha hya) (hmin y hyX b hb hyb)) _ hr hs
  rcases side with h | h
  · exact Or.inl ⟨h _ hx,h _ hy⟩
  · exact Or.inr ⟨h _ hx,h _ hy⟩
/-- Real and imaginary parts of the complex quadratic (z-a)(z-b). Its inverse
image of a line through zero is a rectangular conic through a and b. -/
private def realPart (a b z : ℝ²) : ℝ :=
  (z 0 - a 0) * (z 0 - b 0) - (z 1 - a 1) * (z 1 - b 1)

private def imagPart (a b z : ℝ²) : ℝ :=
  (z 0 - a 0) * (z 1 - b 1) + (z 1 - a 1) * (z 0 - b 0)

/-- Unoriented direction, including the vertical line. -/
private noncomputable def direction (a b z : ℝ²) : Option ℝ :=
  if realPart a b z = 0 then none else some (imagPart a b z / realPart a b z)

private theorem imag_ne {a b z : ℝ²} (ha : z ≠ a) (hb : z ≠ b)
    (hr : realPart a b z = 0) : imagPart a b z ≠ 0 := by
  intro hi
  have identity : realPart a b z ^ 2 + imagPart a b z ^ 2 = dist z a ^ 2 * dist z b ^ 2 := by
    rw [square_dist, square_dist]; unfold realPart imagPart; ring
  rw [hr,hi] at identity
  have h := mul_pos (sq_pos_of_pos (dist_pos.mpr ha)) (sq_pos_of_pos (dist_pos.mpr hb))
  linarith

private theorem direction_eq {a b x y : ℝ²} (hxa : x ≠ a) (hxb : x ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) :
    direction a b x = direction a b y ↔
      realPart a b x * imagPart a b y - imagPart a b x * realPart a b y = 0 := by
  classical
  by_cases hx : realPart a b x = 0
  · by_cases hy : realPart a b y = 0
    · simp [direction,hx,hy]
    · simp [direction,hx,hy,imag_ne hxa hxb hx]
  · by_cases hy : realPart a b y = 0
    · simp [direction,hx,hy,imag_ne hya hyb hy]
    · simp only [direction,if_neg hx,if_neg hy,Option.some.injEq,div_eq_div_iff hx hy]
      constructor <;> intro h <;> linarith only [h]

private def EqualOppositeRadii (a b x y : ℝ²) : Prop :=
  ∃ r : ℝ, OnCircleOfRadius {x,y,a} r ∧ OnCircleOfRadius {x,y,b} r

/-- For four points in general position, the equality of the two radii on the
opposite edge is an equivalence relation on its endpoints away from the diagonal. -/
theorem opposite_iff_direction {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {a b x y : ℝ²} (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ X) (hy : y ∈ X)
    (hab : a ≠ b) (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y) (hxy : x ≠ y) :
    EqualOppositeRadii a b x y ↔ direction a b x = direction a b y := by
  classical
  have xa : area x y a ≠ 0 := area_ne_zero hxy (gp.1 hx hy ha hxy hay.symm hax.symm)
  have xb : area x y b ≠ 0 := area_ne_zero hxy (gp.1 hx hy hb hxy hby.symm hbx.symm)
  have factor : chordPower x y a * area x y b + chordPower x y b * area x y a =
      realPart a b x * imagPart a b y - imagPart a b x * realPart a b y := by
    unfold chordPower area realPart imagPart; ring
  rw [direction_eq hax.symm hbx.symm hay.symm hby.symm, ← factor]
  constructor
  · rintro ⟨r,⟨u,hu⟩,⟨v,hv⟩⟩
    have uv := centers_differ gp hx hy ha hb hxy hax.symm hbx.symm hay.symm hby.symm hab hu hv
    exact (equal_radius_chord_iff hxy uv xa xb
      (hu x (by simp)) (hu y (by simp)) (hu a (by simp))
      (hv x (by simp)) (hv y (by simp)) (hv b (by simp))).mp rfl
  · intro eq
    obtain ⟨r,u,hu⟩ := exists_radius gp.1 (T := {x,y,a}) (by simp [Finset.insert_subset_iff,hx,hy,ha])
      (by simp [hxy,hax.symm,hay.symm])
    obtain ⟨s,v,hv⟩ := exists_radius gp.1 (T := {x,y,b}) (by simp [Finset.insert_subset_iff,hx,hy,hb])
      (by simp [hxy,hbx.symm,hby.symm])
    have rs : r = s := by
      by_cases uv : u = v
      · subst v
        exact (hu x (by simp)).symm.trans (hv x (by simp))
      · exact (equal_radius_chord_iff hxy uv xa xb
          (hu x (by simp)) (hu y (by simp)) (hu a (by simp))
          (hv x (by simp)) (hv y (by simp)) (hv b (by simp))).mpr eq
    subst s
    exact ⟨r,⟨u,hu⟩,⟨v,hv⟩⟩
/-- A directed obstruction at the edge ux. The point v has already used up
one of at most two completions of that edge at its chosen radius. -/
private def RepeatsAt (u v x y : ℝ²) : Prop :=
  ∃ r : ℝ, OnCircleOfRadius (insert v {u,x}) r ∧ OnCircleOfRadius (insert y {u,x}) r

private theorem fan_functional {X S : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {u v : ℝ²} (hu : u ∈ X) (hv : v ∈ X) (huv : u ≠ v) (sub : S ⊆ X)
    (avoid : ∀ t ∈ S, u ≠ t ∧ v ≠ t) (x : S) :
    ((Finset.univ : Finset S).filter (fun y => x ≠ y ∧ RepeatsAt u v x y)).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro y hy z hz
  obtain ⟨xy, r, hr, hyr⟩ := (Finset.mem_filter.mp hy).2
  obtain ⟨xz, s, hs, hzs⟩ := (Finset.mem_filter.mp hz).2
  have ux := (avoid x x.property).1
  have vx := (avoid x x.property).2
  have vy := (avoid y y.property).2
  have vz := (avoid z z.property).2
  have same := radius_unique (T := insert v {u,(x:ℝ²)})
    (by simp [huv.symm, vx, ux]) hr hs
  subst s
  by_contra yz
  apply three_insert_impossible (E := {u,(x:ℝ²)}) gp.2
    (by simp [Finset.insert_subset_iff,hu,sub x.property]) (by simp [ux])
    hv (sub y.property) (sub z.property)
    (by simp [huv.symm,vx]) (by simp [((avoid y y.property).1).symm, Subtype.coe_ne_coe.mpr xy.symm])
    (by simp [((avoid z z.property).1).symm, Subtype.coe_ne_coe.mpr xz.symm])
    vy vz (Subtype.coe_ne_coe.mpr yz) hr hyr hzs

/-- All six comparisons among the four anchored triangles are ruled out for
a compatible pair. The comparison on ab is supplied by the Anchor itself. -/
private def compatible (a b x y : ℝ²) : Prop :=
  direction a b x ≠ direction a b y ∧
  ¬ (RepeatsAt a b x y ∨ RepeatsAt b a x y) ∧
  ¬ (RepeatsAt a b y x ∨ RepeatsAt b a y x)

private theorem compatible_triangle {X S : Finset ℝ²} {a b : ℝ²}
    (gp : InGeneralPosition (X : Set ℝ²)) (A : Anchor X a b S)
    (light : ∀ q, (S.filter (fun x => direction a b x = q)).card ≤ 4) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S,
      compatible a b x y ∧ compatible a b x z ∧ compatible a b y z := by
  classical
  let G : SimpleGraph S :=
    { Adj := fun x y => compatible a b x y
      symm := ⟨fun x y h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
      loopless := ⟨fun x h => h.1 rfl⟩ }
  let D (x y : S) := x ≠ y ∧ (RepeatsAt a b x y ∨ RepeatsAt b a x y)
  let O (x : S) := Finset.univ.filter (D x)
  let I (x : S) := Finset.univ.filter (fun y => D y x)
  let B (x : S) := Finset.univ.filter (fun y : S => direction a b y = direction a b x)
  have size : Fintype.card S = 18 := by simpa using A.card
  have out (x : S) : (O x).card ≤ 2 := by
    let L := Finset.univ.filter (fun y : S => x ≠ y ∧ RepeatsAt a b x y)
    let R := Finset.univ.filter (fun y : S => x ≠ y ∧ RepeatsAt b a x y)
    have cover : O x ⊆ L ∪ R := by
      intro y hy
      obtain ⟨ne,h | h⟩ := (Finset.mem_filter.mp hy).2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne,h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne,h⟩)
    have l := fan_functional gp A.closest.1 A.closest.2.1 A.closest.2.2.1 A.sub A.avoids x
    have r := fan_functional gp A.closest.2.1 A.closest.1 A.closest.2.2.1.symm A.sub
      (fun z hz => (A.avoids z hz).symm) x
    exact (Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans (Nat.add_le_add l r))
  have block (x : S) : (B x).card ≤ 4 := by
    have mon : (B x).image Subtype.val ⊆ S.filter (fun y => direction a b y = direction a b x) := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_filter.mpr ⟨z.property,(Finset.mem_filter.mp hz).2⟩
    rw [← Finset.card_image_of_injective (B x) Subtype.val_injective]
    exact (Finset.card_le_card mon).trans (light _)
  have row (x : S) : 18 ≤ 6 + (I x).card + G.degree x := by
    have cover : (Finset.univ : Finset S) ⊆ ((B x ∪ O x) ∪ I x) ∪ G.neighborFinset x := by
      intro y _
      by_cases ds : direction a b y = direction a b x
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ds⟩)))
      have ne : x ≠ y := by rintro rfl; exact ds rfl
      by_cases d : D x y
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d⟩)))
      by_cases d' : D y x
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d'⟩))
      exact Finset.mem_union_right _ ((G.mem_neighborFinset x y).mpr
        ⟨Ne.symm ds, fun h => d ⟨ne,h⟩, fun h => d' ⟨ne.symm,h⟩⟩)
    have v := Finset.card_le_card cover
    rw [Finset.card_univ,size] at v
    have c := Finset.card_union_le ((B x ∪ O x) ∪ I x) (G.neighborFinset x)
    have c' := Finset.card_union_le (B x ∪ O x) (I x)
    have c'' := Finset.card_union_le (B x) (O x)
    rw [G.card_neighborFinset_eq_degree] at c
    have ho := out x
    have hb := block x
    omega
  have balance : (∑ x : S, (I x).card) = ∑ x : S, (O x).card := by
    let w (x y : S) : ℕ := if D x y then 1 else 0
    have i (x : S) : (I x).card = ∑ y : S, w y x := (Finset.sum_boole (R := ℕ) (fun y : S => D y x) Finset.univ).symm
    have o (x : S) : (O x).card = ∑ y : S, w x y := (Finset.sum_boole (R := ℕ) (D x) Finset.univ).symm
    simp_rw [i,o]
    exact Finset.sum_comm
  have inc : (∑ x : S, (I x).card) ≤ 36 := by
    rw [balance]
    calc
      _ ≤ ∑ _x : S, (2:ℕ) := Finset.sum_le_sum (fun x _ => out x)
      _ = 36 := by simp [A.card]
  have sumrows := Finset.sum_le_sum (s := (Finset.univ : Finset S)) (fun x _ => row x)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, size,
    smul_eq_mul] at sumrows
  rw [G.sum_degrees_eq_twice_card_edges] at sumrows
  have edges : 90 ≤ G.edgeFinset.card := by omega
  have triangle : ¬ G.CliqueFree 3 := by
    intro free
    have bound := SimpleGraph.CliqueFree.card_edgeFinset_le (r := 2) free
    rw [size] at bound
    norm_num at bound
    omega
  obtain ⟨U,hU⟩ := not_forall.mp triangle
  have Ucl := Classical.not_not.mp hU
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := Finset.card_eq_three.mp Ucl.card_eq
  exact ⟨x,x.property,y,y.property,z,z.property,
    Ucl.isClique (by simp) (by simp) xy, Ucl.isClique (by simp) (by simp) xz,
    Ucl.isClique (by simp) (by simp) yz⟩
private theorem four_faces {α : Type*} [DecidableEq α] {a b x y : α}
    (hab : a ≠ b) (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y) (hxy : x ≠ y)
    {T : Finset α} (sub : T ⊆ {a,b,x,y}) (tc : T.card = 3) :
    T = {a,b,x} ∨ T = {a,b,y} ∨ T = {a,x,y} ∨ T = {b,x,y} := by
  have hc : ({a,b,x,y} : Finset α).card = 4 := by simp [hab,hax,hay,hbx,hby,hxy]
  have strict := Finset.ssubset_iff_subset_ne.mpr
    ⟨sub, fun eq => by rw [eq,hc] at tc; omega⟩
  obtain ⟨w,hw,sw⟩ := Finset.ssubset_iff_exists_subset_erase.mp strict
  have eq := Finset.eq_of_subset_of_card_le sw (by rw [Finset.card_erase_of_mem hw,hc,tc])
  rcases (show w=a ∨ w=b ∨ w=x ∨ w=y by simpa using hw) with rfl | rfl | rfl | rfl
  · right; right; right; refine eq.trans ?_; ext z; simp; grind
  · right; right; left; refine eq.trans ?_; ext z; simp; grind
  · right; left; refine eq.trans ?_; ext z; simp; grind
  · left; refine eq.trans ?_; ext z; simp; grind

/-- Each edge counted in the compatible graph really gives a four-set on
which all four triangle radii are different. -/
theorem rainbow_quad {X S : Finset ℝ²} {a b x y : ℝ²}
    (gp : InGeneralPosition (X : Set ℝ²)) (A : Anchor X a b S)
    (hx : x ∈ S) (hy : y ∈ S) (h : compatible a b x y) :
    HasDistinctCircumradii {a,b,x,y} := by
  classical
  have hxy : x ≠ y := fun e => h.1 (congrArg (direction a b) e)
  obtain ⟨hax,hbx⟩ := A.avoids x hx
  obtain ⟨hay,hby⟩ := A.avoids y hy
  have hab := A.closest.2.2.1
  have n01 := A.baseRadii x hx y hy hxy
  have n23 : ∀ r, OnCircleOfRadius {a,x,y} r → ¬ OnCircleOfRadius {b,x,y} r := by
    intro r hp hq
    apply h.1
    apply (opposite_iff_direction gp A.closest.1 A.closest.2.1 (A.sub hx) (A.sub hy)
      hab hax hay hbx hby hxy).mp
    exact ⟨r, by simpa only [Finset.insert_eq,Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using hp,
      by simpa only [Finset.insert_eq,Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using hq⟩
  have avoid {u v w z : ℝ²} (no : ¬ RepeatsAt u v w z) :
      ∀ r, OnCircleOfRadius {u,v,w} r → ¬ OnCircleOfRadius {u,w,z} r := by
    intro r hp hq
    exact no ⟨r,by simpa only [Finset.insert_eq,Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using hp,
      by simpa only [Finset.insert_eq,Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using hq⟩
  have n02 := avoid (fun t => h.2.1 (Or.inl t))
  have n03 : ∀ r, OnCircleOfRadius {a,b,x} r → ¬ OnCircleOfRadius {b,x,y} r := by
    simpa only [Finset.insert_eq,Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using avoid (fun t => h.2.1 (Or.inr t))
  have n12 : ∀ r, OnCircleOfRadius {a,b,y} r → ¬ OnCircleOfRadius {a,x,y} r := by
    simpa only [Finset.insert_eq,Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using avoid (fun t => h.2.2 (Or.inl t))
  have n13 : ∀ r, OnCircleOfRadius {a,b,y} r → ¬ OnCircleOfRadius {b,x,y} r := by
    simpa only [Finset.insert_eq,Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using avoid (fun t => h.2.2 (Or.inr t))
  intro T ts U us tc uc ne r ht hu
  rcases four_faces hab hax hay hbx hby hxy ts tc with rfl | rfl | rfl | rfl <;>
    rcases four_faces hab hax hay hbx hby hxy us uc with rfl | rfl | rfl | rfl
  · exact ne rfl
  · exact n01 r ht hu
  · exact n02 r ht hu
  · exact n03 r ht hu
  · exact n01 r hu ht
  · exact ne rfl
  · exact n12 r ht hu
  · exact n13 r ht hu
  · exact n02 r hu ht
  · exact n12 r hu ht
  · exact ne rfl
  · exact n23 r ht hu
  · exact n03 r hu ht
  · exact n13 r hu ht
  · exact n23 r hu ht
  · exact ne rfl
/-- Four fibers of size four cannot cover the side with eighteen vertices. -/
private theorem five_representatives {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → β) (size : S.card = 18)
    (light : ∀ q, (S.filter (fun x => f x = q)).card ≤ 4) :
    ∃ T ⊆ S, T.card = 5 ∧ Set.InjOn f (T : Set α) := by
  classical
  have many : 5 ≤ (S.image f).card := by
    by_contra! h
    obtain ⟨q,_,heavy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := S) (t := S.image f) (n := 4) (f := f)
      (fun x hx => Finset.mem_image_of_mem f hx) (by omega)
    exact (Nat.not_lt_of_ge (light q)) heavy
  obtain ⟨D,hD,hfive⟩ := Finset.exists_subset_card_eq many
  have surj : (S : Set α).SurjOn f (D : Set β) := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (hD hq)
    exact ⟨x,hx,rfl⟩
  obtain ⟨T,ts,inj,hit⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ _ surj
  exact ⟨T, ts, by rwa [← Finset.card_image_of_injOn inj, hit], inj⟩

/-- The case with five third points on one real rectangular conic through
the two endpoints. Every pair of these third points makes two triangles
of equal radius when completed by the respective endpoints. -/
def H1 : Prop := ∀ (X : Finset ℝ²) (a b : ℝ²) (S T : Finset ℝ²),
  let side := fun z : ℝ² => (b 0-a 0)*(z 1-a 1) - (b 1-a 1)*(z 0-a 0)
  let dir := fun z : ℝ² =>
    let u := (z 0-a 0)*(z 0-b 0) - (z 1-a 1)*(z 1-b 1)
    let v := (z 0-a 0)*(z 1-b 1) + (z 1-a 1)*(z 0-b 0)
    if u = 0 then (none : Option ℝ) else some (v/u)
  X.card = 37 → InGeneralPosition (X : Set ℝ²) → a ∈ X → b ∈ X → a ≠ b →
  (∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist a b ≤ dist x y) →
  S ⊆ X → (∀ x ∈ S, a ≠ x ∧ b ≠ x) → S.card = 18 →
  ((∀ x ∈ S, 0 < side x) ∨ (∀ x ∈ S, side x < 0)) →
  (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ r,
    OnCircleOfRadius {a,b,x} r → ¬ OnCircleOfRadius {a,b,y} r) →
  T ⊆ S → T.card = 5 →
  (∃ q, ∀ x ∈ T, dir x = q) →
  (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∃ r : ℝ, OnCircleOfRadius {x,y,a} r ∧ OnCircleOfRadius {x,y,b} r) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

/-- When all direction classes have size at most four, five third points
represent distinct directions, and there is a triple p,q,t whose three
four-point sets with ab already have pairwise distinct circumradii. -/
def H2 : Prop := ∀ (X : Finset ℝ²) (a b : ℝ²) (S T : Finset ℝ²),
  let side := fun z : ℝ² => (b 0-a 0)*(z 1-a 1) - (b 1-a 1)*(z 0-a 0)
  let dir := fun z : ℝ² =>
    let u := (z 0-a 0)*(z 0-b 0) - (z 1-a 1)*(z 1-b 1)
    let v := (z 0-a 0)*(z 1-b 1) + (z 1-a 1)*(z 0-b 0)
    if u = 0 then (none : Option ℝ) else some (v/u)
  X.card = 37 → InGeneralPosition (X : Set ℝ²) → a ∈ X → b ∈ X → a ≠ b →
  (∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist a b ≤ dist x y) →
  S ⊆ X → (∀ x ∈ S, a ≠ x ∧ b ≠ x) → S.card = 18 →
  ((∀ x ∈ S, 0 < side x) ∨ (∀ x ∈ S, side x < 0)) →
  (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ r,
    OnCircleOfRadius {a,b,x} r → ¬ OnCircleOfRadius {a,b,y} r) →
  T ⊆ S → T.card = 5 →
  (∀ q, (S.filter (fun x => dir x = q)).card ≤ 4) →
  Set.InjOn dir (T : Set ℝ²) →
  (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ ∃ r : ℝ, OnCircleOfRadius {x,y,a} r ∧ OnCircleOfRadius {x,y,b} r) →
  (∃ p ∈ S, ∃ q ∈ S, ∃ t ∈ S, p ≠ q ∧ p ≠ t ∧ q ≠ t ∧
    HasDistinctCircumradii {a,b,p,q} ∧ HasDistinctCircumradii {a,b,p,t} ∧
    HasDistinctCircumradii {a,b,q,t}) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

theorem main : H1 → H2 → type_of% @Erdos827.erdos_827.variants.n_five_le := by
  intro single distinct
  apply Erdos827.n_le
  intro X size gp
  classical
  obtain ⟨a,b,S,A⟩ := exists_anchor X size gp
  have classify {x y : ℝ²} (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) :
      EqualOppositeRadii a b x y ↔ direction a b x = direction a b y :=
    opposite_iff_direction gp A.closest.1 A.closest.2.1 (A.sub hx) (A.sub hy)
      A.closest.2.2.1 (A.avoids x hx).1 (A.avoids y hy).1
      (A.avoids x hx).2 (A.avoids y hy).2 ne
  by_cases light : ∀ q, (S.filter (fun x => direction a b x = q)).card ≤ 4
  · obtain ⟨T,ts,tc,inj⟩ := five_representatives S (direction a b) A.card light
    apply distinct X a b S T size gp
      A.closest.1 A.closest.2.1 A.closest.2.2.1 A.closest.2.2.2 A.sub A.avoids A.card A.side A.baseRadii
      ts tc light inj
    · intro x hx y hy ne he
      exact ne (inj hx hy ((classify (ts hx) (ts hy) ne).mp he))
    · obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := compatible_triangle gp A light
      have ne {i j : ℝ²} (h : compatible a b i j) : i ≠ j :=
        fun e => h.1 (congrArg (direction a b) e)
      exact ⟨x,hx,y,hy,z,hz,ne hxy,ne hxz,ne hyz,
        rainbow_quad gp A hx hy hxy, rainbow_quad gp A hx hz hxz,
        rainbow_quad gp A hy hz hyz⟩
  · push Not at light
    obtain ⟨q,heavy⟩ := light
    obtain ⟨T,ts,tc⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from heavy)
    have sub : T ⊆ S := fun _ hx => (Finset.mem_filter.mp (ts hx)).1
    have same : ∀ x ∈ T, direction a b x = q := fun _ hx => (Finset.mem_filter.mp (ts hx)).2
    apply single X a b S T size gp
      A.closest.1 A.closest.2.1 A.closest.2.2.1 A.closest.2.2.2 A.sub A.avoids A.card A.side A.baseRadii
      sub tc ⟨q,same⟩
    intro x hx y hy ne
    exact (classify (sub hx) (sub hy) ne).mpr ((same x hx).trans (same y hy).symm)

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R4
