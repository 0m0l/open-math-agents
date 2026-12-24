import OMAStatements.S_mo_436207

/-!
# The meridian cube and an integral collar for a connected surface
Source: https://mathoverflow.net/questions/436207/do-homologically-trivial-embedded-surfaces-in-4-manifolds-bound-embedded-3-manif
Credit: @Cameron-Lyons

Yes, including when F and X are nonorientable. Use ordinary homology
as in the question and regard F as a closed connected surface embedded
in the interior. It suffices to work inside a compact smooth region
containing F and the support of a finite mod-two bounding chain in its
interior. Call the region X and its possible outer boundary B. Write
N = F × D², A = F × S¹, W = X minus the interior of N.

The triple B ⊆ W ⊆ X gives
  H¹(W,B) → H²(X,W) → H²(X,B)
over the field of two elements. By excision and Thom, H²(X,W) has
one generator, whose image on the right is dual to [F], hence zero.
We obtain a class α on W, zero on B, evaluating to one on each
meridian. Consequently α restricts on A to λ + u, with u the circle
generator and λ pulled back from F.

As α³ extends, the sum of its boundary evaluations is zero. The
B contribution vanishes, so
  0 = ⟨(λ + u)³,[F × S¹]⟩ = ⟨λ²,[F]⟩.
Since F is connected this implies λ² = 0. The integral Bockstein of
λ has order dividing two and reduces mod two to λ². On a connected
closed surface H² with integral coefficients is ℤ or ℤ/2, so this
Bockstein is zero and λ has an integral lift.

Here are details of the finite version formalized below. Order the
vertices of a triangulation of F. Every edge occurs in two triangles
with incidence signs ±1 and the dual graph is connected. Give each
singular simplex of W the list of values of a cocycle representing α
on its consecutive edges. Skipping an interior vertex adds adjacent
labels by the cocycle equation. We may prescribe the representative
on A as a sum of pullbacks of singular cocycles for λ,u, and zero on
B, by extending a correcting 0-cochain. Constant edges have label zero.
Take the ordered mod-two sum of the surface triangles times a single
meridian loop. The three staircase tetrahedra have edge triples
(1,a,b),(a,1,b),(a,b,1), with a,b the first two surface edge values.
This cycle together with a fundamental cycle of B is the boundary
of a singular 4-chain in W by the relative fundamental class. Testing
its labeled faces against any function zero at (0,0,0) gives exactly
bounds in the statement. The cubic test is closed on each 4-simplex
and evaluates to ab on the prism.

The proof also constructs the integral lift directly, without the
surface classification. Lift edge bits to 0 or 1. Their coboundary
on a triangle is twice ab, the binary carry. In the cokernel of the
integral coboundary all face generators agree up to signs, by transport
along the dual graph. The remaining signed total of the carries is
even. If the signs annihilate every edge column, the total is zero
because twice the carry vector is a coboundary. Otherwise some column
has signed total ±2, which removes every even total. Subtract twice
the resulting edge correction. This leaves the required integral
cocycle x with unchanged edge bits.

The circle map is linear on the ordered edges with winding x(e).
On a triangle with barycentric coordinates (1−v−w,v,w) it is
x(01)v + x(02)w mod one. The checked boundary equalities glue the
maps. Smooth the resulting map θ : F → ℝ/ℤ in its homotopy class.
The graph has mod-two dual u + λ, since it is the zero fiber of
(p,t) ↦ t − θ(p). Take the real line bundle on W with first
Stiefel-Whitney class α. On A it is isomorphic to the pullback
under this difference map of the Möbius bundle. Pull back a section
having a single transverse zero at 0. On B choose a nowhere-zero
section. Prescribe these sections on product collars, extend and
make transverse relative to the collars. Its zero set is embedded,
with boundary precisely the graph. Attach the radial segments of
angle θ(p) in N. The collars match smoothly and the core boundary
is F. Discard any closed components. These standard topology and
transversality identifications are the geometric part of the proof.

Connectedness is essential. Compare the broader assertion in Remark
13.11 of R. Benedetti, Lectures on Differential Topology, p. 187,
https://people.dm.unipi.it/benedett/Dal-Libro.pdf#page=187 . An
integral lift cannot in general be assumed in the mod-two setting.
For example start with W₀ = K × [0,1] × S¹ where K is the Klein
bottle. Write b for its two-sided fiber of order two in integral
H₁ and m for the last circle. In the interior do circle surgery on
the diagonal b+m. Its normal bundle is trivial because b preserves
orientation. By van Kampen, deleting this codimension-three circle
does not affect π₁ and surgery kills the loop. Thus m=b in H₁ of
the new exterior, and they generate a surviving order-two summand.
Fill both boundary products K × S¹ by K × D². The union of the two
cores is null mod two by the same exact sequence, since a class
detects both meridians. A bounding hypersurface would meet the two
small tubes in graphs, so its exterior dual would lift integrally
on each boundary. But every class detecting m detects the torsion
element b on each boundary. This is impossible. Replacing [0,1] by
D² gives the same phenomenon for a connected three-dimensional
core K × S¹ in dimension five.
-/

namespace OMA.S_mo_436207

open Set Function
open scoped Classical Topology BigOperators

noncomputable section

/-! ## The exterior chain forces even total carry -/

def cube (x y z : Bit) := x * y * z

lemma closed_cube : ∀ v : Label, faces cube v = 0 := by decide

lemma circle_product : ∀ x y : Bit, prism cube x y = x * y := by decide

lemma on_chain (w : List Label) : (w.map (faces cube)).sum = 0 := by
  induction w with
  | nil => rfl
  | cons v w ih => rw [List.map_cons,List.sum_cons,closed_cube,ih,add_zero]

lemma square_vanishes {T E : Type*} [Fintype T] {a b : T → E} {l : E → Bit}
    (hw : bounds a b l) : (∑ t, l (a t) * l (b t)) = 0 := by
  obtain ⟨w,hw⟩ := hw
  have he := hw cube (by decide)
  simpa only [circle_product,on_chain] using he

lemma binary_carry : ∀ i j : Bit,
    (i.val : ℤ) + j.val - (i+j).val = 2 * (i*j).val := by decide

/-! ## Transport of oriented face generators -/

section

variable {T E : Type*} (a b c : T → E)

def diff : (E → ℤ) →ₗ[ℤ] (T → ℤ) where
  toFun := cob a b c
  map_add' x y := by
    funext t
    simp only [cob,Pi.add_apply]
    ring
  map_smul' m x := by
    funext t
    simp only [cob,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

lemma columns (i : T) (t : T)
    (h : Relation.ReflTransGen (fun v w => ∃ e, incident a b c e v w) i t) :
    ∃ (s : ℤ) (z : E → ℤ), s^2 = 1 ∧
      diff a b c z = unitAt t - s • unitAt i := by
  induction h with
  | refl =>
    refine ⟨1,0,by decide,?_⟩
    rw [map_zero,one_smul,sub_self]
  | @tail t u _ edge ih =>
    obtain ⟨w,z,hw,hz⟩ := ih
    obtain ⟨e,_,r,s,hr,hs,he⟩ := edge
    change diff a b c (unitAt e) = r • unitAt t + s • unitAt u at he
    refine ⟨-(s*r*w),s • unitAt e - (s*r) • z,?_,?_⟩
    · rw [neg_sq,mul_pow,mul_pow,hr,hs,hw,one_mul,one_mul]
    rw [map_sub,map_smul,map_smul,he,hz]
    funext j
    simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
    calc
      _ = s^2 * unitAt u j + s*r*w * unitAt i j := by ring
      _ = _ := by rw [hs]; ring

end

/-! ## Collecting the obstruction at one triangle -/

section

variable {T E : Type*} [Fintype T]

def signedSum (s : T → ℤ) : (T → ℤ) →ₗ[ℤ] ℤ where
  toFun x := ∑ t, s t * x t
  map_add' x y := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

lemma signed_unit (s : T → ℤ) (i : T) : signedSum s (unitAt i) = s i := by
  change (∑ t, s t * unitAt i t) = _
  simp [unitAt,mul_ite]

lemma expand (x : T → ℤ) : (∑ t, x t • unitAt t) = x := by
  funext u
  simp [Finset.sum_apply,unitAt,mul_ite]

lemma reduce_to_root (a b c : T → E) (i : T) (s : T → ℤ) (z : T → E → ℤ)
    (hz : ∀ t, diff a b c (z t) = unitAt t - s t • unitAt i) (x : T → ℤ) :
    ∃ y, diff a b c y = x - signedSum s x • unitAt i := by
  refine ⟨∑ t, x t • z t,?_⟩
  rw [map_sum]
  simp only [map_smul,hz,smul_sub,Finset.sum_sub_distrib,expand]
  congr 1
  change (∑ t, x t • s t • unitAt i) = (∑ t, s t * x t) • unitAt i
  funext u
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

end

/-! ## A nonzero signed edge contribution has size two -/

section

variable {T E : Type*} [Fintype T] {a b c : T → E} {s : T → ℤ}

lemma single_edge (hF : closedConnected a b c) (hs : ∀ t, s t ^ 2 = 1) (e : E) :
    let q := signedSum s (diff a b c (unitAt e))
    q = 0 ∨ q = 2 ∨ q = -2 := by
  obtain ⟨t,u,_,r,v,hr,hv,he⟩ := hF.1 e
  change diff a b c (unitAt e) = r • unitAt t + v • unitAt u at he
  have h₁ : (r * s t)^2 = 1 := by rw [mul_pow,hr,hs,one_mul]
  have h₂ : (v * s u)^2 = 1 := by rw [mul_pow,hv,hs,one_mul]
  dsimp only
  rw [he,map_add,map_smul,map_smul,signed_unit,signed_unit,smul_eq_mul,smul_eq_mul]
  rcases sq_eq_one_iff.mp h₁ with h|h <;>
    rcases sq_eq_one_iff.mp h₂ with k|k <;> omega

lemma match_total [Fintype E] (hF : closedConnected a b c)
    (hs : ∀ t, s t ^ 2 = 1) (x : E → ℤ) (q : T → ℤ)
    (hd : diff a b c x = (2 : ℤ) • q) (he : Even (signedSum s q)) :
    ∃ z : E → ℤ, signedSum s (diff a b c z) = signedSum s q := by
  by_cases h : ∀ e, signedSum s (diff a b c (unitAt e)) = 0
  · refine ⟨0,?_⟩
    have hh : signedSum s (diff a b c x) = 0 := by
      rw [← expand x]
      simp only [map_sum,map_smul,h,smul_zero,Finset.sum_const_zero]
    rw [hd,map_smul,smul_eq_mul] at hh
    rw [map_zero,map_zero]
    omega
  · push Not at h
    obtain ⟨e,hn⟩ := h
    obtain ⟨k,hk⟩ := he
    rcases (single_edge hF hs e).resolve_left hn with h₂|h₂
    · refine ⟨k • unitAt e,?_⟩
      rw [map_smul,map_smul,h₂,smul_eq_mul,hk]
      ring
    · refine ⟨(-k) • unitAt e,?_⟩
      rw [map_smul,map_smul,h₂,smul_eq_mul,hk]
      ring

end

/-! ## Correcting the binary lift by even integers -/

section

variable {T E : Type*} [Fintype T] [Fintype E] {a b c : T → E}

lemma halve (hF : closedConnected a b c) (x : E → ℤ) (q : T → ℤ)
    (hd : diff a b c x = (2 : ℤ) • q) (he : (∑ t, (q t : Bit)) = 0) :
    ∃ y, diff a b c y = q := by
  obtain ⟨i,hi⟩ := hF.2
  choose s z hs hz using fun t => columns a b c i t (hi t)
  have even : Even (signedSum s q) := by
    apply ZMod.intCast_eq_zero_iff_even.mp
    change ((∑ t, s t * q t : ℤ) : Bit) = 0
    rw [Int.cast_sum,← he]
    apply Finset.sum_congr rfl
    intro t _
    have h : (s t : Bit) = 1 := by
      rcases sq_eq_one_iff.mp (hs t) with h|h <;> rw [h] <;> decide
    rw [Int.cast_mul,h,one_mul]
  obtain ⟨w,hw⟩ := match_total hF hs x q hd even
  obtain ⟨y,hy⟩ := reduce_to_root a b c i s z hz (q - diff a b c w)
  rw [map_sub,hw,sub_self,zero_smul,sub_zero] at hy
  exact ⟨y+w,by rw [map_add,hy,sub_add_cancel]⟩

lemma integer_lift (hF : closedConnected a b c) (l : E → Bit)
    (hc : ∀ t, l (a t) + l (b t) = l (c t)) (he : (∑ t, l (a t)*l (b t)) = 0) :
    ∃ x : E → ℤ, cob a b c x = 0 ∧ ∀ e, (x e : Bit) = l e := by
  let w : E → ℤ := fun e => (l e).val
  let q : T → ℤ := fun t => (l (a t) * l (b t)).val
  have hd : diff a b c w = (2 : ℤ) • q := by
    funext t
    change (l (a t)).val + ((l (b t)).val : ℤ) - (l (c t)).val =
      2 * ((l (a t)*l (b t)).val : ℤ)
    rw [← hc t]
    exact binary_carry _ _
  have heq : (∑ t, (q t : Bit)) = 0 := by
    simpa only [q,Int.cast_natCast,ZMod.natCast_zmod_val] using he
  obtain ⟨y,hy⟩ := halve hF w q hd heq
  refine ⟨w - (2 : ℤ) • y,?_,?_⟩
  · change diff a b c _ = _
    rw [map_sub,map_smul,hd,hy,sub_self]
  · intro e
    simp [w,show (2 : Bit) = 0 by decide]

end

/-! ## A compatible circle map on every triangle -/

lemma period (n : ℤ) : (↑(n : ℝ) : CircleCoord) = 0 :=
  (AddCircle.coe_eq_zero_iff _).mpr ⟨n,zsmul_one n⟩

lemma loop_data (n : ℤ) : Continuous (loop n) ∧ loop n 0 = 0 ∧ loop n 1 = 0 := by
  refine ⟨(AddCircle.continuous_mk' (1 : ℝ)).comp
    (show Continuous (fun t : ℝ => (n : ℝ)*t) by fun_prop),?_,?_⟩
  · simp [loop]
  · simpa only [loop,mul_one] using period n

lemma make_collar {T E : Type*} {a b c : T → E} {x : E → ℤ}
    (hx : cob a b c x = 0) : collar a b c x := by
  refine ⟨fun e => loop_data (x e),?_⟩
  intro t
  have he : x (a t) + x (b t) = x (c t) := sub_eq_zero.mp (congrFun hx t)
  refine ⟨(AddCircle.continuous_mk' (1 : ℝ)).comp
    (show Continuous (fun z : ℝ × ℝ =>
      (x (a t) : ℝ)*z.1 + (x (c t) : ℝ)*z.2) by fun_prop),?_⟩
  intro v
  refine ⟨by simp [triangle,loop],by simp [triangle,loop],?_⟩
  have h : (x (a t) : ℝ)*(1-v) + (x (c t) : ℝ)*v =
      (x (a t) : ℝ) + (x (b t) : ℝ)*v := by
    rw [← he,Int.cast_add]
    ring
  change (↑((x (a t) : ℝ)*(1-v) + (x (c t) : ℝ)*v) : CircleCoord) = _
  rw [h,AddCircle.coe_add,period,zero_add]
  rfl

end

end OMA.S_mo_436207

open OMA.S_mo_436207

theorem OMA.solution : type_of% @OMA.S_mo_436207.main := by
  intro T E a b c _ _ hF l hc hw
  have he := square_vanishes hw
  obtain ⟨x,hx,h⟩ := integer_lift hF l hc he
  exact ⟨he,x,hx,h,make_collar hx⟩
