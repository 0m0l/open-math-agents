import OMAStatements.S_mo_380890

/-!
# An Euler test, a twisted test and odd examples

Source: https://mathoverflow.net/questions/380890/regarding-projective-manifolds-with-decomposable-real-tangent-bundle
Credit: @Cameron-Lyons

Use positive ranks. In complex dimension two, oriented plane
summands exist exactly for even Euler characteristic e. Indeed,
their Euler classes give the test below with d = c₁(T). Conversely
if e is even, b₂ is even and b₂⁺ = 1 + 2p_g is odd. Thus the form
is indefinite. The classification of indefinite unimodular forms
supplies a primitive isotropic pair, also in the odd case by adding
a positive and a negative unit vector. The construction below gives
two line bundles with the required Chern classes. Complex rank two
bundles on a four-complex are classified by c₁,c₂.

Without orientability a useful further restriction follows. When e
is odd, any splitting must have common w₁ = w with w² pairing
nontrivially with some twisted integral class modulo two. Indeed d,
lifting w₂(T)+w², cannot be characteristic, by orientedParity and
Wu's formula. In particular if H₁ has no 2-torsion the parity
obstruction applies to every splitting. In the odd indefinite case
twistedIff gives the converse numerical test. See the statement for
the bundle dictionary.

For example blow up an Enriques surface at any odd positive number
r of points. Take w from the K3 cover. Its square is the mod two
canonical class before blowup (the Bockstein gives the nonzero
2-torsion class). Thus d can be the sum of exceptional classes.
The original twisted lattice is odd unimodular of signature (2,10).
Indeed H₁ with sign coefficients vanishes by the fundamental group
C₂ calculation, so every mod two class lifts in degree two by
duality. Wu's formula gives oddness. The ranks follow from the
Euler characteristic 12 and signature -8 by taking the double cover.
Consequently it contains the positive and negative unit directions
used in block. The two twisted plane bundles have product Euler
number 12+r and Pontryagin number 3(-8-r), with the required w₂.
Dold-Whitney identifies their sum with the real tangent bundle.
These odd examples distinguish the two readings of the question.
-/

namespace OMA.S_mo_380890

open Set Function
open scoped Classical

noncomputable section

/-! ## Quadratic identities -/

section

variable {A : Type*} [AddCommGroup A] (B : A →+ A →+ ℤ)
    (sym : ∀ x y, B x y = B y x)

include sym

lemma normAdd (a b : A) :
    B (a+b) (a+b) = B a a + B b b + 2 * B a b := by
  simp only [map_add, AddMonoidHom.add_apply, sym b a]
  ring

lemma normSub (a b : A) :
    B (a-b) (a-b) = B a a + B b b - 2 * B a b := by
  simp only [map_sub, AddMonoidHom.sub_apply, sym b a]
  ring

lemma normShift (d t : A) :
    B (d+t+t) (d+t+t) = B d d + 4 * (B d t + B t t) := by
  simp only [map_add, AddMonoidHom.add_apply, sym t d]
  ring

lemma fromSum {e s : ℤ} {a b p : A} (h : a+b = p)
    (hp : B p p = 3*s+2*e) (hab : B a b = e) :
    B a a + B b b = 3*s := by
  rw [← h, normAdd B sym, hab] at hp
  omega

end

/-! ## Exact characteristic-class equations and necessary congruences -/

section

variable {A : Type*} [AddCommGroup A] (B : A →+ A →+ ℤ)
    (sym : ∀ x y, B x y = B y x)

include sym

lemma twoNorms (e s : ℤ) (d : A) :
    splitTest B e s d ↔ ∃ p q, congruent d p ∧ congruent d q ∧
      B p p = 3*s + 2*e ∧ B q q = 3*s - 2*e := by
  constructor
  · rintro ⟨a,b,⟨t,h⟩,hab,hdiag⟩
    refine ⟨a+b,a-b,⟨t,h⟩,⟨t-b,?_⟩,?_,?_⟩
    · calc
        _ = a+b-b-b := by abel
        _ = _ := by rw [h]; abel
    · rw [normAdd B sym, hab, hdiag]
    · rw [normSub B sym, hab, hdiag]
  · rintro ⟨p,q,⟨u,rfl⟩,⟨v,rfl⟩,hp,hq⟩
    let a := d+u+v
    let b := u-v
    have hadd : a+b = d+u+u := by unfold a b; abel
    have hsub : a-b = d+v+v := by unfold a b; abel
    rw [← hadd, normAdd B sym] at hp
    rw [← hsub, normSub B sym] at hq
    exact ⟨a,b,⟨u,hadd⟩,by omega,by omega⟩

lemma squareModFour {e s : ℤ} {d : A} (h : splitTest B e s d) :
    4 ∣ 3*s + 2*e - B d d := by
  obtain ⟨_,_,⟨t,rfl⟩,_,hp,_⟩ := (twoNorms B sym e s d).mp h
  rw [normShift B sym] at hp
  exact ⟨B d t + B t t, by omega⟩

omit sym in
lemma orientedParity {e s : ℤ} {d : A}
    (hc : characteristic B d) (h : splitTest B e s d) : 2 ∣ e := by
  obtain ⟨a,b,⟨t,h⟩,hab,_⟩ := h
  have hb := congrArg (fun z => B z b) h
  simp only [map_add, AddMonoidHom.add_apply] at hb
  have := hc b
  omega

end

/-! ## Changing the product along a primitive isotropic line -/

section

variable {A : Type*} [AddCommGroup A] (B : A →+ A →+ ℤ)
    (sym : ∀ x y, B x y = B y x)

def productAt (d v : A) := B d v - B v v

include sym

lemma alongLine (d x v : A) (hx : B x x = 0) (n : ℤ) :
    productAt B d (v + n • x) =
      productAt B d v + n * (B d x - 2 * B v x) := by
  have hn : B (n • x) (n • x) = 0 := by
    rw [map_zsmul, sym _ x, map_zsmul, hx, smul_zero, smul_zero]
  unfold productAt
  rw [map_add, normAdd B sym, hn, map_zsmul, map_zsmul]
  simp only [zsmul_eq_mul, Int.cast_id]
  ring

lemma chooseSlope (d x y : A) (h : B x y = 1) (m : ℤ)
    (hp : 2 ∣ B d x - m) : ∃ v, B d x - 2 * B v x = m := by
  obtain ⟨n,hn⟩ := hp
  refine ⟨n • y, ?_⟩
  rw [sym (n • y) x, map_zsmul, h, zsmul_eq_mul, Int.cast_id, mul_one]
  omega

lemma hitOnLine (d x : A) (hx : B x x = 0) (v : A) (e : ℤ)
    (h : B d x - 2 * B v x ∣ e - productAt B d v) :
    ∃ b, B (d - b) b = e := by
  obtain ⟨n,hn⟩ := h
  refine ⟨v + n • x, ?_⟩
  rw [map_sub, AddMonoidHom.sub_apply]
  change productAt B d (v + n • x) = e
  rw [alongLine B sym d x v hx, mul_comm n, ← hn]
  omega

end

/-! ## The construction with prescribed sum -/

section

variable {A : Type*} [AddCommGroup A] (B : A →+ A →+ ℤ)
    (sym : ∀ x y, B x y = B y x)

include sym

lemma exactSum {d : A} {e s : ℤ} (hc : characteristic B d)
    (hd : B d d = 3*s + 2*e) (h : hasPlane B) (he : 2 ∣ e) :
    ∃ a b, a+b = d ∧ B a b = e ∧ B a a + B b b = 3*s := by
  obtain ⟨x,y,hx,hxy⟩ := h
  obtain ⟨v,hv⟩ := chooseSlope B sym d x y hxy 2 (by have := hc x; omega)
  have hv' : 2 ∣ productAt B d v := hc v
  obtain ⟨b,hb⟩ := hitOnLine B sym d x hx v e (by rw [hv]; omega)
  have hsum := sub_add_cancel d b
  exact ⟨d-b,b,hsum,hb,fromSum B sym hsum hd hb⟩

lemma allProducts (d x y : A) (hx : B x x = 0) (hxy : B x y = 1)
    (ho : ¬ 2 ∣ B d x) (m : ℤ) : ∃ z, B (d-z) z = m := by
  obtain ⟨v,hv⟩ := chooseSlope B sym d x y hxy 1 (by omega)
  exact hitOnLine B sym d x hx v m (by rw [hv]; exact one_dvd _)

end

/-! ## Representing a square with prescribed residue -/

section

variable {A : Type*} [AddCommGroup A] (B : A →+ A →+ ℤ)
    (sym : ∀ x y, B x y = B y x)

include sym

lemma prescribedNorm (d x y : A) (hx : B x x = 0) (hxy : B x y = 1)
    (ho : ¬ 2 ∣ B d x) (m : ℤ) (hm : 4 ∣ m - B d d) :
    ∃ z, congruent d z ∧ B z z = m := by
  obtain ⟨n, hn⟩ := hm
  obtain ⟨v, hv⟩ := allProducts B sym d x y hx hxy ho (-n)
  rw [map_sub, AddMonoidHom.sub_apply] at hv
  refine ⟨d + -v + -v, ⟨-v, rfl⟩, ?_⟩
  rw [normShift B sym]
  simp only [map_neg, AddMonoidHom.neg_apply, neg_neg]
  omega

lemma extendParity (d : A) (t : ℤ) (S : Set A)
    (hgen : AddSubgroup.closure S = ⊤)
    (hs : ∀ a ∈ S, 2 ∣ B d a - t * B a a) (v : A) :
    2 ∣ B d v - t * B v v := by
  have hv : v ∈ AddSubgroup.closure S := by rw [hgen]; trivial
  induction hv using AddSubgroup.closure_induction with
  | mem a ha => exact hs a ha
  | zero => simp
  | add a b _ _ ia ib =>
    rw [map_add, normAdd B sym, mul_add, mul_add]
    have eq : t * (2 * B a b) = 2 * (t * B a b) := by ring
    omega
  | neg a _ ia =>
    simp only [map_neg, AddMonoidHom.neg_apply, neg_neg]
    omega

end

/-! ## Finding a line with odd pairing in a diagonal lattice -/

section

variable {A : Type*} [AddCommGroup A] (B : A →+ A →+ ℤ)
    (sym : ∀ x y, B x y = B y x)

include sym

lemma oddDirection {d : A} (hm : mixed B) (ho : ¬ 2 ∣ B d d)
    (hn : ¬ characteristic B d) :
    ∃ r u, B r r = 0 ∧ B r u = 1 ∧ ¬ 2 ∣ B d r := by
  obtain ⟨S,hgen,⟨u,hu,hu'⟩,⟨v,hv,hv'⟩,hunit,hperp⟩ := hm
  by_contra h
  have evenCross (a : A) (ha : a ∈ S) (ha' : B a a = 1)
      (b : A) (hb : b ∈ S) (hb' : B b b = -1) : 2 ∣ B d a + B d b := by
    have hab := hperp a ha b hb (by omega)
    by_contra hodd
    exact h ⟨a+b, a, by rw [normAdd B sym, ha', hb', hab]; norm_num,
      by rw [sym (a+b) a, map_add, ha', hab, add_zero],
      by rwa [map_add]⟩
  have huv := evenCross u hu hu' v hv hv'
  have same (x : A) (hx : x ∈ S) : 2 ∣ B d x - B d u := by
    rcases hunit x hx with hp | hq
    · have := evenCross x hx hp v hv hv'
      omega
    · have := evenCross u hu hu' x hx hq
      omega
  by_cases hd : 2 ∣ B d u
  · apply ho
    have ht := extendParity B sym d 0 S hgen (by
      intro x hx
      rw [zero_mul, sub_zero]
      have := same x hx
      omega) d
    simpa using ht
  · apply hn
    intro z
    have ht := extendParity B sym d 1 S hgen (by
      intro x hx
      rw [one_mul]
      have := same x hx
      rcases hunit x hx with hp | hq <;> omega) z
    simpa using ht

end

/-! ## The test for odd Euler characteristic -/

section

variable {A : Type*} [AddCommGroup A] (B : A →+ A →+ ℤ)
    (sym : ∀ x y, B x y = B y x)

include sym

lemma twistedIff {e s : ℤ} {d : A} (hm : mixed B)
    (hs : ¬ 2 ∣ s) (he : ¬ 2 ∣ e) :
    splitTest B e s d ↔ 4 ∣ 3*s + 2*e - B d d ∧ ¬ characteristic B d := by
  constructor
  · intro h
    exact ⟨squareModFour B sym h, fun hc => he (orientedParity B hc h)⟩
  · rintro ⟨h4,hn⟩
    obtain ⟨r,u,hr,hru,ho⟩ := oddDirection B sym hm (by omega) hn
    obtain ⟨p,hp,hp'⟩ := prescribedNorm B sym d r u hr hru ho (3*s+2*e) h4
    obtain ⟨q,hq,hq'⟩ := prescribedNorm B sym d r u hr hru ho (3*s-2*e) (by omega)
    exact (twoNorms B sym e s d).mpr ⟨p,q,hp,hq,hp',hq'⟩

end

/-! ## Blowing up an Enriques surface an odd number of times -/

lemma enriquesBlock (r : ℤ) (hr : ¬ 2 ∣ r) :
    splitTest (block r) (12+r) (-8-r) (0,0,1) := by
  obtain ⟨n,hn⟩ : 2 ∣ 11 + r := by omega
  refine ⟨(n,n+1,1),(-n,-(n+1),0),⟨0,?_⟩,?_,?_⟩
  · ext <;> simp
  · simp [block]
    linarith
  · simp [block]
    linarith

end

end OMA.S_mo_380890

open OMA.S_mo_380890

theorem OMA.solution : type_of% @OMA.S_mo_380890.main := by
  refine ⟨?_, fun r _ hr => enriquesBlock r hr⟩
  intro A _ B sym e s d
  refine ⟨twoNorms B sym e s d, fun h => orientedParity B h,
    ?_, fun hm hs he => twistedIff B sym hm hs he⟩
  intro hc hd hplane
  have make := exactSum B sym hc hd hplane
  refine ⟨⟨orientedParity B hc, ?_⟩, make⟩
  intro he
  obtain ⟨a,b,hab,hp,hq⟩ := make he
  exact ⟨a,b,⟨0,by simpa using hab⟩,hp,hq⟩
