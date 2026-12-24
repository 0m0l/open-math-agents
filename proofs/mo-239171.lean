import OMAStatements.S_mo_239171

/-!
Source: https://mathoverflow.net/questions/239171
Credit: @Cameron-Lyons (Codex)

For a stable orbit count pairs (i,x) with Frobenius x = i x, using a
transporter from a representative to x. The proof works with stabilizers.
Then use translation to compare the twisted fibers on the first factor.
Lift generators to prove finiteness of the pinching and recover every
point off its boundary by division. Finally use the section twice in
Leray and test every possible integral polynomial by additivity.
-/

namespace OMA.S_mo_239171
noncomputable section
open scoped Classical
open Polynomial



section Twists

variable {G A B : Type} [Group G] [MulAction G A]

private abbrev orb (G : Type) [Group G] {A : Type} [MulAction G A] (x : A) :=
  Quotient.mk (MulAction.orbitRel G A) x

private theorem orbEq {x y : A} :
    orb G x = orb G y ↔ ∃ i : G, i • y = x :=
  Quotient.eq.trans (MulAction.orbitRel_apply.trans MulAction.mem_orbit_iff)

private theorem chooseTrans (G : Type) [Group G] {A : Type} [MulAction G A] (x : A) :
    ∃ i : G, i • (orb G x).out = x :=
  orbEq.mp (Quotient.out_eq _).symm

private abbrev twist (fr : A ≃ A) (i : G) := {x : A // fr x = i • x}

/-- For a twisted pair (x,i) with F x = i x, choose t x carrying
the representative to x and retain the product i * t x.
Then x can be recovered by applying inverse Frobenius. -/
private def twistedEquiv (fr : A ≃ A) (h : ∀ i : G, ∀ x, fr (i • x) = i • fr x) :
    {ix : G × A // fr ix.2 = ix.1 • ix.2} ≃ rationalOrbits G fr × G := by
  choose t ht using (chooseTrans G (A := A))
  have pull : ∀ (o : rationalOrbits G fr) (i : G), orb G (fr.symm (i • o.val.out)) = o.val := by
    rintro ⟨o,x,hx,hy⟩ i
    change orb G x = o at hx
    change orb G (fr x) = o at hy
    change orb G (fr.symm (i • o.out)) = o
    have he : orb G (i • o.out) = orb G (fr x) := by
      rw [hy]
      exact (orbEq.mpr ⟨i,rfl⟩ : orb G (i • o.out) = orb G o.out).trans (Quotient.out_eq _)
    obtain ⟨j,hj⟩ := orbEq.mp he
    refine Eq.trans ?_ hx
    exact orbEq.mpr ⟨j,fr.injective (by rw [h,hj,Equiv.apply_symm_apply])⟩
  have move : ∀ x : A, (t x)⁻¹ • x = (orb G x).out :=
    fun x => by rw [inv_smul_eq_iff,ht]
  refine {
    toFun := fun ⟨⟨i,x⟩,hx⟩ =>
      (⟨orb G x,x,rfl,orbEq.mpr ⟨i,hx.symm⟩⟩,i * t x)
    invFun := fun ⟨o,i⟩ =>
      let x := fr.symm (i • o.val.out)
      ⟨(i * (t x)⁻¹, x), by
        change fr x = (i * (t x)⁻¹) • x
        rw [mul_smul,move,show orb G x = o.val from pull o i]
        exact fr.apply_symm_apply _⟩
    left_inv := ?_
    right_inv := ?_ }
  · rintro ⟨⟨i,x⟩,hx⟩
    change fr x = i • x at hx
    have he : fr.symm ((i * t x) • (orb G x).out) = x := by
      rw [mul_smul,ht,← hx,Equiv.symm_apply_apply]
    exact Subtype.ext (Prod.ext (by dsimp; rw [he, mul_inv_cancel_right]) he)
  · rintro ⟨o,i⟩
    exact Prod.ext (Subtype.ext (pull o i)) (by dsimp; rw [inv_mul_cancel_right])

private theorem orbitSum [Fintype G] [Fintype A] (fr : A ≃ A)
    (h : ∀ i : G, ∀ x, fr (i • x) = i • fr x) :
    ∑ i : G, Nat.card (twist fr i) = orbitCount G fr * Fintype.card G := by
  let e : {ix : G × A // fr ix.2 = ix.1 • ix.2} ≃ (Σ i : G, twist fr i) :=
    Equiv.subtypeProdEquivSigmaSubtype fun i x => fr x = i • x
  have he := Nat.card_congr (e.symm.trans (twistedEquiv fr h))
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := G),Nat.card_eq_fintype_card,
    Fintype.card_sigma] at he
  simpa only [orbitCount,Nat.card_eq_fintype_card] using he

private def prodTwist [MulAction G B] (f : A ≃ A) (g : B ≃ B) (i : G) :
    twist (f.prodCongr g) i ≃ twist f i × twist g i where
  toFun := fun ⟨⟨x,y⟩,h⟩ =>
    (⟨x,congrArg Prod.fst h⟩, ⟨y,congrArg Prod.snd h⟩)
  invFun := fun ⟨⟨x,hx⟩,⟨y,hy⟩⟩ => ⟨(x,y),Prod.ext hx hy⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

variable [AddCommGroup A] [MulAction G B] (c : Cover G A B)

private def langTwist (i : G) : twist c.f.toEquiv i ≃ {x : A // c.f x = x} := by
  let a := (c.lang i).choose
  have ha : c.f a = i • a := (c.lang i).choose_spec
  refine {
    toFun := fun ⟨x,hx⟩ => ⟨x-a,?_⟩
    invFun := fun ⟨x,hx⟩ => ⟨a+x,?_⟩
    left_inv := ?_, right_inv := ?_ }
  · change c.f x = i • x at hx
    rw [map_sub,hx,ha]
    have hh := c.translate i a (x-a)
    rw [show a+(x-a) = x by abel] at hh
    rw [hh]; abel
  · change c.f (a+x) = i • (a+x)
    rw [map_add,ha,hx,c.translate]
  · exact fun x => Subtype.ext (by dsimp; abel)
  · exact fun x => Subtype.ext (by dsimp; abel)

private theorem diagonalCount [Fintype G] [Fintype A] [Fintype B] :
    orbitCount G (c.f.toEquiv.prodCongr c.g) =
      orbitCount G c.f.toEquiv * orbitCount G c.g := by
  let m := Nat.card {x : A // c.f x = x}
  have same : ∀ i : G, Nat.card (twist c.f.toEquiv i) = m :=
    fun i => Nat.card_congr (langTwist c i)
  have ha : orbitCount G c.f.toEquiv = m := by
    apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := G))
    rw [← orbitSum c.f.toEquiv c.left]
    simp only [same,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_comm]
  have hc : ∀ i : G, ∀ x, (c.f.toEquiv.prodCongr c.g) (i • x) =
      i • (c.f.toEquiv.prodCongr c.g) x :=
    fun i x => Prod.ext (c.left i x.1) (c.right i x.2)
  apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := G))
  rw [ha,mul_assoc,← orbitSum c.g c.right,← orbitSum _ hc,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.card_congr (prodTwist _ _ i),Nat.card_prod,same]

end Twists

section Pinch

variable {D A : Type} [CommRing D] [CommRing A] (f : D →ₐ[ℤ] A)
  (B : Subalgebra ℤ A) (hf : Function.Surjective f)

include hf in
private theorem finiteExtension [Module.Finite B A] : Module.Finite (pinch f B) D := by
  obtain ⟨s,hfin,hs⟩ := Submodule.fg_def.mp (Module.Finite.fg_top (R := B) (M := A))
  choose l hl using hf
  let G := insert (1:D) (l '' s)
  let N := Submodule.span (pinch f B) G
  have lift : ∀ a : A, ∃ x ∈ N, f x = a := by
    intro a
    have ha : a ∈ Submodule.span B s := hs.symm ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem a h =>
      exact ⟨l a, Submodule.subset_span (Set.mem_insert_of_mem _ ⟨a,h,rfl⟩), hl a⟩
    | zero => exact ⟨0,N.zero_mem,map_zero f⟩
    | add x y _ _ hx hy =>
      obtain ⟨u,hu,rfl⟩ := hx
      obtain ⟨v,hv,rfl⟩ := hy
      exact ⟨u+v,N.add_mem hu hv,map_add f u v⟩
    | smul a x _ hx =>
      obtain ⟨u,hu,rfl⟩ := hx
      let b : pinch f B := ⟨l a, by
        change f (l a) ∈ B
        rw [hl]
        exact a.property⟩
      refine ⟨b • u,N.smul_mem b hu,?_⟩
      change f (l a * u) = a.val * f u
      rw [map_mul,hl]
  refine ⟨Submodule.fg_def.mpr ⟨G,(hfin.image l).insert 1,?_⟩⟩
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨u,hu,he⟩ := lift (f x)
  let a : pinch f B := ⟨x-u,by
    change f (x-u) ∈ B
    rw [map_sub,he,sub_self]
    exact B.zero_mem⟩
  have hn : (1:D) ∈ N := Submodule.subset_span (Set.mem_insert _ _)
  have hm : (x-u) * 1 ∈ N := N.smul_mem a hn
  simpa only [mul_one,sub_add_cancel] using N.add_mem hm hu

include hf in
private theorem finitePinch [Module.Finite B A] [Algebra.FiniteType ℤ D] :
    Algebra.FiniteType ℤ (pinch f B) := by
  have := finiteExtension f B hf
  exact ⟨fg_of_fg_of_fg ℤ (pinch f B) D Algebra.FiniteType.out Module.Finite.fg_top
    Subtype.val_injective⟩

private def boundary : pinch f B →+* B :=
  (f.toRingHom.comp (pinch f B).val.toRingHom).codRestrict B (fun x => x.property)

include hf in
private theorem ontoBoundary : Function.Surjective (boundary f B) := by
  intro b
  obtain ⟨d,hd⟩ := hf b.val
  have hm : f d ∈ B := hd.symm ▸ b.property
  exact ⟨⟨d,hm⟩,Subtype.ext hd⟩

private theorem off {R S K : Type} [CommRing R] [CommRing S] [Field K]
    {g : R →+* S} {x : R →+* K} :
    (¬RingHom.ker g ≤ RingHom.ker x) ↔ ∃ a, g a = 0 ∧ x a ≠ 0 := by
  simp only [SetLike.le_def,RingHom.mem_ker]
  push Not
  rfl

variable {K : Type} [Field K]

private def restrictPt (x : openPts f.toRingHom K) : openPts (boundary f B) K := by
  refine ⟨x.val.comp (pinch f B).val.toRingHom,off.mpr ?_⟩
  obtain ⟨d,hd,hv⟩ := off.mp x.property
  change f d = 0 at hd
  let s : pinch f B := ⟨d,show f d ∈ B by rw [hd]; exact B.zero_mem⟩
  exact ⟨s,Subtype.ext hd,hv⟩

private def times (s : pinch f B) (hs : f s = 0) (d : D) : pinch f B :=
  ⟨s.val*d, by
    change f (s.val*d) ∈ B
    rw [map_mul,hs,zero_mul]
    exact B.zero_mem⟩

private theorem restrictInj : Function.Injective (restrictPt f B (K := K)) := by
  intro x y h
  have he : ∀ s : pinch f B, x.val s = y.val s :=
    fun s => congrArg (fun z : openPts (boundary f B) K => z.val s) h
  obtain ⟨s,hs,hv⟩ := off.mp (restrictPt f B x).property
  have hz : f s = 0 := congrArg Subtype.val hs
  apply Subtype.ext
  apply RingHom.ext
  intro d
  have eq : x.val (s.val*d) = y.val (s.val*d) := he (times f B s hz d)
  rw [map_mul,map_mul,← he s] at eq
  exact mul_left_cancel₀ hv eq

private theorem restrictSurj : Function.Surjective (restrictPt f B (K := K)) := by
  intro y
  obtain ⟨s,hs,hv⟩ := off.mp y.property
  have hz : f s = 0 := congrArg Subtype.val hs
  let t := times f B s hz
  have eq (a b : D) : t (a*b) * s = t a * t b :=
    Subtype.ext (show s.val*(a*b)*s.val = s.val*a*(s.val*b) by ring)
  let x : D →+* K :=
    { toFun := fun d => y.val (t d) / y.val s
      map_one' := by
        rw [show t 1 = s by exact Subtype.ext (mul_one _), div_self hv]
      map_zero' := by
        rw [show t 0 = 0 by exact Subtype.ext (mul_zero _),map_zero,zero_div]
      map_add' := by
        intro a b
        rw [show t (a+b) = t a + t b by exact Subtype.ext (mul_add _ _ _),map_add,add_div]
      map_mul' := by
        intro a b
        rw [div_mul_div_comm]
        have he := congrArg y.val (eq a b)
        rw [map_mul,map_mul] at he
        rw [← he]
        exact (mul_div_mul_right _ _ hv).symm }
  have he : ∀ b : pinch f B, x b = y.val b := by
    intro b
    change y.val (t b) / y.val s = y.val b
    rw [show t b = s*b from rfl,map_mul]
    exact mul_div_cancel_left₀ _ hv
  exact ⟨⟨x,off.mpr ⟨s.val,hz,by rw [he]; exact hv⟩⟩,Subtype.ext (RingHom.ext he)⟩

end Pinch

section Points

private theorem cardSpace (K : Type) [Field K] [Finite K] (n : ℕ) :
    Nat.card (pts (space n) K) = Nat.card K ^ n := by
  rw [Nat.card_congr (MvPolynomial.homEquiv (σ := Fin n) (S := K)),Nat.card_fun,Nat.card_fin]

private theorem finitePts (K : Type) [Field K] [Finite K] (A : Type) [CommRing A]
    [h : Algebra.FiniteType ℤ A] : Finite (pts A K) := by
  obtain ⟨n,f,hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp h
  have : Finite (pts (space n) K) :=
    Finite.of_equiv (Fin n → K) MvPolynomial.homEquiv.symm
  refine Finite.of_injective (fun x : pts A K => x.comp f.toRingHom) ?_
  intro x y e
  apply RingHom.ext
  intro a
  obtain ⟨d,rfl⟩ := hf a
  exact DFunLike.congr_fun e d

private theorem closedOpen {A R : Type} [CommRing A] [CommRing R]
    (f : R →+* A) (h : Function.Surjective f)
    (K : Type) [Field K] [Finite (pts R K)] :
    Nat.card (pts R K) = Nat.card (pts A K) + Nat.card (openPts f K) := by
  let p := fun x : pts R K => RingHom.ker f ≤ RingHom.ker x
  rw [← Nat.card_congr (Equiv.sumCompl p), Nat.card_sum,
    Nat.card_congr (RingHom.liftOfSurjective f h (C := K))]

private theorem embed {A : Type} [CommRing A] (h : Algebra.FiniteType ℤ A) (n : ℕ) :
    ∃ m > n, ∃ g : space m →+* A, Function.Surjective g := by
  obtain ⟨k,u,hu⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp h
  let m := n+k+1
  let i : Fin k → Fin m := Fin.castLE (by unfold m; omega)
  let w : Fin m → space k := fun a => if h : a.val < k then MvPolynomial.X ⟨a.val,h⟩ else 0
  have he : w ∘ i = MvPolynomial.X := by
    funext j
    simp only [Function.comp_apply,w,i,Fin.val_castLE,dif_pos j.isLt,Fin.eta]
  refine ⟨m,by unfold m; omega,(u.comp (MvPolynomial.aeval w)).toRingHom,?_⟩
  intro a
  obtain ⟨x,rfl⟩ := hu a
  refine ⟨MvPolynomial.rename i x,?_⟩
  change u (MvPolynomial.aeval w (MvPolynomial.rename i x)) = u x
  rw [MvPolynomial.aeval_rename,he, MvPolynomial.aeval_X_left_apply]

private theorem spaceFinite (n : ℕ) : Algebra.FiniteType ℤ (space n) :=
  Algebra.FiniteType.iff_quotient_mvPolynomial''.mpr ⟨n,AlgHom.id ℤ (space n),Function.surjective_id⟩

private theorem numericalOpen {A : Type} [CommRing A] {m n : ℕ}
    (f : space n →ₐ[ℤ] A) (B : Subalgebra ℤ A) (hf : Function.Surjective f)
    [Module.Finite B A] (g : space m →+* pinch f B) (hg : Function.Surjective g)
    (K : Type) [Field K] [Finite K] :
    Nat.card (openPts g K) + Nat.card K ^ n + Nat.card (pts B K) =
      Nat.card K ^ m + Nat.card (pts A K) := by
  have hp := @finitePinch _ _ _ _ f B hf _ (spaceFinite n)
  have := @finitePts K _ _ (space n) _ (spaceFinite n)
  have := @finitePts K _ _ (space m) _ (spaceFinite m)
  have := finitePts K (pinch f B)
  have hb := closedOpen (boundary f B) (ontoBoundary f B hf) K
  have h0 := closedOpen f.toRingHom hf K
  have h1 := closedOpen g hg K
  have he := Nat.card_congr (Equiv.ofBijective (restrictPt f B (K := K))
    ⟨restrictInj f B,restrictSurj f B⟩)
  rw [cardSpace] at h0 h1
  omega

end Points

section Test

variable {l : ℕ} [Fact l.Prime] {G V W U : Type}
  [Group G] [AddCommGroup V] [Module (ZMod l) V] [DistribMulAction G V]
  [AddCommGroup W] [Module (ZMod l) W] [AddCommGroup U] [Module (ZMod l) U]
  [Finite V] [FiniteDimensional (ZMod l) V] [FiniteDimensional (ZMod l) W]

private theorem extra (a : LowDegree l G V W U) (hg : Nat.card G = l)
    (hv : Module.finrank (ZMod l) V = 2) : 2 < Module.finrank (ZMod l) W := by
  have hp : IsPGroup l G := IsPGroup.of_card (n := 1) (by rw [pow_one,hg])
  have hd : l ∣ Nat.card V := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod l),Nat.card_zmod,hv,pow_two]
    exact dvd_mul_right _ _
  have hz : (0:V) ∈ MulAction.fixedPoints G V :=
    MulAction.mem_fixedPoints.mpr (fun i => smul_zero i)
  obtain ⟨v,hm,hne⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point V hd hz
  let u : MulAction.fixedPoints G V := ⟨v,hm⟩
  have he : a.d u = 0 := a.second.injective ((a.differential u).trans (map_zero _).symm)
  obtain ⟨w,hw⟩ := a.lift u he
  have ht : LinearMap.range a.pull < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun ht => hne ?_
    have hmem : w ∈ LinearMap.range a.pull := by rw [ht]; trivial
    obtain ⟨x,hx⟩ := hmem
    exact (a.vanish x).symm.trans ((congrArg a.res hx).trans hw)
  have hlt := Submodule.finrank_lt_finrank_of_lt ht
  rw [LinearMap.finrank_range_of_inj a.first.injective,Module.finrank_pi,
    Fintype.card_fin,finrank_top] at hlt
  exact hlt

private theorem excludes {R : Type} [CommRing R] (L S T B F : R) (m n r : ℕ) (hr : r > 0)
    (μ : R →+ ℤ) (hpow : ∀ i : ℕ, μ (L^i) = 0)
    (a : LowDegree l G V W U) (hg : Nat.card G = l)
    (hv : Module.finrank (ZMod l) V = 2)
    (hS : μ S = Module.finrank (ZMod l) W) (hT : μ T = 2) :
    ¬ virtualTate L (openClass L S T B F m n r) := by
  rintro ⟨p,hp⟩
  have kill : ∀ q : ℤ[X], μ (q.eval₂ (Int.castRingHom R) L) = 0 := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q h k => rw [eval₂_add,map_add,h,k,zero_add]
    | monomial n a =>
      rw [eval₂_monomial,Int.coe_castRingHom,← zsmul_eq_mul,map_zsmul,hpow,smul_zero]
  have he := kill p
  rw [hp] at he
  have hb : (2 : ℤ) < Module.finrank (ZMod l) W := by exact_mod_cast extra a hg hv
  have pos := mul_pos (show (0:ℤ) < r by exact_mod_cast hr) (sub_pos.mpr hb)
  simp only [openClass,affinePieces,map_sub,map_add,map_nsmul,hpow,hS,hT] at he
  simp only [nsmul_eq_mul] at he
  linarith only [he,pos]

end Test

private theorem balanced {A : Type} [CommRing A] {B : Subalgebra ℤ A}
    (h : counts B) (K : Type) [Field K] [Finite K] :
    Nat.card (pts A K) = Nat.card (pts B K) := by
  rcases h K with ⟨_,_,_⟩ | ⟨G,E,F,_,_,_,_,_,_,_,c,_,_,⟨e₁⟩,⟨e₂⟩⟩
  · exact Nat.card_congr (Equiv.equivOfIsEmpty _ _)
  · have he := diagonalCount c
    unfold orbitCount at he
    rw [Nat.card_congr e₁,Nat.card_congr e₂,Nat.card_prod,Nat.card_prod,Nat.card_prod,he]

private theorem pointValue {A : Type} [CommRing A] {m n : ℕ}
    (f : space n →ₐ[ℤ] A) (B : Subalgebra ℤ A) (hf : Function.Surjective f)
    [Module.Finite B A] (g : space m →+* pinch f B) (hg : Function.Surjective g)
    (h : counts B) (K : Type) [Field K] [Finite K] :
    (Nat.card (openPts g K) : ℤ) = (countPolynomial m n).eval (Nat.card K : ℤ) := by
  have he := numericalOpen f B hf g hg K
  rw [balanced h K] at he
  have he' := Nat.add_right_cancel he
  rw [countPolynomial,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_pow,Polynomial.eval_X]
  exact eq_sub_of_add_eq (by exact_mod_cast he')

private theorem classFormula {K : Type} [Field K]
    {A : Type} [CommRing A] {n : ℕ}
    (f : space n →ₐ[ℤ] A) (C : Subalgebra ℤ A) [Module.Finite C A]
    (hf : Function.Surjective f) {R : Type} [CommRing R] (t : Scissors R)
    (h : chart K C t) (m : ℕ) :
    ¬ virtualTate t.L (t.value (space m) - t.value (pinch f C)) := by
  have hft := @finitePinch _ _ _ _ f C hf _ (spaceFinite n)
  have hcut := @Scissors.cut R _ t _ _ _ _ _ _ _ _ hft (spaceFinite n)
    (boundary f C) f.toRingHom (pinch f C).val.toRingHom
    (ontoBoundary f C hf) hf Subtype.val_injective (by
      intro d
      constructor
      · intro hd
        change f d = 0 at hd
        exact ⟨⟨d, show f d ∈ C by rw [hd]; exact C.zero_mem⟩, Subtype.ext hd, rfl⟩
      · rintro ⟨a,ha,rfl⟩
        exact congrArg Subtype.val ha)
  obtain ⟨S,T,B,F,P,μ,l,_,G,V,W,U,_,_,_,_,_,_,_,_,_,_,_,_,ha,hc,hzero,hs,hm,
    ⟨a⟩,hg,hv,hS,hT⟩ := h
  have hpow : ∀ i, μ (t.L ^ (i:ℕ)) = 0 := by
    rintro (_|i)
    · rw [pow_zero,← hzero,hm]
    · have hh := hm (i+1)
      rw [hs,map_add,hm,zero_add] at hh
      exact hh
  have eq : t.value (space m) - t.value (pinch f C) = openClass t.L S T B F m n (copies K) := by
    rw [t.spaceValue]
    rw [ha,hc,t.spaceValue] at hcut
    unfold openClass
    rw [sub_eq_iff_eq_add.mp hcut]
  rw [eq]
  have hr : 0 < copies K := by unfold copies; split <;> decide
  exact excludes t.L S T B F m n (copies K) hr μ hpow a hg hv hS hT

theorem pinching :
    ∀ {A : Type} [CommRing A] [Algebra.FiniteType ℤ A]
      (C : Subalgebra ℤ A) [Module.Finite C A]
      (R : Type → Type) [∀ K, CommRing (R K)]
      (t : ∀ (K : Type) [Field K] [Finite K], Scissors (R K)),
      counts C → (∀ (K : Type) [Field K] [Finite K], chart K C (t K)) →
      ∃ n m : ℕ, n < m ∧ ∃ f : space n →ₐ[ℤ] A, Function.Surjective f ∧
        ∃ g : space m →+* pinch f C, Function.Surjective g ∧
        ∀ (K : Type) [Field K] [Finite K],
          (Nat.card (openPts g K) : ℤ) = (countPolynomial m n).eval (Nat.card K : ℤ) ∧
          ¬ virtualTate (t K).L ((t K).value (space m) - (t K).value (pinch f C)) := by
  intro A _ hA C _ R _ t h ht
  obtain ⟨n,f,hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hA
  obtain ⟨m,hm,g,hg⟩ := embed (@finitePinch _ _ _ _ f C hf _ (spaceFinite n)) n
  refine ⟨n,m,hm,f,hf,g,hg,?_⟩
  intro K _ _
  exact ⟨pointValue f C hf g hg h K,classFormula f C hf (t K) (ht K) m⟩

end
end OMA.S_mo_239171

open OMA.S_mo_239171

theorem OMA.solution : type_of% @OMA.S_mo_239171.main := by
  exact pinching
