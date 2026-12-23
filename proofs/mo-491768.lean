import OMAStatements.S_mo_491768

/-!
# A two-invariant classification at every prime
Source: https://mathoverflow.net/questions/491768/e-infinity-structures-on-cochain-complexes-of-2-complexes
Credit: @Cameron-Lyons

For a finite connected CW complex X of dimension at most two and a
prime p, a complete invariant of the E-infinity algebra C*(X, F_p) is

  ( Euler characteristic, pro-p completion of the fundamental group ).

One can replace the second entry by the set of finite p-group
quotients up to isomorphism. There is no nilpotence restriction on X.

Geometric and homological interpretation of the Lean theorem

Collapse a maximal tree. The presentation complex for r generators
and m relations is a double mapping cylinder up to homotopy. Use a
bouquet on r+m letters mapping to two bouquets on r letters. Both
maps fix the first r, and on the extra letters use the trivial words
on one side and the relators on the other. Collapsing the common
basepoint interval gives precisely the required attaching disks up
to the cylinder on the original bouquet. For equal Euler
characteristics one can arrange equal r and m by adding cancelling
generator-relator pairs. Replace each bouquet by the classifying
space of its discrete free group, functorially for these word maps.

Now pass to the free pro-p groups and use continuous mod-p bar
cochains. This does not change the E-infinity algebra. Indeed
restriction to the discrete free group is a quasi-isomorphism:
degree one on both sides consists of arbitrary assignments of mod-p
values to generators, degree zero of constants, and higher cohomology
vanishes by cohomological dimension one (trivial groups are immediate).
On the double cylinder the same follows by the exact sequence for
gluing the two ends to the middle along two copies of the source.
Restriction from the middle to those two copies is degreewise onto.
The middle retracts simplicially to a copy of the source, also for
continuous cochains. All comparisons come from cosimplicial algebras,
so normalization is functorially E-infinity via the Eilenberg-Zilber
operad. Equivalently, continuous cochains are the filtered union of
the ordinary ones pulled back from finite quotients. The Lean model
uses homogeneous tuples modulo simultaneous left translation.

For F free pro-p on the generators, put G = F/N with N the closed
normal closure of the relators. The map to F × F from the enlarged
free group has image exactly F ×_G F. Its compact image contains the
diagonal and each (1,relator), so contains 1 × N. This proves the
condition presents. The hypotheses frame are ordinary free pro-p
facts. Continuous substitutions exist by freeness, finite quotients
separate, and the quotient by the closed subgroup of p-th powers
and commutators is the elementary vector space on the generators.
This subgroup is fully invariant. Every proper closed subgroup
has proper image in a finite p-quotient, hence is contained in a
subgroup of index p, so the vector quotient detects generation.

Lean proves that two maps out of one such free group with equal
image differ by a continuous automorphism of the source. First
apply this to the quotient maps, identifying the two base groups.
Then apply it to the two paired maps onto the same fiber product.
The resulting changes of variables give an actual isomorphism on
the cosimplicial cochain model. The converse for the group diagrams
is checked too. The geometric comparison above and the following
necessity and counterexample arguments are mathematical explanations
outside the formal theorem.

Necessity. Extend scalars to the algebraic closure of F_p, which
commutes up to quasi-isomorphism with cochains of a finite complex.
For every finite p-group P, the derived E-infinity maps from cochains
on BP to those on X then recover [X,BP], naturally in P. This uses
Mandell's derived adjunction and resolvability of BP only, not of X
(E-infinity algebras and p-adic homotopy theory, sections 1 and 4).
In Hom(pi_1 X,P) modulo conjugacy, surjections are exactly the classes
outside the union of images from proper subgroups. A finitely generated
profinite group is determined by its finite quotients. Indeed compatible
surjections exist by compactness of the finite sets of surjections to
finite levels, and a surjective endomorphism is injective by the
finite-test argument used below. Euler characteristic is immediate.

Why ordinary positive-degree Massey and cup products do not suffice.
Over F_3 compare four generators x,y,z,w and one relator, either
[x,y][z,w] or x^9[x,y][z,w]. The cup pairing into one-dimensional H²
is symplectic in both cases by the degree-two Magnus coefficients,
or by pinching off the ninth-power disk. But the numbers of maps
to the cyclic group of order 27 are 27^4 and 9 times 27^3.

Here is the complete ordinary Massey-product check, including zero
inputs. With H¹ symplectic of dimension four and H² the top group of
dimension one, all consecutive cups must vanish. This also suffices.
For degree-one strings cut at zero inputs, setting crossing entries
of the defining system to zero. On a nonzero block build the rows
from bottom to top and within each row from left to right, including
a primitive for the final obstruction. For length at least three,
changing the preceding entry in that row by a cocycle alters the
obstruction by its cup with the last input of the interval. This is
surjective, and changes no earlier equation. Intervals with an input
of degree at least two have obstructions above degree two, hence
cause no further conditions and give zero in that target.

For a defined product of degree-one inputs of length n at least three
any nonzero endpoint gives every value by the outer indeterminacy.
If both endpoints vanish, a triple has value zero only. For n at
least four, index the defining system from 0 to n with input a_i in
position (i−1,i). Set the endpoint representatives to zero and fill
the inner block by the construction above. Choose a class c orthogonal
to a_3 outside the span of a_2, and d orthogonal to a_2 with c cup d
any desired value. Use c in position (0,2) and d in (2,n). Continue
row 0 through n−1 by the block procedure, stopping at the first zero
from a_3 onward. Set entries (i,n) for i>2 to zero. Entry (1,n)
only requires a primitive of a_2 cup d. The remaining top class is
c cup d up to sign. Thus even the full value sets are identical.
-/

namespace OMA.S_mo_491768

open Set Function LinearMap
open scoped Classical

noncomputable section

/-! ## A common transversal for two quotient maps -/

section

variable {K U V : Type} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V]

def clean (f : U →ₗ[K] V) (W : Submodule K U) :=
  ∀ x ∈ W, f x = 0 → x = 0

lemma clean.inj {f : U →ₗ[K] V} {W : Submodule K U} (h : clean f W) :
    Injective (f.domRestrict W) := by
  intro x y he
  exact Subtype.ext (sub_eq_zero.mp (h (x.val-y.val) (W.sub_mem x.property y.property)
    (by rw [map_sub]; exact sub_eq_zero.mpr he)))

lemma extendClean {f : U →ₗ[K] V} {W : Submodule K U} (h : clean f W)
    {z : U} (hz : f z ∉ W.map f) : clean f (W ⊔ Submodule.span K {z}) := by
  intro x hx he
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [map_add,map_smul] at he
  by_cases ha : a = 0
  · rw [ha,zero_smul,add_zero] at he ⊢
    exact h _ hu he
  exfalso
  apply hz
  apply ((W.map f).smul_mem_iff ha).mp
  rw [eq_neg_of_add_eq_zero_right he]
  exact (W.map f).neg_mem (Submodule.mem_map_of_mem hu)

lemma ontoTogether {V : Type} [Finite V] {T : Type} {a b : T → V}
    (ha : Bijective a) (hb : Injective b) : Surjective b := by
  let e := Equiv.ofBijective a ha
  intro v
  obtain ⟨w,hw⟩ := Finite.surjective_of_injective (hb.comp e.symm.injective) v
  exact ⟨e.symm w,hw⟩

end

section

variable {K U V : Type} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V]

lemma avoidMap (f : U →ₗ[K] V) (hf : Surjective f) (W : Submodule K U)
    (h : ¬Surjective (f.domRestrict W)) : ∃ x, f x ∉ W.map f := by
  by_contra! hh
  apply h
  intro v
  obtain ⟨x,rfl⟩ := hf v
  obtain ⟨z,hz,he⟩ := hh x
  exact ⟨⟨z,hz⟩,he⟩

lemma avoidBoth (f g : U →ₗ[K] V) (W : Submodule K U)
    (h₁ : ∃ x, f x ∉ W.map f) (h₂ : ∃ y, g y ∉ W.map g) :
    ∃ z, f z ∉ W.map f ∧ g z ∉ W.map g := by
  obtain ⟨x,hx⟩ := h₁
  obtain ⟨y,hy⟩ := h₂
  by_cases ha : g x ∈ W.map g
  · by_cases hb : f y ∈ W.map f
    · refine ⟨x+y, ?_, ?_⟩
      · rw [map_add]
        exact fun h => hx (by simpa using (W.map f).sub_mem h hb)
      · rw [map_add]
        exact fun h => hy (by simpa using (W.map g).sub_mem h ha)
    · exact ⟨y,hb,hy⟩
  · exact ⟨x,hx,ha⟩

end

section

variable {K U V : Type} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V]

lemma commonSection [Finite U] [Finite V] (f g : U →ₗ[K] V)
    (hf : Surjective f) (hg : Surjective g) :
    ∃ e : V ≃ₗ[K] V, ∀ x, ∃ u, f u = x ∧ g u = e x := by
  let good := {W : Submodule K U | clean f W ∧ clean g W}
  have hne : good.Nonempty := by
    refine ⟨⊥,?_,?_⟩ <;> intro x hx _ <;> exact (Submodule.mem_bot K).mp hx
  obtain ⟨W,⟨ha,hb⟩,hm⟩ := (Set.toFinite good).exists_maximal hne
  have hs : Surjective (f.domRestrict W) := by
    by_contra h
    have h' : ¬Surjective (g.domRestrict W) := fun ht => h (ontoTogether ⟨hb.inj,ht⟩ ha.inj)
    obtain ⟨z,hz,hz'⟩ := avoidBoth f g W (avoidMap f hf W h) (avoidMap g hg W h')
    have hh : W ⊔ Submodule.span K {z} ≤ W :=
      hm (show W ⊔ Submodule.span K {z} ∈ good from
        ⟨extendClean ha hz,extendClean hb hz'⟩) le_sup_left
    exact hz (Submodule.mem_map_of_mem (hh
      (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton z)))))
  let e := LinearEquiv.ofBijective (f.domRestrict W) ⟨ha.inj,hs⟩
  let d := LinearEquiv.ofBijective (g.domRestrict W)
    ⟨hb.inj,ontoTogether ⟨ha.inj,hs⟩ hb.inj⟩
  exact ⟨e.symm.trans d,fun x => ⟨(e.symm x).val,e.apply_symm_apply x,rfl⟩⟩

end

/-! ## Frattini coordinates of a pair of maps -/

section

variable {p n : ℕ} {A B : Type} [Group A] [Group B]

lemma powerWord (w : A → Coord p n) (hw : ∀ x y, w (x*y) = w x+w y) (x : A) (k : ℕ) :
    w (x^k) = k • w x := by
  induction k with
  | zero =>
    have h := hw 1 1
    rw [one_mul] at h
    simp only [pow_zero, zero_smul]
    exact add_left_cancel (show w 1+w 1 = w 1+0 by rw [add_zero,← h])
  | succ k ih => rw [pow_succ,hw,ih,add_smul,one_smul]

def paired [Fact p.Prime] (f g : A →* B) (w : A → Coord p n)
    (hw : ∀ x y, w (x*y) = w x+w y) : Submodule (ZMod p) (Coord p n × Coord p n) where
  carrier := {z | ∃ x y, f x = g y ∧ w x = z.1 ∧ w y = z.2}
  add_mem' := by
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨x,y,hxy,rfl,rfl⟩ ⟨s,t,hst,rfl,rfl⟩
    refine ⟨x*s,y*t,?_,hw x s,hw y t⟩
    rw [map_mul,map_mul,hxy,hst]
  zero_mem' := by
    have h1 : w 1 = 0 := by simpa using powerWord w hw 1 0
    exact ⟨1,1,by simp,h1,h1⟩
  smul_mem' := by
    rintro k z ⟨x,y,hxy,hx,hy⟩
    refine ⟨x^k.val,y^k.val,by rw [map_pow,map_pow,hxy],?_,?_⟩
    · change w (x^k.val) = k • z.1
      rw [powerWord w hw,← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val,hx]
    · change w (y^k.val) = k • z.2
      rw [powerWord w hw,← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val,hy]

end

section

variable {p n : ℕ} {A B : Type} [Group A] [Group B]

lemma compatible [Fact p.Prime] (f g : A →* B) (he : Set.range f = Set.range g)
    (k : A →* A) (hk : ∀ x, g (k x) = f x)
    (w : A → Coord p n) (hw : ∀ x y, w (x*y) = w x+w y) (hs : Surjective w)
    (hc : ∀ x y, w x = w y → w (k x) = w (k y)) :
    ∃ e : Coord p n ≃ₗ[ZMod p] Coord p n, ∀ x : A, ∃ y, f x = g y ∧ w y = e (w x) := by
  let R := paired f g w hw
  let a := (LinearMap.fst (ZMod p) (Coord p n) (Coord p n)).domRestrict R
  let b := (LinearMap.snd (ZMod p) (Coord p n) (Coord p n)).domRestrict R
  have ha : Surjective a := by
    intro v
    obtain ⟨x,rfl⟩ := hs v
    obtain ⟨y,hy⟩ := show f x ∈ Set.range g by rw [← he]; exact ⟨x,rfl⟩
    exact ⟨⟨(w x,w y),x,y,hy.symm,rfl,rfl⟩,rfl⟩
  have hb : Surjective b := by
    intro v
    obtain ⟨y,rfl⟩ := hs v
    obtain ⟨x,hx⟩ := show g y ∈ Set.range f by rw [he]; exact ⟨y,rfl⟩
    exact ⟨⟨(w x,w y),x,y,hx,rfl,rfl⟩,rfl⟩
  obtain ⟨e,h⟩ := commonSection a b ha hb
  refine ⟨e,fun x => ?_⟩
  obtain ⟨z,hz,hy⟩ := h (w x)
  obtain ⟨u,v,huv,hu,hv⟩ := z.property
  have hwu : w u = w x := hu.trans hz
  refine ⟨k x * (k u)⁻¹ * v,?_,?_⟩
  · rw [map_mul,map_mul,map_inv,hk,hk,huv,inv_mul_cancel_right]
  · have h0 : w 1 = 0 := by simpa using powerWord w hw 1 0
    have hz' : w (k x)+w (k u)⁻¹ = 0 := by
      rw [← hc u x hwu,← hw,mul_inv_cancel,h0]
    rw [hw,hw,hz',zero_add,hv]
    exact hy

end

/-! ## A finite-test proof of Hopficity -/

section

variable {p n : ℕ} {A B : Type} [Group A] [Group B]

lemma agree [TopologicalSpace A] [TopologicalSpace B] [T2Space B]
    {a : Fin n → A} (ha : Dense (Subgroup.closure (Set.range a) : Set A))
    (f g : A →* B) (hf : Continuous f) (hg : Continuous g)
    (he : ∀ i, f (a i) = g (a i)) : f = g := by
  have hsub : Subgroup.closure (Set.range a) ≤ f.eqLocus g := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact he i
  have h : Set.EqOn f g (Subgroup.closure (Set.range a) : Set A) := fun _ hx => hsub hx
  exact MonoidHom.ext fun x => h.closure hf hg (ha x)

lemma factorFinite [TopologicalSpace A] [TopologicalSpace B] [T2Space B] [Finite B]
    {a : Fin n → A} (ha : Dense (Subgroup.closure (Set.range a) : Set A))
    (s : A →* A) (hs : Continuous s) (ho : Surjective s)
    (e : A →* B) (he : Continuous e) : ∃ h : A →* B, h.comp s = e := by
  let M := {h : A →* B // Continuous h}
  have : Finite M := Finite.of_injective (fun h : M => fun i => h.val (a i))
    (by
      intro h k hk
      exact Subtype.ext (agree ha h.val k.val h.property k.property (congrFun hk)))
  let T : M → M := fun h => ⟨h.val.comp s,h.property.comp hs⟩
  have hi : Injective T := by
    intro h k hk
    apply Subtype.ext
    apply MonoidHom.ext
    intro y
    obtain ⟨x,rfl⟩ := ho y
    exact DFunLike.congr_fun (congrArg Subtype.val hk) x
  obtain ⟨h,hh⟩ := Finite.surjective_of_injective hi ⟨e,he⟩
  exact ⟨h.val,congrArg Subtype.val hh⟩

end

section

variable {p n : ℕ} {A B : Type} [Group A] [Group B]

lemma liftCoordinates [Fact p.Prime] (w : A → Coord p n)
    (hw : ∀ x y, w (x*y) = w x + w y) (a : Fin n → A)
    (e : Coord p n ≃ₗ[ZMod p] Coord p n)
    (s : A →* A) (he : ∀ i, w (s (a i)) = e (w (a i))) :
    ∀ x ∈ Subgroup.closure (Set.range a), w (s x) = e (w x) := by
  have ho : w 1 = 0 := by simpa using powerWord w hw 1 0
  have hi (x : A) : w x⁻¹ = - w x := by
    apply eq_neg_of_add_eq_zero_left
    rw [← hw, inv_mul_cancel, ho]
  intro x hx
  induction hx using Subgroup.closure_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx; exact he i
  | one => rw [map_one,ho,map_zero]
  | mul x y _ _ hx hy => rw [map_mul,hw,hx,hy,hw,map_add]
  | inv x _ hx => rw [map_inv,hi,hx,hi,map_neg]

end

/-! ## Changing generators without changing their images -/

section

variable {p n : ℕ} {A B : Type} [Group A] [Group B]

lemma liftRange [Fact p.Prime] [TopologicalSpace A] [CompactSpace A] [T2Space A]
    [TopologicalSpace B] [T2Space B] (ha : frame p n A)
    (f g : A →* B) (hf : Continuous f) (hg : Continuous g)
    (he : Set.range f = Set.range g) : ∃ s : A →* A, iso s ∧ ∀ x, g (s x) = f x := by
  obtain ⟨a,w,hd,hu,hr,hw,hv,hc,ht⟩ := ha
  have hex (i : Fin n) : ∃ y, g y = f (a i) := by
    change f (a i) ∈ Set.range g
    rw [← he]
    exact ⟨_,rfl⟩
  choose b hb using hex
  obtain ⟨k,hk,hka⟩ := hu b
  have hkg : g.comp k = f := agree hd _ _ (hg.comp hk) hf fun i => by
    rw [MonoidHom.comp_apply,hka,hb]
  have hs : Surjective w := by
    intro v
    obtain ⟨x,-,he⟩ := hv v
    exact ⟨x,he⟩
  obtain ⟨e,he'⟩ := compatible f g he k (DFunLike.congr_fun hkg) w hw hs (hc k hk)
  choose c hcf hcw using fun i => he' (a i)
  obtain ⟨s,hsc,hsa⟩ := hu c
  have hsg : g.comp s = f := agree hd _ _ (hg.comp hsc) hf fun i => by
    rw [MonoidHom.comp_apply,hsa,← hcf]
  have hrw : s.range = ⊤ := by
    apply ht
    · exact (isCompact_range hsc).isClosed
    intro v
    obtain ⟨x,hx,heq⟩ := hv (e.symm v)
    refine ⟨s x,⟨x,rfl⟩,?_⟩
    rw [liftCoordinates w hw a e s (fun i => by rw [hsa,hcw]) x hx,heq,e.apply_symm_apply]
  have ho := MonoidHom.range_eq_top.mp hrw
  refine ⟨s,⟨hsc,?_,ho⟩,DFunLike.congr_fun hsg⟩
  intro x y hxy
  by_contra hn
  obtain ⟨T,i₁,i₂,i₃,i₄,l,hl,hne⟩ := hr x y hn
  obtain ⟨l',hl'⟩ := factorFinite hd s hsc ho l hl
  apply hne
  rw [← hl',MonoidHom.comp_apply,MonoidHom.comp_apply,hxy]

end

/-! ## Two lifts, one for the base and one for the fiber product -/

section

variable {p r m : ℕ} {F D G H : Type}
    [Group F] [Group D] [Group G] [Group H]
    [TopologicalSpace F] [TopologicalSpace D] [TopologicalSpace G] [TopologicalSpace H]
    {u v u' v' : D →* F} {q : F →* G} {q' : F →* H}

lemma changeBoth [Fact p.Prime] [CompactSpace F] [T2Space F] [CompactSpace D] [T2Space D]
    [T2Space H] (hf : frame p r F) (hd : frame p (r+m) D)
    (h : presents u v q) (h' : presents u' v' q') (e : G →* H) (he : iso e) :
    sameDiagram u v u' v' := by
  obtain ⟨hu,hv,hq,ho,hr⟩ := h
  obtain ⟨hu',hv',hq',ho',hr'⟩ := h'
  have hem : Set.range (e.comp q) = Set.range q' := by
    rw [show Set.range (e.comp q) = Set.univ from
      Set.range_eq_univ.mpr (he.2.2.comp ho),Set.range_eq_univ.mpr ho']
  obtain ⟨s,hs,hse⟩ := liftRange hf (e.comp q) q' (he.1.comp hq) hq' hem
  have hrel (x y : F) : q' (s x) = q' (s y) ↔ q x = q y := by
    rw [hse,hse,MonoidHom.comp_apply,MonoidHom.comp_apply,he.2.1.eq_iff]
  let a := (s.comp u).prod (s.comp v)
  let b := u'.prod v'
  have hab : Set.range a = Set.range b := by
    ext ⟨x,y⟩
    obtain ⟨x,rfl⟩ := hs.2.2 x
    obtain ⟨y,rfl⟩ := hs.2.2 y
    simp only [Set.mem_range,a,b,MonoidHom.prod_apply,MonoidHom.comp_apply,
      Prod.mk.injEq,hs.2.1.eq_iff,← hr,← hr',hrel]
  obtain ⟨t,ht,hte⟩ := liftRange hd a b
    ((hs.1.comp hu).prodMk (hs.1.comp hv)) (hu'.prodMk hv') hab
  exact ⟨s,t,hs,ht,fun z => congrArg Prod.fst (hte z),fun z => congrArg Prod.snd (hte z)⟩

end

/-! ## Recovering the quotient -/

section

variable {p r m : ℕ} {F D G H : Type}
    [Group F] [Group D] [Group G] [Group H]
    [TopologicalSpace F] [TopologicalSpace D] [TopologicalSpace G] [TopologicalSpace H]
    {u v u' v' : D →* F} {q : F →* G} {q' : F →* H}

lemma isoFromFibers [CompactSpace F] [T2Space G] (a : F →* G) (b : F →* H)
    (ha : Continuous a) (hb : Continuous b) (hu : Surjective a) (hv : Surjective b)
    (he : ∀ x y, a x = a y ↔ b x = b y) : ∃ e : G →* H, iso e := by
  have hk : a.ker ≤ b.ker := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx ⊢
    simpa using (he x 1).mp (by rw [hx,map_one])
  let e := a.liftOfSurjective hu ⟨b,hk⟩
  have h (x) : e (a x) = b x := MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x
  refine ⟨e,?_,?_,?_⟩
  · apply (ha.isClosedMap.isQuotientMap ha hu).continuous_iff.mpr
    rw [show e ∘ a = b from funext h]
    exact hb
  · intro x y
    obtain ⟨x,rfl⟩ := hu x
    obtain ⟨y,rfl⟩ := hu y
    rw [h,h,he]
    exact id
  · intro y
    obtain ⟨x,rfl⟩ := hv y
    exact ⟨a x,h x⟩

lemma recover [CompactSpace F] [T2Space G] (h : presents u v q) (h' : presents u' v' q')
    (hd : sameDiagram u v u' v') : ∃ e : G →* H, iso e := by
  obtain ⟨-,-,hq,ho,hr⟩ := h
  obtain ⟨-,-,hq',ho',hr'⟩ := h'
  obtain ⟨s,t,hs,ht,hu,hv⟩ := hd
  apply isoFromFibers q (q'.comp s) hq (hq'.comp hs.1) ho (ho'.comp hs.2.2)
  intro x y
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,hr,hr']
  constructor
  · rintro ⟨z,rfl,rfl⟩
    exact ⟨t z,hu z,hv z⟩
  · rintro ⟨z,hx,hy⟩
    obtain ⟨z,rfl⟩ := ht.2.2 z
    exact ⟨z,hs.2.1 ((hu z).symm.trans hx),hs.2.1 ((hv z).symm.trans hy)⟩

end

/-! ## All operators in the cosimplicial algebra -/

section

variable {p j k : ℕ} {F D : Type} [Group F] [Group D]
    [TopologicalSpace F] [TopologicalSpace D]
    {u v u' v' : D →* F}

lemma reindexBar (a : Fin (j+1) →o Fin (k+1)) (c : Bar p j F)
    (hc : admissible c) : admissible (fun x : Fin (k+1) → F => c (x ∘ a)) := by
  exact ⟨hc.1.comp (continuous_pi fun i => continuous_apply (a i)),
    fun g x => hc.2 g (x ∘ a)⟩

lemma opClosed (a : Fin (j+1) →o Fin (k+1)) :
    MapsTo (op a) (cochains p j u v) (cochains p k u v) := by
  rintro c ⟨h₀,h₁,h₂,h₃,h₄⟩
  refine ⟨reindexBar a _ h₀,reindexBar a _ h₁,fun i => reindexBar a _ (h₂ _),
    fun x => h₃ (x ∘ a),fun x => h₄ (x ∘ a)⟩

lemma pullBar (s : F →* F) (hs : Continuous s) (c : Bar p k F) (hc : admissible c) :
    admissible (fun x : Fin (k+1) → F => c (s ∘ x)) := by
  refine ⟨hc.1.comp (continuous_pi fun i => hs.comp (continuous_apply i)),?_⟩
  intro g x
  change c (s ∘ fun i => g * x i) = c (s ∘ x)
  rw [show s ∘ (fun i => g*x i) = fun i => s g * (s ∘ x) i from funext fun i => map_mul s g (x i)]
  exact hc.2 _ _

end

section

variable {p j k : ℕ} {F D : Type} [Group F] [Group D]
    [TopologicalSpace F] [TopologicalSpace D]
    {u v u' v' : D →* F}

lemma pullClosed {s : F →* F} {t : D →* D} (hs : Continuous s) (ht : Continuous t)
    (hu : ∀ x, u' (t x) = s (u x)) (hv : ∀ x, v' (t x) = s (v x)) :
    MapsTo (pull s t) (cochains p k u' v') (cochains p k u v) := by
  rintro c ⟨h₀,h₁,h₂,h₃,h₄⟩
  refine ⟨pullBar _ hs _ h₀,pullBar _ hs _ h₁,fun i => pullBar _ ht _ (h₂ i),?_,?_⟩
  · intro x
    change c.2.2 (endpoint k 0) (t ∘ x) = c.1 (s ∘ (u ∘ x))
    exact (h₃ _).trans (congrArg c.1 (funext fun i => hu (x i)))
  · intro x
    change c.2.2 (endpoint k 1) (t ∘ x) = c.2.1 (s ∘ (v ∘ x))
    exact (h₄ _).trans (congrArg c.2.1 (funext fun i => hv (x i)))

omit [TopologicalSpace F] [TopologicalSpace D] in
lemma cancelPull {s s' : F →* F} {t t' : D →* D}
    (hs : LeftInverse s' s) (ht : LeftInverse t' t) (c : Raw p k F D) :
    pull s t (pull s' t' c) = c := by
  have h₁ (x : Fin (k+1) → F) : s' ∘ (s ∘ x) = x := funext fun i => hs (x i)
  have h₂ (x : Fin (k+1) → D) : t' ∘ (t ∘ x) = x := funext fun i => ht (x i)
  simp only [pull,h₁,h₂]

end

/-! ## The induced cochain isomorphism -/

section

variable {p j k : ℕ} {F D : Type} [Group F] [Group D]
    [TopologicalSpace F] [TopologicalSpace D]
    {u v u' v' : D →* F}

lemma inverseIso [CompactSpace F] [T2Space F] {s : F →* F} (hs : iso s) :
    ∃ h : F →* F, Continuous h ∧ LeftInverse h s ∧ LeftInverse s h := by
  let e := MulEquiv.ofBijective s hs.2
  let m := Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) hs.1
  exact ⟨e.symm.toMonoidHom,m.symm.continuous,e.symm_apply_apply,e.apply_symm_apply⟩

lemma cochainModel [CompactSpace F] [T2Space F] [CompactSpace D] [T2Space D]
    (h : sameDiagram u v u' v') : cochainEquiv p u v u' v' := by
  obtain ⟨s,t,hs,ht,hu,hv⟩ := h
  obtain ⟨s',hs',hl,hr⟩ := inverseIso hs
  obtain ⟨t',ht',hl',hr'⟩ := inverseIso ht
  have h₁ (x) : u (t' x) = s' (u' x) := by
    have e := congrArg s' (hu (t' x))
    rw [hr' x,hl _] at e
    exact e.symm
  have h₂ (x) : v (t' x) = s' (v' x) := by
    have e := congrArg s' (hv (t' x))
    rw [hr' x,hl _] at e
    exact e.symm
  refine ⟨s,t,fun k => ⟨?_,fun c d => ⟨rfl,rfl⟩,rfl,
    fun _ a => ⟨opClosed a,opClosed a,fun _ => rfl⟩⟩⟩
  refine ⟨pullClosed hs.1 ht.1 hu hv,?_,?_⟩
  · intro c _ d _ e
    exact (cancelPull hr hr' c).symm.trans ((congrArg (pull s' t') e).trans (cancelPull hr hr' d))
  · exact fun c hc => ⟨pull s' t' c,pullClosed hs' ht' h₁ h₂ hc,cancelPull hl hl' c⟩

end

end

end OMA.S_mo_491768

open OMA.S_mo_491768

theorem OMA.solution : type_of% @OMA.S_mo_491768.main := by
  intro p r m F D G H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hf hd u v u' v' q q' h h'
  constructor
  · rintro ⟨e,he⟩
    have H₁ := changeBoth hf hd h h' e he
    exact ⟨H₁,cochainModel H₁⟩
  · exact fun hs => recover h h' hs.1
