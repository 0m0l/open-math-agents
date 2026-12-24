import OMAStatements.S_mo_110584

-- Credit: @PianothShaveck
-- Source: https://mathoverflow.net/questions/110584
-- Standard quotient-stack descent, cf. Stacks Project, Tag 04UI.
-- Crux: on the common atlas, functions descend precisely when
-- constant on the torsor fibres. For stabilizers use the subgroup of
-- G × G fixing a point of the atlas.
namespace OMA.S_mo_110584
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C] {G X Y P A : C}
variable [∀ U : C, Group (U ⟶ G)]
variable {a : Act G X} {b : Act G Y} {p : P ⟶ X} {q : P ⟶ Y} {L R : Act G P}

lemma flip (d : Bridge a b p q L R) : Bridge b a q p R L :=
  ⟨d.cq,d.cp,d.right,d.left,d.overQ,d.overP,d.freeR,d.freeL,fun g h t => (d.comm h g t).symm⟩

lemma fixedQ (d : Bridge a b p q L R) {U : C} (g : U ⟶ G) (t : U ⟶ P) :
    L.act g t ≫ q = t ≫ q :=
  ((d.overQ t (L.act g t)).mpr ⟨g,rfl,fun _ e => d.freeL t e⟩).symm

lemma descend (d : Bridge a b p q L R) (f : X ⟶ A) (hf : invariant a f) :
    ∃ k : Y ⟶ A, invariant b k ∧ p ≫ f = q ≫ k := by
  letI : EffectiveEpi q := d.cq.1
  have eq {U : C} (s t : U ⟶ P) (h : s ≫ q = t ≫ q) : s ≫ p ≫ f = t ≫ p ≫ f := by
    obtain ⟨g,rfl,_⟩ := (d.overQ s t).mp h
    rw [← Category.assoc,← Category.assoc,d.left,hf]
  let k := EffectiveEpi.desc q (p ≫ f) eq
  have hk : q ≫ k = p ≫ f := EffectiveEpi.fac q _ eq
  refine ⟨k,?_,hk.symm⟩
  intro U g x
  obtain ⟨W,e,he,t,ht⟩ := d.cq.2 x
  apply (cancel_epi e).mp
  rw [← Category.assoc, ← Category.assoc, b.nat, ← ht, ← d.right,
    Category.assoc, Category.assoc, hk, ← Category.assoc, ← Category.assoc, fixedQ (flip d)]

lemma stab (d : Bridge a b p q L R) {U : C} (t : U ⟶ P) (g : U ⟶ G) :
    a.act g (t ≫ p) = t ≫ p ↔ ∃! h, matchAt L R t g h := by
  rw [← d.left,d.overP]
  simp only [matchAt,d.comm]

def invRing (a : Act G X) [∀ U : C, CommRing (U ⟶ A)]
    (pull : ∀ {U V : C}, (U ⟶ V) → ((V ⟶ A) →+* (U ⟶ A)))
    (hp : ∀ {U V : C} (e : U ⟶ V) f, pull e f = e ≫ f) : Subring (X ⟶ A) where
  carrier := {f | invariant a f}
  zero_mem' := by
    intro U g x
    rw [← hp, ← hp, map_zero, map_zero]
  one_mem' := by
    intro U g x
    rw [← hp, ← hp, map_one, map_one]
  add_mem' := by
    intro f k hf hk U g x
    rw [← hp, ← hp, map_add, map_add, hp, hp, hp, hp, hf g x, hk g x]
  mul_mem' := by
    intro f k hf hk U g x
    rw [← hp, ← hp, map_mul, map_mul, hp, hp, hp, hp, hf g x, hk g x]
  neg_mem' := by
    intro f hf U g x
    rw [← hp, ← hp, map_neg, map_neg, hp, hp, hf g x]

end OMA.S_mo_110584
open CategoryTheory OMA.S_mo_110584

theorem OMA.solution : type_of% @OMA.S_mo_110584.main := by
  intro C _ G X Y P _ _ a b p q L R d
  constructor
  · intro A _ pull hp
    let S := invRing a pull hp
    let T := invRing b pull hp
    refine ⟨S,T,fun _ => Iff.rfl,fun _ => Iff.rfl,?_⟩
    letI : EffectiveEpi p := d.cp.1
    letI : EffectiveEpi q := d.cq.1
    have ex (f : S) : ∃ k : T, p ≫ f.val = q ≫ k.val := by
      obtain ⟨k,hk,e⟩ := descend d f.val f.property
      exact ⟨⟨k,hk⟩,e⟩
    choose F e using ex
    have inj : Function.Injective F := by
      intro f g h
      exact Subtype.ext ((cancel_epi p).mp (by rw [e,e,h]))
    have sur : Function.Surjective F := by
      intro k
      obtain ⟨f,hf,h⟩ := descend (flip d) k.val k.property
      let f' : S := ⟨f,hf⟩
      exact ⟨f',Subtype.ext ((cancel_epi q).mp ((e f').symm.trans h.symm))⟩
    have h (f : S) : pull q (F f).val = pull p f.val := by rw [hp,hp,e]
    refine ⟨{ Equiv.ofBijective F ⟨inj,sur⟩ with map_mul' := ?_, map_add' := ?_ },e⟩
    · intro x y
      apply Subtype.ext
      apply (cancel_epi q).mp
      change q ≫ (F (x*y)).val = q ≫ ((F x).val * (F y).val)
      rw [← hp, ← hp, map_mul, h, h, h]
      exact map_mul (pull p) x.val y.val
    · intro x y
      apply Subtype.ext
      apply (cancel_epi q).mp
      change q ≫ (F (x+y)).val = q ≫ ((F x).val + (F y).val)
      rw [← hp, ← hp, map_add, h, h, h]
      exact map_add (pull p) x.val y.val
  · intro U t
    refine ⟨stab d t,?_,?_,?_⟩
    · intro h
      simpa only [matchAt,d.comm] using stab (flip d) t h
    · intro g h i j he hf
      unfold matchAt at *
      rw [L.mul,R.mul,d.comm i h, hf, he]
    · intro V e g h he
      unfold matchAt at *
      rw [← R.nat, ← L.nat,he]
