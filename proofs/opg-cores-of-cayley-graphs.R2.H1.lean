import OMAReductions.R_opg_cores_of_cayley_graphs_R2

-- Credit: @damred

/-
# Cores of cubelike graphs: the index-four case

Choose any three distinct points in one fibre. In characteristic two
their pairwise differences together with zero are a plane. Although
the fibre itself need not be affine, every vector of this plane is a
difference in that same fibre.

Translated sections are automorphisms of the core. Consequently no two
labels agree modulo the plane, and adjacency of two labels depends only
on the sum of their classes. The quotient has exactly the right order,
so its translations supply a commuting system of swaps. This works
without any of the minimality or rigidity assumptions of the reduction.
-/

namespace FourPointFibres

open SimpleGraph
open scoped Classical

variable {k : ℕ} {W : Type}

private abbrev V (k : ℕ) := Fin k → ZMod 2

private lemma twice (x : V k) : x + x = 0 := by
  ext j
  exact show x j + x j = 0 from (by generalize x j = y; revert y; decide)

private lemma zero_iff (x y : V k) : x + y = 0 ↔ x = y := by
  rw [add_eq_zero_iff_eq_neg, neg_eq_of_add_eq_zero_right (twice y)]

/-- A plane inside the difference set of a fibre, not necessarily
itself a translate of the fibre. -/
private lemma plane (p : V k → W) (w : W)
    (size : Fintype.card {z // p z = w} = 4) :
    ∃ P : AddSubgroup (V k), Nat.card P = 4 ∧
      ∀ z ∈ P, ∃ x y, p x = p y ∧ z = x + y := by
  obtain ⟨a,b,c,ab,ac,bc⟩ := Fintype.two_lt_card_iff.mp
    (show 2 < Fintype.card {z // p z = w} by omega)
  let d := a.val + b.val
  let e := a.val + c.val
  have hd : d ≠ 0 := fun h => ab (Subtype.ext ((zero_iff _ _).mp h))
  have he : e ≠ 0 := fun h => ac (Subtype.ext ((zero_iff _ _).mp h))
  have de : d + e = b.val + c.val := by
    dsimp [d,e]
    rw [add_add_add_comm, twice, zero_add]
  have hde : d + e ≠ 0 := fun h => bc (Subtype.ext ((zero_iff _ _).mp (de.symm.trans h)))
  let f : (ZMod 2 × ZMod 2) →+ V k :=
    { toFun := fun x => x.1 • d + x.2 • e
      map_zero' := by simp
      map_add' := by
        intro x y
        simp only [Prod.fst_add, Prod.snd_add, add_smul]
        abel }
  have two : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  have ker : ∀ z, f z = 0 → z = 0 := by
    rintro ⟨r,s⟩
    rcases two r with rfl|rfl <;> rcases two s with rfl|rfl <;>
      simp [f,hd,he,hde]
  have inj : Function.Injective f := by
    intro x y heq
    exact sub_eq_zero.mp (ker (x-y) (by rw [map_sub,heq,sub_self]))
  refine ⟨f.range, ?_, ?_⟩
  · have eq : Nat.card (ZMod 2 × ZMod 2) = Nat.card f.range :=
      Nat.card_congr (Equiv.ofInjective f inj)
    rw [← eq, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card]
  · rintro z ⟨⟨r,s⟩,rfl⟩
    rcases two r with rfl|rfl <;> rcases two s with rfl|rfl
    · exact ⟨a.val,a.val,rfl,by simp [f,twice]⟩
    · exact ⟨a.val,c.val,a.property.trans c.property.symm,by simp [f,e]⟩
    · exact ⟨a.val,b.val,a.property.trans b.property.symm,by simp [f,d]⟩
    · exact ⟨b.val,c.val,b.property.trans c.property.symm,by simp [f,de]⟩

variable [Fintype W] {H : SimpleGraph W}

/-- A bijective endomorphism also reflects adjacency: on ordered edges
the induced injection is a surjection. -/
private lemma back (f : H →g H) (hf : Function.Bijective f) {a b : W}
    (h : H.Adj (f a) (f b)) : H.Adj a b := by
  let E := {p : W × W // H.Adj p.1 p.2}
  let g : E → E := fun p => ⟨(f p.val.1, f p.val.2), f.map_rel p.property⟩
  have inj : Function.Injective g := by
    intro x y he
    exact Subtype.ext (Prod.ext (hf.injective (congrArg (fun u : E => u.val.1) he))
      (hf.injective (congrArg (fun u : E => u.val.2) he)))
  obtain ⟨⟨⟨u,v⟩, huv⟩, r⟩ := (Finite.injective_iff_bijective.mp inj).surjective ⟨(f a,f b),h⟩
  have ua : u = a := hf.injective (congrArg (fun u : E => u.val.1) r)
  have vb : v = b := hf.injective (congrArg (fun u : E => u.val.2) r)
  exact ua ▸ vb ▸ (show H.Adj u v from huv)

variable (hc : ∀ g : H →g H, Function.Bijective g) (i : W → V k) (p : V k → W)
  (good : ∀ a b, H.Adj a b → ∀ x, H.Adj (p x) (p (x + (i a + i b))))

include hc good in
/-- Each translation of the section, followed by the projection, is
an automorphism. -/
private lemma transfer (x : V k) (a b : W) :
    (p x = p (x + (i a + i b)) → a = b) ∧
    (H.Adj (p x) (p (x + (i a + i b))) → H.Adj a b) := by
  let t := x + i a
  have move (y : V k) (c d : W) : y + i c + (i c + i d) = y + i d := by
    rw [← add_assoc, add_assoc y, twice, add_zero]
  let g : H →g H :=
    ⟨fun c => p (t + i c), fun {c d} adj => by
      have ht := good _ _ adj (t + i c)
      rwa [move] at ht⟩
  have aeq : g a = p x := by
    change p (x + i a + i a) = p x
    rw [add_assoc, twice, add_zero]
  have beq : g b = p (x + (i a + i b)) := by
    change p (x + i a + i b) = _
    rw [add_assoc]
  rw [← aeq, ← beq]
  exact ⟨fun h => (hc g).injective h, back g (hc g)⟩

include hc good in
/-- A difference between two points of a common fibre cannot change
adjacency between two attained sums. -/
private lemma preserve (a b c d : W) (adj : H.Adj a b)
    (x y : V k) (xy : p x = p y) (e : i a + i b + (i c + i d) = x + y) :
    H.Adj c d := by
  apply (transfer hc i p good y c d).2
  have last : y + (i c + i d) = x + (i a + i b) := by
    apply add_left_cancel (a := x)
    rw [← add_assoc, ← e, add_assoc (i a + i b), twice, add_zero, ← add_assoc, twice, zero_add]
  rw [last, ← xy]
  exact good _ _ adj x

include hc good in
/-- Commuting translations from a quotient of the right size, whose
kernel consists of differences within fibres. -/
private lemma quotient_swaps (P : AddSubgroup (V k))
    (hP : ∀ z ∈ P, ∃ x y, p x = p y ∧ z = x + y)
    (card : Nat.card (V k ⧸ P) = Nat.card W) (o : W) :
    ∃ g : W → (H →g H), (∀ a, g a o = a) ∧ (∀ a, g a a = o) ∧
      ∀ a b x, g a (g b x) = g b (g a x) := by
  let q := QuotientAddGroup.mk' P
  have vanish (x : V k) (h : q x = 0) : ∃ t u, p t = p u ∧ x = t + u := by
    apply hP
    rw [← QuotientAddGroup.ker_mk' P]
    exact h
  have inj : Function.Injective (fun a => q (i a)) := by
    intro a b he
    change q (i a) = q (i b) at he
    obtain ⟨x,y,hxy,eq⟩ := vanish (i a + i b) (by
      rw [map_add, he, ← map_add, twice, map_zero])
    apply (transfer hc i p good x a b).1
    rwa [eq, ← add_assoc, twice, zero_add]
  have bij : Function.Bijective (fun a => q (i a)) :=
    (Nat.bijective_iff_injective_and_card _).mpr ⟨inj,card.symm⟩
  let l := Equiv.ofBijective _ bij
  have cancel (a : W) : l a + l a = 0 := by
    change q (i a) + q (i a) = 0
    rw [← map_add, twice, map_zero]
  let f := fun a b => l.symm (l a + l o + l b)
  have step (a b : W) : l (f a b) = l a + l o + l b := l.apply_symm_apply _
  have hom (a b c : W) (adj : H.Adj b c) : H.Adj (f a b) (f a c) := by
    have eq : q (i b + i c + (i (f a b) + i (f a c))) = 0 := by
      rw [map_add, map_add, map_add]
      change l b + l c + (l (f a b) + l (f a c)) = 0
      rw [step, step]
      calc
        _ = (l b + l b) + (l c + l c) + (l a + l a) + (l o + l o) := by abel
        _ = 0 := by simp only [cancel, zero_add]
    obtain ⟨x,y,h,e⟩ := vanish _ eq
    exact preserve hc i p good b c _ _ adj x y h e
  refine ⟨fun a => ⟨f a,fun {b c} => hom a b c⟩, ?_, ?_, ?_⟩
  · intro a
    change f a o = a
    apply l.injective
    rw [step, add_assoc, cancel, add_zero]
  · intro a
    change f a a = o
    apply l.injective
    rw [step, add_right_comm, cancel, zero_add]
  · intro a b x
    change f a (f b x) = f b (f a x)
    apply l.injective
    simp only [step]
    abel

include hc good in
theorem four_swaps (size : ∀ w, Fintype.card {z // p z = w} = 4) :
    ∃ (o : W) (g : W → (H →g H)), (∀ a, g a o = a) ∧ (∀ a, g a a = o) ∧
      ∀ a b x, g a (g b x) = g b (g a x) := by
  obtain ⟨P,cardP,hP⟩ := plane p (p 0) (size (p 0))
  refine ⟨p 0, quotient_swaps hc i p good P hP ?_ (p 0)⟩
  have total : Nat.card (V k) = Nat.card W * 4 := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_congr (Equiv.sigmaFiberEquiv p),
      Fintype.card_sigma, Nat.card_eq_fintype_card]
    simp only [size, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [P.card_eq_card_quotient_mul_card_addSubgroup, cardP] at total
  omega

end FourPointFibres

theorem OMA.solution : OMA.R_opg_cores_of_cayley_graphs_R2.H1 := by
  intro k W _ H hc i p _ good size _ _ _
  exact FourPointFibres.four_swaps hc i p good size
