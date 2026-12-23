import OMAStatements.S_opg_cores_of_cayley_graphs

/-!
# Rigidity propagates along paths in a cubelike core

Join distinct a,b if endomorphisms are determined by their values on a,b.
Since all endomorphisms are automorphisms and swaps always exist, this
is equivalent to uniqueness of the automorphism interchanging a,b.

Any counterexample has at least four components in this auxiliary graph.
Every component contains at most one quarter of the vertices. Indeed,
along a path between a and b the differences of section labels telescope.
Each step induces a coherent translation on every translated section.
With at most two components this makes the induced binary operation
associative. A third component always forces a fourth.

Builds on Deldor14's R2 (PR #275395), reusing the normalisation and
elementary abelian group construction. Background: arXiv:1808.02051.
-/

namespace OMA.R_opg_cores_of_cayley_graphs_R3
open OMA.S_opg_cores_of_cayley_graphs SimpleGraph
open scoped Classical

section
variable {k : ℕ} {S : Set (Fin k → ZMod 2)} {W : Type} [Fintype W] {H : SimpleGraph W}

private theorem self_add (x : Fin k → ZMod 2) : x + x = 0 := by
  ext i
  exact show x i + x i = 0 from (by generalize x i = t; revert t; decide)

private theorem restore (x y : Fin k → ZMod 2) : x + y + y = x := by
  rw [add_assoc,self_add,add_zero]

private theorem reflects (f : H →g H) (h : Function.Injective f) {u v : W}
    (huv : H.Adj (f u) (f v)) : H.Adj u v := by
  let E := {p : W × W // H.Adj p.1 p.2}
  let g : E → E := fun p => ⟨(f p.val.1,f p.val.2),f.map_rel p.property⟩
  have inj : Function.Injective g := fun a b he => Subtype.ext
    (Prod.ext (h (congrArg (fun e : E => e.val.1) he))
      (h (congrArg (fun e : E => e.val.2) he)))
  obtain ⟨⟨⟨a,b⟩,hab⟩,he⟩ := (Finite.injective_iff_bijective.mp inj).surjective ⟨(f u,f v),huv⟩
  obtain rfl : a = u := h (congrArg (fun e : E => e.val.1) he)
  obtain rfl : b = v := h (congrArg (fun e : E => e.val.2) he)
  exact hab

private theorem shift_adj (x y t : Fin k → ZMod 2) :
    (cay k S).Adj (x+t) (y+t) ↔ (cay k S).Adj x y := by
  simp [cay,fromRel_adj,sub_eq_add_neg,add_assoc,add_comm]

private theorem fromLaw (o : W) (f : W → W → W) (at_o : ∀ a, f a o = a)
    (swap : ∀ a, f a a = o)
    (hom : ∀ a x y, H.Adj x y → H.Adj (f a x) (f a y))
    (sym : ∀ a b, f a b = f b a)
    (ass : ∀ a b x, f (f a b) x = f a (f b x)) :
    ∃ (j : ℕ) (T : Set (Fin j → ZMod 2)), Nonempty (H ≃g cay j T) := by
  let : Zero W := ⟨o⟩
  let : Add W := ⟨f⟩
  let : Neg W := ⟨id⟩
  let : AddCommGroup W := {
    add := f
    zero := o
    neg := id
    add_assoc := ass
    add_comm := sym
    add_zero := at_o
    zero_add := fun x => (sym o x).trans (at_o x)
    neg_add_cancel := swap
    nsmul := nsmulRec
    zsmul := zsmulRec
    sub := f
    sub_eq_add_neg := fun _ _ => rfl }
  let : Module (ZMod 2) W := AddCommGroup.zmodModule (fun x => by
    rw [two_smul];exact swap x)
  let j := Module.finrank (ZMod 2) W
  let e : W ≃ₗ[ZMod 2] (Fin j → ZMod 2) := (Module.finBasis (ZMod 2) W).equivFun
  let T := {v | H.Adj (e.symm v) 0}
  have neg (x : W) : -x = x := rfl
  have eq (x y : W) : e x - e y ∈ T ↔ H.Adj x y := by
    rw [← map_sub,sub_eq_add_neg,neg]
    change H.Adj (e.symm (e (x+y))) 0 ↔ _
    rw [e.symm_apply_apply]
    constructor
    · intro h
      have hh : H.Adj (y + (x+y)) (y+0) := hom y _ _ h
      simpa only [add_comm y x,add_left_comm y x,show y+y=0 from swap y,add_zero] using hh
    · intro h
      have hh : H.Adj (y+x) (y+y) := hom y _ _ h
      rwa [add_comm y x,show y+y=0 from swap y] at hh
  have adj (x y) : (cay j T).Adj (e x) (e y) ↔ H.Adj x y := by
    rw [cay,fromRel_adj,eq,eq]
    exact ⟨fun h => h.2.elim id Adj.symm,fun h => ⟨e.injective.ne h.ne, Or.inl h⟩⟩
  exact ⟨j,T,⟨{ toEquiv := e.toEquiv, map_rel_iff' := adj _ _ }⟩⟩


omit [Fintype W] in
private theorem coherent (i : W → (Fin k → ZMod 2)) (p : (Fin k → ZMod 2) → W)
    (left : ∀ a, p (i a) = a) (q : (Fin k → ZMod 2) → (H →g H))
    (hq : ∀ t a, q t a = p (i a + t)) (R : W → W → Prop)
    (det : ∀ a b, R a b → ∀ f g : H →g H, f a = g a → f b = g b → ∀ x, f x = g x)
    (a b : W) (path : Relation.ReflTransGen R a b) :
    ∀ t x, q (t + (i a + i b)) x = q t (q (i a + i b) x) := by
  have move (u v : W) (t : Fin k → ZMod 2) : q (t + (i u + i v)) u = q t v := by
    rw [hq,hq,show i u + (t + (i u + i v)) = (i u + i u) + (i v + t) by abel,
      self_add,zero_add]
  have sw (u v : W) : q (i u + i v) u = v := by
    rw [hq,← add_assoc,self_add,zero_add,left]
  have one (u v) (e : R u v) (t) (x) :
      q (t + (i u + i v)) x = q t (q (i u + i v) x) := by
    refine det u v e (q (t + (i u + i v))) ((q t).comp (q (i u + i v))) ?_ ?_ x
    · change _ = q t (q (i u + i v) u)
      rw [move,sw]
    · change _ = q t (q (i u + i v) v)
      rw [add_comm (i u) (i v),move,sw]
  induction path with
  | refl =>
    intro t x
    rw [self_add,add_zero,hq 0,add_zero,left]
  | @tail b c _ edge ih =>
    intro t x
    have eq : i a + i c = (i a + i b) + (i b + i c) := by
      rw [← add_assoc,restore]
    rw [eq,← add_assoc,one b c edge,ih,one b c edge]

private theorem separated (i : W → (Fin k → ZMod 2)) (p : (Fin k → ZMod 2) → W)
    (left : ∀ a, p (i a) = a) (q : (Fin k → ZMod 2) → (H →g H))
    (hq : ∀ t a, q t a = p (i a + t)) (R : W → W → Prop)
    (det : ∀ a b, R a b → ∀ f g : H →g H, f a = g a → f b = g b → ∀ x, f x = g x)
    (o : W) (no : ¬ ∃ (j : ℕ) (T : Set (Fin j → ZMod 2)), Nonempty (H ≃g cay j T)) :
    ∃ a b, ¬ Relation.ReflTransGen R o a ∧ ¬ Relation.ReflTransGen R o b ∧
      ¬ Relation.ReflTransGen R a b := by
  by_contra few
  apply no
  let f (a b : W) := p (i a + i b + i o)
  have repl (x y z) (path : Relation.ReflTransGen R x y) (t) :
      p (i (p (i z + (i x + i y))) + t) = p (i z + (i x + i y) + t) := by
    have hh := coherent i p left q hq R det x y path t z
    simp only [hq] at hh
    rw [← hh]
    congr 1
    abel
  have absorb (a b : W) (t) : p (i (f a b) + t) = p (i a + i b + i o + t) := by
    unfold f
    by_cases ea : Relation.ReflTransGen R o a
    · rw [show i a + i b + i o = i b + (i o + i a) by abel]
      exact repl o a b ea t
    by_cases eb : Relation.ReflTransGen R o b
    · rw [show i a + i b + i o = i a + (i o + i b) by abel]
      exact repl o b a eb t
    rw [add_comm (i a + i b) (i o)]
    exact repl a b o (Classical.byContradiction fun e => few ⟨a,b,ea,eb,e⟩) t
  have sym (a b) : f a b = f b a := by unfold f; rw [add_comm (i a)]
  have right (a b x) : f (f a b) x = p (i a + i b + i x) := by
    change p (i (f a b) + i x + i o) = _
    rw [add_assoc,absorb,show i a + i b + i o + (i x + i o) =
      i a + i b + i x + (i o + i o) by abel,self_add,add_zero]
  refine fromLaw o f ?_ ?_ ?_ sym ?_
  · intro a
    unfold f
    rw [restore,left]
  · intro a
    unfold f
    rw [self_add,zero_add,left]
  · intro a x y h
    have he (z) : f a z = q (i a + i o) z := by
      unfold f
      rw [hq]
      congr 1
      abel
    rw [he,he]
    exact (q _).map_rel h
  · intro a b x
    rw [sym a (f b x),right,right]
    congr 1
    abel

private theorem quarter (i : W → (Fin k → ZMod 2)) (p : (Fin k → ZMod 2) → W)
    (left : ∀ a, p (i a) = a) (q : (Fin k → ZMod 2) → (H →g H))
    (hq : ∀ t a, q t a = p (i a + t)) (hc : ∀ f : H →g H, Function.Bijective f)
    (no : ¬ ∃ (j : ℕ) (T : Set (Fin j → ZMod 2)), Nonempty (H ≃g cay j T)) (o : W) :
    let R := fun a b : W => ∀ f g : H →g H,
      f a = g a → f b = g b → ∀ x, f x = g x
    4 * Fintype.card {x // Relation.ReflTransGen R o x} ≤ Fintype.card W := by
  intro R
  let C := Relation.ReflTransGen R
  have rev {x y} (h : C x y) : C y x := by
    induction h with
    | refl => exact .refl
    | tail _ e ih => exact .head (fun f g h₁ h₂ => e f g h₂ h₁) ih
  have pres (s : H →g H) {x y} (h : C x y) : C (s x) (s y) := by
    induction h with
    | refl => exact .refl
    | tail _ e ih =>
      apply Relation.ReflTransGen.tail ih
      intro f g hx hy z
      obtain ⟨w,rfl⟩ := (hc s).surjective z
      exact e (f.comp s) (g.comp s) hx hy w
  have back (s : H →g H) (x y) (h : C (s x) (s y)) : C x y := by
    let v := Equiv.ofBijective s (hc s)
    let inv : H →g H := ⟨v.symm,fun {a b} hab => reflects s (hc s).injective (by
      change H.Adj (v (v.symm a)) (v (v.symm b))
      simpa using hab)⟩
    have hh : C (v.symm (v x)) (v.symm (v y)) := pres inv h
    simpa using hh
  have sw (x y : W) : q (i x + i y) x = y := by
    rw [hq,← add_assoc,self_add,zero_add,left]
  obtain ⟨a,b,oa,ob,ab⟩ := separated i p left q hq R (fun _ _ h => h) o no
  let c := p (i a + i b + i o)
  have m₁ : q (i o + i a) b = c := by rw [hq]; unfold c; congr 1; abel
  have m₂ : q (i o + i b) a = c := by rw [hq]; unfold c; congr 1; abel
  have oc : ¬ C o c := by
    intro h
    apply ab
    apply back (q (i o + i a))
    rw [m₁,add_comm (i o),sw]
    exact h
  have ac : ¬ C a c := by
    intro h
    apply ob
    apply back (q (i o + i a))
    rwa [sw,m₁]
  have bc : ¬ C b c := by
    intro h
    apply oa
    apply back (q (i o + i b))
    rwa [sw,m₂]
  let w : Fin 4 → W := ![o,a,b,c]
  have distinct : ∀ j l, j ≠ l → ¬ C (w j) (w l) := by
    intro j l
    fin_cases j <;> fin_cases l <;> intro ne h <;>
      first | exact ne rfl | exact oa h | exact ob h | exact ab h | exact oc h |
        exact ac h | exact bc h | exact oa (rev h) | exact ob (rev h) |
        exact ab (rev h) | exact oc (rev h) | exact ac (rev h) | exact bc (rev h)
  let L := {x // C o x}
  let act (j : Fin 4) := q (i o + i (w j))
  let embed (z : Fin 4 × L) := act z.1 z.2.val
  have link (z : Fin 4 × L) : C (w z.1) (embed z) := by
    have h := pres (act z.1) z.2.property
    have eq : act z.1 o = w z.1 := sw _ _
    rw [eq] at h
    exact h
  have inj : Function.Injective embed := by
    rintro ⟨j,x⟩ ⟨l,y⟩ he
    have hj : j = l := by
      by_contra ne
      apply distinct j l ne
      have hh := link (j,x)
      rw [he] at hh
      exact hh.trans (rev (link (l,y)))
    subst l
    exact Prod.ext rfl (Subtype.ext ((hc (act j)).injective he))
  simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective embed inj

end

/-- Find commuting swaps when no distinct pair determines an endomorphism. -/
def H1 : Prop :=
  ∀ (k : ℕ) (W : Type) [Fintype W] (H : SimpleGraph W),
    (∀ g : H →g H, Function.Bijective g) →
    ∀ (i : W → (Fin k → ZMod 2)) (p : (Fin k → ZMod 2) → W),
    (∀ a, p (i a) = a) →
    (∀ t x y, H.Adj x y → H.Adj (p (i x + t)) (p (i y + t))) →
    let R := fun a b : W => ∀ f g : H →g H,
      f a = g a → f b = g b → ∀ x, f x = g x
    (∀ a b, R a b → a = b) →
    (∀ o, 4 * Fintype.card {x // Relation.ReflTransGen R o x} ≤ Fintype.card W) →
    ∃ (o : W) (g : W → (H →g H)), (∀ a, g a o = a) ∧ (∀ a, g a a = o) ∧
      ∀ a b x, g a (g b x) = g b (g a x)

/-- Find commuting swaps when rigid pairs exist but all their components are small. -/
def H2 : Prop :=
  ∀ (k : ℕ) (W : Type) [Fintype W] (H : SimpleGraph W),
    (∀ g : H →g H, Function.Bijective g) →
    ∀ (i : W → (Fin k → ZMod 2)) (p : (Fin k → ZMod 2) → W),
    (∀ a, p (i a) = a) →
    (∀ t x y, H.Adj x y → H.Adj (p (i x + t)) (p (i y + t))) →
    let R := fun a b : W => ∀ f g : H →g H,
      f a = g a → f b = g b → ∀ x, f x = g x
    (∃ a b, R a b ∧ a ≠ b) →
    (∀ o, 4 * Fintype.card {x // Relation.ReflTransGen R o x} ≤ Fintype.card W) →
    ∃ (o : W) (g : W → (H →g H)), (∀ a, g a o = a) ∧ (∀ a, g a a = o) ∧
      ∀ a b x, g a (g b x) = g b (g a x)

theorem main : H1 → H2 → type_of% @OMA.S_opg_cores_of_cayley_graphs.main := by
  intro h₁ h₂ k S W _ H hp hi hc
  obtain ⟨p⟩ := hp
  obtain ⟨e⟩ := hi
  let u := p.comp e
  let v := Equiv.ofBijective u (hc u)
  let i : H →g cay k S := ⟨fun a => e (v.symm a),fun {a b} h =>
    e.map_rel (reflects u (hc u).injective (by
      change H.Adj (v (v.symm a)) (v (v.symm b))
      simpa using h))⟩
  have left (a) : p (i a) = a := v.apply_symm_apply a
  let q (t : Fin k → ZMod 2) : H →g H :=
    ⟨fun a => p (i a + t),fun {a b} h => p.map_rel ((shift_adj _ _ t).mpr (i.map_rel h))⟩
  have good (t) (x y) (h : H.Adj x y) :
      H.Adj (p (i x + t)) (p (i y + t)) := (q t).map_rel h
  by_contra no
  have small := quarter i p left q (fun _ _ => rfl) hc no
  let R := fun a b : W => ∀ f g : H →g H,
      f a = g a → f b = g b → ∀ x, f x = g x
  have ans : ∃ (o : W) (g : W → (H →g H)), (∀ a, g a o = a) ∧ (∀ a, g a a = o) ∧
      ∀ a b x, g a (g b x) = g b (g a x) := by
    by_cases h : ∃ a b, R a b ∧ a ≠ b
    · exact h₂ k W H hc i p left good h small
    exact h₁ k W H hc i p left good
      (fun a b e => Classical.byContradiction fun ne => h ⟨a,b,e,ne⟩) small
  obtain ⟨o,g,a,b,c⟩ := ans
  have sym (x y) : g x y = g y x := by simpa only [a] using c x y o
  have ass (x y z) : g (g x y) z = g x (g y z) := by
    rw [sym _ z,c z x,sym z y]
  exact no (fromLaw o (fun x => g x) a b (fun x _ _ h => (g x).map_rel h) sym ass)

end OMA.R_opg_cores_of_cayley_graphs_R3
