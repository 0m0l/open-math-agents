import OMAStatements.S_oeis_a125696
import Mathlib

-- Credit: @damred

/-!
# A125696: almost all finite categories are monoids

We count isomorphism classes, with **exactly** n arrows, as in the
presentation of Geoff Cruttwell and Réjean Leblanc linked from the OEIS.
We do not need an asymptotic formula for the number of finite semigroups.

The main ingredient is a growth inequality for labelled monoids with fixed
identity: adding one letter gains at least exp(1.6 n log n) for n large.
Here is the argument, in the order in which one might discover it.

* The elementary lower bound comes from a tiny ideal of annihilators, with
  arbitrary products into the ideal (nil_tables). Thus, apart from a negligible
  family, one can afford to discard any tables admitting a fixed fractional
  saving in their encoding. All the savings are proved by finite counting.
* If there are many decomposable letters, cut the alphabet into two parts
  so that many products of letters on one side lie on the other. Then
  associativity reconstructs many rows (fewDec). Analogous savings for
  absorption relations give a large square with its off-diagonal products
  outside (squares).
* Freeze the exterior. The cost of a product inside the square is bounded
  by the logarithm of its remaining choices given the preceding entries.
  By associativity these choices must have prescribed partial translation
  profiles. Use both orders: a small joint fiber either costs less in one
  direction or its label belongs to a small set (rare, count_weak).
  Large fibers with different idempotent axes intersect in at most one
  point, so a second application gives a large star of freely variable
  products in a square with no idempotents (only_block, rich_star).
* Choices with the same profiles can be patched independently. Duplicate
  the central letter of the star, preserving the original multiplication
  table and using the chosen products on the new row and column. The
  regularity obstruction is excluded by the existence of two freely
  changeable cells in the row. This gives the growth inequality (adjacent).
* A similar counting argument for composable pairs localizes the mass
  on categories with almost all arrows in one endomorphism monoid. The
  remaining mixed pairs cost only one orientation per outside arrow, and
  a second identity costs none (fringe_bound). The growth inequality pays
  for the extra arrows and even a crude n^n bound on the multiplicity
  of labellings. The final squeeze works directly with the prescribed
  quotient types.
-/

/-! ## Interpolation and cloning -/
namespace C125
open Finset
abbrev Op (α : Type) := α → α → α

variable {α : Type} {e : α} {f g : Op α} {A : Finset α}

/-- A labelled monoid with specified identity element. -/
structure Mono (e : α) (f : Op α) : Prop where
  left : ∀ a, f e a = a
  right : ∀ a, f a e = a
  mul : ∀ a b c, f (f a b) c = f a (f b c)

/-- Nothing can produce a letter unless that same letter is an input. -/
def Prim (A : Finset α) (f : Op α) : Prop :=
  ∀ a b, f a b ∈ A → f a b = a ∨ f a b = b

/-- A square subtable with all its outputs in the complement. -/
structure Block (A : Finset α) (f : Op α) : Prop where
  prim : Prim A f
  out : ∀ {a b}, a ∈ A → b ∈ A → f a b ∉ A

lemma Block.rest (F : Block A f) {a b : α} (ha : a ∉ A) (hb : b ∉ A) :
    f a b ∉ A := by
  intro h
  rcases F.prim a b h with u|u
  · exact ha (u ▸ h)
  · exact hb (u ▸ h)

lemma Block.row (F : Block A f) {a : α} (ha : a ∈ A) (b : α) (h : f a b ∈ A) :
    f a b = a := by
  rcases F.prim a b h with d|d
  · exact d
  · exact False.elim (F.out ha (d ▸ h) h)

lemma Block.col (F : Block A f) {b : α} (a : α) (hb : b ∈ A) (h : f a b ∈ A) :
    f a b = b := by
  rcases F.prim a b h with d|d
  · exact False.elim (F.out (d ▸ h) hb h)
  · exact d

def SameOff (A : Finset α) (f g : Op α) : Prop :=
  ∀ a b, (a ∈ A → b ∈ A → False) → g a b = f a b

lemma SameOff.left (H : SameOff A f g) {a : α} (ha : a ∉ A) (b : α) :
    g a b = f a b := H a b (fun h _ => ha h)
lemma SameOff.right (H : SameOff A f g) (a : α) {b : α} (hb : b ∉ A) :
    g a b = f a b := H a b (fun _ h => hb h)

/-- A product may be changed to any value observed in the family with the
same two translation profiles on the square. -/
def Can (A : Finset α) (e : α) (f : Op α) (a b u : α) : Prop :=
  ∃ g, Mono e g ∧ Block A g ∧ SameOff A f g ∧ g a b = u ∧
    ∀ z ∈ A, f u z = f (f a b) z ∧ f z u = f z (f a b)

lemma can_self (M : Mono e f) (F : Block A f) (a b : α) :
    Can A e f a b (f a b) :=
  ⟨f,M,F,fun _ _ _ => rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩

lemma patch (M : Mono e f) (F : Block A f) (he : e ∉ A)
    (H : ∀ a b, Can A e f a b (g a b)) :
    Mono e g ∧ Block A g ∧ SameOff A f g := by
  have O : SameOff A f g := by
    intro a b h
    obtain ⟨p,_,_,u,v,_⟩ := H a b
    exact v.symm.trans (u _ _ h)
  have D : Block A g := by
    constructor
    · intro a b
      obtain ⟨p,_,hp,_,v,_⟩ := H a b
      rw [← v]
      exact hp.prim _ _
    · intro a b ha hb
      obtain ⟨p,_,hp,_,v,_⟩ := H a b
      rw [← v]
      exact hp.out ha hb
  refine ⟨⟨fun a => (O.left he a).trans (M.left a),
    fun a => (O.right a he).trans (M.right a), ?_⟩,D,O⟩
  intro a b c
  by_cases hb : b ∈ A
  · by_cases ha : a ∈ A
    · obtain ⟨p,N,K,U,V,W⟩ := H a b
      by_cases hc : c ∈ A
      · obtain ⟨q,_,_,_,_,Z⟩ := H b c
        rw [O.left (D.out ha hb), O.right _ (D.out hb hc),
          (W c hc).1, (Z a ha).2, M.mul]
      · rw [O.right _ hc,O.right _ hc, ← V, ← U.right _ hc,N.mul,U.right _ hc]
        by_cases h : f b c ∈ A
        · rw [F.row hb _ h,V]
        · rw [O.right _ h,U.right _ h]
    · by_cases hc : c ∈ A
      · obtain ⟨p,N,K,U,V,W⟩ := H b c
        rw [O.left ha, O.left ha,← V, ← U.left ha (p b c), ← N.mul, U.left ha]
        by_cases h : f a b ∈ A
        · rw [F.col _ hb h,V]
        · rw [O.left h,U.left h]
      · rw [O.right _ hc,O.left ha,O.left ha,O.right _ hc,M.mul]
  · obtain ⟨p,N,K,U,V,W⟩ := H a c
    rw [O.right _ hb,O.left hb]
    refine Eq.trans ?_ ((N.mul a b c).trans ?_)
    · rw [U.right _ hb]
      by_cases h : f a b ∈ A
      · rcases F.prim _ _ h with t|t
        · rw [t,V]
        · exact False.elim (hb (t ▸ h))
      · rw [O.left h,U.left h]
    · rw [U.left hb]
      by_cases h : f b c ∈ A
      · rcases F.prim _ _ h with t|t
        · exact False.elim (hb (t ▸ h))
        · rw [t,V]
      · rw [O.right _ h,U.right _ h]

end C125

namespace C125
open Finset

variable {α : Type} {e x : α} {f g : Op α} {A : Finset α}

/-- A regular letter has at most one freely changeable cell in its row. -/
lemma no_reg (M : Mono e f) (F : Block A f) (he : e ∉ A) (hx : x ∈ A)
    {y z t : α} (hz : z ∈ A) (hyz : y ≠ z) (H : Can A e f x z t)
    (ht : t ≠ f x z) : f (f x y) x ≠ x := by
  classical
  intro r
  let p : Op α := fun a b => if a = x ∧ b = z then t else f a b
  have H' : ∀ a b, Can A e f a b (p a b) := by
    intro a b
    unfold p
    split
    · next h => rw [h.1,h.2]; exact H
    · exact can_self M F _ _
  obtain ⟨N,K,U⟩ := patch M F he H'
  have h1 : f x y ∉ A := by
    intro h
    rw [F.row hx _ h] at r
    exact F.out hx hx (r.symm ▸ hx)
  have h2 : f y x ∉ A := by
    intro h
    rw [M.mul,F.col _ hx h] at r
    exact F.out hx hx (r.symm ▸ hx)
  have py : p x y = f x y := by simp [p,hyz]
  have yp : p y x = f y x := by
    simp only [p]
    split
    · next h => exact False.elim (hyz (h.1.trans h.2))
    · rfl
  have pr : p (p x y) x = x := by rw [py,U.left h1,r]
  have pt : p x z = t := by simp [p]
  have k : f (f y x) z ≠ z := by
    intro h
    have eq : f y (f x z) = z := by rw [← M.mul,h]
    have z' := F.prim _ _ (show f y (f x z) ∈ A by rwa [eq])
    rw [eq] at z'
    rcases z' with u|u
    · exact hyz u.symm
    · exact F.out hx hz (u ▸ hz)
  apply ht
  calc
    t = p x z := pt.symm
    _ = p x (p (p y x) z) := by rw [← N.mul x, ← N.mul x y x, pr]
    _ = f x (f (f y x) z) := by
      rw [yp,U.left h2]
      simp [p,k]
    _ = f x z := by rw [← M.mul x, ← M.mul x y x,r]

variable [DecidableEq α]

def up (x a : α) : Option α := if a = x then none else some a

lemma up_self (x : α) : up x x = none := if_pos rfl
lemma up_neq {a : α} (ha : a ≠ x) : up x a = some a := if_neg ha

lemma up_inj (x : α) : Function.Injective (up x) := by
  intro a b h
  by_cases p : a = x <;> by_cases q : b = x <;> simp_all [up]

/-- Glue two products sharing the complement of a row and column. -/
def joinOps (x : α) (f g : Op α) : Op (Option α)
  | some a, some b => some (f a b)
  | none, some b => up x (g x b)
  | some a, none => up x (g a x)
  | none, none => some (f x x)

structure Pairing (A : Finset α) (x : α) (e : α) (f g : Op α) : Prop where
  mono : Mono e f
  mono' : Mono e g
  ix : x ∈ A
  ie : e ∉ A
  out : Block A f
  out' : Block A g
  off : SameOff A f g
  cross : ∀ a b, a ≠ x → b ≠ x → g a b = f a b
  reg : ∀ y, f (f x y) x ≠ x
  diag : g x x = f x x
  same : ∀ a b z, z ∈ A → f (g a b) z = f (f a b) z ∧ f z (g a b) = f z (f a b)

namespace Pairing

variable (H : Pairing A x e f g)
include H

lemma ux : up x (f x x) = some (f x x) :=
  up_neq fun h => H.out.out H.ix H.ix (h.symm ▸ H.ix)

lemma lift (a b : α) : joinOps x f g (up x a) (up x b) = up x (g a b) := by
  by_cases ha : a = x
  · subst a
    by_cases hb : b = x
    · subst b; rw [up_self,joinOps,H.diag,H.ux]
    · rw [up_self,up_neq hb,joinOps]
  rw [up_neq ha]
  by_cases hb : b = x
  · subst b; rw [up_self,joinOps]
  rw [up_neq hb, joinOps,H.cross a b ha hb, up_neq]
  intro h
  rcases H.out.prim a b (show f a b ∈ A by rw [h]; exact H.ix) with u|u
  · exact ha (u.symm.trans h)
  · exact hb (u.symm.trans h)

lemma lia (a b c : α) :
    joinOps x f g (joinOps x f g (up x a) (up x b)) (up x c) =
    joinOps x f g (up x a) (joinOps x f g (up x b) (up x c)) := by
  rw [H.lift,H.lift,H.lift,H.lift,H.mono'.mul]

lemma Gx (a b : α) (ha : a ∈ A) : g x (f a b) = f x (f a b) ∨ f a b = a := by
  by_cases h : f a b ∈ A
  · exact Or.inr (H.out.row ha b h)
  · exact Or.inl (H.off.right x h)

lemma Gxx (b : α) : g x (f x b) = f x (f x b) := by
  rcases H.Gx x b H.ix with h|h
  · exact h
  · rw [h,H.diag]

lemma Gxx' (b : α) : g x (f b x) = f x (f b x) := by
  by_cases h : f b x ∈ A
  · rw [H.out.col _ H.ix h,H.diag]
  · exact H.off.right x h

lemma xxG (b : α) : g (f b x) x = f (f b x) x := by
  by_cases h : f b x ∈ A
  · rw [H.out.col _ H.ix h,H.diag]
  · exact H.off.left h x

lemma xxG' (b : α) : g (f x b) x = f (f x b) x := by
  by_cases h : f x b ∈ A
  · rw [H.out.row H.ix _ h,H.diag]
  · exact H.off.left h x

lemma leftUp (a : α) :
    joinOps x f g (up x a) (some x) = some (f a x) := by
  by_cases u : a = x
  · subst a; rw [up_self,joinOps,H.diag,H.ux]
  · rw [up_neq u,joinOps]

lemma rightUp (a : α) :
    joinOps x f g (some x) (up x a) = some (f x a) := by
  by_cases u : a = x
  · subst a; rw [up_self,joinOps,H.diag,H.ux]
  · rw [up_neq u,joinOps]

omit [DecidableEq α] in
lemma leftFixed (a : α) : f (f x x) a ≠ x := by
  intro h
  have k := H.out.prim _ _ (show f (f x x) a ∈ A by rw [h]; exact H.ix)
  rw [h] at k
  rcases k with p|p
  · exact H.out.out H.ix H.ix (p ▸ H.ix)
  · subst a; exact H.reg _ h

omit [DecidableEq α] in
lemma rightFixed (a : α) : f a (f x x) ≠ x := by
  intro h
  have k := H.out.prim _ _ (show f a (f x x) ∈ A by rw [h]; exact H.ix)
  rw [h] at k
  rcases k with p|p
  · subst a; rw [← H.mono.mul] at h; exact H.reg _ h
  · exact H.out.out H.ix H.ix (p ▸ H.ix)

end Pairing

end C125

namespace C125
open Finset

variable {α : Type} [DecidableEq α] {e x : α} {f g : Op α} {A : Finset α}

namespace Pairing
variable (H : Pairing A x e f g)
include H

/-- Products involving both copies of a letter are coherent. -/
lemma clone : Mono (some e) (joinOps x f g) := by
  constructor
  · rintro (_|a)
    · rw [joinOps,H.mono'.left,up_self]
    · rw [joinOps,H.mono.left]
  · rintro (_|a)
    · rw [joinOps,H.mono'.right,up_self]
    · rw [joinOps,H.mono.right]
  · rintro (_|a) (_|b) (_|c)
    · simpa only [up_self] using H.lia x x x
    · by_cases hc : c = x
      · subst c
        simp only [joinOps,H.diag,H.ux,H.Gxx,H.mono.mul,up_neq (H.rightFixed x)]
      · simpa only [up_self, up_neq hc] using H.lia x x c
    · by_cases hb : b = x
      · subst b
        simp only [joinOps,H.diag,H.ux,H.xxG,H.Gxx,H.mono.mul]
      · simpa only [up_self, up_neq hb] using H.lia x b x
    · by_cases hb : b = x
      · subst b
        simp only [joinOps,H.diag,H.ux,H.Gxx,← H.mono.mul,up_neq (H.leftFixed c)]
      by_cases hc : c = x
      · subst c
        rw [joinOps,joinOps,H.leftUp,joinOps,H.Gxx',(H.same x b x H.ix).1,
          ← H.mono.mul,up_neq (H.reg b)]
      simpa only [up_self,up_neq hb,up_neq hc] using H.lia x b c
    · by_cases ha : a = x
      · subst a
        simp only [joinOps,H.diag,H.ux,H.mono.mul,up_neq (H.rightFixed x),H.xxG]
      · simpa only [up_self,up_neq ha] using H.lia a x x
    · by_cases ha : a = x
      · subst a
        rw [joinOps,joinOps,H.diag,H.ux,joinOps,H.rightUp,(H.same x c x H.ix).2,H.mono.mul]
      by_cases hc : c = x
      · subst c
        rw [joinOps,joinOps,H.leftUp,H.diag,H.ux,joinOps,(H.same a x x H.ix).1,H.mono.mul]
      simpa only [up_self,up_neq ha,up_neq hc] using H.lia a x c
    · by_cases hb : b = x
      · subst b
        simp only [joinOps,H.diag,H.ux,H.xxG,H.mono.mul,up_neq (H.rightFixed a)]
      by_cases ha : a = x
      · subst a
        rw [joinOps,joinOps,H.xxG',joinOps,H.rightUp,(H.same b x x H.ix).2,
          ← H.mono.mul,up_neq (H.reg b)]
      simpa only [up_self,up_neq ha,up_neq hb] using H.lia a b x
    · rw [joinOps,joinOps,joinOps,joinOps,H.mono.mul]

end Pairing

lemma clone_inj {h : Op α} (G : ∀ a b, a ≠ x → b ≠ x → g a b = f a b)
    (H : ∀ a b, a ≠ x → b ≠ x → h a b = f a b)
    (v : joinOps x f g = joinOps x f h) : g = h := by
  funext a b
  by_cases ha : a = x
  · subst a
    apply up_inj x
    exact congrFun (congrFun v none) (some b)
  by_cases hb : b = x
  · subst b
    apply up_inj x
    exact congrFun (congrFun v (some a)) none
  rw [G a b ha hb,H a b ha hb]

end C125

/-! ## Logarithmic costs for finite encodings -/
namespace C125
open Finset

open Real
noncomputable section

/-- Logarithmic size. We only use information bounds on finite sets. -/
def bits {α : Type} (s : Finset α) : ℝ := log (#s : ℝ)
def sz {α : Type} (s : Finset α) : ℝ := (#s : ℝ)
def n (α : Type) [Fintype α] : ℝ := (Fintype.card α : ℝ)
def ell (α : Type) [Fintype α] : ℝ := log (n α)

variable {α β γ ι : Type} {s : Finset α} {t : Finset β}

lemma sz_univ [Fintype α] : sz (@univ α _) = n α := by simp [sz,n]
lemma sz_nn (s : Finset α) : 0 ≤ sz s := by unfold sz; positivity
lemma sz_pos (hs : s.Nonempty) : 0 < sz s := Nat.cast_pos.mpr (card_pos.mpr hs)
lemma sz_total [Fintype α] (s : Finset α) : sz s ≤ n α := by
  exact Nat.cast_le.mpr (card_le_univ s)
lemma sz_card [Fintype α] : 0 ≤ n α := Nat.cast_nonneg _
lemma sz_prod (s : Finset α) (t : Finset β) : sz (s ×ˢ t) = sz s * sz t := by simp [sz]
lemma sz_compl [Fintype α] [DecidableEq α] (s : Finset α) :
    sz sᶜ = n α - sz s := by
  unfold sz n
  rw [card_compl, Nat.cast_sub (card_le_univ s)]
lemma sz_mono {s t : Finset α} (h : s ⊆ t) : sz s ≤ sz t := by
  exact Nat.cast_le.mpr (card_le_card h)
lemma sz_union [DecidableEq α] (s t : Finset α) : sz (s ∪ t) ≤ sz s + sz t := by
  unfold sz; exact_mod_cast card_union_le s t
lemma sz_sdiff [DecidableEq α] (s t : Finset α) : sz s - sz t ≤ sz (s \ t) := by
  have h := sz_mono (show s ⊆ (s \ t) ∪ t by grind)
  linarith [sz_union (s \ t) t]
lemma bits_mono (hs : s.Nonempty) (h : #s ≤ #t) : bits s ≤ bits t :=
  log_le_log (sz_pos hs) (Nat.cast_le.mpr h)
lemma bits_total [Fintype α] (hs : s.Nonempty) : bits s ≤ ell α :=
  log_le_log (sz_pos hs) (sz_total s)
lemma bits_image [DecidableEq β] (hs : s.Nonempty) (f : α → β) :
    bits (s.image f) ≤ bits s := bits_mono (hs.image _) card_image_le
lemma bits_upper (hs : s.Nonempty) (a : ℝ) (h : sz s ≤ a) :
    bits s ≤ log a := log_le_log (sz_pos hs) h
lemma ell_fun [Fintype α] [Fintype β] [DecidableEq α] :
    ell (α → β) = n α * ell β := by
  simp [ell,n,log_pow]
lemma ell_prod [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    ell (α × β) = ell α + ell β := by
  simp only [ell,n,Fintype.card_prod,Nat.cast_mul]
  rw [log_mul] <;> positivity
lemma ell_pos [Fintype α] (h : 1 < n α) : 0 < ell α := log_pos h
lemma ell_nonneg [Fintype α] [Nonempty α] : 0 ≤ ell α := by
  apply log_nonneg
  unfold n
  exact_mod_cast Fintype.card_pos (α := α)
lemma n_prod [Fintype α] [Fintype β] : n (α × β) = n α * n β := by simp [n]
lemma n_fin (m : ℕ) : n (Fin m) = m := by simp [n]
lemma n_sub (s : Finset α) : n s = sz s := by simp [n,sz]

/-- Pass to a large fiber, charging only the number of distinct records. -/
lemma fixField (hs : s.Nonempty) (f : α → β) [DecidableEq β] :
    ∃ u ⊆ s, u.Nonempty ∧ (∀ a ∈ u, ∀ b ∈ u, f a = f b) ∧
      bits s ≤ bits (s.image f) + bits u := by
  obtain ⟨b,hb,h⟩ := exists_max_image (s.image f)
    (fun y => #(s.filter (fun a => f a = y))) (hs.image _)
  let u := s.filter (fun a => f a = b)
  have hu : u.Nonempty := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  refine ⟨u,filter_subset _ _,hu,?_,?_⟩
  · intro a ha c hc
    exact (mem_filter.mp ha).2.trans (mem_filter.mp hc).2.symm
  · have C : #s ≤ #(s.image f) * #u := by
      calc
        _ = ∑ y ∈ s.image f, #(s.filter (fun a => f a = y)) := card_eq_sum_card_image f s
        _ ≤ ∑ _y ∈ s.image f, #u := sum_le_sum h
        _ = _ := by simp
    unfold bits
    have h1 := (sz_pos (hs.image f)).ne'
    have h2 := (sz_pos hu).ne'
    unfold sz at h1 h2
    rw [← log_mul h1 h2, ← Nat.cast_mul]
    exact log_le_log (sz_pos hs) (Nat.cast_le.mpr C)

lemma fixType [Fintype β] (hs : s.Nonempty) (f : α → β) :
    ∃ u ⊆ s, u.Nonempty ∧ (∀ a ∈ u, ∀ b ∈ u, f a = f b) ∧
      bits s ≤ ell β + bits u := by
  classical
  obtain ⟨u,hu,h0,h1,h2⟩ := fixField hs f
  exact ⟨u,hu,h0,h1,h2.trans (add_le_add_left (bits_total (hs.image f)) _)⟩

/-- A sequential bound. At a coordinate only charge the possibilities left after
announcing all strictly earlier coordinates. Equal ranks are allowed. -/
lemma encode [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (hs : s.Nonempty) (v : α → ι → β)
    (inj : ∀ a ∈ s, ∀ b ∈ s, (∀ i, v a i = v b i) → a = b)
    (rank : ι → ℕ) (cost : ι → ℝ)
    (step : ∀ i, ∀ t ⊆ s, t.Nonempty →
      (∀ a ∈ t, ∀ b ∈ t, ∀ j, rank j < rank i → v a j = v b j) →
      bits (t.image (fun a => v a i)) ≤ cost i) :
    bits s ≤ ∑ i, cost i := by
  suffices ∀ d : Finset ι, ∀ t ⊆ s, t.Nonempty →
      (∀ a ∈ t, ∀ b ∈ t, ∀ j ∉ d, v a j = v b j) →
      bits t ≤ ∑ i ∈ d, cost i from
    this univ _ (Subset.refl _) hs (by simp)
  intro d
  induction d using induction_on_min_value rank with
  | empty =>
    intro t sub ht h
    have ht1 : #t ≤ 1 := card_le_one.mpr fun a ha b hb =>
      inj a (sub ha) b (sub hb) (fun i => h a ha b hb i (notMem_empty _))
    have eq : #t = 1 := le_antisymm ht1 (card_pos.mpr ht)
    simp [bits,eq]
  | insert i d hi hh ih =>
    intro t sub ht h
    obtain ⟨u,hu,h0,h1,h2⟩ := fixField ht (fun a => v a i)
    have H : bits (t.image (fun a => v a i)) ≤ cost i := by
      apply step _ _ sub ht
      intro a ha b hb j hj
      apply h a ha b hb j
      intro q
      rcases mem_insert.mp q with p|p
      · subst j; exact lt_irrefl _ hj
      · exact hj.not_ge (hh j p)
    rw [sum_insert hi]
    apply h2.trans
    refine add_le_add H (ih u (hu.trans sub) h0 ?_)
    intro a ha b hb j hj
    by_cases eq : j = i
    · subst j; exact h1 _ ha _ hb
    · exact h _ (hu ha) _ (hu hb) _ (by simp [eq,hj])

end

end C125

namespace C125
open Finset

open Real
noncomputable section
variable {α β γ : Type} [Fintype α]

def Big (α : Type) [Fintype α] : Prop := 10^14 ≤ n α ∧ 10^14 ≤ ell α

def Rich (s : Finset (Op α)) (d : ℝ) : Prop :=
  (1-d) * n α ^ 2 * ell α ≤ bits s

lemma Big.pos (H : Big α) : 0 < n α := by linarith [H.1]
lemma Big.lpos (H : Big α) : 0 < ell α := by linarith [H.2]

def entry (f : Op α) (i : α × α) : α := f i.1 i.2

omit [Fintype α] in
lemma entry_inj (f g : Op α) (h : ∀ i, entry f i = entry g i) : f = g := by
  funext x y
  exact h (x,y)

lemma full_encode [DecidableEq α] [DecidableEq β] [Fintype β] {s : Finset γ}
    (hs : s.Nonempty) (v : γ → β → α)
    (inj : ∀ a ∈ s, ∀ b ∈ s, (∀ i, v a i = v b i) → a = b)
    (D : Finset β)
    (h : ∀ i ∉ D, ∀ a ∈ s, ∀ b ∈ s, v a i = v b i) :
    bits s ≤ sz D * ell α := by
  let u : γ → D → α := fun a i => v a i
  have hu : Set.InjOn u ↑s := by
    intro a ha b hb h'
    apply inj a ha b hb
    intro i
    by_cases hi : i ∈ D
    · exact congrFun h' ⟨i,hi⟩
    · exact h _ hi _ ha _ hb
  have q := bits_total (hs.image u)
  rw [ell_fun,n_sub] at q
  unfold bits at *
  rwa [card_image_of_injOn hu] at q

lemma determined [DecidableEq α] {s : Finset (Op α)} {d : ℝ}
    (H : Big α) (hs : s.Nonempty) (h : Rich s d) (D : Finset (α × α))
    (hv : ∀ f ∈ s, ∀ g ∈ s,
      (∀ i ∉ D, entry f i = entry g i) → f = g) :
    sz D ≤ d * n α ^ 2 := by
  -- Only equality outside D was needed to reconstruct the table.
  let u : Op α → (Dᶜ : Finset (α × α)) → α := fun f i => entry f i
  have hu : Set.InjOn u ↑s := by
    intro a ha b hb h'
    apply hv a ha b hb
    intro i hi
    exact congrFun h' ⟨i,mem_compl.mpr hi⟩
  have q := bits_total (hs.image u)
  rw [ell_fun,n_sub,sz_compl,n_prod] at q
  unfold bits at q
  rw [card_image_of_injOn hu] at q
  have l := le_of_mul_le_mul_right (h.trans q) H.lpos
  nlinarith

lemma discount [DecidableEq α] {s : Finset (Op α)} {d c : ℝ}
    (H : Big α) (hs : s.Nonempty) (h : Rich s d) (D : Finset (α × α))
    (rank : α × α → ℕ)
    (step : ∀ i ∈ D, ∀ t ⊆ s, t.Nonempty →
      (∀ a ∈ t, ∀ b ∈ t, ∀ j, rank j < rank i → entry a j = entry b j) →
      bits (t.image (fun a => entry a i)) ≤ (1-c) * ell α) :
    c * sz D ≤ d * n α ^ 2 := by
  let cost := fun i => ell α - if i ∈ D then c * ell α else 0
  have k : bits s ≤ ∑ i, cost i := by
    apply encode hs entry (fun a _ b _ => entry_inj a b) rank
    intro i t sub ht he
    by_cases hi : i ∈ D
    · simp only [cost,if_pos hi]
      linarith [step i hi t sub ht he]
    · simp only [cost,if_neg hi,sub_zero]
      exact bits_total (ht.image _)
  have L : (1-d) * n α ^ 2 * ell α ≤ ∑ i, cost i := h.trans k
  simp only [cost,sum_sub_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const, nsmul_eq_mul,card_univ,Fintype.card_prod,Nat.cast_mul] at L
  apply le_of_mul_le_mul_right _ H.lpos
  unfold n at L
  unfold n sz
  linarith
end

end C125

/-! ## Finding a large square in a rich family -/
namespace C125
open Finset

open Real
noncomputable section
variable {α β : Type} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
lemma sz_sum (s : Finset α) : sz s = ∑ _ ∈ s, (1 : ℝ) := by simp [sz]

omit [Fintype α] [DecidableEq α] in
lemma sz_swap (s : Finset α) (t : Finset β) (P : α → β → Prop) [∀ a b, Decidable (P a b)] :
    ∑ i ∈ s, sz (t.filter (P i)) =
    ∑ j ∈ t, sz (s.filter (fun i => P i j)) := by
  simp only [sz_sum,sum_filter]
  rw [sum_comm]

abbrev hits (a b : α → α) (x : α) (p : α → Bool) :=
  p x = true ∧ p (a x) = false ∧ p (b x) = false

lemma hit_many (a b : α → α) (x : α) (ha : a x ≠ x) (hb : b x ≠ x) :
    n (α → Bool) ≤ 8 * sz {p : α → Bool | hits a b x p} := by
  let w := fun (p : α → Bool) y =>
    if y = x then true else if y = a x ∨ y = b x then false else p y
  have hw (p : α → Bool) : hits a b x (w p) := by simp [hits,w,ha,hb]
  let C : Finset (α → Bool) := {p | hits a b x p}
  let k : (α → Bool) → (Bool × Bool × Bool) × C :=
    fun p => ((p x,p (a x),p (b x)),⟨w p,mem_filter.mpr ⟨mem_univ _,hw _⟩⟩)
  have hk : Function.Injective k := by
    intro p q h
    have h' : w p = w q := congrArg (fun i => i.2.val) h
    have r : (p x,p (a x),p (b x)) = (q x,q (a x),q (b x)) :=
      congrArg Prod.fst h
    simp only [Prod.mk.injEq] at r
    funext y
    by_cases h0 : y = x
    · exact h0 ▸ r.1
    by_cases h1 : y = a x
    · exact h1 ▸ r.2.1
    by_cases h2 : y = b x
    · exact h2 ▸ r.2.2
    simpa [w,h0,h1,h2] using congrFun h' y
  have h := Fintype.card_le_of_injective k hk
  change n (α → Bool) ≤ 8 * sz C
  unfold n sz
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe] at h
  norm_num at h ⊢
  exact_mod_cast h

lemma cut (a b : α → α) (T : Finset α)
    (h : ∀ x ∈ T, a x ≠ x ∧ b x ≠ x) (B : ℝ)
    (H : ∀ p : α → Bool, sz (T.filter (fun x => hits a b x p)) ≤ B) :
    sz T ≤ 8 * B := by
  have h1 : sz T * n (α → Bool) ≤
      8 * ∑ x ∈ T, sz {p : α → Bool | hits a b x p} := by
    rw [mul_sum]
    have UU : sz T * n (α → Bool) = ∑ _ ∈ T, n (α → Bool) := by simp [sz]
    rw [UU]
    exact sum_le_sum (fun x hx => hit_many a b x (h x hx).1 (h x hx).2)
  rw [sz_swap T univ (hits a b)] at h1
  have h2 : ∑ p : α → Bool, sz (T.filter (fun x => hits a b x p)) ≤
      n (α → Bool) * B := by
    simpa [n] using sum_le_sum (s := (univ : Finset (α → Bool))) (fun p _ => H p)
  have pp : 0 < n (α → Bool) := by unfold n; positivity
  apply le_of_mul_le_mul_right _ pp
  linarith

/-- Many decomposable elements would let us recover many rows from the rest:
choose a cut retaining both factors on the known side. -/
lemma fewDec {s : Finset (Op α)} {e : α} {d : ℝ} (H : Big α)
    (hs : s.Nonempty) (h : Rich s d) (hm : ∀ f ∈ s, Mono e f)
    (a b : α → α) (T : Finset α)
    (ht : ∀ x ∈ T, a x ≠ x ∧ b x ≠ x)
    (ht' : ∀ f ∈ s, ∀ x ∈ T, f (a x) (b x) = x) :
    sz T ≤ 8 * (d * n α) := by
  apply cut a b T ht
  intro p
  let X := T.filter (fun x => hits a b x p)
  have l : sz (X ×ˢ (univ : Finset α)) ≤ d * n α ^ 2 := by
    apply determined H hs h
    intro f hf g hg hfg
    have same : ∀ i, p i = false → ∀ y, f i y = g i y := by
      intro i hi y
      apply hfg (i,y)
      intro w
      have := (mem_filter.mp (mem_product.mp w).1).2.1
      simp [hi] at this
    funext x y
    by_cases w : x ∈ X
    · obtain ⟨hx,_,pa,pb⟩ := mem_filter.mp w
      calc
        f x y = f (a x) (f (b x) y) := by rw [← (hm _ hf).mul, ht' _ hf _ hx]
        _ = g (a x) (g (b x) y) := by rw [same _ pa,same _ pb]
        _ = g x y := by rw [← (hm _ hg).mul, ht' _ hg _ hx]
    · exact hfg (x,y) (by simp [w])
  rw [sz_prod,sz_univ] at l
  apply le_of_mul_le_mul_right _ H.pos
  change sz X * n α ≤ _
  nlinarith

end

end C125

namespace C125
open Finset

open Real
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

def Tags (s : Finset (Op α)) : Prop :=
  ∀ f ∈ s, ∀ g ∈ s, ∀ x y,
    (f x y = x ↔ g x y = x) ∧ (f x y = y ↔ g x y = y)

def flipOp (f : Op α) : Op α := fun a b => f b a
omit [Fintype α] [DecidableEq α] in
lemma flipInj : Function.Injective (@flipOp α) :=
  fun _ _ h => congrArg flipOp h

lemma Tags.rev {s : Finset (Op α)} (t : Tags s) :
    Tags (s.image flipOp) := by
  intro f hf g hg x y
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hf
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hg
  exact And.symm (t u hu v hv y x)

omit [Fintype α] [DecidableEq α] in
lemma Mono.rev {f : Op α} {e : α} (h : Mono e f) : Mono e (flipOp f) :=
  ⟨h.right,h.left,fun x y z => (h.mul z y x).symm⟩

omit [Fintype α] [DecidableEq α] in
lemma Prim.rev {f : Op α} {A : Finset α} (h : Prim A f) : Prim A (flipOp f) :=
  fun x y u => (h y x u).symm

def heavy (A : Finset α) (f : Op α) : Finset α :=
  {x | n α / 4 ≤ sz {y | f x y ∈ A}}

lemma sz_rows (s : Finset α) (P : α → α → Prop) [∀ x y, Decidable (P x y)] :
    sz {i : α × α | i.1 ∈ s ∧ P i.1 i.2} =
    ∑ x ∈ s, sz {y | P x y} := by
  simp only [sz_sum,sum_filter, Fintype.sum_prod_type]
  conv_rhs => rw [← univ_inter s,← filter_mem_eq_inter,sum_filter]
  apply sum_congr rfl
  intro x hx
  by_cases h : x ∈ s <;> simp [h]

lemma heavy_small {s : Finset (Op α)} {d : ℝ} (H : Big α)
    (hs : s.Nonempty) (h : Rich s d) (tag : Tags s)
    (A : Finset α) (f : Op α) (hf : f ∈ s) (prim : Prim A f) :
    sz (heavy A f) ≤ 4 * (d * n α) := by
  let D : Finset (α × α) := {i : α × α | i.1 ∈ heavy A f ∧ f i.1 i.2 ∈ A}
  have l : sz D ≤ d * n α ^ 2 := by
    apply determined H hs h
    intro g hg k hk E
    apply entry_inj
    intro i
    by_cases u : i ∈ D
    · have t := (mem_filter.mp u).2.2
      rcases prim _ _ t with t|t
      · exact ((tag _ hf _ hg _ _).1.mp t).trans ((tag _ hf _ hk _ _).1.mp t).symm
      · exact ((tag _ hf _ hg _ _).2.mp t).trans ((tag _ hf _ hk _ _).2.mp t).symm
    · exact E i u
  have u : sz (heavy A f) * (n α / 4) ≤ sz D := by
    unfold D
    rw [sz_rows _ (fun x y => f x y ∈ A)]
    have t : sz (heavy A f) * (n α / 4) = ∑ _ ∈ heavy A f, n α / 4 := by simp [sz]
    rw [t]
    exact sum_le_sum (fun x hx => (mem_filter.mp hx).2)
  apply le_of_mul_le_mul_right _ H.pos
  nlinarith

def anchors (A : Finset α) (f : Op α) : Finset α := by
  classical
  exact {x | ∃ y, y ≠ x ∧ f x y = x ∧ y ∉ heavy A f}

lemma anchors_small {s : Finset (Op α)} {d : ℝ} {e : α} (H : Big α)
    (hs : s.Nonempty) (h : Rich s d) (hm : ∀ g ∈ s, Mono e g)
    (tag : Tags s) (A : Finset α) (hA : n α / 4 * 3 ≤ sz A)
    (hp : ∀ g ∈ s, Prim A g)
    (f : Op α) (hf : f ∈ s) : sz (anchors A f) ≤ 8 * (2 * d * n α) := by
  classical
  let T := anchors A f
  have help : ∀ x ∈ T, ∃ y, y ≠ x ∧ f x y = x ∧ y ∉ heavy A f :=
    fun _ hx => (mem_filter.mp hx).2
  let y := fun x => if hx : x ∈ T then (help x hx).choose else x
  have spec (x) (hx : x ∈ T) :
      y x ≠ x ∧ f x (y x) = x ∧ y x ∉ heavy A f := by
    simpa [y,hx] using (help x hx).choose_spec
  apply cut y y T (fun x hx => ⟨(spec x hx).1,(spec x hx).1⟩)
  intro p
  let X := T.filter (fun x => hits y y x p)
  let D : Finset (α × α) := {i : α × α | i.1 ∈ X ∧ (i.2 ∈ A ∧ f (y i.1) i.2 ∉ A)}
  have l : sz D ≤ d * n α ^ 2 := by
    apply determined H hs h
    intro g hg k hk E
    apply entry_inj
    rintro ⟨x,z⟩
    by_cases u : (x,z) ∈ D
    · obtain ⟨wx,wz,w⟩ := (mem_filter.mp u).2
      have hx := (mem_filter.mp wx).1
      have py := (mem_filter.mp wx).2.2.1
      have yw : y x ∉ X := by
        intro q
        have : p (y x) = true := (mem_filter.mp q).2.1
        simp [py] at this
      have E1 : g (y x) z = k (y x) z := E (y x,z) (by simp [D,yw])
      -- The factor row was kept. The result of that row is outside the erased columns.
      have E2 : g (y x) z ∉ A := by
        intro q
        apply w
        change f (y x) z ∈ A
        rcases hp g hg _ _ q with o|o
        · rw [(tag _ hg _ hf _ _).1.mp o]; rw [o] at q; exact q
        · rw [(tag _ hg _ hf _ _).2.mp o]; rw [o] at q; exact q
      have E3 : g x (g (y x) z) = k x (g (y x) z) := E (x,g (y x) z)
        (by simp [D,E2])
      have s1 := (tag f hf g hg x (y x)).1.mp (spec x hx).2.1
      have s2 := (tag f hf k hk x (y x)).1.mp (spec x hx).2.1
      rw [← (hm _ hg).mul, s1, E1, ← (hm _ hk).mul, s2] at E3
      exact E3
    · exact E (x,z) u
  have b : sz X * (n α / 2) ≤ sz D := by
    unfold D
    rw [sz_rows _ (fun x z => z ∈ A ∧ f (y x) z ∉ A)]
    rw [sz_sum X, sum_mul]
    apply sum_le_sum
    intro x hx
    have t := (spec x (mem_filter.mp hx).1).2.2
    simp only [heavy,mem_filter,mem_univ,true_and,not_le] at t
    have k := sz_sdiff A {z | f (y x) z ∈ A}
    have e : A \ ({z | f (y x) z ∈ A} : Finset α) = ({z | z ∈ A ∧ f (y x) z ∉ A} : Finset α) := by
      ext z
      simp
    rw [e] at k
    linarith
  apply le_of_mul_le_mul_right _ H.pos
  change sz X * n α ≤ _
  nlinarith
end

end C125

namespace C125
open Finset

open Real
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

/-- Record which products return their first or second input. -/
def mark (f : Op α) := fun i : α × α =>
  (decide (entry f i = i.1), decide (entry f i = i.2))

def splitWitness (f : Op α) (x : α) : α × α := by
  classical
  exact if h : ∃ p : α × α, p.1 ≠ x ∧ p.2 ≠ x ∧ entry f p = x then
    h.choose else (x,x)

lemma witness_prop (f : Op α) (x : α) : splitWitness f x ≠ (x,x) →
    (splitWitness f x).1 ≠ x ∧ (splitWitness f x).2 ≠ x ∧
    entry f (splitWitness f x) = x := by
  unfold splitWitness
  split
  · next h => exact fun _ => h.choose_spec
  · simp

def Basics (f : Op α) : Finset α := {x | splitWitness f x = (x,x)}

lemma basics_prim (f : Op α) : Prim (Basics f) f := by
  intro a b h
  have h' := (mem_filter.mp h).2
  by_contra! H
  have L : ∃ p : α × α, p.1 ≠ f a b ∧ p.2 ≠ f a b ∧ entry f p = f a b :=
    ⟨(a,b),H.1.symm,H.2.symm,rfl⟩
  unfold splitWitness at h'
  rw [dif_pos L] at h'
  exact L.choose_spec.1 (congrArg Prod.fst h')

lemma sameBool (P Q : Prop) [Decidable P] [Decidable Q] :
    decide P = decide Q ↔ (P ↔ Q) := by by_cases h : P <;> simp [h]

lemma rich_stage {s : Finset (Op α)} {e : α} (H : Big α)
    (hs : s.Nonempty) (h : Rich s (1/10^10)) (hm : ∀ f ∈ s, Mono e f) :
    ∃ t ⊆ s, t.Nonempty ∧ Rich t (1/10^9) ∧ Tags t ∧
      ∃ A : Finset α, (1 - 8/10^9) * n α ≤ sz A ∧ ∀ f ∈ t, Prim A f := by
  have : Nonempty α := ⟨e⟩
  obtain ⟨u,sub,hu,D,B⟩ := fixType hs splitWitness
  obtain ⟨t,st,ht,Y,Z⟩ := fixType hu mark
  have rt : Rich t (1/10^9) := by
    have L : ell (Bool × Bool) ≤ 4 := by
      simp only [ell,n,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
      linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2*2 by norm_num)]
    rw [ell_fun,ell_prod] at B
    rw [ell_fun,n_prod] at Z
    have P := mul_le_mul_of_nonneg_right H.1 (mul_nonneg H.pos.le H.lpos.le)
    have Q := mul_le_mul_of_nonneg_left H.2 (sq_nonneg (n α))
    unfold Rich at *
    linarith only [B,Z,h,P,Q,mul_le_mul_of_nonneg_left L (sq_nonneg (n α)),sq_nonneg (n α),mul_pos H.pos H.lpos]
  refine ⟨t,st.trans sub,ht,rt,?_,?_⟩
  · intro f hf g hg x y
    have z := congrFun (Y f hf g hg) (x,y)
    exact ⟨(sameBool _ _).mp (congrArg Prod.fst z),(sameBool _ _).mp (congrArg Prod.snd z)⟩
  obtain ⟨f,hf⟩ := ht
  refine ⟨Basics f, ?_, ?_⟩
  · have T (x) (hx : x ∈ (Basics f)ᶜ) : splitWitness f x ≠ (x,x) := by
      simpa [Basics] using hx
    have q := fewDec H (show t.Nonempty from ⟨f,hf⟩) rt (fun p hp => hm _ (sub (st hp)))
      (fun x => (splitWitness f x).1) (fun x => (splitWitness f x).2) (Basics f)ᶜ
      (fun x hx => ⟨(witness_prop _ _ (T x hx)).1,(witness_prop _ _ (T x hx)).2.1⟩)
      (by
        intro p hp x hx
        rw [D _ (st hf) _ (st hp)]
        exact (witness_prop p x (by rw [← D _ (st hf) _ (st hp)]; exact T x hx)).2.2)
    rw [sz_compl] at q
    linarith
  · intro p hp
    have eq : Basics f = Basics p := by unfold Basics; rw [D _ (st hf) _ (st hp)]
    rw [eq]
    exact basics_prim _

/-- The off-diagonal block obtained by deleting heavy rows, heavy columns, and
letters anchored on the corresponding light side. -/
structure Square (A : Finset α) (f : Op α) : Prop where
  prim : Prim A f
  out : ∀ {a b}, a ∈ A → b ∈ A → a ≠ b → f a b ∉ A

lemma squares {s : Finset (Op α)} {e : α} (H : Big α)
    (hs : s.Nonempty) (h : Rich s (1/10^10)) (hm : ∀ f ∈ s, Mono e f) :
    ∃ t ⊆ s, t.Nonempty ∧ Rich t (1/10^9) ∧ Tags t ∧
      ∃ G : Finset α, (1 - 1/10^7) * n α ≤ sz G ∧ ∀ f ∈ t, Square G f := by
  obtain ⟨t,sub,ht,rt,tag,A,a,prim⟩ := rich_stage H hs h hm
  have a' : n α / 4 * 3 ≤ sz A := by linarith [H.pos]
  have m : ∀ g ∈ t, Mono e g := fun g hg => hm _ (sub hg)
  let v := t.image flipOp
  have rev : Rich v (1/10^9) := by
    unfold v Rich bits
    rw [card_image_of_injective _ flipInj]
    exact rt
  have mv : ∀ g ∈ v, Mono e g := by
    intro g hg
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hg
    exact (m _ hp).rev
  have pv : ∀ g ∈ v, Prim A g := by
    intro g hg
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hg
    exact (prim _ hp).rev
  obtain ⟨f,hf⟩ := ht
  have hfv : flipOp f ∈ v := mem_image_of_mem _ hf
  let R := heavy A f ∪ anchors A f
  let C := heavy A (flipOp f) ∪ anchors A (flipOp f)
  let G := A \ (R ∪ C)
  refine ⟨t,sub,⟨f,hf⟩,rt,tag,G,?_,?_⟩
  · have b1 := heavy_small H (show t.Nonempty from ⟨f,hf⟩) rt tag A f hf (prim _ hf)
    have b2 := heavy_small H ((show t.Nonempty from ⟨f,hf⟩).image flipOp) rev tag.rev A _ hfv (pv _ hfv)
    have b3 := anchors_small H (show t.Nonempty from ⟨f,hf⟩) rt m tag A a' prim f hf
    have b4 := anchors_small H ((show t.Nonempty from ⟨f,hf⟩).image flipOp) rev mv tag.rev A a' pv _ hfv
    have c1 : sz R ≤ _ := sz_union (heavy A f) (anchors A f)
    have c2 : sz C ≤ _ := sz_union (heavy A (flipOp f)) (anchors A (flipOp f))
    have c3 := sz_union R C
    have c4 : sz A - sz (R ∪ C) ≤ sz G := sz_sdiff _ _
    linarith [H.pos]
  · intro p hp
    have Gsub : G ⊆ A := sdiff_subset
    constructor
    · exact fun _ _ q => prim _ hp _ _ (Gsub q)
    · intro x y hx hy hxy w
      have ex : x ∉ R ∪ C := (mem_sdiff.mp hx).2
      have ey : y ∉ R ∪ C := (mem_sdiff.mp hy).2
      rcases prim _ hp _ _ (Gsub w) with p1|p2
      · have q : y ∉ heavy A f := fun u => ey (mem_union_left _ (mem_union_left _ u))
        have b : x ∈ anchors A f := by
          exact mem_filter.mpr ⟨mem_univ _,y,hxy.symm,(tag _ hp _ hf _ _).1.mp p1,q⟩
        exact ex (mem_union_left _ (mem_union_right _ b))
      · have q : x ∉ heavy A (flipOp f) :=
          fun u => ex (mem_union_right _ (mem_union_left _ u))
        have b : y ∈ anchors A (flipOp f) := by
          exact mem_filter.mpr ⟨mem_univ _,x,hxy,(tag _ hp _ hf _ _).2.mp p2,q⟩
        exact ey (mem_union_right _ (mem_union_right _ b))
end

end C125

/-! ## Two orders and the cost of a small joint fiber -/
namespace C125
open Finset

open Real
noncomputable section
variable {α β γ : Type} [Fintype α] [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-- Fiber of a record inside a finite list of possibilities. -/
def cls (D : Finset α) (P : α → β) (a : α) : Finset α :=
  D.filter (fun b => P b = P a)

omit [Fintype α] [DecidableEq α] in
lemma cls_in {D : Finset α} {P : α → β} {a : α} (ha : a ∈ D) :
    a ∈ cls D P a := mem_filter.mpr ⟨ha,rfl⟩

omit [Fintype α] [DecidableEq α] in
lemma cls_eq {s D : Finset α} {P : α → β} {a : α}
    (hs : s.Nonempty) (sub : s ⊆ D) (const : ∀ b ∈ s, P b = P a) :
    bits s ≤ bits (cls D P a) :=
  bits_mono hs (card_le_card fun _ hb => mem_filter.mpr ⟨sub hb,const _ hb⟩)

omit [DecidableEq α] in
lemma filter_cost {D : Finset α} {P : α → β} {s : Finset α} {l : ℝ}
    (hs : s.Nonempty) (sub : s ⊆ D)
    (h : ∀ a ∈ s, l ≤ bits (cls D P a)) :
    bits (s.image P) ≤ ell α - l := by
  have hp : (#(s.image P) : ℝ) * exp l ≤ (n α) := by
    calc
      _ = ∑ _v ∈ s.image P, exp l := by simp
      _ ≤ ∑ v ∈ s.image P, sz (D.filter (fun b => P b = v)) := by
        apply sum_le_sum
        intro v hv
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
        change exp l ≤ sz (cls D P a)
        have k := exp_le_exp.mpr (h a ha)
        change exp l ≤ exp (log (sz (cls D P a))) at k
        rwa [exp_log (sz_pos ⟨a,cls_in (sub ha)⟩)] at k
      _ ≤ ∑ v ∈ D.image P, sz (D.filter (fun b => P b = v)) :=
        sum_le_sum_of_subset_of_nonneg (image_mono P sub) (by intros; apply sz_nn)
      _ = sz D := by
        unfold sz
        rw [← Nat.cast_sum, ← card_eq_sum_card_image]
      _ ≤ n α := sz_total D
  have pos : 0 < (#(s.image P) : ℝ) := sz_pos (hs.image P)
  have k := log_le_log (mul_pos pos (exp_pos _)) hp
  rw [log_mul pos.ne' (exp_pos _).ne',log_exp] at k
  exact le_sub_iff_add_le.mpr k

def pairRec (P : α → β) (Q : α → γ) (a : α) := (P a,Q a)

/-- A label in a small joint fiber with two large marginal fibers is itself
drawn from a small list. This is the only two-direction counting estimate. -/
lemma rare {s D : Finset α} (hs : s.Nonempty) (sub : s ⊆ D)
    (P : α → β) (Q : α → γ)
    (hp : ∀ a ∈ s, (98/100) * ell α ≤ bits (cls D P a))
    (hq : ∀ a ∈ s, (98/100) * ell α ≤ bits (cls D Q a))
    (hu : ∀ a ∈ s, bits (cls D (pairRec P Q) a) ≤ (9/10) * ell α) :
    bits s ≤ (94/100) * ell α := by
  obtain ⟨u,su,ne,E,B⟩ := fixField hs (pairRec P Q)
  obtain ⟨a,ha⟩ := ne
  have l := (cls_eq (s:=u) (P:=pairRec P Q) (a:=a) ⟨a,ha⟩ (su.trans sub) (fun b hb => E b hb a ha)).trans (hu _ (su ha))
  have b : bits (s.image (pairRec P Q)) ≤ bits (s.image P) + bits (s.image Q) := by
    have i : s.image (pairRec P Q) ⊆ (s.image P) ×ˢ (s.image Q) := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩
    apply (bits_mono (hs.image _) (card_le_card i)).trans
    change log (sz ((s.image P) ×ˢ (s.image Q))) ≤ log (sz (s.image P)) + log (sz (s.image Q))
    rw [sz_prod,log_mul (sz_pos (hs.image P)).ne' (sz_pos (hs.image Q)).ne']
  linarith [filter_cost hs sub hp,filter_cost hs sub hq]

end

end C125

namespace C125
open Finset

open Real
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

def Live (G : Finset α) (i : α × α) : Prop :=
  i.1 ∈ G ∧ i.2 ∈ G ∧ i.1 ≠ i.2

def outside (G : Finset α) : Finset (α × α) := by
  classical
  exact {i | ¬ Live G i}

omit [DecidableEq α] in
lemma outside_spec {G : Finset α} {i : α × α} :
    i ∈ outside G ↔ ¬ Live G i := by simp [outside]

lemma outside_size (H : Big α) {G : Finset α} {a : ℝ}
    (ha : (1-a) * n α ≤ sz G) :
    sz (outside G) ≤ (2*a + 1/10^14) * n α ^ 2 := by
  let D : Finset (α × α) := univ.image (fun x => (x,x))
  have sub : outside G ⊆ (Gᶜ ×ˢ (univ : Finset α)) ∪
        ((univ : Finset α) ×ˢ Gᶜ) ∪ D := by
    rintro ⟨x,y⟩ hu
    have h : ¬ (x ∈ G ∧ y ∈ G ∧ x ≠ y) := outside_spec.mp hu
    by_cases e : x = y
    · subst y; exact mem_union_right _ (mem_image_of_mem _ (mem_univ x))
    · apply mem_union_left
      simp
      tauto
  have d : sz D ≤ n α :=
    Nat.cast_le.mpr (card_image_le.trans (le_of_eq card_univ))
  have k := (sz_mono sub).trans (sz_union _ _)
  have K := k.trans (add_le_add_left (sz_union _ _) _)
  rw [sz_prod,sz_prod,sz_compl,sz_univ] at K
  linarith [mul_le_mul_of_nonneg_right ha H.pos.le,mul_le_mul_of_nonneg_right H.1 H.pos.le]

/-- A family with common values on the complement and all diagonal entries. -/
structure Box (G : Finset α) (e : α) (s : Finset (Op α)) : Prop where
  m : ∀ f ∈ s, Mono e f
  sq : ∀ f ∈ s, Square G f
  fixed : ∀ f ∈ s, ∀ g ∈ s, ∀ i, ¬ Live G i → entry f i = entry g i

variable {G : Finset α} {s : Finset (Op α)} {e : α}

lemma freeze {d a : ℝ} (H : Big α)
    (hs : s.Nonempty) (h : Rich s d) (hm : ∀ g ∈ s, Mono e g)
    (hg : ∀ f ∈ s, Square G f) (ha : (1-a) * n α ≤ sz G) :
    ∃ t ⊆ s, t.Nonempty ∧ Box G e t ∧ Rich t (d + 2*a + 1/10^14) := by
  let recd : Op α → outside G → α := fun f i => entry f i
  obtain ⟨t,sub,nt,k,b⟩ := fixType hs recd
  refine ⟨t,sub,nt,⟨fun f hf => hm f (sub hf),fun f hf => hg f (sub hf),?_⟩,?_⟩
  · intro f hf g gh i hi
    exact congrFun (k f hf g gh) ⟨i,outside_spec.mpr hi⟩
  rw [ell_fun,n_sub] at b
  unfold Rich at *
  linarith [mul_le_mul_of_nonneg_right (outside_size H ha) H.lpos.le]

/-- A profile restricted by a rank. Diagonal incidences are excluded. -/
def prof (G : Finset α) (f : Op α) (r : α × α → ℕ) (i : α × α)
    (u : α) (z : α) : Option α × Option α :=
  (if z ∈ G ∧ z ≠ i.1 ∧ r (z,i.1) < r i then some (f z u) else none,
   if z ∈ G ∧ z ≠ i.2 ∧ r (i.2,z) < r i then some (f u z) else none)

def dom (s : Finset (Op α)) (i : α × α) : Finset α :=
  s.image (fun p => entry p i)

omit [Fintype α] [DecidableEq α] in
lemma Box.same {f g : Op α} (B : Box G e s) (hf : f ∈ s) (hg : g ∈ s)
    {x y : α} (h : ¬ (x ∈ G ∧ y ∈ G ∧ x ≠ y)) : f x y = g x y :=
  B.fixed f hf g hg (x,y) h

omit [Fintype α] in
lemma Box.step (B : Box G e s) {r : α × α → ℕ} {f p q : Op α}
    (hf : f ∈ s) (hp : p ∈ s) (hq : q ∈ s)
    {i : α × α} (hi : Live G i)
    (h : ∀ j, r j < r i → entry p j = entry q j) :
    prof G f r i (entry p i) = prof G f r i (entry q i) := by
  rcases i with ⟨x,y⟩
  obtain ⟨hx,hy,hxy⟩ := hi
  have px := (B.sq _ hp).out hx hy hxy
  have qx := (B.sq _ hq).out hx hy hxy
  funext z
  unfold prof
  simp only [entry]
  congr 1
  · split
    · next u =>
      obtain ⟨hz,hz',hzr⟩ := u
      have w : p z x = q z x := h (z,x) hzr
      have t : p z x ∉ G := (B.sq _ hp).out hz hx hz'
      rw [B.same hf hp (y:=p x y) (by tauto),B.same hf hq (y:=q x y) (by tauto),
          ← (B.m _ hp).mul, ← (B.m _ hq).mul,←w,B.same hp hq (x:=p z x) (by tauto)]
    · rfl
  · split
    · next u =>
      obtain ⟨hz,hz',hzr⟩ := u
      have w : p y z = q y z := h (y,z) hzr
      have t : p y z ∉ G := (B.sq _ hp).out hy hz hz'.symm
      rw [B.same hf hp (x:=p x y) (by tauto),B.same hf hq (x:=q x y) (by tauto),
          (B.m _ hp).mul, (B.m _ hq).mul,←w,B.same hp hq (y:=p y z) (by tauto)]
    · rfl
end

end C125

namespace C125
open Finset

open Real
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G : Finset α} {s t : Finset (Op α)} {e : α} {r q : α × α → ℕ} {f : Op α}

def thin (G : Finset α) (f : Op α) (r : α × α → ℕ)
    (s : Finset (Op α)) (p : Op α) (i : α × α) : Prop :=
  bits (cls (dom s i) (prof G f r i) (entry p i)) ≤ 98/100 * ell α

def choices (G : Finset α) (f : Op α) (r q : α × α → ℕ)
    (s : Finset (Op α)) (p : Op α) (i : α × α) : Finset α :=
  cls (dom s i) (pairRec (prof G f r i) (prof G f q i)) (entry p i)

def weak (G : Finset α) (f : Op α) (r q : α × α → ℕ)
    (s : Finset (Op α)) (p : Op α) (i : α × α) : Prop :=
  bits (choices G f r q s p i) ≤ 9/10 * ell α

lemma charge_thin {d : ℝ} (H : Big α) (B : Box G e s) (hf : f ∈ s)
    (sub : t ⊆ s) (nt : t.Nonempty) (rt : Rich t d)
    (D : Finset (α × α))
    (h : ∀ i ∈ D, Live G i ∧ ∀ p ∈ t, thin G f r s p i) :
    1/50 * sz D ≤ d * n α ^ 2 := by
  apply discount H nt rt D r
  intro i hi u su nu k
  obtain ⟨p,hp⟩ := nu
  obtain ⟨live,pos⟩ := h i hi
  have L : bits (u.image (fun a => entry a i)) ≤
      bits (cls (dom s i) (prof G f r i) (entry p i)) := by
    apply cls_eq ((show u.Nonempty from ⟨p,hp⟩).image _) (image_mono _ (su.trans sub))
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact B.step hf (sub (su ha)) (sub (su hp)) live (k a ha p hp)
  have R := pos _ (su hp)
  unfold thin at R
  linarith

lemma charge_rare {d : ℝ} (H : Big α)
    (sub : t ⊆ s) (nt : t.Nonempty) (rt : Rich t d)
    (D : Finset (α × α))
    (h : ∀ i ∈ D, ∀ p ∈ t, weak G f r q s p i ∧
      ¬thin G f r s p i ∧ ¬thin G f q s p i) :
    1/50 * sz D ≤ d * n α ^ 2 := by
  apply discount H nt rt D (fun _ => 0)
  intro i hi u su nu k
  have L : bits (u.image (fun p => entry p i)) ≤ (94/100) * ell α := by
    apply rare (nu.image _) (show u.image (fun p => entry p i) ⊆ dom s i from
      image_mono _ (su.trans sub)) (prof G f r i) (prof G f q i)
    · intro a ha
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
      exact le_of_not_ge ((h i hi _ (su hp)).2.1)
    · intro a ha
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
      exact le_of_not_ge ((h i hi _ (su hp)).2.2)
    · intro a ha
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
      exact (h i hi _ (su hp)).1
  linarith [H.lpos]

def flags (G : Finset α) (f : Op α) (r q : α × α → ℕ)
    (s : Finset (Op α)) (p : Op α) (i : α × α) : Bool × Bool × Bool := by
  classical
  exact (decide (thin G f r s p i),decide (thin G f q s p i),decide (weak G f r q s p i))

lemma count_weak {d : ℝ} (H : Big α) (B : Box G e s)
    (hs : s.Nonempty) (h : Rich s d) (r q : α × α → ℕ) :
    ∃ f ∈ s, ∃ p ∈ s, ∃ D : Finset (α × α),
      sz D ≤ 150 * (d + 1/10^12) * n α ^ 2 ∧
      ∀ i, Live G i → i ∉ D → 9/10 * ell α < bits (choices G f r q s p i) := by
  classical
  obtain ⟨f,hf⟩ := hs
  obtain ⟨t,st,nt,k,b⟩ := fixType (show s.Nonempty from ⟨f,hf⟩) (flags G f r q s)
  have rt : Rich t (d + 1/10^12) := by
    rw [ell_fun,n_prod] at b
    have L : ell (Bool × Bool × Bool) ≤ 8 := by
      simp only [ell,n,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
      linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2*(2*2) by norm_num)]
    unfold Rich at *
    linarith [mul_le_mul_of_nonneg_left L (sq_nonneg (n α)),
      mul_le_mul_of_nonneg_left H.2 (sq_nonneg (n α)), sq_nonneg (n α)]
  obtain ⟨p,hp⟩ := nt
  have C (a) (ha : a ∈ t) (i) :
      (thin G f r s p i ↔ thin G f r s a i) ∧
      (thin G f q s p i ↔ thin G f q s a i) ∧
      (weak G f r q s p i ↔ weak G f r q s a i) := by
    have b := congrFun (k p hp a ha) i
    have q := congrArg Prod.snd b
    exact ⟨(sameBool _ _).mp (congrArg Prod.fst b),
      (sameBool _ _).mp (congrArg Prod.fst q),(sameBool _ _).mp (congrArg Prod.snd q)⟩
  let P : Finset (α × α) := {i | Live G i ∧ thin G f r s p i}
  let Q : Finset (α × α) := {i | Live G i ∧ thin G f q s p i}
  let U : Finset (α × α) := {i | weak G f r q s p i ∧ ¬thin G f r s p i ∧ ¬thin G f q s p i}
  have l := charge_thin (r:=r) H B hf st ⟨p,hp⟩ rt P (by
    intro i hi
    obtain ⟨l,u⟩ := (mem_filter.mp hi).2
    exact ⟨l,fun a ha => (C _ ha i).1.mp u⟩)
  have m := charge_thin (r:=q) H B hf st ⟨p,hp⟩ rt Q (by
    intro i hi
    obtain ⟨l,u⟩ := (mem_filter.mp hi).2
    exact ⟨l,fun a ha => (C _ ha i).2.1.mp u⟩)
  have w := charge_rare (G:=G) (f:=f) (r:=r) (q:=q) H st ⟨p,hp⟩ rt U (by
    intro i hi a ha
    obtain ⟨u,j,v⟩ := (mem_filter.mp hi).2
    exact ⟨(C _ ha i).2.2.mp u, (C _ ha i).1.not.mp j,(C _ ha i).2.1.not.mp v⟩)
  refine ⟨f,hf,p,st hp,P ∪ Q ∪ U,?_,?_⟩
  · linarith [sz_union (P ∪ Q) U,sz_union P Q]
  intro i hi hD
  by_contra! hh
  have hW : weak G f r q s p i := hh
  simp [P,Q,U,hi,hW] at hD
  tauto
end

end C125

/-! ## Recovering complete translation profiles -/
namespace C125
open Finset

open Real
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

def ord (i : α × α) := (Fintype.equivFin (α × α) i).val
def opp (i : α × α) := Fintype.card (α × α) - ord i
omit [DecidableEq α] in
lemma separate {i j : α × α} (h : i ≠ j) :
    ord j < ord i ∨ opp j < opp i := by
  have a : ord i < Fintype.card (α × α) := (Fintype.equivFin _ i).isLt
  have b : ord j < Fintype.card (α × α) := (Fintype.equivFin _ j).isLt
  have t : ord i ≠ ord j := fun q => h ((Fintype.equivFin _).injective (Fin.ext q))
  unfold opp
  omega

def variants (G : Finset α) (f : Op α) (s : Finset (Op α)) (p : Op α)
    (x y : α) := choices G f ord opp s p (x,y)

variable {G : Finset α} {s : Finset (Op α)} {e x y u : α} {f p : Op α}

lemma member_variant (h : u ∈ variants G f s p x y) :
    ∃ q ∈ s, q x y = u := mem_image.mp (mem_filter.mp h).1

lemma profile_variant (h : u ∈ variants G f s p x y) {z : α} (hz : z ∈ G) :
    (z ≠ x → f z u = f z (p x y)) ∧ (z ≠ y → f u z = f (p x y) z) := by
  have L := (mem_filter.mp h).2
  change (prof G f ord (x,y) u, prof G f opp (x,y) u) =
    (prof G f ord (x,y) (p x y), prof G f opp (x,y) (p x y)) at L
  have r := congrFun (congrArg Prod.fst L) z
  have q := congrFun (congrArg Prod.snd L) z
  constructor
  · intro zx
    rcases separate (show (x,y) ≠ (z,x) by simp; tauto) with w|w
    · simpa [prof,hz,zx,w] using congrArg Prod.fst r
    · simpa [prof,hz,zx,w] using congrArg Prod.fst q
  · intro zy
    rcases separate (show (x,y) ≠ (y,z) by simp; tauto) with w|w
    · simpa [prof,hz,zy,w] using congrArg Prod.snd r
    · simpa [prof,hz,zy,w] using congrArg Prod.snd q

lemma Box.idem (B : Box G e s) (hf : f ∈ s)
    (hx : x ∈ G) (hy : y ∈ G) (xy : x ≠ y) (xx : f x x = x)
    (h : u ∈ variants G f s p x y) : f x u = u := by
  obtain ⟨q,hq,rfl⟩ := member_variant h
  have out := (B.sq _ hq).out hx hy xy
  rw [B.same hf hq (y:=q x y) (by tauto),← (B.m _ hq).mul,
    B.same hq hf (x:=x) (y:=x) (by tauto),xx]

omit [Fintype α] in
lemma Square.whole {f : Op α} (B : Square G f)
    (h : ∀ a ∈ G, f a a ≠ a) : Block G f := by
  refine ⟨B.prim,?_⟩
  intro x y hx hy t
  by_cases p : x = y
  · subst y
    exact h _ hx ((B.prim _ _ t).elim id id)
  · exact B.out hx hy p t

lemma Box.can (B : Box G e s) (hf : f ∈ s) (hp : p ∈ s)
    (hb : ∀ a ∈ G, f a a ≠ a)
    (hx : x ∈ G) (hy : y ∈ G) (_xy : x ≠ y)
    (h : u ∈ variants G f s p x y) : Can G e p x y u := by
  obtain ⟨q,hq,rfl⟩ := member_variant h
  have whole (v) (hv : v ∈ s) : Block G v :=
    (B.sq _ hv).whole (fun a ha => by rw [B.same hv hf (x:=a) (y:=a) (by tauto)]; exact hb a ha)
  have oo := (whole _ hq).out hx hy
  have oo' := (whole _ hp).out hx hy
  refine ⟨q,B.m _ hq,whole _ hq,fun a b t => B.same hq hp (by tauto),rfl,?_⟩
  intro z hz
  have U := profile_variant h hz
  constructor
  · by_cases t : z = y
    · subst z
      have yy := (whole _ hp).out hy hy
      rw [B.same hp hq (x:=q x y) (by tauto),(B.m _ hq).mul,(B.m _ hp).mul,
        B.same hq hp (x:=y) (y:=y) (by tauto), B.same hq hp (y:=p y y) (by tauto)]
    · rw [B.same hp hf (x:=q x y) (by tauto),B.same hp hf (x:=p x y) (by tauto),U.2 t]
  · by_cases t : z = x
    · subst z
      have xx := (whole _ hp).out hx hx
      rw [B.same hp hq (y:=q x y) (by tauto),← (B.m _ hq).mul,← (B.m _ hp).mul,
        B.same hq hp (x:=x) (y:=x) (by tauto),B.same hq hp (x:=p x x) (by tauto)]
    · rw [B.same hp hf (y:=q x y) (by tauto),B.same hp hf (y:=p x y) (by tauto),U.1 t]

end

end C125

/-! ## Eliminating idempotents and locating a variable star -/
namespace C125
open Finset

open Real
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

/-- Counting disjoint sets of ordered distinct pairs. -/
lemma few_axes (H : Big α) (X : Finset α) (V : α → Finset α)
    (size : ∀ x ∈ X, 9/10 * ell α < bits (V x))
    (orth : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      ∀ a ∈ V x, ∀ b ∈ V x, a ∈ V y → b ∈ V y → a = b) :
    sz X ≤ 1/10^6 * n α := by
  classical
  let D (x : α) := ((V x) ×ˢ (V x)).filter (fun i => i.1 ≠ i.2)
  have d : ∀ x ∈ X, 10^6 * n α ≤ sz (D x) := by
    intro x hx
    have h := size x hx
    have hv : (V x).Nonempty := by
      by_contra! c
      rw [c] at h
      simp [bits] at h
      linarith [H.lpos]
    have r := sz_pos hv
    change 9/10 * ell α < log (sz (V x)) at h
    have ll : 2 * 10^6 * n α ≤ (sz (V x))^2 := by
      apply (log_le_log_iff (by have := H.pos; positivity) (by positivity)).mp
      rw [log_mul (by norm_num) H.pos.ne',log_pow]
      change _ + ell α ≤ _
      norm_num
      linarith [H.2, log_le_sub_one_of_pos (show (0:ℝ) < 2000000 by norm_num)]
    have l : 2 ≤ sz (V x) := by
      nlinarith [H.1]
    have u := sz_sdiff ((V x) ×ˢ (V x)) (univ.image (fun y : α => (y,y)))
    have q : ((V x) ×ˢ (V x)) \ (univ.image (fun y : α => (y,y))) ⊆ D x := by
      intro i hi
      obtain ⟨a,b⟩ := mem_sdiff.mp hi
      apply mem_filter.mpr
      refine ⟨a,fun k => b ?_⟩
      exact mem_image.mpr ⟨i.1,mem_univ _,Prod.ext rfl k⟩
    have c := u.trans (sz_mono q)
    have z : sz (univ.image (fun y : α => (y,y))) ≤ n α :=
      Nat.cast_le.mpr (card_image_le.trans (le_of_eq card_univ))
    rw [sz_prod] at c
    linarith [H.pos]
  have dd : (X : Set α).PairwiseDisjoint D := by
    intro x hx y hy ne
    rw [Function.onFun,disjoint_left]
    intro i ix iy
    obtain ⟨a,b⟩ := mem_filter.mp ix
    have c := (mem_filter.mp iy).1
    obtain ⟨l,r⟩ := mem_product.mp a
    obtain ⟨u,v⟩ := mem_product.mp c
    exact b (orth x hx y hy ne i.1 l i.2 r u v)
  have k : sz X * (10^6 * n α) ≤ n α * n α := by
    calc
      _ = ∑ _x ∈ X, 10^6 * n α := by simp [sz]
      _ ≤ ∑ x ∈ X, sz (D x) := sum_le_sum d
      _ = sz (X.biUnion D) := by unfold sz; rw [card_biUnion dd,Nat.cast_sum]
      _ ≤ _ := by rw [← n_prod]; exact sz_total _
  apply le_of_mul_le_mul_right _ H.pos
  linarith

variable {s : Finset (Op α)} {G : Finset α} {f p : Op α} {e : α}

lemma few_idem (H : Big α) (B : Box G e s) (hf : f ∈ s)
    (hG : (1 - 1/10^7) * n α ≤ sz G)
    (D : Finset (α × α)) (hD : sz D ≤ 32/10^6 * n α ^ 2)
    (h : ∀ i, Live G i → i ∉ D → 9/10 * ell α < bits (choices G f ord opp s p i)) :
    sz {x ∈ G | f x x = x} ≤ 38/10^6 * n α := by
  classical
  let I := {x ∈ G | f x x = x}
  let X := {x ∈ I | ∃ y ∈ G, x ≠ y ∧ (x,y) ∉ D}
  have help : ∀ x ∈ X, ∃ y ∈ G, x ≠ y ∧ (x,y) ∉ D := fun _ hx => (mem_filter.mp hx).2
  let y := fun x => if hx : x ∈ X then (help x hx).choose else x
  let V := fun x => variants G f s p x (y x)
  have P (x) (hx : x ∈ X) : x ∈ G ∧ f x x = x ∧ y x ∈ G ∧ x ≠ y x ∧ (x,y x) ∉ D := by
    obtain ⟨a,b⟩ := mem_filter.mp (mem_filter.mp hx).1
    exact ⟨a,b,by simpa [y,hx] using (help _ hx).choose_spec⟩
  have l : sz X ≤ 1/10^6 * n α := by
    apply few_axes H X V
    · intro x hx
      obtain ⟨u,_,v,w,z⟩ := P x hx
      exact h (x,y x) ⟨u,v,w⟩ z
    intro x hx t ht xt a ax b bx at' bt
    obtain ⟨u,xx,v,w,_⟩ := P x hx
    have A := (profile_variant at' u).1 xt
    have C := (profile_variant bt u).1 xt
    rw [B.idem hf u v w xx ax] at A
    rw [B.idem hf u v w xx bx] at C
    exact A.trans C.symm
  let Δ := univ.image (fun x : α => (x,x))
  have sub : (I \ X) ×ˢ G ⊆ D ∪ Δ := by
    rintro ⟨x,z⟩ hz
    obtain ⟨w,u⟩ := mem_product.mp hz
    obtain ⟨hx,v⟩ := mem_sdiff.mp w
    by_cases eq : x = z
    · subst z; exact mem_union_right _ (mem_image_of_mem _ (mem_univ x))
    by_contra! q
    apply v
    exact mem_filter.mpr ⟨hx,z,u,eq,fun r => q (mem_union_left _ r)⟩
  have b := (sz_mono sub).trans (sz_union _ _)
  rw [sz_prod] at b
  have z : sz Δ ≤ n α := Nat.cast_le.mpr (card_image_le.trans (le_of_eq card_univ))
  have b' := mul_le_mul_of_nonneg_left hG (sz_nn (I \ X))
  have l' := mul_le_mul_of_nonneg_right (sz_sdiff I X) H.pos.le
  change sz I ≤ _
  apply le_of_mul_le_mul_right _ H.pos
  linarith [sq_nonneg (n α),mul_le_mul_of_nonneg_right H.1 H.pos.le, mul_le_mul_of_nonneg_right l H.pos.le]

end

end C125

namespace C125
open Finset

open Real
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

def edges (S : Finset (α × α)) (x : α) := S.filter (fun i => i.1 = x ∨ i.2 = x)

lemma high_degree (H : Big α) (S : Finset (α × α))
    (hl : 97/100 * n α ^ 2 ≤ sz S) (hn : ∀ i ∈ S, i.1 ≠ i.2) :
    ∃ x, 19/10 * n α ≤ sz (edges S x) := by
  have U : ∑ x, sz (edges S x) = sz S * 2 := by
    unfold edges
    rw [sz_swap univ S (fun x i => i.1 = x ∨ i.2 = x), sz_sum S, sum_mul]
    apply sum_congr rfl
    intro i hi
    have eq : ({x : α | i.1 = x ∨ i.2 = x} : Finset α) = ({i.1,i.2} : Finset α) := by
      ext x; simp [eq_comm]
    rw [eq]
    simp [sz,hn i hi]
  by_contra! q
  have r : ∑ x, sz (edges S x) ≤ n α * (19/10 * n α) := by
    simpa [n] using sum_le_sum (s := (univ : Finset α)) (fun x _ => (q x).le)
  linarith [sq_pos_of_pos H.pos]

variable {s : Finset (Op α)} {e : α}

lemma only_block (H : Big α) (hs : s.Nonempty)
    (h : Rich s (1/10^10)) (hm : ∀ f ∈ s, Mono e f) :
    ∃ t ⊆ s, t.Nonempty ∧ Rich t (1/10^9) ∧
      ∃ A : Finset α, (1 - 4/10^5) * n α ≤ sz A ∧ ∀ f ∈ t, Block A f := by
  obtain ⟨t,sub,nt,rt,tag,G,a,sq⟩ := squares H hs h hm
  obtain ⟨v,sv,nv,B,rv⟩ := freeze H nt rt (fun _ hu => hm _ (sub hu)) sq a
  obtain ⟨f,hf,p,hp,D,d,good⟩ := count_weak H B nv rv ord opp
  have I := few_idem H B hf a D
    (d.trans (by apply mul_le_mul_of_nonneg_right _ (sq_nonneg _); norm_num)) good
  let A := G \ {x ∈ G | f x x = x}
  refine ⟨t,sub,nt,rt,A,?_,?_⟩
  · have k : sz G - sz {x ∈ G | f x x = x} ≤ sz A := sz_sdiff _ _
    linarith [H.pos]
  intro u hu
  have p : Prim A u := fun _ _ q => (sq _ hu).prim _ _ (mem_sdiff.mp q).1
  refine ⟨p,?_⟩
  intro x y hx hy q
  by_cases v : x = y
  · subst y
    have xx := (p _ _ q).elim id id
    have fx : f x x = x := by
      exact (tag u hu f (sv hf) x x).1.mp xx
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,fx⟩)
  · exact (sq _ hu).out (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 v (mem_sdiff.mp q).1

lemma rich_star (H : Big α) (hs : s.Nonempty)
    (h : Rich s (1/10^10)) (hm : ∀ f ∈ s, Mono e f) :
    ∃ p ∈ s, ∃ A : Finset α, Block A p ∧ ∃ x ∈ A,
    ∃ T : Finset (α × α), 19/10 * n α ≤ sz T ∧ ∀ i ∈ T,
      Live A i ∧ (i.1 = x ∨ i.2 = x) ∧
      ∃ U : Finset α, 9/10 * ell α < bits U ∧ ∀ b ∈ U, Can A e p i.1 i.2 b := by
  classical
  obtain ⟨t,sub,nt,rt,A,a,block⟩ := only_block H hs h hm
  have sq : ∀ f ∈ t, Square A f := fun u hu =>
    ⟨(block _ hu).prim,fun h1 h2 _ => (block _ hu).out h1 h2⟩
  obtain ⟨v,sv,nv,B,rv⟩ := freeze H nt rt (fun _ hu => hm _ (sub hu)) sq a
  obtain ⟨f,hf,p,hp,D,d,good⟩ := count_weak H B nv rv ord opp
  let S := (outside A ∪ D)ᶜ
  have l : 97/100 * n α ^ 2 ≤ sz S := by
    unfold S
    rw [sz_compl,n_prod]
    linarith [sz_union (outside A) D,outside_size H a,sq_nonneg (n α)]
  have P (i : α × α) (hi : i ∈ S) : Live A i ∧ i ∉ D := by
    simpa [S,outside_spec] using hi
  obtain ⟨x,X⟩ := high_degree H S l (fun i hi => (P i hi).1.2.2)
  have hx : x ∈ A := by
    have ne : (edges S x).Nonempty := by
      apply card_pos.mp
      have z : 0 < sz (edges S x) := by linarith [H.pos]
      exact Nat.cast_pos.mp z
    obtain ⟨i,hi⟩ := ne
    obtain ⟨u,c⟩ := mem_filter.mp hi
    rcases c with u'|u'
    · rw [← u']; exact (P i u).1.1
    · rw [← u']; exact (P i u).1.2.1
  refine ⟨p,sub (sv hp),A,block p (sv hp),x,hx,edges S x,X,?_⟩
  rintro ⟨u,w⟩ h
  obtain ⟨k,b⟩ := mem_filter.mp h
  obtain ⟨live,hD⟩ := P (u,w) k
  refine ⟨live,b,_,good _ live hD,?_⟩
  intro t ht
  apply B.can hf hp _ live.1 live.2.1 live.2.2 ht
  intro z hz zz
  exact (block f (sv hf)).out hz hz (zz.symm ▸ hz)
end

end C125

/-! ## Many independent extensions -/
namespace C125
open Finset

open Real
noncomputable section
variable {α β γ : Type} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
lemma bits_many {s : Finset α} (h : 0 < bits s) : 1 < #s := by
  by_contra! c
  have p : #s = 0 ∨ #s = 1 := by omega
  rcases p with p|p <;> simp [bits,p] at h

omit [Fintype α] [DecidableEq α] in
lemma bits_power [DecidableEq β] {s : Finset β} {t : Finset γ}
    (V : β → Finset α) (w : ℝ)
    (h : ∀ x ∈ s, (V x).Nonempty ∧ w ≤ bits (V x))
    (f : (∀ x : s, V x.val) → γ) (hf : Function.Injective f)
    (ht : ∀ x, f x ∈ t) : sz s * w ≤ bits t := by
  let u := fun x => (⟨f x, ht x⟩ : t)
  have hi : Function.Injective u := fun _ _ e => hf (congrArg Subtype.val e)
  have k := Fintype.card_le_of_injective u hi
  rw [Fintype.card_pi,Fintype.card_coe] at k
  simp only [Fintype.card_coe] at k
  have P (x : s) : 0 < sz (V x.val) := sz_pos (h _ x.property).1
  calc
    _ = ∑ _x : s, w := by simp [sz]
    _ ≤ ∑ x : s, log (sz (V x.val)) := sum_le_sum (fun x _ => (h _ x.property).2)
    _ = log (∏ x : s, sz (V x.val)) := (log_prod (fun x _ => (P x).ne')).symm
    _ ≤ _ := by
      apply log_le_log (prod_pos (fun x _ => P x))
      unfold sz
      rw [← Nat.cast_prod]
      exact Nat.cast_le.mpr k

def extensions (e : α) (p : Op α) : Finset (Op (Option α)) := by
  classical
  exact {g | Mono (some e) g ∧ ∀ a b, g (some a) (some b) = some (p a b)}

lemma stretch {s : Finset (Op α)} {e : α} (H : Big α) (hs : s.Nonempty)
    (h : Rich s (1/10^10)) (hm : ∀ f ∈ s, Mono e f) :
    ∃ p ∈ s, (17/10) * n α * ell α ≤ bits (extensions e p) := by
  classical
  obtain ⟨p,hp,A,b,x,hx,T,l,S⟩ := rich_star H hs h hm
  have M := hm _ hp
  have he : e ∉ A := fun u => b.out u hx ((M.left x).symm ▸ hx)
  have star : ∀ i ∈ T, ∃ U : Finset α,
      9/10 * ell α < bits U ∧ ∀ z ∈ U, Can A e p i.1 i.2 z :=
      fun _ ht => (S _ ht).2.2
  let V := fun i => if hi : i ∈ T then (star i hi).choose else ∅
  have spec (i) (hi : i ∈ T) : 9/10 * ell α < bits (V i) ∧
      ∀ z ∈ V i, Can A e p i.1 i.2 z := by simpa [V,hi] using (star _ hi).choose_spec
  have row : ∀ y, p (p x y) x ≠ x := by
    intro y
    have ex : ∃ z, (x,z) ∈ T ∧ y ≠ z := by
      by_contra! ne
      have sub : T ⊆ (univ ×ˢ ({x} : Finset α)) ∪ {(x,y)} := by
        rintro ⟨a,b⟩ hc
        rcases (S _ hc).2.1 with u|u
        · change a = x at u
          subst a
          simp [ne b hc]
        · exact mem_union_left _ (mem_product.mpr ⟨mem_univ _,mem_singleton.mpr u⟩)
      have k := (sz_mono sub).trans (sz_union _ _)
      rw [sz_prod,sz_univ] at k
      simp only [sz,card_singleton,Nat.cast_one] at k l
      linarith [H.1]
    obtain ⟨z,hz,t⟩ := ex
    have j := spec (x,z) hz
    obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (bits_many (lt_trans (by linarith [H.lpos]) j.1))
    by_cases u' : u = p x z
    · exact no_reg M b he hx (S _ hz).1.2.1 t (j.2 _ hv) (u' ▸ uv.symm)
    · exact no_reg M b he hx (S _ hz).1.2.1 t (j.2 _ hu) u'
  let Y := ∀ i : T, V i.val
  let op (y : Y) : Op α := fun a c => if hi : (a,c) ∈ T then
    (y ⟨(a,c),hi⟩).val else p a c
  have paired (y : Y) : Pairing A x e p (op y) := by
    have C : ∀ a c, Can A e p a c (op y a c) := by
      intro a c
      unfold op
      split
      · next h => exact (spec _ h).2 _ (y ⟨_,h⟩).property
      · exact can_self M b _ _
    obtain ⟨m',b',o⟩ := patch M b he C
    refine ⟨M,m',hx,he,b,b',o,?_,row,?_,?_⟩
    · intro a c ha hc
      apply dif_neg
      intro q
      exact ((S _ q).2.1).elim ha hc
    · apply dif_neg
      exact fun q => (S _ q).1.2.2 rfl
    · intro a c
      obtain ⟨_,_,_,_,_,g⟩ := C a c
      exact g
  let F : Y → Op (Option α) := fun y => joinOps x p (op y)
  have inj : Function.Injective F := by
    intro y w heq
    have u := clone_inj (paired y).cross (paired w).cross heq
    funext i
    apply Subtype.ext
    rcases i with ⟨⟨a,c⟩,h⟩
    simpa [op,h] using congrFun (congrFun u a) c
  have mem (y : Y) : F y ∈ extensions e p := by
    exact mem_filter.mpr ⟨mem_univ _,(paired y).clone,fun _ _ => rfl⟩
  have pwr := bits_power (s:=T) V (9/10 * ell α) (fun i hi =>
    ⟨card_pos.mp (lt_trans Nat.zero_lt_one
      (bits_many (lt_trans (by linarith [H.lpos]) (spec _ hi).1))),(spec _ hi).1.le⟩)
    F inj mem
  refine ⟨p,hp,?_⟩
  linarith [mul_le_mul_of_nonneg_right l H.lpos.le,mul_pos H.pos H.lpos]
end

end C125

/-! ## Elementary lower bound and local growth of monoid counts -/
namespace C125
open Finset

open Real
noncomputable section
variable {α β : Type} [Fintype α] [DecidableEq α]

def mon (e : α) : Finset (Op α) := by
  classical
  exact {p | Mono e p}

lemma mem_mon {e : α} {f : Op α} : f ∈ mon e ↔ Mono e f := by
  simp [mon]

/-- With the identity removed, the products of two letters can be prescribed
arbitrarily in an ideal of annihilators. -/
lemma nil_tables (e : α) (A J : Finset α) (hA : e ∉ A) (hJ : e ∉ J)
    (d : Disjoint A J) (Z : J.Nonempty) :
    (mon e).Nonempty ∧ sz A ^ 2 * bits J ≤ bits (mon e) := by
  classical
  obtain ⟨z,hz⟩ := Z
  let P := (A → A → J)
  let op := fun (g : P) (a b : α) =>
    if a = e then b else if b = e then a
    else if t : a ∈ A ∧ b ∈ A then (g ⟨a,t.1⟩ ⟨b,t.2⟩).val else z
  have law (g : P) : Mono e (op g) := by
    have p (x : α) : op g e x = x := by simp [op]
    have q (x : α) : op g x e = x := by by_cases h : x = e <;> simp [op,h]
    have non {a b : α} (ha : a ≠ e) (hb : b ≠ e) : op g a b ∈ J := by
      simp only [op,if_neg ha,if_neg hb]
      split
      · exact Subtype.property _
      · exact hz
    refine ⟨p,q,?_⟩
    intro a b c
    by_cases ha : a = e
    · rw [ha,p,p]
    by_cases hb : b = e
    · rw [hb,q,p]
    by_cases hc : c = e
    · rw [hc,q,q]
    have u := non ha hb
    have v := non hb hc
    have x : op g a b ≠ e := fun h => hJ (h ▸ u)
    have y : op g b c ≠ e := fun h => hJ (h ▸ v)
    have x' : op g a b ∉ A := fun h => disjoint_left.mp d h u
    have y' : op g b c ∉ A := fun h => disjoint_left.mp d h v
    have t : op g (op g a b) c = z := by
      dsimp only [op] at x x' ⊢
      simp [x,hc,x']
    have t' : op g a (op g b c) = z := by
      dsimp only [op] at y y' ⊢
      simp [ha,y,y']
    exact t.trans t'.symm
  have inj : Function.Injective op := by
    intro f g h
    funext x y
    have a : x.val ≠ e := fun q => hA (q ▸ x.property)
    have b : y.val ≠ e := fun q => hA (q ▸ y.property)
    apply Subtype.ext
    simpa [op,a,b,x.property,y.property] using congrFun (congrFun h x.val) y.val
  have pos : Nonempty P := ⟨fun _ _ => ⟨z,hz⟩⟩
  have l : #(univ.image op) = Fintype.card P := by
    rw [card_image_of_injective _ inj,card_univ]
  have st : univ.image op ⊆ mon e := by
    intro g hg
    obtain ⟨f,_,rfl⟩ := mem_image.mp hg
    exact mem_mon.mpr (law _)
  have h0 := univ_nonempty.image op
  refine ⟨h0.mono st, ?_⟩
  have b := bits_mono h0 (card_le_card st)
  unfold bits at b
  rw [l] at b
  change ell (A → A → J) ≤ _ at b
  rw [ell_fun,ell_fun,n_sub] at b
  rw [sq,mul_assoc]
  rw [show ell J = bits J by simp [ell,n,bits]] at b
  exact b

omit [DecidableEq α] in
lemma log_short (H : Big α) {q : ℝ} (h : n α ≤ 10^14 * q) :
    (1-2/10^12) * ell α ≤ log q := by
  have p : 0 < q := by linarith [H.pos]
  have k := log_le_log H.pos h
  rw [log_mul (by norm_num) p.ne'] at k
  have c : log ((10:ℝ)^14) ≤ 140 := by
    rw [log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num)]
  change ell α ≤ _ at k
  linarith [H.2]

lemma lower (H : Big α) (e : α) :
    (mon e).Nonempty ∧ Rich (mon e) (1/10^11) := by
  let k := Fintype.card α / 10^13
  have w : 10^14 ≤ Fintype.card α := by
    have h := H.1
    unfold n at h
    exact_mod_cast h
  have hl : Fintype.card α ≤ 10^14 * k := by unfold k; omega
  have hu : 10^13 * k ≤ Fintype.card α := by unfold k; omega
  have r : k ≤ #(univ.erase e) := by
    rw [card_erase_of_mem (mem_univ _),card_univ]
    omega
  obtain ⟨J,sub,eq⟩ := exists_subset_card_eq r
  have hj : e ∉ J := fun h => notMem_erase _ _ (sub h)
  have nz : J.Nonempty := card_pos.mp (by omega)
  let A := (insert e J)ᶜ
  have a : e ∉ A := by simp [A]
  have d : Disjoint A J := disjoint_left.mpr (by simp [A])
  obtain ⟨pos,p⟩ := nil_tables e A J a hj d nz
  have c : sz A = n α - ((k : ℝ) + 1) := by
    unfold A
    rw [sz_compl]
    simp [sz,card_insert_of_notMem hj,eq]
  have K : 10^13 * (k : ℝ) ≤ n α := by unfold n; exact_mod_cast hu
  have l : (1-1/10^12) * n α ≤ sz A := by linarith [H.1]
  have m : (1-2/10^12) * ell α ≤ bits J := by
    apply log_short H
    rw [eq]
    unfold n
    exact_mod_cast hl
  refine ⟨pos, ?_⟩
  unfold Rich
  have x : ((1-1/10^12) * n α)^2 ≤ (sz A)^2 :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) H.pos.le) l 2
  have y := mul_le_mul x m (mul_nonneg (by norm_num) H.lpos.le) (sq_nonneg _)
  linarith only [p,y,mul_pos (sq_pos_of_pos H.pos) H.lpos]

end

end C125

namespace C125
open Finset

open Real
noncomputable section
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

omit [Fintype α] in
lemma bits_split (s t : Finset α) :
    bits (s ∪ t) ≤ 1 + max (bits s) (bits t) := by
  by_cases u : (s ∪ t).Nonempty
  · have k := sz_union s t
    have l : sz s ≤ exp (bits s) := by
      by_cases hs : s.Nonempty
      · exact le_of_eq (exp_log (sz_pos hs)).symm
      · simp [not_nonempty_iff_eq_empty.mp hs,sz,bits]
    have r : sz t ≤ exp (bits t) := by
      by_cases ht : t.Nonempty
      · exact le_of_eq (exp_log (sz_pos ht)).symm
      · simp [not_nonempty_iff_eq_empty.mp ht,sz,bits]
    let y := max (bits s) (bits t)
    have x : sz (s ∪ t) ≤ 2 * exp y := by
      linarith [l.trans (exp_le_exp.mpr (show bits s ≤ y from le_max_left _ _)),
                r.trans (exp_le_exp.mpr (show bits t ≤ y from le_max_right _ _))]
    apply (bits_upper u _ x).trans
    rw [log_mul (by norm_num) (exp_pos y).ne', log_exp]
    unfold y
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  · have v := not_nonempty_iff_eq_empty.mp u
    have p : s = ∅ := eq_empty_of_forall_notMem (fun x h => u ⟨x,mem_union_left _ h⟩)
    rw [v,p]
    simp [bits]
    linarith [le_max_left (0:ℝ) (log (#t:ℝ))]

lemma adjacent (H : Big α) (e : α) :
    (mon (some e)).Nonempty ∧
    bits (mon e) + 8/5 * n α * ell α ≤ bits (mon (some e)) := by
  classical
  let Good := {p ∈ mon e | (17/10) * n α * ell α ≤ bits (extensions e p)}
  let Bad := mon e \ Good
  obtain ⟨ne,low⟩ := lower H e
  have lowBad : bits Bad < (1-1/10^10) * n α ^ 2 * ell α := by
    by_contra! r
    have q : Bad.Nonempty := by
      by_contra! b
      rw [b] at r
      simp [bits] at r
      linarith [mul_pos (sq_pos_of_pos H.pos) H.lpos]
    obtain ⟨p,hp,l⟩ := stretch H q r
      (fun f hf => mem_mon.mp (mem_sdiff.mp hf).1)
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,l⟩)
  have g : bits (mon e) ≤ 1 + bits Good := by
    have c : Good ∪ Bad = mon e := by
      ext p; simp [Good,Bad]; tauto
    have k := bits_split Good Bad
    rw [c] at k
    rcases max_choice (bits Good) (bits Bad) with u|u
    · rwa [u] at k
    · rw [u] at k
      unfold Rich at low
      have Q := mul_le_mul_of_nonneg_left H.2 (sq_nonneg (n α))
      linarith [H.1, mul_self_le_mul_self (by norm_num) H.1]
  have pos : 1 < bits (mon e) := by
    unfold Rich at low
    have Q := mul_le_mul_of_nonneg_left H.2 (sq_nonneg (n α))
    linarith [mul_self_le_mul_self (by norm_num) H.1]
  have hG : Good.Nonempty := by
    by_contra! b
    rw [b] at g
    simp [bits] at g
    exact pos.not_ge g
  have sub : Good.biUnion (extensions e) ⊆ mon (some e) := by
    intro q hq
    obtain ⟨p,_,u⟩ := mem_biUnion.mp hq
    exact mem_mon.mpr (mem_filter.mp u).2.1
  have dis : (Good : Set (Op α)).PairwiseDisjoint (extensions e) := by
    intro p hp q hq ne
    apply disjoint_left.mpr
    intro a up uq
    apply ne
    funext x y
    exact Option.some.inj (((mem_filter.mp up).2.2 x y).symm.trans
      ((mem_filter.mp uq).2.2 x y))
  let L := (17/10) * n α * ell α
  have hp : 0 < L := mul_pos (mul_pos (by norm_num) H.pos) H.lpos
  have b : sz Good * exp L ≤ sz (mon (some e)) := by
    calc
      _ = ∑ _ ∈ Good, exp L := by simp [sz]
      _ ≤ ∑ p ∈ Good, sz (extensions e p) := by
        apply sum_le_sum
        intro p h
        have h' : L ≤ bits (extensions e p) := (mem_filter.mp h).2
        have ns : (extensions e p).Nonempty := by
          by_contra! g
          rw [g] at h'
          simp [bits] at h'
          linarith
        exact (exp_le_exp.mpr h').trans (le_of_eq (exp_log (sz_pos ns)))
      _ = sz (Good.biUnion (extensions e)) := by
        unfold sz; rw [card_biUnion dis, Nat.cast_sum]
      _ ≤ _ := sz_mono sub
  have z := mul_pos (sz_pos hG) (exp_pos L)
  refine ⟨card_pos.mp (Nat.cast_pos.mp (z.trans_le b)),?_⟩
  have w := log_le_log z b
  rw [log_mul (sz_pos hG).ne' (exp_pos _).ne',log_exp] at w
  change bits Good + ((17/10) * n α * ell α) ≤ bits (mon (some e)) at w
  linarith [mul_le_mul H.1 H.2 (by norm_num) H.pos.le]

def relabel (E : α ≃ β) (f : Op α) : Op β :=
  fun x y => E (f (E.symm x) (E.symm y))

lemma mono_equiv (e : α) (j : β) (hc : Fintype.card α = Fintype.card β) :
    #(mon e) = #(mon j) := by
  classical
  let E := Fintype.equivOfCardEq hc
  let D := E.trans (Equiv.swap (E e) j)
  have he : D e = j := by simp [D]
  have go {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (T : α ≃ β) (x : α) :
      #(mon x) ≤ #(mon (T x)) := by
    have h {p} (hp : Mono x p) : Mono (T x) (relabel T p) := by
      refine ⟨?_,?_,?_⟩ <;> intros <;> simp [relabel,hp.left,hp.right,hp.mul]
    apply card_le_card_of_injOn (relabel T) (fun _ hu => mem_mon.mpr (h (mem_mon.mp hu)))
    intro f _ g _ eq
    funext a b
    simpa [relabel] using congrFun (congrFun eq (T a)) (T b)
  rw [← he]
  exact le_antisymm (go D e) (by simpa using go D.symm (D e))

/-- Normalized labelled count, fixing the identity in advance. -/
def counts (m : ℕ) := bits (mon (none : Option (Fin (m-1))))
lemma count_eq (e : α) : counts (Fintype.card α) = bits (mon e) := by
  have u : Fintype.card (Option (Fin (Fintype.card α - 1))) = Fintype.card α := by
    rw [Fintype.card_option,Fintype.card_fin]
    have : Nonempty α := ⟨e⟩
    have := Fintype.card_pos (α := α)
    omega
  unfold counts bits
  rw [mono_equiv none e u]

end

end C125

namespace C125
open Finset

open Real
noncomputable section

/-- A uniform version valid across the last one percent of sizes. -/
def Huge (z : ℝ) : Prop := 10^15 ≤ z ∧ 10^15 ≤ log z

lemma Huge.pos {z : ℝ} (h : Huge z) : 0 < z := by linarith [h.1]
lemma Huge.lpos {z : ℝ} (h : Huge z) : 0 < log z := by linarith [h.2]

lemma close_log {m z : ℝ} (H : Huge z) (h : 99/100 * z ≤ m) :
    (99/100) * log z ≤ log m := by
  have p : 0 < m := by linarith [H.pos]
  have l := log_le_log H.pos (show z ≤ 2*m by linarith)
  rw [log_mul (by norm_num) p.ne'] at l
  linarith [H.2,log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

lemma to_big {α : Type} [Fintype α] {z : ℝ} (H : Huge z)
    (h : 99/100 * z ≤ n α) : Big α :=
  ⟨by linarith [H.1],by unfold ell; linarith [close_log H h,H.2]⟩

lemma near_growth {k j : ℕ} (H : Huge k) (h : 99/100 * k ≤ (j : ℝ)) :
    counts j + 3/2 * (k : ℝ) * log k ≤ counts (j+1) := by
  have j0 : 0 < (j : ℝ) := by linarith [H.pos]
  let a : Fin j := ⟨0,Nat.cast_pos.mp j0⟩
  have b := to_big (α:=Fin j) H (by rwa [n_fin])
  have l := (adjacent b a).2
  rw [← count_eq a,← count_eq (some a),Fintype.card_option,Fintype.card_fin] at l
  unfold ell at l
  rw [n_fin] at l
  have p := mul_le_mul h (close_log H h)
    (mul_nonneg (by norm_num) H.lpos.le) j0.le
  linarith [mul_pos H.pos H.lpos]

lemma compare_sizes {k j : ℕ} (H : Huge k)
    (h : 99/100 * k ≤ (j : ℝ)) (jk : j ≤ k) :
    counts j + 3/2 * ((k:ℝ)-j) * k * log k ≤ counts k := by
  let c := 3/2 * (k : ℝ) * log k
  suffices ∀ i, j ≤ i → counts j + ((i:ℕ)- (j : ℝ)) * c ≤ counts i by
    dsimp [c] at this
    linarith [this k jk]
  intro i ji
  induction i, ji using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    have t := near_growth H (h.trans (Nat.cast_le.mpr hi))
    unfold c at *
    push_cast
    linarith

end

end C125

/-! ## Labelled categories and isomorphism classes -/
namespace C125
open Finset

open Real OMA.S_oeis_a125696
noncomputable section
variable {k : ℕ}
abbrev Tab (k : ℕ) := ArrowTable k
abbrev Obj (k : ℕ) := {x : Tab k // HasOneObject x}
abbrev QTab (k : ℕ) := Quot (Isomorphic (n := k))
abbrev QObj (k : ℕ) := Quot (fun a b : Obj k => Isomorphic a.val b.val)

lemma arrow_ext {C D : Tab k} (s : ∀ a, C.source a = D.source a)
    (t : ∀ a, C.target a = D.target a) (u : ∀ a b, C.compose a b = D.compose a b) :
    C = D := by
  have h := funext s
  have i := funext t
  have j := funext (fun a => funext (u a))
  cases C; cases D
  congr

instance finiteTab : Finite (ArrowTable k) := by
  apply Finite.of_injective (fun c : Tab k => (c.source,c.target,c.compose))
  intro c d h
  simp only [Prod.mk.injEq] at h
  obtain ⟨l,t,u⟩ := h
  exact arrow_ext (congrFun l) (congrFun t) (fun a => congrFun (congrFun u a))

instance fTab : Fintype (ArrowTable k) := Fintype.ofFinite _

def rest (k : ℕ) : Finset (Tab k) := by
  classical
  exact {C | ¬HasOneObject C}

lemma rest_spec {C : Tab k} : C ∈ rest k ↔ ¬HasOneObject C := by simp [rest]

lemma iso_equiv (k : ℕ) : Equivalence (Isomorphic (n:=k)) := by
  constructor
  · intro c
    exact ⟨Equiv.refl _,fun _ => rfl,fun _ => rfl,by intros; simp⟩
  · intro c d h
    obtain ⟨g,s,t,m⟩ := h
    refine ⟨g.symm,?_,?_,?_⟩
    · intro a
      apply g.injective
      simp [s]
    · intro a
      apply g.injective
      simp [t]
    · intro a b
      have u := congrArg (Option.map g.symm) (m (g.symm a) (g.symm b))
      simpa [Option.map_map, Function.comp_def] using u.symm
  · intro a b c h j
    obtain ⟨g,s,t,m⟩ := h
    obtain ⟨u,p,q,r⟩ := j
    refine ⟨g.trans u, ?_,?_,?_⟩
    · intro x; simp [s,p]
    · intro x; simp [t,q]
    · intro x y
      rw [Equiv.trans_apply,Equiv.trans_apply,← r (g x) (g y), ← m, Option.map_map]
      rfl

def incl (k : ℕ) : QObj k → QTab k :=
  Quot.lift (fun x : Obj k => Quot.mk _ x.val) (fun _ _ h => Quot.sound h)

lemma incl_inj (k : ℕ) : Function.Injective (incl k) := by
  intro a b
  refine Quot.inductionOn a ?_
  intro c
  refine Quot.inductionOn b ?_
  intro d h
  exact Quot.sound ((iso_equiv k).eqvGen_iff.mp (Quot.eq.mp h))

lemma quot_bounds (k : ℕ) :
    monoidCount k ≤ categoryCount k ∧ categoryCount k ≤ monoidCount k + #(rest k) := by
  classical
  let sur : QObj k ⊕ rest k → QTab k := Sum.elim (incl k) (fun c => Quot.mk _ c.val)
  have hs : Function.Surjective sur := by
    intro q
    refine Quot.inductionOn q ?_
    intro c
    by_cases hc : HasOneObject c
    · exact ⟨Sum.inl (Quot.mk _ ⟨c,hc⟩),rfl⟩
    · exact ⟨Sum.inr ⟨c,rest_spec.mpr hc⟩,rfl⟩
  constructor
  · exact Nat.card_le_card_of_injective _ (incl_inj k)
  · have l := Nat.card_le_card_of_surjective _ hs
    rw [Nat.card_sum,show Nat.card ↥(rest k) = #(rest k) by simp [Nat.card_eq_fintype_card]] at l
    exact l

def toTab (e : Fin k) (p : mon e) : Obj k := by
  have h := mem_mon.mp p.property
  refine ⟨⟨fun _ => e,fun _ => e,fun x y => some (p.val x y),
    ?_,?_,?_,?_,?_⟩,e,fun _ => ⟨rfl,rfl⟩⟩
  · intro x y
    exact iff_of_true ⟨_,rfl⟩ rfl
  · exact fun _ _ _ _ => ⟨rfl,rfl⟩
  · intro x; exact congrArg some (h.left x)
  · intro x; exact congrArg some (h.right x)
  · intro x y z
    exact congrArg some (h.mul x y z)

lemma uniqueIso {A B C : Tab k} (g : Equiv.Perm (Fin k))
    (s : ∀ x, g (A.source x) = B.source (g x))
    (t : ∀ x, g (A.target x) = B.target (g x))
    (m : ∀ x y, Option.map g (A.compose x y) = B.compose (g x) (g y))
    (s' : ∀ x, g (A.source x) = C.source (g x))
    (t' : ∀ x, g (A.target x) = C.target (g x))
    (m' : ∀ x y, Option.map g (A.compose x y) = C.compose (g x) (g y)) : B = C := by
  apply arrow_ext
  · intro x
    obtain ⟨z,rfl⟩ := g.surjective x
    rw [← s, s']
  · intro x
    obtain ⟨z,rfl⟩ := g.surjective x
    rw [← t, t']
  · intro x y
    obtain ⟨z,rfl⟩ := g.surjective x
    obtain ⟨w,rfl⟩ := g.surjective y
    rw [← m, m']

lemma mono_lower (e : Fin k) :
    #(mon e) ≤ monoidCount k * k^k := by
  classical
  let q : mon e → QObj k := fun p => Quot.mk _ (toTab e p)
  have h (p : mon e) : Isomorphic (q p).out.val (toTab e p).val := by
    apply (iso_equiv k).eqvGen_iff.mp
    apply Quot.eq.mp
    exact congrArg (incl k) (Quot.out_eq (q p))
  choose g G using h
  let enc := fun p => (q p,(g p : Fin k → Fin k))
  have inj : Function.Injective enc := by
    intro p r h
    have i : q p = q r := congrArg Prod.fst h
    have j : g p = g r := Equiv.ext (congrFun (congrArg Prod.snd h))
    have U := G p
    rw [i,j] at U
    have E : (toTab e p).val = (toTab e r).val :=
      uniqueIso _ U.1 U.2.1 U.2.2 (G r).1 (G r).2.1 (G r).2.2
    apply Subtype.ext
    funext x y
    exact Option.some.inj (congrArg (fun c : Tab k => c.compose x y) E)
  have b := Nat.card_le_card_of_injective enc inj
  rw [Nat.card_prod] at b
  have w : Nat.card (Fin k → Fin k) = k^k := by simp [Nat.card_eq_fintype_card]
  rw [w,Nat.card_eq_fintype_card,Fintype.card_coe] at b
  exact b

end

end C125

namespace C125
open Finset

open OMA.S_oeis_a125696
noncomputable section
variable {k : ℕ}

def loops (C : Tab k) (e : Fin k) : Finset (Fin k) :=
  {a | C.source a = e ∧ C.target a = e}

lemma loop_iff {C : Tab k} {e x : Fin k} :
    x ∈ loops C e ↔ C.source x = e ∧ C.target x = e := by simp [loops]

def pairs (C : Tab k) : Finset (Fin k × Fin k) :=
  {i | C.target i.1 = C.source i.2}

lemma pair_iff {C : Tab k} {x y : Fin k} :
    (x,y) ∈ pairs C ↔ C.target x = C.source y := by simp [pairs]

lemma unit_source (C : Tab k) (x : Fin k) :
    C.source (C.source x) = C.source x ∧ C.target (C.source x) = C.source x :=
  ⟨(C.endpoints _ _ _ (C.sourceIdentity x)).1.symm,
    (C.composable _ _).mp ⟨_,C.sourceIdentity x⟩⟩

lemma unit_target (C : Tab k) (x : Fin k) :
    C.source (C.target x) = C.target x ∧ C.target (C.target x) = C.target x :=
  ⟨((C.composable _ _).mp ⟨_,C.targetIdentity x⟩).symm,
    (C.endpoints _ _ _ (C.targetIdentity x)).2.symm⟩

lemma other_unit {C : Tab k} (bad : ¬HasOneObject C) (e : Fin k) :
    ∃ x, x ≠ e ∧ C.source x = x ∧ C.target x = x := by
  by_contra! h
  apply bad
  refine ⟨e,?_⟩
  intro x
  have s := unit_source C x
  have t := unit_target C x
  exact ⟨Classical.byContradiction fun u => h _ u s.1 s.2, Classical.byContradiction fun u => h _ u t.1 t.2⟩

def val (C : Tab k) (e : Fin k) (x y : Fin k) := (C.compose x y).getD e

lemma val_eq {C : Tab k} {e x y : Fin k} (h : C.target x = C.source y) :
    C.compose x y = some (val C e x y) := by
  obtain ⟨w,h⟩ := (C.composable _ _).mpr h
  simp [val,h]

lemma val_assoc {C : Tab k} (e : Fin k) (x y z : Fin k)
    (h : C.target x = C.source y) (t : C.target y = C.source z) :
    val C e (val C e x y) z = val C e x (val C e y z) := by
  have q := C.associative x y z
  rw [val_eq (e:=e) h,val_eq (e:=e) t] at q
  exact congrArg (fun u : Option (Fin k) => u.getD e) q

structure Frame (C D : Tab k) : Prop where
  src : ∀ x, C.source x = D.source x
  tgt : ∀ x, C.target x = D.target x

namespace Frame

variable {C D R : Tab k} {e : Fin k}
lemma revers (h : Frame C D) : Frame D C :=
  ⟨fun x => (h.src x).symm,fun x => (h.tgt x).symm⟩
lemma chain (h : Frame C D) (j : Frame D R) : Frame C R :=
  ⟨fun x => (h.src x).trans (j.src x),fun x => (h.tgt x).trans (j.tgt x)⟩
lemma pair (h : Frame C D) {x y : Fin k} (p : (x,y) ∈ pairs C) :
    D.target x = D.source y := by rw [← h.src,← h.tgt]; exact pair_iff.mp p

lemma ext (u : Frame C D) (v : Frame C R) (e : Fin k)
    (w : ∀ i ∈ pairs C, val D e i.1 i.2 = val R e i.1 i.2) : D = R := by
  have F := u.revers.chain v
  apply arrow_ext F.src F.tgt
  intro x y
  by_cases p : (x,y) ∈ pairs C
  · rw [val_eq (e:=e) (u.pair p),val_eq (e:=e) (v.pair p),w _ p]
  have q (T : Tab k) (h : Frame C T) : T.compose x y = none := by
    cases l : T.compose x y with
    | none => rfl
    | some z =>
      exfalso; apply p
      rw [pair_iff,h.src,h.tgt]; exact (T.composable _ _).mp ⟨_,l⟩
  rw [q _ u,q _ v]

lemma closed (h : Frame C D) (a b : loops C e) :
    val D e a b ∈ loops C e := by
  obtain ⟨sx,tx⟩ := loop_iff.mp a.property
  obtain ⟨sy,ty⟩ := loop_iff.mp b.property
  have w := D.endpoints _ _ _ (val_eq (e:=e) (h.pair (pair_iff.mpr (tx.trans sy.symm))))
  rw [loop_iff,h.src,h.tgt,w.1,w.2,←h.src,←h.tgt,sx,ty]
  trivial

def restrict (h : Frame C D) (e : Fin k) : Op (loops C e) :=
  fun x y => ⟨val D e x y,h.closed x y⟩

lemma law (h : Frame C D) (he : e ∈ loops C e) :
    Mono (⟨e,he⟩ : loops C e) (h.restrict e) := by
  constructor
  · intro x
    apply Subtype.ext
    have q := D.sourceIdentity x
    rw [←h.src,(loop_iff.mp x.property).1] at q
    change val D e e x = x
    simp [val,q]
  · intro x
    apply Subtype.ext
    have q := D.targetIdentity x
    rw [←h.tgt,(loop_iff.mp x.property).2] at q
    change val D e x e = x
    simp [val,q]
  · intro x y z
    apply Subtype.ext
    have h1 (a b : loops C e) : D.target a = D.source b := by
      rw [←h.tgt,←h.src,(loop_iff.mp a.property).2,(loop_iff.mp b.property).1]
    exact val_assoc e x y z (h1 x y) (h1 y z)

end Frame

end

end C125

/-! ## Counting the composable pairs and the cost of an exterior -/
namespace C125
open Finset

open OMA.S_oeis_a125696
noncomputable section
variable {k : ℕ}

def srcSet (C : Tab k) (e : Fin k) : Finset (Fin k) := {x | C.source x = e}
def tgtSet (C : Tab k) (e : Fin k) : Finset (Fin k) := {x | C.target x = e}

def chief (C : Tab k) (e : Fin k) := ∀ x, sz (srcSet C x) ≤ sz (srcSet C e)

lemma choose_chief (C : Tab k) [Nonempty (Fin k)] :
    ∃ e, chief C e ∧ e ∈ loops C e := by
  obtain ⟨e,_,m⟩ := exists_max_image univ (fun j => sz (srcSet C j)) univ_nonempty
  have p : e ∈ loops C e := by
    have q := sz_pos (s:=srcSet C (C.source e)) ⟨e,by simp [srcSet]⟩
    have u : 0 < sz (srcSet C e) := q.trans_le (m _ (mem_univ _))
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp u)
    have y : C.source x = e := (mem_filter.mp hx).2
    rw [← y,loop_iff]
    exact unit_source _ _
  exact ⟨e,fun j => m _ (mem_univ _),p⟩

/-- A frame with few loops even at a most frequent source has noticeably
fewer than all pairs composable. -/
lemma few_pairs {C : Tab k} {e : Fin k} (ch : chief C e)
    (small : sz (loops C e) ≤ 99/100 * k) :
    sz (pairs C) ≤ 999/1000 * (k : ℝ)^2 := by
  have a : sz (pairs C) ≤ k * sz (srcSet C e) := by
    have t : pairs C = ({i : Fin k × Fin k | i.1 ∈ univ ∧ C.source i.2 = C.target i.1} : Finset (Fin k × Fin k)) := by
      ext; simp [pairs,eq_comm]
    rw [t,sz_rows univ (fun x y => C.source y = C.target x)]
    have h := sum_le_sum (s := (univ : Finset (Fin k))) (fun x _ => ch (C.target x))
    simpa [srcSet] using h
  have sub : pairs C ⊆ (tgtSet C e ×ˢ (univ : Finset (Fin k))) ∪
      (univ ×ˢ (srcSet C e)ᶜ) := by
    rintro ⟨x,y⟩ h
    have p := pair_iff.mp h
    by_cases z : C.source y = e
    · exact mem_union_left _ (by simp [tgtSet,p,z])
    · exact mem_union_right _ (by simp [srcSet,z])
  have h := (sz_mono sub).trans (sz_union _ _)
  rw [sz_prod,sz_prod,sz_compl,sz_univ,n_fin] at h
  have i : tgtSet C e ⊆ loops C e ∪ (srcSet C e)ᶜ := by
    intro x
    simp [tgtSet,srcSet,loops]
    tauto
  have w := (sz_mono i).trans (sz_union _ _)
  rw [sz_compl,n_fin] at w
  have nn : (0 : ℝ) ≤ k := by positivity
  linarith [mul_le_mul_of_nonneg_right w nn,mul_le_mul_of_nonneg_right small nn,sq_nonneg (k:ℝ)]

def fringe (C : Tab k) (e : Fin k) :=
  pairs C \ ((loops C e) ×ˢ (loops C e))

/-- Put the outside arrow first in mixed pairs. Its direction is recoverable
from the endpoints. A second identity is never in a mixed pair. -/
lemma fringe_bound {C : Tab k} (e : Fin k) (bad : ¬HasOneObject C) :
    sz (fringe C e) ≤ (k - sz (loops C e) - 1) * k + (k - sz (loops C e))^2 := by
  obtain ⟨z,ne,s,t⟩ := other_unit bad e
  let A := loops C e
  let X := Aᶜ
  have hz : z ∈ X := mem_compl.mpr (fun u => ne (s.symm.trans (loop_iff.mp u).1))
  let T := ((X.erase z) ×ˢ (univ : Finset (Fin k))) ∪ (X ×ˢ X)
  let J := fun i : Fin k × Fin k => if i.1 ∈ A then i.swap else i
  have h : #(fringe C e) ≤ #T := by
    apply card_le_card_of_injOn J
    · rintro ⟨x,y⟩ hi
      obtain ⟨p,q⟩ := mem_sdiff.mp hi
      have j := pair_iff.mp p
      by_cases a : x ∈ A
      · have b : y ∈ X := mem_compl.mpr (fun u => q (mem_product.mpr ⟨a,u⟩))
        have l : y ≠ z := by
          intro eq
          subst y
          exact ne (s.symm.trans (j.symm.trans (loop_iff.mp a).2))
        change J (x,y) ∈ _
        rw [show J (x,y) = (y,x) by simp [J,a]]
        exact mem_union_left _ (mem_product.mpr ⟨mem_erase.mpr ⟨l,b⟩,mem_univ _⟩)
      change J (x,y) ∈ _
      rw [show J (x,y) = (x,y) by simp [J,a]]
      by_cases b : y ∈ A
      · have l : x ≠ z := by
          intro eq
          subst x
          exact ne (t.symm.trans (j.trans (loop_iff.mp b).1))
        exact mem_union_left _ (mem_product.mpr
          ⟨mem_erase.mpr ⟨l,mem_compl.mpr a⟩,mem_univ _⟩)
      · exact mem_union_right _ (mem_product.mpr ⟨mem_compl.mpr a,mem_compl.mpr b⟩)
    · rintro ⟨x,y⟩ hi ⟨a,b⟩ hj h
      have p : C.target x = C.source y := pair_iff.mp (mem_sdiff.mp hi).1
      have q : C.target a = C.source b := pair_iff.mp (mem_sdiff.mp hj).1
      by_cases u : x ∈ A <;> by_cases v : a ∈ A <;> simp [J,u,v] at h
      · exact Prod.ext h.2 h.1
      · rcases h with ⟨rfl,rfl⟩
        exact False.elim (v (loop_iff.mpr
          ⟨p.symm.trans (loop_iff.mp u).2,q.trans (loop_iff.mp u).1⟩))
      · rcases h with ⟨rfl,rfl⟩
        exact False.elim (u (loop_iff.mpr
          ⟨q.symm.trans (loop_iff.mp v).2,p.trans (loop_iff.mp v).1⟩))
      · exact Prod.ext h.1 h.2
  have l : sz (fringe C e) ≤ sz T := Nat.cast_le.mpr h
  have k' := l.trans (show sz T ≤ _ from sz_union _ _)
  have u : sz (X.erase z) = sz X - 1 := by
    unfold sz
    rw [card_erase_of_mem hz,Nat.cast_sub (card_pos.mpr ⟨_,hz⟩),Nat.cast_one]
  rw [sz_prod,sz_prod,sz_univ,n_fin,u,show sz X = k - sz (loops C e) by
    unfold X A; rw [sz_compl,n_fin],← sq] at k'
  exact k'
end

end C125

namespace C125
open Finset

open OMA.S_oeis_a125696 Real
noncomputable section
variable {k : ℕ} {S : Finset (Tab k)} {C : Tab k} {e : Fin k}

lemma table_code (e : Fin k) (hS : S.Nonempty)
    (D : Finset (Fin k × Fin k))
    (U : ∀ T ∈ S, ∀ R ∈ S, (∀ i ∈ D, val T e i.1 i.2 =
      val R e i.1 i.2) → T = R) : bits S ≤ sz D * log k := by
  let key := fun (T : Tab k) (i : Fin k × Fin k) =>
    if i ∈ D then val T e i.1 i.2 else e
  have l : ∀ T ∈ S, ∀ R ∈ S, (∀ i, key T i = key R i) → T = R := by
    intro T ht R hr H
    exact U T ht R hr (fun i hi => by simpa [key,hi] using H i)
  have h := full_encode hS key l D (by intros; simp [key, *])
  unfold ell at h
  rwa [n_fin] at h

lemma fixed_small (e : Fin k) (hS : S.Nonempty) (hF : ∀ T ∈ S, Frame C T)
    (ch : chief C e) (small : sz (loops C e) ≤ 99/100 * k)
    (k0 : 0 < log k) :
    bits S ≤ 999/1000 * (k : ℝ)^2 * log k := by
  refine (table_code e hS (pairs C) ?_).trans (mul_le_mul_of_nonneg_right
    (few_pairs ch small) k0.le)
  intro T ht R hr
  exact Frame.ext (hF _ ht) (hF _ hr) e

lemma fixed_large (hS : S.Nonempty) (hF : ∀ T ∈ S, Frame C T)
    (bad : ¬HasOneObject C) (he : e ∈ loops C e)
    (k0 : 0 < log k) :
    bits S ≤ bits (mon (⟨e,he⟩ : loops C e)) +
      ((k - sz (loops C e) - 1) * k + (k - sz (loops C e))^2) * log k := by
  classical
  let key := fun (T : Tab k) => if ht : T ∈ S then
    (hF T ht).restrict e else (fun _ _ => (⟨e,he⟩ : loops C e))
  have U (T : Tab k) (ht : T ∈ S) : key T = (hF T ht).restrict e :=
    dif_pos ht
  have sub : S.image key ⊆ mon (⟨e,he⟩ : loops C e) := by
    intro p hp
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hp
    rw [U T hT]
    exact mem_mon.mpr ((hF _ hT).law he)
  obtain ⟨t,st,nt,k',l⟩ := fixField hS key
  have J : bits t ≤ sz (fringe C e) * log k := by
    apply table_code e nt
    intro T ht R hr V
    have m := hF T (st ht)
    have n' := hF R (st hr)
    apply Frame.ext m n' e
    rintro ⟨a,b⟩ hi
    by_cases p : (a,b) ∈ loops C e ×ˢ loops C e
    · have y := k' T ht R hr
      rw [U T (st ht),U R (st hr)] at y
      obtain ⟨ha,hb⟩ := mem_product.mp p
      exact congrArg Subtype.val (congrFun (congrFun y ⟨a,ha⟩) ⟨b,hb⟩)
    · exact V (a,b) (mem_sdiff.mpr ⟨hi,p⟩)
  exact l.trans (add_le_add (bits_mono (hS.image _) (card_le_card sub))
    (J.trans (mul_le_mul_of_nonneg_right (fringe_bound _ bad) k0.le)))

/-- First pigeonhole on the most frequent source and the set of its loops.
Only the endpoints of the exceptional arrows need to be recorded after that. -/
lemma main_frame [Nonempty (Fin k)] (hs : (rest k).Nonempty) :
    ∃ (C : Tab k) (e : Fin k) (S : Finset (Tab k)), ¬HasOneObject C ∧
      chief C e ∧ e ∈ loops C e ∧ S.Nonempty ∧ (∀ T ∈ S, Frame C T) ∧
      bits (rest k) ≤ log k + k * log 2 +
        (k - sz (loops C e)) * (log k + log k) + bits S := by
  classical
  choose E b using fun C : Tab k => choose_chief C
  let key := fun C : Tab k => (E C,fun x => decide (x ∈ loops C (E C)))
  obtain ⟨t,st,nt,h,l⟩ := fixType hs key
  obtain ⟨C,hC⟩ := nt
  let e := E C
  have W (T : Tab k) (hT : T ∈ t) : E T = e ∧ loops T (E T) = loops C e := by
    have u := h T hT C hC
    refine ⟨congrArg Prod.fst u,?_⟩
    ext x
    exact (sameBool _ _).mp (congrFun (congrArg Prod.snd u) x)
  let d : Finset (Fin k) := (loops C e)ᶜ
  let frameKey := fun (T : Tab k) (x : d) => (T.source x,T.target x)
  obtain ⟨S,sub,ne,V,r⟩ := fixType (show t.Nonempty from ⟨C,hC⟩) frameKey
  obtain ⟨R,hR⟩ := ne
  have w := W R (sub hR)
  have eq : loops R e = loops C e := by rw [← w.1]; simpa [w.1] using w.2
  have ch : chief R e ∧ e ∈ loops R e := by rw [← w.1]; exact b R
  refine ⟨R,e,S,rest_spec.mp (st (sub hR)),ch.1,ch.2,⟨R,hR⟩,?_,?_⟩
  · intro T hT
    have u (x : Fin k) : (R.source x,R.target x) = (T.source x,T.target x) := by
      by_cases hx : x ∈ loops C e
      · have hx' := hx
        rw [← w.2] at hx
        have q := W T (sub hT)
        rw [← q.2] at hx'
        obtain ⟨a,b⟩ := loop_iff.mp hx
        obtain ⟨c,d⟩ := loop_iff.mp hx'
        rw [a,b,c,d,q.1,w.1]
      · exact congrFun (V R hR T hT) ⟨x,mem_compl.mpr hx⟩
    exact ⟨fun x => congrArg Prod.fst (u x),fun x => congrArg Prod.snd (u x)⟩
  · rw [ell_prod,ell_fun] at l
    rw [ell_fun,ell_prod,n_sub] at r
    unfold d at r
    rw [sz_compl] at r
    simp only [ell,n,Fintype.card_fin,Fintype.card_bool,Nat.cast_ofNat] at l r
    rw [eq]
    linarith

end

end C125

/-! ## The asymptotic comparison -/
namespace C125
open Finset

open OMA.S_oeis_a125696 Real Filter
noncomputable section
variable {k : ℕ}

lemma frame_drop (H : Huge k) (hs : (rest k).Nonempty) (u : Fin k) :
    bits (rest k) + 6/5 * (k : ℝ) * log k ≤ bits (mon u) := by
  have : Nonempty (Fin k) := ⟨u⟩
  obtain ⟨C,e,S,bad,ch,he,ne,f,l⟩ := main_frame hs
  have h : Big (Fin k) := to_big H (by rw [n_fin]; linarith [H.pos])
  let m := sz (loops C e)
  have mk : m ≤ k := by simpa [m,n_fin] using sz_total (loops C e)
  have r1 : 1 ≤ k - m := by
    obtain ⟨a,t,s,w⟩ := other_unit bad e
    have hw : a ∈ (loops C e)ᶜ := mem_compl.mpr (fun ha =>
      t (s.symm.trans (loop_iff.mp ha).1))
    have z : 1 ≤ sz (loops C e)ᶜ := by
      unfold sz
      exact_mod_cast card_pos.mpr (show ((loops C e)ᶜ).Nonempty from ⟨a,hw⟩)
    rw [sz_compl,n_fin] at z
    exact z
  have L : (k:ℝ) * log 2 ≤ 1/100 * k * log k := by
    have t : log 2 ≤ 1/100 * log k := by
      linarith [H.2,log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
    linarith [mul_le_mul_of_nonneg_left t H.pos.le]
  have L' := mul_le_mul_of_nonneg_right H.1 H.lpos.le
  have L'' := mul_le_mul_of_nonneg_right H.1 (mul_pos H.pos H.lpos).le
  by_cases small : m ≤ 99/100 * k
  · have w := fixed_small e ne f ch small H.lpos
    have z := (lower h u).2
    unfold Rich ell at z
    rw [n_fin] at z
    have r : 0 ≤ sz (loops C e) := sz_nn _
    linarith only [z,w,l,L,L',L'',mul_nonneg r H.lpos.le,H.lpos]
  · have w := fixed_large ne f bad he H.lpos
    let j := Fintype.card (loops C e)
    have j' : (j:ℝ) = m := n_sub _
    have jk : j ≤ k := Nat.cast_le.mp (j'.le.trans mk)
    have z := compare_sizes H (j:=j) (by rw [j']; exact le_of_not_ge small) jk
    have eq : counts k = bits (mon u) := by
      simpa using count_eq u
    rw [eq, count_eq (⟨e,he⟩ : loops C e),j'] at z
    have p := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show (k:ℝ) - m ≤ 1/100 * k by linarith) (sub_nonneg.mpr mk)) H.lpos.le
    have q := mul_le_mul_of_nonneg_right H.1
      (mul_nonneg (sub_nonneg.mpr mk) H.lpos.le)
    have t := mul_le_mul_of_nonneg_right r1 (mul_pos H.pos H.lpos).le
    unfold m at *
    linarith only [w,l,z,L,L',p,q,t,H.lpos]

lemma small_error (H : Huge k) :
    5 * #(rest k) * k ≤ monoidCount k := by
  have uk : 0 < k := Nat.cast_pos.mp H.pos
  let e : Fin k := ⟨0,uk⟩
  by_cases hs : (rest k).Nonempty
  · have h : Big (Fin k) := to_big H (by rw [n_fin]; linarith [H.pos])
    have a := frame_drop H hs e
    have b : (5 * #(rest k) * k) * k^k ≤ #(mon e) := by
      have p : (0:ℝ) < #(rest k) := sz_pos hs
      have r : (0:ℝ) < #(mon e) := sz_pos (lower h e).1
      have K := H.pos
      have l : (5 * (#(rest k):ℝ) * k) * (k:ℝ)^k ≤ (#(mon e):ℝ) := by
        apply (log_le_log_iff (by positivity) r).mp
        rw [log_mul (by positivity) (by positivity),log_mul (by positivity) K.ne',
          log_mul (by norm_num) p.ne',log_pow]
        unfold bits at a
        linarith [mul_le_mul_of_nonneg_right H.1 H.lpos.le,H.2,
          log_le_sub_one_of_pos (show (0:ℝ) < 5 by norm_num)]
      exact_mod_cast l
    exact le_of_mul_le_mul_right (b.trans (mono_lower e)) (pow_pos uk _)
  · simp [not_nonempty_iff_eq_empty.mp hs]

lemma pos_count (H : Huge k) : 0 < monoidCount k := by
  let e : Fin k := ⟨0,Nat.cast_pos.mp H.pos⟩
  have h : Big (Fin k) := to_big H (by rw [n_fin]; linarith [H.pos])
  by_contra! t
  have w := mono_lower e
  rw [Nat.eq_zero_of_le_zero t,zero_mul] at w
  exact (card_pos.mpr (lower h e).1).not_ge w

lemma tends : Tendsto (fun k : ℕ => (monoidCount k : ℝ) / categoryCount k)
    atTop (nhds 1) := by
  have large : ∀ᶠ k : ℕ in atTop, Huge k := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop ((10:ℝ)^15)),
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop ((10:ℝ)^15))] with k h1 h2
    exact ⟨h1,h2⟩
  have lim : Tendsto (fun k : ℕ => (1:ℝ) - (k:ℝ)⁻¹) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ))).sub
      tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds ?_ ?_
  · filter_upwards [large] with k H
    have A : (0:ℝ) < monoidCount k := Nat.cast_pos.mpr (pos_count H)
    have B : (monoidCount k:ℝ) ≤ categoryCount k := Nat.cast_le.mpr (quot_bounds k).1
    have C : (categoryCount k:ℝ) ≤ monoidCount k + (#(rest k):ℝ) := by
      exact_mod_cast (quot_bounds k).2
    have D : 5 * (#(rest k):ℝ) * k ≤ monoidCount k := by exact_mod_cast small_error H
    rw [le_div_iff₀ (A.trans_le B),sub_mul,one_mul,inv_mul_eq_div]
    rw [sub_le_comm,le_div_iff₀ H.pos]
    linarith [mul_le_mul_of_nonneg_right C H.pos.le]
  · filter_upwards [large] with k H
    have A : (0:ℝ) < monoidCount k := Nat.cast_pos.mpr (pos_count H)
    have B : (monoidCount k:ℝ) ≤ categoryCount k := Nat.cast_le.mpr (quot_bounds k).1
    exact (div_le_one (A.trans_le B)).mpr B
end

end C125

theorem OMA.solution : type_of% @OMA.S_oeis_a125696.main := C125.tends
