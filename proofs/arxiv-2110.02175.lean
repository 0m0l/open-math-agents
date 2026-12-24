import OMAStatements.S_arxiv_2110_02175
import Mathlib

/-
assembled by scripts/preflight.py from problems/SetwiseMatchings
local modules are inlined below
-/

/- inlined SetwiseMatchings.Matchings -/
/-!
# Perfect matchings and common components

A matching is a fixed-point-free involution. The basic operations are relabelling,
cutting out a union of edges, and filling it in again. The components of two
matchings are the minimal nonempty subsets preserved by both involutions.
-/

noncomputable section

namespace SM

/-! ## Involutions, relabelling and re-pairing -/

section Basic
open Finset Equiv
open scoped Classical

/-- An involution without fixed points, with a finite type of all such maps on a finite set. -/
structure PM (V : Type) where
  toFun : V → V
  inv : Function.Involutive toFun
  ne : ∀ x, toFun x ≠ x

variable {V : Type}

instance : CoeFun (PM V) (fun _ => V → V) := ⟨PM.toFun⟩

theorem pm_ext {P Q : PM V} (h : ∀ x, P x = Q x) : P = Q := by
  cases P
  cases Q
  congr
  exact funext h

instance [Fintype V] : Fintype (PM V) :=
  Fintype.ofInjective PM.toFun (fun _ _ h => pm_ext (congrFun h))

@[simp] theorem pm_inv (P : PM V) (x : V) : P (P x) = x := P.inv x
@[simp] theorem pm_ne (P : PM V) (x : V) : P x ≠ x := P.ne x

def relab (e : Perm V) (P : PM V) : PM V where
  toFun x := e (P (e.symm x))
  inv x := by simp
  ne x := by
    intro h
    exact P.ne (e.symm x) (by simpa using congrArg e.symm h)

theorem relab_apply (e : Perm V) (P : PM V) (x : V) :
    relab e P x = e (P (e.symm x)) := rfl

@[simp] theorem relab_at (e : Perm V) (P : PM V) (x : V) :
    relab e P (e x) = e (P x) := by simp [relab_apply]

theorem relab_mul (e f : Perm V) (P : PM V) :
    relab (e * f) P = relab e (relab f P) := rfl

@[simp] theorem relab_symm (e : Perm V) (P : PM V) :
    relab e.symm (relab e P) = P := by
  apply pm_ext
  intro x
  simp [relab_apply]

def ren (e : Perm V) : Perm (PM V) :=
  ⟨relab e, relab e.symm, relab_symm e, relab_symm e.symm⟩

def Closed (P : PM V) (A : Finset V) := ∀ x ∈ A, P x ∈ A

@[simp] theorem closed_empty (P : PM V) : Closed P ∅ := by simp [Closed]

theorem Closed.iff {P : PM V} {A : Finset V} (h : Closed P A) (x : V) :
    P x ∈ A ↔ x ∈ A :=
  ⟨fun h' => by simpa only [pm_inv] using h _ h', h x⟩

variable [DecidableEq V]

theorem Closed.diff {P : PM V} {A B : Finset V} (ha : Closed P A) (hb : Closed P B) :
    Closed P (A \ B) := by
  intro x hx
  simpa only [mem_sdiff, ha.iff, hb.iff] using hx

theorem Closed.inter {P : PM V} {A B : Finset V} (ha : Closed P A) (hb : Closed P B) :
    Closed P (A ∩ B) := by
  intro x hx
  simpa only [mem_inter, ha.iff, hb.iff] using hx

theorem closed_pair (P : PM V) (x : V) : Closed P {x, P x} := by
  intro y hy
  simp only [mem_insert, mem_singleton] at hy
  rcases hy with rfl | rfl <;> simp

theorem Closed.erasePair {P : PM V} {A : Finset V} (h : Closed P A) {x y : V}
    (hxy : P x = y) : Closed P ((A.erase x).erase y) := by
  subst y
  rw [show (A.erase x).erase (P x) = A \ {x,P x} by ext; simp; tauto]
  exact h.diff (closed_pair P x)

theorem Closed.even {P : PM V} {A : Finset V} (ha : Closed P A) : Even A.card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simp
    have h' := mem_erase.mpr ⟨P.ne x,ha x hx⟩
    have sub : (A.erase x).erase (P x) ⊂ A :=
      Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hx)
    obtain ⟨n,hn⟩ := ih _ sub (ha.erasePair rfl)
    rw [card_erase_of_mem h', card_erase_of_mem hx] at hn
    have h2 := card_pos.mpr ⟨_,h'⟩
    rw [card_erase_of_mem hx] at h2
    exact ⟨n+1,by omega⟩

def flip (x y : V) (P : PM V) := relab (swap x y) P

theorem flip_apply (x y : V) (P : PM V) (z : V) :
    flip x y P z = swap x y (P (swap x y z)) := rfl

@[simp] theorem flip_twice (x y : V) (P : PM V) : flip x y (flip x y P) = P :=
  relab_symm (swap x y) P

@[simp] theorem flip_self (x : V) (P : PM V) : flip x x P = P := by
  apply pm_ext
  intro z
  simp [flip_apply]

theorem flip_edge (P : PM V) (x : V) : flip x (P x) P = P := by
  apply pm_ext
  intro z
  by_cases h : z = x
  · subst z; simp [flip_apply]
  by_cases h' : z = P x
  · subst z; simp [flip_apply]
  have p : P z ≠ x := fun he => h' (by simpa using congrArg P he)
  have q : P z ≠ P x := fun he => h (P.inv.injective he)
  rw [flip_apply, swap_apply_of_ne_of_ne h h', swap_apply_of_ne_of_ne p q]

variable [Fintype V]

omit [DecidableEq V] in
@[simp] theorem closed_univ (P : PM V) : Closed P univ := by simp [Closed]

theorem Closed.compl {P : PM V} {A : Finset V} (h : Closed P A) : Closed P Aᶜ := by
  intro x hx
  simpa only [mem_compl, h.iff] using hx

/-- All ways of re-pairing the vertices of a closed set. -/
def fill (P : PM V) (A : Finset V) :=
  univ.filter fun Q : PM V => ∀ x ∉ A, Q x = P x

@[simp] theorem mem_fill {P Q : PM V} {A : Finset V} :
    Q ∈ fill P A ↔ ∀ x ∉ A, Q x = P x := by simp [fill]

theorem fill_closed {P Q : PM V} {A : Finset V} (ha : Closed P A) (h : Q ∈ fill P A) :
    Closed Q A := by
  intro x hx
  by_contra hx'
  have h' := mem_fill.mp h _ hx'
  rw [pm_inv] at h'
  exact hx' ((ha.iff _).mp (h' ▸ hx))

@[simp] theorem fill_empty (P : PM V) : fill P ∅ = {P} := by
  ext Q
  simp only [mem_fill, notMem_empty, not_false_eq_true, forall_const, mem_singleton]
  exact ⟨pm_ext, fun h => by rw [h]; simp⟩

@[simp] theorem fill_univ (P : PM V) : fill P univ = univ := by ext; simp

theorem flip_fill {P Q : PM V} {A : Finset V} (ha : Closed P A) (h : Q ∈ fill P A)
    {x y : V} (hx : x ∈ A) (hy : y ∈ A) : flip x y Q ∈ fill P A := by
  refine mem_fill.mpr fun z hz => ?_
  have hp : P z ∉ A := mt (ha.iff z).mp hz
  rw [flip_apply, swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hx hz).symm
    (ne_of_mem_of_not_mem hy hz).symm, mem_fill.mp h z hz,
    swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hx hp).symm (ne_of_mem_of_not_mem hy hp).symm]

theorem fill_erase {P : PM V} {A : Finset V} {x y : V} (h : P x = y) :
    fill P ((A.erase x).erase y) = (fill P A).filter (fun Q => Q x = y) := by
  subst y
  ext Q
  rw [mem_filter, mem_fill, mem_fill]
  constructor
  · intro h
    exact ⟨fun z hz => h z (by simp [hz]), h x (by simp)⟩
  · rintro ⟨h,hy⟩ z hz
    by_cases h1 : z = x
    · rwa [h1]
    by_cases h2 : z = P x
    · rw [h2, pm_inv, ← hy, pm_inv]
    exact h z (by simpa [h1,h2] using hz)

/-- Split the completions according to the partner of x, using a single swap
to identify each fiber with the one containing the prescribed edge. -/
theorem fill_sum {P : PM V} {A : Finset V} (ha : Closed P A)
    {x y : V} (hx : x ∈ A) (hxy : P x = y) (f : PM V → ℝ) :
    ∑ Q ∈ fill P A, f Q =
      ∑ Q ∈ fill P ((A.erase x).erase y), ∑ z ∈ A.erase x, f (flip y z Q) := by
  have hy : y ∈ A := hxy ▸ ha x hx
  have hyx : y ≠ x := hxy ▸ P.ne x
  rw [← sum_fiberwise_of_maps_to (s := fill P A) (t := A.erase x)
    (g := fun Q => Q x) (fun Q hQ => mem_erase.mpr ⟨Q.ne x, fill_closed ha hQ x hx⟩) f,
    fill_erase hxy, sum_comm (s := (fill P A).filter _) (t := A.erase x)]
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨hzx,hzA⟩ := mem_erase.mp hz
  have he : ∀ Q : PM V, flip y z Q x = swap y z (Q x) :=
    fun Q => by rw [flip_apply, swap_apply_of_ne_of_ne hyx.symm hzx.symm]
  refine sum_bij' (fun Q _ => flip y z Q) (fun Q _ => flip y z Q) ?_ ?_
    (fun Q _ => flip_twice _ _ _) (fun Q _ => flip_twice _ _ _) (fun Q _ => (congrArg f (flip_twice _ _ _)).symm)
  · intro Q hQ
    obtain ⟨h1,h2⟩ := mem_filter.mp hQ
    exact mem_filter.mpr ⟨flip_fill ha h1 hy hzA, by rw [he, h2, swap_apply_right]⟩
  · intro Q hQ
    obtain ⟨h1,h2⟩ := mem_filter.mp hQ
    exact mem_filter.mpr ⟨flip_fill ha h1 hy hzA, by rw [he, h2, swap_apply_left]⟩

end Basic

/-! ## Common components and the components missed by a set -/

section Parts
open Finset Equiv
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Alternating components, including doubled edges. -/
def parts (P Q : PM V) : Finset (Finset V) :=
  univ.filter fun B => B.Nonempty ∧ Closed P B ∧ Closed Q B ∧
    ∀ T ⊆ B, T.Nonempty → Closed P T → Closed Q T → B ⊆ T

variable {P Q R : PM V} {A B T : Finset V} {x y z : V}

theorem in_parts : B ∈ parts P Q ↔ B.Nonempty ∧ Closed P B ∧ Closed Q B ∧
    ∀ T ⊆ B, T.Nonempty → Closed P T → Closed Q T → B ⊆ T := by
  simp only [parts, mem_filter, mem_univ, true_and]

theorem parts_comm (P Q : PM V) : parts P Q = parts Q P := by
  ext B
  simp only [in_parts]
  constructor <;> rintro ⟨h,hp,hq,hmin⟩ <;>
    exact ⟨h,hq,hp,fun T hs ht h1 h2 => hmin T hs ht h2 h1⟩

theorem part_exists (P Q : PM V) (x : V) : ∃ B ∈ parts P Q, x ∈ B := by
  let s := univ.filter fun B : Finset V => x ∈ B ∧ Closed P B ∧ Closed Q B
  have hs : s.Nonempty := ⟨univ,by simp [s]⟩
  obtain ⟨B,hB,hmin⟩ := exists_min_image s Finset.card hs
  obtain ⟨hx,hp,hq⟩ := (mem_filter.mp hB).2
  refine ⟨B, in_parts.mpr ⟨⟨_,hx⟩, hp,hq,?_⟩,hx⟩
  intro T hT hn h1 h2
  by_cases ht : x ∈ T
  · have ht' : T ∈ s := mem_filter.mpr ⟨mem_univ _,ht,h1,h2⟩
    exact (eq_of_subset_of_card_le hT (hmin T ht')).ge
  have hb : B \ T ∈ s := mem_filter.mpr ⟨mem_univ _,mem_sdiff.mpr ⟨hx,ht⟩,
    hp.diff h1,hq.diff h2⟩
  obtain ⟨y,hy⟩ := hn
  have he := eq_of_subset_of_card_le sdiff_subset (hmin _ hb)
  exact False.elim ((mem_sdiff.mp (show y ∈ B \ T from he.symm ▸ hT hy)).2 hy)

theorem part_sub (hb : B ∈ parts P Q) (hp : Closed P T) (hq : Closed Q T)
    (hx : x ∈ B) (ht : x ∈ T) : B ⊆ T := by
  obtain ⟨_,h1,h2,hmin⟩ := in_parts.mp hb
  exact (hmin (B ∩ T) inter_subset_left ⟨_,mem_inter.mpr ⟨hx,ht⟩⟩
    (h1.inter hp) (h2.inter hq)).trans inter_subset_right

theorem part_eq (hb : B ∈ parts P Q) (ht : T ∈ parts P Q)
    (hx : x ∈ B) (hx' : x ∈ T) : B = T :=
  Subset.antisymm (part_sub hb (in_parts.mp ht).2.1 (in_parts.mp ht).2.2.1 hx hx')
    (part_sub ht (in_parts.mp hb).2.1 (in_parts.mp hb).2.2.1 hx' hx)

theorem part_dichotomy (hb : B ∈ parts P Q) (hp : Closed P T) (hq : Closed Q T) :
    B ⊆ T ∨ B ⊆ Tᶜ := by
  obtain ⟨x,hx⟩ := (in_parts.mp hb).1
  by_cases ht : x ∈ T
  · exact Or.inl (part_sub hb hp hq hx ht)
  exact Or.inr (part_sub hb hp.compl hq.compl hx (mem_compl.mpr ht))

theorem part_disjoint {B T : Finset V} (hb : B ∈ parts P Q) (ht : T ∈ parts P Q)
    (hne : B ≠ T) : Disjoint B T :=
  disjoint_left.mpr fun _ hx hx' => hne (part_eq hb ht hx hx')

def missed (P Q : PM V) (A : Finset V) :=
  (parts P Q).filter fun B => Disjoint B A

theorem in_missed : B ∈ missed P Q A ↔ B ∈ parts P Q ∧ Disjoint B A :=
  mem_filter

@[simp] theorem missed_empty (P Q : PM V) : missed P Q ∅ = parts P Q := by
  ext; simp [in_missed]

@[simp] theorem missed_univ (P Q : PM V) : missed P Q univ = ∅ := by
  ext B
  simp only [in_missed, notMem_empty, iff_false]
  rintro ⟨hb,hd⟩
  obtain ⟨x,hx⟩ := (in_parts.mp hb).1
  exact disjoint_left.mp hd hx (mem_univ x)

theorem fill_trans (h : R ∈ fill Q A) : fill R A = fill Q A := by
  ext T
  simp only [mem_fill]
  exact forall_congr' fun x => forall_congr' fun hx => by rw [mem_fill.mp h _ hx]

theorem missed_congr (P : PM V) (h : R ∈ fill Q A) : missed P R A = missed P Q A := by
  have he : ∀ T : Finset V, Disjoint T A → (Closed R T ↔ Closed Q T) := by
    intro T hd
    unfold Closed
    exact forall_congr' fun x => forall_congr' fun hx => by
      rw [mem_fill.mp h x (disjoint_left.mp hd hx)]
  ext B
  rw [in_missed, in_missed]
  by_cases hd : Disjoint B A
  · simp only [in_parts, he B hd, hd, and_true]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    exact forall_congr' fun T => forall_congr' fun ht => by rw [he T (Disjoint.mono_left ht hd)]
  simp [hd]

theorem missed_erase (P Q : PM V) {A : Finset V}
    (hxy : Q x = y) :
    missed P Q ((A.erase x).erase y) =
      missed P Q A ∪ ((missed P Q ((A.erase x).erase y)).filter fun B => x ∈ B) := by
  ext B
  simp only [mem_union, mem_filter, in_missed]
  constructor
  · rintro ⟨hb,hd⟩
    by_cases h : x ∈ B
    · exact Or.inr ⟨⟨hb,hd⟩,h⟩
    have hy : y ∉ B := hxy ▸ mt (((in_parts.mp hb).2.2.1).iff x).mp h
    exact Or.inl ⟨hb,disjoint_left.mpr fun z hz hz' =>
      disjoint_left.mp hd hz (mem_erase.mpr ⟨ne_of_mem_of_not_mem hz hy,
        mem_erase.mpr ⟨ne_of_mem_of_not_mem hz h,hz'⟩⟩)⟩
  · rintro (⟨hb,hd⟩|⟨h,_⟩)
    · exact ⟨hb,Disjoint.mono_right ((erase_subset _ _).trans (erase_subset _ _)) hd⟩
    · exact h

theorem missed_step (P Q : PM V) {A : Finset V}
    (hx : x ∈ A) (hxy : Q x = y) (hb : B ∈ parts P Q) (hxb : x ∈ B) :
    (missed P Q ((A.erase x).erase y)).card =
    (missed P Q A).card + if Disjoint B ((A.erase x).erase y) then 1 else 0 := by
  rw [missed_erase P Q hxy, card_union_of_disjoint]
  · have he : ((missed P Q ((A.erase x).erase y)).filter fun T => x ∈ T) =
        if Disjoint B ((A.erase x).erase y) then {B} else ∅ := by
      ext T
      rw [mem_filter, in_missed]
      split <;> rename_i h
      · rw [mem_singleton]
        exact ⟨fun h' => part_eq h'.1.1 hb h'.2 hxb,by rintro rfl; exact ⟨⟨hb,h⟩,hxb⟩⟩
      · simp only [notMem_empty, iff_false]
        rintro ⟨⟨ht,hd⟩,hxt⟩
        exact h ((part_eq ht hb hxt hxb) ▸ hd)
    rw [he]
    split <;> simp
  · exact disjoint_left.mpr fun T ht h' => disjoint_left.mp (in_missed.mp ht).2 (mem_filter.mp h').2 hx

omit [Fintype V] [DecidableEq V] in
theorem closed_ren (e : Perm V) (P : PM V) (A : Finset V) :
    Closed (relab e P) (e.finsetCongr A) ↔ Closed P A := by
  simp only [Closed, finsetCongr_apply, mem_map_equiv, relab_apply, symm_apply_apply]
  exact (e.symm.surjective.forall (p := fun x => x ∈ A → P x ∈ A)).symm

theorem part_ren (e : Perm V) (P Q : PM V) (B : Finset V) :
    e.finsetCongr B ∈ parts (relab e P) (relab e Q) ↔ B ∈ parts P Q := by
  rw [in_parts,in_parts,closed_ren,closed_ren]
  have hn : (e.finsetCongr B).Nonempty ↔ B.Nonempty := map_nonempty
  rw [hn]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [e.finsetCongr.surjective.forall]
  simp only [closed_ren]
  simp only [finsetCongr_apply, map_nonempty, map_subset_map]

theorem parts_ren (e : Perm V) (P Q : PM V) :
    parts (relab e P) (relab e Q) = (parts P Q).map e.finsetCongr.toEmbedding := by
  ext B
  obtain ⟨T,rfl⟩ := e.finsetCongr.surjective B
  rw [part_ren,mem_map_equiv,symm_apply_apply]

theorem missed_ren (e : Perm V) (P Q : PM V) (A : Finset V) :
    missed (relab e P) (relab e Q) (e.finsetCongr A) =
      (missed P Q A).map e.finsetCongr.toEmbedding := by
  ext B
  obtain ⟨T,rfl⟩ := e.finsetCongr.surjective B
  rw [in_missed,part_ren,mem_map_equiv,symm_apply_apply,in_missed]
  simp [finsetCongr_apply]

end Parts

end SM

end

/- inlined SetwiseMatchings.Components -/
/-!
# Open paths and the component matrix

Sections 2 and 3 of ELEMENTARY.md use two identities for the same matrix.
First sum over re-pairings of any union of edges. Then specialize to a single
swap that merges an isolated pair with another component.
-/

noncomputable section

namespace SM

/-! ## Paths left after deleting selected edges of the second matching -/

section Paths
open Finset Equiv
open scoped Classical

variable {V : Type} [DecidableEq V]
variable {P Q R : PM V} {A B C T : Finset V} {x y z : V}

/-- Closed under the first matching and the retained edges of the second. -/
def Retained (P Q : PM V) (A B : Finset V) : Prop :=
  Closed P B ∧ ∀ x ∈ B, x ∉ A → Q x ∈ B

/-- The path with endpoint x has other endpoint y. The last condition gives a
witness separating this pair from all the other endpoints. -/
structure Ends (P Q : PM V) (A : Finset V) (x y : V) : Prop where
  mem : y ∈ A
  ne : y ≠ x
  same : ∀ B, Retained P Q A B → (x ∈ B ↔ y ∈ B)
  sep : ∃ B, Retained P Q A B ∧ x ∈ B ∧ ∀ z ∈ B, z ∈ A → z = x ∨ z = y

omit [DecidableEq V] in
theorem Retained.mono (h : Retained P Q A B) (hs : A ⊆ C) :
    Retained P Q C B :=
  ⟨h.1, fun x hx hn => h.2 x hx fun h' => hn (hs h')⟩

omit [DecidableEq V] in
theorem Ends.keep (h : Ends P Q C x y) (hs : A ⊆ C) (hx : x ∈ A) (hy : y ∈ A) :
    Ends P Q A x y := by
  refine ⟨hy,h.ne,fun B hb => h.same B (hb.mono hs),?_⟩
  obtain ⟨B,hb,hxb,hsep⟩ := h.sep
  refine ⟨B,⟨hb.1,fun z hz hn => hb.2 z hz fun hc => hn ?_⟩,hxb,
    fun z hz hza => hsep z hz (hs hza)⟩
  rcases hsep z hz hc with rfl | rfl <;> assumption

theorem Ends.join (h : Ends P Q C x y) (h' : Ends P Q C (Q y) z)
    (ha : Closed Q A) (hx : x ∈ A) (hy : y ∉ A)
    (hs : A ⊆ C) (hm : Q y ∈ C) (hc : ∀ a ∈ C, a ∉ A → a = y ∨ a = Q y) :
    Ends P Q A x z := by
  obtain ⟨B,hb,hxb,hb'⟩ := h.sep
  obtain ⟨T,ht,hyt,ht'⟩ := h'.sep
  have hby := (h.same _ hb).mp hxb
  have hn : Q y ∉ A := mt (ha.iff _).mp hy
  have hnb : Q y ∉ B := by
    intro hh
    rcases hb' _ hh hm with he | he
    · exact hn (he.symm ▸ hx)
    · exact Q.ne y he
  have hnz : z ∉ B := mt (h'.same _ hb).mpr hnb
  have hza : z ∈ A := by
    by_contra hza
    rcases hc _ h'.mem hza with he | he
    · exact hnz (he.symm ▸ hby)
    · exact h'.ne he
  refine ⟨hza, ne_of_mem_of_not_mem hxb hnz |>.symm, ?_, ?_⟩
  · intro S hS
    rw [h.same _ (hS.mono hs), ← h'.same _ (hS.mono hs)]
    exact ⟨fun hv => hS.2 _ hv hy, fun hv => by simpa using hS.2 _ hv hn⟩
  · refine ⟨B ∪ T,⟨?_,?_⟩,mem_union_left _ hxb,?_⟩
    · intro a ha'
      exact mem_union.mpr ((mem_union.mp ha').imp (hb.1 a) (ht.1 a))
    · intro a hav hna
      by_cases ha' : a ∈ C
      · rcases hc a ha' hna with rfl | rfl
        · exact mem_union_right _ hyt
        · rw [pm_inv]; exact mem_union_left _ hby
      · exact mem_union.mpr ((mem_union.mp hav).imp (fun h1 => hb.2 a h1 ha') (fun h1 => ht.2 a h1 ha'))
    · intro a hav haa
      rcases mem_union.mp hav with h1 | h1
      · exact Or.inl ((hb' _ h1 (hs haa)).resolve_right (ne_of_mem_of_not_mem haa hy))
      · exact Or.inr ((ht' _ h1 (hs haa)).resolve_left (ne_of_mem_of_not_mem haa hn))

variable [Fintype V]

/-- Every free endpoint has a mate. Restore one deleted edge at a time and join paths. -/
theorem path_pair (P Q : PM V) (A : Finset V) (ha : Closed Q A) (x : V) (hx : x ∈ A) :
    ∃ y, Ends P Q A x y := by
  revert ha x
  refine Finset.strongDownwardInduction (p := fun B => Closed Q B → ∀ a ∈ B, ∃ b, Ends P Q B a b)
    ?_ A (card_le_univ _)
  · intro A ih _ ha x hx
    by_cases hu : A = univ
    · subst A
      refine ⟨P x,mem_univ _,P.ne x,fun T ht => (ht.1.iff x).symm, {x,P x},
        ⟨closed_pair P x,fun z _ hn => (hn (mem_univ _)).elim⟩,by simp,?_⟩
      intro z hz _
      simpa using hz
    have hh : ∃ u, u ∉ A := by
      by_contra! h
      exact hu (eq_univ_of_forall h)
    obtain ⟨u,hu⟩ := hh
    let C := insert u (insert (Q u) A)
    have hs : A ⊆ C := by intro a h; simp [C,h]
    have hc : Closed Q C := by
      intro a h
      simp only [C,mem_insert] at h ⊢
      rcases h with rfl|rfl|h
      · simp
      · simp
      · exact Or.inr (Or.inr (ha a h))
    have hlt : A ⊂ C := ⟨hs,fun h => hu (h (by simp [C]))⟩
    obtain ⟨y,hy⟩ := ih (card_le_univ C) hlt hc x (hs hx)
    by_cases hya : y ∈ A
    · exact ⟨y,hy.keep hs hx hya⟩
    obtain ⟨z,hz⟩ := ih (card_le_univ C) hlt hc (Q y) (hc y hy.mem)
    refine ⟨z,hy.join hz ha hx hya hs (hc y hy.mem) ?_⟩
    intro a hac han
    have hy' := hy.mem
    simp only [C,mem_insert,hya,han,or_false] at hy' hac
    rcases hy' with rfl | rfl
    · exact hac
    · rw [pm_inv]; exact hac.symm

/-- Adding an edge creates a closed component exactly when it connects the two ends of a path. -/
theorem Ends.count (h : Ends P Q A x y) (hx : x ∈ A) (hr : R ∈ fill Q A) (hrx : R x = z) :
    (missed P R ((A.erase x).erase z)).card =
      (missed P Q A).card + if z = y then 1 else 0 := by
  obtain ⟨B,hb,hxb⟩ := part_exists P R x
  rw [missed_step P R hx hrx hb hxb,missed_congr P hr]
  have hrb := in_parts.mp hb
  have hh : Retained P Q A B := ⟨hrb.2.1,fun a ha hn => by
    rw [← mem_fill.mp hr _ hn]; exact hrb.2.2.1 a ha⟩
  have hyb := (h.same _ hh).mp hxb
  by_cases he : z = y
  · rw [he] at hrx ⊢
    obtain ⟨T,ht,hxt,hsep⟩ := h.sep
    have hyt := (h.same _ ht).mp hxt
    have hrt : Closed R T := by
      intro a hat
      by_cases haa : a ∈ A
      · rcases hsep a hat haa with rfl|rfl
        · rwa [hrx]
        · rw [← hrx, pm_inv]; exact hxt
      rw [mem_fill.mp hr _ haa]
      exact ht.2 _ hat haa
    have hs := part_sub hb ht.1 hrt hxb hxt
    have hd : Disjoint B ((A.erase x).erase y) := by
      refine disjoint_left.mpr fun a ha h' => ?_
      simp only [mem_erase] at h'
      exact (hsep a (hs ha) h'.2.2).elim h'.2.1 h'.1
    simp [hd]
  · have hd : ¬ Disjoint B ((A.erase x).erase z) :=
      not_disjoint_iff.mpr ⟨y,hyb,mem_erase.mpr ⟨Ne.symm he,mem_erase.mpr ⟨h.ne,h.mem⟩⟩⟩
    simp [hd,he]

end Paths

/-! ## Counting re-pairings with a weight for each cycle -/

section Gram
open Finset Equiv
open scoped Classical

def rise (r : ℕ) (d : ℝ) := ∏ i ∈ range r, (d + 2*i)

@[simp] theorem rise_zero (d : ℝ) : rise 0 d = 1 := by simp [rise]

theorem rise_succ (r : ℕ) (d : ℝ) : rise (r+1) d = rise r d * (d+2*r) :=
  prod_range_succ _ _

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Each common component contributes one factor of the real parameter. -/
def gram (d : ℝ) : Matrix (PM V) (PM V) ℝ :=
  Matrix.of fun P Q => d ^ (parts P Q).card

theorem gram_apply (d : ℝ) (P Q : PM V) : gram d P Q = d ^ (parts P Q).card := rfl

theorem gram_sym (d : ℝ) (P Q : PM V) : gram d P Q = gram d Q P := by
  rw [gram_apply,gram_apply,parts_comm]

theorem gram_ren (d : ℝ) (e : Perm V) (P Q : PM V) :
    gram d (relab e P) (relab e Q) = gram d P Q := by
  rw [gram_apply,parts_ren,card_map,gram_apply]

/-- Summing over re-pairings gives a rising product times the weight of untouched cycles. -/
theorem gram_fill (P Q : PM V) {A : Finset V} (ha : Closed Q A)
    (r : ℕ) (hn : A.card = 2*r) (d : ℝ) :
    ∑ R ∈ fill Q A, gram d P R = rise r d * d ^ (missed P Q A).card := by
  induction r generalizing A Q with
  | zero =>
    have he : A = ∅ := card_eq_zero.mp (by omega)
    simp [he,gram_apply]
  | succ r ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨y,hy⟩ := path_pair P Q A ha x hx
    have hym : y ∈ A.erase x := mem_erase.mpr ⟨hy.ne,hy.mem⟩
    have hf : ∀ R ∈ fill Q A, R x ∈ A.erase x := fun R hr =>
      mem_erase.mpr ⟨R.ne x,fill_closed ha hr x hx⟩
    rw [← sum_fiberwise_of_maps_to (g := fun R => R x) hf (fun R => gram d P R)]
    have he : ∀ z ∈ A.erase x,
        ∑ R ∈ fill Q A with R x = z, gram d P R =
        rise r d * d ^ (missed P Q A).card * (1 + if z = y then d - 1 else 0) := by
      intro z hz
      obtain ⟨hzx,hza⟩ := mem_erase.mp hz
      let R := flip (Q x) z Q
      have hr : R ∈ fill Q A :=
        flip_fill ha (mem_fill.mpr fun _ _ => rfl) (ha _ hx) hza
      have hrx : R x = z := by
        unfold R
        rw [flip_apply,swap_apply_of_ne_of_ne (Q.ne x).symm hzx.symm,swap_apply_left]
      have hcard : ((A.erase x).erase z).card = 2*r := by
        rw [card_erase_of_mem hz,card_erase_of_mem hx]; omega
      rw [← fill_trans hr, ← fill_erase hrx, ih R ((fill_closed ha hr).erasePair hrx) hcard,
        hy.count hx hr hrx, pow_add]
      split <;> ring
    rw [sum_congr rfl he, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul,
      sum_ite_eq', if_pos hym, card_erase_of_mem hx, hn, rise_succ,
      show 2*(r+1)-1 = 2*r+1 by omega]
    push_cast
    ring

theorem missed_pair (P Q : PM V) (x : V) :
    (parts P Q).card = (missed P Q {x,Q x}).card + 1 := by
  obtain ⟨B,hb,hxb⟩ := part_exists P Q x
  have h := missed_step P Q (A := {x,Q x}) (by simp) (x := x) rfl hb hxb
  simpa [P.ne x, (Q.ne x).symm] using h

/-- Swapping one end of a shared edge into a different pair merges two components. -/
theorem gram_flip (d : ℝ) (P Q : PM V) {x y z : V} (hp : P x = y) (hq : Q x = y)
    (hzx : z ≠ x) (hzy : z ≠ y) : d * gram d P (flip y z Q) = gram d P Q := by
  let A : Finset V := {x,y,z,Q z}
  have hyx : y ≠ x := hp ▸ P.ne x
  have hy : Q y = x := by rw [← hq,pm_inv]
  have hwx : Q z ≠ x := fun h => hzy (Q.inv.injective (h.trans hy.symm))
  have hwy : Q z ≠ y := fun h => hzx (Q.inv.injective (h.trans hq.symm))
  have hx : x ∈ A := by simp [A]
  have ha : Closed Q A := by
    intro a h
    simp only [A,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> simp_all [A]
  have hpath : Ends P Q A x y := by
    have hc : Closed P {x,y} := hp ▸ closed_pair P x
    refine ⟨by simp [A],hyx,fun T ht => ?_,{x,y},⟨hc,?_⟩,by simp,?_⟩
    · rw [← hp]; exact (ht.1.iff _).symm
    · intro a h hna
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl <;> simp [A] at hna
    · intro a h _; simpa using h
  let R := flip y z Q
  have hr : R ∈ fill Q A := flip_fill ha (mem_fill.mpr fun _ _ => rfl)
    (by simp [A]) (by simp [A])
  have hrx : R x = z := by
    unfold R
    rw [flip_apply,swap_apply_of_ne_of_ne hyx.symm hzx.symm,hq,swap_apply_left]
  have hrz : R y = Q z := by
    unfold R
    rw [flip_apply,swap_apply_left,swap_apply_of_ne_of_ne hwy (Q.ne z)]
  have e1 := hpath.count hx (R := Q) (mem_fill.mpr fun _ _ => rfl) hq
  have e2 := hpath.count hx hr hrx
  have s1 : (A.erase x).erase y = {z,Q z} := by
    ext a
    simp [A]
    grind
  have s2 : (A.erase x).erase z = {y,R y} := by
    ext a
    simp [A,hrz]
    grind [pm_ne]
  rw [s1, if_pos rfl] at e1
  rw [s2, if_neg hzy] at e2
  have hh : (parts P Q).card = (parts P R).card + 1 := by
    rw [missed_pair P Q z,missed_pair P R y]; omega
  rw [gram_apply,gram_apply,hh,pow_succ,mul_comm]

end Gram

end SM

end

/- inlined SetwiseMatchings.Kernel -/
/-!
# Alternating sums and the supporting kernel

Sections 3 and 4 of ELEMENTARY.md. A finite difference over subsets kills
the entries on intersecting pairs. The same alternating sum, applied to
the component matrix, changes its parameter by one.
-/

noncomputable section

namespace SM

/-! ## Finite differences over the edges of a matching -/

section Sieve
open Finset Equiv
open scoped Classical

theorem rise_succ_left (m : ℕ) (d : ℝ) : rise (m+1) d = rise m (d+2) * d := by
  unfold rise
  rw [prod_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero]
  congr 1
  exact prod_congr rfl fun i _ => by ring

def fall (m : ℕ) (d : ℝ) := rise m (2-d)

@[simp] theorem fall_zero (d : ℝ) : fall 0 d = 1 := rise_zero _

theorem fall_succ (m : ℕ) (d : ℝ) : fall (m+1) d = fall m d * (2-d+2*m) :=
  rise_succ _ _

theorem fall_shift (m : ℕ) (d : ℝ) : fall (m+1) (d+2) = fall m d * (-d) := by
  unfold fall
  rw [rise_succ_left,show 2-(d+2)+2 = 2-d by ring,show 2-(d+2) = -d by ring]

theorem fall_diff (m : ℕ) (d : ℝ) :
    fall (m+1) d - fall (m+1) (d+2) = (2*m+2)*fall m d := by
  rw [fall_succ,fall_shift]; ring

theorem fall_move (r m : ℕ) (d : ℝ) :
    fall m (d + 2*r) * rise r (d-2*m) = fall m d * rise r d := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.cast_succ, show d+2*((r:ℝ)+1) = d+2*r+2 by ring, rise_succ, rise_succ]
    have h : fall m (d+2*r+2) * (d-2*m+2*r) = fall m (d+2*r) * (d+2*r) := by
      have he := fall_shift m (d+2*r)
      rw [fall_succ] at he
      linear_combination -he
    calc
      _ = (fall m (d+2*r+2) * (d-2*m+2*r)) * rise r (d-2*m) := by ring
      _ = (fall m (d+2*r) * rise r (d-2*m)) * (d+2*r) := by rw [h]; ring
      _ = _ := by rw [ih]; ring

variable {V : Type} [Fintype V] [DecidableEq V]

def blocks (Q : PM V) : Finset (Finset V) := univ.filter (Closed Q)

omit [DecidableEq V] in
@[simp] theorem in_blocks {Q : PM V} {A : Finset V} : A ∈ blocks Q ↔ Closed Q A := by
  simp [blocks]

def cut (Q : PM V) (E : Finset V) := (blocks Q).filter (· ⊆ E)

theorem in_cut {Q : PM V} {A E : Finset V} :
    A ∈ cut Q E ↔ Closed Q A ∧ A ⊆ E := by simp [cut]

@[simp] theorem cut_univ (Q : PM V) : cut Q univ = blocks Q := by ext; simp [in_cut]
@[simp] theorem cut_empty (Q : PM V) : cut Q ∅ = {∅} := by ext; simp [in_cut]; rintro rfl; simp

theorem cut_step (Q : PM V) {E : Finset V} (he : Closed Q E) {x : V} (hx : x ∈ E)
    (f : ℕ → ℝ) :
    ∑ A ∈ cut Q E, f (A.card/2) =
      ∑ A ∈ cut Q ((E.erase x).erase (Q x)), (f (A.card/2) + f (A.card/2+1)) := by
  let y := Q x
  have hy : y ∈ E := he _ hx
  have hyx : y ≠ x := Q.ne x
  have hxy : Q y = x := Q.inv _
  have h0 : (cut Q E).filter (fun A => x ∉ A) = cut Q ((E.erase x).erase y) := by
    ext A
    simp only [mem_filter,in_cut]
    constructor
    · rintro ⟨⟨ha,hs⟩,hn⟩
      refine ⟨ha,fun a h => mem_erase.mpr ⟨?_,mem_erase.mpr ⟨ne_of_mem_of_not_mem h hn,hs h⟩⟩⟩
      exact ne_of_mem_of_not_mem h (mt (ha.iff x).mp hn)
    · rintro ⟨ha,hs⟩
      exact ⟨⟨ha,hs.trans ((erase_subset _ _).trans (erase_subset _ _))⟩,
        fun h => absurd (hs h) (by simp)⟩
  rw [← sum_filter_add_sum_filter_not (cut Q E) (fun A => x ∈ A), h0,
    sum_add_distrib,add_comm]
  congr 1
  refine sum_bij' (fun A _ => (A.erase x).erase y) (fun A _ => insert x (insert y A))
    ?_ ?_ ?_ ?_ ?_
  · intro A ha
    obtain ⟨hc,hs⟩ := in_cut.mp (mem_filter.mp ha).1
    exact in_cut.mpr ⟨hc.erasePair rfl,erase_subset_erase _ (erase_subset_erase _ hs)⟩
  · intro A ha
    obtain ⟨hc,hs⟩ := in_cut.mp ha
    refine mem_filter.mpr ⟨in_cut.mpr ⟨?_,?_⟩,mem_insert_self _ _⟩
    · intro a hav
      simp only [mem_insert] at hav ⊢
      rcases hav with rfl|rfl|hav
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hxy
      · exact Or.inr (Or.inr (hc _ hav))
    · exact insert_subset hx (insert_subset hy (hs.trans ((erase_subset _ _).trans (erase_subset _ _))))
  · intro A ha
    obtain ⟨h,hx'⟩ := mem_filter.mp ha
    have hym : y ∈ A.erase x := mem_erase.mpr ⟨hyx,(in_cut.mp h).1 _ hx'⟩
    rw [insert_erase hym,insert_erase hx']
  · intro A ha
    have hs := (in_cut.mp ha).2
    have hn : x ∉ insert y A := by
      simp [hyx.symm,show x ∉ A from fun h => absurd (hs h) (by simp)]
    rw [erase_insert hn,erase_insert (show y ∉ A from fun h => absurd (hs h) (by simp [y]))]
  · intro A ha
    obtain ⟨h,hx'⟩ := mem_filter.mp ha
    have hym : y ∈ A.erase x := mem_erase.mpr ⟨hyx,(in_cut.mp h).1 _ hx'⟩
    have hh := card_pos.mpr ⟨_, hym⟩
    rw [card_erase_of_mem hx'] at hh
    rw [card_erase_of_mem hym,card_erase_of_mem hx']
    congr 1; omega

def signFall (d : ℝ) (m r : ℕ) := (-1 : ℝ)^r * fall m (d+2*r)

/-- An alternating sum of a degree-m polynomial over more than m edges vanishes. -/
theorem cut_cancel (Q : PM V) {E : Finset V} (he : Closed Q E) {m : ℕ}
    (hm : 2*m < E.card) (d : ℝ) :
    ∑ A ∈ cut Q E, signFall d m (A.card/2) = 0 := by
  induction m generalizing E with
  | zero =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < E.card by omega)
    rw [cut_step Q he hx (signFall d 0)]
    simp [signFall, pow_succ]
  | succ m ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < E.card by omega)
    have hym := mem_erase.mpr ⟨Q.ne x,he _ hx⟩
    have hs : 2*m < ((E.erase x).erase (Q x)).card := by
      rw [card_erase_of_mem hym,card_erase_of_mem hx]; omega
    have hdiff (r : ℕ) :
        signFall d (m+1) r + signFall d (m+1) (r+1) = (2*m+2)*signFall d m r := by
      unfold signFall
      rw [pow_succ,Nat.cast_succ,show d+2*((r:ℝ)+1) = d+2*r+2 by ring]
      linear_combination (-1:ℝ)^r * fall_diff m (d+2*r)
    rw [cut_step Q he hx (signFall d (m+1))]
    simp_rw [hdiff]
    rw [← mul_sum,ih (he.erasePair rfl) hs, mul_zero]

theorem missed_expand (P Q : PM V) (A : Finset V) (d : ℝ) :
    d ^ (missed P Q A).card =
    ∑ T ∈ (parts P Q).powerset,
      if A ⊆ (T.biUnion id)ᶜ then (d-1)^T.card else 0 := by
  have he : (missed P Q A).powerset =
      (parts P Q).powerset.filter fun T => A ⊆ (T.biUnion id)ᶜ := by
    ext T
    simp only [mem_filter,mem_powerset,subset_compl_iff_disjoint_right,
      disjoint_comm (a := A),disjoint_biUnion_left,id]
    exact ⟨fun h => ⟨fun _ ht => (in_missed.mp (h ht)).1,fun _ ht => (in_missed.mp (h ht)).2⟩,
      fun h _ ht => in_missed.mpr ⟨h.1 ht,h.2 _ ht⟩⟩
  rw [← sum_filter, ← he]
  simpa only [prod_const,sub_add_cancel] using
    (prod_add_one (f := fun _ : Finset V => d-1) (missed P Q A))

theorem pieces_cover (P Q : PM V) : (parts P Q).biUnion id = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨B,hb,hx⟩ := part_exists P Q x
  exact mem_biUnion.mpr ⟨B,hb,hx⟩

/-- Expand over missed components. Only the choice of all components survives. -/
theorem alt_gram (P Q : PM V) (d : ℝ) :
    ∑ A ∈ blocks Q, (-1 : ℝ)^(A.card/2) * d ^ (missed P Q A).card =
      gram (d-1) P Q := by
  simp_rw [missed_expand P Q _ d, mul_sum,mul_ite,mul_zero]
  rw [sum_comm,sum_eq_single_of_mem (parts P Q) (mem_powerset.mpr Subset.rfl)]
  · rw [pieces_cover,compl_univ,← sum_filter]
    change ∑ A ∈ cut Q ∅, _ = _
    simp [gram_apply]
  · intro T ht hne
    have hs := mem_powerset.mp ht
    have hc : Closed Q (T.biUnion id) := by
      intro x hx
      obtain ⟨B,hb,hx⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨B,hb,(in_parts.mp (hs hb)).2.2.1 _ hx⟩
    have hn : 0 < (T.biUnion id)ᶜ.card := by
      by_contra! h
      have he : T.biUnion id = univ := by
        have heq := card_eq_zero.mp (show (T.biUnion id)ᶜ.card = 0 by omega)
        simpa using congrArg (fun B : Finset V => Bᶜ) heq
      apply hne
      refine Subset.antisymm hs fun B hb => ?_
      obtain ⟨x,hx⟩ := (in_parts.mp hb).1
      obtain ⟨C,hc,hxc⟩ := mem_biUnion.mp (show x ∈ T.biUnion id by rw [he]; simp)
      rwa [part_eq hb (hs hc) hx hxc]
    have h := cut_cancel Q hc.compl (m := 0) (by omega) d
    simp only [signFall,fall_zero,mul_one,cut] at h
    rw [← sum_filter, ← sum_mul,h,zero_mul]

end Sieve

/-! ## The shift operator and the polynomial kernel -/

section Kernel
open Finset Equiv
open scoped Classical Matrix

def Regular (d : ℝ) : Prop := ∀ i j : ℕ, d+i-j ≠ 0

theorem regular_between {d : ℝ} (h1 : 1 < d) (h2 : d < 2) : Regular d := by
  intro i j he
  have lo : 1+i < j := by exact_mod_cast (show 1+(i:ℝ) < j by linarith)
  have hi : j < 2+i := by exact_mod_cast (show (j:ℝ) < 2+i by linarith)
  omega

theorem Regular.sub {d : ℝ} (h : Regular d) (a : ℕ) : Regular (d-a) := by
  intro i j he
  apply h i (a+j)
  push_cast; linarith

theorem Regular.down {d : ℝ} (h : Regular d) (a : ℕ) : Regular (d-2*a) := by
  simpa using h.sub (2*a)

theorem Regular.rise_ne {d : ℝ} (h : Regular d) (a : ℕ) : rise a d ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  exact fun i _ => by simpa using h (2*i) 0

theorem Regular.one {d : ℝ} (h : Regular d) : d-1 ≠ 0 := by simpa using h 0 1

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Count re-pairings with alternating signs and the reciprocal rising product. -/
def phi (d : ℝ) : Matrix (PM V) (PM V) ℝ :=
  Matrix.of fun Q R => ∑ A ∈ blocks Q,
    if R ∈ fill Q A then (-1 : ℝ)^(A.card/2) / rise (A.card/2) d else 0

theorem phi_sym (d : ℝ) (Q R : PM V) : phi d Q R = phi d R Q := by
  simp only [phi,Matrix.of_apply,blocks,sum_filter]
  refine sum_congr rfl fun A _ => ?_
  by_cases h : R ∈ fill Q A
  · have h' : Q ∈ fill R A := by rw [fill_trans h]; simp
    have he : Closed Q A ↔ Closed R A := ⟨fun hc => fill_closed hc h, fun hc => fill_closed hc h'⟩
    rw [he,if_pos h,if_pos h']
  · have h' : Q ∉ fill R A := fun ht => h (by rw [fill_trans ht]; simp)
    simp [h,h']

theorem phi_prod (P Q : PM V) (d e : ℝ) :
    (gram (V := V) d * phi (V := V) e) P Q =
      ∑ A ∈ blocks Q, (rise (A.card/2) d * d ^ (missed P Q A).card) *
        ((-1 : ℝ)^(A.card/2) / rise (A.card/2) e) := by
  rw [Matrix.mul_apply]
  simp_rw [phi_sym e _ Q]
  simp only [phi,Matrix.of_apply,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun A ha => ?_
  have hb := in_blocks.mp ha
  have hc : A.card = 2*(A.card/2) := by obtain ⟨n,hn⟩ := hb.even; omega
  rw [← sum_filter, ← sum_mul, show univ.filter (fun R => R ∈ fill Q A) = fill Q A by ext; simp,
    gram_fill P Q hb _ hc]

theorem phi_shift {d : ℝ} (hd : Regular d) :
    phi (V := V) d * gram d = gram (d-1) := by
  ext P Q
  rw [← gram_sym,← alt_gram,Matrix.mul_apply]
  have he := phi_prod Q P d d
  rw [Matrix.mul_apply] at he
  refine Eq.trans (b := ∑ R, gram d Q R * phi d R P) ?_ (he.trans ?_)
  · exact sum_congr rfl fun R _ => by rw [phi_sym d P R,gram_sym d R Q,mul_comm]
  · refine sum_congr rfl fun A _ => ?_
    have hn := hd.rise_ne (A.card/2)
    field_simp

/-- A polynomial matrix. The geometric sum removes the vanishing factor at one. -/
def kernel (m : ℕ) (d : ℝ) : Matrix (PM V) (PM V) ℝ :=
  Matrix.of fun P Q => ∑ A ∈ blocks Q,
    signFall d m (A.card/2) * ∑ j ∈ range (missed P Q A).card, d^j

theorem kernel_apply (m : ℕ) (d : ℝ) (P Q : PM V) :
    kernel m d P Q = ∑ A ∈ blocks Q,
      signFall d m (A.card/2) * ∑ j ∈ range (missed P Q A).card, d^j := rfl

theorem kernel_ren (m : ℕ) (d : ℝ) (e : Perm V) (P Q : PM V) :
    kernel m d (relab e P) (relab e Q) = kernel m d P Q := by
  symm
  rw [kernel_apply,kernel_apply]
  refine sum_bij' (fun A _ => e.finsetCongr A) (fun A _ => e.finsetCongr.symm A)
    (fun A ha => in_blocks.mpr ((closed_ren _ _ _).mpr (in_blocks.mp ha))) ?_
    (fun A _ => e.finsetCongr.symm_apply_apply A)
    (fun A _ => e.finsetCongr.apply_symm_apply A) ?_
  · intro A ha
    exact in_blocks.mpr ((closed_ren _ _ _).mp (by
      rw [apply_symm_apply]; exact in_blocks.mp ha))
  · intro A _
    rw [missed_ren,card_map,finsetCongr_apply,card_map]

theorem kernel_cont (m : ℕ) (P Q : PM V) :
    Continuous fun d => kernel m d P Q := by
  simp only [kernel_apply,signFall,fall,rise]
  fun_prop

theorem kernel_prod {m : ℕ} (hm : 2*m < Fintype.card V) {d : ℝ} (hd : Regular d) :
    (d-1) • kernel (V := V) m d = fall m d • (gram d * phi (d-2*m)) := by
  ext P Q
  rw [Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,kernel_apply,
    phi_prod,mul_sum,mul_sum]
  have hz := cut_cancel Q (closed_univ Q) (m := m) (by simpa using hm) d
  rw [cut_univ] at hz
  conv_rhs => rw [← sub_zero (∑ _ ∈ _, _), ← hz, ← sum_sub_distrib]
  refine sum_congr rfl fun A _ => ?_
  rw [mul_left_comm, mul_geom_sum,signFall]
  have hn := (hd.down m).rise_ne (A.card/2)
  have he := fall_move (A.card/2) m d
  field_simp
  linear_combination d^(missed P Q A).card * he

/-- For each missed component its complement has more than m free edges. -/
theorem kernel_vanish {P Q : PM V} {S : Finset V} (hp : Closed P S) (hq : Closed Q S)
    {m : ℕ} (h1 : 2*m < S.card) (h2 : 2*m < Sᶜ.card) :
    kernel m 1 P Q = 0 := by
  have he : ∀ A : Finset V, (∑ j ∈ range (missed P Q A).card, (1:ℝ)^j) =
      ∑ B ∈ parts P Q, if A ⊆ Bᶜ then (1:ℝ) else 0 := by
    intro A
    simp only [one_pow,sum_const,nsmul_eq_mul,mul_one,card_range,sum_boole,missed]
    simp only [subset_compl_iff_disjoint_right,disjoint_comm (a := A)]
  simp_rw [kernel_apply,he,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  refine sum_eq_zero fun B hb => ?_
  have hc : 2*m < Bᶜ.card := by
    rcases part_dichotomy hb hp hq with h|h
    · exact h2.trans_le (card_le_card (compl_le_compl h))
    · have hs : S ⊆ Bᶜ := by simpa using (compl_le_compl h)
      exact h1.trans_le (card_le_card hs)
  rw [← sum_filter]
  exact cut_cancel Q (in_parts.mp hb).2.2.1.compl hc 1

end Kernel

end SM

end

/- inlined SetwiseMatchings.Symmetry -/
/-!
# Reduction to one vector in each eigenspace

Sections 1 and 2 of ELEMENTARY.md. Minimize the total colour among
colourings admitting a nonzero symmetric eigenvector. The resulting
identities determine the vector up to scale and give the eigenvalue of
the component matrix by exposing pairs one at a time.
-/

noncomputable section

namespace SM

/-! ## Choosing a colouring of minimal total colour -/

section Highest
open Finset Equiv
open scoped Classical Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

def Equivariant (M : Matrix (PM V) (PM V) ℝ) :=
  ∀ (e : Perm V) (P Q : PM V), M (relab e P) (relab e Q) = M P Q

def row (c : V → ℕ) (i : ℕ) := univ.filter fun x => c x = i

omit [DecidableEq V] in
@[simp] theorem in_row {c : V → ℕ} {i : ℕ} {x : V} : x ∈ row c i ↔ c x = i := by
  simp [row]

def SymRows (c : V → ℕ) (v : PM V → ℝ) :=
  ∀ e : Perm V, (∀ a, c (e a) = c a) → ∀ P, v (relab e P) = v P

/-- Symmetry within each row and vanishing after moving a vertex to any earlier row. -/
structure Highest (c : V → ℕ) (v : PM V → ℝ) : Prop where
  sym : SymRows c v
  vanish : ∀ y i, i < c y → ∀ P, ∑ z ∈ row c i, v (flip y z P) = -v P

variable {M : Matrix (PM V) (PM V) ℝ} {c : V → ℕ} {v : PM V → ℝ} {a : ℝ}

omit [DecidableEq V] in
theorem Equivariant.act (hM : Equivariant M) (e : Perm V) (v : PM V → ℝ) :
    M *ᵥ (fun R => v (relab e R)) = fun R => (M *ᵥ v) (relab e R) := by
  funext P
  change ∑ Q, M P Q * v (relab e Q) = ∑ Q, M (relab e P) Q * v Q
  rw [← Equiv.sum_comp (ren e) (fun Q => M (relab e P) Q * v Q)]
  exact sum_congr rfl fun Q _ => by change _ = M _ (relab _ _) * _; rw [hM e P Q]; rfl

theorem higher_sum {y : V} {i : ℕ}
    (h : SymRows c v) :
    SymRows (Function.update c y i) (∑ z ∈ insert y (row c i), fun P => v (flip y z P)) := by
  let b := Function.update c y i
  let S := insert y (row c i)
  have hS (u : V) : u ∈ S ↔ b u = i := by
    by_cases he : u = y
    · simp [S,he,b]
    · simp [S,he,b]
  intro e he P
  change ∀ x, b (e x) = b x at he
  rw [Finset.sum_apply,Finset.sum_apply]
  symm
  refine sum_bij' (fun u _ => e u) (fun u _ => e.symm u)
    (fun u hu => (hS _).mpr ((he u).trans ((hS u).mp hu))) ?_
    (fun u _ => e.symm_apply_apply _) (fun u _ => e.apply_symm_apply _) ?_
  · intro u hu
    apply (hS _).mpr
    rw [← he (e.symm u),apply_symm_apply]
    exact (hS _).mp hu
  · intro u hu
    let f := swap y (e u) * e * swap y u
    have hfy : f y = y := by simp [f]
    have hby : b y = i := by simp [b]
    have hbu := (hS u).mp hu
    have hbf (x : V) : b (f x) = b x := by
      simp only [f,Perm.mul_apply]
      rw [apply_swap_eq_self (hby.trans ((he u).trans hbu).symm),he,
        apply_swap_eq_self (hby.trans hbu.symm)]
    have hcf (x : V) : c (f x) = c x := by
      by_cases hh : x = y
      · rw [hh,hfy]
      have hne : f x ≠ y := fun h' => hh (f.injective (h'.trans hfy.symm))
      simpa [b,hne,hh] using hbf x
    have hh := h f hcf (flip y u P)
    rw [show relab f (flip y u P) = flip y (e u) (relab e P) by
      simp only [f,relab_mul]
      change flip y (e u) (relab e (flip y u (flip y u P))) = _
      rw [flip_twice]] at hh
    exact hh.symm

omit [DecidableEq V] in
theorem sorted_rows (h : ∀ b : V → ℕ, SymRows b v → ∑ x, c x ≤ ∑ x, b x)
    (hv : SymRows c v) : Antitone (fun i => (row c i).card) := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  let b : V → ℕ := fun x => swap i j (c x)
  have hb : SymRows b v := by
    intro e he
    exact hv e fun x => (swap i j).injective (he x)
  have heq (x : V) :
      b x + (if c x = j then (j-i) else 0) = c x + (if c x = i then (j-i) else 0) := by
    unfold b
    rw [swap_apply_def]
    split_ifs <;> omega
  have hh := sum_congr (s₁ := univ) rfl (fun x _ => heq x)
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul] at hh
  change (row c j).card ≤ (row c i).card
  apply Nat.le_of_mul_le_mul_right _ (show 0 < j-i by omega)
  unfold row
  have he := h b hb
  omega

/-- There is a vector with both symmetries and weakly decreasing class sizes in each eigenspace. -/
theorem highest_exists (hM : Equivariant M) (hv : v ≠ 0) (hev : M *ᵥ v = a • v) :
    ∃ (c : V → ℕ) (w : PM V → ℝ), w ≠ 0 ∧ M *ᵥ w = a • w ∧ Highest c w ∧
      Antitone (fun i => (row c i).card) := by
  let p (n : ℕ) := ∃ (c : V → ℕ) (w : PM V → ℝ),
    (∑ x, c x) = n ∧ w ≠ 0 ∧ M *ᵥ w = a • w ∧ SymRows c w
  have hp : ∃ n, p n := by
    let b := fun x : V => (Fintype.equivFin V x).val
    refine ⟨_,b,v,rfl,hv,hev,fun e he P => ?_⟩
    have he' : e = 1 := Perm.ext fun x => (Fintype.equivFin V).injective (Fin.ext (he x))
    rw [he']
    rfl
  obtain ⟨c,w,hs,hw,hew,hsym⟩ := Nat.find_spec hp
  have hmin (b : V → ℕ) (u : PM V → ℝ) (hu : u ≠ 0) (heu : M *ᵥ u = a • u)
      (hbu : SymRows b u) : ∑ x, c x ≤ ∑ x, b x :=
    hs.trans_le (Nat.find_min' hp ⟨b,u,rfl,hu,heu,hbu⟩)
  refine ⟨c,w,hw,hew,⟨hsym,?_⟩,sorted_rows (fun b => hmin b w hw hew) hsym⟩
  intro y i hi P
  let b := Function.update c y i
  let u := ∑ z ∈ insert y (row c i), fun R => w (flip y z R)
  have heu : M *ᵥ u = a • u := by
    unfold u
    rw [Matrix.mulVec_sum,Finset.smul_sum]
    refine sum_congr rfl fun z _ => ?_
    unfold flip
    rw [hM.act,hew]
    rfl
  have hu : u = 0 := by
    by_contra hne
    have hlt : ∑ x, b x < ∑ x, c x := by
      apply sum_lt_sum
      · intro x _
        by_cases hx : x = y
        · simpa [b,hx] using hi.le
        · simp [b,hx]
      · exact ⟨y,mem_univ _,by simpa [b] using hi⟩
    exact hlt.not_ge (hmin b u hne heu (higher_sum hsym))
  have hv := congrFun hu P
  simp only [u,Finset.sum_apply,sum_insert (show y ∉ row c i by simp [hi.ne']),flip_self,Pi.add_apply,Pi.zero_apply] at hv
  linarith

theorem Highest.act (h : Highest c v) (hM : Equivariant M) : Highest c (M *ᵥ v) := by
  constructor
  · intro e he P
    have hh := hM.act e v
    rw [show (fun R => v (relab e R)) = v from funext (h.sym e he)] at hh
    exact (congrFun hh P).symm
  · intro y i hi P
    have hsum : (∑ z ∈ row c i, fun R => v (flip y z R)) = -v := by
      funext R; rw [Finset.sum_apply]; exact h.vanish y i hi R
    have hh := congrArg (fun u => M *ᵥ u) hsum
    simp only [Matrix.mulVec_sum,flip,hM.act,Matrix.mulVec_neg] at hh
    simpa only [Finset.sum_apply,Pi.neg_apply,flip] using congrFun hh P

theorem Highest.sub_mul (h : Highest c v) {w : PM V → ℝ} (hw : Highest c w) (b : ℝ) :
    Highest c (fun P => v P - b*w P) := by
  constructor
  · intro e he P
    dsimp only
    rw [h.sym e he,hw.sym e he]
  · intro y i hi P
    rw [sum_sub_distrib, ← mul_sum, h.vanish _ _ hi, hw.vanish _ _ hi]
    ring

end Highest

/-! ## Detecting the vector on matchings internal to the colour classes -/

section Internal
open Finset Equiv
open scoped Classical Matrix

variable {V : Type} [DecidableEq V] {c : V → ℕ} {v : PM V → ℝ}

def Inside (c : V → ℕ) (P : PM V) := ∀ x, c (P x) = c x

theorem flip_pm (P : PM V) (x z : V) : flip (P x) (P z) P = flip x z P := by
  apply pm_ext
  intro a
  simp only [flip_apply,swap_apply_def]
  grind [pm_inv,pm_ne]

theorem SymRows.flip_eq (hv : SymRows c v) {x z : V} (hx : c x = c z) (P : PM V) :
    v (flip x z P) = v P :=
  hv (swap x z) (apply_swap_eq_self hx) P

theorem Inside.flip {P : PM V} (hp : Inside c P) {x z : V} (h : c x = c z) :
    Inside c (SM.flip x z P) := by
  intro a
  rw [flip_apply,apply_swap_eq_self h,hp,apply_swap_eq_self h]

variable [Fintype V]

/-- Maximizing the number of internal vertices rules out a cross edge. -/
theorem Highest.internal (h : Highest c v) (hv : v ≠ 0) :
    ∃ P, v P ≠ 0 ∧ Inside c P := by
  let s := univ.filter fun P => v P ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨P,hp⟩ := Function.ne_iff.mp hv
    exact ⟨P,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  let good := fun P : PM V => univ.filter fun a => c (P a) = c a
  obtain ⟨P,hp,hmax⟩ := exists_max_image s (fun P => (good P).card) hs
  have hn := (mem_filter.mp hp).2
  have noCross (x : V) (hx : c x < c (P x)) : False := by
    have he : ∀ z ∈ row c (c x), v (flip (P x) z P) =
        if z = x ∨ c (P z) = c x then v P else 0 := by
      intro z hz
      have hcz := in_row.mp hz
      split
      · rename_i ht
        rcases ht with rfl|ht
        · rw [flip,swap_comm,← flip,flip_edge]
        · rw [show flip (P x) z P = flip x (P z) P by rw [← flip_pm P x (P z),pm_inv]]
          exact h.sym.flip_eq ht.symm P
      · rename_i ht
        push Not at ht
        let R := flip (P x) z P
        have hsub : good P ⊆ good R := by
          intro a ha
          have hh := (mem_filter.mp ha).2
          have hay : a ≠ P x := by intro h'; rw [h',pm_inv] at hh; exact hx.ne hh
          have haz : a ≠ z := by intro h'; rw [h'] at hh; exact ht.2 (hh.trans hcz)
          have hpa : P a ≠ P x := by
            intro h'
            rw [P.inv.injective h'] at hh
            exact hx.ne' hh
          have hpz : P a ≠ z := by
            intro h'
            apply ht.2
            rw [← h',pm_inv]
            exact hh.symm.trans ((congrArg c h').trans hcz)
          refine mem_filter.mpr ⟨mem_univ _,?_⟩
          unfold R
          rw [flip_apply,swap_apply_of_ne_of_ne hay haz,swap_apply_of_ne_of_ne hpa hpz,hh]
        have hnew : x ∈ good R := by
          refine mem_filter.mpr ⟨mem_univ _,?_⟩
          unfold R
          rw [flip_apply,swap_apply_of_ne_of_ne (P.ne x).symm ht.1.symm,swap_apply_left,hcz]
        have hlt := (ssubset_iff_of_subset hsub).mpr
          ⟨x,hnew,fun h' => hx.ne' (mem_filter.mp h').2⟩
        by_contra hr
        exact (card_lt_card hlt).not_ge (hmax R (mem_filter.mpr ⟨mem_univ _,hr⟩))
    have hh := h.vanish (P x) (c x) hx P
    rw [sum_congr rfl he,← sum_filter,sum_const,nsmul_eq_mul] at hh
    have heq : (((row c (c x)).filter (fun z => z = x ∨ c (P z) = c x)).card + (1 : ℝ)) * v P = 0 := by
      linarith
    exact (mul_ne_zero (by positivity) hn) heq
  refine ⟨P,hn,fun x => le_antisymm (le_of_not_gt (noCross x)) (le_of_not_gt ?_)⟩
  intro he
  exact noCross (P x) (by simpa using he)

theorem Highest.determined (h : Highest c v) {P : PM V} (hp : Inside c P)
    (hz : v P = 0) : v = 0 := by
  by_contra hv
  obtain ⟨Q,hq,hc⟩ := h.internal hv
  let s := univ.filter fun R => v R ≠ 0 ∧ Inside c R
  have hs : s.Nonempty := ⟨Q,mem_filter.mpr ⟨mem_univ _,hq,hc⟩⟩
  let good := fun R : PM V => univ.filter fun a => R a = P a
  obtain ⟨R,hr,hmax⟩ := exists_max_image s (fun R => (good R).card) hs
  obtain ⟨hn,hi⟩ := (mem_filter.mp hr).2
  have hx : ∃ x, R x ≠ P x := by
    by_contra! h'
    exact hn ((pm_ext h').symm ▸ hz)
  obtain ⟨x,hx⟩ := hx
  let T := flip (R x) (P x) R
  have hcol := (hi x).trans (hp x).symm
  have ht : T ∈ s := mem_filter.mpr ⟨mem_univ _,
    by unfold T; rwa [h.sym.flip_eq hcol], hi.flip hcol⟩
  have sub : good R ⊆ good T := by
    intro a ha
    have he := (mem_filter.mp ha).2
    have hay : a ≠ R x := by
      intro h'
      rw [h',pm_inv] at he
      apply hx
      simpa using (congrArg P he).symm
    have haz : a ≠ P x := by
      intro h'
      rw [h',pm_inv] at he
      apply hx
      simpa using (congrArg R he).symm
    have hy : R a ≠ R x := fun h' => hx ((R.inv.injective h') ▸ he)
    have hz' : R a ≠ P x := fun h' => hx ((P.inv.injective (he.symm.trans h')) ▸ he)
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    unfold T
    rw [flip_apply,swap_apply_of_ne_of_ne hay haz,swap_apply_of_ne_of_ne hy hz',he]
  have hm : x ∈ good T := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    unfold T
    rw [flip_apply,swap_apply_of_ne_of_ne (R.ne x).symm (P.ne x).symm,swap_apply_left]
  exact (hmax T ht).not_gt (card_lt_card ((ssubset_iff_of_subset sub).mpr
    ⟨x,hm,fun h' => hx (mem_filter.mp h').2⟩))

/-- The value at one internal matching suffices to prove a scalar action. -/
theorem Highest.scalar (h : Highest c v) {P : PM V} (hp : Inside c P)
    {M : Matrix (PM V) (PM V) ℝ} (hm : Equivariant M)
    {b : ℝ} (hb : (M *ᵥ v) P = b*v P) : M *ᵥ v = b • v := by
  have he := ((h.act hm).sub_mul h b).determined hp (sub_eq_zero.mpr hb)
  exact sub_eq_zero.mp (show M *ᵥ v - b • v = 0 from he)

end Internal

/-! ## The product formula for the component matrix -/

section Content
open Finset Equiv
open scoped Classical Matrix

/-- The content polynomial of the first n rows. -/
def content (l : ℕ → ℕ) (n : ℕ) (d : ℝ) :=
  ∏ i ∈ range n, rise (l i) (d-i)

theorem content_succ (l : ℕ → ℕ) (n : ℕ) (d : ℝ) :
    content l (n+1) d = content l n d * rise (l n) (d-n) := prod_range_succ _ _

variable {V : Type} [Fintype V] [DecidableEq V]
variable {c : V → ℕ} {P : PM V} {v : PM V → ℝ}

theorem diag_parts (P : PM V) (A : Finset V) (ha : Closed P A) :
    (missed P P A).card + A.card/2 = (parts P P).card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simp
    have hh : Ends P P A x (P x) := by
      refine ⟨ha _ hx,P.ne x,fun T ht => (ht.1.iff _).symm,
        {x,P x},⟨closed_pair P x,fun z h _ => closed_pair P x z h⟩,by simp,?_⟩
      intro z hz _; simpa using hz
    have he := hh.count hx (R := P) (mem_fill.mpr fun _ _ => rfl) rfl
    have hy := mem_erase.mpr ⟨P.ne x,ha x hx⟩
    have hh' := ih ((A.erase x).erase (P x))
      (Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hx)) (ha.erasePair rfl)
    rw [he,if_pos rfl,card_erase_of_mem hy,card_erase_of_mem hx] at hh'
    have h2 := card_pos.mpr ⟨_,hy⟩
    rw [card_erase_of_mem hx] at h2
    omega

theorem gram_diag (d : ℝ) (P : PM V) : gram d P P = d^(Fintype.card V/2) := by
  have h := diag_parts P univ (closed_univ P)
  rw [gram_apply, ← h]; simp

def beforeRow (c : V → ℕ) (i : ℕ) := univ.filter fun x => c x < i

def shape (c : V → ℕ) (i : ℕ) := (row c i).card / 2

omit [DecidableEq V] in
@[simp] theorem in_before {i : ℕ} {x : V} : x ∈ beforeRow c i ↔ c x < i := by
  simp [beforeRow]

omit [DecidableEq V] in
theorem Inside.row_closed (hp : Inside c P) (i : ℕ) : Closed P (row c i) := by
  intro x; simp only [in_row,hp x,imp_self]

omit [DecidableEq V] in
theorem Inside.before_closed (hp : Inside c P) (i : ℕ) : Closed P (beforeRow c i) := by
  intro x; simp only [in_before,hp x,imp_self]

theorem before_succ (c : V → ℕ) (i : ℕ) : beforeRow c (i+1) = beforeRow c i ∪ row c i := by
  ext x; simp only [in_before,in_row,mem_union]; omega

omit [DecidableEq V] in
theorem before_disjoint (c : V → ℕ) (i : ℕ) : Disjoint (beforeRow c i) (row c i) :=
  disjoint_left.mpr fun _ h1 h2 => (in_before.mp h1).ne (in_row.mp h2)

theorem Inside.card_row (hp : Inside c P) (i : ℕ) : (row c i).card = 2*shape c i := by
  obtain ⟨n,hn⟩ := (hp.row_closed i).even
  unfold shape
  omega

theorem Inside.card_before (hp : Inside c P) (i : ℕ) :
    (beforeRow c i).card = 2*∑ j ∈ range i, shape c j := by
  induction i with
  | zero => simp [beforeRow]
  | succ i ih =>
    rw [before_succ,card_union_of_disjoint (before_disjoint _ _),ih,hp.card_row,sum_range_succ]; ring

omit [DecidableEq V] in
theorem before_all {n : ℕ} (hn : ∀ x, c x < n) : beforeRow c n = univ :=
  eq_univ_of_forall fun x => in_before.mpr (hn x)

theorem Highest.before_sum (h : Highest c v) {i : ℕ} {y : V} (hy : c y = i) (Q : PM V) :
    ∑ z ∈ beforeRow c i, v (flip y z Q) = -(i : ℝ) * v Q := by
  rw [← sum_fiberwise_of_maps_to (g := c) (t := range i)
    (fun z hz => mem_range.mpr (in_before.mp hz))]
  have he (j : ℕ) (hj : j ∈ range i) :
      ∑ z ∈ beforeRow c i with c z = j, v (flip y z Q) = -v Q := by
    rw [show (beforeRow c i).filter (fun z => c z = j) = row c j by
      ext z; simp only [mem_filter,in_before,in_row]; have := mem_range.mp hj; omega]
    exact h.vanish y j (by rw [hy]; exact mem_range.mp hj) Q
  rw [sum_congr rfl he,sum_const,card_range,nsmul_eq_mul]
  ring

/-- Expose one more pair. Each earlier row contributes minus one by the vanishing identity. -/
theorem Highest.row_step (h : Highest c v) (hp : Inside c P) (i : ℕ)
    {B : Finset V} (hs : B ⊆ row c i) (hb : Closed P B)
    {x : V} (hx : x ∈ B) (d : ℝ) :
    d * (∑ Q ∈ fill P (beforeRow c i ∪ B), gram d P Q * v Q) =
      (d-i+(((B.erase x).erase (P x)).card : ℝ)) *
      ∑ Q ∈ fill P (beforeRow c i ∪ (B.erase x).erase (P x)), gram d P Q * v Q := by
  have hy := hb x hx
  have hc := in_row.mp (hs hy)
  have hd := Disjoint.mono_right hs (before_disjoint c i)
  have ha : Closed P (beforeRow c i ∪ B) := by
    intro a ha
    exact mem_union.mpr ((mem_union.mp ha).imp (hp.before_closed i a) (hb a))
  have hxa := mem_union_right (beforeRow c i) hx
  let A := beforeRow c i ∪ B
  let T := (B.erase x).erase (P x)
  have he : ((beforeRow c i ∪ B).erase x).erase (P x) = beforeRow c i ∪ T := by
    have h1 := disjoint_right.mp hd hx
    have h2 := disjoint_right.mp hd hy
    ext a
    simp only [mem_erase,mem_union,T]
    grind
  rw [fill_sum ha hxa rfl,he,mul_sum,mul_sum]
  refine sum_congr rfl fun Q hQ => ?_
  have hqx : Q x = P x := mem_fill.mp hQ x (by simp [disjoint_right.mp hd hx])
  have hym : P x ∈ (beforeRow c i ∪ B).erase x := mem_erase.mpr ⟨P.ne x,mem_union_right _ hy⟩
  rw [← sum_erase_add _ _ hym,he,flip_self,mul_add,mul_sum]
  have hf : ∀ z ∈ beforeRow c i ∪ T,
      d * (gram d P (flip (P x) z Q) * v (flip (P x) z Q)) = gram d P Q * v (flip (P x) z Q) := by
    intro z hz
    rw [← he] at hz
    rw [← mul_assoc,gram_flip d P Q rfl hqx
      (ne_of_mem_erase (mem_of_mem_erase hz)) (ne_of_mem_erase hz)]
  have ht : T ⊆ B := (erase_subset _ _).trans (erase_subset _ _)
  have hg : ∀ z ∈ T, v (flip (P x) z Q) = v Q :=
    fun z hz => h.sym.flip_eq (hc.trans (in_row.mp (hs (ht hz))).symm) Q
  rw [sum_congr rfl hf,← mul_sum,sum_union (Disjoint.mono_right ht hd),h.before_sum hc Q,
    sum_congr rfl hg,sum_const,nsmul_eq_mul]
  unfold T
  ring

theorem Highest.row_sum (h : Highest c v) (hp : Inside c P) (i : ℕ)
    {B : Finset V} (hs : B ⊆ row c i) (hb : Closed P B) (d : ℝ) :
    d^(B.card/2) * (∑ Q ∈ fill P (beforeRow c i ∪ B), gram d P Q * v Q) =
    rise (B.card/2) (d-i) * ∑ Q ∈ fill P (beforeRow c i), gram d P Q * v Q := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simp
    let T := (B.erase x).erase (P x)
    have hy := mem_erase.mpr ⟨P.ne x,hb x hx⟩
    have ht : T ⊂ B := Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hx)
    have hi := ih T ht (ht.1.trans hs) (hb.erasePair rfl)
    have hc : B.card = T.card + 2 := by
      have h2 := card_pos.mpr ⟨_,hy⟩
      rw [card_erase_of_mem hx] at h2
      unfold T; rw [card_erase_of_mem hy,card_erase_of_mem hx]; omega
    have he : (T.card : ℝ) = 2*((T.card/2:ℕ):ℝ) := by
      obtain ⟨n,hn⟩ := hb.even
      exact_mod_cast (show T.card = 2*(T.card/2) by omega)
    rw [show B.card/2=T.card/2+1 by omega,pow_succ,mul_assoc,h.row_step hp i hs hb hx d,
      rise_succ]
    change d^(T.card/2) * ((d-i+(T.card:ℝ)) * _) = _
    rw [mul_left_comm (d^_) (d-i+_) _,hi]
    rw [he]
    ring

theorem Highest.gram_rows (h : Highest c v) (hp : Inside c P) (n : ℕ) (d : ℝ) :
    d^(∑ j ∈ range n, shape c j) * (∑ Q ∈ fill P (beforeRow c n), gram d P Q * v Q) =
      content (shape c) n d * (gram d P P * v P) := by
  induction n with
  | zero => simp [beforeRow,content]
  | succ i ih =>
    unfold shape at *
    rw [sum_range_succ,pow_add,mul_assoc,before_succ,h.row_sum hp i Subset.rfl (hp.row_closed i) d,
      content_succ]
    rw [mul_left_comm _ (rise _ _) _,ih]; ring

theorem Highest.gram_eig (h : Highest c v) (hp : Inside c P) {n : ℕ}
    (hn : ∀ x, c x < n) (d : ℝ) (hd : d ≠ 0) :
    gram d *ᵥ v = content (shape c) n d • v := by
  apply h.scalar hp (gram_ren d)
  have he := h.gram_rows hp n d
  have hc := hp.card_before n
  rw [before_all hn,card_univ] at hc
  rw [before_all hn, fill_univ,gram_diag,show Fintype.card V/2 = ∑ j ∈ range n, shape c j by omega,
    mul_left_comm (content _ _ _)] at he
  exact mul_left_cancel₀ (pow_ne_zero _ hd) he

end Content

end SM

end

/- inlined SetwiseMatchings.Modes -/
/-!
# Scalar identity and specialization at one

Section 5 of ELEMENTARY.md. For a nonintegral parameter the shift identity
gives a quotient of content products. Continuity permits cancellation before
evaluation, even at repeated zeros. The one-row case telescopes separately.
-/

noncomputable section

namespace SM

/-! ## The action of the kernel on a vector with the two symmetries -/

section Master
open Finset Equiv
open scoped Classical Matrix

/-- Odd and even products, with empty products at zero. -/
def od (n : ℕ) := rise n 1
def ev (n : ℕ) := rise n 2

@[simp] theorem od_zero : od 0 = 1 := rise_zero _
@[simp] theorem ev_zero : ev 0 = 1 := rise_zero _

theorem od_succ (n : ℕ) : od (n+1) = od n * (2*n+1) := by
  unfold od; rw [rise_succ]; ring

theorem ev_succ (n : ℕ) : ev (n+1) = ev n * (2*(n+1:ℝ)) := by
  unfold ev; rw [rise_succ]; ring

theorem od_pos (n : ℕ) : 0 < od n := by unfold od rise; exact prod_pos fun _ _ => by positivity
theorem ev_pos (n : ℕ) : 0 < ev n := by unfold ev rise; exact prod_pos fun _ _ => by positivity

theorem fall_one (m : ℕ) : fall m 1 = od m := by unfold fall od; norm_num

/-- A continuous extension of the master formula, normalized by the odd product.
The defining equation is required only off the integer singularities. -/
def Mode (p : ℝ → ℝ) (m : ℕ) (e : ℝ) :=
  ∃ f : ℝ → ℝ, Continuous f ∧ f 1 = od m * e ∧
    ∀ d, Regular d → (d-1) * p (d-2*m) * f d =
      fall m d * p d * p (d-2*m-1)

theorem Regular.content_ne {d : ℝ} (hd : Regular d) (l : ℕ → ℕ) (n : ℕ) :
    content l n d ≠ 0 := prod_ne_zero_iff.mpr fun i _ => (hd.sub i).rise_ne _

theorem Regular.ne {d : ℝ} (hd : Regular d) : d ≠ 0 := by simpa using hd 0 0

variable {V : Type} [Fintype V] [DecidableEq V]
variable {c : V → ℕ} {P : PM V} {v : PM V → ℝ} {n : ℕ}

theorem Highest.kernel_eq (h : Highest c v) (hp : Inside c P) (hn : ∀ x, c x < n)
    {m : ℕ} (hm : 2*m < Fintype.card V) {d : ℝ} (hd : Regular d) :
    ((d-1)*content (shape c) n (d-2*m)) • (kernel m d *ᵥ v) =
      (fall m d * content (shape c) n d * content (shape c) n (d-2*m-1)) • v := by
  have he := congrArg (fun M : Matrix (PM V) (PM V) ℝ => M *ᵥ v) (phi_shift (hd.down m))
  rw [← Matrix.mulVec_mulVec,h.gram_eig hp hn _ (hd.down m).ne, Matrix.mulVec_smul,
    h.gram_eig hp hn _ (hd.down m).one] at he
  have ha := congrArg (fun M : Matrix (PM V) (PM V) ℝ => M *ᵥ v) (kernel_prod hm hd)
  rw [Matrix.smul_mulVec, Matrix.smul_mulVec,← Matrix.mulVec_mulVec] at ha
  rw [mul_comm (d-1),mul_smul,ha,smul_comm _ (fall m d), ← Matrix.mulVec_smul,he,
    Matrix.mulVec_smul,h.gram_eig hp hn _ hd.ne]
  rw [← mul_smul, ← mul_smul]
  congr 1; ring

/-- The kernel acts by odd product times a scalar satisfying the continuous identity. -/
theorem Highest.master (h : Highest c v) (hp : Inside c P) (hv : v P ≠ 0)
    (hn : ∀ x, c x < n) :
    ∃ e : ℕ → ℝ, (∀ m, kernel m 1 *ᵥ v = (od m * e m) • v) ∧
      ∀ m, 2*m < Fintype.card V → Mode (content (shape c) n) m (e m) := by
  let f := fun (m : ℕ) (d : ℝ) => (kernel m d *ᵥ v) P / v P
  have he (m : ℕ) : f m 1 = od m * (f m 1 / od m) := by
    have ho := (od_pos m).ne'
    field_simp
  refine ⟨fun m => f m 1 / od m, ?_, ?_⟩
  · intro m
    rw [← he]
    apply h.scalar hp (kernel_ren _ _)
    exact (div_mul_cancel₀ _ hv).symm
  · intro m hm
    refine ⟨f m,?_,he m,?_⟩
    · change Continuous fun d => (∑ Q, kernel m d P Q * v Q) / v P
      exact (continuous_finsetSum _ fun Q _ => (kernel_cont m P Q).mul continuous_const).div_const _
    · intro d hd
      have hh := congrFun (h.kernel_eq hp hn hm hd) P
      simp only [Pi.smul_apply,smul_eq_mul] at hh
      unfold f
      rw [← mul_div_assoc,hh,mul_div_cancel_right₀ _ hv]

end Master

/-! ## Cancellation between successive rows -/

open Finset
open scoped Classical

theorem rise_add (a b : ℕ) (x : ℝ) :
    rise (a+b) x = rise a x * rise b (x+2*a) := by
  unfold rise
  rw [prod_range_add]
  congr 1
  exact prod_congr rfl fun i _ => by push_cast; ring

theorem rise_cut {a b : ℕ} (hab : b ≤ a) (x : ℝ) :
    rise a x = rise b x * rise (a-b) (x+2*b) := by
  rw [← rise_add,Nat.add_sub_of_le hab]

theorem rise_odd_ne (a m : ℕ) : rise a (1-2*m) ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun i _ hi => ?_
  by_cases h : i < m
  · have hh : (i:ℝ)+1 ≤ m := by exact_mod_cast h
    linarith
  · have hh : (m:ℝ) ≤ i := by exact_mod_cast le_of_not_gt h
    linarith

theorem rise_hit {m a : ℕ} (h : m < a) : rise a (-(2*m)) = 0 := by
  unfold rise
  exact prod_eq_zero (mem_range.mpr h) (neg_add_cancel _)

theorem rise_reflect (a : ℕ) (x : ℝ) :
    rise a (-(x+2*a-2)) = (-1:ℝ)^a * rise a x := by
  unfold rise
  rw [← prod_range_reflect]
  rw [show (-1:ℝ)^a = ∏ _i ∈ range a, (-1 : ℝ) by simp, ← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  have hh := mem_range.mp hi
  rw [Nat.cast_sub (show i ≤ a-1 by omega),Nat.cast_sub (show 1 ≤ a by omega)]
  push_cast
  ring

theorem regular_ext {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ d : ℝ, Regular d → f d = g d) : f 1 = g 1 := by
  have he' : Set.EqOn f g (Set.Ioo 1 2) := fun x hx => he x (regular_between hx.1 hx.2)
  exact he'.closure hf hg (by rw [closure_Ioo (by norm_num : (1:ℝ) ≠ 2)]; simp)

/-- Cancel on the regular set before specializing. The denominator of the
result, unlike that of the original quotient, must be nonzero at one. -/
theorem Mode.eval {p : ℝ → ℝ} {m : ℕ} {e : ℝ} (he : Mode p m e)
    (hp : ∀ d, Regular d → p d ≠ 0) (N D : ℝ → ℝ)
    (hN : Continuous N) (hD : Continuous D) (hd : D 1 ≠ 0)
    (hc : ∀ d : ℝ, Regular d →
      D d * p d * p (d-2*m-1) = (d-1) * p (d-2*m) * N d) :
    e = N 1 / D 1 := by
  obtain ⟨f,hf,h1,hf'⟩ := he
  have h : D 1 * f 1 = fall m 1 * N 1 := by
    refine regular_ext (f := fun d => D d * f d) (g := fun d => fall m d * N d)
      (hD.mul hf) ?_ ?_
    · unfold fall rise; fun_prop
    intro d hr
    apply mul_left_cancel₀ (mul_ne_zero hr.one (hp _ (hr.down m)))
    linear_combination D d * hf' d hr + fall m d * hc d hr
  rw [h1,fall_one] at h
  apply (eq_div_iff hd).mpr
  apply mul_left_cancel₀ (od_pos m).ne'
  linear_combination h

/-- After cancellation with the row below, the factors start at its length. -/
def strip (l : ℕ → ℕ) (n : ℕ) (x : ℝ) :=
  ∏ i ∈ range n, rise (l i-l (i+1)) (x-1-i+2*l (i+1))

theorem strip_id (l : ℕ → ℕ) (hl : Antitone l) (n : ℕ) (x : ℝ) :
    rise (l 0) x * content l n (x-1) =
      content l n x * rise (l n) (x-n) * strip l n x := by
  induction n with
  | zero => simp [content,strip]
  | succ n ih =>
    have he := rise_cut (hl (Nat.le_succ n)) (x-1-n)
    have ht : strip l (n+1) x = strip l n x * rise (l n-l (n+1)) (x-1-n+2*l (n+1)) :=
      prod_range_succ _ _
    rw [content_succ,content_succ,ht,← mul_assoc,ih,he,Nat.cast_succ,
      show x-((n:ℝ)+1) = x-1-n by ring]
    ring

def reduced (l : ℕ → ℕ) (n : ℕ) (x : ℝ) :=
  ∏ i ∈ range n,
    if i = 1 then rise (l 1 - 1) (x+1) else rise (l i) (x-i)

theorem reduced_id (l : ℕ → ℕ) {n : ℕ} (hn : 2 ≤ n) (hl : 1 ≤ l 1) (x : ℝ) :
    content l n x = (x-1) * reduced l n x := by
  induction n,hn using Nat.le_induction with
  | base =>
    simp [content,reduced,prod_range_succ]
    rw [show rise (l 1) (x-1) = rise (l 1-1) (x+1) * (x-1) by
      have h := rise_succ_left (l 1-1) (x-1)
      rwa [Nat.sub_add_cancel hl,show x-1+2 = x+1 by ring] at h]
    ring
  | succ n hn ih =>
    rw [content_succ,ih]
    unfold reduced
    rw [prod_range_succ,if_neg (show n ≠ 1 by omega),mul_assoc]

theorem Mode.nonrow {l : ℕ → ℕ} {n m : ℕ} {e : ℝ}
    (he : Mode (content l n) m e) (hl : Antitone l)
    (hn : 2 ≤ n) (hend : l n = 0) (hb : 1 ≤ l 1) :
    e = reduced l n 1 * strip l n (1-2*m) / rise (l 0) (1-2*m) := by
  refine he.eval (fun _ hd => hd.content_ne _ _)
    (fun d => reduced l n d * strip l n (d-2*m)) (fun d => rise (l 0) (d-2*m))
    ?_ ?_ (rise_odd_ne _ _) ?_
  · unfold reduced strip rise
    apply Continuous.mul
    · refine continuous_finsetProd _ fun i _ => ?_
      by_cases h : i = 1 <;> simp only [h, ↓reduceIte] <;> fun_prop
    · fun_prop
  · unfold rise; fun_prop
  · intro d _
    have h := strip_id l hl n (d-2*m)
    rw [hend,rise_zero,mul_one] at h
    rw [reduced_id l hn hb d]
    linear_combination ((d-1)*reduced l n d) * h

/-- Two zeros survive in the first content product when row four has length at least two. -/
theorem Mode.thick {l : ℕ → ℕ} {n m : ℕ} {e : ℝ}
    (he : Mode (content l n) m e) (hl : Antitone l) (hend : l n = 0) (hh : 2 ≤ l 3) :
    e = 0 := by
  have hn : 3 < n := by
    by_contra! h
    have := hl h
    omega
  rw [he.nonrow hl (by omega) hend (by have := hl (by decide : 1 ≤ 3); omega)]
  have hz : reduced l n 1 = 0 := by
    apply prod_eq_zero (mem_range.mpr hn)
    rw [if_neg (by decide : 3 ≠ 1)]
    convert rise_hit (show 1 < l 3 from hh) using 2
    norm_num
  rw [hz,zero_mul,zero_div]

/-! ## Weights, matching counts and the one-row sum -/

def fac (n : ℕ) : ℝ := n.factorial

theorem fac_pos (n : ℕ) : 0 < fac n := by unfold fac; exact_mod_cast Nat.factorial_pos n

@[simp] theorem fac_zero : fac 0 = 1 := by simp [fac]
@[simp] theorem fac_one : fac 1 = 1 := by simp [fac]
@[simp] theorem ev_ne (n : ℕ) : ev n ≠ 0 := (ev_pos n).ne'
@[simp] theorem od_ne (n : ℕ) : od n ≠ 0 := (od_pos n).ne'
@[simp] theorem fac_ne (n : ℕ) : fac n ≠ 0 := (fac_pos n).ne'

theorem fac_succ (n : ℕ) : fac (n+1) = fac n * (n+1:ℝ) := by
  simp [fac,Nat.factorial_succ,mul_comm]

theorem ev_eq (n : ℕ) : ev n = 2^n * fac n := by
  induction n with
  | zero => simp
  | succ n ih => rw [ev_succ,fac_succ,pow_succ,ih]; ring

theorem fac_double (n : ℕ) : fac (2*n) = od n * ev n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,fac_succ,fac_succ,ih,od_succ,ev_succ]
    push_cast; ring

theorem df_step (n : ℕ) :
    Nat.doubleFactorial (2*(n+1)-1) = (2*n+1)*Nat.doubleFactorial (2*n-1) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [show 2*(n+1+1)-1 = (2*(n+1)-1)+2 by omega,Nat.doubleFactorial_add_two,
        show (2*(n+1)-1)+2 = 2*(n+1)+1 by omega]

theorem od_eq (n : ℕ) : od n = (Nat.doubleFactorial (2*n-1) : ℝ) := by
  induction n with
  | zero => rw [od_zero]; change _ = ((1:ℕ) : ℝ); norm_num
  | succ n ih => rw [od_succ,df_step,ih]; push_cast; ring

theorem od_add (n r : ℕ) : od (n+r) = od n * rise r (1+2*n) := rise_add _ _ _

theorem ev_add (n r : ℕ) : ev (n+r) = ev n * rise r (2+2*n) := rise_add _ _ _

theorem rise_neg_od (n : ℕ) : rise n (1-2*n) = (-1:ℝ)^n * od n := by
  rw [show 1-2*(n:ℝ) = -(1+2*n-2) by ring,rise_reflect]; rfl

theorem rise_neg_ev (n : ℕ) : rise n (-(2*n)) = (-1:ℝ)^n * ev n := by
  rw [show -(2*(n:ℝ)) = -(2+2*n-2) by ring,rise_reflect]; rfl

/-- This weight multiplies the scalar of kernel m 1 divided by od m. -/
def mass (k m : ℕ) : ℝ :=
  2*((k:ℝ)-2*m-1) / ((2*m+1) * ev m * ev (k-1-m))

theorem mass_pos {k m : ℕ} (hm : 2*m+1 < k) : 0 < mass k m := by
  have hh : 2*(m:ℝ)+1 < k := by exact_mod_cast hm
  have hn : 0 < (k:ℝ)-2*m-1 := by linarith
  unfold mass
  have := ev_pos m
  have := ev_pos (k-1-m)
  positivity

theorem Mode.single {k m : ℕ} {e : ℝ} (he : Mode (rise k) m e) (hm : m < k) :
    e = od k * ev m * ev (k-1-m) / (od m * od (k-m)) := by
  let q := k-1-m
  have hk : k = m+(q+1) := by unfold q; omega
  let N := fun d : ℝ => rise k d * rise m (d-2*m-1) * rise q (d+1)
  let D := fun d : ℝ => rise k (d-2*m)
  have hm' := rise_odd_ne k m
  have he' : e = N 1 / D 1 := by
    refine he.eval (fun _ hd => hd.rise_ne k) N D ?_ ?_ hm' ?_
    · unfold N rise; fun_prop
    · unfold D rise; fun_prop
    intro d _
    have hq : rise k (d-2*m-1) = rise m (d-2*m-1) * (rise q (d+1) * (d-1)) := by
      rw [hk,rise_add,show d-2*(m:ℝ)-1+2*m=d-1 by ring,rise_succ_left,show d-1+2=d+1 by ring]
    unfold D N
    rw [hq]; ring
  have hd : D 1 = (-1:ℝ)^m * od m * od (k-m) := by
    unfold D
    rw [rise_cut hm.le,rise_neg_od,show 1-2*(m:ℝ)+2*m=1 by ring]; rfl
  have hn : N 1 = od k * ((-1:ℝ)^m * ev m) * ev q := by
    unfold N
    rw [show 1-2*(m:ℝ)-1=-(2*m) by ring, rise_neg_ev,show (1:ℝ)+1=2 by norm_num]; rfl
  rw [he',hn,hd]
  unfold q
  field_simp

def bound (k t : ℕ) := od t * od (k-t)

theorem bound_pos (k t : ℕ) : 0 < bound k t := mul_pos (od_pos _) (od_pos _)

theorem Mode.single_diff {k m : ℕ} {e : ℝ} (he : Mode (rise k) m e) (hm : m < k) :
    mass k m * e = od k / bound k (m+1) - od k / bound k m := by
  rw [he.single hm]
  unfold bound mass
  rw [od_succ,show k-(m+1)=k-1-m by omega,
    show od (k-m) = od (k-1-m)*(2*((k-1-m:ℕ):ℝ)+1) by
      rw [← od_succ,show k-1-m+1=k-m by omega]]
  rw [Nat.cast_sub (by omega : m ≤ k-1),Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
  have hh : 0 < 2*((k:ℝ)-1-m)+1 := by
    have hl : (m:ℝ)+1 ≤ k := by exact_mod_cast hm
    linarith
  field_simp
  ring

theorem single_sum {k t : ℕ} (ht : t ≤ k) (e : ℕ → ℝ)
    (he : ∀ m < t, Mode (rise k) m (e m)) :
    ∑ m ∈ range t, mass k m * e m = od k / bound k t - 1 := by
  rw [sum_congr rfl (fun m hm => (he m (mem_range.mp hm)).single_diff
    ((mem_range.mp hm).trans_le ht)),sum_range_sub (fun m => od k / bound k m)]
  simp [bound]

end SM

end

/- inlined SetwiseMatchings.Rows -/
/-!
# Row formulas and the two-row certificate

Sections 6 and 7 of ELEMENTARY.md. Besides a single row and diagrams
giving zero, only two rows or three rows with a leg of singletons remain.
Their nonzero terms occupy at most two intervals with opposite signs.
-/

noncomputable section

namespace SM

/-! ## Cancel the rows of the content quotient -/

open Finset
open scoped Classical

/-- Common factor for the two longest rows. Its sign reverses at the far end
of the interval where it vanishes. -/
def amplitude (a b m : ℕ) : ℝ :=
  od a * ev (b-1) * rise (a-b) (2*b-2*m) / rise (a-b+1) (2*b-1-2*m)

/-- Here u is the length of the third row minus one, and d counts the
one-box rows below it. -/
def legMode (a b u d m : ℕ) : ℝ :=
  (-1:ℝ)^d * amplitude a b m * od u * fac (d+1) * (2*m+d+2) *
    rise u (-(2*m)) / rise u (1-2*m)

theorem split_first {a b : ℕ} (hab : b ≤ a) (hb : 1 ≤ b) (m : ℕ) :
    rise a (1-2*m) = rise (b-1) (1-2*m) * rise (a-b+1) (2*b-1-2*m) := by
  rw [rise_cut (show b-1 ≤ a by omega),show a-(b-1)=a-b+1 by omega,
    Nat.cast_sub hb,Nat.cast_one]
  congr 2; ring

theorem reduced_two (l : ℕ → ℕ) :
    reduced l 2 1 = od (l 0) * ev (l 1-1) := by
  norm_num [reduced,prod_range_succ,od,ev]

theorem strip_two (l : ℕ → ℕ) (m : ℕ) :
    strip l 2 (1-2*m) =
      rise (l 0-l 1) (2*l 1-2*m) * rise (l 1-l 2) (-1-2*m+2*l 2) := by
  simp [strip,prod_range_succ]
  congr 2 <;> ring

theorem Mode.two {l : ℕ → ℕ} {m : ℕ} {e : ℝ} (he : Mode (content l 2) m e)
    (hl : Antitone l) (hend : l 2 = 0) (hb : 1 ≤ l 1) :
    e = -(2*m+1) * amplitude (l 0) (l 1) m := by
  have ha := hl (by decide : 0 ≤ 1)
  have heq : rise (l 1) (-1-2*m) = rise (l 1-1) (1-2*m) * (-(2*m+1)) := by
    have h := rise_succ_left (l 1-1) (-1-2*m)
    rw [Nat.sub_add_cancel hb,show -1-2*(m:ℝ)+2 = 1-2*m by ring] at h
    rw [h]; ring
  rw [he.nonrow hl le_rfl hend hb,reduced_two,strip_two,hend]
  simp only [Nat.sub_zero,Nat.cast_zero,mul_zero,add_zero]
  rw [heq,split_first ha hb m]
  unfold amplitude
  have hn := rise_odd_ne (l 1-1) m
  rw [mul_div_assoc] -- keep the common last denominator
  field_simp

theorem reduced_leg {l : ℕ → ℕ} {u d : ℕ} (hc : l 2 = u+1)
    (ht : ∀ i < d, l (3+i) = 1) :
    reduced l (3+d) 1 =
      od (l 0) * ev (l 1-1) * (-od u) * ((-1:ℝ)^d * fac (d+1)) := by
  induction d with
  | zero =>
    have he : reduced l 3 1 = reduced l 2 1 * rise (l 2) (-1) := by
      unfold reduced
      rw [prod_range_succ]
      norm_num
    rw [Nat.add_zero,he,reduced_two,hc,rise_succ_left]
    norm_num [od]
  | succ d ih =>
    have he : reduced l (3+d+1) 1 = reduced l (3+d) 1 * (-(d:ℝ)-2) := by
      unfold reduced
      rw [prod_range_succ,if_neg (show 3+d ≠ 1 by omega), ht d (by omega),rise_succ,rise_zero]
      push_cast; ring
    rw [← Nat.add_assoc,he,ih (fun i hi => ht i (by omega)),pow_succ,fac_succ (d+1)]
    push_cast; ring

theorem strip_leg {l : ℕ → ℕ} {u d : ℕ} (hc : l 2 = u+1)
    (ht : ∀ i < d, l (3+i) = 1) (hend : l (3+d) = 0) (m : ℕ) :
    strip l (3+d) (1-2*m) =
      rise (l 0-l 1) (2*l 1-2*m) * rise (l 1-(u+1)) (1-2*m+2*u) *
      (rise u (-(2*m)) * (-(2*m+d+2))) := by
  let g := fun i : ℕ => rise (l i-l (i+1)) (1-2*m-1-i+2*l (i+1))
  have he : strip l (3+d) (1-2*m) = strip l 2 (1-2*m) * ∏ i ∈ range (d+1), g (2+i) := by
    unfold strip
    rw [show 3+d=2+(d+1) by omega,prod_range_add]
  rw [he,strip_two,hc,Nat.cast_succ,
    show -1-2*(m:ℝ)+2*(u+1:ℝ) = 1-2*m+2*u by ring]
  congr 1
  cases d with
  | zero =>
    have h0 : l 3 = 0 := hend
    simp only [prod_range_succ,prod_range_zero,one_mul,Nat.cast_zero,add_zero]
    unfold g
    rw [hc,h0,Nat.sub_zero,rise_succ_left]
    push_cast
    rw [show 1-2*(m:ℝ)-1-2+2*0+2 = -(2*m) by ring]
    ring
  | succ d =>
    rw [prod_range_succ,prod_range_succ']
    have hz : (∏ i ∈ range d, g (2+(i+1))) = 1 := by
      apply prod_eq_one
      intro i hi
      have hi' := mem_range.mp hi
      unfold g
      rw [show 2+(i+1) = 3+i by omega, ht i (by omega),
        show 3+i+1=3+(i+1) by omega, ht (i+1) (by omega),Nat.sub_self,rise_zero]
    have h3 : l 3 = 1 := ht 0 (by omega)
    have h0 : g (2+0) = rise u (-(2*m)) := by
      unfold g
      rw [Nat.add_zero,hc,h3, Nat.add_sub_cancel]
      push_cast
      congr 1; ring
    have hf : g (2+(d+1)) = -(2*m+((d+1:ℕ):ℝ)+2) := by
      unfold g
      rw [show 2+(d+1)+1=3+(d+1) by omega,hend,show 2+(d+1) = 3+d by omega,
        ht d (by omega),Nat.sub_zero,rise_succ,rise_zero]
      push_cast; ring
    rw [hz,h0,hf,one_mul]

theorem Mode.leg {l : ℕ → ℕ} {m u d : ℕ} {e : ℝ}
    (he : Mode (content l (3+d)) m e) (hl : Antitone l)
    (hc : l 2 = u+1) (ht : ∀ i < d, l (3+i) = 1) (hend : l (3+d) = 0) :
    e = legMode (l 0) (l 1) u d m := by
  have ha := hl (by decide : 0 ≤ 1)
  have hbc := hl (by decide : 1 ≤ 2)
  have hb : 1 ≤ l 1 := by omega
  have hs : rise (l 1-1) (1-2*m) = rise u (1-2*m) * rise (l 1-(u+1)) (1-2*m+2*u) := by
    rw [rise_cut (show u ≤ l 1-1 by omega),show l 1-1-u=l 1-(u+1) by omega]
  have hn := rise_odd_ne (l 1-1) m
  rw [hs] at hn
  have hnot := (mul_ne_zero_iff.mp hn).2
  rw [he.nonrow hl (by omega) hend hb,reduced_leg hc ht,strip_leg hc ht hend,
    split_first ha hb m,hs]
  unfold legMode amplitude
  have ha' := rise_odd_ne (l 0) m
  rw [split_first ha hb m] at ha'
  have hn' := (mul_ne_zero_iff.mp ha').2
  have hn'' := rise_odd_ne u m
  field_simp

/-! ## Locate zeros and evaluate magnitudes on both intervals -/

def ratio (h n : ℕ) := ev (n+h) * od n / (ev n * od (n+h))

def fraction (h n : ℕ) := ratio h n / (2*((n:ℝ)+h)+1)

def magnitude (a b n : ℕ) := od a * ev (b-1) * fraction (a-b) n

def legFactor (u d m : ℕ) := od u * fac (d+1) * (2*m+d+2) * ratio u (m-u)

theorem ratio_pos (h n : ℕ) : 0 < ratio h n :=
  div_pos (mul_pos (ev_pos _) (od_pos _)) (mul_pos (ev_pos _) (od_pos _))

theorem fraction_pos (h n : ℕ) : 0 < fraction h n := div_pos (ratio_pos _ _) (by positivity)

theorem magnitude_pos (a b n : ℕ) : 0 < magnitude a b n :=
  mul_pos (mul_pos (od_pos _) (ev_pos _)) (fraction_pos _ _)

theorem legFactor_pos (u d m : ℕ) : 0 < legFactor u d m :=
  mul_pos (mul_pos (mul_pos (od_pos _) (fac_pos _)) (by positivity)) (ratio_pos _ _)

@[simp] theorem ratio_zero (n : ℕ) : ratio 0 n = 1 := by simp [ratio]

theorem ratio_rise (h n : ℕ) :
    ratio h n = rise h (2+2*n) / rise h (1+2*n) := by
  unfold ratio
  rw [od_add,ev_add]
  have hn : rise h (1+2*n) ≠ 0 := by unfold rise; exact (prod_pos fun _ _ => by positivity).ne'
  field_simp

theorem fraction_rise (h n : ℕ) :
    fraction h n = rise h (2+2*n) / rise (h+1) (1+2*n) := by
  unfold fraction
  rw [ratio_rise,rise_succ,div_div]
  ring

theorem fraction_fac (h n : ℕ) :
    fraction h n = ev (n+h) * od n / (ev n * od (n+h+1)) := by
  unfold fraction ratio
  rw [od_succ,Nat.cast_add,div_div]
  ring

theorem amplitude_gap {a b m : ℕ} (h1 : b ≤ m) (h2 : m < a) :
    amplitude a b m = 0 := by
  have he : 2*(b:ℝ)-2*m = -(2*((m-b:ℕ):ℝ)) := by rw [Nat.cast_sub h1]; ring
  unfold amplitude
  rw [he,rise_hit (show m-b < a-b by omega),mul_zero,zero_div]

theorem amplitude_low (a : ℕ) {b m : ℕ} (h : m < b) :
    amplitude a b m = magnitude a b (b-1-m) := by
  unfold amplitude magnitude
  rw [fraction_rise,← mul_div_assoc]
  have he : ((b-1-m:ℕ):ℝ) = (b:ℝ)-1-m := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
  rw [he,show 2+2*((b:ℝ)-1-m) = 2*b-2*m by ring,show 1+2*((b:ℝ)-1-m)=2*b-1-2*m by ring]

theorem amplitude_high {a b m : ℕ} (hab : b ≤ a) (h : a ≤ m) :
    amplitude a b m = -magnitude a b (m-a) := by
  let n := m-a
  let r := a-b
  have he : (n:ℝ)+r = (m:ℝ)-b := by
    unfold n r; rw [Nat.cast_sub h,Nat.cast_sub hab]; ring
  have h1 : 2*(b:ℝ)-2*m = -(2+2*n+2*r-2) := by linarith
  have h2 : 2*(b:ℝ)-1-2*m = -(1+2*n+2*((r+1:ℕ):ℝ)-2) := by push_cast; linarith
  change od a * ev (b-1) * rise r _ / rise (r+1) _ = -(od a * ev (b-1) * fraction r n)
  rw [h1,h2,rise_reflect,rise_reflect,fraction_rise,pow_succ]
  have hn : rise (r+1) (1+2*n) ≠ 0 := by unfold rise; exact (prod_pos fun _ _ => by positivity).ne'
  field_simp

theorem negative_ratio {u m : ℕ} (hu : u ≤ m) :
    rise u (-(2*m)) / rise u (1-2*m) = ratio u (m-u) := by
  let n := m-u
  have he : (n:ℝ)+u = m := by exact_mod_cast (Nat.sub_add_cancel hu)
  have h1 : -(2*(m:ℝ)) = -(2+2*n+2*u-2) := by linarith
  have h2 : 1-2*(m:ℝ) = -(1+2*n+2*u-2) := by linarith
  rw [h1,h2,rise_reflect,rise_reflect,ratio_rise,mul_div_mul_left _ _ (by simp)]

theorem leg_gap_left {u m : ℕ} (h : m < u) (a b d : ℕ) :
    legMode a b u d m = 0 := by unfold legMode; rw [rise_hit h,mul_zero,zero_div]

theorem leg_gap_middle {a b m : ℕ} (h1 : b ≤ m) (h2 : m < a) (u d : ℕ) :
    legMode a b u d m = 0 := by simp [legMode,amplitude_gap h1 h2]

theorem leg_low {b u m : ℕ} (hu : u ≤ m) (hb : m < b) (a d : ℕ) :
    legMode a b u d m = (-1:ℝ)^d * (magnitude a b (b-1-m) * legFactor u d m) := by
  unfold legMode legFactor
  rw [amplitude_low a hb,mul_div_assoc,negative_ratio hu]; ring

theorem leg_high {a b u m : ℕ} (hab : b ≤ a) (hu : u ≤ m) (ha : a ≤ m) (d : ℕ) :
    legMode a b u d m = -((-1:ℝ)^d) * (magnitude a b (m-a) * legFactor u d m) := by
  unfold legMode legFactor
  rw [amplitude_high hab ha,mul_div_assoc,negative_ratio hu]; ring

/-! ## Sum the two-row majorant by a finite difference -/

/-- Positive summand for the two-row shape (b+h,b), in reverse order. -/
def term (h b n : ℕ) : ℝ :=
  2*(2*n+h+1) * od (b+h) * ev (b-1) * fraction h n /
    (ev (b-1-n) * ev (b+n+h))

/-- Finite-difference certificate, also defined at both endpoints. -/
def cert (h b n : ℕ) : ℝ :=
  2*n * od (b+h) * ev (b-1) * ratio h n /
    (ev (b-n) * ev (b+n+h))

theorem ratio_succ (h n : ℕ) :
    (2*((n:ℝ)+1))*ratio h (n+1) = 2*(n+h+1:ℝ)*(2*n+1)*fraction h n := by
  rw [fraction_fac]
  unfold ratio
  rw [show n+1+h = n+h+1 by omega,ev_succ (n+h),od_succ n,ev_succ n,Nat.cast_add]
  field_simp

theorem ratio_fraction (h n : ℕ) : ratio h n = (2*(n+h:ℝ)+1)*fraction h n := by
  unfold fraction
  field_simp

theorem ev_prev {b : ℕ} (h : 1 ≤ b) : ev b = ev (b-1) * (2*b) := by
  have he := ev_succ (b-1)
  rw [Nat.sub_add_cancel h,Nat.cast_sub h,Nat.cast_one,sub_add_cancel] at he
  exact he

theorem cert_succ (h b n : ℕ) : cert h b (n+1) =
    2*(n+h+1:ℝ)*(2*n+1) * od (b+h) * ev (b-1) * fraction h n /
      (ev (b-1-n) * (ev (b+n+h) * (2*(b+n+h+1:ℝ)))) := by
  unfold cert
  rw [show b-(n+1)=b-1-n by omega,show b+(n+1)+h=b+n+h+1 by omega,ev_succ,
    Nat.cast_succ,Nat.cast_add,Nat.cast_add]
  congr 1
  linear_combination od (b+h) * ev (b-1) * ratio_succ h n

set_option maxHeartbeats 800000 in
theorem term_step (h b n : ℕ) (hn : n < b) :
    term h (b+1) n - term h b n = cert h b n - cert h b (n+1) := by
  have he : ev (b-n) = ev (b-1-n) * (2*((b:ℝ)-n)) := by
    rw [ev_prev (show 1 ≤ b-n by omega),show b-n-1=b-1-n by omega,Nat.cast_sub hn.le]
  rw [cert_succ]
  unfold term cert
  rw [Nat.add_sub_cancel,show b+1+h=b+h+1 by omega,show b+1+n+h=b+n+h+1 by omega,
      od_succ,ev_succ,he,ev_prev (show 1 ≤ b by omega),ratio_fraction]
  push_cast
  have hbn : 0 < (b:ℝ)-n := sub_pos.mpr (by exact_mod_cast hn)
  field_simp
  ring

theorem cert_end (h b : ℕ) (hb : 1 ≤ b) : cert h b b = term h (b+1) b := by
  unfold cert term
  rw [Nat.add_sub_cancel,Nat.sub_self,ev_zero,show b+1+h=b+h+1 by omega,
      show b+1+b+h=b+b+h+1 by omega,od_succ,ev_succ,ev_prev hb,ratio_fraction]
  push_cast
  field_simp
  ring

/-- The difference telescopes with the new endpoint exactly cancelling the last certificate. -/
theorem term_sum (h b : ℕ) (hb : 1 ≤ b) : ∑ n ∈ range b, term h b n = 1 := by
  induction b,hb using Nat.le_induction with
  | base =>
    rw [sum_range_one]
    unfold term
    rw [fraction_fac,show 1+h=h+1 by omega,ev_succ]
    simp only [Nat.sub_self,Nat.zero_add,ev_zero,od_zero,Nat.cast_zero]
    field_simp
    ring
  | succ b hb ih =>
    have he : (∑ n ∈ range b, term h (b+1) n) - ∑ n ∈ range b, term h b n =
        cert h b 0 - cert h b b := by
      rw [← sum_sub_distrib, sum_congr rfl (fun n hn => term_step h b n (mem_range.mp hn)),
        sum_range_sub']
    rw [show cert h b 0 = 0 by simp [cert],cert_end h b hb,ih] at he
    rw [sum_range_succ]
    linarith

/-- The two-row majorant, including the weight. -/
def twoWeight (a b m : ℕ) : ℝ :=
  mass (a+b) m * (2*m+1) * magnitude a b (b-1-m)

theorem twoWeight_pos {a b m : ℕ} (hab : b ≤ a) (h : m < b) :
    0 < twoWeight a b m :=
  mul_pos (mul_pos (mass_pos (by omega)) (by positivity)) (magnitude_pos _ _ _)

theorem twoWeight_term {a b m : ℕ} (hab : b ≤ a) (h : m < b) :
    twoWeight a b m = term (a-b) b (b-1-m) := by
  unfold twoWeight term magnitude mass
  rw [show b+(a-b)=a by omega,show b-1-(b-1-m)=m by omega,
    show b+(b-1-m)+(a-b)=a+b-1-m by omega,
    Nat.cast_sub hab,Nat.cast_sub (show m ≤ b-1 by omega),Nat.cast_sub (show 1 ≤ b by omega)]
  push_cast
  field_simp
  ring

theorem twoWeight_sum {a b : ℕ} (hab : b ≤ a) (hb : 1 ≤ b) :
    ∑ m ∈ range b, twoWeight a b m = 1 := by
  rw [sum_congr rfl (fun m hm => twoWeight_term hab (mem_range.mp hm)),sum_range_reflect]
  exact term_sum _ _ hb

theorem two_sum {a b t : ℕ} (hab : b ≤ a) (hb : 1 ≤ b) (ht : t ≤ a) :
    -1 ≤ ∑ m ∈ range t, mass (a+b) m * (-(2*m+1) * amplitude a b m) := by
  have hh : (∑ m ∈ range t, mass (a+b) m * (-(2*m+1) * amplitude a b m)) =
      -(∑ m ∈ range (min t b), twoWeight a b m) := by
    rw [← sum_neg_distrib]
    have hs : range (min t b) ⊆ range t := range_mono (min_le_left _ _)
    symm
    refine sum_subset_zero_on_sdiff hs ?_ ?_
    · intro m hm
      simp only [mem_sdiff,mem_range] at hm
      rw [amplitude_gap (by omega) (by omega : m < a) (b := b)]; ring
    · intro m hm
      have h := mem_range.mp hm
      rw [amplitude_low a (by omega : m < b)]
      unfold twoWeight; ring
  rw [hh,neg_le_neg_iff]
  exact (sum_le_sum_of_subset_of_nonneg (range_mono (min_le_right t b))
    (fun m hm _ => (twoWeight_pos hab (mem_range.mp hm)).le)).trans_eq (twoWeight_sum hab hb)

end SM

end

/- inlined SetwiseMatchings.Bounds -/
/-!
# Bounds on the two sign intervals

Sections 8 and 9 of ELEMENTARY.md. The low interval is dominated by
the two-row sum. For the high interval compare with a single column,
separate the index one and shift the remaining binomial coefficients.
-/

noncomputable section

namespace SM

/-! ## Low interval -/

open Finset

theorem ratio_bound (u n : ℕ) : od u * ratio u n ≤ ev u := by
  induction n with
  | zero =>
    simp only [ratio,Nat.zero_add,od_zero,ev_zero,mul_one,one_mul]
    field_simp [od_pos]
    exact le_rfl
  | succ n ih =>
    have he : ratio u (n+1) ≤ ratio u n := by
      have hp := fraction_pos u n
      apply le_of_mul_le_mul_left _ (show 0 < 2*((n:ℝ)+1) by positivity)
      rw [ratio_succ,ratio_fraction u n,mul_assoc]
      have ht : 2*(n+u+1:ℝ)*(2*n+1) ≤ 2*(n+1:ℝ)*(2*(n+u:ℝ)+1) := by
        linarith [Nat.cast_nonneg (α := ℝ) u]
      linarith [mul_le_mul_of_nonneg_right ht hp.le]
    exact (mul_le_mul_of_nonneg_left he (od_pos u).le).trans ih

theorem legFactor_bound (u d m : ℕ) :
    legFactor u d m ≤ ev u * fac (d+1) * (2*m+d+2) := by
  have h := mul_le_mul_of_nonneg_right (ratio_bound u (m-u))
    (mul_pos (fac_pos (d+1)) (show 0 < 2*m+d+(2:ℝ) by positivity)).le
  unfold legFactor
  linear_combination h

theorem ev_mul (a b : ℕ) : ev a * ev b ≤ ev (a+b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [ev_succ b,← Nat.add_assoc,ev_succ (a+b),← mul_assoc]
    apply mul_le_mul ih _ (by positivity) (ev_pos _).le
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) a]

theorem ev_mul_extra {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    ((b:ℝ)+1) * ev a * ev b ≤ ev (a+b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [ev_succ b,← Nat.add_assoc,ev_succ (a+b)]
    have hh : (b:ℝ)+1+1 ≤ (a+b:ℝ)+1 := by
      have he : (1:ℝ) ≤ a := by exact_mod_cast ha
      linarith
    have hm := mul_le_mul ih (mul_le_mul_of_nonneg_left hh (show 0 ≤ (2:ℝ) by norm_num))
      (by positivity) (ev_pos _).le
    push_cast at hm ⊢
    linear_combination hm

/-- The extra rows can be paid for by the two factorials in the weight. -/
theorem mass_shift {n m : ℕ} (hn : 2*m+1 < n) (r : ℕ) :
    mass (n+r) m * ev r ≤ mass n m := by
  let M := n-1-m
  have hp : 1 ≤ M := by unfold M; omega
  have hh : (1:ℝ) ≤ (n:ℝ)-2*m-1 := by
    have he : (2:ℝ)*m+1+1 ≤ n := by exact_mod_cast hn
    linarith
  have hle : (n+r:ℝ)-2*m-1 ≤ ((n:ℝ)-2*m-1)*(r+1:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) r)]
  have he := ev_mul_extra hp r
  have ht : ((n+r:ℝ)-2*m-1) * (ev M*ev r) ≤ ((n:ℝ)-2*m-1)*ev (M+r) := by
    calc
      _ ≤ ((n:ℝ)-2*m-1)*(r+1:ℝ)*(ev M*ev r) :=
        mul_le_mul_of_nonneg_right hle (mul_pos (ev_pos _) (ev_pos _)).le
      _ = ((n:ℝ)-2*m-1)*((r+1:ℝ)*ev M*ev r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by linarith)
  unfold mass
  rw [show n+r-1-m=M+r by unfold M; omega,Nat.cast_add,div_mul_eq_mul_div]
  have hm := ev_pos m
  have hM := ev_pos M
  have hMr := ev_pos (M+r)
  apply (div_le_div_iff₀ (by positivity) (mul_pos (mul_pos (by positivity) hm) hM)).mpr
  unfold M at *
  linear_combination (2*(2*m+1)*ev m) * ht

theorem legFactor_low (u d m : ℕ) :
    legFactor u d m ≤ ev (u+1+d) * (2*m+1) := by
  have he : (d:ℝ)+2 ≤ 2^(d+1) := by
    have h : (d+1:ℕ)+1 ≤ 2^(d+1) := Nat.lt_two_pow_self
    norm_num at h
    exact_mod_cast h
  have hh : 2*m+d+2 ≤ (2*m+1:ℝ) * 2^(d+1) := by
    have ht := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*m+(1:ℝ) by positivity)
    nlinarith [show 0 ≤ (m:ℝ)*d by positivity]
  calc
    _ ≤ ev u * fac (d+1) * (2*m+d+2) := legFactor_bound _ _ _
    _ ≤ ev u * fac (d+1) * ((2*m+1:ℝ)*2^(d+1)) :=
      mul_le_mul_of_nonneg_left hh (mul_pos (ev_pos _) (fac_pos _)).le
    _ = ev u * ev (d+1) * (2*m+1) := by rw [ev_eq (d+1)]; ring
    _ ≤ _ := by
      rw [show u+1+d=u+(d+1) by omega]
      exact mul_le_mul_of_nonneg_right (ev_mul _ _) (by positivity)

theorem low_bound {a b u d k m : ℕ} (hk : k = a+b+(u+1)+d)
    (hab : b ≤ a) (hb : m < b) :
    mass k m * (magnitude a b (b-1-m) * legFactor u d m) ≤ twoWeight a b m := by
  have hp := (mass_pos (show 2*m+1 < k by omega)).le
  have hw : mass k m * ev (u+1+d) ≤ mass (a+b) m := by
    rw [show k = a+b+(u+1+d) by omega]
    exact mass_shift (by omega) _
  rw [mul_comm (magnitude _ _ _),← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (magnitude_pos _ _ _).le
  exact (mul_le_mul_of_nonneg_left (legFactor_low u d m) hp).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hw (by positivity))

/-! ## The factorial comparison for the high interval -/

theorem ev_binom (g h : ℕ) :
    2 ^ min g h * ev g * ev h ≤ ev (g+h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [ev_succ h,← Nat.add_assoc,ev_succ (g+h),Nat.cast_add]
    by_cases hl : h < g
    · rw [min_eq_right hl.le] at ih
      rw [min_eq_right hl,pow_succ]
      have he : 2*(2*((h:ℝ)+1)) ≤ 2*(g+h+1:ℝ) := by
        have hh : (h:ℝ)+1 ≤ g := by exact_mod_cast hl
        linarith
      have hh := mul_le_mul ih he (by positivity) (ev_pos _).le
      linear_combination hh
    · rw [min_eq_left (by omega : g ≤ h)] at ih
      rw [min_eq_left (by omega : g ≤ h+1),← mul_assoc]
      apply mul_le_mul ih _ (by positivity) (ev_pos _).le
      linarith [Nat.cast_nonneg (α := ℝ) g]

theorem fac_od (n : ℕ) : fac n ≤ od n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fac_succ,od_succ]
    apply mul_le_mul ih _ (by positivity) (od_pos _).le
    linarith [Nat.cast_nonneg (α := ℝ) n]

theorem fac_extra (h : ℕ) : fac (h+2) ≤ 2*od (h+1) := by
  induction h with
  | zero => norm_num [fac_succ,od_succ]
  | succ h ih =>
    rw [fac_succ (h+2),od_succ (h+1),← mul_assoc]
    apply mul_le_mul ih _ (by positivity) (mul_pos (by norm_num) (od_pos _)).le
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) h]

theorem fac_pair (w d : ℕ) : fac (w+1) * fac (d+1) ≤ fac (w+d+1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [fac_succ (d+1),← Nat.add_assoc w d 1,fac_succ (w+d+1),← mul_assoc]
    apply mul_le_mul ih _ (by positivity) (fac_pos _).le
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) w]

/-- Factorial comparison on the boundary where the high block first appears. -/
theorem high_edge {g h u d : ℕ} (hu : u ≤ g) (hs : u+d = h+1) :
    ev g * ev h * ev u * fac (d+1) ≤ 2 * ev (g+h) * od (h+1) := by
  cases u with
  | zero =>
    rw [show d = h+1 by omega,ev_zero,mul_one]
    have hh := mul_le_mul (ev_mul g h) (fac_extra h) (fac_pos _).le (ev_pos _).le
    linear_combination hh
  | succ w =>
    have he : 2 ^ w * ev g * ev h ≤ ev (g+h) := by
      refine le_trans ?_ (ev_binom g h)
      have hh := ev_pos g
      have hh' := ev_pos h
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)) hh.le) hh'.le
    have hf : fac (w+1)*fac (d+1) ≤ od (h+1) :=
      (fac_pair w d).trans (by rw [show w+d=h by omega]; exact fac_od _)
    rw [ev_eq (w+1),pow_succ]
    have hh := mul_le_mul he hf (mul_pos (fac_pos _) (fac_pos _)).le (ev_pos _).le
    linear_combination 2 * hh

theorem high_static_aux {g h u d : ℕ} (hu : u ≤ g) (hs : h+1 ≤ u+d) :
    ev g * ev h * ev u * fac (d+1) * fac (2*(g+h+1)) ≤
    2 * ev (g+h) * od (h+1) * fac (2*g+h+1+u+d) := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hs
  induction r generalizing u d with
  | zero =>
    rw [show 2*g+h+1+u+d = 2*(g+h+1) by omega]
    exact mul_le_mul_of_nonneg_right (high_edge hu (by omega)) (fac_pos _).le
  | succ r ih =>
    cases d with
    | succ d =>
      have hh := ih hu (by omega) (by omega : u+d = h+1+r)
      have he : ((d+1:ℕ):ℝ)+1 ≤ ((2*g+h+1+u+d:ℕ):ℝ)+1 := by
        exact_mod_cast (show d+1+1 ≤ 2*g+h+1+u+d+1 by omega)
      have hp := mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2)
        (ev_pos (g+h))) (od_pos (h+1))) (fac_pos (2*g+h+1+u+d))
      rw [fac_succ (d+1),← Nat.add_assoc (2*g+h+1+u) d 1,fac_succ (2*g+h+1+u+d)]
      linear_combination mul_le_mul hh he (by positivity) hp.le
    | zero =>
      obtain _|u := u
      · omega
      have hh := ih (by omega : u ≤ g) (by omega) (by omega : u+0 = h+1+r)
      have he : 2*((u:ℝ)+1) ≤ ((2*g+h+1+u:ℕ):ℝ)+1 := by
        exact_mod_cast (show 2*(u+1) ≤ 2*g+h+1+u+1 by omega)
      have hp := mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2)
        (ev_pos (g+h))) (od_pos (h+1))) (fac_pos (2*g+h+1+u))
      rw [ev_succ u,Nat.add_zero,← Nat.add_assoc (2*g+h+1) u 1,fac_succ (2*g+h+1+u)]
      linear_combination mul_le_mul hh he (by positivity) hp.le

/-- The high interval can be nonempty only when k is at least 2a + 2. -/
theorem high_static {a b u d k : ℕ} (hk : k = a+b+(u+1)+d)
    (hu : u+1 ≤ b) (hab : b ≤ a) (ha : 2*a+2 ≤ k) :
    a * od a * ev (b-1) * ev (a-b) * ev u * fac (d+1) ≤ od (a-b+1) * fac (k-2) := by
  have hh := high_static_aux (g := b-1) (h := a-b) (u := u) (d := d) (by omega) (by omega)
  rw [show b-1+(a-b)+1=a by omega,show 2*(b-1)+(a-b)+1+u+d=k-2 by omega,fac_double,
      show ev a = ev (b-1+(a-b)) * (2*a) by
        have he := ev_succ (b-1+(a-b))
        rw [← Nat.cast_succ,Nat.succ_eq_add_one,show b-1+(a-b)+1=a by omega] at he
        exact he] at hh
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ) < 2) (ev_pos (b-1+(a-b))))
  linear_combination hh

/-! ## Reduction to twice the contribution of a column -/

/-- Absolute weighted contribution from the single-column shape on the high block. -/
def column (n m : ℕ) : ℝ :=
  mass (n+1) m * (fac (n-1) * (2*m+n) / (2*m-1))

theorem column_one {d k m : ℕ} (hk : k = 1+1+(0+1)+d) (hm : 1 ≤ m) :
    mass k m * (magnitude 1 1 (m-1) * legFactor 0 d m) = column (k-1) m := by
  unfold column magnitude fraction legFactor
  rw [show k-1+1=k by omega,show k-1-1=d+1 by omega,show k-1=d+2 by omega,
    Nat.sub_self,ratio_zero,ratio_zero,ev_zero,od_zero,show od 1 = 1 by norm_num [od_succ],
    Nat.cast_sub hm]
  push_cast
  rw [show 2*((m:ℝ)-1+0)+1=2*m-1 by ring]
  ring

theorem high_fraction {a b m : ℕ} (hb : 1 ≤ b) (hab : b ≤ a) (hm : a ≤ m) :
    (2*m-1:ℝ) * fraction (a-b) (m-a) * od (a-b+1) ≤ 2*a*ev (a-b) := by
  let h := a-b
  let r := m-a
  have ha : (h:ℝ)+1 ≤ a := by exact_mod_cast (show h+1 ≤ a by unfold h; omega)
  have he : (r:ℝ)+a=m := by exact_mod_cast Nat.sub_add_cancel hm
  have hpos : 0 < 2*(m:ℝ)-1 := by linarith [Nat.cast_nonneg (α := ℝ) h, Nat.cast_nonneg (α := ℝ) r]
  have hs : (2*m-1:ℝ) * (2*h+1) ≤ 2*a*(2*(r+h:ℝ)+1) := by
    nlinarith [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) r),
      Nat.cast_nonneg (α := ℝ) h, Nat.cast_nonneg (α := ℝ) r]
  change _ * fraction h r * od (h+1) ≤ 2*a*ev h
  rw [fraction,od_succ,← mul_div_assoc,div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).mpr
  have hh := mul_le_mul hs (ratio_bound h r)
    (mul_pos (od_pos _) (ratio_pos _ _)).le (by positivity)
  linear_combination hh

theorem high_bound {a b u d k m : ℕ} (hk : k = a+b+(u+1)+d)
    (hu : u+1 ≤ b) (hab : b ≤ a) (ha : a ≤ m) (hm : 2*m+1 < k) :
    mass k m * (magnitude a b (m-a) * legFactor u d m) ≤ 2 * column (k-1) m := by
  have hh := high_static hk hu hab (by omega : 2*a+2 ≤ k)
  have hf := high_fraction (by omega : 1 ≤ b) hab ha
  have hp : 0 < 2*(m:ℝ)-1 := by
    have h1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    linarith
  have hc : 2*m+d+(2:ℝ) ≤ 2*m+((k-1:ℕ):ℝ) := by
    exact_mod_cast (show 2*m+d+2 ≤ 2*m+(k-1) by omega)
  have hs : legFactor u d m ≤ ev u * fac (d+1) * (2*m+((k-1:ℕ):ℝ)) :=
    (legFactor_bound u d m).trans
      (mul_le_mul_of_nonneg_left hc (mul_pos (ev_pos _) (fac_pos _)).le)
  unfold column
  rw [show k-1+1=k by omega,show k-1-1=k-2 by omega,mul_left_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (mass_pos hm).le
  refine le_trans (mul_le_mul_of_nonneg_left hs (magnitude_pos _ _ _).le) ?_
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hp).mpr
  have he := mul_pos (od_pos a) (ev_pos (b-1))
  have hl := mul_pos (ev_pos u) (fac_pos (d+1))
  have hr : 0 < 2*m+((k-1:ℕ):ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (k-1)]
  apply le_of_mul_le_mul_left _ (od_pos (a-b+1))
  unfold magnitude
  have h1 := mul_le_mul_of_nonneg_right hf (mul_pos (mul_pos he hl) hr).le
  have h2 := mul_le_mul_of_nonneg_right hh hr.le
  linear_combination h1 + 2 * h2

/-! ## The shifted binomial estimate -/

theorem choose_ev {n m : ℕ} (hm : m ≤ n) (hn : 1 ≤ n) :
    (n.choose m:ℝ) * ev m * ev (n-m) = 2^n * (fac (n-1) * n) := by
  have hf : (n.choose m:ℝ) * fac m * fac (n-m) = fac n := by
    unfold fac; exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm
  have hh : fac n = fac (n-1) * n := by
    have he := fac_succ (n-1)
    rw [Nat.sub_add_cancel hn,Nat.cast_sub hn,Nat.cast_one,sub_add_cancel] at he
    exact he
  calc
    _ = 2^m * 2^(n-m) * ((n.choose m:ℝ) * fac m * fac (n-m)) := by rw [ev_eq,ev_eq]; ring
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le hm,hf,hh]

theorem column_eq {n m : ℕ} (hm : 1 ≤ m) (hn : 2*m+1 ≤ n) :
    column n m = 2*((n:ℝ)^2-4*m^2)*n.choose m / (2^n * n * (4*m^2-1)) := by
  have he := choose_ev (by omega : m ≤ n) (by omega)
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm' : 0 < 2*(m:ℝ)-1 := by linarith
  have hs : 0 < 4*(m:ℝ)^2-1 := by nlinarith
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  unfold column mass
  rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  rw [show 4*(m:ℝ)^2-1=(2*m+1)*(2*m-1) by ring]
  field_simp
  linear_combination (-((n:ℝ)^2-4*m^2)) * he

theorem column_aux {n : ℕ} (hn : 3 ≤ n) : 4*((n:ℝ)^2-4) ≤ 3*2^n := by
  by_cases hn' : n = 3
  · subst n; norm_num
  have hn4 : 4 ≤ n := by omega
  clear hn hn'
  induction n, hn4 using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hh : (4:ℝ) ≤ n := by exact_mod_cast hn
    rw [pow_succ (2:ℝ) n,Nat.cast_succ]
    nlinarith

theorem column_head {n : ℕ} (hn : 3 ≤ n) : column n 1 ≤ 1/2 := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [column_eq le_rfl (by omega)]
  norm_num
  field_simp
  linarith [column_aux hn]

def tail (n m : ℕ) : ℝ := (n.choose (m+1):ℝ) / (2*2^n)

theorem tail_pos (n m : ℕ) : 0 ≤ tail n m := by unfold tail; positivity

/-- Shift the binomial coefficient from m to m + 1. Its total mass then costs at most one half. -/
theorem column_tail {n m : ℕ} (hm : 2 ≤ m) (hn : 2*m+1 ≤ n) : column n m ≤ tail n m := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (m:ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
  have hs : 0 < 4*(m:ℝ)^2-1 := by nlinarith
  have hd : 4*((n:ℝ)^2-4*m^2)*((m:ℝ)+1) ≤ n*(4*(m:ℝ)^2-1)*(n-m) := by
    have h1 : 4*((n:ℝ)^2-4*m^2) ≤ 5*n*(n-m) := by nlinarith [sq_nonneg (2*(n:ℝ)-5*m)]
    have h2 : 5*((m:ℝ)+1) ≤ 4*m^2-1 := by nlinarith
    have h3 : 0 ≤ (n:ℝ)-m := by linarith
    linear_combination ((m:ℝ)+1)*h1 + (n*((n:ℝ)-m))*h2
  have hc : (n.choose (m+1):ℝ)*((m:ℝ)+1) = n.choose m*((n:ℝ)-m) := by
    rw [← Nat.cast_sub (by omega : m ≤ n)]
    exact_mod_cast Nat.choose_succ_right_eq n m
  unfold tail
  rw [column_eq (by omega) hn]
  field_simp
  apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ)+1 by positivity)
  linear_combination (n.choose m:ℝ)*hd - (n*(4*(m:ℝ)^2-1))*hc

theorem tail_sum {n t : ℕ} (ht : t ≤ n) : ∑ m ∈ range t, tail n m ≤ 1/2 := by
  have hh : ∑ m ∈ range t, n.choose (m+1) ≤ 2^n := by
    rw [← Nat.sum_range_choose,sum_range_succ']
    exact le_trans (sum_le_sum_of_subset_of_nonneg (range_mono ht)
      (fun _ _ _ => Nat.zero_le _)) (Nat.le_add_right _ _)
  have he : (∑ m ∈ range t, (n.choose (m+1):ℝ)) ≤ 2^n := by exact_mod_cast hh
  unfold tail
  rw [← sum_div]
  field_simp
  linarith

end SM

end

/- inlined SetwiseMatchings.Positive -/
/-!
# Positive semidefiniteness and the upper bound

Sections 6 through 10 of ELEMENTARY.md. At most one interval contributes
negatively. Bound it, assemble the scalars, then apply real symmetric
diagonalization to the symmetrized matrix and evaluate on a family indicator.
-/

noncomputable section

namespace SM

/-! ## Sum according to the parity of the number of singletons -/

open Finset

def allowance (a n m : ℕ) : ℝ :=
  if a = 1 then (if m = 1 then 1/2 else 0) + tail n m else 2 * tail n m

theorem allowance_nonneg (a n m : ℕ) : 0 ≤ allowance a n m := by
  have := tail_pos n m
  unfold allowance
  split_ifs <;> positivity

theorem allowance_sum {n t : ℕ} (a : ℕ) (ht : t ≤ n) :
    ∑ m ∈ range t, allowance a n m ≤ 1 := by
  have hh := tail_sum ht
  by_cases ha : a = 1
  · simp only [allowance,if_pos ha,sum_add_distrib,sum_ite_eq',mem_range]
    split <;> linarith
  · simp only [allowance,if_neg ha,← mul_sum]
    linarith

theorem high_allowance {a b u d k m : ℕ} (hk : k = a+b+(u+1)+d)
    (hu : u+1 ≤ b) (hab : b ≤ a) (ha : a ≤ m) (hm : 2*m+1 < k) :
    mass k m * (magnitude a b (m-a) * legFactor u d m) ≤ allowance a (k-1) m := by
  unfold allowance
  split
  next h =>
    subst a
    have : b = 1 := by omega
    subst b
    have : u = 0 := by omega
    subst u
    rw [column_one hk ha]
    split
    next he =>
      subst m
      exact le_add_of_le_of_nonneg (column_head (by omega)) (tail_pos _ _)
    next he =>
      rw [zero_add]
      exact column_tail (by omega) (by omega)
  next h =>
    exact (high_bound hk hu hab ha hm).trans
      (mul_le_mul_of_nonneg_left (column_tail (by omega) (by omega)) (by norm_num))

theorem leg_even_sum {a b u d k t : ℕ} (hk : k = a+b+(u+1)+d)
    (hu : u+1 ≤ b) (hab : b ≤ a) (ht : 2*t ≤ k) (hd : (-1:ℝ)^d = 1) :
    -1 ≤ ∑ m ∈ range t, mass k m * legMode a b u d m := by
  refine le_trans (neg_le_neg (allowance_sum a (show t ≤ k-1 by omega))) ?_
  rw [← sum_neg_distrib]
  refine sum_le_sum fun m hm => ?_
  have hm' := mem_range.mp hm
  have hp := mass_pos (show 2*m+1 < k by omega)
  have hn := neg_nonpos.mpr (allowance_nonneg a (k-1) m)
  by_cases ha : a ≤ m
  · rw [leg_high hab (by omega : u ≤ m) ha d,hd,neg_one_mul,mul_neg]
    exact neg_le_neg (high_allowance hk hu hab ha (by omega))
  refine hn.trans (mul_nonneg hp.le ?_)
  by_cases hl : m < u
  · rw [leg_gap_left hl]
  by_cases hb : b ≤ m
  · rw [leg_gap_middle hb (by omega : m < a)]
  rw [leg_low (by omega : u ≤ m) (by omega : m < b),hd,one_mul]
  exact (mul_pos (magnitude_pos _ _ _) (legFactor_pos _ _ _)).le

theorem leg_odd_sum {a b u d k t : ℕ} (hk : k = a+b+(u+1)+d)
    (hu : u+1 ≤ b) (hab : b ≤ a) (ht : 2*t ≤ k) (hd : (-1:ℝ)^d = -1) :
    -1 ≤ ∑ m ∈ range t, mass k m * legMode a b u d m := by
  let f := fun m => if m < b then twoWeight a b m else 0
  have hf : ∑ m ∈ range t, f m ≤ 1 := by
    have he : (range t).filter (fun m => m < b) ⊆ range b :=
      fun m h => mem_range.mpr (mem_filter.mp h).2
    unfold f
    rw [← sum_filter]
    exact (sum_le_sum_of_subset_of_nonneg he
      (fun m hm _ => (twoWeight_pos hab (mem_range.mp hm)).le)).trans_eq
        (twoWeight_sum hab (by omega))
  refine le_trans (neg_le_neg hf) ?_
  rw [← sum_neg_distrib]
  refine sum_le_sum fun m hm => ?_
  have hm' := mem_range.mp hm
  have hp := mass_pos (show 2*m+1 < k by omega)
  unfold f
  split
  next hb =>
    by_cases hl : m < u
    · rw [leg_gap_left hl,mul_zero]
      exact neg_nonpos.mpr (twoWeight_pos hab hb).le
    rw [leg_low (by omega : u ≤ m) hb,hd,neg_one_mul,mul_neg]
    exact neg_le_neg (low_bound hk hab hb)
  next hb =>
    rw [neg_zero]
    apply mul_nonneg hp.le
    by_cases ha : m < a
    · rw [leg_gap_middle (by omega : b ≤ m) ha]
    rw [leg_high hab (by omega : u ≤ m) (by omega : a ≤ m) d,hd,neg_neg,one_mul]
    exact (mul_pos (magnitude_pos _ _ _) (legFactor_pos _ _ _)).le

theorem leg_sum {a b u d k t : ℕ} (hk : k = a+b+(u+1)+d)
    (hu : u+1 ≤ b) (hab : b ≤ a) (ht : 2*t ≤ k) :
    -1 ≤ ∑ m ∈ range t, mass k m * legMode a b u d m := by
  rcases neg_one_pow_eq_or ℝ d with hd | hd
  · exact leg_even_sum hk hu hab ht hd
  · exact leg_odd_sum hk hu hab ht hd

/-! ## Exhaust the possible shapes -/

section Spectrum
open Finset
open scoped Classical Matrix

/-- The spectral inequality including the subtraction on the constant vector. -/
theorem scalar_bound {k t n : ℕ} (ht1 : 1 ≤ t) (ht : 2*t ≤ k)
    (l : ℕ → ℕ) (hl : Antitone l) (hend : l n = 0) (hp : ∀ i < n, 1 ≤ l i)
    (hs : ∑ i ∈ range n, l i = k)
    (e : ℕ → ℝ) (he : ∀ m < t, Mode (content l n) m (e m)) :
    0 ≤ 1 + (∑ m ∈ range t, mass k m * e m) - content l n 1 / bound k t := by
  by_cases hn : n ≤ 1
  · have h : n = 1 := by
      by_contra! hh
      rw [show n = 0 by omega,sum_range_zero] at hs
      omega
    subst n
    rw [sum_range_one] at hs
    have hc : content l 1 = rise k := by funext z; simp [content,hs]
    rw [hc] at he ⊢
    rw [single_sum (by omega) e he]
    change 0 ≤ 1 + (od k / bound k t - 1) - od k / bound k t
    linarith
  have hb := hp 1 (by omega)
  have ha := hl (by decide : 0 ≤ 1)
  rw [reduced_id l (by omega : 2 ≤ n) hb,sub_self,zero_mul,zero_div,sub_zero,add_comm 1,← neg_le_iff_add_nonneg]
  by_cases hn2 : n = 2
  · subst n
    rw [sum_range_succ,sum_range_one] at hs
    subst k
    rw [sum_congr rfl (fun m hm => congrArg (mass (l 0+l 1) m * ·)
      ((he m (mem_range.mp hm)).two hl hend hb))]
    exact two_sum ha hb (by omega)
  by_cases hh : 2 ≤ l 3
  · rw [sum_eq_zero (fun m hm => by rw [(he m (mem_range.mp hm)).thick hl hend hh,mul_zero])]
    norm_num
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
  subst n
  obtain ⟨u,hu⟩ : ∃ u, l 2 = u+1 := ⟨l 2-1,by have := hp 2 (by omega); omega⟩
  have hc : ∀ i < d, l (3+i) = 1 := by
    intro i hi
    have := hp (3+i) (by omega)
    have := hl (show 3 ≤ 3+i by omega)
    omega
  have hk : k = l 0 + l 1 + (u+1) + d := by
    rw [← hs,sum_range_add,sum_range_succ,sum_range_succ,sum_range_one,hu,
      sum_congr rfl (fun i hi => hc i (mem_range.mp hi))]
    simp
  rw [sum_congr rfl (fun m hm => congrArg (mass k m * ·)
    ((he m (mem_range.mp hm)).leg hl hu hc hend))]
  exact leg_sum hk (by have := hl (by decide : 1 ≤ 2); omega) ha ht

variable {V : Type} [Fintype V] [DecidableEq V] {c : V → ℕ} {P : PM V}

theorem Inside.partition {k : ℕ} (h : Inside c P) (hk : Fintype.card V = 2*k)
    (hc : Antitone (fun i => (row c i).card)) :
    ∃ n, (∀ x, c x < n) ∧ Antitone (shape c) ∧ shape c n = 0 ∧
      (∀ i < n, 1 ≤ shape c i) ∧ ∑ i ∈ range n, shape c i = k := by
  have hmax : ∃ n, (row c n).card = 0 := by
    refine ⟨univ.sup c + 1,card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)⟩
    intro x hx
    have := le_sup (f := c) (mem_univ x)
    have := in_row.mp hx
    omega
  let n := Nat.find hmax
  have hz : (row c n).card = 0 := Nat.find_spec hmax
  have hn : ∀ x, c x < n := by
    intro x
    by_contra! hh
    have he := hc hh
    have hp := card_pos.mpr (show (row c (c x)).Nonempty from ⟨x,in_row.mpr rfl⟩)
    exact hp.not_ge (he.trans_eq hz)
  refine ⟨n,hn,fun i j hij => Nat.div_le_div_right (hc hij),?_,?_,?_⟩
  · simp [shape,hz]
  · intro i hi
    have ha : (row c i).card ≠ 0 := Nat.find_min hmax hi
    rw [h.card_row] at ha
    omega
  · have he := h.card_before n
    rw [before_all hn,card_univ,hk] at he
    omega

end Spectrum

/-! ## The quadratic form on the full space of matchings -/

section Positive
open Finset
open scoped Classical Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {k t : ℕ}

/-- The weighted kernel, shifted by the identity and corrected on the constant vector. -/
def test (k t : ℕ) : Matrix (PM V) (PM V) ℝ :=
  1 + (∑ m ∈ range t, (mass k m / od m) • kernel m 1) - (bound k t)⁻¹ • gram 1

theorem test_apply (k t : ℕ) (P Q : PM V) :
    test k t P Q = (if P = Q then 1 else 0) +
      (∑ m ∈ range t, mass k m / od m * kernel m 1 P Q) - (bound k t)⁻¹ := by
  simp [test,Matrix.one_apply,Matrix.sum_apply,gram_apply]

theorem test_equiv (k t : ℕ) : Equivariant (test (V := V) k t) := by
  intro e P Q
  have hh : relab e P = relab e Q ↔ P = Q := (ren e).injective.eq_iff
  simp only [test_apply,hh,kernel_ren]

theorem Highest.test_eig {c : V → ℕ} {v : PM V → ℝ}
    (h : Highest c v) (hv : v ≠ 0) (hc : Antitone (fun i => (row c i).card))
    (hk : Fintype.card V = 2*k) (ht1 : 1 ≤ t) (ht : 2*t ≤ k) :
    ∃ r : ℝ, 0 ≤ r ∧ test k t *ᵥ v = r • v := by
  obtain ⟨P,hvP,hP⟩ := h.internal hv
  obtain ⟨n,hn,hl,hend,hp,hs⟩ := hP.partition hk hc
  obtain ⟨e,hker,hmode⟩ := h.master hP hvP hn
  refine ⟨_,scalar_bound ht1 ht _ hl hend hp hs e (fun m hm => hmode m (by omega)),?_⟩
  have he (m : ℕ) :
      ((mass k m / od m) • kernel m 1) *ᵥ v = (mass k m * e m) • v := by
    rw [Matrix.smul_mulVec,hker,smul_smul,show mass k m / od m * (od m * e m) =
      mass k m * e m by field_simp]
  rw [test,Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.sum_mulVec,
      sum_congr rfl (fun m _ => he m),← sum_smul,Matrix.smul_mulVec,
      h.gram_eig hP hn 1 one_ne_zero,smul_smul,sub_smul,add_smul,one_smul,div_eq_inv_mul]

theorem symm_eval {ι : Type} [Fintype ι] (A : Matrix ι ι ℝ) (w : ι → ℝ) :
    w ⬝ᵥ (A + Aᵀ) *ᵥ w = 2 * (w ⬝ᵥ A *ᵥ w) := by
  rw [Matrix.add_mulVec,dotProduct_add,Matrix.dotProduct_mulVec w Aᵀ,
    Matrix.vecMul_transpose,dotProduct_comm (A *ᵥ w),two_mul]

/-- Use a symmetric matrix for the spectral theorem. The two halves agree as quadratic forms. -/
theorem test_psd (hk : Fintype.card V = 2*k) (ht1 : 1 ≤ t) (ht : 2*t ≤ k) :
    (test (V := V) k t + (test k t)ᵀ).PosSemidef := by
  let A := test (V := V) k t
  have hH : (A + Aᵀ).IsHermitian := by
    unfold Matrix.IsHermitian
    ext i j
    simp [add_comm]
  have hE : Equivariant (A + Aᵀ) := by
    intro e P Q
    exact congrArg₂ (· + ·) (test_equiv k t e P Q) (test_equiv k t e Q P)
  apply hH.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  have hne : (hH.eigenvectorBasis i).ofLp ≠ 0 := by
    intro h
    apply hH.eigenvectorBasis.orthonormal.ne_zero i
    exact WithLp.ofLp_injective 2 h
  obtain ⟨c,w,hw,hev,hc,ha⟩ := highest_exists hE hne (hH.mulVec_eigenvectorBasis i)
  obtain ⟨r,hr,her⟩ := hc.test_eig hw ha hk ht1 ht
  have he := symm_eval A w
  change A *ᵥ w = r • w at her
  rw [hev,her,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc] at he
  have hl := mul_right_cancel₀ (mt dotProduct_self_eq_zero.mp hw) he
  change 0 ≤ hH.eigenvalues i
  rw [hl]
  positivity

end Positive

/-! ## Evaluate the quadratic form on a family indicator -/

section Upper
open Finset
open scoped Classical Matrix

theorem indicator_form {ι : Type} [Fintype ι] (A : Matrix ι ι ℝ) (F : Finset ι) :
    let v := fun i => if i ∈ F then (1:ℝ) else 0
    v ⬝ᵥ A *ᵥ v = ∑ i ∈ F, ∑ j ∈ F, A i j := by
  intro v
  simp only [Matrix.mulVec,dotProduct,v,ite_mul,mul_ite,one_mul,zero_mul,mul_one,mul_zero,
    sum_ite_mem,univ_inter]

variable {V : Type} [Fintype V] [DecidableEq V] {k t : ℕ}

theorem test_nonneg (hk : Fintype.card V = 2*k) (ht1 : 1 ≤ t) (ht : 2*t ≤ k)
    (F : Finset (PM V)) : 0 ≤ ∑ P ∈ F, ∑ Q ∈ F, test k t P Q := by
  let v := fun P => if P ∈ F then (1:ℝ) else 0
  have hh := (test_psd hk ht1 ht).dotProduct_mulVec_nonneg v
  rw [star_trivial,symm_eval,indicator_form (test k t) F] at hh
  linarith

theorem test_on_pair (hk : Fintype.card V = 2*k) (ht : 2*t ≤ k)
    {P Q : PM V} {S : Finset V} (hs : S.card = 2*t) (hp : Closed P S) (hq : Closed Q S) :
    test k t P Q = (if P = Q then 1 else 0) - (bound k t)⁻¹ := by
  have hc := card_compl S
  have hz (m : ℕ) (hm : m ∈ range t) : kernel m 1 P Q = 0 := by
    have := mem_range.mp hm
    exact kernel_vanish hp hq (by omega) (by omega)
  rw [test_apply,sum_eq_zero (fun m hm => by rw [hz m hm,mul_zero]),add_zero]

/-- The upper bound holds on any labelled set of 2k vertices. -/
theorem upper (hk : Fintype.card V = 2*k) (ht1 : 1 ≤ t) (ht : 2*t ≤ k)
    (F : Finset (PM V))
    (hF : ∀ P ∈ F, ∀ Q ∈ F, ∃ S : Finset V, S.card = 2*t ∧ Closed P S ∧ Closed Q S) :
    (F.card:ℝ) ≤ bound k t := by
  have he (P : PM V) (hp : P ∈ F) :
      ∑ Q ∈ F, test k t P Q = 1 - F.card * (bound k t)⁻¹ := by
    have ha (Q : PM V) (hq : Q ∈ F) :
        test k t P Q = (if P = Q then 1 else 0) - (bound k t)⁻¹ := by
      obtain ⟨S,hs,h1,h2⟩ := hF P hp Q hq
      exact test_on_pair hk ht hs h1 h2
    rw [sum_congr rfl ha,sum_sub_distrib,sum_ite_eq,if_pos hp,sum_const,nsmul_eq_mul]
  have hh := test_nonneg hk ht1 ht F
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul] at hh
  have hb := bound_pos k t
  rcases (Nat.cast_nonneg (α := ℝ) F.card).eq_or_lt with hz|hp
  · rw [← hz]; exact hb.le
  have hs := nonneg_of_mul_nonneg_right hh hp
  rw [← div_eq_mul_inv,sub_nonneg,div_le_iff₀ hb,one_mul] at hs
  exact hs

end Upper

end SM

end

/- inlined SetwiseMatchings -/
/-!
# Shirazi’s bound for set-wise intersecting perfect matchings

The matchings preserving the first 2t vertices attain the upper bound.
The final step transports both inequalities from involutions to the exact
permutation predicates of the frozen statement.
-/

noncomputable section

namespace SM

/-! ## The canonical family and its cardinality -/

section Attain
open Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset V} {P Q : PM V}

theorem fill_size (hp : Closed P S) {r : ℕ} (hs : S.card = 2*r) :
    (fill P S).card = Nat.doubleFactorial (2*r-1) := by
  have hh := gram_fill P P hp r hs 1
  simp only [gram_apply,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
  change ((fill P S).card:ℝ) = od r at hh
  rw [od_eq] at hh
  exact_mod_cast hh

omit [Fintype V] in
def glue (hp : Closed P S) (hq : Closed Q S) : PM V where
  toFun x := if x ∈ S then P x else Q x
  inv x := by
    by_cases hx : x ∈ S <;> simp [hx,hp.iff,hq.iff]
  ne x := by split <;> simp

omit [Fintype V] in
theorem glue_closed (hp : Closed P S) (hq : Closed Q S) : Closed (glue hp hq) S := by
  intro x hx
  simp [glue,hx,hp x hx]

def canonical (S : Finset V) := univ.filter (fun Q : PM V => Closed Q S)

/-- Restriction and gluing identify the canonical family with two independent re-pairings. -/
theorem canonical_size (hp : Closed P S) :
    (canonical S).card = (fill P S).card * (fill P Sᶜ).card := by
  rw [← card_product]
  symm
  let f := fun (p : PM V × PM V) (h : p ∈ fill P S ×ˢ fill P Sᶜ) =>
    glue (fill_closed hp (mem_product.mp h).1)
      (show Closed p.2 S by simpa using (fill_closed hp.compl (mem_product.mp h).2).compl)
  refine card_bij f (fun p h => mem_filter.mpr ⟨mem_univ _,glue_closed _ _⟩) ?_ ?_
  · intro p hp' q hq' he
    apply Prod.ext <;> apply pm_ext <;> intro x
    · by_cases hx : x ∈ S
      · simpa [f,glue,hx] using congrArg (fun R : PM V => R x) he
      · exact (mem_fill.mp (mem_product.mp hp').1 x hx).trans
          (mem_fill.mp (mem_product.mp hq').1 x hx).symm
    · by_cases hx : x ∈ S
      · have hn : x ∉ Sᶜ := by simpa using hx
        exact (mem_fill.mp (mem_product.mp hp').2 x hn).trans
          (mem_fill.mp (mem_product.mp hq').2 x hn).symm
      · simpa [f,glue,hx] using congrArg (fun R : PM V => R x) he
  · intro R hR
    have hr : Closed R S := (mem_filter.mp hR).2
    refine ⟨(glue hr hp,glue hp hr),mem_product.mpr ⟨mem_fill.mpr ?_,mem_fill.mpr ?_⟩,?_⟩
    · intro x hx; simp [glue,hx]
    · intro x hx; simp only [mem_compl,not_not] at hx; simp [glue,hx]
    · apply pm_ext
      intro x
      by_cases hx : x ∈ S <;> simp [f,glue,hx]

/-- Pair consecutive labels, starting with 0 and 1. -/
def adjacent (k : ℕ) : PM (Fin (2*k)) where
  toFun i := ⟨if i.val % 2 = 0 then i.val+1 else i.val-1,by split <;> omega⟩
  inv i := by apply Fin.ext; dsimp; split_ifs <;> omega
  ne i := by intro he; have := congrArg Fin.val he; dsimp at this; split_ifs at this <;> omega

def initial (k t : ℕ) : Finset (Fin (2*k)) := univ.filter fun i => i.val < 2*t

theorem initial_size {k t : ℕ} (ht : t ≤ k) : (initial k t).card = 2*t := by
  rw [← card_range (2*t)]
  refine card_bij (fun i _ => i.val) (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
    (fun _ _ _ _ he => Fin.ext he) ?_
  intro n hn
  have := mem_range.mp hn
  exact ⟨⟨n,by omega⟩,mem_filter.mpr ⟨mem_univ _,this⟩,rfl⟩

theorem adjacent_closed (k t : ℕ) : Closed (adjacent k) (initial k t) := by
  intro i hi
  have := (mem_filter.mp hi).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  dsimp [adjacent]
  split <;> omega

theorem attain {k t : ℕ} (ht : 2*t ≤ k) :
    (canonical (initial k t)).card = Nat.doubleFactorial (2*t-1) *
      Nat.doubleFactorial (2*k-2*t-1) := by
  have hp := adjacent_closed k t
  have hs := initial_size (by omega : t ≤ k)
  have hc : (initial k t)ᶜ.card = 2*(k-t) := by
    rw [card_compl,Fintype.card_fin,hs,Nat.mul_sub]
  rw [canonical_size hp,fill_size hp hs,fill_size hp.compl hc,Nat.mul_sub]

end Attain

/-! ## Transfer to permutations and prove the frozen statement -/

section Permutations
open Finset OMA.S_arxiv_2110_02175
open scoped Classical

def asPerm {V : Type} (P : PM V) : Equiv.Perm V := ⟨P,P,P.inv,P.inv⟩

theorem asPerm_injective {V : Type} : Function.Injective (asPerm (V := V)) :=
  fun _ _ h => pm_ext (fun x => congrArg (fun σ : Equiv.Perm V => σ x) h)

theorem asPerm_perfect {k : ℕ} (P : PM (Fin (2*k))) : IsPerfectMatching (asPerm P) :=
  ⟨Equiv.Perm.ext (fun x => P.inv x),P.ne⟩

theorem lift_family {k : ℕ} (F : Finset (Equiv.Perm (Fin (2*k))))
    (hF : ∀ σ ∈ F, IsPerfectMatching σ) :
    (univ.filter (fun P : PM (Fin (2*k)) => asPerm P ∈ F)).card = F.card := by
  refine card_bij (fun P _ => asPerm P) (fun _ h => (mem_filter.mp h).2)
    (fun _ _ _ _ h => asPerm_injective h) ?_
  intro σ hσ
  have hh := hF σ hσ
  let P : PM (Fin (2*k)) :=
    ⟨σ,fun x => congrArg (fun τ : Equiv.Perm (Fin (2*k)) => τ x) hh.1,hh.2⟩
  have he : asPerm P = σ := Equiv.Perm.ext fun _ => rfl
  exact ⟨P,mem_filter.mpr ⟨mem_univ _,he.symm ▸ hσ⟩,he⟩

/-- The full frozen statement, including attainment and the case t = 1. -/
theorem shirazi :
    ∀ t k : ℕ, 1 ≤ t → 2 * t ≤ k →
      IsGreatest
        {m : ℕ | ∃ F : Finset (Equiv.Perm (Fin (2 * k))),
          (∀ σ ∈ F, IsPerfectMatching σ) ∧
          (∀ σ ∈ F, ∀ τ ∈ F, SetwiseIntersecting t σ τ) ∧ F.card = m}
        (Nat.doubleFactorial (2 * t - 1) * Nat.doubleFactorial (2 * k - 2 * t - 1)) := by
  intro t k ht1 ht
  constructor
  · refine ⟨(canonical (initial k t)).image asPerm,?_,?_,?_⟩
    · intro σ hσ
      obtain ⟨P,_,rfl⟩ := mem_image.mp hσ
      exact asPerm_perfect P
    · intro σ hσ τ hτ
      obtain ⟨P,hP,rfl⟩ := mem_image.mp hσ
      obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hτ
      exact ⟨initial k t,initial_size (by omega),(mem_filter.mp hP).2,(mem_filter.mp hQ).2⟩
    · rw [card_image_of_injective _ asPerm_injective,attain ht]
  · rintro m ⟨F,hF,hpair,rfl⟩
    let G := univ.filter (fun P : PM (Fin (2*k)) => asPerm P ∈ F)
    have hh := upper (Fintype.card_fin (2*k)) ht1 ht G
      (fun P hP Q hQ => hpair _ (mem_filter.mp hP).2 _ (mem_filter.mp hQ).2)
    unfold G bound at hh
    rw [lift_family F hF,od_eq,od_eq,Nat.mul_sub] at hh
    exact_mod_cast hh

end Permutations

end SM

end

/- inlined SetwiseMatchingsSubmission -/
theorem OMA.solution : type_of% @OMA.S_arxiv_2110_02175.main := SM.shirazi
