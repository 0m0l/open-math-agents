import FormalConjectures.ErdosProblems.«1171»
import Mathlib

/-!
# Erdos Problem 1171: omega_1^2 -> (omega_1 * omega, 3, ..., 3)^2_(k+1) for every finite k

Own formalization from scratch against Mathlib. Mathematical sources (ideas only, credited):
W. Howe, G. Huffman, J. Kohlmeyer, L. Kruer, A finite-color partition relation for omega_1^2,
hexagon 2611.00584v1 (Sections 2 and 3), and the forcing-free marking induction of ChanTinPing
(ground-proof.md), which replaces Sections 4 and 5 of the preprint.

Points are pairs (row, column) in W x W, where W is any well-order that is uncountable and has
countable initial segments (a copy of omega_1).
-/

open Cardinal Set Ordinal

namespace E1171

universe u v w

/-- Initial segments are countable. -/
class CountableIio (W : Type u) [Preorder W] : Prop where
  countable_Iio : ∀ a : W, (Iio a).Countable

section Core

variable {W : Type u} [LinearOrder W] [WellFoundedLT W] [Uncountable W] [CountableIio W]

/-- The set `S` lies in row `a`. -/
def InRow (S : Set (W × W)) (a : W) : Prop := ∀ p ∈ S, p.1 = a

/-- Rows in which `Y` is uncountable. -/
def thickRows (Y : Set (W × W)) : Set W := {a | ¬ {p ∈ Y | p.1 = a}.Countable}

/-- A full set has uncountably many thick rows. -/
def Full (Y : Set (W × W)) : Prop := ¬ (thickRows Y).Countable

/-- A stock: uncountable slices in strictly increasing rows. -/
structure IsStock (S : ℕ → Set (W × W)) (r : ℕ → W) : Prop where
  mono : StrictMono r
  row : ∀ n, InRow (S n) (r n)
  thick : ∀ n, ¬ (S n).Countable

variable {k : ℕ}

/-- `A` is homogeneous in colour zero. -/
def ZeroOn (c : Sym2 (W × W) → Fin (k + 1)) (A : Set (W × W)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c s(x, y) = 0

/-- There is a colour-zero stock. -/
def HasZeroStock (c : Sym2 (W × W) → Fin (k + 1)) : Prop :=
  ∃ S r, IsStock S r ∧ ZeroOn c (⋃ n, S n)

/-- No monochromatic triangle in a positive colour. -/
def NoTri (c : Sym2 (W × W) → Fin (k + 1)) : Prop :=
  ∀ x y z : W × W, x ≠ y → x ≠ z → y ≠ z → c s(x, y) ≠ 0 →
    c s(x, z) = c s(x, y) → c s(y, z) = c s(x, y) → False

/-- Nested colouring: a positive edge from `(a, α)` to `(b, β)` with `a ≤ b` has `a < b < β < α`. -/
def Nested (c : Sym2 (W × W) → Fin (k + 1)) : Prop :=
  ∀ x y : W × W, x.1 ≤ y.1 → c s(x, y) ≠ 0 → x.1 < y.1 ∧ y.1 < y.2 ∧ y.2 < x.2

/-- Keep the nested positive edges, recolour the others with zero. -/
def nestify (c : Sym2 (W × W) → Fin (k + 1)) : Sym2 (W × W) → Fin (k + 1) :=
  Sym2.lift ⟨fun x y => if (x.1 < y.1 ∧ y.1 < y.2 ∧ y.2 < x.2) ∨ (y.1 < x.1 ∧ x.1 < x.2 ∧ x.2 < y.2)
    then c s(x, y) else 0, by
      intro x y
      dsimp only
      by_cases h : (x.1 < y.1 ∧ y.1 < y.2 ∧ y.2 < x.2) ∨ (y.1 < x.1 ∧ x.1 < x.2 ∧ x.2 < y.2)
      · have h' : (y.1 < x.1 ∧ x.1 < x.2 ∧ x.2 < y.2) ∨ (x.1 < y.1 ∧ y.1 < y.2 ∧ y.2 < x.2) :=
          h.symm
        rw [if_pos h, if_pos h', Sym2.eq_swap]
      · have h' : ¬ ((y.1 < x.1 ∧ x.1 < x.2 ∧ x.2 < y.2) ∨ (x.1 < y.1 ∧ y.1 < y.2 ∧ y.2 < x.2)) :=
          fun h'' => h h''.symm
        rw [if_neg h, if_neg h']⟩


/-! ## L4: a full set with backward incidence -/

/-- `X` is full, and for every uncountable slice `U ⊆ X` in row `a`, the later points of `X`
with only countably many positive neighbours in `U` form a set that is not full. -/
def GoodX (c : Sym2 (W × W) → Fin (k + 1)) (X : Set (W × W)) : Prop :=
  Full X ∧ ∀ (U : Set (W × W)) (a : W), InRow U a → ¬ U.Countable → U ⊆ X →
    ¬ Full {y ∈ X | a < y.1 ∧ {x ∈ U | c s(x, y) ≠ 0}.Countable}

/-! ## L5: marking data -/

/-- Labels. -/
abbrev Lab := List ℕ × ℕ

/-- Marking data on a reservoir `Y`, relative to the set `X` of test points. -/
structure Data (c : Sym2 (W × W) → Fin (k + 1)) (X Y : Set (W × W)) where
  D : Set Lab
  S : Lab → Set (W × W)
  rho : Lab → W
  cut : W
  J : Set (Set Lab)
  L : Finset (Fin (k + 1))
  sub : ∀ a ∈ D, S a ⊆ Y
  row : ∀ a ∈ D, InRow (S a) (rho a)
  thick : ∀ a ∈ D, ¬ (S a).Countable
  below : ∀ a ∈ D, rho a ≤ cut
  J_mono : ∀ E ∈ J, ∀ E', E' ⊆ E → E' ∈ J
  J_union : ∀ E ∈ J, ∀ E' ∈ J, E ∪ E' ∈ J
  J_fin : ∀ E : Set Lab, E.Finite → E ∈ J
  J_proper : D ∉ J
  L_pos : (0 : Fin (k + 1)) ∉ L
  mark : ∀ l ∈ L, ∀ y ∈ X, cut < y.1 →
    {a ∈ D | ¬ {x ∈ S a | c s(x, y) = l}.Countable} ∈ J

/-- Data with at least `r` marked colours. -/
def HasData (c : Sym2 (W × W) → Fin (k + 1)) (X Y : Set (W × W)) (r : ℕ) : Prop :=
  ∃ d : Data c X Y, r ≤ d.L.card


/-! ## L1: free sets (thinning) -/

theorem infinite_of_uncountable : Infinite W := by
  by_contra h
  rw [not_infinite_iff_finite] at h
  exact not_countable_univ (Set.toFinite (univ : Set W)).countable

theorem exists_slot {I : Type v} [Nonempty I] (j : I → W) (hj : Function.Injective j) :
    ∃ slot : W → I, ∀ i, ¬ (slot ⁻¹' {i}).Countable := by
  classical
  haveI : Infinite W := infinite_of_uncountable
  have hc : #(W × W) = #W := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self (Cardinal.aleph0_le_mk W)]
  obtain ⟨e⟩ := Cardinal.eq.1 hc
  obtain ⟨i0⟩ := ‹Nonempty I›
  let slot : W → I := fun ξ =>
    if h : ∃ i, j i = (e.symm ξ).1 then Classical.choose h else i0
  refine ⟨slot, fun i hi => ?_⟩
  let f : W → W := fun w => e (j i, w)
  have hinj : Function.Injective f := by
    intro a b h
    have := e.injective h
    simp only [Prod.mk.injEq, true_and] at this
    exact this
  have hall : ∀ w, slot (f w) = i := by
    intro w
    have hex : ∃ i', j i' = (e.symm (f w)).1 := ⟨i, by simp [f]⟩
    simp only [slot, dif_pos hex]
    apply hj
    rw [Classical.choose_spec hex]
    simp [f]
  apply not_countable_univ (α := W)
  refine (hi.preimage hinj).mono ?_
  intro w _
  exact hall w

theorem free_set {V : Type v} {I : Type w} (slot : W → I) (hslot : ∀ i, ¬ (slot ⁻¹' {i}).Countable)
    (U : I → Set V) (hU : ∀ i, ¬ (U i).Countable) (F : I × V → I × V → Prop)
    (hF : ∀ p : I × V, ∀ j, {y | y ∈ U j ∧ (F p (j, y) ∨ F (j, y) p)}.Countable) :
    ∃ U' : I → Set V, (∀ i, U' i ⊆ U i) ∧ (∀ i, ¬ (U' i).Countable) ∧
      ∀ i j x y, x ∈ U' i → y ∈ U' j → (i, x) ≠ (j, y) → ¬ F (i, x) (j, y) := by
  classical
  let excl : (ξ : W) → (∀ η : W, η < ξ → V) → Set V := fun ξ g =>
    ⋃ η : Iio ξ, ({g η.1 η.2} ∪
      {y | y ∈ U (slot ξ) ∧ (F (slot η.1, g η.1 η.2) (slot ξ, y) ∨ F (slot ξ, y) (slot η.1, g η.1 η.2))})
  have hexcl : ∀ ξ g, (excl ξ g).Countable := by
    intro ξ g
    haveI := (CountableIio.countable_Iio ξ).to_subtype
    exact countable_iUnion fun η => (countable_singleton _).union (hF _ _)
  have hpick : ∀ ξ g, ∃ x, x ∈ U (slot ξ) ∧ x ∉ excl ξ g := by
    intro ξ g
    by_contra h
    push_neg at h
    exact hU (slot ξ) ((hexcl ξ g).mono fun x hx => h x hx)
  let x : W → V := (wellFounded_lt (α := W)).fix (fun ξ g => Classical.choose (hpick ξ g))
  have hxdef : ∀ ξ, x ξ = Classical.choose (hpick ξ (fun η _ => x η)) := fun ξ =>
    WellFounded.fix_eq _ _ _
  have hx : ∀ ξ, x ξ ∈ U (slot ξ) ∧ x ξ ∉ excl ξ (fun η _ => x η) := by
    intro ξ
    obtain ⟨h1, h2⟩ := Classical.choose_spec (hpick ξ (fun η _ => x η))
    rw [← hxdef ξ] at h1 h2
    exact ⟨h1, h2⟩
  have hlt : ∀ η ξ, η < ξ → x ξ ≠ x η ∧ ¬ F (slot η, x η) (slot ξ, x ξ) ∧
      ¬ F (slot ξ, x ξ) (slot η, x η) := by
    intro η ξ h
    have hn := (hx ξ).2
    refine ⟨fun he => hn (mem_iUnion.2 ⟨⟨η, h⟩, Or.inl he⟩), fun hf => ?_, fun hf => ?_⟩
    · exact hn (mem_iUnion.2 ⟨⟨η, h⟩, Or.inr ⟨(hx ξ).1, Or.inl hf⟩⟩)
    · exact hn (mem_iUnion.2 ⟨⟨η, h⟩, Or.inr ⟨(hx ξ).1, Or.inr hf⟩⟩)
  have hinj : Function.Injective x := by
    intro a b h
    by_contra hab
    rcases lt_or_gt_of_ne hab with h' | h'
    · exact (hlt a b h').1 h.symm
    · exact (hlt b a h').1 h
  refine ⟨fun i => x '' (slot ⁻¹' {i}), ?_, ?_, ?_⟩
  · rintro i _ ⟨ξ, hξ, rfl⟩
    have : slot ξ = i := hξ
    rw [← this]
    exact (hx ξ).1
  · intro i hc
    apply hslot i
    refine (hc.preimage hinj).mono ?_
    intro ξ hξ
    exact ⟨ξ, hξ, rfl⟩
  · rintro i j _ _ ⟨ξ, hξ, rfl⟩ ⟨η, hη, rfl⟩ hne
    have hξ' : slot ξ = i := hξ
    have hη' : slot η = j := hη
    subst hξ' hη'
    rcases lt_trichotomy ξ η with h | h | h
    · exact (hlt ξ η h).2.1
    · subst h
      exact absurd rfl hne
    · exact (hlt η ξ h).2.2

/-! ## Helpers: countability and full sets -/

theorem countable_Iic' (b : W) : (Iic b).Countable := by
  rw [← Iio_insert]
  exact (CountableIio.countable_Iio b).insert b

theorem countable_row_lt (a b : W) : {p : W × W | p.1 = a ∧ p.2 < b}.Countable := by
  refine ((countable_singleton a).prod (CountableIio.countable_Iio b)).mono ?_
  rintro ⟨p1, p2⟩ ⟨h1, h2⟩
  exact ⟨h1, h2⟩

theorem countable_row_le (a b : W) : {p : W × W | p.1 = a ∧ p.2 ≤ b}.Countable := by
  refine ((countable_singleton a).prod (countable_Iic' b)).mono ?_
  rintro ⟨p1, p2⟩ ⟨h1, h2⟩
  exact ⟨h1, h2⟩

theorem exists_not_mem_of_countable (s : Set W) (hs : s.Countable) : ∃ a, a ∉ s := by
  by_contra h
  push_neg at h
  have : (univ : Set W).Countable := hs.mono fun a _ => h a
  exact not_countable_univ this

theorem bounded_of_countable (s : Set W) (hs : s.Countable) : ∃ g, ∀ x ∈ s, x ≤ g := by
  by_contra h
  push_neg at h
  have hu : (univ : Set W) ⊆ ⋃ x ∈ s, Iio x := by
    intro g _
    obtain ⟨x, hx, hgx⟩ := h g
    exact mem_biUnion hx hgx
  exact not_countable_univ ((hs.biUnion fun x _ => CountableIio.countable_Iio x).mono hu)

theorem full_mono {Y Y' : Set (W × W)} (h : Y ⊆ Y') (hY : Full Y) : Full Y' := by
  intro hc
  apply hY
  refine hc.mono ?_
  intro a ha ha'
  have hsub : {p ∈ Y | p.1 = a} ⊆ {p ∈ Y' | p.1 = a} := fun p hp => ⟨h hp.1, hp.2⟩
  exact ha (ha'.mono hsub)

theorem full_nonempty {Y : Set (W × W)} (hY : Full Y) : Y.Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  apply hY
  refine countable_empty.mono ?_
  intro a ha
  apply ha
  simp [h]

theorem full_tail {Y : Set (W × W)} (hY : Full Y) (g : W) : Full {y ∈ Y | g < y.1} := by
  intro hc
  apply hY
  refine (hc.union (countable_Iic' g)).mono ?_
  intro a ha
  by_cases hga : g < a
  · left
    intro ha'
    apply ha
    refine ha'.mono ?_
    intro p hp
    exact ⟨⟨hp.1, hp.2 ▸ hga⟩, hp.2⟩
  · right
    exact not_lt.1 hga

theorem full_diff {Y N : Set (W × W)} (hY : Full Y) (hN : ¬ Full N) : Full (Y \ N) := by
  intro hc
  apply hY
  rw [Full, not_not] at hN
  refine (hc.union hN).mono ?_
  intro a ha
  by_contra hb
  simp only [mem_union, not_or] at hb
  apply ha
  have h1 : {p ∈ Y \ N | p.1 = a}.Countable := by
    have := hb.1
    simp only [thickRows, mem_setOf_eq, not_not] at this
    exact this
  have h2 : {p ∈ N | p.1 = a}.Countable := by
    have := hb.2
    simp only [thickRows, mem_setOf_eq, not_not] at this
    exact this
  refine (h1.union h2).mono ?_
  intro p hp
  by_cases hpN : p ∈ N
  · exact Or.inr ⟨hpN, hp.2⟩
  · exact Or.inl ⟨⟨hp.1, hpN⟩, hp.2⟩

theorem not_full_iUnion {ι : Type*} [Countable ι] (N : ι → Set (W × W)) (h : ∀ i, ¬ Full (N i)) :
    ¬ Full (⋃ i, N i) := by
  simp only [Full, not_not] at h ⊢
  refine (countable_iUnion h).mono ?_
  intro a ha
  by_contra hb
  simp only [mem_iUnion, not_exists] at hb
  apply ha
  have hi : ∀ i, {p ∈ N i | p.1 = a}.Countable := by
    intro i
    have := hb i
    simp only [thickRows, mem_setOf_eq, not_not] at this
    exact this
  refine (countable_iUnion hi).mono ?_
  rintro p ⟨hp, hpa⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hp
  exact mem_iUnion.2 ⟨i, hi, hpa⟩

theorem exists_mem_full_avoid {Y N : Set (W × W)} (hY : Full Y) (hN : ¬ Full N) (g : W) :
    ∃ y ∈ Y, g < y.1 ∧ y ∉ N := by
  obtain ⟨y, hy⟩ := full_nonempty (full_diff (full_tail hY g) hN)
  exact ⟨y, hy.1.1, hy.1.2, hy.2⟩

theorem exists_pos_color {k : ℕ} (c : Sym2 (W × W) → Fin (k + 1)) (U : Set (W × W)) (y : W × W)
    (h : ¬ {x ∈ U | c s(x, y) ≠ 0}.Countable) :
    ∃ l : Fin (k + 1), l ≠ 0 ∧ ¬ {x ∈ U | c s(x, y) = l}.Countable := by
  by_contra hno
  push_neg at hno
  apply h
  have hsub : {x ∈ U | c s(x, y) ≠ 0} ⊆
      ⋃ l ∈ ({l | l ≠ 0} : Set (Fin (k + 1))), {x ∈ U | c s(x, y) = l} := by
    intro x hx
    exact mem_biUnion hx.2 ⟨hx.1, rfl⟩
  exact ((Set.toFinite _).countable.biUnion fun l hl => hno l hl).mono hsub


/-! ## Marking data: finite unions, mark sets, child reservoirs, finite tests -/

section DataFacts

variable {k : ℕ} {c : Sym2 (W × W) → Fin (k + 1)} {X Y : Set (W × W)}

theorem Data.empty_mem (d : Data c X Y) : (∅ : Set Lab) ∈ d.J := d.J_fin ∅ finite_empty

theorem Data.biUnion_mem (d : Data c X Y) {β : Type*} (s : Finset β) (f : β → Set Lab)
    (h : ∀ b ∈ s, f b ∈ d.J) : (⋃ b ∈ s, f b) ∈ d.J := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using d.empty_mem
  | insert b s hb ih =>
    rw [Finset.set_biUnion_insert]
    exact d.J_union _ (h b (Finset.mem_insert_self b s)) _
      (ih fun b' hb' => h b' (Finset.mem_insert_of_mem hb'))

/-- Labels whose `l`-fibre at `y` is uncountable. -/
def markSet (d : Data c X Y) (l : Fin (k + 1)) (y : W × W) : Set Lab :=
  {a ∈ d.D | ¬ {x ∈ d.S a | c s(x, y) = l}.Countable}

/-- The child reservoir of label `a`. -/
def childRes (d : Data c X Y) (a : Lab) : Set (W × W) :=
  {y ∈ Y | d.cut < y.1 ∧ ∀ l ∈ d.L, {x ∈ d.S a | c s(x, y) = l}.Countable}

theorem childRes_sub (d : Data c X Y) (a : Lab) : childRes d a ⊆ Y := fun _ hy => hy.1

theorem claimT (hX : GoodX c X) (hYX : Y ⊆ X) (hY : Full Y) (d : Data c X Y)
    (F : Finset (W × W)) (hF : ∀ z ∈ F, z ∈ X ∧ d.cut < z.1) :
    ∃ a ∈ d.D, Full (childRes d a) ∧
      ∀ z ∈ F, ∀ l ∈ d.L, {x ∈ d.S a | c s(x, z) = l}.Countable := by
  classical
  let N : Set (W × W) := ⋃ a : {a : Lab // a ∈ d.D ∧ ¬ Full (childRes d a)}, childRes d a.1
  have hN : ¬ Full N := not_full_iUnion _ fun a => a.2.2
  obtain ⟨y, hyY, hyc, hyN⟩ := exists_mem_full_avoid hY hN d.cut
  have hyX := hYX hyY
  let M : Set Lab := (⋃ l ∈ d.L, markSet d l y) ∪ ⋃ z ∈ F, ⋃ l ∈ d.L, markSet d l z
  have hM : M ∈ d.J := d.J_union _ (d.biUnion_mem _ _ fun l hl => d.mark l hl y hyX hyc) _
      (d.biUnion_mem _ _ fun z hz => d.biUnion_mem _ _ fun l hl =>
        d.mark l hl z (hF z hz).1 (hF z hz).2)
  obtain ⟨a, haD, haM⟩ : ∃ a ∈ d.D, a ∉ M := by
    by_contra h
    push_neg at h
    exact d.J_proper (d.J_mono M hM d.D h)
  have hfib : ∀ z l, a ∉ markSet d l z → {x ∈ d.S a | c s(x, z) = l}.Countable := by
    intro z l h
    by_contra h'
    exact h ⟨haD, h'⟩
  have hyC : y ∈ childRes d a :=
    ⟨hyY, hyc, fun l hl => hfib y l fun h => haM (Or.inl (mem_iUnion₂.2 ⟨l, hl, h⟩))⟩
  refine ⟨a, haD, ?_, ?_⟩
  · by_contra hnf
    exact hyN (mem_iUnion.2 ⟨⟨a, haD, hnf⟩, hyC⟩)
  · intro z hz l hl
    exact hfib z l fun h => haM (Or.inr (mem_iUnion₂.2 ⟨z, hz, mem_iUnion₂.2 ⟨l, hl, h⟩⟩))

end DataFacts

/-! ## The candidate family and the marking upgrade -/

/-- A countable family of slices with a strict comparability order, as produced by the
reservoir tree. -/
structure CandFam {k : ℕ} (c : Sym2 (W × W) → Fin (k + 1)) (X Y : Set (W × W)) where
  lt : Lab → Lab → Prop
  lt_irrefl : ∀ a, ¬ lt a a
  Cand : Set Lab
  slc : Lab → Set (W × W)
  rowOf : Lab → W
  top : W
  L : Finset (Fin (k + 1))
  L_pos : (0 : Fin (k + 1)) ∉ L
  row : ∀ a ∈ Cand, InRow (slc a) (rowOf a)
  thick : ∀ a ∈ Cand, ¬ (slc a).Countable
  sub : ∀ a ∈ Cand, slc a ⊆ Y
  below : ∀ a ∈ Cand, rowOf a ≤ top
  row_lt : ∀ a ∈ Cand, ∀ b ∈ Cand, lt a b → rowOf a < rowOf b
  back : ∀ a ∈ Cand, ∀ b ∈ Cand, lt a b → ∀ y ∈ slc b, ∀ l ∈ L,
    {x ∈ slc a | c s(x, y) = l}.Countable
  chain : ∀ F : Finset (W × W), (∀ z ∈ F, z ∈ X ∧ top < z.1) → ∃ f : ℕ → Lab,
    (∀ m n, m < n → lt (f m) (f n)) ∧ (∀ n, f n ∈ Cand) ∧
    ∀ n, ∀ z ∈ F, ∀ l ∈ L, {x ∈ slc (f n) | c s(x, z) = l}.Countable

theorem nested_same_row {k : ℕ} {c : Sym2 (W × W) → Fin (k + 1)} (hn : Nested c) (x y : W × W)
    (h : x.1 = y.1) : c s(x, y) = 0 := by
  by_contra h0
  exact lt_irrefl _ (h ▸ (hn x y h.le h0).1)

theorem nested_forward {k : ℕ} {c : Sym2 (W × W) → Fin (k + 1)} (hn : Nested c) (x : W × W)
    (T : Set (W × W)) (b : W) (hT : InRow T b) (hb : x.1 < b) :
    {y ∈ T | c s(x, y) ≠ 0}.Countable := by
  refine (countable_row_lt b x.2).mono ?_
  rintro y ⟨hyT, hy⟩
  have hyb := hT y hyT
  exact ⟨hyb, (hn x y (hyb ▸ hb).le hy).2.2⟩

/-- Chains for a relation. -/
def ChainIn (lt : Lab → Lab → Prop) (E : Set Lab) : Prop :=
  ∃ f : ℕ → Lab, (∀ m n, m < n → lt (f m) (f n)) ∧ ∀ n, f n ∈ E

theorem chainIn_union (lt : Lab → Lab → Prop) (E E' : Set Lab) (h : ChainIn lt (E ∪ E')) :
    ChainIn lt E ∨ ChainIn lt E' := by
  obtain ⟨f, hf, hfE⟩ := h
  have sub : ∀ A : Set ℕ, A.Infinite → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, φ n ∈ A := by
    intro A hA
    exact ⟨Nat.nth (· ∈ A), Nat.nth_strictMono hA, fun n => Nat.nth_mem_of_infinite hA n⟩
  by_cases hA : {n | f n ∈ E}.Infinite
  · obtain ⟨φ, hφ, hφA⟩ := sub _ hA
    exact Or.inl ⟨f ∘ φ, fun m n h => hf _ _ (hφ h), hφA⟩
  · have hB : {n | f n ∈ E'}.Infinite := by
      have hc : {n | f n ∈ E}ᶜ.Infinite := (Set.not_infinite.1 hA).infinite_compl
      refine hc.mono ?_
      intro n hn
      rcases hfE n with h | h
      · exact absurd h hn
      · exact h
    obtain ⟨φ, hφ, hφB⟩ := sub _ hB
    exact Or.inr ⟨f ∘ φ, fun m n h => hf _ _ (hφ h), hφB⟩

theorem not_chainIn_finite (lt : Lab → Lab → Prop) (hirr : ∀ a, ¬ lt a a) (E : Set Lab)
    (hE : E.Finite) : ¬ ChainIn lt E := by
  rintro ⟨f, hf, hfE⟩
  have hinj : Function.Injective f := by
    intro m n h
    by_contra hmn
    rcases Nat.lt_or_gt_of_ne hmn with h' | h'
    · exact hirr _ (h ▸ hf m n h')
    · exact hirr _ (h ▸ hf n m h')
  exact Set.infinite_range_of_injective hinj (hE.subset (range_subset_iff.2 hfE))

theorem upgrade {k : ℕ} {c : Sym2 (W × W) → Fin (k + 1)} {X Y : Set (W × W)} (hn : Nested c)
    (ht : NoTri c) (hz : ¬ HasZeroStock c) (fam : CandFam c X Y) :
    HasData c X Y (fam.L.card + 1) := by
  classical
  haveI : Infinite W := infinite_of_uncountable
  obtain ⟨f0, -, hf0, -⟩ := fam.chain ∅ (by simp)
  -- thinning
  let I := {a : Lab // a ∈ fam.Cand}
  haveI : Nonempty I := ⟨⟨f0 0, hf0 0⟩⟩
  obtain ⟨slot, hslot⟩ := exists_slot (W := W)
    (fun i : I => Infinite.natEmbedding W (Encodable.encode i.1))
    (fun i j h => Subtype.ext (Encodable.encode_injective ((Infinite.natEmbedding W).injective h)))
  let F : I × (W × W) → I × (W × W) → Prop := fun p q =>
    p.2 ∈ fam.slc p.1.1 ∧ q.2 ∈ fam.slc q.1.1 ∧ (fam.lt p.1.1 q.1.1 ∨ fam.lt q.1.1 p.1.1) ∧
      c s(p.2, q.2) ∈ fam.L
  have hF : ∀ (p : I × (W × W)) (j : I),
      {y | y ∈ fam.slc j.1 ∧ (F p (j, y) ∨ F (j, y) p)}.Countable := by
    rintro ⟨i, x⟩ j
    by_cases hx : x ∈ fam.slc i.1
    · have hcol : ∀ y, y ∈ fam.slc j.1 → (F (i, x) (j, y) ∨ F (j, y) (i, x)) →
          c s(x, y) ∈ fam.L ∧ (fam.lt i.1 j.1 ∨ fam.lt j.1 i.1) := by
        intro y _ hF'
        rcases hF' with h | h
        · exact ⟨h.2.2.2, h.2.2.1⟩
        · rw [Sym2.eq_swap]
          exact ⟨h.2.2.2, h.2.2.1.symm⟩
      by_cases hij : fam.lt i.1 j.1
      · refine (nested_forward hn x _ _ (fam.row j.1 j.2)
            ((fam.row i.1 i.2 x hx) ▸ fam.row_lt i.1 i.2 j.1 j.2 hij)).mono ?_
        rintro y ⟨hy, hF'⟩
        exact ⟨hy, fun h0 => fam.L_pos (h0 ▸ (hcol y hy hF').1)⟩
      · by_cases hji : fam.lt j.1 i.1
        · refine ((Set.toFinite (fam.L : Set (Fin (k + 1)))).countable.biUnion
            fun l hl => fam.back j.1 j.2 i.1 i.2 hji x hx l hl).mono ?_
          rintro y ⟨hy, hF'⟩
          refine mem_iUnion₂.2 ⟨c s(x, y), (hcol y hy hF').1, hy, ?_⟩
          rw [Sym2.eq_swap]
        · refine countable_empty.mono ?_
          rintro y ⟨hy, hF'⟩
          rcases (hcol y hy hF').2 with h | h
          · exact hij h
          · exact hji h
    · refine countable_empty.mono ?_
      rintro y ⟨-, h | h⟩
      · exact hx h.1
      · exact hx h.2.1
  obtain ⟨T', hT'sub, hT'thick, hT'free⟩ := free_set slot hslot (fun i : I => fam.slc i.1)
    (fun i => fam.thick i.1 i.2) F hF
  let T'' : Lab → Set (W × W) := fun a => if h : a ∈ fam.Cand then T' ⟨a, h⟩ else ∅
  have T''sub : ∀ a ∈ fam.Cand, T'' a ⊆ fam.slc a := by
    intro a ha
    simp only [T'', dif_pos ha]
    exact hT'sub ⟨a, ha⟩
  have T''thick : ∀ a ∈ fam.Cand, ¬ (T'' a).Countable := by
    intro a ha
    simp only [T'', dif_pos ha]
    exact hT'thick ⟨a, ha⟩
  have T''free : ∀ a ∈ fam.Cand, ∀ b ∈ fam.Cand, fam.lt a b → ∀ x ∈ T'' a, ∀ y ∈ T'' b,
      c s(x, y) ∉ fam.L := by
    intro a ha b hb hab x hx y hy hL
    simp only [T'', dif_pos ha, dif_pos hb] at hx hy
    have hne : ((⟨a, ha⟩ : I), x) ≠ ((⟨b, hb⟩ : I), y) := by
      intro h
      have hab' : a = b := congrArg (fun q : I × (W × W) => q.1.1) h
      rw [hab'] at hab
      exact fam.lt_irrefl b hab
    exact hT'free _ _ x y hx hy hne ⟨hT'sub _ hx, hT'sub _ hy, Or.inl hab, hL⟩
  -- the chain ideal
  let markT : Fin (k + 1) → W × W → Set Lab := fun l y =>
    {a ∈ fam.Cand | ¬ {x ∈ T'' a | c s(x, y) = l}.Countable}
  let J : Set (Set Lab) := {E | ∃ C, ¬ ChainIn fam.lt C ∧ ∃ G : Finset (Fin (k + 1) × (W × W)),
    (∀ g ∈ G, g.1 ∈ fam.L ∧ g.2 ∈ X ∧ fam.top < g.2.1) ∧ E ⊆ C ∪ ⋃ g ∈ G, markT g.1 g.2}
  have J_mono : ∀ E ∈ J, ∀ E', E' ⊆ E → E' ∈ J := by
    rintro E ⟨C, hC, G, hG, hE⟩ E' hE'
    exact ⟨C, hC, G, hG, hE'.trans hE⟩
  have J_union : ∀ E ∈ J, ∀ E' ∈ J, E ∪ E' ∈ J := by
    rintro E ⟨C, hC, G, hG, hE⟩ E' ⟨C', hC', G', hG', hE'⟩
    refine ⟨C ∪ C', fun h => (chainIn_union _ _ _ h).elim hC hC', G ∪ G', ?_, ?_⟩
    · intro g hg
      rcases Finset.mem_union.1 hg with h | h
      · exact hG g h
      · exact hG' g h
    · rw [Finset.set_biUnion_union]
      intro a ha
      rcases ha with ha | ha
      · rcases hE ha with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
      · rcases hE' ha with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)
  have J_fin : ∀ E : Set Lab, E.Finite → E ∈ J := by
    intro E hE
    exact ⟨E, not_chainIn_finite _ fam.lt_irrefl E hE, ∅, by simp, fun a ha => Or.inl ha⟩
  have J_cand : fam.Cand ∉ J := by
    rintro ⟨C, hC, G, hG, hE⟩
    obtain ⟨f, hf, hfC, hfib⟩ := fam.chain (G.image Prod.snd) (by
      intro z hz
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hz
      exact (hG g hg).2)
    apply hC
    refine ⟨f, hf, fun n => ?_⟩
    rcases hE (hfC n) with h | h
    · exact h
    · exfalso
      obtain ⟨g, hg, hgm⟩ := mem_iUnion₂.1 h
      apply hgm.2
      refine (hfib n g.2 (Finset.mem_image_of_mem _ hg) g.1 (hG g hg).1).mono ?_
      intro x hx
      exact ⟨T''sub _ (hfC n) hx.1, hx.2⟩
  -- minimal palette
  let pal : Set Lab → (Lab → Set (W × W)) → Finset (Fin (k + 1)) := fun Sg T =>
    Finset.univ.filter fun p => p ≠ 0 ∧ ∃ a ∈ Sg, ∃ b ∈ Sg, fam.lt a b ∧
      ∃ x ∈ T a, ∃ y ∈ T b, c s(x, y) = p
  let Good : Set Lab → (Lab → Set (W × W)) → Prop := fun Sg T =>
    Sg ⊆ fam.Cand ∧ Sg ∉ J ∧ ∀ a ∈ Sg, T a ⊆ T'' a ∧ ¬ (T a).Countable
  have hex : ∃ n, ∃ Sg T, Good Sg T ∧ (pal Sg T).card = n :=
    ⟨_, fam.Cand, T'', ⟨subset_rfl, J_cand, fun a ha => ⟨subset_rfl, T''thick a ha⟩⟩, rfl⟩
  obtain ⟨Sg, T, ⟨hSgC, hSgJ, hT⟩, hcard⟩ := Nat.find_spec hex
  have hmin : ∀ Sg' T', Good Sg' T' → Nat.find hex ≤ (pal Sg' T').card :=
    fun Sg' T' h => Nat.find_min' hex ⟨Sg', T', h, rfl⟩
  have hrow : ∀ a ∈ Sg, ∀ x ∈ T a, x.1 = fam.rowOf a := fun a ha x hx =>
    fam.row a (hSgC ha) x (T''sub a (hSgC ha) ((hT a ha).1 hx))
  have hP : (pal Sg T).Nonempty := by
    by_contra hP
    rw [Finset.not_nonempty_iff_eq_empty] at hP
    have hch : ChainIn fam.lt Sg := by
      by_contra hno
      exact hSgJ ⟨Sg, hno, ∅, by simp, fun a ha => Or.inl ha⟩
    obtain ⟨f, hf, hfS⟩ := hch
    apply hz
    refine ⟨fun n => T (f n), fun n => fam.rowOf (f n), ⟨?_, ?_, ?_⟩, ?_⟩
    · intro m n hmn
      exact fam.row_lt _ (hSgC (hfS m)) _ (hSgC (hfS n)) (hf m n hmn)
    · intro n x hx
      exact hrow _ (hfS n) x hx
    · intro n
      exact (hT _ (hfS n)).2
    · intro x hx y hy hxy
      obtain ⟨m, hm⟩ := mem_iUnion.1 hx
      obtain ⟨n, hn'⟩ := mem_iUnion.1 hy
      have key : ∀ i j, i < j → ∀ u ∈ T (f i), ∀ v ∈ T (f j), c s(u, v) = 0 := by
        intro i j hij u hu v hv
        by_contra h0
        have hmem : c s(u, v) ∈ pal Sg T := by
          simp only [pal, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨h0, f i, hfS i, f j, hfS j, hf i j hij, u, hu, v, hv, rfl⟩
        rw [hP] at hmem
        simp at hmem
      rcases lt_trichotomy m n with h | h | h
      · exact key m n h x hm y hn'
      · subst h
        exact nested_same_row hn x y ((hrow _ (hfS m) x hm).trans (hrow _ (hfS m) y hn').symm)
      · rw [Sym2.eq_swap]
        exact key n m h y hn' x hm
  have hPL : ∀ p ∈ pal Sg T, p ∉ fam.L := by
    intro p hp hpL
    simp only [pal, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨-, a, ha, b, hb, hab, x, hx, y, hy, hxy⟩ := hp
    exact T''free a (hSgC ha) b (hSgC hb) hab x ((hT a ha).1 hx) y ((hT b hb).1 hy) (hxy ▸ hpL)
  have hmark : ∀ p ∈ pal Sg T, ∀ y ∈ X, fam.top < y.1 →
      {a ∈ Sg | ¬ {x ∈ T a | c s(x, y) = p}.Countable} ∈ J := by
    intro p hp y hyX hy
    by_contra hJ
    let Sg' := {a ∈ Sg | ¬ {x ∈ T a | c s(x, y) = p}.Countable}
    let T' : Lab → Set (W × W) := fun a => {x ∈ T a | c s(x, y) = p}
    have hGood : Good Sg' T' :=
      ⟨fun a ha => hSgC ha.1, hJ, fun a ha => ⟨fun x hx => (hT a ha.1).1 hx.1, ha.2⟩⟩
    have hsub : pal Sg' T' ⊆ (pal Sg T).erase p := by
      intro q hq
      simp only [pal, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      obtain ⟨hq0, a, ha, b, hb, hab, x, hx, x', hx', hq⟩ := hq
      rw [Finset.mem_erase]
      constructor
      · intro hqp
        have hxx'p : c s(x, x') = p := hq.trans hqp
        have hxrow := hrow a ha.1 x hx.1
        have hx'row := hrow b hb.1 x' hx'.1
        have hab' := fam.row_lt a (hSgC ha.1) b (hSgC hb.1) hab
        have hxx' : x ≠ x' := by
          intro h
          rw [h] at hxrow
          exact (ne_of_lt hab') (hxrow.symm.trans hx'row)
        have hxy : x ≠ y := by
          intro h
          rw [h] at hxrow
          exact absurd hy (not_lt.2 (hxrow ▸ fam.below a (hSgC ha.1)))
        have hx'y : x' ≠ y := by
          intro h
          rw [h] at hx'row
          exact absurd hy (not_lt.2 (hx'row ▸ fam.below b (hSgC hb.1)))
        have h0 : c s(x, x') ≠ 0 := by
          rw [hxx'p]
          rw [← hqp]
          exact hq0
        exact ht x x' y hxx' hxy hx'y h0 (hx.2.trans hxx'p.symm) (hx'.2.trans hxx'p.symm)
      · simp only [pal, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hq0, a, ha.1, b, hb.1, hab, x, hx.1, x', hx'.1, hq⟩
    have h1 := hmin Sg' T' hGood
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hp] at h2
    have h3 : 0 < (pal Sg T).card := Finset.card_pos.2 hP
    omega
  have hLpos : (0 : Fin (k + 1)) ∉ fam.L ∪ pal Sg T := by
    rw [Finset.mem_union, not_or]
    refine ⟨fam.L_pos, fun h => ?_⟩
    simp only [pal, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h.1 rfl
  have hmark' : ∀ l ∈ fam.L ∪ pal Sg T, ∀ y ∈ X, fam.top < y.1 →
      {a ∈ Sg | ¬ {x ∈ T a | c s(x, y) = l}.Countable} ∈ J := by
    intro l hl y hyX hy
    rcases Finset.mem_union.1 hl with hl | hl
    · refine ⟨∅, not_chainIn_finite _ fam.lt_irrefl ∅ finite_empty, {(l, y)}, ?_, ?_⟩
      · intro g hg
        rw [Finset.mem_singleton] at hg
        subst hg
        exact ⟨hl, hyX, hy⟩
      · rintro a ⟨ha, hunc⟩
        right
        refine mem_iUnion₂.2 ⟨(l, y), Finset.mem_singleton_self _, hSgC ha, fun hc => hunc (hc.mono ?_)⟩
        intro x hx
        exact ⟨(hT a ha).1 hx.1, hx.2⟩
    · exact hmark l hl y hyX hy
  let d : Data c X Y :=
    { D := Sg
      S := T
      rho := fam.rowOf
      cut := fam.top
      J := J
      L := fam.L ∪ pal Sg T
      sub := fun a ha => ((hT a ha).1.trans (T''sub a (hSgC ha))).trans (fam.sub a (hSgC ha))
      row := fun a ha x hx => hrow a ha x hx
      thick := fun a ha => (hT a ha).2
      below := fun a ha => fam.below a (hSgC ha)
      J_mono := J_mono
      J_union := J_union
      J_fin := J_fin
      J_proper := hSgJ
      L_pos := hLpos
      mark := hmark' }
  refine ⟨d, ?_⟩
  show fam.L.card + 1 ≤ (fam.L ∪ pal Sg T).card
  rw [Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun p hpL hpP => hPL p hpP hpL)]
  have := Finset.card_pos.2 hP
  omega

/-! ## The reservoir tree -/

/-- A full reservoir inside `X`. -/
structure Node (X : Set (W × W)) where
  Y : Set (W × W)
  full : Full Y
  sub : Y ⊆ X

section Tree

variable {k : ℕ} {c : Sym2 (W × W) → Fin (k + 1)} {X : Set (W × W)}

/-- Labels at a node whose child reservoir is full. -/
def kept (P : ∀ nd : Node X, Data c X nd.Y) (nd : Node X) : Set Lab :=
  {a | a ∈ (P nd).D ∧ Full (childRes (P nd) a)}

/-- An enumeration of the kept labels. -/
noncomputable def enum (P : ∀ nd : Node X, Data c X nd.Y) (hK : ∀ nd, (kept P nd).Nonempty)
    (nd : Node X) : ℕ → Lab :=
  Classical.choose ((Set.to_countable (kept P nd)).exists_eq_range (hK nd))

theorem enum_spec (P : ∀ nd : Node X, Data c X nd.Y) (hK : ∀ nd, (kept P nd).Nonempty)
    (nd : Node X) : kept P nd = range (enum P hK nd) :=
  Classical.choose_spec ((Set.to_countable (kept P nd)).exists_eq_range (hK nd))

theorem enum_mem (P : ∀ nd : Node X, Data c X nd.Y) (hK : ∀ nd, (kept P nd).Nonempty)
    (nd : Node X) (n : ℕ) : enum P hK nd n ∈ kept P nd := by
  rw [enum_spec P hK nd]
  exact mem_range_self n

/-- The child of a node. -/
noncomputable def child (P : ∀ nd : Node X, Data c X nd.Y) (hK : ∀ nd, (kept P nd).Nonempty)
    (nd : Node X) (n : ℕ) : Node X :=
  ⟨childRes (P nd) (enum P hK nd n), (enum_mem P hK nd n).2, fun _ hy => nd.sub hy.1⟩

/-- The node reached along a path. -/
noncomputable def res (P : ∀ nd : Node X, Data c X nd.Y) (hK : ∀ nd, (kept P nd).Nonempty)
    (root : Node X) (t : List ℕ) : Node X :=
  t.foldl (child P hK) root

theorem foldl_child_sub (P : ∀ nd : Node X, Data c X nd.Y) (hK : ∀ nd, (kept P nd).Nonempty)
    (s : List ℕ) : ∀ nd : Node X, (s.foldl (child P hK) nd).Y ⊆ nd.Y := by
  induction s with
  | nil => intro nd; exact subset_rfl
  | cons n s ih =>
    intro nd
    exact (ih (child P hK nd n)).trans (childRes_sub _ _)

theorem res_mono (P : ∀ nd : Node X, Data c X nd.Y) (hK : ∀ nd, (kept P nd).Nonempty)
    (root : Node X) {t t' : List ℕ} (h : t <+: t') : (res P hK root t').Y ⊆ (res P hK root t).Y := by
  obtain ⟨s, rfl⟩ := h
  simp only [res, List.foldl_append]
  exact foldl_child_sub P hK s _

theorem res_snoc (P : ∀ nd : Node X, Data c X nd.Y) (hK : ∀ nd, (kept P nd).Nonempty)
    (root : Node X) (t : List ℕ) (n : ℕ) :
    res P hK root (t ++ [n]) = child P hK (res P hK root t) n := by
  simp [res, List.foldl_append]

end Tree

theorem nonempty_of_not_countable {α : Type*} {s : Set α} (h : ¬ s.Countable) : s.Nonempty := by
  by_contra h'
  rw [not_nonempty_iff_eq_empty] at h'
  exact h (h' ▸ countable_empty)

theorem tree_fam {k : ℕ} {c : Sym2 (W × W) → Fin (k + 1)} {X : Set (W × W)} (hX : GoodX c X)
    (r : ℕ) (ih : ∀ Y, Full Y → Y ⊆ X → HasData c X Y r) (Y : Set (W × W)) (hY : Full Y)
    (hYX : Y ⊆ X) : ∃ fam : CandFam c X Y, r ≤ fam.L.card := by
  classical
  choose P hP using fun nd : Node X => ih nd.Y nd.full nd.sub
  have hK : ∀ nd : Node X, (kept P nd).Nonempty := by
    intro nd
    obtain ⟨a, haD, hfull, -⟩ := claimT hX nd.sub nd.full (P nd) ∅ (by simp)
    exact ⟨a, haD, hfull⟩
  let root : Node X := ⟨Y, hY, hYX⟩
  let R : List ℕ → Node X := res P hK root
  have hR0 : ∀ t, (R t).Y ⊆ Y := fun t => res_mono P hK root (List.nil_prefix (l := t))
  obtain ⟨top, htop⟩ := bounded_of_countable (range fun t : List ℕ => (P (R t)).cut)
    (countable_range _)
  have htop' : ∀ t, (P (R t)).cut ≤ top := fun t => htop _ (mem_range_self t)
  let tag : List ℕ → Finset (Fin (k + 1)) := fun t => (P (R t)).L
  have dense : ∃ s0 : List ℕ, ∃ L : Finset (Fin (k + 1)),
      ∀ t, s0 <+: t → ∃ u, t <+: u ∧ tag u = L := by
    by_contra hno
    push_neg at hno
    have key : ∀ ls : List (Finset (Fin (k + 1))), ∃ t : List ℕ, ∀ u, t <+: u → tag u ∉ ls := by
      intro ls
      induction ls with
      | nil => exact ⟨[], fun u _ => List.not_mem_nil⟩
      | cons L ls ihl =>
        obtain ⟨t, ht⟩ := ihl
        obtain ⟨t', htt', ht'⟩ := hno t L
        refine ⟨t', fun u hu => ?_⟩
        rw [List.mem_cons, not_or]
        exact ⟨ht' u hu, ht u (htt'.trans hu)⟩
    obtain ⟨t, ht⟩ := key (Finset.univ : Finset (Finset (Fin (k + 1)))).toList
    exact ht t (List.prefix_refl t) (Finset.mem_toList.2 (Finset.mem_univ _))
  obtain ⟨s0, L, hL⟩ := dense
  obtain ⟨u0, -, hu0⟩ := hL s0 (List.prefix_refl s0)
  let lt : Lab → Lab → Prop := fun a b => a.1 ++ [a.2] <+: b.1
  have lt_trans : ∀ a b d, lt a b → lt b d → lt a d := fun a b d hab hbd =>
    hab.trans ((List.prefix_append b.1 [b.2]).trans hbd)
  let Cand : Set Lab := {a | s0 <+: a.1 ∧ tag a.1 = L}
  let lab : Lab → Lab := fun a => enum P hK (R a.1) a.2
  let slc : Lab → Set (W × W) := fun a => (P (R a.1)).S (lab a)
  let rowOf : Lab → W := fun a => (P (R a.1)).rho (lab a)
  have hD : ∀ a : Lab, lab a ∈ (P (R a.1)).D := fun a => (enum_mem P hK (R a.1) a.2).1
  -- the later slice lies in the earlier child reservoir
  have hchild : ∀ a b : Lab, lt a b → slc b ⊆ childRes (P (R a.1)) (lab a) := by
    intro a b hab y hy
    have h1 : y ∈ (R b.1).Y := (P (R b.1)).sub _ (hD b) hy
    have h2 := res_mono P hK root hab h1
    rw [res_snoc] at h2
    exact h2
  have hcut : ∀ a : Lab, rowOf a ≤ top := fun a => ((P (R a.1)).below _ (hD a)).trans (htop' a.1)
  have hrowIn : ∀ a : Lab, InRow (slc a) (rowOf a) := fun a => (P (R a.1)).row _ (hD a)
  have hthick : ∀ a : Lab, ¬ (slc a).Countable := fun a => (P (R a.1)).thick _ (hD a)
  have hLa : ∀ a ∈ Cand, ∀ l ∈ L, l ∈ (P (R a.1)).L := by
    intro a ha l hl
    have h := ha.2
    simp only [tag] at h
    rw [h]
    exact hl
  have stepEx : ∀ F : Finset (W × W), (∀ z ∈ F, z ∈ X ∧ top < z.1) → ∀ u : List ℕ, ∃ a : Lab,
      s0 <+: u → u <+: a.1 ∧ a ∈ Cand ∧
        ∀ z ∈ F, ∀ l ∈ L, {x ∈ slc a | c s(x, z) = l}.Countable := by
    intro F hF u
    by_cases hu : s0 <+: u
    · obtain ⟨t, hut, htL⟩ := hL u hu
      obtain ⟨b, hbD, hbfull, hbF⟩ := claimT hX (R t).sub (R t).full (P (R t)) F
        (fun z hz => ⟨(hF z hz).1, lt_of_le_of_lt (htop' t) (hF z hz).2⟩)
      have hbk : b ∈ kept P (R t) := ⟨hbD, hbfull⟩
      rw [enum_spec P hK (R t)] at hbk
      obtain ⟨n, hn⟩ := hbk
      have hmem : ((t, n) : Lab) ∈ Cand := ⟨hu.trans hut, htL⟩
      refine ⟨(t, n), fun _ => ⟨hut, hmem, ?_⟩⟩
      intro z hz l hl
      have hlab : lab (t, n) = b := hn
      show {x ∈ (P (R t)).S (lab (t, n)) | c s(x, z) = l}.Countable
      rw [hlab]
      exact hbF z hz l (hLa _ hmem l hl)
    · exact ⟨([], 0), fun h => absurd h hu⟩
  have chainEx : ∀ F : Finset (W × W), (∀ z ∈ F, z ∈ X ∧ top < z.1) → ∃ f : ℕ → Lab,
      (∀ m n, m < n → lt (f m) (f n)) ∧ (∀ n, f n ∈ Cand) ∧
      ∀ n, ∀ z ∈ F, ∀ l ∈ L, {x ∈ slc (f n) | c s(x, z) = l}.Countable := by
    intro F hF
    choose stp hstp using stepEx F hF
    let sq : ℕ → List ℕ := fun n =>
      Nat.rec (motive := fun _ => List ℕ) s0 (fun _ u => (stp u).1 ++ [(stp u).2]) n
    have hsqS : ∀ n, sq (n + 1) = (stp (sq n)).1 ++ [(stp (sq n)).2] := fun n => rfl
    have hinv : ∀ n, s0 <+: sq n := by
      intro n
      induction n with
      | zero => exact List.prefix_refl s0
      | succ n ihn =>
        rw [hsqS]
        exact ihn.trans (((hstp _ ihn).1).trans (List.prefix_append _ _))
    let f : ℕ → Lab := fun n => stp (sq n)
    have hstep : ∀ n, lt (f n) (f (n + 1)) := by
      intro n
      show (stp (sq n)).1 ++ [(stp (sq n)).2] <+: (stp (sq (n + 1))).1
      rw [← hsqS]
      exact (hstp _ (hinv (n + 1))).1
    refine ⟨f, ?_, fun n => (hstp _ (hinv n)).2.1, fun n => (hstp _ (hinv n)).2.2⟩
    intro m n hmn
    induction n with
    | zero => exact absurd hmn (Nat.not_lt_zero m)
    | succ n ihn =>
      rcases Nat.lt_or_ge m n with h | h
      · exact lt_trans _ _ _ (ihn h) (hstep n)
      · have hmn' : m = n := by omega
        rw [hmn']
        exact hstep n
  have lt_irr : ∀ a, ¬ lt a a := by
    intro a h
    have := h.length_le
    simp only [List.length_append, List.length_singleton] at this
    omega
  have row_lt : ∀ a ∈ Cand, ∀ b ∈ Cand, lt a b → rowOf a < rowOf b := by
    intro a _ b _ hab
    obtain ⟨y, hy⟩ := nonempty_of_not_countable (hthick b)
    have hy' := hchild a b hab hy
    rw [← hrowIn b y hy]
    exact lt_of_le_of_lt ((P (R a.1)).below _ (hD a)) hy'.2.1
  have back : ∀ a ∈ Cand, ∀ b ∈ Cand, lt a b → ∀ y ∈ slc b, ∀ l ∈ L,
      {x ∈ slc a | c s(x, y) = l}.Countable := by
    intro a ha b _ hab y hy l hl
    exact (hchild a b hab hy).2.2 l (hLa a ha l hl)
  have hLpos : (0 : Fin (k + 1)) ∉ L := by
    have h := (P (R u0)).L_pos
    have h' : tag u0 = L := hu0
    simp only [tag] at h'
    rw [h'] at h
    exact h
  let fam : CandFam c X Y :=
    { lt := lt
      lt_irrefl := lt_irr
      Cand := Cand
      slc := slc
      rowOf := rowOf
      top := top
      L := L
      L_pos := hLpos
      row := fun a _ => hrowIn a
      thick := fun a _ => hthick a
      sub := fun a _ => ((P (R a.1)).sub _ (hD a)).trans (hR0 a.1)
      below := fun a _ => hcut a
      row_lt := row_lt
      back := back
      chain := chainEx }
  refine ⟨fam, ?_⟩
  show r ≤ L.card
  have h' : tag u0 = L := hu0
  simp only [tag] at h'
  rw [← h']
  exact hP (R u0)

theorem data_step' {k : ℕ} (c : Sym2 (W × W) → Fin (k + 1)) (X : Set (W × W)) (hn : Nested c)
    (ht : NoTri c) (hz : ¬ HasZeroStock c) (hX : GoodX c X) (r : ℕ)
    (ih : ∀ Y, Full Y → Y ⊆ X → HasData c X Y r) :
    ∀ Y, Full Y → Y ⊆ X → HasData c X Y (r + 1) := by
  intro Y hY hYX
  obtain ⟨fam, hfam⟩ := tree_fam hX r ih Y hY hYX
  obtain ⟨d, hd⟩ := upgrade hn ht hz fam
  exact ⟨d, le_trans (Nat.add_le_add_right hfam 1) hd⟩

/-! ## L5 base and top -/

theorem data_base {k : ℕ} (c : Sym2 (W × W) → Fin (k + 1)) (X Y : Set (W × W)) (hY : Full Y) :
    HasData c X Y 0 := by
  classical
  obtain ⟨a0, ha0⟩ := nonempty_of_not_countable hY
  have hinf : ¬ (range fun n : ℕ => (([] : List ℕ), n)).Finite :=
    Set.infinite_range_of_injective (fun m n h => by simpa using h)
  let d : Data c X Y :=
    { D := range fun n : ℕ => (([] : List ℕ), n)
      S := fun _ => {p ∈ Y | p.1 = a0}
      rho := fun _ => a0
      cut := a0
      J := {E | E.Finite}
      L := ∅
      sub := fun _ _ _ hp => hp.1
      row := fun _ _ _ hp => hp.2
      thick := fun _ _ => ha0
      below := fun _ _ => le_rfl
      J_mono := fun _ hE _ h => Set.Finite.subset hE h
      J_union := fun _ hE _ hE' => Set.Finite.union hE hE'
      J_fin := fun _ hE => hE
      J_proper := hinf
      L_pos := by simp
      mark := by simp }
  exact ⟨d, Nat.zero_le _⟩

theorem data_top {k : ℕ} (c : Sym2 (W × W) → Fin (k + 1)) (X Y : Set (W × W)) (hX : GoodX c X)
    (hYX : Y ⊆ X) (d : Data c X Y) (hk : k ≤ d.L.card) : False := by
  classical
  have hL : ∀ l : Fin (k + 1), l ≠ 0 → l ∈ d.L := by
    have hsub : d.L ⊆ Finset.univ.erase 0 := fun l hl =>
      Finset.mem_erase.2 ⟨fun h => d.L_pos (h ▸ hl), Finset.mem_univ _⟩
    have hcard : (Finset.univ.erase (0 : Fin (k + 1))).card = k := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro l hl
    rw [heq]
    exact Finset.mem_erase.2 ⟨hl, Finset.mem_univ _⟩
  let N : Set (W × W) := ⋃ a : {a : Lab // a ∈ d.D},
    {y ∈ X | d.rho a.1 < y.1 ∧ {x ∈ d.S a.1 | c s(x, y) ≠ 0}.Countable}
  have hN : ¬ Full N := not_full_iUnion _ fun a =>
    hX.2 (d.S a.1) (d.rho a.1) (d.row a.1 a.2) (d.thick a.1 a.2) ((d.sub a.1 a.2).trans hYX)
  obtain ⟨y, hyX, hyc, hyN⟩ := exists_mem_full_avoid hX.1 hN d.cut
  apply d.J_proper
  refine d.J_mono _ (d.biUnion_mem d.L (fun l => markSet d l y) fun l hl => d.mark l hl y hyX hyc)
    _ ?_
  intro a ha
  have hcnt : ¬ {x ∈ d.S a | c s(x, y) ≠ 0}.Countable := by
    intro hc
    exact hyN (mem_iUnion.2 ⟨⟨a, ha⟩, hyX, lt_of_le_of_lt (d.below a ha) hyc, hc⟩)
  obtain ⟨l, hl0, hl⟩ := exists_pos_color c _ y hcnt
  exact mem_iUnion₂.2 ⟨l, hL l hl0, ha, hl⟩

/-! ## L4: a full set with backward incidence -/

theorem full_univ : Full (univ : Set (W × W)) := by
  intro hc
  apply not_countable_univ (α := W)
  refine hc.mono ?_
  intro a _ hrow
  apply not_countable_univ (α := W)
  refine (hrow.preimage (f := fun w : W => (a, w)) ?_).mono ?_
  · intro u v h
    simpa using h
  · intro w _
    exact ⟨mem_univ _, rfl⟩

theorem exists_goodX {k : ℕ} (c : Sym2 (W × W) → Fin (k + 1)) (hn : Nested c)
    (hz : ¬ HasZeroStock c) : ∃ X, GoodX c X := by
  classical
  let P1 : Set (W × W) → Prop := fun X => ∀ (U Z : Set (W × W)) (a : W), InRow U a →
    ¬ U.Countable → U ⊆ X → Full Z → Z ⊆ X → (∀ y ∈ Z, a < y.1) →
    ∃ x ∈ U, ∃ y ∈ Z, c s(x, y) ≠ 0
  obtain ⟨X, hXf, hX1⟩ : ∃ X, Full X ∧ P1 X := by
    by_contra hno
    push_neg at hno
    have step : ∀ X : {X : Set (W × W) // Full X}, ∃ U Z : Set (W × W), ∃ a : W, InRow U a ∧
        ¬ U.Countable ∧ U ⊆ X.1 ∧ Full Z ∧ Z ⊆ X.1 ∧ (∀ y ∈ Z, a < y.1) ∧
        ∀ x ∈ U, ∀ y ∈ Z, c s(x, y) = 0 := by
      intro X
      have h := hno X.1 X.2
      simp only [P1, not_forall, not_exists, not_and, not_not] at h
      obtain ⟨U, Z, a, h1, h2, h3, h4, h5, h6, h7⟩ := h
      exact ⟨U, Z, a, h1, h2, h3, h4, h5, h6, h7⟩
    choose Uf Zf af hrow hthick hUsub hZfull hZsub hZa hzero using step
    let Zs : ℕ → {X : Set (W × W) // Full X} := fun n =>
      Nat.rec (motive := fun _ => {X : Set (W × W) // Full X}) ⟨univ, full_univ⟩
        (fun _ X => ⟨Zf X, hZfull X⟩) n
    have hZsS : ∀ n, Zs (n + 1) = ⟨Zf (Zs n), hZfull (Zs n)⟩ := fun n => rfl
    have hanti : ∀ m n, m ≤ n → (Zs n).1 ⊆ (Zs m).1 := by
      intro m n hmn
      induction n, hmn using Nat.le_induction with
      | base => exact subset_rfl
      | succ n _ ihn =>
        rw [hZsS]
        exact (hZsub (Zs n)).trans ihn
    apply hz
    refine ⟨fun n => Uf (Zs n), fun n => af (Zs n), ⟨?_, fun n => hrow (Zs n),
      fun n => hthick (Zs n)⟩, ?_⟩
    · refine strictMono_nat_of_lt_succ fun n => ?_
      obtain ⟨x, hx⟩ := nonempty_of_not_countable (hthick (Zs (n + 1)))
      have hx' : x ∈ Zf (Zs n) := by
        have := hUsub (Zs (n + 1)) hx
        rw [hZsS] at this
        exact this
      rw [← hrow (Zs (n + 1)) x hx]
      exact hZa (Zs n) x hx'
    · have key : ∀ m n, m < n → ∀ x ∈ Uf (Zs m), ∀ y ∈ Uf (Zs n), c s(x, y) = 0 := by
        intro m n hmn x hx y hy
        have hy' : y ∈ (Zs (m + 1)).1 := hanti (m + 1) n hmn (hUsub (Zs n) hy)
        rw [hZsS] at hy'
        exact hzero (Zs m) x hx y hy'
      intro x hx y hy _
      obtain ⟨m, hm⟩ := mem_iUnion.1 hx
      obtain ⟨n, hn'⟩ := mem_iUnion.1 hy
      rcases lt_trichotomy m n with h | h | h
      · exact key m n h x hm y hn'
      · subst h
        exact nested_same_row hn x y ((hrow _ x hm).trans (hrow _ y hn').symm)
      · rw [Sym2.eq_swap]
        exact key n m h y hn' x hm
  refine ⟨X, hXf, ?_⟩
  intro U a hU hUc hUX hEfull
  set E := {y ∈ X | a < y.1 ∧ {x ∈ U | c s(x, y) ≠ 0}.Countable} with hE
  let I := Option (thickRows E)
  have hTa : ∀ b ∈ thickRows E, a < b := by
    intro b hb
    obtain ⟨y, hy⟩ := nonempty_of_not_countable hb
    rw [← hy.2]
    exact hy.1.2.1
  let jI : I → W := fun i => match i with
    | none => a
    | some b => b.1
  have hjI : Function.Injective jI := by
    intro i i' h
    match i, i' with
    | none, none => rfl
    | none, some b => exact absurd h (ne_of_lt (hTa b.1 b.2))
    | some b, none => exact absurd h.symm (ne_of_lt (hTa b.1 b.2))
    | some b, some b' => exact congrArg some (Subtype.ext h)
  obtain ⟨slot, hslot⟩ := exists_slot jI hjI
  let Uf : I → Set (W × W) := fun i => match i with
    | none => U
    | some b => {p ∈ E | p.1 = b.1}
  have hUf : ∀ i, ¬ (Uf i).Countable := by
    intro i
    match i with
    | none => exact hUc
    | some b => exact b.2
  let F : I × (W × W) → I × (W × W) → Prop := fun p q =>
    p.2 ∈ Uf p.1 ∧ q.2 ∈ Uf q.1 ∧ (p.1 = none ∧ q.1 ≠ none) ∧ c s(p.2, q.2) ≠ 0
  have hF : ∀ (p : I × (W × W)) (j : I),
      {y | y ∈ Uf j ∧ (F p (j, y) ∨ F (j, y) p)}.Countable := by
    rintro ⟨i, x⟩ j
    match i, j with
    | none, none =>
      refine countable_empty.mono ?_
      rintro y ⟨-, h | h⟩
      · exact h.2.2.1.2 rfl
      · exact h.2.2.1.2 rfl
    | some b, some b' =>
      refine countable_empty.mono ?_
      rintro y ⟨-, h | h⟩
      · exact absurd h.2.2.1.1 (by simp)
      · exact absurd h.2.2.1.1 (by simp)
    | none, some b =>
      by_cases hx : x ∈ U
      · refine (nested_forward hn x {p ∈ E | p.1 = b.1} b.1 (fun p hp => hp.2)
          ((hU x hx) ▸ hTa b.1 b.2)).mono ?_
        rintro y ⟨hy, h | h⟩
        · exact ⟨hy, h.2.2.2⟩
        · exact absurd h.2.2.1.1 (by simp)
      · refine countable_empty.mono ?_
        rintro y ⟨-, h | h⟩
        · exact hx h.1
        · exact hx h.2.1
    | some b, none =>
      by_cases hx : x ∈ {p ∈ E | p.1 = b.1}
      · refine hx.1.2.2.mono ?_
        rintro y ⟨hy, h | h⟩
        · exact absurd h.2.2.1.1 (by simp)
        · exact ⟨hy, h.2.2.2⟩
      · refine countable_empty.mono ?_
        rintro y ⟨-, h | h⟩
        · exact hx h.1
        · exact hx h.2.1
  obtain ⟨U', hU'sub, hU'thick, hU'free⟩ := free_set slot hslot Uf hUf F hF
  let Z : Set (W × W) := ⋃ b : thickRows E, U' (some b)
  have hZsub : Z ⊆ E := by
    intro y hy
    obtain ⟨b, hb⟩ := mem_iUnion.1 hy
    exact (hU'sub (some b) hb).1
  have hZfull : Full Z := by
    intro hc
    apply hEfull
    refine hc.mono ?_
    intro b hb hrowc
    apply hU'thick (some ⟨b, hb⟩)
    refine hrowc.mono ?_
    intro y hy
    exact ⟨mem_iUnion.2 ⟨⟨b, hb⟩, hy⟩, (hU'sub (some ⟨b, hb⟩) hy).2⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hX1 (U' none) Z a (fun p hp => hU p (hU'sub none hp)) (hU'thick none)
    (fun p hp => hUX (hU'sub none hp)) hZfull (fun p hp => (hZsub hp).1)
    (fun p hp => (hZsub hp).2.1)
  obtain ⟨b, hb⟩ := mem_iUnion.1 hy
  exact hU'free none (some b) x y hx hb (by simp)
    ⟨hU'sub none hx, hU'sub (some b) hb, ⟨rfl, by simp⟩, hxy⟩

/-! ## L2: independent sub-stock -/

theorem exists_uncountable_fiber {α : Type*} {β : Type*} [Countable β] (f : α → β) (s : Set α)
    (hs : ¬ s.Countable) : ∃ b, ¬ {x ∈ s | f x = b}.Countable := by
  by_contra h
  push_neg at h
  apply hs
  refine (countable_iUnion h).mono ?_
  intro x hx
  exact mem_iUnion.2 ⟨f x, hx, rfl⟩

theorem indep_stock (G : W × W → W × W → Prop) (hG : ∀ x y, G x y → G y x)
    (htri : ∀ x y z, G x y → G x z → G y z → False)
    (S : ℕ → Set (W × W)) (r : ℕ → W) (hS : IsStock S r)
    (hback : ∀ m n, m < n → ∀ y ∈ S n, {x ∈ S m | G x y}.Countable) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ S' : ℕ → Set (W × W), (∀ n, S' n ⊆ S (σ n)) ∧
      (∀ n, ¬ (S' n).Countable) ∧ ∀ x ∈ ⋃ n, S' n, ∀ y ∈ ⋃ n, S' n, ¬ G x y := by
  classical
  haveI : Infinite W := infinite_of_uncountable
  by_cases hA : ∃ v, {n | ¬ {y ∈ S n | G v y}.Countable}.Infinite
  · obtain ⟨v, hv⟩ := hA
    refine ⟨Nat.nth (fun n => ¬ {y ∈ S n | G v y}.Countable), Nat.nth_strictMono hv,
      fun n => {y ∈ S (Nat.nth (fun n => ¬ {y ∈ S n | G v y}.Countable) n) | G v y},
      fun n y hy => hy.1, fun n => Nat.nth_mem_of_infinite hv n, ?_⟩
    intro x hx y hy hxy
    obtain ⟨m, hm⟩ := mem_iUnion.1 hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 hy
    exact htri v x y hm.2 hn.2 hxy
  have hB : ∀ v, {n | ¬ {y ∈ S n | G v y}.Countable}.Finite :=
    fun v => Set.not_infinite.1 fun h => hA ⟨v, h⟩
  let Tf : W × W → Finset ℕ := fun v => (hB v).toFinset
  have hFib : ∀ n, ∃ s : Finset ℕ, ¬ {x ∈ S n | Tf x = s}.Countable :=
    fun n => exists_uncountable_fiber Tf (S n) (hS.thick n)
  choose Fs hFs using hFib
  let B : ℕ → Set (W × W) := fun n => {x ∈ S n | Tf x = Fs n}
  let bnd : ℕ → ℕ := fun n => (Finset.range (n + 1)).sup fun n' => (Fs n').sup id
  have hbnd : ∀ n, ∀ m ∈ Fs n, m ≤ bnd n := by
    intro n m hm
    have h1 : m ≤ (Fs n).sup id := Finset.le_sup (f := id) hm
    have h2 : (Fs n).sup id ≤ bnd n :=
      Finset.le_sup (f := fun n' => (Fs n').sup id) (Finset.mem_range.2 (Nat.lt_succ_self n))
    omega
  let ν : ℕ → ℕ := fun j => Nat.rec (motive := fun _ => ℕ) 0 (fun _ m => m + 1 + bnd m) j
  have hνS : ∀ j, ν (j + 1) = ν j + 1 + bnd (ν j) := fun j => rfl
  have hνmono : StrictMono ν := strictMono_nat_of_lt_succ fun j => by rw [hνS]; omega
  have hνavoid : ∀ i j, i < j → ν j ∉ Fs (ν i) := by
    intro i j hij hmem
    have h1 := hbnd (ν i) _ hmem
    have h2 : ν (i + 1) ≤ ν j := hνmono.monotone (show i + 1 ≤ j by omega)
    rw [hνS] at h2
    omega
  have hfwd : ∀ i j, i < j → ∀ x ∈ B (ν i), {y ∈ S (ν j) | G x y}.Countable := by
    intro i j hij x hx
    by_contra hc
    have hmem : ν j ∈ Tf x := (hB x).mem_toFinset.2 hc
    rw [hx.2] at hmem
    exact hνavoid i j hij hmem
  have hC : ∀ j, ∃ C ⊆ B (ν j), ¬ C.Countable ∧ ∀ x ∈ C, {y ∈ C | G x y}.Countable := by
    intro j
    by_cases hv : ∃ v ∈ B (ν j), ¬ {y ∈ B (ν j) | G v y}.Countable
    · obtain ⟨v, -, hv⟩ := hv
      refine ⟨{y ∈ B (ν j) | G v y}, fun y hy => hy.1, hv, fun x hx => countable_empty.mono ?_⟩
      rintro y ⟨hy, hxy⟩
      exact htri v x y hx.2 hy.2 hxy
    · push_neg at hv
      exact ⟨B (ν j), subset_rfl, hFs (ν j), fun x hx => hv x hx⟩
  choose C hCsub hCthick hCdeg using hC
  obtain ⟨slot, hslot⟩ := exists_slot (W := W) (fun n : ℕ => Infinite.natEmbedding W n)
    (Infinite.natEmbedding W).injective
  let F : ℕ × (W × W) → ℕ × (W × W) → Prop := fun p q => p.2 ∈ C p.1 ∧ q.2 ∈ C q.1 ∧ G p.2 q.2
  have hF : ∀ (p : ℕ × (W × W)) (j : ℕ), {y | y ∈ C j ∧ (F p (j, y) ∨ F (j, y) p)}.Countable := by
    rintro ⟨i, x⟩ j
    by_cases hx : x ∈ C i
    · have hsub : {y | y ∈ C j ∧ (F (i, x) (j, y) ∨ F (j, y) (i, x))} ⊆ {y ∈ C j | G x y} := by
        rintro y ⟨hy, h | h⟩
        · exact ⟨hy, h.2.2⟩
        · exact ⟨hy, hG _ _ h.2.2⟩
      refine Countable.mono hsub ?_
      rcases lt_trichotomy i j with h | h | h
      · refine (hfwd i j h x (hCsub i hx)).mono ?_
        intro y hy
        exact ⟨(hCsub j hy.1).1, hy.2⟩
      · subst h
        exact hCdeg i x hx
      · refine (hback (ν j) (ν i) (hνmono h) x (hCsub i hx).1).mono ?_
        intro y hy
        exact ⟨(hCsub j hy.1).1, hG _ _ hy.2⟩
    · refine countable_empty.mono ?_
      rintro y ⟨-, h | h⟩
      · exact hx h.1
      · exact hx h.2.1
  obtain ⟨U', hU'sub, hU'thick, hU'free⟩ := free_set slot hslot C hCthick F hF
  refine ⟨ν, hνmono, U', fun n => (hU'sub n).trans ((hCsub n).trans fun x hx => hx.1),
    hU'thick, ?_⟩
  intro x hx y hy hxy
  obtain ⟨m, hm⟩ := mem_iUnion.1 hx
  obtain ⟨n, hn⟩ := mem_iUnion.1 hy
  by_cases heq : (m, x) = (n, y)
  · have hxy' : x = y := congrArg Prod.snd heq
    subst hxy'
    exact htri x x x hxy hxy hxy
  · exact hU'free m n x y hm hn heq ⟨hU'sub m hm, hU'sub n hn, hxy⟩

/-! ## L3: reduction to nested colourings -/

theorem nestify_mk {k : ℕ} (c : Sym2 (W × W) → Fin (k + 1)) (x y : W × W) :
    nestify c s(x, y) = if (x.1 < y.1 ∧ y.1 < y.2 ∧ y.2 < x.2) ∨ (y.1 < x.1 ∧ x.1 < x.2 ∧ x.2 < y.2)
      then c s(x, y) else 0 := rfl

theorem nestify_ne {k : ℕ} (c : Sym2 (W × W) → Fin (k + 1)) (x y : W × W)
    (h : nestify c s(x, y) ≠ 0) : nestify c s(x, y) = c s(x, y) ∧
      ((x.1 < y.1 ∧ y.1 < y.2 ∧ y.2 < x.2) ∨ (y.1 < x.1 ∧ x.1 < x.2 ∧ x.2 < y.2)) := by
  rw [nestify_mk] at h ⊢
  by_cases hc : (x.1 < y.1 ∧ y.1 < y.2 ∧ y.2 < x.2) ∨ (y.1 < x.1 ∧ x.1 < x.2 ∧ x.2 < y.2)
  · rw [if_pos hc]
    exact ⟨rfl, hc⟩
  · rw [if_neg hc] at h
    exact absurd rfl h

theorem nestify_nested {k : ℕ} (c : Sym2 (W × W) → Fin (k + 1)) : Nested (nestify c) := by
  intro x y hxy h
  rcases (nestify_ne c x y h).2 with h' | h'
  · exact h'
  · exact absurd hxy (not_le.2 h'.1)

theorem nestify_noTri {k : ℕ} (c : Sym2 (W × W) → Fin (k + 1)) (h : NoTri c) :
    NoTri (nestify c) := by
  intro x y z hxy hxz hyz h0 h1 h2
  have e1 := (nestify_ne c x y h0).1
  have e2 := (nestify_ne c x z (h1 ▸ h0)).1
  have e3 := (nestify_ne c y z (h2 ▸ h0)).1
  refine h x y z hxy hxz hyz (e1 ▸ h0) ?_ ?_
  · rw [← e1, ← e2]
    exact h1
  · rw [← e1, ← e3]
    exact h2

theorem zeroStock_of_nestify {k : ℕ} (c : Sym2 (W × W) → Fin (k + 1)) (h : NoTri c)
    (hz : HasZeroStock (nestify c)) : HasZeroStock c := by
  classical
  obtain ⟨S, r, hS, hZ⟩ := hz
  let S0 : ℕ → Set (W × W) := fun n => {p ∈ S n | p.1 < p.2}
  have hS0 : ∀ n, ¬ (S0 n).Countable := by
    intro n hc
    apply hS.thick n
    refine (hc.union (countable_row_le (r n) (r n))).mono ?_
    intro p hp
    by_cases h' : p.1 < p.2
    · exact Or.inl ⟨hp, h'⟩
    · right
      have hpr := hS.row n p hp
      exact ⟨hpr, hpr ▸ not_lt.1 h'⟩
  have Q : ∀ m : ℕ, ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ S' : ℕ → Set (W × W),
      (∀ n, S' n ⊆ S0 (σ n)) ∧ (∀ n, ¬ (S' n).Countable) ∧
      ∀ x ∈ ⋃ n, S' n, ∀ y ∈ ⋃ n, S' n, x ≠ y → c s(x, y) = 0 ∨ m < (c s(x, y)).val := by
    intro m
    induction m with
    | zero =>
      refine ⟨id, strictMono_id, S0, fun n => subset_rfl, hS0, ?_⟩
      intro x _ y _ _
      by_cases h0 : c s(x, y) = 0
      · exact Or.inl h0
      · right
        exact Nat.pos_of_ne_zero fun hv => h0 (Fin.ext hv)
    | succ m ihm =>
      obtain ⟨σ, hσ, S', hS'sub, hS'thick, hS'col⟩ := ihm
      let G : W × W → W × W → Prop := fun x y => x ≠ y ∧ (c s(x, y)).val = m + 1
      have hst : IsStock S' (r ∘ σ) :=
        ⟨hS.mono.comp hσ, fun n p hp => hS.row (σ n) p (hS'sub n hp).1, hS'thick⟩
      have hG : ∀ x y, G x y → G y x := by
        intro x y hxy
        exact ⟨hxy.1.symm, by rw [Sym2.eq_swap]; exact hxy.2⟩
      have htri : ∀ x y z, G x y → G x z → G y z → False := by
        intro x y z hxy hxz hyz
        have hne : c s(x, y) ≠ 0 := fun h0 => by
          have := hxy.2
          rw [h0] at this
          simp at this
        exact h x y z hxy.1 hxz.1 hyz.1 hne (Fin.ext (hxz.2.trans hxy.2.symm))
          (Fin.ext (hyz.2.trans hxy.2.symm))
      have hback : ∀ m' n', m' < n' → ∀ y ∈ S' n', {x ∈ S' m' | G x y}.Countable := by
        intro m' n' hmn y hy
        refine (countable_row_le (r (σ m')) y.2).mono ?_
        rintro x ⟨hx, hxy⟩
        have hxr : x.1 = r (σ m') := hS.row (σ m') x (hS'sub m' hx).1
        refine ⟨hxr, ?_⟩
        by_contra hlt
        rw [not_le] at hlt
        have hyr : y.1 = r (σ n') := hS.row (σ n') y (hS'sub n' hy).1
        have hrows : x.1 < y.1 := by
          rw [hxr, hyr]
          exact hS.mono (hσ hmn)
        have hcond : (x.1 < y.1 ∧ y.1 < y.2 ∧ y.2 < x.2) ∨
            (y.1 < x.1 ∧ x.1 < x.2 ∧ x.2 < y.2) := Or.inl ⟨hrows, (hS'sub n' hy).2, hlt⟩
        have hz0 := hZ x (mem_iUnion.2 ⟨σ m', (hS'sub m' hx).1⟩) y
          (mem_iUnion.2 ⟨σ n', (hS'sub n' hy).1⟩) hxy.1
        rw [nestify_mk, if_pos hcond] at hz0
        have := hxy.2
        rw [hz0] at this
        simp at this
      obtain ⟨σ', hσ', S'', hS''sub, hS''thick, hS''ind⟩ :=
        indep_stock G hG htri S' (r ∘ σ) hst hback
      refine ⟨σ ∘ σ', hσ.comp hσ', S'', fun n => (hS''sub n).trans (hS'sub (σ' n)),
        hS''thick, ?_⟩
      intro x hx y hy hxy
      have hx' : x ∈ ⋃ n, S' n := by
        obtain ⟨n, hn⟩ := mem_iUnion.1 hx
        exact mem_iUnion.2 ⟨σ' n, hS''sub n hn⟩
      have hy' : y ∈ ⋃ n, S' n := by
        obtain ⟨n, hn⟩ := mem_iUnion.1 hy
        exact mem_iUnion.2 ⟨σ' n, hS''sub n hn⟩
      rcases hS'col x hx' y hy' hxy with h0 | h0
      · exact Or.inl h0
      · right
        have hng := hS''ind x hx y hy
        have hne : (c s(x, y)).val ≠ m + 1 := fun he => hng ⟨hxy, he⟩
        omega
  obtain ⟨σ, hσ, S', hS'sub, hS'thick, hS'col⟩ := Q k
  refine ⟨S', r ∘ σ, ⟨hS.mono.comp hσ, fun n p hp => hS.row (σ n) p (hS'sub n hp).1, hS'thick⟩, ?_⟩
  intro x hx y hy hxy
  rcases hS'col x hx y hy hxy with h0 | h0
  · exact h0
  · exact absurd (c s(x, y)).isLt (by omega)

/-! ## Frozen interface names -/

theorem data_step {k : ℕ} (c : Sym2 (W × W) → Fin (k + 1)) (X : Set (W × W)) (hn : Nested c)
    (ht : NoTri c) (hz : ¬ HasZeroStock c) (hX : GoodX c X) (r : ℕ)
    (ih : ∀ Y, Full Y → Y ⊆ X → HasData c X Y r) :
    ∀ Y, Full Y → Y ⊆ X → HasData c X Y (r + 1) :=
  data_step' c X hn ht hz hX r ih

/-! ## L6: the combinatorial core -/

theorem main_nested (c : Sym2 (W × W) → Fin (k + 1)) (hn : Nested c) (ht : NoTri c) :
    HasZeroStock c := by
  by_contra hz
  obtain ⟨X, hX⟩ := exists_goodX c hn hz
  have key : ∀ r, ∀ Y, Full Y → Y ⊆ X → HasData c X Y r := by
    intro r
    induction r with
    | zero => exact fun Y hY _ => data_base c X Y hY
    | succ r ih => exact data_step c X hn ht hz hX r ih
  obtain ⟨d, hd⟩ := key k X hX.1 subset_rfl
  exact data_top c X X hX subset_rfl d hd

theorem zeroStock_of_noTri (c : Sym2 (W × W) → Fin (k + 1)) (ht : NoTri c) : HasZeroStock c :=
  zeroStock_of_nestify c ht (main_nested _ (nestify_nested c) (nestify_noTri c ht))

end Core

/-! ## The ordinal omega_1 -/

/-- The copy of omega_1 used for rows and columns. -/
abbrev Om : Type u := (Ordinal.omega.{u} 1).ToType

theorem l7_card : #Om.{u} = ℵ_ 1 := by
  rw [Cardinal.mk_toType, Ordinal.card_omega]

instance : CountableIio Om.{u} :=
  ⟨fun a => by
    have h := Cardinal.mk_Iio_lt a (by
      rw [l7_card, Cardinal.ord_aleph]; exact (Ordinal.type_toType _).symm)
    rw [l7_card] at h
    exact Cardinal.le_aleph0_iff_set_countable.1
      (not_lt.1 fun h' => (Cardinal.aleph_one_le_iff.2 h').not_gt h)⟩

instance : Uncountable Om.{u} := by
  rw [← not_countable_iff, ← Cardinal.mk_le_aleph0_iff, l7_card, not_le]
  exact Cardinal.aleph0_lt_aleph_one

theorem typeLT_Om : typeLT Om.{u} = Ordinal.omega.{u} 1 := Ordinal.type_toType _

theorem iso_sq : Nonempty ((Ordinal.omega.{u} 1 ^ 2).ToType ≃o Om.{u} ×ₗ Om.{u}) := by
  have h : typeLT (Ordinal.omega.{u} 1 ^ 2).ToType = typeLT (Om.{u} ×ₗ Om.{u}) := by
    have e : typeLT (Om.{u} ×ₗ Om.{u}) = (typeLT Om.{u}) * (typeLT Om.{u}) := rfl
    rw [Ordinal.type_toType, e, typeLT_Om, pow_two]
  exact ⟨OrderIso.ofRelIsoLT (Ordinal.type_eq.1 h).some⟩

/-! ## L7: order type of a stock -/

theorem l7_le {α β : Type u} [LinearOrder α] [WellFoundedLT α] [LinearOrder β] [WellFoundedLT β]
    (f : α → β) (hf : StrictMono f) : typeLT α ≤ typeLT β :=
  Ordinal.type_le_iff'.2 ⟨(OrderEmbedding.ofStrictMono f hf).ltEmbedding⟩

theorem l7_om_le {α : Type u} [LinearOrder α] [WellFoundedLT α] {T : Set α} (h : ¬ T.Countable) :
    Ordinal.omega.{u} 1 ≤ typeLT T := by
  rw [← Cardinal.ord_aleph, Cardinal.ord_le, Ordinal.card_type]
  exact Cardinal.aleph_one_le_iff.2 (not_le.1 (mt Cardinal.le_aleph0_iff_set_countable.1 h))

theorem stock_typeLT (S : ℕ → Set (Om.{u} × Om.{u})) (r : ℕ → Om.{u}) (hS : IsStock S r) :
    typeLT (toLex '' ⋃ n, S n : Set (Om.{u} ×ₗ Om.{u})) = Ordinal.omega.{u} 1 * Ordinal.omega0 := by
  have hT : typeLT (ULift.{u} ℕ ×ₗ Om.{u}) = Ordinal.omega.{u} 1 * Ordinal.omega0 := by
    have e : typeLT (ULift.{u} ℕ ×ₗ Om.{u}) = (typeLT Om.{u}) * (typeLT (ULift.{u} ℕ)) := rfl
    rw [e, typeLT_Om, Ordinal.type_lt_ulift, Ordinal.type_nat_lt, Ordinal.lift_omega0]
  rw [← hT]
  apply le_antisymm
  · have hm : ∀ p : (toLex '' ⋃ n, S n : Set (Om.{u} ×ₗ Om.{u})), ∃ n, ofLex p.1 ∈ S n := by
      rintro ⟨_, x, hx, rfl⟩
      exact mem_iUnion.1 hx
    choose i hi using hm
    refine l7_le (fun p => toLex (ULift.up (i p), (ofLex p.1).2)) fun p q h => ?_
    have h' : p.1 < q.1 := h
    have hp := hS.row _ _ (hi p)
    have hq := hS.row _ _ (hi q)
    rcases Prod.Lex.lt_iff.1 h' with h | ⟨h1, h2⟩
    · rw [hp, hq] at h
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (hS.mono.lt_iff_lt.1 h))
    · rw [hp, hq] at h1
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨congrArg ULift.up (hS.mono.injective h1), h2⟩)
  · have he : ∀ n, ∃ e : Om.{u} → Om.{u} ×ₗ Om.{u}, StrictMono e ∧ ∀ x, ofLex (e x) ∈ S n := by
      intro n
      have hc : ¬ (ofLex ⁻¹' S n : Set (Om.{u} ×ₗ Om.{u})).Countable := fun h =>
        hS.thick n (h.preimage toLex.injective)
      obtain ⟨f⟩ := Ordinal.type_le_iff'.1 (typeLT_Om.{u}.trans_le (l7_om_le hc))
      exact ⟨fun x => (f x).1, fun a b h => f.map_rel_iff.2 h, fun x => (f x).2⟩
    choose e he hm using he
    refine l7_le (fun q => ⟨e (ofLex q).1.down (ofLex q).2,
      ofLex (e _ _), mem_iUnion.2 ⟨_, hm _ _⟩, rfl⟩) ?_
    rintro ⟨⟨m⟩, x⟩ ⟨⟨n⟩, y⟩ h
    rcases Prod.Lex.lt_iff.1 h with h | ⟨h1, h2⟩
    · show e m x < e n y
      refine Prod.Lex.lt_iff.2 (Or.inl ?_)
      rw [hS.row _ _ (hm m x), hS.row _ _ (hm n y)]
      exact hS.mono h
    · cases h1
      exact he m h2


/-- Order type is invariant under an order isomorphism applied to a subset. -/
theorem typeLT_image_orderIso {α : Type u} {β : Type u} [LinearOrder α] [WellFoundedLT α]
    [LinearOrder β] [WellFoundedLT β] (e : α ≃o β) (T : Set α) :
    typeLT (e '' T) = typeLT T := by
  let g : T → e '' T := fun t => ⟨e t, mem_image_of_mem e t.2⟩
  have hg : StrictMono g := fun a b h => by
    show e a < e b
    exact e.strictMono h
  have hs : Function.Surjective g := by
    rintro ⟨_, t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩
  exact (RelIso.ordinalType_congr (hg.orderIsoOfSurjective g hs).toRelIsoLT).symm

open Cardinal Ordinal in
theorem final : ∀ k : ℕ, OrdinalMultiColorRamsey.{u} (ω_ 1 ^ 2) (ω_ 1 * ω) 3 k := by
  intro k col
  obtain ⟨e⟩ := iso_sq.{u}
  let f : Om.{u} × Om.{u} → (ω_ 1 ^ 2 : Ordinal.{u}).ToType := fun p => e.symm (toLex p)
  have hf : Function.Injective f := fun p q h => by
    simpa [f] using h
  let c : Sym2 (Om.{u} × Om.{u}) → Fin (k + 1) := fun z => col (z.map f)
  have hc : ∀ x y, c s(x, y) = col s(f x, f y) := fun x y => rfl
  by_cases ht : NoTri c
  · left
    obtain ⟨S, r, hS, hz⟩ := zeroStock_of_noTri c ht
    refine ⟨f '' ⋃ n, S n, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      have hne : x ≠ y := fun h => hxy (h ▸ rfl)
      rw [← hc]
      exact hz x hx y hy hne
    · have himg : f '' ⋃ n, S n = e.symm '' (toLex '' ⋃ n, S n) := by
        rw [Set.image_image]
      rw [himg, typeLT_image_orderIso, stock_typeLT S r hS]
  · right
    have ht' : ∃ x y z : Om.{u} × Om.{u}, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ c s(x, y) ≠ 0 ∧
        c s(x, z) = c s(x, y) ∧ c s(y, z) = c s(x, y) := by
      by_contra hno
      exact ht fun x y z a b d g h l => hno ⟨x, y, z, a, b, d, g, h, l⟩
    obtain ⟨x, y, z, hxy, hxz, hyz, h0, h1, h2⟩ := ht'
    obtain ⟨i, hi⟩ : ∃ i : Fin k, c s(x, y) = i.succ := by
      obtain ⟨i, hi⟩ := Fin.exists_succ_eq.2 h0
      exact ⟨i, hi.symm⟩
    have fxy : f x ≠ f y := hf.ne hxy
    have fxz : f x ≠ f z := hf.ne hxz
    have fyz : f y ≠ f z := hf.ne hyz
    refine ⟨i, {f x, f y, f z}, ?_, ?_⟩
    · have exy : col s(f x, f y) = i.succ := by rw [← hc]; exact hi
      have exz : col s(f x, f z) = i.succ := by rw [← hc, h1]; exact hi
      have eyz : col s(f y, f z) = i.succ := by rw [← hc, h2]; exact hi
      intro a ha b hb hab
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hab
        | assumption
        | (rw [Sym2.eq_swap]; assumption)
    · rw [Cardinal.mk_insert (by simp [fxy, fxz]), Cardinal.mk_insert (by simp [fyz]),
        Cardinal.mk_singleton]
      norm_num

end E1171

theorem OMA.solution : type_of% @Erdos1171.erdos_1171 := fun k => E1171.final k
