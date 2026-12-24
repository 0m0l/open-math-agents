import OMAStatements.S_mo_287431
import Mathlib

/-!
# Orders induced on classical Laver tables
Source: https://mathoverflow.net/questions/287431/obtaining-linear-orderings-on-the-classical-laver-tables-from-large-cardinals
Credit: @Cameron-Lyons

Fix j as in the question. Use strict orders and enumerate the
labels in canonical order L, so that Fin's usual order is L.
Take the restriction of an embedding f to mean x ↦ f(x) ∩ V_θ,
as required for the congruence. With x ∩ V_θ in place of that
expression the displayed definition in the question would
give exactly the same restriction for every embedding.

1. A criterion for every n. Take X = V_κ. For each ordered pair
of distinct labels form the ordered pair s of restriction codes
at its first split, as in the question. Put S ∈ D i k iff
s ∈ j^m(S), taking m large enough that s ∈ j^m(X × X). This
test stabilizes by coherence (apply j^m to j(S) ∩ X² = S).
Elementarity gives an ultrafilter, countably complete since
j fixes ω, and interchanging i,k swaps coordinates. Use principal
ultrafilters on the diagonal. Thus completeData holds. By the
definition of the induced comparison, a given strict order r is
obtainable iff induced D r. The first equivalence below tests
for exactly these r, for each j, without quantifying over orders
on X. If j may vary, take the union over j.

Concretely, an obstruction is a nonempty finite cyclic word
in requested comparisons, repetitions allowed, for which every
assignment of large edge sets admits a closed walk spelling
that word. To break all words simultaneously, intersect choices
for individual words, using countable completeness. Extend the
resulting acyclic relation to a linear order. This criterion is
intrinsic to the comparison ultrafilters. It need not be a
finite algorithm in n alone.

2. Independent switches. Use the usual Laver correspondence
between application powers and positive residues. Let j_1 = j,
j_{h+1} = j_h * j, and γ_0,γ_1,... list the critical points
of the generated algebra increasingly. Modulo agreement up to
γ_d the quotient is A_d, with j_h labelled by h modulo 2^d
in 1,...,2^d. At γ_d + ω it is A_{d+1}, since the first
disagreements are critical points and the next one is higher.
In particular crit(j_h) = γ_{v₂(h)}. These are the standard
Laver table facts used here (see also R. Dougherty, Critical
points in an algebra of elementary embeddings, math/9205202,
and the references there).

The tree node b = 2^d + h - 1 (1 ≤ h ≤ 2^d) splits a residue
class into h and h + 2^d at the next level. All comparisons
across these two children use the same two codes at γ_d + ω.
Canonical L puts h first. Thus an induced order chooses a sign
at each node. For i < k in L assign their split the colour
of its lower code. For i < k < l the outer split is one of the
two adjacent splits, by convexity of the two children.

Choose a starting order on X inducing L as in the question.
Use any uniformly definable natural-number tag t of one code,
read in X and its elementary images. Large sets then see the
lower point first and its tag equal to that colour, precisely
the other clause of colours. The construction reverses a
comparison on X iff the tag of its lower endpoint belongs to S.
For three sorted points the two comparisons starting at the
least point have the same switch. This always gives an order,
and it induces the indicated signs. The Lean proof verifies the
criterion, the switches and injectivity on sets of used colours
for arbitrary data satisfying the stated hypotheses.

3. Here is an explicit tag giving at least 2^n orders, and at
least 2^(n+2) for n ≥ 4. Encode a triple of natural numbers.
For the code of f at θ = δ + ω record the numbers of distinct
left-associated powers of f modulo agreement up to δ and up
to θ, respectively, and the bit indicating whether δ is in
the ordinal range of f. Read θ from the domain V_{θ+1} and δ
as the greatest limit below θ. Use a default on invalid codes.
The bit is visible on inputs ≤ δ. Clipping cannot create δ.

For clarity, both power counts are intrinsic. At either limit
η encode H by R_H = {(x,y) ∈ V_η² | y ∈ H(x)}. This suffices
also on arbitrary inputs x ⊆ V_η, by testing y after truncating
x to V_α with rank(y) < α < η. For G * H take the union over
α < η of G(R_H ∩ V_α²) cut back to V_η². Indeed those input
sets belong to V_η, and the image segment at G(α) determines
the application relation on all pairs below G(α) by elementarity.
These segments cover V_η² since G(α) ≥ α. All such pairs are
themselves in V_η. Thus the calculation is available from the
codes inside a sufficiently large V_{j^m(κ)}. No parameter j
is used by the tag.

At the nodes h = 1 the first two entries are (2^d,2^(d+1)).
At depth 3 the two further nodes h = 2,3 both give (4,4).
Their power lists in A_3 and A_4 are respectively
  2,4,6,8   and  2,12,14,16
  3,4,7,8   and  3,12,15,16.
The bit separates them. Put k = j_2, so crit(k) = γ_1.
Since 3 * 2 = 8 in A_4, crit(j_3 * j_2) = γ_3, giving
j_3(γ_1) = γ_3. But γ_3 is not in the range of k. Indeed
j_3 = k * j. Take F = j restricted to ordinals below ρ large
enough that k(ρ) > γ_1. Then k(F)(γ_1) = γ_3. If γ_3 = k(ξ),
elementarity yields ξ ∈ range(F). Injectivity of k(F) would
give γ_1 ∈ range(k), impossible at the critical point.

4. Exact small counts. A left translation taking a pair to
distinct images identifies the two split signs because both L
and the induced order are preserved. Here is a certificate.
In A_N use the pair h,h+2^d at b = 2^d+h-1. The following
lines give b, then the multiplying labels, then their target
nodes in matching order. For distinct images e,f the target
is m + ((e-1) mod m) with m = 2^v₂(e-f).

N=2  1   1              3
N=3  1   3              7
     2   1,2            5,6
N=4  1   7              15
     2   3,5,6          11,13,14
     4   4              12
N=5  1   15             31
     2   7,11,13,14     23,27,29,30
     4   1,2,3,12       17,18,19,28
     8   4,8            20,24
     9   4,8            21,25
    10   4,8            22,26

Check by x*1 = x+1 cyclically and x*(y+1) = (x*y)*(x*1).
All identifications persist in larger tables by reduction.
Through level 5 the only remaining representatives are the
powers of two and (when present) 9,10. The tag separates all
of them, proving the counts 1,2,4,8,64,128 for n = 0,...,5.
The embedding interpretation and these finite computations
are the mathematical application of the formal theorem.
-/

namespace OMA.S_mo_287431

open Set Function Filter Relation
open scoped Classical

noncomputable section

/-! ## Strict orders extending acyclic relations -/

section

variable {I X : Type}

theorem order_extends {R : X → X → Prop} (h : ∀ x, ¬ TransGen R x x) :
    ∃ A : X → X → Prop, strict A ∧ ∀ x y, R x y → A x y := by
  let : IsPartialOrder X (ReflTransGen R) := {
    refl := fun _ => .refl
    trans := fun _ _ _ => ReflTransGen.trans
    antisymm := by
      intro x y a b
      rcases reflTransGen_iff_eq_or_transGen.mp a with ha | ha
      · exact ha.symm
      rcases reflTransGen_iff_eq_or_transGen.mp b with hb | hb
      · exact hb
      exact (h x (ha.trans hb)).elim
  }
  obtain ⟨s, hs, he⟩ := extend_partialOrder (ReflTransGen R)
  refine ⟨fun x y => s x y ∧ x ≠ y, ⟨fun _ hh => hh.2 rfl,?_,?_⟩,?_⟩
  · rintro x y z ⟨a,ha⟩ ⟨b,_⟩
    refine ⟨trans_of s a b,?_⟩
    rintro rfl
    exact ha (antisymm_of s a b)
  · intro x y hxy
    exact (total_of s x y).imp (fun h => ⟨h,hxy⟩) (fun h => ⟨h,hxy.symm⟩)
  · intro x y hxy
    refine ⟨he x y (.single hxy),?_⟩
    rintro rfl
    exact h x (.single hxy)

end

/-! ## Closed walks and the obstruction -/

section

variable {I X : Type}

def requested (r : I → I → Prop) (w : List (I × I)) :=
  w ≠ [] ∧ ∀ a ∈ w, r a.1 a.2

def graphOf (r : I → I → Prop) (E : Edges I X) (x y : X) :=
  ∃ i j, r i j ∧ (x,y) ∈ E i j

lemma walk_of_chain {E : Edges I X} {r : I → I → Prop} {x y : X}
    (h : TransGen (graphOf r E) x y) :
    ∃ w, requested r w ∧ walk E w x y := by
  induction h using TransGen.head_induction_on with
  | single h =>
    obtain ⟨i,j,hr,he⟩ := h
    exact ⟨[(i,j)], ⟨by simp, by simpa using hr⟩, y,he,rfl⟩
  | head h _ ih =>
    obtain ⟨i,j,hr,he⟩ := h
    obtain ⟨w,hw,hw'⟩ := ih
    refine ⟨(i,j)::w, ⟨List.cons_ne_nil _ _,?_⟩, _,he,hw'⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | h'
    · exact hr
    · exact hw.2 a h'

lemma shrink_walk {E F : Edges I X} (h : ∀ i j, E i j ⊆ F i j)
    {w : List (I × I)} {x y : X} (hw : walk E w x y) : walk F w x y := by
  induction w generalizing x with
  | nil => exact hw
  | cons a w ih =>
    obtain ⟨z,he,hz⟩ := hw
    exact ⟨z,h _ _ he,ih hz⟩

lemma strict_walk {E : Edges I X} {A : X → X → Prop} (ha : strict A)
    {r : I → I → Prop} (hE : ∀ i j, r i j → ∀ p ∈ E i j, A p.1 p.2)
    {w : List (I × I)} (hw : requested r w) {x y : X} (h : walk E w x y) :
    A x y := by
  induction w generalizing x with
  | nil => exact (hw.1 rfl).elim
  | cons a w ih =>
    obtain ⟨z,hz,he⟩ := h
    have hxz := hE _ _ (hw.2 a (List.mem_cons_self ..)) _ hz
    by_cases hnil : w = []
    · subst w
      exact (show z = y from he) ▸ hxz
    exact ha.2.1 x z y hxz (ih ⟨hnil,fun b hb => hw.2 b (List.mem_cons_of_mem _ hb)⟩ he)

end

/-! ## Simultaneous choice for countably many words -/

section

variable {I X : Type}

theorem cycle_test [Countable I] {D : DataSet I X} (hD : completeData D)
    (r : I → I → Prop) : induced D r ↔ ¬obstruction D r := by
  constructor
  · rintro ⟨A,hA,ha⟩ ⟨w,hw,hr,h⟩
    let E : Edges I X := fun i j => {p | r i j → A p.1 p.2}
    have hE : ∀ i j, E i j ∈ D i j := by
      intro i j
      by_cases hij : r i j
      · exact mem_of_superset (f := (D i j : Filter (X × X)))
          (ha i j hij) (fun _ hp _ => hp)
      · simp only [E,hij,false_implies,Set.ofPred_true]
        exact univ_mem (f := (D i j : Filter (X × X)))
    obtain ⟨x,hx⟩ := h E hE
    exact hA.1 x (strict_walk hA (r := r) (E := E) (fun _ _ h' _ hp => hp h') ⟨hw,hr⟩ hx)
  · intro hn
    have he : ∀ w : List (I × I), ∃ E : Edges I X, (∀ i j, E i j ∈ D i j) ∧
        (requested r w → ∀ x, ¬walk E w x x) := by
      intro w
      by_contra! h
      have hu : requested r w := by
        obtain ⟨hr,_⟩ := h (fun _ _ => Set.univ) (fun i j =>
          univ_mem (f := (D i j : Filter (X × X))))
        exact hr
      exact hn ⟨w,hu.1,hu.2,fun E hE => (h E hE).2⟩
    choose E hE hb using he
    let F : Edges I X := fun i j => ⋂ w, E w i j
    have hf (i j) : F i j ∈ D i j := by
      let : CountableInterFilter (D i j : Filter (X × X)) := hD.1 _ _
      exact countable_iInter_mem.mpr (fun w => hE w i j)
    have hac : ∀ x, ¬TransGen (graphOf r F) x x := by
      intro x hx
      obtain ⟨w,hw,hwalk⟩ := walk_of_chain hx
      exact hb w hw x (shrink_walk (fun i j => iInter_subset (fun t => E t i j) w) hwalk)
    obtain ⟨A,hA,ha⟩ := order_extends hac
    refine ⟨A,hA,?_⟩
    intro i j hij
    apply mem_of_superset (f := (D i j : Filter (X × X))) (hf i j)
    exact fun p hp => ha _ _ ⟨i,j,hij,hp⟩

end

/-! ## Independent flips in a linear order -/

section

variable {I : Type} [LinearOrder I]

lemma switch_strict (c : I → I → ℕ)
    (h : ∀ i j k, i < j → j < k → c i k = c i j ∨ c i k = c j k)
    (S : Set ℕ) : strict (flipBy c S) := by
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · rcases hx with h' | h' <;> exact (lt_irrefl x) h'.1
  · intro x y z hxy hyz
    rcases hxy with ⟨a,ha⟩ | ⟨a,ha⟩ <;> rcases hyz with ⟨b,hb⟩ | ⟨b,hb⟩
    · refine Or.inl ⟨a.trans b,?_⟩
      rcases h x y z a b with he | he
      · rwa [he]
      · rwa [he]
    · rcases lt_trichotomy x z with d | rfl | d
      · rcases h x z y d b with he | he
        · exact Or.inl ⟨d,he ▸ ha⟩
        · exact (ha (he.symm ▸ hb)).elim
      · exact (ha hb).elim
      · rcases h z x y d a with he | he
        · exact Or.inr ⟨d,he ▸ hb⟩
        · exact (ha (he ▸ hb)).elim
    · rcases lt_trichotomy x z with d | rfl | d
      · rcases h y x z a d with he | he
        · exact (hb (he.symm ▸ ha)).elim
        · exact Or.inl ⟨d,he ▸ hb⟩
      · exact (hb ha).elim
      · rcases h y z x b d with he | he
        · exact (hb (he ▸ ha)).elim
        · exact Or.inr ⟨d,he ▸ ha⟩
    · refine Or.inr ⟨b.trans a,?_⟩
      rcases h z y x b a with he | he
      · rwa [he]
      · rwa [he]
  · intro x y hxy
    rcases lt_or_gt_of_ne hxy with h' | h'
    · by_cases he : c x y ∈ S
      · exact Or.inr (Or.inr ⟨h',he⟩)
      · exact Or.inl (Or.inl ⟨h',he⟩)
    · by_cases he : c y x ∈ S
      · exact Or.inl (Or.inr ⟨h',he⟩)
      · exact Or.inr (Or.inl ⟨h',he⟩)

end

/-! ## Realizing and distinguishing the signs -/

section

variable {I X : Type} [LinearOrder I] [LinearOrder X]

lemma realized {D : DataSet I X} (hD : completeData D) {t : X → ℕ}
    {c : I → I → ℕ} (hc : colours D t c) (S : Set ℕ) :
    induced D (flipBy c S) := by
  let b : X → X → ℕ := fun x _ => t x
  refine ⟨flipBy b S, switch_strict b (fun _ _ _ _ _ => Or.inl rfl) S,?_⟩
  intro i j hij
  rcases hij with ⟨h,hnot⟩ | ⟨h,hyes⟩
  · apply mem_of_superset (f := (D i j : Filter (X × X))) (hc.2 i j h)
    intro p hp
    exact Or.inl ⟨hp.1,(show t p.1 ∉ S from hp.2.symm ▸ hnot)⟩
  · rw [hD.2 j i h.ne, Ultrafilter.mem_map]
    apply mem_of_superset (f := (D j i : Filter (X × X))) (hc.2 j i h)
    intro p hp
    exact Or.inr ⟨hp.1,(show t p.1 ∈ S from hp.2.symm ▸ hyes)⟩

lemma distinct (c : I → I → ℕ) : InjOn (flipBy c) {S | S ⊆ used c} := by
  have sub : ∀ S T : Set ℕ, S ⊆ used c → flipBy c S = flipBy c T → S ⊆ T := by
    intro S T hS he v hv
    obtain ⟨i,j,hij,rfl⟩ := hS hv
    have hr : flipBy c S j i := Or.inr ⟨hij,hv⟩
    rw [he] at hr
    exact (hr.resolve_left (fun h => hij.not_gt h.1)).2
  exact fun S hS T hT he => Subset.antisymm (sub S T hS he) (sub T S hT he.symm)

end

end

end OMA.S_mo_287431

open OMA.S_mo_287431

theorem OMA.solution : type_of% @OMA.S_mo_287431.main := by
  intro n X _ D hD
  refine ⟨fun r _ => cycle_test hD r,?_⟩
  intro t c hc
  exact ⟨fun S => ⟨switch_strict c hc.1 S,realized hD hc S⟩, distinct c⟩
