import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1

/-!
# Sumner's bound under a minimum semidegree condition
Credit: @neeldhara.

The theorem embed_tree_in_band proves the five-or-more-leaves case in every
tournament on 2n-2 vertices with all outdegrees between n-4 and n+1.
We pin a signed leaf group, greedily embed the core while avoiding one
specified configuration, then use Hall's theorem to attach every leaf.
The final declaration specializes this result to the registered reduction.

The signed-parent Hall count builds on Stefano299's PR 94945. The proof
rules out its two small equality cases by the global adjacency structure
of a pair or a triple. The tree adapter uses the forest-extension lemma from R4. Its proof that
two leaves cannot be adjacent is adapted from Stefano299's PR 94945.
-/

/- Two uniqueness facts for extremal Hall obstructions, and a greedy embedding
lemma for a rooted tree given in parent-before-child order. -/

namespace SumnerPartial

variable {V : Type*} {G : Digraph V}

/-- The ordered pair has opposite adjacencies to every third vertex. -/
def OppositePair (G : Digraph V) (x y : V) : Prop :=
  G.Adj x y ∧ ∀ z, z ≠ x → z ≠ y → (G.Adj x z ↔ ¬ G.Adj y z)

theorem oppositePair_right_unique (hG : G.IsTournament) {x y z : V}
    (hy : OppositePair G x y) (hz : OppositePair G x z) : y = z := by
  by_contra h
  have hzx : z ≠ x := by rintro rfl; exact hG.1 z hz.1
  have hyx : y ≠ x := by rintro rfl; exact hG.1 y hy.1
  have hnyz := (hy.2 z hzx (Ne.symm h)).mp hz.1
  have hnzy := (hz.2 y hyx h).mp hy.1
  exact hnyz ((hG.2 y z h).mpr hnzy)

theorem oppositePair_left_unique (hG : G.IsTournament) {x y z : V}
    (hx : OppositePair G x z) (hy : OppositePair G y z) : x = y := by
  by_contra h
  have hxz : x ≠ z := by rintro rfl; exact hG.1 x hx.1
  have hyz : y ≠ z := by rintro rfl; exact hG.1 y hy.1
  have hxy := (hx.2 y (Ne.symm h) hyz).mpr ((hG.2 y z hyz).mp hy.1)
  have hyx := (hy.2 x h hxz).mpr ((hG.2 x z hxz).mp hx.1)
  exact ((hG.2 x y h).mp hxy) hyx

/-- The three vertices form a directed cycle, and every outside vertex has
the same adjacency to all three. The cyclic order of the arguments is free. -/
def HomogeneousCycle (G : Digraph V) (x y z : V) : Prop :=
  ((G.Adj x y ∧ G.Adj y z ∧ G.Adj z x) ∨
   (G.Adj y x ∧ G.Adj x z ∧ G.Adj z y)) ∧
  ∀ w, w ≠ x → w ≠ y → w ≠ z →
    (G.Adj x w ↔ G.Adj y w) ∧ (G.Adj y w ↔ G.Adj z w)

theorem homogeneousCycle_unique (hG : G.IsTournament) {x y z w : V}
    (hz : HomogeneousCycle G x y z) (hw : HomogeneousCycle G x y w) : z = w := by
  by_contra h
  have edge_ne : ∀ {a b : V}, G.Adj a b → a ≠ b := by
    rintro a b hab rfl
    exact hG.1 a hab
  rcases hw.1 with ⟨_, hyw, hwx⟩ | ⟨_, hxw, hwy⟩
  · have hxw := (hz.2 w (edge_ne hwx) (edge_ne hyw).symm (Ne.symm h)).1.mpr hyw
    exact ((hG.2 w x (edge_ne hwx)).mp hwx) hxw
  · have hyw := (hz.2 w (edge_ne hxw).symm (edge_ne hwy) (Ne.symm h)).1.mp hxw
    exact ((hG.2 w y (edge_ne hwy)).mp hwy) hyw

/-- A length-`m` parent-before-child ordering starts at `root`. The signed
neighborhood for each edge is encoded by `choices i (f (parent i))`.
At each insertion one further vertex may be forbidden as a function of the
earlier images. A list of at least `m` choices suffices if it omits the
parent, as any open tournament neighborhood does. -/
theorem greedy_with_one_exclusion [DecidableEq V]
    (m : ℕ) (root : V) (parent : ℕ → ℕ)
    (choices : ℕ → V → Finset V) (ban : ℕ → (ℕ → V) → Finset V)
    (hp : ∀ i, 0 < i → i < m → parent i < i)
    (hn : ∀ i, 0 < i → i < m → ∀ x, m ≤ (choices i x).card)
    (hloop : ∀ i x, x ∉ choices i x)
    (hb : ∀ i f, (ban i f).card ≤ 1)
    (hprefix : ∀ i f g, (∀ j, j < i → f j = g j) → ban i f = ban i g) :
    ∃ f : ℕ → V, f 0 = root ∧
      (∀ i j, i < m → j < m → f i = f j → i = j) ∧
      ∀ i, 0 < i → i < m →
        f i ∈ choices i (f (parent i)) ∧ f i ∉ ban i f := by
  classical
  have build : ∀ t, t ≤ m → ∃ f : ℕ → V, f 0 = root ∧
      (∀ i j, i < t → j < t → f i = f j → i = j) ∧
      ∀ i, 0 < i → i < t →
        f i ∈ choices i (f (parent i)) ∧ f i ∉ ban i f := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨fun _ => root, rfl, by omega, by omega⟩
    | succ t ih =>
      intro htm
      by_cases ht : t = 0
      · subst t
        exact ⟨fun _ => root, rfl, by omega, by omega⟩
      obtain ⟨f, hf, hinj, hedge⟩ := ih (by omega)
      let used := (Finset.range t).image f
      let p := parent t
      have hpt : p < t := hp t (by omega) (by omega)
      have hmem : f p ∈ used := Finset.mem_image_of_mem _ (Finset.mem_range.mpr hpt)
      have hu : used.card ≤ t :=
        Finset.card_image_le.trans (Finset.card_range t).le
      have he := Finset.card_erase_of_mem hmem
      have hsmall : ((used.erase (f p)) ∪ ban t f).card < (choices t (f p)).card := by
        have := Finset.card_union_le (used.erase (f p)) (ban t f)
        have := hb t f
        have := hn t (by omega) (by omega) (f p)
        omega
      obtain ⟨z, hz, hzavoid⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
      have hban : z ∉ ban t f := fun h => hzavoid (Finset.mem_union_right _ h)
      have hnew : z ∉ used := by
        intro h
        have hne : z ≠ f p := by intro heq; exact hloop t (f p) (heq ▸ hz)
        exact hzavoid (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne,h⟩))
      let g := Function.update f t z
      have hsame : ∀ i, i < t → g i = f i :=
        fun i hi => Function.update_of_ne (Nat.ne_of_lt hi) _ _
      have hnow : g t = z := Function.update_self ..
      refine ⟨g, (hsame 0 (by omega)).trans hf, ?_, ?_⟩
      · intro i j hi hj hij
        by_cases hit : i = t <;> by_cases hjt : j = t
        · exact hit.trans hjt.symm
        · subst i
          rw [hnow, hsame j (by omega)] at hij
          exact False.elim (hnew (hij ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega : j < t))))
        · subst j
          rw [hnow, hsame i (by omega)] at hij
          exact False.elim (hnew (hij ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega : i < t))))
        · exact hinj i j (by omega) (by omega) (by simpa only [hsame i (by omega),hsame j (by omega)] using hij)
      · intro i hi him
        by_cases hit : i = t
        · subst i
          rw [hnow, hsame (parent t) hpt, hprefix t g f hsame]
          exact ⟨hz,hban⟩
        · have hit' : i < t := by omega
          have hpi := hp i hi (by omega)
          rw [hsame i hit', hsame (parent i) (by omega),
            hprefix i g f (fun j hj => hsame j (by omega))]
          exact hedge i hi hit'
  exact build m (Nat.le_refl _)

end SumnerPartial

namespace SumnerPartial

/-- A rooted tree can be numbered starting at its specified root. Every
other vertex has exactly one adjacent vertex with an earlier number. -/
theorem exists_rooted_order {W : Type*} [Fintype W] (T : SimpleGraph W)
    (hT : T.IsTree) (root : W) :
    ∃ rank : W → ℕ, rank root = 0 ∧ Function.Injective rank ∧
      (∀ w, rank w < Fintype.card W) ∧
      ∀ w, w ≠ root → ∃! p, T.Adj p w ∧ rank p < rank w := by
  classical
  generalize hm : Fintype.card W = m
  induction m using Nat.strong_induction_on generalizing W with
  | h m ih =>
    by_cases hm1 : m ≤ 1
    · have huniq : ∀ a b : W, a = b := by
        intro a b
        by_contra h
        have := Fintype.one_lt_card_iff.mpr ⟨a, b, h⟩
        omega
      refine ⟨fun _ => 0, rfl, fun x y _ => huniq x y, ?_, ?_⟩
      · intro w
        let : Nonempty W := ⟨w⟩
        change 0 < m
        have := Fintype.card_pos (α := W)
        omega
      · intro w hw
        exact (hw (huniq w root)).elim
    let : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨l₁, l₂, hne, h₁, h₂⟩ := hT.exists_ne_and_degree_eq_one
    obtain ⟨l, hl, hd⟩ : ∃ l, l ≠ root ∧ T.degree l = 1 := by
      by_cases h : l₁ = root
      · exact ⟨l₂, fun he => hne (h.trans he.symm), h₂⟩
      · exact ⟨l₁, h, h₁⟩
    let S : Set W := {l}ᶜ
    have hr : root ∈ S := Ne.symm hl
    have hs : (T.induce S).IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hd, hT.isAcyclic.induce S⟩
    have hsc : Fintype.card S + 1 = m := by
      have h := Fintype.card_compl_set ({l} : Set W)
      have hpos : 0 < Fintype.card W := Fintype.card_pos
      simp only [Fintype.card_unique] at h
      change Fintype.card ↥({l} : Set W)ᶜ + 1 = m
      omega
    obtain ⟨r, hr0, hri, hrlt, hparent⟩ := ih (Fintype.card S) (by omega) (T.induce S) hs ⟨root,hr⟩ rfl
    let R (w : W) : ℕ := if hw : w = l then Fintype.card S else r ⟨w,hw⟩
    have hRl : R l = Fintype.card S := by simp [R]
    have hRs (w : S) : R w.val = r w := by simp [R, show w.val ≠ l from w.2]
    refine ⟨R, (hRs ⟨root,hr⟩).trans hr0, ?_, ?_, ?_⟩
    · intro a b hab
      by_cases ha : a = l <;> by_cases hb : b = l
      · exact ha.trans hb.symm
      · rw [ha,hRl,hRs ⟨b,hb⟩] at hab
        have := hrlt ⟨b,hb⟩
        omega
      · rw [hb,hRl,hRs ⟨a,ha⟩] at hab
        have := hrlt ⟨a,ha⟩
        omega
      · rw [hRs ⟨a,ha⟩,hRs ⟨b,hb⟩] at hab
        exact congrArg Subtype.val (hri hab)
    · intro w
      by_cases hw : w = l
      · rw [hw,hRl]
        omega
      · rw [hRs ⟨w,hw⟩]
        have := hrlt ⟨w,hw⟩
        omega
    · intro w hw
      by_cases he : w = l
      · subst w
        have hc : (T.neighborFinset l).card = 1 := by simpa using hd
        obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hc
        have hneigh (u : W) : T.Adj u l ↔ u = p := by
          rw [SimpleGraph.adj_comm, ← SimpleGraph.mem_neighborFinset, hp, Finset.mem_singleton]
        have hpne : p ≠ l := T.ne_of_adj ((hneigh _).mpr rfl)
        refine ⟨p, ⟨(hneigh _).mpr rfl, ?_⟩, fun y hy => (hneigh y).mp hy.1⟩
        rw [hRl, hRs ⟨p,hpne⟩]
        exact hrlt _
      · have hwr : (⟨w,he⟩ : S) ≠ ⟨root,hr⟩ := fun h => hw (congrArg Subtype.val h)
        obtain ⟨p, hp, hu⟩ := hparent ⟨w,he⟩ hwr
        refine ⟨p.val, ⟨hp.1, ?_⟩, ?_⟩
        · rw [hRs p, hRs ⟨w,he⟩]
          exact hp.2
        · intro y hy
          have hyl : y ≠ l := by
            intro h
            have hlt := hy.2
            rw [h,hRl,hRs ⟨w,he⟩] at hlt
            have := hrlt ⟨w,he⟩
            omega
          apply congrArg Subtype.val (hu ⟨y,hyl⟩ ⟨hy.1,?_⟩)
          simpa only [← hRs ⟨y,hyl⟩, ← hRs ⟨w,he⟩] using hy.2

end SumnerPartial

/- Equality in the degree estimates for a deficient leaf-matching problem. -/
namespace SumnerHallGeometry

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- All available candidates are used at equality, including every candidate in the common
set of free neighbours of a deficient Hall set. -/
theorem row_eq_of_tight (P : V → Prop) [DecidablePred P]
    (C Z K : Finset V) (hK : K ⊆ C) (hblocked : ∀ x ∈ K, ¬ P x)
    (hfree : ∀ x, x ∉ C → P x → x ∈ Z)
    (htight : C.card + Z.card ≤ (univ.filter P).card + K.card) :
    univ.filter P = (C \ K) ∪ Z := by
  apply eq_of_subset_of_card_le
  · intro x hx
    have hp := (mem_filter.mp hx).2
    by_cases hc : x ∈ C
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hc, fun hk => hblocked x hk hp⟩)
    · exact mem_union_right _ (hfree x hc hp)
  · calc
      _ ≤ (C \ K).card + Z.card := card_union_le _ _
      _ ≤ _ := by
        rw [card_sdiff_of_subset hK]
        have := card_le_card hK
        omega

/-- An outgoing parent and an incoming parent at equality have opposite relations with
every third vertex. In particular the ordered pair can be avoided during greedy embedding. -/
theorem tight_opposite_parents
    (R : V → V → Prop) [DecidableRel R] (hloop : ∀ x, ¬ R x x)
    (C Z : Finset V) {p q : V} (hpq : p ≠ q) (hp : p ∈ C) (hq : q ∈ C)
    (hfreep : ∀ x, x ∉ C → R p x → x ∈ Z)
    (hfreeq : ∀ x, x ∉ C → R x q → x ∈ Z)
    (hdegp : C.card + Z.card ≤ (univ.filter (R p)).card + 1)
    (hdegq : C.card + Z.card ≤ (univ.filter (fun x => R x q)).card + 1) :
    R p q ∧ ∀ z, z ≠ p → z ≠ q → (R p z ↔ R z q) := by
  classical
  have eqp := row_eq_of_tight (R p) C Z {p} (by simpa using hp)
    (by simpa using hloop p) hfreep (by simpa using hdegp)
  have eqq := row_eq_of_tight (fun x => R x q) C Z {q} (by simpa using hq)
    (by simpa using hloop q) hfreeq (by simpa using hdegq)
  have rows (z : V) : (R p z ↔ (z ∈ C ∧ z ≠ p) ∨ z ∈ Z) ∧
      (R z q ↔ (z ∈ C ∧ z ≠ q) ∨ z ∈ Z) := by
    constructor
    · simpa using Finset.ext_iff.mp eqp z
    · simpa using Finset.ext_iff.mp eqq z
  refine ⟨(rows q).1.mpr (Or.inl ⟨hq, hpq.symm⟩), ?_⟩
  intro z hzp hzq
  simp [((rows z).1), ((rows z).2), hzp, hzq]

private theorem tight_two (R : V → V → Prop) [DecidableRel R]
    (hloop : ∀ x, ¬ R x x) (C Z : Finset V) {p q : V}
    (hpq : p ≠ q) (hp : p ∈ C) (hq : q ∈ C) (hbad : ¬ R p q)
    (hfree : ∀ x, x ∉ C → R p x → x ∈ Z)
    (hdegree : C.card + Z.card ≤ (univ.filter (R p)).card + 2) :
    ∀ z, (R p z ↔ (z ∈ C ∧ z ≠ p ∧ z ≠ q) ∨ z ∈ Z) := by
  classical
  have eqp := row_eq_of_tight (R p) C Z {p,q} (by
      intro x hx
      rcases mem_insert.mp hx with h | h
      · exact h ▸ hp
      · exact (mem_singleton.mp h) ▸ hq)
    (by simpa using And.intro (hloop p) hbad) hfree (by simpa [hpq] using hdegree)
  intro z
  simpa [and_assoc] using Finset.ext_iff.mp eqp z

/-- Three outgoing parents at equality form a cyclic triangle, and every outside vertex
has the same relation with all three. Apply this to the reverse tournament for incoming parents. -/
theorem tight_three_parents
    (R : V → V → Prop) [DecidableRel R] (hloop : ∀ x, ¬ R x x)
    (ht : ∀ x y, x ≠ y → (R x y ↔ ¬ R y x))
    (C Z : Finset V) {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
    (hfree : ∀ p ∈ ({a,b,c} : Finset V), ∀ x, x ∉ C → R p x → x ∈ Z)
    (hdegree : ∀ p ∈ ({a,b,c} : Finset V),
        C.card + Z.card ≤ (univ.filter (R p)).card + 2) :
    ((R a b ∧ R b c ∧ R c a) ∨ (R b a ∧ R c b ∧ R a c)) ∧
      ∀ z, z ≠ a → z ≠ b → z ≠ c → ((R a z ↔ R b z) ∧ (R b z ↔ R c z)) := by
  classical
  let T : Finset V := {a,b,c}
  have hma : a ∈ T := by simp [T]
  have hmb : b ∈ T := by simp [T]
  have hmc : c ∈ T := by simp [T]
  have row {p q : V} (hm : p ∈ T) (hp : p ∈ C) (hq : q ∈ C) (hpq : p ≠ q) (hqp : R q p) :=
    tight_two R hloop C Z hpq hp hq ((ht q p hpq.symm).mp hqp) (hfree p hm) (hdegree p hm)
  have cyc (x y w : V) (hx : x ∈ T) (hy : y ∈ T) (hw : w ∈ T)
      (xc : x ∈ C) (yc : y ∈ C) (wc : w ∈ C) (xy : x ≠ y) (yw : y ≠ w) (wx : w ≠ x)
      (edge : R x y) : R y w ∧ R w x := by
    have ry := row hy yc xc xy.symm edge
    have next := (ry w).mpr (Or.inl ⟨wc, yw.symm, wx⟩)
    have rw' := row hw wc yc yw.symm next
    exact ⟨next, (rw' x).mpr (Or.inl ⟨xc, wx.symm, xy⟩)⟩
  by_cases e : R a b
  · obtain ⟨e', e''⟩ := cyc a b c hma hmb hmc ha hb hc hab hbc hca e
    refine ⟨Or.inl ⟨e, e', e''⟩, ?_⟩
    intro z za zb zc
    simp [row hma ha hc hca.symm e'' z, row hmb hb ha hab.symm e z,
      row hmc hc hb hbc.symm e' z, za, zb, zc]
  · have e' := (ht b a hab.symm).mpr e
    obtain ⟨e'', e'''⟩ := cyc b a c hmb hma hmc hb ha hc hab.symm hca.symm hbc.symm e'
    refine ⟨Or.inr ⟨e', e''', e''⟩, ?_⟩
    intro z za zb zc
    simp [row hma ha hb hab e' z, row hmb hb hc hbc e''' z,
      row hmc hc ha hca e'' z, za, zb, zc]

/-- A signed parent rules out three or more omitted leaves at minimum semidegree
`n - 4`. Here `k` counts all leaves, and `d` counts omitted leaves. -/
theorem omitted_le_two (P : V → Prop) [DecidablePred P] (C Z : Finset V)
    (p : V) (hp : p ∈ C) (hloop : ¬ P p) (hfree : ∀ x, x ∉ C → P x → x ∈ Z)
    {k d n : ℕ} (hsize : C.card + k = n) (hdef : Z.card + d < k)
    (hdegree : n ≤ (univ.filter P).card + 4) : d ≤ 2 := by
  classical
  have hs : univ.filter P ⊆ (C.erase p) ∪ Z := by
    intro z hz
    have hP := (mem_filter.mp hz).2
    by_cases hc : z ∈ C
    · apply mem_union_left
      exact mem_erase.mpr ⟨fun e => hloop (e ▸ hP), hc⟩
    · exact mem_union_right _ (hfree z hc hP)
  have h := (card_le_card hs).trans (card_union_le _ _)
  rw [card_erase_of_mem hp] at h
  have hp' : 0 < C.card := card_pos.mpr ⟨p, hp⟩
  omega

/-- At the one-blocker bound there is at most one participating parent of a given sign. -/
theorem same_sign_card_le_one
    (R : V → V → Prop) [DecidableRel R] (hloop : ∀ x, ¬ R x x)
    (ht : ∀ x y, x ≠ y → (R x y ↔ ¬ R y x))
    (C Z A : Finset V) (hA : A ⊆ C)
    (hfree : ∀ p ∈ A, ∀ z, z ∉ C → R p z → z ∈ Z)
    (hdegree : ∀ p ∈ A, C.card + Z.card ≤ (univ.filter (R p)).card + 1) :
    A.card ≤ 1 := by
  classical
  have dom {p q : V} (hp : p ∈ A) (hq : q ∈ A) (hpq : p ≠ q) : R p q := by
    have hr := row_eq_of_tight (R p) C Z {p} (by simpa using hA hp)
      (by simpa using hloop p) (hfree p hp) (by simpa using hdegree p hp)
    have hmem : q ∈ (C \ {p}) ∪ Z :=
      mem_union_left _ (mem_sdiff.mpr ⟨hA hq, by simpa using hpq.symm⟩)
    rw [← hr] at hmem
    exact (mem_filter.mp hmem).2
  apply card_le_one.mpr
  intro p hp q hq
  by_contra h
  exact ((ht p q h).mp (dom hp hq h)) (dom hq hp (Ne.symm h))

/-- At the two-blocker bound there are at most three participating parents of a given sign. -/
theorem same_sign_card_le_three
    (R : V → V → Prop) [DecidableRel R] (hloop : ∀ x, ¬ R x x)
    (ht : ∀ x y, x ≠ y → (R x y ↔ ¬ R y x))
    (C Z A : Finset V) (hA : A ⊆ C)
    (hfree : ∀ p ∈ A, ∀ z, z ∉ C → R p z → z ∈ Z)
    (hdegree : ∀ p ∈ A, C.card + Z.card ≤ (univ.filter (R p)).card + 2) :
    A.card ≤ 3 := by
  classical
  by_contra! H
  obtain ⟨a,b,c,d,ha,hb,hc,hd,ab,ac,ad,bc,bd,cd⟩ := three_lt_card_iff.mp H
  have triangle {x y z : V} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
      (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) := by
    have hs : ({x,y,z} : Finset V) ⊆ A := by simp [insert_subset_iff, hx, hy, hz]
    exact tight_three_parents R hloop ht C Z xy yz xz.symm (hA hx) (hA hy) (hA hz)
      (fun p hp => hfree p (hs hp)) (fun p hp => hdegree p (hs hp))
  have hmod := (triangle ha hb hc ab ac bc).2 d ad.symm bd.symm cd.symm
  rcases (triangle ha hb hd ab ad bd).1 with ⟨_,hbd,hda⟩ | ⟨_,hdb,had⟩
  · exact ((ht d a ad.symm).mp hda) (hmod.1.mpr hbd)
  · exact ((ht d b bd.symm).mp hdb) (hmod.1.mp had)

end SumnerHallGeometry

/- Selection of the pinned signed group for the minimum-semidegree leaf argument. -/
namespace SumnerChooseGroup

open Finset

variable {L W V : Type*} [Fintype L] [DecidableEq L] [DecidableEq W]

/-- Leaves of sign `s` with common parent `x`. -/
def groupLeaves (par : L → W) (sign : L → Bool) (x : W) (s : Bool) : Finset L :=
  univ.filter (fun l => par l = x ∧ sign l = s)

omit [DecidableEq L] in
@[simp] theorem mem_groupLeaves (par : L → W) (sign : L → Bool) (x : W) (s : Bool) (l : L) :
    l ∈ groupLeaves par sign x s ↔ par l = x ∧ sign l = s := by simp [groupLeaves]

/-- When all groups have size one, first reserve three leaves of a common sign,
then pin any other leaf. Otherwise select any largest signed group. -/
theorem choose_group (par : L → W) (sign : L → Bool) (hk : 5 ≤ Fintype.card L) :
    ∃ q : L, let A := groupLeaves par sign (par q) (sign q)
      A.Nonempty ∧ (∀ x s, (groupLeaves par sign x s).card ≤ A.card) ∧
      (A.card = 1 → ∃ a b c : L, a ∉ A ∧ b ∉ A ∧ c ∉ A ∧
        sign a = sign b ∧ sign a = sign c ∧
        par a ≠ par b ∧ par b ≠ par c ∧ par c ≠ par a) := by
  classical
  let group := groupLeaves par sign
  have member (l : L) : l ∈ group (par l) (sign l) := by simp [group]
  have nonempty (l : L) : (group (par l) (sign l)).Nonempty := ⟨l,member l⟩
  have huniv : (univ : Finset L).Nonempty := card_pos.mp (by simpa using (show 0 < Fintype.card L by omega))
  obtain ⟨q,_,hq⟩ := univ.exists_max_image (fun l => (group (par l) (sign l)).card) huniv
  have largest (x : W) (s : Bool) : (group x s).card ≤ (group (par q) (sign q)).card := by
    rcases (group x s).eq_empty_or_nonempty with he | ⟨l,hl⟩
    · simp [he]
    have ⟨h1,h2⟩ := (mem_groupLeaves par sign x s l).mp hl
    rw [← h1, ← h2]
    exact hq l (mem_univ _)
  by_cases singleton : (group (par q) (sign q)).card = 1
  · have one (x : W) (s : Bool) : (group x s).card ≤ 1 := (largest x s).trans singleton.le
    have unique {a b : L} (h : par a = par b) (e : sign a = sign b) : a = b :=
      (card_le_one.mp (one _ _)) _ (member a) _ ((mem_groupLeaves ..).mpr ⟨h.symm,e.symm⟩)
    let part (s : Bool) := univ.filter (fun l : L => sign l = s)
    have hsum : (part true).card + (part false).card = Fintype.card L := by
      simpa [part] using card_filter_add_card_filter_not (s := (univ : Finset L)) (fun l => sign l = true)
    obtain ⟨s,hs⟩ : ∃ s : Bool, 2 < (part s).card := by
      by_cases ht : 2 < (part true).card
      · exact ⟨true,ht⟩
      · exact ⟨false,by omega⟩
    obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp hs
    have sa : sign a = s := (mem_filter.mp ha).2
    have sb : sign b = s := (mem_filter.mp hb).2
    have sc : sign c = s := (mem_filter.mp hc).2
    have hex : ((univ : Finset L) \ {a,b,c}).Nonempty := by
      apply card_pos.mp
      rw [card_sdiff_of_subset (subset_univ _), card_univ]
      have h := @card_le_three L _ a b c
      omega
    obtain ⟨r,hr⟩ := hex
    have hout := (mem_sdiff.mp hr).2
    have rone : (group (par r) (sign r)).card = 1 :=
      Nat.le_antisymm (one _ _) (card_pos.mpr (nonempty r))
    refine ⟨r,nonempty r,fun x v => (one x v).trans rone.ge,fun _ => ?_⟩
    have omit' {l : L} (hl : l ∈ ({a,b,c} : Finset L)) : l ∉ group (par r) (sign r) := by
      intro h
      obtain ⟨hp,hd⟩ := (mem_groupLeaves ..).mp h
      exact hout ((unique hp hd) ▸ hl)
    exact ⟨a,b,c,omit' (by simp),omit' (by simp),omit' (by simp),
      sa.trans sb.symm,sa.trans sc.symm,fun h => ab (unique h (sa.trans sb.symm)),
      fun h => bc (unique h (sb.trans sc.symm)),
      fun h => ac.symm (unique h (sc.trans sa.symm))⟩
  · exact ⟨q,nonempty q,largest,fun h => (singleton h).elim⟩

omit [DecidableEq L] in
/-- An injective embedding of the parents preserves a bound on the sizes of all signed groups,
including groups whose indicated parent is outside the image. -/
theorem group_bound_of_injective [DecidableEq V]
    (par : L → W) (sign : L → Bool) (f : W → V) (hf : Function.Injective f)
    {J : ℕ} (hmax : ∀ x s, (groupLeaves par sign x s).card ≤ J) :
    ∀ y s, (groupLeaves (f ∘ par) sign y s).card ≤ J := by
  intro y s
  by_cases hy : ∃ x, f x = y
  · obtain ⟨x,rfl⟩ := hy
    simpa [groupLeaves, hf.eq_iff] using hmax x s
  · have hempty : groupLeaves (f ∘ par) sign y s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro l hl
      exact hy ⟨par l, (mem_groupLeaves ..).mp hl |>.1⟩
    simp [hempty]

end SumnerChooseGroup

/- The Hall-matching step for a tournament of minimum semidegree at least `n - 4`.
The core is already embedded, with one high-degree leaf parent pinned. In each
of the two exceptional cases the hypotheses designate at most one configuration
to avoid during the construction of the core embedding. -/

namespace SumnerBandMatching

open Finset SumnerHallGeometry SumnerPartial

variable {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]

/-- Reverse the tournament to discuss incoming leaves as outgoing ones. -/
def directed (G : Digraph V) (sign : Bool) : Digraph V :=
  if sign then G else ⟨fun x y => G.Adj y x⟩

instance (G : Digraph V) [DecidableRel G.Adj] (s : Bool) : DecidableRel (directed G s).Adj := by
  cases s <;> dsimp [directed] <;> infer_instance

omit [Fintype V] [DecidableEq V] in
theorem tournament_directed (G : Digraph V) (hG : G.IsTournament) (s : Bool) :
    (directed G s).IsTournament := by
  cases s
  · exact ⟨hG.1, fun x y hxy => hG.2 y x hxy.symm⟩
  · exact hG

/-- The high-degree parent has at least `k` free neighbours. -/
theorem anchor_room (P : V → Prop) [DecidablePred P] (C : Finset V)
    (x : V) (hx : x ∈ C) (hloop : ¬ P x) {k : ℕ}
    (hdeg : C.card + k ≤ (univ.filter P).card + 1) :
    k ≤ ((univ.filter P) \ C).card := by
  have hs : (univ.filter P) ∩ C ⊆ C.erase x := by
    intro z hz
    obtain ⟨hp,hc⟩ := mem_inter.mp hz
    exact mem_erase.mpr ⟨fun e => hloop (e ▸ (mem_filter.mp hp).2), hc⟩
  have h := card_le_card hs
  rw [card_erase_of_mem hx] at h
  have h' := card_sdiff_add_card_inter (univ.filter P) C
  have hc := card_pos.mpr ⟨x,hx⟩
  omega

/-- This criterion applies to any number `k ≥ 5` of leaves. Only the maximum group
size `A.card` equal to one or two can yield an obstruction. On a maximum group of size
one choose an unpinned triple of one sign. On a maximum group of size two only a
specific pair can need avoidance, namely when the unpinned leaves all use that pair. -/
theorem match_signed_leaves
    (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsTournament)
    (C : Finset V) (par : L → V) (sign : L → Bool) (A : Finset L)
    (n : ℕ) (hsize : C.card + Fintype.card L = n) (horder : n ≤ Fintype.card V)
    (hk : 5 ≤ Fintype.card L) (hA : A.Nonempty)
    (hcore : ∀ l, par l ∈ C)
    (hdegree : ∀ l, n ≤ (univ.filter ((directed G (sign l)).Adj (par l))).card + 4)
    (hpin : ∀ l ∈ A, n ≤ (univ.filter ((directed G (sign l)).Adj (par l))).card + 1)
    (hmax : ∀ x s, (univ.filter (fun l => par l = x ∧ sign l = s)).card ≤ A.card)
    (htriple : A.card = 1 → ∃ a b c : L, a ∉ A ∧ b ∉ A ∧ c ∉ A ∧
      sign a = sign b ∧ sign a = sign c ∧
      par a ≠ par b ∧ par b ≠ par c ∧ par c ≠ par a ∧
      ¬ HomogeneousCycle (directed G (sign a)) (par a) (par b) (par c))
    (hpair : A.card = 2 → ∀ x y, x ≠ y →
      (∃ l ∉ A, sign l = true ∧ par l = x) →
      (∃ l ∉ A, sign l = false ∧ par l = y) →
      (∀ l, l ∉ A → par l = (if sign l then x else y)) →
      ¬ OppositePair G x y) :
    ∃ f : L → V, Function.Injective f ∧
      ∀ l, f l ∉ C ∧ (directed G (sign l)).Adj (par l) (f l) := by
  classical
  let pool (l : L) := (univ.filter ((directed G (sign l)).Adj (par l))) \ C
  suffices hh : ∀ S : Finset L, S.card ≤ (S.biUnion pool).card by
    obtain ⟨f,hi,hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' pool).mp hh
    exact ⟨f,hi,fun l => ⟨(mem_sdiff.mp (hf l)).2,(mem_filter.mp (mem_sdiff.mp (hf l)).1).2⟩⟩
  intro S
  by_contra! deficit
  let Z := S.biUnion pool
  let d := Fintype.card L - S.card
  have hlen : S.card + d = Fintype.card L := Nat.add_sub_of_le (card_le_univ S)
  have hdef : Z.card + d < Fintype.card L := by change (S.biUnion pool).card + d < _; omega
  have sfree {l : L} (hl : l ∈ S) : ∀ z, z ∉ C →
      (directed G (sign l)).Adj (par l) z → z ∈ Z :=
    fun z hzc he => mem_biUnion.mpr ⟨l, hl, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,he⟩, hzc⟩⟩
  have sno {l : L} (hl : l ∈ S) : l ∉ A := by
    intro ha
    have hlow := anchor_room ((directed G (sign l)).Adj (par l)) C (par l) (hcore l)
      ((tournament_directed G hG (sign l)).1 _) (by rw [hsize]; exact hpin l ha)
    have h := card_le_card (subset_biUnion_of_mem pool hl)
    change (pool l).card ≤ _ at h
    change Fintype.card L ≤ (pool l).card at hlow
    omega
  have ssub : S ⊆ univ \ A := fun l hl => mem_sdiff.mpr ⟨mem_univ _,sno hl⟩
  have apart : A.card ≤ d := by
    have h := card_le_card ssub
    rw [card_sdiff_of_subset (subset_univ A), card_univ] at h
    have := card_le_univ A
    omega
  obtain ⟨l₀, hl₀⟩ := card_pos.mp (show 0 < S.card by omega)
  have dsmall : d ≤ 2 := omitted_le_two ((directed G (sign l₀)).Adj (par l₀)) C Z
    (par l₀) (hcore _) ((tournament_directed G hG _).1 _) (sfree hl₀) hsize hdef (hdegree l₀)
  have full (heq : d = A.card) : S = univ \ A := by
    apply eq_of_subset_of_card_le ssub
    rw [card_sdiff_of_subset (subset_univ A), card_univ]
    omega
  let part (v : Bool) := S.filter (fun l => sign l = v)
  let P (v : Bool) := (part v).image par
  have pcore (v : Bool) : P v ⊆ C := by
    intro x hx
    obtain ⟨l,_,rfl⟩ := mem_image.mp hx
    exact hcore l
  have pinfo (v : Bool) {x : V} (hx : x ∈ P v) :
      (∀ z, z ∉ C → (directed G v).Adj x z → z ∈ Z) ∧
      n ≤ (univ.filter ((directed G v).Adj x)).card + 4 := by
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hx
    have hls : l ∈ S := (mem_filter.mp hl).1
    have e : sign l = v := (mem_filter.mp hl).2
    rw [← e]
    exact ⟨sfree hls,hdegree l⟩
  have hneA := card_pos.mpr hA
  by_cases hd : d = 2
  · have one (v : Bool) : (P v).card ≤ 1 := by
      have hh := tournament_directed G hG v
      apply same_sign_card_le_one (directed G v).Adj hh.1 hh.2 C Z _ (pcore v)
        (fun p hp => (pinfo v hp).1)
      intro p hp
      have := (pinfo v hp).2
      omega
    have plimit (v : Bool) : (part v).card ≤ A.card := by
      rcases (part v).eq_empty_or_nonempty with he | ⟨l, hl⟩
      · rw [he]; simp
      have hpar : par l ∈ P v := mem_image_of_mem _ hl
      have sub : part v ⊆ univ.filter (fun j => par j = par l ∧ sign j = v) := by
        intro j hj
        exact mem_filter.mpr ⟨mem_univ _, (card_le_one.mp (one v)) _ (mem_image_of_mem _ hj) _ hpar,
          (mem_filter.mp hj).2⟩
      exact (card_le_card sub).trans (hmax _ _)
    have hsum : (part true).card + (part false).card = S.card := by
      have h := card_filter_add_card_filter_not (s := S) (fun a => sign a = true)
      simpa [part] using h
    have ht' := plimit true
    have hf' := plimit false
    have a2 : A.card = 2 := by omega
    have hfull := full (by omega)
    obtain ⟨t, ht⟩ := card_pos.mp (show 0 < (part true).card by omega)
    obtain ⟨f, hf⟩ := card_pos.mp (show 0 < (part false).card by omega)
    have hpt : par t ∈ P true := mem_image_of_mem _ ht
    have hpf : par f ∈ P false := mem_image_of_mem _ hf
    have ⟨tfree,tdeg⟩ := pinfo true hpt
    have ⟨ffree,fdeg⟩ := pinfo false hpf
    change ∀ z, z ∉ C → G.Adj (par t) z → z ∈ Z at tfree
    change ∀ z, z ∉ C → G.Adj z (par f) → z ∈ Z at ffree
    change n ≤ (univ.filter (G.Adj (par t))).card + 4 at tdeg
    change n ≤ (univ.filter (fun z => G.Adj z (par f))).card + 4 at fdeg
    have distinct : par t ≠ par f := by
      intro e
      have sub : univ \ C ⊆ Z := by
        intro z hz
        have hzc := (mem_sdiff.mp hz).2
        have hzp : z ≠ par f := fun he => hzc (he ▸ hcore f)
        by_cases hedge : G.Adj z (par f)
        · exact ffree z hzc hedge
        · exact tfree z hzc (e ▸ (hG.2 _ _ hzp.symm).mpr hedge)
      have h := card_le_card sub
      rw [card_sdiff_of_subset (subset_univ C), card_univ] at h
      omega
    have hap := tight_opposite_parents G.Adj hG.1 C Z distinct (hcore t) (hcore f)
      tfree ffree (by omega) (by omega)
    apply (hpair a2 (par t) (par f) distinct
      ⟨t,sno (mem_filter.mp ht).1,(mem_filter.mp ht).2,rfl⟩
      ⟨f,sno (mem_filter.mp hf).1,(mem_filter.mp hf).2,rfl⟩ ?_) ?_
    · intro l hl
      have hs : l ∈ S := hfull ▸ mem_sdiff.mpr ⟨mem_univ _,hl⟩
      cases e : sign l with
      | true =>
        have p : par l ∈ P true := mem_image_of_mem par (mem_filter.mpr ⟨hs,e⟩)
        exact (card_le_one.mp (one true)) _ p _ hpt
      | false =>
        have p : par l ∈ P false := mem_image_of_mem par (mem_filter.mpr ⟨hs,e⟩)
        exact (card_le_one.mp (one false)) _ p _ hpf
    · exact ⟨hap.1, fun z hzt hzf => (hap.2 z hzt hzf).trans (hG.2 z (par f) hzf)⟩
  · have a1 : A.card = 1 := by omega
    have hfull := full (by omega)
    obtain ⟨a,b,c,ha,hb,hc,eb,ec,ab,bc,ca,no⟩ := htriple a1
    let v := sign a
    have member {l : L} (hu : l ∉ A) (hs : sign l = v) : par l ∈ P v := by
      apply mem_image_of_mem
      exact mem_filter.mpr ⟨hfull ▸ mem_sdiff.mpr ⟨mem_univ _,hu⟩, hs⟩
    have hs : ({par a,par b,par c} : Finset V) ⊆ P v := by
      simp [insert_subset_iff, member ha rfl, member hb eb.symm, member hc ec.symm]
    have hh := tournament_directed G hG v
    have tri := tight_three_parents (directed G v).Adj hh.1 hh.2 C Z ab bc ca
      (hcore a) (hcore b) (hcore c) (fun p hp => (pinfo v (hs hp)).1) (fun p hp => by
        have h := (pinfo v (hs hp)).2
        omega)
    exact no ⟨tri.1.imp_right (fun h => ⟨h.1,h.2.2,h.2.1⟩),tri.2⟩
end SumnerBandMatching

namespace SumnerBand

/-- At most one forbidden configuration must be avoided by the rooted core embedding. -/
inductive Avoidance (C : Type*) where
  | none
  | pair (a b : C) (hab : a ≠ b)
  | triple (s : Bool) (a b c : C) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)

def Avoidance.holds {C V : Type*} (avoid : Avoidance C) (G : Digraph V) (f : C → V) : Prop :=
  match avoid with
  | .none => True
  | .pair a b _ => ¬ SumnerPartial.OppositePair G (f a) (f b)
  | .triple s a b c _ _ _ =>
    ¬ SumnerPartial.HomogeneousCycle (SumnerBandMatching.directed G s) (f a) (f b) (f c)

end SumnerBand

/- A rooted core embedding need avoid only one possible completion at the final
member of the designated pair or triple in its chosen vertex order. -/
namespace SumnerBand

open Finset SumnerPartial

private theorem cycle_rotate {V : Type*} {G : Digraph V} {x y z : V}
    (h : HomogeneousCycle G x y z) : HomogeneousCycle G y z x := by
  constructor
  · rcases h.1 with ⟨a,b,c⟩ | ⟨a,b,c⟩
    · exact Or.inl ⟨b,c,a⟩
    · exact Or.inr ⟨c,a,b⟩
  · intro w wy wz wx
    obtain ⟨xy,yz⟩ := h.2 w wx wy wz
    exact ⟨yz,(xy.trans yz).symm⟩

private theorem ban_at {V : Type*} [Fintype V] [DecidableEq V] {m k : ℕ}
    (hk : 0 < k) (hm : k < m)
    (P : (ℕ → V) → V → Prop)
    (hdep : ∀ f g, (∀ j, j < k → f j = g j) → ∀ x, P f x ↔ P g x)
    (huniq : ∀ f x y, P f x → P f y → x = y) :
    ∃ ban : ℕ → (ℕ → V) → Finset V,
      (∀ i f, (ban i f).card ≤ 1) ∧
      (∀ i f g, (∀ j, j < i → f j = g j) → ban i f = ban i g) ∧
      ∀ f : ℕ → V, (∀ i, 0 < i → i < m → f i ∉ ban i f) → ¬ P f (f k) := by
  classical
  let ban (i : ℕ) (f : ℕ → V) : Finset V := if i = k then univ.filter (P f) else ∅
  refine ⟨ban, ?_, ?_, ?_⟩
  · intro i f
    by_cases e : i = k
    · simp only [ban,if_pos e]
      exact card_le_one.mpr (fun x hx y hy => huniq f x y (mem_filter.mp hx).2 (mem_filter.mp hy).2)
    · simp [ban,e]
  · intro i f g hp
    by_cases h : i = k
    · subst i
      ext x
      simpa [ban] using hdep f g hp x
    · simp [ban,h]
  · intro f hf h
    exact hf k hk hm (by simpa [ban] using h)

/-- `rank` indexes the parent-before-child core order. A condition at a pair or triple
can be enforced by forbidding at most one tournament vertex at any non-root insertion. -/
theorem pattern_exclusion {W V : Type*} [Fintype W] [Fintype V] [DecidableEq V]
    (G : Digraph V) (hG : G.IsTournament) (rank : W → ℕ) (hrank : Function.Injective rank)
    (hbound : ∀ w, rank w < Fintype.card W) (avoid : Avoidance W) :
    ∃ ban : ℕ → (ℕ → V) → Finset V,
      (∀ i f, (ban i f).card ≤ 1) ∧
      (∀ i f g, (∀ j, j < i → f j = g j) → ban i f = ban i g) ∧
      ∀ f : ℕ → V, (∀ i, 0 < i → i < Fintype.card W → f i ∉ ban i f) →
        avoid.holds G (fun w => f (rank w)) := by
  classical
  cases avoid with
  | none => exact ⟨fun _ _ => ∅, by simp, by simp, fun _ _ => trivial⟩
  | pair a b hab =>
    have hne : rank a ≠ rank b := fun e => hab (hrank e)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ban_at (by omega) (hbound b)
        (fun f y => OppositePair G (f (rank a)) y)
        (fun f g eq y => by rw [eq _ h])
        (fun _ _ _ => oppositePair_right_unique hG)
    · exact ban_at (by omega) (hbound a)
        (fun f x => OppositePair G x (f (rank b)))
        (fun f g eq x => by rw [eq _ h])
        (fun _ _ _ => oppositePair_left_unique hG)
  | triple s a b c hab hbc hca =>
    let D := SumnerBandMatching.directed G s
    have hD := SumnerBandMatching.tournament_directed G hG s
    have neq₁ : rank a ≠ rank b := fun e => hab (hrank e)
    have neq₂ : rank b ≠ rank c := fun e => hbc (hrank e)
    have neq₃ : rank c ≠ rank a := fun e => hca (hrank e)
    have last {x y z : W} (hx : rank x < rank z) (hy : rank y < rank z)
        (hperm : ∀ f : ℕ → V, HomogeneousCycle D (f (rank a)) (f (rank b)) (f (rank c)) →
          HomogeneousCycle D (f (rank x)) (f (rank y)) (f (rank z))) :
        ∃ ban : ℕ → (ℕ → V) → Finset V,
          (∀ i f, (ban i f).card ≤ 1) ∧
          (∀ i f g, (∀ j, j < i → f j = g j) → ban i f = ban i g) ∧
          ∀ f : ℕ → V, (∀ i, 0 < i → i < Fintype.card W → f i ∉ ban i f) →
            ¬ HomogeneousCycle D (f (rank a)) (f (rank b)) (f (rank c)) := by
      obtain ⟨ban,hs,hp,hf⟩ := ban_at (by omega) (hbound z)
        (fun f t => HomogeneousCycle D (f (rank x)) (f (rank y)) t)
        (fun f g eq t => by rw [eq _ hx, eq _ hy])
        (fun _ _ _ => homogeneousCycle_unique hD)
      exact ⟨ban,hs,hp,fun f h hbad => hf f h (hperm f hbad)⟩
    by_cases h₁ : rank a < rank c
    · by_cases h₂ : rank b < rank c
      · exact last h₁ h₂ (fun _ => id)
      · exact last (x := c) (y := a) (z := b) (by omega) (by omega)
          (fun _ h => cycle_rotate (cycle_rotate h))
    · by_cases h₂ : rank b < rank a
      · exact last (x := b) (y := c) (z := a) h₂ (by omega) (fun _ h => cycle_rotate h)
      · exact last (x := c) (y := a) (z := b) (by omega) (by omega)
          (fun _ h => cycle_rotate (cycle_rotate h))

end SumnerBand

namespace SumnerPartial

open Finset

/-- Greedy embedding in an arbitrary pair of signed neighborhoods, respecting a
history-dependent ban at each position in a fixed rooted ordering. -/
theorem rooted_greedy_history {W V : Type*}
    [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (D : Digraph W) (T : SimpleGraph W) (hO : D.IsOrientation T)
    (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsTournament)
    (root : W) (v : V) (rank : W → ℕ)
    (hr : rank root = 0) (hi : Function.Injective rank)
    (hbound : ∀ w, rank w < Fintype.card W)
    (hp : ∀ w, w ≠ root → ∃! p, T.Adj p w ∧ rank p < rank w)
    (hdeg : ∀ x, Fintype.card W ≤ (univ.filter (G.Adj x)).card ∧
      Fintype.card W ≤ (univ.filter (G.Adj · x)).card)
    (ban : ℕ → (ℕ → V) → Finset V) (hb : ∀ i f, (ban i f).card ≤ 1)
    (hprefix : ∀ i f g, (∀ j, j < i → f j = g j) → ban i f = ban i g) :
    ∃ f : ℕ → V, (∀ i, 0 < i → i < Fintype.card W → f i ∉ ban i f) ∧
      Function.Injective (fun w => f (rank w)) ∧ f (rank root) = v ∧
      ∀ a b, D.Adj a b → G.Adj (f (rank a)) (f (rank b)) := by
  classical
  let : Nonempty W := ⟨root⟩
  let unrank := Function.invFun rank
  have hun (w : W) : unrank (rank w) = w := Function.leftInverse_invFun hi w
  let parent (w : W) : W := if h : w = root then root else (hp w h).choose
  have parentSpec {w : W} (h : w ≠ root) : T.Adj (parent w) w ∧ rank (parent w) < rank w := by
    simpa [parent, h] using (hp w h).choose_spec.1
  have parentUnique {a b : W} (hab : T.Adj a b) (hlt : rank a < rank b) :
      a = parent b := by
    have h : b ≠ root := by intro e; rw [e,hr] at hlt; omega
    exact (hp b h).unique ⟨hab,hlt⟩ (parentSpec h)
  let p (i : ℕ) := if rank (unrank i) = i then rank (parent (unrank i)) else 0
  have p_at (w : W) : p (rank w) = rank (parent w) := by simp [p,hun]
  have p_lt (i : ℕ) (hpos : 0 < i) : p i < i := by
    by_cases h : rank (unrank i) = i
    · have hne : unrank i ≠ root := by intro e; rw [e,hr] at h; omega
      simpa [p,h] using (parentSpec hne).2.trans_le h.le
    · simp [p,h,hpos]
  let choices (i : ℕ) (x : V) : Finset V := if D.Adj (parent (unrank i)) (unrank i)
    then univ.filter (G.Adj x) else univ.filter (G.Adj · x)
  have capacity (i : ℕ) (x : V) : Fintype.card W ≤ (choices i x).card := by
    unfold choices
    split
    · exact (hdeg x).1
    · exact (hdeg x).2
  have oloop (i : ℕ) (x : V) : x ∉ choices i x := by
    unfold choices
    split <;> simp [hG.1 x]
  obtain ⟨f,hf,hfi,hfedge⟩ := greedy_with_one_exclusion (Fintype.card W) v p choices ban
    (fun i h _ => p_lt i h) (fun i _ _ x => capacity i x) oloop hb hprefix
  refine ⟨f,fun i h₁ h₂ => (hfedge i h₁ h₂).2,?_,by simpa [hr] using hf,?_⟩
  · intro a b e
    exact hi (hfi _ _ (hbound a) (hbound b) e)
  · intro a b hab
    have hne := T.ne_of_adj (hO.1 a b hab)
    rcases lt_or_gt_of_ne (fun e => hne (hi e)) with hlt | hgt
    · have ep := parentUnique (hO.1 a b hab) hlt
      have mem := (hfedge (rank b) (by omega) (hbound b)).1
      simpa [choices,hun,p_at,← ep,hab] using mem
    · have ep := parentUnique (hO.1 a b hab).symm hgt
      have hn := (hO.2 a b (hO.1 a b hab)).mp hab
      have mem := (hfedge (rank a) (by omega) (hbound a)).1
      simpa [choices,hun,p_at,← ep,hn] using mem

end SumnerPartial

namespace SumnerBand

open Finset SumnerPartial

theorem root_avoid {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (D : Digraph W) (T : SimpleGraph W) (hT : T.IsTree) (hO : D.IsOrientation T)
    (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsTournament)
    (hdeg : ∀ x, Fintype.card W ≤ (univ.filter (G.Adj x)).card ∧
      Fintype.card W ≤ (univ.filter (G.Adj · x)).card)
    (root : W) (v : V) (avoid : Avoidance W) :
    ∃ f : D →g G, Function.Injective f ∧ f root = v ∧ avoid.holds G f := by
  obtain ⟨r,hr,hi,hb,hp⟩ := exists_rooted_order T hT root
  obtain ⟨ban,hs,hpr,havoid⟩ := pattern_exclusion G hG r hi hb avoid
  obtain ⟨f,hfree,hfi,hfr,hadj⟩ := rooted_greedy_history D T hO G hG root v r hr hi hb hp hdeg ban hs hpr
  exact ⟨⟨fun w => f (r w),fun e => hadj _ _ e⟩,hfi,hfr,havoid f hfree⟩

end SumnerBand

namespace SumnerLeafExtension

/-- Attach each leaf to its parent. A true sign directs the arc toward the leaf. -/
def attachLeaves {C L : Type*} (D : Digraph C) (parent : L → C) (outward : L → Bool) :
    Digraph (C ⊕ L) where
  Adj x y := match x, y with
    | .inl a, .inl b => D.Adj a b
    | .inl a, .inr i => a = parent i ∧ outward i = true
    | .inr i, .inl a => a = parent i ∧ outward i = false
    | .inr _, .inr _ => False

end SumnerLeafExtension

namespace SumnerBand

open Finset SumnerPartial SumnerBandMatching SumnerLeafExtension SumnerChooseGroup

variable {C L V : Type*} [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq L]
  [Fintype V] [DecidableEq V]

/-- A pair accounts for all unpinned leaves, with at least one leaf of each sign. -/
private def PairPattern (par : L → C) (sign : L → Bool) (A : Finset L) (x y : C) : Prop :=
  x ≠ y ∧ (∃ l ∉ A, sign l = true ∧ par l = x) ∧
    (∃ l ∉ A, sign l = false ∧ par l = y) ∧
    ∀ l, l ∉ A → par l = (if sign l then x else y)

omit [DecidableEq C] [Fintype L] [DecidableEq L] [Fintype V] [DecidableEq V] in
private theorem prepare (D : Digraph C) (G : Digraph V)
    (root : C) (v : V) (par : L → C) (sign : L → Bool) (A : Finset L)
    (ht : A.card = 1 → ∃ a b c : L, a ∉ A ∧ b ∉ A ∧ c ∉ A ∧
      sign a = sign b ∧ sign a = sign c ∧
      par a ≠ par b ∧ par b ≠ par c ∧ par c ≠ par a)
    (hemb : ∀ (root : C) (v : V) (avoid : Avoidance C),
      ∃ f : D →g G, Function.Injective f ∧ f root = v ∧ avoid.holds G f) :
    ∃ f : D →g G, Function.Injective f ∧ f root = v ∧
    (A.card = 1 → ∃ a b c : L, a ∉ A ∧ b ∉ A ∧ c ∉ A ∧
      sign a = sign b ∧ sign a = sign c ∧ par a ≠ par b ∧ par b ≠ par c ∧ par c ≠ par a ∧
      ¬ HomogeneousCycle (directed G (sign a)) (f (par a)) (f (par b)) (f (par c))) ∧
    (A.card = 2 → ∀ x y, PairPattern par sign A x y → ¬ OppositePair G (f x) (f y)) := by
  classical
  by_cases h1 : A.card = 1
  · obtain ⟨a,b,c,ha,hb,hc,hsb,hsc,hab,hbc,hca⟩ := ht h1
    obtain ⟨f,hf,hr,havoid⟩ := hemb root v (.triple (sign a) _ _ _ hab hbc hca)
    exact ⟨f,hf,hr,fun _ => ⟨a,b,c,ha,hb,hc,hsb,hsc,hab,hbc,hca,havoid⟩,by omega⟩
  by_cases hp : A.card = 2 ∧ ∃ x y, PairPattern par sign A x y
  · obtain ⟨_,x,y,hxy,hx,hy,hcover⟩ := hp
    obtain ⟨f,hf,hr,havoid⟩ := hemb root v (.pair x y hxy)
    refine ⟨f,hf,hr,fun h => (h1 h).elim,?_⟩
    intro _ u w pat
    obtain ⟨_,⟨i,hi,hsi,hui⟩,⟨j,hj,hsj,huj⟩,_⟩ := pat
    have eu : u = x := by simpa [hsi,hui] using hcover i hi
    have ew : w = y := by simpa [hsj,huj] using hcover j hj
    simpa [eu,ew,Avoidance.holds] using havoid
  · obtain ⟨f,hf,hr,_⟩ := hemb root v .none
    exact ⟨f,hf,hr,fun h => (h1 h).elim,fun h x y hpat => (hp ⟨h,x,y,hpat⟩).elim⟩

private theorem high_out (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsTournament)
    (n : ℕ) (hn : 2 ≤ n) (hord : Fintype.card V + 2 = 2 * n) :
    ∃ x, n ≤ (univ.filter (G.Adj x)).card + 1 := by
  classical
  have nne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_contra! fail
  have each (x : V) : (univ.filter (G.Adj x)).card < (univ.filter (fun y => G.Adj y x)).card := by
    let O := univ.filter (G.Adj x)
    let I := univ.filter (fun y => G.Adj y x)
    have parity : O ∪ I = univ.erase x := by
      ext y
      simp only [O,I,mem_union,mem_filter,mem_univ,true_and,mem_erase,and_true]
      by_cases h : y = x
      · simp [h,hG.1]
      · exact iff_of_true (or_iff_not_imp_left.mpr (fun hno => (hG.2 y x h).mpr hno)) h
    have disj : Disjoint O I := by
      apply disjoint_left.mpr
      intro y ho hi
      have h := (mem_filter.mp ho).2
      have hne : x ≠ y := fun e => hG.1 y (e ▸ h)
      exact (hG.2 _ _ hne).mp h (mem_filter.mp hi).2
    have counts := congrArg Finset.card parity
    rw [card_union_of_disjoint disj, card_erase_of_mem (mem_univ _), card_univ] at counts
    change O.card < I.card
    have hfail : O.card + 1 < n := fail x
    omega
  have strict := Finset.sum_lt_sum_of_nonempty (s := (univ : Finset V)) univ_nonempty
    (fun x _ => each x)
  have equal : (∑ x : V, (univ.filter (G.Adj x)).card) =
      ∑ x : V, (univ.filter (fun y => G.Adj y x)).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  omega

/-- Every core whose pinned embeddings can avoid one specified obstruction
extends by at least five leaves in any tournament of order `2n−2` and minimum
semidegree at least `n−4`. -/
theorem attachBand (D : Digraph C) (par : L → C) (sign : L → Bool)
    (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsTournament)
    (n : ℕ) (hsize : Fintype.card C + Fintype.card L = n)
    (horder : Fintype.card V + 2 = 2 * n) (hk : 5 ≤ Fintype.card L)
    (hdegree : ∀ v : V, ∀ s : Bool, n ≤ (univ.filter ((directed G s).Adj v)).card + 4)
    (hemb : ∀ (root : C) (v : V) (avoid : Avoidance C),
      ∃ f : D →g G, Function.Injective f ∧ f root = v ∧ avoid.holds G f) :
    ∃ F : attachLeaves D par sign →g G, Function.Injective F := by
  classical
  obtain ⟨q,hA,hmax,htriple⟩ := choose_group par sign hk
  let A := groupLeaves par sign (par q) (sign q)
  change A.Nonempty at hA
  obtain ⟨v,hv⟩ := high_out (directed G (sign q)) (tournament_directed _ hG _) n (by omega) horder
  obtain ⟨f,hf,hr,ht,hp⟩ := prepare D G (par q) v par sign A htriple hemb
  let used := univ.image f
  have hused : used.card = Fintype.card C := by
    rw [card_image_of_injective _ hf, card_univ]
  have hmem (x : C) : f x ∈ used := mem_image_of_mem f (mem_univ _)
  obtain ⟨g,hg,hleaf⟩ := match_signed_leaves G hG used (f ∘ par) sign A n (hused ▸ hsize)
    (by omega) hk hA (fun l => hmem _) (fun l => hdegree _ _) (by
      intro l hl
      obtain ⟨hpar,hsign⟩ := (mem_groupLeaves ..).mp hl
      simpa only [Function.comp_apply,hpar,hsign,hr] using hv) (group_bound_of_injective par sign f hf hmax)
    (by
      intro h1
      obtain ⟨a,b,c,ha,hb,hc,hsb,hsc,hab,hbc,hca,havoid⟩ := ht h1
      exact ⟨a,b,c,ha,hb,hc,hsb,hsc,fun e => hab (hf e),fun e => hbc (hf e),
        fun e => hca (hf e),havoid⟩) (by
      intro h2 x y hxy hx hy hcover
      obtain ⟨i,hi,hsi,hix⟩ := hx
      obtain ⟨j,hj,hsj,hjy⟩ := hy
      subst x
      subst y
      apply hp h2 (par i) (par j)
      refine ⟨fun e => hxy (congrArg f e),⟨i,hi,hsi,rfl⟩,⟨j,hj,hsj,rfl⟩,?_⟩
      intro l hl
      have h := hcover l hl
      cases s : sign l <;> simpa [Function.comp_def, s,hf.eq_iff] using h)
  let F : C ⊕ L → V := Sum.elim f g
  refine ⟨⟨F,?_⟩,?_⟩
  · intro x y h
    cases x with
    | inl a =>
      cases y with
      | inl b => exact f.map_adj' h
      | inr l =>
        obtain ⟨rfl,hs⟩ := h
        simpa [directed,hs,Function.comp_apply,F,Sum.elim] using (hleaf l).2
    | inr l =>
      cases y with
      | inl a =>
        obtain ⟨rfl,hs⟩ := h
        simpa [directed,hs,Function.comp_apply,F,Sum.elim] using (hleaf l).2
      | inr j => exact False.elim h
  · intro x y e
    cases x with
    | inl a =>
      cases y with
      | inl b => exact congrArg Sum.inl (hf e)
      | inr l =>
        change f a = g l at e
        exact ((hleaf l).1 (e ▸ hmem a)).elim
    | inr l =>
      cases y with
      | inl b =>
        change g l = f b at e
        exact ((hleaf l).1 (e.symm ▸ hmem b)).elim
      | inr j => exact congrArg Sum.inr (hg e)

end SumnerBand

/- Decompose an oriented tree as its core together with signed leaves.
The orientation-extension fact is due to Stefano299 (R4); the no-adjacent-leaves
argument follows the corresponding lemma in PR 94945. -/
namespace SumnerTreeAdapter
open Finset Digraph SimpleGraph SumnerLeafExtension

lemma leaf_nbr_not_leaf {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hD : ∃ T : SimpleGraph W, T.IsTree ∧ D.IsOrientation T) (hn : 3 ≤ Fintype.card W) (l p : W)
    (hl : #{z | D.Adj l z ∨ D.Adj z l} = 1) (hlp : D.Adj l p ∨ D.Adj p l) :
    #{z | D.Adj p z ∨ D.Adj z p} ≠ 1 := by
  classical
  obtain ⟨T, hT, hO⟩ := hD
  intro hp
  have hTadj : ∀ u v, T.Adj u v → (D.Adj u v ∨ D.Adj v u) := by
    intro u v h
    by_cases h' : D.Adj u v
    · exact Or.inl h'
    · exact Or.inr (not_not.mp ((hO.2 u v h).not.mp h'))
  have huniq : ∀ a b, #{z | D.Adj a z ∨ D.Adj z a} = 1 → (D.Adj a b ∨ D.Adj b a) →
      ∀ z, (D.Adj a z ∨ D.Adj z a) → z = b := by
    intro a b ha hab z hz
    obtain ⟨c, hc⟩ := card_eq_one.mp ha
    have h1 : z ∈ ({c} : Finset W) := hc ▸ mem_filter.mpr ⟨mem_univ _, hz⟩
    have h2 : b ∈ ({c} : Finset W) := hc ▸ mem_filter.mpr ⟨mem_univ _, hab⟩
    rw [mem_singleton] at h1 h2; rw [h1, h2]
  have hclosed : ∀ u v (w : T.Walk u v), (u = l ∨ u = p) → (v = l ∨ v = p) := by
    intro u v w
    induction w with
    | nil => exact id
    | @cons a b c h w ih =>
      intro hu; apply ih
      rcases hu with rfl | rfl
      · exact Or.inr (huniq a p hl hlp b (hTadj _ _ h))
      · exact Or.inl (huniq a l hp hlp.symm b (hTadj _ _ h))
  have hne : ((univ : Finset W) \ {l, p}).Nonempty := by
    rw [← card_pos]
    have := card_le_two (a := l) (b := p)
    have h3 := le_card_sdiff ({l, p} : Finset W) (univ : Finset W)
    rw [card_univ] at h3
    omega
  obtain ⟨w, hw⟩ := hne
  obtain ⟨wk⟩ := hT.connected.preconnected l w
  have := hclosed l w wk (Or.inl rfl)
  simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and] at hw
  exact hw this


theorem decompose {W : Type} [Fintype W] [DecidableEq W]
    (D : Digraph W) [DecidableRel D.Adj]
    (hD : ∃ T : SimpleGraph W, T.IsTree ∧ D.IsOrientation T)
    (hn : 3 ≤ Fintype.card W)
    (L : Finset W) (hL : ∀ w, w ∈ L ↔ (univ.filter (fun z => D.Adj w z ∨ D.Adj z w)).card = 1)
    (hcore : Lᶜ.Nonempty) :
    ∃ (Q : Digraph (Lᶜ : Finset W)) (T : SimpleGraph (Lᶜ : Finset W)),
      T.IsTree ∧ Q.IsOrientation T ∧
      ∃ (parent : L → (Lᶜ : Finset W)) (sign : L → Bool),
        ∃ h : D →g attachLeaves Q parent sign, Function.Injective h := by
  classical
  have hleaf : ∀ l : L, ∃ p : (Lᶜ : Finset W),
      (D.Adj l.1 p.1 ∨ D.Adj p.1 l.1) ∧
      (∀ w, (D.Adj l.1 w ∨ D.Adj w l.1) → w = p.1) := by
    intro l
    have hl := (hL l).mp l.2
    obtain ⟨p, hp⟩ := card_eq_one.mp hl
    have hm : p ∈ univ.filter (fun z => D.Adj l.1 z ∨ D.Adj z l.1) := by
      rw [hp]; exact mem_singleton_self p
    have hdir := (mem_filter.mp hm).2
    have hpL : p ∉ L := fun he =>
      leaf_nbr_not_leaf D hD hn l p hl hdir ((hL p).mp he)
    refine ⟨⟨p, mem_compl.mpr hpL⟩, hdir, fun w hw => ?_⟩
    have : w ∈ univ.filter (fun z => D.Adj l.1 z ∨ D.Adj z l.1) := mem_filter.mpr ⟨mem_univ _,hw⟩
    rwa [hp,mem_singleton] at this
  choose parent hparent using hleaf
  obtain ⟨T,hT,hO⟩ := hD
  let I : Digraph (Lᶜ : Finset W) := ⟨fun a b => D.Adj a.1 b.1⟩
  let H := T.induce (↑Lᶜ : Set W)
  have hi : I.IsOrientation H := ⟨fun a b => hO.1 a b, fun a b => hO.2 a b⟩
  obtain ⟨c,hc⟩ := hcore
  let : Nonempty (Lᶜ : Finset W) := ⟨⟨c,hc⟩⟩
  obtain ⟨Q, hIQ, T', hT', hO'⟩ := OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4.exists_orientedTree_of_acyclic I (hT.isAcyclic.induce _) hi
  let sign (l : L) := decide (D.Adj (parent l).1 l.1)
  let F (v : W) : (Lᶜ : Finset W) ⊕ L :=
    if h : v ∈ L then Sum.inr ⟨v,h⟩ else Sum.inl ⟨v,mem_compl.mpr h⟩
  have inj : Function.Injective F := by
    intro u v h
    let recover : (Lᶜ : Finset W) ⊕ L → W := Sum.elim Subtype.val Subtype.val
    have hr (w : W) : recover (F w) = w := by by_cases hw : w ∈ L <;> simp [recover,F,hw]
    exact (hr u).symm.trans ((congrArg recover h).trans (hr v))
  refine ⟨Q,T',hT',hO',parent,sign,⟨F, ?_⟩,inj⟩
  intro u v huv
  by_cases hu : u ∈ L <;> by_cases hv : v ∈ L
  · have he := (hparent ⟨u,hu⟩).2 v (Or.inl huv)
    exact False.elim ((mem_compl.mp (parent ⟨u,hu⟩).2) (he ▸ hv))
  · let i : L := ⟨u,hu⟩
    have he := (hparent i).2 v (Or.inl huv)
    have hnot : ¬ D.Adj (parent i).1 i.1 := by
      rw [← he]
      exact (hO.2 u v (hO.1 u v huv)).mp huv
    simpa only [F, dif_pos hu, dif_neg hv, attachLeaves] using
      (show (⟨v,mem_compl.mpr hv⟩ : (Lᶜ : Finset W)) = parent i ∧ sign i = false from
        ⟨Subtype.ext he, by simp [sign,hnot]⟩)
  · let i : L := ⟨v,hv⟩
    have he := (hparent i).2 u (Or.inr huv)
    have hpos : D.Adj (parent i).1 i.1 := he ▸ huv
    simpa only [F, dif_neg hu, dif_pos hv, attachLeaves] using
      (show (⟨u,mem_compl.mpr hu⟩ : (Lᶜ : Finset W)) = parent i ∧ sign i = true from
        ⟨Subtype.ext he, by simp [sign,hpos]⟩)
  · simpa only [F, dif_neg hu, dif_neg hv, attachLeaves] using
      hIQ ⟨u,mem_compl.mpr hu⟩ ⟨v,mem_compl.mpr hv⟩ huv

theorem transport {W C L V : Type*} [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C]
    [Fintype L] [DecidableEq L] [Fintype V] [DecidableEq V] {D : Digraph W} {Q : Digraph C}
    {parent : L → C} {sign : L → Bool} {G : Digraph V}
    (h : D →g attachLeaves Q parent sign) (hinj : Function.Injective h)
    (f : attachLeaves Q parent sign →g G) (finj : Function.Injective f) :
    ∃ g : D →g G, Function.Injective g :=
  ⟨⟨fun w => f (h w), fun e => f.map_adj' (h.map_adj' e)⟩, finj.comp hinj⟩

end SumnerTreeAdapter

namespace SumnerBand

open Finset SumnerTreeAdapter SumnerBandMatching

/-- Sumner's bound holds for any tree with at least five leaves in a tournament
of minimum semidegree at least `n−4`. The score window in the hypothesis is an
equivalent formulation for tournaments of order `2n−2`. -/
theorem embed_tree_in_band {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (n : ℕ) (D : Digraph W) [DecidableRel D.Adj] (hW : Fintype.card W = n)
    (hD : ∃ T : SimpleGraph W, T.IsTree ∧ D.IsOrientation T)
    (hk : 5 ≤ (univ.filter (fun w => (univ.filter (fun z => D.Adj w z ∨ D.Adj z w)).card = 1)).card)
    (G : Digraph V) [DecidableRel G.Adj] (hV : Fintype.card V = 2 * n - 2)
    (hG : G.IsTournament)
    (hband : ∀ x : V, n ≤ (univ.filter (G.Adj x)).card + 4 ∧
      (univ.filter (G.Adj x)).card ≤ n + 1) :
    ∃ f : D →g G, Function.Injective f := by
  classical
  let L := univ.filter (fun w => (univ.filter (fun z => D.Adj w z ∨ D.Adj z w)).card = 1)
  have hL (w : W) : w ∈ L ↔ (univ.filter (fun z => D.Adj w z ∨ D.Adj z w)).card = 1 :=
    by simp [L]
  change 5 ≤ L.card at hk
  have total := card_compl_add_card L
  rw [hW] at total
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < L.card by omega)
  have hsize := (hL l).mp hl
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (univ.filter (fun z => D.Adj l z ∨ D.Adj z l)).card by omega)
  have hpL : p ∉ L := fun h => leaf_nbr_not_leaf D hD (by omega) l p hsize
    (mem_filter.mp hp).2 ((hL p).mp h)
  obtain ⟨Q,T,hT,hO,par,sign,h,hi⟩ :=
    decompose D hD (by omega) L hL ⟨p,mem_compl.mpr hpL⟩
  have hdeg (x : V) : n ≤ (univ.filter (G.Adj x)).card + 4 ∧
      n ≤ (univ.filter (G.Adj · x)).card + 4 := by
    refine ⟨(hband x).1,?_⟩
    let O := univ.filter (G.Adj x)
    let I := univ.filter (G.Adj · x)
    have cover : O ∪ I = univ.erase x := by
      ext y
      simp only [O,I,mem_union,mem_filter,mem_univ,true_and,mem_erase,and_true]
      by_cases hy : y = x
      · simp [hy,hG.1]
      · exact iff_of_true (or_iff_not_imp_left.mpr (fun hn => (hG.2 y x hy).mpr hn)) hy
    have disj : Disjoint O I := by
      apply disjoint_left.mpr
      intro y hy hz
      have he := (mem_filter.mp hy).2
      have hn : x ≠ y := fun e => hG.1 y (e ▸ he)
      exact (hG.2 _ _ hn).mp he (mem_filter.mp hz).2
    have cards := congrArg Finset.card cover
    rw [card_union_of_disjoint disj, card_erase_of_mem (mem_univ _), card_univ] at cards
    have ho : O.card ≤ n + 1 := (hband x).2
    change n ≤ I.card + 4
    omega
  have hcard : Fintype.card (Lᶜ : Finset W) + Fintype.card L = n := by
    simpa only [Fintype.card_coe] using total
  have hk' : 5 ≤ Fintype.card L := by simpa only [Fintype.card_coe] using hk
  obtain ⟨f,hf⟩ := attachBand Q par sign G hG n hcard (by omega) hk' (by
    intro x s
    cases s
    · exact (hdeg x).2
    · exact (hdeg x).1) (root_avoid Q T hT hO G hG (by
      intro x
      have := hdeg x
      omega))
  exact transport h hi f hf

end SumnerBand

theorem OMA.solution :
    OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1.H1 := by
  intro n hn _ W _ _ D _ hW hD _ hk _ _ V _ _ G _ hV hG _ _ _ hband
  exact SumnerBand.embed_tree_in_band n D hW hD hk G hV hG hband
