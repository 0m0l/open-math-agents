import FormalConjectures.ErdosProblems.«85»
import Mathlib

/-
# Regular orders and a finite-field window for Erdős problem 85

Credit: @yuka30240.

The four conditions below are also necessary. They are indexed by the
degree, so a counterexample to eventual monotonicity must persist for
unbounded degrees. The proof uses four ingredients.

* In the existing deletion argument an exception requires an odd
  missing degree and an even distance to a higher record. We show that
  such an exception forces another failure at the very next order
  after the record. The new missing degree is even. Thus it suffices
  to handle gaps far from the next higher degree.
* Below the square the problem becomes a question about regular
  graphs. For odd degree, a vertex of a triangle has a vertex beyond
  distance two. Counting gives the lower endpoint in H1. A single
  regular example in that interval forces a drop at its next order.
* In the affine polarity construction over a field of order q, take d
  complete nonzero columns. Two opposite columns need the same extra
  vertex to replace their missing loops. In even characteristic no
  extra vertices are needed. This gives a uniform range of attainable
  orders, beginning at dq or dq + ceil(d/2).
* The alternating-form construction on nonzero vectors supplies the
  regular input at order q^2-1 for every even prime power q. Hence
  eventual monotonicity requires regular examples of order q^2 for
  every sufficiently large such q.

The neighborhood deletion lemmas are adapted from @desenyon, R1.
The common-neighbor criterion, the coordinate calculation, and parts of
the counting and transport arguments are adapted from @physbuzz,
R1.H1.R1. See also Boza, arXiv:2409.12770v2, for neighborhood deletion,
Walters et al., Zenodo 23519149, for the square-order obstruction, and
Jain, Zenodo 24956156, Lemma 2.3, for a degree-seven parity argument.
-/

namespace OMA.R_Erdos85_erdos_85_R2

open SimpleGraph Filter Finset
open scoped Classical

/-- Exclusion at odd degrees, strictly below the square minus one. -/
def H1 : Prop :=
  ∀ᶠ d : ℕ in atTop, Odd d → ∀ i : ℕ, Even i →
    d * (d - 1) + 4 ≤ i → i + 3 ≤ d ^ 2 →
    ∀ G : SimpleGraph (Fin i), G.IsRegularOfDegree d →
      (∀ v, ∃ y, y ≠ v ∧ ¬ G.Adj v y ∧ ∀ z, G.Adj v z → ¬ G.Adj y z) →
      cycleGraph 4 ⊑ G

/-- For even degrees the attainable regular orders strictly below the
square must form a terminal interval there. -/
def H2 : Prop :=
  ∀ᶠ d : ℕ in atTop, Even d → ∀ i n : ℕ, 0 < i → i < n → n < d ^ 2 →
    (∃ G : SimpleGraph (Fin i), ¬ cycleGraph 4 ⊑ G ∧ G.IsRegularOfDegree d) →
    ∃ G : SimpleGraph (Fin n), ¬ cycleGraph 4 ⊑ G ∧ G.IsRegularOfDegree d

/-- The square-order problem. Even prime powers have an explicit input. -/
def H3 : Prop :=
  ∀ᶠ d : ℕ in atTop,
    ((Even d ∧ IsPrimePow d) ∨
      ∃ G : SimpleGraph (Fin (d ^ 2 - 1)), ¬ cycleGraph 4 ⊑ G ∧ G.IsRegularOfDegree d) →
    ∃ G : SimpleGraph (Fin (d ^ 2)), ¬ cycleGraph 4 ⊑ G ∧ d ≤ G.minDegree ∧
      (Even d → G.IsRegularOfDegree d)

/-- Above the square, fill only the orders below every applicable
finite-field interval and far from the next degree record. -/
def H4 : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, d ^ 2 < n →
    (∃ i < n, ∃ G : SimpleGraph (Fin i), ¬ cycleGraph 4 ⊑ G ∧ d ≤ G.minDegree) →
    (∀ m ≤ n + d + 2, ∀ G : SimpleGraph (Fin m), d + 1 ≤ G.minDegree → cycleGraph 4 ⊑ G) →
    (∀ q : ℕ, IsPrimePow q → d < q →
      (q = d + 1 ∧ q ^ 2 < n) ∨ n < d * q + (if q % 2 = 0 then 0 else (d + 1) / 2)) →
    ∃ G : SimpleGraph (Fin n), ¬ cycleGraph 4 ⊑ G ∧ d ≤ G.minDegree

/- Deletion and threshold lemmas adapted from the merged reduction
Erdos85.erdos_85.R1 by @desenyon. The last two elementary lemmas are
from Erdos85.erdos_85.R1.H1.R1 by @physbuzz. -/
lemma unique_common {V : Type*} (G : SimpleGraph V) (hG : ¬ cycleGraph 4 ⊑ G)
    {v x a b : V} (hvx : v ≠ x) (hva : G.Adj v a) (hxa : G.Adj x a)
    (hvb : G.Adj v b) (hxb : G.Adj x b) : a = b := by
  by_contra hab
  let p : Fin 4 → V := ![v, a, x, b]
  have hpair : ∀ i j : Fin 4, p i = p j → i = j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [p, hvx, hvx.symm, hab, Ne.symm hab,
      hva.ne, hva.ne.symm, hxa.ne, hxa.ne.symm, hvb.ne, hvb.ne.symm, hxb.ne, hxb.ne.symm]
  apply hG
  refine ⟨⟨⟨p, ?_⟩, fun {i j} => hpair i j⟩⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact hva | exact hva.symm | exact hxa | exact hxa.symm
    | exact hvb | exact hvb.symm | exact hxb | exact hxb.symm
    | exact False.elim ((by decide : ¬ _) hij)

/-- A matching together with isolated vertices has a union of components of every
even size up to its order. -/
lemma even_selection {V : Type*} (G : SimpleGraph V)
    (T : Finset V) (matching : ∀ x ∈ T, ∀ a ∈ T, ∀ b ∈ T,
      G.Adj x a → G.Adj x b → a = b)
    (r : ℕ) (hsize : 2 * r ≤ T.card) :
    ∃ S ⊆ T, S.card = 2 * r ∧ ∀ x ∈ T, x ∉ S → ∀ y ∈ S, ¬ G.Adj x y := by
  classical
  induction r generalizing T with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ r ih =>
    obtain ⟨a, ha, b, hb, hab, hclosed⟩ :
        ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧
          ∀ x ∈ T, x ≠ a → x ≠ b → ¬ G.Adj x a ∧ ¬ G.Adj x b := by
      by_cases hedge : ∃ a ∈ T, ∃ b ∈ T, G.Adj a b
      · obtain ⟨a, ha, b, hb, e⟩ := hedge
        exact ⟨a, ha, b, hb, e.ne, fun x hx hxa hxb =>
          ⟨fun h => hxb (matching a ha x hx b hb h.symm e),
           fun h => hxa (matching b hb x hx a ha h.symm e.symm)⟩⟩
      · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
        exact ⟨a, ha, b, hb, hab, fun x hx _ _ =>
          ⟨fun h => hedge ⟨x,hx,a,ha,h⟩, fun h => hedge ⟨x,hx,b,hb,h⟩⟩⟩
    let U := (T.erase a).erase b
    have hb' : b ∈ T.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
    have hcard : U.card + 2 = T.card := by
      dsimp [U]
      rw [card_erase_of_mem hb', card_erase_of_mem ha]
      omega
    have hUT : U ⊆ T := (erase_subset ..).trans (erase_subset ..)
    obtain ⟨S, hS, hc, hs⟩ := ih U
      (fun x hx a ha b hb => matching x (hUT hx) a (hUT ha) b (hUT hb)) (by omega)
    have haS : a ∉ S := by intro h; simpa [U] using hS h
    have hbS : b ∉ S := by intro h; simpa [U] using hS h
    refine ⟨insert a (insert b S), ?_, ?_, ?_⟩
    · exact insert_subset ha (insert_subset hb (hS.trans hUT))
    · simp [hab, haS, hbS, hc, Nat.mul_succ]
    · intro x hx hxout y hy
      simp only [mem_insert, not_or] at hxout
      obtain ⟨hxa, hxb, hxs⟩ := hxout
      have hxU : x ∈ U := by simp [U, hxa, hxb, hx]
      rcases mem_insert.mp hy with rfl | hy
      · exact (hclosed x hx hxa hxb).1
      rcases mem_insert.mp hy with rfl | hy
      · exact (hclosed x hx hxa hxb).2
      · exact hs x hxU hxs y hy

/-- To cut an odd number out of a matching, one distinguished vertex suffices
if its possible mate has a unit of degree to spare. -/
lemma link_selection {V : Type*} (G : SimpleGraph V) (T : Finset V)
    (matching : ∀ x ∈ T, ∀ a ∈ T, ∀ b ∈ T, G.Adj x a → G.Adj x b → a = b)
    (spare : V → Prop) (k : ℕ) (hk : k ≤ T.card)
    (h : Even k ∨ ∃ a ∈ T, ∀ x ∈ T, G.Adj x a → spare x) :
    ∃ S ⊆ T, S.card = k ∧ ∀ x ∈ T, x ∉ S → ∀ y ∈ S, G.Adj x y → spare x := by
  classical
  by_cases he : Even k
  · obtain ⟨r, hr⟩ := he
    obtain ⟨S, hST, hc, hs⟩ := even_selection G T matching r (by omega)
    exact ⟨S, hST, by omega, fun x hx hxs y hy e => (hs x hx hxs y hy e).elim⟩
  · obtain ⟨a, ha, hsp⟩ := h.resolve_left he
    obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp he
    have hcT := card_erase_of_mem ha
    obtain ⟨S, hST, hc, hs⟩ := even_selection G (T.erase a)
      (fun x hx b hb c hc => matching x (mem_of_mem_erase hx) b
        (mem_of_mem_erase hb) c (mem_of_mem_erase hc)) r (by omega)
    have haS : a ∉ S := fun h => (ne_of_mem_erase (hST h)) rfl
    refine ⟨insert a S, insert_subset ha (hST.trans (erase_subset ..)), ?_, ?_⟩
    · rw [card_insert_of_notMem haS]; omega
    · intro x hx hxs y hy e
      rw [mem_insert, not_or] at hxs
      rcases mem_insert.mp hy with rfl | hy
      · exact hsp x hx e
      · exact (hs x (mem_erase.mpr ⟨hxs.1, hx⟩) hxs.2 y hy e).elim

lemma lt_threshold_iff {n d : ℕ} :
    d < Erdos85.f n ↔ ∃ G : SimpleGraph (Fin n), ¬ cycleGraph 4 ⊑ G ∧ d ≤ G.minDegree := by
  classical
  let P := {k : ℕ | ∀ G : SimpleGraph (Fin n), k ≤ G.minDegree → cycleGraph 4 ⊑ G}
  have hne : P.Nonempty := by
    refine ⟨n+1, fun G h => ?_⟩
    by_cases hz : n = 0
    · subst n; simp at h
    · have : NeZero n := ⟨hz⟩
      have := G.minDegree_lt_card
      simp only [Fintype.card_fin] at this
      omega
  change d < sInf P ↔ _
  constructor
  · intro h
    by_contra hnone
    have hd : d ∈ P := fun G hdeg => by
      by_contra hfree
      exact hnone ⟨G, hfree, hdeg⟩
    exact h.not_ge (Nat.sInf_le hd)
  · rintro ⟨G, hf, hg⟩
    by_contra! h
    exact hf ((Nat.sInf_mem hne : sInf P ∈ P) G (h.trans hg))

/-- Relabel the induced graph on the retained vertices and retain the degree
bound measured there. -/
lemma realize_induced {M n d : ℕ} (G : SimpleGraph (Fin M))
    (hG : ¬ cycleGraph 4 ⊑ G) (R : Finset (Fin M)) (hn : 0 < n) (hc : R.card = n)
    (hd : ∀ x ∈ R, d ≤ ((G.neighborFinset x) ∩ R).card) : d < Erdos85.f n := by
  classical
  have hc' : Fintype.card R = n := by simpa using hc
  let e := (Fintype.equivFinOfCardEq hc').symm
  let I := G.induce (R : Set (Fin M))
  let H := I.comap e
  let iso : H ≃g I := SimpleGraph.Iso.comap e I
  let emb : I ↪g G := SimpleGraph.Embedding.comap (.subtype (· ∈ R)) G
  apply lt_threshold_iff.mpr
  refine ⟨H, fun h => hG ((h.trans ⟨iso.toCopy⟩).trans ⟨emb.toCopy⟩), ?_⟩
  have : NeZero n := ⟨by omega⟩
  apply H.le_minDegree_of_forall_le_degree
  intro x
  let U := G.neighborFinset (e x).1 ∩ R
  let liftNeighbor (z : U) : H.neighborSet x := by
    let w : R := ⟨z.1, (mem_inter.mp z.property).2⟩
    refine ⟨e.symm w, ?_⟩
    change G.Adj (e x).1 (e (e.symm w)).1
    rw [e.apply_symm_apply]
    exact (G.mem_neighborFinset _ _).mp (mem_inter.mp z.property).1
  have inj : Function.Injective liftNeighbor := by
    intro a b hab
    apply Subtype.ext
    simpa [liftNeighbor] using congrArg (fun w : H.neighborSet x => (e w.1).1) hab
  calc
    d ≤ U.card := hd (e x) (e x).property
    _ = Fintype.card U := (Fintype.card_coe U).symm
    _ ≤ Fintype.card (H.neighborSet x) := Fintype.card_le_of_injective liftNeighbor inj
    _ = H.degree x := H.card_neighborSet_eq_degree x

/-- Delete a vertex and a prescribed number of its neighbors. A surviving
non-neighbor loses at most one edge. A surviving neighbor can lose a second
edge only across the cut inside the link, where the selection requires slack. -/
lemma prune_link {M n d k : ℕ} (G : SimpleGraph (Fin M))
    (hG : ¬ cycleGraph 4 ⊑ G) (hg : d + 1 ≤ G.minDegree)
    (hn : 0 < n) (hM : M = n + k + 1) (v : Fin M) (hk : k ≤ G.degree v)
    (hp : Even k ∨ ∃ a ∈ G.neighborFinset v, ∀ x ∈ G.neighborFinset v,
      G.Adj x a → d + 2 ≤ G.degree x) : d < Erdos85.f n := by
  classical
  have matching : ∀ x ∈ G.neighborFinset v, ∀ a ∈ G.neighborFinset v,
      ∀ b ∈ G.neighborFinset v, G.Adj x a → G.Adj x b → a = b := by
    intro x hx a ha b hb hxa hxb
    exact unique_common G hG ((G.mem_neighborFinset _ _).mp hx).ne
      ((G.mem_neighborFinset _ _).mp ha) hxa ((G.mem_neighborFinset _ _).mp hb) hxb
  obtain ⟨S, hS, hcard, hcut⟩ := link_selection G (G.neighborFinset v) matching
    (fun x => d + 2 ≤ G.degree x) k hk hp
  let D := insert v S
  let R := univ \ D
  have hvS : v ∉ S := fun hv => G.irrefl ((G.mem_neighborFinset _ _).mp (hS hv))
  have hD : D.card = k + 1 := by simp [D, hvS, hcard]
  have hR : R.card = n := by simp [R, Finset.card_sdiff_of_subset, hD, hM]
  refine realize_induced G hG R hn hR ?_
  intro x hx
  have hxD : x ∉ D := (mem_sdiff.mp hx).2
  have hxv : x ≠ v := fun h => hxD (h ▸ mem_insert_self ..)
  have hxS : x ∉ S := fun h => hxD (mem_insert_of_mem h)
  let A := G.neighborFinset x
  have hAS : (A ∩ S).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨hxa, hsa⟩ := mem_inter.mp ha
    obtain ⟨hxb, hsb⟩ := mem_inter.mp hb
    exact unique_common G hG hxv.symm ((G.mem_neighborFinset _ _).mp (hS hsa))
      ((G.mem_neighborFinset _ _).mp hxa) ((G.mem_neighborFinset _ _).mp (hS hsb))
      ((G.mem_neighborFinset _ _).mp hxb)
  have hsplit : A.card = (A ∩ R).card + (A ∩ D).card := by
    have eqR : A ∩ R = A \ D := by ext; simp [R]
    rw [eqR, card_sdiff_add_card_inter]
  have hmin : d + 1 ≤ A.card := hg.trans (G.minDegree_le_degree x)
  change d ≤ (A ∩ R).card
  by_cases hvA : v ∈ A
  · have hparts : A ∩ D = insert v (A ∩ S) := by ext; simp [D]; grind
    have hpartsCard : (A ∩ D).card = (A ∩ S).card + 1 := by
      rw [hparts, card_insert_of_notMem (by simp [hvS])]
    by_cases hempty : (A ∩ S).Nonempty
    · obtain ⟨y, hy⟩ := hempty
      have h := hcut x ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hvA).symm)
        hxS y (mem_inter.mp hy).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
      change d + 2 ≤ A.card at h
      omega
    · have := Finset.not_nonempty_iff_eq_empty.mp hempty
      rw [this, card_empty] at hpartsCard
      omega
  · have hparts : A ∩ D = A ∩ S := by ext; simp [D]; grind
    rw [hparts] at hsplit
    omega

/-- Failure to interpolate from a graph of one higher minimum degree forces
an even deletion size and a regular graph all of whose edges lie in triangles. -/
lemma obstruction {M n d : ℕ} (hn : 0 < n) (hlt : n < M)
    (hnear : M ≤ n + d + 2) (hmiss : Erdos85.f n ≤ d)
    (G : SimpleGraph (Fin M)) (hG : ¬ cycleGraph 4 ⊑ G) (hg : d + 1 ≤ G.minDegree) :
    Even (M - n) ∧ G.IsRegularOfDegree (d+1) ∧
      ∀ v a, G.Adj v a → ∃ x, G.Adj v x ∧ G.Adj x a := by
  classical
  let k := M - n - 1
  have hk : k ≤ d + 1 := by dsimp [k]; omega
  have heq : M = n + k + 1 := by dsimp [k]; omega
  have : NeZero M := ⟨by omega⟩
  have fail (v : Fin M) : ¬ (Even k ∨ ∃ a ∈ G.neighborFinset v,
      ∀ x ∈ G.neighborFinset v, G.Adj x a → d + 2 ≤ G.degree x) := by
    intro h
    exact hmiss.not_gt (prune_link G hG hg hn heq v
      (hk.trans (hg.trans (G.minDegree_le_degree v))) h)
  have oddk := Nat.not_even_iff_odd.mp (fun he => fail 0 (Or.inl he))
  have triangles (v a : Fin M) (hva : G.Adj v a) : ∃ x, G.Adj v x ∧ G.Adj x a := by
    by_contra hnone
    exact fail v (.inr ⟨a, (G.mem_neighborFinset _ _).mpr hva, fun x hx hxa =>
      (hnone ⟨x, (G.mem_neighborFinset _ _).mp hx, hxa⟩).elim⟩)
  refine ⟨?_, ?_, triangles⟩
  · obtain ⟨r, hr⟩ := oddk
    exact ⟨r+1, by omega⟩
  · intro x
    have hx := hg.trans (G.minDegree_le_degree x)
    by_contra hne
    have hspare : d + 2 ≤ G.degree x := by omega
    have hpos : 0 < (G.neighborFinset x).card := by
      rw [card_neighborFinset_eq_degree]; omega
    obtain ⟨v, hv⟩ := card_pos.mp hpos
    have hvx := ((G.mem_neighborFinset _ _).mp hv).symm
    obtain ⟨a, hva, hax⟩ := triangles v x hvx
    apply fail v
    refine .inr ⟨a, (G.mem_neighborFinset _ _).mpr hva, ?_⟩
    intro y hy hya
    have hyx := unique_common G hG hva.ne ((G.mem_neighborFinset _ _).mp hy) hya.symm hvx hax
    rw [hyx]
    exact hspare

lemma link_even {M : ℕ} (G : SimpleGraph (Fin M))
    (hG : ¬ cycleGraph 4 ⊑ G) (v : Fin M) (triangles : ∀ a, G.Adj v a → ∃ x, G.Adj v x ∧ G.Adj x a)
    : Even (G.degree v) := by
  classical
  let L := G.induce (G.neighborSet v)
  have unit (a : G.neighborSet v) : L.degree a = 1 := by
    apply degree_eq_one_iff_existsUnique_adj.mpr
    obtain ⟨x, hvx, hxa⟩ := triangles a a.property
    refine ⟨⟨x, hvx⟩, hxa.symm, ?_⟩
    intro y hy
    exact Subtype.ext (unique_common G hG (G.ne_of_adj a.property) y.property hy hvx hxa.symm)
  have hsum := L.sum_degrees_eq_twice_card_edges
  rw [← G.card_neighborSet_eq_degree v]
  exact ⟨L.edgeFinset.card, by simpa [unit, two_mul] using hsum⟩

lemma avoid_of_common {V : Type*} (G : SimpleGraph V)
    (hu : ∀ {x y a b}, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b) :
    ¬ cycleGraph 4 ⊑ G := by
  rintro ⟨c⟩
  have edge (i j : Fin 4) (h : (cycleGraph 4).Adj i j) := c.toHom.map_rel' h
  have h := hu (x := c.toHom 0) (y := c.toHom 2) (a := c.toHom 1) (b := c.toHom 3)
    (fun h => (by decide : (0 : Fin 4) ≠ 2) (c.injective h))
    (edge 0 1 (by decide)) (edge 2 1 (by decide)) (edge 0 3 (by decide)) (edge 2 3 (by decide))
  exact (by decide : (1 : Fin 4) ≠ 3) (c.injective h)

lemma affine_common {K : Type*} [Field K] {x y a b : K × K} (hxy : x ≠ y)
    (g1 : x.2+a.2=x.1*a.1) (g2 : y.2+a.2=y.1*a.1)
    (g3 : x.2+b.2=x.1*b.1) (g4 : y.2+b.2=y.1*b.1) : a = b := by
  have h : (x.1-y.1)*(a.1-b.1) = 0 := by linear_combination -g1+g2+g3-g4
  rcases mul_eq_zero.mp h with hx|ha
  · have he := sub_eq_zero.mp hx
    exfalso
    apply hxy (Prod.ext he ?_)
    rw [he] at g1
    linear_combination g1-g2
  · have he := sub_eq_zero.mp ha
    apply Prod.ext he
    rw [he] at g1
    linear_combination g1-g3

lemma missing_parity {n m d : ℕ} (hn : 0 < n) (hlt : n < m) (hu : m ≤ n + d + 2)
    (hm : d + 1 < Erdos85.f m) (h : Erdos85.f n ≤ d) :
    Odd d ∧ Even (m - n) := by
  obtain ⟨G, hf, hg⟩ := lt_threshold_iff.mp hm
  obtain ⟨he, hr, ht⟩ := obstruction hn hlt hu h G hf hg
  let v : Fin m := ⟨n, hlt⟩
  obtain ⟨k, hk⟩ := link_even G hf v (ht v)
  rw [hr v] at hk
  exact ⟨⟨k - 1, by omega⟩, he⟩

/-- An exceptional failure of deletion at n forces a new drop one step
after the first higher record. The new missing degree is even, so the
higher record for that degree must be outside the entire deletion range. -/
lemma propagate {n m d : ℕ} (hn : 0 < n) (hlt : n < m) (hu : m ≤ n + d + 2)
    (hm : d + 1 < Erdos85.f m) (h : Erdos85.f n ≤ d)
    (hfirst : ∀ i < m, Erdos85.f i ≤ d + 1) :
    Erdos85.f (m + 1) ≤ d + 1 ∧
      ∀ i ≤ m + 1 + (d + 1) + 2, Erdos85.f i ≤ d + 1 + 1 := by
  obtain ⟨hod, hev⟩ := missing_parity hn hlt hu hm h
  rw [Nat.odd_iff] at hod
  rw [Nat.even_iff] at hev
  have hm1 : Erdos85.f (m + 1) ≤ d + 1 := by
    by_contra! hb
    have he := (missing_parity hn (show n < m + 1 by omega) (by omega) hb h).2
    rw [Nat.even_iff] at he
    omega
  refine ⟨hm1, fun i hi => ?_⟩
  by_contra! hb
  by_cases hlt' : i < m
  · have := hfirst i hlt'
    omega
  by_cases he : i = m
  · subst i
    have ho := (missing_parity (n := m - 1) (m := m) (d := d + 1)
      (by omega) (by omega) (by omega) hb (hfirst _ (by omega))).1
    rw [Nat.odd_iff] at ho
    omega
  have hi1 : i ≠ m + 1 := fun h => by subst i; omega
  have ho := (missing_parity (Nat.succ_pos m) (show m + 1 < i by omega) hi hb hm1).1
  rw [Nat.odd_iff] at ho
  omega

/-- Below d squared every admissible graph is regular. At equality a
vertex of higher degree would have odd degree and a perfect matching on
its neighborhood if d were even. -/
lemma regular_below {j d : ℕ}
    (G : SimpleGraph (Fin j)) (hG : ¬ cycleGraph 4 ⊑ G) (hmin : d ≤ G.minDegree)
    (hs : j < d ^ 2 ∨ j = d ^ 2 ∧ Even d) :
    G.IsRegularOfDegree d := by
  intro v
  have hj : 0 < j := Nat.zero_lt_of_lt v.isLt
  have hd : 2 ≤ d := by
    by_contra! hb
    interval_cases d <;> norm_num at hs <;> omega
  have hv : d ≤ G.degree v := hmin.trans (G.minDegree_le_degree v)
  by_contra hn
  let T := G.neighborFinset v
  let U (a : Fin j) := (G.neighborFinset a).erase v
  have du : (T : Set (Fin j)).PairwiseDisjoint U := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro x hxa hxb
    exact hab (unique_common G hG (ne_of_mem_erase hxa).symm
      ((G.mem_neighborFinset ..).mp ha) ((G.mem_neighborFinset ..).mp (mem_of_mem_erase hxa)).symm
      ((G.mem_neighborFinset ..).mp hb) ((G.mem_neighborFinset ..).mp (mem_of_mem_erase hxb)).symm)
  have hu : T.biUnion U ⊆ univ.erase v := by
    intro x hx
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hx
    exact mem_erase.mpr ⟨ne_of_mem_erase ha,mem_univ _⟩
  have cardU (a) (ha : a ∈ T) : d-1 ≤ (U a).card := by
    have hv : v ∈ G.neighborFinset a := (G.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp ha).symm
    have h := hmin.trans (G.minDegree_le_degree a)
    simpa only [U,card_erase_of_mem hv, G.card_neighborFinset_eq_degree] using Nat.sub_le_sub_right h 1
  have hv' : d + 1 ≤ T.card := by
    rw [show T = G.neighborFinset v from rfl, card_neighborFinset_eq_degree]
    omega
  have hmul : (d+1) * (d-1) + 1 = d ^ 2 := by
    rw [Nat.mul_sub_left_distrib, mul_one, add_mul, one_mul, sq]
    have : 1 ≤ d * d := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hsize : (d+1) * (d-1) ≤ (T.biUnion U).card := calc
    _ ≤ T.card * (d-1) := Nat.mul_le_mul_right _ hv'
    _ = ∑ _a ∈ T, (d-1) := by simp
    _ ≤ ∑ a ∈ T, (U a).card := sum_le_sum cardU
    _ = (T.biUnion U).card := (card_biUnion du).symm
  have hcard : (univ.erase v).card = j - 1 := by simp
  have hbound := card_le_card hu
  have hj' : j = d ^ 2 := by omega
  have hpar := (hs.resolve_left (by omega)).2
  have heq : T.biUnion U = univ.erase v := eq_of_subset_of_card_le hu (by omega)
  have hdeg : G.degree v = d + 1 := by
    by_contra hb
    have he : d + 1 < T.card := by simpa [T] using (show d + 1 < G.degree v by omega)
    have ht := Nat.mul_lt_mul_of_pos_right he (show 0 < d - 1 by omega)
    have hl : T.card * (d-1) ≤ (T.biUnion U).card := by
      rw [card_biUnion du]
      simpa using sum_le_sum cardU
    omega
  have ht : Even (G.degree v) := by
    apply link_even G hG v
    intro u hu'
    have hm : u ∈ T.biUnion U := by rw [heq]; simp [hu'.ne.symm]
    obtain ⟨x, hx, hm⟩ := mem_biUnion.mp hm
    exact ⟨x, (G.mem_neighborFinset ..).mp hx,
      (G.mem_neighborFinset ..).mp (mem_of_mem_erase hm)⟩
  rw [hdeg, Nat.even_iff] at ht
  rw [Nat.even_iff] at hpar
  omega

lemma unmatched {n d : ℕ} (G : SimpleGraph (Fin n)) (hf : ¬ cycleGraph 4 ⊑ G)
    (h : G.IsRegularOfDegree d) (hod : Odd d) (u : Fin n) :
    ∃ x, G.Adj u x ∧ ∀ y, G.Adj x y → ¬ G.Adj u y := by
  by_contra! hh
  have he : Even (G.degree u) := by
    apply link_even G hf u
    intro x hx
    obtain ⟨y, hxy, huy⟩ := hh x hx
    exact ⟨y, huy, hxy.symm⟩
  rw [h u] at he
  exact Nat.not_even_iff_odd.mpr hod he

/-- A vertex of a triangle in a regular graph of odd degree has a
vertex beyond distance two. This generalizes the neighborhood parity
argument for degree seven in Lemma 2.3 of Jain, Zenodo 24956156. -/
lemma far_vertex {n d : ℕ} (G : SimpleGraph (Fin n)) (hf : ¬ cycleGraph 4 ⊑ G)
    (h : G.IsRegularOfDegree d) (hod : Odd d)
    (v u w : Fin n) (hvu : G.Adj v u) (hvw : G.Adj v w) (huw : G.Adj u w) :
    ∃ y, y ≠ v ∧ ¬ G.Adj v y ∧ ∀ z, G.Adj v z → ¬ G.Adj y z := by
  by_contra! hnear
  obtain ⟨x, hux, hnone⟩ := unmatched G hf h hod u
  have hxv : x ≠ v := fun he => hnone w (by rw [he]; exact hvw) huw
  have hnv : ¬ G.Adj x v := fun e => hnone v e hvu.symm
  have witness (y : G.neighborSet x) :
      ∃ z : (G.neighborFinset v).erase u, G.Adj y.val z.val := by
    have hy : G.Adj x y.val := y.property
    have hyne : y.val ≠ v := fun he => hnv (he ▸ hy)
    have hw' : ∃ z, G.Adj v z ∧ G.Adj y.val z := by
      by_cases e : G.Adj v y.val
      · have he : y.val = u := unique_common G hf hxv hy e hux.symm hvu
        exact ⟨w, hvw, he.symm ▸ huw⟩
      · exact hnear y.val hyne e
    obtain ⟨z, hvz, hyz⟩ := hw'
    have hzu : z ≠ u := fun hz => hnone y.val hy (hz ▸ hyz.symm)
    exact ⟨⟨z, mem_erase.mpr ⟨hzu, (G.mem_neighborFinset ..).mpr hvz⟩⟩, hyz⟩
  choose f hfa using witness
  have hinj : Function.Injective f := by
    intro y z hyz
    have hvf := (G.mem_neighborFinset ..).mp (mem_of_mem_erase (f z).property)
    have hxy : G.Adj y.val (f z).val := hyz ▸ hfa y
    exact Subtype.ext (unique_common G hf
      (show x ≠ (f z).val from fun he => hnv (he.symm ▸ hvf.symm))
      y.property hxy.symm z.property (hfa z).symm)
  have hcard := Fintype.card_le_of_injective f hinj
  rw [G.card_neighborSet_eq_degree, Fintype.card_coe, card_erase_of_mem
    ((G.mem_neighborFinset ..).mpr hvu), G.card_neighborFinset_eq_degree, h x, h v] at hcard
  rw [Nat.odd_iff] at hod
  omega

lemma odd_range {n d : ℕ} (G : SimpleGraph (Fin n)) (hf : ¬ cycleGraph 4 ⊑ G)
    (h : G.IsRegularOfDegree d) (hod : Odd d) (hs : n < d ^ 2) (v : Fin n) :
    d * (d - 1) + 4 ≤ n ∧ Even n ∧
    ∃ y, y ≠ v ∧ ¬ G.Adj v y ∧ ∀ z, G.Adj v z → ¬ G.Adj y z := by
  have hp : 0 < d := hod.pos
  let T := G.neighborFinset v
  let U (a : Fin n) := (G.neighborFinset a).erase v
  let B := T.biUnion U
  have du : (T : Set (Fin n)).PairwiseDisjoint U := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro x hxa hxb
    exact hab (unique_common G hf (ne_of_mem_erase hxa).symm
      ((G.mem_neighborFinset ..).mp ha) ((G.mem_neighborFinset ..).mp (mem_of_mem_erase hxa)).symm
      ((G.mem_neighborFinset ..).mp hb) ((G.mem_neighborFinset ..).mp (mem_of_mem_erase hxb)).symm)
  have hT : T.card = d := (G.card_neighborFinset_eq_degree v).trans (h v)
  have hB : B.card = d * (d - 1) := by
    rw [show B = T.biUnion U from rfl, card_biUnion du]
    have hu (a : Fin n) (ha : a ∈ T) : (U a).card = d - 1 := by
      have hv : v ∈ G.neighborFinset a :=
        (G.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp ha).symm
      simp [U, card_erase_of_mem hv, h a]
    rw [sum_congr (s₂ := T) (g := fun _ => d - 1) rfl hu]
    simp [hT]
  have htri : (T ∩ B).Nonempty := by
    by_contra hno
    have hh := card_le_univ (T ∪ B)
    rw [card_union_of_disjoint (disjoint_iff_inter_eq_empty.mpr
        (not_nonempty_iff_eq_empty.mp hno)), hT, hB, Fintype.card_fin] at hh
    have hsq : d ^ 2 = d * (d - 1) + d := by
      nth_rw 1 [sq]
      calc
        d * d = d * (d - 1 + 1) := by rw [Nat.sub_add_cancel hp]
        _ = _ := by ring
    omega
  obtain ⟨u, hu⟩ := htri
  obtain ⟨hvu, hub⟩ := mem_inter.mp hu
  obtain ⟨w, hvw, hw⟩ := mem_biUnion.mp hub
  obtain ⟨y, hyv, hvy, hy⟩ := far_vertex G hf h hod v u w
    ((G.mem_neighborFinset ..).mp hvu) ((G.mem_neighborFinset ..).mp hvw)
    ((G.mem_neighborFinset ..).mp (mem_of_mem_erase hw)).symm
  have he : Even n := by
    have he' : Even (n * d) := by
      refine ⟨G.edgeFinset.card, ?_⟩
      simpa [show ∀ a, G.degree a = d from h, two_mul] using G.sum_degrees_eq_twice_card_edges
    exact (Nat.even_mul.mp he').resolve_right (Nat.not_even_iff_odd.mpr hod)
  refine ⟨?_, he, y, hyv, hvy, hy⟩
  obtain ⟨x, hvx, hx⟩ := unmatched G hf h hod v
  have hxy : x ≠ y := fun heq => hvy (heq ▸ hvx)
  have hxB : x ∉ B := by
    intro e
    obtain ⟨a, ha, hax⟩ := mem_biUnion.mp e
    exact hx a ((G.mem_neighborFinset ..).mp (mem_of_mem_erase hax)).symm
      ((G.mem_neighborFinset ..).mp ha)
  have hyB : y ∉ B := by
    intro e
    obtain ⟨a, ha, hay⟩ := mem_biUnion.mp e
    exact hy a ((G.mem_neighborFinset ..).mp ha)
      ((G.mem_neighborFinset ..).mp (mem_of_mem_erase hay)).symm
  have hvB : v ∉ B := by simp [B, U]
  have hc := card_le_univ (insert x (insert y (insert v B)))
  rw [card_insert_of_notMem (by simp [hxy, hvx.ne.symm, hxB]),
    card_insert_of_notMem (by simp [hyv, hyB]), card_insert_of_notMem hvB, hB,
    Fintype.card_fin] at hc
  have hev : Even (d * (d - 1)) := Nat.even_mul.mpr (Or.inr (by
    rw [Nat.even_iff]
    rw [Nat.odd_iff] at hod
    omega))
  rw [Nat.even_iff] at he hev
  omega

lemma pairs (K : Type) [Field K] [Fintype K] (ht : (2 : K) ≠ 0)
    (k : ℕ) (hk : 2 * k < Fintype.card K) :
    ∃ C : Finset K, C.card = 2 * k ∧ 0 ∉ C ∧ (∀ x ∈ C, -x ∈ C) ∧
      (C.image fun x => x * x).card ≤ k := by
  induction k with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
    obtain ⟨C, hc, h0, hneg, hi⟩ := ih (by omega)
    have hs : C.card < (univ.erase (0 : K)).card := by
      rw [card_erase_of_mem (mem_univ _), card_univ]
      omega
    obtain ⟨x, hx, hxc⟩ := exists_mem_notMem_of_card_lt_card hs
    have hx0 := ne_of_mem_erase hx
    have hnx : -x ≠ x := by
      intro heq
      apply mul_ne_zero ht hx0
      rw [two_mul, ← neg_add_cancel x]
      exact congrArg (fun t => t + x) heq.symm
    have hnc : -x ∉ C := fun h => hxc (by simpa using hneg _ h)
    refine ⟨insert x (insert (-x) C), ?_, ?_, ?_, ?_⟩
    · simp [hxc, hnc, hnx.symm, hc, Nat.mul_succ]
    · simp [h0, hx0, Ne.symm hx0]
    · intro y hy
      simp only [mem_insert] at hy ⊢
      rcases hy with rfl | rfl | h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (neg_neg _)
      · exact Or.inr (Or.inr (hneg _ h))
    · rw [image_insert, image_insert, neg_mul_neg, insert_idem]
      exact (card_insert_le ..).trans (by omega)

/-- Every missing loop in a full column can be replaced by a neighbor in
column zero. Opposite columns need exactly the same replacement. -/
lemma columns (K : Type) [Field K] [Fintype K] {d q : ℕ}
    (hq : Fintype.card K = q) (hd : d < q) :
    ∃ (C : Finset K) (E : Finset (K × K)),
      C.card = d ∧ 0 ∉ C ∧ E.card ≤ (if q % 2 = 0 then 0 else (d+1)/2) ∧
      ∀ x ∈ C, ∀ y, y + y = x * x → ((0 : K), -y) ∈ E := by
  by_cases ht : (2 : K) = 0
  · obtain ⟨C, hs, hc⟩ := exists_subset_card_eq (s := univ.erase (0 : K))
      (n := d) (by rw [card_erase_of_mem (mem_univ _), card_univ, hq]; omega)
    refine ⟨C, ∅, hc, fun h => (ne_of_mem_erase (hs h)) rfl, by simp, ?_⟩
    intro x hx y hy
    have hn := ne_of_mem_erase (hs hx)
    rw [← two_mul, ht, zero_mul] at hy
    exact (mul_ne_zero hn hn hy.symm).elim
  · have hn : q % 2 ≠ 0 := by
      intro h
      have he := FiniteField.even_card_iff_char_two (F := K) |>.mpr (hq.symm ▸ h)
      have h2 := CharP.cast_eq_zero K (ringChar K)
      rw [he, Nat.cast_ofNat] at h2
      exact ht h2
    obtain ⟨S, hs, h0, _, him⟩ := pairs K ht ((d+1)/2) (by omega)
    obtain ⟨C, hc, hc'⟩ := exists_subset_card_eq (s := S) (n := d) (by omega)
    let E := (S.image fun x => x * x).image (fun z => ((0 : K), -(z / 2)))
    refine ⟨C, E, hc', fun h => h0 (hc h), ?_, ?_⟩
    · rw [if_neg hn]
      exact card_image_le.trans him
    intro x hx y hy
    have hdiv : x * x / 2 = y := (div_eq_iff ht).mpr (by rw [mul_two, hy])
    exact mem_image.mpr ⟨x * x, mem_image_of_mem _ (hc hx), by simp [hdiv]⟩

/-- A uniform lower bound for all intermediate orders, including powers
of two and odd prime powers. -/
theorem dense_columns {q n d : ℕ} (hp : IsPrimePow q) (hd : d < q) (hn : 0 < n)
    (hlo : d * q + (if q % 2 = 0 then 0 else (d+1)/2) ≤ n) (hhi : n ≤ q ^ 2) :
    d < Erdos85.f n := by
  classical
  obtain ⟨p, k, hp', hk, hpk⟩ := (isPrimePow_nat_iff q).mp hp
  let _ : Fact p.Prime := ⟨hp'⟩
  let K := GaloisField p k
  let _ : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = q := by
    rw [← Nat.card_eq_fintype_card]
    exact (GaloisField.card p k hk.ne').trans hpk
  let G : SimpleGraph (K × K) := {
    Adj := fun x y => x ≠ y ∧ x.2 + y.2 = x.1 * y.1
    symm := ⟨fun {x y} h => ⟨h.1.symm, by simpa [add_comm, mul_comm] using h.2⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  have free : ¬ cycleGraph 4 ⊑ G := avoid_of_common G
    (fun h h1 h2 h3 h4 => affine_common h h1.2 h2.2 h3.2 h4.2)
  obtain ⟨C, E, hC, h0, hE, hr⟩ := columns K hc hd
  let B := (C ×ˢ (univ : Finset K)) ∪ E
  have hB : B.card ≤ n := calc
    _ ≤ (C ×ˢ (univ : Finset K)).card + E.card := card_union_le _ _
    _ ≤ n := by rw [card_product, card_univ, hC, hc]; omega
  have hu : n ≤ (univ : Finset (K × K)).card := by
    rw [card_univ, Fintype.card_prod, hc, ← sq]
    exact hhi
  obtain ⟨S, hBS, _, hS⟩ := exists_subsuperset_card_eq (subset_univ B) hB hu
  let e : Fin n ≃ S := (Fintype.equivFinOfCardEq (by simpa using hS)).symm
  let emb := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  let H := G.comap emb
  let _ : DecidableRel H.Adj := fun _ _ => Classical.propDecidable _
  let hom : H ↪g G := SimpleGraph.Embedding.comap emb _
  apply lt_threshold_iff.mpr
  refine ⟨H, fun h => free (h.trans ⟨hom.toCopy⟩), ?_⟩
  let _ : NeZero n := ⟨hn.ne'⟩
  apply H.le_minDegree_of_forall_le_degree
  intro v
  let x := emb v
  have exists_adj (t : C) :
      ∃ y : S, G.Adj x y.val ∧ (y.val.1 = t.val ∨ (y.val.1 = 0 ∧ t.val = x.1)) := by
    let z : K × K := (t.val, x.1 * t.val - x.2)
    by_cases he : x = z
    · have hx : x.1 = t.val := congrArg Prod.fst he
      have hy : x.2 = x.1 * t.val - x.2 := congrArg Prod.snd he
      have hx0 : x.1 ≠ 0 := fun h => h0 ((hx.symm.trans h) ▸ t.property)
      have hc' : (0, -x.2) ∈ S := hBS (mem_union_right _ (hr t t.property x.2
        (by rw [hx] at hy; linear_combination hy)))
      exact ⟨⟨_, hc'⟩, ⟨fun h => hx0 (congrArg Prod.fst h), by simp⟩, Or.inr ⟨rfl, hx.symm⟩⟩
    · have hz : z ∈ S := hBS (mem_union_left _ (mem_product.mpr ⟨t.property, mem_univ _⟩))
      exact ⟨⟨_, hz⟩, ⟨he, by dsimp [z]; ring⟩, Or.inl rfl⟩
  choose y hadj hcol using exists_adj
  let nb (t : C) : H.neighborSet v := ⟨e.symm (y t), by
    change G.Adj x (e (e.symm (y t))).val
    rw [e.apply_symm_apply]
    exact hadj t⟩
  have hi : Function.Injective nb := by
    intro a b hab
    have hh : (y a).val.1 = (y b).val.1 := by
      simpa [nb] using congrArg (fun u : H.neighborSet v => (e u.val).val.1) hab
    apply Subtype.ext
    rcases hcol a with ha | ⟨ha, he⟩ <;> rcases hcol b with hb | ⟨hb, hf⟩
    · exact ha.symm.trans (hh.trans hb)
    · exact (h0 ((ha.symm.trans (hh.trans hb)) ▸ a.property)).elim
    · exact (h0 ((hb.symm.trans (hh.symm.trans ha)) ▸ b.property)).elim
    · exact he.trans hf.symm
  calc
    d = Fintype.card C := by simp [hC]
    _ ≤ Fintype.card (H.neighborSet v) := Fintype.card_le_of_injective nb hi
    _ = H.degree v := H.card_neighborSet_eq_degree v

lemma bilinear_common {K : Type} [Field K] {x y a b : K × K} (hxy : x ≠ y)
    (h1 : x.1 * a.2 + x.2 * a.1 = 1) (h2 : y.1 * a.2 + y.2 * a.1 = 1)
    (h3 : x.1 * b.2 + x.2 * b.1 = 1) (h4 : y.1 * b.2 + y.2 * b.1 = 1) : a = b := by
  let D := x.1 * y.2 - x.2 * y.1
  have hD : D ≠ 0 := by
    intro he
    apply hxy
    dsimp [D] at he
    apply Prod.ext
    · linear_combination y.1 * h1 - x.1 * h2 + a.1 * he
    · linear_combination y.2 * h1 - x.2 * h2 - a.2 * he
  apply Prod.ext
  · apply mul_left_cancel₀ hD
    dsimp [D]
    linear_combination x.1 * h2 - y.1 * h1 - x.1 * h4 + y.1 * h3
  · apply mul_left_cancel₀ hD
    dsimp [D]
    linear_combination y.2 * h1 - x.2 * h2 - y.2 * h3 + x.2 * h4

set_option maxHeartbeats 500000 in
lemma binary_field (K : Type) [Field K] [Fintype K] {q : ℕ}
    (hc : Fintype.card K = q) (he : q % 2 = 0) : q < Erdos85.f (q ^ 2 - 1) := by
  have h2 : (2 : K) = 0 := by
    have hch := (FiniteField.even_card_iff_char_two (F := K)).mpr (hc.symm ▸ he)
    have htwo := CharP.cast_eq_zero K (ringChar K)
    rw [hch, Nat.cast_ofNat] at htwo
    exact htwo
  let S := (univ : Finset (K × K)).erase 0
  have hS : S.card = q ^ 2 - 1 := by simp [S, hc, sq]
  let e := (Fintype.equivFinOfCardEq (show Fintype.card S = q ^ 2 - 1 by simpa using hS)).symm
  let f := fun v => (e v).val
  have fi : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  let G : SimpleGraph (Fin (q ^ 2 - 1)) := {
    Adj := fun v w => (f v).1 * (f w).2 + (f v).2 * (f w).1 = 1
    symm := ⟨fun {v w} h => by
      rw [mul_comm (f w).1, mul_comm (f w).2, add_comm]
      exact h⟩
    loopless := ⟨fun v h => by
      rw [mul_comm (f v).2, ← two_mul, h2, zero_mul] at h
      exact zero_ne_one h⟩ }
  have hf : ¬ cycleGraph 4 ⊑ G := avoid_of_common G
    (fun h g1 g2 g3 g4 => fi (bilinear_common (fi.ne h) g1 g2 g3 g4))
  refine lt_threshold_iff.mpr ⟨G, hf, ?_⟩
  have hq' : 2 ≤ q := hc ▸ Fintype.one_lt_card
  have hq2 : 2 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq' _
  let _ : NeZero (q ^ 2 - 1) := ⟨by omega⟩
  apply G.le_minDegree_of_forall_le_degree
  intro v
  let x := f v
  have hx : x ≠ 0 := ne_of_mem_erase (e v).property
  obtain ⟨a, ha⟩ : ∃ a : K × K, x.1 * a.2 + x.2 * a.1 = 1 := by
    by_cases hx1 : x.1 = 0
    · have hx2 : x.2 ≠ 0 := fun h => hx (Prod.ext hx1 h)
      exact ⟨(x.2⁻¹, 0), by simp [hx2]⟩
    · exact ⟨(0, x.1⁻¹), by simp [hx1]⟩
  let y := fun t : K => (a.1 + x.1 * t, a.2 + x.2 * t)
  have hy (t : K) : x.1 * (y t).2 + x.2 * (y t).1 = 1 := by
    dsimp [y]
    linear_combination ha + x.1 * x.2 * t * h2
  have hym (t : K) : y t ∈ S := by
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    intro hh
    have h := hy t
    rw [hh] at h
    simp at h
  let nb (t : K) : G.neighborSet v := ⟨e.symm ⟨y t, hym t⟩, by
    change x.1 * (e (e.symm ⟨y t, hym t⟩)).val.2 + x.2 * (e (e.symm ⟨y t, hym t⟩)).val.1 = 1
    rw [e.apply_symm_apply]
    exact hy t⟩
  have inj : Function.Injective nb := by
    intro s t hst
    have hy' : y s = y t := by
      simpa [nb] using congrArg (fun u : G.neighborSet v => (e u.val).val) hst
    by_cases he1 : x.1 = 0
    · have he2 : x.2 ≠ 0 := fun h => hx (Prod.ext he1 h)
      exact mul_left_cancel₀ he2 (add_left_cancel (congrArg Prod.snd hy'))
    · exact mul_left_cancel₀ he1 (add_left_cancel (congrArg Prod.fst hy'))
  exact hc.ge.trans ((Fintype.card_le_of_injective nb inj).trans_eq
    (G.card_neighborSet_eq_degree v))

/-- The standard alternating-form graph gives the input to H3 at every
even prime power. -/
theorem binary_input {q : ℕ} (hq : IsPrimePow q) (he : q % 2 = 0) :
    q < Erdos85.f (q ^ 2 - 1) := by
  obtain ⟨p, k, hp', hk, hpk⟩ := (isPrimePow_nat_iff q).mp hq
  let _ : Fact p.Prime := ⟨hp'⟩
  let K := GaloisField p k
  let _ : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = q := by
    rw [← Nat.card_eq_fintype_card]
    exact (GaloisField.card p k hk.ne').trans hpk
  exact binary_field K hc he

lemma regular_witness {i d : ℕ} (hi : i < d ^ 2) (h : d < Erdos85.f i) :
    ∃ G : SimpleGraph (Fin i), ¬ cycleGraph 4 ⊑ G ∧ G.IsRegularOfDegree d := by
  obtain ⟨G, hG, hg⟩ := lt_threshold_iff.mp h
  exact ⟨G, hG, regular_below G hG hg (.inl hi)⟩

lemma regular_gives {i d : ℕ} (hi : 0 < i)
    (h : ∃ G : SimpleGraph (Fin i), ¬ cycleGraph 4 ⊑ G ∧ G.IsRegularOfDegree d) :
    d < Erdos85.f i := by
  obtain ⟨G, hG, hg⟩ := h
  let _ : NeZero i := ⟨hi.ne'⟩
  exact lt_threshold_iff.mpr ⟨G, hG, hg.minDegree_eq.ge⟩

lemma witness_positive {i d : ℕ} (hd : 0 < d) (h : d < Erdos85.f i) : 0 < i := by
  by_contra! hn
  obtain ⟨G, _, hg⟩ := lt_threshold_iff.mp h
  obtain rfl : i = 0 := by omega
  simp at hg
  omega

lemma field_square {d q : ℕ} (hq : IsPrimePow q) (hd : d < q) :
    d < Erdos85.f (q ^ 2) := by
  have hq' : 0 < q := by omega
  apply dense_columns hq hd (by positivity) _ le_rfl
  have he : d * q + q ≤ q ^ 2 := by
    rw [← Nat.succ_mul, sq]
    exact Nat.mul_le_mul_right _ hd
  split <;> omega

lemma field_gap {d n : ℕ} (hn : 0 < n) (h : Erdos85.f n ≤ d)
    (hflat : ∀ i ≤ n + d + 2, Erdos85.f i ≤ d + 1)
    (q : ℕ) (hq : IsPrimePow q) (hd : d < q) :
    (q = d + 1 ∧ q ^ 2 < n) ∨
      n < d * q + (if q % 2 = 0 then 0 else (d+1)/2) := by
  by_cases hs : n ≤ q ^ 2
  · exact Or.inr (lt_of_not_ge fun hlo => h.not_gt (dense_columns hq hd hn hlo hs))
  · refine Or.inl ⟨?_, by omega⟩
    by_contra he
    exact (hflat (q^2) (by omega)).not_gt (field_square hq (by omega))

/-- A single graph in the forbidden interval at any odd degree gives
an actual drop, with an exact value at its left endpoint. -/
theorem odd_drop {n d : ℕ} (ho : Odd d) (hn : 0 < n)
    (hs : n + 1 < d ^ 2) (hd : d < Erdos85.f n) :
    Erdos85.f n = d + 1 ∧ Erdos85.f (n + 1) ≤ d := by
  have even_size {d i : ℕ} (hod : Odd d)
      (hr : ∃ G : SimpleGraph (Fin i), ¬ cycleGraph 4 ⊑ G ∧ G.IsRegularOfDegree d) :
      Even i := by
    obtain ⟨G, _, hg⟩ := hr
    have he : Even (i * d) := by
      refine ⟨G.edgeFinset.card, ?_⟩
      simpa [show ∀ v, G.degree v = d from hg, two_mul] using G.sum_degrees_eq_twice_card_edges
    exact (Nat.even_mul.mp he).resolve_right (Nat.not_even_iff_odd.mpr hod)
  constructor
  · by_contra he
    have hhi : d + 1 < Erdos85.f n := by omega
    obtain ⟨G, hf, hg⟩ := lt_threshold_iff.mp hhi
    have hr := regular_below G hf (show d ≤ G.minDegree by omega) (.inl (by omega))
    let _ : NeZero n := ⟨hn.ne'⟩
    have heq : G.minDegree = d := hr.minDegree_eq
    omega
  · by_contra! hhi
    have h0 := even_size ho (regular_witness (show n < d ^ 2 by omega) hd)
    have h1 := even_size ho (regular_witness hs hhi)
    rw [Nat.even_iff] at h0 h1
    omega

/-- Necessity verifies that the reduction asks for no stronger asymptotic
claim. In particular the odd-degree exclusion is forced by the handshake
identity at two consecutive regular orders. -/
theorem necessary (h : ∀ᶠ n in atTop, Erdos85.f n ≤ Erdos85.f (n + 1)) :
    H1 ∧ H2 ∧ H3 ∧ H4 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have transfer {d i n : ℕ} (hd : N + 2 ≤ d) (hi : d < Erdos85.f i) (hl : i ≤ n) :
      d < Erdos85.f n := by
    have hpos := witness_positive (by omega) hi
    have hNi : N ≤ i := by
      let _ : NeZero i := ⟨hpos.ne'⟩
      obtain ⟨G, _, hg⟩ := lt_threshold_iff.mp hi
      have hmin := G.minDegree_lt_card
      rw [Fintype.card_fin] at hmin
      omega
    induction n, hl using Nat.le_induction with
    | base => exact hi
    | succ n hn ih => exact ih.trans_le (hN n (by omega))
  refine ⟨eventually_atTop.mpr ⟨N + 2, ?_⟩, eventually_atTop.mpr ⟨N + 2, ?_⟩,
    eventually_atTop.mpr ⟨N + 2, ?_⟩, eventually_atTop.mpr ⟨N + 2, ?_⟩⟩
  · intro d hd ho i _ hlo hs G hr _
    have hi : 0 < i := by omega
    by_contra hf
    have hreg : ∃ K : SimpleGraph (Fin i), ¬ cycleGraph 4 ⊑ K ∧ K.IsRegularOfDegree d :=
      ⟨G, hf, hr⟩
    have hh := regular_gives hi hreg
    have hb := (odd_drop ho hi (by omega) hh).2
    exact hb.not_gt (transfer hd hh (Nat.le_succ i))
  · intro d hd _ i n hi hin hn hreg
    exact regular_witness hn (transfer hd (regular_gives hi hreg) hin.le)
  · intro d hd hr
    have hs : 2 ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left (by omega) _
    have start : d < Erdos85.f (d ^ 2 - 1) := by
      rcases hr with ⟨he, hp⟩ | hreg
      · exact binary_input hp (Nat.even_iff.mp he)
      · exact regular_gives (by omega) hreg
    have hh := transfer (n := d ^ 2) hd start (by omega)
    obtain ⟨G, hf, hg⟩ := lt_threshold_iff.mp hh
    exact ⟨G, hf, hg, fun he => regular_below G hf hg (.inr ⟨rfl, he⟩)⟩
  · rintro d hd n _ ⟨i, hi, hG⟩ _ _
    exact lt_threshold_iff.mp (transfer hd (lt_threshold_iff.mpr hG) hi.le)

lemma fill (h₁ : H1) (h₂ : H2) (h₃ : H3) (h₄ : H4) :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, (∃ i < n, d < Erdos85.f i) →
      (∀ m ≤ n + d + 2, Erdos85.f m ≤ d + 1) → d < Erdos85.f n := by
  unfold H1 at h₁
  unfold H2 at h₂
  unfold H3 at h₃
  unfold H4 at h₄
  filter_upwards [h₁, h₂, h₃, h₄, eventually_ge_atTop 2] with d ho he hs hf hd
  rintro n ⟨i, hin, hi⟩ hflat
  have hi0 := witness_positive (by omega) hi
  have below (j : ℕ) (hij : i ≤ j) (hj : j < d ^ 2) :
      ∃ G : SimpleGraph (Fin j), ¬ cycleGraph 4 ⊑ G ∧ G.IsRegularOfDegree d := by
    have hr := regular_witness (hij.trans_lt hj) hi
    rcases hij.eq_or_lt with rfl | hij'
    · exact hr
    rcases Nat.even_or_odd d with h | h
    · exact he h i j hi0 hij' hj hr
    · obtain ⟨G, hG, hg⟩ := hr
      have hh := odd_range G hG hg h (hij.trans_lt hj)
      obtain ⟨hb, hev, _⟩ := hh ⟨0, hi0⟩
      have hu : i + 3 ≤ d ^ 2 := by
        have hs' := h.pow (n := 2)
        rw [Nat.odd_iff] at hs'
        rw [Nat.even_iff] at hev
        omega
      exact (hG (ho h i hev hb hu G hg fun v => (hh v).2.2)).elim
  rcases lt_trichotomy n (d ^ 2) with hn | hn | hn
  · exact regular_gives (by omega) (below n hin.le hn)
  · subst n
    obtain ⟨G, hG, hg, _⟩ := hs (.inr (below (d ^ 2 - 1) (by omega) (by omega)))
    exact lt_threshold_iff.mpr ⟨G, hG, hg⟩
  · by_contra! hmiss
    have forb (m : ℕ) (hm : m ≤ n + d + 2) (G : SimpleGraph (Fin m))
        (hg : d + 1 ≤ G.minDegree) : cycleGraph 4 ⊑ G := by
      by_contra hG
      exact (hflat m hm).not_gt (lt_threshold_iff.mpr ⟨G, hG, hg⟩)
    exact hmiss.not_gt (lt_threshold_iff.mpr (hf n hn
      ⟨i, hin, lt_threshold_iff.mp hi⟩ forb (field_gap (by omega) hmiss hflat)))

theorem main : H1 → H2 → H3 → H4 → type_of% @Erdos85.erdos_85 := by
  intro h₁ h₂ h₃ h₄
  obtain ⟨D, hD⟩ := eventually_atTop.mp (fill h₁ h₂ h₃ h₄)
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (D+1)
  have hbig := field_square hprime.isPrimePow (show D < p from hp)
  refine eventually_atTop.mpr ⟨p ^ 2, fun t ht => ?_⟩
  let n := t + 1
  have hn : 0 < n := Nat.succ_pos t
  obtain ⟨j, hj, hrecord⟩ := (range n).exists_mem_eq_sup
    (f := Erdos85.f) (by exact ⟨t, mem_range.mpr (Nat.lt_succ_self t)⟩)
  have hmax (i : ℕ) (hi : i < n) : Erdos85.f i ≤ Erdos85.f j :=
    hrecord ▸ (Finset.le_sup (s := range n) (f := Erdos85.f) (mem_range.mpr hi))
  change Erdos85.f t ≤ Erdos85.f n
  apply (hmax t (Nat.lt_succ_self t)).trans
  by_contra! hdrop
  have hmin := hbig.trans_le (hmax (p ^ 2) (Nat.lt_succ_of_le ht))
  let d := Erdos85.f j - 1
  have hd : Erdos85.f j = d + 1 := by dsimp [d]; omega
  have hmiss : Erdos85.f n ≤ d := by omega
  by_cases hex : ∃ m, d + 1 < Erdos85.f m ∧ m ≤ n + d + 2
  · let M := Nat.find hex
    have ⟨hhigh, hnear⟩ := Nat.find_spec hex
    change d + 1 < Erdos85.f M at hhigh
    change M ≤ n + d + 2 at hnear
    have hfirst (i : ℕ) (hi : i < M) : Erdos85.f i ≤ d + 1 := by
      by_contra! h
      exact Nat.find_min hex hi ⟨h, by omega⟩
    have hlt : n < M := by
      by_contra! h
      rcases h.eq_or_lt with h | h
      · rw [h] at hhigh
        omega
      · have := hmax M h
        omega
    obtain ⟨hnew, hgap⟩ := propagate hn hlt hnear hhigh hmiss hfirst
    exact hnew.not_gt (hD (d + 1) (by omega) (M + 1)
      ⟨M, Nat.lt_succ_self _, hhigh⟩ hgap)
  · have hbound (i : ℕ) (hi : i ≤ n + d + 2) : Erdos85.f i ≤ d + 1 := by
      by_contra! h
      exact hex ⟨i, h, hi⟩
    exact hmiss.not_gt (hD d (by omega) n ⟨j, mem_range.mp hj, by omega⟩ hbound)

end OMA.R_Erdos85_erdos_85_R2
