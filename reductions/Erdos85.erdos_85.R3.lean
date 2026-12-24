import FormalConjectures.ErdosProblems.«85»
import Mathlib

-- Reduction Erdos85.erdos_85.R3 of Erdős Problem 85
-- Credit: @yuka30240

/-!
# A gap for integer matrices and a deficiency-three exclusion

Put E(X) = sum of all entries of the product X times X. For X
symmetric this is the sum of squared row sums. Subject only to
symmetry, integrality, trace zero, and the upper bounds d on the
diagonal and 1 off the diagonal of X squared, the following holds
for d >= 5, n <= d^2 and nd even.

* If E(X) > nd^2 - (4d - 4), X or -X is the adjacency matrix of a
  d-regular graph with no quadrilateral. Indeed, integrality bounds
  each absolute row sum by d. Two deficient rows cost too much and
  one row with deficit one is excluded by parity. Saturated rows
  have one sign and the square forces that sign to be global. Trace
  zero then excludes loops. See IntegralSquare.recover.
* Thus a near-optimal integer lower bound is as good as equality.
  For larger orders a varying norm bound gives a similar assertion
  with gap 2d - 1 and no need for a common row sign.
* For every odd d >= 5 the order n = d(d-1)+4 is impossible.
  The proof first bounds the sum of the two uncovered degrees on
  each triangle edge by the deficiency. At deficiency three the
  uncovered edges form a perfect matching M. The distance greater
  than two relation F has degree two. A discrete trace inequality
  forces MF = F, so the leave consists of copies of K4. Two
  projections now force d and d-4 to be squares. See the lemmas
  under TriangleLinks, in particular odd_three. The special case
  d = 7 has other proofs by Waddle (c4-star-ramsey) and Jain
  (Zenodo 24956156).

H3 isolates the binary square transition as one integer lower bound.
Theorem necessary_bounds also proves the converse direction for
all four conditions. Only consecutive orders are tested in H2 and
H4. The latter only needs attention far from the next record and
below the available field intervals.

The deletion, field and threshold helpers and the final record
argument are adapted from R2 by @yuka30240. That file credits
@desenyon for the deletion argument, @physbuzz for the common
neighbor criterion and coordinate arguments, Boza arXiv:2409.12770,
Walters et al. Zenodo 23519149 for the square transition, and
Jain for the degree-seven parity argument.
-/

namespace OMA.R_Erdos85_erdos_85_R3

open SimpleGraph Filter Finset
open scoped Classical

section
open Matrix

/-- Strict loss in the odd band. The orders below this band are
excluded in the proof, including the entire deficiency-three family. -/
def H1 : Prop :=
  ∀ᶠ d : ℕ in atTop, Odd d → ∀ n : ℕ, Even n →
    d*(d-1)+6 ≤ n → n+3 ≤ d^2 →
    ∀ X : Matrix (Fin n) (Fin n) ℤ, Xᵀ=X → X.trace=0 →
      (∀ a b, (X*X) a b ≤ if a=b then (d:ℤ) else 1) →
      (∑ a, ∑ b, (X*X) a b) ≤ (n:ℤ)*d^2-(4*d-4)

/-- A one-step lower bound with a gap of 4d-4. The binary square
transition is separated out. -/
def H2 : Prop :=
  ∀ᶠ d : ℕ in atTop, Even d → ∀ i : ℕ, 0 < i → i < d^2 →
    (i+1 < d^2 ∨ ¬IsPrimePow d) →
    (∃ X : Matrix (Fin i) (Fin i) ℤ, Xᵀ=X ∧ X.trace=0 ∧
      (∀ a b, (X*X) a b ≤ if a=b then (d:ℤ) else 1) ∧
      (i:ℤ)*d^2-(4*d-4) < ∑ a, ∑ b, (X*X) a b) →
    (∃ X : Matrix (Fin (i+1)) (Fin (i+1)) ℤ, Xᵀ=X ∧ X.trace=0 ∧
      (∀ a b, (X*X) a b ≤ if a=b then (d:ℤ) else 1) ∧
      (i+1:ℤ)*d^2-(4*d-4) < ∑ a, ∑ b, (X*X) a b)

/-- An integer optimization problem at powers of two. The constraints
are only a trace identity, symmetry, and upper bounds on the square. -/
def H3 : Prop :=
  ∀ᶠ d : ℕ in atTop, Even d → IsPrimePow d →
    (∃ X : Matrix (Fin (d^2)) (Fin (d^2)) ℤ, Xᵀ=X ∧ X.trace=0 ∧
      (∀ a b, (X*X) a b ≤ if a=b then (d:ℤ) else 1) ∧
      (d^2:ℤ)*d^2-(4*d-4) < ∑ a, ∑ b, (X*X) a b)

/-- Off the regular range, allow a separate diagonal bound for each
row. Only the first missing order after a realization needs attention,
and only outside the explicit field intervals and deletion range. -/
def H4 : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ i : ℕ, (d^2 < i+1 ∨ d^2=i+1 ∧ Odd d) →
    (∃ G : SimpleGraph (Fin i), ¬cycleGraph 4 ⊑ G ∧ d ≤ G.minDegree) →
    (∀ m ≤ i+1+d+2, ∀ G : SimpleGraph (Fin m), d+1 ≤ G.minDegree → cycleGraph 4 ⊑ G) →
    (∀ q : ℕ, IsPrimePow q → d < q →
      (q=d+1 ∧ q^2 < i+1) ∨ i+1 < d*q + (if q%2=0 then 0 else (d+1)/2)) →
    ∃ X : Matrix (Fin (i+1)) (Fin (i+1)) ℤ, Xᵀ=X ∧ (∀ a, X a a=0) ∧
      (∀ a b, a≠b → (X*X) a b ≤ 1) ∧ (∀ a, (d:ℤ) ≤ (X*X) a a) ∧
      (∑ a, ((X*X) a a)^2)-(2*(d:ℤ)-1) < ∑ a, ∑ b, (X*X) a b

end

/- Threshold transfer, graph counting and field constructions. -/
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

/-- The standard alternating-form graph gives the input to the square transition at every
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

/- Local links and the deficiency-three argument. -/

section
open SimpleGraph Filter Finset
open scoped Classical
namespace TriangleLinks

variable {n d : ℕ} {G : SimpleGraph (Fin n)}

/-- The outer point attached to a specified unmatched edge.
The pigeonhole argument here refines the one in R2.far_vertex. -/
lemma forced_outside (hf : ¬ cycleGraph 4 ⊑ G) (h : G.IsRegularOfDegree d)
    {v u w x : Fin n} (hvu : G.Adj v u) (hvw : G.Adj v w) (huw : G.Adj u w)
    (hux : G.Adj u x) (hnone : ∀ y, G.Adj x y → ¬ G.Adj u y) :
    ∃ y, G.Adj x y ∧ y ≠ v ∧ ¬ G.Adj v y ∧ ∀ z, G.Adj v z → ¬ G.Adj y z := by
  by_contra! hnear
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
      · exact hnear y.val hy hyne e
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
  have hp : 0 < d := by
    rw [← h u, ← G.card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨x, (G.mem_neighborFinset ..).mpr hux⟩
  omega

lemma unmatched_edge_budget (hf : ¬ cycleGraph 4 ⊑ G) (h : G.IsRegularOfDegree d)
    {v u w : Fin n} (hvu : G.Adj v u) (hvw : G.Adj v w) (huw : G.Adj u w)
    (L : Fin n → Finset (Fin n)) (hL : ∀ a, ∀ b ∈ L a,
      G.Adj a b ∧ ∀ z, G.Adj b z → ¬ G.Adj a z) :
    d*(d-1)+1+(L v).card+(L u).card ≤ n := by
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
  have hBv : v ∉ B := by simp [B, U]
  have hLB : Disjoint (insert v B) (L v) := by
    refine disjoint_left.mpr ?_
    intro x hx hxL
    obtain ⟨hvx, hn⟩ := hL v x hxL
    rcases mem_insert.mp hx with rfl|hxb
    · exact hvx.ne rfl
    obtain ⟨a, ha, hax⟩ := mem_biUnion.mp hxb
    exact hn a ((G.mem_neighborFinset ..).mp (mem_of_mem_erase hax)).symm
      ((G.mem_neighborFinset ..).mp ha)
  let R := (insert v B ∪ L v)ᶜ
  have plenty (x : L u) : ∃ y : R, G.Adj x.val y.val := by
    obtain ⟨hux, hn⟩ := hL u x x.property
    obtain ⟨y, hxy, hyv, hvy, hy⟩ := forced_outside hf h hvu hvw huw hux hn
    refine ⟨⟨y, mem_compl.mpr ?_⟩, hxy⟩
    intro e
    rcases mem_union.mp e with e|e
    · obtain ⟨a, ha, hay⟩ := mem_biUnion.mp ((mem_insert.mp e).resolve_left hyv)
      exact hy a ((G.mem_neighborFinset ..).mp ha)
        ((G.mem_neighborFinset ..).mp (mem_of_mem_erase hay)).symm
    · exact hvy (hL v y e).1
  choose f hadj using plenty
  have hinj : Function.Injective f := by
    intro x y e
    have hxu := (hL u x x.property).1
    have hyu := (hL u y y.property).1
    have he : u ≠ (f y).val := by
      intro hu
      apply (mem_compl.mp (f y).property)
      rw [← hu]
      exact mem_union_left _ (mem_insert_of_mem (mem_biUnion.mpr
        ⟨w, (G.mem_neighborFinset ..).mpr hvw, mem_erase.mpr ⟨hvu.ne.symm,
          (G.mem_neighborFinset ..).mpr huw.symm⟩⟩))
    exact Subtype.ext (unique_common G hf he hxu (e ▸ hadj x : G.Adj x.val (f y).val).symm hyu (hadj y).symm)
  have hh := Fintype.card_le_of_injective f hinj
  unfold R at hh
  rw [Fintype.card_coe, Fintype.card_coe, card_compl,
    Fintype.card_fin, card_union_of_disjoint hLB, card_insert_of_notMem hBv, hB] at hh
  have hk := card_le_univ (insert v B ∪ L v)
  rw [Fintype.card_fin, card_union_of_disjoint hLB, card_insert_of_notMem hBv, hB] at hk
  omega
end TriangleLinks

end

section
open SimpleGraph Filter Finset
open scoped Classical
namespace TriangleLinks
variable {n d : ℕ} {G : SimpleGraph (Fin n)}

lemma residual_parity (hf : ¬ cycleGraph 4 ⊑ G) (h : G.IsRegularOfDegree d)
    (L : Fin n → Finset (Fin n))
    (hL : ∀ x a, a ∈ L x ↔ G.Adj x a ∧ ∀ y, G.Adj a y → ¬ G.Adj x y)
    (x : Fin n) : (L x).card ≤ d ∧ Even (d-(L x).card) := by
  let T := G.neighborFinset x
  have sub : L x ⊆ T := fun a ha => (G.mem_neighborFinset ..).mpr ((hL x a).mp ha).1
  have ht : T.card=d := (G.card_neighborFinset_eq_degree x).trans (h x)
  refine ⟨(card_le_card sub).trans ht.le, ?_⟩
  let S := (T \ L x : Finset (Fin n))
  let B := G.induce (↑S : Set (Fin n))
  have one (a : (↑S : Set (Fin n))) : B.degree a=1 := by
    apply degree_eq_one_iff_existsUnique_adj.mpr
    obtain ⟨ha,hout⟩ := mem_sdiff.mp a.property
    have hx := (G.mem_neighborFinset ..).mp ha
    rw [hL,not_and] at hout
    have hpos := hout hx
    push Not at hpos
    obtain ⟨y,hay,hxy⟩ := hpos
    have hy : y ∈ S := mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr hxy,
      fun he => ((hL _ _).mp he).2 _ hay.symm hx⟩
    refine ⟨⟨y,hy⟩,hay,?_⟩
    intro z hz
    have hxz := (G.mem_neighborFinset ..).mp (mem_sdiff.mp z.property).1
    exact Subtype.ext (unique_common G hf hx.ne hxz hz hxy hay)
  have hh := B.sum_degrees_eq_twice_card_edges
  simp only [one,sum_const,card_univ,nsmul_eq_mul,mul_one] at hh
  rw [← ht,← card_sdiff_of_subset sub]
  exact ⟨B.edgeFinset.card,by simpa [two_mul] using hh⟩

lemma local_triangle (hf : ¬ cycleGraph 4 ⊑ G) (h : G.IsRegularOfDegree d)
    (hp : 0<d) (hs : n < d^2) (v : Fin n) :
    ∃ u w, G.Adj v u ∧ G.Adj v w ∧ G.Adj u w := by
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
  exact ⟨u,w,(G.mem_neighborFinset ..).mp hvu,(G.mem_neighborFinset ..).mp hvw,
    ((G.mem_neighborFinset ..).mp (mem_of_mem_erase hw)).symm⟩

lemma unique_mate (hf : ¬ cycleGraph 4 ⊑ G) (h : G.IsRegularOfDegree d)
    (hd : 5 ≤ d) (hn : n=d*(d-1)+4) (hod : Odd d) :
    ∃ m : Fin n → Fin n, Function.Involutive m ∧
      ∀ x a, m x=a ↔ G.Adj x a ∧ ∀ y, G.Adj a y → ¬ G.Adj x y := by
  let L (x : Fin n) := (G.neighborFinset x).filter (fun a => ∀ y, G.Adj a y → ¬ G.Adj x y)
  have hL (x a) : a ∈ L x ↔ G.Adj x a ∧ ∀ y, G.Adj a y → ¬ G.Adj x y := by
    simp [L]
  have hs : n < d^2 := by
    have e : d*(d-1)+d=d^2 := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1≤d),sq]
    omega
  have one (x) : (L x).card=1 := by
    obtain ⟨u,w,xu,xw,uw⟩ := local_triangle hf h (by omega) hs x
    have hx := unmatched_edge_budget hf h xu xw uw L (fun a b hb => (hL a b).mp hb)
    obtain ⟨cx,ex⟩ := residual_parity hf h L hL x
    obtain ⟨cu,eu⟩ := residual_parity hf h L hL u
    rw [Nat.even_iff] at ex eu
    rw [Nat.odd_iff] at hod
    omega
  choose m hm using (fun x => card_eq_one.mp (one x))
  have he (x a) : m x=a ↔ G.Adj x a ∧ ∀ y, G.Adj a y → ¬ G.Adj x y := by
    rw [← hL,hm,mem_singleton,eq_comm]
  refine ⟨m,?_,he⟩
  intro x
  obtain ⟨hx,hno⟩ := (he x _).mp rfl
  exact (he _ _).mpr ⟨hx.symm,fun y hy hmy => hno y hmy hy⟩
end TriangleLinks

end

section
open Matrix
namespace TriangleLinks
variable {n d : ℕ}

lemma integralTrace (P : Matrix (Fin n) (Fin n) ℝ) (h : P*P=P) :
    ∃ k : ℕ, P.trace = k := by
  have hp : IsIdempotentElem P.toLin' := by
    change P.toLin'.comp P.toLin' = _
    rw [← Matrix.toLin'_mul, h]
  rw [← Matrix.trace_toLin'_eq, ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hp).trace]
  exact ⟨_,rfl⟩

/-- Separate the two possible eigenvalues by taking a second projection. -/
lemma square_on_proj (A P : Matrix (Fin n) (Fin n) ℝ) (hd : 0 < d)
    (hp : P*P=P) (ha : A*P=P*A) (hs : A*A*P=(d:ℝ) • P)
    (q : ℚ) (hq : (A*P).trace=(q:ℝ)) (hn : (A*P).trace ≠ 0) : IsSquare d := by
  let r : ℝ := √(d:ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hrs : r^2 = (d:ℝ) := Real.sq_sqrt (by positivity)
  let L := (1/2 : ℝ) • (P + r⁻¹ • (A*P))
  have hpa : P*(A*P)=A*P := by rw [← mul_assoc, ← ha, mul_assoc, hp]
  have hpp : (A*P)*P=A*P := by rw [mul_assoc, hp]
  have haa : (A*P)*(A*P)=(d:ℝ) • P := by rw [mul_assoc, hpa, ← mul_assoc, hs]
  have hl : L*L=L := by
    unfold L
    rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, mul_add,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      hp,hpa,hpp,haa, ← hrs, smul_smul r⁻¹ (r^2), smul_smul r⁻¹ (r⁻¹ * r^2),
      show r⁻¹ * (r⁻¹ * r^2) = 1 by field_simp]
    module
  obtain ⟨a,ha'⟩ := integralTrace L hl
  obtain ⟨b,hb⟩ := integralTrace P hp
  unfold L at ha'
  rw [trace_smul, trace_add, trace_smul, hb, smul_eq_mul, smul_eq_mul, hq] at ha'
  have ht : (q:ℝ) = (2*a - (b:ℝ))*r := by
    field_simp at ha'
    linarith
  have hk : (2*a - (b:ℝ)) ≠ 0 := by
    intro eq
    rw [eq, zero_mul] at ht
    exact hn (hq.trans ht)
  by_contra ns
  apply irrational_sqrt_natCast_iff.mpr ns
  refine ⟨q/(2*a-(b:ℚ)), ?_⟩
  push_cast
  exact (div_eq_iff hk).mpr (by rw [ht, mul_comm])

lemma gap_four (hd : 5 ≤ d) (h1 : IsSquare d) (h2 : IsSquare (d-4)) : False := by
  obtain ⟨a,ha⟩ := h1
  obtain ⟨b,hb⟩ := h2
  have hba : b+1 ≤ a := by
    by_contra! hf
    have hk := Nat.mul_self_le_mul_self (show a ≤ b by omega)
    omega
  have h2b : 2 ≤ b := by
    by_contra! hf
    have h3a : 3 ≤ a := by
      by_contra! he
      have := Nat.mul_self_le_mul_self (show a ≤ 2 by omega)
      omega
    have := Nat.mul_self_le_mul_self h3a
    have := Nat.mul_self_le_mul_self (show b ≤ 1 by omega)
    omega
  have := Nat.mul_self_le_mul_self hba
  nlinarith [show d-4+4=d by omega]
end TriangleLinks

namespace TriangleLinks
variable {n d : ℕ}
lemma blocks_impossible (hd : 5 ≤ d) (hn : 4*d < n)
    (A J K : Matrix (Fin n) (Fin n) ℝ)
    (ha : A*A=(d:ℝ) • (1:Matrix (Fin n) (Fin n) ℝ) + J - K)
    (hj : J*J=(n:ℝ) • J) (haj : A*J=(d:ℝ) • J)
    (hja : J*A=(d:ℝ) • J)
    (hk : K*K=(4:ℝ) • K) (hjk : J*K=(4:ℝ) • J) (hkj : K*J=(4:ℝ) • J)
    (hta : A.trace=0) (htj : J.trace=n) (htak : (A*K).trace=n) : False := by
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hak : A*K=K*A := by
    have he : K=(d:ℝ) • (1:Matrix (Fin n) (Fin n) ℝ) + J - A*A :=
      by rw [ha]; abel
    rw [he, mul_sub, sub_mul, mul_add,add_mul, haj,hja,Matrix.mul_smul,Matrix.smul_mul,
      mul_one, one_mul, mul_assoc]
  let E := (1/4:ℝ) • K
  let B := (n:ℝ)⁻¹ • J
  have he : E*E=E := by
    unfold E; rw [Matrix.smul_mul,Matrix.mul_smul,hk]; module
  have hb : B*B=B := by
    unfold B
    rw [Matrix.smul_mul,Matrix.mul_smul,hj,smul_smul (n:ℝ)⁻¹ (n:ℝ),
      inv_mul_cancel₀ hn'.ne',one_smul]
  have heb : E*B=B := by
    unfold E B; rw [Matrix.smul_mul,Matrix.mul_smul,hkj]; module
  have hbe : B*E=B := by
    unfold E B; rw [Matrix.smul_mul,Matrix.mul_smul,hjk]; module
  have hae : A*E=E*A := by unfold E; rw [Matrix.mul_smul,Matrix.smul_mul,hak]
  have hab : A*B=B*A := by unfold B; rw [Matrix.mul_smul,Matrix.smul_mul,haj,hja]
  have hKM : K=(4:ℝ) • E := by unfold E; module
  have hJM : J=(n:ℝ) • B := by unfold B; rw [smul_smul,mul_inv_cancel₀ hn'.ne',one_smul]
  have hte : (A*E).trace=(n:ℝ)/4 := by
    unfold E; rw [Matrix.mul_smul,trace_smul,htak,smul_eq_mul]; ring
  have htb : (A*B).trace=(d:ℝ) := by
    unfold B
    rw [Matrix.mul_smul,haj,trace_smul,trace_smul,htj,smul_eq_mul,smul_eq_mul]
    field_simp
  apply gap_four hd
  · have ht : (A*(1-E)).trace = -(n:ℝ)/4 := by
      rw [mul_sub, mul_one, trace_sub,hta,hte]; ring
    apply square_on_proj A (1-E) (by omega) _ _ _ (-(n:ℚ)/4)
    · push_cast; exact ht
    · rw [ht]; linarith
    · simp only [sub_mul,mul_sub,one_mul,mul_one,he]; abel
    · rw [mul_sub,sub_mul,mul_one,one_mul,hae]
    · rw [ha,hKM,hJM,mul_sub,mul_one,sub_mul,add_mul]
      simp only [Matrix.smul_mul, one_mul, he,hbe]
      module
  · have ht : (A*(E-B)).trace = (n:ℝ)/4-d := by
      rw [mul_sub,trace_sub,hte,htb]
    apply square_on_proj A (E-B) (by omega) _ _ _ ((n:ℚ)/4-d)
    · push_cast; exact ht
    · have hn4 : 4*(d:ℝ)<n := by exact_mod_cast hn
      rw [ht]; linarith
    · rw [sub_mul,mul_sub,mul_sub,he,hb,heb,hbe]; abel
    · rw [mul_sub,sub_mul,hae,hab]
    · rw [ha,hKM,hJM,Nat.cast_sub (show 4 ≤ d by omega), Nat.cast_ofNat,
        mul_sub,sub_mul,sub_mul,add_mul,add_mul]
      simp only [Matrix.smul_mul, one_mul, he,hbe,heb,hb]
      module
end TriangleLinks

end

section
open Matrix Finset
namespace TriangleLinks
variable {n d : ℕ}

lemma sum_tr (X Y : Matrix (Fin n) (Fin n) ℝ) :
    (Xᵀ * Y).trace = ∑ i, ∑ j, X i j * Y i j := by
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply]
  exact Finset.sum_comm

lemma ones_tr (X J : Matrix (Fin n) (Fin n) ℝ) (hj : ∀ i j, J i j=1) :
    (X * J).trace = ∑ i, ∑ j, X i j := by
  simp only [trace, diag_apply, Matrix.mul_apply, hj, mul_one]

lemma discrete_ineq (C R J : Matrix (Fin n) (Fin n) ℝ)
    (hj : ∀ i j, J i j = 1) (hc : ∀ i j, C i j = 0 ∨ C i j = 1)
    (hr : ∀ i j, ∃ k : ℕ, R i j = ↑k) :
    2 * ((Cᵀ * R).trace - (C * J).trace) ≤ (Rᵀ * R).trace - (R * J).trace := by
  rw [sum_tr, sum_tr, ones_tr _ _ hj, ones_tr _ _ hj]
  simp only [← sum_sub_distrib, Finset.mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  obtain ⟨k,h⟩ := hr i j
  rw [h]
  rcases hc i j with he|he <;> rw [he] <;>
    rcases k with _|_|k
  all_goals push_cast; nlinarith

lemma zero_of_trace_sum_sq (X : Matrix (Fin n) (Fin n) ℝ)
    (hh : (Xᵀ*X).trace ≤ 0) : X=0 := by
  rw [sum_tr] at hh
  ext i j
  have hi (a : Fin n) : 0 ≤ ∑ b, X a b * X a b :=
    sum_nonneg fun b _ => mul_self_nonneg _
  have he := (single_le_sum (f := fun b => X i b * X i b)
    (fun b _ => mul_self_nonneg _) (mem_univ j)).trans
      ((single_le_sum (f := fun a => ∑ b, X a b * X a b) (fun a _ => hi a) (mem_univ i)).trans hh)
  simpa using (mul_self_eq_zero.mp (le_antisymm he (mul_self_nonneg _)))

lemma zero_of_tr (X J : Matrix (Fin n) (Fin n) ℝ) (hj : ∀ i j, J i j=1)
    (hp : ∀ i j, 0 ≤ X i j) (hh : X*J=0) : X=0 := by
  ext i j
  have he := congrArg (fun Y : Matrix (Fin n) (Fin n) ℝ => Y i j) hh
  simp only [Matrix.mul_apply, hj, mul_one, Matrix.zero_apply] at he
  exact le_antisymm ((single_le_sum (f := X i) (fun b _ => hp i b) (mem_univ j)).trans he.le) (hp i j)

lemma symmetry_from_count (M A F J : Matrix (Fin n) (Fin n) ℝ) (hj : ∀ i j, J i j=1)
    (hm : Mᵀ=M) (hf : Fᵀ=F) (ha : Aᵀ=A)
    (hc : ∀ i j, (A*M-1) i j = 0 ∨ (A*M-1) i j = 1)
    (hr : ∀ i j, ∃ k : ℕ, (F*A) i j = ↑k)
    (hg : A*A=((d:ℝ)-1) • (1:Matrix (Fin n) (Fin n) ℝ) + J - (M+F))
    (haj : A*J=(d:ℝ) • J) (hja : J*A=(d:ℝ) • J)
    (hmj : M*J=J) (hfj : F*J=(2:ℝ) • J) (hmm : M*M=1)
    (htj : J.trace=n) (htm : M.trace=0) (htf : F.trace=0)
    (htmf : (M*F).trace=0) (htaf : (A*F).trace=0)
    (htff : (F*F).trace=2*(n:ℝ)) (htfff : 0 ≤ (F*F*F).trace)
    (htma : (M*A*(M*A)).trace=n) : M*F=F := by
  have h := discrete_ineq _ _ _ hj hc hr
  have had : A*(M+F)=(M+F)*A := by
    have e : M+F=((d:ℝ)-1) • (1:Matrix (Fin n) (Fin n) ℝ) + J - A*A :=
      by rw [hg]; abel
    rw [e,mul_sub,sub_mul,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,
      haj,hja,mul_one,one_mul,mul_assoc]
  have hfa : (F*A).trace=0 := (trace_mul_comm ..).trans htaf
  have hfm : (F*M).trace=0 := (trace_mul_comm ..).trans htmf
  have h1 : (M*F*M).trace=0 := by rw [trace_mul_comm,← mul_assoc M M,hmm,one_mul,htf]
  have h2 : (F*F*M).trace=(M*F*F).trace := by rw [trace_mul_comm, mul_assoc]
  have h3 : (M*A*(M*A)).trace + (M*A*(F*A)).trace =
      ((d:ℝ) + 2) * n - (M*F*F).trace := by
    rw [← trace_add, ← mul_add, ← add_mul, ← mul_assoc, mul_assoc M A, had,
      mul_assoc M, mul_assoc (M+F), hg, mul_sub, mul_add, Matrix.mul_smul, mul_one,
      mul_sub, mul_add, Matrix.mul_smul, ← mul_assoc M (M+F) (M+F)]
    simp only [mul_add, add_mul, hmm, one_mul, hmj, hfj, Matrix.mul_smul]
    simp only [trace_add, trace_sub, trace_smul, smul_eq_mul, htj, htf,htm,htmf,h1,
      trace_one, Fintype.card_fin]
    ring
  have h4 : ((F*A)ᵀ*(F*A)).trace =
      ((d:ℝ)+1)*2*n - (M*F*F).trace - (F*F*F).trace := by
    rw [transpose_mul, hf, ha, mul_assoc, trace_mul_comm, ← mul_assoc F, mul_assoc,
      hg, mul_sub, mul_add, Matrix.mul_smul, mul_one, mul_add, mul_assoc F F J, hfj,
      Matrix.mul_smul,hfj,trace_sub,trace_add,trace_add,trace_smul,trace_smul,trace_smul,
      htff, htj,h2]
    simp only [smul_eq_mul]; ring
  rw [h4,transpose_sub, transpose_mul, ha,hm,transpose_one,sub_mul,one_mul,trace_sub,hfa,
    sub_mul,one_mul,mul_assoc A M J,hmj,haj,trace_sub,trace_smul,htj,mul_assoc F A J,
    haj,Matrix.mul_smul,hfj,trace_smul,trace_smul,htj] at h
  simp only [smul_eq_mul] at h
  have hl : 2*(n:ℝ) ≤ (M*F*F).trace := by linarith
  have h5 : (F*(M*F)).trace=(M*F*F).trace := trace_mul_comm ..
  apply sub_eq_zero.mp
  apply zero_of_trace_sum_sq
  rw [transpose_sub,transpose_mul,hm,hf,sub_mul,mul_sub,mul_sub, mul_assoc F M,
    ← mul_assoc M M,hmm,one_mul,trace_sub,trace_sub,trace_sub,htff,h5,mul_assoc F M,
    h5]
  linarith
end TriangleLinks

end

section
open Matrix Finset
namespace TriangleLinks
variable {n d : ℕ}

lemma dot_disjoint (A F : Matrix (Fin n) (Fin n) ℝ)
    (hf : Fᵀ=F) (hn : ∀ i j, A i j = 0 ∨ F i j = 0) : (A*F).trace=0 := by
  rw [trace_mul_comm, ← hf, sum_tr]
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  rcases hn i j with h|h <;> simp [h]

lemma diag_trace (A : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (h : ∀ x, A x x = a) :
    A.trace = n*a := by simp [trace,h]

lemma rows_diag (F J : Matrix (Fin n) (Fin n) ℝ) (hj : ∀ i j, J i j=1)
    (hf : Fᵀ=F) (hb : ∀ i j, F i j=0 ∨ F i j=1)
    (hfj : F*J=(2:ℝ) • J) (x : Fin n) : (F*F) x x=2 := by
  have he : (F*F) x x=(F*J) x x := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply sum_congr rfl
    intro y _
    have e : F y x=F x y := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ => X x y) hf
    rw [hj,e]; rcases hb x y with h|h <;> simp [h]
  rw [he,hfj,Matrix.smul_apply,hj,smul_eq_mul,mul_one]

lemma squared_defect (F M J : Matrix (Fin n) (Fin n) ℝ) (hj : ∀ i j, J i j=1)
    (hmj : M*J=J) (hfj : F*J=(2:ℝ) • J)
    (hn : ∀ i j, 0 ≤ F i j)
    (hdiag : ∀ x, (F*F) x x=2)
    (m : Fin n → Fin n) (hne : ∀ i, m i ≠ i)
    (hM : ∀ i j, M i j = if m i=j then 1 else 0)
    (hpp : M*F=F) :
    F*F=(2:ℝ) • (1 + M) := by
  apply sub_eq_zero.mp
  apply zero_of_tr _ J hj
  · intro i j
    rw [Matrix.sub_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.one_apply,
      hM,smul_eq_mul]
    by_cases he : i=j
    · subst j
      simp [hdiag,hne]
    by_cases hu : m i=j
    · subst j
      have hv : (M*(F*F)) i (m i)=2 := by
        rw [Matrix.mul_apply]
        simp [hM, hdiag]
      rw [← mul_assoc, hpp] at hv
      simp [he,hv]
    simp only [if_neg he,if_neg hu,add_zero,mul_zero,sub_zero,Matrix.mul_apply]
    exact sum_nonneg fun b _ => mul_nonneg (hn _ b) (hn b _)
  · rw [sub_mul,Matrix.smul_mul,add_mul,one_mul,hmj,mul_assoc,hfj,Matrix.mul_smul,hfj]
    module

lemma mate_mul (M : Matrix (Fin n) (Fin n) ℝ)
    (m : Fin n → Fin n) (hi : Function.Involutive m)
    (hm : ∀ x y, M x y = if m x=y then 1 else 0) :
    Mᵀ=M ∧ M*M=1 ∧
    ∀ T : Matrix (Fin n) (Fin n) ℝ, (∀ x y, (M*T) x y=T (m x) y) ∧
      (∀ x y, (T*M) x y=T x (m y)) := by
  have hs : Mᵀ=M := by
    ext x y
    rw [transpose_apply,hm,hm]
    have h : m y=x ↔ m x=y := ⟨fun he => by rw [← he,hi],fun he => by rw [← he,hi]⟩
    simp [h]
  have left (T : Matrix (Fin n) (Fin n) ℝ) (x y) : (M*T) x y=T (m x) y := by simp [Matrix.mul_apply,hm]
  refine ⟨hs, ?_, fun T => ⟨?_,?_⟩⟩
  · ext x y
    rw [left,hm,hi,Matrix.one_apply]
  · intro x y
    simp [Matrix.mul_apply,hm]
  · intro x y
    have ee (a) : M a y=M y a := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ => X y a) hs
    simp only [Matrix.mul_apply, ee,hm]
    simp
end TriangleLinks

namespace TriangleLinks
variable {n d : ℕ}

lemma impossible_mate (hd : 5 ≤ d) (hn : n=d*(d-1)+4)
    (A F : Matrix (Fin n) (Fin n) ℝ)
    (ha : Aᵀ=A) (hf : Fᵀ=F)
    (ab : ∀ i j, A i j=0 ∨ A i j=1) (fb : ∀ i j, F i j=0 ∨ F i j=1)
    (ad : ∀ i, A i i=0) (fd : ∀ i, F i i=0)
    (af : ∀ i j, A i j=0 ∨ F i j=0)
    (m : Fin n → Fin n) (hi : Function.Involutive m) (hne : ∀ i, m i ≠ i)
    (ham : ∀ i, A i (m i)=1)
    (h4 : ∀ i j, i ≠ j → A (m i) j = 0 ∨ A (m j) i = 0)
    (J M : Matrix (Fin n) (Fin n) ℝ)
    (hj : ∀ i j, J i j=1) (hM : ∀ i j, M i j = if m i=j then 1 else 0)
    (hag : A*J=(d:ℝ) • J)
    (hg : A*A=((d:ℝ)-1) • (1:Matrix (Fin n) (Fin n) ℝ) + J - (M+F)) :
    False := by
  have htj : J.trace=(n:ℝ) := by simp [trace,hj]
  have hja : J*A=(d:ℝ) • J := by
    have ht : Jᵀ=J := by ext; simp [hj]
    simpa only [transpose_mul,ha,ht, transpose_smul] using congrArg Matrix.transpose hag
  obtain ⟨hm,hmm,leftRight⟩ := mate_mul M m hi hM
  have hmj : M*J=J := by ext; rw [(leftRight J).1,hj,hj]
  have hfj : F*J=(2:ℝ) • J := by
    have eq : (n:ℝ)=(d:ℝ)*((d:ℝ)-1)+4 := by
      rw [hn,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 1≤d)]
      norm_num
    have hjj : J*J=(n:ℝ) • J := by ext; simp [Matrix.mul_apply,hj]
    have e : (A*A)*J=(d:ℝ) • ((d:ℝ) • J) := by rw [mul_assoc,hag,Matrix.mul_smul,hag]
    rw [hg,sub_mul,add_mul,add_mul,Matrix.smul_mul,one_mul,hmj,hjj,eq] at e
    have e' : J+F*J=(((d:ℝ)-1) • J + ((d:ℝ)*((d:ℝ)-1)+4) • J) - (d:ℝ) • ((d:ℝ) • J) :=
      by rw [← e]; abel
    rw [← add_left_cancel_iff (a := J),e']; module
  have hnF (i j) : 0 ≤ F i j := by rcases fb i j with h|h <;> simp [h]
  have hdiag := rows_diag F J hj hf fb hfj
  have htf3 : 0 ≤ (F*F*F).trace := by
    apply sum_nonneg
    intro x _
    rw [diag_apply,Matrix.mul_apply]
    apply sum_nonneg
    intro y _
    rw [Matrix.mul_apply]
    exact mul_nonneg (sum_nonneg fun b _ => mul_nonneg (hnF _ b) (hnF b _)) (hnF _ _)
  have hmf : (M*F).trace=0 := by
    apply dot_disjoint _ _ hf
    intro x y
    by_cases he : m x=y
    · subst y; exact Or.inr ((af x (m x)).resolve_left (by rw [ham]; norm_num))
    · exact Or.inl (by simp [hM,he])
  have htm : M.trace=0 := by simp [trace,hM,hne]
  have htf : F.trace=0 := by simp [trace,fd]
  have htff : (F*F).trace=2*(n:ℝ) := (diag_trace _ _ hdiag).trans (mul_comm ..)
  have htma : (M*A*(M*A)).trace=(n:ℝ) := by
    have e (x : Fin n) : (M*A*(M*A)) x x=1 := by
      rw [Matrix.mul_apply, sum_eq_single x]
      · rw [(leftRight A).1,← ha,transpose_apply,ham,one_mul]
      · intro y _ ne
        rw [(leftRight A).1,(leftRight A).1]
        rcases h4 x y ne.symm with h|h <;> simp [h]
      · simp
    rw [diag_trace _ _ e,mul_one]
  have hc (i j) : (A*M-1) i j=0 ∨ (A*M-1) i j=1 := by
    rw [Matrix.sub_apply,(leftRight A).2, Matrix.one_apply]
    by_cases he : i=j
    · subst j; simp [ham]
    · simpa [he] using ab i (m j)
  have hr (i j) : ∃ k : ℕ, (F*A) i j = ↑k := by
    have h (x : Fin n) : ∃ a : ℕ, F i x * A x j=↑a := by
      rcases fb i x with f|f <;> rcases ab x j with a|a <;> simp [f,a]
      · exact ⟨0,by norm_num⟩
      · exact ⟨0,by norm_num⟩
      · exact ⟨0,by norm_num⟩
      · exact ⟨1,by norm_num⟩
    choose g he using h
    exact ⟨∑ x, g x, by simp [Matrix.mul_apply,he]⟩
  have hpp := symmetry_from_count M A F J hj hm hf ha hc hr hg hag hja hmj hfj hmm
    htj htm htf hmf (dot_disjoint A F hf af) htff htf3 htma
  have hff := squared_defect F M J hj hmj hfj hnF hdiag m hne hM hpp
  have hp' : F*M=F := by simpa only [transpose_mul,hm,hf] using congrArg Matrix.transpose hpp
  have htam : (A*M).trace=(n:ℝ) := by simp [trace,(leftRight A).2,ham]
  have hn4 : 4*d<n := by
    have := Nat.mul_le_mul_left d (show 4 ≤ d-1 by omega)
    omega
  apply blocks_impossible hd hn4 A J (1+M+F)
  · rw [hg]; module
  · ext; simp [Matrix.mul_apply,hj]
  · exact hag
  · exact hja
  · simp only [add_mul,mul_add,one_mul,mul_one,hmm,hpp,hp',hff]; module
  · have hh : (1+M+F)*J=(4:ℝ) • J := by rw [add_mul,add_mul,one_mul,hmj,hfj]; module
    have ht : Jᵀ=J := by ext; simp [hj]
    simpa only [transpose_mul, transpose_add,transpose_one,hm,hf,ht, transpose_smul]
      using congrArg Matrix.transpose hh
  · rw [add_mul,add_mul,one_mul,hmj,hfj]; module
  · simp [trace,ad]
  · exact htj
  · have haa : A.trace=0 := by simp [trace,ad]
    rw [mul_add,mul_add,mul_one,trace_add,trace_add,haa,htam,dot_disjoint A F hf af];ring
end TriangleLinks

end

section
open SimpleGraph Filter Finset Matrix
open scoped Classical
namespace TriangleLinks
variable {n d : ℕ} {G : SimpleGraph (Fin n)}

lemma common_entry (hf : ¬ cycleGraph 4 ⊑ G) {x y : Fin n} (he : x ≠ y) :
    (G.adjMatrix ℝ * G.adjMatrix ℝ) x y =
      if ∀ z, G.Adj y z → ¬ G.Adj x z then 0 else 1 := by
  rw [Matrix.mul_apply]
  split_ifs with hn
  · apply sum_eq_zero
    intro i _
    rw [adjMatrix_apply,adjMatrix_apply]
    split_ifs with h g
    · exact (hn i g.symm h).elim
    all_goals simp
  · push Not at hn
    obtain ⟨z,gyz,gxz⟩ := hn
    rw [sum_eq_single z]
    · simp [adjMatrix_apply,gyz.symm,gxz]
    · intro i _ hi
      rw [adjMatrix_apply,adjMatrix_apply]
      split_ifs with h g
      · exact (hi (unique_common G hf he h g.symm gxz gyz)).elim
      all_goals simp
    · simp

lemma blocked_odd_three (hf : ¬ cycleGraph 4 ⊑ G) (h : G.IsRegularOfDegree d)
    (hd : 5 ≤ d) (hn : n=d*(d-1)+4) (hod : Odd d) : False := by
  obtain ⟨m,hi,hu⟩ := unique_mate hf h hd hn hod
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => 1
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if m i=j then 1 else 0
  let F : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    if i ≠ j ∧ ¬ G.Adj i j ∧ ∀ z, G.Adj j z → ¬ G.Adj i z then 1 else 0
  have hc (i j : Fin n) : F i j =
      if i ≠ j ∧ ¬ G.Adj i j ∧ ∀ z, G.Adj j z → ¬ G.Adj i z then 1 else 0 := rfl
  have he (i : Fin n) := ((hu i (m i)).mp rfl).1
  have hh (i j) : M i j = if m i=j then 1 else 0 := rfl
  refine impossible_mate hd hn (G.adjMatrix ℝ) F ?_ ?_ ?_ ?_ ?_ ?_ ?_ m hi ?_ ?_ ?_ J M ?_ hh ?_ ?_
  · ext i j
    rw [transpose_apply,adjMatrix_apply,adjMatrix_apply,adj_comm]
  · ext i j
    have he' : (∀ z, G.Adj j z → ¬ G.Adj i z) ↔ (∀ z, G.Adj i z → ¬ G.Adj j z) :=
      ⟨fun a z b c => a z c b,fun a z b c => a z c b⟩
    rw [transpose_apply,hc,hc]
    simp only [he',ne_comm (a:=i),adj_comm (v:=i)]
  · intro i j; rw [adjMatrix_apply]; split <;> simp
  · intro i j; rw [hc]; split <;> simp
  · intro i; simp [adjMatrix_apply]
  · intro i; simp [hc]
  · intro i j
    by_cases a : G.Adj i j <;> simp [adjMatrix_apply,hc,a]
  · exact fun i => (he i).ne.symm
  · intro i; simp [adjMatrix_apply, he]
  · intro i j hij
    simp only [adjMatrix_apply,ite_eq_right_iff,one_ne_zero,imp_false]
    by_contra! e
    exact hij (hi.injective (unique_common G hf hij (he i) e.1.symm e.2.symm (he j)))
  · intro i j; rfl
  · ext i j
    change (G.adjMatrix ℝ *ᵥ Function.const (Fin n) 1) i = (d:ℝ)*1
    rw [adjMatrix_mulVec_const_apply,h i]
  · ext i j
    rw [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,
      Matrix.add_apply,hh,hc]
    change _ = _ + (1:ℝ) - _
    by_cases hij : i=j
    · subst j
      rw [adjMatrix_mul_self_apply_self,h i]
      simp [(he i).ne.symm]
    rw [common_entry hf hij, if_neg hij]
    simp only [hu]
    by_cases e : ∀ z, G.Adj j z → ¬ G.Adj i z
    · by_cases a : G.Adj i j <;> simp [if_pos e,hij,a]
    · simp [e]

theorem odd_three (hd : 5 ≤ d) (hod : Odd d) (hn : n=d*(d-1)+4)
    (hmin : d ≤ G.minDegree) : cycleGraph 4 ⊑ G := by
  by_contra hf
  have hs : n<d^2 := by
    have e : d*(d-1)+d=d^2 := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1≤d),sq]
    omega
  exact blocked_odd_three hf (regular_below G hf hmin (Or.inl hs)) hd hn hod
end TriangleLinks

end

/- Integer matrices and the energy gap. -/

section
open Matrix Finset
namespace IntegralSquare
variable {n d : ℕ}

lemma energy_sum (X : Matrix (Fin n) (Fin n) ℤ) (hs : Xᵀ=X) :
    (∑ i, ∑ j, (X*X) i j) = ∑ i, (∑ j, X i j)^2 := by
  have sym (i j) : X i j=X j i := congrArg (fun A : Matrix (Fin n) (Fin n) ℤ => A j i) hs
  simp only [Matrix.mul_apply]
  calc
    _ = ∑ i, ∑ k, ∑ j, X i k * X k j := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ k, ∑ i, ∑ j, X i k * X k j := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro k _
      rw [sq, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum,sym i k]

lemma sum_even (X : Matrix (Fin n) (Fin n) ℤ) (hs : Xᵀ=X) (ht : X.trace=0) :
    Even (∑ i, (∑ j, X i j)^2) := by
  let T (i j : Fin n) := if i<j then X i j else 0
  have he (i j) : X i j= T i j + T j i + if i=j then X i i else 0 := by
    rcases lt_trichotomy i j with e|e|e
    · simp [T,e,e.ne,not_lt.mpr e.le]
    · subst i; simp [T]
    · have sym : X i j=X j i := congrArg (fun A : Matrix (Fin n) (Fin n) ℤ => A j i) hs
      simp [T,e,e.ne.symm,not_lt.mpr e.le,sym]
  have ev : Even (∑ i, ∑ j, X i j) := by
    have hsum : (∑ i, ∑ j, X i j) =
        (∑ i, ∑ j, T i j) + (∑ i, ∑ j, T j i) + (∑ i, X i i) := by
      calc
        _ = ∑ i, ∑ j, (T i j + T j i + if i=j then X i i else 0) :=
          sum_congr rfl fun i _ => sum_congr rfl fun j _ => he i j
        _ = _ := by simp [sum_add_distrib]
    rw [hsum,show (∑ i, X i i)=0 from ht,add_zero, sum_comm (f := fun i j => T j i)]
    exact ⟨_,rfl⟩
  have hf : Even (∑ i, ((∑ j, X i j)^2 - ∑ j, X i j)) := by
    apply Finset.even_sum
    intro i _
    let a := ∑ j, X i j
    change Even (a^2-a)
    rw [show a^2-a=a*(a-1) by ring,Int.even_mul,Int.even_iff,Int.even_iff]
    omega
  rw [sum_sub_distrib] at hf
  simpa using hf.add ev

lemma row_abs_bound (X : Matrix (Fin n) (Fin n) ℤ) (hs : Xᵀ=X)
    (hg : ∀ i j, (X*X) i j ≤ if i=j then (d:ℤ) else 1)
    (i) : |∑ j, X i j| ≤ (d:ℤ) := by
  have h := hg i i
  rw [if_pos rfl,Matrix.mul_apply] at h
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ h)
  apply sum_le_sum
  intro j _
  have sym : X j i=X i j := congrArg (fun A : Matrix (Fin n) (Fin n) ℤ => A i j) hs
  rw [sym]
  rcases le_or_gt 0 (X i j) with hy|hy
  · rw [abs_of_nonneg hy]
    rcases hy.eq_or_lt with hz|hz
    · simp [← hz]
    nlinarith [show 1≤X i j by omega]
  · rw [abs_of_neg hy]
    nlinarith [show X i j ≤ -1 by omega]

lemma full_rows (hd : 5 ≤ d) (hp : Even (n*d))
    (X : Matrix (Fin n) (Fin n) ℤ) (hs : Xᵀ=X) (ht : X.trace=0)
    (hg : ∀ i j, (X*X) i j ≤ if i=j then (d:ℤ) else 1)
    (hE : (n:ℤ)*d^2-(4*d-4) < ∑ i, ∑ j, (X*X) i j) :
    ∀ i, |∑ j, X i j| = (d:ℤ) := by
  let a (i : Fin n) := |∑ j, X i j|
  let g (i : Fin n) := (d:ℤ)^2-(a i)^2
  have hn (i) : 0 ≤ a i := abs_nonneg _
  have hu (i) : a i ≤ (d:ℤ) := row_abs_bound X hs hg i
  have hh (i) : 0 ≤ g i := sub_nonneg.mpr (sq_le_sq₀ (hn i) (by positivity) |>.mpr (hu i))
  have ht' : (∑ i, g i) = (n:ℤ)*d^2 - ∑ i, (∑ j, X i j)^2 := by
    simp [g,a,sum_sub_distrib,sq_abs]
  have hgap : (∑ i, g i)<4*(d:ℤ)-4 := by
    rw [energy_sum X hs] at hE
    rw [ht']; linarith
  have hev : Even (∑ i, g i) := by
    rw [ht',sq, ← mul_assoc]
    have hk : Even ((n:ℤ)*d) := by exact_mod_cast hp
    exact (hk.mul_right _).sub (sum_even X hs ht)
  have small (i) (hi : a i ≠ (d:ℤ)) : g i = 2*(d:ℤ)-1 := by
    have hl := (single_le_sum (s:=univ) (f:=g) (fun x _ => hh x) (mem_univ i)).trans_lt hgap
    have hu' := hu i
    have he : a i=(d:ℤ)-1 := by
      by_contra ne
      have le : a i ≤ (d:ℤ)-2 := by omega
      unfold g at hl
      nlinarith [sq_le_sq₀ (hn i) (by omega : (0:ℤ)≤d-2) |>.mpr le]
    unfold g; rw [he]; ring
  intro i
  change a i = (d:ℤ)
  by_contra hbad
  have bad := small i hbad
  have rest (j : Fin n) (_ : j∈univ) (hji : j≠i) : g j=0 := by
    by_cases hj : a j=(d:ℤ)
    · simp [g,hj]
    have both := sum_le_sum_of_subset_of_nonneg (s:={j,i}) (t:=univ)
      (subset_univ _) (f:=g) (fun k _ _ => hh k)
    rw [sum_pair hji,small j hj,bad] at both
    omega
  rw [sum_eq_single i rest (by simp),bad,Int.even_iff] at hev
  omega
end IntegralSquare

end

section
open Matrix Finset
namespace IntegralSquare
variable {n d : ℕ}

lemma sign_row (X : Matrix (Fin n) (Fin n) ℤ) (hs : Xᵀ=X)
    (hg : ∀ i j, (X*X) i j ≤ if i=j then (d:ℤ) else 1)
    (hu : ∀ i, |∑ j, X i j| = (d:ℤ)) (i : Fin n) :
    ((∑ j, X i j)=(d:ℤ) ∧ ∀ j, X i j=0 ∨ X i j=1) ∨
    ((∑ j, X i j)= -(d:ℤ) ∧ ∀ j, X i j=0 ∨ X i j= -1) := by
  have g : (∑ j, X i j*X i j) ≤ (d:ℤ) := by
    have h := hg i i
    rw [if_pos rfl,Matrix.mul_apply] at h
    have hsi (j) : X j i=X i j := congrArg (fun A : Matrix (Fin n) (Fin n) ℤ => A i j) hs
    simp only [hsi] at h
    exact h
  have hsq (a : ℤ) : a≤a*a := by
    rcases le_or_gt a 0 with h|h
    · exact h.trans (mul_self_nonneg _)
    nlinarith [show 1≤a by omega]
  have hrow (a : Fin n → ℤ) (h : (∑ j, a j)=(d:ℤ))
      (h' : (∑ j, a j*a j)≤(d:ℤ)) (j) : a j=0 ∨ a j=1 := by
    have t : a j*a j-a j ≤ ∑ k, (a k*a k-a k) :=
      single_le_sum (f:=fun k => a k*a k-a k) (fun k _ => sub_nonneg.mpr (hsq _)) (mem_univ j)
    rw [sum_sub_distrib,h] at t
    have he : a j * (a j-1) =0 := by nlinarith [hsq (a j)]
    rcases mul_eq_zero.mp he with e|e
    · exact Or.inl e
    · exact Or.inr (by omega)
  have h := hu i
  rcases le_or_gt 0 (∑ j, X i j) with he|he
  · rw [abs_of_nonneg he] at h
    exact Or.inl ⟨h,hrow _ h g⟩
  rw [abs_of_neg he] at h
  refine Or.inr ⟨by omega,fun j => ?_⟩
  have t := hrow (fun k => -X i k) (by rw [sum_neg_distrib];exact h) (by simpa using g) j
  omega

lemma uniform_row (hd : 5 ≤ d) (hn : n ≤ d^2)
    (X : Matrix (Fin n) (Fin n) ℤ) (hs : Xᵀ=X)
    (hg : ∀ i j, (X*X) i j ≤ if i=j then (d:ℤ) else 1)
    (hu : ∀ i, |∑ j, X i j| = (d:ℤ)) :
    ∀ i j, (∑ k, X i k) = (∑ k, X j k) := by
  let f (i) := ∑ k, X i k
  have ht (i j) (h : X i j ≠ 0) : f i=f j := by
    have sym : X j i=X i j := congrArg (fun A : Matrix (Fin n) (Fin n) ℤ => A i j) hs
    rcases sign_row X hs hg hu i with ⟨hi,hp⟩|⟨hi,hp⟩ <;>
      rcases sign_row X hs hg hu j with ⟨hj,hq⟩|⟨hj,hq⟩ <;>
      have := (hp j).resolve_left h <;> have := hq i <;> unfold f <;> omega
  have hh (i j) (h : (X*X) i j ≠ 0) : f i=f j := by
    by_contra he
    apply h
    rw [Matrix.mul_apply]
    refine sum_eq_zero fun k _ => ?_
    by_cases a : X i k=0
    · rw [a,zero_mul]
    by_cases b : X k j=0
    · rw [b,mul_zero]
    exact (he ((ht i k a).trans (ht k j b))).elim
  have total (i) : (∑ j, (X*X) i j)=(d:ℤ)^2 := by
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    have eq : (d:ℤ)^2=f i*f i := by rw [← sq,← hu i,sq_abs]
    rw [eq,show f i*f i=(∑ k, X i k)*f i from rfl,sum_mul]
    apply sum_congr rfl
    intro k _
    rw [← mul_sum]
    by_cases b : X i k=0
    · simp [b]
    rw [ht i k b]
  intro i j
  change f i=f j
  by_contra he
  have hbound (k) : (X*X) i k + (X*X) j k ≤
      1 + (if k=i then (d:ℤ)-1 else 0) + (if k=j then (d:ℤ)-1 else 0) := by
    have z : (X*X) i k=0 ∨ (X*X) j k=0 := by
      by_contra! h
      exact he ((hh i k h.1).trans (hh j k h.2).symm)
    have a := hg i k
    have b := hg j k
    split_ifs at a b ⊢ <;> omega
  have e := sum_le_sum (s:=univ) (fun k _ => hbound k)
  simp only [sum_add_distrib, total, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one,sum_ite_eq',mem_univ,if_true] at e
  have nn : (n:ℤ)≤ (d:ℤ)^2 := by exact_mod_cast hn
  nlinarith
end IntegralSquare

end

section
open Matrix Finset SimpleGraph
open scoped Classical
namespace IntegralSquare
variable {n d : ℕ}

lemma normalize_sign (hd : 5 ≤ d) (hn : n≤d^2) (hp : Even (n*d))
    (X : Matrix (Fin n) (Fin n) ℤ) (hs : Xᵀ=X) (ht : X.trace=0)
    (hg : ∀ i j, (X*X) i j ≤ if i=j then (d:ℤ) else 1)
    (hE : (n:ℤ)*d^2-(4*d-4) < ∑ i, ∑ j, (X*X) i j) :
    ∃ Y : Matrix (Fin n) (Fin n) ℤ, Yᵀ=Y ∧ Y.trace=0 ∧
      (∀ i j, (Y*Y) i j ≤ if i=j then (d:ℤ) else 1) ∧
      (∀ i, (∑ j, Y i j)=(d:ℤ)) ∧ (∀ i j, Y i j=0 ∨ Y i j=1) := by
  have h := full_rows hd hp X hs ht hg hE
  have hu := uniform_row hd hn X hs hg h
  by_cases e : ∀ i, (∑ j, X i j)=(d:ℤ)
  · refine ⟨X, hs, ht,hg,e,?_⟩
    intro i
    rcases sign_row X hs hg h i with hp|hp
    · exact hp.2
    have := e i
    have := hp.1
    omega
  push Not at e
  obtain ⟨x,hx⟩ := e
  have hy (i) := (sign_row X hs hg h i).resolve_left (fun he => hx ((hu x i).trans he.1))
  refine ⟨-X, by rw [transpose_neg,hs], by simp [ht],by simpa using hg,?_,?_⟩
  · intro i
    simp only [Matrix.neg_apply,sum_neg_distrib,(hy i).1,neg_neg]
  · intro i j; rw [Matrix.neg_apply];rcases (hy i).2 j with e|e <;> simp [e]

lemma recover (hd : 5 ≤ d) (hn : n≤d^2) (hp : Even (n*d))
    (X : Matrix (Fin n) (Fin n) ℤ) (hs : Xᵀ=X) (ht : X.trace=0)
    (hg : ∀ i j, (X*X) i j ≤ if i=j then (d:ℤ) else 1)
    (hE : (n:ℤ)*d^2-(4*d-4) < ∑ i, ∑ j, (X*X) i j) :
    ∃ G : SimpleGraph (Fin n), ¬cycleGraph 4 ⊑ G ∧ G.IsRegularOfDegree d := by
  obtain ⟨Y,hY,hty,hgy,hr,hb⟩ := normalize_sign hd hn hp X hs ht hg hE
  have hnY (i j) : 0 ≤ Y i j := by rcases hb i j with e|e <;> omega
  have sym (i j) : Y i j=Y j i := congrArg (fun A : Matrix (Fin n) (Fin n) ℤ => A j i) hY
  have zero (i) : Y i i=0 := by
    exact le_antisymm ((single_le_sum (f:=fun k => Y k k) (fun k _ => hnY _ _)
      (mem_univ i)).trans hty.le) (hnY _ _)
  let G : SimpleGraph (Fin n) := {
    Adj := fun i j => Y i j=1
    symm := ⟨fun {i j} h => by rw [sym]; exact h⟩
    loopless := ⟨fun i => by rw [zero]; norm_num⟩ }
  refine ⟨G,avoid_of_common G ?_,?_⟩
  · intro i j a b hij ia ja ib jb
    by_contra hab
    have high := sum_le_sum_of_subset_of_nonneg (s:={a,b}) (t:=univ)
      (subset_univ _) (f:=fun k => Y i k*Y k j)
      (fun k _ _ => mul_nonneg (hnY _ _) (hnY _ _))
    have low := hgy i j
    rw [if_neg hij,Matrix.mul_apply] at low
    change Y i a=1 at ia
    change Y j a=1 at ja
    change Y i b=1 at ib
    change Y j b=1 at jb
    rw [sum_pair hab, sym a j,sym b j,ia,ja,ib,jb] at high
    omega
  · have he : G.adjMatrix ℤ=Y := by
      ext i j
      rw [adjMatrix_apply]
      split_ifs with h
      · exact (show Y i j=1 from h).symm
      · exact ((hb i j).resolve_right h).symm
    intro i
    have e := G.adjMatrix_mul_self_apply_self (α:=ℤ) i
    rw [he,Matrix.mul_apply] at e
    have ht : (∑ k,Y i k*Y k i) = (∑ k, Y i k) := by
      apply sum_congr rfl
      intro k _
      rw [sym k i];rcases hb i k with h|h <;> simp [h]
    rw [ht,hr] at e
    exact_mod_cast e.symm

lemma realize {G : SimpleGraph (Fin n)} (hd : 5≤d)
    (hf : ¬cycleGraph 4 ⊑ G) (hr : G.IsRegularOfDegree d) :
    ∃ X : Matrix (Fin n) (Fin n) ℤ, Xᵀ=X ∧ X.trace=0 ∧
      (∀ i j, (X*X) i j ≤ if i=j then (d:ℤ) else 1) ∧
      (n:ℤ)*d^2-(4*d-4) < ∑ i, ∑ j, (X*X) i j := by
  let X := G.adjMatrix ℤ
  have hs : Xᵀ=X := by
    ext i j;unfold X;rw [transpose_apply,adjMatrix_apply,adjMatrix_apply,adj_comm]
  have ht : X.trace=0 := by simp [X,trace,adjMatrix_apply]
  refine ⟨X,hs,ht,?_,?_⟩
  · intro i j
    by_cases e : i=j
    · subst j; rw [if_pos rfl]; unfold X
      rw [adjMatrix_mul_self_apply_self,hr i]
    rw [if_neg e,Matrix.mul_apply]
    by_cases h : ∃ z, G.Adj i z ∧ G.Adj j z
    · obtain ⟨z,hi,hj⟩ := h
      rw [sum_eq_single z]
      · simp [X,adjMatrix_apply,hi,hj.symm]
      · intro a _ ha
        simp only [X,adjMatrix_apply]
        split_ifs with g k
        · exact (ha (unique_common G hf e g k.symm hi hj)).elim
        all_goals simp
      · simp
    have he : ∑ k, X i k*X k j=0 := by
      refine sum_eq_zero fun k _ => ?_
      simp only [X,adjMatrix_apply]
      split_ifs with a b
      · exact (h ⟨k,a,b.symm⟩).elim
      all_goals simp
    rw [he];norm_num
  · have rows (i) : (∑ j, X i j)=(d:ℤ) := by
      have hh := G.adjMatrix_mulVec_const_apply (a:=(1:ℤ)) (v:=i)
      simpa only [mulVec,dotProduct,Function.const_apply,mul_one,hr i] using hh
    rw [energy_sum X hs]
    simp only [rows,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    omega
end IntegralSquare

end

section
open Matrix Finset SimpleGraph
open scoped Classical
namespace IntegralSquare
variable {n d : ℕ}

lemma rounded (X : Matrix (Fin n) (Fin n) ℤ) (hs : Xᵀ=X)
    (hb : ∀ i, (d:ℤ) ≤ (X*X) i i)
    (he : (∑ i, ((X*X) i i)^2)-(2*(d:ℤ)-1) < ∑ i, ∑ j, (X*X) i j) :
    ∀ i, (∀ j, X i j=0 ∨ X i j=1) ∨ (∀ j, X i j=0 ∨ X i j= -1) := by
  let q (i) := (X*X) i i
  let r (i) := ∑ j, X i j
  have val (i) : q i=∑ j, X i j*X i j := by
    have hsi (j) : X j i=X i j := congrArg (fun A : Matrix (Fin n) (Fin n) ℤ => A i j) hs
    simp only [q,Matrix.mul_apply,hsi]
  have sqb (x : ℤ) : x ≤ x*x := by
    by_cases hx : x≤0
    · exact hx.trans (mul_self_nonneg _)
    nlinarith [show 1≤x by omega]
  have hh (i) : |r i| ≤ q i := by
    rw [val]
    exact abs_le.mpr ⟨neg_le.mpr (by
      unfold r; rw [← sum_neg_distrib]
      exact sum_le_sum fun k _ => by simpa using sqb (-X i k)),
      sum_le_sum (f:=fun j=>X i j) fun j _ => sqb _⟩
  have h0 (i) : 0 ≤ q i^2-r i^2 :=
    sub_nonneg.mpr (sq_le_sq.mpr ((hh i).trans (le_abs_self _)))
  intro i
  have hgap : q i^2-r i^2<2*(d:ℤ)-1 := by
    apply lt_of_le_of_lt (single_le_sum (s:=univ) (f:=fun j => q j^2-r j^2)
        (fun j _ => h0 j) (mem_univ i))
    rw [sum_sub_distrib]
    rw [energy_sum X hs] at he
    unfold q r
    linarith
  have ht : |r i|=q i := by
    by_contra hne
    have lo : |r i|+1 ≤ q i := by have := hh i;omega
    have hi : (d:ℤ) ≤ q i := hb i
    have hneg := mul_nonneg (sub_nonneg.mpr lo)
      (show (0:ℤ)≤q i-1+|r i| by have := abs_nonneg (r i);omega)
    nlinarith [sq_abs (r i)]
  have hrow (a : Fin n → ℤ) (h : ∑ j, a j = ∑ j, a j*a j) (j) : a j=0 ∨ a j=1 := by
    have t : a j*a j-a j ≤ ∑ k, (a k*a k-a k) :=
      single_le_sum (f:=fun k => a k*a k-a k) (fun k _ => sub_nonneg.mpr (sqb _)) (mem_univ j)
    rw [sum_sub_distrib,h] at t
    have he' : a j * (a j-1) =0 := by nlinarith [sqb (a j)]
    rcases mul_eq_zero.mp he' with e|e
    · exact Or.inl e
    · exact Or.inr (by omega)
  rcases le_or_gt 0 (r i) with hi|hi
  · rw [abs_of_nonneg hi] at ht
    exact Or.inl (hrow (X i) (ht.trans (val i)))
  rw [abs_of_neg hi] at ht
  refine Or.inr fun j => ?_
  have h := hrow (fun k => -X i k) (by simpa [r,val] using ht) j
  omega

lemma variable_recover (hn : 0<n) (X : Matrix (Fin n) (Fin n) ℤ)
    (hs : Xᵀ=X) (ht : ∀ i, X i i=0) (hg : ∀ i j, i≠j → (X*X) i j ≤ 1)
    (hb' : ∀ i, (d:ℤ) ≤ (X*X) i i)
    (he : (∑ i, ((X*X) i i)^2)-(2*(d:ℤ)-1) < ∑ i, ∑ j, (X*X) i j) :
    ∃ G : SimpleGraph (Fin n), ¬cycleGraph 4 ⊑ G ∧ d ≤ G.minDegree := by
  let Y : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => |X i j|
  have sy (i j) : X i j=X j i := congrArg (fun A : Matrix (Fin n) (Fin n) ℤ => A j i) hs
  have sym (i j) : Y i j=Y j i := congrArg abs (sy i j)
  have zero (i) : Y i i=0 := by simp [Y,ht]
  have hr := rounded X hs hb' he
  have hb (i j) : Y i j=0 ∨ Y i j=1 := by
    rcases hr i with h|h <;> rcases h j with e|e <;> simp [Y,e]
  have hnY (i j) : 0 ≤ Y i j := abs_nonneg _
  have hsq : Y*Y=X*X := by
    ext i j
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply sum_congr rfl
    intro k _
    rw [sym i k,sy i k]
    rcases hr k with e|e <;> rcases e i with a|a <;> rcases e j with b|b <;>
      simp [Y,a,b]
  let G : SimpleGraph (Fin n) := {
    Adj := fun i j => Y i j=1
    symm := ⟨fun {i j} h => by rw [sym]; exact h⟩
    loopless := ⟨fun i => by rw [zero]; norm_num⟩ }
  refine ⟨G,avoid_of_common G ?_,?_⟩
  · intro i j a b hij ia ja ib jb
    by_contra hab
    have high := sum_le_sum_of_subset_of_nonneg (s:={a,b}) (t:=univ)
      (subset_univ _) (f:=fun k => Y i k*Y k j)
      (fun k _ _ => mul_nonneg (hnY _ _) (hnY _ _))
    have low := hg i j hij
    rw [← hsq, Matrix.mul_apply] at low
    change Y i a=1 at ia
    change Y j a=1 at ja
    change Y i b=1 at ib
    change Y j b=1 at jb
    rw [sum_pair hab, sym a j,sym b j,ia,ja,ib,jb] at high
    omega
  · have he : G.adjMatrix ℤ=Y := by
      ext i j
      rw [adjMatrix_apply]
      split_ifs with h
      · exact (show Y i j=1 from h).symm
      · exact ((hb i j).resolve_right h).symm
    let _ : NeZero n := ⟨hn.ne'⟩
    apply G.le_minDegree_of_forall_le_degree
    intro i
    have e := G.adjMatrix_mul_self_apply_self (α:=ℤ) i
    rw [he,hsq] at e
    have hh := hb' i
    rw [e] at hh
    exact_mod_cast hh
end IntegralSquare

namespace IntegralSquare
variable {n d : ℕ}
lemma variable_realize {G : SimpleGraph (Fin n)} (hd : 5 ≤ d)
    (hf : ¬cycleGraph 4 ⊑ G) (hr : d ≤ G.minDegree) :
    ∃ X : Matrix (Fin n) (Fin n) ℤ, Xᵀ=X ∧ (∀ i, X i i=0) ∧
      (∀ i j, i≠j → (X*X) i j ≤ 1) ∧ (∀ i, (d:ℤ) ≤ (X*X) i i) ∧
      (∑ i, ((X*X) i i)^2)-(2*(d:ℤ)-1) < ∑ i, ∑ j, (X*X) i j := by
  let X := G.adjMatrix ℤ
  have hs : Xᵀ=X := by
    ext i j;unfold X;rw [transpose_apply,adjMatrix_apply,adjMatrix_apply,adj_comm]
  have ht : ∀ i, X i i=0 := by simp [X,adjMatrix_apply]
  refine ⟨X,hs,ht,?_,?_,?_⟩
  · intro i j e
    rw [Matrix.mul_apply]
    by_cases h : ∃ z, G.Adj i z ∧ G.Adj j z
    · obtain ⟨z,hi,hj⟩ := h
      rw [sum_eq_single z]
      · simp [X,adjMatrix_apply,hi,hj.symm]
      · intro a _ ha
        simp only [X,adjMatrix_apply]
        split_ifs with g k
        · exact (ha (unique_common G hf e g k.symm hi hj)).elim
        all_goals simp
      · simp
    have he : ∑ k, X i k*X k j=0 := by
      refine sum_eq_zero fun k _ => ?_
      simp only [X,adjMatrix_apply]
      split_ifs with a b
      · exact (h ⟨k,a,b.symm⟩).elim
      all_goals simp
    rw [he];norm_num
  · intro i;unfold X
    rw [adjMatrix_mul_self_apply_self]
    exact_mod_cast hr.trans (G.minDegree_le_degree i)
  · have rows (i) : (∑ j, X i j)= (X*X) i i := by
      have hh := G.adjMatrix_mulVec_const_apply (a:=(1:ℤ)) (v:=i)
      unfold X
      rw [adjMatrix_mul_self_apply_self]
      simpa only [mulVec,dotProduct,Function.const_apply,mul_one] using hh
    rw [energy_sum X hs]
    simp only [rows]
    omega
end IntegralSquare

end

open Matrix IntegralSquare TriangleLinks

lemma from_score {d n : ℕ} (hd : 5 ≤ d) (hn : n≤d^2) (hp : Even (n*d)) (hpos : 0<n)
    (ha : (∃ X : Matrix (Fin n) (Fin n) ℤ, Xᵀ=X ∧ X.trace=0 ∧
      (∀ a b, (X*X) a b ≤ if a=b then (d:ℤ) else 1) ∧
      (n:ℤ)*d^2-(4*d-4) < ∑ a, ∑ b, (X*X) a b)) : d < Erdos85.f n := by
  obtain ⟨X,hs,ht,hg,he⟩ := ha
  exact regular_gives hpos (recover hd hn hp X hs ht hg he)

lemma to_score {d n : ℕ} (hd : 5 ≤ d) (hn : n<d^2 ∨ n=d^2 ∧ Even d)
    (ha : d < Erdos85.f n) : (∃ X : Matrix (Fin n) (Fin n) ℤ, Xᵀ=X ∧ X.trace=0 ∧
      (∀ a b, (X*X) a b ≤ if a=b then (d:ℤ) else 1) ∧
      (n:ℤ)*d^2-(4*d-4) < ∑ a, ∑ b, (X*X) a b) := by
  obtain ⟨G,hG,hg⟩ := lt_threshold_iff.mp ha
  exact realize hd hG (regular_below G hG hg hn)

/-- The four integer conditions are necessary as well. -/
theorem necessary_bounds (h : ∀ᶠ n in atTop, Erdos85.f n ≤ Erdos85.f (n+1)) :
    H1 ∧ H2 ∧ H3 ∧ H4 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have step {d i : ℕ} (hd : N+5 ≤ d) (hi : d < Erdos85.f i) :
      d < Erdos85.f (i+1) := by
    have hpos := witness_positive (by omega) hi
    obtain ⟨G,_,hg⟩ := lt_threshold_iff.mp hi
    let _ : NeZero i := ⟨hpos.ne'⟩
    have he := G.minDegree_lt_card
    rw [Fintype.card_fin] at he
    exact hi.trans_le (hN _ (by omega))
  refine ⟨eventually_atTop.mpr ⟨N+5,?_⟩,eventually_atTop.mpr ⟨N+5,?_⟩,
          eventually_atTop.mpr ⟨N+5,?_⟩,eventually_atTop.mpr ⟨N+5,?_⟩⟩
  · intro d hd ho i hev hlo hu X hs ht hg
    by_contra! he
    have hreal : d < Erdos85.f i :=
      from_score (by omega) (by omega) (hev.mul_right _) (by omega) ⟨X,hs,ht,hg,he⟩
    exact (odd_drop ho (by omega) (by omega) hreal).2.not_gt (step hd hreal)
  · intro d hd he i hpos hs _ hx
    have hreal : d < Erdos85.f i :=
      from_score (by omega) hs.le (he.mul_left _) hpos hx
    apply to_score (by omega) _ (step hd hreal)
    by_cases e : i+1=d^2
    · exact Or.inr ⟨e,he⟩
    · exact Or.inl (by omega)
  · intro d hd he hpow
    apply to_score (by omega) (Or.inr ⟨rfl,he⟩)
    have hh := step hd (binary_input hpow (Nat.even_iff.mp he))
    have hl : 0<d := by omega
    rwa [Nat.sub_add_cancel (by positivity : 0<d^2)] at hh
  · intro d hd i _ hh _ _
    obtain ⟨G,hG,hg⟩ := lt_threshold_iff.mp (step hd (lt_threshold_iff.mpr hh))
    exact variable_realize (by omega) hG hg

lemma next_order (h₁ : H1) (h₂ : H2) (h₃ : H3) (h₄ : H4) :
    ∀ᶠ d : ℕ in atTop, ∀ i : ℕ, d < Erdos85.f i →
      (∀ m ≤ i+1+d+2, Erdos85.f m ≤ d+1) → d < Erdos85.f (i+1) := by
  unfold H1 at h₁
  unfold H2 at h₂
  unfold H3 at h₃
  unfold H4 at h₄
  filter_upwards [h₁,h₂,h₃,h₄,eventually_ge_atTop 5] with d ho he hq hv hd
  intro i hi hflat
  have hpos := witness_positive (by omega) hi
  by_cases hvar : d^2 < i+1 ∨ d^2=i+1 ∧ Odd d
  · by_contra! hm
    have forb (m : ℕ) (hl : m ≤ i+1+d+2) (G : SimpleGraph (Fin m))
        (hg : d+1 ≤ G.minDegree) : cycleGraph 4 ⊑ G := by
      by_contra hG
      exact (hflat m hl).not_gt (lt_threshold_iff.mpr ⟨G,hG,hg⟩)
    obtain ⟨X,hs,ht,hg,hb,hE⟩ := hv i hvar (lt_threshold_iff.mp hi)
      forb (field_gap (by omega) hm hflat)
    exact hm.not_gt (lt_threshold_iff.mpr (variable_recover (by omega) X hs ht hg hb hE))
  have hsq : i < d^2 := by omega
  rcases Nat.even_or_odd d with ev|od
  · apply from_score hd (by omega) (ev.mul_left _) (by omega)
    by_cases e : i+1=d^2 ∧ IsPrimePow d
    · rw [e.1]
      exact hq ev e.2
    exact he ev i hpos hsq (or_iff_not_imp_left.mpr fun hi hp => e ⟨by omega,hp⟩) (to_score hd (.inl hsq) hi)
  · obtain ⟨G,hG,hg⟩ := regular_witness hsq hi
    obtain ⟨hb,hev,_⟩ := odd_range G hG hg od hsq ⟨0,hpos⟩
    have hne : i≠d*(d-1)+4 := fun e => blocked_odd_three hG hg hd e od
    have hp : Even (d*(d-1)) := Nat.even_mul.mpr (.inr (by
      rw [Nat.even_iff];rw [Nat.odd_iff] at od;omega))
    have hlo : d*(d-1)+6 ≤ i := by
      rw [Nat.even_iff] at hp hev;omega
    have hu : i+3≤d^2 := by
      have ne : d^2≠i+1 := fun e => hvar (.inr ⟨e,od⟩)
      have hs := od.pow (n:=2)
      rw [Nat.odd_iff] at hs
      rw [Nat.even_iff] at hev
      omega
    obtain ⟨X,hs,ht,hgx,hE⟩ := realize hd hG hg
    exact ((ho od i hev hlo hu X hs ht hgx).not_gt hE).elim

lemma fill_bound (h₁ : H1) (h₂ : H2) (h₃ : H3) (h₄ : H4) :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, (∃ i < n, d < Erdos85.f i) →
      (∀ m ≤ n + d + 2, Erdos85.f m ≤ d + 1) → d < Erdos85.f n := by
  filter_upwards [next_order h₁ h₂ h₃ h₄] with d hh
  rintro n ⟨i,hin,hi⟩
  have hn : i≤n := hin.le
  clear hin
  induction n, hn using Nat.le_induction with
  | base => exact fun _ => hi
  | succ j hj ih =>
    intro hf
    exact hh j (ih (fun m hm => hf m (by omega))) hf
theorem main : H1 → H2 → H3 → H4 → type_of% @Erdos85.erdos_85 := by
  intro h₁ h₂ h₃ h₄
  obtain ⟨D, hD⟩ := eventually_atTop.mp (fill_bound h₁ h₂ h₃ h₄)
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

end OMA.R_Erdos85_erdos_85_R3
