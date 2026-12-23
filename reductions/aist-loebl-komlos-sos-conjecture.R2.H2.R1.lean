import OMAReductions.R_aist_loebl_komlos_sos_conjecture_R2
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.Hall.Finite

-- Reduction aist-loebl-komlos-sos-conjecture.R2.H2.R1 of step aist-loebl-komlos-sos-conjecture.R2.H2
-- Credit: @rafajero

/-!
# A loss bound for embedding trees across a cut
The case n ≤ k+3 is in the range of Bazgan, Li and Woźniak,
On the Loebl-Komlós-Sós conjecture, J. Graph Theory 34 (2000).
Here we use a Hall argument giving a degree-profile obstruction at all orders.

Write a ≤ b for the colour sizes, d for n-k-1. We prove the target whenever
d(a-1) ≤ 2(b-1). Otherwise we require an actual set of s vertices in the
larger side, with 2 ≤ s < b, each of degree q satisfying (q-1)d ≥ b+1-s.
Moreover s(b+1-s) < d(a-1), strictly, and s ≤ a-1. A second pivot
eliminates s=2 if d<b and d(a-1)<3(b-1). In particular three spare
vertices suffice for every tree with unequal colour classes. The two remaining tasks concern
small sets of high branching and large sets of nonleaves respectively.
They cover only trees passing these tests. They need not be disjoint.
No external tree embedding result is assumed.

The tree is rooted at a vertex of a fixed cover. Each remaining vertex pays
for one predecessor out of the common slack. Each non-root cover vertex
can contribute its missing neighbours to only one further list.
The argument for root paths adapts B04 (Burr.liftTree), and the gluing
argument adapts B07 (BurrP1.extend_iff_hall). The numerical test is related
to the list criterion B10. The spanning case in LKS reduction R1
(@Jakeybakeypants) also uses a smaller bipartition class.
-/

open Finset SimpleGraph

namespace OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1
namespace Cut
variable {W V : Type*}

/-- A total parent function, pointing to itself at the root. -/
theorem parents {T : SimpleGraph W} (ht : T.IsTree) (r : W) :
    ∃ p : W → W, p r = r ∧ ∀ x y, T.Adj x y → p x = y ∨ p y = x := by
  classical
  choose q hq hu using fun x => ht.existsUnique_path x r
  have down (x y : W) (e : T.Adj x y) (h : x ∉ (q y).support) :
      (q x).snd = y := by
    rw [← hu x _ ((hq y).cons (h := e) h)]
    exact Walk.snd_cons _ _
  refine ⟨fun x => (q x).snd, ?_, fun x y e => ?_⟩
  · change (q r).snd = r
    rw [← hu r _ Walk.IsPath.nil]
    rfl
  by_cases h : x ∈ (q y).support
  · have k := ht.isAcyclic.ne_mem_support_of_support_of_adj_of_isPath
      (hq y).reverse (hq x).reverse e.symm (by simpa using h)
    exact Or.inr (down y x e.symm (by simpa using k))
  exact Or.inl (down x y e h)

/-- The smallest total loss compatible with a Hall defect on a set of
size s is s times (b+1-s), which is at least b. -/
theorem loss_floor {b s : ℕ} (hs : 0 < s) (hb : s ≤ b) :
    b ≤ s * (b + 1 - s) := by
  have h : 1 * (b-s) ≤ s * (b-s) := Nat.mul_le_mul_right (b-s) hs
  rw [one_mul] at h
  rw [show b + 1 - s = (b-s) + 1 by omega, Nat.mul_add, Nat.mul_one]
  omega

/-- The numerical criterion only uses list sizes, not disjointness. -/
theorem match_loss [DecidableEq V] (B : Finset W) (F : W → Finset V)
    (cost : W → ℕ) (avail : ∀ y ∈ B, B.card ≤ (F y).card + cost y)
    (small : ∑ y ∈ B, cost y < B.card) :
    ∃ g : ↥B → V, Function.Injective g ∧ ∀ y, g y ∈ F y.val := by
  classical
  apply (all_card_le_biUnion_card_iff_existsInjective' (fun y : ↥B => F y.val)).mp
  intro S
  by_contra! h
  let J := S.image (fun y : ↥B => y.val)
  have sub : J ⊆ B := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    exact y.property
  have eq : J.card = S.card := card_image_of_injective _ Subtype.val_injective
  have size := card_le_card sub
  have bad (y) (hy : y ∈ J) : B.card+1-J.card ≤ cost y := by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    have hl := card_le_card (subset_biUnion_of_mem (fun y : ↥B => F y.val) hz)
    have := avail z.val z.property
    omega
  have he : J.card * (B.card+1-J.card) ≤ ∑ y ∈ J, cost y := by
    rw [← sum_const_nat (s := J) (f := fun _ => B.card+1-J.card) (fun _ _ => rfl)]
    exact sum_le_sum bad
  exact small.not_ge (((loss_floor (by omega) size).trans he).trans (sum_le_sum_of_subset sub))

variable [Fintype W] [DecidableEq W] [DecidableEq V]

/-- Partial copy on a cover and an independent complement. -/
theorem glue {T : SimpleGraph W} {G : SimpleGraph V}
    (A : Finset W) (f : W → V) (inj : Set.InjOn f ↑A)
    (edge : ∀ x ∈ A, ∀ y ∈ A, T.Adj x y → G.Adj (f x) (f y))
    (cov : ∀ x y, T.Adj x y → x ∈ A ∨ y ∈ A)
    (g : ↥(Aᶜ) → V) (gi : Function.Injective g)
    (free : ∀ y, g y ∉ A.image f)
    (compat : ∀ (y : ↥(Aᶜ)) (x : W), x ∈ A → T.Adj y.val x → G.Adj (g y) (f x)) :
    ∃ c : T.Copy G, ∀ x ∈ A, c x = f x := by
  let h (x : W) := if hx : x ∈ A then f x else g ⟨x, mem_compl.mpr hx⟩
  have old (x) (hx : x ∈ A) : h x = f x := dif_pos hx
  have new (x) (hx : x ∉ A) : h x = g ⟨x, mem_compl.mpr hx⟩ := dif_neg hx
  have sep (x y) (hx : x ∈ A) (hy : y ∉ A) : h x ≠ h y := by
    rw [old x hx, new y hy]
    exact fun e => free ⟨y, mem_compl.mpr hy⟩ (mem_image.mpr ⟨x,hx,e⟩)
  have hi : Function.Injective h := by
    intro x y e
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · rw [old x hx, old y hy] at e
      exact inj hx hy e
    · exact (sep x y hx hy e).elim
    · exact (sep y x hy hx e.symm).elim
    · rw [new x hx, new y hy] at e
      exact congrArg Subtype.val (gi e)
  refine ⟨⟨⟨h,?_⟩,hi⟩,old⟩
  intro x y e
  by_cases hx : x ∈ A
  · rw [old x hx]
    by_cases hy : y ∈ A
    · rw [old y hy]
      exact edge x hx y hy e
    rw [new y hy]
    exact (compat _ x hx e.symm).symm
  have hy := (cov x y e).resolve_left hx
  rw [new x hx,old y hy]
  exact compat _ y hy e

variable [Fintype V]

/-- A parent's neighbours occupy at most all other vertices in the image.
This lemma also works with more free positions than the degree requires. -/
theorem outside_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    (U : Finset V) (x : V) (hx : x ∈ U) (b : ℕ)
    (deg : U.card + b ≤ G.degree x + 1) :
    b + (Uᶜ \ G.neighborFinset x).card ≤ Uᶜ.card := by
  have sub : G.neighborFinset x ⊆ (U.erase x) ∪ (Uᶜ ∩ G.neighborFinset x) := by
    intro y hy
    by_cases h : y ∈ U
    · exact mem_union_left _ (mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp hy).ne.symm,h⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨mem_compl.mpr h,hy⟩)
  have k := (card_le_card sub).trans (card_union_le _ _)
  rw [card_neighborFinset_eq_degree, card_erase_of_mem hx] at k
  have m : 0 < U.card := card_pos.mpr ⟨_,hx⟩
  have z := card_sdiff_add_card_inter Uᶜ (G.neighborFinset x)
  omega

/-- A cut criterion with nonuniform losses. The given partial copy can be
preserved. For each x in the cover, the missing set counts only vertices
outside its current image. There is no charge for the chosen root. -/
theorem cover_extend {T : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj]
    (ht : T.IsTree) (A : Finset W) (f : W → V) (r : W)
    (inj : Set.InjOn f ↑A)
    (edge : ∀ x ∈ A, ∀ y ∈ A, T.Adj x y → G.Adj (f x) (f y))
    (cov : ∀ x y, T.Adj x y → x ∈ A ∨ y ∈ A)
    (space : Fintype.card W ≤ Fintype.card V)
    (deg : ∀ x ∈ A, Fintype.card W ≤ G.degree (f x) + 1)
    (budget : ∑ x ∈ A.erase r, ((A.image f)ᶜ \ G.neighborFinset (f x)).card < Aᶜ.card) :
    ∃ c : T.Copy G, ∀ x ∈ A, c x = f x := by
  classical
  obtain ⟨p,pr,adj⟩ := parents ht r
  let U := A.image f
  let B := Aᶜ
  let D (x : W) := Uᶜ \ G.neighborFinset (f x)
  let C (y : W) := (A.erase r).filter fun x => p x = y
  let cost (y : W) := ∑ x ∈ C y, (D x).card
  let P (y : W) := if p y ∈ A then D (p y) else ∅
  let F (y : W) := Uᶜ \ (P y ∪ (C y).biUnion D)
  have his : U.card = A.card := card_image_iff.mpr inj
  have htotal : U.card + B.card = Fintype.card W := by
    rw [his]
    exact card_add_card_compl A
  have hbase (y : W) : B.card + (P y).card ≤ Uᶜ.card := by
    unfold P
    split
    next hy =>
      exact outside_bound (G := G) U (f (p y)) (mem_image_of_mem f hy) B.card
        (htotal.le.trans (deg _ hy))
    next =>
      rw [card_empty]
      have := card_add_card_compl U
      omega
  have avail (y : W) (_ : y ∈ B) : B.card ≤ (F y).card + cost y := by
    have h : (P y ∪ (C y).biUnion D).card ≤ (P y).card + cost y :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
    have h' : Uᶜ ⊆ F y ∪ (P y ∪ (C y).biUnion D) := by
      intro z hz
      by_cases e : z ∈ P y ∪ (C y).biUnion D
      · exact mem_union_right _ e
      exact mem_union_left _ (mem_sdiff.mpr ⟨hz,e⟩)
    have := (card_le_card h').trans (card_union_le _ _)
    have := hbase y
    omega
  have small : ∑ y ∈ B, cost y < B.card := by
    have hu : ∑ y, cost y = ∑ x ∈ A.erase r, (D x).card :=
      sum_fiberwise _ p (fun x => (D x).card)
    exact lt_of_le_of_lt (sum_le_sum_of_subset (f := cost) (subset_univ B))
      (hu.trans_lt budget)
  obtain ⟨g, gi, ga⟩ := match_loss B F cost avail small
  refine glue A f inj edge cov g gi (fun y => mem_compl.mp (mem_sdiff.mp (ga y)).1) ?_
  intro y x hx e
  obtain ⟨hu,hnot⟩ := mem_sdiff.mp (ga y)
  by_contra h
  have hdx : g y ∈ D x := mem_sdiff.mpr ⟨hu,fun t => h ((G.mem_neighborFinset _ _).mp t).symm⟩
  apply hnot
  rw [mem_union]
  rcases adj y.val x e with hxy | hxy
  · left
    simpa [P,hxy,hx] using hdx
  right
  have ne : x ≠ r := by
    rintro rfl
    exact (mem_compl.mp y.property) ((pr.symm.trans hxy) ▸ hx)
  exact mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hx⟩, hxy⟩,hdx⟩

/-- A two-colour class with at most half the vertices. -/
theorem small_side {T : SimpleGraph W} (ht : T.IsTree) :
    ∃ A : Finset W, A.card ≤ Aᶜ.card ∧ ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A) := by
  classical
  let c := ht.coloringTwo
  let A := univ.filter fun x => c x = 0
  have part (x y : W) (h : T.Adj x y) : x ∈ A ↔ y ∉ A := by
    have e := c.valid h
    have ne : (c x).val ≠ (c y).val := fun u => e (Fin.ext u)
    simp only [A, mem_filter, mem_univ, true_and, Fin.ext_iff]
    omega
  by_cases l : A.card ≤ Aᶜ.card
  · exact ⟨A,l,part⟩
  refine ⟨Aᶜ,by rw [compl_compl]; omega,fun x y h => ?_⟩
  simp only [mem_compl, part x y h]

/-- A certificate for every order. Only a chosen set of high positions
are used, and no condition is imposed on the remaining host degrees. -/
theorem side_of_slack {T : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj]
    (ht : T.IsTree) (A : Finset W)
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (space : Fintype.card W ≤ Fintype.card V)
    (many : A.card ≤ (univ.filter fun x => Fintype.card W ≤ G.degree x + 1).card)
    (slack : (A.card - 1) * (Fintype.card V - Fintype.card W) < Aᶜ.card) :
    Nonempty (T.Copy G) := by
  classical
  let H := univ.filter fun x => Fintype.card W ≤ G.degree x + 1
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (α := ↥A) (β := ↥H)
    (by simpa only [Fintype.card_coe] using many)
  obtain ⟨w⟩ := ht.connected.nonempty
  have : Nonempty V := Fintype.card_pos_iff.mp
    (lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨w⟩) space)
  let f (x : W) := if hx : x ∈ A then (j ⟨x,hx⟩).val else Classical.choice this
  have inj : Set.InjOn f ↑A := by
    intro x hx y hy e
    change x ∈ A at hx
    change y ∈ A at hy
    simp only [f,dif_pos hx,dif_pos hy] at e
    exact congrArg Subtype.val (j.injective (Subtype.ext e))
  have deg (x : W) (hx : x ∈ A) : Fintype.card W ≤ G.degree (f x) + 1 := by
    rw [show f x = (j ⟨x,hx⟩).val from dif_pos hx]
    exact (mem_filter.mp (j ⟨x,hx⟩).property).2
  have root : ∃ r : W, (A.erase r).card = A.card - 1 := by
    by_cases a : A.Nonempty
    · obtain ⟨r,hr⟩ := a
      exact ⟨r,card_erase_of_mem hr⟩
    exact ⟨w,by simp [not_nonempty_iff_eq_empty.mp a]⟩
  obtain ⟨r,hr⟩ := root
  have hcost (x : W) (hx : x ∈ A.erase r) :
      ((A.image f)ᶜ \ G.neighborFinset (f x)).card ≤ Fintype.card V - Fintype.card W := by
    have he := (mem_erase.mp hx).2
    have hcard := card_image_iff.mpr inj
    have ua := card_add_card_compl A
    have uv := card_add_card_compl (A.image f)
    have := outside_bound (G := G) (A.image f) (f x) (mem_image_of_mem f he)
      Aᶜ.card (by rw [hcard,ua]; exact deg x he)
    omega
  have sum := sum_le_card_nsmul (A.erase r)
    (fun x => ((A.image f)ᶜ \ G.neighborFinset (f x)).card) _ hcost
  rw [smul_eq_mul,hr] at sum
  have edge : ∀ x ∈ A, ∀ y ∈ A, T.Adj x y → G.Adj (f x) (f y) :=
    fun x hx y hy e => ((part x y e).mp hx hy).elim
  have cov : ∀ x y, T.Adj x y → x ∈ A ∨ y ∈ A :=
    fun x y e => or_iff_not_imp_right.mpr ((part x y e).mpr)
  obtain ⟨c,_⟩ := cover_extend ht A f r inj edge cov space deg (sum.trans_lt slack)
  exact ⟨c⟩

/-- Exact LKS for all hosts with at most one spare position. -/
theorem near_spanning (n k : ℕ) (hn : 1 ≤ n) (hnk : n ≤ k + 2)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (med : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k + 1))) (ht : T.IsTree) : Nonempty (T.Copy G) := by
  classical
  have ex : (univ.filter fun v => k ≤ G.degree v).Nonempty := card_pos.mp (by omega)
  obtain ⟨v,hv⟩ := ex
  have hkv := (mem_filter.mp hv).2
  have hx := G.degree_lt_card_verts v
  rw [Fintype.card_fin] at hx
  obtain ⟨A,small,part⟩ := small_side ht
  have count := card_add_card_compl A
  rw [Fintype.card_fin] at count
  apply side_of_slack ht A part
  · simp only [Fintype.card_fin]
    omega
  · simp only [Fintype.card_fin, Nat.succ_le_succ_iff]
    omega
  · simp only [Fintype.card_fin]
    have h : n - (k+1) ≤ 1 := by omega
    have h' := Nat.mul_le_mul_left (A.card - 1) h
    rw [Nat.mul_one] at h'
    omega

end Cut

namespace Cut
variable {W V : Type*}

/-- Excluding singleton and full-set obstructions doubles the loss threshold. -/
theorem match_profile [DecidableEq V] (B : Finset W) (F : W → Finset V)
    (cost : W → ℕ) (avail : ∀ y ∈ B, B.card ≤ (F y).card + cost y)
    (ban : ∀ J ⊆ B, 2 ≤ J.card → J.card < B.card →
      2*(B.card-1) ≤ J.card*(B.card+1-J.card) →
      J.card*(B.card+1-J.card) ≤ ∑ y ∈ B, cost y →
      (∀ y ∈ J, B.card+1-J.card ≤ cost y) → False)
    (ne : ∀ y ∈ B, (F y).Nonempty) (full : ∃ y ∈ B, B.card ≤ (F y).card) :
    ∃ g : ↥B → V, Function.Injective g ∧ ∀ y, g y ∈ F y.val := by
  classical
  apply (all_card_le_biUnion_card_iff_existsInjective' (fun y : ↥B => F y.val)).mp
  intro S
  by_contra! h
  let J := S.image (fun y : ↥B => y.val)
  have sub : J ⊆ B := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    exact y.property
  have eq : J.card = S.card := card_image_of_injective _ Subtype.val_injective
  have bad (y) (hy : y ∈ J) : (F y).card < J.card := by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    rw [eq]
    exact (card_le_card (subset_biUnion_of_mem (fun y : ↥B => F y.val) hz)).trans_lt h
  have hJ : 2 ≤ J.card := by
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < J.card by omega)
    have := card_pos.mpr (ne y (sub hy))
    have := bad y hy
    omega
  have hB : J.card < B.card := by
    by_contra! hl
    obtain ⟨y,hy,he⟩ := full
    have e := eq_of_subset_of_card_le sub hl
    have := bad y (e.symm ▸ hy)
    have := card_le_card sub
    omega
  have lo : 2 * (B.card-1) ≤ J.card * (B.card+1-J.card) := by
    have u := Nat.mul_le_mul_right (B.card-1-J.card) hJ
    rw [show B.card+1-J.card = B.card-1-J.card+2 by omega, Nat.mul_add]
    omega
  have he : J.card * (B.card+1-J.card) ≤ ∑ y ∈ J, cost y := by
    rw [← sum_const_nat (s := J) (f := fun _ => B.card+1-J.card) (fun _ _ => rfl)]
    apply sum_le_sum
    intro y hy
    have := bad y hy
    have := avail y (sub hy)
    omega
  apply ban J sub hJ hB lo (he.trans (sum_le_sum_of_subset sub))
  intro y hy
  have := bad y hy
  have := avail y (sub hy)
  omega

variable [DecidableEq W] [DecidableEq V]

/-- If the union bound is strict, it is already strict on a pair,
assuming at least two sets. -/
theorem saving_pair (A : Finset W) (D : W → Finset V) (d : ℕ)
    (many : 1 < A.card) (cap : ∀ x ∈ A, (D x).card ≤ d)
    (save : (A.biUnion D).card < A.card*d) :
    ∃ x ∈ A, ∃ z ∈ A, x ≠ z ∧ (D x ∪ D z).card < 2*d := by
  classical
  by_contra! h
  have tight (x) (hx : x ∈ A) : (D x).card = d := by
    obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp many
    obtain ⟨z,hz,ne⟩ : ∃ z ∈ A, x ≠ z := by
      by_cases hx' : x = u
      · exact ⟨v,hv,hx' ▸ uv⟩
      exact ⟨u,hu,hx'⟩
    have := h x hx z hz ne
    have := card_union_le (D x) (D z)
    have := cap x hx
    have := cap z hz
    omega
  have pair : (↑A : Set W).PairwiseDisjoint D := by
    intro x hx y hy n
    have := h x hx y hy n
    have := card_union_add_card_inter (D x) (D y)
    have := cap x hx
    have := cap y hy
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  rw [card_biUnion pair, sum_const_nat tight] at save
  exact save.false

theorem saving_union (A : Finset W) (D : W → Finset V) (d : ℕ)
    (cap : ∀ x ∈ A, (D x).card ≤ d)
    {x z : W} (hx : x ∈ A) (hz : z ∈ A) (ne : x ≠ z)
    (pair : (D x ∪ D z).card < 2*d) : (A.biUnion D).card < A.card*d := by
  let B := (A.erase x).erase z
  have sz : B.card + 2 = A.card := by
    have h := card_erase_add_one hx
    have h' := card_erase_add_one (mem_erase.mpr ⟨ne.symm,hz⟩ : z ∈ A.erase x)
    unfold B
    omega
  have sub : A.biUnion D ⊆ (D x ∪ D z) ∪ B.biUnion D := by
    intro t ht
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp ht
    by_cases a : i = x
    · exact mem_union_left _ (mem_union_left _ (a ▸ hit))
    by_cases b : i = z
    · exact mem_union_left _ (mem_union_right _ (b ▸ hit))
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨i, mem_erase.mpr ⟨b,mem_erase.mpr ⟨a,hi⟩⟩, hit⟩)
  have u := (card_le_card sub).trans (card_union_le _ _)
  have v := card_biUnion_le_card_mul B D d
    (fun i hi => cap i (mem_of_mem_erase (mem_of_mem_erase hi)))
  rw [← sz, Nat.add_mul]
  omega

end Cut
namespace Cut
variable {W V : Type*} [Fintype V]
/-- Some vertex sees the entire selected high side, by double counting. -/
theorem common_pivot {G : SimpleGraph V} [DecidableRel G.Adj]
    (H : Finset V) (a k : ℕ) (pos : 0 < Fintype.card V)
    (med : Fintype.card V ≤ 2*H.card) (hi : ∀ x ∈ H, k ≤ G.degree x)
    (room : 2*a ≤ k+1) :
    ∃ v : V, a ≤ (H.filter fun x => G.Adj x v).card := by
  by_contra! h
  have ha : 1 ≤ a := by
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp pos
    have := h v
    omega
  have e : H.card * k ≤ (univ : Finset V).card * (a-1) := by
    apply card_mul_le_card_mul G.Adj
    · intro x hx
      have he : bipartiteAbove G.Adj univ x = G.neighborFinset x := by
        ext y
        simp [mem_bipartiteAbove]
      rw [he,card_neighborFinset_eq_degree]
      exact hi x hx
    intro v _
    exact Nat.le_sub_one_of_lt (h v)
  rw [card_univ] at e
  have hp : 0 < H.card := by omega
  have f := e.trans (Nat.mul_le_mul_right _ med)
  rw [Nat.mul_comm 2, Nat.mul_assoc] at f
  have := Nat.le_of_mul_le_mul_left f hp
  omega

variable [DecidableEq W]

lemma swap_mem {A : Finset W} {u v t : W} (hu : u ∈ A) (hv : v ∈ A) (ht : t ∈ A) :
    Equiv.swap u v t ∈ A := by
  by_cases a : t = u
  · rw [a,Equiv.swap_apply_left]
    exact hv
  by_cases b : t = v
  · rw [b,Equiv.swap_apply_right]
    exact hu
  rwa [Equiv.swap_apply_of_ne_of_ne a b]

lemma swap_two {A : Finset W} {x z i j : W}
    (hx : x ∈ A) (hz : z ∈ A) (ne : x ≠ z)
    (hi : i ∈ A) (hj : j ∈ A) (ij : i ≠ j) :
    ∃ σ : Equiv.Perm W, (∀ u ∈ A, σ u ∈ A) ∧ σ x = i ∧ σ z = j := by
  let τ := Equiv.swap x i
  have tx : τ x = i := Equiv.swap_apply_left _ _
  have ti : i ≠ τ z := tx ▸ (τ.injective.ne ne)
  refine ⟨τ.trans (Equiv.swap (τ z) j),fun u hu =>
    swap_mem (swap_mem hx hi hz) hj (swap_mem hx hi hu),?_,?_⟩
  · rw [Equiv.trans_apply,tx,Equiv.swap_apply_of_ne_of_ne ti ij]
  exact Equiv.swap_apply_left _ _

end Cut
namespace Cut
variable {W V : Type*} [DecidableEq W] [DecidableEq V]
/-- Relabel the chosen high positions to save at least one unit of
loss at a prescribed vertex with two or more neighbours. -/
theorem align {A C : Finset W} (sub : C ⊆ A) (hc : 1 < C.card)
    (f : W → V) (inj : Set.InjOn f ↑A) (D : V → Finset V) (d : ℕ)
    (cap : ∀ i ∈ A, (D (f i)).card ≤ d)
    (save : (A.biUnion fun i => D (f i)).card < A.card*d) :
    ∃ g : W → V, Set.InjOn g ↑A ∧ A.image g = A.image f ∧
      (C.biUnion fun x => D (g x)).card < C.card*d := by
  obtain ⟨i,hi,j,hj,ij,pair⟩ := saving_pair A _ d
    (hc.trans_le (card_le_card sub)) cap save
  obtain ⟨x,hx,z,hz,xz⟩ := one_lt_card.mp hc
  obtain ⟨σ,mem,si,sj⟩ := swap_two (sub hx) (sub hz) xz hi hj ij
  let g (u : W) := f (σ u)
  have gi : Set.InjOn g ↑A := fun u hu v hv e =>
    σ.injective (inj (mem u hu) (mem v hv) e)
  have eq : A.image g = A.image f := by
    apply eq_of_subset_of_card_le
    · intro v h
      obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨σ u,mem u hu,rfl⟩
    rw [card_image_of_injOn gi, card_image_of_injOn inj]
  refine ⟨g,gi,eq,saving_union _ _ d (fun u hu => cap _ (mem u (sub hu))) hx hz xz ?_⟩
  simpa only [g,si,sj] using pair

/-- Fill a prescribed block first and extend to a bijection of the two whole blocks. -/
theorem place_block {A C : Finset W} {U L : Finset V}
    (fallback : V) (sub : C ⊆ A) (good : L ⊆ U)
    (eq : U.card = A.card) (enough : C.card ≤ L.card) :
    ∃ g : W → V, Set.InjOn g ↑A ∧ A.image g = U ∧ ∀ x ∈ C, g x ∈ L := by
  obtain ⟨K,kl,kc⟩ := exists_subset_card_eq enough
  have ku : K ⊆ U := kl.trans good
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le (α := ↥C) (β := ↥K)
    (by simpa only [Fintype.card_coe] using kc.ge)
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (α := ↥(A \ C)) (β := ↥(U \ K))
    (by rw [Fintype.card_coe,Fintype.card_coe,card_sdiff_of_subset sub,card_sdiff_of_subset ku,eq,kc])
  let g (x : W) := if h : x ∈ C then (i ⟨x,h⟩).val
    else if t : x ∈ A \ C then (j ⟨x,t⟩).val else fallback
  have gi (x) (hx : x ∈ C) : g x = (i ⟨x,hx⟩).val := dif_pos hx
  have gj (x) (hx : x ∈ A \ C) : g x = (j ⟨x,hx⟩).val :=
    (dif_neg (mem_sdiff.mp hx).2).trans (dif_pos hx)
  have ki (x) (hx : x ∈ C) : g x ∈ K := by rw [gi x hx]; exact (i ⟨x,hx⟩).property
  have kj (x) (hx : x ∈ A \ C) : g x ∈ U ∧ g x ∉ K := by
    rw [gj x hx]
    exact mem_sdiff.mp (j ⟨x,hx⟩).property
  have inj : Set.InjOn g ↑A := by
    intro x hx y hy h
    by_cases cx : x ∈ C
    · by_cases cy : y ∈ C
      · rw [gi x cx,gi y cy] at h
        exact congrArg Subtype.val (i.injective (Subtype.ext h))
      exact ((kj y (mem_sdiff.mpr ⟨hy,cy⟩)).2 (h ▸ ki x cx)).elim
    have ax := mem_sdiff.mpr (show x ∈ A ∧ x ∉ C from ⟨hx,cx⟩)
    by_cases cy : y ∈ C
    · exact ((kj x ax).2 (h.symm ▸ ki y cy)).elim
    have ay := mem_sdiff.mpr (show y ∈ A ∧ y ∉ C from ⟨hy,cy⟩)
    rw [gj x ax,gj y ay] at h
    exact congrArg Subtype.val (j.injective (Subtype.ext h))
  refine ⟨g,inj,eq_of_subset_of_card_le ?_ (by rw [card_image_of_injOn inj,eq]),
    fun x hx => kl (ki x hx)⟩
  intro u hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  by_cases cx : x ∈ C
  · exact ku (ki x cx)
  exact (kj x (mem_sdiff.mpr ⟨hx,cx⟩)).1

variable [Fintype V]

/-- Keep the common vertex v, but arrange for a second option for any
specified block of at most half (rounded up) of the smaller side. -/
theorem second_pivot {G : SimpleGraph V} [DecidableRel G.Adj]
    (A C : Finset W) (sub : C ⊆ A) (sz : 2*C.card ≤ A.card+1) (pos : 1 < C.card)
    (U : Finset V) (eq : U.card = A.card) (v : V) (hv : v ∉ U)
    (b d : ℕ) (vb : 2 ≤ b) (room : d < b) (cv : Uᶜ.card = b+d)
    (cap : ∀ u ∈ U, (Uᶜ \ G.neighborFinset u).card ≤ d)
    (common : ∀ u ∈ U, G.Adj u v) :
    ∃ g : W → V, Set.InjOn g ↑A ∧ A.image g = U ∧
      (C.biUnion fun x => Uᶜ \ G.neighborFinset (g x)).card + 2 ≤ b+d := by
  let X := Uᶜ.erase v
  have cx : X.card + 1 = b+d := (card_erase_add_one (mem_compl.mpr hv)).trans cv
  have many : ∃ w ∈ X, C.card ≤ (U.filter fun u => G.Adj u w).card := by
    by_contra! bad
    have cnt : U.card * (b-1) ≤ X.card * (C.card-1) := by
      apply card_mul_le_card_mul G.Adj
      · intro u hu
        have me : X \ G.neighborFinset u ⊆ Uᶜ \ G.neighborFinset u :=
          sdiff_subset_sdiff (erase_subset v _) (Subset.refl _)
        have co := (card_le_card me).trans (cap u hu)
        have e : bipartiteAbove G.Adj X u = X ∩ G.neighborFinset u := by
          ext z
          simp [mem_bipartiteAbove]
        rw [e]
        have := card_sdiff_add_card_inter X (G.neighborFinset u)
        omega
      intro w hw
      exact Nat.le_sub_one_of_lt (bad w hw)
    have p := cnt.trans (Nat.mul_le_mul_right _ (show X.card ≤ 2*(b-1) by omega))
    rw [Nat.mul_comm 2,Nat.mul_assoc] at p
    rw [Nat.mul_comm U.card] at p
    have := Nat.le_of_mul_le_mul_left p (by omega)
    omega
  obtain ⟨w,hw,hc⟩ := many
  obtain ⟨g,gi,gu,gw⟩ := place_block v sub (filter_subset (fun u => G.Adj u w) U) eq hc
  refine ⟨g,gi,gu,?_⟩
  have s : (C.biUnion fun x => Uᶜ \ G.neighborFinset (g x)) ⊆ X.erase w := by
    intro t ht
    obtain ⟨x,hx,ht⟩ := mem_biUnion.mp ht
    obtain ⟨ht,ne⟩ := mem_sdiff.mp ht
    obtain ⟨hu,hw'⟩ := mem_filter.mp (gw x hx)
    exact mem_erase.mpr ⟨fun h => ne ((G.mem_neighborFinset _ _).mpr (h.symm ▸ hw')),
      mem_erase.mpr ⟨fun h => ne ((G.mem_neighborFinset _ _).mpr (h.symm ▸ common _ hu)),ht⟩⟩
  have := card_le_card s
  have := card_erase_add_one hw
  omega

variable [Fintype W]
/-- For each place on the second side, form the union of the forbidden
sets of its neighbours. A strict bound at one vertex suffices at equality. -/
theorem finish_side {T : SimpleGraph W} {G : SimpleGraph V}
    [DecidableRel T.Adj] [DecidableRel G.Adj] (A : Finset W)
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (f : W → V) (inj : Set.InjOn f ↑A)
    (v : V) (common : ∀ x ∈ A, G.Adj (f x) v)
    (d : ℕ) (hs : Fintype.card V = Fintype.card W + d)
    (miss : ∀ x ∈ A, ((A.image f)ᶜ \ G.neighborFinset (f x)).card ≤ d)
    (leaf : ∃ y ∈ Aᶜ, T.degree y = 1)
    (ban : ∀ J ⊆ Aᶜ, 2 ≤ J.card → J.card < Aᶜ.card →
      J.card * (Aᶜ.card+1-J.card) < (∑ y ∈ Aᶜ, (T.degree y - 1)) * d →
      (∀ y ∈ J, Aᶜ.card+1-J.card ≤ (T.degree y-1)*d) →
      (∀ y ∈ J, Aᶜ.card+1-J.card+d ≤
        ((T.neighborFinset y).biUnion fun x => (A.image f)ᶜ \ G.neighborFinset (f x)).card) →
      False)
    (save : 2 * (Aᶜ.card - 1) ≤ (∑ y ∈ Aᶜ, (T.degree y - 1)) * d →
      ∃ y ∈ Aᶜ, 1 < T.degree y ∧
        ((T.neighborFinset y).biUnion fun x => (A.image f)ᶜ \ G.neighborFinset (f x)).card
          < T.degree y * d) :
    Nonempty (T.Copy G) := by
  let B := Aᶜ
  let U := A.image f
  let D (x : W) := Uᶜ \ G.neighborFinset (f x)
  let M (y : W) := (T.neighborFinset y).biUnion D
  let F (y : W) := Uᶜ \ M y
  let cost (y : W) := (M y).card - d
  have outside : Uᶜ.card = B.card + d := by
    have := card_add_card_compl U
    have : U.card = A.card := card_image_of_injOn inj
    have : A.card + B.card = Fintype.card W := card_add_card_compl A
    omega
  have comp (y : W) (hy : y ∈ B) (x : W) (hx : x ∈ T.neighborFinset y) : x ∈ A :=
    (part x y ((T.mem_neighborFinset _ _).mp hx).symm).mpr (mem_compl.mp hy)
  have avail (y) (_ : y ∈ B) : B.card ≤ (F y).card + cost y := by
    have m : M y ⊆ Uᶜ := by
      intro u hu
      obtain ⟨x,_,e⟩ := mem_biUnion.mp hu
      exact (mem_sdiff.mp e).1
    have e : (F y).card + (M y).card = Uᶜ.card := card_sdiff_add_card_eq_card m
    unfold cost
    omega
  have cap (y) (hy : y ∈ B) : cost y ≤ (T.degree y - 1)*d := by
    have e := card_biUnion_le_card_mul (T.neighborFinset y) D d
      (fun x hx => miss x (comp y hy x hx))
    rw [card_neighborFinset_eq_degree] at e
    change (M y).card ≤ T.degree y * d at e
    unfold cost
    rw [Nat.sub_mul,one_mul]
    omega
  have small (h : 2*(B.card-1) ≤ (∑ y ∈ B, (T.degree y-1))*d) :
      ∑ y ∈ B, cost y < (∑ y ∈ B, (T.degree y-1))*d := by
    rw [sum_mul]
    refine sum_lt_sum cap ?_
    obtain ⟨y,hy,hd,e⟩ := save h
    refine ⟨y,hy,?_⟩
    change (M y).card < T.degree y * d at e
    unfold cost
    rw [Nat.sub_mul,one_mul]
    have hk := Nat.mul_le_mul_right d (show 2 ≤ T.degree y from hd)
    omega
  have all : ∀ y ∈ B, (F y).Nonempty := by
    intro y hy
    refine ⟨v,mem_sdiff.mpr ⟨mem_compl.mpr ?_,?_⟩⟩
    · intro h
      obtain ⟨x,hx,e⟩ := mem_image.mp h
      exact (common x hx).ne e
    intro h
    obtain ⟨x,hx,hv⟩ := mem_biUnion.mp h
    exact (mem_sdiff.mp hv).2 ((G.mem_neighborFinset _ _).mpr (common x (comp y hy x hx)))
  have full : ∃ y ∈ B, B.card ≤ (F y).card := by
    obtain ⟨y,hy,h⟩ := leaf
    have e := cap y hy
    rw [h] at e
    simp only [Nat.sub_self,zero_mul] at e
    exact ⟨y,hy, by have := avail y hy; omega⟩
  have rule (J : Finset W) (sub : J ⊆ B) (sj : 2 ≤ J.card) (lj : J.card < B.card)
      (lo : 2*(B.card-1) ≤ J.card*(B.card+1-J.card))
      (hi : J.card*(B.card+1-J.card) ≤ ∑ y ∈ B, cost y)
      (bad : ∀ y ∈ J, B.card+1-J.card ≤ cost y) : False := by
    have weak : (∑ y ∈ B, cost y) ≤ (∑ y ∈ B, (T.degree y-1))*d := by
      rw [sum_mul]
      exact sum_le_sum cap
    apply ban J sub sj lj (hi.trans_lt (small (lo.trans (hi.trans weak))))
      (fun y hy => (bad y hy).trans (cap y (sub hy)))
    intro y hy
    have e := bad y hy
    change B.card+1-J.card ≤ (M y).card-d at e
    change B.card+1-J.card+d ≤ (M y).card
    omega
  obtain ⟨g,gi,ok⟩ := match_profile B F cost avail rule all full
  have edge : ∀ x ∈ A, ∀ y ∈ A, T.Adj x y → G.Adj (f x) (f y) :=
    fun x hx y hy e => ((part x y e).mp hx hy).elim
  have cov : ∀ x y, T.Adj x y → x ∈ A ∨ y ∈ A :=
    fun x y e => or_iff_not_imp_right.mpr ((part x y e).mpr)
  have compat (y : ↥B) (x : W) (_ : x ∈ A) (h : T.Adj y.val x) : G.Adj (g y) (f x) := by
    obtain ⟨hu,hnot⟩ := mem_sdiff.mp (ok y)
    by_contra hn
    apply hnot
    exact mem_biUnion.mpr ⟨x, (T.mem_neighborFinset _ _).mpr h,
      mem_sdiff.mpr ⟨hu,fun t => hn ((G.mem_neighborFinset _ _).mp t).symm⟩⟩
  obtain ⟨c,_⟩ := glue A f inj edge cov g gi (fun y => mem_compl.mp (mem_sdiff.mp (ok y)).1) compat
  exact ⟨c⟩

/-- The degree sequence on the large side alone can rule out a Hall defect.
The only edge-count input for the obstruction is the tree degree sum. -/
theorem of_no_profile {T : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel T.Adj]
    (ht : T.IsTree) (A : Finset W)
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (small : A.card ≤ Aᶜ.card)
    (space : Fintype.card W ≤ Fintype.card V)
    (med : Fintype.card V ≤ 2*(univ.filter fun x => Fintype.card W ≤ G.degree x + 1).card)
    (ban : ∀ J ⊆ Aᶜ, 2 ≤ J.card → J.card < Aᶜ.card →
      J.card*(Aᶜ.card+1-J.card) < (A.card-1)*(Fintype.card V-Fintype.card W) →
      (∀ y ∈ J, Aᶜ.card+1-J.card ≤ (T.degree y-1)*(Fintype.card V-Fintype.card W)) →
      J.card ≤ A.card-1 →
      (J.card = 2 → Aᶜ.card ≤ Fintype.card V-Fintype.card W ∨
        3*(Aᶜ.card-1) ≤ (A.card-1)*(Fintype.card V-Fintype.card W)) → False) : Nonempty (T.Copy G) := by
  classical
  let H := univ.filter fun x => Fintype.card W ≤ G.degree x + 1
  let d := Fintype.card V - Fintype.card W
  let B := Aᶜ
  change A.card ≤ B.card at small
  have order : A.card + B.card = Fintype.card W := card_add_card_compl A
  have hs : Fintype.card V = Fintype.card W + d := by unfold d; omega
  have pos := Fintype.card_pos_iff.mpr ht.connected.nonempty
  by_cases large : 1 < A.card
  swap
  · apply side_of_slack ht A part space (by omega)
    rw [show A.card - 1 = 0 by omega,zero_mul]
    change 0 < B.card
    omega
  have bt : 1 < B.card := large.trans_le small
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hi : ∀ x ∈ H, Fintype.card W - 1 ≤ G.degree x := by
    intro x hx
    have h : Fintype.card W ≤ G.degree x + 1 := (mem_filter.mp hx).2
    omega
  obtain ⟨v,hv⟩ := common_pivot H A.card _ (pos.trans_le space) med hi (by omega)
  let K := H.filter fun x => G.Adj x v
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (α := ↥A) (β := ↥K)
    (by simpa only [Fintype.card_coe] using hv)
  let f (x : W) := if hx : x ∈ A then (j ⟨x,hx⟩).val else v
  have inj : Set.InjOn f ↑A := by
    intro x hx y hy e
    change x ∈ A at hx
    change y ∈ A at hy
    simp only [f,dif_pos hx,dif_pos hy] at e
    exact congrArg Subtype.val (j.injective (Subtype.ext e))
  let U := A.image f
  have haveK : U ⊆ K := by
    intro t ht'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht'
    rw [show f x = (j ⟨x,hx⟩).val from dif_pos hx]
    exact (j ⟨x,hx⟩).property
  have cU : U.card = A.card := card_image_of_injOn inj
  have cV : Uᶜ.card = B.card + d := by have := card_add_card_compl U; omega
  let D (u : V) := Uᶜ \ G.neighborFinset u
  have cap (u : V) (hu : u ∈ U) : (D u).card ≤ d := by
    have h : Fintype.card W ≤ G.degree u + 1 :=
      (mem_filter.mp (mem_filter.mp (haveK hu)).1).2
    have e := outside_bound (G := G) U u hu B.card (by omega)
    unfold D
    omega
  have common (u : V) (hu : u ∈ U) : G.Adj u v := (mem_filter.mp (haveK hu)).2
  have bi : T.IsBipartiteWith ↑B ↑A := by
    constructor
    · exact Set.disjoint_left.mpr (fun _ h1 h2 => mem_compl.mp h1 h2)
    intro x y e
    by_cases hx : x ∈ A
    · exact .inr ⟨hx,mem_compl.mpr ((part x y e).mp hx)⟩
    exact .inl ⟨mem_compl.mpr hx,(part y x e.symm).mpr hx⟩
  have sum : (∑ y ∈ B, T.degree y) + 1 = A.card + B.card := by
    rw [isBipartiteWith_sum_degrees_eq_card_edges bi,ht.card_edgeFinset,order]
  have one (y : W) (_ : y ∈ B) : 1 ≤ T.degree y := by
    obtain ⟨u,hu⟩ := ht.connected.preconnected.exists_adj_of_nontrivial y
    rw [← card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨u,(T.mem_neighborFinset _ _).mpr hu⟩
  have excess : (∑ y ∈ B, (T.degree y - 1)) = A.card - 1 := by
    rw [sum_tsub_distrib B one,sum_const_nat (m := 1) (fun _ _ => rfl),mul_one]
    omega
  have leaf : ∃ y ∈ B, T.degree y = 1 := by
    by_contra! bad
    have e : (∑ _y ∈ B, 2) ≤ ∑ y ∈ B, T.degree y :=
      sum_le_sum fun y hy => by have := one y hy; have := bad y hy; omega
    rw [sum_const_nat (m := 2) (fun _ _ => rfl)] at e
    omega
  have bound (J : Finset W) (sub : J ⊆ B) (q : ℕ)
      (big : ∀ y ∈ J, q ≤ T.degree y - 1) : J.card * q ≤ A.card - 1 := by
    calc
      _ = ∑ _y ∈ J, q := (sum_const_nat (m := q) (fun _ _ => rfl)).symm
      _ ≤ ∑ y ∈ J, (T.degree y - 1) := sum_le_sum big
      _ ≤ ∑ y ∈ B, (T.degree y - 1) := sum_le_sum_of_subset sub
      _ = _ := excess
  have nonleaves (J : Finset W) (sub : J ⊆ B) (lj : J.card < B.card)
      (bad : ∀ y ∈ J, B.card+1-J.card ≤ (T.degree y-1)*d) : J.card ≤ A.card-1 := by
    rw [← Nat.mul_one J.card]
    apply bound J sub
    intro y hy
    have e := bad y hy
    by_contra! h
    rw [show T.degree y-1 = 0 by omega,zero_mul] at e
    omega
  let C := B.filter fun y => B.card-1 ≤ (T.degree y-1)*d
  have contained (J : Finset W) (sub : J ⊆ B) (two : J.card = 2)
      (bad : ∀ y ∈ J, B.card+1-J.card ≤ (T.degree y-1)*d) : J ⊆ C := by
    intro y hy
    exact mem_filter.mpr ⟨sub hy,by have := bad y hy; omega⟩
  by_cases special : d < B.card ∧ (A.card-1)*d < 3*(B.card-1) ∧ 2 ≤ C.card
  · obtain ⟨room,budget,many⟩ := special
    obtain ⟨y,hy,mi⟩ := exists_min_image C (fun z => T.degree z) (card_pos.mp (by omega))
    obtain ⟨yb,big⟩ := mem_filter.mp hy
    have q : 1 < T.degree y := by
      by_contra! h
      rw [show T.degree y-1 = 0 by omega,zero_mul] at big
      omega
    have low := bound C (filter_subset _ _) (T.degree y-1)
      (fun z hz => Nat.sub_le_sub_right (mi z hz) 1)
    have two : C.card = 2 := by
      by_contra! no
      have a := Nat.mul_le_mul_right (T.degree y-1) (show 3 ≤ C.card by omega)
      have b := Nat.mul_le_mul_right d (a.trans low)
      rw [Nat.mul_assoc] at b
      have := Nat.mul_le_mul_left 3 big
      omega
    rw [two] at low
    have nv : v ∉ U := fun h => (common v h).ne rfl
    have sub : T.neighborFinset y ⊆ A := isBipartiteWith_neighborFinset_subset bi yb
    obtain ⟨g,gi,ge,save⟩ := second_pivot (G := G) A (T.neighborFinset y) sub
      (by rw [card_neighborFinset_eq_degree]; omega) (by rwa [card_neighborFinset_eq_degree])
      U cU v nv B.card d bt room cV cap common
    have mem (x : W) (hx : x ∈ A) : g x ∈ U := ge ▸ mem_image_of_mem g hx
    apply finish_side A part g gi v (fun x hx => common _ (mem x hx)) d hs _ leaf
    · rw [excess,ge]
      intro J sj tj lj e bad miss
      apply ban J sj tj lj e bad (nonleaves J sj lj bad)
      intro pair
      have eq : J = C := eq_of_subset_of_card_le (contained J sj pair bad) (by omega)
      have yj : y ∈ J := eq.symm ▸ hy
      have key := miss y yj
      change ((T.neighborFinset y).biUnion fun x => Uᶜ \ G.neighborFinset (g x)).card + 2 ≤ Aᶜ.card+d at save
      omega
    · rw [ge]
      intro _
      refine ⟨y,yb,q,?_⟩
      rw [Nat.sub_mul,one_mul] at big
      omega
    rw [ge]
    exact fun x hx => cap _ (mem x hx)
  have choose : ∃ g : W → V, Set.InjOn g ↑A ∧ A.image g = U ∧
      (2*(B.card-1) ≤ (A.card-1)*d →
        ∃ y ∈ B, 1 < T.degree y ∧
          ((T.neighborFinset y).biUnion fun x => D (g x)).card < T.degree y*d) := by
    by_cases eq : 2*(B.card-1) ≤ (A.card-1)*d
    swap
    · exact ⟨f,inj,rfl,fun h => (eq h).elim⟩
    obtain ⟨y,hy,deg⟩ : ∃ y ∈ B, 1 < T.degree y := by
      by_contra! bad
      have := sum_le_card_nsmul B (fun y => T.degree y) 1 bad
      rw [smul_eq_mul,mul_one] at this
      omega
    have sub : T.neighborFinset y ⊆ A := isBipartiteWith_neighborFinset_subset bi hy
    have sv : (A.biUnion fun x => D (f x)).card < A.card*d := by
      have hv' : v ∉ U := fun h => (common v h).ne rfl
      have sub' : (A.biUnion fun x => D (f x)) ⊆ Uᶜ.erase v := by
        intro t ht'
        obtain ⟨x,hx,h⟩ := mem_biUnion.mp ht'
        have a : G.Adj (f x) v := common _ (mem_image_of_mem f hx)
        exact mem_erase.mpr ⟨fun et => (mem_sdiff.mp h).2
          ((G.mem_neighborFinset _ _).mpr (et.symm ▸ a)),(mem_sdiff.mp h).1⟩
      have u := card_le_card sub'
      rw [card_erase_of_mem (mem_compl.mpr hv'),cV] at u
      rw [Nat.sub_mul,one_mul] at eq
      omega
    have big : 1 < (T.neighborFinset y).card := by rwa [card_neighborFinset_eq_degree]
    obtain ⟨g,gi,ge,gs⟩ := align sub big f inj D d
      (fun x hx => cap (f x) (mem_image_of_mem f hx)) sv
    rw [card_neighborFinset_eq_degree] at gs
    exact ⟨g,gi,ge,fun _ => ⟨y,hy,deg,gs⟩⟩
  obtain ⟨g,gi,ge,gs⟩ := choose
  have mem (x : W) (hx : x ∈ A) : g x ∈ U := ge ▸ mem_image_of_mem g hx
  apply finish_side A part g gi v (fun x hx => common _ (mem x hx)) d hs _ leaf
  · rw [excess]
    intro J sj tj lj e bad _
    apply ban J sj tj lj e bad (nonleaves J sj lj bad)
    intro pair
    have many := card_le_card (contained J sj pair bad)
    change Aᶜ.card ≤ d ∨ 3*(Aᶜ.card-1) ≤ (A.card-1)*d
    change ¬ (d < Aᶜ.card ∧ (A.card-1)*d < 3*(Aᶜ.card-1) ∧ 2 ≤ C.card) at special
    omega
  · rw [excess, ge]
    exact gs
  · rw [ge]
    exact fun x hx => cap _ (mem x hx)

/-- Double the admissible product of side size minus one and spare positions.
At equality, align one fork of the tree with a saving pair of images. -/
theorem double_slack {T : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj]
    (ht : T.IsTree) (A : Finset W)
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (small : A.card ≤ Aᶜ.card)
    (space : Fintype.card W ≤ Fintype.card V)
    (med : Fintype.card V ≤ 2*(univ.filter fun x => Fintype.card W ≤ G.degree x + 1).card)
    (slack : (A.card-1) * (Fintype.card V - Fintype.card W) ≤ 2*(Aᶜ.card-1)) :
    Nonempty (T.Copy G) := by
  classical
  apply of_no_profile ht A part small space med
  intro J _ hJ hj h _ _ _
  have u := Nat.mul_le_mul_right (Aᶜ.card-1-J.card) hJ
  rw [show Aᶜ.card+1-J.card = Aᶜ.card-1-J.card+2 by omega,Nat.mul_add] at h
  omega

/-- Three spare places suffice whenever the two colour classes differ in size. -/
theorem three_spare {T : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj]
    (ht : T.IsTree) (A : Finset W)
    (part : ∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A))
    (smaller : A.card < Aᶜ.card)
    (space : Fintype.card V = Fintype.card W + 3)
    (med : Fintype.card V ≤ 2*(univ.filter fun x => Fintype.card W ≤ G.degree x + 1).card) :
    Nonempty (T.Copy G) := by
  classical
  apply of_no_profile ht A part smaller.le (by omega) med
  rw [show Fintype.card V - Fintype.card W = 3 by omega]
  intro J _ two lt mass _ few pair
  have many : 3 ≤ J.card := by
    by_contra! h
    have := pair (by omega)
    omega
  have u := Nat.mul_le_mul_right (Aᶜ.card-2-J.card) many
  rw [show Aᶜ.card+1-J.card = Aᶜ.card-2-J.card+3 by omega,Nat.mul_add] at mass
  omega

/-- The exact target restricted only by n ≤ k+3. -/
theorem two_spare (n k : ℕ) (hn : 1 ≤ n) (hnk : n ≤ k + 3)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (med : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k + 1))) (ht : T.IsTree) : Nonempty (T.Copy G) := by
  classical
  by_cases hn' : n ≤ k + 2
  · exact near_spanning n k hn hn' G med T ht
  obtain ⟨A,small,part⟩ := small_side ht
  apply double_slack ht A part small
  · simp only [Fintype.card_fin]
    omega
  · simpa only [Fintype.card_fin, Nat.succ_le_succ_iff] using med
  · simp only [Fintype.card_fin]
    rw [show n - (k+1) = 2 by omega]
    omega

end Cut

/-- A small set of vertices with high branching on the larger side. -/
def H1 : Prop :=
  ∀ (n k : ℕ), k+4 ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      ∀ (T : SimpleGraph (Fin (k+1))) [DecidableRel T.Adj],
        T.IsTree → ¬ (T.diam ≤ 5) →
        ∀ A : Finset (Fin (k+1)),
          (∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A)) → A.card ≤ Aᶜ.card →
          (n = k+4 → A.card = Aᶜ.card) →
          ∀ J ⊆ Aᶜ, 2 ≤ J.card → J.card < Aᶜ.card → J.card ≤ A.card-1 →
            2*J.card ≤ Aᶜ.card+1 →
            (J.card = 2 → Aᶜ.card ≤ n-(k+1) ∨ 3*(Aᶜ.card-1) ≤ (A.card-1)*(n-(k+1))) →
            J.card * (Aᶜ.card+1-J.card) < (A.card-1) * (n-(k+1)) →
            (∀ y ∈ J, Aᶜ.card+1-J.card ≤ (T.degree y-1)*(n-(k+1))) →
            Nonempty (T.Copy G)

/-- Many nonleaves on the larger side, with the degree threshold below. -/
def H2 : Prop :=
  ∀ (n k : ℕ), k+4 ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      ∀ (T : SimpleGraph (Fin (k+1))) [DecidableRel T.Adj],
        T.IsTree → ¬ (T.diam ≤ 5) →
        ∀ A : Finset (Fin (k+1)),
          (∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A)) → A.card ≤ Aᶜ.card →
          (n = k+4 → A.card = Aᶜ.card) →
          ∀ J ⊆ Aᶜ, 2 ≤ J.card → J.card < Aᶜ.card → J.card ≤ A.card-1 →
            Aᶜ.card+1 < 2*J.card →
            J.card * (Aᶜ.card+1-J.card) < (A.card-1) * (n-(k+1)) →
            (∀ y ∈ J, Aᶜ.card+1-J.card ≤ (T.degree y-1)*(n-(k+1))) →
            Nonempty (T.Copy G)

theorem main : H1 → H2 → OMA.R_aist_loebl_komlos_sos_conjecture_R2.H2 := by
  classical
  intro h1 h2 n k hn G inst med T ht diam
  by_cases near : n ≤ k+3
  · exact Cut.two_spare n k hn near G med T ht
  obtain ⟨A,small,part⟩ := Cut.small_side ht
  by_contra miss
  have balanced (eq : n = k+4) : A.card = Aᶜ.card := by
    by_contra! ne
    apply miss
    apply Cut.three_spare ht A part (by omega)
    · simp only [Fintype.card_fin]
      omega
    simpa only [Fintype.card_fin, Nat.succ_le_succ_iff] using med
  apply miss
  apply Cut.of_no_profile ht A part small
  · simp only [Fintype.card_fin]
    omega
  · simpa only [Fintype.card_fin, Nat.succ_le_succ_iff] using med
  simp only [Fintype.card_fin]
  intro J sub two lt mass deg few pair
  rcases le_or_gt (2*J.card) (Aᶜ.card+1) with l | l
  · exact miss (h1 n k (by omega) G med T ht diam A part small balanced J sub two lt few l pair mass deg)
  exact miss (h2 n k (by omega) G med T ht diam A part small balanced J sub two lt few l mass deg)

end OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1
