import FormalConjectures.ErdosProblems.«568»

/-!
# A marked-set reduction for Erdős 568

Use vertex count plus degree sum as the budget, allowing temporary isolates.
The balanced problem in H1 includes all targets for which degeneracy times
order is within a fixed factor of the budget. In H2 the target on X is already
known to embed, even with induced restrictions at every smaller scale. The
question concerns the common blue neighbourhood of a marked set A. No
control on individual preselected embeddings is requested.

Induct first on red clique number and then on target order. Delete a vertex
of minimum degree and mark its neighbours. A sparse host settles small marks
directly. For large marks use H2 unless H1 applies. The tree bound is unused.
-/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos568_erdos_568_R3

/-- Linear bounds restricted to balanced degeneracy. Each nonempty induced
subgraph must have a vertex of internal degree at most a * p / |U|. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (∃ c > (0 : ℝ), ∀ n : ℕ,
      (graphRamsey G (completeGraph (Fin n)) : ℝ) ≤ c * (n : ℝ) ^ 2) →
    ∀ a : ℕ, ∃ c : ℕ, ∀ (p : ℕ) (U W : Type) [Fintype U] [Fintype W]
      (H : SimpleGraph U) (R : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card U + ∑ x, H.degree x ≤ p →
      (∀ S : Finset U, S.Nonempty → ∃ x ∈ S,
        Fintype.card U * (S.filter (H.Adj x)).card ≤ a * p) →
      c * p ≤ Fintype.card W → ¬ G.IsContained R → H.IsContained Rᶜ

/-- A codegree question inside a family of available blue copies.
The mark size and the excess of core degeneracy over the average scale
can both be taken arbitrarily large. X and A are sets of labels in U. Only
the edges of J inside X matter. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (∃ c > (0 : ℝ), ∀ n : ℕ,
      (graphRamsey G (completeGraph (Fin n)) : ℝ) ≤ c * (n : ℝ) ^ 2) →
    ∀ b ℓ : ℕ, ∃ a ≥ ℓ, ∀ L : ℕ, ∃ t ≥ L, ∀ (p : ℕ) (U W : Type) [Fintype U] [Fintype W]
      (J : SimpleGraph U) (R : SimpleGraph W) [DecidableRel J.Adj] [DecidableRel R.Adj]
      (X A : Finset U),
      t * p ≤ Fintype.card W → ¬ G.IsContained R → (∀ w, R.degree w ≤ b * p) →
      A ⊆ X → a ≤ A.card → (X.card+1) * A.card ≤ p →
      X.card + (∑ x ∈ X, (X.filter (J.Adj x)).card) < p →
      (∀ y ∈ X, A.card ≤ (X.filter (J.Adj y)).card + 1) →
      (∃ S ⊆ X, S.Nonempty ∧ ∀ y ∈ S, a * p < (X.card+1) * (S.filter (J.Adj y)).card) →
      (∀ S ⊆ X, ∀ Z : Finset W,
        t * (S.card + ∑ y ∈ S, (S.filter (J.Adj y)).card) ≤ Z.card →
        (J.induce (S : Set U)).IsContained (R.induce (Z : Set W))ᶜ) →
      ∃ f : U → W, Set.InjOn f (X : Set U) ∧
        (∀ y ∈ X, ∀ z ∈ X, J.Adj y z → Rᶜ.Adj (f y) (f z)) ∧
        X.card < (univ.filter fun w => ∀ y ∈ A, Rᶜ.Adj w (f y)).card

variable {V U W : Type} [Fintype V] [Fintype U] [Fintype W]

omit [Fintype U] in
lemma restrict_degree (H : SimpleGraph U) [DecidableRel H.Adj]
    (s : Finset U) (x : (s : Set U)) :
    (H.induce (s : Set U)).degree x = (s.filter (H.Adj x.val)).card := by
  rw [← card_neighborFinset_eq_degree]
  refine card_bij (fun y _ => y.val) ?_ ?_ ?_
  · intro y hy
    exact mem_filter.mpr ⟨y.property, induce_adj.mp ((mem_neighborFinset _ _ _).mp hy)⟩
  · intro y _ z _ eq
    exact Subtype.ext eq
  · intro y hy
    exact ⟨⟨y, (mem_filter.mp hy).1⟩,
      (mem_neighborFinset _ _ _).mpr (induce_adj.mpr (mem_filter.mp hy).2), rfl⟩

omit [Fintype U] [Fintype W] in
lemma lift_blue (H : SimpleGraph U) (R : SimpleGraph W) (s : Finset W)
    (h : H.IsContained (R.induce (s : Set W))ᶜ) : H.IsContained Rᶜ := by
  obtain ⟨f⟩ := h
  refine ⟨⟨⟨fun x => (f x).val, ?_⟩, ?_⟩⟩
  · intro x y hxy
    obtain ⟨hne, hred⟩ := (compl_adj _ _ _).mp (f.toHom.map_rel' hxy)
    exact (compl_adj _ _ _).mpr ⟨fun he => hne (Subtype.ext he), fun a => hred (induce_adj.mpr a)⟩
  · intro x y he
    exact f.injective' (Subtype.ext he)

lemma shrink_clique (R : SimpleGraph W) [DecidableRel R.Adj] {k : ℕ}
    (hc : ∀ q : Finset W, R.IsClique (q : Set W) → q.card ≤ k + 1) (x : W) :
    ∀ q : Finset (↑(R.neighborFinset x) : Set W),
      (R.induce (↑(R.neighborFinset x) : Set W)).IsClique
        (q : Set (↑(R.neighborFinset x) : Set W)) → q.card ≤ k := by
  intro q hq
  let a : Finset W := q.image Subtype.val
  have adj (z : W) (hz : z ∈ a) : R.Adj x z := by
    obtain ⟨y, _, rfl⟩ := mem_image.mp hz
    exact (mem_neighborFinset _ _ _).mp y.property
  have hxa : x ∉ a := fun h => (adj x h).ne rfl
  have hcl : R.IsClique (↑(insert x a) : Set W) := by
    intro u hu v hv huv
    rcases mem_insert.mp hu with rfl | hu
    · exact adj v ((mem_insert.mp hv).resolve_left huv.symm)
    rcases mem_insert.mp hv with rfl | hv
    · exact (adj u hu).symm
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    exact induce_adj.mp (hq hi hj (fun e => huv (congrArg Subtype.val e)))
  have h := hc _ hcl
  rw [card_insert_of_notMem hxa,
    show a.card = q.card from card_image_of_injective q Subtype.val_injective] at h
  exact Nat.le_of_succ_le_succ h

omit [Fintype W] in
lemma bound_clique (G : SimpleGraph V) (R : SimpleGraph W) (h : ¬ G.IsContained R) :
    ∀ s : Finset W, R.IsClique (s : Set W) → s.card ≤ Fintype.card V := by
  intro s hs
  by_contra! hlt
  have he : Fintype.card V ≤ Fintype.card (s : Set W) := by
    simpa using hlt.le
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le he
  apply h
  refine ⟨⟨⟨fun x => (f x).val, ?_⟩, ?_⟩⟩
  · intro x y a
    exact hs (f x).property (f y).property (fun e => a.ne (f.injective (Subtype.ext e)))
  · intro x y eq
    exact f.injective (Subtype.ext eq)


lemma restore (H : SimpleGraph U) [DecidableRel H.Adj] (R : SimpleGraph W) [DecidableRel R.Adj]
    (x : U) (X A : Finset U) (adj : ∀ y, H.Adj x y → y ∈ A) (hx : ∀ y, y ≠ x → y ∈ X)
    (f : U → W) (hi : Set.InjOn f (X : Set U))
    (he : ∀ y ∈ X, ∀ z ∈ X, H.Adj y z → Rᶜ.Adj (f y) (f z))
    (good : X.card < (univ.filter fun w => ∀ y ∈ A, Rᶜ.Adj w (f y)).card) :
    H.IsContained Rᶜ := by
  obtain ⟨w,hw,free⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt card_image_le
    good : (X.image f).card < _)
  let j := Function.update f x w
  have fresh (y) (ny : y ≠ x) : j y ≠ j x := by
    simp only [j,Function.update_of_ne ny,Function.update_self]
    exact fun e => free (mem_image.mpr ⟨y,hx y ny,e⟩)
  have edge (y) (a : H.Adj x y) : Rᶜ.Adj (j x) (j y) := by
    simp only [j,Function.update_self,Function.update_of_ne a.ne.symm]
    exact (mem_filter.mp hw).2 y (adj y a)
  refine ⟨⟨⟨j,?_⟩,?_⟩⟩
  · intro y z e
    by_cases yn : y=x
    · subst y;exact edge _ e
    by_cases zn : z=x
    · subst z;exact (edge _ e.symm).symm
    simp only [j,Function.update_of_ne yn,Function.update_of_ne zn]
    exact he y (hx y yn) z (hx z zn) e
  · intro y z e
    change j y = j z at e
    by_cases yn : y=x
    · subst y
      exact Classical.byContradiction fun q => fresh _ (Ne.symm q) e.symm
    by_cases zn : z=x
    · subst z;exact (fresh _ yn e).elim
    simp only [j,Function.update_of_ne yn,Function.update_of_ne zn] at e
    exact hi (hx y yn) (hx z zn) e

lemma small_set (R : SimpleGraph W) [DecidableRel R.Adj] {p b a : ℕ}
    (hd : ∀ y, R.degree y ≤ b*p) (hn : (a*b+2)*p ≤ Fintype.card W)
    (A : Finset U) (f : U → W) (small : A.card ≤ a) (img : A.card ≤ p) :
    p ≤ (univ.filter fun w => ∀ y ∈ A, Rᶜ.Adj w (f y)).card := by
  let bad := A.biUnion fun y => R.neighborFinset (f y)
  have cnt : bad.card ≤ a*b*p := by
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (b*p) (fun i _ => ?_)).trans ?_)
    · rw [card_neighborFinset_eq_degree];exact hd _
    · rw [smul_eq_mul,mul_assoc]
      exact Nat.mul_le_mul_right _ small
  let exc := bad ∪ A.image f
  have excs : exc.card ≤ a*b*p+p :=
    (card_union_le _ _).trans (Nat.add_le_add cnt (card_image_le.trans img))
  rw [add_mul] at hn
  have enough : p ≤ (univ \ exc).card := by rw [card_sdiff_of_subset (subset_univ _),card_univ];omega
  apply enough.trans
  apply card_le_card
  intro w hw
  have out := (mem_sdiff.mp hw).2
  refine mem_filter.mpr ⟨mem_univ _,fun y hy => (compl_adj _ _ _).mpr ⟨?_,?_⟩⟩
  · exact fun e => out (mem_union_right _ (mem_image.mpr ⟨y,hy,e.symm⟩))
  · exact fun e => out (mem_union_left _ (mem_biUnion.mpr
      ⟨y,hy,(mem_neighborFinset _ _ _).mpr e.symm⟩))


omit [Fintype U] in
lemma erase_one (H : SimpleGraph U) [DecidableRel H.Adj] (S : Finset U) (x y : U) :
    (S.filter (H.Adj y)).card ≤ ((S.erase x).filter (H.Adj y)).card + 1 := by
  have sub : S.filter (H.Adj y) ⊆ insert x ((S.erase x).filter (H.Adj y)) := by
    intro z hz
    by_cases zx : z=x
    · exact mem_insert.mpr (Or.inl zx)
    obtain ⟨h,m⟩ := mem_filter.mp hz
    exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨zx,h⟩,m⟩))
  exact (card_le_card sub).trans (card_insert_le _ _)

lemma full_deg (H : SimpleGraph U) [DecidableRel H.Adj] (y : U) :
    (univ.filter (H.Adj y)).card = H.degree y := by
  rw [← card_neighborFinset_eq_degree]
  exact congrArg Finset.card (by ext;simp)

lemma remains (H : SimpleGraph U) [DecidableRel H.Adj] (x : U) {a p : ℕ}
    (hp : Fintype.card U ≤ p)
    (h : ∃ S : Finset U, S.Nonempty ∧ ∀ y ∈ S,
      (a+1)*p < Fintype.card U * (S.filter (H.Adj y)).card) :
    ∃ S ⊆ univ.erase x, S.Nonempty ∧ ∀ y ∈ S,
      a*p < Fintype.card U * (S.filter (H.Adj y)).card := by
  obtain ⟨S,⟨z,hz⟩,hs⟩ := h
  have yes (y) (hy : y ∈ S) : a*p < Fintype.card U * ((S.erase x).filter (H.Adj y)).card := by
    have bound := Nat.mul_le_mul_left (Fintype.card U) (erase_one H S x y)
    rw [mul_add,mul_one] at bound
    have lo := hs y hy
    rw [add_mul,one_mul] at lo
    omega
  refine ⟨S.erase x,erase_subset_erase x (subset_univ _),?_,fun y e => yes y (mem_erase.mp e).2⟩
  by_contra e
  have ez := yes z hz
  simp [not_nonempty_iff_eq_empty.mp e] at ez


set_option maxHeartbeats 800000 in
omit [Fintype V] in
lemma sparse_case {G : SimpleGraph V} {t b a : ℕ} (ht : a*b+2 ≤ t)
    (liftMark : ∀ (p : ℕ)
      (J : SimpleGraph U) (R : SimpleGraph W) [DecidableRel J.Adj] [DecidableRel R.Adj]
      (X A : Finset U),
      t * p ≤ Fintype.card W → ¬ G.IsContained R → (∀ w, R.degree w ≤ b * p) →
      A ⊆ X → a ≤ A.card → (X.card+1) * A.card ≤ p →
      X.card + (∑ x ∈ X, (X.filter (J.Adj x)).card) < p →
      (∀ y ∈ X, A.card ≤ (X.filter (J.Adj y)).card + 1) →
      (∃ S ⊆ X, S.Nonempty ∧ ∀ y ∈ S, a * p < (X.card+1) * (S.filter (J.Adj y)).card) →
      (∀ S ⊆ X, ∀ Z : Finset W,
        t * (S.card + ∑ y ∈ S, (S.filter (J.Adj y)).card) ≤ Z.card →
        (J.induce (S : Set U)).IsContained (R.induce (Z : Set W))ᶜ) →
      ∃ f : U → W, Set.InjOn f (X : Set U) ∧
        (∀ y ∈ X, ∀ z ∈ X, J.Adj y z → Rᶜ.Adj (f y) (f z)) ∧
        X.card < (univ.filter fun w => ∀ y ∈ A, Rᶜ.Adj w (f y)).card)
    (p : ℕ) (H : SimpleGraph U) (R : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel R.Adj]
    (hp : Fintype.card U + ∑ x, H.degree x ≤ p)
    (hw : t*p ≤ Fintype.card W) (hg : ¬ G.IsContained R) (hd : ∀ y, R.degree y ≤ b*p)
    (unbal : ∃ S : Finset U, S.Nonempty ∧ ∀ y ∈ S,
      (a+1)*p < Fintype.card U * (S.filter (H.Adj y)).card)
    (avail : ∀ S : Finset U, S.card < Fintype.card U → ∀ Z : Finset W,
        t * (S.card + ∑ y ∈ S, (S.filter (H.Adj y)).card) ≤ Z.card →
        (H.induce (S : Set U)).IsContained (R.induce (Z : Set W))ᶜ) :
    H.IsContained Rᶜ := by
  have hu : Fintype.card U ≤ p := by omega
  obtain ⟨u,hu'⟩ := unbal.choose_spec.1
  obtain ⟨x,_,mn⟩ := exists_min_image univ (fun y => H.degree y) ⟨u,mem_univ _⟩
  let X := univ.erase x
  let A := H.neighborFinset x
  have hx (y) (ny : y ≠ x) : y ∈ X := mem_erase.mpr ⟨ny,mem_univ _⟩
  have hA : A ⊆ X := fun y hy => hx y ((mem_neighborFinset _ _ _).mp hy).ne.symm
  have ce : X.card+1 = Fintype.card U := by
    rw [← card_univ];exact card_erase_add_one (mem_univ x)
  have small : X.card + (∑ y ∈ X, (X.filter (H.Adj y)).card) < p := by
    have s : ∑ y ∈ X, (X.filter (H.Adj y)).card ≤ ∑ y,H.degree y := by
      refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (f := fun y => H.degree y)
        (subset_univ X) (fun _ _ _ => Nat.zero_le _))
      intro y _
      rw [← full_deg]
      exact card_le_card (filter_subset_filter _ (subset_univ _))
    omega
  have body (S : Finset U) (hs : S ⊆ X) := avail S ((card_le_card hs).trans_lt (by omega))
  have ac : A.card = H.degree x := card_neighborFinset_eq_degree _ _
  have marks : (X.card+1)*A.card ≤ p := by
    rw [ce,ac]
    have lo : ∑ _ : U, H.degree x ≤ ∑ y, H.degree y := sum_le_sum mn
    simp only [sum_const,card_univ,smul_eq_mul] at lo
    omega
  by_cases big : a ≤ A.card
  · have all (y) (_ : y ∈ X) : A.card ≤ (X.filter (H.Adj y)).card + 1 := by
      rw [ac]
      exact (mn y (mem_univ y)).trans ((full_deg H y) ▸ erase_one H univ x y)
    have core := remains H x hu unbal
    rw [← ce] at core
    obtain ⟨f,i,e,c⟩ := liftMark p H R X A hw hg hd hA big marks small all core body
    exact restore H R x X A (fun _ z => (mem_neighborFinset _ _ _).mpr z) hx f i e c
  · have full : (H.induce (X : Set U)).IsContained Rᶜ :=
      lift_blue _ _ univ (body X Subset.rfl _ (by
        rw [card_univ]
        exact (Nat.mul_le_mul_left t small.le).trans hw))
    obtain ⟨f⟩ := full
    have pw : 0 < Fintype.card W :=
      lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hw
    obtain ⟨w⟩ := Fintype.card_pos_iff.mp pw
    let F : U → W := fun y => if e : y ∈ X then f ⟨y,e⟩ else w
    have Fm (y) (e : y ∈ X) : F y = f ⟨y,e⟩ := dif_pos e
    have g := small_set R hd ((Nat.mul_le_mul_right p ht).trans hw) A F
      (by omega) ((card_le_card hA).trans (by omega))
    refine restore H R x X A (fun _ z => (mem_neighborFinset _ _ _).mpr z) hx F ?_ ?_ (lt_of_lt_of_le (by omega : X.card < p) g)
    · intro y hy z hz eq
      rw [Fm y hy,Fm z hz] at eq
      exact congrArg Subtype.val (f.injective' eq)
    · intro y hy z hz e
      rw [Fm y hy,Fm z hz]
      exact f.toHom.map_rel' (induce_adj.mpr e)


set_option maxHeartbeats 800000 in
lemma uniform (bal : H1) (mark : H2) (G : SimpleGraph V)
    (hK : ∃ c > (0 : ℝ), ∀ n : ℕ,
      (graphRamsey G (completeGraph (Fin n)) : ℝ) ≤ c * (n : ℝ) ^ 2)
    (k : ℕ) :
    ∃ t : ℕ, 0 < t ∧ ∀ (n p : ℕ) (U W : Type) [Fintype U] [Fintype W]
      (H : SimpleGraph U) (R : SimpleGraph W) [DecidableRel H.Adj] [DecidableRel R.Adj],
      Fintype.card U = n → n + ∑ x, H.degree x ≤ p →
      t*p ≤ Fintype.card W → ¬ G.IsContained R →
      (∀ q : Finset W, R.IsClique (q : Set W) → q.card ≤ k) → H.IsContained Rᶜ := by
  induction k with
  | zero =>
    refine ⟨1, Nat.one_pos, ?_⟩
    intro n p U W _ _ H R _ _ hn hp hw _ hc
    by_cases e : n = 0
    · have := Fintype.card_eq_zero_iff.mp (hn.trans e)
      exact ⟨⟨⟨isEmptyElim,fun {x _} _ => isEmptyElim x⟩,fun {x _} _ => isEmptyElim x⟩⟩
    obtain ⟨z⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
    have h : R.IsClique (↑({z} : Finset W) : Set W) := by
      intro x hx y hy ne
      exact (ne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)).elim
    simpa using hc _ h
  | succ k outer =>
    obtain ⟨b,_,ind⟩ := outer
    obtain ⟨a,_,choose⟩ := mark V G hK b 2
    obtain ⟨c,base⟩ := bal V G hK (a+1)
    obtain ⟨t,ht,localStep⟩ := choose (a*b+2+c)
    refine ⟨t,by omega,?_⟩
    intro n
    induction n using Nat.strong_induction_on with
    | h n inner =>
      intro p U W _ _ H R _ _ hn hp hw hg hc
      have avoid (S : Finset W) : ¬G.IsContained (R.induce (S : Set W)) :=
        fun h => hg (h.trans (SimpleGraph.Embedding.induce (S : Set W)).isContained)
      by_cases deg : ∀ x, R.degree x ≤ b*p
      · rw [← hn] at hp
        by_cases yes : ∀ S : Finset U, S.Nonempty → ∃ x ∈ S,
            Fintype.card U * (S.filter (H.Adj x)).card ≤ (a+1)*p
        · exact base p U W H R hp yes ((Nat.mul_le_mul_right p (by omega : c ≤ t)).trans hw) hg
        push Not at yes
        refine sparse_case (b := b) (a := a) (t := t) (by omega) (fun m => localStep m U W)
          p H R hp hw hg deg yes ?_
        intro S hs Z hz
        have ez : Fintype.card (Z : Set W) = Z.card := by simp
        have es : Fintype.card (S : Set U) = S.card := by simp
        have cost : ∑ y : (S : Set U), (H.induce (S : Set U)).degree y =
            ∑ y ∈ S, (S.filter (H.Adj y)).card := by
          simp_rw [restrict_degree]
          exact sum_finset_coe (fun y => (S.filter (H.Adj y)).card) S
        refine inner S.card (hs.trans_eq hn) (S.card + ∑ y ∈ S, (S.filter (H.Adj y)).card)
          (S : Set U) (Z : Set W) (H.induce _) (R.induce _) es (by rw [cost]) (by rw [ez];exact hz)
          (avoid Z) ?_
        intro q hq
        let w := q.image Subtype.val
        have hcl : R.IsClique (w : Set W) := by
          intro x hx y hy xy
          obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
          obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
          exact induce_adj.mp (hq hi hj (fun e => xy (congrArg Subtype.val e)))
        exact (card_image_of_injective q Subtype.val_injective).symm.trans_le (hc w hcl)
      · push Not at deg
        obtain ⟨x,hx⟩ := deg
        let Z := R.neighborFinset x
        apply lift_blue H R Z
        exact ind n p U (Z : Set W) H (R.induce _) hn hp (by rw [show Fintype.card (Z : Set W) = Z.card by simp];exact hx.le)
          (avoid Z) (shrink_clique R hc x)


set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → type_of% @Erdos568.erdos_568 := by
  intro bal mark V _ G _ hK
  obtain ⟨t,ht,hu⟩ := uniform bal mark G hK (Fintype.card V)
  refine ⟨(t : ℝ) * 4, by positivity, ?_⟩
  intro n H _ hn
  let p := 4 * H.edgeSet.ncard
  have hd : (∑ x, H.degree x) = 2 * H.edgeSet.ncard := by
    rw [H.sum_degrees_eq_twice_card_edges, edgeFinset_card]
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hv : n ≤ ∑ x, H.degree x := by
    calc
      _ = ∑ _x : Fin n, (1 : ℕ) := by simp
      _ ≤ _ := sum_le_sum fun x _ => hn x
  have hp : n + ∑ x, H.degree x ≤ p := by unfold p;omega
  have bound : graphRamsey G H ≤ t*p := by
    apply Nat.sInf_le
    intro R
    by_cases g : G.IsContained R
    · exact Or.inl g
    exact Or.inr (hu n p (Fin n) (Fin (t*p)) H R (Fintype.card_fin _)
      hp (by simp) g (bound_clique G R g))
  calc
    _ ≤ ((t * p : ℕ) : ℝ) := by exact_mod_cast bound
    _ = _ := by simp [p,mul_assoc]


end OMA.R_Erdos568_erdos_568_R3
