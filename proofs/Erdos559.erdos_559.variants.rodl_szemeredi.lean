import FormalConjectures.ErdosProblems.«559»

/-! Copyright (c) 2026 Boris Alexeev. All rights reserved.
The bounded-degree graph construction is adapted
from plby/lean-proofs, src/latest/ErdosProblems/Erdos559.lean at commit
8822f7ddef30fadbd92e1c6ab4ed897af356af5e, used under Apache-2.0.
Rödl and Szemerédi are the authors of the mathematical construction.
This version derives the Ramsey host from the pinned library and quantifies the growth
of the construction to obtain an exponent of 1/36. -/
open scoped SimpleGraph

noncomputable section

namespace OMA.RS

open scoped Classical

/-- A uniform finite enumeration of graph copies, used so that all subtype
cardinalities below share the same canonical `Fintype` instances. -/
noncomputable local instance (priority := 2000) copyFintype
    {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) : Fintype (G.Copy H) :=
  Fintype.ofInjective (fun f : G.Copy H ↦ (f : V → W)) fun f g h ↦ by
    apply SimpleGraph.Copy.ext
    intro v
    exact congr_fun h v

/- ## Size Ramsey definitions -/

/-- `H` is Ramsey for `G` if every red spanning subgraph `R ≤ H` contains a copy of `G`,
or the complementary set of host edges contains a copy of `G`.  Containment `⊑` is ordinary
(not necessarily induced) graph containment. -/
def q26 {V W : Type*} (H : SimpleGraph V) (G : SimpleGraph W) : Prop :=
  ∀ R : SimpleGraph V, R ≤ H → G ⊑ R ∨ G ⊑ (H \ R)

/-- The number of unordered edges of a finite simple graph. -/
noncomputable def q4 {V : Type*} [Finite V] (H : SimpleGraph V) : ℕ :=
  Nat.card H.edgeSet

lemma q11 {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] : q4 H = H.edgeFinset.card := by
  rw [q4, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]

lemma q79 (n : Nat) : ∃ N : Nat, ∀ R : SimpleGraph (Fin N),
    ¬ (R.CliqueFree n ∧ R.IndepSetFree n) := by
  classical
  let N := (n+n).choose n
  refine ⟨N,?_⟩
  intro R hBoth
  let colour (e : Finset (Fin N)) := decide (R.IsClique (e : Set (Fin N)))
  have hp := Combinatorics.Diagonal.hasRamseyProperty_choose n n colour
    (Finset.univ : Finset (Fin N)) (by simp [N])
  have pair (x y : Fin N) (hxy : x ≠ y) : colour {x,y} = true ↔ R.Adj x y := by
    simp [colour,hxy]
  rcases hp with ⟨S,_,hs,h⟩ | ⟨S,_,hs,h⟩
  · apply hBoth.2 S
    refine ⟨?_,hs⟩
    intro x hx y hy hxy hAdj
    have hpair := h {x,y} (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
      (by simp [hxy])
    rw [(pair x y hxy).2 hAdj] at hpair
    contradiction
  · apply hBoth.1 S
    refine ⟨?_,hs⟩
    intro x hx y hy hxy
    exact (pair x y hxy).1 (h {x,y}
      (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)) (by simp [hxy]))


/-- There is a finite Ramsey host for every finite graph. -/
lemma q42 {W : Type*} [Finite W] (G : SimpleGraph W) :
    ∃ (N : ℕ) (H : SimpleGraph (Fin N)), q26 H G := by
  let _ : Fintype W := Fintype.ofFinite W
  let n := Fintype.card W
  obtain ⟨N, hN⟩ := q79 n
  refine ⟨N, ⊤, ?_⟩
  intro R _
  have hor : ¬ R.CliqueFree n ∨ ¬ R.IndepSetFree n := not_and_or.mp (hN R)
  let G' : SimpleGraph (Fin n) := G.overFin rfl
  let e : G ≃g G' := SimpleGraph.overFinIso (G := G) rfl
  have hGtop : G ⊑ (⊤ : SimpleGraph (Fin n)) :=
    e.isContained.trans (SimpleGraph.IsContained.of_le le_top)
  rcases hor with hred | hblue
  · left
    have htop : (⊤ : SimpleGraph (Fin n)) ⊑ R := by
      simpa only [SimpleGraph.completeGraph_eq_top] using
        (SimpleGraph.not_cliqueFree_iff_top_isContained n).mp hred
    exact hGtop.trans htop
  · right
    have hblue' : ¬ Rᶜ.CliqueFree n := by
      simpa only [SimpleGraph.cliqueFree_compl] using hblue
    have htop : (⊤ : SimpleGraph (Fin n)) ⊑ Rᶜ := by
      simpa only [SimpleGraph.completeGraph_eq_top] using
        (SimpleGraph.not_cliqueFree_iff_top_isContained n).mp hblue'
    have hdiff : (⊤ \ R : SimpleGraph (Fin N)) = Rᶜ := by
      ext u v
      simp [SimpleGraph.compl_adj]
    rw [hdiff]
    exact hGtop.trans htop

/-- A natural number is realized as the edge count of a finite Ramsey host for `G`. -/
def q34 {W : Type*} [Fintype W] (G : SimpleGraph W) (m : ℕ) : Prop :=
  ∃ (N : ℕ) (H : SimpleGraph (Fin N)), q26 H G ∧ q4 H = m

lemma q19 {W : Type*} [Fintype W] (G : SimpleGraph W) :
    ∃ m, q34 G m := by
  obtain ⟨N, H, hH⟩ := q42 G
  exact ⟨q4 H, N, H, hH, rfl⟩

/-- The size Ramsey number: the least number of edges in a finite graph Ramsey for `G`. -/
noncomputable def q16 {W : Type*} [Fintype W] (G : SimpleGraph W) : ℕ :=
  Nat.find (q19 G)

lemma q69 {W : Type*} [Fintype W] (G : SimpleGraph W) :
    q34 G (q16 G) := by
  exact Nat.find_spec (q19 G)

lemma q48 {W : Type*} [Fintype W] (G : SimpleGraph W)
    {N : ℕ} {H : SimpleGraph (Fin N)} (hH : q26 H G) :
    q16 G ≤ q4 H := by
  exact Nat.find_min' (q19 G) ⟨N, H, hH, rfl⟩

/- ## The bounded-degree target family -/

/-- The matching which pairs the two halves of `Fin (K + K)`, after applying `σ`. -/
def q7 (K : ℕ) (σ : Equiv.Perm (Fin (K + K))) :
    SimpleGraph (Fin (K + K)) :=
  SimpleGraph.fromRel fun u v ↦
    ∃ i : Fin K, u = σ (Fin.castAdd K i) ∧ v = σ (Fin.natAdd K i)

/-- A path with one permuted perfect matching superimposed on it. -/
def q3 (K : ℕ) (σ : Equiv.Perm (Fin (K + K))) :
    SimpleGraph (Fin (K + K)) :=
  SimpleGraph.pathGraph (K + K) ⊔ q7 K σ

/-- The disjoint union of all the labelled components `q3 K σ`. -/
def targetGraph (K : ℕ) :
    SimpleGraph (Equiv.Perm (Fin (K + K)) × Fin (K + K)) where
  Adj x y := x.1 = y.1 ∧ (q3 K x.1).Adj x.2 y.2
  symm.symm x y h := by
    exact ⟨h.1.symm, h.1 ▸ h.2.symm⟩
  loopless.irrefl x h := by
    exact h.2.ne rfl

lemma q24 {K : ℕ} {σ : Equiv.Perm (Fin (K + K))}
    {u v : Fin (K + K)} :
    (q7 K σ).Adj u v ↔
      (∃ i : Fin K, u = σ (Fin.castAdd K i) ∧ v = σ (Fin.natAdd K i)) ∨
      (∃ i : Fin K, v = σ (Fin.castAdd K i) ∧ u = σ (Fin.natAdd K i)) := by
  rw [q7, SimpleGraph.fromRel_adj]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨?_, h⟩
    rintro rfl
    rcases h with ⟨i, hi, hi'⟩ | ⟨i, hi, hi'⟩
    · have hx := σ.injective (hi.symm.trans hi')
      have := congr_arg Fin.val hx
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    · have hx := σ.injective (hi'.symm.trans hi)
      have := congr_arg Fin.val hx
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega

lemma q49 {K : ℕ} (σ : Equiv.Perm (Fin (K + K)))
    {u v w : Fin (K + K)} (huv : (q7 K σ).Adj u v)
    (huw : (q7 K σ).Adj u w) : v = w := by
  rw [q24] at huv huw
  rcases huv with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ <;>
    rcases huw with ⟨j, h₁, h₂⟩ | ⟨j, h₁, h₂⟩
  · have hij : i = j := by
      apply Fin.ext
      have := σ.injective h₁.symm
      exact (congr_arg Fin.val this).symm
    subst j
    exact h₂.symm
  · have hx := σ.injective h₂
    have hx' := congr_arg Fin.val hx
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hx'
    omega
  · have hx := σ.injective h₁
    have hx' := congr_arg Fin.val hx
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hx'
    omega
  · have hij : i = j := by
      apply Fin.ext
      have := σ.injective h₂.symm
      have hx := congr_arg Fin.val this
      simpa only [Fin.val_natAdd, Nat.add_left_cancel_iff] using hx.symm
    subst j
    exact h₁.symm

lemma q53 {K : ℕ} (σ : Equiv.Perm (Fin (K + K)))
    (u : Fin (K + K)) : (q7 K σ).degree u ≤ 1 := by
  rw [← (q7 K σ).card_neighborSet_eq_degree u]
  let e : (q7 K σ).neighborSet u ↪ Fin 1 :=
    ⟨fun _ ↦ 0, by
      intro v w _
      apply Subtype.ext
      exact q49 σ v.2 w.2⟩
  simpa using Fintype.card_le_of_injective e e.injective

lemma q66 {L : ℕ} (u : Fin L) :
    (SimpleGraph.pathGraph L).degree u ≤ 2 := by
  rw [← (SimpleGraph.pathGraph L).card_neighborSet_eq_degree u]
  let e : (SimpleGraph.pathGraph L).neighborSet u ↪ Bool :=
    ⟨fun v ↦ decide (v.1.1 < u.1), by
      intro v w he
      apply Subtype.ext
      have hv : (SimpleGraph.pathGraph L).Adj u v.1 := v.2
      have hw : (SimpleGraph.pathGraph L).Adj u w.1 := w.2
      rw [SimpleGraph.pathGraph_adj] at hv hw
      change decide (v.1.val < u.val) = decide (w.1.val < u.val) at he
      by_cases hvu : v.1.val < u.val <;> by_cases hwu : w.1.val < u.val
      · omega
      · simp [hvu, hwu] at he
      · simp [hvu, hwu] at he
      · omega⟩
  simpa only [Fintype.card_bool] using
    Fintype.card_le_of_injective e e.injective

lemma q47 {K : ℕ} (σ : Equiv.Perm (Fin (K + K)))
    (u : Fin (K + K)) : (q3 K σ).degree u ≤ 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, q3,
    SimpleGraph.neighborFinset_sup]
  have hp : ((SimpleGraph.pathGraph (K + K)).neighborFinset u).card ≤ 2 := by
    simpa only [SimpleGraph.card_neighborFinset_eq_degree] using q66 u
  have hm : ((q7 K σ).neighborFinset u).card ≤ 1 := by
    simpa only [SimpleGraph.card_neighborFinset_eq_degree] using
      q53 σ u
  calc
    ((SimpleGraph.pathGraph (K + K)).neighborFinset u ∪
        (q7 K σ).neighborFinset u).card
        ≤ ((SimpleGraph.pathGraph (K + K)).neighborFinset u).card +
            ((q7 K σ).neighborFinset u).card := Finset.card_union_le _ _
    _ ≤ 2 + 1 := Nat.add_le_add hp hm
    _ = 3 := rfl

lemma q52 (K : ℕ)
    (x : Equiv.Perm (Fin (K + K)) × Fin (K + K)) :
    (targetGraph K).degree x ≤ 3 := by
  let e : (targetGraph K).neighborSet x ↪
      (q3 K x.1).neighborSet x.2 :=
    ⟨fun y ↦ ⟨y.1.2, by
        have hy : (targetGraph K).Adj x y.1 := y.2
        change x.1 = y.1.1 ∧ (q3 K x.1).Adj x.2 y.1.2 at hy
        exact hy.2⟩, by
      rintro ⟨y, hy⟩ ⟨z, hz⟩ he
      apply Subtype.ext
      have hy' := (show (targetGraph K).Adj x y from hy)
      have hz' := (show (targetGraph K).Adj x z from hz)
      change x.1 = y.1 ∧ (q3 K x.1).Adj x.2 y.2 at hy'
      change x.1 = z.1 ∧ (q3 K x.1).Adj x.2 z.2 at hz'
      apply Prod.ext
      · exact hy'.1.symm.trans hz'.1
      · exact congr_arg Subtype.val he⟩
  calc
    (targetGraph K).degree x = Fintype.card ((targetGraph K).neighborSet x) :=
      ((targetGraph K).card_neighborSet_eq_degree x).symm
    _ ≤ Fintype.card ((q3 K x.1).neighborSet x.2) :=
      Fintype.card_le_of_injective e e.injective
    _ = (q3 K x.1).degree x.2 :=
      (q3 K x.1).card_neighborSet_eq_degree x.2
    _ ≤ 3 := q47 x.1 x.2

lemma targetGraph_maxDegree_le_three (K : ℕ) : (targetGraph K).maxDegree ≤ 3 := by
  exact (targetGraph K).maxDegree_le_of_forall_degree_le 3 (q52 K)

@[simp] lemma targetGraph_card (K : ℕ) :
    Fintype.card (Equiv.Perm (Fin (K + K)) × Fin (K + K)) =
      Nat.factorial (K + K) * (K + K) := by
  rw [Fintype.card_prod, Fintype.card_perm]
  simp

/- ## Counting rooted path copies -/

/-- Copies of a path with `n` edges whose first vertex has prescribed image `v`. -/
def q1 {V : Type*} [Fintype V] (n : ℕ) (Q : SimpleGraph V) (v : V) :=
  {f : (SimpleGraph.pathGraph (n + 1)).Copy Q // f 0 = v}

noncomputable instance rootedPathCopyFintype {V : Type*} [Fintype V] (n : ℕ)
    (Q : SimpleGraph V) (v : V) : Fintype (q1 n Q v) :=
  inferInstanceAs (Fintype {f : (SimpleGraph.pathGraph (n + 1)).Copy Q // f 0 = v})

/-- The initial `n+1` vertices of the path on `n+2` vertices. -/
def q56 (n : ℕ) :
    (SimpleGraph.pathGraph (n + 1)).Copy (SimpleGraph.pathGraph (n + 2)) :=
  ⟨⟨Fin.castSucc, by
      intro a b hab
      rw [SimpleGraph.pathGraph_adj] at hab ⊢
      simpa using hab⟩, Fin.castSucc_injective (n + 1)⟩

@[simp] lemma pathPrefixCopy_apply (n : ℕ) (i : Fin (n + 1)) :
    q56 n i = Fin.castSucc i := rfl

/-- Restriction of a rooted path copy to its initial subpath. -/
def q21 {V : Type*} [Fintype V] {n : ℕ} {Q : SimpleGraph V} {v : V}
    (f : q1 (n + 1) Q v) : q1 n Q v :=
  ⟨f.1.comp (q56 n), by simpa using f.2⟩

@[simp] lemma rootedPathPrefix_apply {V : Type*} [Fintype V] {n : ℕ}
    {Q : SimpleGraph V} {v : V} (f : q1 (n + 1) Q v)
    (i : Fin (n + 1)) : (q21 f).1 i = f.1 (Fin.castSucc i) := rfl

/-- The new last vertex in the one-edge extension of a rooted path copy. -/
def q30 {V : Type*} [Fintype V] {n : ℕ} {Q : SimpleGraph V} {v : V}
    (f : q1 (n + 1) Q v) :
    Q.neighborSet ((q21 f).1 (Fin.last n)) := by
  refine ⟨f.1 (Fin.last (n + 1)), ?_⟩
  apply f.1.toHom.map_rel'
  rw [SimpleGraph.pathGraph_adj]
  left
  simp

@[simp] lemma rootedPathLast_val {V : Type*} [Fintype V] {n : ℕ}
    {Q : SimpleGraph V} {v : V} (f : q1 (n + 1) Q v) :
    (q30 f).1 = f.1 (Fin.last (n + 1)) := rfl

/-- A rooted copy of a path extended by one edge is determined by its prefix and last image. -/
def q32 {V : Type*} [Fintype V] {n : ℕ}
    {Q : SimpleGraph V} {v : V} :
    q1 (n + 1) Q v ↪
      (Σ p : q1 n Q v, Q.neighborSet (p.1 (Fin.last n))) where
  toFun f := ⟨q21 f, q30 f⟩
  inj' := by
    intro f g h
    have hp : q21 f = q21 g := congr_arg Sigma.fst h
    have hl : (q30 f).1 = (q30 g).1 :=
      congr_arg (fun z ↦ z.2.1) h
    apply Subtype.ext
    apply SimpleGraph.Copy.ext
    intro i
    cases i using Fin.lastCases with
    | last => simpa using hl
    | cast j =>
        have := congr_arg (fun p : q1 n Q v ↦ p.1 j) hp
        simpa using this

/-- In a graph of maximum degree at most `D`, at most `D^n` rooted copies of an
`n`-edge path can start at a fixed vertex. -/
lemma q57 {V : Type*} [Fintype V] (Q : SimpleGraph V)
    (D : ℕ) (hdeg : Q.maxDegree ≤ D) (v : V) :
    ∀ n : ℕ, Fintype.card (q1 n Q v) ≤ D ^ n := by
  intro n
  induction n with
  | zero =>
      let e : q1 0 Q v ↪ Fin 1 :=
        ⟨fun _ ↦ 0, by
          intro f g _
          apply Subtype.ext
          apply SimpleGraph.Copy.ext
          intro i
          have hi : i = 0 := Fin.ext (by omega)
          subst i
          exact f.2.trans g.2.symm⟩
      simpa using Fintype.card_le_of_injective e e.injective
  | succ n ih =>
      calc
        Fintype.card (q1 (n + 1) Q v) ≤
            Fintype.card (Σ p : q1 n Q v,
              Q.neighborSet (p.1 (Fin.last n))) :=
          Fintype.card_le_of_injective q32
            q32.injective
        _ = ∑ p : q1 n Q v, Q.degree (p.1 (Fin.last n)) := by
          rw [Fintype.card_sigma]
          apply Finset.sum_congr rfl
          intro p _
          exact Q.card_neighborSet_eq_degree _
        _ ≤ ∑ _p : q1 n Q v, D := by
          apply Finset.sum_le_sum
          intro p _
          exact (Q.degree_le_maxDegree _).trans hdeg
        _ = Fintype.card (q1 n Q v) * D := by simp [Nat.mul_comm]
        _ ≤ D ^ n * D := Nat.mul_le_mul_right D ih
        _ = D ^ (n + 1) := by rw [pow_succ]

/- ## Compatible matching permutations -/

/-- The first path vertex, written with an explicit proof that the half-size is positive. -/
def q12 (K : ℕ) (hK : 0 < K) : Fin (K + K) := ⟨0, by omega⟩

/-- Rooted copies of the `2K`-vertex path, in the form used by the components. -/
def q5 {V : Type*} [Fintype V] (K : ℕ) (hK : 0 < K)
    (Q : SimpleGraph V) (v : V) :=
  {f : (SimpleGraph.pathGraph (K + K)).Copy Q // f (q12 K hK) = v}

noncomputable instance longRootedPathCopyFintype {V : Type*} [Fintype V]
    (K : ℕ) (hK : 0 < K) (Q : SimpleGraph V) (v : V) :
    Fintype (q5 K hK Q v) :=
  inferInstanceAs (Fintype
    {f : (SimpleGraph.pathGraph (K + K)).Copy Q // f (q12 K hK) = v})

lemma q55 {V : Type*} [Fintype V] (L : ℕ) (hL : 0 < L)
    (Q : SimpleGraph V) (D : ℕ) (hdeg : Q.maxDegree ≤ D) (v : V) :
    Fintype.card {f : (SimpleGraph.pathGraph L).Copy Q // f ⟨0, hL⟩ = v} ≤
      D ^ (L - 1) := by
  cases L with
  | zero => omega
  | succ n =>
      let e :
          {f : (SimpleGraph.pathGraph (n + 1)).Copy Q // f ⟨0, hL⟩ = v} ≃
            q1 n Q v := {
        toFun := fun f => ⟨f.1, by simpa [q1] using f.2⟩
        invFun := fun f => ⟨f.1, by simpa [q1] using f.2⟩
        left_inv := by
          intro f
          apply Subtype.ext
          rfl
        right_inv := by
          intro f
          apply Subtype.ext
          rfl
      }
      rw [Fintype.card_congr e]
      simpa only [Nat.succ_sub_one] using q57 Q D hdeg v n

lemma q58 {V : Type*} [Fintype V] (K : ℕ) (hK : 0 < K)
    (Q : SimpleGraph V) (D : ℕ) (hdeg : Q.maxDegree ≤ D) (v : V) :
    Fintype.card (q5 K hK Q v) ≤ D ^ (K + K - 1) := by
  have hL : 0 < K + K := by omega
  let e : q5 K hK Q v ≃
      {f : (SimpleGraph.pathGraph (K + K)).Copy Q // f ⟨0, hL⟩ = v} := {
    toFun := fun f => ⟨f.1, by simpa [q12] using f.2⟩
    invFun := fun f => ⟨f.1, by simpa [q12] using f.2⟩
    left_inv := by
      intro f
      apply Subtype.ext
      rfl
    right_inv := by
      intro f
      apply Subtype.ext
      rfl
  }
  rw [Fintype.card_congr e]
  exact q55 (K + K) hL Q D hdeg v

/-- An ordered pair of path positions whose images under `p` are adjacent in the host. -/
def q29 {V : Type*} [Fintype V] {L : ℕ} (Q : SimpleGraph V)
    (p : (SimpleGraph.pathGraph L).Copy Q) :=
  Σ a : Fin L, {b : Fin L // Q.Adj (p a) (p b)}

noncomputable instance copyGoodPairFintype {V : Type*} [Fintype V] {L : ℕ}
    (Q : SimpleGraph V) (p : (SimpleGraph.pathGraph L).Copy Q) :
    Fintype (q29 Q p) :=
  inferInstanceAs (Fintype (Σ a : Fin L, {b : Fin L // Q.Adj (p a) (p b)}))

lemma q72 {V : Type*} [Fintype V] {L D : ℕ}
    (Q : SimpleGraph V) (p : (SimpleGraph.pathGraph L).Copy Q)
    (hdeg : Q.maxDegree ≤ D) :
    Fintype.card (q29 Q p) ≤ L * D := by
  change Fintype.card (Σ a : Fin L, {b : Fin L // Q.Adj (p a) (p b)}) ≤ L * D
  rw [Fintype.card_sigma]
  calc
    (∑ a : Fin L, Fintype.card {b : Fin L // Q.Adj (p a) (p b)}) ≤
        ∑ _a : Fin L, D := by
      apply Finset.sum_le_sum
      intro a _
      let e : {b : Fin L // Q.Adj (p a) (p b)} ↪ Q.neighborSet (p a) :=
        ⟨fun b ↦ ⟨p b.1, b.2⟩, by
          intro b c h
          apply Subtype.ext
          exact p.injective (congr_arg Subtype.val h)⟩
      calc
        Fintype.card {b : Fin L // Q.Adj (p a) (p b)} ≤
            Fintype.card (Q.neighborSet (p a)) :=
          Fintype.card_le_of_injective e e.injective
        _ = Q.degree (p a) := Q.card_neighborSet_eq_degree _
        _ ≤ D := (Q.degree_le_maxDegree _).trans hdeg
    _ = L * D := by simp

/-- Permutations whose matching pairs are all sent to host edges by the path copy `p`. -/
def q14 {V : Type*} [Fintype V] (K : ℕ) (Q : SimpleGraph V)
    (p : (SimpleGraph.pathGraph (K + K)).Copy Q) :=
  {σ : Equiv.Perm (Fin (K + K)) //
    ∀ i : Fin K, Q.Adj (p (σ (Fin.castAdd K i))) (p (σ (Fin.natAdd K i)))}

noncomputable instance compatiblePermFintype {V : Type*} [Fintype V]
    (K : ℕ) (Q : SimpleGraph V) (p : (SimpleGraph.pathGraph (K + K)).Copy Q) :
    Fintype (q14 K Q p) :=
  inferInstanceAs (Fintype {σ : Equiv.Perm (Fin (K + K)) //
    ∀ i : Fin K, Q.Adj (p (σ (Fin.castAdd K i))) (p (σ (Fin.natAdd K i)))})

/-- Record, for every matching edge, its two path positions.  This record determines
the permutation. -/
def q33 {V : Type*} [Fintype V] (K : ℕ) (Q : SimpleGraph V)
    (p : (SimpleGraph.pathGraph (K + K)).Copy Q) :
    q14 K Q p ↪ (Fin K → q29 Q p) where
  toFun σ i := ⟨σ.1 (Fin.castAdd K i),
    ⟨σ.1 (Fin.natAdd K i), σ.2 i⟩⟩
  inj' := by
    intro σ τ h
    apply Subtype.ext
    apply Equiv.ext
    intro x
    refine Fin.addCases (m := K) (n := K) (fun i ↦ ?_) (fun i ↦ ?_) x
    · have hi := congr_fun h i
      exact congr_arg Sigma.fst hi
    · have hi := congr_fun h i
      exact congr_arg (fun z ↦ z.2.1) hi

lemma q68 {V : Type*} [Fintype V] (K D : ℕ)
    (Q : SimpleGraph V) (p : (SimpleGraph.pathGraph (K + K)).Copy Q)
    (hdeg : Q.maxDegree ≤ D) :
    Fintype.card (q14 K Q p) ≤ ((K + K) * D) ^ K := by
  calc
    Fintype.card (q14 K Q p) ≤
        Fintype.card (Fin K → q29 Q p) :=
      Fintype.card_le_of_injective (q33 K Q p)
        (q33 K Q p).injective
    _ = Fintype.card (q29 Q p) ^ K := by simp
    _ ≤ ((K + K) * D) ^ K :=
      Nat.pow_le_pow_left (q72 Q p hdeg) K

/- ## Root scarcity for the component family -/

/-- Copies of one component with its distinguished first path vertex sent to `v`. -/
def q2 {V : Type*} [Fintype V] (K : ℕ) (hK : 0 < K)
    (Q : SimpleGraph V) (v : V) (σ : Equiv.Perm (Fin (K + K))) :=
  {f : (q3 K σ).Copy Q // f (q12 K hK) = v}

noncomputable instance rootedComponentCopyFintype {V : Type*} [Fintype V]
    (K : ℕ) (hK : 0 < K) (Q : SimpleGraph V) (v : V)
    (σ : Equiv.Perm (Fin (K + K))) : Fintype (q2 K hK Q v σ) :=
  inferInstanceAs (Fintype
    {f : (q3 K σ).Copy Q // f (q12 K hK) = v})

/-- Forget the matching edges in a rooted component copy. -/
def q28 {V : Type*} [Fintype V] {K : ℕ} {hK : 0 < K}
    {Q : SimpleGraph V} {v : V} {σ : Equiv.Perm (Fin (K + K))}
    (f : q2 K hK Q v σ) : q5 K hK Q v :=
  ⟨f.1.comp (SimpleGraph.Copy.ofLE _ _ le_sup_left), by
    change f.1 (q12 K hK) = v
    exact f.2⟩

@[simp] lemma rootedComponentPath_apply {V : Type*} [Fintype V] {K : ℕ}
    {hK : 0 < K} {Q : SimpleGraph V} {v : V}
    {σ : Equiv.Perm (Fin (K + K))} (f : q2 K hK Q v σ)
    (i : Fin (K + K)) : (q28 f).1 i = f.1 i := rfl

/-- The permutation of a component copy is compatible with its underlying path copy. -/
def q59 {V : Type*} [Fintype V] {K : ℕ} {hK : 0 < K}
    {Q : SimpleGraph V} {v : V} {σ : Equiv.Perm (Fin (K + K))}
    (f : q2 K hK Q v σ) :
    q14 K Q (q28 f).1 :=
  ⟨σ, fun i ↦ by
    change Q.Adj (f.1 (σ (Fin.castAdd K i))) (f.1 (σ (Fin.natAdd K i)))
    apply f.1.toHom.map_rel'
    exact Or.inr (q24.mpr (Or.inl ⟨i, rfl, rfl⟩))⟩

/-- The permutations whose rooted component has a copy at `v`. -/
def q9 {V : Type*} [Fintype V] (K : ℕ) (hK : 0 < K)
    (Q : SimpleGraph V) (v : V) :=
  {σ : Equiv.Perm (Fin (K + K)) // Nonempty (q2 K hK Q v σ)}

noncomputable instance rootSupportedPermFintype {V : Type*} [Fintype V]
    (K : ℕ) (hK : 0 < K) (Q : SimpleGraph V) (v : V) :
    Fintype (q9 K hK Q v) :=
  inferInstanceAs (Fintype {σ : Equiv.Perm (Fin (K + K)) //
    Nonempty (q2 K hK Q v σ)})

/-- Choose one rooted copy for each supported permutation. -/
noncomputable def q35 {V : Type*} [Fintype V]
    {K : ℕ} {hK : 0 < K} {Q : SimpleGraph V} {v : V}
    (σ : q9 K hK Q v) : q2 K hK Q v σ.1 :=
  Classical.choice σ.2

/-- Encode a supported permutation by its rooted path copy and compatible matching record. -/
noncomputable def q31 {V : Type*} [Fintype V]
    (K : ℕ) (hK : 0 < K) (Q : SimpleGraph V) (v : V) :
    q9 K hK Q v ↪
      (Σ p : q5 K hK Q v, q14 K Q p.1) where
  toFun σ :=
    ⟨q28 (q35 σ),
      q59 (q35 σ)⟩
  inj' := by
    intro σ τ h
    apply Subtype.ext
    exact congr_arg (fun z ↦ z.2.1) h

/-- Root scarcity: in a degree-`D` host, a fixed vertex can root only the stated
number of the factorially many components. -/
lemma q61 {V : Type*} [Fintype V]
    (K : ℕ) (hK : 0 < K) (Q : SimpleGraph V) (D : ℕ)
    (hdeg : Q.maxDegree ≤ D) (v : V) :
    Fintype.card (q9 K hK Q v) ≤
      D ^ (K + K - 1) * (((K + K) * D) ^ K) := by
  calc
    Fintype.card (q9 K hK Q v) ≤
        Fintype.card (Σ p : q5 K hK Q v,
          q14 K Q p.1) :=
      Fintype.card_le_of_injective (q31 K hK Q v)
        (q31 K hK Q v).injective
    _ = ∑ p : q5 K hK Q v,
          Fintype.card (q14 K Q p.1) := by rw [Fintype.card_sigma]
    _ ≤ ∑ _p : q5 K hK Q v, (((K + K) * D) ^ K) := by
      apply Finset.sum_le_sum
      intro p _
      exact q68 K D Q p.1 hdeg
    _ = Fintype.card (q5 K hK Q v) * (((K + K) * D) ^ K) := by
      simp [Nat.mul_comm]
    _ ≤ D ^ (K + K - 1) * (((K + K) * D) ^ K) :=
      Nat.mul_le_mul_right _ (q58 K hK Q D hdeg v)

/- ## The factorial margin -/

lemma q74 {C D K : ℕ} (hK : 0 < K) (hD : 0 < D)
    (hfac : 16 * C * D * (4 * D * D * D) ^ K < Nat.factorial K) :
    8 * C * (K + K) * D *
        (D ^ (K + K - 1) * (((K + K) * D) ^ K)) < Nat.factorial (K + K) := by
  have hDpow : D ^ (K + K - 1) ≤ D ^ (K + K) :=
    Nat.pow_le_pow_right hD (Nat.sub_le _ _)
  have hKpow : K ≤ 2 ^ K := K.lt_two_pow_self.le
  calc
    8 * C * (K + K) * D *
        (D ^ (K + K - 1) * (((K + K) * D) ^ K))
        ≤ 8 * C * (K + K) * D *
            (D ^ (K + K) * (((K + K) * D) ^ K)) := by gcongr
    _ = (16 * C * D * K) * K ^ K * (2 * D * D * D) ^ K := by
      simp only [mul_pow, pow_add]
      ring
    _ ≤ (16 * C * D * (2 ^ K)) * K ^ K * (2 * D * D * D) ^ K := by
      gcongr
    _ = (16 * C * D * (4 * D * D * D) ^ K) * K ^ K := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
      simp only [mul_pow]
      ring
    _ < Nat.factorial K * K ^ K :=
      Nat.mul_lt_mul_of_pos_right hfac (Nat.pow_pos hK)
    _ ≤ Nat.factorial K * (K + 1) ^ K := by
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ K) K)
    _ ≤ Nat.factorial (K + K) := by
      simpa only using
        (Nat.factorial_mul_pow_le_factorial (m := K) (n := K))

/- ## Low-degree hosts and handshaking bounds -/

lemma q78 {V : Type*} [Finite V] {G H : SimpleGraph V} (hGH : G ≤ H) :
    q4 G ≤ q4 H := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  rw [q11, q11]
  exact Finset.card_le_card (SimpleGraph.edgeFinset_mono hGH)

/-- Delete every edge having an endpoint whose degree in `H` is greater than `D`. -/
def q20 {V : Type*} [Fintype V] (H : SimpleGraph V) (D : ℕ) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ H.degree u ≤ D ∧ H.degree v ≤ D
  symm.symm _u _v h := ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless.irrefl _u h := h.1.ne rfl

lemma q81 {V : Type*} [Fintype V] (H : SimpleGraph V) (D : ℕ) :
    q20 H D ≤ H := fun _ _ h ↦ h.1

lemma q70 {V : Type*} [Fintype V] (H : SimpleGraph V) (D : ℕ) :
    (q20 H D).maxDegree ≤ D := by
  apply (q20 H D).maxDegree_le_of_forall_degree_le D
  intro v
  by_cases hv : H.degree v ≤ D
  · have hsub : (q20 H D).neighborFinset v ⊆ H.neighborFinset v := by
      intro w hw
      have hw' : (q20 H D).Adj v w := by simpa using hw
      simpa using hw'.1
    exact (Finset.card_le_card hsub).trans hv
  · have hempty : (q20 H D).neighborFinset v = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      have hw' : (q20 H D).Adj v w := by simpa using hw
      exact hv hw'.2.1
    simp [← SimpleGraph.card_neighborFinset_eq_degree, hempty]

/-- The vertices deleted when passing to `q20`. -/
def q0 {V : Type*} [Fintype V] (H : SimpleGraph V) (D : ℕ) : Finset V :=
  Finset.univ.filter fun v ↦ D < H.degree v

lemma q23 {V : Type*} [Fintype V] (H : SimpleGraph V) (D : ℕ) (v : V) :
    v ∈ q0 H D ↔ D < H.degree v := by simp [q0]

/-- Handshaking bounds the number of vertices of degree greater than `D`. -/
lemma q63 {V : Type*} [Fintype V]
    (H : SimpleGraph V) (D : ℕ) :
    D * (q0 H D).card ≤ 2 * q4 H := by
  classical
  rw [q11]
  calc
    D * (q0 H D).card = ∑ _v ∈ q0 H D, D := by
      simp [Nat.mul_comm]
    _ ≤ ∑ v ∈ q0 H D, H.degree v := by
      apply Finset.sum_le_sum
      intro v hv
      exact (q23 H D v).mp hv |>.le
    _ ≤ ∑ v : V, H.degree v := by
      apply Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges

lemma q46 {V : Type*} [Fintype V] (H : SimpleGraph V) :
    H.support.toFinset.card ≤ 2 * q4 H := by
  classical
  rw [q11]
  calc
    H.support.toFinset.card = ∑ _v ∈ H.support, 1 := by simp
    _ ≤ ∑ v ∈ H.support, H.degree v := by
      apply Finset.sum_le_sum
      intro v hv
      exact (H.degree_pos_iff_mem_support v).mpr (by simpa using hv)
    _ = 2 * H.edgeFinset.card := H.sum_degrees_support_eq_twice_card_edges

/- ## Incidences between components and possible roots -/

def q41 (K : ℕ) (hK : 0 < K) : Fin (K + K) := ⟨1, by omega⟩

lemma q44 {V : Type*} [Fintype V]
    {K : ℕ} {hK : 0 < K} {Q : SimpleGraph V} {v : V}
    {σ : Equiv.Perm (Fin (K + K))}
    (h : Nonempty (q2 K hK Q v σ)) : v ∈ Q.support := by
  obtain ⟨f⟩ := h
  have hadjSource :
      (q3 K σ).Adj (q12 K hK) (q41 K hK) := by
    left
    rw [SimpleGraph.pathGraph_adj]
    left
    rfl
  have hadj := f.1.toHom.map_rel' hadjSource
  change Q.Adj (f.1 (q12 K hK)) (f.1 (q41 K hK)) at hadj
  rw [f.2] at hadj
  exact hadj.mem_support_left

/-- Possible root images for one fixed component. -/
def q13 {V : Type*} [Fintype V] (K : ℕ) (hK : 0 < K)
    (Q : SimpleGraph V) (σ : Equiv.Perm (Fin (K + K))) :=
  {v : V // Nonempty (q2 K hK Q v σ)}

noncomputable instance componentRootFintype {V : Type*} [Fintype V]
    (K : ℕ) (hK : 0 < K) (Q : SimpleGraph V)
    (σ : Equiv.Perm (Fin (K + K))) : Fintype (q13 K hK Q σ) :=
  inferInstanceAs (Fintype {v : V // Nonempty (q2 K hK Q v σ)})

/-- Swap the order of summation in the component/root incidence relation. -/
noncomputable def q75 {V : Type*} [Fintype V]
    (K : ℕ) (hK : 0 < K) (Q : SimpleGraph V) :
    (Σ σ : Equiv.Perm (Fin (K + K)), q13 K hK Q σ) ≃
      (Σ v : Q.support, q9 K hK Q v.1) where
  toFun x :=
    ⟨⟨x.2.1, q44 x.2.2⟩, ⟨x.1, x.2.2⟩⟩
  invFun x := ⟨x.2.1, ⟨x.1.1, x.2.2⟩⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

lemma q71 {V : Type*} [Fintype V]
    (K : ℕ) (hK : 0 < K) (Q : SimpleGraph V) (D : ℕ)
    (hdeg : Q.maxDegree ≤ D) :
    Fintype.card (Σ σ : Equiv.Perm (Fin (K + K)), q13 K hK Q σ) ≤
      2 * q4 Q *
        (D ^ (K + K - 1) * (((K + K) * D) ^ K)) := by
  let r := D ^ (K + K - 1) * (((K + K) * D) ^ K)
  calc
    Fintype.card (Σ σ : Equiv.Perm (Fin (K + K)), q13 K hK Q σ) =
        Fintype.card (Σ v : Q.support, q9 K hK Q v.1) :=
      Fintype.card_congr (q75 K hK Q)
    _ = ∑ v : Q.support, Fintype.card (q9 K hK Q v.1) := by
      rw [Fintype.card_sigma]
    _ ≤ ∑ _v : Q.support, r := by
      apply Finset.sum_le_sum
      intro v _
      exact q61 K hK Q D hdeg v.1
    _ = Fintype.card Q.support * r := by simp [Nat.mul_comm]
    _ ≤ (2 * q4 Q) * r := by
      apply Nat.mul_le_mul_right r
      simpa only [Set.toFinset_card] using q46 Q
    _ = 2 * q4 Q *
        (D ^ (K + K - 1) * (((K + K) * D) ^ K)) := rfl

lemma q50 {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℕ) (S : ℕ) (h : ∑ a, f a ≤ S) :
    ∃ a : α, Fintype.card α * f a ≤ S := by
  by_contra! hn
  have hlt : (∑ _a : α, S) < ∑ a : α, Fintype.card α * f a := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro a _
    exact hn a
  have hlt' : Fintype.card α * S < Fintype.card α * ∑ a : α, f a := by
    simpa [Finset.mul_sum] using hlt
  have hle : Fintype.card α * ∑ a : α, f a ≤ Fintype.card α * S :=
    Nat.mul_le_mul_left _ h
  omega

/-- Some component has few possible roots in the low-degree graph. -/
lemma q45 {V : Type*} [Fintype V]
    (K : ℕ) (hK : 0 < K) (Q : SimpleGraph V) (D : ℕ)
    (hdeg : Q.maxDegree ≤ D) :
    ∃ σ : Equiv.Perm (Fin (K + K)),
      Nat.factorial (K + K) * Fintype.card (q13 K hK Q σ) ≤
        2 * q4 Q *
          (D ^ (K + K - 1) * (((K + K) * D) ^ K)) := by
  have hsum :
      (∑ σ : Equiv.Perm (Fin (K + K)), Fintype.card (q13 K hK Q σ)) ≤
        2 * q4 Q *
          (D ^ (K + K - 1) * (((K + K) * D) ^ K)) := by
    rw [← Fintype.card_sigma]
    exact q71 K hK Q D hdeg
  obtain ⟨σ, hσ⟩ := q50
    (fun σ : Equiv.Perm (Fin (K + K)) ↦ Fintype.card (q13 K hK Q σ)) _ hsum
  refine ⟨σ, ?_⟩
  simpa only [Fintype.card_perm, Fintype.card_fin] using hσ

/- ## The adversarial colouring -/

/-- The vertices which can be images of the root of component `σ`. -/
noncomputable def q15 {V : Type*} [Fintype V]
    (K : ℕ) (hK : 0 < K) (Q : SimpleGraph V)
    (σ : Equiv.Perm (Fin (K + K))) : Finset V :=
  Finset.univ.filter fun v ↦ Nonempty (q2 K hK Q v σ)

@[simp] lemma q67 {V : Type*} [Fintype V]
    (K : ℕ) (hK : 0 < K) (Q : SimpleGraph V)
    (σ : Equiv.Perm (Fin (K + K))) (v : V) :
    v ∈ q15 K hK Q σ ↔
      Nonempty (q2 K hK Q v σ) := by
  simp [q15]

lemma q65 {V : Type*} [Fintype V]
    (K : ℕ) (hK : 0 < K) (Q : SimpleGraph V)
    (σ : Equiv.Perm (Fin (K + K))) :
    (q15 K hK Q σ).card = Fintype.card (q13 K hK Q σ) := by
  symm
  exact Fintype.card_subtype _

/-- Keep precisely the edges of `H` incident with `A`. -/
def q39 {V : Type*} (H : SimpleGraph V) (A : Set V) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ (u ∈ A ∨ v ∈ A)
  symm.symm _u _v h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _u h := h.1.ne rfl

lemma q76 {V : Type*} (H : SimpleGraph V) (A : Set V) :
    q39 H A ≤ H := fun _ _ h ↦ h.1

/-- Red consists of all host edges incident with a high-degree vertex or a possible
root of the selected component. -/
def q6 {V : Type*} [Fintype V] (H : SimpleGraph V) (D : ℕ) (A : Finset V) :
    SimpleGraph V :=
  q39 H (↑(q0 H D ∪ A) : Set V)

lemma q80 {V : Type*} [Fintype V] (H : SimpleGraph V) (D : ℕ) (A : Finset V) :
    q6 H D A ≤ H := q76 _ _

lemma q25 {V : Type*} [Fintype V] (H : SimpleGraph V) (D : ℕ)
    (A : Finset V) {u v : V} :
    (q6 H D A).Adj u v ↔ H.Adj u v ∧
      (D < H.degree u ∨ u ∈ A ∨ D < H.degree v ∨ v ∈ A) := by
  simp only [q6, q39, Finset.mem_coe,
    Finset.mem_union, q23]
  tauto

lemma q77 {V : Type*} [Fintype V]
    (H : SimpleGraph V) (D : ℕ) (A : Finset V) :
    H \ q6 H D A ≤ q20 H D := by
  intro u v huv
  rw [SimpleGraph.sdiff_adj] at huv
  refine ⟨huv.1, ?_, ?_⟩
  · apply Nat.le_of_not_lt
    intro hu
    exact huv.2 ((q25 H D A).mpr ⟨huv.1, Or.inl hu⟩)
  · apply Nat.le_of_not_lt
    intro hv
    exact huv.2 ((q25 H D A).mpr ⟨huv.1, Or.inr (Or.inr (Or.inl hv))⟩)

/-- The canonical copy of one labelled component in the disjoint union. -/
def q73 (K : ℕ) (σ : Equiv.Perm (Fin (K + K))) :
    (q3 K σ).Copy (targetGraph K) :=
  ⟨⟨fun i ↦ (σ, i), by
      intro u v huv
      exact ⟨rfl, huv⟩⟩, by
    intro u v h
    exact congr_arg Prod.snd h⟩

/-- Blue cannot contain the selected component, hence cannot contain the whole target. -/
lemma q51 {V : Type*} [Fintype V]
    (K : ℕ) (hK : 0 < K) (H : SimpleGraph V) (D : ℕ)
    (σ : Equiv.Perm (Fin (K + K)))
    (Q : SimpleGraph V) (hQ : Q = q20 H D)
    (A : Finset V) (hA : A = q15 K hK Q σ) :
    ¬ targetGraph K ⊑ (H \ q6 H D A) := by
  rintro ⟨f⟩
  let pBlue : (q3 K σ).Copy (H \ q6 H D A) :=
    f.comp (q73 K σ)
  let pLow : (q3 K σ).Copy (q20 H D) :=
    (SimpleGraph.Copy.ofLE _ _ (q77 H D A)).comp pBlue
  let v := pLow (q12 K hK)
  have hrootQ : Nonempty (q2 K hK Q v σ) := by
    subst Q
    exact ⟨⟨pLow, rfl⟩⟩
  have hvA : v ∈ A := by
    subst A
    exact (q67 K hK Q σ v).mpr hrootQ
  have hadjSource :
      (q3 K σ).Adj (q12 K hK) (q41 K hK) := by
    left
    rw [SimpleGraph.pathGraph_adj]
    left
    rfl
  have hblue := pBlue.toHom.map_rel' hadjSource
  rw [SimpleGraph.sdiff_adj] at hblue
  apply hblue.2
  apply (q25 H D A).mpr
  refine ⟨hblue.1, Or.inr (Or.inl ?_)⟩
  exact hvA

/- ## A red copy would force too many high-degree vertices -/

def q10 {V : Type*} [Fintype V] (K : ℕ) (H : SimpleGraph V) (D : ℕ)
    (A : Finset V) (f : (targetGraph K).Copy (q6 H D A)) :=
  {σ : Equiv.Perm (Fin (K + K)) // ∃ i : Fin K,
    f (σ, σ (Fin.castAdd K i)) ∉ q0 H D ∧
    f (σ, σ (Fin.natAdd K i)) ∉ q0 H D}

noncomputable instance badComponentFintype {V : Type*} [Fintype V]
    (K : ℕ) (H : SimpleGraph V) (D : ℕ) (A : Finset V)
    (f : (targetGraph K).Copy (q6 H D A)) :
    Fintype (q10 K H D A f) :=
  inferInstanceAs (Fintype {σ : Equiv.Perm (Fin (K + K)) // ∃ i : Fin K,
    f (σ, σ (Fin.castAdd K i)) ∉ q0 H D ∧
    f (σ, σ (Fin.natAdd K i)) ∉ q0 H D})

noncomputable def q27 {V : Type*} [Fintype V]
    {K : ℕ} {H : SimpleGraph V} {D : ℕ} {A : Finset V}
    {f : (targetGraph K).Copy (q6 H D A)}
    (σ : q10 K H D A f) : Fin K := Classical.choose σ.2

lemma q37 {V : Type*} [Fintype V]
    {K : ℕ} {H : SimpleGraph V} {D : ℕ} {A : Finset V}
    {f : (targetGraph K).Copy (q6 H D A)}
    (σ : q10 K H D A f) :
    f (σ.1, σ.1 (Fin.castAdd K (q27 σ))) ∉ q0 H D ∧
    f (σ.1, σ.1 (Fin.natAdd K (q27 σ))) ∉ q0 H D :=
  Classical.choose_spec σ.2

noncomputable def q18 {V : Type*} [Fintype V]
    {K : ℕ} {H : SimpleGraph V} {D : ℕ} {A : Finset V}
    {f : (targetGraph K).Copy (q6 H D A)}
    (σ : q10 K H D A f) :
    Equiv.Perm (Fin (K + K)) × Fin (K + K) :=
  let i := q27 σ
  let left := (σ.1, σ.1 (Fin.castAdd K i))
  let right := (σ.1, σ.1 (Fin.natAdd K i))
  if f left ∈ A then left else right

@[simp] lemma q38 {V : Type*} [Fintype V]
    {K : ℕ} {H : SimpleGraph V} {D : ℕ} {A : Finset V}
    {f : (targetGraph K).Copy (q6 H D A)}
    (σ : q10 K H D A f) : (q18 σ).1 = σ.1 := by
  simp only [q18]
  split_ifs <;> rfl

lemma q62 {V : Type*} [Fintype V]
    {K : ℕ} {H : SimpleGraph V} {D : ℕ} {A : Finset V}
    {f : (targetGraph K).Copy (q6 H D A)}
    (σ : q10 K H D A f) : f (q18 σ) ∈ A := by
  let i := q27 σ
  let left : Equiv.Perm (Fin (K + K)) × Fin (K + K) :=
    (σ.1, σ.1 (Fin.castAdd K i))
  let right : Equiv.Perm (Fin (K + K)) × Fin (K + K) :=
    (σ.1, σ.1 (Fin.natAdd K i))
  have hadjSource : (targetGraph K).Adj left right := by
    refine ⟨rfl, Or.inr ?_⟩
    exact q24.mpr (Or.inl ⟨i, rfl, rfl⟩)
  have hred := f.toHom.map_rel' hadjSource
  have hcases := (q25 H D A).mp hred |>.2
  have hnleft : ¬D < H.degree (f left) := by
    simpa only [← q23 H D] using (q37 σ).1
  have hnright : ¬D < H.degree (f right) := by
    simpa only [← q23 H D] using (q37 σ).2
  change f (if f left ∈ A then left else right) ∈ A
  split_ifs with hleft
  · exact hleft
  · tauto

/-- A bad component chooses a distinct possible-root vertex in `A`. -/
noncomputable def q36 {V : Type*} [Fintype V]
    (K : ℕ) (H : SimpleGraph V) (D : ℕ) (A : Finset V)
    (f : (targetGraph K).Copy (q6 H D A)) :
    q10 K H D A f ↪ A where
  toFun σ := ⟨f (q18 σ), q62 σ⟩
  inj' := by
    intro σ τ h
    apply Subtype.ext
    have himage : f (q18 σ) = f (q18 τ) :=
      congr_arg Subtype.val h
    have hsource := f.injective himage
    exact (q38 σ).symm.trans
      ((congr_arg Prod.fst hsource).trans (q38 τ))

def q8 {V : Type*} [Fintype V] (K : ℕ) (H : SimpleGraph V) (D : ℕ)
    (A : Finset V) (f : (targetGraph K).Copy (q6 H D A)) :=
  {σ : Equiv.Perm (Fin (K + K)) // ¬∃ i : Fin K,
    f (σ, σ (Fin.castAdd K i)) ∉ q0 H D ∧
    f (σ, σ (Fin.natAdd K i)) ∉ q0 H D}

noncomputable instance goodComponentFintype {V : Type*} [Fintype V]
    (K : ℕ) (H : SimpleGraph V) (D : ℕ) (A : Finset V)
    (f : (targetGraph K).Copy (q6 H D A)) :
    Fintype (q8 K H D A f) :=
  inferInstanceAs (Fintype {σ : Equiv.Perm (Fin (K + K)) // ¬∃ i : Fin K,
    f (σ, σ (Fin.castAdd K i)) ∉ q0 H D ∧
    f (σ, σ (Fin.natAdd K i)) ∉ q0 H D})

lemma q54 {V : Type*} [Fintype V]
    {K : ℕ} {H : SimpleGraph V} {D : ℕ} {A : Finset V}
    {f : (targetGraph K).Copy (q6 H D A)}
    (σ : q8 K H D A f) (i : Fin K) :
    f (σ.1, σ.1 (Fin.castAdd K i)) ∈ q0 H D ∨
    f (σ.1, σ.1 (Fin.natAdd K i)) ∈ q0 H D := by
  by_contra hn
  rw [not_or] at hn
  exact σ.2 ⟨i, hn.1, hn.2⟩

noncomputable def q17 {V : Type*} [Fintype V]
    {K : ℕ} {H : SimpleGraph V} {D : ℕ} {A : Finset V}
    {f : (targetGraph K).Copy (q6 H D A)}
    (x : q8 K H D A f × Fin K) :
    Equiv.Perm (Fin (K + K)) × Fin (K + K) :=
  let σ := x.1.1
  let i := x.2
  let left := (σ, σ (Fin.castAdd K i))
  let right := (σ, σ (Fin.natAdd K i))
  if f left ∈ q0 H D then left else right

@[simp] lemma q22 {V : Type*} [Fintype V]
    {K : ℕ} {H : SimpleGraph V} {D : ℕ} {A : Finset V}
    {f : (targetGraph K).Copy (q6 H D A)}
    (x : q8 K H D A f × Fin K) :
    (q17 x).1 = x.1.1 := by
  simp only [q17]
  split_ifs <;> rfl

lemma q64 {V : Type*} [Fintype V]
    {K : ℕ} {H : SimpleGraph V} {D : ℕ} {A : Finset V}
    {f : (targetGraph K).Copy (q6 H D A)}
    (x : q8 K H D A f × Fin K) :
    f (q17 x) ∈ q0 H D := by
  change f (if f (x.1.1, x.1.1 (Fin.castAdd K x.2)) ∈ q0 H D then
      (x.1.1, x.1.1 (Fin.castAdd K x.2))
    else (x.1.1, x.1.1 (Fin.natAdd K x.2))) ∈ q0 H D
  split_ifs with h
  · exact h
  · exact (q54 x.1 x.2).resolve_left h

/-- Distinct matching edges in distinct good components force distinct high vertices. -/
noncomputable def q43 {V : Type*} [Fintype V]
    (K : ℕ) (H : SimpleGraph V) (D : ℕ) (A : Finset V)
    (f : (targetGraph K).Copy (q6 H D A)) :
    q8 K H D A f × Fin K ↪ q0 H D where
  toFun x := ⟨f (q17 x), q64 x⟩
  inj' := by
    intro x y h
    have himage : f (q17 x) = f (q17 y) := congr_arg Subtype.val h
    have hsource := f.injective himage
    apply Prod.ext
    · apply Subtype.ext
      exact (q22 x).symm.trans
        ((congr_arg Prod.fst hsource).trans (q22 y))
    · apply Fin.ext
      have hσ : x.1.1 = y.1.1 :=
        (q22 x).symm.trans
          ((congr_arg Prod.fst hsource).trans (q22 y))
      have hpos := congr_arg Prod.snd hsource
      simp only [q17] at hpos
      rw [← hσ] at hpos
      split_ifs at hpos
      all_goals
        have hp := x.1.1.injective hpos
        have hv := congr_arg Fin.val hp
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
        omega

lemma q60 {V : Type*} [Fintype V]
    (K : ℕ) (hK : 0 < K) (H : SimpleGraph V) (D : ℕ) (A : Finset V)
    (f : (targetGraph K).Copy (q6 H D A))
    (hsmall : 4 * A.card < Nat.factorial (K + K)) :
    Nat.factorial (K + K) * K < 2 * (q0 H D).card := by
  have hbad : Fintype.card (q10 K H D A f) ≤ A.card :=
    by
      simpa only [Fintype.card_coe] using
        Fintype.card_le_of_injective (q36 K H D A f)
          (q36 K H D A f).injective
  have hbad4 : 4 * Fintype.card (q10 K H D A f) <
      Nat.factorial (K + K) := (Nat.mul_le_mul_left 4 hbad).trans_lt hsmall
  have hgood : Fintype.card (q8 K H D A f) =
      Nat.factorial (K + K) - Fintype.card (q10 K H D A f) := by
    change Fintype.card {σ : Equiv.Perm (Fin (K + K)) // ¬∃ i : Fin K,
        f (σ, σ (Fin.castAdd K i)) ∉ q0 H D ∧
        f (σ, σ (Fin.natAdd K i)) ∉ q0 H D} =
      Nat.factorial (K + K) -
        Fintype.card {σ : Equiv.Perm (Fin (K + K)) // ∃ i : Fin K,
          f (σ, σ (Fin.castAdd K i)) ∉ q0 H D ∧
          f (σ, σ (Fin.natAdd K i)) ∉ q0 H D}
    rw [Fintype.card_subtype_compl, Fintype.card_perm, Fintype.card_fin]
  have hgoodHalf : Nat.factorial (K + K) <
      2 * Fintype.card (q8 K H D A f) := by
    have hbadle : Fintype.card (q10 K H D A f) ≤
        Nat.factorial (K + K) := by
      change Fintype.card {σ : Equiv.Perm (Fin (K + K)) // ∃ i : Fin K,
          f (σ, σ (Fin.castAdd K i)) ∉ q0 H D ∧
          f (σ, σ (Fin.natAdd K i)) ∉ q0 H D} ≤ Nat.factorial (K + K)
      simpa only [Fintype.card_perm, Fintype.card_fin] using
        Fintype.card_subtype_le (fun σ : Equiv.Perm (Fin (K + K)) ↦
          ∃ i : Fin K,
            f (σ, σ (Fin.castAdd K i)) ∉ q0 H D ∧
            f (σ, σ (Fin.natAdd K i)) ∉ q0 H D)
    omega
  have hforce : Fintype.card (q8 K H D A f) * K ≤
      (q0 H D).card := by
    simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using
      Fintype.card_le_of_injective (q43 K H D A f)
        (q43 K H D A f).injective
  calc
    Nat.factorial (K + K) * K <
        (2 * Fintype.card (q8 K H D A f)) * K :=
      Nat.mul_lt_mul_of_pos_right hgoodHalf hK
    _ = 2 * (Fintype.card (q8 K H D A f) * K) := by ring
    _ ≤ 2 * (q0 H D).card := Nat.mul_le_mul_left 2 hforce

/- ## No sparse host is Ramsey for the constructed target -/

theorem q40 {V : Type*} [Finite V]
    (C K : ℕ) (hK : 0 < K)
    (hmargin :
      let D := 16 * (C + 1)
      8 * C * (K + K) * D *
          (D ^ (K + K - 1) * (((K + K) * D) ^ K)) < Nat.factorial (K + K))
    (H : SimpleGraph V)
    (hedges : q4 H ≤
      C * Fintype.card (Equiv.Perm (Fin (K + K)) × Fin (K + K))) :
    ¬ q26 H (targetGraph K) := by
  let _ : Fintype V := Fintype.ofFinite V
  let D := 16 * (C + 1)
  let Q := q20 H D
  let r := D ^ (K + K - 1) * (((K + K) * D) ^ K)
  have hQdeg : Q.maxDegree ≤ D := by
    exact q70 H D
  obtain ⟨σ, hσ⟩ := q45 K hK Q D hQdeg
  let A := q15 K hK Q σ
  have hAcard : A.card ≤ 2 * C * (K + K) * r := by
    have hQedges : q4 Q ≤ q4 H := by
      exact q78 (by exact (q81 H D))
    have htargetCard :
        Fintype.card (Equiv.Perm (Fin (K + K)) × Fin (K + K)) =
          Nat.factorial (K + K) * (K + K) := targetGraph_card K
    have hprod : Nat.factorial (K + K) * A.card ≤
        Nat.factorial (K + K) * (2 * C * (K + K) * r) := by
      calc
        Nat.factorial (K + K) * A.card =
            Nat.factorial (K + K) * Fintype.card (q13 K hK Q σ) := by
          rw [q65]
        _ ≤ 2 * q4 Q * r := hσ
        _ ≤ 2 * q4 H * r := by gcongr
        _ ≤ 2 * (C * (Nat.factorial (K + K) * (K + K))) * r := by
          rw [← htargetCard]
          gcongr
        _ = Nat.factorial (K + K) * (2 * C * (K + K) * r) := by ring
    exact le_of_mul_le_mul_left hprod (Nat.factorial_pos _)
  have hAsmall : 4 * A.card < Nat.factorial (K + K) := by
    calc
      4 * A.card ≤ 4 * (2 * C * (K + K) * r) := Nat.mul_le_mul_left 4 hAcard
      _ = 8 * C * (K + K) * r := by ring
      _ ≤ 8 * C * (K + K) * D * r := by
        have hDone : 1 ≤ D := by dsimp [D]; omega
        calc
          8 * C * (K + K) * r ≤ (8 * C * (K + K) * r) * D :=
            Nat.le_mul_of_pos_right _ (by omega)
          _ = 8 * C * (K + K) * D * r := by ring
      _ < Nat.factorial (K + K) := by
        simpa only [D, r] using hmargin
  let R := q6 H D A
  have hRle : R ≤ H := q80 H D A
  have hblue : ¬targetGraph K ⊑ H \ R := by
    exact q51 K hK H D σ Q rfl A rfl
  have hred : ¬targetGraph K ⊑ R := by
    rintro ⟨f⟩
    have hforce : Nat.factorial (K + K) * K < 2 * (q0 H D).card :=
      q60 K hK H D A f hAsmall
    have hhand : D * (q0 H D).card ≤ 2 * q4 H :=
      q63 H D
    have hupper : 2 * D * (q0 H D).card ≤
        8 * C * (Nat.factorial (K + K) * K) := by
      calc
        2 * D * (q0 H D).card =
            2 * (D * (q0 H D).card) := by ring
        _ ≤ 2 * (2 * q4 H) := Nat.mul_le_mul_left 2 hhand
        _ ≤ 2 * (2 * (C *
            Fintype.card (Equiv.Perm (Fin (K + K)) × Fin (K + K)))) := by
          gcongr
        _ = 8 * C * (Nat.factorial (K + K) * K) := by
          rw [targetGraph_card]
          ring
    have hforcedD : D * (Nat.factorial (K + K) * K) <
        2 * D * (q0 H D).card := by
      calc
        D * (Nat.factorial (K + K) * K) < D * (2 * (q0 H D).card) :=
          Nat.mul_lt_mul_of_pos_left hforce (by simp [D])
        _ = 2 * D * (q0 H D).card := by ring
    have hDC : 8 * C < D := by simp [D]; omega
    have hpositive : 0 < Nat.factorial (K + K) * K :=
      Nat.mul_pos (Nat.factorial_pos _) hK
    have : 8 * C * (Nat.factorial (K + K) * K) <
        D * (Nat.factorial (K + K) * K) :=
      Nat.mul_lt_mul_of_pos_right hDC hpositive
    omega
  intro hRamsey
  exact (hRamsey R hRle).elim hred hblue

theorem target_sizeRamsey_lower_bound (C K : ℕ) (hK : 0 < K)
    (hmargin :
      let D := 16 * (C + 1)
      8 * C * (K + K) * D *
          (D ^ (K + K - 1) * (((K + K) * D) ^ K)) < Nat.factorial (K + K)) :
    C * Fintype.card (Equiv.Perm (Fin (K + K)) × Fin (K + K)) <
      q16 (targetGraph K) := by
  by_contra hn
  have hle : q16 (targetGraph K) ≤
      C * Fintype.card (Equiv.Perm (Fin (K + K)) × Fin (K + K)) :=
    Nat.le_of_not_gt hn
  obtain ⟨N, H, hRamsey, hcount⟩ := q69 (targetGraph K)
  have hnot := q40 C K hK hmargin H (by
    simpa only [hcount] using hle)
  exact hnot hRamsey

end OMA.RS
end
namespace OMA.RS
open scoped Classical
open SimpleGraph Filter Real

lemma size_on_fin {W : Type*} [Fintype W] (G : SimpleGraph W) {n : Nat}
    (hn : Fintype.card W=n) : q16 G ≤ sizeRamsey (G.overFin hn) (G.overFin hn) := by
  classical
  let T := G.overFin hn
  let S : Set Nat := {m | ∃ (k : Nat) (H : SimpleGraph (Fin k)), H.edgeSet.ncard=m ∧ q26 H T}
  have hs : S.Nonempty := by
    obtain ⟨k,H,hH⟩ := q42 T
    exact ⟨_,k,H,rfl,hH⟩
  have hm := Nat.sInf_mem hs
  obtain ⟨k,H,hcard,ram⟩ := hm
  have hram : q26 H G := by
    intro R hr
    exact (ram R hr).imp ((G.overFinIso hn).isContained.trans) ((G.overFinIso hn).isContained.trans)
  have h := q48 G hram
  change q16 G ≤ sInf S
  rw [←hcard]
  simpa only [q4,Nat.card_eq_fintype_card,Set.fintypeCard_eq_ncard] using h

/-- An explicit half-size makes the factorial margin quantitative in the proposed
linear constant t. -/
lemma quantitative_margin (t : Nat) (ht : 32 ≤ t) :
    let L := t^16
    let K := L+L
    let D := 16*(t+1)
    8*t*(K+K)*D*(D^(K+K-1)*(((K+K)*D)^K)) < (K+K).factorial := by
  let D := 16*(t+1)
  let L := t^16
  let B := 4*D*D*D
  have ht0 : 0<t := by omega
  have hL : 0<L := by dsimp [L]; positivity
  have hD : 0<D := by dsimp [D]; positivity
  have hD' : D≤t^2 := by
    dsimp [D]
    nlinarith [Nat.mul_le_mul (show 16≤t by omega) (show t+1≤2*t by omega),
      Nat.mul_le_mul_left t ht]
  have hB : B ≤ t^7 := by
    calc B ≤ t*t^2*t^2*t^2 := by dsimp [B]; gcongr <;> omega
         _ = _ := by ring
  have hb2 : B^2 ≤ L := by
    calc B^2 ≤ (t^7)^2 := by gcongr
         _ = t^14 := by ring
         _ ≤ t^16 := Nat.pow_le_pow_right ht0 (by decide)
  have hcoeff : 16*t*D ≤ L.factorial := by
    calc 16*t*D ≤ t*t*t^2 := by gcongr <;> omega
         _ = t^4 := by ring
         _ ≤ L := Nat.pow_le_pow_right ht0 (by decide)
         _ ≤ L.factorial := Nat.self_le_factorial L
  apply q74 (K:=L+L) (D:=D) (by omega) hD
  change 16*t*D*B^(L+L) < (L+L).factorial
  calc 16*t*D*B^(L+L) = 16*t*D*(B^2)^L := by rw [← pow_mul,two_mul]
       _ ≤ L.factorial*(B^2)^L := Nat.mul_le_mul_right _ hcoeff
       _ < L.factorial*(L+1)^L := Nat.mul_lt_mul_of_pos_left
         (Nat.pow_lt_pow_left (by omega) (by omega)) (Nat.factorial_pos _)
       _ ≤ _ := Nat.factorial_mul_pow_le_factorial

lemma log_size_bound (t : Nat) (ht : 32 ≤ t) :
    let L := t^16
    let k := (L+L)+(L+L)
    Real.log (↑(k.factorial*k) : ℝ) ^ ((36:ℝ)⁻¹) ≤ t := by
  let L := t^16
  let k := (L+L)+(L+L)
  change Real.log (↑(k.factorial*k) : ℝ) ^ ((36:ℝ)⁻¹) ≤ t
  have ht0 : 0<t := by omega
  have hl : 0<L := by dsimp [L]; positivity
  have hk : 0<k := by dsimp [k]; omega
  have hkbound : k+1 ≤ t^18 := by
    calc k+1 ≤ 5*t^16 := by dsimp [k,L]; omega
         _ ≤ t*t^16 := Nat.mul_le_mul_right _ (by omega)
         _ = t^17 := by ring
         _ ≤ t^18 := Nat.pow_le_pow_right ht0 (by decide)
  have hnk : k.factorial*k ≤ k^(k+1) := by
    rw [pow_succ]; exact Nat.mul_le_mul_right _ (Nat.factorial_le_pow k)
  have hpos : 0 < k.factorial*k := Nat.mul_pos (Nat.factorial_pos _) hk
  have hlog : Real.log (↑(k.factorial*k) : ℝ) ≤ (t:ℝ)^36 := by
    calc Real.log (↑(k.factorial*k) : ℝ) ≤ Real.log ((k:ℝ)^(k+1)) :=
           Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hnk)
         _ = ((k+1:Nat):ℝ)*Real.log k := Real.log_pow _ _
         _ ≤ ((k+1:Nat):ℝ)*(k:ℝ) := by
           gcongr; exact Real.log_le_self (by positivity)
         _ ≤ (t:ℝ)^18*(t:ℝ)^18 := by
           gcongr
           · exact_mod_cast hkbound
           · exact_mod_cast (by omega : k ≤ t^18)
         _ = _ := by ring
  calc _ ≤ ((t:ℝ)^36)^((36:ℝ)⁻¹) := Real.rpow_le_rpow
             (Real.log_nonneg (by exact_mod_cast hpos)) hlog (by positivity)
       _ = _ := Real.pow_rpow_inv_natCast (n:=36) (by positivity) (by decide)

end OMA.RS

open OMA.RS Filter SimpleGraph

theorem OMA.solution : type_of% @Erdos559.erdos_559.variants.rodl_szemeredi := by
  classical
  refine ⟨(36:ℝ)⁻¹,by positivity,1,by norm_num,?_⟩
  rw [frequently_atTop]
  intro bound
  let t := max bound 32
  have ht : 32≤t := le_max_right _ _
  have ht0 : 0<t := by omega
  let L := t^16
  let K := L+L
  let k := K+K
  let n := k.factorial*k
  have hL : 0<L := by dsimp [L]; positivity
  have hK : 0<K := by dsimp [K]; omega
  have hkn : k≤n := by
    dsimp [n]; exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  have hsmall : t ≤ L := by
    simpa only [pow_one] using Nat.pow_le_pow_right (n:=t) ht0 (by decide : 1≤16)
  have htn : bound ≤ n := by
    have := le_max_left bound 32; dsimp [k,K] at hkn; omega
  have hc : Fintype.card (Equiv.Perm (Fin (K+K)) × Fin (K+K)) = n := targetGraph_card K
  let G := targetGraph K
  refine ⟨n,htn,G.overFin hc,?_,?_⟩
  · rw [←(G.overFinIso hc).maxDegree_eq]
    exact targetGraph_maxDegree_le_three _
  · have hn := target_sizeRamsey_lower_bound t K hK (quantitative_margin t ht)
    rw [hc] at hn
    have hreal : (t:ℝ)*n ≤ sizeRamsey (G.overFin hc) (G.overFin hc) := by
      exact_mod_cast (hn.le.trans (size_on_fin G hc))
    have hg : Real.log (n:ℝ) ^ ((36:ℝ)⁻¹) ≤ t := log_size_bound t ht
    rw [one_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_right hg (by positivity)).trans hreal

