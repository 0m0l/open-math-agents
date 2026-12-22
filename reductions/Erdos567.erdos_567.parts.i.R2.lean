-- Credit: @MBimrose
/-
Erdős 567 (part i): reduction R2 — the isolate-free case split at degeneracy two.

Target (upstream declaration): `Erdos567.erdos_567.parts.i : IsRamseySizeLinear Erdos567.Q3`,
i.e. `∃ c > 0, ∀ n (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], (∀ v, 0 < H.degree v) →
(graphRamsey Q3 H : ℝ) ≤ c * H.edgeSet.ncard`.

THE SPLIT.  `H1` (PROVED in this file) is the target restricted to the `2`-degenerate graphs, i.e.
to the graphs in which every nonempty vertex set spans a vertex of degree at most `2` inside it.
`H2` (retained, still open) is the target restricted to isolate-free graphs that have a nonempty
induced subgraph of minimum degree at least `3`.  For an isolate-free `H` on `n > 0` vertices
exactly one of the two hypotheses holds (`deg_two_iff_not_core` is pure logic: if every nonempty set
spans a vertex of internal degree `≤ 2` then no nonempty set has all internal degrees `≥ 3`, and
conversely), so `main` is an honest case distinction and reduces the target to `H2`.

WHY `H1` IS A REAL CASE.  `2`-degeneracy is not a bounded-degree condition: the class contains
every forest, every star `K_{1,t}` (unbounded maximum degree), every cactus, every theta graph,
every series-parallel graph, and every graph of treewidth `≤ 2`.  No bounded-degree theorem applies
to it, and the constant below is uniform in the family.  The proof is
  `Deg 2 → DO 2` (`degenerate_to_DO`: peel a vertex of internal degree `≤ 2` repeatedly),
  the greedy embedding `orderedDegenerate_greedy_embed` (`H` embeds in the complement of any graph
  of maximum degree `< D` once `|V H| + d·D ≤ N`),
  and the clique induction `degenerate_clique_bound`
  (`R(K_r, H) ≤ (r+1)·3^r·(|V H|+1)` for `2`-degenerate `H`, by induction on `r`: either all
  degrees are `< D_r` and the greedy embedding wins, or a vertex of degree `≥ D_r` has a
  neighbourhood on which the induction hypothesis for `r` produces `K_r`, and adding the vertex
  produces `K_{r+1}`).
With `K_8 ⊇ Q_3` at `r = 8` this gives `R(Q3, H) ≤ 9·3^8·(|V H|+1) = 59049·(|V H|+1)`, and for
isolate-free `H` we have `|V H| + 1 ≤ 4·e(H)`, so `R(Q3, H) ≤ 236196·e(H)` with
`236196 = 36·3^8 = 4·9·3^8`.

WHY `H2` IS STRICTLY SMALLER.  Its hypothesis class is disjoint from `H1`'s: it excludes every
`2`-degenerate graph — all forests, stars, cacti, theta and series-parallel graphs — and it keeps
only the graphs whose `3`-core is nonempty.  It is not vacuous (`K_4` and `K_{3,3}` have a
minimum-degree-`3` core) and it is not equivalent to the target (its hypothesis class is a proper
subclass and the file does not assume anything about the excluded families).

NOT THE FIRST-GRAPH QUESTION.  Erdős–Faudree–Rousseau–Schelp, "Ramsey size linear graphs",
Combin. Probab. Comput. 2 (1993) 389–399, Question 1 (p. 394) asks whether every graph `G` with
`e(S) ≤ 2·v(S) − 3` for all subgraphs `S` (which is implied by `G` being `2`-degenerate, with the usual small-subgraph convention; the converse
fails — `K_{3,3}` is `(2,3)`-sparse but `3`-degenerate) is Ramsey size linear,
i.e. whether `R(G, H) ≪ e(H)` for EVERY `H`.  That general question is untouched here.  What `H1`
proves is the one-`F` instance: with the second graph `H` restricted to the `2`-degenerate class and
the first graph fixed to `Q_3`, `R(Q3, H)` is linear in `e(H)`.  The `Q_3` target itself is not
covered: `Q_3` is `3`-regular, hence not `2`-degenerate.  Note however that `Q_3` does satisfy the weaker
`(2,3)`-sparsity hypothesis (`e = 12 ≤ 2·8 − 3 = 13`), so it is NOT outside the original question:
that question remains open for `Q_3`.

Bradač–Gishboliner–Sudakov, arXiv:2202.10388v2, §1 still record the general `2`-degenerate case as
out of reach.  The estimate `|V H| + 1 ≤ 4·e(H)` for isolate-free `H` is the standard
`2·e(H) = Σ_v deg(v) ≥ |V H|` together with `e(H) ≥ 1`.

No `sorry`, no `axiom` beyond `propext`, `Classical.choice`, `Quot.sound`, no `native_decide`.
-/
import FormalConjectures.ErdosProblems.«567»

open SimpleGraph

namespace OMA.R_Erdos567_erdos_567_parts_i_R2

private theorem peel (d n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    ∀ (k : ℕ) (S : Finset (Fin n)), S.card = k →
      (∀ T ⊆ S, T.Nonempty → ∃ v ∈ T, (T.filter (fun w => H.Adj v w)).card ≤ d) →
      ∃ o : Fin k → Fin n, Function.Injective o ∧ (∀ i, o i ∈ S) ∧
        (∀ i : Fin k,
          (Finset.univ.filter (fun j : Fin k => j.val < i.val ∧ H.Adj (o i) (o j))).card ≤ d) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro S hSk hS
    rcases Finset.eq_empty_or_nonempty S with rfl | hne
    · have hk : k = 0 := by simpa using hSk.symm
      subst hk
      exact ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
    · obtain ⟨v, hvS, hvdeg⟩ := hS S (fun _ a => a) hne
      have hS' : ∀ T ⊆ S.erase v, T.Nonempty →
          ∃ w ∈ T, (T.filter (fun x => H.Adj w x)).card ≤ d :=
        fun T hT hne' => hS T (hT.trans (Finset.erase_subset v S)) hne'
      have hcard' : (S.erase v).card < k := by
        have h1 : (S.erase v).card + 1 = S.card := Finset.card_erase_add_one hvS
        omega
      obtain ⟨o', hinj', hmem', hbnd'⟩ := ih (S.erase v).card hcard' (S.erase v) rfl hS'
      have hk : k = (S.erase v).card + 1 := by
        have h1 : (S.erase v).card + 1 = S.card := Finset.card_erase_add_one hvS
        omega
      subst hk
      -- the ordering: the old one, followed by the peeled vertex `v`
      have hinj : Function.Injective (Fin.snoc o' v : Fin ((S.erase v).card + 1) → Fin n) := by
        intro a b hab
        by_cases ha : a.val < (S.erase v).card
        · by_cases hb : b.val < (S.erase v).card
          · have ea : a = Fin.castSucc (⟨a.val, ha⟩ : Fin (S.erase v).card) := Fin.ext rfl
            have eb : b = Fin.castSucc (⟨b.val, hb⟩ : Fin (S.erase v).card) := Fin.ext rfl
            rw [ea, eb] at hab
            simp only [Fin.snoc_castSucc] at hab
            rw [ea, eb, hinj' hab]
          · have hb' : b.val = (S.erase v).card := by have := b.isLt; omega
            have ea : a = Fin.castSucc (⟨a.val, ha⟩ : Fin (S.erase v).card) := Fin.ext rfl
            have eb : b = Fin.last (S.erase v).card := Fin.ext hb'
            rw [ea, eb] at hab
            simp only [Fin.snoc_castSucc, Fin.snoc_last] at hab
            exact absurd hab (Finset.mem_erase.mp (hmem' ⟨a.val, ha⟩)).1
        · have ha' : a.val = (S.erase v).card := by have := a.isLt; omega
          have ea : a = Fin.last (S.erase v).card := Fin.ext ha'
          rw [ea] at hab
          simp only [Fin.snoc_last] at hab
          by_cases hb : b.val < (S.erase v).card
          · have eb : b = Fin.castSucc (⟨b.val, hb⟩ : Fin (S.erase v).card) := Fin.ext rfl
            rw [eb] at hab
            simp only [Fin.snoc_castSucc] at hab
            exact absurd hab.symm (Finset.mem_erase.mp (hmem' ⟨b.val, hb⟩)).1
          · have hb' : b.val = (S.erase v).card := by have := b.isLt; omega
            have eb : b = Fin.last (S.erase v).card := Fin.ext hb'
            rw [ea, eb]
      have hmem : ∀ i : Fin ((S.erase v).card + 1),
          (Fin.snoc o' v : Fin ((S.erase v).card + 1) → Fin n) i ∈ S := by
        intro i
        by_cases hi : i.val < (S.erase v).card
        · have ei : i = Fin.castSucc (⟨i.val, hi⟩ : Fin (S.erase v).card) := Fin.ext rfl
          rw [ei]
          simp only [Fin.snoc_castSucc]
          exact Finset.mem_of_subset (Finset.erase_subset v S) (hmem' ⟨i.val, hi⟩)
        · have hi' : i.val = (S.erase v).card := by have := i.isLt; omega
          have ei : i = Fin.last (S.erase v).card := Fin.ext hi'
          rw [ei]
          simp only [Fin.snoc_last]
          exact hvS
      have hbnd : ∀ i : Fin ((S.erase v).card + 1),
          (Finset.univ.filter (fun j : Fin ((S.erase v).card + 1) =>
            j.val < i.val ∧
              H.Adj ((Fin.snoc o' v : Fin ((S.erase v).card + 1) → Fin n) i)
                ((Fin.snoc o' v : Fin ((S.erase v).card + 1) → Fin n) j))).card ≤ d := by
        intro i
        by_cases hi : i.val < (S.erase v).card
        · -- a vertex that is not last: the set of earlier neighbours is unchanged
          obtain ⟨i₀, rfl⟩ : ∃ i₀ : Fin (S.erase v).card, i = Fin.castSucc i₀ :=
            ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
          have hkey : (Finset.univ.filter (fun j : Fin ((S.erase v).card + 1) =>
              j.val < (Fin.castSucc i₀).val ∧
                H.Adj ((Fin.snoc o' v : Fin ((S.erase v).card + 1) → Fin n) (Fin.castSucc i₀))
                  ((Fin.snoc o' v : Fin ((S.erase v).card + 1) → Fin n) j)))
              = (Finset.univ.filter (fun j : Fin (S.erase v).card =>
                  j.val < i₀.val ∧ H.Adj (o' i₀) (o' j))).image Fin.castSucc := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Fin.val_castSucc, Fin.snoc_castSucc]
            constructor
            · rintro ⟨hj, hadj⟩
              have hlt : j.val < (S.erase v).card := lt_trans hj i₀.isLt
              have ej : j = Fin.castSucc (⟨j.val, hlt⟩ : Fin (S.erase v).card) := Fin.ext rfl
              refine ⟨⟨j.val, hlt⟩, ⟨hj, ?_⟩, Fin.ext rfl⟩
              rw [ej] at hadj
              simpa only [Fin.snoc_castSucc] using hadj
            · rintro ⟨j₀, ⟨hj₀, hadj₀⟩, rfl⟩
              exact ⟨hj₀, by simpa only [Fin.snoc_castSucc] using hadj₀⟩
          rw [hkey, Finset.card_image_of_injective _ (Fin.castSucc_injective _)]
          exact hbnd' i₀
        · -- the last vertex: `v` and its neighbours inside `S`
          have hi' : i.val = (S.erase v).card := by have := i.isLt; omega
          obtain rfl : i = Fin.last (S.erase v).card := Fin.ext hi'
          simp only [Fin.val_last, Fin.snoc_last]
          refine le_trans (Finset.card_le_card_of_injOn
            (fun j : Fin ((S.erase v).card + 1) =>
              (Fin.snoc o' v : Fin ((S.erase v).card + 1) → Fin n) j) ?_ ?_) hvdeg
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            obtain ⟨hjlt, hadj⟩ := hj
            have ej : j = Fin.castSucc (⟨j.val, hjlt⟩ : Fin (S.erase v).card) := Fin.ext rfl
            rw [ej] at hadj
            simp only [Fin.snoc_castSucc] at hadj
            rw [ej]
            simp only [Fin.snoc_castSucc]
            exact ⟨Finset.mem_of_subset (Finset.erase_subset v S) (hmem' ⟨j.val, hjlt⟩), hadj⟩
          · intro j₁ _ j₂ _ h
            exact hinj h
      exact ⟨Fin.snoc o' v, hinj, hmem, hbnd⟩

/-- The peeling form of `d`-degeneracy implies a degeneracy ordering. -/
theorem degenerate_to_DO (d : ℕ) (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (h : ∀ S : Finset (Fin n), S.Nonempty →
      ∃ v ∈ S, (S.filter (fun w => H.Adj v w)).card ≤ d) :
    (∃ σ : Fin n ≃ Fin n, ∀ i : Fin n,
        ((H.neighborFinset (σ i)).filter (fun w => (σ.symm w).val < i.val)).card ≤ d) := by
  classical
  obtain ⟨o, hoinj, -, hobnd⟩ := peel d n H n Finset.univ (by simp)
    (fun T _ hne => h T hne)
  have hbij : Function.Bijective o := Finite.injective_iff_bijective.mp hoinj
  set σ : Fin n ≃ Fin n := Equiv.ofBijective o hbij with hσdef
  have hσ : ∀ j, σ j = o j := fun j => Equiv.ofBijective_apply o hbij j
  refine ⟨σ, ?_⟩
  intro i
  have hT : (H.neighborFinset (σ i)).filter (fun w => (σ.symm w).val < i.val)
      = (Finset.univ.filter (fun j : Fin n => j.val < i.val ∧ H.Adj (σ i) (σ j))).image σ := by
    ext w
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hadj, hlt⟩
      exact ⟨σ.symm w, ⟨hlt, by simpa using hadj⟩, by simp⟩
    · rintro ⟨j, ⟨hj, hadj⟩, rfl⟩
      exact ⟨hadj, by simpa using hj⟩
  rw [hT, Finset.card_image_of_injective _ (Equiv.injective σ)]
  simpa only [hσ] using hobnd i

/-- The `d = 2` instance, which is the case the reduction consumes. -/
theorem degenerate_two_to_DO (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (h : ∀ S : Finset (Fin n), S.Nonempty →
      ∃ v ∈ S, (S.filter (fun w => H.Adj v w)).card ≤ 2) :
    (∃ σ : Fin n ≃ Fin n, ∀ i : Fin n,
        ((H.neighborFinset (σ i)).filter (fun w => (σ.symm w).val < i.val)).card ≤ 2) :=
  degenerate_to_DO 2 n H h


theorem orderedDegenerate_greedy_embed_gen {β : Type} [Fintype β]
    (d n D : ℕ) (H : SimpleGraph (Fin n)) (C : SimpleGraph β)
    [DecidableRel H.Adj] [DecidableRel C.Adj]
    (hdeg : (∃ σ : Fin n ≃ Fin n, ∀ i : Fin n,
        ((H.neighborFinset (σ i)).filter (fun w => (σ.symm w).val < i.val)).card ≤ d)) (hD : ∀ x : β, C.degree x < D) (hN : n + d * D ≤ Fintype.card β) :
    H ⊑ Cᶜ := by
  classical
  obtain ⟨σ, hσ⟩ := hdeg
  -- (1) at position `i`, at most `d` earlier positions are H-neighbours
  have hJ : ∀ (i : ℕ) (hi : i < n),
      (Finset.univ.filter
        (fun a : Fin i => H.Adj (σ ⟨i, hi⟩) (σ (Fin.castLT a (by omega))))).card ≤ d := by
    intro i hi
    set S : Finset (Fin n) :=
      (H.neighborFinset (σ ⟨i, hi⟩)).filter (fun w => (σ.symm w).val < i) with hS
    have hScard : S.card ≤ d := by
      have h' : ((H.neighborFinset (σ ⟨i, hi⟩)).filter
          (fun w => (σ.symm w).val < (⟨i, hi⟩ : Fin n).val)).card ≤ d := hσ ⟨i, hi⟩
      simpa [hS] using h'
    have himg : (Finset.univ.filter
        (fun a : Fin i => H.Adj (σ ⟨i, hi⟩) (σ (Fin.castLT a (by omega))))).image
        (fun a : Fin i => σ (Fin.castLT a (by omega))) ⊆ S := by
      intro w hw
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · simpa using ha
      · simpa using a.isLt
    have hinj : Function.Injective (fun a : Fin i => σ (Fin.castLT a (by omega))) := by
      intro a b hab
      have h := σ.injective hab
      have h2 : (Fin.castLT a (by omega) : Fin n).val = (Fin.castLT b (by omega) : Fin n).val := by
        rw [h]
      exact Fin.ext (by simpa using h2)
    calc (Finset.univ.filter
          (fun a : Fin i => H.Adj (σ ⟨i, hi⟩) (σ (Fin.castLT a (by omega))))).card
        = ((Finset.univ.filter
          (fun a : Fin i => H.Adj (σ ⟨i, hi⟩) (σ (Fin.castLT a (by omega))))).image
          (fun a : Fin i => σ (Fin.castLT a (by omega)))).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ S.card := Finset.card_le_card himg
      _ ≤ d := hScard
  -- (2) the greedy recursion on the number of placed vertices
  have recur : ∀ (i : ℕ), i ≤ n → ∃ g : Fin i → β, Function.Injective g ∧
      ∀ (a b : Fin i), a.val < b.val → ∀ (ha : a.val < n) (hb : b.val < n),
        H.Adj (σ ⟨a.val, ha⟩) (σ ⟨b.val, hb⟩) → ¬ C.Adj (g b) (g a) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨fun a : Fin 0 => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
    | succ i ih =>
      intro hi
      obtain ⟨g, hginj, hgprop⟩ := ih (by omega)
      have hin : i < n := by omega
      have hJc : (Finset.univ.filter
          (fun a : Fin i => H.Adj (σ ⟨i, hin⟩) (σ (Fin.castLT a (by omega))))).card ≤ d :=
        hJ i hin
      set F : Finset β := (Finset.univ.image g) ∪
        ((Finset.univ.filter (fun a : Fin i =>
          H.Adj (σ ⟨i, hin⟩) (σ (Fin.castLT a (by omega))))).biUnion
          (fun a => C.neighborFinset (g a))) with hF
      have hFcard : F.card ≤ i + d * D := by
        have h1 : (Finset.univ.image g).card = i := by
          rw [Finset.card_image_of_injective _ hginj]
          simp
        have h2 : ((Finset.univ.filter (fun a : Fin i =>
            H.Adj (σ ⟨i, hin⟩) (σ (Fin.castLT a (by omega))))).biUnion
            (fun a => C.neighborFinset (g a))).card ≤ d * D := by
          have hb := Finset.card_biUnion_le_card_mul
            (Finset.univ.filter (fun a : Fin i =>
              H.Adj (σ ⟨i, hin⟩) (σ (Fin.castLT a (by omega)))))
            (fun a => C.neighborFinset (g a)) D (by
              intro a _
              have h := hD (g a)
              rw [SimpleGraph.card_neighborFinset_eq_degree]
              omega)
          calc _ ≤ (Finset.univ.filter (fun a : Fin i =>
              H.Adj (σ ⟨i, hin⟩) (σ (Fin.castLT a (by omega))))).card * D := hb
            _ ≤ d * D := Nat.mul_le_mul_right D hJc
        have h3 : F.card ≤ (Finset.univ.image g).card +
            ((Finset.univ.filter (fun a : Fin i =>
              H.Adj (σ ⟨i, hin⟩) (σ (Fin.castLT a (by omega))))).biUnion
              (fun a => C.neighborFinset (g a))).card := by
          rw [hF]
          exact Finset.card_union_le _ _
        omega
      have hlt : F.card < Fintype.card β := by
        have h2 : (Finset.univ : Finset β).card = Fintype.card β := Finset.card_univ
        have h1 : i + d * D < n + d * D := by omega
        omega
      obtain ⟨x, -, hxF⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := F) (t := Finset.univ) (by simpa using hlt)
      have hxU : x ∉ Finset.univ.image g := by
        intro h
        exact hxF (by rw [hF]; exact Finset.mem_union.mpr (Or.inl h))
      have hxJ : ∀ a : Fin i, H.Adj (σ ⟨i, hin⟩) (σ (Fin.castLT a (by omega))) →
          x ∉ C.neighborFinset (g a) := by
        intro a ha h
        refine hxF (Finset.mem_union.mpr (Or.inr ?_))
        exact Finset.mem_biUnion.mpr
          ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, h⟩
      refine ⟨Fin.snoc g x, ?_, ?_⟩
      · -- injectivity of the extension
        intro a b hab
        by_cases ha : a.val < i
        · by_cases hb : b.val < i
          · have ea : a = Fin.castSucc ⟨a.val, ha⟩ := Fin.ext rfl
            have eb : b = Fin.castSucc ⟨b.val, hb⟩ := Fin.ext rfl
            rw [ea, eb, Fin.snoc_castSucc, Fin.snoc_castSucc] at hab
            rw [ea, eb, hginj hab]
          · have hbv : b.val = i := by omega
            have ea : a = Fin.castSucc ⟨a.val, ha⟩ := Fin.ext rfl
            have eb : b = Fin.last i := Fin.ext hbv
            rw [ea, eb, Fin.snoc_castSucc, Fin.snoc_last] at hab
            exact absurd (hab ▸ Finset.mem_image_of_mem g (Finset.mem_univ _)) hxU
        · have hav : a.val = i := by omega
          have ea : a = Fin.last i := Fin.ext hav
          rw [ea, Fin.snoc_last] at hab
          by_cases hb : b.val < i
          · have eb : b = Fin.castSucc ⟨b.val, hb⟩ := Fin.ext rfl
            rw [eb, Fin.snoc_castSucc] at hab
            exact absurd (hab.symm ▸ Finset.mem_image_of_mem g (Finset.mem_univ _)) hxU
          · have hbv : b.val = i := by omega
            exact ea.trans (Fin.ext hbv).symm
      · -- the adjacency property of the extension
        intro a b hab ha hb hadj
        by_cases hbv : b.val < i
        · have hav : a.val < i := by omega
          have ea : a = Fin.castSucc ⟨a.val, hav⟩ := Fin.ext rfl
          have eb : b = Fin.castSucc ⟨b.val, hbv⟩ := Fin.ext rfl
          rw [ea, eb, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hgprop ⟨a.val, hav⟩ ⟨b.val, hbv⟩ hab ha hb hadj
        · have hbe : b.val = i := by omega
          have hav : a.val < i := by omega
          have eb : b = Fin.last i := Fin.ext hbe
          have ea : a = Fin.castSucc ⟨a.val, hav⟩ := Fin.ext rfl
          rw [eb, ea, Fin.snoc_last, Fin.snoc_castSucc]
          exact fun h => hxJ ⟨a.val, hav⟩ (by simpa [hbe] using hadj.symm) (by simpa using h.symm)
  -- (3) assemble the copy
  obtain ⟨g, hginj, hgprop⟩ := recur n le_rfl
  have hadjC : ∀ a b : Fin n, H.Adj a b → ¬ C.Adj (g (σ.symm a)) (g (σ.symm b)) := by
    intro a b hab
    have hii : σ (σ.symm a) = a := σ.apply_symm_apply a
    have hjj : σ (σ.symm b) = b := σ.apply_symm_apply b
    have hne : σ.symm a ≠ σ.symm b := fun h => hab.ne (by rw [← hii, ← hjj, h])
    have hv : (σ.symm a).val ≠ (σ.symm b).val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hv with hltv | hltv
    · have h := hgprop (σ.symm a) (σ.symm b) hltv (σ.symm a).isLt (σ.symm b).isLt
        (by rw [hii, hjj]; exact hab)
      exact fun hc => h hc.symm
    · have h := hgprop (σ.symm b) (σ.symm a) hltv (σ.symm b).isLt (σ.symm a).isLt
        (by rw [hii, hjj]; exact hab.symm)
      exact h
  refine ⟨⟨⟨fun a => g (σ.symm a), ?_⟩, ?_⟩⟩
  · intro a b hab
    exact ⟨fun h => hab.ne (σ.symm.injective (hginj h)), hadjC a b hab⟩
  · intro a b h
    exact σ.symm.injective (hginj h)

theorem orderedDegenerate_greedy_embed (d n N D : ℕ) (H : SimpleGraph (Fin n))
    (C : SimpleGraph (Fin N)) [DecidableRel H.Adj] [DecidableRel C.Adj]
    (hdeg : (∃ σ : Fin n ≃ Fin n, ∀ i : Fin n,
        ((H.neighborFinset (σ i)).filter (fun w => (σ.symm w).val < i.val)).card ≤ d)) (hD : ∀ x : Fin N, C.degree x < D) (hN : n + d * D ≤ N) :
    H ⊑ Cᶜ :=
  orderedDegenerate_greedy_embed_gen d n D H C hdeg hD (by simpa using hN)


/-- The greedy embedding with exactly the argument shape the clique induction consumes. -/
theorem greedy_embed {β : Type} [Fintype β] {d n D : ℕ} {H : SimpleGraph (Fin n)}
    {C : SimpleGraph β} [DecidableRel H.Adj] [DecidableRel C.Adj]
    (hdeg : (∃ σ : Fin n ≃ Fin n, ∀ i : Fin n,
        ((H.neighborFinset (σ i)).filter (fun w => (σ.symm w).val < i.val)).card ≤ d)) (hD : ∀ x : β, C.degree x < D) (hN : n + d * D ≤ Fintype.card β) :
    H ⊑ Cᶜ :=
  orderedDegenerate_greedy_embed_gen d n D H C hdeg hD hN

private lemma arith_neighbourhood (r n : ℕ) :
    n + 2 * ((r + 1) * 3 ^ r * (n + 1)) ≤ (r + 2) * 3 ^ (r + 1) * (n + 1) := by
  rw [pow_succ]
  have key : n ≤ 3 ^ r * (n + 1) := by
    calc n ≤ n + 1 := by omega
      _ = 1 * (n + 1) := by ring
      _ ≤ 3 ^ r * (n + 1) := Nat.mul_le_mul_right _ (Nat.one_le_pow r 3 (by norm_num))
  calc n + 2 * ((r + 1) * 3 ^ r * (n + 1))
      = n + (2 * (r + 1)) * (3 ^ r * (n + 1)) := by ring
    _ ≤ (3 ^ r * (n + 1)) + (2 * (r + 1)) * (3 ^ r * (n + 1)) := Nat.add_le_add_right key _
    _ = (1 + 2 * (r + 1)) * (3 ^ r * (n + 1)) := by ring
    _ ≤ (3 * (r + 2)) * (3 ^ r * (n + 1)) := Nat.mul_le_mul_right _ (by omega)
    _ = (r + 2) * (3 ^ r * 3) * (n + 1) := by ring

private lemma fin_zero_or_succ {m : ℕ} (i : Fin (m + 1)) :
    i = 0 ∨ ∃ j : Fin m, i = j.succ := by
  rcases Nat.eq_zero_or_pos i.val with h | h
  · left
    exact Fin.ext (by simpa using h)
  · right
    exact ⟨⟨i.val - 1, by omega⟩, by
      apply Fin.ext
      simp only [Fin.val_succ]
      omega⟩

/-- The clique induction: for every `r`, every graph on at least `(r+1)·3^r·(|V H|+1)` vertices
contains `K_r` or its complement contains `H` (for a `2`-degenerate `H`). -/
theorem degenerate_clique_bound
    (greedy : ∀ {β : Type} [Fintype β] {d n D : ℕ} {H : SimpleGraph (Fin n)}
      {C : SimpleGraph β} [DecidableRel H.Adj] [DecidableRel C.Adj],
      (∃ σ : Fin n ≃ Fin n, ∀ i : Fin n,
        ((H.neighborFinset (σ i)).filter (fun w => (σ.symm w).val < i.val)).card ≤ d) → (∀ x : β, C.degree x < D) → n + d * D ≤ Fintype.card β → H ⊑ Cᶜ) :
    ∀ (r : ℕ) {β : Type} [Fintype β] (n : ℕ) (H : SimpleGraph (Fin n)) (C : SimpleGraph β)
      [DecidableRel H.Adj] [DecidableRel C.Adj],
      (∃ σ : Fin n ≃ Fin n, ∀ i : Fin n,
        ((H.neighborFinset (σ i)).filter (fun w => (σ.symm w).val < i.val)).card ≤ 2) → (r + 1) * 3 ^ r * (n + 1) ≤ Fintype.card β →
      completeGraph (Fin r) ⊑ C ∨ H ⊑ Cᶜ := by
  intro r
  induction r with
  | zero =>
    intro β _ n H C _ _ _ _
    exact Or.inl SimpleGraph.IsContained.of_isEmpty
  | succ r ih =>
    intro β _ n H C _ _ hdeg hcard
    by_cases hmax : ∃ x : β, (r + 1) * 3 ^ r * (n + 1) ≤ C.degree x
    · obtain ⟨x, hx⟩ := hmax
      -- the neighbourhood of a vertex of large degree
      have hcard_s : (r + 1) * 3 ^ r * (n + 1)
          ≤ Fintype.card ↥(↑(C.neighborFinset x) : Set β) := by
        have hc : Fintype.card ↥(↑(C.neighborFinset x) : Set β) = C.degree x := by
          rw [Set.fintypeCard_eq_ncard, Set.ncard_coe_finset]
          rfl
        omega
      rcases ih n H (C.induce (↑(C.neighborFinset x) : Set β)) hdeg hcard_s with hclique | hH
      · -- a copy of `K_r` inside the neighbourhood, plus `x`, is a copy of `K_{r+1}`
        obtain ⟨⟨f, hfmap⟩, hfinj⟩ := hclique
        have hfs : ∀ i : Fin r, C.Adj x ↑(f i) := by
          intro i
          have hmem : ↑(f i) ∈ C.neighborFinset x := (f i).2
          rw [SimpleGraph.mem_neighborFinset] at hmem
          exact hmem
        let g : Fin (r + 1) → β := fun u =>
          Fin.cons (α := fun _ => β) x (fun i : Fin r => (↑(f i) : β)) u
        have g0 : g 0 = x := by simp [g]
        have gs : ∀ i : Fin r, g i.succ = ↑(f i) := fun i => by simp [g]
        refine Or.inl ⟨⟨⟨g, ?_⟩, ?_⟩⟩
        · -- adjacency preservation
          intro u v huv
          change C.Adj (g u) (g v)
          rw [completeGraph_eq_top, top_adj] at huv
          rcases fin_zero_or_succ u with rfl | ⟨i, rfl⟩
          · rcases fin_zero_or_succ v with rfl | ⟨j, rfl⟩
            · exact absurd rfl huv
            · rw [g0, gs j]; exact hfs j
          · rcases fin_zero_or_succ v with rfl | ⟨j, rfl⟩
            · rw [gs i, g0]; exact (hfs i).symm
            · rw [gs i, gs j]
              have hne : i ≠ j := by intro h; exact huv (by rw [h])
              exact hfmap (by rw [completeGraph_eq_top, top_adj]; exact hne)
        · -- injectivity
          intro u v huv
          change g u = g v at huv
          rcases fin_zero_or_succ u with rfl | ⟨i, rfl⟩
          · rcases fin_zero_or_succ v with rfl | ⟨j, rfl⟩
            · rfl
            · rw [g0, gs j] at huv
              have hmem : ↑(f j) ∈ C.neighborFinset x := (f j).2
              rw [← huv] at hmem
              exact absurd hmem (by simp)
          · rcases fin_zero_or_succ v with rfl | ⟨j, rfl⟩
            · rw [g0, gs i] at huv
              have hmem : ↑(f i) ∈ C.neighborFinset x := (f i).2
              rw [huv] at hmem
              exact absurd hmem (by simp)
            · rw [gs i, gs j] at huv
              rw [show i = j from hfinj (Subtype.ext huv)]
      · -- `H` embeds into the complement of the full graph as well
        refine Or.inr (hH.trans ⟨⟨⟨Subtype.val, ?_⟩, Subtype.val_injective⟩⟩)
        intro u v huv
        simp only [SimpleGraph.compl_adj, SimpleGraph.induce_adj] at huv ⊢
        exact ⟨fun h => huv.1 (Subtype.ext h), huv.2⟩
    · -- all degrees are small: the greedy embedding applies
      push Not at hmax
      exact Or.inr (greedy hdeg hmax (by
        refine le_trans (arith_neighbourhood r n) hcard))


theorem q3_isContained_completeGraph_eight : Erdos567.Q3 ⊑ completeGraph (Fin 8) := by
  have hcard : Fintype.card (Fin 3 → Bool) = 8 := by simp
  let e : (Fin 3 → Bool) ≃ Fin 8 := Fintype.equivFinOfCardEq hcard
  refine ⟨⟨⟨e, ?_⟩, e.injective⟩⟩
  intro a b hab
  simp only [completeGraph_eq_top, top_adj]
  exact fun h => hab.ne (e.injective h)

theorem q3_isContained_of_completeGraph_eight {β : Type} [Fintype β] (C : SimpleGraph β)
    (h : completeGraph (Fin 8) ⊑ C) : Erdos567.Q3 ⊑ C :=
  q3_isContained_completeGraph_eight.trans h

theorem n_add_one_le_four_mul_edgeSet_ncard (n : ℕ) (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (hn : 0 < n) (hno : ∀ v : Fin n, 0 < H.degree v) :
    n + 1 ≤ 4 * H.edgeSet.ncard := by
  have hsum : ∑ v : Fin n, H.degree v = 2 * H.edgeSet.ncard := by
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset_card]
    exact congrArg (fun k => 2 * k) (Set.fintypeCard_eq_ncard H.edgeSet)
  have hge : n ≤ ∑ v : Fin n, H.degree v := by
    calc n = ∑ _v : Fin n, 1 := by simp
      _ ≤ ∑ v : Fin n, H.degree v := Finset.sum_le_sum (fun v _ => hno v)
  have h1 : n ≤ 2 * H.edgeSet.ncard := hsum ▸ hge
  have h2 : 1 ≤ H.edgeSet.ncard := by
    have hpos : 0 < 2 * H.edgeSet.ncard := hsum ▸ lt_of_lt_of_le hn hge
    omega
  omega

theorem ramsey_eq_zero_of_fin_zero (H : SimpleGraph (Fin 0)) :
    graphRamsey Erdos567.Q3 H = 0 := by
  have hmem : (0 : ℕ) ∈ {n : ℕ | ∀ C : SimpleGraph (Fin n), Erdos567.Q3.IsContained C ∨
      H.IsContained Cᶜ} := by
    intro C
    exact Or.inr SimpleGraph.IsContained.of_isEmpty
  have hle : graphRamsey Erdos567.Q3 H ≤ 0 := Nat.sInf_le hmem
  omega


/-- `H1`: Erdős 567 (Q3) on the isolate-free `2`-degenerate graphs. -/
def H1 : Prop :=
  ∃ c > (0 : ℝ), ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
    0 < n → (∀ v, 0 < H.degree v) →
      (∀ S : Finset (Fin n), S.Nonempty →
          ∃ v ∈ S, (S.filter (fun w => H.Adj v w)).card ≤ 2) →
      (graphRamsey Erdos567.Q3 H : ℝ) ≤ c * H.edgeSet.ncard

/-- `H2`: Erdős 567 (Q3) on the isolate-free graphs with a minimum-degree-`3` core. -/
def H2 : Prop :=
  ∃ c > (0 : ℝ), ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
    0 < n → (∀ v, 0 < H.degree v) →
      (∃ S : Finset (Fin n), S.Nonempty ∧
          ∀ v ∈ S, 3 ≤ (S.filter (fun w => H.Adj v w)).card) →
      (graphRamsey Erdos567.Q3 H : ℝ) ≤ c * H.edgeSet.ncard

/-- The two hypotheses of the split are complementary. -/
theorem deg_two_iff_not_core (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    (∀ S : Finset (Fin n), S.Nonempty → ∃ v ∈ S, (S.filter (fun w => H.Adj v w)).card ≤ 2) ↔
      ¬ (∃ S : Finset (Fin n), S.Nonempty ∧
          ∀ v ∈ S, 3 ≤ (S.filter (fun w => H.Adj v w)).card) := by
  constructor
  · rintro hdeg ⟨S, hS, hmin⟩
    obtain ⟨v, hvS, hv⟩ := hdeg S hS
    have := hmin v hvS
    omega
  · intro h S hS
    by_contra hcon
    push Not at hcon
    exact h ⟨S, hS, hcon⟩

/-- `H1` is a theorem. -/
theorem h1_proved : H1 := by
  refine ⟨236196, by norm_num, ?_⟩
  intro n H _ hn hno hdeg
  have hDO : (∃ σ : Fin n ≃ Fin n, ∀ i : Fin n,
        ((H.neighborFinset (σ i)).filter (fun w => (σ.symm w).val < i.val)).card ≤ 2) := degenerate_to_DO 2 n H hdeg
  have key : ∀ C : SimpleGraph (Fin (9 * 3 ^ 8 * (n + 1))),
      Erdos567.Q3 ⊑ C ∨ H ⊑ Cᶜ := by
    intro C
    letI : DecidableRel C.Adj := Classical.decRel C.Adj
    rcases degenerate_clique_bound greedy_embed 8 n H C hDO (by simp) with h8 | hH
    · exact Or.inl (q3_isContained_of_completeGraph_eight C h8)
    · exact Or.inr hH
  have hR : graphRamsey Erdos567.Q3 H ≤ 9 * 3 ^ 8 * (n + 1) := Nat.sInf_le key
  have h4 : n + 1 ≤ 4 * H.edgeSet.ncard := n_add_one_le_four_mul_edgeSet_ncard n H hn hno
  have hNat : graphRamsey Erdos567.Q3 H ≤ 236196 * H.edgeSet.ncard := by
    calc graphRamsey Erdos567.Q3 H ≤ 9 * 3 ^ 8 * (n + 1) := hR
      _ ≤ 9 * 3 ^ 8 * (4 * H.edgeSet.ncard) := Nat.mul_le_mul_left _ h4
      _ = 236196 * H.edgeSet.ncard := by ring
  have hcast : (graphRamsey Erdos567.Q3 H : ℝ) ≤ (236196 * H.edgeSet.ncard : ℕ) := by
    exact_mod_cast hNat
  simpa using hcast

/-- `main`: the honest case distinction. -/
theorem main : H1 → H2 → type_of% @Erdos567.erdos_567.parts.i := by
  rintro ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩
  refine ⟨max c₁ c₂, lt_max_of_lt_left hc₁, ?_⟩
  intro n H _ hno
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    rw [ramsey_eq_zero_of_fin_zero H, Nat.cast_zero]
    have hc : (0 : ℝ) ≤ max c₁ c₂ := le_of_lt (lt_max_of_lt_left hc₁)
    have he : (0 : ℝ) ≤ (H.edgeSet.ncard : ℝ) := Nat.cast_nonneg _
    exact mul_nonneg hc he
  · by_cases hcore : ∃ S : Finset (Fin n), S.Nonempty ∧
        ∀ v ∈ S, 3 ≤ (S.filter (fun w => H.Adj v w)).card
    · refine (h₂ n H hnpos hno hcore).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_right c₁ c₂) (Nat.cast_nonneg _)
    · refine (h₁ n H hnpos hno ((deg_two_iff_not_core n H).mpr hcore)).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left c₁ c₂) (Nat.cast_nonneg _)


end OMA.R_Erdos567_erdos_567_parts_i_R2
