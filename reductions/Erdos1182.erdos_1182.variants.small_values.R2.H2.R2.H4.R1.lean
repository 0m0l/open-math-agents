import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.Sort
import Mathlib.Combinatorics.SimpleGraph.Finite

/-
Eliminates independence number 10 for all four order-12 complement templates on Fin 23,
splitting R2.H2.R2.H4 into four independent per-template hypotheses with independence number
at most 9.

For every template m0, m1, m2, m3 and any triangle-free graph C on Fin 23 with an independent
10-set S, pair-slot embeddings force the induced graph on Sᶜ (13 vertices) to be a star and
double-star forest (for m1 and m3, a pure star forest via uSmall + adj (4,4)). All 320 such
13-vertex forests embed into all four templates, verified by kernel reduction.

Credit and attribution (Apache-2.0):
* The pair-slot allocation and 13-vertex star/double-star forest decomposition follow the
  merged proof proofs/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H4.R1.H3.lean
  on lefttosolve2/open-math-agents main (Apache-2.0 license), which in turn follows the merged
  source reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H4.R1.lean
  (main commit b5a548983c673fa8e82d99360fcad272f249777d, Apache-2.0 license).
* Generalized here to all four order-12 templates m0..m3 on Fin 23.
-/

namespace Order12AlphaTen

open Finset SimpleGraph
open scoped Classical

private def found (mask : ℕ) {N : ℕ} (C : SimpleGraph (Fin N)) : Prop :=
  ∃ f : Fin 12 ↪ Fin N, ∀ i j, i < j →
    mask.testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

private def allowed (mask : ℕ) (i j : Fin 12) : Bool :=
  mask.testBit ((min i j).val * 12 + (max i j).val)

private lemma allowed_symm (mask : ℕ) (i j : Fin 12) :
    allowed mask i j = allowed mask j i := by
  simp only [allowed, min_comm, max_comm]

private lemma allocate {U R K : Type*} [Fintype U] [Fintype R] [Fintype K]
    [DecidableEq R] [DecidableEq K] (color : U → K) (slots : K → Finset R)
    (disj : Pairwise fun k l => Disjoint (slots k) (slots l))
    (size : ∀ k, Fintype.card {u // color u = k} ≤ (slots k).card) :
    ∃ f : U ↪ R, ∀ u, f u ∈ slots (color u) := by
  classical
  let e (k : K) : {u // color u = k} ↪ slots k :=
    (Fintype.equivFin _).toEmbedding.trans
      ((Fin.castLEEmb (by simpa using size k)).trans (Fintype.equivFin _).symm.toEmbedding)
  let sub : (Σ k, slots k) ↪ R :=
    ⟨fun z => z.2.1, by
      rintro ⟨k, x⟩ ⟨l, y⟩ heq
      change x.1 = y.1 at heq
      have hkl : k = l := by
        by_contra hne
        exact Finset.disjoint_left.mp (disj hne) x.2 (heq.symm ▸ y.2)
      subst l
      congr
      exact Subtype.ext heq⟩
  let f := (Equiv.sigmaFiberEquiv color).symm.toEmbedding.trans
    ((Function.Embedding.sigmaMap (Function.Embedding.refl K) e).trans sub)
  exact ⟨f, fun u => (e (color u) ⟨u, rfl⟩).2⟩

private lemma extend_partial {U R : Type*} [Fintype U] [Fintype R]
    (hcard : Fintype.card U = Fintype.card R)
    (P : U → Prop) (f : {u // P u} ↪ R) :
    ∃ e : U ≃ R, ∀ u (hu : P u), e u = f ⟨u, hu⟩ := by
  classical
  let e : U ≃ R := Fintype.equivOfCardEq hcard
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun u : {u // P u} => e u.1) f
    (e.injective.comp Subtype.val_injective) f.injective
  exact ⟨e.trans σ, fun u hu => hσ ⟨u, hu⟩⟩

private lemma assemble {mask N : ℕ} (C : SimpleGraph (Fin N)) (S : Finset (Fin N))
    (hind : C.IsIndepSet (S : Set (Fin N)))
    (x y : Fin N) (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y)
    (p q : Fin 12) (hpq : p ≠ q)
    (e : S ≃ {i : Fin 12 // i ≠ p ∧ i ≠ q})
    (hedge : C.Adj x y → allowed mask p q = true)
    (hex : ∀ u : S, C.Adj x u.1 → allowed mask p (e u).1 = true)
    (hey : ∀ u : S, C.Adj y u.1 → allowed mask q (e u).1 = true) : found mask C := by
  classical
  let put : Fin 12 → Fin N := fun i =>
    if hi : i = p then x else if hj : i = q then y else
      (e.symm ⟨i, hi, hj⟩).1
  have hinj : Function.Injective put := by
    intro i j hij
    by_cases hip : i = p <;> by_cases hjp : j = p
    · exact hip.trans hjp.symm
    · by_cases hjq : j = q
      · simp only [put, dif_pos hip, dif_neg hjp, dif_pos hjq] at hij
        exact (hxy hij).elim
      · simp only [put, dif_pos hip, dif_neg hjp, dif_neg hjq] at hij
        exact (hx (hij ▸ (e.symm _).2)).elim
    · by_cases hiq : i = q
      · simp only [put, dif_neg hip, dif_pos hiq, dif_pos hjp] at hij
        exact (hxy hij.symm).elim
      · simp only [put, dif_neg hip, dif_neg hiq, dif_pos hjp] at hij
        exact (hx (hij.symm ▸ (e.symm _).2)).elim
    · by_cases hiq : i = q <;> by_cases hjq : j = q
      · exact hiq.trans hjq.symm
      · simp only [put, dif_neg hip, dif_pos hiq, dif_neg hjp, dif_neg hjq] at hij
        exact (hy (hij ▸ (e.symm _).2)).elim
      · simp only [put, dif_neg hip, dif_neg hiq, dif_neg hjp, dif_pos hjq] at hij
        exact (hy (hij.symm ▸ (e.symm _).2)).elim
      · simp only [put, dif_neg hip, dif_neg hiq, dif_neg hjp, dif_neg hjq] at hij
        exact congrArg Subtype.val (e.symm.injective (Subtype.ext hij))
  have cover : ∀ i j, C.Adj (put i) (put j) → allowed mask i j = true := by
    intro i j hadj
    by_cases hip : i = p <;> by_cases hjp : j = p
    · subst i; subst j
      exact (C.loopless.irrefl (put p) hadj).elim
    · subst i
      by_cases hjq : j = q
      · subst j
        exact hedge (by simpa [put, hpq, hpq.symm] using hadj)
      · simp only [put, dif_pos rfl, dif_neg hjp, dif_neg hjq] at hadj
        simpa using hex (e.symm ⟨j, hjp, hjq⟩) hadj
    · subst j
      by_cases hiq : i = q
      · subst i
        rw [allowed_symm]
        exact hedge (by simpa [put, hpq, hpq.symm] using hadj.symm)
      · simp only [put, dif_pos rfl, dif_neg hip, dif_neg hiq] at hadj
        rw [allowed_symm]
        simpa using hex (e.symm ⟨i, hip, hiq⟩) hadj.symm
    · by_cases hiq : i = q <;> by_cases hjq : j = q
      · subst i; subst j
        exact (C.loopless.irrefl (put q) hadj).elim
      · subst i
        simp only [put, dif_neg hpq.symm, dif_neg hjp, dif_neg hjq] at hadj
        simpa using hey (e.symm ⟨j, hjp, hjq⟩) hadj
      · subst j
        simp only [put, dif_neg hip, dif_neg hiq, dif_neg hpq.symm] at hadj
        rw [allowed_symm]
        simpa using hey (e.symm ⟨i, hip, hiq⟩) hadj.symm
      · simp only [put, dif_neg hip, dif_neg hiq, dif_neg hjp, dif_neg hjq] at hadj
        exact (hind (e.symm _).2 (e.symm _).2 hadj.ne hadj).elim
  refine ⟨⟨put, hinj⟩, ?_⟩
  intro i j hij hbit hadj
  have h := cover i j hadj
  simp only [allowed, min_eq_left hij.le, max_eq_right hij.le, hbit] at h
  contradiction

private lemma pair_by_slots {mask N : ℕ} (C : SimpleGraph (Fin N)) (S : Finset (Fin N))
    (hS : S.card = 10) (hind : C.IsIndepSet (S : Set (Fin N)))
    (x y : Fin N) (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y)
    (p q : Fin 12) (hpq : p ≠ q)
    (hrest : Fintype.card {i : Fin 12 // i ≠ p ∧ i ≠ q} = 10)
    (slots : Fin 3 → Finset {i : Fin 12 // i ≠ p ∧ i ≠ q})
    (hdis : Pairwise fun k l => Disjoint (slots k) (slots l))
    (h0 : ((S.filter (C.Adj x)) ∩ (S.filter (C.Adj y))).card ≤ (slots 0).card)
    (h1 : ((S.filter (C.Adj x)) \ (S.filter (C.Adj y))).card ≤ (slots 1).card)
    (h2 : ((S.filter (C.Adj y)) \ (S.filter (C.Adj x))).card ≤ (slots 2).card)
    (hslots : ∀ k i, i ∈ slots k →
      (k ≠ 2 → allowed mask p i.1 = true) ∧ (k ≠ 1 → allowed mask q i.1 = true))
    (hedge : C.Adj x y → allowed mask p q = true) : found mask C := by
  classical
  let R := {i : Fin 12 // i ≠ p ∧ i ≠ q}
  let U := {u : S // C.Adj x u.1 ∨ C.Adj y u.1}
  let color : U → Fin 3 := fun u =>
    if C.Adj x u.1.1 then if C.Adj y u.1.1 then 0 else 1 else 2
  let cells : Fin 3 → Finset (Fin N) :=
    ![(S.filter (C.Adj x)) ∩ (S.filter (C.Adj y)),
      (S.filter (C.Adj x)) \ (S.filter (C.Adj y)),
      (S.filter (C.Adj y)) \ (S.filter (C.Adj x))]
  have hc (k : Fin 3) (u : U) (hu : color u = k) : u.1.1 ∈ cells k := by
    have hs := u.1.2
    have hp := u.2
    fin_cases k <;> dsimp [cells]
    all_goals by_cases hux : C.Adj x u.1.1 <;> by_cases huy : C.Adj y u.1.1
    all_goals simp_all [color, Finset.mem_filter]
  have hsize (k : Fin 3) : Fintype.card {u : U // color u = k} ≤ (slots k).card := by
    let f : {u : U // color u = k} → cells k := fun u => ⟨u.1.1.1, hc k u.1 u.2⟩
    have hf : Function.Injective f := by
      intro u v huv
      have hv : u.1.1.1 = v.1.1.1 := congrArg (fun t : cells k => t.1) huv
      exact Subtype.ext (Subtype.ext (Subtype.ext hv))
    have hle := Fintype.card_le_of_injective f hf
    have hbound : (cells k).card ≤ (slots k).card := by
      fin_cases k
      · exact h0
      · exact h1
      · exact h2
    have hle' : Fintype.card {u : U // color u = k} ≤ (cells k).card := by simpa using hle
    exact hle'.trans hbound
  obtain ⟨f, hf⟩ := allocate color slots hdis hsize
  obtain ⟨e, he⟩ := extend_partial
    (show Fintype.card S = Fintype.card R by simp [hS, R, hrest])
    (fun u : S => C.Adj x u.1 ∨ C.Adj y u.1) f
  apply assemble C S hind x y hx hy hxy p q hpq e hedge
  · intro u hu
    have hfmem := hf ⟨u, Or.inl hu⟩
    have hcol : color ⟨u, Or.inl hu⟩ ≠ 2 := by
      by_cases hv : C.Adj y u.1 <;> simp [color, hu, hv]
    rw [he u (Or.inl hu)]
    exact (hslots _ _ hfmem).1 hcol
  · intro u hu
    have hfmem := hf ⟨u, Or.inr hu⟩
    have hcol : color ⟨u, Or.inr hu⟩ ≠ 1 := by
      by_cases hv : C.Adj x u.1 <;> simp [color, hu, hv]
    rw [he u (Or.inr hu)]
    exact (hslots _ _ hfmem).2 hcol

private lemma pair_union_gen {mask N : ℕ} (p q : Fin 12) (hpq : p ≠ q)
    (hholes : (Finset.univ.filter fun i : {i : Fin 12 // i ≠ p ∧ i ≠ q} =>
      allowed mask p i.1 && allowed mask q i.1).card = 5)
    (hrest : Fintype.card {i : Fin 12 // i ≠ p ∧ i ≠ q} = 10)
    (C : SimpleGraph (Fin N)) (S : Finset (Fin N))
    (hS : S.card = 10) (hind : C.IsIndepSet (S : Set (Fin N)))
    (x y : Fin N) (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y)
    (hnot : ¬ C.Adj x y)
    (hunion : ((S.filter (C.Adj x)) ∪ (S.filter (C.Adj y))).card ≤ 5) : found mask C := by
  classical
  let R := {i : Fin 12 // i ≠ p ∧ i ≠ q}
  let holes : Finset R := Finset.univ.filter fun i => allowed mask p i.1 && allowed mask q i.1
  let U := {u : S // C.Adj x u.1 ∨ C.Adj y u.1}
  let T := (S.filter (C.Adj x)) ∪ (S.filter (C.Adj y))
  let toT : U → T := fun u => ⟨u.1.1, by
    rcases u.2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨u.1.2, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨u.1.2, h⟩)⟩
  have hinj : Function.Injective toT := by
    intro u v huv
    have hv : u.1.1 = v.1.1 := congrArg (fun t : T => t.1) huv
    exact Subtype.ext (Subtype.ext hv)
  have hcard : Fintype.card U ≤ Fintype.card holes := by
    have h := Fintype.card_le_of_injective toT hinj
    have h' : Fintype.card U ≤ T.card := by simpa using h
    have ht : T.card ≤ 5 := hunion
    have hhc : Fintype.card holes = 5 := by rw [Fintype.card_coe]; exact hholes
    omega
  let f : U ↪ R :=
    (Fintype.equivFin U).toEmbedding.trans
      ((Fin.castLEEmb hcard).trans
        ((Fintype.equivFin holes).symm.toEmbedding.trans (Function.Embedding.subtype _)))
  have hf (u : U) : f u ∈ holes :=
    ((Fintype.equivFin holes).symm (Fin.castLEEmb hcard ((Fintype.equivFin U) u))).2
  obtain ⟨e, he⟩ := extend_partial
    (show Fintype.card S = Fintype.card R by rw [Fintype.card_coe, hS]; exact hrest.symm)
    (fun u : S => C.Adj x u.1 ∨ C.Adj y u.1) f
  apply assemble C S hind x y hx hy hxy p q hpq e
  · intro h; exact (hnot h).elim
  · intro u hu
    rw [he u (Or.inl hu)]
    exact (Bool.and_eq_true_iff.mp (Finset.mem_filter.mp (hf ⟨u, Or.inl hu⟩)).2).1
  · intro u hu
    rw [he u (Or.inr hu)]
    exact (Bool.and_eq_true_iff.mp (Finset.mem_filter.mp (hf ⟨u, Or.inr hu⟩)).2).2

private lemma nonadj_of_inter_pos {N : ℕ} (C : SimpleGraph (Fin N)) (ht : C.CliqueFree 3)
    (S : Finset (Fin N)) (x y : Fin N)
    (hpos : 0 < ((S.filter (C.Adj x)) ∩ (S.filter (C.Adj y))).card) :
    ¬ C.Adj x y := by
  classical
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
  obtain ⟨hx, hy⟩ := Finset.mem_inter.mp hz
  intro hxy
  exact C.isIndepSet_neighborSet_of_triangleFree ht z
    (Finset.mem_filter.mp hx).2.symm (Finset.mem_filter.mp hy).2.symm hxy.ne hxy

private lemma inter_zero_of_adj {N : ℕ} (C : SimpleGraph (Fin N)) (ht : C.CliqueFree 3)
    (S : Finset (Fin N)) (x y : Fin N) (hxy : C.Adj x y) :
    ((S.filter (C.Adj x)) ∩ (S.filter (C.Adj y))).card = 0 := by
  by_contra hne
  exact nonadj_of_inter_pos C ht S x y (Nat.pos_of_ne_zero hne) hxy

private def Branching {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ v w x, G.Adj v w → G.Adj v x →
    (∃ y, G.Adj w y ∧ y ≠ v) →
    (∃ z, G.Adj x z ∧ z ≠ v) → w = x

private lemma structure_of_pair_rules {N : ℕ} (C : SimpleGraph (Fin N)) (ht : C.CliqueFree 3)
    (S : Finset (Fin N)) (hS : S.card = 10)
    (uSmall : ∀ x ∉ S, ∀ y ∉ S, x ≠ y → ¬ C.Adj x y →
      ((S.filter (C.Adj x)) ∪ (S.filter (C.Adj y))).card ≤ 5 → False)
    (dSmall : ∀ x ∉ S, ∀ y ∉ S, x ≠ y →
      (S.filter (C.Adj x)).card ≤ 3 → (S.filter (C.Adj y)).card ≤ 4 → False)
    (overlap : ∀ x ∉ S, ∀ y ∉ S, x ≠ y →
      (S.filter (C.Adj x)).card ≤ 4 → (S.filter (C.Adj y)).card ≤ 4 →
      2 ≤ ((S.filter (C.Adj x)) ∩ (S.filter (C.Adj y))).card → False) :
    Branching (C.induce {i | i ∉ S}) := by
  classical
  let hood (v : Fin N) := S.filter (C.Adj v)
  have union_bound (v w x : Fin N) (hvw : C.Adj v w) (hvx : C.Adj v x) :
      ((hood w) ∪ (hood x)).card ≤ 10 - (hood v).card := by
    have hsub : hood w ∪ hood x ⊆ S \ hood v := by
      intro t htmem
      rcases Finset.mem_union.mp htmem with htw | htx
      · obtain ⟨htS, hwt⟩ := Finset.mem_filter.mp htw
        refine Finset.mem_sdiff.mpr ⟨htS, ?_⟩
        intro htv
        exact C.isIndepSet_neighborSet_of_triangleFree ht v hvw
          (Finset.mem_filter.mp htv).2 hwt.ne hwt
      · obtain ⟨htS, hxt⟩ := Finset.mem_filter.mp htx
        refine Finset.mem_sdiff.mpr ⟨htS, ?_⟩
        intro htv
        exact C.isIndepSet_neighborSet_of_triangleFree ht v hvx
          (Finset.mem_filter.mp htv).2 hxt.ne hxt
    have h := Finset.card_le_card hsub
    rwa [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hS] at h
  have deg_le_four (v w y : {i : Fin N // i ∉ S})
      (hwv : C.Adj w.1 v.1) (hwy : C.Adj w.1 y.1) (hyv : y ≠ v) :
      (hood w.1).card ≤ 4 := by
    by_contra h
    have hge : 5 ≤ (hood w.1).card := by omega
    have hsmall := union_bound w.1 v.1 y.1 hwv hwy
    have hne : v.1 ≠ y.1 := fun heq => hyv (Subtype.ext heq.symm)
    have hnot : ¬ C.Adj v.1 y.1 :=
      C.isIndepSet_neighborSet_of_triangleFree ht w.1 hwv hwy hne
    exact uSmall v.1 v.2 y.1 y.2 hne hnot (by change (hood v.1 ∪ hood y.1).card ≤ 5; omega)
  intro v w x hvw hvx hwy hxz
  obtain ⟨y, hwy, hyv⟩ := hwy
  obtain ⟨z, hxz, hzv⟩ := hxz
  by_contra hwx
  have hne : w.1 ≠ x.1 := fun h => hwx (Subtype.ext h)
  have hw4 := deg_le_four v w y hvw.symm hwy hyv
  have hx4 := deg_le_four v x z hvx.symm hxz hzv
  have hwge : 4 ≤ (hood w.1).card := by
    by_contra h
    exact dSmall w.1 w.2 x.1 x.2 hne (by change (hood w.1).card ≤ 3; omega) hx4
  have hxge : 4 ≤ (hood x.1).card := by
    by_contra h
    exact dSmall x.1 x.2 w.1 w.2 hne.symm (by change (hood x.1).card ≤ 3; omega) hw4
  have hvge : 4 ≤ (hood v.1).card := by
    by_contra h
    exact dSmall v.1 v.2 w.1 w.2 (Subtype.coe_ne_coe.mpr hvw.ne) (by change (hood v.1).card ≤ 3; omega) hw4
  have hcard := Finset.card_union_add_card_inter (hood w.1) (hood x.1)
  have hbound := union_bound v.1 w.1 x.1 hvw hvx
  apply overlap w.1 w.2 x.1 x.2 hne hw4 hx4
  change 2 ≤ (hood w.1 ∩ hood x.1).card
  omega

private lemma structure_of_adj44 {N : ℕ} (C : SimpleGraph (Fin N)) (ht : C.CliqueFree 3)
    (S : Finset (Fin N)) (hS : S.card = 10)
    (uSmall : ∀ x ∉ S, ∀ y ∉ S, x ≠ y → ¬ C.Adj x y →
      ((S.filter (C.Adj x)) ∪ (S.filter (C.Adj y))).card ≤ 5 → False)
    (adj44 : ∀ x ∉ S, ∀ y ∉ S, C.Adj x y →
      (S.filter (C.Adj x)).card ≤ 4 → (S.filter (C.Adj y)).card ≤ 4 → False) :
    Branching (C.induce {i | i ∉ S}) := by
  classical
  let hood (v : Fin N) := S.filter (C.Adj v)
  have union_bound (v w x : Fin N) (hvw : C.Adj v w) (hvx : C.Adj v x) :
      ((hood w) ∪ (hood x)).card ≤ 10 - (hood v).card := by
    have hsub : hood w ∪ hood x ⊆ S \ hood v := by
      intro t htmem
      rcases Finset.mem_union.mp htmem with htw | htx
      · obtain ⟨htS, hwt⟩ := Finset.mem_filter.mp htw
        refine Finset.mem_sdiff.mpr ⟨htS, ?_⟩
        intro htv
        exact C.isIndepSet_neighborSet_of_triangleFree ht v hvw
          (Finset.mem_filter.mp htv).2 hwt.ne hwt
      · obtain ⟨htS, hxt⟩ := Finset.mem_filter.mp htx
        refine Finset.mem_sdiff.mpr ⟨htS, ?_⟩
        intro htv
        exact C.isIndepSet_neighborSet_of_triangleFree ht v hvx
          (Finset.mem_filter.mp htv).2 hxt.ne hxt
    have h := Finset.card_le_card hsub
    rwa [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hS] at h
  have deg_le_four (v w y : {i : Fin N // i ∉ S})
      (hwv : C.Adj w.1 v.1) (hwy : C.Adj w.1 y.1) (hyv : y ≠ v) :
      (hood w.1).card ≤ 4 := by
    by_contra h
    have hge : 5 ≤ (hood w.1).card := by omega
    have hsmall := union_bound w.1 v.1 y.1 hwv hwy
    have hne : v.1 ≠ y.1 := fun heq => hyv (Subtype.ext heq.symm)
    have hnot : ¬ C.Adj v.1 y.1 :=
      C.isIndepSet_neighborSet_of_triangleFree ht w.1 hwv hwy hne
    exact uSmall v.1 v.2 y.1 y.2 hne hnot (by change (hood v.1 ∪ hood y.1).card ≤ 5; omega)
  intro v w x hvw hvx hwy _
  obtain ⟨y, hwy, hyv⟩ := hwy
  by_contra hwx
  have hv4 := deg_le_four w v x hvw hvx (fun h => hwx h.symm)
  have hw4 := deg_le_four v w y hvw.symm hwy hyv
  exact adj44 v.1 v.2 w.1 w.2 hvw hv4 hw4

-- Mask constants
private def M0 : ℕ := 14855280693082744087392632874
private def M1 : ℕ := 4951760378943817067685560330
private def M2 : ℕ := 604831853708092460023990
private def M3 : ℕ := 40564825856395375891792278241302

-- Branching proofs for M0, M1, M2, M3
private lemma branching_M0 {N : ℕ} (C : SimpleGraph (Fin N)) (ht : C.CliqueFree 3)
    (S : Finset (Fin N)) (hS : S.card = 10) (hind : C.IsIndepSet (S : Set (Fin N)))
    (hno : ¬ found M0 C) : Branching (C.induce {i | i ∉ S}) := by
  have hu : ∀ x ∉ S, ∀ y ∉ S, x ≠ y → ¬ C.Adj x y →
      ((S.filter (C.Adj x)) ∪ (S.filter (C.Adj y))).card ≤ 5 → False :=
    fun x hx y hy hxy hnot hu => hno (pair_union_gen 3 5 (by decide) (by decide) (by decide)
      C S hS hind x y hx hy hxy hnot hu)
  apply structure_of_pair_rules C ht S hS hu
  · intro x hx y hy hxy hdx hdy
    by_cases h0 : ((S.filter (C.Adj x)) ∩ (S.filter (C.Adj y))).card = 0
    · apply hno
      let R := {i : Fin 12 // i ≠ (2 : Fin 12) ∧ i ≠ (3 : Fin 12)}
      let slots : Fin 3 → Finset R :=
        ![∅, {⟨1, by decide⟩, ⟨5, by decide⟩, ⟨11, by decide⟩},
          {⟨0, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}]
      apply pair_by_slots C S hS hind x y hx hy hxy 2 3 (by decide) (by decide) slots
        (by unfold Pairwise; decide) (by simpa [slots] using h0.le)
        (by simpa [slots] using (Finset.card_le_card Finset.sdiff_subset).trans hdx)
        (by simpa [slots] using (Finset.card_le_card Finset.sdiff_subset).trans hdy)
        (by decide) (fun _ => by decide)
    by_cases h1 : ((S.filter (C.Adj x)) ∩ (S.filter (C.Adj y))).card = 1
    · apply hno
      let R := {i : Fin 12 // i ≠ (2 : Fin 12) ∧ i ≠ (7 : Fin 12)}
      let slots : Fin 3 → Finset R :=
        ![{⟨3, by decide⟩}, {⟨1, by decide⟩, ⟨11, by decide⟩},
          {⟨8, by decide⟩, ⟨9, by decide⟩, ⟨5, by decide⟩}]
      apply pair_by_slots C S hS hind x y hx hy hxy 2 7 (by decide) (by decide) slots
        (by unfold Pairwise; decide) (by simpa [slots] using h1.le)
        (by have : ((S.filter (C.Adj x)) \ (S.filter (C.Adj y))).card ≤ 2 := by
              rw [Finset.card_sdiff, Finset.inter_comm, h1]; omega
            simpa [slots] using this)
        (by have : ((S.filter (C.Adj y)) \ (S.filter (C.Adj x))).card ≤ 3 := by
              rw [Finset.card_sdiff, h1]; omega
            simpa [slots] using this)
        (by decide) (fun h => (nonadj_of_inter_pos C ht S x y (by omega) h).elim)
    · have hi : 2 ≤ ((S.filter (C.Adj x)) ∩ (S.filter (C.Adj y))).card := by omega
      have hc := Finset.card_union_add_card_inter (S.filter (C.Adj x)) (S.filter (C.Adj y))
      exact hu x hx y hy hxy (nonadj_of_inter_pos C ht S x y (by omega)) (by omega)
  · intro x hx y hy hxy hdx hdy hi
    by_cases h2 : ((S.filter (C.Adj x)) ∩ (S.filter (C.Adj y))).card = 2
    · apply hno
      let R := {i : Fin 12 // i ≠ (2 : Fin 12) ∧ i ≠ (7 : Fin 12)}
      let slots : Fin 3 → Finset R :=
        ![{⟨3, by decide⟩, ⟨5, by decide⟩}, {⟨1, by decide⟩, ⟨11, by decide⟩},
          {⟨8, by decide⟩, ⟨9, by decide⟩}]
      apply pair_by_slots C S hS hind x y hx hy hxy 2 7 (by decide) (by decide) slots
        (by unfold Pairwise; decide) (by simpa [slots] using h2.le)
        (by have : ((S.filter (C.Adj x)) \ (S.filter (C.Adj y))).card ≤ 2 := by
              rw [Finset.card_sdiff, Finset.inter_comm, h2]; omega
            simpa [slots] using this)
        (by have : ((S.filter (C.Adj y)) \ (S.filter (C.Adj x))).card ≤ 2 := by
              rw [Finset.card_sdiff, h2]; omega
            simpa [slots] using this)
        (by decide) (fun h => (nonadj_of_inter_pos C ht S x y (by omega) h).elim)
    · have hc := Finset.card_union_add_card_inter (S.filter (C.Adj x)) (S.filter (C.Adj y))
      exact hu x hx y hy hxy (nonadj_of_inter_pos C ht S x y (by omega)) (by omega)

private lemma branching_M1 {N : ℕ} (C : SimpleGraph (Fin N)) (ht : C.CliqueFree 3)
    (S : Finset (Fin N)) (hS : S.card = 10) (hind : C.IsIndepSet (S : Set (Fin N)))
    (hno : ¬ found M1 C) : Branching (C.induce {i | i ∉ S}) := by
  apply structure_of_adj44 C ht S hS
  · exact fun x hx y hy hxy hnot hu => hno (pair_union_gen 2 4 (by decide) (by decide) (by decide)
      C S hS hind x y hx hy hxy hnot hu)
  · intro x hx y hy hxy hdx hdy
    apply hno
    have h0 := inter_zero_of_adj C ht S x y hxy
    let R := {i : Fin 12 // i ≠ (2 : Fin 12) ∧ i ≠ (3 : Fin 12)}
    let slots : Fin 3 → Finset R :=
      ![∅, {⟨1, by decide⟩, ⟨5, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩},
        {⟨0, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}]
    apply pair_by_slots C S hS hind x y hx hy hxy.ne 2 3 (by decide) (by decide) slots
      (by unfold Pairwise; decide) (by simpa [slots] using h0.le)
      (by simpa [slots] using (Finset.card_le_card Finset.sdiff_subset).trans hdx)
      (by simpa [slots] using (Finset.card_le_card Finset.sdiff_subset).trans hdy)
      (by decide) (fun _ => by decide)

private lemma branching_M2 {N : ℕ} (C : SimpleGraph (Fin N)) (ht : C.CliqueFree 3)
    (S : Finset (Fin N)) (hS : S.card = 10) (hind : C.IsIndepSet (S : Set (Fin N)))
    (hno : ¬ found M2 C) : Branching (C.induce {i | i ∉ S}) := by
  have hu : ∀ x ∉ S, ∀ y ∉ S, x ≠ y → ¬ C.Adj x y →
      ((S.filter (C.Adj x)) ∪ (S.filter (C.Adj y))).card ≤ 5 → False :=
    fun x hx y hy hxy hnot hu => hno (pair_union_gen 0 3 (by decide) (by decide) (by decide)
      C S hS hind x y hx hy hxy hnot hu)
  apply structure_of_pair_rules C ht S hS hu
  · intro x hx y hy hxy hdx hdy
    by_cases h0 : ((S.filter (C.Adj x)) ∩ (S.filter (C.Adj y))).card = 0
    · apply hno
      let R := {i : Fin 12 // i ≠ (0 : Fin 12) ∧ i ≠ (2 : Fin 12)}
      let slots : Fin 3 → Finset R :=
        ![∅, {⟨4, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩},
          {⟨1, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩, ⟨9, by decide⟩}]
      apply pair_by_slots C S hS hind x y hx hy hxy 0 2 (by decide) (by decide) slots
        (by unfold Pairwise; decide) (by simpa [slots] using h0.le)
        (by simpa [slots] using (Finset.card_le_card Finset.sdiff_subset).trans hdx)
        (by simpa [slots] using (Finset.card_le_card Finset.sdiff_subset).trans hdy)
        (by decide) (fun _ => by decide)
    by_cases h1 : ((S.filter (C.Adj x)) ∩ (S.filter (C.Adj y))).card = 1
    · apply hno
      let R := {i : Fin 12 // i ≠ (0 : Fin 12) ∧ i ≠ (2 : Fin 12)}
      let slots : Fin 3 → Finset R :=
        ![{⟨1, by decide⟩}, {⟨4, by decide⟩, ⟨5, by decide⟩},
          {⟨3, by decide⟩, ⟨6, by decide⟩, ⟨9, by decide⟩}]
      apply pair_by_slots C S hS hind x y hx hy hxy 0 2 (by decide) (by decide) slots
        (by unfold Pairwise; decide) (by simpa [slots] using h1.le)
        (by have : ((S.filter (C.Adj x)) \ (S.filter (C.Adj y))).card ≤ 2 := by
              rw [Finset.card_sdiff, Finset.inter_comm, h1]; omega
            simpa [slots] using this)
        (by have : ((S.filter (C.Adj y)) \ (S.filter (C.Adj x))).card ≤ 3 := by
              rw [Finset.card_sdiff, h1]; omega
            simpa [slots] using this)
        (by decide) (fun h => (nonadj_of_inter_pos C ht S x y (by omega) h).elim)
    · have hi : 2 ≤ ((S.filter (C.Adj x)) ∩ (S.filter (C.Adj y))).card := by omega
      have hc := Finset.card_union_add_card_inter (S.filter (C.Adj x)) (S.filter (C.Adj y))
      exact hu x hx y hy hxy (nonadj_of_inter_pos C ht S x y (by omega)) (by omega)
  · intro x hx y hy hxy hdx hdy hi
    by_cases h2 : ((S.filter (C.Adj x)) ∩ (S.filter (C.Adj y))).card = 2
    · apply hno
      let R := {i : Fin 12 // i ≠ (1 : Fin 12) ∧ i ≠ (5 : Fin 12)}
      let slots : Fin 3 → Finset R :=
        ![{⟨0, by decide⟩, ⟨3, by decide⟩}, {⟨2, by decide⟩, ⟨8, by decide⟩},
          {⟨4, by decide⟩, ⟨6, by decide⟩}]
      apply pair_by_slots C S hS hind x y hx hy hxy 1 5 (by decide) (by decide) slots
        (by unfold Pairwise; decide) (by simpa [slots] using h2.le)
        (by have : ((S.filter (C.Adj x)) \ (S.filter (C.Adj y))).card ≤ 2 := by
              rw [Finset.card_sdiff, Finset.inter_comm, h2]; omega
            simpa [slots] using this)
        (by have : ((S.filter (C.Adj y)) \ (S.filter (C.Adj x))).card ≤ 2 := by
              rw [Finset.card_sdiff, h2]; omega
            simpa [slots] using this)
        (by decide) (fun h => (nonadj_of_inter_pos C ht S x y (by omega) h).elim)
    · have hc := Finset.card_union_add_card_inter (S.filter (C.Adj x)) (S.filter (C.Adj y))
      exact hu x hx y hy hxy (nonadj_of_inter_pos C ht S x y (by omega)) (by omega)

private lemma branching_M3 {N : ℕ} (C : SimpleGraph (Fin N)) (ht : C.CliqueFree 3)
    (S : Finset (Fin N)) (hS : S.card = 10) (hind : C.IsIndepSet (S : Set (Fin N)))
    (hno : ¬ found M3 C) : Branching (C.induce {i | i ∉ S}) := by
  apply structure_of_adj44 C ht S hS
  · exact fun x hx y hy hxy hnot hu => hno (pair_union_gen 1 4 (by decide) (by decide) (by decide)
      C S hS hind x y hx hy hxy hnot hu)
  · intro x hx y hy hxy hdx hdy
    apply hno
    have h0 := inter_zero_of_adj C ht S x y hxy
    let R := {i : Fin 12 // i ≠ (1 : Fin 12) ∧ i ≠ (6 : Fin 12)}
    let slots : Fin 3 → Finset R :=
      ![∅, {⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩},
        {⟨4, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩}]
    apply pair_by_slots C S hS hind x y hx hy hxy.ne 1 6 (by decide) (by decide) slots
      (by unfold Pairwise; decide) (by simpa [slots] using h0.le)
      (by simpa [slots] using (Finset.card_le_card Finset.sdiff_subset).trans hdx)
      (by simpa [slots] using (Finset.card_le_card Finset.sdiff_subset).trans hdy)
      (by decide) (fun _ => by decide)

-- 13-vertex star and double-star forest decomposition + kernel-checked embeddings
private def typeSize (s : ℕ × ℕ) : ℕ :=
  if s.2 = 0 then s.1 + 1 else s.1 + s.2 + 2

private def upperEdge (s : ℕ × ℕ) (i j : ℕ) : Prop :=
  i < j ∧ if s.2 = 0 then i = 0 else
    (i = 0 ∧ j ≤ s.1 + 1) ∨ (i = 1 ∧ s.1 + 2 ≤ j)

private def upperEdgeB (s : ℕ × ℕ) (i j : ℕ) : Bool :=
  Nat.blt i j &&
    if Nat.beq s.2 0 then Nat.beq i 0
    else (Nat.beq i 0 && Nat.ble j (s.1 + 1)) || (Nat.beq i 1 && Nat.ble (s.1 + 2) j)

private lemma upperEdgeB_eq (s : ℕ × ℕ) (i j : ℕ) :
    upperEdgeB s i j = true ↔ upperEdge s i j := by
  unfold upperEdgeB upperEdge
  by_cases hs : s.2 = 0
  · simp [hs, Nat.blt_eq, Nat.beq_eq]
  · have hb : Nat.beq s.2 0 = false := Bool.eq_false_iff.mpr fun h => hs (Nat.beq_eq.mp h)
    simp [hs, hb, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq]

private def shapeGraph (s : ℕ × ℕ) : SimpleGraph (Fin (typeSize s)) where
  Adj i j := upperEdge s i.val j.val ∨ upperEdge s j.val i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by intro i h; rcases h with h | h <;> exact Nat.lt_irrefl _ h.1⟩

private def forestSize : List (ℕ × ℕ) → ℕ
  | [] => 0
  | s :: ss => typeSize s + forestSize ss

private abbrev forestV : List (ℕ × ℕ) → Type
  | [] => Empty
  | s :: ss => Fin (typeSize s) ⊕ forestV ss

private def forestG : (ss : List (ℕ × ℕ)) → SimpleGraph (forestV ss)
  | [] => ⊥
  | s :: ss => SimpleGraph.sum (shapeGraph s) (forestG ss)

private def flattenEquiv : (ss : List (ℕ × ℕ)) → forestV ss ≃ Fin (forestSize ss)
  | [] =>
    { toFun := Empty.elim
      invFun := Fin.elim0
      left_inv := by intro x; cases x
      right_inv := by intro x; exact Fin.elim0 x }
  | s :: ss => (Equiv.sumCongr (Equiv.refl _) (flattenEquiv ss)).trans finSumFinEquiv

private def flatAdj : List (ℕ × ℕ) → ℕ → ℕ → Prop
  | [], _, _ => False
  | s :: ss, i, j =>
    if i < typeSize s ∧ j < typeSize s then
      upperEdge s i j ∨ upperEdge s j i
    else if typeSize s ≤ i ∧ typeSize s ≤ j then
      flatAdj ss (i - typeSize s) (j - typeSize s)
    else False

private def flatAdjB : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, _ => false
  | s :: ss, i, j =>
    if Nat.blt i (typeSize s) && Nat.blt j (typeSize s) then
      upperEdgeB s i j || upperEdgeB s j i
    else if Nat.ble (typeSize s) i && Nat.ble (typeSize s) j then
      flatAdjB ss (i - typeSize s) (j - typeSize s)
    else false

private lemma flatAdjB_eq : ∀ (ss : List (ℕ × ℕ)) (i j : ℕ),
    flatAdjB ss i j = true ↔ flatAdj ss i j
  | [], _, _ => by simp [flatAdjB, flatAdj]
  | s :: ss, i, j => by
    unfold flatAdjB flatAdj
    have hlt : (Nat.blt i (typeSize s) && Nat.blt j (typeSize s)) = true ↔
        i < typeSize s ∧ j < typeSize s := by simp [Nat.blt_eq]
    have hle : (Nat.ble (typeSize s) i && Nat.ble (typeSize s) j) = true ↔
        typeSize s ≤ i ∧ typeSize s ≤ j := by simp [Nat.ble_eq]
    by_cases h1 : i < typeSize s ∧ j < typeSize s
    · rw [if_pos (hlt.mpr h1), if_pos h1, Bool.or_eq_true, upperEdgeB_eq, upperEdgeB_eq]
    · have h1b : (Nat.blt i (typeSize s) && Nat.blt j (typeSize s)) = false :=
        Bool.eq_false_iff.mpr fun h => h1 (hlt.mp h)
      rw [h1b, if_neg (by decide), if_neg h1]
      by_cases h2 : typeSize s ≤ i ∧ typeSize s ≤ j
      · rw [if_pos (hle.mpr h2), if_pos h2, flatAdjB_eq ss]
      · have h2b : (Nat.ble (typeSize s) i && Nat.ble (typeSize s) j) = false :=
          Bool.eq_false_iff.mpr fun h => h2 (hle.mp h)
        rw [h2b, if_neg (by decide), if_neg h2]; simp

private def catalog : List (ℕ × ℕ) :=
  [(0,0), (1,0), (2,0), (1,1), (3,0), (2,1), (4,0), (2,2), (3,1), (5,0),
   (3,2), (4,1), (6,0), (3,3), (4,2), (5,1), (7,0), (4,3), (5,2), (6,1),
   (8,0), (4,4), (5,3), (6,2), (7,1), (9,0), (5,4), (6,3), (7,2), (8,1),
   (10,0), (5,5), (6,4), (7,3), (8,2), (9,1), (11,0), (10,1), (6,5),
   (7,4), (8,3), (9,2), (12,0)]

private def decode (i : ℕ) : ℕ × ℕ := catalog.getD i (0,0)
private def weight (i : ℕ) : ℕ := typeSize (decode i)

private def enumForests : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n = 0 then [[]] else []
  | fuel + 1, n, lo =>
    if n = 0 then [[]] else
      (List.range 43).flatMap fun i =>
        if lo ≤ i ∧ weight i ≤ n then
          (enumForests fuel (n - weight i) i).map (i :: ·)
        else []

private lemma weight_pos (i : ℕ) : 0 < weight i := by
  unfold weight typeSize; split <;> omega

private lemma length_le_weight_sum (xs : List ℕ) : xs.length ≤ (xs.map weight).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := weight_pos a; omega

private lemma enum_complete (fuel n lo : ℕ) (xs : List ℕ)
    (hlen : xs.length ≤ fuel)
    (hsort : xs.Pairwise (· ≤ ·))
    (hbound : ∀ a ∈ xs, a < 43)
    (hlow : ∀ a ∈ xs, lo ≤ a)
    (hsum : (xs.map weight).sum = n) : xs ∈ enumForests fuel n lo := by
  induction fuel generalizing n lo xs with
  | zero =>
    have hxs : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs; have hn : n = 0 := by simpa using hsum.symm
    subst n; simp [enumForests]
  | succ fuel ih =>
    cases xs with
    | nil =>
      have hn : n = 0 := by simpa using hsum.symm
      subst n; simp [enumForests]
    | cons a xs =>
      have hsum' : weight a + (xs.map weight).sum = n := by simpa using hsum
      have hpos := weight_pos a
      have hn : n ≠ 0 := by omega
      have ha : a < 43 := hbound a (List.mem_cons_self ..)
      have hguard : lo ≤ a ∧ weight a ≤ n := ⟨hlow a (List.mem_cons_self ..), by omega⟩
      have hlen' : xs.length ≤ fuel := by simpa using hlen
      have hp := List.pairwise_cons.mp hsort
      have htail : xs ∈ enumForests fuel (n - weight a) a :=
        ih (n - weight a) a xs hlen' hp.2
          (fun b hb => hbound b (List.mem_cons_of_mem a hb)) hp.1 (by omega)
      simp only [enumForests, if_neg hn]
      apply List.mem_flatMap.mpr
      refine ⟨a, List.mem_range.mpr ha, ?_⟩
      rw [if_pos hguard]
      exact List.mem_map.mpr ⟨xs, htail, rfl⟩

private lemma enum_complete_thirteen (xs : List ℕ)
    (hsort : xs.Pairwise (· ≤ ·))
    (hbound : ∀ a ∈ xs, a < 43)
    (hsum : (xs.map weight).sum = 13) : xs ∈ enumForests 13 13 0 :=
  enum_complete 13 13 0 xs (by rw [← hsum]; exact length_le_weight_sum xs)
    hsort hbound (fun _ _ => Nat.zero_le _) hsum

private instance forestFintype (ss : List (ℕ × ℕ)) : Fintype (forestV ss) :=
  Fintype.ofEquiv (Fin (forestSize ss)) (flattenEquiv ss).symm

private lemma flatten_adj (ss : List (ℕ × ℕ)) (x y : forestV ss) :
    (forestG ss).Adj x y ↔ flatAdj ss (flattenEquiv ss x).val (flattenEquiv ss y).val := by
  induction ss with
  | nil => cases x
  | cons s ss ih =>
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        change (shapeGraph s).Adj x y ↔ flatAdj (s :: ss) x.val y.val
        rw [flatAdj, if_pos ⟨x.isLt, y.isLt⟩]; rfl
      | inr y =>
        change (false = true) ↔ flatAdj (s :: ss) x.val (typeSize s + (flattenEquiv ss y).val)
        simp [flatAdj]
    | inr x =>
      cases y with
      | inl y =>
        change (false = true) ↔ flatAdj (s :: ss) (typeSize s + (flattenEquiv ss x).val) y.val
        simp [flatAdj]
      | inr y =>
        change (forestG ss).Adj x y ↔ flatAdj (s :: ss)
          (typeSize s + (flattenEquiv ss x).val) (typeSize s + (flattenEquiv ss y).val)
        have h1 : ¬ (typeSize s + (flattenEquiv ss x).val < typeSize s ∧
          typeSize s + (flattenEquiv ss y).val < typeSize s) := by omega
        have h2 : typeSize s ≤ typeSize s + (flattenEquiv ss x).val ∧
          typeSize s ≤ typeSize s + (flattenEquiv ss y).val := by constructor <;> omega
        rw [flatAdj, if_neg h1, if_pos h2]
        simpa using ih x y

private lemma forestSize_map_decode (xs : List ℕ) :
    forestSize (xs.map decode) = (xs.map weight).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [forestSize, weight, ih]

private def swapIso (a b : ℕ × ℕ) (ss : List (ℕ × ℕ)) :
    forestG (a :: b :: ss) ≃g forestG (b :: a :: ss) :=
  (SimpleGraph.Iso.sumAssoc (G := shapeGraph a) (H := shapeGraph b) (I := forestG ss)).symm.trans
    ((SimpleGraph.Iso.sumCongr
      (SimpleGraph.Iso.sumComm (G := shapeGraph a) (H := shapeGraph b))
      (SimpleGraph.Iso.refl (G := forestG ss))).trans
      (SimpleGraph.Iso.sumAssoc (G := shapeGraph b) (H := shapeGraph a) (I := forestG ss)))

private lemma forest_perm_iso {ss ts : List (ℕ × ℕ)} (h : ss.Perm ts) :
    Nonempty (forestG ss ≃g forestG ts) := by
  induction h with
  | nil => exact ⟨SimpleGraph.Iso.refl⟩
  | cons a _ ih =>
    obtain ⟨e⟩ := ih
    exact ⟨SimpleGraph.Iso.sumCongr (SimpleGraph.Iso.refl (G := shapeGraph a)) e⟩
  | swap a b ss => exact ⟨swapIso b a ss⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨e1⟩ := ih1; obtain ⟨e2⟩ := ih2
    exact ⟨e1.trans e2⟩

-- Fast Boolean certificate checker verified in the kernel (4-bit nibbles)
private def certVal (n i : ℕ) : ℕ := Nat.land (Nat.shiftRight n (Nat.mul 4 i)) 15

private def allLt (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => allLt p k && p k

private lemma allLt_iff (p : ℕ → Bool) (k : ℕ) :
    allLt p k = true ↔ ∀ i < k, p i = true := by
  induction k with
  | zero => simp [allLt]
  | succ k ih =>
    simp only [allLt, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases h : i < k
      · exact h1 i h
      · have : i = k := by omega
        subst this; exact h2
    · intro h; exact ⟨fun i hi => h i (by omega), h k (by omega)⟩

private def bitB (m k : ℕ) : Bool := Nat.beq ((m >>> k) % 2) 1

private lemma bitB_eq (m k : ℕ) : bitB m k = m.testBit k := by
  unfold bitB
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  by_cases h : m / 2 ^ k % 2 = 1
  · rw [h]; simp
  · have hb : Nat.beq (m / 2 ^ k % 2) 1 = false :=
      Bool.eq_false_iff.mpr fun e => h (Nat.beq_eq.mp e)
    rw [hb]; simp [h]

private def checkCert (mask : ℕ) (ss : List (ℕ × ℕ)) (n : ℕ) : Bool :=
  allLt (fun j =>
    let fj := certVal n j
    Nat.blt fj 13 &&
    allLt (fun i =>
      let fi := certVal n i
      !(Nat.beq fi fj) && (bitB mask (Nat.add (Nat.mul i 12) j) || !(flatAdjB ss fi fj))
    ) j
  ) 12

private lemma checkCert_sound {mask : ℕ} {ss : List (ℕ × ℕ)} {n : ℕ}
    (h : checkCert mask ss n = true) :
    ∃ f : Fin 12 ↪ Fin 13, ∀ i j : Fin 12, i < j →
      mask.testBit (i.val * 12 + j.val) = false →
      ¬ flatAdj ss (f i).val (f j).val := by
  have hlt : ∀ j < 12, certVal n j < 13 := fun j hj => by
    have hj' := (allLt_iff _ 12).mp h j hj
    exact Nat.blt_eq.mp (Bool.and_eq_true_iff.mp hj').1
  have hall : ∀ j < 12, ∀ i < j,
      certVal n i ≠ certVal n j ∧
      (mask.testBit (i * 12 + j) = true ∨ ¬ flatAdj ss (certVal n i) (certVal n j)) := by
    intro j hj i hij
    have hj' := (Bool.and_eq_true_iff.mp ((allLt_iff _ 12).mp h j hj)).2
    have hi' := (allLt_iff _ j).mp hj' i hij
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hi'
    refine ⟨fun e => ?_, ?_⟩
    · rw [Nat.beq_eq.mpr e] at hi'; exact Bool.noConfusion hi'.1
    · rcases hi'.2 with hb | hf
      · exact Or.inl (bitB_eq mask (i * 12 + j) ▸ hb)
      · exact Or.inr fun ha => by rw [(flatAdjB_eq ss _ _).mpr ha] at hf; exact Bool.noConfusion hf
  let fn : Fin 12 → Fin 13 := fun i => ⟨certVal n i.val, hlt i.val i.isLt⟩
  have hinj : Function.Injective fn := by
    intro i j hij
    rcases lt_trichotomy i j with hlt' | rfl | hgt
    · exact absurd (congrArg Fin.val hij) (hall j.val j.isLt i.val hlt').1
    · rfl
    · exact absurd (congrArg Fin.val hij.symm) (hall i.val i.isLt j.val hgt).1
  refine ⟨⟨fn, hinj⟩, fun i j hij hbit hadj => ?_⟩
  rcases (hall j.val j.isLt i.val hij).2 with hb | hf
  · rw [hbit] at hb; cases hb
  · exact hf hadj

private def checkRow (r : List ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let ss := r.1.map decode
  checkCert M0 ss r.2.1 &&
  checkCert M1 ss r.2.2.1 &&
  checkCert M2 ss r.2.2.2.1 &&
  checkCert M3 ss r.2.2.2.2

private def allCertData : List (List ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 55046795994981, 5778669545826, 17744216238456, 36306620676486),
   ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 55046795994981, 5778669545826, 17744216238456, 36306620676486),
   ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2], 55046797047653, 5778669545826, 17744216238456, 36306620676486),
   ([0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], 55046795994981, 5778669545826, 17744216238456, 36306620676486),
   ([0, 0, 0, 0, 0, 0, 0, 0, 0, 3], 55046795994981, 5778669611362, 17744217287032, 36306637453702),
   ([0, 0, 0, 0, 0, 0, 0, 0, 0, 4], 55046795994981, 5778669541986, 17744216234616, 36306620611206),
   ([0, 0, 0, 0, 0, 0, 0, 0, 1, 2], 55047064426341, 5778669545826, 17744216238456, 36306620676486),
   ([0, 0, 0, 0, 0, 0, 0, 0, 5], 55047600248677, 5778669488482, 17744215198072, 36306604030342),
   ([0, 0, 0, 0, 0, 0, 0, 0, 6], 55047065548645, 5778670664290, 17744217291385, 36306637519510),
   ([0, 0, 0, 0, 0, 0, 0, 1, 1, 1], 55047331874661, 5778669545826, 17744216238456, 36306620676486),
   ([0, 0, 0, 0, 0, 0, 0, 1, 3], 55047600310117, 5778669611362, 17744217287032, 36306637453702),
   ([0, 0, 0, 0, 0, 0, 0, 1, 4], 55047330891621, 5778669541986, 17744216234616, 36306620611206),
   ([0, 0, 0, 0, 0, 0, 0, 2, 2], 55047599392613, 5778669607778, 17744216238456, 36306620676486),
   ([0, 0, 0, 0, 0, 0, 0, 7], 55047599392613, 5778669607778, 17744216238456, 36306620676486),
   ([0, 0, 0, 0, 0, 0, 0, 8], 55047065532517, 5778936875362, 17744217287032, 36306637453702),
   ([0, 0, 0, 0, 0, 0, 0, 9], 55047065548901, 5778939099746, 17744217291401, 36306637523606),
   ([0, 0, 0, 0, 0, 0, 1, 1, 2], 55047064426341, 5778939029346, 17744216238471, 36306620680566),
   ([0, 0, 0, 0, 0, 0, 1, 5], 55047600248677, 5778939094882, 17744217283207, 36306637392502),
   ([0, 0, 0, 0, 0, 0, 1, 6], 55047065548645, 5779208583010, 17744216230551, 36306620553846),
   ([0, 0, 0, 0, 0, 0, 2, 3], 55046795994981, 5779208320866, 17744217279383, 36306637461622),
   ([0, 0, 0, 0, 0, 0, 2, 4], 55046795994981, 5779208320866, 17744217279399, 36306620622966),
   ([0, 0, 0, 0, 0, 0, 10], 55046526770037, 5778939095922, 17744483629446, 36306637404278),
   ([0, 0, 0, 0, 0, 0, 11], 55046796257397, 5778939099762, 17744483633542, 36306604034407),
   ([0, 0, 0, 0, 0, 0, 12], 55047065548917, 5778939099762, 17744485726857, 36306637523607),
   ([0, 0, 0, 0, 0, 1, 1, 1, 1], 55047331874661, 5779208320626, 17744216238456, 36306536864391),
   ([0, 0, 0, 0, 0, 1, 1, 3], 55047600310117, 5779208320626, 17744217287032, 36306536864391),
   ([0, 0, 0, 0, 0, 1, 1, 4], 55047330891621, 5779208320626, 17744216234616, 36306536864391),
   ([0, 0, 0, 0, 0, 1, 2, 2], 55047599392613, 5779477808754, 17744216238456, 36306536868231),
   ([0, 0, 0, 0, 0, 1, 7], 55047599392613, 5778941068946, 17744216238456, 36306536806791),
   ([0, 0, 0, 0, 0, 1, 8], 55047065532517, 5779208582786, 17744217287032, 36306536810887),
   ([0, 0, 0, 0, 0, 1, 9], 55047065548901, 5779208582786, 17744217291401, 36306536863656),
   ([0, 0, 0, 0, 0, 2, 5], 55047329839461, 5779209307810, 17744217286537, 36306536876696),
   ([0, 0, 0, 0, 0, 2, 6], 55047329839461, 5779477743250, 17744212048521, 36306536933561),
   ([0, 0, 0, 0, 0, 3, 3], 55047600306277, 5779208255106, 17744217286552, 36306553642152),
   ([0, 0, 0, 0, 0, 3, 4], 55047330887781, 5779208255106, 17744212048536, 36306553707432),
   ([0, 0, 0, 0, 0, 4, 4], 55047598340709, 6878986474866, 17744213096346, 36310865451943),
   ([0, 0, 0, 0, 0, 13], 55047598336629, 7978496005506, 17744481535659, 36315177192358),
   ([0, 0, 0, 0, 0, 14], 55047065548918, 6878450723698, 17744502500233, 36315193969558),
   ([0, 0, 0, 0, 0, 15], 55047065548918, 6878450727538, 17744502504073, 36310932490903),
   ([0, 0, 0, 0, 0, 16], 55047065548918, 6878450727538, 17744502504073, 36310932490903),
   ([0, 0, 0, 0, 1, 1, 1, 2], 55047599380598, 6878989370754, 17744501451141, 36310848611736),
   ([0, 0, 0, 0, 1, 1, 5], 55047329831286, 6878720935330, 17744502495877, 36310848554392),
   ([0, 0, 0, 0, 1, 1, 6], 55047329831286, 6878989370770, 17744495164041, 36310848677305),
   ([0, 0, 0, 0, 1, 2, 3], 55047600298087, 7978231444866, 17744502499477, 36310848619945),
   ([0, 0, 0, 0, 1, 2, 4], 55047598332534, 7978231444866, 17744498309781, 36315110087592),
   ([0, 0, 0, 0, 1, 10], 55047059232951, 9077207516562, 17744767797173, 36319405054887),
   ([0, 0, 0, 0, 1, 11], 55047334025607, 7978231838082, 17744787716757, 36315227461032),
   ([0, 0, 0, 0, 1, 12], 55047334025607, 7978231838082, 17744787716757, 36315227461032),
   ([0, 0, 0, 0, 2, 2, 2], 55047596235128, 9078012560786, 17744781425061, 36319421834681),
   ([0, 0, 0, 0, 2, 7], 55047596235385, 10176987317666, 17745054034101, 36323716801976),
   ([0, 0, 0, 0, 2, 8], 55047327734216, 10176987317666, 17745054034117, 36323716801976),
   ([0, 0, 0, 0, 2, 9], 55047596235416, 9078012560786, 17745072909221, 36319421834681),
   ([0, 0, 0, 0, 3, 5], 55047596235399, 7978232497570, 17745048800166, 36315109967512),
   ([0, 0, 0, 0, 3, 6], 55047596235415, 7978500933010, 17745048800166, 36315110090425),
   ([0, 0, 0, 0, 4, 5], 55047350815094, 6947170198642, 17745336101317, 36311200926359),
   ([0, 0, 0, 0, 4, 6], 55047350798230, 6947439686770, 17745352879285, 36311066716281),
   ([0, 0, 0, 0, 17], 55046829524901, 8115933910146, 17744502569354, 36315714063269),
   ([0, 0, 0, 0, 18], 55047082326134, 6947170200434, 17744502569609, 36311200861079),
   ([0, 0, 0, 0, 19], 55047082326134, 6947170204274, 17744502569609, 36311200926359),
   ([0, 0, 0, 0, 20], 55047082326134, 6947170204274, 17744502569609, 36311200926359),
   ([0, 0, 0, 1, 1, 1, 1, 1], 55047348642951, 8047481636498, 17744786729286, 36315428730441),
   ([0, 0, 0, 1, 1, 1, 3], 55047617078407, 8047213201074, 17744787777862, 36315428734537),
   ([0, 0, 0, 1, 1, 1, 4], 55047347659911, 8047481636514, 17744786725446, 36315428664906),
   ([0, 0, 0, 1, 1, 2, 2], 55047616160903, 9146724759186, 17744786729286, 36315428734539),
   ([0, 0, 0, 1, 1, 7], 55047615112343, 10246504810146, 17744785684806, 36323985238856),
   ([0, 0, 0, 1, 1, 8], 55047350805656, 9146725086866, 17744785688902, 36319790868041),
   ([0, 0, 0, 1, 1, 9], 55047350805656, 9146725086866, 17745072994886, 36319790868041),
   ([0, 0, 0, 1, 2, 5], 55047345562825, 11345479583410, 17745071929926, 36328296986185),
   ([0, 0, 0, 1, 2, 6], 55047614063785, 10246504826530, 17745071929926, 36324002018890),
   ([0, 0, 0, 1, 3, 3], 55047614063768, 9146724763314, 17745066699847, 36319690147657),
   ([0, 0, 0, 1, 3, 4], 55047614063784, 9146993198754, 17745335130951, 36319690078026),
   ([0, 0, 0, 1, 4, 4], 55047367447719, 8115932861826, 17745353997126, 36315764206408),
   ([0, 0, 0, 1, 13], 55046846305446, 9284163954066, 17745640262727, 36320327412553),
   ([0, 0, 0, 1, 14], 55047099102343, 8115664497538, 17744787847753, 36315764267848),
   ([0, 0, 0, 1, 15], 55047099102343, 8115664501378, 17744787847753, 36315764333128),
   ([0, 0, 0, 1, 16], 55047099102343, 8115664501378, 17744787847753, 36315764333128),
   ([0, 0, 0, 2, 2, 3], 55047650632888, 9284700821138, 17745350921031, 36320226691657),
   ([0, 0, 0, 2, 2, 4], 55047700055158, 11415004403634, 17745350921031, 36328581744459),
   ([0, 0, 0, 2, 10], 55047132636343, 9284164017042, 17745065790027, 36320327347017),
   ([0, 0, 0, 2, 11], 72639301903192, 9284164017042, 17745065790282, 36320327347017),
   ([0, 0, 0, 2, 12], 72639301923672, 9284164017042, 17745065790282, 36320327347017),
   ([0, 0, 0, 3, 7], 55047633995159, 10315225663394, 17744779463003, 36333178702150),
   ([0, 0, 0, 3, 8], 55047401141353, 10451321378722, 17744527797337, 36337171802969),
   ([0, 0, 0, 3, 9], 90231739663256, 10451321379746, 17745064676186, 36324890749766),
   ([0, 0, 0, 4, 7], 72639803262870, 6947991234450, 17744847817287, 36311201921415),
   ([0, 0, 0, 4, 8], 72639536855400, 9145674413970, 17749056539287, 36311185267320),
   ([0, 0, 0, 4, 9], 72639581938521, 10451068368546, 17749056539546, 36307611723705),
   ([0, 0, 0, 5, 5], 72639804118950, 11619820918962, 17744813079642, 36316569319514),
   ([0, 0, 0, 5, 6], 72639868265306, 11619299522226, 17749324974970, 36311201786745),
   ([0, 0, 0, 6, 6], 72639801162345, 10245186832290, 17749324958631, 36311201786745),
   ([0, 0, 0, 21], 90232003971705, 10314191520930, 17753636768676, 36315766238025),
   ([0, 0, 0, 22], 90231202690980, 8115966483330, 17753092438410, 36315716160420),
   ([0, 0, 0, 23], 90231437637750, 6947188951410, 17748797532600, 36311168485815),
   ([0, 0, 0, 24], 72638998817910, 6947186920050, 17748797536905, 36311185263255),
   ([0, 0, 0, 25], 72639268370550, 6947186981490, 17748797536905, 36311201974935),
   ([0, 0, 1, 1, 1, 1, 2], 72639283688856, 9215462192946, 17749366973271, 36320009992026),
   ([0, 0, 1, 1, 1, 5], 72639818462632, 10314974017330, 17749365932887, 36324355290970),
   ([0, 0, 1, 1, 1, 6], 72639553172905, 10314974017330, 17749111124826, 36324355290970),
   ([0, 0, 1, 1, 2, 3], 72639817414073, 12513997014834, 17749652177751, 36332878182234),
   ([0, 0, 1, 1, 2, 4], 72639817414074, 11414753822514, 17749652177751, 36328583214939),
   ([0, 0, 1, 1, 10], 72639301531032, 9283913427762, 17750221558616, 36320328694617),
   ([0, 0, 1, 1, 11], 72639301531032, 9283913431602, 17749368091482, 36320328759897),
   ([0, 0, 1, 1, 12], 72639301531032, 9283913431602, 17749368091482, 36320328759897),
   ([0, 0, 1, 2, 2, 2], 72639049856442, 12583253403698, 17749932217176, 36333163001948),
   ([0, 0, 1, 2, 7], 72639335069112, 12583253469490, 17750217433945, 36333179779420),
   ([0, 0, 1, 2, 8], 90231504335977, 10452412951346, 17749647082331, 36324891835226),
   ([0, 0, 1, 2, 9], 90231504352361, 10452412951346, 17749647082331, 36324891835226),
   ([0, 0, 1, 3, 5], 72639837345448, 13682229348658, 17749109093226, 36337458101098),
   ([0, 0, 1, 3, 6], 107823942030505, 11619838749490, 17749109093226, 36329455237975),
   ([0, 0, 1, 4, 5], 90232006613159, 8115702188594, 17749127246681, 36315766405784),
   ([0, 0, 1, 4, 6], 90231785354346, 11619585799986, 17753637831595, 36312192923834),
   ([0, 0, 1, 17], 107823405185189, 9284215413554, 17757672682394, 36320280591269),
   ([0, 0, 1, 18], 107823640066439, 8115436833074, 17753377776569, 36315732916664),
   ([0, 0, 1, 19], 90231201311879, 8115434801714, 17753377780634, 36315749694104),
   ([0, 0, 1, 20], 90231470799239, 8115434863154, 17753377780634, 36315766405784),
   ([0, 0, 2, 2, 5], 107823975597434, 13682264983858, 17753423262569, 36329390554199),
   ([0, 0, 2, 2, 6], 73739379898981, 11619872295730, 17770083959669, 53907834054841),
   ([0, 0, 2, 3, 3], 125416411194809, 13819148192306, 17754462204794, 36338012732264),
   ([0, 0, 2, 3, 4], 73738238061466, 11552243336754, 17753690391419, 36321036613979),
   ([0, 0, 2, 4, 4], 107824257664379, 9284219587378, 17758470968264, 36333970798679),
   ([0, 0, 2, 13], 125416443700619, 10452464323378, 17762782712774, 36333921515864),
   ([0, 0, 2, 14], 73738813528246, 9215249500978, 17762799363014, 53912483407033),
   ([0, 0, 2, 15], 108922915695688, 9283954231858, 17826341958298, 53912500185673),
   ([0, 0, 2, 16], 108923185183048, 9283952200498, 17826341958298, 53912516897353),
   ([0, 0, 3, 10], 90231504398775, 9283935419202, 17754210477255, 36324792487035),
   ([0, 0, 3, 11], 127614848220312, 9283935419202, 17761189803210, 71504701893177),
   ([0, 0, 3, 12], 127615117703832, 9283935419202, 17891102011962, 71504701893177),
   ([0, 0, 4, 10], 73738779977911, 13956905846578, 17818607527561, 53924779039336),
   ([0, 0, 4, 11], 73739082033496, 9282844894867, 17817767758486, 53899629926056),
   ([0, 0, 4, 12], 126515656415817, 9282844896147, 17830905426522, 53917081347402),
   ([0, 0, 5, 7], 73739314563991, 11620949178178, 17817567340216, 53916188961931),
   ([0, 0, 5, 8], 73739098552921, 13613594794050, 17818036258471, 53899898349481),
   ([0, 0, 5, 9], 145207320525401, 10451076000611, 17833953707611, 71483394926521),
   ([0, 0, 6, 7], 73739314890646, 6947991234451, 17818051791751, 53903387965831),
   ([0, 0, 6, 8], 73739048483176, 9145674413971, 17817784404631, 53903371311736),
   ([0, 0, 6, 9], 73739362069081, 10451076720291, 17818037287846, 53899797768121),
   ([0, 0, 26], 92431027223161, 10314191520676, 17891085159331, 71500138326841),
   ([0, 0, 27], 92430225946531, 8115965434756, 17890531326346, 71500088249251),
   ([0, 0, 28], 92430444116086, 6946917370291, 17881941518776, 71495539526071),
   ([0, 0, 29], 73738510706806, 6947186920051, 17817515961481, 53903371192711),
   ([0, 0, 30], 73738779998326, 6947186981491, 17817517013641, 53903388019351),
   ([0, 1, 1, 1, 1, 1, 1], 91328850724521, 10381563705411, 17822667748456, 53916643117163),
   ([0, 1, 1, 1, 1, 3], 91328850724521, 10381563709507, 17822666703976, 53925233051754),
   ([0, 1, 1, 1, 1, 4], 91328850724521, 11481075267651, 17822411900011, 53920938084459),
   ([0, 1, 1, 1, 2, 2], 91328848627386, 12580586899523, 17822952952936, 53916911553386),
   ([0, 1, 1, 1, 7], 91328849680075, 12580586899523, 17822162469991, 53921474956136),
   ([0, 1, 1, 1, 8], 91328868562601, 10450283308867, 17823182730346, 53916911488106),
   ([0, 1, 1, 1, 9], 91328868562601, 10450283313731, 140821941039686, 53916911553386),
   ([0, 1, 1, 2, 5], 91328934614696, 13748818049347, 17822142739561, 53921474628715),
   ([0, 1, 1, 2, 6], 108921071383930, 11618514402115, 17838803436661, 53921474628715),
   ([0, 1, 1, 3, 3], 91328884287116, 10450284300867, 17823181681786, 53930064563048),
   ([0, 1, 1, 3, 4], 91328868562857, 12786745309251, 17822409868411, 53913153456507),
   ([0, 1, 1, 4, 4], 108921037830568, 11481097291843, 17827190445256, 53912349199273),
   ([0, 1, 1, 13], 126513240652198, 11549833545283, 17831502189766, 53916913650598),
   ([0, 1, 1, 14], 126513207098008, 9282074102083, 17831518840006, 53912349199033),
   ([0, 1, 1, 15], 108921036778648, 9282072070723, 123229469848138, 53912349199273),
   ([0, 1, 1, 16], 108921037830808, 9282072132163, 105637283869258, 53912349199273),
   ([0, 1, 2, 2, 3], 126513256375948, 13817555409475, 17896147891066, 71522252634968),
   ([0, 1, 2, 2, 4], 179289781987768, 12786778855491, 17899719279451, 71492455418235),
   ([0, 1, 2, 10], 144105474913948, 10381618338627, 17904467289031, 71509099689402),
   ([0, 1, 2, 11], 127612751162457, 10450323069507, 17904769282906, 71509099690842),
   ([0, 1, 2, 12], 127612752214617, 10450321038147, 123229747855947, 71509099690842),
   ([0, 1, 3, 7], 108921071434424, 12580609935443, 17963896390471, 53904836155514),
   ([0, 1, 3, 8], 161697578198924, 10450304255827, 17964916650826, 53904302364554),
   ([0, 1, 3, 9], 146304416304041, 10450304256851, 140821932720731, 89101284686666),
   ([0, 1, 4, 7], 92428345056135, 13955044628547, 17908763362246, 71496481155000),
   ([0, 1, 4, 8], 92428380633705, 9213336926100, 17909031809896, 71496481155000),
   ([0, 1, 4, 9], 145204955016026, 10450288195236, 70473341321835, 71496212719545),
   ([0, 1, 5, 5], 92428345781400, 11618553186387, 17969182188361, 71496749578425),
   ([0, 1, 5, 6], 162797074233510, 11618519365236, 17976393384811, 71496481142970),
   ([0, 1, 6, 6], 92428393282410, 10312849344420, 70461736714935, 71499970816185),
   ([0, 1, 21], 111120090942330, 10381585597605, 88058234503860, 89096721310905),
   ([0, 1, 22], 111120061413540, 9282074035365, 88057697317530, 89096721308580),
   ([0, 1, 23], 111120011147655, 8113823074740, 88049107509945, 89092155808440),
   ([0, 1, 24], 92428346108295, 8113824189060, 88049107514010, 71499970759320),
   ([0, 1, 25], 92428347029895, 8113824250500, 70461216436890, 71499970812840),
   ([0, 2, 2, 2, 2], 146304498177900, 13955027855700, 35410837740632, 55016505657947),
   ([0, 2, 2, 7], 163896684218220, 13955044632660, 35410049354327, 55021070236742),
   ([0, 2, 2, 8], 91400004334697, 10450305304485, 35415365433242, 55002769697657),
   ([0, 2, 2, 9], 146372917738346, 11622588115796, 35563310269547, 90175009761209),
   ([0, 2, 3, 5], 182588315818140, 11618553190500, 35410014616682, 55029157901642),
   ([0, 2, 3, 6], 165064574516410, 11622571334500, 35431152798602, 55008153090122),
   ([0, 2, 4, 5], 216673223473515, 6945674855625, 35414543354792, 55021087194182),
   ([0, 2, 4, 6], 91400285418602, 11618537195445, 35414795193527, 55002770488442),
   ([0, 2, 17], 179360363988407, 8113924887690, 35419123588277, 55025601382727),
   ([0, 2, 18], 129880226937269, 9286092245429, 105714240954809, 107783032445624),
   ([0, 2, 19], 111188511570584, 9286092311189, 105714240958874, 90190847396504),
   ([0, 2, 20], 111188512553624, 9286092372629, 88126349881754, 90190847450024),
   ([0, 3, 3, 3], 127613020169641, 10175730379381, 52938834293882, 124264989350250),
   ([0, 3, 3, 4], 183688046688616, 12787013744836, 52938062480507, 124264720914795),
   ([0, 3, 4, 4], 110020865590651, 11275225094326, 52942843057352, 38532994058327),
   ([0, 3, 13], 127613051626891, 11275241871031, 52947154801862, 38532944775512),
   ([0, 3, 14], 148640576973238, 9282421302676, 52947171452102, 126484661185318),
   ([0, 3, 15], 129948878383768, 9290396674708, 123371203768618, 108887911680553),
   ([0, 3, 16], 129948879366808, 9290394643348, 105779017789738, 108887911738153),
   ([0, 4, 4, 4], 108992388629882, 11280569714867, 35410517859512, 55007345686922),
   ([0, 4, 13], 126584574666122, 11280854927027, 35410534702262, 55011908893802),
   ([0, 4, 14], 73807533004982, 9288746313107, 35409516546437, 55024008600152),
   ([0, 4, 15], 129880218680233, 10454340160198, 123310990471498, 107770149587608),
   ([0, 4, 16], 129880218680233, 10454340225958, 105723099394378, 107770149641128),
   ([0, 5, 10], 73806207674807, 9081095759507, 52934287599047, 54995807151977),
   ([0, 5, 11], 148640585493417, 9287139899027, 52945293456842, 54995005974137),
   ([0, 5, 12], 148640585493417, 10458636233637, 123375431758122, 126479293524777),
   ([0, 6, 10], 73807499454647, 9151308408467, 35410793571977, 55024290667112),
   ([0, 6, 11], 73807801510232, 9287139899027, 35409953802902, 54999141553832),
   ([0, 6, 12], 143420925496122, 10476561634722, 123319848907077, 125362336738137),
   ([0, 7, 7], 162937193572262, 11629505570642, 53062364940887, 73712767908902),
   ([0, 7, 8], 92568235438697, 13484745779282, 53076268857242, 73694433815417),
   ([0, 7, 9], 167332283165606, 10458619456421, 53155764748907, 91278816356281),
   ([0, 8, 8], 73806476180057, 9149969381267, 52933688870567, 54999577831352),
   ([0, 8, 9], 167538684794276, 10455640163747, 52949606319707, 54999309395897),
   ([0, 9, 9], 73808081545817, 10455371728547, 35410223332262, 54999309395897),
   ([0, 31], 92568498678377, 10459951907492, 53075440597922, 73695319859897),
   ([0, 32], 92568466172537, 10322781455012, 53075457248162, 73699161582377),
   ([0, 33], 92567664900002, 8124554320772, 53074903349642, 73699111504802),
   ([0, 34], 92567866292342, 6955507304882, 53062018640312, 73694561733047),
   ([0, 35], 73808035293302, 6952554572147, 52933168573577, 55002899647127),
   ([0, 36], 73807499475062, 6951481948787, 35409703058057, 55002899647127),
   ([1, 1, 1, 1, 1, 2], 110089017333690, 12653887670612, 223211439817013, 72574267251066),
   ([1, 1, 1, 1, 5], 110089083393960, 11623095646292, 204519745294645, 72574535686266),
   ([1, 1, 1, 1, 6], 73186624632250, 169737449158450, 185828047630645, 72574535686266),
   ([1, 1, 1, 2, 3], 127681219110540, 13822118824532, 148445506879797, 72574535490172),
   ([1, 1, 1, 2, 4], 180457744722360, 12791342286932, 148445248930107, 72574803925371),
   ([1, 1, 1, 10], 145273437648540, 10454948423252, 167137440473397, 72574268365497),
   ([1, 1, 1, 11], 73117921949097, 151114470963762, 167137172042037, 72574268365737),
   ([1, 1, 1, 12], 73049219249577, 133591004396082, 148445507924277, 72574268365737),
   ([1, 1, 2, 2, 2], 146372949219180, 13959591258452, 111062397980984, 72575073475212),
   ([1, 1, 2, 7], 163965135259500, 13959608035412, 111061607498039, 72575075768442),
   ([1, 1, 2, 8], 160872675911564, 10454868707237, 111062627758394, 72574541977482),
   ([1, 1, 2, 9], 90710141547626, 152351421524786, 167137490788661, 90166453381049),
   ([1, 1, 3, 5], 182656766859420, 11623116593252, 204520291615030, 72574805239993),
   ([1, 1, 3, 6], 108371013489850, 171111838672690, 185829130813750, 72574536804538),
   ([1, 1, 4, 5], 216741674514795, 6950238258377, 111061575905594, 90166184888984),
   ([1, 1, 4, 6], 160872676964519, 11623100598197, 111061320188219, 90166184945849),
   ([1, 1, 17], 125757057907109, 8118488290442, 129753525104954, 107758640470949),
   ([1, 1, 18], 125757007575704, 114830610188594, 129753525104954, 107758369938104),
   ([1, 1, 19], 90572667989144, 114830608157234, 129753525104954, 90166184888984),
   ([1, 1, 20], 108096135608984, 97238438951474, 111061827563834, 90166184942504),
   ([1, 2, 2, 5], 110157753976186, 11627135785142, 73691077325161, 107759717079419),
   ([1, 2, 2, 6], 109470575392075, 64390524618676, 73707738022261, 73674114512986),
   ([1, 2, 3, 3], 127749922252201, 13826175756917, 73692116267386, 125351632853354),
   ([1, 2, 3, 4], 183824948771176, 12813303621827, 73691344454011, 125351364417899),
   ([1, 2, 4, 4], 110157767673211, 12795366693062, 73696125030856, 73674399725911),
   ([1, 2, 13], 127749953709451, 12795383469767, 73700436775366, 73674417550936),
   ([1, 2, 14], 144517441436233, 62054147597716, 73700453425606, 73674702755416),
   ([1, 2, 15], 109333101849673, 133591045196338, 148445499670843, 108857061526168),
   ([1, 2, 16], 126856569469513, 115998873897778, 129753802129723, 108857061579688),
   ([1, 3, 10], 144311364974236, 10463269893797, 167136407699787, 90167277561705),
   ([1, 3, 11], 128093468638377, 151114492951362, 167137699541322, 90166476383865),
   ([1, 3, 12], 145616936254377, 133591026383682, 148445498556747, 127549830900537),
   ([1, 4, 10], 92565551081911, 4653492888152, 73691864539591, 73673928783481),
   ([1, 4, 11], 126994024127562, 62054051133076, 73698843865546, 73673660405416),
   ([1, 4, 12], 144517491743562, 133591010649507, 148449456865707, 126449248676697),
   ([1, 5, 7], 91534775450296, 13967875004537, 92374204793191, 73674096682936),
   ([1, 5, 8], 161903451481996, 10472031791012, 92375225053546, 73674096682936),
   ([1, 5, 9], 163277858552666, 152351427798371, 167141422973291, 73673828247481),
   ([1, 6, 7], 92565515574151, 59717652760756, 73690796958136, 73673391913351),
   ([1, 6, 8], 92565551151721, 4658066846297, 73691282588071, 73673375259256),
   ([1, 6, 9], 162178407750731, 63222282962596, 73703156728171, 73673828247481),
   ([1, 26], 111325980932986, 80745766372261, 92387561537971, 92365358934841),
   ([1, 27], 111325951408291, 79646254810021, 92387024286106, 92365308857251),
   ([1, 28], 111325884365191, 78478003849651, 92374139576761, 92365054052791),
   ([1, 29], 91534724475271, 78478004963971, 92374139580826, 73673391966871),
   ([1, 30], 92565517547911, 60885818980996, 73691031843226, 73673391966871),
   ([2, 2, 2, 3], 126585733949068, 31415662762563, 36587845563258, 127549046483116),
   ([2, 2, 2, 4], 179362259560888, 26881036146243, 36591416951643, 127549047401611),
   ([2, 2, 10], 144177952487068, 31553386862403, 36596164961223, 145141234559356),
   ([2, 2, 11], 127685228735577, 152218089839427, 36596466955098, 39674824074873),
   ([2, 2, 12], 127685229787737, 134763325971267, 148518397919307, 78136503712602),
   ([2, 3, 7], 108993549007544, 29217430194003, 36655594062663, 163834537605196),
   ([2, 3, 8], 161770055772044, 28059932342178, 36656614323018, 216610558936906),
   ([2, 3, 9], 146376893877161, 152355478457171, 167210094346331, 96871228650678),
   ([2, 4, 7], 92500822629255, 31560264476793, 36600461034438, 162733420477036),
   ([2, 4, 8], 92500858206825, 28047843276708, 36600729482088, 215509976451946),
   ([2, 4, 9], 145277432589146, 152355461674676, 92463842312235, 92429884368825),
   ([2, 5, 5], 92500823354520, 29216074381428, 36660879860553, 181425382590796),
   ([2, 5, 6], 162869551806630, 29237003732658, 36668091057003, 40778893932618),
   ([2, 6, 6], 92500870855530, 29216075167668, 92456197128375, 39678310399098),
   ([2, 21], 111192568515450, 29216360379573, 111152189767860, 40782385429578),
   ([2, 22], 111192538986660, 99510217458870, 111151652581530, 111121583086500),
   ([2, 23], 111192488720775, 97242458016180, 111138767872185, 111121311505080),
   ([2, 24], 92500823681415, 97242458081940, 111138767876250, 75936941460120),
   ([2, 25], 92500824603015, 79650272098965, 92455660138650, 92429615930280),
   ([3, 3, 5], 182725486336156, 46803193714788, 204662025535510, 108862866409562),
   ([3, 3, 6], 183146058619735, 169814522598835, 185970864734230, 59384709036122),
   ([3, 4, 5], 216810393991531, 42130315379913, 111203309826074, 91271438288747),
   ([3, 4, 6], 182046541749355, 46803177719733, 111203054108699, 58284393938042),
   ([3, 17], 148855037107034, 43298565411978, 129895259025434, 63783308134727),
   ([3, 18], 148855040121269, 114701525326739, 129895259025434, 108990991997624),
   ([3, 19], 129063829904024, 114838932757139, 129895259025434, 91398806948504),
   ([3, 20], 130094623038104, 97246761458579, 111203561484314, 91398807002024),
   ([4, 4, 5], 179364104521878, 24544287638643, 36514054982568, 55089806670918),
   ([4, 4, 6], 91404580385898, 29216066815923, 36514306821303, 55071489965178),
   ([4, 17], 179364658955703, 25712800863363, 36518635216053, 55094320859463),
   ([4, 18], 129884253469109, 115796750384039, 129835029012659, 124670558640824),
   ([4, 19], 111192538102424, 116002891971269, 129835029016634, 107048309856824),
   ([4, 20], 111192539085464, 98410705992614, 111151921279034, 107009655217064),
   ([5, 13], 126586822878603, 46391162918583, 55077458580678, 55064324257368),
   ([5, 14], 148648898468278, 44467061826963, 55077475230918, 55064609461848),
   ([5, 15], 129957199878808, 133461951912868, 148591167844378, 108032125815448),
   ([5, 16], 129957200861848, 116007188044708, 129899470303258, 108032125868968),
   ([6, 13], 126588869633418, 28873040971443, 36510046330038, 55080628370538),
   ([6, 14], 73811827972278, 26880932357523, 36509028174213, 55092728076888),
   ([6, 15], 129884245212073, 133619699155873, 148531290157108, 124709215972153),
   ([6, 16], 129884245212073, 116029392684193, 129848182419508, 124670561790793),
   ([7, 10], 92573872581047, 49149867874113, 55287862632903, 73859336641113),
   ([7, 11], 148648897550997, 151122807102372, 55288164626778, 57335696041593),
   ([7, 12], 148648898534037, 133599340534692, 148591436476437, 143457012984597),
   ([8, 10], 73810502642103, 44261172881043, 55064591377863, 55068129408633),
   ([8, 11], 148648906988457, 44467217020563, 55075597235658, 55067861030568),
   ([8, 12], 148648906988457, 133612468700322, 148595731443732, 125693032442697),
   ([9, 10], 73811794421943, 26743494452883, 36510305199753, 55093010143848),
   ([9, 11], 73812096477528, 26879325943443, 36509465430678, 55067861030568),
   ([9, 12], 186398657479602, 134794105390257, 148544443535412, 142331467906122),
   ([37], 73812330260598, 42132631693683, 55063472352393, 55097372080518),
   ([38], 92577088608873, 45644323996068, 55274463853473, 73832758813113),
   ([39], 92577056103033, 45507153543588, 55274480503713, 73836600535833),
   ([40], 92576254834593, 43308925361028, 55273926539658, 73836550458273),
   ([41], 92576439449718, 42139879393713, 55256746928568, 73831999637943),
   ([42], 73811794442358, 24543667993203, 36509214685833, 55071619123863)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem allCertData_valid : allCertData.all checkRow = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem enum_eq_allCertData : enumForests 13 13 0 = allCertData.map Prod.fst := by decide +kernel

private lemma sorted_embedding (mask : ℕ)
    (hmask : mask = M0 ∨ mask = M1 ∨ mask = M2 ∨ mask = M3)
    (xs : List ℕ)
    (hsort : xs.Pairwise (· ≤ ·))
    (hbound : ∀ a ∈ xs, a < 43)
    (hsum : (xs.map weight).sum = 13) :
    ∃ f : Fin 12 ↪ Fin 13, ∀ i j : Fin 12, i < j →
      mask.testBit (i.val * 12 + j.val) = false →
      ¬ flatAdj (xs.map decode) (f i).val (f j).val := by
  have hm := enum_complete_thirteen xs hsort hbound hsum
  rw [enum_eq_allCertData] at hm
  obtain ⟨r, hr, hys⟩ := List.mem_map.mp hm
  subst hys
  have hchk := List.all_eq_true.mp allCertData_valid r hr
  simp only [checkRow, Bool.and_eq_true] at hchk
  rcases hmask with rfl | rfl | rfl | rfl
  · exact checkCert_sound hchk.1.1.1
  · exact checkCert_sound hchk.1.1.2
  · exact checkCert_sound hchk.1.2
  · exact checkCert_sound hchk.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem catalog_small_complete : ∀ a b : Fin 13,
    (b.val = 0 ∨ (0 < b.val ∧ b.val ≤ a.val)) →
    typeSize (a.val, b.val) ≤ 13 → (a.val, b.val) ∈ catalog := by decide

private lemma catalog_complete (s : ℕ × ℕ)
    (hv : s.2 = 0 ∨ (0 < s.2 ∧ s.2 ≤ s.1))
    (hs : typeSize s ≤ 13) : s ∈ catalog := by
  have ha : s.1 < 13 := by unfold typeSize at hs; split at hs <;> omega
  have hb : s.2 < 13 := by unfold typeSize at hs; split at hs <;> omega
  exact catalog_small_complete ⟨s.1, ha⟩ ⟨s.2, hb⟩ hv hs

private lemma typeSize_le_forestSize (ss : List (ℕ × ℕ)) :
    ∀ s ∈ ss, typeSize s ≤ forestSize ss := by
  induction ss with
  | nil => simp
  | cons a ss ih =>
    intro s hs
    rcases List.mem_cons.mp hs with h | h
    · subst s; simp only [forestSize]; omega
    · have hh := ih s h; simp only [forestSize]; omega

private lemma decode_idxOf (s : ℕ × ℕ) (hs : s ∈ catalog) : decode (catalog.idxOf s) = s := by
  unfold decode
  rw [List.getD_eq_getElem?_getD, List.getElem?_idxOf hs]; rfl

private lemma decode_encode (ss : List (ℕ × ℕ)) (hm : ∀ s ∈ ss, s ∈ catalog) :
    (ss.map catalog.idxOf).map decode = ss := by
  calc
    (ss.map catalog.idxOf).map decode = ss.map id := by
      rw [List.map_map]; apply List.map_congr_left; intro s hs; exact decode_idxOf s (hm s hs)
    _ = ss := List.map_id ss

private lemma sorted_recursive_embedding (mask : ℕ)
    (hmask : mask = M0 ∨ mask = M1 ∨ mask = M2 ∨ mask = M3)
    (xs : List ℕ)
    (hsort : xs.Pairwise (· ≤ ·))
    (hbound : ∀ a ∈ xs, a < 43)
    (hsum : (xs.map weight).sum = 13) :
    ∃ f : Fin 12 ↪ forestV (xs.map decode), ∀ i j : Fin 12, i < j →
      mask.testBit (i.val * 12 + j.val) = false →
      ¬ (forestG (xs.map decode)).Adj (f i) (f j) := by
  obtain ⟨f, hf⟩ := sorted_embedding mask hmask xs hsort hbound hsum
  have hs : forestSize (xs.map decode) = 13 := (forestSize_map_decode xs).trans hsum
  let e : forestV (xs.map decode) ≃ Fin 13 := (flattenEquiv (xs.map decode)).trans (finCongr hs)
  have he (k : Fin 13) : (flattenEquiv (xs.map decode) (e.symm k)).val = k.val := by simp [e]
  refine ⟨f.trans e.symm.toEmbedding, ?_⟩
  intro i j hij hbit hadj
  change (forestG (xs.map decode)).Adj (e.symm (f i)) (e.symm (f j)) at hadj
  have ha := (flatten_adj (xs.map decode) (e.symm (f i)) (e.symm (f j))).mp hadj
  rw [he, he] at ha
  exact hf i j hij hbit ha

private lemma forest_embedding (mask : ℕ)
    (hmask : mask = M0 ∨ mask = M1 ∨ mask = M2 ∨ mask = M3)
    (ss : List (ℕ × ℕ))
    (hvalid : ∀ s ∈ ss, s.2 = 0 ∨ (0 < s.2 ∧ s.2 ≤ s.1))
    (hsize : forestSize ss = 13) :
    ∃ f : Fin 12 ↪ forestV ss, ∀ i j : Fin 12, i < j →
      mask.testBit (i.val * 12 + j.val) = false →
      ¬ (forestG ss).Adj (f i) (f j) := by
  have hm : ∀ s ∈ ss, s ∈ catalog := fun s hs =>
    catalog_complete s (hvalid s hs) (by rw [← hsize]; exact typeSize_le_forestSize ss s hs)
  let xs := ss.map catalog.idxOf
  have hdecode : xs.map decode = ss := decode_encode ss hm
  have hbound : ∀ a ∈ xs, a < 43 := by
    intro a ha; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
    have hh := List.idxOf_lt_length_of_mem (hm s hs)
    simpa only [catalog, List.length_cons, List.length_nil] using hh
  have hsum : (xs.map weight).sum = 13 := by rw [← forestSize_map_decode, hdecode, hsize]
  let ys := xs.mergeSort (· ≤ ·)
  have hp : ys.Perm xs := List.mergeSort_perm ..
  have hsort : ys.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) xs
  have hybound : ∀ a ∈ ys, a < 43 := fun a ha => hbound a (hp.mem_iff.mp ha)
  have hysum : (ys.map weight).sum = 13 := (hp.map weight).sum_eq.trans hsum
  obtain ⟨f, hf⟩ := sorted_recursive_embedding mask hmask ys hsort hybound hysum
  have hpd : (ys.map decode).Perm ss := by rw [← hdecode]; exact hp.map decode
  obtain ⟨e⟩ := forest_perm_iso hpd
  refine ⟨f.trans e.toEquiv.toEmbedding, ?_⟩
  intro i j hij hbit hadj
  exact hf i j hij hbit (e.map_adj_iff.mp hadj)

private lemma branching_induce {V : Type} {G : SimpleGraph V}
    (h : Branching G) (S : Set V) : Branching (G.induce S) := by
  intro v w x hvw hvx hw hx
  obtain ⟨y, hwy, hy⟩ := hw; obtain ⟨z, hxz, hz⟩ := hx
  apply Subtype.ext
  exact h v w x hvw hvx ⟨y, hwy, fun he => hy (Subtype.ext he)⟩
    ⟨z, hxz, fun he => hz (Subtype.ext he)⟩

private noncomputable def splitEquiv {A V : Type} (e : A ↪ V) :
    A ⊕ {v : V // v ∉ Set.range e} ≃ V := by
  classical
  apply Equiv.ofBijective (Sum.elim e Subtype.val)
  constructor
  · rintro (a | a) (b | b) hab
    · exact congrArg Sum.inl (e.injective hab)
    · exact (b.property ⟨a, hab⟩).elim
    · exact (a.property ⟨b, hab.symm⟩).elim
    · exact congrArg Sum.inr (Subtype.ext hab)
  · intro v
    by_cases hv : v ∈ Set.range e
    · obtain ⟨a, rfl⟩ := hv; exact ⟨Sum.inl a, rfl⟩
    · exact ⟨Sum.inr ⟨v, hv⟩, rfl⟩

private noncomputable def splitIso {A V : Type} (G : SimpleGraph V)
    (H : SimpleGraph A) (e : A ↪ V)
    (he : ∀ a b, G.Adj (e a) (e b) ↔ H.Adj a b)
    (hc : ∀ a v, G.Adj (e a) v → v ∈ Set.range e) :
    SimpleGraph.sum H (G.induce {v | v ∉ Set.range e}) ≃g G where
  toEquiv := splitEquiv e
  map_rel_iff' := by
    rintro (a | a) (b | b)
    · exact he a b
    · constructor
      · intro h; exact (b.property (hc a b h)).elim
      · intro h; cases h
    · constructor
      · intro h; exact (a.property (hc b a h.symm)).elim
      · intro h; cases h
    · rfl

private lemma split_card {A V : Type} [Fintype A] [Fintype V] (e : A ↪ V)
    [Fintype {v : V // v ∉ Set.range e}] :
    Fintype.card A + Fintype.card {v : V // v ∉ Set.range e} = Fintype.card V := by
  simpa using Fintype.card_congr (splitEquiv e)

private def ShapeValid (s : ℕ × ℕ) : Prop := s.2 = 0 ∨ (0 < s.2 ∧ s.2 ≤ s.1)

private def PeelProperty : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Branching G → Nonempty V →
    ∃ (s : ℕ × ℕ) (e : Fin (typeSize s) ↪ V), ShapeValid s ∧
      (∀ a b, G.Adj (e a) (e b) ↔ (shapeGraph s).Adj a b) ∧
      (∀ a v, G.Adj (e a) v → v ∈ Set.range e)

private lemma typeSize_pos (s : ℕ × ℕ) : 0 < typeSize s := by
  unfold typeSize; split_ifs <;> omega

private lemma decompose_of_peel (hp : PeelProperty) (n : ℕ) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V = n → Branching G →
      ∃ ss : List (ℕ × ℕ),
        (∀ s ∈ ss, ShapeValid s) ∧ forestSize ss = n ∧ Nonempty (forestG ss ≃g G) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G hcard hbr
    by_cases hn : n = 0
    · have : IsEmpty V := Fintype.card_eq_zero_iff.mp (hcard.trans hn)
      refine ⟨[], by simp, hn.symm, ⟨{ toEquiv := (Equiv.equivEmpty V).symm, map_rel_iff' := ?_ }⟩⟩
      intro a; exact a.elim
    · have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨s, e, hs, he, hc⟩ := hp V G hbr hne
      let R := {v : V // v ∉ Set.range e}
      let G' := G.induce {v | v ∉ Set.range e}
      have hsum : typeSize s + Fintype.card R = n := by simpa [R, hcard] using split_card e
      have hlt : Fintype.card R < n := by have := typeSize_pos s; omega
      obtain ⟨ss, hvalid, hsize, ⟨iso⟩⟩ :=
        ih (Fintype.card R) hlt R G' rfl (branching_induce hbr _)
      refine ⟨s :: ss, ?_, ?_, ?_⟩
      · intro t ht; rcases List.mem_cons.mp ht with rfl | ht; exact hs; exact hvalid t ht
      · change typeSize s + forestSize ss = n; omega
      · exact ⟨(SimpleGraph.Iso.sumCongr SimpleGraph.Iso.refl iso).trans
          (splitIso G (shapeGraph s) e he hc)⟩

private lemma star_component {V : Type} [Fintype V] (G : SimpleGraph V) (v : V)
    (hl : ∀ w, G.Adj v w → ∀ z, G.Adj w z → z = v) :
    ∃ (s : ℕ × ℕ) (e : Fin (typeSize s) ↪ V), ShapeValid s ∧
      (∀ a b, G.Adj (e a) (e b) ↔ (shapeGraph s).Adj a b) ∧
      (∀ a w, G.Adj (e a) w → w ∈ Set.range e) := by
  classical
  let k := Fintype.card (G.neighborSet v)
  let E : Fin k ≃ G.neighborSet v := (Fintype.equivFin _).symm
  let put : Fin (k + 1) → V := Fin.cases v (fun i => (E i).val)
  have hinj : Function.Injective put := by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact ((E j).property.ne hij).elim
    | succ i =>
      cases j using Fin.cases with
      | zero => exact ((E i).property.ne hij.symm).elim
      | succ j => exact congrArg Fin.succ (E.injective (Subtype.ext hij))
  let e : Fin (typeSize (k, 0)) ↪ V := ⟨put, hinj⟩
  refine ⟨(k, 0), e, Or.inl rfl, ?_, ?_⟩
  · intro i j
    change G.Adj (put i) (put j) ↔ (shapeGraph (k, 0)).Adj i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp [put, shapeGraph, upperEdge, typeSize]
      | succ j =>
        have hj : G.Adj v (E j).val := (E j).property
        simp [put, shapeGraph, upperEdge, typeSize, hj]
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        have hi : G.Adj (E i).val v := (E i).property.symm
        simp [put, shapeGraph, upperEdge, typeSize, hi]
      | succ j =>
        have hn : ¬ G.Adj (E i).val (E j).val := fun h =>
          (E j).property.ne (hl (E i) (E i).property (E j) h).symm
        simp [put, shapeGraph, upperEdge, typeSize, hn]
  · intro i w hiw
    cases i using Fin.cases with
    | zero =>
      refine ⟨(E.symm ⟨w, hiw⟩).succ, ?_⟩
      change (E (E.symm ⟨w, hiw⟩)).val = w; simp
    | succ i =>
      exact ⟨(0 : Fin (k + 1)), (hl (E i) (E i).property w hiw).symm⟩

private def doublePut {V : Type} {a b : ℕ} (v w : V)
    (f : Fin a → V) (g : Fin b → V) : Fin (a + b + 2) → V :=
  Fin.cases v (Fin.cases w (Fin.addCases f g))

private lemma doubleIndexCases {a b : ℕ} (i : Fin (a + b + 2)) :
    i = 0 ∨ i = (0 : Fin (a + b + 1)).succ ∨
    (∃ j : Fin a, i = (Fin.castAdd b j).succ.succ) ∨
    (∃ j : Fin b, i = (Fin.natAdd a j).succ.succ) := by
  refine Fin.cases (Or.inl rfl) (fun i => ?_) i
  refine Fin.cases (Or.inr (Or.inl rfl)) (fun i => ?_) i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact Or.inr (Or.inr (Or.inl ⟨j, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, rfl⟩))

private lemma assemble_double {V : Type} (G : SimpleGraph V)
    {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) (v w : V)
    (f : Fin a ↪ V) (g : Fin b ↪ V)
    (hvw : G.Adj v w)
    (hf : ∀ i, G.Adj v (f i)) (hg : ∀ j, G.Adj w (g j))
    (hfw : ∀ i, f i ≠ w) (hgv : ∀ j, g j ≠ v)
    (hlf : ∀ i z, G.Adj (f i) z → z = v)
    (hlg : ∀ j z, G.Adj (g j) z → z = w)
    (hcv : ∀ z, G.Adj v z → z = w ∨ ∃ i, f i = z)
    (hcw : ∀ z, G.Adj w z → z = v ∨ ∃ j, g j = z) :
    ∃ (s : ℕ × ℕ) (e : Fin (typeSize s) ↪ V), ShapeValid s ∧
      (∀ i j, G.Adj (e i) (e j) ↔ (shapeGraph s).Adj i j) ∧
      (∀ i z, G.Adj (e i) z → z ∈ Set.range e) := by
  classical
  have hfv : ∀ i, f i ≠ v := fun i => (hf i).ne'
  have hgw : ∀ j, g j ≠ w := fun j => (hg j).ne'
  have hfg : ∀ i j, f i ≠ g j := fun i j hij => hvw.ne (hlf i w (hij ▸ (hg j).symm)).symm
  let put := doublePut v w f g
  have hinj : Function.Injective put := by
    intro i j hij
    rcases doubleIndexCases i with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases doubleIndexCases j with rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      simp only [put, doublePut, Fin.cases_zero, Fin.cases_succ,
        Fin.addCases_left, Fin.addCases_right] at hij
    · rfl
    · exact (hvw.ne hij).elim
    · exact (hfv j hij.symm).elim
    · exact (hgv j hij.symm).elim
    · exact (hvw.ne hij.symm).elim
    · rfl
    · exact (hfw j hij.symm).elim
    · exact (hgw j hij.symm).elim
    · exact (hfv i hij).elim
    · exact (hfw i hij).elim
    · exact congrArg (fun k : Fin a => (Fin.castAdd b k).succ.succ) (f.injective hij)
    · exact (hfg i j hij).elim
    · exact (hgv i hij).elim
    · exact (hgw i hij).elim
    · exact (hfg j i hij.symm).elim
    · exact congrArg (fun k : Fin b => (Fin.natAdd a k).succ.succ) (g.injective hij)
  have hrel : ∀ i j : Fin (a + b + 2), G.Adj (put i) (put j) ↔
      upperEdge (a,b) i.val j.val ∨ upperEdge (a,b) j.val i.val := by
    intro i j
    have hff : ∀ i j, ¬ G.Adj (f i) (f j) := fun i j h => hfv j (hlf i _ h)
    have hgg : ∀ i j, ¬ G.Adj (g i) (g j) := fun i j h => hgw j (hlg i _ h)
    have hfgadj : ∀ i j, ¬ G.Adj (f i) (g j) := fun i j h => hgv j (hlf i _ h)
    have hgfadj : ∀ i j, ¬ G.Adj (g i) (f j) := fun i j h => hfw j (hlg i _ h)
    have hvg : ∀ j, ¬ G.Adj v (g j) := fun j h => hvw.ne (hlg j _ h.symm)
    have hwf : ∀ i, ¬ G.Adj w (f i) := fun i h => hvw.ne (hlf i _ h.symm).symm
    have hgvadj : ∀ j, ¬ G.Adj (g j) v := fun j h => hvg j h.symm
    have hfwadj : ∀ i, ¬ G.Adj (f i) w := fun i h => hwf i h.symm
    have hfvAdj : ∀ i, G.Adj (f i) v := fun i => (hf i).symm
    have hgwAdj : ∀ j, G.Adj (g j) w := fun j => (hg j).symm
    rcases doubleIndexCases i with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases doubleIndexCases j with rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      simp only [put, doublePut, Fin.cases_zero, Fin.cases_succ,
        Fin.addCases_left, Fin.addCases_right, upperEdge,
        if_neg (Nat.ne_of_gt hb), Fin.val_zero, Fin.val_succ,
        Fin.val_castAdd, Fin.val_natAdd] <;>
      simp only [G.irrefl, hvw, hvw.symm, hf, hg, hfvAdj, hgwAdj,
        hff, hgg, hfgadj, hgfadj, hvg, hwf, hgvadj, hfwadj,
        true_iff, false_iff, true_and] <;>
      omega
  have hsize : typeSize (a,b) = a + b + 2 := by simp [typeSize, Nat.ne_of_gt hb]
  let e : Fin (typeSize (a,b)) ↪ V :=
    ⟨fun i => put (Fin.cast hsize i), fun i j hij =>
      Fin.ext (congrArg (fun k : Fin (a + b + 2) => k.val) (hinj hij))⟩
  have hrange : ∀ i, put i ∈ Set.range e := fun i => ⟨Fin.cast hsize.symm i, rfl⟩
  refine ⟨(a,b), e, Or.inr ⟨hb, hba⟩, fun i j => hrel (Fin.cast hsize i) (Fin.cast hsize j), ?_⟩
  intro i z hiz
  change G.Adj (put (Fin.cast hsize i)) z at hiz
  rcases doubleIndexCases (Fin.cast hsize i) with hi | hi | ⟨j, hi⟩ | ⟨j, hi⟩ <;>
    rw [hi] at hiz <;>
    simp only [put, doublePut, Fin.cases_zero, Fin.cases_succ,
      Fin.addCases_left, Fin.addCases_right] at hiz
  · rcases hcv z hiz with rfl | ⟨j, rfl⟩
    · simpa only [put, doublePut, Fin.cases_zero, Fin.cases_succ,
        Fin.addCases_left, Fin.addCases_right] using hrange (0 : Fin (a + b + 1)).succ
    · simpa only [put, doublePut, Fin.cases_zero, Fin.cases_succ,
        Fin.addCases_left, Fin.addCases_right] using hrange (Fin.castAdd b j).succ.succ
  · rcases hcw z hiz with rfl | ⟨j, rfl⟩
    · simpa only [put, doublePut, Fin.cases_zero, Fin.cases_succ,
        Fin.addCases_left, Fin.addCases_right] using hrange (0 : Fin (a + b + 2))
    · simpa only [put, doublePut, Fin.cases_zero, Fin.cases_succ,
        Fin.addCases_left, Fin.addCases_right] using hrange (Fin.natAdd a j).succ.succ
  · rw [hlf j z hiz]
    simpa only [put, doublePut, Fin.cases_zero, Fin.cases_succ,
      Fin.addCases_left, Fin.addCases_right] using hrange (0 : Fin (a + b + 2))
  · rw [hlg j z hiz]
    simpa only [put, doublePut, Fin.cases_zero, Fin.cases_succ,
      Fin.addCases_left, Fin.addCases_right] using hrange (0 : Fin (a + b + 1)).succ

private lemma double_component {V : Type} [Fintype V] (G : SimpleGraph V)
    (hbr : Branching G) (v w : V) (hvw : G.Adj v w)
    (hv : ∃ x, G.Adj v x ∧ x ≠ w) (hw : ∃ y, G.Adj w y ∧ y ≠ v) :
    ∃ (s : ℕ × ℕ) (e : Fin (typeSize s) ↪ V), ShapeValid s ∧
      (∀ i j, G.Adj (e i) (e j) ↔ (shapeGraph s).Adj i j) ∧
      (∀ i z, G.Adj (e i) z → z ∈ Set.range e) := by
  classical
  let A := {x : V // G.Adj v x ∧ x ≠ w}
  let B := {x : V // G.Adj w x ∧ x ≠ v}
  let a := Fintype.card A
  let b := Fintype.card B
  let E : Fin a ≃ A := (Fintype.equivFin A).symm
  let F : Fin b ≃ B := (Fintype.equivFin B).symm
  let f : Fin a ↪ V := E.toEmbedding.trans (Function.Embedding.subtype _)
  let g : Fin b ↪ V := F.toEmbedding.trans (Function.Embedding.subtype _)
  have hf : ∀ i, G.Adj v (f i) ∧ f i ≠ w := fun i => (E i).property
  have hg : ∀ j, G.Adj w (g j) ∧ g j ≠ v := fun j => (F j).property
  have ha : 0 < a := by obtain ⟨x, hx, hxw⟩ := hv; let : Nonempty A := ⟨⟨x, hx, hxw⟩⟩; exact Fintype.card_pos
  have hb : 0 < b := by obtain ⟨y, hy, hyv⟩ := hw; let : Nonempty B := ⟨⟨y, hy, hyv⟩⟩; exact Fintype.card_pos
  have hlf : ∀ i z, G.Adj (f i) z → z = v := fun i z h => by
    by_contra hz; exact (hf i).2 (hbr v w (f i) hvw (hf i).1 hw ⟨z, h, hz⟩).symm
  have hlg : ∀ j z, G.Adj (g j) z → z = w := fun j z h => by
    by_contra hz; exact (hg j).2 (hbr w v (g j) hvw.symm (hg j).1 hv ⟨z, h, hz⟩).symm
  have hcv : ∀ z, G.Adj v z → z = w ∨ ∃ i, f i = z := fun z hz => by
    by_cases hzw : z = w
    · exact Or.inl hzw
    · obtain ⟨i, hi⟩ := E.surjective ⟨z, hz, hzw⟩; exact Or.inr ⟨i, congrArg Subtype.val hi⟩
  have hcw : ∀ z, G.Adj w z → z = v ∨ ∃ j, g j = z := fun z hz => by
    by_cases hzv : z = v
    · exact Or.inl hzv
    · obtain ⟨j, hj⟩ := F.surjective ⟨z, hz, hzv⟩; exact Or.inr ⟨j, congrArg Subtype.val hj⟩
  by_cases hba : b ≤ a
  · exact assemble_double G hb hba v w f g hvw (fun i => (hf i).1)
      (fun j => (hg j).1) (fun i => (hf i).2) (fun j => (hg j).2) hlf hlg hcv hcw
  · exact assemble_double G ha (Nat.le_of_lt (Nat.lt_of_not_ge hba)) w v g f
      hvw.symm (fun j => (hg j).1) (fun i => (hf i).1)
      (fun j => (hg j).2) (fun i => (hf i).2) hlg hlf hcw hcv

private lemma peel : PeelProperty := by
  classical
  intro V _ G hbr hne
  by_cases hed : ∃ v w, G.Adj v w ∧
      (∃ x, G.Adj v x ∧ x ≠ w) ∧ (∃ y, G.Adj w y ∧ y ≠ v)
  · obtain ⟨v, w, hvw, hv, hw⟩ := hed
    exact double_component G hbr v w hvw hv hw
  · by_cases hn : ∃ v x y, G.Adj v x ∧ G.Adj v y ∧ x ≠ y
    · obtain ⟨v, x, y, hvx, hvy, hxy⟩ := hn
      apply star_component G v
      intro w hvw z hwz
      by_contra hz
      have hvOff : ∃ t, G.Adj v t ∧ t ≠ w := by
        by_cases hx : x = w
        · subst w; exact ⟨y, hvy, hxy.symm⟩
        · exact ⟨x, hvx, hx⟩
      exact hed ⟨v, w, hvw, hvOff, ⟨z, hwz, hz⟩⟩
    · let v := Classical.choice hne
      apply star_component G v
      intro w hvw z hwz
      by_contra hz
      exact hn ⟨w, v, z, hvw.symm, hwz, fun hvz => hz hvz.symm⟩

private lemma pattern_of_indep_ten (mask : ℕ)
    (hmask : mask = M0 ∨ mask = M1 ∨ mask = M2 ∨ mask = M3)
    (C : SimpleGraph (Fin 23)) (ht : C.CliqueFree 3)
    (S : Finset (Fin 23)) (hS : S.card = 10)
    (hind : C.IsIndepSet (S : Set (Fin 23))) : found mask C := by
  classical
  by_contra hno
  let V := {i : Fin 23 // i ∉ S}
  let G : SimpleGraph V := C.induce {i | i ∉ S}
  have hG : Branching G := by
    rcases hmask with rfl | rfl | rfl | rfl
    · exact branching_M0 C ht S hS hind hno
    · exact branching_M1 C ht S hS hind hno
    · exact branching_M2 C ht S hS hind hno
    · exact branching_M3 C ht S hS hind hno
  have hc : Fintype.card V = 13 := by
    change Fintype.card {i : Fin 23 // i ∉ S} = 13
    rw [Fintype.card_subtype_compl]; simp [hS]
  obtain ⟨ss, hvalid, hsize, ⟨iso⟩⟩ := decompose_of_peel peel 13 V G hc hG
  obtain ⟨f, hf⟩ := forest_embedding mask hmask ss hvalid hsize
  let F : Fin 12 ↪ Fin 23 :=
    f.trans (iso.toEquiv.toEmbedding.trans (Function.Embedding.subtype _))
  apply hno
  refine ⟨F, ?_⟩
  intro i j hij hbit hadj
  exact hf i j hij hbit (iso.map_rel_iff.mp hadj)

end Order12AlphaTen

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1

/-- Order-12 template 1 (m0) on maximal triangle-free Fin 23 hosts with independence number at most 9. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 23), Maximal (fun D : SimpleGraph (Fin 23) => D.CliqueFree 3) C →
    (∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card ≤ 9) →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (14855280693082744087392632874 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- Order-12 template 2 (m1) on maximal triangle-free Fin 23 hosts with independence number at most 9. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 23), Maximal (fun D : SimpleGraph (Fin 23) => D.CliqueFree 3) C →
    (∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card ≤ 9) →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (4951760378943817067685560330 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- Order-12 template 3 (m2) on maximal triangle-free Fin 23 hosts with independence number at most 9. -/
def H3 : Prop :=
  ∀ C : SimpleGraph (Fin 23), Maximal (fun D : SimpleGraph (Fin 23) => D.CliqueFree 3) C →
    (∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card ≤ 9) →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (604831853708092460023990 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- Order-12 template 4 (m3) on maximal triangle-free Fin 23 hosts with independence number at most 9. -/
def H4 : Prop :=
  ∀ C : SimpleGraph (Fin 23), Maximal (fun D : SimpleGraph (Fin 23) => D.CliqueFree 3) C →
    (∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card ≤ 9) →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (40564825856395375891792278241302 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2.H4 := by
  intro h1 h2 h3 h4 m hm C hmax hle10
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  by_cases h10 : ∃ S : Finset (Fin 23), S.card = 10 ∧ C.IsIndepSet (S : Set (Fin 23))
  · obtain ⟨S, hS, hind⟩ := h10
    have hmask : m = Order12AlphaTen.M0 ∨ m = Order12AlphaTen.M1 ∨
        m = Order12AlphaTen.M2 ∨ m = Order12AlphaTen.M3 := hm
    exact Order12AlphaTen.pattern_of_indep_ten m hmask C hmax.1 S hS hind
  · push Not at h10
    have hle9 : ∀ S : Finset (Fin 23), C.IsIndepSet (S : Set (Fin 23)) → S.card ≤ 9 := by
      intro S hind
      have hle := hle10 S hind
      by_contra hgt
      exact h10 S (by omega) hind
    rcases hm with rfl | rfl | rfl | rfl
    · exact h1 C hmax hle9
    · exact h2 C hmax hle9
    · exact h3 C hmax hle9
    · exact h4 C hmax hle9

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1
