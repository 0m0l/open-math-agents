import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H3_R1
import Mathlib

/-! Count the four-cliques forced by a maximum independent set. -/

-- Credit: @bigdegenenergy

namespace OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H3_R1_H4

open SimpleGraph
open OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H3_R1

private abbrev Independent {n : ℕ} (F : SimpleGraph (Fin n)) (I : Finset (Fin n)) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ¬ F.Adj u v

private abbrev CliquePack {n k : ℕ} (F : SimpleGraph (Fin n)) (q : Fin k × Fin 4 ↪ Fin n) : Prop :=
  ∀ i a b, a ≠ b → F.Adj (q (i, a)) (q (i, b))

private theorem independent_insert {n : ℕ} {F : SimpleGraph (Fin n)} {I : Finset (Fin n)}
    {x : Fin n} (hI : Independent F I) (hx : ∀ v ∈ I, ¬ F.Adj x v) :
    Independent F (insert x I) := by
  intro u hu v hv h
  rcases Finset.mem_insert.mp hu with hu | hu <;>
    rcases Finset.mem_insert.mp hv with hv | hv
  · exact F.irrefl (hu ▸ hv ▸ h)
  · exact hx v hv (hu ▸ h)
  · exact hx u hu (hv ▸ h.symm)
  · exact hI u hu v hv h

private theorem countCliques {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (hF : F.maxDegree ≤ 3) :
    ∃ (I : Finset (Fin n)) (k : ℕ) (q : Fin k × Fin 4 ↪ Fin n),
      Independent F I ∧ CliquePack F q ∧ 8 * n ≤ 28 * I.card + 4 * k := by
  classical
  let pool := (Finset.univ : Finset (Finset (Fin n))).filter (Independent F)
  have hpool : pool.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by intro u hu; exact (Finset.notMem_empty u hu).elim⟩⟩
  obtain ⟨I, hIpool, hmax⟩ := Finset.exists_max_image pool Finset.card hpool
  have hI : Independent F I := (Finset.mem_filter.mp hIpool).2
  have hmaxI (J : Finset (Fin n)) (hJ : Independent F J) : J.card ≤ I.card :=
    hmax J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ⟩)
  let X := Iᶜ
  let d (v : Fin n) := (I.filter (F.Adj v)).card
  have hX : I.card + X.card = n := by
    simp [X]
  have hd (v : Fin n) (hv : v ∈ X) : 1 ≤ d v := by
    by_contra hn
    have he : d v = 0 := by omega
    have hvI : v ∉ I := Finset.mem_compl.mp hv
    have hnbr (u : Fin n) (hu : u ∈ I) : ¬ F.Adj v u := by
      intro ha
      have hpos := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, ha⟩⟩
      change 0 < d v at hpos
      omega
    have hc := hmaxI _ (independent_insert hI hnbr)
    rw [Finset.card_insert_of_notMem hvI] at hc
    omega
  have hcap (x : Fin n) (A : Finset (Fin n)) : (A.filter (F.Adj x)).card ≤ 3 := by
    have hsub : A.filter (F.Adj x) ⊆ F.neighborFinset x := by
      intro v hv
      exact (F.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hv).2
    exact (Finset.card_le_card hsub).trans
      ((F.card_neighborFinset_eq_degree x) ▸ (F.degree_le_maxDegree x).trans hF)
  let R := X.filter (fun v => 2 ≤ d v)
  have hR : R ⊆ X := Finset.filter_subset _ _
  have hsumR : (∑ v ∈ X, if 2 ≤ d v then (1 : ℕ) else 0) = R.card := by
    rw [← Finset.sum_filter]
    simp [R]
  let _ : Std.Symm F.Adj := ⟨fun _ _ h => h.symm⟩
  have hsumD : (∑ v ∈ X, d v) ≤ 3 * I.card := by
    change (∑ v ∈ X, (I.filter (F.Adj v)).card) ≤ 3 * I.card
    rw [← card_interedges_eq_sum, Rel.card_interedges_comm X I, card_interedges_eq_sum]
    calc
      (∑ v ∈ I, (X.filter (F.Adj v)).card) ≤ ∑ _ ∈ I, 3 :=
        Finset.sum_le_sum (fun v _ => hcap v X)
      _ = 3 * I.card := by simp [Nat.mul_comm]
  have hshared : X.card + R.card ≤ 3 * I.card := by
    calc
      X.card + R.card = (∑ v ∈ X, ((1 : ℕ) + (if 2 ≤ d v then 1 else 0))) := by
        rw [Finset.sum_add_distrib, hsumR]
        simp
      _ ≤ ∑ v ∈ X, d v := by
        apply Finset.sum_le_sum
        intro v hv
        have h := hd v hv
        split <;> omega
      _ ≤ 3 * I.card := hsumD
  let N (i : Fin n) := X.filter (fun v => F.Adj i v ∧ d v = 1)
  have hNX (i : Fin n) : N i ⊆ X := Finset.filter_subset _ _
  have hunique {i j v : Fin n} (hi : i ∈ I) (hj : j ∈ I)
      (hv : v ∈ N i) (ha : F.Adj j v) : i = j := by
    obtain ⟨_, hvi, hdone⟩ := Finset.mem_filter.mp hv
    have hdle : (I.filter (F.Adj v)).card ≤ 1 := hdone.le
    exact Finset.card_le_one_iff.mp hdle (Finset.mem_filter.mpr ⟨hi, hvi.symm⟩)
      (Finset.mem_filter.mpr ⟨hj, ha.symm⟩)
  have hNdis : (I : Set (Fin n)).PairwiseDisjoint N := by
    intro i hi j hj hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    exact fun v hiN hjN => hij (hunique hi hj hiN (Finset.mem_filter.mp hjN).2.1)
  have hunion : I.biUnion N = X \ R := by
    ext v
    constructor
    · intro hv
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨hvX, _, he⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_sdiff.mpr ⟨hvX, fun hvR => by
        have h := (Finset.mem_filter.mp hvR).2
        omega⟩
    · intro hv
      obtain ⟨hvX, hvR⟩ := Finset.mem_sdiff.mp hv
      have hdle : ¬ 2 ≤ d v := fun h => hvR (Finset.mem_filter.mpr ⟨hvX, h⟩)
      have hdv := hd v hvX
      have hd₁ : d v = 1 := by omega
      have hne : (I.filter (F.Adj v)).Nonempty := Finset.card_pos.mp hdv
      obtain ⟨i, hi⟩ := hne
      obtain ⟨hiI, ha⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_biUnion.mpr ⟨i, hiI, Finset.mem_filter.mpr ⟨hvX, ha.symm, hd₁⟩⟩
  have hsumN : (∑ i ∈ I, (N i).card) + R.card = X.card := by
    rw [← Finset.card_biUnion hNdis, hunion]
    exact Finset.card_sdiff_add_card_eq_card hR
  let G := I.filter (fun i => (N i).card = 3)
  have hsumG : (∑ i ∈ I, if (N i).card = 3 then (1 : ℕ) else 0) = G.card := by
    rw [← Finset.sum_filter]
    simp [G]
  have hgood : (∑ i ∈ I, (N i).card) ≤ 2 * I.card + G.card := by
    calc
      (∑ i ∈ I, (N i).card) ≤ ∑ i ∈ I, (2 + (if (N i).card = 3 then 1 else 0)) := by
        apply Finset.sum_le_sum
        intro i _
        have hsub : N i ⊆ X.filter (F.Adj i) := by
          intro v hv
          obtain ⟨hvX, ha, _⟩ := Finset.mem_filter.mp hv
          exact Finset.mem_filter.mpr ⟨hvX, ha⟩
        have hc := (Finset.card_le_card hsub).trans (hcap i X)
        split <;> omega
      _ = 2 * I.card + G.card := by
        rw [Finset.sum_add_distrib, hsumG]
        simp [Nat.mul_comm]
  have hclique {i : Fin n} (hi : i ∈ I) {x y : Fin n} (hx : x ∈ N i) (hy : y ∈ N i)
      (hxy : x ≠ y) : F.Adj x y := by
    by_contra hn
    let W := I.erase i
    have hxI : x ∉ I := Finset.mem_compl.mp (hNX i hx)
    have hyI : y ∉ I := Finset.mem_compl.mp (hNX i hy)
    have hxW : x ∉ W := fun h => hxI (Finset.mem_erase.mp h).2
    have hyW : y ∉ W := fun h => hyI (Finset.mem_erase.mp h).2
    have hW : Independent F W := fun u hu v hv =>
      hI u (Finset.mem_erase.mp hu).2 v (Finset.mem_erase.mp hv).2
    have hnW {v : Fin n} (hv : v ∈ N i) (u : Fin n) (hu : u ∈ W) : ¬ F.Adj v u := by
      intro ha
      obtain ⟨hne, huI⟩ := Finset.mem_erase.mp hu
      exact hne (hunique hi huI hv ha.symm).symm
    have hyW' := independent_insert hW (hnW hy)
    have hxWW (u : Fin n) (hu : u ∈ insert y W) : ¬ F.Adj x u := by
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hn
      · exact hnW hx u hu
    have hb := hmaxI _ (independent_insert hyW' hxWW)
    have hnIn : x ∉ insert y W := fun h => (Finset.mem_insert.mp h).elim hxy hxW
    rw [Finset.card_insert_of_notMem hnIn, Finset.card_insert_of_notMem hyW] at hb
    have hWcard : W.card + 1 = I.card := Finset.card_erase_add_one hi
    omega
  let B (i : Fin n) := insert i (N i)
  have hBcard (i : G) : (B i.1).card = 4 := by
    obtain ⟨hi, hc⟩ := Finset.mem_filter.mp i.2
    have hnI : i.1 ∉ N i.1 := fun h => (Finset.mem_compl.mp (hNX i.1 h)) hi
    change (insert i.1 (N i.1)).card = 4
    rw [Finset.card_insert_of_notMem hnI, hc]
  have hBedge {i x y : Fin n} (hi : i ∈ I) (hx : x ∈ B i) (hy : y ∈ B i)
      (hne : x ≠ y) : F.Adj x y := by
    rcases Finset.mem_insert.mp hx with rfl | hx <;>
      rcases Finset.mem_insert.mp hy with rfl | hy
    · exact (hne rfl).elim
    · exact (Finset.mem_filter.mp hy).2.1
    · exact (Finset.mem_filter.mp hx).2.1.symm
    · exact hclique hi hx hy hne
  have hBdis {i j x : Fin n} (hi : i ∈ I) (hj : j ∈ I)
      (hx : x ∈ B i) (hy : x ∈ B j) : i = j := by
    rcases Finset.mem_insert.mp hx with rfl | hx <;>
      rcases Finset.mem_insert.mp hy with rfl | hy
    · rfl
    · exact ((Finset.mem_compl.mp (hNX j hy)) hi).elim
    · exact ((Finset.mem_compl.mp (hNX i hx)) hj).elim
    · exact hunique hi hj hx (Finset.mem_filter.mp hy).2.1
  let e := G.equivFin.symm
  let label (i : Fin G.card) : Fin 4 ≃ B (e i).1 :=
    (Finset.equivFinOfCardEq (hBcard (e i))).symm
  let f (p : Fin G.card × Fin 4) : Fin n := (label p.1 p.2).1
  have he (i : Fin G.card) : (e i).1 ∈ I := (Finset.mem_filter.mp (e i).2).1
  have hfi : Function.Injective f := by
    rintro ⟨i, a⟩ ⟨j, b⟩ hf
    have hp : f (i, a) ∈ B (e i).1 := (label i a).2
    have hq : f (i, a) ∈ B (e j).1 := hf.symm ▸ (label j b).2
    have hij := e.injective (Subtype.ext (hBdis (he i) (he j) hp hq))
    subst j
    exact Prod.ext rfl ((label i).injective (Subtype.ext hf))
  refine ⟨I, G.card, ⟨f, hfi⟩, hI, ?_, by omega⟩
  intro i a b hab
  exact hBedge (he i) (label i a).2 (label i b).2
    (fun h => hab ((label i).injective (Subtype.ext h)))

theorem surplus : H4 := fun _ F _ hF => countCliques F hF

end OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H3_R1_H4

theorem OMA.solution : OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H3_R1.H4 := OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R2_H2_R1_H3_R1_H3_R1_H4.surplus
