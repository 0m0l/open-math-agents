import OMAReductions.R_opg_coloring_random_subgraphs_R2_H2_R1
import Mathlib

/-!
# Expected chromatic number of a uniformly sampled subgraph of a clique

A fixed set of `s` vertices stays independent in a fraction `2^(-s.choose 2)`
of the edge samples. A union bound over the vertex sets rules out an
independent color class larger than eight times the binary logarithm of
the order in at least half the samples.

Credit: @seionwon.
-/

namespace CliqueHalf
open Finset SimpleGraph OMA.S_opg_coloring_random_subgraphs
open scoped Sym2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edges of the complete graph with both ends in a fixed vertex set. -/
private def inside (W : Finset V) : Finset (Sym2 V) :=
  (⊤ : SimpleGraph (↥W)).edgeFinset.map (Function.Embedding.subtype (· ∈ W)).sym2Map

omit [Fintype V] in
private lemma insideCard (W : Finset V) : (inside W).card = W.card.choose 2 := by
  simp only [inside, card_map, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe]

private lemma insideSubset (W : Finset V) : inside W ⊆ (⊤ : SimpleGraph V).edgeFinset := by
  classical
  let f : ↥W ↪ V := Function.Embedding.subtype (· ∈ W)
  have h := SimpleGraph.edgeFinset_mono (show (⊤ : SimpleGraph (↥W)).map f ≤ ⊤ from le_top)
  simpa only [SimpleGraph.edgeFinset_map, inside, f] using h

private def bad (V : Type*) [Fintype V] [DecidableEq V] (s : ℕ) : Finset (Finset (Sym2 V)) :=
  ((univ : Finset V).powersetCard s).biUnion fun W =>
    ((⊤ : SimpleGraph V).edgeFinset \ inside W).powerset

private lemma badSubset (s : ℕ) :
    bad V s ⊆ (⊤ : SimpleGraph V).edgeFinset.powerset := by
  intro S h
  obtain ⟨W,_,hW⟩ := mem_biUnion.mp h
  exact mem_powerset.mpr ((mem_powerset.mp hW).trans sdiff_subset)

private lemma badCard (s : ℕ) :
    (bad V s).card * 2^(s.choose 2) ≤
      (Fintype.card V).choose s * 2^(⊤ : SimpleGraph V).edgeFinset.card := by
  classical
  let E := (⊤ : SimpleGraph V).edgeFinset
  let A := (univ : Finset V).powersetCard s
  have count (W : Finset V) (hW : W ∈ A) :
      (E \ inside W).powerset.card * 2^(s.choose 2) = 2^E.card := by
    have size : W.card = s := (mem_powersetCard.mp hW).2
    have sub : inside W ⊆ E := insideSubset W
    rw [card_powerset, card_sdiff_of_subset sub, ← size, ← insideCard, ← pow_add,
      Nat.sub_add_cancel (card_le_card sub)]
  calc
    _ ≤ (∑ W ∈ A, (E \ inside W).powerset.card) * 2^(s.choose 2) :=
      Nat.mul_le_mul_right _ (card_biUnion_le (s := A) (t := fun W => (E \ inside W).powerset))
    _ = ∑ W ∈ A, (E \ inside W).powerset.card * 2^(s.choose 2) := Finset.sum_mul ..
    _ = ∑ _W ∈ A, 2^E.card := Finset.sum_congr rfl count
    _ = _ := by simp [A,E]

private lemma goodColorBound {s : ℕ} {S : Finset (Sym2 V)}
    (hS : S ∈ (⊤ : SimpleGraph V).edgeFinset.powerset) (good : S ∉ bad V (s+1)) :
    Fintype.card V ≤ (fromEdgeSet (S : Set (Sym2 V))).chromaticNumber.toNat * s := by
  classical
  let J := fromEdgeSet (S : Set (Sym2 V))
  let C := (SimpleGraph.colorable_chromaticNumber_of_fintype J).some
  let fiber (i : Fin J.chromaticNumber.toNat) := (univ : Finset V).filter fun v => C v = i
  have small (i : Fin J.chromaticNumber.toNat) : (fiber i).card ≤ s := by
    by_contra! large
    obtain ⟨W,hW,size⟩ := exists_subset_card_eq large
    apply good
    apply mem_biUnion.mpr
    refine ⟨W,mem_powersetCard.mpr ⟨subset_univ _,size⟩, mem_powerset.mpr ?_⟩
    intro e he
    refine mem_sdiff.mpr ⟨mem_powerset.mp hS he,?_⟩
    intro inner
    obtain ⟨p,hp,rfl⟩ := mem_map.mp inner
    induction p using Sym2.ind with
    | _ u v =>
      have ne : u ≠ v := by simpa using hp
      have edge : J.Adj u.val v.val :=
        (fromEdgeSet_adj _).mpr ⟨he, fun h => ne (Subtype.ext h)⟩
      exact C.valid edge (((mem_filter.mp (hW u.property)).2).trans
        ((mem_filter.mp (hW v.property)).2).symm)
  calc
    Fintype.card V = ∑ i, (fiber i).card := by
      rw [← card_univ]
      exact card_eq_sum_card_fiberwise (f := C) (fun _ _ => mem_univ _)
    _ ≤ ∑ _i : Fin J.chromaticNumber.toNat, s := sum_le_sum fun i _ => small i
    _ = _ := by simp [J]

private lemma powerBound {n : ℕ} (hn : 2 ≤ n) :
    let k := Nat.log 2 n
    let s := 8*k+1
    2 * n.choose s ≤ 2 ^ (s.choose 2) := by
  dsimp only
  let k := Nat.log 2 n
  let s := 8*k+1
  have hk : 0 < k := Nat.log_pos (by decide) hn
  have hn' : n ≤ 2^(2*k) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hs : s.choose 2 = 4*k*s := by
    rw [Nat.choose_two_right]
    change (8*k+1)*(8*k+1-1)/2 = 4*k*(8*k+1)
    rw [Nat.add_sub_cancel]
    rw [show (8*k+1)*(8*k) = (4*k*(8*k+1))*2 by ring, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  calc
    2 * n.choose s ≤ 2 * n^s := Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)
    _ ≤ 2 * (2^(2*k))^s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn' _)
    _ = 2^(2*k*s+1) := by rw [← pow_mul, pow_succ, Nat.mul_comm 2]
    _ ≤ 2^(s.choose 2) := by
      rw [hs]
      apply Nat.pow_le_pow_right (by decide)
      have hks : 0 < k*s := Nat.mul_pos hk (by dsimp [s]; omega)
      nlinarith

private theorem cliqueMean (hN : 2 ≤ Fintype.card V) :
    (Fintype.card V : ℝ) / (16 * (Nat.log 2 (Fintype.card V) : ℝ)) ≤
      expectedChromaticHalf (⊤ : SimpleGraph V) := by
  classical
  let n := Fintype.card V
  let k := Nat.log 2 n
  let s := 8*k+1
  let F := (⊤ : SimpleGraph V).edgeFinset.powerset
  let B := bad V s
  let good := F \ B
  have hk : 0 < k := Nat.log_pos (by decide) hN
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have den : F.card = 2^(⊤ : SimpleGraph V).edgeFinset.card := card_powerset _
  have hb : B ⊆ F := badSubset s
  have scaled : (2*B.card)*2^(s.choose 2) ≤ F.card*2^(s.choose 2) := by
    calc
      (2*B.card)*2^(s.choose 2) = 2*(B.card*2^(s.choose 2)) := by ring
      _ ≤ 2*(n.choose s*F.card) := by
        rw [den]
        exact Nat.mul_le_mul_left _ (badCard (V := V) s)
      _ = (2*n.choose s)*F.card := by ring
      _ ≤ 2^(s.choose 2)*F.card := Nat.mul_le_mul_right _ (powerBound hN)
      _ = F.card*2^(s.choose 2) := Nat.mul_comm ..
  have half : 2*B.card ≤ F.card := Nat.le_of_mul_le_mul_right scaled (by positivity)
  have enough : F.card ≤ 2*good.card := by
    dsimp only [good]
    rw [card_sdiff_of_subset hb]
    omega
  let X (S : Finset (Sym2 V)) : ℝ := (fromEdgeSet (S : Set (Sym2 V))).chromaticNumber.toNat
  have sumBound : (n : ℝ) * good.card ≤ (∑ S ∈ F, X S) * (8*k) := by
    calc
      _ = ∑ _S ∈ good, (n : ℝ) := by simp [mul_comm]
      _ ≤ ∑ S ∈ good, X S * (8*k) := by
        apply sum_le_sum
        intro S hS
        have H := goodColorBound (s := 8*k) (mem_sdiff.mp hS).1 (mem_sdiff.mp hS).2
        dsimp only [X,n]
        exact_mod_cast H
      _ = (∑ S ∈ good, X S) * (8*k) := (Finset.sum_mul ..).symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact sum_le_sum_of_subset_of_nonneg (show good ⊆ F from sdiff_subset)
          (fun S _ _ => Nat.cast_nonneg _)
  have denPos : 0 < (F.card : ℝ) := by rw [den]; positivity
  have normalized : expectedChromaticHalf (⊤ : SimpleGraph V) = (∑ S ∈ F, X S) / F.card := by
    unfold expectedChromaticHalf
    simp only [den, Nat.cast_pow, Nat.cast_ofNat]
    rfl
  rw [normalized, div_le_div_iff₀ (by change 0 < 16*(k:ℝ); positivity) denPos]
  have doubled : (F.card : ℝ) ≤ 2*good.card := by exact_mod_cast enough
  have many := mul_le_mul_of_nonneg_left doubled (show 0 ≤ (n:ℝ) by positivity)
  change (n:ℝ)*F.card ≤ (∑ S ∈ F, X S) * (16*k)
  nlinarith only [many, sumBound]

end CliqueHalf

open OMA.S_opg_coloring_random_subgraphs

theorem OMA.solution : OMA.R_opg_coloring_random_subgraphs_R2_H2_R1.H1 := by
  refine ⟨Real.log 2 / 32, by positivity, ?_⟩
  intro V _ _ hn
  let n := Fintype.card V
  let k := Nat.log 2 n
  have hk : 0 < k := Nat.log_pos (by decide) hn
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
  have hnr : (1 : ℝ) < n := by exact_mod_cast (show 1 < n from hn)
  have L := Real.log_pos hnr
  have bin : (k:ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  apply lt_of_lt_of_le _ (CliqueHalf.cliqueMean hn)
  change Real.log 2 / 32 * n / Real.log n < (n:ℝ) / (16*k)
  rw [div_lt_div_iff₀ L (by positivity)]
  have prod := mul_le_mul_of_nonneg_left bin (show 0 ≤ (n:ℝ) by positivity)
  have pos := mul_pos (by linarith : 0 < (n:ℝ)) L
  nlinarith only [prod,pos]
