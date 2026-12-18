import OMAStatements.S_arxiv_2010_15830
import Mathlib

namespace OMA.S_arxiv_2010_15830
open MeasureTheory
open scoped ENNReal

lemma lastExit {d : ℕ} (X : Walk d) (A : Finset (Site d)) (y : Site d) :
    X.law y (hit A) = ∑ x ∈ A, green X y x * X.law x (escape A) := by
  classical
  have hE : MeasurableSet (escape A) := by
    have : escape A = ⋂ n : ℕ, (fun p : Path d => p (n+1)) ⁻¹' (↑A : Set (Site d))ᶜ := by
      ext p; simp [escape]
    rw [this]
    exact MeasurableSet.iInter fun n => (measurable_pi_apply (n+1)) (A.measurableSet.compl)
  let T : ℕ → Site d → Set (Path d) := fun n x =>
    {p | p n = x ∧ (fun j => p (n+j)) ∈ escape A}
  have hsh : ∀ n, Measurable (fun (p : Path d) (j : ℕ) => p (n+j)) := fun n =>
    measurable_pi_lambda _ (fun j => measurable_pi_apply _)
  have hT : ∀ n x, MeasurableSet (T n x) := by
    intro n x
    have h1 : MeasurableSet {p : Path d | p n = x} :=
      (show MeasurableSet ((fun f : Path d => f n) ⁻¹' {x}) from
        (measurable_pi_apply n) (measurableSet_singleton x))
    have h2 : MeasurableSet {p : Path d | (fun j => p (n+j)) ∈ escape A} := (hsh n) hE
    exact h1.inter h2
  have hTm : ∀ n x, X.law y (T n x) = X.law y (atSite n x) * X.law x (escape A) :=
    fun n x => X.markov y x n _ hE
  let U : ℕ → Set (Path d) := fun n => ⋃ x ∈ A, T n x
  have hU : ∀ n, MeasurableSet (U n) := fun n =>
    Finset.measurableSet_biUnion A (fun x _ => hT n x)
  have hUm : ∀ n, X.law y (U n) = ∑ x ∈ A, X.law y (T n x) := by
    intro n
    apply measure_biUnion_finset _ (fun x _ => hT n x)
    intro x _ x' _ hne
    refine Set.disjoint_left.2 ?_
    intro p h1 h2
    exact hne (h1.1.symm.trans h2.1)
  have hdis : ∀ n m, n < m → Disjoint (U n) (U m) := by
    intro n m hnm
    refine Set.disjoint_left.2 ?_
    intro p hp hq
    obtain ⟨x, hx, hpT⟩ := Set.mem_iUnion₂.1 hp
    obtain ⟨x', hx', hq'⟩ := Set.mem_iUnion₂.1 hq
    have h2 : n + (m - n - 1 + 1) = m := by omega
    have h4 : p (n + (m - n - 1 + 1)) ∉ A := hpT.2 (m - n - 1)
    rw [h2] at h4
    exact h4 (hq'.1 ▸ hx')
  have hUdisj : Pairwise (Function.onFun Disjoint U) := by
    intro n m hnm
    rcases lt_or_gt_of_ne hnm with h | h
    · exact hdis n m h
    · exact (hdis m n h).symm
  have hae : hit A =ᵐ[X.law y] ⋃ n, U n := by
    filter_upwards [X.transient y A] with p ⟨N, hN⟩
    apply propext
    constructor
    · rintro ⟨m, hm⟩
      have hmN : m ≤ N := by
        by_contra h; exact hN m (by omega) hm
      have hspec := Nat.findGreatest_spec (P := fun k => p k ∈ A) hmN hm
      set n := Nat.findGreatest (fun k => p k ∈ A) N with hn
      refine Set.mem_iUnion.2 ⟨n, Set.mem_iUnion₂.2 ⟨p n, hspec, rfl, ?_⟩⟩
      intro k h
      have hle : n + (k+1) ≤ N := by
        by_contra h'; exact hN _ (by omega) h
      have := Nat.le_findGreatest (P := fun k => p k ∈ A) hle h
      omega
    · intro hp
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hp
      obtain ⟨x, hx, hpT⟩ := Set.mem_iUnion₂.1 hn
      exact ⟨n, hpT.1 ▸ hx⟩
  calc X.law y (hit A) = X.law y (⋃ n, U n) := measure_congr hae
    _ = ∑' n, X.law y (U n) := measure_iUnion hUdisj hU
    _ = ∑' n, ∑ x ∈ A, X.law y (atSite n x) * X.law x (escape A) := by
        congr 1; funext n; rw [hUm]; exact Finset.sum_congr rfl (fun x _ => hTm n x)
    _ = ∑ x ∈ A, ∑' n, X.law y (atSite n x) * X.law x (escape A) :=
        Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)
    _ = ∑ x ∈ A, green X y x * X.law x (escape A) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [green, ENNReal.tsum_mul_right]

lemma cross1 {d : ℕ} (X : Walk d) (hs : ∀ x y, green X x y = green X y x)
    (A B : Finset (Site d)) :
    crossTerm X A B = (2 * (d : ℝ≥0∞)) * ∑ y ∈ B, X.law y (escape B) * X.law y (hit A) := by
  unfold crossTerm
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [lastExit, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [hs x y]; ring

lemma cross2 {d : ℕ} (X : Walk d) (A B : Finset (Site d)) :
    crossTerm X A B = (2 * (d : ℝ≥0∞)) * ∑ x ∈ A, X.law x (escape A) * X.law x (hit B) := by
  unfold crossTerm
  congr 1
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [lastExit, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  ring

lemma hit_mono {d : ℕ} {A A' : Finset (Site d)} (h : A ⊆ A') : hit A ⊆ hit A' :=
  fun p ⟨n, hn⟩ => ⟨n, h hn⟩

end OMA.S_arxiv_2010_15830

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_15830.main := by
  intro d X hs _ A A' B B' hA hB
  open OMA.S_arxiv_2010_15830 in
  have h1 : crossTerm X A B ≤ crossTerm X A' B := by
    rw [cross1 X hs, cross1 X hs]
    gcongr with y hy
    exact hit_mono hA
  open OMA.S_arxiv_2010_15830 in
  have h2 : crossTerm X A' B ≤ crossTerm X A' B' := by
    rw [cross2 X, cross2 X]
    gcongr with y hy
    exact hit_mono hB
  open OMA.S_arxiv_2010_15830 in
  have hfin : crossTerm X A' B' ≠ ⊤ := by
    haveI := X.probability
    rw [cross2 X]
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top d)) (ENNReal.sum_lt_top.2 fun x _ => ?_).ne
    exact (ENNReal.mul_ne_top (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_ne_top _ _)).lt_top
  exact ENNReal.toReal_mono hfin (h1.trans h2)
