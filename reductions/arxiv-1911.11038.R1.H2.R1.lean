import OMAReductions.R_arxiv_1911_11038_R1

/-!
# Finite certificates for the strict subpartition problem

Write a partition as the complement of its omitted parts. At deficit d the
omitted parts sum to d and therefore all lie between 1 and d. Let the score
with offset j count the subpartitions whose upper-tail counts exceed the
partition's upper-tail counts by at most j. Offset zero recovers the requested
subpartition count.

Adding a part above d sends each score to the sum of two neighboring scores.
Thus an entire profile comparison is preserved in all larger dimensions.
The second step only requires a finite prefix of comparisons and a single
finite profile test for each deficit. The first step covers deficits 26–65.
-/

namespace OMA.R_arxiv_1911_11038_R1_H2_R1
open Finset

lemma ground_succ (n : ℕ) : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
  ext x
  simp
  omega

lemma filter_new (n : ℕ) (a : Finset ℕ) (ha : a ⊆ Icc 1 n) (x : ℕ) (hx : x ≤ n+1) :
    ((insert (n+1) a).filter (x ≤ ·)).card = (a.filter (x ≤ ·)).card + 1 := by
  have hn : n+1 ∉ a := fun h => Nat.not_succ_le_self _ (mem_Icc.mp (ha h)).2
  simp [filter_insert,hx,hn]

lemma count_step (score : ℕ → Finset ℕ → ℕ → ℕ)
    (spec : ∀ n M j, score n M j = {μ : Finset ℕ | μ ⊆ Icc 1 n ∧ ∀ x ∈ μ,
      (μ.filter (x ≤ ·)).card ≤ (((Icc 1 n \ M).filter (x ≤ ·)).card + j)}.ncard)
    (n : ℕ) (M : Finset ℕ) (j : ℕ) (hM : n+1 ∉ M) :
    score (n+1) M j = score n M (j+1) + score n M j := by
  classical
  let fits (a μ : Finset ℕ) (j : ℕ) := ∀ x ∈ μ,
    (μ.filter (x ≤ ·)).card ≤ (a.filter (x ≤ ·)).card + j
  have count (n j) : score n M j = ∑ μ ∈ (Icc 1 n).powerset,
      (if fits (Icc 1 n \ M) μ j then 1 else 0) := by
    rw [spec,Finset.sum_boole,← Set.ncard_coe_finset]
    congr 1
    ext μ
    simp [fits]
  let a := Icc 1 n \ M
  have ha : a ⊆ Icc 1 n := sdiff_subset
  have cap : insert (n+1) (Icc 1 n) \ M = insert (n+1) a := by ext x; simp [a]; grind
  have hn : n+1 ∉ Icc 1 n := by simp
  rw [count,count,count,ground_succ,cap,sum_powerset_insert hn]
  congr 1
  · apply sum_congr rfl
    intro μ hμ
    have hm := mem_powerset.mp hμ
    have eq : fits (insert (n+1) a) μ j ↔ fits a μ (j+1) := by
      constructor <;> intro H x hx <;> specialize H x hx
      · rw [filter_new n a ha x ((mem_Icc.mp (hm hx)).2.trans (Nat.le_succ n))] at H
        omega
      · rw [filter_new n a ha x ((mem_Icc.mp (hm hx)).2.trans (Nat.le_succ n))]
        omega
    simp only [eq,a]
  · apply sum_congr rfl
    intro μ hμ
    have hm := mem_powerset.mp hμ
    have eq : fits (insert (n+1) a) (insert (n+1) μ) j ↔ fits a μ j := by
      constructor
      · intro H x hx
        have h := H x (mem_insert_of_mem hx)
        have b := (mem_Icc.mp (hm hx)).2.trans (Nat.le_succ n)
        rw [filter_new n a ha x b,filter_new n μ hm x b] at h
        omega
      · intro H x hx
        rcases mem_insert.mp hx with rfl|hx
        · have zero (B : Finset ℕ) (hB : B ⊆ Icc 1 n) : B.filter (n+1 ≤ ·) = ∅ := by
            apply filter_eq_empty_iff.mpr
            intro x hx
            have := (mem_Icc.mp (hB hx)).2
            omega
          simp only [filter_new n a ha _ le_rfl,filter_new n μ hm _ le_rfl,zero a ha,zero μ hm]; omega
        · have b := (mem_Icc.mp (hm hx)).2.trans (Nat.le_succ n)
          have h := H x hx
          rw [filter_new n a ha x b,filter_new n μ hm x b]
          omega
    simp only [eq,a]

lemma large_offset (score : ℕ → Finset ℕ → ℕ → ℕ)
    (spec : ∀ n M j, score n M j = {μ : Finset ℕ | μ ⊆ Icc 1 n ∧ ∀ x ∈ μ,
      (μ.filter (x ≤ ·)).card ≤ (((Icc 1 n \ M).filter (x ≤ ·)).card + j)}.ncard)
    (n : ℕ) (M : Finset ℕ) (j : ℕ) (hj : n ≤ j) : score n M j = 2^n := by
  rw [spec]
  have eq : {μ : Finset ℕ | μ ⊆ Icc 1 n ∧ ∀ x ∈ μ, (μ.filter (x ≤ ·)).card ≤
      (((Icc 1 n \ M).filter (x ≤ ·)).card + j)} = ((Icc 1 n).powerset : Set (Finset ℕ)) := by
    ext μ
    simp only [Set.mem_ofPred_eq,mem_coe,mem_powerset,and_iff_left_iff_imp]
    intro hm x _
    have hle := card_le_card ((filter_subset (x ≤ ·) μ).trans hm)
    simp at hle
    omega
  rw [eq,Set.ncard_coe_finset]
  simp

lemma ground_sum (N : ℕ) : ∑ x ∈ Icc 1 N, x = (N+1).choose 2 := by
  have eq : Icc 1 N = (range (N+1)).erase 0 := by ext x; simp; omega
  rw [eq]
  have h := sum_erase_add (range (N+1)) (fun x : ℕ => x) (mem_range.mpr (show 0 < N+1 by omega))
  rw [Nat.add_zero,sum_range_id] at h
  rw [h,Nat.choose_two_right]

/-- Uniform subpartition minimization for the next forty deficits. -/
def H1 : Prop := ∀ (N v d : ℕ), 26 ≤ d → d ≤ 65 → d ≤ N → v ≤ (N+1).choose 2 →
  (N+1).choose 2 - v = d →
  let count (A : Finset ℕ) := {μ : Finset ℕ | μ ⊆ Icc 1 N ∧
    ∀ x ∈ μ, (μ.filter (x ≤ ·)).card ≤ (A.filter (x ≤ ·)).card}.ncard
  ∃ A : Finset ℕ, (A ⊆ Icc 1 N ∧ (∑ x ∈ A, x) = v) ∧
    ((∃ i ≤ N, A = (Icc 1 N).erase i) ∨
      (∃ j k : ℕ, 0 < j ∧ j ≤ N ∧ k < j ∧ A = Icc j N ∪ (if k = 0 then ∅ else {k}))) ∧
    ∀ μ : Finset ℕ, (μ ⊆ Icc 1 N ∧ (∑ x ∈ μ, x) = v) → count A ≤ count μ

/-- A finite certificate in each remaining deficit. The cutoff may depend on d. -/
def H2 : Prop := ∀ d : ℕ, 65 < d →
  let score (n : ℕ) (M : Finset ℕ) (j : ℕ) := {μ : Finset ℕ | μ ⊆ Icc 1 n ∧ ∀ x ∈ μ,
      (μ.filter (x ≤ ·)).card ≤ (((Icc 1 n \ M).filter (x ≤ ·)).card + j)}.ncard
  ∃ j k T : ℕ, 0 < j ∧ j ≤ d ∧ k < j ∧
    let L := (Icc 1 (j-1)).erase k
    (∑ x ∈ L, x) = d ∧ ∀ M ⊆ Icc 1 d, (∑ x ∈ M, x) = d →
      (∀ t < T, min (score (d+t) {d} 0) (score (d+t) L 0) ≤ score (d+t) M 0) ∧
      (∀ b ≤ d+T, score (d+T) L b ≤ score (d+T) M b)

theorem main : H1 → H2 → OMA.R_arxiv_1911_11038_R1.H2 := by
  classical
  intro small cert N v _ _ lower upper
  dsimp only
  let d := (N+1).choose 2-v
  intro hd _
  have hN : d ≤ N := by
    have h : (N+1).choose 2 = N.choose 2 + N := by
      simpa only [Nat.choose_one_right,Nat.add_comm] using (Nat.choose_succ_succ N 1)
    dsimp [d]; omega
  by_cases hsmall : d ≤ 65
  · exact small N v d (by omega) hsmall hN upper rfl
  let score (n : ℕ) (M : Finset ℕ) (j : ℕ) := {μ : Finset ℕ | μ ⊆ Icc 1 n ∧ ∀ x ∈ μ,
      (μ.filter (x ≤ ·)).card ≤ (((Icc 1 n \ M).filter (x ≤ ·)).card + j)}.ncard
  obtain ⟨j,k,T,hj,hjd,hk,weight,verify⟩ := cert d (by omega)
  let L := (Icc 1 (j-1)).erase k
  let R : Finset ℕ := {d}
  have hL : L ⊆ Icc 1 d := by
    intro x hx
    obtain ⟨lo,hi⟩ := mem_Icc.mp (mem_of_mem_erase hx)
    exact mem_Icc.mpr ⟨lo,by omega⟩
  have hR : R ⊆ Icc 1 d := singleton_subset_iff.mpr (mem_Icc.mpr ⟨by omega,le_rfl⟩)
  let W := if score N R 0 ≤ score N L 0 then R else L
  have casesW : W = R ∨ W = L := by dsimp [W]; split <;> simp
  have top : Icc 1 d ⊆ Icc 1 N := fun x hx =>
    mem_Icc.mpr ⟨(mem_Icc.mp hx).1,(mem_Icc.mp hx).2.trans hN⟩
  have hw : W ⊆ Icc 1 N := by
    rcases casesW with eq|eq <;> rw [eq]; exacts [hR.trans top,hL.trans top]
  have ws : ∑ x ∈ W, x = d := by rcases casesW with eq|eq <;> simp [eq,R,L,weight]
  have wmin : score N W 0 = min (score N R 0) (score N L 0) := by
    dsimp only [W]
    split <;> rename_i h
    · rw [min_eq_left h]
    · rw [min_eq_right (le_of_not_ge h)]
  have complement (M : Finset ℕ) (hM : M ⊆ Icc 1 N) :
      Icc 1 N \ (Icc 1 N \ M) = M := by
    ext x
    simp only [mem_sdiff]
    constructor
    · rintro ⟨hx,hh⟩
      by_contra bad
      exact hh ⟨hx,bad⟩
    · intro h
      exact ⟨hM h,fun z => z.2 h⟩
  refine ⟨Icc 1 N \ W,⟨sdiff_subset,?_⟩,?_,?_⟩
  · have s := sum_sdiff (f := fun x : ℕ => x) hw
    change (∑ x ∈ Icc 1 N \ W, x) + (∑ x ∈ W, x) = ∑ x ∈ Icc 1 N, x at s
    rw [ground_sum,ws] at s
    dsimp only [d] at s
    omega
  · rcases casesW with eq|eq
    · left
      exact ⟨d,hN,by rw [eq]; ext x; simp [R,mem_sdiff,and_comm]⟩
    · right
      refine ⟨j,k,hj,hjd.trans hN,hk,?_⟩
      rw [eq]
      ext x
      by_cases h : k=0 <;> simp [L,h,mem_sdiff] <;> omega
  · rintro μ ⟨hμ,sumμ⟩
    let M := Icc 1 N \ μ
    have sumM : ∑ x ∈ M, x = d := by
      have s := sum_sdiff (f := fun x : ℕ => x) hμ
      change (∑ x ∈ M, x) + (∑ x ∈ μ, x) = ∑ x ∈ Icc 1 N, x at s
      rw [ground_sum,sumμ] at s
      dsimp only [d]
      omega
    have hm : M ⊆ Icc 1 d := by
      intro x hx
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_sdiff.mp hx).1).1,
        (single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hx).trans_eq sumM⟩
    obtain ⟨pre,edge⟩ := verify M hm sumM
    have reach : score N W 0 ≤ score N M 0 := by
      rw [wmin]
      by_cases early : N-d < T
      · have h := pre (N-d) early
        simpa only [Nat.add_sub_of_le hN] using h
      · have propagate (n : ℕ) : ∀ b, score (d+T+n) L b ≤ score (d+T+n) M b := by
          induction n with
          | zero =>
            intro b
            by_cases bnd : b ≤ d+T
            · exact edge b bnd
            · simp only [Nat.add_zero,large_offset score (fun _ _ _ => rfl) (d+T) _ b (le_of_not_ge bnd),le_refl]
          | succ n ih =>
            intro b
            have hm' : d+T+n+1 ∉ M := fun h => by have := (mem_Icc.mp (hm h)).2; omega
            have hl' : d+T+n+1 ∉ L := fun h => by have := (mem_Icc.mp (hL h)).2; omega
            rw [Nat.add_succ,count_step score (fun _ _ _ => rfl) _ _ b hl',
              count_step score (fun _ _ _ => rfl) _ _ b hm']
            exact Nat.add_le_add (ih (b+1)) (ih b)
        apply (min_le_right _ _).trans
        have := propagate (N-(d+T)) 0
        simpa only [Nat.add_sub_of_le (show d+T ≤ N by omega)] using this
    have recover : Icc 1 N \ M = μ := complement μ hμ
    simpa only [score,Nat.add_zero,recover] using reach

end OMA.R_arxiv_1911_11038_R1_H2_R1
