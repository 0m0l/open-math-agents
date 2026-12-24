import OMAStatements.S_oeis_a372032
import Mathlib

/-!
# A fourth moment criterion for the greedy XOR sequence

OEIS A372032, conjecture of Rémy Sigrist. Statement by Sudharsan Rajendiran.
Reduction by @Coglizer. The count uses the greedy pivot observation in the
LeftToSolve notes of @ordinarybob and @changyk784.

Count a row i for offset m if the partner m XOR a(i) is positive and fresh
just before row i. Write W(m,N) for this count through row N. If m is
still missing, the left choices on those rows inject into [1,m), hence
W(m,N) < m. This part is unconditional.

For offsets B to 2B-1 let S be the sum of the counts. We separate total
growth from dispersion. H1 asks that the mean eventually reach 4B. H2
bounds the sum of fourth powers of deviations from the mean by the
fourth power of half the mean, on arbitrarily long prefixes for each dyadic width.
Clearing denominators makes both tests finite sums over natural numbers.
At any prefix passing both tests, every offset in that interval has appeared.
-/

namespace OMA.R_oeis_a372032_R3
open OMA.S_oeis_a372032

/-- A lower bound on the total number of opportunities over a finite dyadic interval. -/
def H1 : Prop :=
  let W := fun m N : ℕ => ((Finset.Icc 1 N).filter
    (fun i => 0 < (m ^^^ a i) ∧ (m ^^^ a i) ∉ terms (i - 1))).card
  ∀ k : ℕ, let B := 2 ^ k
           ∃ N : ℕ, 4 * B ^ 2 ≤ ∑ m ∈ Finset.Ico B (2 * B), W m N

/-- For each dyadic interval the relative fourth moment is small
on arbitrarily long prefixes. -/
def H2 : Prop :=
  let W := fun m N : ℕ => ((Finset.Icc 1 N).filter
    (fun i => 0 < (m ^^^ a i) ∧ (m ^^^ a i) ∉ terms (i - 1))).card
  ∀ k L : ℕ, ∃ N : ℕ, L ≤ N ∧
    let B := 2 ^ k
    let S := ∑ m ∈ Finset.Ico B (2 * B), W m N
    16 * (∑ m ∈ Finset.Ico B (2 * B), (Nat.dist (B * W m N) S) ^ 4) ≤ S ^ 4


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a372032.R1.lean (via LTS Wiki)
-- By @er3s56, using @RoaringRagnar's prefix analysis.
theorem greedy_fresh (L : List ℕ) (n : ℕ) (ht : 0 < L.getD (n - 1) 0) :
    let x := choose L n
    let y := op x (L.getD (n - 1) 0)
    0 < x ∧ x ∉ L ∧ 0 < y ∧ y ∉ L ∧ y ≠ x := by
  let t := L.getD (n - 1) 0
  let P := fun x : ℕ ↦ 0 < x ∧ x ∉ L ∧ 0 < x ^^^ t ∧ (x ^^^ t) ∉ L ∧ x ^^^ t ≠ x
  let used := insert 0 L.toFinset
  let forbidden := used ∪ used.image (fun x ↦ x ^^^ t)
  obtain ⟨m, hm⟩ := forbidden.finite_toSet.exists_notMem
  have h₁ : m ∉ used := fun h ↦ hm (Finset.mem_union_left _ h)
  have h₂ : m ^^^ t ∉ used := fun h ↦ hm (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨m ^^^ t, h, by simp⟩))
  simp only [used, Finset.mem_insert, List.mem_toFinset, not_or] at h₁ h₂
  have hchange : m ^^^ t ≠ m := by
    intro he
    have hzero : t = 0 := calc
      t = m ^^^ (m ^^^ t) := by simp
      _ = m ^^^ m := by rw [he]
      _ = 0 := Nat.xor_self _
    exact ht.ne' hzero
  change P (sInf {x | P x})
  exact Nat.sInf_mem (s := {x | P x})
    ⟨m, Nat.pos_of_ne_zero h₁.1, h₁.2, Nat.pos_of_ne_zero h₂.1, h₂.2, hchange⟩

theorem prefix_facts (k : ℕ) :
    (terms k).length = 2 * k + 1 ∧ (terms k).Nodup ∧ ∀ x ∈ terms k, 0 < x := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    let L := terms k
    let x := choose L (k + 1)
    let y := op x (L.getD k 0)
    have hi : k < L.length := by change k < (terms k).length; rw [ih.1]; omega
    have hp : L.getD k 0 ∈ L := by
      rw [List.getD_eq_getElem _ 0 hi]
      exact List.getElem_mem hi
    have hg := greedy_fresh L (k + 1) (by simpa using ih.2.2 _ hp)
    change 0 < x ∧ x ∉ L ∧ 0 < y ∧ y ∉ L ∧ y ≠ x at hg
    have step : terms (k + 1) = L ++ [x, y] := rfl
    rw [step]
    refine ⟨by simp [L, ih.1]; omega, ?_, ?_⟩
    · apply List.nodup_append.mpr
      refine ⟨ih.2.1, by simp [Ne.symm hg.2.2.2.2], ?_⟩
      intro z hz w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact fun h ↦ hg.2.1 (h ▸ hz)
      · obtain rfl := List.mem_singleton.mp hw
        exact fun h ↦ hg.2.2.2.1 (h ▸ hz)
    · intro z hz
      rw [List.mem_append, List.mem_cons, List.mem_singleton] at hz
      rcases hz with hz | rfl | rfl
      · exact ih.2.2 _ hz
      · exact hg.1
      · exact hg.2.2.1

theorem same_entry {k j i : ℕ} (h : k ≤ j) (hi : i < (terms k).length) :
    (terms j).getD i 0 = (terms k).getD i 0 := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    change ((terms j) ++ _).getD i 0 = (terms k).getD i 0
    rw [List.getD_append, ih]
    rw [(prefix_facts k).1] at hi
    rw [(prefix_facts j).1]
    omega

theorem positive_injective :
    Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧ Set.InjOn a {n : ℕ | 1 ≤ n} := by
  have index_valid {n : ℕ} (hn : 1 ≤ n) : n - 1 < (terms n).length := by
    rw [(prefix_facts n).1]
    omega
  constructor
  · intro n hn
    change 1 ≤ n at hn
    change 0 < (terms n).getD (n - 1) 0
    apply (prefix_facts n).2.2
    rw [List.getD_eq_getElem _ 0 (index_valid hn)]
    exact List.getElem_mem _
  · intro i hi j hj he
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    let K := max i j
    have hiK : i ≤ K := le_max_left _ _
    have hjK : j ≤ K := le_max_right _ _
    have hi' : i - 1 < (terms K).length := by rw [(prefix_facts K).1]; omega
    have hj' : j - 1 < (terms K).length := by rw [(prefix_facts K).1]; omega
    change (terms i).getD (i - 1) 0 = (terms j).getD (j - 1) 0 at he
    rw [← same_entry hiK (index_valid hi), ← same_entry hjK (index_valid hj),
      List.getD_eq_getElem _ 0 hi', List.getD_eq_getElem _ 0 hj'] at he
    have he' := (List.Nodup.getElem_inj_iff (prefix_facts K).2.1).mp he
    omega


private lemma prefix_mem {i j x : ℕ} (hij : i ≤ j) (hx : x ∈ terms i) :
    x ∈ terms j := by
  induction j, hij using Nat.le_induction with
  | base => exact hx
  | succ j hj ih =>
    rw [terms]
    exact List.mem_append_left _ ih

theorem opportunities_le (m N : ℕ) (hm : 0 < m) (h : m ∉ terms N) :
    ((Finset.Icc 1 N).filter (fun i => 0 < (m ^^^ a i) ∧ (m ^^^ a i) ∉ terms (i-1))).card < m := by
  let p := fun i : ℕ => choose (terms (i - 1)) i
  have pivot {i : ℕ} (hi : 1 ≤ i) : (terms (i - 1)).getD (i - 1) 0 = a i := by
    exact (same_entry (j := i) (Nat.sub_le i 1) (by rw [(prefix_facts _).1]; omega)).symm
  have fresh {i : ℕ} (hi : 1 ≤ i) : 0 < p i ∧ p i ∉ terms (i - 1) := by
    have ht : 0 < (terms (i - 1)).getD (i - 1) 0 := by
      rw [pivot hi]
      exact positive_injective.1 hi
    have hg := greedy_fresh _ i ht
    exact ⟨hg.1, hg.2.1⟩
  have picked {i : ℕ} (hi : 1 ≤ i) : p i ∈ terms i := by
    cases i with
    | zero => omega
    | succ i => simp [terms, p]
  have different {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : p i ≠ p j := by
    intro he
    apply (fresh (i := j) (by omega)).2
    rw [← he]
    exact prefix_mem (by omega) (picked hi)
  refine lt_of_le_of_lt (Finset.card_le_card_of_injOn p (t := Finset.Ico 1 m) ?_ ?_) ?_
  · intro i hi
    obtain ⟨hi, hop, hnew⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi, hin⟩ := Finset.mem_Icc.mp hi
    have ht : 0 < a i := positive_injective.1 hi
    have hchange : m ^^^ a i ≠ m := by
      intro he
      have hzero : a i = 0 := calc
        a i = m ^^^ (m ^^^ a i) := by simp
        _ = m ^^^ m := by rw [he]
        _ = 0 := Nat.xor_self _
      exact ht.ne' hzero
    have hle : p i ≤ m := by
      unfold p choose
      apply Nat.sInf_le
      simp only [Set.mem_ofPred_eq, op, pivot hi]
      exact ⟨hm, fun hx => h (prefix_mem (by omega) hx), hop, hnew, hchange⟩
    refine Finset.mem_Ico.mpr ⟨(fresh hi).1, lt_of_le_of_ne hle ?_⟩
    intro he
    apply h
    rw [← he]
    exact prefix_mem hin (picked hi)
  · intro i hi j hj he
    have hi' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
    have hj' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
    exact le_antisymm (le_of_not_gt fun hji => different hj' hji he.symm)
      (le_of_not_gt fun hij => different hi' hij he)
  · rw [Nat.card_Ico]
    omega

/-- Finite moment test, independent of how the counts were obtained. -/
theorem moment_lower (w : ℕ → ℕ) (B m : ℕ) (hm : m ∈ Finset.Ico B (2 * B))
    (growth : 4 * B ^ 2 ≤ ∑ j ∈ Finset.Ico B (2 * B), w j)
    (spread : let S := ∑ j ∈ Finset.Ico B (2 * B), w j
              16 * (∑ j ∈ Finset.Ico B (2 * B), (Nat.dist (B * w j) S) ^ 4) ≤ S ^ 4) :
    2 * B ≤ w m := by
  let S := ∑ j ∈ Finset.Ico B (2 * B), w j
  let d := fun j => Nat.dist (B * w j) S
  have hterm : (d m) ^ 4 ≤ ∑ j ∈ Finset.Ico B (2 * B), (d j) ^ 4 :=
    Finset.single_le_sum (f := fun j => (d j) ^ 4) (fun _ _ => Nat.zero_le _) hm
  have hdist : 2 * d m ≤ S := by
    apply (Nat.pow_le_pow_iff_left (n := 4) (by decide)).mp
    rw [mul_pow]
    exact le_trans (Nat.mul_le_mul_left 16 hterm) spread
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hm
  have hB : 0 < B := by omega
  apply Nat.le_of_mul_le_mul_left _ hB
  change 4 * B ^ 2 ≤ S at growth
  rw [sq] at growth
  rw [mul_left_comm B 2 B]
  by_cases h : B * w m ≤ S
  · unfold d at hdist
    rw [Nat.dist_eq_sub_of_le h] at hdist
    omega
  · omega

/-- Both numerical tests on the same prefix certify coverage in that prefix. -/
theorem coverage (B N : ℕ) :
    let w := fun m : ℕ => ((Finset.Icc 1 N).filter
      (fun i => 0 < (m ^^^ a i) ∧ (m ^^^ a i) ∉ terms (i - 1))).card
    let S := ∑ m ∈ Finset.Ico B (2 * B), w m
    4 * B ^ 2 ≤ S →
    16 * (∑ m ∈ Finset.Ico B (2 * B), (Nat.dist (B * w m) S) ^ 4) ≤ S ^ 4 →
    ∀ m ∈ Finset.Ico B (2 * B), m ∈ terms N := by
  intro w S growth spread m hm
  by_contra h
  have lo := moment_lower w B m hm growth spread
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hm
  have hi : w m < m := opportunities_le m N (by omega) h
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a372032.main := by
  intro growth spread
  refine ⟨positive_injective.1, positive_injective.2, ?_⟩
  intro m hm
  change 1 ≤ m at hm
  let k := Nat.log 2 m
  let B := 2 ^ k
  have hB : m ∈ Finset.Ico B (2 * B) := by
    refine Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega), ?_⟩
    simpa only [B, k, pow_succ', Nat.succ_eq_add_one] using
      Nat.lt_pow_succ_log_self (b := 2) (by decide) m
  obtain ⟨L, hL⟩ := growth k
  obtain ⟨N, hN, hspread⟩ := spread k L
  have hmN : m ∈ terms N := by
    refine coverage B N ?_ hspread m hB
    refine hL.trans (Finset.sum_le_sum ?_)
    intro j _
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hi, hop⟩ := Finset.mem_filter.mp hi
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2.trans hN⟩, hop⟩
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hmN
  refine ⟨i + 1, Nat.succ_pos _, ?_⟩
  change (terms (i + 1)).getD i 0 = m
  have hindex : i < (terms (i + 1)).length := by rw [(prefix_facts _).1]; omega
  rw [← same_entry (le_max_left (i + 1) N) hindex,
      same_entry (le_max_right (i + 1) N) hi, List.getD_eq_getElem _ 0 hi, he]

end OMA.R_oeis_a372032_R3
