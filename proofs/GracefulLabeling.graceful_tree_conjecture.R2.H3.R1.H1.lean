import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R2_H3_R1
import Mathlib.Tactic

-- Step GracefulLabeling.graceful_tree_conjecture.R2.H3.R1.H1: hypothesis H1 of reduction GracefulLabeling.graceful_tree_conjecture.R2.H3.R1
-- Credit: @AscentSB

/-!
# Graceful labelling of trees of radius at most 2 (step `R2.H3.R1.H1`)

Every finite tree in which some vertex `c` is within distance 2 of all vertices is graceful; the
other hypotheses of `H1` are not needed. Construction (in the spirit of Hrnčiar and Haviar):

* odd degree `2k+1` at `c`: `c ↦ 0`, children `↦ q, 1, q-1, 2, …` (children with an odd number
  of leaves first, then even, then none). The leaf labels `[k+1, q-k-1]` form a pool passed
  along the children; each child keeps some labels and passes on a set symmetric about the mid
  point of the two child labels. Moving such a symmetric set preserves the edge differences
  (`transfer`), so the leaf differences are exactly `[k+1, q-k-1]` (`chain`, `core_odd`);
* even degree: label the tree without one child `u` and its leaves, add `u` with the next label,
  take the complement labelling, and hang the leaves of `u` on the vertex labelled 0 (`core`);
* `radius2_graceful` transports this to the tree.
-/

namespace OMA.Grace

open Finset

/-- Moving a set of leaves that is symmetric about `(a + b) / 2` from parent label `a` to parent
label `b` preserves the edge differences. Chain version: pool `Q j` hangs on `H j`, moved there
from `P j`, where `P (j+1) = H j`. -/
theorem transfer (n : ℕ) (H P : ℕ → ℕ) (Q : ℕ → Finset ℕ) (hP : ∀ j, P (j + 1) = H j)
    (hend : Q n = ∅)
    (hsym : ∀ j < n, ∀ x ∈ Q j, x ≤ P j + H j ∧ P j + H j - x ∈ Q j) :
    ∀ j ≤ n, ∀ x ∈ Q j, ∃ i, j ≤ i ∧ i < n ∧ ∃ w ∈ Q i, w ∉ Q (i + 1) ∧
      Nat.dist (H i) w = Nat.dist (P j) x := by
  intro j hj
  obtain ⟨m, hm⟩ : ∃ m, n - j = m := ⟨_, rfl⟩
  induction m generalizing j with
  | zero =>
    intro x hx
    have : j = n := by omega
    subst this; simp [hend] at hx
  | succ m ih =>
    intro x hx
    have hjn : j < n := by omega
    obtain ⟨hle, hx'⟩ := hsym j hjn x hx
    have hd : Nat.dist (H j) (P j + H j - x) = Nat.dist (P j) x := by
      unfold Nat.dist; omega
    by_cases hin : P j + H j - x ∈ Q (j + 1)
    · obtain ⟨i, hi1, hi2, w, hw, hw', hdist⟩ := ih (j + 1) (by omega) (by omega) _ hin
      exact ⟨i, by omega, hi2, w, hw, hw', by rw [hdist, hP, hd]⟩
    · exact ⟨j, le_rfl, hjn, _, hx', hin, hd⟩

/-- Child labels along the chain: `q, 1, q - 1, 2, ...`. -/
def Hs (q j : ℕ) : ℕ := if j % 2 = 0 then q - j / 2 else (j + 1) / 2

/-- Holder before step `j`: the centre (label 0), then the previous child. -/
def Ps (q j : ℕ) : ℕ := if j = 0 then 0 else Hs q (j - 1)

/-- Order classes: odd leaf counts first, then positive even ones, then zero. -/
def cls (l : ℕ) : ℕ := if l % 2 = 1 then 0 else if l = 0 then 2 else 1

/-- Pool at step `j` with `S` leaves still to place; `r` = number of odd leaf counts.
Odd phase: one interval centred at `σ/2`, `σ = q + j % 2`; even phase: two intervals with
inner gap growing by one per step. -/
def pool (q r S j : ℕ) : Finset ℕ :=
  if j < r then Icc ((q + j % 2 + 1 - S) / 2) ((q + j % 2 + S - 1) / 2)
  else Icc ((q + j % 2 - (j - r) - 1) / 2 + 1 - S / 2) ((q + j % 2 - (j - r) - 1) / 2) ∪
    Icc ((q + j % 2 + (j - r) + 1) / 2) ((q + j % 2 + (j - r) + 1) / 2 + S / 2 - 1)

set_option maxHeartbeats 800000 in
theorem chain (k : ℕ) (L : ℕ → ℕ)
    (hsort : ∀ i j, i ≤ j → j < 2 * k + 1 → cls (L i) ≤ cls (L j)) :
    ∃ Q : ℕ → Finset ℕ,
      Q 0 = Icc (k + 1) (2 * k + 1 + ∑ j ∈ range (2 * k + 1), L j - k - 1) ∧
      (∀ j, Q (j + 1) ⊆ Q j) ∧ Q (2 * k + 1) = ∅ ∧
      (∀ j < 2 * k + 1, (Q j \ Q (j + 1)).card = L j) ∧
      (∀ j < 2 * k + 1, ∀ x ∈ Q j,
        x ≤ Ps (2 * k + 1 + ∑ j ∈ range (2 * k + 1), L j) j +
            Hs (2 * k + 1 + ∑ j ∈ range (2 * k + 1), L j) j ∧
        Ps (2 * k + 1 + ∑ j ∈ range (2 * k + 1), L j) j +
            Hs (2 * k + 1 + ∑ j ∈ range (2 * k + 1), L j) j - x ∈ Q j) := by
  classical
  set n := 2 * k + 1 with hn
  set q := n + ∑ j ∈ range n, L j with hq
  set S : ℕ → ℕ := fun j => ∑ i ∈ Ico j n, L i with hSdef
  have hS0 : q = n + S 0 := by rw [hq, Finset.range_eq_Ico]
  have hSstep : ∀ j < n, S j = L j + S (j + 1) := fun j hj =>
    Finset.sum_eq_sum_Ico_succ_bot hj L
  have hSn : ∀ j, n ≤ j → S j = 0 := fun j hj => by simp [S, Finset.Ico_eq_empty_of_le hj]
  have hSle : ∀ j, S j ≤ S 0 := fun j =>
    Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico (Nat.zero_le _) le_rfl)
  obtain ⟨r, hrn, hodd, heven⟩ : ∃ r, r ≤ n ∧ (∀ j < r, L j % 2 = 1) ∧
      ∀ j, r ≤ j → j < n → L j % 2 = 0 := by
    have hex : ∃ j, n ≤ j ∨ L j % 2 = 0 := ⟨n, Or.inl le_rfl⟩
    refine ⟨Nat.find hex, Nat.find_min' hex (Or.inl le_rfl), fun j hj => ?_, fun j h1 h2 => ?_⟩
    · have := Nat.find_min hex hj; omega
    · rcases Nat.find_spec hex with h | h
      · omega
      · have := hsort _ j h1 h2
        unfold cls at this; split_ifs at this <;> omega
  have hzero : ∀ j i, j ≤ i → i < n → L j = 0 → L i = 0 := fun j i h1 h2 h0 => by
    have := hsort j i h1 h2
    unfold cls at this; rw [h0] at this; split_ifs at this <;> simp_all
  have F1 : ∀ j, j ≤ r → (q + j + S j) % 2 = 1 := by
    intro j
    induction j with
    | zero => intro _; omega
    | succ j ih => intro h; have := hSstep j (by omega); have := hodd j (by omega); omega
  have F2 : ∀ j, r ≤ j → S j % 2 = 0 := fun j hj => by
    have : Even (S j) := Finset.even_sum _ fun i hi => by
      rw [Finset.mem_Ico] at hi; exact Nat.even_iff.mpr (heven i (by omega) hi.2)
    exact Nat.even_iff.mp this
  have F3 : ∀ j, j < n → L j = 0 → S j = 0 := fun j hj h0 =>
    Finset.sum_eq_zero fun i hi => by rw [Finset.mem_Ico] at hi; exact hzero j i hi.1 hi.2 h0
  have hσ : ∀ j < n, Ps q j + Hs q j = q + j % 2 := fun j hj => by
    unfold Ps Hs; split_ifs <;> omega
  have hpar : r < n → (q + r) % 2 = 1 := fun h => by
    have := F1 r le_rfl; have := F2 r le_rfl; omega
  have hcard : ∀ j, (pool q r (S j) j).card = S j := fun j => by
    have := hSle j; have := hSn j
    unfold pool; split_ifs with h
    · have := F1 j (by omega); have := hSstep j (by omega); have := hodd j h
      rw [Nat.card_Icc]; omega
    · have := F2 j (by omega)
      have hp := hpar
      rw [Finset.card_union_of_disjoint, Nat.card_Icc, Nat.card_Icc]
      · by_cases hjn : j < n
        · have := hp (by omega); omega
        · omega
      · rw [Finset.disjoint_left]; intro x hx hx'
        simp only [Finset.mem_Icc] at hx hx'; omega
  have hsub : ∀ j, pool q r (S (j + 1)) (j + 1) ⊆ pool q r (S j) j := by
    intro j x hx
    by_cases hjn : j < n
    · have h1 := hSstep j hjn; have := hSle j; have := hSle (j + 1)
      have hp := hpar
      have := F3 j hjn
      unfold pool at hx ⊢
      split_ifs at hx ⊢ <;> simp only [Finset.mem_union, Finset.mem_Icc] at hx ⊢
      · have := F1 j (by omega); have := F1 (j + 1) (by omega); have := hodd j (by omega); omega
      · omega
      · have := F1 j (by omega); have := F2 (j + 1) (by omega); have := hodd j (by omega)
        have := hp (by omega); omega
      · have := F2 j (by omega); have := F2 (j + 1) (by omega); have := heven j (by omega) hjn
        have := hp (by omega); omega
    · have := hSn (j + 1) (by omega)
      unfold pool at hx
      rw [this] at hx
      split_ifs at hx <;> simp only [Finset.mem_union, Finset.mem_Icc] at hx <;> omega
  refine ⟨fun j => pool q r (S j) j, ?_, hsub, ?_, ?_, ?_⟩
  · have := F1 0 (by omega)
    show pool q r (S 0) 0 = _
    ext x; unfold pool
    split_ifs with h <;> simp only [Finset.mem_union, Finset.mem_Icc] <;> omega
  · rw [← Finset.card_eq_zero]; show (pool q r (S n) n).card = 0; rw [hcard]; exact hSn n le_rfl
  · intro j hj
    show (pool q r (S j) j \ pool q r (S (j + 1)) (j + 1)).card = L j
    rw [Finset.card_sdiff_of_subset (hsub j), hcard, hcard, hSstep j hj]; omega
  · intro j hj x hx
    rw [hσ j hj]
    have := hSle j; have hp := hpar
    change x ∈ pool q r (S j) j at hx
    show _ ∧ _ ∈ pool q r (S j) j
    unfold pool at hx ⊢
    split_ifs at hx ⊢ with h <;> simp only [Finset.mem_union, Finset.mem_Icc] at hx ⊢
    · have := F1 j (by omega); have := hodd j h; have := hSstep j hj; omega
    · have := F2 j (by omega); have := hp (by omega); omega

/-- The labelling data for a centre with children `N`, child `u` having `l u` leaves. -/
def Good {α : Type} (N : Finset α) (l : α → ℕ) (q z : ℕ) (h : α → ℕ) (K : α → Finset ℕ) : Prop :=
  z ≤ q ∧
  (∀ u ∈ N, h u ≤ q ∧ h u ≠ z ∧ (K u).card = l u ∧
    ∀ w ∈ K u, w ≤ q ∧ w ≠ z ∧ ∀ v ∈ N, w ≠ h v) ∧
  (∀ u ∈ N, ∀ v ∈ N, h u = h v → u = v) ∧
  (∀ u ∈ N, ∀ v ∈ N, u ≠ v → Disjoint (K u) (K v)) ∧
  ∀ d ∈ Icc 1 q, (∃ u ∈ N, Nat.dist z (h u) = d) ∨ ∃ u ∈ N, ∃ w ∈ K u, Nat.dist (h u) w = d

theorem core_odd {α : Type} [DecidableEq α] (N : Finset α) (l : α → ℕ) (hN : N.card % 2 = 1) :
    ∃ h : α → ℕ, ∃ K : α → Finset ℕ, Good N l (N.card + ∑ u ∈ N, l u) 0 h K := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, N.card = 2 * k + 1 := ⟨N.card / 2, by omega⟩
  obtain ⟨u0, hu0⟩ : N.Nonempty := Finset.card_pos.1 (by omega)
  set A := N.filter (fun u => l u % 2 = 1) with hA
  set B := N.filter (fun u => l u % 2 = 0 ∧ l u ≠ 0) with hB
  set C := N.filter (fun u => l u = 0) with hC
  set cs := A.toList ++ B.toList ++ C.toList with hcs
  have hmem : ∀ u, u ∈ cs ↔ u ∈ N := by
    intro u
    simp only [hcs, List.mem_append, Finset.mem_toList, hA, hB, hC, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h; by_cases h1 : l u % 2 = 1
      · exact Or.inl (Or.inl ⟨h, h1⟩)
      · by_cases h2 : l u = 0
        · exact Or.inr ⟨h, h2⟩
        · exact Or.inl (Or.inr ⟨h, by omega, h2⟩)
  have hnd : cs.Nodup := by
    simp only [hcs, List.nodup_append, Finset.nodup_toList, true_and, Finset.mem_toList,
      List.mem_append, hA, hB, hC, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rintro a ⟨_, ha⟩ b ⟨_, hb⟩ rfl; omega
    · rintro a (⟨_, ha⟩ | ⟨_, ha⟩) b ⟨_, hb⟩ rfl <;> omega
  have hlen : cs.length = 2 * k + 1 := by
    rw [← List.toFinset_card_of_nodup hnd, ← hk]
    congr 1; ext u; simp [hmem]
  set L : ℕ → ℕ := fun j => l (cs.getD j u0) with hL
  -- class of position j
  have hcls : ∀ j, (hj : j < cs.length) →
      cls (L j) = if j < A.card then 0 else if j < A.card + B.card then 1 else 2 := by
    intro j hj
    simp only [hL]
    rw [List.getD_eq_getElem _ _ hj]
    simp only [hcs]
    have hAl : A.toList.length = A.card := Finset.length_toList A
    have hBl : B.toList.length = B.card := Finset.length_toList B
    by_cases h1 : j < A.card
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)]
      have := List.getElem_mem (l := A.toList) (n := j) (by omega)
      replace this := Finset.mem_filter.1 (Finset.mem_toList.1 this)
      simp [cls, this.2, h1]
    · by_cases h2 : j < A.card + B.card
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        have := List.getElem_mem (l := B.toList) (n := j - A.toList.length) (by omega)
        replace this := Finset.mem_filter.1 (Finset.mem_toList.1 this)
        clear this
        have hx := (Finset.mem_filter.1 (Finset.mem_toList.1
          (List.getElem_mem (l := B.toList) (n := j - A.toList.length) (by omega)))).2
        simp only [h1, h2, if_false, if_true]
        unfold cls; split_ifs <;> omega
      · rw [List.getElem_append_right (by simp; omega)]
        have := List.getElem_mem (l := C.toList) (n := j - (A.toList ++ B.toList).length)
          (by have := Finset.length_toList C
              have hl : cs.length = A.toList.length + B.toList.length + C.toList.length := by
                simp [hcs]; omega
              simp only [List.length_append]; omega)
        replace this := Finset.mem_filter.1 (Finset.mem_toList.1 this)
        clear this
        have hx := (Finset.mem_filter.1 (Finset.mem_toList.1
          (List.getElem_mem (l := C.toList) (n := j - (A.toList ++ B.toList).length) (by
            have := Finset.length_toList C
            have hl : cs.length = A.toList.length + B.toList.length + C.toList.length := by
              simp [hcs]; omega
            simp only [List.length_append]; omega)))).2
        simp only [h1, h2, if_false]
        unfold cls; split_ifs <;> omega
  have hsort : ∀ i j, i ≤ j → j < 2 * k + 1 → cls (L i) ≤ cls (L j) := by
    intro i j hij hj
    rw [hcls i (by omega), hcls j (by omega)]
    split_ifs <;> omega
  obtain ⟨Q, hQ0, hmono, hend, hcard, hsym⟩ := chain k L hsort
  -- index maps
  have hidx : ∀ u ∈ N, cs.idxOf u < 2 * k + 1 := fun u hu =>
    hlen ▸ List.idxOf_lt_length_of_mem ((hmem u).2 hu)
  have hget : ∀ u ∈ N, cs.getD (cs.idxOf u) u0 = u := fun u hu => by
    rw [List.getD_eq_getElem _ _ (hlen ▸ hidx u hu), List.getElem_idxOf]
  have hidx2 : ∀ j < 2 * k + 1, cs.idxOf (cs.getD j u0) = j := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by omega), hnd.idxOf_getElem]
  have hgetN : ∀ j < 2 * k + 1, cs.getD j u0 ∈ N := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact (hmem _).1 (List.getElem_mem _)
  have hsum : ∑ j ∈ range (2 * k + 1), L j = ∑ u ∈ N, l u :=
    Finset.sum_nbij' (fun j => cs.getD j u0) (fun u => cs.idxOf u)
      (fun j hj => hgetN j (Finset.mem_range.1 hj))
      (fun u hu => Finset.mem_range.2 (hidx u hu))
      (fun j hj => hidx2 j (Finset.mem_range.1 hj))
      (fun u hu => hget u hu) (fun _ _ => rfl)
  set q := 2 * k + 1 + ∑ j ∈ range (2 * k + 1), L j with hq
  have hqN : N.card + ∑ u ∈ N, l u = q := by rw [hq, hsum, hk]
  rw [hqN]
  have hanti : ∀ a b, a ≤ b → Q b ⊆ Q a := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih => exact (hmono b).trans ih
  have hQsub : ∀ j, ∀ w ∈ Q j, k + 1 ≤ w ∧ w ≤ q - k - 1 := by
    intro j w hw
    have := hanti 0 j (Nat.zero_le _) hw
    rw [hQ0, Finset.mem_Icc] at this; exact this
  have hHs : ∀ j < 2 * k + 1, (Hs q j ≤ k ∧ 1 ≤ Hs q j ∧ j % 2 = 1) ∨
      (q - k ≤ Hs q j ∧ Hs q j ≤ q ∧ j % 2 = 0) := by
    intro j hj; unfold Hs; split_ifs with h
    · right; refine ⟨by omega, by omega, h⟩
    · left; refine ⟨by omega, by omega, by omega⟩
  have hHinj : ∀ i < 2 * k + 1, ∀ j < 2 * k + 1, Hs q i = Hs q j → i = j := by
    intro i hi j hj he
    have := hHs i hi; have := hHs j hj
    unfold Hs at he; split_ifs at he <;> omega
  refine ⟨fun u => Hs q (cs.idxOf u), fun u => Q (cs.idxOf u) \ Q (cs.idxOf u + 1), ?_⟩
  refine ⟨Nat.zero_le _, ?_, ?_, ?_, ?_⟩
  · intro u hu
    beta_reduce
    have hi := hidx u hu
    refine ⟨by rcases hHs _ hi with h | h <;> omega, by rcases hHs _ hi with h | h <;> omega, ?_, ?_⟩
    · rw [hcard _ hi]; simp only [hL, hget u hu]
    · intro w hw
      have := hQsub _ w (Finset.mem_sdiff.1 hw).1
      refine ⟨by omega, by omega, fun v hv => ?_⟩
      rcases hHs _ (hidx v hv) with h | h <;> omega
  · intro u hu v hv he
    have := hHinj _ (hidx u hu) _ (hidx v hv) he
    rw [← hget u hu, ← hget v hv, this]
  · intro u hu v hv huv
    have hne : cs.idxOf u ≠ cs.idxOf v := fun h => huv (by rw [← hget u hu, ← hget v hv, h])
    rw [Finset.disjoint_left]
    intro w hwu hwv
    rw [Finset.mem_sdiff] at hwu hwv
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hwu.2 (hanti _ _ h hwv.1)
    · exact hwv.2 (hanti _ _ h hwu.1)
  · intro d hd
    rw [Finset.mem_Icc] at hd
    by_cases hC0 : k + 1 ≤ d ∧ d ≤ q - k - 1
    · right
      have hd0 : d ∈ Q 0 := by rw [hQ0, Finset.mem_Icc]; exact hC0
      obtain ⟨i, -, hi, w, hw, hw', hdist⟩ :=
        transfer (2 * k + 1) (Hs q) (Ps q) Q (fun j => by simp [Ps]) hend hsym 0
          (Nat.zero_le _) d hd0
      refine ⟨cs.getD i u0, hgetN i hi, w, ?_, ?_⟩
      · beta_reduce; rw [hidx2 i hi]; exact Finset.mem_sdiff.2 ⟨hw, hw'⟩
      · beta_reduce; rw [hidx2 i hi, hdist]; simp [Ps, Nat.dist]
    · left
      by_cases hsm : d ≤ k
      · refine ⟨cs.getD (2 * d - 1) u0, hgetN _ (by omega), ?_⟩
        beta_reduce; rw [hidx2 _ (by omega)]; unfold Hs
        rw [if_neg (by omega)]; simp [Nat.dist]; omega
      · refine ⟨cs.getD (2 * (q - d)) u0, hgetN _ (by omega), ?_⟩
        beta_reduce; rw [hidx2 _ (by omega)]; unfold Hs
        rw [if_pos (by omega)]; simp [Nat.dist]; omega


theorem core {α : Type} [DecidableEq α] (N : Finset α) (l : α → ℕ) :
    ∃ z : ℕ, ∃ h : α → ℕ, ∃ K : α → Finset ℕ, Good N l (N.card + ∑ u ∈ N, l u) z h K := by
  classical
  by_cases hodd : N.card % 2 = 1
  · obtain ⟨h, K, hg⟩ := core_odd N l hodd
    exact ⟨0, h, K, hg⟩
  rcases N.eq_empty_or_nonempty with hN | ⟨u0, hu0⟩
  · subst hN
    refine ⟨0, fun _ => 0, fun _ => ∅, ?_⟩
    simp [Good]
  set N' := N.erase u0 with hN'
  have hcard : N.card = N'.card + 1 := (Finset.card_erase_add_one hu0).symm
  have hsum : ∑ u ∈ N, l u = ∑ u ∈ N', l u + l u0 := by
    rw [← Finset.sum_erase_add N l hu0]
  obtain ⟨h', K', hz, hU, hinj, hdisj, hdiff⟩ := core_odd N' l (by omega)
  set q' := N'.card + ∑ u ∈ N', l u with hq'
  set Q1 := q' + 1 with hQ1
  have hq : N.card + ∑ u ∈ N, l u = Q1 + l u0 := by omega
  refine ⟨Q1, fun u => if u = u0 then 0 else Q1 - h' u,
    fun u => if u = u0 then Icc (Q1 + 1) (Q1 + l u0) else (K' u).image (fun w => Q1 - w), ?_⟩
  rw [hq]
  have memN' : ∀ u ∈ N, u ≠ u0 → u ∈ N' := fun u hu hne => Finset.mem_erase.2 ⟨hne, hu⟩
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · intro u hu
    by_cases he : u = u0
    · subst he
      simp only [if_true]
      refine ⟨by omega, by omega, by simp, ?_⟩
      intro w hw
      simp only [Finset.mem_Icc] at hw
      refine ⟨by omega, by omega, ?_⟩
      intro v hv
      by_cases hv0 : v = u
      · simp [hv0]; omega
      · simp only [hv0, if_false]; omega
    · have hu' := memN' u hu he
      obtain ⟨h1, h2, h3, h4⟩ := hU u hu'
      simp only [he, if_false]
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [Finset.card_image_of_injOn, h3]
        intro a ha b hb hab
        have := (h4 a ha).1; have := (h4 b hb).1
        simp only at hab; omega
      · intro w hw
        obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hw
        obtain ⟨g1, g2, g3⟩ := h4 w' hw'
        refine ⟨by omega, by omega, ?_⟩
        intro v hv
        by_cases hv0 : v = u0
        · simp only [hv0, if_true]; omega
        · simp only [hv0, if_false]
          have := g3 v (memN' v hv hv0)
          have := (hU v (memN' v hv hv0)).1
          omega
  · intro u hu v hv huv
    by_cases he : u = u0 <;> by_cases hv0 : v = u0
    · rw [he, hv0]
    · simp only [he, hv0, if_true, if_false] at huv
      have := (hU v (memN' v hv hv0)).1; have := (hU v (memN' v hv hv0)).2.1; omega
    · simp only [he, hv0, if_true, if_false] at huv
      have := (hU u (memN' u hu he)).1; have := (hU u (memN' u hu he)).2.1; omega
    · simp only [he, hv0, if_false] at huv
      have := (hU u (memN' u hu he)).1; have := (hU v (memN' v hv hv0)).1
      exact hinj u (memN' u hu he) v (memN' v hv hv0) (by omega)
  · intro u hu v hv huv
    rw [Finset.disjoint_left]
    intro w hwu hwv
    by_cases he : u = u0 <;> by_cases hv0 : v = u0
    · exact huv (he.trans hv0.symm)
    · simp only [he, hv0, if_true, if_false, Finset.mem_Icc, Finset.mem_image] at hwu hwv
      obtain ⟨w', hw', rfl⟩ := hwv
      have := ((hU v (memN' v hv hv0)).2.2.2 w' hw').1; omega
    · simp only [he, hv0, if_true, if_false, Finset.mem_Icc, Finset.mem_image] at hwu hwv
      obtain ⟨w', hw', rfl⟩ := hwu
      have := ((hU u (memN' u hu he)).2.2.2 w' hw').1; omega
    · simp only [he, hv0, if_false, Finset.mem_image] at hwu hwv
      obtain ⟨a, ha, hwa⟩ := hwu
      obtain ⟨b, hb, hwb⟩ := hwv
      have := ((hU u (memN' u hu he)).2.2.2 a ha).1
      have := ((hU v (memN' v hv hv0)).2.2.2 b hb).1
      have hab : a = b := by omega
      subst hab
      exact Finset.disjoint_left.1 (hdisj u (memN' u hu he) v (memN' v hv hv0) huv) ha hb
  · intro d hd
    simp only [Finset.mem_Icc] at hd
    have hu0N' : u0 ∉ N' := Finset.notMem_erase u0 N
    have neq : ∀ u ∈ N', u ≠ u0 := fun u hu h => hu0N' (h ▸ hu)
    have memN : ∀ u ∈ N', u ∈ N := fun u hu => Finset.mem_of_mem_erase hu
    by_cases h1 : d ≤ q'
    · rcases hdiff d (Finset.mem_Icc.2 ⟨hd.1, h1⟩) with ⟨u, hu', hdu⟩ | ⟨u, hu', w, hw, hdw⟩
      · left
        refine ⟨u, memN u hu', ?_⟩
        simp only [neq u hu', if_false]
        have := (hU u hu').1
        rw [← hdu]; unfold Nat.dist; omega
      · right
        refine ⟨u, memN u hu', Q1 - w, ?_, ?_⟩
        · simp only [neq u hu', if_false]; exact Finset.mem_image_of_mem _ hw
        · simp only [neq u hu', if_false]
          have := (hU u hu').1; have := ((hU u hu').2.2.2 w hw).1
          rw [← hdw]; unfold Nat.dist; omega
    · by_cases h2 : d = Q1
      · left; exact ⟨u0, hu0, by simp [Nat.dist]; omega⟩
      · right
        refine ⟨u0, hu0, d, by simp; omega, by simp [Nat.dist]⟩


theorem exists_bij_of_card_eq {α : Type} (s : Finset α) (t : Finset ℕ) (h : s.card = t.card) :
    ∃ e : α → ℕ, (∀ x ∈ s, e x ∈ t) ∧ (∀ x ∈ s, ∀ y ∈ s, e x = e y → x = y) ∧
      ∀ w ∈ t, ∃ x ∈ s, e x = w := by
  classical
  let f : s ≃ t := Fintype.equivOfCardEq (by simpa using h)
  refine ⟨fun x => if hx : x ∈ s then (f ⟨x, hx⟩ : ℕ) else 0, fun x hx => by simp [hx],
    fun x hx y hy hxy => ?_, fun w hw => ?_⟩
  · simp only [hx, hy, dite_true] at hxy
    simpa using f.injective (Subtype.ext hxy)
  · obtain ⟨⟨x, hx⟩, hfx⟩ := f.surjective ⟨w, hw⟩
    exact ⟨x, hx, by simp [hx, hfx]⟩

theorem exists_mid {V : Type} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree) (c : V)
    (hc : ∀ v, T.dist c v ≤ 2) (v : V) (h1 : v ≠ c) (h2 : ¬ T.Adj c v) :
    ∃ u, T.Adj c u ∧ T.Adj u v := by
  obtain ⟨w, hw⟩ := hT.connected.exists_walk_length_eq_dist c v
  have h0 : T.dist c v ≠ 0 := fun h => h1 (hT.connected.dist_eq_zero_iff.mp h).symm
  have h1' : T.dist c v ≠ 1 := fun h => h2 (SimpleGraph.dist_eq_one_iff_adj.mp h)
  have h3 := hc v
  have hl : w.length = 2 := by omega
  rcases w with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, w⟩⟩⟩
  · simp at hl
  · simp at hl
  · exact ⟨_, a1, a2⟩
  · simp at hl

theorem radius2_graceful {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) (c : V) (hc : ∀ v, T.dist c v ≤ 2) :
    ∃ g : V → ℕ, Function.Injective g ∧ (∀ x, g x ≤ T.edgeFinset.card) ∧
      ∀ d ∈ Icc 1 T.edgeFinset.card, ∃ x y, T.Adj x y ∧ Nat.dist (g x) (g y) = d := by
  choose! p hp1 hp2 using exists_mid T hT c hc
  set N := univ.filter (T.Adj c) with hNdef
  set D := univ.filter (fun v => v ≠ c ∧ ¬ T.Adj c v) with hDdef
  set l : V → ℕ := fun u => (D.filter (fun v => p v = u)).card with hldef
  obtain ⟨z, h, K, hz, hN, hinj, hdisj, hcov⟩ := core N l
  have hpN : ∀ v ∈ D, p v ∈ N := fun v hv => by
    simp only [hDdef, mem_filter, mem_univ, true_and] at hv
    simpa [hNdef] using hp1 v hv.1 hv.2
  have hq : N.card + ∑ u ∈ N, l u = T.edgeFinset.card := by
    have hD : D.card = ∑ u ∈ N, l u := card_eq_sum_card_fiberwise (fun v hv => hpN v hv)
    have hU : (univ : Finset V) = insert c (N ∪ D) := by
      ext v; by_cases hv : v = c
      · simp [hv]
      · simp [hNdef, hDdef, hv, em]
    have hcN : c ∉ N ∪ D := by simp [hNdef, hDdef]
    have hND : Disjoint N D := by
      rw [disjoint_left]; intro v hv hv'
      simp only [hNdef, hDdef, mem_filter, mem_univ, true_and] at hv hv'
      exact hv'.2 hv
    have := hT.card_edgeFinset
    rw [← card_univ, hU, card_insert_of_notMem hcN, card_union_of_disjoint hND, hD] at this
    omega
  rw [← hq]
  have hcard : ∀ u ∈ N, (D.filter (fun v => p v = u)).card = (K u).card :=
    fun u hu => ((hN u hu).2.2.1).symm
  choose! e he1 he2 he3 using fun u hu => exists_bij_of_card_eq _ _ (hcard u hu)
  have hleaf : ∀ v, v ≠ c → ¬ T.Adj c v → p v ∈ N ∧ e (p v) v ∈ K (p v) := by
    intro v h1 h2
    have hv : v ∈ D := by simp [hDdef, h1, h2]
    exact ⟨hpN v hv, he1 _ (hpN v hv) v (by simp [hv])⟩
  have hNm : ∀ {u}, T.Adj c u → u ∈ N := fun hu => by simp [hNdef, hu]
  refine ⟨fun v => if v = c then z else if T.Adj c v then h v else e (p v) v, ?_, ?_, ?_⟩
  · intro x y hxy
    simp only at hxy
    by_cases hx : x = c <;> by_cases hy : y = c
    · rw [hx, hy]
    · exfalso; simp only [hx, hy, if_true, if_false] at hxy
      by_cases ay : T.Adj c y
      · simp only [ay, if_true] at hxy; exact (hN y (hNm ay)).2.1 hxy.symm
      · simp only [ay, if_false] at hxy
        obtain ⟨h1, h2⟩ := hleaf y hy ay
        exact ((hN _ h1).2.2.2 _ h2).2.1 hxy.symm
    · exfalso; simp only [hx, hy, if_true, if_false] at hxy
      by_cases ax : T.Adj c x
      · simp only [ax, if_true] at hxy; exact (hN x (hNm ax)).2.1 hxy
      · simp only [ax, if_false] at hxy
        obtain ⟨h1, h2⟩ := hleaf x hx ax
        exact ((hN _ h1).2.2.2 _ h2).2.1 hxy
    · simp only [hx, hy, if_false] at hxy
      by_cases ax : T.Adj c x <;> by_cases ay : T.Adj c y <;>
        simp only [ax, ay, if_true, if_false] at hxy
      · exact hinj x (hNm ax) y (hNm ay) hxy
      · exfalso; obtain ⟨h1, h2⟩ := hleaf y hy ay
        exact ((hN _ h1).2.2.2 _ h2).2.2 x (hNm ax) hxy.symm
      · exfalso; obtain ⟨h1, h2⟩ := hleaf x hx ax
        exact ((hN _ h1).2.2.2 _ h2).2.2 y (hNm ay) hxy
      · obtain ⟨h1, h2⟩ := hleaf x hx ax
        obtain ⟨h1', h2'⟩ := hleaf y hy ay
        have xD : x ∈ D := by simp [hDdef, hx, ax]
        have yD : y ∈ D := by simp [hDdef, hy, ay]
        by_cases hp : p x = p y
        · rw [hp] at hxy
          exact he2 _ h1' x (by simp [xD, hp]) y (by simp [yD]) hxy
        · exfalso
          exact disjoint_left.mp (hdisj _ h1 _ h1' hp) h2 (hxy ▸ h2')
  · intro v
    by_cases hv : v = c
    · simp [hv, hz]
    · by_cases av : T.Adj c v
      · simp [hv, av, (hN v (hNm av)).1]
      · obtain ⟨h1, h2⟩ := hleaf v hv av
        simp [hv, av, ((hN _ h1).2.2.2 _ h2).1]
  · intro d hd
    rcases hcov d hd with ⟨u, hu, hdu⟩ | ⟨u, hu, w, hw, hdu⟩
    · have au : T.Adj c u := by simpa [hNdef] using hu
      refine ⟨c, u, au, ?_⟩
      simp [au, au.ne.symm, hdu]
    · obtain ⟨x, hxF, rfl⟩ := he3 u hu w hw
      simp only [mem_filter] at hxF
      have xD := hxF.1
      simp only [hDdef, mem_filter, mem_univ, true_and] at xD
      have au : T.Adj c u := by simpa [hNdef] using hu
      refine ⟨u, x, hxF.2 ▸ hp2 x xD.1 xD.2, ?_⟩
      simp [au, au.ne.symm, xD.1, xD.2, hxF.2, hdu]

end OMA.Grace

theorem OMA.solution : OMA.R_GracefulLabeling_graceful_tree_conjecture_R2_H3_R1.H1 := by
  intro V _ _ T _ hT _ _ _ hc
  obtain ⟨c, hc⟩ := hc
  intro m width a _ b _ _ _ _ _ _
  exact OMA.Grace.radius2_graceful T hT c hc
