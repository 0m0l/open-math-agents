import OMAReductions.R_Erdos11_erdos_11_variants_finite_bound2_R2
import Mathlib.Data.Nat.Squarefree

/-!
# Erdős 11: multiples of 3 from 2^16 up to 2^18

The merged step `Erdos11.erdos_11.variants.finite_bound2.R2.H1` asks for every odd multiple
of 3 in `2^16 < n < 2^50`. This reduction proves the block `n ≤ 2^18` by the same kernel
search used up to `2^16`: one of `n - 2^l` for `l < 6` is squarefree (`Nat.minSqFac`).
In this range the witness never needs `l > 4`. The two hypotheses are the open tail split
at `2^34`.

Credit: @Deldor14
-/

namespace OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2_H1_R1

private theorem search_spec {n : ℕ}
    (h : (List.range 6).any (fun l => decide (2 ^ l ≤ n) && (n - 2 ^ l).minSqFac.isNone) = true) :
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  obtain ⟨l, -, hl⟩ := List.any_eq_true.mp h
  obtain ⟨hle, hs⟩ := Bool.and_eq_true_iff.mp hl
  exact ⟨n - 2 ^ l, l, Nat.squarefree_iff_minSqFac.mpr (Option.isNone_iff_eq_none.mp hs),
    (Nat.sub_add_cancel (of_decide_eq_true hle)).symm⟩

private theorem from_block {start j : ℕ}
    (h : ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (start + i) + 3) &&
        (6 * (start + i) + 3 - 2 ^ l).minSqFac.isNone)) = true)
    (hj : j < 512) :
    ∃ k l : ℕ, Squarefree k ∧ 6 * (start + j) + 3 = k + 2 ^ l := by
  have hmem := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  exact search_spec hmem


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_0 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (10923 + i) + 3) &&
        (6 * (10923 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_1 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (11435 + i) + 3) &&
        (6 * (11435 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_2 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (11947 + i) + 3) &&
        (6 * (11947 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_3 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (12459 + i) + 3) &&
        (6 * (12459 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_4 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (12971 + i) + 3) &&
        (6 * (12971 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_5 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (13483 + i) + 3) &&
        (6 * (13483 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_6 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (13995 + i) + 3) &&
        (6 * (13995 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_7 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (14507 + i) + 3) &&
        (6 * (14507 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_8 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (15019 + i) + 3) &&
        (6 * (15019 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_9 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (15531 + i) + 3) &&
        (6 * (15531 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_10 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (16043 + i) + 3) &&
        (6 * (16043 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_11 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (16555 + i) + 3) &&
        (6 * (16555 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_12 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (17067 + i) + 3) &&
        (6 * (17067 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_13 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (17579 + i) + 3) &&
        (6 * (17579 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_14 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (18091 + i) + 3) &&
        (6 * (18091 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_15 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (18603 + i) + 3) &&
        (6 * (18603 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_16 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (19115 + i) + 3) &&
        (6 * (19115 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_17 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (19627 + i) + 3) &&
        (6 * (19627 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_18 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (20139 + i) + 3) &&
        (6 * (20139 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_19 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (20651 + i) + 3) &&
        (6 * (20651 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_20 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (21163 + i) + 3) &&
        (6 * (21163 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_21 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (21675 + i) + 3) &&
        (6 * (21675 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_22 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (22187 + i) + 3) &&
        (6 * (22187 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_23 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (22699 + i) + 3) &&
        (6 * (22699 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_24 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (23211 + i) + 3) &&
        (6 * (23211 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_25 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (23723 + i) + 3) &&
        (6 * (23723 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_26 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (24235 + i) + 3) &&
        (6 * (24235 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_27 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (24747 + i) + 3) &&
        (6 * (24747 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_28 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (25259 + i) + 3) &&
        (6 * (25259 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_29 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (25771 + i) + 3) &&
        (6 * (25771 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_30 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (26283 + i) + 3) &&
        (6 * (26283 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_31 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (26795 + i) + 3) &&
        (6 * (26795 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_32 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (27307 + i) + 3) &&
        (6 * (27307 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_33 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (27819 + i) + 3) &&
        (6 * (27819 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_34 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (28331 + i) + 3) &&
        (6 * (28331 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_35 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (28843 + i) + 3) &&
        (6 * (28843 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_36 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (29355 + i) + 3) &&
        (6 * (29355 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_37 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (29867 + i) + 3) &&
        (6 * (29867 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_38 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (30379 + i) + 3) &&
        (6 * (30379 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_39 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (30891 + i) + 3) &&
        (6 * (30891 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_40 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (31403 + i) + 3) &&
        (6 * (31403 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_41 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (31915 + i) + 3) &&
        (6 * (31915 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_42 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (32427 + i) + 3) &&
        (6 * (32427 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_43 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (32939 + i) + 3) &&
        (6 * (32939 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_44 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (33451 + i) + 3) &&
        (6 * (33451 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_45 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (33963 + i) + 3) &&
        (6 * (33963 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_46 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (34475 + i) + 3) &&
        (6 * (34475 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_47 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (34987 + i) + 3) &&
        (6 * (34987 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_48 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (35499 + i) + 3) &&
        (6 * (35499 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_49 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (36011 + i) + 3) &&
        (6 * (36011 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_50 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (36523 + i) + 3) &&
        (6 * (36523 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_51 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (37035 + i) + 3) &&
        (6 * (37035 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_52 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (37547 + i) + 3) &&
        (6 * (37547 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_53 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (38059 + i) + 3) &&
        (6 * (38059 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_54 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (38571 + i) + 3) &&
        (6 * (38571 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_55 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (39083 + i) + 3) &&
        (6 * (39083 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_56 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (39595 + i) + 3) &&
        (6 * (39595 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_57 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (40107 + i) + 3) &&
        (6 * (40107 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_58 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (40619 + i) + 3) &&
        (6 * (40619 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_59 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (41131 + i) + 3) &&
        (6 * (41131 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_60 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (41643 + i) + 3) &&
        (6 * (41643 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_61 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (42155 + i) + 3) &&
        (6 * (42155 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_62 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (42667 + i) + 3) &&
        (6 * (42667 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem block_63 :
    ((List.range 512).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 6 * (43179 + i) + 3) &&
        (6 * (43179 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel


private theorem up_to_18 (n : ℕ) (hn : Odd n) (hlo : 2 ^ 16 < n) (hhi : n ≤ 2 ^ 18) (h3 : 3 ∣ n) :
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  have h2 : n % 2 = 1 := Nat.odd_iff.mp hn
  have h3m : n % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
  have hmod : n % 6 = 3 := by omega
  have hdiv : 6 ∣ n - 3 := by
    have hle : 3 ≤ n := by omega
    exact (Nat.dvd_iff_mod_eq_zero).2 (by omega)
  obtain ⟨k, hk⟩ := hdiv
  have hnform : n = 6 * k + 3 := by omega
  have hklo : 10923 ≤ k := by omega
  have hkhi : k ≤ 43690 := by omega
  let j := k - 10923
  have hj : j ≤ 32767 := by dsimp [j]; omega
  have hb : j / 512 < 64 := by omega
  have hjr : j % 512 < 512 := Nat.mod_lt _ (by decide)
  interval_cases hblock : j / 512

  · have hkidx : k = 10923 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 10923) block_0 hjr

  · have hkidx : k = 11435 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 11435) block_1 hjr

  · have hkidx : k = 11947 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 11947) block_2 hjr

  · have hkidx : k = 12459 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 12459) block_3 hjr

  · have hkidx : k = 12971 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 12971) block_4 hjr

  · have hkidx : k = 13483 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 13483) block_5 hjr

  · have hkidx : k = 13995 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 13995) block_6 hjr

  · have hkidx : k = 14507 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 14507) block_7 hjr

  · have hkidx : k = 15019 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 15019) block_8 hjr

  · have hkidx : k = 15531 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 15531) block_9 hjr

  · have hkidx : k = 16043 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 16043) block_10 hjr

  · have hkidx : k = 16555 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 16555) block_11 hjr

  · have hkidx : k = 17067 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 17067) block_12 hjr

  · have hkidx : k = 17579 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 17579) block_13 hjr

  · have hkidx : k = 18091 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 18091) block_14 hjr

  · have hkidx : k = 18603 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 18603) block_15 hjr

  · have hkidx : k = 19115 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 19115) block_16 hjr

  · have hkidx : k = 19627 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 19627) block_17 hjr

  · have hkidx : k = 20139 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 20139) block_18 hjr

  · have hkidx : k = 20651 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 20651) block_19 hjr

  · have hkidx : k = 21163 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 21163) block_20 hjr

  · have hkidx : k = 21675 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 21675) block_21 hjr

  · have hkidx : k = 22187 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 22187) block_22 hjr

  · have hkidx : k = 22699 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 22699) block_23 hjr

  · have hkidx : k = 23211 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 23211) block_24 hjr

  · have hkidx : k = 23723 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 23723) block_25 hjr

  · have hkidx : k = 24235 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 24235) block_26 hjr

  · have hkidx : k = 24747 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 24747) block_27 hjr

  · have hkidx : k = 25259 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 25259) block_28 hjr

  · have hkidx : k = 25771 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 25771) block_29 hjr

  · have hkidx : k = 26283 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 26283) block_30 hjr

  · have hkidx : k = 26795 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 26795) block_31 hjr

  · have hkidx : k = 27307 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 27307) block_32 hjr

  · have hkidx : k = 27819 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 27819) block_33 hjr

  · have hkidx : k = 28331 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 28331) block_34 hjr

  · have hkidx : k = 28843 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 28843) block_35 hjr

  · have hkidx : k = 29355 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 29355) block_36 hjr

  · have hkidx : k = 29867 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 29867) block_37 hjr

  · have hkidx : k = 30379 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 30379) block_38 hjr

  · have hkidx : k = 30891 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 30891) block_39 hjr

  · have hkidx : k = 31403 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 31403) block_40 hjr

  · have hkidx : k = 31915 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 31915) block_41 hjr

  · have hkidx : k = 32427 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 32427) block_42 hjr

  · have hkidx : k = 32939 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 32939) block_43 hjr

  · have hkidx : k = 33451 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 33451) block_44 hjr

  · have hkidx : k = 33963 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 33963) block_45 hjr

  · have hkidx : k = 34475 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 34475) block_46 hjr

  · have hkidx : k = 34987 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 34987) block_47 hjr

  · have hkidx : k = 35499 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 35499) block_48 hjr

  · have hkidx : k = 36011 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 36011) block_49 hjr

  · have hkidx : k = 36523 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 36523) block_50 hjr

  · have hkidx : k = 37035 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 37035) block_51 hjr

  · have hkidx : k = 37547 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 37547) block_52 hjr

  · have hkidx : k = 38059 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 38059) block_53 hjr

  · have hkidx : k = 38571 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 38571) block_54 hjr

  · have hkidx : k = 39083 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 39083) block_55 hjr

  · have hkidx : k = 39595 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 39595) block_56 hjr

  · have hkidx : k = 40107 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 40107) block_57 hjr

  · have hkidx : k = 40619 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 40619) block_58 hjr

  · have hkidx : k = 41131 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 41131) block_59 hjr

  · have hkidx : k = 41643 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 41643) block_60 hjr

  · have hkidx : k = 42155 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 42155) block_61 hjr

  · have hkidx : k = 42667 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 42667) block_62 hjr

  · have hkidx : k = 43179 + j % 512 := by
      dsimp [j]
      omega
    rw [hnform, hkidx]
    exact from_block (start := 43179) block_63 hjr


/-- Odd multiples of 3 from `2^18` up to `2^34`. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 2 ^ 18 < n → n < 2 ^ 34 → 3 ∣ n →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

/-- Odd multiples of 3 from `2^34` up to `2^50`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 2 ^ 34 ≤ n → n < 2 ^ 50 → 3 ∣ n →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2.H1 := by
  intro h1 h2 n hn hlo h50 h3
  by_cases hsmall : n ≤ 2 ^ 18
  · exact up_to_18 n hn hlo hsmall h3
  · by_cases hmid : n < 2 ^ 34
    · exact h1 n hn (by omega) hmid h3
    · exact h2 n hn (by omega) h50 h3

end OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2_H1_R1
