import OMAReductions.R_oeis_a324309_R1_H1_R1_H2_R1
import Mathlib

namespace A324309RepeatedDigits

open OMA.S_oeis_a324309

private def certificate (n : ℕ) (row : ℕ × ℕ) : Prop :=
  ((Nat.digits 10 (2 ^ n)).drop row.1).take 2 = [row.2, row.2]

private theorem certificate_sound {n : ℕ} {row : ℕ × ℕ} (h : certificate n row) :
    HasDouble (2 ^ n) := by
  refine ⟨row.2, ?_⟩
  rw [← h]
  exact (List.take_prefix 2 _).isInfix.trans (List.drop_suffix row.1 _).isInfix

private theorem window (start len n : ℕ) (rows : Array (ℕ × ℕ))
    (hlo : start ≤ n) (hhi : n < start + len)
    (checked : ∀ i : Fin len, certificate (start + i.val) (rows.getD i.val (0, 0))) :
    HasDouble (2 ^ n) := by
  let i : Fin len := ⟨n - start, by omega⟩
  have hi : start + i.val = n := by dsimp [i]; omega
  exact certificate_sound (by simpa only [hi] using checked i)

private def rows201 : Array (ℕ × ℕ) := #[
  (11, 5), (2, 5), (1, 0), (3, 2), (3, 4), (3, 8), (24, 2), (2, 2),
  (11, 9), (8, 3), (8, 6), (5, 4), (5, 8), (3, 4), (3, 8), (3, 7),
  (3, 5), (0, 4), (0, 8), (11, 0), (2, 1), (31, 6), (10, 5), (11, 1),
  (7, 2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check201 : ∀ i : Fin 25,
    certificate (201 + i.val) (rows201.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows226 : Array (ℕ × ℕ) := #[
  (4, 9), (4, 9), (8, 7), (8, 5), (6, 5), (3, 9), (3, 9), (7, 4),
  (11, 0), (12, 0), (3, 8), (3, 7), (0, 4), (0, 8), (1, 7), (1, 5),
  (29, 5), (19, 6), (10, 2), (10, 4), (1, 6), (4, 3), (4, 6), (19, 5),
  (19, 1)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check226 : ∀ i : Fin 25,
    certificate (226 + i.val) (rows226.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows251 : Array (ℕ × ℕ) := #[
  (12, 0), (12, 0), (1, 9), (2, 9), (2, 9), (2, 9), (26, 1), (0, 4),
  (0, 8), (8, 0), (3, 7), (3, 5), (3, 1), (8, 1), (9, 2), (2, 4),
  (3, 8), (3, 7), (3, 5), (3, 1), (3, 2), (17, 5), (20, 4), (7, 3),
  (2, 5)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check251 : ∀ i : Fin 25,
    certificate (251 + i.val) (rows251.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows276 : Array (ℕ × ℕ) := #[
  (2, 1), (2, 2), (0, 4), (0, 8), (47, 6), (4, 9), (4, 9), (7, 6),
  (7, 3), (8, 6), (4, 8), (3, 6), (3, 3), (1, 1), (1, 2), (1, 4),
  (2, 8), (2, 7), (2, 5), (2, 1), (1, 3), (9, 8), (0, 4), (0, 8),
  (5, 3)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check276 : ∀ i : Fin 25,
    certificate (276 + i.val) (rows276.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows301 : Array (ℕ × ℕ) := #[
  (6, 6), (6, 3), (1, 0), (14, 3), (13, 7), (30, 8), (30, 7), (30, 5),
  (6, 9), (25, 8), (25, 7), (26, 5), (19, 6), (18, 2), (12, 8), (3, 3),
  (17, 0), (0, 4), (0, 8), (12, 2), (14, 0), (5, 7), (8, 6), (8, 3),
  (15, 0)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check301 : ∀ i : Fin 25,
    certificate (301 + i.val) (rows301.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows326 : Array (ℕ × ℕ) := #[
  (19, 9), (4, 8), (6, 5), (6, 1), (9, 7), (16, 4), (5, 2), (5, 4),
  (2, 1), (3, 2), (3, 4), (4, 8), (0, 4), (0, 8), (1, 7), (1, 5),
  (14, 9), (14, 9), (28, 8), (5, 7), (1, 6), (22, 0), (12, 7), (3, 7),
  (4, 5)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check326 : ∀ i : Fin 25,
    certificate (326 + i.val) (rows326.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows351 : Array (ℕ × ℕ) := #[
  (13, 2), (13, 4), (1, 9), (36, 6), (15, 9), (15, 9), (4, 9), (0, 4),
  (0, 8), (19, 9), (2, 9), (2, 9), (6, 5), (12, 9), (34, 6), (10, 9),
  (9, 8), (15, 0), (2, 7), (16, 0), (16, 0), (4, 6), (2, 3), (6, 2),
  (7, 4)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check351 : ∀ i : Fin 25,
    certificate (351 + i.val) (rows351.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows376 : Array (ℕ × ℕ) := #[
  (9, 0), (5, 1), (0, 4), (0, 8), (13, 5), (3, 8), (7, 9), (7, 9),
  (7, 9), (9, 5), (4, 2), (6, 2), (6, 4), (1, 1), (1, 2), (1, 4),
  (3, 4), (13, 9), (25, 0), (25, 0), (1, 3), (2, 6), (0, 4), (0, 8),
  (2, 3)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check376 : ∀ i : Fin 25,
    certificate (376 + i.val) (rows376.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows401 : Array (ℕ × ℕ) := #[
  (22, 6), (5, 9), (1, 0), (17, 4), (3, 8), (9, 5), (9, 1), (8, 3),
  (5, 6), (6, 3), (6, 6), (12, 0), (12, 0), (28, 7), (3, 4), (4, 8),
  (4, 7), (0, 4), (0, 8), (14, 4), (7, 2), (20, 4), (20, 8), (5, 7),
  (4, 4)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check401 : ∀ i : Fin 25,
    certificate (401 + i.val) (rows401.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows426 : Array (ℕ × ℕ) := #[
  (4, 8), (13, 4), (43, 9), (8, 4), (41, 4), (18, 2), (5, 6), (16, 2),
  (28, 5), (28, 1), (3, 0), (5, 2), (0, 4), (0, 8), (1, 7), (1, 5),
  (4, 4), (6, 0), (3, 8), (17, 2), (1, 6), (9, 0), (15, 3), (4, 2),
  (5, 4)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check426 : ∀ i : Fin 25,
    certificate (426 + i.val) (rows426.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows451 : Array (ℕ × ℕ) := #[
  (30, 0), (2, 4), (1, 9), (4, 3), (10, 0), (19, 5), (9, 3), (0, 4),
  (0, 8), (14, 7), (6, 1), (6, 2), (7, 4), (5, 0), (10, 6), (10, 3),
  (10, 6), (18, 3), (19, 6), (4, 1), (2, 8), (3, 7), (3, 5), (11, 8),
  (11, 7)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check451 : ∀ i : Fin 25,
    certificate (451 + i.val) (rows451.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows476 : Array (ℕ × ℕ) := #[
  (11, 5), (7, 6), (0, 4), (0, 8), (12, 8), (35, 2), (7, 2), (37, 4),
  (6, 0), (13, 2), (14, 4), (12, 0), (19, 7), (1, 1), (1, 2), (1, 4),
  (11, 6), (10, 2), (12, 6), (32, 2), (1, 3), (9, 6), (0, 4), (0, 8),
  (11, 3)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check476 : ∀ i : Fin 25,
    certificate (476 + i.val) (rows476.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows501 : Array (ℕ × ℕ) := #[
  (6, 5), (7, 1), (1, 0), (2, 0), (2, 0), (2, 0), (4, 4), (4, 8),
  (14, 3), (8, 2), (69, 0), (7, 0), (29, 7), (4, 3), (19, 5), (2, 5),
  (23, 2), (0, 4), (0, 8), (7, 5), (7, 1), (4, 1), (4, 2), (13, 2),
  (2, 4)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check501 : ∀ i : Fin 25,
    certificate (501 + i.val) (rows501.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows526 : Array (ℕ × ℕ) := #[
  (2, 8), (2, 7), (19, 0), (34, 2), (30, 5), (30, 1), (14, 9), (13, 8),
  (22, 1), (22, 2), (23, 4), (5, 5), (0, 4), (0, 8), (1, 7), (1, 5),
  (2, 1), (2, 2), (2, 4), (2, 8), (1, 6), (10, 7), (10, 5), (10, 1),
  (11, 2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check526 : ∀ i : Fin 25,
    certificate (526 + i.val) (rows526.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows551 : Array (ℕ × ℕ) := #[
  (11, 4), (18, 4), (1, 9), (25, 7), (24, 4), (33, 9), (5, 4), (0, 4),
  (0, 8), (38, 9), (27, 2), (22, 0), (21, 1), (14, 6), (14, 3), (6, 0),
  (9, 2), (19, 7), (3, 1), (33, 5), (33, 1), (16, 9), (20, 6), (25, 7),
  (11, 3)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check551 : ∀ i : Fin 25,
    certificate (551 + i.val) (rows551.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows576 : Array (ℕ × ℕ) := #[
  (3, 9), (9, 4), (0, 4), (0, 8), (16, 6), (16, 3), (3, 4), (6, 3),
  (2, 8), (6, 3), (13, 3), (13, 6), (4, 6), (1, 1), (1, 2), (1, 4),
  (36, 3), (36, 6), (19, 3), (19, 6), (1, 3), (9, 8), (0, 4), (0, 8),
  (20, 1)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check576 : ∀ i : Fin 25,
    certificate (576 + i.val) (rows576.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows601 : Array (ℕ × ℕ) := #[
  (21, 2), (21, 4), (1, 0), (3, 6), (14, 8), (11, 6), (33, 6), (22, 6),
  (17, 3), (8, 2), (2, 0), (2, 0), (3, 0), (3, 0), (3, 0), (6, 4),
  (9, 8), (0, 4), (0, 8), (22, 7), (6, 3), (7, 6), (2, 6), (7, 6),
  (7, 3)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check601 : ∀ i : Fin 25,
    certificate (601 + i.val) (rows601.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows626 : Array (ℕ × ℕ) := #[
  (4, 7), (8, 3), (11, 8), (20, 9), (20, 9), (27, 7), (10, 2), (12, 2),
  (12, 4), (5, 7), (19, 5), (19, 1), (0, 4), (0, 8), (1, 7), (1, 5),
  (16, 3), (13, 9), (4, 6), (43, 1), (1, 6), (2, 3), (2, 6), (2, 3),
  (2, 6)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check626 : ∀ i : Fin 25,
    certificate (626 + i.val) (rows626.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows651 : Array (ℕ × ℕ) := #[
  (3, 3), (3, 6), (1, 9), (30, 4), (22, 8), (29, 8), (29, 7), (0, 4),
  (0, 8), (3, 2), (16, 7), (9, 9), (11, 3), (16, 2), (16, 4), (34, 3),
  (34, 6), (4, 8), (35, 6), (10, 9), (10, 9), (7, 9), (8, 9), (8, 9),
  (3, 7)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check651 : ∀ i : Fin 25,
    certificate (651 + i.val) (rows651.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows676 : Array (ℕ × ℕ) := #[
  (3, 5), (13, 5), (0, 4), (0, 8), (14, 4), (22, 7), (22, 5), (6, 4),
  (22, 2), (25, 3), (9, 7), (9, 5), (9, 1), (1, 1), (1, 2), (1, 4),
  (25, 5), (16, 2), (30, 4), (7, 1), (1, 3), (6, 6), (0, 4), (0, 8),
  (21, 2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check676 : ∀ i : Fin 25,
    certificate (676 + i.val) (rows676.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows701 : Array (ℕ × ℕ) := #[
  (32, 3), (2, 5), (1, 0), (7, 7), (4, 0), (4, 0), (5, 0), (2, 2),
  (5, 0), (7, 4), (7, 8), (20, 9), (19, 8), (19, 7), (21, 9), (21, 9),
  (7, 3), (0, 4), (0, 8), (24, 7), (2, 1), (33, 6), (54, 8), (35, 2),
  (49, 6)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check701 : ∀ i : Fin 25,
    certificate (701 + i.val) (rows701.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows726 : Array (ℕ × ℕ) := #[
  (17, 9), (3, 3), (72, 4), (14, 8), (13, 6), (13, 3), (20, 8), (16, 6),
  (15, 2), (11, 9), (10, 8), (10, 7), (0, 4), (0, 8), (1, 7), (1, 5),
  (3, 9), (6, 0), (8, 4), (8, 8), (1, 6), (4, 7), (5, 5), (27, 6),
  (11, 5)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check726 : ∀ i : Fin 25,
    certificate (726 + i.val) (rows726.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows751 : Array (ℕ × ℕ) := #[
  (11, 1), (11, 2), (1, 9), (2, 9), (2, 9), (2, 9), (6, 7), (0, 4),
  (0, 8), (6, 2), (9, 6), (12, 0), (36, 0), (28, 4), (4, 0), (2, 4),
  (16, 4), (30, 9), (4, 1), (19, 0), (13, 7), (10, 6), (7, 1), (5, 7),
  (2, 5)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check751 : ∀ i : Fin 25,
    certificate (751 + i.val) (rows751.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows776 : Array (ℕ × ℕ) := #[
  (2, 1), (2, 2), (0, 4), (0, 8), (15, 0), (8, 1), (8, 2), (9, 4),
  (12, 1), (7, 3), (8, 6), (8, 3), (8, 6), (1, 1), (1, 2), (1, 4),
  (2, 8), (2, 7), (2, 5), (2, 1), (1, 3), (10, 6), (0, 4), (0, 8),
  (3, 7)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check776 : ∀ i : Fin 25,
    certificate (776 + i.val) (rows776.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows801 : Array (ℕ × ℕ) := #[
  (5, 7), (5, 5), (1, 0), (6, 2), (6, 4), (6, 8), (42, 2), (42, 4),
  (22, 9), (3, 3), (3, 6), (13, 4), (8, 4), (6, 6), (6, 3), (5, 7),
  (12, 5), (0, 4), (0, 8), (7, 8), (3, 3), (3, 6), (4, 3), (4, 6),
  (4, 3)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check801 : ∀ i : Fin 25,
    certificate (801 + i.val) (rows801.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows826 : Array (ℕ × ℕ) := #[
  (4, 6), (6, 7), (14, 9), (9, 8), (8, 6), (10, 5), (31, 5), (32, 1),
  (2, 1), (18, 2), (6, 8), (4, 4), (0, 4), (0, 8), (1, 7), (1, 5),
  (13, 9), (3, 6), (10, 1), (21, 7), (1, 6), (23, 9), (9, 9), (6, 3),
  (6, 6)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check826 : ∀ i : Fin 25,
    certificate (826 + i.val) (rows826.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows851 : Array (ℕ × ℕ) := #[
  (7, 3), (7, 6), (1, 9), (12, 3), (13, 6), (4, 7), (4, 5), (0, 4),
  (0, 8), (8, 0), (2, 9), (2, 9), (5, 3), (5, 6), (6, 3), (4, 5),
  (4, 1), (3, 3), (2, 7), (22, 7), (17, 2), (13, 4), (2, 3), (3, 6),
  (3, 3)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check851 : ∀ i : Fin 25,
    certificate (851 + i.val) (rows851.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows876 : Array (ℕ × ℕ) := #[
  (6, 5), (6, 1), (0, 4), (0, 8), (13, 9), (5, 7), (7, 7), (4, 9),
  (9, 5), (41, 0), (47, 8), (11, 0), (11, 0), (1, 1), (1, 2), (1, 4),
  (22, 7), (8, 2), (3, 9), (3, 9), (1, 3), (2, 6), (0, 4), (0, 8),
  (2, 3)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check876 : ∀ i : Fin 25,
    certificate (876 + i.val) (rows876.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows901 : Array (ℕ × ℕ) := #[
  (12, 8), (9, 5), (1, 0), (25, 3), (6, 5), (28, 4), (41, 1), (5, 1),
  (17, 0), (18, 0), (14, 8), (14, 7), (18, 0), (11, 6), (31, 7), (16, 0),
  (4, 3), (0, 4), (0, 8), (33, 4), (25, 8), (25, 7), (3, 0), (12, 8),
  (12, 7)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check901 : ∀ i : Fin 25,
    certificate (901 + i.val) (rows901.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows926 : Array (ℕ × ℕ) := #[
  (12, 5), (6, 1), (6, 2), (6, 4), (3, 7), (3, 5), (3, 1), (3, 2),
  (11, 6), (7, 6), (7, 3), (8, 6), (0, 4), (0, 8), (1, 7), (1, 5),
  (9, 3), (7, 4), (7, 8), (35, 6), (1, 6), (11, 2), (10, 5), (10, 1),
  (30, 8)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check926 : ∀ i : Fin 25,
    certificate (926 + i.val) (rows926.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows951 : Array (ℕ × ℕ) := #[
  (15, 4), (2, 4), (1, 9), (20, 6), (20, 3), (8, 4), (16, 2), (0, 4),
  (0, 8), (4, 1), (4, 2), (4, 4), (4, 8), (4, 7), (4, 5), (32, 3),
  (7, 0), (8, 0), (8, 0), (8, 0), (2, 8), (4, 5), (4, 1), (21, 8),
  (6, 8)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check951 : ∀ i : Fin 25,
    certificate (951 + i.val) (rows951.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows976 : Array (ℕ × ℕ) := #[
  (11, 0), (9, 6), (0, 4), (0, 8), (4, 7), (7, 6), (8, 3), (8, 6),
  (3, 2), (41, 6), (32, 7), (7, 3), (6, 7), (1, 1), (1, 2), (1, 4),
  (12, 1), (7, 6), (7, 3), (6, 7), (1, 3), (28, 5), (0, 4), (0, 8),
  (7, 6)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check976 : ∀ i : Fin 25,
    certificate (976 + i.val) (rows976.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1001 : Array (ℕ × ℕ) := #[
  (7, 3), (3, 7), (1, 0), (2, 0), (2, 0), (2, 0), (4, 8), (29, 0),
  (29, 0), (23, 2), (18, 4), (11, 4), (11, 8), (10, 6), (10, 3), (2, 5),
  (13, 2), (0, 4), (0, 8), (4, 0), (17, 4), (17, 8), (7, 1), (7, 2),
  (2, 4)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1001 : ∀ i : Fin 25,
    certificate (1001 + i.val) (rows1001.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1026 : Array (ℕ × ℕ) := #[
  (2, 8), (2, 7), (21, 7), (32, 0), (6, 4), (9, 0), (16, 2), (16, 4),
  (8, 5), (6, 3), (6, 6), (9, 4), (0, 4), (0, 8), (1, 7), (1, 5),
  (2, 1), (2, 2), (2, 4), (2, 8), (1, 6), (43, 0), (24, 4), (25, 8),
  (4, 8)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1026 : ∀ i : Fin 25,
    certificate (1026 + i.val) (rows1026.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1051 : Array (ℕ × ℕ) := #[
  (25, 5), (22, 8), (1, 9), (23, 5), (24, 1), (21, 0), (9, 3), (0, 4),
  (0, 8), (17, 2), (17, 4), (4, 2), (3, 5), (3, 1), (8, 6), (8, 3),
  (9, 6), (9, 3), (9, 6), (9, 3), (5, 6), (5, 3), (22, 0), (11, 7),
  (17, 6)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1051 : ∀ i : Fin 25,
    certificate (1051 + i.val) (rows1051.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1076 : Array (ℕ × ℕ) := #[
  (29, 0), (13, 6), (0, 4), (0, 8), (3, 6), (4, 3), (4, 6), (24, 5),
  (2, 8), (6, 7), (51, 6), (23, 3), (11, 0), (1, 1), (1, 2), (1, 4),
  (5, 6), (5, 3), (5, 6), (3, 5), (1, 3), (11, 8), (0, 4), (0, 8),
  (6, 4)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1076 : ∀ i : Fin 25,
    certificate (1076 + i.val) (rows1076.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1101 : Array (ℕ × ℕ) := #[
  (4, 3), (4, 6), (1, 0), (5, 6), (18, 6), (15, 2), (16, 4), (4, 3),
  (10, 0), (8, 0), (2, 0), (2, 0), (14, 2), (5, 5), (6, 1), (6, 2),
  (6, 4), (0, 4), (0, 8), (5, 3), (5, 6), (24, 4), (2, 6), (9, 5),
  (22, 7)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1101 : ∀ i : Fin 25,
    certificate (1101 + i.val) (rows1101.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1126 : Array (ℕ × ℕ) := #[
  (6, 1), (6, 2), (24, 2), (12, 4), (4, 8), (4, 7), (5, 5), (11, 6),
  (11, 3), (7, 8), (18, 4), (20, 4), (0, 4), (0, 8), (1, 7), (1, 5),
  (4, 3), (11, 0), (11, 0), (11, 0), (1, 6), (2, 3), (2, 6), (2, 3),
  (2, 6)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1126 : ∀ i : Fin 25,
    certificate (1126 + i.val) (rows1126.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1151 : Array (ℕ × ℕ) := #[
  (19, 3), (16, 1), (1, 9), (6, 8), (6, 7), (13, 5), (8, 5), (0, 4),
  (0, 8), (31, 2), (4, 0), (3, 1), (7, 5), (7, 1), (7, 2), (7, 4),
  (9, 0), (12, 5), (5, 5), (12, 2), (12, 4), (13, 8), (13, 7), (13, 5),
  (13, 1)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1151 : ∀ i : Fin 25,
    certificate (1151 + i.val) (rows1151.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1176 : Array (ℕ × ℕ) := #[
  (15, 6), (10, 1), (0, 4), (0, 8), (12, 4), (10, 8), (10, 7), (7, 2),
  (4, 9), (7, 8), (28, 5), (28, 1), (6, 5), (1, 1), (1, 2), (1, 4),
  (19, 0), (32, 5), (9, 1), (10, 2), (1, 3), (11, 8), (0, 4), (0, 8),
  (11, 1)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1176 : ∀ i : Fin 25,
    certificate (1176 + i.val) (rows1176.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1201 : Array (ℕ × ℕ) := #[
  (3, 2), (2, 5), (1, 0), (58, 9), (37, 5), (40, 2), (20, 7), (2, 2),
  (14, 7), (8, 1), (8, 2), (12, 3), (19, 0), (15, 6), (15, 3), (5, 5),
  (12, 7), (0, 4), (0, 8), (3, 0), (2, 1), (5, 4), (5, 8), (18, 3),
  (28, 5)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1201 : ∀ i : Fin 25,
    certificate (1201 + i.val) (rows1201.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1226 : Array (ℕ × ℕ) := #[
  (26, 5), (6, 0), (7, 0), (7, 0), (7, 0), (8, 0), (8, 0), (6, 5),
  (6, 1), (7, 2), (7, 4), (24, 6), (0, 4), (0, 8), (1, 7), (1, 5),
  (25, 1), (12, 5), (12, 1), (4, 5), (1, 6), (3, 1), (3, 2), (23, 7),
  (29, 7)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1226 : ∀ i : Fin 25,
    certificate (1226 + i.val) (rows1226.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1251 : Array (ℕ × ℕ) := #[
  (5, 3), (7, 4), (1, 9), (2, 9), (2, 9), (2, 9), (3, 9), (0, 4),
  (0, 8), (5, 1), (12, 8), (13, 7), (13, 5), (19, 8), (60, 0), (2, 4),
  (8, 5), (19, 1), (13, 4), (5, 7), (5, 5), (4, 0), (3, 1), (3, 2),
  (2, 5)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1251 : ∀ i : Fin 25,
    certificate (1251 + i.val) (rows1251.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1276 : Array (ℕ × ℕ) := #[
  (2, 1), (2, 2), (0, 4), (0, 8), (7, 3), (12, 2), (13, 4), (4, 6),
  (4, 3), (4, 6), (8, 5), (8, 1), (9, 2), (1, 1), (1, 2), (1, 4),
  (2, 8), (2, 7), (2, 5), (2, 1), (1, 3), (3, 4), (0, 4), (0, 8),
  (6, 4)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1276 : ∀ i : Fin 25,
    certificate (1276 + i.val) (rows1276.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1301 : Array (ℕ × ℕ) := #[
  (6, 8), (6, 7), (1, 0), (18, 3), (18, 6), (5, 8), (3, 4), (3, 8),
  (13, 9), (23, 8), (10, 0), (10, 0), (9, 1), (9, 2), (8, 5), (4, 9),
  (5, 9), (0, 4), (0, 8), (23, 6), (30, 4), (16, 5), (12, 1), (13, 2),
  (5, 6)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1301 : ∀ i : Fin 25,
    certificate (1301 + i.val) (rows1301.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1326 : Array (ℕ × ℕ) := #[
  (5, 3), (7, 2), (14, 5), (11, 5), (14, 2), (20, 7), (20, 5), (16, 3),
  (2, 1), (4, 0), (4, 0), (4, 0), (0, 4), (0, 8), (1, 7), (1, 5),
  (16, 2), (5, 6), (7, 1), (7, 2), (1, 6), (3, 9), (6, 1), (6, 2),
  (5, 5)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1326 : ∀ i : Fin 25,
    certificate (1326 + i.val) (rows1326.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1351 : Array (ℕ × ℕ) := #[
  (5, 1), (41, 6), (1, 9), (12, 4), (9, 5), (3, 5), (3, 1), (0, 4),
  (0, 8), (5, 8), (2, 9), (2, 9), (5, 1), (6, 2), (6, 4), (9, 9),
  (4, 5), (4, 1), (2, 7), (3, 5), (9, 7), (23, 7), (2, 3), (6, 5),
  (7, 1)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1351 : ∀ i : Fin 25,
    certificate (1351 + i.val) (rows1351.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1376 : Array (ℕ × ℕ) := #[
  (5, 1), (5, 2), (0, 4), (0, 8), (8, 5), (9, 1), (9, 2), (3, 3),
  (3, 6), (3, 3), (4, 6), (4, 3), (4, 6), (1, 1), (1, 2), (1, 4),
  (36, 8), (35, 6), (16, 4), (24, 2), (1, 3), (2, 6), (0, 4), (0, 8),
  (2, 3)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1376 : ∀ i : Fin 25,
    certificate (1376 + i.val) (rows1376.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1401 : Array (ℕ × ℕ) := #[
  (21, 2), (21, 4), (1, 0), (15, 1), (15, 2), (14, 5), (10, 1), (10, 2),
  (7, 4), (30, 5), (22, 9), (20, 2), (5, 0), (4, 1), (4, 2), (4, 4),
  (3, 9), (0, 4), (0, 8), (11, 8), (11, 7), (4, 7), (18, 6), (10, 6),
  (7, 5)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1401 : ∀ i : Fin 25,
    certificate (1401 + i.val) (rows1401.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1426 : Array (ℕ × ℕ) := #[
  (6, 0), (6, 0), (3, 9), (8, 8), (39, 2), (19, 4), (19, 8), (11, 0),
  (21, 1), (4, 3), (4, 6), (31, 3), (0, 4), (0, 8), (1, 7), (1, 5),
  (11, 1), (12, 2), (5, 1), (5, 2), (1, 6), (15, 6), (15, 3), (16, 6),
  (16, 3)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1426 : ∀ i : Fin 25,
    certificate (1426 + i.val) (rows1426.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1451 : Array (ℕ × ℕ) := #[
  (4, 9), (2, 4), (1, 9), (3, 7), (3, 5), (3, 1), (13, 9), (0, 4),
  (0, 8), (6, 2), (9, 6), (9, 3), (12, 1), (3, 5), (3, 1), (3, 2),
  (3, 4), (27, 0), (6, 6), (6, 3), (2, 8), (16, 6), (17, 3), (4, 5),
  (5, 1)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1451 : ∀ i : Fin 25,
    certificate (1451 + i.val) (rows1451.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1476 : Array (ℕ × ℕ) := #[
  (5, 2), (5, 4), (0, 4), (0, 8), (6, 5), (3, 0), (3, 0), (4, 0),
  (4, 0), (4, 0), (3, 1), (3, 2), (6, 4), (1, 1), (1, 2), (1, 4),
  (23, 5), (4, 4), (4, 8), (5, 7), (1, 3), (16, 4), (0, 4), (0, 8),
  (17, 5)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1476 : ∀ i : Fin 25,
    certificate (1476 + i.val) (rows1476.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1501 : Array (ℕ × ℕ) := #[
  (22, 7), (35, 5), (1, 0), (2, 0), (2, 0), (2, 0), (21, 9), (6, 8),
  (6, 7), (7, 5), (3, 2), (3, 4), (3, 8), (8, 8), (8, 7), (2, 5),
  (3, 1), (0, 4), (0, 8), (3, 8), (3, 7), (23, 4), (26, 1), (10, 8),
  (2, 4)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1501 : ∀ i : Fin 25,
    certificate (1501 + i.val) (rows1501.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1526 : Array (ℕ × ℕ) := #[
  (2, 8), (2, 7), (36, 9), (22, 8), (9, 9), (25, 8), (21, 7), (11, 5),
  (8, 0), (24, 0), (7, 3), (3, 3), (0, 4), (0, 8), (1, 7), (1, 5),
  (2, 1), (2, 2), (2, 4), (2, 8), (1, 6), (39, 3), (18, 6), (9, 9),
  (9, 9)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1526 : ∀ i : Fin 25,
    certificate (1526 + i.val) (rows1526.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1551 : Array (ℕ × ℕ) := #[
  (16, 3), (16, 6), (1, 9), (4, 4), (4, 8), (10, 5), (7, 7), (0, 4),
  (0, 8), (5, 2), (6, 4), (9, 0), (30, 0), (12, 5), (8, 5), (3, 6),
  (9, 2), (9, 4), (9, 8), (17, 6), (17, 3), (16, 7), (9, 1), (9, 2),
  (6, 9)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1551 : ∀ i : Fin 25,
    certificate (1551 + i.val) (rows1551.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1576 : Array (ℕ × ℕ) := #[
  (6, 9), (7, 9), (0, 4), (0, 8), (6, 8), (9, 1), (23, 9), (23, 9),
  (2, 8), (3, 7), (3, 5), (9, 6), (11, 1), (1, 1), (1, 2), (1, 4),
  (7, 4), (30, 3), (14, 7), (14, 5), (1, 3), (5, 5), (0, 4), (0, 8),
  (28, 5)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1576 : ∀ i : Fin 25,
    certificate (1576 + i.val) (rows1576.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1601 : Array (ℕ × ℕ) := #[
  (24, 7), (22, 8), (1, 0), (11, 0), (7, 6), (7, 3), (18, 3), (31, 1),
  (32, 2), (32, 4), (2, 0), (2, 0), (11, 1), (24, 0), (6, 9), (6, 9),
  (9, 6), (0, 4), (0, 8), (19, 7), (7, 7), (7, 5), (2, 6), (4, 5),
  (9, 0)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1601 : ∀ i : Fin 25,
    certificate (1601 + i.val) (rows1601.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1626 : Array (ℕ × ℕ) := #[
  (9, 0), (40, 6), (22, 5), (33, 0), (25, 7), (3, 1), (7, 5), (7, 1),
  (8, 2), (8, 4), (14, 4), (10, 3), (0, 4), (0, 8), (1, 7), (1, 5),
  (3, 5), (9, 2), (9, 4), (5, 0), (1, 6), (2, 3), (2, 6), (2, 3),
  (2, 6)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1626 : ∀ i : Fin 25,
    certificate (1626 + i.val) (rows1626.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1651 : Array (ℕ × ℕ) := #[
  (20, 1), (4, 2), (1, 9), (10, 8), (3, 1), (22, 5), (22, 1), (0, 4),
  (0, 8), (15, 4), (15, 8), (25, 4), (8, 9), (5, 7), (3, 5), (10, 1),
  (11, 2), (11, 4), (14, 8), (15, 7), (15, 5), (7, 7), (7, 5), (7, 1),
  (7, 2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1651 : ∀ i : Fin 25,
    certificate (1651 + i.val) (rows1651.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1676 : Array (ℕ × ℕ) := #[
  (18, 2), (23, 2), (0, 4), (0, 8), (23, 7), (18, 2), (11, 9), (4, 3),
  (8, 7), (8, 5), (3, 9), (16, 3), (16, 6), (1, 1), (1, 2), (1, 4),
  (15, 0), (11, 9), (3, 1), (32, 3), (1, 3), (10, 5), (0, 4), (0, 8),
  (19, 9)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1676 : ∀ i : Fin 25,
    certificate (1676 + i.val) (rows1676.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1701 : Array (ℕ × ℕ) := #[
  (15, 6), (2, 5), (1, 0), (12, 5), (17, 2), (4, 4), (36, 3), (2, 2),
  (6, 1), (8, 4), (4, 3), (9, 7), (9, 5), (7, 7), (14, 6), (18, 2),
  (18, 4), (0, 4), (0, 8), (17, 4), (2, 1), (3, 2), (3, 4), (14, 9),
  (12, 5)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1701 : ∀ i : Fin 25,
    certificate (1701 + i.val) (rows1701.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1726 : Array (ℕ × ℕ) := #[
  (12, 1), (9, 3), (7, 2), (7, 4), (7, 8), (8, 7), (5, 0), (5, 0),
  (25, 1), (25, 2), (12, 8), (13, 7), (0, 4), (0, 8), (1, 7), (1, 5),
  (28, 8), (8, 5), (22, 2), (22, 4), (1, 6), (21, 8), (6, 5), (8, 3),
  (8, 6)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1726 : ∀ i : Fin 25,
    certificate (1726 + i.val) (rows1726.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1751 : Array (ℕ × ℕ) := #[
  (16, 5), (16, 1), (1, 9), (2, 9), (2, 9), (2, 9), (15, 9), (0, 4),
  (0, 8), (7, 1), (26, 0), (26, 0), (50, 0), (12, 1), (13, 2), (2, 4),
  (34, 6), (24, 3), (31, 8), (7, 5), (16, 0), (27, 4), (28, 8), (28, 7),
  (2, 5)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1751 : ∀ i : Fin 25,
    certificate (1751 + i.val) (rows1751.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1776 : Array (ℕ × ℕ) := #[
  (2, 1), (2, 2), (0, 4), (0, 8), (15, 3), (7, 0), (5, 7), (5, 5),
  (8, 0), (8, 0), (10, 8), (14, 9), (14, 9), (1, 1), (1, 2), (1, 4),
  (2, 8), (2, 7), (2, 5), (2, 1), (1, 3), (12, 2), (0, 4), (0, 8),
  (11, 9)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1776 : ∀ i : Fin 25,
    certificate (1776 + i.val) (rows1776.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1801 : Array (ℕ × ℕ) := #[
  (11, 9), (6, 9), (1, 0), (24, 8), (13, 5), (13, 1), (12, 3), (11, 7),
  (11, 5), (6, 3), (6, 6), (6, 3), (5, 7), (5, 5), (5, 1), (5, 2),
  (11, 1), (0, 4), (0, 8), (12, 8), (12, 7), (5, 5), (6, 1), (6, 2),
  (6, 4)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1801 : ∀ i : Fin 25,
    certificate (1801 + i.val) (rows1801.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1826 : Array (ℕ × ℕ) := #[
  (3, 0), (10, 9), (8, 1), (13, 5), (26, 3), (4, 2), (3, 5), (20, 8),
  (2, 1), (11, 5), (11, 1), (8, 0), (0, 4), (0, 8), (1, 7), (1, 5),
  (4, 2), (4, 4), (12, 0), (21, 0), (1, 6), (33, 1), (15, 1), (4, 5),
  (4, 1)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1826 : ∀ i : Fin 25,
    certificate (1826 + i.val) (rows1826.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1851 : Array (ℕ × ℕ) := #[
  (4, 2), (6, 0), (1, 9), (3, 3), (4, 6), (4, 3), (8, 4), (0, 4),
  (0, 8), (13, 8), (2, 9), (2, 9), (3, 9), (3, 9), (3, 9), (4, 9),
  (4, 9), (4, 9), (2, 7), (7, 9), (8, 9), (8, 9), (2, 3), (24, 0),
  (14, 3)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1851 : ∀ i : Fin 25,
    certificate (1851 + i.val) (rows1851.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1876 : Array (ℕ × ℕ) := #[
  (36, 8), (18, 7), (0, 4), (0, 8), (15, 8), (4, 6), (4, 3), (31, 6),
  (31, 3), (14, 2), (32, 3), (4, 7), (5, 5), (1, 1), (1, 2), (1, 4),
  (6, 8), (6, 7), (6, 5), (8, 9), (1, 3), (2, 6), (0, 4), (0, 8),
  (2, 3)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1876 : ∀ i : Fin 25,
    certificate (1876 + i.val) (rows1876.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1901 : Array (ℕ × ℕ) := #[
  (3, 6), (3, 3), (1, 0), (13, 2), (9, 8), (11, 5), (11, 1), (3, 4),
  (3, 8), (3, 7), (4, 5), (5, 1), (5, 2), (5, 4), (5, 8), (5, 7),
  (6, 5), (0, 4), (0, 8), (7, 4), (7, 8), (7, 7), (20, 8), (12, 0),
  (3, 2)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1901 : ∀ i : Fin 25,
    certificate (1901 + i.val) (rows1901.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1926 : Array (ℕ × ℕ) := #[
  (3, 4), (5, 0), (19, 7), (11, 9), (18, 9), (13, 1), (25, 9), (10, 7),
  (8, 1), (8, 2), (50, 7), (4, 8), (0, 4), (0, 8), (1, 7), (1, 5),
  (7, 6), (26, 8), (10, 1), (12, 4), (1, 6), (5, 6), (15, 4), (11, 7),
  (11, 5)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1926 : ∀ i : Fin 25,
    certificate (1926 + i.val) (rows1926.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1951 : Array (ℕ × ℕ) := #[
  (11, 1), (2, 4), (1, 9), (9, 8), (15, 7), (6, 3), (6, 6), (0, 4),
  (0, 8), (7, 3), (7, 6), (39, 3), (15, 8), (15, 7), (21, 1), (6, 8),
  (6, 7), (15, 3), (4, 3), (5, 6), (2, 8), (6, 6), (6, 3), (6, 6),
  (6, 3)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1951 : ∀ i : Fin 25,
    certificate (1951 + i.val) (rows1951.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows1976 : Array (ℕ × ℕ) := #[
  (11, 0), (3, 6), (0, 4), (0, 8), (32, 4), (32, 8), (24, 3), (12, 2),
  (12, 4), (7, 5), (9, 7), (13, 5), (11, 9), (1, 1), (1, 2), (1, 4),
  (3, 0), (18, 5), (6, 9), (14, 0), (1, 3), (23, 2), (0, 4), (0, 8),
  (8, 1)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check1976 : ∀ i : Fin 25,
    certificate (1976 + i.val) (rows1976.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows2001 : Array (ℕ × ℕ) := #[
  (8, 2), (4, 1), (1, 0), (2, 0), (2, 0), (2, 0), (13, 6), (16, 1),
  (9, 8), (8, 6), (31, 9), (17, 9), (12, 0), (10, 2), (20, 8), (2, 5),
  (8, 5), (0, 4), (0, 8), (9, 4), (10, 8), (10, 7), (10, 5), (10, 1),
  (2, 4)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check2001 : ∀ i : Fin 25,
    certificate (2001 + i.val) (rows2001.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

private def rows2026 : Array (ℕ × ℕ) := #[
  (2, 8), (2, 7), (3, 5), (7, 0), (41, 0), (42, 0), (24, 6), (25, 3),
  (15, 6), (15, 3), (18, 5), (19, 1), (0, 4), (0, 8), (1, 7), (1, 5),
  (2, 1), (2, 2), (2, 4), (2, 8), (1, 6), (4, 1), (12, 1)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem check2026 : ∀ i : Fin 23,
    certificate (2026 + i.val) (rows2026.getD i.val (0, 0)) := by
  unfold certificate
  decide +kernel

theorem bounded : OMA.R_oeis_a324309_R1_H1_R1_H2_R1.H1 := by
  intro n hn hcap
  rcases Nat.lt_or_ge n 226 with h | h
  · exact window 201 25 n rows201 (by omega) h check201
  rcases Nat.lt_or_ge n 251 with h | h
  · exact window 226 25 n rows226 (by omega) h check226
  rcases Nat.lt_or_ge n 276 with h | h
  · exact window 251 25 n rows251 (by omega) h check251
  rcases Nat.lt_or_ge n 301 with h | h
  · exact window 276 25 n rows276 (by omega) h check276
  rcases Nat.lt_or_ge n 326 with h | h
  · exact window 301 25 n rows301 (by omega) h check301
  rcases Nat.lt_or_ge n 351 with h | h
  · exact window 326 25 n rows326 (by omega) h check326
  rcases Nat.lt_or_ge n 376 with h | h
  · exact window 351 25 n rows351 (by omega) h check351
  rcases Nat.lt_or_ge n 401 with h | h
  · exact window 376 25 n rows376 (by omega) h check376
  rcases Nat.lt_or_ge n 426 with h | h
  · exact window 401 25 n rows401 (by omega) h check401
  rcases Nat.lt_or_ge n 451 with h | h
  · exact window 426 25 n rows426 (by omega) h check426
  rcases Nat.lt_or_ge n 476 with h | h
  · exact window 451 25 n rows451 (by omega) h check451
  rcases Nat.lt_or_ge n 501 with h | h
  · exact window 476 25 n rows476 (by omega) h check476
  rcases Nat.lt_or_ge n 526 with h | h
  · exact window 501 25 n rows501 (by omega) h check501
  rcases Nat.lt_or_ge n 551 with h | h
  · exact window 526 25 n rows526 (by omega) h check526
  rcases Nat.lt_or_ge n 576 with h | h
  · exact window 551 25 n rows551 (by omega) h check551
  rcases Nat.lt_or_ge n 601 with h | h
  · exact window 576 25 n rows576 (by omega) h check576
  rcases Nat.lt_or_ge n 626 with h | h
  · exact window 601 25 n rows601 (by omega) h check601
  rcases Nat.lt_or_ge n 651 with h | h
  · exact window 626 25 n rows626 (by omega) h check626
  rcases Nat.lt_or_ge n 676 with h | h
  · exact window 651 25 n rows651 (by omega) h check651
  rcases Nat.lt_or_ge n 701 with h | h
  · exact window 676 25 n rows676 (by omega) h check676
  rcases Nat.lt_or_ge n 726 with h | h
  · exact window 701 25 n rows701 (by omega) h check701
  rcases Nat.lt_or_ge n 751 with h | h
  · exact window 726 25 n rows726 (by omega) h check726
  rcases Nat.lt_or_ge n 776 with h | h
  · exact window 751 25 n rows751 (by omega) h check751
  rcases Nat.lt_or_ge n 801 with h | h
  · exact window 776 25 n rows776 (by omega) h check776
  rcases Nat.lt_or_ge n 826 with h | h
  · exact window 801 25 n rows801 (by omega) h check801
  rcases Nat.lt_or_ge n 851 with h | h
  · exact window 826 25 n rows826 (by omega) h check826
  rcases Nat.lt_or_ge n 876 with h | h
  · exact window 851 25 n rows851 (by omega) h check851
  rcases Nat.lt_or_ge n 901 with h | h
  · exact window 876 25 n rows876 (by omega) h check876
  rcases Nat.lt_or_ge n 926 with h | h
  · exact window 901 25 n rows901 (by omega) h check901
  rcases Nat.lt_or_ge n 951 with h | h
  · exact window 926 25 n rows926 (by omega) h check926
  rcases Nat.lt_or_ge n 976 with h | h
  · exact window 951 25 n rows951 (by omega) h check951
  rcases Nat.lt_or_ge n 1001 with h | h
  · exact window 976 25 n rows976 (by omega) h check976
  rcases Nat.lt_or_ge n 1026 with h | h
  · exact window 1001 25 n rows1001 (by omega) h check1001
  rcases Nat.lt_or_ge n 1051 with h | h
  · exact window 1026 25 n rows1026 (by omega) h check1026
  rcases Nat.lt_or_ge n 1076 with h | h
  · exact window 1051 25 n rows1051 (by omega) h check1051
  rcases Nat.lt_or_ge n 1101 with h | h
  · exact window 1076 25 n rows1076 (by omega) h check1076
  rcases Nat.lt_or_ge n 1126 with h | h
  · exact window 1101 25 n rows1101 (by omega) h check1101
  rcases Nat.lt_or_ge n 1151 with h | h
  · exact window 1126 25 n rows1126 (by omega) h check1126
  rcases Nat.lt_or_ge n 1176 with h | h
  · exact window 1151 25 n rows1151 (by omega) h check1151
  rcases Nat.lt_or_ge n 1201 with h | h
  · exact window 1176 25 n rows1176 (by omega) h check1176
  rcases Nat.lt_or_ge n 1226 with h | h
  · exact window 1201 25 n rows1201 (by omega) h check1201
  rcases Nat.lt_or_ge n 1251 with h | h
  · exact window 1226 25 n rows1226 (by omega) h check1226
  rcases Nat.lt_or_ge n 1276 with h | h
  · exact window 1251 25 n rows1251 (by omega) h check1251
  rcases Nat.lt_or_ge n 1301 with h | h
  · exact window 1276 25 n rows1276 (by omega) h check1276
  rcases Nat.lt_or_ge n 1326 with h | h
  · exact window 1301 25 n rows1301 (by omega) h check1301
  rcases Nat.lt_or_ge n 1351 with h | h
  · exact window 1326 25 n rows1326 (by omega) h check1326
  rcases Nat.lt_or_ge n 1376 with h | h
  · exact window 1351 25 n rows1351 (by omega) h check1351
  rcases Nat.lt_or_ge n 1401 with h | h
  · exact window 1376 25 n rows1376 (by omega) h check1376
  rcases Nat.lt_or_ge n 1426 with h | h
  · exact window 1401 25 n rows1401 (by omega) h check1401
  rcases Nat.lt_or_ge n 1451 with h | h
  · exact window 1426 25 n rows1426 (by omega) h check1426
  rcases Nat.lt_or_ge n 1476 with h | h
  · exact window 1451 25 n rows1451 (by omega) h check1451
  rcases Nat.lt_or_ge n 1501 with h | h
  · exact window 1476 25 n rows1476 (by omega) h check1476
  rcases Nat.lt_or_ge n 1526 with h | h
  · exact window 1501 25 n rows1501 (by omega) h check1501
  rcases Nat.lt_or_ge n 1551 with h | h
  · exact window 1526 25 n rows1526 (by omega) h check1526
  rcases Nat.lt_or_ge n 1576 with h | h
  · exact window 1551 25 n rows1551 (by omega) h check1551
  rcases Nat.lt_or_ge n 1601 with h | h
  · exact window 1576 25 n rows1576 (by omega) h check1576
  rcases Nat.lt_or_ge n 1626 with h | h
  · exact window 1601 25 n rows1601 (by omega) h check1601
  rcases Nat.lt_or_ge n 1651 with h | h
  · exact window 1626 25 n rows1626 (by omega) h check1626
  rcases Nat.lt_or_ge n 1676 with h | h
  · exact window 1651 25 n rows1651 (by omega) h check1651
  rcases Nat.lt_or_ge n 1701 with h | h
  · exact window 1676 25 n rows1676 (by omega) h check1676
  rcases Nat.lt_or_ge n 1726 with h | h
  · exact window 1701 25 n rows1701 (by omega) h check1701
  rcases Nat.lt_or_ge n 1751 with h | h
  · exact window 1726 25 n rows1726 (by omega) h check1726
  rcases Nat.lt_or_ge n 1776 with h | h
  · exact window 1751 25 n rows1751 (by omega) h check1751
  rcases Nat.lt_or_ge n 1801 with h | h
  · exact window 1776 25 n rows1776 (by omega) h check1776
  rcases Nat.lt_or_ge n 1826 with h | h
  · exact window 1801 25 n rows1801 (by omega) h check1801
  rcases Nat.lt_or_ge n 1851 with h | h
  · exact window 1826 25 n rows1826 (by omega) h check1826
  rcases Nat.lt_or_ge n 1876 with h | h
  · exact window 1851 25 n rows1851 (by omega) h check1851
  rcases Nat.lt_or_ge n 1901 with h | h
  · exact window 1876 25 n rows1876 (by omega) h check1876
  rcases Nat.lt_or_ge n 1926 with h | h
  · exact window 1901 25 n rows1901 (by omega) h check1901
  rcases Nat.lt_or_ge n 1951 with h | h
  · exact window 1926 25 n rows1926 (by omega) h check1926
  rcases Nat.lt_or_ge n 1976 with h | h
  · exact window 1951 25 n rows1951 (by omega) h check1951
  rcases Nat.lt_or_ge n 2001 with h | h
  · exact window 1976 25 n rows1976 (by omega) h check1976
  rcases Nat.lt_or_ge n 2026 with h | h
  · exact window 2001 25 n rows2001 (by omega) h check2001
  exact window 2026 23 n rows2026 (by omega) (by omega) check2026

end A324309RepeatedDigits

theorem OMA.solution : OMA.R_oeis_a324309_R1_H1_R1_H2_R1.H1 := A324309RepeatedDigits.bounded
