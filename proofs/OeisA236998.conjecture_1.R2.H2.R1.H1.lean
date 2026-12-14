import OMAReductions.R_OeisA236998_conjecture_1_R2_H2_R1

-- Credit: @lastguru-net

/-! For every prime `p` from 11 to 997, the table gives the smaller summand of
`c * p` for `c = 1, 2, 5`. Unused entries are zero. The kernel checks the witnesses,
using Euler's product formula to compute the totients from their prime factors. -/

namespace OMA.P_OeisA236998_conjecture_1_R2_H2_R1_H1

private def phi (n : ℕ) : ℕ :=
  (n / ∏ q ∈ n.primeFactors, q) * ∏ q ∈ n.primeFactors, (q - 1)

private def Certified (p c x : ℕ) : Prop :=
  let y := c * p - x
  0 < x ∧ x < y ∧ x + y = c * p ∧ IsSquare (phi x * phi y) ∧
    (∀ q ∈ x.primeFactors, q ≤ p) ∧ (∀ q ∈ y.primeFactors, q ≤ p)

private instance (p c x : ℕ) : Decidable (Certified p c x) := by
  unfold Certified
  infer_instance

private def HasSplit (p c : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = c * p ∧ IsSquare (x.totient * y.totient) ∧
    ∀ q ∈ (x * y).primeFactors, q ≤ p

private theorem certified_split {p c x : ℕ} (h : Certified p c x) : HasSplit p c := by
  obtain ⟨hx, hxy, heq, hsq, hfx, hfy⟩ := h
  refine ⟨x, c * p - x, hx, hxy, heq, ?_, ?_⟩
  · rwa [Nat.totient_eq_div_primeFactors_mul x,
      Nat.totient_eq_div_primeFactors_mul (c * p - x)]
  · rw [Nat.primeFactors_mul hx.ne' (Nat.ne_of_gt (hx.trans hxy))]
    intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · exact hfx q hq
    · exact hfy q hq

private def CertifiedBlock (start : ℕ) (rows : Array (ℕ × ℕ × ℕ)) : Prop :=
  ∀ i : Fin rows.size,
    let p := start + i.val
    let entry := rows[i]
    p.Prime → Certified p 1 entry.1 ∧
      (p ≠ 19 → Certified p 2 entry.2.1) ∧ (p ≠ 11 → Certified p 5 entry.2.2)

private instance (start : ℕ) (rows : Array (ℕ × ℕ × ℕ)) :
    Decidable (CertifiedBlock start rows) := by
  unfold CertifiedBlock
  infer_instance

private theorem split_in_block {start : ℕ} {rows : Array (ℕ × ℕ × ℕ)}
    (h : CertifiedBlock start rows) {p c : ℕ} (hlo : start ≤ p)
    (hhi : p < start + rows.size) (hp : p.Prime) (hc : c = 1 ∨ c = 2 ∨ c = 5)
    (h19 : (c, p) ≠ (2, 19)) (h11 : (c, p) ≠ (5, 11)) : HasSplit p c := by
  let i : Fin rows.size := ⟨p - start, by omega⟩
  have heq : start + i.val = p := Nat.add_sub_of_le hlo
  have hi := h i
  dsimp only at hi
  rw [heq] at hi
  obtain ⟨h1, h2, h5⟩ := hi hp
  rcases hc with rfl | rfl | rfl
  · exact certified_split h1
  · exact certified_split (h2 (fun he => h19 (by simp [he])))
  · exact certified_split (h5 (fun he => h11 (by simp [he])))

private def block11 : Array (ℕ × ℕ × ℕ) := #[
  (1, 6, 0), (0, 0, 0), (1, 6, 2), (0, 0, 0), (0, 0, 0), (0, 0, 0), (5, 2, 7),
  (0, 0, 0), (2, 0, 4), (0, 0, 0), (0, 0, 0), (0, 0, 0), (3, 7, 1), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (12, 1, 17), (0, 0, 0), (4, 2, 3),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (5, 6, 3), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (1, 8, 1), (0, 0, 0), (16, 1, 7), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (10, 3, 19), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (5, 4, 18), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (2, 10, 7),
  (0, 0, 0)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block11_ok : CertifiedBlock 11 block11 := by decide +kernel

private def block61 : Array (ℕ × ℕ × ℕ) := #[
  (1, 8, 1), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (3, 8, 15),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (3, 17, 13), (0, 0, 0), (10, 10, 1), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (5, 6, 20), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (3, 20, 41), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (16, 8, 1), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (6, 2, 17), (0, 0, 0), (0, 0, 0), (0, 0, 0), (6, 7, 1), (0, 0, 0),
  (2, 2, 2), (0, 0, 0), (0, 0, 0), (0, 0, 0), (16, 10, 80), (0, 0, 0), (1, 48, 1),
  (0, 0, 0)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block61_ok : CertifiedBlock 61 block61 := by decide +kernel

private def block111 : Array (ℕ × ℕ × ℕ) := #[
  (0, 0, 0), (0, 0, 0), (5, 4, 15), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (1, 7, 5), (0, 0, 0), (0, 0, 0), (0, 0, 0), (5, 6, 7),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 1, 5), (0, 0, 0),
  (4, 3, 9), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (3, 2, 15), (0, 0, 0), (3, 10, 15), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (13, 10, 9), (0, 0, 0), (0, 0, 0),
  (0, 0, 0)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block111_ok : CertifiedBlock 111 block111 := by decide +kernel

private def block161 : Array (ℕ × ℕ × ℕ) := #[
  (0, 0, 0), (0, 0, 0), (15, 3, 39), (0, 0, 0), (0, 0, 0), (0, 0, 0), (4, 7, 10),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (27, 6, 11), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (16, 7, 19), (0, 0, 0), (13, 21, 9),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (41, 2, 19), (0, 0, 0), (1, 35, 5), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (5, 19, 4), (0, 0, 0), (2, 34, 10), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block161_ok : CertifiedBlock 161 block161 := by decide +kernel

private def block211 : Array (ℕ × ℕ × ℕ) := #[
  (85, 22, 26), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (13, 2, 27), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (8, 10, 1), (0, 0, 0), (10, 2, 74), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (9, 10, 7), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (21, 10, 70), (0, 0, 0), (1, 27, 37), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 16, 7), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (17, 1, 24), (0, 0, 0), (0, 0, 0),
  (0, 0, 0)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block211_ok : CertifiedBlock 211 block211 := by decide +kernel

private def block261 : Array (ℕ × ℕ × ℕ) := #[
  (0, 0, 0), (0, 0, 0), (20, 12, 54), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (9, 34, 13), (0, 0, 0), (15, 2, 4), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (18, 4, 13), (0, 0, 0), (0, 0, 0), (0, 0, 0), (6, 42, 11),
  (0, 0, 0), (10, 16, 57), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 7, 5), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (4, 6, 20), (0, 0, 0), (0, 0, 0),
  (0, 0, 0)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block261_ok : CertifiedBlock 261 block261 := by decide +kernel

private def block311 : Array (ℕ × ℕ × ℕ) := #[
  (9, 16, 19), (0, 0, 0), (7, 20, 13), (0, 0, 0), (0, 0, 0), (0, 0, 0), (2, 5, 35),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (65, 10, 5),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (13, 34, 21), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (14, 102, 58), (0, 0, 0), (34, 14, 17), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (27, 3, 23), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (19, 15, 45),
  (0, 0, 0)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block311_ok : CertifiedBlock 311 block311 := by decide +kernel

private def block361 : Array (ℕ × ℕ × ℕ) := #[
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (7, 4, 25),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (117, 6, 136), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (4, 30, 4), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (26, 3, 24), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (24, 10, 54), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (7, 6, 9), (0, 0, 0), (0, 0, 0), (0, 0, 0), (13, 34, 16), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (8, 2, 40),
  (0, 0, 0)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block361_ok : CertifiedBlock 361 block361 := by decide +kernel

private def block411 : Array (ℕ × ℕ × ℕ) := #[
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (14, 135, 48), (0, 0, 0), (11, 17, 57), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (27, 37, 48),
  (0, 0, 0), (1, 26, 5), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (1, 5, 5), (0, 0, 0), (0, 0, 0), (0, 0, 0), (5, 66, 15), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (5, 14, 85), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 4, 5), (0, 0, 0), (0, 0, 0),
  (0, 0, 0)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block411_ok : CertifiedBlock 411 block411 := by decide +kernel

private def block461 : Array (ℕ × ℕ × ℕ) := #[
  (5, 4, 43), (0, 0, 0), (4, 16, 20), (0, 0, 0), (0, 0, 0), (0, 0, 0), (33, 16, 135),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (20, 9, 20), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (89, 2, 3), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (2, 10, 10), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (10, 36, 92), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (3, 31, 14), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (5, 8, 140),
  (0, 0, 0)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block461_ok : CertifiedBlock 461 block461 := by decide +kernel

private def block511 : Array (ℕ × ℕ × ℕ) := #[
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (8, 13, 7), (0, 0, 0), (10, 38, 140), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (1, 54, 3), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (1, 6, 5), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (17, 4, 133), (0, 0, 0), (0, 0, 0),
  (0, 0, 0)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block511_ok : CertifiedBlock 511 block511 := by decide +kernel

private def block561 : Array (ℕ × ℕ × ℕ) := #[
  (0, 0, 0), (0, 0, 0), (17, 16, 7), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (2, 18, 10), (0, 0, 0), (1, 8, 50), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (10, 13, 78), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (3, 4, 13), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (14, 2, 70), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (15, 16, 25), (0, 0, 0), (16, 20, 77), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (15, 2, 4), (0, 0, 0), (0, 0, 0),
  (0, 0, 0)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block561_ok : CertifiedBlock 561 block561 := by decide +kernel

private def block611 : Array (ℕ × ℕ × ℕ) := #[
  (0, 0, 0), (0, 0, 0), (18, 10, 218), (0, 0, 0), (0, 0, 0), (0, 0, 0), (13, 19, 1),
  (0, 0, 0), (18, 14, 7), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 14, 3),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (1, 35, 60), (0, 0, 0), (51, 1, 56), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (17, 2, 11), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (1, 7, 1), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (44, 38, 63),
  (0, 0, 0)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block611_ok : CertifiedBlock 611 block611 := by decide +kernel

private def block661 : Array (ℕ × ℕ × ℕ) := #[
  (7, 26, 7), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (7, 192, 35), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (14, 3, 11), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (26, 1, 13), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (7, 17, 35), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (35, 37, 61), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (6, 1, 9),
  (0, 0, 0)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block661_ok : CertifiedBlock 661 block661 := by decide +kernel

private def block711 : Array (ℕ × ℕ × ℕ) := #[
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (16, 88, 31), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (13, 14, 65), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (3, 10, 56), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (60, 35, 75), (0, 0, 0), (0, 0, 0), (0, 0, 0), (3, 72, 70), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (74, 2, 32), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (27, 34, 2), (0, 0, 0), (0, 0, 0),
  (0, 0, 0)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block711_ok : CertifiedBlock 711 block711 := by decide +kernel

private def block761 : Array (ℕ × ℕ × ℕ) := #[
  (61, 2, 55), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (1, 13, 5), (0, 0, 0), (0, 0, 0), (0, 0, 0), (5, 4, 27), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (16, 14, 31), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (28, 42, 3), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 3, 5),
  (0, 0, 0)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block761_ok : CertifiedBlock 761 block761 := by decide +kernel

private def block811 : Array (ℕ × ℕ × ℕ) := #[
  (35, 6, 2), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (5, 7, 1), (0, 0, 0), (44, 16, 3), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (2, 24, 4), (0, 0, 0), (50, 8, 22), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (7, 31, 35), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (13, 29, 78), (0, 0, 0), (0, 0, 0), (0, 0, 0), (32, 13, 185), (0, 0, 0), (34, 1, 23),
  (0, 0, 0)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block811_ok : CertifiedBlock 811 block811 := by decide +kernel

private def block861 : Array (ℕ × ℕ × ℕ) := #[
  (0, 0, 0), (0, 0, 0), (69, 21, 64), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (41, 2, 2), (0, 0, 0), (0, 0, 0), (0, 0, 0), (8, 7, 5),
  (0, 0, 0), (10, 37, 21), (0, 0, 0), (0, 0, 0), (0, 0, 0), (4, 57, 2), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (5, 70, 10), (0, 0, 0), (0, 0, 0),
  (0, 0, 0)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block861_ok : CertifiedBlock 861 block861 := by decide +kernel

private def block911 : Array (ℕ × ℕ × ℕ) := #[
  (29, 2, 96), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (13, 2, 17), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (19, 34, 70), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (19, 2, 11), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (45, 10, 8), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (64, 3, 63), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (78, 15, 15), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block911_ok : CertifiedBlock 911 block911 := by decide +kernel

private def block961 : Array (ℕ × ℕ × ℕ) := #[
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (18, 15, 66),
  (0, 0, 0), (0, 0, 0), (0, 0, 0), (2, 18, 10), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (5, 56, 37), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (5, 3, 1), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (0, 0, 0), (26, 12, 195), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0),
  (0, 0, 0), (12, 3, 75)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem block961_ok : CertifiedBlock 961 block961 := by decide +kernel

end OMA.P_OeisA236998_conjecture_1_R2_H2_R1_H1

open OMA.P_OeisA236998_conjecture_1_R2_H2_R1_H1 in
theorem OMA.solution : OMA.R_OeisA236998_conjecture_1_R2_H2_R1.H1 := by
  intro p c hp hlo hhi hc h19 h11
  by_cases hb : p < 61
  · exact split_in_block block11_ok (by omega) hb hp hc h19 h11
  by_cases hb : p < 111
  · exact split_in_block block61_ok (by omega) hb hp hc h19 h11
  by_cases hb : p < 161
  · exact split_in_block block111_ok (by omega) hb hp hc h19 h11
  by_cases hb : p < 211
  · exact split_in_block block161_ok (by omega) hb hp hc h19 h11
  by_cases hb : p < 261
  · exact split_in_block block211_ok (by omega) hb hp hc h19 h11
  by_cases hb : p < 311
  · exact split_in_block block261_ok (by omega) hb hp hc h19 h11
  by_cases hb : p < 361
  · exact split_in_block block311_ok (by omega) hb hp hc h19 h11
  by_cases hb : p < 411
  · exact split_in_block block361_ok (by omega) hb hp hc h19 h11
  by_cases hb : p < 461
  · exact split_in_block block411_ok (by omega) hb hp hc h19 h11
  by_cases hb : p < 511
  · exact split_in_block block461_ok (by omega) hb hp hc h19 h11
  by_cases hb : p < 561
  · exact split_in_block block511_ok (by omega) hb hp hc h19 h11
  by_cases hb : p < 611
  · exact split_in_block block561_ok (by omega) hb hp hc h19 h11
  by_cases hb : p < 661
  · exact split_in_block block611_ok (by omega) hb hp hc h19 h11
  by_cases hb : p < 711
  · exact split_in_block block661_ok (by omega) hb hp hc h19 h11
  by_cases hb : p < 761
  · exact split_in_block block711_ok (by omega) hb hp hc h19 h11
  by_cases hb : p < 811
  · exact split_in_block block761_ok (by omega) hb hp hc h19 h11
  by_cases hb : p < 861
  · exact split_in_block block811_ok (by omega) hb hp hc h19 h11
  by_cases hb : p < 911
  · exact split_in_block block861_ok (by omega) hb hp hc h19 h11
  by_cases hb : p < 961
  · exact split_in_block block911_ok (by omega) hb hp hc h19 h11
  exact split_in_block block961_ok (by omega) (by change p < 998; omega) hp hc h19 h11
