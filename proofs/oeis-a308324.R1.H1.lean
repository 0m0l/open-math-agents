import OMAReductions.R_oeis_a308324_R1

/-! Below 2185 both prime bases are below 48 and both exponents are below 8. -/

private theorem bounds {p k : ℕ} (hp : 3 ≤ p) (hk : 1 < k)
    (h : p ^ k - p ≤ 2184) : p < 48 ∧ k < 8 := by
  have hsq : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
  have hsmall : p ^ 2 ≤ 2184 + p := by omega
  have hb : p < 48 := by
    by_contra! hn
    nlinarith [Nat.zero_le ((p - 48) * (p - 48)), Nat.mul_le_mul_left p hn]
  refine ⟨hb, ?_⟩
  by_contra! hn
  have hh := (Nat.pow_le_pow_left hp 8).trans (Nat.pow_le_pow_right (by omega : 0 < p) hn)
  norm_num at hh
  omega

private def row (p q k l : ℕ) : Bool :=
  !(decide p.Prime && decide q.Prime && p % 2 == 1 && q % 2 == 1 && decide (q < p) &&
    decide (1 < k) && decide (1 < l) && p ^ k - p == q ^ l - q && decide (p ^ k - p ≤ 2184)) ||
    (p == 13 && q == 3 && k == 3 && l == 7)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem table : (List.range 48).all (fun p => (List.range 48).all
    (fun q => (List.range 8).all (fun k => (List.range 8).all (row p q k)))) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a308324_R1.H1 := by
  intro p q k l hp hq op oq hqp hk hl he hmax
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hop := Nat.odd_iff.mp op
  have hoq := Nat.odd_iff.mp oq
  obtain ⟨pb,kb⟩ := bounds (by omega : 3 ≤ p) hk hmax
  obtain ⟨qb,lb⟩ := bounds (by omega : 3 ≤ q) hl (he ▸ hmax)
  have ht := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp table p (List.mem_range.mpr pb)) q (List.mem_range.mpr qb))
      k (List.mem_range.mpr kb)) l (List.mem_range.mpr lb)
  have hmaxq : q ^ l - q ≤ 2184 := he ▸ hmax
  simpa [row, hp, hq, hop, hoq, hqp, hk, hl, he, hmaxq, Bool.and_assoc, and_assoc] using ht
