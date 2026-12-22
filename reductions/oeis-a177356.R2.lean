import OMAStatements.S_oeis_a177356

namespace OMA.R_oeis_a177356_R2

open OMA.S_oeis_a177356

/-- Binary starts that still need to be handled by induction on the offset. -/
def H1 : Prop :=
  ∀ n z : ℕ, 0 < n → n % 2 = 0 → n % 8 ≠ 2 → z < n → z % 2 = 1 →
    (∀ y < n, y % 2 = 0 → rumorSeq 2 n y 4 ≠ rumorSeq 2 n z 4) →
    ∃ m : ℕ, rumorSeq 2 n z m = 0

/-- Higher bases, away from a multiple of the base, with no valid predecessor. -/
def H2 : Prop :=
  ∀ b n z : ℕ, 3 ≤ b → b ≤ n → ¬ b ∣ n + 1 → 0 < z → z < n →
    (∀ y < n - 1, (b * y) % n ≠ z) → ∃ m : ℕ, rumorSeq b n z m = 0

theorem restart (b n z j k : ℕ) :
    rumorSeq b (n + j) (rumorSeq b n z j) k = rumorSeq b n z (j + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change (b * rumorSeq b (n + j) (rumorSeq b n z j) k) % (k + 1 + (n + j)) =
        (b * rumorSeq b n z (j + k)) % (j + k + 1 + n)
      rw [ih, show k + 1 + (n + j) = j + k + 1 + n by omega]

private theorem zero_stays (b n k : ℕ) : rumorSeq b n 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rumorSeq, ih]

private theorem hit_from_tail {b n z j : ℕ}
    (h : ∃ k : ℕ, rumorSeq b (n + j) (rumorSeq b n z j) k = 0) :
    ∃ m : ℕ, rumorSeq b n z m = 0 := by
  obtain ⟨k, hk⟩ := h
  exact ⟨j + k, (restart b n z j k).symm.trans hk⟩

private theorem tail_hits {b n z : ℕ} (j : ℕ) (h : ∃ m : ℕ, rumorSeq b n z m = 0) :
    ∃ k : ℕ, rumorSeq b (n + j) (rumorSeq b n z j) k = 0 := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  rw [restart, Nat.add_comm j m, ← restart, hm, zero_stays]

private theorem hit_of_merge {b n z y j : ℕ}
    (h : rumorSeq b n z j = rumorSeq b n y j) (hy : ∃ m : ℕ, rumorSeq b n y m = 0) :
    ∃ m : ℕ, rumorSeq b n z m = 0 := by
  apply hit_from_tail (j := j)
  rw [h]
  exact tail_hits j hy

private theorem at_base_modulus {b n z : ℕ} (h : n < b) :
    ∃ m : ℕ, rumorSeq b n z m = 0 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show b - n ≠ 0 by omega)
  refine ⟨k + 1, ?_⟩
  change (b * rumorSeq b n z k) % (k + 1 + n) = 0
  rw [show k + 1 + n = b by omega, Nat.mul_mod_right]

private theorem prior_start {b n z y : ℕ} (hn : 0 < n) (hy : y < n - 1)
    (heq : (b * y) % n = z)
    (ih : ∀ k < n, ∀ x < k, ∃ m : ℕ, rumorSeq b k x m = 0) :
    ∃ m : ℕ, rumorSeq b n z m = 0 := by
  have h := tail_hits 1 (ih (n - 1) (by omega) y hy)
  have hm : n - 1 + 1 = n := by omega
  rw [show rumorSeq b (n - 1) y 1 = z by
    change (b * y) % (1 + (n - 1)) = z
    rwa [Nat.add_comm 1, hm], hm] at h
  exact h

private theorem aligned_offset {b n z : ℕ} (hb : 2 ≤ b) (hn : b ≤ n) (hz : z < n)
    (hex : b ≠ 2 ∨ n ≠ 3) (ha : b ∣ n + 1)
    (ih : ∀ k < n, ∀ x < k, ∃ m : ℕ, rumorSeq b k x m = 0) :
    ∃ m : ℕ, rumorSeq b n z m = 0 := by
  obtain ⟨d, hd⟩ := ha
  have hd2 : 2 ≤ d := by
    by_contra hh
    have hc : d = 0 ∨ d = 1 := by omega
    rcases hc with rfl | rfl
    · simp at hd
    · simp at hd; omega
  have hperiod : d ≤ n - b := by
    by_cases hh : 3 ≤ d
    · have hm := Nat.mul_le_mul_right (d - 1) hb
      have hsplit : b * d = b * (d - 1) + b := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
      omega
    · have he : d = 2 := by omega
      subst d
      rw [Nat.mul_two] at hd
      omega
  have hlast : (b * (n - 1)) % n = n - b := by
    have hm : b * (n - 1) = (n - b) + n * (b - 1) := by
      have hmul : b ≤ n * b := by
        simpa using Nat.mul_le_mul_right b (show 1 ≤ n by omega)
      have hmul' : n ≤ n * b := by
        simpa using Nat.mul_le_mul_left n (show 1 ≤ b by omega)
      rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one, Nat.mul_one, Nat.mul_comm b n]
      generalize n * b = p at hmul hmul' ⊢
      omega
    rw [hm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have ordinary (x : ℕ) (hx : x < n) (hne : x ≠ n - b) :
      ∃ m : ℕ, rumorSeq b n x m = 0 := by
    -- The factor d of n + 1 inverts multiplication by b modulo n.
    let y := (d * x) % n
    have hy : y < n := Nat.mod_lt _ (by omega)
    have heq : (b * y) % n = x := by
      dsimp only [y]
      rw [Nat.mul_mod_mod, ← Nat.mul_assoc, ← hd, Nat.add_mul, Nat.one_mul,
        Nat.add_mod, Nat.mul_mod_right]
      simpa using Nat.mod_eq_of_lt hx
    have hy' : y < n - 1 := by
      by_contra hh
      have he : y = n - 1 := by omega
      exact hne (heq.symm.trans (he ▸ hlast))
    exact prior_start (by omega) hy' heq ih
  by_cases he : z = n - b
  -- The sole excluded predecessor is n - 1. At the next step, reduce
  -- the exceptional starting value modulo d to join an ordinary orbit.
  · let x := z % d
    have hx : x < d := Nat.mod_lt _ (by omega)
    apply hit_of_merge (j := 1) (y := x)
    · change (b * z) % (1 + n) = (b * (z % d)) % (1 + n)
      rw [Nat.add_comm 1 n, hd, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
    · exact ordinary x (by omega) (by omega)
  · exact ordinary z hz he

private theorem binary_even_start {n z : ℕ} (hn : 2 ≤ n) (hz : z < n) (he : z % 2 = 0)
    (ih : ∀ k < n, ∀ x < k, ∃ m : ℕ, rumorSeq 2 k x m = 0) :
    ∃ m : ℕ, rumorSeq 2 n z m = 0 := by
  refine prior_start (y := z / 2) (by omega) (by omega) ?_ ih
  rw [show 2 * (z / 2) = z by omega, Nat.mod_eq_of_lt hz]

private theorem two_step_even_preimage (h r : ℕ) (hh : 1 ≤ h) (hr : r < 4 * h + 2)
    (hne : r ≠ 4 * h - 1) :
    ∃ s < 8 * h + 2, s % 2 = 0 ∧ rumorSeq 2 (8 * h + 2) s 2 = 2 * r := by
  -- At the intermediate modulus 8h + 3, even starts yield residues
  -- congruent to 0 or 1 modulo 4. Either r or r + (4h + 2) works.
  have realize (y : ℕ) (hy : y = r ∨ y = r + (4 * h + 2))
      (hgood : (y % 4 = 0 ∧ y ≤ 8 * h) ∨ (y % 4 = 1 ∧ y ≤ 8 * h - 3)) :
      ∃ s < 8 * h + 2, s % 2 = 0 ∧ rumorSeq 2 (8 * h + 2) s 2 = 2 * r := by
    have hout : (2 * y) % (8 * h + 4) = 2 * r := by
      rcases hy with hr' | hr'
      · rw [hr', Nat.mod_eq_of_lt (by omega)]
      · rw [hr', show 2 * (r + (4 * h + 2)) = 2 * r + (8 * h + 4) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have finish (s : ℕ) (hs : s < 8 * h + 2) (he : s % 2 = 0)
        (hm : (2 * s) % (8 * h + 3) = y) :
        ∃ s < 8 * h + 2, s % 2 = 0 ∧ rumorSeq 2 (8 * h + 2) s 2 = 2 * r := by
      refine ⟨s, hs, he, ?_⟩
      change (2 * ((2 * s) % (1 + (8 * h + 2)))) % (2 + (8 * h + 2)) = 2 * r
      rwa [show 1 + (8 * h + 2) = 8 * h + 3 by omega,
        show 2 + (8 * h + 2) = 8 * h + 4 by omega, hm]
    rcases hgood with ⟨hmod, hylt⟩ | ⟨hmod, hylt⟩
    · refine finish (2 * (y / 4)) (by omega) (by omega) ?_
      rw [show 2 * (2 * (y / 4)) = y by omega, Nat.mod_eq_of_lt (by omega)]
    · refine finish (2 * ((y + (8 * h + 3)) / 4)) (by omega) (by omega) ?_
      rw [show 2 * (2 * ((y + (8 * h + 3)) / 4)) = y + (8 * h + 3) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hcases : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · exact realize r (Or.inl rfl) (Or.inl ⟨h0, by omega⟩)
  · exact realize r (Or.inl rfl) (Or.inr ⟨h1, by omega⟩)
  · exact realize (r + (4 * h + 2)) (Or.inr rfl) (Or.inl ⟨by omega, by omega⟩)
  · exact realize (r + (4 * h + 2)) (Or.inr rfl) (Or.inr ⟨by omega, by omega⟩)

private theorem binary_eight_plus_two (h z : ℕ) (hh : 3 ≤ h)
    (ih : ∀ k < 8 * h + 2, ∀ x < k, ∃ m : ℕ, rumorSeq 2 k x m = 0) :
    ∃ m : ℕ, rumorSeq 2 (8 * h + 2) z m = 0 := by
  let r := rumorSeq 2 (8 * h + 2) z 1 % (4 * h + 2)
  have hr : r < 4 * h + 2 := Nat.mod_lt _ (by omega)
  have hstep : rumorSeq 2 (8 * h + 2) z 2 = 2 * r := by
    change (2 * rumorSeq 2 (8 * h + 2) z 1) % (2 + (8 * h + 2)) = 2 * r
    rw [show 2 + (8 * h + 2) = 2 * (4 * h + 2) by omega, Nat.mul_mod_mul_left]
  by_cases hne : r = 4 * h - 1
  -- The exceptional image 8h - 2 at step two merges at step four with
  -- the already covered image 2(h - 3) from step two.
  · obtain ⟨s, hs, he, hstep'⟩ := two_step_even_preimage h (h - 3) (by omega)
      (by omega) (by omega)
    have hmerge : rumorSeq 2 (8 * h + 2) z 4 = rumorSeq 2 (8 * h + 2) s 4 := by
      change (2 * ((2 * rumorSeq 2 (8 * h + 2) z 2) % (3 + (8 * h + 2)))) %
          (4 + (8 * h + 2)) =
        (2 * ((2 * rumorSeq 2 (8 * h + 2) s 2) % (3 + (8 * h + 2)))) %
          (4 + (8 * h + 2))
      rw [hstep, hstep', hne,
        show 2 * (2 * (4 * h - 1)) = (8 * h - 9) + (3 + (8 * h + 2)) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (show 8 * h - 9 < 3 + (8 * h + 2) by omega),
        Nat.mod_eq_of_lt (show 2 * (2 * (h - 3)) < 3 + (8 * h + 2) by omega),
        show 2 * (8 * h - 9) = 2 * (2 * (2 * (h - 3))) + (4 + (8 * h + 2)) by omega,
        Nat.add_mod_right]
    exact hit_of_merge hmerge (binary_even_start (by omega) hs he ih)
  · obtain ⟨s, hs, he, hstep'⟩ := two_step_even_preimage h r (by omega) hr hne
    exact hit_of_merge (hstep.trans hstep'.symm) (binary_even_start (by omega) hs he ih)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem small_binary (n z : ℕ) (hz : z < n)
    (hn : n = 2 ∨ n = 3 ∨ n = 10 ∨ n = 18) :
    ∃ m : ℕ, rumorSeq 2 n z m = 0 := by
  rcases hn with rfl | rfl | rfl | rfl
  · interval_cases z <;> exact ⟨2, by decide⟩
  · interval_cases z <;> exact ⟨5, by decide⟩
  · interval_cases z <;> exact ⟨382, by decide⟩
  · interval_cases z <;> exact ⟨374, by decide⟩

private theorem binary_normalized (hyp : H1) (n z : ℕ) (hz : z < n) :
    ∃ m : ℕ, rumorSeq 2 n z m = 0 := by
  induction n using Nat.strong_induction_on generalizing z with
  | h n ih =>
      by_cases hsmall : n = 2 ∨ n = 3 ∨ n = 10 ∨ n = 18
      · exact small_binary n z hz hsmall
      by_cases hn : n < 2
      · exact at_base_modulus hn
      by_cases halign : 2 ∣ n + 1
      · exact aligned_offset (by omega) (by omega) hz (Or.inr (by omega)) halign ih
      by_cases hclass : n % 8 = 2
      · obtain ⟨h, rfl⟩ : ∃ h, n = 8 * h + 2 := ⟨n / 8, by omega⟩
        exact binary_eight_plus_two h z (by omega) ih
      by_cases he : z % 2 = 0
      · exact binary_even_start (by omega) hz he ih
      by_cases hp : ∃ y < n, y % 2 = 0 ∧ rumorSeq 2 n y 4 = rumorSeq 2 n z 4
      · obtain ⟨y, hy, heven, hmerge⟩ := hp
        exact hit_of_merge hmerge.symm (binary_even_start (by omega) hy heven ih)
      · exact hyp n z (by omega) (by omega) hclass hz (by omega)
          (fun y hy heven hmerge => hp ⟨y, hy, heven, hmerge⟩)

private theorem higher_normalized (hyp : H2) {b : ℕ} (hb : 3 ≤ b)
    (n z : ℕ) (hz : z < n) : ∃ m : ℕ, rumorSeq b n z m = 0 := by
  induction n using Nat.strong_induction_on generalizing z with
  | h n ih =>
      by_cases hn : n < b
      · exact at_base_modulus hn
      by_cases hz0 : z = 0
      · exact ⟨0, hz0⟩
      by_cases ha : b ∣ n + 1
      · exact aligned_offset (by omega) (by omega) hz (Or.inl (by omega)) ha ih
      by_cases hp : ∃ y < n - 1, (b * y) % n = z
      · obtain ⟨y, hy, heq⟩ := hp
        exact prior_start (by omega) hy heq ih
      · exact hyp b n z hb (by omega) ha (by omega) hz (fun y hy heq => hp ⟨y, hy, heq⟩)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a177356.main := by
  intro h1 h2 b n z hb hn
  have hnorm : rumorSeq b n z 1 < n + 1 := by
    change (b * z) % (1 + n) < n + 1
    rw [Nat.add_comm 1]
    exact Nat.mod_lt _ (by omega)
  apply hit_from_tail (j := 1)
  by_cases he : b = 2
  · subst b
    exact binary_normalized h1 _ _ hnorm
  · exact higher_normalized h2 (by omega) _ _ hnorm

end OMA.R_oeis_a177356_R2
