import OMAReductions.R_oeis_a386885_R1_H1_R1

-- The descent certificates are checked against the exact upstream residue list.
-- Credit: @ilpoli

namespace A386885Descent

open OMA.S_oeis_a386885

private def advance (p : ℤ × ℤ) : Option (ℤ × ℤ) :=
  if p.1 % 2 = 0 then
    some (if p.2 % 2 = 0 then (-(p.1 / 2), -(p.2 / 2))
      else (3 * p.1, 3 * p.2 + 1))
  else none

private def trace (r : ℤ) : ℕ → Option (ℤ × ℤ)
  | 0 => some (8192, r)
  | k + 1 => (trace r k).bind advance

private theorem advance_sound {p z : ℤ × ℤ} (h : advance p = some z) (q : ℤ) :
    step (p.1 * q + p.2) = z.1 * q + z.2 := by
  obtain ⟨a, b⟩ := p
  simp only [advance] at h
  split at h
  next ha =>
    have he : a = 2 * (a / 2) := by omega
    have hl : a * q + b = 2 * (a / 2 * q) + b := by nth_rw 1 [he]; ring
    have hm : (a * q + b) % 2 = b % 2 := by rw [hl]; omega
    by_cases hb : b % 2 = 0
    · have hpair : (-(a / 2), -(b / 2)) = z := by simpa [hb] using h
      rw [← hpair, step, hm, if_pos hb, hl]
      have hd : (2 * (a / 2 * q) + b) / 2 = a / 2 * q + b / 2 := by omega
      rw [hd]
      ring
    · have hpair : (3 * a, 3 * b + 1) = z := by simpa [hb] using h
      rw [← hpair, step, hm, if_neg hb]
      ring
  next => simp at h

private theorem trace_sound (r q : ℤ) (k : ℕ) {z : ℤ × ℤ} (h : trace r k = some z) :
    (step^[k]) (8192 * q + r) = z.1 * q + z.2 := by
  induction k generalizing z with
  | zero =>
    have hp : (8192, r) = z := by simpa [trace] using h
    rw [← hp]
    rfl
  | succ k ih =>
    cases hp : trace r k with
    | none => simp [trace, hp] at h
    | some p =>
      have hs : advance p = some z := by simpa [trace, hp] using h
      rw [Function.iterate_succ_apply', ih hp]
      exact advance_sound hs q

private def passes (r : ℤ) (k : ℕ) : Bool :=
  match trace r k with
  | none => false
  | some (a,b) => decide (a.natAbs ≤ 8192 ∧ b.natAbs < r.natAbs ∧
      (b-a).natAbs < (8192-r).natAbs)

private theorem bound_plus {a b d : ℤ} (t : ℕ) (hd : 0 ≤ d)
    (ha : a.natAbs ≤ 8192) (hb : b.natAbs < d.natAbs) :
    (a * (t : ℤ) + b).natAbs < (8192 * (t : ℤ) + d).natAbs := by
  have hsum : (8192 * (t : ℤ) + d).natAbs = 8192 * t + d.natAbs := by
    have hp : 0 ≤ 8192 * (t : ℤ) + d := by omega
    have he := Int.natAbs_of_nonneg hp
    have hd' := Int.natAbs_of_nonneg hd
    omega
  calc
    (a * (t : ℤ) + b).natAbs ≤ (a * (t : ℤ)).natAbs + b.natAbs := Int.natAbs_add_le _ _
    _ = a.natAbs * t + b.natAbs := by simp [Int.natAbs_mul]
    _ < (8192 * (t : ℤ) + d).natAbs := by
      rw [hsum]
      have hm := Nat.mul_le_mul_right t ha
      omega

private theorem strict_descent {r q : ℤ} (hr : 0 ≤ r) (hr' : r ≤ 8192)
    {k : ℕ} (h : passes r k = true) :
    ((step^[k]) (8192 * q + r)).natAbs < (8192 * q + r).natAbs := by
  cases ht : trace r k with
  | none => simp [passes, ht] at h
  | some z =>
    obtain ⟨a, b⟩ := z
    have hc : a.natAbs ≤ 8192 ∧ b.natAbs < r.natAbs ∧
        (b-a).natAbs < (8192-r).natAbs := by simpa [passes, ht] using h
    rw [trace_sound r q k ht]
    by_cases hq : 0 ≤ q
    · rw [← Int.natAbs_of_nonneg hq]
      exact bound_plus q.natAbs hr hc.1 hc.2.1
    · have hqn : 0 ≤ -1-q := by omega
      let t := (-1-q).natAbs
      have htq : q = -1 - (t : ℤ) := by
        have he := Int.natAbs_of_nonneg hqn
        dsimp [t]
        omega
      rw [htq, show a * (-1 - (t : ℤ)) + b = (-a) * (t : ℤ) + (b-a) by ring,
        show 8192 * (-1 - (t : ℤ)) + r = -(8192 * (t : ℤ) + (8192-r)) by ring,
        Int.natAbs_neg]
      exact bound_plus t (by omega) (by simpa using hc.1) hc.2.2

private def listed : List ℤ :=
  ([3, 35, 67, 99, 131, 195, 227, 259, 291, 323, 355, 387, 451, 515, 547, 579, 611, 643, 707, 739, 771, 835, 867, 899, 995, 1027, 1059, 1091, 1123, 1155, 1219, 1283, 1347, 1379, 1411, 1539, 1603, 1635, 1667, 1763, 1795, 1859, 1891, 1923, 2019, 2051, 2083, 2115, 2147, 2179, 2243, 2307, 2339, 2371, 2403, 2435, 2467, 2531, 2563, 2595, 2627, 2659, 2691, 2755, 2787, 2819, 2883, 2915, 2947, 3075, 3107, 3139, 3171, 3203, 3235, 3267, 3299, 3331, 3395, 3427, 3459, 3491, 3523, 3587, 3651, 3683, 3715, 3811, 3843, 3907, 3939, 3971, 4003, 4067, 4099, 4131, 4163, 4195, 4227, 4291, 4323, 4355, 4419, 4451, 4483, 4547, 4611, 4643, 4675, 4707, 4739, 4835, 4867, 4931, 4963, 4995, 5059, 5123, 5155, 5187, 5219, 5251, 5315, 5379, 5411, 5443, 5475, 5507, 5539, 5635, 5699, 5731, 5763, 5827, 5859, 5891, 5955, 5987, 6019, 6115, 6147, 6179, 6211, 6243, 6275, 6339, 6371, 6403, 6435, 6467, 6499, 6531, 6595, 6659, 6723, 6755, 6787, 6851, 6883, 6915, 6947, 6979, 7011, 7043, 7171, 7203, 7235, 7267, 7299, 7363, 7427, 7491, 7523, 7555, 7587, 7683, 7715, 7747, 7779, 7811, 7907, 7939, 8003, 8035, 8067] : List ℤ)

private def hasCertificate (r : ℤ) : Bool := (List.range 22).any (passes r)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem all_listed_checked : listed.all hasCertificate = true := by decide +kernel

theorem solve : OMA.R_oeis_a386885_R1_H1_R1.H1 := by
  intro x _ hm
  let r := x % 8192
  let q := x / 8192
  have hmem : r ∈ listed := hm
  have hchecked : hasCertificate r = true := List.all_eq_true.mp all_listed_checked r hmem
  obtain ⟨k, _, hk⟩ := List.any_eq_true.mp hchecked
  have hr : 0 ≤ r := Int.emod_nonneg x (by decide)
  have hr' : r ≤ 8192 := (Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 8192)).le
  have hx : 8192 * q + r = x := by dsimp [q, r]; omega
  refine ⟨k, ?_⟩
  simpa only [hx] using strict_descent hr hr' (q := q) hk

end A386885Descent

theorem OMA.solution : OMA.R_oeis_a386885_R1_H1_R1.H1 := A386885Descent.solve
