import OMAReductions.R_oeis_a260928_R1
import Mathlib

namespace OMA.A260928H1

/-- `true` iff some `d ≤ e < d + f` with `e < n` divides `n` (trial division with fuel `f`). -/
def hasDiv : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, n, d => (decide (d < n) && n % d == 0) || hasDiv f n (d + 1)

lemma hasDiv_spec (f n d : ℕ) (h : hasDiv f n d = true) : ∃ e, d ≤ e ∧ e < n ∧ n % e = 0 := by
  induction f generalizing d with
  | zero => simp [hasDiv] at h
  | succ f ih =>
    simp only [hasDiv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨h1, h2⟩ | h
    · exact ⟨d, le_rfl, h1, h2⟩
    · obtain ⟨e, he1, he2, he3⟩ := ih (d + 1) h
      exact ⟨e, by omega, he2, he3⟩

lemma not_prime_of_hasDiv {f n : ℕ} (h : hasDiv f n 2 = true) : ¬ n.Prime := by
  obtain ⟨e, he2, hen, hdiv⟩ := hasDiv_spec f n 2 h
  intro hp
  rcases hp.eq_one_or_self_of_dvd e (Nat.dvd_of_mod_eq_zero hdiv) with h | h <;> omega

/-- A witness `(k, s)` for `p`: `0 < k`, `2 k < p`, and `k' = s^2 - k < p` with `k k' ≡ 1 (mod p)`. -/
def witOK (p k s : ℕ) : Bool :=
  decide (0 < k) && decide (2 * k < p) && decide (k < s * s) && decide (s * s - k < p) &&
    k * (s * s - k) % p == 1

/-- Walk `n, n+1, ...` (fuel `f`) along a sorted witness table: listed numbers need a valid witness,
the others need a proper divisor. -/
def scan : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool
  | 0, _, _ => true
  | f + 1, n, [] => hasDiv 40 n 2 && scan f (n + 1) []
  | f + 1, n, (p, k, s) :: l =>
      if n = p then witOK p k s && scan f (n + 1) l
      else hasDiv 40 n 2 && scan f (n + 1) ((p, k, s) :: l)

lemma scan_spec (f n : ℕ) (l : List (ℕ × ℕ × ℕ)) (h : scan f n l = true) (q : ℕ) (hnq : n ≤ q)
    (hq : q < n + f) (hp : q.Prime) : ∃ k s, witOK q k s = true := by
  induction f generalizing n l with
  | zero => omega
  | succ f ih =>
    match l with
    | [] =>
      simp only [scan, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hnq with rfl | hlt
      · exact absurd hp (not_prime_of_hasDiv h.1)
      · exact ih (n + 1) [] h.2 (by omega) (by omega)
    | (p, k, s) :: l =>
      simp only [scan] at h
      split_ifs at h with hnp
      · simp only [Bool.and_eq_true] at h
        rcases Nat.eq_or_lt_of_le hnq with rfl | hlt
        · exact ⟨k, s, hnp ▸ h.1⟩
        · exact ih (n + 1) l h.2 (by omega) (by omega)
      · simp only [Bool.and_eq_true] at h
        rcases Nat.eq_or_lt_of_le hnq with rfl | hlt
        · exact absurd hp (not_prime_of_hasDiv h.1)
        · exact ih (n + 1) _ h.2 (by omega) (by omega)

/-- A witness `(k, s)` for every prime `80 < p ≤ 1000`, in increasing order of `p`. -/
def table : List (ℕ × ℕ × ℕ) := [
  (83, 21, 5), (89, 12, 8), (97, 11, 8), (101, 7, 6), (103, 18, 9), (107, 19, 9), (109, 41, 7), (113, 6, 5),
  (127, 4, 6), (131, 45, 12), (137, 11, 6), (139, 11, 7), (149, 15, 5), (151, 65, 12), (157, 21, 6), (163, 35, 7),
  (167, 43, 12), (173, 37, 14), (179, 6, 6), (181, 32, 7), (191, 54, 10), (193, 29, 7), (197, 27, 10), (199, 23, 7),
  (211, 88, 10), (223, 8, 6), (227, 15, 11), (229, 69, 15), (233, 14, 8), (239, 4, 8), (241, 14, 13), (251, 38, 16),
  (257, 43, 7), (263, 76, 11), (269, 12, 13), (271, 48, 12), (277, 49, 14), (281, 58, 11), (283, 2, 12), (293, 7, 7),
  (307, 14, 6), (311, 22, 11), (313, 35, 14), (317, 152, 15), (331, 13, 8), (337, 69, 14), (347, 58, 8), (349, 75, 14),
  (353, 118, 11), (359, 9, 7), (367, 15, 8), (373, 23, 13), (379, 5, 9), (383, 96, 10), (389, 39, 7), (397, 184, 15),
  (401, 86, 10), (409, 91, 10), (419, 198, 17), (421, 143, 14), (431, 109, 14), (433, 40, 17), (439, 62, 18), (443, 37, 7),
  (449, 75, 9), (457, 30, 17), (461, 207, 16), (463, 69, 18), (467, 36, 7), (479, 78, 11), (487, 25, 8), (491, 112, 13),
  (499, 27, 8), (503, 109, 13), (509, 34, 7), (521, 57, 11), (523, 139, 19), (541, 243, 19), (547, 118, 13), (557, 18, 7),
  (563, 6, 10), (569, 30, 7), (571, 70, 15), (577, 265, 20), (587, 28, 7), (593, 22, 7), (599, 25, 7), (601, 182, 18),
  (607, 135, 12), (613, 119, 17), (617, 181, 16), (619, 145, 16), (631, 137, 17), (641, 74, 10), (643, 262, 17), (647, 72, 9),
  (653, 173, 21), (659, 4, 13), (661, 119, 13), (673, 20, 11), (677, 17, 16), (683, 53, 13), (691, 136, 18), (701, 159, 16),
  (709, 10, 9), (719, 114, 14), (727, 258, 17), (733, 158, 21), (739, 199, 15), (743, 152, 14), (751, 23, 11), (757, 234, 17),
  (761, 114, 19), (769, 11, 9), (773, 98, 13), (787, 92, 13), (797, 7, 11), (809, 349, 20), (811, 146, 14), (821, 56, 10),
  (823, 95, 11), (827, 18, 8), (829, 79, 10), (839, 202, 16), (853, 109, 17), (857, 118, 16), (859, 194, 15), (863, 197, 17),
  (877, 83, 20), (881, 246, 20), (883, 68, 9), (887, 54, 13), (907, 246, 27), (911, 141, 15), (919, 217, 17), (929, 202, 15),
  (937, 14, 9), (941, 108, 13), (947, 113, 17), (953, 350, 24), (967, 129, 12), (971, 103, 13), (977, 6, 13), (983, 187, 24),
  (991, 208, 17), (997, 41, 24)]

/-- The walk over `81 ≤ n ≤ 1000` succeeds (kernel computation). -/
lemma scan_table : scan 920 81 table = true := by decide +kernel

end OMA.A260928H1

open OMA.A260928H1 in
theorem OMA.solution : OMA.R_oeis_a260928_R1.H1 := by
  intro p hp h80 h1000
  obtain ⟨k, s, hw⟩ := scan_spec 920 81 table scan_table p (by omega) (by omega) hp
  simp only [witOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
  obtain ⟨⟨⟨⟨hk0, hk2⟩, hks⟩, hkp⟩, hmod⟩ := hw
  refine ⟨k, hk0, hk2, ?_⟩
  rw [OMA.R_oeis_a260928_R1.inv_val hkp hmod]
  exact ⟨s, by omega⟩
