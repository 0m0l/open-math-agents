import OMAReductions.R_oeis_a355521_R1_H2_R1

/-!
Verify every prime in (271, 600] is representable as 2*p+q with p, q, (2*p^2+q^2)/3 prime.
-/
namespace OMA.P_oeis_a355521_R1_H2_R1_H1
private def noDivFrom (n d : ℕ) : Bool := if d * d > n then true else if d < 2 then false else if n % d == 0 then false else if h : d < n then noDivFrom n (d + 1) else true
termination_by n - d
decreasing_by omega
private lemma noDivFrom_sound (n d : ℕ) (hd : 2 ≤ d) (h : noDivFrom n d = true) (k : ℕ) (hlo : d ≤ k) (hsq : k * k ≤ n) : ¬ k ∣ n := by
  unfold noDivFrom at h; split at h
  · nlinarith
  · rw [if_neg (by omega : ¬ d < 2)] at h; split at h
    · contradiction
    · rename_i hmod; split at h
      · by_cases hk : k = d
        · subst hk; intro hdvd; apply hmod; simp [Nat.mod_eq_zero_of_dvd hdvd]
        · exact noDivFrom_sound n (d + 1) (by omega) h k (by omega) hsq
      · nlinarith
termination_by n - d
decreasing_by omega
private def isPrimeBool (n : ℕ) : Bool := if n < 2 then false else noDivFrom n 2
private lemma isPrimeBool_sound (n : ℕ) (h : isPrimeBool n = true) : n.Prime := by
  unfold isPrimeBool at h; split at h
  · contradiction
  · rename_i hge; by_contra hnp
    have hmin_ge : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
    have hmin_sq : n.minFac * n.minFac ≤ n := by simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
    exact noDivFrom_sound n 2 (le_refl 2) h n.minFac hmin_ge hmin_sq (Nat.minFac_dvd n)
private lemma noDivFrom_complete (n d : ℕ) (hd : 2 ≤ d) (h : ∀ k : ℕ, d ≤ k → k < n → ¬ k ∣ n) : noDivFrom n d = true := by
  unfold noDivFrom; split
  · rfl
  · rw [if_neg (by omega : ¬ d < 2)]; split
    · rename_i hmod; exact absurd (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)) (h d (le_refl d) (by nlinarith))
    · split
      · exact noDivFrom_complete n (d + 1) (by omega) (fun k hk hkn => h k (by omega) hkn)
      · rfl
termination_by n - d
decreasing_by omega
private lemma isPrimeBool_complete (n : ℕ) (hp : n.Prime) : isPrimeBool n = true := by
  unfold isPrimeBool; have h2 : 2 ≤ n := hp.two_le; simp only [show ¬ n < 2 by omega, ite_false]
  exact noDivFrom_complete n 2 (le_refl 2) (fun k hk hkn hdvd => by rcases hp.eq_one_or_self_of_dvd k hdvd with rfl | rfl <;> omega)
private def witList : List (ℕ × ℕ × ℕ × ℕ) := [(277, 103, 71, 8753), (281, 2, 277, 25579), (283, 13, 257, 22129), (293, 5, 283, 26713), (307, 7, 293, 28649), (311, 59, 193, 14737), (313, 103, 107, 10889), (317, 47, 223, 18049), (331, 7, 317, 33529), (337, 13, 311, 32353), (347, 59, 229, 19801), (349, 139, 71, 14561), (353, 23, 307, 31769), (359, 101, 157, 15017), (367, 67, 233, 21089), (373, 103, 167, 16369), (379, 73, 233, 21649), (383, 53, 277, 27449), (389, 41, 307, 32537), (397, 19, 359, 43201), (401, 59, 283, 29017), (409, 13, 383, 49009), (419, 41, 337, 38977), (421, 157, 107, 20249), (431, 101, 229, 24281), (433, 61, 311, 34721), (439, 61, 317, 35977), (443, 23, 397, 52889), (449, 89, 271, 29761), (457, 7, 443, 65449), (461, 227, 7, 34369), (463, 73, 317, 37049), (467, 179, 109, 25321), (479, 11, 457, 69697), (487, 43, 401, 54833), (491, 17, 457, 69809), (499, 19, 461, 71081), (503, 2, 499, 83003), (509, 23, 463, 71809), (521, 71, 379, 51241), (523, 37, 449, 68113), (541, 37, 467, 73609), (547, 43, 461, 72073), (557, 17, 523, 91369), (563, 167, 229, 36073), (569, 11, 547, 99817), (571, 127, 317, 44249), (577, 163, 251, 38713), (587, 173, 241, 39313), (593, 11, 571, 108761), (599, 71, 457, 72977)]
private def checkAll (lo : ℕ) : ℕ → Bool | 0 => true | k + 1 => let n := lo + k; (!isPrimeBool n || witList.any (fun t => t.1 == n && decide (n = 2 * t.2.1 + t.2.2.1 ∧ 2 * t.2.1 ^ 2 + t.2.2.1 ^ 2 = 3 * t.2.2.2) && isPrimeBool t.2.1 && isPrimeBool t.2.2.1 && isPrimeBool t.2.2.2)) && checkAll lo k
private lemma hc : checkAll 272 329 = true := by decide +kernel
private lemma checkAll_spec (lo k n : ℕ) (h : checkAll lo k = true) (hlo : lo ≤ n) (hhi : n < lo + k) : (!isPrimeBool n || witList.any (fun t => t.1 == n && decide (n = 2 * t.2.1 + t.2.2.1 ∧ 2 * t.2.1 ^ 2 + t.2.2.1 ^ 2 = 3 * t.2.2.2) && isPrimeBool t.2.1 && isPrimeBool t.2.2.1 && isPrimeBool t.2.2.2)) = true := by
  induction k with | zero => omega | succ m ih =>
    simp only [checkAll, Bool.and_eq_true] at h
    by_cases heq : n = lo + m
    · subst heq; exact h.1
    · exact ih h.2 (by omega)
end OMA.P_oeis_a355521_R1_H2_R1_H1
open OMA.P_oeis_a355521_R1_H2_R1_H1
open OMA.R_oeis_a355521_R1_H2_R1
open OMA.S_oeis_a355521
theorem OMA.solution : OMA.R_oeis_a355521_R1_H2_R1.H1 := by
  intro n hlo hhi hnp
  have hs := checkAll_spec 272 329 n hc (by omega) (by omega)
  have hb : isPrimeBool n = true := isPrimeBool_complete n hnp
  simp only [hb, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
  obtain ⟨⟨n', p, q, r⟩, _hmem, ⟨⟨⟨⟨hn, heq1, heq2⟩, hp⟩, hq⟩, hr⟩⟩ := hs
  subst hn
  exact ⟨p, q, r, isPrimeBool_sound p hp, isPrimeBool_sound q hq, isPrimeBool_sound r hr, heq1, heq2⟩
