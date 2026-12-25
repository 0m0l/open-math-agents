import OMAReductions.R_oeis_a356741_R1_H2_R1

/-!
Verify A356741 conjecture for all odd primes 1000 < q ≤ 1300.
-/

namespace OMA.P_oeis_a356741_R1_H2_R1_H1

open OMA.R_oeis_a356741_R1_H2_R1

private def noDivFrom (n d : ℕ) : Bool :=
  if d * d > n then true else if d < 2 then false else if n % d == 0 then false else if h : d < n then noDivFrom n (d + 1) else true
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

private def isPrimeBool (n : ℕ) : Bool := if n < 2 then false else noDivFrom n 2

private lemma isPrimeBool_sound (n : ℕ) (h : isPrimeBool n = true) : n.Prime := by
  unfold isPrimeBool at h; split at h
  · contradiction
  · rename_i hge; by_contra hnp
    have hmin_ge : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
    have hmin_sq : n.minFac * n.minFac ≤ n := by simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
    exact noDivFrom_sound n 2 (le_refl 2) h n.minFac hmin_ge hmin_sq (Nat.minFac_dvd n)

private lemma isPrimeBool_complete (n : ℕ) (hp : n.Prime) : isPrimeBool n = true := by
  unfold isPrimeBool; have h2 : 2 ≤ n := hp.two_le; simp only [show ¬ n < 2 by omega, ite_false]
  exact noDivFrom_complete n 2 (le_refl 2) (fun k hk hkn hdvd => by rcases hp.eq_one_or_self_of_dvd k hdvd with rfl | rfl <;> omega)

private def checkAll (lo n : ℕ) : Bool :=
  match n with | 0 => true | k + 1 => let q := lo + k; (!(isPrimeBool q) || isPrimeBool (q + 2) || isPrimeBool (q + 6) || isPrimeBool (q + 30) || decide (q ∈ ([1051, 1069, 1109, 1129, 1153, 1213, 1237, 1279] : List ℕ))) && checkAll lo k

private lemma checkAll_spec (lo n q : ℕ) (h : checkAll lo n = true) (hlo : lo ≤ q) (hhi : q < lo + n) :
    (!(isPrimeBool q) || isPrimeBool (q + 2) || isPrimeBool (q + 6) || isPrimeBool (q + 30) || decide (q ∈ ([1051, 1069, 1109, 1129, 1153, 1213, 1237, 1279] : List ℕ))) = true := by
  induction n with | zero => omega | succ k ih =>
    simp only [checkAll, Bool.and_eq_true] at h
    by_cases heq : q = lo + k
    · subst heq; exact h.1
    · exact ih h.2 (by omega)

private lemma hcheck : checkAll 1001 300 = true := by decide +kernel
private lemma prim_7 : primorial 7 = 210 := by unfold primorial; decide +kernel
private lemma prim_11 : primorial 11 = 2310 := by unfold primorial; decide +kernel
private lemma prim_13 : primorial 13 = 30030 := by unfold primorial; decide +kernel
end OMA.P_oeis_a356741_R1_H2_R1_H1
open OMA.P_oeis_a356741_R1_H2_R1_H1
open OMA.R_oeis_a356741_R1_H2_R1
theorem OMA.solution : OMA.R_oeis_a356741_R1_H2_R1.H1 := by
  intro q hlo hhi hqp _hne h2 h6 h30
  have hs := checkAll_spec 1001 300 q hcheck (by omega) (by omega)
  have hqp_b := isPrimeBool_complete q hqp
  have h2_b : isPrimeBool (q + 2) = false := by cases hb : isPrimeBool (q + 2) with | false => rfl | true => exact absurd (isPrimeBool_sound _ hb) h2
  have h6_b : isPrimeBool (q + 6) = false := by cases hb : isPrimeBool (q + 6) with | false => rfl | true => exact absurd (isPrimeBool_sound _ hb) h6
  have h30_b : isPrimeBool (q + 30) = false := by cases hb : isPrimeBool (q + 30) with | false => rfl | true => exact absurd (isPrimeBool_sound _ hb) h30
  simp only [hqp_b, h2_b, h6_b, h30_b, Bool.not_true, Bool.false_or, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨11, by norm_num, ?_⟩; rw [prim_11]; norm_num
  · refine ⟨7, by norm_num, ?_⟩; rw [prim_7]; norm_num
  · refine ⟨7, by norm_num, ?_⟩; rw [prim_7]; norm_num
  · refine ⟨13, by norm_num, ?_⟩; rw [prim_13]; norm_num
  · refine ⟨11, by norm_num, ?_⟩; rw [prim_11]; norm_num
  · refine ⟨7, by norm_num, ?_⟩; rw [prim_7]; norm_num
  · refine ⟨7, by norm_num, ?_⟩; rw [prim_7]; norm_num
  · refine ⟨7, by norm_num, ?_⟩; rw [prim_7]; norm_num
