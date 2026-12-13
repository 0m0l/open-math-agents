import OMAStatements.S_oeis_a349325

-- Problem: A349325: Infinitely many Collatz trajectories with each prescribed crossing count
-- Constructive proof via affine parity words ending at large powers of two using 2 as a
-- primitive root modulo 3^A.

namespace OMA.A349325Proof

open OMA.S_oeis_a349325

private lemma step_two_pow_le (m : ℕ) : ∀ d : ℕ, (step^[d]) (2 ^ m) ≤ 2 ^ m := by
  intro d
  induction d generalizing m with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    cases m with
    | zero =>
      simp only [pow_zero]
      have h1 : step 1 = 1 := by simp [step]
      rw [h1]
      exact ih 0
    | succ m =>
      have hne : 2 ^ (m + 1) ≠ 1 := by
        have hge : 2 ≤ 2 ^ (m + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hev : 2 ^ (m + 1) % 2 = 0 := by
        rw [pow_succ]
        omega
      have hst : step (2 ^ (m + 1)) = 2 ^ m := by
        simp only [step, if_neg hne, if_pos hev]
        rw [pow_succ]
        exact Nat.mul_div_cancel (2 ^ m) (by norm_num)
      rw [hst]
      calc (step^[d]) (2 ^ m) ≤ 2 ^ m := ih m
        _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

private lemma case_one :
    {n : ℕ | 0 < n ∧ {j : ℕ | Crosses n j}.encard + 1 = (1 : ENat)}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun B => ?_
  refine ⟨2 ^ (B + 1), ?_, ?_⟩
  · refine ⟨by positivity, ?_⟩
    have hemp : {j : ℕ | Crosses (2 ^ (B + 1)) j} = ∅ := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      have h1 := step_two_pow_le (B + 1) j
      have h2 := step_two_pow_le (B + 1) (j + 1)
      rcases h with ⟨_, hgt⟩ | ⟨_, hgt⟩ <;> omega
    rw [hemp, Set.encard_empty, zero_add]
  · have hlt : B + 1 < 2 ^ (B + 1) := Nat.lt_two_pow_self
    omega

private def affA : List Bool → ℕ
  | [] => 0
  | false :: u => affA u
  | true :: u => affA u + 1

private def affC : List Bool → ℕ
  | [] => 0
  | false :: u => 2 * affC u
  | true :: u => 3 ^ affA u + 2 * affC u

private lemma affA_append (u v : List Bool) : affA (u ++ v) = affA u + affA v := by
  induction u with
  | nil => simp [affA]
  | cons b u ih =>
    cases b
    · simp [affA, ih]
    · simp [affA, ih]; omega

private lemma affC_append (u v : List Bool) :
    affC (u ++ v) = 3 ^ affA v * affC u + 2 ^ u.length * affC v := by
  induction u with
  | nil => simp [affC]
  | cons b u ih =>
    cases b
    · simp only [List.cons_append, affC, List.length_cons, ih, pow_succ]
      ring
    · simp only [List.cons_append, affC, affA_append, List.length_cons, ih, pow_add, pow_succ]
      ring

private lemma affC_take_le (w : List Bool) (t : ℕ) : affC (w.take t) ≤ affC w := by
  conv_rhs => rw [← List.take_append_drop t w]
  rw [affC_append]
  have h1 : affC (w.take t) ≤ 3 ^ affA (w.drop t) * affC (w.take t) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  omega

private lemma affC_eq_zero_of_affA_zero : ∀ w : List Bool, affA w = 0 → affC w = 0
  | [], _ => rfl
  | false :: u, h => by
    simp only [affA] at h
    simp [affC, affC_eq_zero_of_affA_zero u h]
  | true :: u, h => by simp [affA] at h

private lemma not_three_dvd_affC : ∀ w : List Bool, 0 < affA w → ¬ 3 ∣ affC w
  | [], h => by simp [affA] at h
  | false :: u, h => by
    simp only [affA] at h
    have ih := not_three_dvd_affC u h
    simp only [affC]
    intro hdvd
    have hcop : Nat.Coprime 3 2 := by decide
    exact ih (hcop.dvd_of_dvd_mul_left hdvd)
  | true :: u, _ => by
    simp only [affC]
    by_cases hu : affA u = 0
    · rw [hu, affC_eq_zero_of_affA_zero u hu]
      norm_num
    · have hpos : 0 < affA u := by omega
      have ih := not_three_dvd_affC u hpos
      have h3pow : 3 ∣ 3 ^ affA u := dvd_pow_self 3 (by omega)
      intro hdvd
      have hdvd2 : 3 ∣ 2 * affC u := (Nat.dvd_add_right h3pow).mp hdvd
      have hcop : Nat.Coprime 3 2 := by decide
      exact ih (hcop.dvd_of_dvd_mul_left hdvd2)

private lemma lte_two_pow_three :
    ∀ k : ℕ, ∃ q : ℕ, ¬ 3 ∣ q ∧ 2 ^ (2 * 3 ^ k) = 1 + q * 3 ^ (k + 1)
  | 0 => ⟨1, by decide, by norm_num⟩
  | k + 1 => by
    obtain ⟨q, hq3, hqeq⟩ := lte_two_pow_three k
    refine ⟨q + q ^ 2 * 3 ^ (k + 1) + q ^ 3 * 3 ^ (2 * k + 1), ?_, ?_⟩
    · intro hdvd
      have h1 : 3 ∣ q ^ 2 * 3 ^ (k + 1) := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
      have h2 : 3 ∣ q ^ 3 * 3 ^ (2 * k + 1) := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
      have h12 : 3 ∣ q ^ 2 * 3 ^ (k + 1) + q ^ 3 * 3 ^ (2 * k + 1) := dvd_add h1 h2
      have hsum : q + q ^ 2 * 3 ^ (k + 1) + q ^ 3 * 3 ^ (2 * k + 1) =
          q + (q ^ 2 * 3 ^ (k + 1) + q ^ 3 * 3 ^ (2 * k + 1)) := by ring
      rw [hsum] at hdvd
      exact hq3 ((Nat.dvd_add_left h12).mp hdvd)
    · have hexp : 2 ^ (2 * 3 ^ (k + 1)) = (2 ^ (2 * 3 ^ k)) ^ 3 := by
        rw [← pow_mul]
        congr 1
        ring
      rw [hexp, hqeq]
      have h3a : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by rw [pow_succ]; ring
      have h3b : 3 ^ (2 * k + 1) * 3 ^ (k + 2) = (3 ^ (k + 1)) ^ 3 := by
        rw [← pow_add, ← pow_mul]
        congr 1
        ring
      have h3c : 3 ^ (k + 1) * 3 ^ (k + 2) = 3 * (3 ^ (k + 1)) ^ 2 := by
        rw [h3a]
        ring
      linear_combination q * h3a + q ^ 2 * h3c + q ^ 3 * h3b

private lemma three_pow_mod_two (a : ℕ) : 3 ^ a % 2 = 1 := by
  induction a with
  | zero => norm_num
  | succ m ihm => rw [pow_succ, Nat.mul_mod, ihm]

private lemma dvd_sub_of_mod_eq {a b d : ℕ} (hba : b ≤ a) (hmod : a % d = b % d) : d ∣ a - b := by
  have h1 := Nat.div_add_mod a d
  have h2 := Nat.div_add_mod b d
  refine ⟨a / d - b / d, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

private lemma two_pow_period (A : ℕ) (hA : 1 ≤ A) :
    2 ^ (2 * 3 ^ (A - 1)) ≡ 1 [MOD 3 ^ A] := by
  obtain ⟨q, _, hqeq⟩ := lte_two_pow_three (A - 1)
  have hsub : A - 1 + 1 = A := by omega
  rw [hsub] at hqeq
  rw [Nat.ModEq, hqeq, Nat.add_mul_mod_self_right]

private lemma exists_two_pow_mod_three_pow :
    ∀ A : ℕ, 1 ≤ A → ∀ u : ℕ, ¬ 3 ∣ u → ∃ m : ℕ, 2 ^ m ≡ u [MOD 3 ^ A] := by
  intro A hA
  induction A with
  | zero => omega
  | succ A ih =>
    intro u hu
    cases A with
    | zero =>
      have hmod : u % 3 = 1 ∨ u % 3 = 2 := by omega
      rcases hmod with h1 | h2
      · exact ⟨0, by rw [Nat.ModEq]; omega⟩
      · exact ⟨1, by rw [Nat.ModEq]; omega⟩
    | succ A =>
      have hA1 : 1 ≤ A + 1 := by omega
      obtain ⟨m, hm⟩ := ih hA1 u hu
      obtain ⟨q, hq3, hqeq⟩ := lte_two_pow_three A
      have hdiv : ∃ r : ℕ, r < 3 ∧ (u + 3 ^ (A + 2) - 2 ^ m % 3 ^ (A + 2)) % 3 ^ (A + 2) =
          r * 3 ^ (A + 1) := by
        have hmod : (2 ^ m) % 3 ^ (A + 1) = u % 3 ^ (A + 1) := hm
        have hlt : 2 ^ m % 3 ^ (A + 2) < 3 ^ (A + 2) := Nat.mod_lt _ (by positivity)
        have hdvd3 : 3 ^ (A + 1) ∣ 3 ^ (A + 2) := Nat.pow_dvd_pow 3 (by omega)
        have hstep1 : (2 ^ m % 3 ^ (A + 2)) % 3 ^ (A + 1) = u % 3 ^ (A + 1) := by
          rw [Nat.mod_mod_of_dvd _ hdvd3, hmod]
        have hsub : 3 ^ (A + 1) ∣ (u + 3 ^ (A + 2) - 2 ^ m % 3 ^ (A + 2)) := by
          have h2 : (u + 3 ^ (A + 2)) % 3 ^ (A + 1) = (2 ^ m % 3 ^ (A + 2)) % 3 ^ (A + 1) := by
            rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd3, add_zero, Nat.mod_mod, hstep1]
          exact dvd_sub_of_mod_eq (by omega) h2
        have hrem_dvd : 3 ^ (A + 1) ∣
            (u + 3 ^ (A + 2) - 2 ^ m % 3 ^ (A + 2)) % 3 ^ (A + 2) := by
          have hmod_sub : (u + 3 ^ (A + 2) - 2 ^ m % 3 ^ (A + 2)) % 3 ^ (A + 2) % 3 ^ (A + 1) =
              0 := by
            rw [Nat.mod_mod_of_dvd _ hdvd3]
            exact Nat.mod_eq_zero_of_dvd hsub
          exact Nat.dvd_of_mod_eq_zero hmod_sub
        obtain ⟨r, hr⟩ := hrem_dvd
        have hrlt : r < 3 := by
          have hbound : (u + 3 ^ (A + 2) - 2 ^ m % 3 ^ (A + 2)) % 3 ^ (A + 2) < 3 ^ (A + 2) :=
            Nat.mod_lt _ (by positivity)
          rw [hr, pow_succ 3 (A + 1)] at hbound
          exact lt_of_mul_lt_mul_left hbound (Nat.zero_le _)
        exact ⟨r, hrlt, by rw [hr]; ring⟩
      obtain ⟨r, hrlt, hreq⟩ := hdiv
      have h2m3 : ¬ 3 ∣ 2 ^ m := by
        intro hd
        have hcop : Nat.Coprime 3 2 := by decide
        have := (hcop.pow_right m).dvd_of_dvd_mul_left (by simpa using hd : 3 ∣ 2 ^ m * 1)
        norm_num at this
      have hprod3 : ¬ 3 ∣ (2 ^ m * q) := by
        intro hd
        rcases (Nat.prime_three.dvd_mul).mp hd with h1 | h2
        · exact h2m3 h1
        · exact hq3 h2
      have hexj : ∃ j : ℕ, j < 3 ∧ (j * (2 ^ m * q)) % 3 = r := by
        have h12 : (2 ^ m * q) % 3 = 1 ∨ (2 ^ m * q) % 3 = 2 := by omega
        rcases h12 with h1 | h2
        · refine ⟨r, hrlt, ?_⟩
          rw [Nat.mul_mod, h1, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hrlt]
        · refine ⟨(2 * r) % 3, Nat.mod_lt _ (by norm_num), ?_⟩
          rw [Nat.mul_mod, h2, Nat.mod_mod]
          omega
      obtain ⟨j, _, hj⟩ := hexj
      refine ⟨m + j * (2 * 3 ^ A), ?_⟩
      have hpow_gen : ∀ t : ℕ,
          (1 + q * 3 ^ (A + 1)) ^ t ≡ 1 + t * q * 3 ^ (A + 1) [MOD 3 ^ (A + 2)] := by
        intro t
        induction t with
        | zero => simp [Nat.ModEq]
        | succ t iht =>
          rw [pow_succ]
          have hmul := iht.mul_right (1 + q * 3 ^ (A + 1))
          refine hmul.trans ?_
          have hsq : 3 ^ (A + 2) ∣ (t * q ^ 2 * 3 ^ (A + 1)) * 3 ^ (A + 1) := by
            have hd : 3 ^ (A + 2) ∣ 3 ^ (A + 1) * 3 ^ (A + 1) := by
              rw [← pow_add]
              exact Nat.pow_dvd_pow 3 (by omega)
            calc 3 ^ (A + 2) ∣ 3 ^ (A + 1) * 3 ^ (A + 1) := hd
              _ ∣ (t * q ^ 2) * (3 ^ (A + 1) * 3 ^ (A + 1)) := dvd_mul_left _ _
              _ = (t * q ^ 2 * 3 ^ (A + 1)) * 3 ^ (A + 1) := by ring
          have hexp : (1 + t * q * 3 ^ (A + 1)) * (1 + q * 3 ^ (A + 1)) =
              (1 + (t + 1) * q * 3 ^ (A + 1)) + (t * q ^ 2 * 3 ^ (A + 1)) * 3 ^ (A + 1) := by
            ring
          rw [Nat.ModEq, hexp, Nat.add_mod, Nat.mod_eq_zero_of_dvd hsq, add_zero, Nat.mod_mod]
      have hpow_j : 2 ^ (j * (2 * 3 ^ A)) ≡ 1 + j * q * 3 ^ (A + 1) [MOD 3 ^ (A + 2)] := by
        rw [mul_comm j, pow_mul, hqeq]
        exact hpow_gen j
      have hstep : 2 ^ (m + j * (2 * 3 ^ A)) ≡
          2 ^ m + (j * (2 ^ m * q)) * 3 ^ (A + 1) [MOD 3 ^ (A + 2)] := by
        rw [pow_add 2 m]
        refine (Nat.ModEq.mul_left (2 ^ m) hpow_j).trans ?_
        have hring : 2 ^ m * (1 + j * q * 3 ^ (A + 1)) =
            2 ^ m + (j * (2 ^ m * q)) * 3 ^ (A + 1) := by ring
        rw [hring]
      have hmod_r : (j * (2 ^ m * q)) * 3 ^ (A + 1) ≡ r * 3 ^ (A + 1) [MOD 3 ^ (A + 2)] := by
        have h3eq : (j * (2 ^ m * q)) % 3 = r % 3 := by
          rw [hj, Nat.mod_eq_of_lt hrlt]
        have h3pow : 3 ^ (A + 2) = 3 * 3 ^ (A + 1) := by
          rw [pow_succ 3 (A + 1), mul_comm]
        rw [Nat.ModEq, h3pow, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, h3eq]
      have hfinal : 2 ^ m + r * 3 ^ (A + 1) ≡ u [MOD 3 ^ (A + 2)] := by
        have hlt : 2 ^ m % 3 ^ (A + 2) < 3 ^ (A + 2) := Nat.mod_lt _ (by positivity)
        have hsum : 2 ^ m % 3 ^ (A + 2) + (u + 3 ^ (A + 2) - 2 ^ m % 3 ^ (A + 2)) =
            u + 3 ^ (A + 2) := by omega
        rw [Nat.ModEq]
        calc (2 ^ m + r * 3 ^ (A + 1)) % 3 ^ (A + 2)
            = (2 ^ m % 3 ^ (A + 2) + (r * 3 ^ (A + 1)) % 3 ^ (A + 2)) % 3 ^ (A + 2) :=
              Nat.add_mod _ _ _
          _ = (2 ^ m % 3 ^ (A + 2) +
                (u + 3 ^ (A + 2) - 2 ^ m % 3 ^ (A + 2)) % 3 ^ (A + 2)) % 3 ^ (A + 2) := by
              rw [← hreq, Nat.mod_mod]
          _ = (2 ^ m % 3 ^ (A + 2) +
                (u + 3 ^ (A + 2) - 2 ^ m % 3 ^ (A + 2))) % 3 ^ (A + 2) := by
              rw [Nat.add_mod_mod]
          _ = (u + 3 ^ (A + 2)) % 3 ^ (A + 2) := by rw [hsum]
          _ = u % 3 ^ (A + 2) := Nat.add_mod_right _ _
      exact (hstep.trans (Nat.ModEq.add_left (2 ^ m) hmod_r)).trans hfinal

private lemma sim_step_list :
    ∀ (w : List Bool) (x y : ℕ), 0 < y →
      3 ^ affA w * x + affC w = 2 ^ w.length * y →
      (∀ t ≤ w.length, 2 ^ t < 3 ^ affA (w.take t) * x + affC (w.take t)) →
      (step^[w.length]) x = y ∧
      ∀ t ≤ w.length, 2 ^ t * (step^[t]) x = 3 ^ affA (w.take t) * x + affC (w.take t) := by
  intro w
  induction w with
  | nil =>
    intro x y _ heq _
    simp only [List.length_nil, pow_zero, one_mul, affA, affC, add_zero] at heq
    refine ⟨by simpa using heq, fun t ht => ?_⟩
    have ht0 : t = 0 := by simp at ht; exact ht
    subst ht0
    simp [affA, affC]
  | cons b u ih =>
    intro x y hy heq hgt
    have hxgt1 : 1 < x := by
      have h0 := hgt 0 (Nat.zero_le _)
      simp only [List.take_zero, affA, affC, pow_zero, one_mul, add_zero] at h0
      exact h0
    have hstep_eq : 3 ^ affA u * step x + affC u = 2 ^ u.length * y ∧
        2 * step x = if b then 3 * x + 1 else x := by
      cases b
      · simp only [affA, affC, List.length_cons, pow_succ] at heq
        have hodd3 : 3 ^ affA u % 2 = 1 := three_pow_mod_two (affA u)
        have hevR : (2 ^ u.length * 2 * y) % 2 = 0 := by
          rw [show 2 ^ u.length * 2 * y = 2 * (2 ^ u.length * y) by ring]
          exact Nat.mul_mod_right 2 _
        have hevx : x % 2 = 0 := by
          have h2 : (3 ^ affA u * x) % 2 = 0 := by omega
          rw [Nat.mul_mod, hodd3, one_mul, Nat.mod_mod] at h2
          exact h2
        have hst : step x = x / 2 := by
          simp only [step, if_neg (by omega : x ≠ 1), if_pos hevx]
        have h2st : 2 * step x = x := by omega
        refine ⟨?_, by simp [h2st]⟩
        have hmul : 2 * (3 ^ affA u * step x + affC u) = 2 * (2 ^ u.length * y) := by
          calc 2 * (3 ^ affA u * step x + affC u) = 3 ^ affA u * (2 * step x) + 2 * affC u := by
                ring
            _ = 3 ^ affA u * x + 2 * affC u := by rw [h2st]
            _ = 2 ^ u.length * 2 * y := heq
            _ = 2 * (2 ^ u.length * y) := by ring
        omega
      · simp only [affA, affC, List.length_cons, pow_succ] at heq
        have hodd3 : 3 ^ affA u % 2 = 1 := three_pow_mod_two (affA u)
        have hevR : (2 ^ u.length * 2 * y) % 2 = 0 := by
          rw [show 2 ^ u.length * 2 * y = 2 * (2 ^ u.length * y) by ring]
          exact Nat.mul_mod_right 2 _
        have hoddx : x % 2 = 1 := by
          have h2 : (3 ^ affA u * 3 * x + 3 ^ affA u) % 2 = 0 := by omega
          have h3a : (3 ^ affA u * 3) % 2 = 1 := by rw [Nat.mul_mod, hodd3]
          rw [Nat.add_mod, Nat.mul_mod (3 ^ affA u * 3), h3a, hodd3, one_mul, Nat.mod_mod] at h2
          omega
        have hst : step x = (3 * x + 1) / 2 := by
          simp only [step, if_neg (by omega : x ≠ 1), if_neg (by omega : x % 2 ≠ 0)]
        have h2st : 2 * step x = 3 * x + 1 := by omega
        refine ⟨?_, by simp [h2st]⟩
        have hmul : 2 * (3 ^ affA u * step x + affC u) = 2 * (2 ^ u.length * y) := by
          calc 2 * (3 ^ affA u * step x + affC u) = 3 ^ affA u * (2 * step x) + 2 * affC u := by
                ring
            _ = 3 ^ affA u * (3 * x + 1) + 2 * affC u := by rw [h2st]
            _ = 3 ^ affA u * 3 * x + (3 ^ affA u + 2 * affC u) := by ring
            _ = 2 ^ u.length * 2 * y := heq
            _ = 2 * (2 ^ u.length * y) := by ring
        omega
    have hgt_u : ∀ t ≤ u.length,
        2 ^ t < 3 ^ affA (u.take t) * step x + affC (u.take t) := by
      intro t ht
      have ht1 := hgt (t + 1) (by simp; omega)
      have hlin : 2 * (3 ^ affA (u.take t) * step x + affC (u.take t)) =
          3 ^ affA ((b :: u).take (t + 1)) * x + affC ((b :: u).take (t + 1)) := by
        cases b
        · simp only [List.take_succ_cons, affA, affC]
          have h2st : 2 * step x = x := by simpa using hstep_eq.2
          calc 2 * (3 ^ affA (u.take t) * step x + affC (u.take t))
              = 3 ^ affA (u.take t) * (2 * step x) + 2 * affC (u.take t) := by ring
            _ = 3 ^ affA (u.take t) * x + 2 * affC (u.take t) := by rw [h2st]
        · simp only [List.take_succ_cons, affA, affC]
          have h2st : 2 * step x = 3 * x + 1 := by simpa using hstep_eq.2
          calc 2 * (3 ^ affA (u.take t) * step x + affC (u.take t))
              = 3 ^ affA (u.take t) * (2 * step x) + 2 * affC (u.take t) := by ring
            _ = 3 ^ affA (u.take t) * (3 * x + 1) + 2 * affC (u.take t) := by rw [h2st]
            _ = 3 ^ (affA (u.take t) + 1) * x + (3 ^ affA (u.take t) + 2 * affC (u.take t)) := by
              rw [pow_succ]; ring
      rw [pow_succ] at ht1
      omega
    obtain ⟨ih_end, ih_all⟩ := ih (step x) y hy hstep_eq.1 hgt_u
    refine ⟨?_, ?_⟩
    · simp only [List.length_cons, Function.iterate_succ_apply]
      exact ih_end
    · intro t ht
      cases t with
      | zero => simp [affA, affC]
      | succ t =>
        have ht' : t ≤ u.length := by simp at ht; omega
        have hrec := ih_all t ht'
        have hlin : 2 * (3 ^ affA (u.take t) * step x + affC (u.take t)) =
            3 ^ affA ((b :: u).take (t + 1)) * x + affC ((b :: u).take (t + 1)) := by
          cases b
          · simp only [List.take_succ_cons, affA, affC]
            have h2st : 2 * step x = x := by simpa using hstep_eq.2
            calc 2 * (3 ^ affA (u.take t) * step x + affC (u.take t))
                = 3 ^ affA (u.take t) * (2 * step x) + 2 * affC (u.take t) := by ring
              _ = 3 ^ affA (u.take t) * x + 2 * affC (u.take t) := by rw [h2st]
          · simp only [List.take_succ_cons, affA, affC]
            have h2st : 2 * step x = 3 * x + 1 := by simpa using hstep_eq.2
            calc 2 * (3 ^ affA (u.take t) * step x + affC (u.take t))
                = 3 ^ affA (u.take t) * (2 * step x) + 2 * affC (u.take t) := by ring
              _ = 3 ^ affA (u.take t) * (3 * x + 1) + 2 * affC (u.take t) := by rw [h2st]
              _ = 3 ^ (affA (u.take t) + 1) * x + (3 ^ affA (u.take t) + 2 * affC (u.take t)) := by
                rw [pow_succ]; ring
        rw [Function.iterate_succ_apply, pow_succ]
        calc 2 ^ t * 2 * (step^[t]) (step x) = 2 * (2 ^ t * (step^[t]) (step x)) := by ring
          _ = 2 * (3 ^ affA (u.take t) * step x + affC (u.take t)) := by rw [hrec]
          _ = 3 ^ affA ((b :: u).take (t + 1)) * x + affC ((b :: u).take (t + 1)) := hlin

private def wordBelow (w : List Bool) (t : ℕ) : Prop :=
  3 ^ affA (w.take t) < 2 ^ t

private def wordAbove (w : List Bool) (t : ℕ) : Prop :=
  2 ^ t < 3 ^ affA (w.take t)

private instance (w : List Bool) (t : ℕ) : Decidable (wordBelow w t) := by
  unfold wordBelow; infer_instance

private instance (w : List Bool) (t : ℕ) : Decidable (wordAbove w t) := by
  unfold wordAbove; infer_instance

private def wordCrossAt (w : List Bool) (j : ℕ) : Prop :=
  (wordBelow w j ∧ wordAbove w (j + 1)) ∨ (wordAbove w j ∧ wordBelow w (j + 1))

private instance (w : List Bool) (j : ℕ) : Decidable (wordCrossAt w j) := by
  unfold wordCrossAt; infer_instance

private def wordCrossings (w : List Bool) : ℕ :=
  ((Finset.range w.length).filter fun j => wordCrossAt w j).card

private lemma wordBelow_append_left (u v : List Bool) {t : ℕ} (ht : t ≤ u.length) :
    wordBelow (u ++ v) t ↔ wordBelow u t := by
  unfold wordBelow
  rw [List.take_append_of_le_length ht]

private lemma wordAbove_append_left (u v : List Bool) {t : ℕ} (ht : t ≤ u.length) :
    wordAbove (u ++ v) t ↔ wordAbove u t := by
  unfold wordAbove
  rw [List.take_append_of_le_length ht]

private lemma affA_replicate_true (r : ℕ) : affA (List.replicate r true) = r := by
  induction r with
  | zero => simp [affA]
  | succ r ih => simp [List.replicate_succ, affA, ih]

private lemma exists_word_with_crossings :
    ∀ c : ℕ, 1 ≤ c →
      ∃ w : List Bool, 0 < affA w ∧ wordBelow w w.length ∧ wordCrossings w = c := by
  intro c
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro hc
    by_cases hc1 : c = 1
    · subst hc1
      refine ⟨[true, false], by decide, by decide, by decide⟩
    by_cases hc2 : c = 2
    · subst hc2
      refine ⟨[false, true, true, false], by decide, by decide, by decide⟩
    have hcge3 : 3 ≤ c := by omega
    obtain ⟨w, hAw, hbel, hcross⟩ := ih (c - 2) (by omega) (by omega)
    set L := w.length
    set A := affA w
    have hLpos : 1 ≤ L := by
      cases w with
      | nil => simp [A, affA] at hAw
      | cons _ _ => simp [L]
    have hbel_raw : 3 ^ A < 2 ^ L := by
      simpa [wordBelow, L, A] using hbel
    have hexr : ∃ r : ℕ, 2 ^ (L + r) < 3 ^ (A + r) := by
      refine ⟨2 * L, ?_⟩
      have h89 : 8 ^ L < 9 ^ L := Nat.pow_lt_pow_left (by norm_num) (by omega)
      have h2L : 2 ^ (L + 2 * L) = 8 ^ L := by
        rw [show L + 2 * L = 3 * L by ring, pow_mul]
        norm_num
      have h3L : 9 ^ L ≤ 3 ^ (A + 2 * L) := by
        calc 9 ^ L = 3 ^ (2 * L) := by rw [pow_mul]; norm_num
          _ ≤ 3 ^ (A + 2 * L) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    classical
    let r := Nat.find hexr
    have hr_spec : 2 ^ (L + r) < 3 ^ (A + r) := Nat.find_spec hexr
    have hr_min : ∀ s < r, ¬ 2 ^ (L + s) < 3 ^ (A + s) := fun s hs => Nat.find_min hexr hs
    have hr_pos : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      rw [hr0, add_zero, add_zero] at hr_spec
      omega
    have hr_lt : ∀ s < r, 3 ^ (A + s) < 2 ^ (L + s) := by
      intro s hs
      have hle : 3 ^ (A + s) ≤ 2 ^ (L + s) := by
        have := hr_min s hs
        omega
      have hne : 3 ^ (A + s) ≠ 2 ^ (L + s) := by
        intro heq
        have h2dvd : 2 ∣ 3 ^ (A + s) := by
          rw [heq]
          exact dvd_pow_self 2 (by omega)
        have hodd : 3 ^ (A + s) % 2 = 1 := three_pow_mod_two (A + s)
        omega
      omega
    have hr_drop : 3 ^ (A + r) < 2 ^ (L + r + 1) := by
      have hprev := hr_lt (r - 1) (by omega)
      have h1 : A + (r - 1) + 1 = A + r := by omega
      have h2 : L + (r - 1) + 2 = L + r + 1 := by omega
      have h2pos : 0 < 2 ^ (L + (r - 1)) := by positivity
      calc 3 ^ (A + r) = 3 * 3 ^ (A + (r - 1)) := by rw [← h1, pow_succ]; ring
        _ < 3 * 2 ^ (L + (r - 1)) := by omega
        _ < 4 * 2 ^ (L + (r - 1)) := by omega
        _ = 2 ^ (L + r + 1) := by rw [← h2, pow_succ, pow_succ]; ring
    let ext : List Bool := List.replicate r true ++ [false]
    let w' : List Bool := w ++ ext
    have hw'_len : w'.length = L + r + 1 := by
      simp [w', ext, L]
      omega
    have hw'_A : affA w' = A + r := by
      simp [w', ext, A, affA_append, affA_replicate_true, affA]
    refine ⟨w', by rw [hw'_A]; omega, ?_, ?_⟩
    · unfold wordBelow
      rw [List.take_length, hw'_len, hw'_A]
      exact hr_drop
    · have htake_mid : ∀ s ≤ r, affA (w'.take (L + s)) = A + s := by
        intro s hs
        have htk : w'.take (L + s) = w ++ List.replicate s true := by
          simp only [w', ext, L]
          rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
            show w.length + s - w.length = s by omega,
            List.take_append_of_le_length (by simp [hs]), List.take_replicate, Nat.min_eq_left hs]
        rw [htk, affA_append, affA_replicate_true]
      have htake_end : affA (w'.take (L + r + 1)) = A + r := by
        rw [← hw'_len, List.take_length, hw'_A]
      have hfilt : (Finset.range w'.length).filter (fun j => wordCrossAt w' j) =
          ((Finset.range L).filter (fun j => wordCrossAt w j)) ∪ {L + r - 1, L + r} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, hw'_len]
        constructor
        · rintro ⟨hjlt, hjc⟩
          by_cases hjL : j < L
          · left
            refine ⟨hjL, ?_⟩
            unfold wordCrossAt at hjc ⊢
            rwa [wordBelow_append_left w ext (by omega), wordAbove_append_left w ext (by omega),
              wordBelow_append_left w ext (by omega), wordAbove_append_left w ext (by omega)] at hjc
          · right
            by_cases hj1 : j = L + r - 1
            · left; exact hj1
            · by_cases hj2 : j = L + r
              · right; exact hj2
              · exfalso
                set s := j - L
                have hs1 : s < r := by omega
                have hs2 : s + 1 < r := by omega
                have hjs : L + s = j := by omega
                have hjs1 : L + (s + 1) = j + 1 := by omega
                have hb1 : wordBelow w' j := by
                  rw [← hjs, wordBelow, htake_mid s (by omega)]
                  exact hr_lt s hs1
                have hb2 : wordBelow w' (j + 1) := by
                  rw [← hjs1, wordBelow, htake_mid (s + 1) (by omega)]
                  exact hr_lt (s + 1) hs2
                unfold wordCrossAt wordBelow wordAbove at hjc
                unfold wordBelow at hb1 hb2
                omega
        · rintro (⟨hjL, hjc⟩ | rfl | rfl)
          · refine ⟨by omega, ?_⟩
            unfold wordCrossAt at hjc ⊢
            rwa [wordBelow_append_left w ext (by omega), wordAbove_append_left w ext (by omega),
              wordBelow_append_left w ext (by omega), wordAbove_append_left w ext (by omega)]
          · refine ⟨by omega, ?_⟩
            left
            refine ⟨?_, ?_⟩
            · have hsub : L + (r - 1) = L + r - 1 := by omega
              rw [← hsub, wordBelow, htake_mid (r - 1) (by omega)]
              exact hr_lt (r - 1) (by omega)
            · have hadd : L + r - 1 + 1 = L + r := by omega
              rw [hadd, wordAbove, htake_mid r le_rfl]
              exact hr_spec
          · refine ⟨by omega, ?_⟩
            right
            refine ⟨?_, ?_⟩
            · rw [wordAbove, htake_mid r le_rfl]
              exact hr_spec
            · rw [wordBelow, htake_end]
              exact hr_drop
      have hdisj : Disjoint ((Finset.range L).filter fun j => wordCrossAt w j)
          ({L + r - 1, L + r} : Finset ℕ) := by
        rw [Finset.disjoint_right]
        intro j hj hmem
        simp only [Finset.mem_filter, Finset.mem_range] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        omega
      have hne_pair : L + r - 1 ≠ L + r := by omega
      unfold wordCrossings
      rw [hfilt, Finset.card_union_of_disjoint hdisj, Finset.card_pair hne_pair]
      have hcrossL : ((Finset.range L).filter fun j => wordCrossAt w j).card = c - 2 := hcross
      rw [hcrossL]
      omega

private lemma compare_step_of_aff {a b c x n : ℕ} (hb : 0 < b) (hcn : c < n)
    (heq : b * x = a * n + c) :
    (a < b → x < n) ∧ (b ≤ a → n ≤ x) ∧ (b < a → n < x) := by
  refine ⟨fun hab => ?_, fun hba => ?_, fun hba => ?_⟩
  · have h2 : (a + 1) * n ≤ b * n := Nat.mul_le_mul_right n hab
    rw [add_mul, one_mul] at h2
    have h1 : b * x < b * n := by omega
    exact lt_of_mul_lt_mul_left h1 (Nat.zero_le b)
  · have h2 : b * n ≤ a * n := Nat.mul_le_mul_right n hba
    have h1 : b * n ≤ b * x := by omega
    exact le_of_mul_le_mul_left h1 hb
  · have h2 : (b + 1) * n ≤ a * n := Nat.mul_le_mul_right n hba
    rw [add_mul, one_mul] at h2
    have h1 : b * n < b * x := by omega
    exact lt_of_mul_lt_mul_left h1 (Nat.zero_le b)

private lemma three_pow_ne_two_pow (a t : ℕ) (ht : 1 ≤ t) : 3 ^ a ≠ 2 ^ t := by
  intro h
  have hodd : 3 ^ a % 2 = 1 := three_pow_mod_two a
  have hev : 2 ^ t % 2 = 0 := by
    cases t with
    | zero => omega
    | succ t' => rw [pow_succ]; exact Nat.mul_mod_left (2 ^ t') 2
  omega

private lemma exists_lift_for_word (w : List Bool) (hAw : 0 < affA w) (B : ℕ) :
    ∃ M n : ℕ, 0 < M ∧
      3 ^ affA w * n + affC w = 2 ^ w.length * 2 ^ M ∧
      B + 2 ^ w.length + affC w + 1 < n := by
  let L := w.length
  let A := affA w
  let C := affC w
  have h3ndvd : ¬ 3 ∣ C := not_three_dvd_affC w hAw
  obtain ⟨K0, hK0⟩ := exists_two_pow_mod_three_pow A hAw C h3ndvd
  let P := 2 * 3 ^ (A - 1)
  have hPpos : 0 < P := by positivity
  have hper : 2 ^ P ≡ 1 [MOD 3 ^ A] := two_pow_period A hAw
  let target := 3 ^ A * (B + 2 ^ L + C + 2) + C
  let s := target + L + 1
  let K := K0 + s * P
  have hs_le : s ≤ s * P := Nat.le_mul_of_pos_right s hPpos
  have hK_ge : L + 1 ≤ K := by omega
  have hpow_gt : target < 2 ^ K := lt_trans (by omega : target < K) Nat.lt_two_pow_self
  have hmodK : 2 ^ K ≡ C [MOD 3 ^ A] := by
    change 2 ^ (K0 + s * P) ≡ C [MOD 3 ^ A]
    rw [pow_add, mul_comm s P, pow_mul]
    have hps : (2 ^ P) ^ s ≡ 1 ^ s [MOD 3 ^ A] := hper.pow s
    rw [one_pow] at hps
    simpa [mul_one] using hK0.mul hps
  have hC_le : C ≤ 2 ^ K := by
    have : C ≤ target := Nat.le_add_left C _
    exact le_trans this (le_of_lt hpow_gt)
  have hdvd : 3 ^ A ∣ 2 ^ K - C := dvd_sub_of_mod_eq hC_le hmodK
  refine ⟨K - L, (2 ^ K - C) / 3 ^ A, by omega, ?_, ?_⟩
  · have hmul : 3 ^ A * ((2 ^ K - C) / 3 ^ A) = 2 ^ K - C := Nat.mul_div_cancel' hdvd
    have hLM : L + (K - L) = K := by omega
    calc 3 ^ A * ((2 ^ K - C) / 3 ^ A) + C = (2 ^ K - C) + C := by rw [hmul]
      _ = 2 ^ K := Nat.sub_add_cancel hC_le
      _ = 2 ^ (L + (K - L)) := by rw [hLM]
      _ = 2 ^ L * 2 ^ (K - L) := pow_add 2 L (K - L)
  · have hmul : 3 ^ A * ((2 ^ K - C) / 3 ^ A) = 2 ^ K - C := Nat.mul_div_cancel' hdvd
    have hlt_mul : 3 ^ A * (B + 2 ^ L + C + 2) < 3 ^ A * ((2 ^ K - C) / 3 ^ A) := by
      have : 3 ^ A * (B + 2 ^ L + C + 2) + C < 2 ^ K := hpow_gt
      omega
    have hlt := lt_of_mul_lt_mul_left hlt_mul (Nat.zero_le _)
    change B + 2 ^ L + C + 1 < (2 ^ K - C) / 3 ^ A
    omega

private lemma case_ge_two (k : ℕ) (hk : 2 ≤ k) :
    {n : ℕ | 0 < n ∧ {j : ℕ | Crosses n j}.encard + 1 = (k : ENat)}.Infinite := by
  obtain ⟨w, hAw, hbel, hcross⟩ := exists_word_with_crossings (k - 1) (by omega)
  refine Set.infinite_of_forall_exists_gt fun B => ?_
  obtain ⟨M, n, hMpos, hn_eq, hn_big⟩ := exists_lift_for_word w hAw B
  have hCn : affC w < n :=
    lt_of_le_of_lt (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) hn_big
  have hBn : B < n :=
    lt_of_le_of_lt
      (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
      hn_big
  have h2Ln : 2 ^ w.length < n :=
    lt_of_le_of_lt
      (le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
      hn_big
  have hgt_all : ∀ t ≤ w.length, 2 ^ t < 3 ^ affA (w.take t) * n + affC (w.take t) := by
    intro t ht
    have h3pos : 0 < 3 ^ affA (w.take t) := by positivity
    have h2le : 2 ^ t ≤ 2 ^ w.length := Nat.pow_le_pow_right (by norm_num) ht
    have h1 : n ≤ 3 ^ affA (w.take t) * n := Nat.le_mul_of_pos_left n h3pos
    omega
  obtain ⟨hsim_end, hsim_all⟩ := sim_step_list w n (2 ^ M) (by positivity) hn_eq hgt_all
  have hlt_iff : ∀ t, 1 ≤ t → t ≤ w.length → ((step^[t]) n < n ↔ wordBelow w t) := by
    intro t ht1 htL
    have hct : affC (w.take t) < n := lt_of_le_of_lt (affC_take_le w t) hCn
    have hcmp := compare_step_of_aff (by positivity : 0 < 2 ^ t) hct (hsim_all t htL)
    unfold wordBelow
    constructor
    · intro hlt
      by_contra hnot
      have hle : n ≤ (step^[t]) n := hcmp.2.1 (by omega)
      omega
    · exact hcmp.1
  have hgt_iff : ∀ t, 1 ≤ t → t ≤ w.length → (n < (step^[t]) n ↔ wordAbove w t) := by
    intro t ht1 htL
    have hct : affC (w.take t) < n := lt_of_le_of_lt (affC_take_le w t) hCn
    have hcmp := compare_step_of_aff (by positivity : 0 < 2 ^ t) hct (hsim_all t htL)
    unfold wordAbove
    constructor
    · intro hgt
      by_contra hnot
      have hne := three_pow_ne_two_pow (affA (w.take t)) t ht1
      have hlt : (step^[t]) n < n := hcmp.1 (by omega)
      omega
    · exact hcmp.2.2
  have h2M_lt : 2 ^ M < n := by
    rw [← hsim_end]
    have hLpos : 1 ≤ w.length := by
      cases w with
      | nil => simp [affA] at hAw
      | cons _ _ => simp
    exact (hlt_iff w.length hLpos le_rfl).mpr hbel
  have htail_lt : ∀ t ≥ w.length, (step^[t]) n < n := by
    intro t ht
    have hsplit : (step^[t]) n = (step^[t - w.length]) ((step^[w.length]) n) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel ht]
    rw [hsplit, hsim_end]
    exact lt_of_le_of_lt (step_two_pow_le M (t - w.length)) h2M_lt
  have hset_eq : {j : ℕ | Crosses n j} =
      ↑((Finset.range w.length).filter fun j => wordCrossAt w j) := by
    ext j
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hc
      by_cases hjL : j < w.length
      · refine ⟨hjL, ?_⟩
        by_cases hj0 : j = 0
        · subst hj0
          dsimp only [Crosses] at hc
          simp at hc
        · dsimp only [Crosses] at hc
          unfold wordCrossAt
          rw [hlt_iff j (by omega) (by omega), hgt_iff (j + 1) (by omega) (by omega),
            hlt_iff (j + 1) (by omega) (by omega), hgt_iff j (by omega) (by omega)] at hc
          tauto
      · exfalso
        have h1 := htail_lt j (by omega)
        have h2 := htail_lt (j + 1) (by omega)
        dsimp only [Crosses] at hc
        omega
    · rintro ⟨hjL, hjc⟩
      by_cases hj0 : j = 0
      · subst hj0
        exfalso
        unfold wordCrossAt wordBelow wordAbove at hjc
        simp [affA] at hjc
      · dsimp only [Crosses]
        unfold wordCrossAt at hjc
        rw [hlt_iff j (by omega) (by omega), hgt_iff (j + 1) (by omega) (by omega),
          hlt_iff (j + 1) (by omega) (by omega), hgt_iff j (by omega) (by omega)]
        tauto
  refine ⟨n, ⟨by omega, ?_⟩, hBn⟩
  rw [hset_eq, Set.encard_coe_eq_coe_finsetCard]
  have hcard : ((Finset.range w.length).filter fun j => wordCrossAt w j).card = k - 1 := hcross
  rw [hcard]
  have hnat : k - 1 + 1 = k := by omega
  exact_mod_cast hnat

theorem main_proof :
    ∀ k : ℕ, 0 < k →
      {n : ℕ | 0 < n ∧ {j : ℕ | Crosses n j}.encard + 1 = (k : ENat)}.Infinite := by
  intro k hk
  by_cases hk1 : k = 1
  · subst hk1
    exact case_one
  · exact case_ge_two k (by omega)

end OMA.A349325Proof

open OMA.A349325Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a349325.main := main_proof
