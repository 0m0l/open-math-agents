import OMAReductions.R_oeis_a069837_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @GusEllerm

private def powMod (a e m : ℕ) : ℕ :=
  if m ≤ 1 then 0 else
  match e with
  | 0 => 1
  | e + 1 =>
    let half := powMod a ((e + 1) / 2) m
    let sq := (half * half) % m
    if (e + 1) % 2 = 1 then (sq * (a % m)) % m else sq
termination_by e

private lemma powMod_eq (a e m : ℕ) (hm : 1 < m) : powMod a e m = a ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    cases e with
    | zero =>
      unfold powMod
      simp [show ¬ m ≤ 1 by omega, Nat.mod_eq_of_lt hm]
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (by omega) (by decide)
      have hih := ih ((k + 1) / 2) hlt
      unfold powMod
      rw [if_neg (by omega : ¬ m ≤ 1)]
      dsimp only
      rw [hih]
      set q := (k + 1) / 2
      by_cases hodd : (k + 1) % 2 = 1
      · rw [if_pos hodd]
        have heq : k + 1 = q + q + 1 := by omega
        conv_rhs => rw [heq, pow_succ, pow_add]
        simp [Nat.mul_mod]
      · rw [if_neg hodd]
        have heq : k + 1 = q + q := by omega
        conv_rhs => rw [heq, pow_add]
        simp [Nat.mul_mod]

private lemma prime_dvd_list_prod {q : ℕ} (hq : q.Prime) :
    ∀ L : List ℕ, (∀ x ∈ L, x.Prime) → q ∣ L.prod → q ∈ L
  | [], _, hd => by
    simp only [List.prod_nil] at hd
    exact absurd (Nat.le_of_dvd (by decide) hd) (by have := hq.two_le; omega)
  | x :: xs, hL, hd => by
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h1 | h2
    · have hx : x.Prime := hL x (List.mem_cons_self ..)
      have heq : q = x := (Nat.prime_dvd_prime_iff_eq hq hx).mp h1
      rw [heq]
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem x (prime_dvd_list_prod hq xs (fun y hy => hL y (List.mem_cons_of_mem x hy)) h2)

private lemma list_prod_pos : ∀ L : List ℕ, (∀ x ∈ L, x.Prime) → 0 < L.prod
  | [], _ => by simp
  | x :: xs, hL => by
    rw [List.prod_cons]
    exact Nat.mul_pos (hL x (List.mem_cons_self ..)).pos
      (list_prod_pos xs (fun y hy => hL y (List.mem_cons_of_mem x hy)))

private lemma pocklington_list {n a : ℕ} (L : List ℕ) (hn : 2 ≤ n)
    (hL : ∀ q ∈ L, q.Prime)
    (hF_dvd : L.prod ∣ n - 1)
    (hF_sq : n < L.prod * L.prod)
    (ha1 : powMod a (n - 1) n = 1)
    (hagcd : ∀ q ∈ L, Nat.gcd (powMod a ((n - 1) / q) n - 1) n = 1) :
    n.Prime := by
  by_contra hnp
  let r := n.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ n := Nat.minFac_dvd n
  have hr_sq : r * r ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hr_lt : r < L.prod := by
    by_contra h
    push Not at h
    have := Nat.mul_le_mul h h
    omega
  have : Fact r.Prime := ⟨hr⟩
  have hF_pos : 0 < L.prod := list_prod_pos L hL
  have hF_ne : L.prod ≠ 0 := by omega
  have hn1_ne : n - 1 ≠ 0 := by omega
  have hr1_ne : r - 1 ≠ 0 := by have := hr.two_le; omega
  have ha_mod_n : a ^ (n - 1) % n = 1 := by
    rw [← powMod_eq a (n - 1) n (by omega), ha1]
  have ha_zmod : (a : ZMod r) ^ (n - 1) = 1 := by
    have h1 : a ^ (n - 1) ≡ 1 [MOD n] := by
      change a ^ (n - 1) % n = 1 % n
      rw [ha_mod_n, Nat.mod_eq_of_lt (by omega)]
    have h2 : a ^ (n - 1) ≡ 1 [MOD r] := h1.of_dvd hr_dvd
    have h3 : ((a ^ (n - 1) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) :=
      (ZMod.natCast_eq_natCast_iff _ _ r).mpr h2
    simpa using h3
  have ha_ne0 : (a : ZMod r) ≠ 0 := by
    intro hz
    rw [hz, zero_pow hn1_ne] at ha_zmod
    exact zero_ne_one ha_zmod
  have hd_dvd_n1 : orderOf (a : ZMod r) ∣ n - 1 := orderOf_dvd_of_pow_eq_one ha_zmod
  have hd_ne : orderOf (a : ZMod r) ≠ 0 := fun h0 => by
    rw [h0, zero_dvd_iff] at hd_dvd_n1
    exact hn1_ne hd_dvd_n1
  have hd_dvd_r1 : orderOf (a : ZMod r) ∣ r - 1 := by
    apply orderOf_dvd_of_pow_eq_one
    have hcard : Fintype.card (ZMod r) = r := ZMod.card r
    simpa [hcard] using ZMod.pow_card_sub_one_eq_one ha_ne0
  have hF_dvd_r1 : L.prod ∣ r - 1 := by
    rw [← Nat.factorization_le_iff_dvd hF_ne hr1_ne]
    intro q
    by_cases hq_zero : L.prod.factorization q = 0
    · omega
    · have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hq_zero)
      have hq_dvd_F : q ∣ L.prod := Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hq_zero)
      have hq_mem : q ∈ L := prime_dvd_list_prod hq_prime L hL hq_dvd_F
      have hq_dvd_n1 : q ∣ n - 1 := dvd_trans hq_dvd_F hF_dvd
      have hnot_pow : (a : ZMod r) ^ ((n - 1) / q) ≠ 1 := by
        intro h1
        set v := powMod a ((n - 1) / q) n
        have hv_eq : v = a ^ ((n - 1) / q) % n := powMod_eq a ((n - 1) / q) n (by omega)
        have hgcd1 : Nat.gcd (v - 1) n = 1 := hagcd q hq_mem
        have hv_ne0 : v ≠ 0 := by
          intro hv0
          rw [hv0] at hgcd1
          simp at hgcd1
          omega
        have hv_mod : v ≡ a ^ ((n - 1) / q) [MOD r] := by
          have : v ≡ a ^ ((n - 1) / q) [MOD n] := by
            change v % n = a ^ ((n - 1) / q) % n
            rw [hv_eq, Nat.mod_mod]
          exact this.of_dvd hr_dvd
        have hv_zmod : (v : ZMod r) = 1 := by
          have hcast := (ZMod.natCast_eq_natCast_iff _ _ r).mpr hv_mod
          simpa [h1] using hcast
        have hv1_zmod : ((v - 1 : ℕ) : ZMod r) = 0 := by
          rw [Nat.cast_sub (by omega : 1 ≤ v), Nat.cast_one, hv_zmod, sub_self]
        have hr_dvd_v1 : r ∣ v - 1 := (ZMod.natCast_eq_zero_iff (v - 1) r).mp hv1_zmod
        have hr_dvd_1 : r ∣ 1 := hgcd1 ▸ Nat.dvd_gcd hr_dvd_v1 hr_dvd
        exact absurd (Nat.le_of_dvd (by decide) hr_dvd_1) (by have := hr.two_le; omega)
      have hnot_dvd : ¬ orderOf (a : ZMod r) ∣ (n - 1) / q := fun hdiv =>
        hnot_pow (orderOf_dvd_iff_pow_eq_one.mp hdiv)
      have hfac_n1 : L.prod.factorization q ≤ (n - 1).factorization q :=
        (Nat.factorization_le_iff_dvd hF_ne hn1_ne).mpr hF_dvd q
      have hfac_d : (n - 1).factorization q ≤ (orderOf (a : ZMod r)).factorization q := by
        by_contra hlt
        push Not at hlt
        have hmul_dvd : orderOf (a : ZMod r) * q ∣ n - 1 := by
          rw [← Nat.factorization_le_iff_dvd (Nat.mul_ne_zero hd_ne hq_prime.ne_zero) hn1_ne]
          intro t
          rw [Nat.factorization_mul hd_ne hq_prime.ne_zero, Finsupp.add_apply,
            hq_prime.factorization]
          by_cases ht : t = q
          · subst ht
            simp only [Finsupp.single_eq_same]
            omega
          · rw [Finsupp.single_apply, if_neg (Ne.symm ht), add_zero]
            exact (Nat.factorization_le_iff_dvd hd_ne hn1_ne).mpr hd_dvd_n1 t
        exact hnot_dvd ((Nat.dvd_div_iff_mul_dvd hq_dvd_n1).mpr (by simpa [mul_comm] using hmul_dvd))
      have hfac_r1 : (orderOf (a : ZMod r)).factorization q ≤ (r - 1).factorization q :=
        (Nat.factorization_le_iff_dvd hd_ne hr1_ne).mpr hd_dvd_r1 q
      omega
  have hle : L.prod ≤ r - 1 := Nat.le_of_dvd (by omega) hF_dvd_r1
  omega

private lemma prime_599144041 : (599144041 : ℕ).Prime := by
  apply pocklington_list (a := 2) [16811, 11] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> decide +kernel

private lemma prime_185264483 : (185264483 : ℕ).Prime := by
  apply pocklington_list (a := 2) [51263] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq; norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq; decide +kernel

private lemma prime_183411838171 : (183411838171 : ℕ).Prime := by
  apply pocklington_list (a := 2) [185264483] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq; exact prime_185264483
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq; decide +kernel

private lemma prime_79165873 : (79165873 : ℕ).Prime := by
  apply pocklington_list (a := 2) [443, 73] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> decide +kernel

private lemma prime_13350691154467 : (13350691154467 : ℕ).Prime := by
  apply pocklington_list (a := 2) [79165873] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq; exact prime_79165873
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq; decide +kernel

private lemma prime_1344628210313298373 : (1344628210313298373 : ℕ).Prime := by
  apply pocklington_list (a := 2) [13350691154467] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq; exact prime_13350691154467
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq; decide +kernel

private def p129 : ℕ :=
  255555255522252255522525252255252255252525255522222255522255255777522222522255525522255252525522525522525252522255555522255522523

private lemma prime_p129 : p129.Prime := by
  apply pocklington_list (a := 6)
    [3, 7, 11, 11, 13, 23, 37, 67, 4093, 8779, 21649, 513239, 599144041, 183411838171, 1344628210313298373]
    (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_599144041
    · exact prime_183411838171
    · exact prime_1344628210313298373
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide +kernel

theorem OMA.solution : OMA.R_oeis_a069837_R1_H2_R1_H2_R1.H1 := by
  intro n _ hn
  subst hn
  refine ⟨p129, prime_p129, by decide +kernel, by decide +kernel⟩
