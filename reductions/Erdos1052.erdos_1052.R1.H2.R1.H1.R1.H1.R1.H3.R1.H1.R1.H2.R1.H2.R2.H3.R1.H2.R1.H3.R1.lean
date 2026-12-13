import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1
  (decrement_identity decrement_multiple_three)

/-- The first composite lies strictly below the top of its row. -/
def H1 : Prop :=
  ∀ t : ℕ, ∃ P : ℕ, ∀ p : ℕ, p.Prime → p ≠ 2 → 2^(8*2^t)+1 < p →
    ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ 3 < q) → ∀ k : ℕ,
    ((2^(8*2^t*p)+1)*(3^764+1)*∏ q ∈ S, (q+1)) ∣
      2^k*3^764*∏ q ∈ S, q →
    let d := 8*2^t
    let A := 2^d
    let C := (A^p+1)/(A+1)
    let B := (A^p+1)*(3^764+1)
    let m : ℕ := if p % 3 = 2 then 1 else 2
    (C.Prime ∧ (∀ r ∈ (A+1).primeFactors, 3 < r → ¬ r ∣ p+1) ∧
      ∃ e h : ℕ, e < m ∧ 0 < h ∧ h < d ∧
        (let D := (A^(p-2*e)+1)/(A+1)
         let V := (D-1)/2^h+1
         D.Prime ∧ D ∈ S ∧ ¬ V.Prime ∧ 2*V-1 ∈ S ∧
         ∃ r ∈ S, ∃ s ∈ S, r < s ∧ r*s ∣ V ∧ ¬ (r ∣ B) ∧ ¬ (s ∣ B))) →
    p ≤ P

/-- The first composite is a lower alternating quotient. -/
def H2 : Prop :=
  ∀ t : ℕ, ∃ P : ℕ, ∀ p : ℕ, p.Prime → p ≠ 2 → 2^(8*2^t)+1 < p →
    ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ 3 < q) → ∀ k : ℕ,
    ((2^(8*2^t*p)+1)*(3^764+1)*∏ q ∈ S, (q+1)) ∣
      2^k*3^764*∏ q ∈ S, q →
    let A := 2^(8*2^t)
    let C := (A^p+1)/(A+1)
    let B := (A^p+1)*(3^764+1)
    let m : ℕ := if p % 3 = 2 then 1 else 2
    (C.Prime ∧ (∀ r ∈ (A+1).primeFactors, 3 < r → ¬ r ∣ p+1) ∧
      ∃ e : ℕ, 0 < e ∧ e ≤ m ∧
        (let D := (A^(p-2*e)+1)/(A+1)
         ¬ D.Prime ∧ 2*A*D-1 ∈ S ∧
         ∃ r ∈ S, ∃ s ∈ S, r < s ∧ r*s ∣ D ∧ ¬ (r ∣ B) ∧ ¬ (s ∣ B))) →
    p ≤ P

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1.H3 := by
  classical
  intro one two t
  obtain ⟨P₁, bound₁⟩ := one t
  obtain ⟨P₂, bound₂⟩ := two t
  refine ⟨max P₁ P₂, ?_⟩
  intro p pp pne above S ps k fit d A C Q w j
  rintro ⟨cPrime, exclusions, b, i, hb, _near, hi, hid, bad,
    ⟨q, hq, qshift⟩, rows, blocks, r, hr, s, hs, hrs, pair⟩
  have d8 : 8 ≤ d := by
    dsimp only [d]
    have := Nat.two_pow_pos t
    omega
  have a16 : 16 ≤ A := by
    change 2^4 ≤ 2^d
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have large : A+1 < p := above
  have pj : p = 2*j+1 := by
    obtain ⟨u, hu⟩ := pp.odd_of_ne_two pne
    dsimp only [j]
    omega
  have rem_ne : p % 3 ≠ 0 := by
    intro hz
    have pd : 3 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr hz
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp pd
    omega
  have rem : p % 3 = 1 ∨ p % 3 = 2 := by omega
  let m : ℕ := if p % 3 = 2 then 1 else 2
  have m_le : m ≤ 2 := by
    dsimp only [m]
    split <;> omega
  have cutoff_residue : (2*(j-m)+1) % 3 = 0 := by
    rcases rem with h | h
    · have hm : m = 2 := by simp [m, h]
      omega
    · have hm : m = 1 := by simp [m, h]
      omega
  let u := (j-m-1)/3
  have cutoff_index : j-m = 3*u+1 := by
    dsimp only [u]
    omega
  have u_pos : 0 < u := by omega
  have top (n : ℕ) : Q (n+1) = w n d :=
    decrement_identity (by omega : 2 ≤ A) n
  have cutoff_composite : ¬ (Q (j-m)).Prime := by
    rw [cutoff_index]
    exact decrement_multiple_three (by omega : 2 ≤ A) u u_pos
  let c := j-m-1
  have c_index : c+1 = j-m := by
    dsimp only [c]
    omega
  have c_bad : ¬ (w c d).Prime := by
    rw [← top c, c_index]
    exact cutoff_composite
  have cb : c ≤ b := by
    by_contra! h
    exact c_bad (blocks c h (by omega) d (by omega) le_rfl).1
  let e := j-(b+1)
  have e_eq : e = j-(b+1) := rfl
  have em : e ≤ m := by omega
  have exponent : p-2*e = 2*(b+1)+1 := by omega
  let D := (A^(p-2*e)+1)/(A+1)
  have D_row : D = Q (b+1) := by
    dsimp only [D, Q]
    rw [exponent]

  let B := (A^p+1)*(3^764+1)
  let M := ∏ x ∈ S, (x+1)
  let R := ∏ x ∈ S, x
  have full : B*M ∣ 2^k*3^764*R := by
    simpa only [B, M, R, A, d, pow_mul] using fit
  have squarefree_R : Squarefree R := by
    dsimp only [R]
    exact Finset.squarefree_prod_of_pairwise_isCoprime
      (fun x hx y hy ne => Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (ps x hx).1 (ps y hy).1).mpr ne))
      (fun x hx => (ps x hx).1.prime.squarefree)
  have shift_div : w b i ∣ M :=
    qshift.trans (Finset.dvd_prod_of_mem (fun x : ℕ => x+1) hq)
  have no_seed (x : ℕ) (hx : x ∈ S) (hxw : x ∣ w b i) : ¬ (x ∣ B) := by
    obtain ⟨xp, x3⟩ := ps x hx
    have cop₂ : x.Coprime 2 := (Nat.coprime_primes xp Nat.prime_two).mpr (by omega)
    have cop₃ : x.Coprime 3 := (Nat.coprime_primes xp Nat.prime_three).mpr (by omega)
    have cop : x.Coprime (2^k*3^764) := (cop₂.pow_right k).mul_right (cop₃.pow_right 764)
    intro xB
    have hsq : x^2 ∣ 2^k*3^764*R := by
      simpa only [sq] using (Nat.mul_dvd_mul xB (hxw.trans shift_div)).trans full
    have hit := (cop.pow_left 2).dvd_of_dvd_mul_left hsq
    exact (Nat.squarefree_iff_prime_squarefree.mp squarefree_R x xp)
      (by simpa only [sq] using hit)
  have avoid_r := no_seed r hr ((dvd_mul_right r s).trans pair)
  have avoid_s := no_seed s hs ((dvd_mul_left s r).trans pair)

  by_cases itop : i = d
  · have is_D : w b i = D := by rw [itop, ← top b, ← D_row]
    have bad_D : ¬ D.Prime := by simpa only [is_D] using bad
    have e_pos : 0 < e := by
      by_contra! hz
      have bj : b+1 = j := by omega
      apply bad_D
      rw [D_row, bj]
      simpa only [C, Q, pj] using cPrime
    have D_pos : 0 < D := by
      rw [← is_D]
      dsimp only [w]
      omega
    have bottom : w (b+1) 1 = 2*A*D-1 := by
      have pos := Nat.mul_pos (show 0 < A by omega) D_pos
      dsimp only [w]
      rw [← D_row, pow_one, Nat.mul_assoc] <;> omega
    have member : 2*A*D-1 ∈ S := by
      rw [← bottom]
      exact (blocks (b+1) (by omega) (by omega) 1 le_rfl (by omega)).2
    have pair_D : r*s ∣ D := by simpa only [is_D] using pair
    have cap : p ≤ P₂ := bound₂ p pp pne above S ps k fit
      ⟨cPrime, exclusions, e, e_pos, em, bad_D, member,
        r, hr, s, hs, hrs, pair_D, avoid_r, avoid_s⟩
    exact cap.trans (le_max_right P₁ P₂)
  · have i_lt : i < d := by omega
    have e_lt : e < m := by
      by_contra! h
      have bc : b = c := by omega
      apply c_bad
      rw [← bc]
      exact (rows d i_lt le_rfl).1
    let h := d-i
    have h_pos : 0 < h := by dsimp only [h]; omega
    have h_lt : h < d := by dsimp only [h]; omega
    have h_sum : h+i = d := by dsimp only [h]; omega
    let V := (D-1)/2^h+1
    have prime_D : D.Prime ∧ D ∈ S := by
      rw [D_row, top b]
      exact rows d i_lt le_rfl
    have D_form : D = 2^h*(w b i-1)+1 := by
      have lower : w b i-1 = 2^i*(A*Q b-1) := by
        dsimp only [w]
        omega
      rw [D_row, top b, lower]
      change 2^d*(A*Q b-1)+1 = 2^h*(2^i*(A*Q b-1))+1
      rw [← mul_assoc, ← pow_add, h_sum]
    have V_eq : V = w b i := by
      have minus : D-1 = 2^h*(w b i-1) := by omega
      have dvd : (2:ℕ)^h ∣ D-1 := ⟨w b i-1, minus⟩
      have times : 2^h*((D-1)/2^h) = D-1 := Nat.mul_div_cancel' dvd
      have div : (D-1)/2^h = w b i-1 :=
        mul_left_cancel₀ (show (2:ℕ)^h ≠ 0 by positivity) (times.trans minus)
      have pos : 0 < w b i := by dsimp only [w]; omega
      dsimp only [V]
      rw [div] <;> omega
    have step : w b (i+1)+1 = 2*w b i := by
      dsimp only [w]
      rw [pow_succ]
      ring
    have next_eq : 2*V-1 = w b (i+1) := by rw [V_eq] <;> omega
    have member : 2*V-1 ∈ S := by
      rw [next_eq]
      exact (rows (i+1) (by omega) (by omega)).2
    have bad_V : ¬ V.Prime := by simpa only [V_eq] using bad
    have pair_V : r*s ∣ V := by simpa only [V_eq] using pair
    have cap : p ≤ P₁ := bound₁ p pp pne above S ps k fit
      ⟨cPrime, exclusions, e, h, e_lt, h_pos, h_lt, prime_D.1, prime_D.2,
        bad_V, member, r, hr, s, hs, hrs, pair_V, avoid_r, avoid_s⟩
    exact cap.trans (le_max_left P₁ P₂)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1
