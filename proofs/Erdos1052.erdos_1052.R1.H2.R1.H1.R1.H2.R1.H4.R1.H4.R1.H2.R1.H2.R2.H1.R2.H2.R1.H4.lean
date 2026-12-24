import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R2_H2_R1

-- Credit: @NathanNT
open Finset

namespace OutsideSuccessor

-- q + 1 is 2 modulo 32 and 3. It cannot be 1 modulo 5.
-- After the prime support is known, the only unbounded exponent
-- is that of z. Both possible z have eighth power 1 modulo 480.
private lemma residue {q z u e i j k : ℕ}
    (zu : (z = 41 ∧ u = 1303) ∨ (z = 53 ∧ u = 421))
    (h32 : (q+1)%32 = 2) (h3 : (q+1)%3 = 2) (h5 : (q+1)%5 ≠ 1)
    (hi : i ≤ 1) (hj : j ≤ 1) (hk : k ≤ 1) (pos : 0 < i+j+k)
    (he : q+1 = 2 * z^e * (13^i * (127^j * u^k))) : False := by
  have period : z^8 ≡ 1 [MOD 480] := by
    rcases zu with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have reduce : z^e ≡ z^(e%8) [MOD 480] := by
    have d := (period.pow (e/8)).mul_left (z^(e%8))
    rwa [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at d
  let v := 2 * z^(e%8) * (13^i * (127^j * u^k))
  have modv : q+1 ≡ v [MOD 480] := by
    rw [he]
    exact (reduce.mul_left 2).mul_right _
  have eq32 : (q+1)%32 = v%32 := modv.of_dvd (by decide)
  have eq3 : (q+1)%3 = v%3 := modv.of_dvd (by decide)
  have eq5 : (q+1)%5 = v%5 := modv.of_dvd (by decide)
  have check : ∀ (b : Fin 8) (x y w : Fin 2), 0 < x.val + y.val + w.val →
      let m := 2 * z^b.val * (13^x.val * (127^y.val * u^w.val))
      m%32 = 2 → m%3 = 2 → m%5 = 1 := by
    rcases zu with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
  exact h5 (eq5.trans (check ⟨e%8, Nat.mod_lt _ (by decide)⟩
    ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨k,by omega⟩ pos (eq32.symm.trans h32) (eq3.symm.trans h3)))

private lemma only_core {q z u : ℕ}
    (zu : (z = 41 ∧ u = 1303) ∨ (z = 53 ∧ u = 421))
    (qp : q.Prime) (qbig : 5 < q) (cong : 64 ∣ q-1) (three : ¬ 3 ∣ q+1)
    (nosq : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ z → ¬ r*r ∣ q+1)
    (support : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ z → r ∣ q+1 → r = 13 ∨ r = 127 ∨ r = u)
    (some_r : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ q+1) : False := by
  have nz : q+1 ≠ 0 := by omega
  have indiv (r : ℕ) (lo : 1 < r) (lt : r < q) : ¬ r ∣ q :=
    fun d => lt.ne ((Nat.dvd_prime qp).mp d |>.resolve_left lo.ne')
  have d3 := indiv 3 (by decide) (by omega)
  have d5 := indiv 5 (by decide) qbig
  have one (r : ℕ) (pr : r.Prime) (r2 : r ≠ 2) (rz : r ≠ z) :
      (q+1).factorization r ≤ 1 := by
    have h := nosq r pr r2 rz
    rw [← sq, pr.pow_dvd_iff_le_factorization nz] at h
    omega
  have two : (q+1).factorization 2 = 1 := by
    have lo : 2^1 ∣ q+1 := by omega
    have hi : ¬ 2^2 ∣ q+1 := by omega
    rw [Nat.prime_two.pow_dvd_iff_le_factorization nz] at lo hi
    omega
  have up : u.Prime := by rcases zu with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num
  have sub : (q+1).primeFactors ⊆ ({2,z,13,127,u} : Finset ℕ) := by
    intro r hr
    obtain ⟨pr,dr,_⟩ := Nat.mem_primeFactors.mp hr
    simp only [mem_insert, mem_singleton]
    exact or_iff_not_imp_left.mpr fun r2 => or_iff_not_imp_left.mpr fun rz =>
      support r pr r2 rz dr
  have prod : q+1 = ∏ r ∈ ({2,z,13,127,u} : Finset ℕ), r^((q+1).factorization r) := by
    calc
      _ = ∏ r ∈ (q+1).primeFactors, r^((q+1).factorization r) :=
        (Nat.prod_factorization_pow_eq_self nz).symm
      _ = _ := Finset.prod_subset sub fun r _ hr => by
        have hn : (q+1).factorization r = 0 := by
          simpa only [Finsupp.notMem_support_iff] using
            (show r ∉ (q+1).factorization.support from hr)
        rw [hn,pow_zero]
  have pos : 0 < (q+1).factorization 13 + (q+1).factorization 127 +
      (q+1).factorization u := by
    obtain ⟨r, pr, r2, rz, dr⟩ := some_r
    have rp := pr.factorization_pos_of_dvd nz dr
    rcases support r pr r2 rz dr with rfl | rfl | rfl <;> omega
  refine residue (e := (q+1).factorization z) zu (q := q) (by omega) (by omega) (by omega)
    (one 13 (by norm_num) (by decide) (by omega))
    (one 127 (by norm_num) (by decide) (by omega))
    (one u up (by omega) (by omega)) pos ?_
  rcases zu with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simpa [prod_insert, two, mul_assoc] using prod

end OutsideSuccessor

open OutsideSuccessor
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_prime_pow facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

-- We use the donor congruence and simple-prime criterion from the
-- ancestor SuccessorSieve, and the supplier uniqueness in facts.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R2_H2_R1.H4 := by
  intro n z h zs unique he hm C hc mixed q qp q2 qd
  have hz : z.Prime := by rcases zs with rfl | rfl <;> norm_num
  have cong : 64 ∣ q-1 := SuccessorSieve.donor_congruence (t := 5) he qp q2 qd
  have qmin := qp.two_le
  have qbig : 64 < q := by omega
  have qz : q ≠ z := by omega
  have child (r : ℕ) (pr : r.Prime) (r2 : r ≠ 2) (rz : r ≠ z) (dr : r ∣ q+1) :=
    SuccessorSieve.reaches_simple h hz (by omega) unique hm qp (by omega) qd pr r2 rz dr
  have three : ¬ 3 ∣ q+1 := by
    intro dr
    have := (child 3 (by decide) (by decide) (by omega) dr).1
    omega
  obtain ⟨hzn,hs⟩ := simple_of_unique_repeated h.2.ne' unique
  have zpf := Nat.mem_primeFactors.mpr ⟨hz,hzn,h.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h zpf (by omega) hs
  obtain ⟨_,_,single,_,_,nosq,root,_⟩ := facts hP (prime_dvd_prime_pow hz) E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  have mem : q ∈ P :=
    root q qp q2 (by simpa using qz) (by simpa [add_comm] using qd)
  have simple (r : ℕ) (rp : r.Prime) (r2 : r ≠ 2) (rz : r ≠ z) : ¬ r*r ∣ q+1 :=
    nosq r rp r2 (by simpa using rz) q mem
  -- Another member b of the core already accounts for this prime.
  have used (r b : ℕ) (rp : r.Prime) (r2 : r ≠ 2) (rz : r ≠ z)
      (bp : b.Prime) (b2 : b ≠ 2) (bz : b ≠ z)
      (bc : b ∈ C) (bq : b ≠ q) (db : r ∣ b+1) : ¬ r ∣ q+1 := by
    have mb : b ∈ P := mem_filter.mpr ⟨mem_erase.mpr
      ⟨b2, Nat.mem_primeFactors.mpr ⟨bp, hc b bc, h.2.ne'⟩⟩, by simpa using bz⟩
    exact fun d => bq (single r rp r2 (by simpa using rz) b mb q mem db d)
  have no7 := used 7 13 (by decide) (by decide) (by omega)
    (by decide) (by decide) (by omega) (by rcases zs with rfl | rfl <;> simp [C]) (by omega) (by decide)
  by_contra outside
  let u := if z = 41 then 1303 else 421
  have zu : (z = 41 ∧ u = 1303) ∨ (z = 53 ∧ u = 421) := by
    rcases zs with rfl | rfl <;> simp [u]
  refine only_core zu qp (by omega) cong three simple ?_ ?_
  · intro r pr r2 rz dr
    obtain ⟨r7,rn,re⟩ := child r pr r2 rz dr
    have rq : r < q := by
      have twice : 2*r ∣ q+1 :=
        (pr.odd_of_ne_two r2).coprime_two_left.mul_dvd_of_dvd_of_dvd (by omega) dr
      have := Nat.le_of_dvd (by omega : 0 < q+1) twice
      omega
    have rc : r ∈ C := by
      by_contra away
      exact outside ⟨r, pr, r7, rz, dr, rq, rn, re, away⟩
    have nr7 : r ≠ 7 := by rintro rfl; exact no7 dr
    rcases zs with rfl | rfl
    · have no163 := used 163 1303 (by norm_num) (by decide) (by decide)
        (by norm_num) (by decide) (by decide) (by simp [C]) (by omega) (by decide)
      have nr : r ≠ 163 := by rintro rfl; exact no163 dr
      simpa [C,u,nr7,nr] using rc
    · have no211 := used 211 421 (by norm_num) (by decide) (by decide)
        (by norm_num) (by decide) (by decide) (by simp [C]) (by omega) (by decide)
      have nr : r ≠ 211 := by rintro rfl; exact no211 dr
      simpa [C,u,nr7,nr] using rc
  · obtain ⟨r,pr,r7,rz,dr,_⟩ := mixed q qp q2 qd
    exact ⟨r,pr,by omega,rz,dr⟩
