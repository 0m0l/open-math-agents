import OMAReductions.R_OeisA5153_conjecture_R1_H2_R2

/-!
A least-prime criterion for practical differences. For d = 2^k with
d²/4 ≤ n < d², take a prime p below d²/4 congruent to n modulo d.
The difference is a multiple of d smaller than d² and hence practical.
The binary subset lemma is adapted from AlfredMelson's R1.H2.R1.
-/

namespace OMA.R_OeisA5153_conjecture_R1_H2_R2_H2_R1
open Finset

def H1 : Prop := ∀ k r : ℕ, 12 ≤ k → r < 2^k → r % 4 = 1 →
  ∃ p : ℕ, p.Prime ∧ p % 2^k = r ∧ 4*p < (2^k)^2

def H2 : Prop := ∀ k r : ℕ, 12 ≤ k → r < 2^k → r % 4 = 3 →
  ∃ p : ℕ, p.Prime ∧ p % 2^k = r ∧ 4*p < (2^k)^2

section Proof
private theorem binary (k x : ℕ) (hx : x < 2^(k+1)) :
    x ∈ subsetSums ((2^k : ℕ).divisors : Set ℕ) := by
  induction k generalizing x with
  | zero =>
    interval_cases x <;> first | exact zero_mem_subsetSums _ | exact ⟨{1}, by simp, by simp⟩
  | succ k ih =>
    have hp : 0 < 2^k := by positivity
    let t := 2^(k+1)
    have ht : 0<t := by dsimp [t]; positivity
    have lift : (((2^k : ℕ).divisors : Finset ℕ) : Set ℕ) ⊆ (t.divisors : Set ℕ) := by
      intro i hi
      exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hi).1.trans (by dsimp [t]; exact pow_dvd_pow _ (by omega)),ht.ne'⟩
    by_cases low : x < t
    · exact subsetSums_mono lift (ih x low)
    · rw [pow_succ] at hx
      obtain ⟨B,hB,hx'⟩ := ih (x-t) (by change x < t*2 at hx; omega)
      have out : t ∉ B := by
        intro h
        have hle := Nat.le_of_dvd hp (Nat.mem_divisors.mp (hB h)).1
        dsimp [t] at hle
        rw [pow_succ] at hle
        omega
      refine ⟨insert t B, ?_, ?_⟩
      · rw [coe_insert,Set.insert_subset_iff]
        exact ⟨Nat.mem_divisors_self _ ht.ne', hB.trans lift⟩
      · rw [sum_insert out, ← hx']; omega


private theorem multiple (k m : ℕ) (hm : 0 < m) (hle : m ≤ 2^k) :
    OeisA5153.A (m*2^k) := by
  have hd : 0 < (2:ℕ)^k := by positivity
  have nz : 0 < m*2^k := by positivity
  refine ⟨nz, ?_⟩
  intro x hx
  have div : x/m ≤ 2^k := (Nat.div_le_div_right hx).trans (by rw [Nat.mul_div_cancel_left _ hm])
  obtain ⟨A,hA,ha⟩ := binary k (x%m) (by rw [pow_succ]; have := Nat.mod_lt x hm; omega)
  obtain ⟨B,hB,hb⟩ := binary k (x/m) (by rw [pow_succ]; omega)
  let T := B.image (m*·)
  have inj : Set.InjOn (m*·) (B : Set ℕ) := fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hm h
  have dis : Disjoint A T := by
    rw [Finset.disjoint_left]
    intro i hi ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    have hjp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (hB hj)).1 hd
    have hsmall : m*j ≤ x%m := by
      rw [ha]
      exact single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hi
    exact (Nat.not_le_of_lt (Nat.mod_lt x hm)) ((Nat.le_mul_of_pos_right m hjp).trans hsmall)
  refine ⟨A ∪ T, ?_, ?_⟩
  · intro i hi
    rcases mem_union.mp hi with h|h
    · exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp (hA h)).1.trans (dvd_mul_left ..),nz.ne'⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp (hB hj)).1,nz.ne'⟩
  · rw [sum_union dis, show (∑ i ∈ T,i) = m*(x/m) by dsimp [T]; rw [sum_image inj, ← Finset.mul_sum, ← hb]]
    rw [← ha, Nat.mod_add_div]

-- Trial division verifier adapted from oeis-a033919.R1.H1.R1.
private def trialPrime (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range' 2 (p.sqrt - 1)).all (fun d => p % d != 0)

private theorem trialPrime_sound {p : ℕ} (hp : trialPrime p = true) : p.Prime := by
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hp
  refine Nat.prime_def_le_sqrt.mpr ⟨hp.1, fun d h₂ hroot hd => ?_⟩
  have hm : d ∈ List.range' 2 (p.sqrt - 1) := List.mem_range'_1.mpr (by omega)
  simpa [Nat.mod_eq_zero_of_dvd hd] using hp.2 d hm

/- Check divisibility only by primes below the fixed square-root bound of the small search. -/
private def smallDivisors : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37,
  41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
  97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
  157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
  283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
  367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
  439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
  509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593,
  599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
  661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743,
  751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827,
  829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911,
  919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997,
  1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069,
  1087, 1091, 1093, 1097]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem smallDivisors_sorted : smallDivisors.Pairwise (· ≤ ·) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem smallDivisors_complete :
    ((List.range' 2 1099).all fun d => !trialPrime d || smallDivisors.contains d) = true := by
  decide +kernel

private theorem mem_smallDivisors {d : ℕ} (hd : d.Prime) (hle : d ≤ 1100) :
    d ∈ smallDivisors := by
  have htrial : trialPrime d = true := by
    simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨hd.two_le, fun q hq => ?_⟩
    have hq' := List.mem_range'_1.mp hq
    have h₂ := hd.two_le
    have hroot : q ≤ d.sqrt := by omega
    have hnp : ¬ q ∣ d := (Nat.prime_def_le_sqrt.mp hd).2 q (by omega) hroot
    have hne : d % q ≠ 0 := mt Nat.dvd_of_mod_eq_zero hnp
    exact bne_iff_ne.mpr hne
  have hm : d ∈ List.range' 2 1099 := List.mem_range'_1.mpr ⟨hd.two_le, by omega⟩
  have h := List.all_eq_true.mp smallDivisors_complete d hm
  simpa [htrial, List.contains_iff_mem] using h

private def testDivisors (n : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => if n < d * d then true else n % d != 0 && testDivisors n ds

private theorem testDivisors_sound {n d : ℕ} {ds : List ℕ}
    (hs : ds.Pairwise (· ≤ ·)) (ht : testDivisors n ds = true) (hd : d ∈ ds)
    (hle : d * d ≤ n) : n % d ≠ 0 := by
  induction ds with
  | nil => simp at hd
  | cons a ds ih =>
    obtain ⟨hs₁, hs₂⟩ := List.pairwise_cons.mp hs
    have hal : a ≤ d := by
      rcases List.mem_cons.mp hd with rfl | hm
      · exact le_rfl
      · exact hs₁ d hm
    have ha : a * a ≤ n := (Nat.mul_le_mul hal hal).trans hle
    simp only [testDivisors, if_neg (not_lt_of_ge ha), Bool.and_eq_true, bne_iff_ne] at ht
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ht.1
    · exact ih hs₂ ht.2 hd

private def fastTrialPrime (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n ≤ 1210000) && testDivisors n smallDivisors

private theorem fastTrialPrime_sound {n : ℕ} (h : fastTrialPrime n = true) : n.Prime := by
  simp only [fastTrialPrime, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hn
  have hprime : n.minFac.Prime := Nat.minFac_prime (by have := h.1.1; omega)
  have hsq := Nat.minFac_sq_le_self (by have := h.1.1; omega) hn
  have hle : n.minFac ≤ 1100 := by
    by_contra! hlarge
    have hbig := Nat.mul_le_mul (Nat.succ_le_of_lt hlarge) (Nat.succ_le_of_lt hlarge)
    change 1212201 ≤ n.minFac * n.minFac at hbig
    have hu : n.minFac * n.minFac ≤ 1210000 := by simpa only [pow_two] using hsq.trans h.1.2
    omega
  have hd := testDivisors_sound smallDivisors_sorted h.2 (mem_smallDivisors hprime hle)
    (by simpa only [pow_two] using hsq)
  exact hd (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

private def test (d : ℕ) : Bool :=
  (List.range (d/2)).all fun i => (List.range 32).any fun j =>
    fastTrialPrime (2*i+1+d*j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private lemma verified7 : test (2^7) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private lemma verified8 : test (2^8) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private lemma verified9 : test (2^9) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private lemma verified10 : test (2^10) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private lemma verified11 : test (2^11) = true := by decide +kernel


private lemma small (k r : ℕ) (hk : 7 ≤ k) (h : k < 12) (hr : r < 2^k) (ho : Odd r) :
    ∃ p : ℕ, p.Prime ∧ p % 2^k = r ∧ 4*p < (2^k)^2 := by
  have ht : test (2^k) = true := by
    interval_cases k
    · exact verified7
    · exact verified8
    · exact verified9
    · exact verified10
    · exact verified11
  have hd : 128 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  obtain ⟨i,rfl⟩ := ho
  have hi := List.all_eq_true.mp ht i (List.mem_range.mpr (by omega))
  obtain ⟨j,hj,hp⟩ := List.any_eq_true.mp hi
  have hj' := List.mem_range.mp hj
  refine ⟨2*i+1+2^k*j, fastTrialPrime_sound hp, ?_, ?_⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  · nlinarith [Nat.mul_le_mul_left (2^k) (show j ≤ 31 by omega)]

theorem main : H1 → H2 → OMA.R_OeisA5153_conjecture_R1_H2_R2.H2 := by
  intro one three n _ hn _ hn'
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near (show 1 ≤ n by omega) (show 1 < (4:ℕ) by decide)
  let k := j+1
  let d := 2^k
  have hk : 7 ≤ k := by
    by_contra! h
    have hu := Nat.pow_le_pow_right (by decide : 0 < 4) (show j+1 ≤ 6 by unfold k at h; omega)
    omega
  have he : d^2 = 4^(j+1) := by unfold d k; rw [← pow_mul, mul_comm (j+1), pow_mul]; norm_num
  have low : d^2 ≤ 4*n := by rw [he,pow_succ]; omega
  have high : n < d^2 := by rw [he]; exact hj'
  have hd : 0 < d := by unfold d; positivity
  have hr := Nat.mod_lt n hd
  have hodd : Odd (n%d) := by
    rw [Nat.odd_iff, Nat.mod_mod_of_dvd _ (show 2 ∣ d by unfold d; exact dvd_pow_self _ (by omega))]
    exact Nat.odd_iff.mp hn
  obtain ⟨p,hp,heq,hbound⟩ : ∃ p : ℕ, p.Prime ∧ p % d = n % d ∧ 4*p < d^2 := by
    by_cases h : k < 12
    · exact small k _ hk h hr hodd
    obtain ⟨b,hb⟩ := hodd
    by_cases h1 : n%d%4 = 1
    · exact one k _ (by omega) hr h1
    · exact three k _ (by omega) hr (by omega)
  have hpn : p < n := by omega
  obtain ⟨m,hm⟩ := (Nat.modEq_iff_dvd' hpn.le).mp (show p ≡ n [MOD d] from heq)
  have hm0 : 0 < m := by by_contra! h; simp [show m = 0 by omega] at hm; omega
  have hm1 : m ≤ d := by
    apply le_of_mul_le_mul_left _ hd
    rw [← hm, ← sq]
    omega
  refine ⟨p,m*d,hp,multiple k m hm0 hm1,?_⟩
  rw [mul_comm m, ← hm]
  omega

end Proof
end OMA.R_OeisA5153_conjecture_R1_H2_R2_H2_R1
