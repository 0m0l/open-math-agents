import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1_H1_R1

/-!
# The even-exponent case at the odd core 225

The unitary product and the forced primes 13 and 7 reduce the balance to
`32 (2^a+1) ∏ (p+1) = 45 · 2^a ∏ p` on the remaining squarefree support.
A terminal prime has no support prime dividing its successor. At most two
terminal primes have a successor with nontrivial odd part. The other terminal
primes are Mersenne primes. Graham's product estimate, sharpened at 11,
bounds the residual abundance by 7/5. The balance then forces 2^a ≤ 224.

The method of bounding the product along prime chains is from S. W. Graham,
*Unitary perfect numbers with squarefree odd part* (1989), pp. 317–322.
The doubling-tail lemma is by @adammcarter in the proof of Erdos1052.erdos_1052.R1.H1,
also reproduced in @usjpin's Erdos1052.erdos_1052.R2.H2.R2.H2.R2.H1.R2.H3.R1.
The residue witness follows Erdos1052.erdos_1052.R8.H2.R1 by @TheBarLab.
-/

-- Credit: @mstefanec77
open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1_H1_R1_H2_R2

private theorem mem_of_prime_dvd {q : ℕ} {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime)
    (hq : q.Prime) (hd : q ∣ ∏ p ∈ S, p) : q ∈ S := by
  obtain ⟨p, hpS, hqp⟩ := (hq.prime.dvd_finsetProd_iff id).mp hd
  exact (Nat.prime_dvd_prime_iff_eq hq (hp p hpS)).mp hqp ▸ hpS

private theorem small_outside {q a c : ℕ} (hq : q.Prime) (h2 : ¬ q ∣ 2) (hc : ¬ q ∣ c) :
    ¬ q ∣ 2^a*c := fun h => h2 (hq.dvd_of_dvd_pow ((hq.dvd_mul.mp h).resolve_right hc))

private theorem cancel_forced {a : ℕ} {S : Finset ℕ} (ha : 0 < a)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*225)
    (bal : (2^a+1)*260*(∏ p ∈ S, (p+1)) = (2*(2^a*225)) * ∏ p ∈ S, p) :
    let V := S \ {7,13}
    (∀ p ∈ V, p.Prime) ∧ (∀ p ∈ V, 11 ≤ p) ∧ 13 ∉ V ∧
    32*(2^a+1)*(∏ p ∈ V, (p+1)) = (2^a*45)*(∏ p ∈ V, p) := by
  classical
  have primeS : ∀ p ∈ S, p.Prime := fun p h => (hp p h).1
  have force {q : ℕ} (hq : q.Prime) (h2 : ¬ q ∣ 2) (hc : ¬ q ∣ 225)
      (hd : q ∣ (2^a+1)*260*(∏ p ∈ S, (p+1))) : q ∈ S := by
    rw [bal] at hd
    have hout : ¬q ∣ 2*(2^a*225) := fun h =>
      small_outside hq h2 hc ((hq.dvd_mul.mp h).resolve_left h2)
    exact mem_of_prime_dvd primeS hq ((hq.dvd_mul.mp hd).resolve_left hout)
  have h13 : 13 ∈ S := force (by decide) (by decide) (by decide)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 13 ∣ 260) _) _)
  have h7 : 7 ∈ S := force (by decide) (by decide) (by decide)
    (dvd_mul_of_dvd_right ((show 7 ∣ 13 + 1 by decide).trans
      (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) h13)) _)
  have hsub : ({7,13} : Finset ℕ) ⊆ S := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro h7 h13
  refine ⟨fun p h => primeS p (Finset.mem_sdiff.mp h).1, ?_, by simp, ?_⟩
  · intro p h
    obtain ⟨hpS, hnot⟩ := Finset.mem_sdiff.mp h
    have pr := primeS p hpS
    have hout := (hp p hpS).2
    have htwo : 2 ∣ 2^a*225 := dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _
    have h3 : 3 ∣ 2^a*225 := dvd_mul_of_dvd_right (by decide : 3 ∣ 225) _
    have h5 : 5 ∣ 2^a*225 := dvd_mul_of_dvd_right (by decide : 5 ∣ 225) _
    have ne2 : p ≠ 2 := fun e => hout (e ▸ htwo)
    have ne3 : p ≠ 3 := fun e => hout (e ▸ h3)
    have ne5 : p ≠ 5 := fun e => hout (e ▸ h5)
    have ne7 : p ≠ 7 := fun e => hnot (e ▸ (by simp))
    by_contra! hsmall
    interval_cases p <;> contradiction
  · rw [← Finset.prod_sdiff (f := fun p : ℕ => p+1) hsub,
        ← Finset.prod_sdiff (f := fun p : ℕ => p) hsub] at bal
    norm_num [Finset.prod_insert] at bal
    nlinarith only [bal]

private theorem squarefree_support {V : Finset ℕ} (hp : ∀ p ∈ V, p.Prime) :
    Squarefree (∏ p ∈ V, p) := by
  exact Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p h q k hne => Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp p h) (hp q k)).mpr hne))
    (fun p h => (hp p h).squarefree)

/-- Two distinct support primes cannot both have successors divisible by the same support prime. -/
private theorem unique_parent {a : ℕ} {V : Finset ℕ}
    (vprime : ∀ p ∈ V, p.Prime) (vlo : ∀ p ∈ V, 11 ≤ p)
    (vbal : 32*(2^a+1)*(∏ p ∈ V, (p+1)) = (2^a*45)*(∏ p ∈ V, p))
    {q x y : ℕ} (hq : q ∈ V) (hx : x ∈ V) (hy : y ∈ V)
    (hxq : q ∣ x+1) (hyq : q ∣ y+1) : x = y := by
  by_contra hne
  have hp := vprime q hq
  have hlo := vlo q hq
  have hn2 : ¬q ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hn45 : ¬ q ∣ 45 := by
    intro h
    rw [show (45:ℕ) = 3^2*5 by decide] at h
    rcases hp.dvd_mul.mp h with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow h); omega
    · have := Nat.le_of_dvd (by decide : 0 < 5) h; omega
  have hxy : ({x,y} : Finset ℕ) ⊆ V := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hx hy
  have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p+1) hxy
  have hsq := (mul_dvd_mul hxq hyq).trans (by simpa [hne] using hprod :
    (x+1)*(y+1) ∣ ∏ p ∈ V, (p+1))
  have he := dvd_mul_of_dvd_right hsq (32*(2^a+1))
  rw [vbal] at he
  have hcop := (hp.coprime_iff_not_dvd.mpr (small_outside hp hn2 hn45 (a := a))).mul_left
    (hp.coprime_iff_not_dvd.mpr (small_outside hp hn2 hn45 (a := a)))
  exact Nat.squarefree_iff_prime_squarefree.mp (squarefree_support vprime) q hp
    (hcop.dvd_of_dvd_mul_left he)

private theorem seed_mod_three {a : ℕ} (heven : Even a) : (2^a+1) % 3 = 2 := by
  obtain ⟨k, hk⟩ := heven
  have h : (2:ℕ)^(2*k) ≡ 1 [MOD 3] := by
    rw [pow_mul]
    simpa only [one_pow] using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow k
  rw [show a = 2*k by omega]
  exact (h.add_right 1).trans (by decide : 1+1 ≡ 2 [MOD 3])

private theorem exists_prime_two_mod_three {n : ℕ} (h : n % 3 = 2) :
    ∃ q, Nat.Prime q ∧ q ∣ n ∧ q % 3 = 2 := by
  by_contra! hn
  have nz : n ≠ 0 := by omega
  have each (q : ℕ) (hq : q ∈ n.primeFactors) : q ^ n.factorization q ≡ 1 [MOD 3] := by
    have hd := Nat.dvd_of_mem_primeFactors hq
    have hno := hn q (Nat.prime_of_mem_primeFactors hq) hd
    have h0 : q % 3 ≠ 0 := fun z => by have := (Nat.dvd_of_mod_eq_zero z).trans hd; omega
    have he : q ≡ 1 [MOD 3] := by change q % 3 = 1 % 3; omega
    simpa only [one_pow] using he.pow (n.factorization q)
  have pr : ∀ T ⊆ n.primeFactors, (∏ q ∈ T, q ^ n.factorization q) ≡ 1 [MOD 3] := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; exact Nat.ModEq.refl _
    | @insert q T hq ih =>
      intro hT
      rw [Finset.prod_insert hq]
      simpa only [one_mul] using (each q (hT (Finset.mem_insert_self q T))).mul
        (ih (fun _ hx => hT (Finset.mem_insert_of_mem hx)))
  have hh := pr _ (Finset.Subset.refl _)
  rw [← Nat.prod_primeFactors_pow_factorization nz] at hh
  change n % 3 = 1 % 3 at hh
  omega

private theorem seed_not_three_mod_four {a q : ℕ} (heven : Even a) (hp : q.Prime) (hd : q ∣ 2^a+1) :
    q % 4 ≠ 3 := by
  let _ : Fact q.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := heven
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h
  have he : ((2 : ZMod q)^k)^2 = -1 := by
    rw [← pow_mul, show k*2 = a by omega]
    exact eq_neg_of_add_eq_zero_left h
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one he

private theorem triple_parts {x y z : ℕ} (hx : 3 ≤ x) (hy : 3 ≤ y) (hz : 3 ≤ z)
    (ox : Odd x) (oy : Odd y) (oz : Odd z) (hd : x*y*z ∣ 45) :
    x*y*z = 45 ∧ (x=3 ∨ x=5) ∧ (y=3 ∨ y=5) ∧ (z=3 ∨ z=5) := by
  have hle := Nat.le_of_dvd (by decide : 0 < 45) hd
  have h27 : 27 ≤ x*y*z := Nat.mul_le_mul (Nat.mul_le_mul hx hy) hz
  have heq : x*y*z = 45 := by
    obtain ⟨k, hk⟩ := hd
    by_cases h : 2 ≤ k
    · have := Nat.mul_le_mul (le_refl (x*y*z)) h
      omega
    · interval_cases k <;> simp_all
  have bound {i j k : ℕ} (hj : 3 ≤ j) (hk : 3 ≤ k) (h : i*j*k = x*y*z) : i ≤ 5 := by
    have hh := Nat.mul_le_mul (Nat.mul_le_mul_left i hj) hk
    omega
  have bx := bound hy hz (rfl : x*y*z=x*y*z)
  have by' := bound (i := y) hx hz (by ring)
  have bz := bound (i := z) hx hy (by ring)
  rw [Nat.odd_iff] at ox oy oz
  exact ⟨heq, by omega, by omega, by omega⟩

/-- The odd parts of any collection of terminal successors together divide 45. -/
private theorem parts_dvd {a : ℕ} {V A : Finset ℕ} (vprime : ∀ p ∈ V, p.Prime)
    (vbal : 32*(2^a+1)*(∏ p ∈ V, (p+1)) = (2^a*45)*(∏ p ∈ V, p)) (hA : A ⊆ V.filter (fun p => ∀ q ∈ V, ¬q ∣ p+1)) :
    (∏ p ∈ A, ordCompl[2] (p+1)) ∣ 45 := by
  let oddPart := fun (p : ℕ) => ordCompl[2] (p+1)
  have inside : A ⊆ V := hA.trans (Finset.filter_subset _ _)
  let d := ∏ p ∈ A, oddPart p
  have d2 : d.Coprime 2 := Nat.coprime_prod_left_iff.mpr fun p _ =>
    (Nat.coprime_ordCompl Nat.prime_two (Nat.succ_ne_zero p)).symm
  have dV : d.Coprime (∏ q ∈ V, q) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p h
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    apply ((vprime q hq).coprime_iff_not_dvd.mpr ?_).symm
    exact fun hd => (Finset.mem_filter.mp (hA h)).2 q hq (hd.trans (Nat.ordCompl_dvd (p+1) 2))
  have hsub := (Finset.prod_dvd_prod_of_dvd oddPart (fun p : ℕ => p+1)
    (fun p _ => Nat.ordCompl_dvd (p+1) 2)).trans
    (Finset.prod_dvd_prod_of_subset A V _ inside)
  have h := dvd_mul_of_dvd_right hsub (32*(2^a+1))
  rw [vbal, show 2^a*45*(∏ q ∈ V, q) = (2^a*(∏ q ∈ V, q))*45 by ring] at h
  exact ((d2.pow_right a).mul_right dV).dvd_of_dvd_mul_left h

/-- Three nontrivial odd parts would exhaust 45, but a prime divisor of the seed
that is 2 modulo 3 forces one more factor of 3. -/
private theorem few_impure_leaves {a : ℕ} {V : Finset ℕ}
    (vprime : ∀ p ∈ V, p.Prime) (vlo : ∀ p ∈ V, 11 ≤ p)
    (vbal : 32*(2^a+1)*(∏ p ∈ V, (p+1)) = (2^a*45)*(∏ p ∈ V, p)) (ha0 : 0 < a) (ha : Even a) :
    ((V.filter (fun p => ∀ q ∈ V, ¬q ∣ p+1)).filter fun p => ordCompl[2] (p+1) ≠ 1).card ≤ 2 := by
  classical
  let leaves := fun (R : Finset ℕ) => R.filter (fun p => ∀ q ∈ R, ¬q ∣ p+1)
  let oddPart := fun (p : ℕ) => ordCompl[2] (p+1)
  change ((leaves V).filter fun p => oddPart p ≠ 1).card ≤ 2
  by_contra! hc
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card_iff.mp hc
  let A : Finset ℕ := {x,y,z}
  have hx' := Finset.mem_filter.mp hx
  have hy' := Finset.mem_filter.mp hy
  have hz' := Finset.mem_filter.mp hz
  have hAL : A ⊆ leaves V := by
    simpa only [A, Finset.insert_subset_iff, Finset.singleton_subset_iff] using
      And.intro hx'.1 (And.intro hy'.1 hz'.1)
  have hAV : A ⊆ V := hAL.trans (Finset.filter_subset _ _)
  have oddpart (p : ℕ) : Odd (oddPart p) := Nat.coprime_two_right.mp
    (Nat.coprime_ordCompl Nat.prime_two (Nat.succ_ne_zero p)).symm
  have big {p : ℕ} (hm : oddPart p ≠ 1) : 3 ≤ oddPart p := by
    have hh := Nat.odd_iff.mp (oddpart p)
    omega
  have hd := parts_dvd vprime vbal hAL
  simp [A,hxy,hxz,hyz] at hd
  obtain ⟨h45,hx35,hy35,hz35⟩ := triple_parts (big hx'.2) (big hy'.2) (big hz'.2)
    (oddpart x) (oddpart y) (oddpart z) (by simpa [mul_assoc] using hd)
  have budget : 45 ∣ ∏ p ∈ A, (p+1) := by
    have hp := Finset.prod_dvd_prod_of_dvd oddPart (fun p : ℕ => p+1)
      (s := A) (fun p _ => Nat.ordCompl_dvd (p+1) 2)
    simpa [A,hxy,hxz,hyz,← mul_assoc,h45] using hp
  let rem := ∏ p ∈ V \ A, (p+1)
  let base := 2^a * ∏ p ∈ V, p
  have clean : (2^a+1)*rem ∣ base := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 45)
    calc 45*((2^a+1)*rem) ∣ 32*(2^a+1)*(∏ p ∈ V, (p+1)) := by
          obtain ⟨k, hk⟩ := budget
          refine ⟨32*k, ?_⟩
          rw [← Finset.prod_sdiff (f := fun p : ℕ => p+1) hAV, hk]
          dsimp only [rem]
          ring
      _ = 45*base := by rw [vbal]; dsimp only [base]; ring
  have modA : ∀ p ∈ A, p % 4 = 3 := by
    intro p hp
    have hlo := vlo p (hAV hp)
    have d : oddPart p = 3 ∨ oddPart p = 5 := by
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
    let k := (p+1).factorization 2
    have hk : 2 ^ k * oddPart p = p+1 := Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
    have hk2 : 2 ≤ k := by
      by_contra! h
      interval_cases k <;> rcases d with h|h <;> rw [h] at hk <;> norm_num at hk <;> omega
    have h4 : 4 ∣ p+1 := by
      rw [← hk]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hk2) _
    omega
  obtain ⟨w, hw, hwseed, hwmod⟩ := exists_prime_two_mod_three (seed_mod_three ha)
  have hseedBase : 2^a+1 ∣ base := (dvd_mul_right _ rem).trans clean
  have hw2 : ¬ w ∣ 2 := by
    intro hd
    have he := (Nat.prime_dvd_prime_iff_eq hw Nat.prime_two).mp hd
    subst w
    have hh := dvd_pow_self 2 ha0.ne'
    omega
  have hwV := mem_of_prime_dvd vprime hw ((hw.dvd_mul.mp (hwseed.trans hseedBase)).resolve_left
    (fun hd => hw2 (hw.dvd_of_dvd_pow hd)))
  have hwA : w ∉ A := fun h => seed_not_three_mod_four ha hw hwseed (modA w h)
  have hd3 : 3 ∣ rem := (show 3 ∣ w+1 by omega).trans
    (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) (Finset.mem_sdiff.mpr ⟨hwV, hwA⟩))
  have h3base := (dvd_mul_of_dvd_right hd3 (2^a+1)).trans clean
  have h3pow : ¬ 3 ∣ 2^a := fun hd => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
  have h3V := mem_of_prime_dvd vprime Nat.prime_three ((Nat.prime_three.dvd_mul.mp h3base).resolve_left h3pow)
  have := vlo 3 h3V
  omega

/-- A finite product bound for a set whose successive members at least double. -/
private theorem tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a → (∀ q ∈ Q, a ≤ q) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 2 * q + 1 ≤ q') →
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have haq : a ≤ q := hge q hqQ
    have ih' := ih (Q.erase q) (2 * q + 1) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (by omega)
      (fun x hx => hdbl q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    have haq' : (a : ℚ) ≤ q := by exact_mod_cast haq
    have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hqQ]
    calc ((q : ℚ) + 1) / ((q : ℚ) - 1) * ∏ x ∈ Q.erase q, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) * ((((2 * q + 1 : ℕ) : ℚ) + 1) / (((2 * q + 1 : ℕ) : ℚ) - 3)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ ((q : ℚ) + 1) / ((q : ℚ) - 3) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

private theorem small_mersenne {p e : ℕ} (hp : p.Prime) (lo : 11 ≤ p) (hi : p < 1023)
    (he : p+1 = 2^e) : p=31 ∨ p=127 := by
  have e9 : e ≤ 9 := by
    by_contra! h
    have hh := Nat.pow_le_pow_right (n:=2) (by decide) (show 10 ≤ e by omega)
    norm_num at hh
    omega
  have n15 : p ≠ 15 := fun h => (by norm_num : ¬Nat.Prime 15) (h ▸ hp)
  have n63 : p ≠ 63 := fun h => (by norm_num : ¬Nat.Prime 63) (h ▸ hp)
  have n255 : p ≠ 255 := fun h => (by norm_num : ¬Nat.Prime 255) (h ▸ hp)
  have n511 : p ≠ 511 := fun h => (by norm_num : ¬Nat.Prime 511) (h ▸ hp)
  interval_cases e <;> norm_num at he <;> omega

private theorem no_large_even {a : ℕ} {V : Finset ℕ}
    (vprime : ∀ p ∈ V, p.Prime) (vlo : ∀ p ∈ V, 11 ≤ p) (vn13 : 13 ∉ V)
    (vbal : 32*(2^a+1)*(∏ p ∈ V, (p+1)) = (2^a*45)*(∏ p ∈ V, p))
    (ha : 8 ≤ a) (he : Even a) : False := by
  classical
  let ratio (p : ℕ) : ℚ := ((p:ℚ)+1)/p
  let plain (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1)
  let weight (p : ℕ) : ℚ := if p=11 then 8/7 else plain p
  let leaves := fun (R : Finset ℕ) => R.filter (fun p => ∀ q ∈ R, ¬q ∣ p+1)
  let oddPart := fun (p : ℕ) => ordCompl[2] (p+1)
  have plain_anti {x y : ℕ} (hx : 2 ≤ x) (hxy : x ≤ y) : plain y ≤ plain x := by
    have hx' : (2:ℚ) ≤ x := by exact_mod_cast hx
    have he : (x:ℚ) ≤ y := by exact_mod_cast hxy
    unfold plain
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have weight_le_plain (p : ℕ) : weight p ≤ plain p := by
    by_cases h : p=11
    · subst p; norm_num [weight,plain]
    · simp [weight,h]
  have ratio_one {p : ℕ} (h : 2 ≤ p) : 1 ≤ ratio p := by
    have h' : (2:ℚ) ≤ p := by exact_mod_cast h
    unfold ratio
    rw [le_div_iff₀ (by linarith)]
    linarith
  have ratio_le_weight {p : ℕ} (hp : 2 ≤ p) : ratio p ≤ weight p := by
    by_cases h : p=11
    · subst p; norm_num [ratio,weight]
    have hp' : (2:ℚ) ≤ p := by exact_mod_cast hp
    simp only [weight,if_neg h,ratio,plain]
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  have step_weight {p q : ℕ} (pp : p.Prime) (pq : q.Prime) (px : 11 ≤ p) (qx : 11 ≤ q)
      (d : q ∣ p+1) : ratio q * weight p ≤ weight q := by
    have oddP := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
    have oddQ := Nat.odd_iff.mp (pq.odd_of_ne_two (by omega))
    have doubl : 2*q ≤ p+1 := by
      obtain ⟨k,hk⟩ := d
      have hlo : 2 ≤ k := by
        by_contra! hh
        interval_cases k
        · simp at hk
        · simp only [mul_one] at hk
          omega
      have := Nat.mul_le_mul_left q hlo
      omega
    have hx := mul_le_mul_of_nonneg_left (weight_le_plain p) (zero_le_one.trans (ratio_one pq.two_le))
    apply hx.trans
    by_cases h : q = 11
    · subst q
      have ne21 : p ≠ 21 := fun e => (by decide : ¬ Nat.Prime 21) (e ▸ pp)
      have bound : 43 ≤ p := by omega
      have hh := mul_le_mul_of_nonneg_left (plain_anti (x:=43) (by decide) bound)
        (zero_le_one.trans (ratio_one (p:=11) (by decide)))
      exact hh.trans (by norm_num [weight,ratio,plain])
    · have pp' : (11:ℚ) ≤ p := by exact_mod_cast px
      have pq' : (11:ℚ) ≤ q := by exact_mod_cast qx
      have hh : 2*(q:ℚ) ≤ p+1 := by exact_mod_cast doubl
      simp only [ratio,weight,if_neg h,plain]
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
      nlinarith [mul_nonneg (by linarith : (0:ℚ) ≤ (q:ℚ)+1) (sub_nonneg.mpr hh)]
  -- Assign each nonterminal prime a divisor of its successor. Squarefreeness
  -- makes the assignment injective, so the interior weights cancel in the product.
  have leaf_product : (∏ p ∈ V, ratio p) ≤ ∏ p ∈ leaves V, weight p := by
    classical
    let I := V \ leaves V
    let g (p : ℕ) := if h : ∃ q ∈ V, q ∣ p+1 then h.choose else 0
    have sub : leaves V ⊆ V := Finset.filter_subset _ _
    have inV {p : ℕ} (hp : p ∈ I) : p ∈ V := (Finset.mem_sdiff.mp hp).1
    have edge (p : ℕ) (hp : p ∈ I) : g p ∈ V ∧ g p ∣ p+1 := by
      have ex : ∃ q ∈ V, q ∣ p+1 := by
        by_contra! hn
        exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨inV hp, hn⟩)
      simpa only [g, dif_pos ex] using ex.choose_spec
    have inj : Set.InjOn g I := by
      intro x hx y hy he
      exact unique_parent vprime vlo vbal (edge x hx).1 (inV hx) (inV hy) (edge x hx).2 (he ▸ (edge y hy).2)
    let extra (q : ℕ) := weight q / ratio q
    have rpos (q : ℕ) (hq : q ∈ V) : 0 < ratio q :=
      zero_lt_one.trans_le (ratio_one (vprime q hq).two_le)
    have wpos (q : ℕ) (hq : q ∈ V) : 0 < weight q :=
      (rpos q hq).trans_le (ratio_le_weight (vprime q hq).two_le)
    have extra1 (q : ℕ) (hq : q ∈ V) : 1 ≤ extra q := by
      apply (le_div_iff₀ (rpos q hq)).mpr
      simpa using ratio_le_weight (vprime q hq).two_le
    have im : I.image g ⊆ V := by
      intro q hq; obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq; exact (edge p hp).1
    have hprod : (∏ p ∈ I, weight p) ≤ ∏ q ∈ V, extra q := calc
      _ ≤ ∏ p ∈ I, extra (g p) := by
        apply Finset.prod_le_prod (fun p hp => (wpos p (inV hp)).le)
        intro p hp
        apply (le_div_iff₀ (rpos _ (edge p hp).1)).mpr
        rw [mul_comm]
        exact step_weight (vprime p (inV hp)) (vprime _ (edge p hp).1)
          (vlo p (inV hp)) (vlo _ (edge p hp).1) (edge p hp).2
      _ = ∏ q ∈ I.image g, extra q := (Finset.prod_image inj).symm
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le im
        (fun q hq => zero_le_one.trans (extra1 q (im hq))) (fun q hq _ => extra1 q hq)
    have hP : 0 < ∏ q ∈ V, ratio q := Finset.prod_pos rpos
    have hI : 0 < ∏ p ∈ I, weight p := Finset.prod_pos fun p hp => wpos p (inV hp)
    simp only [extra, Finset.prod_div_distrib] at hprod
    have h := (le_div_iff₀ hP).mp hprod
    rw [← Finset.prod_sdiff (f:=weight) sub] at h
    exact le_of_mul_le_mul_left h hI
  -- The terminal primes with a power-of-two successor contribute at most 49/45.
  have mersenne_leaves (M : Finset ℕ)
      (hM : ∀ p ∈ M, p.Prime ∧ 11 ≤ p ∧ ∃ k : ℕ, p+1=2^k) :
      (∏ p ∈ M, weight p) ≤ 49/45 := by
    classical
    let E : Finset ℕ := {31,127}
    let T := M \ E
    have hlo (q : ℕ) (hq : q ∈ T) : 1023 ≤ q := by
      obtain ⟨qm, qe⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨hp,hn,e,he⟩ := hM q qm
      by_contra! hh
      rcases small_mersenne hp hn hh he with rfl|rfl <;> simp [E] at qe
    have hdbl (q : ℕ) (hq : q ∈ T) (r : ℕ) (hr : r ∈ T) (lt : q < r) : 2*q+1 ≤ r := by
      obtain ⟨i,hi⟩ := (hM q (Finset.mem_sdiff.mp hq).1).2.2
      obtain ⟨j,hj⟩ := (hM r (Finset.mem_sdiff.mp hr).1).2.2
      have lt' : i < j := by
        by_contra! h
        have := Nat.pow_le_pow_right (n:=2) (by decide) h
        omega
      have hh := Nat.pow_le_pow_right (n:=2) (by decide) (show i+1 ≤ j by omega)
      rw [pow_succ, ← hi, ← hj] at hh
      omega
    have hm := tail_bound T.card T 1023 rfl (by decide) hlo hdbl
    have small : (∏ p ∈ M ∩ E, plain p) ≤ ∏ p ∈ E, plain p := by
      apply Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
      · intro p h; have hh := (hM p (Finset.mem_inter.mp h).1).2.1
        have hh' : (11:ℚ) ≤ p := by exact_mod_cast hh
        unfold plain; apply div_nonneg <;> linarith
      · intro p hp _
        simp only [E,Finset.mem_insert,Finset.mem_singleton] at hp
        rcases hp with rfl|rfl <;> norm_num [plain]
    have posS : 0 ≤ ∏ p ∈ M ∩ E, plain p := by
      apply Finset.prod_nonneg
      intro p hp; have hh := (hM p (Finset.mem_inter.mp hp).1).2.1
      have hh' : (11:ℚ) ≤ p := by exact_mod_cast hh
      unfold plain; apply div_nonneg <;> linarith
    calc
      _ ≤ ∏ p ∈ M, plain p := Finset.prod_le_prod
        (fun p hp => (zero_le_one.trans (ratio_one (hM p hp).1.two_le)).trans
          (ratio_le_weight (hM p hp).1.two_le)) (fun p _ => weight_le_plain p)
      _ = (∏ p ∈ M ∩ E, plain p) * (∏ p ∈ T, plain p) :=
        (Finset.prod_inter_mul_prod_sdiff M E plain).symm
      _ ≤ (∏ p ∈ E, plain p) * (((1023:ℚ)+1)/(1023-3)) :=
        (mul_le_mul_of_nonneg_left hm posS).trans (mul_le_mul_of_nonneg_right small (by norm_num))
      _ ≤ _ := by norm_num [E,plain]
  -- At most two other terminal primes remain. Only 11 can have weight above 9/8.
  have impure_product {A : Finset ℕ} (sub : A ⊆ V) (card : A.card ≤ 2) : (∏ p ∈ A, weight p) ≤ 9/7 := by
    classical
    have cap (p : ℕ) (hp : p ∈ A) (hne : p ≠ 11) : weight p ≤ 9/8 := by
      have big := vlo p (sub hp)
      have pr := vprime p (sub hp)
      have n13 : p ≠ 13 := fun e => vn13 (e ▸ sub hp)
      have h17 : 17 ≤ p := by
        by_contra! hh
        interval_cases p <;> contradiction
      exact (weight_le_plain p).trans ((plain_anti (x:=17) (by decide) h17).trans (by norm_num [plain]))
    have calcBound (D : Finset ℕ) (hD : D ⊆ A) (hn : 11 ∉ D) :
        (∏ p ∈ D, weight p) ≤ (9/8 : ℚ)^D.card := by
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod
      · intro p hp
        have h := (vprime p (sub (hD hp))).two_le
        exact (zero_le_one.trans (ratio_one h)).trans (ratio_le_weight h)
      · intro p hp
        exact cap p (hD hp) (fun e => hn (e ▸ hp))
    by_cases h : 11 ∈ A
    · rw [← Finset.mul_prod_erase A weight h]
      have hc : (A.erase 11).card ≤ 1 := by rw [Finset.card_erase_of_mem h]; omega
      have hh := (calcBound _ (Finset.erase_subset _ _) (Finset.notMem_erase _ _)).trans
        (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 9/8) hc)
      exact (mul_le_mul_of_nonneg_left hh (by norm_num [weight] : (0:ℚ) ≤ weight 11)).trans
        (by norm_num [weight])
    · exact ((calcBound _ (Finset.Subset.refl _) h).trans
        (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 9/8) card)).trans (by norm_num)
  let L := leaves V
  let M := L.filter (fun p => oddPart p = 1)
  let A := L.filter (fun p => ¬ oddPart p = 1)
  have subL : L ⊆ V := Finset.filter_subset _ _
  have hm : (∏ p ∈ M, weight p) ≤ 49/45 := by
    apply mersenne_leaves
    intro p hp
    obtain ⟨hl,hd⟩ := Finset.mem_filter.mp hp
    refine ⟨vprime p (subL hl), vlo p (subL hl), (p+1).factorization 2, ?_⟩
    have hx := Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
    change 2 ^ (p+1).factorization 2 * oddPart p = p+1 at hx
    simpa only [hd,mul_one] using hx.symm
  have hA := impure_product (show A ⊆ V from (Finset.filter_subset _ _).trans subL)
    (few_impure_leaves vprime vlo vbal (by omega) he)
  have hAn : 0 ≤ ∏ p ∈ A, weight p := by
    apply Finset.prod_nonneg
    intro p hp
    have h := (vprime p (subL (Finset.mem_filter.mp hp).1)).two_le
    exact (zero_le_one.trans (ratio_one h)).trans (ratio_le_weight h)
  have upper : (∏ p ∈ V, ratio p) ≤ 7/5 := calc
    _ ≤ ∏ p ∈ L, weight p := leaf_product
    _ = (∏ p ∈ M, weight p)*(∏ p ∈ A, weight p) :=
      (Finset.prod_filter_mul_prod_filter_not L (fun p => oddPart p = 1) weight).symm
    _ ≤ (49/45:ℚ)*(9/7) := (mul_le_mul_of_nonneg_right hm hAn).trans
      (mul_le_mul_of_nonneg_left hA (by norm_num))
    _ = _ := by norm_num
  have pos : 0 < ∏ p ∈ V, (p:ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast (vprime p hp).pos
  have bal : (32:ℚ)*(2^a+1)*(∏ p ∈ V, ((p:ℚ)+1)) = (2^a*45)*(∏ p ∈ V, (p:ℚ)) := by
    have h := congrArg (fun n : ℕ => (n : ℚ)) vbal
    push_cast at h
    exact h
  have eq : (32:ℚ)*(2^a+1)*(∏ p ∈ V,ratio p) = 2^a*45 := by
    simp only [ratio,Finset.prod_div_distrib]
    rw [← mul_div_assoc,bal,mul_div_cancel_right₀ _ pos.ne']
  have large : (256:ℚ) ≤ 2^a := by
    calc (256:ℚ) = 2^8 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) ha
  nlinarith only [eq, large, mul_nonneg (show (0:ℚ) ≤ 32*(2^a+1) by positivity) (sub_nonneg.mpr upper)]

private theorem unitary_225 {a : ℕ} (ha : 0 < a) :
    (∏ q ∈ (2^a*225).primeFactors, (1+q^(2^a*225).factorization q)) =
      (2^a+1)*260 := by
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have hb : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have hc : (225:ℕ) ≠ 0 := by decide
  have hf : (225:ℕ).factorization = Finsupp.single 3 2 + Finsupp.single 5 2 := by
    change (3^2*5^2 : ℕ).factorization = _
    rw [Nat.factorization_mul (by decide : (3:ℕ)^2 ≠ 0) (by decide : (5:ℕ)^2 ≠ 0),
      hp3.factorization_pow, hp5.factorization_pow]
  have pf : (225:ℕ).primeFactors = ({3,5} : Finset ℕ) := by
    change (3^2*5^2 : ℕ).primeFactors = _
    rw [Nat.primeFactors_mul (by decide : (3:ℕ)^2 ≠ 0) (by decide : (5:ℕ)^2 ≠ 0),
      Nat.primeFactors_prime_pow (by decide) hp3, Nat.primeFactors_prime_pow (by decide) hp5,
      Finset.singleton_union]
  rw [Nat.primeFactors_mul hb hc, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two, pf,
    Finset.singleton_union, Finset.prod_insert (by decide : (2:ℕ) ∉ ({3,5} : Finset ℕ)),
    Finset.prod_pair (by decide : (3:ℕ) ≠ 5)]
  simp [Nat.factorization_mul hb hc, Nat.prime_two.factorization_pow, hf]
  ring

/-- At the smallest admissible core, no squarefree support balances for any
even exponent in the parent problem. -/
def H1 : Prop :=
  ∀ (a : ℕ) (S : Finset ℕ), 5 ≤ a → Even a →
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a * 225) →
    (∏ q ∈ (2^a * 225).primeFactors, (1 + q ^ (2^a * 225).factorization q)) *
      (∏ p ∈ S, (1+p)) ≠ (2*(2^a*225)) * ∏ p ∈ S, p

/-- The primitive-prime bound for the remaining odd cores. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 225 < c →
    ∃ M2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let T := S.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧
        2 * a ∣ p - 1 ∧ 2 * a + 1 ≤ p)
      5 ≤ a → Even a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 ≤ a + 1 →
      (∏ p ∈ T, p) ∣ 2 ^ a + 1 →
      (2 * a + 1) ^ T.card ≤ 2 ^ a + 1 →
      (∀ p ∈ T, p % 4 = 1 ∧ (1 + p).factorization 2 = 1) →
      T.card ≤ M2

/-- There is no balanced support for the odd core 225 at any even exponent at least five. -/
theorem no_balanced_support : H1 := by
  intro a S ha he hp hbal
  rw [unitary_225 (by omega : 0 < a)] at hbal
  have eprod : (∏ p ∈ S, (1+p)) = ∏ p ∈ S, (p+1) :=
    Finset.prod_congr rfl (fun p _ => Nat.add_comm 1 p)
  rw [eprod] at hbal
  obtain ⟨vp, vl, v13, vbal⟩ := cancel_forced (by omega : 0 < a) hp hbal
  by_cases h8 : 8 ≤ a
  · exact no_large_even vp vl v13 vbal h8 he
  · have ha6 : a = 6 := by obtain ⟨j,hj⟩ := he; omega
    subst a
    have h13 : 13 ∣ 32*(2^6+1)*(∏ p ∈ S \ {7,13}, (p+1)) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 13 ∣ (2:ℕ)^6+1) _) _
    rw [vbal] at h13
    have hpr : Nat.Prime 13 := by decide
    exact v13 (mem_of_prime_dvd vp hpr ((hpr.dvd_mul.mp h13).resolve_left
      (by decide : ¬ 13 ∣ (2^6*45 : ℕ))))

/-- In particular, zero bounds the filtered primitive support of the coprime branch. -/
theorem core_225_primitive_bound {a : ℕ} {S : Finset ℕ} (ha : 5 ≤ a) (he : Even a)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*225)
    (hbal : (∏ q ∈ (2^a*225).primeFactors, (1+q^(2^a*225).factorization q)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*225)) * ∏ p ∈ S, p) :
    ((S.filter (fun p => p ∣ 2^a+1 ∧ orderOf (2 : ZMod p) = 2*a ∧
      2*a ∣ p-1 ∧ 2*a+1 ≤ p)).filter (fun p => Nat.Coprime (1+p) (15*225))).card = 0 :=
  (no_balanced_support a S ha he hp hbal).elim

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1_H1_R1.H2 := by
  intro hs hr c hc hp hcnt hge
  by_cases h : c = 225
  · subst c
    refine ⟨0, ?_⟩
    intro a S b u T ha he _ _ hS hbal _ _ _ _
    exact (hs a S ha he hS hbal).elim
  · exact hr c hc hp hcnt (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1_H1_R1_H2_R2
