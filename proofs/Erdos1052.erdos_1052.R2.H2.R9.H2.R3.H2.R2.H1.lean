import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R3_H2_R2
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Order.WellFoundedSet

/-!
For each prime divisor l of a, the number (2^l+1)/3 is three modulo eight.
It has a prime divisor q in the same class with order of four equal to l.
The shift at q has valuation two, so q must divide the fixed core.

If one solution exponent divides another, the corresponding sets of simple
primes are nested. After cancellation, each terminal prime of the difference
has a power of two as its successor. The Mersenne tail estimate makes the
required ratio impossible for a strict multiple. Dickson's lemma now applies
to the exponent vectors on the bounded set of primes dividing a.

Apache-2.0. The seed residue lemma is from the merged reduction
Erdos1052 R2.H2.R2.H1.R2.H1.R2. The geometric estimate comes from R1.H2.R1.H1.R1.
The odd Mersenne tail argument is from the merged proof
R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H3.R1.H3.R1.H2.
Core splitting, capacity and the root product estimate use the imported R2.H2.R9.
-/

namespace CoreOddComparison

open scoped BigOperators
lemma odd_seed_mod_eight {q a : ℕ} (hq : q.Prime) (ha : Odd a) (hd : q ∣ 2 ^ a + 1) :
    q % 8 = 1 ∨ q % 8 = 3 := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hodd : Odd (2 ^ a + 1) := ((by decide : Even (2 : ℕ)).pow_of_ne_zero (by obtain ⟨m, rfl⟩ := ha; omega)).add_one
    exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hd)
  have hqodd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
  have : Fact q.Prime := ⟨hq⟩
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) q).mpr hd
  push_cast at hz
  have hneg : (2 : ZMod q) ^ a = -1 := eq_neg_of_add_eq_zero_left hz
  have hne7 : q % 8 ≠ 7 := by
    intro h7
    have hs := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inr h7)
    have hsq := hs.pow a
    rw [hneg] at hsq
    have hm := FiniteField.isSquare_neg_one_iff.mp hsq
    rw [ZMod.card] at hm
    omega
  have hne5 : q % 8 ≠ 5 := by
    intro h5
    have h2nsq : ¬ IsSquare (2 : ZMod q) := by
      rw [ZMod.exists_sq_eq_two_iff hq2]
      omega
    have hneg1_sq : IsSquare (-1 : ZMod q) := by
      rw [FiniteField.isSquare_neg_one_iff, ZMod.card]
      omega
    obtain ⟨y, hy⟩ := hneg1_sq
    obtain ⟨m, rfl⟩ := ha
    have h2ne0 : (2 : ZMod q) ≠ 0 := by
      intro h0
      have h2cast : ((2 : ℕ) : ZMod q) = 0 := by simpa using h0
      have hqdvd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2cast
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hqdvd2)
    have h2mne0 : (2 : ZMod q) ^ m ≠ 0 := pow_ne_zero m h2ne0
    have h2eq : (2 : ZMod q) = (y * ((2 : ZMod q) ^ m)⁻¹) * (y * ((2 : ZMod q) ^ m)⁻¹) := by
      have hmul : (2 : ZMod q) * ((2 : ZMod q) ^ m * (2 : ZMod q) ^ m) = y * y := by
        calc
          (2 : ZMod q) * ((2 : ZMod q) ^ m * (2 : ZMod q) ^ m)
              = (2 : ZMod q) ^ (2 * m + 1) := by ring
          _ = -1 := hneg
          _ = y * y := hy
      calc
        (2 : ZMod q) = (2 : ZMod q) * ((2 : ZMod q) ^ m * (2 : ZMod q) ^ m) *
            (((2 : ZMod q) ^ m)⁻¹ * ((2 : ZMod q) ^ m)⁻¹) := by
          field_simp [h2mne0]
        _ = (y * y) * (((2 : ZMod q) ^ m)⁻¹ * ((2 : ZMod q) ^ m)⁻¹) := by rw [hmul]
        _ = (y * ((2 : ZMod q) ^ m)⁻¹) * (y * ((2 : ZMod q) ^ m)⁻¹) := by ring
    exact h2nsq ⟨y * ((2 : ZMod q) ^ m)⁻¹, h2eq⟩
  omega
theorem geom_bound {z c v : ℕ} (hz : c + 1 ≤ z) : ∀ (n : ℕ) (T : Finset ℕ) (i : ℕ), T.card = n →
    c + 2 ≤ v * z ^ i → (∀ j ∈ T, i ≤ j) →
    ∏ j ∈ T, (((v : ℚ) * (z : ℚ) ^ j) / ((v : ℚ) * (z : ℚ) ^ j - (c : ℚ))) ≤
      ((v : ℚ) * (z : ℚ) ^ i) / ((v : ℚ) * (z : ℚ) ^ i - ((c : ℚ) + 1)) := by
  have hc0 : (0 : ℚ) ≤ c := Nat.cast_nonneg c
  have hzq : (c : ℚ) + 1 ≤ z := by exact_mod_cast hz
  have hz1 : (1 : ℚ) ≤ z := by linarith
  have hv0 : (0 : ℚ) ≤ v := Nat.cast_nonneg v
  intro n
  induction n with
  | zero =>
    intro T i hT hi _
    have hY : (c : ℚ) + 2 ≤ (v : ℚ) * (z : ℚ) ^ i := by exact_mod_cast hi
    rw [Finset.card_eq_zero.mp hT, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro T i hcard hi hge
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j0, hj0T, hj0min⟩ : ∃ q ∈ T, ∀ p ∈ T, q ≤ p :=
      ⟨T.min' hne, Finset.min'_mem T hne, fun p hp => Finset.min'_le T p hp⟩
    have hij0 : i ≤ j0 := hge j0 hj0T
    have hzpos : 0 < z := by omega
    have hi' : c + 2 ≤ v * z ^ (j0 + 1) :=
      hi.trans (Nat.mul_le_mul_left v (Nat.pow_le_pow_right hzpos (by omega)))
    have ih' := ih (T.erase j0) (j0 + 1) (by rw [Finset.card_erase_of_mem hj0T, hcard]; rfl)
      hi'
      (fun x hx => by
        have h1 := hj0min x (Finset.mem_of_mem_erase hx)
        have h2 := Finset.ne_of_mem_erase hx
        omega)
    have hY : (c : ℚ) + 2 ≤ (v : ℚ) * (z : ℚ) ^ i := by exact_mod_cast hi
    have hYX : (v : ℚ) * (z : ℚ) ^ i ≤ (v : ℚ) * (z : ℚ) ^ j0 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hij0) hv0
    have e : (v : ℚ) * (z : ℚ) ^ (j0 + 1) = (v : ℚ) * (z : ℚ) ^ j0 * z := by ring
    rw [← Finset.mul_prod_erase T _ hj0T]
    rw [e] at ih'
    generalize (v : ℚ) * (z : ℚ) ^ j0 = X at ih' hYX ⊢
    generalize (v : ℚ) * (z : ℚ) ^ i = Y at hY hYX ⊢
    have hX0 : (0 : ℚ) ≤ X := by linarith
    have hB0 : (0 : ℚ) ≤ X / (X - c) := div_nonneg hX0 (by linarith)
    have hXz : X ≤ X * z := by nlinarith
    calc X / (X - c) * ∏ x ∈ T.erase j0, ((v : ℚ) * (z : ℚ) ^ x / ((v : ℚ) * (z : ℚ) ^ x - c))
        ≤ X / (X - c) * (X * z / (X * z - (c + 1))) := mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ X / (X - (c + 1)) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
          nlinarith [mul_nonneg (mul_nonneg hX0 hX0) (by linarith : (0 : ℚ) ≤ (z : ℚ) - c - 1),
            mul_nonneg hX0 (mul_nonneg hc0 (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1))]
      _ ≤ Y / (Y - (c + 1)) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith [mul_le_mul_of_nonneg_left hYX (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1)]
private theorem progression {q b : ℕ} (hq : q.Prime) (hb : Odd b) (hb3 : 3 ≤ b)
    (hsize : 2^b < q) (hm : ∃ e, q+1 = 2^e) :
    ∃ j : ℕ, q+1 = (4*2^b)*4^j := by
  obtain ⟨e,he⟩ := hm
  have h8 : 8 ≤ 2^b := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hb3
  have hbe : b < e := by
    by_contra! h
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have heodd : Odd e := by
    rcases Nat.even_or_odd e with ev | od
    · obtain ⟨k,hk⟩ := ev
      have hz : (2:ZMod 3)^e = 1 := by
        rw [show e=2*k by omega,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow]
      have hqz : (q:ZMod 3)+1 = (2:ZMod 3)^e := by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
          congrArg (fun n : ℕ => (n : ZMod 3)) he
      have hd : 3 ∣ q := (ZMod.natCast_eq_zero_iff _ _).mp (by linear_combination hqz + hz)
      have hq3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
      omega
    · exact od
  have bb := Nat.odd_iff.mp hb
  have ee := Nat.odd_iff.mp heodd
  let j := (e-b-2)/2
  have hade : e=b+2+2*j := by dsimp [j]; omega
  refine ⟨j,?_⟩
  rw [he,hade,pow_add,pow_add,pow_mul]
  norm_num
  ring

set_option maxHeartbeats 4000000 in
/-- The Graham bound on a set of Mersenne leaves strictly above a binary threshold.
The exponents are odd, so the admissible powers form a progression of ratio four. -/
theorem leaf_bound {b : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) (L : Finset ℕ)
    (leaves : ∀ q ∈ L, q.Prime ∧ 2^b < q ∧ ∃ e, q+1=2^e) :
    (∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) ≤
      (4*(2:ℚ)^b)/(4*(2:ℚ)^b-3) := by
  classical
  have witnesses : ∀ q ∈ L, ∃ j : ℕ, q+1=(4*2^b)*4^j := fun q hq =>
    progression (leaves q hq).1 hb hb3 (leaves q hq).2.1 (leaves q hq).2.2
  choose! J hJ using witnesses
  let f (j : ℕ) : ℚ := (4*(2:ℚ)^b*4^j)/(4*(2:ℚ)^b*4^j-2)
  have hinj : Set.InjOn J L := by
    intro q hq q' hq' he
    have h := hJ q hq
    rw [he, ←hJ q' hq'] at h
    omega
  calc
    _ = ∏ q ∈ L, f (J q) := by
      apply Finset.prod_congr rfl
      intro q hq
      have he : (q:ℚ)+1=4*2^b*4^(J q) := by exact_mod_cast hJ q hq
      have he' : (q:ℚ)-1=4*2^b*4^(J q)-2 := by linarith
      simp only [f,he,he']
    _ = ∏ j ∈ L.image J, f j := (Finset.prod_image hinj).symm
    _ ≤ _ := by
      have h := geom_bound (v := 4*2^b) (z := 4) (c := 2) (by decide)
        (L.image J).card (L.image J) 0 rfl (by
          have h := Nat.one_le_pow b 2 (by decide)
          simpa using (show 4 ≤ 4*2^b by omega)) (fun _ _ => Nat.zero_le _)
      simpa [f, show (2:ℚ)+1=3 by norm_num] using h

set_option maxHeartbeats 4000000 in
private theorem required_exceeds (B : ℚ) (hB : 8 ≤ B) (u : ℕ) (hu : 2 ≤ u) :
    4*B/(4*B-3) < (1+1/B)/(1+1/B^u) := by
  have hBpos : 0 < B := by linarith
  have hfirst : 4*B/(4*B-3) < (1+1/B)/(1+1/B^2) := by
    apply (div_lt_div_iff₀ (by linarith) (by positivity)).mpr
    have he : 4*B*(1+1/B^2)=4*B+4/B := by field_simp
    have he' : (1+1/B)*(4*B-3)=4*B+1-3/B := by field_simp; ring
    rw [he,he']
    have hseven : 7/B < 1 := (div_lt_one hBpos).mpr (by linarith)
    simp only [div_eq_mul_inv] at hseven ⊢
    linarith
  apply hfirst.trans_le
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have hi := one_div_le_one_div_of_le (by positivity : 0 < B^2)
    (pow_le_pow_right₀ (show 1 ≤ B by linarith) hu)
  linarith

set_option maxHeartbeats 4000000 in
/-- A zero-valuation component supported by an odd geometric block cannot
attain its required abundance using only Mersenne terminal primes. -/
theorem no_zero_component {b u : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) (hu : 2 ≤ u)
    (L : Finset ℕ) (A : ℚ)
    (value : A=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u))
    (leaves : ∀ q ∈ L, q.Prime ∧ ∃ e : ℕ, q+1=2^e)
    (factor_le : ∀ q ∈ L, 1+1/(q:ℚ) ≤ A)
    (graham : A ≤ ∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) : False := by
  let B : ℚ := (2:ℚ)^b
  have hB : 8 ≤ B := by
    calc (8:ℚ) = (2:ℚ)^3 := by norm_num
         _ ≤ B := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hb3
  have hBpos : 0 < B := by linarith
  change A=(1+1/B)/(1+1/B^u) at value
  have hrequired : A < 1+1/B := by
    rw [value]
    apply div_lt_self (by positivity)
    have hi : 0 < 1/B^u := by positivity
    linarith
  have hlarge : ∀ q ∈ L, 2^b < q := by
    intro q hq
    by_contra! hsmall
    have hqpos : 0 < (q:ℚ) := by exact_mod_cast (leaves q hq).1.pos
    have hqB : (q:ℚ) ≤ B := by dsimp [B]; exact_mod_cast hsmall
    have hi := one_div_le_one_div_of_le hqpos hqB
    linarith [factor_le q hq]
  have ht := leaf_bound hb hb3 L (fun q hq =>
    ⟨(leaves q hq).1, hlarge q hq, (leaves q hq).2⟩)
  have hA : A ≤ 4*B/(4*B-3) := graham.trans ht
  have hn := required_exceeds B hB u hu
  linarith

private lemma even_shift_of_three_mod_eight {p : ℕ} (hp : p % 8 = 3) :
    Even ((1+p).factorization 2) := by
  have h : 1 + p = 4 * (2 * (p / 8) + 1) := by omega
  have hodd : ¬2 ∣ 2 * (p / 8) + 1 := by omega
  rw [h, Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hodd, show 4 = (2:ℕ)^2 by decide,
    Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_two.factorization_self]
  exact ⟨1, by decide⟩

private lemma seed_dvd {a b : ℕ} (hb : Odd b) (hd : a ∣ b) :
    2^a+1 ∣ 2^b+1 := by
  obtain ⟨k,rfl⟩ := hd
  have hk := (Nat.odd_mul.mp hb).2
  simpa only [pow_mul, one_pow] using hk.nat_add_dvd_pow_add_pow (2^a) 1

private lemma index_witness {l : ℕ} (hl : l.Prime) (ho : Odd l) (h3 : ¬3 ∣ l) :
    ∃ q, q.Prime ∧ q ≠ 3 ∧ q % 8 = 3 ∧ q ∣ 2^l+1 ∧ l ≤ q := by
  obtain ⟨d,hd⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R3.three_dvd_two_pow_odd_add_one ho
  have hpow : 8 ∣ (2:ℕ)^l := by
    change (2:ℕ)^3 ∣ 2^l
    apply pow_dvd_pow 2
    have h := hl.two_le
    have := Nat.odd_iff.mp ho
    omega
  have h8 : d % 8 = 3 := by omega
  have hv := OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R3_H2_R2.seed_factorization_three ho
  rw [Nat.factorization_eq_zero_of_not_dvd h3, hd, Nat.factorization_mul (by decide) (by omega),
    Finsupp.add_apply, Nat.prime_three.factorization_self] at hv
  have hnot : ¬3 ∣ d := by
    intro t
    have := (Nat.prime_three.dvd_iff_one_le_factorization (by omega : d ≠ 0)).mp t
    omega
  have witness : ∃ q ∈ d.primeFactors, q % 8 = 3 := by
    by_contra! h
    have hm : d ≡ 1 [MOD 8] := by
      rw [← Nat.prod_factorization_pow_eq_self (by omega : d ≠ 0)]
      apply Nat.ModEq.prod_one
      intro q hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hseed : q ∣ 2^l+1 := hd ▸ dvd_mul_of_dvd_right hqd 3
      have hh := (odd_seed_mod_eight (Nat.prime_of_mem_primeFactors hq) ho hseed).resolve_right (h q hq)
      have hh' : q ≡ 1 [MOD 8] := hh
      simpa using hh'.pow (d.factorization q)
    change d % 8 = 1 at hm
    omega
  obtain ⟨q,hq,hq8⟩ := witness
  have hqprime := Nat.prime_of_mem_primeFactors hq
  have hqd := Nat.dvd_of_mem_primeFactors hq
  have hq3 : q ≠ 3 := fun e ↦ hnot (e ▸ hqd)
  have hseed : q ∣ 2^l+1 := hd ▸ dvd_mul_of_dvd_right hqd 3
  refine ⟨q,hqprime,hq3,hq8,hseed,?_⟩
  let : Fact q.Prime := ⟨hqprime⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hseed
  push_cast at hz
  have hneg : (2 : ZMod q)^l = -1 := eq_neg_of_add_eq_zero_left hz
  have h4 : (4 : ZMod q)^l = 1 := by
    rw [show (4 : ZMod q) = 2^2 by norm_num, ← pow_mul, mul_comm, pow_mul, hneg]
    norm_num
  have hn1 : (4 : ZMod q) ≠ 1 := by
    intro h
    have hz3 : ((3:ℕ):ZMod q) = 0 := by push_cast; linear_combination h
    have hle := Nat.le_of_dvd (by decide : 0 < 3) ((ZMod.natCast_eq_zero_iff _ _).mp hz3)
    omega
  have hord := (Nat.dvd_prime hl).mp (orderOf_dvd_of_pow_eq_one h4)
  have hlord := hord.resolve_left (fun h ↦ hn1 (orderOf_eq_one_iff.mp h))
  have hp : (4:ZMod q) ≠ 0 := fun h ↦ by simp [h, hl.ne_zero] at h4
  have hdiv := ZMod.orderOf_dvd_card_sub_one hp
  rw [hlord] at hdiv
  have := Nat.le_of_dvd (by have := hqprime.two_le; omega : 0<q-1) hdiv
  omega

private lemma mem_of_dvd_support {p : ℕ} {S : Finset ℕ} (hp : p.Prime)
    (hs : ∀ q ∈ S, q.Prime) (hd : p ∣ ∏ q ∈ S, q) : p ∈ S := by
  obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  rwa [(Nat.prime_dvd_prime_iff_eq hp (hs _ hq)).mp hpq]

private abbrev support (S : Finset ℕ) := ∏ p ∈ S, p
private abbrev shifts (S : Finset ℕ) := ∏ p ∈ S, (1+p)

private structure Balance (c C a : ℕ) (S : Finset ℕ) : Prop where
  odd : Odd a
  large : 5 ≤ a
  primes : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c
  eqn : ((2^a+1)*C)*shifts S = (2*(2^a*c))*support S

private lemma Balance.force {c C a S} (h : Balance c C a S) {q : ℕ} (hp : q.Prime)
    (h2 : q ≠ 2) (hn : ¬q ∣ c) (hd : q ∣ ((2^a+1)*C)*shifts S) : q ∈ S := by
  rw [h.eqn] at hd
  apply mem_of_dvd_support hp (fun p hmem ↦ (h.primes p hmem).1)
  apply (hp.dvd_mul.mp hd).resolve_left
  have ht : ¬q ∣ 2 := fun d ↦ h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d)
  exact fun d ↦ (hp.dvd_mul.mp ((hp.dvd_mul.mp d).resolve_left ht)).elim
    (fun d ↦ ht (hp.dvd_of_dvd_pow d)) hn

private lemma Balance.oddprime {c C a S} (h : Balance c C a S) :
    ∀ p ∈ S, p.Prime ∧ p ≠ 2 := by
  intro p hp
  exact ⟨(h.primes p hp).1, fun e ↦ (h.primes p hp).2
    (e ▸ (dvd_pow_self 2 h.odd.pos.ne').mul_right c)⟩

private lemma support_subset {a b c C : ℕ} {S T : Finset ℕ}
    (hs : Balance c C a S) (ht : Balance c C b T) (hd : a ∣ b) : S ⊆ T := by
  classical
  by_contra h
  obtain ⟨x,hx⟩ := Finset.sdiff_nonempty.mpr h
  let p := (S \ T).max' ⟨x,hx⟩
  obtain ⟨hS,hT⟩ := Finset.mem_sdiff.mp (Finset.max'_mem (S \ T) ⟨x,hx⟩)
  change p ∈ S at hS
  change p ∉ T at hT
  obtain ⟨hp,hp2⟩ := hs.oddprime p hS
  have hpc : ¬p ∣ c := fun d ↦ (hs.primes p hS).2 (d.mul_left _)
  apply hT
  apply ht.force hp hp2 hpc
  have hh : p ∣ ((2^a+1)*C)*shifts S := hs.eqn ▸ (Finset.dvd_prod_of_mem id hS).mul_left _
  rcases hp.dvd_mul.mp hh with h | h
  · exact (h.trans (mul_dvd_mul (seed_dvd ht.odd hd) (dvd_refl C))).mul_right _
  obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
  have hmore : p < q := by
    have hop := (hs.oddprime q hq).1.odd_of_ne_two (hs.oddprime q hq).2
    have ho := hp.odd_of_ne_two hp2
    have hle := Nat.le_of_dvd (by omega : 0 < 1+q) hpq
    have hne : p ≠ q := fun e ↦ by
      apply hp.not_dvd_one
      exact (Nat.dvd_add_iff_left (e ▸ dvd_refl q)).mpr hpq
    obtain ⟨k,hk⟩ := hop
    obtain ⟨j,hj⟩ := ho
    omega
  have hqT : q ∈ T := by
    by_contra hh
    exact (not_le.mpr hmore) (Finset.le_max' _ q (Finset.mem_sdiff.mpr ⟨hq,hh⟩))
  exact (hpq.trans (Finset.dvd_prod_of_mem (fun i : ℕ ↦ 1+i) hqT)).mul_left _

private lemma residual_eq {a b c C : ℕ} {S T : Finset ℕ} (hC : 0<C)
    (hs : Balance c C a S) (ht : Balance c C b T) (hsub : S ⊆ T) :
    ((2^b+1)*2^a)*shifts (T \ S) = ((2^a+1)*2^b)*support (T \ S) := by
  let R := T \ S
  have h1 := hs.eqn
  have h2 := ht.eqn
  have hsh : shifts T = shifts R * shifts S := (Finset.prod_sdiff hsub).symm
  have hsu : support T = support R * support S := (Finset.prod_sdiff hsub).symm
  rw [hsh, hsu] at h2
  have hsp : 0 < shifts S := Finset.prod_pos (fun _ _ ↦ by omega)
  apply Nat.eq_of_mul_eq_mul_left (show 0 < (2^a+1)*C*shifts S by positivity)
  change _ * (_ * shifts R) = _ * (_ * support R)
  calc
    _ = ((2^a+1)*2^a)*(((2^b+1)*C)*(shifts R * shifts S)) := by ring
    _ = ((2^a+1)*2^a)*((2*(2^b*c))*(support R * support S)) := by rw [h2]
    _ = ((2^a+1)*2^b*support R)*((2*(2^a*c))*support S) := by ring
    _ = _ := by rw [← h1]; ring

private lemma incomparable {a b c C : ℕ} {S T : Finset ℕ} (hC : 0<C)
    (hs : Balance c C a S) (ht : Balance c C b T) (hd : a ∣ b) : a = b := by
  classical
  by_contra hne
  obtain ⟨u,hu⟩ := hd
  have hu2 : 2 ≤ u := by
    by_contra! h
    interval_cases u <;> simp_all [ht.odd.pos.ne']
  have hd : a ∣ b := ⟨u,hu⟩
  let R := T \ S
  have hr : ∀ p ∈ R, p.Prime ∧ p ≠ 2 := fun p hp ↦ ht.oddprime p (Finset.mem_sdiff.mp hp).1
  have h := residual_eq hC hs ht (support_subset hs ht hd)
  change ((2^b+1)*2^a)*shifts R = ((2^a+1)*2^b)*support R at h
  obtain ⟨k,hk⟩ := seed_dvd ht.odd hd
  have hcancel : k * 2^a * shifts R = 2^b * support R := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^a+1)
    rw [hk] at h
    simpa only [Nat.mul_assoc] using h
  have hpart : (∏ p ∈ R, ordCompl[2] (p+1)) ∣ 1 * support R := by
    rw [one_mul]
    have hh : (∏ p ∈ R, ordCompl[2] (p+1)) ∣ shifts R :=
      Finset.prod_dvd_prod_of_dvd _ _ (fun p _ ↦ by simpa only [Nat.add_comm] using Nat.ordCompl_dvd (p+1) 2)
    have hc : (∏ p ∈ R, ordCompl[2] (p+1)).Coprime 2 :=
      Nat.coprime_prod_left_iff.mpr (fun p _ ↦ (Nat.coprime_ordCompl Nat.prime_two (by omega)).symm)
    exact (hc.pow_right b).dvd_of_dvd_mul_left (hcancel ▸ hh.mul_left _)
  let L := R.filter fun q ↦ ∀ r ∈ R, ¬ r ∣ q+1
  have hleaf (q : ℕ) (hq : q ∈ L) : q.Prime ∧ ∃ j : ℕ, q+1 = 2^j := by
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hq
    obtain ⟨_,hv,he⟩ := Core19181Capacity.root_form hpart hr hm hn
    exact ⟨(hr q hm).1, _, by simpa [Nat.dvd_one.mp hv] using he⟩
  have uniq := Sparse139.unique_consumers (D := 1)
    (fun r hmem ↦ ⟨(hr r hmem).1,(hr r hmem).2,(hr r hmem).1.not_dvd_one⟩) hpart
  let A : ℚ := ∏ p ∈ R, (1+1/(p:ℚ))
  have hsupp : 0 < support R := Finset.prod_pos (fun p hp ↦ (hr p hp).1.pos)
  have hA : A = (shifts R : ℚ) / (support R : ℚ) := by
    simp only [A, shifts, support, Nat.cast_prod, Nat.cast_add, Nat.cast_one, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hn : (p:ℚ) ≠ 0 := by exact_mod_cast (hr p hp).1.ne_zero
    field_simp
    ring
  apply no_zero_component hs.odd (by have := hs.large; omega) hu2 L A
  · rw [hA, ← pow_mul, ← hu]
    have hq : (((2:ℚ)^b+1)*2^a)*(shifts R:ℚ) =
        (((2:ℚ)^a+1)*2^b)*(support R:ℚ) := by exact_mod_cast h
    have hpos : (0:ℚ)<support R := by exact_mod_cast hsupp
    field_simp
    linarith only [hq]
  · exact hleaf
  · intro q hq
    have hm := (Finset.mem_filter.mp hq).1
    have hs : ({q} : Finset ℕ) ⊆ R := Finset.singleton_subset_iff.mpr hm
    simpa [A] using Finset.prod_le_prod_of_subset_of_one_le (f := fun i : ℕ ↦ 1+1/(i:ℚ))
      hs (fun _ _ ↦ by positivity) (fun i _ _ ↦ by exact le_add_of_nonneg_right (by positivity))
  · apply (Core19181Reflection.root_product hr uniq).trans_eq
    apply Finset.prod_congr rfl
    intro q hq
    have hv := (hleaf q hq).1.one_lt
    have hv' : (1:ℚ) < q := by exact_mod_cast hv
    change 1 + 2/((q:ℚ)-1) = ((q:ℚ)+1)/((q:ℚ)-1)
    field_simp [ne_of_gt (sub_pos.mpr hv')]
    ring

private lemma finite_bounded_radical (X : Set ℕ) (B : ℕ) (hpos : ∀ a ∈ X, 0<a)
    (hbound : ∀ a ∈ X, ∀ l ∈ a.primeFactors, l ≤ B)
    (hanti : ∀ a ∈ X, ∀ b ∈ X, a ∣ b → a=b) : X.Finite := by
  classical
  let f (a : ℕ) (i : Fin (B+1)) := a.factorization i.val
  have lift {a b : ℕ} (ha : a ∈ X) (hb : b ∈ X) (h : f a ≤ f b) : a ∣ b := by
    rw [← Nat.factorization_le_iff_dvd (hpos a ha).ne' (hpos b hb).ne']
    intro p
    by_cases hp : p ∈ a.primeFactors
    · exact h ⟨p, Nat.lt_succ_of_le (hbound a ha p hp)⟩
    · rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
      simp [not_ne_iff.mp hp]
  apply (Set.finite_image_iff (f := f) (fun a ha b hb e ↦ hanti a ha b hb (lift ha hb e.le))).mp
  apply WellQuasiOrderedLE.finite_of_isAntichain
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ hn hle
  exact hn (congrArg f (hanti a ha b hb (lift ha hb hle)))

end CoreOddComparison

open CoreOddComparison in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R3_H2_R2.H1 := by
  intro c hc _ _
  let C := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let X : Set ℕ := {a | ¬3 ∣ a ∧ ∃ S, Balance c C a S ∧
    ∀ p ∈ S, p ≠ 3 → Odd ((1+p).factorization 2)}
  suffices hX : X.Finite by
    apply hX.subset
    rintro a ⟨ha,h5,ha3,S,_,_,_,hp,he,hr⟩
    rw [Core42255027.sigma_power_two_times ha.pos hc hc.pos.ne'] at he
    exact ⟨ha3,S,⟨ha,h5,hp,he⟩, fun p hm hn ↦ (hr p hm hn).2⟩
  have hC : 0<C := Finset.prod_pos (fun _ _ ↦ by positivity)
  apply finite_bounded_radical X c
  · rintro a ⟨_,S,hs,_⟩
    exact hs.odd.pos
  · rintro a ⟨ha3,S,hs,hres⟩ l hl
    have hp := Nat.prime_of_mem_primeFactors hl
    have hd := Nat.dvd_of_mem_primeFactors hl
    have ho : Odd l := hp.odd_of_ne_two (fun e ↦ Nat.not_even_iff_odd.mpr hs.odd (even_iff_two_dvd.mpr (e ▸ hd)))
    obtain ⟨q,hq,hq3,hq8,hdiv,hle⟩ := index_witness hp ho (fun d ↦ ha3 (d.trans hd))
    have hdvd : q ∣ c := by
      by_contra hn
      have hm := hs.force hq (by omega) hn (((hdiv.trans (seed_dvd hs.odd hd)).mul_right C).mul_right _)
      exact Nat.not_even_iff_odd.mpr (hres q hm hq3) (even_shift_of_three_mod_eight hq8)
    exact hle.trans (Nat.le_of_dvd hc.pos hdvd)
  · rintro a ⟨_,S,hs,_⟩ b ⟨_,T,ht,_⟩ hd
    exact incomparable hC hs ht hd
