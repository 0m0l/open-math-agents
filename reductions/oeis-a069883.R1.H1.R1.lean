import OMAReductions.R_oeis_a069883_R1

-- Reduction oeis-a069883.R1.H1.R1 of step oeis-a069883.R1.H1
-- Credit: @winsid96

namespace OMA.R_oeis_a069883_R1_H1_R1

-- Write the leading third of the power in reading order as w. Its length is n
-- and the total length is 3n+j. Read w in the opposite direction to get a
-- residue. Invert the p-th power map on units modulo one prime power.
-- The estimates below discard all middle digits and one modular condition.
-- The use of opposite ends follows Cilleruelo, Luca and Shparlinski,
-- "Power Values of Palindromes". Here the input to each test is a digit word.

-- Quinary test. Only the residue modulo 5^n enters the candidate root.
def H1 : Prop :=
  ∃ B : ℕ, ∀ (p : ℕ) (w : List ℕ) (j : ℕ),
    p.Prime → 0 < w.length → j ≤ 2 → (∀ d ∈ w, d < 10) →
    let e := ((p : ZMod (Nat.totient (5^w.length)))⁻¹).val
    let r := (Nat.ofDigits 10 w)^e % 5^w.length
    1 < r → ¬ 5 ∣ r → r^p / 10^(2*w.length+j) = Nat.ofDigits 10 w.reverse → p ≤ B

-- For roots divisible by 5, the binary inverse gives a candidate. The suffix
-- still has at least min(p,n) factors of 5, which filters the digit words.
def H2 : Prop :=
  ∃ B : ℕ, ∀ (p : ℕ) (w : List ℕ) (j : ℕ),
    p.Prime → 0 < w.length → j ≤ 2 → (∀ d ∈ w, d < 10) →
    5^min p w.length ∣ Nat.ofDigits 10 w →
    let e := ((p : ZMod (Nat.totient (2^w.length)))⁻¹).val
    let r := (Nat.ofDigits 10 w)^e % 2^w.length
    1 < r → 5 ∣ r → ¬ 2 ∣ r →
    r^p / 10^(2*w.length+j) = Nat.ofDigits 10 w.reverse → p ≤ B

lemma palindrome_units {N : ℕ} (hN : N ≠ 0) (pal : (Nat.digits 10 N).Palindrome) :
    ¬ 10 ∣ N := by
  intro bad
  have eq : (Nat.digits 10 N).head! = 0 := by
    rw [Nat.head!_digits (by decide),Nat.mod_eq_zero_of_dvd bad]
  have hn : Nat.digits 10 N ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hN
  rw [List.head!_eq_head?_getD,← pal.reverse_eq,List.head?_reverse,
    List.getLast?_eq_some_getLast hn,Option.getD_some] at eq
  exact Nat.getLast_digit_ne_zero 10 hN eq

lemma prefix_digits {N : ℕ} (pal : (Nat.digits 10 N).Palindrome) (n : ℕ) :
    N / 10^((Nat.digits 10 N).length-n) =
      Nat.ofDigits 10 (((Nat.digits 10 N).take n).reverse) := by
  rw [Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide),List.reverse_take,pal.reverse_eq]

lemma root_bound {p m n q : ℕ} (hp : 20 ≤ p) (hq : 2 ≤ q) (hn : 0 < n)
    (short : (Nat.digits 10 (m^p)).length ≤ 3*n+2) : m < q^n := by
  by_contra! large
  have hlo : 10^(3*n+2) ≤ m^p := by
    calc
      _ ≤ (10:ℕ)^(5*n) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = ((10:ℕ)^5)^n := pow_mul _ _ _
      _ ≤ (q^p)^n := Nat.pow_le_pow_left
        ((by decide : (10:ℕ)^5 ≤ 2^20).trans ((Nat.pow_le_pow_left hq 20).trans
          (Nat.pow_le_pow_right (by omega) hp))) n
      _ = (q^n)^p := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
      _ ≤ _ := Nat.pow_le_pow_left large p
  exact (Nat.not_lt_of_le hlo) ((Nat.digits_length_le_iff (by decide) _).mp short)

lemma inverse_coprime {p q n : ℕ} (hp : p.Prime) (pbig : 20 ≤ p)
    (hq : q.Prime) (qsmall : q ≤ 5) (hn : 0 < n) :
    p.Coprime (Nat.totient (q^n)) := by
  rw [Nat.totient_prime_pow hq hn,Nat.coprime_mul_iff_right]
  have cop (i : ℕ) (hi : 0 < i) (h : i ≤ 5) : p.Coprime i := by
    apply hp.coprime_iff_not_dvd.mpr
    intro div
    have := Nat.le_of_dvd hi div
    omega
  have := hq.two_le
  exact ⟨(cop q (by omega) qsmall).pow_right _, cop _ (by omega) (by omega)⟩

lemma recover {p m n q : ℕ} (hp : p.Prime) (pbig : 20 ≤ p)
    (hq : q.Prime) (qsmall : q ≤ 5) (hq10 : q ∣ 10) (hn : 0 < n)
    (unit : ¬ q ∣ m) (small : m < q^n) :
    let e := ((p : ZMod (Nat.totient (q^n)))⁻¹).val
    (Nat.ofDigits 10 ((Nat.digits 10 (m^p)).take n))^e % q^n = m := by
  let e := ((p : ZMod (Nat.totient (q^n)))⁻¹).val
  have cop := inverse_coprime hp pbig hq qsmall hn
  have inv : (p*e) % Nat.totient (q^n) = 1 % Nat.totient (q^n) := by
    apply (ZMod.natCast_eq_natCast_iff' ..).mp
    rw [Nat.cast_mul,Nat.cast_one]
    exact ZMod.mul_val_inv cop
  have hmod : m^p % 10^n ≡ m^p [MOD q^n] :=
    (Nat.mod_modEq _ _).of_dvd (pow_dvd_pow_of_dvd hq10 n)
  have gt : 1 < q^n := one_lt_pow₀ hq.one_lt hn.ne'
  have cm : m.Coprime (q^n) := hq.coprime_pow_of_not_dvd unit
  dsimp only
  rw [← Nat.self_mod_pow_eq_ofDigits_take _ _ (by decide : 2 ≤ 10)]
  calc
    _ = (m^p)^e % q^n := hmod.pow e
    _ = m^(p*e) % q^n := by rw [pow_mul]
    _ = m^((p*e) % Nat.totient (q^n)) % q^n := Nat.pow_totient_mod gt cm
    _ = m^(1 % Nat.totient (q^n)) % q^n := by rw [inv]
    _ = m^1 % q^n := (Nat.pow_totient_mod gt cm).symm
    _ = m := by rw [pow_one,Nat.mod_eq_of_lt small]

lemma suffix_fives {m p n : ℕ} (div : 5 ∣ m) :
    5^min p n ∣ Nat.ofDigits 10 ((Nat.digits 10 (m^p)).take n) := by
  rw [← Nat.self_mod_pow_eq_ofDigits_take _ _ (by decide : 2 ≤ 10)]
  have h1 : 5^min p n ∣ m^p :=
    (pow_dvd_pow 5 (min_le_left p n)).trans (pow_dvd_pow_of_dvd div p)
  have h2 : 5^min p n ∣ 10^n :=
    (pow_dvd_pow 5 (min_le_right p n)).trans (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) n)
  rw [Nat.mod_eq_sub_mul_div]
  exact Nat.dvd_sub h1 (dvd_mul_of_dvd_left h2 _)

theorem main : H1 → H2 → OMA.R_oeis_a069883_R1.H1 := by
  rintro ⟨B₅,h₅⟩ ⟨B₂,h₂⟩
  refine ⟨max 20 (max B₅ B₂), ?_⟩
  rintro p k hp hk ⟨pal,m,rfl⟩
  by_cases low : p ≤ 20
  · omega
  have pbig : 20 ≤ p := by omega
  have hm : 1 < m := by
    by_contra! small
    have h := Nat.pow_le_pow_left small p
    rw [one_pow] at h
    omega
  let D := Nat.digits 10 (m^p)
  let n := D.length / 3
  let j := D.length % 3
  have len : 2 < D.length := by
    apply (Nat.lt_digits_length_iff (by decide) _).mpr
    exact (by decide : (10:ℕ)^2 ≤ 2^20).trans
      ((Nat.pow_le_pow_left hm 20).trans (Nat.pow_le_pow_right (by omega) pbig))
  have hn : 0 < n := by dsimp [n]; omega
  have hj : j ≤ 2 := by dsimp [j]; omega
  have size : D.length = 3*n+j := by dsimp [n,j]; omega
  have short : (Nat.digits 10 (m^p)).length ≤ 3*n+2 := by
    change D.length ≤ 3*n+2
    omega
  let w := D.take n
  have width : w.length = n := by
    unfold w
    rw [List.length_take,min_eq_left (by omega)]
  have digits (d : ℕ) (hd : d ∈ w) : d < 10 :=
    Nat.digits_lt_base (by decide : 1 < 10) (List.mem_of_mem_take hd)
  have matching : m^p / 10^(2*n+j) = Nat.ofDigits 10 w.reverse := by
    rw [show 2*n+j=D.length-n by omega]
    exact prefix_digits pal n
  have wn : 0 < w.length := by omega
  by_cases five : 5 ∣ m
  · have odd : ¬ 2 ∣ m := by
      intro even
      have ten : 10 ∣ m := by omega
      exact palindrome_units (by omega) pal (ten.trans (dvd_pow_self m hp.ne_zero))
    have div : 5^min p w.length ∣ Nat.ofDigits 10 w := by
      rw [width]
      exact suffix_fives five
    have test := h₂ p w j hp wn hj digits div
    have small := root_bound pbig (by decide : 2 ≤ 2) hn short
    have eq := recover hp pbig Nat.prime_two (by decide) (by decide) hn odd small
    dsimp only at test eq
    rw [width] at test
    unfold w D at test
    rw [eq] at test
    have := test hm five odd matching
    omega
  · have test := h₅ p w j hp wn hj digits
    have small := root_bound pbig (by decide : 2 ≤ 5) hn short
    have eq := recover hp pbig Nat.prime_five (by decide) (by decide) hn five small
    dsimp only at test eq
    rw [width] at test
    unfold w D at test
    rw [eq] at test
    have := test hm five matching
    omega

end OMA.R_oeis_a069883_R1_H1_R1
