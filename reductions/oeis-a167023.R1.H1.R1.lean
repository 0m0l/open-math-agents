import OMAReductions.R_oeis_a167023_R1

/-!
When j is a positive multiple of 5 and q = 12*j-1 is prime,
the Lucas number at index (q-1)/2 is divisible by q. This closes
the prime-q branch of H1. The composite-q branch remains, split
according to the parity of j.

The split and field argument were identified by @loisperrigon in the desk
journal. See Blausapp (2018), Theorem 5.1, for the half-index criterion.
Credit: @kimihiro64
-/

namespace OMA.R_oeis_a167023_R1_H1_R1

private theorem lucasEval {q : ℕ} [Fact q.Prime] (a b : ZMod q)
    (hab : a+b=1) (ha : a^2=a+1) (hb : b^2=b+1) (n : ℕ) :
    ((Nat.fib n + Nat.fib (n+2) : ℕ) : ZMod q) = a^(n+1)+b^(n+1) := by
  have recPow (x : ZMod q) (hx : x^2=x+1) (k : ℕ) :
      x^(k+2)=x^(k+1)+x^k := by
    rw [pow_add x k 2, hx, mul_add, mul_one, ← pow_succ]
  refine Nat.twoStepInduction ?_ ?_ (fun n h0 h1 => ?_) n
  · simpa using hab.symm
  · change (3 : ZMod q) = a^2+b^2
    rw [ha,hb]
    linear_combination -hab
  · have hf : Nat.fib (n+2) + Nat.fib (n+2+2) =
        (Nat.fib (n+1) + Nat.fib (n+1+2)) + (Nat.fib n + Nat.fib (n+2)) := by
      have ha' := @Nat.fib_add_two n
      have hb' := @Nat.fib_add_two (n+2)
      have he : n+1+2=n+2+1 := by omega
      rw [he]
      omega
    rw [hf, Nat.cast_add, h1, h0, recPow a ha (n+1), recPow b hb (n+1)]
    ring

theorem half_lucas_dvd (j : ℕ) (hj : 2 ≤ j) (h5 : j%5=0)
    (hq : (12*j-1).Prime) :
    12*j-1 ∣ Nat.fib (6*j-2) + Nat.fib (6*j) := by
  let q := 12*j-1
  let e := 6*j-1
  letI : Fact q.Prime := ⟨hq⟩
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hq5 : q % 5 = 4 := by dsimp [q]; omega
  have hq2 : q ≠ 2 := by dsimp [q]; omega
  have hqgt : 2 < q := by dsimp [q]; omega
  have hcast : (q : ZMod 5) = (4 : ZMod 5) := by
    apply ZMod.val_injective 5
    rw [ZMod.val_natCast, hq5]
    decide
  have hsquare : IsSquare (5 : ZMod q) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=5) (q:=q)
      (by decide) hq2).mp (hcast.symm ▸ ⟨(2 : ZMod 5), by decide⟩)
  obtain ⟨s, hs⟩ := hsquare
  have hs' : s^2 = (5 : ZMod q) := by
    first | simpa [pow_two] using hs | simpa [pow_two] using hs.symm
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 q).mp h
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  let a : ZMod q := (1+s)/2
  let b : ZMod q := (1-s)/2
  have hsum : a+b=1 := by dsimp [a,b]; field_simp [htwo]; ring
  have hab : a*b = -1 := by dsimp [a,b]; field_simp [htwo]; linear_combination -hs'
  have ha : a^2 = a+1 := by dsimp [a]; field_simp [htwo]; linear_combination hs'
  have hb : b^2 = b+1 := by dsimp [b]; field_simp [htwo]; linear_combination hs'
  have hane : a ≠ 0 := by
    intro hz
    simp [hz] at hab
  have hqexp : q-1=2*e := by dsimp [q,e]; omega
  have hae : (a^e)^2=1 := by
    rw [←pow_mul, mul_comm e, ←hqexp]
    exact ZMod.pow_card_sub_one_eq_one hane
  have heodd : Odd e := ⟨3*j-1, by dsimp [e]; omega⟩
  have hprod : a^e*b^e = -1 := by rw [←mul_pow, hab, heodd.neg_one_pow]
  have hzero : a^e + b^e = 0 := by
    have haux : (a^e + b^e)*a^e = 0 := by
      calc
        _ = (a^e)^2+a^e*b^e := by ring
        _ = 0 := by rw [hae,hprod]; simp
    exact (mul_eq_zero.mp haux).resolve_right (pow_ne_zero _ hane)
  have hL := lucasEval a b hsum ha hb (6*j-2)
  have he : 6*j-2+1 = e := by dsimp [e]; omega
  have hidx : 6*j-2+2 = 6*j := by omega
  rw [he,hidx,hzero] at hL
  exact (ZMod.natCast_eq_zero_iff _ q).mp hL

theorem not_prime_lucas (j : ℕ) (hj : 2 ≤ j) (h5 : j%5=0)
    (hq : (12*j-1).Prime) : ¬ (Nat.fib (6*j-2) + Nat.fib (6*j)).Prime := by
  intro hL
  have hd := half_lucas_dvd j hj h5 hq
  have h1 := Nat.le_fib_self (n:=6*j-2) (by omega)
  have h2 := Nat.le_fib_self (n:=6*j-2+1) (by omega)
  have h3 := @Nat.fib_add_two (6*j-2)
  have hidx : 6*j-2+2 = 6*j := by omega
  rw [hidx] at h3
  have hlt : 12*j-1 < Nat.fib (6*j-2) + Nat.fib (6*j) := by omega
  rcases (Nat.dvd_prime hL).mp hd with he | he <;> omega

/-- Even j in the residual composite half-index-modulus case. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ j : ℕ, N ≤ j → j % 5 = 0 → Even j → ¬ (12*j-1).Prime →
    (6*j-1).Prime → (6*j+1).Prime →
    (Nat.fib (6*j-1)).Prime → (Nat.fib (6*j+1)).Prime →
    (Nat.fib (6*j-2) + Nat.fib (6*j)).Prime →
    ¬ (Nat.fib (6*j) + Nat.fib (6*j+2)).Prime

/-- Odd j in the residual composite half-index-modulus case. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ j : ℕ, N ≤ j → j % 5 = 0 → Odd j → ¬ (12*j-1).Prime →
    (6*j-1).Prime → (6*j+1).Prime →
    (Nat.fib (6*j-1)).Prime → (Nat.fib (6*j+1)).Prime →
    (Nat.fib (6*j-2) + Nat.fib (6*j)).Prime →
    ¬ (Nat.fib (6*j) + Nat.fib (6*j+2)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a167023_R1.H1 := by
  rintro ⟨Ne,he⟩ ⟨No,ho⟩
  refine ⟨max 2 (max Ne No), ?_⟩
  intro j hj h5 hp hm hfp hfm hL
  by_cases hq : (12*j-1).Prime
  · exact fun _ => (not_prime_lucas j (by omega) h5 hq) hL
  · rcases Nat.even_or_odd j with h | h
    · exact he j (by omega) h5 h hq hp hm hfp hfm hL
    · exact ho j (by omega) h5 h hq hp hm hfp hfm hL

end OMA.R_oeis_a167023_R1_H1_R1

