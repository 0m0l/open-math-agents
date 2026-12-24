import OMAReductions.R_oeis_a217157_R1_H1_R2_H2_R1

/-!
The five residue classes in the parent reduce to two classes modulo 51200000000.
Write n = 5u. A residue of u modulo m determines (5u)^k modulo 5^k*m.
Each hit leaf records an exponent k and a decimal digit position i.
Internal nodes successively refine u modulo twice or five times the current modulus.
The five starting classes are from the preceding reduction by @mushfique-dgist.
The digit formula is from the first reduction by @loopstudioapp.
Sequence and conjecture: https://oeis.org/A217157.
The new certificates cover 15,623 of 15,625 lifts of the five starting classes.
-/

namespace OMA.R_oeis_a217157_R1_H1_R2_H2_R1_H2_R1

open OMA.S_oeis_a217157 (HasRepeatedDigit)

private abbrev Win (n : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k)

private abbrev Classified (n : ℕ) : Prop :=
  Win n ∨ n % 51200000000 = 9141807105 ∨ n % 51200000000 = 19381807105

private inductive Tree where
  | hit (k i : ℕ)
  | two (a b : Tree)
  | five (a b c d e : Tree)
  | left
  | right

private def checks : Tree → ℕ → ℕ → Bool
  | .hit k i, m, r =>
      let z := (5*r)^k
      decide (1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ 5^k*m ∧ 10^(i+1) ≤ z ∧
        z / 10^i % 10 = z / 10^(i+1) % 10)
  | .two a b, m, r => checks a (m*2) r && checks b (m*2) (r+m)
  | .five a b c d e, m, r =>
      checks a (m*5) r && checks b (m*5) (r+m) && checks c (m*5) (r+m*2) &&
        checks d (m*5) (r+m*3) && checks e (m*5) (r+m*4)
  | .left, m, r => decide (m = 10240000000 ∧ r = 1828361421)
  | .right, m, r => decide (m = 10240000000 ∧ r = 3876361421)

private theorem digit_mod (x i d : ℕ) (hi : i < d) :
    x / 10^i % 10 = x % 10^d / 10^i % 10 := by
  have hd : 10^d = 10^i * 10^(d-i) := by rw [← pow_add, Nat.add_sub_of_le hi.le]
  rw [hd, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))]

private theorem checks_sound {u : ℕ} (t : Tree) :
    ∀ m r, checks t m r = true → u % m = r → Classified (5*u) := by
  induction t with
  | hit k i =>
    intro m r hc hr
    obtain ⟨hk, hk', hd, hs, he⟩ := of_decide_eq_true hc
    have hu : u ≡ r [MOD m] := (Nat.mod_modEq u m).symm.trans (by rw [hr])
    have hpow : (5*u)^k ≡ (5*r)^k [MOD 10^(i+2)] := by
      rw [mul_pow, mul_pow]
      exact ((hu.pow k).mul_left' (5^k)).of_dvd hd
    have hrle : r ≤ u := hr ▸ Nat.mod_le _ _
    have hl : i+1 < (Nat.digits 10 ((5*u)^k)).length := by
      rw [Nat.lt_digits_length_iff (by decide : 1 < 10)]
      exact hs.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hrle) _)
    left
    refine ⟨k, hk, hk', i, hl, ?_⟩
    rw [OMA.R_oeis_a217157_R1.digit_eq _ _ (by omega), OMA.R_oeis_a217157_R1.digit_eq _ _ hl]
    change (5*u)^k % 10^(i+2) = (5*r)^k % 10^(i+2) at hpow
    simpa only [digit_mod ((5*u)^k) i (i+2) (by omega),
      digit_mod ((5*u)^k) (i+1) (i+2) (by omega), hpow,
      ← digit_mod ((5*r)^k) i (i+2) (by omega),
      ← digit_mod ((5*r)^k) (i+1) (i+2) (by omega)] using he
  | left =>
    intro m r hc hr
    obtain ⟨rfl, rfl⟩ := of_decide_eq_true hc
    right
    left
    change (5*u) % (5*10240000000) = 5*1828361421
    rw [Nat.mul_mod_mul_left, hr]
  | right =>
    intro m r hc hr
    obtain ⟨rfl, rfl⟩ := of_decide_eq_true hc
    right
    right
    change (5*u) % (5*10240000000) = 5*3876361421
    rw [Nat.mul_mod_mul_left, hr]
  | two a b ia ib =>
    intro m r hc hr
    obtain ⟨ca, cb⟩ := Bool.and_eq_true_iff.mp hc
    have hj : u / m % 2 < 2 := Nat.mod_lt _ (by decide)
    have eqn := @Nat.mod_mul m 2 u
    rw [hr] at eqn
    rcases (by omega : u/m%2 = 0 ∨ u/m%2 = 1) with h|h
    · exact ia _ _ ca (by simpa [h] using eqn)
    · exact ib _ _ cb (by simpa [h] using eqn)
  | five a b c d e ia ib ic id ie =>
    intro m r hc hr
    simp only [checks, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨ca, cb⟩, cc⟩, cd⟩, ce⟩ := hc
    have hj : u/m%5 < 5 := Nat.mod_lt _ (by decide)
    have eqn := @Nat.mod_mul m 5 u
    rw [hr] at eqn
    rcases (by omega : u/m%5 = 0 ∨ u/m%5 = 1 ∨ u/m%5 = 2 ∨ u/m%5 = 3 ∨ u/m%5 = 4) with h|h|h|h|h
    · exact ia _ _ ca (by simpa [h] using eqn)
    · exact ib _ _ cb (by simpa [h] using eqn)
    · exact ic _ _ cc (by simpa [h] using eqn)
    · exact id _ _ cd (by simpa [h] using eqn)
    · exact ie _ _ ce (by simpa [h] using eqn)

private def class59393 : Tree :=
  (.five
    (.five (.hit 2 4) (.hit 5 7) (.hit 5 7) (.hit 5 7) (.hit 1 3))
    (.hit 3 4)
    (.five
      (.hit 9 11)
      (.five
        (.five (.hit 5 9) (.hit 4 8) (.hit 1 5) (.hit 5 9) (.hit 3 7))
        (.hit 7 10)
        (.five
          (.five (.hit 7 12) (.hit 10 15) (.hit 8 13) (.hit 4 9) (.hit 3 8))
          (.hit 2 6)
          (.hit 7 11)
          (.two (.hit 12 16) (.hit 12 16))
          (.five .left .right (.hit 3 8) (.hit 2 7) (.hit 6 11)))
        (.hit 2 5)
        (.hit 1 4))
      (.hit 3 5)
      (.hit 2 4)
      (.hit 7 9))
    (.hit 1 2)
    (.hit 11 12))
private def class124929 : Tree :=
  (.five
    (.five
      (.hit 3 5)
      (.hit 2 4)
      (.hit 7 9)
      (.hit 9 11)
      (.five
        (.hit 2 5)
        (.hit 1 4)
        (.five (.hit 5 9) (.hit 3 7) (.hit 5 9) (.hit 4 8) (.hit 1 5))
        (.hit 7 10)
        (.five
          (.two (.hit 12 16) (.hit 12 16))
          (.five
            (.hit 3 8)
            (.hit 2 7)
            (.hit 6 11)
            (.two
              (.five (.hit 10 16) (.hit 10 16) (.hit 10 16) (.hit 10 16) (.hit 10 16))
              (.five (.hit 10 16) (.hit 10 16) (.hit 10 16) (.hit 10 16) (.hit 10 16)))
            (.two (.two (.hit 13 17) (.hit 14 17)) (.hit 11 16)))
          (.hit 11 15)
          (.hit 2 6)
          (.hit 7 11))))
    (.hit 1 2)
    (.hit 11 12)
    (.five (.hit 5 7) (.hit 1 3) (.hit 2 4) (.hit 5 7) (.hit 5 7))
    (.hit 3 4))
private def class19969 : Tree :=
  (.five
    (.hit 1 2)
    (.five (.hit 3 5) (.hit 7 9) (.hit 1 3) (.hit 8 10) (.hit 12 14))
    (.hit 7 8)
    (.hit 3 4)
    (.hit 9 10))
private def class85505 : Tree :=
  (.five
    (.hit 7 8)
    (.hit 3 4)
    (.hit 9 10)
    (.hit 1 2)
    (.five (.hit 8 10) (.hit 12 14) (.hit 3 5) (.hit 7 9) (.hit 1 3)))
private def class118273 : Tree :=
  (.five (.hit 13 14) (.hit 7 8) (.hit 3 4) (.hit 9 10) (.hit 1 2))

private theorem initial {n r : ℕ} (h : n % 1000 = 105)
    (h2 : n % 131072 = r % 131072) (h5 : 105 % 125 = r % 125) :
    n ≡ r [MOD (125 * 131072)] := by
  apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 125 131072)).mp
  refine ⟨?_, h2⟩
  change n % 125 = r % 125
  rw [← Nat.mod_mod_of_dvd n (by decide : 125 ∣ 1000), h, h5]

private theorem classify_initial {n r : ℕ} (t : Tree)
    (hn : n % 1000 = 105) (hn2 : n % 131072 = (5*r) % 131072)
    (h5 : 105 % 125 = (5*r) % 125) (hr : r < 3276800)
    (hc : checks t 3276800 r = true) : Classified n := by
  have five : 5 ∣ n := Nat.dvd_of_mod_eq_zero (by
    rw [← Nat.mod_mod_of_dvd n (by decide : 5 ∣ 1000), hn])
  obtain ⟨u, rfl⟩ := five
  have hrn := initial hn hn2 h5
  change (5*u) % (5*3276800) = (5*r) % (5*3276800) at hrn
  rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_eq_of_lt hr] at hrn
  exact checks_sound t _ _ hc (by omega)

/-- Every base in the parent classes succeeds or belongs to one of the two surviving classes. -/
theorem cover : ∀ n : ℕ, 2 < n → n%1000 = 105 →
    n%131072 ∈ ([59393,124929,19969,85505,118273] : List ℕ) →
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k)) ∨
      n % 51200000000 = 9141807105 ∨ n % 51200000000 = 19381807105 := by
  intro n _ hn hn2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn2
  rcases hn2 with h|h|h|h|h
  · exact classify_initial (r := 3183821) class59393 hn h (by decide) (by decide) (by decide +kernel)
  · exact classify_initial (r := 1545421) class124929 hn h (by decide) (by decide) (by decide +kernel)
  · exact classify_initial (r := 2966221) class19969 hn h (by decide) (by decide) (by decide +kernel)
  · exact classify_initial (r := 1327821) class85505 hn h (by decide) (by decide) (by decide +kernel)
  · exact classify_initial (r := 2147021) class118273 hn h (by decide) (by decide) (by decide +kernel)

def H1 : Prop := ∀ n : ℕ, n % 51200000000 = 9141807105 →
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k)

def H2 : Prop := ∀ n : ℕ, n % 51200000000 = 19381807105 →
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k)

theorem main : H1 → H2 → OMA.R_oeis_a217157_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 n hn hc ht
  rcases cover n hn hc ht with win | left | right
  · exact win
  · exact h1 n left
  · exact h2 n right

end OMA.R_oeis_a217157_R1_H1_R2_H2_R1_H2_R1
