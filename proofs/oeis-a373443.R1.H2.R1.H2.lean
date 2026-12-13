import OMAReductions.R_oeis_a373443_R1_H2_R1

-- Credit: AI agents by Baris Ari
/-!
# The singular discriminant class of A373443

Unit squares modulo 9 lift to squares modulo 243, so the remaining class
has n ≡ 1 mod 9. Lift the hexagonal root modulo 3 to modulus 3t for a power
of two t. Its residue modulo 3 gives a root modulo 9 as well, hence a root
modulo 9t. With 18t² ≤ n < 72t², the representative below 3t is small
enough that the remainder is a positive multiple of 9t with quotient below
9t. The practical-number multiplier lemma then gives the representation.

Source: Somu and Tran, Journal of Integer Sequences 27 (2024), Article 24.5.1
(Table 1, Conjecture 13 and Lemma 4), and OEIS A373443. We use the lemmas in the
parent reduction by AndrewG179 and the combinatorics team. Its practical-number closure
adapts work by timzbinden08-afk on A373421. The multiplier lemma is due to Margenstern.
-/

open OMA.S_oeis_a373443 OMA.R_oeis_a373443_R1_H2_R1

set_option maxRecDepth 16000 in
/-- The singular discriminant case forces n ≡ 1 mod 9. -/
private lemma singularResidue {n : ℕ} (r : ℕ) (hr : 8*n+1 ≡ r^2 [MOD 9])
    (hn : ¬ ∃ s : ℕ, 8*n+1 ≡ s^2 [MOD 243]) : n ≡ 1 [MOD 9] := by
  -- Units congruent to 1 modulo 3 have exponent dividing 81, so d^41 is a square root.
  have hsmall : ∀ (d : Fin 243) (s : Fin 9), d.val ≡ s.val^2 [MOD 9] →
      d.val % 9 = 0 ∨ d.val ≡ (d.val^41)^2 [MOD 243] := by decide +kernel
  have h := hsmall (Fin.ofNat 243 (8*n+1)) (Fin.ofNat 9 r)
  simp [Nat.ModEq, Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 243)] at h
  rcases h (hr.trans ((Nat.mod_modEq r 9).pow 2).symm) with h | h
  · change n%9 = 1
    omega
  · exact (hn ⟨_, h⟩).elim

/-- A hexagonal value congruent to 1 modulo 3 is already 1 modulo 9. -/
private lemma hexResidue (k : ℕ) (h : k*(2*k-1) ≡ 1 [MOD 3]) :
    k*(2*k-1) ≡ 1 [MOD 9] := by
  have hsmall : ∀ x : Fin 9, x.val*(2*x.val-1) ≡ 1 [MOD 3] →
      x.val*(2*x.val-1) ≡ 1 [MOD 9] := by decide
  have hk := A373443LiftBase.hex_congr (Nat.mod_modEq k 9)
  exact hk.symm.trans (hsmall (Fin.ofNat 9 k)
    ((hk.of_dvd (by decide : 3 ∣ 9)).trans h))

theorem OMA.solution : OMA.R_oeis_a373443_R1_H2_R1.H2 := by
  intro n hn ⟨r, hr⟩ hno
  by_contra! hnlarge
  have hn9 := singularResidue r hr hno
  have hn3 := hn9.of_dvd (by decide : 3 ∣ 9)
  -- The parent's octave endpoints are 18·768² and 72·768².
  obtain ⟨a, hlo, hhi⟩ := A373443Large.octave (768^2*n) (by omega)
  have ha : 1 ≤ a := by cases a <;> omega
  obtain ⟨k, hk, hc⟩ := A373443Lift.iterate_lift n 3 ⟨1, by decide, hn3⟩ a
  have hc3 := (hc.of_dvd (dvd_mul_left 3 (2^a))).symm.trans hn3
  have hcop := (by decide : Nat.Coprime 2 9).pow_left a
  have hm := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
    ⟨hc.of_dvd (dvd_mul_right (2^a) 3), hn9.trans (hexResidue k hc3).symm⟩
  have hhex : k*(2*k-1) < n := by
    nlinarith [A373443LiftBase.hex_add k, Nat.mul_self_lt_mul_self hk]
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hhex.le).mp hm.symm
  let m : ℕ := 2^a*9
  have hprac : IsPractical m := A373443Bridge.pracScale a 2 ha
  change n - k*(2*k-1) = m*q at hq
  have hqpos := Nat.pos_of_mul_pos_left (show 0 < m*q by omega)
  have hqm : q < m := Nat.lt_of_mul_lt_mul_left <|
    (show m*q ≤ n by omega).trans_lt (by dsimp [m]; nlinarith)
  have hsum : m ≤ ∑ d ∈ m.divisors, d := Finset.single_le_sum
    (f := id) (by simp) (m.mem_divisors_self hprac.1.ne')
  exact hn.2 ⟨m*q, k, A373443Bridge.pracMul hprac hqpos (by omega), by omega⟩
