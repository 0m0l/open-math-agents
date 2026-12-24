import OMAReductions.R_oeis_a393306_R1

/-!
# Fixed-suffix pandigital prime quotients in even bases 4 through 26

This certifies existence in twelve bases; the quotient need not be the greatest.
The witness search is not trusted: Lean checks the permutations, the exact
quotients, and the standard Lucas primality certificates.

The modular-power and certificate helpers are adapted from @i-kacba's merged
`reductions/oeis-a253176.R1.lean`, as in the A122707 certificate.
-/

-- Credit: @kimihiro64

namespace OMA.R_oeis_a393306_R1_H1_R1


private def modPower (a n m : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
    (fun b _ t => (if b then a * (t * t) else t * t) % m) n

private theorem cast_modPower (a n m : ℕ) :
    (modPower a n m : ZMod m) = (a : ZMod m) ^ n := by
  induction n using Nat.binaryRec with
  | zero => simp [modPower, ZMod.natCast_mod]
  | bit b n ih =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    change (((if b then a * (modPower a n m * modPower a n m)
      else modPower a n m * modPower a n m) % m : ℕ) : ZMod m) =
      (a : ZMod m) ^ (n.bit b)
    rw [ZMod.natCast_mod]
    cases b
    · simp [Nat.bit, two_mul, pow_add, ih]
    · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]

private theorem modPower_lt (a n m : ℕ) (hm : 0 < m) : modPower a n m < m := by
  induction n using Nat.binaryRec with
  | zero => exact Nat.mod_lt _ hm
  | bit b n _ =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    exact Nat.mod_lt _ hm

private theorem mem_prime_factors {q : ℕ} (hq : q.Prime) (factors : List ℕ)
    (hf : ∀ d ∈ factors, Nat.Prime d) (h : q ∣ factors.prod) : q ∈ factors := by
  induction factors with
  | nil => exact (hq.not_dvd_one h).elim
  | cons d ds ih =>
    rcases hq.dvd_mul.mp (show q ∣ d * ds.prod from h) with hd | hd
    · exact List.mem_cons.mpr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hq (hf d (by simp))).mp hd))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => hf x (by simp [hx])) hd))

private theorem prime_from_factors (N a : ℕ) (factors : List ℕ) (hN : 1 < N)
    (hprod : factors.prod = N - 1) (hf : ∀ d ∈ factors, Nat.Prime d)
    (hfirst : modPower a (N - 1) N = 1)
    (hrest : ∀ d ∈ factors, modPower a ((N - 1) / d) N ≠ 1) : N.Prime := by
  apply lucas_primality N (a : ZMod N)
  · simpa only [hfirst, Nat.cast_one] using (cast_modPower a (N - 1) N).symm
  · intro q hq hd hpow
    have hmem := mem_prime_factors hq factors hf (hprod.symm ▸ hd)
    have hcast : (modPower a ((N - 1) / q) N : ZMod N) = (1 : ℕ) := by
      rw [cast_modPower, Nat.cast_one, hpow]
    have hcong := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hlt : modPower a ((N - 1) / q) N < N := modPower_lt a _ N (by omega)
    exact hrest q hmem (by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt hN] using hcong)



private structure Cert where
  p : ℕ
  base : ℕ
  fs : List ℕ

private def checkPrimes : List Cert → List ℕ → Bool
  | [], _ => true
  | r :: rs, known =>
    decide (1 < r.p ∧ r.fs.prod = r.p - 1 ∧ (∀ a ∈ r.fs, a ∈ known) ∧
      modPower r.base (r.p - 1) r.p = 1 ∧
      (∀ a ∈ r.fs, modPower r.base ((r.p - 1) / a) r.p ≠ 1)) &&
    checkPrimes rs (r.p :: known)

private theorem checkPrimes_sound (table : List Cert) (known : List ℕ)
    (hk : ∀ p ∈ known, Nat.Prime p) (h : checkPrimes table known = true) :
    ∀ p ∈ table.map Cert.p ++ known, Nat.Prime p := by
  induction table generalizing known with
  | nil => simpa using hk
  | cons r rs ih =>
    simp only [checkPrimes, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, hr⟩ := h
    have hprime := prime_from_factors r.p r.base r.fs h1 h2
      (fun a ha => hk a (h3 a ha)) h4 h5
    have hs : ∀ p ∈ r.p :: known, Nat.Prime p := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hprime
      · exact hk p hp
    intro p hp
    apply ih (r.p :: known) hs hr p
    simpa only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append,
      or_assoc, or_comm, or_left_comm] using hp

private def certificates : List Cert := [
  ⟨3, 2, [2]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨47, 5, [2, 23]⟩,
  ⟨59, 2, [2, 29]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨67, 2, [2, 3, 11]⟩,
  ⟨71, 7, [2, 5, 7]⟩,
  ⟨73, 5, [2, 2, 2, 3, 3]⟩,
  ⟨79, 3, [2, 3, 13]⟩,
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨109, 6, [2, 2, 3, 3, 3]⟩,
  ⟨131, 2, [2, 5, 13]⟩,
  ⟨137, 3, [2, 2, 2, 17]⟩,
  ⟨139, 2, [2, 3, 23]⟩,
  ⟨173, 2, [2, 2, 43]⟩,
  ⟨179, 2, [2, 89]⟩,
  ⟨197, 2, [2, 2, 7, 7]⟩,
  ⟨199, 3, [2, 3, 3, 11]⟩,
  ⟨223, 3, [2, 3, 37]⟩,
  ⟨229, 6, [2, 2, 3, 19]⟩,
  ⟨233, 3, [2, 2, 2, 29]⟩,
  ⟨251, 6, [2, 5, 5, 5]⟩,
  ⟨277, 5, [2, 2, 3, 23]⟩,
  ⟨311, 17, [2, 5, 31]⟩,
  ⟨503, 5, [2, 251]⟩,
  ⟨523, 2, [2, 3, 3, 29]⟩,
  ⟨613, 2, [2, 2, 3, 3, 17]⟩,
  ⟨659, 2, [2, 7, 47]⟩,
  ⟨661, 2, [2, 2, 3, 5, 11]⟩,
  ⟨1039, 3, [2, 3, 173]⟩,
  ⟨1373, 2, [2, 2, 7, 7, 7]⟩,
  ⟨1613, 3, [2, 2, 13, 31]⟩,
  ⟨1667, 2, [2, 7, 7, 17]⟩,
  ⟨1723, 3, [2, 3, 7, 41]⟩,
  ⟨1867, 2, [2, 3, 311]⟩,
  ⟨2297, 5, [2, 2, 2, 7, 41]⟩,
  ⟨2311, 3, [2, 3, 5, 7, 11]⟩,
  ⟨2503, 3, [2, 3, 3, 139]⟩,
  ⟨2549, 2, [2, 2, 7, 7, 13]⟩,
  ⟨3019, 2, [2, 3, 503]⟩,
  ⟨4157, 2, [2, 2, 1039]⟩,
  ⟨4289, 3, [2, 2, 2, 2, 2, 2, 67]⟩,
  ⟨4519, 3, [2, 3, 3, 251]⟩,
  ⟨6073, 10, [2, 2, 2, 3, 11, 23]⟩,
  ⟨7757, 2, [2, 2, 7, 277]⟩,
  ⟨8741, 2, [2, 2, 5, 19, 23]⟩,
  ⟨13931, 2, [2, 5, 7, 199]⟩,
  ⟨20393, 3, [2, 2, 2, 2549]⟩,
  ⟨62057, 3, [2, 2, 2, 7757]⟩,
  ⟨77419, 2, [2, 3, 3, 11, 17, 23]⟩,
  ⟨78101, 2, [2, 2, 5, 5, 11, 71]⟩,
  ⟨145753, 7, [2, 2, 2, 3, 6073]⟩,
  ⟨611791, 11, [2, 3, 5, 20393]⟩,
  ⟨955153, 7, [2, 2, 2, 2, 3, 3, 3, 3, 11, 67]⟩,
  ⟨1564151, 7, [2, 5, 5, 7, 41, 109]⟩,
  ⟨2347831, 6, [2, 3, 3, 5, 19, 1373]⟩,
  ⟨3768847, 3, [2, 3, 139, 4519]⟩,
  ⟨122003779, 2, [2, 3, 13, 1564151]⟩,
  ⟨355662887, 5, [2, 2297, 77419]⟩,
  ⟨855393689, 3, [2, 2, 2, 1723, 62057]⟩,
  ⟨2196068023, 7, [2, 3, 3, 122003779]⟩,
  ⟨5883742481, 12, [2, 2, 2, 2, 5, 7, 11, 955153]⟩,
  ⟨38917223671, 3, [2, 3, 5, 13, 13, 19, 29, 13931]⟩,
  ⟨669701498819, 2, [2, 11, 41, 197, 3768847]⟩,
  ⟨1148791125011, 2, [2, 5, 17, 19, 355662887]⟩,
  ⟨5703745152857, 3, [2, 2, 2, 47, 199, 523, 145753]⟩,
  ⟨18631362186721, 26, [2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 79, 233, 78101]⟩,
  ⟨661634437731413, 2, [2, 2, 29, 5703745152857]⟩,
  ⟨3511335140266067, 2, [2, 179, 1667, 5883742481]⟩,
  ⟨29265443251601743, 5, [2, 3, 3, 17, 31, 37, 73, 1867, 611791]⟩,
  ⟨51003451443100609, 7, [2, 2, 2, 2, 2, 2, 3, 3, 61, 661, 2196068023]⟩,
  ⟨1138413492333026543, 5, [2, 137, 223, 18631362186721]⟩,
  ⟨20447411351867289749, 2, [2, 2, 7, 17, 61, 613, 1148791125011]⟩,
  ⟨128132101089364443787, 2, [2, 3, 3, 11, 13, 13, 61, 1613, 38917223671]⟩,
  ⟨365592739944145165313, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 51003451443100609]⟩,
  ⟨2050113617429831100593, 3, [2, 2, 2, 2, 128132101089364443787]⟩,
  ⟨32920332276506336495891, 2, [2, 5, 7, 23, 20447411351867289749]⟩,
  ⟨36142853797775839247999, 13, [2, 17, 131, 2311, 3511335140266067]⟩,
  ⟨58537500493378347993919, 3, [2, 3, 41, 47, 173, 29265443251601743]⟩,
  ⟨5201412499688001166350779, 2, [2, 79, 32920332276506336495891]⟩,
  ⟨14638355673378136726143336493, 2, [2, 2, 3, 7, 13, 229, 58537500493378347993919]⟩,
  ⟨989042603430661378429502667493, 2, [2, 2, 3, 3, 7, 2503, 4289, 365592739944145165313]⟩,
  ⟨45495959757810423407757122704679, 17, [2, 23, 989042603430661378429502667493]⟩,
  ⟨236742470144471881834901897500024777, 7, [2, 2, 2, 3, 3, 11, 659, 3019, 4157, 36142853797775839247999]⟩
]

private structure Row where
  b : ℕ
  digits : List ℕ
  p : ℕ

private def rows : List Row := [
  ⟨4, [3, 2], 59⟩,
  ⟨6, [2, 4, 3, 5], 8741⟩,
  ⟨8, [2, 3, 4, 5, 6, 7], 2347831⟩,
  ⟨10, [2, 3, 4, 5, 8, 9, 6, 7], 855393689⟩,
  ⟨12, [2, 3, 4, 5, 6, 7, 8, 11, 10, 9], 669701498819⟩,
  ⟨14, [2, 3, 4, 5, 6, 7, 8, 12, 13, 9, 11, 10], 661634437731413⟩,
  ⟨16, [2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 10, 15, 12, 14], 1138413492333026543⟩,
  ⟨18, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 16, 15], 2050113617429831100593⟩,
  ⟨20, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 16, 18], 5201412499688001166350779⟩,
  ⟨22, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 21, 20, 16, 17, 19], 14638355673378136726143336493⟩,
  ⟨24, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23, 20, 21, 19, 18], 45495959757810423407757122704679⟩,
  ⟨26, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 20, 19, 23, 25, 24], 236742470144471881834901897500024777⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Every even base from 4 through 26 has a prime quotient with fixed suffix 01. -/
theorem checked_even_bases (b : ℕ) (hb : 4 ≤ b) (he : Even b) (ht : b ≤ 26) :
    ∃ L : List ℕ, L.Perm (List.Ico 2 b) ∧
      (b ^ 2 * ((Nat.ofDigits b L + 1) / (b - 1)) - (b + 1)).Prime := by
  have good : ∀ r ∈ rows, r.digits.Perm (List.Ico 2 r.b) ∧
      r.b ^ 2 * ((Nat.ofDigits r.b r.digits + 1) / (r.b - 1)) - (r.b + 1) = r.p ∧
      r.p ∈ certificates.map Cert.p ++ [2] := by decide
  have audit : checkPrimes certificates [2] = true := by decide
  have prime2 : ∀ p ∈ ([2] : List ℕ), p.Prime := by
    intro p hp
    simp only [List.mem_singleton] at hp
    subst p
    exact Nat.prime_two
  have cov : ∀ i : Fin 12, ∃ r ∈ rows, r.b = 4 + 2 * i.val := by decide
  have beleg : b % 2 = 0 := Nat.even_iff.mp he
  let i : Fin 12 := ⟨(b - 4) / 2, by omega⟩
  obtain ⟨r, hr, hbr⟩ := cov i
  have e : r.b = b := by
    dsimp [i] at hbr
    omega
  obtain ⟨hperm, heq, hp⟩ := good r hr
  rw [e] at hperm heq
  refine ⟨r.digits, hperm, ?_⟩
  rw [heq]
  exact checkPrimes_sound certificates [2] prime2 audit r.p hp

/-- Larger bases divisible by four. -/
def H1 : Prop := ∀ b : ℕ, 26 < b → b % 4 = 0 →
    ∃ L : List ℕ, L.Perm (List.Ico 2 b) ∧
      (b ^ 2 * ((Nat.ofDigits b L + 1) / (b - 1)) - (b + 1)).Prime

/-- Larger even bases with residue two modulo four. -/
def H2 : Prop := ∀ b : ℕ, 26 < b → b % 4 = 2 →
    ∃ L : List ℕ, L.Perm (List.Ico 2 b) ∧
      (b ^ 2 * ((Nat.ofDigits b L + 1) / (b - 1)) - (b + 1)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a393306_R1.H1 := by
  intro h0 h2 b hb he
  by_cases ht : b ≤ 26
  · exact checked_even_bases b hb he ht
  · have heven := Nat.even_iff.mp he
    by_cases hm : b % 4 = 0
    · exact h0 b (by omega) hm
    · exact h2 b (by omega) (by omega)

end OMA.R_oeis_a393306_R1_H1_R1
