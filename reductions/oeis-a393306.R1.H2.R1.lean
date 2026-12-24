import OMAReductions.R_oeis_a393306_R1

/-!
# Fixed-suffix pandigital prime quotients in odd bases 5 through 27

This certifies existence in twelve bases; the quotient need not be the greatest.
The witness search is not trusted: Lean checks the permutations, the exact
quotients, and the standard Lucas primality certificates.

The modular-power and certificate helpers are adapted from @i-kacba's merged
`reductions/oeis-a253176.R1.lean`, as in the A122707 certificate.
-/

-- Credit: @kimihiro64

namespace OMA.R_oeis_a393306_R1_H2_R1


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
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨59, 2, [2, 29]⟩,
  ⟨67, 2, [2, 3, 11]⟩,
  ⟨71, 7, [2, 5, 7]⟩,
  ⟨83, 2, [2, 41]⟩,
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩,
  ⟨101, 2, [2, 2, 5, 5]⟩,
  ⟨103, 5, [2, 3, 17]⟩,
  ⟨127, 3, [2, 3, 3, 7]⟩,
  ⟨131, 2, [2, 5, 13]⟩,
  ⟨137, 3, [2, 2, 2, 17]⟩,
  ⟨163, 2, [2, 3, 3, 3, 3]⟩,
  ⟨167, 5, [2, 83]⟩,
  ⟨173, 2, [2, 2, 43]⟩,
  ⟨179, 2, [2, 89]⟩,
  ⟨193, 5, [2, 2, 2, 2, 2, 2, 3]⟩,
  ⟨233, 3, [2, 2, 2, 29]⟩,
  ⟨241, 7, [2, 2, 2, 2, 3, 5]⟩,
  ⟨263, 5, [2, 131]⟩,
  ⟨311, 17, [2, 5, 31]⟩,
  ⟨359, 7, [2, 179]⟩,
  ⟨379, 2, [2, 3, 3, 3, 7]⟩,
  ⟨421, 2, [2, 2, 3, 5, 7]⟩,
  ⟨433, 5, [2, 2, 2, 2, 3, 3, 3]⟩,
  ⟨521, 3, [2, 2, 2, 5, 13]⟩,
  ⟨541, 2, [2, 2, 3, 3, 3, 5]⟩,
  ⟨547, 2, [2, 3, 7, 13]⟩,
  ⟨577, 5, [2, 2, 2, 2, 2, 2, 3, 3]⟩,
  ⟨673, 5, [2, 2, 2, 2, 2, 3, 7]⟩,
  ⟨701, 2, [2, 2, 5, 5, 7]⟩,
  ⟨719, 11, [2, 359]⟩,
  ⟨743, 5, [2, 7, 53]⟩,
  ⟨821, 2, [2, 2, 5, 41]⟩,
  ⟨1117, 2, [2, 2, 3, 3, 31]⟩,
  ⟨1213, 2, [2, 2, 3, 101]⟩,
  ⟨1289, 6, [2, 2, 2, 7, 23]⟩,
  ⟨1427, 2, [2, 23, 31]⟩,
  ⟨2579, 2, [2, 1289]⟩,
  ⟨2693, 2, [2, 2, 673]⟩,
  ⟨2731, 3, [2, 3, 5, 7, 13]⟩,
  ⟨2971, 10, [2, 3, 3, 3, 5, 11]⟩,
  ⟨3109, 6, [2, 2, 3, 7, 37]⟩,
  ⟨3121, 7, [2, 2, 2, 2, 3, 5, 13]⟩,
  ⟨3331, 3, [2, 3, 3, 5, 37]⟩,
  ⟨3691, 2, [2, 3, 3, 5, 41]⟩,
  ⟨4153, 5, [2, 2, 2, 3, 173]⟩,
  ⟨5387, 2, [2, 2693]⟩,
  ⟨5851, 2, [2, 3, 3, 5, 5, 13]⟩,
  ⟨7349, 2, [2, 2, 11, 167]⟩,
  ⟨12611, 2, [2, 5, 13, 97]⟩,
  ⟨14699, 2, [2, 7349]⟩,
  ⟨25057, 5, [2, 2, 2, 2, 2, 3, 3, 3, 29]⟩,
  ⟨29399, 13, [2, 14699]⟩,
  ⟨89041, 29, [2, 2, 2, 2, 3, 5, 7, 53]⟩,
  ⟨260713, 5, [2, 2, 2, 3, 3, 3, 17, 71]⟩,
  ⟨269327, 5, [2, 311, 433]⟩,
  ⟨783553, 15, [2, 2, 2, 2, 2, 2, 3, 7, 11, 53]⟩,
  ⟨795737, 3, [2, 2, 2, 17, 5851]⟩,
  ⟨1164433, 5, [2, 2, 2, 2, 3, 17, 1427]⟩,
  ⟨3134213, 2, [2, 2, 783553]⟩,
  ⟨18805279, 3, [2, 3, 3134213]⟩,
  ⟨25057001, 6, [2, 2, 2, 5, 5, 5, 25057]⟩,
  ⟨70520713, 5, [2, 2, 2, 3, 233, 12611]⟩,
  ⟨95341759, 6, [2, 3, 59, 269327]⟩,
  ⟨295026671, 11, [2, 5, 17, 521, 3331]⟩,
  ⟨789821719, 3, [2, 3, 7, 18805279]⟩,
  ⟨2961869947, 3, [2, 3, 7, 70520713]⟩,
  ⟨22724368637, 2, [2, 2, 173, 1117, 29399]⟩,
  ⟨23012080339, 3, [2, 3, 13, 295026671]⟩,
  ⟨46202484491, 6, [2, 5, 19, 2731, 89041]⟩,
  ⟨534616173337, 10, [2, 2, 2, 3, 7, 127, 25057001]⟩,
  ⟨1067321440153, 5, [2, 2, 2, 3, 3, 11, 97, 2579, 5387]⟩,
  ⟨2284199662403, 2, [2, 7, 379, 541, 795737]⟩,
  ⟨4401338741243, 2, [2, 743, 2961869947]⟩,
  ⟨34898941979081, 7, [2, 2, 2, 5, 241, 3109, 1164433]⟩,
  ⟨180736878982507, 5, [2, 3, 7, 11, 17, 23012080339]⟩,
  ⟨57773831387836243, 2, [2, 3, 7, 31, 83, 534616173337]⟩,
  ⟨2719944880942862753, 3, [2, 2, 2, 2, 2, 97, 821, 1067321440153]⟩,
  ⟨63094882979035228687, 3, [2, 3, 83, 701, 180736878982507]⟩,
  ⟨63542396143048331497, 5, [2, 2, 2, 3, 13, 163, 547, 2284199662403]⟩,
  ⟨84693882344641742239, 6, [2, 3, 11, 29, 47, 71, 103, 163, 789821719]⟩,
  ⟨324623907824271159961, 11, [2, 2, 2, 3, 3, 5, 19, 41, 263, 4401338741243]⟩,
  ⟨161270601411056665339387, 2, [2, 3, 3, 3, 47, 63542396143048331497]⟩,
  ⟨2540384999682538725497953, 5, [2, 2, 2, 2, 2, 3, 3, 3, 23, 47, 2719944880942862753]⟩,
  ⟨422026662119128072964978129, 3, [2, 2, 2, 2, 193, 421, 324623907824271159961]⟩,
  ⟨471636736843527030845818369, 7, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 43, 137, 359, 577, 3691, 22724368637]⟩,
  ⟨1549681903301438283927399689689, 7, [2, 2, 2, 3, 3, 3, 17, 422026662119128072964978129]⟩,
  ⟨1183705166464800708194228786009323, 5, [2, 3, 7, 67, 719, 2971, 3121, 63094882979035228687]⟩,
  ⟨32842691276952414583413122863434823627, 3, [2, 3, 19, 163, 233, 719, 4153, 2540384999682538725497953]⟩
]

private structure Row where
  b : ℕ
  digits : List ℕ
  p : ℕ

private def rows : List Row := [
  ⟨5, [2, 4, 3], 1213⟩,
  ⟨7, [2, 5, 3, 4, 6], 260713⟩,
  ⟨9, [2, 3, 4, 5, 6, 7, 8], 95341759⟩,
  ⟨11, [2, 3, 4, 5, 6, 7, 10, 9, 8], 46202484491⟩,
  ⟨13, [2, 3, 4, 5, 6, 7, 9, 11, 10, 12, 8], 34898941979081⟩,
  ⟨15, [2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 11, 12, 13], 57773831387836243⟩,
  ⟨17, [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 11, 15, 13], 84693882344641742239⟩,
  ⟨19, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 15, 17, 13], 161270601411056665339387⟩,
  ⟨21, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 15, 17, 20, 19, 16], 471636736843527030845818369⟩,
  ⟨23, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 22, 21, 19, 17, 18], 1549681903301438283927399689689⟩,
  ⟨25, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 2, 22, 21, 23, 24, 3], 1183705166464800708194228786009323⟩,
  ⟨27, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 2, 3, 23, 24, 26, 25], 32842691276952414583413122863434823627⟩
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Every odd base from 5 through 27 has a prime quotient with fixed suffix 01. -/
theorem checked_odd_bases (b : ℕ) (hb : 5 ≤ b) (he : Odd b) (ht : b ≤ 27) :
    ∃ L : List ℕ, L.Perm (List.Ico 2 b) ∧
      (b ^ 2 * ((Nat.ofDigits b L + 1) / ((b - 1) / 2)) - 2 * (b + 1)).Prime := by
  have good : ∀ r ∈ rows, r.digits.Perm (List.Ico 2 r.b) ∧
      r.b ^ 2 * ((Nat.ofDigits r.b r.digits + 1) / ((r.b - 1) / 2)) - 2 * (r.b + 1) = r.p ∧
      r.p ∈ certificates.map Cert.p ++ [2] := by decide
  have audit : checkPrimes certificates [2] = true := by decide
  have prime2 : ∀ p ∈ ([2] : List ℕ), p.Prime := by
    intro p hp
    simp only [List.mem_singleton] at hp
    subst p
    exact Nat.prime_two
  have cov : ∀ i : Fin 12, ∃ r ∈ rows, r.b = 5 + 2 * i.val := by decide
  have beleg : b % 2 = 1 := Nat.odd_iff.mp he
  let i : Fin 12 := ⟨(b - 5) / 2, by omega⟩
  obtain ⟨r, hr, hbr⟩ := cov i
  have e : r.b = b := by
    dsimp [i] at hbr
    omega
  obtain ⟨hperm, heq, hp⟩ := good r hr
  rw [e] at hperm heq
  refine ⟨r.digits, hperm, ?_⟩
  rw [heq]
  exact checkPrimes_sound certificates [2] prime2 audit r.p hp

/-- Larger odd bases with residue one modulo four. -/
def H1 : Prop := ∀ b : ℕ, 27 < b → b % 4 = 1 →
    ∃ L : List ℕ, L.Perm (List.Ico 2 b) ∧
      (b ^ 2 * ((Nat.ofDigits b L + 1) / ((b - 1) / 2)) - 2 * (b + 1)).Prime

/-- Larger odd bases with residue three modulo four. -/
def H2 : Prop := ∀ b : ℕ, 27 < b → b % 4 = 3 →
    ∃ L : List ℕ, L.Perm (List.Ico 2 b) ∧
      (b ^ 2 * ((Nat.ofDigits b L + 1) / ((b - 1) / 2)) - 2 * (b + 1)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a393306_R1.H2 := by
  intro h0 h2 b hb he
  by_cases ht : b ≤ 27
  · exact checked_odd_bases b hb he ht
  · have heven := Nat.odd_iff.mp he
    by_cases hm : b % 4 = 1
    · exact h0 b (by omega) hm
    · exact h2 b (by omega) (by omega)

end OMA.R_oeis_a393306_R1_H2_R1
