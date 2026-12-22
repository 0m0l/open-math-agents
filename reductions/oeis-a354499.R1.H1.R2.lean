import OMAReductions.R_oeis_a354499_R1

/-!
For a run of 19 primes with start q = 2n+1 > 37, the residue -2n must
be a quadratic nonresidue at every odd prime up to 37. The odd
numbers 1,3,...,37 contain square roots of all quadratic residues at
each of these primes. In particular q is 23 or 29 modulo 30.
By the Chinese remainder theorem the sieve retains the fraction
466560 / 3212440751 of the classes of n modulo 3*5*...*37
(the product is over the odd primes). The two remaining assertions
are obstructions to explicit 19-term prime constellations.
-/

namespace OMA.R_oeis_a354499_R1_H1_R2
open OMA.S_oeis_a354499

/-- Prime-tuple obstruction for starts 23 modulo 30 surviving the small-prime sieve. -/
def H1 : Prop :=
  ∀ t : ℕ, (30*t+23).Prime →
    (∀ p : Fin 38, p.val.Prime → p.val ≠ 2 → ∀ z : Fin p.val,
      (z.val^2 + (30*t+22)) % p.val ≠ 0) →
    ∃ k : Fin 19, 0 < k.val ∧ ¬ (30*t+23 + 4*k.val*(k.val+1)).Prime

/-- Prime-tuple obstruction for starts 29 modulo 30 surviving the small-prime sieve. -/
def H2 : Prop :=
  ∀ t : ℕ, (30*t+29).Prime →
    (∀ p : Fin 38, p.val.Prime → p.val ≠ 2 → ∀ z : Fin p.val,
      (z.val^2 + (30*t+28)) % p.val ≠ 0) →
    ∃ k : Fin 19, 0 < k.val ∧ ¬ (30*t+29 + 4*k.val*(k.val+1)).Prime

private theorem covers :
    ∀ p : Fin 38, p.val.Prime → p.val ≠ 2 → ∀ z : Fin p.val,
      ∃ k : Fin 19, (2*k.val+1)^2 % p.val = z.val^2 % p.val := by
  decide +kernel

/-- All starts surviving nineteen prime tests avoid a square class at every small odd prime. -/
theorem avoids_small_squares {n : ℕ} (hn : 18 < n)
    (run : ∀ k : Fin 19, ((2*k.val+1)^2+2*n).Prime) :
    ∀ p : Fin 38, p.val.Prime → p.val ≠ 2 → ∀ z : Fin p.val,
      (z.val^2+2*n) % p.val ≠ 0 := by
  intro p hp hodd z hz
  obtain ⟨k,hk⟩ := covers p hp hodd z
  have he : (2*k.val+1)^2 + 2*n ≡ z.val^2 + 2*n [MOD p.val] :=
    Nat.ModEq.add_right (2*n) hk
  have hd : p.val ∣ (2*k.val+1)^2+2*n :=
    Nat.dvd_of_mod_eq_zero (Eq.trans he hz)
  have heq := ((Nat.dvd_prime (run k)).mp hd).resolve_left hp.ne_one
  have ht := p.isLt
  omega

private theorem tail_classes (n : ℕ)
    (h3 : ∀ z : Fin 3, (z.val^2+2*n) % 3 ≠ 0)
    (h5 : ∀ z : Fin 5, (z.val^2+2*n) % 5 ≠ 0) :
    n % 15 = 11 ∨ n % 15 = 14 := by
  have table : ∀ r : Fin 15, (∀ z : Fin 3, (z.val^2+2*r.val) % 3 ≠ 0) →
      (∀ z : Fin 5, (z.val^2+2*r.val) % 5 ≠ 0) → r.val = 11 ∨ r.val = 14 := by decide
  apply table ⟨n % 15, Nat.mod_lt _ (by decide)⟩
  · intro z hz
    have e : n % 15 ≡ n [MOD 3] := Nat.ModEq.of_dvd (by decide : 3 ∣ 15) (Nat.mod_modEq n 15)
    exact h3 z (Eq.trans (Eq.symm ((e.mul_left 2).add_left (z.val^2))) hz)
  · intro z hz
    have e : n % 15 ≡ n [MOD 5] := Nat.ModEq.of_dvd (by decide : 5 ∣ 15) (Nat.mod_modEq n 15)
    exact h5 z (Eq.trans (Eq.symm ((e.mul_left 2).add_left (z.val^2))) hz)

set_option maxRecDepth 8192 in
theorem main : H1 → H2 → OMA.R_oeis_a354499_R1.H1 := by
  intro h23 h29 n hn
  by_contra hb
  have run : ∀ k : Fin 19, ((2*k.val+1)^2+2*n).Prime := by
    intro k
    by_contra hk
    have hm : a n ≤ k.val :=
      Nat.sInf_le (s := {j : ℕ | ¬ ((2*j+1)^2+2*n).Prime}) hk
    exact hb (hm.trans (by omega))
  have large : 18 < n := by
    by_contra! h
    have tab : ∀ v : Fin 19, 0 < v.val → ∃ k : Fin 19, ¬ ((2*k.val+1)^2+2*v.val).Prime := by decide +kernel
    obtain ⟨k,hk⟩ := tab ⟨n,by omega⟩ hn
    exact hk (run k)
  have sieve := avoids_small_squares large run
  have start : (2*n+1).Prime := by simpa [Nat.add_comm] using run 0
  have good : ∀ k : Fin 19, (2*n+1+4*k.val*(k.val+1)).Prime := by
    intro k
    convert run k using 1 <;> ring
  rcases tail_classes n (sieve 3 (by decide) (by decide)) (sieve 5 (by decide) (by decide)) with r | r
  · have eq : 30*(n/15)+22=2*n := by omega
    have es : 30*(n/15)+23=2*n+1 := by omega
    obtain ⟨k,_,bad⟩ := h23 (n/15) (es ▸ start) (eq ▸ sieve)
    exact bad (es ▸ good k)
  · have eq : 30*(n/15)+28=2*n := by omega
    have es : 30*(n/15)+29=2*n+1 := by omega
    obtain ⟨k,_,bad⟩ := h29 (n/15) (es ▸ start) (eq ▸ sieve)
    exact bad (es ▸ good k)
end OMA.R_oeis_a354499_R1_H1_R2
