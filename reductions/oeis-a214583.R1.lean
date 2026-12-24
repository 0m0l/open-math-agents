import OMAStatements.S_oeis_a214583

/-!
Moser's shifted squares, also Erdős 1141. See Alexeev, Putterman,
Sawhney, Sellke and Valiant, arXiv:2604.06609, for a more general
finiteness theorem. Here we use a crude elementary sieve bound.
A small odd prime q not dividing m for which
m has a square root gives a composite value. Indeed we can adjust the
root by a short multiple of q until it is coprime to m. The third input
follows in ordinary mathematics from P. Pollack, Bounds for the first
several prime character nonresidues, Theorem 1.3, applied to the
quadratic character given by the Kronecker symbol (4m / .) modulo 4m.
-/

namespace OMA.R_oeis_a214583_R1
open OMA.S_oeis_a214583

/-- An elementary bound on gaps between numbers coprime to m. -/
def H1 : Prop := ∀ m b : ℕ, 0 < m →
    ∃ j : ℕ, j ≤ 2 * 4 ^ m.primeFactors.card ∧ Nat.Coprime (b+j) m

/-- A fixed exponential in the number of prime factors grows more slowly
than the sixth root. -/
def H2 : Prop := ∃ N : ℕ, ∀ m : ℕ, N < m → (8 * 4 ^ m.primeFactors.card)^6 ≤ m

/-- Small quadratic residue prime, in the weaker cube-root range. -/
def H3 : Prop := ∃ N : ℕ, ∀ m : ℕ, N < m → (¬ ∃ x : ℕ, m = x*x) →
    ∃ q a : ℕ, q.Prime ∧ q.Coprime m ∧ q^3 ≤ m ∧ a < q ∧ a*a ≡ m [MOD q]

private theorem nonsquare (m : ℕ) (large : 4 < m) (good : goodNumber m) :
    ¬ ∃ x : ℕ, m = x*x := by
  rintro ⟨x,rfl⟩
  have big : 2 < x := by nlinarith
  have pr := good 1 (by omega) (by simp)
  have eq : x*x - 1*1 = (x-1)*(x+1) := by
    rw [Nat.sub_mul]
    have : x * (x+1) = x*x+x := by ring
    omega
  rw [eq] at pr
  rcases pr.eq_one_or_self_of_dvd (x-1) (dvd_mul_right _ _) with h|h
  · omega
  · nlinarith [Nat.sub_add_cancel (show 1 ≤ x by omega)]

private theorem room (m q B : ℕ) (hq : 2 ≤ q) (hb : 1 ≤ B)
    (small : q^3 ≤ m) (gap : (8*B)^6 ≤ m) :
    (4*B*q)^2 + q < m := by
  have h : (8*B*q)^2 ≤ m := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    calc
      _ = (8*B)^6 * (q^3)^2 := by ring
      _ ≤ m * m^2 := Nat.mul_le_mul gap (Nat.pow_le_pow_left small _)
      _ = m^3 := by ring
  have aux : q ≤ 4*B*q := by nlinarith
  nlinarith

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a214583.main := by
  rintro sieve ⟨A,size⟩ ⟨C,split⟩
  refine ⟨max 4 (max A C),fun m good => ?_⟩
  by_contra! h
  obtain ⟨q,a,pr,co,small,lt,root⟩ := split m (by omega) (nonsquare m (by omega) good)
  obtain ⟨v,hv,va⟩ := Nat.chineseRemainder co 0 a
  obtain ⟨b,rfl⟩ := Nat.modEq_zero_iff_dvd.mp hv
  obtain ⟨j,hj,hco⟩ := sieve m b (by omega)
  let k := a + q*j
  have cop : Nat.gcd m k = 1 := by
    have e : k ≡ q*(b+j) [MOD m] := by
      rw [Nat.mul_add]
      exact va.symm.add_right _
    rw [Nat.gcd_comm,e.gcd_eq]
    exact co.mul_left hco
  let B := 4 ^ m.primeFactors.card
  have hb : 1 ≤ B := by change 0 < 4 ^ m.primeFactors.card; positivity
  have hk : k ≤ 4*B*q := by
    change j ≤ 2*B at hj
    unfold k
    nlinarith
  have bound := room m q B pr.two_le hb small (size m (by omega))
  have gap : k*k+q < m := by nlinarith
  have e : k ≡ a [MOD q] := by
    simp [k,Nat.ModEq]
  have dv := ((e.mul e).trans root).dvd'
  rcases (good k (by omega) cop).eq_one_or_self_of_dvd q dv with e|e
  · exact pr.ne_one e
  · omega

end OMA.R_oeis_a214583_R1
