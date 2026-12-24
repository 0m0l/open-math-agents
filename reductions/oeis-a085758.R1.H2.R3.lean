import OMAReductions.R_oeis_a085758_R1

-- Reduction oeis-a085758.R1.H2.R3 of step oeis-a085758.R1.H2
-- Credit: @Genbox

/- Write x as u times the product of its distinct prime divisors S.
A certificate consists of a different support T and a positive T-smooth v
with v times the product of q-1 over T equal to the analogous product for S,u.
It gives a second preimage with radical exactly the product over T.

In a minimal obstruction with p squared dividing u, every certificate
one level down must lose p. Otherwise we can multiply its smooth part
by p without changing its support. The lower level still belongs to
the progression because the modulus 1764 is cube-free. -/

namespace OMA.R_oeis_a085758_R1_H2_R3

/-- The cube-free stratum, expressed entirely in prime supports. -/
def H1 : Prop := ∀ (S : Finset ℕ) (u : ℕ),
    (∀ p ∈ S, Nat.Prime p) → 0 < u → u.primeFactors ⊆ S →
    1764 ∣ u * ∏ q ∈ S, q → Squarefree u →
    ∃ (T : Finset ℕ) (v : ℕ), T ≠ S ∧ (∀ q ∈ T, Nat.Prime q) ∧
      0 < v ∧ v.primeFactors ⊆ T ∧
      v * (∏ q ∈ T, (q-1)) = u * ∏ q ∈ S, (q-1)

/-- The obstructed lift. The lower fibre is inhabited off S but every
alternative support in that fibre omits the prime being restored. -/
def H2 : Prop := ∀ (S : Finset ℕ) (w p : ℕ),
    (∀ q ∈ S, Nat.Prime q) → 0 < w → w.primeFactors ⊆ S →
    1764 ∣ w * ∏ q ∈ S, q → Nat.Prime p → p ∣ w →
    (∃ (T : Finset ℕ) (v : ℕ), T ≠ S ∧ (∀ q ∈ T, Nat.Prime q) ∧
      0 < v ∧ v.primeFactors ⊆ T ∧
      v * (∏ q ∈ T, (q-1)) = w * ∏ q ∈ S, (q-1)) →
    (∀ (T : Finset ℕ) (v : ℕ), T ≠ S → (∀ q ∈ T, Nat.Prime q) →
      0 < v → v.primeFactors ⊆ T →
      v * (∏ q ∈ T, (q-1)) = w * ∏ q ∈ S, (q-1) → p ∉ T) →
    ∃ (T : Finset ℕ) (v : ℕ), T ≠ S ∧ (∀ q ∈ T, Nat.Prime q) ∧
      0 < v ∧ v.primeFactors ⊆ T ∧
      v * (∏ q ∈ T, (q-1)) = p*w * ∏ q ∈ S, (q-1)

lemma lower {p n : ℕ} (hp : p.Prime) (h : 1764 ∣ p*n) (hn : p*p ∣ n) :
    1764 ∣ n := by
  by_cases hd : p ∣ 1764
  · have h42 : p ∣ 42 := hp.dvd_of_dvd_pow (n := 2) (by exact hd)
    have hsplit : p ∣ 2 * (3 * 7) := h42
    rcases hp.dvd_mul.mp hsplit with a | b
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp a
      subst p
      omega
    · rcases hp.dvd_mul.mp b with c | c
      · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp c
        subst p
        omega
      · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp c
        subst p
        omega
  · exact (hp.coprime_iff_not_dvd.mpr hd).symm.dvd_of_dvd_mul_left h

theorem main : H1 → H2 → OMA.R_oeis_a085758_R1.H2 := by
  intro base blocked m x hx hxφ core
  let S := x.primeFactors
  let R := ∏ q ∈ S, q
  have hs : ∀ q ∈ S, Nat.Prime q := fun _ h => Nat.prime_of_mem_primeFactors h
  have cert (u : ℕ) (hu : 0 < u) (su : u.primeFactors ⊆ S) (cu : 1764 ∣ u * R) :
      ∃ (T : Finset ℕ) (v : ℕ), T ≠ S ∧ (∀ q ∈ T, Nat.Prime q) ∧
        0 < v ∧ v.primeFactors ⊆ T ∧
        v * (∏ q ∈ T, (q-1)) = u * ∏ q ∈ S, (q-1) := by
    induction u using Nat.strong_induction_on with
    | h u ih =>
      by_cases sf : Squarefree u
      · exact base S u hs hu su cu sf
      rw [Nat.squarefree_iff_prime_squarefree] at sf
      push Not at sf
      obtain ⟨p,hp,k,hk⟩ := sf
      let w := p*k
      have eq : u = p*w := by rw [hk, mul_assoc]
      have hw : 0 < w := Nat.pos_of_mul_pos_left (eq ▸ hu : 0 < p*w)
      have pw : p ∣ w := dvd_mul_right p k
      have sw : w.primeFactors ⊆ S := (Nat.primeFactors_mono
        (show w ∣ u by rw [eq]; exact dvd_mul_left w p) hu.ne').trans su
      have ps := sw (Nat.mem_primeFactors.mpr ⟨hp,pw,hw.ne'⟩)
      have cw : 1764 ∣ w*R := lower hp (by rw [eq, mul_assoc] at cu; exact cu)
        (Nat.mul_dvd_mul pw (Finset.dvd_prod_of_mem id ps))
      have lt : w < u := by
        rw [eq]
        exact (one_mul w).symm.trans_lt (Nat.mul_lt_mul_of_pos_right hp.one_lt hw)
      have prev := ih w lt hw sw cw
      rw [eq]
      by_cases lost : ∀ (T : Finset ℕ) (v : ℕ), T ≠ S → (∀ q ∈ T, Nat.Prime q) →
          0 < v → v.primeFactors ⊆ T →
          v * (∏ q ∈ T, (q-1)) = w * ∏ q ∈ S, (q-1) → p ∉ T
      · exact blocked S w p hs hw sw cw hp pw prev lost
      push Not at lost
      obtain ⟨T,v,ne,ht,hv,sv,e,pt⟩ := lost
      refine ⟨T,p*v,ne,ht,Nat.mul_pos hp.pos hv,?_,?_⟩
      · rw [Nat.primeFactors_mul hp.ne_zero hv.ne', Nat.Prime.primeFactors hp]
        exact Finset.union_subset (Finset.singleton_subset_iff.mpr pt) sv
      · rw [mul_assoc p v, e, mul_assoc p w]
  have split : x / R * R = x := Nat.div_mul_cancel (Nat.prod_primeFactors_dvd x)
  have pos : 0 < x / R := Nat.pos_of_mul_pos_right (show 0 < x / R * R by rw [split]; exact hx)
  have sub : (x / R).primeFactors ⊆ S := Nat.primeFactors_mono
    (by exact ⟨R, split.symm⟩) hx.ne'
  obtain ⟨T,v,ne,ht,hv,sv,e⟩ := cert (x / R) pos sub (by rw [split]; exact core)
  let D := ∏ q ∈ T, q
  have hd : 0 < D := Finset.prod_pos fun q h => (ht q h).pos
  have supp : (v*D).primeFactors = T := by
    rw [Nat.primeFactors_mul hv.ne' hd.ne', Nat.primeFactors_prod ht,
      Finset.union_eq_right.mpr sv]
  refine ⟨v*D, Nat.mul_pos hv hd, ?_, fun h => ne (supp.symm.trans (congrArg Nat.primeFactors h))⟩
  rw [← hxφ, Nat.totient_eq_div_primeFactors_mul, supp, Nat.mul_div_cancel _ hd,
    Nat.totient_eq_div_primeFactors_mul x]
  exact e

end OMA.R_oeis_a085758_R1_H2_R3