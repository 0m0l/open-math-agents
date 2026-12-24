import OMAReductions.R_oeis_a275412_R1

/-!
Consecutive integers have coprime prime-power cofactors. If their totients
agree, their two prime supports determine both integers uniquely. H2 tests
one reconstructed candidate per ordered pair of supports. Its gcd identity
and two support inclusions are finite tests on the pair.

H1 has 23 totient hits. The witness at 5186 is 11271827480726, beyond the
published A002961 table. Its two divisor sums are 17262383523840. The other
hits have witnesses in Resta's table. Source: OEIS A275412 and A002961.
-/
-- Credit: @para1lel. The normalization by totient hits was also recorded by @Guria.

namespace OMA.R_oeis_a275412_R1_H2_R1
open OMA.S_oeis_a275412 ArithmeticFunction

/-- The finite initial range, including the first hit outside the earlier cover. -/
def H1 : Prop := ∀ x : ℕ, 0 < x → x < 32864 → x.totient = (x+1).totient →
  ∃ k : ℕ, 0 < k ∧ sigma 1 (k*x) = sigma 1 (k*x+1)

/-- A divisor-sum hit for each admissible ordered pair of disjoint prime supports. -/
def H2 : Prop := ∀ P Q : Finset ℕ, Disjoint P Q → (∀ p ∈ P, p.Prime) → (∀ p ∈ Q, p.Prime) →
  let R := ∏ p ∈ P, p; let S := ∏ q ∈ Q, q
  let U := ∏ p ∈ P, (p-1); let V := ∏ q ∈ Q, (q-1); let g := U.gcd V
  let X := R * (V/g)
  32864 ≤ X → S*U = R*V + g → (V/g).primeFactors ⊆ P → (U/g).primeFactors ⊆ Q →
  ∃ y : ℕ, 0 < y ∧ X ∣ y ∧ sigma 1 y = sigma 1 (y+1)

/-- The exact determinant and the two cofactor formulas. -/
theorem reconstruct {x a b R S U V : ℕ} (hx : 0 < x) (hv : 0 < V)
    (ax : a*R=x) (bx : b*S=x+1) (eq : a*U=b*V) :
    let g := U.gcd V
    V/g = a ∧ U/g = b ∧ S*U = R*V + g := by
  have apos : 0 < a := Nat.pos_of_ne_zero (fun hz => hx.ne' (by simpa only [hz,zero_mul] using ax.symm))
  have cop : a.Coprime b := Nat.Coprime.of_dvd (ax ▸ dvd_mul_right a _) (bx ▸ dvd_mul_right b _)
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x))
  obtain ⟨g,hg⟩ := cop.dvd_of_dvd_mul_left (eq ▸ dvd_mul_right a U)
  have ug : U = b*g := Nat.eq_of_mul_eq_mul_left apos (by rw [eq,hg]; ring)
  have gg : U.gcd V = g := by rw [ug,hg,Nat.gcd_mul_right,cop.symm.gcd_eq_one]; simp
  have gpos : 0 < g := by by_contra! hz; simp [show g=0 by omega] at hg; omega
  dsimp only
  rw [gg,ug,hg,Nat.mul_div_cancel _ gpos,Nat.mul_div_cancel _ gpos]
  refine ⟨rfl,rfl,?_⟩
  calc
    S*(b*g) = (b*S)*g := by ring
    _ = (x+1)*g := by rw [bx]
    _ = x*g+g := by ring
    _ = R*(a*g)+g := by rw [mul_left_comm R a,← mul_assoc a,ax]

theorem cover_of_supports (h₁ : H1) (h₂ : H2) {x : ℕ} (hx : 0 < x)
    (he : x.totient = (x+1).totient) : ∃ k : ℕ, 0 < k ∧ sigma 1 (k*x) = sigma 1 (k*x+1) := by
  by_cases hs : x < 32864
  · exact h₁ x hx hs he
  let rad := fun t : ℕ => ∏ p ∈ t.primeFactors, p
  let wt := fun t : ℕ => ∏ p ∈ t.primeFactors, (p-1)
  let a := x / rad x
  let b := (x+1) / rad (x+1)
  have ax : a * rad x = x := Nat.div_mul_cancel (Nat.prod_primeFactors_dvd x)
  have bx : b * rad (x+1) = x+1 := Nat.div_mul_cancel (Nat.prod_primeFactors_dvd (x+1))
  have eq : a*wt x=b*wt (x+1) := by simpa only [Nat.totient_eq_div_primeFactors_mul,a,b,wt,rad] using he
  have hv : 0 < wt (x+1) := Finset.prod_pos fun p hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  obtain ⟨ha,hb,hg⟩ := reconstruct hx hv ax bx eq
  have cop : x.Coprime (x+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x)
  have H := h₂ _ _ cop.disjoint_primeFactors (fun _ h => Nat.prime_of_mem_primeFactors h)
    (fun _ h => Nat.prime_of_mem_primeFactors h)
  change 32864 ≤ rad x * _ → _ → _ → _ → _ at H
  rw [ha,hb,mul_comm (rad x) a,ax] at H
  obtain ⟨y,hy,⟨k,hk⟩,hσ⟩ := H (by omega) hg
    (Nat.primeFactors_mono (ax ▸ dvd_mul_right a _) hx.ne')
    (Nat.primeFactors_mono (bx ▸ dvd_mul_right b _) (by omega))
  refine ⟨k, Nat.pos_of_ne_zero (fun h => by simp [h] at hk; omega), ?_⟩
  simpa only [hk,mul_comm x k] using hσ

theorem least_zero_iff (f : ℕ → ℕ) (n : ℕ) : leastK f n = 0 ↔
    ¬ ∃ k : ℕ, 0 < k ∧ f (k*n)=f (k*n+1) := by
  classical
  by_cases h : ∃ k : ℕ, 0 < k ∧ f (k*n)=f (k*n+1)
  · simp [leastK,h,(Nat.find_spec h).1.ne']
  · simp [leastK,h]

theorem main : H1 → H2 → OMA.R_oeis_a275412_R1.H2 := by
  intro h₁ h₂ n hn hz
  apply (least_zero_iff _ _).mpr
  rintro ⟨k,hk,he⟩
  obtain ⟨j,hj,hs⟩ := cover_of_supports h₁ h₂ (Nat.mul_pos hk hn) he
  exact (least_zero_iff _ _).mp hz ⟨j*k,Nat.mul_pos hj hk,by simpa only [Nat.mul_assoc] using hs⟩

end OMA.R_oeis_a275412_R1_H2_R1
