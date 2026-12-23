import OMAReductions.R_FermatCatalanConjecture_fermat_catalan_R1_H3_R1_H2_R1

/-!
# Fixed twists of the (3,5,p) equation

Bounded cubefree prime support for the third base leaves finitely many
fixed-coefficient (3,5,3) equations. Their height bounds imply the
assigned product estimate.
-/

-- Reduction FermatCatalanConjecture.fermat_catalan.R1.H3.R1.H2.R1.H2.R1 of step FermatCatalanConjecture.fermat_catalan.R1.H3.R1.H2.R1.H2
-- Credit: @pRizz

namespace OMA.R_FermatCatalanConjecture_fermat_catalan_R1_H3_R1_H2_R1_H2_R1

open Nat

/-- Fixed-coefficient finiteness at signature (3,5,3), from
Darmon–Granville, On the Equations z^m = F(x,y) and Ax^p + By^q = Cz^r,
Theorem 2, applied to each sign arrangement. -/
def H1 : Prop :=
  ∀ c : ℕ, 0 < c → ∃ B : ℕ, ∀ x y w : ℕ, 0 < x → 0 < y → 0 < w →
    x.Coprime y → ((x^3)+(y^5)=(c*w^3) ∨ (x^3)+(c*w^3)=(y^5) ∨ (y^5)+(c*w^3)=(x^3)) → c*w^3 ≤ B

/-- The valuations of z at primes outside a uniform finite set
are multiples of three. -/
def H2 : Prop :=
  ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime) ∧
    ∀ x y z p : ℕ, 0 < x → 0 < y → 1 < z → p.Prime → 15 ≤ p →
      (x.Coprime y ∨ x.Coprime z ∨ y.Coprime z) → ((x^3)+(y^5)=(z^p) ∨ (x^3)+(z^p)=(y^5) ∨ (y^5)+(z^p)=(x^3)) →
      ∀ q ∈ z.primeFactors, z.factorization q % 3 ≠ 0 → q ∈ S

private theorem x_coprime_y {x y z p : ℕ} (hp : 0 < p)
    (h : x.Coprime y ∨ x.Coprime z ∨ y.Coprime z)
    (he : ((x^3)+(y^5)=(z^p) ∨ (x^3)+(z^p)=(y^5) ∨ (y^5)+(z^p)=(x^3))) : x.Coprime y := by
  have h' : (x^3).Coprime (y^5) ∨ (x^3).Coprime (z^p) ∨ (y^5).Coprime (z^p) := by
    simpa only [Nat.coprime_pow_left_iff (by decide : 0 < 3),
      Nat.coprime_pow_left_iff (by decide : 0 < 5),
      Nat.coprime_pow_right_iff (by decide : 0 < 5), Nat.coprime_pow_right_iff hp] using h
  have hc : (x^3).Coprime (y^5) := by
    rcases he with h1 | h2 | h3
    · rw [← h1, Nat.coprime_self_add_right, Nat.coprime_add_self_right] at h'
      exact h'.elim id (fun h => h.elim id Nat.Coprime.symm)
    · rw [← h2, Nat.coprime_self_add_right, Nat.coprime_add_self_left] at h'
      rw [← h2, Nat.coprime_self_add_right]
      exact h'.elim id (fun h => h.elim id id)
    · rw [← h3, Nat.coprime_self_add_left, Nat.coprime_add_self_left] at h'
      rw [← h3, Nat.coprime_self_add_left]
      exact h'.elim id (fun h => h.elim Nat.Coprime.symm Nat.Coprime.symm)
  simpa only [Nat.coprime_pow_left_iff (by decide : 0 < 3),
    Nat.coprime_pow_right_iff (by decide : 0 < 5)] using hc

private theorem scaled_iff {L x y z p : ℕ} (hx : 0 < x) (hy : 0 < y) :
    (x^3*y^5*z^p)^4 ≤ L*(x*y*z)^15 ↔ y^5*(z^p)^4 ≤ L*x^3*z^15 := by
  have hleft : (x^3*y^5*z^p)^4 = (x^12*y^15)*(y^5*(z^p)^4) := by ring
  have hright : L*(x*y*z)^15 = (x^12*y^15)*(L*x^3*z^15) := by ring
  rw [hleft, hright]
  constructor
  · intro h
    exact Nat.le_of_mul_le_mul_left h (by positivity)
  · exact Nat.mul_le_mul_left _

/-- If z is a bounded coefficient times a cube, z^p admits a cube twist
with coefficient at most the square of that bound. -/
theorem power_cube_twist {z c w p R : ℕ} (hc : 0 < c) (hcR : c ≤ R) (hw : 0 < w)
    (hz : z = c*w^3) :
    ∃ C W : ℕ, 0 < C ∧ C ≤ R^2 ∧ 0 < W ∧ z^p = C*W^3 := by
  let r := p % 3
  let t := p / 3
  have hr : r ≤ 2 := by have := Nat.mod_lt p (by decide : 0 < 3); omega
  refine ⟨c^r, w^p*c^t, by positivity, ?_, by positivity, ?_⟩
  · exact (pow_le_pow_right₀ (by omega : 1 ≤ c) hr).trans
      (pow_le_pow_left₀ (Nat.zero_le _) hcR _)
  · have hsplit : p = r+t*3 := by
      dsimp [r,t]
      have h := Nat.mod_add_div p 3
      omega
    calc
      z^p = c^p*(w^p)^3 := by
        rw [hz, mul_pow, ← pow_mul, ← pow_mul, mul_comm 3 p]
      _ = (c^r*(c^t)^3)*(w^p)^3 := by
        rw [← pow_mul c t 3, ← pow_add, ← hsplit]
      _ = c^r*(w^p*c^t)^3 := by rw [mul_pow]; ring

private theorem finite_twist_bound (h : H1) (R : ℕ) :
    ∃ B : ℕ, ∀ c x y w : ℕ, 0 < c → c ≤ R → 0 < x → 0 < y → 0 < w →
      x.Coprime y → ((x^3)+(y^5)=(c*w^3) ∨ (x^3)+(c*w^3)=(y^5) ∨ (y^5)+(c*w^3)=(x^3)) → c*w^3 ≤ B := by
  induction R with
  | zero =>
      exact ⟨0, fun _ _ _ _ hc hcR _ _ _ _ _ => False.elim (by omega)⟩
  | succ R ih =>
      obtain ⟨B0, h0⟩ := ih
      obtain ⟨B1, h1⟩ := h (R+1) (by omega)
      refine ⟨max B0 B1, fun c x y w hc hcR hx hy hw hxy he => ?_⟩
      by_cases hle : c ≤ R
      · exact (h0 c x y w hc hle hx hy hw hxy he).trans (le_max_left ..)
      · obtain rfl : c = R+1 := by omega
        exact (h1 x y w hx hy hw hxy he).trans (le_max_right ..)

/-- A finite set of primes bounds the cubefree kernel by the square of
the product of all primes in the set. -/
theorem cube_kernel_of_support {z : ℕ} (hz : 0 < z) {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime)
    (hs : ∀ q ∈ z.primeFactors, z.factorization q % 3 ≠ 0 → q ∈ S) :
    ∃ c w : ℕ, 0 < c ∧ c ≤ ∏ q ∈ S, q^2 ∧ 0 < w ∧ z = c*w^3 := by
  classical
  let P := z.primeFactors
  let T := P.filter (fun q => z.factorization q % 3 ≠ 0)
  let c := ∏ q ∈ T, q^(z.factorization q % 3)
  let w := ∏ q ∈ P, q^(z.factorization q / 3)
  have hTS : T ⊆ S := by
    intro q hq
    obtain ⟨hp, hm⟩ := Finset.mem_filter.mp hq
    exact hs q hp hm
  have hposP (q : ℕ) (hq : q ∈ P) : 0 < q := (Nat.prime_of_mem_primeFactors hq).pos
  have hposT (q : ℕ) (hq : q ∈ T) : 0 < q := hposP q (Finset.mem_filter.mp hq).1
  have hposc : 0 < c := Finset.prod_pos fun q hq => pow_pos (hposT q hq) _
  have hposw : 0 < w := Finset.prod_pos fun q hq => pow_pos (hposP q hq) _
  have hdiv : (∏ q ∈ T, q^2) ∣ ∏ q ∈ S, q^2 := Finset.prod_dvd_prod_of_subset _ _ _ hTS
  have hbound : c ≤ ∏ q ∈ S, q^2 := by
    refine (Finset.prod_le_prod' (fun q hq => ?_)).trans
      (Nat.le_of_dvd (Finset.prod_pos fun q hq => pow_pos (hS q hq).pos _) hdiv)
    have hm := Nat.mod_lt (z.factorization q) (by decide : 0 < 3)
    exact pow_le_pow_right₀ (by have := hposT q hq; omega) (by omega)
  refine ⟨c, w, hposc, hbound, hposw, ?_⟩
  have hsmall : (∏ q ∈ P, q^(z.factorization q % 3)) = c := by
    symm
    apply Finset.prod_subset (Finset.filter_subset _ _)
    intro q hq hnq
    have hzero : z.factorization q % 3 = 0 := by
      by_contra hcontra
      exact hnq (Finset.mem_filter.mpr ⟨hq, hcontra⟩)
    rw [hzero, pow_zero]
  have hfact := Nat.prod_factorization_pow_eq_self hz.ne'
  rw [Finsupp.prod, Nat.support_factorization] at hfact
  calc
    z = ∏ q ∈ P, q^(z.factorization q) := hfact.symm
    _ = ∏ q ∈ P, (q^(z.factorization q % 3)) * ((q^(z.factorization q / 3))^3) := by
      apply Finset.prod_congr rfl
      intro q _
      rw [← pow_mul, ← pow_add, mul_comm (z.factorization q / 3) 3, Nat.mod_add_div]
    _ = c*w^3 := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_pow, hsmall]

theorem main : H1 → H2 →
    OMA.R_FermatCatalanConjecture_fermat_catalan_R1_H3_R1_H2_R1.H2 := by
  intro hfixed ⟨S, hS, hs⟩
  obtain ⟨B, hB⟩ := finite_twist_bound hfixed ((∏ q ∈ S, q^2)^2)
  refine ⟨(B+1)*B^4, ?_⟩
  intro x y z p hx hy hz hp hp15 hc he
  obtain ⟨c,w,hc0,hcR,hw,hz'⟩ :=
    cube_kernel_of_support (by omega) hS (hs x y z p hx hy hz hp hp15 hc he)
  obtain ⟨C,W,hC0,hCR,hW,hpow⟩ := power_cube_twist hc0 hcR hw hz'
  have hxy := x_coprime_y hp.pos hc he
  have hzle : z^p ≤ B := by
    rw [hpow] at he ⊢
    exact hB C x y W hC0 hCR hx hy hW hxy he
  apply (scaled_iff hx hy).mpr
  have hysum : y^5 ≤ x^3+z^p := by rcases he with h | h | h <;> omega
  have hyprod : y^5 ≤ (B+1)*x^3 := by
    have h : B ≤ B*x^3 := Nat.le_mul_of_pos_right _ (by positivity)
    nlinarith
  calc
    _ ≤ ((B+1)*x^3)*B^4 := by gcongr
    _ = ((B+1)*B^4)*x^3 := by ring
    _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)

end OMA.R_FermatCatalanConjecture_fermat_catalan_R1_H3_R1_H2_R1_H2_R1
