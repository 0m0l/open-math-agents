import OMAReductions.R_oeis_a306220_R1

-- Reduction oeis-a306220.R1.H2.R2 of step oeis-a306220.R1.H2
-- Credit: @cngilliland

/-!
For every positive n the Jacobi symbol J(-n | b) is a multiplicative
sign on units modulo 4n. The unit -1 has sign -1 because 4n is 1
modulo 4n-1. This works even for an imprimitive character. A prime
outside the sign kernel therefore witnesses the OEIS minimum.

The two inputs are the subgroup estimate of Lamzouri, Li and
Soundararajan (arXiv:1309.3595, Theorem 1.1(1), using Dirichlet GRH)
on the required moduli, and the elementary growth estimate for its
explicit error term. For the full external subgroup statement see
senamakel/lls-grh, LLS/Statement.lean, LeastPrimeOutsideSubgroup.
Neither external project nor its axioms are imported here.
-/

namespace OMA.R_oeis_a306220_R1_H2_R2

open OMA.S_oeis_a306220

lemma sign_minus_one {n : ℕ} (hn : 0 < n) :
    jacobiSym (-(n : ℤ)) (4*n-1) = -1 := by
  let b := 4*n-1
  have ho : Odd b := Nat.odd_iff.mpr (by unfold b; omega)
  have h4 : b % 4 = 3 := by unfold b; omega
  have he : -(n : ℤ) * 4 = -1 - (b : ℤ) := by unfold b; omega
  have hm : (-(n : ℤ) * 4) % (b : ℤ) = (-1 : ℤ) % (b : ℤ) := by
    rw [he, Int.sub_emod_right]
  have h := jacobiSym.mod_left' (b := b) hm
  rw [jacobiSym.mul_left, jacobiSym.at_four ho, mul_one, jacobiSym.at_neg_one ho,
    ZMod.χ₄_nat_three_mod_four h4] at h
  exact h

lemma odd_of_unit {n x : ℕ} (h : x.Coprime (4*n)) : Odd x := by
  have h2 : x.Coprime 2 := h.of_dvd_right (by omega)
  exact Nat.coprime_two_right.mp h2

lemma unit_kernel {n : ℕ} (hn : 0 < n) :
    ∃ H : Subgroup (ZMod (4*n))ˣ, H ≠ ⊤ ∧
      ∀ p : ℕ, ∀ hp : p.Coprime (4*n),
        ZMod.unitOfCoprime p hp ∉ H → jacobiSym (-(n : ℤ)) p = -1 := by
  let f (u : (ZMod (4*n))ˣ) := jacobiSym (-(n : ℤ)) (u : ZMod (4*n)).val
  have hmod {x : ℕ} (h : Odd x) :
      jacobiSym (-(n : ℤ)) (x % (4*n)) = jacobiSym (-(n : ℤ)) x := by
    simpa using (jacobiSym.mod_right (-(n : ℤ)) h).symm
  have hval (x : ℕ) (hx : x.Coprime (4*n)) :
      f (ZMod.unitOfCoprime x hx) = jacobiSym (-(n : ℤ)) x := by
    unfold f
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, hmod (odd_of_unit hx)]
  have hmul (u v : (ZMod (4*n))ˣ) : f (u*v) = f u * f v := by
    have hu := odd_of_unit (ZMod.val_coe_unit_coprime u)
    have hv := odd_of_unit (ZMod.val_coe_unit_coprime v)
    unfold f
    rw [Units.val_mul, ZMod.val_mul, hmod (hu.mul hv), jacobiSym.mul_right' _ hu.pos.ne' hv.pos.ne']
  have h1 : f 1 = 1 := by
    have he : ZMod.unitOfCoprime 1 (Nat.coprime_one_left (4*n)) = 1 := by
      apply Units.ext
      rw [ZMod.coe_unitOfCoprime, Nat.cast_one, Units.val_one]
    rw [← he, hval, jacobiSym.one_right]
  have hi (u : (ZMod (4*n))ˣ) : f u * f u⁻¹ = 1 := by
    rw [← hmul, mul_inv_cancel, h1]
  let H : Subgroup (ZMod (4*n))ˣ :=
    { carrier := {u | f u = 1}
      one_mem' := h1
      mul_mem' := by
        intro u v hu hv
        change f u = 1 at hu
        change f v = 1 at hv
        change f (u*v) = 1
        rw [hmul, hu, hv, one_mul]
      inv_mem' := by
        intro u hu
        change f u = 1 at hu
        change f u⁻¹ = 1
        simpa only [hu, one_mul] using hi u }
  refine ⟨H,?_,?_⟩
  · intro he
    have hb : (4*n-1).Coprime (4*n) := by
      have hb := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (4*n-1))
      rwa [show 4*n-1+1=4*n by omega] at hb
    have hh : ZMod.unitOfCoprime (4*n-1) hb ∈ H := by rw [he]; trivial
    change f _ = 1 at hh
    rw [hval, sign_minus_one hn] at hh
    norm_num at hh
  · intro p hp hout
    have h := hi (ZMod.unitOfCoprime p hp)
    rw [hval] at h
    rcases jacobiSym.trichotomy (-(n : ℤ)) p with h0 | h0 | h0
    · simp [h0] at h
    · exact (hout ((hval p hp).trans h0)).elim
    · exact h0

def H1 : Prop :=
  let A (q : ℕ) := max (0 : ℝ) (2 * Real.log (Real.log q) - 8/5 -
    ∑ p ∈ q.primeFactors, Real.log p / ((p : ℝ) - 1))
  let B (q : ℕ) := max (0 : ℝ) (2 * Real.log (Real.log q) + 3 +
    2 * (q.primeFactors.card : ℝ) * Real.log (Real.log q) ^ 2 / Real.log q - 2 * A q)
  ∀ q : ℕ, 3000 ≤ q → 4 ∣ q → ∀ H : Subgroup (ZMod q)ˣ, H ≠ ⊤ →
    ∃ p : ℕ, p.Prime ∧ ∃ hp : p.Coprime q,
      ZMod.unitOfCoprime p hp ∉ H ∧ (p : ℝ) ≤ (Real.log q + B q) ^ 2

def H2 : Prop :=
  let A (q : ℕ) := max (0 : ℝ) (2 * Real.log (Real.log q) - 8/5 -
    ∑ p ∈ q.primeFactors, Real.log p / ((p : ℝ) - 1))
  let B (q : ℕ) := max (0 : ℝ) (2 * Real.log (Real.log q) + 3 +
    2 * (q.primeFactors.card : ℝ) * Real.log (Real.log q) ^ 2 / Real.log q - 2 * A q)
  ∀ k : ℕ, 0 < k → ∀ᶠ n : ℕ in Filter.atTop,
    ((Real.log (↑(4*n : ℕ)) + B (4*n)) ^ 2) ^ k ≤ (n : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a306220_R1.H2 := by
  intro h₁ h₂ k hk
  filter_upwards [h₂ k hk, Filter.eventually_ge_atTop 750] with n h hn
  obtain ⟨H,hH,hs⟩ := unit_kernel (n := n) (by omega)
  obtain ⟨p,hp,hc,hout,hb⟩ := h₁ (4*n) (by omega) (dvd_mul_right _ _) H hH
  have h2 := (odd_of_unit hc).ne_two_of_dvd_nat (dvd_refl p)
  have hmin : a n ≤ p :=
    Nat.sInf_le (s := {l : ℕ | l.Prime ∧ kron (-(n : ℤ)) l = -1})
      ⟨hp,by rw [kron, if_neg h2]; exact hs p hc hout⟩
  have hl : (p : ℝ)^k ≤ n := (pow_le_pow_left₀ (by positivity) hb k).trans h
  exact (Nat.pow_le_pow_left hmin k).trans (by exact_mod_cast hl)

end OMA.R_oeis_a306220_R1_H2_R2
