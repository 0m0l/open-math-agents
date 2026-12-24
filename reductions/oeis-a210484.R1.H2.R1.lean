import OMAReductions.R_oeis_a210484_R1

-- Reduction oeis-a210484.R1.H2.R1 of step oeis-a210484.R1.H2
-- Credit: @MBimrose

/-!
# Reduction of the open A210484 H2 branch by squarefree norm kernel

The collision equation `U1^2 * N1 = U2^2 * N2` with primitive pairs forces the
two squarefree kernels of the nonsquare Eisenstein norms `N1, N2` to agree.
We split the remaining H2 statement into the ramified kernel-3 branch and the
inert/split non-3 kernel branch.  Both branches are non-vacuous: the first
contains primitive pairs such as `(11,2)` and `(22,1)`, with norms
`147 = 3*7^2` and `507 = 3*13^2`; the second contains `(5,2)` and `(31,19)`,
with norms `39 = 39*1^2` and `1911 = 39*7^2` (kernel `39 = 3*13`).

Only the kernel equality needed by `main` is derived here, from the
factorization identity for the collision equation; no external proof sections
or certificates are imported or copied.
-/

namespace OMA.R_oeis_a210484_R1_H2_R1

/-- A collision of two primitive positive norms with squarefree kernels
`k1, k2` forces `k1 = k2`.  Proof: compare `p`-adic valuations in
`U1^2 * (s1^2*k1) = U2^2 * (s2^2*k2)` and use squarefreeness (valuation at
most one). -/
lemma sqfree_kernel_eq_of_collision {u1 u2 n1 n2 s1 s2 k1 k2 : ℕ}
    (hn1 : 0 < n1) (hu1 : 0 < u1)
    (hk1 : Squarefree k1) (hk2 : Squarefree k2)
    (h1 : s1 ^ 2 * k1 = n1) (h2 : s2 ^ 2 * k2 = n2)
    (heq : u1 ^ 2 * n1 = u2 ^ 2 * n2) : k1 = k2 := by
  have hk1z : k1 ≠ 0 := hk1.ne_zero
  have hk2z : k2 ≠ 0 := hk2.ne_zero
  have hn1z : n1 ≠ 0 := by omega
  have hn2z : n2 ≠ 0 := by
    intro hz
    have : u1 ^ 2 * n1 = 0 := by rw [heq, hz]; ring
    have hu1sq : u1 ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
    exact mul_ne_zero hu1sq hn1z this
  have hs1z : s1 ≠ 0 := by
    intro hs
    rw [hs, zero_pow (by decide : 2 ≠ 0), zero_mul] at h1
    omega
  have hs2z : s2 ≠ 0 := by
    intro hs
    rw [hs, zero_pow (by decide : 2 ≠ 0), zero_mul] at h2
    omega
  have hu1pow : u1 ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  have hu2pow : u2 ^ 2 ≠ 0 := by
    intro hz
    have : u2 ^ 2 * n2 = 0 := by rw [hz]; ring
    rw [← heq] at this
    exact mul_ne_zero hu1pow hn1z this
  have hu2z : u2 ≠ 0 := by
    intro hz
    exact hu2pow (by rw [hz]; norm_num)
  apply Nat.eq_of_factorization_eq hk1z hk2z
  intro p
  have hc := congrArg (fun n : ℕ => n.factorization p) heq
  have hL : (u1 ^ 2 * n1).factorization p =
      2 * u1.factorization p + n1.factorization p := by
    rw [Nat.factorization_mul hu1pow hn1z]
    simp only [Nat.factorization_pow, Finsupp.add_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul]
  have hR : (u2 ^ 2 * n2).factorization p =
      2 * u2.factorization p + n2.factorization p := by
    rw [Nat.factorization_mul hu2pow hn2z]
    simp only [Nat.factorization_pow, Finsupp.add_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul]
  have hN1 : n1.factorization p = 2 * s1.factorization p + k1.factorization p := by
    rw [← h1, Nat.factorization_mul (pow_ne_zero 2 hs1z) hk1z]
    simp only [Nat.factorization_pow, Finsupp.add_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul]
  have hN2 : n2.factorization p = 2 * s2.factorization p + k2.factorization p := by
    rw [← h2, Nat.factorization_mul (pow_ne_zero 2 hs2z) hk2z]
    simp only [Nat.factorization_pow, Finsupp.add_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul]
  rw [hL, hR, hN1, hN2] at hc
  have b1 := hk1.natFactorization_le_one p
  have b2 := hk2.natFactorization_le_one p
  omega

/-- Kernel-3 branch: primitive pairs whose two norms share squarefree kernel `3`. -/
def H1 : Prop := ∀ a b c d r1 r2 : ℕ, 0 < b → b ≤ a → a.Coprime b →
  0 < d → d ≤ c → c.Coprime d → a^2+a*b+b^2 < c^2+c*d+d^2 →
  a^2+a*b+b^2 = 3 * r1 ^ 2 → c^2+c*d+d^2 = 3 * r2 ^ 2 →
  (a*b*(a+b))^2*(a^2+a*b+b^2) ≠ (c*d*(c+d))^2*(c^2+c*d+d^2)

/-- Non-3 nonsquare kernel branch: primitive pairs whose two norms share a
squarefree kernel `k ≠ 1, 3`. -/
def H2 : Prop := ∀ a b c d k r1 r2 : ℕ, 0 < b → b ≤ a → a.Coprime b →
  0 < d → d ≤ c → c.Coprime d → a^2+a*b+b^2 < c^2+c*d+d^2 →
  Squarefree k → k ≠ 1 → k ≠ 3 →
  a^2+a*b+b^2 = k * r1 ^ 2 → c^2+c*d+d^2 = k * r2 ^ 2 →
  (a*b*(a+b))^2*(a^2+a*b+b^2) ≠ (c*d*(c+d))^2*(c^2+c*d+d^2)

/-- Assemble the H2 step from the kernel-3 and non-3 nonsquare branches using
the squarefree-kernel equality forced by a collision. -/
theorem main : H1 → H2 → OMA.R_oeis_a210484_R1.H2 := by
  intro h1 h2 a b c d p hb hba hco hd hdc hco' hlt hns1 hns2 hp hp3 hpU hpN heq
  have ha : 0 < a := by omega
  have hc : 0 < c := by omega
  have hN1pos : 0 < a ^ 2 + a * b + b ^ 2 := by positivity
  have hN2pos : 0 < c ^ 2 + c * d + d ^ 2 := by positivity
  have hU1pos : 0 < a * b * (a + b) := by positivity
  obtain ⟨k1, s1, hk1pos, hs1pos, hk1eq, hk1⟩ :=
    Nat.sq_mul_squarefree_of_pos hN1pos
  obtain ⟨k2, s2, hk2pos, hs2pos, hk2eq, hk2⟩ :=
    Nat.sq_mul_squarefree_of_pos hN2pos
  have hkeq : k1 = k2 :=
    sqfree_kernel_eq_of_collision hN1pos hU1pos hk1 hk2 hk1eq hk2eq heq
  subst k2
  have hk1ne : k1 ≠ 1 := by
    intro hk1one
    apply hns1
    refine ⟨s1, ?_⟩
    rw [← hk1eq, hk1one]
    ring
  have hN1eq : a ^ 2 + a * b + b ^ 2 = k1 * s1 ^ 2 := by
    rw [← hk1eq]; ring
  have hN2eq : c ^ 2 + c * d + d ^ 2 = k1 * s2 ^ 2 := by
    rw [← hk2eq]; ring
  by_cases hk3 : k1 = 3
  · subst k1
    exact h1 a b c d s1 s2 hb hba hco hd hdc hco' hlt hN1eq hN2eq heq
  · exact h2 a b c d k1 s1 s2 hb hba hco hd hdc hco' hlt hk1 hk1ne hk3 hN1eq hN2eq heq

end OMA.R_oeis_a210484_R1_H2_R1
