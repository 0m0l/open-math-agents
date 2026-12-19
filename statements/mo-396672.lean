import Mathlib

/-!
# The Johnson filtration contains the lower central series of the Torelli group
Source: https://mathoverflow.net/questions/396672

The asker wants a proof that gamma_k I_g^1 <= J_g^1(k) for the Johnson filtration of the mapping class
group of a surface with one boundary component.  The argument only uses the homomorphism
`rho : M -> Aut(pi)` of a group `M` (here the mapping class group) into the automorphisms of a group
`pi` (here the fundamental group of the surface), so we prove it for an arbitrary such `rho`; the
surface case is the special case `M = Mod_g^1`, `pi = pi_1(S_g^1)`.

`J rho k` is the kernel of `M -> Aut(pi / gamma_k pi)` (elements acting trivially on `pi / gamma_k pi`),
so the asker's `J(k)` is `J rho k` with the asker's `gamma_{k+1}` in the quotient, and the Torelli group
`I = J(1)` is `J rho 1`.  The lower central series `gamma_k I` is `Subgroup.lowerCentralSeries I (k-1)`
(Mathlib indexes from 0), and `J(k) = J rho k` in the above indexing; the claim for all `n`
is `gamma_{n+1} I <= J(n+1)`.
-/

namespace OMA.S_mo_396672

/-- Elements of `M` acting trivially on `pi / gamma_k pi`, where `gamma_k pi` is
`(⊤ : Subgroup pi).lowerCentralSeries (k-1)` in Mathlib indexing; here `k` is the Mathlib index, so
`J rho k` is the kernel of the action on `pi / lowerCentralSeries k`. -/
def J {π M : Type*} [Group π] [Group M] (ρ : M →* MulAut π) (k : ℕ) : Subgroup M where
  carrier := {m | ∀ x : π, (QuotientGroup.mk (ρ m x) : π ⧸ (⊤ : Subgroup π).lowerCentralSeries k)
    = QuotientGroup.mk x}
  mul_mem' := by
    intro a b ha hb x
    have h1 := ha (ρ b x)
    have h2 := hb x
    simp only [map_mul, MulAut.mul_apply]
    rw [h1, h2]
  one_mem' := by
    intro x
    simp
  inv_mem' := by
    intro a ha x
    have h1 := ha (ρ a⁻¹ x)
    have h3 : ρ a (ρ a⁻¹ x) = x := by
      rw [← MulAut.mul_apply, ← map_mul]; simp
    rw [h3] at h1
    exact h1.symm

theorem main : ∀ (π M : Type) [Group π] [Group M] (ρ : M →* MulAut π) (n : ℕ),
    (J ρ 1).lowerCentralSeries n ≤ J ρ (n + 1) := by
  sorry

end OMA.S_mo_396672
