import Mathlib

/-!
# MO 511345, Jet vs. geometric tangent cones

Consider the smooth locus in the real line cut out by one flat equation
u(x) = exp(-1/x) for x > 0, extended by zero for x ≤ 0.
We compare it to the ambient line at the origin. Work with smooth representatives:
the local ring of the line is A / germZero, that of the locus is
A / (germZero + (u)). These are germs since smooth germs on the line admit
global representatives by a cutoff. In both presentations m is the inverse
image of the maximal ideal. Thus adding m^k to the respective defining ideals
gives precisely the congruences presenting their k-th order truncations
(powers of the maximal ideal commute with passage to the quotient).

All these congruences coincide, so even the whole compatible system of finite
jets, hence also the associated graded and the initial relations used in
the question, cannot distinguish the loci. Yet their cones of one-sided
smooth curve velocities differ. We use a smooth extension of the curve
to negative times but impose the equation only on the right.
-/

namespace OMA.S_mo_511345
open Filter Topology Set
open scoped ContDiff

noncomputable def smoothRing : Subring (ℝ → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : ℝ => (0 : ℝ))
    exact contDiff_const
  one_mem' := by
    change ContDiff ℝ ∞ (fun _ : ℝ => (1 : ℝ))
    exact contDiff_const
  add_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ g at hg
    change ContDiff ℝ ∞ (fun x => f x + g x)
    exact hf.add hg
  neg_mem' := by
    intro f hf
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ (fun x => - f x)
    exact hf.neg
  mul_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ g at hg
    change ContDiff ℝ ∞ (fun x => f x * g x)
    exact hf.mul hg

abbrev A := ↥smoothRing

noncomputable def m : Ideal A where
  carrier := {f | f.val 0 = 0}
  zero_mem' := rfl
  add_mem' := by
    intro f g (hf : f.val 0 = 0) (hg : g.val 0 = 0)
    exact show f.val 0 + g.val 0 = 0 from by rw [hf, hg, add_zero]
  smul_mem' := by
    intro f g (hg : g.val 0 = 0)
    exact show f.val 0 * g.val 0 = 0 from by rw [hg, mul_zero]

noncomputable def germZero : Ideal A where
  carrier := {f | ∀ᶠ x in 𝓝 (0 : ℝ), f.val x = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' := by
    intro f g hf hg
    change ∀ᶠ x in 𝓝 (0 : ℝ), f.val x = 0 at hf
    change ∀ᶠ x in 𝓝 (0 : ℝ), g.val x = 0 at hg
    change ∀ᶠ x in 𝓝 (0 : ℝ), f.val x + g.val x = 0
    filter_upwards [hf, hg] with x a b
    rw [a, b, add_zero]
  smul_mem' := by
    intro f g hg
    change ∀ᶠ x in 𝓝 (0 : ℝ), g.val x = 0 at hg
    change ∀ᶠ x in 𝓝 (0 : ℝ), f.val x * g.val x = 0
    filter_upwards [hg] with x a
    rw [a, mul_zero]

noncomputable def u : A := ⟨expNegInvGlue, expNegInvGlue.contDiff⟩

def velocities (F : ℝ → ℝ) : Set ℝ :=
  {v | ∃ γ : ℝ → ℝ, ContDiffAt ℝ ∞ γ 0 ∧ γ 0 = 0 ∧ HasDerivAt γ v 0 ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), F (γ t) = 0}

theorem main :
    u ∉ germZero ∧ u ∈ m ∧
    (∀ k : ℕ, (germZero ⊔ Ideal.span ({u} : Set A)) ⊔ m ^ k = germZero ⊔ m ^ k) ∧
    velocities u.val = Iic 0 ∧ velocities (fun _ => 0) = univ ∧
    velocities u.val ≠ velocities (fun _ => 0) := by
  sorry

end OMA.S_mo_511345
