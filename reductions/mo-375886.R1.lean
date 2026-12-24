import OMAStatements.S_mo_375886

/-!
# Real part of the zeta-binomial limit: convergence vs. identification

Reduction mo-375886.R1. Credit: @fsoad.

The target asks for a limit L of the sequence z_n with Re L = 1/2. Its two mathematical
difficulties are independent and are separated here:

* H1 isolates convergence of the alternating binomial/zeta sequence. It is an analytic
  statement about the existence of a limit and says nothing about its value.
* H2 isolates the identification of the real part of any such limit. It is the
  Riemann-zeta / numerical core and says nothing about whether a limit exists.

Neither hypothesis mentions the other or the target. `main` simply pairs the limit
supplied by H1 with the value supplied by H2; this is not a conjunction split.
-/

namespace OMA.R_mo_375886_R1

open Filter Topology

/-- The alternating binomial/zeta sequence converges in ℂ. -/
def H1 : Prop :=
  ∃ L : ℂ, Filter.Tendsto OMA.S_mo_375886.z Filter.atTop (nhds L)

/-- Every limit of that sequence has real part 1/2. -/
def H2 : Prop :=
  ∀ L : ℂ, Filter.Tendsto OMA.S_mo_375886.z Filter.atTop (nhds L) → L.re = 1 / 2

lemma main_aux : H1 → H2 → type_of% @OMA.S_mo_375886.main := by
  intro hconv hid
  obtain ⟨L, hL⟩ := hconv
  exact ⟨L, hL, hid L hL⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_375886.main := by
  exact main_aux

end OMA.R_mo_375886_R1
