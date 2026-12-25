import OMAStatements.S_mo_430368

/-!
Source: https://mathoverflow.net/questions/430368
Credit: @Kay0k1

Uniqueness criterion for a proposed regulator continuation: agreement with zeta on a right half-plane forces agreement throughout any connected analytic domain meeting it. Does not construct an etale comparison.
-/

theorem OMA.solution : type_of% @OMA.S_mo_430368.main := by
  intro f U z hc hz hr hf hg he
  apply hf.eqOn_of_preconnected_of_eventuallyEq hg hc hz
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hr] with w hw
  exact he w hw
