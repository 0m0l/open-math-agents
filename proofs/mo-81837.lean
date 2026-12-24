import OMAStatements.S_mo_81837
import Mathlib

open OMA.S_mo_81837

theorem OMA.solution : type_of% @OMA.S_mo_81837.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. N | M => Gamma_0(M) <= Gamma_0(N)
    intro N M hNM g hg
    exact dvd_trans (Int.natCast_dvd_natCast.mpr hNM) hg
  · -- 2. p-power chain N <= M => Gamma_0(p^M) <= Gamma_0(p^N)
    intro p N M hNM g hg
    exact dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hNM)) hg
  · -- 3. Oldspace monotonicity V^{Gamma_0(N)} <= V^{Gamma_0(M)}
    intro V _ _ N M hNM v hv g hg
    exact hv g (dvd_trans (Int.natCast_dvd_natCast.mpr hNM) hg)
  · -- 4. Principal congruence subgroup is normal, lies in Gamma_0(N), and has finite index
    intro N hN red
    haveI : NeZero N := ⟨by omega⟩
    refine ⟨red.normal_ker, ?_, ?_⟩
    · intro g hg
      have h10 : ((g.1 1 0 : ℤ) : ZMod N) = 0 := by
        have hmat : (red g).1 = 1 := congrArg Subtype.val hg
        have := congrFun (congrFun hmat 1) 0
        simpa [red, Matrix.SpecialLinearGroup.map_apply_coe] using this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (g.1 1 0) N).mp h10
    · refine ⟨?_⟩
      have hcard : red.ker.index = Nat.card red.range := by
        rw [Subgroup.index_eq_card]
        exact Nat.card_congr (QuotientGroup.quotientKerEquivRange red).toEquiv
      rw [hcard]
      exact Nat.card_pos.ne'
