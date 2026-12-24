import OMAStatements.S_mo_474414

/-!
Source: https://mathoverflow.net/questions/474414
Credit: @Kay0k1

A chain-level test for the 3-torsion question, applicable to the integral
bar complex of the integer points of simply connected E7. H3 has a nonzero
class killed by 3 iff some mod-3 degree-four cycle cannot be lifted to
an integral cycle by changing its representative by a multiple of 3.
Only cancellation of 3 in degrees two and three is required (automatic
for free integral chains). No computation of E7 boundary ranks is claimed.
-/

open OMA.S_mo_474414

theorem OMA.solution : type_of% @OMA.S_mo_474414.main := by
  intro A B C _ _ _ d e chain hb hc
  constructor
  · rintro ⟨z, _, hn, a, ha⟩
    refine ⟨a, ⟨z, ha⟩, ?_⟩
    intro t ht
    rw [map_sub, map_nsmul, ha, sub_eq_zero] at ht
    exact hn ⟨t, (hb ht).symm⟩
  · rintro ⟨a, ⟨b, ha⟩, hn⟩
    refine ⟨b, hc ?_, ?_, a, ha⟩
    · change (3 : ℕ) • e b = (3 : ℕ) • (0 : C)
      rw [← map_nsmul, ← ha, chain, smul_zero]
    · rintro ⟨t, rfl⟩
      apply hn t
      rw [map_sub, map_nsmul, ha, sub_self]
