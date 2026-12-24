import OMAStatements.S_mo_328156

open OMA.S_mo_328156
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_328156.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro K _ f hf
    exact ⟨hf.1, Or.inr (Or.inr hf.2)⟩
  · intro K _ _
    simp [jet1IsRegular, jet1IsEtale, eisensteinJet, branchJet]
  · intro A _ _ f hf _ g
    refine ⟨(g.modByMonic f, g.divByMonic f), ⟨(modByMonic_add_div g f).symm,
      degree_modByMonic_lt g hf⟩, ?_⟩
    rintro ⟨r, q⟩ ⟨he, hd⟩
    obtain ⟨hq, hr⟩ := div_modByMonic_unique q r hf ⟨he.symm, hd⟩
    exact Prod.ext hr.symm hq.symm
  · intro R _ n hn p nInv pInv hni hpi
    have hn' : n - 1 + 1 = n := Nat.sub_add_cancel hn
    have hni' : C nInv * C (n : R) = 1 := by rw [← map_mul, hni, map_one]
    have hpi' : C pInv * C p = 1 := by rw [← map_mul, hpi, map_one]
    refine ⟨C pInv * C nInv * X, -C pInv, ?_⟩
    have hx : (X : Polynomial R) * X ^ (n - 1) = X ^ n := by
      rw [mul_comm, ← pow_succ, hn']
    have hprod : C pInv * C nInv * X * eisensteinDerivPoly n =
        C pInv * X ^ n := by
      unfold eisensteinDerivPoly
      calc
        _ = C pInv * (C nInv * C (n : R)) * (X * X ^ (n - 1)) := by ring
        _ = _ := by rw [hni', mul_one, hx]
    rw [hprod, eisensteinPoly]
    calc
      _ = C pInv * C p := by ring
      _ = 1 := hpi'
  · intro K _ n hn
    have hn' : n - 1 ≠ 0 := by omega
    exact ⟨fun x => Or.inl (by simp [branchJacobian]),
      by simp [branchJacobian, zero_pow hn'],
      fun h x => by simp [branchJacobian, h]⟩
