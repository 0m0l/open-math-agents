import OMAStatements.S_mo_300337
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_300337.main := by
  intro R S _ _ _ _ _ hR hS hd
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).2 (by
    by_contra h
    obtain ⟨m, hm⟩ := Ideal.exists_maximal S
    have hk := (RingHom.ker_isPrime (algebraMap R S)).isMaximal (by simpa [RingHom.injective_iff_ker_eq_bot] using h)
    have he := hk.eq_of_le (Ideal.IsPrime.ne_top (Ideal.comap_isPrime (algebraMap R S) m)) (Ideal.comap_mono bot_le)
    have : (m.comap (algebraMap R S)).IsMaximal := he ▸ hk
    have hh := hd m
    dsimp only at hh
    rw [(Ideal.map_eq_bot_iff_le_ker _).2 fun x hx => by rw [RingHom.mem_ker, IsScalarTower.algebraMap_apply R S, RingHom.mem_ker.1 (he ▸ hx : x ∈ RingHom.ker (algebraMap R S)), map_zero], (RingEquiv.quotientBot (Localization.AtPrime m)).ringKrullDim, hS m, hR] at hh
    exact absurd hh (by decide))
  infer_instance
