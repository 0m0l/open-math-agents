import OMAStatements.S_mo_173668

open OMA.S_mo_173668 OMA.S_mo_173668.HilbertS
open NumberField Matrix.GeneralLinearGroup

theorem OMA.solution : type_of% @OMA.S_mo_173668.main := by
  classical
  intro F _ _ _ k hk k₀ hmax hpar d K ψ ω m hm finiteOrder compatible
    f hf level central q a ha
  let x : G F := scalar (Fin 2) a
  have commute (v : G F) : x * v = v * x := scalar_commute a v
  have hx : Represents K x {x} := by
    constructor
    · intro y
      constructor
      · rintro ⟨u, hu, v, hv, rfl⟩
        exact ⟨x, Finset.mem_singleton_self x, u * v, K.mul_mem hu hv,
          by rw [mul_assoc, commute v, ← mul_assoc]⟩
      · rintro ⟨r, hr, u, hu, rfl⟩
        rw [Finset.mem_singleton.mp hr]
        exact ⟨u, hu, 1, K.one_mem, (mul_one _).symm⟩
    · intro r hr s hs u hu h
      exact (Finset.mem_singleton.mp hr).trans (Finset.mem_singleton.mp hs).symm
  refine ⟨hx, ?_⟩
  intro D hD θ
  change Represents K x D at hD
  obtain ⟨s, hs, w, hw, hxs⟩ := (hD.1 x).mp
    ⟨1, K.one_mem, 1, K.one_mem, by simp⟩
  have hDs : D = {s} := by
    ext r
    rw [Finset.mem_singleton]
    refine ⟨fun hr => ?_, fun h => h.symm ▸ hs⟩
    obtain ⟨u, hu, v, hv, hrx⟩ := (hD.1 r).mpr ⟨r, hr, 1, K.one_mem, by simp⟩
    apply hD.2 r hr s hs (u * v * w) (K.mul_mem (K.mul_mem hu hv) hw)
    rw [hrx, mul_assoc u, commute v, ← mul_assoc u, hxs, ← mul_assoc]
  have hsInv : s⁻¹ = x⁻¹ * w := by
    rw [hxs, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  let N : ℂ := Ideal.absNorm q.asIdeal
  let e : ℤ := k₀ + 2*d - 2
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr
    (ne_of_gt (lt_trans Nat.zero_lt_one (RingOfIntegers.HeightOneSpectrum.one_lt_absNorm q)))
  have hmod : modulus a = N⁻¹ := by
    unfold modulus
    rw [finprod_eq_single _ q]
    · rw [ha.1, WithZero.log_exp, zpow_neg_one]
    · intro v hv
      rw [ha.2 v hv]
      simp
  have hcompat := compatible a
  change (ψ a : ℂ) * modulus a ^ e = (ω a : ℂ) at hcompat
  rw [hmod, inv_zpow] at hcompat
  have hcoef : (ψ a : ℂ) = (ω a : ℂ) * N ^ e := by
    rw [← hcompat, mul_assoc, inv_mul_cancel₀ (zpow_ne_zero e hN), mul_one]
  have hHecke (g : G F) : hecke D f g = (ψ a : ℂ) * f g := by
    rw [hDs, hecke, Finset.sum_singleton, hsInv, ← mul_assoc, level _ w hw]
    change f (g * (scalar (Fin 2) a)⁻¹) = _
    rw [← map_inv, ← scalar_commute a⁻¹ g, central]
    simp
  constructor
  · intro h
    have hex : ∃ g, f g ≠ 0 := by
      by_contra! hn
      exact hf (funext hn)
    obtain ⟨g, hg⟩ := hex
    have hθ : θ = (ψ a : ℂ) := mul_right_cancel₀ hg ((h g).symm.trans (hHecke g))
    have hθ' : θ = (ω a : ℂ) * N ^ e := hθ.trans hcoef
    refine ⟨hθ', ?_⟩
    change (θ / N ^ e) ^ m = 1
    rw [hθ', mul_div_cancel_right₀ _ (zpow_ne_zero e hN), finiteOrder]
  · rintro ⟨hθ, _⟩ g
    rw [hHecke, hcoef, hθ]
