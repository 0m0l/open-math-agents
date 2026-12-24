import OMAStatements.S_mo_93538

open OMA.S_mo_93538
open scoped NumberField
open IsCyclotomicExtension

namespace OMA.P_mo_93538

abbrev U := (ZMod 8)ˣ

theorem unit_of_pair {x y : K} (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y)
    (h : x * y = 1) : IsIntegerUnit x := by
  let a : 𝓞 K := ⟨x, hx⟩
  let b : 𝓞 K := ⟨y, hy⟩
  have hab : a * b = 1 := by
    exact Subtype.ext h
  exact ⟨Units.mkOfMulEqOne a b hab, rfl⟩

theorem unit_data {x y : K} (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y)
    (h : x * y = 1) (σ : G) : σ x ≠ 0 ∧ IsIntegerUnit (x / σ x) := by
  have hh : σ x * σ y = 1 := by rw [← map_mul, h, map_one]
  have hn : σ x ≠ 0 := by
    intro H
    simp [H] at hh
  have hi : (σ x)⁻¹ = σ y := by
    apply (mul_left_cancel₀ hn)
    rw [mul_inv_cancel₀ hn, hh]
  refine ⟨hn, unit_of_pair (y := y * σ x) ?_ (hy.mul (map_isIntegral_int σ hx)) ?_⟩
  · rw [div_eq_mul_inv, hi]
    exact hx.mul (map_isIntegral_int σ hy)
  · rw [div_eq_mul_inv, hi]
    calc
      x * σ y * (y * σ x) = (x * y) * (σ x * σ y) := by ring
      _ = 1 := by rw [h, hh, mul_one]

theorem perm_data (e : U ≃ Fin 4) :
    ∃ r : U →* Equiv.Perm (Fin 4), Function.Injective r ∧
      ∀ a : U, ∀ i, r a i = e (a * e.symm i) := by
  let r : U →* Equiv.Perm (Fin 4) :=
    { toFun := fun a => e.permCongr (Equiv.mulLeft a)
      map_one' := by ext i; simp [Equiv.permCongr_apply]
      map_mul' := by intros; ext i; simp [Equiv.permCongr_apply, mul_assoc] }
  refine ⟨r, ?_, fun a i => rfl⟩
  intro a b h
  have H := congrArg (fun p : Equiv.Perm (Fin 4) => p (e 1)) h
  change e (a * e.symm (e 1)) = e (b * e.symm (e 1)) at H
  simpa using H

theorem no_cyclic : ¬ IsCyclic U := by
  intro h
  letI := h
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp h
  have hc : Nat.card U = 4 := by rw [Nat.card_eq_fintype_card]; decide
  have hp : ∀ x : U, x ^ 2 = 1 := by decide
  have hd := orderOf_dvd_of_pow_eq_one (hp g)
  rw [hg, hc] at hd
  omega

end OMA.P_mo_93538

open OMA.P_mo_93538

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_93538.main := by
  letI : NeZero ((8 : ℕ) : ℚ) := ⟨by norm_num⟩
  letI : IsCyclotomicExtension {8} ℚ K := CyclotomicField.isCyclotomicExtension 8 ℚ
  let z := zeta 8 ℚ K
  have hz : IsPrimitiveRoot z 8 := zeta_spec 8 ℚ K
  have hz4 : z ^ 4 = -1 := by
    have hp : (z ^ 4)^2 = 1 := by rw [← pow_mul]; exact hz.pow_eq_one
    rcases sq_eq_one_iff.mp hp with h | h
    · have := (hz.pow_eq_one_iff_dvd 4).mp h
      norm_num at this
    · exact h
  let u : K := 1 + z + z^2
  have hu : IsIntegral ℤ u := (isIntegral_one.add (hz.isIntegral (by decide))).add
    ((hz.isIntegral (by decide)).pow 2)
  let E : G ≃* U := autEquivPow K (Polynomial.cyclotomic.irreducible_rat (by decide))
  let a : U := ZMod.unitOfCoprime 3 (by decide)
  have ha : a ≠ 1 := by decide
  have ha2 : a ^ 2 = 1 := by decide
  let τ : G := E.symm a
  have hτ1 : τ ≠ 1 := by
    intro h
    apply ha
    simpa [τ, h] using (E.apply_symm_apply a).symm
  have hτ2 : τ ^ 2 = 1 := by
    apply E.injective
    simp [τ, ha2]
  have horder : orderOf τ = 2 := orderOf_eq_prime hτ2 hτ1
  have hτz : τ z = z^3 := by
    have h := (zeta_spec 8 ℚ K).autToPow_spec ℚ τ
    change z ^ ((E τ : U) : ZMod 8).val = τ z at h
    rw [show E τ = a by simp [τ]] at h
    exact h.symm
  have hn : u * τ u = 1 := by
    simp only [u, map_add, map_one, map_pow, hτz]
    linear_combination (z^4 + z^3 + z^2 + z) * hz4
  have hrec : z = (1 - 11*u + 7*u^2 - 2*u^3) / 3 := by
    apply (eq_div_iff (by norm_num : (3:K) ≠ 0)).mpr
    dsimp [u]
    linear_combination (2*z^2+6*z+5) * hz4
  have hne : τ u ≠ u := by
    intro H
    have H' : z^3 = z := calc
      z^3 = τ z := hτz.symm
      _ = τ ((1 - 11*u + 7*u^2 - 2*u^3) / 3) := congrArg (fun x => τ x) hrec
      _ = z := by
        change τ ((1 - 11*u + 7*u^2 - 2*u^3) / 3) = z
        rw [map_div₀ τ]
        simp only [map_sub, map_add, map_mul, map_pow, H]
        simp only [map_one, map_ofNat]
        exact hrec.symm
    have hz0 := hz.ne_zero (by decide)
    have hz2 : z^2 = 1 := by
      apply mul_left_cancel₀ hz0
      simpa [pow_succ, mul_comm] using H'
    have := (hz.pow_eq_one_iff_dvd 2).mp hz2
    norm_num at this
  have htop : IntermediateField.adjoin ℚ ({u} : Set K) = ⊤ := by
    apply top_unique
    rw [← IntermediateField.adjoin_eq_top_of_algebra ℚ _ (adjoin_primitive_root_eq_top hz)]
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    have hx' : x = z := by simpa using hx
    subst x
    rw [hrec]
    have hum := IntermediateField.mem_adjoin_simple_self ℚ u
    exact div_mem (sub_mem (add_mem (sub_mem (one_mem _) (mul_mem (by norm_num) hum))
      (mul_mem (by norm_num) (pow_mem hum 2))) (mul_mem (by norm_num) (pow_mem hum 3))) (by norm_num)
  have hc : Fintype.card U = 4 := by decide
  let e := Fintype.equivFinOfCardEq hc
  obtain ⟨r, hr, hr'⟩ := perm_data e
  let ρ : G →* Equiv.Perm (Fin 4) := r.comp E.toMonoidHom
  let p := ρ τ
  have hp_def : p = r a := by change r (E τ) = r a; simp [τ]
  have hp (i : Fin 4) : p i ≠ i := by
    intro H
    rw [hp_def] at H
    rw [hr'] at H
    have H' := e.injective (H.trans (e.apply_symm_apply i).symm)
    exact ha (mul_right_cancel (H'.trans (one_mul _).symm))
  have hpp (i : Fin 4) : p (p i) = i := by
    have H : r a (r a i) = i := by
      rw [hr', hr', e.symm_apply_apply, ← mul_assoc, ← pow_two, ha2, one_mul, e.apply_symm_apply]
    simpa only [hp_def] using H
  let d : Fin 4 → K := fun i => if i < p i then u else 1
  have hd0 : d 0 = u := by
    have h : (0 : Fin 4) < p 0 := by
      have := hp 0
      omega
    simp [d, h]
  refine ⟨d, ρ, τ, IsCyclotomicExtension.isGalois {8} ℚ K, ?_, hr.comp E.injective, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ γ
    apply E.injective
    simp [mul_comm]
  · apply top_unique
    rw [← htop]
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact IntermediateField.subset_adjoin _ _ ⟨0, hd0⟩
  · intro i
    dsimp [d]
    split
    · exact hu
    · exact isIntegral_one
  · intro i σ
    dsimp [d]
    split
    · exact unit_data hu (map_isIntegral_int τ hu) hn σ
    · exact unit_data (y := 1) isIntegral_one isIntegral_one (by simp) σ
  · rw [hd0]
    exact unit_of_pair hu (map_isIntegral_int τ hu) hn
  · simpa [hd0] using hne
  · left
    rw [horder, hd0]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.zero_add, Nat.reduceAdd, pow_one, one_mul, hτ2]
    change τ u * u = 1
    rw [mul_comm, hn]
  · intro i
    left
    rw [hd0]
    change u * τ (d i) = d (p i)
    by_cases H : i < p i
    · have H' : ¬ p i < p (p i) := by rw [hpp]; omega
      simpa [d, H, H'] using hn
    · have H' : p i < p (p i) := by rw [hpp]; exact lt_of_le_of_ne (le_of_not_gt H) (hp i)
      simp [d, H, H']
  · dsimp
    rw [hd0, htop]
    intro h
    have hG := (AlgEquiv.autCongr (IntermediateField.topEquiv : (⊤ : IntermediateField ℚ K) ≃ₐ[ℚ] K)).isCyclic.mp h
    exact no_cyclic (E.isCyclic.mp hG)
