import OMAStatements.S_mo_449861

open OMA.S_mo_449861
open scoped BigOperators
open MvPolynomial

namespace OMA.P_mo_449861

abbrev P (n : ℕ) := MvPolynomial (Fin n) ℤ

lemma d_ne (n : ℕ) : (∏ i : Fin n, X i : P n) ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun i _ => X_ne_zero i

lemma upper (n : ℕ) : ringKrullDim (TorusRepRing n) ≤ (n : WithBot ℕ∞) + 1 := by
  have h : ringKrullDim (TorusRepRing n) ≤ ringKrullDim (P n) := by
    let e := IsLocalization.primeSpectrumOrderIso (Submonoid.powers ((∏ i : Fin n, X i : P n))) (TorusRepRing n)
    exact Order.krullDim_le_of_strictMono (fun x => (e x).val)
      (fun a b hab => e.strictMono hab)
  refine h.trans ?_
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
    IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField]
  simp [add_comm]

lemma lower (n : ℕ) : (n : WithBot ℕ∞) + 1 ≤ ringKrullDim (TorusRepRing n) := by
  induction n with
  | zero =>
    let f : P 0 →+* ℤ := eval₂Hom (RingHom.id ℤ) (fun _ => 1)
    have hu : IsUnit (f ((∏ i : Fin 0, X i : P 0))) := by simp [f]
    let g : TorusRepRing 0 →+* ℤ := IsLocalization.Away.lift ((∏ i : Fin 0, X i : P 0)) hu
    have hs : Function.Surjective g := by
      intro z
      refine ⟨algebraMap (P 0) (TorusRepRing 0) (C z), ?_⟩
      simp [g, f]
    simpa [IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField] using
      ringKrullDim_le_of_surjective g hs
  | succ n ih =>
    let f : P (n+1) →+* P n := eval₂Hom C (Fin.cases 1 X)
    have hd : f ((∏ i : Fin (n+1), X i : P (n+1))) = (∏ i : Fin n, X i : P n) := by
      simp [f, Fin.prod_univ_succ, map_prod]
    have hfs : Function.Surjective f := by
      have he : f.comp (rename Fin.succ).toRingHom = RingHom.id (P n) := by
        apply MvPolynomial.ringHom_ext
        · intro z
          simp [f]
        · intro i
          simp [f]
      intro p
      exact ⟨rename Fin.succ p, DFunLike.congr_fun he p⟩
    letI : IsLocalization.Away (f ((∏ i : Fin (n+1), X i : P (n+1)))) (TorusRepRing n) := by
      rw [hd]
      infer_instance
    let g := IsLocalization.Away.map (TorusRepRing (n+1)) (TorusRepRing n) f ((∏ i : Fin (n+1), X i : P (n+1)))
    have hgs : Function.Surjective g := by
      apply (IsLocalization.Away.map_surjective_iff (TorusRepRing (n+1)) (TorusRepRing n) f ((∏ i : Fin (n+1), X i : P (n+1)))).mpr
      intro a
      obtain ⟨b, hb⟩ := hfs a
      exact ⟨b, 0, by simp [hb]⟩
    letI : IsDomain (TorusRepRing (n+1)) :=
      IsLocalization.Away.isDomain _ (d_ne (n+1))
    have hinj : Function.Injective (algebraMap (P (n+1)) (TorusRepRing (n+1))) :=
      IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors (d_ne (n+1)))
    let r := algebraMap (P (n+1)) (TorusRepRing (n+1)) (X 0 - 1)
    have hr : r ≠ 0 := by
      intro h
      have he := hinj (h.trans (map_zero _).symm)
      have he' := congrArg (constantCoeff : P (n+1) →+* ℤ) he
      simp at he'
    have hz : g r = 0 := by
      simp [g, r, IsLocalization.Away.map, IsLocalization.map_eq, f]
    have h := ringKrullDim_succ_le_of_surjective g hgs
      (mem_nonZeroDivisors_iff_ne_zero.mpr hr) hz
    calc
      ((n+1 : ℕ) : WithBot ℕ∞) + 1 = ((n : WithBot ℕ∞) + 1) + 1 := by push_cast; rfl
      _ ≤ ringKrullDim (TorusRepRing n) + 1 := by gcongr
      _ ≤ _ := h

lemma integral_dim : part2_integral_extension_preserves_dim := by
  intro R S _ _ _ _ hinj
  apply le_antisymm
  · unfold ringKrullDim Order.krullDim
    apply iSup_le
    intro l
    have hker : (⊥ : Ideal S).comap (algebraMap R S) ≤ l.head.asIdeal := by
      rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp hinj]
      exact bot_le
    obtain ⟨Q, _, hQ, hQeq⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal (⊥ : Ideal S) hker
    letI : Q.LiesOver l.head.asIdeal := ⟨hQeq.symm⟩
    obtain ⟨L, hlen, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp l Q
    rw [← hlen]
    exact le_iSup (fun p : LTSeries (PrimeSpectrum S) => (p.length : WithBot ℕ∞)) L
  · apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
    intro a b hab
    exact Ideal.IsIntegral.comap_lt_comap hab

end OMA.P_mo_449861

theorem OMA.solution : type_of% @OMA.S_mo_449861.main := by
  let h1 : part1_torus_rep_ring_dim := fun n =>
    le_antisymm (OMA.P_mo_449861.upper n) (OMA.P_mo_449861.lower n)
  refine ⟨h1, OMA.P_mo_449861.integral_dim, ?_⟩
  intro n R _ _ _ h
  exact (OMA.P_mo_449861.integral_dim R (TorusRepRing n) h).trans (h1 n)
