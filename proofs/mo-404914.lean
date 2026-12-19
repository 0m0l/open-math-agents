import OMAStatements.S_mo_404914

open OMA.S_mo_404914

namespace OMA.P_mo_404914

theorem counter {A : Type} [CommRing A] [IsDomain A] [ValuationRing A]
    (x y : A) (hx : x ≠ 0) (hy : ¬ IsUnit y) (hd : ∀ n : ℕ, y ^ n ∣ x) :
    ∃ (B : Type) (_ : CommRing B) (f : A →+* B), DVRLifts f ∧ ¬ VLifts f := by
  classical
  let L := Localization.Away y
  let I : Ideal A := Ideal.span {x}
  let Q := A ⧸ I
  let f : A →+* L × Q := (algebraMap A L).prod (Ideal.Quotient.mk I)
  refine ⟨L × Q, inferInstance, f, ?_, ?_⟩
  · intro V _ _ _ φ
    refine ⟨V, inferInstance, inferInstance, inferInstance, RingHom.id V,
      fun _ _ h => h, isLocalHom_id V, ?_⟩
    by_cases hu : IsUnit (φ y)
    · refine ⟨(IsLocalization.Away.lift y hu : L →+* V).comp (RingHom.fst L Q), ?_⟩
      ext a
      change IsLocalization.Away.lift y hu (algebraMap A L a) = φ a
      exact IsLocalization.Away.lift_eq y hu a
    · let J : Ideal V := Ideal.span {φ y}
      have hJ : J ≠ ⊤ := fun h => hu (Ideal.span_singleton_eq_top.mp h)
      have hm : φ x ∈ ⨅ n : ℕ, J ^ n := by
        rw [Ideal.mem_iInf]
        intro n
        change φ x ∈ (Ideal.span {φ y} : Ideal V) ^ n
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        simpa only [map_pow] using map_dvd φ (hd n)
      rw [Ideal.iInf_pow_eq_bot_of_isLocalRing J hJ, Ideal.mem_bot] at hm
      have hkill : ∀ a : A, a ∈ I → φ a = 0 := by
        intro a ha
        obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
        simp [hm]
      refine ⟨(Ideal.Quotient.lift I φ hkill).comp (RingHom.snd L Q), ?_⟩
      ext a
      rfl
  · intro h
    obtain ⟨W, _, _, _, ι, hi, hl, ψ, he⟩ := h A (RingHom.id A)
    letI := hl
    have hcomp (a : A) : ψ (f a) = ι a := DFunLike.congr_fun he a
    let e : L × Q := (1, 0)
    let d : L × Q := (0, 1)
    have hed : e * d = 0 := by ext <;> simp [e, d]
    have hs : e + d = 1 := by ext <;> simp [e, d]
    have hz : ψ e * ψ d = 0 := by rw [← map_mul, hed, map_zero]
    rcases mul_eq_zero.mp hz with h0 | h0
    · have hq : Ideal.Quotient.mk I x = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton x))
      have hxe : f x * e = f x := by ext <;> simp [f, e, hq]
      have hn : ψ (f x) = 0 := by
        rw [← hxe, map_mul, h0, mul_zero]
      exact hx (hi (by simpa using (hcomp x).symm.trans hn))
    · have h1 : ψ e = 1 := by
        have hh := congrArg ψ hs
        simpa [h0] using hh
      obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp (IsLocalization.Away.algebraMap_isUnit (S := L) y)
      have hb' : f y * (b, 0) = e := by ext <;> simp [f, e, hb]
      apply hy ((isUnit_map_iff ι y).mp ?_)
      rw [← hcomp]
      exact isUnit_iff_exists_inv.mpr ⟨ψ (b, 0), by rw [← map_mul, hb', h1]⟩

abbrev G := ℤ ×ₗ ℤ
abbrev K := HahnSeries G ℚ
noncomputable def v := (HahnSeries.addVal G ℚ).toValuation
noncomputable def A := v.valuationSubring

noncomputable def m (g : G) (hg : 0 ≤ g) : A :=
  ⟨HahnSeries.single g 1, by
    change (0 : WithTop G) ≤ (HahnSeries.single g (1 : ℚ)).orderTop
    rw [HahnSeries.orderTop_single one_ne_zero]
    exact WithTop.coe_le_coe.mpr hg⟩

theorem nonneg_x (n : ℕ) : (0 : G) ≤ toLex (1, -(n : ℤ)) := by
  change toLex (0, 0) ≤ _
  rw [Prod.Lex.toLex_le_toLex]
  exact Or.inl (by norm_num)

theorem pos_y : (0 : G) < toLex (0, 1) := by
  change toLex (0, 0) < _
  rw [Prod.Lex.toLex_lt_toLex]
  exact Or.inr ⟨rfl, by norm_num⟩

end OMA.P_mo_404914

open OMA.P_mo_404914

theorem OMA.solution : type_of% @OMA.S_mo_404914.main := by
  let x := m (toLex (1, 0)) (by simpa using nonneg_x 0)
  let y := m (toLex (0, 1)) pos_y.le
  have hx : x ≠ 0 := by
    intro h
    have hh := congrArg (fun z : A => (z : K)) h
    exact HahnSeries.single_ne_zero one_ne_zero hh
  have hy : ¬ IsUnit y := by
    change y ∈ IsLocalRing.maximalIdeal A
    unfold A at y ⊢
    rw [Valuation.mem_maximalIdeal_iff]
    change (0 : WithTop G) < (HahnSeries.single (toLex (0, 1) : G) (1 : ℚ)).orderTop
    rw [HahnSeries.orderTop_single one_ne_zero]
    exact WithTop.coe_lt_coe.mpr pos_y
  have hd (n : ℕ) : y ^ n ∣ x := by
    refine ⟨m (toLex (1, -(n : ℤ))) (nonneg_x n), ?_⟩
    apply Subtype.ext
    change HahnSeries.single (toLex (1, 0) : G) (1 : ℚ) =
      HahnSeries.single (toLex (0, 1) : G) (1 : ℚ) ^ n *
      HahnSeries.single (toLex (1, -(n : ℤ)) : G) (1 : ℚ)
    rw [HahnSeries.single_pow, HahnSeries.single_mul_single, one_pow, one_mul]
    apply congrArg (fun g : G => HahnSeries.single g (1 : ℚ))
    apply ofLex.injective
    change ((1 : ℤ), (0 : ℤ)) = n • ((0 : ℤ), (1 : ℤ)) + (1, -(n : ℤ))
    ext <;> simp
  obtain ⟨B, _, f, h⟩ := counter x y hx hy hd
  exact ⟨A, B, inferInstance, inferInstance, f, h⟩
