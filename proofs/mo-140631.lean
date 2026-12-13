import OMAStatements.S_mo_140631

-- Problem: Localisation of injectives
-- Upstream: formal-conjectures statements/mo-140631.lean:0 (declaration OMA.S_mo_140631.main)
-- Credit: @minimumnz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

section SolutionMo140631

private lemma injective_of_zero_or_inv {S : Type} [CommRing S]
    (hfield : ∀ z : S, z = 0 ∨ ∃ w : S, z * w = 1)
    (Q : Type) [AddCommGroup Q] [Module S Q] : Module.Injective S Q := by
  refine Module.Baer.injective fun I g => ?_
  by_cases hbot : ∀ x ∈ I, x = 0
  · refine ⟨0, fun x hx => ?_⟩
    have hx0 : (⟨x, hx⟩ : I) = 0 := Subtype.ext (hbot x hx)
    simp [hx0]
  · push Not at hbot
    obtain ⟨u, huI, hu0⟩ := hbot
    rcases hfield u with rfl | ⟨v, huv⟩
    · exact absurd rfl hu0
    · have h1 : (1 : S) ∈ I := by
        have hv : v * u ∈ I := I.mul_mem_left v huI
        rwa [mul_comm, huv] at hv
      have hall : ∀ x : S, x ∈ I := fun x => by
        simpa using I.mul_mem_left x h1
      let incl : S →ₗ[S] I :=
        { toFun := fun x => ⟨x, hall x⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact ⟨g.comp incl, fun _ _ => rfl⟩

private lemma atPrime_zero_or_inv {R : Type} [CommRing R]
    (hreg : ∀ a : R, ∃ b : R, a * a * b = a)
    (p : Ideal R) [p.IsPrime] (z : Localization.AtPrime p) :
    z = 0 ∨ ∃ w : Localization.AtPrime p, z * w = 1 := by
  induction z using Localization.induction_on with
  | H data =>
    rcases data with ⟨r, s⟩
    dsimp only
    by_cases hrp : r ∈ p
    · left
      obtain ⟨b, hb⟩ := hreg r
      have hrb : r * b ∈ p := p.mul_mem_right b hrp
      have h1_not : 1 - r * b ∉ p := by
        intro hmem
        have h1 : (1 : R) ∈ p := by
          have := p.add_mem hmem hrb
          simpa using this
        exact Ideal.IsPrime.ne_top ‹_› (p.eq_top_iff_one.mpr h1)
      let u : p.primeCompl := ⟨1 - r * b, h1_not⟩
      rw [← Localization.mk_zero (1 : p.primeCompl), Localization.mk_eq_mk_iff,
        Localization.r_iff_exists]
      refine ⟨u, ?_⟩
      simp only [Submonoid.coe_one, one_mul, mul_zero]
      change (1 - r * b) * r = 0
      linear_combination -hb
    · right
      let r' : p.primeCompl := ⟨r, hrp⟩
      refine ⟨Localization.mk (s : R) r', ?_⟩
      rw [Localization.mk_mul]
      have hcomm : r * (s : R) = (s * r' : p.primeCompl) := by
        simp [r', mul_comm]
      calc Localization.mk (r * (s : R)) (s * r')
          = Localization.mk ((s * r' : p.primeCompl) : R) (s * r') := by rw [hcomm]
        _ = 1 := Localization.mk_self (s * r')

private def finSuppIdeal (K : Type) [Field K] : Ideal (ℕ → K) where
  carrier := {f : ℕ → K | ∃ N : ℕ, ∀ n ≥ N, f n = 0}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    simp [h₁ n (le_trans (le_max_left _ _) hn), h₂ n (le_trans (le_max_right _ _) hn)]
  smul_mem' := by
    rintro c f ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    simp [hN n hn]

end SolutionMo140631

theorem OMA.solution : type_of% @OMA.S_mo_140631.main := by
  refine ⟨fun R _ hreg M _ _ _ p _ =>
    injective_of_zero_or_inv (atPrime_zero_or_inv hreg p) (LocalizedModule p.primeCompl M), ?_⟩
  intro K _ hRefl
  have hreg_pi : ∀ a : ℕ → K, ∃ b : ℕ → K, a * a * b = a := by
    intro a
    refine ⟨fun n => (a n)⁻¹, ?_⟩
    ext n
    change a n * a n * (a n)⁻¹ = a n
    by_cases h0 : a n = 0
    · simp [h0]
    · rw [mul_assoc, mul_inv_cancel₀ h0, mul_one]
  let I := finSuppIdeal K
  have hInj : Module.Injective (ℕ → K) I :=
    hRefl I (fun p _ =>
      injective_of_zero_or_inv (atPrime_zero_or_inv hreg_pi p) (LocalizedModule p.primeCompl I))
  obtain ⟨π, hπ⟩ := hInj.out I.subtype Subtype.val_injective LinearMap.id
  obtain ⟨N, hN⟩ := (π 1).2
  have hyN : (π 1).1 N = 0 := hN N le_rfl
  let e : ℕ → K := fun n => if n = N then 1 else 0
  have heI : e ∈ I := ⟨N + 1, fun n hn => if_neg (by omega)⟩
  have h1 : (π e).1 N = 1 := by
    have he_eq : e = I.subtype ⟨e, heI⟩ := rfl
    rw [he_eq, hπ ⟨e, heI⟩]
    simp [e]
  have h2 : (π e).1 N = 0 := by
    have he_smul : e = e • (1 : ℕ → K) := by ext n; simp [e]
    rw [he_smul, map_smul]
    change e N * (π 1).1 N = 0
    rw [hyN, mul_zero]
  exact one_ne_zero (h1.symm.trans h2)
