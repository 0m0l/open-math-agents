import OMAStatements.S_mo_140631

-- Problem: Localisation of injectives
-- Upstream: formal-conjectures statements/mo-140631.lean:0 (declaration OMA.S_mo_140631.main)
-- Credit: @survexman (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-- In the localization of a von Neumann regular ring at a prime, every element is zero or a
unit. -/
lemma mo140631_loc_zero_or_unit {R : Type} [CommRing R] (hR : ∀ a : R, ∃ b : R, a * a * b = a)
    (p : Ideal R) [hp : p.IsPrime] (z : Localization.AtPrime p) : z = 0 ∨ IsUnit z := by
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl z
  by_cases hr : r ∈ p
  · left
    obtain ⟨b, hb⟩ := hR r
    have h1 : (1 - r * b) ∉ p := by
      intro h
      have hrb : r * b ∈ p := p.mul_mem_right b hr
      apply hp.ne_top
      rw [Ideal.eq_top_iff_one]
      have := p.add_mem h hrb
      simpa using this
    show IsLocalization.mk' (Localization.AtPrime p) r s = 0
    rw [IsLocalization.mk'_eq_zero_iff]
    refine ⟨⟨1 - r * b, h1⟩, ?_⟩
    show (1 - r * b) * r = 0
    calc (1 - r * b) * r = r - r * r * b := by ring
      _ = 0 := by rw [hb]; ring
  · right
    have hr' : r ∈ p.primeCompl := hr
    exact IsUnit.of_mul_eq_one _
      (IsLocalization.mk'_mul_mk'_eq_one' (S := Localization.AtPrime p) r s hr')

/-- Over a commutative ring in which every element is zero or a unit, every module satisfies
Baer's criterion. -/
lemma mo140631_baer {S : Type} [CommRing S] (hS : ∀ z : S, z = 0 ∨ IsUnit z)
    (Q : Type) [AddCommGroup Q] [Module S Q] : Module.Baer S Q := by
  intro I g
  by_cases hI : ∃ u ∈ I, IsUnit u
  · obtain ⟨u, hu, hunit⟩ := hI
    have htop : I = ⊤ := Ideal.eq_top_of_isUnit_mem I hu hunit
    have h1 : (1 : S) ∈ I := by rw [htop]; exact Submodule.mem_top
    refine ⟨LinearMap.toSpanSingleton S Q (g ⟨1, h1⟩), ?_⟩
    intro x mem
    rw [LinearMap.toSpanSingleton_apply, ← map_smul]
    congr 1
    ext
    simp
  · refine ⟨0, ?_⟩
    intro x mem
    rcases hS x with rfl | hx
    · simp only [LinearMap.zero_apply]
      have : (⟨0, mem⟩ : I) = 0 := rfl
      rw [this, map_zero]
    · exact absurd ⟨x, mem, hx⟩ hI

lemma mo140631_preserves_all {R : Type} [CommRing R] (hR : ∀ a : R, ∃ b : R, a * a * b = a)
    (M : Type) [AddCommGroup M] [Module R M] (p : Ideal R) [p.IsPrime] :
    Module.Injective (Localization.AtPrime p) (LocalizedModule p.primeCompl M) :=
  (mo140631_baer (mo140631_loc_zero_or_unit hR p) _).injective

/-- The ideal of eventually zero sequences. -/
def mo140631_finI (K : Type) [Field K] : Ideal (ℕ → K) where
  carrier := {f | ∃ N, ∀ n, N ≤ n → f n = 0}
  add_mem' := by
    rintro a b ⟨N1, h1⟩ ⟨N2, h2⟩
    exact ⟨max N1 N2, fun n hn => by
      simp [h1 n (le_of_max_le_left hn), h2 n (le_of_max_le_right hn)]⟩
  zero_mem' := ⟨0, fun n _ => rfl⟩
  smul_mem' := by
    rintro c a ⟨N, h⟩
    exact ⟨N, fun n hn => by simp [h n hn]⟩

theorem OMA.solution : type_of% @OMA.S_mo_140631.main := by
  refine ⟨fun R _ hR M _ _ _ p _ => mo140631_preserves_all hR M p, ?_⟩
  intro K _ hRef
  have hR : ∀ a : ℕ → K, ∃ b : ℕ → K, a * a * b = a := by
    intro a
    refine ⟨fun n => (a n)⁻¹, ?_⟩
    funext n
    by_cases h : a n = 0
    · simp [h]
    · simp [h]
  have inj : Module.Injective (ℕ → K) (mo140631_finI K) :=
    hRef _ (fun p _ => mo140631_preserves_all hR _ p)
  have baer : Module.Baer (ℕ → K) (mo140631_finI K) := Module.Baer.of_injective inj
  obtain ⟨g', hg'⟩ := baer (mo140631_finI K) LinearMap.id
  obtain ⟨N, hN⟩ := (g' 1).2
  let x : ℕ → K := Pi.single N 1
  have hx : x ∈ mo140631_finI K := ⟨N + 1, fun n hn => by
    simp only [x]
    rw [Pi.single_apply, if_neg (by omega)]⟩
  have e1 := hg' x hx
  have e2 : g' x = x • g' 1 := by
    rw [← map_smul]
    simp
  rw [e2] at e1
  have e3 := congrArg (fun y : mo140631_finI K => (y : ℕ → K) N) e1
  simp only [LinearMap.id_apply, Submodule.coe_smul, smul_eq_mul] at e3
  simp [x, hN N le_rfl] at e3
