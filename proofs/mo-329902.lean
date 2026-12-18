import OMAStatements.S_mo_329902
import Mathlib

/-!
Original proof of `mo-329902` (Hartogs' lemma in codimension one for a Noetherian UFD).
For any nonempty open `U ⊆ Spec R` with `Uᶜ = V(I)` and `I = (a₁, ..., aₙ)`, let `f = gcd(a₁, ..., aₙ)`.
Then `U ⊆ D(f)`. Any section `s ∈ Γ(U, 𝒪)` restricts at the generic point `η = ⟨⊥⟩` to a reduced
fraction `a / b` with `IsRelPrime a b`. Every prime divisor `π ∣ b` must divide `f`, since otherwise
`⟨(π)⟩ ∈ U` and locally expressing `s = r / t` at `⟨(π)⟩` forces `π ∣ a`. Hence `b ∣ f ^ k` for
some `k`, so `s` is the restriction of the constant section `(a * c) / f ^ k ∈ Γ(D(f), 𝒪)`.
Surjectivity from `Γ(D(f), 𝒪) ≅ R_f` immediately implies that `Γ(U, 𝒪)` is Noetherian.
-/

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace OMA.P_mo_329902

private def listGcd {R : Type*} [CommMonoidWithZero R] [GCDMonoid R] : List R → R
  | [] => 0
  | a :: l => GCDMonoid.gcd a (listGcd l)

private lemma listGcd_dvd {R : Type*} [CommMonoidWithZero R] [GCDMonoid R] {l : List R} {x : R}
    (hx : x ∈ l) : listGcd l ∣ x := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact GCDMonoid.gcd_dvd_left _ _
    · exact dvd_trans (GCDMonoid.gcd_dvd_right _ _) (ih hxt)

private lemma dvd_listGcd {R : Type*} [CommMonoidWithZero R] [GCDMonoid R] {l : List R} {d : R}
    (hd : ∀ x ∈ l, d ∣ x) : d ∣ listGcd l := by
  induction l with
  | nil => exact dvd_zero d
  | cons a t ih =>
    exact GCDMonoid.dvd_gcd (hd a (List.mem_cons_self ..))
      (ih fun x hx => hd x (List.mem_cons_of_mem a hx))

private lemma multiset_prod_dvd_pow {R : Type*} [CommMonoid R] {f : R} (m : Multiset R)
    (hm : ∀ p ∈ m, p ∣ f) : m.prod ∣ f ^ m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact mul_dvd_mul (hm p (Multiset.mem_cons_self p s))
      (ih fun q hq => hm q (Multiset.mem_cons_of_mem hq))

private lemma bot_mem_of_nonempty {R : Type*} [CommRing R] [IsDomain R]
    {V : Opens (PrimeSpectrum.Top R)} {x : PrimeSpectrum R} (hx : x ∈ V) :
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈ V := by
  obtain ⟨S, hS⟩ := (PrimeSpectrum.isOpen_iff (V.carrier : Set (PrimeSpectrum R))).mp V.isOpen
  have hxnot : x ∉ PrimeSpectrum.zeroLocus S := by
    intro h
    have hc : x ∈ (V.carrier : Set (PrimeSpectrum R))ᶜ := hS ▸ h
    exact hc hx
  rw [PrimeSpectrum.mem_zeroLocus] at hxnot
  rw [Set.not_subset] at hxnot
  obtain ⟨s, hsS, hsx⟩ := hxnot
  have hs0 : s ≠ 0 := fun h0 => hsx (h0 ▸ x.asIdeal.zero_mem)
  have hbot : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∉ PrimeSpectrum.zeroLocus S := by
    rw [PrimeSpectrum.mem_zeroLocus]
    intro hsub
    exact hs0 (Ideal.mem_bot.mp (hsub hsS))
  have hbot' : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∉ (V.carrier : Set (PrimeSpectrum R))ᶜ :=
    fun hc => hbot (hS ▸ hc)
  exact not_not.mp hbot'

private lemma exists_basicOpen_surjective (R : Type) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [UniqueFactorizationMonoid R] (U : Opens (PrimeSpectrum.Top R)) :
    ∃ (f : R) (h : U ≤ PrimeSpectrum.basicOpen f),
      Function.Surjective ((Spec.structureSheaf R).1.map (homOfLE h).op) := by
  classical
  by_cases hU : (U.carrier : Set (PrimeSpectrum R)).Nonempty
  · obtain ⟨p₀, hp₀⟩ := hU
    obtain ⟨I, hI⟩ :=
      (PrimeSpectrum.isClosed_iff_zeroLocus_ideal (U.carrier : Set (PrimeSpectrum R))ᶜ).mp
        U.isOpen.isClosed_compl
    have mem_U_iff : ∀ x : PrimeSpectrum R, x ∈ U ↔ ¬ (I ≤ x.asIdeal) := by
      intro x
      have h1 : x ∈ (U.carrier : Set (PrimeSpectrum R))ᶜ ↔ I ≤ x.asIdeal := by
        have hxI : x ∈ (U.carrier : Set (PrimeSpectrum R))ᶜ ↔ x ∈ PrimeSpectrum.zeroLocus (I : Set R) :=
          Set.ext_iff.mp hI x
        exact hxI.trans (by rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe])
      exact ⟨fun hx hle => h1.mpr hle hx, fun hnot => not_not.mp fun hc => hnot (h1.mp hc)⟩
    obtain ⟨S, hS⟩ := IsNoetherian.noetherian I
    let _ : GCDMonoid R := UniqueFactorizationMonoid.toGCDMonoid R
    let f : R := listGcd S.toList
    have hle : U ≤ PrimeSpectrum.basicOpen f := by
      intro x hx
      show f ∉ x.asIdeal
      intro hfx
      have hnot : ¬ (I ≤ x.asIdeal) := (mem_U_iff x).mp hx
      apply hnot
      rw [← hS, Ideal.span_le]
      intro a ha
      have haL : a ∈ S.toList := Finset.mem_toList.mpr ha
      obtain ⟨q, rfl⟩ := listGcd_dvd haL
      exact x.asIdeal.mul_mem_right q hfx
    refine ⟨f, hle, fun s => ?_⟩
    let η : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
    have hηU : η ∈ U := bot_mem_of_nonempty hp₀
    obtain ⟨a₁, b₁, hη_eq⟩ : ∃ (a₁ : R) (b₁ : η.asIdeal.primeCompl),
        s.1 ⟨η, hηU⟩ = LocalizedModule.mk a₁ b₁ := by
      induction h : s.1 ⟨η, hηU⟩ using LocalizedModule.induction_on with
      | h a₁ b₁ => exact ⟨a₁, b₁, rfl⟩
    have hb₁_ne : b₁.1 ≠ 0 := fun h0 => b₁.2 (by simpa [η] using h0)
    obtain ⟨a, b, g, hcop, hga, hgb⟩ :=
      UniqueFactorizationMonoid.exists_reduced_factors' a₁ b₁.1 hb₁_ne
    have hg_ne : g ≠ 0 := fun h0 => hb₁_ne (by rw [← hgb, h0, zero_mul])
    have hb_ne : b ≠ 0 := fun h0 => hb₁_ne (by rw [← hgb, h0, mul_zero])
    have local_rel : ∀ x : U, ∃ (r t : R) (ht : t ∉ x.1.asIdeal),
        s.1 x = LocalizedModule.mk r ⟨t, ht⟩ ∧ a * t = r * b := by
      intro x
      obtain ⟨V, hxV, hVU, r, t, hrt⟩ := s.2 x
      have hηV : η ∈ V := bot_mem_of_nonempty hxV
      obtain ⟨htx, hsx⟩ := hrt ⟨x.1, hxV⟩
      obtain ⟨htη, hsη⟩ := hrt ⟨η, hηV⟩
      have heq_η : LocalizedModule.mk a₁ b₁ = LocalizedModule.mk r ⟨t, htη⟩ := by
        rw [← hη_eq]
        exact hsη
      obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp heq_η
      have hu_ne : u.1 ≠ 0 := fun h0 => u.2 (by simpa [η] using h0)
      have hu' : u.1 * (t * a₁) = u.1 * (b₁.1 * r) := by
        simpa [Submonoid.smul_def, smul_eq_mul] using hu
      have h1 : t * a₁ = b₁.1 * r := mul_left_cancel₀ hu_ne hu'
      have h2 : g * (a * t) = g * (r * b) := by
        calc
          g * (a * t) = t * (g * a) := by ring
          _ = t * a₁ := by rw [hga]
          _ = b₁.1 * r := h1
          _ = (g * b) * r := by rw [← hgb]
          _ = g * (r * b) := by ring
      exact ⟨r, t, htx, hsx, mul_left_cancel₀ hg_ne h2⟩
    have hprime_dvd : ∀ π : R, Prime π → π ∣ b → π ∣ f := by
      intro π hπ hπb
      by_contra hnot
      have hex : ∃ x ∈ S.toList, ¬ (π ∣ x) := by
        by_contra hall
        push Not at hall
        exact hnot (dvd_listGcd hall)
      obtain ⟨a₀, ha₀L, hπa₀⟩ := hex
      have ha₀I : a₀ ∈ I := by
        rw [← hS]
        exact Ideal.subset_span (Finset.mem_toList.mp ha₀L)
      let P : PrimeSpectrum R :=
        ⟨Ideal.span {π}, (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ⟩
      have hPU : P ∈ U := by
        rw [mem_U_iff]
        intro hleP
        have : a₀ ∈ Ideal.span ({π} : Set R) := hleP ha₀I
        exact hπa₀ (Ideal.mem_span_singleton.mp this)
      obtain ⟨r, t, htP, -, hat⟩ := local_rel ⟨P, hPU⟩
      have hπt : ¬ (π ∣ t) := fun hdvd => htP (Ideal.mem_span_singleton.mpr hdvd)
      have hπat : π ∣ a * t := by
        rw [hat]
        exact dvd_mul_of_dvd_right hπb r
      rcases hπ.dvd_or_dvd hπat with hπa | hπt'
      · exact hπ.not_isUnit (hcop hπa hπb)
      · exact hπt hπt'
    have hprod_dvd : (UniqueFactorizationMonoid.factors b).prod ∣
        f ^ (UniqueFactorizationMonoid.factors b).card :=
      multiset_prod_dvd_pow _ fun π hπ =>
        hprime_dvd π (UniqueFactorizationMonoid.prime_of_factor π hπ)
          (UniqueFactorizationMonoid.dvd_of_mem_factors hπ)
    have hb_dvd : b ∣ f ^ (UniqueFactorizationMonoid.factors b).card :=
      dvd_trans (UniqueFactorizationMonoid.factors_prod hb_ne).symm.dvd hprod_dvd
    obtain ⟨c, hc⟩ := hb_dvd
    let k : ℕ := (UniqueFactorizationMonoid.factors b).card
    refine ⟨StructureSheaf.const (a * c) (f ^ k) (PrimeSpectrum.basicOpen f)
      (PrimeSpectrum.le_basicOpen_pow f k), ?_⟩
    apply Subtype.ext
    funext x
    obtain ⟨r, t, htx, hsx, hat⟩ := local_rel x
    change LocalizedModule.mk (a * c) ⟨f ^ k, _⟩ = s.1 x
    rw [hsx, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [one_smul, Submonoid.smul_def, smul_eq_mul]
    calc
      t * (a * c) = (a * t) * c := by ring
      _ = (r * b) * c := by rw [hat]
      _ = (b * c) * r := by ring
      _ = f ^ k * r := by rw [← hc]
  · rw [Set.not_nonempty_iff_eq_empty] at hU
    have hle : U ≤ PrimeSpectrum.basicOpen (0 : R) := by
      intro x hx
      have : x ∈ (U.carrier : Set (PrimeSpectrum R)) := hx
      rw [hU] at this
      exact this.elim
    refine ⟨0, hle, fun s => ⟨0, Subtype.ext (funext fun x => ?_)⟩⟩
    have : x.1 ∈ (U.carrier : Set (PrimeSpectrum R)) := x.2
    rw [hU] at this
    exact this.elim

end OMA.P_mo_329902

open OMA.P_mo_329902 in
theorem OMA.solution : type_of% @OMA.S_mo_329902.main := by
  intro R _ _ _ _ U
  obtain ⟨f, h, hsurj⟩ := exists_basicOpen_surjective R U
  let _ : Algebra R ((Spec.structureSheaf R).1.obj (op (PrimeSpectrum.basicOpen f))) :=
    StructureSheaf.openAlgebra R (op (PrimeSpectrum.basicOpen f))
  let _ : IsLocalization.Away f ((Spec.structureSheaf R).1.obj (op (PrimeSpectrum.basicOpen f))) :=
    StructureSheaf.IsLocalization.to_basicOpen R f
  have hN : IsNoetherianRing ((Spec.structureSheaf R).1.obj (op (PrimeSpectrum.basicOpen f))) :=
    IsLocalization.isNoetherianRing (Submonoid.powers f) _ ‹IsNoetherianRing R›
  exact ⟨isNoetherianRing_of_surjective _ _
    ((Spec.structureSheaf R).1.map (homOfLE h).op).hom hsurj, f, h, hsurj⟩
