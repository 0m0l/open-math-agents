import OMAStatements.S_mo_458416

open OMA.S_mo_458416

namespace OMA.P_mo_458416

theorem complement_of_projective {A : Type*} [CommRing A] (m : Ideal A)
    [Module.Projective A (A ⧸ m)] : ∃ q : Submodule A A, IsCompl m q := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property m.mkQ
    (LinearMap.id : (A ⧸ m) →ₗ[A] (A ⧸ m)) m.mkQ_surjective
  have hs' (x : A ⧸ m) : m.mkQ (s x) = x := DFunLike.congr_fun hs x
  let p : A →ₗ[A] m := (LinearMap.id - s.comp m.mkQ).codRestrict m (by
    intro x
    have hk : (LinearMap.id - s.comp m.mkQ : A →ₗ[A] A) x ∈ LinearMap.ker m.mkQ := by
      rw [LinearMap.mem_ker]
      change m.mkQ (x - s (m.mkQ x)) = 0
      rw [map_sub, hs', sub_self]
    simpa only [m.ker_mkQ] using hk)
  refine ⟨LinearMap.ker p, LinearMap.isCompl_of_proj ?_⟩
  intro x
  apply Subtype.ext
  have hx : m.mkQ (x : A) = 0 := by
    rw [← LinearMap.mem_ker, m.ker_mkQ]
    exact x.property
  simp [p, hx]

theorem complement_of_injective {A : Type*} [CommRing A] [IsNoetherianRing A]
    (m : Ideal A) [m.IsMaximal] (h : Module.Injective A (A ⧸ m)) :
    ∃ q : Submodule A A, IsCompl m q := by
  have hz (f : m →ₗ[A] A ⧸ m) (x : m) : f x = 0 := by
    obtain ⟨g, hg⟩ := h.out m.subtype m.subtype_injective f
    rw [← hg x]
    change g (x : A) = 0
    have hx : (x : A) • (1 : A) = (x : A) := mul_one _
    rw [← hx, map_smul, Algebra.smul_def]
    change Ideal.Quotient.mk m (x : A) * g 1 = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr x.property, zero_mul]
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  have hsub : Subsingleton m.Cotangent := by
    constructor
    intro x y
    suffices hh : ∀ z : m.Cotangent, z = 0 by rw [hh x, hh y]
    intro z
    by_contra hn
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero (A ⧸ m) hn
    obtain ⟨w, rfl⟩ := m.toCotangent_surjective z
    exact hf (hz ((f.restrictScalars A).comp m.toCotangent) w)
  have hi : IsIdempotentElem m := m.cotangent_subsingleton_iff.mp hsub
  obtain ⟨e, he, he'⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul
    m m m.fg_of_isNoetherianRing (by rw [Ideal.smul_eq_mul, hi.eq])
  let p : A →ₗ[A] m := LinearMap.id.smulRight ⟨e, he⟩
  refine ⟨LinearMap.ker p, LinearMap.isCompl_of_proj ?_⟩
  intro x
  apply Subtype.ext
  change (x : A) * e = (x : A)
  rw [mul_comm]
  exact he' x x.property

end OMA.P_mo_458416

open OMA.P_mo_458416

theorem OMA.solution : type_of% @OMA.S_mo_458416.main := by
  classical
  intro A _ _
  constructor
  · intro h
    apply IsSemisimpleModule.of_sSup_simples_eq_top
    by_contra hn
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal
      (sSup {q : Submodule A A | IsSimpleModule A q}) hn
    letI : IsSimpleModule A (A ⧸ m) := isSimpleModule_iff_isCoatom.mpr hm.out
    have hi : IsIndecomposableModule A (A ⧸ m) := by
      refine ⟨IsSimpleModule.nontrivial A _, ?_⟩
      intro p q hp
      rcases eq_bot_or_eq_top p with hp' | hp'
      · exact Or.inl hp'
      · exact Or.inr (by simpa [hp'] using hp.inf_eq_bot)
    obtain ⟨q, hq⟩ : ∃ q : Submodule A A, IsCompl m q := by
      rcases h (A ⧸ m) hi with hp | hj
      · exact complement_of_projective m
      · exact complement_of_injective m hj
    have hsimple : IsSimpleModule A q := IsSimpleModule.congr (m.quotientEquivOfIsCompl q hq).symm
    have hqs : q ≤ sSup {q : Submodule A A | IsSimpleModule A q} :=
      le_sSup (show q ∈ {q : Submodule A A | IsSimpleModule A q} from hsimple)
    have hqm : q ≤ m := hqs.trans hle
    exact hm.ne_top (by simpa [sup_eq_left.mpr hqm] using hq.sup_eq_top)
  · intro h M _ _ _ _
    exact Or.inl (Module.projective_of_isSemisimpleRing A M)
