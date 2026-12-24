import OMAStatements.S_mo_466660
import Mathlib

section
open CategoryTheory OMA.S_mo_466660 LaurentPolynomial Polynomial

private lemma kronecker_hom_ext {k : Type u} [Field k] {X Y : KroneckerRep k}
    {f g : X ⟶ Y} (h0 : ∀ x, f.f0 x = g.f0 x) (h1 : ∀ x, f.f1 x = g.f1 x) : f = g := by
  rcases f; rcases g; congr <;> apply LinearMap.ext <;> assumption

private lemma coh_hom_ext {k : Type u} [Field k] {F G : CohP1 k}
    {f g : F ⟶ G} (h0 : f.f0 = g.f0) (h1 : f.f1 = g.f1) (h01 : f.f01 = g.f01) : f = g := by
  rcases f; rcases g; congr

private lemma kronecker_mono_inj {k : Type u} [Field k] {X Y : KroneckerRep k}
    (f : X ⟶ Y) [Mono f] : Function.Injective f.f0 ∧ Function.Injective f.f1 := by
  have ha : ∀ x, f.f1 (X.a x) = Y.a (f.f0 x) := LinearMap.congr_fun f.comm_a
  have hb : ∀ x, f.f1 (X.b x) = Y.b (f.f0 x) := LinearMap.congr_fun f.comm_b
  let K : KroneckerRep k := ⟨LinearMap.ker f.f0, LinearMap.ker f.f1, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    X.a.restrict fun x h => by simp_all, X.b.restrict fun x h => by simp_all⟩
  have : (⟨(LinearMap.ker f.f0).subtype, (LinearMap.ker f.f1).subtype, rfl, rfl⟩ : K ⟶ X) =
      ⟨0, 0, by simp, by simp⟩ :=
    (cancel_mono f).1 (kronecker_hom_ext (fun x => show f.f0 x.1 = f.f0 0 by simp)
      fun x => show f.f1 x.1 = f.f1 0 by simp)
  exact ⟨(injective_iff_map_eq_zero _).2 fun x hx => congrArg (·.f0 ⟨x, hx⟩) this,
    (injective_iff_map_eq_zero _).2 fun x hx => congrArg (·.f1 ⟨x, hx⟩) this⟩

private lemma kronecker_isIso_of_bijective {k : Type u} [Field k] {X Y : KroneckerRep k}
    (f : X ⟶ Y) (h0 : Function.Bijective f.f0) (h1 : Function.Bijective f.f1) : IsIso f := by
  have ha : ∀ x, f.f1 (X.a x) = Y.a (f.f0 x) := LinearMap.congr_fun f.comm_a
  have hb : ∀ x, f.f1 (X.b x) = Y.b (f.f0 x) := LinearMap.congr_fun f.comm_b
  let e0 := LinearEquiv.ofBijective _ h0
  let e1 := LinearEquiv.ofBijective _ h1
  exact ⟨⟨e0.symm, e1.symm, LinearMap.ext fun y => e1.injective (by simp [e0, e1, ha]),
    LinearMap.ext fun y => e1.injective (by simp [e0, e1, hb])⟩,
    kronecker_hom_ext e0.symm_apply_apply e1.symm_apply_apply,
    kronecker_hom_ext e0.apply_symm_apply e1.apply_symm_apply⟩

private lemma kronecker_no_chain {k : Type u} [Field k] :
    ¬ ∃ (X : ℕ → KroneckerRep k) (f : ∀ n, X (n + 1) ⟶ X n),
      ∀ n, Mono (f n) ∧ ¬ IsIso (f n) := by
  rintro ⟨X, f, hf⟩
  obtain ⟨n, hn⟩ := WellFounded.not_rel_apply_succ (r := (· < ·))
    fun n => Module.finrank k (X n).V0 + Module.finrank k (X n).V1
  have := (hf n).1
  obtain ⟨h0, h1⟩ := kronecker_mono_inj (f n)
  have := LinearMap.finrank_le_finrank_of_injective h0
  have := LinearMap.finrank_le_finrank_of_injective h1
  exact (hf n).2 (kronecker_isIso_of_bijective _
    ⟨h0, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).1 h0⟩
    ⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).1 h1⟩)

private lemma c0 {k : Type u} [Field k] : chart0 k = toLaurentAlg :=
  algHom_ext (by simp [chart0])

private lemma c1 {k : Type u} [Field k] : chart1 k = invert.toAlgHom.comp toLaurentAlg :=
  algHom_ext (by simp [chart1])

private lemma clear_pos {k : Type u} [Field k] (n : ℕ) (z : k[T;T⁻¹]) :
    ∃ (p : k[X]) (N : ℕ), T N * z = T n * chart0 k p :=
  let ⟨N, p, h⟩ := z.exists_T_pow; ⟨p, N + n, by simp [c0, h]⟩

private lemma clear_neg {k : Type u} [Field k] (z : k[T;T⁻¹]) :
    ∃ (q : k[X]) (N : ℕ), T (-N) * z = chart1 k q :=
  let ⟨N, q, h⟩ := (invert z).exists_T_pow; ⟨q, N, by simp [c1, h, involutive_invert z]⟩

private lemma ker0 {k : Type u} [Field k] (p : k[X]) : chart0 k p = 0 ↔ ∃ m : ℕ, X ^ m * p = 0 := by
  simp [c0]

private lemma ker1 {k : Type u} [Field k] (p : k[X]) : chart1 k p = 0 ↔ ∃ m : ℕ, X ^ m * p = 0 := by
  simp [c1]

private noncomputable abbrev lineBundle (k : Type u) [Field k] (n : ℕ) : CohP1 k :=
  ⟨k[X], k[X], k[T;T⁻¹], inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, (AddMonoidHom.mulLeft (T n)).comp (chart0 k),
    chart1 k, fun p m => (congrArg (T n * ·) (map_mul (chart0 k) p m)).trans (mul_left_comm _ _ _),
    map_mul (chart1 k), clear_pos n, clear_neg,
    fun p => (isUnit_T _).mul_right_eq_zero.trans (ker0 p), ker1⟩

theorem OMA.solution : type_of% @OMA.S_mo_466660.main := by
  intro k _
  let ι : ∀ n : ℕ, lineBundle k (n + 1) ⟶ lineBundle k n := fun n =>
    ⟨LinearMap.mulLeft _ X, LinearMap.id, LinearMap.id, fun p => by simp [lineBundle, c0, add_comm],
      fun _ => rfl⟩
  have h : ∀ n, Mono (ι n) ∧ ¬IsIso (ι n) := fun n =>
    ⟨⟨fun g h e => coh_hom_ext
      (LinearMap.ext fun z => mul_left_cancel₀ X_ne_zero (congrArg (·.f0 z) e))
      (LinearMap.ext fun z => congrArg (·.f1 z) e) (LinearMap.ext fun z => congrArg (·.f01 z) e)⟩,
      fun _ => not_isUnit_X (.of_mul_eq_one _ (congrArg (·.f0 (1 : k[X])) (IsIso.inv_hom_id (ι n))))⟩
  refine ⟨kronecker_no_chain, ⟨⟨PUnit, k, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, 0, 0⟩, fun h => zero_ne_one (h.2.elim (0 : k) 1),
    fun Y g _ => ?_, fun X p _ => ?_⟩, ⟨_, ι, h⟩, ⟨fun e => kronecker_no_chain
    ⟨fun n => e.functor.obj (lineBundle k n), fun n => e.functor.map (ι n), fun n =>
      ⟨have := (h n).1; inferInstance, fun _ => (h n).2 (isIso_of_fully_faithful e.functor _)⟩⟩⟩⟩
  · obtain ⟨h0, h1⟩ := kronecker_mono_inj g
    by_cases h : g.f1 = 0
    · exact .inl ⟨Subsingleton.elim _ _, h⟩
    exact .inr (kronecker_isIso_of_bijective g ⟨h0, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
      ⟨h1, LinearMap.surjective_of_ne_zero h⟩)
  · obtain ⟨x, hx⟩ := LinearMap.surjective_of_ne_zero (f := p.f1) (fun h => one_ne_zero
      (congrArg (·.f1 (1 : k)) ((cancel_epi p).1 (kronecker_hom_ext (f := p ≫ 𝟙 _)
        (g := p ≫ ⟨0, 0, by simp, by simp⟩) (fun _ => Subsingleton.elim _ _)
        (LinearMap.congr_fun h))))) 1
    exact ⟨⟨0, LinearMap.toSpanSingleton k _ x, by simp, by simp⟩, kronecker_hom_ext
      (fun _ => Subsingleton.elim _ _) fun c => show p.f1 (c • x) = c by simp [hx]⟩

end
