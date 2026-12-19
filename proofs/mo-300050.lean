import OMAStatements.S_mo_300050

-- Problem: mo-300050 (statement written in this run, statements/mo-300050.lean)
-- Credit: @julianibarz

open scoped BigOperators

namespace OMA.MO300050

private abbrev R := C(ℝ, ℝ)

private noncomputable def cutoff (n : ℕ) : R :=
  ⟨fun t => min 1 (max 0 ((n : ℝ) - |t|)),
    continuous_const.min (continuous_const.max (continuous_const.sub continuous_abs))⟩

private theorem cutoff_zero (n : ℕ) (t : ℝ) (ht : (n : ℝ) ≤ |t|) :
    cutoff n t = 0 := by
  change min 1 (max 0 ((n : ℝ) - |t|)) = 0
  rw [max_eq_left (sub_nonpos.mpr ht), min_eq_right zero_le_one]

private theorem cutoff_one (n : ℕ) (t : ℝ) (ht : 1 + |t| ≤ (n : ℝ)) :
    cutoff n t = 1 := by
  change min 1 (max 0 ((n : ℝ) - |t|)) = 1
  exact min_eq_left (le_trans (by linarith) (le_max_right _ _))

private theorem cutoff_zero_index : cutoff 0 = 0 := by
  ext t
  exact cutoff_zero 0 t (by simp)

private def bounded : Ideal R where
  carrier := {f | ∃ n : ℕ, ∀ t : ℝ, (n : ℝ) ≤ |t| → f t = 0}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨max n m, fun t ht => ?_⟩
    change f t + g t = 0
    rw [hn t (le_trans (by exact_mod_cast le_max_left n m) ht),
      hm t (le_trans (by exact_mod_cast le_max_right n m) ht), add_zero]
  smul_mem' := by
    rintro a f ⟨n, hn⟩
    refine ⟨n, fun t ht => ?_⟩
    change a t * f t = 0
    rw [hn t ht, mul_zero]

private theorem cutoff_mem (n : ℕ) : cutoff n ∈ bounded :=
  ⟨n, cutoff_zero n⟩

private theorem cutoff_fix {f : R} {n : ℕ}
    (hf : ∀ t : ℝ, (n : ℝ) ≤ |t| → f t = 0) {m : ℕ} (hm : n < m) :
    cutoff m * f = f := by
  ext t
  change cutoff m t * f t = f t
  by_cases ht : (n : ℝ) ≤ |t|
  · simp [hf t ht]
  · have hnm : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show n + 1 ≤ m from hm)
    rw [cutoff_one m t (by linarith), one_mul]

private noncomputable def weight (n : ℕ) : R := cutoff (n + 1) - cutoff n

private theorem weight_mul_cutoff (n : ℕ) : weight n * cutoff (n + 2) = weight n := by
  have h₁ := cutoff_fix (cutoff_zero (n + 1)) (m := n + 2) (by omega)
  have h₂ := cutoff_fix (cutoff_zero n) (m := n + 2) (by omega)
  rw [mul_comm, weight, mul_sub, h₁, h₂]

private theorem weight_mul_zero {f : R} {n : ℕ}
    (hf : ∀ t : ℝ, (n : ℝ) ≤ |t| → f t = 0) {i : ℕ} (hi : n + 1 ≤ i) :
    weight i * f = 0 := by
  rw [weight, sub_mul, cutoff_fix hf (show n < i + 1 by omega),
    cutoff_fix hf (show n < i by omega), sub_self]

-- Each compactly supported function meets only finitely many cutoff differences.
private noncomputable def sectionMap : bounded →ₗ[R] (ℕ →₀ R) where
  toFun f := Finsupp.ofSupportFinite (fun i => weight i * (f : R)) (by
    obtain ⟨n, hn⟩ := f.property
    apply ((Finset.range (n + 1)).finite_toSet).subset
    intro i hi
    change weight i * (f : R) ≠ 0 at hi
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra! h
    exact hi (weight_mul_zero hn h))
  map_add' f g := by
    apply Finsupp.ext
    intro i
    change weight i * ((f : R) + (g : R)) = weight i * (f : R) + weight i * (g : R)
    exact mul_add _ _ _
  map_smul' a f := by
    apply Finsupp.ext
    intro i
    change weight i * (a * (f : R)) = a * (weight i * (f : R))
    exact mul_left_comm _ _ _

private theorem bounded_projective : Module.Projective R bounded := by
  let v : ℕ → bounded := fun i => ⟨cutoff (i + 2), cutoff_mem (i + 2)⟩
  apply Module.Projective.of_split sectionMap (Finsupp.linearCombination R v)
  ext f : 1
  change Finsupp.linearCombination R v (sectionMap f) = f
  obtain ⟨n, hn⟩ := f.property
  have hs : sectionMap f ∈ Finsupp.supported R R (↑(Finset.range (n + 1)) : Set ℕ) := by
    intro i hi
    change i ∈ (sectionMap f).support at hi
    rw [Finsupp.mem_support_iff] at hi
    change weight i * (f : R) ≠ 0 at hi
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra! h
    exact hi (weight_mul_zero hn h)
  rw [Finsupp.linearCombination_apply_of_mem_supported R hs]
  apply Subtype.ext
  change bounded.subtype (∑ i ∈ Finset.range (n + 1), (sectionMap f i) • v i) = (f : R)
  rw [map_sum]
  simp only [map_smul]
  change (∑ i ∈ Finset.range (n + 1), (weight i * (f : R)) * cutoff (i + 2)) = (f : R)
  calc
    _ = ∑ i ∈ Finset.range (n + 1), weight i * (f : R) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_right_comm, weight_mul_cutoff]
    _ = (∑ i ∈ Finset.range (n + 1), weight i) * (f : R) := by rw [Finset.sum_mul]
    _ = (f : R) := by
      rw [show (∑ i ∈ Finset.range (n + 1), weight i) = cutoff (n + 1) by
        simp only [weight, Finset.sum_range_sub, cutoff_zero_index, sub_zero]]
      exact cutoff_fix hn (by omega)

private theorem bounded_idempotent_eq_zero {e : R} (he : e ∈ bounded)
    (hid : IsIdempotentElem e) : e = 0 := by
  obtain ⟨n, hn⟩ := he
  have hz : e (n : ℝ) = 0 := hn n (le_abs_self _)
  have hval (t : ℝ) : e t = 0 ∨ e t = 1 :=
    IsIdempotentElem.iff_eq_zero_or_one.mp (show IsIdempotentElem (e t) from
      DFunLike.congr_fun hid.eq t)
  ext t
  change e t = 0
  rcases hval t with h | h
  · exact h
  · have hm : (1 / 2 : ℝ) ∈ Set.uIcc (e (n : ℝ)) (e t) := by
      rw [hz, h, Set.uIcc_of_le zero_le_one]
      norm_num
    obtain ⟨u, _, hu⟩ := intermediate_value_uIcc e.continuous.continuousOn hm
    rcases hval u with h₀ | h₁ <;> linarith

private theorem coeff_mem_bounded {Q : Submodule R bounded}
    (s : Q →ₗ[R] (Q →₀ R)) (x i : Q) : s x i ∈ bounded := by
  obtain ⟨n, hn⟩ := x.val.property
  have hfix : cutoff (n + 1) • x = x := by
    apply Subtype.ext
    apply Subtype.ext
    exact cutoff_fix hn (by omega)
  have hc : (s (cutoff (n + 1) • x)) i = cutoff (n + 1) * s x i := by
    rw [map_smul]
    rfl
  rw [hfix] at hc
  refine ⟨n + 1, fun t ht => ?_⟩
  have hct := DFunLike.congr_fun hc t
  change (s x i) t = cutoff (n + 1) t * (s x i) t at hct
  rwa [cutoff_zero (n + 1) t ht, zero_mul] at hct

private def coefficientIdeal {A V : Type} [Semiring A] [AddCommMonoid V] [Module A V]
    (s : V →ₗ[A] (V →₀ A)) : Ideal A :=
  Ideal.span (Set.range fun p : V × V => s p.1 p.2)

section

variable {A : Type} [CommRing A] {V : Type} [AddCommGroup V] [Module A V]

private theorem coefficientIdeal_generates (s : V →ₗ[A] (V →₀ A))
    (hs : Function.LeftInverse (Finsupp.linearCombination A (id : V → V)) s) :
    (⊤ : Submodule A V) ≤ coefficientIdeal s • ⊤ := by
  intro x _
  have hsum : (s x).sum (fun i a => a • i) = x := hs x
  rw [← hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul
    (show s x i ∈ coefficientIdeal s from Ideal.subset_span ⟨(x, i), rfl⟩)
    Submodule.mem_top

private theorem coefficientIdeal_idempotent (s : V →ₗ[A] (V →₀ A))
    {e : A} (he : e ∈ coefficientIdeal s)
    (hfix : ∀ x : V, e • x = x) : IsIdempotentElem e := by
  change e * e = e
  refine Submodule.span_induction
    (p := fun a _ => e * a = a) ?_ (mul_zero _) ?_ ?_ he
  · rintro _ ⟨⟨x, i⟩, rfl⟩
    have hc : (s (e • x)) i = e * s x i := by
      rw [map_smul]
      rfl
    rw [hfix] at hc
    exact hc.symm
  · intro a b _ _ ha hb
    rw [mul_add, ha, hb]
  · intro c a _ ha
    change e * (c * a) = c * a
    rw [mul_left_comm, ha]

-- An element acting as the identity also fixes every splitting coefficient.
private theorem zero_of_projective (J : Ideal A)
    (hp : Module.Projective A V) (hfg : (⊤ : Submodule A V).FG)
    (hcoeff : ∀ (s : V →ₗ[A] (V →₀ A)) (x i : V), s x i ∈ J)
    (hzero : ∀ e ∈ J, IsIdempotentElem e → e = 0) (q : V) :
    q = 0 := by
  obtain ⟨s, hs⟩ := Module.projective_def.mp hp
  obtain ⟨e, he, hfix⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul
    (coefficientIdeal s) (⊤ : Submodule A V) hfg (coefficientIdeal_generates s hs)
  have hle : coefficientIdeal s ≤ J := by
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨x, i⟩, rfl⟩
    exact hcoeff s x i
  have he0 : e = 0 := hzero e (hle he)
    (coefficientIdeal_idempotent s he (fun x => hfix x Submodule.mem_top))
  simpa only [he0, zero_smul] using (hfix q Submodule.mem_top).symm

end

private theorem finite_projective_eq_zero (Q : Submodule R bounded)
    (hfin : Q.FG) (hproj : Module.Projective R Q) (q : Q) : q = 0 := by
  exact zero_of_projective (A := R) (V := Q) bounded hproj (Q.fg_top.mpr hfin)
    (fun s x i => coeff_mem_bounded (Q := Q) s x i)
    (fun _ => bounded_idempotent_eq_zero) q

end OMA.MO300050

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300050.main) := by
  intro h
  let x : MO300050.bounded := ⟨MO300050.cutoff 1, MO300050.cutoff_mem 1⟩
  let M : Submodule MO300050.R MO300050.bounded := Submodule.span _ {x}
  obtain ⟨Q, hfin, hproj, hMQ⟩ :=
    h MO300050.R MO300050.bounded MO300050.bounded_projective M
      (Submodule.fg_span_singleton x)
  have hx : x ∈ Q := hMQ (Submodule.subset_span (Set.mem_singleton x))
  have hz := MO300050.finite_projective_eq_zero Q hfin hproj ⟨x, hx⟩
  have hz' : MO300050.cutoff 1 = 0 := congrArg (fun y : Q => (y.val : MO300050.R)) hz
  have hzero : MO300050.cutoff 1 0 = 0 := DFunLike.congr_fun hz' 0
  have hone := MO300050.cutoff_one 1 0 (by norm_num)
  rw [hone] at hzero
  exact one_ne_zero hzero
