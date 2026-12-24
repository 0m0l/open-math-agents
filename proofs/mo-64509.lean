import OMAStatements.S_mo_64509
import Mathlib

-- Problem: mo-64509
-- Upstream: https://mathoverflow.net/questions/64509
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory CategoryTheory.Limits OMA.S_mo_64509
namespace OMA.Aux_mo_64509

lemma angle (x : ClassPair) (h : 0 < x.1) :
    (Z x).arg = Real.pi / 2 + Real.arctan (slope x) := by
  have hi : 0 < (Z x).im := Int.cast_pos.mpr h
  have hn : Z x ≠ 0 := fun e => hi.ne' (by rw [e]; rfl)
  have hp : 0 < (Z x).arg :=
    lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hi.le)
      (fun e => hi.ne' (Complex.arg_eq_zero_iff.mp e.symm).2)
  have hu := Complex.arg_lt_pi_iff.mpr (Or.inr hi.ne')
  have ht : Real.tan ((Z x).arg - Real.pi / 2) = slope x := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub, Real.cos_pi_div_two,
      Real.sin_pi_div_two, Complex.cos_arg hn, Complex.sin_arg]
    simp only [mul_zero, mul_one, zero_sub, zero_add, ← neg_div,
      div_div_div_cancel_right₀ (norm_ne_zero_iff.mpr hn)]
    change -(-(x.2 : ℝ)) / x.1 = _
    rw [neg_neg]
    rfl
  rw [← ht, Real.arctan_tan (by linarith) (by linarith)]
  ring

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
variable (cl : C → ClassPair)
  (hz : ∀ X, IsZero X → cl X = 0)
  (hp : ∀ X, ¬ IsZero X → 0 < (cl X).1 ∨ ((cl X).1 = 0 ∧ 0 < (cl X).2))
  (ha : ∀ {F E : C} (i : F ⟶ E), Mono i → cl E = cl F + cl (cokernel i))
  (E : C) (he : 0 < (cl E).1) (hf : torsionFree cl E)
  (R : ℝ → ℝ → Prop)

include hz hp ha he hf in
lemma tests (strict : ∀ {a b}, a < b → R a b)
    (cmp : ∀ x y : ClassPair, 0 < x.1 → 0 < y.1 →
      (R (slope x) (slope y) ↔ R (Z x).arg (Z y).arg)) :
    slopeTest cl E R ↔ phaseTest cl E R := by
  constructor
  · intro test F i mi ni nf
    have fr := hf F i mi nf
    apply (cmp _ _ fr he).mp
    have nq : ¬ IsZero (cokernel i) := by
      intro z
      have := Preadditive.epi_of_isZero_cokernel i z
      exact ni (isIso_of_mono_of_epi i)
    have r := congrArg Prod.fst (ha i mi)
    have d := congrArg Prod.snd (ha i mi)
    simp only [Prod.fst_add, Prod.snd_add] at r d
    rcases hp _ nq with q | ⟨q, t⟩
    · exact test F i mi ni fr (by omega)
    · apply strict
      unfold OMA.S_mo_64509.slope
      rw [show (cl E).1 = (cl F).1 by omega]
      exact div_lt_div_of_pos_right (by exact_mod_cast (show (cl F).2 < (cl E).2 by omega))
        (Int.cast_pos.mpr fr)
  · intro test F i mi ni fr _
    apply (cmp _ _ fr he).mpr
    apply test F i mi ni
    intro z
    simp [hz F z] at fr

include ha in
lemma epiAdd (iso : ∀ {A B : C}, (A ≅ B) → cl A = cl B)
    {A B : C} (p : A ⟶ B) [Epi p] : cl A = cl (kernel p) + cl B := by
  have e : cokernel (kernel.ι p) ≅ B :=
    IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel (kernel.ι p))
      (Abelian.epiIsCokernelOfKernel _ (limit.isLimit (parallelPair p 0)))
  rw [ha (kernel.ι p) inferInstance, iso e]

include hz hp ha in
lemma bundles (iso : ∀ {A B : C}, (A ≅ B) → cl A = cl B)
    (dec : ∀ Q : C, ∃ (B : C) (q : Q ⟶ B), Epi q ∧ (cl (kernel q)).1 = 0 ∧ torsionFree cl B)
    (down : ∀ {a b c}, a ≤ b → R b c → R a c) :
    bundleTest cl E R ↔ slopeTest cl E R := by
  constructor
  · intro test F i mi _ fr lt
    obtain ⟨B, q, eq, qr, tb⟩ := dec (cokernel i)
    let p := cokernel.π i ≫ q
    have e := ha i mi
    rw [epiAdd cl ha iso q] at e
    have k : cl (kernel p) = cl F + cl (kernel q) := by
      apply add_right_cancel (b := cl B)
      rw [← epiAdd cl ha iso p, add_assoc]
      exact e
    have r : (cl (kernel p)).1 = (cl F).1 := by simp [k, qr]
    have d : 0 ≤ (cl (kernel q)).2 := by
      by_cases z : IsZero (kernel q)
      · simp [hz _ z]
      rcases hp _ z with h | h
      · omega
      exact h.2.le
    apply down _ (test B p inferInstance tb (r.symm ▸ fr) (by omega))
    unfold OMA.S_mo_64509.slope
    rw [r]
    apply div_le_div_of_nonneg_right _ (Int.cast_pos.mpr fr).le
    exact_mod_cast (show (cl F).2 ≤ (cl (kernel p)).2 by simp [k, d])
  · intro test B p _ _ fr lt
    apply test _ (kernel.ι p) inferInstance _ fr lt
    intro hi
    exact lt.ne (congrArg Prod.fst (iso (asIso (kernel.ι p))))

end OMA.Aux_mo_64509
open OMA.Aux_mo_64509

theorem OMA.solution : type_of% @OMA.S_mo_64509.main := by
  intro C cat ab
  have cmp : ∀ x y : ClassPair, 0 < x.1 → 0 < y.1 →
      ((slope x < slope y ↔ (Z x).arg < (Z y).arg) ∧
       (slope x ≤ slope y ↔ (Z x).arg ≤ (Z y).arg)) := by
    intro x y hx hy
    rw [angle x hx, angle y hy, add_lt_add_iff_left, add_le_add_iff_left,
      Real.arctan_lt_arctan_iff, Real.arctan_le_arctan_iff]
    exact ⟨Iff.rfl, Iff.rfl⟩
  refine ⟨?_, ?_, angle, cmp, ?_⟩
  · rintro ⟨L, h⟩
    have e := map_add L (1, 1) (1, 1)
    rw [h _ (by decide), h _ (by decide)] at e
    norm_num [OMA.S_mo_64509.slope] at e
  · intro x
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (Complex.abs_im_le_norm (Z x))
      (by simpa [Z] using Complex.abs_re_le_norm (Z x))
  intro cl
  constructor
  · rintro ⟨X, nx, h⟩ ⟨L, hl⟩
    simpa [h, upper] using hl X nx
  intro hz hp ha
  refine ⟨?_, ?_, ?_⟩
  · intro X nx
    rcases hp X nx with h | ⟨h, d⟩
    · exact Or.inl (Int.cast_pos.mpr h)
    · right
      simp [Z, h, d]
  · intro F E i mi
    rw [ha i mi, map_add]
  intro E he hf
  have t := tests cl hz hp ha E he hf (· < ·) (fun h => h)
    (fun x y a b => (cmp x y a b).1)
  have w := tests cl hz hp ha E he hf (· ≤ ·) (fun h => h.le)
    (fun x y a b => (cmp x y a b).2)
  refine ⟨t, w, ?_⟩
  intro iso dec
  exact ⟨(bundles cl hz hp ha E (· < ·) iso dec (fun h g => lt_of_le_of_lt h g)).trans t,
    (bundles cl hz hp ha E (· ≤ ·) iso dec (fun h g => h.trans g)).trans w⟩
