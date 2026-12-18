import OMAStatements.S_mo_167844
import Mathlib

-- Problem: mo-167844
-- Upstream: https://mathoverflow.net/questions/167844
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux167844

lemma xe {S : Type} [CommSemiring S] (f g : (ℚ × ZMod 2) →+* S) :
    f (1, 0) * g (0, 1) = 0 := by
  have h1 : f (1, 0) = f (2⁻¹, 0) * 2 := by
    rw [← map_ofNat f 2, ← map_mul]
    congr 1
    exact Prod.ext (by norm_num) (by decide)
  have h2 : (2 : S) * g (0, 1) = 0 := by
    rw [← map_ofNat g 2, ← map_mul]
    have : ((2 : ℚ × ZMod 2) * (0, 1)) = 0 := Prod.ext (by norm_num) (by decide)
    rw [this, map_zero]
  rw [h1, mul_assoc, h2, mul_zero]

lemma sum1 {S : Type} [CommSemiring S] (f : (ℚ × ZMod 2) →+* S) :
    f (1, 0) + f (0, 1) = 1 := by
  rw [← map_add, ← map_one f]
  congr 1
  exact Prod.ext (by norm_num) (by decide)

lemma e_eq {S : Type} [CommSemiring S] (f g : (ℚ × ZMod 2) →+* S) :
    f (0, 1) = g (0, 1) := by
  have a1 : f (0, 1) = g (0, 1) * f (0, 1) := by
    calc f (0, 1) = (g (1, 0) + g (0, 1)) * f (0, 1) := by rw [sum1, one_mul]
      _ = g (0, 1) * f (0, 1) := by rw [add_mul, xe g f, zero_add]
  have a2 : g (0, 1) = g (0, 1) * f (0, 1) := by
    calc g (0, 1) = g (0, 1) * (f (1, 0) + f (0, 1)) := by rw [sum1, mul_one]
      _ = g (0, 1) * f (0, 1) := by rw [mul_add, mul_comm (g (0, 1)) (f (1, 0)), xe f g, zero_add]
  rw [a1, ← a2]

lemma x_eq {S : Type} [CommSemiring S] (f g : (ℚ × ZMod 2) →+* S) :
    f (1, 0) = g (1, 0) := by
  have a1 : f (1, 0) = f (1, 0) * g (1, 0) := by
    calc f (1, 0) = f (1, 0) * (g (1, 0) + g (0, 1)) := by rw [sum1, mul_one]
      _ = f (1, 0) * g (1, 0) := by rw [mul_add, xe f g, add_zero]
  have a2 : g (1, 0) = f (1, 0) * g (1, 0) := by
    calc g (1, 0) = (f (1, 0) + f (0, 1)) * g (1, 0) := by rw [sum1, one_mul]
      _ = f (1, 0) * g (1, 0) := by
        rw [add_mul, mul_comm (f (0, 1)) (g (1, 0)), xe g f, add_zero]
  rw [a1, ← a2]

lemma neg_eq {S : Type} [CommSemiring S] (f g : (ℚ × ZMod 2) →+* S) (z : ℚ × ZMod 2)
    (h : f z = g z) : f (-z) = g (-z) := by
  have hf : f (-z) + f z = 0 := by rw [← map_add, neg_add_cancel, map_zero]
  have hg : g z + g (-z) = 0 := by rw [← map_add, add_neg_cancel, map_zero]
  calc f (-z) = f (-z) + (g z + g (-z)) := by rw [hg, add_zero]
    _ = (f (-z) + f z) + g (-z) := by rw [h, add_assoc]
    _ = g (-z) := by rw [hf, zero_add]

lemma int_eq {S : Type} [CommSemiring S] (f g : (ℚ × ZMod 2) →+* S) (n : ℤ) :
    f (n : ℚ × ZMod 2) = g (n : ℚ × ZMod 2) := by
  cases n with
  | ofNat m => simp
  | negSucc m =>
    rw [Int.cast_negSucc]
    apply neg_eq
    rw [map_natCast, map_natCast]

lemma inv_eq {S : Type} [CommSemiring S] (f g : (ℚ × ZMod 2) →+* S) (d : ℕ) (hd : d ≠ 0) :
    f ((d : ℚ)⁻¹, 0) = g ((d : ℚ)⁻¹, 0) := by
  have hq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have e1 : (((d : ℚ)⁻¹, 0) : ℚ × ZMod 2) * (1, 0) = ((d : ℚ)⁻¹, 0) :=
    Prod.ext (by simp) (by simp)
  have e2 : (((d : ℚ)⁻¹, 0) : ℚ × ZMod 2) * (d : ℚ × ZMod 2) = (1, 0) :=
    Prod.ext (by simp [hq]) (by simp)
  calc f ((d : ℚ)⁻¹, 0) = f ((d : ℚ)⁻¹, 0) * f (1, 0) := by rw [← map_mul, e1]
    _ = f ((d : ℚ)⁻¹, 0) * (g ((d : ℚ)⁻¹, 0) * g (d : ℚ × ZMod 2)) := by
        rw [x_eq f g, ← map_mul g, e2]
    _ = (f ((d : ℚ)⁻¹, 0) * f (d : ℚ × ZMod 2)) * g ((d : ℚ)⁻¹, 0) := by
        rw [map_natCast, map_natCast]; ring
    _ = g (1, 0) * g ((d : ℚ)⁻¹, 0) := by rw [← map_mul f, e2, x_eq f g]
    _ = g ((d : ℚ)⁻¹, 0) := by rw [← map_mul, mul_comm, e1]

lemma q_eq {S : Type} [CommSemiring S] (f g : (ℚ × ZMod 2) →+* S) (q : ℚ) :
    f (q, 0) = g (q, 0) := by
  have e : ((q, 0) : ℚ × ZMod 2) = (q.num : ℚ × ZMod 2) * ((q.den : ℚ)⁻¹, 0) := by
    refine Prod.ext ?_ (by simp)
    simp only [Prod.fst_mul, Prod.fst_intCast]
    rw [← div_eq_mul_inv, Rat.num_div_den]
  rw [e, map_mul, map_mul, int_eq f g, inv_eq f g _ q.den_nz]

lemma part1 {S : Type} [CommSemiring S] (f g : (ℚ × ZMod 2) →+* S) : f = g := by
  ext ⟨q, c⟩
  have e : ((q, c) : ℚ × ZMod 2) = (q, 0) + (0, c) := Prod.ext (by simp) (by simp)
  rw [e, map_add, map_add, q_eq f g]
  congr 1
  fin_cases c
  · show f (0, 0) = g (0, 0)
    have : ((0, 0) : ℚ × ZMod 2) = 0 := rfl
    rw [this, map_zero, map_zero]
  · exact e_eq f g

lemma noSurj {R : Type} [CommSemiring R] (M : Submonoid R)
    (f : Localization M →+* (ℚ × ZMod 2))
    (h : ∀ r : R, (f (algebraMap R (Localization M) r)).1 = 0 →
      (f (algebraMap R (Localization M) r)).2 = 0) : ¬ Function.Surjective f := by
  intro hs
  obtain ⟨z, hz⟩ := hs (0, 1)
  obtain ⟨⟨a, m⟩, ham⟩ := IsLocalization.surj M z
  have h1 := congrArg f ham
  rw [map_mul, hz] at h1
  have hu : IsUnit (f (algebraMap R (Localization M) m)) :=
    (IsLocalization.map_units (Localization M) m).map f
  have hu2 : IsUnit (f (algebraMap R (Localization M) m)).2 :=
    hu.map (RingHom.snd ℚ (ZMod 2))
  have ha1 : (f (algebraMap R (Localization M) a)).1 = 0 := by
    have := congrArg Prod.fst h1
    simp at this
    exact this.symm
  have ha2 := h a ha1
  have := congrArg Prod.snd h1
  simp at this
  rw [this] at hu2
  rw [ha2] at hu2
  exact not_isUnit_zero hu2

end OMA.Aux167844

theorem OMA.solution : type_of% @OMA.S_mo_167844.main := by
  refine ⟨fun S _ f g => OMA.Aux167844.part1 f g, fun M f => ?_, fun M f => ?_⟩
  · apply OMA.Aux167844.noSurj
    intro r hr
    rw [eq_natCast, map_natCast] at hr ⊢
    rw [Prod.fst_natCast, Nat.cast_eq_zero] at hr
    subst hr
    simp
  · apply OMA.Aux167844.noSurj
    intro r hr
    rw [eq_intCast, map_intCast] at hr ⊢
    rw [Prod.fst_intCast, Int.cast_eq_zero] at hr
    subst hr
    simp
