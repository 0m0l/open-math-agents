import OMAStatements.S_mo_345798

namespace OMA.MO345798

open scoped TensorProduct

abbrev F := ℕ → ℝ → ℝ

def A : Subring F where
  carrier := {f | (∀ n, Continuous (f n)) ∧ (∀ n x, f n (x+1) = f n x) ∧ ∃ C, ∀ n x, |f n x| ≤ C}
  mul_mem' := by
    rintro f g ⟨hf1, hf2, C, hC⟩ ⟨hg1, hg2, D, hD⟩
    refine ⟨fun n => (hf1 n).mul (hg1 n), fun n x => by simp [hf2, hg2], C * D, fun n x => ?_⟩
    simp only [Pi.mul_apply, abs_mul]
    exact mul_le_mul (hC n x) (hD n x) (abs_nonneg _) ((abs_nonneg _).trans (hC n x))
  one_mem' := ⟨fun n => continuous_const, fun n x => rfl, 1, fun n x => by simp⟩
  add_mem' := by
    rintro f g ⟨hf1, hf2, C, hC⟩ ⟨hg1, hg2, D, hD⟩
    refine ⟨fun n => (hf1 n).add (hg1 n), fun n x => by simp [hf2, hg2], C + D, fun n x => ?_⟩
    simp only [Pi.add_apply]
    exact (abs_add_le _ _).trans (add_le_add (hC n x) (hD n x))
  zero_mem' := ⟨fun n => continuous_const, fun n x => rfl, 0, fun n x => by simp⟩
  neg_mem' := by
    rintro f ⟨hf1, hf2, C, hC⟩
    exact ⟨fun n => (hf1 n).neg, fun n x => by simp [hf2], C, fun n x => by simpa using hC n x⟩

def Small (f : F) : Prop := ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x, |f n x| ≤ ε

lemma small_add {f g : F} (hf : Small f) (hg : Small g) : Small (f + g) := by
  intro ε hε
  obtain ⟨N1, h1⟩ := hf (ε/2) (by linarith)
  obtain ⟨N2, h2⟩ := hg (ε/2) (by linarith)
  refine ⟨max N1 N2, fun n hn x => ?_⟩
  have a := h1 n (le_of_max_le_left hn) x
  have b := h2 n (le_of_max_le_right hn) x
  simp only [Pi.add_apply]
  linarith [abs_add_le (f n x) (g n x)]

lemma small_mul {f g : F} (C : ℝ) (hC : ∀ n x, |g n x| ≤ C) (hf : Small f) : Small (g * f) := by
  intro ε hε
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  obtain ⟨N, h⟩ := hf (ε/(C+1)) (by positivity)
  refine ⟨N, fun n hn x => ?_⟩
  simp only [Pi.mul_apply, abs_mul]
  calc |g n x| * |f n x| ≤ C * (ε/(C+1)) :=
        mul_le_mul (hC n x) (h n hn x) (abs_nonneg _) hC0
    _ ≤ ε := by rw [mul_div_assoc']; rw [div_le_iff₀ (by linarith)]; nlinarith

lemma small_zero : Small 0 := fun ε hε => ⟨0, fun n _ x => by simp; linarith⟩

def I : Ideal A where
  carrier := {f | Small (f : F)}
  add_mem' := fun hf hg => small_add hf hg
  zero_mem' := small_zero
  smul_mem' := by
    rintro ⟨c, hc1, hc2, C, hC⟩ f hf
    exact small_mul C hC hf

abbrev R := A ⧸ I

instance instAF : Module A F := inferInstance

def NS : Submodule A F where
  carrier := {f | (∀ n, Continuous (f n)) ∧ (∀ n x, f n (x+1) = - f n x) ∧ ∃ C, ∀ n x, |f n x| ≤ C}
  add_mem' := by
    rintro f g ⟨hf1, hf2, C, hC⟩ ⟨hg1, hg2, D, hD⟩
    refine ⟨fun n => (hf1 n).add (hg1 n), fun n x => by simp [hf2, hg2]; ring, C + D, fun n x => ?_⟩
    simp only [Pi.add_apply]
    exact (abs_add_le _ _).trans (add_le_add (hC n x) (hD n x))
  zero_mem' := ⟨fun n => continuous_const, fun n x => by simp, 0, fun n x => by simp⟩
  smul_mem' := by
    rintro c f ⟨hf1, hf2, D, hD⟩
    obtain ⟨hc1, hc2, C, hC⟩ := c.2
    have e : ∀ n x, (c • f) n x = (c : F) n x * f n x := fun n x => rfl
    refine ⟨fun n => ?_, fun n x => ?_, C * D, fun n x => ?_⟩
    · have : (c • f) n = fun x => (c : F) n x * f n x := funext (e n)
      rw [this]; exact (hc1 n).mul (hf1 n)
    · rw [e, e, hc2, hf2]; ring
    · rw [e, abs_mul]
      exact mul_le_mul (hC n x) (hD n x) (abs_nonneg _) ((abs_nonneg _).trans (hC n x))

instance instANS : Module A NS := NS.module

def K : Submodule A NS where
  carrier := {s | Small (s : F)}
  add_mem' := fun hf hg => small_add hf hg
  zero_mem' := small_zero
  smul_mem' := by
    rintro ⟨c, hc1, hc2, C, hC⟩ f hf
    exact small_mul C hC hf

abbrev M := NS ⧸ K

instance instAM : Module A M := Submodule.Quotient.module K

lemma torsion : Module.IsTorsionBySet A M (I : Set A) := by
  rw [Module.isTorsionBySet_quotient_iff]
  rintro ⟨s, hs1, hs2, D, hD⟩ ⟨r, hr⟩ hrI
  have := small_mul D hD hrI
  rw [mul_comm] at this
  exact this

instance instRM : Module R M := torsion.module

instance instSMulRM : SMul R M := instRM.toSMul
instance instDMARM : DistribMulAction R M := instRM.toDistribMulAction
instance instMARM : MulAction R M := instDMARM.toMulAction
instance instSTRM : IsScalarTower R R M := IsScalarTower.left R
instance instCompat : TensorProduct.CompatibleSMul R R M M := inferInstance
instance instSMulANS : SMul A NS := instANS.toSMul


lemma real_key (a b δ : ℝ) (hδ : 0 < δ) :
    |a / max √(a^2+b^2) δ| ≤ 1 ∧
    |a / max √(a^2+b^2) δ * √(a^2+b^2) - a| ≤ δ ∧
    |a / max √(a^2+b^2) δ * a + b / max √(a^2+b^2) δ * b - √(a^2+b^2)| ≤ δ := by
  set d := √(a^2+b^2) with hd
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d^2 = a^2+b^2 := Real.sq_sqrt (by positivity)
  have ha : |a| ≤ d := Real.abs_le_sqrt (by nlinarith)
  have hm : 0 < max d δ := lt_max_of_lt_right hδ
  have hdm : d ≤ max d δ := le_max_left _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hm, div_le_one hm]; linarith
  · rcases le_total δ d with h | h
    · rw [max_eq_left h]
      have : 0 < d := lt_of_lt_of_le hδ h
      rw [div_mul_cancel₀ _ this.ne']; simp; linarith
    · rw [max_eq_right h]
      have e : a / δ * d - a = -(a * ((δ - d) / δ)) := by field_simp; ring
      rw [e, abs_neg, abs_mul, abs_of_nonneg (div_nonneg (by linarith) hδ.le)]
      have : (δ - d) / δ ≤ 1 := by rw [div_le_one hδ]; linarith
      calc |a| * ((δ - d) / δ) ≤ |a| * 1 :=
            mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ ≤ δ := by linarith
  · have e : a / max d δ * a + b / max d δ * b - d = - (d * ((max d δ - d) / max d δ)) := by
      field_simp
      rw [show a^2 + b^2 = d^2 from hd2.symm]
      ring_nf
    rw [e, abs_neg, abs_mul, abs_of_nonneg hd0,
      abs_of_nonneg (div_nonneg (by linarith) hm.le)]
    rcases le_total δ d with h | h
    · rw [max_eq_left h]; simp
      linarith
    · rw [max_eq_right h]
      have : (δ - d) / δ ≤ 1 := by rw [div_le_one hδ]; linarith
      calc d * ((δ - d) / δ) ≤ d * 1 := mul_le_mul_of_nonneg_left this hd0
        _ ≤ δ := by linarith


lemma small_of_le {h : F} (hh : ∀ n t, |h n t| ≤ 1/((n:ℝ)+1)) : Small h := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn t => (hh n t).trans ?_⟩
  have : (N:ℝ) + 1 ≤ (n:ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
  calc 1/((n:ℝ)+1) ≤ 1/((N:ℝ)+1) := one_div_le_one_div_of_le (by positivity) this
    _ ≤ ε := hN.le

noncomputable def dF (f g : F) : F := fun n t => √(f n t ^ 2 + g n t ^ 2)
noncomputable def divF (h f g : F) : F := fun n t => h n t / max (√(f n t ^ 2 + g n t ^ 2)) (1/((n:ℝ)+1))

lemma dF_mem {f g : F} (hf : f ∈ A) (hg : g ∈ A) : dF f g ∈ A := by
  obtain ⟨hf1, hf2, C, hC⟩ := hf
  obtain ⟨hg1, hg2, D, hD⟩ := hg
  refine ⟨fun n => Real.continuous_sqrt.comp (((hf1 n).pow 2).add ((hg1 n).pow 2)),
    fun n x => by simp [dF, hf2, hg2], C + D, fun n x => ?_⟩
  simp only [dF]
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have h1 := hC n x
  have h2 := hD n x
  rw [Real.sqrt_le_iff]
  have a1 := abs_nonneg (f n x)
  have a2 := abs_nonneg (g n x)
  refine ⟨by linarith, ?_⟩
  nlinarith [sq_abs (f n x), sq_abs (g n x)]

lemma divF_mem {h f g : F} (hh : h ∈ A) (hf : f ∈ A) (hg : g ∈ A)
    (hle : ∀ n t, |h n t| ≤ √(f n t ^ 2 + g n t ^ 2)) : divF h f g ∈ A := by
  obtain ⟨hh1, hh2, _, _⟩ := hh
  obtain ⟨hf1, hf2, C, hC⟩ := hf
  obtain ⟨hg1, hg2, D, hD⟩ := hg
  have hpos : ∀ n t, 0 < max (√(f n t ^ 2 + g n t ^ 2)) (1/((n:ℝ)+1)) :=
    fun n t => lt_max_of_lt_right (by positivity)
  refine ⟨fun n => ?_, fun n x => by simp [divF, hf2, hg2, hh2], 1, fun n x => ?_⟩
  · exact (hh1 n).div ((Real.continuous_sqrt.comp (((hf1 n).pow 2).add ((hg1 n).pow 2))).max
      continuous_const) (fun t => (hpos n t).ne')
  · simp only [divF]
    rw [abs_div, abs_of_pos (hpos n x), div_le_one (hpos n x)]
    exact (hle n x).trans (le_max_left _ _)

instance : IsBezout R := by
  rw [IsBezout.iff_span_pair_isPrincipal]
  intro u v
  obtain ⟨⟨f, hf⟩, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨⟨g, hg⟩, rfl⟩ := Ideal.Quotient.mk_surjective v
  have hlf : ∀ n t, |f n t| ≤ √(f n t ^ 2 + g n t ^ 2) := fun n t => Real.abs_le_sqrt (by nlinarith)
  have hlg : ∀ n t, |g n t| ≤ √(f n t ^ 2 + g n t ^ 2) := fun n t => Real.abs_le_sqrt (by nlinarith)
  let d : A := ⟨dF f g, dF_mem hf hg⟩
  let x : A := ⟨divF f f g, divF_mem hf hf hg hlf⟩
  let y : A := ⟨divF g f g, divF_mem hg hf hg hlg⟩
  have kf : x * d - ⟨f, hf⟩ ∈ I := by
    show Small _
    apply small_of_le
    intro n t
    exact (real_key (f n t) (g n t) (1/((n:ℝ)+1)) (by positivity)).2.1
  have kg : y * d - ⟨g, hg⟩ ∈ I := by
    show Small _
    apply small_of_le
    intro n t
    have := (real_key (g n t) (f n t) (1/((n:ℝ)+1)) (by positivity)).2.1
    rw [add_comm (g n t ^ 2)] at this
    exact this
  have kd : x * ⟨f, hf⟩ + y * ⟨g, hg⟩ - d ∈ I := by
    show Small _
    apply small_of_le
    intro n t
    exact (real_key (f n t) (g n t) (1/((n:ℝ)+1)) (by positivity)).2.2
  refine ⟨⟨Ideal.Quotient.mk I d, ?_⟩⟩
  show Ideal.span _ = Ideal.span _
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro z (rfl | rfl)
    · rw [SetLike.mem_coe, Ideal.mem_span_singleton']
      exact ⟨Ideal.Quotient.mk I x, by rw [← map_mul, Ideal.Quotient.eq]; exact kf⟩
    · rw [SetLike.mem_coe, Ideal.mem_span_singleton']
      exact ⟨Ideal.Quotient.mk I y, by rw [← map_mul, Ideal.Quotient.eq]; exact kg⟩
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_pair]
    exact ⟨Ideal.Quotient.mk I x, Ideal.Quotient.mk I y, by
      rw [← map_mul, ← map_mul, ← map_add, Ideal.Quotient.eq]; exact kd⟩


lemma smulR (a : A) (p : NS) :
    ((Ideal.Quotient.mk I a : R) • (Submodule.Quotient.mk p : M) : M) =
      (Submodule.Quotient.mk (a • p : NS) : M) := by
  rw [Module.IsTorsionBySet.mk_smul torsion]
  rfl

lemma NS_bound (p : NS) : ∃ C, ∀ n x, |(p : F) n x| ≤ C := p.2.2.2

def prodA (p q : NS) : A := ⟨(p : F) * q, by
  obtain ⟨hp1, hp2, C, hC⟩ := p.2
  obtain ⟨hq1, hq2, D, hD⟩ := q.2
  refine ⟨fun n => (hp1 n).mul (hq1 n), fun n x => by simp [hp2, hq2], C * D, fun n x => ?_⟩
  simp only [Pi.mul_apply, abs_mul]
  exact mul_le_mul (hC n x) (hD n x) (abs_nonneg _) ((abs_nonneg _).trans (hC n x))⟩

lemma prodA_coe (p q : NS) : ((prodA p q : A) : F) = (p : F) * q := rfl

lemma prodA_wd (p1 p2 q1 q2 : NS) (h1 : p1 - p2 ∈ K) (h2 : q1 - q2 ∈ K) :
    Ideal.Quotient.mk I (prodA p1 q1) = Ideal.Quotient.mk I (prodA p2 q2) := by
  rw [Ideal.Quotient.eq]
  show Small _
  obtain ⟨C, hC⟩ := NS_bound q1
  obtain ⟨D, hD⟩ := NS_bound p2
  have a := small_mul C hC h1
  have b := small_mul D hD h2
  have := small_add a b
  convert this using 1
  funext n x
  simp only [AddSubgroupClass.coe_sub, prodA_coe, Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
  ring

def bf (u v : M) : R :=
  Quotient.liftOn₂' u v (fun p q => Ideal.Quotient.mk I (prodA p q)) (by
    intro p1 q1 p2 q2 h1 h2
    exact prodA_wd p1 p2 q1 q2 ((Submodule.quotientRel_def K).1 h1)
      ((Submodule.quotientRel_def K).1 h2))

lemma bf_mk (p q : NS) : bf (Submodule.Quotient.mk p) (Submodule.Quotient.mk q) =
    Ideal.Quotient.mk I (prodA p q) := rfl


lemma smul_coe (a : A) (p : NS) : ((a • p : NS) : F) = (a : F) * p := rfl

lemma bf_add_left (u1 u2 v : M) : bf (u1 + u2) v = bf u1 v + bf u2 v := by
  induction u1 using Submodule.Quotient.induction_on
  induction u2 using Submodule.Quotient.induction_on
  induction v using Submodule.Quotient.induction_on
  rw [← Submodule.Quotient.mk_add, bf_mk, bf_mk, bf_mk, ← map_add]
  congr 1; apply Subtype.ext; funext n x
  simp only [prodA_coe, Submodule.coe_add, Subring.coe_add, Pi.mul_apply, Pi.add_apply]
  ring

lemma bf_add_right (u v1 v2 : M) : bf u (v1 + v2) = bf u v1 + bf u v2 := by
  induction u using Submodule.Quotient.induction_on
  induction v1 using Submodule.Quotient.induction_on
  induction v2 using Submodule.Quotient.induction_on
  rw [← Submodule.Quotient.mk_add, bf_mk, bf_mk, bf_mk, ← map_add]
  congr 1; apply Subtype.ext; funext n x
  simp only [prodA_coe, Submodule.coe_add, Subring.coe_add, Pi.mul_apply, Pi.add_apply]
  ring

lemma bf_smul_left (c : R) (u v : M) : bf (c • u) v = c • bf u v := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  induction u using Submodule.Quotient.induction_on
  induction v using Submodule.Quotient.induction_on
  rw [smulR, bf_mk, bf_mk, smul_eq_mul, ← map_mul]
  congr 1; apply Subtype.ext; funext n x
  simp only [prodA_coe, smul_coe, Subring.coe_mul, Pi.mul_apply]
  ring

lemma bf_smul_right (c : R) (u v : M) : bf u (c • v) = c • bf u v := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  induction u using Submodule.Quotient.induction_on
  induction v using Submodule.Quotient.induction_on
  rw [smulR, bf_mk, bf_mk, smul_eq_mul, ← map_mul]
  congr 1; apply Subtype.ext; funext n x
  simp only [prodA_coe, smul_coe, Subring.coe_mul, Pi.mul_apply]
  ring

noncomputable def B : M →ₗ[R] M →ₗ[R] R :=
  LinearMap.mk₂ R bf bf_add_left bf_smul_left bf_add_right bf_smul_right

noncomputable def cS : NS := ⟨fun _ t => Real.cos (Real.pi * t), fun _ => by fun_prop,
  fun _ t => by show Real.cos _ = - Real.cos _; rw [mul_add, mul_one, Real.cos_add_pi], 1, fun _ _ => Real.abs_cos_le_one _⟩

noncomputable def sS : NS := ⟨fun _ t => Real.sin (Real.pi * t), fun _ => by fun_prop,
  fun _ t => by show Real.sin _ = - Real.sin _; rw [mul_add, mul_one, Real.sin_add_pi], 1, fun _ _ => Real.abs_sin_le_one _⟩

lemma cS_coe : (cS : F) = fun _ t => Real.cos (Real.pi * t) := rfl
lemma sS_coe : (sS : F) = fun _ t => Real.sin (Real.pi * t) := rfl


noncomputable def w : M ⊗[R] M :=
  (Submodule.Quotient.mk cS : M) ⊗ₜ[R] (Submodule.Quotient.mk cS : M) +
    (Submodule.Quotient.mk sS : M) ⊗ₜ[R] (Submodule.Quotient.mk sS : M)

lemma prod_cs : prodA cS cS + prodA sS sS = 1 := by
  apply Subtype.ext; funext n x
  simp only [prodA_coe, cS_coe, sS_coe, Subring.coe_add, Subring.coe_one, Pi.mul_apply,
    Pi.add_apply, Pi.one_apply]
  rw [← sq, ← sq, Real.cos_sq_add_sin_sq]

lemma B_mk (p q : NS) : B (Submodule.Quotient.mk p) (Submodule.Quotient.mk q) =
    Ideal.Quotient.mk I (prodA p q) := rfl

lemma swap_lemma (a : A) (p r : NS) :
    (Submodule.Quotient.mk (a • p : NS) : M) ⊗ₜ[R] (Submodule.Quotient.mk r : M) =
      (Submodule.Quotient.mk p : M) ⊗ₜ[R] (Submodule.Quotient.mk (a • r : NS) : M) := by
  calc _ = ((Ideal.Quotient.mk I a : R) • (Submodule.Quotient.mk p : M)) ⊗ₜ[R]
        (Submodule.Quotient.mk r : M) := by rw [smulR]
    _ = (Ideal.Quotient.mk I a : R) • ((Submodule.Quotient.mk p : M) ⊗ₜ[R]
        (Submodule.Quotient.mk r : M)) := (TensorProduct.smul_tmul' _ _ _).symm
    _ = (Submodule.Quotient.mk p : M) ⊗ₜ[R] ((Ideal.Quotient.mk I a : R) •
        (Submodule.Quotient.mk r : M)) := (TensorProduct.tmul_smul _ _ _).symm
    _ = _ := by rw [smulR]

lemma key (p q : NS) : (Ideal.Quotient.mk I (prodA p q) : R) • w =
    (Submodule.Quotient.mk p : M) ⊗ₜ[R] (Submodule.Quotient.mk q : M) := by
  unfold w
  rw [smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smulR, smulR]
  have e1 : (prodA p q • cS : NS) = prodA q cS • p := by
    apply Subtype.ext; funext n x
    simp only [smul_coe, prodA_coe, Pi.mul_apply]; ring
  have e2 : (prodA p q • sS : NS) = prodA q sS • p := by
    apply Subtype.ext; funext n x
    simp only [smul_coe, prodA_coe, Pi.mul_apply]; ring
  have e3 : (prodA q cS • cS + prodA q sS • sS : NS) = q := by
    apply Subtype.ext; funext n x
    simp only [smul_coe, prodA_coe, Submodule.coe_add, Pi.mul_apply, Pi.add_apply, cS_coe, sS_coe]
    have := Real.cos_sq_add_sin_sq (Real.pi * x)
    linear_combination (q : F) n x * this
  rw [e1, e2, swap_lemma, swap_lemma, ← TensorProduct.tmul_add, ← Submodule.Quotient.mk_add, e3]

noncomputable def E : M ⊗[R] M ≃ₗ[R] R :=
  LinearEquiv.ofLinearMap (TensorProduct.lift B) (LinearMap.toSpanSingleton R _ w)
    (by
      apply LinearMap.ext_ring
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.toSpanSingleton_apply_one,
        LinearMap.id_coe, id_eq]
      unfold w
      rw [map_add, TensorProduct.lift.tmul, TensorProduct.lift.tmul, B_mk, B_mk, ← map_add,
        prod_cs, map_one])
    (by
      apply TensorProduct.ext'
      intro u v
      induction u using Submodule.Quotient.induction_on with | _ p => ?_
      induction v using Submodule.Quotient.induction_on with | _ q => ?_
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
        TensorProduct.lift.tmul]
      rw [B_mk, LinearMap.toSpanSingleton_apply, key])

lemma ivt (g : ℝ → ℝ) (hg : Continuous g) (h : g 1 = - g 0) : ∃ x, g x = 0 := by
  rcases le_total (g 0) 0 with h0 | h0
  · obtain ⟨x, _, hx⟩ := intermediate_value_Icc zero_le_one hg.continuousOn
      (show (0:ℝ) ∈ Set.Icc (g 0) (g 1) from ⟨h0, by linarith⟩)
    exact ⟨x, hx⟩
  · obtain ⟨x, _, hx⟩ := intermediate_value_Icc' zero_le_one hg.continuousOn
      (show (0:ℝ) ∈ Set.Icc (g 1) (g 0) from ⟨by linarith, h0⟩)
    exact ⟨x, hx⟩

lemma not_free : ¬ Nonempty (M ≃ₗ[R] R) := by
  rintro ⟨φ⟩
  have gen : ∀ m : M, m = φ m • φ.symm 1 := fun m => by
    rw [← map_smul φ.symm, smul_eq_mul, mul_one, φ.symm_apply_apply]
  obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective K (φ.symm 1)
  obtain ⟨a1, ha1⟩ := Ideal.Quotient.mk_surjective (φ (Submodule.Quotient.mk cS))
  obtain ⟨a2, ha2⟩ := Ideal.Quotient.mk_surjective (φ (Submodule.Quotient.mk sS))
  have e1 := gen (Submodule.Quotient.mk cS)
  have e2 := gen (Submodule.Quotient.mk sS)
  rw [← ha1, ← hs, smulR, Submodule.Quotient.eq] at e1
  rw [← ha2, ← hs, smulR, Submodule.Quotient.eq] at e2
  obtain ⟨N1, h1⟩ := e1 (1/4) (by norm_num)
  obtain ⟨N2, h2⟩ := e2 (1/4) (by norm_num)
  obtain ⟨hs1, hs2, _⟩ := s.2
  obtain ⟨x0, hx0⟩ := ivt _ (hs1 (max N1 N2)) (by simpa using hs2 (max N1 N2) 0)
  have k1 := h1 (max N1 N2) (le_max_left _ _) x0
  have k2 := h2 (max N1 N2) (le_max_right _ _) x0
  simp only [Submodule.coe_sub, smul_coe, Pi.sub_apply, Pi.mul_apply, cS_coe, sS_coe, hx0,
    mul_zero, sub_zero] at k1 k2
  have := Real.cos_sq_add_sin_sq (Real.pi * x0)
  rw [abs_le] at k1 k2
  nlinarith [k1.1, k1.2, k2.1, k2.2]

end OMA.MO345798

theorem OMA.solution : type_of% @OMA.S_mo_345798.main := by
  exact ⟨OMA.MO345798.R, inferInstance, inferInstance, OMA.MO345798.M, inferInstance,
    inferInstance, OMA.MO345798.M, inferInstance, inferInstance, ⟨OMA.MO345798.E⟩,
    OMA.MO345798.not_free⟩
