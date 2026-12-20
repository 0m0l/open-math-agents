import OMAStatements.S_mo_327832
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace OMA.S_mo_327832.Helper

open Module

variable {A : Type*} [CommRing A] [Algebra ℝ A]
  (B : A →ₗ[ℝ] A →ₗ[ℝ] A) (p : A →ₐ[ℝ] ℝ)

private lemma X_apply (a c : A) : X B p a c = p (B a c) := rfl

private lemma X_skew (hskew : ∀ a b, B a b = -B b a) (a b : A) :
    X B p a b = -X B p b a := by
  simp [X_apply, hskew a b]

private lemma part1 (hskew : ∀ a b, B a b = -B b a) (a : A) (v : Dual ℝ A) :
    (∀ b, v b + X B p b a = 0) ↔ v = X B p a := by
  constructor
  · intro hv
    ext b
    have h := hv b
    rw [X_skew B p hskew b a] at h
    linarith
  · rintro rfl b
    rw [X_skew B p hskew b a]
    ring

private lemma part2 (hleib : ∀ a b c, B a (b * c) = b * B a c + c * B a b)
    (a b c : A) : X B p a (b * c) = p b * X B p a c + p c * X B p a b := by
  simp [X_apply, hleib a b c]

private lemma part3 (hskew : ∀ a b, B a b = -B b a) : IsThreeForm (jac B p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c
    simp only [jac]
    congr 1
    abel
  · intro a b c
    simp only [jac]
    rw [← map_neg]
    congr 1
    rw [hskew a c, hskew c b, hskew b a]
    simp only [map_neg]
    abel
  · intro a b c d
    simp only [jac, map_add, LinearMap.add_apply]
    ring
  · intro a b t c
    simp only [jac, map_smul, LinearMap.smul_apply, smul_eq_mul, map_add]
    ring

private lemma part4 (hskew : ∀ a b, B a b = -B b a)
    (hleib : ∀ a b c, B a (b * c) = b * B a c + c * B a b)
    (a b c d : A) :
    jac B p a b (c * d) = p c * jac B p a b d + p d * jac B p a b c := by
  have h1 : B a (B b (c * d)) =
      c * B a (B b d) + B b d * B a c + (d * B a (B b c) + B b c * B a d) := by
    rw [hleib b c d, map_add, hleib a c (B b d), hleib a d (B b c)]
  have h2 : B b (B (c * d) a) =
      c * B b (B d a) - B a d * B b c + (d * B b (B c a) - B a c * B b d) := by
    rw [hskew (c * d) a, map_neg, hleib a c d, map_add, hleib b c (B a d), hleib b d (B a c)]
    rw [hskew d a, hskew c a]
    simp only [map_neg]
    ring
  have h3 : B (c * d) (B a b) = c * B d (B a b) + d * B c (B a b) := by
    rw [hskew (c * d) (B a b), hleib (B a b) c d, hskew d (B a b), hskew c (B a b)]
    ring
  simp only [jac, h1, h2, h3]
  have hsum :
      c * B a (B b d) + B b d * B a c + (d * B a (B b c) + B b c * B a d) +
        (c * B b (B d a) - B a d * B b c + (d * B b (B c a) - B a c * B b d)) +
        (c * B d (B a b) + d * B c (B a b)) =
      c * (B a (B b d) + B b (B d a) + B d (B a b)) +
        d * (B a (B b c) + B b (B c a) + B c (B a b)) := by
    ring
  rw [hsum]
  simp only [map_add, map_mul]

private lemma jac_eq_commutator_add_X (hskew : ∀ a b, B a b = -B b a) (a b c : A) :
    jac B p a b c = commutator B p a b c + X B p c (B a b) := by
  simp only [jac, commutator, X_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.sub_apply, map_add, map_sub]
  have h : B b (B c a) = -B b (B a c) := by
    rw [hskew c a, map_neg]
  rw [h, map_neg]
  ring

private lemma jac_zero_right (a b : A) : jac B p a b 0 = 0 := by
  simp [jac]

private lemma jac_well_defined (hskew : ∀ a b, B a b = -B b a)
    (hker : ∀ a b c, X B p c = 0 → jac B p a b c = 0)
    {a a' b b' c c' : A}
    (ha : X B p a = X B p a') (hb : X B p b = X B p b') (hc : X B p c = X B p c') :
    jac B p a b c = jac B p a' b' c' := by
  have h3 := part3 B p hskew
  have hstep : ∀ x y z z', X B p z = X B p z' → jac B p x y z = jac B p x y z' := by
    intro x y z z' hzz'
    have hsub : X B p (z - z') = 0 := by rw [map_sub, hzz', sub_self]
    have h0 := hker x y (z - z') hsub
    have hadd : jac B p x y z = jac B p x y z' + jac B p x y (z - z') := by
      have hz : z = z' + (z - z') := by abel
      conv_lhs => rw [hz]
      exact h3.2.2.1 x y z' (z - z')
    linarith
  calc jac B p a b c
      = jac B p b c a := h3.1 a b c
    _ = jac B p b c a' := hstep b c a a' ha
    _ = jac B p c a' b := h3.1 b c a'
    _ = jac B p c a' b' := hstep c a' b b' hb
    _ = jac B p a' b' c := h3.1 c a' b'
    _ = jac B p a' b' c' := hstep a' b' c c' hc

private lemma exists_unique_three_form_iff_ker (hskew : ∀ a b, B a b = -B b a) :
    (∃! w : (LinearMap.range (X B p)) → (LinearMap.range (X B p)) →
        (LinearMap.range (X B p)) → ℝ, IsThreeForm w ∧
      ∀ a b c, w ((X B p).rangeRestrict a) ((X B p).rangeRestrict b)
        ((X B p).rangeRestrict c) = jac B p a b c) ↔
    (∀ a b c, X B p c = 0 → commutator B p a b c = 0) := by
  constructor
  · rintro ⟨w, ⟨_, hweq⟩, _⟩ a b c hc
    have hrc : (X B p).rangeRestrict c = (X B p).rangeRestrict 0 := by
      ext x
      simp [hc]
    have hjac : jac B p a b c = 0 := by
      rw [← hweq a b c, hrc, hweq a b 0, jac_zero_right]
    rw [jac_eq_commutator_add_X B p hskew a b c, hc] at hjac
    simpa using hjac
  · intro hcomm
    have hker : ∀ a b c, X B p c = 0 → jac B p a b c = 0 := by
      intro a b c hc
      rw [jac_eq_commutator_add_X B p hskew a b c, hcomm a b c hc, hc]
      simp
    let w : (LinearMap.range (X B p)) → (LinearMap.range (X B p)) →
        (LinearMap.range (X B p)) → ℝ :=
      fun u v z => jac B p u.2.choose v.2.choose z.2.choose
    have hweq : ∀ a b c, w ((X B p).rangeRestrict a) ((X B p).rangeRestrict b)
        ((X B p).rangeRestrict c) = jac B p a b c := by
      intro a b c
      exact jac_well_defined B p hskew hker
        ((X B p).rangeRestrict a).2.choose_spec
        ((X B p).rangeRestrict b).2.choose_spec
        ((X B p).rangeRestrict c).2.choose_spec
    have hwform : IsThreeForm w := by
      have h3 := part3 B p hskew
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro u v z
        exact h3.1 u.2.choose v.2.choose z.2.choose
      · intro u v z
        exact h3.2.1 u.2.choose v.2.choose z.2.choose
      · intro u v z z'
        have hz : X B p (z + z').2.choose = X B p (z.2.choose + z'.2.choose) := by
          rw [(z + z').2.choose_spec, map_add, z.2.choose_spec, z'.2.choose_spec]
          rfl
        calc w u v (z + z')
            = jac B p u.2.choose v.2.choose (z.2.choose + z'.2.choose) :=
              jac_well_defined B p hskew hker rfl rfl hz
          _ = w u v z + w u v z' := h3.2.2.1 _ _ _ _
      · intro u v t z
        have hz : X B p (t • z).2.choose = X B p (t • z.2.choose) := by
          rw [(t • z).2.choose_spec, map_smul, z.2.choose_spec]
          rfl
        calc w u v (t • z)
            = jac B p u.2.choose v.2.choose (t • z.2.choose) :=
              jac_well_defined B p hskew hker rfl rfl hz
          _ = t * w u v z := h3.2.2.2 _ _ _ _
    refine ⟨w, ⟨hwform, hweq⟩, ?_⟩
    intro w' ⟨_, hw'eq⟩
    funext u v z
    have hu : (X B p).rangeRestrict u.2.choose = u := Subtype.ext u.2.choose_spec
    have hv : (X B p).rangeRestrict v.2.choose = v := Subtype.ext v.2.choose_spec
    have hz : (X B p).rangeRestrict z.2.choose = z := Subtype.ext z.2.choose_spec
    rw [← hu, ← hv, ← hz, hw'eq, hweq]

private lemma linear_functional_fin_apply {n : ℕ} (φ : Dual ℝ (Fin n → ℝ)) (v : Fin n → ℝ) :
    φ v = ∑ i : Fin n, v i * φ (Pi.single i 1) := by
  have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_sum, map_smul, smul_eq_mul]

private lemma ker_iff_finite_match (hskew : ∀ a b, B a b = -B b a) :
    (∀ a b c, X B p c = 0 → commutator B p a b c = 0) ↔
    (∀ (a b : A) (n : ℕ) (h : Fin n → A), ∃ f : A,
      ∀ i, X B p f (h i) = commutator B p a b (h i)) := by
  constructor
  · intro hcomm a b n h
    let T : A →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun f i => X B p f (h i)
        map_add' := fun f g => by ext i; simp
        map_smul' := fun t f => by ext i; simp }
    let y : Fin n → ℝ := fun i => commutator B p a b (h i)
    have hy : y ∈ LinearMap.range T := by
      rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
      intro φ hφ
      rw [Submodule.mem_dualAnnihilator] at hφ
      let c : A := ∑ i : Fin n, φ (Pi.single i 1) • h i
      have hc : X B p c = 0 := by
        ext f
        rw [X_skew B p hskew c f]
        have hTf : φ (T f) = 0 := hφ (T f) (LinearMap.mem_range_self T f)
        have hcalc : X B p f c = φ (T f) := by
          rw [linear_functional_fin_apply]
          simp only [c, map_sum, map_smul, smul_eq_mul, T, LinearMap.coe_mk, AddHom.coe_mk]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        simp [hcalc, hTf]
      have hcc := hcomm a b c hc
      rw [linear_functional_fin_apply]
      have hyc : commutator B p a b c = ∑ i : Fin n, y i * φ (Pi.single i 1) := by
        simp only [c, y, map_sum, map_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      linarith
    rcases hy with ⟨f, hf⟩
    exact ⟨f, fun i => congrFun hf i⟩
  · intro hmatch a b c hc
    obtain ⟨f, hf⟩ := hmatch a b 1 (fun _ => c)
    have h0 := hf 0
    rw [X_skew B p hskew f c, hc] at h0
    simpa using h0.symm

end OMA.S_mo_327832.Helper

theorem OMA.solution : type_of% @OMA.S_mo_327832.main := by
  intro A _ _ B p hskew hleib
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.S_mo_327832.Helper.part1 B p hskew
  · exact OMA.S_mo_327832.Helper.part2 B p hleib
  · exact OMA.S_mo_327832.Helper.part3 B p hskew
  · exact OMA.S_mo_327832.Helper.part4 B p hskew hleib
  · exact (OMA.S_mo_327832.Helper.exists_unique_three_form_iff_ker B p hskew).trans
      (OMA.S_mo_327832.Helper.ker_iff_finite_match B p hskew)
