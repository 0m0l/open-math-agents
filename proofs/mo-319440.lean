import OMAStatements.S_mo_319440
import Mathlib

/-!
Koszul formula. Put K(x,y,z) = d_x g(y,z) + d_y g(x,z) - d_z g(x,y) + g(b(x,y),z) - g(b(x,z),y)
- g(b(y,z),x). Using the hypotheses, K is additive and A-linear in z, so C x y := g⁻¹(K(x,y,·)/2)
is well defined (2 is a unit since A is a ℂ-algebra). The required properties of C reduce to
identities of K. Conversely any C with the torsion and metric properties satisfies
2 g(C x y, z) = K(x,y,z), whence uniqueness.
-/

theorem OMA.solution : type_of% @OMA.S_mo_319440.main := by
  intro A V _ _ _ _ g hg d b hd1 hd2 hd3 hd4 hb1 hb2 hb3
  obtain ⟨i, hi⟩ : ∃ i : A, i * 2 = 1 :=
    ⟨algebraMap ℂ A (1 / 2), by
      rw [show (2 : A) = algebraMap ℂ A 2 from (map_ofNat _ 2).symm, ← map_mul]
      norm_num⟩
  have hbr : ∀ x y z, b x (y + z) = b x y + b x z := by
    intro x y z
    rw [hb2 x (y + z), hb1, neg_add, ← hb2 x y, ← hb2 x z]
  have hbsr : ∀ (f : A) x y, b x (f • y) = f • b x y + d x f • y := by
    intro f x y
    rw [hb2 x (f • y), hb3, hb2 x y, smul_neg]
    abel
  obtain ⟨K, hK⟩ : ∃ K : V → V → V → A, ∀ x y z, K x y z = d x (g y z) + d y (g x z)
      - d z (g x y) + g (b x y) z - g (b x z) y - g (b y z) x := ⟨_, fun _ _ _ => rfl⟩
  have KL1 : ∀ x y z w, K x y (z + w) = K x y z + K x y w := by
    intro x y z w
    simp only [hK, map_add, LinearMap.add_apply, hd1, hd3, hbr]
    ring
  have KL2 : ∀ (f : A) x y z, K x y (f • z) = f * K x y z := by
    intro f x y z
    simp only [hK, map_smul, LinearMap.smul_apply, smul_eq_mul, hd4, hd2, hbsr, map_add,
      LinearMap.add_apply]
    linear_combination d x f * hg y z + d y f * hg x z
  have KA1 : ∀ x x' y z, K (x + x') y z = K x y z + K x' y z := by
    intro x x' y z
    simp only [hK, hd1, hd3, hb1, map_add, LinearMap.add_apply]
    ring
  have KA2 : ∀ (f : A) x y z, K (f • x) y z = f * K x y z := by
    intro f x y z
    simp only [hK, hd2, hd4, hb3, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      smul_eq_mul]
    ring
  have KB1 : ∀ x y y' z, K x (y + y') z = K x y z + K x y' z := by
    intro x y y' z
    simp only [hK, hd1, hd3, hb1, hbr, map_add, LinearMap.add_apply]
    ring
  have KB2 : ∀ (f : A) x y z, K x (f • y) z = f * K x y z + 2 * d x f * g y z := by
    intro f x y z
    simp only [hK, hd2, hd4, hb3, hbsr, map_smul, map_add, map_sub, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.sub_apply, smul_eq_mul]
    linear_combination (-d z f) * hg x y
  have KT : ∀ x y z, K x y z - K y x z = 2 * g (b x y) z := by
    intro x y z
    simp only [hK]
    rw [hg y x, hb2 y x, map_neg, LinearMap.neg_apply]
    ring
  have KM : ∀ x y z, K x y z + K x z y = 2 * d x (g y z) := by
    intro x y z
    simp only [hK]
    rw [hg z y, hb2 z y, map_neg, LinearMap.neg_apply]
    ring
  obtain ⟨C, hC⟩ : ∃ C : V → V → V, ∀ x y z, g (C x y) z = i * K x y z :=
    ⟨fun x y => g.symm
      ({ toFun := fun z => i * K x y z
         map_add' := fun z w => by rw [KL1]; ring
         map_smul' := fun f z => by rw [KL2, RingHom.id_apply, smul_eq_mul]; ring } :
        V →ₗ[A] A),
     fun x y z => by simp only [LinearEquiv.apply_symm_apply, LinearMap.coe_mk, AddHom.coe_mk]⟩
  refine ⟨C, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x y z
    refine g.injective (LinearMap.ext fun w => ?_)
    rw [map_add, LinearMap.add_apply, hC, hC, hC, KA1]
    ring
  · intro f x y
    refine g.injective (LinearMap.ext fun w => ?_)
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hC, hC, KA2]
    ring
  · intro x y z
    refine g.injective (LinearMap.ext fun w => ?_)
    rw [map_add, LinearMap.add_apply, hC, hC, hC, KB1]
    ring
  · intro f x y
    refine g.injective (LinearMap.ext fun w => ?_)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hC, KB2]
    linear_combination (d x f * g y w) * hi
  · intro x y
    refine g.injective (LinearMap.ext fun w => ?_)
    rw [map_sub, LinearMap.sub_apply, hC, hC]
    linear_combination i * KT x y w + g (b x y) w * hi
  · intro x y z
    rw [hC, hg y (C x z), hC]
    linear_combination (-i) * KM x y z - d x (g y z) * hi
  · rintro C' ⟨-, -, -, -, h5, h6⟩
    have tor : ∀ x y z, g (C' x y) z - g (C' y x) z = g (b x y) z := by
      intro x y z
      rw [← h5, map_sub, LinearMap.sub_apply]
    have met : ∀ x y z, d x (g y z) = g (C' x y) z + g (C' x z) y := by
      intro x y z
      rw [h6, hg y (C' x z)]
    funext x y
    refine g.injective (LinearMap.ext fun z => ?_)
    have key : 2 * g (C' x y) z = K x y z := by
      rw [hK]
      linear_combination -(met x y z) - met y x z + met z x y + tor x y z - tor x z y - tor y z x
    rw [hC]
    linear_combination i * key - g (C' x y) z * hi
