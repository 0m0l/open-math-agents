import OMAStatements.S_mo_288257
import Mathlib

section
open OMA.S_mo_288257

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {J : V →ₗ[ℝ] V}
  {R S : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}

lemma mo288257_core (hR : IsAlgCurvatureTensor R) (hS : IsAlgCurvatureTensor S)
    (h : ∀ x y, R x y y x = S x y y x) : R = S := by
  obtain ⟨a, b, c, d⟩ := hR
  obtain ⟨p, q, r, s⟩ := hS
  have m : ∀ x y z, R x y y z = S x y y z := fun x y z => by
    have e := h (x + z) y
    simp at e
    linarith [h x y, h z y, c z y y x, a y x z y, b x y z y, r z y y x, p y x z y, q x y z y]
  have n : ∀ x y w z, R x y w z + R x w y z = S x y w z + S x w y z := fun x y w z => by
    have e := m x (y + w) z
    simp at e
    linarith [m x y z, m x w z]
  ext x y z w
  linarith [d x y z w, s x y z w, n z y x w, a y z x w, p y z x w, n x z y w, a z x y w,
    p z x y w]

lemma mo288257_pol (hJ : ∀ x, J (J x) = -x) (hT : IsKahlerCurvatureTensor J R) (x y : V) :
    R (x + y) (J (x + y)) (J (x + y)) (x + y) + R (x - y) (J (x - y)) (J (x - y)) (x - y) =
      2 * R x (J x) (J x) x + 2 * R y (J y) (J y) y + 4 * (R x y y x + 3 * R x (J y) (J y) x) := by
  obtain ⟨⟨p, q, r, s⟩, j⟩ := hT
  have n : ∀ a b c d, R (-a) b c d = -R a b c d := fun a b c d => by
    have e := j (J a) (J b) c d
    simp [hJ, j] at e
    linarith
  have k : ∀ x y z w, R x y (J z) (J w) = R x y z w := fun x y z w => by rw [r, j, r]
  have a := j (J x) y y (J x)
  have b := k x (J y) y (J x)
  have c := k x (J y) (J x) y
  simp [hJ, n] at a b c
  simp only [sub_eq_add_neg, map_add, map_neg, n, LinearMap.add_apply, LinearMap.neg_apply]
  linarith [r y (J y) (J x) x, p (J x) x y (J y), q x (J x) y (J y), p y (J x) (J x) y,
    q (J x) y (J x) y, r y (J x) (J y) x, p (J y) x y (J x),
    q x (J y) x (J y), s x (J y) (J x) y, j y x x y, p y x x y, q x y x y, p (J x) x (J y) y]

theorem OMA.solution : type_of% @OMA.S_mo_288257.main := by
  constructor
  · intro V _ _ R S hR hS h
    refine mo288257_core hR hS fun x y => ?_
    by_cases g : ‖x‖ ^ 2 * ‖y‖ ^ 2 - inner ℝ x y ^ 2 = 0
    · have : ‖inner ℝ x y‖ = ‖x‖ * ‖y‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 (by simp; linarith)
      rcases ((norm_inner_eq_norm_tfae ℝ x y).out 0 2).1 this with h0 | ⟨r, rfl⟩
      · simp [h0]
      simp [show R x x x x = 0 by linarith [hR.1 x x x x], show S x x x x = 0 by linarith [hS.1 x x x x]]
    exact (div_left_inj' g).1 (h x y g)
  · rintro V _ _ J R S ⟨j, -⟩ hR hS h
    have e := mo288257_core hR.1 hS.1 fun x y => by
      have H : ∀ v, R v (J v) (J v) v = S v (J v) (J v) v := fun v => by
        by_cases hv : v = 0
        · simp [hv]
        simpa [holSecCurv, hv] using h v hv
      have p := mo288257_pol j hR x (J y)
      have q := mo288257_pol j hS x (J y)
      have k := H (J y)
      simp only [j, map_neg, LinearMap.neg_apply, neg_neg] at p q k
      linarith [mo288257_pol j hR x y, mo288257_pol j hS x y, H x, H y, H (x + y), H (x - y),
        H (x + J y), H (x - J y)]
    refine ⟨e, by simp [e], fun u v z w => ?_⟩
    obtain ⟨⟨a, b, c, d⟩, k⟩ := hR
    have r : ∀ x y z w, R x y (J z) w = -R x y z (J w) := fun x y z w => by
      rw [c, ← k (J z) w, j, c]; simp
    have l : ∀ x y z w, R (J x) y z w = -R x (J y) z w := fun x y z w => by
      rw [c, r, c]
    and_intros <;> apply Complex.ext <;> simp [chernCurv, l, r, j] <;>
      linarith [d u v z w, d u (J v) z (J w), c z u (J v) (J w), k v w z u, c z u v w,
        a v z u w, a (J v) z u (J w), d u (J v) z w, d u v z (J w), a (J v) z u w,
        a v z u (J w), r z u v w, a u u u u, b u (J u) u u, a u u u (J u)]

end
