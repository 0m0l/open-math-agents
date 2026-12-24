import OMAStatements.S_mo_146931
import Mathlib.Tactic.Ring

namespace OMA.DividedDifference

open MvPolynomial

variable {n : ℕ}

private abbrev P (n : ℕ) := MvPolynomial (Fin n) ℚ

private noncomputable def a (i j : Fin n) : P n := X i - X j

private noncomputable def s (i j : Fin n) : P n →ₐ[ℚ] P n := rename (Equiv.swap i j)

private theorem a_ne {i j : Fin n} (h : i ≠ j) : a i j ≠ 0 :=
  sub_ne_zero.mpr (fun e => h (X_injective e))

private theorem s_sq (i j : Fin n) (f : P n) : s i j (s i j f) = f := by
  have hh : (Equiv.swap i j : Fin n → Fin n) ∘ Equiv.swap i j = id := by
    funext x
    exact congrArg (fun e : Fin n ≃ Fin n => e x) (Equiv.swap_swap i j)
  rw [s, rename_rename, hh, rename_id_apply]

private theorem s_a (i j : Fin n) : s i j (a i j) = -a i j := by
  simp [s, a, neg_sub]

private theorem dvd_diff (i j : Fin n) (f : P n) :
    a i j ∣ f - s i j f := by
  classical
  have hx (k : Fin n) : a i j ∣ X k - s i j (X k) := by
    by_cases hi : k = i
    · subst k
      simp [s, a]
    by_cases hj : k = j
    · subst k
      refine ⟨-1, ?_⟩
      simp [s, a, neg_sub]
    · simp [s, Equiv.swap_apply_of_ne_of_ne hi hj]
  induction f using MvPolynomial.induction_on with
  | C r => simp [s]
  | add p q hp hq =>
    rw [map_add, show p + q - (s i j p + s i j q) =
      (p - s i j p) + (q - s i j q) by ring]
    exact dvd_add hp hq
  | mul_X p k hp =>
    rw [map_mul, show p * X k - s i j p * s i j (X k) =
      (p - s i j p) * X k + s i j p * (X k - s i j (X k)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (hx k) _)

private noncomputable def d (i j : Fin n) (f : P n) : P n :=
  Classical.choose (dvd_diff i j f)

private theorem spec (i j : Fin n) (f : P n) :
    a i j * d i j f = f - s i j f :=
  (Classical.choose_spec (dvd_diff i j f)).symm

private theorem fixed {i j : Fin n} (h : i ≠ j) (f : P n) :
    s i j (d i j f) = d i j f := by
  have e := congrArg (s i j) (spec i j f)
  rw [map_mul, map_sub, s_sq, s_a] at e
  apply mul_left_cancel₀ (a_ne h)
  calc
    a i j * s i j (d i j f) = -((-a i j) * s i j (d i j f)) := by ring
    _ = f - s i j f := by rw [e]; ring
    _ = _ := (spec i j f).symm

private theorem square_zero {i j : Fin n} (h : i ≠ j) (f : P n) :
    d i j (d i j f) = 0 := by
  apply mul_left_cancel₀ (a_ne h)
  rw [spec, fixed h, sub_self, mul_zero]

private theorem product {i j : Fin n} (h : i ≠ j) (f g : P n) :
    d i j (f * g) = d i j f * g + s i j f * d i j g := by
  apply mul_left_cancel₀ (a_ne h)
  calc
    a i j * d i j (f * g) = f * g - s i j f * s i j g := by rw [spec, map_mul]
    _ = (a i j * d i j f) * g + s i j f * (a i j * d i j g) := by
      rw [spec, spec]
      ring
    _ = _ := by ring

private theorem numerator {R : Type*} [CommRing R] (a b c : R)
    (S T : R →+* R) (D E : R → R)
    (hD : ∀ x, a * D x = x - S x)
    (hE : ∀ x, b * E x = x - T x)
    (hfix : ∀ x, S (D x) = D x)
    (hc : c = a + b) (hSb : S b = c) (hTa : T a = c) (hSc : S c = b)
    (f : R) :
    a * b * c * D (E (D f)) =
      f - S f - T f + T (S f) + S (T f) - S (T (S f)) := by
  have hv := congrArg S (hE (D f))
  rw [map_mul, map_sub, hSb, hfix] at hv
  have hu := congrArg T (hD f)
  rw [map_mul, map_sub, hTa] at hu
  have hsu := congrArg S hu
  rw [map_mul, map_sub, hSc] at hsu
  calc
    a * b * c * D (E (D f)) = b * c * (a * D (E (D f))) := by ring
    _ = c * (b * E (D f)) - b * (c * S (E (D f))) := by rw [hD]; ring
    _ = a * D f - c * T (D f) + b * S (T (D f)) := by
      rw [hE, hv, hc]
      ring
    _ = _ := by rw [hD, hu, hsu]; ring

private theorem braid_rename {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (f : P n) :
    s i j (s j k (s i j f)) = s j k (s i j (s j k f)) := by
  have h : (Equiv.swap i j : Fin n → Fin n) ∘ (Equiv.swap j k ∘ Equiv.swap i j) =
      (Equiv.swap j k : Fin n → Fin n) ∘ (Equiv.swap i j ∘ Equiv.swap j k) := by
    funext x
    by_cases hi : x = i
    · subst x
      simp [Equiv.swap_apply_def, hij, hik, hjk.symm, hik.symm]
    by_cases hj : x = j
    · subst x
      simp [Equiv.swap_apply_def, hij, hik, hjk.symm, hik.symm]
    by_cases hk : x = k
    · subst x
      simp [Equiv.swap_apply_def, hij, hik, hjk.symm, hik.symm]
    · simp [Equiv.swap_apply_def, hi, hj, hk]
  simp only [s, rename_rename, h]

private theorem braid {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (f : P n) :
    d i j (d j k (d i j f)) = d j k (d i j (d j k f)) := by
  have hc : a i k = a i j + a j k := by unfold a; ring
  have hSb : s i j (a j k) = a i k := by
    simp [a, s, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
  have hTa : s j k (a i j) = a i k := by
    simp [a, s, Equiv.swap_apply_of_ne_of_ne hij hik]
  have hSc : s i j (a i k) = a j k := by
    simp [a, s, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
  have hTc : s j k (a i k) = a i j := by
    simp [a, s, Equiv.swap_apply_of_ne_of_ne hij hik]
  have hl := numerator (a i j) (a j k) (a i k) (s i j).toRingHom (s j k).toRingHom
    (d i j) (d j k) (spec i j) (spec j k) (fixed hij) hc hSb hTa hSc f
  have hr := numerator (a j k) (a i j) (a i k) (s j k).toRingHom (s i j).toRingHom
    (d j k) (d i j) (spec j k) (spec i j) (fixed hjk)
    (hc.trans (add_comm _ _)) hTa hSb hTc f
  change _ = f - s i j f - s j k f + s j k (s i j f) + s i j (s j k f) -
    s i j (s j k (s i j f)) at hl
  change _ = f - s j k f - s i j f + s i j (s j k f) + s j k (s i j f) -
    s j k (s i j (s j k f)) at hr
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (a_ne hij) (a_ne hjk)) (a_ne hik))
  rw [hl, mul_comm (a i j) (a j k), hr, braid_rename hij hjk hik]
  ring

end OMA.DividedDifference

open OMA.DividedDifference in
theorem OMA.solution : type_of% @OMA.S_mo_146931.main := by
  intro n
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · intro i j _ f
    exact spec i j f
  · intro i j h f
    exact square_zero h f
  · intro i j h f g
    exact product h f g
  · intro i j k hij hjk hik f
    exact braid hij hjk hik f
