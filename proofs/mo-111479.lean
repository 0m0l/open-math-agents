import OMAStatements.S_mo_111479
import Mathlib

/-!
For y²=x⁶+x³+2 the fourth transvectant is (101/25)X²Z². Its two
double zeros force a projective symmetry to preserve the unordered pair
{0,∞}. We check the covariant identity directly on the coefficients, so
no classification of genus-two automorphism groups is needed.
-/
open OMA.S_mo_111479 Polynomial
namespace OMA.IgusaExample

private def witness : List ℚ := [2,0,0,1,0,0,1]

private theorem literal_form (x z : ℚ) : binarySextic witness x z =
    x^6+x^3*z^3+2*z^6 := by
  simp [witness,binarySextic,List.getD]

private theorem invariant_values : clebsch witness =
    (79/20,10201/3750,-1030301/562500,-104060401/703125000) := by
  let i : List ℚ := [0,0,101/25,0,0]
  let delta : List ℚ := [0,0,-10201/3750,0,0]
  let y₁ : List ℚ := [0,101/250,0]
  let y₂ : List ℚ := [0,-10201/18750,0]
  let y₃ : List ℚ := [0,1030301/1406250,0]
  have hi : trans 6 6 4 witness witness=i := by decide +kernel
  have hd : trans 4 4 2 i i=delta := by decide +kernel
  have h₁ : trans 6 4 4 witness i=y₁ := by decide +kernel
  have h₂ : trans 4 2 2 i y₁=y₂ := by decide +kernel
  have h₃ : trans 4 2 2 i y₂=y₃ := by decide +kernel
  unfold clebsch
  simp only [hi,hd,h₁,h₂,h₃]
  decide +kernel

private theorem on_surface : onHumbertFour witness := by
  unfold onHumbertFour
  rw [invariant_values]
  norm_num [igusaOfClebsch,humbertFour]

private theorem not_rational_cube (r : ℚ) (h : r^3=2) : False := by
  let f : ℤ[X] := X^3-2
  obtain ⟨z,hz,_⟩ := exists_integer_of_is_root_of_monic (p:=f)
    (by unfold f; monicity!) (show aeval r f=0 by simpa [f,aeval_def,eval₂_ofNat,eval₂_X,eval₂_pow,eval₂_sub] using sub_eq_zero.mpr h)
  subst r
  change (z:ℚ)^3=2 at h
  have hi : z^3=2 := by exact_mod_cast h
  have h7 : (z:ZMod 7)^3=2 := by exact_mod_cast congrArg (fun v : ℤ => (v:ZMod 7)) hi
  exact (show ∀ s : ZMod 7, s^3 ≠ 2 by decide) _ h7

private def q0 (a b c d : ℚ) : ℚ :=
  a^6 + 2*c^6 + a^3*c^3

private def q1 (a b c d : ℚ) : ℚ :=
  6*a^5*b + 12*c^5*d + 3*a^3*c^2*d + 3*a^2*b*c^3

private def q2 (a b c d : ℚ) : ℚ :=
  15*a^4*b^2 + 30*c^4*d^2 + 3*a^3*c*d^2 + 9*a^2*b*c^2*d + 3*a*b^2*c^3

private def q3 (a b c d : ℚ) : ℚ :=
  20*a^3*b^3 + 40*c^3*d^3 + a^3*d^3 + 9*a^2*b*c*d^2 + 9*a*b^2*c^2*d + b^3*c^3

/-- Recover all seven coefficients from the values at the integers from −3 to 3. -/
private theorem compare_coefficients (A B C D E F G : ℚ)
    (h : ∀ x : ℚ, A*x^6+B*x^5+C*x^4+D*x^3+E*x^2+F*x+G=0) :
    A=0 ∧ B=0 ∧ C=0 ∧ D=0 ∧ E=0 ∧ F=0 ∧ G=0 := by

  have h0 := h (-3)

  have h1 := h (-2)

  have h2 := h (-1)

  have h3 := h (0)

  have h4 := h (1)

  have h5 := h (2)

  have h6 := h (3)

  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩

  · linear_combination (1/720) * h0 - (1/120) * h1 + (1/48) * h2 - (1/36) * h3 + (1/48) * h4 - (1/120) * h5 + (1/720) * h6

  · linear_combination -(1/240) * h0 + (1/60) * h1 - (1/48) * h2 + (1/48) * h4 - (1/60) * h5 + (1/240) * h6

  · linear_combination -(1/144) * h0 + (1/12) * h1 - (13/48) * h2 + (7/18) * h3 - (13/48) * h4 + (1/12) * h5 - (1/144) * h6

  · linear_combination (1/48) * h0 - (1/6) * h1 + (13/48) * h2 - (13/48) * h4 + (1/6) * h5 - (1/48) * h6

  · linear_combination (1/180) * h0 - (3/40) * h1 + (3/4) * h2 - (49/36) * h3 + (3/4) * h4 - (3/40) * h5 + (1/180) * h6

  · linear_combination -(1/60) * h0 + (3/20) * h1 - (3/4) * h2 + (3/4) * h4 - (3/20) * h5 + (1/60) * h6

  · linear_combination h3

private theorem covariant (a b c d : ℚ) :
    10*q0 a b c d*q2 b a d c - 5*q1 a b c d*q3 a b c d + 2*(q2 a b c d)^2 =
      303*(a*d-b*c)^4*a^2*c^2 := by
  unfold q0 q1 q2 q3
  ring

private theorem rational_symmetry (a b c d l : ℚ) (det : a*d-b*c ≠ 0)
    (h : ∀ x z : ℚ, binarySextic witness (a*x+b*z) (c*x+d*z) = l*binarySextic witness x z) :
    b=0 ∧ c=0 ∧ a=d := by
  have hc := compare_coefficients (q0 a b c d-l) (q1 a b c d) (q2 a b c d)
      (q3 a b c d-l) (q2 b a d c) (q1 b a d c) (q0 b a d c-2*l) (by
    intro x
    have e := h x 1
    simp only [literal_form,mul_one,one_pow] at e
    unfold q0 q1 q2 q3
    linear_combination e)
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := hc
  have ac : a=0 ∨ c=0 := by
    have v := covariant a b c d
    rw [h1,h2,h4] at v
    by_contra! hn
    have ne : 303*(a*d-b*c)^4*a^2*c^2 ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ det))
        (pow_ne_zero _ hn.1)) (pow_ne_zero _ hn.2)
    exact ne (by linarith)
  have bd : b=0 ∨ d=0 := by
    have v := covariant b a d c
    rw [h2,h5,h4] at v
    by_contra! hn
    have det' : b*c-a*d ≠ 0 := by intro e; apply det; linarith
    have ne : 303*(b*c-a*d)^4*b^2*d^2 ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ det'))
        (pow_ne_zero _ hn.1)) (pow_ne_zero _ hn.2)
    exact ne (by linarith)
  rcases ac with ha | hc
  · subst a
    rcases bd with hb | hd
    · simp [hb] at det
    · subst d
      have hb : b ≠ 0 := by intro e; simp [e] at det
      have hc' : c ≠ 0 := by intro e; simp [e] at det
      have eq : b^3*c^3 = 2*c^6 := by
        simp [q0,q3] at h0 h3
        linarith
      apply False.elim
      apply not_rational_cube (b/c)
      field_simp
      exact (mul_right_cancel₀ (pow_ne_zero 3 hc') (show b^3*c^3=(c^3*2)*c^3 by
        linear_combination eq))
  · subst c
    rcases bd with hb | hd
    · subst b
      have ha : a ≠ 0 := by intro e; simp [e] at det
      have eq : a^3*d^3=a^6 := by
        simp [q0,q3] at h0 h3
        linarith
      have eq' : d^3=a^3 := by
        apply mul_left_cancel₀ (pow_ne_zero 3 ha)
        linear_combination eq
      exact ⟨rfl,rfl, by exact (Odd.strictMono_pow (by decide : Odd 3)).injective eq'.symm⟩
    · simp [hd] at det

private theorem no_elliptic : ¬hasEllipticInvolution witness := by
  rintro ⟨a,b,c,d,e,det,nonscalar,_,_,hf⟩
  obtain ⟨hb,hc,had⟩ := rational_symmetry a b c d (e^2) det hf
  rcases nonscalar with h | h | h
  · exact h hb
  · exact h hc
  · exact h had

end OMA.IgusaExample

open OMA.IgusaExample in
theorem OMA.solution : type_of% @OMA.S_mo_111479.main := by
  exact ⟨witness, rfl, rfl, on_surface, no_elliptic⟩
