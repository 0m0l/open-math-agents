import OMAStatements.S_mo_302126
import Mathlib

namespace OMA_H_S
open Complex

lemma xmul (f : ℂ → ℂ) (hf : ContDiff ℂ ⊤ f) (i : ℕ) :
    iteratedDeriv (i+1) (fun z => z * f z) 0 = (i+1) * iteratedDeriv i f 0 := by
  have h : ∀ n : ℕ, ∀ g : ℂ → ℂ, ContDiff ℂ ⊤ g →
      iteratedDeriv (n+1) (fun z => z * g z) = fun z =>
        z * iteratedDeriv (n+1) g z + (n+1) * iteratedDeriv n g z := by
    intro n g hg
    have hd : ∀ m : ℕ, Differentiable ℂ (iteratedDeriv m g) := fun m =>
      hg.differentiable_iteratedDeriv m (by exact_mod_cast WithTop.coe_lt_top _)
    induction n with
    | zero =>
      funext z
      rw [iteratedDeriv_one, iteratedDeriv_one]
      have := (hasDerivAt_id z).mul ((hg.differentiable (by simp)) z).hasDerivAt
      refine this.deriv.trans ?_
      simp [add_comm]
    | succ n ih =>
      funext z
      rw [iteratedDeriv_succ, ih]
      have a := (hasDerivAt_id z).mul (hd (n+1) z).hasDerivAt
      have b := (hd n z).hasDerivAt.const_mul ((n:ℂ)+1)
      refine (a.add b).deriv.trans ?_
      rw [← iteratedDeriv_succ, ← iteratedDeriv_succ]
      simp only [id_eq]; push_cast; ring
  rw [h i f hf]; simp

lemma ex (b : ℂ) : ContDiff ℂ ⊤ (fun z : ℂ => exp (b * z^2)) :=
  (contDiff_const.mul (contDiff_id.pow 2)).cexp

lemma rec2 (b : ℂ) (i : ℕ) :
    iteratedDeriv (i+2) (fun z : ℂ => exp (b * z^2)) 0
      = 2 * b * (i+1) * iteratedDeriv i (fun z : ℂ => exp (b * z^2)) 0 := by
  have h : deriv (fun z : ℂ => exp (b * z^2)) = fun z => (2*b) * (z * exp (b * z^2)) := by
    funext z
    have := ((hasDerivAt_pow 2 z).const_mul b).cexp
    refine this.deriv.trans ?_
    simp; ring
  rw [show i+2 = (i+1)+1 from rfl, iteratedDeriv_succ', h, iteratedDeriv_const_mul_field,
    xmul _ (ex b)]
  ring

lemma odd0 (b : ℂ) (j : ℕ) : iteratedDeriv (2*j+1) (fun z : ℂ => exp (b * z^2)) 0 = 0 := by
  induction j with
  | zero =>
    have := ((hasDerivAt_pow 2 (0:ℂ)).const_mul b).cexp
    rw [show 2*0+1 = 1 from rfl, iteratedDeriv_one]
    refine this.deriv.trans ?_
    simp
  | succ j ih => rw [show 2*(j+1)+1 = (2*j+1)+2 by ring, rec2, ih, mul_zero]

lemma even0 (b : ℂ) (j : ℕ) : iteratedDeriv (2*j) (fun z : ℂ => exp (b * z^2)) 0
    / ((2*j).factorial : ℂ) = b^j / (j.factorial : ℂ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2*(j+1) = 2*j+2 by ring, rec2]
    have h1 : ((2*j).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
    have h2 : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
    have h3 : (j:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have h4 : (2*(j:ℂ))+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2*j)
    have h5 : (2*(j:ℂ))+1+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2*j+1)
    rw [div_eq_iff h1] at ih
    rw [ih, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
    ring

lemma evsum (n : ℕ) (f : ℕ → ℂ) (h : ∀ j, f (2*j+1) = 0) :
    ∑ i ∈ Finset.range (n+1), f i = ∑ j ∈ Finset.range (n/2+1), f (2*j) := by
  rw [← Finset.sum_image (f := f) (g := fun j => 2*j) (s := Finset.range (n/2+1))
    (fun a _ b _ hab => by simpa using hab)]
  symm
  apply Finset.sum_subset
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_range] at *; omega
  · intro x hx hn
    rcases Nat.even_or_odd' x with ⟨j, rfl | rfl⟩
    · refine absurd (Finset.mem_image.2 ⟨j, ?_, rfl⟩) hn
      rw [Finset.mem_range] at *; omega
    · exact h j

end OMA_H_S

open OMA_H_S Complex in
theorem OMA.solution : type_of% @OMA.S_mo_302126.main := by
  intro k m φ hd hm coeff
  have main : ∀ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : UpperHalfPlane) (n : ℕ),
        let d : ℂ := (γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)
        coeff (γ • τ) n =
          d ^ (k + (n : ℤ)) *
            ∑ j ∈ Finset.range (n / 2 + 1),
              ((2 * Real.pi * Complex.I * (m : ℂ) * (γ.1 1 0 : ℂ) / d) ^ j / (j.factorial : ℂ)) *
                coeff τ (n - 2 * j) := by
    intro γ τ n d
    have hd0 : d ≠ 0 := by
      intro h
      have him := congrArg Complex.im h
      have hre := congrArg Complex.re h
      simp [d] at him hre
      have hc : γ.1 1 0 = 0 := by
        rcases him with h' | h'
        · exact h'
        · exact absurd h' τ.im_pos.ne'
      rw [hc] at hre
      simp at hre
      have hdet := γ.2
      rw [Matrix.det_fin_two, hc, hre] at hdet
      simp at hdet
    set a : ℂ := 2 * Real.pi * Complex.I * (m : ℂ) * (γ.1 1 0 : ℂ) with ha
    set b : ℂ := a / d with hb
    have hE := ex b
    have hφ : ContDiff ℂ ⊤ (φ τ) := (hd τ).contDiff
    have hF : ContDiff ℂ ⊤ (fun z => exp (b * z^2) * φ τ z) := hE.mul hφ
    have e : φ (γ • τ) = fun w => d^k * (fun z => exp (b * z^2) * φ τ z) (d * w) := by
      funext w
      have := hm γ τ (d * w)
      change φ (γ • τ) (d * w / d) = d^k * exp (a * (d*w)^2 / d) * φ τ (d * w) at this
      rw [mul_div_cancel_left₀ _ hd0] at this
      rw [this, show a * (d*w)^2 / d = b * (d*w)^2 by rw [hb]; ring]
      ring
    have key : iteratedDeriv n (φ (γ • τ)) 0
        = d^k * (d^n * iteratedDeriv n (fun z => exp (b * z^2) * φ τ z) 0) := by
      rw [e, iteratedDeriv_const_mul_field]
      have := congrFun (iteratedDeriv_comp_const_mul (n := n) (hF.of_le le_top) d) 0
      rw [this]; simp
    have leib : (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun z => exp (b * z^2) * φ τ z) 0
        = ∑ i ∈ Finset.range (n+1),
          (iteratedDeriv i (fun z : ℂ => exp (b * z^2)) 0 / (i.factorial : ℂ)) * coeff τ (n-i) := by
      rw [show (fun z => exp (b * z^2) * φ τ z) = (fun z : ℂ => exp (b * z^2)) * φ τ from rfl,
        iteratedDeriv_mul (hE.of_le le_top).contDiffAt (hφ.of_le le_top).contDiffAt,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ n := by rw [Finset.mem_range] at hi; omega
      have h1 : ∀ t : ℕ, (t.factorial : ℂ) ≠ 0 := fun t => by
        exact_mod_cast (Nat.factorial_ne_zero t)
      simp only [coeff]
      rw [Nat.cast_choose ℂ hi']
      have := h1 n
      have := h1 i
      have := h1 (n-i)
      field_simp
    rw [evsum n _ (fun j => by rw [odd0]; simp)] at leib
    simp only [even0] at leib
    change (n.factorial : ℂ)⁻¹ * iteratedDeriv n (φ (γ • τ)) 0 = _
    rw [key, zpow_add₀ hd0, zpow_natCast, ← leib]
    ring
  refine ⟨main, ?_, ?_⟩
  · intro h0 γ τ n d
    refine (main γ τ n).trans ?_
    rw [Finset.sum_eq_single 0]
    · simp [d]
    · intro j _ hj
      simp [h0, zero_pow hj]
    · simp
  · intro τ hev j
    have := iteratedDeriv_comp_neg (2*j+1) (φ τ) (0:ℂ)
    rw [show (fun x => φ τ (-x)) = φ τ from funext hev, neg_zero,
      Odd.neg_one_pow ⟨j, rfl⟩, neg_one_smul] at this
    have h : iteratedDeriv (2*j+1) (φ τ) 0 = 0 := by linear_combination this / 2
    simp only [coeff, h, mul_zero]
