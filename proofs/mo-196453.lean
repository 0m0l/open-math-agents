import OMAStatements.S_mo_196453
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

open OMA.S_mo_196453

namespace OMA.P_mo_196453

lemma det (y : ℝ) (u v : ℂ) :
    riemannForm y u v = (u.im * v.re - u.re * v.im) / y := by
  unfold riemannForm hermForm
  simp [Complex.mul_im]
  ring

lemma lat (x y : ℝ) (hy : y ≠ 0) (a b c d : ℤ) :
    riemannForm y (latticePt ⟨x,y⟩ a b) (latticePt ⟨x,y⟩ c d) =
      ((b*c-a*d : ℤ) : ℝ) := by
  rw [det]
  push_cast
  simp [latticePt, Complex.mul_re, Complex.mul_im]
  field_simp
  <;> ring

lemma hswap (y : ℝ) (u v : ℂ) :
    hermForm y u v - hermForm y v u = 2 * Complex.I * (riemannForm y u v : ℂ) := by
  rw [det]
  apply Complex.ext <;>
    simp [hermForm, Complex.mul_re, Complex.mul_im, sub_eq_add_neg] <;> ring

lemma chsub (τ u v w : ℂ) :
    ajChar τ (u-v) w = ajChar τ u w / ajChar τ v w := by
  unfold ajChar
  rw [← Complex.exp_sub]
  congr 1
  simp [det, Complex.sub_re, Complex.sub_im, sub_eq_add_neg]
  ring

lemma period (y x : ℝ) (hy : y ≠ 0) {u v : ℂ}
    (hu : IsLattice ⟨x,y⟩ u) (hv : IsLattice ⟨x,y⟩ v) :
    ajChar ⟨x,y⟩ u v = 1 := by
  obtain ⟨a,b,rfl⟩ := hu
  obtain ⟨c,d,rfl⟩ := hv
  unfold ajChar
  rw [lat x y hy]
  convert Complex.exp_int_mul_two_pi_mul_I (-(b*c-a*d)) using 1
  push_cast
  ring

lemma invariant (x y : ℝ) (hy : y ≠ 0) {u v w : ℂ}
    (hu : IsLattice ⟨x,y⟩ (u-v)) (hw : IsLattice ⟨x,y⟩ w) :
    ajChar ⟨x,y⟩ u w = ajChar ⟨x,y⟩ v w :=
  (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp ((chsub _ _ _ _).symm.trans (period y x hy hu hw))

lemma power (τ u v : ℂ) (n : ℕ) :
    ajChar τ u v ^ n = ajChar τ ((n : ℂ)*u) v := by
  unfold ajChar
  rw [← Complex.exp_nat_mul]
  congr 1
  simp [det, Complex.mul_re, Complex.mul_im]
  push_cast
  ring

lemma partOne : Part1 := by
  intro x y hy
  dsimp only
  refine ⟨?_, lat x y hy.ne', ?_, ?_, ?_, ?_, fun _ _ _ => invariant x y hy.ne', ?_⟩
  · intro z hz
    simpa [hermForm, Complex.mul_re, Complex.normSq_apply] using
      (div_pos (Complex.normSq_pos.mpr hz) hy)
  · simpa [latticePt] using lat x y hy.ne' 1 0 0 1
  · simpa [latticePt] using lat x y hy.ne' 0 1 1 0
  · intro χ hχ
    constructor
    · intro u v z hu hv
      unfold ahFactor
      rw [hχ.2 u v hu hv]
      simp only [mul_assoc, ← Complex.exp_add]
      rw [mul_left_comm (Complex.exp _) (χ v), ← Complex.exp_add]
      apply congrArg (fun s : ℂ => χ u * (χ v * s))
      have he : Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (riemannForm y u v : ℂ)) = 1 := by
        obtain ⟨a,b,rfl⟩ := hu
        obtain ⟨c,d,rfl⟩ := hv
        rw [lat x y hy.ne']
        convert Complex.exp_int_mul_two_pi_mul_I (b*c-a*d) using 1
        push_cast
        ring
      conv_rhs => rw [← mul_one (Complex.exp _), ← he, ← Complex.exp_add]
      congr 1
      have hs := hswap y u v
      simp only [hermForm, map_add, add_mul, mul_add, add_div] at hs ⊢
      linear_combination (Real.pi : ℂ) / 2 * hs
    · intro P ω z hω
      unfold ahFactor ajFactor
      rw [mul_div_mul_left _ _ (hχ.1 ω hω), ← Complex.exp_sub]
      congr 1
      simp only [hermForm, sub_mul, sub_div]
      ring
  · intro P
    refine ⟨fun z => Complex.exp ((Real.pi : ℂ) * hermForm y z P),
      fun _ => Complex.exp_ne_zero _, ?_⟩
    intro ω z _
    simp only [ajChar, ajFactor, ← Complex.exp_sub, ← Complex.exp_add]
    congr 1
    have hs := hswap y P ω
    simp only [hermForm, add_mul, add_div] at hs ⊢
    linear_combination (Real.pi : ℂ) * hs
  · intro n P ω hP hω
    rw [power]
    exact period y x hy.ne' hP hω

lemma partTwo : Part2 := by
  intro τ n χ hm hn
  unfold odaPairing odaComposite
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x c s hc
    field_simp
    <;> ring
  · intro x x' h
    rw [← sub_add_cancel x x', mul_add, hm, hn _ h, one_mul]
  · intro x₁ x₂
    rw [mul_add, hm]
  · intro x hx
    have hp (w : ℂ) (k : ℕ) : χ ((k : ℂ)*w) = χ w ^ k := by
      induction k with
      | zero => simpa using hn 0 ⟨0,0,by simp [latticePt]⟩
      | succ k ih => rw [Nat.cast_succ, add_mul, hm, ih, one_mul, pow_succ]
    rw [← hp]
    exact hn _ hx

lemma formula (x y : ℝ) (hy : y ≠ 0) (n : ℕ) (hn : (n : ℂ) ≠ 0)
    (a b c d : ℤ) :
    weilPairing ⟨x,y⟩ n (latticePt ⟨x,y⟩ a b / n) (latticePt ⟨x,y⟩ c d / n) =
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((a*d-c*b : ℤ) : ℂ) / n)) := by
  unfold weilPairing odaPairing ajChar
  rw [mul_div_cancel₀ _ hn]
  have hs (u v : ℂ) : riemannForm y (u / (n : ℂ)) v = riemannForm y u v / (n : ℝ) := by
    simp [det]
    ring
  rw [hs, lat x y hy]
  push_cast
  ring_nf

lemma partThree : Part3 := by
  intro x y hy τ n hn
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨formula x y hy.ne' n hn', ?_, ?_⟩
  · intro a b
    simpa [latticePt, mul_div_right_comm] using formula x y hy.ne' n hn' a 0 0 b
  · intro a b
    simp only [odaPairing, weilPairing, ajChar, ← Complex.exp_conj]
    congr 1
    simp [map_mul, map_ofNat, Complex.conj_I, det]
    ring

lemma coordinates (n : ℕ) {r : ℤ} (hr :
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((r : ℂ) / n)) = 1) :
    ∃ k : ℤ, (r : ℂ) / n = (k : ℂ) := by
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp hr
  refine ⟨-k, ?_⟩
  push_cast
  apply (mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero :
      2 * (Real.pi : ℂ) * Complex.I ≠ 0))
  linear_combination -hk

lemma partFour : Part4 := by
  intro x y hy τ n hn
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hs (u v : ℂ) : weilPairing τ n u v * weilPairing τ n v u = 1 := by
    rw [weilPairing, weilPairing, odaPairing, odaPairing, ajChar, ajChar, ← Complex.exp_add,
      ← Complex.exp_zero]
    congr 1
    simp [det, Complex.mul_re, Complex.mul_im]
    push_cast
    ring
  have hi {u v w : ℂ} (hu : IsNTorsion τ n u) (h : IsLattice τ (v-w)) :
      weilPairing τ n u v = weilPairing τ n u w := invariant x y hy.ne' h hu
  have ht {u v : ℂ} (hu : IsNTorsion τ n u) (h : IsLattice τ (u-v)) :
      IsNTorsion τ n v := by
    obtain ⟨a,b,ha⟩ := hu
    obtain ⟨c,d,hc⟩ := h
    refine ⟨a-(n:ℤ)*c,b-(n:ℤ)*d,?_⟩
    calc
      (n : ℂ)*v = (n : ℂ)*u - (n : ℂ)*(u-v) := by ring
      _ = _ := by rw [ha, hc]; unfold latticePt; push_cast; ring
  refine ⟨?_, ?_, ?_, hs, ?_, ?_, ?_⟩
  · intro u v w
    simp only [weilPairing, odaPairing, ajChar, ← Complex.exp_add]
    congr 1
    simp [det, Complex.mul_re, Complex.mul_im]
    push_cast
    ring
  · intro u v w
    simp only [weilPairing, odaPairing, ajChar, ← Complex.exp_add]
    congr 1
    simp [det, Complex.mul_re, Complex.mul_im]
    push_cast
    ring
  · intro u
    rw [weilPairing, odaPairing, ajChar, ← Complex.exp_zero]
    congr 1
    simp only [det, Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im]
    push_cast
    ring
  · intro u u' v v' hu hv h₁ h₂
    have h := hs u v'
    have h' := hs u' v'
    rw [hi (ht hv h₂) h₁] at h
    exact (hi hu h₂).trans ((mul_right_cancel₀ (Complex.exp_ne_zero _)) (h.trans h'.symm))
  · intro u v hu hv
    unfold weilPairing odaPairing
    rw [power]
    exact period y x hy.ne' hv hu
  · intro a b h
    have he (c d : ℤ) : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (((a*d-c*b : ℤ) : ℂ) / n)) = 1 := by
      rw [← formula x y hy.ne' n hn']
      exact h _ ⟨c,d,mul_div_cancel₀ _ hn'⟩
    obtain ⟨c,hc⟩ := coordinates n (by simpa using he 0 1)
    obtain ⟨d,hd⟩ := coordinates n (by simpa using he (-1) 0)
    refine ⟨c,d,?_⟩
    change latticePt τ a b / (n : ℂ) = latticePt τ c d
    unfold latticePt
    rw [add_div, mul_div_right_comm, hc, hd]

end OMA.P_mo_196453

theorem OMA.solution : type_of% @OMA.S_mo_196453.main :=
  ⟨OMA.P_mo_196453.partOne, OMA.P_mo_196453.partTwo,
    OMA.P_mo_196453.partThree, OMA.P_mo_196453.partFour⟩
