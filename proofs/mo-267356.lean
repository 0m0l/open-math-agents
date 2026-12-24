import OMAStatements.S_mo_267356
import Mathlib

private noncomputable def m (z : ℂ) (a b c d : ℝ) := ((a:ℂ)*z+b)/(c*z+d)

private lemma dn {z : ℂ} (hz : 0 < z.im) {a b c d : ℝ} (h : 0 < a*d-b*c) : (c:ℂ)*z+d ≠ 0 := by
  intro e
  have hi := congrArg Complex.im e
  have hr := congrArg Complex.re e
  simp [Complex.add_im, Complex.mul_im] at hi
  simp [Complex.add_re, Complex.mul_re] at hr
  rcases hi with hc | hc
  · simp [hc] at hr h
    simp [hr] at h
  · linarith

private lemma mp {z : ℂ} (hz : 0 < z.im) {a b c d : ℝ} (h : 0 < a*d-b*c) : 0 < (m z a b c d).im := by
  unfold m
  rw [Complex.div_im, ← sub_div]
  apply div_pos _ (Complex.normSq_pos.mpr (dn hz h))
  simp [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re]
  nlinarith [mul_pos h hz]

private lemma tm {z : ℂ} (hz : 0 < z.im) {a b c d : ℝ} (h : 0 < a*d-b*c) : m z (a+c) (b+d) c d = m z a b c d + 1 := by
  unfold m
  push_cast
  field_simp [dn hz h]
  ring

private lemma rm {z : ℂ} (hz : 0 < z.im) {a b c d : ℝ} (h : 0 < a*d-b*c) : m z a b (4*a+c) (4*b+d) = m z a b c d / (4*m z a b c d+1) := by
  have h' : 0 < a*(4*b+d)-b*(4*a+c) := by linarith
  have hn := dn hz h'
  push_cast at hn
  unfold m
  push_cast
  have hw : (4:ℂ) * m z a b c d + 1 ≠ 0 := by simpa using (dn (a:=1) (b:=0) (c:=4) (d:=1) (mp hz h) (by norm_num))
  apply (div_eq_div_iff hn hw).2
  rw [show (4*(a:ℂ)+c)*z+(4*(b:ℂ)+d) = 4*(a*z+b)+(c*z+d) by ring]
  change (↑a*z+↑b)*(4*((↑a*z+↑b)/(↑c*z+↑d))+1) = ((↑a*z+↑b)/(↑c*z+↑d))*(4*(↑a*z+↑b)+(↑c*z+↑d))
  generalize hy : (c:ℂ)*z+d = y
  have yy : y ≠ 0 := hy ▸ dn hz h
  field_simp [yy] <;> ring

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_267356.main := by
  intro f ht hr z hz
  let u := 2*(Real.pi:ℂ)*Complex.I/8
  let q := Complex.exp u
  have ep (n : ℕ) : Complex.exp ((n:ℂ)*2*Real.pi*Complex.I/8) = q^n := by
    rw [← Complex.exp_nat_mul]; congr 1; dsimp [u]; ring
  have h8 := ep 8
  norm_num at h8
  have hq : q^8 = 1 := by rw [← ep]; convert Complex.exp_two_pi_mul_I using 2 <;> norm_num <;> ring
  have e5 : Complex.exp (10*Real.pi*Complex.I/8) = q^5 := by convert ep 5 using 2 <;> norm_num
  have e2 : Complex.exp (4*Real.pi*Complex.I/8) = q^2 := by convert ep 2 using 2 <;> norm_num
  have e3 : Complex.exp (6*Real.pi*Complex.I/8) = q^3 := by convert ep 3 using 2 <;> norm_num
  let V := fun a b c d => f (m z a b c d)
  have T (a b c d : ℝ) (h : 0 < a*d-b*c) : V (a+c) (b+d) c d = q*V a b c d := by exact (congrArg f (tm hz h)).trans (ht _ (mp hz h))
  have R (a b c d : ℝ) (h : 0 < a*d-b*c) : V a b (4*a+c) (4*b+d) = q*V a b c d := by exact (congrArg f (rm hz h)).trans (hr _ (mp hz h))
  have D : (4:ℂ)*z+1 ≠ 0 := by simpa using (dn (a:=1) (b:=0) (c:=4) (d:=1) hz (by norm_num))
  unfold OMA.S_mo_267356.heckeG
  rw [e5,e2,e3]
  constructor
  · have A := T 3 0 0 1 (by norm_num)
    have B := T 3 1 0 1 (by norm_num)
    have C := T 3 2 0 1 (by norm_num)
    have E := T 1 0 0 3 (by norm_num)
    norm_num at A B C E
    suffices H : V 3 3 0 1 + V 1 1 0 3 + q^5*V 1 2 0 3 + q^2*V 1 3 0 3 = q^3*(V 3 0 0 1 + V 1 0 0 3 + q^5*V 1 1 0 3 + q^2*V 1 2 0 3) by
      convert H using 1 <;> simp [V,m] <;> ring_nf
    rw [C,B,A,E]; linear_combination -V 1 1 0 3 * hq
  · have A := R 1 1 (-4) (-1) (by norm_num)
    have B := T 1 1 (-4) (-1) (by norm_num)
    have C := R 1 0 0 3 (by norm_num)
    have E := R 1 0 4 3 (by norm_num)
    have F := R 1 0 8 3 (by norm_num)
    have G := T 1 (-1) 0 3 (by norm_num)
    have H := R 1 (-1) 0 3 (by norm_num)
    have J := T (-3) 0 4 (-1) (by norm_num)
    have K := R (-3) 0 4 (-1) (by norm_num)
    have L := T 5 1 (-8) (-1) (by norm_num)
    have M := R 5 1 (-8) (-1) (by norm_num)
    have N := T 3 0 0 1 (by norm_num)
    have P := R 3 1 (-12) (-3) (by norm_num)
    have S := T 3 1 (-12) (-3) (by norm_num)
    norm_num at A B C E F G H J K L M N P S
    suffices X : V (-3) 0 (-4) (-1) + V 1 0 12 3 + q^5*V 5 1 12 3 + q^2*V (-9) (-2) (-12) (-3) = q^3*(V 3 0 0 1 + V 1 0 0 3 + q^5*V 1 1 0 3 + q^2*V 1 2 0 3) by
      have D1 : -(4:ℂ)*z + -1 ≠ 0 := by contrapose! D; linear_combination -D
      have D2 : (12:ℂ)*z+3 ≠ 0 := by contrapose! D; linear_combination D / 3
      have D3 : -(12:ℂ)*z + -3 ≠ 0 := by contrapose! D; linear_combination -D / 3
      have x1 : f (3*(z/(4*z+1))) = V (-3) 0 (-4) (-1) := by apply congrArg f; norm_num [m]; ring_nf at D D1 ⊢; field_simp [D,D1] <;> ring
      have x2 : f (z/(4*z+1)/3) = V 1 0 12 3 := by apply congrArg f; norm_num [m]; ring_nf at D D2 ⊢; field_simp [D,D2] <;> ring
      have x3 : f ((z/(4*z+1)+1)/3) = V 5 1 12 3 := by apply congrArg f; norm_num [m]; ring_nf at D D2 ⊢; field_simp [D,D2] <;> ring
      have x4 : f ((z/(4*z+1)+2)/3) = V (-9) (-2) (-12) (-3) := by apply congrArg f; norm_num [m]; ring_nf at D D3 ⊢; field_simp [D,D3] <;> ring
      rw [x1,x2,x3,x4]; simpa [V,m] using X
    rw [B,← A,F,E,C,M,← L,K,← J,H,← G,S,← P,N]
    linear_combination -V 1 1 0 3 * hq
