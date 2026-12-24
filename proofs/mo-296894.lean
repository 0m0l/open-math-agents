import OMAStatements.S_mo_296894
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Tactic

open OMA.S_mo_296894

namespace OMA.P_mo_296894

def mixed (Q : BinQuadForm) (p q r s : Int) : Int :=
  2 * Q.A * p * q + Q.B * (p * s + q * r) + 2 * Q.C * r * s

theorem eval_basis (Q : BinQuadForm) (p q r s x y : Int) :
    Q.eval (p*x + q*y) (r*x + s*y) =
      Q.eval p r * x * x + mixed Q p q r s * x * y + Q.eval q s * y * y := by
  unfold BinQuadForm.eval mixed
  ring

theorem disc_basis (Q : BinQuadForm) (p q r s : Int) :
    mixed Q p q r s * mixed Q p q r s - 4 * Q.eval p r * Q.eval q s =
      Q.disc * (p*s - q*r)^2 := by
  unfold BinQuadForm.eval BinQuadForm.disc mixed
  ring

theorem square_mod_four (n : Int) : (n*n) % 4 = n % 2 := by
  have hn : n % 4 % 2 = n % 2 := by omega
  rw [← hn, Int.mul_emod]
  have h0 : 0 ≤ n % 4 := by omega
  have h4 : n % 4 < 4 := by omega
  interval_cases h : n % 4 <;> norm_num [h]

theorem pos_of_vector (Q : BinQuadForm) (l : Int) (hl : 0 < l)
    (hA : 0 < Q.A) (hd : Q.disc = -4*l) (x y : Int) (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < Q.eval x y := by
  have hi : 4 * Q.A * Q.eval x y = (2*Q.A*x + Q.B*y)^2 + 4*l*y^2 := by
    unfold BinQuadForm.disc at hd
    unfold BinQuadForm.eval
    linear_combination -y^2 * hd
  by_cases hy : y = 0
  · subst y
    have hx : x ≠ 0 := hxy.resolve_right (by simp)
    have h : 0 < x^2 := sq_pos_of_ne_zero hx
    simpa [BinQuadForm.eval, pow_two, mul_assoc] using mul_pos hA h
  · have h : 0 < y^2 := sq_pos_of_ne_zero hy
    have hp : 0 < 4*l*y^2 := mul_pos (by omega) h
    have hm : 0 < 4 * Q.A * Q.eval x y := by
      rw [hi]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) hp
    by_contra! hz
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by omega) hz)) hm

end OMA.P_mo_296894

open OMA.P_mo_296894

theorem OMA.solution : type_of% @OMA.S_mo_296894.main := by
  intro l hlmod hl Q hpos hprim hone hd
  let P (a : Int) := ∃ p q r s : Int, p*s-q*r = 1 ∧ Q.eval p r = a
  have hbdd : ∀ z : Int, P z → 1 ≤ z := by
    rintro z ⟨p, q, r, s, hdet, rfl⟩
    have hv : p ≠ 0 ∨ r ≠ 0 := by
      by_cases hp : p = 0
      · right
        intro hr
        simp [hp, hr] at hdet
      · exact Or.inl hp
    have hz := pos_of_vector Q l hl hpos.1 hd p r hv
    omega
  have hinh : ∃ z : Int, P z := ⟨Q.eval 1 0, 1, 0, 0, 1, by norm_num, rfl⟩
  obtain ⟨a, ⟨p,q,r,s,hdet,ha⟩, hmin⟩ := Int.exists_least_of_bdd ⟨1, hbdd⟩ hinh
  have hap : 0 < a := hbdd a ⟨p,q,r,s,hdet,ha⟩
  let k := -((mixed Q p q r s + a) / (2*a))
  let u := q+k*p
  let v := s+k*r
  let b := mixed Q p u r v
  let c := Q.eval u v
  have hdet' : p*v-u*r = 1 := by dsimp [u,v]; linear_combination hdet
  have hac : a ≤ c := by
    apply hmin
    exact ⟨u,-p,v,-r,by linear_combination hdet',rfl⟩
  have hshift : b = mixed Q p q r s + 2*a*k := by
    rw [← ha]
    dsimp [b,u,v,mixed,BinQuadForm.eval]
    ring
  have hres : b+a = (mixed Q p q r s+a) % (2*a) := by
    have he := Int.emod_add_mul_ediv (mixed Q p q r s+a) (2*a)
    dsimp [k] at hshift
    linear_combination hshift - he
  have hlow : -a ≤ b := by
    have h := Int.emod_nonneg (mixed Q p q r s+a) (by omega : 2*a ≠ 0)
    omega
  have hupp : b ≤ a := by
    have h := Int.emod_lt_of_pos (mixed Q p q r s+a) (by omega : 0 < 2*a)
    omega
  have hdisc : b*b - 4*a*c = -4*l := by
    have h := disc_basis Q p u r v
    rw [ha, hd, hdet'] at h
    simpa [b,c] using h
  have hb4 : b*b = 4*(a*c-l) := by linarith
  have hbmod := square_mod_four b
  have hbe : b = 2*(b/2) := by omega
  let d := b/2
  change b = 2*d at hbe
  have hprod : a*c = d*d+l := by rw [hbe] at hdisc; linarith
  have ha3 : 3 ≤ a := by
    have ha1 : a ≠ 1 := fun h => hone ⟨p,r,ha.trans h⟩
    by_contra! h
    have ha2 : a = 2 := by omega
    have hdc : 2*c = d*d+l := ha2 ▸ hprod
    have hdmod := square_mod_four d
    have hce : c = 2*(c/2) := by omega
    have hA := eval_basis Q p u r v v (-r)
    have hC := eval_basis Q p u r v (-u) p
    rw [show p*v+u*(-r) = 1 by linear_combination hdet',
      show r*v+v*(-r) = 0 by ring, ha] at hA
    rw [show p*(-u)+u*p = 0 by ring, show r*(-u)+v*p = 1 by
      linear_combination hdet', ha] at hC
    change Q.eval 1 0 = a*v*v + b*v*(-r) + c*(-r)*(-r) at hA
    change Q.eval 0 1 = a*(-u)*(-u) + b*(-u)*p + c*p*p at hC
    simp only [BinQuadForm.eval, mul_one, mul_zero, zero_mul, add_zero, zero_add] at hA hC
    have hQA : 2 ∣ Q.A := ⟨v*v + d*v*(-r) + (c/2)*(-r)*(-r), by
      rw [hA,ha2,hbe]
      nth_rewrite 1 [hce]
      ring⟩
    have hQB : 2 ∣ Q.B := by
      have h := square_mod_four Q.B
      unfold BinQuadForm.disc at hd
      have h4 : Q.B*Q.B = 4*(Q.A*Q.C-l) := by linarith
      omega
    have hQC : 2 ∣ Q.C := ⟨(-u)*(-u)+d*(-u)*p+(c/2)*p*p, by
      rw [hC,ha2,hbe]
      nth_rewrite 1 [hce]
      ring⟩
    have hbad := hprim 2 hQA hQB hQC
    norm_num at hbad
  refine ⟨p,u,r,v,hdet',ha.symm ▸ ha3,ha.symm ▸ hac,?_⟩
  change 3*c ≤ l+1
  by_cases h : a = 3
  · have h1 : 0 ≤ (1-d)*(1+d) := mul_nonneg (by omega) (by omega)
    rw [h] at hprod
    linarith
  · have h4 : 4 ≤ a := by omega
    have h1 : 0 ≤ (a-2*d)*(a+2*d) := mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ (a-3)*(c-a) := mul_nonneg (by omega) (by omega)
    have h3 : 0 ≤ a*(a-4) := mul_nonneg (by omega) (by omega)
    linarith
