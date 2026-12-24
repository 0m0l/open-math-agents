import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Removing a square from a divisibility

If ab is cube-free, then a Y² dividing b² n implies a Y divides b n.
Apply this first on the side with the smaller p-adic valuation. A
positive unit count there forces equal valuations, so the argument
then applies in both directions.
-/

namespace Transfer

private lemma divide {s y t : ℕ} (pos : 0 < s) (sf : Squarefree t)
    (d : s^2 ∣ t*y^2) : s ∣ y := by
  let g := s.gcd y
  have gp : 0 < g := Nat.gcd_pos_of_pos_left y pos
  have co : (s/g).Coprime (y/g) := Nat.coprime_div_gcd_div_gcd gp
  have sm : g*(s/g)=s := Nat.mul_div_cancel' (Nat.gcd_dvd_left s y)
  have ym : g*(y/g)=y := Nat.mul_div_cancel' (Nat.gcd_dvd_right s y)
  have di : (s/g)^2 ∣ t*(y/g)^2 := by
    apply Nat.dvd_of_mul_dvd_mul_left (pow_pos gp 2)
    rwa [mul_left_comm _ t,← mul_pow,← mul_pow,sm,ym]
  have z : (s/g)^2 ∣ t := (co.pow 2 2).dvd_of_dvd_mul_right di
  have one : s/g=1 := Nat.isUnit_iff.mp (sf _ (by rwa [← pow_two]))
  rw [one,mul_one] at sm
  exact sm ▸ (show g ∣ y from Nat.gcd_dvd_right _ _)

private lemma cancel {a b Y x : ℕ} (ap : 0<a) (yp : 0<Y)
    (free : ∀ l : ℕ, l.Prime → ¬l^3∣a*b) (d : a*Y^2∣b^2*x) : a*Y∣b*x := by
  let g := a.gcd b
  let u := a/g
  let v := b/g
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ ap
  have ua : g*u=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have vb : g*v=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have uv : u.Coprime v := Nat.coprime_div_gcd_div_gcd gp
  have ug : u.Coprime g := by
    apply Nat.coprime_of_dvd
    intro l hl lu lg
    apply free l hl
    rw [← ua,← vb,pow_succ,pow_two]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul lg lu) (dvd_mul_of_dvd_left lg _)
  have ux : u∣x := by
    apply (ug.mul_right (uv.pow_right 2)).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left gp
    rw [ua,← mul_assoc,← mul_assoc,← pow_two,← mul_pow,vb]
    exact (dvd_mul_right _ _).trans d
  have sf : Squarefree g := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro l hl z
    apply free l hl
    have e : l∣g := (dvd_mul_right _ _).trans z
    rw [pow_succ,pow_two]
    exact Nat.mul_dvd_mul (z.trans (Nat.gcd_dvd_left _ _)) (e.trans (Nat.gcd_dvd_right _ _))
  obtain ⟨h,rfl⟩ := ux
  have dv : Y^2∣g*v^2*h := by
    apply Nat.dvd_of_mul_dvd_mul_left ap
    rw [← ua,← vb] at d
    rw [← ua]
    convert d using 1
    ring
  have sm : Y∣v*h := by
    apply divide yp sf
    apply dv.trans
    exact ⟨h,by ring⟩
  rw [← ua,← vb,show g*v*(u*h)=g*u*(v*h) by ring]
  exact Nat.mul_dvd_mul_left _ sm

private lemma one {p i j a b x : ℕ} (hp : p.Prime) (ij : i≤j)
    (na : ¬p∣a) (free : ∀ l : ℕ, l.Prime → ¬l^3∣a*b)
    (sp : 0<p^i*a) (tp : 0<p^j*b)
    (d : p^i*a∣(p^j*b)^2*x) (bd : x*(p^j*b)<2*(p^i*a))
    (no : x=0 → (∀ Y n : ℕ, 0<Y → ¬p∣Y → p^i*a*Y^2∣(p^j*b)^2*n → p^i*a*Y∣p^j*b*n) → False) :
    i=j ∧ p^i*a=x*(p^j*b) := by
  have transfer (Y n : ℕ) (yp : 0<Y) (ny : ¬p∣Y) (h : p^i*a*Y^2∣(p^j*b)^2*n) :
      p^i*a*Y∣p^j*b*n := by
    have cp := (hp.coprime_iff_not_dvd.mpr na).symm
    have w : a*Y^2∣(p^j)^2*(b^2*n) := by
      rw [← mul_assoc,← mul_pow]
      exact dvd_trans (show a*Y^2∣p^i*a*Y^2 by rw [mul_assoc];exact dvd_mul_left _ _) h
    have z := cancel (Nat.pos_of_mul_pos_left sp) yp free
      (((cp.mul_left ((hp.coprime_iff_not_dvd.mpr ny).symm.pow_left 2)).pow_right j
        |>.pow_right 2).dvd_of_dvd_mul_left w)
    rw [mul_assoc,mul_assoc]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ ij) z
  have xp : 0<x := Nat.pos_of_ne_zero (fun e => no e transfer)
  have m : p^i*a∣x*(p^j*b) := by
    rw [mul_comm x]
    simpa using transfer 1 x Nat.one_pos hp.not_dvd_one (by simpa using d)
  obtain ⟨v,hv⟩ := m
  rw [hv,mul_comm 2] at bd
  have v2 := Nat.lt_of_mul_lt_mul_left bd
  have v1 : v≠0 := by
    intro z
    rw [z,mul_zero] at hv
    exact (Nat.mul_pos xp tp).ne' hv
  rw [show v=1 by omega,mul_one] at hv
  refine ⟨?_,hv.symm⟩
  by_contra! h
  have div : p^i*p∣p^i*a := by
    rw [← hv,← pow_succ]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
  exact na (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) div)

theorem solve : ∀ p k m s t x y : ℕ, p.Prime → ¬p∣m → (∀ l : ℕ, l.Prime → ¬l^3∣m) →
    0<s → 0<t → s*t=p^k*m →
    s∣t^2*x → t∣s^2*y → x*t<2*s → y*s<2*t →
    (x=0 → (∀ Y n : ℕ, 0<Y → ¬p∣Y → s*Y^2∣t^2*n → s*Y∣t*n) → False) →
    (y=0 → (∀ Y n : ℕ, 0<Y → ¬p∣Y → t*Y^2∣s^2*n → t*Y∣s*n) → False) →
    s=t ∧ x=1 ∧ y=1 := by
  intro p k m s t x y hp np free sp tp eq ds dt xs yt ns nt
  obtain ⟨c,a,hc,ha,h⟩ := Nat.dvd_mul.mp (show s∣p^k*m from ⟨t,eq.symm⟩)
  obtain ⟨i,ik,rfl⟩ := (Nat.dvd_prime_pow hp).mp hc
  obtain ⟨b,ab⟩ := ha
  subst s m
  let j := k-i
  have ht : t=p^j*b := by
    apply Nat.eq_of_mul_eq_mul_left sp
    rw [eq,show k=i+j by unfold j;omega,pow_add]
    ring
  rw [ht] at tp ds dt xs yt ns nt ⊢
  have pa : ¬p∣a := fun h => np (dvd_mul_of_dvd_left h _)
  have pb : ¬p∣b := fun h => np (dvd_mul_of_dvd_right h _)
  have fb : ∀ l : ℕ, l.Prime → ¬l^3∣b*a := by rw [mul_comm];exact free
  have ij : i=j := by
    rcases le_total i j with u|u
    · exact (one hp u pa free sp tp ds xs ns).1
    · exact (one hp u pb fb tp sp dt yt nt).1.symm
  have ex := (one hp ij.le pa free sp tp ds xs ns).2
  have ey := (one hp ij.ge pb fb tp sp dt yt nt).2
  have xx : 0<x := Nat.pos_of_ne_zero (by intro h;rw [h,zero_mul] at ex;omega)
  have yy : 0<y := Nat.pos_of_ne_zero (by intro h;rw [h,zero_mul] at ey;omega)
  have sz := le_antisymm ((Nat.le_mul_of_pos_left _ yy).trans_eq ey.symm)
    ((Nat.le_mul_of_pos_left _ xx).trans_eq ex.symm)
  rw [← sz] at xs
  rw [sz] at yt
  have := Nat.lt_of_mul_lt_mul_right xs
  have := Nat.lt_of_mul_lt_mul_right yt
  exact ⟨sz,by omega,by omega⟩

end Transfer

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := Transfer.solve
