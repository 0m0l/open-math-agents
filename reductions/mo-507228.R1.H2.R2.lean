import OMAReductions.R_mo_507228_R1
import Mathlib

/-!
A tripled member of the consecutive block gives a binary quadratic
form of discriminant 69. The reduction builds a product witness from
any odd divisor m congruent to 1 modulo 3 with 1 < m ≤ 2n in one
of 3n² − 23, 3n² − 27n + 55, 3n² + 27n + 55. H1 is a lattice lemma.
H2 is the remaining product question under the three restrictions.

Credit to Zhi-Wei Sun, the parent reduction by Yizhi Jiao and the
earlier undoubled and doubled constructions in PRs 190698, 260180
and 261931. The tripled construction and lattice proof are new here.
The argument was reviewed by the collaborative research team.
-/

namespace OMA.R_mo_507228_R1_H2_R2
open OMA.S_mo_507228

set_option maxHeartbeats 1200000 in
private lemma product_form {A d s x y n : ℤ} (hs : ((d=1 ∧ s=2) ∨ (d=1 ∧ s= -1) ∨ (d=2 ∧ s=1) ∨
  (d= -1 ∧ s=1) ∨ (d= -1 ∧ s= -2) ∨ (d= -2 ∧ s= -1)))
    (pa : 0 < A) (pb : 3 ≤ A+d) (px : 0<x) (py : 0<y)
    (he : x+y+3*(A+s)=n) (hp : 3*x*y=A*(A+d)) :
    sumWithProduct 3 n.toNat := by
  obtain ⟨r, hr, hz, eq⟩ : ∃ r : ℤ, 0 < r ∧ 0 < 3*(A+s) ∧
      A*(A+d)*(A+s)=r*(r+1)*(r+2) := by
    refine ⟨min A (min (A+d) (A+s)), ?_⟩
    rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp only [min_def] <;> split_ifs <;> first | omega | exact ⟨by omega,by omega,by ring⟩
  let z := 3*(A+s)
  have hz' : 0 < z := hz
  have he' : x+y+z=n := he
  have hp' : x*y*z=r*(r+1)*(r+2) := by
    unfold z
    linear_combination (A+s)*hp + eq
  refine ⟨r.toNat,by omega,![x.toNat,y.toNat,z.toNat],?_,?_,?_⟩
  · intro i; fin_cases i <;> simp <;> omega
  · simp [Fin.sum_univ_succ]; omega
  · simp [Fin.prod_univ_succ]
    zify
    simp [le_of_lt,hr,px,py,hz']
    nlinarith

private lemma transfer {n H d s m w u v : ℤ}
    (hn : 32 ≤ n) (hs : ((d=1 ∧ s=2) ∨ (d=1 ∧ s= -1) ∨ (d=2 ∧ s=1) ∨
  (d= -1 ∧ s=1) ∨ (d= -1 ∧ s= -2) ∨ (d= -2 ∧ s= -1))) (hH : H=n-3*s) (hm : 1 < m) (hb : m ≤ 2*n)
    (h3 : m%3=1) (hu : 0<u) (hv : 0<v) (e : u^2+9*u*v+3*v^2=m)
    (hw : m ∣ d*w+3*H) (hf : m ∣ w^2-9*w+3) (hz : m ∣ u+w*v) :
    sumWithProduct 3 n.toNat := by
  obtain ⟨a,ha⟩ := hw
  obtain ⟨b,hb'⟩ := hf
  obtain ⟨c,hc⟩ := hz
  obtain ⟨h,hh⟩ : m ∣ 3*v*H-u*d := by
    refine ⟨v*a-d*c,?_⟩
    linear_combination v*ha-d*hc
  obtain ⟨z,hz'⟩ : m ∣ 3*(u*H+(3*u+v)*d) := by
    refine ⟨u*a+(9-w)*d*c+v*d*b,?_⟩
    linear_combination u*ha + (9-w)*d*hc + v*d*hb'
  obtain ⟨j,hj⟩ : m ∣ u*H+(3*u+v)*d := by
    have e3 : m-3*(m/3)=1 := by omega
    refine ⟨u*H+(3*u+v)*d-(m/3)*z,?_⟩
    linear_combination -(u*H+(3*u+v)*d)*e3 - (m/3)*hz'
  have uv := mul_pos hu hv
  have us : 2*u < n-12 := by
    by_contra! h
    nlinarith [sq_nonneg v, mul_self_le_mul_self (show 0 ≤ n-12 by omega) h,
      mul_nonneg (show 0 ≤ n-32 by omega) (show 0 ≤ n by omega)]
  have vs : 2*v < n-12 := by
    by_contra! h
    nlinarith [sq_nonneg u, sq_nonneg v, mul_self_le_mul_self (show 0 ≤ n-12 by omega) h,
      mul_nonneg (show 0 ≤ n-32 by omega) (show 0 ≤ n by omega)]
  have hd : -2 ≤ d ∧ d ≤ 2 ∧ n-6 ≤ H := by omega
  have ph : 0 < h := by
    by_contra! h0
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ m by omega) h0,
      mul_le_mul_of_nonneg_left hd.2.1 hu.le,
      mul_le_mul_of_nonneg_right (show 1≤v by omega) (show 0≤H by omega)]
  have pj : 0 < j := by
    by_contra! j0
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ m by omega) j0,
      mul_le_mul_of_nonneg_right hd.1 (show 0≤3*u+v by omega),
      mul_le_mul_of_nonneg_right (show 1≤u by omega) (show 0≤H-6 by omega)]
  have diff : 3*v*j-u*h=d := by
    apply (mul_left_inj' (show m≠0 by omega)).mp
    linear_combination u*hh-3*v*hj+d*e
  have total : (3*u+v)*h+u*j=H := by
    apply (mul_left_inj' (show m≠0 by omega)).mp
    linear_combination -(3*u+v)*hh-u*hj+H*e
  apply product_form (A:=u*h) (x:=v*h) (y:=u*j) hs (mul_pos hu ph)
    (by nlinarith [mul_pos hv pj]) (mul_pos hv ph) (mul_pos hu pj)
    (by linarith)
  linear_combination u*h*diff

private lemma criterion (hl : ∀ m w : ℤ, 1 < m → m % 3 = 1 → m % 2 = 1 →
    m ∣ w^2-9*w+3 → ∃ u v : ℤ, 0 < u ∧ 0 < v ∧ u^2+9*u*v+3*v^2=m ∧
      (m ∣ u+w*v ∨ m ∣ u+(9-w)*v)) {n H d s m : ℤ} (hn : 32 ≤ n)
    (hs : ((d=1 ∧ s=2) ∨ (d=1 ∧ s= -1) ∨ (d=2 ∧ s=1) ∨
  (d= -1 ∧ s=1) ∨ (d= -1 ∧ s= -2) ∨ (d= -2 ∧ s= -1))) (hH : H=n-3*s) (hd : d=1 ∨ d=2)
    (hm : 1 < m) (hb : m ≤ 2*n) (h3 : m%3=1) (h2 : m%2=1)
    (hf : m ∣ 3*H^2+9*H*d+d^2) : sumWithProduct 3 n.toNat := by
  obtain ⟨i, t, hi⟩ : ∃ i t : ℤ, d*i-1=m*t := by
    rcases hd with h|h
    · exact ⟨1,0,by simp [h]⟩
    · exact ⟨m/2+1,1,by rw [h,mul_one]; omega⟩
  let w := -3*H*i
  obtain ⟨a,ha⟩ : m ∣ d*w+3*H := by
    refine ⟨-3*H*t,?_⟩
    unfold w
    linear_combination -3*H*hi
  have hw : m ∣ w^2-9*w+3 := by
    obtain ⟨f,ef⟩ := hf
    obtain ⟨z,ez⟩ : m ∣ d^2*(w^2-9*w+3) := by
      refine ⟨3*f+(d*w-3*H-9*d)*a,?_⟩
      linear_combination 3*ef+(d*w-3*H-9*d)*ha
    refine ⟨i^2*z-t*(d*i+1)*(w^2-9*w+3),?_⟩
    linear_combination i^2*ez-(d*i+1)*(w^2-9*w+3)*hi
  obtain ⟨u,v,hu,hv,he,h|h⟩ := hl m w hm h3 h2 hw
  · exact transfer hn hs hH hm hb h3 hu hv he ⟨a,ha⟩ hw h
  · have hs' : (((-d)=1 ∧ (s-d)=2) ∨ ((-d)=1 ∧ (s-d)= -1) ∨ ((-d)=2 ∧ (s-d)=1) ∨
  ((-d)= -1 ∧ (s-d)=1) ∨ ((-d)= -1 ∧ (s-d)= -2) ∨ ((-d)= -2 ∧ (s-d)= -1)) := by omega
    exact transfer (H:=H+3*d) (w:=9-w) hn hs' (by linarith) hm hb h3 hu hv he
      ⟨a, by linear_combination ha⟩ (by rw [show (9-w)^2-9*(9-w)+3=w^2-9*w+3 by ring]; exact hw) h

/-- A positive norm representative in one of the two orientations. -/
def H1 : Prop := ∀ m w : ℤ, 1 < m → m % 3 = 1 → m % 2 = 1 →
    m ∣ w^2-9*w+3 → ∃ u v : ℤ, 0 < u ∧ 0 < v ∧ u^2+9*u*v+3*v^2=m ∧
      (m ∣ u+w*v ∨ m ∣ u+(9-w)*v)

def H2 : Prop := ∃ M : ℕ, ∀ n : ℕ, M ≤ n → (∀ m : ℤ, 1 < m → m ≤ 2*(n:ℤ) → m % 3 = 1 → m % 2 = 1 →
    ¬ (m ∣ 3*(n:ℤ)^2-27*(n:ℤ)+55 ∨ m ∣ 3*(n:ℤ)^2+27*(n:ℤ)+55 ∨ m ∣ 3*(n:ℤ)^2-23)) → sumWithProduct 3 n

theorem main : H1 → H2 → OMA.R_mo_507228_R1.H2 := by
  rintro hl ⟨M, hM⟩
  refine ⟨max M 32,by omega,?_⟩
  intro n hn
  by_contra bad
  apply bad
  apply hM n (by omega)
  intro m hm hb h3 h2 hf
  apply bad
  have hn' : 32 ≤ (n:ℤ) := by omega
  rw [← Int.toNat_natCast n]
  rcases hf with h|h|h
  · apply criterion (H:=(n:ℤ)-6) (d:=1) (s:=2) hl hn' (by omega)
      (by ring) (by omega) hm hb h3 h2
    convert h using 1
    ring
  · apply criterion (H:=(n:ℤ)+3) (d:=1) (s:= -1) hl hn' (by omega)
      (by ring) (by omega) hm hb h3 h2
    convert h using 1
    ring
  · apply criterion (H:=(n:ℤ)-3) (d:=2) (s:=1) hl hn' (by omega)
      (by ring) (by omega) hm hb h3 h2
    convert h using 1
    ring

end OMA.R_mo_507228_R1_H2_R2
