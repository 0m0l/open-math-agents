import OMAReductions.R_oeis_a066023_R3_H2_R2_H2_R1
import Mathlib

/-!
OEIS A066023, https://oeis.org/A066023. Credit @Deldor14.
This uses the unit-quotient equations of the imported reduction
oeis-a066023.R3.H2.R2.H2.R1 on the fifth-power chart.

The shifted factor n+1 divides S. It supplies two precise residues
of the quadratic roots, according to which root is smaller. A short
integer interpolation at n and n+1 (H1) then cuts the degree-six
height bound on n down to a cubic. H2 retains the full sextic test
only in this shorter interval.
-/
namespace SeventhChart

theorem roots (n L Q S x : ℤ) (hn : 0 < n)
    (hs : Q*S=n^7+1) (he : Q*L^2+S=n^4+2*L)
    (hx : Q*L^2=n^2*x+L) (hd : n+1 ∣ S) :
    x*(n^2-x)=n^3*L^2-L ∧ n+1 ∣ x-(L+1) := by
  have hh : S=n^4+L-n^2*x := by linear_combination he - hx
  constructor
  · apply mul_left_cancel₀ (show n^4 ≠ 0 by positivity)
    linear_combination L^2*hs - S*hx - (n^2*x+L)*hh
  · obtain ⟨k,hk⟩ := hd
    refine ⟨(n-1)*(n^2+1-x)-k, ?_⟩
    linear_combination hh - hk

theorem orient (n L Q S : ℕ) (hn : 3 ≤ n) (hl : 15 ≤ L) (hq : n^3 < Q)
    (hs : Q*S=n^7+1) (he : Q*L^2+S=n^4+2*L)
    (hm : n^2 ∣ Q*L-1) (hd : n+1 ∣ S) :
    ∃ x d : ℤ, (d=(L:ℤ)+1 ∨ d= -(L:ℤ)) ∧ 2*x ≤ (n:ℤ)^2 ∧
      x*((n:ℤ)^2-x)=(n:ℤ)^3*L^2-L ∧ (n:ℤ)+1 ∣ x-d := by
  obtain ⟨m,hm⟩ := hm
  have pos : 0 < Q*L := Nat.mul_pos (by omega) (by omega)
  have hm' : (Q:ℤ)*L=(n:ℤ)^2*m+1 := by
    exact_mod_cast (show Q*L=n^2*m+1 by omega)
  let x := (m:ℤ)*L
  have hx : (Q:ℤ)*L^2=(n:ℤ)^2*x+L := by
    dsimp only [x]
    linear_combination (L:ℤ)*hm'
  obtain ⟨eq,dv⟩ := roots n L Q S x (by omega) (by exact_mod_cast hs)
    (by exact_mod_cast he) hx (by exact_mod_cast hd)
  by_cases h : 2*x ≤ (n:ℤ)^2
  · exact ⟨x,L+1,Or.inl rfl,h,eq,dv⟩
  refine ⟨(n:ℤ)^2-x,-(L:ℤ),Or.inr rfl,by omega,?_,?_⟩
  · linear_combination eq
  · obtain ⟨k,hk⟩ := dv
    refine ⟨(n:ℤ)-1-k,?_⟩
    linear_combination -hk

end SeventhChart
namespace OMA.R_oeis_a066023_R3_H2_R2_H2_R1_H1_R1

/-- An interpolation bound independent of primes and the sextic. -/
def H1 : Prop := ∀ n L x d : ℤ, 15 ≤ L → (d=L+1 ∨ d= -L) →
    2*x ≤ n^2 → x*(n^2-x)=n^3*L^2-L → n+1 ∣ x-d → n < 3*L^3

/-- Remaining unit-quotient obstruction, now with n < 3L³. -/
def H2 : Prop :=
  ∀ n p r L : ℕ, 3≤n → p.Prime → r.Prime → r≠p →
    let N := n^7+1
    let F := N/(n+1)
    let Q := p^(N.factorization p)
    let S := N/Q
    let t := r^(F.factorization r)
    let l := (L:ℤ)
    let y := (n:ℤ)^4
    Q ∣ F → n^3<Q → 7 ∣ r-1 → r ∣ F → ¬r ∣ n+1 →
    14 ∣ n → L ≡ 1 [MOD 14] → 15≤L → 4*L^2≤n → n<3*L^3 →
    Q*L^2+S=n^4+2*L → Q*L^2<n^4 → n^2 ∣ Q*L-1 → n^2*L<S →
    (∃ z : ℤ, z^2=(n:ℤ)^4-4*l^2*n^3+4*l) →
    (∀ d : ℕ, d ∣ S → d ≡ 1 [MOD 14]) →
    n+1 ∣ 1+5*L+11*L^2+13*L^3+9*L^4+3*L^5+L^6 →
    t ∣ F/Q → t≤2*L^6 → 29*t≤F/Q →
    (S:ℤ) ∣ 1-57*l^7-289*l^14+l^21 →
    ¬ (S:ℤ) ∣ y^6+5*y^5*l+11*y^4*l^2+13*y^3*l^3+9*y^2*l^4+3*y*l^5+l^6

theorem main : H1 → H2 → OMA.R_oeis_a066023_R3_H2_R2_H2_R1.H1 := by
  intro cubic rest n p r L hn hp hr hrp N F Q S t l y hQF hq h7 hrF hrn hn14 hl14 hl h4 he hheight hm
  have hQ0 : 0 < Q := by omega
  have hs : Q*S=n^7+1 := Nat.mul_div_cancel' (Nat.ordProj_dvd N p)
  have hd : n+1 ∣ S := by
    refine ⟨F/Q,?_⟩
    apply Nat.eq_of_mul_eq_mul_left hQ0
    rw [mul_left_comm,show Q*(F/Q)=F from Nat.mul_div_cancel' hQF,hs]
    exact (Nat.mul_div_cancel' (OMA.R_oeis_a066023_R3_H2_R2_H2_R1.shift_dvd n)).symm
  obtain ⟨x,d,hx,hsmall,eq,dv⟩ := SeventhChart.orient n L Q S hn hl hq hs he hm hd
  have bound : n < 3*L^3 := by
    exact_mod_cast cubic n L x d (by omega) hx hsmall eq dv
  exact rest n p r L hn hp hr hrp hQF hq h7 hrF hrn hn14 hl14 hl h4 bound he hheight hm

end OMA.R_oeis_a066023_R3_H2_R2_H2_R1_H1_R1
