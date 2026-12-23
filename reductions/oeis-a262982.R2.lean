import OMAStatements.S_oeis_a262982

/-!
The totient identity phi(y^2) = y*phi(y) gives a finite bound on y.
Eliminate the triangular variable via the square test 8(n-x^4-y*phi(y))+1.
For the infinite tail it suffices to find witnesses with even and odd fourth
power roots separately, so the representations are guaranteed distinct.
-/

namespace OMA.R_oeis_a262982_R2
open OMA.S_oeis_a262982

private theorem totient_sq (y : ℕ) (hy : 0 < y) : Nat.totient (y^2) = y*Nat.totient y := by
  have h := Nat.totient_gcd_mul_totient_mul y y
  rw [Nat.gcd_self, ← pow_two] at h
  have hh : Nat.totient y * Nat.totient (y^2) = Nat.totient y * (y*Nat.totient y) := by
    rw [h]
    ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hy) hh

private theorem tri_bound (z : ℕ) : z ≤ z*(z+1)/2 := by
  cases z with
  | zero => simp
  | succ z =>
    have h : 2*(z+1) ≤ (z+1)*(z+1+1) := by nlinarith
    omega

private theorem square_to_tri (m : ℕ) (hm : 1 ≤ m) (h : IsSquare (8*m+1)) :
    ∃ z : ℕ, 0<z ∧ z*(z+1)/2=m := by
  obtain ⟨t,ht⟩ := h
  have ho : t%2=1 := by
    have he := congrArg (fun x : ℕ => x%2) ht
    change (8*m+1)%2 = (t*t)%2 at he
    rw [Nat.mul_mod t t 2] at he
    have hh : (8*m+1)%2=1 := by omega
    rw [hh] at he
    by_contra! hbad
    have hzero : t%2=0 := by omega
    simp [hzero] at he
  let z := t/2
  have hz : t=2*z+1 := by dsimp [z]; omega
  rw [hz] at ht
  have h0 : 0 < z := by
    by_contra! hc
    have hz0 : z=0 := by omega
    simp [hz0] at ht
    omega
  have heq : 2*m=z*(z+1) := by nlinarith
  exact ⟨z,h0,by omega⟩

private theorem represents (n x y : ℕ) (hy : 0 < y) (hle : x^4+y*Nat.totient y < n)
    (hs : IsSquare (8*(n-(x^4+y*Nat.totient y))+1)) :
    ∃ z : ℕ, 0<z ∧ x^4+Nat.totient (y^2)+z*(z+1)/2=n := by
  obtain ⟨z,hz,he⟩ := square_to_tri _ (by omega) hs
  refine ⟨z,hz,?_⟩
  rw [totient_sq _ hy, he]
  omega

def H1 : Prop :=
  ∀ n : ℕ, 1<n → n≤1000000 →
    0 < a n ∧ (a n = 1 → n ∈ ({2, 6, 20, 26, 40, 82, 89, 105, 305, 416, 470, 725, 6135,
      25430, 90285} : Finset ℕ))

def H2 : Prop := ∀ n : ℕ, 1000000<n →
  ∃ x y : ℕ, Even x ∧ 0<y ∧ x^4+y*Nat.totient y<n ∧
    IsSquare (8*(n-(x^4+y*Nat.totient y))+1)

def H3 : Prop := ∀ n : ℕ, 1000000<n →
  ∃ x y : ℕ, Odd x ∧ 0<y ∧ x^4+y*Nat.totient y<n ∧
    IsSquare (8*(n-(x^4+y*Nat.totient y))+1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a262982.main := by
  intro h1 h2 h3 n hn
  by_cases he : n≤1000000
  · exact h1 n hn he
  obtain ⟨x,y,hx,hy,hxy,hs⟩ := h2 n (by omega)
  obtain ⟨x',y',hx',hy',hxy',hs'⟩ := h3 n (by omega)
  obtain ⟨z,hz,hr⟩ := represents n x y hy hxy hs
  obtain ⟨z',hz',hr'⟩ := represents n x' y' hy' hxy' hs'
  let S := {p : ℕ×ℕ×ℕ | 0<p.2.1 ∧ 0<p.2.2 ∧
    p.1^4+Nat.totient (p.2.1^2)+p.2.2*(p.2.2+1)/2=n}
  have hfin : S.Finite := by
    apply Set.Finite.subset ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic n)))
    rintro ⟨i,j,k⟩ hi
    simp only [S,Set.mem_ofPred_eq] at hi
    obtain ⟨hj,hk,heq⟩ := hi
    rw [totient_sq j hj] at heq
    have hj' : j≤j*Nat.totient j := by
      have hp := Nat.totient_pos.mpr hj
      nlinarith
    have hi' := Nat.le_self_pow (by decide : 4≠0) i
    have hk' := tri_bound k
    simp only [Set.mem_prod,Set.mem_Iic]
    omega
  have hne : (x,y,z) ≠ (x',y',z') := by
    intro h
    have heq : x=x' := congrArg Prod.fst h
    exact (Nat.not_even_iff_odd.mpr hx') (heq ▸ hx)
  have hcard : 1<S.ncard := (Set.one_lt_ncard hfin).mpr
    ⟨(x,y,z),⟨hy,hz,hr⟩,(x',y',z'),⟨hy',hz',hr'⟩,hne⟩
  change 1<a n at hcard
  exact ⟨by omega, fun h => (by omega : False).elim⟩

end OMA.R_oeis_a262982_R2
