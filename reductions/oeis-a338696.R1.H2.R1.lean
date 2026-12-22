import OMAReductions.R_oeis_a338696_R1

/-! Certify the next 32 odd inputs and remove z = -1, 0 or 1. For remaining inputs congruent to three modulo four, search only odd cube roots. -/
namespace OMA.R_oeis_a338696_R1_H2_R1

open OMA.S_oeis_a338696 (a)

private theorem counted {n x y : ℕ} {z : ℤ}
    (eq : (x:ℤ)^3+(y:ℤ)^2+z*(3*z+2)=(n:ℤ)) : 0<a n := by
  have cz : 0≤z*(z+1) := by
    by_cases h : 0≤z
    · exact mul_nonneg h (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have xbound : (x:ℤ)^2≤(x:ℤ)^3 := by
    by_cases h : x=0
    · simp [h]
    · have hx : (1:ℤ)≤x := by exact_mod_cast (show 1≤x by omega)
      nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg (x:ℤ))]
  have xs : x≤n.sqrt := Nat.le_sqrt.mpr (by
    rw [← pow_two]
    exact_mod_cast (show (x:ℤ)^2≤n by nlinarith [sq_nonneg (y:ℤ),sq_nonneg z]))
  have ys : y≤n.sqrt := Nat.le_sqrt.mpr (by
    rw [← pow_two]
    exact_mod_cast (show (y:ℤ)^2≤n by nlinarith [sq_nonneg (x:ℤ),sq_nonneg z]))
  have zs : z.natAbs≤n.sqrt := Nat.le_sqrt.mpr (by
    have bz : z^2≤(n:ℤ) := by nlinarith [sq_nonneg (x:ℤ),sq_nonneg (y:ℤ)]
    have bz' : ((z.natAbs:ℕ):ℤ)^2≤(n:ℤ) := by
      rw [Int.natCast_natAbs,sq_abs]
      exact bz
    rw [← pow_two]
    exact_mod_cast bz')
  have za : |z|≤(n.sqrt:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast zs
  obtain ⟨zl,zu⟩ := abs_le.mp za
  let k : ℕ := (z+n.sqrt).toNat
  have e : (k:ℤ) = z+n.sqrt := Int.toNat_of_nonneg (by omega)
  have kr : k<2*n.sqrt+1 := by omega
  unfold a
  apply Finset.card_pos.mpr
  refine ⟨(x,y,z),Finset.mem_filter.mpr ⟨?_,eq⟩⟩
  apply Finset.mem_product.mpr
  refine ⟨Finset.mem_range.mpr (show x<n.sqrt+1 by omega),Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (show y<n.sqrt+1 by omega),Finset.mem_image.mpr
      ⟨k,Finset.mem_range.mpr kr,by change (k:ℤ)-(n.sqrt:ℤ)=z; omega⟩⟩⟩

private theorem finiteBlock {k : ℕ} (lo : 30≤k) (hi : k≤61) : 0<a (2*k+1) := by
  interval_cases k
  · exact counted (x:=1) (y:=2) (z:=4) (by decide)
  · exact counted (x:=3) (y:=6) (z:=0) (by decide)
  · exact counted (x:=0) (y:=0) (z:=-5) (by decide)
  · exact counted (x:=1) (y:=1) (z:=-5) (by decide)
  · exact counted (x:=0) (y:=2) (z:=-5) (by decide)
  · exact counted (x:=1) (y:=7) (z:=-3) (by decide)
  · exact counted (x:=1) (y:=4) (z:=4) (by decide)
  · exact counted (x:=1) (y:=3) (z:=-5) (by decide)
  · exact counted (x:=1) (y:=6) (z:=-4) (by decide)
  · exact counted (x:=3) (y:=6) (z:=2) (by decide)
  · exact counted (x:=0) (y:=4) (z:=-5) (by decide)
  · exact counted (x:=1) (y:=7) (z:=3) (by decide)
  · exact counted (x:=0) (y:=0) (z:=5) (by decide)
  · exact counted (x:=1) (y:=1) (z:=5) (by decide)
  · exact counted (x:=0) (y:=2) (z:=5) (by decide)
  · exact counted (x:=1) (y:=5) (z:=-5) (by decide)
  · exact counted (x:=1) (y:=6) (z:=4) (by decide)
  · exact counted (x:=1) (y:=3) (z:=5) (by decide)
  · exact counted (x:=0) (y:=1) (z:=-6) (by decide)
  · exact counted (x:=3) (y:=4) (z:=4) (by decide)
  · exact counted (x:=0) (y:=4) (z:=5) (by decide)
  · exact counted (x:=1) (y:=9) (z:=-3) (by decide)
  · exact counted (x:=0) (y:=3) (z:=-6) (by decide)
  · exact counted (x:=3) (y:=8) (z:=2) (by decide)
  · exact counted (x:=1) (y:=10) (z:=-2) (by decide)
  · exact counted (x:=1) (y:=5) (z:=5) (by decide)
  · exact counted (x:=1) (y:=4) (z:=-6) (by decide)
  · exact counted (x:=1) (y:=7) (z:=-5) (by decide)
  · exact counted (x:=1) (y:=10) (z:=2) (by decide)
  · exact counted (x:=3) (y:=6) (z:=4) (by decide)
  · exact counted (x:=0) (y:=1) (z:=6) (by decide)
  · exact counted (x:=1) (y:=11) (z:=-1) (by decide)

private def SmallZ (n : ℕ) : Prop := ∃ x y : ℕ, ∃ z : ℤ,
  -1≤z ∧ z≤1 ∧ (x:ℤ)^3+(y:ℤ)^2+z*(3*z+2)=(n:ℤ)

private def OuterZ (n : ℕ) (x y : ℕ) (z : ℤ) : Prop :=
  (z≤-2 ∨ 2≤z) ∧ (x:ℤ)^3+(y:ℤ)^2+z*(3*z+2)=(n:ℤ)

def H1 : Prop := ∀ n : ℕ, 125≤n → n%4=1 → ¬SmallZ n →
  ∃ (x y : ℕ) (z : ℤ), OuterZ n x y z

def H2 : Prop := ∀ n : ℕ, 125≤n → n%4=3 → ¬SmallZ n →
  ∃ (x y : ℕ) (z : ℤ), Odd x ∧ OuterZ n x y z

theorem main : H1 → H2 → OMA.R_oeis_a338696_R1.H2 := by
  intro first second n lo odd
  have odd' : n%2=1 := Nat.odd_iff.mp odd
  by_cases h : n≤123
  · have eq : 2*(n/2)+1=n := by omega
    exact eq ▸ finiteBlock (k:=n/2) (by omega) (by omega)
  by_cases quick : SmallZ n
  · obtain ⟨x,y,z,_,_,eq⟩ := quick
    exact counted eq
  by_cases h4 : n%4=1
  · obtain ⟨x,y,z,_,eq⟩ := first n (by omega) h4 quick
    exact counted eq
  · obtain ⟨x,y,z,_,_,eq⟩ := second n (by omega) (by omega) quick
    exact counted eq

end OMA.R_oeis_a338696_R1_H2_R1
