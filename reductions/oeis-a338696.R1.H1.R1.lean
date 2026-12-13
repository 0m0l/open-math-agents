import OMAReductions.R_oeis_a338696_R1

/-! Certify the next 32 even inputs, then complete the square in 3z²+2z and recover z by choosing the sign of the norm coordinate. -/
namespace OMA.R_oeis_a338696_R1_H1_R1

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

private theorem finiteBlock {k : ℕ} (lo : 31≤k) (hi : k≤62) : 0<a (2*k) := by
  interval_cases k
  · exact counted (x:=2) (y:=7) (z:=1) (by decide)
  · exact counted (x:=0) (y:=8) (z:=0) (by decide)
  · exact counted (x:=0) (y:=1) (z:=-5) (by decide)
  · exact counted (x:=2) (y:=2) (z:=4) (by decide)
  · exact counted (x:=0) (y:=7) (z:=-3) (by decide)
  · exact counted (x:=0) (y:=4) (z:=4) (by decide)
  · exact counted (x:=0) (y:=3) (z:=-5) (by decide)
  · exact counted (x:=0) (y:=6) (z:=-4) (by decide)
  · exact counted (x:=2) (y:=7) (z:=-3) (by decide)
  · exact counted (x:=0) (y:=8) (z:=2) (by decide)
  · exact counted (x:=0) (y:=7) (z:=3) (by decide)
  · exact counted (x:=2) (y:=6) (z:=-4) (by decide)
  · exact counted (x:=0) (y:=1) (z:=5) (by decide)
  · exact counted (x:=2) (y:=8) (z:=2) (by decide)
  · exact counted (x:=0) (y:=5) (z:=-5) (by decide)
  · exact counted (x:=0) (y:=6) (z:=4) (by decide)
  · exact counted (x:=0) (y:=3) (z:=5) (by decide)
  · exact counted (x:=0) (y:=0) (z:=-6) (by decide)
  · exact counted (x:=1) (y:=1) (z:=-6) (by decide)
  · exact counted (x:=0) (y:=2) (z:=-6) (by decide)
  · exact counted (x:=0) (y:=9) (z:=-3) (by decide)
  · exact counted (x:=0) (y:=8) (z:=-4) (by decide)
  · exact counted (x:=1) (y:=3) (z:=-6) (by decide)
  · exact counted (x:=0) (y:=10) (z:=-2) (by decide)
  · exact counted (x:=0) (y:=5) (z:=5) (by decide)
  · exact counted (x:=0) (y:=4) (z:=-6) (by decide)
  · exact counted (x:=0) (y:=7) (z:=-5) (by decide)
  · exact counted (x:=0) (y:=10) (z:=2) (by decide)
  · exact counted (x:=2) (y:=5) (z:=5) (by decide)
  · exact counted (x:=0) (y:=0) (z:=6) (by decide)
  · exact counted (x:=0) (y:=11) (z:=-1) (by decide)
  · exact counted (x:=0) (y:=2) (z:=6) (by decide)

private theorem lift_norm {n x y : ℕ} {s : ℤ}
    (eq : 3*(x:ℤ)^3+3*(y:ℤ)^2+s^2=3*(n:ℤ)+1) : 0<a n := by
  have hm : s^2%3=1 := by omega
  have h0 : s%3≠0 := by
    intro j
    rw [pow_two,Int.mul_emod,j] at hm
    norm_num at hm
  let w := if s%3=1 then s else -s
  have wmod : w%3=1 := by
    dsimp [w]
    split <;> omega
  have wsq : w^2=s^2 := by
    dsimp [w]
    split <;> ring
  let z : ℤ := (w-1)/3
  have we : w=3*z+1 := by dsimp [z]; omega
  rw [we] at wsq
  apply counted (n:=n) (x:=x) (y:=y) (z:=z)
  nlinarith

private def NormWitness (n : ℕ) : Prop := ∃ (x y : ℕ) (s : ℤ),
  3*(x:ℤ)^3+3*(y:ℤ)^2+s^2=3*(n:ℤ)+1

def H1 : Prop := ∀ n : ℕ, 125≤n → Even n → n%3=0 → NormWitness n

def H2 : Prop := ∀ n : ℕ, 125≤n → Even n → n%3≠0 → NormWitness n

theorem main : H1 → H2 → OMA.R_oeis_a338696_R1.H1 := by
  intro first second n lo even
  by_cases h : n≤124
  · have eq : 2*(n/2)=n := by obtain ⟨k,hk⟩ := even; omega
    exact eq ▸ finiteBlock (k:=n/2) (by omega) (by omega)
  by_cases three : n%3=0
  · obtain ⟨x,y,s,eq⟩ := first n (by omega) even three
    exact lift_norm eq
  · obtain ⟨x,y,s,eq⟩ := second n (by omega) even three
    exact lift_norm eq

end OMA.R_oeis_a338696_R1_H1_R1
