import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1_H2_R1
import Mathlib

/-! A pointwise divisor construction at offset 19. Mixing a nontrivial
cube root of unity with any non-cubic factor gives an unweighted solution.
Only the 32 explicit residue pairs in the small table are needed. -/
namespace Sierpinski.MixedCubic

def pick (v : Nat) (flag : Bool) : Nat := if flag then v else 1

def coefficient (i : Fin 12) : Nat :=
  match i.val%3 with | 0 => 1 | 1 => 2 | _ => 4

def useC (i : Fin 12) : Bool := [3,4,5,9,10,11].contains i.val
def useA (i : Fin 12) : Bool := [6,7,8,9,10,11].contains i.val

def entry (c a : Nat) (i : Fin 12) : Nat :=
  coefficient i * (pick c (useC i) * pick a (useA i))

private theorem pick_dvd (c : Nat) (b : Bool) : pick c b∣c := by
  cases b with
  | false => exact Nat.one_dvd _
  | true => exact Nat.dvd_refl _

private theorem coefficients : ∀ i : Fin 12, coefficient i∣4 := by decide +kernel

theorem entry_dvd (c a : Nat) (i : Fin 12) : entry c a i∣4*(c*a) :=
  Nat.mul_dvd_mul (coefficients i) (Nat.mul_dvd_mul (pick_dvd c _) (pick_dvd a _))

private theorem mul_mod_same {u v w z : Nat}
    (hu : u%19=v%19) (hw : w%19=z%19) : (u*w)%19=(v*z)%19 := by
  calc
    (u*w)%19 = (u%19*(w%19))%19 := Nat.mul_mod _ _ _
    _ = (v%19*(z%19))%19 := by rw [hu,hw]
    _ = (v*z)%19 := (Nat.mul_mod _ _ _).symm

private theorem pick_mod (z : Nat) (b : Bool) : pick z b%19=pick (z%19) b%19 := by
  cases b <;> simp [pick]

private theorem entry_mod (c a : Nat) (i : Fin 12) :
    entry c a i%19=entry (c%19) (a%19) i%19 :=
  mul_mod_same rfl (mul_mod_same (pick_mod c _) (pick_mod a _))

set_option maxRecDepth 5000 in
private theorem pairs : ∀ c a : Fin 19, (c.val=7 ∨ c.val=11) →
    (a.val≠1 ∧ a.val≠7 ∧ a.val≠11) →
    ∃ i j : Fin 12, (entry c.val a.val i+entry c.val a.val j)%19=0 := by
  decide +kernel

/-- The two positive-denominator divisors can already be taken in 4ca. -/
theorem mixed_opposite (c a : Nat) (hc : c%19=7 ∨ c%19=11)
    (ha : a%19≠1 ∧ a%19≠7 ∧ a%19≠11) :
    ∃ u v : Nat, u∣4*(c*a) ∧ v∣4*(c*a) ∧ 19∣u+v := by
  obtain ⟨i,j,he⟩ := pairs ⟨c%19,Nat.mod_lt _ (by decide)⟩
    ⟨a%19,Nat.mod_lt _ (by decide)⟩ hc ha
  refine ⟨entry c a i,entry c a j,entry_dvd _ _ _,entry_dvd _ _ _,Nat.dvd_of_mod_eq_zero ?_⟩
  calc
    (entry c a i+entry c a j)%19 =
      (entry c a i%19+entry c a j%19)%19 := Nat.add_mod _ _ _
    _ = (entry (c%19) (a%19) i%19+entry (c%19) (a%19) j%19)%19 := by
      rw [entry_mod c a i,entry_mod c a j]
    _ = (entry (c%19) (a%19) i+entry (c%19) (a%19) j)%19 := (Nat.add_mod _ _ _).symm
    _ = 0 := he

/-- Every positive denominator in the base class has the literal registered
bounded-divisor witness as soon as its shifted integer has these two factors. -/
theorem registered_witness {p c a : Nat} (hbase : p%20=1) (hp : 10≤p)
    (hca : c*a ∣ (p+19)/20) (hc : c%19=7 ∨ c%19=11)
    (ha : a%19≠1 ∧ a%19≠7 ∧ a%19≠11) :
    ∃ x : Nat, p<5*x ∧ 5*x≤3*p ∧ ∃ u v : Nat, u∣x ∧ v∣x ∧
      ((5*x-p)∣u+v ∨ (5*x-p)∣u+p*v) := by
  let n := (p+19)/20
  have he : p+19=20*n := by dsimp [n]; omega
  have h19 : 5*(4*n)-p=19 := by omega
  obtain ⟨u,v,hu,hv,hs⟩ := mixed_opposite c a hc ha
  have hprod : 4*(c*a)∣4*n := Nat.mul_dvd_mul_left 4 hca
  exact ⟨4*n,by omega,by omega,u,v,Nat.dvd_trans hu hprod,Nat.dvd_trans hv hprod,
    Or.inl (h19.symm ▸ hs)⟩

end Sierpinski.MixedCubic

theorem OMA.solution : OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1_H2_R1.H1 := by
  intro p c a base low divides cubic other
  exact Sierpinski.MixedCubic.registered_witness base low divides cubic other
