import OMAReductions.R_oeis_a270559_R1
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reducing the quartic witness search to the factorization of the residual

For r = n - x⁴ - x³, write 8r+1 = a²+2b². The coordinates have opposite
parities, so |a| = 2z+1 and |b| = 2y. Excluding z=0 removes exactly four
signed pairs when r is a positive square, and none otherwise.

H1 is the classical representation count by the form of discriminant -8.
The ATLAS formalization gives the divisor-sum version as
SumSquares.x2_add_two_sq_count and tabulates each prime-power factor:
https://deicyde.github.io/atlas-lean/roadmap/NumberTheory/quadratic-forms-sums-of-squares/sums-of-squares/representations-by-x-2y/

H2 asks only for a quartic shift satisfying the corresponding prime-exponent
conditions. Zhi-Wei Sun posed the original conjecture, OEIS A270559.
-/

namespace OMA.R_oeis_a270559_R1_H2_R3

private theorem decode {a b : ℤ} {r : ℕ} (eq : a^2+2*b^2=(8*r+1:ℕ)) :
    ∃ y z : ℕ, a.natAbs=2*z+1 ∧ b.natAbs=2*y ∧ r=y^2+z*(z+1)/2 := by
  have nat : a.natAbs^2+2*b.natAbs^2=8*r+1 := by
    exact_mod_cast (by simpa only [Int.natCast_natAbs,sq_abs] using eq :
      (a.natAbs:ℤ)^2+2*(b.natAbs:ℤ)^2=(8*r+1:ℕ))
  have table : ∀ i j : Fin 8, (i.val^2+2*j.val^2)%8=1 → i.val%2=1 ∧ j.val%2=0 := by decide
  let i : Fin 8 := ⟨a.natAbs%8,Nat.mod_lt _ (by decide)⟩
  let j : Fin 8 := ⟨b.natAbs%8,Nat.mod_lt _ (by decide)⟩
  have rem : i.val^2+2*j.val^2 ≡ a.natAbs^2+2*b.natAbs^2 [MOD 8] :=
    ((Nat.mod_modEq _ _).pow 2).add (((Nat.mod_modEq _ _).pow 2).mul_left 2)
  have par := table i j (by unfold Nat.ModEq at rem; rw [rem,nat]; omega)
  dsimp [i,j] at par
  let z := a.natAbs/2
  let y := b.natAbs/2
  have az : a.natAbs=2*z+1 := by dsimp [z]; omega
  have byy : b.natAbs=2*y := by dsimp [y]; omega
  refine ⟨y,z,az,byy,?_⟩
  rw [az,byy] at nat
  have tri := Nat.mul_div_cancel' (Nat.even_mul_succ_self z).two_dvd
  nlinarith only [nat,tri]

/-- The four independent sign choices are all the representations with z=0. -/
private theorem trivial_count_square {q : ℕ} (hq : 0<q) :
    Nat.card {v : ℤ×ℤ // v.1^2+2*v.2^2=(8*q^2+1:ℕ) ∧ v.1.natAbs=1} = 4 := by
  let d := 2*(q:ℤ)
  let S : Finset (ℤ×ℤ) := {(1,d),(1,-d),(-1,d),(-1,-d)}
  have dpos : 0<d := by dsimp [d];omega
  have cls (v : ℤ×ℤ) :
      (v.1^2+2*v.2^2=(8*q^2+1:ℕ) ∧ v.1.natAbs=1) ↔ v ∈ S := by
    obtain ⟨a,b⟩ := v
    change (a^2+2*b^2=(8*q^2+1:ℕ) ∧ a.natAbs=1) ↔ _
    constructor
    · rintro ⟨val,ha⟩
      have abs := Int.natAbs_eq_iff.mp ha
      have bsq : b^2=d^2 := by
        dsimp [d]
        push_cast at val
        rcases abs with h|h <;> rw [h] at val <;> norm_num at val <;> linarith
      obtain h|h := sq_eq_sq_iff_eq_or_eq_neg.mp bsq <;>
        rcases abs with rfl|rfl <;> rw [h] <;> simp [S]
    · intro h
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with h|h|h|h <;> cases h <;> dsimp [d] <;> push_cast <;>
        constructor <;> first | ring | decide
  rw [Nat.card_congr (Equiv.subtypeEquivRight cls),Nat.card_eq_fintype_card,Fintype.card_coe]
  simp [S,show d≠-d by omega]

private theorem positive_triangular_of_count {r : ℕ} (hr : 0<r) (P : ℕ) (pos : 0<P)
    (count : Nat.card {v : ℤ×ℤ // v.1^2+2*v.2^2=(8*r+1:ℕ)} = 2*P)
    (enough : IsSquare r → 3≤P) :
    ∃ y z : ℕ, 0<z ∧ r=y^2+z*(z+1)/2 := by
  by_contra! fail
  have trivial {a b : ℤ} (he : a^2+2*b^2=(8*r+1:ℕ)) : a.natAbs=1 ∧ IsSquare r := by
    obtain ⟨y,z,az,_,h⟩ := decode he
    have hz : z=0 := by
      by_contra! ne
      exact fail y z (by omega) h
    rw [hz] at az h
    exact ⟨by omega, (isSquare_iff_exists_sq _).mpr ⟨y,by simpa using h⟩⟩
  by_cases square : IsSquare r
  · have cardEq := Nat.card_congr (Equiv.subtypeEquivRight (fun v : ℤ×ℤ =>
        show (v.1^2+2*v.2^2=(8*r+1:ℕ)) ↔
          (v.1^2+2*v.2^2=(8*r+1:ℕ) ∧ v.1.natAbs=1) from
          ⟨fun h => ⟨h,(trivial h).1⟩,And.left⟩))
    obtain ⟨q,hq⟩ := (isSquare_iff_exists_sq _).mp square
    have qpos : 0<q := by
      by_contra! h
      have hz : q=0 := by omega
      simp [hq,hz] at hr
    have fact := trivial_count_square qpos
    rw [←hq] at fact
    have := enough square
    omega
  · let inst : IsEmpty {v : ℤ×ℤ // v.1^2+2*v.2^2=(8*r+1:ℕ)} :=
      ⟨fun v => square (trivial v.2).2⟩
    rw [Nat.card_of_isEmpty] at count
    omega

/-- Classical norm count when every inert prime occurs to an even exponent. -/
def H1 : Prop :=
  ∀ r : ℕ, 0 < r →
    let N := 8 * r + 1
    (∀ p ∈ N.primeFactors, (p % 8 = 5 ∨ p % 8 = 7) → Even (N.factorization p)) →
    Nat.card {v : ℤ × ℤ // v.1 ^ 2 + 2 * v.2 ^ 2 = (N : ℤ)} =
      2 * ∏ p ∈ N.primeFactors.filter (fun p => p % 8 = 1 ∨ p % 8 = 3), (N.factorization p + 1)

/-- Quartic shifts satisfying the exponent and multiplicity conditions. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ∃ x : ℤ, x ≠ 0 ∧ ∃ r : ℕ,
    0 < r ∧ (n : ℤ) = x ^ 4 + x ^ 3 + (r : ℤ) ∧
    let N := 8 * r + 1
    (∀ p ∈ N.primeFactors, (p % 8 = 5 ∨ p % 8 = 7) → Even (N.factorization p)) ∧
    (IsSquare r → 3 ≤ ∏ p ∈ N.primeFactors.filter (fun p => p % 8 = 1 ∨ p % 8 = 3),
      (N.factorization p + 1))

theorem main : H1 → H2 → OMA.R_oeis_a270559_R1.H2 := by
  intro hcount hshift n hn _
  obtain ⟨x,hx,r,hr,en,primes,many⟩ := hshift n hn
  have count := hcount r hr primes
  have pos : 0 < ∏ p ∈ (8*r+1).primeFactors.filter (fun p => p%8=1 ∨ p%8=3),
      ((8*r+1).factorization p+1) := Finset.prod_pos (fun _ _ => Nat.succ_pos _)
  obtain ⟨y,z,hz,eq⟩ := positive_triangular_of_count hr _ pos count many
  refine ⟨x,hx,y,z,hz,?_⟩
  rw [en,eq]
  push_cast
  ring

end OMA.R_oeis_a270559_R1_H2_R3
