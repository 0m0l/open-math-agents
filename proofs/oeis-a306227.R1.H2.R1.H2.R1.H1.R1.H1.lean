import OMAReductions.R_oeis_a306227_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace QuarticBits
/-- Balanced union of sets encoded by bit positions. -/
def marks (f : Nat → Nat) : Nat → Nat → Nat
  | 0, s => f s
  | d+1, s => marks f d s ||| marks f d (s+2^d)

def pronics (d : Nat) := marks (fun y => 1 <<< (y*(y+1))) d 0
def reps (d : Nat) :=
  let base := pronics d
  marks (fun u => base <<< (u*u)) d 0
def good (d : Nat) := reps d ^^^ (reps d &&& pronics d)
def shifted (d k : Nat) :=
  let v := good d
  v ||| marks (fun x => (v ||| (v <<< 1)) <<< (x^4)) k 1
def mask (N : Nat) := (1 <<< N)-1

end QuarticBits
namespace QuarticBits
/-- Contiguous coverage of all bit positions from 351 through 2^20-1. -/
theorem coverage : ((shifted 10 5 ||| mask 351) &&& mask 1048576)=mask 1048576 := by
  decide +kernel
end QuarticBits
namespace QuarticBits
open Nat

theorem mem_marks {f : ℕ → ℕ} {d s n : ℕ} :
    (marks f d s).testBit n = true ↔ ∃ j, s≤j ∧ j<s+2^d ∧ (f j).testBit n=true := by
  induction d generalizing s with
  | zero =>
    simp only [marks,pow_zero]
    constructor
    · exact fun h => ⟨s,by omega,by omega,h⟩
    · rintro ⟨j,l,u,h⟩; rwa [show j=s by omega] at h
  | succ d ih =>
    rw [marks,Nat.testBit_or,Bool.or_eq_true,ih,ih,pow_succ]
    constructor
    · rintro (⟨j,l,u,h⟩|⟨j,l,u,h⟩) <;> exact ⟨j,by omega,by omega,h⟩
    · rintro ⟨j,l,u,h⟩
      by_cases small : j<s+2^d
      · exact Or.inl ⟨j,l,small,h⟩
      · exact Or.inr ⟨j,by omega,by omega,h⟩

theorem pronic_bit {d n : ℕ} : (pronics d).testBit n=true ↔
    ∃ t<2^d, n=t*(t+1) := by
  simp only [pronics,mem_marks,zero_le,true_and,zero_add,Nat.testBit_shiftLeft,
    Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero]
  constructor <;> rintro ⟨t,lt,h⟩ <;> exact ⟨t,lt,by omega⟩

theorem good_sound {d r : ℕ} (size : r<(2^d)^2) (bit : (good d).testBit r=true) :
    ¬IsSquare (4*r+1) ∧ ∀ p : ℕ, p.Prime → p%4=3 → Even ((4*r+1).factorization p) := by
  simp only [good,Nat.testBit_xor,Nat.testBit_and] at bit
  have yes : (reps d).testBit r=true := by revert bit; cases (reps d).testBit r <;> simp
  have no : (pronics d).testBit r=false := by revert bit; rw [yes]; cases (pronics d).testBit r <;> decide
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨t,ht|ht⟩ := Nat.even_or_odd' a
    · rw [ht,show 2*t*(2*t)=4*(t*t) by ring] at ha; omega
    · rw [ht] at ha
      have eq : r=t*(t+1) := by nlinarith only [ha]
      have lt : t<2^d := by
        by_contra! h
        nlinarith only [eq,size,Nat.pow_le_pow_left h 2,Nat.zero_le t]
      have yes' := (pronic_bit (d:=d)).mpr ⟨t,lt,eq⟩
      simp [no] at yes'
  · obtain ⟨u,_,_,hu⟩ := mem_marks.mp yes
    simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hu
    obtain ⟨t,_,ht⟩ := pronic_bit.mp hu.2
    have rr := Nat.sub_add_cancel hu.1
    rw [ht] at rr
    have two : ∃ a b : ℕ, 4*r+1=a^2+b^2 :=
      ⟨2*u,2*t+1,by nlinarith only [rr]⟩
    intro p hp h4
    by_cases dvd : p∣4*r+1
    · have h := Nat.eq_sq_add_sq_iff.mp two p (mem_primeFactors.mpr ⟨hp,dvd,by omega⟩) h4
      simpa [Nat.factorization_def,hp] using h
    · simp [Nat.factorization_eq_zero_of_not_dvd dvd]

theorem cover_sound {d k N n : ℕ} (lo : 350<n) (bound : n<N) (size : N≤(2^d)^2)
    (cert : ((shifted d k ||| mask 351) &&& mask N)=mask N) :
    (¬IsSquare (4*n+1) ∧ ∀ p : ℕ, p.Prime → p%4=3 → Even ((4*n+1).factorization p)) ∨
    ∃ w x r : ℕ, w≤1 ∧ w≤x ∧ 1≤x ∧ n=w+x^4+r ∧ ¬ IsSquare (4*r+1) ∧
      ∀ p : ℕ, p.Prime → p%4=3 → Even ((4*r+1).factorization p) := by
  have mask_eq (k : ℕ) : mask k=2^k-1 := by simp [mask,Nat.shiftLeft_eq]
  have atn := congrArg (fun v : ℕ => v.testBit n) cert
  simp only [mask_eq,Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow_sub_one,
    decide_eq_false (show ¬n<351 by omega),bound,decide_true,Bool.or_false,Bool.and_true] at atn
  rw [shifted,Nat.testBit_or,Bool.or_eq_true] at atn
  rcases atn with h|h
  · exact Or.inl (good_sound (by omega) h)
  obtain ⟨x,hx,_,bit⟩ := mem_marks.mp h
  simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_or,Bool.or_eq_true] at bit
  rcases bit with ⟨le,h|⟨pos,h⟩⟩
  · exact Or.inr ⟨0,x,n-x^4,by decide,by omega,hx,by omega,good_sound (by omega) h⟩
  · exact Or.inr ⟨1,x,n-x^4-1,by decide,hx,hx,by omega,good_sound (by omega) h⟩
end QuarticBits
namespace QuarticBits

/-- The exact complementary branch holds throughout 351 ≤ n < 2^20. -/
theorem finite_cover {n : ℕ} (lo : 350<n) (hi : n<1048576)
    (miss : ¬(¬IsSquare (4*n+1) ∧ ∀ p : ℕ, p.Prime → p%4=3 → Even ((4*n+1).factorization p))) :
    ∃ w x r : ℕ, w≤1 ∧ w≤x ∧ 1≤x ∧ n=w+x^4+r ∧ ¬ IsSquare (4*r+1) ∧
      ∀ p : ℕ, p.Prime → p%4=3 → Even ((4*r+1).factorization p) :=
  (cover_sound lo hi (by decide : 1048576≤(2^10)^2) coverage).resolve_left miss
end QuarticBits

/-- Complete finite bitset certificate by @Deldor14. -/
theorem OMA.solution : OMA.R_oeis_a306227_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n lo hi miss
  exact QuarticBits.finite_cover lo hi miss
