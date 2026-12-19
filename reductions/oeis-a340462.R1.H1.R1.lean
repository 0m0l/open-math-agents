import OMAReductions.R_oeis_a340462_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-! The simultaneous square tests rule out three of the seven hypotenuse
    parameter classes. The four remaining classes separate into two systems. -/
namespace OMA.R_oeis_a340462_R1_H1_R1

private theorem modSeven :
    ∀ t m n a b : ZMod 7,
      m^2+n^2=(24*t+1)*(12*t+1) →
      a*a=16*m*n+1 → b*b=8*(m^2-n^2)+1 →
      t=0 ∨ t=1 ∨ t=5 ∨ t=6 ∨ (m=0 ∧ n=0) := by
  decide +kernel

private theorem classes {t : ℕ} {m n : ℤ}
    (cop : Int.gcd m n=1)
    (normEq : m^2+n^2=(24*(t:ℤ)+1)*(12*t+1))
    (evenLeg : IsSquare (16*m*n+1)) (oddLeg : IsSquare (8*(m^2-n^2)+1)) :
    t%7=0 ∨ t%7=1 ∨ t%7=5 ∨ t%7=6 := by
  obtain ⟨a,ha⟩ := evenLeg
  obtain ⟨b,hb⟩ := oddLeg
  have nh := congrArg (fun z : ℤ => (z : ZMod 7)) normEq
  have ah := congrArg (fun z : ℤ => (z : ZMod 7)) ha.symm
  have bh := congrArg (fun z : ℤ => (z : ZMod 7)) hb.symm
  push_cast at nh ah bh
  have h := modSeven t (m : ZMod 7) (n : ZMod 7) a b nh ah bh
  rcases h with h0|h1|h5|h6|⟨hm,hn⟩
  · exact Or.inl (by simpa using (ZMod.natCast_eq_natCast_iff' t 0 7).mp h0)
  · exact Or.inr (Or.inl (by simpa using (ZMod.natCast_eq_natCast_iff' t 1 7).mp h1))
  · exact Or.inr (Or.inr (Or.inl (by simpa using (ZMod.natCast_eq_natCast_iff' t 5 7).mp h5)))
  · exact Or.inr (Or.inr (Or.inr (by simpa using (ZMod.natCast_eq_natCast_iff' t 6 7).mp h6)))
  · have d : 7 ∣ Int.gcd m n := Int.dvd_gcd
      ((ZMod.intCast_zmod_eq_zero_iff_dvd m 7).mp hm)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd n 7).mp hn)
    rw [cop] at d
    norm_num at d

def H1 : Prop := ∀ t : ℕ, (t%7=0 ∨ t%7=1) →
  ∀ m n : ℤ, 0<n → n<m → Int.gcd m n=1 → 2 ∣ m → 3 ∣ n → n%2=1 →
  m^2+n^2=(24*(t:ℤ)+1)*(12*t+1) →
  IsSquare (16*m*n+1) → ¬ IsSquare (8*(m^2-n^2)+1)

def H2 : Prop := ∀ t : ℕ, (t%7=5 ∨ t%7=6) →
  ∀ m n : ℤ, 0<n → n<m → Int.gcd m n=1 → 2 ∣ m → 3 ∣ n → n%2=1 →
  m^2+n^2=(24*(t:ℤ)+1)*(12*t+1) →
  IsSquare (16*m*n+1) → ¬ IsSquare (8*(m^2-n^2)+1)

theorem main : H1 → H2 → OMA.R_oeis_a340462_R1.H1 := by
  intro h1 h2 t m n pn mn cp em dn on hyp evenLeg oddLeg
  rcases classes cp hyp evenLeg oddLeg with a|b|c|d
  · exact h1 t (Or.inl a) m n pn mn cp em dn on hyp evenLeg oddLeg
  · exact h1 t (Or.inr b) m n pn mn cp em dn on hyp evenLeg oddLeg
  · exact h2 t (Or.inl c) m n pn mn cp em dn on hyp evenLeg oddLeg
  · exact h2 t (Or.inr d) m n pn mn cp em dn on hyp evenLeg oddLeg

end OMA.R_oeis_a340462_R1_H1_R1
