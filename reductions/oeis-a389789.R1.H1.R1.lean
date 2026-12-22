import OMAReductions.R_oeis_a389789_R1

/-! Add five certified midpoint offsets and the summands 3 and 5. The remaining odd sums are formulated as a prime search over consecutive-prime midpoints. -/
namespace OMA.R_oeis_a389789_R1_H1_R1

open OMA.S_oeis_a389789 (prime)

private def Good (t : ℕ) : Prop :=
  0 < Nat.count Nat.Prime (t+1) ∧
    prime (Nat.count Nat.Prime (t+1)) +
      sInf {r : ℕ | r.Prime ∧ t+1 ≤ r} = 2*t

private theorem verified_pair {t q r : ℕ} (qp : q.Prime) (rp : r.Prime)
    (left : Nat.count Nat.Prime (t+1) = Nat.count Nat.Prime q+1)
    (right : Nat.count Nat.Prime (t+1) = Nat.count Nat.Prime r)
    (sum : q+r=2*t) : Good t := by
  unfold Good
  refine ⟨by omega,?_⟩
  have hq : prime (Nat.count Nat.Prime (t+1)) = q := by
    rw [left,prime,Nat.add_sub_cancel]
    exact Nat.nth_count qp
  have hr : sInf {r : ℕ | r.Prime ∧ t+1 ≤ r} = r := by
    rw [← Nat.nth_count_eq_sInf, right]
    exact Nat.nth_count rp
  rwa [hq,hr]

private def shift (i : Fin 5) : ℕ := ([12,15,18,21,26] : List ℕ)[i.val]?.getD 0

private theorem fixed (i : Fin 5) : Good (shift i) := by
  fin_cases i
  · exact verified_pair (q:=11) (r:=13) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide)
  · exact verified_pair (q:=13) (r:=17) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide)
  · exact verified_pair (q:=17) (r:=19) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide)
  · exact verified_pair (q:=19) (r:=23) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide)
  · exact verified_pair (q:=23) (r:=29) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide)

private def Uncovered (n : ℕ) : Prop :=
  ¬(2*n-7).Prime ∧ ¬(2*n-11).Prime ∧ ¬(2*n-17).Prime ∧
    (∀ i : Fin 5, ¬(2*n+1-2*shift i).Prime) ∧ ¬Good (n-1) ∧ ¬Good (n-2)

def H1 : Prop := ∀ n : ℕ, 4<n → Uncovered n → n%3=1 →
  ∃ t : ℕ, Good t ∧ (2*n+1-2*t).Prime ∧ (t%3=1 ∨ t%3=2)

def H2 : Prop := ∀ n : ℕ, 4<n → Uncovered n → n%3≠1 →
  ∃ t : ℕ, Good t ∧ (2*n+1-2*t).Prime

theorem main : H1 → H2 → OMA.R_oeis_a389789_R1.H1 := by
  intro multiple other n large seven eleven seventeen
  have fromMidpoint (t : ℕ) (good : Good t) (p : (2*n+1-2*t).Prime) :
      ∃ p : ℕ, p.Prime ∧
        let k := (2*n+1-p)/2
        0 < Nat.count Nat.Prime (k+1) ∧
        2*n+1 = p + prime (Nat.count Nat.Prime (k+1)) + sInf {r : ℕ | r.Prime ∧ k+1≤r} := by
    have pos := p.two_le
    obtain ⟨count, eq⟩ := good
    refine ⟨2*n+1-2*t,p,?_⟩
    rw [show (2*n+1-(2*n+1-2*t))/2=t by omega]
    exact ⟨count,by omega⟩
  by_cases hit : ∃ i : Fin 5, (2*n+1-2*shift i).Prime
  · obtain ⟨i,hi⟩ := hit
    exact fromMidpoint _ (fixed i) hi
  by_cases three : Good (n-1)
  · exact fromMidpoint _ three (by rw [show 2*n+1-2*(n-1)=3 by omega]; decide)
  by_cases five : Good (n-2)
  · exact fromMidpoint _ five (by rw [show 2*n+1-2*(n-2)=5 by omega]; decide)
  have hard : Uncovered n := ⟨seven,eleven,seventeen,fun i hp => hit ⟨i,hp⟩,three,five⟩
  by_cases h : n%3=1
  · obtain ⟨t,good,hp,_⟩ := multiple n large hard h
    exact fromMidpoint t good hp
  · obtain ⟨t,good,hp⟩ := other n large hard h
    exact fromMidpoint t good hp

end OMA.R_oeis_a389789_R1_H1_R1
