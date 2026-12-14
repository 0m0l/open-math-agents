import OMAReductions.R_oeis_a389789_R1

/-! Add five certified midpoint offsets and the two smallest prime summands. The remaining even sums ask for an opposite-parity midpoint. -/
namespace OMA.R_oeis_a389789_R1_H2_R1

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
  ¬(n-4).Prime ∧ ¬(n-6).Prime ∧ ¬(n-9).Prime ∧
    (∀ i : Fin 5, ¬(n-shift i).Prime) ∧ ¬Good (n-2) ∧ ¬Good (n-3)

def H1 : Prop := ∀ n : ℕ, 426<n → Uncovered n → n%2=0 →
  ∃ t : ℕ, Good t ∧ (n-t).Prime ∧ t%2=1

def H2 : Prop := ∀ n : ℕ, 426<n → Uncovered n → n%2=1 →
  ∃ t : ℕ, Good t ∧ (n-t).Prime ∧ t%2=0

theorem main : H1 → H2 → OMA.R_oeis_a389789_R1.H2 := by
  intro even odd n large four six nine
  have fromMidpoint (t : ℕ) (good : Good t) (p : (n-t).Prime) :
      ∃ p : ℕ, p.Prime ∧
        let k := n-p
        0 < Nat.count Nat.Prime (k+1) ∧
        2*n = 2*p + prime (Nat.count Nat.Prime (k+1)) + sInf {r : ℕ | r.Prime ∧ k+1≤r} := by
    have pos := p.two_le
    obtain ⟨count, eq⟩ := good
    refine ⟨n-t,p,?_⟩
    rw [show n-(n-t)=t by omega]
    exact ⟨count,by omega⟩
  by_cases hit : ∃ i : Fin 5, (n-shift i).Prime
  · obtain ⟨i,hi⟩ := hit
    exact fromMidpoint _ (fixed i) hi
  by_cases two : Good (n-2)
  · exact fromMidpoint _ two (by rw [show n-(n-2)=2 by omega]; decide)
  by_cases three : Good (n-3)
  · exact fromMidpoint _ three (by rw [show n-(n-3)=3 by omega]; decide)
  have hard : Uncovered n := ⟨four,six,nine,fun i hp => hit ⟨i,hp⟩,two,three⟩
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · obtain ⟨t,good,hp,_⟩ := even n large hard h
    exact fromMidpoint t good hp
  · obtain ⟨t,good,hp,_⟩ := odd n large hard h
    exact fromMidpoint t good hp

end OMA.R_oeis_a389789_R1_H2_R1
