import OMAReductions.R_oeis_a254687_R1

/-! Write the prime pair as n-d and n+d. For an odd centre
the offset is even. Away from the two special witnesses involving
the prime three, reduction modulo three gives one class modulo six. -/
namespace OMA.R_oeis_a254687_R1_H2_R1

open OMA.S_oeis_a254687

private def Good (n d : ℕ) : Prop :=
  0<d ∧ d<n ∧ (n-d).Prime ∧ (n+d).Prime ∧ (2*d-1).Prime

private theorem positive {n d : ℕ} (h : Good n d) : 0<a n := by
  obtain ⟨pos,lt,p,q,r⟩ := h
  unfold a
  apply Finset.card_pos.mpr
  refine ⟨n-d,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),p,?_,?_,?_⟩⟩
  · omega
  · rwa [show 2*n-(n-d)=n+d by omega]
  · rwa [show 2*n-(n-d)-(n-d)-1=2*d-1 by omega]

private def Exceptional (n : ℕ) : Prop := Good n (n-3) ∨ Good n 2

private theorem noThree {p : ℕ} (prime : p.Prime) (large : 3<p) : p%3≠0 :=
  fun h => Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h) (by decide) large prime

private theorem residues (a b c e f : ℕ) (ha : a<3) (hb : b<3)
    (hc : 0<c ∧ c<3) (he : 0<e ∧ e<3) (hf : 0<f ∧ f<3)
    (hp : a=(c+b)%3) (hq : e=(a+b)%3) (hr : (f+1)%3=(b+b)%3) :
    (a=0 ∧ b=1) ∨ (a≠0 ∧ b=0) := by
  interval_cases a <;> interval_cases b <;> omega

theorem offset_wheel {n d : ℕ} (large : 150<n) (odd : Odd n)
    (g : Good n d) (regular : ¬ Exceptional n) :
    (n%3=0 ∧ d%6=4) ∨ (n%3≠0 ∧ d%6=0) := by
  obtain ⟨pos,lt,p,q,r⟩ := g
  have hg : Good n d := ⟨pos,lt,p,q,r⟩
  have pGt : 3<n-d := by
    have low := p.two_le
    by_contra! h
    rcases (show n-d=2 ∨ n-d=3 by omega) with h2 | h3
    · rcases q.eq_two_or_odd with h | h
      · omega
      · omega
    · have eq : d=n-3 := by omega
      exact regular (Or.inl (eq ▸ hg))
  have rGt : 3<2*d-1 := by
    have low := r.two_le
    by_contra! h
    have eq : d=2 := by omega
    exact regular (Or.inr (eq ▸ hg))
  have pmod := noThree p pGt
  have qmod := noThree q (by omega)
  have rmod := noThree r rGt
  have pOdd : (n-d)%2=1 := by
    rcases p.eq_two_or_odd with h | h <;> omega
  have parity : d%2=0 := by
    obtain ⟨j,hj⟩ := odd
    omega
  have addP : n%3 = ((n-d)%3+d%3)%3 := by
    calc
      n%3 = ((n-d)+d)%3 := by rw [Nat.sub_add_cancel (by omega)]
      _ = _ := Nat.add_mod _ _ _
  have addQ : (n+d)%3 = (n%3+d%3)%3 := Nat.add_mod _ _ _
  have addR : ((2*d-1)%3+1)%3 = (d%3+d%3)%3 := by
    calc
      ((2*d-1)%3+1)%3 = ((2*d-1)+1)%3 := by
        simpa using (Nat.add_mod (2*d-1) 1 3).symm
      _ = (d+d)%3 := by rw [show (2*d-1)+1=d+d by omega]
      _ = _ := Nat.add_mod _ _ _
  have small (x : ℕ) : x%3<3 := Nat.mod_lt x (by decide)
  have dResidue := residues (n%3) (d%3) ((n-d)%3) ((n+d)%3) ((2*d-1)%3)
    (small n) (small d) ⟨Nat.pos_of_ne_zero pmod, small _⟩
    ⟨Nat.pos_of_ne_zero qmod, small _⟩ ⟨Nat.pos_of_ne_zero rmod, small _⟩ addP addQ addR
  have modTwo : (d%6)%2=d%2 := Nat.mod_mod_of_dvd d (by decide)
  have modThree : (d%6)%3=d%3 := Nat.mod_mod_of_dvd d (by decide)
  rcases dResidue with ⟨hz, hd⟩ | ⟨hz, hd⟩
  · left
    exact ⟨hz, by omega⟩
  · right
    exact ⟨hz, by omega⟩

set_option maxRecDepth 10000 in
private theorem finite {n : ℕ} (lo : 150<n) (hi : n≤164) (odd : Odd n) : 0<a n := by
  obtain ⟨j,hj⟩ := odd
  have cases : n=151 ∨ n=153 ∨ n=155 ∨ n=157 ∨ n=159 ∨ n=161 ∨ n=163 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact positive (d:=12) (by unfold Good; decide +kernel)
  · exact positive (d:=4) (by unfold Good; decide +kernel)
  · exact positive (d:=24) (by unfold Good; decide +kernel)
  · exact positive (d:=6) (by unfold Good; decide +kernel)
  · exact positive (d:=22) (by unfold Good; decide +kernel)
  · exact positive (d:=12) (by unfold Good; decide +kernel)
  · exact positive (d:=36) (by unfold Good; decide +kernel)

def H1 : Prop := ∀ n : ℕ, 164<n → Odd n → ¬ Exceptional n → n%3=0 →
  ∃ j : ℕ, Good n (6*j+4)
def H2 : Prop := ∀ n : ℕ, 164<n → Odd n → ¬ Exceptional n → n%3≠0 →
  ∃ j : ℕ, Good n (6*j)

theorem main : H1 → H2 → OMA.R_oeis_a254687_R1.H2 := by
  intro zero other n lo odd
  by_cases small : n≤164
  · exact finite lo small odd
  by_cases special : Exceptional n
  · rcases special with h | h <;> exact positive h
  by_cases residue : n%3=0
  · obtain ⟨j,h⟩ := zero n (by omega) odd special residue
    exact positive h
  · obtain ⟨j,h⟩ := other n (by omega) odd special residue
    exact positive h

end OMA.R_oeis_a254687_R1_H2_R1
