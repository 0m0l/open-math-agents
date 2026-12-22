import OMAReductions.R_oeis_a337828_R1

/-! The local order must divide the prime's predecessor and the
cofactor's predecessor as well as the original index minus one.
Remove prime factors outside 1 modulo 4, then separate the case
of two prime factors from the remaining squarefree composites. -/
namespace OMA.R_oeis_a337828_R1_H1_R1
open OMA.S_oeis_a337828

private def OldCondition (k p : ℕ) : Prop :=
  ∃ d : ℕ, d∣(k-1)/4 ∧ orderOf (3:ZMod p)=4*d

private def LocalCondition (k p : ℕ) : Prop :=
  ∃ d : ℕ, d∣(k-1)/4 ∧ d∣(k/p-1)/4 ∧ orderOf (3:ZMod p)=4*d

private theorem necessary {k p : ℕ} (prog : k%240=101) (hp : p.Prime) (div : p∣k)
    (old : OldCondition k p) : p%4=1 ∧ LocalCondition k p := by
  have pthree : p≠3 := by intro eq; rw [eq] at div; omega
  let : Fact p.Prime := ⟨hp⟩
  have nz : (3:ZMod p)≠0 := by
    intro h
    have dvd := (ZMod.natCast_eq_zero_iff 3 p).mp h
    exact pthree (((Nat.dvd_prime Nat.prime_three).mp dvd).resolve_left hp.ne_one)
  obtain ⟨d,hd,ord⟩ := old
  have pd := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at pd
  have four : 4∣p-1 := (Nat.dvd_mul_right 4 d).trans pd
  have ppos := hp.pos
  have p4 : p%4=1 := by omega
  let r := k/p
  have hk : p*r=k := Nat.mul_div_cancel' div
  have hx : (p-1)*r+r=k := by
    calc
      _ = (p-1+1)*r := by ring
      _ = k := by rw [Nat.sub_add_cancel (by omega : 1≤p),hk]
  have hd' : 4*d∣k-1 := by
    have hh := Nat.mul_dvd_mul_left 4 hd
    have eq : 4*((k-1)/4)=k-1 := by omega
    rwa [eq] at hh
  have hsub := Nat.dvd_sub hd' (dvd_mul_of_dvd_left pd r)
  have hr' : k-1-(p-1)*r=r-1 := by omega
  rw [hr'] at hsub
  obtain ⟨v,hv⟩ := hsub
  refine ⟨p4,d,hd,⟨v,?_⟩,ord⟩
  change (r-1)/4=d*v
  rw [hv,mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0<4)]

def H1 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → p%4=1 → q%4=1 →
  (p*q)%240=101 → Squarefree (p*q) → HalfCondition (p*q) →
  ¬LocalCondition (p*q) p ∨ ¬LocalCondition (p*q) q

def H2 : Prop := ∀ k : ℕ, k%240=101 → Squarefree k → ¬k.Prime →
  (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k=p*q) →
  (∀ p : ℕ, p.Prime → p∣k → p%4=1) → HalfCondition k →
  ∃ p : ℕ, p.Prime ∧ p∣k ∧ ¬LocalCondition k p

theorem main : H1 → H2 → OMA.R_oeis_a337828_R1.H1 := by
  intro first second k prog sq comp half
  classical
  by_cases all : ∀ p : ℕ, p.Prime → p∣k → p%4=1
  · by_cases two : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k=p*q
    · obtain ⟨p,q,hp,hq,rfl⟩ := two
      have pd : p∣p*q := Nat.dvd_mul_right _ _
      have qd : q∣p*q := Nat.dvd_mul_left _ _
      rcases first p q hp hq (all p hp pd) (all q hq qd) prog sq half with h|h
      · exact ⟨p,hp,pd,fun old => h (necessary prog hp pd old).2⟩
      · exact ⟨q,hq,qd,fun old => h (necessary prog hq qd old).2⟩
    · obtain ⟨p,hp,pd,h⟩ := second k prog sq comp two all half
      exact ⟨p,hp,pd,fun old => h (necessary prog hp pd old).2⟩
  · push Not at all
    obtain ⟨p,hp,pd,fail⟩ := all
    exact ⟨p,hp,pd,fun old => fail (necessary prog hp pd old).1⟩

end OMA.R_oeis_a337828_R1_H1_R1
