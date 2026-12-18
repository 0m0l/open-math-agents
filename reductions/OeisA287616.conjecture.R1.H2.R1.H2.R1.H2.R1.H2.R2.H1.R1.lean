import OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R2

/-! Odd representations scale by odd squares. Removing the square part of a norm
leaves residue 23 or 47 modulo 120. In the second class a single prime factor
of the scale returns the norm to residue 23. If the smaller norm is one of the
fourteen exceptions, a single prime or a product of two primes suffices to keep
its residue 23. Each exceptional norm is squarefree, so the new norm lies outside
the exceptional list. -/

-- Reduction OeisA287616.conjecture.R1.H2.R1.H2.R1.H2.R1.H2.R2.H1.R1 of step OeisA287616.conjecture.R1.H2.R1.H2.R1.H2.R1.H2.R2.H1
-- Credit: @rongou

namespace OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1

private lemma residue_classes {s d n : ℕ} (eq : s ^ 2 * d = 120 * n + 23) :
    s % 2 = 1 ∧ ((s ^ 2 % 120 = 1 ∧ d % 120 = 23) ∨
      (s ^ 2 % 120 = 49 ∧ d % 120 = 47)) := by
  have table : ∀ a b : Fin 120, (a.val ^ 2 * b.val) % 120 = 23 →
      a.val % 2 = 1 ∧ ((a.val ^ 2 % 120 = 1 ∧ b.val = 23) ∨
        (a.val ^ 2 % 120 = 49 ∧ b.val = 47)) := by decide +kernel
  have hsq : (s % 120) ^ 2 % 120 = s ^ 2 % 120 := (Nat.mod_modEq s 120).pow 2
  have hmul : ((s % 120) ^ 2 * (d % 120)) % 120 = (s ^ 2 * d) % 120 :=
    ((Nat.mod_modEq s 120).pow 2).mul (Nat.mod_modEq d 120)
  have h := table ⟨s % 120, by omega⟩ ⟨d % 120, by omega⟩ (by simp [hmul, eq])
  dsimp only at h
  rwa [show (s % 120) % 2 = s % 2 by omega, hsq] at h

private lemma all_square_residues_one (s : ℕ) :
    0 < s → (∀ p : ℕ, p.Prime → p ∣ s → p ^ 2 % 120 = 1) → s ^ 2 % 120 = 1 := by
  induction s using Nat.recOnMul with
  | zero => omega
  | one => intro _ _; decide
  | prime p hp => exact fun _ all => all p hp (dvd_refl p)
  | mul a b ia ib =>
    intro h all
    have ha : 0 < a := Nat.pos_of_mul_pos_right h
    have hb : 0 < b := Nat.pos_of_mul_pos_left h
    have ra := ia ha (fun p hp hpa => all p hp (hpa.trans (dvd_mul_right a b)))
    have rb := ib hb (fun p hp hpb => all p hp (hpb.trans (dvd_mul_left b a)))
    rw [mul_pow, Nat.mul_mod, ra, rb]

private lemma prime_square_not_one {s : ℕ} (hs : 0 < s) (hne : s^2%120 ≠ 1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ s ∧ p^2%120 ≠ 1 := by
  by_contra! h
  exact hne (all_square_residues_one s hs h)

private lemma neutral_factor {t v n : ℕ} (eq : t^2*v=120*n+23) (hv : v%120=23)
    (ht : 1 < t) : ∃ k r : ℕ, (k.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k=p*q) ∧
      1 < k ∧ k^2%120=1 ∧ t=k*r := by
  have ht1 : t^2%120=1 := by
    rcases (residue_classes eq).2 with h | h
    · exact h.1
    · omega
  obtain ⟨p,hp,u,hu⟩ := Nat.exists_prime_and_dvd (by omega : t ≠ 1)
  have eqp : p^2*(u^2*v)=120*n+23 := by rw [←eq,hu]; ring
  rcases (residue_classes eqp).2 with h | h
  · exact ⟨p,u,Or.inl hp,hp.one_lt,h.1,hu⟩
  · have hu0 : 0 < u := by
      by_contra! hz
      have hzero : u=0 := by omega
      rw [hzero, mul_zero] at hu
      omega
    have hu1 : u^2%120 ≠ 1 := by
      intro bad
      rw [hu,mul_pow,Nat.mul_mod,h.1,bad] at ht1
      contradiction
    obtain ⟨q,hq,hqu,hq1⟩ := prime_square_not_one hu0 hu1
    obtain ⟨r,hr⟩ := hqu
    have eqq : q^2*((p*r)^2*v)=120*n+23 := by rw [←eq,hu,hr]; ring
    have hq49 : q^2%120=49 := by
      rcases (residue_classes eqq).2 with hh | hh
      · exact False.elim (hq1 hh.1)
      · exact hh.1
    refine ⟨p*q,r,Or.inr ⟨p,q,hp,hq,rfl⟩,?_,?_,?_⟩
    · exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.mul_pos hp.pos hq.pos) (dvd_mul_right p q))
    · rw [mul_pow,Nat.mul_mod,h.1,hq49]
    · rw [hu,hr,Nat.mul_assoc]

private lemma exceptional_squarefree (e : ℕ)
    (he : e ∈ ([0, 1, 2, 6, 7, 9, 11, 16, 20, 84, 85, 86, 111, 294] : List ℕ)) :
    Squarefree (120*e+23) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private lemma scale_odd {t v N : ℕ} (eq : t ^ 2 * v = N) (odd : t % 2 = 1)
    (rep : ∃ a b c : ℤ, 135*a^2+5*b^2+27*c^2=(v:ℤ) ∧ a%2=1 ∧ b%2=1 ∧ c%2=1) :
    ∃ a b c : ℤ, 135*a^2+5*b^2+27*c^2=(N:ℤ) ∧ a%2=1 ∧ b%2=1 ∧ c%2=1 := by
  obtain ⟨a,b,c,hn,ha,hb,hc⟩ := rep
  have ht : (t : ℤ) % 2 = 1 := by exact_mod_cast odd
  have parity (x : ℤ) (hx : x % 2 = 1) : ((t : ℤ) * x) % 2 = 1 := by
    rw [Int.mul_emod, ht, hx]
    decide
  refine ⟨(t:ℤ)*a,(t:ℤ)*b,(t:ℤ)*c,?_,parity a ha, parity b hb, parity c hc⟩
  have he : (t : ℤ)^2 * (v : ℤ) = (N : ℤ) := by exact_mod_cast eq
  rw [← he, ← hn]
  ring

/-- Squarefree norms in the original residue class. -/
def H1 : Prop := ∀ d : ℕ, Squarefree d → d % 120 = 23 →
    d / 120 ∉ ([0, 1, 2, 6, 7, 9, 11, 16, 20, 84, 85, 86, 111, 294] : List ℕ) →
    ∃ a b c : ℤ, 135*a^2+5*b^2+27*c^2=(d:ℤ) ∧ a%2=1 ∧ b%2=1 ∧ c%2=1

/-- A single prime square changes the class of a squarefree kernel from 47 to 23. -/
def H2 : Prop := ∀ d p : ℕ, Squarefree d → d % 120 = 47 → p.Prime →
    (p^2*d) % 120 = 23 → (p^2*d)/120 ∉ ([0, 1, 2, 6, 7, 9, 11, 16, 20, 84, 85, 86, 111, 294] : List ℕ) →
    ∃ a b c : ℤ, 135*a^2+5*b^2+27*c^2=((p^2*d:ℕ):ℤ) ∧ a%2=1 ∧ b%2=1 ∧ c%2=1

/-- Within each exceptional square class only a prime or two-prime scale is needed. -/
def H3 : Prop := ∀ e ∈ ([0, 1, 2, 6, 7, 9, 11, 16, 20, 84, 85, 86, 111, 294] : List ℕ), ∀ k : ℕ,
    (k.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ k=p*q) → k^2%120=1 →
    (k^2*(120*e+23))/120 ∉ ([0, 1, 2, 6, 7, 9, 11, 16, 20, 84, 85, 86, 111, 294] : List ℕ) →
    ∃ a b c : ℤ, 135*a^2+5*b^2+27*c^2=((k^2*(120*e+23):ℕ):ℤ) ∧ a%2=1 ∧ b%2=1 ∧ c%2=1

theorem main : H1 → H2 → H3 → OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro squarefree_case prime_case exceptional n hn _
  let represented (v : ℕ) : Prop :=
    ∃ a b c : ℤ, 135*a^2+5*b^2+27*c^2=(v:ℤ) ∧ a%2=1 ∧ b%2=1 ∧ c%2=1
  have lift_rep (t v : ℕ) (eq : t^2*v=120*n+23) (hv : v%120=23)
      (small : v/120 ∉ ([0, 1, 2, 6, 7, 9, 11, 16, 20, 84, 85, 86, 111, 294] : List ℕ) → represented v) :
      represented (120*n+23) := by
    by_cases he : v/120 ∈ ([0, 1, 2, 6, 7, 9, 11, 16, 20, 84, 85, 86, 111, 294] : List ℕ)
    · have hv' : 120*(v/120)+23=v := by omega
      have ht : 1 < t := by
        by_contra! ht'
        rcases (by omega : t=0 ∨ t=1) with ht0 | ht1
        · simp [ht0] at eq
        · have ev : v=120*n+23 := by simpa [ht1] using eq
          have same : v/120=n := by omega
          exact hn (same ▸ he)
      obtain ⟨k,r,hk,hklarge,hk1,hr⟩ := neutral_factor eq hv ht
      have hmod : (k^2*v)%120=23 := by rw [Nat.mul_mod,hk1,hv]
      have not_exc : (k^2*v)/120 ∉ ([0, 1, 2, 6, 7, 9, 11, 16, 20, 84, 85, 86, 111, 294] : List ℕ) := by
        intro bad
        have sf := exceptional_squarefree _ bad
        have hid : 120*((k^2*v)/120)+23=k^2*v := by omega
        rw [hid] at sf
        have uk := sf k (by simp [sq])
        exact (ne_of_gt hklarge) (Nat.isUnit_iff.mp uk)
      have not_exc' : (k^2*(120*(v/120)+23))/120 ∉ ([0, 1, 2, 6, 7, 9, 11, 16, 20, 84, 85, 86, 111, 294] : List ℕ) := by rwa [hv']
      have hx := exceptional (v/120) he k hk hk1 not_exc'
      rw [hv'] at hx
      have eqr : r^2*(k^2*v)=120*n+23 := by rw [←eq,hr]; ring
      exact scale_odd eqr (residue_classes eqr).1 hx
    · exact scale_odd eq (residue_classes eq).1 (small he)
  obtain ⟨d,s,eq,hd⟩ := Nat.sq_mul_squarefree (120*n+23)
  have ans : represented (120*n+23) := by
    rcases (residue_classes eq).2 with ⟨_, hd23⟩ | ⟨hs49, hd47⟩
    · exact lift_rep s d eq hd23 (squarefree_case d hd hd23)
    · have hs : 0 < s := by by_contra! hz; have := Nat.eq_zero_of_le_zero hz; simp_all
      obtain ⟨p,hp,⟨t,ht⟩,hp1⟩ := prime_square_not_one hs (by omega : s^2%120 ≠ 1)
      have eqp : p^2*(t^2*d)=120*n+23 := by rw [← eq,ht]; ring
      have hpt : p^2%120=49 := by
        rcases (residue_classes eqp).2 with h | h
        · exact False.elim (hp1 h.1)
        · exact h.1
      have hv : (p^2*d)%120=23 := by rw [Nat.mul_mod,hpt,hd47]
      have eqt : t^2*(p^2*d)=120*n+23 := by rw [←eqp]; ring
      exact lift_rep t (p^2*d) eqt hv (prime_case d p hd hd47 hp hv)
  simpa [represented] using ans

end OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1
