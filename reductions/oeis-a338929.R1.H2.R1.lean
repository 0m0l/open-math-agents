import OMAReductions.R_oeis_a338929_R1

/-!
Extend the prime indices of @GearoidDC (desk note #970039) to indices
d*q for any fixed d supported on 2 and 3. Only q needs to be prime.
All sufficiently large q share a single witness for the divisor 12*d.
H1 is local admissibility. H2 asks for one successful family.
-/
namespace OMA.R_oeis_a338929_R1_H2_R1
open OMA.S_oeis_a338929 OMA.R_oeis_a338929_R1

theorem necessary_triple {n : ℕ} (hn : 0 < n) (hp : Nat.Prime (12*n+1))
    (h : ¬ IsTerm (12*n+1)) : Nat.Prime (12*n+1) ∧ Nat.Prime (6*n+1) ∧
      (Nat.Prime (4*n+1) ∨ Nat.Prime (8*n+1)) := by
  refine ⟨hp,?_,?_⟩
  · have := necessary hp (by omega) h
    rwa [show (12*n+1+1)/2 = 6*n+1 by omega] at this
  obtain ⟨q,pq,lt,dq⟩ := (omit_iff hp (by omega)).mp h 3 Nat.prime_three (by omega)
  rw [show (12*n+1-1)/3 = 4*n by omega] at dq
  obtain ⟨t,ht⟩ := dq
  have t3 : t < 3 := by
    by_contra! h
    have := Nat.mul_le_mul_left (4*n) h
    omega
  interval_cases t
  · rw [mul_zero] at ht
    have := pq.one_lt
    omega
  · left
    rw [mul_one] at ht
    rwa [show 4*n+1 = q by omega]
  · right
    rwa [show 8*n+1 = q by omega]


theorem eventually_iff (d : ℕ) (hd : 0 < d)
    (smooth : ∀ r : ℕ, r.Prime → r ∣ d → r = 2 ∨ r = 3) :
    ∃ B : ℕ, ∀ q : ℕ, B < q → q.Prime →
      (Nat.Prime (12*(d*q)+1) ∧ ¬ IsTerm (12*(d*q)+1) ↔
      Nat.Prime (12*(d*q)+1) ∧ Nat.Prime (6*(d*q)+1) ∧
        (Nat.Prime (4*(d*q)+1) ∨ Nat.Prime (8*(d*q)+1))) := by
  obtain ⟨w,pw,hw,modw⟩ := Nat.exists_prime_gt_modEq_one 3 (show 12*d ≠ 0 by positivity)
  refine ⟨w,fun q hq pq => ?_⟩
  have large := Nat.le_mul_of_pos_left q hd
  refine ⟨fun h => necessary_triple (by omega) h.1 h.2,?_⟩
  rintro ⟨hp,hf,hs⟩
  refine ⟨hp,(omit_iff hp (by omega)).mpr ?_⟩
  intro r pr dv
  rw [Nat.add_sub_cancel] at dv ⊢
  rcases pr.dvd_mul.mp dv with h|h
  · have cases : r = 2 ∨ r = 3 := by
      rw [show 12 = 2*(2*3) by decide] at h
      have := pr.ne_one
      rw [pr.dvd_mul,pr.dvd_mul,Nat.dvd_prime Nat.prime_two,Nat.dvd_prime Nat.prime_three] at h
      grind
    rcases cases with rfl|rfl
    · exact ⟨_,hf,by omega,by rw [show 12*(d*q)/2 = 6*(d*q) by omega,Nat.add_sub_cancel]⟩
    rw [show 12*(d*q)/3 = 4*(d*q) by omega]
    rcases hs with s|s
    · exact ⟨_,s,by omega,by simp⟩
    exact ⟨_,s,by omega,⟨2,by omega⟩⟩
  rcases pr.dvd_mul.mp h with hr|hr
  · rcases smooth r pr hr with rfl|rfl
    · exact ⟨_,hf,by omega,by rw [show 12*(d*q)/2 = 6*(d*q) by omega,Nat.add_sub_cancel]⟩
    rw [show 12*(d*q)/3 = 4*(d*q) by omega]
    rcases hs with s|s
    · exact ⟨_,s,by omega,by simp⟩
    exact ⟨_,s,by omega,⟨2,by omega⟩⟩
  have eq := ((Nat.dvd_prime pq).mp hr).resolve_left pr.ne_one
  subst r
  rw [← mul_assoc,Nat.mul_div_cancel _ pq.pos]
  exact ⟨w,pw,by rw [mul_assoc]; omega,(Nat.modEq_iff_dvd' (by omega : 1 ≤ w)).mp modw.symm⟩

def H1 : Prop := ∀ d a : ℕ, 0 < d → (a = 4 ∨ a = 8) →
  ∀ p : ℕ, p.Prime → ∃ q : ℕ, ¬ p ∣ q * (12*(d*q)+1) * (6*(d*q)+1) * (a*(d*q)+1)

def H2 : Prop := ∃ d a : ℕ, 0 < d ∧ (a = 4 ∨ a = 8) ∧
  (∀ r : ℕ, r.Prime → r ∣ d → r = 2 ∨ r = 3) ∧
  ((∀ p : ℕ, p.Prime → ∃ q : ℕ, ¬ p ∣ q * (12*(d*q)+1) * (6*(d*q)+1) * (a*(d*q)+1)) →
    ∀ B : ℕ, ∃ q > B, Nat.Prime q ∧ Nat.Prime (12*(d*q)+1) ∧
      Nat.Prime (6*(d*q)+1) ∧ Nat.Prime (a*(d*q)+1))

theorem main : H1 → H2 → OMA.R_oeis_a338929_R1.H2 := by
  intro localTest family
  obtain ⟨d,a,hd,ha,sm,h⟩ := family
  obtain ⟨B,hB⟩ := eventually_iff d hd sm
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨q,hq,pq,p,hf,hs⟩ := h (localTest d a hd ha) (max B N)
  have := Nat.le_mul_of_pos_left q hd
  have om := ((hB q (by omega) pq).mpr ⟨p,hf,by rcases ha with rfl|rfl; exact Or.inl hs; exact Or.inr hs⟩).2
  exact ⟨_,⟨p,(omit_iff p (by omega)).mp om⟩,by omega⟩

end OMA.R_oeis_a338929_R1_H2_R1
