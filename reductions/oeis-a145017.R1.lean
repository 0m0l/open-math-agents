import OMAStatements.S_oeis_a145017

/-!
Two successful multipliers of size at most k belong to the same square
class once p exceeds 64*k^3. To hit a prescribed multiplier, rotate a
prime sum of squares by its representation. The analytic input in H3
is a narrow sector statement at each nonnegative rational slope.
-/

namespace OMA.R_oeis_a145017_R1

open OMA.S_oeis_a145017

def H1 : Prop :=
  ∀ k s p : ℕ, p.Prime → 64*k^3 < p → s ≤ k →
    IsSquare (r (k*p)) → IsSquare (r (s*p)) → IsSquare (k*s)

def H2 : Prop :=
  ∀ a b c d : ℕ, 0 < a → b*c ≤ a*d → (a*d-b*c)^4 ≤ c^2+d^2 →
    IsSquare (r ((a^2+b^2)*(c^2+d^2)))

def H3 : Prop :=
  ∀ a b N : ℕ, 0 < a → ∃ c d : ℕ,
    N < c^2+d^2 ∧ (c^2+d^2).Prime ∧ (c^2+d^2)%4 = 1 ∧
    b*c ≤ a*d ∧ (a*d-b*c)^4 ≤ c^2+d^2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a145017.main := by
  intro rigid rot sector n _
  have hit (k : ℕ) (hk : 0 < k)
      (h : IsSquare (r k)) (N : ℕ) :
      ∃ p : ℕ, N < p ∧ p.Prime ∧ p%4 = 1 ∧ IsSquare (r (k*p)) := by
    obtain ⟨b,hb⟩ := h.exists_sq
    unfold r at hb
    have he : k.sqrt^2 + b^2 = k := by
      have le := Nat.sqrt_le k
      rw [← pow_two] at le
      omega
    obtain ⟨c,d,hN,hp,hm,hl,hu⟩ := sector k.sqrt b N (Nat.sqrt_pos.mpr hk)
    refine ⟨_,hN,hp,hm,?_⟩
    have hh := rot k.sqrt b c d (Nat.sqrt_pos.mpr hk) hl hu
    rwa [he] at hh
  have inf : (Set.ofPred (fun k : ℕ => Squarefree k ∧ IsSquare (r k))).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨p,hN,hp,_,hr⟩ := hit 1 (by decide)
      (by exact ⟨0,by decide⟩) N
    rw [one_mul] at hr
    exact ⟨p,⟨hp.prime.squarefree,hr⟩,hN⟩
  have h : Squarefree (a n) ∧ IsSquare (r (a n)) := Nat.nth_mem_of_infinite inf (n-1)
  have hk := Nat.pos_of_ne_zero h.1.ne_zero
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨p,hp',hp,hm,hr⟩ := hit (a n) hk h.2 (N+64*(a n)^3)
  refine ⟨p,⟨hp,hm,?_,hr⟩,by omega⟩
  intro s hs hs'
  obtain ⟨hs0,hs1⟩ := Finset.mem_Ico.mp hs
  obtain ⟨t,ht⟩ := (rigid (a n) s p hp (by omega) hs1.le hr hs').exists_sq
  have dv : a n ∣ t^2 := ⟨s,ht.symm⟩
  obtain ⟨w,rfl⟩ := h.1.isRadical 2 t dv
  have he : s = a n*w^2 := Nat.eq_of_mul_eq_mul_left hk (by rw [ht]; ring)
  exact hs1.not_ge (Nat.le_of_dvd hs0 ⟨_,he⟩)

end OMA.R_oeis_a145017_R1
