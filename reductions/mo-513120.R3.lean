import OMAStatements.S_mo_513120
import Mathlib

/-!
# A collision between two smooth replies

Philip Weiss observed that every large prime move from a counterexample
requires a losing reply (MathOverflow 513120, see also R2).
Color each large move by its reply prime. If all the replies are 5-smooth,
two moves receive the same color. Their distinct endpoints have both an
ordinary gap and a small nonzero gap after scaling by consecutive integers.
The latter matters when the larger prime is close to n. These constraints
permit a linear forms argument in the smooth case. H4 remains open.
-/

namespace OMA.R_mo_513120_R3

open OMA.S_mo_513120

/-- A losing reply, recording the prime retained in the endpoint. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 3 ≤ (n.primeFactors.erase 2).card → losing n = true →
    ∀ p ∈ n.primeFactors.erase 2, 7 ≤ p →
    ∃ s w : ℕ, s.Prime ∧ s ≠ 2 ∧ s ∣ w ∧ 0 < w ∧ w+s+p = n ∧ losing w = true

/-- A two-color collision for an arbitrary relation on the endpoints. -/
def H2 : Prop :=
  ∀ (n : ℕ) (R : ℕ → Prop), 3 ≤ (n.primeFactors.erase 2).card →
    (∀ p ∈ n.primeFactors.erase 2, 7 ≤ p →
      ∃ s w : ℕ, (s = 3 ∨ s = 5) ∧ s ∣ w ∧ w+s+p = n ∧ R w) →
    ∃ p q s w v : ℕ, p.Prime ∧ q.Prime ∧ p ∣ n ∧ q ∣ n ∧ 7 ≤ q ∧ q < p ∧
      (s = 3 ∨ s = 5) ∧ s ∣ w ∧ s ∣ v ∧ w+s+p = n ∧ v+s+q = n ∧ R w ∧ R v

/-- Two simultaneous nonzero gaps, with q bounded by the cofactor. -/
def H3 : Prop :=
  ∀ n p q s w v : ℕ, p.Prime → q.Prime → p ∣ n → q ∣ n → 7 ≤ q → q < p →
    (s = 3 ∨ s = 5) → w+s+p = n → v+s+q = n →
    ∃ k : ℕ, n = p*k ∧ q ≤ k ∧ q*q < n ∧ w < v ∧ v-w < p ∧
      (k-1)*v < k*w ∧ k*w - (k-1)*v < k*q

/-- Exclude positions with a nonsmooth losing reply or a pair of smooth
losing replies passing the ordinary and rescaled gap tests. -/
def H4 : Prop :=
  ∀ n : ℕ, Even n → 3 ≤ (n.primeFactors.erase 2).card →
    ((∃ p s w r : ℕ, p ∈ n.primeFactors.erase 2 ∧ 7 ≤ p ∧ s.Prime ∧ s ≠ 2 ∧
       s ∣ w ∧ w+s+p = n ∧ losing w = true ∧ r ∈ w.primeFactors ∧ 7 ≤ r) ∨
     (∃ p q s w v k : ℕ, p.Prime ∧ q.Prime ∧ p ∣ n ∧ q ∣ n ∧ 7 ≤ q ∧ q < p ∧
       (s = 3 ∨ s = 5) ∧ s ∣ w ∧ s ∣ v ∧ w+s+p = n ∧ v+s+q = n ∧
       losing w = true ∧ losing v = true ∧
       (∀ r ∈ w.primeFactors, r < 7) ∧ (∀ r ∈ v.primeFactors, r < 7) ∧
       n = p*k ∧ q ≤ k ∧ q*q < n ∧ w < v ∧ v-w < p ∧
       (k-1)*v < k*w ∧ k*w - (k-1)*v < k*q)) → losing n = false

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_513120.main := by
  intro reply collide gap exclude n he hc
  cases h : losing n with
  | false => rfl
  | true =>
    rw [← h]
    apply exclude n he hc
    apply or_iff_not_imp_left.mpr
    intro no
    let R := fun w : ℕ => losing w = true ∧ ∀ r ∈ w.primeFactors, r < 7
    have witnesses : ∀ p ∈ n.primeFactors.erase 2, 7 ≤ p →
        ∃ s w : ℕ, (s = 3 ∨ s = 5) ∧ s ∣ w ∧ w+s+p = n ∧ R w := by
      intro p hp h7
      obtain ⟨s,w,hs,hs2,hd,hw,eq,hl⟩ := reply n he hc h p hp h7
      have sm : ∀ r ∈ w.primeFactors, r < 7 := fun r hr => lt_of_not_ge
        fun hge => no ⟨p,s,w,r,hp,h7,hs,hs2,hd,eq,hl,hr,hge⟩
      have lt := sm s (Nat.mem_primeFactors.mpr ⟨hs,hd,hw.ne'⟩)
      have choice : s = 3 ∨ s = 5 := by
        have lo := hs.two_le
        have odd := Nat.odd_iff.mp (hs.odd_of_ne_two hs2)
        omega
      exact ⟨s,w,choice,hd,eq,hl,sm⟩
    obtain ⟨p,q,s,w,v,hp,hq,dp,dq,h7,lt,hs,sw,sv,ew,ev,⟨lw,mw⟩,⟨lv,mv⟩⟩ :=
      collide n R hc witnesses
    obtain ⟨k,hk⟩ := gap n p q s w v hp hq dp dq h7 lt hs ew ev
    exact ⟨p,q,s,w,v,k,hp,hq,dp,dq,h7,lt,hs,sw,sv,ew,ev,lw,lv,mw,mv,hk⟩

end OMA.R_mo_513120_R3
