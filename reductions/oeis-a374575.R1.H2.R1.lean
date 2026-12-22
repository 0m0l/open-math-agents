import OMAReductions.R_oeis_a374575_R1

/-! A prime candidate fills an internal hole or extends an already complete
prime support. In the first case no smaller value can fill the hole. In the
second case a smaller unused prime can replace it unless that prime divides
the preceding term. -/

namespace OMA.R_oeis_a374575_R1_H2_R1

open OMA.S_oeis_a374575 (rad terms)
open OMA.R_oeis_a374575_R1 (terms_length' terms_pos)
open Finset

private theorem factors_of_rad (a : ℕ) : (rad a).primeFactors = a.primeFactors :=
  Nat.primeFactors_prod_primeFactors a

private theorem factors_at_ceiling {a k m : ℕ} (ha : a ≠ 0) (hk : k ≠ 0)
    (h : rad (a*k) = primorial m) :
    a.primeFactors ∪ k.primeFactors = Nat.primesLE m := by
  rw [← Nat.primeFactors_mul ha hk, ← factors_of_rad, h, primeFactors_primorial]

private theorem prime_at_ceiling {a q m : ℕ} (ha : a ≠ 0) (hq : q.Prime)
    (h : rad (a*q) = primorial m) :
    a.primeFactors ∪ {q} = Nat.primesLE m := by
  simpa only [hq.primeFactors] using factors_at_ceiling ha hq.ne_zero h

/-- Every prime below an eligible prime already occurs in the preceding pair. -/
theorem smaller_factor {a p q m : ℕ} (ha : a ≠ 0)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (h : rad (a*q) = primorial m) :
    p ∈ a.primeFactors := by
  have hs := prime_at_ceiling ha hq h
  have hqm : q ≤ m := (Nat.mem_primesLE.mp (hs ▸ mem_union_right _ (mem_singleton_self q))).1
  have hpm : p ∈ Nat.primesLE m := Nat.mem_primesLE.mpr ⟨hpq.le.trans hqm,hp⟩
  rcases mem_union.mp (hs.symm ▸ hpm) with hp' | hp'
  · exact hp'
  · exact (hpq.ne (mem_singleton.mp hp')).elim

/-- An internal missing prime must divide every legal completion. -/
theorem no_smaller_completion {a q k m r : ℕ}
    (ha : a ≠ 0) (hq : q.Prime) (hk : 0 < k) (hqA : q ∉ a.primeFactors)
    (hrA : r ∈ a.primeFactors) (hqr : q < r) (hkM : rad (a*k) = primorial m) :
    q ≤ k := by
  have hs := factors_at_ceiling ha hk.ne' hkM
  have hrM : r ≤ m := (Nat.mem_primesLE.mp (hs ▸ mem_union_left _ hrA)).1
  have hqM := Nat.mem_primesLE.mpr ⟨hqr.le.trans hrM,hq⟩
  exact Nat.le_of_mem_primeFactors ((mem_union.mp (hs.symm ▸ hqM)).resolve_left hqA)

/-- The preceding pair already has primorial radical unless the candidate
prime fills a hole below a larger factor of the pair. -/
theorem complete_support {a q m : ℕ} (ha : a ≠ 0) (hq : q.Prime)
    (hM : rad (a*q) = primorial m)
    (h : q ∈ a.primeFactors ∨ ∀ r ∈ a.primeFactors, r ≤ q) :
    ∃ m', rad a = primorial m' := by
  have hs := prime_at_ceiling ha hq hM
  by_cases hqA : q ∈ a.primeFactors
  · refine ⟨m, ?_⟩
    have hs' : a.primeFactors = Nat.primesLE m := by
      rwa [union_eq_left.mpr (singleton_subset_iff.mpr hqA)] at hs
    simp [rad, hs', primorial_eq_prod_primesLE]
  · have haQ := h.resolve_left hqA
    have he : a.primeFactors = Nat.primesLE (q-1) := by
      ext r
      constructor
      · intro hr
        have hrq := haQ r hr
        have hrne : r ≠ q := fun h => hqA (h ▸ hr)
        exact Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_of_mem_primeFactors hr⟩
      · intro hr
        obtain ⟨hrq,hrp⟩ := Nat.mem_primesLE.mp hr
        have hlt : r < q := by have := hq.pos; omega
        exact smaller_factor ha hrp hq hlt hM
    exact ⟨q-1, by simp [rad, he, primorial_eq_prod_primesLE]⟩

private theorem same_rad_of_subset {a k : ℕ} (ha : a ≠ 0) (hk : 0 < k)
    (hs : k.primeFactors ⊆ a.primeFactors) : rad (a*k) = rad a := by
  simp [rad, Nat.primeFactors_mul ha hk.ne', union_eq_left.mpr hs]

private theorem support_of_smaller {a k q m : ℕ} (ha : a ≠ 0) (hq : q.Prime)
    (hkq : k < q) (hM : rad (a*q) = primorial m) : k.primeFactors ⊆ a.primeFactors := by
  intro p hp
  exact smaller_factor ha (Nat.prime_of_mem_primeFactors hp) hq
    ((Nat.le_of_mem_primeFactors hp).trans_lt hkq) hM

private theorem pair_pos (i : ℕ) :
    0 < (terms i).getD ((terms i).length - 2) 0 ∧
    0 < (terms i).getD ((terms i).length - 1) 0 := by
  have h : 2 ≤ (terms i).length := by rw [terms_length']; omega
  constructor
  · rw [List.getD_eq_getElem _ _ (by omega)]
    exact terms_pos i _ (List.getElem_mem _)
  · rw [List.getD_eq_getElem _ _ (by omega)]
    exact terms_pos i _ (List.getElem_mem _)

/-- In the complete-support case, a smaller pending prime dividing the
preceding term needs a fresh smooth blocker coprime to that term. -/
def H1 : Prop := ∀ i p q : ℕ,
  let L := terms i
  let u := L.getD (L.length-2) 0
  let v := L.getD (L.length-1) 0
  p.Prime → q.Prime → p < q → p ∉ L → q ∉ L → p ∣ v →
  v.Coprime q → (∃ m, rad (u*v*q) = primorial m) →
  (∃ m, rad (u*v) = primorial m) →
  ∃ k : ℕ, k < q ∧ 0 < k ∧ k ∉ L ∧ v.Coprime k ∧
    k.primeFactors ⊆ (u*v).primeFactors

/-- An eligible prime filling an internal hole cannot have a smaller
prime still absent. -/
def H2 : Prop := ∀ i q : ℕ,
  let L := terms i
  let u := L.getD (L.length-2) 0
  let v := L.getD (L.length-1) 0
  q.Prime → q ∉ L → v.Coprime q → (∃ m, rad (u*v*q) = primorial m) →
  q ∉ (u*v).primeFactors → (∃ r ∈ (u*v).primeFactors, q < r) →
  ∀ p : ℕ, p.Prime → p < q → p ∈ L

theorem main : H1 → H2 → OMA.R_oeis_a374575_R1.H2 := by
  intro hblock hholes i p q hp hq hpq hpL hqL hqV hqM
  obtain ⟨hu,hv⟩ := pair_pos i
  let L := terms i
  let u := L.getD (L.length-2) 0
  let v := L.getD (L.length-1) 0
  have ha : u*v ≠ 0 := Nat.mul_ne_zero hu.ne' hv.ne'
  obtain ⟨mq, hmq⟩ := hqM
  by_cases hhole : q ∉ (u*v).primeFactors ∧ ∃ r ∈ (u*v).primeFactors, q < r
  · exact (hpL (hholes i q hq hqL hqV ⟨mq,hmq⟩ hhole.1 hhole.2 p hp hpq)).elim
  have hcases : q ∈ (u*v).primeFactors ∨ ∀ r ∈ (u*v).primeFactors, r ≤ q := by
    by_contra! hbad
    exact hhole hbad
  obtain ⟨mv, hmv⟩ := complete_support ha hq hmq hcases
  by_cases hpV : p ∣ v
  · obtain ⟨k,hkq,hk0,hkL,hkV,hks⟩ := hblock i p q hp hq hpq hpL hqL hpV hqV ⟨mq,hmq⟩ ⟨mv,hmv⟩
    exact ⟨k,hkq,hk0,hkL,hkV,mv,(same_rad_of_subset ha hk0 hks).trans hmv⟩
  · have hps := smaller_factor ha hp hq hpq hmq
    have hs : p.primeFactors ⊆ (u*v).primeFactors := by
      simpa only [hp.primeFactors, singleton_subset_iff] using hps
    exact ⟨p,hpq,hp.pos,hpL,(hp.coprime_iff_not_dvd.mpr hpV).symm,
      mv,(same_rad_of_subset ha hp.pos hs).trans hmv⟩

/-- Both cases are necessary for the original blocker property. -/
theorem necessary :
    OMA.R_oeis_a374575_R1.H2 → H1 ∧ H2 := by
  intro block
  constructor
  · intro i p q
    dsimp only
    intro hp hq hpq hpL hqL _ hqV hqM _
    obtain ⟨hu,hv⟩ := pair_pos i
    obtain ⟨m,hm⟩ := hqM
    obtain ⟨k,hkq,hk0,hkL,hkV,_⟩ := block i p q hp hq hpq hpL hqL hqV ⟨m,hm⟩
    exact ⟨k,hkq,hk0,hkL,hkV,support_of_smaller (Nat.mul_ne_zero hu.ne' hv.ne') hq hkq hm⟩
  · intro i q
    dsimp only
    intro hq hqL hqV hqM hqA hlarge p hp hpq
    by_contra hpL
    obtain ⟨r,hrA,hqr⟩ := hlarge
    obtain ⟨hu,hv⟩ := pair_pos i
    obtain ⟨k,hkq,hk0,_,_,m,hm⟩ := block i p q hp hq hpq hpL hqL hqV hqM
    exact (not_le_of_gt hkq) (no_smaller_completion
      (Nat.mul_ne_zero hu.ne' hv.ne') hq hk0 hqA hrA hqr hm)

end OMA.R_oeis_a374575_R1_H2_R1
