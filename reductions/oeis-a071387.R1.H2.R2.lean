import OMAReductions.R_oeis_a071387_R1

/-! Product criterion for a second totient preimage. Remove easy prime insertions and deletions for all primes, and lift disjoint alternatives across first powers. -/

-- Reduction oeis-a071387.R1.H2.R2 of step oeis-a071387.R1.H2
-- Credit: @minimumnz

namespace OMA.R_oeis_a071387_R1_H2_R2

open Nat Finset

lemma shape {u : ℕ} {S : Finset ℕ} (hu : 0 < u) (hS : ∀ p ∈ S, p.Prime)
    (hs : u.primeFactors ⊆ S) :
    0 < u * ∏ p ∈ S, p ∧ (u * ∏ p ∈ S, p).primeFactors = S ∧
      (u * ∏ p ∈ S, p).totient = u * ∏ p ∈ S, (p-1) := by
  have hpos : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (hS p hp).pos
  have he : (u * ∏ p ∈ S, p).primeFactors = S := by
    rw [primeFactors_mul hu.ne' hpos.ne',primeFactors_prod hS,union_eq_right.mpr hs]
  refine ⟨Nat.mul_pos hu hpos,he,?_⟩
  rw [totient_eq_div_primeFactors_mul,he,Nat.mul_div_cancel _ hpos]

lemma split_pos {x : ℕ} (hx : 0 < x) :
    ∃ u : ℕ, 0 < u ∧ u.primeFactors ⊆ x.primeFactors ∧ x = u * ∏ p ∈ x.primeFactors, p := by
  obtain ⟨u,h⟩ := prod_primeFactors_dvd x
  refine ⟨u, Nat.pos_of_ne_zero (by intro he;rw [he,mul_zero] at h;omega),?_,by rw [mul_comm];exact h⟩
  intro p hp
  obtain ⟨hpr,hd,_⟩ := mem_primeFactors.mp hp
  exact mem_primeFactors.mpr ⟨hpr,h ▸ dvd_mul_of_dvd_right hd _,hx.ne'⟩

lemma partner_iff {u : ℕ} {S : Finset ℕ} (hu : 0 < u) (hS : ∀ p ∈ S, p.Prime)
    (hs : u.primeFactors ⊆ S) :
    (∃ y : ℕ, 1 ≤ y ∧ y ≠ u * ∏ p ∈ S, p ∧
      y.totient = (u * ∏ p ∈ S, p).totient) ↔
    ∃ (T : Finset ℕ) (v : ℕ), T ≠ S ∧ (∀ p ∈ T, p.Prime) ∧ 0 < v ∧
      v.primeFactors ⊆ T ∧ v * (∏ p ∈ T, (p-1)) = u * ∏ p ∈ S, (p-1) := by
  obtain ⟨_,he,hφ⟩ := shape hu hS hs
  constructor
  · rintro ⟨y,hy,hne,hh⟩
    obtain ⟨v,hv,hsub,hyv⟩ := split_pos hy
    have hT : ∀ p ∈ y.primeFactors, p.Prime := fun _ hp => (mem_primeFactors.mp hp).1
    have eq := (shape hv hT hsub).2.2
    rw [← hyv,hh,hφ] at eq
    refine ⟨_,v,?_,hT,hv,hsub,eq.symm⟩
    intro h
    rw [h] at eq hyv
    have hp : 0 < ∏ p ∈ S, (p-1) := prod_pos fun p hp => Nat.sub_pos_of_lt (hS p hp).one_lt
    exact hne (by rw [hyv,Nat.mul_right_cancel hp eq.symm])
  · rintro ⟨T,v,hne,hT,hv,ht,hh⟩
    obtain ⟨hp,he',hφ'⟩ := shape hv hT ht
    refine ⟨_,hp,?_,by rw [hφ',hφ,hh]⟩
    intro h
    exact hne (by rw [← he',h,he])
open Nat Finset

lemma closed {u : ℕ} {S : Finset ℕ} (hu : 0 < u) (hS : ∀ p ∈ S, p.Prime)
    (hs : u.primeFactors ⊆ S)
    (uniq : ∀ (T : Finset ℕ) (v : ℕ), (∀ p ∈ T, p.Prime) → 0 < v →
      v.primeFactors ⊆ T → v * (∏ p ∈ T, (p-1)) = u * ∏ p ∈ S, (p-1) → T = S) :
    (∀ p : ℕ, p.Prime → p-1 ∣ u → p ∈ u.primeFactors) ∧
    (∀ p ∈ S \ u.primeFactors, ¬ (p-1).primeFactors ⊆ S) := by
  have remove (p : ℕ) (hp : p ∈ S \ u.primeFactors)
      (hm : (p-1).primeFactors ⊆ S) : False := by
    obtain ⟨h,hn⟩ := mem_sdiff.mp hp
    have h1 := (hS p h).one_lt
    have hpos : 0 < p-1 := by omega
    have he : S.erase p = S := by
      apply uniq _ (u*(p-1)) (fun q hq => hS q (mem_of_mem_erase hq)) (Nat.mul_pos hu hpos)
      · rw [primeFactors_mul hu.ne' hpos.ne']
        intro q hq
        rcases mem_union.mp hq with hh|hh
        · exact mem_erase.mpr ⟨fun hqp => hn (hqp ▸ hh),hs hh⟩
        · have := Nat.le_of_dvd hpos (mem_primeFactors.mp hh).2.1
          exact mem_erase.mpr ⟨by omega,hm hh⟩
      · rw [mul_assoc,mul_prod_erase S (fun q => q-1) h]
    exact notMem_erase p S (he.symm ▸ h)
  refine ⟨?_,remove⟩
  intro p hp hd
  have hin : p ∈ S := by
    by_contra hh
    obtain ⟨v,hv⟩ := hd
    have hv0 : 0 < v := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hv;omega)
    have he : insert p S = S := by
      apply uniq _ v _ hv0
      · intro q hq
        exact mem_insert_of_mem (hs (mem_primeFactors.mpr ⟨(mem_primeFactors.mp hq).1,
          by rw [hv];exact dvd_mul_of_dvd_right (mem_primeFactors.mp hq).2.1 _,hu.ne'⟩))
      · rw [prod_insert hh,hv];ring
      · intro q hq
        rcases mem_insert.mp hq with rfl|hq
        · exact hp
        · exact hS _ hq
    exact hh (by rw [← he];exact mem_insert_self _ _)
  by_contra hn
  apply remove p (mem_sdiff.mpr ⟨hin,hn⟩)
  intro q hq
  exact hs (mem_primeFactors.mpr ⟨(mem_primeFactors.mp hq).1,
    (mem_primeFactors.mp hq).2.1.trans hd,hu.ne'⟩)
open Finset Nat

lemma strip {p a x u : ℕ} (hp : p.Prime) (hx : 0 < x)
    (he : x = u * ∏ r ∈ x.primeFactors, r) (hd : p*p^a ∣ x) : p^a ∣ u := by
  have hm : p ∈ x.primeFactors := mem_primeFactors.mpr
    ⟨hp,(dvd_mul_right _ _).trans hd,hx.ne'⟩
  have hc : p.Coprime (∏ r ∈ x.primeFactors.erase p, r) := by
    apply Nat.Coprime.prod_right
    intro r hr
    obtain ⟨hne,hmem⟩ := mem_erase.mp hr
    exact hp.coprime_iff_not_dvd.mpr fun h =>
      hne ((prime_dvd_prime_iff_eq hp (mem_primeFactors.mp hmem).1).mp h).symm
  rw [he,← mul_prod_erase _ (fun i => i) hm, mul_left_comm u] at hd
  exact (hc.pow_left a).dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left hp.pos hd)

lemma twelve {x u : ℕ} (hx : 0 < x) (he : x = u * ∏ r ∈ x.primeFactors, r)
    (hd : 2520 ∣ x) : 12 ∣ u := by
  have h4 := strip (a:=2) prime_two hx he (dvd_trans (by decide) hd)
  have h3 := strip (a:=1) prime_three hx he (dvd_trans (by decide) hd)
  omega

lemma recover {u : ℕ} (h12 : 12 ∣ u)
    (hc : ∀ p : ℕ, p.Prime → p-1 ∣ u → p ∈ u.primeFactors) :
    2520 ∣ u * ∏ p ∈ u.primeFactors, p := by
  have hs : ({2,3,5,7} : Finset ℕ) ⊆ u.primeFactors := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> exact hc _ (by decide) (dvd_trans (by decide) h12)
  have hd : 210 ∣ ∏ p ∈ u.primeFactors, p := by
    rw [show 210 = ∏ p ∈ ({2,3,5,7} : Finset ℕ), p by decide]
    exact Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hs
  exact Nat.mul_dvd_mul h12 hd
open Finset Nat

lemma lift_product {u v : ℕ} {T E : Finset ℕ} (hd : Disjoint u.primeFactors E)
    (hne : T ≠ u.primeFactors) (ht : Disjoint T E)
    (hv : v.primeFactors ⊆ T)
    (he : v * (∏ p ∈ T, (p-1)) = u * ∏ p ∈ u.primeFactors, (p-1)) :
    T ∪ E ≠ u.primeFactors ∪ E ∧ v.primeFactors ⊆ T ∪ E ∧
    v * (∏ p ∈ T ∪ E, (p-1)) = u * ∏ p ∈ u.primeFactors ∪ E, (p-1) := by
  refine ⟨?_,hv.trans subset_union_left,?_⟩
  · intro h
    apply hne
    ext p
    by_cases hp : p ∈ E
    · exact iff_of_false (fun hh => disjoint_left.mp ht hh hp)
        (fun hh => disjoint_left.mp hd hh hp)
    · simpa [hp] using (show p ∈ T ∪ E ↔ p ∈ u.primeFactors ∪ E by rw [h])
  · rw [prod_union ht,prod_union hd,← mul_assoc,he,mul_assoc]

lemma primes_extra {u : ℕ} {E : Finset ℕ} (he : ∀ p ∈ E, p.Prime) :
    ∀ p ∈ u.primeFactors ∪ E, p.Prime := by
  intro p hp
  rcases mem_union.mp hp with h | h
  · exact (mem_primeFactors.mp h).1
  · exact he p h
open Finset Nat

/-- The squareful case. Find a different prime support representing the
same product. Every prime in T has predecessor dividing the right side. -/
def H1 : Prop := ∀ u : ℕ, 0 < u → 12 ∣ u →
    (∀ p : ℕ, p.Prime → p-1 ∣ u → p ∈ u.primeFactors) →
    ∃ (T : Finset ℕ) (v : ℕ), T ≠ u.primeFactors ∧ (∀ p ∈ T, p.Prime) ∧
      0 < v ∧ v.primeFactors ⊆ T ∧
      v * (∏ p ∈ T, (p-1)) = u * ∏ p ∈ u.primeFactors, (p-1)

/-- First powers E only need separate treatment when each of their
predecessors has an outside factor and every alternative core support
meets E. Otherwise delete one prime or lift a disjoint alternative. -/
def H2 : Prop := ∀ u : ℕ, 0 < u → 12 ∣ u →
    (∀ p : ℕ, p.Prime → p-1 ∣ u → p ∈ u.primeFactors) →
    ∀ E : Finset ℕ, E.Nonempty → Disjoint u.primeFactors E → (∀ p ∈ E, p.Prime) →
    (∀ p ∈ E, ¬ (p-1).primeFactors ⊆ u.primeFactors ∪ E) →
    (∀ (T : Finset ℕ) (v : ℕ), T ≠ u.primeFactors → (∀ p ∈ T, p.Prime) →
      0 < v → v.primeFactors ⊆ T →
      v * (∏ p ∈ T, (p-1)) = u * (∏ p ∈ u.primeFactors, (p-1)) → ¬ Disjoint T E) →
    ∃ (T : Finset ℕ) (v : ℕ), T ≠ u.primeFactors ∪ E ∧ (∀ p ∈ T, p.Prime) ∧
      0 < v ∧ v.primeFactors ⊆ T ∧
      v * (∏ p ∈ T, (p-1)) = u * ∏ p ∈ u.primeFactors ∪ E, (p-1)

/-- Both subproblems are necessary as well as jointly sufficient. -/
lemma necessary (h : ∀ x : ℕ, 1 ≤ x → 2520 ∣ x →
    ∃ y : ℕ, 1 ≤ y ∧ y ≠ x ∧ y.totient = x.totient) : H1 ∧ H2 := by
  constructor
  · intro u hu h12 hc
    have hs : ∀ p ∈ u.primeFactors, p.Prime := fun _ hp => (mem_primeFactors.mp hp).1
    exact (partner_iff hu hs Subset.rfl).mp
      (h _ (shape hu hs Subset.rfl).1 (recover h12 hc))
  · intro u hu h12 hc E _ hd he _ _
    have hs := primes_extra (u:=u) he
    apply (partner_iff hu hs subset_union_left).mp
    apply h _ (shape hu hs subset_union_left).1
    rw [prod_union hd,← mul_assoc]
    exact dvd_mul_of_dvd_left (recover h12 hc) _

theorem main : H1 → H2 → OMA.R_oeis_a071387_R1.H2 := by
  intro h1 h2 x hx hd
  obtain ⟨u,hu,hs,he⟩ := split_pos hx
  have h12 := twelve hx he hd
  let S := x.primeFactors
  have hS : ∀ p ∈ S, p.Prime := fun _ hp => (mem_primeFactors.mp hp).1
  suffices alt : ∃ (T : Finset ℕ) (v : ℕ), T ≠ S ∧ (∀ p ∈ T, p.Prime) ∧
      0 < v ∧ v.primeFactors ⊆ T ∧
      v * (∏ p ∈ T, (p-1)) = u * ∏ p ∈ S, (p-1) by
    obtain ⟨y,hy,hne,hφ⟩ := (partner_iff hu hS hs).mpr alt
    change x = u * ∏ p ∈ S, p at he
    rw [← he] at hne hφ
    exact ⟨y,hy,hne,hφ⟩
  by_contra hno
  have uniq : ∀ (T : Finset ℕ) (v : ℕ), (∀ p ∈ T, p.Prime) → 0 < v →
      v.primeFactors ⊆ T → v * (∏ p ∈ T, (p-1)) = u * ∏ p ∈ S, (p-1) → T = S :=
    fun T v hp hv hsub hh => by_contra fun hne => hno ⟨T,v,hne,hp,hv,hsub,hh⟩
  obtain ⟨hc,ho⟩ := closed hu hS hs uniq
  let E := S \ u.primeFactors
  have hU : u.primeFactors ∪ E = S := union_sdiff_of_subset hs
  have hE : ∀ p ∈ E, p.Prime := fun p hp => hS p (mem_sdiff.mp hp).1
  have hblock (T : Finset ℕ) (v : ℕ) (hne : T ≠ u.primeFactors)
      (hp : ∀ p ∈ T, p.Prime) (hv : 0 < v) (ht : v.primeFactors ⊆ T)
      (hh : v * (∏ p ∈ T, (p-1)) = u * ∏ p ∈ u.primeFactors, (p-1)) :
      ¬ Disjoint T E := by
    intro hdis
    obtain ⟨hneq,hsub,heq⟩ := lift_product (show Disjoint u.primeFactors E from disjoint_sdiff)
      hne hdis ht hh
    rw [hU] at hneq heq
    exact hneq (uniq _ v (fun p h => (mem_union.mp h).elim (hp p) (hE p)) hv hsub heq)
  have hne : E.Nonempty := by
    obtain ⟨T,v,hn,hp,hv,ht,hh⟩ := h1 u hu h12 hc
    by_contra! h
    exact hblock T v hn hp hv ht hh (by simp [h])
  have alt := h2 u hu h12 hc E hne disjoint_sdiff hE
    (fun p hp => by rw [hU];exact ho p hp) hblock
  rw [hU] at alt
  exact hno alt
end OMA.R_oeis_a071387_R1_H2_R2
