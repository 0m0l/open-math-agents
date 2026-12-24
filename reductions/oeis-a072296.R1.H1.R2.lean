import OMAReductions.R_oeis_a072296_R1

-- Reduction oeis-a072296.R1.H1.R2 of step oeis-a072296.R1.H1
-- Credit: @Sovexe

namespace OMA.R_oeis_a072296_R1_H1_R2

open Finset

/-- Sieve both entries of p + (m-p) through the first integer z
strictly above m^(2/5). Only nonemptiness is needed here. -/
def H1 : Prop :=
  ∀ m : ℕ, Even m → 10 ≤ m →
    ∃ z : ℕ, (z-1)^5 ≤ m^2 ∧ m^2 < z^5 ∧ m < z^3 ∧
      ((Icc 2 (m-2)).filter fun p => z < p.minFac ∧ z < (m-p).minFac).Nonempty

/-- At that threshold, bound the total incidence of residual prime
divisors at most sqrt(p). The condition is conditional on survival. -/
def H2 : Prop :=
  ∀ m : ℕ, Even m → 10 ≤ m →
    ∀ z : ℕ, (z-1)^5 ≤ m^2 → m^2 < z^5 → m < z^3 →
      let T := (Icc 2 (m-2)).filter fun p => z < p.minFac ∧ z < (m-p).minFac
      T.Nonempty →
      2 * (∑ r ∈ (Ioc z m).filter Nat.Prime,
        (T.filter fun p => r^2 ≤ p ∧ r ∣ p).card) < T.card

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/181558
-- The following three lemmas are from the q-sieve of Erdos470.erdos_470.parts.ii.R2.H2.R1.
lemma rough_factor {n z : ℕ} (hn : 2 ≤ n) (rough : z < n.minFac)
    (cap : n < z^3) (comp : ¬ n.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ z<a ∧ a≤b ∧ n=a*b := by
  let a := n.minFac
  let b := n/a
  have ap : a.Prime := Nat.minFac_prime (by omega)
  have eqn : b*a=n := Nat.div_mul_cancel (Nat.minFac_dvd n)
  have ab : a≤b := Nat.minFac_le_div (by omega) comp
  have bp : b.Prime := by
    by_contra h
    have bpos : 0<b := lt_of_lt_of_le ap.pos ab
    have sd := Nat.minFac_sq_le_self bpos h
    have sdv : b.minFac ∣ n := (Nat.minFac_dvd b).trans (eqn ▸ dvd_mul_right b a)
    have lb : a ≤ b.minFac := Nat.minFac_le_of_dvd
      (Nat.minFac_prime (show b≠1 by have := ap.two_le; omega)).two_le sdv
    have cube : a^3 ≤ n := by
      rw [← eqn, pow_succ]
      exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left lb 2).trans sd)
    exact (not_lt_of_ge ((Nat.pow_le_pow_left rough.le 3).trans cube)) cap
  exact ⟨a,b,ap,bp,rough,ab,by simpa [mul_comm] using eqn.symm⟩

lemma prime_divisor_unique {n z a b : ℕ} (hn : 2≤n) (hz : z<n.minFac)
    (cap : n<z^3) (ha : a.Prime) (hb : b.Prime)
    (da : a∣n) (db : b∣n) (sa : a^2≤n) (sb : b^2≤n) : a=b := by
  have composite : ¬n.Prime := by
    intro np
    have same := (Nat.prime_dvd_prime_iff_eq ha np).mp da
    subst a
    nlinarith only [sa,hn, Nat.mul_le_mul_left n hn]
  obtain ⟨u,v,hu,hv,_,uv,eqn⟩ := rough_factor hn hz cap composite
  have small (p : ℕ) (hp : p.Prime) (dvd : p∣n) (sq : p^2≤n) : p=u := by
    rw [eqn] at dvd sq
    rcases hp.dvd_mul.mp dvd with d | d
    · exact (Nat.prime_dvd_prime_iff_eq hp hu).mp d
    · have pv := (Nat.prime_dvd_prime_iff_eq hp hv).mp d
      rw [pv,pow_two] at sq
      exact pv.trans (le_antisymm ((Nat.le_of_mul_le_mul_right · hv.pos) sq) uv)
  exact (small a ha da sa).trans (small b hb db sb).symm

lemma incidence_count (T : Finset ℕ) (f : ℕ → ℕ) (z U : ℕ)
    (bounds : ∀ t∈T, 2≤f t ∧ z<(f t).minFac ∧ f t<z^3 ∧ f t≤U^2) :
    (∑ r ∈ (Ioc z U).filter Nat.Prime,
      (T.filter fun t => r^2≤f t ∧ r∣f t).card) =
      (T.filter fun t => ¬ (f t).Prime).card := by
  let C := T.filter fun t => ¬ (f t).Prime
  let P := (Ioc z U).filter Nat.Prime
  have memP (t : ℕ) (ht : t∈C) : (f t).minFac ∈ P := by
    obtain ⟨htT,hc⟩ := mem_filter.mp ht
    obtain ⟨lo,rough,_,hi⟩ := bounds t htT
    have sq := Nat.minFac_sq_le_self (by omega : 0<f t) hc
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨rough,by nlinarith only [sq,hi]⟩,
      Nat.minFac_prime (by omega)⟩
  have fiber (r : ℕ) (hr : r∈P) :
      (T.filter fun t => r^2≤f t ∧ r∣f t) =
      (C.filter fun t => (f t).minFac = r) := by
    have rp := (mem_filter.mp hr).2
    ext t
    simp only [C,mem_filter]
    constructor
    · rintro ⟨ht,sq,dv⟩
      obtain ⟨lo,rough,cap,_⟩ := bounds t ht
      have comp : ¬(f t).Prime := by
        intro hp
        have same := (Nat.prime_dvd_prime_iff_eq rp hp).mp dv
        rw [same] at sq
        nlinarith only [sq,lo,Nat.mul_le_mul_left (f t) lo]
      exact ⟨⟨ht,comp⟩,prime_divisor_unique lo rough cap (Nat.minFac_prime (by omega))
        rp (Nat.minFac_dvd _) dv (Nat.minFac_sq_le_self (by omega) comp) sq⟩
    · rintro ⟨⟨ht,comp⟩,rfl⟩
      exact ⟨ht,Nat.minFac_sq_le_self (by have := (bounds t ht).1; omega) comp,Nat.minFac_dvd _⟩
  change (∑ r ∈ P, _) = C.card
  calc
    _ = ∑ r ∈ P, (C.filter fun t => (f t).minFac=r).card :=
      sum_congr rfl fun r hr => congrArg Finset.card (fiber r hr)
    _ = (C.filter fun t => (f t).minFac∈P).card := sum_card_fiberwise_eq_card_filter _ _ _
    _ = C.card := by rw [filter_eq_self.mpr memP]

lemma reflection (m : ℕ) (T C : Finset ℕ) (small : 2*C.card < T.card)
    (bound : ∀ p ∈ T, p ≤ m) :
    ∃ p ∈ T, p ∉ C ∧ m-p ∉ C := by
  by_contra! bad
  have sub : T ⊆ C ∪ C.image (fun q => m-q) := by
    intro p hp
    by_cases h : p ∈ C
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_image.mpr ⟨m-p, bad p hp h, Nat.sub_sub_self (bound p hp)⟩)
  have le := (card_le_card sub).trans (card_union_le _ _)
  have img : (C.image (fun q => m-q)).card ≤ C.card := card_image_le
  omega

theorem main : H1 → H2 → OMA.R_oeis_a072296_R1.H1 := by
  intro survive sieve m even lo
  by_cases low : m < 10
  · obtain ⟨k, hk⟩ := even
    exact ⟨3, 5, by decide, by decide, by omega⟩
  have hm : 10 ≤ m := by omega
  obtain ⟨z, zl, zh, cube, nonempty⟩ := survive m even hm
  let T := (Icc 2 (m-2)).filter fun p => z < p.minFac ∧ z < (m-p).minFac
  have counts := sieve m even hm z zl zh cube nonempty
  have bounds (p : ℕ) (hp : p ∈ T) : 2 ≤ p ∧ p ≤ m-2 :=
    mem_Icc.mp (mem_filter.mp hp).1
  have closed (p : ℕ) (hp : p ∈ T) : m-p ∈ T := by
    have b := bounds p hp
    obtain ⟨_, left, right⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_Icc.mpr (by omega), right, ?_⟩
    rw [Nat.sub_sub_self (by omega : p ≤ m)]
    exact left
  have count := incidence_count T (fun p => p) z m (by
    intro p hp
    have b := bounds p hp
    exact ⟨b.1, (mem_filter.mp hp).2.1, by omega, by nlinarith [b.2, Nat.sub_add_cancel (by omega : 2 ≤ m)]⟩)
  have small : 2 * (T.filter fun p => ¬ p.Prime).card < T.card := by
    rw [← count]
    exact counts
  obtain ⟨p,hp,good,other⟩ := reflection m T _ small (fun p h => by have := bounds p h; omega)
  refine ⟨p,m-p,?_,?_,by have := bounds p hp; omega⟩
  · by_contra h
    exact good (mem_filter.mpr ⟨hp,h⟩)
  · by_contra h
    exact other (mem_filter.mpr ⟨closed p hp,h⟩)

end OMA.R_oeis_a072296_R1_H1_R2
