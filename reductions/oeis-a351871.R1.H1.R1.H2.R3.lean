import OMAReductions.R_oeis_a351871_R1_H1_R1

-- Reduction of oeis-a351871.R1.H1.R1.H2
-- Credit: @astandrik

/-!
# A normalized return test for A351871

At a step with gcd 1 followed by a step with gcd g > 1, write the
second input pair as (g * U, g * v). Its predecessor must then be
(c, g * U), where c = g * (v - U) - 1. We select a return with the
largest such first quotient on its cycle.

The bounds below leave finitely many candidates for each fixed U.
The last hypothesis still ranges over all odd U at least 13.
The reduction is conditional and does not claim to solve the problem.
-/

namespace OMA.R_oeis_a351871_R1_H1_R1_H2_R3
open OMA.S_oeis_a351871

/-- A height bound for every positive return time, including nonminimal periods.
The exponent uses at least half of the positions in the initial small-factor set. -/
def H1 : Prop := ∀ a b p : ℕ, 0 < a → 0 < b → 0 < p → st a b p=(a,b) →
  ∀ i : ℕ, (st a b i).1 ≤ 2^(3*((8+(p+3)*((p+1)/2))*2^(p/2)))

/-- Normalize a hypothetical odd return at an exit attaining U. The new
period p need not be the original return time n. The two terms in the
height bound come from the large-gcd and small-gcd regimes respectively. -/
def H2 : Prop := ∀ a b n : ℕ, Odd a → Odd b → 0 < n → st a b n=(a,b) →
  ∃ U g v p : ℕ,
    let c := g*(v-U)-1
    let h := fun i : ℕ => (st c (g*U) i).1.gcd (st c (g*U) i).2
    13 ≤ U ∧ Odd U ∧ 1 < g ∧ U+2 ≤ v ∧ U.gcd v=1 ∧
    c%2=1 ∧ (g*U)%2=1 ∧ c.gcd (g*U)=1 ∧ g*v ≤ max (2^(152*U)) (2^26634*U^2908) ∧
    0 < p ∧ p ≤ ((max (2^(152*U)) (2^26634*U^2908)+1)/2)^2 ∧ st c (g*U) p = (c,g*U) ∧
    ∀ i < p, h i = 1 → 1 < h (i+1) → (st c (g*U) (i+1)).1 / h (i+1) ≤ U

/-- A semiprime satisfying the ratio or residue tests cannot be a maximum.
An occurrence below a larger term is allowed. -/
def H3 : Prop := ∀ r s : ℕ, Nat.Prime r → Nat.Prime s →
    13*r ≤ 8*s → (11*s ≤ 18*r ∨ 167 < r*(74*r-45*s) ∧
      ((2*r*(s-r))%7 ≠ 1 ∨ 11*s ≤ 18*r+2 ∨ Nat.Prime ((17*(r*(2*r-s))-3*(r*s)-95)/7))) →
    ∀ a b p : ℕ, Odd a → Odd b → 0 < p → st a b p=(a,b) →
    ∀ i : ℕ, (st a b i).1=r*s → ∃ j < p, r*s < (st a b j).1

/-- Exclude the remaining bounded search for each U. Starting from (c,g*U),
the first three steps are explicit. Test the residual p-3 steps using
the actual gcd j, including the possibility j = 1. -/
def H4 : Prop := ∀ U g v p : ℕ,
  let c := g*(v-U)-1
  let h := fun i : ℕ => (st c (g*U) i).1.gcd (st c (g*U) i).2
  let z := g+U+v
  let j := (g*v).gcd z
  13 ≤ U → Odd U → 1 < g → U+2 ≤ v → U.gcd v=1 →
  c%2=1 → (g*U)%2=1 → c.gcd (g*U)=1 →
  3 ≤ p → p ≤ ((max (2^(152*U)) (2^26634*U^2908)+1)/2)^2 →
  g*v ≤ min (max (2^(152*U)) (2^26634*U^2908)) (2^(3*((8+(p+3)*((p+1)/2))*2^(p/2)))) →
  (∀ i < p, h i = 1 → 1 < h (i+1) → (st c (g*U) (i+1)).1 / h (i+1) ≤ U) →
  (∀ i < p, ∀ r ≤ (st c (g*U) i).1, ∀ s ≤ (st c (g*U) i).1,
    Nat.Prime r → Nat.Prime s →
    13*r ≤ 8*s → (11*s ≤ 18*r ∨ 167 < r*(74*r-45*s) ∧
      ((2*r*(s-r))%7 ≠ 1 ∨ 11*s ≤ 18*r+2 ∨ Nat.Prime ((17*(r*(2*r-s))-3*(r*s)-95)/7))) →
    (st c (g*U) i).1=r*s → ∃ t < p, r*s < (st c (g*U) t).1) →
  st z (j+(g*v+z)/j) (p-3) ≠ (c,g*U)

theorem restart_at (a b t n : ℕ) :
    st a b (t+n) = st (st a b t).1 (st a b t).2 n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, st, st, ih]

theorem odd_tail {a b : ℕ} (x : Odd a) (y : Odd b) (k : ℕ) :
    Odd (st a b k).1 ∧ Odd (st a b k).2 := by
  induction k with
  | zero => exact ⟨x,y⟩
  | succ k ih =>
    let s := (st a b k).1
    let t := (st a b k).2
    let g := s.gcd t
    have h : Odd g := ih.1.of_dvd_nat (Nat.gcd_dvd_left s t)
    have f : Odd (s/g) := ih.1.of_dvd_nat ⟨g,(Nat.div_mul_cancel (Nat.gcd_dvd_left s t)).symm⟩
    have j : Odd (t/g) := ih.2.of_dvd_nat ⟨g,(Nat.div_mul_cancel (Nat.gcd_dvd_right s t)).symm⟩
    refine ⟨ih.2,?_⟩
    change Odd (g+(s+t)/g)
    rw [Nat.add_div_of_dvd_right (show g ∣ s from Nat.gcd_dvd_left s t)]
    obtain ⟨u,l⟩ := h
    obtain ⟨v,r⟩ := f
    obtain ⟨w,z⟩ := j
    exact ⟨u+v+w+1,by omega⟩

theorem return_suffices
    (bad : ∀ a b p : ℕ, Odd a → Odd b → 0 < p → st a b p = (a,b) → False) :
    OMA.R_oeis_a351871_R1_H1_R1.H2 := by
  intro a b _ _ x y i j _ e
  have no (s t : ℕ) (l : s < t) (w : st a b s=st a b t) : False := by
    obtain ⟨h,k⟩ := odd_tail x y s
    refine bad _ _ (t-s) h k (by omega) ?_
    rw [← restart_at,Nat.add_sub_of_le l.le,← w]
  rcases lt_trichotomy i j with l|l|l
  · exact (no i j l e).elim
  · exact l
  · exact (no j i l e.symm).elim

theorem front {c U g v : ℕ} (a : c=g*(v-U)-1) (b : U+2 ≤ v)
    (f : 1 < g) (t : U.gcd v = 1) (h : c.gcd (g*U)=1) :
    st c (g*U) 1 = (g*U,g*v) ∧ st c (g*U) 2 = (g*v,g+U+v) := by
  have x : c+1+g*U=g*v := by
    have z := Nat.mul_sub g v U
    have m := Nat.mul_le_mul_left g b
    rw [Nat.mul_add,Nat.mul_two] at m
    omega
  have r : st c (g*U) 1 = (g*U,g*v) := by
    change (g*U,c.gcd (g*U)+(c+g*U)/(c.gcd (g*U)))=_
    rw [h,Nat.div_one]
    exact Prod.ext rfl (show 1+(c+g*U)=g*v by omega)
  refine ⟨r,?_⟩
  rw [st,r]
  change (g*v,(g*U).gcd (g*v)+(g*U+g*v)/((g*U).gcd (g*v)))=_
  rw [Nat.gcd_mul_left,t,Nat.mul_one,←Nat.mul_add,Nat.mul_div_cancel_left _ (by omega),Nat.add_assoc]

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a351871_R1_H1_R1.H2 := by
  intro height prepare sieve tail_case
  apply return_suffices
  intro a b n x y hn e
  obtain ⟨U,g,v,p,H⟩ := prepare a b n x y hn e
  let c := g*(v-U)-1
  let z := g+U+v
  let j := (g*v).gcd z
  obtain ⟨l,o,f,w,t,oc,od,h,cap,pp,q,ret,k⟩ := H
  obtain ⟨first,second⟩ := front (c:=c) rfl w f t h
  have yc : 0 < c := (Nat.odd_iff.mpr oc).pos
  have yd : 0 < g*U := (Nat.odd_iff.mpr od).pos
  have s : g*v=c+g*U+1 := by
    have d := congrArg Prod.snd first
    change c.gcd (g*U)+(c+g*U)/(c.gcd (g*U))=g*v at d
    rw [h,Nat.div_one] at d
    omega
  have pl : 3 ≤ p := by
    by_contra! small
    rcases (show p=1 ∨ p=2 by omega) with rfl|rfl
    · have t₁ : g*v=g*U := congrArg Prod.snd (first.symm.trans ret)
      omega
    · have t₂ : g*v=c := congrArg Prod.fst (second.symm.trans ret)
      omega
  have hh := height _ _ _ yc yd pp ret 2
  rw [second] at hh
  have mh := le_min cap hh
  have tail : st z (j+(g*v+z)/j) (p-3) = (c,g*U) := by
    have third : st c (g*U) 3 = (z,j+(g*v+z)/j) := by
      rw [st,second]
    have r := restart_at c (g*U) 3 (p-3)
    rw [third,Nat.add_sub_of_le pl] at r
    exact r.symm.trans ret
  refine tail_case U g v p l o f w t oc od h pl q mh k ?_ tail
  intro i _ r _ s _ pr ps lo range eq
  exact sieve r s pr ps lo range c (g*U) p (Nat.odd_iff.mpr oc) (Nat.odd_iff.mpr od)
    pp ret i eq

end OMA.R_oeis_a351871_R1_H1_R1_H2_R3
