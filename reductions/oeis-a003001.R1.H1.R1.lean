import OMAReductions.R_oeis_a003001_R1
import Mathlib.Data.Set.Finite.Range

/-!
# Finiteness of low-persistence reduced numbers

Digit product gives an injection on minimal representatives. Its image at
levels 3 through 11 splits into three disjoint sets of smooth numbers.
The first branch has no iteration condition: a zero-free word with both
5 and an even digit maps to a positive multiple of 10, and then to zero.
The last two branches retain a finite orbit test. None uses IsReduced.
See @mjsechrest2's earlier discussion (#479695) of the smooth-product image.
The digit factorization follows @desenyon's earlier PR #917.
-/

namespace OMA.R_oeis_a003001_R1_H1_R1
open OMA.S_oeis_a003001

/-- The low exceptional levels and the exact image of all remaining relevant
representatives under their first digit product. -/
def H1 : Prop :=
  {n : ℕ | IsReduced n ∧ persistence n=0} = Set.Iio 10 ∧
  {n : ℕ | IsReduced n ∧ persistence n=1} = ∅ ∧
  p10 '' {n : ℕ | IsReduced n ∧ 3≤persistence n ∧ persistence n≤11} =
    {P : ℕ | (∃ a b c d : ℕ, P=2^a*3^b*5^c*7^d) ∧ 0∉Nat.digits 10 P ∧
    5∈Nat.digits 10 P ∧ ∃ d∈Nat.digits 10 P, Even d} ∪ ({P : ℕ | (∃ a b c d : ℕ, P=2^a*3^b*5^c*7^d) ∧ 0∉Nat.digits 10 P ∧
    5∉Nat.digits 10 P ∧ 10≤p10 P ∧ p10^[10] P<10} ∪
    {P : ℕ | (∃ a b c : ℕ, P=3^a*5^b*7^c) ∧ 5∈Nat.digits 10 P ∧
    (∀ d∈Nat.digits 10 P, Odd d) ∧ 10≤p10 P ∧ p10^[10] P<10})

/-- Zero-free smooth products with digits 5 and some even digit. -/
def H2 : Prop := {P : ℕ | (∃ a b c d : ℕ, P=2^a*3^b*5^c*7^d) ∧ 0∉Nat.digits 10 P ∧
    5∈Nat.digits 10 P ∧ ∃ d∈Nat.digits 10 P, Even d}.Finite

/-- Zero-free smooth products with no digit 5. -/
def H3 : Prop := {P : ℕ | (∃ a b c d : ℕ, P=2^a*3^b*5^c*7^d) ∧ 0∉Nat.digits 10 P ∧
    5∉Nat.digits 10 P ∧ 10≤p10 P ∧ p10^[10] P<10}.Finite

/-- Smooth odd products consisting of odd digits and containing a digit 5. -/
def H4 : Prop := {P : ℕ | (∃ a b c : ℕ, P=3^a*5^b*7^c) ∧ 5∈Nat.digits 10 P ∧
    (∀ d∈Nat.digits 10 P, Odd d) ∧ 10≤p10 P ∧ p10^[10] P<10}.Finite

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a003001_R1.H1 := by
  rintro ⟨zero,one,image⟩ mixed noFive oddWord p np hp
  have rem : {n : ℕ | IsReduced n ∧ 3≤persistence n ∧ persistence n≤11}.Finite := by
    apply Set.Finite.of_finite_image (f:=p10)
    · rw [image]
      exact mixed.union (noFive.union oddWord)
    · intro x hx y hy eq
      exact le_antisymm (hx.1 y eq.symm) (hy.1 x eq)
  rcases p with _|p
  · rw [zero]; exact Set.finite_Iio _
  rcases p with _|p
  · rw [one]; exact Set.finite_empty
  · apply rem.subset
    rintro n ⟨red,h⟩
    exact ⟨red,by omega,by omega⟩

theorem converse (s : H1) (h : OMA.R_oeis_a003001_R1.H1) : H2 ∧ H3 ∧ H4 := by
  have allLevels := (Set.finite_Icc (3:ℕ) 11).biUnion
    (t:=fun j=>{n:ℕ | IsReduced n ∧ persistence n=j})
    (fun j hj => h j (by have := hj.1; omega) hj.2)
  have f : {n : ℕ | IsReduced n ∧ 3≤persistence n ∧ persistence n≤11}.Finite := allLevels.subset (by
    rintro n ⟨red,lo,hi⟩; exact Set.mem_iUnion₂.mpr ⟨persistence n,⟨lo,hi⟩,red,rfl⟩)
  have fp:=f.image p10
  rw [s.2.2] at fp
  exact ⟨fp.subset (fun _ hx=>Or.inl hx),fp.subset (fun _ hx=>Or.inr (.inl hx)),
    fp.subset (fun _ hx=>Or.inr (.inr hx))⟩

lemma terminal25 {n:ℕ} (h:n%100=25) : 5∈Nat.digits 10 n ∧ 2∈Nat.digits 10 n := by
  rw [Nat.digits_def' (by decide : 1<10) (show 0<n by omega),
    Nat.digits_def' (by decide : 1<10) (show 0<n/10 by omega)]
  have ones : n%10=5 := by omega
  have tens : n/10%10=2 := by omega
  simp [ones,tens]

lemma residue25 (a b c : ℕ) (even : Even (a+c)) : (3^a*5^(b+2)*7^c)%100=25 := by
  have d3 : 3^a*7^c≡3^(a+c) [MOD 4] := by
    rw [pow_add]; exact (Nat.ModEq.refl _).mul ((by decide : 7≡3 [MOD 4]).pow c)
  obtain ⟨t,ht⟩:=even
  have same : 3^(a+c)≡1 [MOD 4] := by
    rw [show a+c=2*t by omega,pow_mul]
    simpa using ((by decide : (3:ℕ)^2≡1 [MOD 4]).pow t)
  have d5 : (5:ℕ)^b≡1 [MOD 4] := by simpa using ((by decide : 5≡1 [MOD 4]).pow b)
  have combined := (d3.trans same).mul d5
  change (3^a*7^c*5^b)%4=1 at combined
  have e : 3^a*5^(b+2)*7^c=25*(3^a*7^c*5^b) := by ring
  rw [e]; omega

/-- The iteration-free branch already implies finiteness of OEIS A008839,
the exponents for which 5^e has no decimal zero. -/
theorem zero_free_powers_of_five (h : H2) : {e : ℕ | 0∉Nat.digits 10 (5^e)}.Finite := by
  have tail : {e : ℕ | 2≤e ∧ 0∉Nat.digits 10 (5^e)}.Finite := by
    apply Set.Finite.of_finite_image (f:=fun e:ℕ=>5^e)
    · apply h.subset
      rintro P ⟨e,⟨big,nz⟩,rfl⟩
      have e2 : e=e-2+2 := by omega
      have ends : (5^e)%100=25 := by
        simpa only [pow_zero,one_mul,mul_one,←e2] using residue25 0 (e-2) 0 (by decide)
      obtain ⟨five,two⟩:=terminal25 ends
      exact ⟨⟨0,0,e,0,by simp⟩,nz,five,2,two,by decide⟩
    · exact (Nat.pow_right_injective (by decide : 2≤5)).injOn
  apply ((Set.finite_Iio (2:ℕ)).union tail).subset
  intro e he; rcases lt_or_ge e 2 with h|h
  · exact Or.inl h
  · exact Or.inr ⟨h,he⟩

end OMA.R_oeis_a003001_R1_H1_R1
