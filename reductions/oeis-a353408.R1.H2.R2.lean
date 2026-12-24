import OMAReductions.R_oeis_a353408_R1
import Mathlib

-- Reduction oeis-a353408.R1.H2.R2
-- Credit: @kelanok
namespace OMA.R_oeis_a353408_R1_H2_R2
open Finset OMA.S_oeis_a353408
open OMA.R_oeis_a353408_R1 (terms3 terms_succ two_mem three_mem mod_lemma mem_mono)

/-- The actual greedy walk has positive terms arbitrarily late.
This asks for no prime-pair conjecture at a prescribed prime. -/
def H1 : Prop := ∀ N : ℕ, ∃ n ≥ N, 0 < a n

/-- A first moment bound at arbitrarily large cutoffs. At a cutoff X read
as many terms from index 4 as there are eligible primes below X. The sum
can exceed that of those primes by up to half the cutoff. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ X ≥ N,
    let E := (range X).filter (fun q => q.Prime ∧ q % 12 = 11)
    (∑ i ∈ range E.card, a (i+4)) ≤ (∑ q ∈ E, q) + X/2

/-- Each omission p costs at least X-p in the first moment. In fact all
the costs can be charged simultaneously, one per extra member of S. -/
theorem omission_cost (E S : Finset ℕ) (X : ℕ) (hc : S.card = E.card)
    (hl : ∀ x ∈ S, x < X → x ∈ E) (he : ∀ x ∈ E, x < X) :
    (∑ q ∈ E, q) + (∑ q ∈ E \ S, (X-q)) ≤ ∑ q ∈ S, q := by
  have hc' := card_sdiff_comm hc
  have low : (∑ q ∈ E \ S, q) + (∑ q ∈ E \ S, (X-q)) ≤ (E \ S).card * X := by
    rw [← sum_add_distrib, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum (by intro i hi; have := he i (mem_sdiff.mp hi).1; omega)
  have high : (S \ E).card * X ≤ ∑ q ∈ S \ E, q := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum ?_
    intro i hi
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
    exact le_of_not_gt (fun h => h2 (hl i h1 h))
  have split (U W : Finset ℕ) :
      (∑ x ∈ U \ W, x) + (∑ x ∈ U ∩ W, x) = ∑ x ∈ U, x := by
    rw [← sum_union (by exact disjoint_left.mpr fun x hx hy =>
      (mem_sdiff.mp hx).2 (mem_inter.mp hy).2)]
    congr 1
    ext x
    simp only [mem_union,mem_sdiff,mem_inter]
    tauto
  have h₁ := split E S
  have h₂ := split S E
  rw [inter_comm] at h₂
  rw [hc'] at high
  omega

private theorem head_eq (i : ℕ) : a (i+4) = (terms (3+i)).headD 0 := by
  unfold a
  rw [show i + 4 - 1 = 3+i by omega]

/-- Once the rule returns zero, the sum with any prime has just one
prime factor. Thus zero is absorbing, including at an empty candidate set. -/
private theorem stays_zero (l : List ℕ) (h : l.headD 0 = 0) : next l = 0 := by
  unfold next
  have he : {m : ℕ | m.Prime ∧ m ∉ l ∧ (l.headD 0 + m).primeFactorsList.length = 2} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro m ⟨hp,_,hs⟩
    rw [h, zero_add, Nat.primeFactorsList_prime hp] at hs
    simp at hs
  rw [he, Nat.sInf_empty]

private theorem positive (live : H1) (k : ℕ) : (terms k).headD 0 ≠ 0 := by
  intro h
  have tail (j : ℕ) (hj : k ≤ j) : (terms j).headD 0 = 0 := by
    induction j, hj using Nat.le_induction with
    | base => exact h
    | succ j _ ih => exact stays_zero (terms j) ih
  obtain ⟨n,hn,hp⟩ := live (k+1)
  exact hp.ne' (tail (n-1) (by omega))

private theorem valid (live : H1) (k : ℕ) :
    (next (terms k)).Prime ∧ next (terms k) ∉ terms k ∧
    ((terms k).headD 0 + next (terms k)).primeFactorsList.length = 2 := by
  let C := {m : ℕ | m.Prime ∧ m ∉ terms k ∧ ((terms k).headD 0 + m).primeFactorsList.length = 2}
  have h : C.Nonempty := by
    by_contra h
    apply positive live (k+1)
    change sInf C = 0
    rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty]
  exact Nat.sInf_mem h

private theorem eligible (live : H1) (i : ℕ) :
    (a (i+4)).Prime ∧ a (i+4) % 12 = 11 := by
  rw [head_eq]
  induction i with
  | zero => rw [Nat.add_zero, terms3]; norm_num
  | succ i ih =>
    obtain ⟨hp,hn,hs⟩ := valid live (3+i)
    rw [← Nat.add_assoc, terms_succ]
    exact ⟨hp, mod_lemma _ (next (terms (3+i))) ih.2 hp (fun e => hn (by rw [e]; exact two_mem i))
      (fun e => hn (by rw [e]; exact three_mem i)) hs⟩

private theorem distinct (live : H1) : Function.Injective (fun i : ℕ => a (i+4)) := by
  have ne (i j : ℕ) (lt : i < j) : a (i+4) ≠ a (j+4) := by
    rw [head_eq,head_eq]
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j from lt)
    rw [show 3 + (i+1+d) = (3+i+d)+1 by omega, terms_succ]
    intro eq
    apply (valid live (3+i+d)).2.1
    change (terms (3+i)).headD 0 = next (terms (3+i+d)) at eq
    rw [← eq]
    apply mem_mono
    rw [show 3+i = (2+i)+1 by omega, terms_succ]
    exact List.mem_cons_self
  intro i j eq
  rcases lt_trichotomy i j with l|l|l
  · exact (ne i j l eq).elim
  · exact l
  · exact (ne j i l eq.symm).elim

theorem main : H1 → H2 → OMA.R_oeis_a353408_R1.H2 := by
  intro live bound p hp hr
  obtain ⟨X,hX,hs⟩ := bound (2*p+1)
  let E := (range X).filter (fun q => q.Prime ∧ q % 12 = 11)
  let f := fun i : ℕ => a (i+4)
  let S := (range E.card).image f
  have inj : Function.Injective f := distinct live
  have hc : S.card = E.card := by unfold S; rw [card_image_of_injective _ inj, card_range]
  have hl : ∀ q ∈ S, q < X → q ∈ E := by
    intro q hq hlt
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact mem_filter.mpr ⟨mem_range.mpr hlt, eligible live i⟩
  have sumS : (∑ q ∈ S, q) ≤ (∑ q ∈ E, q) + X/2 := by
    unfold S
    rw [sum_image inj.injOn]
    exact hs
  have mem : p ∈ S := by
    by_contra miss
    have pmem : p ∈ E \ S := mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hr⟩,miss⟩
    have hcost := omission_cost E S X hc hl (fun _ h => mem_range.mp (mem_filter.mp h).1)
    have hsingle : X-p ≤ ∑ q ∈ E \ S, (X-q) :=
      single_le_sum (f := fun q => X-q) (fun _ _ => Nat.zero_le _) pmem
    omega
  obtain ⟨i,_,hi⟩ := mem_image.mp mem
  exact ⟨i+4,by omega,hi⟩

end OMA.R_oeis_a353408_R1_H2_R2
