import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Tactic

/-!
A zero return in six to ten edges must have length six and begin with
2048, 2048, 2048, 128, 128. In a pair of consecutive six-edge returns,
the last multiplier of the first block must be 2048. Otherwise there
would be another mark in the intervening three 128s. For this forced word
the product is one and the affine offset is 31 modulo 59. Hence sixty
consecutive six-edge returns would force a prime vertex to equal 59,
inconsistent with its residue 223 modulo 480. This leaves only returns
of length at least eleven and the last six-edge return in each run.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Nat Finset
open scoped BigOperators Classical

/-- Count long zero returns after excluding every gap length from seven through ten. -/
def H1 : Prop := ∀ c : ℕ, Odd c → (∀ p∈c.primeFactors, 2 ≤ c.factorization p) →
  ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p∈b.primeFactors,(1+p^b.factorization p)
    5 ≤ a → 4 ≤ S.card → S⊆Icc 3 u → (∀ p∈S, p.Prime ∧ ¬p∣b) →
    u*(∏ p∈S,(1+p))=(2*b)*(∏ p∈S,p) →
    ∀ L : ℕ, ∀ g M : ℕ → ℕ, (∀ i ≤ L, g i∈S) →
    (∀ i < L, g i%480=223 ∧ 1+g i=M i*g (i+1) ∧ (M i=128 ∨ M i=2048)) →
    let E := (range L).filter (fun i => i+3 < L ∧ M i=M (i+1) ∧ M (i+1)=M (i+2) ∧ M (i+2)≠M (i+3))
    ∀ x : ℕ → ℕ, (∀ j < E.card, x j ∈ E) → (∀ i j : ℕ, i < j → j < E.card → x i < x j) →
    let S₀ (j : ℕ) := ∑ t∈range (x j), ∏ h∈range t, M h
    let d (j : ℕ) := (((S₀ (j+1) : ZMod 7) - S₀ j).val) +
      7*(((S₀ (j+1) : ZMod 17) - S₀ j).val)
    ((range (E.card-1)).filter (fun j => x j+11 ≤ x (j+1) ∧ d j=0)).card ≤ K

/-- Count only the last gap of each maximal run of six-edge zero returns. -/
def H2 : Prop := ∀ c : ℕ, Odd c → (∀ p∈c.primeFactors, 2 ≤ c.factorization p) →
  ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p∈b.primeFactors,(1+p^b.factorization p)
    5 ≤ a → 4 ≤ S.card → S⊆Icc 3 u → (∀ p∈S, p.Prime ∧ ¬p∣b) →
    u*(∏ p∈S,(1+p))=(2*b)*(∏ p∈S,p) →
    ∀ L : ℕ, ∀ g M : ℕ → ℕ, (∀ i ≤ L, g i∈S) →
    (∀ i < L, g i%480=223 ∧ 1+g i=M i*g (i+1) ∧ (M i=128 ∨ M i=2048)) →
    let E := (range L).filter (fun i => i+3 < L ∧ M i=M (i+1) ∧ M (i+1)=M (i+2) ∧ M (i+2)≠M (i+3))
    ∀ x : ℕ → ℕ, (∀ j < E.card, x j ∈ E) → (∀ i j : ℕ, i < j → j < E.card → x i < x j) →
    let S₀ (j : ℕ) := ∑ t∈range (x j), ∏ h∈range t, M h
    let d (j : ℕ) := (((S₀ (j+1) : ZMod 7) - S₀ j).val) +
      7*(((S₀ (j+1) : ZMod 17) - S₀ j).val)
    let short (j : ℕ) := x (j+1)=x j+6 ∧ d j=0
    ((range (E.card-1)).filter (fun j => short j ∧ (j+1=E.card-1 ∨ ¬short (j+1)))).card ≤ K

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Test the two possible initial triples and the six remaining letters. -/
theorem six_to_ten : ∀ (a b c d e f h : Bool) (n : Fin 5),
    let word (i : ℕ) : ℕ := if (if i < 3 then a else if i=3 then !a else if i=4 then b
      else if i=5 then c else if i=6 then d else if i=7 then e else if i=8 then f else h)
      then 2048 else 128
    (∑ i∈range (6+n.val), ∏ j∈range i, word j)%119=0 →
      n.val=0 ∧ a=true ∧ b=false := by decide

theorem classify_return (M : ℕ → ℕ) (s k : ℕ) (lo : 6 ≤ k) (hi : k ≤ 10)
    (letters : ∀ i < k, M (s+i)=128 ∨ M (s+i)=2048)
    (mark : M s=M (s+1) ∧ M (s+1)=M (s+2) ∧ M (s+2)≠M (s+3))
    (zero : (∑ i∈range k, ∏ j∈range i,M (s+j))%119=0) :
    k=6 ∧ M s=2048 ∧ M (s+3)=128 ∧ M (s+4)=128 := by
  let flag (i : ℕ) := decide (M (s+i)=2048)
  let bit (i : ℕ) := if i < 3 then flag 0 else if i=3 then !(flag 0) else if i=4 then flag 4
    else if i=5 then flag 5 else if i=6 then flag 6 else if i=7 then flag 7 else if i=8 then flag 8 else flag 9
  let W (i : ℕ) : ℕ := if bit i then 2048 else 128
  have same (j : ℕ) (hj : j < k) : M (s+j)=W j := by
    have m₀ := letters 0 (by omega)
    have m₃ := letters 3 (by omega)
    simp only [Nat.add_zero] at m₀
    have hz : M s≠M (s+3) := fun eq => mark.2.2 (mark.2.1.symm.trans (mark.1.symm.trans eq))
    have recover (i : ℕ) (room : i < k) : M (s+i)=(if flag i then 2048 else 128) := by
      rcases letters i room with h|h <;> simp [flag,h]
    have head : M s=(if flag 0 then 2048 else 128) := by simpa using recover 0 (by omega)
    by_cases small : j ≤ 3
    · interval_cases j
      · simpa [W,bit] using head
      · simpa [W,bit] using mark.1.symm.trans head
      · simpa [W,bit] using mark.2.1.symm.trans (mark.1.symm.trans head)
      · rcases m₀ with a|a <;> rcases m₃ with b|b <;> simp [W,bit,flag,a,b] at hz ⊢
    · have h4 : 4 ≤ j := by omega
      have h9 : j ≤ 9 := by omega
      have ret := recover j hj
      interval_cases j <;> simpa [W,bit] using ret
  let n : Fin 5 := ⟨k-6,by omega⟩
  have len : 6+n.val=k := by dsimp [n]; omega
  have matchSum : (∑ i∈range k, ∏ j∈range i,W j)=(∑ i∈range k, ∏ j∈range i,M (s+j)) := by
    apply sum_congr rfl
    intro i hi'
    apply prod_congr rfl
    intro j hj
    exact (same _ ((mem_range.mp hj).trans (mem_range.mp hi'))).symm
  have test : (∑ i∈range (6+n.val), ∏ j∈range i,W j)%119=0 := by rw [len,matchSum,zero]
  obtain ⟨kn,h₀,h₄⟩ := six_to_ten (flag 0) (flag 4) (flag 5) (flag 6) (flag 7) (flag 8) (flag 9) n test
  have head : M s=2048 := by simpa [flag] using h₀
  have tail : M (s+4)≠2048 := by simpa [flag] using h₄
  rcases letters 3 (by omega) with h|h
  · exact ⟨by omega,head,h,(letters 4 (by omega)).resolve_right tail⟩
  · exact False.elim (mark.2.2 (mark.2.1.symm.trans (mark.1.symm.trans (head.trans h.symm))))

theorem no_between (E : Finset ℕ) (x : ℕ → ℕ) (mem : ∀ j < E.card, x j∈E)
    (inc : ∀ i j : ℕ, i < j → j < E.card → x i < x j) {j y : ℕ} (room : j+1 < E.card)
    (inside : x j < y ∧ y < x (j+1)) : y∉E := by
  intro hy
  have inj : Set.InjOn x (range E.card : Set ℕ) := by
    intro a ha b hb eq
    rcases lt_trichotomy a b with lt|same|gt
    · exact False.elim ((inc a b lt (mem_range.mp hb)).ne eq)
    · exact same
    · exact False.elim ((inc b a gt (mem_range.mp ha)).ne eq.symm)
  have whole : (range E.card).image x=E := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr (fun i hi => mem _ (mem_range.mp hi))
    · rw [Finset.card_image_of_injOn inj,card_range]
  obtain ⟨a,ha,eq⟩ := mem_image.mp (whole.symm ▸ hy : y∈(range E.card).image x)
  have ar := mem_range.mp ha
  by_cases right : j+1 < a
  · have := inc _ _ right ar; omega
  by_cases left : a < j
  · have := inc _ _ left (by omega); omega
  rcases (show a=j ∨ a=j+1 by omega) with rfl|rfl <;> omega

/-- Charge each short gap to the last short gap of its run, recording its distance. -/
theorem count_short (N : ℕ) (S : ℕ → Prop) [DecidablePred S]
    (noSixty : ∀ s, s+60 ≤ N → ¬∀ i < 60,S (s+i)) :
    ((range N).filter S).card ≤ 59*((range N).filter (fun j => S j ∧ (j+1=N ∨ ¬S (j+1)))).card := by
  classical
  let ends := (range N).filter (fun j => S j ∧ (j+1=N ∨ ¬S (j+1)))
  have locate (i : ℕ) (hit : i∈(range N).filter S) : ∃ j∈ends, i ≤ j ∧ j < i+59 := by
    have ilt := mem_range.mp (mem_filter.mp hit).1
    let beyond (k : ℕ) := i ≤ k ∧ (k=N ∨ ¬S k)
    have ex : ∃k,beyond k := ⟨N,ilt.le,Or.inl rfl⟩
    let k := Nat.find ex
    have spec : beyond k := Nat.find_spec ex
    have cap : k ≤ N := Nat.find_min' ex ⟨ilt.le,Or.inl rfl⟩
    have strict : i < k := by
      by_contra! small
      have eq : i=k := by have := spec.1; omega
      rcases spec.2 with h|h
      · omega
      · exact h (eq ▸ (mem_filter.mp hit).2)
    have ok (a : ℕ) (ha : i ≤ a) (hb : a < k) : S a := by
      by_contra absent
      exact Nat.find_min ex hb ⟨ha,Or.inr absent⟩
    have near : k ≤ i+59 := by
      by_contra! far
      exact noSixty i (by omega) (fun a ha => ok _ (by omega) (by omega))
    refine ⟨k-1,mem_filter.mpr ⟨mem_range.mpr (by omega),ok _ (by omega) (by omega),?_⟩,by omega,by omega⟩
    simpa only [show k-1+1=k by omega] using spec.2
  choose! endAt held after near using locate
  rw [mul_comm]
  have target : ends.card*59=(ends ×ˢ range 59).card := by rw [card_product,card_range]
  rw [show ((range N).filter (fun j => S j ∧ (j+1=N ∨ ¬S (j+1)))).card=ends.card by rfl,target]
  apply card_le_card_of_injOn (fun i => (endAt i,endAt i-i))
  · intro i hi
    have := near i hi
    exact mem_product.mpr ⟨held i hi,mem_range.mpr (show endAt i-i < 59 by omega)⟩
  · intro i hi j hj eq
    obtain ⟨same,gap⟩ := Prod.mk.inj eq
    have := after i hi
    have := after j hj
    omega

theorem divides_local_offset {p : ℕ} [Fact p.Prime] (p2 : p≠2) (M : ℕ → ℕ) (s k : ℕ)
    (low : ∀ i < s, M i=128 ∨ M i=2048)
    (same : (((∑ i∈range (s+k), ∏ j∈range i,M j) : ℕ) : ZMod p) =
      (((∑ i∈range s, ∏ j∈range i,M j) : ℕ) : ZMod p)) :
    p ∣ ∑ i∈range k, ∏ j∈range i,M (s+j) := by
  have shift := congrArg (Nat.cast : ℕ → ZMod p) (OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1.prefix_gap M s k)
  rw [Nat.cast_add,Nat.cast_mul,same] at shift
  apply (ZMod.natCast_eq_zero_iff _ p).mp
  apply (mul_eq_zero.mp (show (((∏ t∈range s,M t) : ℕ) : ZMod p) *
    (((∑ i∈range k, ∏ j∈range i,M (s+j)) : ℕ) : ZMod p)=0 by linear_combination -shift)).resolve_left
  exact OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1.binary_prefix_unit p2 M s low

theorem fixed_six (g M : ℕ → ℕ) (s : ℕ)
    (edge : ∀ i < 6, 1+g (s+i)=M (s+i)*g (s+i+1))
    (a₀ : M s=2048) (a₁ : M (s+1)=2048) (a₂ : M (s+2)=2048)
    (a₃ : M (s+3)=128) (a₄ : M (s+4)=128) (a₅ : M (s+5)=2048) :
    (g (s+6) : ZMod 59)=(g s : ZMod 59)+31 := by
  have identity := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1.prefix_identity (fun j=>g (s+j)) (fun j=>M (s+j)) 6
    (fun j hj => by simpa only [Nat.add_assoc] using edge j hj)
  have cast := congrArg (Nat.cast : ℕ → ZMod 59) identity
  rw [Nat.cast_mul,Nat.cast_add] at cast
  have scale : (((∏ j∈range 6, M (s+j)) : ℕ) : ZMod 59)=1 := by
    simp only [prod_range_succ,prod_range_zero,Nat.add_zero,a₀,a₁,a₂,a₃,a₄,a₅]
    decide
  have offset : (((∑ i∈range 6, ∏ j∈range i,M (s+j)) : ℕ) : ZMod 59)=31 := by
    simp only [sum_range_succ,prod_range_succ,sum_range_zero,prod_range_zero,Nat.add_zero,a₀,a₁,a₂,a₃,a₄]
    decide
  simpa only [scale,offset,one_mul,Nat.add_zero] using cast

set_option maxHeartbeats 750000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let : Fact (Nat.Prime 59) := ⟨by decide⟩
  intro long runs c odd factors
  obtain ⟨A,largeBound⟩ := long c odd factors
  obtain ⟨B,endBound⟩ := runs c odd factors
  refine ⟨A+59*B,?_⟩
  intro a S b u ha hs inside primes balance L g M member chain E x sel inc
  let pre (j : ℕ) := ∑ i∈range (x j), ∏ h∈range i,M h
  let d (j : ℕ) := (((pre (j+1) : ZMod 7)-pre j).val)+7*(((pre (j+1) : ZMod 17)-pre j).val)
  let N := E.card-1
  let short (j : ℕ) := x (j+1)=x j+6 ∧ d j=0
  have mark (j : ℕ) (hj : j < E.card) := (mem_filter.mp (sel j hj)).2
  have live (j : ℕ) (hj : j < E.card) := mem_range.mp (mem_filter.mp (sel j hj)).1
  have shape (j k : ℕ) (hj : j < E.card-1) (lo : 6 ≤ k) (hi : k ≤ 10)
      (len : x (j+1)=x j+k) (zero : d j=0) :
      k=6 ∧ M (x j)=2048 ∧ M (x j+3)=128 ∧ M (x j+4)=128 := by
    have after := live (j+1) (by omega)
    have before := live j (by omega)
    have m := mark j (by omega)
    have offset (p : ℕ) [Fact p.Prime] (p2 : p≠2)
        (eq : ((pre (j+1) : ZMod p)-pre j).val=0) :
        p ∣ ∑ i∈range k, ∏ h∈range i,M (x j+h) := by
      apply divides_local_offset p2 M (x j) k (fun i h => (chain i (h.trans before)).2.2)
      rw [←len]
      exact sub_eq_zero.mp ((ZMod.val_eq_zero _).mp eq)
    have z₇ := offset 7 (by decide) (by dsimp only [d] at zero; omega)
    have z₁₇ := offset 17 (by decide) (by dsimp only [d] at zero; omega)
    have div := (by decide : Nat.Coprime 7 17).mul_dvd_of_dvd_of_dvd z₇ z₁₇
    exact classify_return M (x j) k lo hi (fun i h => (chain _ (by omega)).2.2) m.2
      (Nat.mod_eq_zero_of_dvd div)
  have advance (j : ℕ) (room : j+1 < E.card-1) (first : short j) (second : short (j+1)) :
      (g (x (j+1)) : ZMod 59)=(g (x j) : ZMod 59)+31 := by
    obtain ⟨len,z⟩ := first
    obtain ⟨len',z'⟩ := second
    obtain ⟨_,a₀,a₃,a₄⟩ := shape j 6 (by omega) le_rfl (by decide) len z
    have headNext := (shape (j+1) 6 room le_rfl (by decide) len' z').2.1
    have newest : M (x j+6)=2048 := len ▸ headNext
    have m := mark j (by omega)
    have aft := live (j+1) (by omega)
    have a₅ : M (x j+5)=2048 := by
      rcases (chain (x j+5) (by omega)).2.2 with low|high
      · exfalso
        apply no_between E x sel inc (j:=j) (y:=x j+3) (by omega) ⟨by omega,by omega⟩
        apply mem_filter.mpr
        refine ⟨mem_range.mpr (by omega),by omega,?_,?_,?_⟩
        · simpa only [Nat.add_assoc] using a₃.trans a₄.symm
        · simpa only [Nat.add_assoc] using a₄.trans low.symm
        · simpa only [Nat.add_assoc] using (show M (x j+5)≠M (x j+6) by omega)
      · exact high
    rw [len]
    exact fixed_six g M (x j) (fun i hi => (chain _ (by omega)).2.1) a₀ (m.2.1.symm.trans a₀)
      (m.2.2.1.symm.trans (m.2.1.symm.trans a₀)) a₃ a₄ a₅
  have noSixty (s : ℕ) (space : s+60 ≤ N) (allShort : ∀ i < 60,short (s+i)) : False := by
    change s+60 ≤ E.card-1 at space
    obtain ⟨i,hi,zero⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1.visits_zero (p:=59)
      (fun i => (g (x (s+i)) : ZMod 59)) 31 (by decide) (fun i hi => by
        have next := advance (s+i) (by omega) (allShort i (by omega))
          (by simpa only [Nat.add_assoc] using allShort (i+1) (by omega))
        simpa only [Nat.add_assoc] using next)
    have atNode := live (s+i) (by omega)
    have pr := (primes _ (member _ atNode.le)).1
    have residue := (chain _ atNode).1
    have dvd := (ZMod.natCast_eq_zero_iff _ 59).mp zero
    rcases (Nat.dvd_prime pr).mp dvd with h|h <;> omega
  have cover : (range N).filter (fun j => x j+6 ≤ x (j+1) ∧ d j=0) ⊆
      (range N).filter (fun j => x j+11 ≤ x (j+1) ∧ d j=0) ∪ (range N).filter short := by
    intro j hj
    obtain ⟨mem,lo,zero⟩ := mem_filter.mp hj
    by_cases far : x j+11 ≤ x (j+1)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,far,zero⟩)
    · have idx := mem_range.mp mem
      have eq := (shape j (x (j+1)-x j) idx (by omega) (by omega) (by omega) zero).1
      exact mem_union_right _ (mem_filter.mpr ⟨mem,by omega,zero⟩)
  have first := largeBound a S ha hs inside primes balance L g M member chain x sel inc
  have second := endBound a S ha hs inside primes balance L g M member chain x sel inc
  exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add first
    ((count_short N short noSixty).trans (Nat.mul_le_mul_left 59 second))))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
