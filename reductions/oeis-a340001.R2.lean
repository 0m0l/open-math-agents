import OMAStatements.S_oeis_a340001

-- A340001, @vick33. The external inputs and their published sources are recorded in the handoff.
namespace OMA.R_oeis_a340001_R2
open OMA.S_oeis_a340001

/-- Distinct binary Goldbach in the computed range (Oliveira e Silva--Herzog--Pardi, Table 4). -/
def H1 : Prop := ∀ r : ℕ, Even r → 8 ≤ r → r ≤ 4*10^18 →
  ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x < y ∧ x+y=r

/-- Prime below an odd argument with an even residual in the computed range;
Nagura and the Roure--Travesa prime ladder furnish this input. -/
def H2 : Prop := ∀ n : ℕ, Odd n → 41 ≤ n → n < 10^27 →
  ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≤ n ∧ 8 ≤ n-q ∧ n-q ≤ 4*10^18 ∧ n-q < q

/-- Helfgott's section 7.4 lower bound and his weight sup norms imply this
cardinality estimate for the stated range. -/
def H3 : Prop := ∀ n : ℕ, Odd n → 10^27 ≤ n → 3*n < (((Finset.range n) ×ˢ (Finset.range n)).filter fun t =>
    t.1.Prime ∧ t.2.Prime ∧ (n-t.1-t.2).Prime ∧ t.1+t.2 ≤ n).card

/-- At most 3n ordered triples repeat a prime. -/
theorem remove_diagonals (n : ℕ) (h : 3*n < (((Finset.range n) ×ˢ (Finset.range n)).filter fun t =>
    t.1.Prime ∧ t.2.Prime ∧ (n-t.1-t.2).Prime ∧ t.1+t.2 ≤ n).card) :
    ∃ s : Finset ℕ, s.card=3 ∧ s.sum id=n ∧ ∀ x∈s, x.Prime := by
  let T := (((Finset.range n) ×ˢ (Finset.range n)).filter fun t =>
    t.1.Prime ∧ t.2.Prime ∧ (n-t.1-t.2).Prime ∧ t.1+t.2 ≤ n)
  change 3*n < T.card at h
  by_contra! hno
  have rep (t : ℕ × ℕ) (ht : t∈T) :
      t.1 < n ∧ t.2 < n ∧ t.1+t.2 ≤ n ∧
        (t.1=t.2 ∨ t.1=n-t.1-t.2 ∨ t.2=n-t.1-t.2) := by
    obtain ⟨hb,hx,hy,hz,hs⟩ := Finset.mem_filter.mp ht
    obtain ⟨hb1,hb2⟩ := Finset.mem_product.mp hb
    refine ⟨Finset.mem_range.mp hb1,Finset.mem_range.mp hb2,hs,?_⟩
    by_contra! hd
    let s : Finset ℕ := {t.1,t.2,n-t.1-t.2}
    have hc : s.card=3 := by simp [s,hd.1,hd.2.1,hd.2.2]
    have hsum : s.sum id=n := by simp [s,hd.1,hd.2.1,hd.2.2]; omega
    obtain ⟨w,hw,hnp⟩ := hno s hc hsum
    simp only [s,Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> contradiction
  let code := fun t : ℕ × ℕ => if t.1=t.2 then t.1 else
      if t.1=n-t.1-t.2 then n+t.1 else 2*n+t.2
  have hc : T.card ≤ (Finset.range (3*n)).card := by
    apply Finset.card_le_card_of_injOn code
    · intro t ht
      obtain ⟨hx,hy,_,_⟩ := rep t ht
      apply Finset.mem_range.mpr
      dsimp [code]
      split_ifs <;> omega
    · intro t ht u hu he
      obtain ⟨hx,hy,hs,hd⟩ := rep t ht
      obtain ⟨hx',hy',hs',hd'⟩ := rep u hu
      dsimp [code] at he
      apply Prod.ext <;> split_ifs at he <;> omega
  simp at hc
  omega

theorem ternary (hb : H1) (hq : H2) (ha : H3) (n : ℕ) (ho : Odd n) (hn : 19 ≤ n) :
    ∃ s : Finset ℕ, s.card=3 ∧ s.sum id=n ∧ ∀ x∈s, x.Prime := by
  by_cases hh : 10^27 ≤ n
  · exact remove_diagonals n (ha n ho hh)
  by_cases hl : 41 ≤ n
  · obtain ⟨q,hp,hoq,hle,he,hu,hd⟩ := hq n ho hl (by omega)
    have hpar : Even (n-q) := by
      obtain ⟨a,ha⟩ := ho
      obtain ⟨b,hb⟩ := hoq
      exact ⟨a-b,by omega⟩
    obtain ⟨x,y,hx,hy,hxy,hs⟩ := hb _ hpar he hu
    have hxq : x ≠ q := by omega
    have hyq : y ≠ q := by omega
    refine ⟨{x,y,q}, by simp [hxy.ne,hxq,hyq], ?_, ?_⟩
    · simp [hxy.ne,hxq,hyq]; omega
    · intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
  let smallThree (i : Fin 11) : Finset ℕ :=
    ![{3,5,11}, {3,5,13}, {3,7,13}, {3,5,17}, {3,5,19}, {3,7,19}, {3,5,23}, {3,7,23}, {3,13,19}, {3,5,29}, {3,5,31}] i
  have cert : ∀ i : Fin 11, (smallThree i).card=3 ∧
      (smallThree i).sum id=19+2*i.val ∧ ∀ x∈smallThree i, x.Prime := by decide +kernel
  obtain ⟨a,ha'⟩ := ho
  let i : Fin 11 := ⟨a-9,by omega⟩
  have he : n=19+2*i.val := by dsimp [i]; omega
  exact ⟨smallThree i,(cert i).1,(cert i).2.1.trans he.symm,(cert i).2.2⟩

/-- For any even shift M, disjoint Goldbach pairs extend a fixed triple; at most three pairs are lost. -/
theorem matching_extension (M : ℕ) (P s : Finset ℕ) (hc : s.card=3)
    (hp : ∀ x∈s, Nat.Prime x) (hP : ∀ q∈P, Nat.Prime q ∧ (M-q).Prime ∧ 0<q ∧ 2*q<M) :
    P.card-3 ≤ waysFiveDistinctPrimes (s.sum id+M) := by
  let tag (x : ℕ) := min x (M-x)
  let G := P \ s.image tag
  let extend := fun q : ℕ => insert q (insert (M-q) s)
  have size : P.card-3 ≤ G.card := by
    have htag := Finset.card_image_le (s:=s) (f:=tag)
    have h := Finset.le_card_sdiff (s.image tag) P
    dsimp [G]; omega
  have good (q : ℕ) (h : q∈G) :
      q.Prime ∧ (M-q).Prime ∧ 0<q ∧ 2*q<M ∧ q∉s ∧ M-q∉s := by
    obtain ⟨hq,ht⟩ := Finset.mem_sdiff.mp h
    obtain ⟨hp,hp',hl,hu⟩ := hP q hq
    have e : tag q=q := by simp only [tag]; omega
    have e' : tag (M-q)=q := by simp only [tag]; omega
    refine ⟨hp,hp',hl,hu,fun h => ht ?_,fun h => ht ?_⟩
    · simpa only [e] using Finset.mem_image_of_mem tag h
    · simpa only [e'] using Finset.mem_image_of_mem tag h
  apply size.trans
  apply Finset.card_le_card_of_injOn extend
  · intro q hq
    obtain ⟨h1,h2,hl,hu,ha,hb⟩ := good q hq
    have hne : q ≠ M-q := by omega
    change extend q ∈ (Finset.powersetCard 5 (s.sum id+M).primesBelow).filter _
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
    · intro x hx
      simp only [extend,Finset.mem_insert] at hx
      apply Nat.mem_primesBelow.mpr
      rcases hx with rfl | rfl | hs
      · exact ⟨by omega,h1⟩
      · exact ⟨by omega,h2⟩
      · have hb := Finset.single_le_sum (f:=id) (fun (i : ℕ) _ => Nat.zero_le i) hs
        exact ⟨by change x ≤ s.sum id at hb; omega,hp x hs⟩
    · simp [extend,ha,hb,hne,hc]
    · simp [extend,ha,hb,hne]; omega
  · intro a ha b hb he
    obtain ⟨_,_,_,ha',has,_⟩ := good a ha
    obtain ⟨_,_,_,hb',_,_⟩ := good b hb
    have hm : a ∈ extend b := he ▸ Finset.mem_insert_self _ _
    simp only [extend,Finset.mem_insert] at hm
    rcases hm with he | he | he
    · exact he
    · omega
    · exact False.elim (has he)

theorem six_pairs (s : Finset ℕ) (hc : s.card=3) (hp : ∀ x∈s, Nat.Prime x) :
    3 ≤ waysFiveDistinctPrimes (s.sum id+60) := by
  let P : Finset ℕ := {7,13,17,19,23,29}
  have h := matching_extension 60 P s hc hp (by
    intro q hq
    simp only [P,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  exact h

theorem all_odd_three_ways (hb : H1) (hq : H2) (ha : H3) (n : ℕ) (hn : 79≤n) (ho : Odd n) :
    3 ≤ waysFiveDistinctPrimes n := by
  have hp : Odd (n-60) := by obtain ⟨a,h⟩ := ho; exact ⟨a-30,by omega⟩
  obtain ⟨s,hc,hs,h⟩ := ternary hb hq ha (n-60) hp (by omega)
  simpa only [hs,Nat.sub_add_cancel (show 60≤n by omega)] using six_pairs s hc h

theorem all_odd (hb : H1) (hq : H2) (ha : H3) (n : ℕ) (hn : 43≤n) (ho : Odd n) :
    0 < waysFiveDistinctPrimes n := by
  by_cases h : 79 ≤ n
  · have := all_odd_three_ways hb hq ha n h ho; omega
  let smallFive (i : Fin 18) : Finset ℕ :=
    ![{3,5,7,11,17}, {3,5,7,11,19}, {3,5,7,13,19}, {3,5,7,11,23}, {3,5,7,13,23}, {3,7,11,13,19}, {3,5,7,11,29}, {3,5,7,11,31}, {3,5,7,13,31}, {3,5,7,17,29}, {3,5,7,11,37}, {3,5,7,13,37}, {3,5,7,11,41}, {3,5,7,11,43}, {3,5,7,13,43}, {3,5,7,11,47}, {3,5,7,13,47}, {3,5,7,19,43}] i
  have cert : ∀ i : Fin 18, smallFive i ∈
      ((Nat.primesBelow (43+2*i.val)).powersetCard 5).filter (fun s => s.sum id=43+2*i.val) := by
    intro i
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powersetCard.mpr ?_,?_⟩
    · fin_cases i <;> decide +kernel
    · fin_cases i <;> decide +kernel
  obtain ⟨a,ha'⟩ := ho
  let i : Fin 18 := ⟨a-21,by omega⟩
  have he : n=43+2*i.val := by dsimp [i]; omega
  rw [he]
  exact Finset.card_pos.mpr ⟨smallFive i,cert i⟩

/-- The odd support starts at 39, skips 41, and then has no further gaps. -/
theorem odd_support (hb : H1) (hq : H2) (ha : H3) (n : ℕ) (ho : Odd n) :
    0 < waysFiveDistinctPrimes n ↔ n=39 ∨ 43≤n := by
  by_cases hn : 43≤n
  · exact iff_of_true (all_odd hb hq ha n hn ho) (Or.inr hn)
  have cert : ∀ i : Fin 21, 0 < waysFiveDistinctPrimes (2*i.val+1) ↔ 2*i.val+1=39 := by
    decide +kernel
  obtain ⟨k,hk⟩ := ho
  let i : Fin 21 := ⟨k,by omega⟩
  have he : n=2*i.val+1 := by dsimp [i]; omega
  rw [or_iff_left hn,he]
  exact cert i

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a340001.main := by
  intro hb hq ha n _ hn
  have hp : (prime n).Prime := Nat.prime_nth_prime _
  exact all_odd hb hq ha (prime n) hn (hp.odd_of_ne_two (by omega))

end OMA.R_oeis_a340001_R2
