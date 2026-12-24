import OMAReductions.R_oeis_a354717_R1

/-!
# A354717: prime recurrence from two counts at fixed densities

Read the terms at nonzero residues modulo four as one ordered stream.
For a prefix of length 20n there are 5n disjoint triples in this stream.
To block every following isolated slot for a prime p at least five requires
5n distinct multiples of p, but only 4n fit below or at 20n. The surplus
over the number of values above 20n counts legal slots. The same argument
applies to any m with few noncoprime integers in the value interval.

For the two remaining primes, count consecutive stream pairs with a common
factor 2 or 3 whose right endpoint has value at most N. If there are more
than N/2 such pairs, the excess forces pairs for BOTH primes. Each such
pair gives a legal slot immediately after it in the stream, even across
the skipped position. The hypotheses need not hold on the same prefixes.

Index conventions for reproducing the counts:
* The isolated slots counted from the prefix of length 20n are 4,8,...,20n.
  The last slot lies just outside the prefix and uses only the last triple.
  By positivity and injectivity the number above 20n is also the number
  missing from the closed interval [1,20n].
* The right endpoint j is at least four. Its predecessor in the stream is
  j-2 when j is 1 modulo four, and j-1 otherwise. Its successor is j+2
  when j is 3 modulo four, and j+1 otherwise. Only the right endpoint
  has a value cutoff. A link divisible by both primes counts just once.

The parent is PR #163027. In contrast to the growth estimates in PR #262643
and the variable cutoff in PR #300917, the two tests use only fixed fractions
and the primes 2 and 3. Neither asymptotic test is proved here.
Source: https://oeis.org/A354717.
-/

namespace OMA.R_oeis_a354717_R1_H1_R2
open Finset OMA.S_oeis_a354717

/-- The number of values above 20n in a prefix of length 20n falls
below n by an unbounded additive amount. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, LexLeast a → ∀ D : ℕ, ∃ n : ℕ,
    ((range (20*n)).filter (fun i => 20*n < a i)).card + D < n

/-- The excess over N/2 of the number of stream links witnessed by
2 or 3 is unbounded. Only right endpoints with value at most N count. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, LexLeast a → ∀ D : ℕ, ∃ N : ℕ, ∃ E : Finset ℕ,
    N/2 + D < E.card ∧ ∀ j ∈ E, 4 ≤ j ∧ j < N ∧ j%4 ≠ 0 ∧ a j ≤ N ∧
      let i := if j%4 = 1 then j-2 else j-1
      (2 ∣ a i ∧ 2 ∣ a j) ∨ (3 ∣ a i ∧ 3 ∣ a j)

variable {a : ℕ → ℕ}

/-- Count multiples by their distinct positive quotients. -/
lemma multiples {p N : ℕ} (hp : 0 < p) (S : Finset ℕ)
    (h : ∀ x ∈ S, 0 < x ∧ x ≤ N ∧ p ∣ x) : S.card ≤ N/p := by
  have bound : S.card ≤ (Icc 1 (N/p)).card := by
    apply card_le_card_of_injOn (fun x => x/p)
    · intro x hx
      obtain ⟨xp,xN,dv⟩ := h x hx
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd xp dv) hp,
        Nat.div_le_div_right xN⟩
    · intro x hx y hy eq
      exact (Nat.mul_div_cancel' (h x hx).2.2).symm.trans
        ((congrArg (fun z => p*z) eq).trans (Nat.mul_div_cancel' (h y hy).2.2))
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using bound

/-- An arbitrary set of blocked triples costs one distinct term per triple.
The bound separates the noncoprime values below the cutoff from the tail. -/
lemma blocked (ha : Valid a) (m n : ℕ) (B : Finset ℕ)
    (bad : ∀ k ∈ B, k < 5*n ∧ ∃ j, 4*k < j ∧ j < 4*k+4 ∧ ¬(a j).Coprime m) :
    B.card ≤ ((Icc 1 (20*n)).filter (fun x => ¬x.Coprime m)).card +
      ((range (20*n)).filter (fun i => 20*n < a i)).card := by
  let F := (Icc 1 (20*n)).filter (fun x => ¬x.Coprime m)
  let T := (range (20*n)).filter (fun i => 20*n < a i)
  have wit (k : ℕ) (hk : k ∈ B) := (bad k hk).2
  choose! f hf using wit
  have bound : B.card ≤ (F ∪ T.image a).card := by
    apply card_le_card_of_injOn (fun k => a (f k))
    · intro k hk
      obtain ⟨lo,up,nc⟩ := hf k hk
      have := (bad k hk).1
      rcases le_or_gt (a (f k)) (20*n) with small|large
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨ha.2.1 _,small⟩,nc⟩)
      · exact mem_union_right _ (mem_image.mpr
          ⟨f k, mem_filter.mpr ⟨mem_range.mpr (by omega),large⟩,rfl⟩)
    · intro k hk l hl eq
      have same : f k = f l := ha.1 eq
      obtain ⟨lo,up,_⟩ := hf k hk
      obtain ⟨lo',up',_⟩ := hf l hl
      omega
  exact bound.trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

/-- The first test alone yields arbitrarily late isolated slots for
every m meeting the finite counting bound on noncoprime values. -/
lemma isolated (ha : LexLeast a) (h : H1) (m : ℕ)
    (few : ∀ n : ℕ, ((Icc 1 (20*n)).filter (fun x => ¬x.Coprime m)).card ≤ 4*n)
    (K : ℕ) : ∃ i ≥ K, i%4 = 0 ∧ ∀ j < i, i ≤ j+3 → (a j).Coprime m := by
  obtain ⟨n,hn⟩ := h a ha K
  by_contra skip
  have bad (k : ℕ) (hk : k ∈ Ico K (5*n)) :
      k < 5*n ∧ ∃ j, 4*k < j ∧ j < 4*k+4 ∧ ¬(a j).Coprime m := by
    obtain ⟨lo,up⟩ := mem_Ico.mp hk
    refine ⟨up,?_⟩
    by_contra! none
    apply skip
    exact ⟨4*k+4,by omega,by omega,fun j hj near => none j (by omega) hj⟩
  have cost := blocked ha.1 m n _ bad
  rw [Nat.card_Ico] at cost
  have := few n
  omega

lemma large (ha : LexLeast a) (h : H1) {p : ℕ} (pr : p.Prime) (big : 5 ≤ p)
    (K : ℕ) : ∃ i ≥ K, i%4 = 0 ∧ ∀ j < i, i ≤ j+3 → (a j).Coprime p := by
  apply isolated ha h p _ K
  intro n
  refine (multiples (N := 20*n) pr.pos _ ?_).trans ?_
  · intro x hx
    obtain ⟨xr,nc⟩ := mem_filter.mp hx
    obtain ⟨pos,up⟩ := mem_Icc.mp xr
    exact ⟨pos,up,by
      by_contra nd
      exact nc (pr.coprime_iff_not_dvd.mpr nd).symm⟩
  · have : 20*n/p ≤ 20*n/5 := Nat.div_le_div_left big (by decide : 0 < 5)
    omega

/-- An excess of links over the supply of multiples of q forces
arbitrarily late links labelled p, even when labels overlap. -/
lemma link (ha : Valid a) {N p q K : ℕ} (hq : 2 ≤ q) (E : Finset ℕ)
    (many : N/2 + K < E.card)
    (pairs : ∀ j ∈ E, 4 ≤ j ∧ j < N ∧ j%4 ≠ 0 ∧ a j ≤ N ∧
      let i := if j%4 = 1 then j-2 else j-1
      (p ∣ a i ∧ p ∣ a j) ∨ (q ∣ a i ∧ q ∣ a j)) :
    ∃ j ≥ K, 4 ≤ j ∧ j%4 ≠ 0 ∧ p ∣ a (if j%4 = 1 then j-2 else j-1) ∧ p ∣ a j := by
  by_contra no
  let S := E \ range K
  have all (x : ℕ) (hx : x ∈ S.image a) : 0 < x ∧ x ≤ N ∧ q ∣ x := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨ej,late⟩ := mem_sdiff.mp hj
    obtain ⟨lo,_,cj,small,h⟩ := pairs j ej
    refine ⟨ha.2.1 j,small,?_⟩
    rcases h with hit|hit
    · exact (no ⟨j,not_lt.mp (mt mem_range.mpr late),lo,cj,hit⟩).elim
    · exact hit.2
  have cap := multiples (by omega : 0 < q) _ all
  rw [card_image_of_injective _ ha.1] at cap
  have decomp : E ⊆ range K ∪ S := by
    intro j hj
    by_cases e : j ∈ range K
    · exact mem_union_left _ e
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hj,e⟩)
  have bounds := (card_le_card decomp).trans (card_union_le _ _)
  rw [card_range] at bounds
  have : N/q ≤ N/2 := Nat.div_le_div_left hq (by decide : 0 < 2)
  omega

lemma small (ha : LexLeast a) (h : H2) {p : ℕ} (which : p = 2 ∨ p = 3) (K : ℕ) :
    ∃ i ≥ K, 4 ≤ i ∧ i%4 ≠ 0 ∧
      ∀ j < i, i ≤ j+3 → j%4 ≠ 0 → p ∣ a j := by
  obtain ⟨N,E,many,pairs⟩ := h a ha K
  have get : ∃ j ≥ K, 4 ≤ j ∧ j%4 ≠ 0 ∧
      p ∣ a (if j%4 = 1 then j-2 else j-1) ∧ p ∣ a j := by
    rcases which with rfl|rfl
    · exact link ha.1 (by decide : 2 ≤ 3) E many pairs
    · apply link ha.1 (by decide : 2 ≤ 2) E many
      intro j hj
      obtain ⟨lo,up,cj,small,hits⟩ := pairs j hj
      exact ⟨lo,up,cj,small,Or.symm hits⟩
  obtain ⟨j,late,lo,cj,prev,dj⟩ := get
  let i := if j%4 = 3 then j+2 else j+1
  refine ⟨i,by unfold i; split <;> omega,by unfold i; split <;> omega,
    by unfold i; split <;> omega,?_⟩
  intro k hk near ck
  have loc : k = (if j%4 = 1 then j-2 else j-1) ∨ k = j := by
    unfold i at hk near
    split_ifs at * <;> omega
  rcases loc with rfl|rfl
  · exact prev
  · exact dj

theorem main : H1 → H2 → OMA.R_oeis_a354717_R1.H1 := by
  intro h₁ h₂ p pr K
  by_cases big : 5 ≤ p
  · obtain ⟨i,late,phase,ok⟩ := large FourCoprime.lexicographically_least h₁ pr big K
    exact ⟨i,late,(FourCoprime.isolated_test i p phase).mpr ok⟩
  · have which : p = 2 ∨ p = 3 := by
      have := pr.two_le
      have ne : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ pr)
      omega
    obtain ⟨i,late,lo,phase,ok⟩ := small FourCoprime.lexicographically_least h₂ which K
    have av := FourCoprime.productive_test pr (by decide : 0 < 1) phase lo ok
    rw [pow_one] at av
    exact ⟨i,late,av⟩

end OMA.R_oeis_a354717_R1_H1_R2
